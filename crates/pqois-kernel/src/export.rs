//! The policy gate: what a certificate may put before the kernels.
//!
//! A certificate travels as the tail of a file that Lean's `leanexport` writes, after the part that
//! declares the genesis signature. [`Export::extend`] reads it line by line, and lets through what the
//! exporter itself would have written and the chain allows:
//!
//! * each line is the one canonical text of what it says, so what the gate read is what the kernels read;
//! * a declaration is a definition, a theorem or an inductive type, it has a new name, and it mentions only
//!   what was declared before it;
//! * no axiom, so no `sorryAx`: what a proof assumes is a hypothesis of the goal, which the chain writes;
//! * no opaque constant and no string. The signature has some, from Lean's own lemmas on numbers;
//! * no name to which a kernel gives a meaning of its own;
//! * bounds on size and depth, so that every node refuses the same certificates for being too large.
//!
//! One of the kernels ends the process on some malformed files. None of those passes here.

use pqois_witness::{Hash, keccak256};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

/// Deepest expression.
pub const MAX_DEPTH: u32 = 2_048;
/// Bytes of a certificate's declarations.
pub const MAX_SHARD_BYTES: usize = 4 << 20;
/// Digits of a numeral.
const MAX_DIGITS: usize = 1_024;

/// The axioms of Lean itself, which the genesis signature declares.
pub const LEAN_AXIOMS: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];

/// Why a certificate does not reach the kernels.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GateError {
    /// Not a line of the format in its canonical text, by number.
    Malformed(usize),
    TooLarge,
    /// A declaration of a kind certificates do not have: an axiom, an opaque or unsafe constant.
    NotAllowed(String),
    /// A name declared twice.
    Redeclared(String),
    /// A name that means something to a kernel by itself.
    Reserved(String),
    /// A declaration mentions a constant that is not declared before it.
    Ungrounded(String),
    /// The certificate names a constant it does not declare, or one of another kind.
    Missing(String),
}

pub type NameId = u32;
pub type LevelId = u32;
pub type ExprId = u32;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Name {
    Anonymous,
    Str(NameId, String),
    Num(NameId, u32),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Level {
    Zero,
    Succ(LevelId),
    Max(LevelId, LevelId),
    IMax(LevelId, LevelId),
    Param(NameId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Binder {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Expr {
    Var(u16),
    Sort(LevelId),
    Const(NameId, Vec<LevelId>),
    App(ExprId, ExprId),
    Lam(NameId, ExprId, ExprId, Binder),
    Pi(NameId, ExprId, ExprId, Binder),
    /// Name, type, value, body.
    Let(NameId, ExprId, ExprId, ExprId),
    /// Structure, field, term.
    Proj(NameId, u16, ExprId),
    /// A numeral, in decimal.
    Nat(String),
    /// Text, which the genesis signature alone may have.
    Str(String),
}

impl Expr {
    pub(crate) fn children(&self) -> impl Iterator<Item = ExprId> {
        let (a, b, c) = match *self {
            Self::App(a, b) | Self::Lam(_, a, b, _) | Self::Pi(_, a, b, _) => (Some(a), Some(b), None),
            Self::Let(_, a, b, c) => (Some(a), Some(b), Some(c)),
            Self::Proj(_, _, a) => (Some(a), None, None),
            Self::Var(_) | Self::Sort(_) | Self::Const(..) | Self::Nat(_) | Self::Str(_) => (None, None, None),
        };
        [a, b, c].into_iter().flatten()
    }
}

/// What the chain asks of a declared constant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Constant {
    /// Type and value.
    Definition(ExprId, ExprId),
    Theorem(ExprId, ExprId),
    /// Its type.
    Constructor(ExprId),
    Other,
}

/// An export file as far as it goes: tables of names, universe levels and expressions, each entry written
/// once, and the constants declared.
#[derive(Clone)]
pub struct Export {
    text: String,
    names: Vec<Name>,
    levels: Vec<Level>,
    exprs: Vec<Expr>,
    name_ids: HashMap<Name, NameId>,
    level_ids: HashMap<Level, LevelId>,
    expr_ids: HashMap<Expr, ExprId>,
    dotted: Vec<String>,
    depth: Vec<u32>,
    /// Expressions all of whose constants are declared.
    grounded: Vec<bool>,
    constants: HashMap<NameId, Constant>,
}

/// Whether a name belongs to a kernel: numerals, strings and quotients are built in, and so are the
/// operations on numerals. The genesis signature declares those a certificate may use.
fn reserved(name: &str) -> bool {
    const FAMILIES: [&str; 6] = ["Nat", "String", "Char", "Quot", "Bool", "List"];
    const NAMES: [&str; 5] = ["eagerReduce", "sorryAx", "Eq", "False", "Lean.trustCompiler"];
    let is_op = |rest: &str| {
        ["", "zero", "succ", "rec", "add", "sub", "mul", "pow", "div", "mod", "gcd", "beq", "ble", "land", "lor", "xor"]
            .contains(&rest)
            || ["shiftLeft", "shiftRight", "log2", "pred", "ofNat", "ofList", "mk", "lift", "ind", "sound", "true"]
                .contains(&rest)
            || ["false", "nil", "cons", "utf8Encode"].contains(&rest)
    };
    let (family, rest) = name.split_once('.').unwrap_or((name, ""));
    NAMES.contains(&name)
        || LEAN_AXIOMS.contains(&name)
        || (FAMILIES.contains(&family) && is_op(rest))
        || name.starts_with("Lean.reduce")
        || name.starts_with("Lean.ofReduce")
}

// ----- the records of the format, their fields in the order the exporter writes them -----

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct StrRecord {
    pre: NameId,
    str: String,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct NumRecord {
    i: u32,
    pre: NameId,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct AppRecord {
    arg: ExprId,
    r#fn: ExprId,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ConstRecord {
    name: NameId,
    us: Vec<LevelId>,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct BindRecord {
    binder_info: Binder,
    body: ExprId,
    name: NameId,
    r#type: ExprId,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct LetRecord {
    body: ExprId,
    name: NameId,
    nondep: bool,
    r#type: ExprId,
    value: ExprId,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct ProjRecord {
    idx: u16,
    r#struct: ExprId,
    type_name: NameId,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct AxiomRecord {
    is_unsafe: bool,
    level_params: Vec<NameId>,
    name: NameId,
    r#type: ExprId,
}
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
enum Hints {
    Opaque,
    Abbrev,
    Regular(u32),
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct DefRecord {
    all: Vec<NameId>,
    hints: Hints,
    level_params: Vec<NameId>,
    name: NameId,
    safety: String,
    r#type: ExprId,
    value: ExprId,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct OpaqueRecord {
    all: Vec<NameId>,
    is_unsafe: bool,
    level_params: Vec<NameId>,
    name: NameId,
    r#type: ExprId,
    value: ExprId,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct ThmRecord {
    all: Vec<NameId>,
    level_params: Vec<NameId>,
    name: NameId,
    r#type: ExprId,
    value: ExprId,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct QuotRecord {
    kind: String,
    level_params: Vec<NameId>,
    name: NameId,
    r#type: ExprId,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct CtorRecord {
    cidx: u16,
    induct: NameId,
    is_unsafe: bool,
    level_params: Vec<NameId>,
    name: NameId,
    num_fields: u16,
    num_params: u16,
    r#type: ExprId,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct RuleRecord {
    ctor: NameId,
    nfields: u16,
    rhs: ExprId,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct RecRecord {
    all: Vec<NameId>,
    is_unsafe: bool,
    k: bool,
    level_params: Vec<NameId>,
    name: NameId,
    num_indices: u16,
    num_minors: u16,
    num_motives: u16,
    num_params: u16,
    rules: Vec<RuleRecord>,
    r#type: ExprId,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct TypeRecord {
    all: Vec<NameId>,
    ctors: Vec<NameId>,
    is_rec: bool,
    is_reflexive: bool,
    is_unsafe: bool,
    level_params: Vec<NameId>,
    name: NameId,
    num_indices: u16,
    num_nested: u16,
    num_params: u16,
    r#type: ExprId,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct InductiveRecord {
    ctors: Vec<CtorRecord>,
    recs: Vec<RecRecord>,
    types: Vec<TypeRecord>,
}

/// A line that adds a name.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields, untagged)]
enum NameLine {
    Str { r#in: NameId, str: StrRecord },
    Num { r#in: NameId, num: NumRecord },
}
/// A line that adds a universe level.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields, untagged)]
enum LevelLine {
    Succ { il: LevelId, succ: LevelId },
    Max { il: LevelId, max: [LevelId; 2] },
    IMax { il: LevelId, imax: [LevelId; 2] },
    Param { il: LevelId, param: NameId },
}
/// A line that adds an expression.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields, untagged)]
enum ExprLine {
    App { app: AppRecord, ie: ExprId },
    Var { bvar: u16, ie: ExprId },
    Const { r#const: ConstRecord, ie: ExprId },
    #[serde(rename_all = "camelCase")]
    Pi { forall_e: BindRecord, ie: ExprId },
    Lam { ie: ExprId, lam: BindRecord },
    #[serde(rename_all = "camelCase")]
    Let { ie: ExprId, let_e: LetRecord },
    #[serde(rename_all = "camelCase")]
    Nat { ie: ExprId, nat_val: String },
    #[serde(rename_all = "camelCase")]
    Str { ie: ExprId, str_val: String },
    Proj { ie: ExprId, proj: ProjRecord },
    Sort { ie: ExprId, sort: LevelId },
}
/// A line that declares something.
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
enum Declaration {
    Thm(ThmRecord),
    Def(DefRecord),
    Inductive(InductiveRecord),
    Axiom(AxiomRecord),
    Quot(QuotRecord),
    Opaque(OpaqueRecord),
}

/// What the gate looks at in a declaration.
#[derive(Default)]
struct Outline<'a> {
    declared: Vec<(NameId, Constant)>,
    exprs: Vec<ExprId>,
    /// Other names in it.
    names: Vec<NameId>,
    parameters: Vec<&'a [NameId]>,
    /// Whether it is of a kind that a certificate may have.
    allowed: bool,
}

impl Declaration {
    fn outline(&self) -> Outline<'_> {
        let one = |name, constant, exprs, parameters, names, allowed| Outline {
            declared: vec![(name, constant)],
            exprs,
            names,
            parameters: vec![parameters],
            allowed,
        };
        match self {
            Self::Thm(t) => {
                let c = Constant::Theorem(t.r#type, t.value);
                one(t.name, c, vec![t.r#type, t.value], &t.level_params, t.all.clone(), true)
            }
            Self::Def(d) => {
                let c = Constant::Definition(d.r#type, d.value);
                one(d.name, c, vec![d.r#type, d.value], &d.level_params, d.all.clone(), d.safety == "safe")
            }
            Self::Axiom(a) => one(a.name, Constant::Other, vec![a.r#type], &a.level_params, vec![], false),
            Self::Quot(q) => one(q.name, Constant::Other, vec![q.r#type], &q.level_params, vec![], false),
            Self::Opaque(p) => {
                one(p.name, Constant::Other, vec![p.r#type, p.value], &p.level_params, p.all.clone(), false)
            }
            Self::Inductive(i) => {
                let mut o = Outline { allowed: true, ..Outline::default() };
                for t in &i.types {
                    o.declared.push((t.name, Constant::Other));
                    o.exprs.push(t.r#type);
                    o.names.extend(t.all.iter().chain(&t.ctors));
                    o.parameters.push(&t.level_params);
                    o.allowed &= !t.is_unsafe;
                }
                for c in &i.ctors {
                    o.declared.push((c.name, Constant::Constructor(c.r#type)));
                    o.exprs.push(c.r#type);
                    o.names.push(c.induct);
                    o.parameters.push(&c.level_params);
                    o.allowed &= !c.is_unsafe;
                }
                for r in &i.recs {
                    o.declared.push((r.name, Constant::Other));
                    o.exprs.push(r.r#type);
                    o.exprs.extend(r.rules.iter().map(|x| x.rhs));
                    o.names.extend(r.all.iter().copied().chain(r.rules.iter().map(|x| x.ctor)));
                    o.parameters.push(&r.level_params);
                    o.allowed &= !r.is_unsafe;
                }
                o
            }
        }
    }
}

impl Export {
    /// Read the genesis signature, which may declare Lean's axioms, its quotients, opaque constants and
    /// reserved names, and may have strings.
    pub fn genesis(text: &str) -> Result<Self, GateError> {
        let (meta, rest) = text.split_once('\n').ok_or(GateError::Malformed(1))?;
        if !meta.starts_with("{\"meta\":{\"exporter\":{\"name\":\"lean4export\",") {
            return Err(GateError::Malformed(1));
        }
        let mut e = Self {
            text: format!("{meta}\n"),
            names: vec![Name::Anonymous],
            levels: vec![Level::Zero],
            exprs: vec![],
            name_ids: HashMap::from([(Name::Anonymous, 0)]),
            level_ids: HashMap::from([(Level::Zero, 0)]),
            expr_ids: HashMap::new(),
            dotted: vec![String::new()],
            depth: vec![],
            grounded: vec![],
            constants: HashMap::new(),
        };
        e.read(rest, true)?;
        Ok(e)
    }

    /// Append a certificate's declarations.
    pub fn extend(&mut self, shard: &str) -> Result<(), GateError> {
        if shard.len() > MAX_SHARD_BYTES {
            return Err(GateError::TooLarge);
        }
        self.read(shard, false)
    }

    /// The file, as both kernels get it.
    pub fn text(&self) -> &str {
        &self.text
    }

    fn read(&mut self, text: &str, genesis: bool) -> Result<(), GateError> {
        if !text.is_empty() && !text.ends_with('\n') {
            return Err(GateError::Malformed(text.lines().count()));
        }
        for (i, line) in text.split_terminator('\n').enumerate() {
            let start = self.text.len();
            self.line(line, genesis).ok_or(GateError::Malformed(i + 1))??;
            // What was read of the line, written out again, if it said anything new.
            if self.text[start..].strip_suffix('\n') != Some(line) {
                return Err(GateError::Malformed(i + 1));
            }
        }
        Ok(())
    }

    /// `None`: not a line of the format.
    fn line(&mut self, line: &str, genesis: bool) -> Option<Result<(), GateError>> {
        if line.contains("\"in\":") {
            self.name(match serde_json::from_str(line).ok()? {
                NameLine::Str { str: s, .. } => Name::Str(s.pre, s.str),
                NameLine::Num { num: n, .. } => Name::Num(n.pre, n.i),
            })?;
        } else if line.contains("\"il\":") {
            self.level(match serde_json::from_str(line).ok()? {
                LevelLine::Succ { succ, .. } => Level::Succ(succ),
                LevelLine::Max { max: [a, b], .. } => Level::Max(a, b),
                LevelLine::IMax { imax: [a, b], .. } => Level::IMax(a, b),
                LevelLine::Param { param, .. } => Level::Param(param),
            })?;
        } else if line.contains("\"ie\":") {
            let e = match serde_json::from_str(line).ok()? {
                ExprLine::App { app: a, .. } => Expr::App(a.r#fn, a.arg),
                ExprLine::Var { bvar, .. } => Expr::Var(bvar),
                ExprLine::Const { r#const: c, .. } => Expr::Const(c.name, c.us),
                ExprLine::Pi { forall_e: b, .. } => Expr::Pi(b.name, b.r#type, b.body, b.binder_info),
                ExprLine::Lam { lam: b, .. } => Expr::Lam(b.name, b.r#type, b.body, b.binder_info),
                ExprLine::Let { let_e: l, .. } => Expr::Let(l.name, l.r#type, l.value, l.body),
                ExprLine::Nat { nat_val, .. } if nat_val.len() > MAX_DIGITS => return Some(Err(GateError::TooLarge)),
                ExprLine::Nat { nat_val, .. } => Expr::Nat(nat_val),
                ExprLine::Str { str_val, .. } if genesis => Expr::Str(str_val),
                ExprLine::Str { .. } => return None,
                ExprLine::Proj { proj: p, .. } => Expr::Proj(p.type_name, p.idx, p.r#struct),
                ExprLine::Sort { sort, .. } => Expr::Sort(sort),
            };
            let id = self.expr(e)?;
            if self.depth[id as usize] > MAX_DEPTH {
                return Some(Err(GateError::TooLarge));
            }
        } else {
            return self.declare(&serde_json::from_str(line).ok()?, genesis);
        }
        Some(Ok(()))
    }

    fn declare(&mut self, d: &Declaration, genesis: bool) -> Option<Result<(), GateError>> {
        let o = d.outline();
        let first = self.dotted.get(o.declared.first()?.0 as usize)?.clone();
        let of_genesis = match d {
            Declaration::Axiom(a) => !a.is_unsafe && LEAN_AXIOMS.contains(&first.as_str()),
            Declaration::Opaque(p) => !p.is_unsafe,
            _ => matches!(d, Declaration::Quot(_)),
        };
        if !(o.allowed || genesis && of_genesis) {
            return Some(Err(GateError::NotAllowed(first)));
        }
        let parameters = o.parameters.iter().all(|ps| {
            let distinct: HashSet<_> = ps.iter().collect();
            distinct.len() == ps.len() && ps.iter().all(|p| self.level_ids.contains_key(&Level::Param(*p)))
        });
        let named = |n: &NameId| (*n as usize) < self.names.len();
        if !parameters
            || !o.exprs.iter().all(|e| (*e as usize) < self.exprs.len())
            || !o.names.iter().chain(o.declared.iter().map(|(n, _)| n)).all(named)
        {
            return None;
        }
        // Only the members of an inductive declaration may mention each other.
        let inductive = matches!(d, Declaration::Inductive(_));
        if !inductive && let Err(e) = self.ground(&o.exprs) {
            return Some(Err(e));
        }
        for (n, c) in o.declared {
            let name = self.dotted[n as usize].clone();
            if !genesis && reserved(&name) {
                return Some(Err(GateError::Reserved(name)));
            }
            if n == 0 || self.constants.insert(n, c).is_some() {
                return Some(Err(GateError::Redeclared(name)));
            }
        }
        if let Err(e) = self.ground(&o.exprs) {
            return Some(Err(e));
        }
        if let Some(n) = o.names.iter().find(|n| !self.constants.contains_key(n)) {
            return Some(Err(GateError::Ungrounded(self.dotted[*n as usize].clone())));
        }
        self.write(d)?;
        Some(Ok(()))
    }

    fn write(&mut self, line: &impl Serialize) -> Option<()> {
        self.text.push_str(&serde_json::to_string(line).ok()?);
        self.text.push('\n');
        Some(())
    }

    /// Whether the expressions mention only what is declared.
    fn ground(&mut self, exprs: &[ExprId]) -> Result<(), GateError> {
        exprs.iter().try_for_each(|e| {
            self.is_grounded(*e).map_err(|n| GateError::Ungrounded(self.dotted[n as usize].clone()))
        })
    }

    /// Fails with a constant of the expression that is not declared. An expression that passes always will.
    fn is_grounded(&mut self, e: ExprId) -> Result<(), NameId> {
        if self.grounded[e as usize] {
            return Ok(());
        }
        let expr = self.exprs[e as usize].clone();
        if let Expr::Const(n, _) | Expr::Proj(n, ..) = &expr
            && !self.constants.contains_key(n)
        {
            return Err(*n);
        }
        expr.children().try_for_each(|c| self.is_grounded(c))?;
        self.grounded[e as usize] = true;
        Ok(())
    }

    // ----- entries, each written once -----

    fn name(&mut self, n: Name) -> Option<NameId> {
        if let Some(id) = self.name_ids.get(&n) {
            return Some(*id);
        }
        let id = self.names.len() as u32;
        let (pre, last, line) = match &n {
            // A component has no dot and is not a number, so the text of a name says which name it is.
            Name::Str(pre, s) => {
                let odd = s.is_empty() || s.contains(|c: char| c == '.' || c.is_control());
                if odd || s.bytes().all(|b| b.is_ascii_digit()) {
                    return None;
                }
                (*pre, s.clone(), NameLine::Str { r#in: id, str: StrRecord { pre: *pre, str: s.clone() } })
            }
            Name::Num(pre, i) => (*pre, i.to_string(), NameLine::Num { r#in: id, num: NumRecord { i: *i, pre: *pre } }),
            Name::Anonymous => return Some(0),
        };
        let pre = self.dotted.get(pre as usize)?;
        let dotted = if pre.is_empty() { last } else { format!("{pre}.{last}") };
        self.write(&line)?;
        self.dotted.push(dotted);
        self.names.push(n.clone());
        self.name_ids.insert(n, id);
        Some(id)
    }

    fn level(&mut self, l: Level) -> Option<LevelId> {
        if let Some(id) = self.level_ids.get(&l) {
            return Some(*id);
        }
        let il = self.levels.len() as u32;
        let (named, below, line) = match l {
            Level::Zero => return Some(0),
            Level::Succ(a) => (0, a, LevelLine::Succ { il, succ: a }),
            Level::Max(a, b) => (0, a.max(b), LevelLine::Max { il, max: [a, b] }),
            Level::IMax(a, b) => (0, a.max(b), LevelLine::IMax { il, imax: [a, b] }),
            Level::Param(n) => (n, 0, LevelLine::Param { il, param: n }),
        };
        if below >= il || named as usize >= self.names.len() {
            return None;
        }
        self.write(&line)?;
        self.levels.push(l.clone());
        self.level_ids.insert(l, il);
        Some(il)
    }

    /// The expression's place in the file, written there if it is new. `None` when it mentions an entry
    /// that is not there, or a numeral not in its one form.
    pub fn expr(&mut self, e: Expr) -> Option<ExprId> {
        if let Some(id) = self.expr_ids.get(&e) {
            return Some(*id);
        }
        let ie = self.exprs.len() as u32;
        let depth = e.children().try_fold(0, |d, c| Some(self.depth.get(c as usize)?.max(&d) + 1))?;
        let bind = |name, r#type, body, binder_info| BindRecord { binder_info, body, name, r#type };
        let (named, line) = match e.clone() {
            Expr::Var(bvar) => (0, ExprLine::Var { bvar, ie }),
            Expr::Sort(sort) if (sort as usize) < self.levels.len() => (0, ExprLine::Sort { ie, sort }),
            Expr::Const(name, us) if us.iter().all(|u| (*u as usize) < self.levels.len()) => {
                (name, ExprLine::Const { r#const: ConstRecord { name, us }, ie })
            }
            Expr::App(f, arg) => (0, ExprLine::App { app: AppRecord { arg, r#fn: f }, ie }),
            Expr::Lam(n, t, b, i) => (n, ExprLine::Lam { ie, lam: bind(n, t, b, i) }),
            Expr::Pi(n, t, b, i) => (n, ExprLine::Pi { forall_e: bind(n, t, b, i), ie }),
            Expr::Let(name, r#type, value, body) => {
                (name, ExprLine::Let { ie, let_e: LetRecord { body, name, nondep: false, r#type, value } })
            }
            Expr::Proj(type_name, idx, r#struct) => {
                (type_name, ExprLine::Proj { ie, proj: ProjRecord { idx, r#struct, type_name } })
            }
            Expr::Nat(n) if n == "0" || !n.starts_with('0') && !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) => {
                (0, ExprLine::Nat { ie, nat_val: n })
            }
            Expr::Str(s) => (0, ExprLine::Str { ie, str_val: s }),
            Expr::Sort(_) | Expr::Const(..) | Expr::Nat(_) => return None,
        };
        if named as usize >= self.names.len() {
            return None;
        }
        self.write(&line)?;
        self.depth.push(depth);
        self.grounded.push(false);
        self.exprs.push(e.clone());
        self.expr_ids.insert(e, ie);
        Some(ie)
    }

    // ----- what the chain looks up, and what it writes itself -----

    /// The name with this text, if the file has it.
    pub fn find(&self, dotted: &str) -> Option<NameId> {
        self.dotted.iter().position(|d| d == dotted).map(|i| i as u32)
    }
    pub fn dotted(&self, n: NameId) -> &str {
        &self.dotted[n as usize]
    }
    pub fn constant(&self, n: NameId) -> Option<&Constant> {
        self.constants.get(&n)
    }
    pub fn node(&self, e: ExprId) -> &Expr {
        &self.exprs[e as usize]
    }
    /// The level zero, and one.
    pub fn level_one(&mut self) -> Option<LevelId> {
        self.level(Level::Succ(0))
    }

    /// Declare a theorem of the chain's own, named by the number zero alone.
    pub fn conclude(&mut self, ty: ExprId, proof: ExprId) -> Option<()> {
        let name = self.name(Name::Num(0, 0))?;
        let t = ThmRecord { all: vec![name], level_params: vec![], name, r#type: ty, value: proof };
        self.declare(&Declaration::Thm(t), false)?.ok()
    }

    /// Digest of a closed expression: what it says, without the names of its bound variables, and wherever
    /// in a file it stands.
    pub fn digest(&self, e: ExprId) -> Hash {
        self.digest_with(e, &mut HashMap::new())
    }

    fn level_text(&self, l: LevelId) -> String {
        match &self.levels[l as usize] {
            Level::Zero => "0".into(),
            Level::Succ(a) => format!("s({})", self.level_text(*a)),
            Level::Max(a, b) => format!("m({},{})", self.level_text(*a), self.level_text(*b)),
            Level::IMax(a, b) => format!("i({},{})", self.level_text(*a), self.level_text(*b)),
            Level::Param(n) => format!("p({})", self.dotted(*n)),
        }
    }

    fn digest_with(&self, e: ExprId, memo: &mut HashMap<ExprId, Hash>) -> Hash {
        if let Some(h) = memo.get(&e) {
            return *h;
        }
        let expr = self.node(e);
        let head = match expr {
            Expr::Var(i) => format!("v{i}"),
            Expr::Sort(l) => format!("s{}", self.level_text(*l)),
            Expr::Const(n, us) => {
                let us: Vec<String> = us.iter().map(|u| self.level_text(*u)).collect();
                format!("c{} {}", self.dotted(*n), us.join(" "))
            }
            Expr::App(..) => "a".into(),
            Expr::Lam(..) => "l".into(),
            Expr::Pi(..) => "p".into(),
            Expr::Let(..) => "e".into(),
            Expr::Proj(n, i, _) => format!("j{} {i}", self.dotted(*n)),
            Expr::Nat(n) => format!("n{n}"),
            Expr::Str(s) => format!("t{s}"),
        };
        let below: Vec<u8> = expr.children().flat_map(|c| self.digest_with(c, memo)).collect();
        let h = keccak256(&[b"pqois/v1/kernel/expr", &(head.len() as u32).to_le_bytes(), head.as_bytes(), &below]);
        memo.insert(e, h);
        h
    }

    /// Whether bound variable `var`, counted from outside the expression, occurs in it.
    pub fn occurs(&self, e: ExprId, var: u16) -> bool {
        fn go(x: &Export, e: ExprId, var: u16, seen: &mut HashSet<(ExprId, u16)>) -> bool {
            if !seen.insert((e, var)) {
                return false;
            }
            let Some(under) = var.checked_add(1) else { return true };
            match *x.node(e) {
                Expr::Var(i) => i == var,
                Expr::App(a, b) => go(x, a, var, seen) || go(x, b, var, seen),
                Expr::Lam(_, a, b, _) | Expr::Pi(_, a, b, _) => go(x, a, var, seen) || go(x, b, under, seen),
                Expr::Let(_, a, b, c) => go(x, a, var, seen) || go(x, b, var, seen) || go(x, c, under, seen),
                Expr::Proj(_, _, a) => go(x, a, var, seen),
                Expr::Sort(_) | Expr::Const(..) | Expr::Nat(_) | Expr::Str(_) => false,
            }
        }
        go(self, e, var, &mut HashSet::new())
    }
}
