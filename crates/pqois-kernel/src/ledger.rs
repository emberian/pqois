//! The ledger: opening cells, changing what runs them, and stitching their steps together.
//!
//! The witnesses seal one digest for each `(cell, sequence)`. Everything else here is a function of
//! what was sealed, which any node computes alike.

use crate::cell::{
    Identity, Offer, Opening, Refusal, State, SymbolicCell, Turn, UPGRADE_CONTEXT, Upgrade, asset_symbol, balances,
    broken_port, bundle_digest, signature_slots, state_root,
};
use crate::certificate::{Admission, Admitted, check_transport};
use crate::program::{Implementation, MAX_PORTS, MAX_TAPE, Oracle, Store, Tape, Tapes, Tm, read_state, state_satisfies};
use crate::signature::SIGNATURE_WORDS;
use crate::theory::{ExitRule, GENESIS_ROOT, PortKind};
use crate::word::{self, Word};
use pqois_witness::commit::{
    Descriptor, HandoverVerifier, Outcome, PanelVoteEvidence, SelfContainedReceipt, Statement,
    verify_interior_panel_outcome,
};
use pqois_witness::{CellId, Hash, InstanceId, keccak256};
use std::collections::{BTreeMap, BTreeSet};

/// What the witnesses said about the steps of a bundle.
#[allow(clippy::large_enum_variant)]
pub enum Seals<'a> {
    /// One authority seals every step in one block, so all of them or none.
    Local(&'a SelfContainedReceipt),
    /// Each cell's own authority seals its step, bound to a transaction that the arbiters decide.
    Arbitrated(Arbitrated<'a>),
}

/// Evidence for a step across authorities, by the arbiter-chain atomic commit of `pqois-witness`.
#[derive(Clone, Copy)]
pub struct Arbitrated<'a> {
    pub descriptor: &'a Descriptor,
    /// Each cell's sealed step.
    pub seals: &'a BTreeMap<CellId, SelfContainedReceipt>,
    /// Each participant's `Confirmed` receipt. Needed for a commit.
    pub confirmations: &'a BTreeMap<InstanceId, SelfContainedReceipt>,
    /// Every arbiter's outcome receipt.
    pub outcomes: &'a BTreeMap<InstanceId, PanelVoteEvidence>,
}

/// The digest sealed for each step of a bundle under one authority. It binds the whole bundle: a reader
/// of one cell sees that its step is part of something.
pub fn sealed_bundle_digest(turns: &[Turn], index: usize) -> Hash {
    let bundle = bundle_digest(turns);
    let all: Vec<u8> = turns.iter().flat_map(|t| t.digest(bundle)).collect();
    keccak256(&[b"pqois/v1/kernel/sealed-turn", &(index as u32).to_le_bytes(), &all])
}

/// The digest sealed for a step that takes effect when transaction `tx_id` commits. `turn` is the step's
/// [`Turn::digest`] in its bundle.
pub fn sealed_arbitrated_digest(turn: &Hash, tx_id: &Hash) -> Hash {
    keccak256(&[b"pqois/v1/kernel/sealed-arbitrated-turn", turn, tx_id])
}

/// The cells and ports among which each asset moved, and that the kernel composed their floors for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transport {
    pub assets: BTreeMap<Hash, Vec<(CellId, u32)>>,
}

/// What an opened cell issues: the port and the nonce of the asset's symbol.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Issue {
    pub port: usize,
    pub nonce: Hash,
}

#[derive(Default)]
pub struct Ledger {
    cells: BTreeMap<CellId, SymbolicCell>,
    supply: BTreeMap<Hash, Word>,
}

/// The state of a cell that runs `program` in the logical state `words`.
fn keep(program: &Implementation, ports: &[PortKind], words: Vec<Word>, blinding: Word) -> State {
    match program.store {
        Store::Opened => State::Open(words),
        Store::Committed => {
            let held = balances(ports, read_state(&program.view, &words));
            State::Committed { root: state_root(blinding, &words), held }
        }
    }
}

/// Whether a map writes every word of a state where it was.
fn leaves_in_place(map: &[Tm], width: u32) -> bool {
    let same = |(i, t): (usize, &Tm)| {
        matches!(t, Tm::Read(Tape::Pre, at) if **at == Tm::Lit(Word::from(i as u64)))
    };
    map.len() == width as usize && map.iter().enumerate().all(same)
}

fn verify_seal(id: &Identity, cell: CellId, seq: u64, digest: Hash, r: &SelfContainedReceipt) -> Result<(), Refusal> {
    let expected = Statement::Sealed { cell, seq, digest };
    HandoverVerifier::verify_self_contained(&id.authority.checkpoint, id.authority.rule, r, &expected)?;
    Ok(())
}

impl Ledger {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn cell(&self, id: &CellId) -> Option<&SymbolicCell> {
        self.cells.get(id)
    }
    pub fn supply(&self, asset: &Hash) -> Word {
        self.supply.get(asset).cloned().unwrap_or_default()
    }

    /// Whether the cells hold, of every asset, exactly what was issued.
    pub fn supply_holds(&self) -> bool {
        let mut held: BTreeMap<Hash, Vec<Word>> = BTreeMap::new();
        for c in self.cells.values() {
            for (p, b) in c.identity.ports.iter().zip(c.held()) {
                if p.kind == PortKind::Asset {
                    held.entry(p.symbol).or_default().push(b);
                }
            }
        }
        held.iter().all(|(a, h)| word::sum(h.iter().copied()) == (0, self.supply(a)))
            && self.supply.keys().all(|a| held.contains_key(a))
    }

    fn get(&self, id: &CellId) -> Result<&SymbolicCell, Refusal> {
        self.cells.get(id).ok_or(Refusal::UnknownCell(*id))
    }

    /// Open a cell on an admission of its first implementation. What it holds at first it issues, for all
    /// to see. The blinding word is zero for an implementation that keeps its state open.
    pub fn open(
        &mut self,
        identity: Identity,
        admission: &Admission,
        state: Opening,
        issues: &[Issue],
    ) -> Result<CellId, Refusal> {
        if identity.genesis_env_root != GENESIS_ROOT {
            return Err(Refusal::ForeignSignature);
        }
        let free = identity.fire_exit.rule == ExitRule::Free;
        if identity.ports.is_empty()
            || identity.ports.len() > MAX_PORTS
            || free != identity.fire_exit.home.is_some()
            || identity.offers.is_some_and(|o| !(1..100).contains(&o.least_gain))
        {
            return Err(Refusal::BadIdentity);
        }
        // Emptying a cell must be able to end: its home takes assets under the same symbols.
        if let Some(home) = &identity.fire_exit.home {
            let home = self.get(home)?;
            let takes = |s: &Hash| home.identity.ports.iter().any(|p| p.kind == PortKind::Asset && p.symbol == *s);
            if !identity.ports.iter().all(|p| p.kind != PortKind::Asset || takes(&p.symbol)) {
                return Err(Refusal::BadIdentity);
            }
        }
        let id = identity.cell_id();
        if self.cells.contains_key(&id) {
            return Err(Refusal::CellExists);
        }
        let running = admission.check(&identity.kinds(), identity.fire_exit.rule)?;
        if let Some(l) = running.trust().difference(&identity.trust_basis).next() {
            return Err(Refusal::TrustNotPermitted { cell: id, label: *l });
        }
        let program = running.program();
        let Opening { blinding, words } = state;
        let blinded = program.store == Store::Opened && !blinding.is_zero();
        if words.len() != program.width as usize || blinded || !state_satisfies(&program.invariant, &words) {
            return Err(Refusal::BadState);
        }
        let mut issued: BTreeMap<Hash, Word> = BTreeMap::new();
        for (i, (p, held)) in identity.ports.iter().zip(read_state(&program.view, &words)).enumerate() {
            if p.kind != PortKind::Asset || held.is_zero() {
                continue;
            }
            let issues_it = issues
                .iter()
                .any(|s| s.port == i && asset_symbol(&identity.owner, &s.nonce) == p.symbol);
            if !issues_it || self.supply.contains_key(&p.symbol) {
                return Err(Refusal::Unissued(p.symbol));
            }
            let s = issued.entry(p.symbol).or_default();
            *s = s.checked_add(held).ok_or(Refusal::BadState)?;
        }
        self.supply.extend(issued);
        let spent = running.trust().clone();
        let state = keep(program, running.ports(), words, blinding);
        self.cells.insert(id, SymbolicCell { identity, running, generation: 0, state, seq: 0, spent });
        Ok(id)
    }

    // ----- changing what runs a cell -----

    /// The cell, if this is its next step.
    fn at(&self, cell: CellId, seq: u64, generation: u64) -> Result<&SymbolicCell, Refusal> {
        let c = self.get(&cell)?;
        if seq != c.seq {
            return Err(Refusal::WrongSequence(cell));
        }
        if generation != c.generation {
            return Err(Refusal::StaleState(cell));
        }
        Ok(c)
    }

    fn judge_upgrade(&self, u: &Upgrade) -> Result<(Admitted, State), Refusal> {
        let c = self.at(u.cell, u.seq, u.generation)?;
        if !c.identity.owner.verify(UPGRADE_CONTEXT, &u.digest(), &u.signature) {
            return Err(Refusal::NotAsked);
        }
        let next = u.admission.check(&c.identity.kinds(), c.identity.fire_exit.rule)?;
        let map = u.migration.check(&c.running, &next)?;
        let trust: BTreeSet<Hash> = next.trust().union(map.trust()).copied().collect();
        if let Some(l) = trust.difference(&c.identity.trust_basis).next() {
            return Err(Refusal::TrustNotPermitted { cell: u.cell, label: *l });
        }
        let added: BTreeSet<Hash> = trust.difference(&c.spent).copied().collect();
        if let Some(l) = added.difference(&u.labels).next() {
            return Err(Refusal::Unlabelled(*l));
        }
        if let Some(l) = u.labels.difference(&added).next() {
            return Err(Refusal::LabelNotNeeded(*l));
        }
        let (old, new) = (c.running.program(), next.program());
        let words = match (&c.state, &u.opening) {
            (State::Open(words), None) => words.clone(),
            // The same words under the same root, which nobody has to show.
            (State::Committed { .. }, None) if new.store == Store::Committed && leaves_in_place(map.terms(), old.width) => {
                return Ok((next, c.state.clone()));
            }
            (State::Committed { root, held }, Some(o)) => {
                if o.words.len() != old.width as usize || state_root(o.blinding, &o.words) != *root {
                    return Err(Refusal::NotOpened);
                }
                // The flows say what the cell holds. A state that says otherwise came in by a verifier that
                // was wrong.
                let says = balances(c.running.ports(), read_state(&old.view, &o.words));
                if let Some(port) = says.iter().zip(held).position(|(a, b)| a != b) {
                    return Err(Refusal::FloorBroken { cell: u.cell, port, resting_on: c.spent.clone() });
                }
                o.words.clone()
            }
            _ => return Err(Refusal::NotOpened),
        };
        let state = Self::rewritten(old, new, map.terms(), &words)?;
        let state = keep(new, next.ports(), state, u.blinding);
        Ok((next, state))
    }

    /// The new state is computed here, so a certificate holds whatever the state is by now. What the theorem
    /// says of it is looked at again, since the proof may rest on a labelled assumption.
    fn rewritten(old: &Implementation, new: &Implementation, map: &[Tm], words: &[Word]) -> Result<Vec<Word>, Refusal> {
        let state = read_state(map, words);
        let same = read_state(&new.view, &state) == read_state(&old.view, words);
        if same && state_satisfies(&new.invariant, &state) { Ok(state) } else { Err(Refusal::BadState) }
    }

    fn judge_offer(&self, o: &Offer) -> Result<(Admitted, State), Refusal> {
        let c = self.at(o.cell, o.seq, o.generation)?;
        let least_gain = c.identity.offers.ok_or(Refusal::NotAsked)?.least_gain;
        let next = o.admission.check(&c.identity.kinds(), c.identity.fire_exit.rule)?;
        let (old, new) = (c.running.program(), next.program());
        if !new.load().undercuts(&old.load(), least_gain) {
            return Err(Refusal::NotCheaper);
        }
        // To the theorem an external verifier always answers. A node that lacks one could not run the cell.
        if new.asks_externals() {
            return Err(Refusal::AsksExternals);
        }
        let rewrite = o.optimization.check(&c.running, &next)?;
        // Nobody answers for an assumption here, so there is none that the cell does not rest on as it runs.
        if let Some(l) = next.trust().union(rewrite.trust()).find(|l| !c.running.trust().contains(*l)) {
            return Err(Refusal::TrustNotPermitted { cell: o.cell, label: *l });
        }
        // Proved as well, but perhaps under an assumption.
        if new.store != old.store {
            return Err(Refusal::BadState);
        }
        let map = &rewrite.rewrite().map;
        let state = match &c.state {
            State::Open(words) => State::Open(Self::rewritten(old, new, map, words)?),
            State::Committed { .. } if leaves_in_place(map, old.width) => c.state.clone(),
            State::Committed { .. } => return Err(Refusal::NotOpened),
        };
        Ok((next, state))
    }

    /// Replace what runs a cell that takes offers by something cheaper. The authority says that this is the
    /// cell's next step, and nobody else says anything.
    pub fn accept(&mut self, o: &Offer, seal: &SelfContainedReceipt) -> Result<(), Refusal> {
        let judged = self.judge_offer(o)?;
        verify_seal(&self.get(&o.cell)?.identity, o.cell, o.seq, o.sealed_digest(), seal)?;
        self.install(o.cell, judged, &BTreeSet::new())
    }

    /// Pass over a sealed offer that is refused for good.
    pub fn void_offer(&mut self, o: &Offer, seal: &SelfContainedReceipt) -> Result<Refusal, Refusal> {
        let why = Self::refused_for_good(self.judge_offer(o))?;
        verify_seal(&self.get(&o.cell)?.identity, o.cell, o.seq, o.sealed_digest(), seal)?;
        self.pass(&[o.cell]);
        Ok(why)
    }

    fn refused_for_good<T>(judged: Result<T, Refusal>) -> Result<Refusal, Refusal> {
        match judged {
            Ok(_) => Err(Refusal::NotVoid),
            Err(e) if e.is_final() => Ok(e),
            Err(e) => Err(e),
        }
    }

    fn install(&mut self, cell: CellId, (next, state): (Admitted, State), labels: &BTreeSet<Hash>) -> Result<(), Refusal> {
        let c = self.cells.get_mut(&cell).ok_or(Refusal::UnknownCell(cell))?;
        c.running = next;
        c.state = state;
        c.generation += 1;
        c.seq += 1;
        c.spent.extend(labels);
        Ok(())
    }

    /// Replace what runs a cell. The authority says that this is the cell's next step, and has no say in
    /// whether it is allowed.
    pub fn upgrade(&mut self, u: &Upgrade, seal: &SelfContainedReceipt) -> Result<(), Refusal> {
        let judged = self.judge_upgrade(u)?;
        verify_seal(&self.get(&u.cell)?.identity, u.cell, u.seq, u.sealed_digest(), seal)?;
        self.install(u.cell, judged, &u.labels)
    }

    /// Pass over a sealed change that is refused for good.
    pub fn void_upgrade(&mut self, u: &Upgrade, seal: &SelfContainedReceipt) -> Result<Refusal, Refusal> {
        let why = Self::refused_for_good(self.judge_upgrade(u))?;
        verify_seal(&self.get(&u.cell)?.identity, u.cell, u.seq, u.sealed_digest(), seal)?;
        self.pass(&[u.cell]);
        Ok(why)
    }

    fn pass(&mut self, cells: &[CellId]) {
        for id in cells {
            if let Some(c) = self.cells.get_mut(id) {
                c.seq += 1;
            }
        }
    }

    // ----- steps -----

    /// Whether the steps are each allowed and together conserve every asset, seals aside.
    pub fn judge(&self, turns: &[Turn], oracle: &dyn Oracle) -> Result<Transport, Refusal> {
        self.weigh(turns, oracle).map(|(t, _)| t)
    }

    /// [`Ledger::judge`], and the states after.
    fn weigh(&self, turns: &[Turn], oracle: &dyn Oracle) -> Result<(Transport, Vec<State>), Refusal> {
        let mut cells = Vec::new();
        for t in turns {
            let c = self.get(&t.cell)?;
            if t.seq != c.seq {
                return Err(Refusal::WrongSequence(t.cell));
            }
            cells.push(c);
        }
        let distinct: BTreeSet<&CellId> = turns.iter().map(|t| &t.cell).collect();
        if turns.is_empty() || distinct.len() != turns.len() {
            return Err(Refusal::BadBundle);
        }
        for (t, c) in turns.iter().zip(&cells) {
            if t.generation != c.generation || t.pre_root != c.state.root() {
                return Err(Refusal::StaleState(t.cell));
            }
            // The lengths of the tapes are the theory's `Formed`, and a message is one it lets be sent.
            let (ports, program) = (c.running.ports(), c.running.program());
            let flows = |w: &Vec<Word>| {
                w.len() == ports.len() && w.iter().zip(ports).all(|(w, k)| *k == PortKind::Asset || w.is_zero())
            };
            let shaped = t.post.len() == program.shown()
                && flows(&t.inn)
                && flows(&t.out)
                && t.auth.len() == signature_slots(ports) * SIGNATURE_WORDS
                && t.proof.len() == program.rounds as usize + 1
                && t.proof.iter().all(|m| m.len() <= MAX_TAPE);
            if !shaped {
                return Err(Refusal::BadShape(t.cell));
            }
        }
        // What one cell's history assumes stands under what every other cell of the step takes from it.
        for (t, c) in turns.iter().zip(&cells) {
            for peer in &cells {
                if let Some(l) = peer.spent.difference(&c.identity.trust_basis).next() {
                    return Err(Refusal::TrustNotPermitted { cell: t.cell, label: *l });
                }
            }
        }
        let transport = Self::stitch_ports(turns, &cells)?;
        for (t, c) in turns.iter().zip(&cells) {
            Self::check_home(t, c, turns)?;
        }
        let bundle = bundle_digest(turns);
        let mut after = Vec::new();
        for (t, c) in turns.iter().zip(&cells) {
            let (program, context) = (c.running.program(), t.context(c.running.program().store, bundle));
            let tapes = Tapes {
                pre: &c.state.shown(),
                post: &t.post,
                inn: &t.inn,
                out: &t.out,
                ctx: &context,
                auth: &t.auth,
                messages: &t.proof,
                ..Tapes::default()
            };
            match program.accepts(&t.statement(bundle), tapes, oracle) {
                Err(_) => return Err(Refusal::EvidenceMissing(t.cell)),
                Ok(false) => return Err(Refusal::Rejected(t.cell)),
                Ok(true) => {}
            }
            // Beside being proved, the floor is looked at, as far as a step shows it: all of it between open
            // states, and that no more leaves than came in where the states are committed. This is the one
            // line of defence that no proof system and no assumption stands behind.
            let broken = |port| Refusal::FloorBroken { cell: t.cell, port, resting_on: c.spent.clone() };
            after.push(match &c.state {
                State::Open(words) => {
                    let [before, now] = [words, &t.post].map(|w| read_state(&program.view, w));
                    if let Some(port) = broken_port(c.running.ports(), t, &context, &before, &now) {
                        return Err(broken(port));
                    }
                    State::Open(t.post.clone())
                }
                State::Committed { held, .. } => {
                    let moved = |i: usize| held[i].checked_add(t.inn[i])?.checked_sub(t.out[i]);
                    let held = (0..held.len()).map(|i| moved(i).ok_or_else(|| broken(i))).collect::<Result<_, _>>()?;
                    State::Committed { root: t.post[0], held }
                }
            });
        }
        Ok((transport, after))
    }

    /// Match the cells' ports by symbol, check that each asset balances, and have the kernel compose
    /// the cells' floors at it.
    fn stitch_ports(turns: &[Turn], cells: &[&SymbolicCell]) -> Result<Transport, Refusal> {
        let mut kinds: BTreeMap<Hash, bool> = BTreeMap::new();
        let mut assets: BTreeMap<Hash, Vec<(usize, u32)>> = BTreeMap::new();
        for (n, c) in cells.iter().enumerate() {
            for (i, p) in c.identity.ports.iter().enumerate() {
                let asset = p.kind == PortKind::Asset;
                if *kinds.entry(p.symbol).or_insert(asset) != asset {
                    return Err(Refusal::PortMismatch(p.symbol));
                }
                if asset {
                    assets.entry(p.symbol).or_default().push((n, i as u32));
                }
            }
        }
        for (symbol, members) in &assets {
            let total = |f: fn(&Turn) -> &Vec<Word>| word::sum(members.iter().map(|&(n, i)| f(&turns[n])[i as usize]));
            if total(|t| &t.inn) != total(|t| &t.out) {
                return Err(Refusal::Unbalanced(*symbol));
            }
            let group: Vec<(&Admitted, u32)> = members.iter().map(|&(n, i)| (&cells[n].running, i)).collect();
            check_transport(&group).map_err(Refusal::Transport)?;
        }
        let named = |m: Vec<(usize, u32)>| m.into_iter().map(|(n, i)| (turns[n].cell, i)).collect();
        Ok(Transport { assets: assets.into_iter().map(|(s, m)| (s, named(m))).collect() })
    }

    /// Where a cell can be emptied by anyone, a step that only takes assets out is taken
    /// as that exit: it goes home, alone.
    fn check_home(t: &Turn, c: &SymbolicCell, turns: &[Turn]) -> Result<(), Refusal> {
        let Some(home) = c.identity.fire_exit.home else { return Ok(()) };
        let nothing_in = t.inn.iter().all(|w| w.is_zero());
        let something_out =
            c.identity.ports.iter().zip(&t.out).any(|(p, o)| p.kind == PortKind::Asset && !o.is_zero());
        if nothing_in && something_out && !(turns.len() == 2 && turns.iter().any(|t| t.cell == home)) {
            return Err(Refusal::NotHome(t.cell));
        }
        Ok(())
    }

    /// Verify what the witnesses said, for these steps and this outcome.
    fn verify_seals(&self, turns: &[Turn], seals: &Seals, outcome: Outcome) -> Result<(), Refusal> {
        match seals {
            Seals::Local(receipt) => {
                let mut authority = None;
                for (i, t) in turns.iter().enumerate() {
                    let c = self.get(&t.cell)?;
                    let d = c.identity.authority.digest();
                    if *authority.get_or_insert(d) != d {
                        return Err(Refusal::SeparateAuthorities);
                    }
                    // The same receipt each time, so the same block: the authority sealed all at once.
                    verify_seal(&c.identity, t.cell, t.seq, sealed_bundle_digest(turns, i), receipt)?;
                }
                Ok(())
            }
            Seals::Arbitrated(a) => {
                let f = a.descriptor;
                let bundle = bundle_digest(turns);
                let tx_id = f.validate()?;
                if f.participants.len() != turns.len() {
                    return Err(Refusal::DescriptorMismatch);
                }
                for (t, leg) in turns.iter().zip(&f.participants) {
                    let digest = t.digest(bundle);
                    let c = self.get(&t.cell)?;
                    let own = &c.identity.authority;
                    let named = |i: &InstanceId| Some((f.checkpoints.get(i)?, *f.threshold_rules.get(i)?));
                    // The descriptor's own word on who the authorities are is worth nothing: the cell
                    // says who seals it and whom it lets decide.
                    if leg.instance != own.checkpoint.instance_id()
                        || leg.object_id != t.cell
                        || leg.version != t.seq
                        || leg.commit_effect_digest != digest
                        || leg.owner_vk != c.identity.owner
                        || named(&leg.instance) != Some((&own.checkpoint, own.rule))
                    {
                        return Err(Refusal::DescriptorMismatch);
                    }
                    for arbiter in &f.arbiters {
                        let (checkpoint, rule) = named(arbiter).ok_or(Refusal::DescriptorMismatch)?;
                        let d = crate::cell::Authority { checkpoint: checkpoint.clone(), rule }.digest();
                        if !c.identity.arbiters.contains(&d) {
                            return Err(Refusal::ArbiterNotAccepted(t.cell));
                        }
                    }
                    let seal = a.seals.get(&t.cell).ok_or(Refusal::DescriptorMismatch)?;
                    verify_seal(&c.identity, t.cell, t.seq, sealed_arbitrated_digest(&digest, &tx_id), seal)?;
                }
                // The arbiter chain: every one of the `m` arbiters, each by its own signature.
                let m = f.arbiters.len();
                verify_interior_panel_outcome(f, m, 1, outcome, a.outcomes, Some(a.confirmations), false)?;
                Ok(())
            }
        }
    }

    /// **Stitch and transport.** Take a step of each of these cells at once. Nothing is agreed between
    /// them beforehand: ports are matched by symbol, and each cell keeps its own verifier, key, state
    /// format, assumptions and authority.
    pub fn stitch_and_transport(
        &mut self,
        turns: &[Turn],
        seals: &Seals,
        oracle: &dyn Oracle,
    ) -> Result<Transport, Refusal> {
        let (transport, after) = self.weigh(turns, oracle)?;
        self.verify_seals(turns, seals, Outcome::Commit)?;
        for (t, state) in turns.iter().zip(after) {
            let c = self.cells.get_mut(&t.cell).ok_or(Refusal::UnknownCell(t.cell))?;
            c.state = state;
            c.seq += 1;
        }
        Ok(transport)
    }

    /// Pass over sealed steps that are refused for good, so that a bad step costs its cells a sequence
    /// number and not their lives. Returns why they are refused.
    pub fn void_refused(&mut self, turns: &[Turn], seals: &Seals, oracle: &dyn Oracle) -> Result<Refusal, Refusal> {
        let why = Self::refused_for_good(self.judge(turns, oracle))?;
        self.verify_seals(turns, seals, Outcome::Commit)?;
        self.pass(&turns.iter().map(|t| t.cell).collect::<Vec<_>>());
        Ok(why)
    }

    /// Pass over sealed steps whose transaction the arbiters failed.
    pub fn void_failed(&mut self, turns: &[Turn], evidence: Arbitrated) -> Result<(), Refusal> {
        for t in turns {
            if self.get(&t.cell)?.seq != t.seq {
                return Err(Refusal::WrongSequence(t.cell));
            }
        }
        self.verify_seals(turns, &Seals::Arbitrated(evidence), Outcome::Fail)?;
        self.pass(&turns.iter().map(|t| t.cell).collect::<Vec<_>>());
        Ok(())
    }
}
