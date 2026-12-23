(* The state machine of a transaction with confirmations. A participant that has locked verifies the lock receipts of all participants and certifies
   that it did (Confirm). The first arbiter commits on the confirmations. A later one endorses a commit only with self-contained proofs of them. To apply a commit a participant needs its own confirmation and the arbiters'
   receipts, and no statement of another participant. In a cooperative termination it takes an outcome from another participant together with the
   arbiters' certificates and the handovers that lead to them. *)
theory Confirm_Machine
  imports Atomic_Commit_Rosters.Evidence Atomic_Commit_Rosters.Outcomes
begin

section \<open>Founding records, statements, requests, states\<close>

text \<open>The founding record. Hashes are collision-free, so a lane is its record. An instance has one anchor and one
  threshold rule, also if it is a participant and an arbiter.\<close>

datatype (dead 'x, dead 'm, dead 'd, dead 'o, dead 'w) founding = Founding
  (parts: "'x list") (arbs: "'x list")
  (anchor: "'x \<Rightarrow> ('m, 'd) entry") (rule: "'x \<Rightarrow> 'm rule")
  (obj: "'x \<Rightarrow> 'o") (ver: "'x \<Rightarrow> nat") (last_lock: "'x \<Rightarrow> nat") (owner_named: "'x \<Rightarrow> 'w") (gives: "'x \<Rightarrow> 'w")
  (deadline: nat) (may_exit: bool) (signed: "'w set")

definition wf_founding :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> bool" where
  "wf_founding F \<longleftrightarrow> distinct (parts F) \<and> parts F \<noteq> [] \<and> distinct (arbs F) \<and> arbs F \<noteq> []
     \<and> (\<forall>X \<in> set (parts F) \<union> set (arbs F). wf_roster (roster (anchor F X)) \<and> proper_rule (rule F X))
     \<and> (\<forall>X \<in> set (parts F). owner_named F X \<in> signed F)"

datatype (dead 'x, dead 'm, dead 'd, dead 'o, dead 'w) stmt =
    Locked "('x, 'm, 'd, 'o, 'w) founding"
  | Confirmed "('x, 'm, 'd, 'o, 'w) founding"          \<comment> \<open>locked, and every lock receipt verified\<close>
  | Decided "('x, 'm, 'd, 'o, 'w) founding" outcome    \<comment> \<open>\<open>Commit(T)\<close> and \<open>Fail(T)\<close> of the first arbiter\<close>
  | Endorsed "('x, 'm, 'd, 'o, 'w) founding" outcome
  | In "('x, 'm, 'd, 'o, 'w) founding" outcome          \<comment> \<open>\<open>Applied(T, o)\<close>\<close>
  | Out "('x, 'm, 'd, 'o, 'w) founding"
  | Exited "('x, 'm, 'd, 'o, 'w) founding" outcome

text \<open>The two ways of (V2) to show that a statement was made at height \<open>h\<close>: a certificate that counts under the
  newest entry, or a path under the closing digest of an earlier entry of the walk.\<close>

datatype (dead 'm, dead 'd) receipt = By_Cert "('m, 'd) entry" "('m, 'd) cert" nat | By_Path "('m, 'd) entry" nat

text \<open>A self-contained proof of a statement: handovers one after another from the checkpoint, each entry with the certificate that closes it and
  the next entry, and a certificate that counts under the last entry and covers the statement at a height. It does not refer to what the verifier has recorded.\<close>

datatype (dead 'm, dead 'd) dossier =
  Dossier (steps: "(('m, 'd) entry \<times> ('m, 'd) cert \<times> ('m, 'd) entry) list") (last_entry: "('m, 'd) entry") (last_cert: "('m, 'd) cert") (at_height: nat)

datatype (dead 'x, dead 'm, dead 'd, dead 'o, dead 'w) request =
    Lock "('x, 'm, 'd, 'o, 'w) founding"
  | Confirm "('x, 'm, 'd, 'o, 'w) founding" "'x \<Rightarrow> ('m, 'd) receipt"
  | Apply "('x, 'm, 'd, 'o, 'w) founding" outcome "'x \<Rightarrow> ('m, 'd) receipt"
  | Commit "('x, 'm, 'd, 'o, 'w) founding" "'x \<Rightarrow> ('m, 'd) receipt"
  | Decide_Fail "('x, 'm, 'd, 'o, 'w) founding"
  | Endorse "('x, 'm, 'd, 'o, 'w) founding" outcome "'x \<Rightarrow> ('m, 'd) receipt" "'x \<Rightarrow> ('m, 'd) dossier"
  | Freeze "('x, 'm, 'd, 'o, 'w) founding"
  | Exit "('x, 'm, 'd, 'o, 'w) founding" outcome "'x \<Rightarrow> outcome option \<times> ('m, 'd) receipt"
      "'x \<Rightarrow> ('m, 'd) dossier"
  | Forget "('x, 'm, 'd, 'o, 'w) founding"
  | Operate 'o 'w
  | Record 'x "'m rule" "('m, 'd) entry" "('m, 'd) cert" "('m, 'd) entry"

datatype (dead 'x, dead 'm, dead 'd, dead 'o, dead 'w) block =
  Block (requests: "('x, 'm, 'd, 'o, 'w) request list") (named: "(nat \<times> 'm roster) set")

record ('x, 'm, 'd, 'o, 'w) object =
  version :: nat
  owner :: 'w
  lock :: "('x, 'm, 'd, 'o, 'w) founding option"
  frozen :: bool
  confirmed :: bool

text \<open>The dictionaries are functions of the key, so the key alone places an entry. \<open>consumer x v\<close> is
  \<open>Some (Some F)\<close> if \<open>F\<close> consumed version \<open>v\<close>, and \<open>Some None\<close> if another operation did.
  \<open>succs X \<kappa> E\<close> is the successor recorded for the entry \<open>E\<close> of \<open>X\<close> under the rule \<open>\<kappa>\<close>.\<close>

record ('x, 'm, 'd, 'o, 'w) lane_state =
  objects :: "'o \<Rightarrow> ('x, 'm, 'd, 'o, 'w) object"
  consumer :: "'o \<Rightarrow> nat \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding option option"
  refused :: "('x, 'm, 'd, 'o, 'w) founding set"
  committed :: "('x, 'm, 'd, 'o, 'w) founding set"
  endorsed :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> outcome option"
  succs :: "'x \<Rightarrow> 'm rule \<Rightarrow> ('m, 'd) entry \<Rightarrow> ('m, 'd) entry option"

fun emits :: "('x, 'm, 'd, 'o, 'w) request \<Rightarrow> ('x, 'm, 'd, 'o, 'w) stmt option" where
  "emits (Lock F) = Some (Locked F)"
| "emits (Confirm F \<Lambda>) = Some (Confirmed F)"
| "emits (Apply F oc \<Phi>) = Some (In F oc)"
| "emits (Commit F \<Gamma>) = Some (Decided F Com)"
| "emits (Decide_Fail F) = Some (Decided F Fail)"
| "emits (Endorse F oc \<Psi> \<Theta>) = Some (Endorsed F oc)"
| "emits (Freeze F) = Some (Out F)"
| "emits (Exit F oc \<Omega> \<Delta>) = Some (Exited F oc)"
| "emits _ = None"

definition carries :: "('x, 'm, 'd, 'o, 'w) stmt \<Rightarrow> ('x, 'm, 'd, 'o, 'w) block \<Rightarrow> bool" where
  "carries st b \<longleftrightarrow> (\<exists>r \<in> set (requests b). emits r = Some st)"

text \<open>What arbiter \<open>R\<close> of \<open>F\<close> says for the outcome \<open>oc\<close>.\<close>

definition says :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> outcome \<Rightarrow> ('x, 'm, 'd, 'o, 'w) stmt" where
  "says F R oc = (if R = hd (arbs F) then Decided F oc else Endorsed F oc)"

section \<open>Execution of a request\<close>

locale lane_machine =
  fixes chain :: "'d \<Rightarrow> ('x, 'm, 'd, 'o, 'w) block list"
    and state :: "'d \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state"
  assumes collisions: "\<lbrakk>chain D = chain D'; state D = state D'\<rbrakk> \<Longrightarrow> D = D'"
begin

text \<open>(V1) and (V2) as the state machine checks them. These two repeat \<open>machine.counts\<close> and \<open>machine.closes\<close>; see below.\<close>

abbreviation "counts' \<equiv> machine.counts chain"
abbreviation "closes' \<equiv> machine.closes chain named"

definition walks :: "('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> 'x \<Rightarrow> 'm rule \<Rightarrow> ('m, 'd) entry \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool" where
  "walks s X \<kappa> = (\<lambda>E E'. succs s X \<kappa> E = Some E')\<^sup>*\<^sup>*"

fun shown :: "('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) stmt
    \<Rightarrow> ('m, 'd) receipt \<Rightarrow> bool" where
  "shown s F X st (By_Cert E c h) \<longleftrightarrow> walks s X (rule F X) (anchor F X) E \<and> succs s X (rule F X) E = None
     \<and> counts' (rule F X) E c \<and> length (chain (start E)) \<le> h \<and> h < length (chain (cdig c)) \<and> carries st (chain (cdig c) ! h)"
| "shown s F X st (By_Path E h) \<longleftrightarrow> walks s X (rule F X) (anchor F X) E
     \<and> (\<exists>E'. succs s X (rule F X) E = Some E' \<and> length (chain (start E)) \<le> h \<and> h < length (chain (start E'))
          \<and> carries st (chain (start E') ! h))"

definition all_locked :: "('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> ('x \<Rightarrow> ('m, 'd) receipt) \<Rightarrow> bool" where
  "all_locked s F \<Lambda> \<longleftrightarrow> (\<forall>X \<in> set (parts F). shown s F X (Locked F) (\<Lambda> X))"

definition all_confirmed :: "('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> ('x \<Rightarrow> ('m, 'd) receipt) \<Rightarrow> bool" where
  "all_confirmed s F \<Gamma> \<longleftrightarrow> (\<forall>X \<in> set (parts F). shown s F X (Confirmed F) (\<Gamma> X))"

text \<open>An outcome certificate for \<open>oc\<close>: a receipt of every arbiter.\<close>

definition final :: "('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> outcome
    \<Rightarrow> ('x \<Rightarrow> ('m, 'd) receipt) \<Rightarrow> bool" where
  "final s F oc \<Phi> \<longleftrightarrow> (\<forall>R \<in> set (arbs F). shown s F R (says F R oc) (\<Phi> R))"

text \<open>The check of a dossier. It does not read the state.\<close>

fun chained :: "'m rule \<Rightarrow> ('m, 'd) entry \<Rightarrow> (('m, 'd) entry \<times> ('m, 'd) cert \<times> ('m, 'd) entry) list \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool" where
  "chained \<kappa> A [] E \<longleftrightarrow> A = E"
| "chained \<kappa> A ((E0, c, E1) # l) E \<longleftrightarrow> E0 = A \<and> counts' \<kappa> E0 c \<and> closes' c E1 \<and> chained \<kappa> E1 l E"

definition cited :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) stmt \<Rightarrow> ('m, 'd) dossier \<Rightarrow> bool" where
  "cited F X st \<delta> \<longleftrightarrow> chained (rule F X) (anchor F X) (steps \<delta>) (last_entry \<delta>) \<and> counts' (rule F X) (last_entry \<delta>) (last_cert \<delta>)
     \<and> length (chain (start (last_entry \<delta>))) \<le> at_height \<delta> \<and> at_height \<delta> < length (chain (cdig (last_cert \<delta>)))
     \<and> carries st (chain (cdig (last_cert \<delta>)) ! at_height \<delta>)"

definition other_out :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> outcome option \<Rightarrow> ('x, 'm, 'd, 'o, 'w) stmt" where
  "other_out F v = (case v of None \<Rightarrow> Out F | Some oc \<Rightarrow> In F oc)"

definition exit_shown :: "('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> outcome
    \<Rightarrow> ('x \<Rightarrow> outcome option \<times> ('m, 'd) receipt) \<Rightarrow> ('x \<Rightarrow> ('m, 'd) dossier) \<Rightarrow> bool" where
  "exit_shown s I F oc \<Omega> \<Delta> \<longleftrightarrow>
     (\<forall>J \<in> set (parts F) - {I}. shown s F J (other_out F (fst (\<Omega> J))) (snd (\<Omega> J)))
     \<and> (if \<forall>J \<in> set (parts F) - {I}. fst (\<Omega> J) = None then oc = Fail
        else (\<exists>J \<in> set (parts F) - {I}. fst (\<Omega> J) = Some oc) \<and> (\<forall>R \<in> set (arbs F). cited F R (says F R oc) (\<Delta> R)))"

text \<open>The effect of an application of \<open>F\<close> at \<open>I\<close>: the object is free at version \<open>v + 1\<close>, the lane is written
  as the consumer of \<open>v\<close> whatever stood there, and \<open>Com\<close> gives the object to its new owner.\<close>

definition release :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> outcome \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state
    \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state" where
  "release F I oc s = s
     \<lparr>objects := (objects s)(obj F I := \<lparr>version = Suc (ver F I),
         owner = (if oc = Com then gives F I else owner (objects s (obj F I))), lock = None, frozen = False, confirmed = False\<rparr>),
      consumer := (consumer s)(obj F I := (consumer s (obj F I))(ver F I := Some (Some F)))\<rparr>"

fun exec :: "'x \<Rightarrow> nat \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> ('x, 'm, 'd, 'o, 'w) request
    \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state option" where
  "exec I h s (Lock F) =
     (let x = objects s (obj F I) in
      if wf_founding F \<and> I \<in> set (parts F) \<and> owner x \<in> signed F \<and> h < last_lock F I \<and> lock x = None
        \<and> version x = ver F I \<and> F \<notin> refused s
      then Some (s\<lparr>objects := (objects s)(obj F I := x\<lparr>lock := Some F, frozen := False, confirmed := False\<rparr>)\<rparr>) else None)"
| "exec I h s (Confirm F \<Lambda>) =
     (let x = objects s (obj F I) in
      if wf_founding F \<and> I \<in> set (parts F) \<and> lock x = Some F \<and> version x = ver F I \<and> all_locked s F \<Lambda>
      then Some (s\<lparr>objects := (objects s)(obj F I := x\<lparr>confirmed := True\<rparr>)\<rparr>) else None)"
| "exec I h s (Apply F oc \<Phi>) =
     (let x = objects s (obj F I) in
      if wf_founding F \<and> I \<in> set (parts F) \<and> final s F oc \<Phi> \<and> F \<notin> refused s \<and> version x = ver F I
        \<and> (lock x = Some F \<and> \<not> frozen x \<and> (oc = Com \<longrightarrow> confirmed x) \<or> lock x = None \<and> oc = Fail \<and> owner x \<in> signed F \<and> h < last_lock F I)
      then Some (release F I oc s) else None)"
| "exec I h s (Commit F \<Gamma>) =
     (if wf_founding F \<and> I = hd (arbs F) \<and> h < deadline F \<and> F \<notin> committed s \<and> all_confirmed s F \<Gamma>
      then Some (s\<lparr>committed := insert F (committed s)\<rparr>) else None)"
| "exec I h s (Decide_Fail F) =
     (if wf_founding F \<and> I = hd (arbs F) \<and> deadline F \<le> h \<and> F \<notin> committed s then Some s else None)"
| "exec I h s (Endorse F oc \<Psi> \<Theta>) =
     (if wf_founding F \<and> I \<in> set (tl (arbs F)) \<and> endorsed s F = None
        \<and> (\<forall>R \<in> set (takeWhile (\<lambda>R. R \<noteq> I) (arbs F)). shown s F R (says F R oc) (\<Psi> R))
        \<and> (oc = Com \<longrightarrow> (\<forall>J \<in> set (parts F). cited F J (Confirmed F) (\<Theta> J)))
      then Some (s\<lparr>endorsed := (endorsed s)(F := Some oc)\<rparr>) else None)"
| "exec I h s (Freeze F) =
     (let x = objects s (obj F I) in
      if wf_founding F \<and> I \<in> set (parts F) \<and> may_exit F then
        (if lock x = Some F then Some (s\<lparr>objects := (objects s)(obj F I := x\<lparr>frozen := True\<rparr>)\<rparr>)
         else if consumer s (obj F I) (ver F I) = Some (Some F) then None
         else Some (s\<lparr>refused := insert F (refused s)\<rparr>))
      else None)"
| "exec I h s (Exit F oc \<Omega> \<Delta>) =
     (let x = objects s (obj F I) in
      if wf_founding F \<and> I \<in> set (parts F) \<and> may_exit F \<and> lock x = Some F \<and> frozen x \<and> version x = ver F I
        \<and> exit_shown s I F oc \<Omega> \<Delta> \<and> (oc = Com \<longrightarrow> confirmed x)
      then Some (release F I oc s) else None)"
| "exec I h s (Forget F) =
     (if ver F I < version (objects s (obj F I)) \<or> last_lock F I \<le> h
      then Some (s\<lparr>refused := refused s - {F}\<rparr>) else None)"
| "exec I h s (Operate x w) =
     (let y = objects s x in
      if lock y = None then Some (s\<lparr>objects := (objects s)(x := y\<lparr>version := Suc (version y), owner := w\<rparr>),
          consumer := (consumer s)(x := (consumer s x)(version y := Some None))\<rparr>) else None)"
| "exec I h s (Record X \<kappa> E c E') =
     (if succs s X \<kappa> E = None \<and> counts' \<kappa> E c \<and> closes' c E'
      then Some (s\<lparr>succs := (succs s)(X := (succs s X)(\<kappa> := (succs s X \<kappa>)(E := Some E')))\<rparr>) else None)"

fun exec_all :: "'x \<Rightarrow> nat \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> ('x, 'm, 'd, 'o, 'w) request list
    \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state option" where
  "exec_all I h s [] = Some s"
| "exec_all I h s (r # rs) = (case exec I h s r of None \<Rightarrow> None | Some s' \<Rightarrow> exec_all I h s' rs)"

text \<open>A block is valid if its requests are, in order, and it has at most one hand-off, which names the next
  epoch and a roster with sound numbers.\<close>

definition block_step :: "'x \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> ('x, 'm, 'd, 'o, 'w) block
    \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state option" where
  "block_step I e h s b = (if named b = {} \<or> (\<exists>R. named b = {(Suc e, R)} \<and> wf_roster R)
     then exec_all I h s (requests b) else None)"

sublocale mach: machine chain state "block_step I" named for I
proof
  show "chain D = chain D' \<Longrightarrow> state D = state D' \<Longrightarrow> D = D'" for D D' using collisions .
  show "x = y" if "block_step I e h s b = Some s'" "x \<in> named b" "y \<in> named b" for e h s b s' x y
  proof -
    have "named b = {} \<or> (\<exists>R. named b = {(Suc e, R)})" using that(1) unfolding block_step_def by (metis option.distinct(1))
    then show ?thesis using that(2,3) by (elim disjE exE) simp_all
  qed
qed

section \<open>Sequences of requests\<close>

inductive rseq :: "'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> (nat \<times> ('x, 'm, 'd, 'o, 'w) request) list
    \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> bool" for I where
  rseq_nil: "rseq I s [] s"
| rseq_cons: "\<lbrakk>exec I h s r = Some s'; rseq I s' l s''\<rbrakk> \<Longrightarrow> rseq I s ((h, r) # l) s''"

lemma rseq_append: "\<lbrakk>rseq I s l s'; rseq I s' l' s''\<rbrakk> \<Longrightarrow> rseq I s (l @ l') s''"
  by (induction rule: rseq.induct) (auto intro: rseq_cons)

lemma rseq_split:
  "\<lbrakk>rseq I s l s'; (h, r) \<in> set l\<rbrakk> \<Longrightarrow> \<exists>l1 l2 s1 s2. l = l1 @ (h, r) # l2 \<and> rseq I s l1 s1 \<and> exec I h s1 r = Some s2 \<and> rseq I s2 l2 s'"
proof (induction rule: rseq.induct)
  case (rseq_cons h' s r' s' l s'')
  show ?case
  proof (cases "(h, r) = (h', r')")
    case True
    then show ?thesis using rseq_cons.hyps rseq_nil[of I s] by (metis append_Nil old.prod.inject)
  next
    case False
    then obtain l1 l2 s1 s2 where "l = l1 @ (h, r) # l2" "rseq I s' l1 s1" "exec I h s1 r = Some s2" "rseq I s2 l2 s''"
      using rseq_cons by auto
    then show ?thesis using rseq.rseq_cons[OF rseq_cons.hyps(1)] by (metis append_Cons)
  qed
qed simp

lemma exec_all_rseq: "exec_all I h s rs = Some s' \<Longrightarrow> rseq I s (map (Pair h) rs) s'"
  by (induction rs arbitrary: s) (auto intro: rseq_nil rseq_cons split: option.splits)

text \<open>The requests of a sequence of blocks with their heights.\<close>

fun trace :: "nat \<Rightarrow> ('x, 'm, 'd, 'o, 'w) block list \<Rightarrow> (nat \<times> ('x, 'm, 'd, 'o, 'w) request) list" where
  "trace h [] = []"
| "trace h (b # bs) = map (Pair h) (requests b) @ trace (Suc h) bs"

lemma valid_seq_rseq: "mach.valid_seq I h s bs s' \<Longrightarrow> rseq I s (trace h bs) s'"
proof (induction rule: mach.valid_seq.induct)
  case (valid_cons e h s b s' bs s'')
  then have "exec_all I h s (requests b) = Some s'" unfolding block_step_def by (auto split: if_splits)
  from rseq_append[OF exec_all_rseq[OF this] valid_cons.IH] show ?case by simp
qed (simp add: rseq_nil)

lemma in_trace: "(k, r) \<in> set (trace h bs) \<longleftrightarrow> h \<le> k \<and> k - h < length bs \<and> r \<in> set (requests (bs ! (k - h)))"
proof (induction bs arbitrary: h)
  case (Cons b bs)
  show ?case
  proof (cases "k = h")
    case True then show ?thesis using Cons[of "Suc h"] by auto
  next
    case False
    then have "h \<le> k \<longleftrightarrow> Suc h \<le> k" "h < k \<Longrightarrow> k - h = Suc (k - Suc h)" by auto
    then show ?thesis using False Cons[of "Suc h"] by (cases "h < k") auto
  qed
qed simp

lemma sorted_trace: "sorted (map fst (trace h bs))"
proof (induction bs arbitrary: h)
  case (Cons b bs)
  have "h \<le> k" if "k \<in> fst ` set (trace (Suc h) bs)" for k using that in_trace[of k _ "Suc h" bs] by force
  then show ?case using Cons by (auto simp: sorted_append sorted_map comp_def)
qed simp

section \<open>Contradictory pairs, from every state\<close>

definition guards :: "'x \<Rightarrow> (nat \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> bool) \<Rightarrow> ('x, 'm, 'd, 'o, 'w) stmt \<Rightarrow> bool" where
  "guards I J q \<longleftrightarrow> (\<forall>k h s r s'. J k s \<and> k \<le> h \<and> exec I h s r = Some s' \<longrightarrow> J h s' \<and> emits r \<noteq> Some q)"

lemma guards_rseq:
  "\<lbrakk>rseq I s l s'; guards I J q; J k s; sorted (map fst l); \<forall>x \<in> set l. k \<le> fst x\<rbrakk>
     \<Longrightarrow> (\<exists>k'. J k' s') \<and> (\<forall>(h, r) \<in> set l. emits r \<noteq> Some q)"
proof (induction arbitrary: k rule: rseq.induct)
  case (rseq_cons h s r s' l s'')
  have "J h s'" "emits r \<noteq> Some q" using rseq_cons unfolding guards_def by auto
  then show ?case using rseq_cons.IH[of h] rseq_cons.prems by auto
qed auto

definition yields :: "'x \<Rightarrow> (nat \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> bool) \<Rightarrow> ('x, 'm, 'd, 'o, 'w) stmt \<Rightarrow> bool" where
  "yields I J p \<longleftrightarrow> (\<forall>h s r s'. exec I h s r = Some s' \<and> emits r = Some p \<longrightarrow> J h s')"

lemma excluded_pair:
  assumes "guards I J q" "yields I J p" "guards I J' p" "yields I J' q"
    and "p \<noteq> q"
  shows "\<lbrakk>rseq I s l s'; sorted (map fst l); (h, r) \<in> set l; emits r = Some p; (h', r') \<in> set l; emits r' = Some q\<rbrakk> \<Longrightarrow> False"
proof (induction arbitrary: h r h' r' rule: rseq.induct)
  case (rseq_cons h0 s0 r0 s1 l s2)
  have ge: "\<forall>x \<in> set l. h0 \<le> fst x" "sorted (map fst l)" using rseq_cons.prems(1) by auto
  consider "r0 = r" "(h', r') \<in> set l" | "r0 = r'" "(h, r) \<in> set l" | "(h, r) \<in> set l" "(h', r') \<in> set l"
    using rseq_cons.prems assms(5) by auto
  then show ?case
  proof cases
    case 1
    then have "J h0 s1" using assms(2) rseq_cons.hyps(1) rseq_cons.prems unfolding yields_def by blast
    then show ?thesis using guards_rseq[OF rseq_cons.hyps(2) assms(1) _ ge(2,1)] rseq_cons.prems 1(2) by blast
  next
    case 2
    then have "J' h0 s1" using assms(4) rseq_cons.hyps(1) rseq_cons.prems unfolding yields_def by blast
    then show ?thesis using guards_rseq[OF rseq_cons.hyps(2) assms(3) _ ge(2,1)] rseq_cons.prems 2(2) by blast
  next
    case 3 then show ?thesis using rseq_cons.IH ge(2) rseq_cons.prems by blast
  qed
qed simp

lemma carries_trace:
  assumes "\<exists>b \<in> set bs. carries st b"
  shows "\<exists>h' r. (h', r) \<in> set (trace h bs) \<and> emits r = Some st"
proof -
  obtain i r where "i < length bs" "r \<in> set (requests (bs ! i))" "emits r = Some st"
    using assms unfolding carries_def by (metis in_set_conv_nth)
  then show ?thesis using in_trace[of "h + i" r h bs] by auto
qed

lemma contradictoryI:
  assumes "guards I J q" "\<And>h s r s'. \<lbrakk>exec I h s r = Some s'; emits r = Some p\<rbrakk> \<Longrightarrow> J h s'"
    and "guards I J' p" "\<And>h s r s'. \<lbrakk>exec I h s r = Some s'; emits r = Some q\<rbrakk> \<Longrightarrow> J' h s'"
    and "p \<noteq> q"
  shows "mach.contradictory I (carries p) (carries q)"
  unfolding mach.contradictory_def
proof (intro allI impI notI, elim conjE)
  fix h s bs s' assume v: "mach.valid_seq I h s bs s'" and b: "\<exists>b \<in> set bs. carries p b" "\<exists>b \<in> set bs. carries q b"
  obtain h1 r1 h2 r2 where "(h1, r1) \<in> set (trace h bs)" "emits r1 = Some p" "(h2, r2) \<in> set (trace h bs)" "emits r2 = Some q"
    using carries_trace[OF b(1)] carries_trace[OF b(2)] by blast
  moreover have "yields I J p" "yields I J' q" unfolding yields_def using assms(2,4) by blast+
  ultimately show False
    using excluded_pair[OF assms(1) _ assms(3) _ assms(5) valid_seq_rseq[OF v] sorted_trace] by blast
qed

lemmas exec_simps = release_def Let_def

lemma decided_contradictory: "mach.contradictory I (carries (Decided F Com)) (carries (Decided F Fail))"
proof (rule contradictoryI[where J = "\<lambda>h s. F \<in> committed s" and J' = "\<lambda>h s. deadline F \<le> h"])
  show "guards I (\<lambda>h s. F \<in> committed s) (Decided F Fail)" unfolding guards_def
  proof (intro allI impI, elim conjE)
    fix h s r s' assume "F \<in> committed s" "exec I h s r = Some s'"
    then show "F \<in> committed s' \<and> emits r \<noteq> Some (Decided F Fail)"
      by (cases r) (auto simp: exec_simps split: if_splits)
  qed
  show "guards I (\<lambda>h s. deadline F \<le> h) (Decided F Com)" unfolding guards_def
  proof (intro allI impI, elim conjE)
    fix k h s r s' assume "deadline F \<le> k" "k \<le> h" "exec I h s r = Some s'"
    then show "deadline F \<le> h \<and> emits r \<noteq> Some (Decided F Com)"
      by (cases r) (auto simp: exec_simps split: if_splits)
  qed
  show "F \<in> committed s'" if "exec I h s r = Some s'" "emits r = Some (Decided F Com)" for h s r s'
    using that by (cases r) (auto simp: exec_simps split: if_splits)
  show "deadline F \<le> h" if "exec I h s r = Some s'" "emits r = Some (Decided F Fail)" for h s r s'
    using that by (cases r) (auto simp: exec_simps split: if_splits)
qed simp

lemma guards_endorsed: "guards I (\<lambda>h s. endorsed s F \<noteq> None) (Endorsed F oc)"
  unfolding guards_def
proof (intro allI impI, elim conjE)
  fix h s r s' assume "endorsed s F \<noteq> None" "exec I h s r = Some s'"
  then show "endorsed s' F \<noteq> None \<and> emits r \<noteq> Some (Endorsed F oc)"
    by (cases r) (auto simp: exec_simps split: if_splits)
qed

lemma endorsed_after: "\<lbrakk>exec I h s r = Some s'; emits r = Some (Endorsed F oc)\<rbrakk> \<Longrightarrow> endorsed s' F \<noteq> None"
  by (cases r) (auto simp: exec_simps split: if_splits)

lemma endorsed_contradictory:
  "oc \<noteq> oc' \<Longrightarrow> mach.contradictory I (carries (Endorsed F oc)) (carries (Endorsed F oc'))"
  by (rule contradictoryI[OF guards_endorsed endorsed_after guards_endorsed endorsed_after]) auto

text \<open>Past its version, an object is never applied to, exited from or locked for the lane again.\<close>

abbreviation vers_at :: "'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> nat" where
  "vers_at I F s \<equiv> version (objects s (obj F I))"

lemma version_grows: "exec I h s r = Some s' \<Longrightarrow> version (objects s x) \<le> version (objects s' x)"
  by (cases r) (auto simp: exec_simps split: if_splits)

lemma guards_past:
  assumes "st = In F oc \<or> st = Exited F oc \<or> st = Locked F"
  shows "guards I (\<lambda>h s. ver F I < vers_at I F s) st"
  unfolding guards_def
proof (intro allI impI, elim conjE)
  fix h s r s' assume a: "ver F I < vers_at I F s" "exec I h s r = Some s'"
  have "ver F I < vers_at I F s'" using a version_grows less_le_trans by blast
  moreover have "emits r \<noteq> Some st" using a assms by (cases r) (auto simp: Let_def split: if_split_asm)
  ultimately show "ver F I < vers_at I F s' \<and> emits r \<noteq> Some st" ..
qed

lemma past_after:
  assumes "exec I h s r = Some s'" "emits r = Some (In F oc) \<or> emits r = Some (Exited F oc)"
  shows "ver F I < vers_at I F s'"
  using assms by (cases r) (auto simp: exec_simps split: if_splits)

lemma applied_contradictory:
  "oc \<noteq> oc' \<Longrightarrow> mach.contradictory I (carries (In F oc)) (carries (In F oc'))"
  "mach.contradictory I (carries (In F oc)) (carries (Exited F oc'))"
  "oc \<noteq> oc' \<Longrightarrow> mach.contradictory I (carries (Exited F oc)) (carries (Exited F oc'))"
  by (rule contradictoryI[OF guards_past _ guards_past]; use past_after in blast)+

text \<open>What a request can do to one object.\<close>

lemma exec_object:
  assumes "exec I h s r = Some s'"
  shows "(objects s' x = objects s x \<and> consumer s' x = consumer s x
        \<and> (\<forall>G oc. obj G I = x \<longrightarrow> emits r \<noteq> Some (Locked G) \<and> emits r \<noteq> Some (In G oc) \<and> emits r \<noteq> Some (Exited G oc)))
    \<or> (\<exists>G. emits r = Some (Locked G) \<and> obj G I = x \<and> lock (objects s x) = None \<and> version (objects s x) = ver G I
        \<and> G \<notin> refused s \<and> h < last_lock G I \<and> version (objects s' x) = version (objects s x)
        \<and> lock (objects s' x) = Some G \<and> \<not> frozen (objects s' x) \<and> \<not> confirmed (objects s' x) \<and> consumer s' x = consumer s x)
    \<or> (\<exists>G oc. (emits r = Some (In G oc) \<and> G \<notin> refused s \<and> (lock (objects s x) = Some G \<and> \<not> frozen (objects s x)
             \<or> lock (objects s x) = None \<and> h < last_lock G I) \<or> emits r = Some (Exited G oc) \<and> lock (objects s x) = Some G)
        \<and> obj G I = x \<and> version (objects s x) = ver G I \<and> version (objects s' x) = Suc (ver G I) \<and> lock (objects s' x) = None
        \<and> consumer s' x = (consumer s x)(ver G I := Some (Some G)))
    \<or> (\<exists>G. r = Freeze G \<and> obj G I = x \<and> lock (objects s x) = Some G \<and> objects s' x = (objects s x)\<lparr>frozen := True\<rparr>
        \<and> consumer s' x = consumer s x)
    \<or> (\<exists>G \<Lambda>. r = Confirm G \<Lambda> \<and> obj G I = x \<and> lock (objects s x) = Some G \<and> objects s' x = (objects s x)\<lparr>confirmed := True\<rparr>
        \<and> consumer s' x = consumer s x)
    \<or> (\<exists>w. r = Operate x w \<and> lock (objects s x) = None \<and> version (objects s' x) = Suc (version (objects s x))
        \<and> lock (objects s' x) = None \<and> consumer s' x = (consumer s x)(version (objects s x) := Some None))"
proof (cases r)
  case (Lock G) then show ?thesis using assms by (cases "obj G I = x") (auto simp: Let_def split: if_splits)
next
  case (Confirm G \<Lambda>)
  then show ?thesis using assms by (cases "obj G I = x") (auto simp: Let_def split: if_split_asm)
next
  case (Apply G oc \<Phi>)
  then show ?thesis using assms by (cases "obj G I = x") (auto simp: exec_simps split: if_split_asm)
next
  case (Exit G oc \<Omega> \<Delta>)
  then show ?thesis using assms by (cases "obj G I = x") (auto simp: exec_simps split: if_split_asm)
next
  case (Freeze G)
  then show ?thesis using assms
    by (cases "obj G I = x"; cases "lock (objects s x) = Some G") (auto simp: Let_def split: if_split_asm)
next
  case (Operate y w) then show ?thesis using assms by (cases "y = x") (auto simp: Let_def split: if_split_asm)
qed (use assms in \<open>auto split: if_split_asm\<close>)

lemma refused_kept:
  "\<lbrakk>exec I h s r = Some s'; F \<in> refused s\<rbrakk> \<Longrightarrow> F \<in> refused s' \<or> ver F I < vers_at I F s \<or> last_lock F I \<le> h"
  by (cases r) (auto simp: exec_simps split: if_split_asm)

lemma frozen_or_refused:
  assumes "exec I h s r = Some s'" "emits r = Some (Out F)"
  shows "lock (objects s (obj F I)) = Some F \<and> lock (objects s' (obj F I)) = Some F \<and> frozen (objects s' (obj F I))
    \<or> lock (objects s' (obj F I)) \<noteq> Some F \<and> consumer s (obj F I) (ver F I) \<noteq> Some (Some F) \<and> F \<in> refused s'"
  using assms by (cases r) (auto simp: Let_def split: if_split_asm)

text \<open>\<open>Out\<close> and \<open>In\<close>. A refusal may be dropped once the object has passed the version or the height has reached \<open>a\<close>.\<close>

definition gone :: "'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> nat \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> bool" where
  "gone I F h s \<longleftrightarrow> ver F I < vers_at I F s \<or> (lock (objects s (obj F I)) = Some F \<and> frozen (objects s (obj F I)))
     \<or> (lock (objects s (obj F I)) \<noteq> Some F \<and> (F \<in> refused s \<or> last_lock F I \<le> h))"

definition applied_here :: "'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> bool" where
  "applied_here I F s \<longleftrightarrow> ver F I < vers_at I F s \<and> lock (objects s (obj F I)) \<noteq> Some F
     \<and> consumer s (obj F I) (ver F I) = Some (Some F)"

lemma guards_gone: "guards I (gone I F) (In F oc)" unfolding guards_def
proof (intro allI impI, elim conjE)
  fix k h s r s' assume "gone I F k s" "k \<le> h" "exec I h s r = Some s'"
  then have g: "ver F I < vers_at I F s \<or> (lock (objects s (obj F I)) = Some F \<and> frozen (objects s (obj F I)))
      \<or> (lock (objects s (obj F I)) \<noteq> Some F \<and> (F \<in> refused s \<or> last_lock F I \<le> h))"
    and e: "exec I h s r = Some s'" unfolding gone_def by auto
  have k: "F \<in> refused s \<Longrightarrow> F \<in> refused s' \<or> ver F I < vers_at I F s \<or> last_lock F I \<le> h"
    using refused_kept[OF e] .
  have v: "vers_at I F s \<le> vers_at I F s'" using version_grows[OF e] .
  from exec_object[OF e, of "obj F I"] show "gone I F h s' \<and> emits r \<noteq> Some (In F oc)"
    unfolding gone_def
  proof (elim disjE, goal_cases)
    case 1 then show ?case using g k by auto
  next
    case 2
    then obtain G where G: "emits r = Some (Locked G)" "G \<notin> refused s" "h < last_lock G I" "lock (objects s (obj F I)) = None"
      "lock (objects s' (obj F I)) = Some G" "vers_at I F s' = vers_at I F s" by blast
    show ?case
    proof (cases "G = F")
      case True then have "ver F I < vers_at I F s" using g G(2-4) by auto
      then show ?thesis using G(1,6) by simp
    next
      case False
      then have "ver F I < vers_at I F s \<or> F \<in> refused s' \<or> last_lock F I \<le> h" using g G(4) k by auto
      then show ?thesis using False G(1,5,6) by auto
    qed
  next
    case 3
    then obtain G oc' where G: "vers_at I F s = ver G I" "vers_at I F s' = Suc (ver G I)" "lock (objects s' (obj F I)) = None"
      and f: "(emits r = Some (In G oc') \<and> G \<notin> refused s \<and> (lock (objects s (obj F I)) = Some G \<and> \<not> frozen (objects s (obj F I))
           \<or> lock (objects s (obj F I)) = None \<and> h < last_lock G I)) \<or> (emits r = Some (Exited G oc') \<and> lock (objects s (obj F I)) = Some G)"
      by blast
    show ?case
    proof (cases "ver F I < vers_at I F s")
      case True then show ?thesis using G f by auto
    next
      case False
      show ?thesis
      proof (cases "G = F")
        case True
        then have "emits r \<noteq> Some (In G oc')" using g f False by auto
        then show ?thesis using f G(2) True by auto
      next
        case ne: False
        then have "lock (objects s (obj F I)) \<noteq> Some F" using f by auto
        then have "F \<in> refused s' \<or> last_lock F I \<le> h" using g k False by blast
        then show ?thesis using f G(3) ne by auto
      qed
    qed
  next
    case 4
    then obtain G where G: "r = Freeze G" "lock (objects s (obj F I)) = Some G"
      "objects s' (obj F I) = (objects s (obj F I))\<lparr>frozen := True\<rparr>" by blast
    then have "ver F I < vers_at I F s \<or> G = F \<or> F \<in> refused s' \<or> last_lock F I \<le> h" using g k by auto
    then show ?case using G by auto
  next
    case 5
    then obtain G where G: "emits r = Some (Confirmed G)" "objects s' (obj F I) = (objects s (obj F I))\<lparr>confirmed := True\<rparr>" by auto
    then show ?case using g k by auto
  next
    case 6
    then obtain w where G: "r = Operate (obj F I) w" "vers_at I F s' = Suc (vers_at I F s)"
       "lock (objects s (obj F I)) = None" "lock (objects s' (obj F I)) = None" by blast
    then have "ver F I < vers_at I F s \<or> F \<in> refused s' \<or> last_lock F I \<le> h" using g k by auto
    then show ?case using G by auto
  qed
qed

lemma guards_applied: "guards I (\<lambda>h. applied_here I F) (Out F)" unfolding guards_def
proof (intro allI impI, elim conjE)
  fix h s r s' assume "applied_here I F s" "exec I h s r = Some s'"
  then have g: "ver F I < vers_at I F s" "lock (objects s (obj F I)) \<noteq> Some F" "consumer s (obj F I) (ver F I) = Some (Some F)"
    and e: "exec I h s r = Some s'" unfolding applied_here_def by auto
  have "emits r \<noteq> Some (Out F)" using frozen_or_refused[OF e] g by blast
  moreover from exec_object[OF e, of "obj F I"] have "applied_here I F s'"
    unfolding applied_here_def
  proof (elim disjE, goal_cases)
    case 1 then show ?case using g by auto
  next
    case 2 then show ?case using g by (elim exE conjE) auto
  next
    case 3 then show ?case using g by (elim exE conjE disjE) auto
  next
    case 4 then show ?case using g by (elim exE conjE) auto
  next
    case 5 then show ?case using g by (elim exE conjE) auto
  next
    case 6 then show ?case using g by (elim exE conjE) auto
  qed
  ultimately show "applied_here I F s' \<and> emits r \<noteq> Some (Out F)" by blast
qed

lemma gone_after: "\<lbrakk>exec I h s r = Some s'; emits r = Some (Out F)\<rbrakk> \<Longrightarrow> gone I F h s'"
  using frozen_or_refused unfolding gone_def by blast

lemma applied_after: "\<lbrakk>exec I h s r = Some s'; emits r = Some (In F oc)\<rbrakk> \<Longrightarrow> applied_here I F s'"
  using exec_object[of I h s r s' "obj F I"] unfolding applied_here_def by auto

lemma out_in_contradictory: "mach.contradictory I (carries (Out F)) (carries (In F oc))"
  by (rule contradictoryI[OF guards_gone gone_after guards_applied applied_after]) auto

text \<open>Two locks on one version of one object.\<close>

definition held :: "'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> bool" where
  "held I F s \<longleftrightarrow> ver F I < vers_at I F s \<or> (vers_at I F s = ver F I \<and> lock (objects s (obj F I)) = Some F)"

lemma guards_held:
  assumes "F \<noteq> F'" "obj F I = obj F' I" "ver F I = ver F' I"
  shows "guards I (\<lambda>h. held I F) (Locked F')"
  unfolding guards_def
proof (intro allI impI, elim conjE)
  fix h s r s' assume "held I F s" "exec I h s r = Some s'"
  then have g: "ver F I < vers_at I F s \<or> (vers_at I F s = ver F I \<and> lock (objects s (obj F I)) = Some F)"
    and e: "exec I h s r = Some s'" unfolding held_def by auto
  from exec_object[OF e, of "obj F I"] show "held I F s' \<and> emits r \<noteq> Some (Locked F')"
    unfolding held_def
  proof (elim disjE, goal_cases)
    case 1 then show ?case using g assms by auto
  next
    case 2 then show ?case using g assms by (elim exE conjE) auto
  next
    case 3 then show ?case using g assms by (elim exE conjE disjE) auto
  next
    case 4 then show ?case using g assms by (elim exE conjE) auto
  next
    case 5 then show ?case using g assms by (elim exE conjE) auto
  next
    case 6 then show ?case using g assms by (elim exE conjE) auto
  qed
qed

lemma locked_held: "\<lbrakk>exec I h s r = Some s'; emits r = Some (Locked F)\<rbrakk> \<Longrightarrow> held I F s'"
  using exec_object[of I h s r s' "obj F I"] unfolding held_def by auto

lemma locked_contradictory:
  assumes "F \<noteq> F'" "obj F I = obj F' I" "ver F I = ver F' I"
  shows "mach.contradictory I (carries (Locked F)) (carries (Locked F'))"
proof (rule contradictoryI[where J = "\<lambda>h. held I F" and J' = "\<lambda>h. held I F'"])
  show "guards I (\<lambda>h. held I F) (Locked F')" using guards_held[OF assms] .
  show "guards I (\<lambda>h. held I F') (Locked F)" using assms by (intro guards_held) auto
qed (use assms locked_held in auto)

section \<open>The record of a lane at an arbiter\<close>

lemma guards_upto:
  "\<lbrakk>rseq I s l s'; guards I J q; J k s; sorted (map fst l); \<forall>x \<in> set l. k \<le> fst x \<and> fst x \<le> n; k \<le> n;
     \<And>k k' s. \<lbrakk>J k s; k \<le> k'\<rbrakk> \<Longrightarrow> J k' s\<rbrakk> \<Longrightarrow> J n s'"
proof (induction arbitrary: k rule: rseq.induct)
  case (rseq_cons h s r s' l s'')
  have "J h s'" using rseq_cons.hyps(1) rseq_cons.prems(1,2,4) unfolding guards_def by auto
  then show ?case using rseq_cons.IH[of h] rseq_cons.prems by auto
qed blast

lemma leaves_of_guards:
  assumes g: "guards I J q" and y: "\<And>h s r s'. \<lbrakk>exec I h s r = Some s'; emits r = Some p\<rbrakk> \<Longrightarrow> J h s'"
    and m: "\<And>k k' s. \<lbrakk>J k s; k \<le> k'\<rbrakk> \<Longrightarrow> J k' s"
  shows "mach.leaves I (carries p) J (carries q)"
  unfolding mach.leaves_def
proof (intro allI impI)
  fix h s bs s' assume "mach.valid_seq I h s bs s'"
  then have l: "rseq I s (trace h bs) s'" by (rule valid_seq_rseq)
  have b: "h \<le> fst x \<and> fst x \<le> h + length bs" if "x \<in> set (trace h bs)" for x
    using that in_trace[of "fst x" "snd x" h bs] by simp linarith
  have 1: "J (h + length bs) s'" if "J h s"
    using guards_upto[OF l g that sorted_trace _ _ m] b by simp
  have 2: "\<not> (\<exists>b \<in> set bs. carries q b)" if "J h s"
    using guards_rseq[OF l g that sorted_trace] b carries_trace[of bs q h] by fastforce
  have 3: "J (h + length bs) s'" if ex: "\<exists>b \<in> set bs. carries p b"
  proof -
    obtain k r where kr: "(k, r) \<in> set (trace h bs)" "emits r = Some p" using carries_trace[OF ex] by blast
    obtain l1 l2 s1 s2 where sp: "trace h bs = l1 @ (k, r) # l2" "exec I k s1 r = Some s2" "rseq I s2 l2 s'"
      using rseq_split[OF l kr(1)] by blast
    have "sorted (map fst ((k, r) # l2))" using sorted_trace[of h bs] sp(1) by (simp add: sorted_append)
    then have o: "sorted (map fst l2)" "\<forall>x \<in> set l2. k \<le> fst x \<and> fst x \<le> h + length bs" using b sp(1) by auto
    have "k \<le> h + length bs" using b[OF kr(1)] by simp
    from guards_upto[OF sp(3) g y[OF sp(2) kr(2)] o this m] show ?thesis .
  qed
  show "(J h s \<or> (\<exists>b \<in> set bs. carries p b) \<longrightarrow> J (h + length bs) s') \<and> (J h s \<longrightarrow> \<not> (\<exists>b \<in> set bs. carries q b))"
    using 1 2 3 by blast
qed

lemma leavesI:
  assumes keep: "\<And>h s r s'. \<lbrakk>exec I h s r = Some s'; rec s\<rbrakk> \<Longrightarrow> rec s' \<and> emits r \<noteq> Some q"
    and new: "\<And>h s r s'. \<lbrakk>exec I h s r = Some s'; emits r = Some p\<rbrakk> \<Longrightarrow> rec s'"
  shows "mach.leaves I (carries p) (\<lambda>_. rec) (carries q)"
  by (rule leaves_of_guards) (use keep new in \<open>unfold guards_def, blast+\<close>)

text \<open>\<open>record_of F R oc\<close>: the dictionary of arbiter \<open>R\<close> holds the outcome \<open>oc\<close> for \<open>F\<close>.\<close>

definition record_of :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> outcome \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> bool" where
  "record_of F R oc s \<longleftrightarrow> (if R = hd (arbs F) then F \<in> committed s else endorsed s F = Some oc)"

lemma commit_leaves: "mach.leaves I (carries (says F I Com)) (\<lambda>_. record_of F I Com) (carries (says F I Fail))"
proof (rule leavesI)
  fix h s r s' assume e: "exec I h s r = Some s'"
  show "record_of F I Com s \<Longrightarrow> record_of F I Com s' \<and> emits r \<noteq> Some (says F I Fail)"
    using e unfolding record_of_def says_def by (cases r) (auto simp: exec_simps split: if_splits)
  show "emits r = Some (says F I Com) \<Longrightarrow> record_of F I Com s'"
    using e unfolding record_of_def says_def by (cases r) (auto simp: exec_simps split: if_splits)
qed

lemma endorsed_fail_leaves:
  assumes "I \<noteq> hd (arbs F)"
  shows "mach.leaves I (carries (says F I Fail)) (\<lambda>_. record_of F I Fail) (carries (says F I Com))"
proof (rule leavesI)
  fix h s r s' assume e: "exec I h s r = Some s'"
  show "record_of F I Fail s \<Longrightarrow> record_of F I Fail s' \<and> emits r \<noteq> Some (says F I Com)"
    using e assms unfolding record_of_def says_def by (cases r) (auto simp: exec_simps split: if_splits)
  show "emits r = Some (says F I Fail) \<Longrightarrow> record_of F I Fail s'"
    using e assms unfolding record_of_def says_def by (cases r) (auto simp: exec_simps split: if_splits)
qed

lemma decided_apart: "mach.apart_at I (deadline F) (carries (Decided F Com)) (carries (Decided F Fail))"
  unfolding mach.apart_at_def
proof (intro allI impI, elim conjE)
  fix h s bs s' i assume v: "mach.valid_seq I h s bs s'" and i: "i < length bs"
  have "(emits r = Some (Decided F Com) \<longrightarrow> h + i < deadline F) \<and> (emits r = Some (Decided F Fail) \<longrightarrow> deadline F \<le> h + i)"
    if "r \<in> set (requests (bs ! i))" for r
  proof -
    have "(h + i, r) \<in> set (trace h bs)" using in_trace[of "h + i" r h bs] i that by simp
    then obtain s1 s2 where "exec I (h + i) s1 r = Some s2" using rseq_split[OF valid_seq_rseq[OF v]] by blast
    then show ?thesis by (cases r) (auto simp: exec_simps split: if_splits)
  qed
  then show "(carries (Decided F Com) (bs ! i) \<longrightarrow> h + i < deadline F) \<and> (carries (Decided F Fail) (bs ! i) \<longrightarrow> deadline F \<le> h + i)"
    unfolding carries_def by blast
qed

text \<open>The records of the statements of a participant: the refusal or the frozen lock for \<open>Out\<close>, the consumed version for \<open>In\<close>,
  the version for \<open>In\<close> and \<open>Exited\<close>, the lock or a later version for \<open>Locked\<close>.\<close>

lemma out_leaves: "mach.leaves I (carries (Out F)) (gone I F) (carries (In F oc))"
  by (rule leaves_of_guards[OF guards_gone gone_after]) (auto simp: gone_def)

lemma in_leaves: "mach.leaves I (carries (In F oc)) (\<lambda>_. applied_here I F) (carries (Out F))"
  by (rule leaves_of_guards[OF guards_applied applied_after]) auto

lemma past_leaves:
  assumes "p = In F oc \<or> p = Exited F oc" "q = In F oc' \<or> q = Exited F oc' \<or> q = Locked F"
  shows "mach.leaves I (carries p) (\<lambda>_ s. ver F I < vers_at I F s) (carries q)"
  by (rule leaves_of_guards[OF guards_past]) (use assms past_after in blast)+

lemma locked_leaves:
  assumes "F \<noteq> F'" "obj F I = obj F' I" "ver F I = ver F' I"
  shows "mach.leaves I (carries (Locked F)) (\<lambda>_. held I F) (carries (Locked F'))"
  by (rule leaves_of_guards[OF guards_held[OF assms] locked_held]) auto

lemma says_contradictory:
  "mach.contradictory I (carries (says F I Com)) (carries (says F I Fail))"
  unfolding says_def using decided_contradictory endorsed_contradictory by simp

end

end
