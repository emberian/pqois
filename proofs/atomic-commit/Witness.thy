(* A lane that commits: two participants and one arbiter with rosters of one member. It shows that the
   assumptions of the locale lanes and the hypotheses of the lane theorems can be met together. *)
theory Witness
  imports Agreement
begin

datatype who = P | Q | R
datatype dg = G0 | LP | LQ | CR | AP | AQ

abbreviation one :: "unit roster" where "one \<equiv> Roster {()} 1 0"
abbreviation A0 :: "(unit, dg) entry" where "A0 \<equiv> Entry 1 one G0"

definition F0 :: "(who, unit, dg, who, who) founding" where
  "F0 = Founding [P, Q] [R] (\<lambda>_. A0) (\<lambda>_. quorum) (\<lambda>X. X) (\<lambda>_. 0) (\<lambda>_. 1) (\<lambda>X. X) (\<lambda>X. if X = P then Q else P) 5 False UNIV"

lemma F0: "parts F0 = [P, Q]" "arbs F0 = [R]" "anchor F0 X = A0" "rule F0 X = quorum" "obj F0 X = X" "ver F0 X = 0"
  "last_lock F0 X = 1" "deadline F0 = 5" "\<not> may_exit F0" "signed F0 = UNIV" "wf_founding F0"
  unfolding F0_def wf_founding_def wf_roster_def proper_rule_def by auto

definition \<Lambda>0 :: "who \<Rightarrow> (unit, dg) receipt" where
  "\<Lambda>0 X = By_Cert A0 (Cert 1 G0 (if X = P then LP else LQ) {()}) 0"
definition \<Phi>0 :: "who \<Rightarrow> (unit, dg) receipt" where
  "\<Phi>0 X = By_Cert A0 (Cert 1 G0 CR {()}) 0"

type_synonym blk0 = "(who, unit, dg, who, who) block"

abbreviation lock_block :: blk0 where "lock_block \<equiv> Block [Lock F0] {}"
abbreviation commit_block :: blk0 where "commit_block \<equiv> Block [Commit F0 \<Lambda>0] {}"
abbreviation apply_block :: blk0 where "apply_block \<equiv> Block [Apply F0 Com \<Phi>0 \<Lambda>0] {}"

fun wch :: "dg \<Rightarrow> blk0 list" where
  "wch G0 = []"
| "wch LP = [lock_block]"
| "wch LQ = [lock_block]"
| "wch CR = [commit_block]"
| "wch AP = [lock_block, apply_block]"
| "wch AQ = [lock_block, apply_block]"

type_synonym st0 = "(who, unit, dg, who, who) lane_state"

definition s0 :: st0 where
  "s0 = \<lparr>objects = (\<lambda>x. \<lparr>version = 0, owner = x, lock = None, frozen = False\<rparr>), consumer = (\<lambda>_ _. None), refused = {},
     committed = {}, endorsed = (\<lambda>_. None), succs = (\<lambda>_ _ _. None)\<rparr>"

definition locked_at :: "who \<Rightarrow> st0" where
  "locked_at X = s0\<lparr>objects := (objects s0)(X := (objects s0 X)\<lparr>lock := Some F0, frozen := False\<rparr>)\<rparr>"

definition applied_at :: "who \<Rightarrow> st0" where
  "applied_at X = (locked_at X)
     \<lparr>objects := (objects (locked_at X))(X := \<lparr>version = Suc 0, owner = gives F0 X, lock = None, frozen = False\<rparr>),
      consumer := (consumer (locked_at X))(X := (consumer (locked_at X) X)(0 := Some (Some F0)))\<rparr>"

fun wst :: "dg \<Rightarrow> st0" where
  "wst G0 = s0"
| "wst LP = locked_at P"
| "wst LQ = locked_at Q"
| "wst CR = s0\<lparr>committed := insert F0 (committed s0)\<rparr>"
| "wst AP = applied_at P"
| "wst AQ = applied_at Q"

definition key :: "blk0 list \<Rightarrow> st0 \<Rightarrow> nat \<times> bool \<times> nat \<times> nat \<times> bool" where
  "key c s = (length c, lock (objects s P) = None, version (objects s P), version (objects s Q), F0 \<in> committed s)"

lemma lane_machine_any: "lane_machine wch wst"
proof
  fix D D' assume a: "wch D = wch D'" "wst D = wst D'"
  have "key (wch D) (wst D) = key (wch D') (wst D')" using a by simp
  then show "D = D'"
    by (cases D; cases D') (auto simp: key_def locked_at_def applied_at_def s0_def F0)
qed

interpretation w: lane_machine wch wst
  using lane_machine_any .

section \<open>The blocks are valid\<close>

lemma one_wf: "wf_roster one" unfolding wf_roster_def by simp

lemma walks_here: "w.walks s X \<kappa> E E" unfolding w.walks_def by simp

lemma counts_here: "D \<noteq> G0 \<Longrightarrow> w.mach.counts quorum A0 (Cert 1 G0 D {()})"
  unfolding w.mach.counts_def by (cases D) (auto simp: strict_prefix_def)

lemma carried: "carries (Locked F0) lock_block" "carries (Decided F0 Com) commit_block" "carries (In F0 Com) apply_block"
  unfolding carries_def by auto

lemma says_R: "says F0 R oc = Decided F0 oc" unfolding says_def F0 by simp

lemma locks_shown: "succs s = (\<lambda>_ _ _. None) \<Longrightarrow> w.all_locked s F0 \<Lambda>0"
  unfolding w.all_locked_def F0 \<Lambda>0_def using walks_here counts_here carried(1) by (auto simp: F0)

lemma final_shown: "succs s = (\<lambda>_ _ _. None) \<Longrightarrow> w.final s F0 Com \<Phi>0 \<Lambda>0"
  unfolding w.final_def using locks_shown walks_here counts_here carried(2) by (auto simp: F0 \<Phi>0_def says_R)

lemma lock_step: "X \<noteq> R \<Longrightarrow> w.block_step X 1 0 s0 lock_block = Some (locked_at X)"
  unfolding w.block_step_def by (cases X) (auto simp: F0 s0_def locked_at_def)

lemma commit_step: "w.block_step R 1 0 s0 commit_block = Some (wst CR)"
  unfolding w.block_step_def using locks_shown[of s0] by (auto simp: F0 s0_def)

lemma apply_step: "X \<noteq> R \<Longrightarrow> w.block_step X 1 1 (locked_at X) apply_block = Some (applied_at X)"
  unfolding w.block_step_def using final_shown[of "locked_at X"]
  by (cases X) (auto simp: F0 s0_def locked_at_def applied_at_def w.release_def)

lemma proper_steps:
  "w.mach.proper_digest P 1 G0 LP" "w.mach.proper_digest P 1 G0 AP"
  "w.mach.proper_digest Q 1 G0 LQ" "w.mach.proper_digest Q 1 G0 AQ" "w.mach.proper_digest R 1 G0 CR"
proof -
  show "w.mach.proper_digest P 1 G0 LP" unfolding w.mach.proper_digest_def w.mach.epoch_seq_def
    using lock_step[of P] by (intro exI[of _ "[lock_block]"]) auto
  show "w.mach.proper_digest Q 1 G0 LQ" unfolding w.mach.proper_digest_def w.mach.epoch_seq_def
    using lock_step[of Q] by (intro exI[of _ "[lock_block]"]) auto
  show "w.mach.proper_digest R 1 G0 CR" unfolding w.mach.proper_digest_def w.mach.epoch_seq_def
    using commit_step by (intro exI[of _ "[commit_block]"]) auto
  show "w.mach.proper_digest P 1 G0 AP" unfolding w.mach.proper_digest_def w.mach.epoch_seq_def
    using lock_step[of P] apply_step[of P] by (intro exI[of _ "[lock_block, apply_block]"]) auto
  show "w.mach.proper_digest Q 1 G0 AQ" unfolding w.mach.proper_digest_def w.mach.epoch_seq_def
    using lock_step[of Q] apply_step[of Q] by (intro exI[of _ "[lock_block, apply_block]"]) auto
qed

section \<open>The run\<close>

definition wsent :: "who \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> unit \<Rightarrow> (dg \<times> dg) list" where
  "wsent X t e m = (if e = 1 then (case X of P \<Rightarrow> [(G0, LP), (G0, AP)] | Q \<Rightarrow> [(G0, LQ), (G0, AQ)] | R \<Rightarrow> [(G0, CR)]) else [])"

lemma uses_here: "(Y, \<kappa>, E, c) \<in> uses X r \<Longrightarrow> r \<in> {Lock F0, Commit F0 \<Lambda>0, Apply F0 Com \<Phi>0 \<Lambda>0} \<Longrightarrow>
    c = Cert 1 G0 LP {()} \<and> Y = P \<or> c = Cert 1 G0 LQ {()} \<and> Y = Q \<or> c = Cert 1 G0 CR {()} \<and> Y = R"
  unfolding certs_def by (auto simp: F0 \<Lambda>0_def \<Phi>0_def certs_def split: if_split_asm)

interpretation w: lanes wch wst wsent "\<lambda>_ _ _. {}" "\<lambda>_. A0"
proof
  show "w.mach.follows X e (wsent X t e m)" for X t e m
    using proper_steps by (cases X) (auto simp: wsent_def w.mach.follows_def)
  fix m X t e H D i r Y \<kappa> E c
  assume a: "(H, D) \<in> set (wsent X t e m)" "i < length (wch D)" "r \<in> set (requests (wch D ! i))" "(Y, \<kappa>, E, c) \<in> uses X r"
  have "r \<in> {Lock F0, Commit F0 \<Lambda>0, Apply F0 Com \<Phi>0 \<Lambda>0}"
    using a(2,3) by (cases D) (auto simp: less_Suc_eq)
  from uses_here[OF a(4) this] show "\<forall>m' \<in> signers c. (chead c, cdig c) \<in> set (wsent Y t (cepoch c) m')"
    by (auto simp: wsent_def)
qed (auto simp: s0_def wsent_def)

lemma never_closed: "\<not> w.mach.closes c E"
proof -
  have "named b = {}" if "b \<in> set (wch D)" for b D using that by (cases D) auto
  then show ?thesis unfolding w.mach.closes_def by (metis empty_iff last_in_set)
qed

lemma only_first: "w.true_of X \<kappa> E \<Longrightarrow> E = A0"
  by (induction rule: w.inst.entries.induct) (use never_closed in auto)

lemma always_safe: "w.inst.safe quorum A0 t"
  unfolding w.inst.safe_def by simp

theorem all_safe: "w.safe_for F0 X"
  unfolding w.safe_for_def w.S1_def w.S2_def w.inst.steady_def F0
  using only_first always_safe w.inst.entries_base by metis

theorem both_apply_commit: "w.applies F0 P Com" "w.applies F0 Q Com"
proof -
  have s: "w.inst.serves X \<kappa> E t" for X \<kappa> E t
    unfolding w.inst.serves_def w.inst.closed_by_def using never_closed by blast
  have "w.inst.own P quorum A0 0 A0 (Cert 1 G0 AP {()})" "w.inst.own Q quorum A0 0 A0 (Cert 1 G0 AQ {()})"
    unfolding w.inst.own_def w.inst.exists_at_def using s w.inst.entries_base counts_here by (auto simp: wsent_def)
  moreover have "w.mach.holds_at AP 1 (carries (In F0 Com))" "w.mach.holds_at AQ 1 (carries (In F0 Com))"
    unfolding w.mach.holds_at_def using carried(3) by auto
  ultimately show "w.applies F0 P Com" "w.applies F0 Q Com" unfolding w.applies_def F0 by force+
qed

end
