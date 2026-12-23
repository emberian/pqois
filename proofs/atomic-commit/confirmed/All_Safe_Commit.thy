(* Every instance of the transaction is safe and live, and both participants apply the commit. Z is an instance outside the transaction. *)
theory All_Safe_Commit
  imports Confirm_Termination
begin

datatype who = P | Q | R | Z
datatype dg = G0 | LP | KP | AP | LQ | KQ | AQ | CR

abbreviation one :: "unit roster" where "one \<equiv> Roster {()} 1 0"
abbreviation A0 :: "(unit, dg) entry" where "A0 \<equiv> Entry 1 one G0"

definition F0 :: "(who, unit, dg, who, who) founding" where
  "F0 = Founding [P, Q] [R] (\<lambda>_. A0) (\<lambda>_. quorum) (\<lambda>X. X) (\<lambda>_. 0) (\<lambda>_. 1) (\<lambda>X. X) (\<lambda>X. if X = P then Q else P) 1 False UNIV"

lemma F0: "parts F0 = [P, Q]" "arbs F0 = [R]" "anchor F0 X = A0" "rule F0 X = quorum" "obj F0 X = X" "ver F0 X = 0"
  "last_lock F0 X = 1" "deadline F0 = 1" "may_exit F0 = False" "signed F0 = UNIV" "wf_founding F0" "gives F0 X = (if X = P then Q else P)"
  unfolding F0_def wf_founding_def wf_roster_def proper_rule_def by auto

abbreviation first_cert :: "dg \<Rightarrow> (unit, dg) cert" where "first_cert D \<equiv> Cert 1 G0 D {()}"
abbreviation at :: "dg \<Rightarrow> nat \<Rightarrow> (unit, dg) receipt" where "at D h \<equiv> By_Cert A0 (first_cert D) h"
type_synonym blk0 = "(who, unit, dg, who, who) block"
type_synonym st0 = "(who, unit, dg, who, who) lane_state"

definition \<Lambda>0 :: "who \<Rightarrow> (unit, dg) receipt" where "\<Lambda>0 X = at (if X = P then LP else LQ) 0"
definition \<Gamma>0 :: "who \<Rightarrow> (unit, dg) receipt" where "\<Gamma>0 X = at (if X = P then KP else KQ) 1"
definition \<Phi>0 :: "who \<Rightarrow> (unit, dg) receipt" where "\<Phi>0 X = at CR 0"

definition lk :: blk0 where "lk = Block [Lock F0] {}"
definition cf :: blk0 where "cf = Block [Confirm F0 \<Lambda>0] {}"
definition cm :: blk0 where "cm = Block [Commit F0 \<Gamma>0] {}"
definition ap :: blk0 where "ap = Block [Apply F0 Com \<Phi>0] {}"
lemmas blk = lk_def cf_def cm_def ap_def

fun wch :: "dg \<Rightarrow> blk0 list" where
  "wch G0 = []" | "wch LP = [lk]" | "wch KP = [lk, cf]" | "wch AP = [lk, cf, ap]" | "wch LQ = [lk]" | "wch KQ = [lk, cf]"
| "wch AQ = [lk, cf, ap]" | "wch CR = [cm]"

definition s0 :: st0 where
  "s0 = \<lparr>objects = (\<lambda>x. \<lparr>version = 0, owner = x, lock = None, frozen = False, confirmed = False\<rparr>), consumer = (\<lambda>_ _. None), refused = {},
     committed = {}, endorsed = (\<lambda>_. None), succs = (\<lambda>_ _ _. None)\<rparr>"
definition put :: "who \<Rightarrow> (who, unit, dg, who, who) object \<Rightarrow> st0 \<Rightarrow> st0" where
  "put X y s = s\<lparr>objects := (objects s)(X := y)\<rparr>"
definition held_by :: "who \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> (who, unit, dg, who, who) object" where
  "held_by X z c = \<lparr>version = 0, owner = X, lock = Some F0, frozen = z, confirmed = c\<rparr>"
definition over :: "who \<Rightarrow> outcome \<Rightarrow> st0 \<Rightarrow> st0" where
  "over X oc s = s\<lparr>objects := (objects s)(X := \<lparr>version = 1, owner = (if oc = Com then gives F0 X else owner (objects s X)), lock = None,
       frozen = False, confirmed = False\<rparr>), consumer := (consumer s)(X := (consumer s X)(0 := Some (Some F0)))\<rparr>"
lemmas sts = s0_def put_def held_by_def over_def

fun wst :: "dg \<Rightarrow> st0" where
  "wst G0 = s0" | "wst LP = put P (held_by P False False) s0" | "wst KP = put P (held_by P False True) s0" | "wst AP = over P Com (put P (held_by P False True) s0)"
| "wst LQ = put Q (held_by Q False False) s0" | "wst KQ = put Q (held_by Q False True) s0"
| "wst AQ = over Q Com (put Q (held_by Q False True) s0)" | "wst CR = s0\<lparr>committed := {F0}\<rparr>"

definition key :: "blk0 list \<Rightarrow> st0 \<Rightarrow> nat \<times> bool \<times> bool \<times> nat" where
  "key c s = (length c, lock (objects s P) = None, F0 \<in> committed s, version (objects s P))"

lemma lane_machine_any: "lane_machine wch wst"
proof
  fix D D' assume a: "wch D = wch D'" "wst D = wst D'"
  have "key (wch D) (wst D) = key (wch D') (wst D')" using a by simp
  then show "D = D'"
    using a(1) by (cases D; cases D') (auto simp: key_def sts F0 blk )
qed

interpretation m: lane_machine wch wst
  using lane_machine_any .

lemma walks_here: "m.walks s X \<kappa> E E" unfolding m.walks_def by simp

lemma counts_here: "D \<noteq> G0 \<Longrightarrow> m.mach.counts quorum A0 (first_cert D)"
  unfolding m.mach.counts_def by (cases D) (auto simp: strict_prefix_def)

lemma says_R: "says F0 R oc = Decided F0 oc" unfolding says_def F0 by simp

lemma shown_at: "\<lbrakk>D \<noteq> G0; succs s X quorum A0 = None; h < length (wch D); carries st (wch D ! h)\<rbrakk> \<Longrightarrow> m.shown s F0 X st (at D h)"
  using walks_here counts_here[of D] by (simp add: F0)

lemma carried: "carries (Locked F0) lk" "carries (Confirmed F0) cf" "carries (Decided F0 Com) cm" "carries (In F0 Com) ap"
  unfolding carries_def by (auto simp: blk)

section \<open>Every block is valid\<close>

lemma steps:
  "X \<in> {P, Q} \<Longrightarrow> m.block_step X 1 0 s0 lk = Some (put X (held_by X False False) s0)"
  "X \<in> {P, Q} \<Longrightarrow> m.block_step X 1 1 (put X (held_by X False False) s0) cf = Some (put X (held_by X False True) s0)"
  "m.block_step R 1 0 s0 cm = Some (wst CR)"
  "m.block_step Q 1 2 (wst KQ) ap = Some (wst AQ)" "m.block_step P 1 2 (wst KP) ap = Some (wst AP)"
proof -
  show "X \<in> {P, Q} \<Longrightarrow> m.block_step X 1 0 s0 lk = Some (put X (held_by X False False) s0)"
    unfolding m.block_step_def lk_def by (cases X) (auto simp: F0 sts)
  have "m.all_locked s F0 \<Lambda>0" if "succs s = succs s0" for s
    unfolding m.all_locked_def F0 \<Lambda>0_def using that shown_at[of LP s P 0 "Locked F0"] shown_at[of LQ s Q 0 "Locked F0"] carried(1) by (auto simp: sts)
  then show "X \<in> {P, Q} \<Longrightarrow> m.block_step X 1 1 (put X (held_by X False False) s0) cf = Some (put X (held_by X False True) s0)"
    unfolding m.block_step_def cf_def by (cases X) (auto simp: F0 sts)
  have "m.all_confirmed s0 F0 \<Gamma>0"
    unfolding m.all_confirmed_def F0 \<Gamma>0_def using shown_at[of KP s0 P 1 "Confirmed F0"] shown_at[of KQ s0 Q 1 "Confirmed F0"] carried(2) by (auto simp: sts)
  then show "m.block_step R 1 0 s0 cm = Some (wst CR)"
    unfolding m.block_step_def cm_def by (auto simp: F0 sts)
  have "m.final (wst KP) F0 Com \<Phi>0" "m.final (wst KQ) F0 Com \<Phi>0"
    unfolding m.final_def F0 \<Phi>0_def using shown_at[of CR "wst KP" R 0 "Decided F0 Com"] shown_at[of CR "wst KQ" R 0 "Decided F0 Com"] carried(3)
    by (auto simp: sts says_R)
  then show "m.block_step Q 1 2 (wst KQ) ap = Some (wst AQ)" "m.block_step P 1 2 (wst KP) ap = Some (wst AP)"
    unfolding m.block_step_def ap_def by (auto simp: F0 sts m.release_def)
qed

lemma proper_steps: "c \<in> {LQ, KQ, AQ} \<Longrightarrow> m.mach.proper_digest Q 1 G0 c" "c \<in> {LP, KP, AP} \<Longrightarrow> m.mach.proper_digest P 1 G0 c"
  "m.mach.proper_digest R 1 G0 CR"
proof -
  note d = m.mach.proper_digest_def m.mach.epoch_seq_def
  have two: "Suc (Suc 0) = 2" by simp
  show "c \<in> {LQ, KQ, AQ} \<Longrightarrow> m.mach.proper_digest Q 1 G0 c" unfolding d using steps(1,2)[of Q] steps(4)
    by (intro exI[of _ "wch c"]) (auto simp: two, auto simp: blk)
  show "c \<in> {LP, KP, AP} \<Longrightarrow> m.mach.proper_digest P 1 G0 c" unfolding d using steps(1,2)[of P] steps(5)
    by (intro exI[of _ "wch c"]) (auto simp: two, auto simp: blk)
  show "m.mach.proper_digest R 1 G0 CR" unfolding d using steps(3) by (intro exI[of _ "[cm]"]) auto
qed

section \<open>The run\<close>

text \<open>No member of an instance of the transaction is ever corrupt.\<close>

definition csent :: "who \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> unit \<Rightarrow> (dg \<times> dg) list" where
  "csent X t e m = (if e = 1 then (case X of P \<Rightarrow> [(G0, LP), (G0, KP), (G0, AP)] | Q \<Rightarrow> [(G0, LQ), (G0, KQ), (G0, AQ)] | R \<Rightarrow> [(G0, CR)] | Z \<Rightarrow> []) else [])"
definition ccorrupt :: "who \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> unit set" where
  "ccorrupt X t e = (if X = Z \<and> e = 1 then {()} else {})"

lemma requests_here: "x \<in> set (wch D) \<Longrightarrow> r \<in> set (requests x) \<Longrightarrow>
    r \<in> {Lock F0, Confirm F0 \<Lambda>0, Commit F0 \<Gamma>0, Apply F0 Com \<Phi>0}"
  by (cases D) (auto simp: blk)

lemma uses_here: "\<lbrakk>(Y, \<kappa>, E, c) \<in> uses X r \<union> cites X r; x \<in> set (wch D); r \<in> set (requests x)\<rbrakk> \<Longrightarrow>
    (c = first_cert LP \<or> c = first_cert KP) \<and> Y = P \<or> (c = first_cert LQ \<or> c = first_cert KQ) \<and> Y = Q \<or> c = first_cert CR \<and> Y = R"
  using requests_here[of x D r] unfolding certs_def by (auto simp: F0 \<Lambda>0_def \<Gamma>0_def \<Phi>0_def certs_def split: if_split_asm)

lemma follows_here: "X \<noteq> Z \<Longrightarrow> m.mach.follows X 1 (csent X t 1 m)"
proof -
  have "m.mach.follows Q 1 (csent Q t 1 m)" unfolding m.mach.follows_def csent_def using proper_steps by simp
  moreover have "m.mach.follows P 1 (csent P t 1 m)" unfolding m.mach.follows_def csent_def using proper_steps by simp
  moreover have "m.mach.follows R 1 (csent R t 1 m)" unfolding m.mach.follows_def csent_def using proper_steps by simp
  ultimately show "X \<noteq> Z \<Longrightarrow> m.mach.follows X 1 (csent X t 1 m)" by (cases X) blast+
qed

lemma follows_all: "m \<notin> ccorrupt X t e \<Longrightarrow> m.mach.follows X e (csent X t e m)"
proof (cases "e = 1")
  case True
  assume "m \<notin> ccorrupt X t e"
  then have "X \<noteq> Z" using True unfolding ccorrupt_def by auto
  then show ?thesis using follows_here True by blast
next
  case False then show ?thesis unfolding m.mach.follows_def csent_def by simp
qed

interpretation m: lanes wch wst csent ccorrupt "\<lambda>_. A0"
proof
  show "m.mach.follows X e (csent X t e m)" if "m \<notin> ccorrupt X t e" for X t e m
    using follows_all[OF that] .
  fix m X t e H D i r Y \<kappa> E c
  assume a: "i < length (wch D)" "r \<in> set (requests (wch D ! i))" "(Y, \<kappa>, E, c) \<in> uses X r \<union> cites X r"
  show "\<forall>m' \<in> signers c. (chead c, cdig c) \<in> set (csent Y t (cepoch c) m')"
    using uses_here[OF a(3) nth_mem[OF a(1)] a(2)] by (auto simp: csent_def)
qed (auto simp: sts csent_def ccorrupt_def)

lemma existing:
  assumes "m.inst.exists_at X t c" "m.mach.counts quorum E c" "roster E = one"
  shows "epoch E = 1 \<and> (chead c, cdig c) \<in> set (csent X t 1 ())"
proof -
  have "signers c = {()}" using assms(2,3) unfolding m.mach.counts_def by (auto simp: card_gt_0_iff Suc_le_eq)
  then have s: "(chead c, cdig c) \<in> set (csent X t (cepoch c) ())" using assms(1) unfolding m.inst.exists_at_def by auto
  then have "cepoch c = 1" unfolding csent_def by (auto split: if_split_asm)
  then show ?thesis using s assms(2) unfolding m.mach.counts_def by simp
qed

lemma never_close: "\<lbrakk>X \<noteq> Z; m.inst.exists_at X t c; m.mach.counts quorum E c; roster E = one\<rbrakk> \<Longrightarrow> \<not> m.mach.closes c E'"
  using existing[of X t c E] unfolding m.mach.closes_def by (cases X) (auto simp: csent_def blk)

lemma only_first: "m.true_of X quorum E \<Longrightarrow> X \<noteq> Z \<Longrightarrow> E = A0"
proof (induction rule: m.inst.entries.induct)
  case (entries_next E t c E')
  then show ?case using never_close[of X t c E E'] unfolding m.inst.timely_def by auto
qed simp

theorem others_safe: "X \<noteq> Z \<Longrightarrow> m.safe_for F0 X"
proof -
  assume X: "X \<noteq> Z"
  have sa: "m.inst.safe X quorum A0 t" for t using X by (simp add: m.inst.safe_def ccorrupt_def)
  have e: "m.true_of X quorum E \<Longrightarrow> m.inst.safe X quorum E t" for E t using only_first[of X E] X sa by simp
  then have "m.S1 F0 X" "m.S2 F0 X" unfolding m.S1_def m.S2_def m.inst.steady_def F0 using m.inst.entries_base by blast+
  then show ?thesis by (rule m.S1_S2_safe)
qed

lemma chain_here: "\<lbrakk>X \<noteq> Z; D \<noteq> G0; (G0, D) \<in> set (csent X 0 1 ())\<rbrakk> \<Longrightarrow> m.on_chain X quorum D"
proof -
  assume a: "X \<noteq> Z" "D \<noteq> G0" "(G0, D) \<in> set (csent X 0 1 ())"
  have "m.inst.own X quorum A0 0 A0 (first_cert D)"
    unfolding m.inst.own_def m.inst.exists_at_def m.inst.serves_def using m.inst.entries_base counts_here[OF a(2)] a(3) by auto
  moreover have "m.steady_in F0 X" using others_safe[OF a(1)] unfolding m.safe_for_def m.S1_def by simp
  ultimately show ?thesis using m.proposition_22b_own[where F = F0 and X = X and t = 0 and E = A0 and c = "first_cert D"] unfolding F0 by simp
qed

lemma chain_only: "\<lbrakk>X \<noteq> Z; m.on_chain X quorum D\<rbrakk> \<Longrightarrow> (G0, D) \<in> set (csent X 0 1 ())"
proof -
  assume a: "X \<noteq> Z" "m.on_chain X quorum D"
  obtain E t c where c: "m.true_of X quorum E" "m.inst.timely X quorum t E c" "cdig c = D" using a(2) unfolding m.on_chain_def by blast
  then have E: "E = A0" using only_first a(1) by blast
  have x: "m.inst.exists_at X t c" "m.mach.counts quorum E c" using c(2) unfolding m.inst.timely_def by auto
  have "chead c = G0" using x(2) E unfolding m.mach.counts_def by simp
  then show ?thesis using existing[OF x] E c(3) by (simp add: csent_def)
qed

lemma fresh_here: "m.fresh F0" unfolding m.fresh_def by (simp add: F0)

lemma done_there: "\<lbrakk>m.enabled F0 X D st; st \<in> m.steps_of F0\<rbrakk> \<Longrightarrow>
    (\<exists>oc. st = Decided F0 oc \<and> X = R \<and> (F0 \<in> committed (wst D) \<longrightarrow> False)) \<or> (\<exists>oc. st = In F0 oc \<and> X \<in> {P, Q} \<and> version (objects (wst D) X) = 0)"
proof -
  assume a: "m.enabled F0 X D st" "st \<in> m.steps_of F0"
  obtain s' r where s: "m.catches_up F0 X (wst D) s'" "emits r = Some st" "m.exec X (length (wch D)) s' r \<noteq> None"
    using a(1) unfolding m.enabled_def by blast
  have o: "objects s' = objects (wst D)" "committed s' = committed (wst D)" using m.catches_up_effect[OF s(1)] m.catches_up_records[OF s(1)] by auto
  from a(2) show ?thesis
  proof (cases rule: m.steps_of.cases)
    case (1 oc) then show ?thesis using s(2,3) o by (cases r) (auto simp: F0 split: if_split_asm)
  next
    case (2 oc) then show ?thesis using s(2,3) o by (cases r) (auto simp: F0 split: if_split_asm)
  next
    case (3 oc) then show ?thesis using s(2,3) o by (cases r) (cases X; auto simp: F0 Let_def split: if_split_asm)+
  qed
qed

section \<open>The premises of the theorem on termination hold, and Q applies the commit\<close>

lemma R_decided: "m.on_chain R quorum CR" "m.mach.holds_at CR 0 (carries (says F0 R Com))"
  using chain_here[of R CR] by (auto simp: csent_def m.mach.holds_at_def carried says_R)

theorem live_R: "m.live_for F0 R"
  unfolding m.live_for_def F0
proof (intro conjI allI ballI impI)
  show "\<exists>D. m.on_chain R quorum D" using R_decided by blast
  fix D st assume st: "st \<in> m.steps_of F0"
    and a: "m.on_chain R quorum D \<and> (\<forall>D'. m.on_chain R quorum D' \<and> prefix (wch D) (wch D') \<longrightarrow> m.enabled F0 R D' st)"
  have "D = CR" using chain_only[of R D] a by (simp add: csent_def)
  then have "m.enabled F0 R CR st" using a by simp
  from done_there[OF this st] show "m.evident F0 R st" by auto
qed

theorem live_Q: "m.live_for F0 Q"
  unfolding m.live_for_def F0
proof (intro conjI allI ballI impI)
  have AQ: "m.on_chain Q quorum AQ" using chain_here[of Q AQ] by (simp add: csent_def)
  show "\<exists>D. m.on_chain Q quorum D" using AQ by blast
  fix D st assume st: "st \<in> m.steps_of F0"
    and a: "m.on_chain Q quorum D \<and> (\<forall>D'. m.on_chain Q quorum D' \<and> prefix (wch D) (wch D') \<longrightarrow> m.enabled F0 Q D' st)"
  have "D \<in> {LQ, KQ, AQ}" using chain_only[of Q D] a by (auto simp: csent_def)
  then have "prefix (wch D) (wch AQ)" by auto
  then have "m.enabled F0 Q AQ st" using a AQ by blast
  from done_there[OF this st] show "m.evident F0 Q st" by (auto simp: sts F0)
qed

theorem Q_terminates: "\<exists>oc. m.evident F0 R (says F0 R oc) \<and> m.evident F0 Q (In F0 oc)"
proof -
  have k: "m.mach.holds_at LQ 0 (carries (Locked F0))" by (simp add: m.mach.holds_at_def carried)
  have q: "m.on_chain Q (rule F0 Q) LQ" using chain_here[of Q LQ] by (simp add: csent_def F0)
  have r: "m.on_chain (hd (arbs F0)) (rule F0 (hd (arbs F0))) CR" using R_decided by (simp add: F0)
  have "\<exists>oc. (\<forall>R \<in> set (arbs F0). m.evident F0 R (says F0 R oc)) \<and> m.evident F0 Q (In F0 oc)"
  proof (rule m.termination_whatever_others_do[OF _ F0(11) fresh_here _ r _ _ _ live_Q q k])
    have "m.safe_for F0 R \<and> m.live_for F0 R" using others_safe[of R] live_R by blast
    then show "\<forall>R \<in> set (arbs F0). m.safe_for F0 R \<and> m.live_for F0 R" unfolding F0(2) by (metis empty_iff insert_iff list.set)
    show "m.safe_for F0 Q" using others_safe[of Q] by blast
  qed (simp_all add: F0)
  then show ?thesis by (simp add: F0)
qed

theorem Q_applies_commit: "m.on_chain Q quorum AQ" "m.mach.holds_at AQ 2 (carries (In F0 Com))"
  using chain_here[of Q AQ] by (auto simp: csent_def m.mach.holds_at_def carried numeral_2_eq_2)

theorem everybody_safe: "X \<in> m.in_lane F0 \<Longrightarrow> m.safe_for F0 X"
  by (rule others_safe) (auto simp: m.in_lane_def F0)

theorem both_apply_commit: "m.applies F0 P Com" "m.applies F0 Q Com"
proof -
  have o: "m.inst.own X quorum A0 0 A0 (first_cert D)" if "X \<noteq> Z" "D \<noteq> G0" "(G0, D) \<in> set (csent X 0 1 ())" for X D
    unfolding m.inst.own_def m.inst.exists_at_def m.inst.serves_def using m.inst.entries_base counts_here[OF that(2)] that(3) by auto
  have h: "m.mach.holds_at AP 2 (carries (In F0 Com))" "m.mach.holds_at AQ 2 (carries (In F0 Com))"
    by (simp_all add: m.mach.holds_at_def carried numeral_2_eq_2)
  show "m.applies F0 P Com" using o[of P AP] h(1) unfolding m.applies_def F0 by (fastforce simp: csent_def)
  show "m.applies F0 Q Com" using o[of Q AQ] h(2) unfolding m.applies_def F0 by (fastforce simp: csent_def)
qed

end
