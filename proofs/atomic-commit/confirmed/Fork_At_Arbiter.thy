(* The countermodel Exit_Blocked under the new rules. The arbiter's first roster certifies the commit, and on another chain without it a hand-off.
   P applies the commit. Q records the hand-off first and freezes. It leaves with the commit, on P's statement and a dossier of the arbiter's certificate *)
theory Fork_At_Arbiter
  imports Confirm_Leave
begin

datatype who = P | Q | R
datatype dg = G0 | LP | KP | AP | LQ | KQ | HQ | FQ | EQ | CR | CF

abbreviation one :: "unit roster" where "one \<equiv> Roster {()} 1 0"
abbreviation A0 :: "(unit, dg) entry" where "A0 \<equiv> Entry 1 one G0"
abbreviation RF :: "(unit, dg) entry" where "RF \<equiv> Entry 2 one CF"

definition F0 :: "(who, unit, dg, who, who) founding" where
  "F0 = Founding [P, Q] [R] (\<lambda>_. A0) (\<lambda>_. quorum) (\<lambda>X. X) (\<lambda>_. 0) (\<lambda>_. 1) (\<lambda>X. X) (\<lambda>X. if X = P then Q else P) 5 True UNIV"

lemma F0: "parts F0 = [P, Q]" "arbs F0 = [R]" "anchor F0 X = A0" "rule F0 X = quorum" "obj F0 X = X" "ver F0 X = 0"
  "last_lock F0 X = 1" "deadline F0 = 5" "may_exit F0 = True" "signed F0 = UNIV" "wf_founding F0" "gives F0 X = (if X = P then Q else P)"
  unfolding F0_def wf_founding_def wf_roster_def proper_rule_def by auto

abbreviation first_cert :: "dg \<Rightarrow> (unit, dg) cert" where "first_cert D \<equiv> Cert 1 G0 D {()}"
abbreviation at :: "dg \<Rightarrow> nat \<Rightarrow> (unit, dg) receipt" where "at D h \<equiv> By_Cert A0 (first_cert D) h"
type_synonym blk0 = "(who, unit, dg, who, who) block"
type_synonym st0 = "(who, unit, dg, who, who) lane_state"

definition \<Lambda>0 :: "who \<Rightarrow> (unit, dg) receipt" where "\<Lambda>0 X = at (if X = P then LP else LQ) 0"
definition \<Gamma>0 :: "who \<Rightarrow> (unit, dg) receipt" where "\<Gamma>0 X = at (if X = P then KP else KQ) 1"
definition \<Phi>0 :: "who \<Rightarrow> (unit, dg) receipt" where "\<Phi>0 X = at CR 0"
definition \<Omega>0 :: "who \<Rightarrow> outcome option \<times> (unit, dg) receipt" where "\<Omega>0 X = (Some Com, at (if X = P then AP else KQ) 2)"
definition \<Delta>0 :: "who \<Rightarrow> (unit, dg) dossier" where "\<Delta>0 X = Dossier [] A0 (first_cert CR) 0"

definition lk :: blk0 where "lk = Block [Lock F0] {}"
definition cf :: blk0 where "cf = Block [Confirm F0 \<Lambda>0] {}"
definition cm :: blk0 where "cm = Block [Commit F0 \<Gamma>0] {}"
definition ho :: blk0 where "ho = Block [] {(2, one)}"
definition rc :: blk0 where "rc = Block [Record R quorum A0 (first_cert CF) RF] {}"
definition ap :: blk0 where "ap = Block [Apply F0 Com \<Phi>0] {}"
definition fz :: blk0 where "fz = Block [Freeze F0] {}"
definition ex :: blk0 where "ex = Block [Exit F0 Com \<Omega>0 \<Delta>0] {}"
lemmas blk = lk_def cf_def cm_def ho_def rc_def ap_def fz_def ex_def

fun wch :: "dg \<Rightarrow> blk0 list" where
  "wch G0 = []" | "wch LP = [lk]" | "wch KP = [lk, cf]" | "wch AP = [lk, cf, ap]" | "wch LQ = [lk]" | "wch KQ = [lk, cf]"
| "wch HQ = [lk, cf, rc]" | "wch FQ = [lk, cf, rc, fz]" | "wch EQ = [lk, cf, rc, fz, ex]" | "wch CR = [cm]" | "wch CF = [ho]"

definition s0 :: st0 where
  "s0 = \<lparr>objects = (\<lambda>x. \<lparr>version = 0, owner = x, lock = None, frozen = False, confirmed = False\<rparr>), consumer = (\<lambda>_ _. None), refused = {},
     committed = {}, endorsed = (\<lambda>_. None), succs = (\<lambda>_ _ _. None)\<rparr>"
definition put :: "who \<Rightarrow> (who, unit, dg, who, who) object \<Rightarrow> st0 \<Rightarrow> st0" where
  "put X y s = s\<lparr>objects := (objects s)(X := y)\<rparr>"
definition held_by :: "who \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> (who, unit, dg, who, who) object" where
  "held_by X z c = \<lparr>version = 0, owner = X, lock = Some F0, frozen = z, confirmed = c\<rparr>"
definition learn :: "st0 \<Rightarrow> st0" where
  "learn s = s\<lparr>succs := (succs s)(R := (succs s R)(quorum := (succs s R quorum)(A0 := Some RF)))\<rparr>"
definition over :: "who \<Rightarrow> outcome \<Rightarrow> st0 \<Rightarrow> st0" where
  "over X oc s = s\<lparr>objects := (objects s)(X := \<lparr>version = 1, owner = (if oc = Com then gives F0 X else owner (objects s X)), lock = None,
       frozen = False, confirmed = False\<rparr>), consumer := (consumer s)(X := (consumer s X)(0 := Some (Some F0)))\<rparr>"
lemmas sts = s0_def put_def held_by_def learn_def over_def

fun wst :: "dg \<Rightarrow> st0" where
  "wst G0 = s0" | "wst LP = put P (held_by P False False) s0" | "wst KP = put P (held_by P False True) s0"
| "wst AP = over P Com (put P (held_by P False True) s0)" | "wst LQ = put Q (held_by Q False False) s0" | "wst KQ = put Q (held_by Q False True) s0"
| "wst HQ = learn (put Q (held_by Q False True) s0)" | "wst FQ = learn (put Q (held_by Q True True) s0)"
| "wst EQ = over Q Com (learn (put Q (held_by Q True True) s0))" | "wst CR = s0\<lparr>committed := {F0}\<rparr>" | "wst CF = s0"

definition key :: "blk0 list \<Rightarrow> st0 \<Rightarrow> nat \<times> bool \<times> bool" where
  "key c s = (length c, lock (objects s P) = None, F0 \<in> committed s)"

lemma lane_machine_any: "lane_machine wch wst"
proof
  fix D D' assume a: "wch D = wch D'" "wst D = wst D'"
  have "key (wch D) (wst D) = key (wch D') (wst D')" using a by simp
  then show "D = D'"
    using a(1) by (cases D; cases D') (auto simp: key_def sts F0 blk)
qed

interpretation m: lane_machine wch wst
  using lane_machine_any .

lemma walks_here: "m.walks s X \<kappa> E E" unfolding m.walks_def by simp

lemma counts_here: "D \<noteq> G0 \<Longrightarrow> m.mach.counts quorum A0 (first_cert D)"
  unfolding m.mach.counts_def by (cases D) (auto simp: strict_prefix_def)

lemma closes_here: "m.mach.closes (first_cert CF) RF"
  unfolding m.mach.closes_def by (auto simp: ho_def wf_roster_def)

lemma says_R: "says F0 R oc = Decided F0 oc" unfolding says_def F0 by simp

lemma shown_at: "\<lbrakk>D \<noteq> G0; succs s X quorum A0 = None; h < length (wch D); carries st (wch D ! h)\<rbrakk> \<Longrightarrow> m.shown s F0 X st (at D h)"
  using walks_here counts_here[of D] by (simp add: F0)

lemma carried: "carries (Locked F0) lk" "carries (Confirmed F0) cf" "carries (Decided F0 Com) cm" "carries (In F0 Com) ap"
  "carries (Out F0) fz" "carries (Exited F0 Com) ex"
  unfolding carries_def by (auto simp: blk)

section \<open>Every block is valid\<close>

lemma steps:
  "X \<noteq> R \<Longrightarrow> m.block_step X 1 0 s0 lk = Some (put X (held_by X False False) s0)"
  "X \<noteq> R \<Longrightarrow> m.block_step X 1 1 (put X (held_by X False False) s0) cf = Some (put X (held_by X False True) s0)"
  "m.block_step P 1 2 (wst KP) ap = Some (wst AP)"
  "m.block_step Q 1 2 (wst KQ) rc = Some (wst HQ)"
  "m.block_step Q 1 3 (wst HQ) fz = Some (wst FQ)"
  "m.block_step Q 1 4 (wst FQ) ex = Some (wst EQ)"
proof -
  show "X \<noteq> R \<Longrightarrow> m.block_step X 1 0 s0 lk = Some (put X (held_by X False False) s0)"
    unfolding m.block_step_def lk_def by (cases X) (auto simp: F0 sts)
  have "m.all_locked s F0 \<Lambda>0" if "succs s = succs s0" for s
    unfolding m.all_locked_def F0 \<Lambda>0_def using that shown_at[of LP s P 0 "Locked F0"] shown_at[of LQ s Q 0 "Locked F0"] carried(1) by (auto simp: sts)
  then show "X \<noteq> R \<Longrightarrow> m.block_step X 1 1 (put X (held_by X False False) s0) cf = Some (put X (held_by X False True) s0)"
    unfolding m.block_step_def cf_def by (cases X) (auto simp: F0 sts)
  have "m.final (wst KP) F0 Com \<Phi>0"
    unfolding m.final_def F0 \<Phi>0_def using shown_at[of CR "wst KP" R 0 "Decided F0 Com"] carried(3) by (auto simp: sts says_R)
  then show "m.block_step P 1 2 (wst KP) ap = Some (wst AP)"
    unfolding m.block_step_def ap_def by (auto simp: F0 sts m.release_def)
  show "m.block_step Q 1 2 (wst KQ) rc = Some (wst HQ)"
    unfolding m.block_step_def rc_def using counts_here[of CF] closes_here by (auto simp: sts)
  show "m.block_step Q 1 3 (wst HQ) fz = Some (wst FQ)"
    unfolding m.block_step_def fz_def by (auto simp: F0 sts)
  have "m.shown (wst FQ) F0 P (In F0 Com) (at AP 2)"
    by (rule shown_at) (auto simp: sts carried numeral_2_eq_2)
  moreover have "m.cited F0 R (Decided F0 Com) (Dossier [] A0 (first_cert CR) 0)"
    unfolding m.cited_def using counts_here[of CR] carried(3) by (simp add: F0)
  ultimately have "m.exit_shown (wst FQ) Q F0 Com \<Omega>0 \<Delta>0"
  proof -
    assume a: "m.shown (wst FQ) F0 P (In F0 Com) (at AP 2)" "m.cited F0 R (Decided F0 Com) (Dossier [] A0 (first_cert CR) 0)"
    have p: "set (parts F0) - {Q} = {P}" "set (arbs F0) = {R}" by (auto simp: F0)
    have o: "\<Omega>0 P = (Some Com, at AP 2)" by (simp add: \<Omega>0_def)
    show ?thesis unfolding m.exit_shown_def p using a by (simp add: o m.other_out_def \<Delta>0_def says_R del: m.shown.simps)
  qed
  then show "m.block_step Q 1 4 (wst FQ) ex = Some (wst EQ)"
    unfolding m.block_step_def ex_def by (auto simp: F0 sts m.release_def)
qed

lemma proper_steps: "c \<in> {LQ, KQ, HQ, FQ, EQ} \<Longrightarrow> m.mach.proper_digest Q 1 G0 c" "c \<in> {LP, KP, AP} \<Longrightarrow> m.mach.proper_digest P 1 G0 c"
proof -
  note d = m.mach.proper_digest_def m.mach.epoch_seq_def
  have two: "Suc (Suc 0) = 2" "Suc 2 = 3" "Suc 3 = 4" by simp_all
  show "c \<in> {LQ, KQ, HQ, FQ, EQ} \<Longrightarrow> m.mach.proper_digest Q 1 G0 c" unfolding d using steps(1,2)[of Q] steps(4-6)
    by (intro exI[of _ "wch c"]) (auto simp: two, auto simp: blk)
  show "c \<in> {LP, KP, AP} \<Longrightarrow> m.mach.proper_digest P 1 G0 c" unfolding d using steps(1,2)[of P] steps(3)
    by (intro exI[of _ "wch c"]) (auto simp: two, auto simp: blk)
qed

section \<open>The run\<close>

text \<open>Only the member of the arbiter's first roster is ever corrupt. Its second roster never signs.\<close>

definition csent :: "who \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> unit \<Rightarrow> (dg \<times> dg) list" where
  "csent X t e m = (if e = 1 then (case X of P \<Rightarrow> [(G0, LP), (G0, KP), (G0, AP)] | Q \<Rightarrow> [(G0, LQ), (G0, KQ), (G0, HQ), (G0, FQ), (G0, EQ)] | R \<Rightarrow> [(G0, CR), (G0, CF)]) else [])"
definition ccorrupt :: "who \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> unit set" where
  "ccorrupt X t e = (if X = R \<and> e = 1 then {()} else {})"

lemma requests_here: "x \<in> set (wch D) \<Longrightarrow> r \<in> set (requests x) \<Longrightarrow>
    r \<in> {Lock F0, Confirm F0 \<Lambda>0, Commit F0 \<Gamma>0, Record R quorum A0 (first_cert CF) RF, Apply F0 Com \<Phi>0, Freeze F0, Exit F0 Com \<Omega>0 \<Delta>0}"
  by (cases D) (auto simp: blk)

lemma uses_here: "\<lbrakk>(Y, \<kappa>, E, c) \<in> uses X r \<union> cites X r; x \<in> set (wch D); r \<in> set (requests x)\<rbrakk> \<Longrightarrow>
    (c = first_cert LP \<or> c = first_cert KP \<or> c = first_cert AP) \<and> Y = P \<or> (c = first_cert LQ \<or> c = first_cert KQ) \<and> Y = Q
    \<or> (c = first_cert CR \<or> c = first_cert CF) \<and> Y = R"
  using requests_here[of x D r] unfolding certs_def
  by (auto simp: F0 \<Lambda>0_def \<Gamma>0_def \<Phi>0_def \<Omega>0_def \<Delta>0_def certs_def dossier_certs_def split: if_split_asm)

lemma follows_here: "X \<noteq> R \<Longrightarrow> m.mach.follows X 1 (csent X t 1 m)"
proof -
  have "m.mach.follows Q 1 (csent Q t 1 m)" unfolding m.mach.follows_def csent_def using proper_steps by simp
  moreover have "m.mach.follows P 1 (csent P t 1 m)" unfolding m.mach.follows_def csent_def using proper_steps by simp
  ultimately show "X \<noteq> R \<Longrightarrow> m.mach.follows X 1 (csent X t 1 m)" by (cases X) blast+
qed

lemma follows_all: "m \<notin> ccorrupt X t e \<Longrightarrow> m.mach.follows X e (csent X t e m)"
proof (cases "e = 1")
  case True
  assume "m \<notin> ccorrupt X t e"
  then have "X \<noteq> R" using True unfolding ccorrupt_def by auto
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

lemma never_close: "\<lbrakk>X \<noteq> R; m.inst.exists_at X t c; m.mach.counts quorum E c; roster E = one\<rbrakk> \<Longrightarrow> \<not> m.mach.closes c E'"
  using existing[of X t c E] unfolding m.mach.closes_def by (cases X) (auto simp: csent_def blk)

lemma only_first: "m.true_of X quorum E \<Longrightarrow> X \<noteq> R \<Longrightarrow> E = A0"
proof (induction rule: m.inst.entries.induct)
  case (entries_next E t c E')
  then show ?case using never_close[of X t c E E'] unfolding m.inst.timely_def by auto
qed simp

theorem others_safe: "X \<noteq> R \<Longrightarrow> m.safe_for F0 X"
proof -
  assume X: "X \<noteq> R"
  have sa: "m.inst.safe X quorum A0 t" for t using X by (simp add: m.inst.safe_def ccorrupt_def)
  have e: "m.true_of X quorum E \<Longrightarrow> m.inst.safe X quorum E t" for E t using only_first[of X E] X sa by simp
  then have "m.S1 F0 X" "m.S2 F0 X" unfolding m.S1_def m.S2_def m.inst.steady_def F0 using m.inst.entries_base by blast+
  then show ?thesis by (rule m.S1_S2_safe)
qed

lemma chain_here: "\<lbrakk>X \<noteq> R; D \<noteq> G0; (G0, D) \<in> set (csent X 0 1 ())\<rbrakk> \<Longrightarrow> m.on_chain X quorum D"
proof -
  assume a: "X \<noteq> R" "D \<noteq> G0" "(G0, D) \<in> set (csent X 0 1 ())"
  have "m.inst.own X quorum A0 0 A0 (first_cert D)"
    unfolding m.inst.own_def m.inst.exists_at_def m.inst.serves_def using m.inst.entries_base counts_here[OF a(2)] a(3) by auto
  moreover have "m.steady_in F0 X" using others_safe[OF a(1)] unfolding m.safe_for_def m.S1_def by simp
  ultimately show ?thesis using m.proposition_22b_own[where F = F0 and X = X and t = 0 and E = A0 and c = "first_cert D"] unfolding F0 by simp
qed

lemma chain_only: "\<lbrakk>X \<noteq> R; m.on_chain X quorum D\<rbrakk> \<Longrightarrow> (G0, D) \<in> set (csent X 0 1 ())"
proof -
  assume a: "X \<noteq> R" "m.on_chain X quorum D"
  obtain E t c where c: "m.true_of X quorum E" "m.inst.timely X quorum t E c" "cdig c = D" using a(2) unfolding m.on_chain_def by blast
  then have E: "E = A0" using only_first a(1) by blast
  have x: "m.inst.exists_at X t c" "m.mach.counts quorum E c" using c(2) unfolding m.inst.timely_def by auto
  have "chead c = G0" using x(2) E unfolding m.mach.counts_def by simp
  then show ?thesis using existing[OF x] E c(3) by (simp add: csent_def)
qed

section \<open>P and Q are safe, and both apply the commit\<close>

text \<open>The assumption on the arbiter that the old theorem needed fails here, and Q's lock ends all the same.\<close>

theorem both_apply_commit:
  "m.applies F0 P Com" "m.applies F0 Q Com" "m.safe_for F0 P" "m.safe_for F0 Q"
proof -
  have o: "m.inst.own X quorum A0 0 A0 (first_cert D)" if "X \<noteq> R" "D \<noteq> G0" "(G0, D) \<in> set (csent X 0 1 ())" for X D
    unfolding m.inst.own_def m.inst.exists_at_def m.inst.serves_def using m.inst.entries_base counts_here[OF that(2)] that(3) by auto
  have h: "m.mach.holds_at AP 2 (carries (In F0 Com))" "m.mach.holds_at EQ 4 (carries (Exited F0 Com))"
    by (simp_all add: m.mach.holds_at_def carried numeral_2_eq_2 eval_nat_numeral)
  show "m.applies F0 P Com" using o[of P AP] h(1) unfolding m.applies_def F0 by (fastforce simp: csent_def)
  show "m.applies F0 Q Com" using o[of Q EQ] h(2) unfolding m.applies_def F0 by (fastforce simp: csent_def)
  show "m.safe_for F0 P" "m.safe_for F0 Q" using others_safe by simp_all
qed

theorem Q_was_frozen_after_the_hand_off:
  "succs (wst FQ) R quorum A0 = Some RF" "frozen (objects (wst FQ) (obj F0 Q))" "lock (objects (wst EQ) (obj F0 Q)) = None"
  by (simp_all add: sts F0)

end
