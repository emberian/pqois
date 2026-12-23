(* The countermodel Commit_Blocked under the rules with confirmations, second order of events, that of Commit_Blocked itself: Q records P's hand-off,
   on a chain without the lock, before it has confirmed. It can never confirm, the arbiter cannot commit and certifies fail at the deadline, and Q applies the fail *)
theory Fork_Before_Confirm
  imports Confirm_Termination
begin

datatype who = P | Q | R
datatype dg = G0 | LP | CF | LQ | FQ | AQ | RI | CR

abbreviation one :: "unit roster" where "one \<equiv> Roster {()} 1 0"
abbreviation A0 :: "(unit, dg) entry" where "A0 \<equiv> Entry 1 one G0"
abbreviation RF :: "(unit, dg) entry" where "RF \<equiv> Entry 2 one CF"

definition F0 :: "(who, unit, dg, who, who) founding" where
  "F0 = Founding [P, Q] [R] (\<lambda>_. A0) (\<lambda>_. quorum) (\<lambda>X. X) (\<lambda>_. 0) (\<lambda>_. 1) (\<lambda>X. X) (\<lambda>X. if X = P then Q else P) 1 False UNIV"

lemma F0: "parts F0 = [P, Q]" "arbs F0 = [R]" "anchor F0 X = A0" "rule F0 X = quorum" "obj F0 X = X" "ver F0 X = 0"
  "last_lock F0 X = 1" "deadline F0 = 1" "may_exit F0 = False" "signed F0 = UNIV" "wf_founding F0" "gives F0 X = (if X = P then Q else P)"
  unfolding F0_def wf_founding_def wf_roster_def proper_rule_def by auto

abbreviation first_cert :: "dg \<Rightarrow> (unit, dg) cert" where "first_cert D \<equiv> Cert 1 G0 D {()}"
abbreviation at :: "dg \<Rightarrow> nat \<Rightarrow> (unit, dg) receipt" where "at D h \<equiv> By_Cert A0 (first_cert D) h"
type_synonym blk0 = "(who, unit, dg, who, who) block"
type_synonym st0 = "(who, unit, dg, who, who) lane_state"

definition \<Phi>0 :: "who \<Rightarrow> (unit, dg) receipt" where "\<Phi>0 X = at CR 1"

definition lk :: blk0 where "lk = Block [Lock F0] {}"
definition idle :: blk0 where "idle = Block [] {}"
definition df :: blk0 where "df = Block [Decide_Fail F0] {}"
definition ho :: blk0 where "ho = Block [] {(2, one)}"
definition rc :: blk0 where "rc = Block [Record P quorum A0 (first_cert CF) RF] {}"
definition ap :: blk0 where "ap = Block [Apply F0 Fail \<Phi>0] {}"
lemmas blk = lk_def idle_def df_def ho_def rc_def ap_def

fun wch :: "dg \<Rightarrow> blk0 list" where
  "wch G0 = []" | "wch LP = [lk]" | "wch CF = [ho]" | "wch LQ = [lk]" | "wch FQ = [lk, rc]"
| "wch AQ = [lk, rc, ap]" | "wch RI = [idle]" | "wch CR = [idle, df]"

definition s0 :: st0 where
  "s0 = \<lparr>objects = (\<lambda>x. \<lparr>version = 0, owner = x, lock = None, frozen = False, confirmed = False\<rparr>), consumer = (\<lambda>_ _. None), refused = {},
     committed = {}, endorsed = (\<lambda>_. None), succs = (\<lambda>_ _ _. None)\<rparr>"
definition put :: "who \<Rightarrow> (who, unit, dg, who, who) object \<Rightarrow> st0 \<Rightarrow> st0" where
  "put X y s = s\<lparr>objects := (objects s)(X := y)\<rparr>"
definition held_by :: "who \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> (who, unit, dg, who, who) object" where
  "held_by X z c = \<lparr>version = 0, owner = X, lock = Some F0, frozen = z, confirmed = c\<rparr>"
definition learn :: "st0 \<Rightarrow> st0" where
  "learn s = s\<lparr>succs := (succs s)(P := (succs s P)(quorum := (succs s P quorum)(A0 := Some RF)))\<rparr>"
definition over :: "who \<Rightarrow> outcome \<Rightarrow> st0 \<Rightarrow> st0" where
  "over X oc s = s\<lparr>objects := (objects s)(X := \<lparr>version = 1, owner = (if oc = Com then gives F0 X else owner (objects s X)), lock = None,
       frozen = False, confirmed = False\<rparr>), consumer := (consumer s)(X := (consumer s X)(0 := Some (Some F0)))\<rparr>"
lemmas sts = s0_def put_def held_by_def learn_def over_def

fun wst :: "dg \<Rightarrow> st0" where
  "wst G0 = s0" | "wst LP = put P (held_by P False False) s0" | "wst CF = s0" | "wst LQ = put Q (held_by Q False False) s0"
| "wst FQ = learn (put Q (held_by Q False False) s0)" | "wst AQ = over Q Fail (learn (put Q (held_by Q False False) s0))" | "wst RI = s0" | "wst CR = s0"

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

lemma carried: "carries (Locked F0) lk" "carries (Decided F0 Fail) df" "carries (In F0 Fail) ap"
  unfolding carries_def by (auto simp: blk)

section \<open>Every block is valid\<close>

lemma steps:
  "m.block_step Q 1 0 s0 lk = Some (wst LQ)" "m.block_step Q 1 1 (wst LQ) rc = Some (wst FQ)" "m.block_step Q 1 2 (wst FQ) ap = Some (wst AQ)"
  "m.block_step R 1 0 s0 idle = Some s0" "m.block_step R 1 1 s0 df = Some s0"
proof -
  show "m.block_step Q 1 0 s0 lk = Some (wst LQ)" unfolding m.block_step_def lk_def by (auto simp: F0 sts)
  show "m.block_step Q 1 1 (wst LQ) rc = Some (wst FQ)"
    unfolding m.block_step_def rc_def using counts_here[of CF] closes_here by (auto simp: sts)
  have "m.final (wst FQ) F0 Fail \<Phi>0"
    unfolding m.final_def F0 \<Phi>0_def using shown_at[of CR "wst FQ" R 1 "Decided F0 Fail"] carried(2) by (auto simp: sts says_R)
  then show "m.block_step Q 1 2 (wst FQ) ap = Some (wst AQ)"
    unfolding m.block_step_def ap_def by (auto simp: F0 sts m.release_def)
  show "m.block_step R 1 0 s0 idle = Some s0" "m.block_step R 1 1 s0 df = Some s0"
    unfolding m.block_step_def blk by (auto simp: F0 sts)
qed

lemma proper_steps: "c \<in> {LQ, FQ, AQ} \<Longrightarrow> m.mach.proper_digest Q 1 G0 c" "c \<in> {RI, CR} \<Longrightarrow> m.mach.proper_digest R 1 G0 c"
proof -
  note d = m.mach.proper_digest_def m.mach.epoch_seq_def
  have two: "Suc (Suc 0) = 2" by simp
  show "c \<in> {LQ, FQ, AQ} \<Longrightarrow> m.mach.proper_digest Q 1 G0 c" unfolding d using steps(1-3)
    by (intro exI[of _ "wch c"]) (auto simp: two, auto simp: blk)
  show "c \<in> {RI, CR} \<Longrightarrow> m.mach.proper_digest R 1 G0 c" unfolding d using steps(4,5)
    by (intro exI[of _ "wch c"]) (auto, auto simp: blk)
qed

section \<open>The run\<close>

text \<open>Only the member of P's first roster is ever corrupt. P's second roster never signs.\<close>

definition csent :: "who \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> unit \<Rightarrow> (dg \<times> dg) list" where
  "csent X t e m = (if e = 1 then (case X of P \<Rightarrow> [(G0, LP), (G0, CF)] | Q \<Rightarrow> [(G0, LQ), (G0, FQ), (G0, AQ)] | R \<Rightarrow> [(G0, RI), (G0, CR)]) else [])"
definition ccorrupt :: "who \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> unit set" where
  "ccorrupt X t e = (if X = P \<and> e = 1 then {()} else {})"

lemma requests_here: "x \<in> set (wch D) \<Longrightarrow> r \<in> set (requests x) \<Longrightarrow>
    r \<in> {Lock F0, Decide_Fail F0, Record P quorum A0 (first_cert CF) RF, Apply F0 Fail \<Phi>0}"
  by (cases D) (auto simp: blk)

lemma uses_here: "\<lbrakk>(Y, \<kappa>, E, c) \<in> uses X r \<union> cites X r; x \<in> set (wch D); r \<in> set (requests x)\<rbrakk> \<Longrightarrow>
    c = first_cert CF \<and> Y = P \<or> c = first_cert CR \<and> Y = R"
  using requests_here[of x D r] unfolding certs_def by (auto simp: F0 \<Phi>0_def certs_def split: if_split_asm)

lemma follows_here: "X \<noteq> P \<Longrightarrow> m.mach.follows X 1 (csent X t 1 m)"
proof -
  have "m.mach.follows Q 1 (csent Q t 1 m)" unfolding m.mach.follows_def csent_def using proper_steps by simp
  moreover have "m.mach.follows R 1 (csent R t 1 m)" unfolding m.mach.follows_def csent_def using proper_steps by simp
  ultimately show "X \<noteq> P \<Longrightarrow> m.mach.follows X 1 (csent X t 1 m)" by (cases X) blast+
qed

lemma follows_all: "m \<notin> ccorrupt X t e \<Longrightarrow> m.mach.follows X e (csent X t e m)"
proof (cases "e = 1")
  case True
  assume "m \<notin> ccorrupt X t e"
  then have "X \<noteq> P" using True unfolding ccorrupt_def by auto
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

lemma never_close: "\<lbrakk>X \<noteq> P; m.inst.exists_at X t c; m.mach.counts quorum E c; roster E = one\<rbrakk> \<Longrightarrow> \<not> m.mach.closes c E'"
  using existing[of X t c E] unfolding m.mach.closes_def by (cases X) (auto simp: csent_def blk)

lemma only_first: "m.true_of X quorum E \<Longrightarrow> X \<noteq> P \<Longrightarrow> E = A0"
proof (induction rule: m.inst.entries.induct)
  case (entries_next E t c E')
  then show ?case using never_close[of X t c E E'] unfolding m.inst.timely_def by auto
qed simp

theorem others_safe: "X \<noteq> P \<Longrightarrow> m.safe_for F0 X"
proof -
  assume X: "X \<noteq> P"
  have sa: "m.inst.safe X quorum A0 t" for t using X by (simp add: m.inst.safe_def ccorrupt_def)
  have e: "m.true_of X quorum E \<Longrightarrow> m.inst.safe X quorum E t" for E t using only_first[of X E] X sa by simp
  then have "m.S1 F0 X" "m.S2 F0 X" unfolding m.S1_def m.S2_def m.inst.steady_def F0 using m.inst.entries_base by blast+
  then show ?thesis by (rule m.S1_S2_safe)
qed

lemma chain_here: "\<lbrakk>X \<noteq> P; D \<noteq> G0; (G0, D) \<in> set (csent X 0 1 ())\<rbrakk> \<Longrightarrow> m.on_chain X quorum D"
proof -
  assume a: "X \<noteq> P" "D \<noteq> G0" "(G0, D) \<in> set (csent X 0 1 ())"
  have "m.inst.own X quorum A0 0 A0 (first_cert D)"
    unfolding m.inst.own_def m.inst.exists_at_def m.inst.serves_def using m.inst.entries_base counts_here[OF a(2)] a(3) by auto
  moreover have "m.steady_in F0 X" using others_safe[OF a(1)] unfolding m.safe_for_def m.S1_def by simp
  ultimately show ?thesis using m.proposition_22b_own[where F = F0 and X = X and t = 0 and E = A0 and c = "first_cert D"] unfolding F0 by simp
qed

lemma chain_only: "\<lbrakk>X \<noteq> P; m.on_chain X quorum D\<rbrakk> \<Longrightarrow> (G0, D) \<in> set (csent X 0 1 ())"
proof -
  assume a: "X \<noteq> P" "m.on_chain X quorum D"
  obtain E t c where c: "m.true_of X quorum E" "m.inst.timely X quorum t E c" "cdig c = D" using a(2) unfolding m.on_chain_def by blast
  then have E: "E = A0" using only_first a(1) by blast
  have x: "m.inst.exists_at X t c" "m.mach.counts quorum E c" using c(2) unfolding m.inst.timely_def by auto
  have "chead c = G0" using x(2) E unfolding m.mach.counts_def by simp
  then show ?thesis using existing[OF x] E c(3) by (simp add: csent_def)
qed

lemma fresh_here: "m.fresh F0" unfolding m.fresh_def by (simp add: F0)

lemma done_there: "\<lbrakk>m.enabled F0 X D st; st \<in> m.steps_of F0\<rbrakk> \<Longrightarrow>
    (\<exists>oc. st = Decided F0 oc \<and> X = R \<and> (F0 \<in> committed (wst D) \<longrightarrow> False)) \<or> (\<exists>oc. st = In F0 oc \<and> X \<noteq> R \<and> version (objects (wst D) X) = 0)"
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

section \<open>The premises of the theorem on termination hold, and Q applies the fail\<close>

lemma R_failed: "m.on_chain R quorum CR" "m.mach.holds_at CR 1 (carries (says F0 R Fail))"
  using chain_here[of R CR] by (auto simp: csent_def m.mach.holds_at_def carried says_R)

lemma no_late_commit: "\<not> m.enabled F0 R D (Decided F0 Com)"
proof
  assume "m.enabled F0 R D (Decided F0 Com)"
  then obtain s' r where s: "emits r = Some (Decided F0 Com)" "\<forall>n \<ge> length (wch D). m.exec R n s' r \<noteq> None" unfolding m.enabled_def by blast
  then have "m.exec R (Suc (length (wch D))) s' r \<noteq> None" by simp
  then show False using s(1) by (cases r) (auto simp: F0 split: if_split_asm)
qed

lemma anchored_here: "X \<noteq> P \<Longrightarrow> m.true_of X (rule F0 X) (anchor F0 X)"
  using others_safe[of X] unfolding m.safe_for_def m.S1_def by blast

lemma lane_here: "X \<in> m.in_lane F0" unfolding m.in_lane_def F0 by (cases X) simp_all

theorem live_R: "m.live_for F0 R"
  unfolding m.live_for_def
proof (intro conjI allI ballI impI)
  have CR: "m.on_chain R (rule F0 R) CR" using R_failed by (simp add: F0)
  then show "\<exists>D. m.on_chain R (rule F0 R) D" by blast
  fix D st assume st: "st \<in> m.steps_of F0"
    and a: "m.on_chain R (rule F0 R) D \<and> (\<forall>D'. m.on_chain R (rule F0 R) D' \<and> prefix (wch D) (wch D') \<longrightarrow> m.enabled F0 R D' st)"
  have "D \<in> {RI, CR}" using chain_only[of R D] a by (auto simp: csent_def F0)
  then have "prefix (wch D) (wch CR)" by auto
  then have e: "m.enabled F0 R CR st" using a CR by blast
  then obtain oc where oc: "st = Decided F0 oc" using done_there[OF e st] by blast
  then have "oc = Fail" using e no_late_commit by (cases oc) auto
  then have "m.mach.holds_at CR 1 (carries st)" using R_failed(2) oc says_R by simp
  from m.chain_evident[OF fresh_here lane_here anchored_here CR this st] show "m.evident F0 R st" by simp
qed

theorem live_Q: "m.live_for F0 Q"
  unfolding m.live_for_def F0
proof (intro conjI allI ballI impI)
  have AQ: "m.on_chain Q quorum AQ" using chain_here[of Q AQ] by (simp add: csent_def)
  show "\<exists>D. m.on_chain Q quorum D" using AQ by blast
  fix D st assume st: "st \<in> m.steps_of F0"
    and a: "m.on_chain Q quorum D \<and> (\<forall>D'. m.on_chain Q quorum D' \<and> prefix (wch D) (wch D') \<longrightarrow> m.enabled F0 Q D' st)"
  have "D \<in> {LQ, FQ, AQ}" using chain_only[of Q D] a by (auto simp: csent_def)
  then have "prefix (wch D) (wch AQ)" by auto
  then have "m.enabled F0 Q AQ st" using a AQ by blast
  from done_there[OF this st] show "m.evident F0 Q st" by (auto simp: sts F0)
qed

theorem Q_terminates: "\<exists>oc. m.evident F0 R (says F0 R oc) \<and> m.evident F0 Q (In F0 oc)"
proof -
  have k: "m.mach.holds_at LQ 0 (carries (Locked F0))" by (simp add: m.mach.holds_at_def carried)
  have q: "m.on_chain Q (rule F0 Q) LQ" using chain_here[of Q LQ] by (simp add: csent_def F0)
  have r: "m.on_chain (hd (arbs F0)) (rule F0 (hd (arbs F0))) CR" using R_failed by (simp add: F0)
  have "\<exists>oc. (\<forall>R \<in> set (arbs F0). m.evident F0 R (says F0 R oc)) \<and> m.evident F0 Q (In F0 oc)"
  proof (rule m.termination_whatever_others_do[OF _ F0(11) fresh_here _ r _ _ _ live_Q q k])
    have "m.safe_for F0 R \<and> m.live_for F0 R" using others_safe[of R] live_R by blast
    then show "\<forall>R \<in> set (arbs F0). m.safe_for F0 R \<and> m.live_for F0 R" unfolding F0(2) by (metis empty_iff insert_iff list.set)
    show "m.safe_for F0 Q" using others_safe[of Q] by blast
  qed (simp_all add: F0)
  then show ?thesis by (simp add: F0)
qed

theorem Q_applies_fail: "m.on_chain Q quorum AQ" "m.mach.holds_at AQ 2 (carries (In F0 Fail))"
  using chain_here[of Q AQ] by (auto simp: csent_def m.mach.holds_at_def carried numeral_2_eq_2)

end
