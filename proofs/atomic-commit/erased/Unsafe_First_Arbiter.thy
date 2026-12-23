(* An execution of the protocol with convictions. The only arbiter is unsafe and certifies commit although nobody has confirmed. This convicts it, and Q applies a fail on an
   unsigned receipt. P erases its keys, hands over, and all of its retired validator set is corrupted afterwards. *)
theory Unsafe_First_Arbiter
  imports Convictions
begin

datatype who = P | Q | R
datatype dg = G0 | LP | HP | LQ | AQ | BC | BF

abbreviation one :: "unit roster" where "one \<equiv> Roster {()} 1 0"
abbreviation A0 :: "(unit, dg) entry" where "A0 \<equiv> Entry 1 one G0"
abbreviation RP :: "(unit, dg) entry" where "RP \<equiv> Entry 2 one HP"

definition F0 :: "(who, unit, dg, who, who) founding" where
  "F0 = Founding [P, Q] [R] (\<lambda>_. A0) (\<lambda>_. quorum) (\<lambda>X. X) (\<lambda>_. 0) (\<lambda>_. 1) (\<lambda>X. X) (\<lambda>X. if X = P then Q else P) 1 False UNIV"

lemma F0: "parts F0 = [P, Q]" "arbs F0 = [R]" "anchor F0 X = A0" "rule F0 X = quorum" "obj F0 X = X" "ver F0 X = 0"
  "last_lock F0 X = 1" "deadline F0 = 1" "may_exit F0 = False" "signed F0 = UNIV" "wf_founding F0" "gives F0 X = (if X = P then Q else P)"
  unfolding F0_def wf_founding_def wf_roster_def proper_rule_def by auto

abbreviation first_cert :: "dg \<Rightarrow> (unit, dg) cert" where "first_cert D \<equiv> Cert 1 G0 D {()}"
abbreviation at :: "dg \<Rightarrow> nat \<Rightarrow> (unit, dg) receipt" where "at D h \<equiv> By_Cert A0 (first_cert D) h"
type_synonym blk0 = "(who, unit, dg, who, who) block"
type_synonym st0 = "(who, unit, dg, who, who) lane_state"

definition \<Phi>0 :: "who \<Rightarrow> (unit, dg) receipt" where "\<Phi>0 X = at BF 0"
definition \<Gamma>0 :: "who \<Rightarrow> (unit, dg) receipt" where "\<Gamma>0 X = at (if X = P then LP else LQ) 0"

definition lk :: blk0 where "lk = Block [Lock F0] {}"
definition ho :: blk0 where "ho = Block [] {(2, one)}"
definition ap :: blk0 where "ap = Block [Apply F0 Fail \<Phi>0] {}"
definition cm :: blk0 where "cm = Block [Commit F0 \<Gamma>0] {}"
definition df :: blk0 where "df = Block [Decide_Fail F0] {}"
lemmas blk = lk_def ho_def ap_def cm_def df_def

fun wch :: "dg \<Rightarrow> blk0 list" where
  "wch G0 = []" | "wch LP = [lk]" | "wch HP = [lk, ho]" | "wch LQ = [lk]" | "wch AQ = [lk, ap]" | "wch BC = [cm]" | "wch BF = [df]"

definition s0 :: st0 where
  "s0 = \<lparr>objects = (\<lambda>x. \<lparr>version = 0, owner = x, lock = None, frozen = False, confirmed = False\<rparr>), consumer = (\<lambda>_ _. None), refused = {},
     committed = {}, endorsed = (\<lambda>_. None), succs = (\<lambda>_ _ _. None)\<rparr>"
definition lk_at :: "who \<Rightarrow> st0" where
  "lk_at X = s0\<lparr>objects := (objects s0)(X := \<lparr>version = 0, owner = X, lock = Some F0, frozen = False, confirmed = False\<rparr>)\<rparr>"
definition over :: st0 where
  "over = (lk_at Q)\<lparr>objects := (objects (lk_at Q))(Q := \<lparr>version = 1, owner = Q, lock = None, frozen = False, confirmed = False\<rparr>),
     consumer := (consumer (lk_at Q))(Q := (consumer (lk_at Q) Q)(0 := Some (Some F0)))\<rparr>"
lemmas sts = s0_def lk_at_def over_def

fun wst :: "dg \<Rightarrow> st0" where
  "wst G0 = s0" | "wst LP = lk_at P" | "wst HP = lk_at P" | "wst LQ = lk_at Q" | "wst AQ = over" | "wst BC = s0" | "wst BF = s0"

lemma lane_machine_any: "lane_machine wch wst"
proof
  fix D D' assume a: "wch D = wch D'" "wst D = wst D'"
  have "lock (objects (wst D) P) = None \<longleftrightarrow> lock (objects (wst D') P) = None" using a by simp
  then show "D = D'" using a(1) by (cases D; cases D') (auto simp: sts blk)
qed

interpretation m: lane_machine wch wst
  using lane_machine_any .

lemma walks_here: "m.walks s X \<kappa> E E" unfolding m.walks_def by simp

lemma counts_here: "D \<noteq> G0 \<Longrightarrow> m.mach.counts quorum A0 (first_cert D)"
  unfolding m.mach.counts_def by (cases D) (auto simp: strict_prefix_def)

lemma says_R: "says F0 R oc = Decided F0 oc" unfolding says_def F0 by simp

lemma steps:
  "m.block_step P 1 0 s0 lk = Some (lk_at P)" "m.block_step P 1 1 (lk_at P) ho = Some (lk_at P)"
  "m.block_step Q 1 0 s0 lk = Some (lk_at Q)" "m.block_step Q 1 1 (lk_at Q) ap = Some over"
proof -
  show "m.block_step P 1 0 s0 lk = Some (lk_at P)" "m.block_step Q 1 0 s0 lk = Some (lk_at Q)" unfolding m.block_step_def lk_def by (auto simp: F0 sts)
  show "m.block_step P 1 1 (lk_at P) ho = Some (lk_at P)" unfolding m.block_step_def ho_def by (auto simp: wf_roster_def)
  have "m.shown (lk_at Q) F0 R (Decided F0 Fail) (at BF 0)"
    using walks_here counts_here[of BF] by (simp add: F0 sts carries_def df_def)
  then have "m.final (lk_at Q) F0 Fail \<Phi>0" unfolding m.final_def \<Phi>0_def by (simp add: F0 says_R)
  then show "m.block_step Q 1 1 (lk_at Q) ap = Some over" unfolding m.block_step_def ap_def by (auto simp: F0 sts m.release_def)
qed

text \<open>The commit is not valid, since no confirmation can be shown.\<close>

lemma commit_invalid: "m.block_step R 1 0 s0 cm = None"
proof -
  have "\<not> carries (Confirmed F0) lk" unfolding carries_def lk_def by simp
  then have "\<not> m.all_confirmed s0 F0 \<Gamma>0" unfolding m.all_confirmed_def \<Gamma>0_def by (simp add: F0)
  then show ?thesis unfolding m.block_step_def cm_def by simp
qed

lemma proper_steps: "D \<in> {LP, HP} \<Longrightarrow> m.mach.proper_digest P 1 G0 D" "D \<in> {LQ, AQ} \<Longrightarrow> m.mach.proper_digest Q 1 G0 D"
  "\<not> m.mach.proper_digest R 1 G0 BC"
proof -
  note d = m.mach.proper_digest_def m.mach.epoch_seq_def
  show "D \<in> {LP, HP} \<Longrightarrow> m.mach.proper_digest P 1 G0 D" unfolding d using steps(1,2)
    by (intro exI[of _ "wch D"]) (auto, auto simp: blk)
  show "D \<in> {LQ, AQ} \<Longrightarrow> m.mach.proper_digest Q 1 G0 D" unfolding d using steps(3,4)
    by (intro exI[of _ "wch D"]) (auto, auto simp: blk)
  show "\<not> m.mach.proper_digest R 1 G0 BC" unfolding d using commit_invalid by simp
qed

section \<open>Signatures, corruption, unsigned receipts\<close>

text \<open>The key of the member of \<open>P\<close> for the first epoch is taken at time 1, after the handover. It has been erased, so no message is added.\<close>

definition csent :: "who \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> unit \<Rightarrow> (dg \<times> dg) list" where
  "csent X t e m = (if e = 1 then (case X of P \<Rightarrow> [(G0, LP), (G0, HP)] | Q \<Rightarrow> [(G0, LQ), (G0, AQ)] | R \<Rightarrow> [(G0, BC)]) else [])"
definition ccorrupt :: "who \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> unit set" where
  "ccorrupt X t e = (if e = 1 \<and> (X = R \<or> X = P \<and> 1 \<le> t) then {()} else {})"
definition cblank :: "who \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> unit \<Rightarrow> (dg \<times> dg) list" where
  "cblank X t e m = (if e = 1 \<and> X = R then [(G0, BF), (G0, BC)] else [])"

lemma follows_all: "X \<noteq> R \<Longrightarrow> m.mach.follows X e (csent X t e m)"
  using proper_steps(1,2) by (cases X) (auto simp: m.mach.follows_def csent_def)

interpretation m: signed_lanes wch wst csent ccorrupt "\<lambda>_. A0"
proof
  show "m.mach.follows X e (csent X t e m)" if "m \<notin> ccorrupt X t e" for X t e m
  proof (cases "X = R")
    case True then have "e \<noteq> 1" using that by (auto simp: ccorrupt_def)
    then show ?thesis by (simp add: csent_def m.mach.follows_def)
  qed (rule follows_all)
qed (auto simp: sts csent_def ccorrupt_def)

lemma commit_exists: "m.inst.real R quorum t A0 (first_cert BC)"
  unfolding m.inst.real_def m.inst.exists_at_def using counts_here[of BC] by (simp add: csent_def)

theorem arbiter_convicted: "m.convicted_by F0 R t"
proof -
  have "m.mach.guilty R 1 {(G0, BC), (G0, BC)}" unfolding m.mach.guilty_def using m.mach.follows_proper proper_steps(3) by blast
  then show ?thesis unfolding m.convicted_by_def F0 using commit_exists m.inst.entries_base by (intro exI[of _ A0] exI[of _ "first_cert BC"]) simp
qed

lemma requests_here: "\<lbrakk>(H, D) \<in> set (csent X t e m); X \<noteq> R; i < length (wch D); r \<in> set (requests (wch D ! i))\<rbrakk> \<Longrightarrow> r = Lock F0 \<or> r = Apply F0 Fail \<Phi>0"
  by (cases X; cases i) (auto simp: csent_def blk split: if_split_asm)

interpretation m: convicting_lanes wch wst csent ccorrupt "\<lambda>_. A0" cblank
proof
  show "\<exists>F. Y \<in> set (arbs F) \<and> m.convicted_by F Y t" if "x \<in> set (cblank Y t e m)" for x Y t e m
    using that arbiter_convicted by (intro exI[of _ F0]) (auto simp: cblank_def F0 split: if_split_asm)
  fix m X t e H D i r Y \<kappa> E c
  assume a: "m \<notin> ccorrupt X t e" "(H, D) \<in> set (csent X t e m)" "i < length (wch D)" "r \<in> set (requests (wch D ! i))" "(Y, \<kappa>, E, c) \<in> uses X r \<union> cites X r"
  have "X \<noteq> R" using a(1,2) by (auto simp: ccorrupt_def csent_def split: if_split_asm)
  from requests_here[OF a(2) this a(3,4)] a(5) have r: "r = Apply F0 Fail \<Phi>0" by auto
  then have Y: "Y = R" "E = A0" "c = first_cert BF" using a(5) by (auto simp: certs_def F0 \<Phi>0_def)
  have "(F0, E, c) \<in> slot r Y" unfolding r Y by (simp add: F0 \<Phi>0_def)
  moreover have "\<forall>m' \<in> signers c. (chead c, cdig c) \<in> set (cblank Y t (cepoch c) m')" unfolding Y by (simp add: cblank_def)
  ultimately show "(\<forall>m' \<in> signers c. (chead c, cdig c) \<in> set (csent Y t (cepoch c) m'))
      \<or> (\<exists>F. (F, E, c) \<in> slot r Y \<and> m.convicted_by F Y t \<and> (\<forall>m' \<in> signers c. (chead c, cdig c) \<in> set (cblank Y t (cepoch c) m')))"
    using arbiter_convicted unfolding Y by blast
qed (auto simp: cblank_def)

section \<open>P has handed over, its retired validator set is corrupted, and it is safe for all that\<close>

lemma existing:
  assumes "m.inst.exists_at X t c" "m.mach.counts quorum E c" "roster E = one"
  shows "epoch E = 1 \<and> start E = G0 \<and> cepoch c = 1 \<and> (G0, cdig c) \<in> set (csent X t 1 ())"
proof -
  have "signers c = {()}" using assms(2,3) unfolding m.mach.counts_def by (auto simp: card_gt_0_iff Suc_le_eq)
  then have s: "(chead c, cdig c) \<in> set (csent X t (cepoch c) ())" using assms(1) unfolding m.inst.exists_at_def by auto
  then have "cepoch c = 1" "chead c = G0" unfolding csent_def by (auto split: if_split_asm who.splits)
  then show ?thesis using s assms(2) unfolding m.mach.counts_def by simp
qed

theorem P_hands_over: "m.inst.closed_by P quorum A0 0"
proof -
  have "m.inst.exists_at P 0 (first_cert HP)" unfolding m.inst.exists_at_def by (simp add: csent_def)
  moreover have "m.mach.closes (first_cert HP) RP" unfolding m.mach.closes_def by (simp add: ho_def wf_roster_def)
  ultimately show ?thesis unfolding m.inst.closed_by_def using counts_here[of HP] by blast
qed

lemma entries_here: "m.inst.true_entry X quorum A0 E \<Longrightarrow> X \<noteq> R \<Longrightarrow> E = A0 \<or> X = P \<and> E = RP"
proof (induction rule: m.inst.entries.induct)
  case (entries_next E t c E')
  have c: "m.inst.exists_at X t c" "m.mach.counts quorum E c" using entries_next.hyps(2) unfolding m.inst.timely_def by blast+
  have "roster E = one" using entries_next by auto
  from existing[OF c this] have x: "cepoch c = 1" "(G0, cdig c) \<in> set (csent X t 1 ())" by blast+
  have h: "(epoch E', roster E') \<in> named (last (wch (cdig c)))" "start E' = cdig c" using entries_next.hyps(3) unfolding m.mach.closes_def by blast+
  have "X = P \<and> cdig c = HP" using x(2) h(1) entries_next.prems by (cases X) (auto simp: csent_def blk)
  then show ?case using h by (cases E') (auto simp: ho_def)
qed simp

theorem participants_erasing:
  assumes X: "X \<noteq> R" shows "m.erasing F0 X"
proof -
  have "m.inst.safe X quorum E t" if E: "m.inst.true_entry X quorum A0 E" "m.inst.serves X quorum E t" for E t
  proof (cases "X = P \<and> E = A0")
    case True
    then have "t = 0" using E(2) P_hands_over unfolding m.inst.serves_def by blast
    then show ?thesis using True by (simp add: m.inst.safe_def ccorrupt_def)
  next
    case False
    then have "ccorrupt X t (epoch E) = {}" "roster E = one" using entries_here[OF E(1) X] X by (auto simp: ccorrupt_def)
    then show ?thesis by (simp add: m.inst.safe_def)
  qed
  moreover have "m.inst.erases X" unfolding m.inst.erases_def by (simp add: csent_def)
  ultimately show ?thesis unfolding m.erasing_def m.inst.steady_def F0 using m.inst.entries_base by blast
qed

theorem P_corrupted_late: "ccorrupt P 0 1 = {}" "\<not> m.inst.safe P quorum A0 1"
  by (simp_all add: ccorrupt_def m.inst.safe_def)

section \<open>The hypotheses about convictions hold, and Q applies the fail\<close>

theorem only_arbiter_excused: "m.sound_excuses F0"
  unfolding m.sound_excuses_def m.excused_def
  using m.convicted_by_convictable[OF arbiter_convicted[of 0]] by (auto simp: cblank_def split: if_split_asm)

lemma R_never_closes: "\<lbrakk>m.w.inst.real R quorum t E c; roster E = one\<rbrakk> \<Longrightarrow> \<not> m.mach.closes c E'"
proof
  assume a: "m.w.inst.real R quorum t E c" "roster E = one" "m.mach.closes c E'"
  have "signers c = {()}" using a(1,2) unfolding m.w.inst.real_def m.mach.counts_def by (auto simp: card_gt_0_iff Suc_le_eq)
  then have "(chead c, cdig c) \<in> set (m.sent' R t (cepoch c) ())" using a(1) unfolding m.w.inst.real_def m.w.inst.exists_at_def by auto
  then have "cdig c = BC \<or> cdig c = BF" unfolding m.sent'_def by (auto simp: csent_def cblank_def split: if_split_asm)
  then show False using a(3) unfolding m.mach.closes_def by (auto simp: blk)
qed

theorem receipts_supplied: "m.supplied F0"
  unfolding m.supplied_def
proof (intro ballI impI allI, elim conjE)
  fix X E oc assume X: "X \<in> set (arbs F0)" and e: "m.w.inst.entries (m.w.inst.real X (rule F0 X)) (anchor F0 X) E"
  have R: "X = R" using X by (simp add: F0)
  have E: "E = A0" using e unfolding R F0
  proof (induction rule: m.w.inst.entries.induct)
    case (entries_next E t c E') then show ?case using R_never_closes[of t E c E'] by simp
  qed simp
  let ?D = "if oc = Com then BC else BF"
  have "m.mach.holds_at ?D 0 (carries (says F0 R oc))" unfolding says_R m.mach.holds_at_def by (cases oc) (auto simp: carries_def blk)
  moreover have "\<forall>m \<in> signers (first_cert ?D). (chead (first_cert ?D), cdig (first_cert ?D)) \<in> set (cblank R 0 (cepoch (first_cert ?D)) m)" by (simp add: cblank_def)
  moreover have "m.mach.counts quorum A0 (first_cert ?D)" by (rule counts_here) simp
  ultimately show "\<exists>t c h. m.mach.counts (rule F0 X) E c \<and> length (wch (start E)) \<le> h
     \<and> m.mach.holds_at (cdig c) h (carries (says F0 X oc)) \<and> (\<forall>m \<in> signers c. (chead c, cdig c) \<in> set (cblank X t (cepoch c) m))"
    unfolding R E F0 by (intro exI[of _ 0] exI[of _ "first_cert ?D"]) simp
qed

theorem Q_applies_fail: "m.w.applies F0 Q Fail"
proof -
  have "m.w.inst.exists_at Q 0 (first_cert AQ)" unfolding m.w.inst.exists_at_def m.sent'_def by (simp add: csent_def)
  then have "m.w.inst.own Q quorum A0 0 A0 (first_cert AQ)"
    unfolding m.w.inst.own_def m.w.inst.serves_def using m.w.inst.entries_base counts_here[of AQ] by simp
  moreover have "m.mach.holds_at AQ 1 (carries (In F0 Fail))" unfolding m.mach.holds_at_def by (simp add: carries_def ap_def)
  ultimately show ?thesis unfolding m.w.applies_def F0 by (metis cert.sel(3))
qed

end
