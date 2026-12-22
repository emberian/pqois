(* Theorem 7 does not hold if another participant changes its roster unsafely. P's first roster certifies the lock, and closes the epoch on
   another chain without it. The arbiter is safe and commits on the lock receipt. Q recorded the hand-off first, and can never apply. *)
theory Commit_Blocked
  imports Exit
begin

datatype who = P | Q | R
datatype dg = G0 | LP | CF | LQ | FQ | CR

abbreviation one :: "unit roster" where "one \<equiv> Roster {()} 1 0"
abbreviation A0 :: "(unit, dg) entry" where "A0 \<equiv> Entry 1 one G0"
abbreviation RF :: "(unit, dg) entry" where "RF \<equiv> Entry 2 one CF"

definition F0 :: "(who, unit, dg, who, who) founding" where
  "F0 = Founding [P, Q] [R] (\<lambda>_. A0) (\<lambda>_. quorum) (\<lambda>X. X) (\<lambda>_. 0) (\<lambda>_. 1) (\<lambda>X. X) (\<lambda>X. if X = P then Q else P) 5 False UNIV"

lemma F0: "parts F0 = [P, Q]" "arbs F0 = [R]" "anchor F0 X = A0" "rule F0 X = quorum" "obj F0 X = X" "ver F0 X = 0"
  "last_lock F0 X = 1" "deadline F0 = 5" "\<not> may_exit F0" "signed F0 = UNIV" "wf_founding F0"
  unfolding F0_def wf_founding_def wf_roster_def proper_rule_def by auto

abbreviation first_cert :: "dg \<Rightarrow> (unit, dg) cert" where "first_cert D \<equiv> Cert 1 G0 D {()}"
definition \<Lambda>0 :: "who \<Rightarrow> (unit, dg) receipt" where "\<Lambda>0 X = By_Cert A0 (first_cert (if X = P then LP else LQ)) 0"
type_synonym blk0 = "(who, unit, dg, who, who) block"

definition lk :: blk0 where "lk = Block [Lock F0] {}"
definition cm :: blk0 where "cm = Block [Commit F0 \<Lambda>0] {}"
definition ho :: blk0 where "ho = Block [] {(2, one)}"
definition rc :: blk0 where "rc = Block [Record P quorum A0 (first_cert CF) RF] {}"
lemmas blk = lk_def cm_def ho_def rc_def

fun wch :: "dg \<Rightarrow> blk0 list" where
  "wch G0 = []" | "wch LP = [lk]" | "wch CF = [ho]" | "wch LQ = [lk]" | "wch FQ = [lk, rc]" | "wch CR = [cm]"

type_synonym st0 = "(who, unit, dg, who, who) lane_state"

definition s0 :: st0 where
  "s0 = \<lparr>objects = (\<lambda>x. \<lparr>version = 0, owner = x, lock = None, frozen = False\<rparr>), consumer = (\<lambda>_ _. None), refused = {},
     committed = {}, endorsed = (\<lambda>_. None), succs = (\<lambda>_ _ _. None)\<rparr>"
definition locked_at :: "who \<Rightarrow> st0" where
  "locked_at X = s0\<lparr>objects := (objects s0)(X := (objects s0 X)\<lparr>lock := Some F0, frozen := False\<rparr>)\<rparr>"
definition knows :: st0 where
  "knows = (locked_at Q)\<lparr>succs := (succs (locked_at Q))(P := (succs (locked_at Q) P)(quorum := (succs (locked_at Q) P quorum)(A0 := Some RF)))\<rparr>"

fun wst :: "dg \<Rightarrow> st0" where
  "wst G0 = s0" | "wst LP = locked_at P" | "wst CF = s0" | "wst LQ = locked_at Q" | "wst FQ = knows"
| "wst CR = s0\<lparr>committed := insert F0 (committed s0)\<rparr>"

definition key :: "blk0 list \<Rightarrow> st0 \<Rightarrow> nat \<times> bool \<times> bool" where
  "key c s = (length c, lock (objects s P) = None, F0 \<in> committed s)"

lemma lane_machine_any: "lane_machine wch wst"
proof
  fix D D' assume a: "wch D = wch D'" "wst D = wst D'"
  have "key (wch D) (wst D) = key (wch D') (wst D')" using a by simp
  then show "D = D'"
    using a(1) by (cases D; cases D') (auto simp: key_def locked_at_def knows_def s0_def F0 blk)
qed

interpretation c: lane_machine wch wst
  using lane_machine_any .

lemma walks_here: "c.walks s X \<kappa> E E" unfolding c.walks_def by simp

lemma counts_here: "D \<noteq> G0 \<Longrightarrow> c.mach.counts quorum A0 (Cert 1 G0 D {()})"
  unfolding c.mach.counts_def by (cases D) (auto simp: strict_prefix_def)

lemma closes_here: "c.mach.closes (first_cert CF) RF"
  unfolding c.mach.closes_def by (auto simp: ho_def wf_roster_def)

lemma carried: "carries (Locked F0) lk" "carries (Decided F0 Com) cm"
  unfolding carries_def by (auto simp: blk)

lemma says_R: "says F0 R oc = Decided F0 oc" unfolding says_def F0 by simp

lemma locks_shown: "c.all_locked s0 F0 \<Lambda>0"
  unfolding c.all_locked_def F0 \<Lambda>0_def using walks_here counts_here[of LP] counts_here[of LQ] carried(1) by (auto simp: F0 s0_def)

lemma lock_step: "X \<noteq> R \<Longrightarrow> c.block_step X 1 0 s0 lk = Some (locked_at X)"
  unfolding c.block_step_def lk_def by (cases X) (auto simp: F0 s0_def locked_at_def)

lemma commit_step: "c.block_step R 1 0 s0 cm = Some (wst CR)"
  unfolding c.block_step_def cm_def using locks_shown by (auto simp: F0 s0_def)

lemma record_step: "c.block_step Q 1 1 (locked_at Q) rc = Some knows"
  unfolding c.block_step_def rc_def knows_def using counts_here[of CF] closes_here by (auto simp: locked_at_def s0_def)

lemma proper_steps: "c.mach.proper_digest Q 1 G0 LQ" "c.mach.proper_digest Q 1 G0 FQ" "c.mach.proper_digest R 1 G0 CR"
proof -
  note st = lock_step[of Q] record_step commit_step
  note d = c.mach.proper_digest_def c.mach.epoch_seq_def
  show "c.mach.proper_digest Q 1 G0 LQ" unfolding d using st by (intro exI[of _ "[lk]"]) auto
  show "c.mach.proper_digest Q 1 G0 FQ" unfolding d using st by (intro exI[of _ "[lk, rc]"]) (auto simp: lk_def)
  show "c.mach.proper_digest R 1 G0 CR" unfolding d using st by (intro exI[of _ "[cm]"]) auto
qed

section \<open>The run\<close>

text \<open>Only the member of P's first roster is ever corrupt. P's second roster never signs.\<close>

definition csent :: "who \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> unit \<Rightarrow> (dg \<times> dg) list" where
  "csent X t e m = (if e = 1 then (case X of P \<Rightarrow> [(G0, LP), (G0, CF)] | Q \<Rightarrow> [(G0, LQ), (G0, FQ)] | R \<Rightarrow> [(G0, CR)]) else [])"
definition ccorrupt :: "who \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> unit set" where
  "ccorrupt X t e = (if X = P \<and> e = 1 then {()} else {})"

lemma requests_here: "x \<in> set (wch D) \<Longrightarrow> r \<in> set (requests x) \<Longrightarrow>
    r \<in> {Lock F0, Commit F0 \<Lambda>0, Record P quorum A0 (first_cert CF) RF}"
  by (cases D) (auto simp: blk)

lemma uses_here: "\<lbrakk>(Y, \<kappa>, E, c) \<in> uses X r; x \<in> set (wch D); r \<in> set (requests x)\<rbrakk> \<Longrightarrow>
    (c = first_cert LP \<or> c = first_cert CF) \<and> Y = P \<or> c = first_cert LQ \<and> Y = Q"
  using requests_here[of x D r] unfolding certs_def by (auto simp: F0 \<Lambda>0_def certs_def split: if_split_asm)

interpretation c: lanes wch wst csent ccorrupt "\<lambda>_. A0"
proof
  show "c.mach.follows X e (csent X t e m)" if "m \<notin> ccorrupt X t e" for X t e m
    using proper_steps that by (cases X) (auto simp: csent_def ccorrupt_def c.mach.follows_def)
  fix m X t e H D i r Y \<kappa> E c
  assume a: "i < length (wch D)" "r \<in> set (requests (wch D ! i))" "(Y, \<kappa>, E, c) \<in> uses X r"
  show "\<forall>m' \<in> signers c. (chead c, cdig c) \<in> set (csent Y t (cepoch c) m')"
    using uses_here[OF a(3) nth_mem[OF a(1)] a(2)] by (auto simp: csent_def)
qed (auto simp: s0_def csent_def ccorrupt_def)

lemma existing:
  assumes "c.inst.exists_at X t c" "c.mach.counts quorum E c" "roster E = one"
  shows "epoch E = 1 \<and> (chead c, cdig c) \<in> set (csent X t 1 ())"
proof -
  have "signers c = {()}" using assms(2,3) unfolding c.mach.counts_def by (auto simp: card_gt_0_iff Suc_le_eq)
  then have s: "(chead c, cdig c) \<in> set (csent X t (cepoch c) ())" using assms(1) unfolding c.inst.exists_at_def by auto
  then have "cepoch c = 1" unfolding csent_def by (auto split: if_split_asm)
  then show ?thesis using s assms(2) unfolding c.mach.counts_def by simp
qed

lemma never_close: "\<lbrakk>X \<noteq> P; c.inst.exists_at X t c; c.mach.counts quorum E c; roster E = one\<rbrakk> \<Longrightarrow> \<not> c.mach.closes c E'"
  using existing[of X t c E] unfolding c.mach.closes_def by (cases X) (auto simp: csent_def blk)

lemma only_first: "c.true_of X quorum E \<Longrightarrow> X \<noteq> P \<Longrightarrow> E = A0"
proof (induction rule: c.inst.entries.induct)
  case (entries_next E t c E')
  then show ?case using never_close[of X t c E E'] unfolding c.inst.timely_def by auto
qed simp

section \<open>The arbiter and Q are safe, both have locked, the arbiter has committed\<close>

theorem others_safe: "X \<noteq> P \<Longrightarrow> c.safe_for F0 X"
proof -
  assume X: "X \<noteq> P"
  have sa: "c.inst.safe X quorum A0 t" for t using X by (simp add: c.inst.safe_def ccorrupt_def)
  have e: "c.true_of X quorum E \<Longrightarrow> c.inst.safe X quorum E t" for E t using only_first[of X E] X sa by simp
  then show ?thesis unfolding c.safe_for_def c.S1_def c.S2_def c.inst.steady_def F0 using c.inst.entries_base by blast
qed

lemma chain_here: "\<lbrakk>X \<noteq> P; D \<noteq> G0; (G0, D) \<in> set (csent X 0 1 ())\<rbrakk> \<Longrightarrow> c.on_chain X quorum D"
proof -
  assume a: "X \<noteq> P" "D \<noteq> G0" "(G0, D) \<in> set (csent X 0 1 ())"
  have "c.inst.own X quorum A0 0 A0 (first_cert D)"
    unfolding c.inst.own_def c.inst.exists_at_def c.inst.serves_def using c.inst.entries_base counts_here[OF a(2)] a(3) by auto
  moreover have "c.steady_in F0 X" using others_safe[OF a(1)] unfolding c.safe_for_def c.S1_def by simp
  ultimately show ?thesis using c.proposition_22b_own[where F = F0 and X = X and t = 0 and E = A0 and c = "first_cert D"] unfolding F0 by simp
qed

theorem committed_and_locked:
  "c.on_chain R quorum CR" "c.mach.holds_at CR 0 (carries (says F0 R Com))"
  "c.on_chain Q quorum FQ" "c.mach.holds_at FQ 0 (carries (Locked F0))" "lock (objects (wst FQ) (obj F0 Q)) = Some F0"
  using chain_here[of R CR] chain_here[of Q FQ]
  by (auto simp: csent_def c.mach.holds_at_def carried says_R knows_def locked_at_def F0)

section \<open>Q can never apply an outcome\<close>

definition waits :: "st0 \<Rightarrow> bool" where
  "waits s \<longleftrightarrow> lock (objects s Q) = Some F0 \<and> succs s P quorum A0 = Some RF \<and> succs s P quorum RF = None \<and> succs s R quorum A0 = None"

lemma walks_from:
  assumes "c.walks s X \<kappa> A E"
  shows "E = A \<or> (\<exists>E1. succs s X \<kappa> A = Some E1 \<and> c.walks s X \<kappa> E1 E)"
  using assms unfolding c.walks_def by (cases rule: converse_rtranclpE) blast+

lemma no_final:
  assumes s: "waits s" and ex: "\<forall>(Y, \<kappa>, E, c) \<in> uses Q (Apply F0 oc \<Phi> \<Lambda>). \<exists>t. c.inst.exists_at Y t c"
  shows "\<not> c.final s F0 oc \<Phi> \<Lambda>"
proof
  assume f: "c.final s F0 oc \<Phi> \<Lambda>"
  have wR: "E = A0" if "c.walks s R quorum A0 E" for E using walks_from[OF that] s unfolding waits_def by simp
  have wP: "E = A0 \<or> E = RF" if "c.walks s P quorum A0 E" for E
  proof -
    from walks_from[OF that] s have "E = A0 \<or> c.walks s P quorum RF E" unfolding waits_def by auto
    then show ?thesis using walks_from[of s P quorum RF E] s unfolding waits_def by auto
  qed
  show False
  proof (cases oc)
    case Fail
    have o: "c.shown s F0 R (Decided F0 Fail) (\<Phi> R)" using f Fail unfolding c.final_def by (simp add: F0 says_R)
    show False
    proof (cases "\<Phi> R")
      case (By_Cert E c h)
      then have c: "E = A0" "c.mach.counts quorum E c" "h < length (wch (cdig c))" "carries (Decided F0 Fail) (wch (cdig c) ! h)"
        using o wR by (auto simp: F0)
      have "(R, quorum, E, c) \<in> uses Q (Apply F0 oc \<Phi> \<Lambda>)" using By_Cert unfolding uses.simps certs_def by (auto simp: F0)
      then obtain t where "c.inst.exists_at R t c" using ex by blast
      then have "cdig c = CR" using existing[of R t c E] c(1,2) by (auto simp: csent_def)
      then show False using c(3,4) by (auto simp: blk carries_def)
    next
      case (By_Path E h)
      then have "c.walks s R quorum A0 E" "succs s R quorum E \<noteq> None" using o by (auto simp: F0)
      then show False using wR[of E] s unfolding waits_def by simp
    qed
  next
    case Com
    have o: "c.shown s F0 P (Locked F0) (\<Lambda> P)" using f Com unfolding c.final_def c.all_locked_def by (simp add: F0)
    show False
    proof (cases "\<Lambda> P")
      case (By_Cert E c h)
      then have c: "c.walks s P quorum A0 E" "succs s P quorum E = None" "c.mach.counts quorum E c" using o by (auto simp: F0)
      then have "E = RF" using wP[OF c(1)] s unfolding waits_def by auto
      moreover have "(P, quorum, E, c) \<in> uses Q (Apply F0 oc \<Phi> \<Lambda>)" using By_Cert Com unfolding uses.simps certs_def by (auto simp: F0)
      then obtain t where "c.inst.exists_at P t c" using ex by blast
      ultimately show False using existing[of P t c E] c(3) by simp
    next
      case (By_Path E h)
      then obtain E' where p: "c.walks s P quorum A0 E" "succs s P quorum E = Some E'" "h < length (wch (start E'))" "carries (Locked F0) (wch (start E') ! h)"
        using o by (auto simp: F0)
      then have "E' = RF" using wP[OF p(1)] s unfolding waits_def by auto
      then show False using p(3,4) by (auto simp: blk carries_def)
    qed
  qed
qed

lemma waits_step:
  assumes "c.exec Q h s r = Some s'" "waits s" "\<forall>(Y, \<kappa>, E, c) \<in> uses Q r. \<exists>t. c.inst.exists_at Y t c"
  shows "waits s' \<and> emits r \<noteq> Some (In F0 oc) \<and> emits r \<noteq> Some (Exited F0 oc)"
proof -
  have ob: "obj F0 Q = Q" by (simp add: F0)
  have nx: False if g: "emits r = Some (Exited F0 oc)" for oc
    using g assms(1) F0(9) by (cases r) (auto simp: Let_def split: if_split_asm)
  have ni: False if g: "emits r = Some (In F0 oc)" for oc
  proof -
    obtain \<Phi> \<Lambda> where r: "r = Apply F0 oc \<Phi> \<Lambda>" using g by (cases r) auto
    have "c.final s F0 oc \<Phi> \<Lambda>" using assms(1) unfolding r by (auto simp: Let_def split: if_split_asm)
    then show False using no_final[OF assms(2) assms(3)[unfolded r]] by blast
  qed
  have l: "lock (objects s Q) = Some F0" using assms(2) unfolding waits_def by blast
  have L: "lock (objects s' Q) = Some F0"
    using c.exec_object[OF assms(1), of Q]
  proof (elim disjE exE conjE)
    fix G oc assume "emits r = Some (Exited G oc)" "lock (objects s Q) = Some G"
    then show ?thesis using l nx by simp
  next
    fix G oc assume "emits r = Some (In G oc)" "lock (objects s Q) = Some G"
    then show ?thesis using l ni by simp
  qed (use l in simp_all)
  have S: "succs s' X quorum E = succs s X quorum E" if x: "succs s X quorum E = None" "X = R \<and> E = A0 \<or> X = P \<and> E = RF" for X E
  proof (rule ccontr)
    assume "succs s' X quorum E \<noteq> succs s X quorum E"
    then obtain c E' where r: "r = Record X quorum E c E'" "c.mach.counts quorum E c" "c.mach.closes c E'"
      using c.exec_succs[OF assms(1), of X quorum E] by blast
    then obtain t where t: "c.inst.exists_at X t c" using assms(3) by auto
    have one: "roster E = one" using x(2) by auto
    from x(2) show False
    proof
      assume "X = R \<and> E = A0" then show False using never_close[OF _ t r(2) one] r(3) by blast
    next
      assume "X = P \<and> E = RF" then show False using existing[OF t r(2) one] by simp
    qed
  qed
  have K: "succs s' P quorum A0 = Some RF"
    using c.exec_succs[OF assms(1), of P quorum A0] assms(1,2) unfolding waits_def by (auto split: if_split_asm)
  show ?thesis using L K S assms(2) ni nx unfolding waits_def by auto
qed

text \<open>Whatever \<open>Q\<close> executes from now on, on certificates that ever exist, its object stays locked for \<open>F0\<close>, and it applies no outcome.\<close>

theorem never_applies:
  assumes "c.rseq Q (wst FQ) l s'" "\<forall>(h, r) \<in> set l. \<forall>(Y, \<kappa>, E, c) \<in> uses Q r. \<exists>t. c.inst.exists_at Y t c"
  shows "lock (objects s' (obj F0 Q)) = Some F0" "\<forall>(h, r) \<in> set l. \<forall>oc. emits r \<noteq> Some (In F0 oc) \<and> emits r \<noteq> Some (Exited F0 oc)"
proof -
  have "waits s \<Longrightarrow> c.rseq Q s l s' \<Longrightarrow> \<forall>(h, r) \<in> set l. \<forall>(Y, \<kappa>, E, c) \<in> uses Q r. \<exists>t. c.inst.exists_at Y t c \<Longrightarrow>
      waits s' \<and> (\<forall>(h, r) \<in> set l. \<forall>oc. emits r \<noteq> Some (In F0 oc) \<and> emits r \<noteq> Some (Exited F0 oc))" for s
  proof (rotate_tac 1, induction rule: c.rseq.induct)
    case (rseq_cons h s r s1 l s2)
    have u: "\<forall>(Y, \<kappa>, E, c) \<in> uses Q r. \<exists>t. c.inst.exists_at Y t c" using rseq_cons.prems(1) by simp
    have w: "waits s1 \<and> (\<forall>oc. emits r \<noteq> Some (In F0 oc) \<and> emits r \<noteq> Some (Exited F0 oc))"
      using waits_step[OF rseq_cons.hyps(1) rseq_cons.prems(2) u] by blast
    then show ?case using rseq_cons.IH rseq_cons.prems(1) by simp
  qed simp
  moreover have "waits (wst FQ)" unfolding waits_def by (simp add: knows_def locked_at_def s0_def)
  ultimately have "waits s' \<and> (\<forall>(h, r) \<in> set l. \<forall>oc. emits r \<noteq> Some (In F0 oc) \<and> emits r \<noteq> Some (Exited F0 oc))" using assms by blast
  then show "lock (objects s' (obj F0 Q)) = Some F0" "\<forall>(h, r) \<in> set l. \<forall>oc. emits r \<noteq> Some (In F0 oc) \<and> emits r \<noteq> Some (Exited F0 oc)"
    unfolding waits_def by (simp_all add: F0)
qed

end
