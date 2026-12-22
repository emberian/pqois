(* Theorem 25(d) does not hold for arbiters that change their roster unsafely. The arbiter's first roster commits F, and closes the epoch
   on another chain without F. One participant applies the commit on the first certificate. The other records the hand-off, freezes, and can never leave. *)
theory Exit_Blocked
  imports Exit
begin

datatype who = P | Q | R
datatype dg = G0 | LP | AP | LQ | FQ | CR | CF

abbreviation one :: "unit roster" where "one \<equiv> Roster {()} 1 0"
abbreviation A0 :: "(unit, dg) entry" where "A0 \<equiv> Entry 1 one G0"
abbreviation RF :: "(unit, dg) entry" where "RF \<equiv> Entry 2 one CF"

definition F0 :: "(who, unit, dg, who, who) founding" where
  "F0 = Founding [P, Q] [R] (\<lambda>_. A0) (\<lambda>_. quorum) (\<lambda>X. X) (\<lambda>_. 0) (\<lambda>_. 1) (\<lambda>X. X) (\<lambda>X. if X = P then Q else P) 5 True UNIV"

lemma F0: "parts F0 = [P, Q]" "arbs F0 = [R]" "anchor F0 X = A0" "rule F0 X = quorum" "obj F0 X = X" "ver F0 X = 0"
  "last_lock F0 X = 1" "deadline F0 = 5" "may_exit F0" "signed F0 = UNIV" "wf_founding F0"
  unfolding F0_def wf_founding_def wf_roster_def proper_rule_def by auto

abbreviation first_cert :: "dg \<Rightarrow> (unit, dg) cert" where "first_cert D \<equiv> Cert 1 G0 D {()}"
definition \<Lambda>0 :: "who \<Rightarrow> (unit, dg) receipt" where "\<Lambda>0 X = By_Cert A0 (first_cert (if X = P then LP else LQ)) 0"
definition \<Phi>0 :: "who \<Rightarrow> (unit, dg) receipt" where "\<Phi>0 X = By_Cert A0 (first_cert CR) 0"

type_synonym blk0 = "(who, unit, dg, who, who) block"

definition lk :: blk0 where "lk = Block [Lock F0] {}"
definition cm :: blk0 where "cm = Block [Commit F0 \<Lambda>0] {}"
definition ho :: blk0 where "ho = Block [] {(2, one)}"
definition rc :: blk0 where "rc = Block [Record R quorum A0 (first_cert CF) RF] {}"
definition ap :: blk0 where "ap = Block [Apply F0 Com \<Phi>0 \<Lambda>0] {}"
definition fz :: blk0 where "fz = Block [Freeze F0] {}"
lemmas blk = lk_def cm_def ho_def rc_def ap_def fz_def

fun wch :: "dg \<Rightarrow> blk0 list" where
  "wch G0 = []" | "wch LP = [lk]" | "wch AP = [lk, ap]" | "wch LQ = [lk]" | "wch FQ = [lk, rc, fz]" | "wch CR = [cm]" | "wch CF = [ho]"

type_synonym st0 = "(who, unit, dg, who, who) lane_state"

definition s0 :: st0 where
  "s0 = \<lparr>objects = (\<lambda>x. \<lparr>version = 0, owner = x, lock = None, frozen = False\<rparr>), consumer = (\<lambda>_ _. None), refused = {},
     committed = {}, endorsed = (\<lambda>_. None), succs = (\<lambda>_ _ _. None)\<rparr>"
definition locked_at :: "who \<Rightarrow> st0" where
  "locked_at X = s0\<lparr>objects := (objects s0)(X := (objects s0 X)\<lparr>lock := Some F0, frozen := False\<rparr>)\<rparr>"
definition knows :: st0 where
  "knows = (locked_at Q)\<lparr>succs := (succs (locked_at Q))(R := (succs (locked_at Q) R)(quorum := (succs (locked_at Q) R quorum)(A0 := Some RF)))\<rparr>"
definition stuck :: st0 where
  "stuck = knows\<lparr>objects := (objects knows)(Q := (objects knows Q)\<lparr>frozen := True\<rparr>)\<rparr>"
definition applied_at :: st0 where
  "applied_at = (locked_at P)
     \<lparr>objects := (objects (locked_at P))(P := \<lparr>version = Suc 0, owner = gives F0 P, lock = None, frozen = False\<rparr>),
      consumer := (consumer (locked_at P))(P := (consumer (locked_at P) P)(0 := Some (Some F0)))\<rparr>"

fun wst :: "dg \<Rightarrow> st0" where
  "wst G0 = s0" | "wst LP = locked_at P" | "wst AP = applied_at" | "wst LQ = locked_at Q" | "wst FQ = stuck"
| "wst CR = s0\<lparr>committed := insert F0 (committed s0)\<rparr>" | "wst CF = s0"

definition key :: "blk0 list \<Rightarrow> st0 \<Rightarrow> nat \<times> bool \<times> bool" where
  "key c s = (length c, lock (objects s P) = None, F0 \<in> committed s)"

lemma lane_machine_any: "lane_machine wch wst"
proof
  fix D D' assume a: "wch D = wch D'" "wst D = wst D'"
  have "key (wch D) (wst D) = key (wch D') (wst D')" using a by simp
  then show "D = D'"
    using a(1) by (cases D; cases D') (auto simp: key_def locked_at_def applied_at_def stuck_def knows_def s0_def F0 blk)
qed

interpretation b: lane_machine wch wst
  using lane_machine_any .

lemma walks_here: "b.walks s X \<kappa> E E" unfolding b.walks_def by simp

lemma counts_here: "D \<noteq> G0 \<Longrightarrow> b.mach.counts quorum A0 (Cert 1 G0 D {()})"
  unfolding b.mach.counts_def by (cases D) (auto simp: strict_prefix_def)

lemma closes_here: "b.mach.closes (first_cert CF) RF"
  unfolding b.mach.closes_def by (auto simp: ho_def wf_roster_def)

lemma carried: "carries (Locked F0) lk" "carries (Decided F0 Com) cm" "carries (In F0 Com) ap" "carries (Out F0) fz"
  unfolding carries_def by (auto simp: blk)

lemma says_R: "says F0 R oc = Decided F0 oc" unfolding says_def F0 by simp

lemma locks_shown: "succs s = (\<lambda>_ _ _. None) \<Longrightarrow> b.all_locked s F0 \<Lambda>0"
  unfolding b.all_locked_def F0 \<Lambda>0_def using walks_here counts_here[of LP] counts_here[of LQ] carried(1) by (auto simp: F0)

lemma final_shown: "succs s = (\<lambda>_ _ _. None) \<Longrightarrow> b.final s F0 Com \<Phi>0 \<Lambda>0"
  unfolding b.final_def using locks_shown walks_here counts_here[of CR] carried(2) by (auto simp: F0 \<Phi>0_def says_R)

lemma lock_step: "X \<noteq> R \<Longrightarrow> b.block_step X 1 0 s0 lk = Some (locked_at X)"
  unfolding b.block_step_def lk_def by (cases X) (auto simp: F0 s0_def locked_at_def)

lemma record_step: "b.block_step Q 1 1 (locked_at Q) rc = Some knows"
  unfolding b.block_step_def rc_def knows_def using counts_here[of CF] closes_here by (auto simp: locked_at_def s0_def)

lemma freeze_step: "b.block_step Q 1 2 knows fz = Some stuck"
  unfolding b.block_step_def fz_def stuck_def by (auto simp: F0 knows_def locked_at_def s0_def)

lemma apply_step: "b.block_step P 1 1 (locked_at P) ap = Some applied_at"
  unfolding b.block_step_def ap_def using final_shown[of "locked_at P"]
  by (auto simp: F0 s0_def locked_at_def applied_at_def b.release_def)

lemma proper_steps:
  "b.mach.proper_digest P 1 G0 LP" "b.mach.proper_digest P 1 G0 AP" "b.mach.proper_digest Q 1 G0 LQ" "b.mach.proper_digest Q 1 G0 FQ"
proof -
  note st = lock_step[of P] lock_step[of Q] record_step freeze_step apply_step
  note d = b.mach.proper_digest_def b.mach.epoch_seq_def
  show "b.mach.proper_digest P 1 G0 LP" unfolding d using st by (intro exI[of _ "[lk]"]) auto
  show "b.mach.proper_digest P 1 G0 AP" unfolding d using st by (intro exI[of _ "[lk, ap]"]) (auto simp: lk_def)
  show "b.mach.proper_digest Q 1 G0 LQ" unfolding d using st by (intro exI[of _ "[lk]"]) auto
  show "b.mach.proper_digest Q 1 G0 FQ" unfolding d using st by (intro exI[of _ "[lk, rc, fz]"]) (auto simp: lk_def rc_def numeral_2_eq_2)
qed

section \<open>The run\<close>

text \<open>Nobody but the member of the arbiter's first roster is ever corrupt. The arbiter's second roster never signs.\<close>

definition bsent :: "who \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> unit \<Rightarrow> (dg \<times> dg) list" where
  "bsent X t e m = (if e = 1 then (case X of P \<Rightarrow> [(G0, LP), (G0, AP)] | Q \<Rightarrow> [(G0, LQ), (G0, FQ)] | R \<Rightarrow> [(G0, CR), (G0, CF)]) else [])"
definition bcorrupt :: "who \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> unit set" where
  "bcorrupt X t e = (if X = R \<and> e = 1 then {()} else {})"

lemma requests_here: "x \<in> set (wch D) \<Longrightarrow> r \<in> set (requests x) \<Longrightarrow>
    r \<in> {Lock F0, Commit F0 \<Lambda>0, Record R quorum A0 (first_cert CF) RF, Apply F0 Com \<Phi>0 \<Lambda>0, Freeze F0}"
  by (cases D) (auto simp: blk)

lemma uses_here: "\<lbrakk>(Y, \<kappa>, E, c) \<in> uses X r; x \<in> set (wch D); r \<in> set (requests x)\<rbrakk> \<Longrightarrow>
    c = first_cert LP \<and> Y = P \<or> c = first_cert LQ \<and> Y = Q \<or> (c = first_cert CR \<or> c = first_cert CF) \<and> Y = R"
  using requests_here[of x D r] unfolding certs_def by (auto simp: F0 \<Lambda>0_def \<Phi>0_def certs_def split: if_split_asm)

interpretation b: lanes wch wst bsent bcorrupt "\<lambda>_. A0"
proof
  show "b.mach.follows X e (bsent X t e m)" if "m \<notin> bcorrupt X t e" for X t e m
    using proper_steps that by (cases X) (auto simp: bsent_def bcorrupt_def b.mach.follows_def)
  fix m X t e H D i r Y \<kappa> E c
  assume a: "i < length (wch D)" "r \<in> set (requests (wch D ! i))" "(Y, \<kappa>, E, c) \<in> uses X r"
  show "\<forall>m' \<in> signers c. (chead c, cdig c) \<in> set (bsent Y t (cepoch c) m')"
    using uses_here[OF a(3) nth_mem[OF a(1)] a(2)] by (auto simp: bsent_def)
qed (auto simp: s0_def bsent_def bcorrupt_def)

text \<open>What a certificate that counts under an entry of these rosters can be for.\<close>

lemma existing:
  assumes "b.inst.exists_at X t c" "b.mach.counts quorum E c" "roster E = one"
  shows "epoch E = 1 \<and> (chead c, cdig c) \<in> set (bsent X t 1 ())"
proof -
  have "signers c = {()}" using assms(2,3) unfolding b.mach.counts_def by (auto simp: card_gt_0_iff Suc_le_eq)
  then have s: "(chead c, cdig c) \<in> set (bsent X t (cepoch c) ())" using assms(1) unfolding b.inst.exists_at_def by auto
  then have "cepoch c = 1" unfolding bsent_def by (auto split: if_split_asm)
  then show ?thesis using s assms(2) unfolding b.mach.counts_def by simp
qed

lemma participants_never_close: "\<lbrakk>X \<noteq> R; b.inst.exists_at X t c; b.mach.counts quorum E c; roster E = one\<rbrakk> \<Longrightarrow> \<not> b.mach.closes c E'"
  using existing[of X t c E] unfolding b.mach.closes_def by (cases X) (auto simp: bsent_def blk)

lemma participant_entries: "b.true_of X quorum E \<Longrightarrow> X \<noteq> R \<Longrightarrow> E = A0"
proof (induction rule: b.inst.entries.induct)
  case (entries_next E t c E')
  then show ?case using participants_never_close[of X t c E E'] unfolding b.inst.timely_def by auto
qed simp

section \<open>Both participants are safe, one has applied the commit, the other has frozen\<close>

theorem participants_safe: "X \<noteq> R \<Longrightarrow> b.safe_for F0 X"
proof -
  assume X: "X \<noteq> R"
  have sa: "b.inst.safe X quorum A0 t" for t using X by (simp add: b.inst.safe_def bcorrupt_def)
  have e: "b.true_of X quorum E \<Longrightarrow> b.inst.safe X quorum E t" for E t using participant_entries[of X E] X sa by simp
  then show ?thesis unfolding b.safe_for_def b.S1_def b.S2_def b.inst.steady_def F0 using b.inst.entries_base by blast
qed

lemma own_here: "\<lbrakk>X \<noteq> R; D \<noteq> G0; (G0, D) \<in> set (bsent X 0 1 ())\<rbrakk> \<Longrightarrow> b.inst.own X quorum A0 0 A0 (first_cert D)"
  unfolding b.inst.own_def b.inst.exists_at_def b.inst.serves_def using b.inst.entries_base counts_here by auto

theorem one_applied: "b.applies F0 P Com"
proof -
  have "b.inst.own P quorum A0 0 A0 (first_cert AP)" by (rule own_here) (auto simp: bsent_def)
  moreover have "b.mach.holds_at AP 1 (carries (In F0 Com))" unfolding b.mach.holds_at_def using carried(3) by simp
  ultimately show ?thesis unfolding b.applies_def F0 by (metis cert.sel(3))
qed

theorem other_frozen:
  "b.on_chain Q quorum FQ" "b.mach.holds_at FQ 0 (carries (Locked F0))" "b.mach.holds_at FQ 2 (carries (Out F0))"
proof -
  have "b.inst.own Q quorum A0 0 A0 (first_cert FQ)" by (rule own_here) (auto simp: bsent_def)
  moreover have "b.steady_in F0 Q" using participants_safe[of Q] unfolding b.safe_for_def b.S1_def by simp
  ultimately show "b.on_chain Q quorum FQ" using b.proposition_22b_own[where F = F0 and X = Q and t = 0 and E = A0 and c = "first_cert FQ"] unfolding F0 by simp
qed (auto simp: b.mach.holds_at_def carried numeral_2_eq_2)

section \<open>The other can never leave\<close>

definition waits :: "st0 \<Rightarrow> bool" where
  "waits s \<longleftrightarrow> lock (objects s Q) = Some F0 \<and> frozen (objects s Q) \<and> succs s R quorum A0 = Some RF \<and> succs s R quorum RF = None
     \<and> succs s P quorum A0 = None"

lemma walks_from:
  assumes "b.walks s X \<kappa> A E"
  shows "E = A \<or> (\<exists>E1. succs s X \<kappa> A = Some E1 \<and> b.walks s X \<kappa> E1 E)"
  using assms unfolding b.walks_def by (cases rule: converse_rtranclpE) blast+

lemma no_exit:
  assumes s: "waits s" and ex: "\<forall>(Y, \<kappa>, E, c) \<in> uses Q (Exit F0 oc \<Omega> \<Phi> \<Lambda>). \<exists>t. b.inst.exists_at Y t c"
  shows "\<not> b.exit_shown s Q F0 oc \<Omega> \<Phi> \<Lambda>"
proof
  assume e: "b.exit_shown s Q F0 oc \<Omega> \<Phi> \<Lambda>"
  have sp: "set (parts F0) - {Q} = {P}" by (auto simp: F0)
  have wP: "E = A0" if "b.walks s P quorum A0 E" for E using walks_from[OF that] s unfolding waits_def by simp
  have wR: "E = A0 \<or> E = RF" if "b.walks s R quorum A0 E" for E
  proof -
    from walks_from[OF that] s have "E = A0 \<or> b.walks s R quorum RF E" unfolding waits_def by auto
    then show ?thesis using walks_from[of s R quorum RF E] s unfolding waits_def by auto
  qed
  have uP: "(P, quorum, E, c) \<in> uses Q (Exit F0 oc \<Omega> \<Phi> \<Lambda>)" if "snd (\<Omega> P) = By_Cert E c h" for E c h
    using that sp unfolding uses.simps certs_def by (auto simp: F0)
  show False
  proof (cases "fst (\<Omega> P)")
    case None
    then have o: "b.shown s F0 P (Out F0) (snd (\<Omega> P))" using e unfolding b.exit_shown_def sp b.other_out_def by simp
    show False
    proof (cases "snd (\<Omega> P)")
      case (By_Cert E c h)
      then have c: "E = A0" "b.mach.counts quorum E c" "h < length (wch (cdig c))" "carries (Out F0) (wch (cdig c) ! h)"
        using o wP by (auto simp: F0)
      obtain t where "b.inst.exists_at P t c" using ex uP[OF By_Cert] by blast
      then have "cdig c = LP \<or> cdig c = AP" using existing[of P t c E] c(1,2) by (auto simp: bsent_def)
      then show False using c(3,4) by (auto simp: blk carries_def less_Suc_eq)
    next
      case (By_Path E h)
      then have "b.walks s P quorum A0 E" "succs s P quorum E \<noteq> None" using o by (auto simp: F0)
      then show False using wP[of E] s unfolding waits_def by simp
    qed
  next
    case (Some v)
    then have f: "b.final s F0 oc \<Phi> \<Lambda>" using e unfolding b.exit_shown_def sp by simp
    have uR: "(R, quorum, E, c) \<in> uses Q (Exit F0 oc \<Omega> \<Phi> \<Lambda>)" if "\<Phi> R = By_Cert E c h" for E c h
      using that Some sp unfolding uses.simps certs_def by (auto simp: F0)
    have o: "b.shown s F0 R (Decided F0 oc) (\<Phi> R)" using f unfolding b.final_def by (simp add: F0 says_R)
    show False
    proof (cases "\<Phi> R")
      case (By_Cert E c h)
      then have c: "b.walks s R quorum A0 E" "succs s R quorum E = None" "b.mach.counts quorum E c" using o by (auto simp: F0)
      then have "E = RF" using wR[OF c(1)] s unfolding waits_def by auto
      moreover obtain t where "b.inst.exists_at R t c" using ex uR[OF By_Cert] by blast
      ultimately show False using existing[of R t c E] c(3) by simp
    next
      case (By_Path E h)
      then obtain E' where p: "b.walks s R quorum A0 E" "succs s R quorum E = Some E'" "h < length (wch (start E'))" "carries (Decided F0 oc) (wch (start E') ! h)"
        using o by (auto simp: F0)
      then have "E' = RF" using wR[OF p(1)] s unfolding waits_def by auto
      then show False using p(3,4) by (auto simp: blk carries_def)
    qed
  qed
qed

lemma waits_step:
  assumes "b.exec Q h s r = Some s'" "waits s" "\<forall>(Y, \<kappa>, E, c) \<in> uses Q r. \<exists>t. b.inst.exists_at Y t c"
  shows "waits s' \<and> emits r \<noteq> Some (Exited F0 oc) \<and> emits r \<noteq> Some (In F0 oc)"
proof -
  have ob: "obj F0 Q = Q" by (simp add: F0)
  have ne: False if g: "emits r = Some (Exited F0 oc)" for oc
  proof -
    obtain \<Omega> \<Phi> \<Lambda> where r: "r = Exit F0 oc \<Omega> \<Phi> \<Lambda>" using g by (cases r) auto
    have "b.exit_shown s Q F0 oc \<Omega> \<Phi> \<Lambda>" using assms(1) unfolding r by (auto simp: Let_def split: if_split_asm)
    then show False using no_exit[OF assms(2) assms(3)[unfolded r]] by blast
  qed
  have l: "lock (objects s Q) = Some F0" "frozen (objects s Q)" using assms(2) unfolding waits_def by auto
  have L: "lock (objects s' Q) = Some F0 \<and> frozen (objects s' Q) \<and> emits r \<noteq> Some (In F0 oc)"
    using b.exec_object[OF assms(1), of Q]
  proof (elim disjE exE conjE)
    assume "objects s' Q = objects s Q" "\<forall>G oc. obj G Q = Q \<longrightarrow> emits r \<noteq> Some (Locked G) \<and> emits r \<noteq> Some (In G oc) \<and> emits r \<noteq> Some (Exited G oc)"
    then show ?thesis using l ob by metis
  next
    fix G oc assume "emits r = Some (Exited G oc)" "lock (objects s Q) = Some G"
    then show ?thesis using l(1) ne by simp
  next
    fix G assume "r = Freeze G" "objects s' Q = (objects s Q)\<lparr>frozen := True\<rparr>"
    then show ?thesis using l by simp
  qed (use l in simp_all)
  have S: "succs s' X quorum E = succs s X quorum E" if x: "succs s X quorum E = None" "X = P \<and> E = A0 \<or> X = R \<and> E = RF" for X E
  proof (rule ccontr)
    assume "succs s' X quorum E \<noteq> succs s X quorum E"
    then obtain c E' where r: "r = Record X quorum E c E'" "b.mach.counts quorum E c" "b.mach.closes c E'"
      using b.exec_succs[OF assms(1), of X quorum E] by blast
    then obtain t where t: "b.inst.exists_at X t c" using assms(3) by auto
    have one: "roster E = one" using x(2) by auto
    from x(2) show False
    proof
      assume "X = P \<and> E = A0" then show False using participants_never_close[OF _ t r(2) one] r(3) by blast
    next
      assume "X = R \<and> E = RF" then show False using existing[OF t r(2) one] by simp
    qed
  qed
  have K: "succs s' R quorum A0 = Some RF"
    using b.exec_succs[OF assms(1), of R quorum A0] assms(1,2) unfolding waits_def by (auto split: if_split_asm)
  show ?thesis using L K S assms(2) ne unfolding waits_def by auto
qed

text \<open>Whatever \<open>Q\<close> executes from now on, on certificates that ever exist, its object stays locked for \<open>F0\<close>, and it applies no outcome.\<close>

theorem never_leaves:
  assumes "b.rseq Q (wst FQ) l s'" "\<forall>(h, r) \<in> set l. \<forall>(Y, \<kappa>, E, c) \<in> uses Q r. \<exists>t. b.inst.exists_at Y t c"
  shows "lock (objects s' (obj F0 Q)) = Some F0" "\<forall>(h, r) \<in> set l. \<forall>oc. emits r \<noteq> Some (In F0 oc) \<and> emits r \<noteq> Some (Exited F0 oc)"
proof -
  have "waits s \<Longrightarrow> b.rseq Q s l s' \<Longrightarrow> \<forall>(h, r) \<in> set l. \<forall>(Y, \<kappa>, E, c) \<in> uses Q r. \<exists>t. b.inst.exists_at Y t c \<Longrightarrow>
      waits s' \<and> (\<forall>(h, r) \<in> set l. \<forall>oc. emits r \<noteq> Some (In F0 oc) \<and> emits r \<noteq> Some (Exited F0 oc))" for s
  proof (rotate_tac 1, induction rule: b.rseq.induct)
    case (rseq_cons h s r s1 l s2)
    have u: "\<forall>(Y, \<kappa>, E, c) \<in> uses Q r. \<exists>t. b.inst.exists_at Y t c" using rseq_cons.prems(1) by simp
    have w: "waits s1 \<and> (\<forall>oc. emits r \<noteq> Some (In F0 oc) \<and> emits r \<noteq> Some (Exited F0 oc))"
      using waits_step[OF rseq_cons.hyps(1) rseq_cons.prems(2) u] by blast
    then show ?case using rseq_cons.IH rseq_cons.prems(1) by simp
  qed simp
  moreover have "waits (wst FQ)" unfolding waits_def by (simp add: stuck_def knows_def locked_at_def s0_def)
  ultimately have "waits s' \<and> (\<forall>(h, r) \<in> set l. \<forall>oc. emits r \<noteq> Some (In F0 oc) \<and> emits r \<noteq> Some (Exited F0 oc))" using assms by blast
  then show "lock (objects s' (obj F0 Q)) = Some F0" "\<forall>(h, r) \<in> set l. \<forall>oc. emits r \<noteq> Some (In F0 oc) \<and> emits r \<noteq> Some (Exited F0 oc)"
    unfolding waits_def by (simp_all add: F0)
qed

end
