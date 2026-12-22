(* One run that meets every assumption at once: a lane of two participants and an arbiter that commits, across a hand-off of the
   arbiter and one of a participant, with the arbiter's retired roster corrupted afterwards. *)
theory Handoff_Witness
  imports Exit
begin

datatype who = P | Q | R
datatype dg = G0 | LP | LH | AP | LQ | AQ | CR | CH | C2 | RX

abbreviation one :: "unit roster" where "one \<equiv> Roster {()} 1 0"
abbreviation A0 :: "(unit, dg) entry" where "A0 \<equiv> Entry 1 one G0"

text \<open>The second entries of the participant \<open>P\<close> and of the arbiter \<open>R\<close>.\<close>

abbreviation P2 :: "(unit, dg) entry" where "P2 \<equiv> Entry 2 one LH"
abbreviation R2 :: "(unit, dg) entry" where "R2 \<equiv> Entry 2 one CH"

definition F0 :: "(who, unit, dg, who, who) founding" where
  "F0 = Founding [P, Q] [R] (\<lambda>_. A0) (\<lambda>_. quorum) (\<lambda>X. X) (\<lambda>_. 0) (\<lambda>_. 1) (\<lambda>X. X) (\<lambda>X. if X = P then Q else P) 5 False UNIV"

lemma F0: "parts F0 = [P, Q]" "arbs F0 = [R]" "anchor F0 X = A0" "rule F0 X = quorum" "obj F0 X = X" "ver F0 X = 0"
  "last_lock F0 X = 1" "deadline F0 = 5" "\<not> may_exit F0" "signed F0 = UNIV" "wf_founding F0"
  unfolding F0_def wf_founding_def wf_roster_def proper_rule_def by auto

text \<open>\<open>Q\<close> applies on the certificate of the arbiter's first roster. \<open>P\<close> has recorded the arbiter's hand-off and applies on the path under its
  closing digest.\<close>

abbreviation certR :: "dg \<Rightarrow> (unit, dg) cert" where "certR D \<equiv> Cert 1 G0 D {()}"
definition \<Lambda>0 :: "who \<Rightarrow> (unit, dg) receipt" where "\<Lambda>0 X = By_Cert A0 (certR (if X = P then LP else LQ)) 0"
definition \<Phi>Q :: "who \<Rightarrow> (unit, dg) receipt" where "\<Phi>Q X = By_Cert A0 (certR CR) 0"
definition \<Phi>P :: "who \<Rightarrow> (unit, dg) receipt" where "\<Phi>P X = By_Path A0 0"

type_synonym blk0 = "(who, unit, dg, who, who) block"

definition lk :: blk0 where "lk = Block [Lock F0] {}"
definition cm :: blk0 where "cm = Block [Commit F0 \<Lambda>0] {}"
definition ho :: blk0 where "ho = Block [] {(2, one)}"
definition em :: blk0 where "em = Block [] {}"
definition rc :: blk0 where "rc = Block [Record R quorum A0 (certR CH) R2] {}"
definition aP :: blk0 where "aP = Block [Apply F0 Com \<Phi>P \<Lambda>0] {}"
definition aQ :: blk0 where "aQ = Block [Apply F0 Com \<Phi>Q \<Lambda>0] {}"
definition fl :: blk0 where "fl = Block [Decide_Fail F0] {}"
lemmas blk = lk_def cm_def ho_def em_def rc_def aP_def aQ_def fl_def

fun wch :: "dg \<Rightarrow> blk0 list" where
  "wch G0 = []" | "wch LP = [lk]" | "wch LH = [lk, ho]" | "wch AP = [lk, ho, rc, aP]" | "wch LQ = [lk]" | "wch AQ = [lk, aQ]"
| "wch CR = [cm]" | "wch CH = [cm, ho]" | "wch C2 = [cm, ho, em]" | "wch RX = [fl]"

type_synonym st0 = "(who, unit, dg, who, who) lane_state"

definition s0 :: st0 where
  "s0 = \<lparr>objects = (\<lambda>x. \<lparr>version = 0, owner = x, lock = None, frozen = False\<rparr>), consumer = (\<lambda>_ _. None), refused = {},
     committed = {}, endorsed = (\<lambda>_. None), succs = (\<lambda>_ _ _. None)\<rparr>"

definition locked_at :: "who \<Rightarrow> st0" where
  "locked_at X = s0\<lparr>objects := (objects s0)(X := (objects s0 X)\<lparr>lock := Some F0, frozen := False\<rparr>)\<rparr>"
definition knows :: st0 where
  "knows = (locked_at P)\<lparr>succs := (succs (locked_at P))(R := (succs (locked_at P) R)(quorum := (succs (locked_at P) R quorum)(A0 := Some R2)))\<rparr>"
definition applied_to :: "who \<Rightarrow> st0 \<Rightarrow> st0" where
  "applied_to X s = s
     \<lparr>objects := (objects s)(X := \<lparr>version = Suc 0, owner = gives F0 X, lock = None, frozen = False\<rparr>),
      consumer := (consumer s)(X := (consumer s X)(0 := Some (Some F0)))\<rparr>"
definition committed_at :: st0 where "committed_at = s0\<lparr>committed := insert F0 (committed s0)\<rparr>"

fun wst :: "dg \<Rightarrow> st0" where
  "wst G0 = s0" | "wst LP = locked_at P" | "wst LH = locked_at P" | "wst AP = applied_to P knows" | "wst LQ = locked_at Q"
| "wst AQ = applied_to Q (locked_at Q)" | "wst CR = committed_at" | "wst CH = committed_at" | "wst C2 = committed_at" | "wst RX = s0"

text \<open>A state and a chain are told apart by this.\<close>

definition key :: "blk0 list \<Rightarrow> st0 \<Rightarrow> nat \<times> bool \<times> bool \<times> bool \<times> nat \<times> bool" where
  "key c s = (length c, lock (objects s P) = None, F0 \<in> committed s, c \<noteq> [] \<and> hd c = fl, version (objects s Q), lock (objects s Q) = None)"

lemma lane_machine_any: "lane_machine wch wst"
proof
  fix D D' assume a: "wch D = wch D'" "wst D = wst D'"
  have "key (wch D) (wst D) = key (wch D') (wst D')" using a by simp
  then show "D = D'"
    by (cases D; cases D') (auto simp: key_def locked_at_def applied_to_def committed_at_def knows_def s0_def F0 blk)
qed

interpretation h: lane_machine wch wst
  using lane_machine_any .

section \<open>The blocks are valid\<close>

lemma walks_here: "h.walks s X \<kappa> E E" unfolding h.walks_def by simp

lemma counts_here: "D \<noteq> G0 \<Longrightarrow> h.mach.counts quorum A0 (Cert 1 G0 D {()})"
  unfolding h.mach.counts_def by (cases D) (auto simp: strict_prefix_def)

lemma counts_second: "h.mach.counts quorum P2 (Cert 2 LH AP {()})" "h.mach.counts quorum R2 (Cert 2 CH C2 {()})"
  unfolding h.mach.counts_def by (auto simp: strict_prefix_def)

lemma closes_here: "h.mach.closes (certR CH) R2" "h.mach.closes (certR LH) P2"
  unfolding h.mach.closes_def by (auto simp: ho_def wf_roster_def)

lemma carried: "carries (Locked F0) lk" "carries (Decided F0 Com) cm" "carries (In F0 Com) aP" "carries (In F0 Com) aQ" "carries (Decided F0 Fail) fl"
  unfolding carries_def by (auto simp: blk)

lemma says_R: "says F0 R oc = Decided F0 oc" unfolding says_def F0 by simp

lemma locks_shown: "\<lbrakk>succs s P quorum A0 = None; succs s Q quorum A0 = None\<rbrakk> \<Longrightarrow> h.all_locked s F0 \<Lambda>0"
  unfolding h.all_locked_def F0 \<Lambda>0_def using walks_here counts_here[of LP] counts_here[of LQ] carried(1) by (auto simp: F0)

lemma final_cert: "\<lbrakk>succs s = (\<lambda>_ _ _. None)\<rbrakk> \<Longrightarrow> h.final s F0 Com \<Phi>Q \<Lambda>0"
  unfolding h.final_def using locks_shown walks_here counts_here[of CR] carried(2) by (auto simp: F0 \<Phi>Q_def says_R)

lemma final_path: "h.final knows F0 Com \<Phi>P \<Lambda>0"
  unfolding h.final_def using locks_shown[of knows] walks_here carried(2)
  by (auto simp: F0 \<Phi>P_def says_R knows_def locked_at_def s0_def)

lemma lock_step: "X \<noteq> R \<Longrightarrow> h.block_step X 1 0 s0 lk = Some (locked_at X)"
  unfolding h.block_step_def lk_def by (cases X) (auto simp: F0 s0_def locked_at_def)

lemma commit_step: "h.block_step R 1 0 s0 cm = Some committed_at"
  unfolding h.block_step_def cm_def committed_at_def using locks_shown[of s0] by (auto simp: F0 s0_def)

lemma hand_step: "h.block_step X 1 n s ho = Some s"
  unfolding h.block_step_def ho_def wf_roster_def by auto

lemma empty_step: "h.block_step X e n s em = Some s"
  unfolding h.block_step_def em_def by simp

lemma record_step: "h.block_step P 2 2 (locked_at P) rc = Some knows"
  unfolding h.block_step_def rc_def knows_def using counts_here[of CH] closes_here(1)
  by (auto simp: locked_at_def s0_def)

lemma applyP_step: "h.block_step P 2 3 knows aP = Some (applied_to P knows)"
  unfolding h.block_step_def aP_def using final_path
  by (auto simp: F0 s0_def locked_at_def knows_def applied_to_def h.release_def)

lemma applyQ_step: "h.block_step Q 1 1 (locked_at Q) aQ = Some (applied_to Q (locked_at Q))"
  unfolding h.block_step_def aQ_def using final_cert[of "locked_at Q"]
  by (auto simp: F0 s0_def locked_at_def applied_to_def h.release_def)

lemma proper_steps:
  "h.mach.proper_digest P 1 G0 LP" "h.mach.proper_digest P 1 G0 LH" "h.mach.proper_digest P 2 LH AP"
  "h.mach.proper_digest Q 1 G0 LQ" "h.mach.proper_digest Q 1 G0 AQ"
  "h.mach.proper_digest R 1 G0 CR" "h.mach.proper_digest R 1 G0 CH" "h.mach.proper_digest R 2 CH C2"
proof -
  note st = lock_step[of P] lock_step[of Q] commit_step hand_step empty_step record_step applyP_step applyQ_step
  note d = h.mach.proper_digest_def h.mach.epoch_seq_def
  show "h.mach.proper_digest P 1 G0 LP" unfolding d using st by (intro exI[of _ "[lk]"]) auto
  show "h.mach.proper_digest P 1 G0 LH" unfolding d using st by (intro exI[of _ "[lk, ho]"]) (auto simp: lk_def)
  show "h.mach.proper_digest P 2 LH AP" unfolding d using st by (intro exI[of _ "[rc, aP]"]) (auto simp: rc_def numeral_3_eq_3 numeral_2_eq_2)
  show "h.mach.proper_digest Q 1 G0 LQ" unfolding d using st by (intro exI[of _ "[lk]"]) auto
  show "h.mach.proper_digest Q 1 G0 AQ" unfolding d using st by (intro exI[of _ "[lk, aQ]"]) (auto simp: lk_def)
  show "h.mach.proper_digest R 1 G0 CR" unfolding d using st by (intro exI[of _ "[cm]"]) auto
  show "h.mach.proper_digest R 1 G0 CH" unfolding d using st by (intro exI[of _ "[cm, ho]"]) (auto simp: cm_def)
  show "h.mach.proper_digest R 2 CH C2" unfolding d using st by (intro exI[of _ "[em]"]) auto
qed

section \<open>The run\<close>

text \<open>Everything is signed at time 0. From time 1 on the member of the arbiter's first roster is corrupt and has also signed a digest
  with a fail.\<close>

definition hsent :: "who \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> unit \<Rightarrow> (dg \<times> dg) list" where
  "hsent X t e m = (case X of
      P \<Rightarrow> if e = 1 then [(G0, LP), (G0, LH)] else if e = 2 then [(LH, AP)] else []
    | Q \<Rightarrow> if e = 1 then [(G0, LQ), (G0, AQ)] else []
    | R \<Rightarrow> if e = 1 then [(G0, CR), (G0, CH)] @ (if 1 \<le> t then [(G0, RX)] else []) else if e = 2 then [(CH, C2)] else [])"

definition hcorrupt :: "who \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> unit set" where
  "hcorrupt X t e = (if X = R \<and> e = 1 \<and> 1 \<le> t then {()} else {})"

lemma hsent_mono: "t \<le> t' \<Longrightarrow> set (hsent X t e m) \<subseteq> set (hsent X t' e m)"
  unfolding hsent_def by (cases X) auto

lemma requests_here: "b \<in> set (wch D) \<Longrightarrow> r \<in> set (requests b) \<Longrightarrow>
    r \<in> {Lock F0, Commit F0 \<Lambda>0, Record R quorum A0 (certR CH) R2, Apply F0 Com \<Phi>P \<Lambda>0, Apply F0 Com \<Phi>Q \<Lambda>0, Decide_Fail F0}"
  by (cases D) (auto simp: blk)

lemma uses_here: "\<lbrakk>(Y, \<kappa>, E, c) \<in> uses X r; b \<in> set (wch D); r \<in> set (requests b)\<rbrakk> \<Longrightarrow>
    E = A0 \<and> \<kappa> = quorum \<and> (c = certR LP \<and> Y = P \<or> c = certR LQ \<and> Y = Q \<or> (c = certR CR \<or> c = certR CH) \<and> Y = R)"
  using requests_here[of b D r] unfolding certs_def by (auto simp: F0 \<Lambda>0_def \<Phi>P_def \<Phi>Q_def certs_def split: if_split_asm)

interpretation h: lanes wch wst hsent hcorrupt "\<lambda>_. A0"
proof
  show "set (hsent X t e m) \<subseteq> set (hsent X t' e m)" if "t \<le> t'" for t t' X e m using hsent_mono[OF that] .
  show "hcorrupt X t e \<subseteq> hcorrupt X t' e" if "t \<le> t'" for t t' X e using that unfolding hcorrupt_def by auto
  show "h.mach.follows X e (hsent X t e m)" if "m \<notin> hcorrupt X t e" for X t e m
    using proper_steps that by (cases X) (auto simp: hsent_def hcorrupt_def h.mach.follows_def)
  fix m X t e H D i r Y \<kappa> E c
  assume a: "i < length (wch D)" "r \<in> set (requests (wch D ! i))" "(Y, \<kappa>, E, c) \<in> uses X r"
  show "\<forall>m' \<in> signers c. (chead c, cdig c) \<in> set (hsent Y t (cepoch c) m')"
    using uses_here[OF a(3) nth_mem[OF a(1)] a(2)] by (auto simp: hsent_def)
qed (auto simp: s0_def)

lemma exists_first: "h.inst.exists_at X t c \<Longrightarrow> signers c = {()} \<Longrightarrow>
    (chead c, cdig c) \<in> set (hsent X t (cepoch c) ())"
  unfolding h.inst.exists_at_def by auto

lemma true_entries: "h.true_of X quorum E \<Longrightarrow> E = A0 \<or> X = P \<and> E = P2 \<or> X = R \<and> E = R2"
proof (induction rule: h.inst.entries.induct)
  case (entries_next E t c E')
  have c: "h.inst.exists_at X t c" "h.mach.counts quorum E c" "h.mach.closes c E'"
    using entries_next.hyps unfolding h.inst.timely_def by auto
  have "quorum (roster E) = 1" "members (roster E) = {()}" using entries_next.IH by auto
  then have "signers c = {()}" using c(2) unfolding h.mach.counts_def by (auto simp: card_gt_0_iff Suc_le_eq)
  from exists_first[OF c(1) this] have s: "(chead c, cdig c) \<in> set (hsent X t (cepoch c) ())" .
  have k: "wch (cdig c) \<noteq> []" "(epoch E', roster E') \<in> named (last (wch (cdig c)))" "start E' = cdig c"
    using c(3) unfolding h.mach.closes_def by auto
  show ?case using s k by (cases X; cases E') (auto simp: hsent_def blk split: if_split_asm)
qed simp

lemma entry_P2: "h.true_of P quorum P2" and entry_R2: "h.true_of R quorum R2"
proof -
  have "h.inst.timely P quorum 0 A0 (certR LH)" "h.inst.timely R quorum 0 A0 (certR CH)"
    unfolding h.inst.timely_def h.inst.exists_at_def h.inst.safe_def using counts_here[of LH] counts_here[of CH]
    by (auto simp: hsent_def hcorrupt_def)
  then show "h.true_of P quorum P2" "h.true_of R quorum R2"
    using h.inst.entries_next[OF h.inst.entries_base] closes_here by blast+
qed

lemma safe_iff: "E = A0 \<or> E = P2 \<or> E = R2 \<Longrightarrow> h.inst.safe X quorum E t \<longleftrightarrow> \<not> (X = R \<and> E = A0 \<and> 1 \<le> t)"
  unfolding h.inst.safe_def hcorrupt_def by auto

lemma all_steady: "h.inst.steady X quorum A0"
  unfolding h.inst.steady_def
proof (intro allI impI, elim conjE)
  fix E t assume a: "h.true_of X quorum E" "h.inst.serves X quorum E t"
  have E: "E = A0 \<or> E = P2 \<or> E = R2" using true_entries[OF a(1)] by blast
  have "\<not> 1 \<le> t" if "X = R" "E = A0"
  proof
    assume "1 \<le> t"
    have "h.inst.closed_by R quorum A0 0"
      unfolding h.inst.closed_by_def h.inst.exists_at_def using counts_here[of CH] closes_here(1)
      by (intro exI[of _ "certR CH"] exI[of _ R2]) (auto simp: hsent_def)
    then show False using a(2) that \<open>1 \<le> t\<close> unfolding h.inst.serves_def by auto
  qed
  then show "h.inst.safe X quorum E t" using safe_iff[OF E] by blast
qed

text \<open>What a participant relies on, it relies on from time 0 on. The arbiter relies on nothing of its own.\<close>

lemma executes_early:
  assumes "X \<noteq> R" "h.executes X quorum t r"
  shows "h.executes X quorum 0 r"
proof -
  obtain E c i where c: "h.true_of X quorum E" "h.inst.timely X quorum t E c" "length (wch (start E)) \<le> i"
     "i < length (wch (cdig c))" "r \<in> set (requests (wch (cdig c) ! i))" using assms(2) unfolding h.executes_def by blast
  have "hsent X t e m = hsent X 0 e m" for e m using assms(1) unfolding hsent_def by (cases X) auto
  then have "h.inst.timely X quorum 0 E c"
    using c(2) assms(1) unfolding h.inst.timely_def h.inst.exists_at_def h.inst.safe_def hcorrupt_def by simp
  then show ?thesis using c unfolding h.executes_def by blast
qed

lemma arbiter_uses:
  assumes "h.executes R quorum t r" "(Y, \<kappa>, E, c) \<in> uses R r"
  shows "Y \<noteq> R"
proof -
  obtain E0 c0 i where c: "h.true_of R quorum E0" "h.inst.timely R quorum t E0 c0" 
     "i < length (wch (cdig c0))" "r \<in> set (requests (wch (cdig c0) ! i))" using assms(1) unfolding h.executes_def by blast
  have "quorum (roster E0) = 1" "members (roster E0) = {()}" using true_entries[OF c(1)] by auto
  then have "signers c0 = {()}" using c(2) unfolding h.inst.timely_def h.mach.counts_def by (auto simp: card_gt_0_iff Suc_le_eq)
  then have "(chead c0, cdig c0) \<in> set (hsent R t (cepoch c0) ())" using exists_first c(2) unfolding h.inst.timely_def by blast
  then have "cdig c0 \<in> {CR, CH, C2, RX}" by (auto simp: hsent_def split: if_split_asm)
  moreover have "wch (cdig c0) ! i \<in> set (wch (cdig c0))" using c(3) by simp
  ultimately have "wch (cdig c0) ! i \<in> {cm, ho, em, fl}" by auto
  then have "r = Commit F0 \<Lambda>0 \<or> r = Decide_Fail F0" using c(4) by (auto simp: blk)
  then show ?thesis using assms(2) unfolding certs_def by (auto simp: F0 certs_def)
qed

section \<open>Every assumption holds and the lane commits\<close>

theorem all_safe: "h.safe_for F0 X"
  unfolding h.safe_for_def h.S1_def h.S2_def F0
proof (intro conjI ballI allI impI all_steady h.inst.entries_base, elim conjE)
  fix V t E c
  assume a: "h.relies F0 V t X E c" "\<forall>t' < t. \<not> h.relies F0 V t' X E c" "h.true_of X quorum E"
  have E: "E = A0 \<or> E = P2 \<or> E = R2" using true_entries[OF a(3)] by blast
  obtain r where r: "h.executes V quorum t r" "(X, quorum, E, c) \<in> uses V r" using a(1) unfolding h.relies_def F0 by blast
  have "\<not> 1 \<le> t" if X: "X = R"
  proof
    assume "1 \<le> t"
    have "V \<noteq> R"
    proof
      assume "V = R"
      then show False using arbiter_uses[of t r X quorum E c] r X by simp
    qed
    then have "h.relies F0 V 0 X E c" unfolding h.relies_def F0 using executes_early r by blast
    then show False using a(2) \<open>1 \<le> t\<close> by simp
  qed
  then show "h.inst.safe X quorum E t" using safe_iff[OF E] by blast
qed

lemma never_closed_second: "\<not> h.inst.closed_by P quorum P2 t"
proof
  assume "h.inst.closed_by P quorum P2 t"
  then obtain c E' where c: "h.inst.exists_at P t c" "h.mach.counts quorum P2 c" "h.mach.closes c E'" unfolding h.inst.closed_by_def by blast
  then have "signers c = {()}" "cepoch c = 2" unfolding h.mach.counts_def by (auto simp: card_gt_0_iff Suc_le_eq)
  then have "cdig c = AP" using exists_first[OF c(1)] by (auto simp: hsent_def)
  then show False using c(3) unfolding h.mach.closes_def by (simp add: aP_def)
qed

theorem both_apply_commit: "h.applies F0 P Com" "h.applies F0 Q Com"
proof -
  have "h.inst.own P quorum A0 0 P2 (Cert 2 LH AP {()})"
    unfolding h.inst.own_def h.inst.exists_at_def h.inst.serves_def using entry_P2 counts_second(1) by (auto simp: hsent_def)
  moreover have "h.mach.holds_at AP 3 (carries (In F0 Com))" unfolding h.mach.holds_at_def using carried(3) by simp
  ultimately show "h.applies F0 P Com" unfolding h.applies_def F0 by (metis cert.sel(3))
  have "h.inst.own Q quorum A0 0 A0 (certR AQ)"
    unfolding h.inst.own_def h.inst.exists_at_def h.inst.serves_def using h.inst.entries_base counts_here[of AQ] by (auto simp: hsent_def)
  moreover have "h.mach.holds_at AQ 1 (carries (In F0 Com))" unfolding h.mach.holds_at_def using carried(4) by simp
  ultimately show "h.applies F0 Q Com" unfolding h.applies_def F0 by (metis cert.sel(3))
qed

text \<open>The attack that (V2) and (S2) keep out: from time 1 on the arbiter's retired roster is corrupt, and a certificate for the fail exists and counts under
  \<open>F0\<close>'s true anchor. Both hand-offs are on the chains.\<close>

theorem attacked:
  "h.true_of P quorum P2" "h.true_of R quorum R2" "\<not> h.inst.safe R quorum A0 1"
  "h.inst.exists_at R 1 (certR RX)" "h.mach.counts quorum (anchor F0 R) (certR RX)" "h.mach.holds_at RX 0 (carries (says F0 R Fail))"
  using entry_P2 entry_R2 safe_iff[of A0 R 1] counts_here[of RX] carried(5)
  by (auto simp: h.inst.exists_at_def hsent_def F0 h.mach.holds_at_def says_R)

corollary "wf_founding F0 \<and> (\<forall>X. h.safe_for F0 X) \<and> h.applies F0 P Com \<and> h.applies F0 Q Com"
  using F0(11) all_safe both_apply_commit by blast

end
