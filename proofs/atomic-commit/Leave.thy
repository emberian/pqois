(* What one participant accepted, another can be brought to accept. Theorem 25(d): the guards that let everybody leave. *)
theory Leave
  imports Exit Rules
begin

context lanes
begin

section \<open>Theorem 10(i)\<close>

text \<open>If \<open>J\<close> gave up its object and \<open>I\<close>, from which its owner was to receive, applied the fail, then no arbiter is followed safely.\<close>

theorem theorem_10_i:
  assumes "\<not> may_exit F" "steady_in F J" "applies F J Com" "steady_in F I" "applies F I Fail"
  shows "\<forall>R \<in> set (arbs F). \<not> anchored_for F R \<and> \<not> safe_for F R"
  using theorem_3_agreement[OF assms(1) _ _ assms(2-5)] unfolding safe_for_iff by blast

section \<open>Statements that anybody in the lane can be shown\<close>

text \<open>\<open>evident F X st\<close>: a certificate of \<open>X\<close> that was timely under a true entry, not before the anchor, covers \<open>st\<close> in a block of that epoch.\<close>

definition evident :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) stmt \<Rightarrow> bool" where
  "evident F X st \<longleftrightarrow> (\<exists>E t c h. true_of X (rule F X) E \<and> epoch (anchor F X) \<le> epoch E \<and> inst.timely X (rule F X) t E c
     \<and> length (chain (start E)) \<le> h \<and> mach.holds_at (cdig c) h (carries st))"

lemma own_evident:
  assumes "steady_in F X" "inst.own X (rule F X) (first X) t E c" "epoch (anchor F X) \<le> epoch E"
    and "length (chain (start E)) \<le> h" "mach.holds_at (cdig c) h (carries st)"
  shows "evident F X st"
  using inst.own_timely[OF assms(1,2)] assms unfolding evident_def inst.own_def by blast

lemma backed_evident:
  assumes X: "anchored_for F X" and V: "V \<in> in_lane F" "steady_in F V" "on_chain V (rule F V) D"
    and r: "i < length (chain D)" "r \<in> set (requests (chain D ! i))" and b: "backed D V r F X E c h st"
  shows "evident F X st"
proof -
  have E: "true_of X (rule F X) E" "epoch (anchor F X) \<le> epoch E" using walked_true[OF X V] b unfolding backed_def by blast+
  have "\<exists>t. relies F V t X E c"
  proof (cases "(X, rule F X, E, c) \<in> uses V r")
    case True then show ?thesis using on_chain_executes[OF V(3) r] unfolding relies_def by blast
  next
    case False then show ?thesis using b recorded_relied[OF V(3)] unfolding backed_def by blast
  qed
  then obtain t where "relies F V t X E c" by blast
  from relied_timely[OF _ V(1,2) this E] X b obtain t0 where "inst.timely X (rule F X) t0 E c"
    unfolding anchored_for_def backed_def by blast
  then show ?thesis using E b unfolding evident_def backed_def by blast
qed

text \<open>The successors that a verifier has recorded for true entries are true.\<close>

definition knows_true :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> bool" where
  "knows_true F X s \<longleftrightarrow> (\<forall>E E'. true_of X (rule F X) E \<and> epoch (anchor F X) \<le> epoch E \<and> succs s X (rule F X) E = Some E'
     \<longrightarrow> (\<exists>t c. inst.timely X (rule F X) t E c \<and> closes' c E'))"

lemma on_chain_knows:
  assumes X: "anchored_for F X" and V: "V \<in> in_lane F" "steady_in F V" "on_chain V (rule F V) D"
  shows "knows_true F X (state D)"
  unfolding knows_true_def
proof (intro allI impI, elim conjE)
  fix E E' assume E: "true_of X (rule F X) E" "epoch (anchor F X) \<le> epoch E" and s: "succs (state D) X (rule F X) E = Some E'"
  have "\<exists>c. recorded_on D X (rule F X) E c E'"
    by (rule prestate_succs[where l' = "[]", OF _ on_chain_seq[OF V(3)] s]) simp
  then obtain c where c: "recorded_on D X (rule F X) E c E'" by blast
  obtain t where "relies F V t X E c" using recorded_relied[OF V(3) c] by blast
  from relied_timely[OF _ V(1,2) this E] X c show "\<exists>t c. inst.timely X (rule F X) t E c \<and> closes' c E'"
    unfolding anchored_for_def recorded_on_def by blast
qed

text \<open>\<open>catches_up F I s s'\<close>: \<open>I\<close> goes from \<open>s\<close> to \<open>s'\<close> by recording successors on certificates that exist, at any heights.\<close>

definition catches_up :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> bool" where
  "catches_up F I = (\<lambda>s s'. \<exists>Y E c E' t. inst.timely Y (rule F Y) t E c \<and> (\<forall>h. exec I h s (Record Y (rule F Y) E c E') = Some s'))\<^sup>*\<^sup>*"

lemma record_effect:
  assumes "inst.timely Y (rule F Y) t E c" "\<forall>h. exec I h s (Record Y (rule F Y) E c E') = Some s'"
  shows "objects s' = objects s" "refused s' = refused s" "\<And>X \<kappa> E0 E1. succs s X \<kappa> E0 = Some E1 \<Longrightarrow> succs s' X \<kappa> E0 = Some E1"
    "knows_true F X s \<Longrightarrow> knows_true F X s'"
proof -
  have e: "succs s Y (rule F Y) E = None" "closes' c E'"
    "s' = s\<lparr>succs := (succs s)(Y := (succs s Y)(rule F Y := (succs s Y (rule F Y))(E := Some E')))\<rparr>"
    using assms(2) by (auto split: if_split_asm)
  show "objects s' = objects s" "refused s' = refused s" using e(3) by simp_all
  show "succs s X \<kappa> E0 = Some E1 \<Longrightarrow> succs s' X \<kappa> E0 = Some E1" for X \<kappa> E0 E1 using e(1) unfolding e(3) by auto
  show "knows_true F X s \<Longrightarrow> knows_true F X s'"
  proof -
    assume k: "knows_true F X s"
    show ?thesis unfolding knows_true_def
    proof (intro allI impI, elim conjE)
      fix E0 E1 assume a: "true_of X (rule F X) E0" "epoch (anchor F X) \<le> epoch E0" "succs s' X (rule F X) E0 = Some E1"
      show "\<exists>t c. inst.timely X (rule F X) t E0 c \<and> closes' c E1"
      proof (cases "succs s X (rule F X) E0")
        case None
        then have "X = Y" "E0 = E" "E1 = E'" using a(3) unfolding e(3) by (auto split: if_split_asm)
        then show ?thesis using assms(1) e(2) by blast
      next
        case (Some E2)
        then have "succs s' X (rule F X) E0 = Some E2" using e(1) unfolding e(3) by auto
        then have "succs s X (rule F X) E0 = Some E1" using a(3) Some by simp
        then show ?thesis using k a(1,2) unfolding knows_true_def by blast
      qed
    qed
  qed
qed

lemma catches_up_effect:
  "catches_up F I s s' \<Longrightarrow> objects s' = objects s \<and> refused s' = refused s \<and> (\<forall>X \<kappa> E0 E1. succs s X \<kappa> E0 = Some E1 \<longrightarrow> succs s' X \<kappa> E0 = Some E1)
     \<and> (\<forall>X. knows_true F X s \<longrightarrow> knows_true F X s')"
  unfolding catches_up_def
proof (induction rule: rtranclp_induct)
  case (step s1 s2)
  then obtain Y E c E' t where r: "inst.timely Y (rule F Y) t E c" "\<forall>h. exec I h s1 (Record Y (rule F Y) E c E') = Some s2" by blast
  show ?case using step.IH record_effect[OF r] by simp
qed simp

lemma walks_mono:
  assumes "walks s X \<kappa> A E" "\<And>E0 E1. succs s X \<kappa> E0 = Some E1 \<Longrightarrow> succs s' X \<kappa> E0 = Some E1"
  shows "walks s' X \<kappa> A E"
  using assms(1) unfolding walks_def by (rule rtranclp_mono[THEN predicate2D, rotated]) (use assms(2) in blast)

lemma next_true:
  "true_of X \<kappa> E \<Longrightarrow> true_of X \<kappa> E0 \<Longrightarrow> epoch E0 < epoch E \<Longrightarrow> \<exists>t c E1. inst.timely X \<kappa> t E0 c \<and> closes' c E1"
proof (induction rule: inst.entries.induct)
  case entries_base
  then show ?case using inst.entries_epoch[OF inst.linked_timely entries_base.prems(1)] by simp
next
  case (entries_next E t c E')
  have "epoch E' = Suc (epoch E)"
    using entries_next.hyps(2,3) unfolding inst.timely_def mach.counts_def mach.closes_def by simp
  then consider "epoch E0 < epoch E" | "epoch E0 = epoch E" using entries_next.prems(2) by linarith
  then show ?case
  proof cases
    case 1 then show ?thesis using entries_next.IH entries_next.prems(1) by blast
  next
    case 2
    then have "E0 = E" using proposition_22a(1)[OF entries_next.prems(1) entries_next.hyps(1)] by blast
    then show ?thesis using entries_next.hyps(2,3) by blast
  qed
qed

lemma closes_true:
  "\<lbrakk>true_of X \<kappa> E; inst.timely X \<kappa> t E c; closes' c E'\<rbrakk> \<Longrightarrow> true_of X \<kappa> E' \<and> epoch E' = Suc (epoch E)"
proof -
  assume a: "true_of X \<kappa> E" "inst.timely X \<kappa> t E c" "closes' c E'"
  have "epoch E' = Suc (epoch E)" using a(2,3) unfolding inst.timely_def mach.counts_def mach.closes_def by simp
  then show ?thesis using inst.entries_next[where K = "inst.timely X \<kappa>", OF a] by blast
qed

text \<open>A verifier can be led to any true entry from the anchor on.\<close>

lemma climb:
  assumes E: "true_of X (rule F X) E"
  shows "\<lbrakk>epoch E = epoch E0 + n; true_of X (rule F X) E0; epoch (anchor F X) \<le> epoch E0; walks s X (rule F X) (anchor F X) E0; knows_true F X s\<rbrakk>
    \<Longrightarrow> \<exists>s'. catches_up F I s s' \<and> walks s' X (rule F X) (anchor F X) E"
proof (induction n arbitrary: E0 s)
  case 0
  then have "E0 = E" using proposition_22a(1)[OF _ E] by simp
  then show ?case using 0(4) unfolding catches_up_def by blast
next
  case (Suc n)
  let ?\<kappa> = "rule F X"
  have "\<exists>s1 E1. (s1 = s \<or> catches_up F I s s1) \<and> succs s1 X ?\<kappa> E0 = Some E1 \<and> true_of X ?\<kappa> E1 \<and> epoch E1 = Suc (epoch E0) \<and> knows_true F X s1
     \<and> walks s1 X ?\<kappa> (anchor F X) E0"
  proof (cases "succs s X ?\<kappa> E0")
    case (Some E1)
    then obtain t c where "inst.timely X ?\<kappa> t E0 c" "closes' c E1" using Suc.prems(2,3,5) unfolding knows_true_def by blast
    then show ?thesis using closes_true[OF Suc.prems(2)] Some Suc.prems by blast
  next
    case None
    obtain t c E1 where c: "inst.timely X ?\<kappa> t E0 c" "closes' c E1" using next_true[OF E Suc.prems(2)] Suc.prems(1) by auto
    define s1 where "s1 = s\<lparr>succs := (succs s)(X := (succs s X)(?\<kappa> := (succs s X ?\<kappa>)(E0 := Some E1)))\<rparr>"
    have r: "\<forall>h. exec I h s (Record X ?\<kappa> E0 c E1) = Some s1" using None c unfolding inst.timely_def s1_def by simp
    then have u: "catches_up F I s s1" unfolding catches_up_def using c(1) by (intro r_into_rtranclp) blast
    have "succs s1 X ?\<kappa> E0 = Some E1" by (simp add: s1_def)
    moreover have "walks s1 X ?\<kappa> (anchor F X) E0" by (rule walks_mono[OF Suc.prems(4)]) (rule record_effect(3)[OF c(1) r])
    ultimately show ?thesis using u closes_true[OF Suc.prems(2) c] record_effect(4)[OF c(1) r Suc.prems(5)] by blast
  qed
  then obtain s1 E1 where s1: "s1 = s \<or> catches_up F I s s1" "succs s1 X ?\<kappa> E0 = Some E1" "true_of X ?\<kappa> E1" "epoch E1 = Suc (epoch E0)"
    "knows_true F X s1" "walks s1 X ?\<kappa> (anchor F X) E0" by blast
  have "walks s1 X ?\<kappa> (anchor F X) E1" using s1(6,2) unfolding walks_def by (rule rtranclp.rtrancl_into_rtrancl)
  moreover have "epoch E = epoch E1 + n" "epoch (anchor F X) \<le> epoch E1" using Suc.prems(1,3) s1(4) by simp_all
  ultimately obtain s' where s': "catches_up F I s1 s'" "walks s' X ?\<kappa> (anchor F X) E"
    using Suc.IH[of E1 s1] s1(3,5) by blast
  have "catches_up F I s s" unfolding catches_up_def by (rule rtranclp.rtrancl_refl)
  then have "catches_up F I s s1" using s1(1) by blast
  then have "catches_up F I s s'" using s'(1) unfolding catches_up_def by (rule rtranclp_trans)
  then show ?case using s'(2) by blast
qed

text \<open>There it accepts whatever a timely certificate under that entry covers, on the certificate or on a path.\<close>

lemma accepts_now:
  assumes "true_of X (rule F X) E" "epoch (anchor F X) \<le> epoch E" "inst.timely X (rule F X) t E c"
    and "length (chain (start E)) \<le> h" "mach.holds_at (cdig c) h (carries st)"
    and "walks s X (rule F X) (anchor F X) E" "knows_true F X s"
  shows "\<exists>\<rho>. shown s F X st \<rho> \<and> (\<forall>E c h. \<rho> = By_Cert E c h \<longrightarrow> (\<exists>t. inst.exists_at X t c))"
proof (cases "succs s X (rule F X) E")
  case None
  then have "shown s F X st (By_Cert E c h)" using assms unfolding inst.timely_def mach.holds_at_def by simp
  then show ?thesis using assms(3) unfolding inst.timely_def by blast
next
  case (Some E')
  then obtain t' c' where c': "inst.timely X (rule F X) t' E c'" "closes' c' E'" using assms(1,2,7) unfolding knows_true_def by blast
  have "prefix (chain (cdig c)) (chain (cdig c'))"
    using inst.linked_pair(3)[OF inst.linked_timely assms(1) c'(1) assms(3) c'(2)] .
  moreover have "start E' = cdig c'" using c'(2) unfolding mach.closes_def by simp
  ultimately have "h < length (chain (start E')) \<and> carries st (chain (start E') ! h)"
    using assms(5) unfolding mach.holds_at_def prefix_def by (auto simp: nth_append)
  then have "shown s F X st (By_Path E h)" using assms(4,6) Some by simp
  then show ?thesis by blast
qed

text \<open>The two together, for finitely many statements of any instances with true anchors and (S2).\<close>

theorem all_can_be_shown:
  assumes "finite S" "\<forall>(X, st) \<in> S. evident F X st" "\<forall>(X, st) \<in> S. true_of X (rule F X) (anchor F X) \<and> knows_true F X s"
  shows "\<exists>s'. catches_up F I s s' \<and> (\<forall>(X, st) \<in> S. \<exists>\<rho>. shown s' F X st \<rho> \<and> (\<forall>E c h. \<rho> = By_Cert E c h \<longrightarrow> (\<exists>t. inst.exists_at X t c)))"
proof -
  have "\<forall>x \<in> S. \<exists>E t c h. true_of (fst x) (rule F (fst x)) E \<and> epoch (anchor F (fst x)) \<le> epoch E \<and> inst.timely (fst x) (rule F (fst x)) t E c
     \<and> length (chain (start E)) \<le> h \<and> mach.holds_at (cdig c) h (carries (snd x))"
    using assms(2) unfolding evident_def by (simp add: case_prod_beta)
  then obtain E t c h where e: "\<And>x. x \<in> S \<Longrightarrow> true_of (fst x) (rule F (fst x)) (E x) \<and> epoch (anchor F (fst x)) \<le> epoch (E x)
     \<and> inst.timely (fst x) (rule F (fst x)) (t x) (E x) (c x) \<and> length (chain (start (E x))) \<le> h x \<and> mach.holds_at (cdig (c x)) (h x) (carries (snd x))"
    by metis
  have "\<exists>s'. catches_up F I s s' \<and> (\<forall>x \<in> T. walks s' (fst x) (rule F (fst x)) (anchor F (fst x)) (E x))" if "T \<subseteq> S" for T
    using finite_subset[OF that assms(1)] that
  proof (induction rule: finite_induct)
    case empty then show ?case unfolding catches_up_def by blast
  next
    case (insert x T)
    then obtain s1 where s1: "catches_up F I s s1" "\<forall>x \<in> T. walks s1 (fst x) (rule F (fst x)) (anchor F (fst x)) (E x)" by auto
    have a: "true_of (fst x) (rule F (fst x)) (anchor F (fst x))" "knows_true F (fst x) s" using assms(3) insert.prems by (auto simp: case_prod_beta)
    have xe: "true_of (fst x) (rule F (fst x)) (E x)" "epoch (anchor F (fst x)) \<le> epoch (E x)" using e[of x] insert.prems by simp_all
    have w0: "walks s1 (fst x) (rule F (fst x)) (anchor F (fst x)) (anchor F (fst x))" unfolding walks_def by simp
    have ep: "epoch (E x) = epoch (anchor F (fst x)) + (epoch (E x) - epoch (anchor F (fst x)))" using xe(2) by simp
    have k1: "knows_true F (fst x) s1" using catches_up_effect[OF s1(1)] a(2) by blast
    obtain s2 where s2: "catches_up F I s1 s2" "walks s2 (fst x) (rule F (fst x)) (anchor F (fst x)) (E x)"
      using climb[OF xe(1) ep a(1) order_refl w0 k1] by blast
    have "walks s2 (fst y) (rule F (fst y)) (anchor F (fst y)) (E y)" if "y \<in> T" for y
      by (rule walks_mono[OF bspec[OF s1(2) that]]) (use catches_up_effect[OF s2(1)] in blast)
    moreover have "catches_up F I s s2" using s1(1) s2(1) unfolding catches_up_def by (rule rtranclp_trans)
    ultimately show ?case using s2(2) by blast
  qed
  then obtain s' where s': "catches_up F I s s'" "\<forall>x \<in> S. walks s' (fst x) (rule F (fst x)) (anchor F (fst x)) (E x)" by blast
  have "\<exists>\<rho>. shown s' F (fst x) (snd x) \<rho> \<and> (\<forall>E c h. \<rho> = By_Cert E c h \<longrightarrow> (\<exists>t. inst.exists_at (fst x) t c))" if x: "x \<in> S" for x
  proof -
    have "knows_true F (fst x) s'" using assms(3) x catches_up_effect[OF s'(1)] by (auto simp: case_prod_beta)
    then show ?thesis using accepts_now[of "fst x" F "E x" "t x" "c x" "h x" "snd x" s'] e[OF x] s'(2) x by blast
  qed
  then show ?thesis using s'(1) by (intro exI[of _ s']) (auto simp: case_prod_beta)
qed

section \<open>Theorem 25(d): nothing but the relay is missing\<close>

text \<open>First half. A participant of a lane with the exit can always freeze, unless the lane is recorded as the one that consumed the version, that is, unless it has applied.\<close>

theorem freeze_enabled:
  "\<lbrakk>wf_founding F; I \<in> set (parts F); may_exit F\<rbrakk> \<Longrightarrow> exec I h s (Freeze F) \<noteq> None \<or> consumer s (obj F I) (ver F I) = Some (Some F)"
  by (simp add: Let_def)

lemma consumer_applied:
  "\<lbrakk>rseq I s l s'; consumer s' (obj F I) (ver F I) = Some (Some F)\<rbrakk> \<Longrightarrow> consumer s (obj F I) (ver F I) = Some (Some F)
     \<or> (\<exists>(h, r) \<in> set l. \<exists>oc. emits r = Some (In F oc) \<or> emits r = Some (Exited F oc))"
proof (induction rule: rseq.induct)
  case (rseq_cons h s r s1 l s2)
  then consider "consumer s1 (obj F I) (ver F I) = Some (Some F)"
    | "\<exists>(h, r) \<in> set l. \<exists>oc. emits r = Some (In F oc) \<or> emits r = Some (Exited F oc)" by blast
  then show ?case
  proof cases
    case 1
    let ?x = "obj F I"
    consider "consumer s1 ?x = consumer s ?x"
      | G oc where "emits r = Some (In G oc) \<or> emits r = Some (Exited G oc)" "obj G I = ?x" "consumer s1 ?x = (consumer s ?x)(ver G I := Some (Some G))"
      | k where "consumer s1 ?x = (consumer s ?x)(k := Some None)"
      using exec_object[OF rseq_cons.hyps(1), of ?x] by (elim disjE exE conjE) blast+
    then show ?thesis
    proof cases
      case 2
      show ?thesis
      proof (cases "ver G I = ver F I")
        case True
        then have "G = F" using 1 2(3) by simp
        then show ?thesis using 2(1) by auto
      qed (use 1 2(3) in simp)
    qed (use 1 in \<open>auto split: if_split_asm\<close>)
  qed auto
qed simp

text \<open>Second half. \<open>I\<close> is steady and holds a frozen lock for \<open>F\<close> on its chain. Of every other participant a certified \<open>Out\<close>, or a certified \<open>In\<close> on its chain, can be shown.
  Then \<open>I\<close> can leave: after it has recorded some hand-offs, some \<open>Exit(F, oc, \<Omega>)\<close> with certificates that exist is valid at any height. The arbiters may be dead. They may not be
  followed unsafely: each has a true anchor and (S2).\<close>

lemma certs_exist:
  "\<lbrakk>\<And>X. X \<in> B \<Longrightarrow> \<forall>E c h. \<Phi> X = By_Cert E c h \<longrightarrow> (\<exists>t. inst.exists_at X t c); (Y, \<kappa>, E, c) \<in> certs F B \<Phi>\<rbrakk> \<Longrightarrow> \<exists>t. inst.exists_at Y t c"
  unfolding certs_def by blast

theorem theorem_25d_exit_enabled:
  assumes wf: "wf_founding F" "may_exit F" and I: "I \<in> set (parts F)" "steady_in F I" "on_chain I (rule F I) D"
    and lk: "lock (objects (state D) (obj F I)) = Some F" "frozen (objects (state D) (obj F I))"
    and anch: "\<forall>X \<in> in_lane F. anchored_for F X"
    and others: "\<forall>J \<in> set (parts F) - {I}. evident F J (Out F)
        \<or> (\<exists>oc D' h. steady_in F J \<and> evident F J (In F oc) \<and> on_chain J (rule F J) D' \<and> mach.holds_at D' h (carries (In F oc)))"
  shows "\<exists>s' oc \<Omega> \<Phi> \<Lambda>. catches_up F I (state D) s' \<and> (\<forall>n. exec I n s' (Exit F oc \<Omega> \<Phi> \<Lambda>) \<noteq> None)
     \<and> (\<forall>(Y, \<kappa>, E, c) \<in> uses I (Exit F oc \<Omega> \<Phi> \<Lambda>). \<exists>t. inst.exists_at Y t c)"
proof -
  have "locks_ok I (genesis I)" unfolding locks_ok_def using first_free by simp
  then have "locks_ok I (state D)" using locks_ok_rseq[OF on_chain_seq[OF I(3)]] by blast
  then have ver: "version (objects (state D) (obj F I)) = ver F I" using lk(1) unfolding locks_ok_def by blast
  have IL: "I \<in> in_lane F" using I(1) unfolding in_lane_def by simp
  have kn: "true_of X (rule F X) (anchor F X) \<and> knows_true F X (state D)" if "X \<in> in_lane F" for X
    using on_chain_knows[OF _ IL I(2,3)] anch that unfolding anchored_for_def by blast
  define ok where "ok = (\<lambda>s' X st \<rho>. shown s' F X st \<rho> \<and> (\<forall>E c h. \<rho> = By_Cert E c h \<longrightarrow> (\<exists>t. inst.exists_at X t c)))"
  have goal: ?thesis if cu: "catches_up F I (state D) s'" and ex: "exit_shown s' I F oc \<Omega> \<Phi> \<Lambda>"
    and us: "\<forall>(Y, \<kappa>, E, c) \<in> uses I (Exit F oc \<Omega> \<Phi> \<Lambda>). \<exists>t. inst.exists_at Y t c" for s' oc \<Omega> \<Phi> \<Lambda>
  proof -
    have "objects s' = objects (state D)" using catches_up_effect[OF cu] by blast
    then have "\<forall>n. exec I n s' (Exit F oc \<Omega> \<Phi> \<Lambda>) \<noteq> None" using wf I(1) lk ver ex by (simp add: Let_def)
    then show ?thesis using cu us by blast
  qed
  show ?thesis
  proof (cases "\<forall>J \<in> set (parts F) - {I}. evident F J (Out F)")
    case True
    let ?S = "(\<lambda>J. (J, Out F)) ` (set (parts F) - {I})"
    have "\<exists>s'. catches_up F I (state D) s' \<and> (\<forall>(X, st) \<in> ?S. \<exists>\<rho>. shown s' F X st \<rho> \<and> (\<forall>E c h. \<rho> = By_Cert E c h \<longrightarrow> (\<exists>t. inst.exists_at X t c)))"
      by (rule all_can_be_shown) (use True kn in \<open>auto simp: in_lane_def\<close>)
    then obtain s' where s': "catches_up F I (state D) s'" "\<forall>J \<in> set (parts F) - {I}. \<exists>\<rho>. ok s' J (Out F) \<rho>" unfolding ok_def by auto
    then obtain \<rho> where \<rho>: "\<And>J. J \<in> set (parts F) - {I} \<Longrightarrow> ok s' J (Out F) (\<rho> J)" by metis
    show ?thesis
    proof (rule goal[OF s'(1), of Fail "\<lambda>J. (None, \<rho> J)" \<rho> \<rho>])
      show "exit_shown s' I F Fail (\<lambda>J. (None, \<rho> J)) \<rho> \<rho>" using \<rho> unfolding exit_shown_def other_out_def ok_def by simp
      show "\<forall>(Y, \<kappa>, E, c) \<in> uses I (Exit F Fail (\<lambda>J. (None, \<rho> J)) \<rho> \<rho>). \<exists>t. inst.exists_at Y t c"
      proof -
        have "uses I (Exit F Fail (\<lambda>J. (None, \<rho> J)) \<rho> \<rho>) = certs F (set (parts F) - {I}) \<rho>" by (simp add: comp_def)
        then show ?thesis using certs_exist[of "set (parts F) - {I}" \<rho>] \<rho> unfolding ok_def by blast
      qed
    qed
  next
    case False
    then obtain K oc D' h where K: "K \<in> set (parts F) - {I}" "steady_in F K" "evident F K (In F oc)" "on_chain K (rule F K) D'"
      "mach.holds_at D' h (carries (In F oc))" using others by blast
    have KL: "K \<in> in_lane F" using K(1) unfolding in_lane_def by simp
    obtain r where r: "r \<in> set (requests (chain D' ! h))" "h < length (chain D')" "emits r = Some (In F oc) \<or> emits r = Some (Exited F oc)"
      "rests_on_final D' K r F oc \<or> rests_on_out D' K r F oc \<and> emits r = Some (Exited F oc)"
      using application_rests[OF K(4) disjI1[OF K(5)]] by metis
    have "emits r \<noteq> Some (Exited F oc)"
    proof
      assume "emits r = Some (Exited F oc)"
      then have "mach.holds_at D' h (carries (Exited F oc))" using r(1,2) unfolding mach.holds_at_def carries_def by blast
      then show False using on_chain_contradictory[OF K(4,4) exited_in _ K(5)] by blast
    qed
    then have f: "rests_on_final D' K r F oc" using r(4) by blast
    have ev: "evident F X st" if "X \<in> in_lane F" "backed D' K r F X E c k st" for X E c k st
      using backed_evident[OF _ KL K(2,4) r(2,1) that(2)] anch that(1) by blast
    have "\<forall>J \<in> set (parts F) - {I}. \<exists>v. evident F J (other_out F v)"
      using others unfolding other_out_def by (metis option.simps(4,5))
    then obtain v0 where v0: "\<And>J. J \<in> set (parts F) - {I} \<Longrightarrow> evident F J (other_out F (v0 J))" by metis
    define v where "v = v0(K := Some oc)"
    have v: "evident F J (other_out F (v J))" if "J \<in> set (parts F) - {I}" for J
      using v0[OF that] K(3) unfolding v_def other_out_def by simp
    let ?S = "(\<lambda>J. (J, other_out F (v J))) ` (set (parts F) - {I}) \<union> (\<lambda>R. (R, says F R oc)) ` set (arbs F)
        \<union> (if oc = Com then (\<lambda>J. (J, Locked F)) ` set (parts F) else {})"
    have e: "\<forall>(X, st) \<in> ?S. evident F X st"
    proof -
      have "evident F R (says F R oc)" if "R \<in> set (arbs F)" for R
        using f that ev unfolding rests_on_final_def in_lane_def by blast
      moreover have "evident F J (Locked F)" if "oc = Com" "J \<in> set (parts F)" for J
        using f that ev unfolding rests_on_final_def in_lane_def by blast
      ultimately show ?thesis using v by auto
    qed
    have "\<exists>s'. catches_up F I (state D) s' \<and> (\<forall>(X, st) \<in> ?S. \<exists>\<rho>. shown s' F X st \<rho> \<and> (\<forall>E c h. \<rho> = By_Cert E c h \<longrightarrow> (\<exists>t. inst.exists_at X t c)))"
      by (rule all_can_be_shown[OF _ e]) (use kn in \<open>auto simp: in_lane_def\<close>)
    then obtain s' where s': "catches_up F I (state D) s'" "\<forall>(X, st) \<in> ?S. \<exists>\<rho>. ok s' X st \<rho>" unfolding ok_def by blast
    have p: "\<exists>\<rho>. ok s' X st \<rho>" if "(X, st) \<in> ?S" for X st using bspec[OF s'(2) that] by simp
    have p1: "\<exists>\<rho>. ok s' J (other_out F (v J)) \<rho>" if "J \<in> set (parts F) - {I}" for J by (rule p) (use that in blast)
    have p2: "\<exists>\<rho>. ok s' R (says F R oc) \<rho>" if "R \<in> set (arbs F)" for R by (rule p) (use that in blast)
    have p3: "\<exists>\<rho>. ok s' J (Locked F) \<rho>" if "oc = Com" "J \<in> set (parts F)" for J by (rule p) (use that in simp)
    define \<omega> where "\<omega> = (\<lambda>J. SOME \<rho>. ok s' J (other_out F (v J)) \<rho>)"
    define \<Phi> where "\<Phi> = (\<lambda>R. SOME \<rho>. ok s' R (says F R oc) \<rho>)"
    define \<Lambda> where "\<Lambda> = (\<lambda>J. SOME \<rho>. ok s' J (Locked F) \<rho>)"
    have w: "\<And>J. J \<in> set (parts F) - {I} \<Longrightarrow> ok s' J (other_out F (v J)) (\<omega> J)" "\<And>R. R \<in> set (arbs F) \<Longrightarrow> ok s' R (says F R oc) (\<Phi> R)"
      "\<And>J. oc = Com \<Longrightarrow> J \<in> set (parts F) \<Longrightarrow> ok s' J (Locked F) (\<Lambda> J)"
      unfolding \<omega>_def \<Phi>_def \<Lambda>_def by (rule someI_ex, erule p1, rule someI_ex, erule p2, rule someI_ex, erule (1) p3)
    show ?thesis
    proof (rule goal[OF s'(1), of oc "\<lambda>J. (v J, \<omega> J)" \<Phi> \<Lambda>])
      have x: "\<exists>J \<in> set (parts F) - {I}. v J = Some oc" using K(1) unfolding v_def by auto
      then have n: "\<not> (\<forall>J \<in> set (parts F) - {I}. fst (v J, \<omega> J) = None)" by auto
      have a: "\<forall>J \<in> set (parts F) - {I}. shown s' F J (other_out F (v J)) (\<omega> J)" using w(1) unfolding ok_def by blast
      have b: "final s' F oc \<Phi> \<Lambda>" unfolding final_def all_locked_def using w(2,3) unfolding ok_def by blast
      show "exit_shown s' I F oc (\<lambda>J. (v J, \<omega> J)) \<Phi> \<Lambda>"
        unfolding exit_shown_def if_not_P[OF n] using a b x by simp
      show "\<forall>(Y, \<kappa>, E, c) \<in> uses I (Exit F oc (\<lambda>J. (v J, \<omega> J)) \<Phi> \<Lambda>). \<exists>t. inst.exists_at Y t c"
      proof -
        have u0: "uses I (Exit F oc (\<lambda>J. (v J, \<omega> J)) \<Phi> \<Lambda>) \<subseteq> certs F (set (parts F) - {I}) \<omega> \<union> certs F (set (arbs F)) \<Phi> \<union> (if oc = Com then certs F (set (parts F)) \<Lambda> else {})"
          by (auto simp: comp_def)
        have u1: "\<exists>t. inst.exists_at Y t c" if "(Y, \<kappa>, E, c) \<in> certs F (set (parts F) - {I}) \<omega>" for Y \<kappa> E c
          by (rule certs_exist[OF _ that]) (use w(1) in \<open>unfold ok_def, blast\<close>)
        have u2: "\<exists>t. inst.exists_at Y t c" if "(Y, \<kappa>, E, c) \<in> certs F (set (arbs F)) \<Phi>" for Y \<kappa> E c
          by (rule certs_exist[OF _ that]) (use w(2) in \<open>unfold ok_def, blast\<close>)
        have u3: "\<exists>t. inst.exists_at Y t c" if "oc = Com" "(Y, \<kappa>, E, c) \<in> certs F (set (parts F)) \<Lambda>" for Y \<kappa> E c
          by (rule certs_exist[OF _ that(2)]) (use w(3)[OF that(1)] in \<open>unfold ok_def, blast\<close>)
        show ?thesis
        proof (intro ballI, clarify)
          fix Y \<kappa> E c assume "(Y, \<kappa>, E, c) \<in> uses I (Exit F oc (\<lambda>J. (v J, \<omega> J)) \<Phi> \<Lambda>)"
          from subsetD[OF u0 this] show "\<exists>t. inst.exists_at Y t c"
          proof (elim UnE)
            assume a: "(Y, \<kappa>, E, c) \<in> (if oc = Com then certs F (set (parts F)) \<Lambda> else {})"
            then have "oc = Com" "(Y, \<kappa>, E, c) \<in> certs F (set (parts F)) \<Lambda>" by (simp_all split: if_split_asm)
            then show ?thesis by (rule u3)
          qed (erule u1, erule u2)
        qed
      qed
    qed
  qed
qed

section \<open>The last step of Theorem 7\<close>

text \<open>\<open>I\<close> is steady and holds a lock for \<open>F\<close>. Every arbiter has certified \<open>oc\<close> and, for a commit, every participant its lock. Then \<open>I\<close> can apply \<open>oc\<close>, after it has recorded some
  hand-offs. For a commit the lock receipts must be acceptable to \<open>I\<close>, so the other participants too need a true anchor and (S2). For a fail they need nothing.\<close>

theorem theorem_7_apply_enabled:
  assumes wf: "wf_founding F" and I: "I \<in> set (parts F)" "steady_in F I" "on_chain I (rule F I) D"
    and lk: "lock (objects (state D) (obj F I)) = Some F" "\<not> frozen (objects (state D) (obj F I))" "F \<notin> refused (state D)"
    and anch: "\<forall>R \<in> set (arbs F). anchored_for F R" "oc = Com \<Longrightarrow> \<forall>J \<in> set (parts F). anchored_for F J"
    and ev: "\<forall>R \<in> set (arbs F). evident F R (says F R oc)" "oc = Com \<Longrightarrow> \<forall>J \<in> set (parts F). evident F J (Locked F)"
  shows "\<exists>s' \<Phi> \<Lambda>. catches_up F I (state D) s' \<and> (\<forall>n. exec I n s' (Apply F oc \<Phi> \<Lambda>) \<noteq> None)
     \<and> (\<forall>(Y, \<kappa>, E, c) \<in> uses I (Apply F oc \<Phi> \<Lambda>). \<exists>t. inst.exists_at Y t c)"
proof -
  have "locks_ok I (genesis I)" unfolding locks_ok_def using first_free by simp
  then have "locks_ok I (state D)" using locks_ok_rseq[OF on_chain_seq[OF I(3)]] by blast
  then have ver: "version (objects (state D) (obj F I)) = ver F I" using lk(1) unfolding locks_ok_def by blast
  have IL: "I \<in> in_lane F" using I(1) unfolding in_lane_def by simp
  have kn: "true_of X (rule F X) (anchor F X) \<and> knows_true F X (state D)" if "anchored_for F X" for X
    using on_chain_knows[OF that IL I(2,3)] that unfolding anchored_for_def by blast
  define ok where "ok = (\<lambda>s' X st \<rho>. shown s' F X st \<rho> \<and> (\<forall>E c h. \<rho> = By_Cert E c h \<longrightarrow> (\<exists>t. inst.exists_at X t c)))"
  let ?S = "(\<lambda>R. (R, says F R oc)) ` set (arbs F) \<union> (if oc = Com then (\<lambda>J. (J, Locked F)) ` set (parts F) else {})"
  have "\<exists>s'. catches_up F I (state D) s' \<and> (\<forall>(X, st) \<in> ?S. \<exists>\<rho>. shown s' F X st \<rho> \<and> (\<forall>E c h. \<rho> = By_Cert E c h \<longrightarrow> (\<exists>t. inst.exists_at X t c)))"
    by (rule all_can_be_shown) (use ev anch kn in auto)
  then obtain s' where s': "catches_up F I (state D) s'" "\<forall>(X, st) \<in> ?S. \<exists>\<rho>. ok s' X st \<rho>" unfolding ok_def by blast
  have p: "\<exists>\<rho>. ok s' X st \<rho>" if "(X, st) \<in> ?S" for X st using bspec[OF s'(2) that] by simp
  have p2: "\<exists>\<rho>. ok s' R (says F R oc) \<rho>" if "R \<in> set (arbs F)" for R by (rule p) (use that in blast)
  have p3: "\<exists>\<rho>. ok s' J (Locked F) \<rho>" if "oc = Com" "J \<in> set (parts F)" for J by (rule p) (use that in simp)
  define \<Phi> where "\<Phi> = (\<lambda>R. SOME \<rho>. ok s' R (says F R oc) \<rho>)"
  define \<Lambda> where "\<Lambda> = (\<lambda>J. SOME \<rho>. ok s' J (Locked F) \<rho>)"
  have w: "\<And>R. R \<in> set (arbs F) \<Longrightarrow> ok s' R (says F R oc) (\<Phi> R)" "\<And>J. oc = Com \<Longrightarrow> J \<in> set (parts F) \<Longrightarrow> ok s' J (Locked F) (\<Lambda> J)"
    unfolding \<Phi>_def \<Lambda>_def by (rule someI_ex, erule p2, rule someI_ex, erule (1) p3)
  have f: "final s' F oc \<Phi> \<Lambda>" unfolding final_def all_locked_def using w unfolding ok_def by blast
  have "objects s' = objects (state D)" "refused s' = refused (state D)" using catches_up_effect[OF s'(1)] by blast+
  then have "\<forall>n. exec I n s' (Apply F oc \<Phi> \<Lambda>) \<noteq> None" using wf I(1) lk ver f by (simp add: Let_def)
  moreover have u1: "\<exists>t. inst.exists_at Y t c" if "(Y, \<kappa>, E, c) \<in> certs F (set (arbs F)) \<Phi>" for Y \<kappa> E c
    by (rule certs_exist[OF _ that]) (use w(1) in \<open>unfold ok_def, blast\<close>)
  moreover have u2: "\<exists>t. inst.exists_at Y t c" if "oc = Com" "(Y, \<kappa>, E, c) \<in> certs F (set (parts F)) \<Lambda>" for Y \<kappa> E c
    by (rule certs_exist[OF _ that(2)]) (use w(2)[OF that(1)] in \<open>unfold ok_def, blast\<close>)
  have "\<forall>(Y, \<kappa>, E, c) \<in> uses I (Apply F oc \<Phi> \<Lambda>). \<exists>t. inst.exists_at Y t c"
    using u1 u2 by (cases oc) auto
  ultimately show ?thesis using s'(1) by blast
qed

end

end
