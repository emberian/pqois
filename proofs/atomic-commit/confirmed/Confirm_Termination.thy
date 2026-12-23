(* Termination with confirmations: a safe live participant that has locked applies the arbiters' outcome, whatever the other participants do. *)
theory Confirm_Termination
  imports Confirm_Leave
begin

context lanes
begin

section \<open>When a statement can be shown\<close>

text \<open>The statements with which a transaction \<open>F\<close> proceeds.\<close>

inductive_set steps_of :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> ('x, 'm, 'd, 'o, 'w) stmt set" for F where
  "Decided F oc \<in> steps_of F" | "Endorsed F oc \<in> steps_of F" | "In F oc \<in> steps_of F"

text \<open>The descriptor contains, in the checkpoint of each instance, the closing digest of the epoch before. So nobody could name \<open>F\<close> in a block under that
  digest. The model does not order the making of digests, and has this as a hypothesis.\<close>

definition fresh :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> bool" where
  "fresh F \<longleftrightarrow> (\<forall>X \<in> in_lane F. \<forall>b \<in> set (chain (start (anchor F X))). \<forall>st \<in> steps_of F. \<not> carries st b)"

lemma starts_grow:
  "true_of X \<kappa> E \<Longrightarrow> true_of X \<kappa> E0 \<Longrightarrow> epoch E0 \<le> epoch E \<Longrightarrow> prefix (chain (start E0)) (chain (start E))"
proof (induction rule: inst.entries.induct)
  case entries_base
  have "epoch E0 = epoch (first X)" using inst.entries_epoch[OF inst.linked_timely entries_base.prems(1)] entries_base.prems(2) by simp
  then have "E0 = first X" using proposition_22a(1)[OF entries_base.prems(1) inst.entries_base] by blast
  then show ?case by simp
next
  case (entries_next E t c E')
  have ep: "epoch E' = Suc (epoch E)" using closes_true[OF entries_next.hyps] by blast
  have t': "true_of X \<kappa> E'" using closes_true[OF entries_next.hyps] by blast
  show ?case
  proof (cases "epoch E0 = epoch E'")
    case True then show ?thesis using proposition_22a(1)[OF entries_next.prems(1) t'] by simp
  next
    case False
    then have "prefix (chain (start E0)) (chain (start E))" using entries_next.IH entries_next.prems ep by simp
    moreover have "prefix (chain (start E)) (chain (start E'))"
      using entries_next.hyps(2,3) unfolding inst.timely_def mach.counts_def mach.closes_def by (simp add: strict_prefix_def)
    ultimately show ?thesis by (rule prefix_order.trans)
  qed
qed

lemma chain_evident:
  assumes f: "fresh F" "X \<in> in_lane F" "true_of X (rule F X) (anchor F X)" and D: "on_chain X (rule F X) D" "mach.holds_at D h (carries st)"
    and st: "st \<in> steps_of F"
  shows "evident F X st"
proof -
  let ?\<kappa> = "rule F X"
  obtain r where r: "h < length (chain D)" "r \<in> set (requests (chain D ! h))" "emits r = Some st"
    using D(2) unfolding mach.holds_at_def carries_def by blast
  obtain t E c i where e: "true_of X ?\<kappa> E" "inst.timely X ?\<kappa> t E c" "length (chain (start E)) \<le> i" "i < length (chain (cdig c))"
      "r \<in> set (requests (chain (cdig c) ! i))" using on_chain_executes[OF D(1) r(1,2)] unfolding executes_def by blast
  have c: "carries st (chain (cdig c) ! i)" using e(5) r(3) unfolding carries_def by blast
  have "epoch (anchor F X) \<le> epoch E"
  proof (rule ccontr)
    assume "\<not> epoch (anchor F X) \<le> epoch E"
    then have l: "epoch E < epoch (anchor F X)" by simp
    obtain t' c' E1 where n: "inst.timely X ?\<kappa> t' E c'" "closes' c' E1" using next_true[OF f(3) e(1) l] by blast
    have "prefix (chain (cdig c)) (chain (cdig c'))" using inst.linked_pair(3)[OF inst.linked_timely e(1) n(1) e(2) n(2)] .
    moreover have "start E1 = cdig c'" using n(2) unfolding mach.closes_def by simp
    moreover have "prefix (chain (start E1)) (chain (start (anchor F X)))"
      using starts_grow[OF f(3)] closes_true[OF e(1) n] l by simp
    ultimately have "prefix (chain (cdig c)) (chain (start (anchor F X)))" by (metis prefix_order.trans)
    then have "chain (cdig c) ! i \<in> set (chain (start (anchor F X)))" using nth_mem[OF e(4)] set_mono_prefix by blast
    then show False using f(1,2) st c unfolding fresh_def by blast
  qed
  then show ?thesis unfolding evident_def using e(1-4) c unfolding mach.holds_at_def by blast
qed

lemma evident_chain:
  "evident F X st \<Longrightarrow> \<exists>D h. on_chain X (rule F X) D \<and> mach.holds_at D h (carries st)"
  unfolding evident_def on_chain_def by blast

section \<open>Live instances\<close>

text \<open>\<open>enabled F X D st\<close>: after its chain \<open>D\<close>, and after it has recorded some handovers on certificates that exist, \<open>X\<close> can execute at any later height a request that
  certifies \<open>st\<close> and whose certificates exist. A live instance certifies a statement of the transaction that stays enabled. The relayer's part is to submit the request; that it
  finds the certificates is the last clause of \<open>enabled\<close>.\<close>

definition enabled :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> 'd \<Rightarrow> ('x, 'm, 'd, 'o, 'w) stmt \<Rightarrow> bool" where
  "enabled F X D st \<longleftrightarrow> (\<exists>s' r. catches_up F X (state D) s' \<and> emits r = Some st \<and> (\<forall>n \<ge> length (chain D). exec X n s' r \<noteq> None)
     \<and> (\<forall>(Y, \<kappa>, E, c) \<in> uses X r \<union> cites X r. \<exists>t. inst.exists_at Y t c))"

definition live_for :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> bool" where
  "live_for F X \<longleftrightarrow> (\<exists>D. on_chain X (rule F X) D) \<and> (\<forall>D. \<forall>st \<in> steps_of F. on_chain X (rule F X) D
      \<and> (\<forall>D'. on_chain X (rule F X) D' \<and> prefix (chain D) (chain D') \<longrightarrow> enabled F X D' st) \<longrightarrow> evident F X st)"

lemma liveD:
  "\<lbrakk>live_for F X; on_chain X (rule F X) D; st \<in> steps_of F; \<And>D'. \<lbrakk>on_chain X (rule F X) D'; prefix (chain D) (chain D')\<rbrakk> \<Longrightarrow> enabled F X D' st\<rbrakk>
     \<Longrightarrow> evident F X st"
  unfolding live_for_def by blast

lemma catches_up_refl: "catches_up F I s s"
  unfolding catches_up_def by blast

lemma record_keeps: "exec I h s (Record Y \<kappa> E c E') = Some s' \<Longrightarrow> committed s' = committed s \<and> endorsed s' = endorsed s"
  by (auto split: if_split_asm)

lemma catches_up_records:
  "catches_up F I s s' \<Longrightarrow> committed s' = committed s \<and> endorsed s' = endorsed s"
  unfolding catches_up_def
proof (induction rule: rtranclp_induct)
  case (step s1 s2)
  from step.hyps(2) obtain Y E c E' where "\<forall>h. exec I h s1 (Record Y (rule F Y) E c E') = Some s2" by (elim exE conjE)
  from record_keeps[OF spec[OF this, of 0]] step.IH show ?case by simp
qed simp

section \<open>The arbiters\<close>

lemma committed_origin:
  "\<lbrakk>rseq I s l s'; F \<in> committed s'\<rbrakk> \<Longrightarrow> F \<in> committed s \<or> (\<exists>(h, r) \<in> set l. emits r = Some (Decided F Com))"
proof (induction rule: rseq.induct)
  case (rseq_cons h s r s1 l s2)
  have "F \<in> committed s1 \<Longrightarrow> F \<in> committed s \<or> emits r = Some (Decided F Com)"
    using rseq_cons.hyps(1) by (cases r) (auto simp: exec_simps split: if_split_asm)
  then show ?case using rseq_cons.IH[OF rseq_cons.prems] by auto
qed simp

lemma endorsed_origin:
  "\<lbrakk>rseq I s l s'; endorsed s' F = Some oc\<rbrakk> \<Longrightarrow> endorsed s F = Some oc \<or> (\<exists>(h, r) \<in> set l. emits r = Some (Endorsed F oc))"
proof (induction rule: rseq.induct)
  case (rseq_cons h s r s1 l s2)
  have "endorsed s1 F = Some oc \<Longrightarrow> endorsed s F = Some oc \<or> emits r = Some (Endorsed F oc)"
    using rseq_cons.hyps(1) by (cases r) (auto simp: exec_simps split: if_split_asm)
  then show ?case using rseq_cons.IH[OF rseq_cons.prems] by auto
qed simp

lemma trace_holds: "(k, r) \<in> set (trace 0 (chain D)) \<Longrightarrow> emits r = Some st \<Longrightarrow> mach.holds_at D k (carries st)"
  using in_trace[of k r 0 "chain D"] unfolding mach.holds_at_def carries_def by auto

lemma holds_trace: "mach.holds_at D k (carries st) \<Longrightarrow> \<exists>r. (k, r) \<in> set (trace 0 (chain D)) \<and> emits r = Some st"
  using in_trace[of k _ 0 "chain D"] unfolding mach.holds_at_def carries_def by auto

lemma holds_prefix: "\<lbrakk>mach.holds_at D k P; prefix (chain D) (chain D')\<rbrakk> \<Longrightarrow> mach.holds_at D' k P"
  unfolding mach.holds_at_def by (auto simp: prefix_def nth_append)

lemma one_outcome:
  assumes "evident F R (says F R oc)" "evident F R (says F R oc')"
  shows "oc = oc'"
proof (rule ccontr)
  assume ne: "oc \<noteq> oc'"
  obtain D h D' h' where a: "on_chain R (rule F R) D" "mach.holds_at D h (carries (says F R oc))"
    "on_chain R (rule F R) D'" "mach.holds_at D' h' (carries (says F R oc'))" using evident_chain assms by blast
  show False
  proof (cases oc)
    case Com then have "oc' = Fail" using ne by (cases oc') auto
    then show False using on_chain_contradictory[OF a(1,3) says_contradictory] a(2,4) Com by blast
  next
    case Fail then have "oc' = Com" using ne by (cases oc') auto
    then show False using on_chain_contradictory[OF a(3,1) says_contradictory] a(2,4) Fail by blast
  qed
qed

lemma says_step: "says F R oc \<in> steps_of F"
  unfolding says_def by (simp add: steps_of.intros)

text \<open>The first arbiter decides.\<close>

lemma first_decides:
  assumes wf: "wf_founding F" and fr: "fresh F" and R: "R = hd (arbs F)" "safe_for F R" "live_for F R"
    and D: "on_chain R (rule F R) D" "deadline F \<le> length (chain D)"
  shows "\<exists>oc. evident F R (says F R oc)"
proof (rule ccontr)
  assume n: "\<nexists>oc. evident F R (says F R oc)"
  have RL: "R \<in> in_lane F" using wf R(1) unfolding wf_founding_def in_lane_def by simp
  have tr: "true_of R (rule F R) (anchor F R)" using R(2) unfolding safe_for_iff anchored_for_def by blast
  have "enabled F R D' (says F R Fail)" if D': "on_chain R (rule F R) D'" "prefix (chain D) (chain D')" for D'
  proof -
    have "F \<notin> committed (state D')"
    proof
      assume "F \<in> committed (state D')"
      then obtain k r where "(k, r) \<in> set (trace 0 (chain D'))" "emits r = Some (Decided F Com)"
        using committed_origin[OF on_chain_seq[OF D'(1)]] first_undecided(1) by blast
      then have "mach.holds_at D' k (carries (says F R Com))" using trace_holds R(1) unfolding says_def by simp
      then show False using chain_evident[OF fr RL tr D'(1) _ says_step] n by blast
    qed
    moreover have "length (chain D) \<le> length (chain D')" using D'(2) by (rule prefix_length_le)
    ultimately have "\<forall>m \<ge> length (chain D'). exec R m (state D') (Decide_Fail F) \<noteq> None" using wf R(1) D(2) by simp
    then show ?thesis unfolding enabled_def using catches_up_refl R(1)
      by (intro exI[of _ "state D'"] exI[of _ "Decide_Fail F"]) (simp add: says_def)
  qed
  then show False using liveD[OF R(3) D(1) says_step] n by blast
qed

text \<open>\<open>lasting F V X st\<close>: from every state on its chain \<open>V\<close> can record handovers after which it accepts \<open>st\<close> of \<open>X\<close>, and still does so however many more it records. Nothing is
  assumed about \<open>X\<close>.\<close>

definition ok :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) stmt \<Rightarrow> ('m, 'd) receipt \<Rightarrow> bool" where
  "ok F s X st \<rho> \<longleftrightarrow> shown s F X st \<rho> \<and> (\<forall>E c h. \<rho> = By_Cert E c h \<longrightarrow> (\<exists>t. inst.exists_at X t c))"

definition lasting :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) stmt \<Rightarrow> bool" where
  "lasting F V X st \<longleftrightarrow> (\<forall>D s. on_chain V (rule F V) D \<and> catches_up F V (state D) s
     \<longrightarrow> (\<exists>s'. catches_up F V s s' \<and> (\<forall>s''. catches_up F V s' s'' \<longrightarrow> (\<exists>\<rho>. ok F s'' X st \<rho>))))"

lemma catches_up_trans: "catches_up F I s s' \<Longrightarrow> catches_up F I s' s'' \<Longrightarrow> catches_up F I s s''"
  unfolding catches_up_def by (rule rtranclp_trans)

lemma evident_lasting:
  assumes X: "anchored_for F X" "evident F X st" and V: "V \<in> in_lane F" "steady_in F V"
  shows "lasting F V X st"
  unfolding lasting_def
proof (intro allI impI, elim conjE)
  fix D s assume D: "on_chain V (rule F V) D" "catches_up F V (state D) s"
  have tr: "true_of X (rule F X) (anchor F X)" using X(1) unfolding anchored_for_def by blast
  have kn: "knows_true F X s'" if "catches_up F V (state D) s'" for s'
    using on_chain_knows[OF X(1) V D(1)] catches_up_effect[OF that] X(1) by blast
  obtain E t c h where e: "true_of X (rule F X) E" "epoch (anchor F X) \<le> epoch E" "inst.timely X (rule F X) t E c"
    "length (chain (start E)) \<le> h" "mach.holds_at (cdig c) h (carries st)" using X(2) unfolding evident_def by blast
  have ep: "epoch E = epoch (anchor F X) + (epoch E - epoch (anchor F X))" using e(2) by simp
  have w0: "walks s X (rule F X) (anchor F X) (anchor F X)" unfolding walks_def by simp
  obtain s' where s': "catches_up F V s s'" "walks s' X (rule F X) (anchor F X) E"
    using climb[OF e(1) X(1) ep tr order_refl w0 kn[OF D(2)]] by blast
  have "\<exists>\<rho>. ok F s'' X st \<rho>" if u: "catches_up F V s' s''" for s''
  proof -
    have "walks s'' X (rule F X) (anchor F X) E" by (rule walks_mono[OF s'(2)]) (use catches_up_effect[OF u] in blast)
    from accepts_now[OF e this kn] show ?thesis using D(2) s'(1) u catches_up_trans unfolding ok_def by metis
  qed
  then show "\<exists>s'. catches_up F V s s' \<and> (\<forall>s''. catches_up F V s' s'' \<longrightarrow> (\<exists>\<rho>. ok F s'' X st \<rho>))" using s'(1) by blast
qed

lemma lasting_together:
  assumes "finite B" and D: "on_chain V (rule F V) D"
  shows "\<forall>X \<in> B. lasting F V X (f X) \<Longrightarrow> \<exists>s'. catches_up F V (state D) s' \<and> (\<forall>s''. catches_up F V s' s'' \<longrightarrow> (\<forall>X \<in> B. \<exists>\<rho>. ok F s'' X (f X) \<rho>))"
  using assms(1)
proof (induction rule: finite_induct)
  case empty then show ?case using catches_up_refl by blast
next
  case (insert X B)
  then obtain s1 where s1: "catches_up F V (state D) s1" "\<forall>s''. catches_up F V s1 s'' \<longrightarrow> (\<forall>X \<in> B. \<exists>\<rho>. ok F s'' X (f X) \<rho>)" by auto
  have "lasting F V X (f X)" using insert.prems by simp
  then obtain s2 where s2: "catches_up F V s1 s2" "\<forall>s''. catches_up F V s2 s'' \<longrightarrow> (\<exists>\<rho>. ok F s'' X (f X) \<rho>)" using D s1(1) unfolding lasting_def by blast
  have "\<forall>Y \<in> insert X B. \<exists>\<rho>. ok F s'' Y (f Y) \<rho>" if "catches_up F V s2 s''" for s''
    using s2(2) that s1(2) catches_up_trans[OF s2(1) that] by blast
  then show ?case using catches_up_trans[OF s1(1) s2(1)] by blast
qed

lemma lasting_receipts:
  assumes "finite B" "on_chain V (rule F V) D" "\<forall>X \<in> B. lasting F V X (f X)"
  obtains s' \<Phi> where "catches_up F V (state D) s'" "\<And>X. X \<in> B \<Longrightarrow> ok F s' X (f X) (\<Phi> X)"
proof -
  obtain s' where s': "catches_up F V (state D) s'" "\<forall>X \<in> B. \<exists>\<rho>. ok F s' X (f X) \<rho>" using lasting_together[OF assms] catches_up_refl by blast
  from bchoice[OF s'(2)] obtain \<Phi> where "\<forall>X \<in> B. ok F s' X (f X) (\<Phi> X)" by (rule exE)
  then show thesis using that[OF s'(1)] by blast
qed

lemma ok_certs: "\<lbrakk>\<And>X. X \<in> B \<Longrightarrow> ok F s X (f X) (\<Phi> X); (Y, \<kappa>, E, c) \<in> certs F B \<Phi>\<rbrakk> \<Longrightarrow> \<exists>t. inst.exists_at Y t c"
  using certs_exist[of B \<Phi>] unfolding ok_def by blast

text \<open>Self-contained proofs of the confirmations of all participants, on certificates that exist. They can be shown to everybody, whatever he has recorded.\<close>

definition provable :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> ('m, 'd) dossier \<Rightarrow> bool" where
  "provable F J \<delta> \<longleftrightarrow> cited F J (Confirmed F) \<delta> \<and> (\<forall>(Y, \<kappa>, E, c) \<in> dossier_certs F J \<delta>. \<exists>t. inst.exists_at Y t c)"

definition all_provable :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> bool" where
  "all_provable F \<longleftrightarrow> (\<forall>J \<in> set (parts F). \<exists>\<delta>. provable F J \<delta>)"

text \<open>What the first arbiter accepted when it committed. It may have accepted confirmations of unsafe participants. The proofs exist for these too.\<close>

lemma commit_backed:
  assumes R: "R = hd (arbs F)" and c: "evident F R (says F R Com)" and I: "I \<in> set (parts F)"
  shows "\<exists>D i r E c k. on_chain R (rule F R) D \<and> i < length (chain D) \<and> r \<in> set (requests (chain D ! i)) \<and> backed D R r F I E c k (Confirmed F)"
proof -
  obtain D h where D: "on_chain R (rule F R) D" "mach.holds_at D h (carries (Decided F Com))"
    using evident_chain[OF c] R unfolding says_def by auto
  obtain r where r: "h < length (chain D)" "r \<in> set (requests (chain D ! h))" "emits r = Some (Decided F Com)"
    using D(2) unfolding mach.holds_at_def carries_def by blast
  obtain l s s' l' where e: "trace 0 (chain D) = l @ (h, r) # l'" "rseq R (genesis R) l s" "exec R h s r = Some s'"
    using on_chain_exec[OF D(1) r(1,2)] .
  obtain \<Gamma> where rr: "r = Commit F \<Gamma>" using r(3) by (cases r) auto
  have "shown s F I (Confirmed F) (\<Gamma> I)" using e(3) I unfolding rr all_confirmed_def by (auto simp: all_confirmed_def split: if_split_asm)
  moreover have "(I, rule F I, E, c) \<in> uses R r" if "\<Gamma> I = By_Cert E c h" for E c h
    using certsI[where \<Phi> = \<Gamma> and F = F, OF I that] unfolding rr by simp
  ultimately obtain E c k where "backed D R r F I E c k (Confirmed F)" using shown_backed[OF e(1,2)] by blast
  then show ?thesis using D(1) r(1,2) by blast
qed

lemma commit_provable:
  assumes "R = hd (arbs F)" "evident F R (says F R Com)"
  shows "all_provable F"
  unfolding all_provable_def
proof
  fix J assume "J \<in> set (parts F)"
  from commit_backed[OF assms this] obtain D i r E c k where b: "on_chain R (rule F R) D" "i < length (chain D)" "r \<in> set (requests (chain D ! i))"
    "backed D R r F J E c k (Confirmed F)" by (elim exE conjE)
  from backed_cited[OF b] show "\<exists>\<delta>. provable F J \<delta>" unfolding provable_def .
qed

text \<open>The outcome \<open>oc\<close> stands at \<open>R\<close>: every correct instance of the transaction can accept it from \<open>R\<close>, and for a commit the confirmations can be proved. \<open>R\<close> need not be safe,
  and both outcomes may stand at it.\<close>

definition stands :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> outcome \<Rightarrow> bool" where
  "stands F R oc \<longleftrightarrow> (oc = Com \<longrightarrow> all_provable F) \<and> (\<forall>V \<in> in_lane F. steady_in F V \<longrightarrow> lasting F V R (says F R oc))"

abbreviation before :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> 'x set" where
  "before F R \<equiv> set (takeWhile (\<lambda>Q. Q \<noteq> R) (arbs F))"

text \<open>\<open>Q\<close> shows every correct instance the same outcomes: one that a correct instance has accepted from it, every other can accept. This follows from a true anchor and (S2). It also holds for an unsafe instance
  that does not fork at a handover.\<close>

definition one_face :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> bool" where
  "one_face F Q \<longleftrightarrow> (\<forall>V D i r E c h oc. V \<in> in_lane F \<and> steady_in F V \<and> on_chain V (rule F V) D \<and> i < length (chain D) \<and> r \<in> set (requests (chain D ! i))
     \<and> backed D V r F Q E c h (says F Q oc) \<longrightarrow> (\<forall>V' \<in> in_lane F. steady_in F V' \<longrightarrow> lasting F V' Q (says F Q oc)))"

lemma anchored_one_face: "anchored_for F Q \<Longrightarrow> one_face F Q"
  unfolding one_face_def using backed_evident evident_lasting by blast

text \<open>A later arbiter that is safe and live certifies an outcome that stands at all earlier ones, if there is one. The earlier ones may be unsafe.\<close>

lemma endorses:
  assumes wf: "wf_founding F" and fr: "fresh F" and R: "R \<in> set (tl (arbs F))" "safe_for F R" "live_for F R"
    and st0: "\<forall>Q \<in> before F R. stands F Q oc0"
  shows "\<exists>oc. evident F R (says F R oc) \<and> (oc = Com \<longrightarrow> all_provable F) \<and> (oc = oc0 \<or> (\<forall>Q \<in> before F R. \<exists>D i r E c h. on_chain R (rule F R) D
     \<and> i < length (chain D) \<and> r \<in> set (requests (chain D ! i)) \<and> backed D R r F Q E c h (says F Q oc)))"
proof (rule ccontr)
  assume n: "\<not> ?thesis"
  have Ra: "R \<in> set (arbs F)" using R(1) by (cases "arbs F") auto
  have RL: "R \<in> in_lane F" using Ra unfolding in_lane_def by simp
  have st: "steady_in F R" and tr: "true_of R (rule F R) (anchor F R)" using R(2) unfolding safe_for_iff anchored_for_def by blast+
  have nh: "R \<noteq> hd (arbs F)" using wf R(1) unfolding wf_founding_def by (cases "arbs F") auto
  have h1: "hd (arbs F) \<in> before F R" using nh wf unfolding wf_founding_def by (cases "arbs F") auto
  have pr: "oc0 = Com \<Longrightarrow> all_provable F" using st0 h1 unfolding stands_def by blast
  then have n0: "\<not> evident F R (says F R oc0)" using n by blast
  obtain D where D: "on_chain R (rule F R) D" using R(3) unfolding live_for_def by blast
  have "enabled F R D' (says F R oc0)" if D': "on_chain R (rule F R) D'" "prefix (chain D) (chain D')" for D'
  proof -
    let ?s = "state D'"
    have none: "endorsed ?s F = None"
    proof (rule ccontr)
      assume "endorsed ?s F \<noteq> None"
      then obtain oc where "endorsed ?s F = Some oc" by blast
      then obtain k r where kr: "(k, r) \<in> set (trace 0 (chain D'))" "emits r = Some (Endorsed F oc)"
        using endorsed_origin[OF on_chain_seq[OF D'(1)]] first_undecided(2) by fastforce
      have "mach.holds_at D' k (carries (says F R oc))" using trace_holds[OF kr] nh unfolding says_def by simp
      from chain_evident[OF fr RL tr D'(1) this says_step] have ev: "evident F R (says F R oc)" .
      have in_D: "k < length (chain D')" "r \<in> set (requests (chain D' ! k))" using kr(1) in_trace[of k r 0 "chain D'"] by auto
      obtain l s s' l' where e: "trace 0 (chain D') = l @ (k, r) # l'" "rseq R (genesis R) l s" "exec R k s r = Some s'"
        using on_chain_exec[OF D'(1) in_D] .
      obtain \<Psi> \<Theta> where rr: "r = Endorse F oc \<Psi> \<Theta>" using kr(2) by (cases r) auto
      have x: "\<forall>Q \<in> before F R. shown s F Q (says F Q oc) (\<Psi> Q)" "oc = Com \<longrightarrow> (\<forall>J \<in> set (parts F). cited F J (Confirmed F) (\<Theta> J))"
        using e(3) unfolding rr by (auto split: if_split_asm)
      have b: "\<exists>E c h. backed D' R r F Q E c h (says F Q oc)" if Q: "Q \<in> before F R" for Q
      proof (rule shown_backed[OF e(1,2)])
        show "shown s F Q (says F Q oc) (\<Psi> Q)" using x(1) Q by blast
        show "(Q, rule F Q, E, c) \<in> uses R r" if "\<Psi> Q = By_Cert E c h" for E c h using certsI[where \<Phi> = \<Psi> and F = F, OF Q that] unfolding rr by simp
      qed
      have "all_provable F" if c: "oc = Com"
      proof -
        obtain t where t: "\<forall>(Y, \<kappa>, E, c) \<in> uses R r \<union> cites R r. inst.exists_at Y t c" using chain_certs_exist[OF D'(1)] in_D by blast
        have "provable F J (\<Theta> J)" if J: "J \<in> set (parts F)" for J
        proof -
          have "dossier_certs F J (\<Theta> J) \<subseteq> cites R r" using c J unfolding rr by auto
          then show ?thesis using x(2) c J t unfolding provable_def by blast
        qed
        then show ?thesis unfolding all_provable_def by blast
      qed
      then show False using n ev b D'(1) in_D by blast
    qed
    have "\<forall>Q \<in> before F R. lasting F R Q (says F Q oc0)" using st0 RL st unfolding stands_def by blast
    from lasting_receipts[OF finite_set D'(1) this] obtain s' \<Psi> where s': "catches_up F R ?s s'"
      and P: "\<And>Q. Q \<in> before F R \<Longrightarrow> ok F s' Q (says F Q oc0) (\<Psi> Q)" by blast
    have "\<exists>\<Theta>. oc0 = Com \<longrightarrow> (\<forall>J \<in> set (parts F). provable F J (\<Theta> J))"
      using pr bchoice[of "set (parts F)" "provable F"] unfolding all_provable_def by blast
    then obtain \<Theta> where T: "oc0 = Com \<longrightarrow> (\<forall>J \<in> set (parts F). provable F J (\<Theta> J))" by blast
    have "endorsed s' F = None" using catches_up_records[OF s'] none by simp
    then have "\<forall>m. exec R m s' (Endorse F oc0 \<Psi> \<Theta>) \<noteq> None" using wf R(1) P T unfolding ok_def provable_def by simp
    moreover have "\<forall>(Y, \<kappa>, E, c) \<in> uses R (Endorse F oc0 \<Psi> \<Theta>). \<exists>t. inst.exists_at Y t c"
      using ok_certs[of "before F R" F s' "\<lambda>Q. says F Q oc0" \<Psi>, OF P] by (simp; blast)
    moreover have "\<forall>(Y, \<kappa>, E, c) \<in> cites R (Endorse F oc0 \<Psi> \<Theta>). \<exists>t. inst.exists_at Y t c"
      using T unfolding provable_def by (cases oc0) auto
    ultimately show ?thesis unfolding enabled_def using s' nh
      by (intro exI[of _ s'] exI[of _ "Endorse F oc0 \<Psi> \<Theta>"]) (simp add: says_def ball_Un)
  qed
  then show False using liveD[OF R(3) D says_step] n0 by blast
qed

lemma evident_stands:
  assumes "anchored_for F R" "evident F R (says F R oc)" "oc = Com \<Longrightarrow> all_provable F"
  shows "stands F R oc"
  using assms evident_lasting unfolding stands_def by blast

lemma next_endorses:
  assumes wf: "wf_founding F" and fr: "fresh F" and R: "R \<in> set (tl (arbs F))" "safe_for F R" "live_for F R"
    and b: "\<forall>Q \<in> before F R. safe_for F Q \<and> evident F Q (says F Q oc)"
  shows "evident F R (says F R oc)"
proof -
  let ?H = "hd (arbs F)"
  have Ra: "R \<in> set (arbs F)" using R(1) by (cases "arbs F") auto
  have RL: "R \<in> in_lane F" using Ra unfolding in_lane_def by simp
  have nh: "R \<noteq> ?H" using wf R(1) unfolding wf_founding_def by (cases "arbs F") auto
  have h1: "?H \<in> before F R" using nh wf unfolding wf_founding_def by (cases "arbs F") auto
  have a: "anchored_for F Q" if "Q \<in> before F R" for Q using b that unfolding safe_for_iff by blast
  have "stands F Q oc" if "Q \<in> before F R" for Q
    by (rule evident_stands[OF a[OF that]]) (use b that commit_provable[OF refl] h1 in auto)
  then obtain oc' where o: "evident F R (says F R oc')" "oc' = oc \<or> (\<forall>Q \<in> before F R. \<exists>D i r E c h. on_chain R (rule F R) D
     \<and> i < length (chain D) \<and> r \<in> set (requests (chain D ! i)) \<and> backed D R r F Q E c h (says F Q oc'))" using endorses[OF wf fr R, of oc] by blast
  have "steady_in F R" using R(2) unfolding safe_for_iff by blast
  then have "oc' = oc \<or> evident F ?H (says F ?H oc')" using o(2) h1 backed_evident[OF a[OF h1] RL] by blast
  then show ?thesis using o(1) b h1 one_outcome by blast
qed

lemma all_arbiters:
  assumes wf: "wf_founding F" and fr: "fresh F" and R: "\<forall>R \<in> set (arbs F). safe_for F R \<and> live_for F R"
    and first: "evident F (hd (arbs F)) (says F (hd (arbs F)) oc)"
  shows "\<forall>R \<in> set (arbs F). evident F R (says F R oc)"
proof -
  obtain R1 As where A: "arbs F = R1 # As" using wf unfolding wf_founding_def by (cases "arbs F") auto
  have ds: "distinct (R1 # As)" using wf A unfolding wf_founding_def by simp
  have oc: "evident F R1 (says F R1 oc)" using first unfolding A by simp
  have "\<forall>R \<in> set (take n (arbs F)). evident F R (says F R oc)" for n
  proof (induction n)
    case (Suc n)
    show ?case
    proof (cases "n < length (arbs F)")
      case False then show ?thesis using Suc by simp
    next
      case True
      let ?R = "arbs F ! n"
      have tk: "take (Suc n) (arbs F) = take n (arbs F) @ [?R]" using True by (rule take_Suc_conv_app_nth)
      show ?thesis
      proof (cases n)
        case 0 then show ?thesis using oc A by simp
      next
        case (Suc m)
        have "?R \<in> set (tl (arbs F))" using True Suc unfolding A by simp
        moreover have "takeWhile (\<lambda>Q. Q \<noteq> ?R) (arbs F) = take n (arbs F)"
        proof -
          have "\<forall>i < n. arbs F ! i \<noteq> ?R" using ds True unfolding A by (metis less_trans nth_eq_iff_index_eq order_less_irrefl)
          then show ?thesis using True by (intro takeWhile_eq_take_P_nth) auto
        qed
        ultimately have "evident F ?R (says F ?R oc)"
          using next_endorses[OF wf fr, of ?R oc] R Suc.IH True set_take_subset[of n "arbs F"] nth_mem[OF True] by auto
        then show ?thesis using Suc.IH unfolding tk by simp
      qed
    qed
  qed simp
  from this[of "length (arbs F)"] show ?thesis by auto
qed

section \<open>The participant\<close>

lemma lock_persists:
  assumes D: "on_chain I \<kappa> D" and k: "mach.holds_at D k (carries (Locked F))"
    and n: "\<nexists>h oc. mach.holds_at D h (carries (In F oc)) \<or> mach.holds_at D h (carries (Exited F oc))"
  shows "lock (objects (state D) (obj F I)) = Some F"
proof -
  obtain r where r: "(k, r) \<in> set (trace 0 (chain D))" "emits r = Some (Locked F)" using holds_trace[OF k] by blast
  then have rr: "r = Lock F" by (cases r) auto
  obtain l1 l2 s1 s2 where s: "trace 0 (chain D) = l1 @ (k, r) # l2" "exec I k s1 r = Some s2" "rseq I s2 l2 (state D)"
    using rseq_split[OF on_chain_seq[OF D] r(1)] by blast
  have "lock (objects s2 (obj F I)) = Some F" using s(2) unfolding rr by (auto simp: Let_def split: if_split_asm)
  moreover have "\<forall>(h, r) \<in> set l2. \<forall>oc. emits r \<noteq> Some (In F oc) \<and> emits r \<noteq> Some (Exited F oc)"
  proof (intro ballI, clarify)
    fix h r' oc assume "(h, r') \<in> set l2"
    then have "(h, r') \<in> set (trace 0 (chain D))" using s(1) by simp
    then show "emits r' \<noteq> Some (In F oc) \<and> emits r' \<noteq> Some (Exited F oc)" using trace_holds n by blast
  qed
  ultimately show ?thesis by (rule stays_locked[OF s(3)])
qed

lemma confirmation_persists:
  assumes D: "on_chain I \<kappa> D" and k: "mach.holds_at D k (carries (Confirmed F))"
    and n: "\<nexists>h oc. mach.holds_at D h (carries (In F oc)) \<or> mach.holds_at D h (carries (Exited F oc))"
  shows "confirmed_for I F (state D)"
proof -
  obtain r where r: "(k, r) \<in> set (trace 0 (chain D))" "emits r = Some (Confirmed F)" using holds_trace[OF k] by blast
  then obtain \<Lambda> where rr: "r = Confirm F \<Lambda>" by (cases r) auto
  obtain l1 l2 s1 s2 where s: "trace 0 (chain D) = l1 @ (k, r) # l2" "exec I k s1 r = Some s2" "rseq I s2 l2 (state D)"
    using rseq_split[OF on_chain_seq[OF D] r(1)] by blast
  have "confirmed_for I F s2" using s(2) unfolding rr by (auto simp: Let_def split: if_split_asm)
  from confirmed_stays[OF s(3) this] show ?thesis
  proof
    assume "\<exists>(h, r) \<in> set l2. \<exists>oc. emits r = Some (In F oc) \<or> emits r = Some (Exited F oc)"
    then obtain h r' oc where a: "(h, r') \<in> set l2" "emits r' = Some (In F oc) \<or> emits r' = Some (Exited F oc)" by blast
    then have "(h, r') \<in> set (trace 0 (chain D))" using s(1) by simp
    then show ?thesis using trace_holds a(2) n by blast
  qed
qed

text \<open>A commit of a safe first arbiter shows that every participant with a true anchor and (S2) has confirmed on its own chain.\<close>

lemma commit_shows_confirmations:
  assumes R: "R = hd (arbs F)" "arbs F \<noteq> []" "steady_in F R" and c: "evident F R (says F R Com)" and I: "I \<in> set (parts F)" "anchored_for F I"
  shows "\<exists>D k. on_chain I (rule F I) D \<and> mach.holds_at D k (carries (Confirmed F))"
proof -
  obtain D i r E c k where b: "on_chain R (rule F R) D" "i < length (chain D)" "r \<in> set (requests (chain D ! i))" "backed D R r F I E c k (Confirmed F)"
    using commit_backed[OF R(1) c I(1)] by blast
  have "R \<in> in_lane F" using R(1,2) unfolding in_lane_def by simp
  from proposition_22b_accepted[OF I(2) this R(3) b] show ?thesis by blast
qed

text \<open>\<open>I\<close> can apply the outcome that all arbiters certified. For a commit it needs its own confirmation, which is on its chain, and nothing of another participant.\<close>

lemma apply_enabled:
  assumes ne: "\<not> may_exit F" and I: "steady_in F I" "I \<in> set (parts F)" "on_chain I (rule F I) D"
    and lk: "lock (objects (state D) (obj F I)) = Some F" and cf: "oc = Com \<Longrightarrow> confirmed_for I F (state D)"
    and R: "\<forall>R \<in> set (arbs F). lasting F I R (says F R oc)"
  shows "enabled F I D (In F oc)"
proof -
  note ver = locked_version(1)[OF I(3) lk] and wf = locked_version(3)[OF I(3) lk]
  have IL: "I \<in> in_lane F" using I(2) unfolding in_lane_def by simp
  have "unfrozen I F (genesis I)" using first_free unfolding unfrozen_def by simp
  then have u: "unfrozen I F (state D)" using unfrozen_rseq[OF on_chain_seq[OF I(3)] ne] by blast
  from lasting_receipts[OF finite_set I(3) R] obtain s' \<Phi> where s': "catches_up F I (state D) s'"
    and P: "\<And>R. R \<in> set (arbs F) \<Longrightarrow> ok F s' R (says F R oc) (\<Phi> R)" by blast
  have o: "objects s' = objects (state D)" "refused s' = refused (state D)" using catches_up_effect[OF s'] by blast+
  have "final s' F oc \<Phi>" using P unfolding final_def ok_def by blast
  then have "\<forall>m. exec I m s' (Apply F oc \<Phi>) \<noteq> None" using wf I(2) lk ver cf o u unfolding unfrozen_def by (simp add: Let_def)
  moreover have "\<forall>(Y, \<kappa>, E, c) \<in> uses I (Apply F oc \<Phi>) \<union> cites I (Apply F oc \<Phi>). \<exists>t. inst.exists_at Y t c"
    using ok_certs[of "set (arbs F)" F s' "\<lambda>R. says F R oc" \<Phi>, OF P] by (simp; blast)
  ultimately show ?thesis unfolding enabled_def using s' by (intro exI[of _ s'] exI[of _ "Apply F oc \<Phi>"]) simp
qed

section \<open>Termination\<close>

text \<open>If an outcome of all arbiters lasts and, for a commit, \<open>I\<close> has confirmed, then \<open>I\<close> applies it unless it applies the other one. The arbiters may be unsafe.\<close>

lemma applies_lasting:
  assumes ne: "\<not> may_exit F" and fr: "fresh F" and L: "\<forall>R \<in> set (arbs F). lasting F I R (says F R oc)"
    and cf: "oc = Com \<Longrightarrow> \<exists>D k. on_chain I (rule F I) D \<and> mach.holds_at D k (carries (Confirmed F))"
    and I: "I \<in> set (parts F)" "safe_for F I" "live_for F I" "on_chain I (rule F I) D1" "mach.holds_at D1 k (carries (Locked F))"
  shows "evident F I (In F oc) \<or> (\<exists>D h oc'. on_chain I (rule F I) D \<and> mach.holds_at D h (carries (In F oc')))"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then have n: "\<not> evident F I (In F oc)" and no1: "\<And>D h oc'. on_chain I (rule F I) D \<Longrightarrow> \<not> mach.holds_at D h (carries (In F oc'))" by blast+
  have si: "steady_in F I" using I(2) unfolding safe_for_iff by blast
  have "\<exists>D. on_chain I (rule F I) D \<and> prefix (chain D1) (chain D) \<and> (oc = Com \<longrightarrow> (\<exists>j. mach.holds_at D j (carries (Confirmed F))))"
  proof (cases oc)
    case Fail then show ?thesis using I(4) by (intro exI[of _ D1]) simp
  next
    case Com
    from cf[OF this] obtain Dc j where c: "on_chain I (rule F I) Dc" "mach.holds_at Dc j (carries (Confirmed F))" by blast
    from proposition_22a(3)[OF I(4) c(1)] show ?thesis
    proof
      assume "prefix (chain D1) (chain Dc)" then show ?thesis using c by blast
    next
      assume "prefix (chain Dc) (chain D1)" then show ?thesis using holds_prefix[OF c(2)] I(4) by blast
    qed
  qed
  then obtain D where D: "on_chain I (rule F I) D" "prefix (chain D1) (chain D)" "oc = Com \<longrightarrow> (\<exists>j. mach.holds_at D j (carries (Confirmed F)))" by blast
  have "enabled F I D' (In F oc)" if D': "on_chain I (rule F I) D'" "prefix (chain D) (chain D')" for D'
  proof -
    have no: "\<not> (mach.holds_at D' h (carries (In F oc')) \<or> mach.holds_at D' h (carries (Exited F oc')))" for h oc'
    proof
      assume a: "mach.holds_at D' h (carries (In F oc')) \<or> mach.holds_at D' h (carries (Exited F oc'))"
      moreover have "\<not> mach.holds_at D' h (carries (Exited F oc'))"
      proof
        assume "mach.holds_at D' h (carries (Exited F oc'))"
        then obtain r where r: "r \<in> set (requests (chain D' ! h))" "h < length (chain D')" "emits r = Some (Exited F oc')"
          unfolding mach.holds_at_def carries_def by blast
        from on_chain_exec[OF D'(1) r(2,1)] obtain s s' where "exec I h s r = Some s'" by blast
        then have "exec I h s r = Some s'" "emits r = Some (Exited F oc')" using r(3) by blast+
        then show False using ne by (cases r) (auto simp: Let_def split: if_split_asm)
      qed
      ultimately show False using no1[OF D'(1)] by blast
    qed
    have "prefix (chain D1) (chain D')" using D(2) D'(2) by (rule prefix_order.trans)
    from lock_persists[OF D'(1) holds_prefix[OF I(5) this]] no have lk: "lock (objects (state D') (obj F I)) = Some F" by blast
    have cf': "confirmed_for I F (state D')" if "oc = Com"
      using D(3) that confirmation_persists[OF D'(1)] holds_prefix[OF _ D'(2)] no by blast
    show ?thesis by (rule apply_enabled[OF ne si I(1) D'(1) lk cf' L])
  qed
  then show False using liveD[OF I(3) D(1) steps_of.intros(3)] n by blast
qed

lemma applies_the_decision:
  assumes ne: "\<not> may_exit F" and wf: "wf_founding F" and fr: "fresh F"
    and R: "\<forall>R \<in> set (arbs F). safe_for F R \<and> live_for F R"
    and first: "evident F (hd (arbs F)) (says F (hd (arbs F)) oc)"
    and I: "I \<in> set (parts F)" "safe_for F I" "live_for F I" "on_chain I (rule F I) D1" "mach.holds_at D1 k (carries (Locked F))"
  shows "(\<forall>R \<in> set (arbs F). evident F R (says F R oc)) \<and> evident F I (In F oc)"
proof -
  have oc: "\<forall>R \<in> set (arbs F). evident F R (says F R oc)" using all_arbiters[OF wf fr R first] .
  have IL: "I \<in> in_lane F" using I(1) unfolding in_lane_def by simp
  have si: "steady_in F I" "anchored_for F I" "true_of I (rule F I) (anchor F I)" using I(2) unfolding safe_for_iff anchored_for_def by blast+
  let ?H = "hd (arbs F)"
  have A: "arbs F \<noteq> []" "?H \<in> set (arbs F)" using wf unfolding wf_founding_def by auto
  have sh: "steady_in F ?H" "anchored_for F ?H" using R A(2) unfolding safe_for_iff by blast+
  have L: "\<forall>R \<in> set (arbs F). lasting F I R (says F R oc)" using R oc evident_lasting[OF _ _ IL si(1)] unfolding safe_for_iff by blast
  have cf: "\<exists>D k. on_chain I (rule F I) D \<and> mach.holds_at D k (carries (Confirmed F))" if "oc = Com"
    using commit_shows_confirmations[OF refl A(1) sh(1) _ I(1) si(2)] first that by blast
  have "evident F I (In F oc) \<or> (\<exists>D h oc'. on_chain I (rule F I) D \<and> mach.holds_at D h (carries (In F oc')))"
    by (rule applies_lasting[OF ne fr L _ I]) (rule cf)
  then have "evident F I (In F oc)"
  proof (elim disjE exE conjE)
    fix D' h oc' assume a: "on_chain I (rule F I) D'" "mach.holds_at D' h (carries (In F oc'))"
    obtain r where r: "r \<in> set (requests (chain D' ! h))" "h < length (chain D')" "rests_on_final D' I r F oc'"
      using application_rests_final[OF ne a(1) disjI1[OF a(2)]] by blast
    then obtain E c j where "backed D' I r F ?H E c j (says F ?H oc')" using A(2) unfolding rests_on_final_def by blast
    from backed_evident[OF sh(2) IL si(1) a(1) r(2,1) this] have "oc' = oc" using one_outcome first by blast
    then show ?thesis using chain_evident[OF fr IL si(3) a(1) _ steps_of.intros(3)] a(2) by blast
  qed
  then show ?thesis using oc by blast
qed

text \<open>Every arbiter is safe and live, and the first one reaches the deadline. \<open>I\<close> is safe and live and has locked. Then all arbiters certify one outcome and \<open>I\<close> applies it.
  Nothing is said about any other participant: it may be dead, unsafe, have a false anchor in \<open>F\<close>, or fork at a handover.\<close>

theorem termination_whatever_others_do:
  assumes ne: "\<not> may_exit F" and wf: "wf_founding F" and fr: "fresh F"
    and R: "\<forall>R \<in> set (arbs F). safe_for F R \<and> live_for F R"
    and d: "on_chain (hd (arbs F)) (rule F (hd (arbs F))) D0" "deadline F \<le> length (chain D0)"
    and I: "I \<in> set (parts F)" "safe_for F I" "live_for F I" "on_chain I (rule F I) D1" "mach.holds_at D1 k (carries (Locked F))"
  shows "\<exists>oc. (\<forall>R \<in> set (arbs F). evident F R (says F R oc)) \<and> evident F I (In F oc)"
proof -
  have "hd (arbs F) \<in> set (arbs F)" using wf unfolding wf_founding_def by simp
  then obtain oc where "evident F (hd (arbs F)) (says F (hd (arbs F)) oc)" using first_decides[OF wf fr refl _ _ d] R by blast
  from applies_the_decision[OF ne wf fr R this I] show ?thesis by blast
qed

text \<open>Joint custody. Two instances that hold one object are two participants of the record: a lock or a confirmation of the object counts only with the receipts of both, which is what
  \<open>all_locked\<close> and \<open>all_confirmed\<close> ask of any two participants. So all custodians that are safe and live and have locked apply one outcome, and one of them does so whatever the other does.\<close>

corollary one_outcome_for_all_custodians:
  assumes "\<not> may_exit F" "wf_founding F" "fresh F" "\<forall>R \<in> set (arbs F). safe_for F R \<and> live_for F R"
    and "on_chain (hd (arbs F)) (rule F (hd (arbs F))) D0" "deadline F \<le> length (chain D0)"
  shows "\<exists>oc. \<forall>I \<in> set (parts F). safe_for F I \<and> live_for F I \<and> (\<exists>D k. on_chain I (rule F I) D \<and> mach.holds_at D k (carries (Locked F))) \<longrightarrow> evident F I (In F oc)"
proof -
  have "hd (arbs F) \<in> set (arbs F)" using assms(2) unfolding wf_founding_def by simp
  then obtain oc where "evident F (hd (arbs F)) (says F (hd (arbs F)) oc)" using first_decides[OF assms(2,3) refl _ _ assms(5,6)] assms(4) by blast
  then show ?thesis using applies_the_decision[OF assms(1-4)] by blast
qed

section \<open>Arbiters that need not be safe\<close>

text \<open>\<open>R\<close> answers: if some outcome stands at every arbiter before it, one that does so stands at \<open>R\<close> too. An unsafe arbiter may in addition certify anything, also a commit without
  confirmations or both outcomes. What \<open>stands\<close> excludes is that it shows two correct instances different chains at a handover, and stays silent.\<close>

definition answers :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> bool" where
  "answers F R \<longleftrightarrow> (\<exists>oc. \<forall>Q \<in> before F R. stands F Q oc) \<longrightarrow> (\<exists>oc. (\<forall>Q \<in> before F R. stands F Q oc) \<and> stands F R oc)"

text \<open>A safe and live arbiter answers.\<close>

theorem safe_first_answers:
  assumes "wf_founding F" "fresh F" and R: "R = hd (arbs F)" "safe_for F R" "live_for F R"
    and D: "on_chain R (rule F R) D" "deadline F \<le> length (chain D)"
  shows "answers F R"
proof -
  obtain oc where oc: "evident F R (says F R oc)" using first_decides[OF assms] by blast
  have "anchored_for F R" using R(2) unfolding safe_for_iff by blast
  from evident_stands[OF this oc] have "stands F R oc" using commit_provable[OF R(1)] oc by blast
  moreover have e: "before F R = {}" using R(1) by (cases "arbs F") auto
  ultimately show ?thesis unfolding answers_def e by auto
qed

theorem safe_later_answers:
  assumes "wf_founding F" "fresh F" and R: "R \<in> set (tl (arbs F))" "safe_for F R" "live_for F R" and face: "\<forall>Q \<in> before F R. one_face F Q"
  shows "answers F R"
  unfolding answers_def
proof
  assume "\<exists>oc. \<forall>Q \<in> before F R. stands F Q oc"
  then obtain oc0 where 0: "\<forall>Q \<in> before F R. stands F Q oc0" by blast
  obtain oc where oc: "evident F R (says F R oc)" "oc = Com \<longrightarrow> all_provable F" "oc = oc0 \<or> (\<forall>Q \<in> before F R. \<exists>D i r E c h. on_chain R (rule F R) D
     \<and> i < length (chain D) \<and> r \<in> set (requests (chain D ! i)) \<and> backed D R r F Q E c h (says F Q oc))" using endorses[OF assms(1-5) 0] by blast
  have RL: "R \<in> in_lane F" using R(1) unfolding in_lane_def by (cases "arbs F") auto
  have s: "steady_in F R" "anchored_for F R" using R(2) unfolding safe_for_iff by blast+
  have "stands F Q oc" if Q: "Q \<in> before F R" for Q
    using oc(3)
  proof
    assume "oc = oc0" then show ?thesis using 0 Q by blast
  next
    assume "\<forall>Q \<in> before F R. \<exists>D i r E c h. on_chain R (rule F R) D \<and> i < length (chain D) \<and> r \<in> set (requests (chain D ! i)) \<and> backed D R r F Q E c h (says F Q oc)"
    then obtain D i r E c h where "on_chain R (rule F R) D" "i < length (chain D)" "r \<in> set (requests (chain D ! i))" "backed D R r F Q E c h (says F Q oc)"
      using Q by blast
    then have "\<forall>V' \<in> in_lane F. steady_in F V' \<longrightarrow> lasting F V' Q (says F Q oc)" using face Q RL s(1) unfolding one_face_def by blast
    then show ?thesis using oc(2) unfolding stands_def by blast
  qed
  moreover have "stands F R oc" using evident_stands[OF s(2) oc(1)] oc(2) by blast
  ultimately show "\<exists>oc. (\<forall>Q \<in> before F R. stands F Q oc) \<and> stands F R oc" by blast
qed

lemma one_stands:
  assumes wf: "wf_founding F" and A: "\<forall>R \<in> set (arbs F). answers F R"
  shows "\<exists>oc. \<forall>R \<in> set (arbs F). stands F R oc"
proof -
  have ds: "distinct (arbs F)" using wf unfolding wf_founding_def by simp
  have "\<exists>oc. \<forall>R \<in> set (take n (arbs F)). stands F R oc" for n
  proof (induction n)
    case (Suc n)
    show ?case
    proof (cases "n < length (arbs F)")
      case False then show ?thesis using Suc by simp
    next
      case True
      let ?R = "arbs F ! n"
      have "\<forall>i < n. arbs F ! i \<noteq> ?R" using ds True by (metis less_trans nth_eq_iff_index_eq order_less_irrefl)
      then have t: "takeWhile (\<lambda>Q. Q \<noteq> ?R) (arbs F) = take n (arbs F)" using True by (intro takeWhile_eq_take_P_nth) auto
      have "answers F ?R" using A True by simp
      then obtain oc where "\<forall>Q \<in> set (take n (arbs F)). stands F Q oc" "stands F ?R oc" using Suc.IH unfolding answers_def t by blast
      then show ?thesis unfolding take_Suc_conv_app_nth[OF True] by auto
    qed
  qed simp
  from this[of "length (arbs F)"] show ?thesis by simp
qed

text \<open>All arbiters answer, safe or not. \<open>I\<close> is safe and live and has locked, and nobody has forged a confirmation of \<open>I\<close> itself. Then \<open>I\<close> applies an outcome. Nothing is said about
  another participant.\<close>

theorem termination_if_arbiters_answer:
  assumes ne: "\<not> may_exit F" and wf: "wf_founding F" and fr: "fresh F" and A: "\<forall>R \<in> set (arbs F). answers F R"
    and I: "I \<in> set (parts F)" "safe_for F I" "live_for F I" "on_chain I (rule F I) D1" "mach.holds_at D1 k (carries (Locked F))"
    and own: "\<And>\<delta>. provable F I \<delta> \<Longrightarrow> \<exists>D k. on_chain I (rule F I) D \<and> mach.holds_at D k (carries (Confirmed F))"
  shows "\<exists>oc. evident F I (In F oc)"
proof -
  obtain oc where oc: "\<forall>R \<in> set (arbs F). stands F R oc" using one_stands[OF wf A] by blast
  have IL: "I \<in> in_lane F" using I(1) unfolding in_lane_def by simp
  have si: "steady_in F I" "true_of I (rule F I) (anchor F I)" using I(2) unfolding safe_for_iff anchored_for_def by blast+
  have L: "\<forall>R \<in> set (arbs F). lasting F I R (says F R oc)" using oc IL si(1) unfolding stands_def by blast
  have "hd (arbs F) \<in> set (arbs F)" using wf unfolding wf_founding_def by simp
  then have cf: "\<exists>D k. on_chain I (rule F I) D \<and> mach.holds_at D k (carries (Confirmed F))" if "oc = Com"
    using oc that I(1) own unfolding stands_def all_provable_def by blast
  have "evident F I (In F oc) \<or> (\<exists>D h oc'. on_chain I (rule F I) D \<and> mach.holds_at D h (carries (In F oc')))"
    by (rule applies_lasting[OF ne fr L _ I]) (rule cf)
  then show ?thesis
  proof (elim disjE exE conjE)
    fix D h oc' assume a: "on_chain I (rule F I) D" "mach.holds_at D h (carries (In F oc'))"
    show ?thesis using chain_evident[OF fr IL si(2) a(1) a(2) steps_of.intros(3)] by blast
  qed blast
qed

section \<open>Non-triviality\<close>

text \<open>Once the lock receipts exist, a participant that holds its lock can confirm. Once the confirmations exist, the first arbiter can commit below the deadline.\<close>

lemma receipts_together:
  assumes V: "V \<in> in_lane F" "steady_in F V" "on_chain V (rule F V) D" and J: "\<forall>J \<in> set (parts F). anchored_for F J \<and> evident F J st"
  shows "\<exists>s' \<Lambda>. catches_up F V (state D) s' \<and> (\<forall>J \<in> set (parts F). shown s' F J st (\<Lambda> J)) \<and> (\<forall>(Y, \<kappa>, E, c) \<in> certs F (set (parts F)) \<Lambda>. \<exists>t. inst.exists_at Y t c)"
proof -
  have kn: "anchored_for F X \<and> knows_true F X (state D)" if "X \<in> set (parts F)" for X
    using on_chain_knows[OF _ V] J that by blast
  let ?S = "(\<lambda>J. (J, st)) ` set (parts F)"
  have "\<exists>s'. catches_up F V (state D) s' \<and> (\<forall>(X, st) \<in> ?S. \<exists>\<rho>. shown s' F X st \<rho> \<and> (\<forall>E c h. \<rho> = By_Cert E c h \<longrightarrow> (\<exists>t. inst.exists_at X t c)))"
    by (rule all_can_be_shown) (use J kn in auto)
  then obtain s' where s': "catches_up F V (state D) s'"
    "\<forall>J \<in> set (parts F). \<exists>\<rho>. shown s' F J st \<rho> \<and> (\<forall>E c h. \<rho> = By_Cert E c h \<longrightarrow> (\<exists>t. inst.exists_at J t c))" by auto
  from bchoice[OF s'(2)] obtain \<Lambda> where L: "\<forall>J \<in> set (parts F). shown s' F J st (\<Lambda> J) \<and> (\<forall>E c h. \<Lambda> J = By_Cert E c h \<longrightarrow> (\<exists>t. inst.exists_at J t c))" by (rule exE)
  then have "\<forall>(Y, \<kappa>, E, c) \<in> certs F (set (parts F)) \<Lambda>. \<exists>t. inst.exists_at Y t c" using certs_exist[of "set (parts F)" \<Lambda>] by blast
  then show ?thesis using s'(1) L by blast
qed

theorem confirm_enabled:
  assumes I: "steady_in F I" "on_chain I (rule F I) D" "lock (objects (state D) (obj F I)) = Some F"
    and J: "\<forall>J \<in> set (parts F). anchored_for F J \<and> evident F J (Locked F)"
  shows "enabled F I D (Confirmed F)"
proof -
  note l = locked_version[OF I(2,3)]
  have IL: "I \<in> in_lane F" using l(2) unfolding in_lane_def by simp
  obtain s' \<Lambda> where s': "catches_up F I (state D) s'" "\<forall>J \<in> set (parts F). shown s' F J (Locked F) (\<Lambda> J)"
    "\<forall>(Y, \<kappa>, E, c) \<in> certs F (set (parts F)) \<Lambda>. \<exists>t. inst.exists_at Y t c" using receipts_together[OF IL I(1,2) J] by blast
  have "objects s' = objects (state D)" using catches_up_effect[OF s'(1)] by blast
  then have "\<forall>n. exec I n s' (Confirm F \<Lambda>) \<noteq> None" using l I(3) s'(2) unfolding all_locked_def by (simp add: Let_def all_locked_def)
  then show ?thesis unfolding enabled_def using s'(1,3) by (intro exI[of _ s'] exI[of _ "Confirm F \<Lambda>"]) simp
qed

theorem commit_enabled:
  assumes wf: "wf_founding F" and R: "R = hd (arbs F)" "steady_in F R" "on_chain R (rule F R) D" "F \<notin> committed (state D)"
    and J: "\<forall>J \<in> set (parts F). anchored_for F J \<and> evident F J (Confirmed F)"
  shows "\<exists>s' \<Gamma>. catches_up F R (state D) s' \<and> (\<forall>n < deadline F. exec R n s' (Commit F \<Gamma>) \<noteq> None) \<and> (\<forall>(Y, \<kappa>, E, c) \<in> uses R (Commit F \<Gamma>). \<exists>t. inst.exists_at Y t c)"
proof -
  have RL: "R \<in> in_lane F" using wf R(1) unfolding wf_founding_def in_lane_def by simp
  obtain s' \<Gamma> where s': "catches_up F R (state D) s'" "\<forall>J \<in> set (parts F). shown s' F J (Confirmed F) (\<Gamma> J)"
    "\<forall>(Y, \<kappa>, E, c) \<in> certs F (set (parts F)) \<Gamma>. \<exists>t. inst.exists_at Y t c" using receipts_together[OF RL R(2,3) J] by blast
  have "F \<notin> committed s'" using catches_up_records[OF s'(1)] R(4) by simp
  then have "\<forall>n < deadline F. exec R n s' (Commit F \<Gamma>) \<noteq> None" using wf R(1) s'(2) by (simp add: all_confirmed_def)
  then show ?thesis using s'(1,3) by (intro exI[of _ s'] exI[of _ \<Gamma>]) simp
qed

lemma lock_origin_seq:
  "\<lbrakk>rseq I s l s'; lock (objects s' (obj F I)) = Some F\<rbrakk> \<Longrightarrow> lock (objects s (obj F I)) = Some F \<or> (\<exists>(h, r) \<in> set l. emits r = Some (Locked F))"
proof (induction rule: rseq.induct)
  case (rseq_cons h s r s1 l s2)
  have "lock (objects s1 (obj F I)) = Some F \<Longrightarrow> lock (objects s (obj F I)) = Some F \<or> emits r = Some (Locked F)"
    using exec_object[OF rseq_cons.hyps(1), of "obj F I"] by (elim disjE exE conjE) simp_all
  then show ?case using rseq_cons.IH[OF rseq_cons.prems] by auto
qed simp

lemma confirmed_has_lock:
  assumes D: "on_chain I \<kappa> D" "mach.holds_at D k (carries (Confirmed F))"
  shows "\<exists>j. mach.holds_at D j (carries (Locked F))"
proof -
  obtain r where r: "(k, r) \<in> set (trace 0 (chain D))" "emits r = Some (Confirmed F)" using holds_trace[OF D(2)] by blast
  then obtain \<Lambda> where rr: "r = Confirm F \<Lambda>" by (cases r) auto
  obtain l1 l2 s1 s2 where s: "trace 0 (chain D) = l1 @ (k, r) # l2" "rseq I (genesis I) l1 s1" "exec I k s1 r = Some s2"
    using rseq_split[OF on_chain_seq[OF D(1)] r(1)] by blast
  have "lock (objects s1 (obj F I)) = Some F" using s(3) unfolding rr by (auto simp: Let_def split: if_split_asm)
  from lock_origin_seq[OF s(2) this] first_free obtain h r' where a: "(h, r') \<in> set l1" "emits r' = Some (Locked F)" by auto
  then have "(h, r') \<in> set (trace 0 (chain D))" using s(1) by simp
  from trace_holds[OF this a(2)] show ?thesis by blast
qed

text \<open>Every instance is safe and live, and the first arbiter has ordered the commit. Then every participant applies it.\<close>

theorem non_triviality:
  assumes ne: "\<not> may_exit F" and wf: "wf_founding F" and fr: "fresh F" and all: "\<forall>X \<in> in_lane F. safe_for F X \<and> live_for F X"
    and c: "evident F (hd (arbs F)) (Decided F Com)"
  shows "\<forall>I \<in> set (parts F). evident F I (In F Com)"
proof
  fix I assume I: "I \<in> set (parts F)"
  let ?H = "hd (arbs F)"
  have A: "arbs F \<noteq> []" "?H \<in> set (arbs F)" using wf unfolding wf_founding_def by auto
  have R: "\<forall>R \<in> set (arbs F). safe_for F R \<and> live_for F R" using all unfolding in_lane_def by blast
  have sI: "safe_for F I" "live_for F I" using all I unfolding in_lane_def by blast+
  have c': "evident F ?H (says F ?H Com)" using c unfolding says_def by simp
  have "steady_in F ?H" "anchored_for F I" using R A(2) sI unfolding safe_for_iff by blast+
  from commit_shows_confirmations[OF refl A(1) this(1) c' I this(2)] obtain D k where D: "on_chain I (rule F I) D" "mach.holds_at D k (carries (Confirmed F))" by blast
  from confirmed_has_lock[OF this] obtain j where "mach.holds_at D j (carries (Locked F))" by blast
  from applies_the_decision[OF ne wf fr R c' I sI D(1) this] show "evident F I (In F Com)" by blast
qed

end

end
