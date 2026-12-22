(* Lanes over many instances: safety across epochs (S1, S2), agreement (Theorem 3), participants as
   arbiters (Corollary 4), validity (Theorem 6) and evidence against every arbiter (Theorem 10(iii), Lemma 24). *)
theory Agreement
  imports Lane_Machine
begin

section \<open>The certificates that a request carries\<close>

definition certs :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x set \<Rightarrow> ('x \<Rightarrow> ('m, 'd) receipt)
    \<Rightarrow> ('x \<times> 'm rule \<times> ('m, 'd) entry \<times> ('m, 'd) cert) set" where
  "certs F B \<Phi> = {(X, rule F X, E, c) | X E c h. X \<in> B \<and> \<Phi> X = By_Cert E c h}"

text \<open>\<open>uses I r\<close>: the certificates on which the instance \<open>I\<close> relies when it executes \<open>r\<close>, each with the
  instance it is of, the rule and the entry under which it is counted.\<close>

fun uses :: "'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) request \<Rightarrow> ('x \<times> 'm rule \<times> ('m, 'd) entry \<times> ('m, 'd) cert) set" where
  "uses I (Apply F oc \<Phi> \<Lambda>) = certs F (set (arbs F)) \<Phi> \<union> (if oc = Com then certs F (set (parts F)) \<Lambda> else {})"
| "uses I (Commit F \<Lambda>) = certs F (set (parts F)) \<Lambda>"
| "uses I (Endorse F oc \<Psi> \<Lambda>) = certs F (set (takeWhile (\<lambda>R. R \<noteq> I) (arbs F))) \<Psi>
     \<union> (if oc = Com then certs F (set (parts F)) \<Lambda> else {})"
| "uses I (Exit F oc \<Omega> \<Phi> \<Lambda>) = certs F (set (parts F) - {I}) (snd \<circ> \<Omega>)
     \<union> (if \<forall>J \<in> set (parts F) - {I}. fst (\<Omega> J) = None then {}
        else certs F (set (arbs F)) \<Phi> \<union> (if oc = Com then certs F (set (parts F)) \<Lambda> else {}))"
| "uses I (Record X \<kappa> E c E') = {(X, \<kappa>, E, c)}"
| "uses I _ = {}"

lemma certsI: "\<lbrakk>X \<in> B; \<Phi> X = By_Cert E c h\<rbrakk> \<Longrightarrow> (X, rule F X, E, c) \<in> certs F B \<Phi>"
  unfolding certs_def by blast

lemma finite_certs: "finite B \<Longrightarrow> finite (certs F B \<Phi>)"
proof -
  assume "finite B"
  moreover have "certs F B \<Phi> \<subseteq> (\<lambda>X. case \<Phi> X of By_Cert E c h \<Rightarrow> (X, rule F X, E, c) | By_Path E h \<Rightarrow> undefined) ` B"
    unfolding certs_def by force
  ultimately show ?thesis using finite_surj by blast
qed

lemma finite_uses: "finite (uses I r)"
  by (cases r) (auto simp: finite_certs)

section \<open>Many instances\<close>

text \<open>Every instance runs the state machine of Lane_Machine from a first entry with the empty chain, no
  successor recorded and no object locked. An honest member signs a digest only after it has checked the
  certificates in the blocks of its epoch under that digest, so these certificates exist. Nothing else
  relates the instances.\<close>

locale lanes = lane_machine chain state
  for chain :: "'d \<Rightarrow> ('x, 'm, 'd, 'o, 'w) block list"
    and state :: "'d \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state" +
  fixes sent :: "'x \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'm \<Rightarrow> ('d \<times> 'd) list"
    and corrupt :: "'x \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'm set"
    and first :: "'x \<Rightarrow> ('m, 'd) entry"
  assumes sent_grows: "t \<le> t' \<Longrightarrow> set (sent X t e m) \<subseteq> set (sent X t' e m)"
    and corrupt_grows: "t \<le> t' \<Longrightarrow> corrupt X t e \<subseteq> corrupt X t' e"
    and honest_follows: "m \<notin> corrupt X t e \<Longrightarrow> machine.follows chain state (block_step X) named e (sent X t e m)"
    and honest_checks: "\<lbrakk>m \<notin> corrupt X t e; (H, D) \<in> set (sent X t e m); length (chain H) \<le> i; i < length (chain D);
        r \<in> set (requests (chain D ! i)); (Y, \<kappa>, E, c) \<in> uses X r\<rbrakk>
        \<Longrightarrow> \<forall>m' \<in> signers c. (chead c, cdig c) \<in> set (sent Y t (cepoch c) m')"
    and first_empty: "chain (start (first X)) = []"
    and first_records: "succs (state (start (first X))) Y \<kappa> E = None"
    and first_free: "lock (objects (state (start (first X))) x) = None"
begin

sublocale inst: instance_run chain state "block_step X" named "sent X" "corrupt X" for X
  using sent_grows corrupt_grows honest_follows by unfold_locales

subsection \<open>From one instance to its requests\<close>

lemma proper_valid_seq:
  "mach.proper_digest X e H D \<Longrightarrow> \<exists>bs. chain D = chain H @ bs \<and> mach.valid_seq X (length (chain H)) (state H) bs (state D)"
  unfolding mach.proper_digest_def mach.epoch_seq_def using mach.run_valid_seq by blast

abbreviation genesis :: "'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state" where
  "genesis X \<equiv> state (start (first X))"

lemma lawful_valid_seq: "inst.lawful X (first X) E \<Longrightarrow> mach.valid_seq X 0 (genesis X) (chain (start E)) (state (start E))"
proof (induction rule: inst.lawful.induct)
  case lawful_base then show ?case using first_empty mach.valid_nil by simp
next
  case (lawful_next E E')
  obtain bs where "chain (start E') = chain (start E) @ bs"
    "mach.valid_seq X (length (chain (start E))) (state (start E)) bs (state (start E'))"
    using proper_valid_seq[OF lawful_next.hyps(2)] by blast
  then show ?case using mach.valid_seq_append[OF lawful_next.IH] by simp
qed

lemma valid_chain_seq:
  assumes "inst.valid_chain X (first X) D"
  shows "mach.valid_seq X 0 (genesis X) (chain D) (state D)"
proof -
  obtain E where E: "inst.lawful X (first X) E" "mach.proper_digest X (epoch E) (start E) D"
    using assms unfolding inst.valid_chain_def by blast
  obtain bs where "chain D = chain (start E) @ bs" "mach.valid_seq X (length (chain (start E))) (state (start E)) bs (state D)"
    using proper_valid_seq[OF E(2)] by blast
  then show ?thesis using mach.valid_seq_append[OF lawful_valid_seq[OF E(1)]] by simp
qed

abbreviation true_of :: "'x \<Rightarrow> 'm rule \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool" where
  "true_of X \<kappa> \<equiv> inst.true_entry X \<kappa> (first X)"

text \<open>A digest of the one valid chain of \<open>X\<close>: it has a timely certificate.\<close>

definition on_chain :: "'x \<Rightarrow> 'm rule \<Rightarrow> 'd \<Rightarrow> bool" where
  "on_chain X \<kappa> D \<longleftrightarrow> (\<exists>E t c. true_of X \<kappa> E \<and> inst.timely X \<kappa> t E c \<and> cdig c = D)"

theorem proposition_22a:
  shows "\<lbrakk>true_of X \<kappa> E; true_of X \<kappa> E'; epoch E = epoch E'\<rbrakk> \<Longrightarrow> E = E'"
    and "on_chain X \<kappa> D \<Longrightarrow> inst.valid_chain X (first X) D"
    and "\<lbrakk>on_chain X \<kappa> D; on_chain X \<kappa> D'\<rbrakk> \<Longrightarrow> prefix (chain D) (chain D') \<or> prefix (chain D') (chain D)"
  using inst.one_true_entry inst.used_valid[OF inst.linked_timely] inst.one_chain_across[OF inst.linked_timely]
  unfolding on_chain_def by blast+

lemma on_chain_seq: "on_chain X \<kappa> D \<Longrightarrow> rseq X (genesis X) (trace 0 (chain D)) (state D)"
  using valid_seq_rseq[OF valid_chain_seq[OF proposition_22a(2)]] .

lemma on_chain_exec:
  assumes "on_chain X \<kappa> D" "i < length (chain D)" "r \<in> set (requests (chain D ! i))"
  obtains l s s' l' where "trace 0 (chain D) = l @ (i, r) # l'" "rseq X (genesis X) l s" "exec X i s r = Some s'"
    "rseq X s' l' (state D)"
proof -
  have "(i, r) \<in> set (trace 0 (chain D))" using assms(2,3) in_trace by simp
  from rseq_split[OF on_chain_seq[OF assms(1)] this] show ?thesis using that by blast
qed

text \<open>Two contradictory statements are never both on the chain of an instance.\<close>

lemma on_chain_contradictory:
  assumes "on_chain X \<kappa> D" "on_chain X \<kappa> D'" "mach.contradictory X P Q"
    and "mach.holds_at D h P" "mach.holds_at D' h' Q"
  shows False
proof -
  have no: False if "on_chain X \<kappa> D0" "mach.holds_at D0 i P" "mach.holds_at D0 j Q" for D0 i j
    using that valid_chain_seq[OF proposition_22a(2)[OF that(1)]] assms(3)
    unfolding mach.contradictory_def mach.holds_at_def by (meson nth_mem)
  have up: "mach.holds_at D1 i R" if "prefix (chain D0) (chain D1)" "mach.holds_at D0 i R" for D0 D1 i R
    using that unfolding mach.holds_at_def by (auto simp: prefix_def nth_append)
  from proposition_22a(3)[OF assms(1,2)] show False
    using no[OF assms(1)] no[OF assms(2)] up assms(4,5) by blast
qed

subsection \<open>When an instance relies on a certificate\<close>

text \<open>\<open>executes X \<kappa> t r\<close>: at time \<open>t\<close> there is a timely certificate of \<open>X\<close> for a digest that has the request \<open>r\<close> in a block
  of its epoch.\<close>

definition executes :: "'x \<Rightarrow> 'm rule \<Rightarrow> nat \<Rightarrow> ('x, 'm, 'd, 'o, 'w) request \<Rightarrow> bool" where
  "executes X \<kappa> t r \<longleftrightarrow> (\<exists>E c i. true_of X \<kappa> E \<and> inst.timely X \<kappa> t E c \<and> length (chain (start E)) \<le> i
     \<and> i < length (chain (cdig c)) \<and> r \<in> set (requests (chain (cdig c) ! i)))"

lemma entry_executes:
  "true_of X \<kappa> E \<Longrightarrow> \<forall>i < length (chain (start E)). \<forall>r \<in> set (requests (chain (start E) ! i)). \<exists>t. executes X \<kappa> t r"
proof (induction rule: inst.entries.induct)
  case entries_base then show ?case using first_empty by simp
next
  case (entries_next E t c E')
  have s: "start E' = cdig c" using entries_next.hyps(3) unfolding mach.closes_def by simp
  have p: "prefix (chain (start E)) (chain (cdig c))"
    using entries_next.hyps(2) unfolding inst.timely_def mach.counts_def by (simp add: strict_prefix_def)
  show ?case
  proof (intro allI impI ballI)
    fix i r assume i: "i < length (chain (start E'))" "r \<in> set (requests (chain (start E') ! i))"
    show "\<exists>t. executes X \<kappa> t r"
    proof (cases "i < length (chain (start E))")
      case True
      then have "chain (start E') ! i = chain (start E) ! i" using p s by (auto simp: prefix_def nth_append)
      then show ?thesis using entries_next.IH True i(2) by simp
    next
      case False
      then show ?thesis using entries_next.hyps(1,2) i s unfolding executes_def by (metis linorder_not_less)
    qed
  qed
qed

lemma on_chain_executes:
  assumes "on_chain X \<kappa> D" "i < length (chain D)" "r \<in> set (requests (chain D ! i))"
  shows "\<exists>t. executes X \<kappa> t r"
proof -
  obtain E t c where c: "true_of X \<kappa> E" "inst.timely X \<kappa> t E c" "cdig c = D" using assms(1) unfolding on_chain_def by blast
  show ?thesis
  proof (cases "i < length (chain (start E))")
    case True
    have "prefix (chain (start E)) (chain D)"
      using c unfolding inst.timely_def mach.counts_def by (auto simp: strict_prefix_def)
    then have "chain D ! i = chain (start E) ! i" using True by (auto simp: prefix_def nth_append)
    then show ?thesis using entry_executes[OF c(1)] True assms(3) by simp
  next
    case False
    then show ?thesis using c assms(2,3) unfolding executes_def by (metis linorder_not_less)
  qed
qed

text \<open>What an instance relies on exists, because an honest member has checked it.\<close>

lemma executes_exists:
  assumes "executes X \<kappa> t r" "(Y, \<kappa>', E, c) \<in> uses X r"
  shows "inst.exists_at Y t c"
proof -
  obtain E0 c0 i where c0: "inst.timely X \<kappa> t E0 c0" "length (chain (start E0)) \<le> i"
     "i < length (chain (cdig c0))" "r \<in> set (requests (chain (cdig c0) ! i))"
    using assms(1) unfolding executes_def by blast
  then obtain m where m: "m \<in> signers c0" "m \<notin> corrupt X t (epoch E0)"
    using inst.safe_shared_honest[of \<kappa> E0 c0 c0 X t] unfolding inst.timely_def by blast
  then have "(start E0, cdig c0) \<in> set (sent X t (epoch E0) m)"
    using c0(1) unfolding inst.timely_def inst.exists_at_def mach.counts_def by auto
  then show ?thesis using honest_checks[OF m(2) _ c0(2-4) assms(2)] unfolding inst.exists_at_def by blast
qed

section \<open>Safe for a lane\<close>

definition in_lane :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x set" where
  "in_lane F = set (parts F) \<union> set (arbs F)"

abbreviation steady_in :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> bool" where
  "steady_in F X \<equiv> inst.steady X (rule F X) (first X)"

definition S1 :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> bool" where
  "S1 F X \<longleftrightarrow> steady_in F X \<and> true_of X (rule F X) (anchor F X)"

text \<open>\<open>relies F V t X E c\<close>: at time \<open>t\<close> the chain of \<open>V\<close> certifies a request, of this lane or another, that counts \<open>c\<close> under
  the entry \<open>E\<close> of \<open>X\<close> and the rule that \<open>F\<close> has for \<open>X\<close>. The moment at which a verifier records or accepts is the
  first such time.\<close>

definition relies :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> nat \<Rightarrow> 'x \<Rightarrow> ('m, 'd) entry \<Rightarrow> ('m, 'd) cert \<Rightarrow> bool" where
  "relies F V t X E c \<longleftrightarrow> (\<exists>r. executes V (rule F V) t r \<and> (X, rule F X, E, c) \<in> uses V r)"

definition S2 :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> bool" where
  "S2 F X \<longleftrightarrow> (\<forall>V \<in> in_lane F. steady_in F V \<longrightarrow> (\<forall>t E c. relies F V t X E c \<and> (\<forall>t' < t. \<not> relies F V t' X E c)
      \<and> true_of X (rule F X) E \<and> epoch (anchor F X) \<le> epoch E \<longrightarrow> inst.safe X (rule F X) E t))"

definition safe_for :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> bool" where
  "safe_for F X \<longleftrightarrow> S1 F X \<and> S2 F X"

text \<open>What others need of an instance: its anchor in \<open>F\<close> is true and (S2) holds. It need not be steady.\<close>

definition anchored_for :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> bool" where
  "anchored_for F X \<longleftrightarrow> true_of X (rule F X) (anchor F X) \<and> S2 F X"

lemma safe_for_iff: "safe_for F X \<longleftrightarrow> steady_in F X \<and> anchored_for F X"
  unfolding safe_for_def S1_def anchored_for_def by blast

lemma relied_timely:
  assumes "S2 F X" "V \<in> in_lane F" "steady_in F V" "relies F V t X E c"
    and "true_of X (rule F X) E" "epoch (anchor F X) \<le> epoch E" "counts' (rule F X) E c"
  shows "\<exists>t. inst.timely X (rule F X) t E c"
proof -
  let ?t = "LEAST t. relies F V t X E c"
  have r: "relies F V ?t X E c" using assms(4) by (rule LeastI)
  then have "inst.exists_at X ?t c" unfolding relies_def using executes_exists by blast
  moreover have "inst.safe X (rule F X) E ?t"
    using assms(1-3,5,6) r not_less_Least[of _ "\<lambda>t. relies F V t X E c"] unfolding S2_def by blast
  ultimately show ?thesis using assms(7) unfolding inst.timely_def by blast
qed

section \<open>The walk that a verifier makes\<close>

lemma exec_succs:
  "exec I h s r = Some s' \<Longrightarrow> succs s' X \<kappa> E = succs s X \<kappa> E
     \<or> (\<exists>c E'. r = Record X \<kappa> E c E' \<and> succs s' X \<kappa> E = Some E' \<and> counts' \<kappa> E c \<and> closes' c E')"
  by (cases r) (auto simp: exec_simps split: if_split_asm)

lemma rseq_succs:
  "\<lbrakk>rseq I s l s'; succs s' X \<kappa> E = Some E'\<rbrakk> \<Longrightarrow> succs s X \<kappa> E = Some E'
     \<or> (\<exists>h c. (h, Record X \<kappa> E c E') \<in> set l \<and> counts' \<kappa> E c \<and> closes' c E')"
proof (induction rule: rseq.induct)
  case (rseq_cons h s r s1 l s2)
  then show ?case using exec_succs[OF rseq_cons.hyps(1), of X \<kappa> E] by (auto; fastforce)
qed simp

text \<open>\<open>recorded_on D\<close>: the successors recorded in the blocks under \<open>D\<close>.\<close>

definition recorded_on :: "'d \<Rightarrow> 'x \<Rightarrow> 'm rule \<Rightarrow> ('m, 'd) entry \<Rightarrow> ('m, 'd) cert \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool" where
  "recorded_on D X \<kappa> E c E' \<longleftrightarrow> (\<exists>i < length (chain D). Record X \<kappa> E c E' \<in> set (requests (chain D ! i)))
     \<and> counts' \<kappa> E c \<and> closes' c E'"

lemma prestate_succs:
  assumes "trace 0 (chain D) = l @ l'" "rseq V (genesis V) l s" "succs s X \<kappa> E = Some E'"
  shows "\<exists>c. recorded_on D X \<kappa> E c E'"
proof -
  obtain h c where "(h, Record X \<kappa> E c E') \<in> set l" "counts' \<kappa> E c" "closes' c E'"
    using rseq_succs[OF assms(2,3)] first_records by auto
  moreover have "set l \<subseteq> set (trace 0 (chain D))" using assms(1) by simp
  ultimately show ?thesis unfolding recorded_on_def using in_trace[of h _ 0 "chain D"] by (metis diff_zero subset_iff)
qed

lemma prestate_walks:
  assumes "trace 0 (chain D) = l @ l'" "rseq V (genesis V) l s" "walks s X \<kappa> E E'"
  shows "inst.walked (recorded_on D X \<kappa>) E E'"
  using assms(3) unfolding walks_def
proof (induction rule: rtranclp_induct)
  case base then show ?case using inst.walked_refl by blast
next
  case (step E1 E2)
  then show ?case using prestate_succs[OF assms(1,2)] inst.walked_step by blast
qed

text \<open>Both cases of (V2) yield a certificate that counts under an entry of the walk.\<close>

definition backed :: "'d \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) request \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x
    \<Rightarrow> ('m, 'd) entry \<Rightarrow> ('m, 'd) cert \<Rightarrow> nat \<Rightarrow> ('x, 'm, 'd, 'o, 'w) stmt \<Rightarrow> bool" where
  "backed D V r F X E c h st \<longleftrightarrow> inst.walked (recorded_on D X (rule F X)) (anchor F X) E \<and> counts' (rule F X) E c
     \<and> length (chain (start E)) \<le> h \<and> mach.holds_at (cdig c) h (carries st)
     \<and> ((X, rule F X, E, c) \<in> uses V r \<or> (\<exists>E'. recorded_on D X (rule F X) E c E'))"

lemma shown_backed:
  assumes "trace 0 (chain D) = l @ l'" "rseq V (genesis V) l s" "shown s F X st \<rho>"
    and "\<And>E c h. \<rho> = By_Cert E c h \<Longrightarrow> (X, rule F X, E, c) \<in> uses V r"
  shows "\<exists>E c h. backed D V r F X E c h st"
proof (cases \<rho>)
  case (By_Cert E c h)
  have "backed D V r F X E c h st"
    using By_Cert assms(3) assms(4)[OF By_Cert] prestate_walks[OF assms(1,2)] unfolding backed_def mach.holds_at_def by simp
  then show ?thesis by blast
next
  case (By_Path E h)
  then obtain E' where E': "walks s X (rule F X) (anchor F X) E" "succs s X (rule F X) E = Some E'"
    "length (chain (start E)) \<le> h" "h < length (chain (start E'))" "carries st (chain (start E') ! h)"
    using assms(3) by auto
  obtain c where c: "recorded_on D X (rule F X) E c E'" using prestate_succs[OF assms(1,2) E'(2)] by blast
  then have "start E' = cdig c" "counts' (rule F X) E c" unfolding recorded_on_def mach.closes_def by auto
  then show ?thesis using E' c prestate_walks[OF assms(1,2) E'(1)] unfolding backed_def mach.holds_at_def by auto
qed

text \<open>For an instance with a true anchor and (S2) the walk visits true entries, and what is accepted is on its one valid chain
  (Proposition 22(b)).\<close>

lemma recorded_relied:
  assumes "on_chain V (rule F V) D" "recorded_on D X (rule F X) E c E'"
  shows "\<exists>t. relies F V t X E c"
proof -
  obtain i where "i < length (chain D)" "Record X (rule F X) E c E' \<in> set (requests (chain D ! i))"
    using assms(2) unfolding recorded_on_def by blast
  then obtain t where "executes V (rule F V) t (Record X (rule F X) E c E')" using on_chain_executes[OF assms(1)] by blast
  then show ?thesis unfolding relies_def by (intro exI conjI) auto
qed

lemma walked_true:
  assumes X: "anchored_for F X" and V: "V \<in> in_lane F" "steady_in F V" "on_chain V (rule F V) D"
  shows "inst.walked (recorded_on D X (rule F X)) (anchor F X) E \<Longrightarrow>
    true_of X (rule F X) E \<and> epoch (anchor F X) \<le> epoch E"
proof (induction rule: inst.walked_induct)
  case base then show ?case using X unfolding anchored_for_def by simp
next
  case (step E c E')
  obtain t where t: "relies F V t X E c" using recorded_relied[OF V(3) step.hyps(2)] by blast
  have c: "counts' (rule F X) E c" "closes' c E'" using step.hyps(2) unfolding recorded_on_def by auto
  obtain t0 where t0: "inst.timely X (rule F X) t0 E c"
    using relied_timely[OF _ V(1,2) t] step.IH c X unfolding anchored_for_def by blast
  have "epoch E' = Suc (epoch E)" using c unfolding mach.closes_def mach.counts_def by simp
  then show ?case using inst.entries_next[where K = "inst.timely X (rule F X)" and t = t0, OF _ t0 c(2)] step.IH by simp
qed

theorem proposition_22b_accepted:
  assumes X: "anchored_for F X" and V: "V \<in> in_lane F" "steady_in F V" "on_chain V (rule F V) D"
    and r: "i < length (chain D)" "r \<in> set (requests (chain D ! i))" and b: "backed D V r F X E c h st"
  shows "on_chain X (rule F X) (cdig c)"
proof -
  have E: "true_of X (rule F X) E" "epoch (anchor F X) \<le> epoch E"
    using walked_true[OF X V] b unfolding backed_def by blast+
  have "\<exists>t. relies F V t X E c"
  proof (cases "(X, rule F X, E, c) \<in> uses V r")
    case True
    then show ?thesis using on_chain_executes[OF V(3) r] unfolding relies_def by blast
  next
    case False
    then show ?thesis using b recorded_relied[OF V(3)] unfolding backed_def by blast
  qed
  then obtain t where "relies F V t X E c" by blast
  from relied_timely[OF _ V(1,2) this E] X b show ?thesis
    unfolding anchored_for_def backed_def on_chain_def using E(1) by blast
qed

theorem proposition_22b_own:
  assumes "steady_in F X" "inst.own X (rule F X) (first X) t E c"
  shows "on_chain X (rule F X) (cdig c)"
  using inst.own_timely[OF assms] assms(2) unfolding on_chain_def inst.own_def by blast

section \<open>Applying an outcome\<close>

text \<open>A participant applies \<open>oc\<close> when its chain, certified while its rosters serve, has the application.\<close>

definition applies :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> outcome \<Rightarrow> bool" where
  "applies F I oc \<longleftrightarrow> (\<exists>t E c h. inst.own I (rule F I) (first I) t E c
      \<and> (mach.holds_at (cdig c) h (carries (In F oc)) \<or> mach.holds_at (cdig c) h (carries (Exited F oc))))"

lemma appliesE:
  assumes "steady_in F I" "applies F I oc"
  obtains D h where "on_chain I (rule F I) D" "mach.holds_at D h (carries (In F oc)) \<or> mach.holds_at D h (carries (Exited F oc))"
  using assms proposition_22b_own unfolding applies_def by blast

lemma exited_in: "mach.contradictory I (carries (Exited F oc)) (carries (In F oc'))"
  using applied_contradictory(2)[of I F oc' oc] unfolding mach.contradictory_def by blast

text \<open>Theorem 3, first part: a steady participant applies one outcome. No assumption on anybody else.\<close>

theorem theorem_3_one_outcome:
  assumes "steady_in F I" "applies F I oc" "applies F I oc'"
  shows "oc = oc'"
proof (rule ccontr)
  assume ne: "oc \<noteq> oc'"
  obtain D h where D: "on_chain I (rule F I) D" "mach.holds_at D h (carries (In F oc)) \<or> mach.holds_at D h (carries (Exited F oc))"
    using appliesE[OF assms(1,2)] .
  obtain D' h' where D': "on_chain I (rule F I) D'" "mach.holds_at D' h' (carries (In F oc')) \<or> mach.holds_at D' h' (carries (Exited F oc'))"
    using appliesE[OF assms(1,3)] .
  show False
    using D(2) D'(2) on_chain_contradictory[OF D(1) D'(1) applied_contradictory(1)[OF ne]]
      on_chain_contradictory[OF D(1) D'(1) applied_contradictory(2)] on_chain_contradictory[OF D(1) D'(1) exited_in]
      on_chain_contradictory[OF D(1) D'(1) applied_contradictory(3)[OF ne]] by blast
qed

text \<open>What an application rests on: a final certificate, or, in a lane with the exit, \<open>Out\<close> of everybody else.\<close>

definition rests_on_final :: "'d \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) request \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> outcome \<Rightarrow> bool" where
  "rests_on_final D I r F oc \<longleftrightarrow> (\<forall>R \<in> set (arbs F). \<exists>E c h. backed D I r F R E c h (says F R oc))
     \<and> (oc = Com \<longrightarrow> (\<forall>J \<in> set (parts F). \<exists>E c h. backed D I r F J E c h (Locked F)))"

definition rests_on_out :: "'d \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) request \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> outcome \<Rightarrow> bool" where
  "rests_on_out D I r F oc \<longleftrightarrow> may_exit F \<and> oc = Fail
     \<and> (\<forall>J \<in> set (parts F) - {I}. \<exists>E c h. backed D I r F J E c h (Out F))"

lemma final_rests:
  assumes l: "trace 0 (chain D) = l @ l'" "rseq I (genesis I) l s" and f: "final s F oc \<Phi> \<Lambda>"
    and u: "certs F (set (arbs F)) \<Phi> \<union> (if oc = Com then certs F (set (parts F)) \<Lambda> else {}) \<subseteq> uses I r"
  shows "rests_on_final D I r F oc"
  unfolding rests_on_final_def
proof (intro conjI ballI impI)
  fix R assume R: "R \<in> set (arbs F)"
  have "shown s F R (says F R oc) (\<Phi> R)" using f R unfolding final_def by blast
  then show "\<exists>E c h. backed D I r F R E c h (says F R oc)"
  proof (rule shown_backed[OF l])
    fix E c h assume "\<Phi> R = By_Cert E c h"
    then have "(R, rule F R, E, c) \<in> certs F (set (arbs F)) \<Phi>" using R unfolding certs_def by blast
    then show "(R, rule F R, E, c) \<in> uses I r" using u by blast
  qed
next
  fix J assume J: "oc = Com" "J \<in> set (parts F)"
  have "shown s F J (Locked F) (\<Lambda> J)" using f J unfolding final_def all_locked_def by blast
  then show "\<exists>E c h. backed D I r F J E c h (Locked F)"
  proof (rule shown_backed[OF l])
    fix E c h assume "\<Lambda> J = By_Cert E c h"
    then have "(J, rule F J, E, c) \<in> certs F (set (parts F)) \<Lambda>" using J unfolding certs_def by blast
    then show "(J, rule F J, E, c) \<in> uses I r" using u J(1) by auto
  qed
qed

lemma application_rests:
  assumes D: "on_chain I \<kappa> D" and a: "mach.holds_at D h (carries (In F oc)) \<or> mach.holds_at D h (carries (Exited F oc))"
  obtains r where "r \<in> set (requests (chain D ! h))" "h < length (chain D)" "wf_founding F" "I \<in> set (parts F)"
    "emits r = Some (In F oc) \<or> emits r = Some (Exited F oc) \<and> may_exit F"
    "rests_on_final D I r F oc \<or> rests_on_out D I r F oc \<and> emits r = Some (Exited F oc)"
proof -
  obtain r where r: "r \<in> set (requests (chain D ! h))" "h < length (chain D)" "emits r = Some (In F oc) \<or> emits r = Some (Exited F oc)"
    using a unfolding mach.holds_at_def carries_def by blast
  obtain l s s' l' where e: "trace 0 (chain D) = l @ (h, r) # l'" "rseq I (genesis I) l s" "exec I h s r = Some s'"
    "rseq I s' l' (state D)" using on_chain_exec[OF D r(2,1)] .
  from r(3) show ?thesis
  proof
    assume i: "emits r = Some (In F oc)"
    then obtain \<Phi> \<Lambda> where rr: "r = Apply F oc \<Phi> \<Lambda>" by (cases r) auto
    then have x: "wf_founding F" "I \<in> set (parts F)" "final s F oc \<Phi> \<Lambda>" using e(3) by (auto simp: Let_def split: if_split_asm)
    have "rests_on_final D I r F oc" using final_rests[OF e(1,2) x(3), of r] rr by simp
    then show ?thesis using that r(1,2) i x by blast
  next
    assume i: "emits r = Some (Exited F oc)"
    then obtain \<Omega> \<Phi> \<Lambda> where rr: "r = Exit F oc \<Omega> \<Phi> \<Lambda>" by (cases r) auto
    then have x: "wf_founding F" "I \<in> set (parts F)" "may_exit F" "exit_shown s I F oc \<Omega> \<Phi> \<Lambda>"
      using e(3) by (auto simp: Let_def split: if_split_asm)
    show ?thesis
    proof (cases "\<forall>J \<in> set (parts F) - {I}. fst (\<Omega> J) = None")
      case True
      have "\<exists>E c h. backed D I r F J E c h (Out F)" if J: "J \<in> set (parts F) - {I}" for J
      proof -
        have "shown s F J (Out F) ((snd \<circ> \<Omega>) J)"
          using x(4) J True unfolding exit_shown_def other_out_def by fastforce
        moreover have "(J, rule F J, E, c) \<in> uses I r" if "(snd \<circ> \<Omega>) J = By_Cert E c h" for E c h
          using certsI[where \<Phi> = "snd \<circ> \<Omega>" and F = F, OF J that] unfolding rr uses.simps by (rule UnI1)
        ultimately show ?thesis using shown_backed[OF e(1,2)] by blast
      qed
      moreover have "oc = Fail" using x(4) True unfolding exit_shown_def by simp
      ultimately show ?thesis using that r(1,2) i x unfolding rests_on_out_def by blast
    next
      case False
      then have "final s F oc \<Phi> \<Lambda>" using x(4) unfolding exit_shown_def by presburger
      then have "rests_on_final D I r F oc" using final_rests[OF e(1,2), of F oc \<Phi> \<Lambda> r] rr False by auto
      then show ?thesis using that r(1,2) i x by blast
    qed
  qed
qed

section \<open>Theorem 3 (agreement) and Corollary 4\<close>

text \<open>Two final certificates for different outcomes, at two steady instances of the lane, leave no arbiter
  with a true anchor and (S2).\<close>

lemma no_safe_arbiter:
  assumes "on_chain I (rule F I) D" "steady_in F I" "I \<in> in_lane F" "h < length (chain D)" "r \<in> set (requests (chain D ! h))"
    and "on_chain J (rule F J) D'" "steady_in F J" "J \<in> in_lane F" "h' < length (chain D')" "r' \<in> set (requests (chain D' ! h'))"
    and "rests_on_final D I r F oc" "rests_on_final D' J r' F oc'" "oc \<noteq> oc'" "R \<in> set (arbs F)"
  shows "\<not> anchored_for F R"
proof
  assume R: "anchored_for F R"
  obtain E c k where b: "backed D I r F R E c k (says F R oc)" using assms(11,14) unfolding rests_on_final_def by blast
  obtain E' c' k' where b': "backed D' J r' F R E' c' k' (says F R oc')" using assms(12,14) unfolding rests_on_final_def by blast
  have o: "on_chain R (rule F R) (cdig c)" "on_chain R (rule F R) (cdig c')"
    using proposition_22b_accepted[OF R assms(3,2,1,4,5) b] proposition_22b_accepted[OF R assms(8,7,6,9,10) b'] .
  have h: "mach.holds_at (cdig c) k (carries (says F R oc))" "mach.holds_at (cdig c') k' (carries (says F R oc'))"
    using b b' unfolding backed_def by auto
  show False
  proof (cases oc)
    case Com then have "oc' = Fail" using assms(13) by (cases oc') auto
    then show False using on_chain_contradictory[OF o says_contradictory[of R F]] h Com by blast
  next
    case Fail then have "oc' = Com" using assms(13) by (cases oc') auto
    then show False using on_chain_contradictory[OF o(2,1) says_contradictory[of R F]] h Fail by blast
  qed
qed

theorem theorem_3_agreement:
  assumes "\<not> may_exit F" "R \<in> set (arbs F)" "anchored_for F R"
    and "steady_in F I" "applies F I oc" "steady_in F J" "applies F J oc'"
  shows "oc = oc'"
proof (rule ccontr)
  assume ne: "oc \<noteq> oc'"
  obtain D h where D: "on_chain I (rule F I) D" "mach.holds_at D h (carries (In F oc)) \<or> mach.holds_at D h (carries (Exited F oc))"
    using appliesE[OF assms(4,5)] .
  obtain D' h' where D': "on_chain J (rule F J) D'" "mach.holds_at D' h' (carries (In F oc')) \<or> mach.holds_at D' h' (carries (Exited F oc'))"
    using appliesE[OF assms(6,7)] .
  obtain r where r: "r \<in> set (requests (chain D ! h))" "h < length (chain D)" "I \<in> set (parts F)" "rests_on_final D I r F oc"
    using application_rests[OF D] assms(1) unfolding rests_on_out_def by metis
  obtain r' where r': "r' \<in> set (requests (chain D' ! h'))" "h' < length (chain D')" "J \<in> set (parts F)" "rests_on_final D' J r' F oc'"
    using application_rests[OF D'] assms(1) unfolding rests_on_out_def by metis
  show False
    using no_safe_arbiter[OF D(1) assms(4) _ r(2,1) D'(1) assms(6) _ r'(2,1) r(4) r'(4) ne assms(2)] assms(3) r(3) r'(3)
    unfolding in_lane_def by blast
qed

text \<open>Corollary 4. The hypothesis is that two different participants are never both outside the arbiters.\<close>

corollary corollary_4:
  assumes "\<not> may_exit F" "\<And>I J. \<lbrakk>I \<in> set (parts F) - set (arbs F); J \<in> set (parts F) - set (arbs F)\<rbrakk> \<Longrightarrow> I = J"
    and "I \<in> set (parts F)" "J \<in> set (parts F)"
    and "safe_for F I" "applies F I oc" "safe_for F J" "applies F J oc'"
  shows "oc = oc'"
proof -
  have s: "steady_in F I" "steady_in F J" using assms(5,7) unfolding safe_for_def S1_def by auto
  show ?thesis
  proof (cases "I = J")
    case True then show ?thesis using theorem_3_one_outcome[OF s(1)] assms(6,8) by blast
  next
    case False
    then have "I \<in> set (arbs F) \<or> J \<in> set (arbs F)" using assms(2-4) by blast
    then show ?thesis using theorem_3_agreement[OF assms(1) _ _ s(1) assms(6) s(2) assms(8)] assms(5,7) unfolding safe_for_iff by blast
  qed
qed

section \<open>Theorem 6 (validity)\<close>

text \<open>After \<open>Lock(F)\<close>, the object stays locked for \<open>F\<close> until \<open>F\<close> is applied.\<close>

lemma stays_locked:
  assumes "rseq I s l s'" "lock (objects s (obj F I)) = Some F"
    and "\<forall>(h, r) \<in> set l. \<forall>oc. emits r \<noteq> Some (In F oc) \<and> emits r \<noteq> Some (Exited F oc)"
  shows "lock (objects s' (obj F I)) = Some F"
  using assms
proof (induction rule: rseq.induct)
  case (rseq_cons h s r s1 l s2)
  have "lock (objects s1 (obj F I)) = Some F"
    using exec_object[OF rseq_cons.hyps(1), of "obj F I"] rseq_cons.prems by (elim disjE) auto
  then show ?case using rseq_cons.IH rseq_cons.prems(2) by simp
qed simp

text \<open>\<open>has_locked F J\<close>: the lock of \<open>J\<close> is on its one valid chain, and in every state of that chain after it and before
  an application of \<open>F\<close> the object is locked for \<open>F\<close>. The states are those after each request.\<close>

definition has_locked :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> bool" where
  "has_locked F J \<longleftrightarrow> (\<exists>D k. on_chain J (rule F J) D \<and> mach.holds_at D k (carries (Locked F))
     \<and> (\<forall>D' l l1 l2 s s'. on_chain J (rule F J) D' \<and> trace 0 (chain D') = l @ (k, Lock F) # l1 @ l2
          \<and> rseq J (genesis J) (l @ [(k, Lock F)]) s \<and> rseq J s l1 s'
          \<and> (\<forall>(h, r) \<in> set l1. \<forall>oc. emits r \<noteq> Some (In F oc) \<and> emits r \<noteq> Some (Exited F oc))
          \<longrightarrow> lock (objects s' (obj F J)) = Some F))"

lemma rseq_last: "rseq J s (l @ [(k, r)]) s' \<Longrightarrow> \<exists>s1. exec J k s1 r = Some s'"
proof (induction l arbitrary: s)
  case Nil then show ?case by (auto elim!: rseq.cases)
next
  case (Cons a l)
  from Cons.prems show ?case by cases (use Cons.IH in auto)
qed

theorem theorem_6_validity:
  assumes "steady_in F I" "applies F I Com"
  shows "\<forall>J \<in> set (parts F). (\<exists>E c h t. counts' (rule F J) E c \<and> inst.exists_at J t c
             \<and> length (chain (start E)) \<le> h \<and> mach.holds_at (cdig c) h (carries (Locked F)))
           \<and> (anchored_for F J \<longrightarrow> has_locked F J)"
proof
  fix J assume J: "J \<in> set (parts F)"
  obtain D h where D: "on_chain I (rule F I) D" "mach.holds_at D h (carries (In F Com)) \<or> mach.holds_at D h (carries (Exited F Com))"
    using appliesE[OF assms] .
  obtain r where r: "r \<in> set (requests (chain D ! h))" "h < length (chain D)" "I \<in> set (parts F)" "rests_on_final D I r F Com"
    using application_rests[OF D] unfolding rests_on_out_def by (metis outcome.distinct(1))
  obtain E c k where b: "backed D I r F J E c k (Locked F)" using r(4) J unfolding rests_on_final_def by blast
  have "\<exists>t. relies F I t J E c"
    using b recorded_relied[OF D(1)] on_chain_executes[OF D(1) r(2,1)] unfolding backed_def relies_def by blast
  then have ex: "\<exists>t. inst.exists_at J t c" unfolding relies_def using executes_exists by blast
  have "has_locked F J" if s: "anchored_for F J"
  proof -
    have o: "on_chain J (rule F J) (cdig c)"
      using proposition_22b_accepted[OF _ _ assms(1) D(1) r(2,1) b] r(3) s unfolding in_lane_def by blast
    moreover have "lock (objects s' (obj F J)) = Some F"
      if L: "rseq J (genesis J) (l @ [(k, Lock F)]) s" "rseq J s l1 s'"
        "\<forall>(h, r) \<in> set l1. \<forall>oc. emits r \<noteq> Some (In F oc) \<and> emits r \<noteq> Some (Exited F oc)" for l l1 s s'
    proof -
      obtain s1 where "exec J k s1 (Lock F) = Some s" using rseq_last[OF L(1)] by blast
      then have "lock (objects s (obj F J)) = Some F" by (auto simp: Let_def split: if_split_asm)
      then show ?thesis using stays_locked[OF L(2) _ L(3)] by blast
    qed
    ultimately show ?thesis unfolding has_locked_def using b unfolding backed_def by blast
  qed
  then show "(\<exists>E c h t. counts' (rule F J) E c \<and> inst.exists_at J t c
             \<and> length (chain (start E)) \<le> h \<and> mach.holds_at (cdig c) h (carries (Locked F)))
           \<and> (anchored_for F J \<longrightarrow> has_locked F J)"
    using b ex unfolding backed_def by blast
qed

section \<open>Lemma 24 and Theorem 10(iii): evidence against every arbiter\<close>

lemma common_time:
  assumes "finite S" "\<And>x. x \<in> S \<Longrightarrow> \<exists>t. P t x" "\<And>t t' x. \<lbrakk>P t x; t \<le> (t' :: nat)\<rbrakk> \<Longrightarrow> P t' x"
  shows "\<exists>t. \<forall>x \<in> S. P t x"
  using assms(1,2)
proof (induction rule: finite_induct)
  case (insert x S)
  obtain t where "\<forall>x \<in> S. P t x" using insert.IH insert.prems by blast
  moreover obtain t' where "P t' x" using insert.prems by blast
  ultimately have "\<forall>y \<in> insert x S. P (max t t') y" using assms(3) by (metis insert_iff max.cobounded1 max.cobounded2)
  then show ?case ..
qed simp

lemma chain_certs_exist:
  assumes "on_chain I \<kappa> D"
  shows "\<exists>t. \<forall>i < length (chain D). \<forall>r \<in> set (requests (chain D ! i)). \<forall>(Y, \<kappa>', E, c) \<in> uses I r. inst.exists_at Y t c"
proof -
  let ?S = "\<Union>b \<in> set (chain D). \<Union>r \<in> set (requests b). uses I r"
  have "\<exists>t. \<forall>x \<in> ?S. inst.exists_at (fst x) t (snd (snd (snd x)))"
  proof (rule common_time)
    show "finite ?S" by (simp add: finite_uses)
    fix x assume "x \<in> ?S"
    then obtain b r where b: "b \<in> set (chain D)" "r \<in> set (requests b)" "x \<in> uses I r" by blast
    moreover obtain i where "i < length (chain D)" "chain D ! i = b" using b(1) by (metis in_set_conv_nth)
    ultimately have "i < length (chain D)" "r \<in> set (requests (chain D ! i))" "x \<in> uses I r" by auto
    then show "\<exists>t. inst.exists_at (fst x) t (snd (snd (snd x)))"
      using on_chain_executes[OF assms] executes_exists by (metis prod.collapse)
  qed (use inst.exists_at_mono in blast)
  then obtain t where t: "\<forall>x \<in> ?S. inst.exists_at (fst x) t (snd (snd (snd x)))" ..
  have "\<forall>i < length (chain D). \<forall>r \<in> set (requests (chain D ! i)). \<forall>x \<in> uses I r. inst.exists_at (fst x) t (snd (snd (snd x)))"
    using t nth_mem by blast
  then show ?thesis by (intro exI[of _ t]) (auto, fastforce)
qed

lemma backed_accepts:
  assumes "on_chain I (rule F I) D" "i < length (chain D)" "r \<in> set (requests (chain D ! i))" "backed D I r F X E c h st"
  shows "\<exists>t0. \<forall>t \<ge> t0. inst.records X t (rule F X) (recorded_on D X (rule F X))
     \<and> inst.accepts X t (rule F X) (recorded_on D X (rule F X)) (anchor F X) E c h (carries st)"
proof -
  obtain t0 where t0: "\<forall>i < length (chain D). \<forall>r \<in> set (requests (chain D ! i)). \<forall>(Y, \<kappa>', E, c) \<in> uses I r. inst.exists_at Y t0 c"
    using chain_certs_exist[OF assms(1)] by blast
  have rec: "inst.exists_at X t0 c1" if "recorded_on D X (rule F X) E1 c1 E2" for E1 c1 E2
    using that t0 unfolding recorded_on_def by fastforce
  have c: "inst.exists_at X t0 c" using assms(2-4) t0 rec unfolding backed_def by blast
  show ?thesis
    using rec c inst.exists_at_mono assms(4) unfolding inst.records_def inst.accepts_def backed_def recorded_on_def by blast
qed

text \<open>The general form. \<open>X\<close> is any instance, with one anchor and one rule in the lanes \<open>F\<close> and \<open>F'\<close> (which may be one lane). \<open>p\<close> was accepted
  on the chain \<open>D\<close> and \<open>q\<close> on the chain \<open>D'\<close>. No assumption is made on \<open>X\<close>. Then there is an entry on one of the two walks such that at least
  \<open>f + 1\<close> members of its roster signed messages \<open>M\<close> on which the judge convicts, and all of these members are corrupt.\<close>

definition convicted_on :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> (('x, 'm, 'd, 'o, 'w) block \<Rightarrow> bool)
    \<Rightarrow> (nat \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> bool) \<Rightarrow> (('x, 'm, 'd, 'o, 'w) block \<Rightarrow> bool)
    \<Rightarrow> (nat \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> bool" where
  "convicted_on F X D D' p rp q rq d \<longleftrightarrow> (\<exists>t E M S.
     (inst.walked (recorded_on D X (rule F X)) (anchor F X) E \<or> inst.walked (recorded_on D' X (rule F X)) (anchor F X) E)
     \<and> inst.signed_by X t E (bound (roster E) + 1) M S \<and> inst.signed_by X t E (inst.overlap (rule F X) E) M S
     \<and> mach.judged X p rp q rq d (epoch E) M \<and> S \<subseteq> corrupt X t (epoch E) \<inter> members (roster E))"

theorem evidence_across_instances:
  assumes sound: "wf_roster (roster (anchor F X))" "proper_rule (rule F X)"
    and same: "anchor F' X = anchor F X" "rule F' X = rule F X"
    and D: "on_chain I (rule F I) D" "h < length (chain D)" "r \<in> set (requests (chain D ! h))" "backed D I r F X E c k p"
    and D': "on_chain J (rule F' J) D'" "h' < length (chain D')" "r' \<in> set (requests (chain D' ! h'))" "backed D' J r' F' X E' c' k' q"
    and lv: "mach.leaves X (carries p) rp (carries q)" "mach.leaves X (carries q) rq (carries p) \<or> mach.apart_at X d (carries p) (carries q)"
    and pq: "mach.contradictory X (carries p) (carries q)"
  shows "convicted_on F X D D' (carries p) rp (carries q) rq d"
proof -
  let ?W = "recorded_on D X (rule F X)" and ?W' = "recorded_on D' X (rule F X)" and ?A = "anchor F X"
  obtain t0 where t0: "\<forall>t \<ge> t0. inst.records X t (rule F X) ?W \<and> inst.accepts X t (rule F X) ?W ?A E c k (carries p)"
    using backed_accepts[OF D] by blast
  obtain t1 where t1: "\<forall>t \<ge> t1. inst.records X t (rule F X) ?W' \<and> inst.accepts X t (rule F X) ?W' ?A E' c' k' (carries q)"
    using backed_accepts[OF D'] same by auto
  let ?t = "max t0 t1"
  have a: "inst.records X ?t (rule F X) ?W" "inst.records X ?t (rule F X) ?W'"
    "inst.accepts X ?t (rule F X) ?W ?A E c k (carries p)" "inst.accepts X ?t (rule F X) ?W' ?A E' c' k' (carries q)" using t0 t1 by auto
  obtain E0 M S where o: "inst.walked ?W ?A E0 \<or> inst.walked ?W' ?A E0" "inst.signed_by X ?t E0 (inst.overlap (rule F X) E0) M S"
    "mach.judged X (carries p) rp (carries q) rq d (epoch E0) M"
    "S \<subseteq> corrupt X ?t (epoch E0) \<inter> members (roster E0)"
    using inst.evidence_across_rosters[OF a lv mach.contradictory_in_epochI[OF pq]] .
  have "wf_roster (roster E0)" using o(1) inst.walked_wf[OF _ a(1) sound(1)] inst.walked_wf[OF _ a(2) sound(1)] by blast
  then have "bound (roster E0) + 1 \<le> inst.overlap (rule F X) E0" using inst.overlap_bound[OF sound(2)] by blast
  then have "inst.signed_by X ?t E0 (bound (roster E0) + 1) M S" using o(2) unfolding inst.signed_by_def by linarith
  then show ?thesis unfolding convicted_on_def using o by blast
qed

text \<open>Lemma 24. Two instances hold final certificates for different outcomes of \<open>F\<close>. Then every arbiter \<open>R\<close> has a convicted roster, whatever
  its rosters did. The judge reads the record of \<open>F\<close> under digests; that somebody can open them is the paper's hypothesis.\<close>

theorem lemma_24:
  assumes F: "wf_founding F" and R: "R \<in> set (arbs F)"
    and D: "on_chain I (rule F I) D" "h < length (chain D)" "r \<in> set (requests (chain D ! h))" "rests_on_final D I r F Com"
    and D': "on_chain J (rule F J) D'" "h' < length (chain D')" "r' \<in> set (requests (chain D' ! h'))" "rests_on_final D' J r' F Fail"
  shows "convicted_on F R D D' (carries (says F R Com)) (\<lambda>_. record_of F R Com) (carries (says F R Fail)) (\<lambda>_. record_of F R Fail) (deadline F)"
proof -
  obtain E c k where b: "backed D I r F R E c k (says F R Com)" using D(4) R unfolding rests_on_final_def by blast
  obtain E' c' k' where b': "backed D' J r' F R E' c' k' (says F R Fail)" using D'(4) R unfolding rests_on_final_def by blast
  have lv: "mach.leaves R (carries (says F R Fail)) (\<lambda>_. record_of F R Fail) (carries (says F R Com))
      \<or> mach.apart_at R (deadline F) (carries (says F R Com)) (carries (says F R Fail))"
    using endorsed_fail_leaves[of R F] decided_apart[of R F] unfolding says_def by (cases "R = hd (arbs F)") auto
  have wf: "wf_roster (roster (anchor F R))" "proper_rule (rule F R)" using F R unfolding wf_founding_def by auto
  show ?thesis
    using evidence_across_instances[OF wf refl refl D(1-3) b D'(1-3) b' commit_leaves lv says_contradictory] .
qed

text \<open>The same for the pairs of a participant, which the paper leaves open. The judge reads the object, the consumer of its version and
  the refusal under the closing digests. For two locks the two lanes must follow \<open>X\<close> from one anchor by one rule.\<close>

theorem participant_pairs_across_rosters:
  assumes sound: "wf_roster (roster (anchor F X))" "proper_rule (rule F X)"
    and D: "on_chain I (rule F I) D" "h < length (chain D)" "r \<in> set (requests (chain D ! h))"
  shows "\<lbrakk>backed D I r F X E c k (Out F); on_chain J (rule F J) D'; h' < length (chain D'); r' \<in> set (requests (chain D' ! h'));
        backed D' J r' F X E' c' k' (In F oc)\<rbrakk>
      \<Longrightarrow> convicted_on F X D D' (carries (Out F)) (gone X F) (carries (In F oc)) (\<lambda>_. applied_here X F) 0"
    and "\<lbrakk>backed D I r F X E c k (In F Com); on_chain J (rule F J) D'; h' < length (chain D'); r' \<in> set (requests (chain D' ! h'));
        backed D' J r' F X E' c' k' (In F Fail)\<rbrakk>
      \<Longrightarrow> convicted_on F X D D' (carries (In F Com)) (\<lambda>_ s. ver F X < vers_at X F s) (carries (In F Fail)) (\<lambda>_ s. ver F X < vers_at X F s) 0"
    and "\<lbrakk>backed D I r F X E c k (Locked F); on_chain J (rule F' J) D'; h' < length (chain D'); r' \<in> set (requests (chain D' ! h'));
        backed D' J r' F' X E' c' k' (Locked F'); F \<noteq> F'; obj F X = obj F' X; ver F X = ver F' X;
        anchor F' X = anchor F X; rule F' X = rule F X\<rbrakk>
      \<Longrightarrow> convicted_on F X D D' (carries (Locked F)) (\<lambda>_. held X F) (carries (Locked F')) (\<lambda>_. held X F') 0"
proof -
  show "convicted_on F X D D' (carries (Out F)) (gone X F) (carries (In F oc)) (\<lambda>_. applied_here X F) 0"
    if "backed D I r F X E c k (Out F)" "on_chain J (rule F J) D'" "h' < length (chain D')" "r' \<in> set (requests (chain D' ! h'))"
      "backed D' J r' F X E' c' k' (In F oc)"
    using evidence_across_instances[OF sound refl refl D that(1,2,3,4,5) out_leaves disjI1[OF in_leaves] out_in_contradictory] .
  show "convicted_on F X D D' (carries (In F Com)) (\<lambda>_ s. ver F X < vers_at X F s) (carries (In F Fail)) (\<lambda>_ s. ver F X < vers_at X F s) 0"
    if "backed D I r F X E c k (In F Com)" "on_chain J (rule F J) D'" "h' < length (chain D')" "r' \<in> set (requests (chain D' ! h'))"
      "backed D' J r' F X E' c' k' (In F Fail)"
    by (rule evidence_across_instances[OF sound refl refl D that(1,2,3,4,5) past_leaves disjI1[OF past_leaves] applied_contradictory(1)]) auto
  show "convicted_on F X D D' (carries (Locked F)) (\<lambda>_. held X F) (carries (Locked F')) (\<lambda>_. held X F') 0"
    if "backed D I r F X E c k (Locked F)" "on_chain J (rule F' J) D'" "h' < length (chain D')" "r' \<in> set (requests (chain D' ! h'))"
      "backed D' J r' F' X E' c' k' (Locked F')" "F \<noteq> F'" "obj F X = obj F' X" "ver F X = ver F' X"
      "anchor F' X = anchor F X" "rule F' X = rule F X"
    by (rule evidence_across_instances[OF sound that(9,10) D that(1,2,3,4,5) locked_leaves disjI1[OF locked_leaves] locked_contradictory])
      (use that in auto)
qed

text \<open>\<open>roster_convicted R\<close>: at least \<open>f + 1\<close> members of one roster of \<open>R\<close> are corrupt and signed what convicts them.\<close>

definition roster_convicted :: "'x \<Rightarrow> bool" where
  "roster_convicted R \<longleftrightarrow> (\<exists>t (E :: ('m, 'd) entry) S. S \<subseteq> members (roster E) \<and> bound (roster E) + 1 \<le> card S \<and> S \<subseteq> corrupt R t (epoch E)
     \<and> (\<forall>m \<in> S. mach.guilty R (epoch E) (set (sent R t (epoch E) m))))"

lemma convicted_roster:
  assumes "convicted_on F X D D' (carries p) rp (carries q) rq d" "mach.contradictory X (carries p) (carries q)"
  shows "roster_convicted X"
proof -
  obtain t E M S where o: "inst.signed_by X t E (bound (roster E) + 1) M S"
    "mach.judged X (carries p) rp (carries q) rq d (epoch E) M" "S \<subseteq> corrupt X t (epoch E) \<inter> members (roster E)"
    using assms(1) unfolding convicted_on_def by blast
  have "mach.guilty X (epoch E) M" using mach.judged_guilty[OF o(2) mach.contradictory_in_epochI[OF assms(2)]] .
  then have "mach.guilty X (epoch E) (set (sent X t (epoch E) m))" if "m \<in> S" for m
    using o(1) that mach.guilty_mono unfolding inst.signed_by_def by blast
  then show ?thesis using o(1,3) unfolding roster_convicted_def inst.signed_by_def by blast
qed

corollary theorem_10_iii:
  assumes "\<not> may_exit F" "steady_in F I" "applies F I Com" "steady_in F J" "applies F J Fail"
  shows "\<forall>R \<in> set (arbs F). roster_convicted R"
proof
  fix R assume R: "R \<in> set (arbs F)"
  obtain D h where D: "on_chain I (rule F I) D" "mach.holds_at D h (carries (In F Com)) \<or> mach.holds_at D h (carries (Exited F Com))"
    using appliesE[OF assms(2,3)] .
  obtain D' h' where D': "on_chain J (rule F J) D'" "mach.holds_at D' h' (carries (In F Fail)) \<or> mach.holds_at D' h' (carries (Exited F Fail))"
    using appliesE[OF assms(4,5)] .
  obtain r where r: "r \<in> set (requests (chain D ! h))" "h < length (chain D)" "wf_founding F" "rests_on_final D I r F Com"
    using application_rests[OF D] assms(1) unfolding rests_on_out_def by metis
  obtain r' where r': "r' \<in> set (requests (chain D' ! h'))" "h' < length (chain D')" "rests_on_final D' J r' F Fail"
    using application_rests[OF D'] assms(1) unfolding rests_on_out_def by metis
  show "roster_convicted R"
    using convicted_roster[OF lemma_24[OF r(3) R D(1) r(2,1,4) D'(1) r'(2,1,3)] says_contradictory] .
qed

end

end
