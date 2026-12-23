(* The protocol with confirmations over many instances. Lanes over many instances: safety across epochs (S1, S2), agreement (Theorem 3), participants as
   arbiters (Corollary 4), validity (Theorem 6) and evidence against every arbiter (Theorem 10(iii), Lemma 24). *)
theory Confirm_Agreement
  imports Confirm_Rules Closed_Epochs
begin

section \<open>The certificates that a request carries\<close>

definition certs :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x set \<Rightarrow> ('x \<Rightarrow> ('m, 'd) receipt)
    \<Rightarrow> ('x \<times> 'm rule \<times> ('m, 'd) entry \<times> ('m, 'd) cert) set" where
  "certs F B \<Phi> = {(X, rule F X, E, c) | X E c h. X \<in> B \<and> \<Phi> X = By_Cert E c h}"

text \<open>\<open>uses I r\<close>: the certificates on which the instance \<open>I\<close> relies when it executes \<open>r\<close>, each with the
  instance it is of, the rule and the entry under which it is counted.\<close>

fun uses :: "'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) request \<Rightarrow> ('x \<times> 'm rule \<times> ('m, 'd) entry \<times> ('m, 'd) cert) set" where
  "uses I (Confirm F \<Lambda>) = certs F (set (parts F)) \<Lambda>"
| "uses I (Apply F oc \<Phi>) = certs F (set (arbs F)) \<Phi>"
| "uses I (Commit F \<Gamma>) = certs F (set (parts F)) \<Gamma>"
| "uses I (Endorse F oc \<Psi> \<Theta>) = certs F (set (takeWhile (\<lambda>R. R \<noteq> I) (arbs F))) \<Psi>"
| "uses I (Exit F oc \<Omega> \<Delta>) = certs F (set (parts F) - {I}) (snd \<circ> \<Omega>)"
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

text \<open>\<open>cites I r\<close>: the certificates in the dossiers of a cooperative termination, and in those of the confirmations at a later arbiter. \<open>I\<close> checks that they exist, and does not take them as statements of the
  arbiter's chain: in a cooperative termination it relies on the participant whose application they explain. So (S2) says nothing about them.\<close>

definition dossier_certs :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> ('m, 'd) dossier
    \<Rightarrow> ('x \<times> 'm rule \<times> ('m, 'd) entry \<times> ('m, 'd) cert) set" where
  "dossier_certs F X \<delta> = insert (X, rule F X, last_entry \<delta>, last_cert \<delta>) ((\<lambda>(E, c, E'). (X, rule F X, E, c)) ` set (steps \<delta>))"

fun cites :: "'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) request \<Rightarrow> ('x \<times> 'm rule \<times> ('m, 'd) entry \<times> ('m, 'd) cert) set" where
  "cites I (Exit F oc \<Omega> \<Delta>) = (if \<forall>J \<in> set (parts F) - {I}. fst (\<Omega> J) = None then {} else \<Union>R \<in> set (arbs F). dossier_certs F R (\<Delta> R))"
| "cites I (Endorse F oc \<Psi> \<Theta>) = (if oc = Com then \<Union>J \<in> set (parts F). dossier_certs F J (\<Theta> J) else {})"
| "cites I _ = {}"

lemma finite_checked: "finite (uses I r \<union> cites I r)"
proof -
  have "finite (cites I r)" by (cases r) (simp_all add: dossier_certs_def)
  then show ?thesis by (simp add: finite_uses)
qed

section \<open>Many instances\<close>

text \<open>Every instance runs the state machine of Lane_Machine from a first entry with the empty chain, no
  successor recorded, no object locked and no outcome recorded. An honest member signs a digest only after it has checked the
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
        r \<in> set (requests (chain D ! i)); (Y, \<kappa>, E, c) \<in> uses X r \<union> cites X r\<rbrakk>
        \<Longrightarrow> \<forall>m' \<in> signers c. (chead c, cdig c) \<in> set (sent Y t (cepoch c) m')"
    and first_empty: "chain (start (first X)) = []"
    and first_records: "succs (state (start (first X))) Y \<kappa> E = None"
    and first_free: "lock (objects (state (start (first X))) x) = None"
    and first_undecided: "committed (state (start (first X))) = {}" "endorsed (state (start (first X))) F = None"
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
  assumes "executes X \<kappa> t r" "(Y, \<kappa>', E, c) \<in> uses X r \<union> cites X r"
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

text \<open>What (S2) is for: every certificate of \<open>X\<close> on which a steady instance of the transaction relies under a true entry is on the chain that \<open>X\<close> certified while its
  validator sets were safe (\<open>covered\<close>). (S2) gives this, and so does the erasure of keys at a handover, for which (S2) itself can fail.\<close>

definition followed_for :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> bool" where
  "followed_for F X \<longleftrightarrow> (\<forall>V \<in> in_lane F. steady_in F V \<longrightarrow> (\<forall>t E c. relies F V t X E c \<and> counts' (rule F X) E c
      \<and> true_of X (rule F X) E \<and> epoch (anchor F X) \<le> epoch E \<longrightarrow> inst.covered X (rule F X) E c))"

lemma S2_followed: "S2 F X \<Longrightarrow> followed_for F X"
  unfolding followed_for_def
proof (intro ballI impI allI, elim conjE)
  fix V t E c assume S: "S2 F X" and V: "V \<in> in_lane F" "steady_in F V"
    and a: "relies F V t X E c" "counts' (rule F X) E c" "true_of X (rule F X) E" "epoch (anchor F X) \<le> epoch E"
  let ?t = "LEAST t. relies F V t X E c"
  have r: "relies F V ?t X E c" using a(1) by (rule LeastI)
  then have "inst.exists_at X ?t c" unfolding relies_def using executes_exists[OF _ UnI1] by blast
  moreover have "inst.safe X (rule F X) E ?t"
    using S V a(3,4) r not_less_Least[of _ "\<lambda>t. relies F V t X E c"] unfolding S2_def by blast
  ultimately show "inst.covered X (rule F X) E c" using a(2) inst.timely_covered unfolding inst.timely_def by blast
qed

definition safe_for :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> bool" where
  "safe_for F X \<longleftrightarrow> S1 F X \<and> followed_for F X"

lemma S1_S2_safe: "\<lbrakk>S1 F X; S2 F X\<rbrakk> \<Longrightarrow> safe_for F X"
  unfolding safe_for_def using S2_followed by blast

text \<open>What others need of an instance: its anchor in \<open>F\<close> is true and it can be followed. It need not be steady.\<close>

definition anchored_for :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> bool" where
  "anchored_for F X \<longleftrightarrow> true_of X (rule F X) (anchor F X) \<and> followed_for F X"

lemma safe_for_iff: "safe_for F X \<longleftrightarrow> steady_in F X \<and> anchored_for F X"
  unfolding safe_for_def S1_def anchored_for_def by blast

lemma relied_covered:
  assumes "followed_for F X" "V \<in> in_lane F" "steady_in F V" "relies F V t X E c"
    and "true_of X (rule F X) E" "epoch (anchor F X) \<le> epoch E" "counts' (rule F X) E c"
  shows "inst.covered X (rule F X) E c"
  using assms unfolding followed_for_def by blast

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
  have "inst.covered X (rule F X) E c" using relied_covered[OF _ V(1,2) t] step.IH c X unfolding anchored_for_def by blast
  from inst.covered_closes[OF this c] obtain t0 c0 where t0: "inst.timely X (rule F X) t0 E c0" "closes' c0 E'" by blast
  have "epoch E' = Suc (epoch E)" using c unfolding mach.closes_def mach.counts_def by simp
  then show ?case using inst.entries_next[where K = "inst.timely X (rule F X)" and t = t0, OF _ t0] step.IH by simp
qed

theorem proposition_22b_accepted:
  assumes X: "anchored_for F X" and V: "V \<in> in_lane F" "steady_in F V" "on_chain V (rule F V) D"
    and r: "i < length (chain D)" "r \<in> set (requests (chain D ! i))" and b: "backed D V r F X E c h st"
  shows "\<exists>D0. on_chain X (rule F X) D0 \<and> prefix (chain (cdig c)) (chain D0) \<and> mach.holds_at D0 h (carries st)"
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
  from relied_covered[OF _ V(1,2) this E] X b have "inst.covered X (rule F X) E c" unfolding anchored_for_def backed_def by blast
  then obtain t0 c0 where c0: "inst.timely X (rule F X) t0 E c0" "prefix (chain (cdig c)) (chain (cdig c0))" unfolding inst.covered_def by blast
  then have "mach.holds_at (cdig c0) h (carries st)" using b unfolding backed_def mach.holds_at_def by (auto simp: prefix_def nth_append)
  then show ?thesis using c0 E(1) unfolding on_chain_def by blast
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

text \<open>What an application rests on: receipts of every arbiter; or, in a cooperative termination, \<open>Out\<close> of everybody else; or an application of
  another participant, with dossiers of every arbiter.\<close>

definition rests_on_final :: "'d \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) request \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> outcome \<Rightarrow> bool" where
  "rests_on_final D I r F oc \<longleftrightarrow> (\<forall>R \<in> set (arbs F). \<exists>E c h. backed D I r F R E c h (says F R oc))"

definition rests_on_out :: "'d \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) request \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> outcome \<Rightarrow> bool" where
  "rests_on_out D I r F oc \<longleftrightarrow> may_exit F \<and> oc = Fail
     \<and> (\<forall>J \<in> set (parts F) - {I}. \<exists>E c h. backed D I r F J E c h (Out F))"

definition rests_on_other :: "'d \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) request \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> outcome \<Rightarrow> bool" where
  "rests_on_other D I r F oc \<longleftrightarrow> may_exit F \<and> (\<exists>K \<in> set (parts F) - {I}. \<exists>E c h. backed D I r F K E c h (In F oc))
     \<and> (\<forall>R \<in> set (arbs F). \<exists>\<delta>. cited F R (says F R oc) \<delta> \<and> dossier_certs F R \<delta> \<subseteq> cites I r)"

lemma application_rests:
  assumes D: "on_chain I \<kappa> D" and a: "mach.holds_at D h (carries (In F oc)) \<or> mach.holds_at D h (carries (Exited F oc))"
  obtains r where "r \<in> set (requests (chain D ! h))" "h < length (chain D)" "wf_founding F" "I \<in> set (parts F)"
    "emits r = Some (In F oc) \<or> emits r = Some (Exited F oc) \<and> may_exit F"
    "emits r = Some (In F oc) \<and> rests_on_final D I r F oc
      \<or> emits r = Some (Exited F oc) \<and> (rests_on_out D I r F oc \<or> rests_on_other D I r F oc)"
    "oc = Com \<Longrightarrow> \<exists>k r' \<Lambda>. r' = Confirm F \<Lambda> \<and> k < length (chain D) \<and> r' \<in> set (requests (chain D ! k))
        \<and> (\<forall>J \<in> set (parts F). \<exists>E c h. backed D I r' F J E c h (Locked F))"
proof -
  obtain r where r: "r \<in> set (requests (chain D ! h))" "h < length (chain D)" "emits r = Some (In F oc) \<or> emits r = Some (Exited F oc)"
    using a unfolding mach.holds_at_def carries_def by blast
  obtain l s s' l' where e: "trace 0 (chain D) = l @ (h, r) # l'" "rseq I (genesis I) l s" "exec I h s r = Some s'"
    "rseq I s' l' (state D)" using on_chain_exec[OF D r(2,1)] .
  have conf: "\<exists>k r' \<Lambda>. r' = Confirm F \<Lambda> \<and> k < length (chain D) \<and> r' \<in> set (requests (chain D ! k))
        \<and> (\<forall>J \<in> set (parts F). \<exists>E c h. backed D I r' F J E c h (Locked F))" if oc: "oc = Com"
  proof -
    have "confirmed_for I F s" using r(3) e(3) oc by (cases r) (auto simp: Let_def split: if_split_asm)
    then obtain k \<Lambda> where k: "(k, Confirm F \<Lambda>) \<in> set l" using confirm_origin[OF e(2), of F] first_free by auto
    obtain l1 l2 s1 s2 where sp: "l = l1 @ (k, Confirm F \<Lambda>) # l2" "rseq I (genesis I) l1 s1" "exec I k s1 (Confirm F \<Lambda>) = Some s2"
      using rseq_split[OF e(2) k] by blast
    have tr: "trace 0 (chain D) = l1 @ ((k, Confirm F \<Lambda>) # l2 @ (h, r) # l')" using e(1) sp(1) by simp
    have "(k, Confirm F \<Lambda>) \<in> set (trace 0 (chain D))" unfolding tr by simp
    then have in_D: "k < length (chain D)" "Confirm F \<Lambda> \<in> set (requests (chain D ! k))" using in_trace[of k _ 0 "chain D"] by auto
    have "\<exists>E c h. backed D I (Confirm F \<Lambda>) F J E c h (Locked F)" if J: "J \<in> set (parts F)" for J
    proof -
      have "shown s1 F J (Locked F) (\<Lambda> J)" using sp(3) J unfolding all_locked_def by (auto simp: Let_def all_locked_def split: if_split_asm)
      moreover have "(J, rule F J, E, c) \<in> uses I (Confirm F \<Lambda>)" if "\<Lambda> J = By_Cert E c h" for E c h using certsI[where \<Phi> = \<Lambda> and F = F, OF J that] by simp
      ultimately show ?thesis using shown_backed[OF tr sp(2)] by blast
    qed
    then show ?thesis using in_D by blast
  qed
  from r(3) show ?thesis
  proof
    assume i: "emits r = Some (In F oc)"
    then obtain \<Phi> where rr: "r = Apply F oc \<Phi>" by (cases r) auto
    then have x: "wf_founding F" "I \<in> set (parts F)" "final s F oc \<Phi>" using e(3) by (auto simp: Let_def split: if_split_asm)
    have "\<exists>E c h. backed D I r F R E c h (says F R oc)" if R: "R \<in> set (arbs F)" for R
    proof (rule shown_backed[OF e(1,2)])
      show "shown s F R (says F R oc) (\<Phi> R)" using x(3) R unfolding final_def by blast
      show "(R, rule F R, E, c) \<in> uses I r" if "\<Phi> R = By_Cert E c h" for E c h using certsI[where \<Phi> = \<Phi> and F = F, OF R that] unfolding rr by simp
    qed
    then have f: "rests_on_final D I r F oc" unfolding rests_on_final_def by blast
    show ?thesis by (rule that[OF r(1,2) x(1,2) _ _ conf]) (simp_all add: i f)
  next
    assume i: "emits r = Some (Exited F oc)"
    then obtain \<Omega> \<Delta> where rr: "r = Exit F oc \<Omega> \<Delta>" by (cases r) auto
    then have x: "wf_founding F" "I \<in> set (parts F)" "may_exit F" "exit_shown s I F oc \<Omega> \<Delta>"
      using e(3) by (auto simp: Let_def split: if_split_asm)
    have om: "\<exists>E c h. backed D I r F J E c h (other_out F (fst (\<Omega> J)))" if J: "J \<in> set (parts F) - {I}" for J
    proof -
      have "shown s F J (other_out F (fst (\<Omega> J))) ((snd \<circ> \<Omega>) J)" using x(4) J unfolding exit_shown_def by simp
      moreover have "(J, rule F J, E, c) \<in> uses I r" if "(snd \<circ> \<Omega>) J = By_Cert E c h" for E c h
        using certsI[where \<Phi> = "snd \<circ> \<Omega>" and F = F, OF J that] unfolding rr uses.simps .
      ultimately show ?thesis using shown_backed[OF e(1,2)] by blast
    qed
    show ?thesis
    proof (cases "\<forall>J \<in> set (parts F) - {I}. fst (\<Omega> J) = None")
      case True
      then have "\<exists>E c h. backed D I r F J E c h (Out F)" if "J \<in> set (parts F) - {I}" for J
        using om[OF that] that unfolding other_out_def by simp
      moreover have "oc = Fail" using x(4) True unfolding exit_shown_def by simp
      ultimately have f: "rests_on_out D I r F oc" using x(3) unfolding rests_on_out_def by blast
      show ?thesis by (rule that[OF r(1,2) x(1,2) _ _ conf]) (simp_all add: i f x(3))
    next
      case False
      then have f: "\<exists>J \<in> set (parts F) - {I}. fst (\<Omega> J) = Some oc" "\<forall>R \<in> set (arbs F). cited F R (says F R oc) (\<Delta> R)"
        using x(4) unfolding exit_shown_def by (metis (no_types, lifting))+
      obtain K where K: "K \<in> set (parts F) - {I}" "fst (\<Omega> K) = Some oc" using f(1) by blast
      have "\<exists>E c h. backed D I r F K E c h (In F oc)" using om[OF K(1)] K(2) unfolding other_out_def by simp
      moreover have "dossier_certs F R (\<Delta> R) \<subseteq> cites I r" if "R \<in> set (arbs F)" for R
        using that unfolding rr cites.simps if_not_P[OF False] by blast
      ultimately have f: "rests_on_other D I r F oc" using f(2) K(1) x(3) unfolding rests_on_other_def by blast
      show ?thesis by (rule that[OF r(1,2) x(1,2) _ _ conf]) (simp_all add: i f x(3))
    qed
  qed
qed

lemma application_rests_final:
  assumes "\<not> may_exit F" "on_chain I \<kappa> D" "mach.holds_at D h (carries (In F oc)) \<or> mach.holds_at D h (carries (Exited F oc))"
  obtains r where "r \<in> set (requests (chain D ! h))" "h < length (chain D)" "I \<in> set (parts F)" "rests_on_final D I r F oc" "wf_founding F"
proof (rule application_rests[OF assms(2,3)])
  fix r assume a: "r \<in> set (requests (chain D ! h))" "h < length (chain D)" "I \<in> set (parts F)" "wf_founding F"
    "emits r = Some (In F oc) \<and> rests_on_final D I r F oc
      \<or> emits r = Some (Exited F oc) \<and> (rests_on_out D I r F oc \<or> rests_on_other D I r F oc)"
  have "rests_on_final D I r F oc" using a(5) assms(1) unfolding rests_on_out_def rests_on_other_def by simp
  then show thesis using that a(1-4) by simp
qed

lemma commit_rests_on_locks:
  assumes "on_chain I \<kappa> D" "mach.holds_at D h (carries (In F Com)) \<or> mach.holds_at D h (carries (Exited F Com))"
  obtains k r where "r \<in> set (requests (chain D ! k))" "k < length (chain D)" "I \<in> set (parts F)"
      "\<forall>J \<in> set (parts F). \<exists>E c h. backed D I r F J E c h (Locked F)"
proof (rule application_rests[OF assms])
  assume i: "I \<in> set (parts F)" and l: "Com = Com \<Longrightarrow> \<exists>k r' \<Lambda>. r' = Confirm F \<Lambda> \<and> k < length (chain D) \<and> r' \<in> set (requests (chain D ! k))
        \<and> (\<forall>J \<in> set (parts F). \<exists>E c h. backed D I r' F J E c h (Locked F))"
  from l[OF refl] obtain k r' where "k < length (chain D)" "r' \<in> set (requests (chain D ! k))"
    "\<forall>J \<in> set (parts F). \<exists>E c h. backed D I r' F J E c h (Locked F)" by (elim exE conjE)
  then show thesis using that i by simp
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
  obtain D1 D2 where o: "on_chain R (rule F R) D1" "on_chain R (rule F R) D2"
    and h: "mach.holds_at D1 k (carries (says F R oc))" "mach.holds_at D2 k' (carries (says F R oc'))"
    using proposition_22b_accepted[OF R assms(3,2,1,4,5) b] proposition_22b_accepted[OF R assms(8,7,6,9,10) b'] by blast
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
    using application_rests_final[OF assms(1) D] .
  obtain r' where r': "r' \<in> set (requests (chain D' ! h'))" "h' < length (chain D')" "J \<in> set (parts F)" "rests_on_final D' J r' F oc'"
    using application_rests_final[OF assms(1) D'] .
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
  obtain h r where r: "r \<in> set (requests (chain D ! h))" "h < length (chain D)" "I \<in> set (parts F)"
      "\<forall>J \<in> set (parts F). \<exists>E c h. backed D I r F J E c h (Locked F)"
    using commit_rests_on_locks[OF D] .
  obtain E c k where b: "backed D I r F J E c k (Locked F)" using r(4) J by blast
  have "\<exists>t. relies F I t J E c"
    using b recorded_relied[OF D(1)] on_chain_executes[OF D(1) r(2,1)] unfolding backed_def relies_def by blast
  then have ex: "\<exists>t. inst.exists_at J t c" unfolding relies_def using executes_exists[OF _ UnI1] by blast
  have "has_locked F J" if s: "anchored_for F J"
  proof -
    obtain D0 where o: "on_chain J (rule F J) D0" "mach.holds_at D0 k (carries (Locked F))"
      using proposition_22b_accepted[OF _ _ assms(1) D(1) r(2,1) b] r(3) s unfolding in_lane_def by blast
    have "lock (objects s' (obj F J)) = Some F"
      if L: "rseq J (genesis J) (l @ [(k, Lock F)]) s" "rseq J s l1 s'"
        "\<forall>(h, r) \<in> set l1. \<forall>oc. emits r \<noteq> Some (In F oc) \<and> emits r \<noteq> Some (Exited F oc)" for l l1 s s'
    proof -
      obtain s1 where "exec J k s1 (Lock F) = Some s" using rseq_last[OF L(1)] by blast
      then have "lock (objects s (obj F J)) = Some F" by (auto simp: Let_def split: if_split_asm)
      then show ?thesis using stays_locked[OF L(2) _ L(3)] by blast
    qed
    then show ?thesis unfolding has_locked_def using o by blast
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
  shows "\<exists>t. \<forall>i < length (chain D). \<forall>r \<in> set (requests (chain D ! i)). \<forall>(Y, \<kappa>', E, c) \<in> uses I r \<union> cites I r. inst.exists_at Y t c"
proof -
  let ?S = "\<Union>b \<in> set (chain D). \<Union>r \<in> set (requests b). uses I r \<union> cites I r"
  have "\<exists>t. \<forall>x \<in> ?S. inst.exists_at (fst x) t (snd (snd (snd x)))"
  proof (rule common_time)
    show "finite ?S" by (intro finite_UN_I finite_set finite_checked)
    fix x assume "x \<in> ?S"
    then obtain b r where b: "b \<in> set (chain D)" "r \<in> set (requests b)" "x \<in> uses I r \<union> cites I r" by blast
    moreover obtain i where "i < length (chain D)" "chain D ! i = b" using b(1) by (metis in_set_conv_nth)
    ultimately have "i < length (chain D)" "r \<in> set (requests (chain D ! i))" "x \<in> uses I r \<union> cites I r" by auto
    then show "\<exists>t. inst.exists_at (fst x) t (snd (snd (snd x)))"
      using on_chain_executes[OF assms] executes_exists by (metis prod.collapse)
  qed (use inst.exists_at_mono in blast)
  then obtain t where t: "\<forall>x \<in> ?S. inst.exists_at (fst x) t (snd (snd (snd x)))" ..
  have "\<forall>i < length (chain D). \<forall>r \<in> set (requests (chain D ! i)). \<forall>x \<in> uses I r \<union> cites I r. inst.exists_at (fst x) t (snd (snd (snd x)))"
    using t nth_mem by blast
  then show ?thesis by (intro exI[of _ t] allI impI ballI, unfold case_prod_beta) blast
qed

lemma backed_accepts:
  assumes "on_chain I (rule F I) D" "i < length (chain D)" "r \<in> set (requests (chain D ! i))" "backed D I r F X E c h st"
  shows "\<exists>t0. \<forall>t \<ge> t0. inst.records X t (rule F X) (recorded_on D X (rule F X))
     \<and> inst.accepts X t (rule F X) (recorded_on D X (rule F X)) (anchor F X) E c h (carries st)"
proof -
  obtain t0 where t0: "\<forall>i < length (chain D). \<forall>r \<in> set (requests (chain D ! i)). \<forall>(Y, \<kappa>', E, c) \<in> uses I r \<union> cites I r. inst.exists_at Y t0 c"
    using chain_certs_exist[OF assms(1)] by blast
  have rec: "inst.exists_at X t0 c1" if "recorded_on D X (rule F X) E1 c1 E2" for E1 c1 E2
    using that t0 unfolding recorded_on_def by fastforce
  have c: "inst.exists_at X t0 c" using assms(2-4) t0 rec unfolding backed_def by blast
  show ?thesis
    using rec c inst.exists_at_mono assms(4) unfolding inst.records_def inst.accepts_def backed_def recorded_on_def by blast
qed

text \<open>\<open>proven F X W st\<close>: from some time on there is a sequence \<open>W\<close> of handovers of \<open>X\<close> from the checkpoint, and under its end a certificate that covers \<open>st\<close>.
  Both what an instance accepted by (V2) and a dossier give this.\<close>

definition proven :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> (('m, 'd) entry \<Rightarrow> ('m, 'd) cert \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool)
    \<Rightarrow> ('x, 'm, 'd, 'o, 'w) stmt \<Rightarrow> bool" where
  "proven F X W st \<longleftrightarrow> (\<exists>E c h t0. \<forall>t \<ge> t0. inst.records X t (rule F X) W \<and> inst.accepts X t (rule F X) W (anchor F X) E c h (carries st))"

lemma backed_proven:
  "\<lbrakk>on_chain I (rule F I) D; i < length (chain D); r \<in> set (requests (chain D ! i)); backed D I r F X E c h st\<rbrakk>
     \<Longrightarrow> proven F X (recorded_on D X (rule F X)) st"
  unfolding proven_def using backed_accepts by blast

lemma chained_walked:
  "chained \<kappa> A l E \<Longrightarrow> inst.walked (\<lambda>E0 c E1. (E0, c, E1) \<in> set l) A E \<and> (\<forall>(E0, c, E1) \<in> set l. counts' \<kappa> E0 c \<and> closes' c E1)"
proof (induction l arbitrary: A)
  case Nil then show ?case using inst.walked_refl by simp
next
  case (Cons x l)
  obtain E0 c E1 where x: "x = (E0, c, E1)" by (cases x)
  have h: "E0 = A" "counts' \<kappa> E0 c" "closes' c E1" "chained \<kappa> E1 l E" using Cons.prems unfolding x chained.simps by blast+
  have w: "inst.walked (\<lambda>E0 c E1. (E0, c, E1) \<in> set l) E1 E" using Cons.IH[OF h(4)] by blast
  have "inst.walked (\<lambda>E0 c E1. (E0, c, E1) \<in> set (x # l)) E1 E"
    using w unfolding inst.walked_def by (rule rtranclp_mono[THEN predicate2D, rotated]) auto
  then have "inst.walked (\<lambda>E0 c E1. (E0, c, E1) \<in> set (x # l)) A E"
    by (rule inst.walked_first[where c = c, rotated]) (simp add: h(1) x)
  then show ?case using Cons.IH[OF h(4)] h(2,3) unfolding x by auto
qed

lemma cited_proven:
  assumes "on_chain I (rule F I) D" "i < length (chain D)" "r \<in> set (requests (chain D ! i))"
    and c: "cited F X st \<delta>" "dossier_certs F X \<delta> \<subseteq> cites I r"
  shows "proven F X (\<lambda>E c E'. (E, c, E') \<in> set (steps \<delta>)) st"
proof -
  obtain t0 where t0: "\<forall>i < length (chain D). \<forall>r \<in> set (requests (chain D ! i)). \<forall>(Y, \<kappa>', E, c) \<in> uses I r \<union> cites I r. inst.exists_at Y t0 c"
    using chain_certs_exist[OF assms(1)] by blast
  have e0: "inst.exists_at Y t0 c'" if "(Y, \<kappa>', E, c') \<in> dossier_certs F X \<delta>" for Y \<kappa>' E c' using t0 assms(2,3) c(2) that by blast
  have "(X, rule F X, last_entry \<delta>, last_cert \<delta>) \<in> dossier_certs F X \<delta>" by (simp add: dossier_certs_def)
  then have e: "inst.exists_at X t0 (last_cert \<delta>)" by (rule e0)
  have s: "inst.exists_at X t0 c'" if "(E, c', E') \<in> set (steps \<delta>)" for E c' E'
  proof -
    have "(X, rule F X, E, c') \<in> dossier_certs F X \<delta>" using that unfolding dossier_certs_def by force
    then show ?thesis by (rule e0)
  qed
  have w: "chained (rule F X) (anchor F X) (steps \<delta>) (last_entry \<delta>)" using c(1) unfolding cited_def by blast
  show ?thesis unfolding proven_def
  proof (intro exI allI impI)
    fix t assume "t0 \<le> t"
    then show "inst.records X t (rule F X) (\<lambda>E c E'. (E, c, E') \<in> set (steps \<delta>))
       \<and> inst.accepts X t (rule F X) (\<lambda>E c E'. (E, c, E') \<in> set (steps \<delta>)) (anchor F X) (last_entry \<delta>) (last_cert \<delta>) (at_height \<delta>) (carries st)"
      using chained_walked[OF w] c(1) inst.exists_at_mono[OF e] inst.exists_at_mono[OF s]
      unfolding inst.records_def inst.accepts_def cited_def mach.holds_at_def by blast
  qed
qed

text \<open>The general form. \<open>X\<close> is any instance. \<open>p\<close> is proven along \<open>W\<close> and \<open>q\<close> along \<open>W'\<close>, from one checkpoint by one rule. No assumption is made on \<open>X\<close>.
  Then there is an entry on one of the two sequences such that at least \<open>f + 1\<close> members of its roster signed messages \<open>M\<close> on which the judge
  convicts, and all of these members are corrupt.\<close>

definition convicted_on :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> (('m, 'd) entry \<Rightarrow> ('m, 'd) cert \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool)
    \<Rightarrow> (('m, 'd) entry \<Rightarrow> ('m, 'd) cert \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool) \<Rightarrow> (('x, 'm, 'd, 'o, 'w) block \<Rightarrow> bool)
    \<Rightarrow> (nat \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> bool) \<Rightarrow> (('x, 'm, 'd, 'o, 'w) block \<Rightarrow> bool)
    \<Rightarrow> (nat \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> bool" where
  "convicted_on F X W W' p rp q rq d \<longleftrightarrow> (\<exists>t E M S. (inst.walked W (anchor F X) E \<or> inst.walked W' (anchor F X) E)
     \<and> inst.signed_by X t E (bound (roster E) + 1) M S \<and> inst.signed_by X t E (inst.overlap (rule F X) E) M S
     \<and> mach.judged X p rp q rq d (epoch E) M \<and> S \<subseteq> corrupt X t (epoch E) \<inter> members (roster E))"

theorem evidence_across_instances:
  assumes sound: "wf_roster (roster (anchor F X))" "proper_rule (rule F X)"
    and p: "proven F X W p" and q: "proven F X W' q"
    and lv: "mach.leaves X (carries p) rp (carries q)" "mach.leaves X (carries q) rq (carries p) \<or> mach.apart_at X d (carries p) (carries q)"
    and pq: "mach.contradictory X (carries p) (carries q)"
  shows "convicted_on F X W W' (carries p) rp (carries q) rq d"
proof -
  let ?A = "anchor F X"
  obtain E c k t0 where t0: "\<forall>t \<ge> t0. inst.records X t (rule F X) W \<and> inst.accepts X t (rule F X) W ?A E c k (carries p)"
    using p unfolding proven_def by blast
  obtain E' c' k' t1 where t1: "\<forall>t \<ge> t1. inst.records X t (rule F X) W' \<and> inst.accepts X t (rule F X) W' ?A E' c' k' (carries q)"
    using q unfolding proven_def by blast
  let ?t = "max t0 t1"
  have a: "inst.records X ?t (rule F X) W" "inst.records X ?t (rule F X) W'"
    "inst.accepts X ?t (rule F X) W ?A E c k (carries p)" "inst.accepts X ?t (rule F X) W' ?A E' c' k' (carries q)" using t0 t1 by auto
  obtain E0 M S where o: "inst.walked W ?A E0 \<or> inst.walked W' ?A E0" "inst.signed_by X ?t E0 (inst.overlap (rule F X) E0) M S"
    "mach.judged X (carries p) rp (carries q) rq d (epoch E0) M"
    "S \<subseteq> corrupt X ?t (epoch E0) \<inter> members (roster E0)"
    using inst.evidence_across_rosters[OF a lv mach.contradictory_in_epochI[OF pq]] .
  have "wf_roster (roster E0)" using o(1) inst.walked_wf[OF _ a(1) sound(1)] inst.walked_wf[OF _ a(2) sound(1)] by blast
  then have "bound (roster E0) + 1 \<le> inst.overlap (rule F X) E0" using inst.overlap_bound[OF sound(2)] by blast
  then have "inst.signed_by X ?t E0 (bound (roster E0) + 1) M S" using o(2) unfolding inst.signed_by_def by linarith
  then show ?thesis unfolding convicted_on_def using o by blast
qed

text \<open>Lemma 24. Both outcomes of \<open>F\<close> are proven for the arbiter \<open>R\<close>. Then \<open>R\<close> has a convicted roster, whatever its rosters did.\<close>

theorem lemma_24:
  assumes F: "wf_founding F" and R: "R \<in> set (arbs F)" and p: "proven F R W (says F R Com)" "proven F R W' (says F R Fail)"
  shows "convicted_on F R W W' (carries (says F R Com)) (\<lambda>_. record_of F R Com) (carries (says F R Fail)) (\<lambda>_. record_of F R Fail) (deadline F)"
proof -
  have lv: "mach.leaves R (carries (says F R Fail)) (\<lambda>_. record_of F R Fail) (carries (says F R Com))
      \<or> mach.apart_at R (deadline F) (carries (says F R Com)) (carries (says F R Fail))"
    using endorsed_fail_leaves[of R F] decided_apart[of R F] unfolding says_def by (cases "R = hd (arbs F)") auto
  have wf: "wf_roster (roster (anchor F R))" "proper_rule (rule F R)" using F R unfolding wf_founding_def by auto
  show ?thesis using evidence_across_instances[OF wf p commit_leaves lv says_contradictory] .
qed

text \<open>The same for the pairs of a participant. For two locks the two transactions must follow \<open>X\<close> from one checkpoint by one rule.\<close>

theorem participant_pairs_across_rosters:
  assumes sound: "wf_roster (roster (anchor F X))" "proper_rule (rule F X)"
  shows "\<lbrakk>proven F X W (Out F); proven F X W' (In F oc)\<rbrakk>
      \<Longrightarrow> convicted_on F X W W' (carries (Out F)) (gone X F) (carries (In F oc)) (\<lambda>_. applied_here X F) 0"
    and "\<lbrakk>proven F X W (In F Com); proven F X W' (In F Fail)\<rbrakk>
      \<Longrightarrow> convicted_on F X W W' (carries (In F Com)) (\<lambda>_ s. ver F X < vers_at X F s) (carries (In F Fail)) (\<lambda>_ s. ver F X < vers_at X F s) 0"
    and "\<lbrakk>proven F X W (Locked F); proven F' X W' (Locked F'); F \<noteq> F'; obj F X = obj F' X; ver F X = ver F' X;
        anchor F' X = anchor F X; rule F' X = rule F X\<rbrakk>
      \<Longrightarrow> convicted_on F X W W' (carries (Locked F)) (\<lambda>_. held X F) (carries (Locked F')) (\<lambda>_. held X F') 0"
proof -
  show "convicted_on F X W W' (carries (Out F)) (gone X F) (carries (In F oc)) (\<lambda>_. applied_here X F) 0"
    if "proven F X W (Out F)" "proven F X W' (In F oc)"
    using evidence_across_instances[OF sound that out_leaves disjI1[OF in_leaves] out_in_contradictory] .
  show "convicted_on F X W W' (carries (In F Com)) (\<lambda>_ s. ver F X < vers_at X F s) (carries (In F Fail)) (\<lambda>_ s. ver F X < vers_at X F s) 0"
    if "proven F X W (In F Com)" "proven F X W' (In F Fail)"
    by (rule evidence_across_instances[OF sound that past_leaves disjI1[OF past_leaves] applied_contradictory(1)]) auto
  show "convicted_on F X W W' (carries (Locked F)) (\<lambda>_. held X F) (carries (Locked F')) (\<lambda>_. held X F') 0"
    if a: "proven F X W (Locked F)" "proven F' X W' (Locked F')" "F \<noteq> F'" "obj F X = obj F' X" "ver F X = ver F' X"
      "anchor F' X = anchor F X" "rule F' X = rule F X"
  proof -
    have q: "proven F X W' (Locked F')" using a(2,6,7) unfolding proven_def by simp
    show ?thesis
      by (rule evidence_across_instances[OF sound a(1) q locked_leaves disjI1[OF locked_leaves] locked_contradictory]) (use a in auto)
  qed
qed

text \<open>\<open>roster_convicted R\<close>: at least \<open>f + 1\<close> members of one roster of \<open>R\<close> are corrupt and signed what convicts them.\<close>

definition roster_convicted :: "'x \<Rightarrow> bool" where
  "roster_convicted R \<longleftrightarrow> (\<exists>t (E :: ('m, 'd) entry) S. S \<subseteq> members (roster E) \<and> bound (roster E) + 1 \<le> card S \<and> S \<subseteq> corrupt R t (epoch E)
     \<and> (\<forall>m \<in> S. mach.guilty R (epoch E) (set (sent R t (epoch E) m))))"

lemma convicted_roster:
  assumes "convicted_on F X W W' (carries p) rp (carries q) rq d" "mach.contradictory X (carries p) (carries q)"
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
  obtain r where r: "r \<in> set (requests (chain D ! h))" "h < length (chain D)" "I \<in> set (parts F)" "rests_on_final D I r F Com" "wf_founding F"
    using application_rests_final[OF assms(1) D] .
  obtain r' where r': "r' \<in> set (requests (chain D' ! h'))" "h' < length (chain D')" "J \<in> set (parts F)" "rests_on_final D' J r' F Fail" "wf_founding F"
    using application_rests_final[OF assms(1) D'] .
  show "roster_convicted R"
  proof -
    obtain E c k where b: "backed D I r F R E c k (says F R Com)" using r(4) R unfolding rests_on_final_def by blast
    obtain E' c' k' where b': "backed D' J r' F R E' c' k' (says F R Fail)" using r'(4) R unfolding rests_on_final_def by blast
    show ?thesis
      using convicted_roster[OF lemma_24[OF r(5) R backed_proven[OF D(1) r(2,1) b] backed_proven[OF D'(1) r'(2,1) b']] says_contradictory] .
  qed
qed

end

end
