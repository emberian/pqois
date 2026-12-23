(* The rule for convicted arbiters. Where a request needs a receipt of an arbiter for an outcome, an unsigned receipt will do if a conviction of this arbiter comes with it.
   Such an execution is an execution of the protocol in which the convicted arbiter, which is unsafe, has signed these receipts. *)
theory Convictions
  imports Sealed
begin

section \<open>The newest entry of a walk\<close>

context lanes
begin

definition tame :: "('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> bool" where
  "tame s \<longleftrightarrow> (\<forall>X \<kappa>. finite {E. succs s X \<kappa> E \<noteq> None} \<and> (\<forall>E E'. succs s X \<kappa> E = Some E' \<longrightarrow> epoch E' = Suc (epoch E) \<and> wf_roster (roster E')))"

lemma exec_tame: "\<lbrakk>exec I h s r = Some s'; tame s\<rbrakk> \<Longrightarrow> tame s'"
  unfolding tame_def
proof (intro allI)
  fix X \<kappa> assume e: "exec I h s r = Some s'"
    and t: "\<forall>X \<kappa>. finite {E. succs s X \<kappa> E \<noteq> None} \<and> (\<forall>E E'. succs s X \<kappa> E = Some E' \<longrightarrow> epoch E' = Suc (epoch E) \<and> wf_roster (roster E'))"
  have "{E. succs s' X \<kappa> E \<noteq> None} \<subseteq> {E. succs s X \<kappa> E \<noteq> None} \<union> {E. \<exists>c E'. r = Record X \<kappa> E c E'}"
  proof
    fix E assume "E \<in> {E. succs s' X \<kappa> E \<noteq> None}"
    then show "E \<in> {E. succs s X \<kappa> E \<noteq> None} \<union> {E. \<exists>c E'. r = Record X \<kappa> E c E'}" using exec_succs[OF e, of X \<kappa> E] by auto
  qed
  moreover have "finite {E. \<exists>c E'. r = Record X \<kappa> E c E'}" by (cases r) auto
  ultimately have "finite {E. succs s' X \<kappa> E \<noteq> None}" using t by (meson finite_UnI finite_subset)
  moreover have "epoch E' = Suc (epoch E) \<and> wf_roster (roster E')" if s: "succs s' X \<kappa> E = Some E'" for E E'
    using exec_succs[OF e, of X \<kappa> E]
  proof
    assume "succs s' X \<kappa> E = succs s X \<kappa> E" then show ?thesis using t s by simp
  next
    assume "\<exists>c E1. r = Record X \<kappa> E c E1 \<and> succs s' X \<kappa> E = Some E1 \<and> counts' \<kappa> E c \<and> closes' c E1"
    then show ?thesis using s unfolding mach.counts_def mach.closes_def by auto
  qed
  ultimately show "finite {E. succs s' X \<kappa> E \<noteq> None} \<and> (\<forall>E E'. succs s' X \<kappa> E = Some E' \<longrightarrow> epoch E' = Suc (epoch E) \<and> wf_roster (roster E'))" by blast
qed

lemma rseq_tame: "\<lbrakk>rseq I s l s'; tame s\<rbrakk> \<Longrightarrow> tame s'"
  by (induction rule: rseq.induct) (auto intro: exec_tame)

lemma catches_up_tame: "\<lbrakk>catches_up F I s s'; tame s\<rbrakk> \<Longrightarrow> tame s'"
  unfolding catches_up_def by (induction rule: rtranclp_induct) (use exec_tame in blast)+

lemma newest:
  assumes D: "on_chain V (rule F V) D" "catches_up F V (state D) s" and A: "wf_roster (roster A)"
  shows "\<exists>E. walks s X \<kappa> A E \<and> succs s X \<kappa> E = None \<and> wf_roster (roster E)"
proof -
  have "tame (genesis V)" unfolding tame_def using first_records by simp
  then have t: "tame s" using catches_up_tame[OF D(2)] rseq_tame[OF on_chain_seq[OF D(1)]] by blast
  let ?S = "{E. walks s X \<kappa> A E}"
  have "\<exists>E \<in> ?S. succs s X \<kappa> E = None"
  proof (rule ccontr)
    assume n: "\<not> ?thesis"
    then have "?S \<subseteq> {E. succs s X \<kappa> E \<noteq> None}" by auto
    then have f: "finite ?S" using t finite_subset unfolding tame_def by blast
    have "A \<in> ?S" unfolding walks_def by simp
    then have ne: "epoch ` ?S \<noteq> {}" by blast
    have "Max (epoch ` ?S) \<in> epoch ` ?S" using f ne by (intro Max_in) auto
    then obtain E where E: "E \<in> ?S" "epoch E = Max (epoch ` ?S)" by auto
    have "succs s X \<kappa> E \<noteq> None" using n E(1) by auto
    then obtain E' where E': "succs s X \<kappa> E = Some E'" by auto
    then have "E' \<in> ?S" using E(1) unfolding walks_def by (auto intro: rtranclp.rtrancl_into_rtrancl)
    then have "epoch E' \<le> Max (epoch ` ?S)" using f by simp
    then show False using t E' E(2) unfolding tame_def by force
  qed
  then obtain E where E: "walks s X \<kappa> A E" "succs s X \<kappa> E = None" by blast
  have "wf_roster (roster E)" using E(1) unfolding walks_def
    by (cases rule: rtranclp.cases) (use A t in \<open>auto simp: tame_def\<close>)
  then show ?thesis using E by blast
qed

end

section \<open>Executions with convictions\<close>

text \<open>The signatures and the corrupted members, as in \<open>lanes\<close>, without the check of the certificates in a request.\<close>

locale signed_lanes = lane_machine chain state
  for chain :: "'d \<Rightarrow> ('x, 'm, 'd, 'o, 'w) block list"
    and state :: "'d \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state" +
  fixes sent :: "'x \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'm \<Rightarrow> ('d \<times> 'd) list"
    and corrupt :: "'x \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'm set"
    and first :: "'x \<Rightarrow> ('m, 'd) entry"
  assumes sent_grows: "t \<le> t' \<Longrightarrow> set (sent X t e m) \<subseteq> set (sent X t' e m)"
    and corrupt_grows: "t \<le> t' \<Longrightarrow> corrupt X t e \<subseteq> corrupt X t' e"
    and honest_follows: "m \<notin> corrupt X t e \<Longrightarrow> machine.follows chain state (block_step X) named e (sent X t e m)"
    and first_empty: "chain (start (first X)) = []"
    and first_records: "succs (state (start (first X))) Y \<kappa> E = None"
    and first_free: "lock (objects (state (start (first X))) x) = None"
    and first_undecided: "committed (state (start (first X))) = {}" "endorsed (state (start (first X))) F = None"
begin

sublocale inst: instance_run chain state "block_step X" named "sent X" "corrupt X" for X
  using sent_grows corrupt_grows honest_follows by unfold_locales

text \<open>A conviction of \<open>Y\<close> from its checkpoint in \<open>F\<close>, on certificates that exist at time \<open>t\<close>.\<close>

definition convicted_by :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> nat \<Rightarrow> bool" where
  "convicted_by F Y t \<longleftrightarrow> (\<exists>E c c'. inst.entries (\<lambda>t' E c. t' \<le> t \<and> inst.real Y (rule F Y) t' E c) (anchor F Y) E
     \<and> inst.real Y (rule F Y) t E c \<and> inst.real Y (rule F Y) t E c' \<and> mach.guilty Y (epoch E) {(start E, cdig c), (start E, cdig c')})"

abbreviation convictable :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> bool" where
  "convictable F Y \<equiv> inst.convictable Y (rule F Y) (anchor F Y)"

lemma convicted_by_convictable: "convicted_by F Y t \<Longrightarrow> convictable F Y"
proof -
  have "inst.entries (\<lambda>t' E c. t' \<le> t \<and> inst.real Y (rule F Y) t' E c) (anchor F Y) E \<Longrightarrow> inst.entries (inst.real Y (rule F Y)) (anchor F Y) E" for E
    by (induction rule: inst.entries.induct) (auto intro: inst.entries_base inst.entries_next[where K = "inst.real Y (rule F Y)"])
  then show "convicted_by F Y t \<Longrightarrow> convictable F Y" unfolding convicted_by_def inst.convictable_def by blast
qed

text \<open>A digest that no honest member may sign convicts alone: an arbiter that certifies an outcome in a block that is not valid, for instance a commit without receipts of the confirmations.\<close>

lemma invalid_digest_convicts:
  assumes "inst.entries (inst.real Y (rule F Y)) (anchor F Y) E" "inst.real Y (rule F Y) t E c" "\<not> mach.proper_digest Y (epoch E) (start E) (cdig c)"
  shows "convictable F Y"
proof -
  have "mach.guilty Y (epoch E) {(start E, cdig c), (start E, cdig c)}" unfolding mach.guilty_def using mach.follows_proper assms(3) by blast
  then show ?thesis unfolding inst.convictable_def using assms(1,2) by blast
qed

definition erasing :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> bool" where
  "erasing F X \<longleftrightarrow> inst.steady X (rule F X) (first X) \<and> inst.true_entry X (rule F X) (first X) (anchor F X) \<and> inst.erases X"

theorem erasing_not_convictable: "erasing F X \<Longrightarrow> \<not> convictable F X"
  by (rule inst.covered_not_convictable[where ?E0.0 = "first X"])
    (use inst.steady_erasing_covered in \<open>auto simp: erasing_def inst.real_def\<close>)

end

text \<open>The places of a request in which a receipt of the arbiter \<open>Y\<close> for an outcome stands.\<close>

fun slot :: "('x, 'm, 'd, 'o, 'w) request \<Rightarrow> 'x \<Rightarrow> (('x, 'm, 'd, 'o, 'w) founding \<times> ('m, 'd) entry \<times> ('m, 'd) cert) set" where
  "slot (Apply F oc \<Phi>) Y = {(F, E, c) | E c h. Y \<in> set (arbs F) \<and> \<Phi> Y = By_Cert E c h}"
| "slot (Endorse F oc \<Psi> \<Theta>) Y = {(F, E, c) | E c h. Y \<in> set (arbs F) \<and> \<Psi> Y = By_Cert E c h}"
| "slot _ _ = {}"

text \<open>\<open>blank Y t e m\<close>: the unsigned receipts that name \<open>m\<close> as a signer for \<open>Y\<close>, up to time \<open>t\<close>. An honest member checks every certificate in a request as before, except that a receipt
  of an arbiter for an outcome may be unsigned if a conviction of the arbiter comes with it.\<close>

locale convicting_lanes = signed_lanes chain state sent corrupt first
  for chain :: "'d \<Rightarrow> ('x, 'm, 'd, 'o, 'w) block list"
    and state :: "'d \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state"
    and sent :: "'x \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'm \<Rightarrow> ('d \<times> 'd) list"
    and corrupt :: "'x \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'm set"
    and first :: "'x \<Rightarrow> ('m, 'd) entry" +
  fixes blank :: "'x \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'm \<Rightarrow> ('d \<times> 'd) list"
  assumes blanks_grow: "t \<le> t' \<Longrightarrow> set (blank Y t e m) \<subseteq> set (blank Y t' e m)"
    and blank_convicted: "x \<in> set (blank Y t e m) \<Longrightarrow> \<exists>F. Y \<in> set (arbs F) \<and> convicted_by F Y t"
    and honest_checks: "\<lbrakk>m \<notin> corrupt X t e; (H, D) \<in> set (sent X t e m); length (chain H) \<le> i; i < length (chain D);
        r \<in> set (requests (chain D ! i)); (Y, \<kappa>, E, c) \<in> uses X r \<union> cites X r\<rbrakk>
        \<Longrightarrow> (\<forall>m' \<in> signers c. (chead c, cdig c) \<in> set (sent Y t (cepoch c) m'))
          \<or> (\<exists>F. (F, E, c) \<in> slot r Y \<and> convicted_by F Y t \<and> (\<forall>m' \<in> signers c. (chead c, cdig c) \<in> set (blank Y t (cepoch c) m')))"
begin

definition excused :: "'x \<Rightarrow> bool" where
  "excused Y \<longleftrightarrow> (\<exists>t e m. blank Y t e m \<noteq> [])"

definition sent' :: "'x \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'm \<Rightarrow> ('d \<times> 'd) list" where
  "sent' Y t e m = sent Y t e m @ blank Y t e m"

definition corrupt' :: "'x \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'm set" where
  "corrupt' Y t e = (if excused Y then UNIV else corrupt Y t e)"

lemma unexcused: "\<not> excused Y \<Longrightarrow> sent' Y = sent Y" "\<not> excused Y \<Longrightarrow> corrupt' Y = corrupt Y"
  unfolding excused_def sent'_def corrupt'_def by (auto intro!: ext)

text \<open>The execution of the protocol without the rule in which convicted arbiters have signed the blanks.\<close>

sublocale w: lanes chain state sent' corrupt' first
proof
  show "set (sent' X t e m) \<subseteq> set (sent' X t' e m)" if "t \<le> t'" for t t' X e m
    using sent_grows[OF that] blanks_grow[OF that] unfolding sent'_def by fastforce
  show "corrupt' X t e \<subseteq> corrupt' X t' e" if "t \<le> t'" for t t' X e
    using corrupt_grows[OF that] unfolding corrupt'_def by simp
  show "machine.follows chain state (block_step X) named e (sent' X t e m)" if "m \<notin> corrupt' X t e" for m X t e
  proof -
    have "\<not> excused X" using that unfolding corrupt'_def by auto
    then show ?thesis using honest_follows that unexcused by metis
  qed
  fix m X t e H D i r Y \<kappa> E c
  assume a: "m \<notin> corrupt' X t e" "(H, D) \<in> set (sent' X t e m)" "length (chain H) \<le> i" "i < length (chain D)"
    "r \<in> set (requests (chain D ! i))" "(Y, \<kappa>, E, c) \<in> uses X r \<union> cites X r"
  have "\<not> excused X" using a(1) unfolding corrupt'_def by auto
  then have "m \<notin> corrupt X t e" "(H, D) \<in> set (sent X t e m)" using a(1,2) unexcused by metis+
  from honest_checks[OF this a(3-6)] show "\<forall>m' \<in> signers c. (chead c, cdig c) \<in> set (sent' Y t (cepoch c) m')" unfolding sent'_def by auto
qed (rule first_empty first_records first_free first_undecided)+

text \<open>A conviction counts from the checkpoint in the descriptor for which it is used. An instance of \<open>F\<close> that was excused in any transaction is convicted from its checkpoint in \<open>F\<close>
  as well. This excludes a transaction with a false checkpoint of a safe arbiter in which a correct instance accepted a conviction from that false checkpoint.\<close>

definition sound_excuses :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> bool" where
  "sound_excuses F \<longleftrightarrow> (\<forall>Y \<in> w.in_lane F. excused Y \<longrightarrow> convictable F Y)"

lemma sound_if_true_anchors:
  assumes "\<And>F' Y t. \<lbrakk>Y \<in> w.in_lane F; Y \<in> set (arbs F'); convicted_by F' Y t\<rbrakk> \<Longrightarrow> rule F' Y = rule F Y \<and> anchor F' Y = anchor F Y"
  shows "sound_excuses F"
  unfolding sound_excuses_def
proof (intro ballI impI)
  fix Y assume Y: "Y \<in> w.in_lane F" "excused Y"
  then obtain t e m x where "x \<in> set (blank Y t e m)" unfolding excused_def by (metis last_in_set)
  then obtain F' where F': "Y \<in> set (arbs F')" "convicted_by F' Y t" using blank_convicted by blast
  show "convictable F Y" using convicted_by_convictable[OF F'(2)] assms[OF Y(1) F'] by simp
qed

lemma erasing_unexcused: "\<lbrakk>sound_excuses F; Y \<in> w.in_lane F; erasing F Y\<rbrakk> \<Longrightarrow> \<not> excused Y"
  unfolding sound_excuses_def using erasing_not_convictable by blast

lemma erasing_transfer: "\<not> excused Y \<Longrightarrow> w.erasing F Y \<longleftrightarrow> erasing F Y"
  unfolding w.erasing_def w.S1_def erasing_def by (simp add: unexcused)

lemma convicted_transfer: "\<not> excused Y \<Longrightarrow> w.convicted F Y \<longleftrightarrow> convictable F Y"
  by (simp add: unexcused)

lemma erasing_w: "\<lbrakk>sound_excuses F; Y \<in> w.in_lane F; erasing F Y\<rbrakk> \<Longrightarrow> w.erasing F Y"
  using erasing_unexcused erasing_transfer by blast

section \<open>Agreement and validity\<close>

theorem agreement_with_convictions:
  assumes "\<not> may_exit F" and s: "sound_excuses F" and R: "R \<in> set (arbs F)" "erasing F R"
    and I: "I \<in> set (parts F)" "erasing F I" "w.applies F I oc" and J: "J \<in> set (parts F)" "erasing F J" "w.applies F J oc'"
  shows "oc = oc'"
proof -
  have L: "R \<in> w.in_lane F" "I \<in> w.in_lane F" "J \<in> w.in_lane F" using R(1) I(1) J(1) unfolding w.in_lane_def by simp_all
  note e = erasing_w[OF s L(1) R(2)] erasing_w[OF s L(2) I(2)] erasing_w[OF s L(3) J(2)]
  show ?thesis using w.agreement_erasing[OF assms(1) R(1) e(1) _ I(3) _ J(3)] e(2,3) unfolding w.erasing_def w.S1_def by blast
qed

theorem validity_with_convictions:
  assumes s: "sound_excuses F" and I: "I \<in> set (parts F)" "erasing F I" "w.applies F I Com" and J: "J \<in> set (parts F)" "erasing F J"
  shows "w.has_locked F J"
proof -
  have L: "I \<in> w.in_lane F" "J \<in> w.in_lane F" using I(1) J(1) unfolding w.in_lane_def by simp_all
  note e = erasing_w[OF s L(1) I(2)] erasing_w[OF s L(2) J(2)]
  show ?thesis using w.validity_erasing[OF _ I(3) J(1) e(2)] e(1) unfolding w.erasing_def w.S1_def by blast
qed

section \<open>Termination\<close>

text \<open>Anybody can write an unsigned receipt: for every entry of a convicted arbiter that a correct instance can reach, and every outcome, there is a digest of a block on top of the entry.\<close>

definition supplied :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> bool" where
  "supplied F \<longleftrightarrow> (\<forall>R \<in> set (arbs F). convictable F R \<longrightarrow> (\<forall>E oc. wf_roster (roster E) \<and> w.inst.entries (w.inst.real R (rule F R)) (anchor F R) E
     \<longrightarrow> (\<exists>t c h. counts' (rule F R) E c \<and> length (chain (start E)) \<le> h
     \<and> mach.holds_at (cdig c) h (carries (says F R oc)) \<and> (\<forall>m \<in> signers c. (chead c, cdig c) \<in> set (blank R t (cepoch c) m)))))"

lemma convicted_lasting:
  assumes wf: "wf_founding F" and su: "supplied F" and R: "R \<in> set (arbs F)" "convictable F R"
  shows "w.lasting F V R (says F R oc)"
  unfolding w.lasting_def
proof (intro allI impI, elim conjE)
  fix D s assume D: "w.on_chain V (rule F V) D" "w.catches_up F V (state D) s"
  have A: "wf_roster (roster (anchor F R))" using wf R(1) unfolding wf_founding_def by blast
  have "\<exists>\<rho>. w.ok F s'' R (says F R oc) \<rho>" if u: "w.catches_up F V s s''" for s''
  proof -
    obtain E where E: "walks s'' R (rule F R) (anchor F R) E" "succs s'' R (rule F R) E = None" "wf_roster (roster E)"
      using w.newest[OF D(1) w.catches_up_trans[OF D(2) u] A] by blast
    have "w.inst.entries (w.inst.real R (rule F R)) (anchor F R) E"
      using w.walks_real[OF E(1)] w.catches_up_knows_real[OF w.catches_up_trans[OF D(2) u] w.on_chain_knows_real[OF D(1)]] by blast
    note E3 = conjI[OF E(3) this]
    obtain t c h where c: "counts' (rule F R) E c" "length (chain (start E)) \<le> h" "mach.holds_at (cdig c) h (carries (says F R oc))"
      "\<forall>m \<in> signers c. (chead c, cdig c) \<in> set (blank R t (cepoch c) m)" using su R E3 unfolding supplied_def by blast
    have "w.inst.exists_at R t c" using c(4) unfolding w.inst.exists_at_def sent'_def by auto
    then have "w.ok F s'' R (says F R oc) (By_Cert E c h)" using E(1,2) c(1-3) unfolding w.ok_def mach.holds_at_def by auto
    then show ?thesis by blast
  qed
  then show "\<exists>s'. w.catches_up F V s s' \<and> (\<forall>s''. w.catches_up F V s' s'' \<longrightarrow> (\<exists>\<rho>. w.ok F s'' R (says F R oc) \<rho>))" using w.catches_up_refl by blast
qed

lemma convicted_answers:
  assumes "wf_founding F" "supplied F" "R \<in> set (arbs F)" "convictable F R"
  shows "w.answers F R"
  unfolding w.answers_def
proof
  assume "\<exists>oc. \<forall>Q \<in> w.before F R. w.stands F Q oc"
  then obtain oc where oc: "\<forall>Q \<in> w.before F R. w.stands F Q oc" by blast
  note l = convicted_lasting[OF assms]
  show "\<exists>oc. (\<forall>Q \<in> w.before F R. w.stands F Q oc) \<and> w.stands F R oc"
  proof (cases "w.before F R = {}")
    case True
    have "w.stands F R Fail" unfolding w.stands_def using l by simp
    then show ?thesis unfolding True by blast
  next
    case False
    then obtain Q where "Q \<in> w.before F R" by (meson equals0I)
    then have "oc = Com \<longrightarrow> w.all_provable F" using oc unfolding w.stands_def by blast
    then have "w.stands F R oc" unfolding w.stands_def using l by blast
    then show ?thesis using oc by blast
  qed
qed

lemma faces:
  assumes wf: "wf_founding F" and su: "supplied F" and s: "sound_excuses F" and Q: "Q \<in> set (arbs F)"
  shows "w.one_face F Q"
proof (cases "convictable F Q")
  case True then show ?thesis unfolding w.one_face_def using convicted_lasting[OF wf su Q] by blast
next
  case False
  have "Q \<in> w.in_lane F" using Q unfolding w.in_lane_def by simp
  then have "\<not> excused Q" using s False unfolding sound_excuses_def by blast
  then show ?thesis using w.innocent_one_face convicted_transfer False by blast
qed

text \<open>A safe and live arbiter answers, whatever the arbiters before it do.\<close>

theorem erasing_answers:
  assumes wf: "wf_founding F" and fr: "w.fresh F" and su: "supplied F" and s: "sound_excuses F"
    and R: "R \<in> set (arbs F)" "erasing F R" "w.live_for F R"
    and d: "R = hd (arbs F) \<Longrightarrow> \<exists>D. w.on_chain R (rule F R) D \<and> deadline F \<le> length (chain D)"
  shows "w.answers F R"
proof -
  have "R \<in> w.in_lane F" using R(1) unfolding w.in_lane_def by simp
  then have sf: "w.safe_for F R" using w.erasing_safe erasing_w[OF s _ R(2)] by blast
  show ?thesis
  proof (cases "R = hd (arbs F)")
    case True
    obtain D where "w.on_chain R (rule F R) D" "deadline F \<le> length (chain D)" using d[OF True] by blast
    then show ?thesis using w.safe_first_answers[OF wf fr True sf R(3)] by blast
  next
    case False
    then have "R \<in> set (tl (arbs F))" using R(1) by (cases "arbs F") auto
    moreover have "\<forall>Q \<in> w.before F R. w.one_face F Q" using faces[OF wf su s] set_takeWhileD by metis
    ultimately show ?thesis using w.safe_later_answers[OF wf fr _ sf R(3)] by blast
  qed
qed

text \<open>Every arbiter is convicted, or is safe and live, or answers without being safe. Then a live participant that erases its keys and has locked applies an outcome. Of the other participants
  nothing is assumed, and nothing of validator sets that have retired. What is left to block is an arbiter that is not convicted and does not answer.\<close>

theorem termination_with_convictions:
  assumes ne: "\<not> may_exit F" and wf: "wf_founding F" and fr: "w.fresh F" and su: "supplied F" and s: "sound_excuses F"
    and A: "\<forall>R \<in> set (arbs F). convictable F R \<or> w.answers F R \<or> erasing F R \<and> w.live_for F R"
    and d: "erasing F (hd (arbs F)) \<Longrightarrow> \<exists>D. w.on_chain (hd (arbs F)) (rule F (hd (arbs F))) D \<and> deadline F \<le> length (chain D)"
    and I: "I \<in> set (parts F)" "erasing F I" "w.live_for F I" "w.on_chain I (rule F I) D1" "mach.holds_at D1 k (carries (Locked F))"
  shows "\<exists>oc. w.evident F I (In F oc)"
proof (rule w.termination_erasing[OF ne wf fr _ I(1) _ I(3-5)])
  show "w.erasing F I" using erasing_w[OF s _ I(2)] I(1) unfolding w.in_lane_def by simp
  show "\<forall>R \<in> set (arbs F). w.answers F R"
    using A convicted_answers[OF wf su] erasing_answers[OF wf fr su s] d by blast
qed

end

end
