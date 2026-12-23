(* Key erasure at a handover. A validator that has erased the keys of an epoch before its signature on the closing digest leaves signs nothing more in the
   epoch, whoever holds its state later. Then every certificate of the epoch, whenever it is made, is for a digest on the chain that the handover closed. *)
theory Closed_Epochs
  imports Atomic_Commit_Rosters.Evidence
begin

context instance_run
begin

section \<open>The erasure hypothesis\<close>

text \<open>A member that signs the closing digest of epoch \<open>e\<close> while it is honest signs no other message of this epoch afterwards, also if it is corrupted later. The keys of
  the epoch are erased before that signature leaves. Nothing else is assumed: a member that never signed the closing digest keeps its keys, and so does a member that
  was corrupt when it signed; a corrupt set may withhold everything; and within the epoch a member that is corrupted can sign at every later height.\<close>

definition erases :: bool where
  "erases \<longleftrightarrow> (\<forall>m e t t' H D. (H, D) \<in> set (sent t e m) \<and> m \<notin> corrupt t e \<and> t \<le> t' \<and> hands (last (chain D)) \<noteq> {}
     \<longrightarrow> set (sent t' e m) = set (sent t e m))"

lemma below_closing:
  assumes f: "follows e L" and i: "(H, D) \<in> set L" "(H, D0) \<in> set L" and h: "hands (last (chain D0)) \<noteq> {}"
  shows "proper_digest e H D" "prefix (chain D) (chain D0)"
proof -
  show p: "proper_digest e H D" using follows_proper[OF f i(1)] .
  show "prefix (chain D) (chain D0)"
    using follows_comparable(2)[OF f i] nothing_after_hand_off[OF follows_proper[OF f i(2)] h p] by auto
qed

text \<open>The handover has a certificate with at least \<open>q\<close> signers, and a verifier asks for \<open>k\<close>. At most \<open>k + q - n - 1\<close> members were corrupt when the handover was certified. The members that
  did not sign it are counted: up to \<open>n - q\<close> honest ones keep their keys and can be corrupted later.\<close>

theorem closed_epoch:
  assumes er: erases and fin: "finite (members (roster E))"
    and c0: "exists_at t0 c0" "cepoch c0 = epoch E" "chead c0 = start E" "signers c0 \<subseteq> members (roster E)" "q \<le> card (signers c0)" "hands (last (chain (cdig c0))) \<noteq> {}"
    and c: "exists_at t c" "cepoch c = epoch E" "chead c = start E" "signers c \<subseteq> members (roster E)" "k \<le> card (signers c)"
    and b: "card (corrupt t0 (epoch E) \<inter> members (roster E)) + size_of (roster E) + 1 \<le> k + q"
  shows "proper_digest (epoch E) (start E) (cdig c)" "prefix (chain (cdig c)) (chain (cdig c0))"
proof -
  have "\<exists>m \<in> signers c \<inter> signers c0. m \<notin> corrupt t0 (epoch E)"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then have "signers c \<inter> signers c0 \<subseteq> corrupt t0 (epoch E) \<inter> members (roster E)" using c(4) by blast
    then have "card (signers c \<inter> signers c0) \<le> card (corrupt t0 (epoch E) \<inter> members (roster E))" using fin by (intro card_mono) auto
    moreover have "k + q \<le> card (signers c \<inter> signers c0) + size_of (roster E)" by (rule shared_signers[OF fin c(4) c0(4) c(5) c0(5)])
    ultimately show False using b by linarith
  qed
  then obtain m where m: "m \<in> signers c" "m \<in> signers c0" "m \<notin> corrupt t0 (epoch E)" by blast
  let ?L = "sent t0 (epoch E) m"
  have i0: "(start E, cdig c0) \<in> set ?L" using c0(1-3) m(2) unfolding exists_at_def by auto
  have "(start E, cdig c) \<in> set (sent (max t t0) (epoch E) m)"
    using exists_at_mono[OF c(1), of "max t t0"] c(2,3) m(1) unfolding exists_at_def by auto
  moreover have "set (sent (max t t0) (epoch E) m) = set ?L" using er i0 m(3) c0(6) unfolding erases_def by (meson max.cobounded2)
  ultimately have "(start E, cdig c) \<in> set ?L" by simp
  from below_closing[OF honest[OF m(3)] this i0 c0(6)]
  show "proper_digest (epoch E) (start E) (cdig c)" "prefix (chain (cdig c)) (chain (cdig c0))" .
qed

text \<open>With a threshold above the quorum a set keeps after its handover only a part of the margin that it had while it was active. For 100 members, quorum 67 and threshold 80 it is
  safe with 59 corrupt members, and closed for ever with 46.\<close>

lemma margin_after_handover:
  "b + 100 + 1 \<le> 2 * (80 :: nat) \<longleftrightarrow> b \<le> 59" "b + 100 + 1 \<le> 80 + (67 :: nat) \<longleftrightarrow> b \<le> 46"
  by auto

section \<open>Certificates that are covered\<close>

text \<open>What the arguments about a followed instance need of a certificate: its digest is on the chain of one that existed while the validator set was safe. The certificate itself may be made
  late, by members that did not sign the handover.\<close>

definition covered :: "'m rule \<Rightarrow> ('m, 'd) entry \<Rightarrow> ('m, 'd) cert \<Rightarrow> bool" where
  "covered \<kappa> E c \<longleftrightarrow> proper_digest (epoch E) (start E) (cdig c) \<and> (\<exists>t c0. timely \<kappa> t E c0 \<and> prefix (chain (cdig c)) (chain (cdig c0)))"

lemma timely_covered: "timely \<kappa> t E c \<Longrightarrow> covered \<kappa> E c"
  unfolding covered_def using linked_pair(1)[OF linked_timely entries_base, of \<kappa> t E c t c] by blast

lemma covered_closes:
  assumes "covered \<kappa> E c" "counts \<kappa> E c" "closes c E'"
  shows "\<exists>t c0. timely \<kappa> t E c0 \<and> closes c0 E'"
proof -
  obtain t c0 where c0: "timely \<kappa> t E c0" "prefix (chain (cdig c)) (chain (cdig c0))" and p: "proper_digest (epoch E) (start E) (cdig c)"
    using assms(1) unfolding covered_def by blast
  have p0: "proper_digest (epoch E) (start E) (cdig c0)" using linked_pair(1)[OF linked_timely entries_base c0(1) c0(1)] .
  have "hands (last (chain (cdig c))) \<noteq> {}" using assms(3) unfolding closes_def by auto
  then have "cdig c = cdig c0" using nothing_after_hand_off[OF p _ p0 c0(2)] by blast
  moreover have "cepoch c0 = cepoch c" using c0(1) assms(2) unfolding timely_def counts_def by simp
  ultimately have "closes c0 E'" using assms(3) unfolding closes_def by metis
  then show ?thesis using c0(1) by blast
qed

text \<open>(S1) and erasure: every certificate that ever exists under a true entry is covered. This is what (S2) is used for, and (S2) is not needed.\<close>

theorem steady_erasing_covered:
  assumes st: "steady \<kappa> E0" and er: erases and E: "true_entry \<kappa> E0 E" and c: "exists_at t c" "counts \<kappa> E c"
  shows "covered \<kappa> E c"
proof (cases "\<exists>t1. closed_by \<kappa> E t1")
  case False
  then have "safe \<kappa> E t" using st E unfolding steady_def serves_def by blast
  then show ?thesis using c timely_covered unfolding timely_def by blast
next
  case True
  define t0 where "t0 = (LEAST t. closed_by \<kappa> E t)"
  have cl: "closed_by \<kappa> E t0" unfolding t0_def using True by (rule LeastI_ex)
  have "serves \<kappa> E t0" unfolding serves_def t0_def using not_less_Least by blast
  then have s: "safe \<kappa> E t0" using st E unfolding steady_def by blast
  obtain c0 E' where c0: "exists_at t0 c0" "counts \<kappa> E c0" "closes c0 E'" using cl unfolding closed_by_def by blast
  have h: "hands (last (chain (cdig c0))) \<noteq> {}" using c0(3) unfolding closes_def by auto
  have b: "card (corrupt t0 (epoch E) \<inter> members (roster E)) + size_of (roster E) + 1 \<le> \<kappa> (roster E) + \<kappa> (roster E)" using s unfolding safe_def by simp
  have a: "finite (members (roster E))" "cepoch c0 = epoch E" "chead c0 = start E" "signers c0 \<subseteq> members (roster E)" "\<kappa> (roster E) \<le> card (signers c0)"
    "cepoch c = epoch E" "chead c = start E" "signers c \<subseteq> members (roster E)" "\<kappa> (roster E) \<le> card (signers c)"
    using c0(2) c(2) unfolding counts_def by auto
  note cc = closed_epoch[OF er a(1) c0(1) a(2-5) h c(1) a(6-9) b]
  moreover have "timely \<kappa> t0 E c0" using c0 s unfolding timely_def by blast
  ultimately show ?thesis unfolding covered_def by blast
qed

section \<open>Convictions\<close>

text \<open>\<open>real \<kappa>\<close>: certificates that exist, at any time. A conviction from the anchor \<open>A\<close>: an entry that is reached from \<open>A\<close> by handovers that exist, and two certificates under it that no
  honest member can have signed both. The two may be one certificate for a digest that is not valid. Two forks, two handovers, a chain that goes on after a handover and two
  contradictory statements in one epoch are of this kind (\<open>guilty_two_chains\<close>, \<open>guilty_past_hand_off\<close>, \<open>guilty_contradictory\<close>).\<close>

definition real :: "'m rule \<Rightarrow> ('m, 'd) uses" where
  "real \<kappa> t E c \<longleftrightarrow> exists_at t c \<and> counts \<kappa> E c"

definition convictable :: "'m rule \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool" where
  "convictable \<kappa> A \<longleftrightarrow> (\<exists>E t c t' c'. entries (real \<kappa>) A E \<and> real \<kappa> t E c \<and> real \<kappa> t' E c'
     \<and> guilty (epoch E) {(start E, cdig c), (start E, cdig c')})"

lemma real_true:
  assumes "\<And>E t c. \<lbrakk>true_entry \<kappa> E0 E; real \<kappa> t E c\<rbrakk> \<Longrightarrow> covered \<kappa> E c" and A: "true_entry \<kappa> E0 A"
  shows "entries (real \<kappa>) A E \<Longrightarrow> true_entry \<kappa> E0 E"
proof (induction rule: entries.induct)
  case (entries_next E t c E')
  have "counts \<kappa> E c" using entries_next.hyps(2) unfolding real_def by blast
  from covered_closes[OF assms(1)[OF entries_next.IH entries_next.hyps(2)] this entries_next.hyps(3)]
  obtain t0 c0 where "timely \<kappa> t0 E c0" "closes c0 E'" by blast
  then show ?case using entries.entries_next[of "timely \<kappa>" E0 E t0 c0 E'] entries_next.IH by blast
qed (rule A)

lemma proper_pair_innocent:
  assumes "proper_digest e H D" "proper_digest e H D'" "prefix (chain D) (chain D') \<or> prefix (chain D') (chain D)"
  shows "\<not> guilty e {(H, D), (H, D')}"
proof -
  have "follows e [(H, D), (H, D')] \<or> follows e [(H, D'), (H, D)]" using assms unfolding follows_def by auto
  then show ?thesis unfolding guilty_def by force
qed

theorem covered_not_convictable:
  assumes "\<And>E t c. \<lbrakk>true_entry \<kappa> E0 E; real \<kappa> t E c\<rbrakk> \<Longrightarrow> covered \<kappa> E c" "true_entry \<kappa> E0 A"
  shows "\<not> convictable \<kappa> A"
proof
  assume "convictable \<kappa> A"
  then obtain E t c t' c' where a: "entries (real \<kappa>) A E" "real \<kappa> t E c" "real \<kappa> t' E c'" "guilty (epoch E) {(start E, cdig c), (start E, cdig c')}"
    unfolding convictable_def by blast
  have E: "true_entry \<kappa> E0 E" using real_true[OF assms a(1)] .
  obtain t1 c1 t2 c2 where c: "proper_digest (epoch E) (start E) (cdig c)" "timely \<kappa> t1 E c1" "prefix (chain (cdig c)) (chain (cdig c1))"
    "proper_digest (epoch E) (start E) (cdig c')" "timely \<kappa> t2 E c2" "prefix (chain (cdig c')) (chain (cdig c2))"
    using assms(1)[OF E a(2)] assms(1)[OF E a(3)] unfolding covered_def by blast
  have "prefix (chain (cdig c1)) (chain (cdig c2)) \<or> prefix (chain (cdig c2)) (chain (cdig c1))"
    using linked_pair(2)[OF linked_timely entries_base c(2,5)] .
  then have "prefix (chain (cdig c)) (chain (cdig c')) \<or> prefix (chain (cdig c')) (chain (cdig c))"
    using c(3,6) by (metis prefix_order.trans prefix_same_cases)
  then show False using proper_pair_innocent[OF c(1,4)] a(4) by blast
qed

text \<open>Without a conviction the certificates that exist behave as if the instance were safe.\<close>

lemma innocent_pair:
  assumes n: "\<not> convictable \<kappa> A" and E: "entries (real \<kappa>) A E" and c: "real \<kappa> t E c" "real \<kappa> t' E c'"
  shows "\<lbrakk>closes c E1\<rbrakk> \<Longrightarrow> prefix (chain (cdig c')) (chain (cdig c))"
    and "\<lbrakk>closes c E1; closes c' E2\<rbrakk> \<Longrightarrow> E1 = E2"
proof -
  have "\<not> guilty (epoch E) {(start E, cdig c), (start E, cdig c')}" using n E c unfolding convictable_def by blast
  then obtain L where f: "follows (epoch E) L" and i: "(start E, cdig c) \<in> set L" "(start E, cdig c') \<in> set L" unfolding guilty_def by auto
  have p: "proper_digest (epoch E) (start E) (cdig c)" using follows_proper[OF f i(1)] .
  show l: "prefix (chain (cdig c')) (chain (cdig c))" if "closes c E1"
    by (rule below_closing(2)[OF f i(2,1)]) (use that in \<open>auto simp: closes_def\<close>)
  show "E1 = E2" if cl: "closes c E1" "closes c' E2"
  proof -
    have "prefix (chain (cdig c)) (chain (cdig c'))" by (rule below_closing(2)[OF f i]) (use cl(2) in \<open>auto simp: closes_def\<close>)
    moreover have "hands (last (chain (cdig c))) \<noteq> {}" using cl(1) unfolding closes_def by auto
    ultimately have D: "cdig c = cdig c'" using nothing_after_hand_off[OF p _ follows_proper[OF f i(2)]] by blast
    obtain bs where bs: "bs \<noteq> []" "chain (cdig c) = chain (start E) @ bs"
      and r: "run (epoch E) (length (chain (start E))) (state (start E)) bs = Some (state (cdig c))" using p unfolding proper_digest_def epoch_seq_def by auto
    have "last (chain (cdig c)) \<in> set bs" using bs by simp
    then obtain h s s' where "step (epoch E) h s (last (chain (cdig c))) = Some s'" using run_step_of r by blast
    then have "(epoch E1, roster E1) = (epoch E2, roster E2)" using one_hand_off cl D unfolding closes_def by metis
    then show ?thesis using cl D unfolding closes_def by (simp add: entry.expand)
  qed
qed

end

end
