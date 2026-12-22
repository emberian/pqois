(* The two conditions on a threshold, each necessary and sufficient, and what happens without sound numbers. *)
theory Thresholds
  imports Instances
begin

lemma two_quorums:
  assumes "finite M" "k \<le> card M"
  obtains S S' where "S \<subseteq> M" "S' \<subseteq> M" "card S = k" "card S' = k" "card (S \<inter> S') = 2 * k - card M"
proof -
  obtain S where S: "S \<subseteq> M" "card S = k" using assms by (meson obtain_subset_with_card_n)
  have fS: "finite S" using S assms finite_subset by blast
  have cM: "card (M - S) = card M - k" using S fS by (simp add: card_Diff_subset)
  show ?thesis
  proof (cases "k \<le> card M - k")
    case True
    then obtain S' where "S' \<subseteq> M - S" "card S' = k" using cM by (metis obtain_subset_with_card_n)
    then show ?thesis using that[of S S'] S True by (metis Diff_disjoint Diff_subset Int_commute card.empty diff_is_0_eq
      disjoint_iff_not_equal inf.orderE inf_bot_right inf_assoc mult_2 le_diff_conv2 assms(2) subset_trans)
  next
    case False
    then obtain T where T: "T \<subseteq> S" "card T = 2 * k - card M" using S(2) by (metis obtain_subset_with_card_n assms(2)
        diff_le_self le_diff_conv mult_2 add_le_cancel_left)
    let ?S' = "(M - S) \<union> T"
    have "card ?S' = (card M - k) + (2 * k - card M)"
      using T fS cM assms(1) by (subst card_Un_disjoint) (auto intro: finite_subset)
    then have "card ?S' = k" using False assms(2) by linarith
    moreover have "S \<inter> ?S' = T" using T by blast
    ultimately show ?thesis using that[of S ?S'] S T by auto
  qed
qed

text \<open>Agreement in one epoch: two certificates share a member outside any set of \<open>b\<close> corrupt ones, if and only if
  \<open>b \<le> 2\<kappa> - n - 1\<close>.\<close>

theorem agreement_threshold:
  assumes "finite M" "k \<le> card M" "b \<le> card M"
  shows "(\<forall>B S S'. B \<subseteq> M \<and> card B \<le> b \<and> S \<subseteq> M \<and> S' \<subseteq> M \<and> k \<le> card S \<and> k \<le> card S' \<longrightarrow> \<not> S \<inter> S' \<subseteq> B)
     \<longleftrightarrow> b + card M + 1 \<le> 2 * k" (is "?L \<longleftrightarrow> ?R")
proof
  assume ?R
  show ?L
  proof (intro allI impI notI, elim conjE)
    fix B S S' assume a: "B \<subseteq> M" "card B \<le> b" "S \<subseteq> M" "S' \<subseteq> M" "k \<le> card S" "k \<le> card S'" "S \<inter> S' \<subseteq> B"
    have "k + k \<le> card (S \<inter> S') + card M" using shared_signers[OF assms(1) a(3-6)] .
    moreover have "card (S \<inter> S') \<le> card B" using a assms(1) by (meson card_mono finite_subset)
    ultimately show False using a(2) \<open>?R\<close> by linarith
  qed
next
  assume l: ?L
  show ?R
  proof (rule ccontr)
    assume "\<not> ?R"
    then have b: "2 * k - card M \<le> b" by linarith
    obtain S S' where s: "S \<subseteq> M" "S' \<subseteq> M" "card S = k" "card S' = k" "card (S \<inter> S') = 2 * k - card M"
      using two_quorums[OF assms(1,2)] .
    have "S \<inter> S' \<subseteq> M" "card (S \<inter> S') \<le> b" "k \<le> card S" "k \<le> card S'" using s b by auto
    then show False using l s(1,2) by blast
  qed
qed

text \<open>Conviction: two certificates always share at least \<open>j\<close> members, if and only if \<open>j \<le> 2\<kappa> - n\<close>.\<close>

theorem conviction_threshold:
  assumes "finite M" "k \<le> card M"
  shows "(\<forall>S S'. S \<subseteq> M \<and> S' \<subseteq> M \<and> k \<le> card S \<and> k \<le> card S' \<longrightarrow> j \<le> card (S \<inter> S')) \<longleftrightarrow> j \<le> 2 * k - card M"
proof
  assume l: "\<forall>S S'. S \<subseteq> M \<and> S' \<subseteq> M \<and> k \<le> card S \<and> k \<le> card S' \<longrightarrow> j \<le> card (S \<inter> S')"
  obtain S S' where "S \<subseteq> M" "S' \<subseteq> M" "card S = k" "card S' = k" "card (S \<inter> S') = 2 * k - card M"
    using two_quorums[OF assms] .
  then show "j \<le> 2 * k - card M" using l by (metis order_refl)
next
  assume j: "j \<le> 2 * k - card M"
  show "\<forall>S S'. S \<subseteq> M \<and> S' \<subseteq> M \<and> k \<le> card S \<and> k \<le> card S' \<longrightarrow> j \<le> card (S \<inter> S')"
  proof (intro allI impI, elim conjE)
    fix S S' assume "S \<subseteq> M" "S' \<subseteq> M" "k \<le> card S" "k \<le> card S'"
    from shared_signers[OF assms(1) this] show "j \<le> card (S \<inter> S')" using j by linarith
  qed
qed

text \<open>So conviction of \<open>f + 1\<close> and agreement with \<open>f\<close> corrupt members are one condition, and a rule that is proper gives it
  for every roster with sound numbers.\<close>

corollary proper_rule_meets_both:
  assumes "proper_rule \<kappa>" "wf_roster R"
  shows "bound R + size_of R + 1 \<le> 2 * \<kappa> R" "bound R + 1 \<le> 2 * \<kappa> R - size_of R"
  using assms unfolding proper_rule_def wf_roster_def by fastforce+

text \<open>The quorum rule needs exactly the soundness of the numbers.\<close>

corollary sound_numbers_needed:
  assumes "finite (members R)" "quorum R \<le> size_of R"
  shows "(\<forall>S S'. S \<subseteq> members R \<and> S' \<subseteq> members R \<and> quorum R \<le> card S \<and> quorum R \<le> card S' \<longrightarrow> bound R + 1 \<le> card (S \<inter> S'))
     \<longleftrightarrow> wf_roster R"
  unfolding conviction_threshold[OF assms] wf_roster_def using assms by auto

text \<open>If the size is a number that the hand-off states and nobody counts, soundness of the stated numbers gives nothing: seven
  members, stated size 4, quorum 3, bound 1, and two quorums without a common member.\<close>

theorem stated_size_must_be_counted:
  "\<exists>(M :: nat set) S S' n q f. q \<le> n \<and> f + 1 \<le> 2 * q - n \<and> finite M \<and> n < card M
     \<and> S \<subseteq> M \<and> S' \<subseteq> M \<and> card S = q \<and> card S' = q \<and> S \<inter> S' = {}"
  by (rule exI[of _ "{0,1,2,3,4,5,6}"], rule exI[of _ "{0,1,2}"], rule exI[of _ "{3,4,5}"],
      rule exI[of _ 4], rule exI[of _ 3], rule exI[of _ 1]) simp

section \<open>Theorem 13(b): how many lanes one roster can sell one version to\<close>

text \<open>Certificates of one roster at threshold \<open>k\<close>, any two of which share only corrupt members: at most
  \<open>(n - b) / (k - b)\<close> of them.\<close>

theorem disjoint_honest_signers:
  assumes "finite M" "B \<subseteq> M" "card B < k" "finite L"
    and "\<And>a. a \<in> L \<Longrightarrow> S a \<subseteq> M \<and> k \<le> card (S a)"
    and "\<And>a a'. \<lbrakk>a \<in> L; a' \<in> L; a \<noteq> a'\<rbrakk> \<Longrightarrow> S a \<inter> S a' \<subseteq> B"
  shows "card L \<le> (card M - card B) div (k - card B)"
proof -
  have fB: "finite B" using assms(1,2) finite_subset by blast
  have "card L * (k - card B) \<le> (\<Sum>a \<in> L. card (S a - B))"
  proof (rule sum_bounded_below[where K = "k - card B", of L "\<lambda>a. card (S a - B)", simplified])
    fix a assume "a \<in> L"
    then have "k \<le> card (S a)" using assms(5) by blast
    then show "k - card B \<le> card (S a - B)" using diff_card_le_card_Diff[OF fB, of "S a"] by linarith
  qed
  also have "\<dots> = card (\<Union>a \<in> L. S a - B)"
    using assms(1,4,5,6) by (subst card_UN_disjoint) (auto intro: finite_subset, blast)
  also have "\<dots> \<le> card (M - B)" using assms(1,5) by (intro card_mono) auto
  also have "\<dots> = card M - card B" using assms(2) fB by (simp add: card_Diff_subset)
  finally show ?thesis using assms(3) by (simp add: less_eq_div_iff_mult_less_eq)
qed

context instance_run
begin

text \<open>One roster in one epoch certifies for each \<open>a \<in> L\<close> a statement \<open>P a\<close> made in that epoch, at threshold \<open>k\<close>, and any two of these statements
  are contradictory, as locks of one version for different lanes are. If \<open>b < k\<close> of its members are corrupt, \<open>L\<close> has at most
  \<open>(n - b) / (k - b)\<close> elements.\<close>

theorem theorem_13b:
  assumes "finite (members R)" "finite L" "card (corrupt t e \<inter> members R) < k"
    and c: "\<And>a. a \<in> L \<Longrightarrow> of_roster e R k (c a) \<and> exists_at t (c a) \<and> holds_at (cdig (c a)) (h a) (P a)
        \<and> length (chain (chead (c a))) \<le> h a"
    and "\<And>a a'. \<lbrakk>a \<in> L; a' \<in> L; a \<noteq> a'\<rbrakk> \<Longrightarrow> contradictory_in_epoch (P a) (P a')"
  shows "card L \<le> (size_of R - card (corrupt t e \<inter> members R)) div (k - card (corrupt t e \<inter> members R))"
proof (rule disjoint_honest_signers[OF assms(1) _ assms(3,2), where S = "\<lambda>a. signers (c a)"])
  show "signers (c a) \<subseteq> members R \<and> k \<le> card (signers (c a))" if "a \<in> L" for a
    using c[OF that] unfolding of_roster_def by blast
  show "signers (c a) \<inter> signers (c a') \<subseteq> corrupt t e \<inter> members R" if "a \<in> L" "a' \<in> L" "a \<noteq> a'" for a a'
    using lemma_2_contradiction_convicts(2)[OF assms(1), of e k "c a" k "c a'" t "P a" "P a'" "h a" "h a'"]
      c[OF that(1)] c[OF that(2)] assms(5)[OF that] unfolding of_roster_def by blast
qed blast

end

end
