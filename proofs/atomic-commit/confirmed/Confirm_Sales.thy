(* Theorem 13(b) with confirmations: how many lanes can commit on one version of one object. *)
theory Confirm_Sales
  imports Confirm_Agreement Atomic_Commit_Rosters.Thresholds
begin

context lanes
begin

text \<open>\<open>lock_receipt F I E c h\<close>: \<open>c\<close> certifies under the entry \<open>E\<close> that \<open>I\<close> locked for \<open>F\<close>, in a block of the epoch of \<open>E\<close>.\<close>

definition lock_receipt :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> ('m, 'd) entry \<Rightarrow> ('m, 'd) cert \<Rightarrow> nat \<Rightarrow> bool" where
  "lock_receipt F I E c h \<longleftrightarrow> counts' (rule F I) E c \<and> (\<exists>t. inst.exists_at I t c) \<and> length (chain (start E)) \<le> h
     \<and> mach.holds_at (cdig c) h (carries (Locked F))"

text \<open>The lanes in \<open>L\<close> name one object of \<open>I\<close> at one version, all locks for them are made by the roster \<open>R\<close> in the epoch \<open>e\<close>, the threshold is \<open>k\<close> in
  each, and \<open>B\<close> are the members of \<open>R\<close> that are ever corrupted. In each lane some steady participant applies \<open>Com\<close>. Nothing is assumed about \<open>I\<close> but \<open>b < k\<close>,
  and nothing about the arbiters. The lanes may allow the exit.\<close>

theorem theorem_13b_lanes:
  assumes L: "finite L" "\<And>F. F \<in> L \<Longrightarrow> I \<in> set (parts F) \<and> obj F I = x \<and> ver F I = v \<and> rule F I R = k"
    and one: "\<And>F E c h. \<lbrakk>F \<in> L; lock_receipt F I E c h\<rbrakk> \<Longrightarrow> roster E = R \<and> epoch E = e"
    and com: "\<And>F. F \<in> L \<Longrightarrow> \<exists>J. steady_in F J \<and> applies F J Com"
    and B: "finite (members R)" "B \<subseteq> members R" "\<And>t. corrupt I t e \<inter> members R \<subseteq> B" "card B < k"
  shows "card L \<le> (size_of R - card B) div (k - card B)"
proof -
  have "\<exists>E c h. lock_receipt F I E c h" if F: "F \<in> L" for F
  proof -
    obtain J where J: "steady_in F J" "applies F J Com" using com[OF F] by blast
    show ?thesis using bspec[OF theorem_6_validity[OF J]] L(2)[OF F] unfolding lock_receipt_def by blast
  qed
  then obtain E c h where r: "\<And>F. F \<in> L \<Longrightarrow> lock_receipt F I (E F) (c F) (h F)" by metis
  have ex: "\<exists>t. \<forall>F \<in> L. inst.exists_at I t (c F)"
    by (rule common_time[OF L(1)]) (use r lock_receipt_def inst.exists_at_mono in blast)+
  then obtain t where t: "\<And>F. F \<in> L \<Longrightarrow> inst.exists_at I t (c F)" by blast
  have of: "inst.of_roster e R k (c F)" "length (chain (chead (c F))) \<le> h F" "mach.holds_at (cdig (c F)) (h F) (carries (Locked F))"
    if F: "F \<in> L" for F
    using r[OF F] one[OF F r[OF F]] L(2)[OF F] unfolding lock_receipt_def inst.of_roster_def mach.counts_def by auto
  show ?thesis
  proof (rule disjoint_honest_signers[OF B(1,2,4) L(1), where S = "\<lambda>F. signers (c F)"])
    show "signers (c F) \<subseteq> members R \<and> k \<le> card (signers (c F))" if "F \<in> L" for F
      using of(1)[OF that] unfolding inst.of_roster_def by blast
    show "signers (c F) \<inter> signers (c F') \<subseteq> B" if F: "F \<in> L" "F' \<in> L" "F \<noteq> F'" for F F'
    proof -
      have "mach.contradictory I (carries (Locked F)) (carries (Locked F'))"
        by (rule locked_contradictory) (use F L(2) in auto)
      then have "signers (c F) \<inter> signers (c F') \<subseteq> corrupt I t e"
        using inst.lemma_2_contradiction_convicts(2)[OF B(1), where e = e and k = k and k' = k and c = "c F" and c' = "c F'" and t = t and X = I
              and P = "carries (Locked F)" and Q = "carries (Locked F')" and h = "h F" and h' = "h F'"]
          of F t mach.contradictory_in_epochI by blast
      moreover have "signers (c F) \<subseteq> members R" using of(1)[OF F(1)] unfolding inst.of_roster_def by blast
      ultimately show ?thesis using B(3)[of t] by blast
    qed
  qed
qed

end

end
