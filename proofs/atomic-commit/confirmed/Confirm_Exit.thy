(* The cooperative termination with confirmations: Theorem 25(a) and (b). *)
theory Confirm_Exit
  imports Confirm_Agreement
begin

context lanes
begin

text \<open>\<open>of_chain D I F K st\<close>: on the chain \<open>D\<close>, \<open>I\<close> accepted the statement \<open>st\<close> of \<open>K\<close>.\<close>

definition of_chain :: "'d \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) stmt \<Rightarrow> bool" where
  "of_chain D I F K st \<longleftrightarrow> (\<exists>h r E c k. h < length (chain D) \<and> r \<in> set (requests (chain D ! h)) \<and> backed D I r F K E c k st)"

lemma of_chain_on:
  assumes "of_chain D I F K st" "anchored_for F K" "I \<in> set (parts F)" "steady_in F I" "on_chain I (rule F I) D"
  shows "\<exists>D' k. on_chain K (rule F K) D' \<and> mach.holds_at D' k (carries st)"
  using assms proposition_22b_accepted[OF assms(2) _ assms(4,5)] unfolding of_chain_def in_lane_def backed_def by blast

lemma of_chain_proven: "\<lbrakk>of_chain D I F K st; on_chain I (rule F I) D\<rbrakk> \<Longrightarrow> \<exists>W. proven F K W st"
  unfolding of_chain_def using backed_proven by blast

text \<open>The three ways to an outcome.\<close>

lemma ways:
  assumes D: "on_chain I (rule F I) D" and a: "mach.holds_at D h (carries (In F oc)) \<or> mach.holds_at D h (carries (Exited F oc))"
  obtains (own) r where "mach.holds_at D h (carries (In F oc))" "I \<in> set (parts F)" "wf_founding F" "h < length (chain D)"
      "r \<in> set (requests (chain D ! h))" "rests_on_final D I r F oc"
    | (outs) "oc = Fail" "I \<in> set (parts F)" "wf_founding F" "mach.holds_at D h (carries (Exited F oc))"
      "\<And>K. K \<in> set (parts F) - {I} \<Longrightarrow> of_chain D I F K (Out F)"
    | (other) K where "K \<in> set (parts F) - {I}" "I \<in> set (parts F)" "wf_founding F" "mach.holds_at D h (carries (Exited F oc))"
      "of_chain D I F K (In F oc)" "\<And>R. R \<in> set (arbs F) \<Longrightarrow> \<exists>W. proven F R W (says F R oc)"
proof (rule application_rests[OF D a])
  fix r assume r: "r \<in> set (requests (chain D ! h))" "h < length (chain D)" "wf_founding F" "I \<in> set (parts F)"
    and c: "emits r = Some (In F oc) \<and> rests_on_final D I r F oc
      \<or> emits r = Some (Exited F oc) \<and> (rests_on_out D I r F oc \<or> rests_on_other D I r F oc)"
  have h: "mach.holds_at D h (carries st)" if "emits r = Some st" for st
    using that r(1,2) unfolding mach.holds_at_def carries_def by blast
  from c consider "emits r = Some (In F oc)" "rests_on_final D I r F oc" | "emits r = Some (Exited F oc)" "rests_on_out D I r F oc"
    | "emits r = Some (Exited F oc)" "rests_on_other D I r F oc" by blast
  then show thesis
  proof cases
    case 1 then show thesis using own[OF h[OF 1(1)] r(4,3,2,1)] by blast
  next
    case 2
    have "of_chain D I F K (Out F)" if "K \<in> set (parts F) - {I}" for K
      using 2(2) that r(1,2) unfolding rests_on_out_def of_chain_def by blast
    moreover have "oc = Fail" using 2(2) unfolding rests_on_out_def by blast
    ultimately show thesis using outs[OF _ r(4,3) h[OF 2(1)]] by blast
  next
    case 3
    then obtain K where K: "K \<in> set (parts F) - {I}" "of_chain D I F K (In F oc)"
      using r(1,2) unfolding rests_on_other_def of_chain_def by blast
    have "\<exists>W. proven F R W (says F R oc)" if "R \<in> set (arbs F)" for R
    proof -
      obtain \<delta> where "cited F R (says F R oc) \<delta>" "dossier_certs F R \<delta> \<subseteq> cites I r" using 3(2) \<open>R \<in> set (arbs F)\<close> unfolding rests_on_other_def by blast
      from cited_proven[OF D r(2,1) this] show ?thesis by blast
    qed
    then show thesis using other[OF K(1) r(4,3) h[OF 3(1)] K(2)] by blast
  qed
qed

lemma final_proven:
  "\<lbrakk>on_chain I (rule F I) D; h < length (chain D); r \<in> set (requests (chain D ! h)); rests_on_final D I r F oc; R \<in> set (arbs F)\<rbrakk>
     \<Longrightarrow> \<exists>W. proven F R W (says F R oc)"
  unfolding rests_on_final_def using backed_proven by blast

text \<open>Theorem 25(b): \<open>I\<close> applied \<open>Fail\<close> and \<open>J\<close> applied \<open>Com\<close>. Either both outcomes are proven for every arbiter, or \<open>I\<close> accepted
  \<open>Out\<close> of some participant \<open>K\<close> of which \<open>J\<close> accepted \<open>In(Com)\<close>, or which is \<open>J\<close> itself with \<open>In(Com)\<close> on its own chain. If the exit of \<open>J\<close> was
  on an \<open>In(Com)\<close> of \<open>I\<close>, then \<open>I\<close> certified \<open>In(Com)\<close> besides its own \<open>Exited(Fail)\<close>.\<close>

theorem theorem_25b:
  assumes "steady_in F I" "applies F I Fail" "steady_in F J" "applies F J Com"
  obtains (arbiters) "wf_founding F" "\<And>R. R \<in> set (arbs F) \<Longrightarrow> (\<exists>W. proven F R W (says F R Com)) \<and> (\<exists>W. proven F R W (says F R Fail))"
    | (itself) D D' h' where "wf_founding F" "on_chain I (rule F I) D" "of_chain D I F J (Out F)" "on_chain J (rule F J) D'"
        "mach.holds_at D' h' (carries (In F Com))" "I \<in> set (parts F)"
    | (another) K D D' h where "wf_founding F" "K \<in> set (parts F) - {J}" "on_chain I (rule F I) D" "on_chain J (rule F J) D'"
        "of_chain D' J F K (In F Com)" "K \<noteq> I \<Longrightarrow> of_chain D I F K (Out F)" "mach.holds_at D h (carries (Exited F Fail))"
        "I \<in> set (parts F)" "J \<in> set (parts F)"
proof -
  obtain D h where D: "on_chain I (rule F I) D" "mach.holds_at D h (carries (In F Fail)) \<or> mach.holds_at D h (carries (Exited F Fail))"
    using appliesE[OF assms(1,2)] .
  obtain D' h' where D': "on_chain J (rule F J) D'" "mach.holds_at D' h' (carries (In F Com)) \<or> mach.holds_at D' h' (carries (Exited F Com))"
    using appliesE[OF assms(3,4)] .
  have ne: "I \<noteq> J" using theorem_3_one_outcome[OF assms(1,2)] assms(4) by blast
  have c: "\<exists>W. proven F R W (says F R Com)" if "R \<in> set (arbs F)" for R
    using D'(1,2)
  proof (cases rule: ways)
    case (own r) then show ?thesis using final_proven[OF D'(1) own(4,5,6) that] by blast
  qed (use that in simp_all)
  from D show ?thesis
  proof (cases rule: ways)
    case (own r)
    then show ?thesis using arbiters[OF own(3)] c final_proven[OF D(1) own(4,5,6)] by blast
  next
    case (other K)
    then show ?thesis using arbiters[OF other(3)] c by blast
  next
    case outs
    note o = outs
    from D' show ?thesis
    proof (cases rule: ways)
      case (own r)
      then show ?thesis using itself[OF own(3) D(1) o(5) D'(1) own(1) o(2)] ne by blast
    next
      case (other K)
      have "of_chain D I F K (Out F)" if "K \<noteq> I" using o(5) other(1) that by blast
      then show ?thesis using another[OF other(3,1) D(1) D'(1) other(5) _ o(4,2) other(2)] by blast
    qed simp
  qed
qed

text \<open>With both participants safe for the transaction, as in the paper, the last case is about a third participant and the middle case does not occur.\<close>

corollary theorem_25b_safe:
  assumes I: "safe_for F I" "applies F I Fail" and J: "safe_for F J" "applies F J Com"
  shows "wf_founding F \<and> ((\<forall>R \<in> set (arbs F). (\<exists>W. proven F R W (says F R Com)) \<and> (\<exists>W. proven F R W (says F R Fail)))
    \<or> (\<exists>K D D'. K \<in> set (parts F) - {I, J} \<and> on_chain I (rule F I) D \<and> on_chain J (rule F J) D'
        \<and> of_chain D I F K (Out F) \<and> of_chain D' J F K (In F Com)))"
proof -
  have s: "steady_in F I" "steady_in F J" and a: "anchored_for F I" "anchored_for F J" using I J unfolding safe_for_iff by auto
  show ?thesis
    using s(1) I(2) s(2) J(2)
  proof (cases rule: theorem_25b)
    case arbiters then show ?thesis by blast
  next
    case (itself D D' h')
    obtain D2 k where "on_chain J (rule F J) D2" "mach.holds_at D2 k (carries (Out F))"
      using of_chain_on[OF itself(3) a(2) itself(6) s(1) itself(2)] by blast
    then have False using on_chain_contradictory[OF _ itself(4) out_in_contradictory _ itself(5)] by blast
    then show ?thesis ..
  next
    case (another K D D' h)
    have "K \<noteq> I"
    proof
      assume k: "K = I"
      obtain D2 j where "on_chain I (rule F I) D2" "mach.holds_at D2 j (carries (In F Com))"
        using of_chain_on[OF another(5) _ another(9) s(2) another(4)] a(1) k by blast
      then show False using on_chain_contradictory[OF another(3) _ exited_in another(7)] by blast
    qed
    then show ?thesis using another by blast
  qed
qed

text \<open>The conviction in Theorem 25(b), whether one roster made the two statements or two did: every arbiter has a convicted roster, or some
  third participant has one. Nothing is assumed about the arbiters or that participant.\<close>

theorem theorem_25b_convicts:
  assumes "safe_for F I" "applies F I Fail" "safe_for F J" "applies F J Com"
  shows "(\<forall>R \<in> set (arbs F). roster_convicted R) \<or> (\<exists>K \<in> set (parts F) - {I, J}. roster_convicted K)"
proof -
  have wf: "wf_founding F" using theorem_25b_safe[OF assms] by blast
  from theorem_25b_safe[OF assms] show ?thesis
  proof (elim disjE exE conjE)
    assume a: "\<forall>R \<in> set (arbs F). (\<exists>W. proven F R W (says F R Com)) \<and> (\<exists>W. proven F R W (says F R Fail))"
    have "roster_convicted R" if R: "R \<in> set (arbs F)" for R
    proof -
      obtain W W' where "proven F R W (says F R Com)" "proven F R W' (says F R Fail)" using a R by blast
      from convicted_roster[OF lemma_24[OF wf R this] says_contradictory] show ?thesis .
    qed
    then show ?thesis by blast
  next
    fix K D D'
    assume a: "K \<in> set (parts F) - {I, J}" "on_chain I (rule F I) D" "on_chain J (rule F J) D'"
        "of_chain D I F K (Out F)" "of_chain D' J F K (In F Com)"
    obtain W W' where p: "proven F K W (Out F)" "proven F K W' (In F Com)" using of_chain_proven a(2-5) by blast
    have w: "wf_roster (roster (anchor F K))" "proper_rule (rule F K)" using wf a(1) unfolding wf_founding_def by auto
    have "roster_convicted K"
      using convicted_roster[OF participant_pairs_across_rosters(1)[OF w p] out_in_contradictory] .
    then show ?thesis using a(1) by blast
  qed
qed

text \<open>If every participant is safe for the transaction, each outcome that is applied was applied by some participant on receipts of all arbiters.\<close>

lemma source:
  assumes all: "\<forall>K \<in> set (parts F). safe_for F K" and D: "on_chain I (rule F I) D"
    and a: "mach.holds_at D h (carries (In F oc)) \<or> mach.holds_at D h (carries (Exited F oc))"
    and o: "\<not> (oc = Fail \<and> mach.holds_at D h (carries (Exited F oc)) \<and> (\<forall>K \<in> set (parts F) - {I}. of_chain D I F K (Out F)))"
  obtains K D' h' where "K \<in> set (parts F)" "on_chain K (rule F K) D'" "mach.holds_at D' h' (carries (In F oc))"
  using D a
proof (cases rule: ways)
  case (own r) then show thesis using that D by blast
next
  case outs then show thesis using o by blast
next
  case (other K)
  have "steady_in F I" "anchored_for F K" using all other(1,2) unfolding safe_for_iff by blast+
  then show thesis using of_chain_on[OF other(5) _ other(2) _ D] other(1) that by blast
qed

lemma in_final:
  assumes "on_chain K (rule F K) D" "mach.holds_at D h (carries (In F oc))"
  obtains r h' where "r \<in> set (requests (chain D ! h'))" "h' < length (chain D)" "K \<in> set (parts F)" "rests_on_final D K r F oc"
  using assms(1) disjI1[OF assms(2)]
proof (cases rule: ways)
  case (own r) then show thesis using that by blast
next
  case outs then show thesis using on_chain_contradictory[OF assms(1,1) exited_in _ assms(2)] by blast
next
  case (other K') then show thesis using on_chain_contradictory[OF assms(1,1) exited_in _ assms(2)] by blast
qed

lemma theorem_25a_ordered:
  assumes arb: "R \<in> set (arbs F)" "anchored_for F R"
    and k: "card (set (parts F)) = 2 \<or> (\<forall>K \<in> set (parts F). safe_for F K)"
    and I: "I \<in> set (parts F)" "safe_for F I" "applies F I Fail" and J: "J \<in> set (parts F)" "safe_for F J" "applies F J Com"
  shows False
proof -
  have s: "steady_in F I" "steady_in F J" using I J unfolding safe_for_iff by auto
  have ne: "I \<noteq> J" using theorem_3_one_outcome[OF s(1) I(3)] J(3) by blast
  have all: "\<forall>K \<in> set (parts F). safe_for F K"
  proof (cases "card (set (parts F)) = 2")
    case True
    then have "set (parts F) = {I, J}" using I(1) J(1) ne by (metis card_2_iff doubleton_eq_iff insertE singletonD)
    then show ?thesis using I(2) J(2) by simp
  qed (use k in blast)
  obtain D h where D: "on_chain I (rule F I) D" "mach.holds_at D h (carries (In F Fail)) \<or> mach.holds_at D h (carries (Exited F Fail))"
    using appliesE[OF s(1) I(3)] .
  obtain D' h' where D': "on_chain J (rule F J) D'" "mach.holds_at D' h' (carries (In F Com)) \<or> mach.holds_at D' h' (carries (Exited F Com))"
    using appliesE[OF s(2) J(3)] .
  obtain K D2 h2 where K: "K \<in> set (parts F)" "on_chain K (rule F K) D2" "mach.holds_at D2 h2 (carries (In F Com))"
    by (rule source[OF all D']) auto
  have sK: "steady_in F K" "anchored_for F K" "K \<in> in_lane F" using all K(1) unfolding safe_for_iff in_lane_def by auto
  show False
  proof (cases "mach.holds_at D h (carries (Exited F Fail)) \<and> (\<forall>K \<in> set (parts F) - {I}. of_chain D I F K (Out F))")
    case True
    show False
    proof (cases "K = I")
      case True
      then show False using on_chain_contradictory[OF D(1) _ exited_in] K(2,3) \<open>_ \<and> _\<close> by blast
    next
      case False
      then have "of_chain D I F K (Out F)" using True K(1) by blast
      then obtain D3 j where "on_chain K (rule F K) D3" "mach.holds_at D3 j (carries (Out F))"
        using of_chain_on[OF _ sK(2) I(1) s(1) D(1)] by blast
      then show False using on_chain_contradictory[OF _ K(2) out_in_contradictory _ K(3)] by blast
    qed
  next
    case False
    obtain K' D3 h3 where K': "K' \<in> set (parts F)" "on_chain K' (rule F K') D3" "mach.holds_at D3 h3 (carries (In F Fail))"
      by (rule source[OF all D]) (use False in auto)
    have sK': "steady_in F K'" "K' \<in> in_lane F" using all K'(1) unfolding safe_for_iff in_lane_def by auto
    obtain r i where r: "r \<in> set (requests (chain D2 ! i))" "i < length (chain D2)" "K \<in> set (parts F)" "rests_on_final D2 K r F Com"
      using in_final[OF K(2,3)] .
    obtain r' i' where r': "r' \<in> set (requests (chain D3 ! i'))" "i' < length (chain D3)" "K' \<in> set (parts F)" "rests_on_final D3 K' r' F Fail"
      using in_final[OF K'(2,3)] .
    show False using no_safe_arbiter[OF K(2) sK(1,3) r(2,1) K'(2) sK' r'(2,1) r(4) r'(4) _ arb(1)] arb(2) by blast
  qed
qed

text \<open>Theorem 25(a): with one arbiter that has a true anchor and (S2), and two participants or all participants safe, safe participants apply one outcome, also in a
  transaction that allows the cooperative termination.\<close>

theorem theorem_25a:
  assumes "R \<in> set (arbs F)" "anchored_for F R"
    and "card (set (parts F)) = 2 \<or> (\<forall>K \<in> set (parts F). safe_for F K)"
    and "safe_for F I" "applies F I oc" "safe_for F J" "applies F J oc'"
  shows "oc = oc'"
proof -
  have p: "K \<in> set (parts F)" if "safe_for F K" "applies F K x" for K x
  proof -
    have "steady_in F K" using that(1) unfolding safe_for_iff by blast
    from appliesE[OF this that(2)] obtain D h where "on_chain K (rule F K) D"
      "mach.holds_at D h (carries (In F x)) \<or> mach.holds_at D h (carries (Exited F x))" .
    then show ?thesis by (cases rule: ways) blast+
  qed
  show ?thesis
    using theorem_25a_ordered[OF assms(1-3) p[OF assms(4,5)] assms(4) _ p[OF assms(6,7)] assms(6)]
      theorem_25a_ordered[OF assms(1-3) p[OF assms(6,7)] assms(6) _ p[OF assms(4,5)] assms(4)] assms(5,7)
    by (cases oc; cases oc') blast+
qed

end

end
