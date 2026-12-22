(* The exit (Theorem 25(a) and (b)) across roster changes. *)
theory Exit
  imports Agreement
begin

context lanes
begin

text \<open>An exit with \<open>Com\<close> rests on an \<open>In(Com)\<close> of another participant.\<close>

lemma exited_shows_in:
  assumes D: "on_chain I \<kappa> D" and a: "mach.holds_at D h (carries (Exited F Com))"
  obtains r K E c k where "r \<in> set (requests (chain D ! h))" "h < length (chain D)" "K \<in> set (parts F) - {I}"
    "backed D I r F K E c k (In F Com)"
proof -
  obtain r where r: "r \<in> set (requests (chain D ! h))" "h < length (chain D)" "emits r = Some (Exited F Com)"
    using a unfolding mach.holds_at_def carries_def by blast
  obtain l s s' l' where e: "trace 0 (chain D) = l @ (h, r) # l'" "rseq I (genesis I) l s" "exec I h s r = Some s'"
    "rseq I s' l' (state D)" using on_chain_exec[OF D r(2,1)] .
  obtain \<Omega> \<Phi> \<Lambda> where rr: "r = Exit F Com \<Omega> \<Phi> \<Lambda>" using r(3) by (cases r) auto
  then have x: "exit_shown s I F Com \<Omega> \<Phi> \<Lambda>" using e(3) by (auto simp: Let_def split: if_split_asm)
  then obtain K where K: "K \<in> set (parts F) - {I}" "fst (\<Omega> K) = Some Com"
    unfolding exit_shown_def by (metis outcome.distinct(1))
  have "shown s F K (other_out F (fst (\<Omega> K))) (snd (\<Omega> K))" using x K(1) unfolding exit_shown_def by blast
  then have "shown s F K (In F Com) ((snd \<circ> \<Omega>) K)" using K(2) unfolding other_out_def by simp
  moreover have "(K, rule F K, E, c) \<in> uses I r" if "(snd \<circ> \<Omega>) K = By_Cert E c h" for E c h
    using certsI[where \<Phi> = "snd \<circ> \<Omega>" and F = F, OF K(1) that] unfolding rr uses.simps by (rule UnI1)
  ultimately obtain E c k where "backed D I r F K E c k (In F Com)" using shown_backed[OF e(1,2)] by blast
  then show ?thesis using that r(1,2) K(1) by blast
qed

text \<open>\<open>of_chain D I F K st\<close>: on the chain \<open>D\<close>, \<open>I\<close> accepted the statement \<open>st\<close> of \<open>K\<close>.\<close>

definition of_chain :: "'d \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) stmt \<Rightarrow> bool" where
  "of_chain D I F K st \<longleftrightarrow> (\<exists>h r E c k. h < length (chain D) \<and> r \<in> set (requests (chain D ! h)) \<and> backed D I r F K E c k st)"

lemma of_chain_on:
  assumes "of_chain D I F K st" "anchored_for F K" "I \<in> set (parts F)" "steady_in F I" "on_chain I (rule F I) D"
  shows "\<exists>D' k. on_chain K (rule F K) D' \<and> mach.holds_at D' k (carries st)"
  using assms proposition_22b_accepted[OF assms(2) _ assms(4,5)] unfolding of_chain_def in_lane_def backed_def by blast

text \<open>Theorem 25(b): \<open>I\<close> applied \<open>Fail\<close> and \<open>J\<close> applied \<open>Com\<close>. Either both rest on final certificates, or \<open>I\<close> accepted
  \<open>Out\<close> of some participant \<open>K\<close> of which \<open>J\<close> accepted \<open>In(Com)\<close>, or which is \<open>J\<close> itself with \<open>In(Com)\<close> on its own chain. If the exit of \<open>J\<close> was
  on an \<open>In(Com)\<close> of \<open>I\<close>, then \<open>I\<close> certified \<open>In(Com)\<close> besides its own \<open>Exited(Fail)\<close>.\<close>

theorem theorem_25b:
  assumes "steady_in F I" "applies F I Fail" "steady_in F J" "applies F J Com"
  obtains (arbiters) D h r D' h' r' where "on_chain I (rule F I) D" "h < length (chain D)" "r \<in> set (requests (chain D ! h))"
      "on_chain J (rule F J) D'" "h' < length (chain D')" "r' \<in> set (requests (chain D' ! h'))"
      "rests_on_final D I r F Fail" "rests_on_final D' J r' F Com" "I \<in> set (parts F)" "J \<in> set (parts F)"
    | (itself) D D' h' where "on_chain I (rule F I) D" "of_chain D I F J (Out F)" "on_chain J (rule F J) D'"
        "mach.holds_at D' h' (carries (In F Com))" "I \<in> set (parts F)"
    | (another) K D D' h where "K \<in> set (parts F) - {J}" "on_chain I (rule F I) D" "on_chain J (rule F J) D'"
        "of_chain D' J F K (In F Com)" "K \<noteq> I \<Longrightarrow> of_chain D I F K (Out F)" "mach.holds_at D h (carries (Exited F Fail))"
        "I \<in> set (parts F)" "J \<in> set (parts F)"
proof -
  obtain D h where D: "on_chain I (rule F I) D" "mach.holds_at D h (carries (In F Fail)) \<or> mach.holds_at D h (carries (Exited F Fail))"
    using appliesE[OF assms(1,2)] .
  obtain D' h' where D': "on_chain J (rule F J) D'" "mach.holds_at D' h' (carries (In F Com)) \<or> mach.holds_at D' h' (carries (Exited F Com))"
    using appliesE[OF assms(3,4)] .
  obtain r where r: "r \<in> set (requests (chain D ! h))" "h < length (chain D)" "I \<in> set (parts F)"
      "rests_on_final D I r F Fail \<or> rests_on_out D I r F Fail \<and> emits r = Some (Exited F Fail)"
    using application_rests[OF D] by metis
  obtain r' where r': "r' \<in> set (requests (chain D' ! h'))" "h' < length (chain D')" "J \<in> set (parts F)" "rests_on_final D' J r' F Com"
    using application_rests[OF D'] unfolding rests_on_out_def by (metis outcome.distinct(1))
  have ne: "I \<noteq> J" using theorem_3_one_outcome[where F = F and I = I and oc = Fail and oc' = Com] assms by blast
  show ?thesis
  proof (cases "rests_on_final D I r F Fail")
    case True then show ?thesis using arbiters D(1) D'(1) r r' by blast
  next
    case False
    then have o: "rests_on_out D I r F Fail" "emits r = Some (Exited F Fail)" using r(4) by auto
    have out: "of_chain D I F K (Out F)" if "K \<in> set (parts F)" "K \<noteq> I" for K
      using o(1) that r(1,2) unfolding rests_on_out_def of_chain_def by blast
    have ex: "mach.holds_at D h (carries (Exited F Fail))"
      using o(2) r(1,2) unfolding mach.holds_at_def carries_def by blast
    from D'(2) show ?thesis
    proof
      assume "mach.holds_at D' h' (carries (In F Com))"
      then show ?thesis using itself[OF D(1) out[OF r'(3)] D'(1)] ne r(3) by blast
    next
      assume "mach.holds_at D' h' (carries (Exited F Com))"
      from exited_shows_in[OF D'(1) this] obtain r2 K E c k where K: "r2 \<in> set (requests (chain D' ! h'))" "h' < length (chain D')"
        "K \<in> set (parts F) - {J}" "backed D' J r2 F K E c k (In F Com)" .
      then have "of_chain D' J F K (In F Com)" unfolding of_chain_def by blast
      then show ?thesis using another[OF K(3) D(1) D'(1) _ _ ex r(3) r'(3)] out K(3) by blast
    qed
  qed
qed

text \<open>With both participants safe for the lane, as in the paper, the last case is about a third participant and the middle case does not occur.\<close>

corollary theorem_25b_safe:
  assumes I: "safe_for F I" "applies F I Fail" and J: "safe_for F J" "applies F J Com"
  shows "(\<exists>D h r D' h' r'. on_chain I (rule F I) D \<and> h < length (chain D) \<and> r \<in> set (requests (chain D ! h))
        \<and> on_chain J (rule F J) D' \<and> h' < length (chain D') \<and> r' \<in> set (requests (chain D' ! h'))
        \<and> rests_on_final D I r F Fail \<and> rests_on_final D' J r' F Com)
    \<or> (\<exists>K D D'. K \<in> set (parts F) - {I, J} \<and> on_chain I (rule F I) D \<and> on_chain J (rule F J) D'
        \<and> of_chain D I F K (Out F) \<and> of_chain D' J F K (In F Com))"
proof -
  have s: "steady_in F I" "steady_in F J" and a: "anchored_for F I" "anchored_for F J" using I J unfolding safe_for_iff by auto
  show ?thesis
    using s(1) I(2) s(2) J(2)
  proof (cases rule: theorem_25b)
    case (arbiters D h r D' h' r') then show ?thesis by blast
  next
    case (itself D D' h')
    obtain D2 k where "on_chain J (rule F J) D2" "mach.holds_at D2 k (carries (Out F))"
      using of_chain_on[OF itself(2) a(2) itself(5) s(1) itself(1)] by blast
    then have False using on_chain_contradictory[OF _ itself(3) out_in_contradictory _ itself(4)] by blast
    then show ?thesis ..
  next
    case (another K D D' h)
    have "K \<noteq> I"
    proof
      assume k: "K = I"
      obtain D2 j where "on_chain I (rule F I) D2" "mach.holds_at D2 j (carries (In F Com))"
        using of_chain_on[OF another(4) _ another(8) s(2) another(3)] a(1) k by blast
      then show False using on_chain_contradictory[OF another(2) _ exited_in another(6)] by blast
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
  have s: "steady_in F I" using assms(1) unfolding safe_for_iff by blast
  obtain D0 h0 where D0: "on_chain I (rule F I) D0" "mach.holds_at D0 h0 (carries (In F Fail)) \<or> mach.holds_at D0 h0 (carries (Exited F Fail))"
    using appliesE[OF s assms(2)] .
  have wf: "wf_founding F" using application_rests[OF D0] by metis
  from theorem_25b_safe[OF assms] show ?thesis
  proof (elim disjE exE conjE)
    fix D h r D' h' r'
    assume a: "on_chain I (rule F I) D" "h < length (chain D)" "r \<in> set (requests (chain D ! h))"
        "on_chain J (rule F J) D'" "h' < length (chain D')" "r' \<in> set (requests (chain D' ! h'))"
        "rests_on_final D I r F Fail" "rests_on_final D' J r' F Com"
    have "roster_convicted R" if "R \<in> set (arbs F)" for R
      using convicted_roster[OF lemma_24[OF wf that a(4-6,8) a(1-3,7)] says_contradictory] .
    then show ?thesis by blast
  next
    fix K D D'
    assume a: "K \<in> set (parts F) - {I, J}" "on_chain I (rule F I) D" "on_chain J (rule F J) D'"
        "of_chain D I F K (Out F)" "of_chain D' J F K (In F Com)"
    obtain h r E c k where b: "h < length (chain D)" "r \<in> set (requests (chain D ! h))" "backed D I r F K E c k (Out F)"
      using a(4) unfolding of_chain_def by blast
    obtain h' r' E' c' k' where b': "h' < length (chain D')" "r' \<in> set (requests (chain D' ! h'))" "backed D' J r' F K E' c' k' (In F Com)"
      using a(5) unfolding of_chain_def by blast
    have w: "wf_roster (roster (anchor F K))" "proper_rule (rule F K)" using wf a(1) unfolding wf_founding_def by auto
    have "roster_convicted K"
      using convicted_roster[OF participant_pairs_across_rosters(1)[OF w a(2) b a(3) b'] out_in_contradictory] .
    then show ?thesis using a(1) by blast
  qed
qed

lemma theorem_25a_ordered:
  assumes arb: "R \<in> set (arbs F)" "anchored_for F R"
    and k: "card (set (parts F)) = 2 \<or> (\<forall>K \<in> set (parts F). anchored_for F K)"
    and I: "safe_for F I" "applies F I Fail" and J: "safe_for F J" "applies F J Com"
  shows False
proof -
  have s: "steady_in F I" "steady_in F J" and a: "anchored_for F I" "anchored_for F J" using I J unfolding safe_for_iff by auto
  show False
    using s(1) I(2) s(2) J(2)
  proof (cases rule: theorem_25b)
    case (arbiters D h r D' h' r')
    have "I \<in> in_lane F" "J \<in> in_lane F" using arbiters(9,10) unfolding in_lane_def by auto
    then show False
      using no_safe_arbiter[OF arbiters(1) s(1) _ arbiters(2,3,4) s(2) _ arbiters(5-8) _ arb(1)] arb(2) by blast
  next
    case (itself D D' h')
    obtain D2 k where "on_chain J (rule F J) D2" "mach.holds_at D2 k (carries (Out F))"
      using of_chain_on[OF itself(2) a(2) itself(5) s(1) itself(1)] by blast
    then show False using on_chain_contradictory[OF _ itself(3) out_in_contradictory _ itself(4)] by blast
  next
    case (another K D D' h)
    have K: "anchored_for F K"
    proof (cases "K = I")
      case False
      have "I \<noteq> J" using theorem_3_one_outcome[OF s(1) I(2)] J(2) by blast
      then have "{I, J, K} \<subseteq> set (parts F)" "card {I, J, K} = 3" using another(1,7,8) False by auto
      then have "card (set (parts F)) \<noteq> 2" using card_mono[of "set (parts F)" "{I, J, K}"] by simp
      then show ?thesis using k another(1) by blast
    qed (use a in simp)
    obtain D2 j where i: "on_chain K (rule F K) D2" "mach.holds_at D2 j (carries (In F Com))"
      using of_chain_on[OF another(4) K another(8) s(2) another(3)] by blast
    show False
    proof (cases "K = I")
      case True
      then show False using on_chain_contradictory[OF another(2) _ exited_in another(6)] i by blast
    next
      case False
      obtain D3 j' where "on_chain K (rule F K) D3" "mach.holds_at D3 j' (carries (Out F))"
        using of_chain_on[OF another(5)[OF False] K another(7) s(1) another(2)] by blast
      then show False using on_chain_contradictory[OF _ i(1) out_in_contradictory _ i(2)] by blast
    qed
  qed
qed

text \<open>Theorem 25(a): with one arbiter that has a true anchor and (S2), and two participants or the same for all participants, safe participants apply one outcome, also in a
  lane with the exit.\<close>

theorem theorem_25a:
  assumes "R \<in> set (arbs F)" "anchored_for F R"
    and "card (set (parts F)) = 2 \<or> (\<forall>K \<in> set (parts F). anchored_for F K)"
    and "safe_for F I" "applies F I oc" "safe_for F J" "applies F J oc'"
  shows "oc = oc'"
  using theorem_25a_ordered[OF assms(1-3)] assms(4-7) by (cases oc; cases oc') blast+

end

end
