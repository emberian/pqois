(* Instances that erase their keys at every handover: (S2) is not needed, the condition on a participant's own confirmation holds, and what one correct instance
   accepted every other can accept, unless the instance it came from can be convicted. *)
theory Sealed
  imports Atomic_Commit_Confirmed.Confirm_Termination
begin

context lanes
begin

section \<open>(S1) and erasure in place of (S2)\<close>

abbreviation convicted :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> bool" where
  "convicted F X \<equiv> inst.convictable X (rule F X) (anchor F X)"

text \<open>\<open>X\<close> is safe while active, and its honest members erase the keys of an epoch before they sign the handover. Nothing is said about its validator sets after they have retired.\<close>

definition erasing :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> bool" where
  "erasing F X \<longleftrightarrow> S1 F X \<and> inst.erases X"

lemma erasing_covered: "\<lbrakk>erasing F X; true_of X (rule F X) E; inst.real X (rule F X) t E c\<rbrakk> \<Longrightarrow> inst.covered X (rule F X) E c"
  unfolding erasing_def S1_def inst.real_def using inst.steady_erasing_covered by blast

theorem erasing_safe: "erasing F X \<Longrightarrow> safe_for F X"
  unfolding safe_for_def followed_for_def
proof (intro conjI ballI impI allI, goal_cases)
  case 1 then show ?case unfolding erasing_def by blast
next
  case (2 V t E c)
  then have "inst.exists_at X t c" unfolding relies_def using executes_exists[OF _ UnI1] by blast
  then have "inst.real X (rule F X) t E c" using 2 unfolding inst.real_def by blast
  then show ?case using erasing_covered[OF 2(1)] 2 by blast
qed

text \<open>There is no conviction of such an instance, whoever is corrupted later.\<close>

theorem erasing_innocent: "erasing F X \<Longrightarrow> \<not> convicted F X"
  by (rule inst.covered_not_convictable[where ?E0.0 = "first X"]) (use erasing_covered in \<open>auto simp: erasing_def S1_def\<close>)

subsection \<open>The theorems of the protocol without (S2)\<close>

theorem agreement_erasing:
  assumes "\<not> may_exit F" "R \<in> set (arbs F)" "erasing F R" "steady_in F I" "applies F I oc" "steady_in F J" "applies F J oc'"
  shows "oc = oc'"
  using theorem_3_agreement[OF assms(1,2) _ assms(4-7)] erasing_safe[OF assms(3)] unfolding safe_for_iff by blast

theorem validity_erasing:
  assumes "steady_in F I" "applies F I Com" "J \<in> set (parts F)" "erasing F J"
  shows "has_locked F J"
  using theorem_6_validity[OF assms(1,2)] erasing_safe[OF assms(4)] assms(3) unfolding safe_for_iff by blast

section \<open>Self-contained proofs\<close>

lemma chained_real:
  "\<lbrakk>chained \<kappa> A l E; inst.entries (inst.real X \<kappa>) A0 A; \<forall>(E1, c, E2) \<in> set l. \<exists>t. inst.exists_at X t c\<rbrakk> \<Longrightarrow> inst.entries (inst.real X \<kappa>) A0 E"
proof (induction l arbitrary: A)
  case (Cons x l)
  obtain E1 c E2 where x: "x = (E1, c, E2)" by (cases x)
  have c: "E1 = A" "counts' \<kappa> A c" "closes' c E2" "chained \<kappa> E2 l E" using Cons.prems(1) unfolding x by auto
  obtain t where "inst.exists_at X t c" using Cons.prems(3) unfolding x by auto
  then have "inst.real X \<kappa> t A c" using c(2) unfolding inst.real_def by blast
  from inst.entries_next[where K = "inst.real X \<kappa>", OF Cons.prems(2) this c(3)]
  show ?case by (rule Cons.IH[OF c(4)]) (use Cons.prems(3) in simp)
qed simp

lemma provable_real:
  assumes "provable F J \<delta>"
  shows "inst.entries (inst.real J (rule F J)) (anchor F J) (last_entry \<delta>)" "\<exists>t. inst.real J (rule F J) t (last_entry \<delta>) (last_cert \<delta>)"
proof -
  have c: "chained (rule F J) (anchor F J) (steps \<delta>) (last_entry \<delta>)" "counts' (rule F J) (last_entry \<delta>) (last_cert \<delta>)"
    using assms unfolding provable_def cited_def by blast+
  have x: "\<forall>(Y, \<kappa>, E, c) \<in> dossier_certs F J \<delta>. \<exists>t. inst.exists_at Y t c" using assms unfolding provable_def by blast
  show "inst.entries (inst.real J (rule F J)) (anchor F J) (last_entry \<delta>)"
    by (rule chained_real[OF c(1) inst.entries_base]) (use x in \<open>force simp: dossier_certs_def\<close>)
  show "\<exists>t. inst.real J (rule F J) t (last_entry \<delta>) (last_cert \<delta>)" using x c(2) unfolding inst.real_def dossier_certs_def by auto
qed

text \<open>Every proof of a confirmation of \<open>I\<close> is true. In the theorem on arbiters that answer this was a hypothesis on how long the validators of \<open>I\<close> protect retired keys.\<close>

theorem own_confirmation_true:
  assumes I: "erasing F I" and p: "provable F I \<delta>"
  shows "\<exists>D k. on_chain I (rule F I) D \<and> mach.holds_at D k (carries (Confirmed F))"
proof -
  have tr: "true_of I (rule F I) (anchor F I)" using I unfolding erasing_def S1_def by blast
  have E: "true_of I (rule F I) (last_entry \<delta>)"
    by (rule inst.real_true[OF _ tr provable_real(1)[OF p]]) (rule erasing_covered[OF I])
  obtain t where "inst.real I (rule F I) t (last_entry \<delta>) (last_cert \<delta>)" using provable_real(2)[OF p] by blast
  from erasing_covered[OF I E this] obtain t0 c0 where c0: "inst.timely I (rule F I) t0 (last_entry \<delta>) c0" "prefix (chain (cdig (last_cert \<delta>))) (chain (cdig c0))"
    unfolding inst.covered_def by blast
  have "mach.holds_at (cdig (last_cert \<delta>)) (at_height \<delta>) (carries (Confirmed F))" using p unfolding provable_def cited_def mach.holds_at_def by blast
  from holds_prefix[OF this c0(2)] show ?thesis using c0(1) E unfolding on_chain_def by blast
qed

theorem termination_erasing:
  assumes "\<not> may_exit F" "wf_founding F" "fresh F" "\<forall>R \<in> set (arbs F). answers F R"
    and "I \<in> set (parts F)" "erasing F I" "live_for F I" "on_chain I (rule F I) D1" "mach.holds_at D1 k (carries (Locked F))"
  shows "\<exists>oc. evident F I (In F oc)"
  by (rule termination_if_arbiters_answer[OF assms(1-5) erasing_safe[OF assms(6)] assms(7-9)]) (rule own_confirmation_true[OF assms(6)])

section \<open>One face, or a conviction\<close>

text \<open>Nothing is assumed about \<open>Q\<close>, not even that its checkpoint in \<open>F\<close> is true. In this model whoever knows a digest can show the blocks under it. That is the availability on which the
  theorem rests: \<open>By_Path\<close> reads the chain under a recorded closing digest, and a relayer finds every certificate that exists.\<close>

definition knows_real :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> 'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> bool" where
  "knows_real F Q s \<longleftrightarrow> (\<forall>E E'. succs s Q (rule F Q) E = Some E' \<longrightarrow> (\<exists>t c. inst.real Q (rule F Q) t E c \<and> closes' c E'))"

lemma relied_real: "\<lbrakk>relies F V t X E c; counts' (rule F X) E c\<rbrakk> \<Longrightarrow> inst.real X (rule F X) t E c"
  unfolding relies_def inst.real_def using executes_exists[OF _ UnI1] by blast

lemma recorded_real:
  fixes F :: "('x, 'm, 'd, 'o, 'w) founding"
  assumes "on_chain V (rule F V) D" "recorded_on D X (rule F X) E c E'"
  shows "\<exists>t. inst.real X (rule F X) t E c"
  using recorded_relied[OF assms] relied_real assms(2) unfolding recorded_on_def by blast

lemma on_chain_knows_real: "on_chain V (rule F V) D \<Longrightarrow> knows_real F Q (state D)"
  unfolding knows_real_def
proof (intro allI impI)
  fix E E' assume V: "on_chain V (rule F V) D" and s: "succs (state D) Q (rule F Q) E = Some E'"
  have "\<exists>c. recorded_on D Q (rule F Q) E c E'"
    by (rule prestate_succs[where l' = "[]", OF _ on_chain_seq[OF V] s]) simp
  then show "\<exists>t c. inst.real Q (rule F Q) t E c \<and> closes' c E'" using recorded_real[OF V] unfolding recorded_on_def by blast
qed

lemma catches_up_knows_real: "\<lbrakk>catches_up F I s s'; knows_real F Q s\<rbrakk> \<Longrightarrow> knows_real F Q s'"
  unfolding catches_up_def
proof (induction rule: rtranclp_induct)
  case (step s1 s2)
  obtain Y E c E' t where r: "fair F Y t E c" "\<forall>h. exec I h s1 (Record Y (rule F Y) E c E') = Some s2" using step.hyps(2) by blast
  have e: "exec I 0 s1 (Record Y (rule F Y) E c E') = Some s2" using r(2) by blast
  show ?case unfolding knows_real_def
  proof (intro allI impI)
    fix E1 E2 assume s: "succs s2 Q (rule F Q) E1 = Some E2"
    from exec_succs[OF e, of Q "rule F Q" E1] show "\<exists>t c. inst.real Q (rule F Q) t E1 c \<and> closes' c E2"
    proof
      assume "succs s2 Q (rule F Q) E1 = succs s1 Q (rule F Q) E1"
      then show ?thesis using step.IH[OF step.prems] s unfolding knows_real_def by simp
    next
      assume "\<exists>c' E''. Record Y (rule F Y) E c E' = Record Q (rule F Q) E1 c' E'' \<and> succs s2 Q (rule F Q) E1 = Some E'' \<and> counts' (rule F Q) E1 c' \<and> closes' c' E''"
      then show ?thesis using r(1) s unfolding fair_def inst.real_def by auto
    qed
  qed
qed simp

lemma walks_real: "\<lbrakk>walks s Q (rule F Q) (anchor F Q) E; knows_real F Q s\<rbrakk> \<Longrightarrow> inst.entries (inst.real Q (rule F Q)) (anchor F Q) E"
  unfolding walks_def
proof (induction rule: rtranclp_induct)
  case (step E1 E2)
  then obtain t c where "inst.real Q (rule F Q) t E1 c" "closes' c E2" unfolding knows_real_def by blast
  then show ?case using step inst.entries_next[where K = "inst.real Q (rule F Q)"] by blast
qed (rule inst.entries_base)

lemma climb_real:
  assumes n: "\<not> convicted F Q" "\<not> anchored_for F Q" and k: "knows_real F Q s"
  shows "inst.entries (inst.real Q (rule F Q)) (anchor F Q) E \<Longrightarrow> \<exists>s'. catches_up F I s s' \<and> walks s' Q (rule F Q) (anchor F Q) E"
proof (induction rule: inst.entries.induct)
  case entries_base show ?case using catches_up_refl unfolding walks_def by blast
next
  case (entries_next E t c E')
  let ?\<kappa> = "rule F Q"
  obtain s1 where s1: "catches_up F I s s1" "walks s1 Q ?\<kappa> (anchor F Q) E" using entries_next.IH by blast
  show ?case
  proof (cases "succs s1 Q ?\<kappa> E")
    case (Some E1)
    obtain t1 c1 where "inst.real Q ?\<kappa> t1 E c1" "closes' c1 E1" using catches_up_knows_real[OF s1(1) k] Some unfolding knows_real_def by blast
    then have "E1 = E'" using inst.innocent_pair(2)[OF n(1) entries_next.hyps(1) _ entries_next.hyps(2) _ entries_next.hyps(3)] by blast
    then have "walks s1 Q ?\<kappa> (anchor F Q) E'" using s1(2) Some unfolding walks_def by (auto intro: rtranclp.rtrancl_into_rtrancl)
    then show ?thesis using s1(1) by blast
  next
    case None
    define s2 where "s2 = s1\<lparr>succs := (succs s1)(Q := (succs s1 Q)(?\<kappa> := (succs s1 Q ?\<kappa>)(E := Some E')))\<rparr>"
    have r: "\<forall>h. exec I h s1 (Record Q ?\<kappa> E c E') = Some s2" using None entries_next.hyps(2,3) unfolding inst.real_def s2_def by simp
    have f: "fair F Q t E c" using n(2) entries_next.hyps(2) unfolding fair_def inst.real_def by blast
    have u: "catches_up F I s1 s2" unfolding catches_up_def using f r by (intro r_into_rtranclp) blast
    have "walks s2 Q ?\<kappa> (anchor F Q) E" by (rule walks_mono[OF s1(2)]) (rule record_effect(3)[OF f r])
    moreover have "succs s2 Q ?\<kappa> E = Some E'" by (simp add: s2_def)
    ultimately have "walks s2 Q ?\<kappa> (anchor F Q) E'" unfolding walks_def by (rule rtranclp.rtrancl_into_rtrancl)
    then show ?thesis using catches_up_trans[OF s1(1) u] by blast
  qed
qed

lemma accepts_real:
  assumes n: "\<not> convicted F Q" and E: "inst.entries (inst.real Q (rule F Q)) (anchor F Q) E" and c: "inst.real Q (rule F Q) t E c"
    and h: "length (chain (start E)) \<le> h" "mach.holds_at (cdig c) h (carries st)"
    and w: "walks s Q (rule F Q) (anchor F Q) E" "knows_real F Q s"
  shows "\<exists>\<rho>. ok F s Q st \<rho>"
proof (cases "succs s Q (rule F Q) E")
  case None
  then have "ok F s Q st (By_Cert E c h)" using c h w(1) unfolding ok_def inst.real_def mach.holds_at_def by auto
  then show ?thesis by blast
next
  case (Some E')
  then obtain t' c' where c': "inst.real Q (rule F Q) t' E c'" "closes' c' E'" using w(2) unfolding knows_real_def by blast
  have "prefix (chain (cdig c)) (chain (cdig c'))" using inst.innocent_pair(1)[OF n E c'(1) c c'(2)] .
  moreover have "start E' = cdig c'" using c'(2) unfolding mach.closes_def by simp
  ultimately have "mach.holds_at (start E') h (carries st)" using holds_prefix[OF h(2)] by simp
  then have "ok F s Q st (By_Path E h)" using h(1) w(1) Some unfolding ok_def mach.holds_at_def by simp
  then show ?thesis by blast
qed

lemma backed_real:
  assumes V: "on_chain V (rule F V) D" "i < length (chain D)" "r \<in> set (requests (chain D ! i))" and b: "backed D V r F Q E c h st"
  shows "inst.entries (inst.real Q (rule F Q)) (anchor F Q) E" "\<exists>t. inst.real Q (rule F Q) t E c"
proof -
  have "inst.walked (recorded_on D Q (rule F Q)) (anchor F Q) E' \<Longrightarrow> inst.entries (inst.real Q (rule F Q)) (anchor F Q) E'" for E'
  proof (induction rule: inst.walked_induct)
    case (step E1 c1 E2)
    then show ?case using recorded_real[OF V(1) step.hyps(2)] inst.entries_next[where K = "inst.real Q (rule F Q)"] unfolding recorded_on_def by blast
  qed (rule inst.entries_base)
  then show "inst.entries (inst.real Q (rule F Q)) (anchor F Q) E" using b unfolding backed_def by blast
  have ct: "counts' (rule F Q) E c" using b unfolding backed_def by blast
  show "\<exists>t. inst.real Q (rule F Q) t E c"
  proof (cases "(Q, rule F Q, E, c) \<in> uses V r")
    case True then show ?thesis using on_chain_executes[OF V] relied_real[OF _ ct] unfolding relies_def by blast
  next
    case False then show ?thesis using b recorded_real[OF V(1)] unfolding backed_def by blast
  qed
qed

theorem one_face_or_conviction:
  assumes V: "V \<in> in_lane F" "steady_in F V" "on_chain V (rule F V) D" "i < length (chain D)" "r \<in> set (requests (chain D ! i))"
    and b: "backed D V r F Q E c h st" and V': "V' \<in> in_lane F" "steady_in F V'"
  shows "lasting F V' Q st \<or> convicted F Q"
proof (cases "anchored_for F Q")
  case True
  then show ?thesis using evident_lasting[OF True backed_evident[OF True V b] V'] by blast
next
  case na: False
  have "lasting F V' Q st" if n: "\<not> convicted F Q"
    unfolding lasting_def
  proof (intro allI impI, elim conjE)
    fix D' s assume D': "on_chain V' (rule F V') D'" "catches_up F V' (state D') s"
    have kn: "knows_real F Q s'" if "catches_up F V' s s'" for s'
      using catches_up_knows_real[OF catches_up_trans[OF D'(2) that] on_chain_knows_real[OF D'(1)]] .
    note E = backed_real(1)[OF V(3-5) b]
    obtain t where t: "inst.real Q (rule F Q) t E c" using backed_real(2)[OF V(3-5) b] by blast
    have h: "length (chain (start E)) \<le> h" "mach.holds_at (cdig c) h (carries st)" using b unfolding backed_def by blast+
    obtain s' where s': "catches_up F V' s s'" "walks s' Q (rule F Q) (anchor F Q) E" using climb_real[OF n na kn[OF catches_up_refl] E] by blast
    have "\<exists>\<rho>. ok F s'' Q st \<rho>" if u: "catches_up F V' s' s''" for s''
    proof -
      have "walks s'' Q (rule F Q) (anchor F Q) E" by (rule walks_mono[OF s'(2)]) (use catches_up_effect[OF u] in blast)
      from accepts_real[OF n E t h this kn[OF catches_up_trans[OF s'(1) u]]] show ?thesis .
    qed
    then show "\<exists>s'. catches_up F V' s s' \<and> (\<forall>s''. catches_up F V' s' s'' \<longrightarrow> (\<exists>\<rho>. ok F s'' Q st \<rho>))" using s'(1) by blast
  qed
  then show ?thesis by blast
qed

corollary innocent_one_face: "\<not> convicted F Q \<Longrightarrow> one_face F Q"
  unfolding one_face_def using one_face_or_conviction by blast

end

end
