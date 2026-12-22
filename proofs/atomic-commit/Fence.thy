(* Following an instance across roster changes: successors, walks, acceptance (V1, V2),
   true entries, and the fence (Proposition 22). *)
theory Fence
  imports Instances
begin

context instance_run
begin

section \<open>Successors and sequences of entries\<close>

text \<open>\<open>K t E c\<close> is any collection of uses of certificates: at time \<open>t\<close>, certificate \<open>c\<close> under entry \<open>E\<close>.
  \<open>entries K A\<close> are the entries reached from \<open>A\<close> by hand-offs in the collection.\<close>

type_synonym (in -) ('m1, 'd1) uses = "nat \<Rightarrow> ('m1, 'd1) entry \<Rightarrow> ('m1, 'd1) cert \<Rightarrow> bool"

inductive entries :: "('m, 'd) uses \<Rightarrow> ('m, 'd) entry \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool" for K A where
  entries_base: "entries K A A"
| entries_next: "\<lbrakk>entries K A E; K t E c; closes c E'\<rbrakk> \<Longrightarrow> entries K A E'"

text \<open>The condition that the proof of the fence uses, and no more: any two uses under one entry share a
  signer that is still honest at the later of the two times.\<close>

definition linked :: "('m, 'd) uses \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool" where
  "linked K A \<longleftrightarrow> (\<forall>E t c t' c'. entries K A E \<and> K t E c \<and> K t' E c' \<longrightarrow>
     exists_at t c \<and> cepoch c = epoch E \<and> chead c = start E
     \<and> (\<exists>m \<in> signers c \<inter> signers c'. m \<notin> corrupt (max t t') (epoch E)))"

lemma linked_pair:
  assumes "linked K A" "entries K A E" "K t E c" "K t' E c'"
  shows "proper_digest (epoch E) (start E) (cdig c)"
    and "prefix (chain (cdig c)) (chain (cdig c')) \<or> prefix (chain (cdig c')) (chain (cdig c))"
    and "\<lbrakk>closes c E1\<rbrakk> \<Longrightarrow> prefix (chain (cdig c')) (chain (cdig c))"
    and "\<lbrakk>closes c E1; closes c' E2\<rbrakk> \<Longrightarrow> E1 = E2"
proof -
  have x: "exists_at t c" "exists_at t' c'" "cepoch c = epoch E" "cepoch c' = epoch E" "chead c = start E" "chead c' = start E"
    using assms unfolding linked_def by blast+
  obtain m where m: "m \<in> signers c" "m \<in> signers c'" "m \<notin> corrupt (max t t') (epoch E)"
    using assms unfolding linked_def by blast
  let ?L = "sent (max t t') (epoch E) m"
  have f: "follows (epoch E) ?L" using honest m by blast
  have i: "(start E, cdig c) \<in> set ?L" "(start E, cdig c') \<in> set ?L"
    using exists_at_mono[OF x(1), of "max t t'"] exists_at_mono[OF x(2), of "max t t'"] m x
    unfolding exists_at_def by auto
  show p: "proper_digest (epoch E) (start E) (cdig c)" using follows_proper[OF f i(1)] .
  have p': "proper_digest (epoch E) (start E) (cdig c')" using follows_proper[OF f i(2)] .
  show cmp: "prefix (chain (cdig c)) (chain (cdig c')) \<or> prefix (chain (cdig c')) (chain (cdig c))"
    using follows_comparable(2)[OF f i] .
  show last: "prefix (chain (cdig c')) (chain (cdig c))" if "closes c E1"
  proof -
    have "hands (last (chain (cdig c))) \<noteq> {}" using that unfolding closes_def by auto
    then show ?thesis using cmp nothing_after_hand_off[OF p _ p'] by auto
  qed
  show "E1 = E2" if cl: "closes c E1" "closes c' E2"
  proof -
    have h: "hands (last (chain (cdig c))) \<noteq> {}" "hands (last (chain (cdig c'))) \<noteq> {}"
      using cl unfolding closes_def by auto
    have D: "cdig c = cdig c'"
      using cmp nothing_after_hand_off[OF p h(1) p'] nothing_after_hand_off[OF p' h(2) p] by auto
    obtain bs where bs: "bs \<noteq> []" "chain (cdig c) = chain (start E) @ bs"
      and r: "run (epoch E) (length (chain (start E))) (state (start E)) bs = Some (state (cdig c))"
      using p unfolding proper_digest_def epoch_seq_def by auto
    have "last (chain (cdig c)) \<in> set bs" using bs by simp
    then obtain h s s' where "step (epoch E) h s (last (chain (cdig c))) = Some s'" using run_step_of r by blast
    then have "(epoch E1, roster E1) = (epoch E2, roster E2)"
      using one_hand_off cl D unfolding closes_def by metis
    then show ?thesis using cl D unfolding closes_def by (simp add: entry.expand)
  qed
qed

lemma entries_epoch: "\<lbrakk>linked K A; entries K A E\<rbrakk> \<Longrightarrow> epoch A \<le> epoch E \<and> (epoch E = epoch A \<longrightarrow> E = A)"
proof (rotate_tac 1, induction rule: entries.induct)
  case (entries_next E t c E')
  then have "cepoch c = epoch E" unfolding linked_def by blast
  then show ?case using entries_next unfolding closes_def by auto
qed auto

text \<open>At most one entry per epoch.\<close>

lemma entries_unique:
  assumes l: "linked K A"
  shows "\<lbrakk>entries K A E; entries K A E'; epoch E = epoch E'\<rbrakk> \<Longrightarrow> E = E'"
proof (induction arbitrary: E' rule: entries.induct)
  case entries_base
  then show ?case using entries_epoch[OF l] by metis
next
  case (entries_next E t c E1)
  have e: "cepoch c = epoch E" using l entries_next.hyps unfolding linked_def by blast
  have E1: "epoch E1 = Suc (epoch E)" using e entries_next.hyps unfolding closes_def by simp
  show ?case using entries_next.prems(1)
  proof cases
    case entries_base
    then show ?thesis using entries_epoch[OF l entries_next.hyps(1)] E1 entries_next.prems(2) by simp
  next
    case n: (entries_next E0 t0 c0)
    have "cepoch c0 = epoch E0" using l n unfolding linked_def by blast
    then have "epoch E0 = epoch E" using n E1 entries_next.prems(2) unfolding closes_def by simp
    then have "E = E0" using entries_next.IH n by simp
    then show ?thesis using linked_pair(4)[OF l entries_next.hyps(1,2)] n entries_next.hyps(3) by blast
  qed
qed

text \<open>Whatever is used under an entry is under every later closing digest.\<close>

lemma used_before:
  assumes l: "linked K A" and E: "entries K A E" "K t E c"
  shows "\<lbrakk>entries K A E'; epoch E < epoch E'\<rbrakk> \<Longrightarrow> prefix (chain (cdig c)) (chain (start E'))"
proof (induction rule: entries.induct)
  case entries_base
  then show ?case using entries_epoch[OF l E(1)] by simp
next
  case (entries_next E0 t0 c0 E1)
  have e: "cepoch c0 = epoch E0" using l entries_next.hyps unfolding linked_def by blast
  have s: "start E1 = cdig c0" "epoch E1 = Suc (epoch E0)" using entries_next.hyps e unfolding closes_def by auto
  show ?case
  proof (cases "epoch E = epoch E0")
    case True
    then have "E = E0" using entries_unique[OF l E(1) entries_next.hyps(1)] by simp
    then show ?thesis using linked_pair(3)[OF l entries_next.hyps(1,2) _ entries_next.hyps(3)] E(2) s by simp
  next
    case False
    then have "prefix (chain (cdig c)) (chain (start E0))" using entries_next s by simp
    moreover have "prefix (chain (start E0)) (chain (cdig c0))"
      using linked_pair(1)[OF l entries_next.hyps(1,2,2)] unfolding proper_digest_def by auto
    ultimately show ?thesis using s by (metis prefix_order.trans)
  qed
qed

theorem one_chain_across:
  assumes l: "linked K A" and E: "entries K A E" "K t E c" and E': "entries K A E'" "K t' E' c'"
  shows "prefix (chain (cdig c)) (chain (cdig c')) \<or> prefix (chain (cdig c')) (chain (cdig c))"
proof -
  have lt: "prefix (chain (cdig c1)) (chain (cdig c2))"
    if "entries K A E1" "K t1 E1 c1" "entries K A E2" "K t2 E2 c2" "epoch E1 < epoch E2" for E1 t1 c1 E2 t2 c2
  proof -
    have "prefix (chain (start E2)) (chain (cdig c2))"
      using linked_pair(1)[OF l that(3,4,4)] unfolding proper_digest_def by auto
    then show ?thesis using used_before[OF l that(1,2,3,5)] prefix_order.trans by blast
  qed
  show ?thesis
  proof (cases "epoch E" "epoch E'" rule: linorder_cases)
    case less then show ?thesis using lt[OF E E'] by simp
  next
    case greater then show ?thesis using lt[OF E' E] by simp
  next
    case equal then have "E = E'" using entries_unique[OF l] E E' by blast
    then show ?thesis using linked_pair(2)[OF l E] E' by blast
  qed
qed

text \<open>A chain that is valid epoch by epoch from the entry \<open>A\<close> on.\<close>

inductive lawful :: "('m, 'd) entry \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool" for A where
  lawful_base: "lawful A A"
| lawful_next: "\<lbrakk>lawful A E; proper_digest (epoch E) (start E) (start E');
     (epoch E', roster E') \<in> hands (last (chain (start E'))); epoch E' = Suc (epoch E)\<rbrakk> \<Longrightarrow> lawful A E'"

definition valid_chain :: "('m, 'd) entry \<Rightarrow> 'd \<Rightarrow> bool" where
  "valid_chain A D \<longleftrightarrow> (\<exists>E. lawful A E \<and> proper_digest (epoch E) (start E) D)"

lemma entries_lawful:
  assumes l: "linked K A"
  shows "entries K A E \<Longrightarrow> lawful A E"
proof (induction rule: entries.induct)
  case (entries_next E t c E')
  have "cepoch c = epoch E" using l entries_next.hyps unfolding linked_def by blast
  then show ?case
    using entries_next.IH entries_next.hyps(3) linked_pair(1)[OF l entries_next.hyps(1,2,2)]
    unfolding closes_def by (metis lawful_next)
qed (rule lawful_base)

lemma used_valid: "\<lbrakk>linked K A; entries K A E; K t E c\<rbrakk> \<Longrightarrow> valid_chain A (cdig c)"
  unfolding valid_chain_def using entries_lawful[of K A E] linked_pair(1)[of K A E t c t c] by blast

text \<open>All digests used, in any finite number, lie on one valid chain.\<close>

theorem one_valid_chain:
  assumes l: "linked K A" and fin: "finite X" "X \<noteq> {}"
    and X: "\<And>D. D \<in> X \<Longrightarrow> \<exists>E t c. entries K A E \<and> K t E c \<and> cdig c = D"
  shows "\<exists>D \<in> X. valid_chain A D \<and> (\<forall>D' \<in> X. prefix (chain D') (chain D))"
proof -
  obtain D where D: "D \<in> X" "\<forall>D' \<in> X. length (chain D') \<le> length (chain D)"
  proof -
    have "Max ((\<lambda>D. length (chain D)) ` X) \<in> (\<lambda>D. length (chain D)) ` X" using fin by simp
    then obtain D where "D \<in> X" "length (chain D) = Max ((\<lambda>D. length (chain D)) ` X)" by force
    then show ?thesis using that[of D] fin by simp
  qed
  have "prefix (chain D') (chain D)" if "D' \<in> X" for D'
  proof -
    have "prefix (chain D') (chain D) \<or> prefix (chain D) (chain D')"
      using X[OF that] X[OF D(1)] one_chain_across[OF l] by blast
    then show ?thesis using D(2) that by (metis prefix_length_le prefix_length_prefix prefix_order.refl)
  qed
  then show ?thesis using D(1) X[OF D(1)] used_valid[OF l] by blast
qed

section \<open>True entries, and an instance that serves safely\<close>

text \<open>Counted certificates that existed at some time when the roster of their entry was safe. The true entries
  are those reached from the first entry \<open>E0\<close> by such certificates.\<close>

definition timely :: "'m rule \<Rightarrow> ('m, 'd) uses" where
  "timely \<kappa> t E c \<longleftrightarrow> exists_at t c \<and> counts \<kappa> E c \<and> safe \<kappa> E t"

abbreviation true_entry :: "'m rule \<Rightarrow> ('m, 'd) entry \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool" where
  "true_entry \<kappa> E0 \<equiv> entries (timely \<kappa>) E0"

lemma safe_antimono: "\<lbrakk>safe \<kappa> E t'; t \<le> t'; finite (members (roster E))\<rbrakk> \<Longrightarrow> safe \<kappa> E t"
proof -
  assume a: "safe \<kappa> E t'" "t \<le> t'" "finite (members (roster E))"
  have "card (corrupt t (epoch E) \<inter> members (roster E)) \<le> card (corrupt t' (epoch E) \<inter> members (roster E))"
    using a corrupt_mono[OF a(2)] by (intro card_mono) auto
  then show "safe \<kappa> E t" using a(1) unfolding safe_def by linarith
qed

lemma linked_timely: "linked (timely \<kappa>) A"
  unfolding linked_def
proof (intro allI impI, elim conjE)
  fix E t c t' c' assume u: "timely \<kappa> t E c" "timely \<kappa> t' E c'"
  have "safe \<kappa> E (max t t')" using u unfolding timely_def by (simp add: max_def)
  then show "exists_at t c \<and> cepoch c = epoch E \<and> chead c = start E
     \<and> (\<exists>m \<in> signers c \<inter> signers c'. m \<notin> corrupt (max t t') (epoch E))"
    using u safe_shared_honest[of \<kappa> E c c'] unfolding timely_def counts_def by blast
qed

text \<open>Each epoch has at most one true entry (first step of the paper's proof).\<close>

theorem one_true_entry:
  "\<lbrakk>true_entry \<kappa> E0 E; true_entry \<kappa> E0 E'; epoch E = epoch E'\<rbrakk> \<Longrightarrow> E = E'"
  using entries_unique[OF linked_timely] .

text \<open>Steady (S1): the roster of each true entry is safe until a hand-off
  receipt under that entry exists (including the time at which it first exists).\<close>

definition closed_by :: "'m rule \<Rightarrow> ('m, 'd) entry \<Rightarrow> nat \<Rightarrow> bool" where
  "closed_by \<kappa> E t \<longleftrightarrow> (\<exists>c E'. exists_at t c \<and> counts \<kappa> E c \<and> closes c E')"

definition serves :: "'m rule \<Rightarrow> ('m, 'd) entry \<Rightarrow> nat \<Rightarrow> bool" where
  "serves \<kappa> E t \<longleftrightarrow> (\<forall>t' < t. \<not> closed_by \<kappa> E t')"

definition steady :: "'m rule \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool" where
  "steady \<kappa> E0 \<longleftrightarrow> (\<forall>E t. true_entry \<kappa> E0 E \<and> serves \<kappa> E t \<longrightarrow> safe \<kappa> E t)"

text \<open>What the instance itself certified: digests certified by a serves roster of a true entry.\<close>

definition own :: "'m rule \<Rightarrow> ('m, 'd) entry \<Rightarrow> ('m, 'd) uses" where
  "own \<kappa> E0 t E c \<longleftrightarrow> true_entry \<kappa> E0 E \<and> serves \<kappa> E t \<and> exists_at t c \<and> counts \<kappa> E c"

lemma own_timely: "\<lbrakk>steady \<kappa> E0; own \<kappa> E0 t E c\<rbrakk> \<Longrightarrow> timely \<kappa> t E c"
  unfolding steady_def own_def timely_def by blast

end

section \<open>Verifiers of a lane\<close>

text \<open>\<open>V\<close>: the safe verifiers of a lane. \<open>A\<close>: the anchor that the founding record gives for the instance.
  \<open>recorded v t E c E'\<close>: at time \<open>t\<close>, in this lane or another with the same rule, \<open>v\<close> records \<open>E'\<close> as the successor
  of \<open>E\<close> on certificate \<open>c\<close>. \<open>E\<close> need not be true, and nothing relates it to \<open>A\<close>: a stranger's record may name any anchor.
  \<open>accepted v t D h\<close>: at time \<open>t\<close>, \<open>v\<close> accepts in this lane the statements of the block at height \<open>h\<close> under \<open>D\<close>.\<close>

locale followers = instance_run chain state step hands sent corrupt
  for chain :: "'d \<Rightarrow> 'b list" and state :: "'d \<Rightarrow> 's" and step and hands :: "'b \<Rightarrow> (nat \<times> 'm roster) set"
    and sent corrupt +
  fixes V :: "'v set"
    and \<kappa> :: "'m rule"
    and A :: "('m, 'd) entry"
    and recorded :: "'v \<Rightarrow> nat \<Rightarrow> ('m, 'd) entry \<Rightarrow> ('m, 'd) cert \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool"
    and accepted :: "'v \<Rightarrow> nat \<Rightarrow> 'd \<Rightarrow> nat \<Rightarrow> bool"
  assumes V1: "\<lbrakk>v \<in> V; recorded v t E c E'\<rbrakk> \<Longrightarrow> exists_at t c \<and> counts \<kappa> E c \<and> closes c E'"
    and V1_first_stays: "\<lbrakk>v \<in> V; recorded v t E c E1; recorded v t' E c' E2\<rbrakk> \<Longrightarrow> t = t' \<and> c = c' \<and> E1 = E2"
begin

text \<open>The walk from the anchor along the recorded successors.\<close>

inductive walk :: "'v \<Rightarrow> nat \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool" for v t where
  walk_anchor: "walk v t A"
| walk_next: "\<lbrakk>walk v t E; recorded v t0 E c E'; t0 \<le> t\<rbrakk> \<Longrightarrow> walk v t E'"

text \<open>The two cases of (V2).\<close>

definition under_newest :: "'v \<Rightarrow> nat \<Rightarrow> ('m, 'd) entry \<Rightarrow> ('m, 'd) cert \<Rightarrow> nat \<Rightarrow> bool" where
  "under_newest v t E c h \<longleftrightarrow> walk v t E \<and> (\<nexists>t0 c' E'. t0 \<le> t \<and> recorded v t0 E c' E')
     \<and> exists_at t c \<and> counts \<kappa> E c \<and> length (chain (start E)) \<le> h \<and> h < length (chain (cdig c))"

definition under_closing :: "'v \<Rightarrow> nat \<Rightarrow> ('m, 'd) entry \<Rightarrow> ('m, 'd) entry \<Rightarrow> nat \<Rightarrow> bool" where
  "under_closing v t E E' h \<longleftrightarrow> walk v t E \<and> (\<exists>t0 c. t0 \<le> t \<and> recorded v t0 E c E')
     \<and> length (chain (start E)) \<le> h \<and> h < length (chain (start E'))"

definition V2 :: bool where
  "V2 \<longleftrightarrow> (\<forall>v \<in> V. \<forall>t D h. accepted v t D h \<longrightarrow>
      (\<exists>E c. under_newest v t E c h \<and> D = cdig c) \<or> (\<exists>E E'. under_closing v t E E' h \<and> D = start E'))"

text \<open>The uses of certificates that matter for this lane: a successor recorded for an entry that a safe verifier
  of the lane walks to, and a statement accepted under a newest entry.\<close>

definition lane_use :: "('m, 'd) uses" where
  "lane_use t E c \<longleftrightarrow> (\<exists>v \<in> V. (\<exists>t' E'. walk v t' E \<and> recorded v t E c E')
      \<or> (\<exists>h. under_newest v t E c h \<and> accepted v t (cdig c) h))"

lemma walk_entries: "\<lbrakk>v \<in> V; walk v t E\<rbrakk> \<Longrightarrow> entries lane_use A E"
proof (rotate_tac 1, induction rule: walk.induct)
  case (walk_next E t0 c E')
  then have "lane_use t0 E c" unfolding lane_use_def by blast
  then show ?case using walk_next V1[OF walk_next.prems walk_next.hyps(2)] entries_next by blast
qed (rule entries_base)

lemma accepted_use:
  assumes "V2" "v \<in> V" "accepted v t D h"
  shows "\<exists>E t0 c. entries lane_use A E \<and> lane_use t0 E c \<and> cdig c = D \<and> h < length (chain D)"
  using assms(1)[unfolded V2_def, rule_format, OF assms(2,3)]
proof (elim disjE exE conjE)
  fix E c assume a: "under_newest v t E c h" "D = cdig c"
  then have "lane_use t E c" unfolding lane_use_def using assms by blast
  then show ?thesis using a walk_entries[OF assms(2)] unfolding under_newest_def by blast
next
  fix E E' assume a: "under_closing v t E E' h" "D = start E'"
  then obtain t0 c where r: "walk v t E" "recorded v t0 E c E'" unfolding under_closing_def by blast
  then have "lane_use t0 E c" unfolding lane_use_def using assms by blast
  moreover have "cdig c = D" using V1[OF assms(2) r(2)] a unfolding closes_def by simp
  moreover have "h < length (chain D)" using a unfolding under_closing_def by simp
  ultimately show ?thesis using walk_entries[OF assms(2) r(1)] by blast
qed

subsection \<open>The fence, under the weakest hypothesis that the proof needs\<close>

text \<open>Nothing is assumed about the anchor except that the verifiers share it.\<close>

theorem fence_general:
  assumes "V2" "linked lane_use A" "v \<in> V" "accepted v t D h" "v' \<in> V" "accepted v' t' D' h'"
  shows "prefix (chain D) (chain D') \<or> prefix (chain D') (chain D)" "valid_chain A D"
  using accepted_use[OF assms(1,3,4)] accepted_use[OF assms(1,5,6)] one_chain_across[OF assms(2)] used_valid[OF assms(2)]
  by blast+

text \<open>So agreement on contradictory statements does not need the anchor to be true, only shared.\<close>

corollary no_contradiction_from_any_anchor:
  assumes "V2" "linked lane_use A" "v \<in> V" "accepted v t D h" "v' \<in> V" "accepted v' t' D' h'"
    and c: "contradictory P Q" and "holds_at D h P" "holds_at D' h' Q"
    and "length (chain (start A)) \<le> h" "length (chain (start A)) \<le> h'"
  shows False
proof -
  have seq: "\<exists>bs s. chain D0 = chain (start A) @ bs \<and> valid_seq (length (chain (start A))) (state (start A)) bs s"
    if vD: "valid_chain A D0" for D0
  proof -
    have seg: "\<exists>bs. chain D2 = chain D1 @ bs \<and> valid_seq (length (chain D1)) (state D1) bs (state D2)" if "proper_digest e D1 D2" for e D1 D2
      using that run_valid_seq unfolding proper_digest_def epoch_seq_def by blast
    have l: "lawful A E \<Longrightarrow> \<exists>bs. chain (start E) = chain (start A) @ bs
        \<and> valid_seq (length (chain (start A))) (state (start A)) bs (state (start E))" for E
    proof (induction rule: lawful.induct)
      case (lawful_next E E')
      then obtain bs cs where "chain (start E) = chain (start A) @ bs" "valid_seq (length (chain (start A))) (state (start A)) bs (state (start E))"
        "chain (start E') = chain (start E) @ cs" "valid_seq (length (chain (start E))) (state (start E)) cs (state (start E'))"
        using seg by blast
      then show ?case using valid_seq_append by fastforce
    qed (auto intro: valid_nil)
    obtain E where E: "lawful A E" "proper_digest (epoch E) (start E) D0" using vD unfolding valid_chain_def by blast
    obtain bs cs where "chain (start E) = chain (start A) @ bs" "valid_seq (length (chain (start A))) (state (start A)) bs (state (start E))"
        "chain D0 = chain (start E) @ cs" "valid_seq (length (chain (start E))) (state (start E)) cs (state D0)"
      using l[OF E(1)] seg[OF E(2)] by blast
    then show ?thesis using valid_seq_append by fastforce
  qed
  have no: False if D0: "valid_chain A D0" "holds_at D0 h P" "holds_at D0 h' Q" for D0
  proof -
    obtain bs s where bs: "chain D0 = chain (start A) @ bs" "valid_seq (length (chain (start A))) (state (start A)) bs s"
      using seq[OF D0(1)] by blast
    have "\<exists>b \<in> set bs. X b" if "holds_at D0 i X" "length (chain (start A)) \<le> i" for i X
      using that bs(1) unfolding holds_at_def by (metis add_diff_inverse_nat length_append linorder_not_less nat_add_left_cancel_less nth_append nth_mem)
    then show False using c bs(2) D0(2,3) assms(10,11) unfolding contradictory_def by blast
  qed
  have up: "holds_at D2 i X" if "prefix (chain D1) (chain D2)" "holds_at D1 i X" for D1 D2 i X
    using that unfolding holds_at_def by (auto simp: prefix_def nth_append)
  show False
    using fence_general(1)[OF assms(1-6)] no[OF fence_general(2)[OF assms(1-6)]] no[OF fence_general(2)[OF assms(1,2,5,6,3,4)]] up assms(8,9)
    by blast
qed

text \<open>In terms of numbers: whenever a safe verifier of the lane records a successor for an entry that its walk
  reads, or accepts under its newest entry, the roster of that entry is safe at that time.\<close>

definition fence_hypothesis :: bool where
  "fence_hypothesis \<longleftrightarrow> (\<forall>t E c. lane_use t E c \<longrightarrow> safe \<kappa> E t)"

lemma lane_use_counts: "lane_use t E c \<Longrightarrow> exists_at t c \<and> counts \<kappa> E c"
  unfolding lane_use_def under_newest_def using V1 by blast

lemma entries_mono: "\<lbrakk>\<And>t E c. K t E c \<Longrightarrow> K' t E c; entries K B E\<rbrakk> \<Longrightarrow> entries K' B E"
  by (rotate_tac 1, induction rule: entries.induct) (auto intro: entries_base entries_next)

lemma fence_hypothesis_timely: "\<lbrakk>fence_hypothesis; lane_use t E c\<rbrakk> \<Longrightarrow> timely \<kappa> t E c"
  unfolding fence_hypothesis_def timely_def using lane_use_counts by blast

lemma lane_entries_timely: "\<lbrakk>fence_hypothesis; entries lane_use B E\<rbrakk> \<Longrightarrow> entries (timely \<kappa>) B E"
  by (rule entries_mono[of lane_use]) (rule fence_hypothesis_timely)

lemma fence_hypothesis_linked: "fence_hypothesis \<Longrightarrow> linked lane_use A"
proof -
  assume f: "fence_hypothesis"
  have "entries (timely \<kappa>) A E" if "entries lane_use A E" for E
    using lane_entries_timely[OF f that] .
  then show ?thesis using linked_timely[of \<kappa> A] fence_hypothesis_timely[OF f] unfolding linked_def by meson
qed

theorem fence:
  assumes "V2" "fence_hypothesis" "v \<in> V" "accepted v t D h" "v' \<in> V" "accepted v' t' D' h'"
  shows "prefix (chain D) (chain D') \<or> prefix (chain D') (chain D)" "valid_chain A D"
  using fence_general[OF assms(1) fence_hypothesis_linked[OF assms(2)] assms(3-6)] by blast+

subsection \<open>Proposition 22 as the paper states it\<close>

definition paper_hypothesis :: "('m, 'd) entry \<Rightarrow> bool" where
  "paper_hypothesis E0 \<longleftrightarrow> (\<forall>v \<in> V. \<forall>t E c. true_entry \<kappa> E0 E \<and> epoch A \<le> epoch E
      \<and> ((\<exists>E'. recorded v t E c E') \<or> (\<exists>h. under_newest v t E c h \<and> accepted v t (cdig c) h)) \<longrightarrow> safe \<kappa> E t)"

lemma entries_trans: "\<lbrakk>entries K B B'; entries K B' E\<rbrakk> \<Longrightarrow> entries K B E"
  by (rotate_tac 1, induction rule: entries.induct) (auto intro: entries_next)

lemma paper_walk_true:
  assumes "true_entry \<kappa> E0 A" "paper_hypothesis E0" "v \<in> V"
  shows "walk v t E \<Longrightarrow> true_entry \<kappa> E0 E \<and> epoch A \<le> epoch E"
proof (induction rule: walk.induct)
  case (walk_next E t0 c E')
  have r: "exists_at t0 c" "counts \<kappa> E c" "closes c E'" using V1[OF assms(3) walk_next.hyps(2)] by auto
  have "safe \<kappa> E t0" using assms(2,3) walk_next unfolding paper_hypothesis_def by blast
  then have "timely \<kappa> t0 E c" using r unfolding timely_def by blast
  moreover have "epoch E' = Suc (epoch E)" using r unfolding closes_def counts_def by simp
  ultimately show ?case using walk_next r entries_next by (metis le_SucI)
qed (use assms(1) in auto)

theorem paper_hypothesis_stronger:
  assumes "true_entry \<kappa> E0 A" "paper_hypothesis E0"
  shows "fence_hypothesis"
  unfolding fence_hypothesis_def lane_use_def
  using paper_walk_true[OF assms] assms(2) unfolding paper_hypothesis_def under_newest_def by blast

text \<open>Proposition 22: all accepted statements, in any finite number, lie on one chain that is valid from the
  first block of the instance on.\<close>

theorem proposition_22_fence:
  assumes "V2" "true_entry \<kappa> E0 A" "paper_hypothesis E0"
    and "finite X" "X \<noteq> {}" "\<And>D h. (D, h) \<in> X \<Longrightarrow> \<exists>v \<in> V. \<exists>t. accepted v t D h"
  shows "\<exists>D. valid_chain E0 D \<and> (\<forall>(D', h) \<in> X. prefix (chain D') (chain D) \<and> h < length (chain D')
             \<and> chain D' ! h = chain D ! h)"
proof -
  have f: "fence_hypothesis" using paper_hypothesis_stronger assms(2,3) .
  have u: "\<exists>E t c. true_entry \<kappa> E0 E \<and> timely \<kappa> t E c \<and> cdig c = D \<and> h < length (chain D)" if Dh: "(D, h) \<in> X" for D h
  proof -
    obtain v t where "v \<in> V" "accepted v t D h" using assms(6) Dh by blast
    then obtain E t0 c where "entries lane_use A E" "lane_use t0 E c" "cdig c = D" "h < length (chain D)"
      using accepted_use[OF assms(1)] by blast
    then show ?thesis using fence_hypothesis_timely[OF f, of t0 E c] lane_entries_timely[OF f, of A E]
      entries_trans[OF assms(2), of E] by blast
  qed
  have "\<exists>D \<in> fst ` X. valid_chain E0 D \<and> (\<forall>D' \<in> fst ` X. prefix (chain D') (chain D))"
    using assms(4,5) u by (intro one_valid_chain[OF linked_timely]) (fastforce+)
  then obtain D where D: "valid_chain E0 D" "\<forall>D' \<in> fst ` X. prefix (chain D') (chain D)" by blast
  have "\<forall>(D', h) \<in> X. prefix (chain D') (chain D) \<and> h < length (chain D') \<and> chain D' ! h = chain D ! h"
    using D(2) u by (fastforce simp: prefix_def nth_append)
  then show ?thesis using D(1) by blast
qed

text \<open>The sufficient condition after the proposition: from the anchor on, the roster of each true entry stays safe until
  every safe verifier of the lane has recorded the successor of that entry.\<close>

theorem sufficient_condition:
  assumes "\<And>E t v. \<lbrakk>true_entry \<kappa> E0 E; epoch A \<le> epoch E; v \<in> V; \<nexists>t0 c E'. t0 < t \<and> recorded v t0 E c E'\<rbrakk> \<Longrightarrow> safe \<kappa> E t"
  shows "paper_hypothesis E0"
  unfolding paper_hypothesis_def
proof (intro ballI allI impI, elim conjE disjE)
  fix v t E c
  assume v: "v \<in> V" and E: "true_entry \<kappa> E0 E" "epoch A \<le> epoch E"
  show "safe \<kappa> E t" if "\<exists>E'. recorded v t E c E'"
    using that assms[OF E v] V1_first_stays[OF v] by (metis less_irrefl)
  show "safe \<kappa> E t" if "\<exists>h. under_newest v t E c h \<and> accepted v t (cdig c) h"
    using that assms[OF E v] unfolding under_newest_def by (metis less_imp_le)
qed

subsection \<open>Safe instances: what they certified and what was accepted of them is one chain\<close>

theorem own_and_accepted:
  assumes "V2" "true_entry \<kappa> E0 A" "paper_hypothesis E0" "steady \<kappa> E0"
    and "own \<kappa> E0 t E c" and "v \<in> V" "accepted v t' D h"
  shows "prefix (chain (cdig c)) (chain D) \<or> prefix (chain D) (chain (cdig c))"
proof -
  have f: "fence_hypothesis" using paper_hypothesis_stronger assms(2,3) .
  obtain E' t0 c' where a: "entries lane_use A E'" "lane_use t0 E' c'" "cdig c' = D"
    using accepted_use[OF assms(1,6,7)] by blast
  have "true_entry \<kappa> E0 E'"
    using entries_trans[OF assms(2) lane_entries_timely[OF f a(1)]] .
  then show ?thesis
    using one_chain_across[OF linked_timely, of \<kappa> E0 E t c E' t0 c'] own_timely[OF assms(4,5)] assms(5)
      fence_hypothesis_timely[OF f a(2)] a(3) unfolding own_def by blast
qed

end

end
