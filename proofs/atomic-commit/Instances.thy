(* Instances, rosters, entries, finality messages and certificates (Section 2 of the paper),
   with the evidence lemmas for one roster: Lemmas 1, 2 and 20. *)
theory Instances
  imports Main "HOL-Library.Sublist"
begin

section \<open>Rosters and threshold rules\<close>

text \<open>A roster carries its members and the numbers q and f. Its size n is counted.\<close>

datatype 'm roster = Roster (members: "'m set") (quorum: nat) (bound: nat)

abbreviation size_of :: "'m roster \<Rightarrow> nat" where
  "size_of R \<equiv> card (members R)"

text \<open>The check on the numbers: \<open>q \<le> n\<close> and \<open>2q - n \<ge> f + 1\<close>.\<close>

definition wf_roster :: "'m roster \<Rightarrow> bool" where
  "wf_roster R \<longleftrightarrow> finite (members R) \<and> quorum R \<le> size_of R \<and> size_of R + bound R + 1 \<le> 2 * quorum R"

text \<open>A threshold rule gives a threshold for every roster, between its quorum and its size.\<close>

type_synonym 'm rule = "'m roster \<Rightarrow> nat"

definition proper_rule :: "'m rule \<Rightarrow> bool" where
  "proper_rule \<kappa> \<longleftrightarrow> (\<forall>R. wf_roster R \<longrightarrow> quorum R \<le> \<kappa> R \<and> \<kappa> R \<le> size_of R)"

text \<open>An entry: an epoch, its roster with its numbers, and the closing digest of the epoch before.
  An anchor is an entry. A certificate: messages for one epoch, one carried closing digest and one
  digest, from a named set of signers. The height is the length of the digest's chain.\<close>

datatype ('m, 'd) entry = Entry (epoch: nat) (roster: "'m roster") (start: 'd)

datatype ('m, 'd) cert = Cert (cepoch: nat) (chead: 'd) (cdig: 'd) (signers: "'m set")

lemma shared_signers:
  assumes "finite M" "S \<subseteq> M" "S' \<subseteq> M" "k \<le> card S" "k' \<le> card S'"
  shows "k + k' \<le> card (S \<inter> S') + card M"
proof -
  have "card S + card S' = card (S \<union> S') + card (S \<inter> S')"
    using assms by (meson card_Un_Int finite_subset)
  moreover have "card (S \<union> S') \<le> card M" using assms by (simp add: card_mono)
  ultimately show ?thesis using assms by linarith
qed

section \<open>State machines, digests and valid sequences of blocks\<close>

text \<open>\<open>step e h s b\<close> executes block \<open>b\<close> at height \<open>h\<close> in epoch \<open>e\<close> from state \<open>s\<close>; \<open>None\<close> means that the
  block is invalid. \<open>hands b\<close> are the pairs of an epoch and a roster that hand-offs in \<open>b\<close> name. A digest
  commits to a chain of blocks and to a state, which an unsafe roster chooses as it likes.
  A statement is a property of the block that carries it.\<close>

locale machine =
  fixes chain :: "'d \<Rightarrow> 'b list"
    and state :: "'d \<Rightarrow> 's"
    and step :: "nat \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> 'b \<Rightarrow> 's option"
    and hands :: "'b \<Rightarrow> (nat \<times> 'm roster) set"
  assumes collision_free: "\<lbrakk>chain D = chain D'; state D = state D'\<rbrakk> \<Longrightarrow> D = D'"
    and one_hand_off: "\<lbrakk>step e h s b = Some s'; x \<in> hands b; y \<in> hands b\<rbrakk> \<Longrightarrow> x = y"
begin

fun run :: "nat \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> 'b list \<Rightarrow> 's option" where
  "run e h s [] = Some s"
| "run e h s (b # bs) = (case step e h s b of None \<Rightarrow> None | Some s' \<Rightarrow> run e (Suc h) s' bs)"

text \<open>Valid blocks of one epoch: valid under the state machine, and (F3) nothing follows a hand-off.\<close>

definition epoch_seq :: "nat \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> 'b list \<Rightarrow> 's \<Rightarrow> bool" where
  "epoch_seq e h s bs s' \<longleftrightarrow> run e h s bs = Some s' \<and> (\<forall>b \<in> set (butlast bs). hands b = {})"

text \<open>\<open>D\<close> is what an honest member may sign in epoch \<open>e\<close> when it carries \<open>H\<close>: it extends \<open>H\<close> properly, by
  blocks that are valid from the state that \<open>H\<close> commits to, and commits to the state that results
  ((F1), (F3), (F4)).\<close>

definition proper_digest :: "nat \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> bool" where
  "proper_digest e H D \<longleftrightarrow>
     (\<exists>bs. bs \<noteq> [] \<and> chain D = chain H @ bs \<and> epoch_seq e (length (chain H)) (state H) bs (state D))"

text \<open>What an honest member with durable records has signed in one epoch, in order: proper digests, one
  \<open>H\<close>, each digest extending the one before ((F1) to (F4)).\<close>

definition follows :: "nat \<Rightarrow> ('d \<times> 'd) list \<Rightarrow> bool" where
  "follows e L \<longleftrightarrow> (\<forall>(H, D) \<in> set L. proper_digest e H D) \<and> (\<forall>x \<in> set L. \<forall>y \<in> set L. fst x = fst y)
     \<and> successively (\<lambda>x y. prefix (chain (snd x)) (chain (snd y))) L"

text \<open>A set of messages of one member in one epoch is \<^emph>\<open>guilty\<close> if no honest member can have signed all of
  them.\<close>

definition guilty :: "nat \<Rightarrow> ('d \<times> 'd) set \<Rightarrow> bool" where
  "guilty e M \<longleftrightarrow> (\<nexists>L. follows e L \<and> M \<subseteq> set L)"

lemma follows_comparable:
  assumes "follows e L" "(H, D) \<in> set L" "(H', D') \<in> set L"
  shows "H = H'" "prefix (chain D) (chain D') \<or> prefix (chain D') (chain D)"
proof -
  show "H = H'" using assms unfolding follows_def by fastforce
  have "sorted_wrt (\<lambda>x y. prefix (chain (snd x)) (chain (snd y))) L"
    using assms(1) unfolding follows_def
    by (subst successively_conv_sorted_wrt[symmetric]) (auto intro: transpI prefix_order.trans)
  moreover obtain i j where "i < length L" "L ! i = (H, D)" "j < length L" "L ! j = (H', D')"
    using assms by (metis in_set_conv_nth)
  ultimately show "prefix (chain D) (chain D') \<or> prefix (chain D') (chain D)"
    by (metis linorder_cases prefix_order.refl snd_conv sorted_wrt_iff_nth_less)
qed

lemma follows_proper: "\<lbrakk>follows e L; (H, D) \<in> set L\<rbrakk> \<Longrightarrow> proper_digest e H D"
  unfolding follows_def by auto

lemma proper_digest_same:
  assumes "proper_digest e H D" "proper_digest e H D'" "chain D = chain D'"
  shows "D = D'"
  using assms unfolding proper_digest_def epoch_seq_def
  by (metis collision_free option.inject same_append_eq)

text \<open>A digest whose last block hands off is not extended within its epoch.\<close>

lemma nothing_after_hand_off:
  assumes D: "proper_digest e H D" and hd: "hands (last (chain D)) \<noteq> {}"
    and D': "proper_digest e H D'" and p: "prefix (chain D) (chain D')"
  shows "D = D'"
proof -
  obtain bs where bs: "bs \<noteq> []" "chain D = chain H @ bs" using D unfolding proper_digest_def by auto
  obtain bs' where bs': "chain D' = chain H @ bs'" "\<forall>b \<in> set (butlast bs'). hands b = {}"
    using D' unfolding proper_digest_def epoch_seq_def by auto
  obtain zs where zs: "bs' = bs @ zs" using p bs bs' by (auto simp: prefix_def)
  have "zs = []"
  proof (rule ccontr)
    assume "zs \<noteq> []"
    then have "last bs \<in> set (butlast bs')" using bs(1) zs by (simp add: butlast_append)
    then show False using hd bs bs'(2) by simp
  qed
  then show ?thesis using proper_digest_same[OF D D'] bs bs' zs by simp
qed

subsection \<open>Contradictory statements\<close>

text \<open>Valid blocks in sequence, whatever epochs they belong to.\<close>

inductive valid_seq :: "nat \<Rightarrow> 's \<Rightarrow> 'b list \<Rightarrow> 's \<Rightarrow> bool" where
  valid_nil: "valid_seq h s [] s"
| valid_cons: "\<lbrakk>step e h s b = Some s'; valid_seq (Suc h) s' bs s''\<rbrakk> \<Longrightarrow> valid_seq h s (b # bs) s''"

lemma valid_seq_append:
  "\<lbrakk>valid_seq h s bs s'; valid_seq (h + length bs) s' cs s''\<rbrakk> \<Longrightarrow> valid_seq h s (bs @ cs) s''"
  by (induction rule: valid_seq.induct) (auto intro: valid_cons)

lemma run_valid_seq: "run e h s bs = Some s' \<Longrightarrow> valid_seq h s bs s'"
  by (induction bs arbitrary: h s) (auto intro: valid_nil valid_cons split: option.splits)

text \<open>Contradictory: no sequence of valid blocks, from whatever state, contains both. The lemmas need it
  only for the blocks of one epoch.\<close>

definition contradictory :: "('b \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> bool" where
  "contradictory P Q \<longleftrightarrow> (\<forall>h s bs s'. valid_seq h s bs s' \<longrightarrow> \<not> ((\<exists>b \<in> set bs. P b) \<and> (\<exists>b \<in> set bs. Q b)))"

definition contradictory_in_epoch :: "('b \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> bool" where
  "contradictory_in_epoch P Q \<longleftrightarrow>
     (\<forall>e h s bs s'. epoch_seq e h s bs s' \<longrightarrow> \<not> ((\<exists>b \<in> set bs. P b) \<and> (\<exists>b \<in> set bs. Q b)))"

lemma contradictory_in_epochI: "contradictory P Q \<Longrightarrow> contradictory_in_epoch P Q"
  unfolding contradictory_def contradictory_in_epoch_def epoch_seq_def using run_valid_seq by blast

text \<open>Two hand-offs of one epoch that differ are contradictory.\<close>

lemma run_step_of: "\<lbrakk>run e h s bs = Some s'; b \<in> set bs\<rbrakk> \<Longrightarrow> \<exists>h s s'. step e h s b = Some s'"
  by (induction bs arbitrary: h s) (auto split: option.splits)

lemma hand_offs_contradictory:
  assumes "x \<noteq> y"
  shows "contradictory_in_epoch (\<lambda>b. x \<in> hands b) (\<lambda>b. y \<in> hands b)"
  unfolding contradictory_in_epoch_def
proof (intro allI impI notI, elim conjE bexE)
  fix e h s bs s' b b'
  assume r: "epoch_seq e h s bs s'" and b: "b \<in> set bs" "x \<in> hands b" and b': "b' \<in> set bs" "y \<in> hands b'"
  have "c = last bs" if "c \<in> set bs" "hands c \<noteq> {}" for c
  proof -
    have "bs = butlast bs @ [last bs]" using that(1) by (metis append_butlast_last_id empty_iff list.set(1))
    then have "c \<in> set (butlast bs) \<or> c = last bs"
      using that(1) by (metis Un_iff empty_iff insert_iff list.set set_append)
    then show ?thesis using that(2) r unfolding epoch_seq_def by blast
  qed
  then have "b = b'" using b b' by blast
  moreover obtain h s s' where "step e h s b = Some s'"
    using run_step_of b(1) r unfolding epoch_seq_def by blast
  ultimately show False using one_hand_off b(2) b'(2) assms by blast
qed

subsection \<open>Which pairs of messages are guilty\<close>

text \<open>\<open>holds_at D h P\<close>: the block at height \<open>h\<close> under \<open>D\<close> exists and carries the statement. A path to a
  height beyond the chain proves nothing.\<close>

definition holds_at :: "'d \<Rightarrow> nat \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> bool" where
  "holds_at D h P \<longleftrightarrow> h < length (chain D) \<and> P (chain D ! h)"

lemma guilty_mono: "\<lbrakk>guilty e M; M \<subseteq> M'\<rbrakk> \<Longrightarrow> guilty e M'"
  unfolding guilty_def by blast

lemma guilty_two_heads: "H \<noteq> H' \<Longrightarrow> guilty e {(H, D), (H', D')}"
  unfolding guilty_def using follows_comparable(1) by (metis insert_subset)

lemma guilty_two_chains:
  "\<lbrakk>\<not> prefix (chain D) (chain D'); \<not> prefix (chain D') (chain D)\<rbrakk> \<Longrightarrow> guilty e {(H, D), (H', D')}"
  unfolding guilty_def using follows_comparable(2) by (metis insert_subset)

lemma guilty_past_hand_off:
  assumes "hands (last (chain D)) \<noteq> {}" "prefix (chain D) (chain D')" "D \<noteq> D'"
  shows "guilty e {(H, D), (H', D')}"
  unfolding guilty_def
proof (rule notI, elim exE conjE)
  fix L assume L: "follows e L" "{(H, D), (H', D')} \<subseteq> set L"
  then have "H = H'" using follows_comparable(1)[of e L H D H' D'] by simp
  moreover have "proper_digest e H D" "proper_digest e H' D'" using follows_proper[OF L(1)] L(2) by auto
  ultimately show False using nothing_after_hand_off assms by blast
qed

lemma proper_digest_segment:
  assumes "proper_digest e H D" "holds_at D h P" "length (chain H) \<le> h"
  obtains bs where "chain D = chain H @ bs" "epoch_seq e (length (chain H)) (state H) bs (state D)" "\<exists>b \<in> set bs. P b"
proof -
  obtain bs where bs: "chain D = chain H @ bs" "epoch_seq e (length (chain H)) (state H) bs (state D)"
    using assms(1) unfolding proper_digest_def by auto
  have "chain D ! h = bs ! (h - length (chain H))" "h - length (chain H) < length bs"
    using assms(2,3) bs(1) unfolding holds_at_def by (auto simp: nth_append)
  then have "\<exists>b \<in> set bs. P b" using assms(2) unfolding holds_at_def by (metis nth_mem)
  then show ?thesis using that bs by blast
qed

lemma guilty_contradictory:
  assumes c: "contradictory_in_epoch P Q"
    and P: "holds_at D h P" "length (chain H) \<le> h" and Q: "holds_at D' h' Q" "length (chain H') \<le> h'"
  shows "guilty e {(H, D), (H', D')}"
  unfolding guilty_def
proof (rule notI, elim exE conjE)
  fix L assume L: "follows e L" "{(H, D), (H', D')} \<subseteq> set L"
  then have H: "H = H'" and pr: "prefix (chain D) (chain D') \<or> prefix (chain D') (chain D)"
    using follows_comparable[of e L H D H' D'] by simp_all
  have D: "proper_digest e H D" "proper_digest e H D'" using follows_proper[OF L(1)] L(2) H by auto
  obtain bs where bs: "chain D = chain H @ bs" "epoch_seq e (length (chain H)) (state H) bs (state D)" "\<exists>b \<in> set bs. P b"
    using proper_digest_segment[OF D(1) P] .
  obtain bs' where bs': "chain D' = chain H @ bs'" "epoch_seq e (length (chain H)) (state H) bs' (state D')" "\<exists>b \<in> set bs'. Q b"
    using proper_digest_segment[OF D(2) Q(1)] Q(2) H by blast
  have "set bs \<subseteq> set bs' \<or> set bs' \<subseteq> set bs" using pr bs(1) bs'(1) by (auto simp: prefix_def)
  then show False using c bs(2,3) bs'(2,3) unfolding contradictory_in_epoch_def by blast
qed

subsection \<open>Counting a certificate, and the successor it yields (V1)\<close>

text \<open>(V1), first sentence, with the repair that the digest extends the carried one properly.\<close>

definition counts :: "'m rule \<Rightarrow> ('m, 'd) entry \<Rightarrow> ('m, 'd) cert \<Rightarrow> bool" where
  "counts \<kappa> E c \<longleftrightarrow> cepoch c = epoch E \<and> chead c = start E \<and> signers c \<subseteq> members (roster E)
     \<and> finite (members (roster E)) \<and> \<kappa> (roster E) \<le> card (signers c) \<and> strict_prefix (chain (start E)) (chain (cdig c))"

text \<open>(V1), second sentence: a counted certificate whose digest ends in a block with the hand-off that names
  \<open>E'\<close>. The hand-off names the epoch, and the numbers of the roster are checked.\<close>

definition closes :: "('m, 'd) cert \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool" where
  "closes c E' \<longleftrightarrow> chain (cdig c) \<noteq> [] \<and> (epoch E', roster E') \<in> hands (last (chain (cdig c)))
     \<and> start E' = cdig c \<and> epoch E' = Suc (cepoch c) \<and> wf_roster (roster E')"

end

section \<open>Executions\<close>

text \<open>\<open>sent t e m\<close>: the messages (carried closing digest, digest) signed with the key of member \<open>m\<close> for epoch
  \<open>e\<close> up to time \<open>t\<close>. \<open>corrupt t e\<close>: the members whose key for epoch \<open>e\<close> the adversary has at time \<open>t\<close>. Both
  only grow. A roster may be corrupted long after its epoch. Rosters with the same epoch
  number may share members.\<close>

locale instance_run = machine chain state step hands
  for chain :: "'d \<Rightarrow> 'b list" and state :: "'d \<Rightarrow> 's" and step and hands :: "'b \<Rightarrow> (nat \<times> 'm roster) set" +
  fixes sent :: "nat \<Rightarrow> nat \<Rightarrow> 'm \<Rightarrow> ('d \<times> 'd) list"
    and corrupt :: "nat \<Rightarrow> nat \<Rightarrow> 'm set"
  assumes sent_mono: "t \<le> t' \<Longrightarrow> set (sent t e m) \<subseteq> set (sent t' e m)"
    and corrupt_mono: "t \<le> t' \<Longrightarrow> corrupt t e \<subseteq> corrupt t' e"
    and honest: "m \<notin> corrupt t e \<Longrightarrow> follows e (sent t e m)"
begin

text \<open>Signatures are unforgeable: a certificate exists once its signers have signed.\<close>

definition exists_at :: "nat \<Rightarrow> ('m, 'd) cert \<Rightarrow> bool" where
  "exists_at t c \<longleftrightarrow> (\<forall>m \<in> signers c. (chead c, cdig c) \<in> set (sent t (cepoch c) m))"

text \<open>Safe at time \<open>t\<close>: \<open>b \<le> 2\<kappa> - n - 1\<close>, written without subtraction.\<close>

definition safe :: "'m rule \<Rightarrow> ('m, 'd) entry \<Rightarrow> nat \<Rightarrow> bool" where
  "safe \<kappa> E t \<longleftrightarrow> card (corrupt t (epoch E) \<inter> members (roster E)) + size_of (roster E) + 1 \<le> 2 * \<kappa> (roster E)"

lemma exists_at_mono: "\<lbrakk>exists_at t c; t \<le> t'\<rbrakk> \<Longrightarrow> exists_at t' c"
  unfolding exists_at_def using sent_mono by blast

text \<open>An honest member is never guilty.\<close>

theorem guilty_is_corrupt: "\<lbrakk>guilty e M; M \<subseteq> set (sent t e m)\<rbrakk> \<Longrightarrow> m \<in> corrupt t e"
  unfolding guilty_def using honest by blast

lemma safe_shared_honest:
  assumes "counts \<kappa> E c" "counts \<kappa> E c'" "safe \<kappa> E t"
  shows "\<exists>m \<in> signers c \<inter> signers c'. m \<notin> corrupt t (epoch E)"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then have sub: "signers c \<inter> signers c' \<subseteq> corrupt t (epoch E) \<inter> members (roster E)"
    using assms unfolding counts_def by blast
  have fin: "finite (members (roster E))" using assms unfolding counts_def by blast
  have "\<kappa> (roster E) + \<kappa> (roster E) \<le> card (signers c \<inter> signers c') + size_of (roster E)"
    using assms fin unfolding counts_def by (intro shared_signers) auto
  also have "card (signers c \<inter> signers c') \<le> card (corrupt t (epoch E) \<inter> members (roster E))"
    using sub fin by (intro card_mono) auto
  finally show False using assms(3) unfolding safe_def by linarith
qed

subsection \<open>Lemma 1 (one chain)\<close>

theorem lemma_1_one_chain:
  assumes "safe \<kappa> E t" "counts \<kappa> E c" "counts \<kappa> E c'" "exists_at t c" "exists_at t c'"
  shows "proper_digest (epoch E) (start E) (cdig c)"
    and "prefix (chain (cdig c)) (chain (cdig c')) \<or> prefix (chain (cdig c')) (chain (cdig c))"
proof -
  obtain m where m: "m \<in> signers c \<inter> signers c'" "m \<notin> corrupt t (epoch E)"
    using safe_shared_honest assms by blast
  then have f: "follows (epoch E) (sent t (epoch E) m)" using honest by blast
  have i: "(start E, cdig c) \<in> set (sent t (epoch E) m)" "(start E, cdig c') \<in> set (sent t (epoch E) m)"
    using assms m unfolding exists_at_def counts_def by auto
  show "proper_digest (epoch E) (start E) (cdig c)" using follows_proper[OF f i(1)] .
  show "prefix (chain (cdig c)) (chain (cdig c')) \<or> prefix (chain (cdig c')) (chain (cdig c))"
    using follows_comparable(2)[OF f i] .
qed

subsection \<open>Lemma 2 (contradiction convicts) and Lemma 20 (two closings convict)\<close>

text \<open>Two certificates of one roster in one epoch, at thresholds \<open>k\<close> and \<open>k'\<close>. Nothing is assumed about the
  number of corrupt members, and the two may carry different closing digests.\<close>

definition of_roster :: "nat \<Rightarrow> 'm roster \<Rightarrow> nat \<Rightarrow> ('m, 'd) cert \<Rightarrow> bool" where
  "of_roster e R k c \<longleftrightarrow> cepoch c = e \<and> signers c \<subseteq> members R \<and> k \<le> card (signers c)"

text \<open>\<open>convicts t e R k S\<close>: the set \<open>S\<close> has at least \<open>k\<close> members of \<open>R\<close>, and the messages each signed in epoch \<open>e\<close>
  are such that no honest member can have signed them. By \<open>guilty_is_corrupt\<close> all are corrupt.\<close>

definition convicts :: "nat \<Rightarrow> nat \<Rightarrow> 'm roster \<Rightarrow> nat \<Rightarrow> 'm set \<Rightarrow> bool" where
  "convicts t e R k S \<longleftrightarrow> S \<subseteq> members R \<and> k \<le> card S \<and> (\<forall>m \<in> S. guilty e (set (sent t e m)))"

lemma convicts_corrupt: "convicts t e R k S \<Longrightarrow> S \<subseteq> corrupt t e \<inter> members R"
  unfolding convicts_def using guilty_is_corrupt by blast

lemma pair_convicts:
  assumes "finite (members R)" "of_roster e R k c" "of_roster e R k' c'" "exists_at t c" "exists_at t c'"
    and "guilty e {(chead c, cdig c), (chead c', cdig c')}"
  shows "convicts t e R (k + k' - size_of R) (signers c \<inter> signers c')"
  unfolding convicts_def
proof (intro conjI ballI)
  show "signers c \<inter> signers c' \<subseteq> members R" using assms unfolding of_roster_def by auto
  have "k + k' \<le> card (signers c \<inter> signers c') + size_of R"
    using assms unfolding of_roster_def by (intro shared_signers) auto
  then show "k + k' - size_of R \<le> card (signers c \<inter> signers c')" by linarith
  fix m assume "m \<in> signers c \<inter> signers c'"
  then have "{(chead c, cdig c), (chead c', cdig c')} \<subseteq> set (sent t e m)"
    using assms unfolding exists_at_def of_roster_def by auto
  then show "guilty e (set (sent t e m))" using guilty_mono assms(6) by blast
qed

theorem lemma_2_contradiction_convicts:
  assumes "finite (members R)" "of_roster e R k c" "of_roster e R k' c'" "exists_at t c" "exists_at t c'"
    and "contradictory_in_epoch P Q"
    and "holds_at (cdig c) h P" "length (chain (chead c)) \<le> h"
    and "holds_at (cdig c') h' Q" "length (chain (chead c')) \<le> h'"
  shows "convicts t e R (k + k' - size_of R) (signers c \<inter> signers c')"
    and "signers c \<inter> signers c' \<subseteq> corrupt t e"
proof -
  show "convicts t e R (k + k' - size_of R) (signers c \<inter> signers c')"
    using assms by (intro pair_convicts guilty_contradictory) auto
  then show "signers c \<inter> signers c' \<subseteq> corrupt t e" using convicts_corrupt by blast
qed

theorem lemma_20_forks_and_closings_convict:
  assumes "finite (members R)" "of_roster e R k c" "of_roster e R k' c'" "exists_at t c" "exists_at t c'"
    and "(\<not> prefix (chain (cdig c)) (chain (cdig c')) \<and> \<not> prefix (chain (cdig c')) (chain (cdig c)))
       \<or> (hands (last (chain (cdig c))) \<noteq> {} \<and> prefix (chain (cdig c)) (chain (cdig c')) \<and> cdig c \<noteq> cdig c')"
  shows "convicts t e R (k + k' - size_of R) (signers c \<inter> signers c')"
    and "signers c \<inter> signers c' \<subseteq> corrupt t e"
proof -
  have "guilty e {(chead c, cdig c), (chead c', cdig c')}"
    using assms(6) guilty_two_chains guilty_past_hand_off by blast
  then show "convicts t e R (k + k' - size_of R) (signers c \<inter> signers c')"
    using assms by (intro pair_convicts) auto
  then show "signers c \<inter> signers c' \<subseteq> corrupt t e" using convicts_corrupt by blast
qed

text \<open>In particular two hand-off receipts whose digests differ.\<close>

theorem lemma_20_two_closings_convict:
  assumes "finite (members R)" "of_roster e R k c" "of_roster e R k' c'" "exists_at t c" "exists_at t c'"
    and "hands (last (chain (cdig c))) \<noteq> {}" "hands (last (chain (cdig c'))) \<noteq> {}" "cdig c \<noteq> cdig c'"
  shows "convicts t e R (k + k' - size_of R) (signers c \<inter> signers c')"
    and "signers c \<inter> signers c' \<subseteq> corrupt t e"
proof -
  have "guilty e {(chead c, cdig c), (chead c', cdig c')}"
  proof -
    consider "prefix (chain (cdig c)) (chain (cdig c'))" | "prefix (chain (cdig c')) (chain (cdig c))"
      | "\<not> prefix (chain (cdig c)) (chain (cdig c'))" "\<not> prefix (chain (cdig c')) (chain (cdig c))" by blast
    then show ?thesis
    proof cases
      case 1 then show ?thesis using guilty_past_hand_off assms(6,8) by blast
    next
      case 2
      then have "guilty e {(chead c', cdig c'), (chead c, cdig c)}"
        using guilty_past_hand_off[OF assms(7), of "cdig c"] assms(8) by metis
      then show ?thesis by (simp add: insert_commute)
    next
      case 3 then show ?thesis by (rule guilty_two_chains)
    qed
  qed
  then show "convicts t e R (k + k' - size_of R) (signers c \<inter> signers c')"
    using assms by (intro pair_convicts) auto
  then show "signers c \<inter> signers c' \<subseteq> corrupt t e" using convicts_corrupt by blast
qed

end

end
