(* Evidence across rosters: two verifiers with one anchor and one rule that accepted contradictory
   statements always convict, by certificates and by records opened under closing digests. *)
theory Evidence
  imports Fence
begin

context machine
begin

section \<open>What a statement leaves behind\<close>

text \<open>\<open>leaves P r Q\<close>: a block with \<open>P\<close> leaves the record \<open>r\<close> in the state, no valid block removes \<open>r\<close>, and no valid
  block has \<open>Q\<close> while \<open>r\<close> is there. This is for every state to start from. A record is a property of the state and of
  the height, both of which a digest fixes.\<close>

definition leaves :: "('b \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> bool" where
  "leaves P r Q \<longleftrightarrow> (\<forall>h s bs s'. valid_seq h s bs s' \<longrightarrow>
      ((r h s \<or> (\<exists>b \<in> set bs. P b)) \<longrightarrow> r (h + length bs) s') \<and> (r h s \<longrightarrow> \<not> (\<exists>b \<in> set bs. Q b)))"

abbreviation under :: "(nat \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> 'd \<Rightarrow> bool" where
  "under r D \<equiv> r (length (chain D)) (state D)"

text \<open>\<open>P\<close> only below height \<open>d\<close>, \<open>Q\<close> only from \<open>d\<close> on.\<close>

definition apart_at :: "nat \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> bool" where
  "apart_at d P Q \<longleftrightarrow> (\<forall>h s bs s' i. valid_seq h s bs s' \<and> i < length bs \<longrightarrow>
      (P (bs ! i) \<longrightarrow> h + i < d) \<and> (Q (bs ! i) \<longrightarrow> d \<le> h + i))"

section \<open>What the judge looks at\<close>

text \<open>\<open>judged P rP Q rQ d e M\<close>: the messages \<open>M\<close>, all of one member in epoch \<open>e\<close>, show one of nine faults. The
  judge compares chains by paths, looks at the last block of a digest, at single blocks by height, and at the record
  under a digest. It executes nothing and needs no validity of any block.\<close>

inductive judged :: "('b \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('d \<times> 'd) set \<Rightarrow> bool"
  for P rP Q rQ d e where
  two_heads: "H \<noteq> H' \<Longrightarrow> judged P rP Q rQ d e {(H, D), (H', D')}"
| two_chains: "\<lbrakk>\<not> prefix (chain D) (chain D'); \<not> prefix (chain D') (chain D)\<rbrakk> \<Longrightarrow> judged P rP Q rQ d e {(H, D), (H', D')}"
| past_hand_off: "\<lbrakk>hands (last (chain D)) \<noteq> {}; prefix (chain D) (chain D'); D \<noteq> D'\<rbrakk> \<Longrightarrow> judged P rP Q rQ d e {(H, D), (H', D')}"
| two_successors: "\<lbrakk>holds_at D h (\<lambda>b. x \<in> hands b); holds_at D h (\<lambda>b. y \<in> hands b); length (chain H) \<le> h; x \<noteq> y\<rbrakk>
     \<Longrightarrow> judged P rP Q rQ d e {(H, D)}"
| both_statements: "\<lbrakk>holds_at D h P; length (chain H) \<le> h; holds_at D' h' Q; length (chain H') \<le> h'\<rbrakk>
     \<Longrightarrow> judged P rP Q rQ d e {(H, D), (H', D')}"
| wrong_height: "\<lbrakk>apart_at d P Q; length (chain H) \<le> h; holds_at D h P \<and> d \<le> h \<or> holds_at D h Q \<and> h < d\<rbrakk>
     \<Longrightarrow> judged P rP Q rQ d e {(H, D)}"
| no_record: "\<lbrakk>(leaves P rP Q \<and> holds_at D h P \<and> \<not> under rP D) \<or> (leaves Q rQ P \<and> holds_at D h Q \<and> \<not> under rQ D);
     length (chain H) \<le> h\<rbrakk> \<Longrightarrow> judged P rP Q rQ d e {(H, D)}"
| record_lost: "(leaves P rP Q \<and> under rP H \<and> \<not> under rP D) \<or> (leaves Q rQ P \<and> under rQ H \<and> \<not> under rQ D)
     \<Longrightarrow> judged P rP Q rQ d e {(H, D)}"
| against_record: "\<lbrakk>(leaves P rP Q \<and> under rP H \<and> holds_at D h Q) \<or> (leaves Q rQ P \<and> under rQ H \<and> holds_at D h P);
     length (chain H) \<le> h\<rbrakk> \<Longrightarrow> judged P rP Q rQ d e {(H, D)}"

lemma follows_segment:
  assumes "follows e L" "(H, D) \<in> set L"
  obtains bs where "chain D = chain H @ bs" "valid_seq (length (chain H)) (state H) bs (state D)"
  using follows_proper[OF assms] run_valid_seq that unfolding proper_digest_def epoch_seq_def by blast

lemma in_segment:
  assumes "chain D = chain H @ bs" "holds_at D h P" "length (chain H) \<le> h"
  shows "h - length (chain H) < length bs" "P (bs ! (h - length (chain H)))" "\<exists>b \<in> set bs. P b"
proof -
  show 1: "h - length (chain H) < length bs" "P (bs ! (h - length (chain H)))"
    using assms unfolding holds_at_def by (auto simp: nth_append)
  then show "\<exists>b \<in> set bs. P b" by (meson nth_mem)
qed

text \<open>The judge never convicts an honest member.\<close>

theorem judged_guilty:
  assumes "judged P rP Q rQ d e M" and PQ: "contradictory_in_epoch P Q"
  shows "guilty e M"
  using assms(1)
proof cases
  case two_heads then show ?thesis using guilty_two_heads by blast
next
  case two_chains then show ?thesis using guilty_two_chains by blast
next
  case past_hand_off then show ?thesis using guilty_past_hand_off by blast
next
  case (two_successors D h x y H)
  then show ?thesis
    using guilty_contradictory[OF hand_offs_contradictory[of x y], of D h H D h H] by simp
next
  case both_statements then show ?thesis using guilty_contradictory[OF PQ] by blast
next
  case (wrong_height H h D)
  show ?thesis unfolding guilty_def
  proof (rule notI, elim exE conjE)
    fix L assume "follows e L" "M \<subseteq> set L"
    then obtain bs where bs: "chain D = chain H @ bs" "valid_seq (length (chain H)) (state H) bs (state D)"
      using follows_segment[of e L H D] wrong_height(1) by blast
    show False
      using wrong_height(2-4) in_segment(1,2)[OF bs(1), of h P] in_segment(1,2)[OF bs(1), of h Q] bs(2)
      unfolding apart_at_def by fastforce
  qed
next
  case (no_record D h H)
  show ?thesis unfolding guilty_def
  proof (rule notI, elim exE conjE)
    fix L assume "follows e L" "M \<subseteq> set L"
    then obtain bs where bs: "chain D = chain H @ bs" "valid_seq (length (chain H)) (state H) bs (state D)"
      using follows_segment[of e L H D] no_record(1) by blast
    have len: "length (chain D) = length (chain H) + length bs" using bs(1) by simp
    show False
      using no_record(2,3) in_segment(3)[OF bs(1), of h P] in_segment(3)[OF bs(1), of h Q] bs(2)
      unfolding leaves_def len by blast
  qed
next
  case (record_lost H D)
  show ?thesis unfolding guilty_def
  proof (rule notI, elim exE conjE)
    fix L assume "follows e L" "M \<subseteq> set L"
    then obtain bs where bs: "chain D = chain H @ bs" "valid_seq (length (chain H)) (state H) bs (state D)"
      using follows_segment[of e L H D] record_lost(1) by blast
    have len: "length (chain D) = length (chain H) + length bs" using bs(1) by simp
    show False using record_lost(2) bs(2) unfolding leaves_def len by blast
  qed
next
  case (against_record H D h)
  show ?thesis unfolding guilty_def
  proof (rule notI, elim exE conjE)
    fix L assume "follows e L" "M \<subseteq> set L"
    then obtain bs where bs: "chain D = chain H @ bs" "valid_seq (length (chain H)) (state H) bs (state D)"
      using follows_segment[of e L H D] against_record(1) by blast
    show False
      using against_record(2,3) in_segment(3)[OF bs(1), of h P] in_segment(3)[OF bs(1), of h Q] bs(2)
      unfolding leaves_def by blast
  qed
qed

end

context instance_run
begin

section \<open>Two walks from one anchor\<close>

text \<open>\<open>W E c E'\<close>: the verifier recorded \<open>E'\<close> as the successor of \<open>E\<close> on the certificate \<open>c\<close>. The certificates exist at
  time \<open>t\<close>. Nothing is assumed about corruption.\<close>

definition records :: "nat \<Rightarrow> 'm rule \<Rightarrow> (('m, 'd) entry \<Rightarrow> ('m, 'd) cert \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool) \<Rightarrow> bool" where
  "records t \<kappa> W \<longleftrightarrow> (\<forall>E c E'. W E c E' \<longrightarrow> exists_at t c \<and> counts \<kappa> E c \<and> closes c E')"

definition walked :: "(('m, 'd) entry \<Rightarrow> ('m, 'd) cert \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool) \<Rightarrow> ('m, 'd) entry \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool" where
  "walked W = (\<lambda>E E'. \<exists>c. W E c E')\<^sup>*\<^sup>*"

text \<open>Both cases of (V2) come to this: a certificate that counts under an entry of the walk, and the statement at a
  height after the start of that entry. In the second case the certificate is that of the hand-off.\<close>

definition accepts :: "nat \<Rightarrow> 'm rule \<Rightarrow> (('m, 'd) entry \<Rightarrow> ('m, 'd) cert \<Rightarrow> ('m, 'd) entry \<Rightarrow> bool) \<Rightarrow> ('m, 'd) entry
    \<Rightarrow> ('m, 'd) entry \<Rightarrow> ('m, 'd) cert \<Rightarrow> nat \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> bool" where
  "accepts t \<kappa> W A E c h P \<longleftrightarrow> walked W A E \<and> exists_at t c \<and> counts \<kappa> E c
     \<and> length (chain (start E)) \<le> h \<and> holds_at (cdig c) h P"

lemma walked_refl: "walked W E E"
  unfolding walked_def by simp

lemma walked_step: "\<lbrakk>walked W A E; W E c E'\<rbrakk> \<Longrightarrow> walked W A E'"
  unfolding walked_def by (rule rtranclp.rtrancl_into_rtrancl) blast+

lemma walked_first: "\<lbrakk>W E c E1; walked W E1 E'\<rbrakk> \<Longrightarrow> walked W E E'"
  unfolding walked_def by (rule converse_rtranclp_into_rtranclp) blast+

lemma walked_trans: "\<lbrakk>walked W A E; walked W E E'\<rbrakk> \<Longrightarrow> walked W A E'"
  unfolding walked_def by (rule rtranclp_trans)

lemma walked_split:
  assumes "walked W E E'" "E \<noteq> E'"
  obtains c E1 where "W E c E1" "walked W E1 E'"
  using assms unfolding walked_def by (auto elim: converse_rtranclpE)

lemma walked_induct [consumes 1, case_names base step]:
  assumes "walked W A E" "R A" "\<And>E c E'. \<lbrakk>walked W A E; W E c E'; R E\<rbrakk> \<Longrightarrow> R E'"
  shows "R E"
proof -
  have "(\<lambda>E E'. \<exists>c. W E c E')\<^sup>*\<^sup>* A E" using assms(1) unfolding walked_def .
  then show ?thesis
    by (induction rule: rtranclp_induct) (use assms(2,3) in \<open>unfold walked_def, blast+\<close>)
qed

lemma walked_induct_rev [consumes 1, case_names base step]:
  assumes "walked W A E" "R E" "\<And>A c A'. \<lbrakk>W A c A'; walked W A' E; R A'\<rbrakk> \<Longrightarrow> R A"
  shows "R A"
proof -
  have "(\<lambda>E E'. \<exists>c. W E c E')\<^sup>*\<^sup>* A E" using assms(1) unfolding walked_def .
  then show ?thesis
    by (induction rule: converse_rtranclp_induct) (use assms(2,3) in \<open>unfold walked_def, blast+\<close>)
qed

lemma walked_wf: "\<lbrakk>walked W A E; records t \<kappa> W; wf_roster (roster A)\<rbrakk> \<Longrightarrow> wf_roster (roster E)"
  by (induction rule: walked_induct) (auto simp: records_def closes_def)

lemma record_epoch: "\<lbrakk>records t \<kappa> W; W E c E'\<rbrakk> \<Longrightarrow> epoch E' = Suc (epoch E) \<and> start E' = cdig c"
  unfolding records_def closes_def counts_def by metis

lemma walks_part:
  assumes W: "records t \<kappa> W" and W': "records t \<kappa> W'" and E': "walked W' A E'"
  shows "\<lbrakk>walked W A E; epoch E \<le> epoch E'\<rbrakk> \<Longrightarrow>
     (\<exists>E0 c1 E1 c2 E2. walked W A E0 \<and> walked W' A E0 \<and> W E0 c1 E1 \<and> W' E0 c2 E2 \<and> E1 \<noteq> E2)
     \<or> (walked W' A E \<and> walked W' E E')"
proof (induction rule: walked_induct)
  case base then show ?case using E' walked_refl by blast
next
  case (step E c1 E1)
  have ep: "epoch E1 = Suc (epoch E)" using record_epoch[OF W step.hyps(2)] by simp
  show ?case
  proof (cases "walked W' A E \<and> walked W' E E'")
    case False
    then have "\<exists>E0 c1 E1 c2 E2. walked W A E0 \<and> walked W' A E0 \<and> W E0 c1 E1 \<and> W' E0 c2 E2 \<and> E1 \<noteq> E2"
      using step.IH step.prems ep by (metis Suc_leD)
    then show ?thesis by (rule disjI1)
  next
    case True
    have "E \<noteq> E'" using ep step.prems by auto
    then obtain E2 c2 where E2: "W' E c2 E2" "walked W' E2 E'" using True walked_split by metis
    show ?thesis
    proof (cases "E1 = E2")
      case True
      then show ?thesis using walked_step[of W' A E] E2 \<open>walked W' A E \<and> walked W' E E'\<close> by blast
    next
      case False
      then show ?thesis using step.hyps E2(1) True by blast
    qed
  qed
qed

section \<open>The lemma on evidence across rosters\<close>

text \<open>\<open>signed_by t E k M S\<close>: at least \<open>k\<close> members of the roster of \<open>E\<close> signed all of the messages \<open>M\<close>.\<close>

definition signed_by :: "nat \<Rightarrow> ('m, 'd) entry \<Rightarrow> nat \<Rightarrow> ('d \<times> 'd) set \<Rightarrow> 'm set \<Rightarrow> bool" where
  "signed_by t E k M S \<longleftrightarrow> S \<subseteq> members (roster E) \<and> k \<le> card S \<and> (\<forall>m \<in> S. M \<subseteq> set (sent t (epoch E) m))"

abbreviation overlap :: "'m rule \<Rightarrow> ('m, 'd) entry \<Rightarrow> nat" where
  "overlap \<kappa> E \<equiv> 2 * \<kappa> (roster E) - size_of (roster E)"

lemma signed_by_one:
  assumes "counts \<kappa> E c" "exists_at t c"
  shows "signed_by t E (overlap \<kappa> E) {(start E, cdig c)} (signers c)"
proof -
  have "card (signers c) \<le> size_of (roster E)" using assms unfolding counts_def by (simp add: card_mono)
  then show ?thesis using assms unfolding signed_by_def counts_def exists_at_def by auto
qed

lemma signed_by_two:
  assumes "counts \<kappa> E c" "exists_at t c" "counts \<kappa> E c'" "exists_at t c'"
  shows "signed_by t E (overlap \<kappa> E) {(start E, cdig c), (start E, cdig c')} (signers c \<inter> signers c')"
proof -
  have "\<kappa> (roster E) + \<kappa> (roster E) \<le> card (signers c \<inter> signers c') + size_of (roster E)"
    using assms unfolding counts_def by (intro shared_signers) auto
  then show ?thesis using assms unfolding signed_by_def counts_def exists_at_def by auto
qed

lemma parting_judged:
  assumes "counts \<kappa> E c" "counts \<kappa> E c'" "closes c E1" "closes c' E2" "E1 \<noteq> E2"
  shows "judged P rP Q rQ d e {(start E, cdig c), (start E, cdig c')}"
proof (cases "cdig c = cdig c'")
  case True
  let ?D = "cdig c" and ?x = "(epoch E1, roster E1)" and ?y = "(epoch E2, roster E2)"
  have ne: "chain ?D \<noteq> []" using assms unfolding closes_def by simp
  have "?x \<noteq> ?y" using assms True unfolding closes_def by (metis entry.expand prod.inject)
  moreover have "holds_at ?D (length (chain ?D) - 1) (\<lambda>b. ?x \<in> hands b)" "holds_at ?D (length (chain ?D) - 1) (\<lambda>b. ?y \<in> hands b)"
    using assms(3,4) True ne last_conv_nth[OF ne] unfolding holds_at_def closes_def by auto
  moreover have "length (chain (start E)) \<le> length (chain ?D) - 1"
    using assms(1) prefix_length_less unfolding counts_def by fastforce
  ultimately show ?thesis using two_successors[of ?D _ ?x ?y "start E"] True by simp
next
  case False
  have hd: "hands (last (chain (cdig c))) \<noteq> {}" "hands (last (chain (cdig c'))) \<noteq> {}"
    using assms unfolding closes_def by auto
  consider "prefix (chain (cdig c)) (chain (cdig c'))" | "prefix (chain (cdig c')) (chain (cdig c))"
    | "\<not> prefix (chain (cdig c)) (chain (cdig c'))" "\<not> prefix (chain (cdig c')) (chain (cdig c))" by blast
  then show ?thesis
  proof cases
    case 1 then show ?thesis using past_hand_off hd(1) False by blast
  next
    case 2
    then have "judged P rP Q rQ d e {(start E, cdig c'), (start E, cdig c)}"
      using past_hand_off[OF hd(2)] False by metis
    then show ?thesis by (simp add: insert_commute)
  next
    case 3 then show ?thesis by (rule two_chains)
  qed
qed

text \<open>The later epoch's statement against the earlier one's record. \<open>P\<close> is the earlier statement here.\<close>

lemma later_epoch_convicts:
  assumes W': "records t \<kappa> W'"
    and r: "(leaves P rP Q \<and> rec = rP \<and> late = Q) \<or> (leaves Q rQ P \<and> rec = rQ \<and> late = P)"
  shows "\<lbrakk>walked W' E1 E'; under rec (start E1); accepts t \<kappa> W' A E' c' h' late\<rbrakk> \<Longrightarrow>
     \<exists>E2 M S. walked W' E1 E2 \<and> signed_by t E2 (overlap \<kappa> E2) M S \<and> judged P rP Q rQ d (epoch E2) M"
proof (induction rule: walked_induct_rev)
  case base
  have c': "counts \<kappa> E' c'" "exists_at t c'" "length (chain (start E')) \<le> h'" "holds_at (cdig c') h' late"
    using base unfolding accepts_def by auto
  have "judged P rP Q rQ d (epoch E') {(start E', cdig c')}"
    using r base(1) c' by (intro against_record[where h = h']) auto
  then show ?case using signed_by_one[OF c'(1,2)] walked_refl by blast
next
  case (step E1 c E2)
  have cc: "exists_at t c" "counts \<kappa> E1 c" "start E2 = cdig c" using W' step.hyps(1) unfolding records_def closes_def by auto
  show ?case
  proof (cases "under rec (start E2)")
    case True
    then obtain E3 M S where "walked W' E2 E3" "signed_by t E3 (overlap \<kappa> E3) M S" "judged P rP Q rQ d (epoch E3) M"
      using step.IH step.prems by blast
    then show ?thesis using walked_first[of W' E1 c E2] step.hyps(1) by blast
  next
    case False
    have "judged P rP Q rQ d (epoch E1) {(start E1, cdig c)}"
      using r step.prems(1) False cc by (intro record_lost) auto
    then show ?thesis using signed_by_one[OF cc(2,1)] walked_refl by blast
  qed
qed

text \<open>\<open>P\<close> was accepted by one verifier, \<open>Q\<close> by another, at an epoch not after it. \<open>first\<close> is the earlier statement,
  \<open>late\<close> the later one, \<open>rec\<close> the record of the earlier one, if it leaves one.\<close>

lemma ordered_convicts:
  assumes W: "records t \<kappa> W" and W': "records t \<kappa> W'"
    and a: "accepts t \<kappa> W A E c h first" and a': "accepts t \<kappa> W' A E' c' h' late"
    and le: "epoch E \<le> epoch E'"
    and roles: "(first = P \<and> late = Q) \<or> (first = Q \<and> late = P)"
    and lv: "(first = P \<and> late = Q \<and> leaves P rP Q \<and> rec = rP) \<or> (first = Q \<and> late = P \<and> leaves Q rQ P \<and> rec = rQ)
       \<or> (first = Q \<and> late = P \<and> apart_at d P Q)"
  shows "\<exists>E0 M S. (walked W A E0 \<or> walked W' A E0) \<and> signed_by t E0 (overlap \<kappa> E0) M S \<and> judged P rP Q rQ d (epoch E0) M"
proof -
  have c: "walked W A E" "counts \<kappa> E c" "exists_at t c" "length (chain (start E)) \<le> h" "holds_at (cdig c) h first"
    using a unfolding accepts_def by auto
  have c': "walked W' A E'" "counts \<kappa> E' c'" "exists_at t c'" "length (chain (start E')) \<le> h'" "holds_at (cdig c') h' late"
    using a' unfolding accepts_def by auto
  from walks_part[OF W W' c'(1) c(1) le] show ?thesis
  proof (elim disjE exE conjE)
    fix E0 c1 E1 c2 E2
    assume p: "walked W A E0" "W E0 c1 E1" "W' E0 c2 E2" "E1 \<noteq> E2"
    have 1: "exists_at t c1" "counts \<kappa> E0 c1" "closes c1 E1" using W p unfolding records_def by auto
    have 2: "exists_at t c2" "counts \<kappa> E0 c2" "closes c2 E2" using W' p unfolding records_def by auto
    show ?thesis using p(1) signed_by_two[OF 1(2,1) 2(2,1)] parting_judged[OF 1(2) 2(2) 1(3) 2(3) p(4)] by blast
  next
    assume on: "walked W' A E" "walked W' E E'"
    show ?thesis
    proof (cases "E = E'")
      case True
      have "judged P rP Q rQ d (epoch E) {(start E, cdig c), (start E, cdig c')}"
        using roles
      proof
        assume "first = P \<and> late = Q"
        then show ?thesis using both_statements[of "cdig c" h P "start E" "cdig c'" h' Q "start E"] c c' True by blast
      next
        assume "first = Q \<and> late = P"
        then have "judged P rP Q rQ d (epoch E) {(start E, cdig c'), (start E, cdig c)}"
          using both_statements[of "cdig c'" h' P "start E" "cdig c" h Q "start E"] c c' True by blast
        then show ?thesis by (simp add: insert_commute)
      qed
      then show ?thesis using signed_by_two[OF c(2,3), of c'] c' c(1) True by blast
    next
      case False
      then obtain E1 c1 where E1: "W' E c1 E1" "walked W' E1 E'"
        using on(2) walked_split by metis
      have c1: "exists_at t c1" "counts \<kappa> E c1" "closes c1 E1" "start E1 = cdig c1"
        using W' E1(1) unfolding records_def closes_def by blast+
      have E1A: "walked W' A E1" using walked_step on(1) E1(1) by metis
      show ?thesis
      proof (cases "prefix (chain (cdig c)) (chain (cdig c1))")
        case no: False
        have "judged P rP Q rQ d (epoch E) {(start E, cdig c1), (start E, cdig c)}"
        proof (cases "prefix (chain (cdig c1)) (chain (cdig c))")
          case True
          have "hands (last (chain (cdig c1))) \<noteq> {}" using c1 unfolding closes_def by auto
          then show ?thesis using past_hand_off True no by (metis prefix_order.refl)
        next
          case False then show ?thesis using two_chains no by blast
        qed
        then show ?thesis using signed_by_two[OF c1(2,1) c(2,3)] c(1) by blast
      next
        case pre: True
        have s1: "holds_at (cdig c1) h first"
          using pre c(5) unfolding holds_at_def prefix_def by (auto simp: nth_append)
        show ?thesis using lv
        proof (elim disjE)
          assume l: "first = Q \<and> late = P \<and> apart_at d P Q"
          show ?thesis
          proof (cases "h < d")
            case True
            then have "judged P rP Q rQ d (epoch E) {(start E, cdig c)}"
              using l c by (intro wrong_height[where h = h]) auto
            then show ?thesis using signed_by_one[OF c(2,3)] c(1) by blast
          next
            case False
            have "h < length (chain (start E1))" using s1 c1(4) unfolding holds_at_def by simp
            also have "length (chain (start E1)) \<le> length (chain (start E'))"
              using E1(2)
            proof (induction rule: walked_induct)
              case (step E2 c2 E3)
              then have "counts \<kappa> E2 c2" "closes c2 E3" using W' unfolding records_def by blast+
              then have "length (chain (start E2)) < length (chain (start E3))"
                unfolding counts_def closes_def by (metis prefix_length_less)
              then show ?case using step.IH by linarith
            qed simp
            finally have "d \<le> h'" using False c'(4) by linarith
            then have "judged P rP Q rQ d (epoch E') {(start E', cdig c')}"
              using l c' by (intro wrong_height[where h = h']) auto
            then show ?thesis using signed_by_one[OF c'(2,3)] c'(1) by blast
          qed
        next
          assume l: "first = P \<and> late = Q \<and> leaves P rP Q \<and> rec = rP"
          show ?thesis
          proof (cases "under rP (start E1)")
            case True
            obtain E2 M S where "walked W' E1 E2" "signed_by t E2 (overlap \<kappa> E2) M S" "judged P rP Q rQ d (epoch E2) M"
              using later_epoch_convicts[OF W', where P = P and rP = rP and Q = Q and rQ = rQ and rec = rP and late = Q and d = d] l E1(2) a' True by blast
            then show ?thesis using walked_trans[OF E1A] by blast
          next
            case False
            then have "judged P rP Q rQ d (epoch E) {(start E, cdig c1)}"
              using l s1 c(4) c1(4) by (intro no_record[where h = h]) auto
            then show ?thesis using signed_by_one[OF c1(2,1)] c(1) by blast
          qed
        next
          assume l: "first = Q \<and> late = P \<and> leaves Q rQ P \<and> rec = rQ"
          show ?thesis
          proof (cases "under rQ (start E1)")
            case True
            obtain E2 M S where "walked W' E1 E2" "signed_by t E2 (overlap \<kappa> E2) M S" "judged P rP Q rQ d (epoch E2) M"
              using later_epoch_convicts[OF W', where P = P and rP = rP and Q = Q and rQ = rQ and rec = rQ and late = P and d = d] l E1(2) a' True by blast
            then show ?thesis using walked_trans[OF E1A] by blast
          next
            case False
            then have "judged P rP Q rQ d (epoch E) {(start E, cdig c1)}"
              using l s1 c(4) c1(4) by (intro no_record[where h = h]) auto
            then show ?thesis using signed_by_one[OF c1(2,1)] c(1) by blast
          qed
        qed
      qed
    qed
  qed
qed

text \<open>The lemma. Two verifiers with the same anchor and the same rule accepted \<open>P\<close> and \<open>Q\<close>. \<open>P\<close> leaves a record, and
  \<open>Q\<close> leaves one or the two are separated by a height. Then there is one entry on one of the two walks
  such that at least \<open>2\<kappa> - n\<close> members of its roster signed messages that the judge convicts on. All of them are corrupt.\<close>

theorem evidence_across_rosters:
  assumes "records t \<kappa> W" "records t \<kappa> W'"
    and "accepts t \<kappa> W A E c h P" "accepts t \<kappa> W' A E' c' h' Q"
    and "leaves P rP Q" "leaves Q rQ P \<or> apart_at d P Q" and PQ: "contradictory_in_epoch P Q"
  obtains E0 M S where "walked W A E0 \<or> walked W' A E0" "signed_by t E0 (overlap \<kappa> E0) M S"
    "judged P rP Q rQ d (epoch E0) M" "S \<subseteq> corrupt t (epoch E0) \<inter> members (roster E0)"
proof -
  have "\<exists>E0 M S. (walked W A E0 \<or> walked W' A E0) \<and> signed_by t E0 (overlap \<kappa> E0) M S \<and> judged P rP Q rQ d (epoch E0) M"
  proof (cases "epoch E \<le> epoch E'")
    case True
    show ?thesis using ordered_convicts[OF assms(1-4) True, where P = P and Q = Q and rP = rP and rec = rP and rQ = rQ and d = d] assms(5) by blast
  next
    case False
    then have "epoch E' \<le> epoch E" by simp
    from ordered_convicts[OF assms(2,1,4,3) this, where P = P and Q = Q and rP = rP and rec = rQ and rQ = rQ and d = d] assms(6) show ?thesis by blast
  qed
  then obtain E0 M S where o: "walked W A E0 \<or> walked W' A E0" "signed_by t E0 (overlap \<kappa> E0) M S" "judged P rP Q rQ d (epoch E0) M"
    by blast
  have "S \<subseteq> corrupt t (epoch E0) \<inter> members (roster E0)"
    using o(2) guilty_is_corrupt[OF judged_guilty[OF o(3) PQ]] unfolding signed_by_def by blast
  then show ?thesis using that o by blast
qed

text \<open>With the check on the numbers and a proper rule, \<open>2\<kappa> - n \<ge> f + 1\<close> for every roster on a walk.\<close>

lemma overlap_bound:
  "\<lbrakk>proper_rule \<kappa>; wf_roster (roster E)\<rbrakk> \<Longrightarrow> bound (roster E) + 1 \<le> overlap \<kappa> E"
  unfolding proper_rule_def wf_roster_def by fastforce

corollary evidence_across_rosters_count:
  assumes "records t \<kappa> W" "records t \<kappa> W'" "wf_roster (roster A)" "proper_rule \<kappa>"
    and "accepts t \<kappa> W A E c h P" "accepts t \<kappa> W' A E' c' h' Q"
    and "leaves P rP Q" "leaves Q rQ P \<or> apart_at d P Q" "contradictory_in_epoch P Q"
  shows "\<exists>E0 M S. (walked W A E0 \<or> walked W' A E0) \<and> signed_by t E0 (bound (roster E0) + 1) M S
     \<and> judged P rP Q rQ d (epoch E0) M \<and> S \<subseteq> corrupt t (epoch E0) \<inter> members (roster E0)"
proof -
  obtain E0 M S where o: "walked W A E0 \<or> walked W' A E0" "signed_by t E0 (overlap \<kappa> E0) M S"
    "judged P rP Q rQ d (epoch E0) M" "S \<subseteq> corrupt t (epoch E0) \<inter> members (roster E0)"
    using evidence_across_rosters[OF assms(1,2,5-9)] .
  have "wf_roster (roster E0)" using o(1) walked_wf assms(1-3) by blast
  then have "signed_by t E0 (bound (roster E0) + 1) M S"
    using o(2) overlap_bound[OF assms(4), of E0] unfolding signed_by_def by linarith
  then show ?thesis using o by blast
qed

end

end
