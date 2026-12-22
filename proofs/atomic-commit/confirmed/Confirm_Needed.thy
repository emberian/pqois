(* The additional step is necessary. In the model of Tradeoff, with a handover: no participant applies a commit before some participant that did not
   know of another's lock has acted on it. *)
theory Confirm_Needed
  imports Atomic_Commit_Rosters.Tradeoff
begin

section \<open>Executions with corrupted validator sets\<close>

text \<open>\<open>fr E j\<close>: at the end of \<open>E\<close> there is a corrupted validator set, active or retired, that can certify any statement in the name of \<open>j\<close>. The instances
  take their steps as before.\<close>

context commit_protocol
begin

definition gen :: "('i \<Rightarrow> bool) \<Rightarrow> ('i, 'c, 'r) event list \<Rightarrow> 'i \<Rightarrow> 'c \<Rightarrow> bool" where
  "gen Fr E j c \<longleftrightarrow> (\<forall>(j', c') \<in> within (j, c). Fr j' \<or> c' \<in> certified j' E)"

inductive grun :: "(('i, 'c, 'r) event list \<Rightarrow> 'i \<Rightarrow> bool) \<Rightarrow> ('i, 'c, 'r) event list \<Rightarrow> bool" for fr where
  grun_Nil: "grun fr []"
| grun_snoc: "\<lbrakk>grun fr E; i \<in> Ps \<union> As; \<And>j c. x = Shown j c \<Longrightarrow> gen (fr E) E j c\<rbrakk> \<Longrightarrow> grun fr (E @ [(i, x)])"

lemma run_grun: "run {} E \<Longrightarrow> grun fr E"
proof (induction rule: run.induct)
  case (run_snoc E i x)
  show ?case
  proof (rule grun_snoc[OF run_snoc.IH])
    show "i \<in> Ps \<union> As" using run_snoc.hyps by blast
    show "gen (fr E) E j c" if "x = Shown j c" for j c using run_snoc.hyps(4)[OF that] unfolding gen_def genuine_def by blast
  qed
qed (rule grun_Nil)

lemma grun_snocD: "grun fr (E @ [(i, x)]) \<Longrightarrow> grun fr E \<and> i \<in> Ps \<union> As \<and> (\<forall>j c. x = Shown j c \<longrightarrow> gen (fr E) E j c)"
  by (erule grun.cases) auto

lemma grun_prefix: "grun fr (E @ G) \<Longrightarrow> grun fr E"
proof (induction G rule: rev_induct)
  case (snoc e G)
  obtain i x where "e = (i, x)" by (cases e)
  then have "grun fr ((E @ G) @ [(i, x)])" using snoc.prems by simp
  from grun_snocD[OF this] show ?case using snoc.IH by blast
qed simp

lemma certified_mono: "certified j E \<subseteq> certified j (E @ G)"
  using said_mono by simp

section \<open>One corrupted participant\<close>

abbreviation bad :: "'i \<Rightarrow> ('i, 'c, 'r) event list \<Rightarrow> 'i \<Rightarrow> bool" where
  "bad A \<equiv> \<lambda>_ j. j = A"

lemma grun_extend:
  assumes "grun (bad A) E" "\<And>i x. (i, x) \<in> set G \<Longrightarrow> i \<in> Ps \<union> As \<and> (\<forall>j c. x = Shown j c \<longrightarrow> gen (\<lambda>j. j = A) E j c)"
  shows "grun (bad A) (E @ G)"
  using assms(2)
proof (induction G rule: rev_induct)
  case (snoc e G)
  obtain i x where e: "e = (i, x)" by (cases e)
  have "grun (bad A) ((E @ G) @ [(i, x)])"
  proof (rule grun_snoc)
    show "grun (bad A) (E @ G)" by (rule snoc.IH) (use snoc.prems in auto)
    show "i \<in> Ps \<union> As" using snoc.prems[of i x] e by simp
    show "gen (\<lambda>j. j = A) (E @ G) j c" if "x = Shown j c" for j c
    proof -
      have "gen (\<lambda>j. j = A) E j c" using snoc.prems[of i x] e that by simp
      then show ?thesis unfolding gen_def using certified_mono by blast
    qed
  qed
  then show ?case by (simp add: e)
qed (use assms(1) in simp)

text \<open>What an instance certifies contains only what was certified or can be forged.\<close>

lemma grun_shown: "grun (bad A) E \<Longrightarrow> (i, Shown j c) \<in> set E \<Longrightarrow> gen (\<lambda>j. j = A) E j c"
proof (induction rule: grun.induct)
  case (grun_snoc E k x)
  have "gen (\<lambda>j. j = A) E j c" using grun_snoc by auto
  then show ?case unfolding gen_def using certified_mono by blast
qed simp

lemma grun_certified: "\<lbrakk>grun (bad A) E; c \<in> certified i E\<rbrakk> \<Longrightarrow> gen (\<lambda>j. j = A) E i c"
proof (induction arbitrary: i c rule: grun.induct)
  case (grun_snoc E k x)
  let ?E = "E @ [(k, x)]"
  have r: "grun (bad A) ?E" using grun_snoc.hyps by (intro grun.grun_snoc) auto
  show ?case
  proof (cases "c \<in> certified i E")
    case True then show ?thesis using grun_snoc.IH unfolding gen_def using certified_mono by blast
  next
    case False
    then have ik: "i = k" and c: "c \<in> set (emit i (hist i E @ [x]))" using grun_snoc.prems by (auto simp: said_snoc split: if_splits)
    show ?thesis unfolding gen_def
    proof (intro ballI, clarify)
      fix j d assume jd: "(j, d) \<in> within (i, c)" "d \<notin> certified j ?E"
      from contains_shown[OF c jd(1)] consider "j = i" "d \<in> set (said emit i (hist i E @ [x]))"
        | j' d' where "Shown j' d' \<in> set (hist i E @ [x])" "(j, d) \<in> within (j', d')" by blast
      then show "j = A"
      proof cases
        case 1 then show ?thesis using jd(2) ik by simp
      next
        case 2
        then have "(i, Shown j' d') \<in> set ?E" using ik by (auto simp: set_hist)
        from grun_shown[OF r this] 2(2) jd(2) show ?thesis unfolding gen_def by blast
      qed
    qed
  qed
qed simp

lemma grun_alone:
  assumes "grun (bad A) F" "set S \<subseteq> Ps \<union> As"
  shows "grun (bad A) (alone S F r)"
proof (induction r)
  case (Suc r)
  show ?case unfolding alone.simps
    by (rule grun_extend[OF Suc]) (use assms(2) grun_certified[OF Suc] in \<open>auto simp: round_def\<close>)
qed (simp add: assms)

end

section \<open>The class of protocols\<close>

text \<open>An instance can be asked to hand over to its next validator set at any time, also before it has locked. It then certifies a handover. This does not lock.\<close>

locale commit_protocol_with_handover = commit_protocol Ps As emit within applied engaged
  for Ps As :: "'i set" and emit :: "'i \<Rightarrow> ('i, 'c, 'r) input list \<Rightarrow> 'c list" and within :: "'i \<times> 'c \<Rightarrow> ('i \<times> 'c) set"
    and applied :: "'i \<Rightarrow> ('i, 'c, 'r) input list \<Rightarrow> outcome \<Rightarrow> bool" and engaged :: "'i \<Rightarrow> ('i, 'c, 'r) input list \<Rightarrow> bool" +
  fixes handover :: "'c \<Rightarrow> bool" and hand :: 'r
  assumes hands_over: "\<exists>H \<in> set (emit A (xs @ [Request hand])). handover H"
    and handing_is_no_vote: "\<not> engaged A xs \<Longrightarrow> \<not> engaged A (xs @ [Request hand])"
begin

text \<open>Termination: all arbiters are safe and live, and a corrupted validator set of one participant \<open>A\<close> certifies what it likes. Every other participant that is live and has locked applies an outcome.\<close>

definition TERMINATES :: bool where
  "TERMINATES \<longleftrightarrow> (\<forall>A \<in> Ps. \<forall>e L \<beta> g. (\<forall>n. grun (bad A) (pre e n)) \<longrightarrow> L \<subseteq> Ps \<union> As \<longrightarrow> As \<subseteq> L \<longrightarrow> live L \<beta> g e
     \<longrightarrow> (\<forall>p \<in> L \<inter> Ps - {A}. \<forall>n. engaged p (hist p (pre e n)) \<longrightarrow> (\<exists>n' oc. applied p (hist p (pre e n')) oc)))"

text \<open>Agreement for the participants in \<open>X A\<close>. All instances are correct, but once \<open>A\<close> has handed over, its retired validator set can be corrupted at any time. \<open>others\<close>: the participants other than \<open>A\<close>
  agree. \<open>everybody\<close>: \<open>A\<close> agrees with them too. This is agreement among correct participants, as the paper has it.\<close>

abbreviation retired :: "'i \<Rightarrow> ('i, 'c, 'r) event list \<Rightarrow> 'i \<Rightarrow> bool" where
  "retired A \<equiv> \<lambda>E j. j = A \<and> (\<exists>H \<in> certified A E. handover H)"

definition AGREE :: "('i \<Rightarrow> 'i set) \<Rightarrow> bool" where
  "AGREE X \<longleftrightarrow> (\<forall>A \<in> Ps. \<forall>E. grun (retired A) E \<longrightarrow> (\<forall>p \<in> X A. \<forall>q \<in> X A. \<not> (applied p (hist p E) Com \<and> applied q (hist q E) Fail)))"

abbreviation others :: "'i \<Rightarrow> 'i set" where "others A \<equiv> Ps - {A}"
abbreviation everybody :: "'i \<Rightarrow> 'i set" where "everybody A \<equiv> Ps"

text \<open>Validity: \<open>A\<close> and \<open>B\<close> are correct and everybody else is unsafe, the arbiters included. The retired validator set of \<open>A\<close> stays safe until \<open>B\<close> has recorded a handover.\<close>

definition recorded :: "'i \<Rightarrow> 'i \<Rightarrow> ('i, 'c, 'r) event list \<Rightarrow> bool" where
  "recorded B A E \<longleftrightarrow> (\<exists>H. handover H \<and> Shown A H \<in> set (hist B E))"

abbreviation alone_correct :: "'i \<Rightarrow> 'i \<Rightarrow> ('i, 'c, 'r) event list \<Rightarrow> 'i \<Rightarrow> bool" where
  "alone_correct A B \<equiv> \<lambda>E j. j \<noteq> A \<and> j \<noteq> B \<or> j = A \<and> recorded B A E"

definition VALID :: bool where
  "VALID \<longleftrightarrow> (\<forall>A \<in> Ps. \<forall>B \<in> Ps - {A}. \<forall>E. grun (alone_correct A B) E \<longrightarrow> applied B (hist B E) Com \<longrightarrow> engaged A (hist A E))"

text \<open>\<open>B\<close> is unaware of a lock of \<open>A\<close>: all that it ever consumed from \<open>A\<close>, also inside statements of others, \<open>A\<close> had certified at a moment when it had not locked.\<close>

definition unaware :: "'i \<Rightarrow> 'i \<Rightarrow> ('i, 'c, 'r) event list \<Rightarrow> bool" where
  "unaware A B E \<longleftrightarrow> (\<exists>E1 E2. E = E1 @ E2 \<and> \<not> engaged A (hist A E1)
     \<and> (\<forall>j c c'. (B, Shown j c) \<in> set E2 \<longrightarrow> (A, c') \<in> within (j, c) \<longrightarrow> c' \<in> certified A E1))"

section \<open>The proof\<close>

lemma terminates_alone:
  assumes T: TERMINATES and A: "A \<in> Ps" and F: "grun (bad A) F" and S: "set S \<subseteq> Ps \<union> As" "distinct S" "As \<subseteq> set S"
    and p: "p \<in> set S" "p \<in> Ps" "p \<noteq> A" "engaged p (hist p F)"
  shows "\<exists>r oc. applied p (hist p (alone S F r)) oc"
proof -
  have ne: "S \<noteq> []" using p(1) by auto
  have pr: "alone S F n = pre (limit S F) n @ drop n (alone S F n)" for n
  proof -
    have "n \<le> length (alone S F n)" using alone_length[OF ne, of F n] by linarith
    then show ?thesis by (simp add: pre_limit[OF ne])
  qed
  have ex: "\<forall>n. grun (bad A) (pre (limit S F) n)" using grun_alone[OF F S(1)] pr grun_prefix by metis
  have en: "engaged p (hist p (pre (limit S F) (length F)))" using pre_limit[OF ne, of "length F" F 0] p(4) by simp
  have "\<exists>n oc. applied p (hist p (pre (limit S F) n)) oc"
  proof -
    from T[unfolded TERMINATES_def, THEN bspec, OF A, THEN spec, THEN spec, THEN spec, THEN spec, THEN mp, OF ex, THEN mp, OF S(1), THEN mp, OF S(3), THEN mp, OF limit_live[OF ne S(2)]]
    show ?thesis using en p(1-3) by blast
  qed
  then obtain n oc where n: "applied p (hist p (pre (limit S F) n)) oc" by blast
  show ?thesis using applied_stays[OF n] pr[of n] by (metis hist_simps(2))
qed

text \<open>The events of \<open>B\<close> can be replayed after another execution that looks the same to \<open>B\<close>, with everybody but \<open>A\<close> and \<open>B\<close> unsafe.\<close>

lemma replay_one:
  assumes AB: "A \<noteq> B"
  shows "\<lbrakk>grun (bad A) (P @ Q); grun (alone_correct A B) P'; hist B P' = hist B P;
     \<And>Z j c c'. \<lbrakk>(B, Shown j c) \<in> set Q; (A, c') \<in> within (j, c)\<rbrakk> \<Longrightarrow> alone_correct A B (P' @ Z) A \<or> c' \<in> certified A (P' @ Z)\<rbrakk>
   \<Longrightarrow> grun (alone_correct A B) (P' @ filter (\<lambda>e. fst e = B) Q)"
proof (induction Q rule: rev_induct)
  case (snoc e Q)
  obtain i x where e: "e = (i, x)" by (cases e)
  have g: "grun (bad A) ((P @ Q) @ [(i, x)])" using snoc.prems(1) e by simp
  note d = grun_snocD[OF g]
  let ?Q = "filter (\<lambda>e. fst e = B) Q"
  have ih: "grun (alone_correct A B) (P' @ ?Q)" by (rule snoc.IH) (use d snoc.prems in auto)
  show ?case
  proof (cases "i = B")
    case True
    have h: "hist B (P' @ ?Q) = hist B (P @ Q)" using snoc.prems(3) hist_filter[of "\<lambda>i. i = B" B Q] by simp
    have "grun (alone_correct A B) ((P' @ ?Q) @ [(B, x)])"
    proof (rule grun_snoc[OF ih])
      show "B \<in> Ps \<union> As" using d True by blast
      fix j c assume x: "x = Shown j c"
      have "alone_correct A B (P' @ ?Q) j' \<or> c' \<in> certified j' (P' @ ?Q)" if w: "(j', c') \<in> within (j, c)" for j' c'
      proof -
        have a: "j' = A \<or> c' \<in> certified j' (P @ Q)" using d x w unfolding gen_def by blast
        have m: "(B, Shown j c) \<in> set (Q @ [e])" using e x True by simp
        consider "j' = A" | "j' = B" | "j' \<noteq> A" "j' \<noteq> B" by blast
        then show ?thesis
        proof cases
          case 1 then show ?thesis using snoc.prems(4)[OF m, of c' ?Q] w by blast
        next
          case 2 then show ?thesis using a h AB by simp
        qed blast
      qed
      then show "gen (alone_correct A B (P' @ ?Q)) (P' @ ?Q) j c" unfolding gen_def by blast
    qed
    then show ?thesis using e True by simp
  qed (use ih e in simp)
qed simp

lemma after_handover:
  assumes "\<exists>H \<in> certified A P. handover H" "grun (retired A) P"
  shows "grun (bad A) (P @ Q) \<Longrightarrow> grun (retired A) (P @ Q)"
proof (induction Q rule: rev_induct)
  case (snoc e Q)
  obtain i x where e: "e = (i, x)" by (cases e)
  have "grun (bad A) ((P @ Q) @ [(i, x)])" using snoc.prems e by simp
  note d = grun_snocD[OF this]
  have h: "\<exists>H \<in> certified A (P @ Q). handover H" using assms(1) certified_mono[of A P Q] by blast
  have "grun (retired A) ((P @ Q) @ [(i, x)])"
    by (rule grun_snoc) (use d snoc.IH h in \<open>auto simp: gen_def simp del: hist_simps\<close>)
  then show ?case using e by simp
qed (use assms(2) in simp)

theorem unaware_no_commit:
  assumes T: TERMINATES and V: VALID and G: "AGREE X"
    and AB: "A \<in> Ps" "B \<in> Ps" "A \<noteq> B" and D: "D \<in> X A" "B \<in> X A" "X A \<subseteq> Ps" "D \<noteq> B"
    and r: "run {} E" and u: "unaware A B E"
  shows "\<not> applied D (hist D E) Com"
proof
  assume c: "applied D (hist D E) Com"
  obtain E1 E2 where E: "E = E1 @ E2" and n: "\<not> engaged A (hist A E1)"
    and k: "\<And>j c c'. \<lbrakk>(B, Shown j c) \<in> set E2; (A, c') \<in> within (j, c)\<rbrakk> \<Longrightarrow> c' \<in> certified A E1" using u unfolding unaware_def by blast
  obtain H where H: "H \<in> set (emit A (hist A E1 @ [Request hand]))" "handover H" "\<not> engaged A (hist A E1 @ [Request hand])"
    using hands_over[of A "hist A E1"] handing_is_no_vote[OF n] by blast
  let ?h = "(A, Request hand)"
  have r1: "run {} (E1 @ [?h])" using run_prefix r AB(1) unfolding E by (intro run_snoc) auto
  have Hc: "H \<in> certified A (E1 @ [?h])" using H(1) by (simp add: said_snoc)
  have Hg: "genuine {} (E1 @ [?h]) A H" using run_certified[OF r1 Hc] .
  \<comment> \<open>\<open>A\<close> hands over after \<open>E\<close>. Its retired validator set is corrupted and gives \<open>B\<close> the other handover, and \<open>B\<close> runs on with the arbiters.\<close>
  let ?E = "E @ [?h]"
  let ?F = "?E @ [(B, Shown A H)]"
  have rE: "run {} ?E" using r AB(1) by (intro run_snoc) auto
  have F: "grun (bad A) ?F"
  proof (rule grun_snoc[OF run_grun[OF rE]])
    show "B \<in> Ps \<union> As" using AB(2) by blast
    fix j c assume "Shown A H = Shown j c"
    then have j: "j = A" "c = H" by simp_all
    show "gen (\<lambda>j. j = A) ?E j c" unfolding gen_def
    proof (intro ballI, clarify)
      fix j' c' assume w: "(j', c') \<in> within (j, c)" "c' \<notin> certified j' ?E"
      have "c' \<in> certified j' (E1 @ [?h])" using Hg w(1) unfolding j genuine_def by blast
      then show "j' = A" using w(2) certified_mono[of j' E1 "E2 @ [?h]"] unfolding E by (cases "j' = A") auto
    qed
  qed
  have DP: "D \<in> Ps - {B}" using D by blast
  have eB: "engaged B (hist B E)" using V[unfolded VALID_def, rule_format, OF AB(2) DP run_grun[OF r] c] .
  obtain Al where Al: "set Al = As" "distinct Al" using finite_distinct_list[OF finite_As] by blast
  let ?S = "B # Al"
  have S: "set ?S \<subseteq> Ps \<union> As" "distinct ?S" "As \<subseteq> set ?S" using Al AB(2) disjoint by auto
  have "engaged B (hist B ?F)" using engaged_stays[OF eB] by simp
  from terminates_alone[OF T AB(1) F S _ AB(2) _ this] AB(3) obtain q oc where q: "applied B (hist B (alone ?S ?F q)) oc" by auto
  obtain Y where Y: "alone ?S ?F q = ?F @ Y" using alone_extends by blast
  have W: "grun (bad A) (?F @ Y)" using grun_alone[OF F S(1), of q] unfolding Y .
  have "applied D (hist D (?F @ Y)) Com" using applied_stays[OF c, of "hist D (?h # (B, Shown A H) # Y)"] by (simp split: if_splits)
  have hd: "\<exists>H \<in> certified A ?E. handover H" using hands_over[of A "hist A E"] by (auto simp: said_snoc)
  have W': "grun (retired A) (?F @ Y)" using after_handover[OF hd run_grun[OF rE], of "(B, Shown A H) # Y"] W by simp
  have oc: "applied B (hist B (?F @ Y)) Com"
    using G[unfolded AGREE_def, rule_format, OF AB(1) W' D(1,2)] \<open>applied D (hist D (?F @ Y)) Com\<close> q unfolding Y by (cases oc) auto
  \<comment> \<open>The same inputs reach \<open>B\<close> when \<open>A\<close> is correct, has handed over, and never locks.\<close>
  let ?B = "filter (\<lambda>e. fst e = B)"
  let ?P = "E1 @ [?h]"
  have c1: "certified A E1 \<subseteq> certified A (?P @ Z)" for Z using said_mono[of emit A "hist A E1" "hist A (?h # Z)"] by simp
  have g1: "grun (alone_correct A B) (?P @ ?B E2)"
  proof (rule replay_one[OF AB(3)])
    show "grun (bad A) (E1 @ E2)" using run_grun[OF r] unfolding E .
    show "hist B ?P = hist B E1" using AB(3) by simp
    show "alone_correct A B (?P @ Z) A \<or> c' \<in> certified A (?P @ Z)" if "(B, Shown j c) \<in> set E2" "(A, c') \<in> within (j, c)" for Z j c c'
      using k[OF that] c1 by blast
  qed (rule run_grun[OF r1])
  let ?P2 = "(?P @ ?B E2) @ [(B, Shown A H)]"
  have g2: "grun (alone_correct A B) ?P2"
  proof (rule grun_snoc[OF g1])
    show "B \<in> Ps \<union> As" using AB(2) by blast
    fix j c assume "Shown A H = Shown j c"
    then show "gen (alone_correct A B (?P @ ?B E2)) (?P @ ?B E2) j c"
      using Hg certified_mono[of _ ?P "?B E2"] unfolding gen_def genuine_def by blast
  qed
  have rc: "recorded B A (?P2 @ Z)" for Z unfolding recorded_def using H(2) by auto
  have hB: "hist B ?P2 = hist B ?F" using AB(3) hist_filter[of "\<lambda>i. i = B" B E2] unfolding E by simp
  have g3: "grun (alone_correct A B) (?P2 @ ?B Y)"
    by (rule replay_one[OF AB(3) W g2 hB]) (use rc in blast)
  have "hist B (?P2 @ ?B Y) = hist B (?F @ Y)" unfolding hist_simps(2)[of B ?P2] hist_simps(2)[of B ?F] hB hist_filter[of "\<lambda>i. i = B" B Y, OF refl] ..
  then have "applied B (hist B (?P2 @ ?B Y)) Com" using oc by simp
  moreover have "B \<in> Ps - {A}" using AB by blast
  ultimately have "engaged A (hist A (?P2 @ ?B Y))" using V[unfolded VALID_def, rule_format, OF AB(1) _ g3] by blast
  moreover have "hist A (?P2 @ ?B Y) = hist A E1 @ [Request hand]"
    using hist_none[of "?B E2" A] hist_none[of "?B Y" A] AB(3) by (auto simp: hist_def)
  ultimately show False using H(3) by simp
qed

text \<open>In every execution without faults: cut out the steps of \<open>B\<close> from some moment on, so that it stays unaware of the lock of \<open>A\<close>. If nobody else used what \<open>B\<close> certified in these steps, so that the rest is still
  an execution, then \<open>D\<close> has not applied a commit. So a statement that \<open>B\<close> certified after it became aware of the lock precedes every application of a commit by \<open>D\<close>.\<close>

corollary step_needed:
  assumes "TERMINATES" "VALID" "AGREE X" "A \<in> Ps" "B \<in> Ps" "A \<noteq> B" "D \<in> X A" "B \<in> X A" "X A \<subseteq> Ps" "D \<noteq> B"
    and "run {} (E @ filter (\<lambda>e. fst e \<noteq> B) E')" "unaware A B (E @ filter (\<lambda>e. fst e \<noteq> B) E')"
  shows "\<not> applied D (hist D (E @ E')) Com"
  using unaware_no_commit[OF assms] hist_filter[of "\<lambda>i. i \<noteq> B" D E'] assms(10) by simp

text \<open>Three participants or more: it is enough that agreement holds among the participants other than \<open>A\<close>.\<close>

corollary step_needed_three:
  assumes "TERMINATES" "VALID" "AGREE others" "A \<in> Ps" "B \<in> Ps" "D \<in> Ps" "A \<noteq> B" "D \<noteq> A" "D \<noteq> B" "run {} E" "unaware A B E"
  shows "\<not> applied D (hist D E) Com"
  by (rule unaware_no_commit[where X = others]) (use assms in auto)

text \<open>Any number, two included: if agreement covers a correct participant whose retired validator set is corrupted, then \<open>A\<close> itself waits for \<open>B\<close> too.\<close>

corollary step_needed_two:
  assumes "TERMINATES" "VALID" "AGREE everybody" "A \<in> Ps" "B \<in> Ps" "A \<noteq> B" "run {} E" "unaware A B E"
  shows "\<not> applied A (hist A E) Com"
  by (rule unaware_no_commit[where X = everybody]) (use assms in auto)

end

section \<open>The hypotheses are consistent\<close>

text \<open>The smallest member of the class: a participant that has voted applies the fail. It has all three properties and never commits, so it says nothing about the strength of the theorem.\<close>

definition says_handover :: "nat \<Rightarrow> (nat, unit, bool) input list \<Rightarrow> unit list" where
  "says_handover i xs = (if xs \<noteq> [] \<and> last xs = Request False then [()] else [])"
definition gives_fail :: "nat \<Rightarrow> (nat, unit, bool) input list \<Rightarrow> outcome \<Rightarrow> bool" where
  "gives_fail i xs oc \<longleftrightarrow> oc = Fail \<and> Request True \<in> set xs"

interpretation never: commit_protocol_with_handover "{0, 1}" "{2 :: nat}" says_handover "\<lambda>st. {st}" gives_fail "\<lambda>i xs. Request True \<in> set xs" "\<lambda>_. True" False
  by unfold_locales (auto simp: says_handover_def gives_fail_def said_snoc)

theorem never_has_all: "never.TERMINATES" "never.VALID" "never.AGREE never.everybody"
proof -
  show "never.TERMINATES" unfolding never.TERMINATES_def gives_fail_def by blast
  show "never.VALID" unfolding never.VALID_def gives_fail_def by blast
  show "never.AGREE never.everybody" unfolding never.AGREE_def gives_fail_def by blast
qed

end
