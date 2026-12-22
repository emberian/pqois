(* Section 5: instances as deterministic machines, executions, NT, V, AG, IT, and the bound of Theorem 11. *)
theory Tradeoff
  imports Outcomes "HOL-Library.Sublist"
begin

section \<open>Inputs, events, histories\<close>

datatype ('i, 'c, 'r) input = Request 'r | Shown 'i 'c | Tick

type_synonym ('i, 'c, 'r) event = "'i \<times> ('i, 'c, 'r) input"

definition hist :: "'i \<Rightarrow> ('i, 'c, 'r) event list \<Rightarrow> ('i, 'c, 'r) input list" where
  "hist i E = map snd (filter (\<lambda>e. fst e = i) E)"

lemma hist_simps [simp]:
  "hist i [] = []" "hist i (E @ G) = hist i E @ hist i G"
  "hist i (e # E) = (if fst e = i then snd e # hist i E else hist i E)"
  by (auto simp: hist_def)

lemma hist_none: "\<forall>e \<in> set G. fst e \<noteq> i \<Longrightarrow> hist i G = []"
  by (auto simp: hist_def filter_empty_conv)

lemma set_hist: "x \<in> set (hist i E) \<longleftrightarrow> (i, x) \<in> set E"
  by (force simp: hist_def)

lemma hist_filter: "P i \<Longrightarrow> hist i (filter (\<lambda>e. P (fst e)) E) = hist i E"
  by (induction E) auto

text \<open>A deterministic machine is a function of its history: \<open>emit i xs\<close> are the statements that instance \<open>i\<close>
  certifies when it consumes the last input of \<open>xs\<close>, and \<open>said i xs\<close> are all it has certified.\<close>

definition said :: "('i \<Rightarrow> ('i, 'c, 'r) input list \<Rightarrow> 'c list) \<Rightarrow> 'i \<Rightarrow> ('i, 'c, 'r) input list \<Rightarrow> 'c list" where
  "said emit i xs = concat (map (\<lambda>n. emit i (take n xs)) [1..<Suc (length xs)])"

lemma said_Nil [simp]: "said emit i [] = []"
  by (simp add: said_def)

lemma said_snoc: "said emit i (xs @ [x]) = said emit i xs @ emit i (xs @ [x])"
proof -
  have "map (\<lambda>n. emit i (take n (xs @ [x]))) [1..<Suc (length xs)] = map (\<lambda>n. emit i (take n xs)) [1..<Suc (length xs)]"
    by (rule map_cong) auto
  moreover have "[1..<Suc (length (xs @ [x]))] = [1..<Suc (length xs)] @ [Suc (length xs)]" by simp
  ultimately show ?thesis unfolding said_def by (simp only: map_append concat_append) simp
qed

lemma said_mono: "set (said emit i xs) \<subseteq> set (said emit i (xs @ ys))"
  by (induction ys rule: rev_induct) (auto simp: said_snoc simp flip: append_assoc)

lemma said_prefix: "prefix xs ys \<Longrightarrow> set (said emit i xs) \<subseteq> set (said emit i ys)"
  using said_mono by (metis prefixE)

definition ticks :: "'i \<Rightarrow> ('i, 'c, 'r) event list \<Rightarrow> nat" where
  "ticks i E = length (filter (\<lambda>x. x = Tick) (hist i E))"

lemma ticks_append [simp]: "ticks i (E @ G) = ticks i E + ticks i G"
  by (simp add: ticks_def)

definition pre :: "(nat \<Rightarrow> 'e) \<Rightarrow> nat \<Rightarrow> 'e list" where
  "pre e n = map e [0..<n]"

lemma pre_Suc: "pre e (Suc n) = pre e n @ [e n]"
  by (simp add: pre_def)

lemma pre_0 [simp]: "pre e 0 = []"
  by (simp add: pre_def)

lemma pre_prefix: "n \<le> n' \<Longrightarrow> prefix (pre e n) (pre e n')"
  by (induction n' rule: dec_induct) (auto simp: pre_Suc)

section \<open>Commit protocols\<close>

text \<open>\<open>Ps\<close> are the participants and \<open>As\<close> the arbiters. A statement may contain statements of others: \<open>within (i, c)\<close>
  is the set of all signed statements in the statement \<open>c\<close> of \<open>i\<close>, itself included. A machine contains only what it was
  shown or has certified itself. A participant is engaged only after a request of its owner. Being engaged and an
  application are irrevocable.\<close>

locale commit_protocol =
  fixes Ps As :: "'i set"
    and emit :: "'i \<Rightarrow> ('i, 'c, 'r) input list \<Rightarrow> 'c list"
    and within :: "'i \<times> 'c \<Rightarrow> ('i \<times> 'c) set"
    and applied :: "'i \<Rightarrow> ('i, 'c, 'r) input list \<Rightarrow> outcome \<Rightarrow> bool"
    and engaged :: "'i \<Rightarrow> ('i, 'c, 'r) input list \<Rightarrow> bool"
  assumes finite_Ps: "finite Ps" and finite_As: "finite As" and disjoint: "Ps \<inter> As = {}"
    and two_participants: "2 \<le> card Ps"
    and within_self: "st \<in> within st"
    and contains_shown: "c \<in> set (emit i (xs @ [x])) \<Longrightarrow> (j, d) \<in> within (i, c)
      \<Longrightarrow> (j = i \<and> d \<in> set (said emit i (xs @ [x]))) \<or> (\<exists>j' d'. Shown j' d' \<in> set (xs @ [x]) \<and> (j, d) \<in> within (j', d'))"
    and applied_stays: "applied i xs oc \<Longrightarrow> applied i (xs @ ys) oc"
    and engaged_stays: "engaged i xs \<Longrightarrow> engaged i (xs @ ys)"
    and engaged_request: "engaged i xs \<Longrightarrow> \<exists>r. Request r \<in> set xs"
begin

abbreviation certified :: "'i \<Rightarrow> ('i, 'c, 'r) event list \<Rightarrow> 'c set" where
  "certified i E \<equiv> set (said emit i (hist i E))"

text \<open>Executions with the set \<open>U\<close> of unsafe instances. An unsafe instance certifies whatever it likes at any time, so it has
  no events; but a statement of a safe instance, wherever it is contained, must have been certified by it.\<close>

definition genuine :: "'i set \<Rightarrow> ('i, 'c, 'r) event list \<Rightarrow> 'i \<Rightarrow> 'c \<Rightarrow> bool" where
  "genuine U E j c \<longleftrightarrow> (\<forall>(j', c') \<in> within (j, c). j' \<in> U \<or> c' \<in> certified j' E)"

inductive run :: "'i set \<Rightarrow> ('i, 'c, 'r) event list \<Rightarrow> bool" for U where
  run_Nil: "run U []"
| run_snoc: "\<lbrakk>run U E; i \<in> Ps \<union> As; i \<notin> U; \<And>j c. x = Shown j c \<Longrightarrow> genuine U E j c\<rbrakk> \<Longrightarrow> run U (E @ [(i, x)])"

definition execution :: "'i set \<Rightarrow> (nat \<Rightarrow> ('i, 'c, 'r) event) \<Rightarrow> bool" where
  "execution U e \<longleftrightarrow> (\<forall>n. run U (pre e n))"

text \<open>The set \<open>L\<close> is live, with the unknown bound \<open>\<beta>\<close> and the stabilization time \<open>g\<close> (an index of the execution): its members
  tick for ever, and a statement of one of them is consumed by each of them before any instance has taken more than \<open>\<beta>\<close> ticks
  since the later of its certification and \<open>g\<close>. Nothing is said about the instances outside \<open>L\<close>.\<close>

definition live :: "'i set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> ('i, 'c, 'r) event) \<Rightarrow> bool" where
  "live L \<beta> g e \<longleftrightarrow> (\<forall>i \<in> L. \<forall>k. \<exists>n. k \<le> ticks i (pre e n))
     \<and> (\<forall>i \<in> L. \<forall>j \<in> L. \<forall>c n n' x. c \<in> certified j (pre e n) \<longrightarrow> max n g \<le> n'
          \<longrightarrow> ticks x (pre e (max n g)) + \<beta> < ticks x (pre e n') \<longrightarrow> Shown j c \<in> set (hist i (pre e n')))"

definition NT :: bool where
  "NT \<longleftrightarrow> (\<exists>E. run {} E \<and> (\<forall>p \<in> Ps. applied p (hist p E) Com))"

definition V :: "nat \<Rightarrow> bool" where
  "V s \<longleftrightarrow> (\<forall>U E. U \<subseteq> As \<longrightarrow> s \<le> card (As - U) \<longrightarrow> run U E
     \<longrightarrow> (\<forall>p \<in> Ps. \<forall>q \<in> Ps. applied p (hist p E) Com \<longrightarrow> engaged q (hist q E)))"

definition AG :: "nat \<Rightarrow> bool" where
  "AG s \<longleftrightarrow> (\<forall>U E. U \<subseteq> As \<longrightarrow> s \<le> card (As - U) \<longrightarrow> run U E
     \<longrightarrow> (\<forall>p \<in> Ps. \<forall>q \<in> Ps. p \<noteq> q \<longrightarrow> \<not> (applied p (hist p E) Com \<and> applied q (hist q E) Fail)))"

definition IT :: "nat \<Rightarrow> bool" where
  "IT l \<longleftrightarrow> (\<forall>e L \<beta> g. execution {} e \<longrightarrow> L \<subseteq> Ps \<union> As \<longrightarrow> l \<le> card (L \<inter> As) \<longrightarrow> live L \<beta> g e
     \<longrightarrow> (\<forall>p \<in> L \<inter> Ps. \<forall>n. engaged p (hist p (pre e n)) \<longrightarrow> (\<exists>n' oc. applied p (hist p (pre e n')) oc)))"

subsection \<open>Runs\<close>

lemma genuine_mono: "genuine U E j c \<Longrightarrow> genuine U (E @ G) j c"
  unfolding genuine_def using said_mono by fastforce

lemma run_prefix: "run U (E @ G) \<Longrightarrow> run U E"
proof (induction G rule: rev_induct)
  case (snoc e G)
  from snoc.prems have "run U (E @ G)"
    by (cases rule: run.cases) (auto simp flip: append_assoc)
  then show ?case by (rule snoc.IH)
qed simp

lemma run_shown: "run U E \<Longrightarrow> (i, Shown j c) \<in> set E \<Longrightarrow> genuine U E j c"
  by (induction rule: run.induct) (auto intro: genuine_mono)

lemma run_certified:
  assumes "run U E" "c \<in> certified i E"
  shows "genuine U E i c"
  using assms
proof (induction arbitrary: i c rule: run.induct)
  case (run_snoc E k x)
  let ?E = "E @ [(k, x)]"
  have r: "run U ?E" using run_snoc.hyps by (intro run.run_snoc) auto
  show ?case
  proof (cases "c \<in> certified i E")
    case True
    then show ?thesis using run_snoc.IH genuine_mono by blast
  next
    case False
    then have ik: "i = k" and c: "c \<in> set (emit i (hist i E @ [x]))"
      using run_snoc.prems by (auto simp: said_snoc split: if_splits)
    show ?thesis unfolding genuine_def
    proof (intro ballI, clarify)
      fix j d assume jd: "(j, d) \<in> within (i, c)" "d \<notin> certified j ?E"
      show "j \<in> U"
      proof (rule ccontr)
      assume "j \<notin> U"
      from contains_shown[OF c jd(1)] consider "j = i" "d \<in> set (said emit i (hist i E @ [x]))"
        | j' d' where "Shown j' d' \<in> set (hist i E @ [x])" "(j, d) \<in> within (j', d')" by blast
      then have "d \<in> certified j ?E"
      proof cases
        case 1 then show ?thesis using ik by simp
      next
        case 2
        then have "(i, Shown j' d') \<in> set ?E" using ik by (auto simp: set_hist)
        from run_shown[OF r this] 2 \<open>j \<notin> U\<close> show ?thesis unfolding genuine_def by blast
      qed
      then show False using jd(2) by blast
      qed
    qed
  qed
qed simp

lemma run_extend:
  assumes "run U E" "\<And>i x. (i, x) \<in> set G \<Longrightarrow> i \<in> Ps \<union> As \<and> i \<notin> U \<and> (\<forall>j c. x = Shown j c \<longrightarrow> genuine U E j c)"
  shows "run U (E @ G)"
  using assms(2)
proof (induction G rule: rev_induct)
  case Nil then show ?case using assms(1) by simp
next
  case (snoc e G)
  obtain i x where e: "e = (i, x)" by (cases e)
  have "run U (E @ G)" by (rule snoc.IH) (use snoc.prems in auto)
  then have "run U ((E @ G) @ [(i, x)])"
    using snoc.prems[of i x] e by (intro run.run_snoc) (auto intro: genuine_mono)
  then show ?case by (simp add: e)
qed

subsection \<open>A side that continues alone\<close>

text \<open>One round: every member of \<open>S\<close> is shown what members have certified and it has not consumed, then every member ticks.\<close>

definition round :: "'i list \<Rightarrow> ('i, 'c, 'r) event list \<Rightarrow> ('i, 'c, 'r) event list" where
  "round S F = [(i, Shown j c). i \<leftarrow> S, j \<leftarrow> S, c \<leftarrow> said emit j (hist j F), Shown j c \<notin> set (hist i F)] @ [(i, Tick). i \<leftarrow> S]"

fun alone :: "'i list \<Rightarrow> ('i, 'c, 'r) event list \<Rightarrow> nat \<Rightarrow> ('i, 'c, 'r) event list" where
  "alone S F 0 = F"
| "alone S F (Suc r) = alone S F r @ round S (alone S F r)"

lemma round_members: "e \<in> set (round S F) \<Longrightarrow> fst e \<in> set S"
  by (auto simp: round_def)

lemma round_cong: "(\<And>i. i \<in> set S \<Longrightarrow> hist i F = hist i G) \<Longrightarrow> round S F = round S G"
  unfolding round_def by (intro arg_cong2[of _ _ _ _ "(@)"] refl arg_cong[of _ _ concat] map_cong) auto

lemma alone_cong:
  "(\<And>i. i \<in> set S \<Longrightarrow> hist i F = hist i G) \<Longrightarrow> i \<in> set S \<Longrightarrow> hist i (alone S F r) = hist i (alone S G r)"
proof (induction r arbitrary: i)
  case (Suc r)
  have "round S (alone S F r) = round S (alone S G r)" by (rule round_cong) (use Suc in auto)
  then show ?case using Suc by simp
qed simp

lemma alone_extends: "\<exists>X. alone S F r = F @ X \<and> (\<forall>e \<in> set X. fst e \<in> set S)"
  by (induction r) (use round_members in \<open>fastforce+\<close>)

lemma run_alone:
  assumes "run {} F" "set S \<subseteq> Ps \<union> As"
  shows "run {} (alone S F r)"
proof (induction r)
  case (Suc r)
  show ?case unfolding alone.simps
    by (rule run_extend[OF Suc]) (use assms(2) run_certified[OF Suc] in \<open>auto simp: round_def\<close>)
qed (simp add: assms)

lemma alone_prefix: "r \<le> r' \<Longrightarrow> prefix (alone S F r) (alone S F r')"
  by (induction r' rule: dec_induct) (auto intro: prefix_order.trans)

lemma alone_length: "S \<noteq> [] \<Longrightarrow> length F + r \<le> length (alone S F r)"
proof (induction r)
  case (Suc r)
  then have "round S (alone S F r) \<noteq> []" by (simp add: round_def)
  then have "1 \<le> length (round S (alone S F r))" by (cases "round S (alone S F r)") auto
  then show ?case using Suc.IH[OF Suc.prems] unfolding alone.simps length_append by linarith
qed simp

lemma ticks_round: "distinct S \<Longrightarrow> ticks i (round S F) = (if i \<in> set S then 1 else 0)"
proof -
  assume d: "distinct S"
  have 1: "ticks i [(i, Shown j c). i \<leftarrow> S, j \<leftarrow> S, c \<leftarrow> said emit j (hist j F), Shown j c \<notin> set (hist i F)] = 0"
    by (auto simp: ticks_def hist_def filter_empty_conv)
  have 2: "ticks i (map (\<lambda>i. (i, Tick)) S) = (if i \<in> set S then 1 else 0)"
    using d by (induction S) (auto simp: ticks_def)
  show ?thesis unfolding round_def ticks_append 1 2 by simp
qed

text \<open>The infinite execution whose prefixes these are.\<close>

definition limit :: "'i list \<Rightarrow> ('i, 'c, 'r) event list \<Rightarrow> nat \<Rightarrow> ('i, 'c, 'r) event" where
  "limit S F n = alone S F (Suc n) ! n"

lemma pre_limit:
  assumes "S \<noteq> []" "n \<le> length (alone S F r)"
  shows "pre (limit S F) n = take n (alone S F r)"
proof (rule nth_equalityI)
  show "length (pre (limit S F) n) = length (take n (alone S F r))" using assms by (simp add: pre_def)
next
  fix k assume "k < length (pre (limit S F) n)"
  then have k: "k < n" by (simp add: pre_def)
  have l: "k < length (alone S F (Suc k))" using alone_length[OF assms(1), of F "Suc k"] by linarith
  have "prefix (alone S F (Suc k)) (alone S F r) \<or> prefix (alone S F r) (alone S F (Suc k))"
    using alone_prefix nat_le_linear by metis
  then have "alone S F (Suc k) ! k = alone S F r ! k"
    using l k assms(2) by (metis less_le_trans nth_append prefixE)
  then show "pre (limit S F) n ! k = take n (alone S F r) ! k" using k by (simp add: pre_def limit_def)
qed

lemma ticks_prefix: "prefix E G \<Longrightarrow> ticks i E \<le> ticks i G"
  by (auto elim!: prefixE)

lemma ticks_alone: "distinct S \<Longrightarrow> ticks i (alone S F r) = ticks i F + (if i \<in> set S then r else 0)"
  by (induction r) (auto simp: ticks_round)

lemma limit_execution: "\<lbrakk>S \<noteq> []; run {} F; set S \<subseteq> Ps \<union> As\<rbrakk> \<Longrightarrow> execution {} (limit S F)"
  unfolding execution_def
proof
  fix n assume a: "S \<noteq> []" "run {} F" "set S \<subseteq> Ps \<union> As"
  have "n \<le> length (alone S F n)" using alone_length[OF a(1), of F n] by linarith
  then have "alone S F n = pre (limit S F) n @ drop n (alone S F n)" by (simp add: pre_limit[OF a(1)])
  then show "run {} (pre (limit S F) n)" using run_alone[OF a(2,3)] run_prefix by metis
qed

lemma limit_live:
  assumes "S \<noteq> []" "distinct S"
  shows "live (set S) 2 (length F) (limit S F)"
  unfolding live_def
proof (intro conjI ballI allI impI)
  fix i k assume i: "i \<in> set S"
  have "pre (limit S F) (length (alone S F k)) = alone S F k" by (simp add: pre_limit[OF assms(1) order_refl])
  then show "\<exists>n. k \<le> ticks i (pre (limit S F) n)" using ticks_alone[OF assms(2)] i by (metis le_add2)
next
  fix i j c n n' x
  assume i: "i \<in> set S" and j: "j \<in> set S" and c: "c \<in> certified j (pre (limit S F) n)"
    and le: "max n (length F) \<le> n'"
    and t: "ticks x (pre (limit S F) (max n (length F))) + 2 < ticks x (pre (limit S F) n')"
  let ?W = "alone S F" and ?m = "max n (length F)"
  \<comment> \<open>\<open>r\<close> is the round in which \<open>?m\<close> falls\<close>
  define r where "r = (LEAST r. ?m \<le> length (?W (Suc r)))"
  have "?m \<le> length (?W (Suc ?m))" using alone_length[OF assms(1), of F "Suc ?m"] by linarith
  then have r1: "?m \<le> length (?W (Suc r))" unfolding r_def by (rule LeastI)
  have r0: "length (?W r) \<le> ?m"
  proof (cases r)
    case (Suc q)
    have "r \<le> q" if "?m \<le> length (?W (Suc q))" unfolding r_def using that by (rule Least_le)
    then show ?thesis unfolding Suc by linarith
  qed simp
  have pW: "pre (limit S F) (length (?W q)) = ?W q" for q by (simp add: pre_limit[OF assms(1) order_refl])
  have "ticks x F + (if x \<in> set S then r else 0) \<le> ticks x (pre (limit S F) ?m)"
    using ticks_prefix[OF pre_prefix[OF r0]] ticks_alone[OF assms(2)] by (metis pW)
  then have "ticks x (?W (Suc (Suc r))) < ticks x (pre (limit S F) n')"
    using t unfolding ticks_alone[OF assms(2)] by (auto split: if_splits)
  then have "\<not> n' \<le> length (?W (Suc (Suc r)))"
    using ticks_prefix[OF pre_prefix] pW by (metis not_le)
  then have p: "prefix (?W (Suc (Suc r))) (pre (limit S F) n')" using pre_prefix pW by (metis nat_le_linear)
  have "prefix (pre (limit S F) n) (pre (limit S F) (length (?W (Suc r))))" using r1 by (intro pre_prefix) linarith
  then have "prefix (pre (limit S F) n) (?W (Suc r))" unfolding pW .
  then have "c \<in> certified j (?W (Suc r))"
    using c said_prefix by (smt (verit) hist_simps(2) prefix_def subsetD)
  then have "Shown j c \<in> set (hist i (?W (Suc r))) \<or> (i, Shown j c) \<in> set (round S (?W (Suc r)))"
    using i j by (auto simp: round_def)
  then have "(i, Shown j c) \<in> set (?W (Suc (Suc r)))" by (auto simp: set_hist)
  then show "Shown j c \<in> set (hist i (pre (limit S F) n'))" using p by (auto simp: set_hist elim!: prefixE)
qed

lemma alone_terminates:
  assumes "IT l" "run {} F" "set S \<subseteq> Ps \<union> As" "distinct S" "l \<le> card (set S \<inter> As)"
    and p: "p \<in> set S" "p \<in> Ps" "engaged p (hist p F)"
  shows "\<exists>r oc. applied p (hist p (alone S F r)) oc"
proof -
  have ne: "S \<noteq> []" using p by auto
  have "pre (limit S F) (length F) = F" using pre_limit[OF ne, of "length F" F 0] by simp
  then obtain n oc where n: "applied p (hist p (pre (limit S F) n)) oc"
    using assms(1)[unfolded IT_def, rule_format, OF limit_execution[OF ne assms(2,3)] assms(3,5) limit_live[OF ne assms(4)],
        of p "length F"] p by auto
  have "n \<le> length (alone S F n)" using alone_length[OF ne, of F n] by linarith
  then have "alone S F n = pre (limit S F) n @ drop n (alone S F n)" by (simp add: pre_limit[OF ne])
  then show ?thesis using applied_stays[OF n] by (metis hist_simps(2))
qed

subsection \<open>Split executions\<close>

text \<open>The events that members of \<open>S\<close> take after \<open>F\<close> in a run with everyone safe can be replayed after \<open>G\<close> with \<open>Q\<close> unsafe, if
  \<open>G\<close> looks to the members of \<open>S\<close> outside \<open>Q\<close> like \<open>F\<close>. The members of \<open>Q\<close> then act in \<open>G\<close> as further copies of their machines.\<close>

lemma replay:
  assumes "run {} (F @ X)" "run Q G"
    and "\<And>j. j \<notin> Q \<Longrightarrow> prefix (hist j F) (hist j G)"
    and "\<And>j. j \<in> S \<Longrightarrow> j \<notin> Q \<Longrightarrow> hist j G = hist j F"
    and "\<forall>e \<in> set X. fst e \<in> S"
  shows "run Q (G @ filter (\<lambda>e. fst e \<notin> Q) X)"
  using assms(1,5)
proof (induction X rule: rev_induct)
  case Nil then show ?case using assms(2) by simp
next
  case (snoc e X)
  obtain i x where e: "e = (i, x)" by (cases e)
  have r: "run {} ((F @ X) @ [(i, x)])" using snoc.prems e by simp
  then have r0: "run {} (F @ X)" by (rule run_prefix)
  let ?X = "filter (\<lambda>e. fst e \<notin> Q) X"
  have IH: "run Q (G @ ?X)" using snoc r0 by simp
  show ?case
  proof (cases "i \<in> Q")
    case True then show ?thesis using IH e by simp
  next
    case False
    have same: "c' \<in> certified j' (G @ ?X)" if "c' \<in> certified j' (F @ X)" "j' \<notin> Q" for j' c'
    proof (cases "j' \<in> S")
      case True
      then have "hist j' (G @ ?X) = hist j' (F @ X)"
        using assms(4) that(2) hist_filter[of "\<lambda>i. i \<notin> Q" j' X] by simp
      then show ?thesis using that by simp
    next
      case False
      then have "hist j' X = []" using snoc.prems(2) by (intro hist_none) auto
      then have "c' \<in> certified j' F" using that by simp
      then have "c' \<in> certified j' G" using said_prefix[OF assms(3)[OF that(2)]] by blast
      then show ?thesis using said_mono by fastforce
    qed
    from r have "i \<in> Ps \<union> As \<and> (\<forall>j c. x = Shown j c \<longrightarrow> genuine {} (F @ X) j c)"
      by (cases rule: run.cases) auto
    then have "run Q ((G @ ?X) @ [(i, x)])"
      using IH False same by (intro run.run_snoc) (fastforce simp: genuine_def)+
    then show ?thesis using e False by simp
  qed
qed

text \<open>Both claims of the proof. \<open>E1\<close> and \<open>E2\<close> differ from \<open>E\<close> only in the histories of members of \<open>Q\<close>. If \<open>q\<close> commits when its
  side continues alone from \<open>E2\<close>, then \<open>p\<close> commits when its side continues alone from \<open>E1\<close>.\<close>

lemma sides_agree:
  assumes ax: "V s" "AG s" "IT l"
    and Q: "Q \<subseteq> As" "s \<le> card (As - Q)"
    and runs: "run {} E" "run {} E1" "run {} E2"
    and same: "\<And>i. i \<notin> Q \<Longrightarrow> hist i E1 = hist i E" "\<And>i. i \<notin> Q \<Longrightarrow> hist i E2 = hist i E"
    and Sa: "set Sa \<subseteq> Ps \<union> As" "distinct Sa" "l \<le> card (set Sa \<inter> As)" "p \<in> set Sa" "p \<in> Ps"
    and Sb: "set Sb \<subseteq> Ps \<union> As" "q \<in> set Sb" "q \<in> Ps" and meet: "set Sa \<inter> set Sb \<subseteq> Q"
    and com: "applied q (hist q (alone Sb E2 r2)) Com"
  shows "\<exists>r1. applied p (hist p (alone Sa E1 r1)) Com"
proof -
  let ?f = "filter (\<lambda>e. fst e \<notin> Q)"
  have nQ: "p \<notin> Q" "q \<notin> Q" using Q disjoint Sa(5) Sb(3) by auto
  then have pq: "p \<notin> set Sb" "q \<notin> set Sa" using meet Sa(4) Sb(2) by auto
  have G0: "run Q (?f E)" using replay[of "[]" E Q "[]" UNIV] runs(1) by (simp add: run_Nil)
  have h0: "j \<notin> Q \<Longrightarrow> hist j (?f E) = hist j E" for j using hist_filter[of "\<lambda>i. i \<notin> Q" j E] by simp
  obtain X2 where X2: "alone Sb E2 r2 = E2 @ X2" "\<forall>e \<in> set X2. fst e \<in> set Sb" using alone_extends by blast
  let ?G = "?f E @ ?f X2"
  have r2: "run {} (E2 @ X2)" using run_alone[OF runs(3) Sb(1)] X2(1) by metis
  have G1: "run Q ?G" by (rule replay[OF r2 G0, where S = "set Sb"]) (use X2 h0 same in auto)
  have hf: "j \<notin> Q \<Longrightarrow> hist j (?f X) = hist j X" for j X using hist_filter[of "\<lambda>i. i \<notin> Q" j X] by simp
  have q: "hist q ?G = hist q (alone Sb E2 r2)" using X2 h0 hf same nQ by simp
  have p0: "hist p ?G = hist p E1" using X2 h0 hf same nQ pq by (auto intro!: hist_none)
  have "engaged p (hist p ?G)" using ax(1) Q G1 com q Sa(5) Sb(3) unfolding V_def by metis
  then have "engaged p (hist p E1)" by (simp only: p0)
  then obtain r1 oc where oc: "applied p (hist p (alone Sa E1 r1)) oc"
    using alone_terminates[OF ax(3) runs(2) Sa(1-3)] Sa by blast
  obtain X1 where X1: "alone Sa E1 r1 = E1 @ X1" "\<forall>e \<in> set X1. fst e \<in> set Sa" using alone_extends by blast
  have r1: "run {} (E1 @ X1)" using run_alone[OF runs(2) Sa(1)] X1(1) by metis
  have no2: "j \<in> set Sa \<Longrightarrow> j \<notin> Q \<Longrightarrow> hist j X2 = []" for j using X2 meet by (intro hist_none) auto
  have hG: "j \<notin> Q \<Longrightarrow> hist j ?G = hist j E @ hist j X2" for j by (simp add: h0 hf)
  have G2: "run Q (?G @ ?f X1)"
  proof (rule replay[OF r1 G1, where S = "set Sa"])
    show "prefix (hist j E1) (hist j ?G)" if "j \<notin> Q" for j by (simp only: hG[OF that] same(1)[OF that]) simp
    show "hist j ?G = hist j E1" if "j \<in> set Sa" "j \<notin> Q" for j by (simp only: hG[OF that(2)] same(1)[OF that(2)] no2[OF that] append_Nil2)
  qed (rule X1(2))
  have p2: "hist p (?G @ ?f X1) = hist p (alone Sa E1 r1)" 
    by (simp only: hist_simps(2) h0[OF nQ(1)] hf[OF nQ(1)] X1(1) same(1)[OF nQ(1)] no2[OF Sa(4) nQ(1)] append_Nil2)
  have "hist q X1 = []" using X1 pq by (intro hist_none) auto
  then have q2: "hist q (?G @ ?f X1) = hist q (alone Sb E2 r2)" using q
    by (simp only: hist_simps(2) hf[OF nQ(2)] append_assoc append_Nil2)
  have "p \<noteq> q" using pq Sa by auto
  then have "oc \<noteq> Fail" using ax(2) Q G2 com oc p2 q2 Sa(5) Sb(3) unfolding AG_def by metis
  then have "oc = Com" by (cases oc) auto
  then show ?thesis using oc by blast
qed

lemma no_two_sides:
  assumes ax: "NT" "V s" "AG s" "IT l"
    and L: "L1 \<union> L2 = As" "l \<le> card L1" "l \<le> card L2" "s \<le> card (As - L1 \<inter> L2)"
  shows False
proof -
  obtain p q where pq: "p \<in> Ps" "q \<in> Ps" "p \<noteq> q"
  proof -
    from obtain_subset_with_card_n[OF two_participants] obtain T where "T \<subseteq> Ps" "card T = 2" by blast
    then show ?thesis using that unfolding card_2_iff by blast
  qed
  let ?Q = "L1 \<inter> L2"
  have Q: "?Q \<subseteq> As" using L by auto
  have fin: "finite ({p} \<union> L1)" "finite ((Ps - {p}) \<union> L2)" using L finite_As finite_Ps by (auto intro: finite_subset)
  obtain Sa where Sa: "set Sa = {p} \<union> L1" "distinct Sa" using finite_distinct_list[OF fin(1)] by blast
  obtain Sb where Sb: "set Sb = (Ps - {p}) \<union> L2" "distinct Sb" using finite_distinct_list[OF fin(2)] by blast
  have As: "set Sa \<inter> As = L1" "set Sb \<inter> As = L2" using Sa Sb L pq disjoint by auto
  have meet: "set Sa \<inter> set Sb \<subseteq> ?Q" using Sa Sb L pq disjoint by auto
  have sub: "set Sa \<subseteq> Ps \<union> As" "set Sb \<subseteq> Ps \<union> As" using Sa Sb L pq by auto
  have mem: "p \<in> set Sa" "q \<in> set Sb" using Sa Sb pq by auto
  let ?a = "\<lambda>E. \<exists>r. applied p (hist p (alone Sa E r)) Com" and ?b = "\<lambda>E. \<exists>r. applied q (hist q (alone Sb E r)) Com"
  have ab: "?a E1" if "?b E2" "run {} E" "run {} E1" "run {} E2"
    "\<And>i. i \<notin> ?Q \<Longrightarrow> hist i E1 = hist i E" "\<And>i. i \<notin> ?Q \<Longrightarrow> hist i E2 = hist i E" for E E1 E2
  proof -
    have l: "l \<le> card (set Sa \<inter> As)" by (simp only: As L)
    from that(1) obtain r where r: "applied q (hist q (alone Sb E2 r)) Com" by blast
    show ?thesis
      by (rule sides_agree[OF ax(2-4) Q L(4) that(2-4) that(5,6) sub(1) Sa(2) l mem(1) pq(1) sub(2) mem(2) pq(2) meet r])
  qed
  have ba: "?b E" if "?a E" "run {} E" for E
  proof -
    have meet': "set Sb \<inter> set Sa \<subseteq> ?Q" using meet by blast
    have l: "l \<le> card (set Sb \<inter> As)" by (simp only: As L)
    from that(1) obtain r where r: "applied p (hist p (alone Sa E r)) Com" by blast
    show ?thesis
      by (rule sides_agree[OF ax(2-4) Q L(4) that(2,2,2) refl refl sub(2) Sb(2) l mem(2) pq(2) sub(1) mem(1) pq(1) meet' r])
  qed
  obtain E where E: "run {} E" "applied q (hist q E) Com" using ax(1) pq unfolding NT_def by blast
  then have "applied q (hist q (alone Sb E 0)) Com" by simp
  then have "?b E" by blast
  with E(1) have "?b []"
  proof (induction E rule: rev_induct)
    case (snoc e E)
    obtain y x where e: "e = (y, x)" by (cases e)
    have r: "run {} E" using run_prefix snoc.prems by blast
    consider "y \<in> ?Q" | "y \<notin> set Sb" | "y \<notin> set Sa" using meet by blast
    then have "?b E"
    proof cases
      case 1
      then have "?a E" by (intro ab[OF snoc.prems(2) r r snoc.prems(1)]) (auto simp: e)
      then show ?thesis using ba r by blast
    next
      case 2
      then have "hist q (alone Sb (E @ [e]) r) = hist q (alone Sb E r)" for r
        by (intro alone_cong) (auto simp: e mem)
      then show ?thesis using snoc.prems(2) by simp
    next
      case 3
      then have h: "hist p (alone Sa (E @ [e]) r) = hist p (alone Sa E r)" for r
        by (intro alone_cong) (auto simp: e mem)
      have "?a (E @ [e])" using ab[OF snoc.prems(2)] snoc.prems(1) by blast
      then show ?thesis using ba r h by simp
    qed
    then show ?case using snoc.IH r by blast
  qed
  then obtain r where r: "applied q (hist q (alone Sb [] r)) Com" by blast
  have "run {} (alone Sb [] r)" by (rule run_alone[OF run_Nil sub(2)])
  moreover have "s \<le> card (As - {})" using L(4) card_mono[OF finite_As, of "As - ?Q"] by simp
  ultimately have "engaged p (hist p (alone Sb [] r))" using ax(2) r pq unfolding V_def by blast
  moreover have "p \<notin> set Sb" using Sb L pq disjoint by auto
  then have "hist p (alone Sb [] r) = []"
    using alone_extends[of Sb "[]" r] by (auto intro!: hist_none)
  ultimately show False using engaged_request by fastforce
qed

text \<open>Theorem 11. The hypotheses \<open>s \<le> m\<close> and \<open>l \<le> m\<close> say that \<open>s\<close> and \<open>l\<close> are numbers of arbiters.\<close>

theorem theorem_11_tradeoff:
  assumes ax: "NT" "V s" "AG s" "IT l" and "s \<le> card As" "l \<le> card As"
  shows "card As < 2 * l \<and> 2 * (card As - l) + 1 \<le> s"
proof (rule ccontr)
  assume neg: "\<not> ?thesis"
  obtain L1 where L1: "L1 \<subseteq> As" "card L1 = l" using obtain_subset_with_card_n[OF assms(6)] by metis
  have c1: "card (As - L1) = card As - l" using L1 finite_As by (simp add: card_Diff_subset finite_subset)
  show False
  proof (cases "card As < 2 * l")
    case True
    then have s: "s \<le> 2 * (card As - l)" using neg by simp
    have "2 * l - card As \<le> card L1" using L1 assms(6) by simp
    from obtain_subset_with_card_n[OF this] obtain X where X: "X \<subseteq> L1" "card X = 2 * l - card As" by blast
    let ?L2 = "(As - L1) \<union> X"
    have fX: "finite X" "finite L1" using X L1 finite_As by (auto intro: finite_subset)
    have "card ?L2 = card (As - L1) + card X" using X finite_As fX by (intro card_Un_disjoint) auto
    then have 2: "card ?L2 = l" using c1 X True assms(6) by simp
    have "As - L1 \<inter> ?L2 = As - X" using X L1 by auto
    then have "card (As - L1 \<inter> ?L2) = card As - card X" using X L1 fX by (simp add: card_Diff_subset subset_trans)
    then have 3: "s \<le> card (As - L1 \<inter> ?L2)" using s X True assms(6) by simp
    show False by (rule no_two_sides[OF ax, of L1 ?L2]) (use L1 X 2 3 in auto)
  next
    case False
    show False by (rule no_two_sides[OF ax, of L1 "As - L1"]) (use L1 c1 False assms in auto)
  qed
qed

end

end
