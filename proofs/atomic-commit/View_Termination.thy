(* Theorem 12: non-triviality and termination of the protocol with views. *)
theory View_Termination
  imports View_Protocol
begin

context view_protocol
begin

section \<open>What holds after every input\<close>

lemma steps_view [simp]:
  "view (goto v s) = v" "view (start_timer i s) = view s" "view (propose i s) = view s" "view (prepare i s) = view s" "view (accept i s) = view s"
  by (simp_all add: goto_def start_timer_def propose_def prepare_def accept_def Let_def)

lemma steps_timer [simp]:
  "running (propose i s) = running s" "running (prepare i s) = running s" "running (accept i s) = running s"
  "count (propose i s) = count s" "count (prepare i s) = count s" "count (accept i s) = count s" "\<not> running (goto v s)"
  by (simp_all add: goto_def propose_def prepare_def accept_def Let_def)

text \<open>No rule is left to apply.\<close>

definition heard :: "'i \<Rightarrow> 'i arbiter \<Rightarrow> bool" where
  "heard i s \<longleftrightarrow> (\<forall>u. card As - l + 1 \<le> card (claims (kn i s) u) \<longrightarrow> u \<le> view s)"

definition timed :: "'i \<Rightarrow> 'i arbiter \<Rightarrow> bool" where
  "timed i s \<longleftrightarrow> (1 < view s \<longrightarrow> l \<le> card (claims (kn i s) (view s)) \<longrightarrow> running s)"

definition led :: "'i \<Rightarrow> 'i arbiter \<Rightarrow> bool" where
  "led i s \<longleftrightarrow> (coord (view s) = i \<longrightarrow> (if view s = 1 then lams Com \<subseteq> kn i s else l \<le> card (fst ` reports (kn i s) (view s)))
     \<longrightarrow> (\<exists>oc J. Propose (view s) oc J \<in> set (own s)))"

definition voted :: "'i \<Rightarrow> 'i arbiter \<Rightarrow> bool" where
  "voted i s \<longleftrightarrow> (\<forall>oc. proposed (kn i s) (view s) oc \<longrightarrow> (\<exists>oc. Prepare (view s) oc \<in> set (own s)))"

definition closed :: "'i \<Rightarrow> 'i arbiter \<Rightarrow> bool" where
  "closed i s \<longleftrightarrow> (\<forall>oc. l \<le> card (votes (kn i s) (view s) oc) \<longrightarrow> (\<exists>oc. Accept (view s) oc \<in> set (own s)))"

definition settled :: "'i \<Rightarrow> 'i arbiter \<Rightarrow> bool" where
  "settled i s \<longleftrightarrow> heard i s \<and> timed i s \<and> led i s \<and> voted i s \<and> closed i s"

lemma claims_above: "vw c < u \<Longrightarrow> claims (insert (i, c) K) u = claims K u"
  by (auto simp: claims_def)

lemma claims_here:
  assumes "inv i s" "vw c = view s" "view s < u \<or> 1 < view s \<and> u = view s"
  shows "claims (insert (i, c) (kn i s)) u = claims (kn i s) u"
proof (cases "view s < u")
  case True then show ?thesis using assms(2) by (intro claims_above) simp
next
  case False
  then have u: "1 < view s" "u = view s" using assms(3) by auto
  obtain P where "New (view s) P \<in> set (own s)" using inv_entered[OF assms(1) u(1)] by blast
  then have "(i, New (view s) P) \<in> kn i s" by (simp add: kn_def)
  then have "i \<in> As \<Longrightarrow> i \<in> claims (kn i s) u" unfolding claims_def u(2) using le_refl by (metis (mono_tags, lifting) mem_Collect_eq vw.simps(2))
  then show ?thesis by (auto simp: claims_def)
qed

lemma heard_say:
  assumes "inv i s" "heard i s" "vw c = view s" "kn i s' = insert (i, c) (kn i s)" "view s' = view s"
  shows "heard i s'"
  unfolding heard_def assms(4,5)
proof (intro allI impI)
  fix u assume a: "card As - l + 1 \<le> card (claims (insert (i, c) (kn i s)) u)"
  show "u \<le> view s"
  proof (rule ccontr)
    assume "\<not> u \<le> view s"
    then have "claims (insert (i, c) (kn i s)) u = claims (kn i s) u" using assms(3) by (intro claims_above) simp
    then show False using a assms(2) \<open>\<not> u \<le> view s\<close> unfolding heard_def by simp
  qed
qed

lemma timed_say:
  assumes "inv i s" "timed i s" "vw c = view s" "kn i s' = insert (i, c) (kn i s)" "view s' = view s" "running s \<Longrightarrow> running s'"
  shows "timed i s'"
  unfolding timed_def assms(4,5) using claims_here[OF assms(1,3), of "view s"] assms(2,6) unfolding timed_def by auto

lemma heard_enter: "\<lbrakk>inv i s; \<exists>B. \<forall>(a, c) \<in> seen s. vw c \<le> B\<rbrakk> \<Longrightarrow> heard i (enter i s)"
proof -
  assume a: "inv i s" "\<exists>B. \<forall>(a, c) \<in> seen s. vw c \<le> B"
  show ?thesis
  proof (rule enter_cases[OF a])
    assume "enter i s = s" "\<And>u. card As - l + 1 \<le> card (claims (kn i s) u) \<Longrightarrow> u \<le> view s"
    then show ?thesis by (simp add: heard_def)
  next
    fix v assume e: "enter i s = goto v s" "\<And>u. card As - l + 1 \<le> card (claims (kn i s) u) \<Longrightarrow> u \<le> v"
    have k: "kn i (goto v s) = insert (i, New v (latest s)) (kn i s)" by (auto simp: goto_def kn_def)
    show ?thesis unfolding e(1) heard_def k
    proof (intro allI impI)
      fix u assume u: "card As - l + 1 \<le> card (claims (insert (i, New v (latest s)) (kn i s)) u)"
      show "u \<le> view (goto v s)"
      proof (rule ccontr)
        assume n: "\<not> u \<le> view (goto v s)"
        then have "claims (insert (i, New v (latest s)) (kn i s)) u = claims (kn i s) u" by (intro claims_above) simp
        then show False using u e(2)[of u] n by simp
      qed
    qed
  qed
qed

lemma settle_settled:
  assumes i: "inv i s" "\<exists>B. \<forall>(a, c) \<in> seen s. vw c \<le> B"
  shows "settled i (settle i s)"
proof -
  define a where "a = enter i s"
  define b where "b = start_timer i a"
  define c where "c = propose i b"
  define d where "d = prepare i c"
  define e where "e = accept i d"
  have ia: "inv i a" unfolding a_def by (rule inv_enter[OF i])
  have ib: "inv i b" unfolding b_def by (rule inv_start[OF ia])
  have ic: "inv i c" unfolding c_def by (rule inv_propose[OF ib])
  have id: "inv i d" unfolding d_def by (rule inv_prepare[OF ic])
  have vw: "view b = view a" "view c = view a" "view d = view a" "view e = view a" by (simp_all add: b_def c_def d_def e_def)
  have ha: "heard i a" unfolding a_def by (rule heard_enter[OF i])
  have b: "heard i b \<and> timed i b"
  proof (rule start_timer_cases[of i a])
    assume "start_timer i a = a" "running a \<or> \<not> l \<le> card (claims (kn i a) (view a))"
    then show ?thesis using ha by (auto simp: b_def timed_def)
  next
    fix W assume W: "start_timer i a = say (Started (view a) W) (a\<lparr>running := True, count := 0\<rparr>)"
    have k: "kn i b = insert (i, Started (view a) W) (kn i a)" "running b" by (auto simp: b_def W kn_def)
    then show ?thesis using heard_say[OF ia ha _ k(1) vw(1)] by (simp add: timed_def)
  qed
  have c: "heard i c \<and> timed i c \<and> led i c"
  proof (rule propose_cases[OF ib])
    assume s: "propose i b = b"
      "coord (view b) \<noteq> i \<or> (\<exists>oc J. Propose (view b) oc J \<in> set (own b))
        \<or> (if view b = 1 then \<not> lams Com \<subseteq> kn i b else \<not> l \<le> card (fst ` reports (kn i b) (view b)))"
    then have "led i b" unfolding led_def by (auto split: if_splits)
    then show ?thesis using s(1) b by (simp add: c_def)
  next
    fix oc J assume s: "propose i b = say (Propose (view b) oc J) b"
    have k: "kn i c = insert (i, Propose (view b) oc J) (kn i b)" "view c = view b" "running c = running b" by (auto simp: c_def s kn_def)
    have "led i c" unfolding led_def k(2) by (auto simp: c_def s)
    then show ?thesis using heard_say[OF ib _ _ k(1,2)] timed_say[OF ib _ _ k(1,2)] b k(3) by simp
  qed
  have d: "heard i d \<and> timed i d \<and> led i d \<and> voted i d"
  proof (rule prepare_cases[of i c])
    assume s: "prepare i c = c" "(\<exists>oc. Prepare (view c) oc \<in> set (own c)) \<or> (\<forall>oc. \<not> proposed (kn i c) (view c) oc)"
    then show ?thesis using c by (auto simp: d_def voted_def)
  next
    fix oc assume s: "prepare i c = say (Prepare (view c) oc) c"
    have k: "kn i d = insert (i, Prepare (view c) oc) (kn i c)" "view d = view c" "running d = running c" by (auto simp: d_def s kn_def)
    have l1: "led i d"
    proof -
      have r: "reports (kn i d) (view c) = reports (kn i c) (view c)" unfolding k(1) reports_def by auto
      have m: "lams Com \<subseteq> kn i d \<longleftrightarrow> lams Com \<subseteq> kn i c" unfolding k(1) by (auto simp: lams_def)
      show ?thesis using c unfolding led_def k(2) r m by (auto simp: d_def s)
    qed
    have "voted i d" unfolding voted_def k(2) by (auto simp: d_def s)
    then show ?thesis using heard_say[OF ic _ _ k(1,2)] timed_say[OF ic _ _ k(1,2)] c k(3) l1 by simp
  qed
  have "heard i e \<and> timed i e \<and> led i e \<and> voted i e \<and> closed i e"
  proof (rule accept_cases[of i d])
    assume s: "accept i d = d" "(\<exists>oc. Accept (view d) oc \<in> set (own d)) \<or> (\<forall>oc. \<not> l \<le> card (votes (kn i d) (view d) oc))"
    then show ?thesis using d by (auto simp: e_def closed_def)
  next
    fix oc assume s: "accept i d = say (Accept (view d) oc) (d\<lparr>latest := Some (Cert (view d) oc (votes (kn i d) (view d) oc))\<rparr>)"
    have k: "kn i e = insert (i, Accept (view d) oc) (kn i d)" "view e = view d" "running e = running d" by (auto simp: e_def s kn_def)
    have o: "set (own e) = insert (Accept (view d) oc) (set (own d))" by (auto simp: e_def s)
    have l1: "led i e"
    proof -
      have r: "reports (kn i e) (view d) = reports (kn i d) (view d)" unfolding k(1) reports_def by auto
      have m: "lams Com \<subseteq> kn i e \<longleftrightarrow> lams Com \<subseteq> kn i d" unfolding k(1) by (auto simp: lams_def)
      show ?thesis using d unfolding led_def k(2) r m o by auto
    qed
    have "proposed (kn i e) (view d) oc' \<longleftrightarrow> proposed (kn i d) (view d) oc'" for oc' unfolding k(1) proposed_def by auto
    then have v: "voted i e" using d unfolding voted_def k(2) o by auto
    have "closed i e" unfolding closed_def k(2) o by auto
    then show ?thesis using heard_say[OF id _ _ k(1,2)] timed_say[OF id _ _ k(1,2)] d k(3) l1 v by simp
  qed
  then show ?thesis unfolding settled_def e_def d_def c_def b_def a_def settle_def .
qed

lemma Ps_nonempty: "Ps \<noteq> {}"
  using two by auto

lemma settled_st: "settled i (st i xs)"
proof (induction xs rule: rev_induct)
  case Nil
  have "\<not> lams Com \<subseteq> kn i init" using Ps_nonempty by (simp add: lams_def kn_def init_def)
  then show ?case using l_pos
    by (simp add: settled_def heard_def timed_def led_def voted_def closed_def init_def kn_def claims_def proposed_def votes_def)
next
  case (snoc x xs)
  have "settled i (settle i (raw i (st i xs) x))" by (rule settle_settled[OF raw_ok[OF inv_st]])
  then show ?case unfolding st_simps step_raw using snoc by (cases x) simp_all
qed

section \<open>Views and timers\<close>

lemma view_enter: "\<lbrakk>inv i s; \<exists>B. \<forall>(a, c) \<in> seen s. vw c \<le> B\<rbrakk> \<Longrightarrow> view s \<le> view (enter i s)"
  by (rule enter_cases[of i s]) auto

lemma view_settle: "\<lbrakk>inv i s; \<exists>B. \<forall>(a, c) \<in> seen s. vw c \<le> B\<rbrakk> \<Longrightarrow> view s \<le> view (settle i s)"
  unfolding settle_def using view_enter by simp

lemma view_raw: "view s \<le> view (raw i s x)"
  by (cases x) auto

lemma view_step: "view (st i xs) \<le> view (st i (xs @ [x]))"
proof -
  have "view (raw i (st i xs) x) \<le> view (settle i (raw i (st i xs) x))" by (rule view_settle[OF raw_ok[OF inv_st]])
  then have "view (st i xs) \<le> view (settle i (raw i (st i xs) x))" using view_raw le_trans by blast
  then show ?thesis unfolding st_simps step_raw by (cases x) simp_all
qed

lemma view_mono: "view (st i xs) \<le> view (st i (xs @ ys))"
proof (induction ys rule: rev_induct)
  case (snoc y ys)
  then show ?case using view_step[of i "xs @ ys" y] by simp
qed simp

lemma own_mono: "set (own (st i xs)) \<subseteq> set (own (st i (xs @ ys)))"
proof (induction ys rule: rev_induct)
  case (snoc y ys)
  have "set (own (st i (xs @ ys))) \<subseteq> set (own (st i ((xs @ ys) @ [y])))"
    unfolding st_simps using set_mono_prefix[OF own_step] .
  then show ?case using snoc by simp
qed simp

lemma settle_timer:
  assumes "running (settle i s)"
  shows "(settle i s) = (settle i s) \<and> (running s \<and> view (settle i s) = view s \<and> count (settle i s) = count s
     \<or> count (settle i s) = 0 \<and> (\<exists>W. Started (view (settle i s)) W \<in> set (own (settle i s))))"
proof -
  let ?a = "enter i s" and ?b = "start_timer i (enter i s)"
  have sb: "view (settle i s) = view ?a" "running (settle i s) = running ?b" "count (settle i s) = count ?b" by (simp_all add: settle_def)
  have o: "set (own ?b) \<subseteq> set (own (settle i s))"
    unfolding settle_def by (intro set_mono_prefix) (meson own_grows prefix_order.trans)
  have "?b = ?a \<and> running ?a \<or> count ?b = 0 \<and> (\<exists>W. Started (view ?a) W \<in> set (own ?b))"
  proof (rule start_timer_cases[of i ?a])
    fix W assume "start_timer i ?a = say (Started (view ?a) W) (?a\<lparr>running := True, count := 0\<rparr>)"
    then show ?thesis by auto
  qed (use assms sb in auto)
  moreover have "running ?a \<Longrightarrow> ?a = s"
    by (auto simp: enter_def Let_def split: if_splits)
  ultimately show ?thesis using sb o by auto
qed

lemma settle_runs:
  assumes "running s" "view (settle i s) = view s" "inv i s" "\<exists>B. \<forall>(a, c) \<in> seen s. vw c \<le> B"
  shows "running (settle i s) \<and> count (settle i s) = count s"
proof -
  have "enter i s = s"
  proof (rule enter_cases[OF assms(3,4)])
    fix v assume "enter i s = goto v s" "view s < v"
    then show ?thesis using assms(2) by (simp add: settle_def)
  qed
  moreover have "start_timer i s = s" using assms(1) by (simp add: start_timer_def)
  ultimately show ?thesis using assms(1) by (simp add: settle_def)
qed

abbreviation tk :: "('i, 'i stm, unit) input list \<Rightarrow> nat" where
  "tk xs \<equiv> length (filter (\<lambda>x. x = Tick) xs)"

lemma timer:
  "running (st i xs) \<Longrightarrow> count (st i xs) < view (st i xs) * \<tau> \<and> (1 < view (st i xs) \<longrightarrow>
     (\<exists>ys zs W. xs = ys @ zs \<and> Started (view (st i xs)) W \<in> set (own (st i ys)) \<and> tk zs = count (st i xs)))"
proof (induction xs rule: rev_induct)
  case Nil then show ?case using tau by (simp add: init_def)
next
  case (snoc x xs)
  let ?s = "st i xs" and ?t = "st i (xs @ [x])"
  show ?case
  proof (cases "\<exists>r. x = Request r")
    case True
    then have x: "?t = ?s" "x \<noteq> Tick" by auto
    then have I: "count ?s < view ?s * \<tau>" "1 < view ?s \<Longrightarrow> \<exists>ys zs W. xs = ys @ zs \<and> Started (view ?s) W \<in> set (own (st i ys)) \<and> tk zs = count ?s"
      using snoc by auto
    have "\<exists>ys zs W. xs @ [x] = ys @ zs \<and> Started (view ?s) W \<in> set (own (st i ys)) \<and> tk zs = count ?s" if g: "1 < view ?s"
    proof -
      obtain ys zs W where "xs = ys @ zs" "Started (view ?s) W \<in> set (own (st i ys))" "tk zs = count ?s" using I(2)[OF g] by blast
      then show ?thesis using x(2) by (intro exI[of _ ys] exI[of _ "zs @ [x]"] exI[of _ W]) simp
    qed
    then show ?thesis unfolding x(1) using I(1) by blast
  next
    case False
    let ?r = "raw i ?s x"
    have t: "?t = settle i ?r" using False unfolding st_simps step_raw by (cases x) simp_all
    have v1: "1 \<le> view ?t" by (rule inv_view[OF inv_st])
    from settle_timer[of i ?r] snoc.prems t consider
      (same) "running ?r" "view ?t = view ?r" "count ?t = count ?r"
      | (new) W where "count ?t = 0" "Started (view ?t) W \<in> set (own ?t)" by auto
    then show ?thesis
    proof cases
      case new
      then have "\<exists>ys zs W. xs @ [x] = ys @ zs \<and> Started (view ?t) W \<in> set (own (st i ys)) \<and> tk zs = count ?t"
        by (intro exI[of _ "xs @ [x]"] exI[of _ "[]"] exI[of _ W]) simp
      moreover have "count ?t < view ?t * \<tau>" using new(1) v1 tau by simp
      ultimately show ?thesis by blast
    next
      case same
      have r: "running ?s" "view ?r = view ?s" "count ?r = count ?s + tk [x]" "count ?r < view ?s * \<tau> \<or> x \<noteq> Tick"
        using same(1) False by (cases x; auto split: if_splits)+
      have I: "count ?s < view ?s * \<tau>" "1 < view ?s \<Longrightarrow> \<exists>ys zs W. xs = ys @ zs \<and> Started (view ?s) W \<in> set (own (st i ys)) \<and> tk zs = count ?s"
        using snoc.IH[OF r(1)] by auto
      have "count ?t < view ?t * \<tau>" using r I(1) same by (cases "x = Tick") auto
      moreover have "\<exists>ys zs W. xs @ [x] = ys @ zs \<and> Started (view ?t) W \<in> set (own (st i ys)) \<and> tk zs = count ?t" if g: "1 < view ?t"
      proof -
        have v: "view ?t = view ?s" "count ?t = count ?s + tk [x]" using same r by simp_all
        obtain ys zs W where y: "xs = ys @ zs" "Started (view ?s) W \<in> set (own (st i ys))" "tk zs = count ?s" using I(2) g unfolding v(1) by blast
        then have "xs @ [x] = ys @ (zs @ [x])" "tk (zs @ [x]) = count ?s + tk [x]" by simp_all
        then show ?thesis unfolding v using y(2) by blast
      qed
      ultimately show ?thesis by blast
    qed
  qed
qed

lemma timer_runs:
  assumes "running (st i xs)" "view (st i (xs @ zs)) = view (st i xs)"
  shows "running (st i (xs @ zs)) \<and> count (st i (xs @ zs)) = count (st i xs) + tk zs"
  using assms(2)
proof (induction zs rule: rev_induct)
  case Nil then show ?case using assms(1) by simp
next
  case (snoc x zs)
  let ?s = "st i (xs @ zs)" and ?t = "st i ((xs @ zs) @ [x])"
  have t0: "view ?t = view (st i xs)" using snoc.prems by simp
  have v: "view ?s = view (st i xs)" using view_mono[of i xs zs] view_step[of i "xs @ zs" x] t0 by linarith
  then have I: "running ?s" "count ?s = count (st i xs) + tk zs" using snoc.IH by auto
  show ?case
  proof (cases "\<exists>r. x = Request r")
    case True then show ?thesis using I unfolding append_assoc[symmetric] st_simps by auto
  next
    case False
    let ?r = "raw i ?s x"
    have t: "?t = settle i ?r" using False unfolding st_simps step_raw by (cases x) simp_all
    have "view ?r \<le> view ?t" unfolding t by (rule view_settle[OF raw_ok[OF inv_st]])
    then have vr: "view ?r = view ?s" using view_raw[of ?s i x] t0 v by linarith
    have r: "running ?r" "count ?r = count ?s + tk [x]" using vr I(1) False by (cases x; auto split: if_splits)+
    have "view (settle i ?r) = view ?r" using t t0 v vr by simp
    from settle_runs[OF r(1) this raw_ok[OF inv_st]] show ?thesis using t r(2) I(2) by simp
  qed
qed

lemma view_one_runs: "view (st i xs) = 1 \<Longrightarrow> running (st i xs)"
  using timer_runs[of i "[]" xs] by (simp add: init_def)

definition content :: "('i, 'i stm, unit) input \<Rightarrow> ('i \<times> 'i stm) set" where
  "content x = (case x of Shown j c \<Rightarrow> within (j, c) | _ \<Rightarrow> {})"

text \<open>An arbiter exceeds a view because its timer ran out, or because \<open>m - l + 1\<close> arbiters said statements of later views.\<close>

lemma exceeds:
  assumes "view (st i xs) \<le> v" "v < view (st i (xs @ [x]))"
  shows "(x = Tick \<and> view (st i xs) = v \<and> running (st i xs) \<and> v * \<tau> \<le> Suc (count (st i xs)))
     \<or> (\<exists>u > v. card As - l + 1 \<le> card (claims (kn i (st i xs) \<union> content x) u))"
proof -
  let ?s = "st i xs" and ?r = "raw i (st i xs) x"
  have nr: "\<not> (\<exists>r. x = Request r)" using assms by auto
  then have t: "st i (xs @ [x]) = settle i ?r" unfolding st_simps step_raw by (cases x) simp_all
  show ?thesis
  proof (cases "x = Tick \<and> view ?s = v \<and> running ?s \<and> v * \<tau> \<le> Suc (count ?s)")
    case False
    have rv: "view ?r \<le> v"
    proof (cases "x = Tick \<and> running ?s \<and> view ?s * \<tau> \<le> Suc (count ?s)")
      case True
      then have "view ?s \<noteq> v" using False by auto
      then have "Suc (view ?s) \<le> v" using assms(1) by linarith
      moreover have "?r = goto (Suc (view ?s)) ?s" using True by simp
      ultimately show ?thesis by (simp only: steps_view)
    next
      case False
      then have "view ?r = view ?s" by (cases x) auto
      then show ?thesis using assms(1) by simp
    qed
    have rk: "claims (kn i ?r) u \<subseteq> claims (kn i ?s \<union> content x) u" if u: "v < u" for u
    proof (cases "x = Tick \<and> running ?s \<and> view ?s * \<tau> \<le> Suc (count ?s)")
      case True
      then have g: "?r = goto (Suc (view ?s)) ?s" by simp
      have k2: "Suc (view ?s) \<le> v" using rv unfolding g by (simp only: steps_view)
      have k1: "kn i ?r = insert (i, New (Suc (view ?s)) (latest ?s)) (kn i ?s)" unfolding g by (auto simp: goto_def kn_def)
      note k = k1 k2
      have "claims (kn i ?r) u = claims (kn i ?s) u" unfolding k(1) using k(2) u by (intro claims_above) simp
      then show ?thesis using claims_mono[of "kn i ?s" "kn i ?s \<union> content x" u] by simp
    next
      case False
      then have "kn i ?r \<subseteq> kn i ?s \<union> content x" using nr by (cases x) (auto simp: content_def)
      then show ?thesis by (rule claims_mono)
    qed
    show ?thesis
    proof (rule enter_cases[OF raw_ok[OF inv_st], of i xs x])
      assume "enter i ?r = ?r"
      then have "view (settle i ?r) = view ?r" by (simp add: settle_def)
      then show ?thesis using rv t assms(2) by simp
    next
      fix w assume w: "enter i ?r = goto w ?r" "card As - l + 1 \<le> card (claims (kn i ?r) w)"
      then have "view (settle i ?r) = w" by (simp add: settle_def)
      then have "v < w" using t assms(2) by simp
      then have "card (claims (kn i ?r) w) \<le> card (claims (kn i ?s \<union> content x) w)" by (intro card_mono fin rk)
      then show ?thesis using w(2) \<open>v < w\<close> le_trans by blast
    qed
  qed blast
qed

text \<open>What the own statements \<open>Started\<close> and \<open>Propose\<close> contain.\<close>

definition ownok :: "'i arbiter \<Rightarrow> bool" where
  "ownok s \<longleftrightarrow> (\<forall>v W. Started v W \<in> set (own s) \<longrightarrow> (\<forall>(a, c) \<in> set W. a \<in> As \<and> v \<le> vw c) \<and> l \<le> card (fst ` set W))
     \<and> (\<forall>v oc J. Propose v oc J \<in> set (own s) \<longrightarrow> v = 1 \<or> justified v oc J)"

lemma ownok_same: "ownok s \<Longrightarrow> set (own s') = set (own s) \<Longrightarrow> ownok s'"
  by (simp add: ownok_def)

lemma ownok_say:
  assumes "ownok s" "set (own s') = insert c (set (own s))" "\<And>v W. c \<noteq> Started v W" "\<And>v oc J. c \<noteq> Propose v oc J"
  shows "ownok s'"
proof -
  have "\<And>v W. Started v W \<in> set (own s') \<Longrightarrow> Started v W \<in> set (own s)" "\<And>v oc J. Propose v oc J \<in> set (own s') \<Longrightarrow> Propose v oc J \<in> set (own s)"
    using assms(2-4) by (metis insert_iff)+
  then show ?thesis using assms(1) unfolding ownok_def by blast
qed

lemma ownok_goto: "ownok s \<Longrightarrow> ownok (goto v s)"
  by (rule ownok_say[of s _ "New v (latest s)"]) (auto simp: goto_def)

lemma ownok_settle:
  assumes i: "inv i s" "\<exists>B. \<forall>(a, c) \<in> seen s. vw c \<le> B" and o: "ownok s"
  shows "ownok (settle i s)"
proof -
  define a where "a = enter i s"
  define b where "b = start_timer i a"
  define c where "c = propose i b"
  define d where "d = prepare i c"
  have ib: "inv i b" unfolding b_def a_def by (rule inv_start[OF inv_enter[OF i]])
  have a: "ownok a" unfolding a_def by (rule enter_cases[OF i]) (use o ownok_goto in auto)
  have b: "ownok b"
  proof (rule start_timer_cases[of i a])
    fix W assume W: "start_timer i a = say (Started (view a) W) (a\<lparr>running := True, count := 0\<rparr>)"
      "\<And>x y. (x, y) \<in> set W \<Longrightarrow> x \<in> As \<and> view a \<le> vw y" "l \<le> card (fst ` set W)"
    have "set (own b) = insert (Started (view a) W) (set (own a))" by (simp add: b_def W(1))
    then show ?thesis using a W(2,3) by (auto simp: ownok_def)
  qed (use a in \<open>simp add: b_def\<close>)
  have c: "ownok c"
  proof (rule propose_cases[OF ib])
    fix oc J assume s: "propose i b = say (Propose (view b) oc J) b" "view b = 1 \<or> justified (view b) oc J"
    have "set (own c) = insert (Propose (view b) oc J) (set (own b))" by (simp add: c_def s(1))
    then show ?thesis using b s(2) by (auto simp: ownok_def)
  qed (use b in \<open>simp add: c_def\<close>)
  have d: "ownok d"
  proof (rule prepare_cases[of i c])
    fix oc assume s: "prepare i c = say (Prepare (view c) oc) c"
    show ?thesis by (rule ownok_say[OF c, of _ "Prepare (view c) oc"]) (auto simp: d_def s)
  qed (use c in \<open>simp add: d_def\<close>)
  have "ownok (accept i d)"
  proof (rule accept_cases[of i d])
    fix oc assume s: "accept i d = say (Accept (view d) oc) (d\<lparr>latest := Some (Cert (view d) oc (votes (kn i d) (view d) oc))\<rparr>)"
    show ?thesis by (rule ownok_say[OF d, of _ "Accept (view d) oc"]) (auto simp: s)
  qed (use d in simp)
  then show ?thesis unfolding settle_def d_def c_def b_def a_def .
qed

lemma ownok_st: "ownok (st i xs)"
proof (induction xs rule: rev_induct)
  case Nil then show ?case by (simp add: ownok_def init_def)
next
  case (snoc x xs)
  have "ownok (raw i (st i xs) x)" using snoc ownok_goto ownok_same by (cases x) auto
  then have "ownok (settle i (raw i (st i xs) x))" by (rule ownok_settle[OF raw_ok[OF inv_st]])
  then show ?case unfolding st_simps step_raw using snoc by (cases x) simp_all
qed

section \<open>Termination\<close>

lemma hist_pre_Suc: "hist i (pre e (Suc n)) = hist i (pre e n) @ (if fst (e n) = i then [snd (e n)] else [])"
  by (simp add: pre_Suc)

lemma hist_pre_mono: "n \<le> n' \<Longrightarrow> prefix (hist i (pre e n)) (hist i (pre e n'))"
  by (induction n' rule: dec_induct) (auto simp: hist_pre_Suc simp del: hist_simps)

lemma prefix_at:
  "prefix ys (hist i (pre e n)) \<Longrightarrow> \<exists>k \<le> n. hist i (pre e k) = ys"
proof (induction n)
  case 0 then show ?case by auto
next
  case (Suc n)
  show ?case
  proof (cases "prefix ys (hist i (pre e n))")
    case True then show ?thesis using Suc.IH le_SucI by blast
  next
    case False
    then have "ys = hist i (pre e (Suc n))" using Suc.prems unfolding hist_pre_Suc by (auto simp: prefix_snoc split: if_splits)
    then show ?thesis by blast
  qed
qed

lemma ticks_tk: "ticks i E = tk (hist i E)"
  by (simp add: ticks_def)

lemma ticks_Suc: "ticks i (pre e (Suc n)) = ticks i (pre e n) + (if e n = (i, Tick) then 1 else 0)"
  by (cases "e n") (auto simp: ticks_def hist_pre_Suc)

lemma ticks_mono: "n \<le> n' \<Longrightarrow> ticks i (pre e n) \<le> ticks i (pre e n')"
  by (induction n' rule: dec_induct) (auto simp: ticks_Suc)

text \<open>The tick of \<open>a\<close> at which its clock shows \<open>T\<close>.\<close>

lemma tick_number:
  assumes "ticks a (pre e n) \<le> T" "T \<le> ticks a (pre e x)" "e x = (a, Tick)"
  shows "\<exists>N. n \<le> N \<and> N \<le> x \<and> e N = (a, Tick) \<and> ticks a (pre e N) = T"
proof -
  let ?P = "\<lambda>N. T < ticks a (pre e (Suc N))"
  define N where "N = (LEAST N. ?P N)"
  have px: "?P x" using assms(2,3) by (simp add: ticks_Suc)
  have N: "?P N" "N \<le> x" unfolding N_def by (rule LeastI[of ?P, OF px], rule Least_le[of ?P, OF px])
  have "ticks a (pre e N) \<le> T"
  proof (cases N)
    case (Suc k)
    then have "\<not> ?P k" unfolding N_def using not_less_Least[of k ?P] by simp
    then show ?thesis using Suc by simp
  qed (simp add: ticks_def)
  then have e: "e N = (a, Tick)" "ticks a (pre e N) = T" using N(1) unfolding ticks_Suc by (auto split: if_splits)
  have "n \<le> N"
  proof (rule ccontr)
    assume "\<not> n \<le> N"
    then have "ticks a (pre e (Suc N)) \<le> ticks a (pre e n)" by (intro ticks_mono) simp
    then show False using N(1) assms(1) by simp
  qed
  then show ?thesis using N(2) e by blast
qed

lemma common_index:
  assumes "finite S" "\<And>x. x \<in> S \<Longrightarrow> \<exists>n. P x n" "\<And>x n n'. P x n \<Longrightarrow> n \<le> n' \<Longrightarrow> P x n'"
  shows "\<exists>n :: nat. \<forall>x \<in> S. P x n"
  using assms(1,2)
proof (induction rule: finite_induct)
  case (insert x S)
  obtain n where n: "\<forall>x \<in> S. P x n" using insert.IH insert.prems by blast
  obtain n' where n': "P x n'" using insert.prems by blast
  have "\<forall>y \<in> insert x S. P y (max n n')"
    using n n' assms(3)[of _ n "max n n'"] assms(3)[of x n' "max n n'"] by auto
  then show ?case by blast
qed simp

text \<open>At least \<open>l\<close> arbiters are live and safe. The others do anything: \<open>U\<close> may contain all of them.\<close>

context
  fixes U L :: "'i set" and e :: "nat \<Rightarrow> ('i, 'i stm, unit) event" and \<beta> g :: nat
  assumes exec: "execution U e" and L: "L \<subseteq> Ps \<union> As" "L \<inter> U = {}" "l \<le> card (L \<inter> As)" and lv: "live L \<beta> g e"
begin

abbreviation h :: "'i \<Rightarrow> nat \<Rightarrow> ('i, 'i stm, unit) input list" where
  "h i n \<equiv> hist i (pre e n)"

abbreviation at :: "'i \<Rightarrow> nat \<Rightarrow> 'i arbiter" where
  "at i n \<equiv> st i (h i n)"

abbreviation A :: "'i set" where
  "A \<equiv> L \<inter> As"

lemma run_at: "run U (pre e n)"
  using exec by (simp add: execution_def)

lemma A_ne: "A \<noteq> {}" and finite_A: "finite A"
  using L(3) l_pos finite_As by auto

lemma at_mono:
  assumes "n \<le> n'"
  shows "view (at i n) \<le> view (at i n')" "set (own (at i n)) \<subseteq> set (own (at i n'))" "set (h i n) \<subseteq> set (h i n')"
proof -
  obtain ys where y: "h i n' = h i n @ ys" using hist_pre_mono[OF assms, of i e] unfolding prefix_def by blast
  show "view (at i n) \<le> view (at i n')" "set (own (at i n)) \<subseteq> set (own (at i n'))" "set (h i n) \<subseteq> set (h i n')"
    unfolding y by (rule view_mono, rule own_mono, simp)
qed

lemma certified_at: "i \<in> As \<Longrightarrow> certified i (pre e n) = set (own (at i n))"
  by (simp add: said_arbiter)

lemma real_at: "\<lbrakk>i \<in> A; real U (pre e n) i c\<rbrakk> \<Longrightarrow> c \<in> set (own (at i n))"
  using L(2) by (auto simp: real_def said_arbiter)

lemma shown_known: "Shown j c \<in> set (h i n) \<Longrightarrow> within (j, c) \<subseteq> kn i (at i n)"
  unfolding kn_def seen_st shown_in_def by blast

lemma ticks_unbounded: "i \<in> L \<Longrightarrow> \<exists>n. k \<le> ticks i (pre e n)"
  using lv unfolding live_def by blast

lemma arrives:
  assumes "i \<in> L" "j \<in> L" "c \<in> certified j (pre e n)"
  shows "\<exists>n'. Shown j c \<in> set (h i n')"
proof -
  let ?m = "max n g"
  obtain n' where n': "Suc (ticks i (pre e ?m) + \<beta>) \<le> ticks i (pre e n')" using ticks_unbounded[OF assms(1)] by blast
  have "?m \<le> n'"
  proof (rule ccontr)
    assume "\<not> ?m \<le> n'"
    then have "n' \<le> ?m" by linarith
    then have "ticks i (pre e n') \<le> ticks i (pre e ?m)" by (rule ticks_mono)
    then show False using n' by simp
  qed
  then show ?thesis using lv assms n' unfolding live_def by (meson Suc_le_lessD)
qed

lemma all_arrive:
  assumes "i \<in> L" "\<And>j. j \<in> A \<Longrightarrow> f j \<in> set (own (at j n))"
  shows "\<exists>n'. \<forall>j \<in> A. Shown j (f j) \<in> set (h i n')"
proof (rule common_index[OF finite_A])
  fix j assume "j \<in> A"
  then show "\<exists>n'. Shown j (f j) \<in> set (h i n')" using arrives[OF assms(1), of j "f j" n] assms(2) certified_at by auto
qed (use at_mono(3) in blast)

lemma quorum_A: "A \<subseteq> S \<Longrightarrow> S \<subseteq> As \<Longrightarrow> l \<le> card S"
  using L(3) card_mono[of S A] finite_As by (meson finite_subset le_trans)

text \<open>(i) The live arbiters pass every view.\<close>

lemma passes: "\<exists>n. \<forall>i \<in> A. v \<le> view (at i n)"
proof (induction v)
  case (Suc v)
  then obtain n0 where n0: "\<forall>i \<in> A. v \<le> view (at i n0)" by blast
  show ?case
  proof (rule common_index[OF finite_A])
    fix i assume i: "i \<in> A"
    show "\<exists>n. Suc v \<le> view (at i n)"
    proof (rule ccontr)
      assume "\<not> ?thesis"
      then have le: "view (at i n) \<le> v" for n by (simp add: not_less_eq_eq)
      have eq: "view (at i n) = v" if "n0 \<le> n" for n using le[of n] n0 i at_mono(1)[OF that, of i] by (meson le_antisym le_trans)
      have v1: "1 \<le> v" using inv_view[OF inv_st, of i "h i n0"] eq[of n0] by simp
      have "\<exists>n1 \<ge> n0. running (at i n1)"
      proof (cases "v = 1")
        case True then show ?thesis using view_one_runs eq[of n0] by auto
      next
        case False
        have "\<exists>c. c \<in> set (own (at j n0)) \<and> v \<le> vw c" if "j \<in> A" for j
        proof -
          have "1 < view (at j n0)" using bspec[OF n0 that] v1 False by linarith
          from inv_entered[OF inv_st this] n0 that show ?thesis by fastforce
        qed
        then obtain f where f: "\<And>j. j \<in> A \<Longrightarrow> f j \<in> set (own (at j n0)) \<and> v \<le> vw (f j)" by metis
        have "\<exists>n'. \<forall>j \<in> A. Shown j (f j) \<in> set (h i n')" by (rule all_arrive) (use i f in auto)
        then obtain n' where n': "\<forall>j \<in> A. Shown j (f j) \<in> set (h i n')" ..
        let ?n = "max n0 n'"
        have "(j, f j) \<in> kn i (at i ?n)" if "j \<in> A" for j
          using n' that at_mono(3)[of n' ?n i] shown_known within_refl by (meson max.cobounded2 subset_iff)
        then have "A \<subseteq> claims (kn i (at i ?n)) v" using f unfolding claims_def by blast
        then have "l \<le> card (claims (kn i (at i ?n)) v)" by (rule quorum_A) (auto simp: claims_def)
        moreover have "view (at i ?n) = v" by (rule eq) simp
        ultimately have "running (at i ?n)" using settled_st[of i "h i ?n"] v1 False unfolding settled_def timed_def by simp
        then show ?thesis by (intro exI[of _ ?n]) simp
      qed
      then obtain n1 where n1: "n0 \<le> n1" "running (at i n1)" by blast
      obtain n2 where n2: "ticks i (pre e n1) + v * \<tau> \<le> ticks i (pre e n2)" using ticks_unbounded i by blast
      let ?n = "max n1 n2"
      obtain zs where zs: "h i ?n = h i n1 @ zs" using hist_pre_mono[of n1 ?n i e] unfolding prefix_def by auto
      have vv: "view (st i (h i n1 @ zs)) = view (at i n1)" using eq[of n1] eq[of ?n] n1(1) zs by simp
      have "running (at i ?n)" "count (at i ?n) = count (at i n1) + tk zs" using timer_runs[OF n1(2) vv] zs by simp_all
      moreover have "count (at i ?n) < v * \<tau>" using timer[of i "h i ?n"] calculation(1) eq[of ?n] n1(1) by simp
      moreover have "ticks i (pre e n2) \<le> ticks i (pre e n1) + tk zs" using ticks_mono[of n2 ?n i e] zs by (simp add: ticks_tk)
      ultimately show False using n2 by linarith
    qed
  qed (use at_mono(1) le_trans in blast)
qed simp

text \<open>A statement that a live instance has certified after stabilization is consumed before a clock shows more than \<open>\<beta>\<close> further ticks.\<close>

lemma in_time:
  assumes "i \<in> L" "j \<in> A" "c \<in> set (own (at j n))" "g \<le> n" "n \<le> N" "e N = (a, Tick)" "ticks a (pre e n) + \<beta> \<le> ticks a (pre e N)"
  shows "within (j, c) \<subseteq> kn i (at i N)"
proof -
  have "max n g = n" using assms(4) by simp
  moreover have "ticks a (pre e n) + \<beta> < ticks a (pre e (Suc N))" using assms(6,7) by (simp add: ticks_Suc)
  moreover have "j \<in> L" "c \<in> certified j (pre e n)" using assms(2,3) certified_at by auto
  ultimately have "Shown j c \<in> set (h i (Suc N))" using lv assms(1,5) unfolding live_def by (metis le_SucI)
  then have "Shown j c \<in> set (h i N)" using assms(6) by (auto simp: hist_pre_Suc split: if_splits)
  then show ?thesis by (rule shown_known)
qed

text \<open>(ii) The first live arbiter to exceed a view does so because its timer ran out.\<close>

lemma first_exit:
  assumes "\<forall>i \<in> A. view (at i 0) \<le> v"
  obtains x a where "e x = (a, Tick)" "a \<in> A" "view (at a x) = v" "running (at a x)" "v * \<tau> \<le> Suc (count (at a x))"
    "\<forall>i \<in> A. \<forall>n \<le> x. view (at i n) \<le> v"
proof -
  let ?P = "\<lambda>n. \<exists>i \<in> A. v < view (at i n)"
  define y where "y = (LEAST n. ?P n)"
  obtain n where "\<forall>i \<in> A. Suc v \<le> view (at i n)" using passes by blast
  then have "?P n" using A_ne by (auto simp: Suc_le_eq)
  then have y: "?P y" unfolding y_def by (rule LeastI)
  then obtain x where x: "y = Suc x" using assms by (cases y) auto
  have "\<not> ?P x" using x unfolding y_def using not_less_Least[of x ?P] by simp
  then have low: "\<forall>i \<in> A. \<forall>n \<le> x. view (at i n) \<le> v" using at_mono(1) by (meson le_trans not_le)
  obtain a where a: "a \<in> A" "v < view (at a (Suc x))" using y x by blast
  have "fst (e x) = a"
  proof (rule ccontr)
    assume "fst (e x) \<noteq> a"
    then have "h a (Suc x) = h a x" by (simp add: hist_pre_Suc)
    then show False using a(2) low[rule_format, OF a(1) order_refl] by simp
  qed
  then obtain z where z: "e x = (a, z)" by (cases "e x") auto
  then have hz: "h a (Suc x) = h a x @ [z]" by (simp add: hist_pre_Suc)
  have "\<not> (\<exists>u > v. card As - l + 1 \<le> card (claims (kn a (at a x) \<union> content z) u))"
  proof (intro notI, elim exE conjE)
    fix u assume u: "v < u" "card As - l + 1 \<le> card (claims (kn a (at a x) \<union> content z) u)"
    let ?C = "claims (kn a (at a x) \<union> content z) u"
    have "\<not> ?C \<subseteq> As - A"
    proof
      assume "?C \<subseteq> As - A"
      then have "card ?C \<le> card (As - A)" using finite_As by (intro card_mono) auto
      also have "\<dots> = card As - card A" using finite_A by (intro card_Diff_subset) auto
      finally show False using u(2) L(3) by linarith
    qed
    then obtain b c where b: "b \<in> A" "(b, c) \<in> kn a (at a x) \<union> content z" "u \<le> vw c" unfolding claims_def by blast
    have aA: "a \<in> As" using a(1) by simp
    have "real U (pre e x) b c"
    proof (cases "(b, c) \<in> kn a (at a x)")
      case True then show ?thesis using known_real[OF run_at aA] by blast
    next
      case False
      then have bc: "(b, c) \<in> content z" using b(2) by blast
      then obtain j d where d: "z = Shown j d" "(b, c) \<in> within (j, d)" by (cases z) (auto simp: content_def)
      have "run U (pre e x @ [(a, z)])" using run_at[of "Suc x"] by (simp add: pre_Suc z)
      then have "genuine U (pre e x) j d" by (cases rule: run.cases) (use d(1) in auto)
      then show ?thesis using d(2) unfolding genuine_def real_def by blast
    qed
    then have "c \<in> set (own (at b x))" by (rule real_at[OF b(1)])
    then have "vw c \<le> view (at b x)" using inv_own[OF inv_st] by blast
    moreover have "view (at b x) \<le> v" using low b(1) by blast
    ultimately show False using b(3) u(1) by linarith
  qed
  then have "z = Tick \<and> view (at a x) = v \<and> running (at a x) \<and> v * \<tau> \<le> Suc (count (at a x))"
    using exceeds[of a "h a x" v z] a low hz by auto
  then show ?thesis using that z a(1) low by blast
qed

text \<open>(iii) A view with a live coordinator that is reached after stabilization and whose timer runs longer than \<open>4\<beta>\<close> ends with one outcome
  accepted by all live arbiters.\<close>

lemma view_succeeds:
  assumes v: "1 < v" "coord v \<in> A" "4 * \<beta> < v * \<tau>" and late: "\<forall>i \<in> A. view (at i g) < v"
  shows "\<exists>oc n. \<forall>i \<in> A. Accept v oc \<in> set (own (at i n))"
proof -
  have "\<forall>i \<in> A. view (at i 0) \<le> v" using late at_mono(1)[of 0 g] by (meson le_trans less_imp_le zero_le)
  then obtain x a where x: "e x = (a, Tick)" and a: "a \<in> A" "view (at a x) = v" "running (at a x)" "v * \<tau> \<le> Suc (count (at a x))"
    and low: "\<forall>i \<in> A. \<forall>n \<le> x. view (at i n) \<le> v" by (rule first_exit)
  obtain ys zs W where W: "h a x = ys @ zs" "Started v W \<in> set (own (st a ys))" "tk zs = count (at a x)"
    using timer[OF a(3)] a(2) v(1) by auto
  obtain t where t: "t \<le> x" "h a t = ys" using prefix_at[of ys a e x] W(1) by auto
  have Wt: "Started v W \<in> set (own (at a t))" using W(2) t(2) by simp
  have "g \<le> t"
  proof (rule ccontr)
    assume "\<not> g \<le> t"
    then have "view (at a t) \<le> view (at a g)" by (intro at_mono(1)) simp
    moreover have "v \<le> view (at a t)" using inv_own[OF inv_st Wt] by simp
    ultimately show False using bspec[OF late a(1)] by linarith
  qed
  define T where "T = ticks a (pre e t)"
  have Tx: "T + 4 * \<beta> \<le> ticks a (pre e x)" using W(1,3) t(2) a(4) v(3) by (simp add: T_def ticks_tk)
  obtain N1 where N1: "t \<le> N1" "N1 \<le> x" "e N1 = (a, Tick)" "ticks a (pre e N1) = T + \<beta>"
    using tick_number[of a e t "T + \<beta>" x] Tx x by (auto simp: T_def)
  obtain N2 where N2: "N1 \<le> N2" "N2 \<le> x" "e N2 = (a, Tick)" "ticks a (pre e N2) = T + 2 * \<beta>"
    using tick_number[of a e N1 "T + 2 * \<beta>" x] Tx x N1(4) by auto
  obtain N3 where N3: "N2 \<le> N3" "N3 \<le> x" "e N3 = (a, Tick)" "ticks a (pre e N3) = T + 3 * \<beta>"
    using tick_number[of a e N2 "T + 3 * \<beta>" x] Tx x N2(4) by auto
  obtain N4 where N4: "N3 \<le> N4" "N4 \<le> x" "e N4 = (a, Tick)" "ticks a (pre e N4) = T + 4 * \<beta>"
    using tick_number[of a e N3 "T + 4 * \<beta>" x] Tx x N3(4) by auto
  \<comment> \<open>one delay: everybody is in \<open>v\<close>\<close>
  have in_v: "view (at i n) = v" if i: "i \<in> A" and n: "N1 \<le> n" "n \<le> x" for i n
  proof -
    have wW: "within (a, Started v W) \<subseteq> kn i (at i N1)"
      using in_time[OF _ a(1) Wt \<open>g \<le> t\<close> N1(1,3)] i N1(4) by (simp add: T_def)
    have W1: "set W \<subseteq> kn i (at i N1)"
    proof
      fix y assume "y \<in> set W"
      then have "within y \<subseteq> within (a, Started v W)" by auto
      then show "y \<in> kn i (at i N1)" using wW within_refl[of y] by blast
    qed
    have W2: "\<forall>(b, c) \<in> set W. b \<in> As \<and> v \<le> vw c" "l \<le> card (fst ` set W)" using ownok_st[of a "h a t"] Wt unfolding ownok_def by blast+
    have "fst ` set W \<subseteq> claims (kn i (at i N1)) v"
    proof
      fix b assume "b \<in> fst ` set W"
      then obtain c where "(b, c) \<in> set W" by auto
      then show "b \<in> claims (kn i (at i N1)) v" using W1 W2(1) unfolding claims_def by blast
    qed
    then have "l \<le> card (claims (kn i (at i N1)) v)" using W2(2) card_mono[OF fin(2)] le_trans by blast
    then have "card As - l + 1 \<le> card (claims (kn i (at i N1)) v)" using majority by linarith
    then have "v \<le> view (at i N1)" using settled_st[of i "h i N1"] unfolding settled_def heard_def by blast
    then show ?thesis using at_mono(1)[OF n(1), of i] low i n(2) by (meson le_antisym le_trans)
  qed
  have gN: "g \<le> N1" "g \<le> N2" "g \<le> N3" using \<open>g \<le> t\<close> N1(1) N2(1) N3(1) by auto
  \<comment> \<open>two delays: the coordinator has proposed\<close>
  let ?c = "coord v"
  have "\<exists>P. New v P \<in> set (own (at i N1))" if "i \<in> A" for i
    using inv_entered[OF inv_st, of i "h i N1"] in_v[OF that order_refl N1(2)] v(1) by simp
  then obtain P where P: "\<And>i. i \<in> A \<Longrightarrow> New v (P i) \<in> set (own (at i N1))" by metis
  have "(i, P i) \<in> reports (kn ?c (at ?c N2)) v" if i: "i \<in> A" for i
  proof -
    have "within (i, New v (P i)) \<subseteq> kn ?c (at ?c N2)" using in_time[OF _ i P[OF i] gN(1) N2(1,3)] v(2) N1(4) N2(4) by simp
    then show ?thesis using i inv_new[OF inv_st P[OF i]] unfolding reports_def by auto
  qed
  then have "A \<subseteq> fst ` reports (kn ?c (at ?c N2)) v" by force
  then have "l \<le> card (fst ` reports (kn ?c (at ?c N2)) v)" by (rule quorum_A) (auto simp: reports_def)
  then obtain oc J where J: "Propose v oc J \<in> set (own (at ?c N2))"
    using settled_st[of ?c "h ?c N2"] in_v[OF v(2) N2(1,2)] v(1) unfolding settled_def led_def by auto
  have "v = 1 \<or> justified v oc J" using ownok_st[of ?c "h ?c N2"] J unfolding ownok_def by blast
  then have just: "justified v oc J" using v(1) by simp
  \<comment> \<open>three delays: everybody has prepared it, and nobody anything else\<close>
  have only: "oc' = oc" if "i \<in> A" "Prepare v oc' \<in> set (own (at i n))" "N2 \<le> n" for i oc' n
  proof -
    have "proposed (kn i (at i n)) v oc'" using inv_prepared[OF inv_st that(2)] .
    then obtain J' where "(?c, Propose v oc' J') \<in> kn i (at i n)" unfolding proposed_def by blast
    then have "Propose v oc' J' \<in> set (own (at ?c n))" using known_real[OF run_at] that(1) real_at[OF v(2)] by blast
    moreover have "Propose v oc J \<in> set (own (at ?c n))" using J at_mono(2)[OF that(3)] by blast
    ultimately show ?thesis using inv_one_proposal[OF inv_st] by blast
  qed
  have prep: "Prepare v oc \<in> set (own (at i N3))" if i: "i \<in> A" for i
  proof -
    have "within (?c, Propose v oc J) \<subseteq> kn i (at i N3)" using in_time[OF _ v(2) J gN(2) N3(1,3)] i N2(4) N3(4) by simp
    then have "proposed (kn i (at i N3)) v oc" using just within_refl unfolding proposed_def by blast
    then obtain oc' where "Prepare v oc' \<in> set (own (at i N3))"
      using settled_st[of i "h i N3"] in_v[OF i _ N3(2)] N2(1) N3(1) unfolding settled_def voted_def by fastforce
    then show ?thesis using only[OF i _ N3(1)] by blast
  qed
  \<comment> \<open>four delays: everybody has accepted it\<close>
  have "Accept v oc \<in> set (own (at i N4))" if i: "i \<in> A" for i
  proof -
    have "(j, Prepare v oc) \<in> kn i (at i N4)" if j: "j \<in> A" for j
      using in_time[OF _ j prep[OF j] gN(3) N4(1,3)] i N3(4) N4(4) within_refl by fastforce
    then have "A \<subseteq> votes (kn i (at i N4)) v oc" by (auto simp: votes_def)
    then have "l \<le> card (votes (kn i (at i N4)) v oc)" by (rule quorum_A) (auto simp: votes_def)
    then obtain oc' where oc': "Accept v oc' \<in> set (own (at i N4))"
      using settled_st[of i "h i N4"] in_v[OF i _ N4(2)] N2(1) N3(1) N4(1) unfolding settled_def closed_def by fastforce
    let ?Q = "votes (kn i (at i N4)) v oc'"
    have q: "l \<le> card ?Q" using inv_accepted[OF inv_st oc'] .
    have "\<not> ?Q \<subseteq> As - A"
    proof
      assume "?Q \<subseteq> As - A"
      then have "card ?Q \<le> card (As - A)" using finite_As by (intro card_mono) auto
      also have "\<dots> = card As - card A" using finite_A by (intro card_Diff_subset) auto
      finally show False using q L(3) majority by linarith
    qed
    then obtain b where b: "b \<in> A" "(b, Prepare v oc') \<in> kn i (at i N4)" by (auto simp: votes_def)
    have "Prepare v oc' \<in> set (own (at b N4))" using known_real[OF run_at _ b(2)] i real_at[OF b(1)] by blast
    then have "oc' = oc" using only[OF b(1)] N3(1) N4(1) le_trans by blast
    then show ?thesis using oc' by simp
  qed
  then show ?thesis by blast
qed

lemma some_view_succeeds: "\<exists>v oc n. \<forall>i \<in> A. Accept v oc \<in> set (own (at i n))"
proof -
  obtain c where c: "c \<in> A" using A_ne by blast
  let ?B = "Suc (Suc (4 * \<beta> + (\<Sum>i \<in> A. view (at i g))))"
  obtain v where v: "?B \<le> v" "coord v = c" using rotation[of c ?B] c by blast
  have "v * 1 \<le> v * \<tau>" using tau by (intro mult_le_mono2) simp
  then have "4 * \<beta> < v * \<tau>" using v(1) by linarith
  moreover have "view (at i g) < v" if "i \<in> A" for i
    using member_le_sum[OF that, of "\<lambda>i. view (at i g)"] finite_A v(1) by simp
  moreover have "1 < v" using v(1) by simp
  ultimately show ?thesis using view_succeeds[of v] c v(2) by blast
qed

theorem live_participant_applies:
  assumes p: "p \<in> L \<inter> Ps" "engaged p (h p n)"
  shows "\<exists>n' oc. applied p (h p n') oc"
proof -
  obtain v oc m where a: "\<forall>i \<in> A. Accept v oc \<in> set (own (at i m))" using some_view_succeeds by blast
  have "\<exists>n'. \<forall>j \<in> A. Shown j (Accept v oc) \<in> set (h p n')" by (rule all_arrive) (use p a in auto)
  then obtain n' where n': "\<forall>j \<in> A. Shown j (Accept v oc) \<in> set (h p n')" ..
  let ?n = "max n n'"
  have s: "\<forall>j \<in> A. Shown j (Accept v oc) \<in> set (h p ?n)" using n' at_mono(3)[of n' ?n p] by auto
  have w: "within (j, Accept v oc) \<subseteq> shown_in (h p ?n)" if "j \<in> A" for j using s that unfolding shown_in_def by blast
  have "A \<subseteq> {a \<in> As. (a, Accept v oc) \<in> shown_in (h p ?n)}" using w within_refl by blast
  then have "l \<le> card {a \<in> As. (a, Accept v oc) \<in> shown_in (h p ?n)}" by (rule quorum_A) auto
  moreover have "lams oc \<subseteq> shown_in (h p ?n)" using w A_ne by fastforce
  moreover have "locked (h p ?n)" using p(2) at_mono(3)[of n ?n p] unfolding engaged_def locked_def by auto
  ultimately have "ready (h p ?n) oc" unfolding ready_def by blast
  then show ?thesis using ready_applied by blast
qed

end

theorem theorem_12_termination: "IT l"
  unfolding IT_def
proof (intro allI impI ballI)
  fix e L \<beta> g p n
  assume "execution {} e" "L \<subseteq> Ps \<union> As" "l \<le> card (L \<inter> As)" "live L \<beta> g e" "p \<in> L \<inter> Ps" "engaged p (hist p (pre e n))"
  then show "\<exists>n' oc. applied p (hist p (pre e n')) oc" using live_participant_applies[of "{}" e L \<beta> g p n] by simp
qed

text \<open>The last sentence of Theorem 12: the arbiters that are not live may be unsafe.\<close>

theorem theorem_12_termination_unsafe:
  assumes "execution U e" "U \<subseteq> As" "L \<subseteq> Ps \<union> As - U" "l \<le> card (L \<inter> As)" "live L \<beta> g e"
    and "p \<in> L \<inter> Ps" "engaged p (hist p (pre e n))"
  shows "\<exists>n' oc. applied p (hist p (pre e n')) oc"
  by (rule live_participant_applies[OF assms(1) _ _ assms(4,5,6,7)]) (use assms(3) in auto)

section \<open>Non-triviality\<close>

text \<open>The run without delay: requests, the locks to the first coordinator, its proposal to all, the \<open>Prepare\<close> of all to all, the \<open>Accept\<close> of
  all to every participant. Nobody ticks.\<close>

definition quiet :: "('i, 'i stm, unit) input list \<Rightarrow> bool" where
  "quiet xs \<longleftrightarrow> (\<forall>x \<in> set xs. x \<noteq> Tick) \<and> (\<forall>(a, c) \<in> shown_in xs. vw c \<le> 1)"

lemma quiet_view: "quiet xs \<Longrightarrow> view (st i xs) = 1"
proof (induction xs rule: rev_induct)
  case Nil then show ?case by (simp add: init_def)
next
  case (snoc x xs)
  let ?s = "st i xs"
  have q: "quiet xs" "x \<noteq> Tick" "\<forall>(a, c) \<in> shown_in (xs @ [x]). vw c \<le> 1" using snoc.prems by (auto simp: quiet_def)
  then have v: "view ?s = 1" using snoc.IH by blast
  show ?case
  proof (rule ccontr)
    assume n: "view (st i (xs @ [x])) \<noteq> 1"
    moreover have "1 \<le> view (st i (xs @ [x]))" by (rule inv_view[OF inv_st])
    ultimately have "1 < view (st i (xs @ [x]))" by linarith
    then obtain u where u: "1 < u" "card As - l + 1 \<le> card (claims (kn i ?s \<union> content x) u)"
      using exceeds[of i xs 1 x] v q(2) by auto
    then have "claims (kn i ?s \<union> content x) u \<noteq> {}" by auto
    then obtain a c where c: "(a, c) \<in> kn i ?s \<union> content x" "u \<le> vw c" by (auto simp: claims_def)
    have "content x \<subseteq> shown_in (xs @ [x])" by (cases x) (auto simp: content_def shown_in_def)
    then have "vw c \<le> 1" using c(1) q(3) inv_own[OF inv_st, of c i xs] v unfolding kn_def seen_st by auto
    then show False using c(2) u(1) by simp
  qed
qed

lemma quiet_propose:
  assumes "quiet xs" "Propose v oc J \<in> set (own (st i xs))" "0 < w"
  shows "v = 1 \<and> oc = Com \<and> J = []"
  using assms(1,2)
proof (induction xs rule: rev_induct)
  case Nil then show ?case by (simp add: init_def)
next
  case (snoc x xs)
  let ?s = "st i xs"
  have q: "quiet xs" "x \<noteq> Tick" using snoc.prems by (auto simp: quiet_def)
  show ?case
  proof (cases "Propose v oc J \<in> set (own ?s)")
    case True then show ?thesis using snoc.IH q by blast
  next
    case False
    then obtain j c where x: "x = Shown j c" using snoc.prems(2) q(2) by (cases x) auto
    define r where "r = raw i ?s x"
    have t: "st i (xs @ [x]) = settle i r" by (simp add: r_def x)
    have v: "view (settle i r) = 1" using quiet_view[OF snoc.prems(1), of i] unfolding t .
    have vr: "view r = view ?s" "own r = own ?s" "running r = running ?s" "count r = count ?s" by (simp_all add: r_def x)
    have ro: "inv i r" "\<exists>B. \<forall>(a, c) \<in> seen r. vw c \<le> B" using raw_ok[OF inv_st, of i xs x] unfolding r_def by blast+
    have "view r = 1" using quiet_view[OF q(1)] vr by simp
    then have run: "running r" "view (settle i r) = view r" using view_one_runs[of i xs] vr v by simp_all
    have e: "enter i r = r"
    proof (rule enter_cases[OF ro])
      fix u assume "enter i r = goto u r" "view r < u"
      then show ?thesis using run(2) by (simp add: settle_def)
    qed
    have b: "start_timer i r = r" using run(1) by (simp add: start_timer_def)
    have c0: "count r = 0"
    proof -
      have "tk xs = 0" using q(1) by (auto simp: quiet_def filter_empty_conv)
      then show ?thesis using timer_runs[of i "[]" xs] quiet_view[OF q(1), of i] vr(4) by (simp add: init_def)
    qed
    have p: "Propose v oc J \<in> set (own (propose i r))"
    proof -
      have "Propose v oc J \<in> set (own (accept i (prepare i (propose i r))))" using snoc.prems(2) unfolding t settle_def e b .
      then show ?thesis by (auto simp: accept_def prepare_def Let_def split: if_splits)
    qed
    then have "propose i r \<noteq> r" using False vr(2) by auto
    then show ?thesis using p False vr(2) c0 assms(3) \<open>view r = 1\<close> unfolding propose_def
      by (auto simp: Let_def split: if_splits)
  qed
qed

definition prompt :: "('i, 'i stm, unit) input \<Rightarrow> bool" where
  "prompt x \<longleftrightarrow> x = Request () \<or> (\<exists>j c. x = Shown j c \<and> c \<in> {Lk, Propose 1 Com [], Prepare 1 Com, Accept 1 Com})"

lemma prompt_quiet:
  assumes "\<forall>e \<in> set E. prompt (snd e)"
  shows "quiet (hist i E)"
proof -
  have x: "prompt x" if "x \<in> set (hist i E)" for x using that assms by (auto simp: set_hist)
  have "vw c \<le> 1" if c: "(a, c) \<in> shown_in (hist i E)" for a c
  proof -
    obtain j d where d: "Shown j d \<in> set (hist i E)" "(a, c) \<in> within (j, d)" using c unfolding shown_in_def by blast
    then have "d \<in> {Lk, Propose 1 Com [], Prepare 1 Com, Accept 1 Com}" using x[OF d(1)] by (auto simp: prompt_def)
    then show ?thesis using d(2) by (auto simp: lams_def)
  qed
  moreover have "x \<noteq> Tick" if "x \<in> set (hist i E)" for x using x[OF that] by (auto simp: prompt_def)
  ultimately show ?thesis unfolding quiet_def by blast
qed

context
  fixes E :: "('i, 'i stm, unit) event list"
  assumes run: "run {} E" and p: "\<forall>e \<in> set E. prompt (snd e)" and w: "0 < w"
begin

abbreviation fin_st :: "'i \<Rightarrow> 'i arbiter" where
  "fin_st i \<equiv> st i (hist i E)"

lemma known_own: "\<lbrakk>i \<in> As; (a, c) \<in> kn i (fin_st i); a \<in> As\<rbrakk> \<Longrightarrow> c \<in> set (own (fin_st a))"
  using known_real[OF run] by (fastforce simp: real_def said_arbiter)

lemma in_one: "c \<in> set (own (fin_st i)) \<Longrightarrow> vw c = 1"
  using inv_own[OF inv_st, of c i "hist i E"] quiet_view[OF prompt_quiet[OF p], of i i] by simp

lemma only_prepare: "\<lbrakk>i \<in> As; Prepare v oc \<in> set (own (fin_st i))\<rbrakk> \<Longrightarrow> oc = Com"
proof -
  assume a: "i \<in> As" "Prepare v oc \<in> set (own (fin_st i))"
  obtain J where "(coord v, Propose v oc J) \<in> kn i (fin_st i)" using inv_prepared[OF inv_st a(2)] unfolding proposed_def by blast
  then have "Propose v oc J \<in> set (own (fin_st (coord v)))" by (rule known_own[OF a(1) _ coord])
  then show ?thesis using quiet_propose[OF prompt_quiet[OF p] _ w] by blast
qed

lemma only_accept: "\<lbrakk>i \<in> As; Accept v oc \<in> set (own (fin_st i))\<rbrakk> \<Longrightarrow> oc = Com"
proof -
  assume a: "i \<in> As" "Accept v oc \<in> set (own (fin_st i))"
  have "votes (kn i (fin_st i)) v oc \<noteq> {}" using inv_accepted[OF inv_st a(2)] l_pos by auto
  then obtain b where "b \<in> As" "(b, Prepare v oc) \<in> kn i (fin_st i)" by (auto simp: votes_def)
  then show ?thesis using known_own[OF a(1)] only_prepare by blast
qed

lemma view_is_one: "view (fin_st i) = 1"
  by (rule quiet_view[OF prompt_quiet[OF p]])

end

theorem theorem_12_nontriviality:
  assumes w: "0 < w"
  shows NT
proof -
  obtain ps where ps: "set ps = Ps" using finite_list[OF finite_Ps] by blast
  obtain as where as: "set as = As" using finite_list[OF finite_As] by blast
  let ?c = "coord 1"
  define E0 :: "('i, 'i stm, unit) event list" where "E0 = map (\<lambda>p. (p, Request ())) ps"
  define E1 where "E1 = E0 @ map (\<lambda>p. (?c, Shown p Lk)) ps"
  define E2 where "E2 = E1 @ map (\<lambda>a. (a, Shown ?c (Propose 1 Com []))) as"
  define E3 where "E3 = E2 @ [(a, Shown b (Prepare 1 Com)). a \<leftarrow> as, b \<leftarrow> as]"
  define E4 where "E4 = E3 @ [(p, Shown b (Accept 1 Com)). p \<leftarrow> ps, b \<leftarrow> as]"
  have p0: "\<forall>e \<in> set E0. prompt (snd e)" by (auto simp: E0_def prompt_def)
  then have p1: "\<forall>e \<in> set E1. prompt (snd e)" by (auto simp: E1_def prompt_def)
  then have p2: "\<forall>e \<in> set E2. prompt (snd e)" by (auto simp: E2_def prompt_def)
  then have p3: "\<forall>e \<in> set E3. prompt (snd e)" by (auto simp: E3_def prompt_def)
  then have p4: "\<forall>e \<in> set E4. prompt (snd e)" by (auto simp: E4_def prompt_def)
  have r0: "run {} E0"
    using run_extend[OF run_Nil, of E0 "{}"] by (auto simp: E0_def ps)
  have lk: "genuine {} (E0 @ G) q Lk" if "q \<in> Ps" for q G
  proof -
    have "(q, Request ()) \<in> set (E0 @ G)" using that by (auto simp: E0_def ps)
    then have "locked (hist q (E0 @ G))" unfolding locked_def using set_hist by fast
    then show ?thesis using that by (simp add: genuine_def said_participant)
  qed
  have lm: "\<forall>(j, d) \<in> lams Com. d \<in> certified j (E0 @ G)" for G
    using lk[of _ G] by (auto simp: lams_def genuine_def)
  have r1: "run {} E1"
    unfolding E1_def by (rule run_extend[OF r0]) (use coord lk[of _ "[]"] ps in auto)
  have "(q, Lk) \<in> kn ?c (st ?c (hist ?c E1))" if "q \<in> Ps" for q
  proof -
    have "(?c, Shown q Lk) \<in> set E1" using that by (auto simp: E1_def ps)
    then show ?thesis unfolding kn_def seen_st shown_in_def using set_hist by fastforce
  qed
  then have "lams Com \<subseteq> kn ?c (st ?c (hist ?c E1))" by (auto simp: lams_def)
  then obtain oc J where "Propose 1 oc J \<in> set (own (st ?c (hist ?c E1)))"
    using settled_st[of ?c "hist ?c E1"] view_is_one[OF r1 p1 w, of ?c] unfolding settled_def led_def by auto
  then have pr: "Propose 1 Com [] \<in> set (own (st ?c (hist ?c E1)))" using quiet_propose[OF prompt_quiet[OF p1] _ w] by blast
  have "genuine {} E1 ?c (Propose 1 Com [])"
    using pr lm[of "map (\<lambda>p. (?c, Shown p Lk)) ps", folded E1_def] by (auto simp: genuine_def said_arbiter[OF coord])
  then have r2: "run {} E2"
    unfolding E2_def by (intro run_extend[OF r1]) (use as in auto)
  have pp: "Prepare 1 Com \<in> set (own (st a (hist a E2)))" if a: "a \<in> As" for a
  proof -
    have "(a, Shown ?c (Propose 1 Com [])) \<in> set E2" using a by (auto simp: E2_def as)
    then have "(?c, Propose 1 Com []) \<in> kn a (st a (hist a E2))"
      unfolding kn_def seen_st shown_in_def using set_hist within_refl by fast
    then have "proposed (kn a (st a (hist a E2))) 1 Com" unfolding proposed_def by blast
    then obtain oc where "Prepare 1 oc \<in> set (own (st a (hist a E2)))"
      using settled_st[of a "hist a E2"] view_is_one[OF r2 p2 w, of a] unfolding settled_def voted_def by auto
    then show ?thesis using only_prepare[OF r2 p2 w a] by blast
  qed
  obtain G2 where G2: "E2 = E0 @ G2" by (simp add: E2_def E1_def)
  have "genuine {} E2 b (Prepare 1 Com)" if "b \<in> As" for b
    using pp[OF that] lm[of G2, folded G2] that by (auto simp: genuine_def said_arbiter)
  then have r3: "run {} E3"
    unfolding E3_def by (intro run_extend[OF r2]) (use as in auto)
  have ac: "Accept 1 Com \<in> set (own (st a (hist a E3)))" if a: "a \<in> As" for a
  proof -
    have "(b, Prepare 1 Com) \<in> kn a (st a (hist a E3))" if "b \<in> As" for b
    proof -
      have "(a, Shown b (Prepare 1 Com)) \<in> set E3" using a that by (auto simp: E3_def as)
      then show ?thesis unfolding kn_def seen_st shown_in_def using set_hist within_refl by fast
    qed
    then have "votes (kn a (st a (hist a E3))) 1 Com = As" by (auto simp: votes_def)
    then have "l \<le> card (votes (kn a (st a (hist a E3))) 1 Com)" using l_le by simp
    then obtain oc where "Accept 1 oc \<in> set (own (st a (hist a E3)))"
      using settled_st[of a "hist a E3"] view_is_one[OF r3 p3 w, of a] unfolding settled_def closed_def by auto
    then show ?thesis using only_accept[OF r3 p3 w a] by blast
  qed
  obtain G3 where G3: "E3 = E0 @ G3" by (simp add: E3_def E2_def E1_def)
  have "genuine {} E3 b (Accept 1 Com)" if "b \<in> As" for b
    using ac[OF that] lm[of G3, folded G3] that by (auto simp: genuine_def said_arbiter)
  then have r4: "run {} E4"
    unfolding E4_def by (intro run_extend[OF r3]) (use as ps in auto)
  have "applied p (hist p E4) Com" if p: "p \<in> Ps" for p
  proof -
    let ?S = "shown_in (hist p E4)"
    have s: "within (b, Accept 1 Com) \<subseteq> ?S" if "b \<in> As" for b
    proof -
      have "(p, Shown b (Accept 1 Com)) \<in> set E4" using p that by (auto simp: E4_def as ps)
      then show ?thesis unfolding shown_in_def using set_hist by fast
    qed
    then have "{a \<in> As. (a, Accept 1 Com) \<in> ?S} = As" by auto
    then have "l \<le> card {a \<in> As. (a, Accept 1 Com) \<in> ?S}" using l_le by simp
    moreover have "lams Com \<subseteq> ?S" using s[OF coord[of 1]] by simp
    moreover have "locked (hist p E4)"
    proof -
      have "(p, Request ()) \<in> set E4" using p by (auto simp: E4_def E3_def E2_def E1_def E0_def ps)
      then show ?thesis unfolding locked_def using set_hist by fast
    qed
    ultimately have "ready (hist p E4) Com" unfolding ready_def by blast
    then obtain oc where oc: "applied p (hist p E4) oc" using ready_applied by blast
    obtain v where v: "l \<le> card {a \<in> As. (a, Accept v oc) \<in> ?S}" using applied_ready[OF oc] unfolding ready_def by blast
    then have "0 < card {a \<in> As. (a, Accept v oc) \<in> ?S}" using l_pos by linarith
    then have "{a \<in> As. (a, Accept v oc) \<in> ?S} \<noteq> {}" by (metis card.empty less_irrefl)
    then obtain a where a: "a \<in> As" "(a, Accept v oc) \<in> ?S" by blast
    have "Accept v oc \<in> set (own (st a (hist a E4)))" using shown_real[OF r4 a(2)] a(1) by (simp add: real_def said_arbiter)
    then have "oc = Com" using only_accept[OF r4 p4 w a(1)] by blast
    then show ?thesis using oc by simp
  qed
  then show NT unfolding NT_def using r4 by blast
qed

end

section \<open>Every point is attained\<close>

text \<open>For all finite sets of at least two participants and of arbiters and all \<open>s\<close>, \<open>l\<close> in the region of Theorem 11 there is a protocol. So the
  assumptions of both locales can be met.\<close>

theorem theorem_12_every_point:
  fixes Ps As :: "'i set"
  assumes "finite Ps" "finite As" "Ps \<inter> As = {}" "2 \<le> card Ps" "card As < 2 * l" "l \<le> card As" "2 * (card As - l) + 1 \<le> s"
  shows "\<exists>(emit :: 'i \<Rightarrow> ('i, 'i stm, unit) input list \<Rightarrow> 'i stm list) within applied engaged.
    commit_protocol Ps As emit within applied engaged \<and> commit_protocol.NT Ps As emit within applied
    \<and> commit_protocol.V Ps As emit within applied engaged s \<and> commit_protocol.AG Ps As emit within applied s
    \<and> commit_protocol.IT Ps As emit within applied engaged l"
proof -
  obtain as where as: "set as = As" using finite_list[OF assms(2)] by blast
  have ne: "as \<noteq> []" using as assms(5,6) by auto
  let ?coord = "\<lambda>v. as ! (v mod length as)"
  interpret view_protocol Ps As l 1 1 ?coord
  proof
    show "?coord v \<in> As" for v using as ne by (metis length_greater_0_conv mod_less_divisor nth_mem)
    show "\<exists>v' \<ge> v. ?coord v' = a" if "a \<in> As" for a v
    proof -
      obtain k where k: "k < length as" "as ! k = a" using \<open>a \<in> As\<close> as by (metis in_set_conv_nth)
      have "v \<le> k + length as * v" using ne by (cases "length as") auto
      moreover have "(k + length as * v) mod length as = k" using k(1) by simp
      ultimately show ?thesis using k(2) by metis
    qed
  qed (use assms in auto)
  show ?thesis
    using commit_protocol_axioms theorem_12_nontriviality theorem_12_validity theorem_12_agreement[OF assms(7)] theorem_12_termination
    by (intro exI[of _ emit] exI[of _ within] exI[of _ applied] exI[of _ engaged]) simp
qed

end
