(* Theorem 12: the protocol with views among the arbiters. The machines, agreement, validity. *)
theory View_Protocol
  imports Tradeoff
begin

section \<open>Statements\<close>

text \<open>\<open>Cert u oc S\<close> stands for the statements \<open>Prepare u oc\<close> of the members of \<open>S\<close>. Every statement for commit carries the lock
  statements of all participants (\<open>lams\<close>), so what \<open>\<Lambda>\<close> contains need not be written into the statement.\<close>

datatype (dead 'i) pcert = Cert (pview: nat) (pout: outcome) (pset: "'i set")

datatype (dead 'i) stm =
    Lk
  | New nat "'i pcert option"
  | Propose nat outcome "('i \<times> 'i pcert option) list"
  | Prepare nat outcome
  | Accept nat outcome
  | Started nat "('i \<times> 'i stm) list"

fun vw :: "'i stm \<Rightarrow> nat" where
  "vw Lk = 0" | "vw (New v P) = v" | "vw (Propose v oc J) = v" | "vw (Prepare v oc) = v" | "vw (Accept v oc) = v"
| "vw (Started v W) = v"

record 'i arbiter =
  view :: nat
  running :: bool
  count :: nat
  latest :: "'i pcert option"
  own :: "'i stm list"
  seen :: "('i \<times> 'i stm) set"

definition kn :: "'i \<Rightarrow> 'i arbiter \<Rightarrow> ('i \<times> 'i stm) set" where
  "kn i s = seen s \<union> Pair i ` set (own s)"

definition tops :: "('i \<times> 'i pcert option) list \<Rightarrow> outcome set" where
  "tops J = {pout c | a c. (a, Some c) \<in> set J \<and> (\<forall>a' c'. (a', Some c') \<in> set J \<longrightarrow> pview c' \<le> pview c)}"

section \<open>The machines\<close>

text \<open>\<open>l\<close> is the quorum, \<open>\<tau>\<close> the unit of the timers, \<open>w\<close> the ticks for which the first coordinator waits for the locks,
  and \<open>coord\<close> the rotation.\<close>

locale view_protocol =
  fixes Ps As :: "'i set" and l \<tau> w :: nat and coord :: "nat \<Rightarrow> 'i"
  assumes finite_Ps: "finite Ps" and finite_As: "finite As" and disjoint: "Ps \<inter> As = {}" and two: "2 \<le> card Ps"
    and majority: "card As < 2 * l" and l_le: "l \<le> card As" and tau: "0 < \<tau>"
    and coord: "coord v \<in> As" and rotation: "a \<in> As \<Longrightarrow> \<exists>v' \<ge> v. coord v' = a"
begin

definition lams :: "outcome \<Rightarrow> ('i \<times> 'i stm) set" where
  "lams oc = (if oc = Com then (\<lambda>p. (p, Lk)) ` Ps else {})"

fun certs :: "'i pcert option \<Rightarrow> ('i \<times> 'i stm) set" where
  "certs None = {}"
| "certs (Some c) = (\<lambda>a. (a, Prepare (pview c) (pout c))) ` pset c \<union> lams (pout c)"

function (sequential) within :: "'i \<times> 'i stm \<Rightarrow> ('i \<times> 'i stm) set" where
  "within (i, New v P) = insert (i, New v P) (certs P)"
| "within (i, Propose v oc J) = insert (i, Propose v oc J) (lams oc \<union> (\<Union>(a, P) \<in> set J. insert (a, New v P) (certs P)))"
| "within (i, Prepare v oc) = insert (i, Prepare v oc) (lams oc)"
| "within (i, Accept v oc) = insert (i, Accept v oc) (lams oc)"
| "within (i, Started v W) = insert (i, Started v W) (\<Union>x \<in> set W. within x)"
| "within (i, Lk) = {(i, Lk)}"
  by pat_completeness auto
termination
proof (relation "measure (\<lambda>x. size (snd x))")
  fix i v and W :: "('i \<times> 'i stm) list" and x assume "x \<in> set W"
  then have "size (snd x) < Suc (size_list (size_prod (\<lambda>_. 0) size) W)"
    by (induction W) (auto simp: size_prod_def split: prod.splits)
  then show "(x, i, Started v W) \<in> measure (\<lambda>x. size (snd x))" by simp
qed simp

definition cert_ok :: "nat \<Rightarrow> 'i pcert option \<Rightarrow> bool" where
  "cert_ok v P \<longleftrightarrow> (\<forall>c. P = Some c \<longrightarrow> 1 \<le> pview c \<and> pview c < v \<and> pset c \<subseteq> As \<and> l \<le> card (pset c))"

definition justified :: "nat \<Rightarrow> outcome \<Rightarrow> ('i \<times> 'i pcert option) list \<Rightarrow> bool" where
  "justified v oc J \<longleftrightarrow> (\<forall>(a, P) \<in> set J. a \<in> As \<and> cert_ok v P) \<and> l \<le> card (fst ` set J) \<and> (tops J = {} \<or> oc \<in> tops J)"

definition proposed :: "('i \<times> 'i stm) set \<Rightarrow> nat \<Rightarrow> outcome \<Rightarrow> bool" where
  "proposed K v oc \<longleftrightarrow> (\<exists>J. (coord v, Propose v oc J) \<in> K \<and> (v = 1 \<or> justified v oc J))"

definition votes :: "('i \<times> 'i stm) set \<Rightarrow> nat \<Rightarrow> outcome \<Rightarrow> 'i set" where
  "votes K v oc = {a \<in> As. (a, Prepare v oc) \<in> K}"

definition claims :: "('i \<times> 'i stm) set \<Rightarrow> nat \<Rightarrow> 'i set" where
  "claims K v = {a \<in> As. \<exists>c. (a, c) \<in> K \<and> v \<le> vw c}"

definition reports :: "('i \<times> 'i stm) set \<Rightarrow> nat \<Rightarrow> ('i \<times> 'i pcert option) set" where
  "reports K v = {(a, P). a \<in> As \<and> (a, New v P) \<in> K \<and> cert_ok v P}"

abbreviation say :: "'i stm \<Rightarrow> 'i arbiter \<Rightarrow> 'i arbiter" where
  "say c s \<equiv> s\<lparr>own := own s @ [c]\<rparr>"

definition goto :: "nat \<Rightarrow> 'i arbiter \<Rightarrow> 'i arbiter" where
  "goto v s = say (New v (latest s)) (s\<lparr>view := v, running := False, count := 0\<rparr>)"

text \<open>Rule 5, first sentence.\<close>

definition enter :: "'i \<Rightarrow> 'i arbiter \<Rightarrow> 'i arbiter" where
  "enter i s = (let U = {u. card As - l + 1 \<le> card (claims (kn i s) u)} in
     if \<exists>u \<in> U. view s < u then goto (GREATEST u. u \<in> U) s else s)"

text \<open>Rule 5, the start of the timer.\<close>

definition start_timer :: "'i \<Rightarrow> 'i arbiter \<Rightarrow> 'i arbiter" where
  "start_timer i s = (if \<not> running s \<and> l \<le> card (claims (kn i s) (view s))
     then say (Started (view s) (SOME W. set W \<subseteq> kn i s \<and> (\<forall>(a, c) \<in> set W. a \<in> As \<and> view s \<le> vw c) \<and> l \<le> card (fst ` set W)))
       (s\<lparr>running := True, count := 0\<rparr>)
     else s)"

text \<open>Rule 2.\<close>

definition propose :: "'i \<Rightarrow> 'i arbiter \<Rightarrow> 'i arbiter" where
  "propose i s = (let v = view s; K = kn i s; free = (if lams Com \<subseteq> K then Com else Fail) in
     if coord v \<noteq> i \<or> (\<exists>oc J. Propose v oc J \<in> set (own s)) then s
     else if v = 1 then (if lams Com \<subseteq> K \<or> w \<le> count s then say (Propose v free []) s else s)
     else if l \<le> card (fst ` reports K v) then
       (let J = (SOME J. set J \<subseteq> reports K v \<and> l \<le> card (fst ` set J)) in
         say (Propose v (if tops J = {} then free else SOME oc. oc \<in> tops J) J) s)
     else s)"

text \<open>Rule 3.\<close>

definition prepare :: "'i \<Rightarrow> 'i arbiter \<Rightarrow> 'i arbiter" where
  "prepare i s = (if (\<exists>oc. proposed (kn i s) (view s) oc) \<and> (\<forall>oc. Prepare (view s) oc \<notin> set (own s))
     then say (Prepare (view s) (SOME oc. proposed (kn i s) (view s) oc)) s else s)"

text \<open>Rule 4.\<close>

definition accept :: "'i \<Rightarrow> 'i arbiter \<Rightarrow> 'i arbiter" where
  "accept i s = (if (\<exists>oc. l \<le> card (votes (kn i s) (view s) oc)) \<and> (\<forall>oc. Accept (view s) oc \<notin> set (own s))
     then (let oc = (SOME oc. l \<le> card (votes (kn i s) (view s) oc)) in
       say (Accept (view s) oc) (s\<lparr>latest := Some (Cert (view s) oc (votes (kn i s) (view s) oc))\<rparr>))
     else s)"

definition settle :: "'i \<Rightarrow> 'i arbiter \<Rightarrow> 'i arbiter" where
  "settle i s = accept i (prepare i (propose i (start_timer i (enter i s))))"

fun step :: "'i \<Rightarrow> 'i arbiter \<Rightarrow> ('i, 'i stm, unit) input \<Rightarrow> 'i arbiter" where
  "step i s (Request r) = s"
| "step i s (Shown j c) = settle i (s\<lparr>seen := seen s \<union> within (j, c)\<rparr>)"
| "step i s Tick = settle i (if running s then if view s * \<tau> \<le> Suc (count s) then goto (Suc (view s)) s
       else s\<lparr>count := Suc (count s)\<rparr> else s)"

definition init :: "'i arbiter" where
  "init = \<lparr>view = 1, running = True, count = 0, latest = None, own = [], seen = {}\<rparr>"

definition st :: "'i \<Rightarrow> ('i, 'i stm, unit) input list \<Rightarrow> 'i arbiter" where
  "st i xs = foldl (step i) init xs"

lemma st_simps [simp]: "st i [] = init" "st i (xs @ [x]) = step i (st i xs) x"
  by (simp_all add: st_def)

text \<open>A participant locks on the first request of its owner, and applies on \<open>l\<close> statements \<open>Accept v oc\<close> for one \<open>v\<close>.\<close>

definition shown_in :: "('i, 'i stm, unit) input list \<Rightarrow> ('i \<times> 'i stm) set" where
  "shown_in xs = {x. \<exists>j c. Shown j c \<in> set xs \<and> x \<in> within (j, c)}"

definition locked :: "('i, 'i stm, unit) input list \<Rightarrow> bool" where
  "locked xs \<longleftrightarrow> (\<exists>r. Request r \<in> set xs)"

definition ready :: "('i, 'i stm, unit) input list \<Rightarrow> outcome \<Rightarrow> bool" where
  "ready xs oc \<longleftrightarrow> locked xs \<and> lams oc \<subseteq> shown_in xs \<and> (\<exists>v. l \<le> card {a \<in> As. (a, Accept v oc) \<in> shown_in xs})"

definition emit :: "'i \<Rightarrow> ('i, 'i stm, unit) input list \<Rightarrow> 'i stm list" where
  "emit i xs = (if i \<in> Ps then (if locked xs \<and> \<not> locked (butlast xs) then [Lk] else [])
     else if i \<in> As then drop (length (own (st i (butlast xs)))) (own (st i xs)) else [])"

definition applied :: "'i \<Rightarrow> ('i, 'i stm, unit) input list \<Rightarrow> outcome \<Rightarrow> bool" where
  "applied i xs oc \<longleftrightarrow> (\<exists>n \<le> length xs. (\<exists>oc. ready (take n xs) oc) \<and> (\<forall>k < n. \<forall>oc. \<not> ready (take k xs) oc)
     \<and> oc = (SOME oc. ready (take n xs) oc))"

definition engaged :: "'i \<Rightarrow> ('i, 'i stm, unit) input list \<Rightarrow> bool" where
  "engaged i xs \<longleftrightarrow> locked xs"

section \<open>Contents of statements\<close>

lemma certs_within: "x \<in> certs P \<Longrightarrow> within x \<subseteq> certs P"
  by (cases P) (auto simp: lams_def split: if_splits)

lemma lams_within: "x \<in> lams oc \<Longrightarrow> within x = {x}"
  by (auto simp: lams_def split: if_splits)

lemma within_refl: "x \<in> within x"
  by (cases x rule: within.cases) auto

lemma within_trans: "y \<in> within x \<Longrightarrow> within y \<subseteq> within x"
proof (induction x arbitrary: y rule: within.induct)
  case (2 i v oc J)
  then consider "y = (i, Propose v oc J)" | "y \<in> lams oc" | a P where "(a, P) \<in> set J" "y = (a, New v P) \<or> y \<in> certs P" by auto
  then show ?case
  proof cases
    case 2 then show ?thesis using lams_within by auto
  next
    case 3 then show ?thesis using certs_within by fastforce
  qed simp
qed (use certs_within lams_within in \<open>auto; blast\<close>)+

lemma lams_bound: "(a, c) \<in> lams oc \<Longrightarrow> vw c = 0"
  by (auto simp: lams_def split: if_splits)

lemma certs_bound: "(a, c) \<in> certs P \<Longrightarrow> vw c \<le> (case P of None \<Rightarrow> 0 | Some d \<Rightarrow> pview d)"
  by (cases P) (auto dest: lams_bound)

lemma within_bound: "\<exists>B. \<forall>(a, c) \<in> within x. vw c \<le> B"
proof (induction x rule: within.induct)
  case (1 i v P)
  show ?case by (rule exI[of _ "v + (case P of None \<Rightarrow> 0 | Some c \<Rightarrow> pview c)"]) (auto dest: lams_bound split: option.splits)
next
  case (2 i v oc J)
  let ?f = "\<lambda>x :: 'i \<times> 'i pcert option. case snd x of None \<Rightarrow> 0 | Some d \<Rightarrow> pview d"
  have m: "?f x \<le> sum_list (map ?f J)" if "x \<in> set J" for x
    using that by (induction J) auto
  have "vw c \<le> v + sum_list (map ?f J)" if "(a, c) \<in> within (i, Propose v oc J)" for a c
  proof -
    consider "vw c = v" | "vw c = 0" | b P where "(b, P) \<in> set J" "(a, c) \<in> certs P"
      using \<open>(a, c) \<in> _\<close> lams_bound by fastforce
    then show ?thesis
    proof cases
      case 3 then show ?thesis using m[OF 3(1)] certs_bound[OF 3(2)] by simp
    qed simp_all
  qed
  then show ?case by blast
next
  case (5 i v W)
  then obtain B where B: "\<And>x. x \<in> set W \<Longrightarrow> \<forall>(a, c) \<in> within x. vw c \<le> B x" by metis
  have "x \<in> set W \<Longrightarrow> B x \<le> sum_list (map B W)" for x by (rule member_le_sum_list) auto
  then show ?case using B by (intro exI[of _ "v + sum_list (map B W)"]) (fastforce intro: trans_le_add2 le_trans)
qed (auto dest: lams_bound intro!: exI)

section \<open>What an arbiter maintains\<close>

lemma kn_say [simp]: "kn i (say c s) = insert (i, c) (kn i s)"
  by (auto simp: kn_def)

lemma kn_upd [simp]:
  "kn i (s\<lparr>view := v\<rparr>) = kn i s" "kn i (s\<lparr>running := b\<rparr>) = kn i s" "kn i (s\<lparr>count := n\<rparr>) = kn i s"
  "kn i (s\<lparr>latest := P\<rparr>) = kn i s" "kn i (s\<lparr>seen := seen s \<union> X\<rparr>) = kn i s \<union> X"
  by (auto simp: kn_def)

lemma proposed_mono: "proposed K v oc \<Longrightarrow> K \<subseteq> K' \<Longrightarrow> proposed K' v oc"
  unfolding proposed_def by blast

lemma votes_mono: "K \<subseteq> K' \<Longrightarrow> votes K v oc \<subseteq> votes K' v oc"
  by (auto simp: votes_def)

lemma claims_mono: "K \<subseteq> K' \<Longrightarrow> claims K v \<subseteq> claims K' v"
  by (auto simp: claims_def)

lemma fin [simp]: "finite (votes K v oc)" "finite (claims K v)" "finite (fst ` reports K v)"
  using finite_As by (auto simp: votes_def claims_def reports_def intro: finite_subset[OF _ finite_As])

lemma enough_votes: "l \<le> card (votes K v oc) \<Longrightarrow> K \<subseteq> K' \<Longrightarrow> l \<le> card (votes K' v oc)"
  by (meson card_mono fin(1) le_trans votes_mono)

definition inv :: "'i \<Rightarrow> 'i arbiter \<Rightarrow> bool" where
  "inv i s \<longleftrightarrow> 1 \<le> view s
     \<and> (\<forall>c \<in> set (own s). 1 \<le> vw c \<and> vw c \<le> view s \<and> within (i, c) \<subseteq> kn i s)
     \<and> (\<forall>x \<in> seen s. within x \<subseteq> seen s)
     \<and> (1 < view s \<longrightarrow> (\<exists>P. New (view s) P \<in> set (own s)))
     \<and> (\<forall>v oc oc'. Prepare v oc \<in> set (own s) \<longrightarrow> Prepare v oc' \<in> set (own s) \<longrightarrow> oc = oc')
     \<and> (\<forall>v oc oc' J J'. Propose v oc J \<in> set (own s) \<longrightarrow> Propose v oc' J' \<in> set (own s) \<longrightarrow> oc = oc' \<and> J = J')
     \<and> (\<forall>v oc. Prepare v oc \<in> set (own s) \<longrightarrow> proposed (kn i s) v oc)
     \<and> (\<forall>v oc. Accept v oc \<in> set (own s) \<longrightarrow> l \<le> card (votes (kn i s) v oc))
     \<and> cert_ok (Suc (view s)) (latest s) \<and> certs (latest s) \<subseteq> kn i s
     \<and> (\<forall>v oc. Accept v oc \<in> set (own s) \<longrightarrow> (\<exists>c. latest s = Some c \<and> v \<le> pview c))
     \<and> (\<forall>v P. New v P \<in> set (own s) \<longrightarrow> cert_ok v P
          \<and> (\<forall>u oc. Accept u oc \<in> set (own s) \<longrightarrow> u < v \<longrightarrow> (\<exists>c. P = Some c \<and> u \<le> pview c)))"

lemma inv_init: "inv i init"
  by (simp add: inv_def init_def cert_ok_def)

lemma inv_view: "inv i s \<Longrightarrow> 1 \<le> view s" by (simp add: inv_def)

lemma inv_own: "inv i s \<Longrightarrow> c \<in> set (own s) \<Longrightarrow> 1 \<le> vw c \<and> vw c \<le> view s \<and> within (i, c) \<subseteq> kn i s"
  by (auto simp: inv_def)

lemma inv_entered: "inv i s \<Longrightarrow> 1 < view s \<Longrightarrow> \<exists>P. New (view s) P \<in> set (own s)"
  by (auto simp: inv_def)

lemma inv_one_prepare: "inv i s \<Longrightarrow> Prepare v oc \<in> set (own s) \<Longrightarrow> Prepare v oc' \<in> set (own s) \<Longrightarrow> oc = oc'"
  by (auto simp: inv_def)

lemma inv_one_proposal: "inv i s \<Longrightarrow> Propose v oc J \<in> set (own s) \<Longrightarrow> Propose v oc' J' \<in> set (own s) \<Longrightarrow> oc = oc' \<and> J = J'"
  by (auto simp: inv_def)

lemma inv_prepared: "inv i s \<Longrightarrow> Prepare v oc \<in> set (own s) \<Longrightarrow> proposed (kn i s) v oc"
  by (auto simp: inv_def)

lemma inv_accepted: "inv i s \<Longrightarrow> Accept v oc \<in> set (own s) \<Longrightarrow> l \<le> card (votes (kn i s) v oc)"
  by (auto simp: inv_def)

lemma inv_news: "inv i s \<Longrightarrow> \<forall>v P. New v P \<in> set (own s) \<longrightarrow> cert_ok v P
          \<and> (\<forall>u oc. Accept u oc \<in> set (own s) \<longrightarrow> u < v \<longrightarrow> (\<exists>c. P = Some c \<and> u \<le> pview c))"
  by (simp add: inv_def)

lemma inv_new: "inv i s \<Longrightarrow> New v P \<in> set (own s) \<Longrightarrow> cert_ok v P"
  using inv_news by blast

lemma inv_reported: "inv i s \<Longrightarrow> New v P \<in> set (own s) \<Longrightarrow> Accept u oc \<in> set (own s) \<Longrightarrow> u < v \<Longrightarrow> \<exists>c. P = Some c \<and> u \<le> pview c"
  using inv_news by blast

lemma inv_closed: "inv i s \<Longrightarrow> x \<in> kn i s \<Longrightarrow> within x \<subseteq> kn i s"
proof -
  assume a: "inv i s" "x \<in> kn i s"
  then have "\<forall>x \<in> seen s. within x \<subseteq> seen s" by (simp add: inv_def)
  moreover have "seen s \<subseteq> kn i s" by (auto simp: kn_def)
  moreover have "x \<in> seen s \<or> (\<exists>c \<in> set (own s). x = (i, c))" using a(2) by (auto simp: kn_def)
  ultimately show ?thesis using inv_own[OF a(1)] by blast
qed

lemma inv_upd [simp]: "inv i (s\<lparr>running := b\<rparr>) = inv i s" "inv i (s\<lparr>count := n\<rparr>) = inv i s"
  by (simp_all add: inv_def)

lemma inv_seen:
  assumes "inv i s"
  shows "inv i (s\<lparr>seen := seen s \<union> within x\<rparr>)"
proof -
  have K: "kn i s \<subseteq> kn i s \<union> within x" by blast
  have p: "\<And>v oc. proposed (kn i s) v oc \<Longrightarrow> proposed (kn i s \<union> within x) v oc" by (rule proposed_mono[OF _ K])
  have q: "\<And>v oc. l \<le> card (votes (kn i s) v oc) \<Longrightarrow> l \<le> card (votes (kn i s \<union> within x) v oc)" by (rule enough_votes[OF _ K])
  have w: "\<forall>y \<in> within x. within y \<subseteq> within x" using within_trans by blast
  note I = assms[unfolded inv_def]
  show ?thesis unfolding inv_def kn_upd
    apply (intro conjI)
    subgoal using I by simp
    subgoal using I by auto
    subgoal using I w by auto
    subgoal using I by simp
    subgoal using I by simp
    subgoal using I by simp
    subgoal using I p by simp
    subgoal using I q by simp
    subgoal using I by simp
    subgoal using I by auto
    subgoal using I by simp
    subgoal using inv_news[OF assms] by simp
    done
qed

lemma inv_say:
  assumes "inv i s" "vw c = view s" "within (i, c) \<subseteq> insert (i, c) (kn i s)"
    and "\<And>v P. c \<noteq> New v P" "\<And>v oc. c \<noteq> Accept v oc"
    and "\<And>v oc. c = Prepare v oc \<Longrightarrow> proposed (kn i s) v oc \<and> (\<forall>oc. Prepare v oc \<notin> set (own s))"
    and "\<And>v oc J. c = Propose v oc J \<Longrightarrow> \<forall>oc J. Propose v oc J \<notin> set (own s)"
  shows "inv i (say c s)"
proof -
  have K: "kn i s \<subseteq> insert (i, c) (kn i s)" by blast
  have p: "\<And>v oc. proposed (kn i s) v oc \<Longrightarrow> proposed (insert (i, c) (kn i s)) v oc" by (rule proposed_mono[OF _ K])
  have q: "\<And>v oc. l \<le> card (votes (kn i s) v oc) \<Longrightarrow> l \<le> card (votes (insert (i, c) (kn i s)) v oc)" by (rule enough_votes[OF _ K])
  note I = assms(1)[unfolded inv_def]
  show ?thesis unfolding inv_def kn_say
    apply (intro conjI)
    subgoal using I by simp
    subgoal using I assms(2,3) by auto
    subgoal using I by simp
    subgoal using I by auto
    subgoal using I assms(6) by auto
    subgoal using I assms(7) by auto
    subgoal using I assms(6) p by auto
    subgoal using I assms(5) q by auto
    subgoal using I by simp
    subgoal using I by auto
    subgoal using I assms(5) by auto
    subgoal
    proof -
      have "\<And>v P. New v P \<in> set (own (say c s)) \<Longrightarrow> New v P \<in> set (own s)"
        "\<And>v oc. Accept v oc \<in> set (own (say c s)) \<Longrightarrow> Accept v oc \<in> set (own s)" using assms(4,5) by auto
      then show ?thesis using inv_news[OF assms(1)] by blast
    qed
    done
qed

lemma inv_goto:
  assumes "inv i s" "view s < v"
  shows "inv i (goto v s)"
proof -
  let ?c = "New v (latest s)"
  have K: "kn i s \<subseteq> insert (i, ?c) (kn i s)" by blast
  have p: "\<And>u oc. proposed (kn i s) u oc \<Longrightarrow> proposed (insert (i, ?c) (kn i s)) u oc" by (rule proposed_mono[OF _ K])
  have q: "\<And>u oc. l \<le> card (votes (kn i s) u oc) \<Longrightarrow> l \<le> card (votes (insert (i, ?c) (kn i s)) u oc)" by (rule enough_votes[OF _ K])
  note I = assms(1)[unfolded inv_def]
  have kn: "kn i (goto v s) = insert (i, ?c) (kn i s)" by (auto simp: goto_def kn_def)
  show ?thesis unfolding inv_def kn
    unfolding goto_def
    apply (intro conjI)
    subgoal using I assms(2) by simp
    subgoal
    proof -
      have "1 \<le> vw c \<and> vw c \<le> v \<and> within (i, c) \<subseteq> insert (i, ?c) (kn i s)" if "c \<in> set (own s)" for c
        using inv_own[OF assms(1) that] assms(2) by auto
      moreover have "1 \<le> v" "certs (latest s) \<subseteq> kn i s" using I assms(2) by simp_all
      ultimately show ?thesis by auto
    qed
    subgoal using I by simp
    subgoal by (intro impI exI[of _ "latest s"]) simp
    subgoal using I by auto
    subgoal using I by auto
    subgoal using I p by auto
    subgoal using I q by auto
    subgoal using I assms(2) by (auto simp: cert_ok_def)
    subgoal using I by auto
    subgoal using I by auto
    subgoal
    proof -
      have c: "cert_ok v (latest s)" using I assms(2) by (auto simp: cert_ok_def)
      have "\<And>u oc. Accept u oc \<in> set (own s) \<Longrightarrow> \<exists>c. latest s = Some c \<and> u \<le> pview c" using I by blast
      then show ?thesis using inv_news[OF assms(1)] c by auto
    qed
    done
qed

lemma bounded_claims:
  assumes "inv i s" "\<exists>B. \<forall>(a, c) \<in> seen s. vw c \<le> B"
  shows "\<exists>B. \<forall>u. claims (kn i s) u \<noteq> {} \<longrightarrow> u \<le> B"
proof -
  obtain B where B: "\<forall>(a, c) \<in> seen s. vw c \<le> B" using assms(2) by blast
  have "\<forall>c \<in> set (own s). vw c \<le> view s" using assms(1) by (simp add: inv_def)
  then have "\<forall>(a, c) \<in> kn i s. vw c \<le> max B (view s)" using B by (fastforce simp: kn_def)
  then show ?thesis unfolding claims_def by (intro exI[of _ "max B (view s)"]) fastforce
qed

text \<open>What \<open>enter\<close> does.\<close>

lemma enter_cases:
  assumes "inv i s" "\<exists>B. \<forall>(a, c) \<in> seen s. vw c \<le> B"
  obtains (stay) "enter i s = s" "\<And>u. card As - l + 1 \<le> card (claims (kn i s) u) \<Longrightarrow> u \<le> view s"
  | (go) v where "enter i s = goto v s" "view s < v" "card As - l + 1 \<le> card (claims (kn i s) v)"
      "\<And>u. card As - l + 1 \<le> card (claims (kn i s) u) \<Longrightarrow> u \<le> v"
proof (cases "\<exists>u. card As - l + 1 \<le> card (claims (kn i s) u) \<and> view s < u")
  case False
  then show ?thesis by (intro stay) (auto simp: enter_def Let_def not_less)
next
  case True
  let ?P = "\<lambda>u. u \<in> {u. card As - l + 1 \<le> card (claims (kn i s) u)}"
  from True obtain u where u: "?P u" "view s < u" by blast
  obtain B where "\<And>u. claims (kn i s) u \<noteq> {} \<Longrightarrow> u \<le> B" using bounded_claims[OF assms] by blast
  then have B: "u \<le> B" if "?P u" for u using that by (cases "claims (kn i s) u = {}") auto
  have g: "?P (GREATEST u. ?P u)" by (rule GreatestI_nat[of ?P, OF u(1) B])
  have le: "\<And>u. ?P u \<Longrightarrow> u \<le> (GREATEST u. ?P u)" by (rule Greatest_le_nat[of ?P, OF _ B])
  show ?thesis
  proof (rule go)
    show "enter i s = goto (GREATEST u. ?P u) s" using u by (auto simp: enter_def Let_def)
    show "view s < (GREATEST u. ?P u)" using le[OF u(1)] u(2) by linarith
  qed (use g le in auto)
qed

lemma pick_list:
  assumes "finite (fst ` X)" "l \<le> card (fst ` X)"
  shows "\<exists>J. set J \<subseteq> X \<and> l \<le> card (fst ` set J)"
proof -
  from assms(1) obtain Y where Y: "Y \<subseteq> X" "finite Y" "fst ` Y = fst ` X" by (metis finite_subset_image subset_refl)
  from Y(2) obtain J where "set J = Y" using finite_list by blast
  then show ?thesis using Y assms(2) by metis
qed

lemma start_timer_cases:
  obtains (stay) "start_timer i s = s" "running s \<or> \<not> l \<le> card (claims (kn i s) (view s))"
  | (start) W where "start_timer i s = say (Started (view s) W) (s\<lparr>running := True, count := 0\<rparr>)" "\<not> running s"
      "set W \<subseteq> kn i s" "\<And>a c. (a, c) \<in> set W \<Longrightarrow> a \<in> As \<and> view s \<le> vw c" "l \<le> card (fst ` set W)"
proof (cases "\<not> running s \<and> l \<le> card (claims (kn i s) (view s))")
  case False
  then show ?thesis by (intro stay) (auto simp: start_timer_def)
next
  case True
  let ?X = "{(a, c) \<in> kn i s. a \<in> As \<and> view s \<le> vw c}"
  let ?Q = "\<lambda>W. set W \<subseteq> kn i s \<and> (\<forall>(a, c) \<in> set W. a \<in> As \<and> view s \<le> vw c) \<and> l \<le> card (fst ` set W)"
  have X: "fst ` ?X = claims (kn i s) (view s)" by (force simp: claims_def)
  have "\<exists>W. set W \<subseteq> ?X \<and> l \<le> card (fst ` set W)" by (rule pick_list) (use True X in auto)
  then have "\<exists>W. ?Q W" by blast
  then have "?Q (SOME W. ?Q W)" by (rule someI_ex)
  then show ?thesis using True by (intro start[of "SOME W. ?Q W"]) (auto simp: start_timer_def)
qed

lemma tops_nonempty:
  assumes "(a, Some c) \<in> set J"
  shows "\<exists>a' c'. (a', Some c') \<in> set J \<and> (\<forall>a'' c''. (a'', Some c'') \<in> set J \<longrightarrow> pview c'' \<le> pview c')"
proof -
  let ?S = "{pview c | a c. (a, Some c) \<in> set J}"
  have "?S \<subseteq> (\<lambda>(a, P). case P of None \<Rightarrow> 0 | Some c \<Rightarrow> pview c) ` set J" by force
  then have f: "finite ?S" by (rule finite_subset) simp
  then have "Max ?S \<in> ?S" using assms by (intro Max_in) auto
  moreover have "\<And>x. x \<in> ?S \<Longrightarrow> x \<le> Max ?S" using f by simp
  ultimately show ?thesis by fastforce
qed

lemma tops_ne: "(a, Some c) \<in> set J \<Longrightarrow> tops J \<noteq> {}"
proof -
  assume "(a, Some c) \<in> set J"
  from tops_nonempty[OF this] obtain a' c'
    where "(a', Some c') \<in> set J \<and> (\<forall>a'' c''. (a'', Some c'') \<in> set J \<longrightarrow> pview c'' \<le> pview c')" by (elim exE)
  then have "pout c' \<in> tops J" unfolding tops_def mem_Collect_eq by (intro exI[of _ a'] exI[of _ c']) simp
  then show ?thesis by blast
qed

lemma propose_cases:
  assumes "inv i s"
  obtains (stay) "propose i s = s"
      "coord (view s) \<noteq> i \<or> (\<exists>oc J. Propose (view s) oc J \<in> set (own s))
        \<or> (if view s = 1 then \<not> lams Com \<subseteq> kn i s else \<not> l \<le> card (fst ` reports (kn i s) (view s)))"
  | (say) oc J where "propose i s = say (Propose (view s) oc J) s" "coord (view s) = i" "\<And>oc J. Propose (view s) oc J \<notin> set (own s)"
      "lams oc \<subseteq> kn i s" "set J \<subseteq> reports (kn i s) (view s)" "view s = 1 \<or> justified (view s) oc J"
      "lams Com \<subseteq> kn i s \<and> view s = 1 \<longrightarrow> oc = Com"
proof -
  let ?K = "kn i s" and ?v = "view s"
  let ?free = "if lams Com \<subseteq> ?K then Com else Fail"
  let ?J = "SOME J. set J \<subseteq> reports ?K ?v \<and> l \<le> card (fst ` set J)"
  have free: "lams ?free \<subseteq> ?K" by (simp add: lams_def)
  consider (a) "coord ?v \<noteq> i \<or> (\<exists>oc J. Propose ?v oc J \<in> set (own s))"
    | (b) "coord ?v = i" "\<forall>oc J. Propose ?v oc J \<notin> set (own s)" "?v = 1" "lams Com \<subseteq> ?K \<or> w \<le> count s"
    | (c) "?v = 1" "\<not> (lams Com \<subseteq> ?K \<or> w \<le> count s)"
    | (d) "coord ?v = i" "\<forall>oc J. Propose ?v oc J \<notin> set (own s)" "?v \<noteq> 1" "l \<le> card (fst ` reports ?K ?v)"
    | (e) "?v \<noteq> 1" "\<not> l \<le> card (fst ` reports ?K ?v)" by blast
  then show ?thesis
  proof cases
    case a then show ?thesis by (intro stay) (auto simp: propose_def Let_def)
  next
    case b then show ?thesis using free by (intro say[of ?free "[]"]) (auto simp: propose_def Let_def)
  next
    case c then show ?thesis by (intro stay) (auto simp: propose_def Let_def)
  next
    case d
    have "\<exists>J. set J \<subseteq> reports ?K ?v \<and> l \<le> card (fst ` set J)" by (rule pick_list) (use d in auto)
    then have J: "set ?J \<subseteq> reports ?K ?v \<and> l \<le> card (fst ` set ?J)" by (rule someI_ex)
    let ?oc = "if tops ?J = {} then ?free else SOME oc. oc \<in> tops ?J"
    have t: "tops ?J \<noteq> {} \<Longrightarrow> ?oc \<in> tops ?J" by (simp add: some_in_eq)
    have "lams ?oc \<subseteq> ?K"
    proof (cases "tops ?J = {}")
      case False
      from t[OF False] obtain a c where c: "(a, Some c) \<in> set ?J" "?oc = pout c" unfolding tops_def by blast
      then have "(a, New ?v (Some c)) \<in> ?K" using J by (auto simp: reports_def)
      from inv_closed[OF assms this] show ?thesis unfolding c(2) by simp
    qed (simp add: free)
    then show ?thesis using d J t
      by (intro say[of ?oc ?J]) (auto simp: propose_def Let_def justified_def reports_def)
  next
    case e then show ?thesis by (intro stay) (auto simp: propose_def Let_def)
  qed
qed

lemma prepare_cases:
  obtains (stay) "prepare i s = s" "(\<exists>oc. Prepare (view s) oc \<in> set (own s)) \<or> (\<forall>oc. \<not> proposed (kn i s) (view s) oc)"
  | (say) oc where "prepare i s = say (Prepare (view s) oc) s" "proposed (kn i s) (view s) oc" "\<And>oc. Prepare (view s) oc \<notin> set (own s)"
proof (cases "(\<exists>oc. proposed (kn i s) (view s) oc) \<and> (\<forall>oc. Prepare (view s) oc \<notin> set (own s))")
  case True
  then show ?thesis using someI_ex[of "proposed (kn i s) (view s)"]
    by (intro say[of "SOME oc. proposed (kn i s) (view s) oc"]) (auto simp: prepare_def)
qed (auto simp: prepare_def intro: stay)

lemma accept_cases:
  obtains (stay) "accept i s = s" "(\<exists>oc. Accept (view s) oc \<in> set (own s)) \<or> (\<forall>oc. \<not> l \<le> card (votes (kn i s) (view s) oc))"
  | (say) oc where "accept i s = say (Accept (view s) oc) (s\<lparr>latest := Some (Cert (view s) oc (votes (kn i s) (view s) oc))\<rparr>)"
      "l \<le> card (votes (kn i s) (view s) oc)" "\<And>oc. Accept (view s) oc \<notin> set (own s)"
proof (cases "(\<exists>oc. l \<le> card (votes (kn i s) (view s) oc)) \<and> (\<forall>oc. Accept (view s) oc \<notin> set (own s))")
  case True
  then show ?thesis using someI_ex[of "\<lambda>oc. l \<le> card (votes (kn i s) (view s) oc)"]
    by (intro say[of "SOME oc. l \<le> card (votes (kn i s) (view s) oc)"]) (auto simp: accept_def Let_def)
qed (auto simp: accept_def intro: stay)

lemma l_pos: "0 < l"
  using majority by simp

lemma inv_enter: "\<lbrakk>inv i s; \<exists>B. \<forall>(a, c) \<in> seen s. vw c \<le> B\<rbrakk> \<Longrightarrow> inv i (enter i s)"
  by (cases rule: enter_cases[of i s]) (auto intro: inv_goto)

lemma inv_start: "inv i s \<Longrightarrow> inv i (start_timer i s)"
proof (cases rule: start_timer_cases[of i s])
  case (start W)
  assume a: "inv i s"
  then have "\<And>x. x \<in> set W \<Longrightarrow> within x \<subseteq> kn i s" using start(3) inv_closed by blast
  then show ?thesis unfolding start(1) using a by (intro inv_say) auto
qed simp

lemma inv_propose:
  assumes a: "inv i s"
  shows "inv i (propose i s)"
  using a
proof (cases rule: propose_cases)
  case (say oc J)
  have "insert (a, New (view s) P) (certs P) \<subseteq> kn i s" if "(a, P) \<in> set J" for a P
    using say(5) that inv_closed[OF a, of "(a, New (view s) P)"] by (auto simp: reports_def)
  then have "within (i, Propose (view s) oc J) \<subseteq> insert (i, Propose (view s) oc J) (kn i s)" using say(4) by fastforce
  then show ?thesis unfolding say(1) using a say(3) by (intro inv_say) auto
qed (simp_all add: a)

lemma proposed_lams: "inv i s \<Longrightarrow> proposed (kn i s) v oc \<Longrightarrow> lams oc \<subseteq> kn i s"
  unfolding proposed_def using inv_closed by fastforce

lemma inv_prepare: "inv i s \<Longrightarrow> inv i (prepare i s)"
proof (cases rule: prepare_cases[of i s])
  case (say oc)
  assume a: "inv i s"
  from proposed_lams[OF a say(2)] show ?thesis unfolding say(1) using a say by (intro inv_say) auto
qed simp

lemma votes_lams: "inv i s \<Longrightarrow> l \<le> card (votes (kn i s) v oc) \<Longrightarrow> lams oc \<subseteq> kn i s"
proof -
  assume a: "inv i s" "l \<le> card (votes (kn i s) v oc)"
  then have "votes (kn i s) v oc \<noteq> {}" using l_pos by auto
  then obtain a where "(a, Prepare v oc) \<in> kn i s" by (auto simp: votes_def)
  from inv_closed[OF a(1) this] show ?thesis by simp
qed

lemma inv_accept:
  assumes a: "inv i s"
  shows "inv i (accept i s)"
proof (cases rule: accept_cases[of i s])
  case (say oc)
  let ?c = "Accept (view s) oc" and ?P = "Cert (view s) oc (votes (kn i s) (view s) oc)"
  have K: "kn i s \<subseteq> insert (i, ?c) (kn i s)" by blast
  have p: "\<And>u oc. proposed (kn i s) u oc \<Longrightarrow> proposed (insert (i, ?c) (kn i s)) u oc" by (rule proposed_mono[OF _ K])
  have q: "\<And>u oc. l \<le> card (votes (kn i s) u oc) \<Longrightarrow> l \<le> card (votes (insert (i, ?c) (kn i s)) u oc)" by (rule enough_votes[OF _ K])
  note I = a[unfolded inv_def]
  have L: "lams oc \<subseteq> kn i s" by (rule votes_lams[OF a say(2)])
  have kn: "kn i (accept i s) = insert (i, ?c) (kn i s)" unfolding say(1) by (auto simp: kn_def)
  have ub: "\<And>c. c \<in> set (own s) \<Longrightarrow> vw c \<le> view s" using inv_own[OF a] by blast
  show ?thesis unfolding inv_def kn
    unfolding say(1)
    apply (intro conjI)
    subgoal using I by simp
    subgoal using I L by auto
    subgoal using I by simp
    subgoal using I by auto
    subgoal using I by auto
    subgoal using I by auto
    subgoal using I p by auto
    subgoal using I q say(2) by auto
    subgoal using I say(2) by (auto simp: cert_ok_def votes_def)
    subgoal using L by (auto simp: votes_def)
    subgoal using ub by fastforce
    subgoal
    proof -
      have "u \<le> view s" if "New u P \<in> set (own s)" for u P using ub[OF that] by simp
      then show ?thesis using inv_news[OF a] by fastforce
    qed
    done
qed (simp add: a)

lemma seen_steps [simp]:
  "seen (goto v s) = seen s" "seen (enter i s) = seen s" "seen (start_timer i s) = seen s" "seen (propose i s) = seen s"
  "seen (prepare i s) = seen s" "seen (accept i s) = seen s"
  by (simp_all add: goto_def enter_def start_timer_def propose_def prepare_def accept_def Let_def)

lemma inv_settle: "\<lbrakk>inv i s; \<exists>B. \<forall>(a, c) \<in> seen s. vw c \<le> B\<rbrakk> \<Longrightarrow> inv i (settle i s)"
  unfolding settle_def by (intro inv_accept inv_prepare inv_propose inv_start inv_enter)

lemma seen_step: "seen (step i s x) = seen s \<union> (case x of Shown j c \<Rightarrow> within (j, c) | _ \<Rightarrow> {})"
  by (cases x) (auto simp: settle_def)

lemma seen_st: "seen (st i xs) = shown_in xs"
  by (induction xs rule: rev_induct) (auto simp: seen_step shown_in_def init_def split: input.splits)

lemma seen_bounded: "\<exists>B. \<forall>(a, c) \<in> seen (st i xs). vw c \<le> B"
proof (induction xs rule: rev_induct)
  case (snoc x xs)
  then obtain B where B: "\<forall>(a, c) \<in> seen (st i xs). vw c \<le> B" by blast
  obtain B' where "\<forall>(a, c) \<in> (case x of Shown j c \<Rightarrow> within (j, c) | _ \<Rightarrow> {}). vw c \<le> B'"
    using within_bound by (cases x) (auto, blast)
  then show ?case using B unfolding st_simps seen_step by (intro exI[of _ "max B B'"]) fastforce
qed (simp add: init_def)

text \<open>The state on which \<open>settle\<close> works.\<close>

fun raw :: "'i \<Rightarrow> 'i arbiter \<Rightarrow> ('i, 'i stm, unit) input \<Rightarrow> 'i arbiter" where
  "raw i s (Request r) = s"
| "raw i s (Shown j c) = s\<lparr>seen := seen s \<union> within (j, c)\<rparr>"
| "raw i s Tick = (if running s then if view s * \<tau> \<le> Suc (count s) then goto (Suc (view s)) s
       else s\<lparr>count := Suc (count s)\<rparr> else s)"

lemma step_raw: "step i s x = (case x of Request r \<Rightarrow> s | _ \<Rightarrow> settle i (raw i s x))"
  by (cases x) auto

lemma raw_ok:
  assumes "inv i (st i xs)"
  shows "inv i (raw i (st i xs) x)" "\<exists>B. \<forall>(a, c) \<in> seen (raw i (st i xs) x). vw c \<le> B"
proof -
  show "inv i (raw i (st i xs) x)" using assms by (cases x) (auto intro: inv_seen inv_goto)
  have "seen (raw i (st i xs) x) = seen (st i (xs @ [x]))" by (cases x) (auto simp: settle_def)
  then show "\<exists>B. \<forall>(a, c) \<in> seen (raw i (st i xs) x). vw c \<le> B" using seen_bounded by metis
qed

lemma inv_st: "inv i (st i xs)"
proof (induction xs rule: rev_induct)
  case (snoc x xs)
  have "inv i (settle i (raw i (st i xs) x))" by (rule inv_settle[OF raw_ok[OF snoc]])
  then show ?case unfolding st_simps step_raw using snoc by (cases x) simp_all
qed (simp add: inv_init)

lemma own_grows:
  "prefix (own s) (own (goto v s))" "prefix (own s) (own (enter i s))" "prefix (own s) (own (start_timer i s))"
  "prefix (own s) (own (propose i s))" "prefix (own s) (own (prepare i s))" "prefix (own s) (own (accept i s))"
  by (simp_all add: goto_def enter_def start_timer_def propose_def prepare_def accept_def Let_def)

lemma own_settle: "prefix (own s) (own (settle i s))"
  unfolding settle_def by (meson own_grows prefix_order.trans)

lemma own_step: "prefix (own s) (own (step i s x))"
  by (cases x) (auto intro: prefix_order.trans[OF _ own_settle] own_grows own_settle simp: own_settle
      split del: if_split split: if_splits)

lemma said_arbiter: "i \<in> As \<Longrightarrow> said emit i xs = own (st i xs)"
proof (induction xs rule: rev_induct)
  case (snoc x xs)
  have "i \<notin> Ps" using snoc.prems disjoint by blast
  then show ?case using snoc own_step[of "st i xs" i x]
    by (auto simp: said_snoc emit_def elim!: prefixE)
qed (simp add: init_def)

lemma said_participant: "i \<in> Ps \<Longrightarrow> set (said emit i xs) = (if locked xs then {Lk} else {})"
  by (induction xs rule: rev_induct) (auto simp: said_snoc emit_def locked_def)

lemma shown_in_append [simp]: "shown_in (xs @ ys) = shown_in xs \<union> shown_in ys"
  by (auto simp: shown_in_def)

section \<open>The protocol is a commit protocol\<close>

sublocale commit_protocol Ps As emit within applied engaged
proof
  show "x \<in> within x" for x by (rule within_refl)
next
  fix c i xs x j d
  assume c: "c \<in> set (emit i (xs @ [x]))" and d: "(j, d) \<in> within (i, c)"
  from c have "i \<in> Ps \<or> i \<in> As" by (auto simp: emit_def split: if_splits)
  then show "j = i \<and> d \<in> set (said emit i (xs @ [x])) \<or> (\<exists>j' d'. Shown j' d' \<in> set (xs @ [x]) \<and> (j, d) \<in> within (j', d'))"
  proof
    assume i: "i \<in> Ps"
    then have "c = Lk" using c by (auto simp: emit_def split: if_splits)
    then show ?thesis using c d by (simp add: said_snoc)
  next
    assume i: "i \<in> As"
    have "c \<in> set (said emit i (xs @ [x]))" using c by (simp add: said_snoc)
    then have "c \<in> set (own (st i (xs @ [x])))" unfolding said_arbiter[OF i] .
    then have "(j, d) \<in> kn i (st i (xs @ [x]))" using inv_own[OF inv_st] d by blast
    then show ?thesis unfolding kn_def seen_st shown_in_def said_arbiter[OF i] by blast
  qed
next
  fix i xs ys oc assume "applied i xs oc"
  then obtain n where n: "n \<le> length xs" "\<exists>oc. ready (take n xs) oc" "\<forall>k < n. \<forall>oc. \<not> ready (take k xs) oc"
    "oc = (SOME oc. ready (take n xs) oc)" unfolding applied_def by blast
  then have "take k (xs @ ys) = take k xs" if "k \<le> n" for k using that by simp
  then show "applied i (xs @ ys) oc" unfolding applied_def using n by (intro exI[of _ n]) auto
qed (use finite_Ps finite_As disjoint two in \<open>auto simp: engaged_def locked_def\<close>)

lemma applied_ready: "applied i xs oc \<Longrightarrow> ready xs oc"
proof -
  assume "applied i xs oc"
  then obtain n where n: "\<exists>oc. ready (take n xs) oc" "oc = (SOME oc. ready (take n xs) oc)" unfolding applied_def by blast
  from someI_ex[OF n(1)] n(2) have r: "ready (take n xs) oc" by simp
  have s: "shown_in (take n xs) \<subseteq> shown_in xs" "locked (take n xs) \<Longrightarrow> locked xs"
    by (auto simp: shown_in_def locked_def dest: in_set_takeD)
  from r obtain v where v: "l \<le> card {a \<in> As. (a, Accept v oc) \<in> shown_in (take n xs)}" unfolding ready_def by blast
  have "card {a \<in> As. (a, Accept v oc) \<in> shown_in (take n xs)} \<le> card {a \<in> As. (a, Accept v oc) \<in> shown_in xs}"
    using s finite_As by (intro card_mono) auto
  then show "ready xs oc" using r s v unfolding ready_def by (meson le_trans subset_trans)
qed

lemma ready_applied: "ready xs oc \<Longrightarrow> \<exists>oc. applied i xs oc"
proof -
  assume r: "ready xs oc"
  let ?P = "\<lambda>n. \<exists>oc. ready (take n xs) oc"
  have p: "?P (length xs)" using r by auto
  have "?P (LEAST n. ?P n)" by (rule LeastI[of ?P, OF p])
  moreover have "(LEAST n. ?P n) \<le> length xs" by (rule Least_le[of ?P, OF p])
  moreover have "\<forall>k < (LEAST n. ?P n). \<forall>oc. \<not> ready (take k xs) oc" using not_less_Least[of _ ?P] by blast
  ultimately show ?thesis unfolding applied_def by blast
qed

section \<open>Agreement and validity\<close>

text \<open>What anybody has seen of a safe instance, that instance has certified.\<close>

definition real :: "'i set \<Rightarrow> ('i, 'i stm, unit) event list \<Rightarrow> 'i \<Rightarrow> 'i stm \<Rightarrow> bool" where
  "real U E a c \<longleftrightarrow> a \<in> U \<or> c \<in> certified a E"

lemma shown_real: "\<lbrakk>run U E; (a, c) \<in> shown_in (hist i E)\<rbrakk> \<Longrightarrow> real U E a c"
  unfolding shown_in_def real_def using run_shown[of U E i] by (fastforce simp: set_hist genuine_def)

lemma known_real: "\<lbrakk>run U E; i \<in> As; (a, c) \<in> kn i (st i (hist i E))\<rbrakk> \<Longrightarrow> real U E a c"
  using shown_real[of U E a c i] unfolding kn_def seen_st by (auto simp: real_def said_arbiter)

context
  fixes U :: "'i set" and E :: "('i, 'i stm, unit) event list" and s :: nat
  assumes run: "run U E" and U: "U \<subseteq> As" and s: "s \<le> card (As - U)" and bound: "2 * (card As - l) + 1 \<le> s"
begin

lemma quorums_meet:
  assumes "S \<subseteq> As" "S' \<subseteq> As" "l \<le> card S" "l \<le> card S'"
  obtains a where "a \<in> S" "a \<in> S'" "a \<in> As" "a \<notin> U"
proof -
  have f: "finite S" "finite S'" "finite U" using assms U finite_As by (auto intro: finite_subset)
  have "card (S \<union> S') + card (S \<inter> S') = card S + card S'" using card_Un_Int[OF f(1,2)] by simp
  moreover have "card (S \<union> S') \<le> card As" using assms finite_As by (intro card_mono) auto
  moreover have "card (As - U) = card As - card U" "card U \<le> card As"
    using U f finite_As by (auto simp: card_Diff_subset card_mono)
  ultimately have "card U < card (S \<inter> S')" using assms s bound l_le by linarith
  then have "\<not> S \<inter> S' \<subseteq> U" using card_mono[OF f(3)] by (meson not_le)
  then show ?thesis using that assms by blast
qed

text \<open>\<open>quorum v oc\<close>: a prepared certificate for \<open>(v, oc)\<close> can be shown.\<close>

definition quorum :: "nat \<Rightarrow> outcome \<Rightarrow> bool" where
  "quorum v oc \<longleftrightarrow> (\<exists>S \<subseteq> As. l \<le> card S \<and> (\<forall>a \<in> S. real U E a (Prepare v oc)))"

lemma safe_own:
  assumes "a \<in> As" "a \<notin> U" "real U E a c"
  shows "c \<in> set (own (st a (hist a E)))"
  using assms by (simp add: real_def said_arbiter)

lemma accept_quorum:
  assumes "a \<in> As" "a \<notin> U" "real U E a (Accept v oc)"
  shows "quorum v oc"
proof -
  have "l \<le> card (votes (kn a (st a (hist a E))) v oc)"
    using inv_accepted[OF inv_st safe_own[OF assms]] .
  then show ?thesis unfolding quorum_def using known_real[OF run assms(1)]
    by (intro exI[of _ "votes (kn a (st a (hist a E))) v oc"]) (auto simp: votes_def)
qed

lemma one_quorum: "quorum v oc \<Longrightarrow> quorum v oc' \<Longrightarrow> oc = oc'"
proof -
  assume "quorum v oc" "quorum v oc'"
  then obtain S S' where S: "S \<subseteq> As" "l \<le> card S" "\<forall>a \<in> S. real U E a (Prepare v oc)"
    "S' \<subseteq> As" "l \<le> card S'" "\<forall>a \<in> S'. real U E a (Prepare v oc')" unfolding quorum_def by blast
  then obtain a where "a \<in> S" "a \<in> S'" "a \<in> As" "a \<notin> U" using quorums_meet by metis
  then show ?thesis using S safe_own inv_one_prepare[OF inv_st] by blast
qed

lemma later_quorums:
  assumes A: "A \<subseteq> As" "l \<le> card A" "\<forall>a \<in> A. real U E a (Accept v oc)" and v: "1 \<le> v"
  shows "v \<le> v' \<Longrightarrow> quorum v' oc' \<Longrightarrow> oc' = oc"
proof (induction v' arbitrary: oc' rule: less_induct)
  case (less v')
  obtain b where b: "b \<in> A" "b \<in> As" "b \<notin> U" using quorums_meet[OF A(1,1,2,2)] by metis
  show ?case
  proof (cases "v' = v")
    case True
    then show ?thesis using one_quorum less.prems accept_quorum[OF b(2,3)] A(3) b(1) by blast
  next
    case False
    then have v': "v < v'" using less.prems by simp
    obtain S where S: "S \<subseteq> As" "l \<le> card S" "\<forall>a \<in> S. real U E a (Prepare v' oc')" using less.prems unfolding quorum_def by blast
    obtain a where a: "a \<in> S" "a \<in> As" "a \<notin> U" using quorums_meet[OF S(1,1,2,2)] by metis
    let ?K = "kn a (st a (hist a E))"
    have ia: "inv a (st a (hist a E))" by (rule inv_st)
    then have "proposed ?K v' oc'" using safe_own[OF a(2,3)] S(3) a(1) inv_prepared by blast
    then obtain J where J: "(coord v', Propose v' oc' J) \<in> ?K" "justified v' oc' J"
      using v' v unfolding proposed_def by auto
    have rep: "real U E a' (New v' P)" "\<And>x y. (x, y) \<in> certs P \<Longrightarrow> real U E x y" if "(a', P) \<in> set J" for a' P
    proof -
      have "insert (a', New v' P) (certs P) \<subseteq> ?K" using inv_closed[OF ia J(1)] that by auto
      then show "real U E a' (New v' P)" "\<And>x y. (x, y) \<in> certs P \<Longrightarrow> real U E x y" using known_real[OF run a(2)] by blast+
    qed
    have ok: "\<And>a' P. (a', P) \<in> set J \<Longrightarrow> a' \<in> As \<and> cert_ok v' P" using J(2) unfolding justified_def by blast
    have "fst ` set J \<subseteq> As" using ok by auto
    then obtain c where c: "c \<in> fst ` set J" "c \<in> A" "c \<in> As" "c \<notin> U"
      using quorums_meet[OF _ A(1) _ A(2)] J(2) unfolding justified_def by metis
    then obtain P where P: "(c, P) \<in> set J" by auto
    have "New v' P \<in> set (own (st c (hist c E)))" "Accept v oc \<in> set (own (st c (hist c E)))"
      using safe_own[OF c(3,4)] rep(1)[OF P] A(3) c(2) by blast+
    then obtain d where d: "P = Some d" "v \<le> pview d" using inv_reported[OF inv_st _ _ v'] by blast
    then have "tops J \<noteq> {}" using tops_ne[of c d J] P by simp
    then have "oc' \<in> tops J" using J(2) unfolding justified_def by blast
    then obtain a' d' where t: "(a', Some d') \<in> set J" "oc' = pout d'" "\<forall>a'' c'. (a'', Some c') \<in> set J \<longrightarrow> pview c' \<le> pview d'"
      by (auto simp: tops_def)
    then have d': "(a', Some d') \<in> set J" "pout d' = oc'" "pview d \<le> pview d'" using P d(1) by blast+
    have "pview d' < v'" "pset d' \<subseteq> As" "l \<le> card (pset d')" using ok[OF d'(1)] by (simp_all add: cert_ok_def)
    moreover have "\<forall>x \<in> pset d'. real U E x (Prepare (pview d') oc')" using rep(2)[OF d'(1)] d'(2) by auto
    ultimately have "quorum (pview d') oc'" unfolding quorum_def by blast
    then show ?thesis using less.IH \<open>pview d' < v'\<close> d(2) d'(3) by simp
  qed
qed

lemma ready_agree:
  assumes "ready (hist p E) oc" "ready (hist q E) oc'"
  shows "oc = oc'"
proof -
  obtain v v' where v: "l \<le> card {a \<in> As. (a, Accept v oc) \<in> shown_in (hist p E)}"
    "l \<le> card {a \<in> As. (a, Accept v' oc') \<in> shown_in (hist q E)}" using assms unfolding ready_def by blast
  let ?A = "{a \<in> As. (a, Accept v oc) \<in> shown_in (hist p E)}" and ?B = "{a \<in> As. (a, Accept v' oc') \<in> shown_in (hist q E)}"
  have A: "\<forall>a \<in> ?A. real U E a (Accept v oc)" "\<forall>a \<in> ?B. real U E a (Accept v' oc')" by (auto intro: shown_real[OF run])
  have sub: "?A \<subseteq> As" "?B \<subseteq> As" by auto
  obtain a where a: "a \<in> ?A" "a \<in> As" "a \<notin> U" by (rule quorums_meet[OF sub(1,1) v(1,1)])
  obtain b where b: "b \<in> ?B" "b \<in> As" "b \<notin> U" by (rule quorums_meet[OF sub(2,2) v(2,2)])
  have q: "quorum v oc" "quorum v' oc'"
    using accept_quorum[OF a(2,3) bspec[OF A(1) a(1)]] accept_quorum[OF b(2,3) bspec[OF A(2) b(1)]] .
  have "1 \<le> v" "1 \<le> v'"
    using inv_own[OF inv_st safe_own[OF a(2,3)], of "Accept v oc"] inv_own[OF inv_st safe_own[OF b(2,3)], of "Accept v' oc'"] A a(1) b(1)
    by simp_all
  then show ?thesis using later_quorums[OF sub(1) v(1) A(1), of v' oc'] later_quorums[OF sub(2) v(2) A(2), of v oc] q
    by (cases "v \<le> v'") auto
qed

end

theorem theorem_12_agreement:
  assumes "2 * (card As - l) + 1 \<le> s"
  shows "AG s"
  unfolding AG_def
proof (intro allI impI ballI notI)
  fix U E p q
  assume a: "U \<subseteq> As" "s \<le> card (As - U)" "run U E" "applied p (hist p E) Com \<and> applied q (hist q E) Fail"
  from a(4) have "ready (hist p E) Com" "ready (hist q E) Fail" by (auto dest: applied_ready)
  from ready_agree[OF a(3,1,2) assms this] show False by simp
qed

theorem theorem_12_validity: "V s"
  unfolding V_def
proof (intro allI impI ballI)
  fix U E p q
  assume a: "U \<subseteq> As" "run U E" "q \<in> Ps" "applied p (hist p E) Com"
  from applied_ready[OF a(4)] have "(q, Lk) \<in> shown_in (hist p E)" using a(3) by (auto simp: ready_def lams_def)
  from shown_real[OF a(2) this] have "Lk \<in> certified q E" using a(1,3) disjoint by (auto simp: real_def)
  then show "engaged q (hist q E)" using a(3) by (simp add: said_participant engaged_def split: if_splits)
qed

end

end
