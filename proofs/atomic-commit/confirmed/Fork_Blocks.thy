(* An arbiter that forks at a handover blocks. If one safe arbiter is enough for agreement, no protocol lets a correct participant terminate when an
   arbiter has two branches, even if each branch obeys the rules and every other instance is safe and live. *)
theory Fork_Blocks
  imports Confirm_Needed
begin

context commit_protocol_with_handover
begin

section \<open>The properties\<close>

text \<open>Who can be made to say anything if \<open>S\<close> is the safe arbiter: the other arbiters and instances outside the transaction; a participant that has handed
  over, because its retired validator set may be corrupted; and \<open>S\<close> itself, once every participant has recorded its handover. The last clause is (S2).\<close>

definition forged :: "'i \<Rightarrow> ('i, 'c, 'r) event list \<Rightarrow> 'i \<Rightarrow> bool" where
  "forged S E j \<longleftrightarrow> j \<notin> Ps \<union> As \<or> (j \<in> As \<and> j \<noteq> S) \<or> (j \<in> Ps \<and> (\<exists>H \<in> certified j E. handover H)) \<or> (j = S \<and> (\<forall>v \<in> Ps. recorded v S E))"

definition AGREE_ONE :: bool where
  "AGREE_ONE \<longleftrightarrow> (\<forall>S \<in> As. \<forall>E. grun (forged S) E \<longrightarrow> (\<forall>p \<in> Ps. \<forall>q \<in> Ps. \<not> (applied p (hist p E) Com \<and> applied q (hist q E) Fail)))"

text \<open>\<open>R\<close> has two branches after \<open>E0\<close>. Both \<open>E0 @ G\<close> and \<open>E0 @ G'\<close> are executions without faults that look the same to \<open>p\<close>. In \<open>M\<close> the participant \<open>p\<close> meets the branch
  of \<open>R\<close> in \<open>G'\<close> and the other arbiters as they are after \<open>G\<close>. It may have consumed statements that they certified.\<close>

definition branched :: "'i \<Rightarrow> 'i \<Rightarrow> ('i, 'c, 'r) event list \<Rightarrow> bool" where
  "branched R p M \<longleftrightarrow> (\<exists>E0 G G' xs. run {} (E0 @ G) \<and> run {} (E0 @ G') \<and> hist p (E0 @ G) = hist p (E0 @ G')
     \<and> (\<forall>Q \<in> As - {R}. hist Q M = hist Q (E0 @ G)) \<and> hist R M = hist R (E0 @ G')
     \<and> hist p M = hist p (E0 @ G) @ xs \<and> (\<forall>x \<in> set xs. \<exists>j \<in> As. \<exists>c \<in> certified j M. x = Shown j c))"

text \<open>From then on \<open>p\<close>, this branch and the other arbiters obey the rules, and in every round each of them consumes all that they have certified. Then \<open>p\<close> applies an outcome if
  it has voted. With \<open>G = G'\<close> this is termination with safe and live arbiters.\<close>

definition TERMINATES_BRANCHED :: "'i \<Rightarrow> bool" where
  "TERMINATES_BRANCHED R \<longleftrightarrow> (\<forall>p \<in> Ps. \<forall>Al M. set Al = As \<and> distinct Al \<and> branched R p M \<and> engaged p (hist p M)
     \<longrightarrow> (\<exists>r oc. applied p (hist p (alone (p # Al) M r)) oc))"

text \<open>A handover contains no statement of another instance.\<close>

definition PLAIN :: bool where
  "PLAIN \<longleftrightarrow> (\<forall>A H. handover H \<longrightarrow> within (A, H) \<subseteq> {(A, H)})"

section \<open>A step that decides\<close>

lemma branched_run: "run {} E \<Longrightarrow> branched R p E"
  unfolding branched_def by (intro exI[of _ E] exI[of _ "[]"]) simp

lemma alone_hist: "i \<notin> set S \<Longrightarrow> hist i (alone S F r) = hist i F"
proof -
  assume i: "i \<notin> set S"
  obtain X where X: "alone S F r = F @ X" "\<forall>e \<in> set X. fst e \<in> set S" using alone_extends by blast
  then have "hist i X = []" using i by (intro hist_none) auto
  then show ?thesis using X(1) by simp
qed

lemma deciding_step:
  assumes nt: NT and v: "V (card As)" and T: "TERMINATES_BRANCHED R" and Al: "set Al = As" "distinct Al"
  obtains p q E0 e r r' where "p \<in> Ps" "q \<in> Ps" "p \<noteq> q" "run {} E0" "run {} (E0 @ [e])" "fst e \<noteq> q" "engaged q (hist q E0)"
    "applied p (hist p (alone (p # Al) E0 r)) Fail" "applied p (hist p (alone (p # Al) (E0 @ [e]) r')) Com"
proof -
  note found = that
  obtain E where E: "run {} E" "\<forall>p \<in> Ps. applied p (hist p E) Com" using nt unfolding NT_def by blast
  have rt: "run {} (take n E)" for n using run_prefix[of "{}" "take n E" "drop n E"] E(1) by simp
  define com where "com = (\<lambda>p n. \<exists>r. applied p (hist p (alone (p # Al) (take n E) r)) Com)"
  have voted: "engaged q (hist q (take n E))" if "com p n" "p \<in> Ps" "q \<in> Ps" "q \<noteq> p" for p q n
  proof -
    obtain r where r: "applied p (hist p (alone (p # Al) (take n E) r)) Com" using \<open>com p n\<close> unfolding com_def by blast
    have "run {} (alone (p # Al) (take n E) r)" by (rule run_alone[OF rt]) (use Al that in auto)
    then have "engaged q (hist q (alone (p # Al) (take n E) r))" using v[unfolded V_def, rule_format, of "{}"] r that by simp
    moreover have "q \<notin> set (p # Al)" using that Al disjoint by auto
    ultimately show ?thesis using alone_hist by simp
  qed
  have other: "\<exists>q \<in> Ps. q \<noteq> p" for p
  proof (rule ccontr)
    assume "\<not> (\<exists>q \<in> Ps. q \<noteq> p)"
    then have "Ps \<subseteq> {p}" by blast
    from card_mono[OF _ this] show False using two_participants by simp
  qed
  have crit: "\<exists>n < length E. \<not> com p n \<and> com p (Suc n) \<and> (fst (E ! n) = p \<or> fst (E ! n) \<in> As)" if p: "p \<in> Ps" for p
  proof -
    have "alone (p # Al) (take (length E) E) 0 = E" by simp
    then have l: "com p (length E)" unfolding com_def using E(2) p by metis
    have z: "\<not> com p 0"
    proof
      assume c: "com p 0"
      obtain q where "q \<in> Ps" "q \<noteq> p" using other by blast
      from voted[OF c p this] engaged_request show False by fastforce
    qed
    define m where "m = (LEAST n. com p n)"
    have m: "com p m" "m \<le> length E" unfolding m_def by (rule LeastI[of "com p", OF l], rule Least_le[of "com p", OF l])
    then obtain n where n: "m = Suc n" using z by (cases m) auto
    have nn: "\<not> com p n" using not_less_Least[of n "com p"] n unfolding m_def by simp
    have ln: "n < length E" using m(2) n by simp
    have "fst (E ! n) = p \<or> fst (E ! n) \<in> As"
    proof (rule ccontr)
      assume x: "\<not> (fst (E ! n) = p \<or> fst (E ! n) \<in> As)"
      have h: "hist i (take (Suc n) E) = hist i (take n E)" if "i \<in> set (p # Al)" for i
        using that x Al unfolding take_Suc_conv_app_nth[OF ln] by auto
      have "hist p (alone (p # Al) (take (Suc n) E) r) = hist p (alone (p # Al) (take n E) r)" for r by (rule alone_cong) (use h in auto)
      then show False using m(1) nn unfolding com_def n by simp
    qed
    then show ?thesis using ln nn m(1) unfolding n by blast
  qed
  have fin: thesis if p: "p \<in> Ps" "n < length E" "\<not> com p n" "com p (Suc n)" "fst (E ! n) = p \<or> fst (E ! n) \<in> As" "engaged p (hist p (take n E))" for p n
  proof -
    obtain q where q: "q \<in> Ps" "q \<noteq> p" using other by blast
    have e: "take (Suc n) E = take n E @ [E ! n]" using p(2) by (rule take_Suc_conv_app_nth)
    have f: "fst (E ! n) \<noteq> q" using p(5) q disjoint by auto
    have "engaged q (hist q (take n E))" using voted[OF p(4,1) q] f unfolding e by simp
    moreover obtain r oc where r: "applied p (hist p (alone (p # Al) (take n E) r)) oc"
      using T[unfolded TERMINATES_BRANCHED_def, rule_format, OF p(1), of Al "take n E"] Al branched_run[OF rt] p(6) by blast
    moreover have "oc = Fail" using r p(3) unfolding com_def by (cases oc) auto
    moreover obtain r' where "applied p (hist p (alone (p # Al) (take n E @ [E ! n]) r')) Com" using p(4) unfolding com_def e by blast
    ultimately show thesis using found[OF p(1) q(1) q(2)[symmetric] rt _ f] rt[of "Suc n"] unfolding e by blast
  qed
  obtain p where p: "p \<in> Ps" using two_participants by fastforce
  obtain q where q: "q \<in> Ps" "q \<noteq> p" using other by blast
  obtain n where n: "n < length E" "\<not> com p n" "com p (Suc n)" "fst (E ! n) = p \<or> fst (E ! n) \<in> As" using crit[OF p] by blast
  obtain k where k: "k < length E" "\<not> com q k" "com q (Suc k)" "fst (E ! k) = q \<or> fst (E ! k) \<in> As" using crit[OF q(1)] by blast
  have mono: "engaged i (hist i (take a E)) \<Longrightarrow> a \<le> b \<Longrightarrow> engaged i (hist i (take b E))" for i a b
  proof -
    assume a: "engaged i (hist i (take a E))" "a \<le> b"
    then have "take b E = take a E @ take (b - a) (drop a E)" by (metis le_add_diff_inverse take_add)
    then show ?thesis using engaged_stays[OF a(1)] by simp
  qed
  show thesis
  proof (cases "engaged p (hist p (take n E))")
    case True from fin[OF p n True] show ?thesis .
  next
    case np: False
    show ?thesis
    proof (cases "engaged q (hist q (take k E))")
      case True from fin[OF q(1) k True] show ?thesis .
    next
      case False
      have 1: "engaged q (hist q (take n E))" 
      proof -
        have "fst (E ! n) \<noteq> q" using n(4) q disjoint by auto
        then show ?thesis using voted[OF n(3) p q] unfolding take_Suc_conv_app_nth[OF n(1)] by simp
      qed
      have 2: "engaged p (hist p (take k E))" 
      proof -
        have "fst (E ! k) \<noteq> p" using k(4) p q disjoint by auto
        then show ?thesis using voted[OF k(3) q(1) p q(2)[symmetric]] unfolding take_Suc_conv_app_nth[OF k(1)] by simp
      qed
      show ?thesis using mono[OF 1, of k] mono[OF 2, of n] np False by linarith
    qed
  qed
qed

section \<open>Two worlds that look the same to one participant\<close>

text \<open>Everybody has handed over in \<open>G\<close>. The participants record the handover of the safe arbiter \<open>S\<close>. From then on \<open>q\<close> can be given any inputs.\<close>

lemma anything_goes:
  assumes pl: PLAIN and G: "run {} G" "\<forall>j \<in> Ps. \<exists>H \<in> certified j G. handover H"
    and S: "S \<in> As" "H \<in> certified S G" "handover H" and R: "R \<in> As" "R \<noteq> S" "handover H'"
    and qs: "set qs = {Shown S H, Shown R H'}" and q: "q \<in> Ps" and Pl: "set Pl = Ps"
  shows "grun (forged S) (G @ map (Pair q) qs @ map (\<lambda>v. (v, Shown S H)) (filter (\<lambda>v. v \<noteq> q) Pl) @ map (Pair q) ys)"
proof -
  have w: "within (S, H) = {(S, H)}" "within (R, H') = {(R, H')}" using pl S(3) R(3) within_self unfolding PLAIN_def by blast+
  have ok: "grun (forged S) (G @ Z)" if "\<And>i x. (i, x) \<in> set Z \<Longrightarrow> i \<in> Ps \<and> x \<in> {Shown S H, Shown R H'}" for Z
    using that
  proof (induction Z rule: rev_induct)
    case Nil then show ?case using run_grun[OF G(1)] by simp
  next
    case (snoc e Z)
    obtain i x where e: "e = (i, x)" by (cases e)
    have "grun (forged S) ((G @ Z) @ [(i, x)])"
    proof (rule grun_snoc)
      show "grun (forged S) (G @ Z)" by (rule snoc.IH) (use snoc.prems in auto)
      have ix: "i \<in> Ps" "x \<in> {Shown S H, Shown R H'}" using snoc.prems[of i x] e by auto
      show "i \<in> Ps \<union> As" using ix(1) by blast
      show "gen (forged S (G @ Z)) (G @ Z) j c" if x: "x = Shown j c" for j c
      proof -
        consider "j = S" "c = H" | "j = R" "c = H'" using ix(2) x by auto
        then show ?thesis
        proof cases
          case 1 then show ?thesis using S(2) certified_mono[of S G Z] unfolding gen_def by (auto simp: w)
        next
          case 2 then show ?thesis using R unfolding gen_def by (auto simp: w forged_def)
        qed
      qed
    qed
    then show ?case by (simp add: e)
  qed
  let ?Z = "map (Pair q) qs @ map (\<lambda>v. (v, Shown S H)) (filter (\<lambda>v. v \<noteq> q) Pl)"
  have Z: "grun (forged S) (G @ ?Z)" by (rule ok) (use qs q Pl in auto)
  have rec: "recorded v S (G @ ?Z @ Y)" if "v \<in> Ps" for v Y
  proof -
    have "(v, Shown S H) \<in> set (G @ ?Z @ Y)" using that qs Pl by (cases "v = q") auto
    then show ?thesis using S(3) unfolding recorded_def set_hist by blast
  qed
  have all: "forged S (G @ ?Z @ Y) j" for Y j
  proof (cases "j \<in> Ps")
    case True
    then obtain H0 where "H0 \<in> certified j G" "handover H0" using G(2) by blast
    then have "\<exists>H \<in> certified j (G @ ?Z @ Y). handover H" using certified_mono[of j G "?Z @ Y"] by blast
    then show ?thesis using True unfolding forged_def by blast
  next
    case False then show ?thesis using rec[of _ Y] unfolding forged_def by blast
  qed
  have "grun (forged S) ((G @ ?Z) @ map (Pair q) ys)"
  proof (induction ys rule: rev_induct)
    case Nil then show ?case using Z by simp
  next
    case (snoc y ys)
    have "grun (forged S) (((G @ ?Z) @ map (Pair q) ys) @ [(q, y)])"
      by (rule grun_snoc[OF snoc]) (use q all[of "map (Pair q) ys"] in \<open>auto simp: gen_def\<close>)
    then show ?case by simp
  qed
  then show ?thesis by simp
qed

lemma hist_pair: "hist q (map (Pair q) ys) = ys"
  by (induction ys) auto

theorem fork_blocks:
  assumes NT "V (card As)" AGREE_ONE PLAIN and RS: "R \<in> As" "S \<in> As" "S \<noteq> R"
  shows "\<not> TERMINATES_BRANCHED R"
proof
  assume T: "TERMINATES_BRANCHED R"
  obtain Al where Al: "set Al = As" "distinct Al" using finite_distinct_list[OF finite_As] by blast
  obtain Pl where Pl: "set Pl = Ps" "distinct Pl" using finite_distinct_list[OF finite_Ps] by blast
  obtain p q E0 e r r' where c: "p \<in> Ps" "q \<in> Ps" "p \<noteq> q" "run {} E0" "run {} (E0 @ [e])" "fst e \<noteq> q" "engaged q (hist q E0)"
    "applied p (hist p (alone (p # Al) E0 r)) Fail" "applied p (hist p (alone (p # Al) (E0 @ [e]) r')) Com"
    using deciding_step[OF assms(1,2) T Al] .
  let ?hs = "map (\<lambda>i. (i, Request hand)) (Pl @ Al)"
  obtain X where X: "alone (p # Al) E0 r = E0 @ X" using alone_extends by blast
  obtain X' where X': "alone (p # Al) (E0 @ [e]) r' = (E0 @ [e]) @ X'" using alone_extends by blast
  let ?G = "E0 @ X @ ?hs" and ?G' = "E0 @ e # X' @ ?hs"
  have m: "set (p # Al) \<subseteq> Ps \<union> As" using c(1) Al by auto
  have run: "run {} ?G" "run {} ?G'"
  proof -
    have "run {} ((E0 @ X) @ ?hs)" by (rule run_extend) (use run_alone[OF c(4) m, of r] X Pl Al in auto)
    then show "run {} ?G" by simp
    have "run {} (((E0 @ [e]) @ X') @ ?hs)" by (rule run_extend) (use run_alone[OF c(5) m, of r'] X' Pl Al in auto)
    then show "run {} ?G'" by simp
  qed
  have hh: "hist i ?hs = [Request hand]" if "i \<in> Ps \<union> As" for i
  proof -
    have d: "distinct (Pl @ Al)" "i \<in> set (Pl @ Al)" using Pl Al disjoint that by auto
    have "hist i (map (\<lambda>i. (i, Request hand)) l) = (if i \<in> set l then [Request hand] else [])" if "distinct l" for l
      using that by (induction l) auto
    from this[OF d(1)] d(2) show ?thesis by simp
  qed
  have ho: "\<exists>H \<in> certified i (F @ ?hs). handover H" if "i \<in> Ps \<union> As" for i F
    using hands_over[of i "hist i F"] unfolding hist_simps(2)[of i F] hh[OF that] said_snoc by auto
  have qn: "q \<notin> set (p # Al)" using c Al disjoint by auto
  have hq: "hist q X = []" "hist q (e # X') = []"
    using alone_hist[OF qn, of E0 r] alone_hist[OF qn, of "E0 @ [e]" r'] c(6) unfolding X X' by simp_all
  have hq': "hist q ?hs = [Request hand]" using hh[of q] c(2) by blast
  have G': "?G' = E0 @ (e # X') @ ?hs" by simp
  have hG: "hist q ?G = hist q E0 @ [Request hand]" "hist q ?G' = hist q E0 @ [Request hand]"
    unfolding G' hist_simps(2)[of q E0] hist_simps(2)[of q X] hist_simps(2)[of q "e # X'"] hq hq' by simp_all
  obtain H where H: "H \<in> certified S ?G" "handover H" using ho[of S "E0 @ X"] RS by auto
  obtain H' where H': "H' \<in> certified R ?G'" "handover H'" using ho[of R "E0 @ e # X'"] RS by auto
  let ?qs = "[Shown S H, Shown R H']"
  let ?M = "filter (\<lambda>x. fst x = R) ?G' @ filter (\<lambda>x. fst x \<noteq> R \<and> fst x \<noteq> q) ?G @ map (Pair q) (hist q ?G @ ?qs)"
  have qA: "q \<notin> As" using c(2) disjoint by blast
  have pq: "hist i (map (Pair q) l) = (if i = q then l else [])" for i l by (induction l) auto
  have M: "hist i ?M = (if i = R then hist i ?G' else if i = q then hist i ?G @ ?qs else hist i ?G)" for i
  proof -
    have 1: "hist i (filter (\<lambda>x. fst x = R) F) = (if i = R then hist i F else [])" for F by (induction F) auto
    have 2: "hist i (filter (\<lambda>x. fst x \<noteq> R \<and> fst x \<noteq> q) F) = (if i \<noteq> R \<and> i \<noteq> q then hist i F else [])" for F
      by (induction F) auto
    have "q \<noteq> R" using qA RS by blast
    then show ?thesis unfolding hist_simps(2)[of i "filter _ _"] 1 2 pq by auto
  qed
  have Rq: "q \<noteq> R" "S \<noteq> q" using qA RS by blast+
  have b0: "\<forall>x \<in> set ?qs. \<exists>j \<in> As. \<exists>c \<in> certified j ?M. x = Shown j c"
  proof -
    have "H \<in> certified S ?M" using H(1) RS(3) Rq(2) unfolding M by simp
    moreover have "H' \<in> certified R ?M" using H'(1) unfolding M by simp
    ultimately show ?thesis using RS by auto
  qed
  have b1: "\<forall>Q \<in> As - {R}. hist Q ?M = hist Q (E0 @ X @ ?hs)" unfolding M using qA by auto
  have b2: "hist R ?M = hist R (E0 @ e # X' @ ?hs)" unfolding M by simp
  have b3: "hist q ?M = hist q (E0 @ X @ ?hs) @ ?qs" unfolding M using Rq by simp
  have b4: "hist q (E0 @ X @ ?hs) = hist q (E0 @ e # X' @ ?hs)" using hG by simp
  have "branched R q ?M" unfolding branched_def
    using run(1) run(2) b4 b1 b2 b3 b0 by blast
  moreover have hM: "hist q ?M = hist q E0 @ [Request hand] @ ?qs" unfolding M using Rq hG(1) by simp
  have "engaged q (hist q ?M)" unfolding hM by (rule engaged_stays[OF c(7)])
  ultimately obtain k oc where k: "applied q (hist q (alone (q # Al) ?M k)) oc"
    using T[unfolded TERMINATES_BRANCHED_def, rule_format, OF c(2), of Al ?M] Al by blast
  obtain Y where Y: "alone (q # Al) ?M k = ?M @ Y" using alone_extends by blast
  define ys where "ys = hist q Y"
  have a: "applied q (hist q E0 @ [Request hand] @ ?qs @ ys) oc" using k unfolding Y ys_def hist_simps(2)[of q ?M] hM by simp
  let ?W = "\<lambda>G S H. G @ map (Pair q) ?qs @ map (\<lambda>v. (v, Shown S H)) (filter (\<lambda>v. v \<noteq> q) Pl) @ map (Pair q) ys"
  have hW: "hist q (?W G S0 H0) = hist q G @ ?qs @ ys" for G S0 H0
  proof -
    have "hist q (map (\<lambda>v. (v, Shown S0 H0)) (filter (\<lambda>v. v \<noteq> q) Pl)) = []" by (rule hist_none) auto
    then show ?thesis using hist_pair[of q ys] by simp
  qed
  have stay: "applied i (hist i (A @ B)) oc'" if "applied i (hist i A) oc'" for i A B oc' using applied_stays[OF that] by simp
  show False
  proof (cases oc)
    case Com
    have "grun (forged S) (?W ?G S H)"
      by (rule anything_goes[OF assms(4) run(1) _ RS(2) H RS(1) RS(3)[symmetric] H'(2) _ c(2) Pl(1)]) (use ho[of _ "E0 @ X"] in auto)
    moreover have "applied q (hist q (?W ?G S H)) Com" using a Com unfolding hW hG by simp
    moreover have "applied p (hist p (?W ?G S H)) Fail"
    proof -
      have l: "?W ?G S H = (E0 @ X) @ (?hs @ map (Pair q) ?qs @ map (\<lambda>v. (v, Shown S H)) (filter (\<lambda>v. v \<noteq> q) Pl) @ map (Pair q) ys)" by simp
      show ?thesis unfolding l by (rule stay) (use c(8) X in simp)
    qed
    ultimately show False using assms(3) RS(2) c(1,2) unfolding AGREE_ONE_def by blast
  next
    case Fail
    have "grun (forged R) (?W ?G' R H')"
      by (rule anything_goes[OF assms(4) run(2) _ RS(1) H' RS(2) RS(3) H(2) _ c(2) Pl(1)]) (use ho[of _ "E0 @ e # X'"] in auto)
    moreover have "applied q (hist q (?W ?G' R H')) Fail" using a Fail unfolding hW hG by simp
    moreover have "applied p (hist p (?W ?G' R H')) Com"
    proof -
      have l: "?W ?G' R H' = ((E0 @ [e]) @ X') @ (?hs @ map (Pair q) ?qs @ map (\<lambda>v. (v, Shown R H')) (filter (\<lambda>v. v \<noteq> q) Pl) @ map (Pair q) ys)" by simp
      show ?thesis unfolding l by (rule stay) (use c(9) X' in simp)
    qed
    ultimately show False using assms(3) RS(1) c(1,2) unfolding AGREE_ONE_def by blast
  qed
qed

end

end
