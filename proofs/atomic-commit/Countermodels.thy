(* Each rule that a reader's repair added is needed: runs of a small instance in which the rest holds and the
   conclusion fails. The first run also shows that the assumptions of the locales can be met. *)
theory Countermodels
  imports Fence
begin

section \<open>A small state machine\<close>

text \<open>A chain records one outcome, true or false, at most once; a hand-off needs the next epoch and sound numbers.\<close>

datatype blk = Outcome bool | Hand "nat \<times> nat roster" | Idle

type_synonym dig = "blk list \<times> bool option"

fun bstep :: "nat \<Rightarrow> nat \<Rightarrow> bool option \<Rightarrow> blk \<Rightarrow> bool option option" where
  "bstep e h s (Outcome v) = (if s = None then Some (Some v) else None)"
| "bstep e h s (Hand x) = (if fst x = Suc e \<and> wf_roster (snd x) then Some s else None)"
| "bstep e h s Idle = Some s"

fun hand :: "blk \<Rightarrow> (nat \<times> nat roster) set" where
  "hand (Hand x) = {x}" | "hand _ = {}"

interpretation small: machine fst snd bstep hand
proof
  show "D = D'" if "fst D = fst D'" "snd D = snd D'" for D D' :: dig using that by (simp add: prod_eq_iff)
  show "x = y" if "x \<in> hand b" "y \<in> hand b" for b x y using that by (cases b) auto
qed

text \<open>The two outcomes are contradictory here.\<close>

lemma outcomes_contradictory: "small.contradictory (\<lambda>b. b = Outcome True) (\<lambda>b. b = Outcome False)"
proof -
  have k: "small.valid_seq h s bs s' \<Longrightarrow> (s \<noteq> None \<longrightarrow> (\<forall>v. Outcome v \<notin> set bs))
      \<and> \<not> (Outcome True \<in> set bs \<and> Outcome False \<in> set bs)" for h s bs s'
  proof (induction rule: small.valid_seq.induct)
    case (valid_cons e h s b s' bs s'') then show ?case by (cases b) (auto split: if_split_asm)
  qed simp
  show ?thesis unfolding small.contradictory_def using k by blast
qed

definition R4 :: "nat roster" where "R4 = Roster {0, 1, 2, 3} 3 1"

lemma R4: "members R4 = {0, 1, 2, 3}" "quorum R4 = 3" "bound R4 = 1" "size_of R4 = 4" "wf_roster R4"
  unfolding R4_def wf_roster_def by auto

abbreviation G :: dig where "G \<equiv> ([], None)"
definition E1 :: "(nat, dig) entry" where "E1 = Entry 1 R4 G"

text \<open>The true closing digest of epoch 1, with the outcome true, and a false digest of epoch 1 with the outcome false.\<close>

definition D1 :: dig where "D1 = ([Outcome True, Hand (2, R4)], Some True)"
definition X1 :: dig where "X1 = ([Outcome False], Some False)"
definition E2 :: "(nat, dig) entry" where "E2 = Entry 2 R4 D1"

definition cD :: "(nat, dig) cert" where "cD = Cert 1 G D1 {0, 1, 2}"
definition cX :: "(nat, dig) cert" where "cX = Cert 1 G X1 {0, 1, 2}"

lemma proper_D1: "small.proper_digest 1 G D1"
  unfolding small.proper_digest_def small.epoch_seq_def D1_def using R4(5)
  by (intro exI[of _ "[Outcome True, Hand (2, R4)]"]) auto

lemma follows_one: "small.proper_digest e H D \<Longrightarrow> small.follows e [(H, D)]"
  unfolding small.follows_def by simp

lemma follows_none: "small.follows e []"
  unfolding small.follows_def by simp

section \<open>A retired roster corrupted later: condition (S2) is needed\<close>

text \<open>At time 0 all of epoch 1 have signed the true closing digest. From time 1 on, three of them are corrupt and have
  signed a second digest. Nobody in epoch 2 is ever corrupt.\<close>

definition sent1 :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (dig \<times> dig) list" where
  "sent1 t e m = (if e = 1 \<and> m \<le> 3 then (if 1 \<le> t \<and> m \<le> 2 then [(G, D1), (G, X1)] else [(G, D1)]) else [])"

definition corrupt1 :: "nat \<Rightarrow> nat \<Rightarrow> nat set" where
  "corrupt1 t e = (if e = 1 \<and> 1 \<le> t then {0, 1, 2} else {})"

interpretation late: instance_run fst snd bstep hand sent1 corrupt1
proof
  show "set (sent1 t e m) \<subseteq> set (sent1 t' e m)" if "t \<le> t'" for t t' e m using that unfolding sent1_def by auto
  show "corrupt1 t e \<subseteq> corrupt1 t' e" if "t \<le> t'" for t t' e using that unfolding corrupt1_def by auto
  show "small.follows e (sent1 t e m)" if "m \<notin> corrupt1 t e" for m t e
    using that follows_one[OF proper_D1] follows_none unfolding sent1_def corrupt1_def by (auto split: if_split_asm)
qed

lemma counts_cD: "small.counts quorum E1 cD" and counts_cX: "small.counts quorum E1 cX"
  unfolding small.counts_def E1_def cD_def cX_def D1_def X1_def using R4 by (auto simp: strict_prefix_def)

lemma closes_cD: "small.closes cD E2"
  unfolding small.closes_def cD_def E2_def D1_def using R4 by simp

lemma exists_cD: "late.exists_at t cD" and exists_cX: "1 \<le> t \<Longrightarrow> late.exists_at t cX"
  unfolding late.exists_at_def cD_def cX_def sent1_def by auto

lemma safe_E1: "late.safe quorum E1 t \<longleftrightarrow> t = 0"
  unfolding late.safe_def E1_def corrupt1_def using R4 by (auto simp: card_insert_if)

lemma timely_cD: "late.timely quorum 0 E1 cD"
  unfolding late.timely_def using counts_cD exists_cD safe_E1 by blast

lemma late_true: "late.true_entry quorum E1 E \<Longrightarrow> E = E1 \<or> E = E2"
proof (induction rule: late.entries.induct)
  case (entries_next E t c E')
  have c: "late.exists_at t c" "small.counts quorum E c" "late.safe quorum E t" "small.closes c E'"
    using entries_next.hyps unfolding late.timely_def by auto
  have "0 < card (signers c)" using c(2) entries_next.IH R4 unfolding small.counts_def E1_def E2_def by auto
  then obtain m where m: "m \<in> signers c" by (metis card_gt_0_iff ex_in_conv)
  have "(chead c, cdig c) \<in> set (sent1 t (cepoch c) m)" using c(1) m unfolding late.exists_at_def by blast
  then have "cepoch c = 1" "cdig c = D1 \<or> cdig c = X1" unfolding sent1_def by (auto split: if_split_asm)
  moreover have "cdig c \<noteq> X1" using c(4) unfolding small.closes_def X1_def by auto
  ultimately show ?case using c(4) unfolding small.closes_def D1_def E2_def by (cases E') auto
qed simp

lemma late_closed: "late.closed_by quorum E1 0"
  unfolding late.closed_by_def using exists_cD counts_cD closes_cD by blast

lemma late_steady: "late.steady quorum E1"
  unfolding late.steady_def
proof (intro allI impI, elim conjE)
  fix E t assume "late.true_entry quorum E1 E" "late.serves quorum E t"
  then consider "E = E1" "t = 0" | "E = E2" using late_true late_closed unfolding late.serves_def by (metis gr0I)
  then show "late.safe quorum E t"
  proof cases
    case 1 then show ?thesis using safe_E1 by simp
  next
    case 2 then show ?thesis unfolding late.safe_def E2_def corrupt1_def using R4 by simp
  qed
qed

text \<open>The verifier \<open>True\<close> records the hand-off at time 0. The verifier \<open>False\<close> never sees it and accepts the false digest at time 1.\<close>

definition recorded1 :: "bool \<Rightarrow> nat \<Rightarrow> (nat, dig) entry \<Rightarrow> (nat, dig) cert \<Rightarrow> (nat, dig) entry \<Rightarrow> bool" where
  "recorded1 v t E c E' \<longleftrightarrow> v \<and> t = 0 \<and> E = E1 \<and> c = cD \<and> E' = E2"

definition accepted1 :: "bool \<Rightarrow> nat \<Rightarrow> dig \<Rightarrow> nat \<Rightarrow> bool" where
  "accepted1 v t D h \<longleftrightarrow> h = 0 \<and> (v \<and> D = D1 \<or> \<not> v \<and> 1 \<le> t \<and> D = X1)"

interpretation late: followers fst snd bstep hand sent1 corrupt1 UNIV quorum E1 recorded1 accepted1
  by unfold_locales (use exists_cD counts_cD closes_cD in \<open>auto simp: recorded1_def\<close>)

lemma late_V2: "late.V2"
  unfolding late.V2_def
proof (intro ballI allI impI)
  fix v t D h assume "accepted1 v t D h"
  then consider "h = 0" "v" "D = D1" | "h = 0" "\<not> v" "1 \<le> t" "D = X1" unfolding accepted1_def by blast
  then show "(\<exists>E c. late.under_newest v t E c h \<and> D = cdig c) \<or> (\<exists>E E'. late.under_closing v t E E' h \<and> D = start E')"
  proof cases
    case 1
    have "late.under_closing v t E1 E2 h"
      unfolding late.under_closing_def using 1 late.walk_anchor by (auto simp: recorded1_def E1_def E2_def D1_def)
    then show ?thesis using 1 unfolding E2_def by force
  next
    case 2
    have "late.under_newest v t E1 cX h"
      unfolding late.under_newest_def using 2 late.walk_anchor exists_cX counts_cX
      by (auto simp: recorded1_def E1_def cX_def X1_def)
    then show ?thesis using 2 unfolding cX_def by force
  qed
qed

text \<open>The instance is steady, the anchor is true, all follow (V1) and (V2), and contradictory statements are accepted.
  Only (S2) fails: at time 1 the retired roster is no longer safe.\<close>

theorem S2_needed:
  "late.steady quorum E1" "late.true_entry quorum E1 E1" "late.V2"
  "accepted1 True 1 D1 0" "accepted1 False 1 X1 0"
  "small.holds_at D1 0 (\<lambda>b. b = Outcome True)" "small.holds_at X1 0 (\<lambda>b. b = Outcome False)"
  "\<not> late.paper_hypothesis E1"
proof -
  show s: "late.steady quorum E1" "late.true_entry quorum E1 E1" "late.V2"
    using late_steady late.entries_base late_V2 by auto
  show a: "accepted1 True 1 D1 0" "accepted1 False 1 X1 0" unfolding accepted1_def by auto
  show "small.holds_at D1 0 (\<lambda>b. b = Outcome True)" "small.holds_at X1 0 (\<lambda>b. b = Outcome False)"
    unfolding small.holds_at_def D1_def X1_def by auto
  show "\<not> late.paper_hypothesis E1"
  proof
    assume "late.paper_hypothesis E1"
    from late.fence(1)[OF s(3) late.paper_hypothesis_stronger[OF s(2) this] _ a(1) _ a(2)]
    show False unfolding D1_def X1_def by auto
  qed
qed

text \<open>The same instance with verifiers that all record at time 0 and accept nothing else meets every hypothesis of
  Proposition 22, across a hand-off and with the retired roster corrupted afterwards.\<close>

definition recorded2 :: "bool \<Rightarrow> nat \<Rightarrow> (nat, dig) entry \<Rightarrow> (nat, dig) cert \<Rightarrow> (nat, dig) entry \<Rightarrow> bool" where
  "recorded2 v t E c E' \<longleftrightarrow> t = 0 \<and> E = E1 \<and> c = cD \<and> E' = E2"

definition accepted2 :: "bool \<Rightarrow> nat \<Rightarrow> dig \<Rightarrow> nat \<Rightarrow> bool" where
  "accepted2 v t D h \<longleftrightarrow> h = 0 \<and> D = D1"

interpretation good: followers fst snd bstep hand sent1 corrupt1 UNIV quorum E1 recorded2 accepted2
  by unfold_locales (use exists_cD counts_cD closes_cD in \<open>auto simp: recorded2_def\<close>)

theorem proposition_22_satisfiable:
  "good.V2" "late.true_entry quorum E1 E1" "good.paper_hypothesis E1" "late.steady quorum E1" "accepted2 v t D1 0"
proof -
  show "good.V2" unfolding good.V2_def
  proof (intro ballI allI impI)
    fix v t D h assume a: "accepted2 v t D h"
    have "good.under_closing v t E1 E2 h"
      unfolding good.under_closing_def using a good.walk_anchor
      by (auto simp: recorded2_def accepted2_def E1_def E2_def D1_def)
    then show "(\<exists>E c. good.under_newest v t E c h \<and> D = cdig c) \<or> (\<exists>E E'. good.under_closing v t E E' h \<and> D = start E')"
      using a unfolding accepted2_def E2_def by force
  qed
  show "good.paper_hypothesis E1"
    unfolding good.paper_hypothesis_def
  proof (intro ballI allI impI, elim conjE disjE)
    fix v t E c assume "\<exists>E'. recorded2 v t E c E'"
    then show "late.safe quorum E t" using safe_E1 unfolding recorded2_def by auto
  next
    fix v t E c assume "late.true_entry quorum E1 E" "\<exists>h. good.under_newest v t E c h \<and> accepted2 v t (cdig c) h"
    moreover have "E \<noteq> E1" if "\<exists>h. good.under_newest v t E c h \<and> accepted2 v t (cdig c) h"
      using that unfolding good.under_newest_def recorded2_def by blast
    ultimately have "E = E2" using late_true by blast
    then show "late.safe quorum E t" unfolding late.safe_def E2_def corrupt1_def using R4 by simp
  qed
qed (use late_steady late.entries_base in \<open>auto simp: accepted2_def\<close>)

section \<open>A serving roster that nobody in the lane looks at: condition (S1) is needed\<close>

text \<open>Roster 2 is corrupt from the start and signs both outcomes, while epoch 1 was closed without any outcome. No verifier counts
  anything, so (S2) holds.\<close>

definition D0 :: dig where "D0 = ([Hand (2, R4)], None)"
definition Y :: "bool \<Rightarrow> dig" where "Y v = ([Hand (2, R4), Outcome v], Some v)"
definition c0 :: "(nat, dig) cert" where "c0 = Cert 1 G D0 {0, 1, 2}"
definition cY :: "bool \<Rightarrow> (nat, dig) cert" where "cY v = Cert 2 D0 (Y v) {0, 1, 2}"
definition E2' :: "(nat, dig) entry" where "E2' = Entry 2 R4 D0"

definition sent3 :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (dig \<times> dig) list" where
  "sent3 t e m = (if e = 1 then [(G, D0)] else if e = 2 \<and> m \<le> 2 then [(D0, Y True), (D0, Y False)] else [])"

definition corrupt3 :: "nat \<Rightarrow> nat \<Rightarrow> nat set" where
  "corrupt3 t e = (if e = 2 then {0, 1, 2} else {})"

lemma proper_D0: "small.proper_digest 1 G D0"
  unfolding small.proper_digest_def small.epoch_seq_def D0_def using R4(5)
  by (intro exI[of _ "[Hand (2, R4)]"]) auto

interpretation unseen: instance_run fst snd bstep hand sent3 corrupt3
proof
  show "small.follows e (sent3 t e m)" if "m \<notin> corrupt3 t e" for m t e
    using that follows_one[OF proper_D0] follows_none unfolding sent3_def corrupt3_def by (auto split: if_split_asm)
qed (auto simp: sent3_def corrupt3_def)

interpretation unseen: followers fst snd bstep hand sent3 corrupt3 "UNIV :: bool set" quorum E1 "\<lambda>_ _ _ _ _. False" "\<lambda>_ _ _ _. False"
  by unfold_locales auto

theorem S1_needed:
  "unseen.true_entry quorum E1 E1" "unseen.V2" "unseen.paper_hypothesis E1"
  "unseen.own quorum E1 0 E2' (cY True)" "unseen.own quorum E1 0 E2' (cY False)"
  "small.holds_at (cdig (cY True)) 1 (\<lambda>b. b = Outcome True)" "small.holds_at (cdig (cY False)) 1 (\<lambda>b. b = Outcome False)"
proof -
  have "unseen.timely quorum 0 E1 c0"
    unfolding unseen.timely_def unseen.exists_at_def small.counts_def unseen.safe_def
    by (auto simp: c0_def sent3_def E1_def D0_def R4 corrupt3_def strict_prefix_def)
  moreover have "small.closes c0 E2'" unfolding small.closes_def c0_def E2'_def D0_def using R4 by simp
  ultimately have t: "unseen.true_entry quorum E1 E2'" using unseen.entries_next[OF unseen.entries_base] by blast
  have "unseen.own quorum E1 0 E2' (cY v)" for v
    unfolding unseen.own_def unseen.serves_def unseen.exists_at_def small.counts_def using t
    by (cases v) (auto simp: cY_def sent3_def E2'_def D0_def Y_def R4 strict_prefix_def)
  then show "unseen.own quorum E1 0 E2' (cY True)" "unseen.own quorum E1 0 E2' (cY False)" by blast+
  show "small.holds_at (cdig (cY True)) 1 (\<lambda>b. b = Outcome True)" "small.holds_at (cdig (cY False)) 1 (\<lambda>b. b = Outcome False)"
    unfolding small.holds_at_def cY_def Y_def by auto
qed (auto simp: unseen.entries_base unseen.V2_def unseen.paper_hypothesis_def)

section \<open>Entries without the numbers of the roster\<close>

text \<open>\<open>E1s\<close> agrees with the true entry \<open>E1\<close> in the epoch, the members and the closing digest, and states the quorum 1. One corrupt
  member closes it in favour of any roster. \<open>E1\<close> itself is safe for ever and the certificate does not count under it.\<close>

definition E1s :: "(nat, dig) entry" where "E1s = Entry 1 (Roster {0, 1, 2, 3} 1 1) G"
definition Z :: dig where "Z = ([Hand (2, Roster {9} 1 0)], None)"
definition cZ :: "(nat, dig) cert" where "cZ = Cert 1 G Z {0}"

definition sent4 :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (dig \<times> dig) list" where
  "sent4 t e m = (if e = 1 then if m = 0 then [(G, Z)] else [(G, D1)] else [])"

interpretation lonely: instance_run fst snd bstep hand sent4 "\<lambda>_ _. {0}"
  by unfold_locales (use follows_one[OF proper_D1] follows_none in \<open>auto simp: sent4_def\<close>)

theorem numbers_in_the_entry_needed:
  "epoch E1s = epoch E1" "members (roster E1s) = members (roster E1)" "start E1s = start E1"
  "lonely.safe quorum E1 t" "lonely.exists_at t cZ" "small.counts quorum E1s cZ" "\<not> small.counts quorum E1 cZ"
  "small.closes cZ (Entry 2 (Roster {9} 1 0) Z)"
  unfolding E1s_def E1_def lonely.safe_def lonely.exists_at_def small.counts_def small.closes_def cZ_def Z_def sent4_def
    wf_roster_def R4_def by (auto simp: strict_prefix_def)

section \<open>Proposition 23(a): a verifier that starts from what it has recorded\<close>

text \<open>Nobody is corrupt here, in any roster and at any time. A stranger's record names the anchor \<open>S1\<close>: epoch 1, as in \<open>E1\<close>, with a roster of
  the stranger's. That roster hands off to \<open>S2\<close>, whose roster certifies the other outcome.\<close>

definition Rs :: "nat \<Rightarrow> nat roster" where "Rs k = Roster {k} 1 0"
definition T1 :: dig where "T1 = ([Outcome True], Some True)"
definition Z1 :: dig where "Z1 = ([Hand (2, Rs 11)], None)"
definition Z2 :: dig where "Z2 = ([Hand (2, Rs 11), Outcome False], Some False)"
definition S1 :: "(nat, dig) entry" where "S1 = Entry 1 (Rs 10) G"
definition S2 :: "(nat, dig) entry" where "S2 = Entry 2 (Rs 11) Z1"
definition cT1 :: "(nat, dig) cert" where "cT1 = Cert 1 G T1 {0, 1, 2}"
definition cZ1 :: "(nat, dig) cert" where "cZ1 = Cert 1 G Z1 {10}"
definition cZ2 :: "(nat, dig) cert" where "cZ2 = Cert 2 Z1 Z2 {11}"

lemma Rs: "wf_roster (Rs k)" "members (Rs k) = {k}" "quorum (Rs k) = 1"
  unfolding Rs_def wf_roster_def by auto

definition sent5 :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (dig \<times> dig) list" where
  "sent5 t e m = (if e = 1 \<and> m \<le> 3 then [(G, T1)] else if e = 1 \<and> m = 10 then [(G, Z1)] else if e = 2 \<and> m = 11 then [(Z1, Z2)] else [])"

lemma proper_5: "small.proper_digest 1 G T1" "small.proper_digest 1 G Z1" "small.proper_digest 2 Z1 Z2"
proof -
  show "small.proper_digest 1 G T1" unfolding small.proper_digest_def small.epoch_seq_def T1_def
    by (intro exI[of _ "[Outcome True]"]) auto
  show "small.proper_digest 1 G Z1" unfolding small.proper_digest_def small.epoch_seq_def Z1_def using Rs(1)
    by (intro exI[of _ "[Hand (2, Rs 11)]"]) auto
  show "small.proper_digest 2 Z1 Z2" unfolding small.proper_digest_def small.epoch_seq_def Z1_def Z2_def
    by (intro exI[of _ "[Outcome False]"]) auto
qed

interpretation strange: instance_run fst snd bstep hand sent5 "\<lambda>_ _. {}"
  by unfold_locales (use follows_one[OF proper_5(1)] follows_one[OF proper_5(2)] follows_one[OF proper_5(3)] follows_none in \<open>auto simp: sent5_def\<close>)

text \<open>The verifier \<open>False\<close> has recorded the stranger's hand-off in the stranger's lane, the verifier \<open>True\<close> has not.\<close>

definition recorded5 :: "bool \<Rightarrow> nat \<Rightarrow> (nat, dig) entry \<Rightarrow> (nat, dig) cert \<Rightarrow> (nat, dig) entry \<Rightarrow> bool" where
  "recorded5 v t E c E' \<longleftrightarrow> \<not> v \<and> t = 0 \<and> E = S1 \<and> c = cZ1 \<and> E' = S2"

definition accepted5 :: "bool \<Rightarrow> nat \<Rightarrow> dig \<Rightarrow> nat \<Rightarrow> bool" where
  "accepted5 v t D h \<longleftrightarrow> 1 \<le> t \<and> (v \<and> D = T1 \<and> h = 0 \<or> \<not> v \<and> D = Z2 \<and> h = 1)"

lemma strange_certs: "strange.exists_at t cZ1" "strange.exists_at t cZ2" "strange.exists_at t cT1"
  "small.counts quorum S1 cZ1" "small.counts quorum S2 cZ2" "small.counts quorum E1 cT1" "small.closes cZ1 S2"
  unfolding strange.exists_at_def small.counts_def small.closes_def
  by (auto simp: cZ1_def cZ2_def cT1_def S1_def S2_def E1_def T1_def Z1_def Z2_def sent5_def Rs R4 strict_prefix_def)

interpretation strange: followers fst snd bstep hand sent5 "\<lambda>_ _. {}" UNIV quorum E1 recorded5 accepted5
  by unfold_locales (use strange_certs in \<open>auto simp: recorded5_def\<close>)

text \<open>The two old ways to choose where to start, for a verifier \<open>v\<close> at time \<open>t\<close>. \<open>newest_recorded\<close>: the entry with the greatest epoch among those it has recorded in
  any lane, and the anchor if it has recorded none. \<open>same_epoch\<close>: the end of any sequence of recorded successors with an entry of the anchor's epoch, and of the
  anchor's own if there is no other.\<close>

definition known5 :: "bool \<Rightarrow> nat \<Rightarrow> (nat, dig) entry \<Rightarrow> bool" where
  "known5 v t E \<longleftrightarrow> E = E1 \<or> (\<exists>t0 \<le> t. \<exists>E0 c. recorded5 v t0 E0 c E)"

definition newest_recorded :: "bool \<Rightarrow> nat \<Rightarrow> (nat, dig) entry \<Rightarrow> bool" where
  "newest_recorded v t E \<longleftrightarrow> known5 v t E \<and> (\<forall>E'. known5 v t E' \<longrightarrow> epoch E' \<le> epoch E)"

definition same_epoch :: "bool \<Rightarrow> nat \<Rightarrow> (nat, dig) entry \<Rightarrow> bool" where
  "same_epoch v t E \<longleftrightarrow> (\<exists>E0. epoch E0 = epoch E1 \<and> (\<lambda>X Y. \<exists>t0 \<le> t. \<exists>c. recorded5 v t0 X c Y)\<^sup>*\<^sup>* E0 E)
     \<and> (\<nexists>t0 c E'. t0 \<le> t \<and> recorded5 v t0 E c E')"

theorem proposition_23a:
  "strange.true_entry quorum E1 E1" "strange.steady quorum E1"
  "\<And>E t. strange.true_entry quorum E1 E \<Longrightarrow> strange.safe quorum E t"
  "accepted5 v t D h \<Longrightarrow> \<exists>E c. newest_recorded v t E \<and> same_epoch v t E \<and> strange.exists_at t c \<and> small.counts quorum E c
     \<and> D = cdig c \<and> length (fst (start E)) \<le> h \<and> h < length (fst D)"
  "accepted5 True 1 T1 0" "accepted5 False 1 Z2 1"
  "small.holds_at T1 0 (\<lambda>b. b = Outcome True)" "small.holds_at Z2 1 (\<lambda>b. b = Outcome False)" "\<not> strange.V2"
proof -
  have t: "E = E1" if "strange.true_entry quorum E1 E" for E
    using that
  proof (induction rule: strange.entries.induct)
    case (entries_next E t c E')
    then have c: "strange.exists_at t c" "small.counts quorum E1 c" "small.closes c E'" unfolding strange.timely_def by auto
    then have "0 < card (signers c)" "signers c \<subseteq> {0, 1, 2, 3}" unfolding small.counts_def E1_def by (auto simp: R4)
    then have ne: "signers c \<noteq> {}" "signers c \<subseteq> {0, 1, 2, 3}" by (auto simp: card_gt_0_iff)
    then obtain m where m: "m \<in> signers c" by blast
    then have "m \<le> 3" using ne(2) by auto
    have "(chead c, cdig c) \<in> set (sent5 t (cepoch c) m)" using c(1) m unfolding strange.exists_at_def by blast
    then have "cdig c = T1" using \<open>m \<le> 3\<close> unfolding sent5_def by (auto split: if_split_asm)
    then show ?case using c(3) unfolding small.closes_def T1_def by simp
  qed simp
  show s: "strange.true_entry quorum E1 E \<Longrightarrow> strange.safe quorum E t" for E t
    using t[of E] unfolding strange.safe_def by (simp add: E1_def R4)
  then show "strange.steady quorum E1" unfolding strange.steady_def by blast
  show a: "accepted5 True 1 T1 0" "accepted5 False 1 Z2 1" unfolding accepted5_def by auto
  show h: "small.holds_at T1 0 (\<lambda>b. b = Outcome True)" "small.holds_at Z2 1 (\<lambda>b. b = Outcome False)"
    unfolding small.holds_at_def T1_def Z2_def by auto
  show "\<exists>E c. newest_recorded v t E \<and> same_epoch v t E \<and> strange.exists_at t c \<and> small.counts quorum E c
     \<and> D = cdig c \<and> length (fst (start E)) \<le> h \<and> h < length (fst D)" if "accepted5 v t D h"
  proof (cases v)
    case True
    then have "newest_recorded v t E1" "same_epoch v t E1" unfolding newest_recorded_def known5_def same_epoch_def recorded5_def by auto
    then show ?thesis using that True strange_certs(3,6) unfolding accepted5_def
      by (intro exI[of _ E1] exI[of _ cT1]) (auto simp: cT1_def E1_def T1_def)
  next
    case False
    then have "newest_recorded v t S2" unfolding newest_recorded_def known5_def recorded5_def by (auto simp: S2_def E1_def)
    moreover have "\<exists>t0 \<le> t. \<exists>c. recorded5 v t0 S1 c S2" using False unfolding recorded5_def by auto
    then have "same_epoch v t S2" unfolding same_epoch_def using False
      by (intro conjI exI[of _ S1]) (auto simp: recorded5_def S1_def S2_def E1_def)
    ultimately show ?thesis using that False strange_certs(2,5) unfolding accepted5_def
      by (intro exI[of _ S2] exI[of _ cZ2]) (auto simp: cZ2_def S2_def Z1_def Z2_def)
  qed
  show "\<not> strange.V2"
  proof
    assume V: "strange.V2"
    have w: "strange.walk False t E \<Longrightarrow> E = E1" for t E
      by (induction rule: strange.walk.induct) (auto simp: recorded5_def S1_def E1_def Rs_def R4_def)
    have "(\<exists>E c. strange.under_newest False 1 E c 1 \<and> Z2 = cdig c) \<or> (\<exists>E E'. strange.under_closing False 1 E E' 1 \<and> Z2 = start E')"
      using V a(2) unfolding strange.V2_def by blast
    then show False
    proof (elim disjE exE conjE)
      fix E c assume u: "strange.under_newest False 1 E c 1" "Z2 = cdig c"
      then have "small.counts quorum E1 c" "strange.exists_at 1 c" using w unfolding strange.under_newest_def by auto
      then have "0 < card (signers c)" "cepoch c = 1" "strange.exists_at 1 c" unfolding small.counts_def E1_def by (auto simp: R4)
      then have "signers c \<noteq> {}" by (auto simp: card_gt_0_iff)
      then obtain m where "m \<in> signers c" by blast
      then have "(chead c, cdig c) \<in> set (sent5 1 1 m)" using \<open>cepoch c = 1\<close> \<open>strange.exists_at 1 c\<close> unfolding strange.exists_at_def by metis
      then show False using u(2) unfolding sent5_def T1_def Z1_def Z2_def by (auto split: if_split_asm)
    next
      fix E E' assume u: "strange.under_closing False 1 E E' 1"
      then obtain t0 c where "strange.walk False 1 E" "recorded5 False t0 E c E'" unfolding strange.under_closing_def by blast
      then have "E = E1" "E = S1" using w[of 1 E] by (simp_all add: recorded5_def)
      then have "E1 = S1" by simp
      then show False by (simp add: S1_def E1_def Rs_def R4_def)
    qed
  qed
qed (use strange.entries_base in auto)

section \<open>Proposition 23(b): a fixed number of signers\<close>

text \<open>\<open>F\<close> asks for three signers, the quorum of the roster at the anchor. The next roster has ten members, quorum seven, and withstands three. Three of
  its members are corrupt, for ever as many as it may have.\<close>

definition R10 :: "nat roster" where "R10 = Roster {0..<10} 7 3"
definition W1 :: dig where "W1 = ([Outcome True, Hand (2, R10)], Some True)"
definition W2 :: dig where "W2 = ([Outcome True, Hand (2, R10), Outcome False], Some False)"
definition B2 :: "(nat, dig) entry" where "B2 = Entry 2 R10 W1"
definition cW1 :: "(nat, dig) cert" where "cW1 = Cert 1 G W1 {0, 1, 2}"
definition cW2 :: "(nat, dig) cert" where "cW2 = Cert 2 W1 W2 {0, 1, 2}"

definition sent6 :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (dig \<times> dig) list" where
  "sent6 t e m = (if e = 1 then [(G, W1)] else if e = 2 \<and> m \<le> 2 then [(W1, W2)] else [])"
definition corrupt6 :: "nat \<Rightarrow> nat \<Rightarrow> nat set" where
  "corrupt6 t e = (if e = 2 then {0, 1, 2} else {})"

lemma R10: "wf_roster R10" "members R10 = {0..<10}" "bound R10 = 3" "quorum R10 = 7"
  unfolding R10_def wf_roster_def by auto

lemma proper_W1: "small.proper_digest 1 G W1"
  unfolding small.proper_digest_def small.epoch_seq_def W1_def using R10(1)
  by (intro exI[of _ "[Outcome True, Hand (2, R10)]"]) auto

interpretation grown: instance_run fst snd bstep hand sent6 corrupt6
  by unfold_locales (use follows_one[OF proper_W1] follows_none in \<open>auto simp: sent6_def corrupt6_def split: if_split_asm\<close>)

definition recorded6 :: "bool \<Rightarrow> nat \<Rightarrow> (nat, dig) entry \<Rightarrow> (nat, dig) cert \<Rightarrow> (nat, dig) entry \<Rightarrow> bool" where
  "recorded6 v t E c E' \<longleftrightarrow> t = 0 \<and> E = E1 \<and> c = cW1 \<and> E' = B2"
definition accepted6 :: "bool \<Rightarrow> nat \<Rightarrow> dig \<Rightarrow> nat \<Rightarrow> bool" where
  "accepted6 v t D h \<longleftrightarrow> (v \<and> D = W1 \<and> h = 0 \<or> \<not> v \<and> D = W2 \<and> h = 2)"

abbreviation three :: "nat rule" where "three \<equiv> \<lambda>_. 3"

lemma grown_certs: "grown.exists_at t cW1" "grown.exists_at t cW2" "small.counts three E1 cW1" "small.counts three B2 cW2" "small.closes cW1 B2"
  unfolding grown.exists_at_def small.counts_def small.closes_def
  by (auto simp: cW1_def cW2_def B2_def E1_def W1_def W2_def sent6_def R10 R4 strict_prefix_def)

interpretation grown: followers fst snd bstep hand sent6 corrupt6 UNIV three E1 recorded6 accepted6
  by unfold_locales (use grown_certs in \<open>auto simp: recorded6_def\<close>)

theorem proposition_23b_grows:
  "three (roster E1) = quorum (roster E1)" "\<not> proper_rule three"
  "card (corrupt6 t (epoch E1) \<inter> members (roster E1)) \<le> bound (roster E1)" "card (corrupt6 t (epoch B2) \<inter> members (roster B2)) \<le> bound (roster B2)"
  "grown.safe quorum E1 t" "grown.safe quorum B2 t" "grown.true_entry three E1 B2" "grown.V2"
  "accepted6 True 0 W1 0" "accepted6 False 0 W2 2"
  "small.holds_at W1 0 (\<lambda>b. b = Outcome True)" "small.holds_at W2 2 (\<lambda>b. b = Outcome False)"
proof -
  show "three (roster E1) = quorum (roster E1)" by (simp add: E1_def R4)
  show "\<not> proper_rule three" unfolding proper_rule_def using R10(1,4) by (intro notI) (drule spec[of _ R10], simp)
  have c: "{0, 1, 2} \<inter> {0..<10} = {0, 1, 2 :: nat}" by auto
  show "card (corrupt6 t (epoch E1) \<inter> members (roster E1)) \<le> bound (roster E1)" "card (corrupt6 t (epoch B2) \<inter> members (roster B2)) \<le> bound (roster B2)"
    "grown.safe quorum E1 t" "grown.safe quorum B2 t"
    unfolding grown.safe_def corrupt6_def E1_def B2_def by (simp_all add: R4 R10 c)
  have "grown.timely three 0 E1 cW1" unfolding grown.timely_def grown.safe_def corrupt6_def using grown_certs by (simp add: E1_def R4)
  then show "grown.true_entry three E1 B2" using grown.entries_next[OF grown.entries_base] grown_certs(5) by blast
  show "grown.V2" unfolding grown.V2_def
  proof (intro ballI allI impI)
    fix v t D h assume "accepted6 v t D h"
    then consider "D = W1" "h = 0" | "D = W2" "h = 2" unfolding accepted6_def by blast
    then show "(\<exists>E c. grown.under_newest v t E c h \<and> D = cdig c) \<or> (\<exists>E E'. grown.under_closing v t E E' h \<and> D = start E')"
    proof cases
      case 1
      have "grown.under_closing v t E1 B2 h"
        unfolding grown.under_closing_def using 1 grown.walk_anchor by (auto simp: recorded6_def E1_def B2_def W1_def)
      then show ?thesis using 1 by (intro disjI2 exI[of _ E1] exI[of _ B2]) (simp add: B2_def)
    next
      case 2
      have "grown.walk v t B2" by (rule grown.walk_next[OF grown.walk_anchor, of _ 0 cW1]) (auto simp: recorded6_def)
      then have "grown.under_newest v t B2 cW2 h"
        unfolding grown.under_newest_def using 2 grown_certs by (auto simp: recorded6_def E1_def B2_def cW2_def W1_def W2_def)
      then show ?thesis using 2 by (intro disjI1 exI[of _ B2] exI[of _ cW2]) (simp add: cW2_def)
    qed
  qed
  show "accepted6 True 0 W1 0" "accepted6 False 0 W2 2" unfolding accepted6_def by auto
  show "small.holds_at W1 0 (\<lambda>b. b = Outcome True)" "small.holds_at W2 2 (\<lambda>b. b = Outcome False)"
    unfolding small.holds_at_def W1_def W2_def by auto
qed

text \<open>The other half: a roster smaller than the number has no certificate at all.\<close>

theorem proposition_23b_shrinks:
  "size_of (roster E) < k \<Longrightarrow> \<not> small.counts (\<lambda>_. k) E c"
  unfolding small.counts_def using card_mono[of "members (roster E)" "signers c"] by auto

section \<open>A digest that adds no block\<close>

text \<open>With \<open>D = H\<close> allowed, an honest member can sign two digests that both have a hand-off to epoch \<open>e + 1\<close> in the last block. Here the last
  block of \<open>H\<close>, made by an unsafe roster of epoch 1, names epoch 3. The member of epoch 2 signs \<open>H\<close> and later its own closing digest.\<close>

definition H1 :: dig where "H1 = ([Hand (3, R4)], None)"
definition H2 :: dig where "H2 = ([Hand (3, R4), Hand (3, R4)], None)"

theorem proper_extension_needed:
  "small.epoch_seq 2 (length (fst H1)) (snd H1) [] (snd H1)" "small.proper_digest 2 H1 H2"
  "(3, R4) \<in> hand (last (fst H1))" "(3, R4) \<in> hand (last (fst H2))" "H1 \<noteq> H2"
  "small.follows 2 [(H1, H2)]" "small.guilty 2 {(H1, H1), (H1, H2)}"
proof -
  show p: "small.proper_digest 2 H1 H2"
    unfolding small.proper_digest_def small.epoch_seq_def H1_def H2_def using R4(5)
    by (intro exI[of _ "[Hand (3, R4)]"]) (auto simp: numeral_3_eq_3 numeral_2_eq_2)
  show "small.follows 2 [(H1, H2)]" using follows_one[OF p] .
  show "small.guilty 2 {(H1, H1), (H1, H2)}"
    by (rule small.guilty_past_hand_off) (auto simp: H1_def H2_def)
qed (auto simp: small.epoch_seq_def H1_def H2_def)

end
