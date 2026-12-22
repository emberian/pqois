(* The rules about one object under the machine with confirmations: what a transaction can do to it, the life of a confirmation, the fail on a free object, refusals. *)
theory Confirm_Rules
  imports Confirm_Machine
begin

context lane_machine
begin

text \<open>The requests of the lane \<open>F\<close>.\<close>

definition of_lane :: "('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> ('x, 'm, 'd, 'o, 'w) request \<Rightarrow> bool" where
  "of_lane F r \<longleftrightarrow> r = Forget F \<or> emits r = Some (Locked F) \<or> emits r = Some (Confirmed F) \<or> emits r = Some (Out F)
     \<or> (\<exists>oc. emits r \<in> {Some (In F oc), Some (Exited F oc), Some (Decided F oc), Some (Endorsed F oc)})"

section \<open>Theorem 10(ii): one object, given up only by a commit\<close>

theorem theorem_10_ii_one_object:
  "\<lbrakk>exec I h s r = Some s'; of_lane F r; x \<noteq> obj F I\<rbrakk> \<Longrightarrow> objects s' x = objects s x"
  unfolding of_lane_def by (cases r) (auto simp: exec_simps split: if_split_asm)

theorem theorem_10_ii_given_up:
  "\<lbrakk>exec I h s r = Some s'; of_lane F r; owner (objects s' x) \<noteq> owner (objects s x)\<rbrakk>
     \<Longrightarrow> x = obj F I \<and> (emits r = Some (In F Com) \<or> emits r = Some (Exited F Com))"
  unfolding of_lane_def by (cases r) (auto simp: exec_simps split: if_split_asm)

text \<open>What holds of every lock on a chain that starts without one.\<close>

definition locks_ok :: "'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> bool" where
  "locks_ok I s \<longleftrightarrow> (\<forall>x F. lock (objects s x) = Some F \<longrightarrow> x = obj F I \<and> version (objects s x) = ver F I
     \<and> owner (objects s x) \<in> signed F \<and> wf_founding F \<and> I \<in> set (parts F))"

lemma lock_origin:
  assumes "exec I h s r = Some s'" "lock (objects s' x) = Some F"
  shows "lock (objects s x) = Some F \<and> version (objects s' x) = version (objects s x) \<and> owner (objects s' x) = owner (objects s x)
     \<or> x = obj F I \<and> version (objects s' x) = ver F I \<and> owner (objects s' x) \<in> signed F \<and> wf_founding F \<and> I \<in> set (parts F)"
proof (cases r)
  case (Lock G) then show ?thesis using assms by (cases "x = obj G I") (auto simp: Let_def split: if_split_asm)
next
  case (Confirm G \<Lambda>) then show ?thesis using assms by (cases "x = obj G I") (auto simp: Let_def split: if_split_asm)
next
  case (Apply G oc \<Phi>) then show ?thesis using assms by (cases "x = obj G I") (auto simp: exec_simps split: if_split_asm)
next
  case (Freeze G) then show ?thesis using assms by (cases "x = obj G I") (auto simp: Let_def split: if_split_asm)
next
  case (Exit G oc \<Omega> \<Delta>) then show ?thesis using assms by (cases "x = obj G I") (auto simp: exec_simps split: if_split_asm)
next
  case (Operate y w) then show ?thesis using assms by (cases "x = y") (auto simp: Let_def split: if_split_asm)
qed (use assms in \<open>auto split: if_split_asm\<close>)

lemma locks_ok_step:
  assumes "exec I h s r = Some s'" "locks_ok I s"
  shows "locks_ok I s'"
  unfolding locks_ok_def
proof (intro allI impI)
  fix x F assume l: "lock (objects s' x) = Some F"
  show "x = obj F I \<and> version (objects s' x) = ver F I \<and> owner (objects s' x) \<in> signed F \<and> wf_founding F \<and> I \<in> set (parts F)"
    using lock_origin[OF assms(1) l]
  proof
    assume o: "lock (objects s x) = Some F \<and> version (objects s' x) = version (objects s x) \<and> owner (objects s' x) = owner (objects s x)"
    then have "x = obj F I \<and> version (objects s x) = ver F I \<and> owner (objects s x) \<in> signed F \<and> wf_founding F \<and> I \<in> set (parts F)"
      using assms(2) unfolding locks_ok_def by blast
    then show ?thesis using o by (metis (no_types))
  qed
qed

lemma locks_ok_rseq: "\<lbrakk>rseq I s l s'; locks_ok I s\<rbrakk> \<Longrightarrow> locks_ok I s'"
  by (induction rule: rseq.induct) (auto intro: locks_ok_step)

text \<open>An object is given up only if its owner has signed the record.\<close>

theorem theorem_10_ii_signed:
  assumes "locks_ok I s" "exec I h s r = Some s'" "emits r = Some (In F Com) \<or> emits r = Some (Exited F Com)"
  shows "owner (objects s (obj F I)) \<in> signed F"
proof -
  have "lock (objects s (obj F I)) = Some F" using assms(2,3) by (cases r) (auto simp: Let_def split: if_split_asm)
  then show ?thesis using assms(1) unfolding locks_ok_def by blast
qed

section \<open>The life of a confirmation\<close>

abbreviation confirmed_for :: "'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> bool" where
  "confirmed_for I F s \<equiv> lock (objects s (obj F I)) = Some F \<and> confirmed (objects s (obj F I))"

text \<open>A confirmed lock comes from a \<open>Confirm\<close>, and stays confirmed until the transaction is applied.\<close>

lemma confirm_step_at:
  assumes "exec I h s r = Some s'" "lock (objects s' x) = Some F" "confirmed (objects s' x)"
  shows "lock (objects s x) = Some F \<and> confirmed (objects s x) \<or> (\<exists>\<Lambda>. r = Confirm F \<Lambda>)"
proof (cases r)
  case (Lock G) then show ?thesis using assms by (cases "x = obj G I") (auto simp: Let_def split: if_split_asm)
next
  case (Confirm G \<Lambda>) then show ?thesis using assms by (cases "x = obj G I") (auto simp: Let_def split: if_split_asm)
next
  case (Apply G oc \<Phi>) then show ?thesis using assms by (cases "x = obj G I") (auto simp: exec_simps split: if_split_asm)
next
  case (Freeze G) then show ?thesis using assms by (cases "x = obj G I") (auto simp: Let_def split: if_split_asm)
next
  case (Exit G oc \<Omega> \<Delta>) then show ?thesis using assms by (cases "x = obj G I") (auto simp: exec_simps split: if_split_asm)
next
  case (Operate y w) then show ?thesis using assms by (cases "x = y") (auto simp: Let_def split: if_split_asm)
qed (use assms in \<open>auto split: if_split_asm\<close>)

lemma confirmed_step_at:
  assumes "exec I h s r = Some s'" "lock (objects s x) = Some F" "confirmed (objects s x)"
  shows "lock (objects s' x) = Some F \<and> confirmed (objects s' x) \<or> (\<exists>oc. emits r = Some (In F oc) \<or> emits r = Some (Exited F oc))"
proof (cases r)
  case (Lock G) then show ?thesis using assms by (cases "x = obj G I") (auto simp: Let_def split: if_split_asm)
next
  case (Confirm G \<Lambda>) then show ?thesis using assms by (cases "x = obj G I") (auto simp: Let_def split: if_split_asm)
next
  case (Apply G oc \<Phi>) then show ?thesis using assms by (cases "x = obj G I") (auto simp: exec_simps split: if_split_asm)
next
  case (Freeze G) then show ?thesis using assms by (cases "x = obj G I") (auto simp: Let_def split: if_split_asm)
next
  case (Exit G oc \<Omega> \<Delta>) then show ?thesis using assms by (cases "x = obj G I") (auto simp: exec_simps split: if_split_asm)
next
  case (Operate y w) then show ?thesis using assms by (cases "x = y") (auto simp: Let_def split: if_split_asm)
qed (use assms in \<open>auto split: if_split_asm\<close>)

lemmas confirm_step = confirm_step_at[where x = "obj F I" and F = F for F I]
lemmas confirmed_step = confirmed_step_at[where x = "obj F I" and F = F for F I]

lemma confirm_origin:
  "\<lbrakk>rseq I s l s'; confirmed_for I F s'\<rbrakk> \<Longrightarrow> confirmed_for I F s \<or> (\<exists>h \<Lambda>. (h, Confirm F \<Lambda>) \<in> set l)"
proof (induction rule: rseq.induct)
  case (rseq_cons h s r s1 l s2)
  from rseq_cons.IH[OF rseq_cons.prems] show ?case
  proof
    assume "confirmed_for I F s1"
    from confirm_step[OF rseq_cons.hyps(1)] this show ?thesis by (metis list.set_intros(1))
  next
    assume "\<exists>h \<Lambda>. (h, Confirm F \<Lambda>) \<in> set l" then show ?thesis by (metis list.set_intros(2))
  qed
qed simp

lemma confirmed_stays:
  "\<lbrakk>rseq I s l s'; confirmed_for I F s\<rbrakk> \<Longrightarrow> confirmed_for I F s'
     \<or> (\<exists>(h, r) \<in> set l. \<exists>oc. emits r = Some (In F oc) \<or> emits r = Some (Exited F oc))"
proof (induction rule: rseq.induct)
  case (rseq_cons h s r s1 l s2)
  from confirmed_step[OF rseq_cons.hyps(1)] rseq_cons.prems
  have "confirmed_for I F s1 \<or> (\<exists>oc. emits r = Some (In F oc) \<or> emits r = Some (Exited F oc))" by blast
  then show ?case
  proof
    assume "confirmed_for I F s1" then show ?thesis using rseq_cons.IH by (metis (no_types, lifting) list.set_intros(2))
  next
    assume "\<exists>oc. emits r = Some (In F oc) \<or> emits r = Some (Exited F oc)" then show ?thesis by simp
  qed
qed simp

text \<open>Without the cooperative termination an object locked for \<open>F\<close> is not frozen, and \<open>F\<close> is not refused.\<close>

definition unfrozen :: "'x \<Rightarrow> ('x, 'm, 'd, 'o, 'w) founding \<Rightarrow> ('x, 'm, 'd, 'o, 'w) lane_state \<Rightarrow> bool" where
  "unfrozen I F s \<longleftrightarrow> (lock (objects s (obj F I)) = Some F \<longrightarrow> \<not> frozen (objects s (obj F I)) \<and> F \<notin> refused s)"

lemma unfrozen_step:
  assumes e: "exec I h s r = Some s'" and n: "\<not> may_exit F" and u: "unfrozen I F s"
  shows "unfrozen I F s'"
proof -
  have m: "G \<noteq> F" if "r = Freeze G" for G using e n that by (auto simp: Let_def split: if_split_asm)
  have ref: "F \<in> refused s' \<Longrightarrow> F \<in> refused s"
    using e m by (cases r) (auto simp: exec_simps split: if_split_asm)
  from exec_object[OF e, of "obj F I"] show ?thesis
  proof (elim disjE, goal_cases)
    case 1 then show ?case using u ref unfolding unfrozen_def by auto
  next
    case 2
    then obtain G where "G \<notin> refused s" "lock (objects s' (obj F I)) = Some G" "\<not> frozen (objects s' (obj F I))" by blast
    then show ?case using ref unfolding unfrozen_def by simp blast
  next
    case 3 then show ?case unfolding unfrozen_def by auto
  next
    case 4
    then obtain G where G: "r = Freeze G" "lock (objects s (obj F I)) = Some G" "objects s' (obj F I) = (objects s (obj F I))\<lparr>frozen := True\<rparr>" by blast
    then show ?case using m[OF G(1)] unfolding unfrozen_def by simp
  next
    case 5 then show ?case using u ref unfolding unfrozen_def by (elim exE conjE) auto
  next
    case 6 then show ?case unfolding unfrozen_def by (elim exE conjE) simp
  qed
qed

lemma unfrozen_rseq: "\<lbrakk>rseq I s l s'; \<not> may_exit F; unfrozen I F s\<rbrakk> \<Longrightarrow> unfrozen I F s'"
  by (induction rule: rseq.induct) (blast intro: unfrozen_step)+

section \<open>Fail on a free object, and records that have gone stale\<close>

text \<open>An application on an object that is not locked is a fail, of a record that the present owner has signed, below the height \<open>a\<close>, at the very version that
  the record names. It moves the version and changes nothing else.\<close>

theorem fail_on_free:
  assumes "exec I h s (Apply F oc \<Phi>) = Some s'" "lock (objects s (obj F I)) \<noteq> Some F"
  shows "oc = Fail \<and> owner (objects s (obj F I)) \<in> signed F \<and> h < last_lock F I \<and> version (objects s (obj F I)) = ver F I
    \<and> objects s' (obj F I) = (objects s (obj F I))\<lparr>version := Suc (ver F I), lock := None, frozen := False, confirmed := False\<rparr>"
  using assms by (auto simp: exec_simps split: if_split_asm)

text \<open>So a record that has not locked the object does nothing to it if the owner has not signed it, from height \<open>a\<close> on, and once the version has been
  used, whatever for.\<close>

theorem no_effect:
  assumes "exec I h s r = Some s'" "of_lane F r" "lock (objects s (obj F I)) \<noteq> Some F"
    and "owner (objects s (obj F I)) \<notin> signed F \<or> last_lock F I \<le> h \<or> version (objects s (obj F I)) \<noteq> ver F I"
  shows "objects s' = objects s"
  using assms unfolding of_lane_def by (cases r) (auto simp: exec_simps split: if_split_asm)

text \<open>Proposition 8(b), first claim, for the rest of the chain.\<close>

theorem proposition_8b_stale:
  assumes "rseq I s l s'" "lock (objects s (obj F I)) \<noteq> Some F" "\<forall>x \<in> set l. last_lock F I \<le> fst x"
    and "l = l1 @ (h, r) # l2" "rseq I s l1 s1" "exec I h s1 r = Some s2" "of_lane F r"
  shows "objects s2 = objects s1"
proof -
  have "lock (objects s1 (obj F I)) \<noteq> Some F"
    using assms(5,2) \<open>\<forall>x \<in> set l. last_lock F I \<le> fst x\<close>[unfolded assms(4)]
  proof (induction rule: rseq.induct)
    case (rseq_cons h s r s' l s'')
    have "lock (objects s' (obj F I)) \<noteq> Some F"
      using exec_object[OF rseq_cons.hyps(1), of "obj F I"] rseq_cons.prems by auto
    then show ?case using rseq_cons.IH rseq_cons.prems by simp
  qed simp
  then show ?thesis using no_effect[OF assms(6,7)] assms(3) unfolding assms(4) by auto
qed

section \<open>Refusals\<close>

text \<open>After \<open>Out(F)\<close> the property \<open>gone\<close> holds in every later state of the chain, and in a state that has it the record neither locks nor applies. The refusal in
  the dictionary may meanwhile be dropped by \<open>Forget\<close>, whose guard is that the object has passed the version or the height has reached \<open>a\<close>.\<close>

lemma gone_blocks:
  assumes "gone I F h s"
  shows "exec I h s (Lock F) = None" "exec I h s (Apply F oc \<Phi>) = None"
  using assms unfolding gone_def by (auto simp: Let_def)

theorem refusal_invariant:
  assumes "exec I k s r = Some s1" "emits r = Some (Out F)" "rseq I s1 l s2" "sorted (map fst l)" "\<forall>x \<in> set l. k \<le> fst x \<and> fst x \<le> n" "k \<le> n"
  shows "gone I F n s2" "exec I n s2 (Lock F) = None" "exec I n s2 (Apply F oc \<Phi>) = None"
proof -
  show "gone I F n s2"
    by (rule guards_upto[OF assms(3) guards_gone gone_after[OF assms(1,2)] assms(4,5,6)]) (auto simp: gone_def)
  then show "exec I n s2 (Lock F) = None" "exec I n s2 (Apply F oc \<Phi>) = None" using gone_blocks by blast+
qed

text \<open>The refusal itself is still there as long as it matters: the lock is not of \<open>F\<close>, the version is not passed and the height is below \<open>a\<close>.\<close>

theorem refusal_kept_while_needed:
  "\<lbrakk>gone I F n s; lock (objects s (obj F I)) \<noteq> Some F; vers_at I F s \<le> ver F I; n < last_lock F I\<rbrakk> \<Longrightarrow> F \<in> refused s"
  unfolding gone_def by auto

text \<open>The rule that is needed (row E7). A record names the next version and is refused. Another operation moves the object to that version. The old record
  cannot lock; if the refusal were dropped with the change of version, it could.\<close>

theorem refusal_dropped_early:
  assumes "wf_founding F" "I \<in> set (parts F)" "may_exit F" "lock (objects s (obj F I)) = None"
    and "ver F I = Suc (version (objects s (obj F I)))" "consumer s (obj F I) (ver F I) \<noteq> Some (Some F)"
    and "w \<in> signed F" "Suc (Suc h) < last_lock F I"
  shows "\<exists>s1 s2 s3. exec I h s (Freeze F) = Some s1 \<and> exec I (Suc h) s1 (Operate (obj F I) w) = Some s2
     \<and> exec I (Suc (Suc h)) s2 (Lock F) = None \<and> exec I (Suc (Suc h)) (s2\<lparr>refused := refused s2 - {F}\<rparr>) (Lock F) = Some s3
     \<and> lock (objects s3 (obj F I)) = Some F"
  using assms by (simp add: Let_def)

end

end
