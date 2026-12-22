(* The encodings of Section 7.3: a dictionary placed by its keys and the tree of blocks, under roots that an unsafe roster may have built. *)
theory Dictionaries
  imports Main "HOL-Library.Sublist"
begin

section \<open>Hashes, trees and paths\<close>

text \<open>\<open>node\<close> and \<open>leaf\<close> are collision-free. A root is any hash value: nothing says that it was made by \<open>node\<close> or \<open>leaf\<close>, or that anybody can open it.
  A place is a list of bits, one for each level from the root down. A leaf holds an entry or says that there is none.\<close>

locale hashes =
  fixes node :: "'h \<Rightarrow> 'h \<Rightarrow> 'h" and leaf :: "'v option \<Rightarrow> 'h"
  assumes node_inj: "node a b = node c d \<Longrightarrow> a = c \<and> b = d" and leaf_inj: "leaf v = leaf w \<Longrightarrow> v = w"
begin

fun root_of :: "bool list \<Rightarrow> 'h list \<Rightarrow> 'h \<Rightarrow> 'h" where
  "root_of (b # bs) (s # ss) x = (if b then node s (root_of bs ss x) else node (root_of bs ss x) s)"
| "root_of _ _ x = x"

text \<open>\<open>opens r bs p v\<close>: the path \<open>p\<close> shows the leaf \<open>v\<close> at the place \<open>bs\<close> under the root \<open>r\<close>.\<close>

definition opens :: "'h \<Rightarrow> bool list \<Rightarrow> 'h list \<Rightarrow> 'v option \<Rightarrow> bool" where
  "opens r bs p v \<longleftrightarrow> length p = length bs \<and> root_of bs p (leaf v) = r"

lemma root_of_inj: "\<lbrakk>length p = length bs; length q = length bs; root_of bs p x = root_of bs q y\<rbrakk> \<Longrightarrow> p = q \<and> x = y"
proof (induction bs arbitrary: p q)
  case (Cons b bs)
  obtain s p' t q' where c: "p = s # p'" "q = t # q'" using Cons.prems by (cases p; cases q) auto
  then have "s = t \<and> root_of bs p' x = root_of bs q' y" using Cons.prems(3) by (cases b) (auto dest: node_inj)
  then show ?case using Cons.IH[of p' q'] Cons.prems(1,2) c by simp
qed simp

theorem one_leaf: "\<lbrakk>opens r bs p v; opens r bs q w\<rbrakk> \<Longrightarrow> p = q \<and> v = w"
  unfolding opens_def using root_of_inj leaf_inj by blast

text \<open>The new root after the leaf at \<open>bs\<close> is replaced, computed from the path alone.\<close>

definition put :: "bool list \<Rightarrow> 'h list \<Rightarrow> 'v option \<Rightarrow> 'h" where
  "put bs p v = root_of bs p (leaf v)"

lemma opens_put: "length p = length bs \<Longrightarrow> opens (put bs p v) bs p v"
  unfolding opens_def put_def by simp

lemma other_place:
  "\<lbrakk>length p = length bs; length cs = length bs; cs \<noteq> bs; length q = length cs; root_of cs q y = root_of bs p x\<rbrakk>
     \<Longrightarrow> \<exists>q'. length q' = length cs \<and> root_of cs q' y = root_of bs p x'"
proof (induction bs arbitrary: p cs q)
  case (Cons b bs)
  obtain s p' where p: "p = s # p'" "length p' = length bs" using Cons.prems(1) by (cases p) auto
  obtain c cs' where c: "cs = c # cs'" "length cs' = length bs" using Cons.prems(2) by (cases cs) auto
  obtain t q' where q: "q = t # q'" "length q' = length cs'" using Cons.prems(4) c by (cases q) auto
  show ?case
  proof (cases "c = b")
    case True
    then have "t = s \<and> root_of cs' q' y = root_of bs p' x" using Cons.prems(5) p(1) c(1) q(1) by (cases b) (auto dest: node_inj)
    moreover have "cs' \<noteq> bs" using Cons.prems(3) c(1) True by simp
    ultimately obtain q'' where "length q'' = length cs'" "root_of cs' q'' y = root_of bs p' x'"
      using Cons.IH[of p' cs' q'] p(2) c(2) q(2) by blast
    then show ?thesis using True p(1) c(1) by (intro exI[of _ "s # q''"]) simp
  next
    case False
    then have "root_of cs' q' y = s \<and> t = root_of bs p' x" using Cons.prems(5) p(1) c(1) q(1) by (cases b; cases c) (auto dest: node_inj)
    then show ?thesis using False p(1) c(1) q(2) by (intro exI[of _ "root_of bs p' x' # q'"]) (cases b; cases c; simp)
  qed
qed simp

text \<open>What can be shown at another place is the same before and after.\<close>

theorem others_unchanged:
  assumes "opens r bs p v" "length cs = length bs" "cs \<noteq> bs"
  shows "(\<exists>q. opens (put bs p v') cs q w) \<longleftrightarrow> (\<exists>q. opens r cs q w)"
proof -
  have p: "length p = length bs" "root_of bs p (leaf v) = r" using assms(1) unfolding opens_def by auto
  have "\<exists>q. opens (put bs p b) cs q w" if q: "opens (put bs p a) cs q w" for a b q
    using other_place[OF p(1) assms(2,3), of q "leaf w" "leaf a" "leaf b"] q unfolding opens_def put_def by blast
  moreover have "put bs p v = r" using p(2) by (simp add: put_def)
  ultimately show ?thesis by blast
qed

text \<open>\<open>look r bs\<close> is \<open>Some v\<close> if some path shows \<open>v\<close> at \<open>bs\<close>, and \<open>None\<close> if nobody can open that place. A root is thus a partial function of the place, whoever built it, and an
  update changes it at one place only.\<close>

definition look :: "'h \<Rightarrow> bool list \<Rightarrow> 'v option option" where
  "look r bs = (if \<exists>p v. opens r bs p v then Some (THE v. \<exists>p. opens r bs p v) else None)"

lemma look_Some: "look r bs = Some v \<longleftrightarrow> (\<exists>p. opens r bs p v)"
proof -
  have "(THE v. \<exists>p. opens r bs p v) = v" if "opens r bs p v" for p v using that one_leaf by (intro the_equality) blast+
  then show ?thesis unfolding look_def by (auto split: if_split_asm)
qed

lemma look_None: "look r bs = None \<longleftrightarrow> (\<forall>p v. \<not> opens r bs p v)"
  unfolding look_def by simp

theorem dictionary_is_a_function:
  assumes "opens r bs p v" "length cs = length bs"
  shows "look (put bs p v') cs = (if cs = bs then Some v' else look r cs)"
proof (cases "cs = bs")
  case True
  then show ?thesis using opens_put[of p bs v'] assms(1) unfolding look_Some[THEN iffD2] opens_def by (auto simp: look_Some opens_def put_def)
next
  case False
  have e: "look (put bs p v') cs = Some w \<longleftrightarrow> look r cs = Some w" for w unfolding look_Some using others_unchanged[OF assms False] .
  then show ?thesis using False by (cases "look r cs"; cases "look (put bs p v') cs") auto
qed

section \<open>What an honest roster does with an inherited root\<close>

text \<open>Each update brings a path for its place under the current root. \<open>updates n r us r'\<close>: the updates \<open>us\<close>, each a place with its new leaf, lead from \<open>r\<close> to \<open>r'\<close>.\<close>

inductive updates :: "nat \<Rightarrow> 'h \<Rightarrow> (bool list \<times> 'v option) list \<Rightarrow> 'h \<Rightarrow> bool" for n where
  updates_nil: "updates n r [] r"
| updates_cons: "\<lbrakk>opens r bs p v; length bs = n; updates n (put bs p v') us r'\<rbrakk> \<Longrightarrow> updates n r ((bs, v') # us) r'"

theorem updates_look:
  "\<lbrakk>updates n r us r'; length cs = n\<rbrakk> \<Longrightarrow> look r' cs = (if cs \<in> fst ` set us then map_of (rev us) cs else look r cs)"
proof (induction rule: updates.induct)
  case (updates_cons r bs p v v' us r')
  have "look (put bs p v') cs = (if cs = bs then Some v' else look r cs)"
    using dictionary_is_a_function[OF updates_cons.hyps(1)] updates_cons.hyps(2) updates_cons.prems by simp
  moreover note IH = updates_cons.IH[OF updates_cons.prems]
  ultimately show ?case
  proof (cases "cs \<in> fst ` set us")
    case True
    then have "map_of (rev us) cs \<noteq> None" by (simp add: map_of_eq_None_iff)
    then obtain w where "map_of (rev us) cs = Some w" by blast
    then show ?thesis using IH True by (simp add: map_add_def)
  next
    case False
    then have "map_of (rev us) cs = None" by (simp add: map_of_eq_None_iff)
    moreover assume "look (put bs p v') cs = (if cs = bs then Some v' else look r cs)"
    ultimately show ?thesis using IH False by (cases "cs = bs") (simp_all add: map_add_def)
  qed
qed simp

text \<open>Row K2: once an honest roster has written an entry, no path shows its key absent, or with another entry, until the entry itself is changed. The inherited root is
  arbitrary.\<close>

corollary written_entry_stays:
  assumes "opens r bs p v" "length bs = n" "updates n (put bs p (Some w)) us r'" "bs \<notin> fst ` set us"
  shows "\<exists>q. opens r' bs q (Some w)" "\<And>q u. opens r' bs q u \<Longrightarrow> u = Some w"
proof -
  have "look r' bs = Some (Some w)"
    using updates_look[OF assms(3,2)] assms(4) dictionary_is_a_function[OF assms(1) refl] by simp
  then show "\<exists>q. opens r' bs q (Some w)" "\<And>q u. opens r' bs q u \<Longrightarrow> u = Some w" using look_Some one_leaf by blast+
qed

text \<open>What these rules do not give: a place that nobody can open stays so, whatever is written elsewhere.\<close>

corollary unopenable_stays:
  "\<lbrakk>updates n r us r'; length bs = n; look r bs = None\<rbrakk> \<Longrightarrow> look r' bs = None \<and> bs \<notin> fst ` set us"
proof (induction rule: updates.induct)
  case (updates_cons r cs p v v' us r')
  have "bs \<noteq> cs" using updates_cons.hyps(1) updates_cons.prems(2) look_None by blast
  then have "look (put cs p v') bs = None"
    using dictionary_is_a_function[OF updates_cons.hyps(1)] updates_cons.hyps(2) updates_cons.prems by simp
  then show ?case using updates_cons.IH updates_cons.prems(1) \<open>bs \<noteq> cs\<close> by auto
qed simp

end

section \<open>The tree of blocks\<close>

text \<open>The place of a block is its position in binary, with the lowest bit at the root.\<close>

fun position :: "nat \<Rightarrow> nat \<Rightarrow> bool list" where
  "position 0 k = []"
| "position (Suc n) k = odd k # position n (k div 2)"

lemma position_length [simp]: "length (position n k) = n"
  by (induction n arbitrary: k) auto

lemma position_inj: "\<lbrakk>position n k = position n j; k < 2 ^ n; j < 2 ^ n\<rbrakk> \<Longrightarrow> k = j"
proof (induction n arbitrary: k j)
  case (Suc n)
  then have "k div 2 = j div 2" "odd k = odd j" using Suc.IH[of "k div 2" "j div 2"] by auto
  then show ?case by (metis odd_two_times_div_two_succ even_two_times_div_two)
qed simp

context hashes
begin

text \<open>A digest fixes a root and the number of blocks. \<open>block_at n (r, N) k b\<close>: a path shows the block \<open>b\<close> at the position \<open>k\<close>, and \<open>k\<close> is below \<open>N\<close>. \<open>planted\<close> is the same without the last test.\<close>

definition planted :: "nat \<Rightarrow> 'h \<times> nat \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> bool" where
  "planted n D k b \<longleftrightarrow> k < 2 ^ n \<and> look (fst D) (position n k) = Some (Some b)"

definition block_at :: "nat \<Rightarrow> 'h \<times> nat \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> bool" where
  "block_at n D k b \<longleftrightarrow> k < snd D \<and> planted n D k b"

text \<open>An honest roster appends a block: it writes the next position, whatever leaf it finds there.\<close>

inductive appends :: "nat \<Rightarrow> 'h \<times> nat \<Rightarrow> 'v list \<Rightarrow> 'h \<times> nat \<Rightarrow> bool" for n where
  appends_nil: "appends n D [] D"
| appends_cons: "\<lbrakk>opens r (position n N) p v; N < 2 ^ n; appends n (put (position n N) p (Some b), Suc N) bs D\<rbrakk>
    \<Longrightarrow> appends n (r, N) (b # bs) D"

lemma appends_look:
  "appends n D bs D' \<Longrightarrow> snd D' = snd D + length bs \<and> (\<forall>k < 2 ^ n. look (fst D') (position n k)
     = (if snd D \<le> k \<and> k < snd D + length bs then Some (Some (bs ! (k - snd D))) else look (fst D) (position n k)))"
proof (induction rule: appends.induct)
  case (appends_cons r N p v b bs D)
  have w: "look (put (position n N) p (Some b)) (position n k) = (if k = N then Some (Some b) else look r (position n k))" if "k < 2 ^ n" for k
    using dictionary_is_a_function[OF appends_cons.hyps(1), of "position n k" "Some b"] position_inj[of n k N] that appends_cons.hyps(2) by auto
  show ?case
  proof (intro conjI allI impI)
    show "snd D = snd (r, N) + length (b # bs)" using appends_cons.IH by simp
    fix k :: nat assume k: "k < 2 ^ n"
    have h: "look (fst D) (position n k) = (if Suc N \<le> k \<and> k < Suc N + length bs then Some (Some (bs ! (k - Suc N)))
        else look (put (position n N) p (Some b)) (position n k))" using appends_cons.IH k by simp
    consider "k < N" | "k = N" | "N < k" by linarith
    then show "look (fst D) (position n k) = (if snd (r, N) \<le> k \<and> k < snd (r, N) + length (b # bs) then Some (Some ((b # bs) ! (k - snd (r, N))))
        else look (fst (r, N)) (position n k))"
    proof cases
      case 3
      then have "k - N = Suc (k - Suc N)" by simp
      then show ?thesis using h w[OF k] 3 by simp
    qed (use h w[OF k] in simp_all)
  qed
qed auto

text \<open>Under every digest that an honest roster reaches from an inherited one, a position from the inherited length on shows the roster's own block, and an earlier one what the inherited
  digest shows there. So a statement can be shown at a position of the epoch only if the roster has put it there (row K5).\<close>

theorem blocks_shown:
  assumes "appends n D bs D'"
  shows "block_at n D' k b \<Longrightarrow> snd D \<le> k \<Longrightarrow> k - snd D < length bs \<and> b = bs ! (k - snd D)"
    and "k < snd D \<Longrightarrow> block_at n D' k b \<longleftrightarrow> block_at n D k b"
    and "k < 2 ^ n \<Longrightarrow> snd D \<le> k \<Longrightarrow> k < snd D + length bs \<Longrightarrow> block_at n D' k (bs ! (k - snd D))"
  using appends_look[OF assms] unfolding block_at_def planted_def by (auto split: if_split_asm)

text \<open>Without the test, what was planted beyond the number of blocks is still shown after the appends, for as long as the chain has not reached it.\<close>

theorem position_must_be_checked:
  assumes "appends n D bs D'" "planted n D k b" "snd D + length bs \<le> k"
  shows "planted n D' k b" "\<not> block_at n D' k b"
  using appends_look[OF assms(1)] assms(2,3) unfolding block_at_def planted_def by auto

end

section \<open>Terms as hashes: the assumptions can be met, and planted trees exist\<close>

datatype 'v tree = Leaf "'v option" | Node "'v tree" "'v tree" | Junk nat

interpretation terms: hashes Node Leaf
  by unfold_locales auto

text \<open>A tree of eight positions that states two blocks, with \<open>False\<close> planted at the position six. The next roster appends \<open>True\<close> at the position two. Both are under its digest;
  only the second counts.\<close>

definition planted_root :: "bool tree" where
  "planted_root = Node (Node (Node (Leaf (Some False)) (Leaf None)) (Node (Leaf None) (Leaf (Some False)))) (Junk 0)"

definition next_root :: "bool tree" where
  "next_root = Node (Node (Node (Leaf (Some False)) (Leaf None)) (Node (Leaf (Some True)) (Leaf (Some False)))) (Junk 0)"

lemma places: "position 3 2 = [False, True, False]" "position 3 6 = [False, True, True]"
  by (simp_all add: numeral_3_eq_3)

theorem planted_block:
  "terms.appends 3 (planted_root, 2) [True] (next_root, 3)"
  "terms.block_at 3 (next_root, 3) 2 True" "terms.planted 3 (next_root, 3) 6 False" "\<not> terms.block_at 3 (next_root, 3) 6 b"
proof -
  have o: "terms.opens planted_root (position 3 2) [Junk 0, Node (Leaf (Some False)) (Leaf None), Leaf (Some False)] None"
    unfolding terms.opens_def planted_root_def by (simp add: places)
  have "terms.appends 3 (terms.put (position 3 2) [Junk 0, Node (Leaf (Some False)) (Leaf None), Leaf (Some False)] (Some True), Suc 2) []
      (next_root, 3)" unfolding terms.put_def next_root_def by (simp add: places terms.appends_nil)
  then show a: "terms.appends 3 (planted_root, 2) [True] (next_root, 3)" using terms.appends_cons[OF o] by simp
  show "terms.block_at 3 (next_root, 3) 2 True" using terms.blocks_shown(3)[OF a, of 2] by simp
  have "terms.opens planted_root (position 3 6) [Junk 0, Node (Leaf (Some False)) (Leaf None), Leaf None] (Some False)"
    unfolding terms.opens_def planted_root_def by (simp add: places)
  then have "terms.planted 3 (planted_root, 2) 6 False" unfolding terms.planted_def using terms.look_Some by auto
  from terms.position_must_be_checked[OF a this] show "terms.planted 3 (next_root, 3) 6 False" by simp
  show "\<not> terms.block_at 3 (next_root, 3) 6 b" unfolding terms.block_at_def by simp
qed

section \<open>A sorted list of leaves is not enough\<close>

text \<open>The dictionary of row K1. A leaf \<open>(a, b)\<close> says that \<open>a\<close> is present and that no key between \<open>a\<close> and \<open>b\<close> is. A root commits to a set of leaves, and an unsafe roster chooses the set.
  An honest insertion splits one leaf that shows the key absent.\<close>

definition absent :: "(nat \<times> nat) set \<Rightarrow> nat \<Rightarrow> bool" where
  "absent L k \<longleftrightarrow> (\<exists>(a, b) \<in> L. a < k \<and> k < b)"

definition insert_at :: "(nat \<times> nat) set \<Rightarrow> nat \<times> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) set" where
  "insert_at L x k = (L - {x}) \<union> {(fst x, k), (k, snd x)}"

theorem sorted_list_fails:
  "let L = {(10, 50), (20, 60)} in absent L 30 \<and> absent (insert_at L (10, 50) 30) 30"
  by (simp add: absent_def insert_at_def)

text \<open>It is enough if no two leaves overlap, which only honest rosters guarantee.\<close>

theorem sorted_list_honest:
  assumes "\<forall>x \<in> L. \<forall>y \<in> L. x \<noteq> y \<longrightarrow> snd x \<le> fst y \<or> snd y \<le> fst x" "x \<in> L" "fst x < k" "k < snd x"
  shows "\<not> absent (insert_at L x k) k"
  using assms unfolding absent_def insert_at_def by fastforce

end
