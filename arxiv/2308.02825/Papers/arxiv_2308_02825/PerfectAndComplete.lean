module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandip Das, Sk Samim Islam, Ritam M Mitra,
   Sanchita Paul, "Burning a binary tree and its generalization", arXiv:2308.02825,
   https://arxiv.org/abs/2308.02825. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02825.Defs

/-!
# Perfect and Complete Binary Trees (`arXiv:2308.02825`, Sections 3–4)

Formalizes the exact level-cardinality formulas, exact burning numbers, and Burning Number
Conjecture corollaries for perfect binary trees and complete binary trees from Sections 3 and 4
(`\label{sec:Perfect Binary Tree}`, `\label{sec:Complete Binary Tree}`) of Sandip Das, Sk Samim
Islam, Ritam M Mitra, and Sanchita Paul, *Burning a binary tree and its generalization*
(`arXiv:2308.02825v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2308.02825».card_sectorLevelFinset_eq_two_pow` and
  `Papers.«arxiv-2308.02825».card_levelFinset_eq_two_pow`: exact level cardinalities `2 ^ d` when
  all strictly shallower vertices have `2` children.
- `Papers.«arxiv-2308.02825».card_eq_two_pow_height_add_one_sub_one_of_isPerfectBinaryTree`: a
  perfect binary tree of height `h` has `2 ^ (h + 1) - 1` vertices.
- `Papers.«arxiv-2308.02825».burningNumber_eq_height_add_one_of_isPerfectBinaryTree` (Theorem 1,
  `\label{perfect}`): a perfect binary tree of height `h` has burning number `h + 1`.
- `Papers.«arxiv-2308.02825».isWellBurnable_of_isPerfectBinaryTree`: the Burning Number Conjecture
  holds for every perfect binary tree.
- `Papers.«arxiv-2308.02825».burningNumber_eq_height_add_one_of_needsOneLeafToBePerfect` (Theorem 2,
  `\label{pft}`): a binary tree of height `h` missing exactly `1` leaf to be perfect has burning
  number `h + 1`, order `2 ^ (h + 1) - 2`, and satisfies the Burning Number Conjecture.
- `Papers.«arxiv-2308.02825».burningNumber_eq_height_of_isCompleteBinaryTreeMissingTwoLeaves`
  (Theorem 3, `\label{cbtt}`): a complete binary tree of height `h` missing at least `2` leaves at
  its last level has burning number `h` and order at least `2 ^ h`.
- `Papers.«arxiv-2308.02825».isWellBurnable_of_isCompleteBinaryTree`: the Burning Number Conjecture
  holds for every complete binary tree.
- Concrete non-vacuity witnesses for Theorems 1, 2, and 3 on `pathGraph 3`, `pathGraph 2`, and
  `pathGraph 4`.
-/

public section

namespace Papers.arxiv_2308_02825

open SimpleGraph

variable {V : Type*} {T : SimpleGraph V}

/-! ### 1. Exact Level Cardinalities and Arithmetic Helpers -/

private lemma sum_two_pow_range (m : ℕ) : ∑ k ∈ Finset.range m, 2 ^ k = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

private lemma sum_two_pow_fin (m : ℕ) : ∑ k : Fin m, 2 ^ (m - 1 - k.val) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
    have hsub : ∀ j : Fin m, m - (j.val + 1) = m - 1 - j.val := fun j ↦ by omega
    simp_rw [hsub, ih]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

private lemma sq_add_two_le_two_pow_succ (h : ℕ) : h ^ 2 + 2 ≤ 2 ^ (h + 1) := by
  induction h with
  | zero => decide
  | succ h ih =>
    have haux : 2 * h ≤ h ^ 2 + 1 := by nlinarith
    have hpow : 2 ^ (h + 1 + 1) = 2 * 2 ^ (h + 1) := by ring
    have hsq : (h + 1) ^ 2 + 2 = h ^ 2 + 2 * h + 3 := by ring
    omega

private lemma sq_add_three_le_two_pow_succ {h : ℕ} (hh : 1 ≤ h) : h ^ 2 + 3 ≤ 2 ^ (h + 1) := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases h0 : h = 0
    · subst h0; decide
    · have ih' := ih (by omega)
      have haux : 2 * h ≤ h ^ 2 + 2 := by nlinarith
      have hpow : 2 ^ (h + 1 + 1) = 2 * 2 ^ (h + 1) := by ring
      have hsq : (h + 1) ^ 2 + 3 = h ^ 2 + 2 * h + 4 := by ring
      omega

private lemma le_natCeil_sqrt_of_pred_sq_lt {k n : ℕ} (h : (k - 1) ^ 2 < n) :
    k ≤ ⌈Real.sqrt (n : ℝ)⌉₊ := by
  by_cases hk : k = 0
  · subst hk; exact Nat.zero_le _
  · have hlt_real : (((k - 1 : ℕ) : ℝ)) ^ 2 < (n : ℝ) := by exact_mod_cast h
    have hlt_sqrt : ((k - 1 : ℕ) : ℝ) < Real.sqrt (n : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_real
    have hlt_ceil : ((k - 1 : ℕ) : ℝ) < (⌈Real.sqrt (n : ℝ)⌉₊ : ℝ) :=
      lt_of_lt_of_le hlt_sqrt (Nat.le_ceil _)
    have hlt_nat : k - 1 < ⌈Real.sqrt (n : ℝ)⌉₊ := by exact_mod_cast hlt_ceil
    omega

private lemma card_univ_eq_sum_levelFinset [Fintype V] (hT : T.IsTree) (o : V) :
    Fintype.card V = ∑ d ∈ Finset.range (hT.height o + 1), (levelFinset T o d).card := by
  classical
  have huniv : Finset.univ = (Finset.range (hT.height o + 1)).biUnion (levelFinset T o) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, mem_levelFinset_iff,
      true_iff]
    refine ⟨T.dist o v, ?_, rfl⟩
    have hle : T.dist o v ≤ hT.height o := by
      simpa [vertexLength_def] using hT.vertexLength_le_height o v
    omega
  have hdisj : Set.PairwiseDisjoint (Finset.range (hT.height o + 1) : Set ℕ) (levelFinset T o) := by
    intro d₁ _ d₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, mem_levelFinset_iff]
    intro v hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)
  rw [← Finset.card_univ, huniv, Finset.card_biUnion hdisj]

private lemma burningNumber_le_height_add_one [Fintype V] (hT : T.IsTree) (o : V) :
    T.burningNumber ≤ hT.height o + 1 := by
  apply T.burningNumber_le_succ_of_forall_edist_le (x := o)
  intro v
  have hle_walk : T.edist o v ≤ ((hT.uniquePath o v).length : ℕ∞) :=
    T.edist_le (hT.uniquePath o v)
  have hle_ht : T.dist o v ≤ hT.height o := by
    simpa [vertexLength_def] using hT.vertexLength_le_height o v
  rw [hT.uniquePath_length_eq_dist o v] at hle_walk
  exact hle_walk.trans (by exact_mod_cast hle_ht)

/-- If every vertex in `hT.sector o u` at distance `< r` from `u` has exactly `2` children, then
`sectorLevelFinset hT o u r` has cardinality `2 ^ r`. -/
theorem card_sectorLevelFinset_eq_two_pow [Fintype V] (hT : T.IsTree) {o u : V} {r : ℕ}
    (hfull : ∀ v ∈ hT.sector o u, T.dist u v < r → (hT.children o v).ncard = 2) :
    (sectorLevelFinset hT o u r).card = 2 ^ r := by
  classical
  induction r generalizing u with
  | zero => simp
  | succ r ih =>
    rw [sectorLevelFinset_succ_eq_biUnion]
    have hdisj : Set.PairwiseDisjoint (hT.childrenFinset o u : Set V)
        (fun c ↦ sectorLevelFinset hT o c r) := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Finset.mem_coe, hT.mem_childrenFinset_iff] at hc₁ hc₂
      simp only [Function.onFun, Finset.disjoint_left, mem_sectorLevelFinset_iff]
      intro w hw₁ hw₂
      exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) hw₁.1 hw₂.1
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ c ∈ hT.childrenFinset o u, (sectorLevelFinset hT o c r).card = 2 ^ r := by
      intro c hc
      rw [hT.mem_childrenFinset_iff] at hc
      apply ih
      intro v hv hdist
      have hvu : v ∈ hT.sector o u := hT.isAncestor_trans hc.isAncestor hv
      have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hvu
      have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hv
      have h3 := (hT.isChild_iff_adj_and_dist_eq.mp hc).2
      exact hfull v hvu (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hcard_c : (hT.childrenFinset o u).card = 2 := by
      have h := hfull u (hT.self_mem_sector o u) (by simp)
      rwa [← hT.coe_childrenFinset o u, Set.ncard_coe_finset] at h
    rw [hcard_c]
    ring

/-- If every vertex at depth `< d` from the root `o` has `2` children, then `levelFinset T o d` has
cardinality `2 ^ d`. -/
theorem card_levelFinset_eq_two_pow [Fintype V] (hT : T.IsTree) {o : V} {d : ℕ}
    (hfull : ∀ v : V, T.dist o v < d → (hT.children o v).ncard = 2) :
    (levelFinset T o d).card = 2 ^ d := by
  rw [← sectorLevelFinset_root hT o d]
  exact card_sectorLevelFinset_eq_two_pow hT fun v _ hv ↦ hfull v hv

/-- In a perfect binary tree `(T, o)`, every vertex strictly above depth `hT.height o` has `2`
children. -/
theorem ncard_children_eq_two_of_isPerfectBinaryTree [Finite V] {hT : T.IsTree} {o v : V}
    (hperf : IsPerfectBinaryTree hT o) (hv : T.dist o v < hT.height o) :
    (hT.children o v).ncard = 2 := by
  rw [isPerfectBinaryTree_iff] at hperf
  have hnotleaf : ¬hT.IsLeaf o v := fun hleaf ↦ by
    have := hperf.2 v hleaf
    omega
  exact hperf.1.ncard_children_of_isInternal ((hT.not_isLeaf_iff_isInternal).mp hnotleaf)

/-- In a perfect binary tree `(T, o)`, every level `d ≤ hT.height o` has `2 ^ d` vertices. -/
theorem card_levelFinset_of_isPerfectBinaryTree [Fintype V] (hT : T.IsTree) {o : V}
    (hperf : IsPerfectBinaryTree hT o) {d : ℕ} (hd : d ≤ hT.height o) :
    (levelFinset T o d).card = 2 ^ d :=
  card_levelFinset_eq_two_pow hT fun _ hv ↦
    ncard_children_eq_two_of_isPerfectBinaryTree hperf (lt_of_lt_of_le hv hd)

/-- A perfect binary tree of height `h` has `2 ^ (h + 1) - 1` vertices (`main.tex:275`). -/
theorem card_eq_two_pow_height_add_one_sub_one_of_isPerfectBinaryTree [Fintype V] (hT : T.IsTree)
    {o : V} (hperf : IsPerfectBinaryTree hT o) :
    Fintype.card V = 2 ^ (hT.height o + 1) - 1 := by
  rw [card_univ_eq_sum_levelFinset hT o]
  have hterm : ∀ d ∈ Finset.range (hT.height o + 1), (levelFinset T o d).card = 2 ^ d := by
    intro d hd
    rw [Finset.mem_range] at hd
    exact card_levelFinset_of_isPerfectBinaryTree hT hperf (by omega)
  rw [Finset.sum_congr rfl hterm, sum_two_pow_range]

/-! ### 2. Perfect Binary Trees (Theorem 1, `\label{perfect}`) -/

private lemma card_burnedFinset_inter_levelFinset_le [Fintype V] [DecidableEq V] (hT : T.IsTree)
    {o : V} (hbin : IsBinaryTree hT o) (m : ℕ) (x : Fin m → V) (d : ℕ) :
    (T.burnedFinset m x ∩ levelFinset T o d).card ≤ 2 ^ m - 1 := by
  cases m with
  | zero =>
    simp [T.burnedFinset_zero]
  | succ b =>
    rw [T.burnedFinset_succ_eq_biUnion, Finset.biUnion_inter]
    calc
      (Finset.univ.biUnion fun k : Fin (b + 1) ↦
          T.closedBallFinset (x k) (b - k.val) ∩ levelFinset T o d).card
        ≤ ∑ k : Fin (b + 1), (T.closedBallFinset (x k) (b - k.val) ∩ levelFinset T o d).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ k : Fin (b + 1), 2 ^ (b - k.val) :=
          Finset.sum_le_sum fun k _ ↦
            card_closedBallFinset_inter_levelFinset_le hT hbin (x k) (b - k.val) d
      _ = 2 ^ (b + 1) - 1 := by
          simpa [Nat.add_sub_cancel] using sum_two_pow_fin (b + 1)

/-- **Theorem 1 (`\label{perfect}`, `main.tex:156-158, 252-270`)**: If `(T, o)` is a perfect binary
tree of height `h`, then its burning number is `b(T) = h + 1`. -/
theorem burningNumber_eq_height_add_one_of_isPerfectBinaryTree [Fintype V] (hT : T.IsTree) {o : V}
    (hperf : IsPerfectBinaryTree hT o) :
    T.burningNumber = hT.height o + 1 := by
  classical
  have : Nonempty V := ⟨o⟩
  apply le_antisymm (burningNumber_le_height_add_one hT o)
  rw [T.le_burningNumber_iff]
  intro m hm x hseq
  have hburn : T.burnedFinset m x = Finset.univ := by
    rwa [T.isBurningSeq_def] at hseq
  have hle := card_burnedFinset_inter_levelFinset_le hT hperf.isBinaryTree m x (hT.height o)
  rw [hburn, Finset.univ_inter, card_levelFinset_of_isPerfectBinaryTree hT hperf le_rfl] at hle
  have hpow : 2 ^ m ≤ 2 ^ hT.height o := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  omega

/-- **Burning Number Conjecture for Perfect Binary Trees (`main.tex:160, 275`)**: Every perfect
binary tree satisfies `b(T) ≤ ⌈√|V|⌉`. -/
theorem isWellBurnable_of_isPerfectBinaryTree [Fintype V] (hT : T.IsTree) {o : V}
    (hperf : IsPerfectBinaryTree hT o) :
    T.IsWellBurnable := by
  rw [T.isWellBurnable_iff, burningNumber_eq_height_add_one_of_isPerfectBinaryTree hT hperf,
    card_eq_two_pow_height_add_one_sub_one_of_isPerfectBinaryTree hT hperf]
  apply le_natCeil_sqrt_of_pred_sq_lt
  have hsq := sq_add_two_le_two_pow_succ (hT.height o)
  simp only [Nat.add_sub_cancel]
  omega

/-! ### 3. Complete Binary Trees Missing One Leaf (Theorem 2, `\label{pft}`) -/

/-- A binary tree of height `h` needing exactly `1` more leaf to be perfect has order
`2 ^ (h + 1) - 2` (`main.tex:311`). -/
theorem card_eq_two_pow_height_add_one_sub_two_of_needsOneLeafToBePerfect [Fintype V]
    (hT : T.IsTree) {o : V} (hpft : NeedsOneLeafToBePerfect hT o) :
    Fintype.card V = 2 ^ (hT.height o + 1) - 2 := by
  rw [needsOneLeafToBePerfect_iff] at hpft
  rcases hpft with ⟨_, hh, hfull, hlast⟩
  rw [card_univ_eq_sum_levelFinset hT o, Finset.sum_range_succ]
  have hterm : ∀ d ∈ Finset.range (hT.height o), (levelFinset T o d).card = 2 ^ d := by
    intro d hd
    rw [Finset.mem_range] at hd
    exact card_levelFinset_eq_two_pow hT fun v hv ↦ hfull v (by omega)
  rw [Finset.sum_congr rfl hterm, sum_two_pow_range]
  have hlast_card : (levelFinset T o (hT.height o)).card = 2 ^ hT.height o - 1 := by
    rwa [← coe_levelFinset T o (hT.height o), Set.ncard_coe_finset] at hlast
  rw [hlast_card]
  have hpos : 1 ≤ 2 ^ hT.height o := Nat.one_le_pow _ 2 (by omega)
  have hpow : 2 ^ (hT.height o + 1) = 2 ^ hT.height o + 2 ^ hT.height o := by ring
  omega

/-- **Theorem 2 (`\label{pft}`, `main.tex:167-169, 281-288`)**: If `(T, o)` is a binary tree of
height `h` needing exactly `1` more leaf to be perfect, then `b(T) = h + 1`. -/
theorem burningNumber_eq_height_add_one_of_needsOneLeafToBePerfect [Fintype V] (hT : T.IsTree)
    {o : V} (hpft : NeedsOneLeafToBePerfect hT o) :
    T.burningNumber = hT.height o + 1 := by
  classical
  have : Nonempty V := ⟨o⟩
  apply le_antisymm (burningNumber_le_height_add_one hT o)
  apply Nat.succ_le_of_lt
  set h := hT.height o
  rw [T.lt_burningNumber_iff]
  intro x hseq
  rw [needsOneLeafToBePerfect_iff] at hpft
  rcases hpft with ⟨hbin, hh, hfull, hlast⟩
  set b := h - 1
  have hhb : h = b + 1 := by omega
  have hburn : T.burnedFinset h x = Finset.univ := by
    rwa [T.isBurningSeq_def] at hseq
  set L := levelFinset T o h ∪ levelFinset T o b
  have hdisj : Disjoint (levelFinset T o h) (levelFinset T o b) := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [mem_levelFinset_iff] at hv₁ hv₂
    omega
  have hlast_card : (levelFinset T o h).card = 2 ^ h - 1 := by
    rwa [← coe_levelFinset T o h, Set.ncard_coe_finset] at hlast
  have hprev_card : (levelFinset T o b).card = 2 ^ b :=
    card_levelFinset_eq_two_pow hT fun v hv ↦ hfull v (by omega)
  have hL_card : L.card = (2 ^ h - 1) + 2 ^ b := by
    rw [Finset.card_union_of_disjoint hdisj, hlast_card, hprev_card]
  have hcov : L.card ≤
      ∑ k : Fin h, (T.closedBallFinset (x k) (h - 1 - k.val) ∩ L).card := by
    have hsub : L ⊆ Finset.univ.biUnion fun k : Fin h ↦
        T.closedBallFinset (x k) (h - 1 - k.val) ∩ L := by
      intro w hw
      have hmem : w ∈ T.burnedFinset h x := by rw [hburn]; exact Finset.mem_univ w
      rw [hT.connected.mem_burnedFinset_iff] at hmem
      obtain ⟨k, hk⟩ := hmem
      rw [Finset.mem_biUnion]
      exact ⟨k, Finset.mem_univ k, Finset.mem_inter.mpr
        ⟨(hT.connected.mem_closedBallFinset_iff).mpr hk, hw⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum_eq :
      (∑ k : Fin h, (T.closedBallFinset (x k) (h - 1 - k.val) ∩ L).card) =
        ∑ k : Fin (b + 1),
          (T.closedBallFinset (x (k.cast hhb.symm)) (b - k.val) ∩ L).card := by
    refine Fintype.sum_equiv (finCongr hhb) _ _ fun k ↦ ?_
    simp only [finCongr_apply, Fin.val_cast]
    congr 2
  rw [hsum_eq, Fin.sum_univ_castSucc] at hcov
  simp only [Fin.val_castSucc] at hcov
  have hlast_term :
      (T.closedBallFinset (x ((Fin.last b).cast hhb.symm)) (b - (Fin.last b).val) ∩ L).card ≤
        1 := by
    have hsub : T.closedBallFinset (x ((Fin.last b).cast hhb.symm)) (b - (Fin.last b).val) ∩ L ⊆
        {x ((Fin.last b).cast hhb.symm)} := by
      intro w hw
      rw [Finset.mem_inter, hT.connected.mem_closedBallFinset_iff] at hw
      simp only [Fin.val_last, Nat.sub_self, Nat.le_zero] at hw
      exact Finset.mem_singleton.mpr (hT.connected.dist_eq_zero_iff.mp hw.1).symm
    exact (Finset.card_le_card hsub).trans (by simp)
  have hinit_sum :
      (∑ j : Fin b,
        (T.closedBallFinset (x (j.castSucc.cast hhb.symm)) (b - j.val) ∩ L).card) ≤
        3 * (2 ^ b - 1) := by
    calc
      (∑ j : Fin b,
          (T.closedBallFinset (x (j.castSucc.cast hhb.symm)) (b - j.val) ∩ L).card)
        ≤ ∑ j : Fin b, (2 ^ (b - j.val) + 2 ^ (b - j.val - 1)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hL_eq : L = levelFinset T o h ∪ levelFinset T o (h - 1) := rfl
          rw [hL_eq]
          exact card_closedBallFinset_inter_two_levels_le hT hbin _ (by omega) hh
      _ = ∑ j : Fin b, 3 * 2 ^ (b - 1 - j.val) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have heq1 : b - j.val = (b - 1 - j.val) + 1 := by omega
          have heq2 : b - j.val - 1 = b - 1 - j.val := by omega
          rw [heq2, heq1, pow_succ]
          ring
      _ = 3 * ∑ j : Fin b, 2 ^ (b - 1 - j.val) := by rw [← Finset.mul_sum]
      _ = 3 * (2 ^ b - 1) := by rw [sum_two_pow_fin]
  have hpow : 2 ^ h = 2 * 2 ^ b := by rw [hhb, pow_succ]; ring
  have hpos : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
  omega

/-- **Burning Number Conjecture for Trees Needing One Leaf to Be Perfect (`main.tex:311`)**:
Every binary tree needing one leaf to be perfect satisfies `b(T) ≤ ⌈√|V|⌉`. -/
theorem isWellBurnable_of_needsOneLeafToBePerfect [Fintype V] (hT : T.IsTree) {o : V}
    (hpft : NeedsOneLeafToBePerfect hT o) :
    T.IsWellBurnable := by
  rw [T.isWellBurnable_iff, burningNumber_eq_height_add_one_of_needsOneLeafToBePerfect hT hpft,
    card_eq_two_pow_height_add_one_sub_two_of_needsOneLeafToBePerfect hT hpft]
  apply le_natCeil_sqrt_of_pred_sq_lt
  have hsq := sq_add_three_le_two_pow_succ ((needsOneLeafToBePerfect_iff hT).mp hpft).2.1
  simp only [Nat.add_sub_cancel]
  omega

/-! ### 4. Complete Binary Trees Missing at Least Two Leaves (Theorem 3, `\label{cbtt}`) -/

/-- Any complete binary tree missing at least `2` leaves at its last level has height `≥ 2`. -/
theorem two_le_height_of_isCompleteBinaryTreeMissingTwoLeaves [Finite V] (hT : T.IsTree) {o : V}
    (hcbt : IsCompleteBinaryTreeMissingTwoLeaves hT o) :
    2 ≤ hT.height o := by
  rw [isCompleteBinaryTreeMissingTwoLeaves_iff] at hcbt
  obtain ⟨v, hv⟩ := hT.exists_vertexLength_eq_height o
  have hv_mem : v ∈ levelSet T o (hT.height o) := by
    simpa [mem_levelSet_iff, vertexLength_def] using hv
  have hpos : 1 ≤ (levelSet T o (hT.height o)).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv_mem⟩
  have hle : 3 ≤ 2 ^ hT.height o := by
    have := hcbt.2
    omega
  by_contra hlt
  have hcases : hT.height o = 0 ∨ hT.height o = 1 := by omega
  rcases hcases with h0 | h0 <;> rw [h0] at hle <;> omega

/-- A complete binary tree of height `h` missing at least `2` leaves has at least `2 ^ h` vertices
(`main.tex:311`). -/
theorem two_pow_height_le_card_of_isCompleteBinaryTreeMissingTwoLeaves [Fintype V] (hT : T.IsTree)
    {o : V} (hcbt : IsCompleteBinaryTreeMissingTwoLeaves hT o) :
    2 ^ hT.height o ≤ Fintype.card V := by
  have hh : 2 ≤ hT.height o := two_le_height_of_isCompleteBinaryTreeMissingTwoLeaves hT hcbt
  rw [isCompleteBinaryTreeMissingTwoLeaves_iff, isCompleteBinaryTree_iff] at hcbt
  rw [card_univ_eq_sum_levelFinset hT o, Finset.sum_range_succ]
  have hterm : ∀ d ∈ Finset.range (hT.height o), (levelFinset T o d).card = 2 ^ d := by
    intro d hd
    rw [Finset.mem_range] at hd
    exact card_levelFinset_eq_two_pow hT fun v hv ↦ hcbt.1.2.1 v (by omega)
  rw [Finset.sum_congr rfl hterm, sum_two_pow_range]
  obtain ⟨v, hv⟩ := hT.exists_vertexLength_eq_height o
  have hv_mem : v ∈ levelFinset T o (hT.height o) := by
    simpa [mem_levelFinset_iff, vertexLength_def] using hv
  have hpos : 1 ≤ (levelFinset T o (hT.height o)).card := Finset.card_pos.mpr ⟨v, hv_mem⟩
  have hpow_pos : 1 ≤ 2 ^ hT.height o := Nat.one_le_pow _ 2 (by omega)
  omega

private lemma card_levelFinset_succ_eq_sum_children [Fintype V] [T.LocallyFinite] (hT : T.IsTree)
    (o : V) (d : ℕ) :
    (levelFinset T o (d + 1)).card =
      ∑ u ∈ levelFinset T o d, (hT.childrenFinset o u).card := by
  classical
  have heq : levelFinset T o (d + 1) =
      (levelFinset T o d).biUnion fun u ↦ hT.childrenFinset o u := by
    ext w
    simp only [mem_levelFinset_iff, Finset.mem_biUnion, hT.mem_childrenFinset_iff]
    constructor
    · intro hw
      have hne : w ≠ o := by
        rintro rfl
        simp at hw
      refine ⟨hT.treeParent o w, ?_, hT.isChild_treeParent hne⟩
      have hp := hT.vertexLength_treeParent_add_one hne
      simp only [vertexLength_def] at hp
      omega
    · rintro ⟨u, hu, hchild⟩
      have hdist := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
      omega
  have hdisj : Set.PairwiseDisjoint (levelFinset T o d : Set V)
      (fun u ↦ hT.childrenFinset o u) := by
    intro u₁ _ u₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, hT.mem_childrenFinset_iff]
    intro w hw₁ hw₂
    exact hne (hw₁.unique_parent hw₂)
  rw [heq, Finset.card_biUnion hdisj]

private lemma exists_leaf_at_pred_height_of_isCompleteBinaryTreeMissingTwoLeaves [Fintype V]
    (hT : T.IsTree) {o : V} (hcbt : IsCompleteBinaryTreeMissingTwoLeaves hT o) :
    ∃ u ∈ levelFinset T o (hT.height o - 1), hT.IsLeaf o u := by
  classical
  have hh : 2 ≤ hT.height o := two_le_height_of_isCompleteBinaryTreeMissingTwoLeaves hT hcbt
  rw [isCompleteBinaryTreeMissingTwoLeaves_iff, isCompleteBinaryTree_iff] at hcbt
  rcases hcbt with ⟨⟨hbin, hfull, hone⟩, hlast⟩
  set h := hT.height o
  set b := h - 1
  have hhb : b + 1 = h := by omega
  have hprev : (levelFinset T o b).card = 2 ^ b :=
    card_levelFinset_eq_two_pow hT fun v hv ↦ hfull v (by omega)
  have hsum : (levelFinset T o h).card =
      ∑ u ∈ levelFinset T o b, (hT.childrenFinset o u).card := by
    simpa [hhb] using card_levelFinset_succ_eq_sum_children hT o b
  have hlast_le : (levelFinset T o h).card + 2 ≤ 2 ^ h := by
    rwa [← coe_levelFinset T o h, Set.ncard_coe_finset] at hlast
  by_contra hno
  push Not at hno
  set S1 := (levelFinset T o b).filter fun u ↦ (hT.childrenFinset o u).card = 1
  have hS1_le : S1.card ≤ 1 := by
    have hcoe : (S1 : Set V) =
        {v : V | T.dist o v + 1 = h ∧ (hT.children o v).ncard = 1} := by
      ext v
      simp only [S1, Finset.mem_coe, Finset.mem_filter, mem_levelFinset_iff, Set.mem_ofPred_eq,
        ← hT.coe_childrenFinset o v, Set.ncard_coe_finset]
      omega
    rwa [← hcoe, Set.ncard_coe_finset] at hone
  have hsum_ge :
      ∑ u ∈ levelFinset T o b, (2 - (hT.childrenFinset o u).card) ≤ S1.card := by
    have hterm : ∀ u ∈ levelFinset T o b,
        2 - (hT.childrenFinset o u).card ≤ if u ∈ S1 then 1 else 0 := by
      intro u hu
      have hne0 : (hT.childrenFinset o u).card ≠ 0 := by
        intro hc0
        apply hno u hu
        rw [hT.isLeaf_def, ← hT.coe_childrenFinset o u, Finset.coe_eq_empty]
        exact Finset.card_eq_zero.mp hc0
      have hle2 : (hT.childrenFinset o u).card ≤ 2 := by
        have := (isBinaryTree_iff_ncard hT).mp hbin u
        rwa [← hT.coe_childrenFinset o u, Set.ncard_coe_finset] at this
      by_cases h1 : (hT.childrenFinset o u).card = 1
      · have hm : u ∈ S1 := Finset.mem_filter.mpr ⟨hu, h1⟩
        simp [hm, h1]
      · have h2 : (hT.childrenFinset o u).card = 2 := by omega
        simp [h2]
    calc
      ∑ u ∈ levelFinset T o b, (2 - (hT.childrenFinset o u).card)
        ≤ ∑ u ∈ levelFinset T o b, (if u ∈ S1 then 1 else 0) := Finset.sum_le_sum hterm
      _ = S1.card := by
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
          ext u
          simp only [Finset.mem_filter, S1]
          tauto
  have hadd :
      (∑ u ∈ levelFinset T o b, (hT.childrenFinset o u).card) +
        ∑ u ∈ levelFinset T o b, (2 - (hT.childrenFinset o u).card) = 2 ^ h := by
    rw [← Finset.sum_add_distrib]
    have h2 : ∀ u ∈ levelFinset T o b,
        (hT.childrenFinset o u).card + (2 - (hT.childrenFinset o u).card) = 2 := fun u _ ↦ by
      have := (isBinaryTree_iff_ncard hT).mp hbin u
      rw [← hT.coe_childrenFinset o u, Set.ncard_coe_finset] at this
      omega
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hprev, ← hhb, pow_succ]
  omega

/-- **Theorem 3 (`\label{cbtt}`, `main.tex:172-174, 290-297`)**: If `(T, o)` is a complete binary
tree of height `h` missing at least `2` leaves at its last level, then `b(T) = h`. -/
theorem burningNumber_eq_height_of_isCompleteBinaryTreeMissingTwoLeaves [Fintype V] (hT : T.IsTree)
    {o : V} (hcbt : IsCompleteBinaryTreeMissingTwoLeaves hT o) :
    T.burningNumber = hT.height o := by
  classical
  have : Nonempty V := ⟨o⟩
  have hh : 2 ≤ hT.height o := two_le_height_of_isCompleteBinaryTreeMissingTwoLeaves hT hcbt
  have hcbt' := (isCompleteBinaryTreeMissingTwoLeaves_iff hT).mp hcbt
  have hcbt1 := (isCompleteBinaryTree_iff hT).mp hcbt'.1
  rcases hcbt1 with ⟨hbin, hfull, _⟩
  set h := hT.height o
  apply le_antisymm
  · obtain ⟨uLeaf, huLeaf_mem, huLeaf⟩ :=
      exists_leaf_at_pred_height_of_isCompleteBinaryTreeMissingTwoLeaves hT hcbt
    have huLeaf_dist : T.dist o uLeaf = h - 1 := mem_levelFinset_iff.mp huLeaf_mem
    set p := hT.uniquePath o uLeaf
    have hplen : p.length = h - 1 := by
      rw [hT.uniquePath_length_eq_dist, huLeaf_dist]
    have hp_dist : ∀ i ≤ h - 1, T.dist o (p.getVert i) = i := fun i hi ↦ by
      have := (getVert_uniquePath_mem_sector_and_dist hT o uLeaf (k := i) (by omega)).2
      simpa [p] using this
    have hp_child : ∀ i, i < h - 1 → hT.IsChild o (p.getVert i) (p.getVert (i + 1)) := by
      intro i hi
      rw [hT.isChild_iff_adj_and_dist_eq]
      refine ⟨p.adj_getVert_succ (by rw [hplen]; exact hi), ?_⟩
      rw [hp_dist (i + 1) (by omega), hp_dist i (by omega)]
    have hex_sib : ∀ i, i < h - 1 →
        ∃ x : V, hT.IsChild o (p.getVert i) x ∧ x ≠ p.getVert (i + 1) := by
      intro i hi
      have hcard2 : (hT.childrenFinset o (p.getVert i)).card = 2 := by
        have h2 := hfull (p.getVert i) (by rw [hp_dist i (by omega)]; omega)
        rwa [← hT.coe_childrenFinset, Set.ncard_coe_finset] at h2
      have h1lt : 1 < (hT.childrenFinset o (p.getVert i)).card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
      rw [hT.mem_childrenFinset_iff] at ha hb
      by_cases hpa : a = p.getVert (i + 1)
      · exact ⟨b, hb, fun hpb ↦ hab (hpa.trans hpb.symm)⟩
      · exact ⟨a, ha, hpa⟩
    let v : Fin h → V := fun k ↦
      if hk : k.val < h - 1 then (hex_sib k.val hk).choose else uLeaf
    apply T.burningNumber_le_of_isBurningSeq (x := v)
    rw [hT.connected.isBurningSeq_iff]
    intro w
    set S := (Finset.range h).filter fun j ↦ w ∈ hT.sector o (p.getVert j)
    have h0_mem : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [Walk.getVert_zero, hT.sector_root]
      trivial
    set j := S.max' ⟨0, h0_mem⟩
    have hj_mem : j ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
    have hj_lt : j < h := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    have hj_sec : w ∈ hT.sector o (p.getVert j) := (Finset.mem_filter.mp hj_mem).2
    by_cases hjeq : j = h - 1
    · refine ⟨⟨h - 1, by omega⟩, ?_⟩
      have hsec_leaf : w ∈ hT.sector o uLeaf := by
        have hget : p.getVert (h - 1) = uLeaf := by
          rw [← hplen, Walk.getVert_length]
        rwa [hjeq, hget] at hj_sec
      have hweq : w = uLeaf := by
        by_contra hne
        obtain ⟨c, ⟨hcu, _⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hsec_leaf, hne⟩
        exact (hT.isLeaf_iff.mp huLeaf) c hcu
      have hdist0 : T.dist (v ⟨h - 1, by omega⟩) w = 0 := by
        have hv_last : v ⟨h - 1, by omega⟩ = uLeaf := by simp [v]
        rw [hv_last, hweq, SimpleGraph.dist_self]
      omega
    · have hj_lt' : j < h - 1 := by omega
      refine ⟨⟨j, hj_lt⟩, ?_⟩
      have hvj : v ⟨j, hj_lt⟩ = (hex_sib j hj_lt').choose := by simp [v, hj_lt']
      have hvj_spec := (hex_sib j hj_lt').choose_spec
      rw [hvj]
      by_cases hwj : w = p.getVert j
      · have hdist1 : T.dist (hex_sib j hj_lt').choose w = 1 := by
          rw [hwj]
          exact dist_eq_one_iff_adj.mpr hvj_spec.1.adj.symm
        dsimp only
        omega
      · obtain ⟨c, ⟨hc_child, hwc⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hj_sec, hwj⟩
        have hc_ne_next : c ≠ p.getVert (j + 1) := by
          intro hceq
          have hj1_mem : j + 1 ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, hceq ▸ hwc⟩
          have hle : j + 1 ≤ j := Finset.le_max' S (j + 1) hj1_mem
          omega
        have hc_eq_sib : c = (hex_sib j hj_lt').choose := by
          have hcard2 : (hT.childrenFinset o (p.getVert j)).card = 2 := by
            have h2 := hfull (p.getVert j) (by rw [hp_dist j (by omega)]; omega)
            rwa [← hT.coe_childrenFinset, Set.ncard_coe_finset] at h2
          have hpair : ({p.getVert (j + 1), (hex_sib j hj_lt').choose} : Finset V) =
              hT.childrenFinset o (p.getVert j) := by
            apply Finset.eq_of_subset_of_card_le
            · intro z hz
              rw [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [hT.mem_childrenFinset_iff]
              rcases hz with rfl | rfl
              · exact hp_child j hj_lt'
              · exact hvj_spec.1
            · rw [Finset.card_pair hvj_spec.2.symm, hcard2]
          have hc_in : c ∈ ({p.getVert (j + 1), (hex_sib j hj_lt').choose} : Finset V) := by
            rw [hpair, hT.mem_childrenFinset_iff]
            exact hc_child
          rw [Finset.mem_insert, Finset.mem_singleton] at hc_in
          exact hc_in.resolve_left hc_ne_next
        have hw_sib : w ∈ hT.sector o (hex_sib j hj_lt').choose := hc_eq_sib ▸ hwc
        have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp hw_sib
        have hdist_sib : T.dist o (hex_sib j hj_lt').choose = j + 1 := by
          rw [(hT.isChild_iff_adj_and_dist_eq.mp hvj_spec.1).2, hp_dist j (by omega)]
        have hdist_w : T.dist o w ≤ h := by
          simpa [vertexLength_def] using hT.vertexLength_le_height o w
        dsimp only
        omega
  · rw [T.le_burningNumber_iff]
    intro m hm x hseq
    have hburn : T.burnedFinset m x = Finset.univ := by
      rwa [T.isBurningSeq_def] at hseq
    have hle := card_burnedFinset_inter_levelFinset_le hT hbin m x (h - 1)
    have hprev : (levelFinset T o (h - 1)).card = 2 ^ (h - 1) :=
      card_levelFinset_eq_two_pow hT fun v hv ↦ hfull v (by omega)
    rw [hburn, Finset.univ_inter, hprev] at hle
    have hpow : 2 ^ m ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    omega

/-- **Burning Number Conjecture for Complete Binary Trees Missing Two Leaves (`main.tex:311`)**:
Every complete binary tree missing at least `2` leaves at its last level satisfies
`b(T) ≤ ⌈√|V|⌉`. -/
theorem isWellBurnable_of_isCompleteBinaryTreeMissingTwoLeaves [Fintype V] (hT : T.IsTree) {o : V}
    (hcbt : IsCompleteBinaryTreeMissingTwoLeaves hT o) :
    T.IsWellBurnable := by
  rw [T.isWellBurnable_iff,
    burningNumber_eq_height_of_isCompleteBinaryTreeMissingTwoLeaves hT hcbt]
  apply le_natCeil_sqrt_of_pred_sq_lt
  have hh := two_le_height_of_isCompleteBinaryTreeMissingTwoLeaves hT hcbt
  have hcard := two_pow_height_le_card_of_isCompleteBinaryTreeMissingTwoLeaves hT hcbt
  have hsq := sq_add_two_le_two_pow_succ (hT.height o - 1)
  have hpow : hT.height o - 1 + 1 = hT.height o := by omega
  rw [hpow] at hsq
  omega

/-- **Burning Number Conjecture for Complete Binary Trees (`main.tex:176, 311`)**: Every complete
binary tree satisfies `b(T) ≤ ⌈√|V|⌉`. -/
theorem isWellBurnable_of_isCompleteBinaryTree [Fintype V] (hT : T.IsTree) {o : V}
    (hcbt : IsCompleteBinaryTree hT o) :
    T.IsWellBurnable := by
  classical
  have hcbt' := (isCompleteBinaryTree_iff hT).mp hcbt
  rcases hcbt' with ⟨hbin, hfull, _⟩
  by_cases h0 : hT.height o = 0
  · have hperf : IsPerfectBinaryTree hT o := by
      rw [isPerfectBinaryTree_iff, isFullBinaryTree_iff_ncard]
      refine ⟨fun v ↦ Or.inl ?_, fun v _ ↦ ?_⟩
      · have hvo : v = o := (hT.height_eq_zero_iff.mp h0) v
        have hch : hT.children o v = ∅ := by
          ext w
          simp only [hT.mem_children_iff, Set.mem_empty_iff_false, iff_false]
          intro hchild
          have hwo : w = o := (hT.height_eq_zero_iff.mp h0) w
          exact hchild.ne (hvo.trans hwo.symm)
        simp [hch]
      · have hvo : v = o := (hT.height_eq_zero_iff.mp h0) v
        simp [hvo, h0]
    exact isWellBurnable_of_isPerfectBinaryTree hT hperf
  · have hh : 1 ≤ hT.height o := by omega
    have hle : (levelSet T o (hT.height o)).ncard ≤ 2 ^ hT.height o := by
      rw [← coe_levelFinset, Set.ncard_coe_finset]
      exact card_levelFinset_le_two_pow hT hbin (hT.height o)
    by_cases hfull_last : (levelSet T o (hT.height o)).ncard = 2 ^ hT.height o
    · have hperf : IsPerfectBinaryTree hT o := by
        set h := hT.height o
        set b := h - 1
        have hhb : b + 1 = h := by omega
        have hprev_card : (levelFinset T o b).card = 2 ^ b :=
          card_levelFinset_eq_two_pow hT fun v hv ↦ hfull v (by omega)
        have hsum : ∑ u ∈ levelFinset T o b, (hT.childrenFinset o u).card =
            ∑ _u ∈ levelFinset T o b, 2 := by
          rw [← card_levelFinset_succ_eq_sum_children hT o b, hhb]
          rw [Finset.sum_const, smul_eq_mul, hprev_card]
          have hcard : (levelFinset T o h).card = 2 ^ h := by
            rwa [← coe_levelFinset, Set.ncard_coe_finset] at hfull_last
          rw [hcard, ← hhb, pow_succ]
        have hall2_b : ∀ u ∈ levelFinset T o b, (hT.children o u).ncard = 2 := by
          intro u hu
          have hle_all : ∀ x ∈ levelFinset T o b, (hT.childrenFinset o x).card ≤ 2 := fun x _ ↦ by
            have := (isBinaryTree_iff_ncard hT).mp hbin x
            rwa [← hT.coe_childrenFinset, Set.ncard_coe_finset] at this
          have hEq := (Finset.sum_eq_sum_iff_of_le hle_all).mp hsum u hu
          rwa [← hT.coe_childrenFinset, Set.ncard_coe_finset]
        have hncard_lt : ∀ v : V, T.dist o v < h → (hT.children o v).ncard = 2 := fun v hv ↦ by
          by_cases hlt : T.dist o v + 1 < h
          · exact hfull v hlt
          · exact hall2_b v (mem_levelFinset_iff.mpr (by omega))
        have hncard_eq : ∀ v : V, T.dist o v = h → (hT.children o v).ncard = 0 := fun v hv ↦ by
          have hempty : hT.children o v = ∅ := by
            ext w
            simp only [hT.mem_children_iff, Set.mem_empty_iff_false, iff_false]
            intro hchild
            have hd := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
            have hle_w : T.dist o w ≤ h := by
              simpa [vertexLength_def] using hT.vertexLength_le_height o w
            omega
          simp [hempty]
        rw [isPerfectBinaryTree_iff, isFullBinaryTree_iff_ncard]
        refine ⟨fun v ↦ ?_, fun v hleaf ↦ ?_⟩
        · have hle_v : T.dist o v ≤ h := by
            simpa [vertexLength_def] using hT.vertexLength_le_height o v
          by_cases heq : T.dist o v = h
          · exact Or.inl (hncard_eq v heq)
          · exact Or.inr (hncard_lt v (by omega))
        · by_contra hne
          have hle_v : T.dist o v ≤ h := by
            simpa [vertexLength_def] using hT.vertexLength_le_height o v
          have h2 := hncard_lt v (by omega)
          rw [hT.isLeaf_def] at hleaf
          simp [hleaf] at h2
      exact isWellBurnable_of_isPerfectBinaryTree hT hperf
    · by_cases hone : (levelSet T o (hT.height o)).ncard = 2 ^ hT.height o - 1
      · exact isWellBurnable_of_needsOneLeafToBePerfect hT
          ((needsOneLeafToBePerfect_iff hT).mpr ⟨hbin, hh, hfull, hone⟩)
      · exact isWellBurnable_of_isCompleteBinaryTreeMissingTwoLeaves hT
          ((isCompleteBinaryTreeMissingTwoLeaves_iff hT).mpr ⟨hcbt, by omega⟩)

/-! ### 5. Non-Vacuity Witnesses (Theorems 1, 2, and 3) -/

private lemma children_pathGraph_three_one (v : Fin 3) :
    (isTree_pathGraph_add_one 2).children (1 : Fin 3) v =
      if v = 1 then ({0, 2} : Set (Fin 3)) else ∅ := by
  ext w
  rw [(isTree_pathGraph_add_one 2).mem_children_iff,
    (isTree_pathGraph_add_one 2).isChild_iff_adj_and_dist_eq, pathGraph_adj, dist_pathGraph,
    dist_pathGraph]
  fin_cases v <;> fin_cases w <;> simp

/-- Concrete non-vacuity witness for Theorem 1: `pathGraph 3` rooted at `1` is a perfect binary
tree of height `1` with burning number `2`. -/
theorem witness_isPerfectBinaryTree_pathGraph_three :
    IsPerfectBinaryTree (isTree_pathGraph_add_one 2) (1 : Fin 3) ∧
      (isTree_pathGraph_add_one 2).height (1 : Fin 3) = 1 ∧
      (pathGraph 3).burningNumber = 2 := by
  have hht : (isTree_pathGraph_add_one 2).height (1 : Fin 3) = 1 := by
    apply le_antisymm
    · rw [(isTree_pathGraph_add_one 2).height_le_iff]
      intro v
      rw [vertexLength_def, dist_pathGraph]
      fin_cases v <;> decide
    · have hle := (isTree_pathGraph_add_one 2).vertexLength_le_height (1 : Fin 3) (0 : Fin 3)
      rw [vertexLength_def, dist_pathGraph] at hle
      exact hle
  have hperf : IsPerfectBinaryTree (isTree_pathGraph_add_one 2) (1 : Fin 3) := by
    rw [isPerfectBinaryTree_iff, isFullBinaryTree_iff_ncard]
    refine ⟨fun v ↦ ?_, fun v hv ↦ ?_⟩
    · rw [children_pathGraph_three_one v]
      fin_cases v
      · left; simp
      · right
        change ({(0 : Fin 3), 2} : Set (Fin 3)).ncard = 2
        rw [Set.ncard_pair (by decide)]
      · left; simp
    · rw [(isTree_pathGraph_add_one 2).isLeaf_def, children_pathGraph_three_one v] at hv
      rw [hht, dist_pathGraph]
      fin_cases v
      · decide
      · exfalso
        have h0 : (0 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := by simp
        change ({0, 2} : Set (Fin 3)) = ∅ at hv
        rw [hv] at h0
        exact h0
      · decide
  exact ⟨hperf, hht, by
    rw [burningNumber_eq_height_add_one_of_isPerfectBinaryTree _ hperf, hht]⟩

private lemma children_pathGraph_two_zero (v : Fin 2) :
    (isTree_pathGraph_add_one 1).children (0 : Fin 2) v =
      if v = 0 then ({1} : Set (Fin 2)) else ∅ := by
  ext w
  rw [(isTree_pathGraph_add_one 1).mem_children_iff,
    (isTree_pathGraph_add_one 1).isChild_iff_adj_and_dist_eq, pathGraph_adj, dist_pathGraph,
    dist_pathGraph]
  fin_cases v <;> fin_cases w <;> simp

/-- Concrete non-vacuity witness for Theorem 2: `pathGraph 2` rooted at `0` needs one leaf to be
perfect, has height `1`, and has burning number `2`. -/
theorem witness_needsOneLeafToBePerfect_pathGraph_two :
    NeedsOneLeafToBePerfect (isTree_pathGraph_add_one 1) (0 : Fin 2) ∧
      (isTree_pathGraph_add_one 1).height (0 : Fin 2) = 1 ∧
      (pathGraph 2).burningNumber = 2 := by
  have hht : (isTree_pathGraph_add_one 1).height (0 : Fin 2) = 1 := by
    apply le_antisymm
    · rw [(isTree_pathGraph_add_one 1).height_le_iff]
      intro v
      rw [vertexLength_def, dist_pathGraph]
      fin_cases v <;> decide
    · have hle := (isTree_pathGraph_add_one 1).vertexLength_le_height (0 : Fin 2) (1 : Fin 2)
      rw [vertexLength_def, dist_pathGraph] at hle
      exact hle
  have hpft : NeedsOneLeafToBePerfect (isTree_pathGraph_add_one 1) (0 : Fin 2) := by
    rw [needsOneLeafToBePerfect_iff, isBinaryTree_iff_ncard]
    refine ⟨fun v ↦ ?_, by omega, fun v hv ↦ by omega, ?_⟩
    · rw [children_pathGraph_two_zero v]
      fin_cases v <;> simp
    · rw [hht]
      have hset : levelSet (pathGraph 2) (0 : Fin 2) 1 = {1} := by
        ext w
        rw [mem_levelSet_iff, dist_pathGraph, Set.mem_singleton_iff]
        fin_cases w <;> decide
      rw [hset, Set.ncard_singleton]
      decide
  exact ⟨hpft, hht, by
    rw [burningNumber_eq_height_add_one_of_needsOneLeafToBePerfect _ hpft, hht]⟩

private lemma children_pathGraph_four_one (v : Fin 4) :
    (isTree_pathGraph_add_one 3).children (1 : Fin 4) v =
      if v = 1 then ({0, 2} : Set (Fin 4))
      else if v = 2 then ({3} : Set (Fin 4))
      else ∅ := by
  ext w
  rw [(isTree_pathGraph_add_one 3).mem_children_iff,
    (isTree_pathGraph_add_one 3).isChild_iff_adj_and_dist_eq, pathGraph_adj, dist_pathGraph,
    dist_pathGraph]
  fin_cases v <;> fin_cases w <;> simp

/-- Concrete non-vacuity witness for Theorem 3: `pathGraph 4` rooted at `1` is a complete binary
tree of height `2` missing `3 ≥ 2` leaves at its last level, with burning number `2`. -/
theorem witness_isCompleteBinaryTreeMissingTwoLeaves_pathGraph_four :
    IsCompleteBinaryTreeMissingTwoLeaves (isTree_pathGraph_add_one 3) (1 : Fin 4) ∧
      (isTree_pathGraph_add_one 3).height (1 : Fin 4) = 2 ∧
      (pathGraph 4).burningNumber = 2 := by
  have hht : (isTree_pathGraph_add_one 3).height (1 : Fin 4) = 2 := by
    apply le_antisymm
    · rw [(isTree_pathGraph_add_one 3).height_le_iff]
      intro v
      rw [vertexLength_def, dist_pathGraph]
      fin_cases v <;> decide
    · have hle := (isTree_pathGraph_add_one 3).vertexLength_le_height (1 : Fin 4) (3 : Fin 4)
      rw [vertexLength_def, dist_pathGraph] at hle
      exact hle
  have hcbt : IsCompleteBinaryTreeMissingTwoLeaves (isTree_pathGraph_add_one 3) (1 : Fin 4) := by
    rw [isCompleteBinaryTreeMissingTwoLeaves_iff, isCompleteBinaryTree_iff, isBinaryTree_iff_ncard]
    refine ⟨⟨fun v ↦ ?_, fun v hv ↦ ?_, ?_⟩, ?_⟩
    · rw [children_pathGraph_four_one v]
      fin_cases v
      · simp
      · change ({(0 : Fin 4), 2} : Set (Fin 4)).ncard ≤ 2
        rw [Set.ncard_pair (by decide)]
      · simp
      · simp
    · rw [hht, dist_pathGraph] at hv
      have hv1 : v = 1 := by
        fin_cases v <;> simp_all
      subst hv1
      rw [children_pathGraph_four_one]
      change ({(0 : Fin 4), 2} : Set (Fin 4)).ncard = 2
      rw [Set.ncard_pair (by decide)]
    · have hset :
          {v : Fin 4 |
            (pathGraph 4).dist 1 v + 1 = (isTree_pathGraph_add_one 3).height 1 ∧
              ((isTree_pathGraph_add_one 3).children 1 v).ncard = 1} = {2} := by
        ext v
        rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, hht, dist_pathGraph,
          children_pathGraph_four_one v]
        fin_cases v
        · simp
        · simp [Set.ncard_pair (by decide : (0 : Fin 4) ≠ 2)]
        · simp
        · simp
      rw [hset, Set.ncard_singleton]
    · rw [hht]
      have hset : levelSet (pathGraph 4) (1 : Fin 4) 2 = {3} := by
        ext w
        rw [mem_levelSet_iff, dist_pathGraph, Set.mem_singleton_iff]
        fin_cases w <;> decide
      rw [hset, Set.ncard_singleton]
      decide
  exact ⟨hcbt, hht, by
    rw [burningNumber_eq_height_of_isCompleteBinaryTreeMissingTwoLeaves _ hcbt, hht]⟩

end Papers.arxiv_2308_02825
