module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mandal, "A short note on cospectral
   and integral chain graphs for Seidel matrix", arXiv:2308.00340 (v1),
   https://arxiv.org/abs/2308.00340. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00340.Quotient
public import PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Threshold Seidel Eigenvalue Counts and Chain Seidel Multiplicity Bounds

Formalizes the threshold-graph Seidel eigenvalue theorem and switching-class regularity corollary in
Subsection 1.2 (`main.tex:75-80`) together with the chain-graph `-1` Seidel multiplicity formula and
equitable-quotient multiplicity bound in Subsection 1.3 (`main.tex:111-119`) of `arXiv:2308.00340v1`
(*"A short note on cospectral and integral chain graphs for Seidel matrix"*, Santanu Mandal). All
results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_00340.seidelMatrix_compl`,
  `Papers.arxiv_2308_00340.distinctSeidelEigenvalues_compl`: complement negation of the Seidel
  matrix and complement invariance of `distinctSeidelEigenvalues`.
* `distinctSeidelEigenvalues_ne_three_of_isThresholdGraph`,
  `not_three_distinctSeidelEigenvalues_and_hasRegularInSwitchingClass_of_isThresholdGraph`,
  `distinctSeidelEigenvalues_diamondGraph`: no finite threshold graph has
  precisely three distinct Seidel eigenvalues, its switching-class regularity consequence, and the
  `4`-eigenvalue diamond-graph witness.
* `Papers.arxiv_2308_00340.finrank_ker_chainQuotient_add_one`,
  `Papers.arxiv_2308_00340.count_neg_one_charpoly_chainQuotient`,
  `Papers.arxiv_2308_00340.count_neg_one_charpoly_seidelMatrix_chainGraph`,
  `Papers.arxiv_2308_00340.count_neg_one_charpoly_seidelMatrix_chainGraph_card`: exact
  multiplicity `n - 2k + 1` of `-1` as a Seidel eigenvalue of `chainGraph s t`.
* `Papers.arxiv_2308_00340.count_roots_charpoly_chainQuotient_le_two`,
  `Papers.arxiv_2308_00340.count_three_charpoly_chainQuotient_one_two_two_one`: every eigenvalue
  of `chainQuotient s t` has multiplicity at most `2`, with sharpness on `0 1^2 0^2 1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.00340v1`):
* Subsection 1.2 (`main.tex:77-80`): `distinctSeidelEigenvalues_ne_three_of_isThresholdGraph`
  (Mandal–Mehatari) and
  `not_three_distinctSeidelEigenvalues_and_hasRegularInSwitchingClass_of_isThresholdGraph`.
* Subsection 1.3 (`main.tex:111-119`): `finrank_ker_chainQuotient_add_one`,
  `count_neg_one_charpoly_chainQuotient`, `count_neg_one_charpoly_seidelMatrix_chainGraph`,
  `count_neg_one_charpoly_seidelMatrix_chainGraph_card`,
  `count_roots_charpoly_chainQuotient_le_two` (Mandal–Mehatari–Das), and
  `count_three_charpoly_chainQuotient_one_two_two_one`.

## Formalization Notes

None in this module. See `README.md#formalization-notes`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2308_00340

private lemma mem_ker_mulVecLin_sub_smul {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (μ : ℝ) (v : ι → ℝ) :
    v ∈ LinearMap.ker (M.mulVecLin - μ • LinearMap.id) ↔ M *ᵥ v = μ • v := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Matrix.mulVecLin_apply, sub_eq_zero]

/-! ### 1. Threshold Graphs Cannot Have Precisely Three Distinct Seidel Eigenvalues -/

section ThresholdSeidel

/-- Taking the graph complement negates the Seidel matrix over any ring `R`. -/
theorem seidelMatrix_compl {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (R : Type*) [Ring R] :
    Gᶜ.seidelMatrix R = -G.seidelMatrix R := by
  ext x y
  rw [SimpleGraph.seidelMatrix_apply, Matrix.neg_apply, SimpleGraph.seidelMatrix_apply]
  by_cases hxy : x = y
  · simp [hxy]
  · by_cases hadj : G.Adj x y <;> simp [hxy, SimpleGraph.compl_adj, hadj]

/-- A finite simple graph and its complement have the same number of distinct real Seidel
eigenvalues. -/
theorem distinctSeidelEigenvalues_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    distinctSeidelEigenvalues Gᶜ = distinctSeidelEigenvalues G := by
  rw [distinctSeidelEigenvalues_def, distinctSeidelEigenvalues_def, seidelMatrix_compl]
  have hspec :
      spectrum ℝ (-G.seidelMatrix ℝ) = (fun x : ℝ ↦ -x) '' spectrum ℝ (G.seidelMatrix ℝ) := by
    ext x
    simp only [Set.mem_image]
    refine ⟨fun hx ↦ ⟨-x, ?_, neg_neg x⟩, ?_⟩
    · rw [spectrum.mem_iff] at hx ⊢
      intro hu; apply hx
      have heq : algebraMap ℝ (Matrix V V ℝ) x - -G.seidelMatrix ℝ =
          -(algebraMap ℝ (Matrix V V ℝ) (-x) - G.seidelMatrix ℝ) := by
        simp [map_neg, sub_eq_add_neg, add_comm]
      exact heq ▸ hu.neg
    · rintro ⟨y, hy, rfl⟩
      rw [spectrum.mem_iff] at hy ⊢
      intro hu; apply hy
      have heq : algebraMap ℝ (Matrix V V ℝ) y - G.seidelMatrix ℝ =
          -(algebraMap ℝ (Matrix V V ℝ) (-y) - -G.seidelMatrix ℝ) := by
        simp [map_neg, sub_eq_add_neg, add_comm]
      exact heq ▸ hu.neg
  rw [hspec, Set.ncard_image_of_injective _ neg_injective]

private lemma distinctSeidelEigenvalues_congr_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    distinctSeidelEigenvalues G₁ = distinctSeidelEigenvalues G₂ := by
  rw [distinctSeidelEigenvalues_def, distinctSeidelEigenvalues_def]
  congr 2; ext x y; simp [SimpleGraph.seidelMatrix_apply, h]

private def mergeFirstTwoBags {m : ℕ} (a : Fin (m + 2) → ℕ) : Fin (m + 1) → ℕ
  | ⟨0, _⟩ => a ⟨0, Nat.zero_lt_succ _⟩ + a ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
  | ⟨k + 1, hk⟩ => a ⟨k + 2, Nat.succ_lt_succ hk⟩

private def mergeFirstTwoBagsEquiv {m : ℕ} (a : Fin (m + 2) → ℕ) :
    (Σ i : Fin (m + 2), Fin (a i)) ≃ Σ j : Fin (m + 1), Fin (mergeFirstTwoBags a j) where
  toFun
    | ⟨⟨0, _⟩, x⟩ => ⟨⟨0, Nat.zero_lt_succ _⟩, finSumFinEquiv (.inl x)⟩
    | ⟨⟨1, _⟩, x⟩ => ⟨⟨0, Nat.zero_lt_succ _⟩, finSumFinEquiv (.inr x)⟩
    | ⟨⟨k + 2, hk⟩, x⟩ => ⟨⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩, x⟩
  invFun
    | ⟨⟨0, _⟩, y⟩ =>
      match finSumFinEquiv.symm y with
      | .inl x => ⟨⟨0, Nat.zero_lt_succ _⟩, x⟩
      | .inr x => ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩, x⟩
    | ⟨⟨k + 1, hk⟩, x⟩ => ⟨⟨k + 2, Nat.succ_lt_succ hk⟩, x⟩
  left_inv
    | ⟨⟨0, _⟩, x⟩ => by
      dsimp only [mergeFirstTwoBags]
      rw [Equiv.symm_apply_apply]
    | ⟨⟨1, _⟩, x⟩ => by
      dsimp only [mergeFirstTwoBags]
      rw [Equiv.symm_apply_apply]
    | ⟨⟨k + 2, _⟩, _⟩ => rfl
  right_inv
    | ⟨⟨0, _⟩, y⟩ => by
      dsimp only [mergeFirstTwoBags]
      rcases h : finSumFinEquiv.symm y with x | x
      · exact congrArg (Sigma.mk _) (finSumFinEquiv.eq_symm_apply.mp h.symm)
      · exact congrArg (Sigma.mk _) (finSumFinEquiv.eq_symm_apply.mp h.symm)
    | ⟨⟨k + 1, _⟩, _⟩ => rfl

private lemma mergeFirstTwoBagsEquiv_fst {m : ℕ} (a : Fin (m + 2) → ℕ)
    (u : Σ i : Fin (m + 2), Fin (a i)) :
    (mergeFirstTwoBagsEquiv a u).1 = match u.1 with
      | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
      | ⟨1, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
      | ⟨k + 2, hk⟩ => ⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩ := by
  rcases u with ⟨⟨_ | _ | k, _⟩, _⟩ <;> rfl

private lemma thresholdBagType_true_add_two (n : ℕ) :
    SimpleGraph.thresholdBagType true (n + 2) = SimpleGraph.thresholdBagType false (n + 1) := by
  rw [SimpleGraph.thresholdBagType_succ, SimpleGraph.not_thresholdBagType]; rfl

private def mergeFirstTwoBagsIso {m : ℕ} (a : Fin (m + 2) → ℕ)
    (ha0 : a ⟨0, Nat.zero_lt_succ _⟩ ≤ 1) :
    SimpleGraph.thresholdBagGraph true a ≃g
      SimpleGraph.thresholdBagGraph false (mergeFirstTwoBags a) where
  toEquiv := mergeFirstTwoBagsEquiv a
  map_rel_iff' {u v} := by
    rw [SimpleGraph.thresholdBagGraph_adj, SimpleGraph.thresholdBagGraph_adj]
    change (mergeFirstTwoBagsEquiv a u ≠ mergeFirstTwoBagsEquiv a v ∧ _) ↔ _
    rw [(mergeFirstTwoBagsEquiv a).injective.ne_iff, mergeFirstTwoBagsEquiv_fst,
      mergeFirstTwoBagsEquiv_fst]
    refine and_congr_right fun huv ↦ ?_
    rcases u with ⟨⟨_ | _ | k₁, hi⟩, x⟩ <;> rcases v with ⟨⟨_ | _ | k₂, hj⟩, y⟩
    · have hxy : x = y := Fin.ext (by have := x.isLt; have := y.isLt; omega)
      exact absurd (congrArg (Sigma.mk (⟨0, hi⟩ : Fin (m + 2))) hxy) huv
    · dsimp only
      rw [max_self, max_eq_right (Fin.le_def.mpr (Nat.zero_le 1))]; rfl
    · dsimp only
      rw [max_eq_right (Fin.le_def.mpr (Nat.zero_le _)),
        max_eq_right (Fin.le_def.mpr (Nat.zero_le _))]
      change SimpleGraph.thresholdBagType false (k₂ + 1) = true ↔
        SimpleGraph.thresholdBagType true (k₂ + 2) = true
      rw [thresholdBagType_true_add_two]
    · dsimp only
      rw [max_self, max_eq_left (Fin.le_def.mpr (Nat.zero_le 1))]; rfl
    · dsimp only
      rw [max_self, max_self]; rfl
    · dsimp only
      rw [max_eq_right (Fin.le_def.mpr (Nat.zero_le _)),
        max_eq_right (Fin.le_def.mpr (Nat.succ_le_succ (Nat.zero_le _)))]
      change SimpleGraph.thresholdBagType false (k₂ + 1) = true ↔
        SimpleGraph.thresholdBagType true (k₂ + 2) = true
      rw [thresholdBagType_true_add_two]
    · dsimp only
      rw [max_eq_left (Fin.le_def.mpr (Nat.zero_le _)),
        max_eq_left (Fin.le_def.mpr (Nat.zero_le _))]
      change SimpleGraph.thresholdBagType false (k₁ + 1) = true ↔
        SimpleGraph.thresholdBagType true (k₁ + 2) = true
      rw [thresholdBagType_true_add_two]
    · dsimp only
      rw [max_eq_left (Fin.le_def.mpr (Nat.zero_le _)),
        max_eq_left (Fin.le_def.mpr (Nat.succ_le_succ (Nat.zero_le _)))]
      change SimpleGraph.thresholdBagType false (k₁ + 1) = true ↔
        SimpleGraph.thresholdBagType true (k₁ + 2) = true
      rw [thresholdBagType_true_add_two]
    · dsimp only
      have hm1 : (max (⟨k₁ + 1, Nat.lt_of_succ_lt_succ hi⟩ : Fin (m + 1))
          ⟨k₂ + 1, Nat.lt_of_succ_lt_succ hj⟩).val = max k₁ k₂ + 1 := by
        rcases le_total k₁ k₂ with h | h
        · rw [max_eq_right (Fin.le_def.mpr (Nat.add_le_add_right h 1)), max_eq_right h]
        · rw [max_eq_left (Fin.le_def.mpr (Nat.add_le_add_right h 1)), max_eq_left h]
      have hm2 : (max (⟨k₁ + 2, hi⟩ : Fin (m + 2)) ⟨k₂ + 2, hj⟩).val = max k₁ k₂ + 2 := by
        rcases le_total k₁ k₂ with h | h
        · rw [max_eq_right (Fin.le_def.mpr (Nat.add_le_add_right h 2)), max_eq_right h]
        · rw [max_eq_left (Fin.le_def.mpr (Nat.add_le_add_right h 2)), max_eq_left h]
      rw [hm1, hm2, thresholdBagType_true_add_two]

private def thresholdSign (i : ℕ) : ℝ :=
  if i % 2 = 0 then 1 else -1

private lemma thresholdSign_succ (i : ℕ) : thresholdSign (i + 1) = -thresholdSign i := by
  simp only [thresholdSign]
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [show (i + 1) % 2 = 1 by omega]; simp [h]
  · rw [show (i + 1) % 2 = 0 by omega]; simp [h]

private lemma thresholdSign_mul_self (i : ℕ) : thresholdSign i * thresholdSign i = 1 := by
  simp only [thresholdSign]
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

private lemma thresholdSign_ne_zero (i : ℕ) : thresholdSign i ≠ 0 := by
  intro h0
  have := thresholdSign_mul_self i
  rw [h0, mul_zero] at this
  exact zero_ne_one this

private def thresholdInterBlock (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ thresholdSign (max i j).val

private lemma isSymm_thresholdInterBlock (r : ℕ) : (thresholdInterBlock r).IsSymm := by
  ext i j; simp [thresholdInterBlock, max_comm]

private def thresholdQuotient {r : ℕ} (a : Fin r → ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.shiftedBlockEquitableQuotient a (fun _ ↦ 0) (fun i ↦ thresholdSign i.val)
    (thresholdInterBlock r)

private lemma seidelMatrix_thresholdBagGraph_false {r : ℕ} (a : Fin r → ℕ) :
    (SimpleGraph.thresholdBagGraph false a).seidelMatrix ℝ =
      Matrix.shiftedBlockEquitableMatrix a (fun _ ↦ 0) (fun i ↦ thresholdSign i.val)
        (thresholdInterBlock r) := by
  ext u v
  rw [SimpleGraph.seidelMatrix_apply, Matrix.shiftedBlockEquitableMatrix_apply]
  by_cases huv : u = v
  · simp [huv]
  · have hm_eq : (max u.1 v.1).val = max u.1.val v.1.val := by
      rcases le_total u.1 v.1 with h | h
      · rw [max_eq_right h, max_eq_right (Fin.le_def.mp h)]
      · rw [max_eq_left h, max_eq_left (Fin.le_def.mp h)]
    simp only [huv, ne_eq, not_false_eq_true, true_and, ↓reduceIte,
      SimpleGraph.thresholdBagGraph_adj, SimpleGraph.thresholdBagType_false_eq_true_iff,
      thresholdInterBlock, Matrix.of_apply, thresholdSign, hm_eq]
    by_cases h1 : u.1 = v.1
    · rw [h1, max_self]
      rcases Nat.mod_two_eq_zero_or_one v.1.val with hm | hm <;> simp [hm]
    · rcases Nat.mod_two_eq_zero_or_one (max u.1.val v.1.val) with hm | hm <;> simp [hm, h1]

private lemma roots_seidelMatrix_thresholdBagGraph_false {r : ℕ} {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) :
    ((SimpleGraph.thresholdBagGraph false a).seidelMatrix ℝ).charpoly.roots =
      (thresholdQuotient a).charpoly.roots +
        ∑ i : Fin r, Multiset.replicate (a i - 1) (-thresholdSign i.val) := by
  rw [seidelMatrix_thresholdBagGraph_false,
    Matrix.roots_charpoly_shiftedBlockEquitableMatrix a ha, ← thresholdQuotient]
  simp only [zero_sub]

private def bagPrefixSum {r : ℕ} (a : Fin r → ℕ) (x : Fin r → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.val < m), (a j : ℝ) * x j

private lemma bagPrefixSum_zero {r : ℕ} (a : Fin r → ℕ) (x : Fin r → ℝ) :
    bagPrefixSum a x 0 = 0 := by
  simp [bagPrefixSum]

private lemma bagPrefixSum_succ {r : ℕ} (a : Fin r → ℕ) (x : Fin r → ℝ) {m : ℕ} (hm : m < r) :
    bagPrefixSum a x (m + 1) = bagPrefixSum a x m + (a ⟨m, hm⟩ : ℝ) * x ⟨m, hm⟩ := by
  simp only [bagPrefixSum]
  have hfilt : Finset.univ.filter (fun j : Fin r ↦ j.val < m + 1) =
      insert (⟨m, hm⟩ : Fin r) (Finset.univ.filter (fun j : Fin r ↦ j.val < m)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨m, hm⟩ : Fin r) ∉ Finset.univ.filter (fun j : Fin r ↦ j.val < m) := by simp
  rw [hfilt, Finset.sum_insert hnot, add_comm]

private lemma thresholdQuotient_mulVec_apply {r : ℕ} {a : Fin r → ℕ} (ha : ∀ i, 1 ≤ a i)
    (x : Fin r → ℝ) (i : Fin r) :
    (thresholdQuotient a *ᵥ x) i =
      (∑ j : Fin r, thresholdSign (max i j).val * ((a j : ℝ) * x j)) -
        thresholdSign i.val * x i := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin r, thresholdQuotient a i j * x j =
      thresholdSign (max i j).val * ((a j : ℝ) * x j) -
        if j = i then thresholdSign i.val * x i else 0 := by
    intro j
    simp only [thresholdQuotient, Matrix.shiftedBlockEquitableQuotient_apply, thresholdInterBlock,
      Matrix.of_apply, zero_add]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, max_self, Nat.cast_sub (ha i), Nat.cast_one]; ring
    · have hji : j ≠ i := Ne.symm hij; simp only [hij, hji, ↓reduceIte, sub_zero]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

private lemma thresholdQuotient_diff_eq {r : ℕ} {a : Fin r → ℕ} (ha : ∀ i, 1 ≤ a i)
    {x : Fin r → ℝ} {μ : ℝ} (hx : thresholdQuotient a *ᵥ x = μ • x) {k : ℕ} (hk : k + 1 < r) :
    2 * thresholdSign k * bagPrefixSum a x (k + 1) =
      (μ + thresholdSign k) * x ⟨k, by omega⟩ -
        (μ - thresholdSign k) * x ⟨k + 1, hk⟩ := by
  let i₁ : Fin r := ⟨k, by omega⟩
  let i₂ : Fin r := ⟨k + 1, hk⟩
  have h1 := congrFun hx i₁
  have h2 := congrFun hx i₂
  rw [thresholdQuotient_mulVec_apply ha, Pi.smul_apply, smul_eq_mul] at h1 h2
  have hsum : (∑ j : Fin r, thresholdSign (max i₁ j).val * ((a j : ℝ) * x j)) -
      (∑ j : Fin r, thresholdSign (max i₂ j).val * ((a j : ℝ) * x j)) =
      2 * thresholdSign k * bagPrefixSum a x (k + 1) := by
    rw [← Finset.sum_sub_distrib, bagPrefixSum, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r ↦ j.val < k + 1)]
    have hright : ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ ¬ j.val < k + 1),
        (thresholdSign (max i₁ j).val * ((a j : ℝ) * x j) -
          thresholdSign (max i₂ j).val * ((a j : ℝ) * x j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hge : k + 1 ≤ j.val := by simp only [Finset.mem_filter] at hj; omega
      have hm1 : max i₁ j = j := max_eq_right (Fin.le_def.mpr (by dsimp [i₁]; omega))
      have hm2 : max i₂ j = j := max_eq_right (Fin.le_def.mpr hge)
      rw [hm1, hm2, sub_self]
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt : j.val ≤ k := by simp only [Finset.mem_filter] at hj; omega
    have hm1 : max i₁ j = i₁ := max_eq_left (Fin.le_def.mpr hlt)
    have hm2 : max i₂ j = i₂ := max_eq_left (Fin.le_def.mpr (by dsimp [i₂]; omega))
    rw [hm1, hm2]
    change thresholdSign k * _ - thresholdSign (k + 1) * _ = _
    rw [thresholdSign_succ k]; ring
  have hi₁ : thresholdSign i₁.val = thresholdSign k := rfl
  have hi₂ : thresholdSign i₂.val = -thresholdSign k := thresholdSign_succ k
  rw [hi₁] at h1; rw [hi₂] at h2
  linarith

private lemma thresholdQuotient_last_eq {n : ℕ} {a : Fin (n + 1) → ℕ}
    (ha : ∀ i, 1 ≤ a i) {x : Fin (n + 1) → ℝ} {μ : ℝ}
    (hx : thresholdQuotient a *ᵥ x = μ • x) :
    thresholdSign n * bagPrefixSum a x (n + 1) -
      thresholdSign n * x ⟨n, Nat.lt_succ_self n⟩ = μ * x ⟨n, Nat.lt_succ_self n⟩ := by
  let iLast : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hlast := congrFun hx iLast
  rw [thresholdQuotient_mulVec_apply ha, Pi.smul_apply, smul_eq_mul] at hlast
  have hsum : ∑ j : Fin (n + 1), thresholdSign (max iLast j).val * ((a j : ℝ) * x j) =
      thresholdSign n * bagPrefixSum a x (n + 1) := by
    rw [bagPrefixSum, Finset.mul_sum]
    have huniv : Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val < n + 1) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ ↦ j.isLt
    rw [huniv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm : max iLast j = iLast := max_eq_left (Fin.le_def.mpr (by dsimp [iLast]; omega))
    rw [hm]
  rwa [hsum] at hlast

private lemma eq_zero_of_thresholdQuotient_eigenvec_ne_pm_one {r : ℕ} (hr : 1 ≤ r)
    {a : Fin r → ℕ} (ha : ∀ i, 1 ≤ a i) {x : Fin r → ℝ} {μ : ℝ} (hμ1 : μ ≠ 1) (hμn1 : μ ≠ -1)
    (hx : thresholdQuotient a *ᵥ x = μ • x) (hx0 : x ⟨0, hr⟩ = 0) : x = 0 := by
  have hall : ∀ m : ℕ, ∀ j ≤ m, (hj : j < r) → x ⟨j, hj⟩ = 0 := by
    intro m
    induction m with
    | zero =>
      intro j hj hm
      obtain rfl : j = 0 := by omega
      exact hx0
    | succ k ih =>
      intro j hj hm
      rcases lt_or_eq_of_le hj with hlt | rfl
      · exact ih j (Nat.le_of_lt_succ hlt) hm
      · have hpref : bagPrefixSum a x (k + 1) = 0 := by
          refine Finset.sum_eq_zero fun idx hidx ↦ ?_
          have hlt : idx.val ≤ k := by have := (Finset.mem_filter.mp hidx).2; omega
          have h0 : x idx = 0 := ih idx.val hlt idx.isLt
          simp [h0]
        have hxk : x ⟨k, by omega⟩ = 0 := ih k le_rfl (by omega)
        have hdiff := thresholdQuotient_diff_eq ha hx hm
        rw [hpref, hxk] at hdiff
        have hmul : (μ - thresholdSign k) * x ⟨k + 1, hm⟩ = 0 := by linarith
        have hne : μ - thresholdSign k ≠ 0 := by
          simp only [thresholdSign]
          rcases Nat.mod_two_eq_zero_or_one k with hp | hp
          · simp only [hp, ↓reduceIte]; exact sub_ne_zero.mpr hμ1
          · simp only [hp, show (1 : ℕ) = 0 ↔ False by decide, ↓reduceIte, sub_neg_eq_add]
            exact fun h0 ↦ hμn1 (by linarith)
        exact (mul_eq_zero.mp hmul).resolve_left hne
  ext ⟨j, hj⟩; exact hall j j le_rfl hj

private lemma thresholdQuotient_last_eq_of_pos {r : ℕ} (hr : 1 ≤ r) {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) {x : Fin r → ℝ} {μ : ℝ} (hx : thresholdQuotient a *ᵥ x = μ • x) :
    thresholdSign (r - 1) * bagPrefixSum a x r -
      thresholdSign (r - 1) * x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ =
        μ * x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  simpa using thresholdQuotient_last_eq ha hx

private lemma thresholdQuotient_two_step {r : ℕ} {a : Fin r → ℕ} (ha : ∀ i, 1 ≤ a i)
    {x : Fin r → ℝ} {μ : ℝ} (hx : thresholdQuotient a *ᵥ x = μ • x) {k : ℕ} (hk2 : k + 2 < r)
    (hsk : thresholdSign k = -μ) (hPk : bagPrefixSum a x k = 0) :
    x ⟨k, by omega⟩ = 0 ∧ x ⟨k + 1, by omega⟩ = 0 ∧ bagPrefixSum a x (k + 2) = 0 := by
  have hsnz := thresholdSign_ne_zero k
  have hμ : μ = -thresholdSign k := by linarith
  have hk1 : k + 1 < r := by omega
  have hd1 := thresholdQuotient_diff_eq ha hx hk1
  have hP1 : bagPrefixSum a x (k + 1) = x ⟨k + 1, hk1⟩ := by
    have hmul : thresholdSign k * (bagPrefixSum a x (k + 1) - x ⟨k + 1, hk1⟩) = 0 := by
      rw [hμ] at hd1; linear_combination hd1 / 2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsnz)
  have hd2 := thresholdQuotient_diff_eq ha hx hk2
  rw [thresholdSign_succ k] at hd2
  have hP2 : bagPrefixSum a x (k + 2) = x ⟨k + 1, hk1⟩ := by
    have hmul : thresholdSign k * (bagPrefixSum a x (k + 2) - x ⟨k + 1, hk1⟩) = 0 := by
      rw [hμ] at hd2; linear_combination -hd2 / 2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsnz)
  have hsucc2 := bagPrefixSum_succ a x hk1
  have ha1_pos : (0 : ℝ) < (a ⟨k + 1, hk1⟩ : ℝ) := Nat.cast_pos.mpr (ha ⟨k + 1, hk1⟩)
  have hx1 : x ⟨k + 1, hk1⟩ = 0 := by
    have hmul : (a ⟨k + 1, hk1⟩ : ℝ) * x ⟨k + 1, hk1⟩ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left ha1_pos.ne'
  have hP1_zero : bagPrefixSum a x (k + 1) = 0 := by rw [hP1, hx1]
  have hP2_zero : bagPrefixSum a x (k + 2) = 0 := by rw [hP2, hx1]
  have hsucc1 := bagPrefixSum_succ a x (show k < r by omega)
  have ha0_pos : (0 : ℝ) < (a ⟨k, by omega⟩ : ℝ) := Nat.cast_pos.mpr (ha ⟨k, by omega⟩)
  have hx0 : x ⟨k, by omega⟩ = 0 := by
    have hmul : (a ⟨k, by omega⟩ : ℝ) * x ⟨k, by omega⟩ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left ha0_pos.ne'
  exact ⟨hx0, hx1, hP2_zero⟩

private lemma thresholdQuotient_eigenvec_pm_one_aux :
    ∀ (m : ℕ) {r : ℕ} (hr : 1 ≤ r) {a : Fin r → ℕ} (_ : ∀ i, 1 ≤ a i)
      {x : Fin r → ℝ} {μ : ℝ} (_ : thresholdQuotient a *ᵥ x = μ • x)
      {k : ℕ} (_ : k + m + 1 = r) (_ : thresholdSign k = -μ) (_ : bagPrefixSum a x k = 0)
      (_ : ∀ j (hj : j < r), j < k → x ⟨j, hj⟩ = 0),
      ((r - k) % 2 = 1 → x = 0) ∧
        (x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = 0 → x = 0) ∧
        (2 ≤ a ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ → x = 0)
  | 0, r, hr, a, ha, x, μ, hx, k, hkr, hsk, hPk, h0 => by
    have hlast := thresholdQuotient_last_eq_of_pos hr ha hx
    have hμ : μ = -thresholdSign k := by linarith
    have hs_last : thresholdSign (r - 1) = thresholdSign k :=
      congrArg thresholdSign (by omega : r - 1 = k)
    have hsnz := thresholdSign_ne_zero k
    have hPr : bagPrefixSum a x r = 0 := by
      rw [hs_last, hμ] at hlast
      have hmul : thresholdSign k * bagPrefixSum a x r = 0 := by linear_combination hlast
      exact (mul_eq_zero.mp hmul).resolve_left hsnz
    have hsucc := bagPrefixSum_succ a x (show k < r by omega)
    rw [show k + 1 = r by omega] at hsucc
    have hak : (0 : ℝ) < (a ⟨k, by omega⟩ : ℝ) := Nat.cast_pos.mpr (ha ⟨k, by omega⟩)
    have hxk : x ⟨k, by omega⟩ = 0 := by
      have hmul : (a ⟨k, by omega⟩ : ℝ) * x ⟨k, by omega⟩ = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hak.ne'
    have hx_zero : x = 0 := by
      ext ⟨j, hj⟩
      rcases lt_or_eq_of_le (show j ≤ k by omega) with hlt | rfl
      · exact h0 j hj hlt
      · exact hxk
    exact ⟨fun _ ↦ hx_zero, fun _ ↦ hx_zero, fun _ ↦ hx_zero⟩
  | 1, r, hr, a, ha, x, μ, hx, k, hkr, hsk, hPk, h0 => by
    have hsnz := thresholdSign_ne_zero k
    have hμ : μ = -thresholdSign k := by linarith
    have hk1 : k + 1 < r := by omega
    have hd1 := thresholdQuotient_diff_eq ha hx hk1
    have hP1 : bagPrefixSum a x (k + 1) = x ⟨k + 1, hk1⟩ := by
      have hmul : thresholdSign k * (bagPrefixSum a x (k + 1) - x ⟨k + 1, hk1⟩) = 0 := by
        rw [hμ] at hd1; linear_combination hd1 / 2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsnz)
    have hlast := thresholdQuotient_last_eq_of_pos hr ha hx
    have hkeq : r - 1 = k + 1 := by omega
    have hs_last : thresholdSign (r - 1) = -thresholdSign k := by
      rw [hkeq, thresholdSign_succ]
    have hidx : (⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : Fin r) = ⟨k + 1, hk1⟩ :=
      Fin.ext hkeq
    rw [hs_last, hidx] at hlast
    have hPr : bagPrefixSum a x r = 2 * x ⟨k + 1, hk1⟩ := by
      have hmul : thresholdSign k * (bagPrefixSum a x r - 2 * x ⟨k + 1, hk1⟩) = 0 := by
        rw [hμ] at hlast; linear_combination -hlast
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsnz)
    have hsucc2 := bagPrefixSum_succ a x hk1
    rw [show k + 1 + 1 = r by omega] at hsucc2
    have hlast_rel : ((a ⟨k + 1, hk1⟩ : ℝ) - 1) * x ⟨k + 1, hk1⟩ = 0 := by linarith
    have hzero_of_last : x ⟨k + 1, hk1⟩ = 0 → x = 0 := fun hxlast ↦ by
      have hsucc1 := bagPrefixSum_succ a x (show k < r by omega)
      have hak : (0 : ℝ) < (a ⟨k, by omega⟩ : ℝ) := Nat.cast_pos.mpr (ha ⟨k, by omega⟩)
      have hxk : x ⟨k, by omega⟩ = 0 := by
        have hmul : (a ⟨k, by omega⟩ : ℝ) * x ⟨k, by omega⟩ = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hak.ne'
      ext ⟨j, hj⟩
      rcases lt_or_eq_of_le (show j ≤ k + 1 by omega) with hlt | rfl
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt2 | rfl
        · exact h0 j hj hlt2
        · exact hxk
      · exact hxlast
    refine ⟨fun hmod ↦ absurd hmod (by omega), fun hxl ↦ hzero_of_last (hidx ▸ hxl), fun ha2 ↦ ?_⟩
    rw [hidx] at ha2
    have hne : (a ⟨k + 1, hk1⟩ : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (a ⟨k + 1, hk1⟩ : ℝ) := by exact_mod_cast ha2
      linarith
    exact hzero_of_last ((mul_eq_zero.mp hlast_rel).resolve_left hne)
  | m + 2, r, hr, a, ha, x, μ, hx, k, hkr, hsk, hPk, h0 => by
    have hk2 : k + 2 < r := by omega
    obtain ⟨hxk, hxk1, hPk2⟩ := thresholdQuotient_two_step ha hx hk2 hsk hPk
    have hsk2 : thresholdSign (k + 2) = -μ := by
      rw [thresholdSign_succ (k + 1), thresholdSign_succ k, neg_neg, hsk]
    have h0' : ∀ j (hj : j < r), j < k + 2 → x ⟨j, hj⟩ = 0 := fun j hj hjlt ↦ by
      rcases lt_or_eq_of_le (show j ≤ k + 1 by omega) with hlt | rfl
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt2 | rfl
        · exact h0 j hj hlt2
        · exact hxk
      · exact hxk1
    have ih := thresholdQuotient_eigenvec_pm_one_aux m hr ha hx (k := k + 2)
      (by omega) hsk2 hPk2 h0'
    refine ⟨fun hmod ↦ ih.1 (by omega), ih.2.1, ih.2.2⟩

private lemma count_thresholdQuotient_eq_zero_of_ker_trivial {r : ℕ} {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) {μ : ℝ}
    (h0 : ∀ x : Fin r → ℝ, thresholdQuotient a *ᵥ x = μ • x → x = 0) :
    (thresholdQuotient a).charpoly.roots.count μ = 0 := by
  rw [thresholdQuotient,
    count_roots_charpoly_shiftedBlockEquitableQuotient_eq_finrank_ker a ha _ _
      (isSymm_thresholdInterBlock r) μ, ← thresholdQuotient]
  have hbot : LinearMap.ker ((thresholdQuotient a).mulVecLin - μ • LinearMap.id) = ⊥ := by
    ext v
    simp only [Submodule.mem_bot, mem_ker_mulVecLin_sub_smul]
    exact ⟨h0 v, fun hv ↦ by simp [hv]⟩
  rw [hbot, finrank_bot]

private lemma count_thresholdQuotient_le_one_of_eval_eq_zero {r : ℕ} {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) {μ : ℝ} (i₀ : Fin r)
    (hinj : ∀ x : Fin r → ℝ, thresholdQuotient a *ᵥ x = μ • x → x i₀ = 0 → x = 0) :
    (thresholdQuotient a).charpoly.roots.count μ ≤ 1 := by
  rw [thresholdQuotient,
    count_roots_charpoly_shiftedBlockEquitableQuotient_eq_finrank_ker a ha _ _
      (isSymm_thresholdInterBlock r) μ, ← thresholdQuotient]
  let K := LinearMap.ker ((thresholdQuotient a).mulVecLin - μ • LinearMap.id)
  let f : K →ₗ[ℝ] ℝ := (LinearMap.proj i₀).comp K.subtype
  have hf : Function.Injective f := fun u v huv ↦ by
    have hsub_mem : (u - v).1 ∈ K := (u - v).2
    rw [mem_ker_mulVecLin_sub_smul] at hsub_mem
    have hsub_i0 : (u - v).1 i₀ = 0 := sub_eq_zero.mpr huv
    exact sub_eq_zero.mp (Subtype.ext (hinj (u - v).1 hsub_mem hsub_i0))
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans_eq (Module.finrank_self ℝ)

private lemma count_thresholdQuotient_le_one_of_ne_pm_one {r : ℕ} (hr : 1 ≤ r) {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) {μ : ℝ} (hμ1 : μ ≠ 1) (hμn1 : μ ≠ -1) :
    (thresholdQuotient a).charpoly.roots.count μ ≤ 1 :=
  count_thresholdQuotient_le_one_of_eval_eq_zero ha ⟨0, hr⟩ fun _ hx hx0 ↦
    eq_zero_of_thresholdQuotient_eigenvec_ne_pm_one hr ha hμ1 hμn1 hx hx0

private lemma count_neg_one_thresholdQuotient_props {r : ℕ} (hr : 1 ≤ r) {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) :
    (thresholdQuotient a).charpoly.roots.count (-1) ≤ 1 ∧
      (r % 2 = 1 → (thresholdQuotient a).charpoly.roots.count (-1) = 0) ∧
      (2 ≤ a ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ →
        (thresholdQuotient a).charpoly.roots.count (-1) = 0) := by
  have hall : ∀ x : Fin r → ℝ, thresholdQuotient a *ᵥ x = (-1 : ℝ) • x →
      (r % 2 = 1 → x = 0) ∧
        (x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = 0 → x = 0) ∧
        (2 ≤ a ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ → x = 0) := fun x hx ↦ by
    have haux := thresholdQuotient_eigenvec_pm_one_aux (r - 1) hr ha hx (k := 0)
      (by omega) (by simp [thresholdSign]) (bagPrefixSum_zero a x)
      (fun _ _ hj ↦ absurd hj (Nat.not_lt_zero _))
    simpa only [Nat.sub_zero] using haux
  refine ⟨count_thresholdQuotient_le_one_of_eval_eq_zero ha ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
      fun x hx ↦ (hall x hx).2.1,
    fun hodd ↦ count_thresholdQuotient_eq_zero_of_ker_trivial ha fun x hx ↦ (hall x hx).1 hodd,
    fun ha2 ↦ count_thresholdQuotient_eq_zero_of_ker_trivial ha fun x hx ↦ (hall x hx).2.2 ha2⟩

private lemma count_one_thresholdQuotient_props {r : ℕ} (hr2 : 2 ≤ r) {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) (ha0 : 2 ≤ a ⟨0, by omega⟩) :
    (thresholdQuotient a).charpoly.roots.count 1 ≤ 1 ∧
      (r % 2 = 0 → (thresholdQuotient a).charpoly.roots.count 1 = 0) ∧
      (2 ≤ a ⟨r - 1, by omega⟩ → (thresholdQuotient a).charpoly.roots.count 1 = 0) := by
  have hr : 1 ≤ r := by omega
  have hall : ∀ x : Fin r → ℝ, thresholdQuotient a *ᵥ x = (1 : ℝ) • x →
      (r % 2 = 0 → x = 0) ∧
        (x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = 0 → x = 0) ∧
        (2 ≤ a ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ → x = 0) := fun x hx ↦ by
    have hd0 := thresholdQuotient_diff_eq ha hx (k := 0) (by omega)
    have hs0 : thresholdSign 0 = 1 := rfl
    rw [hs0, bagPrefixSum_succ a x (by omega), bagPrefixSum_zero, zero_add] at hd0
    have hrel0 : ((a ⟨0, by omega⟩ : ℝ) - 1) * x ⟨0, by omega⟩ = 0 := by linarith
    have ha0_ne : (a ⟨0, by omega⟩ : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (a ⟨0, by omega⟩ : ℝ) := by exact_mod_cast ha0
      linarith
    have hx0 : x ⟨0, by omega⟩ = 0 := (mul_eq_zero.mp hrel0).resolve_left ha0_ne
    have hP1 : bagPrefixSum a x 1 = 0 := by
      rw [bagPrefixSum_succ a x (by omega), bagPrefixSum_zero, hx0, mul_zero, add_zero]
    have h0 : ∀ j (hj : j < r), j < 1 → x ⟨j, hj⟩ = 0 := fun j hj hjlt ↦ by
      obtain rfl : j = 0 := by omega
      exact hx0
    have haux := thresholdQuotient_eigenvec_pm_one_aux (r - 2) hr ha hx (k := 1)
      (by omega) (by simp [thresholdSign]) hP1 h0
    exact ⟨fun hev ↦ haux.1 (by omega), haux.2.1, haux.2.2⟩
  refine ⟨count_thresholdQuotient_le_one_of_eval_eq_zero ha ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
      fun x hx ↦ (hall x hx).2.1,
    fun hev ↦ count_thresholdQuotient_eq_zero_of_ker_trivial ha fun x hx ↦ (hall x hx).1 hev,
    fun ha2 ↦ count_thresholdQuotient_eq_zero_of_ker_trivial ha fun x hx ↦ (hall x hx).2.2 ha2⟩

private lemma one_mem_roots_thresholdQuotient_three_last_one {a : Fin 3 → ℕ}
    (ha : ∀ i, 1 ≤ a i) (ha2 : a 2 = 1) :
    (1 : ℝ) ∈ (thresholdQuotient a).charpoly.roots := by
  rw [← Multiset.count_pos, thresholdQuotient,
    count_roots_charpoly_shiftedBlockEquitableQuotient_eq_finrank_ker a ha _ _
      (isSymm_thresholdInterBlock 3) 1, ← thresholdQuotient, Module.finrank_pos_iff_exists_ne_zero]
  let v : Fin 3 → ℝ := ![0, 1, (a 1 : ℝ)]
  have hv_eig : thresholdQuotient a *ᵥ v = (1 : ℝ) • v := by
    ext i
    rw [thresholdQuotient_mulVec_apply ha, Fin.sum_univ_three]
    fin_cases i <;>
      simp [v, thresholdSign, ha2]
  refine ⟨⟨v, (mem_ker_mulVecLin_sub_smul _ _ _).mpr hv_eig⟩, ?_⟩
  intro hv0
  have hv1 : v 1 = 0 := congrFun (congrArg Subtype.val hv0) 1
  norm_num [v] at hv1

private lemma mem_roots_seidelMatrix_thresholdBagGraph_of_two_le {r : ℕ} {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) {i : Fin r} (hi : 2 ≤ a i) :
    -thresholdSign i.val ∈
      ((SimpleGraph.thresholdBagGraph false a).seidelMatrix ℝ).charpoly.roots := by
  rw [roots_seidelMatrix_thresholdBagGraph_false ha, Multiset.mem_add]
  right
  have hmem : -thresholdSign i.val ∈ Multiset.replicate (a i - 1) (-thresholdSign i.val) :=
    Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
  have hle : Multiset.replicate (a i - 1) (-thresholdSign i.val) ≤
      ∑ j : Fin r, Multiset.replicate (a j - 1) (-thresholdSign j.val) :=
    Finset.single_le_sum (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ i)
  exact Multiset.mem_of_le hle hmem

private lemma four_le_distinctSeidelEigenvalues_thresholdBagGraph {r : ℕ} (hr2 : 2 ≤ r)
    {a : Fin r → ℕ} (ha : ∀ i, 1 ≤ a i) (ha0 : 2 ≤ a ⟨0, by omega⟩)
    (hrest : (r = 2 ∧ 2 ≤ a ⟨1, by omega⟩) ∨ 3 ≤ r) :
    4 ≤ distinctSeidelEigenvalues (SimpleGraph.thresholdBagGraph false a) := by
  have hr : 1 ≤ r := by omega
  rw [distinctSeidelEigenvalues_eq_card_toFinset_roots]
  let R_Q := (thresholdQuotient a).charpoly.roots
  let R_S := ((SimpleGraph.thresholdBagGraph false a).seidelMatrix ℝ).charpoly.roots
  change 4 ≤ R_S.toFinset.card
  have hQ_sub : ∀ x ∈ R_Q, x ∈ R_S := fun x hx ↦ by
    dsimp only [R_S]
    rw [roots_seidelMatrix_thresholdBagGraph_false ha]
    exact Multiset.mem_add.mpr (.inl hx)
  have hsplits : (thresholdQuotient a).charpoly.Splits :=
    Matrix.splits_charpoly_shiftedBlockEquitableQuotient a ha _ _ (isSymm_thresholdInterBlock r)
  have hcard_RQ : R_Q.card = r := by
    dsimp only [R_Q]
    rw [← hsplits.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let M : Multiset ℝ := R_Q.filter (fun x ↦ x ≠ -1 ∧ x ≠ 1)
  have hnodup_M : M.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [Multiset.count_filter]
    split_ifs with hx
    · exact count_thresholdQuotient_le_one_of_ne_pm_one hr ha hx.2 hx.1
    · exact Nat.zero_le 1
  have hcard_M_toFinset : M.toFinset.card = M.card := Multiset.toFinset_card_of_nodup hnodup_M
  have hsum_card : R_Q.count (-1) + R_Q.count 1 + M.card = r := by
    have hsplit1 : (R_Q.filter (fun x ↦ (-1 : ℝ) = x)).card +
        (R_Q.filter (fun x ↦ ¬ ((-1 : ℝ) = x))).card = R_Q.card := by
      rw [← Multiset.card_add, Multiset.filter_add_not]
    have hsplit2 : ((R_Q.filter (fun x ↦ ¬ ((-1 : ℝ) = x))).filter (fun x ↦ (1 : ℝ) = x)).card +
        ((R_Q.filter (fun x ↦ ¬ ((-1 : ℝ) = x))).filter (fun x ↦ ¬ ((1 : ℝ) = x))).card =
        (R_Q.filter (fun x ↦ ¬ ((-1 : ℝ) = x))).card := by
      rw [← Multiset.card_add, Multiset.filter_add_not]
    have hc_neg1 : R_Q.count (-1) = (R_Q.filter (fun x ↦ (-1 : ℝ) = x)).card :=
      Multiset.count_eq_card_filter_eq R_Q (-1)
    have hc_pos1 : R_Q.count 1 =
        ((R_Q.filter (fun x ↦ ¬ ((-1 : ℝ) = x))).filter (fun x ↦ (1 : ℝ) = x)).card := by
      rw [Multiset.count_eq_card_filter_eq R_Q 1, Multiset.filter_filter]
      congr 1; apply Multiset.filter_congr; intro x _; constructor
      · rintro rfl; exact ⟨rfl, by norm_num⟩
      · exact fun h ↦ h.1
    have hM_eq : M =
        (R_Q.filter (fun x ↦ ¬ ((-1 : ℝ) = x))).filter (fun x ↦ ¬ ((1 : ℝ) = x)) := by
      rw [Multiset.filter_filter]
      apply Multiset.filter_congr; intro x _; simp [eq_comm, and_comm]
    rw [hM_eq]
    omega
  have hn1_mem : (-1 : ℝ) ∈ R_S.toFinset := by
    rw [Multiset.mem_toFinset,
      show (-1 : ℝ) = -thresholdSign (⟨0, by omega⟩ : Fin r).val by norm_num [thresholdSign]]
    exact mem_roots_seidelMatrix_thresholdBagGraph_of_two_le ha ha0
  have hn1_not_M : (-1 : ℝ) ∉ M.toFinset := by
    simp [M]
  have hp1_not_M : (1 : ℝ) ∉ M.toFinset := by
    simp [M]
  have hM_sub : M.toFinset ⊆ R_S.toFinset := fun x hx ↦
    Multiset.mem_toFinset.mpr (hQ_sub x (Multiset.mem_of_mem_filter (Multiset.mem_toFinset.mp hx)))
  have hcard_ge_one : M.card + 1 ≤ R_S.toFinset.card := by
    have hsub : insert (-1 : ℝ) M.toFinset ⊆ R_S.toFinset :=
      Finset.insert_subset_iff.mpr ⟨hn1_mem, hM_sub⟩
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem hn1_not_M, hcard_M_toFinset] at hle
  have hcard_ge_two : (1 : ℝ) ∈ R_S.toFinset → M.card + 2 ≤ R_S.toFinset.card := fun hp1_mem ↦ by
    have hnot_ins : (1 : ℝ) ∉ insert (-1 : ℝ) M.toFinset := by
      norm_num [hp1_not_M]
    have hsub : insert (1 : ℝ) (insert (-1 : ℝ) M.toFinset) ⊆ R_S.toFinset :=
      Finset.insert_subset_iff.mpr ⟨hp1_mem, Finset.insert_subset_iff.mpr ⟨hn1_mem, hM_sub⟩⟩
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem hnot_ins, Finset.card_insert_of_notMem hn1_not_M,
      hcard_M_toFinset] at hle
  obtain ⟨hcn1_le, hcn1_odd, hcn1_last⟩ := count_neg_one_thresholdQuotient_props hr ha
  obtain ⟨hcp1_le, hcp1_even, hcp1_last⟩ := count_one_thresholdQuotient_props hr2 ha ha0
  change R_Q.count (-1) ≤ 1 at hcn1_le
  change R_Q.count 1 ≤ 1 at hcp1_le
  rcases hrest with ⟨rfl, ha1⟩ | hr3
  · have hcn1_0 : R_Q.count (-1) = 0 := hcn1_last ha1
    have hcp1_0 : R_Q.count 1 = 0 := hcp1_even rfl
    have hp1_mem : (1 : ℝ) ∈ R_S.toFinset := by
      rw [Multiset.mem_toFinset,
        show (1 : ℝ) = -thresholdSign (⟨1, by omega⟩ : Fin 2).val by norm_num [thresholdSign]]
      exact mem_roots_seidelMatrix_thresholdBagGraph_of_two_le ha ha1
    have := hcard_ge_two hp1_mem
    omega
  · rcases eq_or_lt_of_le hr3 with rfl | hr4
    · have hcn1_0 : R_Q.count (-1) = 0 := hcn1_odd rfl
      by_cases ha2 : 2 ≤ a 2
      · have hcp1_0 : R_Q.count 1 = 0 := hcp1_last ha2
        omega
      · have ha2_eq : a 2 = 1 := by have := ha 2; omega
        have hp1_mem : (1 : ℝ) ∈ R_S.toFinset :=
          Multiset.mem_toFinset.mpr
            (hQ_sub 1 (one_mem_roots_thresholdQuotient_three_last_one ha ha2_eq))
        have := hcard_ge_two hp1_mem
        omega
    · rcases Nat.mod_two_eq_zero_or_one r with hev | hodd
      · have hcp1_0 : R_Q.count 1 = 0 := hcp1_even hev
        omega
      · have hcn1_0 : R_Q.count (-1) = 0 := hcn1_odd hodd
        omega

private lemma distinctSeidelEigenvalues_thresholdBagGraph_one (a : Fin 1 → ℕ)
    (ha : ∀ i, 1 ≤ a i) :
    distinctSeidelEigenvalues (SimpleGraph.thresholdBagGraph false a) ≠ 3 := by
  rw [distinctSeidelEigenvalues_eq_card_toFinset_roots]
  have hQ : (thresholdQuotient a).charpoly = Polynomial.X - Polynomial.C ((a 0 : ℝ) - 1) := by
    rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
    simp [thresholdQuotient, Matrix.shiftedBlockEquitableQuotient_apply, thresholdSign,
      Nat.cast_sub (ha 0)]
  have hsub : ((SimpleGraph.thresholdBagGraph false a).seidelMatrix ℝ).charpoly.roots.toFinset ⊆
      {(a 0 : ℝ) - 1, -1} := by
    intro x hx
    rw [Multiset.mem_toFinset, roots_seidelMatrix_thresholdBagGraph_false ha, hQ,
      Polynomial.roots_X_sub_C, Fintype.sum_unique, Multiset.mem_add] at hx
    rcases hx with hx | hx
    · rw [Multiset.mem_singleton.mp hx]; simp
    · rw [(Multiset.mem_replicate.mp hx).2]; simp [thresholdSign]
  have hle : ((SimpleGraph.thresholdBagGraph false a).seidelMatrix ℝ).charpoly.roots.toFinset.card
      ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

private lemma distinctSeidelEigenvalues_thresholdBagGraph_two_last_one (a : Fin 2 → ℕ)
    (ha : ∀ i, 1 ≤ a i) (ha1 : a 1 = 1) :
    distinctSeidelEigenvalues (SimpleGraph.thresholdBagGraph false a) ≠ 3 := by
  rw [distinctSeidelEigenvalues_eq_card_toFinset_roots]
  let Q := thresholdQuotient a
  have h00 : Q 0 0 = (a 0 : ℝ) - 1 := by
    simp [Q, thresholdQuotient, Matrix.shiftedBlockEquitableQuotient_apply, thresholdSign,
      Nat.cast_sub (ha 0)]
  have h01 : Q 0 1 = -1 := by
    simp [Q, thresholdQuotient, Matrix.shiftedBlockEquitableQuotient_apply, thresholdInterBlock,
      thresholdSign, ha1]
  have h10 : Q 1 0 = -(a 0 : ℝ) := by
    simp [Q, thresholdQuotient, Matrix.shiftedBlockEquitableQuotient_apply, thresholdInterBlock,
      thresholdSign]
  have h11 : Q 1 1 = 0 := by
    simp [Q, thresholdQuotient, Matrix.shiftedBlockEquitableQuotient_apply, ha1]
  have hQ : (thresholdQuotient a).charpoly =
      (Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C (a 0 : ℝ)) := by
    change Q.charpoly = _
    rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne Q 0 1 (by decide),
      Matrix.charmatrix_apply_ne Q 1 0 (by decide), h00, h01, h10, h11]
    simp only [map_sub, map_neg, map_one, map_zero, sub_zero, neg_neg]
    ring
  have hmul_ne : (Polynomial.X - Polynomial.C (-1 : ℝ)) *
      (Polynomial.X - Polynomial.C (a 0 : ℝ)) ≠ 0 :=
    mul_ne_zero (Polynomial.monic_X_sub_C _).ne_zero (Polynomial.monic_X_sub_C _).ne_zero
  have hsub : ((SimpleGraph.thresholdBagGraph false a).seidelMatrix ℝ).charpoly.roots.toFinset ⊆
      {-1, (a 0 : ℝ)} := by
    intro x hx
    rw [Multiset.mem_toFinset, roots_seidelMatrix_thresholdBagGraph_false ha, hQ,
      Polynomial.roots_mul hmul_ne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Fin.sum_univ_two, ha1, Nat.sub_self, Multiset.replicate_zero, add_zero,
      Multiset.mem_add, Multiset.mem_add] at hx
    rcases hx with (hx | hx) | hx
    · rw [Multiset.mem_singleton.mp hx]; simp
    · rw [Multiset.mem_singleton.mp hx]; simp
    · rw [(Multiset.mem_replicate.mp hx).2]; simp [thresholdSign]
  have hle : ((SimpleGraph.thresholdBagGraph false a).seidelMatrix ℝ).charpoly.roots.toFinset.card
      ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

private lemma distinctSeidelEigenvalues_thresholdBagGraph_ne_three :
    ∀ (r : ℕ), 1 ≤ r → ∀ (a : Fin r → ℕ), (∀ i, 1 ≤ a i) →
      distinctSeidelEigenvalues (SimpleGraph.thresholdBagGraph false a) ≠ 3 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr a ha
    rcases eq_or_lt_of_le hr with rfl | hr2
    · exact distinctSeidelEigenvalues_thresholdBagGraph_one a ha
    · by_cases ha0 : 2 ≤ a ⟨0, by omega⟩
      · rcases eq_or_lt_of_le (show 2 ≤ r by omega) with rfl | hr3
        · by_cases ha1 : 2 ≤ a 1
          · have h4 := four_le_distinctSeidelEigenvalues_thresholdBagGraph le_rfl ha ha0
              (.inl ⟨rfl, ha1⟩)
            omega
          · exact distinctSeidelEigenvalues_thresholdBagGraph_two_last_one a ha
              (by have := ha 1; omega)
        · have h4 := four_le_distinctSeidelEigenvalues_thresholdBagGraph (by omega) ha ha0
            (.inr hr3)
          omega
      · obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
        have ha0_le : a ⟨0, Nat.zero_lt_succ _⟩ ≤ 1 := by omega
        have ha' : ∀ j : Fin (m + 1), 1 ≤ mergeFirstTwoBags a j := by
          rintro ⟨_ | k, hj⟩
          · dsimp only [mergeFirstTwoBags]
            have h0 := ha ⟨0, Nat.zero_lt_succ _⟩
            omega
          · exact ha ⟨k + 2, Nat.succ_lt_succ hj⟩
        rw [← distinctSeidelEigenvalues_compl,
          distinctSeidelEigenvalues_congr_eq
            (show (SimpleGraph.thresholdBagGraph false a)ᶜ =
              SimpleGraph.thresholdBagGraph true a from
              SimpleGraph.compl_thresholdBagGraph false a),
          Iso.distinctSeidelEigenvalues_eq (mergeFirstTwoBagsIso a ha0_le)]
        exact ih (m + 1) (by omega) (by omega) (mergeFirstTwoBags a) ha'

/-- No finite threshold graph has precisely three distinct Seidel eigenvalues. -/
theorem distinctSeidelEigenvalues_ne_three_of_isThresholdGraph {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsThresholdGraph) :
    distinctSeidelEigenvalues G ≠ 3 := by
  by_cases hne : Nonempty V
  · obtain ⟨r, hr, a, ha, ⟨e⟩⟩ := hG.exists_pos_iso_thresholdBagGraph
    rw [Iso.distinctSeidelEigenvalues_eq e]
    exact distinctSeidelEigenvalues_thresholdBagGraph_ne_three r hr a ha
  · rw [not_nonempty_iff] at hne
    rw [distinctSeidelEigenvalues_eq_card_toFinset_roots]
    have hdeg : (G.seidelMatrix ℝ).charpoly.natDegree = 0 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_eq_zero]
    rw [Polynomial.eq_one_of_monic_natDegree_zero (G.seidelMatrix ℝ).charpoly_monic hdeg]
    simp

/-- No finite threshold graph can simultaneously have precisely three distinct Seidel eigenvalues
and contain a regular graph in its Seidel switching class. -/
theorem not_three_distinctSeidelEigenvalues_and_hasRegularInSwitchingClass_of_isThresholdGraph
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsThresholdGraph) :
    ¬ (distinctSeidelEigenvalues G = 3 ∧ HasRegularInSwitchingClass G) := by
  rintro ⟨h3, -⟩
  exact distinctSeidelEigenvalues_ne_three_of_isThresholdGraph hG h3

/-- The `4`-vertex diamond graph is a threshold graph with `4` distinct Seidel eigenvalues
(`√5`, `-√5`, `1`, and `-1`). -/
theorem distinctSeidelEigenvalues_diamondGraph :
    SimpleGraph.diamondGraph.IsThresholdGraph ∧
      distinctSeidelEigenvalues SimpleGraph.diamondGraph = 4 := by
  refine ⟨SimpleGraph.isThresholdGraph_diamondGraph, ?_⟩
  rw [Iso.distinctSeidelEigenvalues_eq SimpleGraph.diamondGraphIsoThresholdBagGraph,
    distinctSeidelEigenvalues_eq_card_toFinset_roots]
  have ha : ∀ i : Fin 2, 1 ≤ (![2, 2] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  let Q := thresholdQuotient (![2, 2] : Fin 2 → ℕ)
  have h00 : Q 0 0 = 1 := by
    simp [Q, thresholdQuotient, Matrix.shiftedBlockEquitableQuotient_apply, thresholdSign]
  have h01 : Q 0 1 = -2 := by
    simp [Q, thresholdQuotient, Matrix.shiftedBlockEquitableQuotient_apply, thresholdInterBlock,
      thresholdSign]
  have h10 : Q 1 0 = -2 := by
    simp [Q, thresholdQuotient, Matrix.shiftedBlockEquitableQuotient_apply, thresholdInterBlock,
      thresholdSign]
  have h11 : Q 1 1 = -1 := by
    simp [Q, thresholdQuotient, Matrix.shiftedBlockEquitableQuotient_apply, thresholdSign]
  have hQ : (thresholdQuotient (![2, 2] : Fin 2 → ℕ)).charpoly =
      (Polynomial.X - Polynomial.C (Real.sqrt 5)) *
        (Polynomial.X - Polynomial.C (-Real.sqrt 5)) := by
    change Q.charpoly = _
    rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne Q 0 1 (by decide),
      Matrix.charmatrix_apply_ne Q 1 0 (by decide), h00, h01, h10, h11]
    have hCsq : Polynomial.C (Real.sqrt 5) * Polynomial.C (Real.sqrt 5) = Polynomial.C 5 := by
      rw [← map_mul, Real.mul_self_sqrt (by norm_num)]
    simp only [map_neg, map_one, map_ofNat] at hCsq ⊢
    linear_combination hCsq
  have hmul_ne : (Polynomial.X - Polynomial.C (Real.sqrt 5)) *
      (Polynomial.X - Polynomial.C (-Real.sqrt 5)) ≠ 0 :=
    mul_ne_zero (Polynomial.monic_X_sub_C _).ne_zero (Polynomial.monic_X_sub_C _).ne_zero
  rw [roots_seidelMatrix_thresholdBagGraph_false ha, hQ, Polynomial.roots_mul hmul_ne,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.val_zero, Fin.val_one, thresholdSign, ↓reduceIte, show (1 : ℕ) % 2 = 0 ↔ False by decide,
    show 2 - 1 = 1 from rfl, Multiset.replicate_one, neg_neg]
  have hs5_gt : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1 : Real.sqrt 5 ∉ ({-Real.sqrt 5, -1, (1 : ℝ)} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by linarith, by linarith, by linarith⟩
  have h2 : -Real.sqrt 5 ∉ ({-1, (1 : ℝ)} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by linarith, by linarith⟩
  have h3 : (-1 : ℝ) ∉ ({(1 : ℝ)} : Finset ℝ) := by norm_num
  have hfin : ({Real.sqrt 5} + {-Real.sqrt 5} + ({-1} + {(1 : ℝ)}) : Multiset ℝ).toFinset =
      {Real.sqrt 5, -Real.sqrt 5, -1, 1} := by
    ext x; simp; tauto
  rw [hfin, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

end ThresholdSeidel

/-! ### 2. Multiplicity of `-1` in `chainGraph s t` and Quotient Multiplicity Bound `≤ 2` -/

section ChainSeidelMultiplicity

private lemma chainQuotient_mulVec_add_apply {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) (v : Fin k × Bool → ℝ) (p : Fin k × Bool) :
    (chainQuotient s t *ᵥ v) p + v p =
      ∑ q : Fin k × Bool, (chainBlockSize s t q : ℝ) * chainInterBlock k p q * v q := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ q : Fin k × Bool, chainQuotient s t p q * v q =
      (chainBlockSize s t q : ℝ) * chainInterBlock k p q * v q -
        if q = p then v p else 0 := by
    intro q
    rw [chainQuotient_apply_of_pos hs ht]
    by_cases hpq : p = q
    · subst hpq
      have hpp : chainInterBlock k p p = 1 := by
        rw [chainInterBlock_apply]; rcases p with ⟨_, false | true⟩ <;> rfl
      simp only [↓reduceIte, hpp, mul_one]; ring
    · have hqp : q ≠ p := Ne.symm hpq
      simp only [hpq, hqp, ↓reduceIte, sub_zero]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

private lemma chainQuotient_row_false {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) (v : Fin k × Bool → ℝ) (i : Fin k) :
    (chainQuotient s t *ᵥ v) (i, false) + v (i, false) =
      (∑ j : Fin k, (s j : ℝ) * v (j, false)) +
        ∑ j : Fin k, (t j : ℝ) * (if i ≤ j then -1 else 1) * v (j, true) := by
  rw [chainQuotient_mulVec_add_apply hs ht, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, chainBlockSize_false, chainBlockSize_true, chainInterBlock_apply,
    Finset.sum_add_distrib]
  simp only [mul_one]
  ring

private lemma chainQuotient_row_true {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) (v : Fin k × Bool → ℝ) (i : Fin k) :
    (chainQuotient s t *ᵥ v) (i, true) + v (i, true) =
      (∑ j : Fin k, (s j : ℝ) * (if j ≤ i then -1 else 1) * v (j, false)) +
        ∑ j : Fin k, (t j : ℝ) * v (j, true) := by
  rw [chainQuotient_mulVec_add_apply hs ht, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, chainBlockSize_false, chainBlockSize_true, chainInterBlock_apply,
    Finset.sum_add_distrib]
  simp only [mul_one]
  ring

private lemma chainQuotient_diff_false {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) (v : Fin k × Bool → ℝ) {m : ℕ} (hm : m + 1 < k) :
    ((chainQuotient s t *ᵥ v) (⟨m + 1, hm⟩, false) + v (⟨m + 1, hm⟩, false)) -
      ((chainQuotient s t *ᵥ v) (⟨m, by omega⟩, false) + v (⟨m, by omega⟩, false)) =
        2 * (t ⟨m, by omega⟩ : ℝ) * v (⟨m, by omega⟩, true) := by
  let i₀ : Fin k := ⟨m, by omega⟩
  let i₁ : Fin k := ⟨m + 1, hm⟩
  rw [chainQuotient_row_false hs ht v i₁, chainQuotient_row_false hs ht v i₀]
  have hsub : (∑ j : Fin k, (t j : ℝ) * (if i₁ ≤ j then -1 else 1) * v (j, true)) -
      (∑ j : Fin k, (t j : ℝ) * (if i₀ ≤ j then -1 else 1) * v (j, true)) =
      2 * (t i₀ : ℝ) * v (i₀, true) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have herase : ∑ j ∈ Finset.univ.erase i₀,
        ((t j : ℝ) * (if i₁ ≤ j then -1 else 1) * v (j, true) -
          (t j : ℝ) * (if i₀ ≤ j then -1 else 1) * v (j, true)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjne : j.val ≠ m := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
      by_cases hlt : j.val < m
      · have h0 : ¬ (i₀ ≤ j) := by simp [i₀, Fin.le_def]; omega
        have h1 : ¬ (i₁ ≤ j) := by simp [i₁, Fin.le_def]; omega
        simp [h0, h1]
      · have h0 : i₀ ≤ j := by simp [i₀, Fin.le_def]; omega
        have h1 : i₁ ≤ j := by simp [i₁, Fin.le_def]; omega
        simp [h0, h1]
    rw [herase, add_zero]
    have h0 : i₀ ≤ i₀ := le_rfl
    have h1 : ¬ (i₁ ≤ i₀) := by simp [i₀, i₁, Fin.le_def]
    simp only [h0, h1, ↓reduceIte]
    ring
  linarith

private lemma chainQuotient_diff_true {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) (v : Fin k × Bool → ℝ) {m : ℕ} (hm : m + 1 < k) :
    ((chainQuotient s t *ᵥ v) (⟨m + 1, hm⟩, true) + v (⟨m + 1, hm⟩, true)) -
      ((chainQuotient s t *ᵥ v) (⟨m, by omega⟩, true) + v (⟨m, by omega⟩, true)) =
        -2 * (s ⟨m + 1, hm⟩ : ℝ) * v (⟨m + 1, hm⟩, false) := by
  let i₀ : Fin k := ⟨m, by omega⟩
  let i₁ : Fin k := ⟨m + 1, hm⟩
  rw [chainQuotient_row_true hs ht v i₁, chainQuotient_row_true hs ht v i₀]
  have hsub : (∑ j : Fin k, (s j : ℝ) * (if j ≤ i₁ then -1 else 1) * v (j, false)) -
      (∑ j : Fin k, (s j : ℝ) * (if j ≤ i₀ then -1 else 1) * v (j, false)) =
      -2 * (s i₁ : ℝ) * v (i₁, false) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
    have herase : ∑ j ∈ Finset.univ.erase i₁,
        ((s j : ℝ) * (if j ≤ i₁ then -1 else 1) * v (j, false) -
          (s j : ℝ) * (if j ≤ i₀ then -1 else 1) * v (j, false)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjne : j.val ≠ m + 1 := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
      by_cases hle : j.val ≤ m
      · have h0 : j ≤ i₀ := Fin.le_def.mpr hle
        have h1 : j ≤ i₁ := Fin.le_def.mpr (Nat.le_succ_of_le hle)
        simp [h0, h1]
      · have h0 : ¬ (j ≤ i₀) := by simp [i₀, Fin.le_def]; omega
        have h1 : ¬ (j ≤ i₁) := by simp [i₁, Fin.le_def]; omega
        simp [h0, h1]
    rw [herase, add_zero]
    have h1 : i₁ ≤ i₁ := le_rfl
    have h0 : ¬ (i₁ ≤ i₀) := by simp [i₀, i₁, Fin.le_def]
    simp only [h0, h1, ↓reduceIte]
    ring
  linarith

/-- The `-1`-eigenspace of `chainQuotient s t` has real dimension `1` whenever `1 ≤ k` and all
block sizes are positive (`1 ≤ s i`, `1 ≤ t j`). -/
theorem finrank_ker_chainQuotient_add_one {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) :
    Module.finrank ℝ
      (LinearMap.ker ((chainQuotient s t).mulVecLin - (-1 : ℝ) • LinearMap.id)) = 1 := by
  let iFirst : Fin k := ⟨0, hk⟩
  let iLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  have hs0_pos : (0 : ℝ) < (s iFirst : ℝ) := Nat.cast_pos.mpr (hs iFirst)
  have htL_pos : (0 : ℝ) < (t iLast : ℝ) := Nat.cast_pos.mpr (ht iLast)
  let v₀ : Fin k × Bool → ℝ := fun
    | (i, false) => if i = iFirst then (s iFirst : ℝ)⁻¹ else 0
    | (j, true) => if j = iLast then (t iLast : ℝ)⁻¹ else 0
  have hv₀_mem :
      v₀ ∈ LinearMap.ker ((chainQuotient s t).mulVecLin - (-1 : ℝ) • LinearMap.id) := by
    rw [mem_ker_mulVecLin_sub_smul]
    ext ⟨i, false | true⟩
    · have hrow := chainQuotient_row_false hs ht v₀ i
      have hsum_f : ∑ j : Fin k, (s j : ℝ) * v₀ (j, false) = 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iFirst)]
        have h0 : ∑ j ∈ Finset.univ.erase iFirst, (s j : ℝ) * v₀ (j, false) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [v₀, (Finset.mem_erase.mp hj).1]
        rw [h0, add_zero]; simp [v₀, mul_inv_cancel₀ hs0_pos.ne']
      have hsum_t : ∑ j : Fin k, (t j : ℝ) * (if i ≤ j then -1 else 1) * v₀ (j, true) = -1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iLast)]
        have h0 : ∑ j ∈ Finset.univ.erase iLast,
            (t j : ℝ) * (if i ≤ j then -1 else 1) * v₀ (j, true) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [v₀, (Finset.mem_erase.mp hj).1]
        have hle : i ≤ iLast := Fin.le_def.mpr (by dsimp [iLast]; omega)
        rw [h0, add_zero]; simp [v₀, hle, mul_inv_cancel₀ htL_pos.ne']
      rw [hsum_f, hsum_t] at hrow
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    · have hrow := chainQuotient_row_true hs ht v₀ i
      have hsum_f : ∑ j : Fin k, (s j : ℝ) * (if j ≤ i then -1 else 1) * v₀ (j, false) = -1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iFirst)]
        have h0 : ∑ j ∈ Finset.univ.erase iFirst,
            (s j : ℝ) * (if j ≤ i then -1 else 1) * v₀ (j, false) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [v₀, (Finset.mem_erase.mp hj).1]
        have hle : iFirst ≤ i := Fin.le_def.mpr (Nat.zero_le _)
        rw [h0, add_zero]; simp [v₀, hle, mul_inv_cancel₀ hs0_pos.ne']
      have hsum_t : ∑ j : Fin k, (t j : ℝ) * v₀ (j, true) = 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iLast)]
        have h0 : ∑ j ∈ Finset.univ.erase iLast, (t j : ℝ) * v₀ (j, true) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [v₀, (Finset.mem_erase.mp hj).1]
        rw [h0, add_zero]; simp [v₀, mul_inv_cancel₀ htL_pos.ne']
      rw [hsum_f, hsum_t] at hrow
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
  let K := LinearMap.ker ((chainQuotient s t).mulVecLin - (-1 : ℝ) • LinearMap.id)
  let e : ℝ ≃ₗ[ℝ] K :=
    { toFun := fun c ↦ c • ⟨v₀, hv₀_mem⟩
      invFun := fun v ↦ (s iFirst : ℝ) * v.1 (iFirst, false)
      map_add' := fun a b ↦ add_smul a b (⟨v₀, hv₀_mem⟩ : K)
      map_smul' := fun r a ↦ by simp [mul_smul]
      left_inv := fun c ↦ by
        simp [v₀, mul_comm c, ← mul_assoc, mul_inv_cancel₀ hs0_pos.ne']
      right_inv := fun (⟨v, hv⟩ : K) ↦ by
        have hv_eq : chainQuotient s t *ᵥ v = (-1 : ℝ) • v :=
          (mem_ker_mulVecLin_sub_smul _ (-1 : ℝ) v).mp hv
        have hzero : ∀ p, (chainQuotient s t *ᵥ v) p + v p = 0 := fun p ↦ by
          have hp := congrFun hv_eq p
          simp only [Pi.smul_apply, smul_eq_mul] at hp
          linarith
        have hfalse_ne : ∀ i : Fin k, i ≠ iFirst → v (i, false) = 0 := fun i hi ↦ by
          have hpos : 0 < i.val := by
            by_contra h0; exact hi (Fin.ext (by dsimp [iFirst]; omega))
          let m := i.val - 1
          have hm : m + 1 < k := by dsimp [m]; omega
          have hdiff := chainQuotient_diff_true hs ht v hm
          rw [hzero, hzero, sub_zero] at hdiff
          have hs_pos : (0 : ℝ) < (s ⟨m + 1, hm⟩ : ℝ) := Nat.cast_pos.mpr (hs _)
          have hveq : v (⟨m + 1, hm⟩, false) = 0 := by
            nlinarith
          have hieq : (⟨m + 1, hm⟩ : Fin k) = i := Fin.ext (by dsimp [m]; omega)
          rwa [hieq] at hveq
        have htrue_ne : ∀ j : Fin k, j ≠ iLast → v (j, true) = 0 := fun j hj ↦ by
          have hlt : j.val + 1 < k := by
            by_contra hge; exact hj (Fin.ext (by dsimp [iLast]; omega))
          have hdiff := chainQuotient_diff_false hs ht v hlt
          rw [hzero, hzero, sub_zero] at hdiff
          have ht_pos : (0 : ℝ) < (t ⟨j.val, by omega⟩ : ℝ) := Nat.cast_pos.mpr (ht _)
          have hveq : v (⟨j.val, by omega⟩, true) = 0 := by
            nlinarith
          exact hveq
        have hrow0 := chainQuotient_row_false hs ht v iFirst
        rw [hzero] at hrow0
        have hsf : ∑ j : Fin k, (s j : ℝ) * v (j, false) =
            (s iFirst : ℝ) * v (iFirst, false) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iFirst)]
          have h0 : ∑ j ∈ Finset.univ.erase iFirst, (s j : ℝ) * v (j, false) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by simp [hfalse_ne j (Finset.mem_erase.mp hj).1]
          rw [h0, add_zero]
        have hst : ∑ j : Fin k, (t j : ℝ) * (if iFirst ≤ j then -1 else 1) * v (j, true) =
            -(t iLast : ℝ) * v (iLast, true) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iLast)]
          have h0 : ∑ j ∈ Finset.univ.erase iLast,
              (t j : ℝ) * (if iFirst ≤ j then -1 else 1) * v (j, true) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by simp [htrue_ne j (Finset.mem_erase.mp hj).1]
          have hle : iFirst ≤ iLast := Fin.le_def.mpr (Nat.zero_le _)
          rw [h0, add_zero]; simp [hle]
        rw [hsf, hst] at hrow0
        have hrel : (s iFirst : ℝ) * v (iFirst, false) = (t iLast : ℝ) * v (iLast, true) := by
          linarith
        ext ⟨i, false | true⟩
        · by_cases hi : i = iFirst
          · subst hi
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, v₀, ↓reduceIte]
            rw [mul_right_comm, mul_inv_cancel₀ hs0_pos.ne', one_mul]
          · simp [v₀, hi, hfalse_ne i hi]
        · by_cases hj : i = iLast
          · subst hj
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, v₀, ↓reduceIte, hrel]
            rw [mul_right_comm, mul_inv_cancel₀ htL_pos.ne', one_mul]
          · simp [v₀, hj, htrue_ne i hj] }
  rw [← e.finrank_eq, Module.finrank_self]

/-- The eigenvalue `-1` occurs with algebraic multiplicity `1` in `(chainQuotient s t).charpoly`
whenever `1 ≤ k` and all block sizes are positive. -/
theorem count_neg_one_charpoly_chainQuotient {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) :
    (chainQuotient s t).charpoly.roots.count (-1) = 1 := by
  rw [count_roots_charpoly_chainQuotient_eq_finrank_ker hs ht (-1),
    finrank_ker_chainQuotient_add_one hk hs ht]

/-- **Multiplicity of `-1` in `chainGraph s t`**: for `1 ≤ k` and positive block sizes `1 ≤ s i`,
`1 ≤ t j`, the Seidel eigenvalue `-1` of `chainGraph s t` has multiplicity
`(∑ i, s i + ∑ j, t j) - 2k + 1`. -/
theorem count_neg_one_charpoly_seidelMatrix_chainGraph {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) :
    ((chainGraph s t).seidelMatrix ℝ).charpoly.roots.count (-1) =
      (∑ i : Fin k, s i + ∑ j : Fin k, t j) - 2 * k + 1 := by
  let m := (∑ i : Fin k, s i + ∑ j : Fin k, t j) - 2 * k
  have hX : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1) := by
    rw [map_neg, map_one, sub_neg_eq_add]
  have hne : (chainQuotient s t).charpoly * (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ m ≠ 0 :=
    mul_ne_zero (chainQuotient s t).charpoly_monic.ne_zero
      ((Polynomial.monic_X_sub_C (-1 : ℝ)).pow m).ne_zero
  rw [charpoly_seidelMatrix_chainGraph hs ht, show (∑ i, s i + ∑ j, t j) - 2 * k = m from rfl,
    hX, Polynomial.roots_mul hne, Multiset.count_add,
    count_neg_one_charpoly_chainQuotient hk hs ht, Polynomial.roots_pow, Polynomial.roots_X_sub_C]
  simp [add_comm]

/-- Vertex-cardinality form of the `-1` Seidel multiplicity formula for `chainGraph s t`:
`n_{-1}(S) = |V| - 2k + 1`. -/
theorem count_neg_one_charpoly_seidelMatrix_chainGraph_card {k : ℕ} (hk : 1 ≤ k)
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) :
    ((chainGraph s t).seidelMatrix ℝ).charpoly.roots.count (-1) =
      Fintype.card (SimpleGraph.DoubleNestedVert s t) - 2 * k + 1 := by
  rw [SimpleGraph.card_doubleNestedVert, count_neg_one_charpoly_seidelMatrix_chainGraph hk hs ht]

/-- **Quotient multiplicity bound**: every eigenvalue `μ` of the equitable quotient matrix
`chainQuotient s t` (with positive block sizes `1 ≤ s i`, `1 ≤ t j`) has multiplicity at most `2`.
-/
theorem count_roots_charpoly_chainQuotient_le_two {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) (μ : ℝ) :
    (chainQuotient s t).charpoly.roots.count μ ≤ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hdeg : (chainQuotient s t).charpoly.natDegree = 0 := by
      rw [Matrix.charpoly_natDegree_eq_dim]; simp
    rw [Polynomial.eq_one_of_monic_natDegree_zero (chainQuotient s t).charpoly_monic hdeg]
    simp
  · by_cases hμ : μ = -1
    · subst hμ
      rw [count_neg_one_charpoly_chainQuotient hk hs ht]
      omega
    · have hμ1 : μ + 1 ≠ 0 := fun h0 ↦ hμ (by linarith)
      rw [count_roots_charpoly_chainQuotient_eq_finrank_ker hs ht μ]
      let K := LinearMap.ker ((chainQuotient s t).mulVecLin - μ • LinearMap.id)
      let i0 : Fin k := ⟨0, hk⟩
      let L : K →ₗ[ℝ] ℝ × ℝ :=
        LinearMap.prod ((LinearMap.proj (i0, false)).comp K.subtype)
          ((LinearMap.proj (i0, true)).comp K.subtype)
      have hL : Function.Injective L := fun u w huw ↦ by
        let x : Fin k × Bool → ℝ := (u - w).1
        have hx_mem : x ∈ K := (u - w).2
        rw [mem_ker_mulVecLin_sub_smul] at hx_mem
        have hx_add : ∀ p, (chainQuotient s t *ᵥ x) p + x p = (μ + 1) * x p := fun p ↦ by
          have hp := congrFun hx_mem p
          simp only [Pi.smul_apply, smul_eq_mul] at hp
          linarith
        have hx0_f : x (i0, false) = 0 := sub_eq_zero.mpr (Prod.mk.inj huw).1
        have hx0_t : x (i0, true) = 0 := sub_eq_zero.mpr (Prod.mk.inj huw).2
        have hall : ∀ m (hm : m < k), x (⟨m, hm⟩, false) = 0 ∧ x (⟨m, hm⟩, true) = 0 := by
          intro m
          induction m with
          | zero => intro _; exact ⟨hx0_f, hx0_t⟩
          | succ m ih =>
            intro hm1
            obtain ⟨hmf, hmt⟩ := ih (by omega)
            have hdf := chainQuotient_diff_false hs ht x hm1
            rw [hx_add, hx_add, hmf, hmt] at hdf
            have hm1_f : x (⟨m + 1, hm1⟩, false) = 0 := by
              have hmul : (μ + 1) * x (⟨m + 1, hm1⟩, false) = 0 := by linarith
              exact (mul_eq_zero.mp hmul).resolve_left hμ1
            have hdt := chainQuotient_diff_true hs ht x hm1
            rw [hx_add, hx_add, hmt, hm1_f] at hdt
            have hm1_t : x (⟨m + 1, hm1⟩, true) = 0 := by
              have hmul : (μ + 1) * x (⟨m + 1, hm1⟩, true) = 0 := by linarith
              exact (mul_eq_zero.mp hmul).resolve_left hμ1
            exact ⟨hm1_f, hm1_t⟩
        have hx_zero : x = 0 := by
          ext ⟨⟨m, hm⟩, false | true⟩
          · exact (hall m hm).1
          · exact (hall m hm).2
        exact sub_eq_zero.mp (Subtype.ext hx_zero)
      have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by
        rw [Module.finrank_prod, Module.finrank_self]
      exact (LinearMap.finrank_le_finrank_of_injective hL).trans_eq hfin

/-- Sharpness of `count_roots_charpoly_chainQuotient_le_two`: for the `6`-vertex chain graph
`0 1^2 0^2 1`, the eigenvalue `3` of `chainQuotient ![1, 2] ![2, 1]` achieves multiplicity `2`. -/
theorem count_three_charpoly_chainQuotient_one_two_two_one :
    (chainQuotient ![1, 2] ![2, 1]).charpoly.roots.count 3 = 2 := by
  have hcp : (chainQuotient ![1, 2] ![2, 1]).charpoly =
      (Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C (-3)) *
        (Polynomial.X - Polynomial.C 3) ^ 2 := by
    rw [charpoly_chainQuotient_two (by decide) (by decide) (by decide) (by decide)]
    push_cast
    simp only [map_neg, map_one, map_ofNat]
    ring
  have h12 : (Polynomial.X - Polynomial.C (-1 : ℝ)) *
      (Polynomial.X - Polynomial.C (-3 : ℝ)) ≠ 0 :=
    mul_ne_zero (Polynomial.monic_X_sub_C _).ne_zero (Polynomial.monic_X_sub_C _).ne_zero
  have h3 : (Polynomial.X - Polynomial.C (3 : ℝ)) ^ 2 ≠ 0 :=
    ((Polynomial.monic_X_sub_C _).pow 2).ne_zero
  rw [hcp, Polynomial.roots_mul (mul_ne_zero h12 h3), Polynomial.roots_mul h12,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C]
  norm_num

end ChainSeidelMultiplicity

end Papers.arxiv_2308_00340
