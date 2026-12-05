module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jop Briët, Davi Castro-Silva, "On the
   Threshold for Szemerédi's Theorem with Random Differences", arXiv:2304.03234 (v2),
   https://arxiv.org/abs/2304.03234v2, DOI: https://doi.org/10.37236/12415. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MixedOperatorNorm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2304_03234.MainOdd
public import Papers.arxiv_2304_03234.MainOddHypergraph
public import Papers.arxiv_2304_03234.Reduction

import PaperLib.Probability.RandomMatrix.RademacherKhintchine
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pruned Pair Row Matrices and Odd-Length Threshold Bound

Formalizes the remainder of Section 3.6 of Briët–Castro-Silva (`arXiv:2304.03234v2`), completing
the odd progression case `k = 2 * r + 1` (`r ≥ 1`, `k ≥ 3`) by combining the `ℓ∞ → ℓ¹` lower bound
from `avg_inftyToOneNorm_pairMatrix_ge`, the pruning tail estimate `pairHypergraph_prune_tail`, and
`Matrix.rademacher_bool_sum_l2_opNorm_le_ten` to establish `m ≪_k (log |G|)^{2k + 1} |G|^{1 - 2/k}`
under standard Lean axioms.

## Main declarations

* `prunedPairRowMatrix`, `prunedPairRowMatrix_def`, `prunedPairRowMatrix_apply`,
  `prunedPairRowMatrix_isSymm`, `l2OpNorm_prunedPairRowMatrix_le`,
  `inftyToOneNorm_sub_prunedPairRowMatrix_le`
* `odd_card_bound_of_cauchy_schwarz`, `odd_card_bound_of_xorForm`

## Source correspondence

* Jop Briët and Davi Castro-Silva, *On the Threshold for Szemerédi's Theorem with Random
  Differences*, `arXiv:2304.03234v2` (`random_szemeredi.tex`): Section 3.6 (pp. 14–16,
  lines 889–982).

## Formalization Notes

* Rademacher Khintchine (`thm:Khintchine`, `README.md#formalization-notes` §1) requires
  `2 ≤ choose N s` (satisfied
  here since `8 ≤ N` and `9 ≤ s ≤ N / 3`), and the pruning error bound `eq:prune_bound` carries the
  explicit `r`-dependent factor `2 * C'_tail * m / N^3` propagated from `lem:prune`
  (`README.md#formalization-notes`
  §2).
-/

@[expose] public section

open Finset
open scoped BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2304_03234

private lemma one_le_log_of_eight_le {N : ℕ} (hN8 : 8 ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  have h1 : Real.exp 1 ≤ (N : ℝ) := by
    have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    linarith
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) h1


/-! ### 3. Pruned Row Matrices and Khintchine Bound -/

/-- The pruned row-grouped matrix `prunedPairRowMatrix D r s B R τ i`, obtained from
`pairRowMatrix D r s R τ i` by zeroing out every row and column whose `ℓ¹` weight is at least `B`.
-/
noncomputable def prunedPairRowMatrix {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (B : ℝ) (R : Finset (Fin m)) (τ : R → Bool) (i : Fin m) :
    Matrix ↥((Finset.univ : Finset G).powersetCard s)
      ↥((Finset.univ : Finset G).powersetCard s) ℝ :=
  Matrix.of fun S T ↦
    if Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S < B ∧
        Matrix.rowL1Norm (pairRowMatrix D r s R τ i) T < B
    then pairRowMatrix D r s R τ i S T else 0

/-- Definitional unfolding of `prunedPairRowMatrix`. -/
theorem prunedPairRowMatrix_def {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (B : ℝ) (R : Finset (Fin m)) (τ : R → Bool) (i : Fin m) :
    prunedPairRowMatrix D r s B R τ i = Matrix.of fun S T ↦
      if Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S < B ∧
          Matrix.rowL1Norm (pairRowMatrix D r s R τ i) T < B
      then pairRowMatrix D r s R τ i S T else 0 :=
  rfl

/-- Entrywise evaluation of `prunedPairRowMatrix`. -/
@[simp, grind =]
theorem prunedPairRowMatrix_apply {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (B : ℝ) (R : Finset (Fin m)) (τ : R → Bool) (i : Fin m)
    (S T : ↥((Finset.univ : Finset G).powersetCard s)) :
    prunedPairRowMatrix D r s B R τ i S T =
      if Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S < B ∧
          Matrix.rowL1Norm (pairRowMatrix D r s R τ i) T < B
      then pairRowMatrix D r s R τ i S T else 0 :=
  rfl

/-- Every `prunedPairRowMatrix D r s B R τ i` is symmetric. -/
theorem prunedPairRowMatrix_isSymm {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (B : ℝ) (R : Finset (Fin m)) (τ : R → Bool) (i : Fin m) :
    (prunedPairRowMatrix D r s B R τ i).IsSymm := by
  ext S T
  rw [Matrix.transpose_apply, prunedPairRowMatrix_apply, prunedPairRowMatrix_apply]
  have hsymm : pairRowMatrix D r s R τ i T S = pairRowMatrix D r s R τ i S T :=
    congr_fun (congr_fun (pairRowMatrix_isSymm D r s R τ i) S) T
  by_cases hS : Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S < B <;>
    by_cases hT : Matrix.rowL1Norm (pairRowMatrix D r s R τ i) T < B
  · rw [ite_eq_left ⟨hT, hS⟩, ite_eq_left ⟨hS, hT⟩, hsymm]
  · rw [ite_eq_right fun h ↦ hT h.1, ite_eq_right fun h ↦ hT h.2]
  · rw [ite_eq_right fun h ↦ hS h.2, ite_eq_right fun h ↦ hS h.1]
  · rw [ite_eq_right fun h ↦ hT h.1, ite_eq_right fun h ↦ hS h.1]

/-- Spectral operator-norm bound `‖prunedPairRowMatrix D r s B R τ i‖ ≤ B` for `0 ≤ B`. -/
theorem l2OpNorm_prunedPairRowMatrix_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (R : Finset (Fin m)) (τ : R → Bool) (i : Fin m) :
    ‖prunedPairRowMatrix D r s B R τ i‖ ≤ B := by
  refine (Matrix.l2_opNorm_le_maxRowL1_of_isSymm
    (prunedPairRowMatrix_isSymm D r s B R τ i)).trans ?_
  rw [Matrix.maxRowL1Norm_le_iff]
  refine ⟨hB, fun S ↦ ?_⟩
  rw [Matrix.rowL1Norm_def]
  by_cases hS : Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S < B
  · calc
      ∑ T : ↥((Finset.univ : Finset G).powersetCard s), ‖prunedPairRowMatrix D r s B R τ i S T‖
        ≤ ∑ T : ↥((Finset.univ : Finset G).powersetCard s), ‖pairRowMatrix D r s R τ i S T‖ := by
          refine Finset.sum_le_sum fun T _ ↦ ?_
          rw [prunedPairRowMatrix_apply]
          split_ifs
          · exact le_rfl
          · simp
      _ = Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S := (Matrix.rowL1Norm_def _ _).symm
      _ ≤ B := hS.le
  · have hzero : ∀ T : ↥((Finset.univ : Finset G).powersetCard s),
        ‖prunedPairRowMatrix D r s B R τ i S T‖ = 0 := fun T ↦ by
      rw [prunedPairRowMatrix_apply, ite_eq_right fun h ↦ hS h.1, norm_zero]
    simp_rw [hzero, Finset.sum_const_zero]
    exact hB

/-- Mixed `ℓ∞ → ℓ¹` pruning error bound: zeroing heavy rows and columns changes
`pairRowMatrix D r s R τ i` by at most `(2 * C'_tail * m / |G|^3) * choose |G| s` in
`inftyToOneNorm`. -/
theorem inftyToOneNorm_sub_prunedPairRowMatrix_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (B C'_tail : ℝ)
    (R : Finset (Fin m)) (τ : R → Bool) (i : Fin m)
    (htail : ((Nat.choose (Fintype.card G) s : ℝ)⁻¹ *
      ((Finset.univ : Finset ↥((Finset.univ : Finset G).powersetCard s)).filter
        (fun S ↦ B ≤ Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S)).card : ℝ) ≤
      C'_tail / (Fintype.card G : ℝ) ^ 4) :
    Matrix.inftyToOneNorm (pairRowMatrix D r s R τ i - prunedPairRowMatrix D r s B R τ i) ≤
      2 * C'_tail * (m : ℝ) / (Fintype.card G : ℝ) ^ 3 * (Nat.choose (Fintype.card G) s : ℝ) := by
  let U := ↥((Finset.univ : Finset G).powersetCard s)
  let heavy : Finset U :=
    (Finset.univ : Finset U).filter (fun S ↦ B ≤ Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S)
  have hN_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hentry : ∀ S T : U,
      ‖(pairRowMatrix D r s R τ i - prunedPairRowMatrix D r s B R τ i) S T‖ ≤
        (if B ≤ Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S then
            ‖pairRowMatrix D r s R τ i S T‖ else 0) +
          (if B ≤ Matrix.rowL1Norm (pairRowMatrix D r s R τ i) T then
            ‖pairRowMatrix D r s R τ i S T‖ else 0) := by
    intro S T
    rw [Matrix.sub_apply, prunedPairRowMatrix_apply]
    by_cases hST : Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S < B ∧
        Matrix.rowL1Norm (pairRowMatrix D r s R τ i) T < B
    · rw [ite_eq_left hST, sub_self, norm_zero]; positivity
    · rw [ite_eq_right hST, sub_zero]
      rw [not_and_or, not_lt, not_lt] at hST
      rcases hST with hS | hT
      · rw [ite_eq_left hS]; exact le_add_of_nonneg_right (by split_ifs <;> positivity)
      · rw [ite_eq_left hT]; exact le_add_of_nonneg_left (by split_ifs <;> positivity)
  have hsymm : ∀ T : U,
      Matrix.colL1Norm (pairRowMatrix D r s R τ i) T =
        Matrix.rowL1Norm (pairRowMatrix D r s R τ i) T := fun T ↦ by
    rw [Matrix.colL1Norm_eq_rowL1Norm_transpose, (pairRowMatrix_isSymm D r s R τ i).eq]
  have hrow_sum :
      (∑ S : U, ∑ T : U,
          if B ≤ Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S then
            ‖pairRowMatrix D r s R τ i S T‖ else 0) =
        ∑ S : U, if B ≤ Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S then
          Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S else 0 := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hS : B ≤ Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S
    · simp_rw [ite_eq_left hS]; exact (Matrix.rowL1Norm_def _ S).symm
    · simp [hS]
  have hcol_sum :
      (∑ S : U, ∑ T : U,
          if B ≤ Matrix.rowL1Norm (pairRowMatrix D r s R τ i) T then
            ‖pairRowMatrix D r s R τ i S T‖ else 0) =
        ∑ T : U, if B ≤ Matrix.rowL1Norm (pairRowMatrix D r s R τ i) T then
          Matrix.colL1Norm (pairRowMatrix D r s R τ i) T else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hT : B ≤ Matrix.rowL1Norm (pairRowMatrix D r s R τ i) T
    · simp_rw [ite_eq_left hT]; exact (Matrix.colL1Norm_def _ T).symm
    · simp [hT]
  have hsum_bound :
      Matrix.inftyToOneNorm (pairRowMatrix D r s R τ i - prunedPairRowMatrix D r s B R τ i) ≤
        2 * ((m : ℝ) * (Fintype.card G : ℝ)) * (#heavy : ℝ) := by
    calc
      Matrix.inftyToOneNorm (pairRowMatrix D r s R τ i - prunedPairRowMatrix D r s B R τ i)
        ≤ ∑ S : U, Matrix.rowL1Norm
            (pairRowMatrix D r s R τ i - prunedPairRowMatrix D r s B R τ i) S :=
          Matrix.inftyToOneNorm_le_sum_rowL1Norm _
      _ = ∑ S : U, ∑ T : U,
            ‖(pairRowMatrix D r s R τ i - prunedPairRowMatrix D r s B R τ i) S T‖ :=
          Finset.sum_congr rfl fun S _ ↦ Matrix.rowL1Norm_def _ S
      _ ≤ ∑ S : U, ∑ T : U,
            ((if B ≤ Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S then
                ‖pairRowMatrix D r s R τ i S T‖ else 0) +
              (if B ≤ Matrix.rowL1Norm (pairRowMatrix D r s R τ i) T then
                ‖pairRowMatrix D r s R τ i S T‖ else 0)) :=
          Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun T _ ↦ hentry S T
      _ = (∑ S : U, if B ≤ Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S then
              Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S else 0) +
            (∑ T : U, if B ≤ Matrix.rowL1Norm (pairRowMatrix D r s R τ i) T then
              Matrix.colL1Norm (pairRowMatrix D r s R τ i) T else 0) := by
          simp_rw [Finset.sum_add_distrib, hrow_sum, hcol_sum]
      _ = 2 * ∑ S : U, if B ≤ Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S then
              Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S else 0 := by
          simp_rw [hsymm]; ring
      _ ≤ 2 * ∑ S : U, if B ≤ Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S then
              (m : ℝ) * (Fintype.card G : ℝ) else 0 := by
          gcongr with S
          split_ifs
          · exact rowL1Norm_pairRowMatrix_le_mul_card D r s R τ i S
          · exact le_rfl
      _ = 2 * ((m : ℝ) * (Fintype.card G : ℝ)) * (#heavy : ℝ) := by
          have hcard_eq : (∑ S : U, if B ≤ Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S then
              ((m : ℝ) * (Fintype.card G : ℝ)) else 0) =
              ((m : ℝ) * (Fintype.card G : ℝ)) * (#heavy : ℝ) := by
            rw [← Finset.sum_filter]
            change ∑ _S ∈ heavy, ((m : ℝ) * (Fintype.card G : ℝ)) = _
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [hcard_eq]; ring
  by_cases hsN : s ≤ Fintype.card G
  · have hch_pos : (0 : ℝ) < (Nat.choose (Fintype.card G) s : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hsN)
    have hheavy_le : (#heavy : ℝ) ≤
        (Nat.choose (Fintype.card G) s : ℝ) * (C'_tail / (Fintype.card G : ℝ) ^ 4) := by
      have h1 := mul_le_mul_of_nonneg_left htail hch_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hch_pos.ne', one_mul] at h1
    calc
      Matrix.inftyToOneNorm (pairRowMatrix D r s R τ i - prunedPairRowMatrix D r s B R τ i)
        ≤ 2 * ((m : ℝ) * (Fintype.card G : ℝ)) * (#heavy : ℝ) := hsum_bound
      _ ≤ 2 * ((m : ℝ) * (Fintype.card G : ℝ)) *
            ((Nat.choose (Fintype.card G) s : ℝ) * (C'_tail / (Fintype.card G : ℝ) ^ 4)) := by
          gcongr
      _ = 2 * C'_tail * (m : ℝ) / (Fintype.card G : ℝ) ^ 3 *
            (Nat.choose (Fintype.card G) s : ℝ) := by
          field_simp [hN_pos.ne']
  · have hch0 : Nat.choose (Fintype.card G) s = 0 :=
      Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hsN)
    have hempty : IsEmpty U := by
      rw [← Fintype.card_eq_zero_iff, Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_univ, hch0]
    rw [Matrix.inftyToOneNorm_of_isEmpty_left, hch0, Nat.cast_zero, mul_zero]

/-! ### 4. Main Odd-Case Bound -/

private lemma two_le_choose_of_one_le_lt_odd {N s : ℕ} (hs1 : 1 ≤ s) (hsN : s + 1 ≤ N) :
    2 ≤ Nat.choose N s := by
  have hN1 : N = (N - 1) + 1 := by omega
  have hs1' : s = (s - 1).succ := by omega
  rw [hN1, hs1', Nat.choose_succ_succ, ← hs1']
  exact Nat.add_le_add (Nat.choose_pos (by omega : s - 1 ≤ N - 1))
    (Nat.choose_pos (by omega : s ≤ N - 1))

private lemma odd_choose_ratio {N r s : ℕ} (hN_pos : (0 : ℝ) < (N : ℝ))
    (h4rs : 4 * r ≤ s) (h2sN : 2 * s ≤ N) (h8rN : 8 * r ≤ N)
    (hs_half_rpow : 1 / 2 * (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) ≤ (s : ℝ)) :
    (Nat.choose N s : ℝ) ≤
      (16 : ℝ) ^ (2 * r) * (N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) *
        (Nat.choose (N - 4 * r) (s - 2 * r) : ℝ) := by
  have hbinom_real : (Nat.choose N s : ℝ) * (s : ℝ) ^ (2 * r) ≤
      (8 : ℝ) ^ (2 * r) * (N : ℝ) ^ (2 * r) * (Nat.choose (N - 4 * r) (s - 2 * r) : ℝ) := by
    have hnat := choose_mul_pow_le_choose_sub (u := 2 * r) (by omega : 2 * (2 * r) ≤ s) h2sN
      (by omega : 4 * (2 * r) ≤ N)
    rw [show 2 * (2 * r) = 4 * r by omega] at hnat
    exact_mod_cast hnat
  rcases Nat.eq_zero_or_pos r with rfl | _hr
  · simp
  · have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hNr_le : (N : ℝ) ^ (2 * r) ≤
        (2 : ℝ) ^ (2 * r) * (N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) * (s : ℝ) ^ (2 * r) := by
      have hk_r : ((2 * r + 1 : ℕ) : ℝ) = 2 * (r : ℝ) + 1 := by push_cast; ring
      have hden_ne : 2 * (r : ℝ) + 1 ≠ 0 := by positivity
      have hpow := pow_le_pow_left₀ (by positivity) hs_half_rpow (2 * r)
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le] at hpow
      have hexp : ((2 * r : ℕ) : ℝ) - (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) =
          (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) * ((2 * r : ℕ) : ℝ) := by
        rw [hk_r]; push_cast; field_simp [hden_ne]; ring
      have hNr_eq : (N : ℝ) ^ (2 * r) =
          (2 : ℝ) ^ (2 * r) * (N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) *
            ((1 / 2 : ℝ) ^ (2 * r) *
              (N : ℝ) ^ ((1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) * ((2 * r : ℕ) : ℝ))) := by
        have hhalf2 : (1 / 2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ (2 * r) = 1 := by
          rw [← mul_pow]; norm_num
        calc
          (N : ℝ) ^ (2 * r)
            = (N : ℝ) ^ ((2 * r : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
          _ = (N : ℝ) ^ ((2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) +
                (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) * ((2 * r : ℕ) : ℝ)) := by
              congr 1; rw [← hexp]; ring
          _ = (N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) *
                (N : ℝ) ^ ((1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) * ((2 * r : ℕ) : ℝ)) :=
              Real.rpow_add hN_pos _ _
          _ = ((1 / 2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ (2 * r)) *
                ((N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) *
                  (N : ℝ) ^ ((1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) * ((2 * r : ℕ) : ℝ))) := by
              rw [hhalf2, one_mul]
          _ = (2 : ℝ) ^ (2 * r) * (N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) *
                ((1 / 2 : ℝ) ^ (2 * r) *
                  (N : ℝ) ^ ((1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) * ((2 * r : ℕ) : ℝ))) := by
              ring
      exact hNr_eq ▸ mul_le_mul_of_nonneg_left hpow (by positivity)
    have h16 : (16 : ℝ) ^ (2 * r) = (8 : ℝ) ^ (2 * r) * (2 : ℝ) ^ (2 * r) := by
      rw [← mul_pow]; norm_num
    have hmul_sr : (Nat.choose N s : ℝ) * (s : ℝ) ^ (2 * r) ≤
        ((16 : ℝ) ^ (2 * r) * (N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) *
          (Nat.choose (N - 4 * r) (s - 2 * r) : ℝ)) * (s : ℝ) ^ (2 * r) := by
      calc
        (Nat.choose N s : ℝ) * (s : ℝ) ^ (2 * r)
          ≤ (8 : ℝ) ^ (2 * r) * (N : ℝ) ^ (2 * r) *
              (Nat.choose (N - 4 * r) (s - 2 * r) : ℝ) := hbinom_real
        _ ≤ (8 : ℝ) ^ (2 * r) *
              ((2 : ℝ) ^ (2 * r) * (N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) *
                (s : ℝ) ^ (2 * r)) * (Nat.choose (N - 4 * r) (s - 2 * r) : ℝ) := by gcongr
        _ = ((16 : ℝ) ^ (2 * r) * (N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) *
              (Nat.choose (N - 4 * r) (s - 2 * r) : ℝ)) * (s : ℝ) ^ (2 * r) := by
            rw [h16]; ring
    exact le_of_mul_le_mul_right hmul_sr (pow_pos hs_pos (2 * r))

private lemma odd_algebraic_finish {r : ℕ}
    {denom A C_odd K N_r m_r s_r logN : ℝ}
    (hdenom_pos : 0 < denom) (hK_pos : 0 < K) (hN_pos : 0 < N_r) (hm_pos : 0 < m_r)
    (hs_nn : 0 ≤ s_r) (hlog_nn : 0 ≤ logN)
    (hhalf_sub : denom * K * m_r ^ 2 * N_r ≤
      (10 * A * C_odd * Real.sqrt (s_r * logN) * logN ^ (2 * r + 1)) *
        (Real.sqrt m_r * m_r) * K * N_r) :
    m_r ≤ (10 * A * C_odd / denom) ^ 2 * (s_r * logN ^ (2 * (2 * r + 1) + 1)) := by
  have hcancel_KN : denom * m_r ^ 2 ≤
      (10 * A * C_odd * Real.sqrt (s_r * logN) * logN ^ (2 * r + 1)) * (Real.sqrt m_r * m_r) := by
    rw [show denom * K * m_r ^ 2 * N_r = (denom * m_r ^ 2) * (K * N_r) by ring,
      show (10 * A * C_odd * Real.sqrt (s_r * logN) * logN ^ (2 * r + 1)) *
          (Real.sqrt m_r * m_r) * K * N_r =
        ((10 * A * C_odd * Real.sqrt (s_r * logN) * logN ^ (2 * r + 1)) *
          (Real.sqrt m_r * m_r)) * (K * N_r) by ring] at hhalf_sub
    exact le_of_mul_le_mul_right hhalf_sub (mul_pos hK_pos hN_pos)
  have hcancel_sqrt_m : denom * Real.sqrt m_r ≤
      10 * A * C_odd * Real.sqrt (s_r * logN) * logN ^ (2 * r + 1) := by
    have hm_eq : m_r = Real.sqrt m_r * Real.sqrt m_r := (Real.mul_self_sqrt hm_pos.le).symm
    have hrew1 : denom * m_r ^ 2 = (denom * Real.sqrt m_r) * (Real.sqrt m_r * m_r) := by
      have hsq : m_r ^ 2 = Real.sqrt m_r * Real.sqrt m_r * m_r := by
        rw [sq, ← hm_eq]
      rw [hsq]
      ring
    rw [hrew1] at hcancel_KN
    exact le_of_mul_le_mul_right hcancel_KN (mul_pos (Real.sqrt_pos.mpr hm_pos) hm_pos)
  have hsq_raw := pow_le_pow_left₀ (by positivity) hcancel_sqrt_m 2
  have hL : (denom * Real.sqrt m_r) ^ 2 = denom ^ 2 * m_r := by
    rw [mul_pow, Real.sq_sqrt hm_pos.le]
  have hR : (10 * A * C_odd * Real.sqrt (s_r * logN) * logN ^ (2 * r + 1)) ^ 2 =
      (10 * A * C_odd) ^ 2 * (s_r * logN ^ (2 * (2 * r + 1) + 1)) := by
    calc
      (10 * A * C_odd * Real.sqrt (s_r * logN) * logN ^ (2 * r + 1)) ^ 2
        = (10 * A * C_odd) ^ 2 * (Real.sqrt (s_r * logN)) ^ 2 *
            (logN ^ (2 * r + 1)) ^ 2 := by ring
      _ = (10 * A * C_odd) ^ 2 * (s_r * logN) * logN ^ (2 * (2 * r + 1)) := by
          rw [Real.sq_sqrt (mul_nonneg hs_nn hlog_nn), ← pow_mul, mul_comm (2 * r + 1) 2]
      _ = (10 * A * C_odd) ^ 2 * (s_r * logN ^ (2 * (2 * r + 1) + 1)) := by
          rw [pow_succ]; ring
  rw [hL, hR] at hsq_raw
  have hsq' : denom ^ 2 * m_r ≤ denom ^ 2 * ((10 * A * C_odd / denom) ^ 2 *
      (s_r * logN ^ (2 * (2 * r + 1) + 1))) := by
    refine hsq_raw.trans_eq ?_
    rw [div_pow]
    field_simp [hdenom_pos.ne']
  exact le_of_mul_le_mul_left hsq' (sq_pos_of_pos hdenom_pos)

/-- **Odd-length threshold bound from the Cauchy–Schwarz bilinear correlation**: for `r ≥ 1`
(`k = 2 * r + 1 ≥ 3`) and `c₁ > 0`, there exist `C > 0` and `N₀ ≥ 8` such that in any finite
abelian group `G` of order `N ≥ N₀` coprime to `(2 * r)!`, any `1 ≤ m ≤ N` admitting disjoint
`L, R ⊆ Fin m` with bilinear correlation `c₁ * m² * N` satisfies
`m ≤ C * (log N)^(2*k + 1) * N^(1 - 2 / k)`. -/
theorem odd_card_bound_of_cauchy_schwarz (r : ℕ) (hr : 1 ≤ r) (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ C > 0, ∃ N₀ : ℕ, 8 ≤ N₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G],
        N₀ ≤ Fintype.card G →
        Nat.Coprime (Fintype.card G) (2 * r).factorial →
        ∀ {m : ℕ}, 1 ≤ m → m ≤ Fintype.card G →
        ∀ {L R : Finset (Fin m)}, Disjoint L R →
        c₁ * (m : ℝ) ^ 2 * (Fintype.card G : ℝ) ≤
          ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ #L * (2 : ℝ) ^ #R)⁻¹ *
            ∑ D : Fin m → G, ∑ σ : L → Bool, ∑ τ : R → Bool,
              (Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
                (fun Z ↦ ∑ i : L, ∑ j : R, ∑ x : G,
                  (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) *
                    ∏ ℓ ∈ Finset.Icc 1 (2 * r),
                      signZ Z (x + ℓ • D i.1) * signZ Z (x + ℓ • D j.1)) →
        (m : ℝ) ≤ C * (Real.log (Fintype.card G : ℝ)) ^ (2 * (2 * r + 1) + 1) *
          (Fintype.card G : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) := by
  obtain ⟨C_odd, C'_tail, hC_odd, hC'_tail, hprune⟩ := pairHypergraph_prune_tail r hr
  let denom : ℝ := (c₁ / 8) * (Nat.choose (2 * r) r : ℝ) ^ 2
  have hch_2r_pos : (0 : ℝ) < (Nat.choose (2 * r) r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hdenom_pos : 0 < denom := by dsimp only [denom]; positivity
  let A_const : ℝ := (16 : ℝ) ^ (2 * r)
  let C : ℝ := max 1 ((10 * A_const * C_odd / denom) ^ 2)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let M_thresh : ℕ := max 9 (4 * r)
  let N₀ : ℕ :=
    max 8 (max (3 ^ (2 * r + 1)) (max (M_thresh ^ 3)
      (max (Nat.ceil ((16 * (r : ℝ) * Real.exp 2) / c₁) + 1)
        (max (Nat.ceil ((16 * (4 * (r : ℝ) ^ 2 + 2)) / c₁ ^ 2))
          (Nat.ceil (16 * A_const * C'_tail / c₁))))))
  refine ⟨C, hC_pos, N₀, le_max_left _ _, ?_⟩
  intro G _ _ _ hN₀ hcop m hm1 hmN L R hdisj havg
  let N : ℕ := Fintype.card G
  have hN8 : 8 ≤ N := (le_max_left _ _).trans hN₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_eight_le hN8
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlogN_ge1
  by_cases hm_big : (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) ≤ (m : ℝ)
  · have hN_pow3 : 3 ^ (2 * r + 1) ≤ N ^ 2 := by
      have h1 : 3 ^ (2 * r + 1) ≤ N :=
        ((le_max_left _ _).trans (le_max_right 8 _)).trans hN₀
      nlinarith
    have hN_M3 : M_thresh ^ 3 ≤ N :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right 8 _)).trans hN₀
    have hN_mult : (16 * (r : ℝ) * Real.exp 2) / c₁ < (N : ℝ) ^ 5 := by
      have h1 : Nat.ceil ((16 * (r : ℝ) * Real.exp 2) / c₁) + 1 ≤ N :=
        ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right 8 _)).trans hN₀
      have hlt : (16 * (r : ℝ) * Real.exp 2) / c₁ < (N : ℝ) := by
        have hceil := Nat.le_ceil ((16 * (r : ℝ) * Real.exp 2) / c₁)
        have hlt_nat : (Nat.ceil ((16 * (r : ℝ) * Real.exp 2) / c₁) : ℝ) < (N : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil ((16 * (r : ℝ) * Real.exp 2) / c₁) < N)
        exact lt_of_le_of_lt hceil hlt_nat
      have hN5 : (N : ℝ) ≤ (N : ℝ) ^ 5 := le_self_pow₀ hN1_real (by omega)
      exact lt_of_lt_of_le hlt hN5
    have hN_dist : (16 * (4 * (r : ℝ) ^ 2 + 2)) / c₁ ^ 2 ≤ (N : ℝ) := by
      have h1 : Nat.ceil ((16 * (4 * (r : ℝ) ^ 2 + 2)) / c₁ ^ 2) ≤ N :=
        (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right 8 _)).trans hN₀
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hN_tail : 16 * A_const * C'_tail / c₁ ≤ (N : ℝ) := by
      have h1 : Nat.ceil (16 * A_const * C'_tail / c₁) ≤ N :=
        (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right 8 _)).trans hN₀
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    let s : ℕ := Nat.floor ((N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)))
    obtain ⟨hs2, hs_le_rpow, hs_half_rpow, h3s⟩ :=
      floor_rpow_one_sub_bounds (by omega : 3 ≤ 2 * r + 1) hN8 hN_pow3
    have hs_ge_M : M_thresh ≤ s := by
      have hM3_real : (M_thresh : ℝ) ^ (3 : ℝ) ≤ (N : ℝ) := by
        have hnat : ((M_thresh ^ 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_M3
        simpa using hnat
      have hM_le_cbrt : (M_thresh : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
        have hrp := Real.rpow_le_rpow (by positivity) hM3_real (by positivity : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_mul (Nat.cast_nonneg _), show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num,
          Real.rpow_one] at hrp
        exact hrp
      have hexp_ge : (1 / 3 : ℝ) ≤ 1 - 2 / ((2 * r + 1 : ℕ) : ℝ) := by
        have h3le : (3 : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * r + 1)
        have hdiv : 2 / ((2 * r + 1 : ℕ) : ℝ) ≤ 2 / 3 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3le
        linarith
      have hcbrt_le : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1_real hexp_ge
      exact Nat.le_floor (hM_le_cbrt.trans hcbrt_le)
    have hs9 : 9 ≤ s := (le_max_left 9 (4 * r)).trans hs_ge_M
    have h4rs : 4 * r ≤ s := (le_max_right 9 (4 * r)).trans hs_ge_M
    have h2rs : 2 * r ≤ s := by omega
    have hsr_sub : s - 2 * r ≤ N - 4 * r := by omega
    obtain ⟨D, hD_exp, hD_dist, hD_mult⟩ := exists_good_diffSeq_odd hm1 hmN hdisj
      hcop hc₁ hN_mult havg
    obtain ⟨τ, hlower⟩ := avg_inftyToOneNorm_pairMatrix_ge h2rs D hc₁ hN_dist hD_exp hD_dist
    let B : ℝ := C_odd * (Real.log (N : ℝ)) ^ (2 * r + 1) *
      ((m : ℝ) / (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)))
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    let U := ↥((Finset.univ : Finset G).powersetCard s)
    let εsign : (L → Bool) → L → ℝ := fun σ i ↦ if σ i then 1 else -1
    have hprune_i : ∀ i : L,
        Matrix.inftyToOneNorm
            (pairRowMatrix D r s R τ i.1 - prunedPairRowMatrix D r s B R τ i.1) ≤
          2 * C'_tail * (m : ℝ) / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ) := fun i ↦
      inftyToOneNorm_sub_prunedPairRowMatrix_le D r s B C'_tail R τ i.1
        (hprune D i.1 R τ hcop hN8 hs9 h3s hs_le_rpow hm_big hD_mult)
    have hcard_U : Fintype.card U = Nat.choose N s := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
    have hL_le_m : (#L : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_le_univ L).trans_eq (Fintype.card_fin m)
    have hsplit_σ : ∀ σ : L → Bool,
        Matrix.inftyToOneNorm (∑ i : L, εsign σ i • pairRowMatrix D r s R τ i.1) ≤
          (Nat.choose N s : ℝ) * ‖∑ i : L, εsign σ i • prunedPairRowMatrix D r s B R τ i.1‖ +
            (m : ℝ) * (2 * C'_tail * (m : ℝ) / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ)) := fun σ ↦ by
      have hdecomp : (∑ i : L, εsign σ i • pairRowMatrix D r s R τ i.1) =
          (∑ i : L, εsign σ i • prunedPairRowMatrix D r s B R τ i.1) +
            ∑ i : L, εsign σ i •
              (pairRowMatrix D r s R τ i.1 - prunedPairRowMatrix D r s B R τ i.1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_add, add_sub_cancel]
      have hnorm1 :
          Matrix.inftyToOneNorm (∑ i : L, εsign σ i • prunedPairRowMatrix D r s B R τ i.1) ≤
            (Nat.choose N s : ℝ) *
              ‖∑ i : L, εsign σ i • prunedPairRowMatrix D r s B R τ i.1‖ := by
        have h := Matrix.inftyToOneNorm_le_card_mul_l2OpNorm
          (∑ i : L, εsign σ i • prunedPairRowMatrix D r s B R τ i.1)
        rwa [hcard_U] at h
      have hnorm2 : Matrix.inftyToOneNorm
          (∑ i : L, εsign σ i •
            (pairRowMatrix D r s R τ i.1 - prunedPairRowMatrix D r s B R τ i.1)) ≤
          (m : ℝ) * (2 * C'_tail * (m : ℝ) / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ)) := by
        calc
          Matrix.inftyToOneNorm
              (∑ i : L, εsign σ i •
                (pairRowMatrix D r s R τ i.1 - prunedPairRowMatrix D r s B R τ i.1))
            ≤ ∑ i : L, Matrix.inftyToOneNorm
                (εsign σ i •
                  (pairRowMatrix D r s R τ i.1 - prunedPairRowMatrix D r s B R τ i.1)) :=
              Matrix.inftyToOneNorm_sum_le _ _
          _ = ∑ i : L,
                Matrix.inftyToOneNorm
                  (pairRowMatrix D r s R τ i.1 - prunedPairRowMatrix D r s B R τ i.1) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Matrix.inftyToOneNorm_smul]
              have h1 : |εsign σ i| = 1 := by dsimp only [εsign]; cases σ i <;> simp
              rw [h1, one_mul]
          _ ≤ ∑ _i : L, (2 * C'_tail * (m : ℝ) / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ)) :=
              Finset.sum_le_sum fun i _ ↦ hprune_i i
          _ = (#L : ℝ) * (2 * C'_tail * (m : ℝ) / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (m : ℝ) * (2 * C'_tail * (m : ℝ) / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ)) := by
              gcongr
      exact (hdecomp ▸ Matrix.inftyToOneNorm_add_le _ _).trans (add_le_add hnorm1 hnorm2)
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ #L := by positivity
    have havg_split :
        ((2 : ℝ) ^ #L)⁻¹ * ∑ σ : L → Bool,
            Matrix.inftyToOneNorm (∑ i : L, εsign σ i • pairRowMatrix D r s R τ i.1) ≤
          (Nat.choose N s : ℝ) * (((2 : ℝ) ^ #L)⁻¹ *
              ∑ σ : L → Bool, ‖∑ i : L, εsign σ i • prunedPairRowMatrix D r s B R τ i.1‖) +
            (m : ℝ) * (2 * C'_tail * (m : ℝ) / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ)) := by
      calc
        ((2 : ℝ) ^ #L)⁻¹ * ∑ σ : L → Bool,
            Matrix.inftyToOneNorm (∑ i : L, εsign σ i • pairRowMatrix D r s R τ i.1)
          ≤ ((2 : ℝ) ^ #L)⁻¹ * ∑ σ : L → Bool,
              ((Nat.choose N s : ℝ) * ‖∑ i : L, εsign σ i • prunedPairRowMatrix D r s B R τ i.1‖ +
                (m : ℝ) * (2 * C'_tail * (m : ℝ) / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ))) := by
            gcongr with σ; exact hsplit_σ σ
        _ = _ := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
              ← Finset.mul_sum]
            field_simp [h2L_pos.ne']
    have hch_ge2 : 2 ≤ Nat.choose N s := two_le_choose_of_one_le_lt_odd (by omega) (by omega)
    have hkhin := Matrix.rademacher_bool_sum_l2_opNorm_le_ten (hcard_U.symm ▸ hch_ge2)
      (fun i : L ↦ prunedPairRowMatrix D r s B R τ i.1)
    rw [Fintype.card_coe, hcard_U] at hkhin
    have hlog_choose_le : Real.log (Nat.choose N s : ℝ) ≤ (s : ℝ) * Real.log (N : ℝ) := by
      have hch_pos : (0 : ℝ) < (Nat.choose N s : ℝ) := by
        exact_mod_cast (by omega : 0 < Nat.choose N s)
      calc
        Real.log (Nat.choose N s : ℝ) ≤ Real.log ((N : ℝ) ^ s) :=
          Real.log_le_log hch_pos (by exact_mod_cast Nat.choose_le_pow N s)
        _ = (s : ℝ) * Real.log (N : ℝ) := Real.log_pow (N : ℝ) s
    have hsqrt_norm_le :
        Real.sqrt (∑ i : L, ‖prunedPairRowMatrix D r s B R τ i.1‖ ^ 2) ≤
          Real.sqrt (m : ℝ) * B := by
      have hsum_le : (∑ i : L, ‖prunedPairRowMatrix D r s B R τ i.1‖ ^ 2) ≤ (m : ℝ) * B ^ 2 := by
        calc
          (∑ i : L, ‖prunedPairRowMatrix D r s B R τ i.1‖ ^ 2)
            ≤ ∑ _i : L, B ^ 2 :=
              Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (norm_nonneg _)
                  (l2OpNorm_prunedPairRowMatrix_le D r s hB_nn R τ i.1) 2
          _ = (#L : ℝ) * B ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (m : ℝ) * B ^ 2 := by gcongr
      exact (Real.sqrt_le_sqrt hsum_le).trans_eq
        (by rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hB_nn])
    have hkhin_bound :
        ((2 : ℝ) ^ #L)⁻¹ *
            ∑ σ : L → Bool, ‖∑ i : L, εsign σ i • prunedPairRowMatrix D r s B R τ i.1‖ ≤
          10 * Real.sqrt ((s : ℝ) * Real.log (N : ℝ)) * (Real.sqrt (m : ℝ) * B) := by
      refine hkhin.trans ?_
      have hlog_ch_nn : 0 ≤ Real.log (Nat.choose N s : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Nat.choose N s))
      gcongr
    have hchoose_ratio :
        (Nat.choose N s : ℝ) ≤
          A_const * (N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) *
            (Nat.choose (N - 4 * r) (s - 2 * r) : ℝ) :=
      odd_choose_ratio hN_pos h4rs (by omega) (by omega) hs_half_rpow
    let K : ℝ := (Nat.choose (N - 4 * r) (s - 2 * r) : ℝ)
    have hK_pos : 0 < K := Nat.cast_pos.mpr (Nat.choose_pos hsr_sub)
    have herr_absorb :
        (m : ℝ) * (2 * C'_tail * (m : ℝ) / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ)) ≤
          (c₁ / 8) * (Nat.choose (2 * r) r : ℝ) ^ 2 * K * (m : ℝ) ^ 2 * (N : ℝ) := by
      have hNrpow_le : (N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) ≤ (N : ℝ) ^ 2 := by
        have hexp_le : 2 - 2 / ((2 * r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) :=
          sub_le_self _ (by positivity)
        calc
          (N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ))
            ≤ (N : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1_real hexp_le
          _ = (N : ℝ) ^ 2 := Real.rpow_two (N : ℝ)
      have h2C_le : 2 * A_const * C'_tail * (N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) /
          (N : ℝ) ^ 3 ≤ (c₁ / 8) * (N : ℝ) := by
        have hstep1 : 2 * A_const * C'_tail * (N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) /
            (N : ℝ) ^ 3 ≤ 2 * A_const * C'_tail / (N : ℝ) := by
          have h1 : 2 * A_const * C'_tail * (N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) ≤
              2 * A_const * C'_tail * (N : ℝ) ^ 2 := by gcongr
          have h2 := div_le_div_of_nonneg_right h1 (pow_pos hN_pos 3).le
          refine h2.trans_eq ?_
          field_simp [hN_pos.ne']
        have hstep2 : 2 * A_const * C'_tail / (N : ℝ) ≤ c₁ / 8 := by
          rw [div_le_iff₀ hN_pos]
          have h1 : 16 * A_const * C'_tail ≤ (N : ℝ) * c₁ := (div_le_iff₀ hc₁).mp hN_tail
          linarith
        have hstep3 : c₁ / 8 ≤ (c₁ / 8) * (N : ℝ) :=
          le_mul_of_one_le_right (by positivity) hN1_real
        exact hstep1.trans (hstep2.trans hstep3)
      have h1_ch : (1 : ℝ) ≤ (Nat.choose (2 * r) r : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (Nat.choose (2 * r) r : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega : r ≤ 2 * r)
        exact one_le_pow₀ h1
      calc
        (m : ℝ) * (2 * C'_tail * (m : ℝ) / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ))
          ≤ (m : ℝ) * (2 * C'_tail * (m : ℝ) / (N : ℝ) ^ 3 *
              (A_const * (N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) * K)) := by gcongr
        _ = (2 * A_const * C'_tail * (N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) /
              (N : ℝ) ^ 3) * (K * (m : ℝ) ^ 2) := by ring
        _ ≤ ((c₁ / 8) * (N : ℝ)) * (K * (m : ℝ) ^ 2) := by gcongr
        _ = ((c₁ / 8) * 1) * (K * (m : ℝ) ^ 2 * (N : ℝ)) := by ring
        _ ≤ ((c₁ / 8) * (Nat.choose (2 * r) r : ℝ) ^ 2) * (K * (m : ℝ) ^ 2 * (N : ℝ)) := by
            gcongr
        _ = (c₁ / 8) * (Nat.choose (2 * r) r : ℝ) ^ 2 * K * (m : ℝ) ^ 2 * (N : ℝ) := by ring
    have hlower_rw :
        (c₁ / 4) * (Nat.choose (2 * r) r : ℝ) ^ 2 * K * (m : ℝ) ^ 2 * (N : ℝ) ≤
          ((2 : ℝ) ^ #L)⁻¹ * ∑ σ : L → Bool,
            Matrix.inftyToOneNorm (∑ i : L, εsign σ i • pairRowMatrix D r s R τ i.1) := by
      simpa only [εsign, pairRowMatrix_def] using hlower
    have hN_pow_div : (N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) /
        (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) = (N : ℝ) := by
      rw [← Real.rpow_sub hN_pos]
      have : (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) - (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) = 1 := by ring
      rw [this, Real.rpow_one]
    have hcomb :
        (c₁ / 4) * (Nat.choose (2 * r) r : ℝ) ^ 2 * K * (m : ℝ) ^ 2 * (N : ℝ) ≤
          (10 * A_const * C_odd * Real.sqrt ((s : ℝ) * Real.log (N : ℝ)) *
              (Real.log (N : ℝ)) ^ (2 * r + 1)) * (Real.sqrt (m : ℝ) * (m : ℝ)) * K * (N : ℝ) +
            (c₁ / 8) * (Nat.choose (2 * r) r : ℝ) ^ 2 * K * (m : ℝ) ^ 2 * (N : ℝ) := by
      refine hlower_rw.trans (havg_split.trans (add_le_add ?_ herr_absorb))
      calc
        (Nat.choose N s : ℝ) * (((2 : ℝ) ^ #L)⁻¹ *
            ∑ σ : L → Bool, ‖∑ i : L, εsign σ i • prunedPairRowMatrix D r s B R τ i.1‖)
          ≤ (Nat.choose N s : ℝ) *
              (10 * Real.sqrt ((s : ℝ) * Real.log (N : ℝ)) * (Real.sqrt (m : ℝ) * B)) := by gcongr
        _ ≤ (A_const * (N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) * K) *
              (10 * Real.sqrt ((s : ℝ) * Real.log (N : ℝ)) * (Real.sqrt (m : ℝ) * B)) := by gcongr
        _ = (10 * A_const * C_odd * Real.sqrt ((s : ℝ) * Real.log (N : ℝ)) *
              (Real.log (N : ℝ)) ^ (2 * r + 1)) * (Real.sqrt (m : ℝ) * (m : ℝ)) * K *
              ((N : ℝ) ^ (2 - 2 / ((2 * r + 1 : ℕ) : ℝ)) /
                (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) := by
            dsimp only [B]; ring
        _ = _ := by rw [hN_pow_div]
    have hhalf_sub :
        denom * K * (m : ℝ) ^ 2 * (N : ℝ) ≤
          (10 * A_const * C_odd * Real.sqrt ((s : ℝ) * Real.log (N : ℝ)) *
            (Real.log (N : ℝ)) ^ (2 * r + 1)) * (Real.sqrt (m : ℝ) * (m : ℝ)) * K * (N : ℝ) := by
      have h1 : denom * K * (m : ℝ) ^ 2 * (N : ℝ) =
          (c₁ / 4) * (Nat.choose (2 * r) r : ℝ) ^ 2 * K * (m : ℝ) ^ 2 * (N : ℝ) -
            (c₁ / 8) * (Nat.choose (2 * r) r : ℝ) ^ 2 * K * (m : ℝ) ^ 2 * (N : ℝ) := by
        dsimp only [denom]; ring
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_div : (m : ℝ) ≤ (10 * A_const * C_odd / denom) ^ 2 *
        ((s : ℝ) * (Real.log (N : ℝ)) ^ (2 * (2 * r + 1) + 1)) :=
      odd_algebraic_finish hdenom_pos hK_pos hN_pos hm_pos (Nat.cast_nonneg s)
        hlogN_pos.le hhalf_sub
    calc
      (m : ℝ) ≤ (10 * A_const * C_odd / denom) ^ 2 *
            ((s : ℝ) * (Real.log (N : ℝ)) ^ (2 * (2 * r + 1) + 1)) := hm_div
      _ ≤ C * ((s : ℝ) * (Real.log (N : ℝ)) ^ (2 * (2 * r + 1) + 1)) := by
          gcongr; exact le_max_right _ _
      _ ≤ C * ((N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) *
            (Real.log (N : ℝ)) ^ (2 * (2 * r + 1) + 1)) := by gcongr
      _ = C * (Real.log (N : ℝ)) ^ (2 * (2 * r + 1) + 1) *
            (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) := by ring
  · have hm_lt : (m : ℝ) < (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) := lt_of_not_ge hm_big
    have hlog_pow_ge1 : 1 ≤ (Real.log (N : ℝ)) ^ (2 * (2 * r + 1) + 1) :=
      one_le_pow₀ hlogN_ge1
    have h1_le_C : (1 : ℝ) ≤ C := le_max_left _ _
    have hNrpow_nn : 0 ≤ (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) :=
      Real.rpow_nonneg hN_pos.le _
    calc
      (m : ℝ) ≤ (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) := hm_lt.le
      _ = 1 * 1 * (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) := by ring
      _ ≤ C * (Real.log (N : ℝ)) ^ (2 * (2 * r + 1) + 1) *
            (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) := by gcongr

/-- **Odd-length threshold bound from `xorForm`**: for `r ≥ 1` (`k = 2 * r + 1`) and `c₀ > 0`,
there exist `C > 0` and `N₀ ≥ 8` such that in any finite abelian group `G` of order `N ≥ N₀`
coprime to `(2 * r)!`, any `1 ≤ m ≤ N` satisfying the `xorForm (2 * r + 1)` discrepancy lower bound
`c₀` satisfies `m ≤ C * (log N)^(2*k + 1) * N^(1 - 2 / k)`. -/
theorem odd_card_bound_of_xorForm (r : ℕ) (hr : 1 ≤ r) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C > 0, ∃ N₀ : ℕ, 8 ≤ N₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G],
        N₀ ≤ Fintype.card G →
        Nat.Coprime (Fintype.card G) (2 * r).factorial →
        ∀ {m : ℕ}, 1 ≤ m → m ≤ Fintype.card G →
        c₀ ≤ ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ *
          ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
            (Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
              (fun Z ↦ |xorForm (2 * r + 1) D σ Z|) →
        (m : ℝ) ≤ C * (Real.log (Fintype.card G : ℝ)) ^ (2 * (2 * r + 1) + 1) *
          (Fintype.card G : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) := by
  obtain ⟨C₁, hC₁, N₀, hN₀8, hCS⟩ :=
    odd_card_bound_of_cauchy_schwarz r hr (c₀ ^ 2 / 8) (by positivity)
  let C : ℝ := max C₁ (2 / c₀ ^ 2)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C, hC_pos, N₀, hN₀8, ?_⟩
  intro G _ _ _ hN₀ hcop m hm1 hmN hxor
  let N : ℕ := Fintype.card G
  have hN8 : 8 ≤ N := hN₀8.trans hN₀
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_eight_le hN8
  have hlog_pow_ge1 : 1 ≤ (Real.log (N : ℝ)) ^ (2 * (2 * r + 1) + 1) := one_le_pow₀ hlog_ge1
  by_cases hm_cs : 2 / c₀ ^ 2 ≤ (m : ℝ)
  · obtain ⟨L, R, hdisj, _, hbip⟩ :=
      cauchy_schwarz_trick (by omega : 1 ≤ 2 * r + 1) hc₀ hm_cs hxor
    have hbip' :
        c₀ ^ 2 / 8 * (m : ℝ) ^ 2 * (N : ℝ) ≤
          ((N : ℝ) ^ m * (2 : ℝ) ^ #L * (2 : ℝ) ^ #R)⁻¹ *
            ∑ D : Fin m → G, ∑ σ : L → Bool, ∑ τ : R → Bool,
              (Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
                (fun Z ↦ ∑ i : L, ∑ j : R, ∑ x : G,
                  (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) *
                    ∏ ℓ ∈ Finset.Icc 1 (2 * r),
                      signZ Z (x + ℓ • D i.1) * signZ Z (x + ℓ • D j.1)) := by
      dsimp only [N]
      rw [show c₀ ^ 2 / 8 * (m : ℝ) ^ 2 * (Fintype.card G : ℝ) =
        c₀ ^ 2 * (m : ℝ) ^ 2 * (Fintype.card G : ℝ) / 8 by ring]
      simpa only [show (2 * r + 1) - 1 = 2 * r by omega] using hbip
    have hm_le := hCS hN₀ hcop hm1 hmN hdisj hbip'
    exact hm_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (zero_le_one.trans hlog_ge1) _))
      (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  · have hm_lt : (m : ℝ) < 2 / c₀ ^ 2 := lt_of_not_ge hm_cs
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hexp_nn : (0 : ℝ) ≤ 1 - 2 / ((2 * r + 1 : ℕ) : ℝ) := by
      have h3le : (3 : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * r + 1)
      have hdiv : 2 / ((2 * r + 1 : ℕ) : ℝ) ≤ 2 / 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3le
      linarith
    have hNrpow_ge1 : 1 ≤ (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) :=
      Real.one_le_rpow hN1 hexp_nn
    have h2c_nn : 0 ≤ 2 / c₀ ^ 2 := by positivity
    calc
      (m : ℝ) ≤ 2 / c₀ ^ 2 := hm_lt.le
      _ = (2 / c₀ ^ 2) * 1 * 1 := by ring
      _ ≤ C * (Real.log (N : ℝ)) ^ (2 * (2 * r + 1) + 1) *
            (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) := by
          refine mul_le_mul (mul_le_mul (le_max_right _ _) hlog_pow_ge1 zero_le_one
            (le_trans h2c_nn (le_max_right _ _))) hNrpow_ge1 zero_le_one (by positivity)

end Papers.arxiv_2304_03234
