module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabia Hameed, Sidra Nosheen, "Relationship
   between the 2n-points binary and (3n-1)-points quaternary approximating subdivision schemes",
   arXiv:2305.07115 (v1), https://arxiv.org/abs/2305.07115. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07115.ApplicationsOdd
public import Papers.arxiv_2305_07115.HolderTools

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hölder Regularity of the Odd-`n` Binary and Quaternary Subdivision Pairs

This module establishes exact binary-to-quaternary Hölder regularity invariance and sharp lower
and upper bounds (for both the standard Dyn–Levin transition family `holderRegularity` and the
extended transition family `paperHolderRegularity`) for the three nontrivial odd-`n` approximating
subdivision pairs:
1. the 6-point binary / 8-point relaxed quaternary pair (`p = 7`, `t = 4`, residual `e6`),
2. the 10-point signed binary / 14-point relaxed quaternary pair (`p = 11`, `t = 8`, residual
   `e10Signed`),
3. the 10-point positive binary / 14-point relaxed quaternary pair (`p = 11`, `t = 8`, residual
   `e10Pos`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

Section 4 of Rabia Hameed and Sidra Nosheen, *Relationship Between the $2n$-points Binary and
$(3n-1)$-points Quaternary Approximating Subdivision Schemes*, `arXiv:2305.07115v1`:
- Theorem 4.2 (6-point binary / 8-point relaxed quaternary): `norm_transitionMatrix_e6_le`,
  `perronRoot_transitionMatrix_e6_zero_ge`, `holderRegularity_quaternary8_eq_binary6`,
  `holderRegularity_binary6_bounds`, `holderRegularity_quaternary8_bounds`,
  `paperHolderRegularity_binary6_bounds`, `paperHolderRegularity_quaternary8_bounds`,
  `thm4_2_paper_claims_disproved`.
- Theorem 4.4 (10-point signed binary / 14-point relaxed quaternary):
  `perronRoot_transitionMatrix_e10Signed_zero_ge`,
  `perronRoot_transitionMatrix_e10Signed_four_ge`,
  `holderRegularity_quaternary14Signed_eq_binary10Signed`,
  `norm_transitionMatrix_e10Signed_prod2_dynLevin_le`,
  `norm_transitionMatrix_e10Signed_prod2_paper_le`,
  `holderRegularity_binary10Signed_bounds`, `holderRegularity_quaternary14Signed_bounds`,
  `paperHolderRegularity_binary10Signed_bounds`,
  `paperHolderRegularity_quaternary14Signed_bounds`,
  `paperHolderRegularity_binary10Signed_lt_quaternary14Signed`, `thm4_4_paper_claims_disproved`.
- Theorem 4.5 (10-point positive binary / 14-point relaxed quaternary):
  `norm_transitionMatrix_e10Pos_le`, `perronRoot_transitionMatrix_e10Pos_zero_ge`,
  `holderRegularity_quaternary14Pos_eq_binary10Pos`,
  `holderRegularity_binary10Pos_bounds`, `holderRegularity_quaternary14Pos_bounds`,
  `paperHolderRegularity_binary10Pos_bounds`, `paperHolderRegularity_quaternary14Pos_bounds`,
  `thm4_5_paper_claims_disproved`.

## Formalization Notes

- Section 4, Theorems 4.2, 4.4, and 4.5 (`arXiv:2305.07115v1`): the reported numerical Hölder
  regularity values for all three pairs (`6.383689358` / `6.378805452`,
  `3.768111637` / `4.571743466`, and `10.67905327` / `10.65483615`) are strictly smaller than
  the true regularities under both the standard Dyn–Levin definition `holderRegularity` and the
  extended-family definition `paperHolderRegularity` (`thm4_2_paper_claims_disproved`,
  `thm4_4_paper_claims_disproved`, `thm4_5_paper_claims_disproved`). Moreover, under the standard
  Dyn–Levin definition the binary and quaternary regularities are equal in every case.
-/

public section

namespace Papers.arxiv_2305_07115

open scoped Matrix NNReal Matrix.Norms.Operator

/-! ### 1. Shared Integer-Scaled Matrix, Bareiss Determinant, and Quaternary Helpers -/

section PrivateHelpers

private def transitionMatrixZ (s : ℕ) {t : ℕ} (eZ : Fin (t + 1) → ℤ) (q : ℕ) :
    Matrix (Fin t) (Fin t) ℤ :=
  Matrix.of fun i j : Fin t ↦
    let idx : ℤ := (t : ℤ) + (i.1 + 1 : ℤ) - (s : ℤ) * (j.1 + 1 : ℤ) + (q : ℤ)
    if h : 0 ≤ idx ∧ idx ≤ t then eZ ⟨idx.toNat, by omega⟩ else 0

private lemma transitionMatrix_eq_div_int (s : ℕ) {t : ℕ} {e : Fin (t + 1) → ℝ}
    {eZ : Fin (t + 1) → ℤ} {D : ℤ} (he : ∀ k, e k = (eZ k : ℝ) / (D : ℝ))
    (q : ℕ) (i j : Fin t) :
    transitionMatrix s e q i j = (transitionMatrixZ s eZ q i j : ℝ) / (D : ℝ) := by
  simp only [transitionMatrix_apply, transitionMatrixZ, Matrix.of_apply]
  split_ifs with h
  · exact he _
  · simp

private lemma norm_transitionMatrix_le_of_int {s t : ℕ} {e : Fin (t + 1) → ℝ}
    {eZ : Fin (t + 1) → ℤ} {D a b : ℤ} (hD : 0 < D) (ha : 0 ≤ a) (hb : 0 < b)
    (he : ∀ k, e k = (eZ k : ℝ) / (D : ℝ)) (q : ℕ)
    (hrow : ∀ i : Fin t, (∑ j : Fin t, |transitionMatrixZ s eZ q i j|) * b ≤ a * D) :
    ‖transitionMatrix s e q‖ ≤ (a : ℝ) / (b : ℝ) := by
  have hD' : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
  have hb' : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  refine linfty_opNorm_le_of_rowSum_le (div_nonneg (by exact_mod_cast ha) hb'.le) fun i ↦ ?_
  have hsum : (∑ j : Fin t, |transitionMatrix s e q i j|) =
      ((∑ j : Fin t, |transitionMatrixZ s eZ q i j| : ℤ) : ℝ) / (D : ℝ) := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [transitionMatrix_eq_div_int s he q i j, abs_div, abs_of_pos hD', Int.cast_abs]
  rw [hsum, div_le_div_iff₀ hD' hb']
  exact_mod_cast hrow i

private lemma norm_transitionMatrix_mul_le_of_int {s t : ℕ} {e : Fin (t + 1) → ℝ}
    {eZ : Fin (t + 1) → ℤ} {D M : ℤ} (hD : 0 < D) (hM : 0 ≤ M)
    (he : ∀ k, e k = (eZ k : ℝ) / (D : ℝ)) (q₁ q₂ : ℕ)
    (hrow : ∀ i : Fin t,
      (∑ j : Fin t, |(transitionMatrixZ s eZ q₁ * transitionMatrixZ s eZ q₂) i j|) ≤
        M * (D * D)) :
    ‖transitionMatrix s e q₁ * transitionMatrix s e q₂‖ ≤ (M : ℝ) := by
  have hD' : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
  have hDD' : (0 : ℝ) < (D : ℝ) * (D : ℝ) := mul_pos hD' hD'
  refine linfty_opNorm_le_of_rowSum_le (by exact_mod_cast hM) fun i ↦ ?_
  have hentry (j : Fin t) :
      (transitionMatrix s e q₁ * transitionMatrix s e q₂) i j =
        (((transitionMatrixZ s eZ q₁ * transitionMatrixZ s eZ q₂) i j : ℤ) : ℝ) /
          ((D : ℝ) * (D : ℝ)) := by
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [transitionMatrix_eq_div_int s he q₁ i k, transitionMatrix_eq_div_int s he q₂ k j,
      div_mul_div_comm]
  have hsum : (∑ j : Fin t, |(transitionMatrix s e q₁ * transitionMatrix s e q₂) i j|) =
      ((∑ j : Fin t, |(transitionMatrixZ s eZ q₁ * transitionMatrixZ s eZ q₂) i j| : ℤ) : ℝ) /
        ((D : ℝ) * (D : ℝ)) := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hentry j, abs_div, abs_of_pos hDD', Int.cast_abs]
  rw [hsum, div_le_iff₀ hDD']
  exact_mod_cast hrow i

private lemma collatz_wielandt_of_int {s t : ℕ} [NeZero t] {e : Fin (t + 1) → ℝ}
    {eZ : Fin (t + 1) → ℤ} {D a b : ℤ} (hD : 0 < D) (ha : 0 ≤ a) (hb : 0 < b)
    (he_nn : ∀ k, 0 ≤ e k) (he : ∀ k, e k = (eZ k : ℝ) / (D : ℝ)) (q : ℕ)
    (uZ : Fin t → ℤ) (hu : ∀ i, 0 < uZ i)
    (hrow : ∀ i : Fin t,
      a * D * uZ i ≤ b * ∑ j : Fin t, transitionMatrixZ s eZ q i j * uZ j) :
    (a : ℝ) / (b : ℝ) ≤ Matrix.perronRoot (transitionMatrix s e q) := by
  have hD' : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
  have hb' : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  refine collatz_wielandt_le_perronRoot (transitionMatrix_nonneg s he_nn q)
    (fun i ↦ Int.cast_pos.mpr (hu i)) (div_nonneg (by exact_mod_cast ha) hb'.le) fun i ↦ ?_
  have hsum : (∑ j : Fin t, transitionMatrix s e q i j * (uZ j : ℝ)) =
      ((∑ j : Fin t, transitionMatrixZ s eZ q i j * uZ j : ℤ) : ℝ) / (D : ℝ) := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [transitionMatrix_eq_div_int s he q i j, Int.cast_mul, div_mul_eq_mul_div]
  rw [hsum, div_mul_eq_mul_div, div_le_div_iff₀ hb' hD']
  have hcast : ((a * D * uZ i : ℤ) : ℝ) ≤
      ((b * ∑ j : Fin t, transitionMatrixZ s eZ q i j * uZ j : ℤ) : ℝ) := by
    exact_mod_cast hrow i
  simp only [Int.cast_mul] at hcast
  linarith

private def listGetZ (rows : List (List ℤ)) (i j : ℕ) : ℤ := (rows.getD i []).getD j 0

private def bareissStepZ (k : ℕ) (prev : ℤ) (P U : List (List ℤ)) :
    ℤ × List (List ℤ) × List (List ℤ) :=
  let piv := listGetZ U k k
  let upd (M : List (List ℤ)) (rk : List ℤ) : List (List ℤ) :=
    M.zipIdx.map fun ⟨row, i⟩ ↦
      if k < i then
        let uik := listGetZ U i k
        (row.zip rk).map fun ⟨a, b⟩ ↦ (piv * a - uik * b) / prev
      else row
  (piv, upd P (P.getD k []), upd U (U.getD k []))

private def bareissLoopZ (n : ℕ) :
    ℕ → ℤ → List (List ℤ) → List (List ℤ) → List (List ℤ) × List (List ℤ)
  | 0, _, P, U => (P, U)
  | m + 1, prev, P, U =>
    let ⟨piv, P', U'⟩ := bareissStepZ (n - 1 - m) prev P U
    bareissLoopZ n m piv P' U'

private def idListZ (n : ℕ) : List (List ℤ) :=
  (List.range n).map fun i ↦ (List.range n).map fun j ↦ if i = j then 1 else 0

private def matToListZ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : List (List ℤ) :=
  (List.finRange n).map fun i ↦ (List.finRange n).map fun j ↦ M i j

private def listToMatZ (n : ℕ) (rows : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ listGetZ rows i.1 j.1

private def checkTriZ (n : ℕ) (isUpper : Bool) (rows : List (List ℤ)) : Bool :=
  (List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦
    !(if isUpper then j.1 < i.1 else i.1 < j.1) || (listGetZ rows i.1 j.1 == 0)

private def checkMulEqZ {n : ℕ} (PList : List (List ℤ)) (M : Matrix (Fin n) (Fin n) ℤ)
    (UList : List (List ℤ)) : Bool :=
  (List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦
    ((List.finRange n).foldl (fun acc r ↦ acc + listGetZ PList i.1 r.1 * M r j) 0 ==
      listGetZ UList i.1 j.1)

private def diagProdListZ (n : ℕ) (rows : List (List ℤ)) : ℤ :=
  (List.finRange n).foldl (fun acc i ↦ acc * listGetZ rows i.1 i.1) 1

private def checkDetSignZ {n : ℕ} (wantPos : Bool) (M : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  match bareissLoopZ n n 1 (idListZ n) (matToListZ M) with
  | (PList, UList) =>
    checkTriZ n false PList && checkTriZ n true UList && checkMulEqZ PList M UList &&
      let prod := diagProdListZ n PList * diagProdListZ n UList
      if wantPos then decide (0 < prod) else decide (prod < 0)

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with | nil => simp | cons a l ih => simp [ih, add_assoc]

private lemma foldl_mul_eq_prod {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x ↦ acc * f x) init = init * (l.map f).prod := by
  induction l generalizing init with | nil => simp | cons a l ih => simp [ih, mul_assoc]

private lemma det_sign_of_checkDetSignZ {n : ℕ} {wantPos : Bool}
    {M : Matrix (Fin n) (Fin n) ℤ} (h : checkDetSignZ wantPos M = true) :
    if wantPos then 0 < M.det else M.det < 0 := by
  dsimp only [checkDetSignZ] at h
  rcases hloop : bareissLoopZ n n 1 (idListZ n) (matToListZ M) with ⟨PList, UList⟩
  rw [hloop] at h; simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hlow, hupp⟩, hmul⟩, hsign⟩
  let P : Matrix (Fin n) (Fin n) ℤ := listToMatZ n PList
  let U : Matrix (Fin n) (Fin n) ℤ := listToMatZ n UList
  have hP_low : P.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hlow i (List.mem_finRange i)) j
      (List.mem_finRange j)
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_iff_eq] at h1
    exact h1.resolve_left (not_not.mpr hij)
  have hU_upp : U.BlockTriangular id := by
    intro i j hij
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hupp i (List.mem_finRange i)) j
      (List.mem_finRange j)
    simp only [↓reduceIte, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      beq_iff_eq] at h1
    exact h1.resolve_left (not_not.mpr hij)
  have hPM : P * M = U := by
    ext i j
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hmul i (List.mem_finRange i)) j
      (List.mem_finRange j)
    rw [beq_iff_eq, foldl_add_eq_sum, zero_add] at h1
    simpa [Fin.sum_univ_def, P, U, listToMatZ, Matrix.mul_apply] using h1
  have hdet_eq : (∏ i : Fin n, P i i) * M.det = ∏ i : Fin n, U i i := by
    have hdm : P.det * M.det = U.det := by rw [← Matrix.det_mul, hPM]
    rwa [Matrix.det_of_isLowerTriangular P hP_low, Matrix.det_of_isUpperTriangular hU_upp] at hdm
  have hPprod : diagProdListZ n PList = ∏ i : Fin n, P i i := by
    rw [diagProdListZ, foldl_mul_eq_prod, one_mul]
    simpa [P, listToMatZ] using (Fin.prod_univ_def _).symm
  have hUprod : diagProdListZ n UList = ∏ i : Fin n, U i i := by
    rw [diagProdListZ, foldl_mul_eq_prod, one_mul]
    simpa [U, listToMatZ] using (Fin.prod_univ_def _).symm
  rw [hPprod, hUprod] at hsign
  have hsq : (∏ i : Fin n, P i i) ^ 2 * M.det = (∏ i : Fin n, P i i) * ∏ i : Fin n, U i i := by
    rw [sq, mul_assoc, hdet_eq]
  cases wantPos <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsign ⊢ <;>
    nlinarith [sq_nonneg (∏ i : Fin n, P i i)]

private lemma le_perronRoot_of_int_bareiss {t : ℕ} {e : Fin (t + 1) → ℝ}
    {eZ : Fin (t + 1) → ℤ} {D num₁ den₁ num₂ den₂ : ℤ} (hD : 0 < D)
    (hnum₁ : 0 ≤ num₁) (hden₁ : 0 < den₁) (hden₂ : 0 < den₂)
    (hle : num₁ * den₂ ≤ num₂ * den₁)
    (he : ∀ k, e k = (eZ k : ℝ) / (D : ℝ)) (q : ℕ)
    (hneg : checkDetSignZ false
      ((num₁ * D) • (1 : Matrix (Fin t) (Fin t) ℤ) - den₁ • transitionMatrixZ 2 eZ q) = true)
    (hpos : checkDetSignZ true
      ((num₂ * D) • (1 : Matrix (Fin t) (Fin t) ℤ) - den₂ • transitionMatrixZ 2 eZ q) = true) :
    (num₁ : ℝ) / (den₁ : ℝ) ≤ Matrix.perronRoot (transitionMatrix 2 e q) := by
  have hD' : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
  have hden₁' : (0 : ℝ) < (den₁ : ℝ) := Int.cast_pos.mpr hden₁
  have hden₂' : (0 : ℝ) < (den₂ : ℝ) := Int.cast_pos.mpr hden₂
  have hdet_scale (num den : ℤ) (hden : (0 : ℝ) < (den : ℝ)) :
      (((num : ℝ) / (den : ℝ)) • (1 : Matrix (Fin t) (Fin t) ℝ) - transitionMatrix 2 e q).det =
        (((den : ℝ) * (D : ℝ))⁻¹) ^ t *
          ((((num * D) • (1 : Matrix (Fin t) (Fin t) ℤ) -
            den • transitionMatrixZ 2 eZ q).det : ℤ) : ℝ) := by
    have hmat :
        ((num : ℝ) / (den : ℝ)) • (1 : Matrix (Fin t) (Fin t) ℝ) - transitionMatrix 2 e q =
          (((den : ℝ) * (D : ℝ))⁻¹) •
            ((Int.castRingHom ℝ).mapMatrix
              ((num * D) • (1 : Matrix (Fin t) (Fin t) ℤ) -
                den • transitionMatrixZ 2 eZ q)) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        Int.coe_castRingHom, smul_eq_mul, transitionMatrix_eq_div_int 2 he q i j]
      by_cases hij : i = j
      · subst hij; simp only [Matrix.one_apply_eq, mul_one, Int.cast_sub, Int.cast_mul]
        field_simp [hden.ne', hD'.ne']
      · simp only [Matrix.one_apply_ne hij, mul_zero, zero_sub, Int.cast_neg, Int.cast_mul]
        field_simp [hden.ne', hD'.ne']
    rw [hmat, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det (Int.castRingHom ℝ)]; rfl
  refine le_perronRoot_of_det_neg_pos (lam₂ := (num₂ : ℝ) / (den₂ : ℝ))
    (div_nonneg (by exact_mod_cast hnum₁) hden₁'.le)
    ((div_le_div_iff₀ hden₁' hden₂').mpr (by exact_mod_cast hle)) ?_ ?_
  · rw [hdet_scale num₁ den₁ hden₁']
    exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr (mul_pos hden₁' hD')) t)
      (by exact_mod_cast det_sign_of_checkDetSignZ hneg)
  · rw [hdet_scale num₂ den₂ hden₂']
    exact mul_pos (pow_pos (inv_pos.mpr (mul_pos hden₂' hD')) t)
      (by exact_mod_cast det_sign_of_checkDetSignZ hpos)

private lemma paperHolderRegularity_four_gt_of_prod2_opNorm_pow_lt {p t a b : ℕ}
    (ht : 0 < t) (hb : 0 < b) {e : Fin (t + 1) → ℝ} {r₀ M₂ : ℝ} (hM₂ : 0 < M₂)
    (hprod : ∀ q₁ q₂ : Fin 2, ‖transitionMatrix 2 e q₁.1 * transitionMatrix 2 e q₂.1‖ ≤ M₂)
    (hpow : M₂ ^ b < (4 : ℝ) ^ a) (hgap : (a : ℝ) / (b : ℝ) ≤ (p : ℝ) - r₀)
    (hpos : 0 < Matrix.jointSpectralRadius (dynLevinFamily 2 e)) :
    r₀ < paperHolderRegularity 4 p (polyMulSq e) := by
  have hjsr_le : Matrix.jointSpectralRadius (paperTransitionFamily 4 (polyMulSq e)) ≤ M₂ :=
    (jointSpectralRadius_paperTransition_four_le_max_prod2 ht e).trans
      (Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ hprod p.1 p.2)
  have hjsr_pos : 0 < Matrix.jointSpectralRadius (paperTransitionFamily 4 (polyMulSq e)) := by
    have h4 : (Matrix.jointSpectralRadius (dynLevinFamily 2 e)) ^ 2 ≤
        Matrix.jointSpectralRadius (dynLevinFamily 4 (polyMulSq e)) := by
      rw [jointSpectralRadius_dynLevin_quaternary_eq ht e]; exact le_max_left _ _
    exact lt_of_lt_of_le (pow_pos hpos 2)
      (h4.trans (jointSpectralRadius_dynLevin_le_paperTransition (by omega) _))
  rw [paperHolderRegularity_def]
  have h41 : (1 : ℝ) < (4 : ℝ) := by norm_num
  have hlog_le := Real.logb_le_logb_of_le h41 hjsr_pos hjsr_le
  have hlog_lt := Real.logb_lt_logb h41 (pow_pos hM₂ b) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h41, mul_one] at hlog_lt
  have hM_lt : Real.logb (4 : ℝ) M₂ < (a : ℝ) / (b : ℝ) :=
    (lt_div_iff₀ (Nat.cast_pos.mpr hb)).mpr (by linarith)
  norm_num at hlog_le hM_lt ⊢; linarith

private lemma paperHolderRegularity_four_gt_of_binary_opNorm_pow_lt {p t a b : ℕ}
    (ht : 0 < t) (hb : 0 < b) {e : Fin (t + 1) → ℝ} {r₀ M : ℝ} (hM : 0 < M)
    (hnorm : ∀ q : Fin 2, ‖transitionMatrix 2 e q.1‖ ≤ M)
    (hpow : M ^ b < (2 : ℝ) ^ a) (hgap : (a : ℝ) / (b : ℝ) ≤ (p : ℝ) - r₀)
    (hpos : 0 < Matrix.jointSpectralRadius (dynLevinFamily 2 e)) :
    r₀ < paperHolderRegularity 4 p (polyMulSq e) := by
  refine paperHolderRegularity_four_gt_of_prod2_opNorm_pow_lt ht hb (pow_pos hM 2)
    (fun q₁ q₂ ↦ (norm_mul_le _ _).trans (by
      rw [sq]; exact mul_le_mul (hnorm q₁) (hnorm q₂) (norm_nonneg _) hM.le)) ?_ hgap hpos
  calc (M ^ 2) ^ b = (M ^ b) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ < ((2 : ℝ) ^ a) ^ 2 := pow_lt_pow_left₀ hpow (pow_nonneg hM.le b) (by norm_num)
    _ = (4 : ℝ) ^ a := by rw [← pow_mul, mul_comm a 2, pow_mul]; norm_num

private lemma paperHolderRegularity_four_le_binary {p t : ℕ} (ht : 0 < t)
    {e : Fin (t + 1) → ℝ} (hpos : 0 < Matrix.jointSpectralRadius (dynLevinFamily 2 e))
    (heq : holderRegularity 4 p (polyMulSq e) = holderRegularity 2 p e) :
    paperHolderRegularity 4 p (polyMulSq e) ≤ holderRegularity 2 p e := by
  have hpos4 : 0 < Matrix.jointSpectralRadius (dynLevinFamily 4 (polyMulSq e)) := by
    rw [jointSpectralRadius_dynLevin_quaternary_eq ht e]
    exact lt_of_lt_of_le (pow_pos hpos 2) (le_max_left _ _)
  exact heq ▸ paperHolderRegularity_le_holderRegularity (by omega) (by omega) hpos4

end PrivateHelpers

/-! ### 2. 6-Point Binary and 8-Point Relaxed Quaternary Pair (`p = 7`, `t = 4`) -/

section SixPointHolder

private def e6Z : Fin 5 → ℤ := ![1, 236, 1446, 236, 1]

private lemma e6_eq_int (k : Fin 5) : e6 k = (e6Z k : ℝ) / (960 : ℤ) := by
  fin_cases k <;> norm_num [e6_apply, e6Z]

/-- Every transition matrix `transitionMatrix 2 e6 q` (`q < 5`) has `L^∞` operator norm at most
`181 / 120`. -/
theorem norm_transitionMatrix_e6_le (q : Fin 5) :
    ‖transitionMatrix 2 e6 q.1‖ ≤ 181 / 120 := by
  have hcheck : ∀ r : Fin 5, ∀ i : Fin 4,
      (∑ j : Fin 4, |transitionMatrixZ 2 e6Z r.1 i j|) * 120 ≤ 181 * 960 := by decide
  simpa using norm_transitionMatrix_le_of_int (D := 960) (a := 181) (b := 120)
    (by norm_num) (by norm_num) (by norm_num) e6_eq_int q.1 (hcheck q)

/-- Collatz–Wielandt lower bound on the Perron root of `transitionMatrix 2 e6 0`. -/
theorem perronRoot_transitionMatrix_e6_zero_ge :
    (15049 / 10000 : ℝ) ≤ Matrix.perronRoot (transitionMatrix 2 e6 0) := by
  let u6Z : Fin 4 → ℤ := ![195, 1000, 195, 196]
  have hu : ∀ i : Fin 4, 0 < u6Z i := by decide
  have hrow : ∀ i : Fin 4,
      15049 * 960 * u6Z i ≤ 10000 * ∑ j : Fin 4, transitionMatrixZ 2 e6Z 0 i j * u6Z j := by
    decide
  simpa using collatz_wielandt_of_int (D := 960) (a := 15049) (b := 10000)
    (by norm_num) (by norm_num) (by norm_num) e6_nonneg e6_eq_int 0 u6Z hu hrow

/-- Positivity of the Dyn–Levin joint spectral radius for the 6-point binary residual `e6`. -/
theorem jointSpectralRadius_dynLevin_e6_pos :
    0 < Matrix.jointSpectralRadius (dynLevinFamily 2 e6) := by
  have hρ := perronRoot_transitionMatrix_e6_zero_ge.trans
    (perronRoot_le_jointSpectralRadius_dynLevin 2 e6 ⟨0, by omega⟩)
  linarith

/-- Exact binary-to-quaternary Hölder regularity invariance for the 6-point binary and 8-point
relaxed quaternary schemes (`p = 7`). -/
theorem holderRegularity_quaternary8_eq_binary6 :
    holderRegularity 4 7 (polyMulSq e6) = holderRegularity 2 7 e6 := by
  refine holderRegularity_quaternary_eq_binary (by omega) jointSpectralRadius_dynLevin_e6_pos ?_
  have hρ := perronRoot_transitionMatrix_e6_zero_ge.trans
    (perronRoot_le_jointSpectralRadius_dynLevin 2 e6 ⟨0, by omega⟩)
  have he0 : |e6 0| = 1 / 960 := by norm_num [e6_apply]
  linarith

/-- Sharp lower and upper bounds on the Dyn–Levin Hölder regularity of the 6-point binary
subdivision scheme (`32 / 5 = 6.4 < r < 77 / 12 ≈ 6.4167`). -/
theorem holderRegularity_binary6_bounds :
    (32 / 5 : ℝ) < holderRegularity 2 7 e6 ∧ holderRegularity 2 7 e6 < 77 / 12 := by
  refine ⟨holderRegularity_gt_of_opNorm_pow_lt (a := 3) (b := 5) (M := 181 / 120)
      (by omega) (by omega) (by norm_num)
      (fun q ↦ norm_transitionMatrix_e6_le ⟨q.1, by omega⟩) (by norm_num) (by norm_num)
      jointSpectralRadius_dynLevin_e6_pos,
    holderRegularity_lt_of_perronRoot_pow_gt (a := 7) (b := 12) (L := 15049 / 10000)
      (by omega) (by omega) (by norm_num) ⟨0, by omega⟩
      perronRoot_transitionMatrix_e6_zero_ge (by norm_num) (by norm_num)⟩

/-- Sharp lower and upper bounds on the Dyn–Levin Hölder regularity of the 8-point relaxed
quaternary subdivision scheme. -/
theorem holderRegularity_quaternary8_bounds :
    (32 / 5 : ℝ) < holderRegularity 4 7 (polyMulSq e6) ∧
      holderRegularity 4 7 (polyMulSq e6) < 77 / 12 := by
  rw [holderRegularity_quaternary8_eq_binary6]; exact holderRegularity_binary6_bounds

/-- Sharp lower and upper bounds on the extended-family Hölder regularity of the 6-point binary
subdivision scheme. -/
theorem paperHolderRegularity_binary6_bounds :
    (32 / 5 : ℝ) < paperHolderRegularity 2 7 e6 ∧ paperHolderRegularity 2 7 e6 < 77 / 12 := by
  have hpos : 0 < Matrix.jointSpectralRadius (paperTransitionFamily 2 e6) :=
    lt_of_lt_of_le jointSpectralRadius_dynLevin_e6_pos
      (jointSpectralRadius_dynLevin_le_paperTransition (by omega) e6)
  refine ⟨paperHolderRegularity_gt_of_opNorm_pow_lt (a := 3) (b := 5) (M := 181 / 120)
      (by omega) (by omega) (by norm_num) norm_transitionMatrix_e6_le
      (by norm_num) (by norm_num) hpos,
    lt_of_le_of_lt
      (paperHolderRegularity_le_holderRegularity (by omega) (by omega)
        jointSpectralRadius_dynLevin_e6_pos)
      holderRegularity_binary6_bounds.2⟩

/-- Sharp lower and upper bounds on the extended-family Hölder regularity of the 8-point relaxed
quaternary subdivision scheme. -/
theorem paperHolderRegularity_quaternary8_bounds :
    (32 / 5 : ℝ) < paperHolderRegularity 4 7 (polyMulSq e6) ∧
      paperHolderRegularity 4 7 (polyMulSq e6) < 77 / 12 :=
  ⟨paperHolderRegularity_four_gt_of_binary_opNorm_pow_lt (a := 3) (b := 5) (M := 181 / 120)
      (by omega) (by omega) (by norm_num)
      (fun q ↦ norm_transitionMatrix_e6_le ⟨q.1, by omega⟩) (by norm_num) (by norm_num)
      jointSpectralRadius_dynLevin_e6_pos,
    lt_of_le_of_lt
      (paperHolderRegularity_four_le_binary (by omega) jointSpectralRadius_dynLevin_e6_pos
        holderRegularity_quaternary8_eq_binary6)
      holderRegularity_binary6_bounds.2⟩

/-- Disproof of the numerical Hölder regularities `6.383689358` (6-point binary) and `6.378805452`
(8-point quaternary) under both `holderRegularity` and `paperHolderRegularity`. -/
theorem thm4_2_paper_claims_disproved :
    (6383689358 / 1000000000 : ℝ) < holderRegularity 2 7 e6 ∧
    (6383689358 / 1000000000 : ℝ) < paperHolderRegularity 2 7 e6 ∧
    (6378805452 / 1000000000 : ℝ) < holderRegularity 4 7 (polyMulSq e6) ∧
    (6378805452 / 1000000000 : ℝ) < paperHolderRegularity 4 7 (polyMulSq e6) ∧
    holderRegularity 2 7 e6 ≠ 6383689358 / 1000000000 ∧
    paperHolderRegularity 2 7 e6 ≠ 6383689358 / 1000000000 ∧
    holderRegularity 4 7 (polyMulSq e6) ≠ 6378805452 / 1000000000 ∧
    paperHolderRegularity 4 7 (polyMulSq e6) ≠ 6378805452 / 1000000000 := by
  have hb := holderRegularity_binary6_bounds.1
  have hbp := paperHolderRegularity_binary6_bounds.1
  have hq := holderRegularity_quaternary8_bounds.1
  have hqp := paperHolderRegularity_quaternary8_bounds.1
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

end SixPointHolder

/-! ### 3. 10-Point Signed Binary and 14-Point Relaxed Quaternary Pair (`p = 11`, `t = 8`) -/

section TenPointSignedHolder

private def e10SignedZ : Fin 9 → ℤ :=
  ![12155, -120120, 514228, -1215368, 1650978, -1215368, 514228, -120120, 12155]

private lemma e10Signed_eq_int (k : Fin 9) :
    e10Signed k = (e10SignedZ k : ℝ) / (16384 : ℤ) := by
  fin_cases k <;> norm_num [e10Signed_apply, e10SignedZ]

/-- Lower bound `70 ≤ perronRoot (E_0)` for the signed 10-point binary transition matrix, proved
via intermediate-value determinant sign change between `70` and `71`. -/
theorem perronRoot_transitionMatrix_e10Signed_zero_ge :
    (70 : ℝ) ≤ Matrix.perronRoot (transitionMatrix 2 e10Signed 0) := by
  have hneg : checkDetSignZ false
      ((70 * 16384) • (1 : Matrix (Fin 8) (Fin 8) ℤ) -
        1 • transitionMatrixZ 2 e10SignedZ 0) = true := by decide
  have hpos : checkDetSignZ true
      ((71 * 16384) • (1 : Matrix (Fin 8) (Fin 8) ℤ) -
        1 • transitionMatrixZ 2 e10SignedZ 0) = true := by decide
  simpa using le_perronRoot_of_int_bareiss (D := 16384) (num₁ := 70) (den₁ := 1)
    (num₂ := 71) (den₂ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) e10Signed_eq_int 0 hneg hpos

/-- Lower bound `432 / 5 ≤ perronRoot (E_4)` for the extended signed 10-point binary transition
matrix, proved via determinant sign change between `432 / 5` and `87`. -/
theorem perronRoot_transitionMatrix_e10Signed_four_ge :
    (432 / 5 : ℝ) ≤ Matrix.perronRoot (transitionMatrix 2 e10Signed 4) := by
  have hneg : checkDetSignZ false
      ((432 * 16384) • (1 : Matrix (Fin 8) (Fin 8) ℤ) -
        5 • transitionMatrixZ 2 e10SignedZ 4) = true := by decide
  have hpos : checkDetSignZ true
      ((87 * 16384) • (1 : Matrix (Fin 8) (Fin 8) ℤ) -
        1 • transitionMatrixZ 2 e10SignedZ 4) = true := by decide
  simpa using le_perronRoot_of_int_bareiss (D := 16384) (num₁ := 432) (den₁ := 5)
    (num₂ := 87) (den₂ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) e10Signed_eq_int 4 hneg hpos

/-- Positivity of the Dyn–Levin joint spectral radius for the signed 10-point residual
`e10Signed`. -/
theorem jointSpectralRadius_dynLevin_e10Signed_pos :
    0 < Matrix.jointSpectralRadius (dynLevinFamily 2 e10Signed) := by
  have hρ := perronRoot_transitionMatrix_e10Signed_zero_ge.trans
    (perronRoot_le_jointSpectralRadius_dynLevin 2 e10Signed ⟨0, by omega⟩)
  linarith

/-- Exact binary-to-quaternary Hölder regularity invariance for the signed 10-point binary and
14-point relaxed quaternary schemes (`p = 11`). -/
theorem holderRegularity_quaternary14Signed_eq_binary10Signed :
    holderRegularity 4 11 (polyMulSq e10Signed) = holderRegularity 2 11 e10Signed := by
  refine holderRegularity_quaternary_eq_binary (by omega)
    jointSpectralRadius_dynLevin_e10Signed_pos ?_
  have hρ := perronRoot_transitionMatrix_e10Signed_zero_ge.trans
    (perronRoot_le_jointSpectralRadius_dynLevin 2 e10Signed ⟨0, by omega⟩)
  have he0 : |e10Signed 0| = 12155 / 16384 := by norm_num [e10Signed_apply]
  linarith

/-- Uniform `L^∞` operator-norm bound `7241` on all four 2-step binary Dyn–Levin products for
`e10Signed`. -/
theorem norm_transitionMatrix_e10Signed_prod2_dynLevin_le (q₁ q₂ : Fin 2) :
    ‖transitionMatrix 2 e10Signed q₁.1 * transitionMatrix 2 e10Signed q₂.1‖ ≤ 7241 := by
  have hcheck : ∀ r₁ r₂ : Fin 2, ∀ i : Fin 8,
      (∑ j : Fin 8,
        |(transitionMatrixZ 2 e10SignedZ r₁.1 * transitionMatrixZ 2 e10SignedZ r₂.1) i j|) ≤
        7241 * (16384 * 16384) := by decide
  simpa using norm_transitionMatrix_mul_le_of_int (D := 16384) (M := 7241)
    (by norm_num) (by norm_num) e10Signed_eq_int q₁.1 q₂.1 (hcheck q₁ q₂)

/-- Uniform `L^∞` operator-norm bound `11899` on all 81 2-step products in the extended binary
family `{E_0, ..., E_8}` for `e10Signed`. -/
theorem norm_transitionMatrix_e10Signed_prod2_paper_le (q₁ q₂ : Fin 9) :
    ‖transitionMatrix 2 e10Signed q₁.1 * transitionMatrix 2 e10Signed q₂.1‖ ≤ 11899 := by
  have hcheck : ∀ r₁ r₂ : Fin 9, ∀ i : Fin 8,
      (∑ j : Fin 8,
        |(transitionMatrixZ 2 e10SignedZ r₁.1 * transitionMatrixZ 2 e10SignedZ r₂.1) i j|) ≤
        11899 * (16384 * 16384) := by decide
  simpa using norm_transitionMatrix_mul_le_of_int (D := 16384) (M := 11899)
    (by norm_num) (by norm_num) e10Signed_eq_int q₁.1 q₂.1 (hcheck q₁ q₂)

/-- Sharp lower and upper bounds on the Dyn–Levin Hölder regularity of the signed 10-point binary
subdivision scheme (`55 / 12 ≈ 4.5833 < r < 49 / 10 = 4.9`). -/
theorem holderRegularity_binary10Signed_bounds :
    (55 / 12 : ℝ) < holderRegularity 2 11 e10Signed ∧
      holderRegularity 2 11 e10Signed < 49 / 10 := by
  refine ⟨holderRegularity_gt_of_prod2_opNorm_pow_lt (a := 77) (b := 12) (M := 7241)
      (by omega) (by omega) (by norm_num) norm_transitionMatrix_e10Signed_prod2_dynLevin_le
      (by norm_num) (by norm_num) jointSpectralRadius_dynLevin_e10Signed_pos,
    holderRegularity_lt_of_perronRoot_pow_gt (a := 61) (b := 10) (L := 70)
      (by omega) (by omega) (by norm_num) ⟨0, by omega⟩
      perronRoot_transitionMatrix_e10Signed_zero_ge (by norm_num) (by norm_num)⟩

/-- Sharp lower and upper bounds on the Dyn–Levin Hölder regularity of the signed 14-point relaxed
quaternary subdivision scheme. -/
theorem holderRegularity_quaternary14Signed_bounds :
    (55 / 12 : ℝ) < holderRegularity 4 11 (polyMulSq e10Signed) ∧
      holderRegularity 4 11 (polyMulSq e10Signed) < 49 / 10 := by
  rw [holderRegularity_quaternary14Signed_eq_binary10Signed]
  exact holderRegularity_binary10Signed_bounds

/-- Sharp lower and upper bounds on the extended-family Hölder regularity of the signed 10-point
binary subdivision scheme (`21 / 5 = 4.2 < r < 32 / 7 ≈ 4.5714`). -/
theorem paperHolderRegularity_binary10Signed_bounds :
    (21 / 5 : ℝ) < paperHolderRegularity 2 11 e10Signed ∧
      paperHolderRegularity 2 11 e10Signed < 32 / 7 := by
  have hpos : 0 < Matrix.jointSpectralRadius (paperTransitionFamily 2 e10Signed) :=
    lt_of_lt_of_le jointSpectralRadius_dynLevin_e10Signed_pos
      (jointSpectralRadius_dynLevin_le_paperTransition (by omega) e10Signed)
  refine ⟨paperHolderRegularity_gt_of_prod2_opNorm_pow_lt (a := 34) (b := 5) (M := 11899)
      (by omega) (by omega) (by norm_num) norm_transitionMatrix_e10Signed_prod2_paper_le
      (by norm_num) (by norm_num) hpos,
    paperHolderRegularity_lt_of_perronRoot_pow_gt (a := 45) (b := 7) (L := 432 / 5)
      (by omega) (by omega) (by norm_num) ⟨4, by omega⟩
      perronRoot_transitionMatrix_e10Signed_four_ge (by norm_num) (by norm_num)⟩

/-- Sharp lower and upper bounds on the extended-family Hölder regularity of the signed 14-point
relaxed quaternary subdivision scheme (`55 / 12 ≈ 4.5833 < r < 49 / 10 = 4.9`). -/
theorem paperHolderRegularity_quaternary14Signed_bounds :
    (55 / 12 : ℝ) < paperHolderRegularity 4 11 (polyMulSq e10Signed) ∧
      paperHolderRegularity 4 11 (polyMulSq e10Signed) < 49 / 10 :=
  ⟨paperHolderRegularity_four_gt_of_prod2_opNorm_pow_lt (a := 77) (b := 12) (M₂ := 7241)
      (by omega) (by omega) (by norm_num) norm_transitionMatrix_e10Signed_prod2_dynLevin_le
      (by norm_num) (by norm_num) jointSpectralRadius_dynLevin_e10Signed_pos,
    lt_of_le_of_lt
      (paperHolderRegularity_four_le_binary (by omega) jointSpectralRadius_dynLevin_e10Signed_pos
        holderRegularity_quaternary14Signed_eq_binary10Signed)
      holderRegularity_binary10Signed_bounds.2⟩

/-- Under the extended transition family, the signed 10-point binary scheme has strictly smaller
Hölder regularity than its 14-point relaxed quaternary counterpart (showing the extended family
fails binary–quaternary invariance). -/
theorem paperHolderRegularity_binary10Signed_lt_quaternary14Signed :
    paperHolderRegularity 2 11 e10Signed < paperHolderRegularity 4 11 (polyMulSq e10Signed) := by
  have h1 := paperHolderRegularity_binary10Signed_bounds.2
  have h2 := paperHolderRegularity_quaternary14Signed_bounds.1
  linarith

/-- Formal refutation of binary-to-quaternary Hölder regularity invariance under the extended
transition-matrix family `paperTransitionFamily` (`q = 0, ..., t`) of Definition 4.1,
demonstrated on the 10-point signed / 14-point pair. -/
theorem def4_1_paperTransition_invariance_disproved :
    paperHolderRegularity 2 11 e10Signed ≠ paperHolderRegularity 4 11 (polyMulSq e10Signed) :=
  paperHolderRegularity_binary10Signed_lt_quaternary14Signed.ne

/-- Disproof of the numerical Hölder regularities `3.768111637` (signed 10-point binary) and
`4.571743466` (signed 14-point quaternary) under both `holderRegularity` and
`paperHolderRegularity`. -/
theorem thm4_4_paper_claims_disproved :
    (3768111637 / 1000000000 : ℝ) < holderRegularity 2 11 e10Signed ∧
    (3768111637 / 1000000000 : ℝ) < paperHolderRegularity 2 11 e10Signed ∧
    (4571743466 / 1000000000 : ℝ) < holderRegularity 4 11 (polyMulSq e10Signed) ∧
    (4571743466 / 1000000000 : ℝ) < paperHolderRegularity 4 11 (polyMulSq e10Signed) ∧
    paperHolderRegularity 2 11 e10Signed < paperHolderRegularity 4 11 (polyMulSq e10Signed) ∧
    holderRegularity 2 11 e10Signed ≠ 3768111637 / 1000000000 ∧
    paperHolderRegularity 2 11 e10Signed ≠ 3768111637 / 1000000000 ∧
    holderRegularity 4 11 (polyMulSq e10Signed) ≠ 4571743466 / 1000000000 ∧
    paperHolderRegularity 4 11 (polyMulSq e10Signed) ≠ 4571743466 / 1000000000 := by
  have hb := holderRegularity_binary10Signed_bounds.1
  have hbp := paperHolderRegularity_binary10Signed_bounds.1
  have hq := holderRegularity_quaternary14Signed_bounds.1
  have hqp := paperHolderRegularity_quaternary14Signed_bounds.1
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    paperHolderRegularity_binary10Signed_lt_quaternary14Signed,
    by linarith, by linarith, by linarith, by linarith⟩

end TenPointSignedHolder

/-! ### 4. 10-Point Positive Binary and 14-Point Relaxed Quaternary Pair (`p = 11`, `t = 8`) -/

section TenPointPositiveHolder

private def e10PosZ : Fin 9 → ℤ :=
  ![1, 19672, 1736668, 19971304, 49441990, 19971304, 1736668, 19672, 1]

private lemma e10Pos_eq_int (k : Fin 9) :
    e10Pos k = (e10PosZ k : ℝ) / (46448640 : ℤ) := by
  fin_cases k <;> norm_num [e10Pos_apply, e10PosZ]

/-- Every transition matrix `transitionMatrix 2 e10Pos q` (`q < 9`) has `L^∞` operator norm at
most `11393 / 10000`. -/
theorem norm_transitionMatrix_e10Pos_le (q : Fin 9) :
    ‖transitionMatrix 2 e10Pos q.1‖ ≤ 11393 / 10000 := by
  have hcheck : ∀ r : Fin 9, ∀ i : Fin 8,
      (∑ j : Fin 8, |transitionMatrixZ 2 e10PosZ r.1 i j|) * 10000 ≤ 11393 * 46448640 := by
    decide
  simpa using norm_transitionMatrix_le_of_int (D := 46448640) (a := 11393) (b := 10000)
    (by norm_num) (by norm_num) (by norm_num) e10Pos_eq_int q.1 (hcheck q)

/-- Collatz–Wielandt lower bound on the Perron root of `transitionMatrix 2 e10Pos 0`. -/
theorem perronRoot_transitionMatrix_e10Pos_zero_ge :
    (11111 / 10000 : ℝ) ≤ Matrix.perronRoot (transitionMatrix 2 e10Pos 0) := by
  let u10Z : Fin 8 → ℤ := ![500, 661, 632, 1000, 632, 661, 500, 671]
  have hu : ∀ i : Fin 8, 0 < u10Z i := by decide
  have hrow : ∀ i : Fin 8,
      11111 * 46448640 * u10Z i ≤
        10000 * ∑ j : Fin 8, transitionMatrixZ 2 e10PosZ 0 i j * u10Z j := by decide
  simpa using collatz_wielandt_of_int (D := 46448640) (a := 11111) (b := 10000)
    (by norm_num) (by norm_num) (by norm_num) e10Pos_nonneg e10Pos_eq_int 0 u10Z hu hrow

/-- Positivity of the Dyn–Levin joint spectral radius for the positive 10-point residual
`e10Pos`. -/
theorem jointSpectralRadius_dynLevin_e10Pos_pos :
    0 < Matrix.jointSpectralRadius (dynLevinFamily 2 e10Pos) := by
  have hρ := perronRoot_transitionMatrix_e10Pos_zero_ge.trans
    (perronRoot_le_jointSpectralRadius_dynLevin 2 e10Pos ⟨0, by omega⟩)
  linarith

/-- Exact binary-to-quaternary Hölder regularity invariance for the positive 10-point binary and
14-point relaxed quaternary schemes (`p = 11`). -/
theorem holderRegularity_quaternary14Pos_eq_binary10Pos :
    holderRegularity 4 11 (polyMulSq e10Pos) = holderRegularity 2 11 e10Pos := by
  refine holderRegularity_quaternary_eq_binary (by omega)
    jointSpectralRadius_dynLevin_e10Pos_pos ?_
  have hρ := perronRoot_transitionMatrix_e10Pos_zero_ge.trans
    (perronRoot_le_jointSpectralRadius_dynLevin 2 e10Pos ⟨0, by omega⟩)
  have he0 : |e10Pos 0| = 1 / 46448640 := by norm_num [e10Pos_apply]
  linarith

/-- Sharp lower and upper bounds on the Dyn–Levin Hölder regularity of the positive 10-point
binary subdivision scheme (`54 / 5 = 10.8 < r < 76 / 7 ≈ 10.8571`). -/
theorem holderRegularity_binary10Pos_bounds :
    (54 / 5 : ℝ) < holderRegularity 2 11 e10Pos ∧ holderRegularity 2 11 e10Pos < 76 / 7 := by
  refine ⟨holderRegularity_gt_of_opNorm_pow_lt (a := 1) (b := 5) (M := 11393 / 10000)
      (by omega) (by omega) (by norm_num)
      (fun q ↦ norm_transitionMatrix_e10Pos_le ⟨q.1, by omega⟩) (by norm_num) (by norm_num)
      jointSpectralRadius_dynLevin_e10Pos_pos,
    holderRegularity_lt_of_perronRoot_pow_gt (a := 1) (b := 7) (L := 11111 / 10000)
      (by omega) (by omega) (by norm_num) ⟨0, by omega⟩
      perronRoot_transitionMatrix_e10Pos_zero_ge (by norm_num) (by norm_num)⟩

/-- Sharp lower and upper bounds on the Dyn–Levin Hölder regularity of the positive 14-point
relaxed quaternary subdivision scheme. -/
theorem holderRegularity_quaternary14Pos_bounds :
    (54 / 5 : ℝ) < holderRegularity 4 11 (polyMulSq e10Pos) ∧
      holderRegularity 4 11 (polyMulSq e10Pos) < 76 / 7 := by
  rw [holderRegularity_quaternary14Pos_eq_binary10Pos]; exact holderRegularity_binary10Pos_bounds

/-- Sharp lower and upper bounds on the extended-family Hölder regularity of the positive 10-point
binary subdivision scheme. -/
theorem paperHolderRegularity_binary10Pos_bounds :
    (54 / 5 : ℝ) < paperHolderRegularity 2 11 e10Pos ∧
      paperHolderRegularity 2 11 e10Pos < 76 / 7 := by
  have hpos : 0 < Matrix.jointSpectralRadius (paperTransitionFamily 2 e10Pos) :=
    lt_of_lt_of_le jointSpectralRadius_dynLevin_e10Pos_pos
      (jointSpectralRadius_dynLevin_le_paperTransition (by omega) e10Pos)
  refine ⟨paperHolderRegularity_gt_of_opNorm_pow_lt (a := 1) (b := 5) (M := 11393 / 10000)
      (by omega) (by omega) (by norm_num) norm_transitionMatrix_e10Pos_le
      (by norm_num) (by norm_num) hpos,
    lt_of_le_of_lt
      (paperHolderRegularity_le_holderRegularity (by omega) (by omega)
        jointSpectralRadius_dynLevin_e10Pos_pos)
      holderRegularity_binary10Pos_bounds.2⟩

/-- Sharp lower and upper bounds on the extended-family Hölder regularity of the positive 14-point
relaxed quaternary subdivision scheme. -/
theorem paperHolderRegularity_quaternary14Pos_bounds :
    (54 / 5 : ℝ) < paperHolderRegularity 4 11 (polyMulSq e10Pos) ∧
      paperHolderRegularity 4 11 (polyMulSq e10Pos) < 76 / 7 :=
  ⟨paperHolderRegularity_four_gt_of_binary_opNorm_pow_lt (a := 1) (b := 5)
      (M := 11393 / 10000) (by omega) (by omega) (by norm_num)
      (fun q ↦ norm_transitionMatrix_e10Pos_le ⟨q.1, by omega⟩) (by norm_num) (by norm_num)
      jointSpectralRadius_dynLevin_e10Pos_pos,
    lt_of_le_of_lt
      (paperHolderRegularity_four_le_binary (by omega) jointSpectralRadius_dynLevin_e10Pos_pos
        holderRegularity_quaternary14Pos_eq_binary10Pos)
      holderRegularity_binary10Pos_bounds.2⟩

/-- Disproof of the numerical Hölder regularities `10.67905327` (positive 10-point binary) and
`10.65483615` (positive 14-point quaternary) under both `holderRegularity` and
`paperHolderRegularity`. -/
theorem thm4_5_paper_claims_disproved :
    (1067905327 / 100000000 : ℝ) < holderRegularity 2 11 e10Pos ∧
    (1067905327 / 100000000 : ℝ) < paperHolderRegularity 2 11 e10Pos ∧
    (1065483615 / 100000000 : ℝ) < holderRegularity 4 11 (polyMulSq e10Pos) ∧
    (1065483615 / 100000000 : ℝ) < paperHolderRegularity 4 11 (polyMulSq e10Pos) ∧
    holderRegularity 2 11 e10Pos ≠ 1067905327 / 100000000 ∧
    paperHolderRegularity 2 11 e10Pos ≠ 1067905327 / 100000000 ∧
    holderRegularity 4 11 (polyMulSq e10Pos) ≠ 1065483615 / 100000000 ∧
    paperHolderRegularity 4 11 (polyMulSq e10Pos) ≠ 1065483615 / 100000000 := by
  have hb := holderRegularity_binary10Pos_bounds.1
  have hbp := paperHolderRegularity_binary10Pos_bounds.1
  have hq := holderRegularity_quaternary14Pos_bounds.1
  have hqp := paperHolderRegularity_quaternary14Pos_bounds.1
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

end TenPointPositiveHolder

end Papers.arxiv_2305_07115
