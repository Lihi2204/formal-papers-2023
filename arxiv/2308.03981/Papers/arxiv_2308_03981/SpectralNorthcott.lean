/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Okazaki, Kaoru Sano, "Northcott
   numbers for generalized weighted Weil heights", arXiv:2308.03981,
   https://arxiv.org/abs/2308.03981, DOI: https://doi.org/10.4064/aa230919-9-7. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2308.03981/README.md.
-/

public import Papers.arxiv_2308_03981.KummerTower
public import Papers.arxiv_2308_03981.MainConstruction
public import Papers.arxiv_2308_03981.SpectralDeg

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Section 5 Companion-Matrix Construction and Spectral Northcott Bounds (`arxiv-2308.03981`)

This module formalizes the block companion-matrix construction `A_i` and the complete proof of
Proposition (`\label{spectral}`) in Section 5 (`\label{s}`), together with its existential
realization form (`\eqref{wNorineq}` in Section 1), of Masao Okazaki and Kaoru Sano,
*Northcott numbers for generalized weighted Weil heights* (`arXiv:2308.03981`,
DOI `10.4064/aa230919-9-7`):

* `spectralCompanionMatrix`: the `n × n` matrix (`n ≥ 2`) with `(0, 0)`-entry `1` and bottom-right
  `(n - 1) × (n - 1)` companion block for `X ^ (n - 1) - a` (reducing to `diag(1, a)` for `n = 2`).
* `spectralCompanionMatrix_mem`, `spectralCompanionMatrix_charpoly`, `spectralCompanionMatrix_det`,
  `spectralCompanionMatrix_det_ne_zero`, `mkConj_spectralCompanionMatrix_mem_conjGLSet`: entry
  membership over a subfield `L`, exact characteristic polynomial `(X - 1) * (X ^ (n - 1) - C a)`,
  determinant `(-1) ^ n * a`, and invertibility for `a ≠ 0`.
* `matDeg_spectralCompanionMatrix`, `spectralHeight_spectralCompanionMatrix`,
  `weightedSpectralHeight_spectralCompanionMatrix_le`: exact matrix degree `deg(A) = deg(a)`,
  exact spectral height `h_s(A) = h(a) / (n - 1)`, and weighted spectral height bound
  `h_s^w([A]_conj) ≤ h^w(a) / (n - 1)` for non-decreasing `w`.
* `mkConj_spectralCompanionMatrix_injective_of_deg_injective`: injectivity of `i ↦ [A_i]_conj`
  whenever `deg(α_i) ≥ 2` and `i ↦ deg(α_i)` is injective.
* `northcottNumber_conjGLSet_kummerLimit_le`: general upper bound
  `Nor(Conj(GL_n(L)), h_s^w) ≤ c / (n - 1)` for Kummer-tower limits `L = ℚ(α_0, α_1, …)`
  satisfying the degree, prime-ratio, and height growth hypotheses of Section 4.3.
* `northcottNumber_spectral_bounds`: Proposition (`\label{spectral}`) for the explicit Kummer-tower
  limit `L = kummerLimit α` of Theorem (`\label{stronger}`) with a non-decreasing weight `w` and
  `n ≥ 2`:
  `(l_w(n ^ 2) / (n ^ 2 * n!)) * Nor(L, h^w) ≤ Nor(Conj(M_n(L)), h_s^w) ≤
   Nor(Conj(GL_n(L)), h_s^w) ≤ (1 / (n - 1)) * Nor(L, h^w)`,
  with `0 < (l_w(n ^ 2) / (n ^ 2 * n!)) * Nor(L, h^w)` and `(1 / (n - 1)) * Nor(L, h^w) < ⊤`.
* `exists_field_northcottNumber_spectral_bounds`: existential form realizing `\eqref{wNorineq}` for
  every `n ≥ 2`, `c > 0`, and non-decreasing weight `w` satisfying conditions (1)–(3).

## Source correspondence

* `main.tex` (`arXiv:2308.03981`), Section 5 (`\label{s}`),
  Proposition (`\label{spectral}`), and Section 1 (`\eqref{wNorineq}`):
  * Companion matrices `A_i`: `spectralCompanionMatrix`, `spectralCompanionMatrix_mem`,
    `spectralCompanionMatrix_det_ne_zero`, `spectralCompanionMatrix_charpoly`.
  * Degree and spectral height of `A_i`: `matDeg_spectralCompanionMatrix`,
    `spectralHeight_spectralCompanionMatrix`, `weightedSpectralHeight_spectralCompanionMatrix_le`.
  * Distinctness of `[A_i]_conj` and upper bound on `Nor(Conj(GL_n(L)), h_s^w)`:
    `mkConj_spectralCompanionMatrix_injective_of_deg_injective`,
    `northcottNumber_conjGLSet_kummerLimit_le`.
  * Full Proposition (`\label{spectral}`) and `\eqref{wNorineq}`:
    `northcottNumber_spectral_bounds`, `exists_field_northcottNumber_spectral_bounds`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2308_03981

open Filter Height IntermediateField Matrix Module NumberField Polynomial
open scoped Topology

/-! ### Block companion matrix `A_i` -/

/-- The `n × n` block companion matrix (`n ≥ 2`) with `(0, 0)`-entry `1` and bottom-right
`(n - 1) × (n - 1)` companion block for `X ^ (n - 1) - a` (for `n = 2`, the diagonal matrix
`diag(1, a)`). -/
noncomputable def spectralCompanionMatrix (n : ℕ) (_hn : 2 ≤ n) (a : AlgebraicClosure ℚ) :
    Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ) :=
  Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 0 then 1
    else if i.val = 1 ∧ j.val = n - 1 then a
    else if 1 ≤ j.val ∧ i.val = j.val + 1 then 1
    else 0

theorem spectralCompanionMatrix_def (n : ℕ) (hn : 2 ≤ n) (a : AlgebraicClosure ℚ) :
    spectralCompanionMatrix n hn a =
      Matrix.of fun i j ↦
        if i.val = 0 ∧ j.val = 0 then 1
        else if i.val = 1 ∧ j.val = n - 1 then a
        else if 1 ≤ j.val ∧ i.val = j.val + 1 then 1
        else 0 := by
  rfl

@[simp]
theorem spectralCompanionMatrix_apply (n : ℕ) (hn : 2 ≤ n) (a : AlgebraicClosure ℚ)
    (i j : Fin n) :
    spectralCompanionMatrix n hn a i j =
      if i.val = 0 ∧ j.val = 0 then 1
      else if i.val = 1 ∧ j.val = n - 1 then a
      else if 1 ≤ j.val ∧ i.val = j.val + 1 then 1
      else 0 := by
  rfl

/-- If `a ∈ L`, then every entry of `spectralCompanionMatrix n hn a` lies in `L`. -/
theorem spectralCompanionMatrix_mem {n : ℕ} (hn : 2 ≤ n)
    {L : IntermediateField ℚ (AlgebraicClosure ℚ)} {a : AlgebraicClosure ℚ} (ha : a ∈ L)
    (i j : Fin n) :
    spectralCompanionMatrix n hn a i j ∈ L := by
  rw [spectralCompanionMatrix_apply]
  split_ifs
  · exact one_mem L
  · exact ha
  · exact one_mem L
  · exact zero_mem L

/-! ### Characteristic polynomial and determinant -/

/-- The characteristic polynomial of `spectralCompanionMatrix n hn a` is
`(X - 1) * (X ^ (n - 1) - C a)`. -/
theorem spectralCompanionMatrix_charpoly (n : ℕ) (hn : 2 ≤ n) (a : AlgebraicClosure ℚ) :
    (spectralCompanionMatrix n hn a).charpoly =
      (Polynomial.X - 1) * (Polynomial.X ^ (n - 1) - Polynomial.C a) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  let A := spectralCompanionMatrix (k + 2) hn a
  let M := A.charmatrix
  change M.det = (Polynomial.X - 1) * (Polynomial.X ^ (k + 2 - 1) - Polynomial.C a)
  rw [show k + 2 - 1 = k + 1 by omega]
  have hM00 : M 0 0 = Polynomial.X - 1 := by
    simp [M, A, Matrix.charmatrix_apply_eq]
  have hM0j : ∀ j : Fin (k + 2), j ≠ 0 → M 0 j = 0 := by
    intro j hj
    have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    dsimp only [M]
    rw [Matrix.charmatrix_apply_ne A _ _ (Ne.symm hj)]
    have hA0j : A 0 j = 0 := by
      simp [A, hj0]
    rw [hA0j, map_zero, neg_zero]
  have hdetM : M.det = (Polynomial.X - 1) * (M.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero M, Finset.sum_eq_single (0 : Fin (k + 2))]
    · simp [hM00, Fin.succAbove_zero]
    · intro j _ hj
      simp [hM0j j hj]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [hdetM]
  congr 1
  let Q : Matrix (Fin (k + 1)) (Fin (k + 1)) (AlgebraicClosure ℚ)[X] :=
    M.submatrix Fin.succ Fin.succ
  change Q.det = Polynomial.X ^ (k + 1) - Polynomial.C a
  cases k with
  | zero =>
    rw [Matrix.det_fin_one]
    change A.charmatrix (Fin.succ 0) (Fin.succ 0) = Polynomial.X ^ 1 - Polynomial.C a
    rw [Matrix.charmatrix_apply_eq]
    have hA11 : A (Fin.succ 0) (Fin.succ 0) = a := by
      simp [A]
    rw [hA11, pow_one]
  | succ r =>
    have hQ00 : Q 0 0 = Polynomial.X := by
      change A.charmatrix (Fin.succ 0) (Fin.succ 0) = Polynomial.X
      rw [Matrix.charmatrix_apply_eq]
      have hA11 : A (Fin.succ 0) (Fin.succ 0) = 0 := by
        simp [A]
      rw [hA11, map_zero, sub_zero]
    have hQ0last : Q 0 (Fin.last (r + 1)) = -Polynomial.C a := by
      change A.charmatrix (Fin.succ 0) (Fin.succ (Fin.last (r + 1))) = -Polynomial.C a
      have hne : (Fin.succ 0 : Fin (r + 3)) ≠ Fin.succ (Fin.last (r + 1)) := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      rw [Matrix.charmatrix_apply_ne A _ _ hne]
      have hA1last : A (Fin.succ 0) (Fin.succ (Fin.last (r + 1))) = a := by
        simp [A]
      rw [hA1last]
    have hQ0mid : ∀ j : Fin (r + 1), j ≠ Fin.last r → Q 0 j.succ = 0 := by
      intro j hj
      have hjlt : j.val < r := by
        have h1 : j.val < r + 1 := j.isLt
        have h2 : j.val ≠ r := fun h ↦ hj (Fin.ext h)
        omega
      change A.charmatrix (Fin.succ 0) (Fin.succ j.succ) = 0
      have hne : (Fin.succ 0 : Fin (r + 3)) ≠ Fin.succ j.succ := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      rw [Matrix.charmatrix_apply_ne A _ _ hne]
      have hAmid : A (Fin.succ 0) (Fin.succ j.succ) = 0 := by
        simp [A]; omega
      rw [hAmid, map_zero, neg_zero]
    have hdetQ1 : (Q.submatrix Fin.succ (0 : Fin (r + 2)).succAbove).det =
        Polynomial.X ^ (r + 1) := by
      let Q₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) (AlgebraicClosure ℚ)[X] :=
        Q.submatrix Fin.succ (0 : Fin (r + 2)).succAbove
      have htri : Q₁.BlockTriangular OrderDual.toDual := by
        intro i j hij
        have hlt : i.val < j.val := hij
        change A.charmatrix i.succ.succ ((0 : Fin (r + 2)).succAbove j).succ = 0
        rw [Fin.succAbove_zero]
        have hne : (i.succ.succ : Fin (r + 3)) ≠ j.succ.succ := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        rw [Matrix.charmatrix_apply_ne A _ _ hne]
        have hA0 : A i.succ.succ j.succ.succ = 0 := by
          simp [A]; omega
        rw [hA0, map_zero, neg_zero]
      rw [show (Q.submatrix Fin.succ (0 : Fin (r + 2)).succAbove).det = Q₁.det from rfl,
        htri.det_eq_prod_diag OrderDual.toDual.injective]
      have hdiag : ∀ i : Fin (r + 1), Q₁ i i = Polynomial.X := by
        intro i
        change A.charmatrix i.succ.succ ((0 : Fin (r + 2)).succAbove i).succ = Polynomial.X
        rw [Fin.succAbove_zero, Matrix.charmatrix_apply_eq]
        have hA0 : A i.succ.succ i.succ.succ = 0 := by
          simp [A]
        rw [hA0, map_zero, sub_zero]
      simp [hdiag]
    have hdetQ2 : (Q.submatrix Fin.succ (Fin.last (r + 1)).succAbove).det =
        (-1 : (AlgebraicClosure ℚ)[X]) ^ (r + 1) := by
      let Q₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) (AlgebraicClosure ℚ)[X] :=
        Q.submatrix Fin.succ (Fin.last (r + 1)).succAbove
      have htri : Q₂.BlockTriangular id := by
        intro i j hij
        have hlt : j.val < i.val := hij
        change A.charmatrix i.succ.succ ((Fin.last (r + 1)).succAbove j).succ = 0
        rw [Fin.succAbove_last]
        have hne : (i.succ.succ : Fin (r + 3)) ≠ j.castSucc.succ := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        rw [Matrix.charmatrix_apply_ne A _ _ hne]
        have hA0 : A i.succ.succ j.castSucc.succ = 0 := by
          simp [A]; omega
        rw [hA0, map_zero, neg_zero]
      rw [show (Q.submatrix Fin.succ (Fin.last (r + 1)).succAbove).det = Q₂.det from rfl,
        htri.det_eq_prod_diag Function.injective_id]
      have hdiag : ∀ i : Fin (r + 1), Q₂ i i = -1 := by
        intro i
        change A.charmatrix i.succ.succ ((Fin.last (r + 1)).succAbove i).succ = -1
        rw [Fin.succAbove_last]
        have hne : (i.succ.succ : Fin (r + 3)) ≠ i.castSucc.succ := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
        rw [Matrix.charmatrix_apply_ne A _ _ hne]
        have hA1 : A i.succ.succ i.castSucc.succ = 1 := by
          simp [A]
        rw [hA1, map_one]
      simp [hdiag]
    rw [Matrix.det_succ_row_zero Q, Fin.sum_univ_succ]
    rw [Finset.sum_eq_single (Fin.last r)]
    · rw [Fin.succ_last, Fin.val_zero, pow_zero, one_mul, hQ00, hdetQ1, Fin.val_last,
        hQ0last, hdetQ2]
      have hsign : ((-1 : (AlgebraicClosure ℚ)[X]) ^ (r + 1)) * (-Polynomial.C a) *
          ((-1 : (AlgebraicClosure ℚ)[X]) ^ (r + 1)) = -Polynomial.C a := by
        rw [mul_right_comm, ← mul_pow]
        simp
      rw [hsign]
      ring
    · intro j _ hj
      simp [hQ0mid j hj]
    · intro h
      exact (h (Finset.mem_univ _)).elim

/-- Determinant of `spectralCompanionMatrix n hn a`: `det A = (-1) ^ n * a`. -/
theorem spectralCompanionMatrix_det (n : ℕ) (hn : 2 ≤ n) (a : AlgebraicClosure ℚ) :
    (spectralCompanionMatrix n hn a).det = (-1 : AlgebraicClosure ℚ) ^ n * a := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin,
    spectralCompanionMatrix_charpoly n hn a, Polynomial.mul_coeff_zero]
  have hm : 0 ≠ n - 1 := by omega
  simp [Polynomial.coeff_X_pow, hm]

/-- If `a ≠ 0`, then `spectralCompanionMatrix n hn a` has unit determinant (is invertible). -/
theorem spectralCompanionMatrix_det_ne_zero {n : ℕ} (hn : 2 ≤ n) {a : AlgebraicClosure ℚ}
    (ha : a ≠ 0) :
    IsUnit (spectralCompanionMatrix n hn a).det := by
  rw [isUnit_iff_ne_zero, spectralCompanionMatrix_det]
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) ha

/-- If `a ∈ L` and `a ≠ 0`, then `[spectralCompanionMatrix n hn a]_conj ∈ Conj(GL_n(L))`. -/
theorem mkConj_spectralCompanionMatrix_mem_conjGLSet {n : ℕ} (hn : 2 ≤ n)
    {L : IntermediateField ℚ (AlgebraicClosure ℚ)} {a : AlgebraicClosure ℚ}
    (ha : a ∈ L) (ha0 : a ≠ 0) :
    mkConj (spectralCompanionMatrix n hn a) ∈ conjGLSet L n := by
  rw [conjGLSet_def]
  exact ⟨spectralCompanionMatrix n hn a, spectralCompanionMatrix_mem hn ha,
    spectralCompanionMatrix_det_ne_zero hn ha0, rfl⟩

/-! ### Matrix degree and spectral height of `spectralCompanionMatrix` -/

/-- The matrix degree of `spectralCompanionMatrix n hn a` equals `deg a`. -/
theorem matDeg_spectralCompanionMatrix (n : ℕ) (hn : 2 ≤ n) (a : AlgebraicClosure ℚ) :
    matDeg (spectralCompanionMatrix n hn a) = deg a := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hA00 : spectralCompanionMatrix n hn a i0 i0 = 1 := by
    simp [i0]
  have hA1last : spectralCompanionMatrix n hn a i1 ilast = a := by
    simp [i1, ilast]
  rw [matDeg_def,
    Height.projDeg_of_ne_zero (i := (i0, i0)) (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
      (by dsimp only; rw [hA00]; exact one_ne_zero),
    deg_eq_projDeg_pair_one, Height.projDeg_pair_one]
  have hfield : IntermediateField.adjoin (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
      (Set.range fun j : Fin n × Fin n ↦
        spectralCompanionMatrix n hn a j.1 j.2 /
          spectralCompanionMatrix n hn a (i0, i0).1 (i0, i0).2) =
      IntermediateField.adjoin (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
        ({a} : Set (AlgebraicClosure ℚ)) := by
    refine le_antisymm ?_ ?_
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨⟨i, j⟩, rfl⟩
      dsimp only
      rw [hA00, div_one, spectralCompanionMatrix_apply]
      split_ifs
      · exact one_mem _
      · exact IntermediateField.mem_adjoin_simple_self _ a
      · exact one_mem _
      · exact zero_mem _
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      have hmem : spectralCompanionMatrix n hn a i1 ilast /
          spectralCompanionMatrix n hn a (i0, i0).1 (i0, i0).2 ∈
            IntermediateField.adjoin (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
              (Set.range fun j : Fin n × Fin n ↦
                spectralCompanionMatrix n hn a j.1 j.2 /
                  spectralCompanionMatrix n hn a (i0, i0).1 (i0, i0).2) :=
        IntermediateField.subset_adjoin _ _ ⟨(i1, ilast), rfl⟩
      dsimp only at hmem
      rw [hA1last, hA00, div_one] at hmem
      exact hmem
  rw [hfield]

private theorem absLogHeight₁_eq_projLogHeight_pair_one (a : AlgebraicClosure ℚ) :
    NumberField.absLogHeight₁ a = projLogHeight (![a, 1] : Fin 2 → AlgebraicClosure ℚ) := by
  rw [← TauCeti.absoluteLogHeightAff_fin_one, TauCeti.absoluteLogHeightAff_def,
    ← projLogHeight_def]
  refine projLogHeight_eq_of_range_eq (Set.ext fun x ↦ ?_)
  constructor
  · rintro ⟨k, rfl⟩; fin_cases k
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  · rintro ⟨k, rfl⟩; fin_cases k
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

private theorem exists_pow_eq_qbar (a : AlgebraicClosure ℚ) {m : ℕ} (hm : 0 < m) :
    ∃ β : AlgebraicClosure ℚ, β ^ m = a := by
  have hdeg : (Polynomial.X ^ m - Polynomial.C a : (AlgebraicClosure ℚ)[X]).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hm]
    intro h0
    have hm0 : m = 0 := WithBot.coe_injective (by simpa using h0)
    omega
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (Polynomial.X ^ m - Polynomial.C a) hdeg
  refine ⟨β, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hβ
  exact sub_eq_zero.mp hβ

/-- The spectral height of `spectralCompanionMatrix n hn a` is `(1 / (n - 1)) * h(a)`. -/
theorem spectralHeight_spectralCompanionMatrix (n : ℕ) (hn : 2 ≤ n) (a : AlgebraicClosure ℚ) :
    spectralHeight (spectralCompanionMatrix n hn a) =
      (1 / ((n - 1 : ℕ) : ℝ)) * NumberField.absLogHeight₁ a := by
  let A := spectralCompanionMatrix n hn a
  let m : ℕ := n - 1
  have hm : 0 < m := by omega
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hrange : Set.range ((eigenvalues A) ^ m) =
      Set.range (![a, 1] : Fin 2 → AlgebraicClosure ℚ) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      have hroot : A.charpoly.IsRoot (eigenvalues A i) :=
        Polynomial.isRoot_of_mem_roots (eigenvalues_mem_roots A i)
      rw [spectralCompanionMatrix_charpoly n hn a] at hroot
      simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_C, mul_eq_zero] at hroot
      rcases hroot with h1 | h2
      · have he1 : eigenvalues A i = 1 := sub_eq_zero.mp h1
        exact ⟨1, by simp [Pi.pow_apply, he1]⟩
      · have hem : (eigenvalues A i) ^ m = a := sub_eq_zero.mp h2
        exact ⟨0, by simp [Pi.pow_apply, hem]⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · obtain ⟨β, hβ⟩ := exists_pow_eq_qbar a hm
        have hβ_mem : β ∈ A.charpoly.roots := by
          rw [Polynomial.mem_roots A.charpoly_monic.ne_zero,
            spectralCompanionMatrix_charpoly n hn a]
          simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
          change (β - 1) * (β ^ m - a) = 0
          rw [hβ, sub_self, mul_zero]
        obtain ⟨i, hi⟩ := (mem_range_eigenvalues_iff A).mpr hβ_mem
        exact ⟨i, by simp [Pi.pow_apply, hi, hβ]⟩
      · have h1_mem : (1 : AlgebraicClosure ℚ) ∈ A.charpoly.roots := by
          rw [Polynomial.mem_roots A.charpoly_monic.ne_zero,
            spectralCompanionMatrix_charpoly n hn a, Polynomial.IsRoot, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul]
        obtain ⟨i, hi⟩ := (mem_range_eigenvalues_iff A).mpr h1_mem
        exact ⟨i, by simp [Pi.pow_apply, hi]⟩
  have hmul : (m : ℝ) * spectralHeight A = NumberField.absLogHeight₁ a := by
    rw [spectralHeight_eq_projLogHeight_eigenvalues, absLogHeight₁_eq_projLogHeight_pair_one,
      ← projLogHeight_eq_of_range_eq hrange, projLogHeight_def, projLogHeight_def,
      TauCeti.absoluteProjectiveTupleHeight_pow, Real.log_pow]
  change spectralHeight A = (1 / (m : ℝ)) * NumberField.absLogHeight₁ a
  rw [← hmul]
  field_simp [hm_ne]

/-- For a non-decreasing weight `w`, the weighted spectral height of
`[spectralCompanionMatrix n hn a]_conj` is at most `(1 / (n - 1)) * h^w(a)`. -/
theorem weightedSpectralHeight_spectralCompanionMatrix_le {w : ℕ → ℝ}
    (hmono : IsNonDecreasingOnPos w) (n : ℕ) (hn : 2 ≤ n) (a : AlgebraicClosure ℚ) :
    weightedSpectralHeight w (mkConj (spectralCompanionMatrix n hn a)) ≤
      (1 / ((n - 1 : ℕ) : ℝ)) * weightedHeight w a := by
  rw [weightedSpectralHeight_mkConj, weightedHeight_def,
    spectralHeight_spectralCompanionMatrix n hn a]
  have hdeg : conjDeg (mkConj (spectralCompanionMatrix n hn a)) ≤ deg a :=
    (conjDeg_le_matDeg _).trans_eq (matDeg_spectralCompanionMatrix n hn a)
  have hw_le : w (conjDeg (mkConj (spectralCompanionMatrix n hn a))) ≤ w (deg a) :=
    (isNonDecreasingOnPos_def w).mp hmono _ _ (conjDeg_pos _) hdeg
  have hnonneg : 0 ≤ (1 / ((n - 1 : ℕ) : ℝ)) * NumberField.absLogHeight₁ a :=
    mul_nonneg (by positivity) (NumberField.zero_le_absLogHeight₁ a)
  calc w (conjDeg (mkConj (spectralCompanionMatrix n hn a))) *
        ((1 / ((n - 1 : ℕ) : ℝ)) * NumberField.absLogHeight₁ a)
      ≤ w (deg a) * ((1 / ((n - 1 : ℕ) : ℝ)) * NumberField.absLogHeight₁ a) :=
        mul_le_mul_of_nonneg_right hw_le hnonneg
    _ = (1 / ((n - 1 : ℕ) : ℝ)) * (w (deg a) * NumberField.absLogHeight₁ a) := by ring

/-! ### Injectivity of `i ↦ [A_i]_conj` and general Kummer-tower upper bound -/

/-- If `α : ℕ → AlgebraicClosure ℚ` satisfies `2 ≤ deg (α i)` for all `i` and `i ↦ deg (α i)` is
injective, then `i ↦ mkConj (spectralCompanionMatrix n hn (α i))` is injective. -/
theorem mkConj_spectralCompanionMatrix_injective_of_deg_injective (n : ℕ) (hn : 2 ≤ n)
    {α : ℕ → AlgebraicClosure ℚ} (hdeg2 : ∀ i, 2 ≤ deg (α i))
    (hinj : Function.Injective (fun i ↦ deg (α i))) :
    Function.Injective (fun i ↦ mkConj (spectralCompanionMatrix n hn (α i))) := by
  intro i j hEq
  let m : ℕ := n - 1
  have hm : 0 < m := by omega
  obtain ⟨P, c, hB⟩ := (conjRel_def _ _).mp (mkConj_eq.mp hEq)
  have hroots := charpoly_roots_of_conjRel P c hB
  obtain ⟨β, hβ⟩ := exists_pow_eq_qbar (α j) hm
  have h1_mem : (1 : AlgebraicClosure ℚ) ∈ (spectralCompanionMatrix n hn (α j)).charpoly.roots := by
    rw [Polynomial.mem_roots (spectralCompanionMatrix n hn (α j)).charpoly_monic.ne_zero,
      spectralCompanionMatrix_charpoly n hn (α j), Polynomial.IsRoot, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul]
  have hβ_mem : β ∈ (spectralCompanionMatrix n hn (α j)).charpoly.roots := by
    rw [Polynomial.mem_roots (spectralCompanionMatrix n hn (α j)).charpoly_monic.ne_zero,
      spectralCompanionMatrix_charpoly n hn (α j)]
    simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
    change (β - 1) * (β ^ m - α j) = 0
    rw [hβ, sub_self, mul_zero]
  rw [hroots, Multiset.mem_map] at h1_mem hβ_mem
  obtain ⟨lam₁, hlam₁_mem, hlam₁_eq⟩ := h1_mem
  obtain ⟨lam₂, hlam₂_mem, hlam₂_eq⟩ := hβ_mem
  have hlam₁_ne : lam₁ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hlam₁_eq
    exact zero_ne_one hlam₁_eq
  have hβ_div : β = lam₂ / lam₁ := by
    rw [← mul_div_mul_left lam₂ lam₁ c.ne_zero, hlam₁_eq, hlam₂_eq, div_one]
  have hαj_eq : α j = lam₂ ^ m / lam₁ ^ m := by
    rw [← hβ, hβ_div, div_pow]
  have hpow_dichot : ∀ lam ∈ (spectralCompanionMatrix n hn (α i)).charpoly.roots,
      lam ^ m = 1 ∨ lam ^ m = α i := by
    intro lam hlam
    have hroot := Polynomial.isRoot_of_mem_roots hlam
    rw [spectralCompanionMatrix_charpoly n hn (α i)] at hroot
    simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_C, mul_eq_zero] at hroot
    rcases hroot with h1 | h2
    · left; rw [sub_eq_zero.mp h1, one_pow]
    · right; exact sub_eq_zero.mp h2
  have hαj_ne1 : α j ≠ 1 := by
    intro h1
    have hd := hdeg2 j
    rw [h1, deg_one] at hd
    omega
  rcases hpow_dichot lam₁ hlam₁_mem with h1 | h1 <;>
    rcases hpow_dichot lam₂ hlam₂_mem with h2 | h2
  · exfalso
    apply hαj_ne1
    rw [hαj_eq, h1, h2, div_one]
  · have hEqα : α j = α i := by rw [hαj_eq, h1, h2, div_one]
    exact hinj (congrArg deg hEqα).symm
  · have hEqα : α j = (α i)⁻¹ := by rw [hαj_eq, h1, h2, one_div]
    have hdeg_eq : deg (α j) = deg (α i) := by rw [hEqα, deg_inv]
    exact hinj hdeg_eq.symm
  · exfalso
    have hαi_ne : α i ≠ 0 := by
      rw [← h1]
      exact pow_ne_zero m hlam₁_ne
    apply hαj_ne1
    rw [hαj_eq, h1, h2, div_self hαi_ne]

/-- General upper bound for Proposition (`\label{spectral}`): for any Kummer-tower limit
`L = kummerLimit α` arising from prime sequences `d, p, q` satisfying `p_i < q_i < 2 p_i`,
`p_i ≤ 2 exp((d_i / w(d_i)) c)`, and `α_i ^ d_i = p_i / q_i`, and any non-decreasing weight `w`
with `w(m) log m / m → 0`, we have `Nor(Conj(GL_n(L)), h_s^w) ≤ c / (n - 1)`. -/
theorem northcottNumber_conjGLSet_kummerLimit_le {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    {w : ℕ → ℝ} (hw : IsWeight w) (hmono : IsNonDecreasingOnPos w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log (m : ℝ) / (m : ℝ)) atTop (𝓝 0))
    {d p q : ℕ → ℕ} {α : ℕ → AlgebraicClosure ℚ}
    (hd_prime : ∀ i, (d i).Prime) (hd_strict : StrictMono d)
    (hp_prime : ∀ i, (p i).Prime) (hq_prime : ∀ i, (q i).Prime)
    (hpq : ∀ i, p i < q i ∧ q i < 2 * p i)
    (hp_le : ∀ i, (p i : ℝ) ≤ 2 * Real.exp ((d i : ℝ) / w (d i) * c))
    (hα : ∀ i, (α i) ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ)) :
    Height.northcottNumber (conjGLSet (kummerLimit α) n) (weightedSpectralHeight w) ≤
      ENNReal.ofReal ((1 / ((n - 1 : ℕ) : ℝ)) * c) := by
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc'_nonneg : 0 ≤ (1 / ((n - 1 : ℕ) : ℝ)) * c := by positivity
  rw [Height.northcottNumber_le_ofReal_iff hc'_nonneg]
  have hdeg_eq : ∀ i, deg (α i) = d i := fun i ↦
    deg_kummer_root (hp_prime i) (hq_prime i) (hpq i).1.ne (hd_prime i).one_le (hα i)
  have hdeg2 : ∀ i, 2 ≤ deg (α i) := fun i ↦ by
    rw [hdeg_eq i]; exact (hd_prime i).two_le
  have hdeg_inj : Function.Injective (fun i ↦ deg (α i)) := by
    intro i j hij
    dsimp only at hij
    rw [hdeg_eq i, hdeg_eq j] at hij
    exact hd_strict.injective hij
  let f : ℕ → ConjMat n := fun i ↦ mkConj (spectralCompanionMatrix n hn (α i))
  have hf_inj : Function.Injective f :=
    mkConj_spectralCompanionMatrix_injective_of_deg_injective n hn hdeg2 hdeg_inj
  have hf_mem : ∀ i, f i ∈ conjGLSet (kummerLimit α) n := by
    intro i
    have hα_mem : α i ∈ kummerLimit α := by
      rw [kummerLimit_def]
      exact IntermediateField.subset_adjoin ℚ (Set.range α) ⟨i, rfl⟩
    have hα_ne : α i ≠ 0 := by
      intro h0
      have hpow0 : (α i) ^ (d i) = 0 := by rw [h0, zero_pow (hd_prime i).ne_zero]
      rw [hα i] at hpow0
      have hp0 : (p i : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp_prime i).ne_zero
      have hq0 : (q i : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hq_prime i).ne_zero
      exact div_ne_zero hp0 hq0 hpow0
    exact mkConj_spectralCompanionMatrix_mem_conjGLSet hn hα_mem hα_ne
  have hwh_le : ∀ i, weightedHeight w (α i) ≤ c + (w (d i) / (d i : ℝ)) * Real.log 4 := by
    intro i
    have hd_pos : (0 : ℝ) < (d i : ℝ) := Nat.cast_pos.mpr (hd_prime i).pos
    have hw_pos : 0 < w (d i) := hw.pos (hd_prime i).one_le
    have hcop_nat : Nat.Coprime (p i) (q i) :=
      (Nat.coprime_primes (hp_prime i) (hq_prime i)).mpr (hpq i).1.ne
    have hcop_int : IsCoprime (p i : ℤ) (q i : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_nat
    have hheight_α : NumberField.absLogHeight₁ (α i) = Real.log (q i : ℝ) / (d i : ℝ) := by
      rw [absLogHeight₁_root_eq_div (hd_prime i).pos (hα i)]
      have hcast : ((p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ)) =
          (((p i : ℤ) : AlgebraicClosure ℚ) / ((q i : ℤ) : AlgebraicClosure ℚ)) := by
        push_cast; rfl
      rw [hcast, absLogHeight₁_intCast_div_of_isCoprime hcop_int]
      have hmax : max |((p i : ℤ) : ℝ)| |((q i : ℤ) : ℝ)| = (q i : ℝ) := by
        have hp_nn : (0 : ℝ) ≤ (p i : ℝ) := Nat.cast_nonneg _
        have hq_nn : (0 : ℝ) ≤ (q i : ℝ) := Nat.cast_nonneg _
        have hpq_r : (p i : ℝ) < (q i : ℝ) := Nat.cast_lt.mpr (hpq i).1
        simp only [Int.cast_natCast, abs_of_nonneg hp_nn, abs_of_nonneg hq_nn]
        exact max_eq_right hpq_r.le
      rw [hmax]
    have hq_le : (q i : ℝ) ≤ 4 * Real.exp ((d i : ℝ) / w (d i) * c) := by
      have hq2p : (q i : ℝ) ≤ 2 * (p i : ℝ) := by
        exact_mod_cast (hpq i).2.le
      linarith [hp_le i]
    have hlog_q : Real.log (q i : ℝ) ≤ Real.log 4 + (d i : ℝ) / w (d i) * c := by
      have hq_pos : (0 : ℝ) < (q i : ℝ) := Nat.cast_pos.mpr (hq_prime i).pos
      calc Real.log (q i : ℝ)
          ≤ Real.log (4 * Real.exp ((d i : ℝ) / w (d i) * c)) :=
            Real.log_le_log hq_pos hq_le
        _ = Real.log 4 + Real.log (Real.exp ((d i : ℝ) / w (d i) * c)) :=
            Real.log_mul (by norm_num) (Real.exp_pos _).ne'
        _ = Real.log 4 + (d i : ℝ) / w (d i) * c := by rw [Real.log_exp]
    rw [weightedHeight_def, hdeg_eq i, hheight_α]
    have hstep : w (d i) * (Real.log (q i : ℝ) / (d i : ℝ)) ≤
        w (d i) * ((Real.log 4 + (d i : ℝ) / w (d i) * c) / (d i : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_q hd_pos.le) hw_pos.le
    have hident : w (d i) * ((Real.log 4 + (d i : ℝ) / w (d i) * c) / (d i : ℝ)) =
        c + (w (d i) / (d i : ℝ)) * Real.log 4 := by
      field_simp [hd_pos.ne', hw_pos.ne']
      ring
    linarith
  have hw_div_tendsto : Tendsto (fun m : ℕ ↦ w m / (m : ℝ)) atTop (𝓝 0) := by
    have hlog1 : ∀ᶠ m : ℕ in atTop, (1 : ℝ) ≤ Real.log (m : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    refine squeeze_zero' ?_ ?_ hw1
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm1
      exact div_nonneg (hw.pos hm1).le (Nat.cast_nonneg m)
    · filter_upwards [Filter.eventually_ge_atTop 1, hlog1] with m hm1 hlogm
      have hwm_nn : 0 ≤ w m := (hw.pos hm1).le
      have hle : w m ≤ w m * Real.log (m : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hlogm hwm_nn
      exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg m)
  have hwd_tendsto : Tendsto (fun i : ℕ ↦ w (d i) / (d i : ℝ)) atTop (𝓝 0) :=
    hw_div_tendsto.comp hd_strict.tendsto_atTop
  let u : ℕ → ℝ := fun i ↦
    (1 / ((n - 1 : ℕ) : ℝ)) * (c + (w (d i) / (d i : ℝ)) * Real.log 4)
  have hu_tendsto : Tendsto u atTop (𝓝 ((1 / ((n - 1 : ℕ) : ℝ)) * c)) := by
    have h1 : Tendsto (fun i : ℕ ↦ c + (w (d i) / (d i : ℝ)) * Real.log 4) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).add (hwd_tendsto.mul_const (Real.log 4))
    exact h1.const_mul (1 / ((n - 1 : ℕ) : ℝ))
  intro C hC
  have hev : ∀ᶠ i in atTop, u i < C := hu_tendsto.eventually (Iio_mem_nhds hC)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let g : ℕ → ConjMat n := fun i ↦ f (i + N)
  have hg_inj : Function.Injective g :=
    hf_inj.comp (add_left_injective N)
  refine (Set.infinite_range_of_injective hg_inj).mono ?_
  rintro _ ⟨i, rfl⟩
  rw [Height.mem_heightBall]
  refine ⟨hf_mem (i + N), ?_⟩
  calc weightedSpectralHeight w (f (i + N))
      ≤ (1 / ((n - 1 : ℕ) : ℝ)) * weightedHeight w (α (i + N)) :=
        weightedSpectralHeight_spectralCompanionMatrix_le hmono n hn (α (i + N))
    _ ≤ u (i + N) :=
        mul_le_mul_of_nonneg_left (hwh_le (i + N)) (by positivity)
    _ < C := hN (i + N) (Nat.le_add_left N i)

/-! ### Proposition (`\label{spectral}`) and existential spectral Northcott bounds -/

private theorem not_tendsto_zero_of_isNonDecreasingOnPos {w : ℕ → ℝ} (hw : IsWeight w)
    (hmono : IsNonDecreasingOnPos w) :
    ¬ Tendsto w atTop (𝓝 0) := by
  intro ht0
  have hge : ∀ᶠ m : ℕ in atTop, w 1 ≤ w m := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact (isNonDecreasingOnPos_def w).mp hmono 1 m le_rfl hm
  have hle0 : w 1 ≤ 0 := ge_of_tendsto ht0 hge
  linarith [hw.pos le_rfl]

private theorem mul_limit_one_eq_one {w : ℕ → ℝ} (hw : IsWeight w) {l_w : ℕ → ℝ}
    (hl_lim : Tendsto (fun m : ℕ ↦ w (1 * m) / w m) atTop (𝓝 (l_w 1))) :
    l_w 1 = 1 := by
  have h1 : Tendsto (fun m : ℕ ↦ w (1 * m) / w m) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [one_mul, div_self (hw.pos hm).ne']
  exact tendsto_nhds_unique hl_lim h1

/-- Proposition (`\label{spectral}`): for `n ≥ 2`, `c > 0`, a non-decreasing weight `w` satisfying
the hypotheses of Theorem (`\label{stronger}`), and the explicit Kummer-tower limit field
`L = kummerLimit α`, we have `Nor(L, h^w) = c` and the comparison chain
`(l_w(n ^ 2) / (n ^ 2 * n!)) * Nor(L, h^w) ≤ Nor(Conj(M_n(L)), h_s^w) ≤
 Nor(Conj(GL_n(L)), h_s^w) ≤ (1 / (n - 1)) * Nor(L, h^w)`
with positive finite outer bounds. -/
theorem northcottNumber_spectral_bounds {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    {w : ℕ → ℝ} (hw : IsWeight w) (hmono : IsNonDecreasingOnPos w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0))
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hw_div_anti : ∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ / m₂ ≤ w m₁ / m₁)
    {d p q : ℕ → ℕ} {α : ℕ → AlgebraicClosure ℚ}
    (hd_prime : ∀ i, (d i).Prime) (hd_strict : StrictMono d)
    (hp_prime : ∀ i, (p i).Prime) (hq_prime : ∀ i, (q i).Prime)
    (hα : ∀ i, (α i) ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ))
    (hn_neg1 : d₀ ≤ d 0)
    (hn1 : ∀ i, 4 * Real.exp ((d i : ℝ) / w (explicitDegBound w d i) * c) ≤
      Real.exp ((d (i + 1) : ℝ) / w (explicitDegBound w d (i + 1)) * c))
    (hn2 : ∀ i, Real.exp ((d i : ℝ) / w (explicitDegBound w d i) * c) ≤ p i ∧
      (p i : ℝ) ≤ 2 * Real.exp ((d i : ℝ) / w (explicitDegBound w d i) * c))
    (hn3 : ∀ i, p i < q i ∧ q i < 2 * p i)
    {l_w : ℕ → ℝ} (hl_pos : ∀ M, 1 ≤ M → 0 < l_w M)
    (hl_lim : ∀ M, 1 ≤ M → Tendsto (fun m : ℕ ↦ w (M * m) / w m) atTop (𝓝 (l_w M))) :
    Height.northcottNumber (kummerLimit α : Set (AlgebraicClosure ℚ)) (weightedHeight w) =
        ENNReal.ofReal c ∧
      0 < ENNReal.ofReal (l_w (n ^ 2) / ((n ^ 2 : ℝ) * (n.factorial : ℝ))) *
          Height.northcottNumber (kummerLimit α : Set (AlgebraicClosure ℚ)) (weightedHeight w) ∧
      ENNReal.ofReal (l_w (n ^ 2) / ((n ^ 2 : ℝ) * (n.factorial : ℝ))) *
          Height.northcottNumber (kummerLimit α : Set (AlgebraicClosure ℚ)) (weightedHeight w) ≤
        Height.northcottNumber (conjMatSet (kummerLimit α) n) (weightedSpectralHeight w) ∧
      Height.northcottNumber (conjMatSet (kummerLimit α) n) (weightedSpectralHeight w) ≤
        Height.northcottNumber (conjGLSet (kummerLimit α) n) (weightedSpectralHeight w) ∧
      Height.northcottNumber (conjGLSet (kummerLimit α) n) (weightedSpectralHeight w) ≤
        ENNReal.ofReal (1 / ((n - 1 : ℕ) : ℝ)) *
          Height.northcottNumber (kummerLimit α : Set (AlgebraicClosure ℚ)) (weightedHeight w) ∧
      ENNReal.ofReal (1 / ((n - 1 : ℕ) : ℝ)) *
          Height.northcottNumber (kummerLimit α : Set (AlgebraicClosure ℚ)) (weightedHeight w) <
        ⊤ := by
  have hnot0 : ¬ Tendsto w atTop (𝓝 0) := not_tendsto_zero_of_isNonDecreasingOnPos hw hmono
  have hw_mono : (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) ∨
      (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁) :=
    Or.inl fun m₁ m₂ hm₁ hle ↦ (isNonDecreasingOnPos_def w).mp hmono m₁ m₂ (hd₀.trans hm₁) hle
  have hdiv : IsEventuallyNonIncreasing (fun m ↦ w m / (m : ℝ)) := by
    rw [isEventuallyNonIncreasing_def]
    exact ⟨d₀, hd₀, hw_div_anti⟩
  have hn4 : Tendsto w atTop (𝓝 0) →
      Tendsto (fun i ↦ ((i + 1 : ℕ) : ℝ) * w (explicitDegBound w d (i + 1)) /
        w (explicitDegBound w d i)) atTop (𝓝 0) :=
    fun ht0 ↦ absurd ht0 hnot0
  have hl1 : l_w 1 = 1 := mul_limit_one_eq_one hw (hl_lim 1 le_rfl)
  have hL_eq : Height.northcottNumber (kummerLimit α : Set (AlgebraicClosure ℚ))
      (weightedHeight w) = ENNReal.ofReal c := by
    have h1 := northcottNumber_kummerLimit_boundedDegree_eq_mul_limit hc hw hw1 hd₀ hw_mono
      hw_div_anti hd_prime hd_strict hp_prime hq_prime hα hn_neg1 hn1 hn2 hn3 hn4 hl_pos hl_lim
      (M := 1) le_rfl
    rw [Height.boundedDegreeSet_one, hl1, Nat.cast_one, div_one, one_mul] at h1
    exact h1
  have hn2_ge1 : 1 ≤ n ^ 2 := by nlinarith
  have hLn2_eq : Height.northcottNumber (Height.boundedDegreeSet (kummerLimit α) (n ^ 2))
      (weightedHeight w) = ENNReal.ofReal (l_w (n ^ 2) / ((n ^ 2 : ℕ) : ℝ) * c) :=
    northcottNumber_kummerLimit_boundedDegree_eq_mul_limit hc hw hw1 hd₀ hw_mono hw_div_anti
      hd_prime hd_strict hp_prime hq_prime hα hn_neg1 hn1 hn2 hn3 hn4 hl_pos hl_lim hn2_ge1
  have hln2_pos : 0 < l_w (n ^ 2) := hl_pos (n ^ 2) hn2_ge1
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hn2_pos : (0 : ℝ) < (n ^ 2 : ℝ) := by positivity
  have hc1_pos : 0 < l_w (n ^ 2) / ((n ^ 2 : ℝ) * (n.factorial : ℝ)) := by positivity
  have hleft_pos : 0 < ENNReal.ofReal (l_w (n ^ 2) / ((n ^ 2 : ℝ) * (n.factorial : ℝ))) *
      Height.northcottNumber (kummerLimit α : Set (AlgebraicClosure ℚ)) (weightedHeight w) := by
    rw [hL_eq, ← ENNReal.ofReal_mul hc1_pos.le, ENNReal.ofReal_pos]
    exact mul_pos hc1_pos hc
  have hleft_le : ENNReal.ofReal (l_w (n ^ 2) / ((n ^ 2 : ℝ) * (n.factorial : ℝ))) *
      Height.northcottNumber (kummerLimit α : Set (AlgebraicClosure ℚ)) (weightedHeight w) ≤
      Height.northcottNumber (conjMatSet (kummerLimit α) n) (weightedSpectralHeight w) := by
    have hlow := northcottNumber_boundedDegree_div_factorial_le_conjMatSet (n := n) hw hmono hdiv
      (kummerLimit α)
    rw [hLn2_eq] at hlow
    have hcoeff : ENNReal.ofReal (l_w (n ^ 2) / ((n ^ 2 : ℝ) * (n.factorial : ℝ))) *
        ENNReal.ofReal c =
        ENNReal.ofReal (l_w (n ^ 2) / ((n ^ 2 : ℕ) : ℝ) * c) /
          ENNReal.ofReal (n.factorial : ℝ) := by
      rw [← ENNReal.ofReal_mul hc1_pos.le, ← ENNReal.ofReal_div_of_pos hfac_pos]
      congr 1
      push_cast
      ring
    rw [hL_eq, hcoeff]
    exact hlow
  have hmid_le : Height.northcottNumber (conjMatSet (kummerLimit α) n) (weightedSpectralHeight w) ≤
      Height.northcottNumber (conjGLSet (kummerLimit α) n) (weightedSpectralHeight w) :=
    Height.northcottNumber_anti (conjGLSet_subset_conjMatSet (kummerLimit α) n) _
  have hp_le : ∀ i, (p i : ℝ) ≤ 2 * Real.exp ((d i : ℝ) / w (d i) * c) := fun i ↦ by
    simpa [explicitDegBound_of_not_tendsto_zero hnot0] using (hn2 i).2
  have hright_le : Height.northcottNumber (conjGLSet (kummerLimit α) n) (weightedSpectralHeight w) ≤
      ENNReal.ofReal (1 / ((n - 1 : ℕ) : ℝ)) *
        Height.northcottNumber (kummerLimit α : Set (AlgebraicClosure ℚ)) (weightedHeight w) := by
    have hup := northcottNumber_conjGLSet_kummerLimit_le hn hc hw hmono hw1 hd_prime hd_strict
      hp_prime hq_prime hn3 hp_le hα
    rw [hL_eq, ← ENNReal.ofReal_mul (by positivity)]
    exact hup
  have hright_lt_top : ENNReal.ofReal (1 / ((n - 1 : ℕ) : ℝ)) *
      Height.northcottNumber (kummerLimit α : Set (AlgebraicClosure ℚ)) (weightedHeight w) < ⊤ := by
    rw [hL_eq, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_lt_top
  exact ⟨hL_eq, hleft_pos, hleft_le, hmid_le, hright_le, hright_lt_top⟩

/-- Existential realization of `\eqref{wNorineq}` and Proposition (`\label{spectral}`): for every
`n ≥ 2`, `c > 0`, and non-decreasing weight `w` satisfying `w(m) log(m) / m → 0`, eventual
non-increasingness of `w(m) / m`, and positive multiplicative limits
`l_w(M) = lim_{m → ∞} w(M m) / w(m)`, there exists a subfield `L ⊆ AlgebraicClosure ℚ` with
`Nor(L, h^w) = c` and
`0 < (l_w(n ^ 2) / (n ^ 2 * n!)) * Nor(L, h^w) ≤ Nor(Conj(M_n(L)), h_s^w) ≤
 Nor(Conj(GL_n(L)), h_s^w) ≤ (1 / (n - 1)) * Nor(L, h^w) < ⊤`. -/
theorem exists_field_northcottNumber_spectral_bounds {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    {w : ℕ → ℝ} (hw : IsWeight w) (hmono : IsNonDecreasingOnPos w)
    (hw1 : Tendsto (fun m : ℕ ↦ w m * Real.log m / m) atTop (𝓝 0))
    (hw2 : IsEventuallyNonIncreasing (fun m ↦ w m / m))
    {l_w : ℕ → ℝ} (hl_pos : ∀ M, 1 ≤ M → 0 < l_w M)
    (hl_lim : ∀ M, 1 ≤ M → Tendsto (fun m : ℕ ↦ w (M * m) / w m) atTop (𝓝 (l_w M))) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      Height.northcottNumber (L : Set (AlgebraicClosure ℚ)) (weightedHeight w) =
          ENNReal.ofReal c ∧
        0 < ENNReal.ofReal (l_w (n ^ 2) / ((n ^ 2 : ℝ) * (n.factorial : ℝ))) *
            Height.northcottNumber (L : Set (AlgebraicClosure ℚ)) (weightedHeight w) ∧
        ENNReal.ofReal (l_w (n ^ 2) / ((n ^ 2 : ℝ) * (n.factorial : ℝ))) *
            Height.northcottNumber (L : Set (AlgebraicClosure ℚ)) (weightedHeight w) ≤
          Height.northcottNumber (conjMatSet L n) (weightedSpectralHeight w) ∧
        Height.northcottNumber (conjMatSet L n) (weightedSpectralHeight w) ≤
          Height.northcottNumber (conjGLSet L n) (weightedSpectralHeight w) ∧
        Height.northcottNumber (conjGLSet L n) (weightedSpectralHeight w) ≤
          ENNReal.ofReal (1 / ((n - 1 : ℕ) : ℝ)) *
            Height.northcottNumber (L : Set (AlgebraicClosure ℚ)) (weightedHeight w) ∧
        ENNReal.ofReal (1 / ((n - 1 : ℕ) : ℝ)) *
            Height.northcottNumber (L : Set (AlgebraicClosure ℚ)) (weightedHeight w) < ⊤ := by
  obtain ⟨d₀, hd₀, hw_div_anti⟩ := (isEventuallyNonIncreasing_def _).mp hw2
  have hw_mono : (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₁ ≤ w m₂) ∨
      (∀ m₁ m₂, d₀ ≤ m₁ → m₁ ≤ m₂ → w m₂ ≤ w m₁) :=
    Or.inl fun m₁ m₂ hm₁ hle ↦ (isNonDecreasingOnPos_def w).mp hmono m₁ m₂ (hd₀.trans hm₁) hle
  obtain ⟨d, p, q, hd_prime, hd_strict, hp_prime, _, hq_prime, _, _, hd_ge, _,
      hn1, hn2, hn3, _⟩ :=
    exists_explicit_prime_sequences hc le_rfl hw hw1 hd₀ hw_mono hw_div_anti
  have hex_α : ∀ i, ∃ a : AlgebraicClosure ℚ,
      a ^ (d i) = (p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ) := fun i ↦
    exists_pow_eq_qbar ((p i : AlgebraicClosure ℚ) / (q i : AlgebraicClosure ℚ)) (hd_prime i).pos
  choose α hα using hex_α
  refine ⟨kummerLimit α, northcottNumber_spectral_bounds hn hc hw hmono hw1 hd₀ hw_div_anti
    hd_prime hd_strict hp_prime hq_prime hα hd_ge
    (by simpa using hn1) (by simpa using hn2) hn3 hl_pos hl_lim⟩

end Papers.arxiv_2308_03981
