/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Esmaily, Dongjie Jia,
   "Stabilized finite element methods for the time-spectral convection-diffusion equation",
   arXiv:2305.12038 (v4), https://arxiv.org/abs/2305.12038v4. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2305_12038.Galerkin1D

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Global `P₁` Mass Matrix and `L²` Diffusive Flux Projection

Formalization of the `P₁` mass matrix and variational `L²`-projection system from Appendix B
(, "Reconstruction of the diffusive flux") of Esmaily and Jia
(`arXiv:2305.12038v4`):

1. The global `P₁` mass matrix `p1MassMatrix`, its explicit tridiagonal entries, symmetry,
   cell-wise coercivity, strict positive definiteness, and invertibility;
2. Unique solvability and linearity of `(w^h, ψ^h) = (w^h, φ^h_{,x})` via
   `IsReconstructedGrad1D` and `reconstructedGradNodes`.

Mass-lumping comparisons, reconstructed weak forms, and Remarks 1–3 are formalized in
`Papers.arxiv_2305_12038.ReconstructedFluxForms` and
`Papers.arxiv_2305_12038.ReconstructedFlux`.

## Main declarations

* `p1MassMatrix`, `p1MassMatrix_def`, `p1MassMatrix_apply`, `p1MassMatrix_symm`,
  `p1MassMatrix_isSymm`, `p1MassMatrix_eq_ite`, `p1MassMatrix_zero_zero`,
  `p1MassMatrix_last_last`, `p1MassMatrix_diag_interior`, `p1MassMatrix_adj`,
  `p1MassMatrix_eq_zero_of_ne`, `p1MassMatrix_quad_eq_sum_cells`, `p1MassMatrix_quad_ge`,
  `p1MassMatrix_posDef`, `p1MassMatrix_isUnit`, `p1MassMatrix_map_ofReal_isUnit`.
* `IsReconstructedGrad1D`, `isReconstructedGrad1D_def`, `isReconstructedGrad1D_iff_mulVec`,
  `p1GradProjRHS_eq_ite`, `reconstructedGradNodes`, `reconstructedGradNodes_def`,
  `reconstructedGradNodes_spec`, `reconstructedGradNodes_unique`,
  `existsUnique_reconstructedGradNodes`, `reconstructedGradNodes_zero`,
  `reconstructedGradNodes_add`, `reconstructedGradNodes_smul`, `reconstructedGradNodes_star`.

## Source correspondence

`main.tex` (Appendix B ):
 (variational `L²` projection of the piecewise-constant diffusive flux onto `P₁`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2305_12038

private lemma sum_univ_eq_pair {N : ℕ} {M : Type*} [AddCommMonoid M]
    (i j : Fin (N + 1)) (hne : i ≠ j) (f : Fin (N + 1) → M)
    (h0 : ∀ k : Fin (N + 1), k ≠ i → k ≠ j → f k = 0) :
    ∑ k : Fin (N + 1), f k = f i + f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, f k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hk; exact h0 k hk.2.1 hk.1
  rw [hrest, add_zero]

/-! ### 1. Global `P₁` Mass Matrix, Entries, and Positive Definiteness -/

section MassMatrix

/-- Global `P₁` mass matrix `M_{AB} = ∫₀^L N_A(x) N_B(x) dx` on the uniform mesh of `[0, L]`
with `N` elements. -/
def p1MassMatrix (L : ℝ) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun A B ↦
    ∫ x in (0 : ℝ)..L, Real.hatBasisFun 0 L N A.1 x * Real.hatBasisFun 0 L N B.1 x

/-- Definitional unfolding of `p1MassMatrix`. -/
theorem p1MassMatrix_def (L : ℝ) (N : ℕ) :
    p1MassMatrix L N = Matrix.of fun A B ↦
      ∫ x in (0 : ℝ)..L, Real.hatBasisFun 0 L N A.1 x * Real.hatBasisFun 0 L N B.1 x := by rfl

/-- Entry formula for `p1MassMatrix`. -/
theorem p1MassMatrix_apply (L : ℝ) (N : ℕ) (A B : Fin (N + 1)) :
    p1MassMatrix L N A B =
      ∫ x in (0 : ℝ)..L, Real.hatBasisFun 0 L N A.1 x * Real.hatBasisFun 0 L N B.1 x := by rfl

/-- Symmetry of entries of `p1MassMatrix`. -/
theorem p1MassMatrix_symm (L : ℝ) (N : ℕ) (A B : Fin (N + 1)) :
    p1MassMatrix L N A B = p1MassMatrix L N B A := by simp only [p1MassMatrix_apply, mul_comm]

/-- `p1MassMatrix L N` is a symmetric matrix. -/
theorem p1MassMatrix_isSymm (L : ℝ) (N : ℕ) : (p1MassMatrix L N).IsSymm := by
  rw [Matrix.IsSymm]; ext A B; exact p1MassMatrix_symm L N B A

private lemma p1MassMatrix_eq_sum_cells {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (A B : Fin (N + 1)) :
    p1MassMatrix L N A B =
      ∑ k ∈ Finset.range N,
        (if (A.1 = k ∧ B.1 = k) ∨ (A.1 = k + 1 ∧ B.1 = k + 1) then (L / N) / 3
         else if (A.1 = k ∧ B.1 = k + 1) ∨ (A.1 = k + 1 ∧ B.1 = k) then (L / N) / 6 else 0) := by
  rw [p1MassMatrix_apply, sum_intervalIntegral_uniformMesh_cells
    (f := fun x ↦ Real.hatBasisFun 0 L N A.1 x * Real.hatBasisFun 0 L N B.1 x) hN
    (fun k _ ↦ ((Real.continuous_hatBasisFun 0 L N A.1).mul
      (Real.continuous_hatBasisFun 0 L N B.1)).intervalIntegrable _ _)]
  exact Finset.sum_congr rfl fun k _ ↦ integral_cell_hatBasisFun_mul hL hN A.1 B.1 k

private lemma p1MassMatrix_adj_lt {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    {A B : Fin (N + 1)} (hAB : A.1 + 1 = B.1) :
    p1MassMatrix L N A B = (1 / 6) * (L / N) := by
  rw [p1MassMatrix_eq_sum_cells hL hN A B, Finset.sum_eq_single A.1]
  · have h1 : ¬ ((A.1 = A.1 ∧ B.1 = A.1) ∨ (A.1 = A.1 + 1 ∧ B.1 = A.1 + 1)) := by omega
    have h2 : (A.1 = A.1 ∧ B.1 = A.1 + 1) ∨ (A.1 = A.1 + 1 ∧ B.1 = A.1) := Or.inl ⟨rfl, hAB.symm⟩
    rw [ite_eq_right h1, ite_eq_left h2]; ring
  · intro k _ hk
    have h1 : ¬ ((A.1 = k ∧ B.1 = k) ∨ (A.1 = k + 1 ∧ B.1 = k + 1)) := by omega
    have h2 : ¬ ((A.1 = k ∧ B.1 = k + 1) ∨ (A.1 = k + 1 ∧ B.1 = k)) := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h

/-- Explicit entries of `p1MassMatrix L N` for all boundary and interior nodes `A, B : Fin (N + 1)`
when `0 < L` and `1 ≤ N`. -/
theorem p1MassMatrix_eq_ite {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (A B : Fin (N + 1)) :
    p1MassMatrix L N A B =
      if A = B then
        if A.1 = 0 ∨ A.1 = N then (1 / 3) * (L / N) else (2 / 3) * (L / N)
      else if A.1 + 1 = B.1 ∨ B.1 + 1 = A.1 then (1 / 6) * (L / N) else 0 := by
  by_cases hAB : A = B
  · subst hAB; rw [ite_eq_left rfl]
    by_cases h0 : A.1 = 0
    · rw [ite_eq_left (Or.inl h0), p1MassMatrix_eq_sum_cells hL hN A A, Finset.sum_eq_single 0]
      · simp [h0]; ring
      · intro k _ hk
        have h1 : ¬ ((A.1 = k ∧ A.1 = k) ∨ (A.1 = k + 1 ∧ A.1 = k + 1)) := by omega
        have h2 : ¬ ((A.1 = k ∧ A.1 = k + 1) ∨ (A.1 = k + 1 ∧ A.1 = k)) := by omega
        rw [ite_eq_right h1, ite_eq_right h2]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
    · by_cases hEnd : A.1 = N
      · rw [ite_eq_left (Or.inr hEnd), p1MassMatrix_eq_sum_cells hL hN A A,
          Finset.sum_eq_single (N - 1)]
        · simp [hEnd, Nat.sub_add_cancel hN]; ring
        · intro k hkMem hk
          have hkLt : k < N := Finset.mem_range.mp hkMem
          have h1 : ¬ ((A.1 = k ∧ A.1 = k) ∨ (A.1 = k + 1 ∧ A.1 = k + 1)) := by omega
          have h2 : ¬ ((A.1 = k ∧ A.1 = k + 1) ∨ (A.1 = k + 1 ∧ A.1 = k)) := by omega
          rw [ite_eq_right h1, ite_eq_right h2]
        · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
      · have hA1 : 1 ≤ A.1 := Nat.pos_of_ne_zero h0
        have hAN : A.1 < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp A.isLt) hEnd
        rw [ite_eq_right (by tauto), p1MassMatrix_apply,
          integral_hatBasisFun_mul hL hN hA1 hAN A, ite_eq_left rfl]
  · rw [ite_eq_right hAB]
    by_cases hAdj1 : A.1 + 1 = B.1
    · rw [ite_eq_left (Or.inl hAdj1)]; exact p1MassMatrix_adj_lt hL hN hAdj1
    · by_cases hAdj2 : B.1 + 1 = A.1
      · rw [ite_eq_left (Or.inr hAdj2), p1MassMatrix_symm]; exact p1MassMatrix_adj_lt hL hN hAdj2
      · rw [ite_eq_right (by tauto), p1MassMatrix_eq_sum_cells hL hN A B]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : A.1 ≠ B.1 := fun h ↦ hAB (Fin.ext h)
        have h1 : ¬ ((A.1 = k ∧ B.1 = k) ∨ (A.1 = k + 1 ∧ B.1 = k + 1)) := by omega
        have h2 : ¬ ((A.1 = k ∧ B.1 = k + 1) ∨ (A.1 = k + 1 ∧ B.1 = k)) := by omega
        rw [ite_eq_right h1, ite_eq_right h2]

/-- Boundary diagonal entry `(0, 0)` of `p1MassMatrix L N` is `(1 / 3) * (L / N)`. -/
@[simp] theorem p1MassMatrix_zero_zero {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) :
    p1MassMatrix L N 0 0 = (1 / 3) * (L / N) := by simp [p1MassMatrix_eq_ite hL hN]

/-- Boundary diagonal entry `(N, N)` of `p1MassMatrix L N` is `(1 / 3) * (L / N)`. -/
@[simp] theorem p1MassMatrix_last_last {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) :
    p1MassMatrix L N (Fin.last N) (Fin.last N) = (1 / 3) * (L / N) := by
  simp [p1MassMatrix_eq_ite hL hN]

/-- Interior diagonal entry `(A, A)` (`1 ≤ A.1 < N`) of `p1MassMatrix L N` is
`(2 / 3) * (L / N)`. -/
theorem p1MassMatrix_diag_interior {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    {A : Fin (N + 1)} (hA1 : 1 ≤ A.1) (hAN : A.1 < N) :
    p1MassMatrix L N A A = (2 / 3) * (L / N) := by
  rw [p1MassMatrix_eq_ite hL hN, ite_eq_left rfl, ite_eq_right (by omega)]

/-- Adjacent off-diagonal entry of `p1MassMatrix L N` is `(1 / 6) * (L / N)`. -/
theorem p1MassMatrix_adj {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    {A B : Fin (N + 1)} (hAdj : A.1 + 1 = B.1 ∨ B.1 + 1 = A.1) :
    p1MassMatrix L N A B = (1 / 6) * (L / N) := by
  have hne : A ≠ B := fun h ↦ by subst h; omega
  rw [p1MassMatrix_eq_ite hL hN, ite_eq_right hne, ite_eq_left hAdj]

/-- Non-adjacent distinct entries of `p1MassMatrix L N` vanish. -/
theorem p1MassMatrix_eq_zero_of_ne {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    {A B : Fin (N + 1)} (hne : A ≠ B) (hnot : ¬ (A.1 + 1 = B.1 ∨ B.1 + 1 = A.1)) :
    p1MassMatrix L N A B = 0 := by
  rw [p1MassMatrix_eq_ite hL hN, ite_eq_right hne, ite_eq_right hnot]

/-- Element-by-element expansion of the `P₁` mass quadratic form:
`vᵀ M v = ∑ k : Fin N, ((L / N) / 3) * (v_k² + v_{k+1}² + v_k v_{k+1})`. -/
theorem p1MassMatrix_quad_eq_sum_cells {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (v : Fin (N + 1) → ℝ) :
    dotProduct v (p1MassMatrix L N *ᵥ v) =
      ∑ k : Fin N,
        ((L / N) / 3) * (v k.castSucc ^ 2 + v k.succ ^ 2 + v k.castSucc * v k.succ) := by
  let cell (A B : Fin (N + 1)) (k : Fin N) : ℝ :=
    if (A.1 = k.1 ∧ B.1 = k.1) ∨ (A.1 = k.1 + 1 ∧ B.1 = k.1 + 1) then (L / N) / 3
    else if (A.1 = k.1 ∧ B.1 = k.1 + 1) ∨ (A.1 = k.1 + 1 ∧ B.1 = k.1) then (L / N) / 6 else 0
  have hdot : dotProduct v (p1MassMatrix L N *ᵥ v) =
      ∑ A : Fin (N + 1), ∑ B : Fin (N + 1), ∑ k : Fin N, v A * cell A B k * v B := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
    rw [p1MassMatrix_eq_sum_cells hL hN A B, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [cell]; ring
  rw [hdot, Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hne : k.castSucc ≠ k.succ := by simp [Fin.ext_iff]
  rw [sum_univ_eq_pair k.castSucc k.succ hne _ fun A hA0 hA1 ↦ Finset.sum_eq_zero fun B _ ↦ by
    have ha0 : A.1 ≠ k.1 := fun h ↦ hA0 (Fin.ext h)
    have ha1 : A.1 ≠ k.1 + 1 := fun h ↦ hA1 (Fin.ext h)
    have h1 : ¬ ((A.1 = k.1 ∧ B.1 = k.1) ∨ (A.1 = k.1 + 1 ∧ B.1 = k.1 + 1)) := by omega
    have h2 : ¬ ((A.1 = k.1 ∧ B.1 = k.1 + 1) ∨ (A.1 = k.1 + 1 ∧ B.1 = k.1)) := by omega
    simp [cell, h1, h2]]
  rw [sum_univ_eq_pair k.castSucc k.succ hne _ fun B hB0 hB1 ↦ by
    have hb0 : B.1 ≠ k.1 := fun h ↦ hB0 (Fin.ext h)
    have hb1 : B.1 ≠ k.1 + 1 := fun h ↦ hB1 (Fin.ext h)
    simp [cell, hb0, hb1]]
  rw [sum_univ_eq_pair k.castSucc k.succ hne _ fun B hB0 hB1 ↦ by
    have hb0 : B.1 ≠ k.1 := fun h ↦ hB0 (Fin.ext h)
    have hb1 : B.1 ≠ k.1 + 1 := fun h ↦ hB1 (Fin.ext h)
    simp [cell, hb0, hb1]]
  simp [cell]; ring

/-- Coercivity lower bound for the `P₁` mass matrix: `((L / N) / 6) * ∑ A, v A ^ 2 ≤ vᵀ M v`
for `0 < L` and `1 ≤ N`. -/
theorem p1MassMatrix_quad_ge {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (v : Fin (N + 1) → ℝ) :
    ((L / N) / 6) * ∑ A : Fin (N + 1), v A ^ 2 ≤ dotProduct v (p1MassMatrix L N *ᵥ v) := by
  have hh : 0 < L / N := div_pos hL (Nat.cast_pos.mpr (by omega))
  rw [p1MassMatrix_quad_eq_sum_cells hL hN v]
  have hsum_cell :
      ((L / N) / 6) * ∑ k : Fin N, (v k.castSucc ^ 2 + v k.succ ^ 2) ≤
        ∑ k : Fin N,
          ((L / N) / 3) * (v k.castSucc ^ 2 + v k.succ ^ 2 + v k.castSucc * v k.succ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ by nlinarith [hh, sq_nonneg (v k.castSucc + v k.succ)]
  have h0 : v 0 ^ 2 ≤ ∑ k : Fin N, v k.castSucc ^ 2 :=
    Finset.single_le_sum (f := fun k : Fin N ↦ v k.castSucc ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero (by omega)⟩ : Fin N))
  have hnodes : ∑ A : Fin (N + 1), v A ^ 2 ≤ ∑ k : Fin N, (v k.castSucc ^ 2 + v k.succ ^ 2) := by
    rw [Fin.sum_univ_succ, Finset.sum_add_distrib]; linarith
  exact (mul_le_mul_of_nonneg_left hnodes (by positivity)).trans hsum_cell

/-- Strict positive definiteness of `p1MassMatrix L N` for `0 < L` and `1 ≤ N`. -/
theorem p1MassMatrix_posDef {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) :
    (p1MassMatrix L N).PosDef := by
  have hh : 0 < L / N := div_pos hL (Nat.cast_pos.mpr (by omega))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; exact p1MassMatrix_isSymm L N
  · intro v hv; obtain ⟨A₀, hA₀⟩ := Function.ne_iff.mp hv
    have hsq : 0 < ∑ A : Fin (N + 1), v A ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hA₀) (Finset.single_le_sum
        (f := fun A : Fin (N + 1) ↦ v A ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ A₀))
    simpa only [star_trivial] using
      lt_of_lt_of_le (mul_pos (by positivity) hsq) (p1MassMatrix_quad_ge hL hN v)

/-- Invertibility of the real mass matrix `p1MassMatrix L N` for `0 < L` and `1 ≤ N`. -/
theorem p1MassMatrix_isUnit {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) :
    IsUnit (p1MassMatrix L N) := (p1MassMatrix_posDef hL hN).isUnit

/-- Invertibility of the complexified mass matrix `(p1MassMatrix L N).map Complex.ofReal` for
`0 < L` and `1 ≤ N`. -/
theorem p1MassMatrix_map_ofReal_isUnit {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) :
    IsUnit ((p1MassMatrix L N).map Complex.ofReal) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet_pos : 0 < (p1MassMatrix L N).det := (p1MassMatrix_posDef hL hN).det_pos
  rw [show ((p1MassMatrix L N).map Complex.ofReal).det = ((p1MassMatrix L N).det : ℂ) from
    (RingHom.map_det Complex.ofRealHom (p1MassMatrix L N)).symm]
  exact Ne.isUnit (Complex.ofReal_ne_zero.mpr hdet_pos.ne')

end MassMatrix

/-! ### 2. `L²` Projection of `φ^h_{,x}` onto `P₁` Mesh Nodes -/

section FluxProjection

/-- Variational `L²`-projection predicate: `Ψ` represents the reconstructed nodal gradient
`ψ^h` of `p1Eval L N U` iff `(w^h, ψ^h) = (w^h, φ^h_{,x})` for all `P₁` test vectors `w`. -/
def IsReconstructedGrad1D (L : ℝ) (N : ℕ) (U Ψ : Fin (N + 1) → ℂ) : Prop :=
  ∀ w : Fin (N + 1) → ℂ,
    inner1D L (p1Eval L N w) (p1Eval L N Ψ) = inner1D L (p1Eval L N w) (p1Deriv L N U)

/-- Definitional unfolding of `IsReconstructedGrad1D`. -/
theorem isReconstructedGrad1D_def (L : ℝ) (N : ℕ) (U Ψ : Fin (N + 1) → ℂ) :
    IsReconstructedGrad1D L N U Ψ ↔
      ∀ w : Fin (N + 1) → ℂ,
        inner1D L (p1Eval L N w) (p1Eval L N Ψ) = inner1D L (p1Eval L N w) (p1Deriv L N U) :=
  Iff.rfl

private lemma inner1D_p1_sum_local {L : ℝ} {N : ℕ} (f g : ℕ → ℝ → ℝ)
    (hfg : ∀ A B : ℕ, IntervalIntegrable (fun x ↦ f A x * g B x) volume 0 L)
    (w U : Fin (N + 1) → ℂ) :
    inner1D L (fun x ↦ ∑ A : Fin (N + 1), w A * (f A.1 x : ℂ))
      (fun x ↦ ∑ B : Fin (N + 1), U B * (g B.1 x : ℂ)) =
      ∑ A : Fin (N + 1), w A * ∑ B : Fin (N + 1),
        ((∫ x in (0 : ℝ)..L, f A.1 x * g B.1 x : ℝ) : ℂ) * U B := by
  have hint : ∀ A B : Fin (N + 1), IntervalIntegrable
      (fun x ↦ w A * (f A.1 x : ℂ) * (U B * (g B.1 x : ℂ))) volume 0 L := fun A B ↦ by
    rw [show (fun x ↦ w A * (f A.1 x : ℂ) * (U B * (g B.1 x : ℂ))) =
        fun x ↦ (w A * U B) * ((f A.1 x * g B.1 x : ℝ) : ℂ) by ext x; push_cast; ring]
    exact ⟨(Complex.ofRealCLM.integrable_comp (hfg A.1 B.1).1).const_mul _,
      (Complex.ofRealCLM.integrable_comp (hfg A.1 B.1).2).const_mul _⟩
  rw [inner1D_def]; simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (f := fun A x ↦
      ∑ B : Fin (N + 1), w A * (f A.1 x : ℂ) * (U B * (g B.1 x : ℂ))) fun A _ ↦ by
    have hfun : (fun x ↦ ∑ B : Fin (N + 1), w A * (f A.1 x : ℂ) * (U B * (g B.1 x : ℂ))) =
        ∑ B : Fin (N + 1), fun x ↦ w A * (f A.1 x : ℂ) * (U B * (g B.1 x : ℂ)) := by ext x; simp
    rw [hfun]; exact IntervalIntegrable.sum Finset.univ fun B _ ↦ hint A B]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum
      (f := fun B x ↦ w A * (f A.1 x : ℂ) * (U B * (g B.1 x : ℂ))) fun B _ ↦ hint A B]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [show (fun x ↦ w A * (f A.1 x : ℂ) * (U B * (g B.1 x : ℂ))) =
      fun x ↦ (w A * U B) * ((f A.1 x * g B.1 x : ℝ) : ℂ) by ext x; push_cast; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]; ring

private lemma inner1D_p1Eval_eq_dotProduct (L : ℝ) (N : ℕ) (w Ψ : Fin (N + 1) → ℂ) :
    inner1D L (p1Eval L N w) (p1Eval L N Ψ) =
      dotProduct w (((p1MassMatrix L N).map Complex.ofReal) *ᵥ Ψ) := by
  have hsum := inner1D_p1_sum_local (L := L) (N := N) (Real.hatBasisFun 0 L N)
    (Real.hatBasisFun 0 L N) (fun A B ↦ ((Real.continuous_hatBasisFun 0 L N A).mul
      (Real.continuous_hatBasisFun 0 L N B)).intervalIntegrable 0 L) w Ψ
  rw [show p1Eval L N w = fun x ↦ ∑ A : Fin (N + 1), w A * (Real.hatBasisFun 0 L N A.1 x : ℂ) from
      funext (p1Eval_def L N w),
    show p1Eval L N Ψ = fun x ↦ ∑ B : Fin (N + 1), Ψ B * (Real.hatBasisFun 0 L N B.1 x : ℂ) from
      funext (p1Eval_def L N Ψ), hsum]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, p1MassMatrix_apply]

private lemma inner1D_p1Eval_p1Deriv_eq_dotProduct {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (w U : Fin (N + 1) → ℂ) :
    inner1D L (p1Eval L N w) (p1Deriv L N U) =
      dotProduct w (fun A ↦ ∑ B : Fin (N + 1),
        ((∫ x in (0 : ℝ)..L,
          Real.hatBasisFun 0 L N A.1 x * hatDeriv L N B.1 x : ℝ) : ℂ) * U B) := by
  have hsum := inner1D_p1_sum_local (L := L) (N := N) (Real.hatBasisFun 0 L N) (hatDeriv L N)
    (fun A B ↦ intervalIntegrable_hatBasisFun_mul_hatDeriv hL hN A B) w U
  rw [show p1Eval L N w = fun x ↦ ∑ A : Fin (N + 1), w A * (Real.hatBasisFun 0 L N A.1 x : ℂ) from
      funext (p1Eval_def L N w),
    show p1Deriv L N U = fun x ↦ ∑ B : Fin (N + 1), U B * (hatDeriv L N B.1 x : ℂ) from
      funext (p1Deriv_def L N U), hsum]; rfl

/-- Equivalence between `IsReconstructedGrad1D L N U Ψ` and the linear mass system
`M *ᵥ Ψ = b(U)` when `0 < L` and `1 ≤ N`. -/
theorem isReconstructedGrad1D_iff_mulVec {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (U Ψ : Fin (N + 1) → ℂ) :
    IsReconstructedGrad1D L N U Ψ ↔
      ((p1MassMatrix L N).map Complex.ofReal) *ᵥ Ψ =
        fun A ↦ ∑ B : Fin (N + 1),
          ((∫ x in (0 : ℝ)..L,
            Real.hatBasisFun 0 L N A.1 x * hatDeriv L N B.1 x : ℝ) : ℂ) * U B := by
  rw [isReconstructedGrad1D_def]
  simp_rw [inner1D_p1Eval_eq_dotProduct, inner1D_p1Eval_p1Deriv_eq_dotProduct hL hN]
  refine ⟨fun h ↦ funext fun A ↦ ?_, fun h w ↦ by rw [h]⟩
  simpa [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul] using h (Pi.single A 1)

private lemma integral_hatBasisFun_mul_hatDeriv_end {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (A : ℕ) {k : ℕ} (hk : k < N) (hcell : ∀ m : ℕ, m < N → ((A = m ∨ A = m + 1) ↔ m = k))
    (B : ℕ) :
    ∫ x in (0 : ℝ)..L, Real.hatBasisFun 0 L N A x * hatDeriv L N B x =
      if B = k + 1 then (1 : ℝ) / 2 else if B = k then -((1 : ℝ) / 2) else 0 := by
  rw [sum_intervalIntegral_uniformMesh_cells
    (f := fun x ↦ Real.hatBasisFun 0 L N A x * hatDeriv L N B x) hN
    (fun m _ ↦ intervalIntegrable_hatBasisFun_mul_hatDeriv_cell hL hN A B m)]
  simp_rw [integral_cell_hatBasisFun_mul_hatDeriv hL hN A B]
  rw [Finset.sum_eq_single k]
  · have hk_cell : A = k ∨ A = k + 1 := (hcell k hk).mpr rfl; simp [hk_cell]
  · intro m hm hmk
    have hnot : ¬ (A = m ∨ A = m + 1) := fun h ↦ hmk ((hcell m (Finset.mem_range.mp hm)).mp h)
    simp [hnot]
  · exact fun h ↦ absurd (Finset.mem_range.mpr hk) h

/-- Explicit nodal formula for the right-hand side `(N_A, φ^h_{,x})` across all boundary and
interior nodes `A : Fin (N + 1)` when `0 < L` and `1 ≤ N`. -/
theorem p1GradProjRHS_eq_ite {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (U : Fin (N + 1) → ℂ) (A : Fin (N + 1)) :
    (∑ B : Fin (N + 1),
      ((∫ x in (0 : ℝ)..L,
        Real.hatBasisFun 0 L N A.1 x * hatDeriv L N B.1 x : ℝ) : ℂ) * U B) =
      if _h0 : A.1 = 0 then (U ⟨1, by omega⟩ - U 0) / 2
      else if _hEnd : A.1 = N then (U ⟨N, by omega⟩ - U ⟨N - 1, by omega⟩) / 2
      else (U ⟨A.1 + 1, by omega⟩ - U ⟨A.1 - 1, by omega⟩) / 2 := by
  split_ifs with h0 hEnd
  · have hint := fun B : Fin (N + 1) ↦ integral_hatBasisFun_mul_hatDeriv_end hL hN A.1
      (k := 0) (by omega) (fun m _ ↦ by omega) B.1
    simp_rw [hint]
    let i0 : Fin (N + 1) := 0; let i1 : Fin (N + 1) := ⟨1, by omega⟩
    rw [sum_univ_eq_pair i0 i1 (by simp [i0, i1, Fin.ext_iff]) _ fun B hB0 hB1 ↦ by
      have hb0 : B.1 ≠ 0 := fun h ↦ hB0 (Fin.ext h)
      have hb1 : B.1 ≠ 1 := fun h ↦ hB1 (Fin.ext h)
      simp [hb0, hb1]]
    simp [i0, i1]; ring
  · have hint := fun B : Fin (N + 1) ↦ integral_hatBasisFun_mul_hatDeriv_end hL hN A.1
      (k := N - 1) (Nat.sub_lt hN zero_lt_one) (fun m hm ↦ by omega) B.1
    simp_rw [hint, Nat.sub_add_cancel hN]
    let im : Fin (N + 1) := ⟨N - 1, by omega⟩; let iN : Fin (N + 1) := ⟨N, by omega⟩
    rw [sum_univ_eq_pair im iN (by simp [im, iN, Fin.ext_iff]; omega) _ fun B hBm hBN ↦ by
      have hbm : B.1 ≠ N - 1 := fun h ↦ hBm (Fin.ext h)
      have hbN : B.1 ≠ N := fun h ↦ hBN (Fin.ext h)
      simp [hbm, hbN]]
    simp [im, iN, show N - 1 ≠ N by omega]; ring
  · have hA1 : 1 ≤ A.1 := Nat.pos_of_ne_zero h0
    have hAN : A.1 < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp A.isLt) hEnd
    let im : Fin (N + 1) := ⟨A.1 - 1, by omega⟩; let ip : Fin (N + 1) := ⟨A.1 + 1, by omega⟩
    simp_rw [integral_hatBasisFun_mul_hatDeriv hL hN hA1 hAN]
    rw [sum_univ_eq_pair im ip (by simp [im, ip, Fin.ext_iff]) _ fun B hBm hBp ↦ by
      have hbm : B.1 ≠ A.1 - 1 := fun h ↦ hBm (Fin.ext h)
      have hbp : B.1 ≠ A.1 + 1 := fun h ↦ hBp (Fin.ext h)
      simp [hbp, show ¬ (B.1 + 1 = A.1) by omega]]
    simp [im, ip, Nat.sub_add_cancel hA1, show A.1 - 1 ≠ A.1 + 1 by omega]; ring

/-- Explicit reconstructed gradient nodal vector `Ψ = M⁻¹ b(U)` solving the `L²` gradient
projection system. -/
def reconstructedGradNodes (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) : Fin (N + 1) → ℂ :=
  ((p1MassMatrix L N).map Complex.ofReal)⁻¹ *ᵥ
    fun A ↦ ∑ B : Fin (N + 1),
      ((∫ x in (0 : ℝ)..L,
        Real.hatBasisFun 0 L N A.1 x * hatDeriv L N B.1 x : ℝ) : ℂ) * U B

/-- Definitional unfolding of `reconstructedGradNodes`. -/
theorem reconstructedGradNodes_def (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) :
    reconstructedGradNodes L N U =
      ((p1MassMatrix L N).map Complex.ofReal)⁻¹ *ᵥ
        fun A ↦ ∑ B : Fin (N + 1),
          ((∫ x in (0 : ℝ)..L,
            Real.hatBasisFun 0 L N A.1 x * hatDeriv L N B.1 x : ℝ) : ℂ) * U B := by rfl

/-- `reconstructedGradNodes L N U` solves `IsReconstructedGrad1D L N U` when `0 < L` and
`1 ≤ N`. -/
theorem reconstructedGradNodes_spec {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (U : Fin (N + 1) → ℂ) :
    IsReconstructedGrad1D L N U (reconstructedGradNodes L N U) := by
  rw [isReconstructedGrad1D_iff_mulVec hL hN, reconstructedGradNodes_def, Matrix.mulVec_mulVec]
  have hunit := p1MassMatrix_map_ofReal_isUnit hL hN
  rw [Matrix.isUnit_iff_isUnit_det] at hunit
  rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Uniqueness of the reconstructed gradient nodal vector: any `Ψ` satisfying
`IsReconstructedGrad1D L N U Ψ` equals `reconstructedGradNodes L N U` when `0 < L` and `1 ≤ N`. -/
theorem reconstructedGradNodes_unique {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    {U Ψ : Fin (N + 1) → ℂ} (hΨ : IsReconstructedGrad1D L N U Ψ) :
    Ψ = reconstructedGradNodes L N U := by
  rw [isReconstructedGrad1D_iff_mulVec hL hN] at hΨ
  rw [reconstructedGradNodes_def, ← hΨ, Matrix.mulVec_mulVec]
  have hunit := p1MassMatrix_map_ofReal_isUnit hL hN
  rw [Matrix.isUnit_iff_isUnit_det] at hunit
  rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-- Existence and uniqueness of the reconstructed gradient nodal vector solving
`IsReconstructedGrad1D L N U` when `0 < L` and `1 ≤ N`. -/
theorem existsUnique_reconstructedGradNodes {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (U : Fin (N + 1) → ℂ) :
    ∃! Ψ : Fin (N + 1) → ℂ, IsReconstructedGrad1D L N U Ψ :=
  ⟨reconstructedGradNodes L N U, reconstructedGradNodes_spec hL hN U,
    fun _ hΨ ↦ reconstructedGradNodes_unique hL hN hΨ⟩

/-- Reconstructed nodal gradient of the zero nodal vector vanishes. -/
@[simp, grind =]
theorem reconstructedGradNodes_zero (L : ℝ) (N : ℕ) : reconstructedGradNodes L N 0 = 0 := by
  rw [reconstructedGradNodes_def]
  have hz : (fun A : Fin (N + 1) ↦ ∑ B : Fin (N + 1),
      ((∫ x in (0 : ℝ)..L,
        Real.hatBasisFun 0 L N A.1 x * hatDeriv L N B.1 x : ℝ) : ℂ) * (0 : Fin (N + 1) → ℂ) B) =
      0 := by ext A; simp
  rw [hz, Matrix.mulVec_zero]

/-- Additivity of `reconstructedGradNodes` in `U`. -/
@[simp, grind =]
theorem reconstructedGradNodes_add (L : ℝ) (N : ℕ) (U V : Fin (N + 1) → ℂ) :
    reconstructedGradNodes L N (U + V) =
      reconstructedGradNodes L N U + reconstructedGradNodes L N V := by
  rw [reconstructedGradNodes_def, reconstructedGradNodes_def, reconstructedGradNodes_def,
    ← Matrix.mulVec_add]
  congr 1; ext A; simp [mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `reconstructedGradNodes` in `U`. -/
@[simp, grind =]
theorem reconstructedGradNodes_smul (L : ℝ) (N : ℕ) (c : ℂ) (U : Fin (N + 1) → ℂ) :
    reconstructedGradNodes L N (c • U) = c • reconstructedGradNodes L N U := by
  rw [reconstructedGradNodes_def, reconstructedGradNodes_def, ← Matrix.mulVec_smul]
  congr 1; ext A; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ ↦ by ring

private lemma map_ofReal_inv {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    (M.map Complex.ofReal)⁻¹ = M⁻¹.map Complex.ofReal := by
  by_cases hdet : IsUnit M.det
  · refine Matrix.inv_eq_left_inv ?_
    ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply]
    have hmul : (∑ k : n, (M⁻¹ i k : ℂ) * (M k j : ℂ)) = (((M⁻¹ * M) i j : ℝ) : ℂ) := by
      simp [Matrix.mul_apply]
    rw [hmul, Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply]; split_ifs <;> simp
  · have hdetC : ¬ IsUnit (M.map Complex.ofReal).det := by
      have hdet_eq : (M.map Complex.ofReal).det = (M.det : ℂ) :=
        (RingHom.map_det Complex.ofRealHom M).symm
      rw [hdet_eq, isUnit_iff_ne_zero, Complex.ofReal_ne_zero, ← isUnit_iff_ne_zero]; exact hdet
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet, Matrix.nonsing_inv_apply_not_isUnit _ hdetC]
    ext i j; simp

/-- Complex conjugation commutes with `reconstructedGradNodes`. -/
@[simp, grind =]
theorem reconstructedGradNodes_star (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) :
    reconstructedGradNodes L N (star U) = star (reconstructedGradNodes L N U) := by
  rw [reconstructedGradNodes_def, reconstructedGradNodes_def, map_ofReal_inv]
  ext A; simp [Matrix.mulVec, dotProduct]

end FluxProjection

end Papers.arxiv_2305_12038

end
