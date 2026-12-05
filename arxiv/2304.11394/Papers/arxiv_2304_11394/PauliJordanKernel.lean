module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Feng, "Spin Statistics and Field
   Equations for any Spin", arXiv:2304.11394 (v1), https://arxiv.org/abs/2304.11394v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2304_11394.CausalityAnalysis
public import Papers.arxiv_2304_11394.LorentzMeasure
public import Papers.arxiv_2304_11394.Spacetime

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Distributional Pauli–Jordan Kernels, Poincaré Invariance, and Schwartz Operators

This module formalizes the `SU(2)` transitivity onto the `e₃`-axis, the distributional
Pauli–Jordan kernels `pauliJordanPos`, `pauliJordanNeg`, and `pauliJordan` on four-dimensional
Schwartz space `𝓢(EuclideanSpace ℝ (Fin 4), ℂ)`, their Poincaré invariance under
`poincareSchwartz`, and the formal adjoint covariant polynomial differential operators
`schwartzEvalAdjDiffOp` (preserving support and multiplying mass-shell Fourier pairings).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `exists_su2_mulVec_spatial_eq_norm_e3`, `exists_su2_lorentzMatrix_spacelike_e3`: `SU(2)` rotation
  of any spatial 3-vector onto the positive `e₃`-axis and of any spacelike 4-vector into the
  `(0, 3)`-plane with `|z⁰| < z³`.
* `pauliJordanPos`, `pauliJordanNeg`, `pauliJordan`, `poincareSchwartz`,
  `spacetimePosWavePairing_poincare`, `spacetimeNegWavePairing_poincare`,
  `pauliJordanPos_poincare`, `pauliJordan_poincare`: the distributional Pauli–Jordan kernels and
  their Poincaré invariance.
* `schwartzPartialDeriv`, `schwartzAdjointCovMomOp`, `schwartzMonomialAdjOp`,
  `schwartzEvalAdjDiffOp`, `tsupport_schwartzEvalAdjDiffOp_subset`,
  `spacetimePosWavePairing_schwartzEvalAdjDiffOp`, `spacetimeNegWavePairing_schwartzEvalAdjDiffOp`:
  covariant differential operators on 4D Schwartz space.

## Source correspondence

* `main.tex` (`arXiv:2304.11394v1`):
  * Section 1 (`L148–L212`): Poincaré transformation of quantum fields and microscopic causality.
  * Section 3 (`L607–L642`): Lorentz transformation of commutators and equal-time reduction.
-/

public section

noncomputable section

open Matrix Complex MeasureTheory Filter Topology Real TauCeti
open scoped FourierTransform SchwartzMap LineDeriv RealInnerProductSpace

namespace Papers.arxiv_2304_11394

/-! ### 1. `SU(2)` Transitivity and Spacelike Reduction to the `(0, 3)`-Plane -/

private theorem su2_torusExp_rotate_xy (v : Fin 3 → ℝ) :
    ∃ U₁ : TauCeti.SU2,
      TauCeti.SU2.toSO3 U₁ *ᵥ v =
        ![Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2), 0, v 2] := by
  let α : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
  by_cases hα : α = 0
  · refine ⟨1, ?_⟩
    have h0 : v 0 = 0 := by simpa [α] using congrArg Complex.re hα
    have h1 : v 1 = 0 := by simpa [α] using congrArg Complex.im hα
    rw [map_one, OneMemClass.coe_one, Matrix.one_mulVec]
    ext i; fin_cases i <;> simp [h0, h1]
  · let θ : ℝ := α.arg / 2
    refine ⟨TauCeti.SU2.torusExp θ, ?_⟩
    apply pauli_injective
    rw [TauCeti.SU2.coe_toSO3, pauli_pauliRotation_mulVec]
    have hcoe : (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup
        (TauCeti.SU2.torusExp θ) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![Complex.exp (θ * Complex.I), Complex.exp (-(θ * Complex.I))] := by
      simp [Submonoid.coe_inclusion, TauCeti.SU2.coe_torusExp]
    have hstar : star (Matrix.diagonal ![Complex.exp (θ * Complex.I),
          Complex.exp (-(θ * Complex.I))]) =
        Matrix.diagonal ![Complex.exp (-(θ * Complex.I)), Complex.exp (θ * Complex.I)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, ← Complex.exp_conj]
    have hnorm : ‖α‖ = Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1
      simp only [α, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      ring
    have hexp_neg : Complex.exp (-(θ * Complex.I)) * Complex.exp (-(θ * Complex.I)) * α =
        (‖α‖ : ℂ) := by
      rw [← Complex.exp_add]
      have harg2 : -(θ * Complex.I) + -(θ * Complex.I) = -(α.arg * Complex.I) := by
        simp only [θ]; push_cast; ring
      rw [harg2]
      calc Complex.exp (-(α.arg * Complex.I)) * α
          = Complex.exp (-(α.arg * Complex.I)) *
              ((‖α‖ : ℂ) * Complex.exp (α.arg * Complex.I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I]
        _ = (‖α‖ : ℂ) * (Complex.exp (-(α.arg * Complex.I)) * Complex.exp (α.arg * Complex.I)) := by
            ring
        _ = (‖α‖ : ℂ) := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hexp_pos : Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I) *
        ((v 0 : ℂ) - (v 1 : ℂ) * Complex.I) = (‖α‖ : ℂ) := by
      have hconj : star α = (v 0 : ℂ) - (v 1 : ℂ) * Complex.I := by
        simp [α, sub_eq_add_neg]
      have hst := congrArg star hexp_neg
      rw [star_mul, star_mul, hconj, Complex.star_def, Complex.conj_ofReal] at hst
      have hst' : (starRingEnd ℂ) (Complex.exp (-(θ * Complex.I))) =
          Complex.exp (θ * Complex.I) := by
        simp [← Complex.exp_conj]
      rw [hst'] at hst
      calc Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I) *
              ((v 0 : ℂ) - (v 1 : ℂ) * Complex.I)
          = ((v 0 : ℂ) - (v 1 : ℂ) * Complex.I) *
              (Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I)) := by ring
        _ = (‖α‖ : ℂ) := hst
    have hunit : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [hcoe, hstar]
    ext i j
    have hw0 : (![Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2), 0, v 2] : Fin 3 → ℝ) 0 =
        Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2) := rfl
    have hw1 : (![Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2), 0, v 2] : Fin 3 → ℝ) 1 = 0 := rfl
    have hw2 : (![Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2), 0, v 2] : Fin 3 → ℝ) 2 = v 2 := rfl
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne, ne_eq, Fin.zero_eta, Fin.mk_one, zero_ne_one, not_false_eq_true,
        one_ne_zero, zero_mul, mul_zero, add_zero, zero_add, pauli_apply, hw0, hw1, hw2,
        Complex.ofReal_zero, sub_zero]
    · calc Complex.exp (θ * Complex.I) * (v 2 : ℂ) * Complex.exp (-(θ * Complex.I))
          = (v 2 : ℂ) * (Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I))) := by ring
        _ = (v 2 : ℂ) := by rw [hunit, mul_one]
    · calc Complex.exp (θ * Complex.I) * ((v 0 : ℂ) - (v 1 : ℂ) * Complex.I) *
              Complex.exp (θ * Complex.I)
          = Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I) *
              ((v 0 : ℂ) - (v 1 : ℂ) * Complex.I) := by ring
        _ = (‖α‖ : ℂ) := hexp_pos
        _ = (Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2) : ℂ) := by rw [hnorm]
    · calc Complex.exp (-(θ * Complex.I)) * ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) *
              Complex.exp (-(θ * Complex.I))
          = Complex.exp (-(θ * Complex.I)) * Complex.exp (-(θ * Complex.I)) * α := by
            simp only [α]; ring
        _ = (‖α‖ : ℂ) := hexp_neg
        _ = (Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2) : ℂ) := by rw [hnorm]
    · calc Complex.exp (-(θ * Complex.I)) * -(v 2 : ℂ) * Complex.exp (θ * Complex.I)
          = -(v 2 : ℂ) * (Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I))) := by ring
        _ = -(v 2 : ℂ) := by rw [hunit, mul_one]

private theorem su2_rotate_xz_to_e3 {ρ z : ℝ} (hρ : 0 ≤ ρ) :
    ∃ U₂ : TauCeti.SU2,
      TauCeti.SU2.toSO3 U₂ *ᵥ ![ρ, 0, z] = ![0, 0, Real.sqrt (ρ ^ 2 + z ^ 2)] := by
  let r : ℝ := Real.sqrt (ρ ^ 2 + z ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = ρ ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hr0 : r = 0
  · refine ⟨1, ?_⟩
    have hsum0 : ρ ^ 2 + z ^ 2 = 0 := by rw [← hr2, hr0]; norm_num
    have hρ0 : ρ = 0 := by nlinarith [sq_nonneg ρ, sq_nonneg z]
    have hz0 : z = 0 := by nlinarith [sq_nonneg ρ, sq_nonneg z]
    rw [map_one, OneMemClass.coe_one, Matrix.one_mulVec]
    ext i; fin_cases i <;> simp [hρ0, hz0]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    by_cases hrz : r + z = 0
    · have hz_eq : z = -r := by linarith
      have hρ2 : ρ ^ 2 = 0 := by nlinarith [hr2, hz_eq]
      have hρ0 : ρ = 0 := sq_eq_zero_iff.mp hρ2
      let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
      have hJ_mem : J ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
        rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
        refine ⟨?_, ?_⟩
        · ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [J, Matrix.det_fin_two]
      refine ⟨⟨J, hJ_mem⟩, ?_⟩
      apply pauli_injective
      rw [TauCeti.SU2.coe_toSO3, pauli_pauliRotation_mulVec]
      have hJcoe : (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup
          ⟨J, hJ_mem⟩ : Matrix (Fin 2) (Fin 2) ℂ) = J := rfl
      have hJstar : star J = !![0, -1; 1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.star_apply]
      have hrt : Real.sqrt (0 ^ 2 + (-r) ^ 2) = r := by
        rw [zero_pow two_ne_zero, zero_add, neg_sq, Real.sqrt_sq hr_nn]
      have hv2 : (![0, 0, -r] : Fin 3 → ℝ) 2 = -r := rfl
      have hw2 : (![0, 0, r] : Fin 3 → ℝ) 2 = r := rfl
      rw [hJcoe, hJstar, hρ0, hz_eq, hrt]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [J, pauli_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, hv2, hw2,
          Complex.ofReal_zero, Complex.ofReal_neg] <;>
        ring
    · have hrz_pos : 0 < r + z := by
        have hle : |z| ≤ r := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ρ])
        have hnn : 0 ≤ r + z := by linarith [neg_abs_le z]
        exact lt_of_le_of_ne hnn (Ne.symm hrz)
      let c : ℝ := Real.sqrt ((r + z) / (2 * r))
      let s : ℝ := ρ / Real.sqrt (2 * r * (r + z))
      have hden_pos : 0 < 2 * r * (r + z) := by positivity
      have hc2 : c ^ 2 = (r + z) / (2 * r) := Real.sq_sqrt (by positivity)
      have hs2 : s ^ 2 = ρ ^ 2 / (2 * r * (r + z)) := by
        dsimp only [s]; rw [div_pow, Real.sq_sqrt hden_pos.le]
      have hcs1 : c ^ 2 + s ^ 2 = 1 := by
        rw [hc2, hs2]
        have hρ2 : ρ ^ 2 = (r - z) * (r + z) := by linarith [hr2]
        rw [hρ2]; field_simp [hr_pos.ne', hrz_pos.ne']; ring
      have hcs_diff : c ^ 2 - s ^ 2 = z / r := by
        rw [hc2, hs2]
        have hρ2 : ρ ^ 2 = (r - z) * (r + z) := by linarith [hr2]
        rw [hρ2]; field_simp [hr_pos.ne', hrz_pos.ne']; ring
      have h2cs : 2 * c * s = ρ / r := by
        dsimp only [c, s]
        have hmul_den : Real.sqrt ((r + z) / (2 * r)) * (ρ / Real.sqrt (2 * r * (r + z))) =
            ρ * Real.sqrt ((r + z) / (2 * r)) / Real.sqrt (2 * r * (r + z)) := by ring
        have hsq_eq : Real.sqrt (2 * r * (r + z)) = Real.sqrt (2 * r) * Real.sqrt (r + z) :=
          Real.sqrt_mul (by positivity) (r + z)
        have hsq_div : Real.sqrt ((r + z) / (2 * r)) = Real.sqrt (r + z) / Real.sqrt (2 * r) :=
          Real.sqrt_div hrz_pos.le (2 * r)
        rw [mul_assoc, hmul_den, hsq_eq, hsq_div]
        have hsq1 : Real.sqrt (2 * r) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hsq2 : Real.sqrt (r + z) ≠ 0 := (Real.sqrt_pos.mpr hrz_pos).ne'
        have h2r : Real.sqrt (2 * r) * Real.sqrt (2 * r) = 2 * r :=
          Real.mul_self_sqrt (by positivity)
        calc 2 * (ρ * (Real.sqrt (r + z) / Real.sqrt (2 * r)) /
                (Real.sqrt (2 * r) * Real.sqrt (r + z)))
            = 2 * ρ / (Real.sqrt (2 * r) * Real.sqrt (2 * r)) := by
              field_simp [hsq1, hsq2]
          _ = 2 * ρ / (2 * r) := by rw [h2r]
          _ = ρ / r := by field_simp [hr_pos.ne']
      let M : Matrix (Fin 2) (Fin 2) ℂ := !![(c : ℂ), (s : ℂ); -(s : ℂ), (c : ℂ)]
      have hM_mem : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
        rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
        refine ⟨?_, ?_⟩
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
              Matrix.star_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
              not_false_eq_true, Complex.star_def, map_neg, Complex.conj_ofReal, mul_neg]
          · calc _ = ((c ^ 2 + s ^ 2 : ℝ) : ℂ) := by push_cast; ring
              _ = 1 := by rw [hcs1, Complex.ofReal_one]
          · ring
          · ring
          · calc _ = ((c ^ 2 + s ^ 2 : ℝ) : ℂ) := by push_cast; ring
              _ = 1 := by rw [hcs1, Complex.ofReal_one]
        · simp only [M, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          have hcsC : (c : ℂ) * (c : ℂ) - (s : ℂ) * -(s : ℂ) = ((c ^ 2 + s ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [hcsC, hcs1, Complex.ofReal_one]
      refine ⟨⟨M, hM_mem⟩, ?_⟩
      apply pauli_injective
      rw [TauCeti.SU2.coe_toSO3, pauli_pauliRotation_mulVec]
      have hcoe : (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup
          ⟨M, hM_mem⟩ : Matrix (Fin 2) (Fin 2) ℂ) = M := rfl
      have hstar : star M = !![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.star_apply]
      rw [hcoe, hstar]
      have heq00 : ((c ^ 2 - s ^ 2) * z + 2 * c * s * ρ : ℝ) = r := by
        rw [hcs_diff, h2cs]
        have hz2 : z / r * z + ρ / r * ρ = (ρ ^ 2 + z ^ 2) / r := by
          field_simp [hr_pos.ne']; ring
        rw [hz2, ← hr2]
        field_simp [hr_pos.ne']
      have heq10 : ((c ^ 2 - s ^ 2) * ρ - 2 * c * s * z : ℝ) = 0 := by
        rw [hcs_diff, h2cs]; ring
      have hv0 : (![ρ, 0, z] : Fin 3 → ℝ) 0 = ρ := rfl
      have hv1 : (![ρ, 0, z] : Fin 3 → ℝ) 1 = 0 := rfl
      have hv2 : (![ρ, 0, z] : Fin 3 → ℝ) 2 = z := rfl
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [M, pauli_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hv0, hv1, hv2,
          Complex.ofReal_zero, zero_mul, add_zero, sub_zero]
      · calc _ = (((c ^ 2 - s ^ 2) * z + 2 * c * s * ρ : ℝ) : ℂ) := by push_cast; ring
          _ = (r : ℂ) := by rw [heq00]
      · calc _ = (((c ^ 2 - s ^ 2) * ρ - 2 * c * s * z : ℝ) : ℂ) := by push_cast; ring
          _ = 0 := by rw [heq10, Complex.ofReal_zero]
      · calc _ = (((c ^ 2 - s ^ 2) * ρ - 2 * c * s * z : ℝ) : ℂ) := by push_cast; ring
          _ = 0 := by rw [heq10, Complex.ofReal_zero]
      · calc _ = -(((c ^ 2 - s ^ 2) * z + 2 * c * s * ρ : ℝ) : ℂ) := by push_cast; ring
          _ = -(r : ℂ) := by rw [heq00]

/-- Any spatial 3-vector `v : Fin 3 → ℝ` can be rotated onto `![0, 0, √(v ⬝ᵥ v)]` by an element
of `SU(2)`. -/
theorem exists_su2_mulVec_spatial_eq_norm_e3 (v : Fin 3 → ℝ) :
    ∃ U : TauCeti.SU2, TauCeti.SU2.toSO3 U *ᵥ v = ![0, 0, Real.sqrt (v ⬝ᵥ v)] := by
  obtain ⟨U₁, hU₁⟩ := su2_torusExp_rotate_xy v
  let ρ : ℝ := Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2)
  obtain ⟨U₂, hU₂⟩ := su2_rotate_xz_to_e3 (ρ := ρ) (z := v 2) (Real.sqrt_nonneg _)
  refine ⟨U₂ * U₁, ?_⟩
  rw [map_mul, MulMemClass.coe_mul, ← Matrix.mulVec_mulVec, hU₁, hU₂]
  ext i; fin_cases i
  · rfl
  · rfl
  · change Real.sqrt (ρ ^ 2 + v 2 ^ 2) = Real.sqrt (v ⬝ᵥ v)
    rw [Real.sq_sqrt (by positivity), dotProduct, Fin.sum_univ_three]
    congr 1; ring

/-- Any spacelike four-vector `z` can be rotated by `SU(2)` into the `(0, 3)`-plane with
`|(Λ z)⁰| < (Λ z)³`. -/
theorem exists_su2_lorentzMatrix_spacelike_e3 {z : Fin 4 → ℝ} (hz : IsSpacelike z) :
    ∃ U : TauCeti.SU2,
      (lorentzMatrix (Matrix.specialUnitaryGroup.toSL U) *ᵥ z) 1 = 0 ∧
      (lorentzMatrix (Matrix.specialUnitaryGroup.toSL U) *ᵥ z) 2 = 0 ∧
      |(lorentzMatrix (Matrix.specialUnitaryGroup.toSL U) *ᵥ z) 0| <
        (lorentzMatrix (Matrix.specialUnitaryGroup.toSL U) *ᵥ z) 3 := by
  obtain ⟨U, hU⟩ := exists_su2_mulVec_spatial_eq_norm_e3 (spatialPart z)
  refine ⟨U, ?_⟩
  rw [lorentzMatrix_toSL_mulVec, hU]
  refine ⟨rfl, rfl, ?_⟩
  change |z 0| < Real.sqrt (spatialPart z ⬝ᵥ spatialPart z)
  have hsq : 0 < -(z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 := by
    rw [isSpacelike_iff, minkowskiSq_eq] at hz
    linarith
  have hdot : spatialPart z ⬝ᵥ spatialPart z = (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 := by
    rw [dotProduct, Fin.sum_univ_three, spatialPart_apply_zero, spatialPart_apply_one,
      spatialPart_apply_two]
    ring
  rw [hdot]
  exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)

/-! ### 2. Distributional Pauli–Jordan Kernels and Poincaré Invariance -/

/-- The positive-frequency Pauli–Jordan distribution pairing:
`Δ₊(f, g) = ∫ p,
  (2 E_m(p))⁻¹ * (spacetimePosWavePairing m f p) * (spacetimeNegWavePairing m g p)`. -/
def pauliJordanPos (m : ℝ) (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) : ℂ :=
  ∫ p : EuclideanSpace ℝ (Fin 3),
    (((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
      spacetimePosWavePairing m f p * spacetimeNegWavePairing m g p

/-- Definitional unfolding of `pauliJordanPos`. -/
theorem pauliJordanPos_def (m : ℝ) :
    pauliJordanPos m = fun f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) ↦
      ∫ p : EuclideanSpace ℝ (Fin 3),
        (((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
          spacetimePosWavePairing m f p * spacetimeNegWavePairing m g p := by
  rfl

/-- Evaluation formula for `pauliJordanPos`. -/
theorem pauliJordanPos_apply (m : ℝ) (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    pauliJordanPos m f g =
      ∫ p : EuclideanSpace ℝ (Fin 3),
        (((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
          spacetimePosWavePairing m f p * spacetimeNegWavePairing m g p := by
  rfl

/-- The negative-frequency Pauli–Jordan distribution pairing `Δ₋(f, g) = Δ₊(g, f)`. -/
def pauliJordanNeg (m : ℝ) (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) : ℂ :=
  pauliJordanPos m g f

/-- Definitional unfolding of `pauliJordanNeg`. -/
theorem pauliJordanNeg_def (m : ℝ) :
    pauliJordanNeg m = fun f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) ↦ pauliJordanPos m g f := by
  rfl

/-- Evaluation formula for `pauliJordanNeg`. -/
theorem pauliJordanNeg_apply (m : ℝ) (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    pauliJordanNeg m f g = pauliJordanPos m g f := by
  rfl

/-- The Pauli–Jordan commutator distribution `Δ(f, g) = Δ₊(f, g) - Δ₋(f, g)`. -/
def pauliJordan (m : ℝ) (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) : ℂ :=
  pauliJordanPos m f g - pauliJordanNeg m f g

/-- Definitional unfolding of `pauliJordan`. -/
theorem pauliJordan_def (m : ℝ) :
    pauliJordan m = fun f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) ↦
      pauliJordanPos m f g - pauliJordanNeg m f g := by
  rfl

/-- Evaluation formula for `pauliJordan`. -/
theorem pauliJordan_apply (m : ℝ) (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    pauliJordan m f g = pauliJordanPos m f g - pauliJordanNeg m f g := by
  rfl

private def lorentzEuclideanCLM (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin (lorentzMatrix Λ))).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).toContinuousLinearMap)

private theorem lorentzEuclideanCLM_apply (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    lorentzEuclideanCLM Λ x = WithLp.toLp 2 (lorentzMatrix Λ *ᵥ (x : Fin 4 → ℝ)) := rfl

private theorem lorentzEuclideanCLM_mul (Λ₁ Λ₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    lorentzEuclideanCLM Λ₁ (lorentzEuclideanCLM Λ₂ x) = lorentzEuclideanCLM (Λ₁ * Λ₂) x := by
  simp only [lorentzEuclideanCLM_apply, Matrix.mulVec_mulVec, map_mul]

private theorem lorentzEuclideanCLM_one (x : EuclideanSpace ℝ (Fin 4)) :
    lorentzEuclideanCLM 1 x = x := by
  simp [lorentzEuclideanCLM_apply]

private theorem det_lorentzEuclideanCLM (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (lorentzEuclideanCLM Λ).det = 1 := by
  let b := PiLp.basisFun (2 : ENNReal) ℝ (Fin 4)
  have hmat : LinearMap.toMatrix b b (lorentzEuclideanCLM Λ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 4)) = lorentzMatrix Λ := by
    ext μ ν
    rw [LinearMap.toMatrix_apply, PiLp.basisFun_repr]
    change (lorentzEuclideanCLM Λ (b ν)).ofLp μ = _
    rw [lorentzEuclideanCLM_apply, WithLp.ofLp_toLp]
    have hb : (b ν : Fin 4 → ℝ) = Pi.single ν 1 := by
      ext α; simp [b, PiLp.basisFun_apply, Pi.single_apply]
    rw [hb, Matrix.mulVec_single_one, Matrix.col_apply]
  change LinearMap.det (lorentzEuclideanCLM Λ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 4)) = 1
  rw [← LinearMap.det_toMatrix b, hmat, det_lorentzMatrix]

private theorem poincareMap_hasTemperateGrowth (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (a : Fin 4 → ℝ) :
    Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin 4) ↦
      lorentzEuclideanCLM Λ⁻¹ (x - WithLp.toLp 2 a)) := by
  have h : (fun x : EuclideanSpace ℝ (Fin 4) ↦
      lorentzEuclideanCLM Λ⁻¹ (x - WithLp.toLp 2 a)) =
      fun x ↦ lorentzEuclideanCLM Λ⁻¹ x - lorentzEuclideanCLM Λ⁻¹ (WithLp.toLp 2 a) := by
    funext x; rw [map_sub]
  rw [h]
  exact (lorentzEuclideanCLM Λ⁻¹).hasTemperateGrowth.sub (Function.HasTemperateGrowth.const _)

private theorem poincareMap_upper (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ) :
    ∃ (k : ℕ) (C : ℝ), ∀ x : EuclideanSpace ℝ (Fin 4),
      ‖x‖ ≤ C * (1 + ‖lorentzEuclideanCLM Λ⁻¹ (x - WithLp.toLp 2 a)‖) ^ k := by
  let aE : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 a
  refine ⟨1, ‖lorentzEuclideanCLM Λ‖ + ‖aE‖, fun x ↦ ?_⟩
  have hinv : lorentzEuclideanCLM Λ (lorentzEuclideanCLM Λ⁻¹ (x - aE)) = x - aE := by
    rw [lorentzEuclideanCLM_mul, mul_inv_cancel, lorentzEuclideanCLM_one]
  have hx : x = lorentzEuclideanCLM Λ (lorentzEuclideanCLM Λ⁻¹ (x - aE)) + aE := by
    rw [hinv, sub_add_cancel]
  calc ‖x‖ = ‖lorentzEuclideanCLM Λ (lorentzEuclideanCLM Λ⁻¹ (x - aE)) + aE‖ := by
        nth_rw 1 [hx]
    _ ≤ ‖lorentzEuclideanCLM Λ (lorentzEuclideanCLM Λ⁻¹ (x - aE))‖ + ‖aE‖ := norm_add_le _ _
    _ ≤ ‖lorentzEuclideanCLM Λ‖ * ‖lorentzEuclideanCLM Λ⁻¹ (x - aE)‖ + ‖aE‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖lorentzEuclideanCLM Λ‖ + ‖aE‖) *
          (1 + ‖lorentzEuclideanCLM Λ⁻¹ (x - aE)‖) ^ 1 := by
        rw [pow_one]
        nlinarith [norm_nonneg (lorentzEuclideanCLM Λ), norm_nonneg aE,
          norm_nonneg (lorentzEuclideanCLM Λ⁻¹ (x - aE))]

/-- Poincaré transformation `(Λ, a) · f` on 4D Schwartz space:
`f ↦ (x ↦ f (Λ⁻¹ (x - a)))`. -/
def poincareSchwartz (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ) :
    𝓢(EuclideanSpace ℝ (Fin 4), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) :=
  SchwartzMap.compCLM ℂ (poincareMap_hasTemperateGrowth Λ a) (poincareMap_upper Λ a)

/-- Pointwise evaluation of `poincareSchwartz`. -/
theorem poincareSchwartz_apply (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (x : EuclideanSpace ℝ (Fin 4)) :
    poincareSchwartz Λ a f x = f (WithLp.toLp 2 (lorentzMatrix Λ⁻¹ *ᵥ ((x : Fin 4 → ℝ) - a))) := by
  rw [poincareSchwartz, SchwartzMap.compCLM_apply]
  rfl

/-- Composition law for the Poincaré action on 4D Schwartz space. -/
theorem poincareSchwartz_mul (Λ₁ Λ₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a₁ a₂ : Fin 4 → ℝ) :
    poincareSchwartz (Λ₁ * Λ₂) (lorentzMatrix Λ₁ *ᵥ a₂ + a₁) =
      (poincareSchwartz Λ₁ a₁).comp (poincareSchwartz Λ₂ a₂) := by
  ext f x
  rw [ContinuousLinearMap.comp_apply, poincareSchwartz_apply, poincareSchwartz_apply,
    poincareSchwartz_apply]
  congr 1; apply WithLp.ofLp_injective
  simp only [_root_.mul_inv_rev, map_mul]
  have h1 : lorentzMatrix Λ₁⁻¹ *ᵥ (lorentzMatrix Λ₁ *ᵥ a₂) = a₂ := by
    rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
  calc (lorentzMatrix Λ₂⁻¹ * lorentzMatrix Λ₁⁻¹) *ᵥ
          ((x : Fin 4 → ℝ) - (lorentzMatrix Λ₁ *ᵥ a₂ + a₁))
      = lorentzMatrix Λ₂⁻¹ *ᵥ (lorentzMatrix Λ₁⁻¹ *ᵥ
          (((x : Fin 4 → ℝ) - a₁) - lorentzMatrix Λ₁ *ᵥ a₂)) := by
          rw [← Matrix.mulVec_mulVec, sub_sub, add_comm a₁]
    _ = lorentzMatrix Λ₂⁻¹ *ᵥ
          (lorentzMatrix Λ₁⁻¹ *ᵥ ((x : Fin 4 → ℝ) - a₁) - a₂) := by
          rw [Matrix.mulVec_sub, h1]

private theorem massShellVec_boost {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : EuclideanSpace ℝ (Fin 3)) :
    massShellVec m (massShellBoostMap hm Λ p) = lorentzMatrix Λ *ᵥ massShellVec m p := by
  have hmem : OnMassShell m (lorentzMatrix Λ *ᵥ massShellVec m p) :=
    onMassShell_lorentzMatrix_mulVec hm Λ (onMassShell_massShellVec hm p)
  rw [massShellBoostMap_apply, WithLp.ofLp_toLp]
  exact (eq_massShellVec_of_onMassShell hmem).symm

private theorem integral_exp_mul_poincare (σ : ℂ) {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (p : EuclideanSpace ℝ (Fin 3)) :
    (∫ x : EuclideanSpace ℝ (Fin 4),
        Complex.exp (σ * (minkowskiDot (massShellVec m p) x : ℂ)) *
          poincareSchwartz Λ a f x) =
      Complex.exp (σ * (minkowskiDot (massShellVec m p) a : ℂ)) *
        ∫ y : EuclideanSpace ℝ (Fin 4),
          Complex.exp (σ * (minkowskiDot (massShellVec m (massShellBoostMap hm Λ⁻¹ p)) y : ℂ)) *
            f y := by
  let aE : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 a
  let h : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun y ↦ lorentzEuclideanCLM Λ y + aE
  have h_img : h '' Set.univ = Set.univ := by
    rw [Set.image_univ, Set.range_eq_univ]
    intro x
    refine ⟨lorentzEuclideanCLM Λ⁻¹ (x - aE), ?_⟩
    dsimp only [h]
    rw [lorentzEuclideanCLM_mul, mul_inv_cancel, lorentzEuclideanCLM_one, sub_add_cancel]
  have h_inj : Function.Injective h := by
    intro y₁ y₂ heq
    have heq' : lorentzEuclideanCLM Λ y₁ = lorentzEuclideanCLM Λ y₂ := add_right_cancel heq
    have := congrArg (lorentzEuclideanCLM Λ⁻¹) heq'
    simpa only [lorentzEuclideanCLM_mul, inv_mul_cancel, lorentzEuclideanCLM_one] using this
  have h_deriv : ∀ y ∈ Set.univ, HasFDerivWithinAt h (lorentzEuclideanCLM Λ) Set.univ y :=
    fun y _ ↦ ((lorentzEuclideanCLM Λ).hasFDerivAt.add_const aE).hasFDerivWithinAt
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ h_deriv h_inj.injOn
    (fun x : EuclideanSpace ℝ (Fin 4) ↦
      Complex.exp (σ * (minkowskiDot (massShellVec m p) x : ℂ)) * poincareSchwartz Λ a f x)
  rw [h_img, setIntegral_univ, setIntegral_univ] at hcov
  rw [hcov]
  have hdet : |(lorentzEuclideanCLM Λ).det| = 1 := by rw [det_lorentzEuclideanCLM, abs_one]
  simp_rw [hdet, one_smul]
  have h_integrand : ∀ y : EuclideanSpace ℝ (Fin 4),
      Complex.exp (σ * (minkowskiDot (massShellVec m p) (h y) : ℂ)) *
          poincareSchwartz Λ a f (h y) =
        Complex.exp (σ * (minkowskiDot (massShellVec m p) a : ℂ)) *
          (Complex.exp (σ *
            (minkowskiDot (massShellVec m (massShellBoostMap hm Λ⁻¹ p)) y : ℂ)) * f y) := by
    intro y
    have hf_hy : poincareSchwartz Λ a f (h y) = f y := by
      rw [poincareSchwartz_apply]
      congr 1; apply WithLp.ofLp_injective
      change lorentzMatrix Λ⁻¹ *ᵥ ((lorentzMatrix Λ *ᵥ (y : Fin 4 → ℝ) + a) - a) = _
      rw [add_sub_cancel_right, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one,
        Matrix.one_mulVec]
    have hdot : minkowskiDot (massShellVec m p) (h y) =
        minkowskiDot (massShellVec m (massShellBoostMap hm Λ⁻¹ p)) y +
          minkowskiDot (massShellVec m p) a := by
      have hhy : (h y : Fin 4 → ℝ) = lorentzMatrix Λ *ᵥ (y : Fin 4 → ℝ) + a := rfl
      rw [hhy, minkowskiDot_eq]
      have hlin : -(massShellVec m p 0 * ((lorentzMatrix Λ *ᵥ (y : Fin 4 → ℝ) + a) 0)) +
            massShellVec m p 1 * ((lorentzMatrix Λ *ᵥ (y : Fin 4 → ℝ) + a) 1) +
            massShellVec m p 2 * ((lorentzMatrix Λ *ᵥ (y : Fin 4 → ℝ) + a) 2) +
            massShellVec m p 3 * ((lorentzMatrix Λ *ᵥ (y : Fin 4 → ℝ) + a) 3) =
          minkowskiDot (massShellVec m p) (lorentzMatrix Λ *ᵥ (y : Fin 4 → ℝ)) +
            minkowskiDot (massShellVec m p) a := by
        rw [minkowskiDot_eq, minkowskiDot_eq]
        simp only [Pi.add_apply]; ring
      rw [hlin, massShellVec_boost hm Λ⁻¹ p]
      have hpres := minkowskiDot_lorentzMatrix_mulVec Λ⁻¹ (massShellVec m p)
        (lorentzMatrix Λ *ᵥ (y : Fin 4 → ℝ))
      rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec] at hpres
      rw [hpres]
    rw [hf_hy, hdot, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  simp_rw [h_integrand, integral_const_mul]

/-- Poincaré covariance of `spacetimePosWavePairing`. -/
theorem spacetimePosWavePairing_poincare {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (p : EuclideanSpace ℝ (Fin 3)) :
    spacetimePosWavePairing m (poincareSchwartz Λ a f) p =
      Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) a : ℂ)) *
        spacetimePosWavePairing m f (massShellBoostMap hm Λ⁻¹ p) := by
  simpa only [spacetimePosWavePairing_apply] using
    integral_exp_mul_poincare Complex.I hm Λ a f p

/-- Poincaré covariance of `spacetimeNegWavePairing`. -/
theorem spacetimeNegWavePairing_poincare {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (p : EuclideanSpace ℝ (Fin 3)) :
    spacetimeNegWavePairing m (poincareSchwartz Λ a f) p =
      Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) a : ℂ)) *
        spacetimeNegWavePairing m f (massShellBoostMap hm Λ⁻¹ p) := by
  simpa only [spacetimeNegWavePairing_apply] using
    integral_exp_mul_poincare (-Complex.I) hm Λ a f p

/-- Poincaré invariance of the positive-frequency Pauli–Jordan distribution `pauliJordanPos`. -/
theorem pauliJordanPos_poincare {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ)
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    pauliJordanPos m (poincareSchwartz Λ a f) (poincareSchwartz Λ a g) = pauliJordanPos m f g := by
  rw [pauliJordanPos_apply, pauliJordanPos_apply]
  have hcongr : (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
        spacetimePosWavePairing m (poincareSchwartz Λ a f) p *
        spacetimeNegWavePairing m (poincareSchwartz Λ a g) p) =
      fun p : EuclideanSpace ℝ (Fin 3) ↦
        ((2 * massShellEnergy m p : ℝ) : ℂ)⁻¹ •
          (spacetimePosWavePairing m f (massShellBoostMap hm Λ⁻¹ p) *
            spacetimeNegWavePairing m g (massShellBoostMap hm Λ⁻¹ p)) := by
    funext p
    rw [spacetimePosWavePairing_poincare hm Λ a f p,
      spacetimeNegWavePairing_poincare hm Λ a g p, smul_eq_mul, Complex.ofReal_inv]
    have hexp : Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) a : ℂ)) *
        Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) a : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    calc ((2 * massShellEnergy m p : ℝ) : ℂ)⁻¹ *
            (Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) a : ℂ)) *
              spacetimePosWavePairing m f (massShellBoostMap hm Λ⁻¹ p)) *
            (Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) a : ℂ)) *
              spacetimeNegWavePairing m g (massShellBoostMap hm Λ⁻¹ p))
        = ((2 * massShellEnergy m p : ℝ) : ℂ)⁻¹ *
            (Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) a : ℂ)) *
              Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) a : ℂ))) *
            (spacetimePosWavePairing m f (massShellBoostMap hm Λ⁻¹ p) *
              spacetimeNegWavePairing m g (massShellBoostMap hm Λ⁻¹ p)) := by ring
      _ = ((2 * massShellEnergy m p : ℝ) : ℂ)⁻¹ *
            (spacetimePosWavePairing m f (massShellBoostMap hm Λ⁻¹ p) *
              spacetimeNegWavePairing m g (massShellBoostMap hm Λ⁻¹ p)) := by rw [hexp, mul_one]
  rw [hcongr, ← integral_massShell_lorentzInv hm Λ⁻¹
    (fun q : EuclideanSpace ℝ (Fin 3) ↦
      spacetimePosWavePairing m f q * spacetimeNegWavePairing m g q)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only
  rw [smul_eq_mul, Complex.ofReal_inv, mul_assoc]

/-- Poincaré invariance of the Pauli–Jordan distribution `pauliJordan`. -/
theorem pauliJordan_poincare {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ)
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    pauliJordan m (poincareSchwartz Λ a f) (poincareSchwartz Λ a g) = pauliJordan m f g := by
  rw [pauliJordan_apply, pauliJordan_apply, pauliJordanNeg_apply, pauliJordanNeg_apply,
    pauliJordanPos_poincare hm Λ a f g, pauliJordanPos_poincare hm Λ a g f]

/-! ### 3. Schwartz Differential Operators and Support Preservation -/

/-- Partial derivative `∂_μ` on 4D Schwartz space as a continuous `ℂ`-linear map. -/
def schwartzPartialDeriv (μ : Fin 4) :
    𝓢(EuclideanSpace ℝ (Fin 4), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) :=
  SchwartzMap.evalCLM ℂ (EuclideanSpace ℝ (Fin 4)) ℂ
    (EuclideanSpace.basisFun (Fin 4) ℝ μ) ∘L
      SchwartzMap.fderivCLM ℂ (EuclideanSpace ℝ (Fin 4)) ℂ

/-- Pointwise relation `schwartzPartialDeriv μ f = ∂_{e_μ} f`. -/
theorem schwartzPartialDeriv_apply (μ : Fin 4) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    schwartzPartialDeriv μ f = ∂_{EuclideanSpace.basisFun (Fin 4) ℝ μ} f := by rfl

/-- Formal adjoint covariant momentum operator `i g_{μμ} ∂_μ = i ∂^μ` on 4D Schwartz space. -/
def schwartzAdjointCovMomOp (μ : Fin 4) :
    𝓢(EuclideanSpace ℝ (Fin 4), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) :=
  (Complex.I * (minkowskiMetric μ μ : ℂ)) • schwartzPartialDeriv μ

/-- Evaluation formula for `schwartzAdjointCovMomOp`. -/
theorem schwartzAdjointCovMomOp_apply (μ : Fin 4) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    schwartzAdjointCovMomOp μ f =
      (Complex.I * (minkowskiMetric μ μ : ℂ)) • schwartzPartialDeriv μ f := by rfl

private def iterateCLM {M : Type*} [TopologicalSpace M] [AddCommGroup M] [Module ℂ M]
    (T : M →L[ℂ] M) : ℕ → M →L[ℂ] M
  | 0 => ContinuousLinearMap.id ℂ M
  | n + 1 => T.comp (iterateCLM T n)

/-- Monomial adjoint covariant differential operator `(i ∂^0)^{s₀} (i ∂^1)^{s₁} (i ∂^2)^{s₂}
(i ∂^3)^{s₃}` on 4D Schwartz space. -/
def schwartzMonomialAdjOp (s : Fin 4 →₀ ℕ) :
    𝓢(EuclideanSpace ℝ (Fin 4), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) :=
  (iterateCLM (schwartzAdjointCovMomOp 0) (s 0)).comp
    ((iterateCLM (schwartzAdjointCovMomOp 1) (s 1)).comp
      ((iterateCLM (schwartzAdjointCovMomOp 2) (s 2)).comp
        (iterateCLM (schwartzAdjointCovMomOp 3) (s 3))))

/-- Polynomial differential operator `P(i ∂)` on 4D Schwartz space. -/
def schwartzEvalAdjDiffOp (P : MvPolynomial (Fin 4) ℂ) :
    𝓢(EuclideanSpace ℝ (Fin 4), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) :=
  ∑ s ∈ P.support, P.coeff s • schwartzMonomialAdjOp s

private theorem tsupport_schwartzAdjointCovMomOp_subset (μ : Fin 4)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    tsupport (schwartzAdjointCovMomOp μ f : EuclideanSpace ℝ (Fin 4) → ℂ) ⊆
      tsupport (f : EuclideanSpace ℝ (Fin 4) → ℂ) := by
  rw [schwartzAdjointCovMomOp_apply, schwartzPartialDeriv_apply]
  change tsupport (fun x ↦ (Complex.I * (minkowskiMetric μ μ : ℂ)) *
      ((∂_{EuclideanSpace.basisFun (Fin 4) ℝ μ} f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
        EuclideanSpace ℝ (Fin 4) → ℂ) x) ⊆ _
  exact (tsupport_smul_subset_right
      (fun _ : EuclideanSpace ℝ (Fin 4) ↦ Complex.I * (minkowskiMetric μ μ : ℂ))
      ((∂_{EuclideanSpace.basisFun (Fin 4) ℝ μ} f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
        EuclideanSpace ℝ (Fin 4) → ℂ)).trans
    (SchwartzMap.tsupport_lineDerivOp_subset _ f)

private theorem tsupport_iterateCLM_schwartzAdjointCovMomOp_subset (μ : Fin 4) (n : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    tsupport (iterateCLM (schwartzAdjointCovMomOp μ) n f : EuclideanSpace ℝ (Fin 4) → ℂ) ⊆
      tsupport (f : EuclideanSpace ℝ (Fin 4) → ℂ) := by
  induction n with
  | zero => simp [iterateCLM]
  | succ n ih =>
    rw [iterateCLM, ContinuousLinearMap.comp_apply]
    exact (tsupport_schwartzAdjointCovMomOp_subset μ _).trans ih

private theorem tsupport_schwartzMonomialAdjOp_subset (s : Fin 4 →₀ ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    tsupport (schwartzMonomialAdjOp s f : EuclideanSpace ℝ (Fin 4) → ℂ) ⊆
      tsupport (f : EuclideanSpace ℝ (Fin 4) → ℂ) := by
  rw [schwartzMonomialAdjOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  exact (tsupport_iterateCLM_schwartzAdjointCovMomOp_subset 0 (s 0) _).trans
    ((tsupport_iterateCLM_schwartzAdjointCovMomOp_subset 1 (s 1) _).trans
      ((tsupport_iterateCLM_schwartzAdjointCovMomOp_subset 2 (s 2) _).trans
        (tsupport_iterateCLM_schwartzAdjointCovMomOp_subset 3 (s 3) f)))

/-- `schwartzEvalAdjDiffOp P` does not enlarge the support of a Schwartz test function. -/
theorem tsupport_schwartzEvalAdjDiffOp_subset (P : MvPolynomial (Fin 4) ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    tsupport (schwartzEvalAdjDiffOp P f : EuclideanSpace ℝ (Fin 4) → ℂ) ⊆
      tsupport (f : EuclideanSpace ℝ (Fin 4) → ℂ) := by
  rw [schwartzEvalAdjDiffOp, sum_apply]
  induction P.support using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    rw [Finset.sum_insert hs]
    change tsupport (((P.coeff s • schwartzMonomialAdjOp s) f +
        ∑ t ∈ S, (P.coeff t • schwartzMonomialAdjOp t) f :
          𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) : EuclideanSpace ℝ (Fin 4) → ℂ) ⊆ _
    refine (tsupport_add _ _).trans (Set.union_subset ?_ ih)
    change tsupport (fun x ↦ P.coeff s * schwartzMonomialAdjOp s f x) ⊆ _
    exact (tsupport_smul_subset_right (fun _ ↦ P.coeff s)
      (schwartzMonomialAdjOp s f : EuclideanSpace ℝ (Fin 4) → ℂ)).trans
      (tsupport_schwartzMonomialAdjOp_subset s f)

private theorem minkowskiMetric_sq_complex (μ : Fin 4) :
    (minkowskiMetric μ μ : ℂ) * (minkowskiMetric μ μ : ℂ) = 1 := by
  fin_cases μ <;> simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def]

private theorem fourier_schwartzAdjointCovMomOp (m : ℝ) (μ : Fin 4) (c : ℝ)
    (hc : c = -(2 * π)⁻¹ ∨ c = (2 * π)⁻¹) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (p : EuclideanSpace ℝ (Fin 3)) :
    𝓕 (schwartzAdjointCovMomOp μ f) (c • WithLp.toLp 2 (lowerIndex (massShellVec m p))) =
      ((if c = -(2 * π)⁻¹ then (1 : ℂ) else -1) * (massShellVec m p μ : ℂ)) *
        𝓕 f (c • WithLp.toLp 2 (lowerIndex (massShellVec m p))) := by
  rw [schwartzAdjointCovMomOp_apply, schwartzPartialDeriv_apply, FourierTransform.fourier_smul,
    smul_apply, SchwartzMap.fourier_lineDerivOp_apply, smul_eq_mul, smul_eq_mul]
  set q : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (lowerIndex (massShellVec m p))
  have hinner : ⟪c • q, EuclideanSpace.basisFun (Fin 4) ℝ μ⟫ =
      c * lowerIndex (massShellVec m p) μ := by
    rw [inner_smul_left, real_inner_comm, EuclideanSpace.basisFun_inner]
    simp [q]
  rw [hinner]
  have hlow : lowerIndex (massShellVec m p) μ =
      minkowskiMetric μ μ * massShellVec m p μ := by
    fin_cases μ <;> simp [lowerIndex_apply, minkowskiMetric_apply, TauCeti.minkowskiDual_def]
  rw [hlow]
  have hpi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hm2 := minkowskiMetric_sq_complex μ
  rcases hc with rfl | rfl
  · simp only [↓reduceIte, one_mul]
    calc Complex.I * (minkowskiMetric μ μ : ℂ) *
            ((2 * ↑π * Complex.I *
                ((-(2 * π)⁻¹ * (minkowskiMetric μ μ * massShellVec m p μ) : ℝ) : ℂ)) *
              𝓕 f (-(2 * π)⁻¹ • q))
        = -(Complex.I * Complex.I) * ((minkowskiMetric μ μ : ℂ) * (minkowskiMetric μ μ : ℂ)) *
            ((2 * ↑π) * ((2 * ↑π)⁻¹)) * (massShellVec m p μ : ℂ) * 𝓕 f (-(2 * π)⁻¹ • q) := by
          push_cast; ring
      _ = (massShellVec m p μ : ℂ) * 𝓕 f (-(2 * π)⁻¹ • q) := by
          rw [hI2, hm2, mul_inv_cancel₀ hpi]; ring
  · have hne : (2 * π)⁻¹ ≠ -(2 * π)⁻¹ := by
      have hpos : (0 : ℝ) < (2 * π)⁻¹ := inv_pos.mpr Real.two_pi_pos
      linarith
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    calc Complex.I * (minkowskiMetric μ μ : ℂ) *
            ((2 * ↑π * Complex.I *
                (((2 * π)⁻¹ * (minkowskiMetric μ μ * massShellVec m p μ) : ℝ) : ℂ)) *
              𝓕 f ((2 * π)⁻¹ • q))
        = (Complex.I * Complex.I) * ((minkowskiMetric μ μ : ℂ) * (minkowskiMetric μ μ : ℂ)) *
            ((2 * ↑π) * ((2 * ↑π)⁻¹)) * (massShellVec m p μ : ℂ) * 𝓕 f ((2 * π)⁻¹ • q) := by
          push_cast; ring
      _ = (-1 * (massShellVec m p μ : ℂ)) * 𝓕 f ((2 * π)⁻¹ • q) := by
          rw [hI2, hm2, mul_inv_cancel₀ hpi]; ring

private theorem spacetimePosWavePairing_schwartzAdjointCovMomOp (m : ℝ) (μ : Fin 4)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (p : EuclideanSpace ℝ (Fin 3)) :
    spacetimePosWavePairing m (schwartzAdjointCovMomOp μ f) p =
      (massShellVec m p μ : ℂ) * spacetimePosWavePairing m f p := by
  rw [spacetimePosWavePairing_eq_fourier, spacetimePosWavePairing_eq_fourier,
    fourier_schwartzAdjointCovMomOp m μ (-(2 * π)⁻¹) (Or.inl rfl) f p]
  simp

private theorem spacetimeNegWavePairing_schwartzAdjointCovMomOp (m : ℝ) (μ : Fin 4)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (p : EuclideanSpace ℝ (Fin 3)) :
    spacetimeNegWavePairing m (schwartzAdjointCovMomOp μ f) p =
      -(massShellVec m p μ : ℂ) * spacetimeNegWavePairing m f p := by
  rw [spacetimeNegWavePairing_eq_fourier, spacetimeNegWavePairing_eq_fourier,
    fourier_schwartzAdjointCovMomOp m μ (2 * π)⁻¹ (Or.inr rfl) f p]
  have hne : (2 * π)⁻¹ ≠ -(2 * π)⁻¹ := by
    have hpos : (0 : ℝ) < (2 * π)⁻¹ := inv_pos.mpr Real.two_pi_pos
    linarith
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  ring

private theorem spacetimePosWavePairing_iterate_schwartzAdjointCovMomOp (m : ℝ) (μ : Fin 4)
    (n : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (p : EuclideanSpace ℝ (Fin 3)) :
    spacetimePosWavePairing m (iterateCLM (schwartzAdjointCovMomOp μ) n f) p =
      (massShellVec m p μ : ℂ) ^ n * spacetimePosWavePairing m f p := by
  induction n with
  | zero => simp [iterateCLM]
  | succ n ih =>
    rw [iterateCLM, ContinuousLinearMap.comp_apply,
      spacetimePosWavePairing_schwartzAdjointCovMomOp, ih, pow_succ', mul_assoc]

private theorem spacetimeNegWavePairing_iterate_schwartzAdjointCovMomOp (m : ℝ) (μ : Fin 4)
    (n : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (p : EuclideanSpace ℝ (Fin 3)) :
    spacetimeNegWavePairing m (iterateCLM (schwartzAdjointCovMomOp μ) n f) p =
      (-(massShellVec m p μ : ℂ)) ^ n * spacetimeNegWavePairing m f p := by
  induction n with
  | zero => simp [iterateCLM]
  | succ n ih =>
    rw [iterateCLM, ContinuousLinearMap.comp_apply,
      spacetimeNegWavePairing_schwartzAdjointCovMomOp, ih, pow_succ', mul_assoc]

private theorem spacetimePosWavePairing_smul (m : ℝ) (c : ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (p : EuclideanSpace ℝ (Fin 3)) :
    spacetimePosWavePairing m (c • f) p = c * spacetimePosWavePairing m f p := by
  rw [spacetimePosWavePairing_eq_fourier, spacetimePosWavePairing_eq_fourier,
    FourierTransform.fourier_smul, smul_apply, smul_eq_mul]

private theorem spacetimePosWavePairing_add (m : ℝ)
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (p : EuclideanSpace ℝ (Fin 3)) :
    spacetimePosWavePairing m (f + g) p =
      spacetimePosWavePairing m f p + spacetimePosWavePairing m g p := by
  rw [spacetimePosWavePairing_eq_fourier, spacetimePosWavePairing_eq_fourier,
    spacetimePosWavePairing_eq_fourier, FourierTransform.fourier_add, add_apply]

private theorem spacetimeNegWavePairing_smul (m : ℝ) (c : ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (p : EuclideanSpace ℝ (Fin 3)) :
    spacetimeNegWavePairing m (c • f) p = c * spacetimeNegWavePairing m f p := by
  rw [spacetimeNegWavePairing_eq_fourier, spacetimeNegWavePairing_eq_fourier,
    FourierTransform.fourier_smul, smul_apply, smul_eq_mul]

private theorem spacetimeNegWavePairing_add (m : ℝ)
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (p : EuclideanSpace ℝ (Fin 3)) :
    spacetimeNegWavePairing m (f + g) p =
      spacetimeNegWavePairing m f p + spacetimeNegWavePairing m g p := by
  rw [spacetimeNegWavePairing_eq_fourier, spacetimeNegWavePairing_eq_fourier,
    spacetimeNegWavePairing_eq_fourier, FourierTransform.fourier_add, add_apply]

/-- Action of `schwartzEvalAdjDiffOp P` on `spacetimePosWavePairing`: multiplies by
`P(massShellVec m p)`. -/
theorem spacetimePosWavePairing_schwartzEvalAdjDiffOp (m : ℝ) (P : MvPolynomial (Fin 4) ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (p : EuclideanSpace ℝ (Fin 3)) :
    spacetimePosWavePairing m (schwartzEvalAdjDiffOp P f) p =
      MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ)) P *
        spacetimePosWavePairing m f p := by
  rw [schwartzEvalAdjDiffOp, sum_apply, MvPolynomial.eval_eq', Finset.sum_mul]
  induction P.support using Finset.induction_on with
  | empty =>
    simp [spacetimePosWavePairing_eq_fourier, FourierTransform.fourier_zero]
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs, spacetimePosWavePairing_add, ih]
    congr 1
    rw [smul_apply, spacetimePosWavePairing_smul, schwartzMonomialAdjOp,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,
      spacetimePosWavePairing_iterate_schwartzAdjointCovMomOp,
      spacetimePosWavePairing_iterate_schwartzAdjointCovMomOp,
      spacetimePosWavePairing_iterate_schwartzAdjointCovMomOp,
      spacetimePosWavePairing_iterate_schwartzAdjointCovMomOp, Fin.prod_univ_four]
    ring

/-- Action of `schwartzEvalAdjDiffOp P` on `spacetimeNegWavePairing`: multiplies by
`P(-massShellVec m p)`. -/
theorem spacetimeNegWavePairing_schwartzEvalAdjDiffOp (m : ℝ) (P : MvPolynomial (Fin 4) ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (p : EuclideanSpace ℝ (Fin 3)) :
    spacetimeNegWavePairing m (schwartzEvalAdjDiffOp P f) p =
      MvPolynomial.eval (fun μ ↦ -(massShellVec m p μ : ℂ)) P *
        spacetimeNegWavePairing m f p := by
  rw [schwartzEvalAdjDiffOp, sum_apply, MvPolynomial.eval_eq', Finset.sum_mul]
  induction P.support using Finset.induction_on with
  | empty =>
    simp [spacetimeNegWavePairing_eq_fourier, FourierTransform.fourier_zero]
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs, spacetimeNegWavePairing_add, ih]
    congr 1
    rw [smul_apply, spacetimeNegWavePairing_smul, schwartzMonomialAdjOp,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,
      spacetimeNegWavePairing_iterate_schwartzAdjointCovMomOp,
      spacetimeNegWavePairing_iterate_schwartzAdjointCovMomOp,
      spacetimeNegWavePairing_iterate_schwartzAdjointCovMomOp,
      spacetimeNegWavePairing_iterate_schwartzAdjointCovMomOp, Fin.prod_univ_four]
    ring

/-! ### 4. Mass-Shell Integrability and Smooth Compact Cutoff Approximation -/

/-- Exponential norm decay `exp (-c ‖x‖)` is integrable on finite-dimensional spaces for `c > 0`. -/
theorem integrable_exp_neg_mul_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [μ.IsAddHaarMeasure] {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : V ↦ Real.exp (-c * ‖x‖)) μ := by
  let N : ℕ := Module.finrank ℝ V + 1
  let C : ℝ := 2 ^ (N + 1) * (1 + (Nat.factorial N : ℝ) * c⁻¹ ^ N)
  have hfin : (Module.finrank ℝ V : ℝ) < (N : ℝ) := by
    simp only [N, Nat.cast_add, Nat.cast_one]; linarith
  refine ((integrable_one_add_norm hfin).const_mul C).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpow : (1 + ‖x‖) ^ N ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
    have hmax : 1 + ‖x‖ ≤ 2 * max 1 ‖x‖ := by
      linarith [le_max_left 1 ‖x‖, le_max_right 1 ‖x‖]
    have h2 : (max 1 ‖x‖) ^ N ≤ 1 + ‖x‖ ^ N := by
      rcases le_total 1 ‖x‖ with hx | hx
      · rw [max_eq_right hx]; linarith [pow_nonneg (norm_nonneg x) N]
      · rw [max_eq_left hx, one_pow]; linarith [pow_nonneg (norm_nonneg x) N]
    calc (1 + ‖x‖) ^ N ≤ (2 * max 1 ‖x‖) ^ N := pow_le_pow_left₀ (by positivity) hmax N
      _ = 2 ^ N * (max 1 ‖x‖) ^ N := by rw [mul_pow]
      _ ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by gcongr
  have hexp1 : 1 ≤ Real.exp (c * ‖x‖) := Real.one_le_exp (by positivity)
  have hexp2 : (c * ‖x‖) ^ N / (Nat.factorial N : ℝ) ≤ Real.exp (c * ‖x‖) :=
    Real.pow_div_factorial_le_exp (c * ‖x‖) (mul_nonneg hc.le (norm_nonneg x)) N
  have hpoly : 1 + ‖x‖ ^ N ≤
      (1 + (Nat.factorial N : ℝ) * c⁻¹ ^ N) * (2 * Real.exp (c * ‖x‖)) := by
    have hxpow : ‖x‖ ^ N =
        (Nat.factorial N : ℝ) * c⁻¹ ^ N * ((c * ‖x‖) ^ N / (Nat.factorial N : ℝ)) := by
      have hN : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      rw [mul_pow, inv_pow]; field_simp [hN, hc.ne']
    calc 1 + ‖x‖ ^ N
        ≤ (1 + (Nat.factorial N : ℝ) * c⁻¹ ^ N) * (1 + (c * ‖x‖) ^ N / (Nat.factorial N : ℝ)) := by
          rw [hxpow]
          nlinarith [mul_nonneg (Nat.cast_nonneg (Nat.factorial N))
            (pow_nonneg (inv_nonneg.mpr hc.le) N),
            div_nonneg (pow_nonneg (mul_nonneg hc.le (norm_nonneg x)) N)
              (Nat.cast_nonneg (Nat.factorial N))]
      _ ≤ (1 + (Nat.factorial N : ℝ) * c⁻¹ ^ N) * (2 * Real.exp (c * ‖x‖)) := by
          gcongr; linarith
  have hmain : (1 + ‖x‖) ^ N ≤ C * Real.exp (c * ‖x‖) := by
    calc (1 + ‖x‖) ^ N ≤ 2 ^ N * (1 + ‖x‖ ^ N) := hpow
      _ ≤ 2 ^ N * ((1 + (Nat.factorial N : ℝ) * c⁻¹ ^ N) * (2 * Real.exp (c * ‖x‖))) := by
          gcongr
      _ = C * Real.exp (c * ‖x‖) := by simp only [C, pow_succ]; ring
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul, Real.exp_neg]
  have hpos1 : 0 < 1 + ‖x‖ := by positivity
  have hpos2 : 0 < Real.exp (c * ‖x‖) := Real.exp_pos _
  rw [Real.rpow_neg hpos1.le, Real.rpow_natCast, ← one_div, ← one_div, mul_one_div,
    div_le_div_iff₀ hpos2 (pow_pos hpos1 N), one_mul]
  exact hmain

/-- `exp (-δ cosh u)` is integrable on `ℝ` for `δ > 0`. -/
theorem integrable_exp_neg_mul_cosh {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun u : ℝ ↦ Real.exp (-δ * Real.cosh u)) := by
  refine (integrable_exp_neg_mul_norm (V := ℝ) (c := δ / 2) (by positivity)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hcosh : ‖u‖ / 2 ≤ Real.cosh u := by
    rw [Real.cosh_eq, Real.norm_eq_abs]
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]; linarith [Real.add_one_le_exp u, Real.exp_pos (-u)]
    · rw [abs_of_nonpos hu]; linarith [Real.add_one_le_exp (-u), Real.exp_pos u]
  nlinarith

/-- Spatial momentum norm is bounded by `massShellEnergy m p`. -/
theorem norm_le_massShellEnergy {m : ℝ} (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ≤ massShellEnergy m p := by
  rw [← Real.sqrt_sq (norm_nonneg p), massShellEnergy_def]
  apply Real.sqrt_le_sqrt
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [dotProduct, Fin.sum_univ_three, Real.norm_eq_abs, sq, abs_mul_abs_self]
  linarith [sq_nonneg m]

/-- Continuity of `p ↦ massShellEnergy m p` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem continuous_massShellEnergy_euc (m : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ massShellEnergy m p) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 3) ↦ massShellEnergy m p) =
      fun p : EuclideanSpace ℝ (Fin 3) ↦
        Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + m ^ 2) := by
    funext p; rw [massShellEnergy_def]; simp [dotProduct, Fin.sum_univ_three, sq]
  rw [heq]; fun_prop

/-- Continuity of `p ↦ (2 E_m(p))⁻¹` as a complex-valued function for `m > 0`. -/
theorem continuous_inv_two_massShellEnergy {m : ℝ} (hm : 0 < m) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp
    ((continuous_const.mul (continuous_massShellEnergy_euc m)).inv₀
      fun p ↦ (mul_pos two_pos (massShellEnergy_pos hm p)).ne')

/-- Uniform upper bound `‖(2 E_m(p))⁻¹‖ ≤ (2 m)⁻¹` for `m > 0`. -/
theorem norm_inv_two_massShellEnergy_le {m : ℝ} (hm : 0 < m)
    (p : EuclideanSpace ℝ (Fin 3)) :
    ‖(((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ)‖ ≤ (2 * m)⁻¹ := by
  rw [Complex.norm_real, Real.norm_of_nonneg
    (inv_nonneg.mpr (mul_nonneg two_pos.le (massShellEnergy_pos hm p).le))]
  exact inv_anti₀ (by positivity)
    (mul_le_mul_of_nonneg_left (le_massShellEnergy hm.le p) two_pos.le)

/-- Integrability of the Pauli–Jordan positive-frequency momentum integrand for Schwartz `f, g`. -/
theorem integrable_pauliJordanPos_integrand {m : ℝ} (hm : 0 < m)
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
        spacetimePosWavePairing m f p * spacetimeNegWavePairing m g p) := by
  obtain ⟨C₁, hC₁, hf⟩ := exists_bound_spacetimePosWavePairing m f 2
  obtain ⟨C₂, hC₂, hg⟩ := exists_bound_spacetimeNegWavePairing m g 2
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < 4 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  refine ((integrable_one_add_norm hdim).const_mul ((2 * m)⁻¹ * C₁ * C₂)).mono'
    (((continuous_inv_two_massShellEnergy hm).mul (continuous_spacetimePosWavePairing m f)).mul
      (continuous_spacetimeNegWavePairing m g)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hpos : 0 < 1 + ‖p‖ := by positivity
  have hrpow : (1 + ‖p‖) ^ (-(2 : ℝ)) * (1 + ‖p‖) ^ (-(2 : ℝ)) =
      (1 + ‖p‖) ^ (-(4 : ℝ)) := by
    rw [← Real.rpow_add hpos]; norm_num
  rw [norm_mul, norm_mul]
  calc ‖(((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ)‖ *
          ‖spacetimePosWavePairing m f p‖ * ‖spacetimeNegWavePairing m g p‖
      ≤ (2 * m)⁻¹ * (C₁ * (1 + ‖p‖) ^ (-(2 : ℝ))) *
          (C₂ * (1 + ‖p‖) ^ (-(2 : ℝ))) := by
        gcongr
        · exact norm_inv_two_massShellEnergy_le hm p
        · exact hf p
        · exact hg p
    _ = (2 * m)⁻¹ * C₁ * C₂ * ((1 + ‖p‖) ^ (-(2 : ℝ)) * (1 + ‖p‖) ^ (-(2 : ℝ))) := by ring
    _ = (2 * m)⁻¹ * C₁ * C₂ * (1 + ‖p‖) ^ (-(4 : ℝ)) := by rw [hrpow]

private def bump4 : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

private def bump4C (x : EuclideanSpace ℝ (Fin 4)) : ℂ := (bump4 x : ℂ)

private theorem hasCompactSupport_bump4C : HasCompactSupport bump4C :=
  HasCompactSupport.comp_left bump4.hasCompactSupport Complex.ofReal_zero

private theorem contDiff_bump4C : ContDiff ℝ (⊤ : ℕ∞) bump4C :=
  Complex.ofRealCLM.contDiff.comp bump4.contDiff

private theorem exists_bound_iteratedFDeriv_bump4C (i : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : EuclideanSpace ℝ (Fin 4),
      ‖iteratedFDeriv ℝ i bump4C y‖ ≤ M := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 4) ↦ ‖iteratedFDeriv ℝ i bump4C y‖) :=
    (contDiff_bump4C.continuous_iteratedFDeriv (mod_cast le_top)).norm
  have hsupp : HasCompactSupport
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ ‖iteratedFDeriv ℝ i bump4C y‖) :=
    (hasCompactSupport_bump4C.iteratedFDeriv i).norm
  obtain ⟨y₀, hy₀⟩ := hcont.exists_forall_ge_of_hasCompactSupport hsupp
  exact ⟨‖iteratedFDeriv ℝ i bump4C y₀‖, norm_nonneg _, hy₀⟩

private theorem hasCompactSupport_cutoff4_mul {R : ℝ} (hR : 0 < R)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 4) ↦ bump4C (R⁻¹ • x) * f x) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) (2 * R)) fun x hx ↦ ?_
  rw [Function.mem_support, mul_ne_zero_iff] at hx
  have hb : R⁻¹ • x ∈ Function.support bump4 := by
    intro h0; apply hx.1; simp [bump4C, h0]
  rw [bump4.support_eq, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR)] at hb
  dsimp only [bump4] at hb
  rw [Metric.mem_closedBall, dist_zero_right]
  have hmul := mul_le_mul_of_nonneg_left hb.le hR.le
  rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, mul_comm R 2] at hmul
  exact hmul

private theorem contDiff_cutoff4_mul {R : ℝ} (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ bump4C (R⁻¹ • x) * f x) := by
  have hlin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) :=
    ContinuousLinearMap.contDiff _
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ bump4C (R⁻¹ • x)) :=
    contDiff_bump4C.comp hlin
  exact h1.mul (f.smooth ⊤)

private def pauliJordanCutoff {R : ℝ} (hR : 0 < R) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin 4), ℂ) :=
  HasCompactSupport.toSchwartzMap (hasCompactSupport_cutoff4_mul hR f) (contDiff_cutoff4_mul f)

private theorem pauliJordanCutoff_apply {R : ℝ} (hR : 0 < R)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (x : EuclideanSpace ℝ (Fin 4)) :
    pauliJordanCutoff hR f x = bump4C (R⁻¹ • x) * f x := rfl

private theorem hasCompactSupport_pauliJordanCutoff {R : ℝ} (hR : 0 < R)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    HasCompactSupport (pauliJordanCutoff hR f : EuclideanSpace ℝ (Fin 4) → ℂ) :=
  hasCompactSupport_cutoff4_mul hR f

private theorem tsupport_pauliJordanCutoff_subset {R : ℝ} (hR : 0 < R)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    tsupport (pauliJordanCutoff hR f : EuclideanSpace ℝ (Fin 4) → ℂ) ⊆
      tsupport (f : EuclideanSpace ℝ (Fin 4) → ℂ) :=
  tsupport_smul_subset_right (fun x ↦ bump4C (R⁻¹ • x)) (f : EuclideanSpace ℝ (Fin 4) → ℂ)

private theorem norm_pauliJordanCutoff_le {R : ℝ} (hR : 0 < R)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖pauliJordanCutoff hR f x‖ ≤ ‖f x‖ := by
  rw [pauliJordanCutoff_apply, bump4C, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg bump4.nonneg]
  simpa using mul_le_mul_of_nonneg_right bump4.le_one (norm_nonneg (f x))

private theorem norm_le_norm_lowerIndex_massShellVec' (m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ≤ ‖WithLp.toLp 2 (lowerIndex (massShellVec m p))‖ := by
  rw [← Real.sqrt_sq (norm_nonneg p),
    ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (lowerIndex (massShellVec m p))))]
  apply Real.sqrt_le_sqrt
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_succ,
    Fin.sum_univ_three, WithLp.ofLp_toLp]
  have h1 : massShellVec m p (Fin.succ 0) = p 0 :=
    (spatialPart_apply_zero _).symm.trans (congrFun (spatialPart_massShellVec m p) 0)
  have h2 : massShellVec m p (Fin.succ 1) = p 1 :=
    (spatialPart_apply_one _).symm.trans (congrFun (spatialPart_massShellVec m p) 1)
  have h3 : massShellVec m p (Fin.succ 2) = p 2 :=
    (spatialPart_apply_two _).symm.trans (congrFun (spatialPart_massShellVec m p) 2)
  simp only [Real.norm_eq_abs, sq_abs, lowerIndex_zero, lowerIndex_succ, h1, h2, h3]
  nlinarith [sq_nonneg (massShellVec m p 0)]

private theorem rpow_neg_inv_two_pi_le' {p : EuclideanSpace ℝ (Fin 3)} {E : Type*}
    [NormedAddCommGroup E] {ξ : E} (hξ : ‖p‖ ≤ 2 * π * ‖ξ‖) (N : ℕ) :
    (1 + ‖ξ‖) ^ (-((N : ℕ) : ℝ)) ≤ (2 * π) ^ N * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ)) := by
  have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  have hmul : 1 + ‖p‖ ≤ (2 * π) * (1 + ‖ξ‖) := by nlinarith
  have h1 : 0 < 1 + ‖p‖ := by positivity
  have h2 : 0 < 1 + ‖ξ‖ := by positivity
  rw [Real.rpow_neg h2.le, Real.rpow_neg h1.le, Real.rpow_natCast, Real.rpow_natCast,
    inv_eq_one_div, inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ h1.le hmul N

private theorem exists_uniform_bound_fourier_cutoff (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (hR : 1 ≤ R) (ξ : EuclideanSpace ℝ (Fin 4)),
      ‖𝓕 (pauliJordanCutoff (lt_of_lt_of_le zero_lt_one hR) f) ξ‖ ≤
        C * (1 + ‖ξ‖) ^ (-(2 : ℝ)) := by
  choose M hM_nn hM using exists_bound_iteratedFDeriv_bump4C
  let J (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M i *
    ∫ x : EuclideanSpace ℝ (Fin 4), ‖iteratedFDeriv ℝ (j - i) f x‖
  have hJ_nn (j : ℕ) : 0 ≤ J j := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM_nn i)) (integral_nonneg fun _ ↦ norm_nonneg _)
  let S : ℝ := J 0 + J 1 + J 2
  refine ⟨2 ^ 2 * (J 0 + 2 ^ 2 * S), by positivity [hJ_nn 0, hJ_nn 1, hJ_nn 2],
    fun R hR ξ ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  set ψ := pauliJordanCutoff hR_pos f
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simp only [L, smul_apply, ContinuousLinearMap.coe_id', id_eq, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), one_mul]
    exact mul_le_of_le_one_left (norm_nonneg x) (inv_le_one_of_one_le₀ hR)
  have hJ_bound (j : ℕ) : ∫ x : EuclideanSpace ℝ (Fin 4), ‖iteratedFDeriv ℝ j ψ x‖ ≤ J j := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin 4), ‖iteratedFDeriv ℝ j ψ x‖ ≤
        ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * M i * ‖iteratedFDeriv ℝ (j - i) f x‖ := by
      intro x
      have hψ_fn : (ψ : EuclideanSpace ℝ (Fin 4) → ℂ) = fun y ↦ (bump4C ∘ L) y * f y := by
        funext y; exact pauliJordanCutoff_apply hR_pos f y
      rw [hψ_fn]
      have hmul := norm_iteratedFDeriv_mul_le (contDiff_bump4C.comp L.contDiff) (f.smooth ⊤)
        x (n := j) (mod_cast le_top)
      refine hmul.trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hcomp := L.norm_iteratedFDeriv_comp_right_le contDiff_bump4C x (i := i) (mod_cast le_top)
      have hMi : ‖iteratedFDeriv ℝ i (bump4C ∘ ⇑L) x‖ ≤ M i := by
        calc ‖iteratedFDeriv ℝ i (bump4C ∘ ⇑L) x‖
            ≤ ‖iteratedFDeriv ℝ i bump4C (L x)‖ * ‖L‖ ^ i := hcomp
          _ ≤ M i * 1 ^ i := mul_le_mul (hM i (L x))
              (pow_le_pow_left₀ (norm_nonneg _) hL_norm i) (by positivity) (hM_nn i)
          _ = M i := by simp
      gcongr
    have hint_rhs : ∀ i ∈ Finset.range (j + 1),
        Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
          (j.choose i : ℝ) * M i * ‖iteratedFDeriv ℝ (j - i) f x‖) := fun i _ ↦ by
      simpa using (SchwartzMap.integrable_pow_mul_iteratedFDeriv
        (volume : Measure (EuclideanSpace ℝ (Fin 4))) f 0 (j - i)).const_mul _
    calc ∫ x, ‖iteratedFDeriv ℝ j ψ x‖
        ≤ ∫ x, ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * M i * ‖iteratedFDeriv ℝ (j - i) f x‖ :=
          integral_mono (SchwartzMap.integrable_pow_mul_iteratedFDeriv volume ψ 0 j |>.congr
            (Filter.Eventually.of_forall fun x ↦ by simp))
            (integrable_finsetSum _ hint_rhs) hpt
      _ = J j := by
          rw [integral_finsetSum _ hint_rhs]
          exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have h0 : ‖𝓕 (ψ : EuclideanSpace ℝ (Fin 4) → ℂ) ξ‖ ≤ J 0 := by
    refine (Real.norm_fourier_le_integral_norm (ψ : EuclideanSpace ℝ (Fin 4) → ℂ) ξ).trans ?_
    simpa [norm_iteratedFDeriv_zero] using hJ_bound 0
  have h2_raw := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := (0 : ℕ∞)) (N := (⊤ : ℕ∞))
    (ψ.smooth ⊤) (fun k n _ _ ↦ SchwartzMap.integrable_pow_mul_iteratedFDeriv volume ψ k n)
    (k := 0) (n := 2) le_rfl (mod_cast le_top) ξ
  have h2 : ‖ξ‖ ^ 2 * ‖𝓕 (ψ : EuclideanSpace ℝ (Fin 4) → ℂ) ξ‖ ≤ 2 ^ 2 * S := by
    rw [norm_iteratedFDeriv_zero] at h2_raw
    have hsum_le : (∑ x ∈ Finset.range (0 + 1) ×ˢ Finset.range (2 + 1),
        ∫ v : EuclideanSpace ℝ (Fin 4), ‖v‖ ^ x.1 * ‖iteratedFDeriv ℝ x.2 ψ v‖) ≤ S := by
      rw [Finset.sum_product, zero_add]
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, Finset.sum_range_succ]
      linarith [hJ_bound 0, hJ_bound 1, hJ_bound 2]
    have hcoef : (2 * π) ^ 0 * (2 * ((0 : ℕ) : ℝ) + 2) ^ 2 = 2 ^ 2 := by norm_num
    refine h2_raw.trans ?_
    rw [hcoef]
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  simpa [SchwartzMap.fourier_coe] using pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := 2)
    (norm_nonneg ξ) (norm_nonneg _) h0 (by simpa using h2)

private theorem exists_uniform_bound_spacetimeWave_cutoff (m : ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (hR : 1 ≤ R) (p : EuclideanSpace ℝ (Fin 3)),
      ‖spacetimePosWavePairing m (pauliJordanCutoff (lt_of_lt_of_le zero_lt_one hR) f) p‖ ≤
          C * (1 + ‖p‖) ^ (-(2 : ℝ)) ∧
        ‖spacetimeNegWavePairing m (pauliJordanCutoff (lt_of_lt_of_le zero_lt_one hR) f) p‖ ≤
          C * (1 + ‖p‖) ^ (-(2 : ℝ)) := by
  obtain ⟨K, hK, hbd⟩ := exists_uniform_bound_fourier_cutoff f
  refine ⟨K * (2 * π) ^ 2, by positivity, fun R hR p ↦ ?_⟩
  have hpi : (2 * π) ≠ 0 := Real.two_pi_pos.ne'
  have hnorm_pos : ‖p‖ ≤
      2 * π * ‖-(2 * π)⁻¹ • WithLp.toLp 2 (lowerIndex (massShellVec m p))‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    calc ‖p‖ ≤ ‖WithLp.toLp 2 (lowerIndex (massShellVec m p))‖ :=
          norm_le_norm_lowerIndex_massShellVec' m p
      _ = 2 * π * ((2 * π)⁻¹ * ‖WithLp.toLp 2 (lowerIndex (massShellVec m p))‖) := by
          field_simp [hpi]
  have hnorm_neg : ‖p‖ ≤
      2 * π * ‖(2 * π)⁻¹ • WithLp.toLp 2 (lowerIndex (massShellVec m p))‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    calc ‖p‖ ≤ ‖WithLp.toLp 2 (lowerIndex (massShellVec m p))‖ :=
          norm_le_norm_lowerIndex_massShellVec' m p
      _ = 2 * π * ((2 * π)⁻¹ * ‖WithLp.toLp 2 (lowerIndex (massShellVec m p))‖) := by
          field_simp [hpi]
  constructor
  · rw [spacetimePosWavePairing_eq_fourier]
    calc ‖𝓕 (pauliJordanCutoff (lt_of_lt_of_le zero_lt_one hR) f) _‖
        ≤ K * (1 + ‖-(2 * π)⁻¹ • WithLp.toLp 2 (lowerIndex (massShellVec m p))‖) ^ (-(2 : ℝ)) :=
          hbd R hR _
      _ ≤ K * ((2 * π) ^ 2 * (1 + ‖p‖) ^ (-((2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (rpow_neg_inv_two_pi_le' hnorm_pos 2) hK
      _ = K * (2 * π) ^ 2 * (1 + ‖p‖) ^ (-(2 : ℝ)) := by norm_num; ring
  · rw [spacetimeNegWavePairing_eq_fourier]
    calc ‖𝓕 (pauliJordanCutoff (lt_of_lt_of_le zero_lt_one hR) f) _‖
        ≤ K * (1 + ‖(2 * π)⁻¹ • WithLp.toLp 2 (lowerIndex (massShellVec m p))‖) ^ (-(2 : ℝ)) :=
          hbd R hR _
      _ ≤ K * ((2 * π) ^ 2 * (1 + ‖p‖) ^ (-((2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (rpow_neg_inv_two_pi_le' hnorm_neg 2) hK
      _ = K * (2 * π) ^ 2 * (1 + ‖p‖) ^ (-(2 : ℝ)) := by norm_num; ring

private theorem tendsto_spacetimeWave_cutoff (m : ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (p : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun n : ℕ ↦
        spacetimePosWavePairing m (pauliJordanCutoff (by positivity : (0 : ℝ) < (n + 1 : ℝ)) f) p)
        atTop (𝓝 (spacetimePosWavePairing m f p)) ∧
      Tendsto (fun n : ℕ ↦
        spacetimeNegWavePairing m (pauliJordanCutoff (by positivity : (0 : ℝ) < (n + 1 : ℝ)) f) p)
        atTop (𝓝 (spacetimeNegWavePairing m f p)) := by
  have hlim : ∀ (σ : ℂ), (σ = Complex.I ∨ σ = -Complex.I) →
      Tendsto (fun n : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin 4),
          Complex.exp (σ * (minkowskiDot (massShellVec m p) x : ℂ)) *
            pauliJordanCutoff (by positivity : (0 : ℝ) < (n + 1 : ℝ)) f x)
        atTop
        (𝓝 (∫ x : EuclideanSpace ℝ (Fin 4),
          Complex.exp (σ * (minkowskiDot (massShellVec m p) x : ℂ)) * f x)) := by
    intro σ hσ
    have hdot : Continuous (fun x : EuclideanSpace ℝ (Fin 4) ↦
        minkowskiDot (massShellVec m p) x) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 4) ↦ minkowskiDot (massShellVec m p) x) =
          fun x ↦ -(massShellVec m p 0 * x 0) + massShellVec m p 1 * x 1 +
            massShellVec m p 2 * x 2 + massShellVec m p 3 * x 3 := by
        funext x; exact minkowskiDot_eq _ _
      rw [heq]
      have hcomp (μ : Fin 4) : Continuous (fun x : EuclideanSpace ℝ (Fin 4) ↦ x μ) :=
        PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) μ
      fun_prop
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 4) ↦
        Complex.exp (σ * (minkowskiDot (massShellVec m p) x : ℂ)) *
          pauliJordanCutoff (by positivity : (0 : ℝ) < (n + 1 : ℝ)) f x) volume := fun n ↦
      Continuous.aestronglyMeasurable
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp hdot))).mul
          (pauliJordanCutoff (by positivity : (0 : ℝ) < (n + 1 : ℝ)) f).continuous)
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖) hmeas
      f.integrable.norm ?_ ?_
    · intro n
      filter_upwards with x
      have hnorm_exp : ‖Complex.exp (σ * (minkowskiDot (massShellVec m p) x : ℂ))‖ = 1 := by
        rcases hσ with rfl | rfl
        · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        · rw [show -Complex.I * (minkowskiDot (massShellVec m p) x : ℂ) =
              ((-(minkowskiDot (massShellVec m p) x) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hnorm_exp, one_mul]
      exact norm_pauliJordanCutoff_le _ f x
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      have hev : ∀ᶠ n : ℕ in atTop,
          pauliJordanCutoff (by positivity : (0 : ℝ) < (n + 1 : ℝ)) f x = f x := by
        rw [Filter.eventually_atTop]
        refine ⟨Nat.ceil ‖x‖, fun n hn ↦ ?_⟩
        have hn1 : ‖x‖ < (n + 1 : ℝ) := by
          have := Nat.le_ceil ‖x‖
          have hn' : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hmem : ((n + 1 : ℝ)⁻¹ • x) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4))
            bump4.rIn := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (n + 1 : ℝ)))]
          have : (n + 1 : ℝ)⁻¹ * ‖x‖ ≤ 1 := by
            rw [inv_mul_le_one₀ (by positivity)]
            exact hn1.le
          simpa [bump4] using this
        rw [pauliJordanCutoff_apply, bump4C, bump4.one_of_mem_closedBall hmem, Complex.ofReal_one,
          one_mul]
      refine (tendsto_const_nhds (x := Complex.exp (σ * (minkowskiDot (massShellVec m p) x : ℂ)) *
          f x)).congr' ?_
      filter_upwards [hev] with n hn
      rw [hn]
  exact ⟨by simpa only [spacetimePosWavePairing_apply] using hlim Complex.I (Or.inl rfl),
    by simpa only [spacetimeNegWavePairing_apply] using hlim (-Complex.I) (Or.inr rfl)⟩

private theorem pauliJordanPos_cutoff_tendsto {m : ℝ} (hm : 0 < m)
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    Tendsto (fun n : ℕ ↦
        pauliJordanPos m (pauliJordanCutoff (by positivity : (0 : ℝ) < (n + 1 : ℝ)) f)
          (pauliJordanCutoff (by positivity : (0 : ℝ) < (n + 1 : ℝ)) g))
      atTop (𝓝 (pauliJordanPos m f g)) := by
  obtain ⟨C₁, hC₁, hf⟩ := exists_uniform_bound_spacetimeWave_cutoff m f
  obtain ⟨C₂, hC₂, hg⟩ := exists_uniform_bound_spacetimeWave_cutoff m g
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < 4 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hbound_int : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      ((2 * m)⁻¹ * C₁ * C₂) * (1 + ‖p‖) ^ (-(4 : ℝ))) :=
    (integrable_one_add_norm hdim).const_mul _
  refine tendsto_integral_of_dominated_convergence _ ?_ hbound_int ?_ ?_
  · intro n
    exact (((continuous_inv_two_massShellEnergy hm).mul
      (continuous_spacetimePosWavePairing m _)).mul
      (continuous_spacetimeNegWavePairing m _)).aestronglyMeasurable
  · intro n
    refine Filter.Eventually.of_forall fun p ↦ ?_
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith
    have hpos : 0 < 1 + ‖p‖ := by positivity
    have hrpow : (1 + ‖p‖) ^ (-(2 : ℝ)) * (1 + ‖p‖) ^ (-(2 : ℝ)) =
        (1 + ‖p‖) ^ (-(4 : ℝ)) := by rw [← Real.rpow_add hpos]; norm_num
    rw [norm_mul, norm_mul]
    calc ‖(((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ)‖ *
            ‖spacetimePosWavePairing m (pauliJordanCutoff _ f) p‖ *
            ‖spacetimeNegWavePairing m (pauliJordanCutoff _ g) p‖
        ≤ (2 * m)⁻¹ * (C₁ * (1 + ‖p‖) ^ (-(2 : ℝ))) *
            (C₂ * (1 + ‖p‖) ^ (-(2 : ℝ))) := by
          gcongr
          · exact norm_inv_two_massShellEnergy_le hm p
          · exact (hf (n + 1) hn1 p).1
          · exact (hg (n + 1) hn1 p).2
      _ = (2 * m)⁻¹ * C₁ * C₂ * (1 + ‖p‖) ^ (-(4 : ℝ)) := by rw [← hrpow]; ring
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    exact (tendsto_const_nhds.mul (tendsto_spacetimeWave_cutoff m f p).1).mul
      (tendsto_spacetimeWave_cutoff m g p).2

/-- Approximation of arbitrary Schwartz test functions `f, g` by compactly supported Schwartz
functions `fₙ, gₙ` preserving `tsupport` and converging in `pauliJordan m`. -/
theorem exists_compactSupport_tendsto_pauliJordan {m : ℝ} (hm : 0 < m)
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    ∃ (fₙ gₙ : ℕ → 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)),
      (∀ n, HasCompactSupport (fₙ n : EuclideanSpace ℝ (Fin 4) → ℂ)) ∧
      (∀ n, HasCompactSupport (gₙ n : EuclideanSpace ℝ (Fin 4) → ℂ)) ∧
      (∀ n, tsupport (fₙ n : EuclideanSpace ℝ (Fin 4) → ℂ) ⊆
        tsupport (f : EuclideanSpace ℝ (Fin 4) → ℂ)) ∧
      (∀ n, tsupport (gₙ n : EuclideanSpace ℝ (Fin 4) → ℂ) ⊆
        tsupport (g : EuclideanSpace ℝ (Fin 4) → ℂ)) ∧
      Tendsto (fun n ↦ pauliJordan m (fₙ n) (gₙ n)) atTop (𝓝 (pauliJordan m f g)) := by
  refine ⟨fun n ↦ pauliJordanCutoff (by positivity : (0 : ℝ) < (n + 1 : ℝ)) f,
    fun n ↦ pauliJordanCutoff (by positivity : (0 : ℝ) < (n + 1 : ℝ)) g,
    fun n ↦ hasCompactSupport_pauliJordanCutoff _ f,
    fun n ↦ hasCompactSupport_pauliJordanCutoff _ g,
    fun n ↦ tsupport_pauliJordanCutoff_subset _ f,
    fun n ↦ tsupport_pauliJordanCutoff_subset _ g, ?_⟩
  simp_rw [pauliJordan_apply, pauliJordanNeg_apply]
  exact (pauliJordanPos_cutoff_tendsto hm f g).sub (pauliJordanPos_cutoff_tendsto hm g f)

end Papers.arxiv_2304_11394
