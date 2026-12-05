module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Chao Yin, Andrew Lucas,
   "Locality bounds for quantum dynamics at low energy", arXiv:2310.02856,
   https://arxiv.org/abs/2310.02856, DOI: https://doi.org/10.1103/PhysRevB.109.094310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2310_02856.LatticeOneDim

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Twisted Lattice Laplacian, Torus Fourier Diagonalization, and Symbol Bounds

This module formalizes the translation-invariant exponentially conjugated ("twisted") discrete
Laplacian on `ℓ²(ℤ) = lp (fun _ : ℤ ↦ ℂ) 2`, its exact unitary diagonalization via the orthonormal
Fourier basis `fourierBasis` on `AddCircle (2 * Real.pi)`, sharp dispersion-symbol bounds for
`α = 1` and `α = 2`, a universal `sinh^(2α)(μ / 2)` bound for all `α ≥ 1`, and an explicit rational
counterexample at `α = 3` refuting the literal prefactor `4^α` in Appendix A Eq. (A10).

## Main declarations

* **Twisted discrete Laplacian on `ℓ²(ℤ)`**:
  * `twistedLaplacian`, `twistedLaplacian_def`, `twistedLaplacian_apply`, `twistedLaplacian_zero`,
    `adjoint_twistedLaplacian`, `adjoint_twistedLaplacian_pow`: bounded operator
    `2 I - e^{-μ/2} S - e^{μ/2} S⁻¹` and its Hilbert-space adjoint symmetry `μ ↦ -μ`.
* **Fourier-torus symbol and exact unitary diagonalization**:
  * `twistedSymbolCircle`, `twistedSymbolCircle_apply`, `twistedSymbolReal`,
    `twistedSymbolReal_re`, `twistedSymbolReal_im`, `twistedSymbolCircle_coe`,
    `twistedSymbolCircle_neg`: continuous symbol on `AddCircle (2 * Real.pi)` and `2π`-periodic
    real-argument dispersion formula `2 - 2 cos x cosh(μ/2) - 2 i sin x sinh(μ/2)`.
  * `fourierBasis_symm_twistedLaplacian_pow_ae`,
    `neg_re_inner_twistedLaplacian_pow_add_adjoint_le`: exact unitary equivalence of
    `twistedLaplacian μ ^ α` with pointwise multiplication by `twistedSymbolCircle μ ^ α` on
    `L²(AddCircle (2 * Real.pi))`, and Parseval quadratic-form bound on `ℓ²(ℤ)`.
* **Dispersion symbol bounds and `α = 3` counterexample**:
  * `neg_two_mul_re_twistedSymbolReal_le_alpha_one`,
    `neg_re_inner_twistedLaplacian_alpha_one_le`: exact `4 sinh²(μ/2)` bound for `α = 1`.
  * `neg_two_mul_re_twistedSymbolReal_le_alpha_two`,
    `neg_re_inner_twistedLaplacian_alpha_two_le`: exact `16 sinh⁴(μ/2)` bound for `α = 2`.
  * `thermalUniversalConst`, `thermalUniversalConst_pos`,
    `neg_two_mul_re_twistedSymbolReal_pow_le_universal`,
    `neg_re_inner_twistedLaplacian_pow_le_universal`: universal `K_α sinh^(2α)(μ/2)` bound for
    every `α ≥ 1` with `K_α = 2 * (6 α + 1)^(2 α)`.
  * `erratum_thermal_sinh_bound_alpha_three_counterexample`: finite-support wavepacket on `ℓ²(ℤ)`
    violating the `4^3 sinh^6(μ/2)` quadratic-form bound at `α = 3` and `μ = 2 log(5/4)`.

## Source correspondence

Corresponds to Appendix A (`\label{startarg}`, lines 683–715) of
`main.tex` (`arXiv:2310.02856v1`):
* Exponentially conjugated kinetic generator `F^{-1/2} {F, H - V} F^{-1/2}` (lines 703–712).
* Plane-wave diagonalization and `sinh^(2α)(μ/2)` growth bound (`\label{startarg}`, line 713).

## Formalization Notes

* In `arXiv:2310.02856v1` Appendix A (`\label{startarg}`, line 713, Eq. A10), the plane-wave
  minimum of `2 Re((2 - 2 cos k cosh(μ/2) - 2 i sin k sinh(μ/2))^α)` is stated to satisfy
  `-2 Re(λ(k, μ)^α) ≤ 4^α sinh^(2α)(μ/2)` for all `α ≥ 1`. While exact at `α = 1` (`4 sinh²(μ/2)`)
  and `α = 2` (`16 sinh⁴(μ/2)`), at `α = 3` the imaginary part `2 sin k sinh(μ/2)` scales as
  `O(|k| μ)` near `k = 0` whereas `2(1 - cos k)` scales as `O(k²)`, making the small-`μ` sharp
  prefactor larger than `4^3 = 64`. `erratum_thermal_sinh_bound_alpha_three_counterexample`
  exhibits a nonzero compactly supported state `ϕ ∈ ℓ²(ℤ)` at `μ = 2 log(5/4)` violating Eq. (A10)
  with prefactor `4^3`, while `neg_two_mul_re_twistedSymbolReal_pow_le_universal` establishes the
  repaired bound with explicit constant `thermalUniversalConst α > 0` for all `α ≥ 1`.
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology AddCircle
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

namespace Papers.arxiv_2310_02856

/-! ### 1. Twisted Discrete Laplacian on `ℓ²(ℤ)` -/

section TwistedLaplacian

private lemma equiv_addRight_one_symm_apply (n : ℤ) :
    (Equiv.addRight (1 : ℤ)).symm n = n - 1 :=
  (Equiv.addRight (1 : ℤ)).symm_apply_eq.mpr (by simp)

/-- Translation-invariant exponentially conjugated discrete Laplacian
`twistedLaplacian μ = 2 I - e^{-μ/2} S - e^{μ/2} S⁻¹` on `ℓ²(ℤ)`, representing
`F^{1/2} Δ_lat F^{-1/2}` for `F = ∑_n e^{μ n} |n⟩⟨n|`. -/
def twistedLaplacian (μ : ℝ) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (2 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2) -
    ((Real.exp (-μ / 2) : ℝ) : ℂ) • lpShiftEquiv (Equiv.addRight (1 : ℤ)) -
    ((Real.exp (μ / 2) : ℝ) : ℂ) • lpShiftEquiv (Equiv.addRight (1 : ℤ)).symm

/-- Definitional unfolding of `twistedLaplacian`. -/
theorem twistedLaplacian_def (μ : ℝ) :
    twistedLaplacian μ =
      (2 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2) -
        ((Real.exp (-μ / 2) : ℝ) : ℂ) • lpShiftEquiv (Equiv.addRight (1 : ℤ)) -
        ((Real.exp (μ / 2) : ℝ) : ℂ) • lpShiftEquiv (Equiv.addRight (1 : ℤ)).symm := by
  rfl

/-- Pointwise coordinate formula
`(twistedLaplacian μ ψ) n = 2 ψ n - e^{-μ/2} ψ (n + 1) - e^{μ/2} ψ (n - 1)`. -/
@[simp]
theorem twistedLaplacian_apply (μ : ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    twistedLaplacian μ ψ n =
      2 * ψ n - ((Real.exp (-μ / 2) : ℝ) : ℂ) * ψ (n + 1) -
        ((Real.exp (μ / 2) : ℝ) : ℂ) * ψ (n - 1) := by
  rw [twistedLaplacian_def]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, Pi.sub_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpShiftEquiv_apply, Equiv.coe_addRight,
    equiv_addRight_one_symm_apply]

/-- At `μ = 0`, `twistedLaplacian 0` coincides with `latticeLaplacian`. -/
@[simp]
theorem twistedLaplacian_zero : twistedLaplacian 0 = latticeLaplacian := by
  ext ψ n
  simp [twistedLaplacian_apply, latticeLaplacian_apply]

/-- The Hilbert-space adjoint of `twistedLaplacian μ` is `twistedLaplacian (-μ)`. -/
@[simp]
theorem adjoint_twistedLaplacian (μ : ℝ) :
    ContinuousLinearMap.adjoint (twistedLaplacian μ) = twistedLaplacian (-μ) := by
  ext ψ n
  rw [← ContinuousLinearMap.star_eq_adjoint]
  have hstar_neg : star ((Real.exp (-μ / 2) : ℝ) : ℂ) = ((Real.exp (-μ / 2) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hstar_pos : star ((Real.exp (μ / 2) : ℝ) : ℂ) = ((Real.exp (μ / 2) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hstar_two : star (2 : ℂ) = (2 : ℂ) := by simp
  rw [twistedLaplacian_def, star_sub, star_sub, star_smul, star_smul, star_smul, hstar_two,
    hstar_neg, hstar_pos, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_id, adjoint_lpShiftEquiv, adjoint_lpShiftEquiv, Equiv.symm_symm]
  simp only [twistedLaplacian_def, neg_neg, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpShiftEquiv_apply]
  ring

/-- Power adjoint identity `(twistedLaplacian μ ^ α)† = twistedLaplacian (-μ) ^ α`. -/
@[simp]
theorem adjoint_twistedLaplacian_pow (μ : ℝ) (α : ℕ) :
    ContinuousLinearMap.adjoint (twistedLaplacian μ ^ α) = twistedLaplacian (-μ) ^ α := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint,
    adjoint_twistedLaplacian]

end TwistedLaplacian

/-! ### 2. Fourier-Torus Symbol and Unitary Diagonalization -/

section FourierDiagonalization

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Continuous dispersion symbol on the torus `AddCircle (2 * Real.pi)`:
`θ ↦ 2 - e^{-μ/2} e^{-i θ} - e^{μ/2} e^{i θ}`. -/
def twistedSymbolCircle (μ : ℝ) : C(AddCircle (2 * Real.pi), ℂ) :=
  ContinuousMap.const (AddCircle (2 * Real.pi)) (2 : ℂ) -
    ((Real.exp (-μ / 2) : ℝ) : ℂ) • fourier (-1) -
    ((Real.exp (μ / 2) : ℝ) : ℂ) • fourier 1

/-- Pointwise evaluation of `twistedSymbolCircle`. -/
@[simp]
theorem twistedSymbolCircle_apply (μ : ℝ) (θ : AddCircle (2 * Real.pi)) :
    twistedSymbolCircle μ θ =
      2 - ((Real.exp (-μ / 2) : ℝ) : ℂ) * fourier (-1) θ -
        ((Real.exp (μ / 2) : ℝ) : ℂ) * fourier 1 θ := by
  simp [twistedSymbolCircle]

/-- Complex dispersion symbol in real wavenumber coordinates `x : ℝ`:
`2 - 2 cos x cosh(μ / 2) - 2 i sin x sinh(μ / 2)`. -/
def twistedSymbolReal (μ x : ℝ) : ℂ :=
  ((2 - 2 * Real.cos x * Real.cosh (μ / 2) : ℝ) : ℂ) -
    ((2 * Real.sin x * Real.sinh (μ / 2) : ℝ) : ℂ) * Complex.I

/-- Real part of `twistedSymbolReal μ x`. -/
@[simp]
theorem twistedSymbolReal_re (μ x : ℝ) :
    (twistedSymbolReal μ x).re = 2 - 2 * Real.cos x * Real.cosh (μ / 2) := by
  simp only [twistedSymbolReal, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero]

/-- Imaginary part of `twistedSymbolReal μ x`. -/
@[simp]
theorem twistedSymbolReal_im (μ x : ℝ) :
    (twistedSymbolReal μ x).im = -(2 * Real.sin x * Real.sinh (μ / 2)) := by
  simp only [twistedSymbolReal, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_sub]

/-- On quotient representatives `(x : AddCircle (2 * Real.pi))`, `twistedSymbolCircle μ` coincides
with `twistedSymbolReal μ x`. -/
theorem twistedSymbolCircle_coe (μ x : ℝ) :
    twistedSymbolCircle μ (x : AddCircle (2 * Real.pi)) = twistedSymbolReal μ x := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have harg : 2 * Real.pi * x / (2 * Real.pi) = x := by
    rw [mul_div_cancel_left₀ x h2pi]
  rw [twistedSymbolCircle_apply, TauCeti.fourier_neg_one_coe_apply, TauCeti.fourier_one_coe_apply,
    harg, twistedSymbolReal, Real.cosh_eq, Real.sinh_eq, show -μ / 2 = -(μ / 2) by ring]
  push_cast
  ring

/-- Negating `μ` conjugates the torus dispersion symbol:
`twistedSymbolCircle (-μ) θ = conj (twistedSymbolCircle μ θ)`. -/
theorem twistedSymbolCircle_neg (μ : ℝ) (θ : AddCircle (2 * Real.pi)) :
    twistedSymbolCircle (-μ) θ = conj (twistedSymbolCircle μ θ) := by
  have hf1 : conj (fourier (T := 2 * Real.pi) 1 θ) = fourier (T := 2 * Real.pi) (-1) θ :=
    fourier_neg.symm
  have hf_neg1 : conj (fourier (T := 2 * Real.pi) (-1) θ) = fourier (T := 2 * Real.pi) 1 θ := by
    simpa using (fourier_neg (T := 2 * Real.pi) (n := -1) (x := θ)).symm
  rw [twistedSymbolCircle_apply, twistedSymbolCircle_apply, map_sub, map_sub, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, hf1, hf_neg1, neg_neg]
  simp only [map_ofNat]
  ring

private lemma fourierBasis_symm_shift_pos (h : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))) :
    (fourierBasis (T := 2 * Real.pi)).repr.symm
        (lpShiftEquiv (Equiv.addRight (1 : ℤ)) ((fourierBasis (T := 2 * Real.pi)).repr h)) =
      (fourierLp (T := 2 * Real.pi) ∞ (-1) • h : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))) := by
  apply (fourierBasis (T := 2 * Real.pi)).repr.injective
  ext m
  rw [LinearIsometryEquiv.apply_symm_apply, lpShiftEquiv_apply, Equiv.coe_addRight,
    fourierBasis_repr, fourierBasis_repr, TauCeti.fourierCoeff_fourierLp_smul, sub_neg_eq_add]

private lemma fourierBasis_symm_shift_neg (h : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))) :
    (fourierBasis (T := 2 * Real.pi)).repr.symm
        (lpShiftEquiv (Equiv.addRight (1 : ℤ)).symm ((fourierBasis (T := 2 * Real.pi)).repr h)) =
      (fourierLp (T := 2 * Real.pi) ∞ 1 • h : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))) := by
  apply (fourierBasis (T := 2 * Real.pi)).repr.injective
  ext m
  rw [LinearIsometryEquiv.apply_symm_apply, lpShiftEquiv_apply, equiv_addRight_one_symm_apply,
    fourierBasis_repr, fourierBasis_repr, TauCeti.fourierCoeff_fourierLp_smul]

private lemma fourierBasis_symm_twistedLaplacian_ae (μ : ℝ)
    (h : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))) :
    ⇑((fourierBasis (T := 2 * Real.pi)).repr.symm
        (twistedLaplacian μ ((fourierBasis (T := 2 * Real.pi)).repr h)))
      =ᵐ[haarAddCircle (T := 2 * Real.pi)]
      fun θ ↦ twistedSymbolCircle μ θ * h θ := by
  set U := (fourierBasis (T := 2 * Real.pi)).repr
  have hexpand : U.symm (twistedLaplacian μ (U h)) =
      (2 : ℂ) • h -
        ((Real.exp (-μ / 2) : ℝ) : ℂ) •
          (fourierLp (T := 2 * Real.pi) ∞ (-1) • h : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))) -
        ((Real.exp (μ / 2) : ℝ) : ℂ) •
          (fourierLp (T := 2 * Real.pi) ∞ 1 • h : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))) := by
    rw [twistedLaplacian_def, sub_apply, sub_apply, smul_apply, smul_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_sub, map_sub, map_smul, map_smul, map_smul,
      U.symm_apply_apply, fourierBasis_symm_shift_pos, fourierBasis_symm_shift_neg]
  rw [hexpand]
  set u₁ : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)) := fourierLp (T := 2 * Real.pi) ∞ (-1) • h
  set u₂ : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)) := fourierLp (T := 2 * Real.pi) ∞ 1 • h
  set c₁ : ℂ := ((Real.exp (-μ / 2) : ℝ) : ℂ)
  set c₂ : ℂ := ((Real.exp (μ / 2) : ℝ) : ℂ)
  filter_upwards [Lp.coeFn_sub ((2 : ℂ) • h - c₁ • u₁) (c₂ • u₂),
    Lp.coeFn_sub ((2 : ℂ) • h) (c₁ • u₁),
    Lp.coeFn_smul (2 : ℂ) h, Lp.coeFn_smul c₁ u₁, Lp.coeFn_smul c₂ u₂,
    TauCeti.coeFn_fourierLp_smul (T := 2 * Real.pi) (-1) h,
    TauCeti.coeFn_fourierLp_smul (T := 2 * Real.pi) 1 h] with θ hsub1 hsub2 h2 hc1 hc2 hf1 hf2
  rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, h2, hc1, hc2, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, hf1, hf2, twistedSymbolCircle_apply]
  ring

/-- **Exact Fourier-torus unitary diagonalization**: under the isometric isomorphism
`fourierBasis.repr : L²(AddCircle (2π)) ≃ₗᵢ[ℂ] ℓ²(ℤ)`, the operator `twistedLaplacian μ ^ α` is
unitarily equivalent to pointwise multiplication by `(twistedSymbolCircle μ θ) ^ α`. -/
theorem fourierBasis_symm_twistedLaplacian_pow_ae (μ : ℝ) (α : ℕ)
    (g : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))) :
    ⇑((fourierBasis (T := 2 * Real.pi)).repr.symm
        ((twistedLaplacian μ ^ α) ((fourierBasis (T := 2 * Real.pi)).repr g)))
      =ᵐ[haarAddCircle (T := 2 * Real.pi)]
      fun θ ↦ (twistedSymbolCircle μ θ) ^ α * g θ := by
  set U := (fourierBasis (T := 2 * Real.pi)).repr
  induction α with
  | zero =>
    rw [pow_zero, one_apply_eq_self, U.symm_apply_apply]
    filter_upwards with θ
    rw [pow_zero, one_mul]
  | succ α ih =>
    let hα : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)) := U.symm ((twistedLaplacian μ ^ α) (U g))
    have hstep : U.symm ((twistedLaplacian μ ^ (α + 1)) (U g)) =
        U.symm (twistedLaplacian μ (U hα)) := by
      rw [pow_succ', mul_apply_eq_comp, U.apply_symm_apply]
    rw [hstep]
    filter_upwards [fourierBasis_symm_twistedLaplacian_ae μ hα, ih] with θ h1 h2
    rw [h1, h2, pow_succ', mul_assoc]

/-- **Parseval quadratic-form bound for `twistedLaplacian`**: if
`-2 * Re((twistedSymbolReal μ x)^α) ≤ B` for all real wavenumbers `x : ℝ`, then for every
`ϕ ∈ ℓ²(ℤ)`:
`-Re ⟪ϕ, (twistedLaplacian μ ^ α + (twistedLaplacian μ)† ^ α) ϕ⟫ ≤ B * ‖ϕ‖ ^ 2`. -/
theorem neg_re_inner_twistedLaplacian_pow_add_adjoint_le {μ B : ℝ} {α : ℕ}
    (hB : ∀ x : ℝ, -2 * ((twistedSymbolReal μ x) ^ α).re ≤ B)
    (ϕ : lp (fun _ : ℤ ↦ ℂ) 2) :
    -(⟪ϕ, ((twistedLaplacian μ ^ α) +
        (ContinuousLinearMap.adjoint (twistedLaplacian μ) ^ α)) ϕ⟫_ℂ).re ≤
      B * ‖ϕ‖ ^ 2 := by
  set U := (fourierBasis (T := 2 * Real.pi)).repr
  let g : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)) := U.symm ϕ
  have hUg : U g = ϕ := U.apply_symm_apply ϕ
  have hnorm : ‖g‖ ^ 2 = ‖ϕ‖ ^ 2 := by rw [← hUg, U.norm_map]
  let h₁ : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)) := U.symm ((twistedLaplacian μ ^ α) (U g))
  let h₂ : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)) :=
    U.symm ((twistedLaplacian (-μ) ^ α) (U g))
  have hϕ1 : (twistedLaplacian μ ^ α) ϕ = U h₁ := by
    rw [← hUg]; exact (U.apply_symm_apply _).symm
  have hϕ2 : (twistedLaplacian (-μ) ^ α) ϕ = U h₂ := by
    rw [← hUg]; exact (U.apply_symm_apply _).symm
  have hinner_eq :
      ⟪ϕ, ((twistedLaplacian μ ^ α) +
          (ContinuousLinearMap.adjoint (twistedLaplacian μ) ^ α)) ϕ⟫_ℂ =
        ⟪g, h₁ + h₂⟫_ℂ := by
    rw [adjoint_twistedLaplacian, add_apply, hϕ1, hϕ2, ← map_add, ← hUg, U.inner_map_map]
  have hre_int :
      -(⟪g, h₁ + h₂⟫_ℂ).re =
        ∫ θ, -(⟪g θ, (h₁ + h₂) θ⟫_ℂ).re ∂haarAddCircle (T := 2 * Real.pi) := by
    have hir := Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) g (h₁ + h₂))
    simp only [Complex.reCLM_apply] at hir
    rw [L2.inner_def, ← hir, ← integral_neg]
  have hae_pointwise :
      (fun θ ↦ -(⟪g θ, (h₁ + h₂) θ⟫_ℂ).re)
        =ᵐ[haarAddCircle (T := 2 * Real.pi)]
        fun θ ↦ (-2 * ((twistedSymbolCircle μ θ) ^ α).re) * ‖g θ‖ ^ 2 := by
    filter_upwards [Lp.coeFn_add h₁ h₂, fourierBasis_symm_twistedLaplacian_pow_ae μ α g,
      fourierBasis_symm_twistedLaplacian_pow_ae (-μ) α g] with θ hadd hae1 hae2
    rw [hadd, Pi.add_apply, hae1, hae2, twistedSymbolCircle_neg,
      ← map_pow (starRingEnd ℂ) (twistedSymbolCircle μ θ) α, RCLike.inner_apply]
    set z : ℂ := (twistedSymbolCircle μ θ) ^ α
    set w : ℂ := g θ
    change -((z * w + conj z * w) * conj w).re = -2 * z.re * ‖w‖ ^ 2
    have hzw : (z * w + conj z * w) * conj w = (z + conj z) * (conj w * w) := by ring
    have hzz : z + conj z = ((2 * z.re : ℝ) : ℂ) := by
      simpa [two_mul] using Complex.add_conj z
    have hww : conj w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      simpa [RCLike.star_def] using Complex.conj_mul' w
    rw [hzw, hzz, hww, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hcircle_bound : ∀ θ : AddCircle (2 * Real.pi),
      -2 * ((twistedSymbolCircle μ θ) ^ α).re ≤ B := by
    intro θ
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [twistedSymbolCircle_coe]
    exact hB x
  have hint_lhs : Integrable (fun θ ↦ -(⟪g θ, (h₁ + h₂) θ⟫_ℂ).re)
      (haarAddCircle (T := 2 * Real.pi)) :=
    (Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) g (h₁ + h₂))).neg
  have hint_sq : Integrable (fun θ ↦ ‖g θ‖ ^ 2) (haarAddCircle (T := 2 * Real.pi)) := by
    have hi := Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) g g)
    refine hi.congr (Eventually.of_forall fun θ ↦ ?_)
    change (⟪g θ, g θ⟫_ℂ).re = ‖g θ‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hnorm_int : ∫ θ, ‖g θ‖ ^ 2 ∂haarAddCircle (T := 2 * Real.pi) = ‖g‖ ^ 2 := by
    have hgg : (⟪g, g⟫_ℂ).re = ‖g‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hir := Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) g g)
    simp only [Complex.reCLM_apply] at hir
    rw [← hgg, L2.inner_def, ← hir]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    change ‖g θ‖ ^ 2 = (⟪g θ, g θ⟫_ℂ).re
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hinner_eq, hre_int]
  calc ∫ θ, -(⟪g θ, (h₁ + h₂) θ⟫_ℂ).re ∂haarAddCircle (T := 2 * Real.pi)
      ≤ ∫ θ, B * ‖g θ‖ ^ 2 ∂haarAddCircle (T := 2 * Real.pi) := by
        refine integral_mono_ae hint_lhs (hint_sq.const_mul B) ?_
        filter_upwards [hae_pointwise] with θ hθ
        rw [hθ]
        exact mul_le_mul_of_nonneg_right (hcircle_bound θ) (sq_nonneg _)
    _ = B * ∫ θ, ‖g θ‖ ^ 2 ∂haarAddCircle (T := 2 * Real.pi) := integral_const_mul B _
    _ = B * ‖ϕ‖ ^ 2 := by rw [hnorm_int, hnorm]

end FourierDiagonalization

/-! ### 3. Symbol Bounds (`α = 1, 2` and Universal `α ≥ 1`) and `α = 3` Counterexample -/

section SymbolBoundsAndCounterexample

private lemma one_le_cosh (u : ℝ) : 1 ≤ Real.cosh u := by
  have he : 0 < Real.exp u := Real.exp_pos u
  have hprod : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq : 0 ≤ (Real.exp u - 1) ^ 2 := sq_nonneg _
  rw [Real.cosh_eq]
  nlinarith

private lemma abs_cos_le_one' (x : ℝ) : |Real.cos x| ≤ 1 :=
  abs_le.mpr ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩

/-- **Exact `α = 1` dispersion symbol bound** (`\label{startarg}` at `α = 1`):
`-2 Re(twistedSymbolReal μ x) ≤ 4 sinh²(μ / 2)` for all `μ, x : ℝ`. -/
theorem neg_two_mul_re_twistedSymbolReal_le_alpha_one (μ x : ℝ) :
    -2 * ((twistedSymbolReal μ x) ^ 1).re ≤ (4 : ℝ) ^ 1 * Real.sinh (μ / 2) ^ (2 * 1) := by
  rw [pow_one, twistedSymbolReal_re]
  have hcos : Real.cos x ≤ 1 := Real.cos_le_one x
  have hcosh1 : 1 ≤ Real.cosh (μ / 2) := one_le_cosh (μ / 2)
  have hid : Real.cosh (μ / 2) ^ 2 - Real.sinh (μ / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (μ / 2)
  nlinarith

/-- **Exact `α = 1` quadratic-form bound** on `ℓ²(ℤ)`. -/
theorem neg_re_inner_twistedLaplacian_alpha_one_le (μ : ℝ) (ϕ : lp (fun _ : ℤ ↦ ℂ) 2) :
    -(⟪ϕ, ((twistedLaplacian μ ^ 1) +
        (ContinuousLinearMap.adjoint (twistedLaplacian μ) ^ 1)) ϕ⟫_ℂ).re ≤
      (4 : ℝ) ^ 1 * Real.sinh (μ / 2) ^ (2 * 1) * ‖ϕ‖ ^ 2 :=
  neg_re_inner_twistedLaplacian_pow_add_adjoint_le
    (neg_two_mul_re_twistedSymbolReal_le_alpha_one μ) ϕ

/-- **Exact `α = 2` dispersion symbol bound** (`\label{startarg}` at `α = 2`):
`-2 Re((twistedSymbolReal μ x)^2) ≤ 16 sinh⁴(μ / 2)` for all `μ, x : ℝ`. -/
theorem neg_two_mul_re_twistedSymbolReal_le_alpha_two (μ x : ℝ) :
    -2 * ((twistedSymbolReal μ x) ^ 2).re ≤ (4 : ℝ) ^ 2 * Real.sinh (μ / 2) ^ (2 * 2) := by
  set c := Real.cos x
  set s := Real.sin x
  set C := Real.cosh (μ / 2)
  set S := Real.sinh (μ / 2)
  have hre2 : ((twistedSymbolReal μ x) ^ 2).re = (2 - 2 * c * C) ^ 2 - (2 * s * S) ^ 2 := by
    rw [twistedSymbolReal, sq, Complex.mul_re]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero, zero_sub]
    ring
  rw [hre2]
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have hCS : C ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (μ / 2)
  have hpos : 0 < 1 + 2 * S ^ 2 := by positivity
  have hkey : (1 + 2 * S ^ 2) *
      ((4 : ℝ) ^ 2 * S ^ (2 * 2) - (-2 * ((2 - 2 * c * C) ^ 2 - (2 * s * S) ^ 2))) =
      8 * (((1 + 2 * S ^ 2) * c - C) ^ 2 + 4 * S ^ 6) := by
    linear_combination -8 * (1 + 2 * S ^ 2) * S ^ 2 * hsc + 8 * ((1 + 2 * S ^ 2) * c ^ 2 - 1) * hCS
  have hnn : 0 ≤ 8 * (((1 + 2 * S ^ 2) * c - C) ^ 2 + 4 * S ^ 6) := by
    have hS6 : 0 ≤ S ^ 6 := Even.pow_nonneg ⟨3, rfl⟩ S
    nlinarith [sq_nonneg ((1 + 2 * S ^ 2) * c - C)]
  nlinarith

/-- **Exact `α = 2` quadratic-form bound** on `ℓ²(ℤ)`. -/
theorem neg_re_inner_twistedLaplacian_alpha_two_le (μ : ℝ) (ϕ : lp (fun _ : ℤ ↦ ℂ) 2) :
    -(⟪ϕ, ((twistedLaplacian μ ^ 2) +
        (ContinuousLinearMap.adjoint (twistedLaplacian μ) ^ 2)) ϕ⟫_ℂ).re ≤
      (4 : ℝ) ^ 2 * Real.sinh (μ / 2) ^ (2 * 2) * ‖ϕ‖ ^ 2 :=
  neg_re_inner_twistedLaplacian_pow_add_adjoint_le
    (neg_two_mul_re_twistedSymbolReal_le_alpha_two μ) ϕ

/-- Explicit universal symbol-bound constant `K_α = 2 * (6 α + 1)^(2 α) > 0` for arbitrary lattice
kinetic order `α ≥ 1`. -/
def thermalUniversalConst (α : ℕ) : ℝ :=
  2 * (6 * (α : ℝ) + 1) ^ (2 * α)

/-- `thermalUniversalConst α` is strictly positive for every `α : ℕ`. -/
theorem thermalUniversalConst_pos (α : ℕ) : 0 < thermalUniversalConst α := by
  rw [thermalUniversalConst]
  positivity

private lemma one_add_pow_le_one_add_two_mul {y : ℝ} (hy : 0 ≤ y) (n : ℕ)
    (hny : (n : ℝ) * y ≤ 1 / 2) :
    (1 + y) ^ n ≤ 1 + 2 * (n : ℝ) * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn_le : (n : ℝ) * y ≤ 1 / 2 := by
      push_cast at hny
      linarith
    have hstep := mul_le_mul_of_nonneg_right (ih hn_le) (by linarith : 0 ≤ 1 + y)
    rw [pow_succ]
    push_cast
    nlinarith

/-- **Universal dispersion symbol bound for all `α ≥ 1`**:
`-2 Re((twistedSymbolReal μ x)^α) ≤ thermalUniversalConst α * sinh^(2α)(μ / 2)`. -/
theorem neg_two_mul_re_twistedSymbolReal_pow_le_universal {α : ℕ} (hα : 1 ≤ α) (μ x : ℝ) :
    -2 * ((twistedSymbolReal μ x) ^ α).re ≤
      thermalUniversalConst α * Real.sinh (μ / 2) ^ (2 * α) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hα))
  set δ : ℝ := 1 / (6 * (α : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := by
    have h6 : (1 : ℝ) ≤ 6 * (α : ℝ) := by
      have : (1 : ℝ) ≤ (α : ℝ) := Nat.one_le_cast.mpr hα
      linarith
    exact div_le_one_of_le₀ h6 (by positivity)
  set M : ℝ := 6 * (α : ℝ) + 1
  have hM_eq : M = 1 + 1 / δ := by
    dsimp only [M, δ]
    field_simp
    ring
  set u : ℝ := 2 * (1 - Real.cos x)
  have hu_nn : 0 ≤ u := by linarith [Real.cos_le_one x]
  set S : ℝ := |Real.sinh (μ / 2)|
  have hS_nn : 0 ≤ S := abs_nonneg _
  have hS_sq : S ^ 2 = Real.sinh (μ / 2) ^ 2 := sq_abs _
  let w : ℂ :=
    ((-2 * Real.cos x * (Real.cosh (μ / 2) - 1) : ℝ) : ℂ) -
      ((2 * Real.sin x * Real.sinh (μ / 2) : ℝ) : ℂ) * Complex.I
  have hdecomp : twistedSymbolReal μ x = w + (u : ℂ) := by
    rw [twistedSymbolReal]
    dsimp only [w, u]
    push_cast
    ring
  have hw_re_bound : |-2 * Real.cos x * (Real.cosh (μ / 2) - 1)| ≤ S ^ 2 := by
    have hcosh1 : 0 ≤ Real.cosh (μ / 2) - 1 := sub_nonneg.mpr (one_le_cosh (μ / 2))
    have hcos_abs : |Real.cos x| ≤ 1 := abs_cos_le_one' x
    have h1 : |-2 * Real.cos x * (Real.cosh (μ / 2) - 1)| ≤ 2 * (Real.cosh (μ / 2) - 1) := by
      calc |-2 * Real.cos x * (Real.cosh (μ / 2) - 1)|
          = 2 * |Real.cos x| * (Real.cosh (μ / 2) - 1) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hcosh1]; norm_num
        _ ≤ 2 * 1 * (Real.cosh (μ / 2) - 1) := by gcongr
        _ = 2 * (Real.cosh (μ / 2) - 1) := by ring
    have h2 : 2 * (Real.cosh (μ / 2) - 1) ≤ S ^ 2 := by
      rw [hS_sq]
      nlinarith [Real.cosh_sq_sub_sinh_sq (μ / 2), sq_nonneg (Real.cosh (μ / 2) - 1)]
    exact h1.trans h2
  have hw_im_bound : |2 * Real.sin x * Real.sinh (μ / 2)| ≤ δ * u + (1 / δ) * S ^ 2 := by
    have hsin_u : Real.sin x ^ 2 ≤ u := by
      have hsc := Real.sin_sq_add_cos_sq x
      have hc1 : -1 ≤ Real.cos x := Real.neg_one_le_cos x
      have hc2 : Real.cos x ≤ 1 := Real.cos_le_one x
      dsimp only [u]
      nlinarith
    have hsq_le : (2 * Real.sin x * Real.sinh (μ / 2)) ^ 2 ≤ (δ * u + (1 / δ) * S ^ 2) ^ 2 := by
      have hdiff : (δ * u + (1 / δ) * S ^ 2) ^ 2 - (2 * Real.sin x * Real.sinh (μ / 2)) ^ 2 =
          (δ * u - (1 / δ) * S ^ 2) ^ 2 + 4 * (u - Real.sin x ^ 2) * S ^ 2 := by
        have hδ_ne : δ ≠ 0 := hδ_pos.ne'
        rw [hS_sq]
        field_simp
        ring
      nlinarith [sq_nonneg (δ * u - (1 / δ) * S ^ 2), sq_nonneg S]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by positivity))
  have hnorm_w : ‖w‖ ≤ δ * u + M * S ^ 2 := by
    dsimp only [w]
    calc ‖((-2 * Real.cos x * (Real.cosh (μ / 2) - 1) : ℝ) : ℂ) -
            ((2 * Real.sin x * Real.sinh (μ / 2) : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((-2 * Real.cos x * (Real.cosh (μ / 2) - 1) : ℝ) : ℂ)‖ +
            ‖((2 * Real.sin x * Real.sinh (μ / 2) : ℝ) : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ = |-2 * Real.cos x * (Real.cosh (μ / 2) - 1)| +
            |2 * Real.sin x * Real.sinh (μ / 2)| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ S ^ 2 + (δ * u + (1 / δ) * S ^ 2) := add_le_add hw_re_bound hw_im_bound
      _ = δ * u + M * S ^ 2 := by rw [hM_eq]; ring
  have hbinom_complex :
      (w + (u : ℂ)) ^ α =
        ((u ^ α : ℝ) : ℂ) +
          ∑ j ∈ Finset.range α, w ^ (j + 1) * (u : ℂ) ^ (α - (j + 1)) * (α.choose (j + 1) : ℂ) := by
    rw [add_pow, Finset.sum_range_succ']
    simp [add_comm]
  have hbinom_real :
      (‖w‖ + u) ^ α =
        u ^ α +
          ∑ j ∈ Finset.range α, ‖w‖ ^ (j + 1) * u ^ (α - (j + 1)) * (α.choose (j + 1) : ℝ) := by
    rw [add_pow, Finset.sum_range_succ']
    simp [add_comm]
  let rem : ℂ :=
    ∑ j ∈ Finset.range α, w ^ (j + 1) * (u : ℂ) ^ (α - (j + 1)) * (α.choose (j + 1) : ℂ)
  have hnorm_rem : ‖rem‖ ≤ (‖w‖ + u) ^ α - u ^ α := by
    rw [hbinom_real, add_sub_cancel_left]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu_nn,
      Complex.norm_natCast]
  have hre_neg : -((w + (u : ℂ)) ^ α).re ≤ ((1 + δ) * u + M * S ^ 2) ^ α - 2 * u ^ α := by
    have hre_rem : -rem.re ≤ ‖rem‖ :=
      (neg_le_abs rem.re).trans (Complex.abs_re_le_norm rem)
    have hmon : (‖w‖ + u) ^ α ≤ ((1 + δ) * u + M * S ^ 2) ^ α :=
      pow_le_pow_left₀ (by positivity) (by linarith) α
    rw [hbinom_complex, Complex.add_re, Complex.ofReal_re]
    linarith
  have hconv_step :
      ((1 + δ) * u + M * S ^ 2) ^ α ≤
        ((1 + δ) ^ 2) ^ α * u ^ α + M ^ (2 * α) * Real.sinh (μ / 2) ^ (2 * α) := by
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ ↦ z ^ α) := convexOn_pow α
    let a : ℝ := 1 / (1 + δ)
    let b : ℝ := δ / (1 + δ)
    let x₁ : ℝ := (1 + δ) ^ 2 * u
    let x₂ : ℝ := ((1 + δ) / δ) * M * S ^ 2
    have ha0 : 0 ≤ a := by positivity
    have hb0 : 0 ≤ b := by positivity
    have hab : a + b = 1 := by
      dsimp only [a, b]; rw [← add_div, div_self (by positivity)]
    have hx₁ : 0 ≤ x₁ := by positivity
    have hx₂ : 0 ≤ x₂ := by positivity
    have hcomb : a * x₁ + b * x₂ = (1 + δ) * u + M * S ^ 2 := by
      have h1 : 1 + δ ≠ 0 := by positivity
      have h2 : δ ≠ 0 := hδ_pos.ne'
      dsimp only [a, b, x₁, x₂]
      field_simp
    have hj := hconv.2 hx₁ hx₂ ha0 hb0 hab
    simp only [smul_eq_mul] at hj
    rw [hcomb] at hj
    have ha1 : a ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hb1 : b ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hx₂_eq : x₂ = M ^ 2 * Real.sinh (μ / 2) ^ 2 := by
      dsimp only [x₂]
      rw [hS_sq]
      have h1 : (1 + δ) / δ = M := by
        rw [hM_eq]; field_simp; ring
      rw [h1]; ring
    calc ((1 + δ) * u + M * S ^ 2) ^ α
        ≤ a * x₁ ^ α + b * x₂ ^ α := hj
      _ ≤ 1 * x₁ ^ α + 1 * x₂ ^ α := by
          gcongr
      _ = ((1 + δ) ^ 2) ^ α * u ^ α + M ^ (2 * α) * Real.sinh (μ / 2) ^ (2 * α) := by
          rw [one_mul, one_mul, hx₂_eq]
          dsimp only [x₁]
          rw [mul_pow ((1 + δ) ^ 2) u α, mul_pow (M ^ 2) (Real.sinh (μ / 2) ^ 2) α,
            ← pow_mul M 2 α, ← pow_mul (Real.sinh (μ / 2)) 2 α]
  have h1δ_le : ((1 + δ) ^ 2) ^ α ≤ 2 := by
    have hsq_le : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
    have h3δ : (α : ℝ) * (3 * δ) ≤ 1 / 2 := by
      dsimp only [δ]
      have hα_ne : (α : ℝ) ≠ 0 := hα_pos.ne'
      field_simp
      norm_num
    calc ((1 + δ) ^ 2) ^ α
        ≤ (1 + 3 * δ) ^ α := pow_le_pow_left₀ (by positivity) hsq_le α
      _ ≤ 1 + 2 * (α : ℝ) * (3 * δ) :=
          one_add_pow_le_one_add_two_mul (by positivity) α h3δ
      _ ≤ 2 := by linarith
  have hu_pow_le : ((1 + δ) ^ 2) ^ α * u ^ α ≤ 2 * u ^ α :=
    mul_le_mul_of_nonneg_right h1δ_le (pow_nonneg hu_nn α)
  rw [hdecomp, thermalUniversalConst]
  linarith

/-- **Universal quadratic-form bound on `ℓ²(ℤ)`** for every `α ≥ 1`:
`-Re ⟪ϕ, (twistedLaplacian μ ^ α + (twistedLaplacian μ)† ^ α) ϕ⟫ ≤ K_α sinh^(2α)(μ / 2) ‖ϕ‖²`. -/
theorem neg_re_inner_twistedLaplacian_pow_le_universal {α : ℕ} (hα : 1 ≤ α) (μ : ℝ)
    (ϕ : lp (fun _ : ℤ ↦ ℂ) 2) :
    -(⟪ϕ, ((twistedLaplacian μ ^ α) +
        (ContinuousLinearMap.adjoint (twistedLaplacian μ) ^ α)) ϕ⟫_ℂ).re ≤
      thermalUniversalConst α * Real.sinh (μ / 2) ^ (2 * α) * ‖ϕ‖ ^ 2 :=
  neg_re_inner_twistedLaplacian_pow_add_adjoint_le
    (neg_two_mul_re_twistedSymbolReal_pow_le_universal hα μ) ϕ

private lemma twistedLaplacian_linf_bound {μ B : ℝ} (ψ : lp (fun _ : ℤ ↦ ℂ) 2)
    (hψ : ∀ n : ℤ, ‖ψ n‖ ≤ B) (n : ℤ) :
    ‖twistedLaplacian μ ψ n‖ ≤ (2 + Real.exp (-μ / 2) + Real.exp (μ / 2)) * B := by
  rw [twistedLaplacian_apply]
  have hB0 : 0 ≤ B := (norm_nonneg (ψ 0)).trans (hψ 0)
  calc ‖2 * ψ n - ((Real.exp (-μ / 2) : ℝ) : ℂ) * ψ (n + 1) -
          ((Real.exp (μ / 2) : ℝ) : ℂ) * ψ (n - 1)‖
      ≤ ‖2 * ψ n - ((Real.exp (-μ / 2) : ℝ) : ℂ) * ψ (n + 1)‖ +
          ‖((Real.exp (μ / 2) : ℝ) : ℂ) * ψ (n - 1)‖ := norm_sub_le _ _
    _ ≤ ‖(2 : ℂ) * ψ n‖ + ‖((Real.exp (-μ / 2) : ℝ) : ℂ) * ψ (n + 1)‖ +
          ‖((Real.exp (μ / 2) : ℝ) : ℂ) * ψ (n - 1)‖ := by
        linarith [norm_sub_le ((2 : ℂ) * ψ n) (((Real.exp (-μ / 2) : ℝ) : ℂ) * ψ (n + 1))]
    _ = 2 * ‖ψ n‖ + Real.exp (-μ / 2) * ‖ψ (n + 1)‖ + Real.exp (μ / 2) * ‖ψ (n - 1)‖ := by
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
    _ ≤ 2 * B + Real.exp (-μ / 2) * B + Real.exp (μ / 2) * B := by
        gcongr
        · exact hψ n
        · exact hψ (n + 1)
        · exact hψ (n - 1)
    _ = (2 + Real.exp (-μ / 2) + Real.exp (μ / 2)) * B := by ring

private lemma wavepacket_alpha_three_estimate {μ : ℝ}
    (hexp_pos : Real.exp (μ / 2) = 5 / 4) (hexp_neg : Real.exp (-μ / 2) = 4 / 5)
    (M : ℕ) (hM : 6 ≤ M) :
    let z₀ : ℂ := 15 / 17 + (8 / 17 : ℂ) * Complex.I
    let ϕ : lp (fun _ : ℤ ↦ ℂ) 2 := ∑ k ∈ Finset.range M, (z₀ ^ (k : ℤ)) • lpKet ℤ (k : ℤ)
    ‖ϕ‖ ^ 2 = (M : ℝ) ∧
      (∀ k : ℤ, M < k.natAbs → ϕ k = 0) ∧
      ((M - 6 : ℕ) : ℝ) * (736255 / 19652000) - 1500 ≤
        -(⟪ϕ, ((twistedLaplacian μ ^ 3) +
            (ContinuousLinearMap.adjoint (twistedLaplacian μ) ^ 3)) ϕ⟫_ℂ).re := by
  intro z₀ ϕ
  have hz₀_norm_sq : ‖z₀‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [z₀]
    norm_num
  have hz₀_norm : ‖z₀‖ = 1 := by
    nlinarith [norm_nonneg z₀]
  have hz₀_ne : z₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hz₀_norm; norm_num at hz₀_norm
  have hz₀_inv : z₀⁻¹ = 15 / 17 - (8 / 17 : ℂ) * Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    dsimp only [z₀]
    calc (15 / 17 + (8 / 17 : ℂ) * Complex.I) * (15 / 17 - (8 / 17 : ℂ) * Complex.I)
        = (225 / 289 : ℂ) - (64 / 289 : ℂ) * Complex.I ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  have hϕ_coord (n : ℤ) :
      ϕ n = if 0 ≤ n ∧ n < (M : ℤ) then z₀ ^ n else 0 := by
    dsimp only [ϕ]
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpKet_apply]
    split_ifs with hn
    · lift n to ℕ using hn.1
      have hnM : n ∈ Finset.range M := Finset.mem_range.mpr (Int.ofNat_lt.mp hn.2)
      rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hk
        have hne : (n : ℤ) ≠ (k : ℤ) := fun h ↦ hk (Int.ofNat.inj h).symm
        simp [hne]
      · intro hnot; exact False.elim (hnot hnM)
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkM : k < M := Finset.mem_range.mp hk
      have hne : n ≠ (k : ℤ) := by omega
      simp [hne]
  have hϕ_norm_le (n : ℤ) : ‖ϕ n‖ ≤ 1 := by
    rw [hϕ_coord]
    split_ifs
    · rw [norm_zpow, hz₀_norm, one_zpow]
    · simp
  have hϕ_supp : ∀ k : ℤ, M < k.natAbs → ϕ k = 0 := by
    intro k hk
    rw [hϕ_coord]
    split_ifs with h
    · omega
    · rfl
  have hϕ_norm_sq : ‖ϕ‖ ^ 2 = (M : ℝ) := by
    have hinner : ⟪ϕ, ϕ⟫_ℂ = (M : ℂ) := by
      dsimp only [ϕ]
      rw [sum_inner]
      have hterm (k : ℕ) (hk : k ∈ Finset.range M) :
          ⟪(z₀ ^ (k : ℤ)) • lpKet ℤ (k : ℤ),
            ∑ j ∈ Finset.range M, (z₀ ^ (j : ℤ)) • lpKet ℤ (j : ℤ)⟫_ℂ = 1 := by
        rw [inner_smul_left, inner_lpKet_left, hϕ_coord (k : ℤ),
          ite_eq_left_iff.mpr fun hnot ↦
            False.elim (hnot ⟨Int.natCast_nonneg k, Int.ofNat_lt.mpr (Finset.mem_range.mp hk)⟩)]
        simpa [RCLike.star_def, norm_zpow, hz₀_norm] using Complex.conj_mul' (z₀ ^ (k : ℤ))
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_one]
    have hre := congrArg Complex.re hinner
    rw [inner_self_eq_norm_sq_to_K] at hre
    exact_mod_cast hre
  have hlap_pos (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
      twistedLaplacian μ ψ n = 2 * ψ n - (4 / 5 : ℂ) * ψ (n + 1) - (5 / 4 : ℂ) * ψ (n - 1) := by
    rw [twistedLaplacian_apply, hexp_neg, hexp_pos]
    push_cast
    rfl
  have hlap_neg (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
      twistedLaplacian (-μ) ψ n =
        2 * ψ n - (5 / 4 : ℂ) * ψ (n + 1) - (4 / 5 : ℂ) * ψ (n - 1) := by
    rw [twistedLaplacian_apply, neg_neg, hexp_pos, hexp_neg]
    push_cast
    rfl
  let lam_pos : ℂ := 13 / 68 + (18 / 85 : ℂ) * Complex.I
  let lam_neg : ℂ := 13 / 68 - (18 / 85 : ℂ) * Complex.I
  have hlam_pos_eq : 2 - (4 / 5 : ℂ) * z₀ - (5 / 4 : ℂ) * z₀⁻¹ = lam_pos := by
    rw [hz₀_inv]; dsimp only [z₀, lam_pos]; ring
  have hlam_neg_eq : 2 - (5 / 4 : ℂ) * z₀ - (4 / 5 : ℂ) * z₀⁻¹ = lam_neg := by
    rw [hz₀_inv]; dsimp only [z₀, lam_neg]; ring
  have hϕ_int : ∀ n : ℤ, 0 ≤ n → n ≤ (M - 1 : ℤ) → ϕ n = z₀ ^ n := by
    intro n hn0 hnM
    rw [hϕ_coord, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hn0, by omega⟩)]
  have hint_pos3 : ∀ n : ℤ, 3 ≤ n → n ≤ (M - 4 : ℤ) →
      (twistedLaplacian μ ^ 3) ϕ n = lam_pos ^ 3 * z₀ ^ n := by
    have hstep1 : ∀ n : ℤ, 1 ≤ n → n ≤ (M - 2 : ℤ) →
        twistedLaplacian μ ϕ n = lam_pos * z₀ ^ n := by
      intro n hn1 hnM
      rw [hlap_pos, hϕ_int n (by omega) (by omega), hϕ_int (n + 1) (by omega) (by omega),
        hϕ_int (n - 1) (by omega) (by omega), zpow_add₀ hz₀_ne, zpow_one, zpow_sub₀ hz₀_ne,
        zpow_one, div_eq_mul_inv, ← hlam_pos_eq]
      ring
    have hstep2 : ∀ n : ℤ, 2 ≤ n → n ≤ (M - 3 : ℤ) →
        (twistedLaplacian μ ^ 2) ϕ n = lam_pos ^ 2 * z₀ ^ n := by
      intro n hn2 hnM
      rw [sq, mul_apply_eq_comp, hlap_pos, hstep1 n (by omega) (by omega),
        hstep1 (n + 1) (by omega) (by omega), hstep1 (n - 1) (by omega) (by omega),
        zpow_add₀ hz₀_ne, zpow_one, zpow_sub₀ hz₀_ne, zpow_one, div_eq_mul_inv]
      linear_combination lam_pos * z₀ ^ n * hlam_pos_eq
    intro n hn3 hnM
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', mul_apply_eq_comp, hlap_pos,
      hstep2 n (by omega) (by omega), hstep2 (n + 1) (by omega) (by omega),
      hstep2 (n - 1) (by omega) (by omega), zpow_add₀ hz₀_ne, zpow_one, zpow_sub₀ hz₀_ne,
      zpow_one, div_eq_mul_inv]
    linear_combination lam_pos ^ 2 * z₀ ^ n * hlam_pos_eq
  have hint_neg3 : ∀ n : ℤ, 3 ≤ n → n ≤ (M - 4 : ℤ) →
      (twistedLaplacian (-μ) ^ 3) ϕ n = lam_neg ^ 3 * z₀ ^ n := by
    have hstep1 : ∀ n : ℤ, 1 ≤ n → n ≤ (M - 2 : ℤ) →
        twistedLaplacian (-μ) ϕ n = lam_neg * z₀ ^ n := by
      intro n hn1 hnM
      rw [hlap_neg, hϕ_int n (by omega) (by omega), hϕ_int (n + 1) (by omega) (by omega),
        hϕ_int (n - 1) (by omega) (by omega), zpow_add₀ hz₀_ne, zpow_one, zpow_sub₀ hz₀_ne,
        zpow_one, div_eq_mul_inv, ← hlam_neg_eq]
      ring
    have hstep2 : ∀ n : ℤ, 2 ≤ n → n ≤ (M - 3 : ℤ) →
        (twistedLaplacian (-μ) ^ 2) ϕ n = lam_neg ^ 2 * z₀ ^ n := by
      intro n hn2 hnM
      rw [sq, mul_apply_eq_comp, hlap_neg, hstep1 n (by omega) (by omega),
        hstep1 (n + 1) (by omega) (by omega), hstep1 (n - 1) (by omega) (by omega),
        zpow_add₀ hz₀_ne, zpow_one, zpow_sub₀ hz₀_ne, zpow_one, div_eq_mul_inv]
      linear_combination lam_neg * z₀ ^ n * hlam_neg_eq
    intro n hn3 hnM
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', mul_apply_eq_comp, hlap_neg,
      hstep2 n (by omega) (by omega), hstep2 (n + 1) (by omega) (by omega),
      hstep2 (n - 1) (by omega) (by omega), zpow_add₀ hz₀_ne, zpow_one, zpow_sub₀ hz₀_ne,
      zpow_one, div_eq_mul_inv]
    linear_combination lam_neg ^ 2 * z₀ ^ n * hlam_neg_eq
  let T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    (twistedLaplacian μ ^ 3) + (ContinuousLinearMap.adjoint (twistedLaplacian μ) ^ 3)
  have hT_linf : ∀ n : ℤ, ‖T ϕ n‖ ≤ 250 := by
    have hc_pos : 2 + Real.exp (-μ / 2) + Real.exp (μ / 2) ≤ 5 := by
      rw [hexp_neg, hexp_pos]; norm_num
    have hc_neg : 2 + Real.exp (- -μ / 2) + Real.exp (-μ / 2) ≤ 5 := by
      rw [neg_neg, hexp_pos, hexp_neg]; norm_num
    have hpos1 (n : ℤ) : ‖twistedLaplacian μ ϕ n‖ ≤ 5 :=
      (twistedLaplacian_linf_bound ϕ hϕ_norm_le n).trans (by linarith)
    have hpos2 (n : ℤ) : ‖(twistedLaplacian μ ^ 2) ϕ n‖ ≤ 25 := by
      rw [sq, mul_apply_eq_comp]
      exact (twistedLaplacian_linf_bound _ hpos1 n).trans (by linarith)
    have hpos3 (n : ℤ) : ‖(twistedLaplacian μ ^ 3) ϕ n‖ ≤ 125 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', mul_apply_eq_comp]
      exact (twistedLaplacian_linf_bound _ hpos2 n).trans (by linarith)
    have hneg1 (n : ℤ) : ‖twistedLaplacian (-μ) ϕ n‖ ≤ 5 :=
      (twistedLaplacian_linf_bound ϕ hϕ_norm_le n).trans (by linarith)
    have hneg2 (n : ℤ) : ‖(twistedLaplacian (-μ) ^ 2) ϕ n‖ ≤ 25 := by
      rw [sq, mul_apply_eq_comp]
      exact (twistedLaplacian_linf_bound _ hneg1 n).trans (by linarith)
    have hneg3 (n : ℤ) : ‖(twistedLaplacian (-μ) ^ 3) ϕ n‖ ≤ 125 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', mul_apply_eq_comp]
      exact (twistedLaplacian_linf_bound _ hneg2 n).trans (by linarith)
    intro n
    dsimp only [T]
    rw [adjoint_twistedLaplacian, add_apply, lp.coeFn_add, Pi.add_apply]
    exact (norm_add_le _ _).trans (by linarith [hpos3 n, hneg3 n])
  let term : ℕ → ℝ := fun k ↦ -(conj (z₀ ^ (k : ℤ)) * T ϕ (k : ℤ)).re
  have hsum_eq : -(⟪ϕ, T ϕ⟫_ℂ).re = ∑ k ∈ Finset.range M, term k := by
    have hinner : ⟪ϕ, T ϕ⟫_ℂ = ∑ k ∈ Finset.range M, conj (z₀ ^ (k : ℤ)) * T ϕ (k : ℤ) := by
      conv_lhs => rw [show ϕ = ∑ k ∈ Finset.range M, (z₀ ^ (k : ℤ)) • lpKet ℤ (k : ℤ) from rfl]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_left, inner_lpKet_left]
    rw [hinner, Complex.re_sum, ← Finset.sum_neg_distrib]
  have hterm_int : ∀ k ∈ Finset.Ico 3 (M - 3), term k = 736255 / 19652000 := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    dsimp only [term, T]
    rw [adjoint_twistedLaplacian, add_apply, lp.coeFn_add, Pi.add_apply,
      hint_pos3 (k : ℤ) (by omega) (by omega), hint_neg3 (k : ℤ) (by omega) (by omega)]
    have hzz : conj (z₀ ^ (k : ℤ)) * (lam_pos ^ 3 * z₀ ^ (k : ℤ) + lam_neg ^ 3 * z₀ ^ (k : ℤ)) =
        (lam_pos ^ 3 + lam_neg ^ 3) * (conj (z₀ ^ (k : ℤ)) * z₀ ^ (k : ℤ)) := by ring
    have hnorm1 : conj (z₀ ^ (k : ℤ)) * z₀ ^ (k : ℤ) = 1 := by
      simpa [RCLike.star_def, norm_zpow, hz₀_norm] using Complex.conj_mul' (z₀ ^ (k : ℤ))
    rw [hzz, hnorm1, mul_one]
    dsimp only [lam_pos, lam_neg]
    have hcube :
        ((13 / 68 + (18 / 85 : ℂ) * Complex.I) ^ 3 +
          (13 / 68 - (18 / 85 : ℂ) * Complex.I) ^ 3) =
        (-736255 / 19652000 : ℂ) := by
      calc (13 / 68 + (18 / 85 : ℂ) * Complex.I) ^ 3 +
            (13 / 68 - (18 / 85 : ℂ) * Complex.I) ^ 3
          = 2 * (13 / 68 : ℂ) ^ 3 +
              6 * (13 / 68 : ℂ) * (18 / 85 : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = (-736255 / 19652000 : ℂ) := by rw [Complex.I_sq]; norm_num
    rw [hcube]
    norm_num
  have hterm_bd (k : ℕ) : -250 ≤ term k := by
    dsimp only [term]
    have h1 : |(conj (z₀ ^ (k : ℤ)) * T ϕ (k : ℤ)).re| ≤ 250 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj, norm_zpow, hz₀_norm, one_zpow, one_mul]
      exact hT_linf (k : ℤ)
    linarith [abs_le.mp h1]
  have hsub : Finset.Ico 3 (M - 3) ⊆ Finset.range M := fun k hk ↦
    Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hk).2; omega)
  have hsplit := (Finset.sum_sdiff hsub (f := term)).symm
  have hcard_int : (Finset.Ico 3 (M - 3)).card = M - 6 := by
    rw [Nat.card_Ico]; omega
  have hcard_bd : (Finset.range M \ Finset.Ico 3 (M - 3)).card = 6 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range, hcard_int]
    omega
  have hsum_int : ∑ k ∈ Finset.Ico 3 (M - 3), term k = ((M - 6 : ℕ) : ℝ) * (736255 / 19652000) := by
    rw [Finset.sum_congr rfl hterm_int, Finset.sum_const, hcard_int, nsmul_eq_mul]
  have hsum_bd : -1500 ≤ ∑ k ∈ Finset.range M \ Finset.Ico 3 (M - 3), term k := by
    calc (-1500 : ℝ) = ((Finset.range M \ Finset.Ico 3 (M - 3)).card : ℝ) * (-250) := by
            rw [hcard_bd]; norm_num
      _ = ∑ _ ∈ Finset.range M \ Finset.Ico 3 (M - 3), (-250 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range M \ Finset.Ico 3 (M - 3), term k :=
            Finset.sum_le_sum fun k _ ↦ hterm_bd k
  refine ⟨hϕ_norm_sq, hϕ_supp, ?_⟩
  rw [hsum_eq, hsplit, hsum_int]
  linarith

/-- **Source erratum counterexample (`arXiv:2310.02856v1` Appendix A,
line 713, Eq. A10 at `α = 3`)**: at `μ = 2 log(5 / 4) > 0`, there exists a nonzero compactly
supported wavepacket `ϕ ∈ ℓ²(ℤ)` such that
`-Re ⟪ϕ, (twistedLaplacian μ ^ 3 + (twistedLaplacian μ)† ^ 3) ϕ⟫ > 4^3 sinh^6(μ / 2) ‖ϕ‖²`,
refuting the literal `4^α` prefactor in Eq. (A10) for `α = 3`. -/
theorem erratum_thermal_sinh_bound_alpha_three_counterexample :
    let μ : ℝ := 2 * Real.log (5 / 4)
    0 < μ ∧
      ∃ ϕ : lp (fun _ : ℤ ↦ ℂ) 2,
        ϕ ≠ 0 ∧
        (∃ N₀ : ℕ, ∀ k : ℤ, N₀ < k.natAbs → ϕ k = 0) ∧
        -(⟪ϕ, ((twistedLaplacian μ ^ 3) +
            (ContinuousLinearMap.adjoint (twistedLaplacian μ) ^ 3)) ϕ⟫_ℂ).re >
          (4 : ℝ) ^ 3 * Real.sinh (μ / 2) ^ (2 * 3) * ‖ϕ‖ ^ 2 := by
  intro μ
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    exact mul_pos two_pos (Real.log_pos (by norm_num))
  have hexp_pos : Real.exp (μ / 2) = 5 / 4 := by
    have hdiv : μ / 2 = Real.log (5 / 4) := by dsimp only [μ]; ring
    rw [hdiv, Real.exp_log (by norm_num)]
  have hexp_neg : Real.exp (-μ / 2) = 4 / 5 := by
    have hdiv : -μ / 2 = -Real.log (5 / 4) := by dsimp only [μ]; ring
    rw [hdiv, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hsinh : Real.sinh (μ / 2) = 9 / 40 := by
    rw [Real.sinh_eq, show -(μ / 2) = -μ / 2 by ring, hexp_pos, hexp_neg]
    norm_num
  obtain ⟨hnorm_sq, hsupp, hlb⟩ :=
    wavepacket_alpha_three_estimate hexp_pos hexp_neg 100000 (by norm_num)
  set z₀ : ℂ := 15 / 17 + (8 / 17 : ℂ) * Complex.I
  set ϕ : lp (fun _ : ℤ ↦ ℂ) 2 := ∑ k ∈ Finset.range 100000, (z₀ ^ (k : ℤ)) • lpKet ℤ (k : ℤ)
  have hϕ_ne : ϕ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_sq
    norm_num at hnorm_sq
  refine ⟨hμ_pos, ϕ, hϕ_ne, ⟨100000, hsupp⟩, ?_⟩
  rw [hsinh, hnorm_sq]
  linarith [hlb, (by norm_num :
    (4 : ℝ) ^ 3 * (9 / 40) ^ (2 * 3) * (100000 : ℝ) <
      ((100000 - 6 : ℕ) : ℝ) * (736255 / 19652000) - 1500)]

end SymbolBoundsAndCounterexample

end Papers.arxiv_2310_02856
end
