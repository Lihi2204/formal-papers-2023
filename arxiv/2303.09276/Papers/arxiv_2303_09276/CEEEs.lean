module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Li, "On coupled envelope evolution
   equations in the Hamiltonian theory of nonlinear surface gravity waves", arXiv:2303.09276
   (v1), https://arxiv.org/abs/2303.09276v1, DOI: https://doi.org/10.1017/jfm.2023.205. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2303_09276.Defs
public import Papers.arxiv_2303_09276.EnvelopeCalculus
public import Papers.arxiv_2303_09276.PotentialFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coupled Envelope Evolution Equations, Exponential Integrator, and Wave Action

Formalizes Sections 4.1, 4.4, 5.1, and 5.2 of Yan Li's
*On coupled envelope evolution equations in the Hamiltonian theory of nonlinear surface gravity
waves* (`arXiv:2303.09276v1`), including:
- Section 4.1 (`sub:newVar`): phase-shifted canonical variables `(A, B_s)`, reality of the
  canonical shift integrand, Wirtinger/Fréchet variations of `H_AB`, linear surface gravity wave
  Hamiltonian instantiation, and source disproofs for L730 and L755–781.
- Section 4.4 (`sub:ceees`): physical-space CEEE equivalence (`eq:ceees`), vanishing first-order
  nonlinear forcing `N_A^{(1,0)}, N_A^{(1,1)}, N_B^{(1,0)}, N_B^{(1,1)}`, and superharmonic
  self-projection `N^{(mm)} = f`.
- Section 5.1 (`sub:expInt`): Fourier-space CEEE dispersion multiplier (`eq:ceees_fft`) and L1423
  erratum disproof, exponential propagator group/ODE laws (`ceeeExpMat`), Duhamel analytical
  solution (`eq:ABs_sol`, `eq:Idefs`), Fourier shift of harmonic forcing and L1504 erratum disproof,
  closed-form integral matrix `ceeeIntegralMat` (`eq:In`) and L1552 erratum disproof, and
  forward-Euler truncation bound.
- Section 5.2 (`sub:wae`): wave-action evolution (`eq:wae_mid`), energy balance (`eq:wae`),
  linear conservation (`eq:wae_conserv`), and source disproofs for L1643 and L1652.

## Axiom usage
All declarations are proved using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2303_09276

open MeasureTheory Complex
open scoped Real InnerProductSpace

public section

/-! ## Section 1: Phase-Shifted Canonical Variables and Shifted Hamiltonian (`sub:newVar`,
  L709–796) -/

private lemma hasDerivAt_exp_I_mul (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((r * s : ℝ) : ℂ)))
      (Complex.I * (r : ℂ) * Complex.exp (Complex.I * ((r * t : ℝ) : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((r * s : ℝ) : ℂ))
      (Complex.I * (r : ℂ)) t := by
    simpa using ((hasDerivAt_id t).const_mul r).ofReal_comp.const_mul Complex.I
  convert hlin.cexp using 1; ring

/-- The canonical shift density `i β ω₀ (B̂_s^* Â - Â^* B̂_s)` is purely real (`L773`). -/
theorem canonicalShift_im_zero (β ω₀ : ℝ) (A B : ℂ) :
    (Complex.I * ((β * ω₀ : ℝ) : ℂ) * (star B * A - star A * B)).im = 0 := by
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, zero_add, Complex.sub_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The canonical shift density equals `-2 β ω₀ Im(B̂_s^* Â) ∈ ℝ`. -/
theorem canonicalShift_eq_ofReal (β ω₀ : ℝ) (A B : ℂ) :
    Complex.I * ((β * ω₀ : ℝ) : ℂ) * (star B * A - star A * B) =
      ((-2 * β * ω₀ * (star B * A).im : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_sub, Complex.sub_im, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  · rw [canonicalShift_im_zero, Complex.ofReal_im]

/-- Phase-shifted canonical transformation `ζ̂(k + α k₀) = c Â(k) e^{-i β ω₀ t}`,
`ψ̂(k + α k₀) = c B̂_s(k) e^{-i β ω₀ t}` (`L730`, `L755–757`). -/
theorem phase_shifted_hamilton_equations {β ω₀ : ℝ} {c : ℂ} (hc : c ≠ 0)
    {A B : ℝ → ℂ} {dA dB δH_Bstar δH_Astar : ℂ} {t : ℝ}
    (hA : HasDerivAt A dA t) (hB : HasDerivAt B dB t)
    (hH_orig_A :
      HasDerivAt (fun s ↦ c * A s * Complex.exp (-Complex.I * ((β * ω₀ * s : ℝ) : ℂ)))
        (c * Complex.exp (-Complex.I * ((β * ω₀ * t : ℝ) : ℂ)) * δH_Bstar) t)
    (hH_orig_B :
      HasDerivAt (fun s ↦ c * B s * Complex.exp (-Complex.I * ((β * ω₀ * s : ℝ) : ℂ)))
        (-c * Complex.exp (-Complex.I * ((β * ω₀ * t : ℝ) : ℂ)) * δH_Astar) t) :
    dA - Complex.I * ((β * ω₀ : ℝ) : ℂ) * A t = δH_Bstar ∧
      -dB + Complex.I * ((β * ω₀ : ℝ) : ℂ) * B t = δH_Astar := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * ((β * ω₀ * s : ℝ) : ℂ)))
      ((-Complex.I * ((β * ω₀ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((β * ω₀ * t : ℝ) : ℂ))) t := by
    simpa [neg_mul] using hasDerivAt_exp_I_mul (-(β * ω₀)) t
  have hE_ne : c * Complex.exp (-Complex.I * ((β * ω₀ * t : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero hc (Complex.exp_ne_zero _)
  refine ⟨mul_left_cancel₀ hE_ne ?_, mul_left_cancel₀ hE_ne ?_⟩
  · linear_combination ((hA.const_mul c).mul hexp).unique hH_orig_A
  · linear_combination -((hB.const_mul c).mul hexp).unique hH_orig_B

/-- Fréchet derivative of `S(A, B) = i β ω₀ (B^* A - A^* B)` on `ℂ × ℂ` (`eq:AdHnew`,
L779–781). -/
theorem hasFDerivAt_canonicalShift (β ω₀ : ℝ) (A₀ B₀ : ℂ) :
    HasFDerivAt
      (fun p : ℂ × ℂ ↦ Complex.I * ((β * ω₀ : ℝ) : ℂ) * (star p.2 * p.1 - star p.1 * p.2))
      ((Complex.I * ((β * ω₀ : ℝ) : ℂ)) •
        ((star B₀ • ContinuousLinearMap.fst ℝ ℂ ℂ +
          A₀ • (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) -
         (star A₀ • ContinuousLinearMap.snd ℝ ℂ ℂ +
          B₀ • (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)))))
      (A₀, B₀) := by
  have hfst := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt (x := (A₀, B₀))
  have hsnd := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt (x := (A₀, B₀))
  have h1 := (Complex.conjCLE.hasFDerivAt.comp (A₀, B₀) hsnd).mul hfst
  have h2 := (Complex.conjCLE.hasFDerivAt.comp (A₀, B₀) hfst).mul hsnd
  refine ((h1.sub h2).const_smul (Complex.I * ((β * ω₀ : ℝ) : ℂ))).congr_fderiv ?_
  refine DFunLike.ext _ _ fun ⟨dA, dB⟩ ↦ ?_
  simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, Complex.star_def]

/-- Wirtinger variations of `h_AB(A, B) = h(A, B) + i β ω₀ (B^* A - A^* B)` (`eq:AdHnew`–
`eqs:ham_hAB`, L778–792), turning `(∂_t - i β ω₀) A = δ_{B^*} h`,
`-(∂_t - i β ω₀) B = δ_{A^*} h` into canonical Hamilton equations `∂_t A = δ_{B^*} h_AB`,
`∂_t B = -δ_{A^*} h_AB`. -/
theorem shifted_hamiltonian_wirtinger_and_canonical {β ω₀ : ℝ} {h : ℂ × ℂ → ℝ}
    {A₀ B₀ δh_Astar δh_Bstar dA dB : ℂ}
    (hh : HasFDerivAt h
      ((2 : ℝ) • (Complex.reCLM.comp
        (δh_Astar • (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
         δh_Bstar • (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))))
      (A₀, B₀))
    (heqA : dA - Complex.I * ((β * ω₀ : ℝ) : ℂ) * A₀ = δh_Bstar)
    (heqB : -dB + Complex.I * ((β * ω₀ : ℝ) : ℂ) * B₀ = δh_Astar) :
    let hAB : ℂ × ℂ → ℝ := fun p ↦
      h p + (Complex.I * ((β * ω₀ : ℝ) : ℂ) * (star p.2 * p.1 - star p.1 * p.2)).re
    let δhAB_Astar : ℂ := δh_Astar - Complex.I * ((β * ω₀ : ℝ) : ℂ) * B₀
    let δhAB_Bstar : ℂ := δh_Bstar + Complex.I * ((β * ω₀ : ℝ) : ℂ) * A₀
    HasFDerivAt hAB
      ((2 : ℝ) • (Complex.reCLM.comp
        (δhAB_Astar •
            (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
         δhAB_Bstar •
            (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))))
      (A₀, B₀) ∧
    dA = δhAB_Bstar ∧ dB = -δhAB_Astar := by
  intro hAB δhAB_Astar δhAB_Bstar
  have hshift := Complex.reCLM.hasFDerivAt.comp (A₀, B₀) (hasFDerivAt_canonicalShift β ω₀ A₀ B₀)
  refine ⟨(hh.add hshift).congr_fderiv ?_, ?_, ?_⟩
  · refine DFunLike.ext _ _ fun ⟨u, v⟩ ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, Complex.reCLM_apply, smul_eq_mul, δhAB_Astar, δhAB_Bstar]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  · dsimp [δhAB_Bstar]; linear_combination heqA
  · dsimp [δhAB_Astar]; linear_combination -heqB

/-- Linear surface gravity wave shifted Hamiltonian `h_AB = g |A|² + (Ω² / g) |B|² + S(A, B)`:
reproduces the linear Fourier-space CEEEs `∂_t A = i β ω₀ A + (Ω² / g) B` and
`∂_t B = -g A + i β ω₀ B`. -/
theorem linear_wave_shifted_hamiltonian_fderiv {g Ω : ℝ} (_hg : g ≠ 0) (β ω₀ : ℝ)
    (A₀ B₀ : ℂ) :
    let hAB : ℂ × ℂ → ℝ := fun p ↦
      g * Complex.normSq p.1 + (Ω ^ 2 / g) * Complex.normSq p.2 +
        (Complex.I * ((β * ω₀ : ℝ) : ℂ) * (star p.2 * p.1 - star p.1 * p.2)).re
    let δAstar : ℂ := (g : ℂ) * A₀ - Complex.I * ((β * ω₀ : ℝ) : ℂ) * B₀
    let δBstar : ℂ := ((Ω ^ 2 / g : ℝ) : ℂ) * B₀ + Complex.I * ((β * ω₀ : ℝ) : ℂ) * A₀
    HasFDerivAt hAB
      ((2 : ℝ) • (Complex.reCLM.comp
        (δAstar • (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
         δBstar • (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))))
      (A₀, B₀) := by
  intro hAB δAstar δBstar
  have hn1 : HasFDerivAt (fun p : ℂ × ℂ ↦ Complex.normSq p.1)
      ((2 : ℝ) • ((innerSL ℝ A₀).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) (A₀, B₀) := by
    convert (hasStrictFDerivAt_norm_sq A₀).hasFDerivAt.comp (A₀, B₀)
      (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt using 1
    · ext p; exact Complex.normSq_eq_norm_sq p.1
    · refine DFunLike.ext _ _ fun ⟨u, v⟩ ↦ by simp; ring
  have hn2 : HasFDerivAt (fun p : ℂ × ℂ ↦ Complex.normSq p.2)
      ((2 : ℝ) • ((innerSL ℝ B₀).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) (A₀, B₀) := by
    convert (hasStrictFDerivAt_norm_sq B₀).hasFDerivAt.comp (A₀, B₀)
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt using 1
    · ext p; exact Complex.normSq_eq_norm_sq p.2
    · refine DFunLike.ext _ _ fun ⟨u, v⟩ ↦ by simp; ring
  have hlin : HasFDerivAt (fun p : ℂ × ℂ ↦ g * Complex.normSq p.1 +
      (Ω ^ 2 / g) * Complex.normSq p.2)
      ((2 : ℝ) • (Complex.reCLM.comp
        (((g : ℂ) * A₀) •
            (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
         (((Ω ^ 2 / g : ℝ) : ℂ) * B₀) •
            (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))))
      (A₀, B₀) := by
    refine ((hn1.const_smul g).add (hn2.const_smul (Ω ^ 2 / g))).congr_fderiv ?_
    refine DFunLike.ext _ _ fun ⟨u, v⟩ ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, Complex.reCLM_apply, innerSL_apply_apply ℝ, Complex.inner,
      smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  simpa [hAB, δAstar, δBstar] using (shifted_hamiltonian_wirtinger_and_canonical (β := β) (ω₀ := ω₀)
    (dA := ((Ω ^ 2 / g : ℝ) : ℂ) * B₀ + Complex.I * ((β * ω₀ : ℝ) : ℂ) * A₀)
    (dB := -(g : ℂ) * A₀ + Complex.I * ((β * ω₀ : ℝ) : ℂ) * B₀) hlin
    (by ring) (by ring)).1

private lemma physFourier_gaussian (q : Vec2) :
    physFourier (fun x : Vec2 ↦ (Real.exp (-‖x‖ ^ 2) : ℂ)) q =
      ((4 * Real.pi : ℝ)⁻¹ : ℂ) * Complex.exp ((-(‖q‖ ^ 2 / 4) : ℝ) : ℂ) := by
  rw [physFourier_apply]
  have hint := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Vec2)
    (b := (1 : ℂ)) zero_lt_one (-Complex.I) q
  rw [finrank_euclideanSpace_fin] at hint
  have heq : (fun x : Vec2 ↦ Complex.exp (-Complex.I * (⟪q, x⟫_ℝ : ℂ)) *
      (Real.exp (-‖x‖ ^ 2) : ℂ)) =
      fun x : Vec2 ↦ Complex.exp (-(1 : ℂ) * ‖x‖ ^ 2 + (-Complex.I) * ⟪q, x⟫_ℝ) := by
    ext x; simp only [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [heq, hint]
  have hpow : ((Real.pi : ℂ) / 1) ^ (((2 : ℕ) : ℂ) / 2) = (Real.pi : ℂ) := by
    rw [show (((2 : ℕ) : ℂ) / 2) = 1 by norm_num, div_one, Complex.cpow_one]
  rw [← mul_assoc, hpow]
  have hmul_pi : ((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) * (Real.pi : ℂ) =
      ((4 * Real.pi : ℝ)⁻¹ : ℂ) := by
    push_cast; field_simp [Real.pi_ne_zero]
  rw [hmul_pi]; congr 2; simp [Complex.I_sq]; ring

private lemma integrable_gaussian :
    Integrable (fun x : Vec2 ↦ (Real.exp (-‖x‖ ^ 2) : ℂ)) := by
  have hfn : (fun x : Vec2 ↦ (Real.exp (-‖x‖ ^ 2) : ℂ)) =
      fun x : Vec2 ↦ Complex.exp (-(1 : ℂ) * ‖x‖ ^ 2 + 0 * ⟪(0 : Vec2), x⟫_ℝ) := by
    ext x; simp [Complex.ofReal_exp]
  rw [hfn]
  exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Vec2)
    (b := (1 : ℂ)) zero_lt_one 0 0

private lemma dispersionOmega_unit_pos :
    0 < dispersionOmega 1 1 (EuclideanSpace.single 0 (1 : ℝ)) := by
  rw [dispersionOmega_apply, show ‖(EuclideanSpace.single 0 (1 : ℝ) : Vec2)‖ = 1 by
    simp [PiLp.norm_single], one_mul, one_mul, Real.tanh_eq_sinh_div_cosh]
  exact Real.sqrt_pos.mpr (div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1))

/-- **Discrepancy L730 disproof**: literal L730 omits `1/2` in
`ζ̂(k + α k₀) = (1/2) Â(k) e^{-i β ω₀ t}` (`envSpectrum` / `eq:zt_psi_AB`), shown on the
real Gaussian profile `ζ(x) = exp(-‖x‖²)` via `physFourier` and `envSpectrum`. -/
theorem erratum_canonical_factor_half_L730 :
    let k₀ : Vec2 := EuclideanSpace.single 0 (1 : ℝ)
    let ω₀ : ℝ := dispersionOmega 1 1 k₀
    let ζ : Vec2 → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
    0 < ⟪k₀ + (1 : ℝ) • k₀, k₀⟫_ℝ ∧ Continuous ζ ∧ Integrable (fun x ↦ (ζ x : ℂ)) ∧
    physFourier (fun x ↦ (ζ x : ℂ)) (k₀ + (1 : ℝ) • k₀) =
      (1 / 2 : ℂ) * envSpectrum k₀ ω₀ 1 1 1 (fun x ↦ (ζ x : ℂ)) 0 k₀ *
        Complex.exp (-Complex.I * ((1 * ω₀ * 0 : ℝ) : ℂ)) ∧
    physFourier (fun x ↦ (ζ x : ℂ)) (k₀ + (1 : ℝ) • k₀) ≠
      envSpectrum k₀ ω₀ 1 1 1 (fun x ↦ (ζ x : ℂ)) 0 k₀ *
        Complex.exp (-Complex.I * ((1 * ω₀ * 0 : ℝ) : ℂ)) := by
  intro k₀ ω₀ ζ
  have hk_pos : 0 < ⟪k₀ + (1 : ℝ) • k₀, k₀⟫_ℝ := by simp [k₀, inner_add_left]
  have henv : envSpectrum k₀ ω₀ 1 1 1 (fun x ↦ (ζ x : ℂ)) 0 k₀ =
      (2 : ℂ) * physFourier (fun x ↦ (ζ x : ℂ)) (k₀ + (1 : ℝ) • k₀) := by
    rw [envSpectrum_apply, show k₀ + ((1 : ℕ) : ℝ) • ((1 : ℝ) • k₀) = k₀ + (1 : ℝ) • k₀ by simp,
      heaviside_pos hk_pos]; simp
  have hexp0 : Complex.exp (-Complex.I * ((1 * ω₀ * 0 : ℝ) : ℂ)) = 1 := by simp
  have hne0 : physFourier (fun x ↦ (ζ x : ℂ)) (k₀ + (1 : ℝ) • k₀) ≠ 0 := by
    rw [physFourier_gaussian]
    exact mul_ne_zero
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero four_ne_zero Real.pi_ne_zero)))
      (Complex.exp_ne_zero _)
  refine ⟨hk_pos, by dsimp [ζ]; fun_prop, integrable_gaussian,
    by rw [henv, hexp0]; ring, fun hlit ↦ hne0 ?_⟩
  rw [henv, hexp0, mul_one] at hlit; linear_combination -hlit

/-- **Discrepancy L755–781 disproof**: literal `eq:AhAB` (`L755–757`), `eq:AdHnew` (`L779–781`),
and `H_AB` (`L773`) omit `β` in `i β ω₀` (writing `i ω₀`), disproved on an exact progressive-wave
solution `(A, B)` of the phase-shifted canonical system at `β = 2`. -/
theorem erratum_omitted_beta_L755 :
    let k₀ : Vec2 := EuclideanSpace.single 0 (1 : ℝ)
    let ω₀ : ℝ := dispersionOmega 1 1 k₀
    let β : ℝ := 2
    let c : ℂ := (1 / 2 : ℂ)
    let A : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (((β - 1) * ω₀ * s : ℝ) : ℂ))
    let B : ℝ → ℂ := fun s ↦
      (-Complex.I / (ω₀ : ℂ)) * Complex.exp (Complex.I * (((β - 1) * ω₀ * s : ℝ) : ℂ))
    let dA : ℂ := Complex.I * (((β - 1) * ω₀ : ℝ) : ℂ) * A 0
    let dB : ℂ := Complex.I * (((β - 1) * ω₀ : ℝ) : ℂ) * B 0
    let δh_Astar : ℂ := (1 : ℂ) * A 0
    let δh_Bstar : ℂ := ((ω₀ ^ 2 / 1 : ℝ) : ℂ) * B 0
    0 < ω₀ ∧ HasDerivAt A dA 0 ∧ HasDerivAt B dB 0 ∧
    HasDerivAt (fun s ↦ c * A s * Complex.exp (-Complex.I * ((β * ω₀ * s : ℝ) : ℂ)))
      (c * Complex.exp (-Complex.I * ((β * ω₀ * 0 : ℝ) : ℂ)) * δh_Bstar) 0 ∧
    HasDerivAt (fun s ↦ c * B s * Complex.exp (-Complex.I * ((β * ω₀ * s : ℝ) : ℂ)))
      (-c * Complex.exp (-Complex.I * ((β * ω₀ * 0 : ℝ) : ℂ)) * δh_Astar) 0 ∧
    (dA - Complex.I * ((β * ω₀ : ℝ) : ℂ) * A 0 = δh_Bstar ∧
      -dB + Complex.I * ((β * ω₀ : ℝ) : ℂ) * B 0 = δh_Astar) ∧
    dA - Complex.I * ((ω₀ : ℝ) : ℂ) * A 0 ≠ δh_Bstar ∧
    -dB + Complex.I * ((ω₀ : ℝ) : ℂ) * B 0 ≠ δh_Astar ∧
    ¬ HasFDerivAt
        (fun p : ℂ × ℂ ↦
          (1 : ℝ) * Complex.normSq p.1 + (ω₀ ^ 2 / 1) * Complex.normSq p.2 +
            (Complex.I * ((β * ω₀ : ℝ) : ℂ) * (star p.2 * p.1 - star p.1 * p.2)).re)
        ((2 : ℝ) • (Complex.reCLM.comp
          ((δh_Astar - Complex.I * ((ω₀ : ℝ) : ℂ) * B 0) •
              (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
           (δh_Bstar + Complex.I * ((ω₀ : ℝ) : ℂ) * A 0) •
              (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))))
        (A 0, B 0) := by
  intro k₀ ω₀ β c A B dA dB δh_Astar δh_Bstar
  have hω₀ : 0 < ω₀ := dispersionOmega_unit_pos
  have hω₀_ne : (ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₀.ne'
  have hA : HasDerivAt A dA 0 := hasDerivAt_exp_I_mul ((β - 1) * ω₀) 0
  have hB : HasDerivAt B dB 0 :=
    ((hasDerivAt_exp_I_mul ((β - 1) * ω₀) 0).const_mul (-Complex.I / (ω₀ : ℂ))).congr_deriv
      (by dsimp [B, dB]; ring)
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * ((β * ω₀ * s : ℝ) : ℂ)))
      ((-Complex.I * ((β * ω₀ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((β * ω₀ * 0 : ℝ) : ℂ))) 0 := by
    simpa [neg_mul] using hasDerivAt_exp_I_mul (-(β * ω₀)) 0
  have hH_orig_A :
      HasDerivAt (fun s ↦ c * A s * Complex.exp (-Complex.I * ((β * ω₀ * s : ℝ) : ℂ)))
        (c * Complex.exp (-Complex.I * ((β * ω₀ * 0 : ℝ) : ℂ)) * δh_Bstar) 0 := by
    refine ((hA.const_mul c).mul hexp).congr_deriv ?_
    dsimp [A, B, dA, δh_Bstar, β]
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, div_one,
      Complex.ofReal_pow]
    field_simp [hω₀_ne]; push_cast; ring
  have hH_orig_B :
      HasDerivAt (fun s ↦ c * B s * Complex.exp (-Complex.I * ((β * ω₀ * s : ℝ) : ℂ)))
        (-c * Complex.exp (-Complex.I * ((β * ω₀ * 0 : ℝ) : ℂ)) * δh_Astar) 0 := by
    refine ((hB.const_mul c).mul hexp).congr_deriv ?_
    dsimp [A, B, dB, δh_Astar, β]
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    field_simp [hω₀_ne]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hshift := phase_shifted_hamilton_equations (by norm_num : c ≠ 0) hA hB hH_orig_A hH_orig_B
  have hA_ne : dA - Complex.I * ((ω₀ : ℝ) : ℂ) * A 0 ≠ δh_Bstar := by
    intro hlit
    have hsub : Complex.I * ((ω₀ : ℝ) : ℂ) = 0 := by
      have h1 := hshift.1; dsimp [A, β] at h1 hlit
      simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one] at h1 hlit
      have h2 : Complex.I * (((2 * ω₀ : ℝ) : ℂ)) - Complex.I * (ω₀ : ℂ) = 0 := by
        linear_combination hlit - h1
      push_cast at h2; linear_combination h2
    exact mul_ne_zero Complex.I_ne_zero hω₀_ne hsub
  have hB_ne : -dB + Complex.I * ((ω₀ : ℝ) : ℂ) * B 0 ≠ δh_Astar := by
    intro hlit
    have hdiff : Complex.I * ((ω₀ : ℝ) : ℂ) * B 0 = 0 := by
      have hsub : Complex.I * (((β * ω₀ : ℝ) : ℂ)) * B 0 -
          Complex.I * ((ω₀ : ℝ) : ℂ) * B 0 = 0 := by linear_combination hshift.2 - hlit
      dsimp [β] at hsub; push_cast at hsub; linear_combination hsub
    have hB0 : B 0 = -Complex.I / (ω₀ : ℂ) := by dsimp [B]; simp
    rw [hB0, show Complex.I * (ω₀ : ℂ) * (-Complex.I / (ω₀ : ℂ)) = 1 by
      field_simp [hω₀_ne]; rw [Complex.I_sq]; ring] at hdiff
    exact one_ne_zero hdiff
  have hfderiv_ne :
      ¬ HasFDerivAt
          (fun p : ℂ × ℂ ↦
            (1 : ℝ) * Complex.normSq p.1 + (ω₀ ^ 2 / 1) * Complex.normSq p.2 +
              (Complex.I * ((β * ω₀ : ℝ) : ℂ) * (star p.2 * p.1 - star p.1 * p.2)).re)
          ((2 : ℝ) • (Complex.reCLM.comp
            ((δh_Astar - Complex.I * ((ω₀ : ℝ) : ℂ) * B 0) •
                (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
             (δh_Bstar + Complex.I * ((ω₀ : ℝ) : ℂ) * A 0) •
                (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))))
          (A 0, B 0) := by
    intro hlit
    have htrue := linear_wave_shifted_hamiltonian_fderiv (g := 1) (Ω := ω₀) one_ne_zero β ω₀
      (A 0) (B 0)
    have heq := congrArg (fun L ↦ L ((0 : ℂ), Complex.I)) (htrue.unique hlit)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, Complex.reCLM_apply, map_zero, Complex.conj_I, smul_eq_mul,
      δh_Bstar, A, B, β, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, div_one,
      Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat, zero_add] at heq
    rw [show ((ω₀ : ℂ) ^ 2 * (-Complex.I / (ω₀ : ℂ))) = -Complex.I * (ω₀ : ℂ) by
      field_simp [hω₀_ne]] at heq
    have hL : ((-Complex.I * (ω₀ : ℂ) + Complex.I * (2 * (ω₀ : ℂ))) * -Complex.I).re = ω₀ := by
      rw [show (-Complex.I * (ω₀ : ℂ) + Complex.I * (2 * (ω₀ : ℂ))) * -Complex.I = (ω₀ : ℂ) by
        ring_nf; rw [Complex.I_sq]; ring, Complex.ofReal_re]
    have hR : ((-Complex.I * (ω₀ : ℂ) + Complex.I * (ω₀ : ℂ)) * -Complex.I).re = 0 := by simp
    rw [hL, hR] at heq; linarith
  exact ⟨hω₀, hA, hB, hH_orig_A, hH_orig_B, hshift, hA_ne, hB_ne, hfderiv_ne⟩

/-! ## Section 2: Physical-Space CEEEs and Harmonic Forcing (`sub:ceees`, L1326–1392) -/

private lemma re_half_add_star (z : ℂ) : ((1 / 2 : ℂ) * (z + star z)).re = z.re := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  simp [Complex.add_re, Complex.conj_re]; ring

private lemma physFourier_neg_of_re_zero {res : Vec2 → ℂ} (hre : ∀ x : Vec2, (res x).re = 0)
    (k : Vec2) : physFourier res (-k) = -star (physFourier res k) := by
  rw [physFourier_apply, physFourier_apply, Complex.star_def, map_mul, ← integral_conj,
    map_inv₀, Complex.conj_ofReal, ← mul_neg, ← integral_neg]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
  have hexp : (starRingEnd ℂ) (Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))) =
      Complex.exp (-Complex.I * (⟪-k, y⟫_ℝ : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, inner_neg_left,
      Complex.ofReal_neg]; ring_nf
  have hstar : (starRingEnd ℂ) (res y) = -res y := Complex.ext (by simp [hre y]) (by simp)
  rw [map_mul, hexp, hstar]; ring

/-- Exact equivalence between the real-field HOS surface PDEs `∂_t ζ - W^{(1)} = W_cal_M`,
`∂_t ψ + g ζ = T_cal_M` (`eq:ode_zetapsi`) and the complex CEEEs
`(∂_t - i β ω₀) A - ∂_z B = N_{A,M}`, `(∂_t - i β ω₀) B_s + g A = N_{B,M}` (`eq:ceees`,
L1334–1336) for time-dependent envelopes `A, B_s : Vec2 → ℝ → ℂ` when the residual has no
non-positive-half-plane Fourier spectrum. -/
theorem ceees_iff_real_surface_pde {k₀ : Vec2} (ω₀ α β g t : ℝ)
    {A B_s : Vec2 → ℝ → ℂ} {dAz dAtA dAtB NA NB : Vec2 → ℂ}
    (hA : ∀ x : Vec2, HasDerivAt (A x) (dAtA x) t)
    (hB : ∀ x : Vec2, HasDerivAt (B_s x) (dAtB x) t)
    (h_one_sided_A :
      let resA : Vec2 → ℂ := fun x ↦
        (dAtA x - Complex.I * ((β * ω₀ : ℝ) : ℂ) * A x t - dAz x - NA x) *
          carrierPhase k₀ ω₀ α β x t
      Continuous resA ∧ Integrable resA ∧ Integrable (physFourier resA) ∧
        (∀ k : Vec2, ⟪k, k₀⟫_ℝ ≤ 0 → physFourier resA k = 0))
    (h_one_sided_B :
      let resB : Vec2 → ℂ := fun x ↦
        (dAtB x - Complex.I * ((β * ω₀ : ℝ) : ℂ) * B_s x t + (g : ℂ) * A x t - NB x) *
          carrierPhase k₀ ω₀ α β x t
      Continuous resB ∧ Integrable resB ∧ Integrable (physFourier resB) ∧
        (∀ k : Vec2, ⟪k, k₀⟫_ℝ ≤ 0 → physFourier resB k = 0)) :
    let ζ : Vec2 → ℝ → ℝ := fun x s ↦
      ((1 / 2 : ℂ) * (A x s * carrierPhase k₀ ω₀ α β x s +
        star (A x s * carrierPhase k₀ ω₀ α β x s))).re
    let ψ : Vec2 → ℝ → ℝ := fun x s ↦
      ((1 / 2 : ℂ) * (B_s x s * carrierPhase k₀ ω₀ α β x s +
        star (B_s x s * carrierPhase k₀ ω₀ α β x s))).re
    let W1 : Vec2 → ℝ := fun x ↦
      ((1 / 2 : ℂ) * (dAz x * carrierPhase k₀ ω₀ α β x t +
        star (dAz x * carrierPhase k₀ ω₀ α β x t))).re
    let WcalM : Vec2 → ℝ := fun x ↦
      ((1 / 2 : ℂ) * (NA x * carrierPhase k₀ ω₀ α β x t +
        star (NA x * carrierPhase k₀ ω₀ α β x t))).re
    let TcalM : Vec2 → ℝ := fun x ↦
      ((1 / 2 : ℂ) * (NB x * carrierPhase k₀ ω₀ α β x t +
        star (NB x * carrierPhase k₀ ω₀ α β x t))).re
    ((∀ x : Vec2,
        dAtA x - Complex.I * ((β * ω₀ : ℝ) : ℂ) * A x t - dAz x = NA x) ∧
     (∀ x : Vec2,
        dAtB x - Complex.I * ((β * ω₀ : ℝ) : ℂ) * B_s x t + (g : ℂ) * A x t = NB x)) ↔
    ((∀ x : Vec2, deriv (fun s ↦ ζ x s) t - W1 x = WcalM x) ∧
     (∀ x : Vec2, deriv (fun s ↦ ψ x s) t + g * ζ x t = TcalM x)) := by
  intro ζ ψ W1 WcalM TcalM
  have hcp : ∀ x : Vec2, HasDerivAt (fun s ↦ carrierPhase k₀ ω₀ α β x s)
      ((-Complex.I * ((β * ω₀ : ℝ) : ℂ)) * carrierPhase k₀ ω₀ α β x t) t := by
    intro x
    have hlin : HasDerivAt (fun s : ℝ ↦ α * ⟪k₀, x⟫_ℝ - β * ω₀ * s) (-(β * ω₀)) t := by
      simpa using ((hasDerivAt_id t).const_mul (β * ω₀)).const_sub (α * ⟪k₀, x⟫_ℝ)
    have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * ((α * ⟪k₀, x⟫_ℝ - β * ω₀ * s : ℝ) : ℂ))
        (-Complex.I * ((β * ω₀ : ℝ) : ℂ)) t :=
      (hlin.ofReal_comp.const_mul Complex.I).congr_deriv (by push_cast; ring)
    simpa [carrierPhase_apply, mul_comm] using harg.cexp
  have hΞ_A : ∀ x, HasDerivAt (fun s ↦ A x s * carrierPhase k₀ ω₀ α β x s)
      ((dAtA x - Complex.I * ((β * ω₀ : ℝ) : ℂ) * A x t) * carrierPhase k₀ ω₀ α β x t) t :=
    fun x ↦ ((hA x).mul (hcp x)).congr_deriv (by ring)
  have hΞ_B : ∀ x, HasDerivAt (fun s ↦ B_s x s * carrierPhase k₀ ω₀ α β x s)
      ((dAtB x - Complex.I * ((β * ω₀ : ℝ) : ℂ) * B_s x t) * carrierPhase k₀ ω₀ α β x t) t :=
    fun x ↦ ((hB x).mul (hcp x)).congr_deriv (by ring)
  have hderiv_re : ∀ (f : ℝ → ℂ) (df : ℂ), HasDerivAt f df t →
      deriv (fun s ↦ ((1 / 2 : ℂ) * (f s + star (f s))).re) t = df.re := by
    intro f df hf
    rw [show (fun s ↦ ((1 / 2 : ℂ) * (f s + star (f s))).re) = fun s ↦ (f s).re from
      funext fun s ↦ re_half_add_star (f s)]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf).deriv
  have hζ_t : ∀ x, deriv (fun s ↦ ζ x s) t =
      ((dAtA x - Complex.I * ((β * ω₀ : ℝ) : ℂ) * A x t) * carrierPhase k₀ ω₀ α β x t).re :=
    fun x ↦ hderiv_re _ _ (hΞ_A x)
  have hψ_t : ∀ x, deriv (fun s ↦ ψ x s) t =
      ((dAtB x - Complex.I * ((β * ω₀ : ℝ) : ℂ) * B_s x t) * carrierPhase k₀ ω₀ α β x t).re :=
    fun x ↦ hderiv_re _ _ (hΞ_B x)
  have hvanish : ∀ (res : Vec2 → ℂ), Continuous res → Integrable res →
      Integrable (physFourier res) → (∀ k : Vec2, ⟪k, k₀⟫_ℝ ≤ 0 → physFourier res k = 0) →
      (∀ x : Vec2, (res x).re = 0) → ∀ x : Vec2, res x = 0 := by
    intro res hrc hri hrF hr0 hre x
    have hF0 : ∀ k : Vec2, physFourier res k = 0 := by
      intro k
      rcases le_or_gt ⟪k, k₀⟫_ℝ 0 with hk | hk
      · exact hr0 k hk
      · have h1 := hr0 (-k) (by rw [inner_neg_left]; linarith)
        rw [physFourier_neg_of_re_zero hre k] at h1
        have h2 : star (physFourier res k) = 0 := by linear_combination -h1
        simpa using congrArg star h2
    rw [← physFourierInv_physFourier hrc hri hrF x, physFourierInv_apply]
    simp only [hF0, mul_zero, integral_zero]
  constructor
  · rintro ⟨hA_eq, hB_eq⟩
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [hζ_t x]; simp only [W1, WcalM, re_half_add_star]
      simpa [sub_mul, Complex.sub_re] using
        congrArg (fun z ↦ (z * carrierPhase k₀ ω₀ α β x t).re) (hA_eq x)
    · rw [hψ_t x]; simp only [ζ, TcalM, re_half_add_star]
      simpa [add_mul, Complex.add_re, mul_assoc, Complex.re_ofReal_mul] using
        congrArg (fun z ↦ (z * carrierPhase k₀ ω₀ α β x t).re) (hB_eq x)
  · rintro ⟨hkin, hdyn⟩
    rcases h_one_sided_A with ⟨hcA, hiA, hFA, h0A⟩
    rcases h_one_sided_B with ⟨hcB, hiB, hFB, h0B⟩
    have hA0 := hvanish _ hcA hiA hFA h0A (fun x ↦ by
      have hx := hkin x; rw [hζ_t x] at hx
      simp only [W1, WcalM, re_half_add_star] at hx
      rw [sub_mul, sub_mul, Complex.sub_re, Complex.sub_re]; linarith)
    have hB0 := hvanish _ hcB hiB hFB h0B (fun x ↦ by
      have hx := hdyn x; rw [hψ_t x] at hx
      simp only [ζ, TcalM, re_half_add_star] at hx
      have hmul : ((g : ℂ) * A x t * carrierPhase k₀ ω₀ α β x t).re =
          g * (A x t * carrierPhase k₀ ω₀ α β x t).re := by rw [mul_assoc, Complex.re_ofReal_mul]
      rw [sub_mul, add_mul, Complex.sub_re, Complex.add_re, hmul]; linarith)
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · have hx := hA0 x; rw [carrierPhase_apply, mul_eq_zero] at hx
      linear_combination hx.resolve_right (Complex.exp_ne_zero _)
    · have hx := hB0 x; rw [carrierPhase_apply, mul_eq_zero] at hx
      linear_combination hx.resolve_right (Complex.exp_ne_zero _)

/-- Unconditional non-vacuity witness for `ceees_iff_real_surface_pde`: exhibits genuinely
time-varying envelopes `A, B_s : Vec2 → ℝ → ℂ` with everywhere-nonzero amplitudes and time
derivatives (`dAtA x ≠ 0`, `dAtB x ≠ 0`) satisfying all hypotheses and both sides of the
equivalence. -/
theorem ceees_iff_real_surface_pde_nondegenerate_witness :
    let k₀ : Vec2 := EuclideanSpace.single 0 (1 : ℝ)
    let ω₀ : ℝ := dispersionOmega 1 1 k₀
    let f : Vec2 → ℂ := fun x ↦ (Real.exp (-‖x‖ ^ 2) : ℂ)
    let A : Vec2 → ℝ → ℂ := fun x s ↦ Complex.exp (((1 : ℂ) + Complex.I) * (s : ℂ)) * f x
    let B_s : Vec2 → ℝ → ℂ := fun x s ↦ Complex.exp (((1 : ℂ) - Complex.I) * (s : ℂ)) * f x
    let dAtA : Vec2 → ℂ := fun x ↦ ((1 : ℂ) + Complex.I) * f x
    let dAtB : Vec2 → ℂ := fun x ↦ ((1 : ℂ) - Complex.I) * f x
    let NA : Vec2 → ℂ := fun x ↦ dAtA x - Complex.I * ((1 * ω₀ : ℝ) : ℂ) * A x 0 - f x
    let NB : Vec2 → ℂ := fun x ↦ dAtB x - Complex.I * ((1 * ω₀ : ℝ) : ℂ) * B_s x 0 +
      (1 : ℂ) * A x 0
    let ζ : Vec2 → ℝ → ℝ := fun x s ↦
      ((1 / 2 : ℂ) * (A x s * carrierPhase k₀ ω₀ 1 1 x s +
        star (A x s * carrierPhase k₀ ω₀ 1 1 x s))).re
    let ψ : Vec2 → ℝ → ℝ := fun x s ↦
      ((1 / 2 : ℂ) * (B_s x s * carrierPhase k₀ ω₀ 1 1 x s +
        star (B_s x s * carrierPhase k₀ ω₀ 1 1 x s))).re
    let W1 : Vec2 → ℝ := fun x ↦
      ((1 / 2 : ℂ) * (f x * carrierPhase k₀ ω₀ 1 1 x 0 +
        star (f x * carrierPhase k₀ ω₀ 1 1 x 0))).re
    let WcalM : Vec2 → ℝ := fun x ↦
      ((1 / 2 : ℂ) * (NA x * carrierPhase k₀ ω₀ 1 1 x 0 +
        star (NA x * carrierPhase k₀ ω₀ 1 1 x 0))).re
    let TcalM : Vec2 → ℝ := fun x ↦
      ((1 / 2 : ℂ) * (NB x * carrierPhase k₀ ω₀ 1 1 x 0 +
        star (NB x * carrierPhase k₀ ω₀ 1 1 x 0))).re
    0 < ω₀ ∧
    (∀ x : Vec2, A x 0 ≠ 0 ∧ B_s x 0 ≠ 0 ∧ dAtA x ≠ 0 ∧ dAtB x ≠ 0) ∧
    (∀ x : Vec2, HasDerivAt (A x) (dAtA x) 0) ∧
    (∀ x : Vec2, HasDerivAt (B_s x) (dAtB x) 0) ∧
    (∀ x : Vec2, deriv (fun s ↦ ζ x s) 0 - W1 x = WcalM x) ∧
    (∀ x : Vec2, deriv (fun s ↦ ψ x s) 0 + (1 : ℝ) * ζ x 0 = TcalM x) := by
  intro k₀ ω₀ f A B_s dAtA dAtB NA NB ζ ψ W1 WcalM TcalM
  have hf_ne : ∀ x : Vec2, f x ≠ 0 := fun x ↦ Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have h1pI : (1 : ℂ) + Complex.I ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  have h1mI : (1 : ℂ) - Complex.I ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  have hexp_d : ∀ (c : ℂ) (x : Vec2),
      HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) * f x) (c * f x) 0 := fun c x ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul c
    exact (hlin.cexp.mul_const (f x)).congr_deriv (by simp)
  have hA : ∀ x : Vec2, HasDerivAt (A x) (dAtA x) 0 := hexp_d ((1 : ℂ) + Complex.I)
  have hB : ∀ x : Vec2, HasDerivAt (B_s x) (dAtB x) 0 := hexp_d ((1 : ℂ) - Complex.I)
  have hzero : Continuous (0 : Vec2 → ℂ) ∧ Integrable (0 : Vec2 → ℂ) ∧
      Integrable (physFourier (0 : Vec2 → ℂ)) ∧
      (∀ k : Vec2, ⟪k, k₀⟫_ℝ ≤ 0 → physFourier (0 : Vec2 → ℂ) k = 0) := by
    have hF0 : physFourier (0 : Vec2 → ℂ) = 0 := by ext k; simp [physFourier_apply]
    exact ⟨continuous_const, integrable_zero _ _ _, by rw [hF0]; exact integrable_zero _ _ _,
      fun k _ ↦ by rw [hF0]; rfl⟩
  have h_one_sided_A :
      let resA : Vec2 → ℂ := fun x ↦
        (dAtA x - Complex.I * ((1 * ω₀ : ℝ) : ℂ) * A x 0 - f x - NA x) *
          carrierPhase k₀ ω₀ 1 1 x 0
      Continuous resA ∧ Integrable resA ∧ Integrable (physFourier resA) ∧
        (∀ k : Vec2, ⟪k, k₀⟫_ℝ ≤ 0 → physFourier resA k = 0) := by
    dsimp only; rw [show (fun x ↦ (dAtA x - Complex.I * ((1 * ω₀ : ℝ) : ℂ) * A x 0 - f x - NA x) *
      carrierPhase k₀ ω₀ 1 1 x 0) = 0 from by ext x; dsimp [NA]; ring]; exact hzero
  have h_one_sided_B :
      let resB : Vec2 → ℂ := fun x ↦
        (dAtB x - Complex.I * ((1 * ω₀ : ℝ) : ℂ) * B_s x 0 + (1 : ℂ) * A x 0 - NB x) *
          carrierPhase k₀ ω₀ 1 1 x 0
      Continuous resB ∧ Integrable resB ∧ Integrable (physFourier resB) ∧
        (∀ k : Vec2, ⟪k, k₀⟫_ℝ ≤ 0 → physFourier resB k = 0) := by
    dsimp only; rw [show (fun x ↦ (dAtB x - Complex.I * ((1 * ω₀ : ℝ) : ℂ) * B_s x 0 +
      (1 : ℂ) * A x 0 - NB x) * carrierPhase k₀ ω₀ 1 1 x 0) = 0 from by ext x; dsimp [NB]; ring]
    exact hzero
  have hpde := (ceees_iff_real_surface_pde (k₀ := k₀) ω₀ 1 1 1 0 hA hB
    h_one_sided_A h_one_sided_B).mp ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact ⟨dispersionOmega_unit_pos,
    fun x ↦ ⟨by dsimp [A]; simp [hf_ne x], by dsimp [B_s]; simp [hf_ne x],
      mul_ne_zero h1pI (hf_ne x), mul_ne_zero h1mI (hf_ne x)⟩,
    hA, hB, hpde.1, hpde.2⟩

/-- Harmonic forcing sum `N_{A,M}`, `N_{B,M}` (`L1347–1358`). -/
noncomputable def ceeeForcingSum (N_mj : ℕ → ℕ → Vec2 → ℝ → ℂ) (k₀ : Vec2) (ω₀ α β : ℝ)
    (M : ℕ) (x : Vec2) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 0 m,
    N_mj m j x t * carrierPhase k₀ ω₀ α β x t ^ ((j : ℤ) - 1)

/-- Expanded formula for `ceeeForcingSum`. -/
theorem ceeeForcingSum_eq (N_mj : ℕ → ℕ → Vec2 → ℝ → ℂ) (k₀ : Vec2) (ω₀ α β : ℝ)
    (M : ℕ) (x : Vec2) (t : ℝ) :
    ceeeForcingSum N_mj k₀ ω₀ α β M x t =
      ∑ m ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 0 m,
        N_mj m j x t * carrierPhase k₀ ω₀ α β x t ^ ((j : ℤ) - 1) := by
  rfl

/-- First-order vanishing `N^{(1,0)} = N^{(1,1)} = 0` (`L1362`) and reduction of `ceeeForcingSum`
to `m ∈ Finset.Icc 2 M`, matching `hosScriptW_one` and `hosScriptT_one`. -/
theorem ceeeForcingSum_eq_two_le {N_mj : ℕ → ℕ → Vec2 → ℝ → ℂ}
    (h10 : ∀ x t, N_mj 1 0 x t = 0) (h11 : ∀ x t, N_mj 1 1 x t = 0)
    (k₀ : Vec2) (ω₀ α β : ℝ) (M : ℕ) (x : Vec2) (t : ℝ) :
    hosScriptW (fun _ ↦ 0) 0 0 1 = 0 ∧
    hosScriptT (fun _ ↦ 0) 0 0 1 = 0 ∧
    ceeeForcingSum N_mj k₀ ω₀ α β M x t =
      ∑ m ∈ Finset.Icc 2 M, ∑ j ∈ Finset.Icc 0 m,
        N_mj m j x t * carrierPhase k₀ ω₀ α β x t ^ ((j : ℤ) - 1) := by
  refine ⟨hosScriptW_one _ _ _, hosScriptT_one _ _ _, ?_⟩
  rw [ceeeForcingSum_eq]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · rw [show Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp),
      show (∑ j ∈ Finset.Icc 0 1,
        N_mj 1 j x t * carrierPhase k₀ ω₀ α β x t ^ ((j : ℤ) - 1)) = 0 from by
        rw [show Finset.Icc 0 1 = {0, 1} by decide, Finset.sum_pair (by decide)]
        simp [h10 x t, h11 x t], zero_add]

private lemma physFourier_carrier_pow (k₀ : Vec2) (ω₀ α β : ℝ) (m : ℕ) (f : Vec2 → ℂ)
    (t : ℝ) (k : Vec2) :
    physFourier (fun y ↦ f y * carrierPhase k₀ ω₀ α β y t ^ m) (k + (m : ℝ) • (α • k₀)) =
      physFourier f k * Complex.exp (-Complex.I * ((m : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ))) := by
  rw [physFourier_apply, physFourier_apply, mul_assoc, ← integral_mul_const]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
  rw [carrierPhase_apply, ← Complex.exp_nat_mul]
  have hexp :
      Complex.exp (-Complex.I * (⟪k + (m : ℝ) • (α • k₀), y⟫_ℝ : ℂ)) *
          Complex.exp ((m : ℂ) * (Complex.I * ((α * ⟪k₀, y⟫_ℝ - β * ω₀ * t : ℝ) : ℂ))) =
        Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) *
          Complex.exp (-Complex.I * ((m : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]; push_cast; ring
  calc Complex.exp (-Complex.I * (⟪k + (m : ℝ) • (α • k₀), y⟫_ℝ : ℂ)) *
        (f y * Complex.exp ((m : ℂ) * (Complex.I * ((α * ⟪k₀, y⟫_ℝ - β * ω₀ * t : ℝ) : ℂ))))
      = (Complex.exp (-Complex.I * (⟪k + (m : ℝ) • (α • k₀), y⟫_ℝ : ℂ)) *
          Complex.exp ((m : ℂ) * (Complex.I * ((α * ⟪k₀, y⟫_ℝ - β * ω₀ * t : ℝ) : ℂ)))) *
          f y := by ring
    _ = _ := by rw [hexp]; ring

/-- Superharmonic self-projection `N^{(mm)} = f` (`L1379–1388`): when `physFourier f` is
supported in `{k | 0 < ⟪k + m α k₀, k₀⟫_ℝ}`, applying `envTransform` at order `m` to
`Re(f(x) Ξ(x, t)^m)` recovers `f(x)` identically. -/
theorem superharmonic_envTransform_eq_self (k₀ : Vec2) (ω₀ α β : ℝ) (m : ℕ)
    {f : Vec2 → ℂ} (hc : Continuous f) (hInt : Integrable f)
    (hF : Integrable (physFourier f))
    (hsupp : ∀ k : Vec2, ⟪k + (m : ℝ) • (α • k₀), k₀⟫_ℝ ≤ 0 → physFourier f k = 0)
    (t : ℝ) (x : Vec2) :
    let fReal : Vec2 → ℝ := fun y ↦
      ((1 / 2 : ℂ) * (f y * carrierPhase k₀ ω₀ α β y t ^ m +
        star (f y * carrierPhase k₀ ω₀ α β y t ^ m))).re
    envTransform k₀ ω₀ α β m (fun y ↦ (fReal y : ℂ)) t x = f x := by
  intro fReal
  have hfReal_eq : (fun y ↦ (fReal y : ℂ)) = fun y ↦
      (1 / 2 : ℂ) * (f y * carrierPhase k₀ ω₀ α β y t ^ m +
        star (f y * carrierPhase k₀ ω₀ α β y t ^ m)) := by
    ext y
    have him : ∀ w : ℂ, ((1 / 2 : ℂ) * (w + star w)).im = 0 := fun w ↦ by
      simp [Complex.mul_im, Complex.conj_im]
    exact Complex.ext (by simp [fReal])
      (by dsimp only [fReal]; rw [Complex.ofReal_im, him])
  have hspec : ∀ k : Vec2,
      envSpectrum k₀ ω₀ α β m (fun y ↦ (fReal y : ℂ)) t k = physFourier f k := by
    intro k; rw [envSpectrum_apply, hfReal_eq]
    have hcont_p : Continuous (fun y : Vec2 ↦ carrierPhase k₀ ω₀ α β y t ^ m) := by
      simp only [carrierPhase_apply]; fun_prop
    have hInt1 : Integrable (fun y ↦ f y * carrierPhase k₀ ω₀ α β y t ^ m) :=
      hInt.norm.mono' (hInt.1.mul hcont_p.aestronglyMeasurable) (Filter.Eventually.of_forall
        fun y ↦ by rw [norm_mul, norm_pow, carrierPhase_apply, Complex.norm_exp]; simp)
    have hInt2 : Integrable (fun y ↦ star (f y * carrierPhase k₀ ω₀ α β y t ^ m)) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hInt1
    have hmul_int : ∀ {g : Vec2 → ℂ}, Integrable g →
        Integrable (fun y : Vec2 ↦
          Complex.exp (-Complex.I * (⟪k + (m : ℝ) • (α • k₀), y⟫_ℝ : ℂ)) * g y) := fun hg ↦
      hg.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg.1)
        (Filter.Eventually.of_forall fun y ↦ by rw [norm_mul, Complex.norm_exp]; simp)
    set E_m := Complex.exp (-Complex.I * ((m : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ)))
    set E_m_conj := Complex.exp (Complex.I * ((m : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ)))
    have ht2 : physFourier (fun y ↦ star (f y * carrierPhase k₀ ω₀ α β y t ^ m))
        (k + (m : ℝ) • (α • k₀)) =
        star (physFourier f (-k - (2 * m : ℝ) • (α • k₀))) * E_m_conj := by
      rw [physFourier_apply, physFourier_apply, Complex.star_def, map_mul, map_inv₀,
        Complex.conj_ofReal, ← integral_conj, mul_assoc, ← integral_mul_const]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
      rw [carrierPhase_apply, ← Complex.exp_nat_mul]
      have hs1 : (starRingEnd ℂ)
          (Complex.exp (-Complex.I * (⟪-k - (2 * m : ℝ) • (α • k₀), y⟫_ℝ : ℂ)) * f y) =
          Complex.exp (Complex.I * (⟪-k - (2 * m : ℝ) • (α • k₀), y⟫_ℝ : ℂ)) *
            (starRingEnd ℂ) (f y) := by
        rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
        simp
      have hs2 : (starRingEnd ℂ) (f y * Complex.exp ((m : ℂ) *
          (Complex.I * ((α * ⟪k₀, y⟫_ℝ - β * ω₀ * t : ℝ) : ℂ)))) =
          (starRingEnd ℂ) (f y) * Complex.exp (-(m : ℂ) *
            (Complex.I * ((α * ⟪k₀, y⟫_ℝ - β * ω₀ * t : ℝ) : ℂ))) := by
        rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_natCast,
          map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf
      have hexp :
          Complex.exp (-Complex.I * (⟪k + (m : ℝ) • (α • k₀), y⟫_ℝ : ℂ)) *
              Complex.exp (-(m : ℂ) * (Complex.I * ((α * ⟪k₀, y⟫_ℝ - β * ω₀ * t : ℝ) : ℂ))) =
            Complex.exp (Complex.I * (⟪-k - (2 * m : ℝ) • (α • k₀), y⟫_ℝ : ℂ)) * E_m_conj := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
        simp only [inner_add_left, inner_sub_left, inner_neg_left, inner_smul_left,
          RCLike.conj_to_real]; push_cast; ring
      rw [hs1, hs2]; linear_combination (starRingEnd ℂ) (f y) * hexp
    have hFour : physFourier (fun y ↦ (1 / 2 : ℂ) * (f y * carrierPhase k₀ ω₀ α β y t ^ m +
        star (f y * carrierPhase k₀ ω₀ α β y t ^ m))) (k + (m : ℝ) • (α • k₀)) =
        (1 / 2 : ℂ) * (physFourier f k * E_m +
          star (physFourier f (-k - (2 * m : ℝ) • (α • k₀))) * E_m_conj) := by
      have hsub : (fun y ↦ Complex.exp (-Complex.I * (⟪k + (m : ℝ) • (α • k₀), y⟫_ℝ : ℂ)) *
          ((1 / 2 : ℂ) * (f y * carrierPhase k₀ ω₀ α β y t ^ m +
            star (f y * carrierPhase k₀ ω₀ α β y t ^ m)))) = fun y ↦
          (1 / 2 : ℂ) * (Complex.exp (-Complex.I * (⟪k + (m : ℝ) • (α • k₀), y⟫_ℝ : ℂ)) *
              (f y * carrierPhase k₀ ω₀ α β y t ^ m) +
            Complex.exp (-Complex.I * (⟪k + (m : ℝ) • (α • k₀), y⟫_ℝ : ℂ)) *
              star (f y * carrierPhase k₀ ω₀ α β y t ^ m)) := by ext y; ring
      rw [physFourier_apply, hsub, integral_const_mul, integral_add (hmul_int hInt1)
        (hmul_int hInt2), ← physFourier_carrier_pow k₀ ω₀ α β m f t k, ← ht2, physFourier_apply,
        physFourier_apply]; ring
    rw [hFour]
    by_cases hk : 0 < ⟪k + (m : ℝ) • (α • k₀), k₀⟫_ℝ
    · rw [heaviside_pos hk]
      have hneg : ⟪(-k - (2 * m : ℝ) • (α • k₀)) + (m : ℝ) • (α • k₀), k₀⟫_ℝ ≤ 0 := by
        rw [show (-k - (2 * m : ℝ) • (α • k₀)) + (m : ℝ) • (α • k₀) =
            -(k + (m : ℝ) • (α • k₀)) by
          rw [show (2 * m : ℝ) = (m : ℝ) + (m : ℝ) by ring, add_smul]; abel, inner_neg_left]
        linarith
      rw [hsupp _ hneg, star_zero, zero_mul, add_zero, Complex.ofReal_one]
      have hcan : E_m * Complex.exp (Complex.I * ((m : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ))) = 1 := by
        dsimp [E_m]; rw [← Complex.exp_add]; simp
      linear_combination physFourier f k * hcan
    · have hle : ⟪k + (m : ℝ) • (α • k₀), k₀⟫_ℝ ≤ 0 := not_lt.mp hk
      rw [heaviside_nonpos hle, hsupp k hle]; simp
  rw [envTransform_apply, funext hspec]
  exact physFourierInv_physFourier hc hInt hF x

/-! ## Section 3: Fourier-Space CEEEs and Exponential Integrator (`sub:expInt`, L1403–1623) -/

/-- Fourier-space CEEE vertical derivative multiplier (`eq:ceees_fft`, L1423):
`‖k + α k₀‖ tanh(‖k + α k₀‖ h) = Ω² / g` for `g > 0`, `h ≥ 0`. -/
theorem ceee_surface_multiplier_eq {g h : ℝ} (hg : 0 < g) (hh : 0 ≤ h) (α : ℝ) (k₀ k : Vec2) :
    ‖k + α • k₀‖ * Real.tanh (‖k + α • k₀‖ * h) =
      (dispersionOmega g h (k + α • k₀)) ^ 2 / g := by
  rw [dispersionOmega_apply, Real.sq_sqrt (by
    refine mul_nonneg (mul_nonneg hg.le (norm_nonneg _)) ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (norm_nonneg _) hh))
      (Real.cosh_pos _).le)]
  field_simp [hg.ne']

/-- **Discrepancy L1423 disproof**: literal `eq:ceees_fft` omits `α` in
`|k + k₀| tanh(|k + k₀| h)`. -/
theorem erratum_ceees_fft_omitted_alpha_L1423 :
    let g : ℝ := 1
    let h : ℝ := 1
    let α : ℝ := 2
    let k₀ : Vec2 := EuclideanSpace.single 0 (1 : ℝ)
    let k : Vec2 := 0
    ‖k + k₀‖ * Real.tanh (‖k + k₀‖ * h) ≠
      (dispersionOmega g h (k + α • k₀)) ^ 2 / g := by
  intro g h α k₀ k
  rw [← ceee_surface_multiplier_eq (g := g) (h := h) zero_lt_one zero_le_one α k₀ k]
  have hn1 : ‖k + k₀‖ = 1 := by simp [k, k₀]
  have hn2 : ‖k + α • k₀‖ = 2 := by
    rw [show k + α • k₀ = EuclideanSpace.single 0 (2 : ℝ) by
      ext i; fin_cases i <;> simp [k, k₀, α]]
    simp [PiLp.norm_single]
  rw [hn1, hn2, one_mul, one_mul]
  have h12 : Real.tanh 1 < Real.tanh 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_lt_div_iff₀ (Real.cosh_pos 1) (Real.cosh_pos 2)]
    have hs : 0 < Real.sinh (2 - 1) := Real.sinh_pos_iff.mpr (by norm_num)
    rw [Real.sinh_sub] at hs; linarith
  have h01 : (0 : ℝ) < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
  dsimp [h]; rw [mul_one]; linarith

/-- At `s = 0`, `ceeeExpMat g ω₀ β Ω 0 = 1`. -/
theorem ceeeExpMat_zero (g ω₀ β Ω : ℝ) :
    ceeeExpMat g ω₀ β Ω 0 = 1 := by
  ext i j; rw [ceeeExpMat_apply, Matrix.one_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Group law `ceeeExpMat g ω₀ β Ω (s₁ + s₂) = ceeeExpMat g ω₀ β Ω s₁ * ceeeExpMat g ω₀ β Ω s₂`
for `g ≠ 0` and `Ω ≠ 0`. -/
theorem ceeeExpMat_add {g Ω : ℝ} (hg : g ≠ 0) (hΩ : Ω ≠ 0) (ω₀ β s₁ s₂ : ℝ) :
    ceeeExpMat g ω₀ β Ω (s₁ + s₂) =
      ceeeExpMat g ω₀ β Ω s₁ * ceeeExpMat g ω₀ β Ω s₂ := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [ceeeExpMat_apply]
  rw [show Complex.exp (Complex.I * ((β * ω₀ * (s₁ + s₂) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((β * ω₀ * s₁ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((β * ω₀ * s₂ : ℝ) : ℂ)) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring, add_mul, Real.cos_add, Real.sin_add]
  fin_cases i <;> fin_cases j <;> (push_cast; field_simp [hg, hΩ]; ring)

/-- Inverse property `ceeeExpMat g ω₀ β Ω s * ceeeExpMat g ω₀ β Ω (-s) = 1`. -/
theorem ceeeExpMat_mul_neg {g Ω : ℝ} (hg : g ≠ 0) (hΩ : Ω ≠ 0) (ω₀ β s : ℝ) :
    ceeeExpMat g ω₀ β Ω s * ceeeExpMat g ω₀ β Ω (-s) = 1 := by
  rw [← ceeeExpMat_add hg hΩ ω₀ β s (-s), add_neg_cancel, ceeeExpMat_zero]

/-- Commutativity `ceeeLinMat * ceeeExpMat s = ceeeExpMat s * ceeeLinMat`. -/
theorem ceeeLinMat_mul_ceeeExpMat {g Ω : ℝ} (hg : g ≠ 0) (hΩ : Ω ≠ 0) (ω₀ β s : ℝ) :
    ceeeLinMat g ω₀ β Ω * ceeeExpMat g ω₀ β Ω s =
      ceeeExpMat g ω₀ β Ω s * ceeeLinMat g ω₀ β Ω := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, ceeeLinMat_apply, ceeeExpMat_apply]
  fin_cases i <;> fin_cases j <;> (push_cast; field_simp [hg, hΩ])
  · ring
  · ring

/-- Entrywise ODE `d/ds ceeeExpMat(s)_{i,j} = (ceeeLinMat * ceeeExpMat(s))_{i,j}`. -/
theorem hasDerivAt_ceeeExpMat {g Ω : ℝ} (hg : g ≠ 0) (hΩ : Ω ≠ 0) (ω₀ β s : ℝ)
    (i j : Fin 2) :
    HasDerivAt (fun τ ↦ ceeeExpMat g ω₀ β Ω τ i j)
      ((ceeeLinMat g ω₀ β Ω * ceeeExpMat g ω₀ β Ω s) i j) s := by
  have hexp := hasDerivAt_exp_I_mul (β * ω₀) s
  have hcos : HasDerivAt (fun τ : ℝ ↦ ((Real.cos (τ * Ω) : ℝ) : ℂ))
      (((-Ω * Real.sin (s * Ω) : ℝ) : ℂ)) s := by
    simpa [mul_comm, mul_neg] using
      ((Real.hasDerivAt_cos (s * Ω)).comp s ((hasDerivAt_id s).mul_const Ω)).ofReal_comp
  have hsin_og : HasDerivAt (fun τ : ℝ ↦ ((Ω / g * Real.sin (τ * Ω) : ℝ) : ℂ))
      (((Ω / g * (Ω * Real.cos (s * Ω)) : ℝ) : ℂ)) s := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (((Real.hasDerivAt_sin (s * Ω)).comp s ((hasDerivAt_id s).mul_const Ω)).const_mul
        (Ω / g)).ofReal_comp
  have hsin_go : HasDerivAt (fun τ : ℝ ↦ ((-(g / Ω) * Real.sin (τ * Ω) : ℝ) : ℂ))
      (((-(g / Ω) * (Ω * Real.cos (s * Ω)) : ℝ) : ℂ)) s := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (((Real.hasDerivAt_sin (s * Ω)).comp s ((hasDerivAt_id s).mul_const Ω)).const_mul
        (-(g / Ω))).ofReal_comp
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ceeeLinMat_apply, ceeeExpMat_apply]
  · refine (hexp.mul hcos).congr_deriv ?_; push_cast; field_simp [hg, hΩ]
  · refine (hexp.mul hsin_og).congr_deriv ?_; push_cast; field_simp [hg, hΩ]
  · refine (hexp.mul hsin_go).congr_deriv ?_; push_cast; field_simp [hg, hΩ]; ring
  · refine (hexp.mul hcos).congr_deriv ?_; push_cast; field_simp [hg, hΩ]; ring

/-- Duhamel / variation-of-constants analytical solution (`eq:ABs_sol`, `eq:Idefs`, L1446–1510):
if `y'(τ) = ceeeLinMat *ᵥ y(τ) + f(τ)` on `uIcc t₀ t` with `f` continuous on `uIcc t₀ t`, then
`y(t) = ceeeExpMat(t - t₀) *ᵥ y(t₀) + ∫ τ in t₀..t, ceeeExpMat(t - τ) *ᵥ f(τ)`. -/
theorem duhamel_ceee_solution {g Ω : ℝ} (hg : g ≠ 0) (hΩ : Ω ≠ 0) (ω₀ β t₀ t : ℝ)
    {y f : ℝ → Fin 2 → ℂ}
    (hy : ∀ τ ∈ Set.uIcc t₀ t,
      HasDerivAt y (Matrix.mulVec (ceeeLinMat g ω₀ β Ω) (y τ) + f τ) τ)
    (hf : ContinuousOn f (Set.uIcc t₀ t)) :
    y t = Matrix.mulVec (ceeeExpMat g ω₀ β Ω (t - t₀)) (y t₀) +
      fun i ↦ ∫ τ in t₀..t, (Matrix.mulVec (ceeeExpMat g ω₀ β Ω (t - τ)) (f τ)) i := by
  have hexp_neg : ∀ (τ : ℝ) (i j : Fin 2),
      HasDerivAt (fun s ↦ ceeeExpMat g ω₀ β Ω (t - s) i j)
        (-((ceeeExpMat g ω₀ β Ω (t - τ) * ceeeLinMat g ω₀ β Ω) i j)) τ := by
    intro τ i j
    have hsub : HasDerivAt (fun s : ℝ ↦ t - s) (-1 : ℝ) τ :=
      (hasDerivAt_id τ).const_sub t
    have hcomp := (hasDerivAt_ceeeExpMat hg hΩ ω₀ β (t - τ) i j).scomp τ hsub
    rw [← ceeeLinMat_mul_ceeeExpMat hg hΩ ω₀ β (t - τ)]
    simpa [Function.comp_def, neg_one_smul] using hcomp
  have hint_eq : ∀ i : Fin 2,
      (∫ τ in t₀..t, (Matrix.mulVec (ceeeExpMat g ω₀ β Ω (t - τ)) (f τ)) i) =
        y t i - (Matrix.mulVec (ceeeExpMat g ω₀ β Ω (t - t₀)) (y t₀)) i := by
    intro i
    let Φ : ℝ → ℂ := fun τ ↦ (Matrix.mulVec (ceeeExpMat g ω₀ β Ω (t - τ)) (y τ)) i
    have hΦ_deriv : ∀ τ ∈ Set.uIcc t₀ t,
        HasDerivAt Φ ((Matrix.mulVec (ceeeExpMat g ω₀ β Ω (t - τ)) (f τ)) i) τ := by
      intro τ hτ
      have hy0 : HasDerivAt (fun s ↦ y s 0)
          ((Matrix.mulVec (ceeeLinMat g ω₀ β Ω) (y τ) + f τ) 0) τ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ)
          0).hasFDerivAt.comp_hasDerivAt τ (hy τ hτ)
      have hy1 : HasDerivAt (fun s ↦ y s 1)
          ((Matrix.mulVec (ceeeLinMat g ω₀ β Ω) (y τ) + f τ) 1) τ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ)
          1).hasFDerivAt.comp_hasDerivAt τ (hy τ hτ)
      rw [show Φ = fun s ↦
          ceeeExpMat g ω₀ β Ω (t - s) i 0 * y s 0 +
            ceeeExpMat g ω₀ β Ω (t - s) i 1 * y s 1 from by
        ext s; simp [Φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
      refine ((hexp_neg τ i 0).mul hy0 |>.add ((hexp_neg τ i 1).mul hy1)).congr_deriv ?_
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have hcont : ∀ a b : Fin 2, Continuous (fun τ ↦ ceeeExpMat g ω₀ β Ω (t - τ) a b) := by
      intro a b; simp only [ceeeExpMat_apply]; fin_cases a <;> fin_cases b <;> fun_prop
    have hΦ'_int : IntervalIntegrable
        (fun τ ↦ (Matrix.mulVec (ceeeExpMat g ω₀ β Ω (t - τ)) (f τ)) i) volume t₀ t := by
      rw [show (fun τ ↦ (Matrix.mulVec (ceeeExpMat g ω₀ β Ω (t - τ)) (f τ)) i) = fun τ ↦
          ceeeExpMat g ω₀ β Ω (t - τ) i 0 * f τ 0 +
            ceeeExpMat g ω₀ β Ω (t - τ) i 1 * f τ 1 from by
        ext τ; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
      exact ((hcont i 0).continuousOn.mul
          ((continuous_apply 0).comp_continuousOn hf)).intervalIntegrable.add
        ((hcont i 1).continuousOn.mul
          ((continuous_apply 1).comp_continuousOn hf)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv hΦ'_int
    dsimp [Φ] at hftc
    rwa [sub_self, ceeeExpMat_zero, Matrix.one_mulVec] at hftc
  ext i; simp only [Pi.add_apply, hint_eq i]; ring

/-- Repaired Fourier shift of harmonic forcing `g(x) Ξ(x, τ)^{j - 1}` (`eq:Idefs`, L1501–1505):
multiplying by `exp(i (j - 1) (α ⟨k₀, x⟩ - β ω₀ τ))` shifts the wavenumber to
`k - (j - 1) α k₀` (fixing the literal `+` typo in `L1504–1505` / `L1532–1533`). -/
theorem physFourier_harmonic_forcing_shift (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ)
    (g : Vec2 → ℂ) (τ : ℝ) (k : Vec2) :
    physFourier (fun x ↦ g x * carrierPhase k₀ ω₀ α β x τ ^ ((j : ℤ) - 1)) k =
      Complex.exp (-Complex.I * ((((j : ℤ) - 1 : ℤ) : ℝ) * β * ω₀ * τ : ℝ)) *
        physFourier g (k - (((j : ℤ) - 1 : ℤ) : ℝ) • (α • k₀)) := by
  rw [physFourier_apply, physFourier_apply, mul_left_comm]
  congr 1; rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [carrierPhase_apply, ← Complex.exp_int_mul]
  have hexp :
      Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
          Complex.exp (((((j : ℤ) - 1 : ℤ) : ℂ)) *
            (Complex.I * ((α * ⟪k₀, x⟫_ℝ - β * ω₀ * τ : ℝ) : ℂ))) =
        Complex.exp (-Complex.I * ((((j : ℤ) - 1 : ℤ) : ℝ) * β * ω₀ * τ : ℝ)) *
          Complex.exp (-Complex.I *
            (⟪k - (((j : ℤ) - 1 : ℤ) : ℝ) • (α • k₀), x⟫_ℝ : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]; push_cast; ring
  calc Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
        (g x * Complex.exp (((((j : ℤ) - 1 : ℤ) : ℂ)) *
          (Complex.I * ((α * ⟪k₀, x⟫_ℝ - β * ω₀ * τ : ℝ) : ℂ))))
      = g x * (Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
          Complex.exp (((((j : ℤ) - 1 : ℤ) : ℂ)) *
            (Complex.I * ((α * ⟪k₀, x⟫_ℝ - β * ω₀ * τ : ℝ) : ℂ)))) := by ring
    _ = _ := by rw [hexp]; ring

/-- **Discrepancy `eq:Idefs` (`L1504–1505`, `L1532–1533`) disproof**: literal `eq:Idefs` writes
`k + (j - 1) α k₀` instead of `k - (j - 1) α k₀` for the Fourier shift of
`g(x) exp(i (j - 1) (α ⟨k₀, x⟩ - β ω₀ τ))`. -/
theorem erratum_Idefs_shift_sign_L1504_false :
    let k₀ : Vec2 := EuclideanSpace.single 0 (1 : ℝ)
    let g : Vec2 → ℂ := fun x ↦ (Real.exp (-‖x‖ ^ 2) : ℂ)
    let j : ℕ := 2
    Continuous g ∧ Integrable g ∧
      physFourier (fun x ↦ g x * carrierPhase k₀ 1 1 1 x 0 ^ ((j : ℤ) - 1)) k₀ ≠
        Complex.exp (-Complex.I * ((((j : ℤ) - 1 : ℤ) : ℝ) * 1 * 1 * 0 : ℝ)) *
          physFourier g (k₀ + (((j : ℤ) - 1 : ℤ) : ℝ) • ((1 : ℝ) • k₀)) := by
  intro k₀ g j
  refine ⟨by dsimp [g]; fun_prop, integrable_gaussian, ?_⟩
  rw [physFourier_harmonic_forcing_shift]
  have hj1 : (((j : ℤ) - 1 : ℤ) : ℝ) = 1 := by norm_num [j]
  rw [hj1, one_smul, one_smul, sub_self, mul_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, one_mul, physFourier_gaussian 0, physFourier_gaussian (k₀ + k₀)]
  have hn2 : ‖k₀ + k₀‖ ^ 2 = 4 := by
    rw [show k₀ + k₀ = EuclideanSpace.single 0 (2 : ℝ) by
      ext i; fin_cases i
      · simp [k₀]; norm_num
      · simp [k₀]]
    simp [PiLp.norm_single]; norm_num
  rw [norm_zero, zero_pow two_ne_zero, zero_div, neg_zero, Complex.ofReal_zero, Complex.exp_zero,
    hn2]
  intro heq
  have hpi : ((4 * Real.pi : ℝ)⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero four_ne_zero Real.pi_ne_zero))
  have h1 := mul_left_cancel₀ hpi heq
  have hre := congrArg Complex.re h1
  rw [Complex.one_re, ← Complex.ofReal_exp, Complex.ofReal_re] at hre
  have hlt : Real.exp (-(4 / 4 : ℝ)) < 1 := by
    rw [show -(4 / 4 : ℝ) = -1 by norm_num]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Repaired closed-form rapidly varying integral matrix `I_n(t_{n+1})` (`eq:In`, L1552–1580):
fixes the overall prefactor sign (`+(1/2) i` for `1 - exp(...)`), the missing `i` in the
off-diagonals of the `+Ω` matrix, and the erroneous frequency `ω₀ + (j - 1) β ω₀` (`j β ω₀`). -/
noncomputable def ceeeIntegralMat (g ω₀ β Ω : ℝ) (j : ℕ) (t_next Δt : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let c0 : ℂ := (1 / 2 : ℂ) * Complex.I *
    Complex.exp (-Complex.I * ((((j : ℝ) - 1) * β * ω₀ * t_next : ℝ) : ℂ))
  let qp : ℂ := (1 - Complex.exp (Complex.I * (((j : ℝ) * β * ω₀ + Ω) * Δt : ℝ))) /
    (((j : ℝ) * β * ω₀ + Ω : ℝ) : ℂ)
  let qm : ℂ := (1 - Complex.exp (Complex.I * (((j : ℝ) * β * ω₀ - Ω) * Δt : ℝ))) /
    (((j : ℝ) * β * ω₀ - Ω : ℝ) : ℂ)
  Matrix.of fun (i l : Fin 2) ↦ match i, l with
    | 0, 0 => c0 * (qp + qm)
    | 0, 1 => c0 * ((Ω / g : ℝ) : ℂ) * Complex.I * (qm - qp)
    | 1, 0 => c0 * ((g / Ω : ℝ) : ℂ) * Complex.I * (qp - qm)
    | 1, 1 => c0 * (qp + qm)

/-- Entrywise closed-form entries of `ceeeIntegralMat`. -/
theorem ceeeIntegralMat_entries (g ω₀ β Ω : ℝ) (j : ℕ) (t_next Δt : ℝ) :
    let c0 : ℂ := (1 / 2 : ℂ) * Complex.I *
      Complex.exp (-Complex.I * ((((j : ℝ) - 1) * β * ω₀ * t_next : ℝ) : ℂ))
    let qp : ℂ := (1 - Complex.exp (Complex.I * (((j : ℝ) * β * ω₀ + Ω) * Δt : ℝ))) /
      (((j : ℝ) * β * ω₀ + Ω : ℝ) : ℂ)
    let qm : ℂ := (1 - Complex.exp (Complex.I * (((j : ℝ) * β * ω₀ - Ω) * Δt : ℝ))) /
      (((j : ℝ) * β * ω₀ - Ω : ℝ) : ℂ)
    ceeeIntegralMat g ω₀ β Ω j t_next Δt 0 0 = c0 * (qp + qm) ∧
    ceeeIntegralMat g ω₀ β Ω j t_next Δt 0 1 = c0 * ((Ω / g : ℝ) : ℂ) * Complex.I * (qm - qp) ∧
    ceeeIntegralMat g ω₀ β Ω j t_next Δt 1 0 = c0 * ((g / Ω : ℝ) : ℂ) * Complex.I * (qp - qm) ∧
    ceeeIntegralMat g ω₀ β Ω j t_next Δt 1 1 = c0 * (qp + qm) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

private lemma integral_exp_I_mul_sub {ω : ℝ} (hω : ω ≠ 0) (t_n Δt : ℝ) :
    (∫ τ in t_n..(t_n + Δt), Complex.exp (Complex.I * ((ω * (t_n + Δt - τ) : ℝ) : ℂ))) =
      Complex.I * ((1 - Complex.exp (Complex.I * ((ω * Δt : ℝ) : ℂ))) / (ω : ℂ)) := by
  set t1 := t_n + Δt
  let F : ℝ → ℂ := fun τ ↦
    (Complex.I / (ω : ℂ)) * Complex.exp (Complex.I * ((ω * (t1 - τ) : ℝ) : ℂ))
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hF : ∀ τ ∈ Set.uIcc t_n t1,
      HasDerivAt F (Complex.exp (Complex.I * ((ω * (t1 - τ) : ℝ) : ℂ))) τ := by
    intro τ _
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((ω * (t1 - s) : ℝ) : ℂ))
        (-Complex.I * (ω : ℂ)) τ := by
      simpa [mul_neg] using
        (((hasDerivAt_const τ t1).sub (hasDerivAt_id τ)).const_mul ω).ofReal_comp.const_mul
          Complex.I
    refine ((hlin.cexp).const_mul (Complex.I / (ω : ℂ))).congr_deriv ?_
    field_simp [hωc]; ring_nf; rw [Complex.I_sq]; ring
  have hInt : IntervalIntegrable
      (fun τ ↦ Complex.exp (Complex.I * ((ω * (t1 - τ) : ℝ) : ℂ))) volume t_n t1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hInt
  dsimp [F] at hftc
  rw [sub_self, show t1 - t_n = Δt by dsimp [t1]; ring] at hftc
  simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one] at hftc
  rw [hftc]; field_simp [hωc]

/-- Exact closed-form evaluation of `∫ τ in t_n..(t_n + Δt), ceeeExpMat(t_n + Δt - τ) *
exp(-i (j - 1) β ω₀ τ) = ceeeIntegralMat` when `j β ω₀ ± Ω ≠ 0`. -/
theorem integral_ceeeExpMat_eq_ceeeIntegralMat {g Ω : ℝ} (_hg : g ≠ 0) (_hΩ : Ω ≠ 0)
    (ω₀ β : ℝ) (j : ℕ) (t_n Δt : ℝ)
    (hplus : (j : ℝ) * β * ω₀ + Ω ≠ 0) (hminus : (j : ℝ) * β * ω₀ - Ω ≠ 0) (i l : Fin 2) :
    (∫ τ in t_n..(t_n + Δt),
        ceeeExpMat g ω₀ β Ω (t_n + Δt - τ) i l *
          Complex.exp (-Complex.I * ((((j : ℝ) - 1) * β * ω₀ * τ : ℝ) : ℂ))) =
      ceeeIntegralMat g ω₀ β Ω j (t_n + Δt) Δt i l := by
  set t1 := t_n + Δt; set ωp := (j : ℝ) * β * ω₀ + Ω; set ωm := (j : ℝ) * β * ω₀ - Ω
  set E0 := Complex.exp (-Complex.I * ((((j : ℝ) - 1) * β * ω₀ * t1 : ℝ) : ℂ))
  have hcos_exp : ∀ u : ℝ, (Real.cos u : ℂ) =
      (1 / 2 : ℂ) * (Complex.exp (Complex.I * (u : ℂ)) + Complex.exp (-Complex.I * (u : ℂ))) :=
    fun u ↦ by rw [Complex.ofReal_cos, Complex.cos,
      show (u : ℂ) * Complex.I = Complex.I * (u : ℂ) by ring,
      show -(u : ℂ) * Complex.I = -Complex.I * (u : ℂ) by ring]; ring
  have hsin_exp : ∀ u : ℝ, (Real.sin u : ℂ) = -(1 / 2 : ℂ) * Complex.I *
      (Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (-Complex.I * (u : ℂ))) :=
    fun u ↦ by rw [Complex.ofReal_sin, Complex.sin,
      show (u : ℂ) * Complex.I = Complex.I * (u : ℂ) by ring,
      show -(u : ℂ) * Complex.I = -Complex.I * (u : ℂ) by ring]; ring
  have hsplit : ∀ (c1 c2 : ℂ),
      (∫ τ in t_n..t1, E0 * (c1 * Complex.exp (Complex.I * ((ωp * (t1 - τ) : ℝ) : ℂ)) +
          c2 * Complex.exp (Complex.I * ((ωm * (t1 - τ) : ℝ) : ℂ)))) =
        E0 * (c1 * (Complex.I * ((1 - Complex.exp (Complex.I * ((ωp * Δt : ℝ) : ℂ))) /
            (ωp : ℂ))) +
          c2 * (Complex.I * ((1 - Complex.exp (Complex.I * ((ωm * Δt : ℝ) : ℂ))) /
            (ωm : ℂ)))) := fun c1 c2 ↦ by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_exp_I_mul_sub hplus t_n Δt, integral_exp_I_mul_sub hminus t_n Δt]
  have hp : ∀ τ : ℝ, Complex.exp (Complex.I * ((β * ω₀ * (t1 - τ) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (((t1 - τ) * Ω : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((((j : ℝ) - 1) * β * ω₀ * τ : ℝ) : ℂ)) =
      E0 * Complex.exp (Complex.I * ((ωp * (t1 - τ) : ℝ) : ℂ)) := fun τ ↦ by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp [E0, ωp]; push_cast; ring
  have hm : ∀ τ : ℝ, Complex.exp (Complex.I * ((β * ω₀ * (t1 - τ) : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * (((t1 - τ) * Ω : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((((j : ℝ) - 1) * β * ω₀ * τ : ℝ) : ℂ)) =
      E0 * Complex.exp (Complex.I * ((ωm * (t1 - τ) : ℝ) : ℂ)) := fun τ ↦ by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp [E0, ωm]; push_cast; ring
  have hcase : ∀ (a b : Fin 2) (c1 c2 : ℂ),
      (∀ τ, ceeeExpMat g ω₀ β Ω (t1 - τ) a b *
          Complex.exp (-Complex.I * ((((j : ℝ) - 1) * β * ω₀ * τ : ℝ) : ℂ)) =
        E0 * (c1 * Complex.exp (Complex.I * ((ωp * (t1 - τ) : ℝ) : ℂ)) +
          c2 * Complex.exp (Complex.I * ((ωm * (t1 - τ) : ℝ) : ℂ)))) →
      (∫ τ in t_n..t1, ceeeExpMat g ω₀ β Ω (t1 - τ) a b *
          Complex.exp (-Complex.I * ((((j : ℝ) - 1) * β * ω₀ * τ : ℝ) : ℂ))) =
        E0 * (c1 * (Complex.I * ((1 - Complex.exp (Complex.I * ((ωp * Δt : ℝ) : ℂ))) /
            (ωp : ℂ))) +
          c2 * (Complex.I * ((1 - Complex.exp (Complex.I * ((ωm * Δt : ℝ) : ℂ))) /
            (ωm : ℂ)))) := fun a b c1 c2 h ↦ by rw [funext h, hsplit]
  rcases ceeeIntegralMat_entries g ω₀ β Ω j t1 Δt with ⟨h00, h01, h10, h11⟩
  fin_cases i <;> fin_cases l <;> dsimp
  · rw [h00, hcase 0 0 (1 / 2) (1 / 2) fun τ ↦ by
      rw [ceeeExpMat_apply]; dsimp; rw [hcos_exp]
      linear_combination (1 / 2 : ℂ) * hp τ + (1 / 2 : ℂ) * hm τ]
    dsimp [E0, ωp, ωm, t1]; ring
  · rw [h01, hcase 0 1 (-(1 / 2) * Complex.I * ((Ω / g : ℝ) : ℂ))
      ((1 / 2) * Complex.I * ((Ω / g : ℝ) : ℂ)) fun τ ↦ by
      rw [ceeeExpMat_apply]; dsimp; rw [Complex.ofReal_mul (Ω / g), hsin_exp]
      linear_combination (-(1 / 2 : ℂ) * Complex.I * ((Ω / g : ℝ) : ℂ)) * hp τ +
        ((1 / 2 : ℂ) * Complex.I * ((Ω / g : ℝ) : ℂ)) * hm τ]
    dsimp [E0, ωp, ωm, t1]; ring
  · rw [h10, hcase 1 0 ((1 / 2) * Complex.I * ((g / Ω : ℝ) : ℂ))
      (-(1 / 2) * Complex.I * ((g / Ω : ℝ) : ℂ)) fun τ ↦ by
      rw [ceeeExpMat_apply]; dsimp; rw [Complex.ofReal_mul (-(g / Ω)), Complex.ofReal_neg, hsin_exp]
      linear_combination ((1 / 2 : ℂ) * Complex.I * ((g / Ω : ℝ) : ℂ)) * hp τ +
        (-(1 / 2 : ℂ) * Complex.I * ((g / Ω : ℝ) : ℂ)) * hm τ]
    dsimp [E0, ωp, ωm, t1]; ring
  · rw [h11, hcase 1 1 (1 / 2) (1 / 2) fun τ ↦ by
      rw [ceeeExpMat_apply]; dsimp; rw [hcos_exp]
      linear_combination (1 / 2 : ℂ) * hp τ + (1 / 2 : ℂ) * hm τ]
    dsimp [E0, ωp, ωm, t1]; ring

/-- **Discrepancy `eq:In` (`L1552–1580`) disproof**: literal `eq:In` has `-1/2 * I` prefactor
(with `1 - exp`), omits `i` in the off-diagonals of the first matrix, and writes `ω₀ + (j - 1) β ω₀`
instead of `j β ω₀`. -/
theorem erratum_In_L1552_false :
    let g : ℝ := 1
    let ω₀ : ℝ := 1
    let β : ℝ := 2
    let Ω : ℝ := 1
    let j : ℕ := 2
    let t_next : ℝ := 0
    let Δt : ℝ := Real.pi / 2
    let lit_In_01 : ℂ :=
      -(1 / 2 : ℂ) * Complex.I *
        Complex.exp (-Complex.I * ((((j : ℝ) - 1) * β * ω₀ * t_next : ℝ) : ℂ)) *
        (((1 - Complex.exp (Complex.I * (((ω₀ + ((j : ℝ) - 1) * β * ω₀ + Ω) * Δt : ℝ) : ℂ))) /
            (((ω₀ + ((j : ℝ) - 1) * β * ω₀ + Ω : ℝ) : ℂ))) * ((Ω / g : ℝ) : ℂ) +
         ((1 - Complex.exp (Complex.I * (((ω₀ + ((j : ℝ) - 1) * β * ω₀ - Ω) * Δt : ℝ) : ℂ))) /
            (((ω₀ + ((j : ℝ) - 1) * β * ω₀ - Ω : ℝ) : ℂ))) *
           (-Complex.I * ((Ω / g : ℝ) : ℂ)))
    lit_In_01 ≠ ceeeIntegralMat g ω₀ β Ω j t_next Δt 0 1 := by
  intro g ω₀ β Ω j t_next Δt lit_In_01
  have hexp_pi : Complex.exp (Complex.I * ((Real.pi : ℝ) : ℂ)) = -1 := by
    simpa [mul_comm] using Complex.exp_pi_mul_I
  have hexp_2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    simpa [mul_comm] using Complex.exp_two_pi_mul_I
  have hexp_5pi2 : Complex.exp (Complex.I * ((5 * Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((5 * Real.pi / 2 : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi : ℝ) : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.exp_add, hexp_2pi, one_mul]
    simpa [mul_comm] using Complex.exp_pi_div_two_mul_I
  have hexp_3pi2 : Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) =
        Complex.I * ((Real.pi : ℝ) : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.exp_add, hexp_pi]
    simpa [mul_comm] using Complex.exp_pi_div_two_mul_I
  have hlit : lit_In_01 = -(1 / 2 : ℂ) := by
    dsimp [lit_In_01, g, ω₀, β, Ω, j, t_next, Δt]
    rw [show (1 + ((2 : ℝ) - 1) * 2 * 1 + 1) * (Real.pi / 2) = 2 * Real.pi by ring,
      show (1 + ((2 : ℝ) - 1) * 2 * 1 - 1) * (Real.pi / 2) = Real.pi by ring,
      hexp_2pi, hexp_pi]
    norm_num; ring_nf; rw [Complex.I_sq]; ring
  have hrep : ceeeIntegralMat g ω₀ β Ω j t_next Δt 0 1 =
      -(1 / 15 : ℂ) - (4 / 15 : ℂ) * Complex.I := by
    rw [(ceeeIntegralMat_entries g ω₀ β Ω j t_next Δt).2.1]
    dsimp [g, ω₀, β, Ω, j, t_next, Δt]
    rw [show ((2 : ℝ) * 2 * 1 + 1) * (Real.pi / 2) = 5 * Real.pi / 2 by ring,
      show ((2 : ℝ) * 2 * 1 - 1) * (Real.pi / 2) = 3 * Real.pi / 2 by ring,
      hexp_5pi2, hexp_3pi2]
    norm_num; ring_nf; rw [Complex.I_pow_three, Complex.I_sq]; ring
  rw [hlit, hrep]
  intro heq; have hre := congrArg Complex.re heq; norm_num at hre

/-- Forward-Euler local truncation error bound `(1 / 2) * M_ℰ * L * Δt ^ 2` (`eq:Intn`,
L1521–1540) on the split residual `(∫ K • f) - (∫ K) • f(t_n)`. -/
theorem forward_euler_local_truncation_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E]
    (ℰ : ℝ → ℂ) (f : ℝ → E) (ω₀ β : ℝ) (j : ℕ) (t_n Δt M_ℰ L : ℝ)
    (hΔt : 0 ≤ Δt)
    (hℰ_cont : ContinuousOn ℰ (Set.Icc 0 Δt))
    (hf_cont : ContinuousOn f (Set.Icc t_n (t_n + Δt)))
    (hM : ∀ s ∈ Set.Icc 0 Δt, ‖ℰ s‖ ≤ M_ℰ)
    (hf : ∀ τ ∈ Set.Icc t_n (t_n + Δt), ‖f τ - f t_n‖ ≤ L * |τ - t_n|) :
    ‖(∫ τ in t_n..(t_n + Δt),
        (ℰ (t_n + Δt - τ) *
          Complex.exp (-Complex.I * ((((j : ℝ) - 1) * β * ω₀ * τ : ℝ) : ℂ))) • f τ) -
      (∫ τ in t_n..(t_n + Δt),
        ℰ (t_n + Δt - τ) *
          Complex.exp (-Complex.I * ((((j : ℝ) - 1) * β * ω₀ * τ : ℝ) : ℂ))) • f t_n‖ ≤
      (1 / 2 : ℝ) * M_ℰ * L * Δt ^ 2 := by
  let K : ℝ → ℂ := fun τ ↦
    ℰ (t_n + Δt - τ) * Complex.exp (-Complex.I * ((((j : ℝ) - 1) * β * ω₀ * τ : ℝ) : ℂ))
  have hle : t_n ≤ t_n + Δt := le_add_of_nonneg_right hΔt
  have hK_cont : ContinuousOn K (Set.Icc t_n (t_n + Δt)) :=
    (hℰ_cont.comp (continuous_const.sub continuous_id).continuousOn
      fun τ hτ ↦ by dsimp; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).mul
      (Continuous.continuousOn (by fun_prop))
  have hsplit :
      (∫ τ in t_n..(t_n + Δt), K τ • f τ) - (∫ τ in t_n..(t_n + Δt), K τ) • f t_n =
        ∫ τ in t_n..(t_n + Δt), K τ • (f τ - f t_n) := by
    have h1 : IntervalIntegrable (fun τ ↦ K τ • f τ) volume t_n (t_n + Δt) :=
      (hK_cont.smul hf_cont).intervalIntegrable_of_Icc hle
    have h2 : IntervalIntegrable (fun τ ↦ K τ • f t_n) volume t_n (t_n + Δt) :=
      (hK_cont.smul continuousOn_const).intervalIntegrable_of_Icc hle
    rw [← intervalIntegral.integral_smul_const K (f t_n),
      ← intervalIntegral.integral_sub h1 h2]
    exact intervalIntegral.integral_congr fun τ _ ↦ (smul_sub (K τ) (f τ) (f t_n)).symm
  change ‖(∫ τ in t_n..(t_n + Δt), K τ • f τ) - (∫ τ in t_n..(t_n + Δt), K τ) • f t_n‖ ≤ _
  rw [hsplit]
  have hM0 : 0 ≤ M_ℰ := (norm_nonneg (ℰ 0)).trans (hM 0 ⟨le_rfl, hΔt⟩)
  have hbound : ∀ᵐ τ ∂volume, τ ∈ Set.Ioc t_n (t_n + Δt) →
      ‖K τ • (f τ - f t_n)‖ ≤ M_ℰ * L * (τ - t_n) := by
    filter_upwards with τ hτ
    have hexp_norm :
        ‖Complex.exp (-Complex.I * ((((j : ℝ) - 1) * β * ω₀ * τ : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [norm_smul, norm_mul, hexp_norm, mul_one]
    have hfτ : ‖f τ - f t_n‖ ≤ L * (τ - t_n) := by
      simpa [abs_of_nonneg (sub_nonneg.mpr hτ.1.le)] using hf τ (Set.Ioc_subset_Icc_self hτ)
    calc ‖ℰ (t_n + Δt - τ)‖ * ‖f τ - f t_n‖
        ≤ M_ℰ * (L * (τ - t_n)) :=
          mul_le_mul (hM _ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩) hfτ (norm_nonneg _) hM0
      _ = M_ℰ * L * (τ - t_n) := by ring
  have hint_rhs : IntervalIntegrable (fun τ : ℝ ↦ M_ℰ * L * (τ - t_n)) volume t_n (t_n + Δt) :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le hle hbound hint_rhs
  have hint_eval :
      (∫ τ in t_n..(t_n + Δt), M_ℰ * L * (τ - t_n)) = (1 / 2 : ℝ) * M_ℰ * L * Δt ^ 2 := by
    have hF : ∀ τ ∈ Set.uIcc t_n (t_n + Δt),
        HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * M_ℰ * L * (s - t_n) ^ 2)
          (M_ℰ * L * (τ - t_n)) τ := fun τ _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s - t_n) ^ 2) (2 * (τ - t_n)) τ := by
        simpa using ((hasDerivAt_id' τ).sub_const t_n).fun_pow 2
      exact (h1.const_mul ((1 / 2 : ℝ) * M_ℰ * L)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_rhs]; ring
  rwa [hint_eval] at hnorm_le

/-! ## Section 4: Wave-Action Evolution and Energy Balance (`sub:wae`, L1629–1666) -/

/-- Repaired normal-mode wave-action evolution (`eq:wae_mid`, L1643–1645):
`∂_t â = -i (Ω - β ω₀) â + √(g / (2 Ω)) N̂_A + i √(Ω / (2 g)) N̂_B`. -/
theorem hasDerivAt_waveActionVar {g Ω : ℝ} (hg : 0 < g) (hΩ : 0 < Ω) (ω₀ β : ℝ)
    {A B : ℝ → ℂ} {NA NB : ℂ} {t : ℝ}
    (hA : HasDerivAt A
      (Complex.I * ((β * ω₀ : ℝ) : ℂ) * A t + ((Ω ^ 2 / g : ℝ) : ℂ) * B t + NA) t)
    (hB : HasDerivAt B
      ((-g : ℂ) * A t + Complex.I * ((β * ω₀ : ℝ) : ℂ) * B t + NB) t) :
    HasDerivAt (fun τ ↦ waveActionVar g Ω (A τ) (B τ))
      (-Complex.I * ((Ω - β * ω₀ : ℝ) : ℂ) * waveActionVar g Ω (A t) (B t) +
        (Real.sqrt (g / (2 * Ω)) : ℂ) * NA +
        Complex.I * (Real.sqrt (Ω / (2 * g)) : ℂ) * NB) t := by
  rw [show (fun τ ↦ waveActionVar g Ω (A τ) (B τ)) = fun τ ↦
      (Real.sqrt (g / (2 * Ω)) : ℂ) * A τ +
        (Complex.I * (Real.sqrt (Ω / (2 * g)) : ℂ)) * B τ from by
    ext τ; rw [waveActionVar_apply]]
  refine ((hA.const_mul _).add (hB.const_mul _)).congr_deriv ?_
  rw [waveActionVar_apply]
  have h1 : Real.sqrt (g / (2 * Ω)) * (Ω ^ 2 / g) = Ω * Real.sqrt (Ω / (2 * g)) := by
    calc Real.sqrt (g / (2 * Ω)) * (Ω ^ 2 / g)
        = Real.sqrt (g / (2 * Ω)) * Real.sqrt ((Ω ^ 2 / g) ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (Ω ^ 2) * Real.sqrt (Ω / (2 * g)) := by
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (sq_nonneg Ω)]
          congr 1; field_simp [hg.ne', hΩ.ne']
      _ = Ω * Real.sqrt (Ω / (2 * g)) := by rw [Real.sqrt_sq hΩ.le]
  have h2 : Real.sqrt (Ω / (2 * g)) * g = Ω * Real.sqrt (g / (2 * Ω)) := by
    calc Real.sqrt (Ω / (2 * g)) * g
        = Real.sqrt (Ω / (2 * g)) * Real.sqrt (g ^ 2) := by rw [Real.sqrt_sq hg.le]
      _ = Real.sqrt (Ω ^ 2) * Real.sqrt (g / (2 * Ω)) := by
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (sq_nonneg Ω)]
          congr 1; field_simp [hg.ne', hΩ.ne']
      _ = Ω * Real.sqrt (g / (2 * Ω)) := by rw [Real.sqrt_sq hΩ.le]
  have hc1 : (Real.sqrt (g / (2 * Ω)) : ℂ) * ((Ω ^ 2 / g : ℝ) : ℂ) =
      (Ω : ℂ) * (Real.sqrt (Ω / (2 * g)) : ℂ) := by exact_mod_cast h1
  have hc2 : (Real.sqrt (Ω / (2 * g)) : ℂ) * (g : ℂ) =
      (Ω : ℂ) * (Real.sqrt (g / (2 * Ω)) : ℂ) := by exact_mod_cast h2
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  calc (Real.sqrt (g / (2 * Ω)) : ℂ) *
        (Complex.I * ((β * ω₀ : ℝ) : ℂ) * A t + ((Ω ^ 2 / g : ℝ) : ℂ) * B t + NA) +
      Complex.I * (Real.sqrt (Ω / (2 * g)) : ℂ) *
        ((-g : ℂ) * A t + Complex.I * ((β * ω₀ : ℝ) : ℂ) * B t + NB)
      = Complex.I * ((β * ω₀ : ℝ) : ℂ) * ((Real.sqrt (g / (2 * Ω)) : ℂ) * A t) +
          ((Real.sqrt (g / (2 * Ω)) : ℂ) * ((Ω ^ 2 / g : ℝ) : ℂ)) * B t +
          (Real.sqrt (g / (2 * Ω)) : ℂ) * NA -
          Complex.I * ((Real.sqrt (Ω / (2 * g)) : ℂ) * (g : ℂ)) * A t +
          Complex.I ^ 2 * ((β * ω₀ : ℝ) : ℂ) * ((Real.sqrt (Ω / (2 * g)) : ℂ) * B t) +
          Complex.I * (Real.sqrt (Ω / (2 * g)) : ℂ) * NB := by ring
    _ = Complex.I * ((β * ω₀ : ℝ) : ℂ) * ((Real.sqrt (g / (2 * Ω)) : ℂ) * A t) +
          ((Ω : ℂ) * (Real.sqrt (Ω / (2 * g)) : ℂ)) * B t +
          (Real.sqrt (g / (2 * Ω)) : ℂ) * NA -
          Complex.I * ((Ω : ℂ) * (Real.sqrt (g / (2 * Ω)) : ℂ)) * A t +
          (-1) * ((β * ω₀ : ℝ) : ℂ) * ((Real.sqrt (Ω / (2 * g)) : ℂ) * B t) +
          Complex.I * (Real.sqrt (Ω / (2 * g)) : ℂ) * NB := by rw [hc1, hc2, hi]
    _ = _ := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- **Discrepancy `eq:wae_mid` (`L1643–1645`) disproof**: literal L1643–1645 omits `i`
in front of `√(Ω / (2 g)) N̂_B`. -/
theorem erratum_wae_mid_L1643_false :
    let g : ℝ := 2
    let Ω : ℝ := 1
    let ω₀ : ℝ := 1
    let β : ℝ := 1
    let A : ℝ → ℂ := fun _ ↦ 0
    let B : ℝ → ℂ := fun t ↦ t
    let NA : ℂ := 0
    let NB : ℂ := 1
    HasDerivAt A (Complex.I * ((β * ω₀ : ℝ) : ℂ) * A 0 + ((Ω ^ 2 / g : ℝ) : ℂ) * B 0 + NA) 0 ∧
    HasDerivAt B ((-g : ℂ) * A 0 + Complex.I * ((β * ω₀ : ℝ) : ℂ) * B 0 + NB) 0 ∧
    ¬ HasDerivAt (fun τ ↦ waveActionVar g Ω (A τ) (B τ))
      (-Complex.I * ((Ω - β * ω₀ : ℝ) : ℂ) * waveActionVar g Ω (A 0) (B 0) +
        (Real.sqrt (g / (2 * Ω)) : ℂ) * NA +
        (Real.sqrt (Ω / (2 * g)) : ℂ) * NB) 0 := by
  intro g Ω ω₀ β A B NA NB
  have hA : HasDerivAt A
      (Complex.I * ((β * ω₀ : ℝ) : ℂ) * A 0 + ((Ω ^ 2 / g : ℝ) : ℂ) * B 0 + NA) 0 := by
    simpa [A, B, NA] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  have hB : HasDerivAt B
      ((-g : ℂ) * A 0 + Complex.I * ((β * ω₀ : ℝ) : ℂ) * B 0 + NB) 0 := by
    simpa [A, B, NB] using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  refine ⟨hA, hB, fun hlit ↦ ?_⟩
  have heq := (hasDerivAt_waveActionVar (g := g) (Ω := Ω) zero_lt_two zero_lt_one ω₀ β hA hB).unique
    hlit
  have him := congrArg Complex.im heq
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, NB, NA, A, B, g, Ω] at him
  norm_num at him

/-- Repaired energy balance / wave-action equation (`eq:wae`, L1652–1654):
`d/dt |â(t)|² =
  2 Re(â(t)^* (√(g / (2 Ω)) N̂_A + i √(Ω / (2 g)) N̂_B))` and `â * star â` form. -/
theorem hasDerivAt_waveAction_normSq {g Ω : ℝ} (hg : 0 < g) (hΩ : 0 < Ω) (ω₀ β : ℝ)
    {A B : ℝ → ℂ} {NA NB : ℂ} {t : ℝ}
    (hA : HasDerivAt A
      (Complex.I * ((β * ω₀ : ℝ) : ℂ) * A t + ((Ω ^ 2 / g : ℝ) : ℂ) * B t + NA) t)
    (hB : HasDerivAt B
      ((-g : ℂ) * A t + Complex.I * ((β * ω₀ : ℝ) : ℂ) * B t + NB) t) :
    let a := fun τ ↦ waveActionVar g Ω (A τ) (B τ)
    let S : ℂ := (Real.sqrt (g / (2 * Ω)) : ℂ) * NA +
      Complex.I * (Real.sqrt (Ω / (2 * g)) : ℂ) * NB
    HasDerivAt (fun τ ↦ Complex.normSq (a τ)) (2 * (star (a t) * S).re) t ∧
    HasDerivAt (fun τ ↦ a τ * star (a τ))
      ((Real.sqrt (g / (2 * Ω)) : ℂ) * (NA * star (a t) + star NA * a t) +
        Complex.I * (Real.sqrt (Ω / (2 * g)) : ℂ) * (NB * star (a t) - star NB * a t)) t := by
  intro a S
  have ha : HasDerivAt a (-Complex.I * ((Ω - β * ω₀ : ℝ) : ℂ) * a t + S) t := by
    simpa [a, S, add_assoc] using hasDerivAt_waveActionVar hg hΩ ω₀ β hA hB
  have ha_star : HasDerivAt (fun τ ↦ star (a τ))
      (star (-Complex.I * ((Ω - β * ω₀ : ℝ) : ℂ) * a t + S)) t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t ha
  have hmul : HasDerivAt (fun τ ↦ a τ * star (a τ))
      ((Real.sqrt (g / (2 * Ω)) : ℂ) * (NA * star (a t) + star NA * a t) +
        Complex.I * (Real.sqrt (Ω / (2 * g)) : ℂ) * (NB * star (a t) - star NB * a t)) t := by
    refine (ha.mul ha_star).congr_deriv ?_
    simp only [S, star_add, star_mul, Complex.star_def, map_neg, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  have hnorm : HasDerivAt (fun τ ↦ Complex.normSq (a τ)) (2 * (star (a t) * S).re) t := by
    rw [show (fun τ ↦ Complex.normSq (a τ)) = fun τ ↦ (a τ * star (a τ)).re from by
      ext τ; rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]]
    refine ((Complex.reCLM.hasFDerivAt.comp t hmul.hasFDerivAt).hasDerivAt).congr_deriv ?_
    simp [S, Complex.conj_re, Complex.conj_im]; ring
  exact ⟨hnorm, hmul⟩

/-- **Discrepancy `eq:wae` (`L1652–1654`) disproof**: literal L1652–1654 writes
`(g / (2 Ω)) (N̂_B^* â + N̂_B â^*) + (Ω / (2 g)) (N̂_B^* â + N̂_B â^*)` (wrong prefactors,
`N̂_B` instead of `N̂_A`, and missing `i`/sign). -/
theorem erratum_wae_L1652_false :
    let g : ℝ := 2
    let Ω : ℝ := 1
    let ω₀ : ℝ := 1
    let β : ℝ := 1
    let A : ℝ → ℂ := fun t ↦ 1 + (t : ℂ)
    let B : ℝ → ℂ := fun _ ↦ 0
    let NA : ℂ := 1 - Complex.I
    let NB : ℂ := 2
    HasDerivAt A (Complex.I * ((β * ω₀ : ℝ) : ℂ) * A 0 + ((Ω ^ 2 / g : ℝ) : ℂ) * B 0 + NA) 0 ∧
    HasDerivAt B ((-g : ℂ) * A 0 + Complex.I * ((β * ω₀ : ℝ) : ℂ) * B 0 + NB) 0 ∧
    ¬ HasDerivAt (fun τ ↦ Complex.normSq (waveActionVar g Ω (A τ) (B τ)))
      (((g / (2 * Ω) : ℝ) : ℂ) * (star NB * waveActionVar g Ω (A 0) (B 0) +
          NB * star (waveActionVar g Ω (A 0) (B 0))) +
        ((Ω / (2 * g) : ℝ) : ℂ) * (star NB * waveActionVar g Ω (A 0) (B 0) +
          NB * star (waveActionVar g Ω (A 0) (B 0)))).re 0 := by
  intro g Ω ω₀ β A B NA NB
  have hA : HasDerivAt A
      (Complex.I * ((β * ω₀ : ℝ) : ℂ) * A 0 + ((Ω ^ 2 / g : ℝ) : ℂ) * B 0 + NA) 0 :=
    ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add (1 : ℂ)).congr_deriv (by
      dsimp [A, B, ω₀, β, NA]; push_cast; ring)
  have hB : HasDerivAt B
      ((-g : ℂ) * A 0 + Complex.I * ((β * ω₀ : ℝ) : ℂ) * B 0 + NB) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_deriv (by
      dsimp [A, B, g, NB]; push_cast; ring)
  refine ⟨hA, hB, fun hlit ↦ ?_⟩
  have heq := (hasDerivAt_waveAction_normSq (g := g) (Ω := Ω)
    zero_lt_two zero_lt_one ω₀ β hA hB).1.unique hlit
  have hL : (2 : ℝ) * (star (waveActionVar g Ω (A 0) (B 0)) *
      ((Real.sqrt (g / (2 * Ω)) : ℂ) * NA + Complex.I * (Real.sqrt (Ω / (2 * g)) : ℂ) * NB)).re =
      2 := by
    dsimp [A, B, g, Ω, NA, NB]
    rw [waveActionVar_apply]
    norm_num [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_re,
      Complex.conj_im]
  have hR : (((g / (2 * Ω) : ℝ) : ℂ) * (star NB * waveActionVar g Ω (A 0) (B 0) +
        NB * star (waveActionVar g Ω (A 0) (B 0))) +
      ((Ω / (2 * g) : ℝ) : ℂ) * (star NB * waveActionVar g Ω (A 0) (B 0) +
        NB * star (waveActionVar g Ω (A 0) (B 0)))).re = 5 := by
    dsimp [A, B, g, Ω, NB]
    rw [waveActionVar_apply]
    norm_num [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_re,
      Complex.conj_im]
  linarith

/-- Linear wave-action conservation (`eq:wae_conserv`, L1660): when `N̂_A = 0` and `N̂_B = 0`,
`d/dt |â(t)|² = 0` and `|â(t)|² = |â(t₀)|²` for all `t`. -/
theorem linear_waveAction_conservation {g Ω : ℝ} (hg : 0 < g) (hΩ : 0 < Ω) (ω₀ β : ℝ)
    {A B : ℝ → ℂ}
    (hA : ∀ t, HasDerivAt A
      (Complex.I * ((β * ω₀ : ℝ) : ℂ) * A t + ((Ω ^ 2 / g : ℝ) : ℂ) * B t) t)
    (hB : ∀ t, HasDerivAt B
      ((-g : ℂ) * A t + Complex.I * ((β * ω₀ : ℝ) : ℂ) * B t) t)
    (t₀ t : ℝ) :
    HasDerivAt (fun τ ↦ Complex.normSq (waveActionVar g Ω (A τ) (B τ))) 0 t ∧
    Complex.normSq (waveActionVar g Ω (A t) (B t)) =
      Complex.normSq (waveActionVar g Ω (A t₀) (B t₀)) := by
  have hderiv : ∀ τ, HasDerivAt (fun s ↦ Complex.normSq (waveActionVar g Ω (A s) (B s))) 0 τ := by
    intro τ
    have hA' : HasDerivAt A
        (Complex.I * ((β * ω₀ : ℝ) : ℂ) * A τ + ((Ω ^ 2 / g : ℝ) : ℂ) * B τ + 0) τ := by
      simpa only [add_zero] using hA τ
    have hB' : HasDerivAt B
        ((-g : ℂ) * A τ + Complex.I * ((β * ω₀ : ℝ) : ℂ) * B τ + 0) τ := by
      simpa only [add_zero] using hB τ
    have h := (hasDerivAt_waveAction_normSq hg hΩ ω₀ β hA' hB').1
    simpa only [mul_zero, zero_add, Complex.zero_re] using h
  exact ⟨hderiv t, is_const_of_deriv_eq_zero (fun τ ↦ (hderiv τ).differentiableAt)
    (fun τ ↦ (hderiv τ).deriv) t t₀⟩

end

end Papers.arxiv_2303_09276
