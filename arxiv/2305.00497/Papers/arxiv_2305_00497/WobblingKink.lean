module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Navarro-Obregón, L. M. Nieto, J. M.
   Queiruga, "Inclusion of radiation in the CCM approach of the $\phi^4$ model", arXiv:2305.00497
   (v1), https://arxiv.org/abs/2305.00497, DOI: https://doi.org/10.1103/PhysRevE.108.044216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00497.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import PaperLib.Analysis.SpecialFunctions.SechPowerFourier
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Leading Radiation from the Wobbling Kink

This module formalizes Section 3 and the cubic shape self-coupling `(4.2)`
of S. Navarro-Obregón, L. M. Nieto, and J. M. Queiruga, *Inclusion of radiation in the CCM
approach of the $\phi^4$ model* (`arXiv:2305.00497v1`, Phys. Rev. E 108, 044216 (2023)):
- Hyperbolic secant Fourier integrals and eigenmode orthogonality (`integral_sech_cube`,
  `integral_sech_pow_five`, `integral_sech_pow_seven`, `integral_sq_etaShape`,
  `integral_conj_etaRad_mul_etaShape`, `(4.2)`).
- Wobbling-kink ansatz `(3.1)`, linear perturbation `(3.2)`, harmonic shape oscillation `(3.3)`,
  second-order perturbation `(3.4)`, and formal projections `(3.5)`, `(3.6)`, and `(3.8)`.
- Exact overlap integral `F(q)` `(3.7)`, forced radiation `(3.8)–(3.9)` (with restored `A₀^2` and
  counterexample to the literal print), resonant secular limit at `q = 2√2`, emitted radiation
  `(3.10)`, asymptotic outgoing wave `(3.11)`, and Manton–Merabet decay `(3.12)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00497

open Filter MeasureTheory Set
open Real (sech)
open scoped Topology

/-! ## Section 1: Hyperbolic Secant Fourier and Eigenmode Normalization Helpers -/

private noncomputable def sechC (n : ℕ) (k x : ℝ) : ℂ :=
  ((Real.cosh x)⁻¹ ^ n : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
private noncomputable def tanhSechC (n : ℕ) (k x : ℝ) : ℂ :=
  (Real.tanh x : ℂ) * ((Real.cosh x)⁻¹ ^ n : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
private noncomputable def sechPair (n : ℕ) (k : ℝ) (a b : ℂ) (x : ℝ) : ℂ :=
  a * sechC n k x + b * tanhSechC n k x
private lemma integrable_sechC {n : ℕ} (hn : 1 ≤ n) (k : ℝ) : Integrable (sechC n k) :=
  Real.integrable_inv_cosh_pow_mul_cexp hn k
private lemma integrable_sechPair {n : ℕ} (hn : 1 ≤ n) (k : ℝ) (a b : ℂ) :
    Integrable (sechPair n k a b) :=
  ((integrable_sechC hn k).const_mul a).add
    ((Real.integrable_tanh_mul_inv_cosh_pow_mul_cexp hn k).const_mul b)
private lemma integral_sechPair {n : ℕ} (hn : 1 ≤ n) (k : ℝ) (a b : ℂ) :
    (∫ x : ℝ, sechPair n k a b x) =
      (a + b * (Complex.I * (k : ℂ) / (n : ℂ))) * (∫ x : ℝ, sechC n k x) := by
  dsimp only [sechPair, sechC, tanhSechC]
  rw [integral_add ((Real.integrable_inv_cosh_pow_mul_cexp hn k).const_mul a)
      ((Real.integrable_tanh_mul_inv_cosh_pow_mul_cexp hn k).const_mul b),
    integral_const_mul, integral_const_mul, Real.integral_tanh_mul_inv_cosh_pow_mul_cexp hn k]; ring
private lemma int_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x ↦ f x + g x) := hf.add hg
private lemma integral_sechC_two {k : ℝ} (hk : k ≠ 0) :
    (∫ x : ℝ, sechC 2 k x) = ((Real.pi * k / Real.sinh (Real.pi * k / 2) : ℝ) : ℂ) :=
  (integral_congr_ae (.of_forall fun x ↦ by simp [sechC])).trans
    (Real.integral_inv_cosh_sq_mul_cexp hk)
private lemma re_sechC_zero (n : ℕ) (x : ℝ) : (sechC n 0 x).re = sech x ^ n := by
  dsimp only [sechC]; rw [Real.sech_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  exact_mod_cast (show (((Real.cosh x)⁻¹ ^ n : ℝ) : ℂ).re = _ from Complex.ofReal_re _)
private lemma integral_real_of_sechC_zero {n : ℕ} (hn : 1 ≤ n) :
    (∫ x : ℝ, sech x ^ n) = (∫ x : ℝ, sechC n 0 x).re := by
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (integrable_sechC hn 0)]
  exact integral_congr_ae (.of_forall fun x ↦ (re_sechC_zero n x).symm)
private lemma integrable_sech_pow {n : ℕ} (hn : 1 ≤ n) : Integrable (fun x : ℝ ↦ sech x ^ n) :=
  (Complex.reCLM.integrable_comp (integrable_sechC hn 0)).congr
    (.of_forall fun x ↦ re_sechC_zero n x)

/-- Total integral of `sech(x)^3` on `ℝ`: `∫ x, sech x ^ 3 = π / 2`. -/
theorem integral_sech_cube : (∫ x : ℝ, sech x ^ 3) = Real.pi / 2 := by
  rw [integral_real_of_sechC_zero (by decide : 1 ≤ 3)]
  dsimp only [sechC]; rw [Real.integral_inv_cosh_cube_mul_cexp 0]; simp [Complex.ofReal_re]
/-- Total integral of `sech(x)^5` on `ℝ`: `∫ x, sech x ^ 5 = 3 π / 8`. -/
theorem integral_sech_pow_five : (∫ x : ℝ, sech x ^ 5) = 3 * Real.pi / 8 := by
  rw [integral_real_of_sechC_zero (by decide : 1 ≤ 5)]
  dsimp only [sechC]; rw [Real.integral_inv_cosh_pow_five_mul_cexp 0]
  simp [Complex.ofReal_re]; ring
/-- Total integral of `sech(x)^7` on `ℝ`: `∫ x, sech x ^ 7 = 5 π / 16`. -/
theorem integral_sech_pow_seven : (∫ x : ℝ, sech x ^ 7) = 5 * Real.pi / 16 := by
  rw [integral_real_of_sechC_zero (by decide : 1 ≤ 7)]
  dsimp only [sechC]
  rw [Real.integral_inv_cosh_pow_add_two_mul_cexp (n := 5) (by decide) 0,
    Real.integral_inv_cosh_pow_five_mul_cexp 0]
  norm_num; ring
/-- `L²` normalization `∫ x, η_s(x)^2 = 1` of the internal shape mode. -/
theorem integral_sq_etaShape : (∫ x : ℝ, etaShape x ^ 2) = 1 := integral_etaShape_sq

private lemma tanh_sq_C (x : ℝ) : (Real.tanh x : ℂ) ^ 2 = 1 - ((Real.cosh x)⁻¹ : ℂ) ^ 2 := by
  have h := Real.one_sub_tanh_sq_eq_sech_sq x; rw [Real.sech_def] at h
  exact_mod_cast (show Real.tanh x ^ 2 = 1 - (Real.cosh x)⁻¹ ^ 2 by linarith)
private lemma tanh_pows_C (x : ℝ) :
    (Real.tanh x : ℂ) ^ 3 = (Real.tanh x : ℂ) - (Real.tanh x : ℂ) * ((Real.cosh x)⁻¹ : ℂ) ^ 2 ∧
    (Real.tanh x : ℂ) ^ 4 = 1 - 2 * ((Real.cosh x)⁻¹ : ℂ) ^ 2 + ((Real.cosh x)⁻¹ : ℂ) ^ 4 ∧
    (Real.tanh x : ℂ) ^ 5 = (Real.tanh x : ℂ) - 2 * (Real.tanh x : ℂ) * ((Real.cosh x)⁻¹ : ℂ) ^ 2 +
      (Real.tanh x : ℂ) * ((Real.cosh x)⁻¹ : ℂ) ^ 4 := by
  have h := tanh_sq_C x
  exact ⟨by linear_combination (Real.tanh x : ℂ) * h,
    by linear_combination ((Real.tanh x : ℂ) ^ 2 + (1 - ((Real.cosh x)⁻¹ : ℂ) ^ 2)) * h,
    by linear_combination (Real.tanh x : ℂ) * ((Real.tanh x : ℂ) ^ 2 +
      (1 - ((Real.cosh x)⁻¹ : ℂ) ^ 2)) * h⟩
private lemma hasDerivAt_two_cos (a b c ω₁ ω₂ t : ℝ) :
    HasDerivAt (fun s ↦ a + b * Real.cos (ω₁ * s) + c * Real.cos (ω₂ * s))
      (-b * ω₁ * Real.sin (ω₁ * t) - c * ω₂ * Real.sin (ω₂ * t)) t ∧
    HasDerivAt (deriv fun s ↦ a + b * Real.cos (ω₁ * s) + c * Real.cos (ω₂ * s))
      (-b * ω₁ ^ 2 * Real.cos (ω₁ * t) - c * ω₂ ^ 2 * Real.cos (ω₂ * t)) t := by
  have hd1 (s : ℝ) : HasDerivAt (fun r ↦ a + b * Real.cos (ω₁ * r) + c * Real.cos (ω₂ * r))
      (-b * ω₁ * Real.sin (ω₁ * s) - c * ω₂ * Real.sin (ω₂ * s)) s :=
    (((hasDerivAt_const s a).add (((Real.hasDerivAt_cos (ω₁ * s)).scomp s
      ((hasDerivAt_id s).const_mul ω₁)).const_mul b)).add
      (((Real.hasDerivAt_cos (ω₂ * s)).scomp s
        ((hasDerivAt_id s).const_mul ω₂)).const_mul c)).congr_deriv (by ring)
  refine ⟨hd1 t, ?_⟩; rw [funext fun s ↦ (hd1 s).deriv]
  exact ((((Real.hasDerivAt_sin (ω₁ * t)).scomp t ((hasDerivAt_id t).const_mul ω₁)).const_mul
    (-b * ω₁)).sub (((Real.hasDerivAt_sin (ω₂ * t)).scomp t
    ((hasDerivAt_id t).const_mul ω₂)).const_mul (c * ω₂))).congr_deriv (by ring)

/-- Orthogonality `∫ x, η_q^*(x) η_s(x) = 0` between continuum and shape modes. -/
theorem integral_conj_etaRad_mul_etaShape (q : ℝ) :
    (∫ x : ℝ, starRingEnd ℂ (etaRad q x) * (etaShape x : ℂ)) = 0 := by
  simp_rw [mul_comm (starRingEnd ℂ (etaRad q _))]
  exact integral_etaShape_mul_conj_etaRad q

/-! ## Section 2: Wobbling Kink Ansatz and Perturbation Hierarchy `(3.1)–(3.5)` -/

/-- The wobbling-kink collective-coordinate ansatz `(3.1)`:
`ϕ(x, t) = ϕ_K(x) + c_s(t) η_s(x) + ∫ dq c_q(t) η_q(x)`. -/
noncomputable def wobblingAnsatz (c_s : ℝ → ℝ) (c_rad : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (kink x : ℂ) + (c_s t : ℂ) * (etaShape x : ℂ) + ∫ q : ℝ, c_rad t q * etaRad q x
theorem wobblingAnsatz_def : wobblingAnsatz = fun c_s c_rad x t ↦
    (kink x : ℂ) + (c_s t : ℂ) * (etaShape x : ℂ) + ∫ q : ℝ, c_rad t q * etaRad q x := by rfl
@[simp] theorem wobblingAnsatz_apply (c_s : ℝ → ℝ) (c_rad : ℝ → ℝ → ℂ) (x t : ℝ) :
    wobblingAnsatz c_s c_rad x t =
      (kink x : ℂ) + (c_s t : ℂ) * (etaShape x : ℂ) + ∫ q : ℝ, c_rad t q * etaRad q x := by rfl

/-- Reality of `wobblingAnsatz` under the Hermitian mode symmetry `c_{-q}(t) = c_q^*(t)`. -/
theorem conj_wobblingAnsatz_eq_self {c_s : ℝ → ℝ} {c_rad : ℝ → ℝ → ℂ} {x t : ℝ}
    (hint : Integrable (fun q : ℝ ↦ c_rad t q * etaRad q x))
    (hsymm : ∀ q : ℝ, c_rad t (-q) = starRingEnd ℂ (c_rad t q)) :
    starRingEnd ℂ (wobblingAnsatz c_s c_rad x t) = wobblingAnsatz c_s c_rad x t := by
  rw [wobblingAnsatz_apply]; simp only [map_add, map_mul, Complex.conj_ofReal]; congr 1
  have h1 := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint).symm
  have h2 : (∫ q : ℝ, Complex.conjCLE (c_rad t q * etaRad q x)) =
      ∫ q : ℝ, c_rad t (-q) * etaRad (-q) x :=
    integral_congr_ae (.of_forall fun q ↦ by
      change starRingEnd ℂ (c_rad t q * etaRad q x) = _
      rw [map_mul, ← hsymm q, ← etaRad_neg_eq_conj])
  exact (h1.trans h2).trans (by simpa using
    MeasureTheory.Measure.integral_comp_mul_left (fun q ↦ c_rad t q * etaRad q x) (-1))

/-- Vanishing imaginary part of `wobblingAnsatz` when `c_{-q}(t) = c_q^*(t)`. -/
theorem im_wobblingAnsatz_eq_zero {c_s : ℝ → ℝ} {c_rad : ℝ → ℝ → ℂ} {x t : ℝ}
    (hint : Integrable (fun q : ℝ ↦ c_rad t q * etaRad q x))
    (hsymm : ∀ q : ℝ, c_rad t (-q) = starRingEnd ℂ (c_rad t q)) :
    (wobblingAnsatz c_s c_rad x t).im = 0 := by
  have hc := congrArg Complex.im (conj_wobblingAnsatz_eq_self (c_s := c_s) hint hsymm)
  simp only [Complex.conj_im] at hc; linarith

/-- Linear harmonic shape-mode oscillation `c_s(t) = A₀ cos(ω_s t)` from `(3.3)`. -/
noncomputable def harmonOscillSol (A₀ t : ℝ) : ℝ := A₀ * Real.cos (omegaShape * t)
theorem harmonOscillSol_def :
    harmonOscillSol = fun A₀ t ↦ A₀ * Real.cos (omegaShape * t) := by rfl
@[simp] theorem harmonOscillSol_apply (A₀ t : ℝ) :
    harmonOscillSol A₀ t = A₀ * Real.cos (omegaShape * t) := by rfl
theorem harmonOscillSol_zero (A₀ : ℝ) : harmonOscillSol A₀ 0 = A₀ := by simp
theorem hasDerivAt_harmonOscillSol (A₀ t : ℝ) :
    HasDerivAt (harmonOscillSol A₀) (-A₀ * omegaShape * Real.sin (omegaShape * t)) t := by
  rw [harmonOscillSol_def]
  exact (((Real.hasDerivAt_cos (omegaShape * t)).scomp t
    ((hasDerivAt_id t).const_mul omegaShape)).const_mul A₀).congr_deriv (by ring)
theorem deriv_harmonOscillSol (A₀ t : ℝ) :
    deriv (harmonOscillSol A₀) t = -A₀ * omegaShape * Real.sin (omegaShape * t) :=
  (hasDerivAt_harmonOscillSol A₀ t).deriv
theorem deriv_harmonOscillSol_zero (A₀ : ℝ) : deriv (harmonOscillSol A₀) 0 = 0 := by
  rw [deriv_harmonOscillSol]; simp
theorem hasDerivAt_deriv_harmonOscillSol (A₀ t : ℝ) :
    HasDerivAt (deriv (harmonOscillSol A₀)) (-omegaShape ^ 2 * harmonOscillSol A₀ t) t := by
  rw [funext (deriv_harmonOscillSol A₀)]
  exact (((Real.hasDerivAt_sin (omegaShape * t)).scomp t
    ((hasDerivAt_id t).const_mul omegaShape)).const_mul (-A₀ * omegaShape)).congr_deriv
    (by rw [harmonOscillSol_apply]; ring)
/-- `harmonOscillSol A₀` solves the linear harmonic shape-mode ODE `(3.3)`. -/
theorem secondDeriv_harmonOscillSol (A₀ t : ℝ) :
    deriv (deriv (harmonOscillSol A₀)) t + omegaShape ^ 2 * harmonOscillSol A₀ t = 0 := by
  rw [(hasDerivAt_deriv_harmonOscillSol A₀ t).deriv]; ring

private lemma secondDeriv_const_mul {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (c z : ℝ) :
    deriv (deriv (fun s ↦ c * f s)) z = c * deriv (deriv f) z := by
  rw [show deriv (fun s ↦ c * f s) = fun s ↦ c * deriv f s from
    funext fun s ↦ ((hf.differentiable (by decide) s).hasDerivAt.const_mul c).deriv]
  exact (((hf.iterate_deriv' 1 1).differentiable (by decide) z).hasDerivAt.const_mul c).deriv
private lemma secondDeriv_sub {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (z : ℝ) :
    deriv (deriv (fun s ↦ f s - g s)) z = deriv (deriv f) z - deriv (deriv g) z := by
  rw [show deriv (fun s ↦ f s - g s) = fun s ↦ deriv f s - deriv g s from funext fun s ↦
    ((hf.differentiable (by decide) s).hasDerivAt.sub
      (hg.differentiable (by decide) s).hasDerivAt).deriv]
  exact (((hf.iterate_deriv' 1 1).differentiable (by decide) z).hasDerivAt.sub
    ((hg.iterate_deriv' 1 1).differentiable (by decide) z).hasDerivAt).deriv

/-- Linear-order `ϕ^4` wave-operator reduction `(3.2)`: substituting
`ϕ(x, t) = ϕ_K(x) + ε c_s(t) η_s(x)` yields `η_s(x) (c_s''(t) + ω_s^2 c_s(t))` at `O(ε)`. -/
theorem hasDerivAt_phi4WaveOp_shape_linear {c_s : ℝ → ℝ} (hc : ContDiff ℝ 2 c_s) (x t : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ phi4WaveOp (fun y s ↦ kink y + ε * (c_s s * etaShape y)) x t)
      (etaShape x * (deriv (deriv c_s) t + omegaShape ^ 2 * c_s t)) 0 := by
  have hp := hasDerivAt_phi4WaveOp_kink_perturbation (η := fun y s ↦ c_s s * etaShape y) x t
    (contDiff_const.mul (contDiff_etaShape (n := 2))) (hc.mul contDiff_const)
  convert hp using 1
  rw [show (fun s : ℝ ↦ c_s s * etaShape x) = fun s ↦ etaShape x * c_s s from
      funext fun _ ↦ mul_comm _ _, secondDeriv_const_mul hc, ODE.schrodingerOp_smul,
    schrodingerOp_etaShape]; ring

/-- Since `η_s(1) ≠ 0`, vanishing of `(3.2)` for all `x ∈ ℝ` is equivalent to `(3.3)`. -/
theorem shape_linear_pde_iff_ode {c_s : ℝ → ℝ} (t : ℝ) :
    (∀ x : ℝ, etaShape x * (deriv (deriv c_s) t + omegaShape ^ 2 * c_s t) = 0) ↔
      deriv (deriv c_s) t + omegaShape ^ 2 * c_s t = 0 := by
  refine ⟨fun h ↦ (mul_eq_zero.mp (h 1)).resolve_left ?_, fun h x ↦ by rw [h, mul_zero]⟩
  rw [etaShape_apply]
  exact mul_ne_zero (mul_ne_zero (by positivity) (Real.sinh_pos_iff.mpr zero_lt_one).ne')
    (pow_ne_zero 2 (Real.sech_pos 1).ne')

/-- Homogeneous harmonic oscillator uniqueness with frequency `ω_s`: `d'' + ω_s^2 d = 0` and
`d(0) = d'(0) = 0` imply `d = 0`. -/
theorem eq_zero_of_shape_homog_ode {d : ℝ → ℝ} (hd : ContDiff ℝ 2 d)
    (hode : ∀ t : ℝ, deriv (deriv d) t + omegaShape ^ 2 * d t = 0)
    (h0 : d 0 = 0) (hd0 : deriv d 0 = 0) : d = 0 := by
  have hd1 (t : ℝ) : HasDerivAt d (deriv d t) t := (hd.differentiable (by decide) t).hasDerivAt
  have hd2 (t : ℝ) : HasDerivAt (deriv d) (deriv (deriv d) t) t :=
    ((hd.iterate_deriv' 1 1).differentiable (by decide) t).hasDerivAt
  let E : ℝ → ℝ := fun t ↦ deriv d t ^ 2 + omegaShape ^ 2 * d t ^ 2
  have hEd (t : ℝ) : HasDerivAt E 0 t := by
    refine (((hd2 t).pow 2).add (((hd1 t).pow 2).const_mul (omegaShape ^ 2))).congr_deriv ?_
    linear_combination 2 * deriv d t * hode t
  ext t
  have hEt := is_const_of_deriv_eq_zero (fun s ↦ (hEd s).differentiableAt)
    (fun s ↦ (hEd s).deriv) t 0
  have hE0 : E 0 = 0 := by dsimp only [E]; simp [h0, hd0]
  rw [hE0] at hEt; have hw : 0 < omegaShape ^ 2 := by rw [omegaShape_sq]; norm_num
  exact sq_eq_zero_iff.mp (show d t ^ 2 = 0 by nlinarith [sq_nonneg (deriv d t), sq_nonneg (d t)])

/-- Uniqueness for the linear harmonic shape-mode IVP `(3.3)`. -/
theorem eq_harmonOscillSol_of_ode {c_s : ℝ → ℝ} {A₀ : ℝ} (hc : ContDiff ℝ 2 c_s)
    (hode : ∀ t : ℝ, deriv (deriv c_s) t + omegaShape ^ 2 * c_s t = 0)
    (h0 : c_s 0 = A₀) (hd0 : deriv c_s 0 = 0) : c_s = harmonOscillSol A₀ := by
  have hch : ContDiff ℝ 2 (harmonOscillSol A₀) := by
    rw [harmonOscillSol_def]
    exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hdiff : (fun s ↦ c_s s - harmonOscillSol A₀ s) = 0 :=
    eq_zero_of_shape_homog_ode (hc.sub hch) (fun t ↦ by
      rw [secondDeriv_sub hc hch t]
      linear_combination hode t - secondDeriv_harmonOscillSol A₀ t) (by simp [h0]) (by
      have hsub : HasDerivAt (fun s ↦ c_s s - harmonOscillSol A₀ s)
          (deriv c_s 0 - deriv (harmonOscillSol A₀) 0) 0 :=
        (hc.differentiable (by decide) 0).hasDerivAt.sub
          (hch.differentiable (by decide) 0).hasDerivAt
      rw [hsub.deriv, hd0, deriv_harmonOscillSol_zero, sub_zero])
  ext t; exact sub_eq_zero.mp (congrFun hdiff t)

private lemma secondDeriv_quad_lin {f g h : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 2 h) (a b z : ℝ) :
    deriv (deriv (fun s ↦ f s + a * g s + b * h s)) z =
      deriv (deriv f) z + a * deriv (deriv g) z + b * deriv (deriv h) z := by
  rw [show deriv (fun s ↦ f s + a * g s + b * h s) =
      fun s ↦ deriv f s + a * deriv g s + b * deriv h s from funext fun s ↦
    (((hf.differentiable (by decide) s).hasDerivAt.add
      ((hg.differentiable (by decide) s).hasDerivAt.const_mul a)).add
      ((hh.differentiable (by decide) s).hasDerivAt.const_mul b)).deriv]
  exact (((hf.iterate_deriv' 1 1).differentiable (by decide) z).hasDerivAt.add
    (((hg.iterate_deriv' 1 1).differentiable (by decide) z).hasDerivAt.const_mul a) |>.add
    (((hh.iterate_deriv' 1 1).differentiable (by decide) z).hasDerivAt.const_mul b)).deriv

/-- Exact second-order wave-operator expansion `(3.4)` around
`ϕ_K(x) + ε c_s(t) η_s(x) + ε^2 η₂(x, t)` at `ε = 0`. -/
theorem hasDerivAt_second_order_perturbation {c_s : ℝ → ℝ} {η₂ : ℝ → ℝ → ℝ}
    (hc : ContDiff ℝ 2 c_s) (hη₂x : ∀ t, ContDiff ℝ 2 (fun y ↦ η₂ y t))
    (hη₂t : ∀ x, ContDiff ℝ 2 (fun s ↦ η₂ x s)) (x t : ℝ) :
    HasDerivAt
      (deriv (fun ε : ℝ ↦ phi4WaveOp (fun y s ↦ kink y + ε * (c_s s * etaShape y) +
        ε ^ 2 * η₂ y s) x t))
      (2 * (deriv (deriv (fun s ↦ η₂ x s)) t +
        ODE.schrodingerOp kinkLinearPotential (fun y ↦ η₂ y t) x +
        6 * c_s t ^ 2 * kink x * etaShape x ^ 2)) 0 := by
  have hk_sol := ((isPhi4Solution_iff _).mp isPhi4Solution_kink).2 x t
  simp only [phi4WaveOp_apply, show deriv (deriv (fun _ : ℝ ↦ kink x)) t = 0 by simp] at hk_sol
  have hkc : ContDiff ℝ 2 kink := by rw [kink_def]; exact Real.contDiff_tanh
  have hdt2 (ε : ℝ) :
      deriv (deriv (fun s ↦ kink x + ε * (c_s s * etaShape x) + ε ^ 2 * η₂ x s)) t =
      ε * (etaShape x * deriv (deriv c_s) t) + ε ^ 2 * deriv (deriv (fun s ↦ η₂ x s)) t := by
    rw [secondDeriv_quad_lin contDiff_const (hc.mul contDiff_const) (hη₂t x) ε (ε ^ 2) t,
      show (fun s ↦ c_s s * etaShape x) = fun s ↦ etaShape x * c_s s from
        funext fun _ ↦ mul_comm _ _, secondDeriv_const_mul hc]; simp
  have hdx2 (ε : ℝ) :
      deriv (deriv (fun y ↦ kink y + ε * (c_s t * etaShape y) + ε ^ 2 * η₂ y t)) x =
      deriv (deriv kink) x + ε * (c_s t * deriv (deriv etaShape) x) +
        ε ^ 2 * deriv (deriv (fun y ↦ η₂ y t)) x := by
    have hes : ContDiff ℝ 2 etaShape := contDiff_etaShape (n := 2)
    rw [secondDeriv_quad_lin hkc (contDiff_const.mul hes) (hη₂x t) ε (ε ^ 2) x,
      secondDeriv_const_mul hes]
  let a₁ := etaShape x * (deriv (deriv c_s) t + omegaShape ^ 2 * c_s t)
  let a₂ := deriv (deriv (fun s ↦ η₂ x s)) t +
    ODE.schrodingerOp kinkLinearPotential (fun y ↦ η₂ y t) x +
    6 * c_s t ^ 2 * kink x * etaShape x ^ 2
  let a₃ := 12 * kink x * (c_s t * etaShape x) * η₂ x t + 2 * (c_s t * etaShape x) ^ 3
  let a₄ := 6 * kink x * η₂ x t ^ 2 + 6 * (c_s t * etaShape x) ^ 2 * η₂ x t
  let a₅ := 6 * (c_s t * etaShape x) * η₂ x t ^ 2; let a₆ := 2 * η₂ x t ^ 3
  have hpoly : (fun ε : ℝ ↦ phi4WaveOp (fun y s ↦ kink y + ε * (c_s s * etaShape y) +
      ε ^ 2 * η₂ y s) x t) =
      fun ε ↦ ε * a₁ + ε ^ 2 * a₂ + ε ^ 3 * a₃ + ε ^ 4 * a₄ + ε ^ 5 * a₅ + ε ^ 6 * a₆ := by
    ext ε; rw [phi4WaveOp_apply, hdt2 ε, hdx2 ε]
    have hsch := schrodingerOp_etaShape x
    rw [ODE.schrodingerOp_apply, kinkLinearPotential_apply] at hsch
    dsimp only [a₁, a₂, a₃, a₄, a₅, a₆]; rw [ODE.schrodingerOp_apply, kinkLinearPotential_apply]
    linear_combination hk_sol + ε * c_s t * hsch
  have hd_poly (ε : ℝ) : HasDerivAt
      (fun r ↦ r * a₁ + r ^ 2 * a₂ + r ^ 3 * a₃ + r ^ 4 * a₄ + r ^ 5 * a₅ + r ^ 6 * a₆)
      (a₁ + 2 * ε * a₂ + 3 * ε ^ 2 * a₃ + 4 * ε ^ 3 * a₄ + 5 * ε ^ 4 * a₅ + 6 * ε ^ 5 * a₆) ε :=
    ((((((hasDerivAt_id ε |>.mul_const a₁).add ((hasDerivAt_pow 2 ε).mul_const a₂)).add
      ((hasDerivAt_pow 3 ε).mul_const a₃)).add ((hasDerivAt_pow 4 ε).mul_const a₄)).add
      ((hasDerivAt_pow 5 ε).mul_const a₅)).add ((hasDerivAt_pow 6 ε).mul_const a₆)).congr_deriv
      (by ring)
  rw [hpoly, funext fun ε ↦ (hd_poly ε).deriv]
  exact (((((((hasDerivAt_const (0 : ℝ) a₁).add
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const a₂)).add
    (((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).mul_const a₃)).add
    (((hasDerivAt_pow 3 (0 : ℝ)).const_mul 4).mul_const a₄)).add
    (((hasDerivAt_pow 4 (0 : ℝ)).const_mul 5).mul_const a₅)).add
    (((hasDerivAt_pow 5 (0 : ℝ)).const_mul 6).mul_const a₆)).congr_deriv (by ring))

private lemma kink_mul_etaShape_cube_eq : (fun x : ℝ ↦ kink x * etaShape x ^ 3) =
    fun x : ℝ ↦ (3 / 2 * Real.sqrt (3 / 2)) * (sech x ^ 3 - 2 * sech x ^ 5 + sech x ^ 7) := by
  ext x; rw [kink_apply, etaShape_eq_tanh_mul_sech]
  have ht2 : Real.tanh x ^ 2 = 1 - sech x ^ 2 := by linarith [Real.tanh_sq_add_sech_sq x]
  have hsq3 : Real.sqrt (3 / 2) ^ 3 = 3 / 2 * Real.sqrt (3 / 2) := by
    rw [pow_succ, Real.sq_sqrt (by norm_num)]
  calc Real.tanh x * (Real.sqrt (3 / 2) * Real.tanh x * sech x) ^ 3
      = Real.sqrt (3 / 2) ^ 3 * (Real.tanh x ^ 2) ^ 2 * sech x ^ 3 := by ring
    _ = _ := by rw [hsq3, ht2]; ring

/-- Exact cubic overlap integral `(4.2)`:
`∫ x, ϕ_K(x) η_s(x)^3 = 3 / 32 * √(3 / 2) * π`. -/
theorem integral_kink_mul_etaShape_cube :
    (∫ x : ℝ, kink x * etaShape x ^ 3) = 3 * Real.sqrt (3 / 2) * Real.pi / 32 := by
  rw [kink_mul_etaShape_cube_eq, integral_const_mul]
  have i3 := integrable_sech_pow (n := 3) (by decide)
  have i5 := (integrable_sech_pow (n := 5) (by decide)).const_mul (2 : ℝ)
  have i7 := integrable_sech_pow (n := 7) (by decide)
  rw [integral_add (f := fun x ↦ sech x ^ 3 - 2 * sech x ^ 5) (g := fun x ↦ sech x ^ 7)
      (i3.sub i5) i7,
    integral_sub (f := fun x ↦ sech x ^ 3) (g := fun x ↦ 2 * sech x ^ 5) i3 i5,
    integral_const_mul, integral_sech_cube, integral_sech_pow_five, integral_sech_pow_seven]; ring

/-- The anharmonic quadratic coefficient `6 ∫ x, ϕ_K(x) η_s(x)^3 = 9 π √6 / 32` in `(3.5)`. -/
theorem six_mul_integral_kink_mul_etaShape_cube :
    6 * (∫ x : ℝ, kink x * etaShape x ^ 3) = 9 * Real.pi * Real.sqrt 6 / 32 := by
  rw [integral_kink_mul_etaShape_cube, show Real.sqrt 6 = 2 * Real.sqrt (3 / 2) by
    calc Real.sqrt 6 = Real.sqrt (2 ^ 2 * (3 / 2)) := by norm_num
      _ = 2 * Real.sqrt (3 / 2) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
  ring

private lemma continuous_kinkLinearPotential : Continuous kinkLinearPotential := by
  simp_rw [kinkLinearPotential_def, kink_def]
  exact (continuous_const.mul (Real.continuous_tanh.pow 2)).sub continuous_const
private lemma norm_etaShape_le (x : ℝ) : ‖(etaShape x : ℂ)‖ ≤ Real.sqrt (3 / 2) * sech x := by
  rw [Complex.norm_real, Real.norm_eq_abs, etaShape_eq_tanh_mul_sech, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sech_pos x).le]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_tanh_le_one x)) (Real.sech_pos x).le
private lemma norm_etaRad_le_four (q x : ℝ) : ‖etaRad q x‖ ≤ 4 := by
  rw [etaRad_apply, norm_mul, norm_div, show Complex.I * (q : ℂ) * (x : ℂ) =
      ((q * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_of_le_mul₀ (Real.sqrt_nonneg _) (by norm_num) ?_
  have h1 : ‖((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) : ℂ)‖ ≤ q ^ 2 + 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;>
      nlinarith [sq_nonneg (Real.tanh x), abs_le.mp (Real.abs_tanh_le_one x), sq_nonneg q]
  have h2 : ‖3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)‖ ≤ 3 * |q| := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]; exact mul_le_of_le_one_right (by positivity) (Real.abs_tanh_le_one x)
  have hq : q ^ 2 + 4 + 3 * |q| ≤ 4 * (q ^ 2 + 2) := by
    nlinarith [sq_nonneg (|q| - 1 / 2), sq_abs q]
  have hsq : q ^ 2 + 2 ≤ Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg q])
  linarith [norm_sub_le ((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) : ℂ)
    (3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ))]
private lemma contDiff_etaRad_x (q : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (etaRad q) := by
  rw [etaRad_def]
  exact (((Complex.ofRealCLM.contDiff.comp (((contDiff_const.mul (Real.contDiff_tanh.pow 2)).sub
    contDiff_const).sub contDiff_const)).sub (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    Real.contDiff_tanh))).div_const _).mul (Complex.contDiff_exp.comp (contDiff_const.mul
    Complex.ofRealCLM.contDiff))
private lemma continuous_etaRad_q (x : ℝ) : Continuous (fun q : ℝ ↦ etaRad q x) := by
  simp_rw [etaRad_apply]
  have h1 : Continuous (fun q : ℝ ↦ ((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) : ℂ) -
      3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)) := by fun_prop
  have h2 : Continuous (fun q : ℝ ↦ (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)) := by fun_prop
  exact (h1.div h2 fun q ↦ by exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne').mul
    (by fun_prop)
private noncomputable def mulOmegaSqS (c : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun q : ℝ ↦ ((omegaRad q ^ 2 : ℝ) : ℂ)) c
private lemma mulOmegaSqS_apply (c : SchwartzMap ℝ ℂ) (q : ℝ) :
    mulOmegaSqS c q = ((omegaRad q ^ 2 : ℝ) : ℂ) * c q := by
  have htg : (fun q : ℝ ↦ ((omegaRad q ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by
    rw [show (fun q : ℝ ↦ ((omegaRad q ^ 2 : ℝ) : ℂ)) = fun q : ℝ ↦ (q : ℂ) ^ 2 + 4 from
      funext fun q ↦ by rw [omegaRad_sq]; push_cast; ring]
    exact (Complex.hasTemperateGrowth_ofReal.pow 2).add (Function.HasTemperateGrowth.const 4)
  exact SchwartzMap.smulLeftCLM_apply_apply htg c q
private lemma integrable_c_mul_etaRad (c : SchwartzMap ℝ ℂ) (x : ℝ) :
    Integrable (fun q : ℝ ↦ c q * etaRad q x) :=
  (c.integrable.norm.const_mul 4).mono'
    (c.continuous.mul (continuous_etaRad_q x)).aestronglyMeasurable
    (.of_forall fun q ↦ by
      rw [norm_mul, mul_comm 4]
      exact mul_le_mul_of_nonneg_left (norm_etaRad_le_four q x) (norm_nonneg _))

/-- Sturm–Liouville self-adjointness of `kinkLinearOpC` against the exponentially decaying shape
mode `η_s`: `(L_K η, η_s) = ω_s^2 (η, η_s)`. -/
theorem integral_kinkLinearOpC_mul_etaShape {η : ℝ → ℂ} (hη : ContDiff ℝ 2 η)
    {C₀ C₁ : ℝ} (h0 : ∀ x : ℝ, ‖η x‖ ≤ C₀) (h1 : ∀ x : ℝ, ‖deriv η x‖ ≤ C₁)
    (hi2 : Integrable (fun x : ℝ ↦ deriv (deriv η) x * (etaShape x : ℂ))) :
    (∫ x : ℝ, kinkLinearOpC η x * (etaShape x : ℂ)) =
      ((omegaShape ^ 2 : ℝ) : ℂ) * ∫ x : ℝ, η x * (etaShape x : ℂ) := by
  have hesd (x : ℝ) : HasDerivAt (fun y ↦ (etaShape y : ℂ))
      (((Real.sqrt (3 / 2) * (sech x ^ 3 - Real.tanh x ^ 2 * sech x) : ℝ) : ℂ)) x := by
    have hreal : HasDerivAt etaShape
        (Real.sqrt (3 / 2) * (sech x ^ 3 - Real.tanh x ^ 2 * sech x)) x := by
      rw [show etaShape = fun y ↦ Real.sqrt (3 / 2) * (Real.tanh y * sech y) by
        ext y; rw [etaShape_eq_tanh_mul_sech]; ring]
      convert (((Real.hasDerivAt_tanh_sech_sq x).mul (Real.hasDerivAt_sech x)).const_mul
          (Real.sqrt (3 / 2))) using 1; ring
    exact hreal.ofReal_comp
  have hes'_bd (x : ℝ) : ‖deriv (fun y ↦ (etaShape y : ℂ)) x‖ ≤ 2 * Real.sqrt (3 / 2) * sech x := by
    rw [(hesd x).deriv, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hbd : |sech x ^ 3 - Real.tanh x ^ 2 * sech x| ≤ 2 * sech x := (abs_sub _ _).trans <| by
      rw [abs_of_nonneg (pow_nonneg (Real.sech_pos x).le 3),
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.sech_pos x).le)]
      have h3 : sech x ^ 3 ≤ sech x := by
        nlinarith [(Real.sech_pos x).le, Real.sech_le_one x, sq_nonneg (sech x)]
      have ht2 : Real.tanh x ^ 2 ≤ 1 := by
        linarith [Real.one_sub_tanh_sq_eq_sech_sq x, sq_nonneg (sech x)]
      linarith [mul_le_mul_of_nonneg_right ht2 (Real.sech_pos x).le]
    linarith [mul_le_mul_of_nonneg_left hbd (Real.sqrt_nonneg (3 / 2))]
  have hsech : Integrable sech := by
    rw [show sech = fun x ↦ (Real.cosh x)⁻¹ from funext Real.sech_def]
    simpa using Real.integrable_abs_pow_mul_inv_cosh_pow 0 le_rfl
  have hes_c : Continuous (fun x : ℝ ↦ (etaShape x : ℂ)) :=
    Complex.continuous_ofReal.comp (contDiff_etaShape (n := 0)).continuous
  have hi_pot : Integrable (fun x : ℝ ↦ (kinkLinearPotential x : ℂ) * η x * (etaShape x : ℂ)) :=
    (hsech.const_mul (6 * max C₀ 0 * Real.sqrt (3 / 2))).mono'
      (((Complex.continuous_ofReal.comp continuous_kinkLinearPotential).mul hη.continuous).mul
        hes_c).aestronglyMeasurable (.of_forall fun x ↦ by
        have hk : |kinkLinearPotential x| ≤ 6 := by
          rw [kinkLinearPotential_apply, kink_apply, abs_le]
          have h1' : Real.tanh x ^ 2 ≤ 1 := by
            nlinarith [Real.tanh_sq_add_sech_sq x, sq_nonneg (sech x)]
          constructor <;> nlinarith [sq_nonneg (Real.tanh x)]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1' := mul_le_mul hk ((h0 x).trans (le_max_left C₀ 0)) (norm_nonneg _) (by norm_num)
        exact (mul_le_mul h1' (norm_etaShape_le x) (norm_nonneg _)
          (mul_nonneg (by norm_num) (le_max_right C₀ 0))).trans_eq (by ring))
  have hi_rhs : Integrable (fun x : ℝ ↦ ((omegaShape ^ 2 : ℝ) : ℂ) * (η x * (etaShape x : ℂ))) :=
    (hsech.const_mul (3 * max C₀ 0 * Real.sqrt (3 / 2))).mono'
      (continuous_const.mul (hη.continuous.mul hes_c)).aestronglyMeasurable (.of_forall fun x ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), omegaShape_sq]
        have h1' := mul_le_mul ((h0 x).trans (le_max_left C₀ 0)) (norm_etaShape_le x)
          (norm_nonneg _) (le_max_right C₀ 0)
        exact (mul_le_mul_of_nonneg_left h1' (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by ring))
  have hi_L : Integrable (fun x : ℝ ↦ kinkLinearOpC η x * (etaShape x : ℂ)) :=
    (hi2.neg.add hi_pot).congr (.of_forall fun x ↦ by simp [kinkLinearOpC_apply, add_mul])
  let W (x : ℝ) : ℂ := -deriv η x * (etaShape x : ℂ) + η x * deriv (fun y ↦ (etaShape y : ℂ)) x
  have hW_d (x : ℝ) : HasDerivAt W (kinkLinearOpC η x * (etaShape x : ℂ) -
      ((omegaShape ^ 2 : ℝ) : ℂ) * (η x * (etaShape x : ℂ))) x := by
    have hdη : HasDerivAt η (deriv η x) x := (hη.differentiable (by decide) x).hasDerivAt
    have hd2η : HasDerivAt (deriv η) (deriv (deriv η) x) x :=
      ((hη.iterate_deriv' 1 1).differentiable (by decide) x).hasDerivAt
    have hesc : HasDerivAt (fun y ↦ (etaShape y : ℂ)) (deriv (fun y ↦ (etaShape y : ℂ)) x) x :=
      (hesd x).congr_deriv (hesd x).deriv.symm
    have hcd2 : ContDiff ℝ 2 (fun y ↦ (etaShape y : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_etaShape (n := 2))
    have hes2 : HasDerivAt (deriv (fun y ↦ (etaShape y : ℂ)))
        (deriv (deriv (fun y ↦ (etaShape y : ℂ))) x) x :=
      ((hcd2.iterate_deriv' 1 1).differentiable (by decide) x).hasDerivAt
    have heig := congrArg (Complex.ofReal : ℝ → ℂ) (schrodingerOp_etaShape x)
    rw [← kinkLinearOpC_ofReal (contDiff_etaShape (n := 2)) x, kinkLinearOpC_apply,
      Complex.ofReal_mul] at heig
    convert ((hd2η.neg.mul hesc).add (hdη.mul hes2)) using 1
    simp only [Pi.neg_apply]; rw [kinkLinearOpC_apply]; linear_combination η x * heig
  have hW_bd (x : ℝ) : ‖W x‖ ≤ (max C₁ 0 * Real.sqrt (3 / 2) +
      2 * max C₀ 0 * Real.sqrt (3 / 2)) * sech x := by
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_neg, norm_mul]
    have hA := mul_le_mul ((h1 x).trans (le_max_left C₁ 0)) (norm_etaShape_le x)
      (norm_nonneg _) (le_max_right C₁ 0)
    have hB := mul_le_mul ((h0 x).trans (le_max_left C₀ 0)) (hes'_bd x)
      (norm_nonneg _) (le_max_right C₀ 0)
    linarith
  have htot := integral_of_hasDerivAt_of_tendsto hW_d (hi_L.sub hi_rhs)
    (squeeze_zero_norm hW_bd (by simpa using Real.tendsto_sech_atBot.const_mul _))
    (squeeze_zero_norm hW_bd (by simpa using Real.tendsto_sech_atTop.const_mul _))
  rw [integral_sub hi_L hi_rhs, sub_self, integral_const_mul] at htot
  exact eq_of_sub_eq_zero htot

/-- Vanishing projection `(L_K η₂, η_s) = 0` for any Schwartz radiation packet `η₂`. -/
theorem integral_kinkLinearOpC_radiationField_mul_etaShape (c : SchwartzMap ℝ ℂ) :
    (∫ x : ℝ, kinkLinearOpC (radiationField (c : ℝ → ℂ)) x * (etaShape x : ℂ)) = 0 := by
  simp_rw [kinkLinearOpC_radiationField, ← mulOmegaSqS_apply c]
  exact integral_radiationField_mul_etaShape (mulOmegaSqS c)

private lemma hasDerivAt_radiationField_time
    {c c_dot : ℝ → SchwartzMap ℝ ℂ} {t δ : ℝ}
    (hc : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ, HasDerivAt (fun r ↦ c r q) (c_dot s q) s)
    {B : ℝ → ℝ} (hB : Integrable B) (hb : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ, ‖c_dot s q‖ ≤ B q)
    (x : ℝ) : ∀ s ∈ Metric.ball t δ,
      HasDerivAt (fun r ↦ radiationField (c r) x) (radiationField (c_dot s) x) s := by
  intro s hs
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r q ↦ c r q * etaRad q x) (F' := fun r q ↦ c_dot r q * etaRad q x)
    (bound := fun q ↦ 4 * B q) (Metric.isOpen_ball.mem_nhds hs)
    (.of_forall fun r ↦ ((c r).continuous.mul (continuous_etaRad_q x)).aestronglyMeasurable)
    (integrable_c_mul_etaRad (c s) x)
    ((c_dot s).continuous.mul (continuous_etaRad_q x)).aestronglyMeasurable
    (.of_forall fun q r hr ↦ by
      rw [norm_mul, mul_comm 4]
      exact mul_le_mul (hb r hr q) (norm_etaRad_le_four q x) (norm_nonneg _)
        ((norm_nonneg _).trans (hb r hr q)))
    (hB.const_mul 4) (.of_forall fun q r hr ↦ (hc r hr q).mul_const (etaRad q x))
  rw [show (fun r ↦ radiationField (c r) x) = fun r ↦ ∫ q : ℝ, c r q * etaRad q x from
    funext fun r ↦ radiationField_apply _ _, radiationField_apply]
  exact h.2
private lemma hasDerivAt_deriv_radiationField_time
    {c_rad c_rad_dot c_rad_ddot : ℝ → SchwartzMap ℝ ℂ} {t δ : ℝ} (hδ : 0 < δ)
    (hc₁ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ, HasDerivAt (fun r ↦ c_rad r q) (c_rad_dot s q) s)
    (hc₂ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ, HasDerivAt (fun r ↦ c_rad_dot r q) (c_rad_ddot s q) s)
    {B₁ B₂ : ℝ → ℝ} (hB₁ : Integrable B₁) (hB₂ : Integrable B₂)
    (hb₁ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ, ‖c_rad_dot s q‖ ≤ B₁ q)
    (hb₂ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ, ‖c_rad_ddot s q‖ ≤ B₂ q) (x : ℝ) :
    HasDerivAt (deriv (fun r ↦ radiationField (c_rad r) x))
      (radiationField (c_rad_ddot t) x) t := by
  have hd1 := hasDerivAt_radiationField_time hc₁ hB₁ hb₁ x
  refine (hasDerivAt_radiationField_time hc₂ hB₂ hb₂ x t
    (Metric.mem_ball_self hδ)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with s hs
  exact (hd1 s hs).deriv

/-- Exact PDE-to-spectral reduction of `∂_t^2 η₂ + L_K η₂` for a time-dependent Schwartz
radiation packet `η₂(x, t) = ∫ dq c_q(t) η_q(x)`. -/
theorem secondDeriv_radiationField_time_add_kinkLinearOpC
    {c_rad c_rad_dot c_rad_ddot : ℝ → SchwartzMap ℝ ℂ} {t δ : ℝ} (hδ : 0 < δ)
    (hc₁ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ,
      HasDerivAt (fun r ↦ c_rad r q) (c_rad_dot s q) s)
    (hc₂ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ,
      HasDerivAt (fun r ↦ c_rad_dot r q) (c_rad_ddot s q) s)
    {B₁ B₂ : ℝ → ℝ} (hB₁ : Integrable B₁) (hB₂ : Integrable B₂)
    (hb₁ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ, ‖c_rad_dot s q‖ ≤ B₁ q)
    (hb₂ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ, ‖c_rad_ddot s q‖ ≤ B₂ q) (x : ℝ) :
    deriv (deriv (fun s ↦ radiationField (c_rad s) x)) t +
      kinkLinearOpC (radiationField (c_rad t)) x =
      radiationField (fun q ↦ c_rad_ddot t q + ((omegaRad q ^ 2 : ℝ) : ℂ) * c_rad t q) x := by
  rw [(hasDerivAt_deriv_radiationField_time hδ hc₁ hc₂ hB₁ hB₂ hb₁ hb₂ x).deriv,
    kinkLinearOpC_radiationField, radiationField_apply, radiationField_apply, radiationField_apply]
  have hi2 : Integrable (fun q : ℝ ↦ ((omegaRad q ^ 2 : ℝ) : ℂ) * c_rad t q * etaRad q x) :=
    (integrable_c_mul_etaRad (mulOmegaSqS (c_rad t)) x).congr
      (.of_forall fun q ↦ by dsimp only; rw [mulOmegaSqS_apply])
  rw [← integral_add (integrable_c_mul_etaRad (c_rad_ddot t) x) hi2]
  exact integral_congr_ae (.of_forall fun q ↦ by dsimp only; ring)

private lemma secondDeriv_radiationField_re_time_add_schrodingerOp
    {c_rad c_rad_dot c_rad_ddot : ℝ → SchwartzMap ℝ ℂ} {t δ : ℝ} (hδ : 0 < δ)
    (hsymm : ∀ s q : ℝ, c_rad s (-q) = starRingEnd ℂ (c_rad s q))
    (hc₁ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ,
      HasDerivAt (fun r ↦ c_rad r q) (c_rad_dot s q) s)
    (hc₂ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ,
      HasDerivAt (fun r ↦ c_rad_dot r q) (c_rad_ddot s q) s)
    {B₁ B₂ : ℝ → ℝ} (hB₁ : Integrable B₁) (hB₂ : Integrable B₂)
    (hb₁ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ, ‖c_rad_dot s q‖ ≤ B₁ q)
    (hb₂ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ, ‖c_rad_ddot s q‖ ≤ B₂ q) (x : ℝ) :
    ((deriv (deriv (fun s ↦ (radiationField (c_rad s) x).re)) t +
        ODE.schrodingerOp kinkLinearPotential
          (fun y ↦ (radiationField (c_rad t) y).re) x : ℝ) : ℂ) =
      radiationField (fun q ↦ c_rad_ddot t q + ((omegaRad q ^ 2 : ℝ) : ℂ) * c_rad t q) x := by
  have hd1 := hasDerivAt_radiationField_time hc₁ hB₁ hb₁ x
  have hd2 := hasDerivAt_deriv_radiationField_time hδ hc₁ hc₂ hB₁ hB₂ hb₁ hb₂ x
  have hre_d : deriv (deriv (fun s ↦ (radiationField (c_rad s) x).re)) t =
      (radiationField (c_rad_ddot t) x).re := by
    refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd2).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with s hs
    have hds := hd1 s hs
    have hds' : HasDerivAt (fun r ↦ radiationField (c_rad r) x)
        (deriv (fun r ↦ radiationField (c_rad r) x) s) s := by rwa [hds.deriv]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hds').deriv
  have him0 : (radiationField (c_rad_ddot t) x).im = 0 := by
    have hev : (fun s ↦ (deriv (fun r ↦ radiationField (c_rad r) x) s).im) =ᶠ[𝓝 t]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with s hs
      have hds := hd1 s hs
      have hds' : HasDerivAt (fun r ↦ radiationField (c_rad r) x)
          (deriv (fun r ↦ radiationField (c_rad r) x) s) s := by rwa [hds.deriv]
      have h1 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hds').deriv
      change Complex.imCLM (deriv (fun r ↦ radiationField (c_rad r) x) s) = 0
      rw [← h1]; change deriv (fun r ↦ (radiationField (c_rad r) x).im) s = 0
      rw [show (fun r ↦ (radiationField (c_rad r) x).im) = 0 from
        funext fun r ↦ radiationField_im_eq_zero (hsymm r) x]; simp
    have h2 := ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd2).congr_of_eventuallyEq
      (hev.symm.trans (.of_forall fun _ ↦ rfl))).deriv
    simpa using h2.symm
  have hd_t : ((deriv (deriv (fun s ↦ (radiationField (c_rad s) x).re)) t : ℝ) : ℂ) =
      radiationField (c_rad_ddot t) x := by
    rw [hre_d]; exact Complex.ext rfl (by rw [Complex.ofReal_im, him0])
  have hre_cd : ContDiff ℝ 2 (fun y ↦ (radiationField (c_rad t) y).re) :=
    Complex.reCLM.contDiff.comp (contDiff_radiationField (c_rad t))
  have hre_x : ((ODE.schrodingerOp kinkLinearPotential
        (fun y ↦ (radiationField (c_rad t) y).re) x : ℝ) : ℂ) =
      kinkLinearOpC (radiationField (c_rad t)) x := by
    rw [← kinkLinearOpC_ofReal hre_cd x, show (fun y : ℝ ↦ ((radiationField (c_rad t) y).re : ℂ)) =
      radiationField (c_rad t) from funext fun y ↦ (radiationField_eq_re (hsymm t) y).symm]
  rw [Complex.ofReal_add, hd_t, hre_x, ← (hasDerivAt_deriv_radiationField_time hδ hc₁ hc₂ hB₁ hB₂
    hb₁ hb₂ x).deriv]
  exact secondDeriv_radiationField_time_add_kinkLinearOpC hδ hc₁ hc₂ hB₁ hB₂ hb₁ hb₂ x

/-- Formal projection of the second-order equation `(3.4)` onto the
shape mode `η_s(x)`, proving vanishing of the `η₂` radiation projection and deriving the
anharmonic shape-mode ODE `(3.5)`:
`c_s''(t) + ω_s^2 c_s(t) + (9 π √6 / 32) c_s(t)^2 = 0`. -/
theorem anharmonic_shape_ode_of_second_order
    {c_s : ℝ → ℝ} {c_rad c_rad_dot c_rad_ddot : ℝ → SchwartzMap ℝ ℂ} {t δ : ℝ} (hδ : 0 < δ)
    (hsymm : ∀ s q : ℝ, c_rad s (-q) = starRingEnd ℂ (c_rad s q))
    (hc₁ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ,
      HasDerivAt (fun r ↦ c_rad r q) (c_rad_dot s q) s)
    (hc₂ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ,
      HasDerivAt (fun r ↦ c_rad_dot r q) (c_rad_ddot s q) s)
    {B₁ B₂ : ℝ → ℝ} (hB₁ : Integrable B₁) (hB₂ : Integrable B₂)
    (hb₁ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ, ‖c_rad_dot s q‖ ≤ B₁ q)
    (hb₂ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ, ‖c_rad_ddot s q‖ ≤ B₂ q) :
    let η₂ : ℝ → ℝ → ℝ := fun y s ↦ (radiationField (c_rad s) y).re
    (∫ x : ℝ, (deriv (deriv (fun s ↦ η₂ x s)) t +
        ODE.schrodingerOp kinkLinearPotential (fun y ↦ η₂ y t) x) * etaShape x) = 0 ∧
      ((∀ x : ℝ, (deriv (deriv c_s) t + omegaShape ^ 2 * c_s t) * etaShape x +
          (deriv (deriv (fun s ↦ η₂ x s)) t +
            ODE.schrodingerOp kinkLinearPotential (fun y ↦ η₂ y t) x) +
          6 * c_s t ^ 2 * kink x * etaShape x ^ 2 = 0) →
        deriv (deriv c_s) t + omegaShape ^ 2 * c_s t +
          9 * Real.pi * Real.sqrt 6 / 32 * c_s t ^ 2 = 0) := by
  intro η₂; let u : SchwartzMap ℝ ℂ := c_rad_ddot t + mulOmegaSqS (c_rad t)
  have hu_eq (x : ℝ) : ((deriv (deriv (fun s ↦ η₂ x s)) t +
        ODE.schrodingerOp kinkLinearPotential (fun y ↦ η₂ y t) x : ℝ) : ℂ) =
      radiationField (u : ℝ → ℂ) x := by
    rw [secondDeriv_radiationField_re_time_add_schrodingerOp hδ hsymm hc₁ hc₂ hB₁ hB₂ hb₁ hb₂ x]
    exact congrArg (fun f ↦ radiationField f x) (funext fun q ↦ by simp [u, mulOmegaSqS_apply])
  have hη₂_int : Integrable (fun x : ℝ ↦ (deriv (deriv (fun s ↦ η₂ x s)) t +
        ODE.schrodingerOp kinkLinearPotential (fun y ↦ η₂ y t) x) * etaShape x) := by
    have hiC : Integrable (fun x : ℝ ↦ radiationField (u : ℝ → ℂ) x * (etaShape x : ℂ)) :=
      ((integrable_radiationField_schwartz u).norm.const_mul (Real.sqrt (3 / 2))).mono'
        (((integrable_radiationField_schwartz u).aestronglyMeasurable).mul
          (Complex.continuous_ofReal.comp
            (contDiff_etaShape (n := 0)).continuous).aestronglyMeasurable)
        (.of_forall fun x ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm (Real.sqrt (3 / 2))]
          have hns : |etaShape x| ≤ Real.sqrt (3 / 2) := by
            rw [← Real.norm_eq_abs, ← Complex.norm_real]
            exact (norm_etaShape_le x).trans
              (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sech_le_one x))
          exact mul_le_mul_of_nonneg_left hns (norm_nonneg _))
    exact (Complex.reCLM.integrable_comp hiC).congr (.of_forall fun x ↦ by
      change (radiationField (u : ℝ → ℂ) x * (etaShape x : ℂ)).re = _
      rw [← hu_eq x, ← Complex.ofReal_mul, Complex.ofReal_re])
  have hη₂_orth : (∫ x : ℝ, (deriv (deriv (fun s ↦ η₂ x s)) t +
        ODE.schrodingerOp kinkLinearPotential (fun y ↦ η₂ y t) x) * etaShape x) = 0 := by
    apply Complex.ofReal_injective
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hη₂_int,
      Complex.ofReal_zero]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]
    simp_rw [hu_eq]; exact integral_radiationField_mul_etaShape u
  refine ⟨hη₂_orth, fun hpde ↦ ?_⟩
  have h1 := integrable_etaShape_sq.const_mul (deriv (deriv c_s) t + omegaShape ^ 2 * c_s t)
  have h3 : Integrable (fun x : ℝ ↦ (6 * c_s t ^ 2) * (kink x * etaShape x ^ 3)) :=
    (kink_mul_etaShape_cube_eq ▸ (((integrable_sech_pow (n := 3) (by decide)).sub
      ((integrable_sech_pow (n := 5) (by decide)).const_mul 2)).add
      (integrable_sech_pow (n := 7) (by decide))).const_mul _).const_mul _
  have hsum_zero : (∫ x : ℝ, (deriv (deriv c_s) t + omegaShape ^ 2 * c_s t) * etaShape x ^ 2 +
      (deriv (deriv (fun s ↦ η₂ x s)) t +
        ODE.schrodingerOp kinkLinearPotential (fun y ↦ η₂ y t) x) * etaShape x +
      (6 * c_s t ^ 2) * (kink x * etaShape x ^ 3)) = 0 := by
    rw [show (fun x : ℝ ↦ (deriv (deriv c_s) t + omegaShape ^ 2 * c_s t) * etaShape x ^ 2 +
          (deriv (deriv (fun s ↦ η₂ x s)) t +
            ODE.schrodingerOp kinkLinearPotential (fun y ↦ η₂ y t) x) * etaShape x +
          (6 * c_s t ^ 2) * (kink x * etaShape x ^ 3)) = fun _ ↦ (0 : ℝ) from funext fun x ↦ by
        have hx := hpde x; linear_combination hx * etaShape x, integral_zero]
  rw [integral_add (f := fun x ↦ (deriv (deriv c_s) t + omegaShape ^ 2 * c_s t) * etaShape x ^ 2 +
      (deriv (deriv (fun s ↦ η₂ x s)) t +
        ODE.schrodingerOp kinkLinearPotential (fun y ↦ η₂ y t) x) * etaShape x)
      (g := fun x ↦ (6 * c_s t ^ 2) * (kink x * etaShape x ^ 3)) (h1.add hη₂_int) h3,
    integral_add (f := fun x ↦ (deriv (deriv c_s) t + omegaShape ^ 2 * c_s t) * etaShape x ^ 2)
      (g := fun x ↦ (deriv (deriv (fun s ↦ η₂ x s)) t +
        ODE.schrodingerOp kinkLinearPotential (fun y ↦ η₂ y t) x) * etaShape x) h1 hη₂_int,
    integral_const_mul, integral_etaShape_sq, hη₂_orth, integral_const_mul] at hsum_zero
  linear_combination hsum_zero - c_s t ^ 2 * six_mul_integral_kink_mul_etaShape_cube

/-! ## Section 3: Overlap `F(q)` `(3.7)`, Forced Radiation `(3.6), (3.8)–(3.11)`, Decay `(3.12)` -/

/-- The shape-to-radiation mode overlap integral `F(q) = ∫ x, η_q^*(x) ϕ_K(x) η_s^2(x)` from
`(3.7)`. -/
noncomputable def shapeSourceOverlap (q : ℝ) : ℂ :=
  ∫ x : ℝ, starRingEnd ℂ (etaRad q x) * (kink x : ℂ) * (etaShape x : ℂ) ^ 2
theorem shapeSourceOverlap_def : shapeSourceOverlap = fun q ↦
    ∫ x : ℝ, starRingEnd ℂ (etaRad q x) * (kink x : ℂ) * (etaShape x : ℂ) ^ 2 := by rfl
@[simp] theorem shapeSourceOverlap_apply (q : ℝ) : shapeSourceOverlap q =
    ∫ x : ℝ, starRingEnd ℂ (etaRad q x) * (kink x : ℂ) * (etaShape x : ℂ) ^ 2 := by rfl

/-- Formal projection of the second-order equation `(3.4)` onto the
continuum mode `η_q^*(x)`, deriving `(3.6)` and `(3.8)`: `c_q''(t) + ω_q^2 c_q(t) + (3 / π)
c_s(t)^2 F(q) = 0`. -/
theorem rad_mode_forced_ode_of_second_order
    {c_s : ℝ → ℝ} {c_rad c_rad_dot c_rad_ddot : ℝ → SchwartzMap ℝ ℂ} {t δ : ℝ} (hδ : 0 < δ)
    (hc₁ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ,
      HasDerivAt (fun r ↦ c_rad r q) (c_rad_dot s q) s)
    (hc₂ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ,
      HasDerivAt (fun r ↦ c_rad_dot r q) (c_rad_ddot s q) s)
    {B₁ B₂ : ℝ → ℝ} (hB₁ : Integrable B₁) (hB₂ : Integrable B₂)
    (hb₁ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ, ‖c_rad_dot s q‖ ≤ B₁ q)
    (hb₂ : ∀ s ∈ Metric.ball t δ, ∀ q : ℝ, ‖c_rad_ddot s q‖ ≤ B₂ q)
    (hpde : ∀ x : ℝ,
      ((deriv (deriv c_s) t + omegaShape ^ 2 * c_s t : ℝ) : ℂ) * (etaShape x : ℂ) +
        (deriv (deriv (fun s ↦ radiationField (c_rad s) x)) t +
          kinkLinearOpC (radiationField (c_rad t)) x) +
        6 * (c_s t : ℂ) ^ 2 * (kink x : ℂ) * (etaShape x : ℂ) ^ 2 = 0) (q : ℝ) :
    (c_rad_ddot t q + ((omegaRad q ^ 2 : ℝ) : ℂ) * c_rad t q +
      (3 / (Real.pi : ℂ)) * (c_s t : ℂ) ^ 2 *
        ∫ x : ℝ, starRingEnd ℂ (etaRad q x) * (kink x : ℂ) * (etaShape x : ℂ) ^ 2 = 0) ∧
    (c_rad_ddot t q + ((omegaRad q ^ 2 : ℝ) : ℂ) * c_rad t q +
      (3 / (Real.pi : ℂ)) * (c_s t : ℂ) ^ 2 * shapeSourceOverlap q = 0) := by
  let u : SchwartzMap ℝ ℂ := c_rad_ddot t + mulOmegaSqS (c_rad t)
  have hu_eq (x : ℝ) : deriv (deriv (fun s ↦ radiationField (c_rad s) x)) t +
      kinkLinearOpC (radiationField (c_rad t)) x = radiationField (u : ℝ → ℂ) x := by
    rw [secondDeriv_radiationField_time_add_kinkLinearOpC hδ hc₁ hc₂ hB₁ hB₂ hb₁ hb₂ x]
    exact congrArg (fun f ↦ radiationField f x) (funext fun r ↦ by simp [u, mulOmegaSqS_apply])
  have hc_rad : Continuous (fun x : ℝ ↦ starRingEnd ℂ (etaRad q x)) :=
    Complex.continuous_conj.comp (contDiff_etaRad_x q (n := 0)).continuous
  have hi1 : Integrable (fun x : ℝ ↦ ((deriv (deriv c_s) t + omegaShape ^ 2 * c_s t : ℝ) : ℂ) *
      ((etaShape x : ℂ) * starRingEnd ℂ (etaRad q x))) :=
    ((integrable_etaShape_mul_etaRad (-q)).const_mul _).congr
      (.of_forall fun x ↦ by dsimp only; rw [etaRad_neg_eq_conj])
  have hi2 : Integrable (fun x : ℝ ↦ radiationField (u : ℝ → ℂ) x * starRingEnd ℂ (etaRad q x)) :=
    ((integrable_radiationField_schwartz u).norm.const_mul 4).mono'
      ((integrable_radiationField_schwartz u).aestronglyMeasurable.mul hc_rad.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [norm_mul, RCLike.norm_conj, mul_comm 4]
        exact mul_le_mul_of_nonneg_left (norm_etaRad_le_four q x) (norm_nonneg _))
  have hm3 : AEStronglyMeasurable
      (fun x : ℝ ↦ starRingEnd ℂ (etaRad q x) * (kink x : ℂ) * (etaShape x : ℂ) ^ 2) volume :=
    ((hc_rad.mul (Complex.continuous_ofReal.comp
      (by rw [kink_def]; exact Real.continuous_tanh))).mul
      ((Complex.continuous_ofReal.comp
        (contDiff_etaShape (n := 0)).continuous).pow 2)).aestronglyMeasurable
  have hi3 : Integrable (fun x : ℝ ↦ (6 * (c_s t : ℂ) ^ 2) *
      (starRingEnd ℂ (etaRad q x) * (kink x : ℂ) * (etaShape x : ℂ) ^ 2)) := by
    refine (((integrable_sech_pow (n := 2) (by decide)).const_mul 6).mono'
      hm3 (.of_forall fun x ↦ ?_)).const_mul _
    change ‖starRingEnd ℂ (etaRad q x) * (kink x : ℂ) * (etaShape x : ℂ) ^ 2‖ ≤ 6 * sech x ^ 2
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, kink_apply]
    have hsq : etaShape x ^ 2 ≤ 3 / 2 * sech x ^ 2 := by
      rw [etaShape_eq_tanh_mul_sech, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      have ht2 : Real.tanh x ^ 2 ≤ 1 := by
        nlinarith [Real.tanh_sq_add_sech_sq x, sq_nonneg (sech x)]
      nlinarith [sq_nonneg (sech x)]
    have h1 : |etaShape x| ^ 2 ≤ 3 / 2 * sech x ^ 2 := by rwa [sq_abs]
    linarith [mul_le_mul (mul_le_mul (norm_etaRad_le_four q x) (Real.abs_tanh_le_one x)
      (abs_nonneg _) (by norm_num)) h1 (by positivity) (by norm_num)]
  have hsum_zero : (∫ x : ℝ, ((deriv (deriv c_s) t + omegaShape ^ 2 * c_s t : ℝ) : ℂ) *
      ((etaShape x : ℂ) * starRingEnd ℂ (etaRad q x)) +
      radiationField (u : ℝ → ℂ) x * starRingEnd ℂ (etaRad q x) +
      (6 * (c_s t : ℂ) ^ 2) *
        (starRingEnd ℂ (etaRad q x) * (kink x : ℂ) * (etaShape x : ℂ) ^ 2)) = 0 := by
    rw [show (fun x : ℝ ↦ ((deriv (deriv c_s) t + omegaShape ^ 2 * c_s t : ℝ) : ℂ) *
          ((etaShape x : ℂ) * starRingEnd ℂ (etaRad q x)) +
          radiationField (u : ℝ → ℂ) x * starRingEnd ℂ (etaRad q x) +
          (6 * (c_s t : ℂ) ^ 2) *
            (starRingEnd ℂ (etaRad q x) * (kink x : ℂ) * (etaShape x : ℂ) ^ 2)) =
        fun _ ↦ (0 : ℂ) from funext fun x ↦ by
      have hx := hpde x; rw [hu_eq x] at hx; linear_combination hx * starRingEnd ℂ (etaRad q x),
      integral_zero]
  rw [integral_add (f := fun x ↦ ((deriv (deriv c_s) t + omegaShape ^ 2 * c_s t : ℝ) : ℂ) *
      ((etaShape x : ℂ) * starRingEnd ℂ (etaRad q x)) +
      radiationField (u : ℝ → ℂ) x * starRingEnd ℂ (etaRad q x))
      (g := fun x ↦ (6 * (c_s t : ℂ) ^ 2) *
        (starRingEnd ℂ (etaRad q x) * (kink x : ℂ) * (etaShape x : ℂ) ^ 2)) (hi1.add hi2) hi3,
    integral_add (f := fun x ↦ ((deriv (deriv c_s) t + omegaShape ^ 2 * c_s t : ℝ) : ℂ) *
      ((etaShape x : ℂ) * starRingEnd ℂ (etaRad q x)))
      (g := fun x ↦ radiationField (u : ℝ → ℂ) x * starRingEnd ℂ (etaRad q x)) hi1 hi2,
    integral_const_mul, integral_etaShape_mul_conj_etaRad q, mul_zero, zero_add,
    integral_radiationField_mul_conj_etaRad u q, integral_const_mul] at hsum_zero
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h36 : c_rad_ddot t q + ((omegaRad q ^ 2 : ℝ) : ℂ) * c_rad t q +
      (3 / (Real.pi : ℂ)) * (c_s t : ℂ) ^ 2 *
        ∫ x : ℝ, starRingEnd ℂ (etaRad q x) * (kink x : ℂ) * (etaShape x : ℂ) ^ 2 = 0 := by
    have huq : u q = c_rad_ddot t q + ((omegaRad q ^ 2 : ℝ) : ℂ) * c_rad t q := by
      simp [u, mulOmegaSqS_apply]
    rw [huq] at hsum_zero
    apply mul_left_cancel₀ h2pi; rw [mul_zero]; field_simp [hpi]; linear_combination hsum_zero
  exact ⟨h36, by rw [shapeSourceOverlap_apply]; exact h36⟩

/-- At `q = 0`, the integrand of `F(0)` is odd in `x`, so `F(0) = 0`. -/
theorem shapeSourceOverlap_zero : shapeSourceOverlap 0 = 0 := by
  rw [shapeSourceOverlap_apply]
  let f : ℝ → ℂ := fun x ↦ starRingEnd ℂ (etaRad 0 x) * (kink x : ℂ) * (etaShape x : ℂ) ^ 2
  have hodd (x : ℝ) : f (-x) = -f x := by
    have h0 : starRingEnd ℂ (etaRad 0 x) = etaRad 0 x := by
      simpa using (etaRad_neg_eq_conj 0 x).symm
    dsimp only [f]; rw [etaRad_neg_x, RingHomCompTriple.comp_apply, RingHom.id_apply, h0,
      kink_apply, kink_apply, Real.tanh_neg, etaShape_neg, Complex.ofReal_neg, Complex.ofReal_neg]
    ring
  have hneg := MeasureTheory.Measure.integral_comp_mul_left f (-1)
  have h1 : (∫ x : ℝ, f (-x)) = -(∫ x : ℝ, f x) := by rw [funext hodd, integral_neg]
  exact add_self_eq_zero.mp (by
    change (∫ x : ℝ, f x) + (∫ x : ℝ, f x) = 0
    nth_rw 1 [← show (∫ x : ℝ, f (-x)) = ∫ x : ℝ, f x by simpa using hneg]; rw [h1, neg_add_cancel])

private lemma conj_cexp_I_mul (q x : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
      Complex.exp (Complex.I * ((-q : ℝ) : ℂ) * (x : ℂ)) := by
  rw [← Complex.exp_conj]; congr 1; simp [mul_assoc]
private lemma conj_etaRad_num (q x : ℝ) :
    starRingEnd ℂ (((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) : ℂ) -
        3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)) =
      (3 * (Real.tanh x : ℂ) ^ 2 - (q : ℂ) ^ 2 - 1) +
        3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ) := by
  simp only [map_sub, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring

/-- Exact closed-form evaluation `(3.7)` of `F(q)` for `q ≠ 0`:
`F(q) = -(i π / 32) √((q^2 + 4)/(q^2 + 1)) q^2 (q^2 - 2) / sinh(π q / 2)`. -/
theorem shapeSourceOverlap_eq {q : ℝ} (hq : q ≠ 0) :
    shapeSourceOverlap q =
      -Complex.I * (Real.pi : ℂ) / 32 * (Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) : ℂ) *
        ((q ^ 2 * (q ^ 2 - 2) / Real.sinh (Real.pi * q / 2) : ℝ) : ℂ) := by
  rw [shapeSourceOverlap_apply]
  set s : ℂ := (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ); set c : ℂ := (3 / 2 : ℂ) / s
  have hpt : (fun x : ℝ ↦ starRingEnd ℂ (etaRad q x) * (kink x : ℂ) * (etaShape x : ℂ) ^ 2) =
      fun x : ℝ ↦ c * (sechPair 2 (-q) (3 * Complex.I * (q : ℂ)) ((2 - q ^ 2 : ℝ) : ℂ) x +
        sechPair 4 (-q) (-6 * Complex.I * (q : ℂ)) ((q ^ 2 - 5 : ℝ) : ℂ) x +
        sechPair 6 (-q) (3 * Complex.I * (q : ℂ)) 3 x) := funext fun x ↦ by
    rw [etaRad_apply, kink_apply, etaShape_eq_tanh_mul_sech, map_mul, map_div₀, conj_etaRad_num,
      conj_cexp_I_mul, Complex.conj_ofReal, Real.sech_def]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv]
    dsimp only [c, s, sechPair, sechC, tanhSechC]
    have hsq32 : (Real.sqrt (3 / 2) : ℂ) ^ 2 = (3 / 2 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl
    rw [show ((Real.sqrt (3 / 2) : ℂ) * (Real.tanh x : ℂ) * ((Real.cosh x)⁻¹ : ℂ)) ^ 2 =
        (3 / 2 : ℂ) * ((Real.tanh x : ℂ) ^ 2 * ((Real.cosh x)⁻¹ : ℂ) ^ 2) by
      linear_combination (Real.tanh x : ℂ) ^ 2 * ((Real.cosh x)⁻¹ : ℂ) ^ 2 * hsq32]
    calc _ = (3 / 2 : ℂ) / (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) *
            Complex.exp (Complex.I * ((-q : ℝ) : ℂ) * (x : ℂ)) *
            ((3 * (Real.tanh x : ℂ) ^ 5 - ((q : ℂ) ^ 2 + 1) * (Real.tanh x : ℂ) ^ 3 +
              3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ) ^ 4) *
              ((Real.cosh x)⁻¹ : ℂ) ^ 2) := by push_cast; ring
      _ = _ := by have ⟨h3, h4, h5⟩ := tanh_pows_C x; rw [h5, h3, h4]; push_cast; ring
  rw [hpt, integral_const_mul]
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq
  have i2 := integrable_sechPair (n := 2) (by decide) (-q) (3 * Complex.I * (q : ℂ))
    ((2 - q ^ 2 : ℝ) : ℂ)
  have i4 := integrable_sechPair (n := 4) (by decide) (-q) (-6 * Complex.I * (q : ℂ))
    ((q ^ 2 - 5 : ℝ) : ℂ)
  have i6 := integrable_sechPair (n := 6) (by decide) (-q) (3 * Complex.I * (q : ℂ)) 3
  rw [integral_add (int_add i2 i4) i6, integral_add i2 i4, integral_sechPair (by decide),
    integral_sechPair (by decide), integral_sechPair (by decide), integral_sechC_two hnq]
  dsimp only [sechC]; rw [Real.integral_inv_cosh_pow_four_mul_cexp hnq,
    Real.integral_inv_cosh_pow_six_mul_cexp hnq]
  simp only [Nat.cast_ofNat, Complex.ofReal_neg, neg_sq, mul_neg, neg_div, Real.sinh_neg,
    div_neg, neg_neg]
  set S₀ : ℂ := ((Real.pi * q / Real.sinh (Real.pi * q / 2) : ℝ) : ℂ)
  have h4' : ((-(Real.pi * q) * (q ^ 2 + 4) / (6 * Real.sinh (Real.pi * q / 2)) : ℝ) : ℂ) =
      -(((q ^ 2 + 4) / 6 : ℝ) : ℂ) * S₀ := by dsimp only [S₀]; push_cast; ring
  have h6' : ((-(Real.pi * q) * (q ^ 2 + 4) * (q ^ 2 + 16) /
      (120 * Real.sinh (Real.pi * q / 2)) : ℝ) : ℂ) =
      -(((q ^ 2 + 4) * (q ^ 2 + 16) / 120 : ℝ) : ℂ) * S₀ := by dsimp only [S₀]; push_cast; ring
  have hq1 : 0 < q ^ 2 + 1 := by positivity
  have hq4 : 0 < q ^ 2 + 4 := by positivity
  have hsqrtC : ((q ^ 2 + 4 : ℝ) : ℂ) / s = (Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) : ℂ) := by
    dsimp only [s]; exact_mod_cast (show (q ^ 2 + 4) / Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) =
        Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) by
      rw [Real.sqrt_mul hq1.le, Real.sqrt_div hq4.le]; nth_rw 1 [← Real.mul_self_sqrt hq4.le]
      exact mul_div_mul_right _ _ (Real.sqrt_pos.mpr hq4).ne')
  rw [h4', h6', ← hsqrtC]; dsimp only [c, S₀]; push_cast; ring

/-- Closed-form formula for `shapeSourceOverlap q` valid for all `q : ℝ`. -/
theorem shapeSourceOverlap_eq_all (q : ℝ) :
    shapeSourceOverlap q =
      if q = 0 then 0 else
        -Complex.I * (Real.pi : ℂ) / 32 * (Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) : ℂ) *
          ((q ^ 2 * (q ^ 2 - 2) / Real.sinh (Real.pi * q / 2) : ℝ) : ℂ) := by
  by_cases hq : q = 0
  · subst hq; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact shapeSourceOverlap_zero
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hq h)]; exact shapeSourceOverlap_eq hq

theorem shapeSourceOverlap_neg (q : ℝ) : shapeSourceOverlap (-q) = -shapeSourceOverlap q := by
  rw [shapeSourceOverlap_eq_all (-q), shapeSourceOverlap_eq_all q]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have hnq : -q ≠ 0 := neg_ne_zero.mpr hq
    simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hnq,
      ite_eq_right_iff.mpr fun h ↦ absurd h hq, neg_sq, mul_neg, neg_div, Real.sinh_neg, div_neg,
      Complex.ofReal_neg]

theorem conj_shapeSourceOverlap (q : ℝ) :
    starRingEnd ℂ (shapeSourceOverlap q) = -shapeSourceOverlap q := by
  rw [shapeSourceOverlap_eq_all q]
  by_cases hq : q = 0
  · subst hq; simp
  · simp only [ite_eq_right_iff.mpr fun h ↦ False.elim (hq h),
      map_mul, map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring

/-- `F(q) = 0` if and only if `q = 0` or `q^2 = 2` (`q = ±√2`). -/
theorem shapeSourceOverlap_eq_zero_iff (q : ℝ) :
    shapeSourceOverlap q = 0 ↔ q = 0 ∨ q ^ 2 = 2 := by
  rw [shapeSourceOverlap_eq_all q]
  by_cases hq : q = 0
  · subst hq; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hq h)]
    have hc1 : (-Complex.I * (Real.pi : ℂ) / 32) ≠ 0 := by
      simp [Complex.I_ne_zero, Real.pi_ne_zero]
    have hc2 : (Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsinh : Real.sinh (Real.pi * q / 2) ≠ 0 :=
      Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero hq) two_ne_zero)
    simp only [mul_eq_zero, hc1, hc2, false_or, Complex.ofReal_eq_zero, div_eq_zero_iff,
      hsinh, or_false, hq]
    exact ⟨fun h ↦ sub_eq_zero.mp (h.resolve_left (pow_ne_zero 2 hq)),
      fun h ↦ Or.inr (sub_eq_zero.mpr h)⟩

/-- Continuity of `shapeSourceOverlap` on `ℝ` (including the removable singularity at `q = 0`). -/
theorem continuous_shapeSourceOverlap : Continuous shapeSourceOverlap := by
  let g : ℝ → ℝ := fun q ↦ if q = 0 then 0 else q ^ 2 / Real.sinh (Real.pi * q / 2)
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro q₀
    rcases eq_or_ne q₀ 0 with rfl | hq₀
    · have hlin : HasDerivAt (fun q : ℝ ↦ Real.pi * q / 2) (Real.pi / 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul Real.pi).div_const 2
      have hd : HasDerivAt (fun q : ℝ ↦ Real.sinh (Real.pi * q / 2)) (Real.pi / 2) 0 := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sinh (Real.pi * 0 / 2)).comp (0 : ℝ) hlin
      have h_inv : Tendsto (fun q : ℝ ↦ (Real.sinh (Real.pi * q / 2) / q)⁻¹) (𝓝[≠] 0)
          (𝓝 (Real.pi / 2)⁻¹) :=
        (hd.tendsto_slope_zero.congr fun q ↦ by simp [div_eq_inv_mul]).inv₀
          (div_ne_zero Real.pi_ne_zero two_ne_zero)
      have hprod := ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).mul h_inv
      simp only [id_eq, zero_mul] at hprod; rw [← continuousWithinAt_compl_self]
      refine (hprod.congr' (eventually_nhdsWithin_of_forall fun q hq ↦ ?_)).trans (by simp [g])
      simp only [g, ite_eq_right_iff.mpr fun h ↦ False.elim (Set.mem_compl_singleton_iff.mp hq h)]
      rw [inv_div]; ring
    · refine ContinuousAt.congr ?_ (Filter.eventually_of_mem (isOpen_ne.mem_nhds hq₀)
        fun q (hq : q ≠ 0) ↦ (ite_eq_right_iff.mpr fun h ↦ False.elim (hq h)).symm)
      exact ((continuous_id.pow 2).continuousAt).div
        ((Real.continuous_sinh.comp
          ((continuous_const.mul continuous_id).div_const 2)).continuousAt)
        (Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero hq₀) two_ne_zero))
  rw [show shapeSourceOverlap = fun q : ℝ ↦ -Complex.I * (Real.pi : ℂ) / 32 *
      (Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) : ℂ) * (((q ^ 2 - 2) * g q : ℝ) : ℂ) from
    funext fun q ↦ by
      rw [shapeSourceOverlap_eq_all]; rcases eq_or_ne q 0 with rfl | hq
      · simp [g]
      · simp only [g, ite_eq_right_iff.mpr fun h ↦ False.elim (hq h)]; push_cast; ring]
  exact (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    ((continuous_id.pow 2 |>.add continuous_const).div
      (continuous_id.pow 2 |>.add continuous_const)
      fun q ↦ (show 0 < q ^ 2 + 1 by positivity).ne')))).mul
    (Complex.continuous_ofReal.comp (((continuous_id.pow 2).sub continuous_const).mul hg_cont))

/-- Exact forced radiation mode amplitude `c_q(t)` solving `(3.8)` with
zero initial data `c_q(0) = c_q'(0) = 0` and restored `A₀^2` factor in `(3.9)`. -/
noncomputable def forcedRadAmplitude (A₀ q t : ℝ) : ℂ :=
  -(3 : ℂ) / (2 * (Real.pi : ℂ)) * ((A₀ ^ 2 : ℝ) : ℂ) *
    ((((4 * omegaShape ^ 2 - omegaRad q ^ 2) - omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) -
      (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t)) /
      (omegaRad q ^ 2 * (4 * omegaShape ^ 2 - omegaRad q ^ 2)) : ℝ) : ℂ) *
    shapeSourceOverlap q
theorem forcedRadAmplitude_def : forcedRadAmplitude = fun A₀ q t ↦
    -(3 : ℂ) / (2 * (Real.pi : ℂ)) * ((A₀ ^ 2 : ℝ) : ℂ) *
      ((((4 * omegaShape ^ 2 - omegaRad q ^ 2) - omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) -
        (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t)) /
        (omegaRad q ^ 2 * (4 * omegaShape ^ 2 - omegaRad q ^ 2)) : ℝ) : ℂ) *
      shapeSourceOverlap q := by rfl
@[simp] theorem forcedRadAmplitude_apply (A₀ q t : ℝ) : forcedRadAmplitude A₀ q t =
    -(3 : ℂ) / (2 * (Real.pi : ℂ)) * ((A₀ ^ 2 : ℝ) : ℂ) *
      ((((4 * omegaShape ^ 2 - omegaRad q ^ 2) - omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) -
        (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t)) /
        (omegaRad q ^ 2 * (4 * omegaShape ^ 2 - omegaRad q ^ 2)) : ℝ) : ℂ) *
      shapeSourceOverlap q := by rfl

/-- Literal source print of `(3.9)`, which omits the overall `A₀^2` factor. -/
noncomputable def forcedRadAmplitudeLiteral (q t : ℝ) : ℂ := forcedRadAmplitude 1 q t
theorem forcedRadAmplitudeLiteral_def :
    forcedRadAmplitudeLiteral = fun q t ↦ forcedRadAmplitude 1 q t := by rfl
@[simp] theorem forcedRadAmplitudeLiteral_apply (q t : ℝ) :
    forcedRadAmplitudeLiteral q t = forcedRadAmplitude 1 q t := by rfl

private lemma forcedRadDenom_ne_zero {q : ℝ} (hq : q ^ 2 ≠ 8) :
    omegaRad q ^ 2 * (4 * omegaShape ^ 2 - omegaRad q ^ 2) ≠ 0 := by
  have h1 : omegaRad q ^ 2 ≠ 0 := pow_ne_zero 2 (omegaRad_pos q).ne'
  have h2 : 4 * omegaShape ^ 2 - omegaRad q ^ 2 ≠ 0 := by
    rw [omegaShape_sq, omegaRad_sq]; intro h; exact hq (by linarith)
  exact mul_ne_zero h1 h2

theorem forcedRadAmplitude_zero_t (A₀ : ℝ) {q : ℝ} (hq : q ^ 2 ≠ 8) :
    forcedRadAmplitude A₀ q 0 = 0 := by
  have hden := forcedRadDenom_ne_zero hq
  have hfrac : ((4 * omegaShape ^ 2 - omegaRad q ^ 2) -
      omegaRad q ^ 2 * Real.cos (2 * omegaShape * 0) -
      (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * 0)) /
      (omegaRad q ^ 2 * (4 * omegaShape ^ 2 - omegaRad q ^ 2)) = 0 :=
    (div_eq_iff hden).mpr (by simp only [mul_zero, Real.cos_zero, zero_mul]; ring)
  rw [forcedRadAmplitude_apply, hfrac]; simp

theorem forcedRadAmplitude_neg_q (A₀ : ℝ) {q : ℝ} (hq : q ^ 2 ≠ 8) (t : ℝ) :
    forcedRadAmplitude A₀ (-q) t = starRingEnd ℂ (forcedRadAmplitude A₀ q t) := by
  have hden := forcedRadDenom_ne_zero hq
  have hfrac : (((4 * omegaShape ^ 2 - omegaRad (-q) ^ 2) -
      omegaRad (-q) ^ 2 * Real.cos (2 * omegaShape * t) -
      (4 * omegaShape ^ 2 - 2 * omegaRad (-q) ^ 2) * Real.cos (omegaRad (-q) * t)) /
      (omegaRad (-q) ^ 2 * (4 * omegaShape ^ 2 - omegaRad (-q) ^ 2))) =
      ((4 * omegaShape ^ 2 - omegaRad q ^ 2) -
      omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) -
      (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t)) /
      (omegaRad q ^ 2 * (4 * omegaShape ^ 2 - omegaRad q ^ 2)) :=
    (div_eq_iff (by rwa [omegaRad_neg])).mpr (by rw [omegaRad_neg, div_mul_cancel₀ _ hden])
  rw [forcedRadAmplitude_apply, forcedRadAmplitude_apply, hfrac, shapeSourceOverlap_neg,
    ← conj_shapeSourceOverlap, map_mul, map_mul, Complex.conj_ofReal,
    show starRingEnd ℂ (-(3 : ℂ) / (2 * (Real.pi : ℂ)) * ((A₀ ^ 2 : ℝ) : ℂ)) =
        -(3 : ℂ) / (2 * (Real.pi : ℂ)) * ((A₀ ^ 2 : ℝ) : ℂ) by
      simp only [map_mul, map_div₀, map_neg, map_ofNat, Complex.conj_ofReal]]

private noncomputable def forcedRadKernel (q t : ℝ) : ℝ :=
  ((4 * omegaShape ^ 2 - omegaRad q ^ 2) - omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) -
    (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t)) /
    (omegaRad q ^ 2 * (4 * omegaShape ^ 2 - omegaRad q ^ 2))

private lemma hasDerivAt_forcedRadKernel_pair (q t : ℝ) :
    HasDerivAt (forcedRadKernel q)
      ((2 * omegaShape * omegaRad q ^ 2 * Real.sin (2 * omegaShape * t) +
        omegaRad q * (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.sin (omegaRad q * t)) /
        (omegaRad q ^ 2 * (4 * omegaShape ^ 2 - omegaRad q ^ 2))) t ∧
    HasDerivAt (deriv (forcedRadKernel q))
      ((4 * omegaShape ^ 2 * omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) +
        omegaRad q ^ 2 * (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t)) /
        (omegaRad q ^ 2 * (4 * omegaShape ^ 2 - omegaRad q ^ 2))) t := by
  set D : ℝ := omegaRad q ^ 2 * (4 * omegaShape ^ 2 - omegaRad q ^ 2)
  rw [show forcedRadKernel q = fun s ↦ (4 * omegaShape ^ 2 - omegaRad q ^ 2) / D +
      (-(omegaRad q ^ 2) / D) * Real.cos (2 * omegaShape * s) +
      (-(4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) / D) * Real.cos (omegaRad q * s) from
    funext fun s ↦ by dsimp only [forcedRadKernel, D]; ring]
  have ⟨h1, h2⟩ := hasDerivAt_two_cos ((4 * omegaShape ^ 2 - omegaRad q ^ 2) / D)
    (-(omegaRad q ^ 2) / D) (-(4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) / D)
    (2 * omegaShape) (omegaRad q) t
  exact ⟨h1.congr_deriv (by dsimp only [D]; ring), h2.congr_deriv (by dsimp only [D]; ring)⟩

theorem deriv_forcedRadAmplitude_zero_t (A₀ : ℝ) {q : ℝ} (hq : q ^ 2 ≠ 8) :
    deriv (forcedRadAmplitude A₀ q) 0 = 0 := by
  have hden := forcedRadDenom_ne_zero hq
  rw [show forcedRadAmplitude A₀ q = fun t : ℝ ↦ (-(3 : ℂ) / (2 * (Real.pi : ℂ)) *
      ((A₀ ^ 2 : ℝ) : ℂ) * shapeSourceOverlap q) * (forcedRadKernel q t : ℂ) from
    funext fun t ↦ by rw [forcedRadAmplitude_apply]; dsimp only [forcedRadKernel]; ring]
  have hnum0 : (2 * omegaShape * omegaRad q ^ 2 * Real.sin (2 * omegaShape * 0) +
      omegaRad q * (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.sin (omegaRad q * 0)) /
      (omegaRad q ^ 2 * (4 * omegaShape ^ 2 - omegaRad q ^ 2)) = 0 :=
    (div_eq_iff hden).mpr (by simp)
  rw [(((hasDerivAt_forcedRadKernel_pair q 0).1.ofReal_comp).const_mul _).deriv, hnum0]; simp

/-- Exact forced harmonic oscillator ODE `(3.8)` for all non-resonant
momenta `q^2 ≠ 8` (`ω_q ≠ 2 ω_s`). -/
theorem secondDeriv_forcedRadAmplitude_ode {A₀ q t : ℝ} (hq : q ^ 2 ≠ 8) :
    deriv (deriv (forcedRadAmplitude A₀ q)) t +
      (omegaRad q ^ 2 : ℂ) * forcedRadAmplitude A₀ q t +
      (3 / (Real.pi : ℂ)) * (harmonOscillSol A₀ t : ℂ) ^ 2 * shapeSourceOverlap q = 0 := by
  set C : ℂ := -(3 : ℂ) / (2 * (Real.pi : ℂ)) * ((A₀ ^ 2 : ℝ) : ℂ) * shapeSourceOverlap q
  have hrew : forcedRadAmplitude A₀ q = fun s : ℝ ↦ C * (forcedRadKernel q s : ℂ) :=
    funext fun s ↦ by rw [forcedRadAmplitude_apply]; dsimp only [C, forcedRadKernel]; ring
  have hd1 : deriv (forcedRadAmplitude A₀ q) =
      fun s : ℝ ↦ C * ((deriv (forcedRadKernel q) s : ℝ) : ℂ) := funext fun s ↦ by
    rw [hrew]; exact ((((hasDerivAt_forcedRadKernel_pair q s).1.congr_deriv
      (hasDerivAt_forcedRadKernel_pair q s).1.deriv.symm).ofReal_comp).const_mul C).deriv
  have hd2 : deriv (deriv (forcedRadAmplitude A₀ q)) t =
      C * ((deriv (deriv (forcedRadKernel q)) t : ℝ) : ℂ) := by
    rw [hd1]; exact ((((hasDerivAt_forcedRadKernel_pair q t).2.congr_deriv
      (hasDerivAt_forcedRadKernel_pair q t).2.deriv.symm).ofReal_comp).const_mul C).deriv
  have hkerC : ((deriv (deriv (forcedRadKernel q)) t : ℝ) : ℂ) +
      (omegaRad q ^ 2 : ℂ) * (forcedRadKernel q t : ℂ) =
      2 * ((Real.cos (omegaShape * t) : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast (show deriv (deriv (forcedRadKernel q)) t +
        omegaRad q ^ 2 * forcedRadKernel q t = 2 * Real.cos (omegaShape * t) ^ 2 by
      have h1 : omegaRad q ≠ 0 := (omegaRad_pos q).ne'
      have h2 : 4 * omegaShape ^ 2 - omegaRad q ^ 2 ≠ 0 := by
        rw [omegaShape_sq, omegaRad_sq]; intro h; exact hq (by linarith)
      rw [(hasDerivAt_forcedRadKernel_pair q t).2.deriv]; dsimp only [forcedRadKernel]
      rw [show 2 * omegaShape * t = 2 * (omegaShape * t) by ring, Real.cos_two_mul]
      field_simp [h1, h2]; ring)
  rw [hd2, hrew, harmonOscillSol_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  calc _ = C * (((deriv (deriv (forcedRadKernel q)) t : ℝ) : ℂ) +
          (omegaRad q ^ 2 : ℂ) * (forcedRadKernel q t : ℂ)) +
        3 / (Real.pi : ℂ) * ((A₀ ^ 2 : ℝ) : ℂ) * ((Real.cos (omegaShape * t) : ℝ) : ℂ) ^ 2 *
          shapeSourceOverlap q := by push_cast; ring
    _ = 0 := by rw [hkerC]; dsimp only [C]; field_simp [hpi]; ring

/-- Counterexample showing that the literal source formula `(3.9)` omitting `A₀^2` fails the
forced radiation ODE `(3.8)` whenever `A₀ = 2, q = 1, t = 0`. -/
theorem forcedRadAmplitudeLiteral_ne_ode_solution :
    deriv (deriv (forcedRadAmplitudeLiteral 1)) 0 +
      (omegaRad 1 ^ 2 : ℂ) * forcedRadAmplitudeLiteral 1 0 +
      (3 / (Real.pi : ℂ)) * (harmonOscillSol 2 0 : ℂ) ^ 2 * shapeSourceOverlap 1 ≠ 0 := by
  have hode := secondDeriv_forcedRadAmplitude_ode (A₀ := 1) (q := 1) (t := 0) (by norm_num)
  rw [forcedRadAmplitudeLiteral_def, show deriv (deriv (forcedRadAmplitude 1 1)) 0 +
      (omegaRad 1 ^ 2 : ℂ) * forcedRadAmplitude 1 1 0 +
      3 / (Real.pi : ℂ) * (harmonOscillSol 2 0 : ℂ) ^ 2 * shapeSourceOverlap 1 =
      (9 / (Real.pi : ℂ)) * shapeSourceOverlap 1 by
    rw [harmonOscillSol_zero] at hode ⊢
    simp only [Complex.ofReal_one, Complex.ofReal_ofNat] at hode ⊢; linear_combination hode]
  have hF1 : shapeSourceOverlap 1 ≠ 0 := fun h ↦
    ((shapeSourceOverlap_eq_zero_iff 1).mp h).elim (by norm_num) (by norm_num)
  exact mul_ne_zero (div_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) hF1

/-- Resonant limit of `forcedRadAmplitude` as `q → 2√2` (`ω_q → 2 ω_s`), exhibiting linear
secular growth `t sin(2 ω_s t)`. -/
theorem tendsto_forcedRadAmplitude_resonance (A₀ t : ℝ) :
    Tendsto (fun q : ℝ ↦ forcedRadAmplitude A₀ q t) (𝓝[≠] (2 * Real.sqrt 2))
      (𝓝 (-(3 : ℂ) / (2 * (Real.pi : ℂ)) * ((A₀ ^ 2 : ℝ) : ℂ) *
        ((((1 - Real.cos (2 * omegaShape * t)) / (4 * omegaShape ^ 2) +
          t * Real.sin (2 * omegaShape * t) / (4 * omegaShape) : ℝ) : ℂ)) *
        shapeSourceOverlap (2 * Real.sqrt 2))) := by
  set qr : ℝ := 2 * Real.sqrt 2
  have hwr : omegaRad qr = 2 * omegaShape := by
    rw [omegaRad_apply, omegaShape_def, show qr ^ 2 + 4 = (2 * Real.sqrt 3) ^ 2 by
      dsimp only [qr]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)], Real.sqrt_sq (by positivity)]
  have hcw : Continuous omegaRad := by
    rw [omegaRad_def]; exact Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)
  have hw_tend : Tendsto omegaRad (𝓝[≠] qr) (𝓝[≠] (2 * omegaShape)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hcw.tendsto qr).mono_left nhdsWithin_le_nhds |>.trans (by rw [hwr])) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((isOpen_lt continuous_const continuous_id).mem_nhds (by positivity : 0 < qr))] with q hq hqp
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, id_eq] at hq hqp ⊢; intro heq
    have hsq := congrArg (· ^ 2) heq; rw [omegaRad_sq, mul_pow, omegaShape_sq] at hsq
    have hqr2 : qr ^ 2 = 8 := by
      dsimp only [qr]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact hq (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (q - qr) * (q + qr) = 0)).resolve_right
      (add_pos hqp (by dsimp only [qr]; positivity)).ne'))
  have ht1 : Tendsto (fun q : ℝ ↦ (1 - Real.cos (omegaRad q * t)) / omegaRad q ^ 2)
      (𝓝[≠] qr) (𝓝 ((1 - Real.cos (2 * omegaShape * t)) / (4 * omegaShape ^ 2))) := by
    have hc : ContinuousAt (fun q : ℝ ↦ (1 - Real.cos (omegaRad q * t)) / omegaRad q ^ 2) qr :=
      (continuous_const.sub (Real.continuous_cos.comp (hcw.mul continuous_const))).continuousAt
        |>.div ((hcw.pow 2).continuousAt) (pow_ne_zero 2 (omegaRad_pos qr).ne')
    convert (hc.tendsto.mono_left nhdsWithin_le_nhds) using 2; rw [hwr]; ring
  have ht2 : Tendsto (fun q : ℝ ↦ -((Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t)) /
      (omegaRad q - 2 * omegaShape)) / (omegaRad q + 2 * omegaShape))
      (𝓝[≠] qr) (𝓝 (t * Real.sin (2 * omegaShape * t) / (4 * omegaShape))) := by
    have hslope : Tendsto (fun w : ℝ ↦ (Real.cos (w * t) - Real.cos (2 * omegaShape * t)) /
        (w - 2 * omegaShape)) (𝓝[≠] (2 * omegaShape)) (𝓝 (-t * Real.sin (2 * omegaShape * t))) :=
      (((hasDerivAt_id' (2 * omegaShape)).mul_const t).cos.congr_deriv (by ring))
        |>.tendsto_slope.congr fun w ↦ by simp [slope_def_field]
    have h1 := (hslope.comp hw_tend).neg
    simp only [Function.comp_def, neg_mul, neg_neg] at h1
    have h2 : Tendsto (fun q : ℝ ↦ omegaRad q + 2 * omegaShape) (𝓝[≠] qr)
        (𝓝 (4 * omegaShape)) := by
      have h2a : Tendsto (fun q : ℝ ↦ omegaRad q) (𝓝[≠] qr) (𝓝 (2 * omegaShape)) := by
        rw [← hwr]; exact (hcw.tendsto qr).mono_left nhdsWithin_le_nhds
      simpa [show 2 * omegaShape + 2 * omegaShape = 4 * omegaShape by ring] using
        h2a.add (tendsto_const_nhds (x := 2 * omegaShape))
    exact h1.div h2 (mul_pos (by norm_num) omegaShape_pos).ne'
  have hker : Tendsto (fun q : ℝ ↦ forcedRadKernel q t) (𝓝[≠] qr)
      (𝓝 ((1 - Real.cos (2 * omegaShape * t)) / (4 * omegaShape ^ 2) +
        t * Real.sin (2 * omegaShape * t) / (4 * omegaShape))) := by
    refine (ht1.add ht2).congr' ?_
    filter_upwards [hw_tend.eventually self_mem_nhdsWithin] with q hq
    simp only [Set.mem_singleton_iff] at hq
    have h1 := sub_ne_zero.mpr hq
    have h2 := (add_pos (omegaRad_pos q) (mul_pos two_pos omegaShape_pos)).ne'
    have h3 := (omegaRad_pos q).ne'
    dsimp only [forcedRadKernel]
    rw [show 4 * omegaShape ^ 2 - omegaRad q ^ 2 =
      -(omegaRad q - 2 * omegaShape) * (omegaRad q + 2 * omegaShape) by ring]
    field_simp [h1, h2, h3]; ring
  rw [show (fun q : ℝ ↦ forcedRadAmplitude A₀ q t) = fun q : ℝ ↦ -(3 : ℂ) / (2 * (Real.pi : ℂ)) *
    ((A₀ ^ 2 : ℝ) : ℂ) * (forcedRadKernel q t : ℂ) * shapeSourceOverlap q from
    funext fun q ↦ by rw [forcedRadAmplitude_apply]; rfl]
  exact (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
    hker)).mul ((continuous_shapeSourceOverlap.tendsto qr).mono_left nhdsWithin_le_nhds)

/-- Exact leading-order emitted radiation field `R(x, t) = ∫ dq c_q(t) η_q(x)` from `(3.10)`. -/
noncomputable def leadingRadiation (A₀ x t : ℝ) : ℂ :=
  ∫ q : ℝ, forcedRadAmplitude A₀ q t * etaRad q x
theorem leadingRadiation_def : leadingRadiation = fun A₀ x t ↦
    ∫ q : ℝ, forcedRadAmplitude A₀ q t * etaRad q x := by rfl
@[simp] theorem leadingRadiation_apply (A₀ x t : ℝ) : leadingRadiation A₀ x t =
    ∫ q : ℝ, forcedRadAmplitude A₀ q t * etaRad q x := by rfl

/-- Asymptotic outgoing radiation wave `(3.11)`:
`R_∞(x, t) = (3 π A₀^2 / (2 sinh(√2 π))) √(3 / 8) cos(2√3 t - 2√2 x - arctan √2)`. -/
noncomputable def asymptoticOutgoingWave (A₀ x t : ℝ) : ℝ :=
  3 * Real.pi * A₀ ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) * Real.sqrt (3 / 8) *
    Real.cos (2 * Real.sqrt 3 * t - 2 * Real.sqrt 2 * x - Real.arctan (Real.sqrt 2))
theorem asymptoticOutgoingWave_def : asymptoticOutgoingWave = fun A₀ x t ↦
    3 * Real.pi * A₀ ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) * Real.sqrt (3 / 8) *
      Real.cos (2 * Real.sqrt 3 * t - 2 * Real.sqrt 2 * x - Real.arctan (Real.sqrt 2)) := by rfl
@[simp] theorem asymptoticOutgoingWave_apply (A₀ x t : ℝ) : asymptoticOutgoingWave A₀ x t =
    3 * Real.pi * A₀ ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) * Real.sqrt (3 / 8) *
      Real.cos (2 * Real.sqrt 3 * t - 2 * Real.sqrt 2 * x - Real.arctan (Real.sqrt 2)) := by rfl

/-- Exact Manton–Merabet decay constant `c = 9 √6 π^2 / (4 sinh(√2 π)^2) ≈ 0.03012`
appearing in `(3.12)`. -/
noncomputable def mantonDecayConst : ℝ :=
  9 * Real.sqrt 6 * Real.pi ^ 2 / (4 * Real.sinh (Real.sqrt 2 * Real.pi) ^ 2)
theorem mantonDecayConst_def : mantonDecayConst =
    9 * Real.sqrt 6 * Real.pi ^ 2 / (4 * Real.sinh (Real.sqrt 2 * Real.pi) ^ 2) := by rfl
theorem mantonDecayConst_pos : 0 < mantonDecayConst := by
  rw [mantonDecayConst_def]
  have hsh : 0 < Real.sinh (Real.sqrt 2 * Real.pi) :=
    Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos)
  positivity

/-- Manton–Merabet shape-mode amplitude decay law `(3.12)`: `A(t) = (A₀⁻² + c t)^(-1/2)`. -/
noncomputable def mantonAmplitude (A₀ t : ℝ) : ℝ :=
  (A₀⁻¹ ^ 2 + mantonDecayConst * t) ^ (-(1 / 2 : ℝ))
theorem mantonAmplitude_def : mantonAmplitude = fun A₀ t ↦
    (A₀⁻¹ ^ 2 + mantonDecayConst * t) ^ (-(1 / 2 : ℝ)) := by rfl
@[simp] theorem mantonAmplitude_apply (A₀ t : ℝ) : mantonAmplitude A₀ t =
    (A₀⁻¹ ^ 2 + mantonDecayConst * t) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Shape-mode mechanical energy `E_s(A) = (1/2) ω_s^2 A^2 = (3/2) A^2`. -/
noncomputable def shapeModeEnergy (A : ℝ) : ℝ := 3 / 2 * A ^ 2
theorem shapeModeEnergy_def : shapeModeEnergy = fun A ↦ 3 / 2 * A ^ 2 := by rfl
@[simp] theorem shapeModeEnergy_apply (A : ℝ) : shapeModeEnergy A = 3 / 2 * A ^ 2 := by rfl

/-- Time-averaged two-sided outgoing energy flux `P(A)` carried to `±∞` by
`asymptoticOutgoingWave A`. -/
noncomputable def asymptoticEnergyFlux (A : ℝ) : ℝ :=
  (3 * Real.pi * A ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) * Real.sqrt (3 / 8)) ^ 2 *
    (2 * Real.sqrt 3) * (2 * Real.sqrt 2)
theorem asymptoticEnergyFlux_def : asymptoticEnergyFlux = fun A ↦
    (3 * Real.pi * A ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) * Real.sqrt (3 / 8)) ^ 2 *
      (2 * Real.sqrt 3) * (2 * Real.sqrt 2) := by rfl
@[simp] theorem asymptoticEnergyFlux_apply (A : ℝ) : asymptoticEnergyFlux A =
    (3 * Real.pi * A ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi)) * Real.sqrt (3 / 8)) ^ 2 *
      (2 * Real.sqrt 3) * (2 * Real.sqrt 2) := by rfl

theorem asymptoticEnergyFlux_eq (A : ℝ) :
    asymptoticEnergyFlux A = 3 / 2 * mantonDecayConst * A ^ 4 := by
  rw [asymptoticEnergyFlux_apply, mantonDecayConst_def]
  have h38 : Real.sqrt (3 / 8) ^ 2 = 3 / 8 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  calc _ = (3 * Real.pi * A ^ 2 / (2 * Real.sinh (Real.sqrt 2 * Real.pi))) ^ 2 *
            Real.sqrt (3 / 8) ^ 2 * (4 * (Real.sqrt 3 * Real.sqrt 2)) := by ring
    _ = _ := by rw [h38, h6]; ring

/-- Exact Manton–Merabet energy-balance ODE `d/dt E_s(A(t)) = -P(A(t))` for `A₀ > 0`, `t ≥ 0`. -/
theorem hasDerivAt_shapeModeEnergy_mantonAmplitude {A₀ t : ℝ} (hA₀ : 0 < A₀) (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ ↦ shapeModeEnergy (mantonAmplitude A₀ s))
      (-asymptoticEnergyFlux (mantonAmplitude A₀ t)) t := by
  set u : ℝ := A₀⁻¹ ^ 2 + mantonDecayConst * t
  have hu : 0 < u := by
    linarith [show 0 < A₀⁻¹ ^ 2 by positivity, mul_nonneg mantonDecayConst_pos.le ht]
  have hev : (fun s : ℝ ↦ shapeModeEnergy (mantonAmplitude A₀ s)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ 3 / 2 * (A₀⁻¹ ^ 2 + mantonDecayConst * s)⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const
      (continuous_const.add (continuous_const.mul continuous_id))).mem_nhds hu] with s hs
    have hs' : 0 ≤ A₀⁻¹ ^ 2 + mantonDecayConst * s := le_of_lt hs
    rw [shapeModeEnergy_apply, mantonAmplitude_apply, ← Real.rpow_natCast, ← Real.rpow_mul hs',
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hd_lin : HasDerivAt (fun s : ℝ ↦ A₀⁻¹ ^ 2 + mantonDecayConst * s) mantonDecayConst t :=
    ((hasDerivAt_const t (A₀⁻¹ ^ 2)).add
      ((hasDerivAt_id t).const_mul mantonDecayConst)).congr_deriv (by ring)
  refine (((hd_lin.inv hu.ne').const_mul (3 / 2 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [asymptoticEnergyFlux_eq, mantonAmplitude_apply]
  have hpow4 : (u ^ (-(1 / 2 : ℝ))) ^ 4 = (u ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le,
      show -(1 / 2 : ℝ) * (4 : ℕ) = -2 by norm_num, Real.rpow_neg hu.le, Real.rpow_two]
  change 3 / 2 * (-mantonDecayConst / u ^ 2) =
    -(3 / 2 * mantonDecayConst * (u ^ (-(1 / 2 : ℝ))) ^ 4)
  rw [hpow4]; field_simp [hu.ne']

/-- Rigorous numerical interval enclosing the Manton–Merabet constant `(3.12)`:
`0.03 < mantonDecayConst < 0.0302`. -/
theorem mantonDecayConst_bounds : 0.03 < mantonDecayConst ∧ mantonDecayConst < 0.0302 := by
  have h2_lo : (1.414213 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2_hi : Real.sqrt 2 < (1.414214 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h6_lo : (2.449489 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h6_hi : Real.sqrt 6 < (2.44949 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi_lo := Real.pi_gt_d6; have hpi_hi := Real.pi_lt_d6
  set u : ℝ := Real.sqrt 2 * Real.pi; set v : ℝ := u / 8
  have hv_lo : (0.55536 : ℝ) < v := by dsimp only [v, u]; nlinarith
  have hv_hi : v < (0.555362 : ℝ) := by dsimp only [v, u]; nlinarith
  have hv0 : 0 ≤ v := by linarith
  have hexp_v_lo : (1.74252 : ℝ) < Real.exp v := by
    have hsum := Real.sum_le_exp_of_nonneg hv0 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    have hp (n : ℕ) (hn : n ≠ 0) : (0.55536 : ℝ) ^ n < v ^ n :=
      pow_lt_pow_left₀ hv_lo (by norm_num) hn
    linarith [hp 2 (by decide), hp 3 (by decide), hp 4 (by decide), hp 5 (by decide),
      show (1.74252 : ℝ) < 1 + 0.55536 + 0.55536 ^ 2 / 2 + 0.55536 ^ 3 / 6 +
        0.55536 ^ 4 / 24 + 0.55536 ^ 5 / 120 by norm_num]
  have hexp_v_hi : Real.exp v < (1.7426 : ℝ) := by
    have hup := Real.exp_bound' hv0 (show v ≤ 1 by linarith) (n := 6) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hup
    have hp (n : ℕ) (hn : n ≠ 0) : v ^ n < (0.555362 : ℝ) ^ n := pow_lt_pow_left₀ hv_hi hv0 hn
    linarith [hp 2 (by decide), hp 3 (by decide), hp 4 (by decide), hp 5 (by decide),
      hp 6 (by decide), show (1 : ℝ) + 0.555362 + 0.555362 ^ 2 / 2 + 0.555362 ^ 3 / 6 +
        0.555362 ^ 4 / 24 + 0.555362 ^ 5 / 120 + 0.555362 ^ 6 * 7 / 4320 < 1.7426 by norm_num]
  have heq : Real.exp u = Real.exp v ^ 8 := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp only [v]; ring
  have he_lo : (85 : ℝ) < Real.exp u :=
    heq ▸ lt_trans (by norm_num) (pow_lt_pow_left₀ hexp_v_lo (by norm_num) (by decide))
  have he_hi : Real.exp u < (85.04 : ℝ) :=
    heq ▸ lt_trans (pow_lt_pow_left₀ hexp_v_hi (Real.exp_pos v).le (by decide)) (by norm_num)
  have hsh_eq : Real.sinh u = (Real.exp u - (Real.exp u)⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg]
  have hi_lo : (1 / 85.04 : ℝ) < (Real.exp u)⁻¹ :=
    one_div (85.04 : ℝ) ▸ inv_strictAnti₀ (Real.exp_pos u) he_hi
  have hi_hi : (Real.exp u)⁻¹ < (1 / 85 : ℝ) :=
    one_div (85 : ℝ) ▸ inv_strictAnti₀ (by norm_num) he_lo
  have hsh_lo : (42.494 : ℝ) < Real.sinh u := by rw [hsh_eq]; linarith
  have hsh_hi : Real.sinh u < (42.515 : ℝ) := by rw [hsh_eq]; linarith
  have hsq_lo : (42.494 : ℝ) ^ 2 < Real.sinh u ^ 2 := by nlinarith [hsh_lo]
  have hsq_hi : Real.sinh u ^ 2 < (42.515 : ℝ) ^ 2 := by nlinarith [hsh_lo, hsh_hi]
  have hnum_lo : (217.57 : ℝ) < 9 * Real.sqrt 6 * Real.pi ^ 2 := by nlinarith [h6_lo, hpi_lo]
  have hnum_hi : 9 * Real.sqrt 6 * Real.pi ^ 2 < (217.59 : ℝ) := by nlinarith [h6_hi, hpi_hi]
  rw [mantonDecayConst_def]
  have hden : 0 < 4 * Real.sinh u ^ 2 := by linarith [hsq_lo]
  exact ⟨(lt_div_iff₀ hden).mpr (by linarith [hnum_lo, hsq_hi]),
    (div_lt_iff₀ hden).mpr (by linarith [hnum_hi, hsq_lo])⟩

end Papers.arxiv_2305_00497
