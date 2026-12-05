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

public import Papers.arxiv_2305_00497.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import PaperLib.Analysis.Fourier.BochnerPlancherel
import PaperLib.Analysis.SpecialFunctions.SechPowerFourier
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Spectral Orthogonality, Plancherel Isometry, and Completeness of the Linearized Kink Basis

This module completes Section 2 of S. Navarro-Obregón, L. M. Nieto, and
J. M. Queiruga, *Inclusion of radiation in the CCM approach of the $\phi^4$ model*
(`arXiv:2305.00497v1`, Phys. Rev. E 108, 044216 (2023)), formalizing Eqs. `(2.10)–(2.12)`:

- Orthonormality and mutual orthogonality `(2.10)` of `etaZero`, `etaShape`, and `etaRad`.
- Continuum wave packets `radiationField`, reality under `c(-q) = conj(c q)`, and
  `kinkPerturbationAnsatz`.
- Crum–Darboux factorization of Schwartz wave packets, `2π δ(q - q')` Plancherel isometry
  `(2.11)`, and orthogonality of Schwartz wave packets to discrete bound modes.
- Spectral projections `zeroModeCoeff`, `shapeModeCoeff`, `radModeCoeff`, Schwartz regularity,
  pointwise Sturm–Liouville completeness `(2.12)`, and Parseval's identity on `SchwartzMap ℝ ℂ`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00497

open Filter MeasureTheory Set
open Real (sech)
open scoped FourierTransform InnerProductSpace SchwartzMap Topology

/-! ## Discrete Norms and Mutual Orthogonalities -/

private theorem integrable_sq_sech_aux : Integrable (fun x : ℝ ↦ sech x ^ 2) := by
  simpa [Real.sech_def] using Real.integrable_abs_pow_mul_inv_cosh_pow 0 (by decide : 1 ≤ 2)
private theorem integrable_sech_pow_four_aux : Integrable (fun x : ℝ ↦ sech x ^ 4) := by
  simpa [Real.sech_def] using Real.integrable_abs_pow_mul_inv_cosh_pow 0 (by decide : 1 ≤ 4)
private theorem integral_sq_sech_aux : (∫ x : ℝ, sech x ^ 2) = 2 := by
  simp_rw [Real.sech_def]; exact Real.integral_inv_cosh_sq
private theorem integral_sech_pow_four_aux : (∫ x : ℝ, sech x ^ 4) = 4 / 3 := by
  simp_rw [Real.sech_def]; exact Real.integral_inv_cosh_pow_four_eq
private theorem norm_tanh_C (x : ℝ) : ‖(Real.tanh x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_tanh_le_one x
private theorem etaZero_sq_eq :
    (fun x : ℝ ↦ etaZero x ^ 2) = fun x : ℝ ↦ (3 / 4 : ℝ) * sech x ^ 4 := by
  ext x; rw [etaZero_apply]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
private theorem etaShape_sq_eq :
    (fun x : ℝ ↦ etaShape x ^ 2) = fun x : ℝ ↦ (3 / 2 : ℝ) * (sech x ^ 2 - sech x ^ 4) := by
  ext x; rw [etaShape_eq_tanh_mul_sech, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
    show Real.tanh x ^ 2 = 1 - sech x ^ 2 by linarith [Real.one_sub_tanh_sq_eq_sech_sq x]]; ring

theorem integrable_etaZero_sq : Integrable (fun x : ℝ ↦ etaZero x ^ 2) :=
  etaZero_sq_eq ▸ integrable_sech_pow_four_aux.const_mul (3 / 4)
theorem integral_etaZero_sq : (∫ x : ℝ, etaZero x ^ 2) = 1 := by
  rw [etaZero_sq_eq, integral_const_mul, integral_sech_pow_four_aux]; norm_num
theorem integrable_etaShape_sq : Integrable (fun x : ℝ ↦ etaShape x ^ 2) :=
  etaShape_sq_eq ▸ (integrable_sq_sech_aux.sub integrable_sech_pow_four_aux).const_mul (3 / 2)
theorem integral_etaShape_sq : (∫ x : ℝ, etaShape x ^ 2) = 1 := by
  rw [etaShape_sq_eq, integral_const_mul,
    integral_sub integrable_sq_sech_aux integrable_sech_pow_four_aux,
    integral_sq_sech_aux, integral_sech_pow_four_aux]; norm_num
theorem integrable_etaZero_mul_etaShape : Integrable (fun x : ℝ ↦ etaZero x * etaShape x) :=
  ((memLp_two_iff_integrable_sq
    (contDiff_etaZero (n := 0)).continuous.aestronglyMeasurable).mpr
      integrable_etaZero_sq).integrable_mul
    ((memLp_two_iff_integrable_sq
      (contDiff_etaShape (n := 0)).continuous.aestronglyMeasurable).mpr integrable_etaShape_sq)
theorem integral_etaZero_mul_etaShape : (∫ x : ℝ, etaZero x * etaShape x) = 0 := by
  have hneg := integral_neg_eq_self (fun x : ℝ ↦ etaZero x * etaShape x) volume
  rw [show (fun x : ℝ ↦ etaZero (-x) * etaShape (-x)) = fun x : ℝ ↦ -(etaZero x * etaShape x) by
    ext x; rw [etaZero_neg, etaShape_neg, mul_neg], integral_neg] at hneg; linarith

private theorem integrable_sech : Integrable sech := by
  rw [show sech = fun x ↦ (Real.cosh x)⁻¹ from funext Real.sech_def]
  simpa using Real.integrable_abs_pow_mul_inv_cosh_pow 0 le_rfl
private theorem integrable_mul_of_bounded {φ ψ : ℝ → ℂ} (hφ : Integrable φ) (hψc : Continuous ψ)
    {C : ℝ} (hψ : ∀ x : ℝ, ‖ψ x‖ ≤ C) : Integrable (fun x : ℝ ↦ φ x * ψ x) :=
  (hφ.norm.const_mul C).mono' (hφ.aestronglyMeasurable.mul hψc.aestronglyMeasurable) (.of_forall
    fun x ↦ by rw [norm_mul, mul_comm C]; exact mul_le_mul_of_nonneg_left (hψ x) (norm_nonneg _))
private theorem integral_add3 {f₁ f₂ f₃ : ℝ → ℂ} (h₁ : Integrable f₁) (h₂ : Integrable f₂)
    (h₃ : Integrable f₃) :
    (∫ x : ℝ, f₁ x + f₂ x + f₃ x) = (∫ x, f₁ x) + (∫ x, f₂ x) + (∫ x, f₃ x) :=
  (integral_add (h₁.add h₂) h₃).trans (congrArg (· + _) (integral_add h₁ h₂))
private def Decaying1 (φ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 φ ∧ Integrable φ ∧ Integrable (deriv φ) ∧
    Tendsto φ atBot (𝓝 0) ∧ Tendsto φ atTop (𝓝 0)
private theorem props_of_norm_le_sech {f : ℝ → ℂ} (hcd : ContDiff ℝ 1 f) {C₀ C₁ : ℝ}
    (h0 : ∀ x : ℝ, ‖f x‖ ≤ C₀ * sech x) (h1 : ∀ x : ℝ, ‖deriv f x‖ ≤ C₁ * sech x) :
    Decaying1 f :=
  ⟨hcd, (integrable_sech.const_mul C₀).mono' hcd.continuous.aestronglyMeasurable (.of_forall h0),
    (integrable_sech.const_mul C₁).mono' (hcd.continuous_deriv le_rfl).aestronglyMeasurable
      (.of_forall h1), squeeze_zero_norm h0 (by simpa using Real.tendsto_sech_atBot.const_mul C₀),
    squeeze_zero_norm h0 (by simpa using Real.tendsto_sech_atTop.const_mul C₀)⟩

private theorem integral_mul_darboux_step (c : ℝ) (hc : 0 ≤ c) {φ ψ : ℝ → ℂ} (hφ : Decaying1 φ)
    (hψ : ContDiff ℝ 1 ψ) {C₀ C₁ : ℝ} (hψ_bd : ∀ x : ℝ, ‖ψ x‖ ≤ C₀)
    (hψ'_bd : ∀ x : ℝ, ‖deriv ψ x‖ ≤ C₁) :
    Integrable (fun x : ℝ ↦ φ x * (deriv ψ x - (c : ℂ) * (Real.tanh x : ℂ) * ψ x)) ∧
      (∫ x : ℝ, φ x * (deriv ψ x - (c : ℂ) * (Real.tanh x : ℂ) * ψ x)) =
        ∫ x : ℝ, (-deriv φ x - (c : ℂ) * (Real.tanh x : ℂ) * φ x) * ψ x := by
  rcases hφ with ⟨hφ_cd, hφ_int, hφ'_int, hφ_bot, hφ_top⟩
  have htc : Continuous (fun x : ℝ ↦ (Real.tanh x : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_tanh
  have hct_bd : ∀ x : ℝ, ‖(c : ℂ) * (Real.tanh x : ℂ)‖ ≤ c := fun x ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    exact mul_le_of_le_one_right hc (norm_tanh_C x)
  have hi_L : Integrable (fun x : ℝ ↦ φ x * (deriv ψ x - (c : ℂ) * (Real.tanh x : ℂ) * ψ x)) :=
    integrable_mul_of_bounded hφ_int ((hψ.continuous_deriv le_rfl).sub
      ((continuous_const.mul htc).mul hψ.continuous)) (C := C₁ + c * C₀) fun x ↦ by
        have h1 : ‖(c : ℂ) * (Real.tanh x : ℂ) * ψ x‖ ≤ c * C₀ :=
          (norm_mul _ _).trans_le (mul_le_mul (hct_bd x) (hψ_bd x) (norm_nonneg _) hc)
        linarith [norm_sub_le (deriv ψ x) ((c : ℂ) * (Real.tanh x : ℂ) * ψ x), hψ'_bd x]
  have hi_adj : Integrable (fun x : ℝ ↦ -deriv φ x - (c : ℂ) * (Real.tanh x : ℂ) * φ x) :=
    hφ'_int.neg.sub <| (show (fun x : ℝ ↦ (c : ℂ) * (Real.tanh x : ℂ) * φ x) =
      fun x : ℝ ↦ φ x * ((c : ℂ) * (Real.tanh x : ℂ)) by ext x; ring) ▸
      integrable_mul_of_bounded hφ_int (continuous_const.mul htc) hct_bd
  have hi_R : Integrable (fun x : ℝ ↦ (-deriv φ x - (c : ℂ) * (Real.tanh x : ℂ) * φ x) * ψ x) :=
    by simpa [mul_comm] using integrable_mul_of_bounded hi_adj hψ.continuous hψ_bd
  have hlim : ∀ {l : Filter ℝ}, Tendsto φ l (𝓝 0) → Tendsto (fun x : ℝ ↦ φ x * ψ x) l (𝓝 0) :=
    fun hl ↦ squeeze_zero_norm (fun x ↦ (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hψ_bd x) (norm_nonneg _))) (by simpa using hl.norm.mul_const C₀)
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y ↦ φ y * ψ y)
      (φ x * (deriv ψ x - (c : ℂ) * (Real.tanh x : ℂ) * ψ x) -
        (-deriv φ x - (c : ℂ) * (Real.tanh x : ℂ) * φ x) * ψ x) x := fun x ↦ by
    convert ((hφ_cd.differentiable one_ne_zero x).hasDerivAt).mul
      ((hψ.differentiable one_ne_zero x).hasDerivAt) using 1; ring
  have htot :=
    integral_of_hasDerivAt_of_tendsto hderiv (hi_L.sub hi_R) (hlim hφ_bot) (hlim hφ_top)
  rw [integral_sub hi_L hi_R, sub_self] at htot; exact ⟨hi_L, eq_of_sub_eq_zero htot⟩

private theorem integral_mul_darbouxD2_eq {φ ψ : ℝ → ℂ} (hφ : Decaying1 φ) (hψ : ContDiff ℝ 1 ψ)
    {C₀ C₁ : ℝ} (hψ_bd : ∀ x : ℝ, ‖ψ x‖ ≤ C₀) (hψ'_bd : ∀ x : ℝ, ‖deriv ψ x‖ ≤ C₁) :
    Integrable (fun x : ℝ ↦ φ x * darbouxD2 ψ x) ∧
      (∫ x : ℝ, φ x * darbouxD2 ψ x) = ∫ x : ℝ, darbouxD2Adj φ x * ψ x := by
  simpa only [darbouxD2_apply, darbouxD2Adj_apply, Complex.ofReal_ofNat] using
    integral_mul_darboux_step 2 zero_le_two hφ hψ hψ_bd hψ'_bd
private theorem integral_mul_darbouxD1_eq {φ ψ : ℝ → ℂ} (hφ : Decaying1 φ) (hψ : ContDiff ℝ 1 ψ)
    {C₀ C₁ : ℝ} (hψ_bd : ∀ x : ℝ, ‖ψ x‖ ≤ C₀) (hψ'_bd : ∀ x : ℝ, ‖deriv ψ x‖ ≤ C₁) :
    Integrable (fun x : ℝ ↦ φ x * darbouxD1 ψ x) ∧
      (∫ x : ℝ, φ x * darbouxD1 ψ x) = ∫ x : ℝ, darbouxD1Adj φ x * ψ x := by
  simpa only [darbouxD1_apply, darbouxD1Adj_apply, Complex.ofReal_one, one_mul] using
    integral_mul_darboux_step 1 zero_le_one hφ hψ hψ_bd hψ'_bd

private theorem planeWave_props (q : ℝ) :
    let eq : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (q : ℂ) * (y : ℂ))
    ContDiff ℝ 2 eq ∧ (∀ x : ℝ, ‖eq x‖ = 1) ∧ (∀ x : ℝ, ‖deriv eq x‖ = |q|) ∧
      ContDiff ℝ 1 (darbouxD1 eq) ∧ (∀ x : ℝ, ‖darbouxD1 eq x‖ ≤ |q| + 1) ∧
      (∀ x : ℝ, ‖deriv (darbouxD1 eq) x‖ ≤ q ^ 2 + 1 + |q|) := by
  intro eq
  have heq_cd : ContDiff ℝ 2 eq :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have heq_norm : ∀ x : ℝ, ‖eq x‖ = 1 := fun x ↦ by
    rw [show eq x = Complex.exp (((q * x : ℝ) : ℂ) * Complex.I) by
      dsimp only [eq]; congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hd1_all : ∀ x : ℝ, HasDerivAt eq (Complex.I * (q : ℂ) * eq x) x := fun x ↦ by
    simpa [eq, mul_comm] using (((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * q)).cexp
  have hd1_norm : ∀ x : ℝ, ‖deriv eq x‖ = |q| := fun x ↦ by rw [(hd1_all x).deriv]; simp [heq_norm]
  have hD1_cd : ContDiff ℝ 1 (darbouxD1 eq) := darbouxD1_def ▸ (heq_cd.iterate_deriv' 1 1).sub
    ((Complex.ofRealCLM.contDiff.comp Real.contDiff_tanh).mul (heq_cd.of_le one_le_two))
  refine ⟨heq_cd, heq_norm, hd1_norm, hD1_cd, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [darbouxD1_apply]
    have h2 : ‖(Real.tanh x : ℂ) * eq x‖ ≤ 1 := by
      rw [norm_mul, heq_norm x, mul_one]; exact norm_tanh_C x
    linarith [norm_sub_le (deriv eq x) ((Real.tanh x : ℂ) * eq x), hd1_norm x]
  · have hd2 : HasDerivAt (deriv eq) (-(q ^ 2 : ℂ) * eq x) x := by
      rw [show deriv eq = fun y ↦ Complex.I * (q : ℂ) * eq y from
        funext fun y ↦ (hd1_all y).deriv]
      convert (hd1_all x).const_mul (Complex.I * (q : ℂ)) using 1
      ring_nf; simp only [Complex.I_sq]; ring
    have ht_d : HasDerivAt (fun y : ℝ ↦ (Real.tanh y : ℂ)) ((sech x ^ 2 : ℝ) : ℂ) x :=
      (Real.hasDerivAt_tanh_sech_sq x).ofReal_comp
    have hD1_d : HasDerivAt (darbouxD1 eq) (-(q ^ 2 : ℂ) * eq x -
        (((sech x ^ 2 : ℝ) : ℂ) * eq x + (Real.tanh x : ℂ) * (Complex.I * (q : ℂ) * eq x))) x :=
      darbouxD1_def ▸ hd2.sub (ht_d.mul (hd1_all x))
    rw [hD1_d.deriv]
    have hn1 : ‖-(q ^ 2 : ℂ) * eq x‖ = q ^ 2 := by simp [Complex.norm_real, heq_norm x]
    have hn2 : ‖((sech x ^ 2 : ℝ) : ℂ) * eq x‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), heq_norm x, mul_one]
      exact Real.sech_sq_le_one x
    have hn3 : ‖(Real.tanh x : ℂ) * (Complex.I * (q : ℂ) * eq x)‖ ≤ |q| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, heq_norm x, one_mul, mul_one]
      exact mul_le_of_le_one_left (abs_nonneg q) (Real.abs_tanh_le_one x)
    linarith [norm_sub_le (-(q ^ 2 : ℂ) * eq x) (((sech x ^ 2 : ℝ) : ℂ) * eq x +
        (Real.tanh x : ℂ) * (Complex.I * (q : ℂ) * eq x)),
      norm_add_le (((sech x ^ 2 : ℝ) : ℂ) * eq x) ((Real.tanh x : ℂ) * (Complex.I * q * eq x))]

private theorem norm_etaZero_le (x : ℝ) : ‖(etaZero x : ℂ)‖ ≤ Real.sqrt 3 / 2 * sech x := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by rw [etaZero_apply]; positivity), etaZero_apply]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [Real.sech_sq_le_one x, (Real.sech_pos x).le]) (by positivity)
private theorem norm_etaShape_le (x : ℝ) : ‖(etaShape x : ℂ)‖ ≤ Real.sqrt (3 / 2) * sech x := by
  rw [Complex.norm_real, Real.norm_eq_abs, etaShape_eq_tanh_mul_sech, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sech_pos x).le]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_tanh_le_one x)) (Real.sech_pos x).le

private theorem etaZero_complex_props : Decaying1 (fun x : ℝ ↦ (etaZero x : ℂ)) := by
  refine props_of_norm_le_sech (Complex.ofRealCLM.contDiff.comp contDiff_etaZero)
    (C₀ := Real.sqrt 3 / 2) (C₁ := Real.sqrt 3) norm_etaZero_le fun x ↦ ?_
  have hreal : HasDerivAt etaZero (-(Real.sqrt 3 * Real.tanh x * sech x ^ 2)) x := by
    rw [etaZero_def]
    convert (((Real.hasDerivAt_sech x).pow 2).const_mul (Real.sqrt 3 / 2)) using 1; ring
  rw [(hreal.ofReal_comp).deriv, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg 3), abs_of_nonneg (sq_nonneg (sech x)), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity)
    (Real.abs_tanh_le_one x)).trans (by nlinarith [Real.sech_sq_le_one x, (Real.sech_pos x).le]))
    (Real.sqrt_nonneg 3)

private theorem etaShape_complex_props : Decaying1 (fun x : ℝ ↦ (etaShape x : ℂ)) := by
  refine props_of_norm_le_sech (Complex.ofRealCLM.contDiff.comp contDiff_etaShape)
    (C₀ := Real.sqrt (3 / 2)) (C₁ := 2 * Real.sqrt (3 / 2)) norm_etaShape_le fun x ↦ ?_
  have hreal : HasDerivAt etaShape
      (Real.sqrt (3 / 2) * (sech x ^ 3 - Real.tanh x ^ 2 * sech x)) x := by
    rw [show etaShape = fun y ↦ Real.sqrt (3 / 2) * (Real.tanh y * sech y) by
      ext y; rw [etaShape_eq_tanh_mul_sech]; ring]
    convert (((Real.hasDerivAt_tanh_sech_sq x).mul (Real.hasDerivAt_sech x)).const_mul
        (Real.sqrt (3 / 2))) using 1; ring
  rw [(hreal.ofReal_comp).deriv, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : |sech x ^ 3 - Real.tanh x ^ 2 * sech x| ≤ 2 * sech x := (abs_sub _ _).trans <| by
    rw [abs_of_nonneg (pow_nonneg (Real.sech_pos x).le 3),
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.sech_pos x).le)]
    have h3 : sech x ^ 3 ≤ sech x := by nlinarith [(Real.sech_pos x).le, Real.sech_sq_le_one x]
    have ht2 : Real.tanh x ^ 2 ≤ 1 := by
      linarith [Real.one_sub_tanh_sq_eq_sech_sq x, sq_nonneg (sech x)]
    linarith [mul_le_mul_of_nonneg_right ht2 (Real.sech_pos x).le]
  linarith [mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (3 / 2))]

private theorem darbouxD2Adj_etaShape_complex_props :
    Decaying1 (darbouxD2Adj (fun x : ℝ ↦ (etaShape x : ℂ))) := by
  rw [show darbouxD2Adj (fun x : ℝ ↦ (etaShape x : ℂ)) =
      fun x : ℝ ↦ -(Real.sqrt (3 / 2) : ℂ) * (sech x : ℂ) from funext darbouxD2Adj_etaShape]
  refine props_of_norm_le_sech
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_sech))
    (C₀ := Real.sqrt (3 / 2)) (C₁ := Real.sqrt (3 / 2)) (fun x ↦ ?_) fun x ↦ ?_
  · rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sech_pos x).le]
  · rw [(((Real.hasDerivAt_sech x).ofReal_comp).const_mul (-(Real.sqrt (3 / 2) : ℂ))).deriv]
    rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (Real.sech_pos x).le]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Real.sech_pos x).le (Real.abs_tanh_le_one x)) (Real.sqrt_nonneg _)

private theorem etaRad_mul_eq (φ : ℝ → ℂ) (q : ℝ) :
    (fun x : ℝ ↦ φ x * etaRad q x) = fun x : ℝ ↦
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)⁻¹ * (φ x * darbouxD2 (darbouxD1
        (fun y ↦ Complex.exp (Complex.I * (q : ℂ) * (y : ℂ)))) x) := by
  ext x; rw [etaRad_eq_darbouxD2_darbouxD1]; ring
private theorem etaZero_mul_etaRad_pair (q : ℝ) :
    Integrable (fun x : ℝ ↦ (etaZero x : ℂ) * etaRad q x) ∧
      (∫ x : ℝ, (etaZero x : ℂ) * etaRad q x) = 0 := by
  rcases planeWave_props q with ⟨_, _, _, hD1_cd, hD1_bd, hD1'_bd⟩
  have hibp := integral_mul_darbouxD2_eq etaZero_complex_props hD1_cd hD1_bd hD1'_bd
  refine ⟨etaRad_mul_eq _ q ▸ hibp.1.const_mul _, ?_⟩
  rw [etaRad_mul_eq, integral_const_mul, hibp.2]
  simp only [darbouxD2Adj_etaZero, zero_mul, integral_zero, mul_zero]
theorem integrable_etaZero_mul_etaRad (q : ℝ) :
    Integrable (fun x : ℝ ↦ (etaZero x : ℂ) * etaRad q x) := (etaZero_mul_etaRad_pair q).1
theorem integral_etaZero_mul_etaRad (q : ℝ) :
    (∫ x : ℝ, (etaZero x : ℂ) * etaRad q x) = 0 := (etaZero_mul_etaRad_pair q).2
theorem integral_etaZero_mul_conj_etaRad (q : ℝ) :
    (∫ x : ℝ, (etaZero x : ℂ) * starRingEnd ℂ (etaRad q x)) = 0 := by
  rw [show (fun x : ℝ ↦ (etaZero x : ℂ) * starRingEnd ℂ (etaRad q x)) =
    fun x : ℝ ↦ (etaZero x : ℂ) * etaRad (-q) x by ext x; rw [etaRad_neg_eq_conj]]
  exact integral_etaZero_mul_etaRad (-q)

private theorem etaShape_mul_etaRad_pair (q : ℝ) :
    Integrable (fun x : ℝ ↦ (etaShape x : ℂ) * etaRad q x) ∧
      (∫ x : ℝ, (etaShape x : ℂ) * etaRad q x) = 0 := by
  rcases planeWave_props q with ⟨heq_cd, heq_bd, heq'_bd, hD1_cd, hD1_bd, hD1'_bd⟩
  have hibp2 := integral_mul_darbouxD2_eq etaShape_complex_props hD1_cd hD1_bd hD1'_bd
  have hibp1 := integral_mul_darbouxD1_eq darbouxD2Adj_etaShape_complex_props
    (heq_cd.of_le one_le_two) (fun x ↦ (heq_bd x).le) (fun x ↦ (heq'_bd x).le)
  refine ⟨etaRad_mul_eq _ q ▸ hibp2.1.const_mul _, ?_⟩
  rw [etaRad_mul_eq, integral_const_mul, hibp2.2, hibp1.2]
  simp only [darbouxD1Adj_darbouxD2Adj_etaShape, zero_mul, integral_zero, mul_zero]
theorem integrable_etaShape_mul_etaRad (q : ℝ) :
    Integrable (fun x : ℝ ↦ (etaShape x : ℂ) * etaRad q x) := (etaShape_mul_etaRad_pair q).1
theorem integral_etaShape_mul_etaRad (q : ℝ) :
    (∫ x : ℝ, (etaShape x : ℂ) * etaRad q x) = 0 := (etaShape_mul_etaRad_pair q).2
theorem integral_etaShape_mul_conj_etaRad (q : ℝ) :
    (∫ x : ℝ, (etaShape x : ℂ) * starRingEnd ℂ (etaRad q x)) = 0 := by
  rw [show (fun x : ℝ ↦ (etaShape x : ℂ) * starRingEnd ℂ (etaRad q x)) =
    fun x : ℝ ↦ (etaShape x : ℂ) * etaRad (-q) x by ext x; rw [etaRad_neg_eq_conj]]
  exact integral_etaShape_mul_etaRad (-q)

/-! ## Continuum Wave Packets and General Perturbation Ansatz -/

/-- Superposition of continuum scattering modes `∫ q, c q * η_q(x)`. -/
noncomputable def radiationField (c : ℝ → ℂ) (x : ℝ) : ℂ := ∫ q : ℝ, c q * etaRad q x
theorem radiationField_def : radiationField = fun c x ↦ ∫ q : ℝ, c q * etaRad q x := by rfl
@[simp] theorem radiationField_apply (c : ℝ → ℂ) (x : ℝ) :
    radiationField c x = ∫ q : ℝ, c q * etaRad q x := by rfl
theorem conj_radiationField_of_conj_symm {c : ℝ → ℂ}
    (hc : ∀ q : ℝ, c (-q) = starRingEnd ℂ (c q)) (x : ℝ) :
    starRingEnd ℂ (radiationField c x) = radiationField c x := by
  rw [radiationField_apply, ← integral_conj, show (fun q : ℝ ↦ starRingEnd ℂ (c q * etaRad q x)) =
      fun q : ℝ ↦ c (-q) * etaRad (-q) x by ext q; rw [map_mul, ← hc q, ← etaRad_neg_eq_conj]]
  exact integral_neg_eq_self (fun q : ℝ ↦ c q * etaRad q x) volume
theorem radiationField_im_eq_zero {c : ℝ → ℂ}
    (hc : ∀ q : ℝ, c (-q) = starRingEnd ℂ (c q)) (x : ℝ) : (radiationField c x).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_radiationField_of_conj_symm hc x)
theorem radiationField_eq_re {c : ℝ → ℂ}
    (hc : ∀ q : ℝ, c (-q) = starRingEnd ℂ (c q)) (x : ℝ) :
    radiationField c x = ((radiationField c x).re : ℂ) :=
  Complex.ext rfl (by simp only [Complex.ofReal_im]; exact radiationField_im_eq_zero hc x)

/-- General linearized field configuration around the centered static kink. -/
noncomputable def kinkPerturbationAnsatz (c₀ c_s : ℝ → ℝ) (c_rad : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (kink x : ℂ) + (c₀ t * etaZero x : ℂ) + (c_s t * etaShape x : ℂ) + radiationField (c_rad t) x
theorem kinkPerturbationAnsatz_def : kinkPerturbationAnsatz = fun c₀ c_s c_rad x t ↦
    (kink x : ℂ) + (c₀ t * etaZero x : ℂ) + (c_s t * etaShape x : ℂ) +
      radiationField (c_rad t) x := by rfl
@[simp] theorem kinkPerturbationAnsatz_apply (c₀ c_s : ℝ → ℝ) (c_rad : ℝ → ℝ → ℂ) (x t : ℝ) :
    kinkPerturbationAnsatz c₀ c_s c_rad x t = (kink x : ℂ) + (c₀ t * etaZero x : ℂ) +
      (c_s t * etaShape x : ℂ) + radiationField (c_rad t) x := by rfl
theorem kinkPerturbationAnsatz_im_eq_zero {c₀ c_s : ℝ → ℝ} {c_rad : ℝ → ℝ → ℂ}
    (hc : ∀ t q : ℝ, c_rad t (-q) = starRingEnd ℂ (c_rad t q)) (x t : ℝ) :
    (kinkPerturbationAnsatz c₀ c_s c_rad x t).im = 0 := by
  simp only [kinkPerturbationAnsatz_apply, Complex.add_im, ← Complex.ofReal_mul,
    Complex.ofReal_im, radiationField_im_eq_zero (hc t) x, add_zero]
theorem kinkPerturbationAnsatz_eq_re {c₀ c_s : ℝ → ℝ} {c_rad : ℝ → ℝ → ℂ}
    (hc : ∀ t q : ℝ, c_rad t (-q) = starRingEnd ℂ (c_rad t q)) (x t : ℝ) :
    kinkPerturbationAnsatz c₀ c_s c_rad x t =
      ((kinkPerturbationAnsatz c₀ c_s c_rad x t).re : ℂ) :=
  Complex.ext rfl
    (by simp only [Complex.ofReal_im]; exact kinkPerturbationAnsatz_im_eq_zero hc x t)

/-! ## Temperate Growth, Schwartz Darboux Operators, and Bochner–Fourier Calculus -/

private theorem poly_iteratedDeriv_tanh :
    ∀ n : ℕ, ∃ P : Polynomial ℝ, ∀ x : ℝ, iteratedDeriv n Real.tanh x = P.eval (Real.tanh x)
  | 0 => ⟨Polynomial.X, fun _ ↦ by simp⟩
  | n + 1 => by
    rcases poly_iteratedDeriv_tanh n with ⟨P, hP⟩
    refine ⟨P.derivative * (1 - Polynomial.X ^ 2), fun x ↦ ?_⟩
    rw [iteratedDeriv_succ, funext hP]
    exact ((P.hasDerivAt (Real.tanh x)).comp x
      ((Real.one_sub_tanh_sq x) ▸ Real.hasDerivAt_tanh x)).deriv.trans (by simp)

private theorem hasTemperateGrowth_tanh_complex :
    (fun x : ℝ ↦ (Real.tanh x : ℂ)).HasTemperateGrowth := by
  refine Complex.hasTemperateGrowth_ofReal.comp ⟨Real.contDiff_tanh, fun n ↦ ⟨0, ?_⟩⟩
  rcases poly_iteratedDeriv_tanh n with ⟨P, hP⟩
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num⟩ (Continuous.abs P.continuous).continuousOn
  exact ⟨|P.eval x₀|, fun x ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hP x, Real.norm_eq_abs, pow_zero, mul_one]
    exact hx₀ (abs_le.mp (Real.abs_tanh_le_one x))⟩

private theorem hasTemperateGrowth_inv_sqrt_quartic_complex :
    (fun q : ℝ ↦ ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℝ) : ℂ)⁻¹).HasTemperateGrowth := by
  have h1 := Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-(1 / 2 : ℝ))
  have h2 : (fun q : ℝ ↦ (1 + (1 / 2 * q) ^ 2) ^ (-(1 / 2 : ℝ))).HasTemperateGrowth := by
    convert h1.comp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth using 2
    simp [Real.norm_eq_abs, mul_pow, sq_abs]
  rw [show (fun q : ℝ ↦ ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℝ) : ℂ)⁻¹) = fun q : ℝ ↦
      (((1 / 2 : ℝ) * ((1 + ‖q‖ ^ 2) ^ (-(1 / 2 : ℝ)) *
        (1 + (1 / 2 * q) ^ 2) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) by
    ext q; rw [← Complex.ofReal_inv]; congr 1
    have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [Real.sqrt_mul (by positivity), mul_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_neg (by positivity), ← Real.rpow_neg (by positivity),
      show q ^ 2 + 4 = 4 * (1 + (1 / 2 * q) ^ 2) by ring, Real.mul_rpow (by norm_num)
        (by positivity), h4]; simp only [Real.norm_eq_abs, sq_abs]; rw [add_comm (q ^ 2) 1]; ring]
  exact Complex.hasTemperateGrowth_ofReal.comp
    ((Function.HasTemperateGrowth.const (1 / 2 : ℝ)).mul (h1.mul h2))

private noncomputable def rpowPiNegHalf : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
private noncomputable def rpowPiHalf : ℝ := (2 * Real.pi) ^ (1 / 2 : ℝ)
private theorem rpowPi_mul : rpowPiHalf * rpowPiNegHalf = 1 := by
  rw [rpowPiHalf, rpowPiNegHalf, ← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]; norm_num
private theorem rpowPi_sq_C : (rpowPiHalf : ℂ) * (rpowPiHalf : ℂ) = (2 * Real.pi : ℂ) := by
  rw [rpowPiHalf, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]; norm_num
private noncomputable def scaleInvPiCLE : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero (by positivity)))
private noncomputable def negS : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ))
private theorem negS_apply (φ : 𝓢(ℝ, ℂ)) (x : ℝ) : negS φ x = φ (-x) := rfl
private noncomputable def bochnerFourierSCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (rpowPiNegHalf : ℂ) • ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleInvPiCLE).comp
    (SchwartzMap.fourierTransformCLM ℂ))
private theorem bochnerFourierSCLM_apply (φ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    bochnerFourierSCLM φ ξ = bochnerFourier (φ : ℝ → ℂ) ξ := by
  rw [bochnerFourier_eq_smul_fourier, Module.finrank_self, Nat.cast_one, Complex.real_smul,
    ← SchwartzMap.fourier_coe]
  simp only [bochnerFourierSCLM, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, scaleInvPiCLE,
    ContinuousLinearEquiv.smulLeft_apply_apply, SchwartzMap.fourierTransformCLM_apply,
    smul_eq_mul, rpowPiNegHalf]; rfl
private noncomputable def bochnerFourierInvSCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  negS.comp bochnerFourierSCLM
private theorem bochnerFourierInvSCLM_apply (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    bochnerFourierInvSCLM φ x = bochnerFourierInv (φ : ℝ → ℂ) x := by
  rw [bochnerFourierInvSCLM, ContinuousLinearMap.coe_comp, Function.comp_apply, negS_apply,
    bochnerFourierSCLM_apply, bochnerFourierInv_eq_bochnerFourier_neg]
private theorem bochnerFourierSCLM_bochnerFourierInvSCLM (φ : 𝓢(ℝ, ℂ)) :
    bochnerFourierSCLM (bochnerFourierInvSCLM φ) = φ := by
  ext x; rw [bochnerFourierSCLM_apply,
    show (bochnerFourierInvSCLM φ : ℝ → ℂ) = fun ξ ↦ bochnerFourier (φ : ℝ → ℂ) (-ξ) from
      funext fun ξ ↦ by rw [bochnerFourierInvSCLM_apply, bochnerFourierInv_eq_bochnerFourier_neg]]
  exact Lp.bochnerFourier_bochnerFourier_neg_schwartz φ x
private theorem bochnerFourierInvSCLM_bochnerFourierSCLM (φ : 𝓢(ℝ, ℂ)) :
    bochnerFourierInvSCLM (bochnerFourierSCLM φ) = φ := by
  have hneg : bochnerFourierInvSCLM (negS φ) = bochnerFourierSCLM φ := by
    ext x; rw [bochnerFourierInvSCLM_apply, bochnerFourierSCLM_apply, bochnerFourierInv_def,
      bochnerFourier_def]; congr 1
    rw [← integral_neg_eq_self _ volume]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; simp [negS_apply])
  have h2 := congrArg negS (bochnerFourierSCLM_bochnerFourierInvSCLM (negS φ))
  rw [hneg] at h2; exact h2.trans (by ext x; simp [negS_apply])
private theorem bochnerFourierInvSCLM_mul_rpowPiHalf (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (rpowPiHalf : ℂ) * bochnerFourierInvSCLM φ x =
      ∫ q : ℝ, φ q * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by
  rw [bochnerFourierInvSCLM_apply, bochnerFourierInv_apply, Module.finrank_self, Nat.cast_one,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← rpowPiNegHalf, rpowPi_mul,
    Complex.ofReal_one, one_mul]
  exact integral_congr_ae (.of_forall fun q ↦ by
    dsimp only; rw [smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm]; congr 2; push_cast
    ring)

private noncomputable def mulQS : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun q : ℝ ↦ (q : ℂ))
private theorem mulQS_apply (φ : 𝓢(ℝ, ℂ)) (q : ℝ) : mulQS φ q = (q : ℂ) * φ q :=
  SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal φ q

private theorem bochnerFourier_deriv (φ : 𝓢(ℝ, ℂ)) (q : ℝ) :
    bochnerFourier (SchwartzMap.derivCLM ℂ ℂ φ : ℝ → ℂ) q =
      Complex.I * (q : ℂ) * bochnerFourier (φ : ℝ → ℂ) q := by
  have hline : LineDeriv.lineDerivOp (1 : ℝ) φ = SchwartzMap.derivCLM ℂ ℂ φ := by
    ext x; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]; rfl
  have hF := SchwartzMap.fourier_lineDerivOp_eq φ (1 : ℝ); rw [hline] at hF
  have hval := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g ((2 * Real.pi)⁻¹ * q)) hF
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply
    (Function.hasTemperateGrowth_inner_left (1 : ℝ)), SchwartzMap.fourier_coe] at hval
  rw [bochnerFourier_eq_smul_fourier, bochnerFourier_eq_smul_fourier, Module.finrank_self,
    Nat.cast_one, Complex.real_smul, Complex.real_smul,
    show (2 * Real.pi : ℝ)⁻¹ • q = (2 * Real.pi)⁻¹ * q by rfl, hval]
  simp only [RCLike.inner_apply, conj_trivial, Complex.real_smul, smul_eq_mul]
  have hpi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
  push_cast; field_simp [hpi]

private theorem derivCLM_bochnerFourierInvSCLM (φ : 𝓢(ℝ, ℂ)) :
    SchwartzMap.derivCLM ℂ ℂ (bochnerFourierInvSCLM φ) =
      bochnerFourierInvSCLM (Complex.I • mulQS φ) := by
  have hF : bochnerFourierSCLM (SchwartzMap.derivCLM ℂ ℂ (bochnerFourierInvSCLM φ)) =
      Complex.I • mulQS φ := by
    ext q; rw [bochnerFourierSCLM_apply, bochnerFourier_deriv, ← bochnerFourierSCLM_apply,
      bochnerFourierSCLM_bochnerFourierInvSCLM, smul_apply, smul_eq_mul, mulQS_apply]; ring
  have hinv := congrArg bochnerFourierInvSCLM hF
  rwa [bochnerFourierInvSCLM_bochnerFourierSCLM] at hinv

private noncomputable def darbouxS (a b : ℂ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  a • SchwartzMap.derivCLM ℂ ℂ - b • SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (Real.tanh x : ℂ))
private noncomputable def darbouxD1S := darbouxS 1 1
private noncomputable def darbouxD2S := darbouxS 1 2
private noncomputable def darbouxD1AdjS := darbouxS (-1) 1
private noncomputable def darbouxD2AdjS := darbouxS (-1) 2
private theorem darbouxS_apply (a b : ℂ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    darbouxS a b f x = a * deriv (f : ℝ → ℂ) x - b * (Real.tanh x : ℂ) * f x := by
  simp only [darbouxS, sub_apply, smul_apply, SchwartzMap.derivCLM_apply,
    SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_tanh_complex, smul_eq_mul, mul_assoc]
private theorem darbouxD1S_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    darbouxD1S f x = darbouxD1 (f : ℝ → ℂ) x := by
  rw [darbouxD1S, darbouxS_apply, darbouxD1_apply]; ring
private theorem darbouxD2S_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    darbouxD2S f x = darbouxD2 (f : ℝ → ℂ) x := by
  rw [darbouxD2S, darbouxS_apply, darbouxD2_apply]; ring
private theorem darbouxD1AdjS_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    darbouxD1AdjS f x = darbouxD1Adj (f : ℝ → ℂ) x := by
  rw [darbouxD1AdjS, darbouxS_apply, darbouxD1Adj_apply]; ring
private theorem darbouxD2AdjS_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    darbouxD2AdjS f x = darbouxD2Adj (f : ℝ → ℂ) x := by
  rw [darbouxD2AdjS, darbouxS_apply, darbouxD2Adj_apply]; ring
private noncomputable def deriv2S (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ f)
private noncomputable def deriv4S (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := deriv2S (deriv2S f)

private theorem darbouxD1AdjS_darbouxD2AdjS_darbouxD2S_darbouxD1S (G : 𝓢(ℝ, ℂ)) :
    darbouxD1AdjS (darbouxD2AdjS (darbouxD2S (darbouxD1S G))) =
      deriv4S G - (5 : ℂ) • deriv2S G + (4 : ℂ) • G := by
  ext x; rw [darbouxD1AdjS_apply, funext (darbouxD2AdjS_apply _), funext (darbouxD2S_apply _),
    funext (darbouxD1S_apply _),
    darbouxD1Adj_darbouxD2Adj_darbouxD2_darbouxD1_eq ((G.smooth ⊤).of_le (by simp)) x]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, deriv4S, deriv2S,
    SchwartzMap.derivCLM_apply]; rfl

private theorem bochnerFourier_deriv2S (f : 𝓢(ℝ, ℂ)) (q : ℝ) :
    bochnerFourier (deriv2S f : ℝ → ℂ) q = -(q : ℂ) ^ 2 * bochnerFourier (f : ℝ → ℂ) q := by
  rw [deriv2S, bochnerFourier_deriv, bochnerFourier_deriv]
  linear_combination (q : ℂ) ^ 2 * bochnerFourier (f : ℝ → ℂ) q * Complex.I_mul_I

private theorem bochnerFourier_quarticPoly (G : 𝓢(ℝ, ℂ)) (q : ℝ) :
    bochnerFourier (((deriv4S G - (5 : ℂ) • deriv2S G + (4 : ℂ) • G : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) q =
      ((q ^ 2 + 1) * (q ^ 2 + 4) : ℂ) * bochnerFourier (G : ℝ → ℂ) q := by
  rw [← bochnerFourierSCLM_apply, map_add, map_sub, map_smul, map_smul]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, bochnerFourierSCLM_apply, deriv4S,
    bochnerFourier_deriv2S]; ring

private noncomputable def radiationPotentialS (c : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (rpowPiHalf : ℂ) • bochnerFourierInvSCLM (SchwartzMap.smulLeftCLM ℂ
    (fun q : ℝ ↦ ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℝ) : ℂ)⁻¹) c)
private noncomputable def radiationFieldS (c : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  darbouxD2S (darbouxD1S (radiationPotentialS c))

private theorem integrable_mul_planeWave (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Integrable (fun q : ℝ ↦ φ q * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) := by
  refine integrable_mul_of_bounded φ.integrable (Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)) (C := 1) fun q ↦ ?_
  rw [show Complex.I * (q : ℂ) * (x : ℂ) = ((q * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private theorem radiationFieldS_apply (c : 𝓢(ℝ, ℂ)) (x : ℝ) :
    radiationFieldS c x = radiationField (c : ℝ → ℂ) x := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ
    (fun q : ℝ ↦ ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℝ) : ℂ)⁻¹) c
  let G : 𝓢(ℝ, ℂ) := radiationPotentialS c
  let mulQ : 𝓢(ℝ, ℂ) := mulQS g; let mulQ2 : 𝓢(ℝ, ℂ) := mulQS mulQ
  have hG1S : SchwartzMap.derivCLM ℂ ℂ G =
      (rpowPiHalf : ℂ) • bochnerFourierInvSCLM (Complex.I • mulQ) := by
    change SchwartzMap.derivCLM ℂ ℂ ((rpowPiHalf : ℂ) • bochnerFourierInvSCLM g) = _
    rw [map_smul, derivCLM_bochnerFourierInvSCLM]
  have hG2S : deriv2S G = (rpowPiHalf : ℂ) • bochnerFourierInvSCLM (-mulQ2) := by
    rw [deriv2S, hG1S, map_smul, derivCLM_bochnerFourierInvSCLM]; congr 2; ext q
    simp only [neg_apply, smul_apply, smul_eq_mul, mulQ2, mulQ, mulQS_apply]
    linear_combination g q * (q : ℂ) ^ 2 * Complex.I_mul_I
  rw [radiationFieldS, darbouxD2S_apply, funext (darbouxD1S_apply G),
    darbouxD2_darbouxD1_eq ((G.smooth ⊤).of_le (by simp)) x,
    show deriv (deriv (G : ℝ → ℂ)) x = deriv2S G x from rfl, hG2S,
    show deriv (G : ℝ → ℂ) x = SchwartzMap.derivCLM ℂ ℂ G x from rfl, hG1S,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    bochnerFourierInvSCLM_mul_rpowPiHalf, bochnerFourierInvSCLM_mul_rpowPiHalf,
    show G x = ∫ q : ℝ, g q * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) from
      bochnerFourierInvSCLM_mul_rpowPiHalf g x, sub_eq_add_neg, ← neg_mul,
    ← integral_const_mul (-(3 * (Real.tanh x : ℂ))),
    ← integral_const_mul ((3 * Real.tanh x ^ 2 - 1 : ℝ) : ℂ),
    ← integral_add3 (integrable_mul_planeWave (-mulQ2) x)
      ((integrable_mul_planeWave (Complex.I • mulQ) x).const_mul _)
      ((integrable_mul_planeWave g x).const_mul _), radiationField_apply]
  refine integral_congr_ae (.of_forall fun q ↦ ?_); dsimp only
  have hgq : g q = c q / (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) := by
    simp only [g, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_inv_sqrt_quartic_complex,
      smul_eq_mul, div_eq_inv_mul]
  simp only [neg_apply, smul_apply, smul_eq_mul, mulQ2, mulQ, mulQS_apply, etaRad_apply, hgq,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_one]; ring

private theorem bochnerFourier_radiationPotentialS (c : 𝓢(ℝ, ℂ)) (q : ℝ) :
    bochnerFourier (radiationPotentialS c : ℝ → ℂ) q =
      (rpowPiHalf : ℂ) * (c q / (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)) := by
  rw [radiationPotentialS, ← bochnerFourierSCLM_apply, map_smul,
    bochnerFourierSCLM_bochnerFourierInvSCLM]
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply
    hasTemperateGrowth_inv_sqrt_quartic_complex, smul_eq_mul, div_eq_inv_mul]

private theorem schwartz_decaying1 (u : 𝓢(ℝ, ℂ)) : Decaying1 (u : ℝ → ℂ) :=
  ⟨(u.smooth ⊤).of_le (by simp), u.integrable, (SchwartzMap.derivCLM ℂ ℂ u).integrable,
    (SchwartzMap.tendsto_cocompact u).mono_left atBot_le_cocompact,
    (SchwartzMap.tendsto_cocompact u).mono_left atTop_le_cocompact⟩
private theorem schwartz_norm_le (v : 𝓢(ℝ, ℂ)) (x : ℝ) : ‖v x‖ ≤ SchwartzMap.seminorm ℂ 0 0 v := by
  simpa using SchwartzMap.le_seminorm' ℂ 0 0 v x
private theorem integral_mul_darbouxD2_schwartz_right {φ : ℝ → ℂ} (hφ : Decaying1 φ)
    (v : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, φ x * darbouxD2 (v : ℝ → ℂ) x) = ∫ x : ℝ, darbouxD2Adj φ x * v x :=
  (integral_mul_darbouxD2_eq hφ ((v.smooth ⊤).of_le (by simp))
    (schwartz_norm_le v) (schwartz_norm_le (SchwartzMap.derivCLM ℂ ℂ v))).2
private theorem integral_mul_darbouxD1_schwartz_right {φ : ℝ → ℂ} (hφ : Decaying1 φ)
    (v : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, φ x * darbouxD1 (v : ℝ → ℂ) x) = ∫ x : ℝ, darbouxD1Adj φ x * v x :=
  (integral_mul_darbouxD1_eq hφ ((v.smooth ⊤).of_le (by simp))
    (schwartz_norm_le v) (schwartz_norm_le (SchwartzMap.derivCLM ℂ ℂ v))).2

/-! ## Schwartz Plancherel Isometry and Delta-Orthogonality -/

theorem integrable_radiationField_schwartz (c : SchwartzMap ℝ ℂ) : Integrable (radiationField c) :=
  (show radiationField (c : ℝ → ℂ) = radiationFieldS c from
    funext fun x ↦ (radiationFieldS_apply c x).symm) ▸ (radiationFieldS c).integrable

/-- Schwartz radiation wave packets are `C²` (indeed Schwartz) in space `x`. -/
theorem contDiff_radiationField (c : SchwartzMap ℝ ℂ) :
    ContDiff ℝ 2 (radiationField (c : ℝ → ℂ)) :=
  (show radiationField (c : ℝ → ℂ) = radiationFieldS c from
    funext fun x ↦ (radiationFieldS_apply c x).symm) ▸
    ((radiationFieldS c).smooth ⊤).of_le (by simp)

/-- Action of the linearized kink operator `L_K` on a Schwartz radiation wave packet:
`L_K (∫ dq c_q η_q) = ∫ dq ω_q^2 c_q η_q`. -/
theorem kinkLinearOpC_radiationField (c : SchwartzMap ℝ ℂ) (x : ℝ) :
    kinkLinearOpC (radiationField (c : ℝ → ℂ)) x =
      radiationField (fun q ↦ ((omegaRad q ^ 2 : ℝ) : ℂ) * c q) x := by
  have htg : (fun q : ℝ ↦ ((omegaRad q ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by
    rw [show (fun q : ℝ ↦ ((omegaRad q ^ 2 : ℝ) : ℂ)) = fun q : ℝ ↦ (q : ℂ) ^ 2 + 4 from
      funext fun q ↦ by rw [omegaRad_sq]; push_cast; ring]
    exact (Complex.hasTemperateGrowth_ofReal.pow 2).add (Function.HasTemperateGrowth.const 4)
  let mw : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun q : ℝ ↦ ((omegaRad q ^ 2 : ℝ) : ℂ)) c
  have hmw : (mw : ℝ → ℂ) = fun q ↦ ((omegaRad q ^ 2 : ℝ) : ℂ) * c q :=
    funext fun q ↦ SchwartzMap.smulLeftCLM_apply_apply htg c q
  let G : 𝓢(ℝ, ℂ) := radiationPotentialS c; let H : 𝓢(ℝ, ℂ) := -deriv2S G + (4 : ℂ) • G
  have hHF : bochnerFourierSCLM H = bochnerFourierSCLM (radiationPotentialS mw) := by
    ext q; dsimp only [H]
    rw [map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply, smul_eq_mul,
      bochnerFourierSCLM_apply, bochnerFourierSCLM_apply, bochnerFourierSCLM_apply,
      bochnerFourier_deriv2S, bochnerFourier_radiationPotentialS c q,
      bochnerFourier_radiationPotentialS mw q, hmw]
    dsimp only; rw [omegaRad_sq]; push_cast; ring
  have hH_eq : H = radiationPotentialS mw := by
    have h := congrArg bochnerFourierInvSCLM hHF
    rwa [bochnerFourierInvSCLM_bochnerFourierSCLM, bochnerFourierInvSCLM_bochnerFourierSCLM] at h
  have hAdj : darbouxD2Adj (radiationFieldS c : ℝ → ℂ) = (darbouxD1S H : ℝ → ℂ) := by
    ext y; rw [radiationFieldS, funext (darbouxD2S_apply _),
      darbouxD2Adj_darbouxD2_eq (((darbouxD1S G).smooth ⊤).of_le (by simp)) y,
      funext (darbouxD1S_apply G), funext fun z ↦ darbouxD1Adj_darbouxD1_eq
        ((G.smooth ⊤).of_le (by simp)) z, show (fun z : ℝ ↦ -deriv (deriv (G : ℝ → ℂ)) z + G z) =
        (-deriv2S G + G : 𝓢(ℝ, ℂ)) from rfl, ← darbouxD1S_apply, ← darbouxD1S_apply]
    change (darbouxD1S (-deriv2S G + G) + (3 : ℂ) • darbouxD1S G : 𝓢(ℝ, ℂ)) y = darbouxD1S H y
    rw [← map_smul, ← map_add]; congr 2; ext z
    simp only [H, add_apply, neg_apply, smul_apply, smul_eq_mul]; ring
  rw [show (radiationField (c : ℝ → ℂ)) = (radiationFieldS c : ℝ → ℂ) from
      funext fun y ↦ (radiationFieldS_apply c y).symm,
    ← darbouxD2_darbouxD2Adj_eq_kinkLinearOpC (((radiationFieldS c).smooth ⊤).of_le (by simp)) x,
    hAdj, ← darbouxD2S_apply, hH_eq, ← radiationFieldS, radiationFieldS_apply, hmw]

private noncomputable def conjS (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  f.postcompCLM Complex.conjCLE.toContinuousLinearMap
private theorem conjS_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : conjS f x = starRingEnd ℂ (f x) := rfl
private theorem derivCLM_conjS (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.derivCLM ℂ ℂ (conjS f) = conjS (SchwartzMap.derivCLM ℂ ℂ f) := by
  ext x; exact
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (f.hasDerivAt x)).deriv

private theorem darbouxS_conjS (a b : ℝ) (f : 𝓢(ℝ, ℂ)) :
    darbouxS (a : ℂ) (b : ℂ) (conjS f) = conjS (darbouxS (a : ℂ) (b : ℂ) f) := by
  ext x
  rw [darbouxS_apply, show conjS (darbouxS (a : ℂ) (b : ℂ) f) x =
      starRingEnd ℂ (darbouxS (a : ℂ) (b : ℂ) f x) from rfl, darbouxS_apply,
    show deriv (conjS f : ℝ → ℂ) x = SchwartzMap.derivCLM ℂ ℂ (conjS f) x from rfl,
    derivCLM_conjS, conjS_apply, SchwartzMap.derivCLM_apply, conjS_apply]
  simp only [map_sub, map_mul, Complex.conj_ofReal]

private theorem conjS_darbouxD2S_darbouxD1S (f : 𝓢(ℝ, ℂ)) :
    conjS (darbouxD2S (darbouxD1S f)) = darbouxD2S (darbouxD1S (conjS f)) := by
  rw [darbouxD2S, darbouxD1S, ← Complex.ofReal_one, ← Complex.ofReal_ofNat,
    ← darbouxS_conjS, ← darbouxS_conjS]

private theorem quartic_mul_inv_sqrt_sq (q : ℝ) :
    ((q : ℂ) ^ 2 + 1) * ((q : ℂ) ^ 2 + 4) *
      ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)⁻¹ *
        (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)⁻¹) = 1 := by
  have hp : 0 < (q ^ 2 + 1) * (q ^ 2 + 4) := by positivity
  have hs : (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) ^ 2 =
      ((q : ℂ) ^ 2 + 1) * ((q : ℂ) ^ 2 + 4) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hp.le]; push_cast; ring
  rw [← mul_inv, ← sq, hs]; exact mul_inv_cancel₀ (by exact_mod_cast hp.ne')

theorem integral_radiationField_mul_conj (c d : SchwartzMap ℝ ℂ) :
    (∫ x : ℝ, radiationField c x * starRingEnd ℂ (radiationField d x)) =
      (2 * Real.pi : ℂ) * ∫ q : ℝ, c q * starRingEnd ℂ (d q) := by
  let Gc : 𝓢(ℝ, ℂ) := radiationPotentialS c; let Gd : 𝓢(ℝ, ℂ) := radiationPotentialS d
  let cGd : 𝓢(ℝ, ℂ) := conjS Gd
  let Hd : 𝓢(ℝ, ℂ) := deriv4S Gd - (5 : ℂ) • deriv2S Gd + (4 : ℂ) • Gd
  have hibp : (∫ x : ℝ, radiationField (c : ℝ → ℂ) x *
        starRingEnd ℂ (radiationField (d : ℝ → ℂ) x)) =
      ∫ x : ℝ, ⟪(Hd : ℝ → ℂ) x, (Gc : ℝ → ℂ) x⟫_ℂ := calc
    _ = ∫ x : ℝ, (darbouxD2S (darbouxD1S cGd) : ℝ → ℂ) x *
          darbouxD2 (darbouxD1S Gc : ℝ → ℂ) x :=
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [← radiationFieldS_apply c x, ← radiationFieldS_apply d x, radiationFieldS,
          radiationFieldS, darbouxD2S_apply, ← conjS_apply, conjS_darbouxD2S_darbouxD1S, mul_comm])
    _ = ∫ x : ℝ, (darbouxD2AdjS (darbouxD2S (darbouxD1S cGd)) : ℝ → ℂ) x *
          darbouxD1 (Gc : ℝ → ℂ) x := by
      rw [integral_mul_darbouxD2_schwartz_right (schwartz_decaying1 (darbouxD2S (darbouxD1S cGd)))
        (darbouxD1S Gc)]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [darbouxD2AdjS_apply, darbouxD1S_apply])
    _ = _ := by
      rw [integral_mul_darbouxD1_schwartz_right
        (schwartz_decaying1 (darbouxD2AdjS (darbouxD2S (darbouxD1S cGd)))) Gc]
      refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
      rw [← darbouxD1AdjS_apply, darbouxD1AdjS_darbouxD2AdjS_darbouxD2S_darbouxD1S cGd]
      have h4 : deriv4S cGd = conjS (deriv4S Gd) := by simp [cGd, deriv4S, deriv2S, derivCLM_conjS]
      have h2' : deriv2S cGd = conjS (deriv2S Gd) := by simp [cGd, deriv2S, derivCLM_conjS]
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, RCLike.inner_apply, Hd]
      rw [h4, h2', conjS_apply, conjS_apply, conjS_apply, map_add, map_sub, map_mul, map_mul,
        map_ofNat, map_ofNat, mul_comm]
  rw [hibp, ← Integrable.integral_inner_bochnerFourier_eq
    Hd.integrable (Hd.memLp 2 volume) Gc.integrable (Gc.memLp 2 volume),
    show (∫ q : ℝ, ⟪bochnerFourier (Hd : ℝ → ℂ) q, bochnerFourier (Gc : ℝ → ℂ) q⟫_ℂ) =
      ∫ q : ℝ, (2 * Real.pi : ℂ) * (c q * starRingEnd ℂ (d q)) from
    integral_congr_ae (.of_forall fun q ↦ by
      dsimp only [Hd]; rw [RCLike.inner_apply, bochnerFourier_quarticPoly Gd q,
        bochnerFourier_radiationPotentialS c q, bochnerFourier_radiationPotentialS d q]
      simp only [map_mul, map_inv₀, map_add, map_pow, map_one, map_ofNat, Complex.conj_ofReal,
        div_eq_mul_inv]
      linear_combination (c q * starRingEnd ℂ (d q) * (rpowPiHalf : ℂ) ^ 2) *
        quartic_mul_inv_sqrt_sq q + (c q * starRingEnd ℂ (d q)) * rpowPi_sq_C),
    integral_const_mul]

private theorem integral_schwartz_mul_conj_etaRad (f : 𝓢(ℝ, ℂ)) (q : ℝ) :
    (∫ x : ℝ, f x * starRingEnd ℂ (etaRad q x)) =
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)⁻¹ *
        ((rpowPiHalf : ℂ) * bochnerFourier (darbouxD1AdjS (darbouxD2AdjS f) : ℝ → ℂ) q) := by
  rcases planeWave_props (-q) with ⟨heq_cd, heq_bd, heq'_bd, hD1_cd, hD1_bd, hD1'_bd⟩
  let u : 𝓢(ℝ, ℂ) := darbouxD2AdjS f
  have hibp2 := integral_mul_darbouxD2_eq (schwartz_decaying1 f) hD1_cd hD1_bd hD1'_bd
  have hibp1 := integral_mul_darbouxD1_eq (schwartz_decaying1 u) (heq_cd.of_le one_le_two)
    (fun x ↦ (heq_bd x).le) (fun x ↦ (heq'_bd x).le)
  rw [show (fun x : ℝ ↦ f x * starRingEnd ℂ (etaRad q x)) = fun x : ℝ ↦
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)⁻¹ * (f x * darbouxD2 (darbouxD1
        (fun y ↦ Complex.exp (Complex.I * ((-q : ℝ) : ℂ) * (y : ℂ)))) x) by
    ext x; rw [← etaRad_neg_eq_conj, etaRad_eq_darbouxD2_darbouxD1]
    simp [div_eq_inv_mul, mul_comm, mul_left_comm], integral_const_mul, hibp2.2,
    show (fun x : ℝ ↦ darbouxD2Adj (f : ℝ → ℂ) x *
        darbouxD1 (fun y ↦ Complex.exp (Complex.I * ((-q : ℝ) : ℂ) * (y : ℂ))) x) =
      fun x : ℝ ↦ u x * darbouxD1 (fun y ↦ Complex.exp (Complex.I * ((-q : ℝ) : ℂ) * (y : ℂ))) x
      from funext fun x ↦ by rw [darbouxD2AdjS_apply], hibp1.2]
  congr 1; rw [bochnerFourier_def, Module.finrank_self, Nat.cast_one, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, ← rpowPiNegHalf, rpowPi_mul, Complex.ofReal_one, one_mul]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [darbouxD1AdjS_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm]
    congr 2; push_cast; ring)

theorem integral_radiationField_mul_conj_etaRad (c : SchwartzMap ℝ ℂ) (q : ℝ) :
    (∫ x : ℝ, radiationField c x * starRingEnd ℂ (etaRad q x)) = (2 * Real.pi : ℂ) * c q := by
  let Gc : 𝓢(ℝ, ℂ) := radiationPotentialS c; let Rc : 𝓢(ℝ, ℂ) := radiationFieldS c
  rw [show (∫ x : ℝ, radiationField (c : ℝ → ℂ) x * starRingEnd ℂ (etaRad q x)) =
      ∫ x : ℝ, Rc x * starRingEnd ℂ (etaRad q x) from
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [radiationFieldS_apply]),
    integral_schwartz_mul_conj_etaRad Rc q]
  dsimp only [Rc]; rw [radiationFieldS, darbouxD1AdjS_darbouxD2AdjS_darbouxD2S_darbouxD1S Gc,
    bochnerFourier_quarticPoly Gc q, bochnerFourier_radiationPotentialS c q, div_eq_mul_inv]
  linear_combination (c q * (rpowPiHalf : ℂ) ^ 2) * quartic_mul_inv_sqrt_sq q + c q * rpowPi_sq_C

theorem integral_radiationField_mul_etaZero (c : SchwartzMap ℝ ℂ) :
    (∫ x : ℝ, radiationField c x * (etaZero x : ℂ)) = 0 := by
  let u : 𝓢(ℝ, ℂ) := darbouxD1S (radiationPotentialS c)
  rw [show (fun x : ℝ ↦ radiationField (c : ℝ → ℂ) x * (etaZero x : ℂ)) =
      fun x : ℝ ↦ (etaZero x : ℂ) * darbouxD2 (u : ℝ → ℂ) x by
    ext x; rw [← radiationFieldS_apply c x, radiationFieldS, darbouxD2S_apply, mul_comm],
    integral_mul_darbouxD2_schwartz_right etaZero_complex_props u]
  simp only [darbouxD2Adj_etaZero, zero_mul, integral_zero]

theorem integral_radiationField_mul_etaShape (c : SchwartzMap ℝ ℂ) :
    (∫ x : ℝ, radiationField c x * (etaShape x : ℂ)) = 0 := by
  let Gc : 𝓢(ℝ, ℂ) := radiationPotentialS c; let u : 𝓢(ℝ, ℂ) := darbouxD1S Gc
  rw [show (fun x : ℝ ↦ radiationField (c : ℝ → ℂ) x * (etaShape x : ℂ)) =
      fun x : ℝ ↦ (etaShape x : ℂ) * darbouxD2 (u : ℝ → ℂ) x by
    ext x; rw [← radiationFieldS_apply c x, radiationFieldS, darbouxD2S_apply, mul_comm],
    integral_mul_darbouxD2_schwartz_right etaShape_complex_props u,
    show (fun x : ℝ ↦ darbouxD2Adj (fun y : ℝ ↦ (etaShape y : ℂ)) x * (u : ℝ → ℂ) x) =
      fun x : ℝ ↦ darbouxD2Adj (fun y : ℝ ↦ (etaShape y : ℂ)) x * darbouxD1 (Gc : ℝ → ℂ) x
      from funext fun x ↦ by rw [darbouxD1S_apply],
    integral_mul_darbouxD1_schwartz_right darbouxD2Adj_etaShape_complex_props Gc]
  simp only [darbouxD1Adj_darbouxD2Adj_etaShape, zero_mul, integral_zero]

/-! ## Spectral Projections, Completeness, and Parseval Identity -/
/-- Zero-mode spectral projection `∫ x, f x * η₀(x)`. -/
noncomputable def zeroModeCoeff (f : ℝ → ℂ) : ℂ := ∫ x : ℝ, f x * (etaZero x : ℂ)
theorem zeroModeCoeff_def : zeroModeCoeff = fun f ↦ ∫ x : ℝ, f x * (etaZero x : ℂ) := by rfl
@[simp] theorem zeroModeCoeff_apply (f : ℝ → ℂ) :
    zeroModeCoeff f = ∫ x : ℝ, f x * (etaZero x : ℂ) := by rfl
/-- Shape-mode spectral projection `∫ x, f x * η_s(x)`. -/
noncomputable def shapeModeCoeff (f : ℝ → ℂ) : ℂ := ∫ x : ℝ, f x * (etaShape x : ℂ)
theorem shapeModeCoeff_def : shapeModeCoeff = fun f ↦ ∫ x : ℝ, f x * (etaShape x : ℂ) := by rfl
@[simp] theorem shapeModeCoeff_apply (f : ℝ → ℂ) :
    shapeModeCoeff f = ∫ x : ℝ, f x * (etaShape x : ℂ) := by rfl
/-- Continuum radiation spectral projection `(2π)⁻¹ ∫ x, f x * conj(η_q(x))`. -/
noncomputable def radModeCoeff (f : ℝ → ℂ) (q : ℝ) : ℂ :=
  ((2 * Real.pi)⁻¹ : ℂ) * ∫ x : ℝ, f x * starRingEnd ℂ (etaRad q x)
theorem radModeCoeff_def : radModeCoeff = fun f q ↦
    ((2 * Real.pi)⁻¹ : ℂ) * ∫ x : ℝ, f x * starRingEnd ℂ (etaRad q x) := by rfl
@[simp] theorem radModeCoeff_apply (f : ℝ → ℂ) (q : ℝ) :
    radModeCoeff f q = ((2 * Real.pi)⁻¹ : ℂ) * ∫ x : ℝ, f x * starRingEnd ℂ (etaRad q x) := by rfl
/-- Schwartz-space realization of `radModeCoeff f` for `f ∈ 𝓢(ℝ, ℂ)`. -/
noncomputable def radModeCoeffSchwartz (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) • SchwartzMap.smulLeftCLM ℂ
    (fun q : ℝ ↦ ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℝ) : ℂ)⁻¹)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero (by positivity))))
      (SchwartzMap.fourierTransformCLM ℂ
        ((-(SchwartzMap.derivCLM ℂ ℂ) -
            SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (Real.tanh x : ℂ)))
          ((-(SchwartzMap.derivCLM ℂ ℂ) -
              (2 : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (Real.tanh x : ℂ))) f))))
theorem radModeCoeffSchwartz_def : radModeCoeffSchwartz = fun f ↦
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) • SchwartzMap.smulLeftCLM ℂ
      (fun q : ℝ ↦ ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℝ) : ℂ)⁻¹)
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero (by positivity))))
        (SchwartzMap.fourierTransformCLM ℂ
          ((-(SchwartzMap.derivCLM ℂ ℂ) -
              SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (Real.tanh x : ℂ)))
            ((-(SchwartzMap.derivCLM ℂ ℂ) -
                (2 : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (Real.tanh x : ℂ))) f)))) := by
  ext f q; rfl

private theorem radModeCoeffSchwartz_eq (f : SchwartzMap ℝ ℂ) :
    radModeCoeffSchwartz f = (rpowPiNegHalf : ℂ) • SchwartzMap.smulLeftCLM ℂ
      (fun q : ℝ ↦ ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℝ) : ℂ)⁻¹)
      (bochnerFourierSCLM (darbouxD1AdjS (darbouxD2AdjS f))) := by
  have h1 : darbouxD1AdjS = -(SchwartzMap.derivCLM ℂ ℂ) -
      SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (Real.tanh x : ℂ)) := by
    ext g x; simp only [darbouxD1AdjS, darbouxS, sub_apply, neg_apply, neg_one_smul, one_smul]
  have h2 : darbouxD2AdjS = -(SchwartzMap.derivCLM ℂ ℂ) -
      (2 : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (Real.tanh x : ℂ)) := by
    ext g x; simp only [darbouxD2AdjS, darbouxS, sub_apply, neg_apply, neg_one_smul]
  ext q; simp only [radModeCoeffSchwartz, bochnerFourierSCLM, scaleInvPiCLE, h1, h2, smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, SchwartzMap.fourierTransformCLM_apply,
    smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_inv_sqrt_quartic_complex]
  have hmulC : ((2 * Real.pi : ℝ) : ℂ)⁻¹ = (rpowPiNegHalf : ℂ) * (rpowPiNegHalf : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, rpowPiNegHalf,
      ← Real.rpow_add (by positivity : 0 < 2 * Real.pi), ← Real.rpow_neg_one]; norm_num
  rw [hmulC]; ring

@[simp]
theorem radModeCoeffSchwartz_apply (f : SchwartzMap ℝ ℂ) (q : ℝ) :
    radModeCoeffSchwartz f q = radModeCoeff f q := by
  rw [radModeCoeff_apply, integral_schwartz_mul_conj_etaRad f q, radModeCoeffSchwartz_eq]
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply
    hasTemperateGrowth_inv_sqrt_quartic_complex, bochnerFourierSCLM_apply, smul_eq_mul]
  have hpow : (rpowPiNegHalf : ℂ) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (rpowPiHalf : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, rpowPiNegHalf, rpowPiHalf,
      ← Real.rpow_neg_one (2 * Real.pi), ← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]
    norm_num
  rw [hpow]; push_cast; rw [mul_inv]; ring

theorem radModeCoeff_schwartz (f : SchwartzMap ℝ ℂ) : Integrable (radModeCoeff f) := by
  rw [show radModeCoeff (f : ℝ → ℂ) = radModeCoeffSchwartz f from
    funext fun q ↦ (radModeCoeffSchwartz_apply f q).symm]
  exact (radModeCoeffSchwartz f).integrable

private theorem eq_linear_comb_etaZero_etaShape_of_darbouxAdj_eq_zero {r : ℝ → ℂ}
    (hr : ContDiff ℝ 2 r) (h0 : ∀ x : ℝ, darbouxD1Adj (darbouxD2Adj r) x = 0) :
    ∃ α β : ℂ, ∀ x : ℝ, r x = α * (etaZero x : ℂ) + β * (etaShape x : ℂ) := by
  let u : ℝ → ℂ := darbouxD2Adj r
  have hu_eq : u = fun y ↦ -deriv r y - 2 * (Real.tanh y : ℂ) * r y :=
    funext (darbouxD2Adj_apply r)
  have hu_diff : Differentiable ℝ u := hu_eq ▸ ((hr.iterate_deriv' 1 1).neg.sub
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_tanh)).mul
      (hr.of_le one_le_two))).differentiable one_ne_zero
  have hsh : ∀ x : ℝ, (Real.sinh x : ℂ) = (Real.cosh x : ℂ) * (Real.tanh x : ℂ) := fun x ↦ by
    exact_mod_cast (Real.tanh_eq_sinh_div_cosh x ▸ (mul_div_cancel₀ _ (Real.cosh_pos x).ne').symm)
  have hF₁_d : ∀ y : ℝ, HasDerivAt ((fun t : ℝ ↦ (Real.cosh t : ℂ)) * u) 0 y := fun y ↦ by
    have huy := darbouxD1Adj_apply u y ▸ h0 y
    convert ((Real.hasDerivAt_cosh y).ofReal_comp).mul (hu_diff y).hasDerivAt using 1
    rw [hsh y]; linear_combination (Real.cosh y : ℂ) * huy
  have hu_const : ∀ x : ℝ, (Real.cosh x : ℂ) * u x = u 0 := fun x ↦ by
    simpa [Real.cosh_zero] using is_const_of_deriv_eq_zero
      (fun y ↦ (hF₁_d y).differentiableAt) (fun y ↦ (hF₁_d y).deriv) x 0
  have hr_diff : Differentiable ℝ r := hr.differentiable (by decide)
  have hF₂_d : ∀ y : ℝ, HasDerivAt
      ((fun t : ℝ ↦ (Real.cosh t : ℂ)) ^ 2 * r + fun t : ℝ ↦ u 0 * (Real.sinh t : ℂ)) 0 y :=
    fun y ↦ by
      convert ((((Real.hasDerivAt_cosh y).ofReal_comp).pow 2).mul (hr_diff y).hasDerivAt).add
        (((Real.hasDerivAt_sinh y).ofReal_comp).const_mul (u 0)) using 1
      rw [← hu_const y, hsh y, congrFun hu_eq y]; norm_num; ring
  have hF₂_const : ∀ x : ℝ, (Real.cosh x : ℂ) ^ 2 * r x + u 0 * (Real.sinh x : ℂ) = r 0 :=
    fun x ↦ by
      simpa [Real.cosh_zero, Real.sinh_zero] using is_const_of_deriv_eq_zero
        (fun y ↦ (hF₂_d y).differentiableAt) (fun y ↦ (hF₂_d y).deriv) x 0
  refine ⟨r 0 * ((2 / Real.sqrt 3 : ℝ) : ℂ), -(u 0 * ((Real.sqrt (3 / 2) : ℝ)⁻¹ : ℂ)), fun x ↦ ?_⟩
  have hc2 : (Real.cosh x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos (Real.cosh_pos x) 2).ne'
  have hrx : r x = r 0 * (sech x : ℂ) ^ 2 - u 0 * (Real.sinh x : ℂ) * (sech x : ℂ) ^ 2 := by
    rw [show r x = (r 0 - u 0 * (Real.sinh x : ℂ)) / (Real.cosh x : ℂ) ^ 2 by
        rw [eq_div_iff hc2]; linear_combination hF₂_const x,
      Real.sech_def, Complex.ofReal_inv, inv_pow]; ring
  have h0_eq : (sech x : ℂ) ^ 2 = ((2 / Real.sqrt 3 : ℝ) : ℂ) * (etaZero x : ℂ) := by
    exact_mod_cast (by
      rw [etaZero_apply]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'])
  have hs_eq : (Real.sinh x : ℂ) * (sech x : ℂ) ^ 2 =
      ((Real.sqrt (3 / 2) : ℝ)⁻¹ : ℂ) * (etaShape x : ℂ) := by
    exact_mod_cast (by
      rw [etaShape_apply]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3 / 2)).ne'])
  rw [hrx, mul_assoc (u 0), hs_eq, h0_eq]; ring

private theorem integrable_mul_etaZero {u : ℝ → ℂ} (hu : Integrable u) :
    Integrable (fun x : ℝ ↦ u x * (etaZero x : ℂ)) :=
  integrable_mul_of_bounded hu
    (Complex.continuous_ofReal.comp (contDiff_etaZero (n := 0)).continuous)
    (C := Real.sqrt 3 / 2) fun y ↦ (norm_etaZero_le y).trans
      (mul_le_of_le_one_right (by positivity) (Real.sech_le_one y))
private theorem integrable_mul_etaShape {u : ℝ → ℂ} (hu : Integrable u) :
    Integrable (fun x : ℝ ↦ u x * (etaShape x : ℂ)) :=
  integrable_mul_of_bounded hu
    (Complex.continuous_ofReal.comp (contDiff_etaShape (n := 0)).continuous)
    (C := Real.sqrt (3 / 2)) fun y ↦ (norm_etaShape_le y).trans
      (mul_le_of_le_one_right (by positivity) (Real.sech_le_one y))

private theorem integral_comb_mul (a b : ℂ) {R : ℝ → ℂ} (φ : ℝ → ℝ)
    (h0 : Integrable (fun y ↦ etaZero y * φ y)) (hs : Integrable (fun y ↦ etaShape y * φ y))
    (hR : Integrable (fun y ↦ R y * (φ y : ℂ))) :
    (∫ y : ℝ, (a * (etaZero y : ℂ) + b * (etaShape y : ℂ) + R y) * (φ y : ℂ)) =
      a * ((∫ y : ℝ, etaZero y * φ y : ℝ) : ℂ) + b * ((∫ y : ℝ, etaShape y * φ y : ℝ) : ℂ) +
        ∫ y : ℝ, R y * (φ y : ℂ) := by
  have hc : ∀ {u : ℝ → ℝ}, Integrable u → Integrable (fun y ↦ (u y : ℂ)) := fun hu ↦
    (Complex.ofRealCLM.integrable_comp hu)
  have hi : ∀ {u : ℝ → ℝ}, Integrable u → (∫ y : ℝ, (u y : ℂ)) = ((∫ y : ℝ, u y : ℝ) : ℂ) :=
    fun hu ↦ by simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hu
  rw [show (fun y : ℝ ↦ (a * (etaZero y : ℂ) + b * (etaShape y : ℂ) + R y) * (φ y : ℂ)) =
      fun y : ℝ ↦ a * ((etaZero y * φ y : ℝ) : ℂ) + b * ((etaShape y * φ y : ℝ) : ℂ) +
        R y * (φ y : ℂ) by ext y; push_cast; ring,
    integral_add3 ((hc h0).const_mul a) ((hc hs).const_mul b) hR,
    integral_const_mul, integral_const_mul, hi h0, hi hs]

private theorem coeffs_of_expansion {f R : ℝ → ℂ} {α β : ℂ}
    (hf : ∀ y : ℝ, f y = α * (etaZero y : ℂ) + β * (etaShape y : ℂ) + R y)
    (hRi0 : Integrable (fun y : ℝ ↦ R y * (etaZero y : ℂ)))
    (hRis : Integrable (fun y : ℝ ↦ R y * (etaShape y : ℂ)))
    (hR0 : (∫ y : ℝ, R y * (etaZero y : ℂ)) = 0)
    (hRs : (∫ y : ℝ, R y * (etaShape y : ℂ)) = 0) :
    zeroModeCoeff f = α ∧ shapeModeCoeff f = β := by
  have h0s := integrable_etaZero_mul_etaShape
  have hs0 : Integrable (fun y ↦ etaShape y * etaZero y) :=
    h0s.congr (.of_forall fun y ↦ mul_comm _ _)
  have h00 : Integrable (fun y ↦ etaZero y * etaZero y) := by simpa [sq] using integrable_etaZero_sq
  have hss : Integrable (fun y ↦ etaShape y * etaShape y) := by
    simpa [sq] using integrable_etaShape_sq
  refine ⟨?_, ?_⟩
  · rw [zeroModeCoeff_apply, show (fun y : ℝ ↦ f y * (etaZero y : ℂ)) =
        fun y ↦ (α * (etaZero y : ℂ) + β * (etaShape y : ℂ) + R y) * (etaZero y : ℂ) by
      ext y; rw [hf y], integral_comb_mul α β etaZero h00 hs0 hRi0, hR0]
    simp only [← sq, mul_comm (etaShape _) (etaZero _), integral_etaZero_sq,
      integral_etaZero_mul_etaShape]; norm_num
  · rw [shapeModeCoeff_apply, show (fun y : ℝ ↦ f y * (etaShape y : ℂ)) =
        fun y ↦ (α * (etaZero y : ℂ) + β * (etaShape y : ℂ) + R y) * (etaShape y : ℂ) by
      ext y; rw [hf y], integral_comb_mul α β etaShape h0s hss hRis, hRs]
    simp only [← sq, integral_etaShape_sq, integral_etaZero_mul_etaShape]; norm_num

theorem schwartz_spectral_expansion (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    f x = zeroModeCoeff f * (etaZero x : ℂ) + shapeModeCoeff f * (etaShape x : ℂ) +
      radiationField (radModeCoeff f) x := by
  let c : 𝓢(ℝ, ℂ) := radModeCoeffSchwartz f; let Gc : 𝓢(ℝ, ℂ) := radiationPotentialS c
  let Rc : 𝓢(ℝ, ℂ) := radiationFieldS c; let h : 𝓢(ℝ, ℂ) := darbouxD1AdjS (darbouxD2AdjS f)
  have hRc_eq : (Rc : ℝ → ℂ) = radiationField (radModeCoeff f) := by
    ext y; rw [radiationFieldS_apply, radiationField_apply, radiationField_apply]
    exact integral_congr_ae (.of_forall fun q ↦ by dsimp only; rw [radModeCoeffSchwartz_apply])
  have hFD_eq : bochnerFourierSCLM (darbouxD1AdjS (darbouxD2AdjS Rc)) = bochnerFourierSCLM h := by
    ext q; rw [bochnerFourierSCLM_apply, bochnerFourierSCLM_apply]; dsimp only [Rc]
    rw [radiationFieldS, darbouxD1AdjS_darbouxD2AdjS_darbouxD2S_darbouxD1S Gc,
      bochnerFourier_quarticPoly Gc q, bochnerFourier_radiationPotentialS c q, div_eq_mul_inv]
    simp only [c, radModeCoeffSchwartz_eq, smul_apply, SchwartzMap.smulLeftCLM_apply_apply
      hasTemperateGrowth_inv_sqrt_quartic_complex, bochnerFourierSCLM_apply, smul_eq_mul]
    have hpi : (rpowPiHalf : ℂ) * (rpowPiNegHalf : ℂ) = 1 := by exact_mod_cast rpowPi_mul
    linear_combination (bochnerFourier (h : ℝ → ℂ) q * (rpowPiHalf : ℂ) * (rpowPiNegHalf : ℂ)) *
      quartic_mul_inv_sqrt_sq q + bochnerFourier (h : ℝ → ℂ) q * hpi
  have hD_eq : darbouxD1AdjS (darbouxD2AdjS Rc) = h := by
    have hinv := congrArg bochnerFourierInvSCLM hFD_eq
    rwa [bochnerFourierInvSCLM_bochnerFourierSCLM,
      bochnerFourierInvSCLM_bochnerFourierSCLM] at hinv
  let r : 𝓢(ℝ, ℂ) := f - Rc
  have hr_zero : ∀ y : ℝ, darbouxD1Adj (darbouxD2Adj (r : ℝ → ℂ)) y = 0 := fun y ↦ by
    have hlin : darbouxD1AdjS (darbouxD2AdjS r) = h - darbouxD1AdjS (darbouxD2AdjS Rc) := by
      simp [r, map_sub, h]
    rw [hD_eq, sub_self] at hlin
    have hy := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g y) hlin
    rwa [darbouxD1AdjS_apply, funext (darbouxD2AdjS_apply r)] at hy
  obtain ⟨α, β, hcomb⟩ := eq_linear_comb_etaZero_etaShape_of_darbouxAdj_eq_zero
    ((r.smooth ⊤).of_le (by simp)) hr_zero
  have hf_repr : ∀ y : ℝ, f y = α * (etaZero y : ℂ) + β * (etaShape y : ℂ) + Rc y := fun y ↦ by
    have hy := hcomb y; simp only [r, sub_apply] at hy; linear_combination hy
  have hRc_fn : (Rc : ℝ → ℂ) = radiationField (c : ℝ → ℂ) := funext (radiationFieldS_apply c)
  have hcoeffs := coeffs_of_expansion hf_repr (integrable_mul_etaZero Rc.integrable)
    (integrable_mul_etaShape Rc.integrable)
    (by rw [hRc_fn]; exact integral_radiationField_mul_etaZero c)
    (by rw [hRc_fn]; exact integral_radiationField_mul_etaShape c)
  rw [hcoeffs.1, hcoeffs.2, ← hRc_eq]; exact hf_repr x

private theorem integral_mul_spectral_decomp {u : ℝ → ℂ} (hu : Integrable u) (a b : ℂ)
    {R : ℝ → ℂ} (hRu : Integrable (fun x ↦ u x * R x)) :
    (∫ x : ℝ, u x * (a * (etaZero x : ℂ) + b * (etaShape x : ℂ) + R x)) =
      a * zeroModeCoeff u + b * shapeModeCoeff u + ∫ x : ℝ, u x * R x := by
  rw [show (fun x ↦ u x * (a * (etaZero x : ℂ) + b * (etaShape x : ℂ) + R x)) = fun x ↦
      a * (u x * (etaZero x : ℂ)) + b * (u x * (etaShape x : ℂ)) + u x * R x by ext x; ring,
    integral_add3 ((integrable_mul_etaZero hu).const_mul a)
      ((integrable_mul_etaShape hu).const_mul b) hRu,
    integral_const_mul, integral_const_mul, zeroModeCoeff_apply, shapeModeCoeff_apply]

theorem schwartz_spectral_inner (f g : SchwartzMap ℝ ℂ) :
    (∫ x : ℝ, f x * starRingEnd ℂ (g x)) =
      zeroModeCoeff f * starRingEnd ℂ (zeroModeCoeff g) +
        shapeModeCoeff f * starRingEnd ℂ (shapeModeCoeff g) +
        (2 * Real.pi : ℂ) * ∫ q : ℝ, radModeCoeff f q * starRingEnd ℂ (radModeCoeff g q) := by
  let Rf : 𝓢(ℝ, ℂ) := radiationFieldS (radModeCoeffSchwartz f)
  let Rg : 𝓢(ℝ, ℂ) := radiationFieldS (radModeCoeffSchwartz g)
  let cRg : 𝓢(ℝ, ℂ) := conjS Rg
  have hexp : ∀ (h : 𝓢(ℝ, ℂ)) (x : ℝ), h x = zeroModeCoeff h * (etaZero x : ℂ) +
      shapeModeCoeff h * (etaShape x : ℂ) + radiationFieldS (radModeCoeffSchwartz h) x :=
    fun h x ↦ by
      simpa only [radiationFieldS_apply, radiationField_apply, radModeCoeffSchwartz_apply] using
        schwartz_spectral_expansion h x
  have hi_mul_cRg : ∀ u : ℝ → ℂ, Integrable u → Integrable (fun x : ℝ ↦ u x * cRg x) :=
    fun u hu ↦ integrable_mul_of_bounded hu cRg.continuous (C := SchwartzMap.seminorm ℂ 0 0 Rg)
      fun x ↦ by rw [conjS_apply, RCLike.norm_conj]; exact schwartz_norm_le Rg x
  have h1 : (∫ x : ℝ, f x * starRingEnd ℂ (g x)) =
      zeroModeCoeff f * starRingEnd ℂ (zeroModeCoeff g) +
        shapeModeCoeff f * starRingEnd ℂ (shapeModeCoeff g) + ∫ x : ℝ, f x * cRg x := by
    rw [show (fun x : ℝ ↦ f x * starRingEnd ℂ (g x)) = fun x : ℝ ↦
        f x * (starRingEnd ℂ (zeroModeCoeff g) * (etaZero x : ℂ) +
          starRingEnd ℂ (shapeModeCoeff g) * (etaShape x : ℂ) + cRg x) by
      ext x; rw [hexp g x, conjS_apply]; dsimp only [Rg]
      simp only [map_add, map_mul, Complex.conj_ofReal],
      integral_mul_spectral_decomp f.integrable _ _ (hi_mul_cRg f f.integrable)]; ring
  have hconj_zero : ∀ φ : ℝ → ℝ, (∫ x : ℝ, Rg x * (φ x : ℂ)) = 0 →
      (∫ x : ℝ, cRg x * (φ x : ℂ)) = 0 := fun φ hφ ↦ by
    have hc := congrArg (starRingEnd ℂ) hφ; rw [← integral_conj, map_zero] at hc; rw [← hc]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [conjS_apply, map_mul, Complex.conj_ofReal])
  have hcz0 : zeroModeCoeff cRg = 0 := (zeroModeCoeff_apply cRg).trans <| hconj_zero etaZero <| by
    dsimp only [Rg]; simp_rw [radiationFieldS_apply]; exact integral_radiationField_mul_etaZero _
  have hczs : shapeModeCoeff cRg = 0 :=
    (shapeModeCoeff_apply cRg).trans <| hconj_zero etaShape <| by
      dsimp only [Rg]; simp_rw [radiationFieldS_apply]; exact integral_radiationField_mul_etaShape _
  have hRR : (∫ x : ℝ, Rf x * starRingEnd ℂ (Rg x)) =
      (2 * Real.pi : ℂ) * ∫ q : ℝ, radModeCoeff f q * starRingEnd ℂ (radModeCoeff g q) := by
    dsimp only [Rf, Rg]; simpa only [radiationFieldS_apply, radModeCoeffSchwartz_apply] using
      integral_radiationField_mul_conj (radModeCoeffSchwartz f) (radModeCoeffSchwartz g)
  have h2 : (∫ x : ℝ, f x * cRg x) =
      (2 * Real.pi : ℂ) * ∫ q : ℝ, radModeCoeff f q * starRingEnd ℂ (radModeCoeff g q) := by
    rw [show (fun x : ℝ ↦ f x * cRg x) = fun x : ℝ ↦ cRg x * (zeroModeCoeff f * (etaZero x : ℂ) +
        shapeModeCoeff f * (etaShape x : ℂ) + Rf x) by
      ext x; rw [hexp f x, mul_comm],
      integral_mul_spectral_decomp cRg.integrable _ _ (by
        simpa only [mul_comm (cRg _)] using hi_mul_cRg Rf Rf.integrable), hcz0, hczs]
    simp only [mul_zero, zero_add, show (fun x ↦ cRg x * Rf x) =
      fun x ↦ Rf x * starRingEnd ℂ (Rg x) from funext fun x ↦ by rw [conjS_apply, mul_comm], hRR]
  rw [h1, h2]

theorem schwartz_spectral_parseval (f : SchwartzMap ℝ ℂ) :
    (∫ x : ℝ, f x * starRingEnd ℂ (f x)) =
      zeroModeCoeff f * starRingEnd ℂ (zeroModeCoeff f) +
        shapeModeCoeff f * starRingEnd ℂ (shapeModeCoeff f) +
        (2 * Real.pi : ℂ) * ∫ q : ℝ, radModeCoeff f q * starRingEnd ℂ (radModeCoeff f q) :=
  schwartz_spectral_inner f f

end Papers.arxiv_2305_00497
