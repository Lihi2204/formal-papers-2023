module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloš Arsenović, Jelena Gajić,
   "Schwarz-Pick Lemma for $(\alpha, \beta)$-Harmonic Functions in the Unit Disc",
   arXiv:2312.06894, https://arxiv.org/abs/2312.06894. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2312_06894.Defs
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2312_06894.PoissonDifferentiation
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Origin Schwarz–Pick Estimates and the `Theorem \ref{Df0Lp}` Erratum

Section 3 origin results of `arXiv:2312.06894` (`main.tex:408-473`):
* `printedDf0LpRhs`, `disproof_theorem_Df0Lp_p_two`, `disproof_theorem_Df0Lp_p_one`: Case-1
  disproofs of literal `\eqref{dfoLp}` at `(\alpha,\beta) = (0,0)` for `p = 2, 1`.
* `theorem_Df0Lp_repaired_gt_one`, `theorem_Df0Lp_repaired_one`, `theorem_Df0Lp_top`: repaired
  sharp `Theorem \ref{Df0Lp}` (`1 ≤ p ≤ \infty`, `(2\pi)^{-1}` inside `(\cdots)^{1/q}`).
* `originEllipticModulus_pos`, `originEllipticModulus_le_one`,
  `intervalIntegral_norm_add_exp_eq_legendreEc`,
  `legendreEc_eq_pi_div_two_mul_ordinaryHypergeometric`,
  `intervalIntegral_norm_add_exp_eq_hypergeometric`: elliptic and hypergeometric identities.
* `originSchwarzPickConst`, `proposition_Df0infty`, `proposition_Df0infty_sharp`,
  `remark1_tAlpha_poisson`, `remark1_colonna_origin`: `Proposition \ref{Df0infty}` and
  `Remark \ref{remark1}` (`\alpha > -1`, Colonna `4/\pi` bound).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2312_06894

/-! ### Public Constants -/

/-- Literal printed RHS of `\eqref{dfoLp}` (`main.tex:412-415`) with `(2\pi)^{-1}` outside. -/
def printedDf0LpRhs (α β : ℂ) (q : ℝ) : ℝ :=
  ‖alphaBetaNormConst α β‖ / (2 * π) *
    (∫ t in (-π)..π, ‖((‖α + 1‖ : ℝ) : ℂ) +
      ((‖β + 1‖ : ℝ) : ℂ) * Complex.exp (2 * (t : ℂ) * I)‖ ^ q) ^ (1 / q)

/-- Definition unfolding of `printedDf0LpRhs`. -/
lemma printedDf0LpRhs_def (α β : ℂ) (q : ℝ) :
    printedDf0LpRhs α β q = ‖alphaBetaNormConst α β‖ / (2 * π) *
      (∫ t in (-π)..π, ‖((‖α + 1‖ : ℝ) : ℂ) +
        ((‖β + 1‖ : ℝ) : ℂ) * Complex.exp (2 * (t : ℂ) * I)‖ ^ q) ^ (1 / q) := by rfl

/-- Optimal origin `L^\infty(\mathbb{T})` Schwarz–Pick constant `D(\alpha, \beta)`
(`Proposition \ref{Df0infty}`, `main.tex:455-457`). -/
def originSchwarzPickConst (α β : ℂ) : ℝ :=
  2 * ‖alphaBetaNormConst α β‖ * (‖α + 1‖ + ‖β + 1‖) *
    TauCeti.Real.legendreEc (2 * Real.sqrt ‖(α + 1) * (β + 1)‖ / (‖α + 1‖ + ‖β + 1‖)) / π

/-- Definition unfolding of `originSchwarzPickConst`. -/
lemma originSchwarzPickConst_def (α β : ℂ) :
    originSchwarzPickConst α β =
      2 * ‖alphaBetaNormConst α β‖ * (‖α + 1‖ + ‖β + 1‖) *
        TauCeti.Real.legendreEc (2 * Real.sqrt ‖(α + 1) * (β + 1)‖ / (‖α + 1‖ + ‖β + 1‖)) /
        π := by rfl

/-! ### Auxiliary Circle-Measure, Trigonometric, and $L^p$ Helpers -/

private lemma id_memLp_and_eLpNorm_le_one (p : ℝ≥0∞) :
    MemLp (id : ℂ → ℂ) p unitCircleMeasure ∧ eLpNorm (id : ℂ → ℂ) p unitCircleMeasure ≤ 1 := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hae : ∀ᵐ ζ ∂unitCircleMeasure, ‖(id : ℂ → ℂ) ζ‖ ≤ 1 :=
    ae_norm_eq_one_unitCircleMeasure.mono fun _ h ↦ h.le
  exact ⟨MemLp.of_bound continuous_id.aestronglyMeasurable 1 hae, by
    simpa using (eLpNorm_le_of_ae_bound (C := (1 : ℝ)) continuous_id.aestronglyMeasurable hae)⟩

private lemma integral_unitCircleMeasure_sq : ∫ ζ : ℂ, ζ ^ 2 ∂unitCircleMeasure = 0 := by
  let F : ℝ → ℂ := fun θ ↦ (2 * I)⁻¹ * Complex.exp (2 * (θ : ℂ) * I)
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt F (Complex.exp (2 * (θ : ℂ) * I)) θ := by
    intro θ _
    have harg : HasDerivAt (fun t : ℝ ↦ 2 * (t : ℂ) * I) (2 * I) θ := by
      simpa [mul_assoc] using (Complex.ofRealCLM.hasDerivAt.const_mul (2 : ℂ)).mul_const I
    refine (harg.cexp.const_mul (2 * I)⁻¹).congr_deriv ?_
    have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero; field_simp [h2I]
  rw [Complex.integral_unitCircleMeasure_eq,
    show (fun θ : ℝ ↦ (unitCircleParam θ) ^ 2) = fun θ : ℝ ↦ Complex.exp (2 * (θ : ℂ) * I) by
      ext θ; rw [unitCircleParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * π))]
  dsimp only [F]; rw [show 2 * ((2 * π : ℝ) : ℂ) * I = ((2 : ℤ) : ℂ) * (2 * π * I) by
    push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]; simp

private lemma norm_fderiv_zero_zero_id : ‖fderiv ℝ (alphaBetaPoissonIntegral 0 0 id) 0‖ = 1 := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hae : (fun ζ : ℂ ↦ (0 + 1) * star ζ * id ζ) =ᵐ[unitCircleMeasure] fun _ ↦ (1 : ℂ) := by
    filter_upwards [ae_star_eq_inv_unitCircleMeasure, ae_ne_zero_unitCircleMeasure] with ζ hs h0
    simp [hs, h0]
  rw [norm_fderiv_alphaBetaPoissonIntegral_zero 0 0
      (memLp_one_iff_integrable.mp (id_memLp_and_eLpNorm_le_one 1).1),
    alphaBetaNormConst_zero_zero, norm_one, one_mul,
    show (fun ζ : ℂ ↦ (0 + 1) * ζ * id ζ) = fun ζ : ℂ ↦ ζ ^ 2 by ext ζ; simp [sq],
    integral_congr_ae hae, integral_const, integral_unitCircleMeasure_sq]; simp

private lemma norm_sq_add_mul_exp_two_mul_I (a b t : ℝ) :
    ‖((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.exp (2 * (t : ℂ) * I)‖ ^ 2 =
      a ^ 2 + 2 * a * b * Real.cos (2 * t) + b ^ 2 := by
  rw [show Complex.exp (2 * (t : ℂ) * I) =
        ((Real.cos (2 * t) : ℝ) : ℂ) + ((Real.sin (2 * t) : ℝ) : ℂ) * I by
      rw [show 2 * (t : ℂ) * I = ((2 * t : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin],
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [add_re, mul_re, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  linear_combination b ^ 2 * Real.cos_sq_add_sin_sq (2 * t)

private lemma periodic_norm_add_mul_exp_rpow (a b r : ℝ) :
    Function.Periodic (fun t : ℝ ↦
      ‖((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.exp (2 * (t : ℂ) * I)‖ ^ r) (2 * π) := fun t ↦ by
  dsimp only; rw [show 2 * ((t + 2 * π : ℝ) : ℂ) * I =
      2 * (t : ℂ) * I + ((2 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma intervalIntegral_eq_unitCircleMeasure_norm_rpow (a b r : ℝ) :
    (2 * π)⁻¹ * ∫ t in (-π)..π,
        ‖((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.exp (2 * (t : ℂ) * I)‖ ^ r =
      ∫ ζ : ℂ, ‖((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * ζ ^ 2‖ ^ r ∂unitCircleMeasure := by
  have hshift := (periodic_norm_add_mul_exp_rpow a b r).intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at hshift
  rw [Complex.integral_unitCircleMeasure_eq, smul_eq_mul, hshift]; congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [unitCircleParam_def, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (I * (t : ℂ)) = 2 * (t : ℂ) * I by push_cast; ring]

private lemma eLpNorm_eq_ofReal_integral_rpow {g : ℂ → ℂ} {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hq_top : q ≠ ⊤) (hg : MemLp g q unitCircleMeasure) :
    eLpNorm g q unitCircleMeasure =
      ENNReal.ofReal ((∫ ζ, ‖g ζ‖ ^ q.toReal ∂unitCircleMeasure) ^ (1 / q.toReal)) := by
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hint : Integrable (fun ζ ↦ ‖g ζ‖ ^ q.toReal) unitCircleMeasure := by
    simpa [ENNReal.toReal_ofReal hr.le] using ((ENNReal.ofReal_toReal hq_top).symm ▸ hg :
      MemLp g (ENNReal.ofReal q.toReal) unitCircleMeasure).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  have hlin : ∫⁻ ζ, ‖g ζ‖ₑ ^ q.toReal ∂unitCircleMeasure =
      ENNReal.ofReal (∫ ζ, ‖g ζ‖ ^ q.toReal ∂unitCircleMeasure) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
      hint.aestronglyMeasurable, ENNReal.ofReal_toReal ((hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun ζ ↦ Real.rpow_nonneg (norm_nonneg (g ζ)) _)).mp hint.2).ne]
    exact lintegral_congr fun ζ ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hg.aestronglyMeasurable, hlin,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)]

private lemma integral_shifted_norm_rpow_eq {a b r : ℝ} {η : ℂ} (hη : η ∈ unitCircleSet) :
    ∫ ζ : ℂ, ‖star ζ * (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * (star η / η) * ζ ^ 2)‖ ^ r
        ∂unitCircleMeasure =
      ∫ ζ : ℂ, ‖((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * ζ ^ 2‖ ^ r ∂unitCircleMeasure := by
  set θ₀ : ℝ := (star η / η).arg
  have hrot : star η / η = Complex.exp ((θ₀ : ℂ) * I) := by
    have hp := Complex.norm_mul_exp_arg_mul_I (star η / η)
    rw [show ‖star η / η‖ = 1 by simp [mem_unitCircleSet_iff.mp hη], ofReal_one, one_mul] at hp
    exact hp.symm
  have hae : (fun ζ : ℂ ↦ ‖star ζ * (((a : ℝ) : ℂ) +
        ((b : ℝ) : ℂ) * (star η / η) * ζ ^ 2)‖ ^ r) =ᵐ[unitCircleMeasure]
      fun ζ : ℂ ↦ ‖((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * (star η / η) * ζ ^ 2‖ ^ r :=
    ae_norm_eq_one_unitCircleMeasure.mono fun ζ hζ ↦ by
      dsimp only; rw [norm_mul, norm_star, hζ, one_mul]
  let F : ℝ → ℝ := fun t ↦ ‖((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.exp (2 * (t : ℂ) * I)‖ ^ r
  have hF_eq : (fun t : ℝ ↦ ‖((a : ℝ) : ℂ) +
        ((b : ℝ) : ℂ) * (star η / η) * (unitCircleParam t) ^ 2‖ ^ r) =
      fun t : ℝ ↦ F (t + θ₀ / 2) := funext fun t ↦ by
    dsimp only [F]; rw [hrot, unitCircleParam_def, ← Complex.exp_nat_mul, mul_assoc,
      ← Complex.exp_add, show (θ₀ : ℂ) * I + ((2 : ℕ) : ℂ) * (I * (t : ℂ)) =
        2 * ((t + θ₀ / 2 : ℝ) : ℂ) * I by push_cast; ring]
  rw [integral_congr_ae hae, Complex.integral_unitCircleMeasure_eq, smul_eq_mul,
    ← intervalIntegral_eq_unitCircleMeasure_norm_rpow]; congr 1
  rw [hF_eq, intervalIntegral.integral_comp_add_right F (θ₀ / 2)]
  have hshift := (periodic_norm_add_mul_exp_rpow a b r).intervalIntegral_add_eq (0 + θ₀ / 2) (-π)
  rwa [show 0 + θ₀ / 2 + 2 * π = 2 * π + θ₀ / 2 by ring, show -π + 2 * π = π by ring] at hshift

private lemma holder_toReal_rel {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hpq : p.HolderConjugate q) :
    (q.toReal - 1) * p.toReal = q.toReal ∧ -(1 / p.toReal) + 1 = 1 / q.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hpq.symm.one_le).ne'
  have hp_ne : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp_top).ne'
  have hq_ne : q.toReal ≠ 0 := (ENNReal.toReal_pos hq0 (hpq.symm.lt_top_iff_one_lt.mpr hp).ne).ne'
  have htr := congr_arg ENNReal.toReal hpq.inv_add_inv_eq_one
  rw [ENNReal.toReal_add (by simp [hp0]) (by simp [hq0]), ENNReal.toReal_one,
    ENNReal.toReal_inv, ENNReal.toReal_inv] at htr
  refine ⟨?_, ?_⟩ <;> · field_simp [hp_ne, hq_ne] at htr ⊢; linarith

/-! ### Case-1 Disproofs of Literal `Theorem \ref{Df0Lp}` (`\eqref{dfoLp}`) -/

private lemma printedDf0LpRhs_zero_zero_two : printedDf0LpRhs 0 0 2 = (Real.sqrt π)⁻¹ := by
  rw [printedDf0LpRhs_def, alphaBetaNormConst_zero_zero, norm_one]
  simp only [zero_add, norm_one, ofReal_one, one_mul]
  have hint : ∫ t in (-π)..π, ‖(1 : ℂ) + Complex.exp (2 * (t : ℂ) * I)‖ ^ (2 : ℝ) = 4 * π := by
    let F : ℝ → ℝ := fun t ↦ 2 * t + Real.sin (2 * t)
    have hderiv : ∀ t ∈ uIcc (-π) π, HasDerivAt F (2 + 2 * Real.cos (2 * t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      exact (h1.add ((Real.hasDerivAt_sin (2 * t)).comp t h1)).congr_deriv (by ring)
    rw [show (fun t : ℝ ↦ ‖(1 : ℂ) + Complex.exp (2 * (t : ℂ) * I)‖ ^ (2 : ℝ)) =
          fun t : ℝ ↦ 2 + 2 * Real.cos (2 * t) from funext fun t ↦ by
        rw [Real.rpow_two]; simpa using (norm_sq_add_mul_exp_two_mul_I 1 1 t).trans (by ring),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) (-π) π)]
    dsimp only [F]; rw [mul_neg, Real.sin_neg, Real.sin_two_pi]; ring
  have hsq_ne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hint, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  nth_rw 1 [← Real.mul_self_sqrt Real.pi_pos.le]; field_simp [hsq_ne]

/-- **Case-1 disproof of literal `Theorem \ref{Df0Lp}` at `p = 2, q = 2`**:
at `(\alpha, \beta) = (0, 0)`, `\varphi(\zeta) = \zeta` has `\|\varphi\|_{L^2(\mathbb{T})} \le 1`
and `\|DP_{0,0}[\varphi](0)\| = 1 > \pi^{-1/2} = \mathrm{printedDf0LpRhs}(0, 0, 2)`. -/
theorem disproof_theorem_Df0Lp_p_two :
    IsAdmissibleParams 0 0 ∧ (2 : ℝ≥0∞).HolderConjugate 2 ∧
      ∃ φ : ℂ → ℂ, MemLp φ 2 unitCircleMeasure ∧ eLpNorm φ 2 unitCircleMeasure ≤ 1 ∧
        printedDf0LpRhs 0 0 2 < ‖fderiv ℝ (alphaBetaPoissonIntegral 0 0 φ) 0‖ := by
  refine ⟨by simpa using isAdmissibleParams_half_real (α := 0) (by norm_num), inferInstance, id,
    (id_memLp_and_eLpNorm_le_one 2).1, (id_memLp_and_eLpNorm_le_one 2).2, ?_⟩
  rw [norm_fderiv_zero_zero_id, printedDf0LpRhs_zero_zero_two]
  exact inv_lt_one_of_one_lt₀
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three]))

/-- **Case-1 disproof of literal `Theorem \ref{Df0Lp}` at `p = 1, q = \infty`**:
at `(\alpha, \beta) = (0, 0)`, `\varphi(\zeta) = \zeta` has `\|\varphi\|_{L^1(\mathbb{T})} \le 1`
and `\|DP_{0,0}[\varphi](0)\| = 1 > \pi^{-1} = |c_{0,0}| / (2\pi) \cdot (|0+1| + |0+1|)`. -/
theorem disproof_theorem_Df0Lp_p_one :
    IsAdmissibleParams 0 0 ∧ (1 : ℝ≥0∞).HolderConjugate ⊤ ∧
      ∃ φ : ℂ → ℂ, MemLp φ 1 unitCircleMeasure ∧ eLpNorm φ 1 unitCircleMeasure ≤ 1 ∧
        ‖alphaBetaNormConst 0 0‖ / (2 * π) * (‖(0 : ℂ) + 1‖ + ‖(0 : ℂ) + 1‖) <
          ‖fderiv ℝ (alphaBetaPoissonIntegral 0 0 φ) 0‖ := by
  refine ⟨by simpa using isAdmissibleParams_half_real (α := 0) (by norm_num), inferInstance, id,
    (id_memLp_and_eLpNorm_le_one 1).1, (id_memLp_and_eLpNorm_le_one 1).2, ?_⟩
  rw [norm_fderiv_zero_zero_id, alphaBetaNormConst_zero_zero]; simp only [norm_one, zero_add]
  rw [show (1 : ℝ) / (2 * π) * (1 + 1) = π⁻¹ by field_simp [Real.pi_ne_zero]; ring]
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.pi_gt_three])

/-! ### Repaired `Theorem \ref{Df0Lp}` for All `1 ≤ p ≤ \infty` -/

private lemma norm_fderiv_alphaBetaPoissonIntegral_zero_le_of_memLp (α β : ℂ)
    {p q : ℝ≥0∞} (hp : 1 < p) (hpq : p.HolderConjugate q) {φ : ℂ → ℂ}
    (hφ : MemLp φ p unitCircleMeasure) :
    ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ) 0‖ ≤
      ‖alphaBetaNormConst α β‖ * (eLpNorm φ p unitCircleMeasure).toReal *
        ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖((‖α + 1‖ : ℝ) : ℂ) +
          ((‖β + 1‖ : ℝ) : ℂ) * Complex.exp (2 * (t : ℂ) * I)‖ ^ q.toReal) ^
          (1 / q.toReal) := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have := hpq
  have hφ_int : Integrable φ unitCircleMeasure :=
    memLp_one_iff_integrable.mp (hφ.mono_exponent hp.le)
  rw [norm_fderiv_alphaBetaPoissonIntegral_zero_eq_norm_mul_originFunc α β hφ_int]
  obtain ⟨⟨η, hη, hη_eq⟩, _⟩ := isGreatest_alphaBetaOriginFunc_unitCircleMeasure α β hφ_int
  let kη : ℂ → ℂ := fun ζ ↦
    star ζ * (((‖α + 1‖ : ℝ) : ℂ) + ((‖β + 1‖ : ℝ) : ℂ) * (star η / η) * ζ ^ 2)
  have hk_lp : MemLp kη q unitCircleMeasure := by
    refine MemLp.of_bound (Continuous.aestronglyMeasurable <| by fun_prop) (‖α + 1‖ + ‖β + 1‖) ?_
    filter_upwards [ae_norm_eq_one_unitCircleMeasure] with ζ hζ
    dsimp only [kη]; rw [norm_mul, norm_star, hζ, one_mul]
    exact (norm_add_le _ _).trans_eq (by simp [mem_unitCircleSet_iff.mp hη, hζ])
  set R : ℝ := ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖((‖α + 1‖ : ℝ) : ℂ) +
      ((‖β + 1‖ : ℝ) : ℂ) * Complex.exp (2 * (t : ℂ) * I)‖ ^ q.toReal) ^ (1 / q.toReal)
  have hR_nn : 0 ≤ R := Real.rpow_nonneg (mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦ by positivity)) _
  have hhol := TauCeti.enorm_integral_mul_le (p := p) (q := q) (u := φ) (v := kη)
    (μ := unitCircleMeasure)
  have heq_int : (∫ ζ, φ ζ * kη ζ ∂unitCircleMeasure) = ∫ ζ, star ζ * φ ζ *
      (((‖α + 1‖ : ℝ) : ℂ) + ((‖β + 1‖ : ℝ) : ℂ) * (star η / η) * ζ ^ 2) ∂unitCircleMeasure :=
    integral_congr_ae (ae_of_all _ fun ζ ↦ by dsimp only [kη]; ring)
  rw [heq_int, eLpNorm_eq_ofReal_integral_rpow (zero_lt_one.trans_le hpq.symm.one_le).ne'
      (hpq.symm.lt_top_iff_one_lt.mpr hp).ne hk_lp,
    integral_shifted_norm_rpow_eq hη, ← intervalIntegral_eq_unitCircleMeasure_norm_rpow] at hhol
  change _ ≤ eLpNorm φ p unitCircleMeasure * ENNReal.ofReal R at hhol
  have htoReal : alphaBetaOriginFunc α β φ ≤ (eLpNorm φ p unitCircleMeasure).toReal * R := by
    dsimp only at hη_eq; rw [← hη_eq]
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hφ.eLpNorm_ne_top (by simp)) hhol
    rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hR_nn] at htr
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htoReal (norm_nonneg _)

/-- **Repaired `Theorem \ref{Df0Lp}` for `1 < p ≤ \infty`** (`main.tex:409-436`):
with `(2\pi)^{-1}` inside the `1/q` power, the supremum of `\|DP_{\alpha,\beta}[\varphi](0)\|`
over `\|\varphi\|_{L^p(\mathbb{T})} \le 1` is attained at an explicit extremal `\varphi_0` and
equals `|c_{\alpha,\beta}| ((2\pi)^{-1}\int_{-\pi}^{\pi}||\alpha+1|+|\beta+1|e^{2it}|^q dt)^{1/q}`.
-/
theorem theorem_Df0Lp_repaired_gt_one {α β : ℂ} (hαβ : IsAdmissibleParams α β)
    {p q : ℝ≥0∞} (hp : 1 < p) (hpq : p.HolderConjugate q) :
    IsGreatest
      ((fun φ : ℂ → ℂ ↦ ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ) 0‖) ''
        {φ | MemLp φ p unitCircleMeasure ∧ eLpNorm φ p unitCircleMeasure ≤ 1})
      (‖alphaBetaNormConst α β‖ *
        ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖((‖α + 1‖ : ℝ) : ℂ) +
          ((‖β + 1‖ : ℝ) : ℂ) * Complex.exp (2 * (t : ℂ) * I)‖ ^ q.toReal) ^
          (1 / q.toReal)) := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have := hpq
  set l₁ : ℝ := ‖α + 1‖; set l₂ : ℝ := ‖β + 1‖; set r : ℝ := q.toReal
  have hl₁ : 0 < l₁ := norm_pos_iff.mpr hαβ.alpha_add_one_ne_zero
  have hl₂ : 0 < l₂ := norm_pos_iff.mpr hαβ.beta_add_one_ne_zero
  have hr_one_le : 1 ≤ r :=
    by simpa [r] using ENNReal.toReal_mono (hpq.symm.lt_top_iff_one_lt.mpr hp).ne hpq.symm.one_le
  have hr_pos : 0 < r := by linarith
  let g : ℂ → ℂ := fun ζ ↦ ((l₁ : ℝ) : ℂ) + ((l₂ : ℝ) : ℂ) * ζ ^ 2
  let w : ℂ → ℂ := fun ζ ↦ star ζ * g ζ
  set J : ℝ := ∫ ζ, ‖g ζ‖ ^ r ∂unitCircleMeasure
  have hJ_eq : J = (2 * π)⁻¹ * ∫ t in (-π)..π,
      ‖((l₁ : ℝ) : ℂ) + ((l₂ : ℝ) : ℂ) * Complex.exp (2 * (t : ℂ) * I)‖ ^ r :=
    (intervalIntegral_eq_unitCircleMeasure_norm_rpow l₁ l₂ r).symm
  have hJ_pos : 0 < J := by
    rw [hJ_eq]; refine mul_pos (inv_pos.mpr Real.two_pi_pos) (intervalIntegral.integral_pos
      (by linarith [Real.pi_pos]) (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr
        hr_pos.le).continuousOn (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, by
        simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
        rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact Real.rpow_pos_of_pos (by linarith) _⟩)
  set c_norm : ℝ := if p = ⊤ then 1 else J ^ (-(1 / p.toReal))
  have hc_norm_nn : 0 ≤ c_norm := by
    dsimp only [c_norm]; split_ifs; exacts [zero_le_one, Real.rpow_nonneg hJ_pos.le _]
  let φ₀ : ℂ → ℂ := fun ζ ↦ ((c_norm : ℝ) : ℂ) * star (w ζ) * ((‖w ζ‖ ^ (r - 2) : ℝ) : ℂ)
  have hφ₀_meas : AEStronglyMeasurable φ₀ unitCircleMeasure := by
    have hw_m : Measurable w := (continuous_star.mul
      (continuous_const.add (continuous_const.mul (continuous_pow 2)))).measurable
    exact (((measurable_const.mul (continuous_star.measurable.comp hw_m)).mul
      (Complex.continuous_ofReal.measurable.comp
        ((continuous_norm.measurable.comp hw_m).pow_const (r - 2))))).aestronglyMeasurable
  have hφ₀_norm_ae : ∀ᵐ ζ ∂unitCircleMeasure,
      ‖φ₀ ζ‖ = c_norm * ‖g ζ‖ ^ (r - 1) * (if w ζ = 0 then 0 else 1) := by
    filter_upwards [ae_norm_eq_one_unitCircleMeasure] with ζ hζ
    by_cases hw0 : w ζ = 0
    · simp [φ₀, hw0]
    · simp only [hw0, ↓reduceIte, mul_one, φ₀, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc_norm_nn, norm_star,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_assoc]
      nth_rw 1 [← Real.rpow_one ‖w ζ‖]; rw [← Real.rpow_add (norm_pos_iff.mpr hw0),
        show ‖w ζ‖ = ‖g ζ‖ by simp [w, hζ], show (1 : ℝ) + (r - 2) = r - 1 by ring]
  have hφ₀_lp : MemLp φ₀ p unitCircleMeasure := by
    refine MemLp.of_bound hφ₀_meas (c_norm * (l₁ + l₂) ^ (r - 1)) ?_
    filter_upwards [hφ₀_norm_ae, ae_norm_eq_one_unitCircleMeasure] with ζ hnorm hζ
    have hg_bd : ‖g ζ‖ ≤ l₁ + l₂ := (norm_add_le _ _).trans_eq
      (by simp [Real.norm_of_nonneg hl₁.le, Real.norm_of_nonneg hl₂.le, hζ])
    have h1 : (if w ζ = 0 then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
    rw [hnorm]; refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hg_bd (sub_nonneg.mpr hr_one_le)) hc_norm_nn
  have hφ₀_le_one : eLpNorm φ₀ p unitCircleMeasure ≤ 1 := by
    by_cases hpt : p = ⊤
    · subst hpt; have hr1 : r = 1 := by simp [r, hpq.eq_top_iff_eq_one.mp rfl]
      have hbd1 : ∀ᵐ ζ ∂unitCircleMeasure, ‖φ₀ ζ‖ ≤ 1 := hφ₀_norm_ae.mono fun ζ hnorm ↦ by
        rw [hnorm, show c_norm = 1 by simp [c_norm], hr1, sub_self, Real.rpow_zero]
        simp only [one_mul]; split_ifs <;> norm_num
      simpa using (eLpNorm_le_of_ae_bound (C := (1 : ℝ)) hφ₀_meas hbd1)
    · have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      have hae_pow : (fun ζ ↦ ‖φ₀ ζ‖ ^ p.toReal) =ᵐ[unitCircleMeasure]
          fun ζ ↦ J⁻¹ * ‖g ζ‖ ^ r := by
        filter_upwards [hφ₀_norm_ae, ae_norm_eq_one_unitCircleMeasure] with ζ hnorm hζ
        rw [hnorm]; by_cases hw0 : w ζ = 0
        · have hg0 : g ζ = 0 := (mul_eq_zero.mp hw0).resolve_left
            (star_ne_zero.mpr (norm_ne_zero_iff.mp (hζ ▸ one_ne_zero)))
          simp [hw0, hg0, hp_pos.ne', hr_pos.ne']
        · simp only [hw0, ↓reduceIte, mul_one]
          rw [Real.mul_rpow hc_norm_nn (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _), (holder_toReal_rel hp hpt hpq).1,
            show c_norm = J ^ (-(1 / p.toReal)) by simp [c_norm, hpt], ← Real.rpow_mul hJ_pos.le,
            show -(1 / p.toReal) * p.toReal = -1 by field_simp [hp_pos.ne'], Real.rpow_neg_one]
      have hnorm_eq := eLpNorm_eq_ofReal_integral_rpow hp0 hpt hφ₀_lp
      rw [show ∫ ζ, ‖φ₀ ζ‖ ^ p.toReal ∂unitCircleMeasure = 1 by
        rw [integral_congr_ae hae_pow, integral_const_mul]; exact inv_mul_cancel₀ hJ_pos.ne',
        Real.one_rpow, ENNReal.ofReal_one] at hnorm_eq
      exact hnorm_eq.le
  have hφ₀_int : Integrable φ₀ unitCircleMeasure :=
    memLp_one_iff_integrable.mp (hφ₀_lp.mono_exponent hp.le)
  have hφ₀_pair : ‖∫ ζ, star ζ * φ₀ ζ * g ζ ∂unitCircleMeasure‖ = J ^ (1 / r) := by
    have hae : (fun ζ : ℂ ↦ star ζ * φ₀ ζ * g ζ) =ᵐ[unitCircleMeasure]
        fun ζ : ℂ ↦ ((c_norm * ‖g ζ‖ ^ r : ℝ) : ℂ) := by
      filter_upwards [ae_norm_eq_one_unitCircleMeasure] with ζ hζ
      have hwg : ‖w ζ‖ = ‖g ζ‖ := by simp [w, hζ]
      rw [show star ζ * φ₀ ζ * g ζ = w ζ * φ₀ ζ by dsimp only [w]; ring]
      by_cases hw0 : w ζ = 0
      · simp [φ₀, hw0, ← hwg, hr_pos.ne']
      · have hws : w ζ * star (w ζ) = ((‖w ζ‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
          change w ζ * starRingEnd ℂ (w ζ) = _
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Real.rpow_two]
        rw [show w ζ * φ₀ ζ = ((c_norm * (‖w ζ‖ ^ (2 : ℝ) * ‖w ζ‖ ^ (r - 2)) : ℝ) : ℂ) by
            dsimp only [φ₀]; push_cast
            linear_combination ((c_norm : ℝ) : ℂ) * ((‖w ζ‖ ^ (r - 2) : ℝ) : ℂ) * hws,
          ← Real.rpow_add (norm_pos_iff.mpr hw0), show (2 : ℝ) + (r - 2) = r by ring, hwg]
    rw [integral_congr_ae hae, integral_complex_ofReal, Complex.norm_real, integral_const_mul]
    change |c_norm * J| = J ^ (1 / r); rw [abs_of_nonneg (mul_nonneg hc_norm_nn hJ_pos.le)]
    by_cases hpt : p = ⊤
    · simp [c_norm, hpt, r, hpq.eq_top_iff_eq_one.mp hpt]
    · rw [show c_norm = J ^ (-(1 / p.toReal)) by simp [c_norm, hpt]]
      nth_rw 2 [← Real.rpow_one J]; rw [← Real.rpow_add hJ_pos, (holder_toReal_rel hp hpt hpq).2]
  have hφ₀_lower : ‖alphaBetaNormConst α β‖ * J ^ (1 / r) ≤
      ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ₀) 0‖ := by
    rw [norm_fderiv_alphaBetaPoissonIntegral_zero_eq_norm_mul_originFunc α β hφ₀_int]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hmax := (isGreatest_alphaBetaOriginFunc_unitCircleMeasure α β hφ₀_int).2
      ⟨1, by simp [mem_unitCircleSet_iff], rfl⟩
    dsimp only at hmax; rw [← hφ₀_pair]; simpa [g, l₁, l₂] using hmax
  have hupper : ∀ φ ∈ {φ | MemLp φ p unitCircleMeasure ∧ eLpNorm φ p unitCircleMeasure ≤ 1},
      ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ) 0‖ ≤ ‖alphaBetaNormConst α β‖ * J ^ (1 / r) := by
    rintro φ ⟨hφ_lp, hφ_le⟩
    have htr : (eLpNorm φ p unitCircleMeasure).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hφ_le
    refine (norm_fderiv_alphaBetaPoissonIntegral_zero_le_of_memLp α β hp hpq hφ_lp).trans ?_
    rw [← hJ_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) htr) (by positivity)
  refine ⟨⟨φ₀, ⟨hφ₀_lp, hφ₀_le_one⟩, ?_⟩, ?_⟩
  · rw [← hJ_eq]; exact le_antisymm (hupper φ₀ ⟨hφ₀_lp, hφ₀_le_one⟩) hφ₀_lower
  · rintro _ ⟨φ, hφ, rfl⟩; rw [← hJ_eq]; exact hupper φ hφ

private lemma unitCircleParam_mem_arc_iff {ε θ : ℝ} (hεπ : ε < π) (hθ : θ ∈ Ioc 0 (2 * π)) :
    unitCircleParam θ ∈ {ζ : ℂ | 0 < ζ.arg ∧ ζ.arg ≤ ε} ↔ θ ∈ Ioc 0 ε := by
  rw [mem_ofPred_eq, mem_Ioc]; rcases le_or_gt θ π with hθπ | hθπ
  · rw [unitCircleParam_def, mul_comm, Complex.arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith⟩]
  · rw [show (unitCircleParam θ).arg = θ - 2 * π by
      rw [unitCircleParam_def, mul_comm,
        show (θ : ℂ) * I = ((θ - 2 * π : ℝ) : ℂ) * I + 2 * π * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by linarith [hθ.2]⟩]]
    constructor <;> intro h <;> exfalso <;> linarith [h.1, h.2, hθ.2]

private lemma tendsto_inv_mul_integral_exp_nhdsGT (a : ℂ) :
    Tendsto (fun ε : ℝ ↦ ((ε⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..ε, Complex.exp (a * (θ : ℂ)))
      (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (fun θ : ℝ ↦ Complex.exp (a * (θ : ℂ))) := by fun_prop
  have hderiv : HasDerivAt (fun x : ℝ ↦ ∫ θ in (0 : ℝ)..x, Complex.exp (a * (θ : ℂ))) 1 0 := by
    simpa using intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 0)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 0)) hcont.continuousAt
  exact ((hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left (nhdsWithin_mono 0 fun
    (_ : ℝ) (hx : _ ∈ Ioi 0) ↦ (mem_Ioi.mp hx).ne')).congr'
    (Eventually.of_forall fun _ ↦ by simp [zero_add, Complex.real_smul])

private lemma arc_integral_eq_inv_mul_interval {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε < π)
    (f : ℂ → ℂ) (g : ℝ → ℂ) (hg : ∀ θ, f (unitCircleParam θ) = g θ) :
    ∫ ζ, f ζ * {ζ : ℂ | 0 < ζ.arg ∧ ζ.arg ≤ ε}.indicator
        (fun _ ↦ ((2 * π / ε : ℝ) : ℂ)) ζ ∂unitCircleMeasure =
      ((ε⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..ε, g θ := by
  have hset : Set.EqOn
      (fun θ : ℝ ↦ f (unitCircleParam θ) * {ζ : ℂ | 0 < ζ.arg ∧ ζ.arg ≤ ε}.indicator
        (fun _ ↦ ((2 * π / ε : ℝ) : ℂ)) (unitCircleParam θ))
      (fun θ : ℝ ↦ (Ioc 0 ε).indicator (fun t ↦ ((2 * π / ε : ℝ) : ℂ) * g t) θ)
      (Ioc 0 (2 * π)) := fun θ hθ ↦ by
    dsimp only; have hiff := unitCircleParam_mem_arc_iff hεπ hθ
    by_cases h1 : unitCircleParam θ ∈ {ζ : ℂ | 0 < ζ.arg ∧ ζ.arg ≤ ε}
    · rw [indicator_of_mem h1, indicator_of_mem (hiff.mp h1), hg, mul_comm]
    · rw [indicator_of_notMem h1, indicator_of_notMem (fun h ↦ h1 (hiff.mpr h)), mul_zero]
  rw [Complex.integral_unitCircleMeasure_eq, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    setIntegral_congr_fun measurableSet_Ioc hset, setIntegral_indicator measurableSet_Ioc,
    Ioc_inter_Ioc, max_self, min_eq_right (by linarith [hεπ, Real.pi_pos]),
    ← intervalIntegral.integral_of_le hε0.le, intervalIntegral.integral_const_mul,
    Complex.real_smul, ← mul_assoc]
  congr 1; push_cast; field_simp [Real.pi_ne_zero, hε0.ne']

/-- **Repaired `Theorem \ref{Df0Lp}` for `p = 1, q = \infty`** (`main.tex:409-417`):
the sharp supremum of `\|DP_{\alpha,\beta}[\varphi](0)\|` over `\|\varphi\|_{L^1(\mathbb{T})} \le 1`
is `|c_{\alpha,\beta}| (|\alpha+1| + |\beta+1|)` (proved unconditionally for all
`\alpha, \beta \in \mathbb{C}`, and in particular for admissible parameters). -/
theorem theorem_Df0Lp_repaired_one (α β : ℂ) :
    IsLUB
      ((fun φ : ℂ → ℂ ↦ ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ) 0‖) ''
        {φ | MemLp φ 1 unitCircleMeasure ∧ eLpNorm φ 1 unitCircleMeasure ≤ 1})
      (‖alphaBetaNormConst α β‖ * (‖α + 1‖ + ‖β + 1‖)) := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hupper : ∀ φ ∈ {φ : ℂ → ℂ | MemLp φ 1 unitCircleMeasure ∧ eLpNorm φ 1 unitCircleMeasure ≤ 1},
      ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ) 0‖ ≤
        ‖alphaBetaNormConst α β‖ * (‖α + 1‖ + ‖β + 1‖) := by
    rintro φ ⟨hφ_lp, hφ_le⟩
    rw [norm_fderiv_alphaBetaPoissonIntegral_zero_eq_norm_mul_originFunc α β
      (memLp_one_iff_integrable.mp hφ_lp), alphaBetaOriginFunc_def]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hbd (f : ℂ → ℂ) (hf : Continuous f) (hfn : ∀ᵐ ζ ∂unitCircleMeasure, ‖f ζ‖ ≤ 1) :
        ‖∫ ζ, f ζ * φ ζ ∂unitCircleMeasure‖ ≤ 1 := by
      have htop : eLpNorm f ⊤ unitCircleMeasure ≤ 1 :=
        (eLpNorm_le_of_ae_bound (C := 1) hf.aestronglyMeasurable hfn).trans (by simp)
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        ((TauCeti.enorm_integral_mul_le (p := ⊤) (q := 1)).trans
          ((mul_le_mul' htop hφ_le).trans_eq (one_mul 1)))
    have h1 : ‖∫ ζ, star ζ * φ ζ ∂unitCircleMeasure‖ ≤ 1 :=
      hbd star continuous_star (ae_norm_eq_one_unitCircleMeasure.mono fun _ h ↦ by simp [h])
    have h2 : ‖∫ ζ, ζ * φ ζ ∂unitCircleMeasure‖ ≤ 1 :=
      hbd id continuous_id (ae_norm_eq_one_unitCircleMeasure.mono fun _ h ↦ h.le)
    nlinarith [norm_nonneg (α + 1), norm_nonneg (β + 1)]
  refine ⟨by rintro _ ⟨φ, hφ, rfl⟩; exact hupper φ hφ, fun b hb ↦ ?_⟩
  let S : ℝ → Set ℂ := fun ε ↦ {ζ : ℂ | 0 < ζ.arg ∧ ζ.arg ≤ ε}
  let φε : ℝ → ℂ → ℂ := fun ε ↦ (S ε).indicator (fun _ ↦ ((2 * π / ε : ℝ) : ℂ))
  have hS_meas : ∀ ε, MeasurableSet (S ε) := fun ε ↦
    (measurableSet_lt measurable_const Complex.measurable_arg).inter
      (measurableSet_le Complex.measurable_arg measurable_const)
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      MemLp (φε ε) 1 unitCircleMeasure ∧ eLpNorm (φε ε) 1 unitCircleMeasure ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    have hmeas : AEStronglyMeasurable (φε ε) unitCircleMeasure :=
      (measurable_const.indicator (hS_meas ε)).aestronglyMeasurable
    have hpos : 0 ≤ 2 * π / ε := (div_pos Real.two_pi_pos hε.1).le
    have hlp : MemLp (φε ε) 1 unitCircleMeasure := MemLp.of_bound hmeas (2 * π / ε)
      (ae_of_all _ fun ζ ↦ by by_cases hζ : ζ ∈ S ε <;> simp [φε, hζ, abs_of_pos hε.1, hpos])
    refine ⟨hlp, ?_⟩
    have hnorm_eq : ((∫ ζ, ‖φε ε ζ‖ ∂unitCircleMeasure : ℝ) : ℂ) = 1 := by
      rw [← integral_complex_ofReal, show (fun ζ ↦ ((‖φε ε ζ‖ : ℝ) : ℂ)) = fun ζ ↦
          (1 : ℂ) * {ζ : ℂ | 0 < ζ.arg ∧ ζ.arg ≤ ε}.indicator
            (fun _ ↦ ((2 * π / ε : ℝ) : ℂ)) ζ from funext fun ζ ↦ by
          by_cases hζ : ζ ∈ S ε <;> simp [φε, S, hζ, abs_of_pos hε.1],
        arc_integral_eq_inv_mul_interval hε.1 hε.2 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ rfl)]
      simp [hε.1.ne']
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas,
      ← ofReal_integral_norm_eq_lintegral_eNorm (memLp_one_iff_integrable.mp hlp),
      Complex.ofReal_injective (hnorm_eq.trans ofReal_one.symm), ENNReal.ofReal_one]
  have harc (a : ℂ) (f : ℂ → ℂ) (hf : ∀ θ, f (unitCircleParam θ) = Complex.exp (a * (θ : ℂ))) :
      Tendsto (fun ε : ℝ ↦ ∫ ζ, f ζ * φε ε ζ ∂unitCircleMeasure) (𝓝[>] 0) (𝓝 1) :=
    (tendsto_inv_mul_integral_exp_nhdsGT a).congr' (by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
      exact (arc_integral_eq_inv_mul_interval hε.1 hε.2 f _ hf).symm)
  have h1 : Tendsto (fun ε : ℝ ↦ ∫ ζ, star ζ * φε ε ζ ∂unitCircleMeasure) (𝓝[>] 0) (𝓝 1) :=
    harc (-I) star fun θ ↦ by
      rw [star_unitCircleParam, unitCircleParam_def]; congr 1; push_cast; ring
  have h2 : Tendsto (fun ε : ℝ ↦ ∫ ζ, ζ * φε ε ζ ∂unitCircleMeasure) (𝓝[>] 0) (𝓝 1) :=
    harc I id fun θ ↦ by rw [id, unitCircleParam_def]
  have hI : Tendsto (fun ε : ℝ ↦ alphaBetaOriginFunc α β (φε ε))
      (𝓝[>] 0) (𝓝 (‖α + 1‖ + ‖β + 1‖)) := by
    simpa [alphaBetaOriginFunc_def] using
      (h1.norm.const_mul ‖α + 1‖).add (h2.norm.const_mul ‖β + 1‖)
  exact le_of_tendsto ((hI.const_mul ‖alphaBetaNormConst α β‖).congr' (hmem.mono fun ε hε ↦
    (norm_fderiv_alphaBetaPoissonIntegral_zero_eq_norm_mul_originFunc α β
      (memLp_one_iff_integrable.mp hε.1)).symm)) (hmem.mono fun ε hε ↦ hb ⟨φε ε, hε, rfl⟩)

/-- **`Theorem \ref{Df0Lp}` at `p = \infty, q = 1`** (`main.tex:409-417, 438`):
for `p = \infty, q = 1`, the original printed formula `printedDf0LpRhs \alpha \beta 1` is exact. -/
theorem theorem_Df0Lp_top {α β : ℂ} (hαβ : IsAdmissibleParams α β) :
    IsGreatest
      ((fun φ : ℂ → ℂ ↦ ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ) 0‖) ''
        {φ | MemLp φ ⊤ unitCircleMeasure ∧ eLpNorm φ ⊤ unitCircleMeasure ≤ 1})
      (printedDf0LpRhs α β 1) := by
  simpa [printedDf0LpRhs_def, div_eq_mul_inv, mul_assoc] using theorem_Df0Lp_repaired_gt_one hαβ
    (p := ⊤) (q := 1) (by simp) (inferInstance : (⊤ : ℝ≥0∞).HolderConjugate 1)

/-! ### Elliptic and Hypergeometric Origin Integral Identities (`main.tex:438-446`) -/

/-- Positivity of `k = 2\sqrt{l_1 l_2} / (l_1 + l_2)` for `0 < l_1, l_2`. -/
theorem originEllipticModulus_pos {l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) :
    0 < 2 * Real.sqrt (l₁ * l₂) / (l₁ + l₂) :=
  div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos h₁ h₂))) (add_pos h₁ h₂)

/-- Upper bound `k \le 1` on `k = 2\sqrt{l_1 l_2} / (l_1 + l_2)` for `0 < l_1, l_2`. -/
theorem originEllipticModulus_le_one {l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) :
    2 * Real.sqrt (l₁ * l₂) / (l₁ + l₂) ≤ 1 := by
  rw [div_le_one (add_pos h₁ h₂)]
  have hsq : (2 * Real.sqrt (l₁ * l₂)) ^ 2 ≤ (l₁ + l₂) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_pos h₁ h₂).le]; nlinarith [sq_nonneg (l₁ - l₂)]
  nlinarith [Real.sqrt_nonneg (l₁ * l₂), add_pos h₁ h₂]

/-- **Elliptic integral identity (`main.tex:440-443`)**: for `0 < l_1, l_2`,
`\int_{-\pi}^{\pi} |l_1 + l_2 e^{2it}| dt = 4(l_1 + l_2) E(k)` where
`k = 2\sqrt{l_1 l_2}/(l_1 + l_2)`. -/
theorem intervalIntegral_norm_add_exp_eq_legendreEc {l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) :
    ∫ t in (-π)..π, ‖((l₁ : ℝ) : ℂ) + ((l₂ : ℝ) : ℂ) * Complex.exp (2 * (t : ℂ) * I)‖ =
      4 * (l₁ + l₂) * TauCeti.Real.legendreEc (2 * Real.sqrt (l₁ * l₂) / (l₁ + l₂)) := by
  set k : ℝ := 2 * Real.sqrt (l₁ * l₂) / (l₁ + l₂); have hsum_pos : 0 < l₁ + l₂ := add_pos h₁ h₂
  have hfun : (fun t : ℝ ↦ ‖((l₁ : ℝ) : ℂ) + ((l₂ : ℝ) : ℂ) * Complex.exp (2 * (t : ℂ) * I)‖) =
      fun t : ℝ ↦ (l₁ + l₂) * (1 - k ^ 2 * Real.sin t ^ 2) ^ (1 / 2 : ℝ) := funext fun t ↦ by
    have hk_sq : k ^ 2 = 4 * (l₁ * l₂) / (l₁ + l₂) ^ 2 := by
      dsimp only [k]; rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos h₁ h₂).le]; ring
    have hsin_le : k ^ 2 * Real.sin t ^ 2 ≤ 1 := by
      have : k ^ 2 ≤ 1 := by
        nlinarith [originEllipticModulus_pos h₁ h₂, originEllipticModulus_le_one h₁ h₂]
      nlinarith [Real.sin_sq_le_one t, sq_nonneg (Real.sin t)]
    have hsq : ‖((l₁ : ℝ) : ℂ) + ((l₂ : ℝ) : ℂ) * Complex.exp (2 * (t : ℂ) * I)‖ ^ 2 =
        ((l₁ + l₂) * Real.sqrt (1 - k ^ 2 * Real.sin t ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hsin_le), norm_sq_add_mul_exp_two_mul_I,
        Real.cos_two_mul, Real.cos_sq', hk_sq]; field_simp [hsum_pos.ne']; ring
    have hnorm := congr_arg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hsum_pos.le (Real.sqrt_nonneg _)),
      Real.sqrt_eq_rpow] at hnorm
  have hcont := TauCeti.Real.continuous_legendreE_integrand k
  have hint : ∫ t in (-π)..π, (1 - k ^ 2 * Real.sin t ^ 2) ^ (1 / 2 : ℝ) =
      4 * TauCeti.Real.legendreEc k := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-π) 0)
        (hcont.intervalIntegrable 0 π), intervalIntegral.integral_symm 0 (-π),
      ← TauCeti.Real.legendreE_def (-π) k, ← TauCeti.Real.legendreE_def π k,
      TauCeti.Real.legendreE_neg, neg_neg, show TauCeti.Real.legendreE π k =
        2 * TauCeti.Real.legendreEc k by simpa using TauCeti.Real.legendreE_int_mul_pi k 1]; ring
  rw [hfun, intervalIntegral.integral_const_mul, hint]; ring

private lemma legendreEc_one_eq : TauCeti.Real.legendreEc 1 = 1 := by
  let f : ℝ → ℝ := fun t ↦ (1 - 1 ^ 2 * Real.sin t ^ 2) ^ (1 / 2 : ℝ)
  have hcont := TauCeti.Real.continuous_legendreE_integrand 1
  have hsplit : TauCeti.Real.legendreE π 1 =
      (∫ t in (0 : ℝ)..(π / 2), f t) + ∫ t in (π / 2)..π, f t := by
    rw [TauCeti.Real.legendreE_def]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (π / 2)) (hcont.intervalIntegrable (π / 2) π)).symm
  have hsym : ∫ t in (π / 2)..π, f t = ∫ t in (0 : ℝ)..(π / 2), f t := by
    have hc := intervalIntegral.integral_comp_sub_left f π (a := 0) (b := π / 2)
    rw [show π - π / 2 = π / 2 by ring, sub_zero] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [f, Real.sin_pi_sub]
  have hhalf : ∫ t in (0 : ℝ)..(π / 2), f t = 1 := by
    have hcongr : ∫ t in (0 : ℝ)..(π / 2), f t = ∫ t in (0 : ℝ)..(π / 2), Real.cos t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
      have hcos : 0 ≤ Real.cos t :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
      dsimp only [f]
      rw [one_pow, one_mul,
        show 1 - Real.sin t ^ 2 = Real.cos t ^ 2 by linarith [Real.sin_sq_add_cos_sq t],
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hcos]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_sin t)
      (Real.continuous_cos.intervalIntegrable 0 (π / 2)),
      Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have h2 : TauCeti.Real.legendreE π 1 = 2 * TauCeti.Real.legendreEc 1 := by
    simpa using TauCeti.Real.legendreE_int_mul_pi 1 1
  linarith

/-- Complete elliptic integral of the second kind in Gauss hypergeometric form on `[0, 1]`,
covering both `k < 1` and the endpoint `k = 1` (`main.tex:443-444`). -/
theorem legendreEc_eq_pi_div_two_mul_ordinaryHypergeometric {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    TauCeti.Real.legendreEc k =
      (π / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (-1 / 2) 1 (k ^ 2) := by
  rcases lt_or_eq_of_le hk1 with hk_lt | rfl
  · rw [TauCeti.Real.legendreEc_eq_ordinaryHypergeometric (by nlinarith : k ^ 2 < 1),
      ordinaryHypergeometric_symm]
  · rw [one_pow, legendreEc_one_eq, ordinaryHypergeometric_eq_tsum]
    simp only [smul_eq_mul, one_pow, mul_one]; symm
    change π / 2 * (∑' n : ℕ, ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (-1 / 2) 1 n) = 1
    rw [Real.tsum_ordinaryHypergeometricCoefficient (fun n ↦ by positivity) (by norm_num),
      Real.Gamma_one, show (1 : ℝ) - 1 / 2 - (-1 / 2) = 1 by norm_num, Real.Gamma_one,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) - (-1 / 2) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have hsq_ne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    nth_rw 1 [← Real.mul_self_sqrt Real.pi_pos.le]; field_simp [hsq_ne]

/-- **Hypergeometric identity (`main.tex:443-444`)**: for `0 < l_1, l_2`,
`4(l_1 + l_2) E(k) = 4(l_1 + l_2) (\pi / 2) {}_2F_1(1/2, -1/2; 1; k^2)`
where `k = 2\sqrt{l_1 l_2}/(l_1 + l_2)`. -/
theorem intervalIntegral_norm_add_exp_eq_hypergeometric {l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) :
    4 * (l₁ + l₂) * TauCeti.Real.legendreEc (2 * Real.sqrt (l₁ * l₂) / (l₁ + l₂)) =
      4 * (l₁ + l₂) * (π / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (-1 / 2) 1
        ((2 * Real.sqrt (l₁ * l₂) / (l₁ + l₂)) ^ 2) := by
  rw [legendreEc_eq_pi_div_two_mul_ordinaryHypergeometric
    (originEllipticModulus_pos h₁ h₂).le (originEllipticModulus_le_one h₁ h₂)]; ring

/-! ### `Proposition \ref{Df0infty}` (`main.tex:448-459`) -/

private lemma printedDf0LpRhs_one_eq_originSchwarzPickConst {α β : ℂ}
    (hαβ : IsAdmissibleParams α β) : printedDf0LpRhs α β 1 = originSchwarzPickConst α β := by
  rw [printedDf0LpRhs_def, originSchwarzPickConst_def, div_one, Real.rpow_one]
  simp_rw [Real.rpow_one, norm_mul]
  rw [intervalIntegral_norm_add_exp_eq_legendreEc
    (norm_pos_iff.mpr hαβ.alpha_add_one_ne_zero) (norm_pos_iff.mpr hαβ.beta_add_one_ne_zero)]
  field_simp [Real.pi_ne_zero]; ring

/-- **`Proposition \ref{Df0infty}` (`main.tex:448-459`)**: for admissible `(\alpha, \beta)` and
`\varphi \in L^\infty(\mathbb{T})`,
`\|DP_{\alpha,\beta}[\varphi](0)\| \le D(\alpha, \beta) \|\varphi\|_\infty`. -/
theorem proposition_Df0infty {α β : ℂ} (hαβ : IsAdmissibleParams α β) {φ : ℂ → ℂ}
    (hφ : MemLp φ ⊤ unitCircleMeasure) :
    ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ) 0‖ ≤
      originSchwarzPickConst α β * (eLpNorm φ ⊤ unitCircleMeasure).toReal := by
  have hle := norm_fderiv_alphaBetaPoissonIntegral_zero_le_of_memLp α β
    (p := ⊤) (q := 1) (by simp) (inferInstance : (⊤ : ℝ≥0∞).HolderConjugate 1) hφ
  have hrhs : ‖alphaBetaNormConst α β‖ * ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖((‖α + 1‖ : ℝ) : ℂ) +
        ((‖β + 1‖ : ℝ) : ℂ) * Complex.exp (2 * (t : ℂ) * I)‖ ^ (1 : ℝ≥0∞).toReal) ^
      (1 / (1 : ℝ≥0∞).toReal) = originSchwarzPickConst α β := by
    rw [← printedDf0LpRhs_one_eq_originSchwarzPickConst hαβ, printedDf0LpRhs_def]
    simp [div_eq_mul_inv, mul_assoc]
  rwa [mul_assoc, mul_comm (eLpNorm φ ⊤ unitCircleMeasure).toReal, ← mul_assoc, hrhs] at hle

/-- **Sharpness of `Proposition \ref{Df0infty}` (`main.tex:458`)**: `D(\alpha, \beta)` is the
best possible constant, attained on the unit ball of `L^\infty(\mathbb{T})`. -/
theorem proposition_Df0infty_sharp {α β : ℂ} (hαβ : IsAdmissibleParams α β) :
    IsGreatest
      ((fun φ : ℂ → ℂ ↦ ‖fderiv ℝ (alphaBetaPoissonIntegral α β φ) 0‖) ''
        {φ | MemLp φ ⊤ unitCircleMeasure ∧ eLpNorm φ ⊤ unitCircleMeasure ≤ 1})
      (originSchwarzPickConst α β) := by
  rw [← printedDf0LpRhs_one_eq_originSchwarzPickConst hαβ]; exact theorem_Df0Lp_top hαβ

/-! ### `Remark \ref{remark1}`: $T_\alpha$-Harmonic Specialization and Colonna's `4/\pi` Bound -/

private lemma originSchwarzPickConst_half_real {α : ℝ} (hα : -1 < α) :
    originSchwarzPickConst ((α / 2 : ℝ) : ℂ) ((α / 2 : ℝ) : ℂ) =
      (2 * (α + 2) / π) * (Real.Gamma (α / 2 + 1) ^ 2 / Real.Gamma (α + 1)) := by
  have h1 : 0 < α / 2 + 1 := by linarith
  have hnorm : ‖((α / 2 : ℝ) : ℂ) + 1‖ = α / 2 + 1 := by
    rw [show ((α / 2 : ℝ) : ℂ) + 1 = ((α / 2 + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg h1.le]
  have hk_eq : 2 * Real.sqrt ‖(((α / 2 : ℝ) : ℂ) + 1) * (((α / 2 : ℝ) : ℂ) + 1)‖ /
      (‖((α / 2 : ℝ) : ℂ) + 1‖ + ‖((α / 2 : ℝ) : ℂ) + 1‖) = 1 := by
    rw [norm_mul, hnorm, ← sq, Real.sqrt_sq h1.le]
    field_simp [(by linarith : (0 : ℝ) < α + 2).ne']; ring
  have hc_norm : ‖alphaBetaNormConst ((α / 2 : ℝ) : ℂ) ((α / 2 : ℝ) : ℂ)‖ =
      Real.Gamma (α / 2 + 1) ^ 2 / Real.Gamma (α + 1) := by
    rw [alphaBetaNormConst_diag_real, show 2 * (α / 2) + 1 = α + 1 by ring, Complex.norm_real]
    exact Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.Gamma_pos_of_pos (by linarith)).le)
  rw [originSchwarzPickConst_def, hk_eq, hnorm, legendreEc_one_eq, hc_norm]; ring

/-- **`Remark \ref{remark1}` (`main.tex:462-467`, `T_\alpha`-harmonic Poisson specialization)**:
for real `\alpha > -1` and `\varphi \in L^\infty(\mathbb{T})`,
`\|DP_{\alpha/2,\alpha/2}[\varphi](0)\| \le
\frac{2(\alpha+2)}{\pi}\frac{\Gamma^2(\alpha/2+1)}{\Gamma(\alpha+1)} \|\varphi\|_\infty`. -/
theorem remark1_tAlpha_poisson {α : ℝ} (hα : -1 < α) {φ : ℂ → ℂ}
    (hφ : MemLp φ ⊤ unitCircleMeasure) :
    ‖fderiv ℝ (alphaBetaPoissonIntegral ((α / 2 : ℝ) : ℂ) ((α / 2 : ℝ) : ℂ) φ) 0‖ ≤
      (2 * (α + 2) / π) * (Real.Gamma (α / 2 + 1) ^ 2 / Real.Gamma (α + 1)) *
        (eLpNorm φ ⊤ unitCircleMeasure).toReal := by
  have hle := proposition_Df0infty (isAdmissibleParams_half_real hα) hφ
  rwa [originSchwarzPickConst_half_real hα] at hle

/-- **`Remark \ref{remark1}` (`main.tex:471`, Colonna's estimate at the origin)**:
at `\alpha = 0` (classical harmonic Poisson extension `P_{0,0}[\varphi]`),
`\|DP_{0,0}[\varphi](0)\| \le \frac{4}{\pi} \|\varphi\|_\infty`. -/
theorem remark1_colonna_origin {φ : ℂ → ℂ} (hφ : MemLp φ ⊤ unitCircleMeasure) :
    ‖fderiv ℝ (alphaBetaPoissonIntegral 0 0 φ) 0‖ ≤
      (4 / π) * (eLpNorm φ ⊤ unitCircleMeasure).toReal := by
  have h := remark1_tAlpha_poisson (α := 0) (by norm_num) hφ
  norm_num [Real.Gamma_one] at h; exact h

end Papers.arxiv_2312_06894
