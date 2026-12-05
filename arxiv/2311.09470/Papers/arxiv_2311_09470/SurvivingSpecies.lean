module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Clenet, François Massol, Jamal
   Najim, "Impact of a block structure on the Lotka-Volterra model", arXiv:2311.09470 (v1),
   https://arxiv.org/abs/2311.09470. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2311_09470.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
/-! # Surviving Species Heuristics, Conditional Moments, and Truncated Gaussian Abundances
Surviving-species properties for the block-structured Lotka-Volterra model (`arXiv:2311.09470v1`,
Section 3 `\label{sec:surviving_species}`, Appendix C `\label{app:proof_heuristics}`, and
Appendix E.3–E.4
`\label{heur:properties_b_blocs}`). Relies only on standard Lean axioms. Source discrepancies:
None. -/
public section
namespace Papers.arxiv_2311_09470
noncomputable section
open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix NNReal Topology

/-! ### 1. Closed-Form Gaussian Conditional Tail Moments -/
/-- The upper tail `1 - Φ(δ)` of the standard Gaussian distribution is strictly positive. -/
theorem one_sub_stdNormalCDF_pos (δ : ℝ) : 0 < 1 - stdNormalCDF δ := by
  rw [one_sub_stdNormalCDF_eq_gaussianQ]; exact gaussianQ_pos δ
/-- The upper tail `1 - Φ(δ)` of the standard Gaussian distribution is strictly below `1`. -/
theorem one_sub_stdNormalCDF_lt_one (δ : ℝ) : 1 - stdNormalCDF δ < 1 := by
  rw [one_sub_stdNormalCDF_eq_gaussianQ]; exact gaussianQ_lt_one δ
private lemma int_pdf : Integrable (gaussianPDFReal 0 1) :=
  integrable_of_integral_eq_one (integral_gaussianPDFReal_eq_one 0 one_ne_zero)
private lemma int_mul_pdf_iff {g : ℝ → ℝ} :
    Integrable (fun u : ℝ ↦ g u * gaussianPDFReal 0 1 u) ↔ Integrable g (gaussianReal 0 1) := by
  simpa [smul_eq_mul, mul_comm] using
    (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero (g := g)).symm
private lemma int_mul_pdf : Integrable (fun u : ℝ ↦ u * gaussianPDFReal 0 1 u) :=
  int_mul_pdf_iff.mpr ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable one_le_two)
private lemma int_sq_mul_pdf : Integrable (fun u : ℝ ↦ u ^ 2 * gaussianPDFReal 0 1 u) :=
  int_mul_pdf_iff.mpr ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq)
private lemma tendsto_pdf_atTop : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have hsub : Tendsto (fun u : ℝ ↦ -(u ^ 2 / 2)) atTop atBot := Filter.tendsto_neg_atTop_atBot.comp
    ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const zero_lt_two)
  have hexp := (Real.tendsto_exp_atBot.const_mul (Real.sqrt (2 * Real.pi))⁻¹).comp hsub
  simpa only [mul_zero] using hexp.congr fun u ↦ (gaussianPDFReal_zero_one u).symm
private lemma tendsto_mul_pdf : Tendsto (fun u : ℝ ↦ u * gaussianPDFReal 0 1 u) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [pow_one, mul_zero] using Tendsto.const_mul (Real.sqrt (2 * Real.pi))⁻¹
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1))
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
        exact mul_nonneg hu (gaussianPDFReal_nonneg 0 1 u))
    (by filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
        rw [gaussianPDFReal_zero_one, mul_left_comm]; gcongr; nlinarith)
private lemma setIntegral_mul_pdf_Ioi (δ : ℝ) :
    (∫ u in Set.Ioi δ, u * gaussianPDFReal 0 1 u) = gaussianPDFReal 0 1 δ := by
  have hd : ∀ u ∈ Set.Ici δ, HasDerivAt (fun x ↦ -gaussianPDFReal 0 1 x)
      (u * gaussianPDFReal 0 1 u) u := fun u _ ↦ by
    convert (hasDerivAt_gaussianPDFReal 0 1 u).fun_neg using 1; simp
  linarith [integral_Ioi_of_hasDerivAt_of_tendsto' hd int_mul_pdf.integrableOn
    (by simpa using tendsto_pdf_atTop.neg)]
/-- Closed-form conditional mean `E[Z | Z > δ] = φ(δ) / Q(δ)` above threshold `δ`. -/
theorem condStdNormalMean_eq (δ : ℝ) :
    condStdNormalMean δ = gaussianPDFReal 0 1 δ / gaussianQ δ := by
  rw [condStdNormalMean_def, setIntegral_mul_pdf_Ioi, div_eq_inv_mul]
/-- The conditional Gaussian tail mean equals the reciprocal Mills ratio `(R(δ))⁻¹`. -/
theorem condStdNormalMean_eq_inv_millsRatio (δ : ℝ) : condStdNormalMean δ = (millsRatio δ)⁻¹ := by
  rw [condStdNormalMean_eq, millsRatio_def, inv_div]
/-- The conditional Gaussian tail mean `E[Z | Z > δ]` is strictly positive for all `δ : ℝ`. -/
theorem condStdNormalMean_pos (δ : ℝ) : 0 < condStdNormalMean δ := by
  rw [condStdNormalMean_eq]; exact div_pos (gaussianPDFReal_pos 0 1 δ one_ne_zero) (gaussianQ_pos δ)
private lemma setIntegral_sq_mul_pdf_Ioi (δ : ℝ) : (∫ u in Set.Ioi δ, u ^ 2 * gaussianPDFReal 0 1 u)
    = gaussianQ δ + δ * gaussianPDFReal 0 1 δ := by
  have hderiv : ∀ u ∈ Set.Ici δ, HasDerivAt (fun x ↦ -x * gaussianPDFReal 0 1 x)
      (u ^ 2 * gaussianPDFReal 0 1 u - gaussianPDFReal 0 1 u) u := fun u _ ↦ by
    convert ((hasDerivAt_id u).fun_neg).fun_mul (hasDerivAt_gaussianPDFReal 0 1 u) using 1
    · rfl
    · dsimp only [id_eq]; simp; ring
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (int_sq_mul_pdf.sub int_pdf).integrableOn (by simpa [neg_mul] using tendsto_mul_pdf.neg)
  rw [integral_sub int_sq_mul_pdf.integrableOn int_pdf.integrableOn,
    ← gaussianQ_eq_integral_gaussianPDFReal] at hibp; linarith
/-- Closed-form conditional second moment `E[Z^2 | Z > δ] = 1 + δ φ(δ) / Q(δ)`. -/
theorem condStdNormalSqMean_eq (δ : ℝ) :
    condStdNormalSqMean δ = 1 + δ * (gaussianPDFReal 0 1 δ / gaussianQ δ) := by
  rw [condStdNormalSqMean_def, setIntegral_sq_mul_pdf_Ioi]; have := gaussianQ_ne_zero δ; field_simp
private lemma quad_gaussian_tail (δ a b c : ℝ) :
    Integrable ((Set.Ioi δ).indicator fun u ↦ (a + b * u + c * u ^ 2) * gaussianPDFReal 0 1 u) ∧
    (∫ u in Set.Ioi δ, (a + b * u + c * u ^ 2) * gaussianPDFReal 0 1 u) = a * gaussianQ δ +
      b * gaussianPDFReal 0 1 δ + c * (gaussianQ δ + δ * gaussianPDFReal 0 1 δ) := by
  have h0 := int_pdf.const_mul a; have h1 := int_mul_pdf.const_mul b
  have h2 := int_sq_mul_pdf.const_mul c
  have h01 : Integrable (fun u ↦ a * gaussianPDFReal 0 1 u + b * (u * gaussianPDFReal 0 1 u)) :=
    h0.add h1
  have heq : (fun u ↦ (a + b * u + c * u ^ 2) * gaussianPDFReal 0 1 u) = fun u ↦
      (a * gaussianPDFReal 0 1 u + b * (u * gaussianPDFReal 0 1 u)) +
        c * (u ^ 2 * gaussianPDFReal 0 1 u) := by ext u; ring
  refine ⟨by rw [heq]; exact (h01.add h2).indicator measurableSet_Ioi, ?_⟩
  rw [heq, integral_add h01.integrableOn h2.integrableOn, integral_add h0.integrableOn
    h1.integrableOn, integral_const_mul, integral_const_mul, integral_const_mul,
    ← gaussianQ_eq_integral_gaussianPDFReal, setIntegral_mul_pdf_Ioi, setIntegral_sq_mul_pdf_Ioi]
private lemma pos_one_add_mul_iff {Δ u : ℝ} (hΔ : 0 < Δ) : 0 < 1 + Δ * u ↔ -Δ⁻¹ < u := by
  have : Δ * (-Δ⁻¹) = -1 := by have := hΔ.ne'; field_simp
  constructor <;> intro h <;> nlinarith
private lemma max_one_add_mul_eq_ind {Δ : ℝ} (hΔ : 0 < Δ) (u : ℝ) :
    max (1 + Δ * u) 0 = (Set.Ioi (-Δ⁻¹)).indicator (fun x ↦ 1 + Δ * x) u := by
  by_cases hu : -Δ⁻¹ < u
  · rw [Set.indicator_of_mem (show u ∈ Set.Ioi (-Δ⁻¹) from hu),
      max_eq_left ((pos_one_add_mul_iff hΔ).mpr hu).le]
  · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (-Δ⁻¹) from hu),
      max_eq_right (not_lt.mp fun hp ↦ hu ((pos_one_add_mul_iff hΔ).mp hp))]
private lemma max_sq_mul_pdf_eq_ind {Δ : ℝ} (hΔ : 0 < Δ) :
    (fun u : ℝ ↦ (max (1 + Δ * u) 0) ^ 2 * gaussianPDFReal 0 1 u) = (Set.Ioi (-Δ⁻¹)).indicator
      (fun u ↦ (1 + 2 * Δ * u + Δ ^ 2 * u ^ 2) * gaussianPDFReal 0 1 u) := by
  ext u; rw [max_one_add_mul_eq_ind hΔ u]; by_cases hu : u ∈ Set.Ioi (-Δ⁻¹)
  · simp only [Set.indicator_of_mem hu]; ring
  · simp [Set.indicator_of_notMem hu]
private lemma truncGauss_sq_closed {Δ : ℝ} (hΔ : 0 < Δ) : (1 - stdNormalCDF (-Δ⁻¹)) *
    (1 + 2 * Δ * condStdNormalMean (-Δ⁻¹) + Δ ^ 2 * condStdNormalSqMean (-Δ⁻¹)) =
    (1 + Δ ^ 2) * gaussianQ (-Δ⁻¹) + Δ * gaussianPDFReal 0 1 (-Δ⁻¹) := by
  rw [one_sub_stdNormalCDF_eq_gaussianQ, condStdNormalMean_eq, condStdNormalSqMean_eq]
  linear_combination (2 * Δ - Δ ^ 2 * Δ⁻¹) * mul_div_cancel₀ (gaussianPDFReal 0 1 (-Δ⁻¹))
    (gaussianQ_ne_zero (-Δ⁻¹)) - gaussianPDFReal 0 1 (-Δ⁻¹) * Δ * mul_inv_cancel₀ hΔ.ne'
/-- Integral identity equating `(1 - Φ(-Δ⁻¹)) E[(1 + Δ Z)^2 | Z > -Δ⁻¹]` to `E[(max(1+ΔZ,0))^2]`. -/
theorem truncatedGaussian_secondMoment_eq_integral {Δ : ℝ} (hΔ : 0 < Δ) : (1 - stdNormalCDF (-Δ⁻¹))
    * (1 + 2 * Δ * condStdNormalMean (-Δ⁻¹) + Δ ^ 2 * condStdNormalSqMean (-Δ⁻¹)) =
      ∫ u : ℝ, (max (1 + Δ * u) 0) ^ 2 * gaussianPDFReal 0 1 u := by
  rw [max_sq_mul_pdf_eq_ind hΔ, integral_indicator measurableSet_Ioi,
    (quad_gaussian_tail (-Δ⁻¹) 1 (2 * Δ) (Δ ^ 2)).2, truncGauss_sq_closed hΔ]
  linear_combination gaussianPDFReal 0 1 (-Δ⁻¹) * Δ * mul_inv_cancel₀ hΔ.ne'

/-! ### 2. Truncated-Gaussian Second-Moment Map and Unconditional Fixed-Point Uniqueness -/
/-- Scalar truncated-Gaussian second-moment map `v ↦ E[(max(1 + √v Z, 0))^2]` for `Z ~ N(0, 1)`. -/
def truncSecondMoment (v : ℝ) : ℝ :=
  ∫ u : ℝ, (max (1 + Real.sqrt v * u) 0) ^ 2 * gaussianPDFReal 0 1 u
theorem truncSecondMoment_def : truncSecondMoment =
    fun v ↦ ∫ u : ℝ, (max (1 + Real.sqrt v * u) 0) ^ 2 * gaussianPDFReal 0 1 u := by rfl
theorem truncSecondMoment_apply (v : ℝ) : truncSecondMoment v =
    ∫ u : ℝ, (max (1 + Real.sqrt v * u) 0) ^ 2 * gaussianPDFReal 0 1 u := by rfl
private lemma truncSecondMoment_of_nonpos {v : ℝ} (hv : v ≤ 0) : truncSecondMoment v = 1 := by
  rw [truncSecondMoment_apply, Real.sqrt_eq_zero_of_nonpos hv]
  simpa using integral_gaussianPDFReal_eq_one 0 (v := 1) one_ne_zero
@[simp] theorem truncSecondMoment_zero : truncSecondMoment 0 = 1 :=
  truncSecondMoment_of_nonpos le_rfl
private lemma truncSecondMoment_eq_of_pos {v : ℝ} (hv : 0 < v) :
    truncSecondMoment v = (1 - stdNormalCDF (-(Real.sqrt v)⁻¹)) *
      (1 + 2 * Real.sqrt v * condStdNormalMean (-(Real.sqrt v)⁻¹) +
        v * condStdNormalSqMean (-(Real.sqrt v)⁻¹)) := by
  rw [truncSecondMoment_apply, ← truncatedGaussian_secondMoment_eq_integral (Real.sqrt_pos.mpr hv),
    Real.sq_sqrt hv.le]
private lemma truncSecondMoment_eq_closed {v : ℝ} (hv : 0 < v) : truncSecondMoment v =
    (1 + v) * gaussianQ (-(Real.sqrt v)⁻¹) + Real.sqrt v * gaussianPDFReal 0 1 (-(Real.sqrt v)⁻¹) :=
  by have hsqrt := Real.sqrt_pos.mpr hv; rw [truncSecondMoment_apply,
       ← truncatedGaussian_secondMoment_eq_integral hsqrt, truncGauss_sq_closed hsqrt,
       Real.sq_sqrt hv.le]
/-- Exact derivative `d/dv truncSecondMoment v = Q(-1/√v)` on `(0, ∞)` after cancellation. -/
theorem hasDerivAt_truncSecondMoment_of_pos {v : ℝ} (hv : 0 < v) :
    HasDerivAt truncSecondMoment (gaussianQ (-(Real.sqrt v)⁻¹)) v := by
  set s := Real.sqrt v with hs_def
  have hds : HasDerivAt Real.sqrt (1 / (2 * s)) v := Real.hasDerivAt_sqrt hv.ne'
  have hdq : HasDerivAt (fun x ↦ -(Real.sqrt x)⁻¹) ((1 / (2 * s)) / s ^ 2) v := by
    convert (hds.inv (Real.sqrt_pos.mpr hv).ne').fun_neg using 1; simp [s]; ring
  have hdQ : HasDerivAt (fun x ↦ gaussianQ (-(Real.sqrt x)⁻¹))
      (-gaussianPDFReal 0 1 (-s⁻¹) * ((1 / (2 * s)) / s ^ 2)) v :=
    HasDerivAt.comp (h₂ := gaussianQ) v (hasDerivAt_gaussianQ (-s⁻¹)) hdq
  have hdφ : HasDerivAt (fun x ↦ gaussianPDFReal 0 1 (-(Real.sqrt x)⁻¹))
      (s⁻¹ * gaussianPDFReal 0 1 (-s⁻¹) * ((1 / (2 * s)) / s ^ 2)) v :=
    HasDerivAt.comp (h₂ := gaussianPDFReal 0 1) v (by
      convert TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (-s⁻¹) using 1; simp) hdq
  have hsum : HasDerivAt (fun x ↦ (1 + x) * gaussianQ (-(Real.sqrt x)⁻¹) +
      Real.sqrt x * gaussianPDFReal 0 1 (-(Real.sqrt x)⁻¹)) (gaussianQ (-s⁻¹)) v := by
    convert (((hasDerivAt_id v).const_add 1).fun_mul hdQ).fun_add (hds.fun_mul hdφ) using 1
    · rfl
    · rw [← hs_def, id_eq, ← Real.sq_sqrt hv.le]; field_simp; ring
  exact hsum.congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hv] with x hx using truncSecondMoment_eq_closed hx)
/-- Continuity of `truncSecondMoment` on all of `ℝ` via dominated convergence. -/
theorem continuous_truncSecondMoment : Continuous truncSecondMoment := by
  rw [continuous_iff_continuousAt, truncSecondMoment_def]; intro v₀
  refine continuousAt_of_dominated (Eventually.of_forall fun v ↦
      (Continuous.aestronglyMeasurable (by fun_prop)).mul int_pdf.aestronglyMeasurable)
    (by filter_upwards [Iio_mem_nhds (lt_of_le_of_lt (le_abs_self v₀) (lt_add_one |v₀|))] with v hv
        refine Eventually.of_forall fun u ↦ ?_
        have hsq : (Real.sqrt v) ^ 2 ≤ |v₀| + 1 := (le_or_gt v 0).elim
          (fun h ↦ by rw [Real.sqrt_eq_zero_of_nonpos h]; nlinarith [abs_nonneg v₀])
          fun h ↦ by rw [Real.sq_sqrt h.le]; exact hv.le
        have hm : (max (1 + Real.sqrt v * u) 0) ^ 2 ≤ 2 + 2 * (|v₀| + 1) * u ^ 2 :=
          (le_total 0 (1 + Real.sqrt v * u)).elim (fun h ↦ by
            rw [max_eq_left h]; nlinarith [sq_nonneg (1 - Real.sqrt v * u),
              mul_le_mul_of_nonneg_right hsq (sq_nonneg u)])
            fun h ↦ by rw [max_eq_right h]; nlinarith [abs_nonneg v₀, sq_nonneg u]
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 1 u))]
        exact mul_le_mul_of_nonneg_right hm (gaussianPDFReal_nonneg 0 1 u))
    (((int_pdf.const_mul 2).add (int_sq_mul_pdf.const_mul (2 * (|v₀| + 1)))).congr
      (Eventually.of_forall fun u ↦ by simp [Pi.add_apply]; ring))
    (Eventually.of_forall fun u ↦ Continuous.continuousAt (by fun_prop))
private lemma strictMonoOn_truncSecondMoment : StrictMonoOn truncSecondMoment (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_truncSecondMoment.continuousOn ?_
  intro x hx; rw [interior_Ici] at hx
  rw [(hasDerivAt_truncSecondMoment_of_pos hx).deriv]; exact gaussianQ_pos _
/-- Lower bound `1 ≤ truncSecondMoment v` for all `v : ℝ`. -/
theorem one_le_truncSecondMoment (v : ℝ) : 1 ≤ truncSecondMoment v :=
  (le_or_gt v 0).elim (fun hv ↦ by rw [truncSecondMoment_of_nonpos hv]) fun hv ↦
    truncSecondMoment_zero ▸ (strictMonoOn_truncSecondMoment (Set.mem_Ici.mpr le_rfl) hv.le hv).le
/-- Global `1`-Lipschitz estimate `|truncSecondMoment v₁ - truncSecondMoment v₂| ≤ |v₁ - v₂|`. -/
theorem abs_truncSecondMoment_sub_le (v₁ v₂ : ℝ) :
    |truncSecondMoment v₁ - truncSecondMoment v₂| ≤ |v₁ - v₂| := by
  have hlip : LipschitzOnWith 1 truncSecondMoment (Set.Ici (0 : ℝ)) := by
    simpa [closure_Ioi] using (Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun x hx ↦ (hasDerivAt_truncSecondMoment_of_pos hx).differentiableAt) (fun x hx ↦ by
        rw [(hasDerivAt_truncSecondMoment_of_pos hx).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
          Real.norm_eq_abs, abs_of_pos (gaussianQ_pos _), NNReal.coe_one]
        exact (gaussianQ_lt_one _).le) (convex_Ioi 0)).closure
      (by simpa [closure_Ioi] using continuous_truncSecondMoment.continuousOn)
  have hclamp (v : ℝ) : truncSecondMoment (max v 0) = truncSecondMoment v :=
    (le_or_gt v 0).elim (fun hv ↦ by rw [max_eq_right hv, truncSecondMoment_of_nonpos hv]; simp)
      fun hv ↦ by rw [max_eq_left hv.le]
  have hd : |truncSecondMoment (max v₁ 0) - truncSecondMoment (max v₂ 0)| ≤ |max v₁ 0 - max v₂ 0| :=
    by simpa [Real.dist_eq] using hlip.dist_le_mul (max v₁ 0) (le_max_right v₁ 0)
         (max v₂ 0) (le_max_right v₂ 0)
  rw [← hclamp v₁, ← hclamp v₂]; exact hd.trans (abs_max_sub_max_le_abs v₁ v₂ 0)
/-- Dominance `‖(s ⊙ s) *ᵥ β‖_∞ ≤ ‖((s ⊙ s) + (s ⊙ s)ᵀ) * diag(β)‖_∞` for `β ≥ 0`. -/
theorem linftyVecNorm_strengthSqBetaVec_le_rightDiagBetaSymmSq {b : ℕ}
    (s : Matrix (Fin b) (Fin b) ℝ) {β : Fin b → ℝ} (hβ : ∀ j, 0 ≤ β j) :
    linftyVecNorm (strengthSqBetaVec s β) ≤ linftyMatNorm (rightDiagBetaSymmSq β s) := by
  rw [linftyVecNorm_le_iff (linftyMatNorm_nonneg _)]; intro i
  have hrow := (linftyMatNorm_le_iff (linftyMatNorm_nonneg (rightDiagBetaSymmSq β s))).mp le_rfl i
  rw [strengthSqBetaVec_apply, abs_of_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hβ j))]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hrow
  rw [rightDiagBetaSymmSq_apply, abs_of_nonneg (mul_nonneg (by positivity) (hβ j))]
  nlinarith [sq_nonneg (s j i), hβ j]
private def heurFixedPointMap {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ)
    (u : Fin b → ℝ) : Fin b → ℝ :=
  fun i ↦ truncSecondMoment (∑ j : Fin b, max (u j) 0 * β j * (s i j) ^ 2)
private lemma contractingWith_heurFixedPointMap {b : ℕ} {β : Fin b → ℝ}
    {s : Matrix (Fin b) (Fin b) ℝ} (hβ : ∀ j, 0 ≤ β j)
    (hnorm : linftyVecNorm (strengthSqBetaVec s β) < 1) :
    ContractingWith (⟨linftyVecNorm (strengthSqBetaVec s β), linftyVecNorm_nonneg _⟩ : ℝ≥0)
      (heurFixedPointMap β s) := by
  let K : ℝ≥0 := ⟨linftyVecNorm (strengthSqBetaVec s β), linftyVecNorm_nonneg _⟩
  refine ⟨hnorm, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm,
    pi_norm_le_iff_of_nonneg (mul_nonneg (NNReal.coe_nonneg K) (norm_nonneg _))]
  intro i; simp only [Pi.sub_apply, Real.norm_eq_abs, heurFixedPointMap, K]
  refine (abs_truncSecondMoment_sub_le _ _).trans ?_; rw [← Finset.sum_sub_distrib]
  calc |∑ j, (max (u₁ j) 0 * β j * (s i j) ^ 2 - max (u₂ j) 0 * β j * (s i j) ^ 2)|
      ≤ ∑ j, ‖u₁ - u₂‖ * ((s i j) ^ 2 * β j) := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ by
          rw [show max (u₁ j) 0 * β j * (s i j) ^ 2 - max (u₂ j) 0 * β j * (s i j) ^ 2 =
            (max (u₁ j) 0 - max (u₂ j) 0) * ((s i j) ^ 2 * β j) by ring, abs_mul,
            abs_of_nonneg (mul_nonneg (sq_nonneg _) (hβ j))]
          exact mul_le_mul_of_nonneg_right ((abs_max_sub_max_le_abs (u₁ j) (u₂ j) 0).trans
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u₁ - u₂) j))
            (mul_nonneg (sq_nonneg _) (hβ j)))
    _ ≤ linftyVecNorm (strengthSqBetaVec s β) * ‖u₁ - u₂‖ := by
        rw [← Finset.mul_sum, ← strengthSqBetaVec_apply, mul_comm]
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
          ((linftyVecNorm_le_iff (linftyVecNorm_nonneg _)).mp le_rfl i)) (norm_nonneg _)
/-- Existence and uniqueness of `(p^*, σ^*)` when `β > 0`, rows of `s` are nonzero, and
`‖(s ⊙ s) *ᵥ β‖_∞ < 1`. -/
theorem existsUnique_isSurvivingHeuristicsSolution_of_strengthSqBetaVec_lt_one {b : ℕ}
    {β : Fin b → ℝ} {s : Matrix (Fin b) (Fin b) ℝ} (hβ : ∀ j, 0 < β j)
    (hs : ∀ i, ∃ j, s i j ≠ 0) (hnorm : linftyVecNorm (strengthSqBetaVec s β) < 1) :
    ∃! ps : (Fin b → ℝ) × (Fin b → ℝ), IsSurvivingHeuristicsSolution β s ps.1 ps.2 := by
  have hsum_pos : ∀ {w : Fin b → ℝ}, (∀ j, 0 < w j) → ∀ i, 0 < ∑ j, w j * β j * (s i j) ^ 2 :=
    fun hw i ↦ let ⟨j₀, hj₀⟩ := hs i; Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (mul_nonneg (hw j).le (hβ j).le) (sq_nonneg _))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (mul_pos (hw j₀) (hβ j₀)) (sq_pos_of_ne_zero hj₀)⟩
  have hcontr := contractingWith_heurFixedPointMap (fun j ↦ (hβ j).le) hnorm
  obtain ⟨uStar, huFix, -, -⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
  have huGe : ∀ i, 1 ≤ uStar i := fun i ↦ congrFun huFix i ▸ one_le_truncSecondMoment _
  have hvPos := hsum_pos (w := uStar) fun j ↦ by linarith [huGe j]
  let ΔS (i : Fin b) := Real.sqrt (∑ j, uStar j * β j * (s i j) ^ 2)
  let pS (i : Fin b) := 1 - stdNormalCDF (-(ΔS i)⁻¹)
  let qS (i : Fin b) := 1 + 2 * ΔS i * condStdNormalMean (-(ΔS i)⁻¹) +
    (ΔS i) ^ 2 * condStdNormalSqMean (-(ΔS i)⁻¹)
  have hpq : ∀ i, pS i * qS i = uStar i := fun i ↦ by
    have h1 : uStar i = truncSecondMoment (∑ j, uStar j * β j * (s i j) ^ 2) := by
      simpa [heurFixedPointMap, fun j ↦ max_eq_left (by linarith [huGe j] : 0 ≤ uStar j)] using
        congrFun huFix.symm i
    simp only [h1, truncSecondMoment_eq_of_pos (hvPos i), pS, qS, ΔS, Real.sq_sqrt (hvPos i).le]
  have hqPos : ∀ i, 0 < qS i := fun i ↦
    (mul_pos_iff_of_pos_left (one_sub_stdNormalCDF_pos _)).mp (by linarith [hpq i, huGe i])
  have hΔS : ∀ i, heurDelta β s pS (fun j ↦ Real.sqrt (qS j)) i = ΔS i := fun i ↦ by
    simp only [heurDelta_apply, Real.sq_sqrt (hqPos _).le, hpq, ΔS]
  refine ⟨(pS, fun i ↦ Real.sqrt (qS i)), ?_, ?_⟩
  · dsimp only; rw [isSurvivingHeuristicsSolution_iff]
    exact ⟨fun i ↦ ⟨one_sub_stdNormalCDF_pos _, Real.sqrt_pos.mpr (hqPos i)⟩,
      fun i ↦ by rw [heurThreshold_apply, hΔS],
      fun i ↦ by rw [Real.sq_sqrt (hqPos i).le, heurThreshold_apply, hΔS]⟩
  · rintro ⟨p, σ⟩ hps; dsimp only at hps
    rcases isSurvivingHeuristicsSolution_iff.mp hps with ⟨hpos, hp_eq, hσ_eq⟩
    let u (i : Fin b) := p i * (σ i) ^ 2
    have hu_pos : ∀ i, 0 < u i := fun i ↦ mul_pos (hpos i).1 (sq_pos_of_pos (hpos i).2)
    have hvu := hsum_pos hu_pos
    have hu_eq : u = uStar := hcontr.fixedPoint_unique' (funext fun i ↦ by
      simp only [heurFixedPointMap, fun j ↦ max_eq_left (hu_pos j).le,
        truncSecondMoment_eq_of_pos (hvu i)]; have hΔu := heurDelta_apply β s p σ i
      have hsq : (heurDelta β s p σ i) ^ 2 = ∑ j, u j * β j * (s i j) ^ 2 := by
        rw [hΔu, Real.sq_sqrt (hvu i).le]
      rw [← hΔu, ← hsq, ← heurThreshold_apply β s p σ i, ← hσ_eq i, ← hp_eq i]) huFix
    have hΔp : heurDelta β s p σ = ΔS := funext fun i ↦ by
      simp only [heurDelta_apply, ΔS]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by
        change u j * β j * (s i j) ^ 2 = uStar j * β j * (s i j) ^ 2; rw [hu_eq]
    exact Prod.mk.injEq _ _ _ _ |>.mpr ⟨funext fun i ↦ by rw [hp_eq i, heurThreshold_apply, hΔp],
      funext fun i ↦ (sq_eq_sq₀ (hpos i).2.le (Real.sqrt_pos.mpr (hqPos i)).le).mp
        (by rw [hσ_eq i, Real.sq_sqrt (hqPos i).le, heurThreshold_apply, hΔp])⟩
/-- General `b`-block heuristic existence and uniqueness under `‖((s⊙s)+(s⊙s)ᵀ) diag(β)‖_∞ < 1`. -/
theorem existsUnique_isSurvivingHeuristicsSolution {b : ℕ} {β : Fin b → ℝ}
    {s : Matrix (Fin b) (Fin b) ℝ} (hβ : ∀ j, 0 < β j) (hs : ∀ i, ∃ j, s i j ≠ 0)
    (hstab : linftyMatNorm (rightDiagBetaSymmSq β s) < 1) :
    ∃! ps : (Fin b → ℝ) × (Fin b → ℝ), IsSurvivingHeuristicsSolution β s ps.1 ps.2 :=
  existsUnique_isSurvivingHeuristicsSolution_of_strengthSqBetaVec_lt_one hβ hs
    ((linftyVecNorm_strengthSqBetaVec_le_rightDiagBetaSymmSq s fun j ↦ (hβ j).le).trans_lt hstab)
/-- Two-block heuristic existence and uniqueness under `‖((s⊙s)+(s⊙s)ᵀ) diag(β)‖_∞ < 1`. -/
theorem existsUnique_isSurvivingHeuristicsSolution_twoBlocks {β : Fin 2 → ℝ}
    {s : Matrix (Fin 2) (Fin 2) ℝ} (hβ : ∀ j, 0 < β j) (hs : ∀ i, ∃ j, s i j ≠ 0)
    (hstab : linftyMatNorm (rightDiagBetaSymmSq β s) < 1) :
    ∃! ps : (Fin 2 → ℝ) × (Fin 2 → ℝ), IsSurvivingHeuristicsSolution β s ps.1 ps.2 :=
  existsUnique_isSurvivingHeuristicsSolution hβ hs hstab
/-- Concrete intended-domain non-vacuity witness for `β = (1/2, 1/2)` and positive `2×2` `s`. -/
theorem existsUnique_isSurvivingHeuristicsSolution_example :
    let β : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let s : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 3, 1 / 4], ![1 / 4, 1 / 3]]
    (∀ j, 0 < β j) ∧ (∑ j, β j = 1) ∧ (∀ i j, 0 < s i j) ∧
      linftyMatNorm (rightDiagBetaSymmSq β s) < 1 ∧
      ∃! ps : (Fin 2 → ℝ) × (Fin 2 → ℝ), IsSurvivingHeuristicsSolution β s ps.1 ps.2 := by
  intro β s; have hβ : ∀ j, 0 < β j := fun j ↦ by fin_cases j <;> norm_num [β]
  have hs_pos : ∀ i j, 0 < s i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [s]
  have hstab : linftyMatNorm (rightDiagBetaSymmSq β s) < 1 := by
    rw [linftyMatNorm_lt_iff zero_lt_one]
    intro i; fin_cases i <;> simp [Fin.sum_univ_two, rightDiagBetaSymmSq_apply, β, s] <;> norm_num
  exact ⟨hβ, by simp [β, Fin.sum_univ_two]; norm_num, hs_pos, hstab,
    existsUnique_isSurvivingHeuristicsSolution_twoBlocks hβ (fun i ↦ ⟨0, (hs_pos i 0).ne'⟩) hstab⟩

/-! ### 3. LCP Surviving Representation and Conditional Interaction Moments -/
/-- Characterization of `survivingFinset` at a unit-growth non-invadable equilibrium `x^*`. -/
theorem mem_survivingFinset_iff_one_add_mulVec_pos {b : ℕ} {blockSize : Fin b → ℕ}
    {B : Matrix (Fin (totalSpecies blockSize)) (Fin (totalSpecies blockSize)) ℝ}
    {xStar : Fin (totalSpecies blockSize) → ℝ} (hEq : IsNonInvadableEquilibrium 1 B xStar)
    {i : Fin b} {k : Fin (totalSpecies blockSize)} : k ∈ survivingFinset blockSize xStar i ↔
      communityOf blockSize k = i ∧ 0 < 1 + (B *ᵥ xStar) k := by
  rw [mem_survivingFinset_iff, isNonInvadableEquilibrium_iff_max.mp hEq k, lt_max_iff]; simp
/-- Every surviving species `k ∈ S_i` at equilibrium satisfies `x_k^* = 1 + (B x^*)_k`. -/
theorem eq_one_add_mulVec_of_mem_survivingFinset {b : ℕ} {blockSize : Fin b → ℕ}
    {B : Matrix (Fin (totalSpecies blockSize)) (Fin (totalSpecies blockSize)) ℝ}
    {xStar : Fin (totalSpecies blockSize) → ℝ} (hEq : IsNonInvadableEquilibrium 1 B xStar)
    {i : Fin b} {k : Fin (totalSpecies blockSize)} (hk : k ∈ survivingFinset blockSize xStar i) :
    xStar k = 1 + (B *ᵥ xStar) k := by
  rw [isNonInvadableEquilibrium_iff_max.mp hEq k,
    max_eq_left ((mem_survivingFinset_iff_one_add_mulVec_pos hEq).mp hk).2.le]
/-- Indicator representation `x_k^* = (1 + (B x^*)_k) 1_{{1 + (B x^*)_k > 0}}` at equilibrium. -/
theorem eq_one_add_mulVec_mul_indicator_of_isNonInvadableEquilibrium {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} {xStar : Fin n → ℝ}
    (hEq : IsNonInvadableEquilibrium 1 B xStar) (k : Fin n) : xStar k = (1 + (B *ᵥ xStar) k) *
      ({ℓ : Fin n | 0 < 1 + (B *ᵥ xStar) ℓ} : Set (Fin n)).indicator 1 k := by
  rw [isNonInvadableEquilibrium_iff_max.mp hEq k]; by_cases hk : 0 < 1 + (B *ᵥ xStar) k
  · rw [Set.indicator_of_mem (show k ∈ {ℓ | 0 < 1 + (B *ᵥ xStar) ℓ} from hk), max_eq_left hk.le,
      Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem (show k ∉ {ℓ | 0 < 1 + (B *ᵥ xStar) ℓ} from hk),
      max_eq_right (not_lt.mp hk), mul_zero]
section ConditionalMoments
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {b : ℕ}
  (blockSize : Fin b → ℕ) (s : Matrix (Fin b) (Fin b) ℝ)
private lemma memLp_gauss {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P) : MemLp Y 2 P :=
  hY.memLp_comp (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
private lemma int_gauss {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P) : ∫ ω, Y ω ∂P = 0 := by
  simpa using hY.integral_comp (f := id) measurable_id.aestronglyMeasurable
private lemma int_sq_gauss {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P) :
    ∫ ω, (Y ω) ^ 2 ∂P = 1 := by
  simpa [Function.comp_def, integral_sq_gaussianReal] using
    hY.integral_comp (f := fun z : ℝ ↦ z ^ 2) (continuous_pow 2).measurable.aestronglyMeasurable
variable {A : Ω → Matrix (Fin (totalSpecies blockSize)) (Fin (totalSpecies blockSize)) ℝ}
  (hA_indep : iIndepFun
    (fun p : Fin (totalSpecies blockSize) × Fin (totalSpecies blockSize) ↦ fun ω ↦ A ω p.1 p.2) P)
  (hA_law : ∀ p : Fin (totalSpecies blockSize) × Fin (totalSpecies blockSize),
    HasLaw (fun ω ↦ A ω p.1 p.2) (gaussianReal 0 1) P)
omit [MeasurableSpace Ω] in
private lemma entry_mul_eq (k ℓ o : Fin (totalSpecies blockSize)) :
    (fun ω ↦ blockInteractionMatrix blockSize s (A ω) k ℓ *
      blockInteractionMatrix blockSize s (A ω) k o) = fun ω ↦
      (((Real.sqrt (totalSpecies blockSize : ℝ))⁻¹ *
        s (communityOf blockSize k) (communityOf blockSize ℓ)) *
      ((Real.sqrt (totalSpecies blockSize : ℝ))⁻¹ *
        s (communityOf blockSize k) (communityOf blockSize o))) * (A ω k ℓ * A ω k o) := by
  ext ω; simp only [blockInteractionMatrix_apply]; ring
include hA_law in
/-- First moment `E[B_{k ℓ}] = 0` of a block-structured Gaussian interaction matrix entry. -/
theorem integral_blockInteractionMatrix_entry (k ℓ : Fin (totalSpecies blockSize)) :
    (∫ ω, blockInteractionMatrix blockSize s (A ω) k ℓ ∂P) = 0 := by
  simp [blockInteractionMatrix_apply, integral_const_mul, int_gauss (hA_law (k, ℓ))]
include hA_law in
/-- Second moment `E[B_{k ℓ}^2] = s_{i j}^2 / n` for `k ∈ I_i` and `ℓ ∈ I_j`. -/
theorem integral_blockInteractionMatrix_entry_sq {i : Fin b} {k : Fin (totalSpecies blockSize)}
    (hk : k ∈ communityFinset blockSize i) (ℓ : Fin (totalSpecies blockSize)) :
    (∫ ω, (blockInteractionMatrix blockSize s (A ω) k ℓ) ^ 2 ∂P) =
      (s i (communityOf blockSize ℓ)) ^ 2 / (totalSpecies blockSize : ℝ) := by
  rw [mem_communityFinset_iff] at hk
  have hn_pos : (0 : ℝ) < totalSpecies blockSize := Nat.cast_pos.mpr k.pos
  have hfn : (fun ω ↦ (blockInteractionMatrix blockSize s (A ω) k ℓ) ^ 2) = fun ω ↦
      ((s i (communityOf blockSize ℓ)) ^ 2 / (totalSpecies blockSize : ℝ)) * (A ω k ℓ) ^ 2 := by
    ext ω; rw [blockInteractionMatrix_apply, hk, mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt hn_pos.le, div_eq_inv_mul]
  rw [hfn, integral_const_mul, int_sq_gauss (hA_law (k, ℓ)), mul_one]
include hA_law in
private lemma integrable_blockEntry [IsProbabilityMeasure P] (k ℓ : Fin (totalSpecies blockSize)) :
    Integrable (fun ω ↦ blockInteractionMatrix blockSize s (A ω) k ℓ) P := by
  simp only [blockInteractionMatrix_apply]
  exact ((memLp_gauss (hA_law (k, ℓ))).integrable one_le_two).const_mul _
include hA_law in
/-- Conditional first moment `E[(B x)_k] = 0` for a deterministic vector `x`. -/
theorem integral_blockInteractionMatrix_mulVec [IsProbabilityMeasure P]
    (x : Fin (totalSpecies blockSize) → ℝ) (k : Fin (totalSpecies blockSize)) :
    (∫ ω, (blockInteractionMatrix blockSize s (A ω) *ᵥ x) k ∂P) = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [integral_finsetSum _ fun ℓ _ ↦ (integrable_blockEntry blockSize s hA_law k ℓ).mul_const _]
  exact Finset.sum_eq_zero fun ℓ _ ↦ by
    rw [integral_mul_const, integral_blockInteractionMatrix_entry blockSize s hA_law k ℓ, zero_mul]
include hA_indep hA_law
/-- Vanishing cross-moment `E[B_{k ℓ} B_{k o}] = 0` for distinct column indices `ℓ ≠ o`. -/
theorem integral_blockInteractionMatrix_entry_mul_of_ne (k : Fin (totalSpecies blockSize))
    {ℓ o : Fin (totalSpecies blockSize)} (hne : ℓ ≠ o) :
    (∫ ω, blockInteractionMatrix blockSize s (A ω) k ℓ *
      blockInteractionMatrix blockSize s (A ω) k o ∂P) = 0 := by
  have hind := hA_indep.indepFun (show (k, ℓ) ≠ (k, o) from fun h ↦ hne (Prod.mk.inj h).2)
  rw [entry_mul_eq, integral_const_mul, show (fun a ↦ A a k ℓ * A a k o) =
      (fun a ↦ A a k ℓ) * (fun a ↦ A a k o) from rfl, hind.integral_mul_eq_mul_integral
    (hA_law (k, ℓ)).aemeasurable.aestronglyMeasurable
    (hA_law (k, o)).aemeasurable.aestronglyMeasurable, int_gauss (hA_law (k, ℓ)), zero_mul,
    mul_zero]
variable [IsProbabilityMeasure P]
private lemma integrable_entry_mul (k ℓ o : Fin (totalSpecies blockSize)) :
    Integrable (fun ω ↦ blockInteractionMatrix blockSize s (A ω) k ℓ *
      blockInteractionMatrix blockSize s (A ω) k o) P := by
  rw [entry_mul_eq]; refine Integrable.const_mul ?_ _; by_cases hne : ℓ = o
  · subst hne; simpa [sq] using (memLp_gauss (hA_law (k, ℓ))).integrable_sq
  · exact (hA_indep.indepFun (fun h ↦ hne (Prod.mk.inj h).2)).integrable_mul
      ((memLp_gauss (hA_law (k, ℓ))).integrable one_le_two)
      ((memLp_gauss (hA_law (k, o))).integrable one_le_two)
/-- Second moment `E[((B x)_k)^2]` in terms of surviving subsets and empirical observables. -/
theorem integral_blockInteractionMatrix_mulVec_sq_eq_surviving
    {x : Fin (totalSpecies blockSize) → ℝ} (hx : ∀ ℓ, 0 ≤ x ℓ)
    (hSurv : ∀ j, (survivingFinset blockSize x j).Nonempty) {i : Fin b}
    {k : Fin (totalSpecies blockSize)} (hk : k ∈ communityFinset blockSize i) :
    (∫ ω, ((blockInteractionMatrix blockSize s (A ω) *ᵥ x) k) ^ 2 ∂P) =
      (∑ j : Fin b, ((s i j) ^ 2 / (totalSpecies blockSize : ℝ)) *
        ∑ ℓ ∈ survivingFinset blockSize x j, (x ℓ) ^ 2) ∧
    (∫ ω, ((blockInteractionMatrix blockSize s (A ω) *ᵥ x) k) ^ 2 ∂P) =
      ∑ j : Fin b, communityProportions blockSize j * empiricalSurvivingProp blockSize x j *
        empiricalSurvivingSqMean blockSize x j * (s i j) ^ 2 := by
  let B (ω : Ω) := blockInteractionMatrix blockSize s (A ω)
  have hraw : (∫ ω, ((B ω *ᵥ x) k) ^ 2 ∂P) = ∑ j : Fin b,
      ((s i j) ^ 2 / (totalSpecies blockSize : ℝ)) *
        ∑ ℓ ∈ survivingFinset blockSize x j, (x ℓ) ^ 2 := by
    have hexp : (fun ω ↦ ((B ω *ᵥ x) k) ^ 2) =
        fun ω ↦ ∑ ℓ, ∑ o, (x ℓ * x o) * (B ω k ℓ * B ω k o) := by
      ext ω; simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun o _ ↦ by ring
    rw [hexp, integral_finsetSum _ fun ℓ _ ↦ integrable_finsetSum _ fun o _ ↦
      (integrable_entry_mul blockSize s hA_indep hA_law k ℓ o).const_mul _]
    refine (Finset.sum_congr (g := fun ℓ ↦ (x ℓ * x ℓ) * ((s i (communityOf blockSize ℓ)) ^ 2 /
      (totalSpecies blockSize : ℝ))) rfl fun ℓ _ ↦ ?_).trans ?_
    · rw [integral_finsetSum _ fun o _ ↦ (integrable_entry_mul blockSize s hA_indep hA_law
        k ℓ o).const_mul _, Finset.sum_eq_single ℓ]
      · rw [integral_const_mul]; simpa [sq] using congrArg ((x ℓ * x ℓ) * ·)
          (integral_blockInteractionMatrix_entry_sq blockSize s hA_law hk ℓ)
      · intro o _ hne; have h0 :=
          integral_blockInteractionMatrix_entry_mul_of_ne blockSize s hA_indep hA_law k hne.symm
        rw [integral_const_mul, h0, mul_zero]
      · intro habs; exact absurd (Finset.mem_univ ℓ) habs
    · rw [sum_univ_eq_sum_communityFinset blockSize]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sum_sq_communityFinset_eq_sum_survivingFinset blockSize hx j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [mem_communityFinset_iff.mp hℓ]; ring
  change (∫ ω, ((B ω *ᵥ x) k) ^ 2 ∂P) = _ ∧ (∫ ω, ((B ω *ᵥ x) k) ^ 2 ∂P) = _
  rw [hraw]; refine ⟨rfl, Finset.sum_congr rfl fun j _ ↦ ?_⟩; obtain ⟨m, hm⟩ := hSurv j
  have hn_ne : (totalSpecies blockSize : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  have hS_ne : ((survivingFinset blockSize x j).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨m, hm⟩).ne'
  have hnj_ne : (blockSize j : ℝ) ≠ 0 := by
    rw [← card_communityFinset blockSize j]; exact Nat.cast_ne_zero.mpr
      (Finset.card_pos.mpr ⟨m, mem_communityFinset_iff.mpr (mem_survivingFinset_iff.mp hm).1⟩).ne'
  rw [communityProportions_apply, empiricalSurvivingProp_apply,
    empiricalSurvivingSqMean_eq_sum_survivingFinset blockSize hx j]; field_simp
/-- Variance `Var((B x)_k) = ∑_j β_j p̂_j σ̂_j^2 s_{i j}^2` for `k ∈ I_i`. -/
theorem variance_blockInteractionMatrix_mulVec_eq_surviving
    {x : Fin (totalSpecies blockSize) → ℝ} (hx : ∀ ℓ, 0 ≤ x ℓ)
    (hSurv : ∀ j, (survivingFinset blockSize x j).Nonempty) {i : Fin b}
    {k : Fin (totalSpecies blockSize)} (hk : k ∈ communityFinset blockSize i) :
    variance (fun ω ↦ (blockInteractionMatrix blockSize s (A ω) *ᵥ x) k) P =
      ∑ j : Fin b, communityProportions blockSize j * empiricalSurvivingProp blockSize x j *
        empiricalSurvivingSqMean blockSize x j * (s i j) ^ 2 := by
  have hint : Integrable (fun ω ↦ (blockInteractionMatrix blockSize s (A ω) *ᵥ x) k) P := by
    simp only [Matrix.mulVec, dotProduct]; exact integrable_finsetSum _ fun ℓ _ ↦
      (integrable_blockEntry blockSize s hA_law k ℓ).mul_const _
  rw [variance_eq_integral hint.aemeasurable,
    integral_blockInteractionMatrix_mulVec blockSize s hA_law x k]
  simpa using (integral_blockInteractionMatrix_mulVec_sq_eq_surviving blockSize s hA_indep hA_law
    hx hSurv hk).2
end ConditionalMoments

/-! ### 4. Strong Law of Large Numbers for Truncated Gaussians and Ecosystem Aggregation -/
/-- Finite-`n` surviving moment decomposition for truncated abundances `x_k = max(1 + Δ z_k, 0)`. -/
theorem empiricalSurvivingMoments_truncated_eq {b : ℕ} (blockSize : Fin b → ℕ)
    {z : Fin (totalSpecies blockSize) → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) {i : Fin b}
    (hSurv : (survivingFinset blockSize (fun k ↦ max (1 + Δ * z k) 0) i).Nonempty) :
    let x : Fin (totalSpecies blockSize) → ℝ := fun k ↦ max (1 + Δ * z k) 0
    let avg (φ : Fin (totalSpecies blockSize) → ℝ) : ℝ := (blockSize i : ℝ)⁻¹ *
      ∑ k ∈ communityFinset blockSize i, ({ℓ | -Δ⁻¹ < z ℓ} : Set _).indicator φ k
    empiricalSurvivingMean blockSize x i =
      1 + Δ * (empiricalSurvivingProp blockSize x i)⁻¹ * avg z ∧
    empiricalSurvivingSqMean blockSize x i =
      1 + 2 * Δ * (empiricalSurvivingProp blockSize x i)⁻¹ * avg z +
        Δ ^ 2 * (empiricalSurvivingProp blockSize x i)⁻¹ * avg (fun k ↦ (z k) ^ 2) := by
  intro x avg; obtain ⟨m, hm⟩ := hSurv; have hx : ∀ k, 0 ≤ x k := fun _ ↦ le_max_right _ _
  have hS_ne : ((survivingFinset blockSize x i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨m, hm⟩).ne'
  have hni_ne : (blockSize i : ℝ) ≠ 0 := by
    rw [← card_communityFinset blockSize i]; exact Nat.cast_ne_zero.mpr
      (Finset.card_pos.mpr ⟨m, mem_communityFinset_iff.mpr (mem_survivingFinset_iff.mp hm).1⟩).ne'
  have hind (φ : Fin (totalSpecies blockSize) → ℝ) : (∑ k ∈ communityFinset blockSize i,
      ({ℓ | -Δ⁻¹ < z ℓ} : Set _).indicator φ k) = ∑ k ∈ survivingFinset blockSize x i, φ k := by
    classical
    have hflt : (communityFinset blockSize i).filter (fun k ↦ -Δ⁻¹ < z k) =
        survivingFinset blockSize x i := by
      ext k; simp [mem_survivingFinset_iff, mem_communityFinset_iff, x, lt_max_iff,
        pos_one_add_mul_iff hΔ]
    rw [← hflt, Finset.sum_filter]; exact Finset.sum_congr rfl fun k _ ↦ by simp [Set.indicator]
  have hx_on : ∀ k ∈ survivingFinset blockSize x i, x k = 1 + Δ * z k := fun k hk ↦ by
    have hpos := (mem_survivingFinset_iff.mp hk).2; rw [lt_max_iff] at hpos
    exact hpos.elim (fun h ↦ max_eq_left h.le) fun h ↦ absurd h (lt_irrefl 0)
  dsimp only [avg]; rw [empiricalSurvivingMean_eq_sum_survivingFinset blockSize hx i,
    empiricalSurvivingSqMean_eq_sum_survivingFinset blockSize hx i, empiricalSurvivingProp_apply,
    hind z, hind (fun k ↦ (z k) ^ 2), Finset.sum_congr rfl hx_on,
    Finset.sum_congr rfl fun k hk ↦ (show (x k) ^ 2 = (1 + 2 * Δ * z k) + Δ ^ 2 * (z k) ^ 2 by
      rw [hx_on k hk]; ring),
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_one, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  dsimp only [x] at hS_ne ⊢; constructor <;> field_simp
section SLLN
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ}
private lemma ae_tendsto_cesaro_gauss (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ k : ℕ, HasLaw (Z k) (gaussianReal 0 1) P) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable (fun u : ℝ ↦ g u * gaussianPDFReal 0 1 u)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (Z k ω)) atTop
      (𝓝 (∫ u : ℝ, g u * gaussianPDFReal 0 1 u)) := by
  have hexp : (∫ ω, g (Z 0 ω) ∂P) = ∫ u : ℝ, g u * gaussianPDFReal 0 1 u := by
    change (∫ ω, (g ∘ Z 0) ω ∂P) = _; rw [(hZ_law 0).integral_comp hg_meas.aestronglyMeasurable,
      integral_gaussianReal_eq_integral_smul one_ne_zero]; simp [smul_eq_mul, mul_comm]
  filter_upwards [strong_law_ae_real (fun k ω ↦ g (Z k ω))
    ((hZ_law 0).integrable_comp (int_mul_pdf_iff.mp hg_int))
    (fun i j hij ↦ (hZ_indep.indepFun hij).comp hg_meas hg_meas)
    (fun k ↦ ((hZ_law k).identDistrib (hZ_law 0)).comp hg_meas)] with ω hω
  rw [← hexp]; exact hω.congr fun N ↦ by rw [div_eq_inv_mul]
private lemma tendsto_inv_card_ratio {C S : ℕ → ℝ} {p m : ℝ} (hp : p ≠ 0)
    (hC : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * C N) atTop (𝓝 p))
    (hS : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * S N) atTop (𝓝 (p * m))) :
    Tendsto (fun N : ℕ ↦ (C N)⁻¹ * S N) atTop (𝓝 m) := by
  have hdiv := hS.div hC hp; rw [mul_div_cancel_left₀ _ hp] at hdiv
  refine hdiv.congr' ?_; filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_ne : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  dsimp only [Pi.div_apply]; rw [mul_div_mul_comm, div_self hN_ne, one_mul, div_eq_inv_mul]
/-- Almost-sure SLLN convergence of `N⁻¹ |{k < N : max(1 + Δ Z_k, 0) > 0}|` to `1 - Φ(-Δ⁻¹)`. -/
theorem ae_tendsto_survivingProp_truncatedGaussian (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ k : ℕ, HasLaw (Z k) (gaussianReal 0 1) P) {Δ : ℝ} (hΔ : 0 < Δ)
    [∀ k ω, Decidable (0 < max (1 + Δ * Z k ω) 0)] : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
      (((Finset.range N).filter (fun k ↦ 0 < max (1 + Δ * Z k ω) 0)).card : ℝ)) atTop
      (𝓝 (1 - stdNormalCDF (-Δ⁻¹))) := by
  have hprod : (fun u : ℝ ↦ (Set.Ioi (-Δ⁻¹)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
      gaussianPDFReal 0 1 u) = (Set.Ioi (-Δ⁻¹)).indicator (gaussianPDFReal 0 1) := by
    ext u; by_cases hu : u ∈ Set.Ioi (-Δ⁻¹) <;> simp [hu]
  filter_upwards [ae_tendsto_cesaro_gauss hZ_indep hZ_law
    (g := (Set.Ioi (-Δ⁻¹)).indicator (fun _ ↦ 1)) (measurable_const.indicator measurableSet_Ioi)
    (by rw [hprod]; exact int_pdf.indicator measurableSet_Ioi)] with ω hω
  rw [hprod, integral_indicator measurableSet_Ioi, ← gaussianQ_eq_integral_gaussianPDFReal,
    ← one_sub_stdNormalCDF_eq_gaussianQ] at hω
  refine hω.congr fun N ↦ congrArg ((N : ℝ)⁻¹ * ·) ?_
  rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hiff : 0 < max (1 + Δ * Z k ω) 0 ↔ -Δ⁻¹ < Z k ω := by
    rw [lt_max_iff, pos_one_add_mul_iff hΔ]; simp
  by_cases h : -Δ⁻¹ < Z k ω <;> simp [Set.indicator, hiff, h]
/-- Almost-sure SLLN convergence of the empirical surviving mean to `1 + Δ E[Z | Z > -Δ⁻¹]`. -/
theorem ae_tendsto_survivingMean_truncatedGaussian (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ k : ℕ, HasLaw (Z k) (gaussianReal 0 1) P) {Δ : ℝ} (hΔ : 0 < Δ)
    [∀ k ω, Decidable (0 < max (1 + Δ * Z k ω) 0)] : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      (((Finset.range N).filter (fun k ↦ 0 < max (1 + Δ * Z k ω) 0)).card : ℝ)⁻¹ *
        ∑ k ∈ Finset.range N, max (1 + Δ * Z k ω) 0) atTop
      (𝓝 (1 + Δ * condStdNormalMean (-Δ⁻¹))) := by
  have hg₁ : (fun u : ℝ ↦ max (1 + Δ * u) 0 * gaussianPDFReal 0 1 u) =
      (Set.Ioi (-Δ⁻¹)).indicator (fun u ↦ (1 + Δ * u + 0 * u ^ 2) * gaussianPDFReal 0 1 u) := by
    ext u; rw [max_one_add_mul_eq_ind hΔ u]; by_cases hu : u ∈ Set.Ioi (-Δ⁻¹) <;> simp [hu]
  have hq := quad_gaussian_tail (-Δ⁻¹) 1 Δ 0
  filter_upwards [ae_tendsto_survivingProp_truncatedGaussian hZ_indep hZ_law hΔ,
    ae_tendsto_cesaro_gauss hZ_indep hZ_law (g := fun u ↦ max (1 + Δ * u) 0) (by fun_prop)
      (by rw [hg₁]; exact hq.1)] with ω hprop hnum
  have hval : (∫ u : ℝ, max (1 + Δ * u) 0 * gaussianPDFReal 0 1 u) =
      (1 - stdNormalCDF (-Δ⁻¹)) * (1 + Δ * condStdNormalMean (-Δ⁻¹)) := by
    rw [hg₁, integral_indicator measurableSet_Ioi, hq.2, one_sub_stdNormalCDF_eq_gaussianQ,
      condStdNormalMean_eq]
    linear_combination -Δ * mul_div_cancel₀ (gaussianPDFReal 0 1 (-Δ⁻¹)) (gaussianQ_ne_zero (-Δ⁻¹))
  rw [hval] at hnum; exact tendsto_inv_card_ratio (one_sub_stdNormalCDF_pos (-Δ⁻¹)).ne' hprop hnum
/-- Almost-sure SLLN convergence of the empirical surviving mean square abundance. -/
theorem ae_tendsto_survivingSqMean_truncatedGaussian (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ k : ℕ, HasLaw (Z k) (gaussianReal 0 1) P) {Δ : ℝ} (hΔ : 0 < Δ)
    [∀ k ω, Decidable (0 < max (1 + Δ * Z k ω) 0)] : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      (((Finset.range N).filter (fun k ↦ 0 < max (1 + Δ * Z k ω) 0)).card : ℝ)⁻¹ *
        ∑ k ∈ Finset.range N, (max (1 + Δ * Z k ω) 0) ^ 2) atTop
      (𝓝 (1 + 2 * Δ * condStdNormalMean (-Δ⁻¹) + Δ ^ 2 * condStdNormalSqMean (-Δ⁻¹))) := by
  filter_upwards [ae_tendsto_survivingProp_truncatedGaussian hZ_indep hZ_law hΔ,
    ae_tendsto_cesaro_gauss hZ_indep hZ_law (g := fun u ↦ (max (1 + Δ * u) 0) ^ 2) (by fun_prop)
      (by rw [max_sq_mul_pdf_eq_ind hΔ]; exact (quad_gaussian_tail (-Δ⁻¹) 1 (2 * Δ) (Δ ^ 2)).1)]
    with ω hprop hnum
  rw [← truncatedGaussian_secondMoment_eq_integral hΔ] at hnum
  exact tendsto_inv_card_ratio (one_sub_stdNormalCDF_pos (-Δ⁻¹)).ne' hprop hnum
/-- Almost-sure convergence of `(p̂_i, m̂_i, σ̂_i)` to `(p_i^*, m_i^*, σ_i^*)` at `(p^*, σ^*)`. -/
theorem ae_tendsto_heuristics_observables {b : ℕ} {β : Fin b → ℝ} {s : Matrix (Fin b) (Fin b) ℝ}
    {pStar σStar : Fin b → ℝ} (hSol : IsSurvivingHeuristicsSolution β s pStar σStar) {i : Fin b}
    (hΔ : 0 < heurDelta β s pStar σStar i) (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ k : ℕ, HasLaw (Z k) (gaussianReal 0 1) P)
    [∀ k ω, Decidable (0 < max (1 + heurDelta β s pStar σStar i * Z k ω) 0)] :
    let Δ := heurDelta β s pStar σStar i
    let cnt (N : ℕ) (ω : Ω) : ℝ :=
      ((Finset.range N).filter (fun k ↦ 0 < max (1 + Δ * Z k ω) 0)).card
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * cnt N ω) atTop (𝓝 (pStar i)) ∧
      Tendsto (fun N : ℕ ↦ (cnt N ω)⁻¹ * ∑ k ∈ Finset.range N, max (1 + Δ * Z k ω) 0)
        atTop (𝓝 (heurMean β s pStar σStar i)) ∧
      Tendsto (fun N : ℕ ↦ Real.sqrt ((cnt N ω)⁻¹ *
        ∑ k ∈ Finset.range N, (max (1 + Δ * Z k ω) 0) ^ 2)) atTop (𝓝 (σStar i)) := by
  intro Δ cnt; rcases isSurvivingHeuristicsSolution_iff.mp hSol with ⟨hpos, hp_eq, hσ_eq⟩
  have hδ : -Δ⁻¹ = heurThreshold β s pStar σStar i := (heurThreshold_apply β s pStar σStar i).symm
  filter_upwards [ae_tendsto_survivingProp_truncatedGaussian hZ_indep hZ_law hΔ,
    ae_tendsto_survivingMean_truncatedGaussian hZ_indep hZ_law hΔ,
    ae_tendsto_survivingSqMean_truncatedGaussian hZ_indep hZ_law hΔ] with ω h1 h2 h3
  refine ⟨by rwa [hδ, ← hp_eq i] at h1, by rwa [hδ, ← heurMean_apply β s pStar σStar i] at h2, ?_⟩
  rw [hδ, ← hσ_eq i] at h3; have hrt := (Real.continuous_sqrt.tendsto ((σStar i) ^ 2)).comp h3
  rwa [Real.sqrt_sq (hpos i).2.le] at hrt
end SLLN
/-- Interactions strictly elevate the surviving mean abundance `m_i^* > 1` whenever `Δ_i > 0`. -/
theorem one_lt_heurMean_of_pos {b : ℕ} {β : Fin b → ℝ} {s : Matrix (Fin b) (Fin b) ℝ}
    {p σ : Fin b → ℝ} {i : Fin b} (hΔ : 0 < heurDelta β s p σ i) : 1 < heurMean β s p σ i := by
  rw [heurMean_apply]; linarith [mul_pos hΔ (condStdNormalMean_pos (heurThreshold β s p σ i))]
/-- Finite-`n` decomposition of the global surviving species proportion into `∑_i p̂_i β_i`. -/
theorem card_surviving_div_totalSpecies_eq_ecosystemSurvivingProp {b : ℕ} {blockSize : Fin b → ℕ}
    (hblock : ∀ i, 0 < blockSize i) (x : Fin (totalSpecies blockSize) → ℝ)
    [DecidablePred fun k : Fin (totalSpecies blockSize) ↦ 0 < x k] :
    ((Finset.univ.filter (fun k ↦ 0 < x k)).card : ℝ) / (totalSpecies blockSize : ℝ) =
      ecosystemSurvivingProp (communityProportions blockSize)
        (empiricalSurvivingProp blockSize x) := by
  have hunion : Finset.univ.filter (fun k ↦ 0 < x k) =
      Finset.univ.biUnion (survivingFinset blockSize x) := by ext k; simp [mem_survivingFinset_iff]
  have hdisj : (Set.univ : Set (Fin b)).PairwiseDisjoint (survivingFinset blockSize x) := by
    intro i _ j _ hij; simp only [Function.onFun, Finset.disjoint_left, mem_survivingFinset_iff]
    exact fun _ hk₁ hk₂ ↦ hij (hk₁.1.symm.trans hk₂.1)
  rw [hunion, Finset.card_biUnion (by simpa using hdisj), Nat.cast_sum, Finset.sum_div,
    ecosystemSurvivingProp_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hni_ne : (blockSize i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hblock i).ne'
  rw [empiricalSurvivingProp_apply, communityProportions_apply]; field_simp
/-- Finite-`n` law of total expectation for `k`-averaged species moments across communities. -/
theorem average_species_eq_sum_communityProportions {b : ℕ} {blockSize : Fin b → ℕ}
    (hblock : ∀ i, 0 < blockSize i) (f : Fin (totalSpecies blockSize) → ℝ) :
    (totalSpecies blockSize : ℝ)⁻¹ * (∑ k : Fin (totalSpecies blockSize), f k) =
      ∑ i : Fin b, ((blockSize i : ℝ)⁻¹ * ∑ k ∈ communityFinset blockSize i, f k) *
        communityProportions blockSize i := by
  rw [sum_univ_eq_sum_communityFinset, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hni_ne : (blockSize i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hblock i).ne'
  rw [communityProportions_apply]; field_simp
/-- Two-community linear aggregation `p^* = p_1^* β_1 + p_2^* β_2` of surviving proportions. -/
theorem ecosystemSurvivingProp_twoBlocks (β p : Fin 2 → ℝ) :
    ecosystemSurvivingProp β p = p 0 * β 0 + p 1 * β 1 := by
  simp [ecosystemSurvivingProp_apply, Fin.sum_univ_two]
/-- Two-community linear aggregation `(σ^*)^2 = (σ_1^*)^2 β_1 + (σ_2^*)^2 β_2`. -/
theorem ecosystemSurvivingSqMean_twoBlocks (β σ : Fin 2 → ℝ) :
    ecosystemSurvivingSqMean β σ = (σ 0) ^ 2 * β 0 + (σ 1) ^ 2 * β 1 := by
  simp [ecosystemSurvivingSqMean_apply, Fin.sum_univ_two]
/-- Two-community linear aggregation `m^* = m_1^* β_1 + m_2^* β_2` of surviving mean abundances. -/
theorem ecosystemSurvivingMean_twoBlocks (β m : Fin 2 → ℝ) :
    ecosystemSurvivingMean β m = m 0 * β 0 + m 1 * β 1 := by
  simp [ecosystemSurvivingMean_apply, Fin.sum_univ_two]
/-! ### 5. Truncated Gaussian Surviving Density -/
private lemma density_eq_ind (Δ y : ℝ) :
    survivingTruncGaussianDensity Δ y = (Set.Ioi (0 : ℝ)).indicator
      (fun t ↦ (gaussianQ (-Δ⁻¹))⁻¹ * Δ⁻¹ * gaussianPDFReal 0 1 ((t - 1) / Δ)) y := by
  have hcdf : stdNormalCDF (1 / Δ) = gaussianQ (-Δ⁻¹) := by
    rw [show 1 / Δ = -(-Δ⁻¹) by ring, stdNormalCDF_neg]
  rw [survivingTruncGaussianDensity_apply]; split_ifs with hy
  · rw [Set.indicator_of_mem (show y ∈ Set.Ioi (0 : ℝ) from hy), hcdf, gaussianPDFReal_zero_one,
      show -(1 / 2 : ℝ) * (y / Δ + (-1 / Δ)) ^ 2 = -(((y - 1) / Δ) ^ 2 / 2) by ring,
      mul_inv, mul_inv]; ring
  · rw [Set.indicator_of_notMem (show y ∉ Set.Ioi (0 : ℝ) from hy)]
/-- Nonnegativity of `survivingTruncGaussianDensity Δ y` for `Δ > 0` and all `y : ℝ`. -/
theorem survivingTruncGaussianDensity_nonneg {Δ : ℝ} (hΔ : 0 < Δ) (y : ℝ) :
    0 ≤ survivingTruncGaussianDensity Δ y := by
  rw [density_eq_ind Δ y]; by_cases hy : y ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem hy]; exact mul_nonneg (mul_nonneg (inv_nonneg.mpr
      (gaussianQ_nonneg _)) (inv_nonneg.mpr hΔ.le)) (gaussianPDFReal_nonneg 0 1 _)
  · rw [Set.indicator_of_notMem hy]
/-- Change-of-variables identity equating the Gaussian tail integral to `∫_{y > 0} f(y) f_Δ(y)`. -/
theorem setIntegral_truncatedGaussian_eq_integral_density {Δ : ℝ} (hΔ : 0 < Δ) (f : ℝ → ℝ) :
    (1 - stdNormalCDF (-Δ⁻¹))⁻¹ * (∫ u in Set.Ioi (-Δ⁻¹), f (1 + Δ * u) * gaussianPDFReal 0 1 u) =
      (∫ y : ℝ, f y * survivingTruncGaussianDensity Δ y) ∧
    (∫ y : ℝ, f y * survivingTruncGaussianDensity Δ y) =
      ∫ y in Set.Ioi (0 : ℝ), f y * survivingTruncGaussianDensity Δ y := by
  have hind_all : (fun y : ℝ ↦ f y * survivingTruncGaussianDensity Δ y) =
      (Set.Ioi (0 : ℝ)).indicator (fun y ↦ f y * survivingTruncGaussianDensity Δ y) := by
    ext y; rw [survivingTruncGaussianDensity_apply]; split_ifs with hy
    · rw [Set.indicator_of_mem (show y ∈ Set.Ioi (0 : ℝ) from hy),
        survivingTruncGaussianDensity_apply, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    · rw [Set.indicator_of_notMem (show y ∉ Set.Ioi (0 : ℝ) from hy), mul_zero]
  refine ⟨?_, by rw [← integral_indicator measurableSet_Ioi, ← hind_all]⟩
  let g : ℝ → ℝ := (Set.Ioi (-Δ⁻¹)).indicator (fun u ↦ f (1 + Δ * u) * gaussianPDFReal 0 1 u)
  have hcomp : ∀ y : ℝ, f y * survivingTruncGaussianDensity Δ y =
      ((gaussianQ (-Δ⁻¹))⁻¹ * Δ⁻¹) * g (Δ⁻¹ * (y + (-1))) := fun y ↦ by
    rw [density_eq_ind Δ y]; have h1 : Δ * (-Δ⁻¹) = -1 := by have := hΔ.ne'; field_simp
    have h2 : Δ * (Δ⁻¹ * (y + (-1))) = y - 1 := by have := hΔ.ne'; field_simp; ring
    by_cases hy : 0 < y
    · have hu : -Δ⁻¹ < Δ⁻¹ * (y + (-1)) := lt_of_mul_lt_mul_left (by linarith) hΔ.le
      rw [Set.indicator_of_mem (show y ∈ Set.Ioi (0 : ℝ) from hy)]
      simp only [g, Set.indicator_of_mem (show Δ⁻¹ * (y + (-1)) ∈ Set.Ioi (-Δ⁻¹) from hu),
        show 1 + Δ * (Δ⁻¹ * (y + (-1))) = y by linarith,
        show (y - 1) / Δ = Δ⁻¹ * (y + (-1)) by ring]; ring
    · have hu : ¬ (-Δ⁻¹ < Δ⁻¹ * (y + (-1))) := fun hlt ↦ hy (by
        have := mul_lt_mul_of_pos_left hlt hΔ; linarith)
      rw [Set.indicator_of_notMem (show y ∉ Set.Ioi (0 : ℝ) from hy)]
      simp [g, Set.indicator_of_notMem (show Δ⁻¹ * (y + (-1)) ∉ Set.Ioi (-Δ⁻¹) from hu)]
  simp_rw [hcomp]; rw [integral_const_mul, integral_add_right_eq_self (fun y : ℝ ↦ g (Δ⁻¹ * y))
    (-1), Measure.integral_comp_mul_left g Δ⁻¹, inv_inv, abs_of_pos hΔ, smul_eq_mul,
    integral_indicator measurableSet_Ioi, one_sub_stdNormalCDF_eq_gaussianQ]
  have := hΔ.ne'; field_simp
/-- `survivingTruncGaussianDensity Δ` integrates to `1` over `ℝ` for every `Δ > 0`. -/
theorem integral_survivingTruncGaussianDensity {Δ : ℝ} (hΔ : 0 < Δ) :
    (∫ y : ℝ, survivingTruncGaussianDensity Δ y) = 1 := by
  have h := (setIntegral_truncatedGaussian_eq_integral_density hΔ (fun _ ↦ 1)).1
  simp only [one_mul] at h; rw [← h, ← gaussianQ_eq_integral_gaussianPDFReal,
    one_sub_stdNormalCDF_eq_gaussianQ, inv_mul_cancel₀ (gaussianQ_ne_zero _)]
/-- `survivingTruncGaussianDensity Δ` is integrable over `ℝ` for every `Δ > 0`. -/
theorem integrable_survivingTruncGaussianDensity {Δ : ℝ} (hΔ : 0 < Δ) :
    Integrable (survivingTruncGaussianDensity Δ) :=
  integrable_of_integral_eq_one (integral_survivingTruncGaussianDensity hΔ)
/-- Conditional expectation `E[f(1 + Δ Z) | Z > -Δ⁻¹] = ∫_0^∞ f(y) f_Δ(y) dy` on `(0, ∞)`. -/
theorem condIntegral_truncatedGaussian_eq_density {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) {Δ : ℝ} (hΔ : 0 < Δ)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : ∃ C : ℝ, ∀ y : ℝ, |f y| ≤ C) :
    Integrable (fun y : ℝ ↦ f y * survivingTruncGaussianDensity Δ y) ∧
    (P.real {ω | -Δ⁻¹ < Z ω})⁻¹ * (∫ ω in {ω | -Δ⁻¹ < Z ω}, f (1 + Δ * Z ω) ∂P) =
      ∫ y in Set.Ioi (0 : ℝ), f y * survivingTruncGaussianDensity Δ y := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hint : Integrable (fun y : ℝ ↦ f y * survivingTruncGaussianDensity Δ y) :=
    (integrable_survivingTruncGaussianDensity hΔ).bdd_mul hf_cont.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hC y)
  have hprob : P.real {ω | -Δ⁻¹ < Z ω} = 1 - stdNormalCDF (-Δ⁻¹) := by
    change P.real (Z ⁻¹' Set.Ioi (-Δ⁻¹)) = _
    rw [Measure.real, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ioi,
      hZ.map_eq, ← Measure.real, ← gaussianQ_eq_measureReal_Ioi, one_sub_stdNormalCDF_eq_gaussianQ]
  have hmap : (∫ ω in {ω | -Δ⁻¹ < Z ω}, f (1 + Δ * Z ω) ∂P) =
      ∫ u in Set.Ioi (-Δ⁻¹), f (1 + Δ * u) * gaussianPDFReal 0 1 u := by
    change (∫ ω in Z ⁻¹' Set.Ioi (-Δ⁻¹), (fun u ↦ f (1 + Δ * u)) (Z ω) ∂P) = _
    rw [← setIntegral_map measurableSet_Ioi (f := fun u : ℝ ↦ f (1 + Δ * u))
      (hf_cont.comp (by fun_prop)).aestronglyMeasurable hZ.aemeasurable, hZ.map_eq,
      ← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul one_ne_zero,
      ← integral_indicator measurableSet_Ioi]
    congr 1 with u; by_cases hu : u ∈ Set.Ioi (-Δ⁻¹) <;> simp [hu, smul_eq_mul, mul_comm]
  exact ⟨hint, by rw [hprob, hmap, (setIntegral_truncatedGaussian_eq_integral_density hΔ f).1,
    (setIntegral_truncatedGaussian_eq_integral_density hΔ f).2]⟩
end
end Papers.arxiv_2311_09470
end
