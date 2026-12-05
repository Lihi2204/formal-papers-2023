module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingnan Zhang,
   "Representation and Simulation of Multivariate Dickman Distributions and Vervaat
   Perpetuities", arXiv:2305.18634, https://arxiv.org/abs/2305.18634. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.InfinitelyDivisible
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2305_18634.AlphaStarCgf
public import Papers.arxiv_2305_18634.AlphaStarMoments
public import Papers.arxiv_2305_18634.AlphaStarSelfDecomp
public import Papers.arxiv_2305_18634.Defs
public import Papers.arxiv_2305_18634.MomentsAndSelfDecomp
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Moments, Mean Vector, and Covariance Matrix of $L^*_\alpha(\nu, \gamma)$

Formalization of the first- and second-moment existence characterizations and explicit mean vector
and covariance matrix formulas `eq: mean and var L*` for $L^*_\alpha(\nu, \gamma)$ from Section 2
(`\label{sec: alpha times SD}`) of Grabchak and Zhang (`arXiv:2305.18634`), re-exporting
`AlphaStarSelfDecomp`, `AlphaStarCgf`, and `AlphaStarMoments`.

## Main declarations

- `Papers.«arxiv-2305.18634».integrable_id_alphaStarLaw_iff`,
  `Papers.«arxiv-2305.18634».integrable_id_alphaStarLaw`,
  `Papers.«arxiv-2305.18634».memLp_two_id_alphaStarLaw_iff`,
  `Papers.«arxiv-2305.18634».memLp_two_id_alphaStarLaw`:
  existence of first and second moments of $L^*_\alpha(\nu, \gamma)$ iff those of $\nu$ exist.
- `Papers.«arxiv-2305.18634».integral_id_alphaStarLaw`:
  mean vector formula $\mathbb{E}[X] = \gamma + \Gamma(\alpha)\int y\,\nu(\mathrm{d}y)$.
- `Papers.«arxiv-2305.18634».cov_coord_alphaStarLaw`,
  `Papers.«arxiv-2305.18634».covMatrix_alphaStarLaw`:
  covariance formulas $\mathrm{cov}(X)_{i,j} =
  \frac{\Gamma(\alpha)}{2^\alpha}\int y_i y_j\,\nu(\mathrm{d}y)$.

## Source correspondence

- `GrabchakZhangArXiv.tex` lines 84–158 (`eq: mean and var L*` and Section 2 structural results).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2305_18634

public section

private lemma lintegral_rpow_norm_restrict_gt_one_lt_top_iff_of_isFiniteMeasure {d : ℕ}
    (ν : Measure (Vec d)) [IsFiniteMeasure ν] {p : ℝ} (hp : 0 < p) :
    (∫⁻ x in {x : Vec d | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ p) ∂ν) < ∞ ↔
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂ν) < ∞ := by
  have hm_le : MeasurableSet {x : Vec d | ‖x‖ ≤ 1} :=
    measurableSet_le measurable_norm measurable_const
  have hm_gt : MeasurableSet {x : Vec d | 1 < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hsplit : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂ν) =
      (∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖ ^ p) ∂ν) +
        (∫⁻ x in {x : Vec d | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ p) ∂ν) := by
    rw [← lintegral_union hm_gt
      (Set.disjoint_left.mpr fun _ (h1 : ‖_‖ ≤ 1) (h2 : 1 < ‖_‖) ↦ not_lt_of_ge h1 h2)]
    have hu : {x : Vec d | ‖x‖ ≤ 1} ∪ {x : Vec d | 1 < ‖x‖} = Set.univ := by
      ext x; simp [le_or_gt]
    rw [hu, setLIntegral_univ]
  have hle1_fin : (∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖ ^ p) ∂ν) < ∞ := by
    calc ∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖ ^ p) ∂ν
        ≤ ∫⁻ _ in {x : Vec d | ‖x‖ ≤ 1}, (1 : ℝ≥0∞) ∂ν :=
          setLIntegral_mono' hm_le fun _ hx ↦
            ENNReal.ofReal_le_one.mpr (Real.rpow_le_one (norm_nonneg _) hx hp.le)
      _ = ν {x : Vec d | ‖x‖ ≤ 1} := setLIntegral_one _
      _ ≤ ν Set.univ := measure_mono (subset_univ _)
      _ < ∞ := measure_lt_top ν Set.univ
  rw [hsplit, ENNReal.add_lt_top, and_iff_right hle1_fin]

/-- $L^*_\alpha(\nu, \gamma)$ has finite first moment if and only if $\nu$ has finite
first moment. -/
theorem integrable_id_alphaStarLaw_iff {d : ℕ} {α : ℝ} (hα : 0 < α) {ν : Measure (Vec d)}
    (hν : IsFiniteBDLM α ν) (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d) :
    Integrable id (alphaStarLaw α ν hM γ) ↔ Integrable id ν := by
  have _ : IsFiniteMeasure ν := (isFiniteBDLM_iff.mp hν).1
  rw [← memLp_one_iff_integrable (μ := alphaStarLaw α ν hM γ),
    ← memLp_one_iff_integrable (μ := ν),
    show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
    memLp_ofReal_iff_lintegral_lt_top _ zero_lt_one,
    memLp_ofReal_iff_lintegral_lt_top _ zero_lt_one,
    lintegral_rpow_norm_alphaStarLaw_lt_top_iff hα zero_lt_one hν hM γ,
    lintegral_rpow_norm_restrict_gt_one_lt_top_iff_of_isFiniteMeasure ν zero_lt_one]

/-- Every $L^*_\alpha(\nu, \gamma)$ whose BDLM $\nu$ has finite first moment is integrable. -/
theorem integrable_id_alphaStarLaw {d : ℕ} {α : ℝ} (hα : 0 < α) {ν : Measure (Vec d)}
    (hν : IsFiniteBDLM α ν) (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d)
    (hν1 : Integrable id ν) : Integrable id (alphaStarLaw α ν hM γ) :=
  (integrable_id_alphaStarLaw_iff hα hν hM γ).mpr hν1

/-- $L^*_\alpha(\nu, \gamma)$ lies in $L^2$ if and only if $\nu$ lies in $L^2$. -/
theorem memLp_two_id_alphaStarLaw_iff {d : ℕ} {α : ℝ} (hα : 0 < α) {ν : Measure (Vec d)}
    (hν : IsFiniteBDLM α ν) (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d) :
    MemLp id 2 (alphaStarLaw α ν hM γ) ↔ MemLp id 2 ν := by
  have _ : IsFiniteMeasure ν := (isFiniteBDLM_iff.mp hν).1
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id,
    memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  simp only [id_eq, ← Real.rpow_two]
  rw [integrable_rpow_norm_iff_lintegral_lt_top _ (by norm_num),
    integrable_rpow_norm_iff_lintegral_lt_top _ (by norm_num),
    lintegral_rpow_norm_alphaStarLaw_lt_top_iff hα (by norm_num) hν hM γ,
    lintegral_rpow_norm_restrict_gt_one_lt_top_iff_of_isFiniteMeasure ν (by norm_num)]

/-- Every $L^*_\alpha(\nu, \gamma)$ whose BDLM $\nu$ has finite second moment lies in $L^2$. -/
theorem memLp_two_id_alphaStarLaw {d : ℕ} {α : ℝ} (hα : 0 < α) {ν : Measure (Vec d)}
    (hν : IsFiniteBDLM α ν) (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d)
    (hν2 : MemLp id 2 ν) : MemLp id 2 (alphaStarLaw α ν hM γ) :=
  (memLp_two_id_alphaStarLaw_iff hα hν hM γ).mpr hν2

private lemma integrable_id_bdlmMeasure {d : ℕ} {α : ℝ} (hα : 0 < α) {ν : Measure (Vec d)}
    (hν : IsFiniteBDLM α ν) (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν))
    (hν1 : Integrable id ν) : Integrable id (bdlmMeasure α ν) := by
  rw [← integrable_norm_iff aestronglyMeasurable_id]
  have hp1 : Integrable (fun x : Vec d ↦ ‖x‖ ^ (1 : ℝ)) (bdlmMeasure α ν) := by
    rw [integrable_rpow_norm_iff_lintegral_lt_top _ zero_lt_one]
    have hm1 : MeasurableSet {x : Vec d | ‖x‖ ≤ 1} :=
      measurableSet_le measurable_norm measurable_const
    have hu : (Set.univ : Set (Vec d)) = {x : Vec d | ‖x‖ ≤ 1} ∪ {x : Vec d | 1 < ‖x‖} := by
      ext x; simp [le_or_gt]
    rw [← setLIntegral_univ, hu]
    refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · calc ∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖ ^ (1 : ℝ)) ∂bdlmMeasure α ν
          = ∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (min ‖x‖ 1) ∂bdlmMeasure α ν :=
            setLIntegral_congr_fun hm1 fun x hx ↦ by
              rw [Real.rpow_one, min_eq_left (Set.mem_ofPred_eq.mp hx)]
        _ ≤ ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂bdlmMeasure α ν := setLIntegral_le_lintegral _ _
        _ < ∞ := (hasFiniteVarLevyMeasure_iff.mp hM).2
    · rw [lintegral_rpow_norm_restrict_gt_one_bdlmMeasure_lt_top_iff hα zero_lt_one
        (isFiniteBDLM_iff.mp hν).2]
      refine (setLIntegral_le_lintegral _ _).trans_lt ?_
      simpa only [id_eq, Real.rpow_one] using
        (integrable_rpow_norm_iff_lintegral_lt_top ν zero_lt_one).mp
          (by simpa only [id_eq, Real.rpow_one] using hν1.norm)
  simpa only [id_eq, Real.rpow_one] using hp1

private lemma integrable_norm_sq_bdlmMeasure {d : ℕ} {α : ℝ} (hα : 0 < α) {ν : Measure (Vec d)}
    (hν : IsFiniteBDLM α ν) (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν))
    (hν2 : MemLp id 2 ν) :
    Integrable (fun x : Vec d ↦ ‖x‖ ^ 2) (bdlmMeasure α ν) := by
  have h2 : Integrable (fun x : Vec d ↦ ‖x‖ ^ (2 : ℝ)) (bdlmMeasure α ν) := by
    rw [integrable_rpow_norm_iff_lintegral_lt_top _ (by norm_num)]
    have hm1 : MeasurableSet {x : Vec d | ‖x‖ ≤ 1} :=
      measurableSet_le measurable_norm measurable_const
    have hu : (Set.univ : Set (Vec d)) = {x : Vec d | ‖x‖ ≤ 1} ∪ {x : Vec d | 1 < ‖x‖} := by
      ext x; simp [le_or_gt]
    rw [← setLIntegral_univ, hu]
    refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · calc ∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂bdlmMeasure α ν
          ≤ ∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (min ‖x‖ 1) ∂bdlmMeasure α ν := by
            refine setLIntegral_mono' hm1 fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
            have hx' : ‖x‖ ≤ 1 := hx
            rw [Real.rpow_two, min_eq_left hx']
            nlinarith [norm_nonneg x]
        _ ≤ ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂bdlmMeasure α ν := setLIntegral_le_lintegral _ _
        _ < ∞ := (hasFiniteVarLevyMeasure_iff.mp hM).2
    · rw [lintegral_rpow_norm_restrict_gt_one_bdlmMeasure_lt_top_iff hα (by norm_num)
        (isFiniteBDLM_iff.mp hν).2]
      have hsq : Integrable (fun x : Vec d ↦ ‖x‖ ^ (2 : ℝ)) ν := by
        simpa only [id_eq, Real.rpow_two] using
          (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hν2
      exact (setLIntegral_le_lintegral _ _).trans_lt
        ((integrable_rpow_norm_iff_lintegral_lt_top ν (by norm_num)).mp hsq)
  simpa only [Real.rpow_two] using h2

private lemma integral_Ioo_rpow_neg_log {α p : ℝ} (hα : 0 < α) (hp : 0 < p) :
    ∫ r in Ioo (0 : ℝ) 1, r ^ (p - 1) * (-Real.log r) ^ (α - 1) = Real.Gamma α / p ^ α := by
  have himg1 : (fun u : ℝ ↦ Real.exp (-u)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext r; simp only [mem_image, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩,
      fun ⟨h0, h1⟩ ↦ ⟨-Real.log r, neg_pos.mpr (Real.log_neg h0 h1), by
        rw [neg_neg, Real.exp_log h0]⟩⟩
  have hder1 : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) (Ioi 0) u := fun u _ ↦
    ((Real.hasDerivAt_exp (-u)).comp_of_eq u (hasDerivAt_neg u) rfl).hasDerivWithinAt.congr_deriv
      (by ring)
  have himg2 : (fun u : ℝ ↦ p * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext v; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ mul_pos hp hu,
      fun hv ↦ ⟨v / p, div_pos hv hp, mul_div_cancel₀ v hp.ne'⟩⟩
  have hder2 : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ p * t) p (Ioi 0) u := fun u _ ↦
    ((hasDerivAt_id u).const_mul p).hasDerivWithinAt.congr_deriv (mul_one p)
  have hl_eq :
      (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (p - 1) * (-Real.log r) ^ (α - 1))) =
        ENNReal.ofReal (Real.Gamma α / p ^ α) := by
    have hch1 :
        (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (p - 1) * (-Real.log r) ^ (α - 1))) =
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-p * u) * u ^ (α - 1)) := by
      rw [← himg1, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder1
        (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [abs_of_neg (neg_lt_zero.mpr (Real.exp_pos (-u))), neg_neg,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [Real.log_exp, neg_neg, ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
      congr 1; congr 1; ring
    have hscale :
        (∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-v) * v ^ (α - 1))) =
          ENNReal.ofReal (p ^ α) *
            ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-p * u) * u ^ (α - 1)) := by
      conv_lhs =>
        rw [← himg2, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder2
          (fun _ _ _ _ h ↦ mul_left_cancel₀ hp.ne' h)]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [abs_of_pos hp, ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow hp.le hu.le,
        show p ^ α = p * p ^ (α - 1) by
          conv_lhs => rw [show α = 1 + (α - 1) by ring]; rw [Real.rpow_add hp, Real.rpow_one]]
      ring_nf
    have hgam :
        (∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-v) * v ^ (α - 1))) =
          ENNReal.ofReal (Real.Gamma α) := by
      rw [Real.Gamma_eq_integral hα, ofReal_integral_eq_lintegral_ofReal
        (Real.GammaIntegral_convergent hα)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hv ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv.le _))]
    rw [hgam] at hscale
    have hpα : 0 < p ^ α := Real.rpow_pos_of_pos hp α
    have hmul := congrArg (fun x : ℝ≥0∞ ↦ ENNReal.ofReal (p ^ α)⁻¹ * x) hscale
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpα.le), inv_mul_eq_div, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hpα.le), inv_mul_cancel₀ hpα.ne',
      ENNReal.ofReal_one, one_mul] at hmul
    rw [hch1, ← hmul]
  have hint_on : IntegrableOn (fun r : ℝ ↦ r ^ (p - 1) * (-Real.log r) ^ (α - 1)) (Ioo 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ r in Ioo (0 : ℝ) 1, ‖r ^ (p - 1) * (-Real.log r) ^ (α - 1)‖ₑ) =
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (p - 1) * (-Real.log r) ^ (α - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.1.le _)
        (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)) _))]
    rw [heq, hl_eq]
    exact ENNReal.ofReal_lt_top
  have hof : ENNReal.ofReal (∫ r in Ioo (0 : ℝ) 1, r ^ (p - 1) * (-Real.log r) ^ (α - 1)) =
      ENNReal.ofReal (Real.Gamma α / p ^ α) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
        mul_nonneg (Real.rpow_nonneg hr.1.le _)
          (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)) _)), hl_eq]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioo fun r hr ↦
      mul_nonneg (Real.rpow_nonneg hr.1.le _)
        (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)) _))
    (div_nonneg (Real.Gamma_pos_of_pos hα).le (Real.rpow_nonneg hp.le _))).mp hof

private lemma integral_id_bdlmMeasure {d : ℕ} {α : ℝ} (hα : 0 < α) {ν : Measure (Vec d)}
    (hν : IsFiniteBDLM α ν) (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν))
    (hν1 : Integrable id ν) :
    ∫ x, x ∂(bdlmMeasure α ν) = (Real.Gamma α) • ∫ y, y ∂ν := by
  have _ : IsFiniteMeasure ν := (isFiniteBDLM_iff.mp hν).1
  have hint := integrable_id_bdlmMeasure hα hν hM hν1
  have hbdlm := integral_bdlmMeasure_eq α continuous_id hint
  dsimp only [id_eq] at hbdlm
  rw [hbdlm]
  have hgam : (∫ r in Ioo (0 : ℝ) 1, (-Real.log r) ^ (α - 1)) = Real.Gamma α := by
    simpa only [sub_self, Real.rpow_zero, one_mul, Real.one_rpow, div_one] using
      integral_Ioo_rpow_neg_log hα zero_lt_one
  have heq : (fun y : Vec d ↦ ∫ r in Ioo (0 : ℝ) 1,
      ((-Real.log r) ^ (α - 1) * r⁻¹) • (r • y) ∂volume) =
      fun y : Vec d ↦ (Real.Gamma α) • y := by
    ext1 y
    calc ∫ r in Ioo (0 : ℝ) 1, ((-Real.log r) ^ (α - 1) * r⁻¹) • (r • y) ∂volume
        = ∫ r in Ioo (0 : ℝ) 1, ((-Real.log r) ^ (α - 1)) • y ∂volume := by
          refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
          rw [smul_smul, mul_assoc, inv_mul_cancel₀ hr.1.ne', mul_one]
      _ = (∫ r in Ioo (0 : ℝ) 1, (-Real.log r) ^ (α - 1) ∂volume) • y :=
          integral_smul_const _ _
      _ = (Real.Gamma α) • y := by rw [hgam]
  rw [heq, integral_smul]

private lemma integrable_mul_bdlmMeasure {d : ℕ} {α : ℝ} (hα : 0 < α) {ν : Measure (Vec d)}
    (hν : IsFiniteBDLM α ν) (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν))
    (hν2 : MemLp id 2 ν) (i j : Fin d) :
    Integrable (fun x : Vec d ↦ x i * x j) (bdlmMeasure α ν) := by
  refine (integrable_norm_sq_bdlmMeasure hα hν hM hν2).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |x i| * |x j|
      ≤ ‖x‖ * ‖x‖ := mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j) (abs_nonneg _) (norm_nonneg _)
    _ = ‖x‖ ^ 2 := (sq ‖x‖).symm

private lemma integral_mul_bdlmMeasure {d : ℕ} {α : ℝ} (hα : 0 < α) {ν : Measure (Vec d)}
    (hν : IsFiniteBDLM α ν) (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν))
    (hν2 : MemLp id 2 ν) (i j : Fin d) :
    ∫ x : Vec d, x i * x j ∂(bdlmMeasure α ν) =
      (Real.Gamma α / 2 ^ α) * ∫ y : Vec d, y i * y j ∂ν := by
  have _ : IsFiniteMeasure ν := (isFiniteBDLM_iff.mp hν).1
  have hint := integrable_mul_bdlmMeasure hα hν hM hν2 i j
  rw [integral_bdlmMeasure_eq α (by fun_prop) hint]
  have hgam : (∫ r in Ioo (0 : ℝ) 1, r * (-Real.log r) ^ (α - 1)) = Real.Gamma α / 2 ^ α := by
    simpa only [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one] using
      integral_Ioo_rpow_neg_log hα (two_pos : (0 : ℝ) < 2)
  have heq : (fun y : Vec d ↦ ∫ r in Ioo (0 : ℝ) 1,
      ((-Real.log r) ^ (α - 1) * r⁻¹) • ((r • y) i * (r • y) j) ∂volume) =
      fun y : Vec d ↦ (Real.Gamma α / 2 ^ α) * (y i * y j) := by
    ext1 y
    calc ∫ r in Ioo (0 : ℝ) 1,
          ((-Real.log r) ^ (α - 1) * r⁻¹) • ((r • y) i * (r • y) j) ∂volume
        = ∫ r in Ioo (0 : ℝ) 1, (r * (-Real.log r) ^ (α - 1)) * (y i * y j) ∂volume := by
          refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
          simp only [PiLp.smul_apply, smul_eq_mul]
          rw [show ((-Real.log r) ^ (α - 1) * r⁻¹) * ((r * y i) * (r * y j)) =
            ((-Real.log r) ^ (α - 1) * (r⁻¹ * r) * r) * (y i * y j) by ring,
            inv_mul_cancel₀ hr.1.ne', mul_one]
          ring
      _ = (∫ r in Ioo (0 : ℝ) 1, r * (-Real.log r) ^ (α - 1) ∂volume) * (y i * y j) :=
          integral_mul_const _ _
      _ = (Real.Gamma α / 2 ^ α) * (y i * y j) := by rw [hgam]
  rw [heq, integral_const_mul]

private lemma hasDerivAt_finVarInfDivCgf_smul {d : ℕ} {M : Measure (Vec d)}
    (hM : HasFiniteVarLevyMeasure M) (hM1 : Integrable id M) (γ v : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ finVarInfDivCgf M γ (s • v))
      ((⟪γ, v⟫ : ℂ) * Complex.I +
        ∫ x, ((⟪v, x⟫ : ℂ) * Complex.I) *
          Complex.exp ((⟪t • v, x⟫ : ℂ) * Complex.I) ∂M) t := by
  let F : ℝ → Vec d → ℂ := fun s x ↦ Complex.exp ((⟪s • v, x⟫ : ℂ) * Complex.I) - 1
  let F' : ℝ → Vec d → ℂ := fun s x ↦
    ((⟪v, x⟫ : ℂ) * Complex.I) * Complex.exp ((⟪s • v, x⟫ : ℂ) * Complex.I)
  have hF_diff : ∀ x : Vec d, ∀ s : ℝ, HasDerivAt (F · x) (F' s x) s := by
    intro x s
    have hlin : HasDerivAt (fun r : ℝ ↦ (((r * ⟪v, x⟫ : ℝ) : ℂ) * Complex.I))
        ((⟪v, x⟫ : ℂ) * Complex.I) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r * ⟪v, x⟫) ⟪v, x⟫ s := by
        simpa using (hasDerivAt_id s).mul_const ⟪v, x⟫
      simpa using h1.ofReal_comp.mul_const Complex.I
    have he := hlin.cexp.sub_const (1 : ℂ)
    have hfun : (fun r : ℝ ↦ Complex.exp (((r * ⟪v, x⟫ : ℝ) : ℂ) * Complex.I) - 1) = (F · x) := by
      ext r; simp only [F, real_inner_smul_left, Complex.ofReal_mul]
    rw [hfun] at he
    convert he using 1
    dsimp only [F']
    rw [real_inner_smul_left, Complex.ofReal_mul]
    ring
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun x : Vec d ↦ ‖v‖ * ‖x‖) (x₀ := t) Filter.univ_mem
    (Filter.Eventually.of_forall fun s ↦ by fun_prop)
    (integrable_exp_sub_one_of_finVar hM (t • v))
    (by fun_prop)
    (Filter.Eventually.of_forall fun x s _ ↦ by
      dsimp only [F']
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        Complex.norm_exp, show ((⟪s • v, x⟫ : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero,
        mul_one]
      exact abs_real_inner_le_norm v x)
    (hM1.norm.const_mul ‖v‖)
    (Filter.Eventually.of_forall fun x s _ ↦ hF_diff x s)
  have hlin_γ : HasDerivAt (fun s : ℝ ↦ (⟪γ, s • v⟫ : ℂ) * Complex.I)
      ((⟪γ, v⟫ : ℂ) * Complex.I) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s * ⟪γ, v⟫) ⟪γ, v⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪γ, v⟫
    simpa [real_inner_smul_right, Complex.ofReal_mul] using h1.ofReal_comp.mul_const Complex.I
  simp only [finVarInfDivCgf_def]
  convert hlin_γ.add hdom.2 using 1

private lemma hasDerivAt_deriv_charFun_smul {d : ℕ} {M : Measure (Vec d)}
    (hM : HasFiniteVarLevyMeasure M) (hM1 : Integrable id M)
    (hM2 : Integrable (fun x : Vec d ↦ ‖x‖ ^ 2) M) (γ v : Vec d) :
    HasDerivAt (deriv (fun s : ℝ ↦
        Complex.exp (finVarInfDivCgf M γ (s • v))))
      (((⟪γ + ∫ x, x ∂M, v⟫ : ℂ) * Complex.I) ^ 2 -
        ∫ x, ((⟪v, x⟫ ^ 2 : ℝ) : ℂ) ∂M) 0 := by
  let ψ : ℝ → ℂ := fun s ↦ finVarInfDivCgf M γ (s • v)
  let F' : ℝ → Vec d → ℂ := fun s x ↦
    ((⟪v, x⟫ : ℂ) * Complex.I) * Complex.exp ((⟪s • v, x⟫ : ℂ) * Complex.I)
  let F'' : ℝ → Vec d → ℂ := fun s x ↦
    -(((⟪v, x⟫ ^ 2 : ℝ) : ℂ)) * Complex.exp ((⟪s • v, x⟫ : ℂ) * Complex.I)
  let ψ' : ℝ → ℂ := fun s ↦ (⟪γ, v⟫ : ℂ) * Complex.I + ∫ x, F' s x ∂M
  have hderiv_eq : deriv (fun s : ℝ ↦ Complex.exp (ψ s)) = fun s ↦ Complex.exp (ψ s) * ψ' s := by
    ext s
    exact ((hasDerivAt_finVarInfDivCgf_smul hM hM1 γ v s).cexp).deriv
  have hF'_int : Integrable (F' 0) M := by
    refine (hM1.norm.const_mul ‖v‖).mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [F']
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      zero_smul, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, norm_one,
      mul_one]
    exact abs_real_inner_le_norm v x
  have hF'_diff : ∀ x : Vec d, ∀ s : ℝ, HasDerivAt (F' · x) (F'' s x) s := by
    intro x s
    have hlin : HasDerivAt (fun r : ℝ ↦ (((r * ⟪v, x⟫ : ℝ) : ℂ) * Complex.I))
        ((⟪v, x⟫ : ℂ) * Complex.I) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r * ⟪v, x⟫) ⟪v, x⟫ s := by
        simpa using (hasDerivAt_id s).mul_const ⟪v, x⟫
      simpa using h1.ofReal_comp.mul_const Complex.I
    have he := hlin.cexp.const_mul ((⟪v, x⟫ : ℂ) * Complex.I)
    have hfun : (fun r : ℝ ↦
        ((⟪v, x⟫ : ℂ) * Complex.I) * Complex.exp (((r * ⟪v, x⟫ : ℝ) : ℂ) * Complex.I)) =
        (F' · x) := by
      ext r; simp only [F', real_inner_smul_left, Complex.ofReal_mul]
    rw [hfun] at he
    convert he using 1
    dsimp only [F'']
    rw [real_inner_smul_left, Complex.ofReal_mul, Complex.ofReal_pow]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hdom2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F') (F' := F'')
    (bound := fun x : Vec d ↦ ‖v‖ ^ 2 * ‖x‖ ^ 2) (x₀ := (0 : ℝ)) Filter.univ_mem
    (Filter.Eventually.of_forall fun s ↦ by fun_prop)
    hF'_int
    (by fun_prop)
    (Filter.Eventually.of_forall fun x s _ ↦ by
      dsimp only [F'']
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        Complex.norm_exp, show ((⟪s • v, x⟫ : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero,
        mul_one]
      have habs : |⟪v, x⟫| ≤ ‖v‖ * ‖x‖ := abs_real_inner_le_norm v x
      calc ⟪v, x⟫ ^ 2 = |⟪v, x⟫| ^ 2 := (sq_abs _).symm
        _ ≤ (‖v‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = ‖v‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ _)
    (hM2.const_mul (‖v‖ ^ 2))
    (Filter.Eventually.of_forall fun x s _ ↦ hF'_diff x s)
  have hψ' : HasDerivAt ψ' (-∫ x, ((⟪v, x⟫ ^ 2 : ℝ) : ℂ) ∂M) 0 := by
    have heq : (∫ x, F'' 0 x ∂M) = -∫ x, ((⟪v, x⟫ ^ 2 : ℝ) : ℂ) ∂M := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [F'']
    have h1 := (hasDerivAt_const (0 : ℝ) ((⟪γ, v⟫ : ℂ) * Complex.I)).add hdom2.2
    rw [zero_add, heq] at h1
    convert h1 using 1
  have hprod := ((hasDerivAt_finVarInfDivCgf_smul hM hM1 γ v 0).cexp).mul hψ'
  have hψ0 : ψ 0 = 0 := by simp [ψ, finVarInfDivCgf_def]
  have hψ'0 : ψ' 0 = (⟪γ + ∫ x, x ∂M, v⟫ : ℂ) * Complex.I := by
    have hinner : ∫ x, ⟪v, x⟫ ∂M = ⟪∫ x, x ∂M, v⟫ := by
      have hL := (innerSL ℝ (E := Vec d) v).integral_comp_comm hM1
      rw [real_inner_comm]
      simpa [innerSL_apply_apply] using hL
    dsimp only [ψ', F']
    simp only [zero_smul, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one]
    rw [integral_mul_const, integral_complex_ofReal, hinner, inner_add_left, Complex.ofReal_add]
    ring
  rw [hderiv_eq]
  convert hprod using 1
  have hψ0' : finVarInfDivCgf M γ ((0 : ℝ) • v) = 0 := hψ0
  have hmid : (⟪γ, v⟫ : ℂ) * Complex.I +
      ∫ x, ((⟪v, x⟫ : ℂ) * Complex.I) *
        Complex.exp ((⟪(0 : ℝ) • v, x⟫ : ℂ) * Complex.I) ∂M = ψ' 0 := rfl
  rw [hψ0', Complex.exp_zero, one_mul, hmid, hψ'0]
  ring

private lemma charFun_map_inner_eq {d : ℕ} (μ : Measure (Vec d)) (v : Vec d) (t : ℝ) :
    charFun (μ.map (fun x : Vec d ↦ ⟪x, v⟫)) t = charFun μ (t • v) := by
  rw [charFun_apply_real, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [real_inner_smul_right, mul_comm, Complex.ofReal_mul]

/-- Mean vector formula for $L^*_\alpha(\nu, \gamma)$
(`GrabchakZhangArXiv.tex` equation `eq: mean and var L*`):
$$\mathbb{E}[X] = \gamma + \Gamma(\alpha) \int_{\mathbb{R}^d} y\,\nu(\mathrm{d}y).$$ -/
theorem integral_id_alphaStarLaw {d : ℕ} {α : ℝ} (hα : 0 < α) {ν : Measure (Vec d)}
    (hν : IsFiniteBDLM α ν) (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d)
    (hν1 : Integrable id ν) :
    ∫ x, x ∂(alphaStarLaw α ν hM γ) = γ + (Real.Gamma α) • ∫ y, y ∂ν := by
  let μ := alphaStarLaw α ν hM γ
  let M := bdlmMeasure α ν
  have hμ1 : Integrable id μ := integrable_id_alphaStarLaw hα hν hM γ hν1
  have hM1 : Integrable id M := integrable_id_bdlmMeasure hα hν hM hν1
  have h_inner : ∀ v : Vec d, ⟪∫ x, x ∂μ, v⟫ = ⟪γ + ∫ x, x ∂M, v⟫ := by
    intro v
    let μv := μ.map (fun x : Vec d ↦ ⟪x, v⟫)
    have hμv1 : MemLp id 1 μv := by
      rw [memLp_one_iff_integrable]
      refine (integrable_map_measure (by fun_prop) (by fun_prop)).mpr ?_
      exact (hμ1.norm.const_mul ‖v‖).mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs, mul_comm ‖v‖] using abs_real_inner_le_norm x v)
    have hleft : deriv (charFun μv) 0 = Complex.I * ((⟪∫ x, x ∂μ, v⟫ : ℝ) : ℂ) := by
      have h1 := iteratedDeriv_charFun_zero (n := 1) (by simpa using hμv1 : MemLp id (1 : ℕ) μv)
      rw [iteratedDeriv_one, pow_one, integral_map (by fun_prop) (by fun_prop)] at h1
      have hid : (∫ x, ⟪x, v⟫ ∂μ) = ⟪∫ x, x ∂μ, v⟫ := by
        have hL := (innerSL ℝ (E := Vec d) v).integral_comp_comm hμ1
        simpa only [innerSL_apply_apply, id_eq, real_inner_comm v] using hL
      rw [h1]
      simp [hid]
    have hchar : charFun μv = fun s : ℝ ↦ Complex.exp (finVarInfDivCgf M γ (s • v)) := by
      ext s; rw [charFun_map_inner_eq, charFun_alphaStarLaw_eq_exp]
    have hψ' := (hasDerivAt_finVarInfDivCgf_smul hM hM1 γ v 0).cexp
    have hψ0 : finVarInfDivCgf M γ ((0 : ℝ) • v) = 0 := by simp [finVarInfDivCgf_def]
    have hright : deriv (charFun μv) 0 = Complex.I * ((⟪γ + ∫ x, x ∂M, v⟫ : ℝ) : ℂ) := by
      have hid : (∫ x, ⟪v, x⟫ ∂M) = ⟪∫ x, x ∂M, v⟫ := by
        have hL := (innerSL ℝ (E := Vec d) v).integral_comp_comm hM1
        rw [real_inner_comm]
        simpa only [innerSL_apply_apply, id_eq] using hL
      dsimp only [M] at hid
      rw [hchar, hψ'.deriv, hψ0, Complex.exp_zero, one_mul]
      simp only [zero_smul, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        mul_one, integral_mul_const, integral_complex_ofReal, hid, inner_add_left,
        Complex.ofReal_add]
      ring
    have heq := hleft.symm.trans hright
    have hc := mul_left_cancel₀ Complex.I_ne_zero heq
    exact Complex.ofReal_inj.mp hc
  rw [ext_inner_right ℝ h_inner, integral_id_bdlmMeasure hα hν hM hν1]

private lemma cov_inner_alphaStarLaw {d : ℕ} {α : ℝ} (hα : 0 < α) {ν : Measure (Vec d)}
    (hν : IsFiniteBDLM α ν) (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d)
    (hν2 : MemLp id 2 ν) (v : Vec d) :
    cov[fun x : Vec d ↦ ⟪x, v⟫, fun x : Vec d ↦ ⟪x, v⟫; alphaStarLaw α ν hM γ] =
      ∫ x : Vec d, ⟪v, x⟫ ^ 2 ∂(bdlmMeasure α ν) := by
  have _ : IsFiniteMeasure ν := (isFiniteBDLM_iff.mp hν).1
  have hν1 : Integrable id ν := hν2.integrable (by norm_num)
  let μ := alphaStarLaw α ν hM γ
  let M := bdlmMeasure α ν
  have hμ2 : MemLp id 2 μ := memLp_two_id_alphaStarLaw hα hν hM γ hν2
  have hM1 : Integrable id M := integrable_id_bdlmMeasure hα hν hM hν1
  have hM2 : Integrable (fun x : Vec d ↦ ‖x‖ ^ 2) M := integrable_norm_sq_bdlmMeasure hα hν hM hν2
  let μv := μ.map (fun x : Vec d ↦ ⟪x, v⟫)
  have hL2 : MemLp (fun x : Vec d ↦ ⟪x, v⟫) 2 μ := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have hsq : Integrable (fun x : Vec d ↦ ‖x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hμ2
    refine (hsq.const_mul (‖v‖ ^ 2)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |⟪x, v⟫| ^ 2 ≤ (‖x‖ * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x v) 2
      _ = ‖v‖ ^ 2 * ‖x‖ ^ 2 := by ring
  have hμv2 : MemLp id 2 μv := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    have h2 : Integrable (fun r : ℝ ↦ r ^ 2) μv :=
      (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
        ((memLp_two_iff_integrable_sq (by fun_prop)).mp hL2)
    simpa only [id_eq] using h2
  have hleft : iteratedDeriv 2 (charFun μv) 0 = -((∫ x, ⟪x, v⟫ ^ 2 ∂μ : ℝ) : ℂ) := by
    have h2 := iteratedDeriv_charFun_zero (n := 2) hμv2
    rw [h2, Complex.I_sq, neg_one_mul, integral_map (by fun_prop) (by fun_prop)]
  have hchar : charFun μv = fun s : ℝ ↦ Complex.exp (finVarInfDivCgf M γ (s • v)) := by
    ext s; rw [charFun_map_inner_eq, charFun_alphaStarLaw_eq_exp]
  have hright : iteratedDeriv 2 (charFun μv) 0 =
      ((⟪γ + ∫ x, x ∂M, v⟫ : ℂ) * Complex.I) ^ 2 -
        ∫ x, ((⟪v, x⟫ ^ 2 : ℝ) : ℂ) ∂M := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hchar]
    exact (hasDerivAt_deriv_charFun_smul hM hM1 hM2 γ v).deriv
  have hmean : ⟪γ + ∫ x, x ∂M, v⟫ = ∫ x, ⟪x, v⟫ ∂μ := by
    have hm := congrArg (⟪·, v⟫) (integral_id_alphaStarLaw hα hν hM γ hν1)
    have hL := (innerSL ℝ (E := Vec d) v).integral_comp_comm
      (integrable_id_alphaStarLaw hα hν hM γ hν1)
    rw [integral_id_bdlmMeasure hα hν hM hν1, ← hm]
    simpa [innerSL_apply_apply, real_inner_comm] using hL.symm
  have heq : -((∫ x, ⟪x, v⟫ ^ 2 ∂μ : ℝ) : ℂ) =
      -((∫ x, ⟪x, v⟫ ∂μ) ^ 2 + ∫ x, ⟪v, x⟫ ^ 2 ∂M : ℝ) := by
    have h0 := hleft.symm.trans hright
    rw [hmean, integral_complex_ofReal] at h0
    convert h0 using 1
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  have hreal : ∫ x, ⟪x, v⟫ ^ 2 ∂μ = (∫ x, ⟪x, v⟫ ∂μ) ^ 2 + ∫ x, ⟪v, x⟫ ^ 2 ∂M :=
    Complex.ofReal_inj.mp (neg_inj.mp heq)
  rw [ProbabilityTheory.covariance_eq_sub hL2 hL2]
  change (∫ x, ⟪x, v⟫ * ⟪x, v⟫ ∂μ) - (∫ x, ⟪x, v⟫ ∂μ) * (∫ x, ⟪x, v⟫ ∂μ) = _
  simp_rw [← sq]
  linarith

/-- Entrywise covariance formula for $L^*_\alpha(\nu, \gamma)$
(`GrabchakZhangArXiv.tex` equation `eq: mean and var L*`):
$$\mathrm{cov}(X_i, X_j) =
\frac{\Gamma(\alpha)}{2^\alpha} \int_{\mathbb{R}^d} y_i y_j\,\nu(\mathrm{d}y).$$ -/
theorem cov_coord_alphaStarLaw {d : ℕ} {α : ℝ} (hα : 0 < α) {ν : Measure (Vec d)}
    (hν : IsFiniteBDLM α ν) (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d)
    (hν2 : MemLp id 2 ν) (i j : Fin d) :
    cov[fun x : Vec d ↦ x i, fun x : Vec d ↦ x j; alphaStarLaw α ν hM γ] =
      (Real.Gamma α / 2 ^ α) * ∫ y : Vec d, y i * y j ∂ν := by
  let μ := alphaStarLaw α ν hM γ
  let M := bdlmMeasure α ν
  have hμ2 : MemLp id 2 μ := memLp_two_id_alphaStarLaw hα hν hM γ hν2
  have hcoord_L2 : ∀ k : Fin d, MemLp (fun x : Vec d ↦ x k) 2 μ := by
    intro k
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have hsq : Integrable (fun x : Vec d ↦ ‖x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hμ2
    refine hsq.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k) 2
  let ei : Vec d := EuclideanSpace.single i 1
  let ej : Vec d := EuclideanSpace.single j 1
  have hi_eq : (fun x : Vec d ↦ ⟪x, ei⟫) = fun x : Vec d ↦ x i := by
    ext x; simp [ei, EuclideanSpace.inner_single_right]
  have hj_eq : (fun x : Vec d ↦ ⟪x, ej⟫) = fun x : Vec d ↦ x j := by
    ext x; simp [ej, EuclideanSpace.inner_single_right]
  have hij_eq :
      (fun x : Vec d ↦ ⟪x, ei + ej⟫) = (fun x : Vec d ↦ x i) + (fun x : Vec d ↦ x j) := by
    ext x; simp [ei, ej, inner_add_right, EuclideanSpace.inner_single_right]
  have hvi := cov_inner_alphaStarLaw hα hν hM γ hν2 ei
  have hvj := cov_inner_alphaStarLaw hα hν hM γ hν2 ej
  have hvij := cov_inner_alphaStarLaw hα hν hM γ hν2 (ei + ej)
  rw [hi_eq] at hvi
  rw [hj_eq] at hvj
  rw [hij_eq] at hvij
  have hcov_expand :
      cov[(fun x : Vec d ↦ x i) + (fun x : Vec d ↦ x j),
          (fun x : Vec d ↦ x i) + (fun x : Vec d ↦ x j); μ] =
        cov[fun x : Vec d ↦ x i, fun x : Vec d ↦ x i; μ] +
          cov[fun x : Vec d ↦ x j, fun x : Vec d ↦ x j; μ] +
          2 * cov[fun x : Vec d ↦ x i, fun x : Vec d ↦ x j; μ] := by
    rw [ProbabilityTheory.covariance_add_left (hcoord_L2 i) (hcoord_L2 j)
        ((hcoord_L2 i).add (hcoord_L2 j)),
      ProbabilityTheory.covariance_add_right (hcoord_L2 i) (hcoord_L2 i) (hcoord_L2 j),
      ProbabilityTheory.covariance_add_right (hcoord_L2 j) (hcoord_L2 i) (hcoord_L2 j),
      ProbabilityTheory.covariance_comm (fun x : Vec d ↦ x j) (fun x : Vec d ↦ x i)]
    ring
  have hMii := integrable_mul_bdlmMeasure hα hν hM hν2 i i
  have hMjj := integrable_mul_bdlmMeasure hα hν hM hν2 j j
  have hMij := integrable_mul_bdlmMeasure hα hν hM hν2 i j
  have hrhs_expand :
      (∫ x : Vec d, ⟪ei + ej, x⟫ ^ 2 ∂M) =
        (∫ x : Vec d, ⟪ei, x⟫ ^ 2 ∂M) + (∫ x : Vec d, ⟪ej, x⟫ ^ 2 ∂M) +
          2 * ∫ x : Vec d, x i * x j ∂M := by
    have h1 : (fun x : Vec d ↦ ⟪ei + ej, x⟫ ^ 2) =
        fun x : Vec d ↦ x i * x i + x j * x j + 2 * (x i * x j) := by
      ext x
      have hinner : ⟪ei + ej, x⟫ = x i + x j := by
        rw [real_inner_comm, inner_add_right, EuclideanSpace.inner_single_right,
          EuclideanSpace.inner_single_right]
        simp
      rw [hinner]; ring
    have h2 : (fun x : Vec d ↦ ⟪ei, x⟫ ^ 2) = fun x : Vec d ↦ x i * x i := by
      ext x
      have hinner : ⟪ei, x⟫ = x i := by
        rw [real_inner_comm, EuclideanSpace.inner_single_right]; simp
      rw [hinner, sq]
    have h3 : (fun x : Vec d ↦ ⟪ej, x⟫ ^ 2) = fun x : Vec d ↦ x j * x j := by
      ext x
      have hinner : ⟪ej, x⟫ = x j := by
        rw [real_inner_comm, EuclideanSpace.inner_single_right]; simp
      rw [hinner, sq]
    rw [h1, h2, h3,
      integral_add (by exact hMii.add hMjj) (by exact hMij.const_mul 2),
      integral_add hMii hMjj, integral_const_mul]
  rw [hcov_expand, hrhs_expand, hvi, hvj] at hvij
  have hcov_M : cov[fun x : Vec d ↦ x i, fun x : Vec d ↦ x j; μ] = ∫ x : Vec d, x i * x j ∂M := by
    linarith
  rw [hcov_M, integral_mul_bdlmMeasure hα hν hM hν2 i j]

/-- Covariance matrix formula for $L^*_\alpha(\nu, \gamma)$ (`GrabchakZhangArXiv.tex` equation
`eq: mean and var L*`):
$\mathrm{cov}(X)_{i,j} = \frac{\Gamma(\alpha)}{2^\alpha}
\int_{\mathbb{R}^d} y_i y_j\,\nu(\mathrm{d}y)$. -/
theorem covMatrix_alphaStarLaw {d : ℕ} {α : ℝ} (hα : 0 < α) {ν : Measure (Vec d)}
    (hν : IsFiniteBDLM α ν) (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d)
    (hν2 : MemLp id 2 ν) (i j : Fin d) :
    TauCeti.covMatrix (alphaStarLaw α ν hM γ) i j =
      (Real.Gamma α / 2 ^ α) * ∫ y : Vec d, y i * y j ∂ν := by
  rw [TauCeti.covMatrix_apply]
  exact cov_coord_alphaStarLaw hα hν hM γ hν2 i j

end

end Papers.arxiv_2305_18634
