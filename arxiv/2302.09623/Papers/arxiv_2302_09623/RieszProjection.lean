module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Khalfallah, Miodrag Mateljević,
   "Estimates of partial derivatives for harmonic functions on the unit disc", arXiv:2302.09623,
   https://arxiv.org/abs/2302.09623v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09623.ConjugateBoundary
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# M. Riesz's Theorem and Endpoint Counterexamples

This module establishes M. Riesz's theorem and the endpoint counterexamples at $p = 1$ and
$p = \infty$ from Section 1.1 of Adel Khalfallah and Miodrag Mateljević, *Estimates of partial
derivatives for harmonic functions on the unit disc* (`arXiv:2302.09623v1`):

* **Theorem 1.1** (`main.tex:449-457`, M. Riesz): for $1 < p < \infty$, the
  Riesz projection $P_+ : L^p(\mathbb{T}) \to H^p(\mathbb{D})$ satisfies
  $\|C(\phi)\|_p \le A_p \|\phi\|_{L^p}$ for all $\phi \in L^p(\mathbb{T})$.
* Endpoint counterexamples $f_1(z) = \frac{1 + z}{1 - z}$ ($p = 1$) and $f_2(z) = i \log(1 - z)$
  ($p = \infty$) (`main.tex:466-470`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Papers.arxiv_2302_09623

local instance instProbUnitCircleRP :
    IsProbabilityMeasure Complex.unitCircleMeasure :=
  Complex.isProbabilityMeasure_unitCircleMeasure

/-! ### Disc congruence lemmas for Hardy norms and spaces -/

/-- `hardyENorm p` depends only on the restriction to `ball (0 : ℂ) 1`. -/
theorem hardyENorm_congr_ball {p : ℝ≥0∞} {f g : ℂ → ℂ} (h : EqOn f g (ball (0 : ℂ) 1)) :
    hardyENorm p f = hardyENorm p g := by
  by_cases htop : p = ⊤
  · subst htop
    rw [hardyENorm_top, hardyENorm_top]
    exact iSup_congr fun z ↦ by rw [h z.2]
  · rw [hardyENorm_of_ne_top htop, hardyENorm_of_ne_top htop]
    refine iSup_congr fun r ↦ eLpNorm_congr_ae ?_
    filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
    rw [Complex.unitCircleSet_def] at hw
    refine h ?_
    rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw, mul_one,
      Complex.norm_of_nonneg r.2.1.le]
    exact r.2.2

theorem hardyNorm_congr_ball {p : ℝ≥0∞} {f g : ℂ → ℂ} (h : EqOn f g (ball (0 : ℂ) 1)) :
    hardyNorm p f = hardyNorm p g := by
  rw [hardyNorm_def, hardyNorm_def, hardyENorm_congr_ball h]

theorem memHarmonicHardy_congr_ball {p : ℝ≥0∞} {f g : ℂ → ℂ} (h : EqOn f g (ball (0 : ℂ) 1)) :
    MemHarmonicHardy p f ↔ MemHarmonicHardy p g := by
  rw [memHarmonicHardy_iff, memHarmonicHardy_iff, hardyENorm_congr_ball h]
  have hharm : InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1) ↔
      InnerProductSpace.HarmonicOnNhd g (ball (0 : ℂ) 1) := by
    refine ⟨fun hf z hz ↦ (InnerProductSpace.harmonicAt_congr_nhds ?_).mp (hf z hz),
      fun hg z hz ↦ (InnerProductSpace.harmonicAt_congr_nhds ?_).mp (hg z hz)⟩
    · filter_upwards [isOpen_ball.mem_nhds hz] with w hw; exact h hw
    · filter_upwards [isOpen_ball.mem_nhds hz] with w hw; exact (h hw).symm
  rw [hharm]

theorem memAnalyticHardy_congr_ball {p : ℝ≥0∞} {f g : ℂ → ℂ} (h : EqOn f g (ball (0 : ℂ) 1)) :
    MemAnalyticHardy p f ↔ MemAnalyticHardy p g := by
  rw [memAnalyticHardy_iff, memAnalyticHardy_iff, hardyENorm_congr_ball h,
    differentiableOn_congr h]

/-- Left inverse `ℂ → UnitAddCircle` to `toUnitCircle`. -/
noncomputable def invToUnitCircle (w : ℂ) : UnitAddCircle :=
  (((2 * Real.pi)⁻¹ * Complex.arg w : ℝ) : UnitAddCircle)

theorem invToUnitCircle_toUnitCircle (s : UnitAddCircle) :
    invToUnitCircle (toUnitCircle s) = s := by
  apply AddCircle.injective_toCircle one_ne_zero
  rw [invToUnitCircle, AddCircle.toCircle_apply_mk, div_one,
    mul_inv_cancel_left₀ Real.two_pi_pos.ne', toUnitCircle_def]
  exact Circle.exp_arg (AddCircle.toCircle s)

theorem measurable_invToUnitCircle : Measurable invToUnitCircle :=
  AddCircle.measurable_mk'.comp ((measurable_const_mul _).comp Complex.measurable_arg)

/-! ### Step 1–3 Proof of M. Riesz's Theorem (`main.tex:449-457`) -/

private lemma exists_cos_rpow_ineq {q : ℝ} (hq1 : 1 < q) (hq3 : q < 3) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ ϑ ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
        1 + (2 / c) * Real.cos (q * ϑ) ≤ K * Real.cos ϑ ^ q := by
  have hcos_neg : Real.cos (q * (Real.pi / 2)) < 0 := by
    have hmem : q * (Real.pi / 2) - Real.pi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hpos : 0 < Real.cos (q * (Real.pi / 2) - Real.pi) := Real.cos_pos_of_mem_Ioo hmem
    rw [Real.cos_sub_pi] at hpos
    linarith
  set c : ℝ := -Real.cos (q * (Real.pi / 2))
  have hc_pos : 0 < c := neg_pos.mpr hcos_neg
  have hcont : ContinuousAt (fun x : ℝ ↦ -Real.cos (q * x)) (Real.pi / 2) :=
    Continuous.continuousAt (by fun_prop)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont (c / 2) (half_pos hc_pos)
  set δ : ℝ := min (Real.pi / 4) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_pi2 : δ < Real.pi / 2 :=
    (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
  set K : ℝ := (1 + 2 / c) / (Real.sin δ ^ q)
  have hK_pos : 0 < K := by positivity
  refine ⟨c, K, hc_pos, hK_pos, fun ϑ hϑ ↦ ?_⟩
  have hcos_pos : 0 < Real.cos ϑ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hϑ.1], by linarith [hϑ.2]⟩
  rcases le_or_gt (Real.pi / 2 - δ) |ϑ| with hhi | hlo
  · have habs_lt : |ϑ| < Real.pi / 2 := abs_lt.mpr ⟨by linarith [hϑ.1], hϑ.2⟩
    have hdist : dist |ϑ| (Real.pi / 2) < δ₀ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr habs_lt)]
      linarith [min_le_right (Real.pi / 4) (δ₀ / 2)]
    have hnear := hδ₀ hdist
    rw [Real.dist_eq] at hnear
    have hge : c / 2 ≤ -Real.cos (q * |ϑ|) := by
      have := (abs_lt.mp hnear).1
      dsimp [c] at this ⊢
      linarith
    have hcos_eq : Real.cos (q * |ϑ|) = Real.cos (q * ϑ) := by
      rcases le_or_gt 0 ϑ with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, mul_neg, Real.cos_neg]
    rw [hcos_eq] at hge
    have hle_zero : 1 + (2 / c) * Real.cos (q * ϑ) ≤ 0 := by
      have hm := mul_le_mul_of_nonneg_left (show Real.cos (q * ϑ) ≤ -(c / 2) by linarith)
        (by positivity : (0 : ℝ) ≤ 2 / c)
      have hc_eq : (2 / c) * -(c / 2) = -1 := by field_simp [hc_pos.ne']
      linarith
    exact hle_zero.trans (mul_nonneg hK_pos.le (Real.rpow_nonneg hcos_pos.le q))
  · have hcos_ge : Real.sin δ ≤ Real.cos ϑ := by
      have h1 : Real.cos (Real.pi / 2 - δ) = Real.sin δ := Real.cos_pi_div_two_sub δ
      rw [← h1, ← Real.cos_abs ϑ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ϑ)
        (by linarith [Real.pi_pos]) hlo.le
    calc
      1 + (2 / c) * Real.cos (q * ϑ)
          ≤ 1 + (2 / c) * 1 := by
            gcongr
            exact Real.cos_le_one _
      _ = K * Real.sin δ ^ q := by
            dsimp [K]
            rw [mul_one, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hsin_pos q).ne']
      _ ≤ K * Real.cos ϑ ^ q :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsin_pos.le hcos_ge (by linarith))
              hK_pos.le

private lemma complex_rpow_re_ineq {q c K : ℝ}
    (hineq : ∀ ϑ ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
      1 + (2 / c) * Real.cos (q * ϑ) ≤ K * Real.cos ϑ ^ q)
    {w : ℂ} (hw : 0 < w.re) :
    ‖w‖ ^ q + (2 / c) * (w ^ (q : ℂ)).re ≤ K * w.re ^ q := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  set ϑ : ℝ := Complex.arg w
  have hcos_ϑ : Real.cos ϑ = w.re / ‖w‖ := Complex.cos_arg hw_ne
  have hcos_pos : 0 < Real.cos ϑ := by rw [hcos_ϑ]; exact div_pos hw hnorm_pos
  have hϑ_mem : ϑ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
    have hle_pi : ϑ ≤ Real.pi := Complex.arg_le_pi w
    have hgt_npi : -Real.pi < ϑ := Complex.neg_pi_lt_arg w
    refine ⟨?_, ?_⟩
    · by_contra hle
      push Not at hle
      have hsin_nn : 0 ≤ Real.sin (-ϑ - Real.pi / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hcos_eq : Real.cos ϑ = -Real.sin (-ϑ - Real.pi / 2) := by
        calc
          Real.cos ϑ = Real.cos ((-ϑ - Real.pi / 2) + Real.pi / 2) := by
            rw [← Real.cos_neg ϑ]; congr 1; ring
          _ = -Real.sin (-ϑ - Real.pi / 2) := Real.cos_add_pi_div_two _
      linarith
    · by_contra hge
      push Not at hge
      have hsin_nn : 0 ≤ Real.sin (ϑ - Real.pi / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hcos_eq : Real.cos ϑ = -Real.sin (ϑ - Real.pi / 2) := by
        calc
          Real.cos ϑ = Real.cos ((ϑ - Real.pi / 2) + Real.pi / 2) := by congr 1; ring
          _ = -Real.sin (ϑ - Real.pi / 2) := Real.cos_add_pi_div_two _
      linarith
  have hcpow_re : (w ^ (q : ℂ)).re = ‖w‖ ^ q * Real.cos (q * ϑ) := by
    rw [Complex.cpow_def_of_ne_zero hw_ne]
    have hlog : Complex.log w * (q : ℂ) =
        ((q * Real.log ‖w‖ : ℝ) : ℂ) + (((q * ϑ : ℝ) : ℂ) * Complex.I) := by
      apply Complex.ext
      · simp [Complex.log_re, mul_comm]
      · simp [Complex.log_im, ϑ, mul_comm]
    rw [hlog, Complex.exp_add_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_re, Complex.cos_ofReal_re,
      Complex.exp_ofReal_im, mul_zero, zero_mul, sub_zero, Complex.I_re,
      Complex.I_im, mul_one, Complex.sin_ofReal_im, add_zero]
    rw [Real.rpow_def_of_pos hnorm_pos, mul_comm (Real.log ‖w‖) q]
  have hw_re_eq : w.re = ‖w‖ * Real.cos ϑ := by
    rw [hcos_ϑ, mul_div_cancel₀ _ hnorm_pos.ne']
  have hm := mul_le_mul_of_nonneg_left (hineq ϑ hϑ_mem) (Real.rpow_nonneg hnorm_pos.le q)
  rw [mul_add, mul_one, ← mul_assoc (‖w‖ ^ q) (2 / c), mul_comm (‖w‖ ^ q) (2 / c),
    mul_assoc (2 / c), ← hcpow_re, ← mul_assoc (‖w‖ ^ q) K, mul_comm (‖w‖ ^ q) K, mul_assoc K,
    ← Real.mul_rpow hnorm_pos.le hcos_pos.le, ← hw_re_eq] at hm
  exact hm

private lemma riesz_step1_pos_real {q c K : ℝ} (hq1 : 1 < q) (hc : 0 < c) (hK : 0 < K)
    (hineq : ∀ ϑ ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
      1 + (2 / c) * Real.cos (q * ϑ) ≤ K * Real.cos ϑ ^ q)
    {ψ : ℂ → ℝ} (hψ_mem : MemLp (fun w ↦ (ψ w : ℂ)) (ENNReal.ofReal q) Complex.unitCircleMeasure)
    {ε : ℝ} (hε : 0 < ε) (hψ_ge : ∀ w, ε ≤ ψ w) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let F : ℂ → ℂ := fun z ↦
      -Complex.complexPoissonIntegral (fun w ↦ (ψ w : ℂ)) 0 +
        2 * boundaryRieszProj (fun w ↦ (ψ w : ℂ)) z
    eLpNorm (fun w ↦ F ((r : ℂ) * w)) (ENNReal.ofReal q) Complex.unitCircleMeasure ≤
      ENNReal.ofReal (K ^ (1 / q)) *
        eLpNorm (fun w ↦ (ψ w : ℂ)) (ENNReal.ofReal q) Complex.unitCircleMeasure := by
  intro F
  have hconj_cont : Continuous (conj : ℂ → ℂ) := (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq1.le
  let ψ_c : ℂ → ℂ := fun w ↦ (ψ w : ℂ)
  have hψc_int : Integrable ψ_c Complex.unitCircleMeasure := hψ_mem.integrable hqp1
  have hψ_int : Integrable ψ Complex.unitCircleMeasure := Complex.reCLM.integrable_comp hψc_int
  have hF_eq : ∀ z ∈ ball (0 : ℂ) 1,
      F z = Complex.complexPoissonIntegral ψ_c z + Complex.I * conjPoissonIntegral ψ_c z :=
    fun z hz ↦ (complexPoissonIntegral_add_I_mul_conjPoissonIntegral hψc_int hz).symm
  have hF_re_eq : ∀ z ∈ ball (0 : ℂ) 1, (F z).re = (Complex.complexPoissonIntegral ψ_c z).re := by
    intro z hz
    rw [hF_eq z hz]
    have him : (conjPoissonIntegral ψ_c z).im = 0 := by
      have hint : Integrable (fun ζ ↦ (conjPoissonKernel (z * conj ζ) : ℂ) * ψ_c ζ)
          Complex.unitCircleMeasure := by
        have hK_cont : ContinuousOn (fun ζ : ℂ ↦ (conjPoissonKernel (z * conj ζ) : ℂ))
            Complex.unitCircleSet := by
          rw [Complex.unitCircleSet_def]
          simp_rw [conjPoissonKernel_def]
          refine Complex.continuous_ofReal.comp_continuousOn
            (Complex.continuous_im.comp_continuousOn ?_)
          refine (continuousOn_const.add (continuousOn_const.mul hconj_cont.continuousOn)).div
            (continuousOn_const.sub (continuousOn_const.mul hconj_cont.continuousOn)) ?_
          intro ζ hζ h0
          have h1 : ‖z * conj ζ‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
          rw [norm_mul, RCLike.norm_conj, mem_sphere_zero_iff_norm.mp hζ, mul_one] at h1
          exact (mem_ball_zero_iff.mp hz).ne h1
        obtain ⟨MK, hMK⟩ := Complex.isCompact_unitCircleSet.exists_bound_of_continuousOn hK_cont
        refine (hψc_int.norm.const_mul MK).mono'
          ((Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
            (hK_cont.comp_continuous Complex.continuous_unitCircleParam
              Complex.unitCircleParam_mem_unitCircleSet).aestronglyMeasurable).mul
            hψc_int.aestronglyMeasurable) ?_
        filter_upwards [Complex.ae_mem_unitCircleSet] with ζ hζ
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hMK ζ hζ) (norm_nonneg _)
      rw [conjPoissonIntegral_def, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
      simp [ψ_c, ← Complex.ofReal_mul]
    simp [him]
  have hF_re_ge : ∀ z ∈ ball (0 : ℂ) 1, ε ≤ (F z).re := by
    intro z hz
    rw [hF_re_eq z hz, complexPoissonIntegral_eq_integral_unitCircleMeasure hψc_int hz,
      integral_unitCircleMeasure_eq_unitAddCircle]
    have hc_k := continuous_poissonKernel_toUnitCircle hz
    obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hc_k.continuousOn
    have hg := integrable_unitCircleMeasure_iff_unitAddCircle.mp hψc_int
    have hint : Integrable (fun s : UnitAddCircle ↦
        (unitPoissonKernel (z * conj (toUnitCircle s)) : ℂ) * ψ_c (toUnitCircle s)) volume := by
      refine (hg.norm.const_mul MK).mono'
        (((Complex.continuous_ofReal.comp hc_k).congr fun s ↦ by
            simp only [Function.comp_apply, unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)])
              |>.aestronglyMeasurable.mul hg.aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ ?_)
      rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s), norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    calc
      ε = ∫ s : UnitAddCircle, poissonKernel 0 z (toUnitCircle s) * ε := by
        rw [integral_mul_const, integral_poissonKernel_toUnitCircle hz, one_mul]
      _ ≤ ∫ s : UnitAddCircle,
            Complex.reCLM ((unitPoissonKernel (z * conj (toUnitCircle s)) : ℂ) *
              ψ_c (toUnitCircle s)) := by
        refine integral_mono
          ((hc_k.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const ε)
          (Complex.reCLM.integrable_comp hint) fun s ↦ ?_
        rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)]
        simp only [ψ_c, Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re]
        exact mul_le_mul_of_nonneg_left (hψ_ge _)
          (poissonKernel_toUnitCircle_nonneg (mem_ball_zero_iff.mp hz).le s)
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
    (differentiableOn_const _).add ((differentiableOn_boundaryRieszProj hψc_int).const_mul 2)
  have hFq_diff : DifferentiableOn ℂ (fun z ↦ F z ^ (q : ℂ)) (ball (0 : ℂ) 1) := by
    intro z hz
    have hdf : DifferentiableAt ℂ F z := (hF_diff z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    exact (hdf.cpow_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hε.trans_le (hF_re_ge z hz))))).differentiableWithinAt
  have hmean_nn : 0 ≤ ∫ t : UnitAddCircle, (F ((r : ℂ) * toUnitCircle t) ^ (q : ℂ)).re := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · refine integral_nonneg fun _ ↦ ?_
      simp only [Complex.ofReal_zero, zero_mul]
      have hF0 : F 0 = ((∫ w, ψ w ∂Complex.unitCircleMeasure : ℝ) : ℂ) := by
        rw [hF_eq 0 (mem_ball_self zero_lt_one), conjPoissonIntegral_def]
        simp only [zero_mul, conjPoissonKernel_zero, Complex.ofReal_zero, mul_zero,
          integral_zero, add_zero, complexPoissonIntegral_zero hψc_int]
        exact Complex.ofRealCLM.integral_comp_comm hψ_int
      have hint_pos : 0 < ∫ w, ψ w ∂Complex.unitCircleMeasure := by
        have heps := hF_re_ge 0 (mem_ball_self zero_lt_one)
        rw [hF0, Complex.ofReal_re] at heps
        exact hε.trans_le heps
      rw [hF0, ← Complex.ofReal_cpow hint_pos.le, Complex.ofReal_re]
      exact Real.rpow_nonneg hint_pos.le q
    · have hcont_pow : Continuous (fun t : UnitAddCircle ↦
          F ((r : ℂ) * toUnitCircle t) ^ (q : ℂ)) :=
        hFq_diff.continuousOn.comp_continuous (continuous_const.mul continuous_toUnitCircle)
          (mul_toUnitCircle_mem_ball hr0 hr1)
      have hint_pow : Integrable (fun t : UnitAddCircle ↦
          F ((r : ℂ) * toUnitCircle t) ^ (q : ℂ)) volume :=
        hcont_pow.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp_rw [← Complex.reCLM_apply]
      rw [Complex.reCLM.integral_comp_comm hint_pow, Complex.reCLM_apply]
      have hmv : Real.circleAverage (fun z : ℂ ↦ F z ^ (q : ℂ)) 0 r = F 0 ^ (q : ℂ) := by
        have hdc : DiffContOnCl ℂ (fun z : ℂ ↦ F z ^ (q : ℂ)) (ball 0 |r|) := by
          refine DifferentiableOn.diffContOnCl ?_
          rw [closure_ball 0 (abs_ne_zero.mpr hr_pos.ne'), abs_of_pos hr_pos]
          exact hFq_diff.mono (closedBall_subset_ball hr1)
        exact hdc.circleAverage
      have hint_eq : (∫ t : UnitAddCircle, F ((r : ℂ) * toUnitCircle t) ^ (q : ℂ)) =
          F 0 ^ (q : ℂ) := by
        rw [← integral_unitCircleMeasure_eq_unitAddCircle
          (g := fun w : ℂ ↦ F ((r : ℂ) * w) ^ (q : ℂ)),
          Complex.integral_unitCircleMeasure_eq, ← hmv, Real.circleAverage_def]
        congr 1
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        simp [circleMap, Complex.unitCircleParam_def, mul_comm Complex.I]
      rw [hint_eq]
      have hF0 : F 0 = ((∫ w, ψ w ∂Complex.unitCircleMeasure : ℝ) : ℂ) := by
        rw [hF_eq 0 (mem_ball_self zero_lt_one), conjPoissonIntegral_def]
        simp only [zero_mul, conjPoissonKernel_zero, Complex.ofReal_zero, mul_zero,
          integral_zero, add_zero, complexPoissonIntegral_zero hψc_int]
        exact Complex.ofRealCLM.integral_comp_comm hψ_int
      have hint_pos : 0 < ∫ w, ψ w ∂Complex.unitCircleMeasure := by
        have heps := hF_re_ge 0 (mem_ball_self zero_lt_one)
        rw [hF0, Complex.ofReal_re] at heps
        exact hε.trans_le heps
      rw [hF0, ← Complex.ofReal_cpow hint_pos.le, Complex.ofReal_re]
      exact Real.rpow_nonneg hint_pos.le q
  have hcont_F_rad : Continuous (fun t : UnitAddCircle ↦ F ((r : ℂ) * toUnitCircle t)) :=
    hF_diff.continuousOn.comp_continuous (continuous_const.mul continuous_toUnitCircle)
      (mul_toUnitCircle_mem_ball hr0 hr1)
  have hcont_P_rad : Continuous
      (fun t : UnitAddCircle ↦ Complex.complexPoissonIntegral ψ_c ((r : ℂ) * toUnitCircle t)) :=
    (harmonicOnNhd_complexPoissonIntegral_of_integrable hψc_int).continuousOn.comp_continuous
      (continuous_const.mul continuous_toUnitCircle) (mul_toUnitCircle_mem_ball hr0 hr1)
  have hint_Fq : Integrable (fun t : UnitAddCircle ↦ ‖F ((r : ℂ) * toUnitCircle t)‖ ^ q) volume :=
    (hcont_F_rad.norm.rpow_const fun _ ↦ Or.inr hq0.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_re : Integrable
      (fun t : UnitAddCircle ↦ (2 / c) * (F ((r : ℂ) * toUnitCircle t) ^ (q : ℂ)).re) volume := by
    have hcont_re : Continuous
        (fun t : UnitAddCircle ↦ (F ((r : ℂ) * toUnitCircle t) ^ (q : ℂ)).re) :=
      Complex.continuous_re.comp (hFq_diff.continuousOn.comp_continuous
        (continuous_const.mul continuous_toUnitCircle) (mul_toUnitCircle_mem_ball hr0 hr1))
    exact (hcont_re.const_mul (2 / c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_Pq : Integrable
      (fun t : UnitAddCircle ↦
        K * ‖Complex.complexPoissonIntegral ψ_c ((r : ℂ) * toUnitCircle t)‖ ^ q) volume :=
    ((hcont_P_rad.norm.rpow_const fun _ ↦ Or.inr hq0.le).const_mul K)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_le : ∫ t : UnitAddCircle, ‖F ((r : ℂ) * toUnitCircle t)‖ ^ q ≤
      K * ∫ t : UnitAddCircle,
        ‖Complex.complexPoissonIntegral ψ_c ((r : ℂ) * toUnitCircle t)‖ ^ q := by
    have hpt : ∀ t : UnitAddCircle,
        ‖F ((r : ℂ) * toUnitCircle t)‖ ^ q +
            (2 / c) * (F ((r : ℂ) * toUnitCircle t) ^ (q : ℂ)).re ≤
          K * ‖Complex.complexPoissonIntegral ψ_c ((r : ℂ) * toUnitCircle t)‖ ^ q := fun t ↦ by
      have hz := mul_toUnitCircle_mem_ball hr0 hr1 t
      have hre_pos : 0 < (F ((r : ℂ) * toUnitCircle t)).re := hε.trans_le (hF_re_ge _ hz)
      have h1 := complex_rpow_re_ineq hineq hre_pos
      have h2 : (F ((r : ℂ) * toUnitCircle t)).re ≤
          ‖Complex.complexPoissonIntegral ψ_c ((r : ℂ) * toUnitCircle t)‖ := by
        rw [hF_re_eq _ hz]
        exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hre_pos.le h2 hq0.le) hK.le)
    have hsum_le := integral_mono (hint_Fq.fun_add hint_re) hint_Pq hpt
    rw [integral_add hint_Fq hint_re, integral_const_mul, integral_const_mul] at hsum_le
    have hnn_term : 0 ≤ (2 / c) * ∫ t : UnitAddCircle,
        (F ((r : ℂ) * toUnitCircle t) ^ (q : ℂ)).re :=
      mul_nonneg (by positivity) hmean_nn
    linarith
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hptop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hstep_eLp : eLpNorm (fun w ↦ F ((r : ℂ) * w)) (ENNReal.ofReal q)
      Complex.unitCircleMeasure ≤
      ENNReal.ofReal (K ^ (1 / q)) *
        eLpNorm (fun w ↦ Complex.complexPoissonIntegral ψ_c ((r : ℂ) * w))
          (ENNReal.ofReal q) Complex.unitCircleMeasure := by
    rw [eLpNorm_unitCircleMeasure_eq_unitAddCircle, eLpNorm_unitCircleMeasure_eq_unitAddCircle,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hcont_F_rad.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hcont_P_rad.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    have hl1 : (∫⁻ t : UnitAddCircle, ‖F ((r : ℂ) * toUnitCircle t)‖ₑ ^ q) =
        ENNReal.ofReal (∫ t : UnitAddCircle, ‖F ((r : ℂ) * toUnitCircle t)‖ ^ q) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_Fq
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
      exact lintegral_congr fun t ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    have hl2 : (∫⁻ t : UnitAddCircle,
        ‖Complex.complexPoissonIntegral ψ_c ((r : ℂ) * toUnitCircle t)‖ₑ ^ q) =
        ENNReal.ofReal (∫ t : UnitAddCircle,
          ‖Complex.complexPoissonIntegral ψ_c ((r : ℂ) * toUnitCircle t)‖ ^ q) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        ((hcont_P_rad.norm.rpow_const fun _ ↦ Or.inr hq0.le).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
      exact lintegral_congr fun t ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    rw [hl1, hl2, ← ENNReal.ofReal_rpow_of_nonneg hK.le (by positivity),
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.ofReal_mul hK.le]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hint_le) (by positivity)
  exact hstep_eLp.trans (mul_le_mul_right
    (eLpNorm_radial_complexPoissonIntegral_le hqp1 hψ_mem hr0 hr1) _)

private lemma riesz_lt_three {q : ℝ} (hq1 : 1 < q) (hq3 : q < 3) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℂ),
      MemLp φ (ENNReal.ofReal q) Complex.unitCircleMeasure →
      ∀ {r : ℝ}, 0 ≤ r → r < 1 →
        eLpNorm (fun w ↦ boundaryRieszProj φ ((r : ℂ) * w))
          (ENNReal.ofReal q) Complex.unitCircleMeasure ≤
        ENNReal.ofReal A * eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure := by
  obtain ⟨c, K, hc_pos, hK_pos, hineq⟩ := exists_cos_rpow_ineq hq1 hq3
  have hconj_cont : Continuous (conj : ℂ → ℂ) := (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq1.le
  set M : ℝ := K ^ (1 / q)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hK_pos _
  set A : ℝ := 4 * M + 1 / 2
  have hA_pos : 0 < A := by positivity
  refine ⟨A, hA_pos, fun φ hφ {r} hr0 hr1 ↦ ?_⟩
  have hreal_case : ∀ (ψ : ℂ → ℝ),
      MemLp (fun w ↦ (ψ w : ℂ)) (ENNReal.ofReal q) Complex.unitCircleMeasure →
      eLpNorm (fun w ↦ (-Complex.complexPoissonIntegral (fun ζ ↦ (ψ ζ : ℂ)) 0 +
          2 * boundaryRieszProj (fun ζ ↦ (ψ ζ : ℂ)) ((r : ℂ) * w)))
        (ENNReal.ofReal q) Complex.unitCircleMeasure ≤
      ENNReal.ofReal (4 * M) *
        eLpNorm (fun w ↦ (ψ w : ℂ)) (ENNReal.ofReal q) Complex.unitCircleMeasure := by
    intro ψ hψ_mem
    let ψ_c : ℂ → ℂ := fun w ↦ (ψ w : ℂ)
    set N_e := eLpNorm ψ_c (ENNReal.ofReal q) Complex.unitCircleMeasure
    by_cases hN0 : N_e = 0
    · rw [hN0, mul_zero, nonpos_iff_eq_zero]
      have hae0 : ψ_c =ᵐ[Complex.unitCircleMeasure] 0 :=
        (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq0).ne').mp hN0
      have hP0 : Complex.complexPoissonIntegral ψ_c 0 = 0 := by
        rw [complexPoissonIntegral_zero (hψ_mem.integrable hqp1)]
        exact integral_eq_zero_of_ae hae0
      have hC0 : ∀ w ∈ sphere (0 : ℂ) 1, boundaryRieszProj ψ_c ((r : ℂ) * w) = 0 := by
        intro w hw
        rw [boundaryRieszProj_def]
        refine integral_eq_zero_of_ae (hae0.mono fun ζ hζ ↦ ?_)
        dsimp only at hζ ⊢
        rw [hζ, Pi.zero_apply, mul_zero]
      refine (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq0).ne').mpr ?_
      filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
      rw [Complex.unitCircleSet_def] at hw
      dsimp only [Pi.zero_apply]
      change -Complex.complexPoissonIntegral ψ_c 0 + 2 * boundaryRieszProj ψ_c ((r : ℂ) * w) = 0
      rw [hP0, hC0 w hw]
      ring
    · set ε : ℝ := N_e.toReal
      have hε_pos : 0 < ε := ENNReal.toReal_pos hN0 hψ_mem.eLpNorm_ne_top
      let ψ₁ : ℂ → ℝ := fun w ↦ max (ψ w) 0 + ε
      let ψ₂ : ℂ → ℝ := fun w ↦ max (-ψ w) 0 + ε
      let ψ₁c : ℂ → ℂ := fun w ↦ (ψ₁ w : ℂ)
      let ψ₂c : ℂ → ℂ := fun w ↦ (ψ₂ w : ℂ)
      have hψ_int : Integrable ψ Complex.unitCircleMeasure :=
        Complex.reCLM.integrable_comp (hψ_mem.integrable hqp1)
      have hpos_mem : MemLp (fun w ↦ ((max (ψ w) 0 : ℝ) : ℂ))
          (ENNReal.ofReal q) Complex.unitCircleMeasure := by
        refine MemLp.mono' hψ_mem.norm
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hψ_int.pos_part.aestronglyMeasurable)
          (Eventually.of_forall fun w ↦ ?_)
        rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _),
          Real.norm_eq_abs]
        exact max_le (le_abs_self _) (abs_nonneg _)
      have hneg_mem : MemLp (fun w ↦ ((max (-ψ w) 0 : ℝ) : ℂ))
          (ENNReal.ofReal q) Complex.unitCircleMeasure := by
        refine MemLp.mono' hψ_mem.norm
          (Complex.continuous_ofReal.comp_aestronglyMeasurable
            hψ_int.neg.pos_part.aestronglyMeasurable)
          (Eventually.of_forall fun w ↦ ?_)
        rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _),
          Real.norm_eq_abs]
        exact max_le (neg_le_abs _) (abs_nonneg _)
      have hconst_mem : MemLp (fun _ : ℂ ↦ (ε : ℂ))
          (ENNReal.ofReal q) Complex.unitCircleMeasure := memLp_const (ε : ℂ)
      have hψ₁_eq : ψ₁c = (fun w ↦ ((max (ψ w) 0 : ℝ) : ℂ)) + fun _ ↦ (ε : ℂ) := by
        ext w; simp [ψ₁c, ψ₁]
      have hψ₂_eq : ψ₂c = (fun w ↦ ((max (-ψ w) 0 : ℝ) : ℂ)) + fun _ ↦ (ε : ℂ) := by
        ext w; simp [ψ₂c, ψ₂]
      have hψ₁_mem : MemLp ψ₁c (ENNReal.ofReal q) Complex.unitCircleMeasure := by
        rw [hψ₁_eq]; exact hpos_mem.add hconst_mem
      have hψ₂_mem : MemLp ψ₂c (ENNReal.ofReal q) Complex.unitCircleMeasure := by
        rw [hψ₂_eq]; exact hneg_mem.add hconst_mem
      have hnorm_pos_le : eLpNorm (fun w ↦ ((max (ψ w) 0 : ℝ) : ℂ))
          (ENNReal.ofReal q) Complex.unitCircleMeasure ≤ N_e := by
        refine eLpNorm_mono_ae hpos_mem.aestronglyMeasurable (Eventually.of_forall fun w ↦ ?_)
        rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _),
          Real.norm_eq_abs]
        exact max_le (le_abs_self _) (abs_nonneg _)
      have hnorm_neg_le : eLpNorm (fun w ↦ ((max (-ψ w) 0 : ℝ) : ℂ))
          (ENNReal.ofReal q) Complex.unitCircleMeasure ≤ N_e := by
        refine eLpNorm_mono_ae hneg_mem.aestronglyMeasurable (Eventually.of_forall fun w ↦ ?_)
        rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _),
          Real.norm_eq_abs]
        exact max_le (neg_le_abs _) (abs_nonneg _)
      have hnorm_ε : eLpNorm (fun _ : ℂ ↦ (ε : ℂ))
          (ENNReal.ofReal q) Complex.unitCircleMeasure = N_e := by
        rw [eLpNorm_const (ε : ℂ) (ENNReal.ofReal_pos.mpr hq0).ne'
            (IsProbabilityMeasure.ne_zero _),
          measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm, Complex.norm_of_nonneg hε_pos.le,
          ENNReal.ofReal_toReal hψ_mem.eLpNorm_ne_top]
      have hψ₁_le : eLpNorm ψ₁c (ENNReal.ofReal q) Complex.unitCircleMeasure ≤ 2 * N_e := by
        rw [hψ₁_eq]
        exact (eLpNorm_add_le hqp1).trans
          (by rw [hnorm_ε, two_mul]; exact add_le_add_left hnorm_pos_le _)
      have hψ₂_le : eLpNorm ψ₂c (ENNReal.ofReal q) Complex.unitCircleMeasure ≤ 2 * N_e := by
        rw [hψ₂_eq]
        exact (eLpNorm_add_le hqp1).trans
          (by rw [hnorm_ε, two_mul]; exact add_le_add_left hnorm_neg_le _)
      let F₁ : ℂ → ℂ := fun z ↦ -Complex.complexPoissonIntegral ψ₁c 0 + 2 * boundaryRieszProj ψ₁c z
      let F₂ : ℂ → ℂ := fun z ↦ -Complex.complexPoissonIntegral ψ₂c 0 + 2 * boundaryRieszProj ψ₂c z
      have hb₁ := riesz_step1_pos_real hq1 hc_pos hK_pos hineq hψ₁_mem hε_pos
        (fun w ↦ by dsimp [ψ₁]; linarith [le_max_right (ψ w) 0]) hr0 hr1
      have hb₂ := riesz_step1_pos_real hq1 hc_pos hK_pos hineq hψ₂_mem hε_pos
        (fun w ↦ by dsimp [ψ₂]; linarith [le_max_right (-ψ w) 0]) hr0 hr1
      have hdiff_F : ∀ w ∈ sphere (0 : ℂ) 1,
          -Complex.complexPoissonIntegral ψ_c 0 + 2 * boundaryRieszProj ψ_c ((r : ℂ) * w) =
            F₁ ((r : ℂ) * w) - F₂ ((r : ℂ) * w) := by
        intro w hw
        have hz : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw, mul_one,
            Complex.norm_of_nonneg hr0]
          exact hr1
        have hψ_sub : ∀ ζ, ψ₁c ζ - ψ₂c ζ = ψ_c ζ := fun ζ ↦ by
          dsimp [ψ₁c, ψ₂c, ψ₁, ψ₂, ψ_c]
          rcases le_or_gt 0 (ψ ζ) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith)]; push_cast; ring
          · rw [max_eq_right h.le, max_eq_left (by linarith)]; push_cast; ring
        have hP0 : Complex.complexPoissonIntegral ψ₁c 0 - Complex.complexPoissonIntegral ψ₂c 0 =
            Complex.complexPoissonIntegral ψ_c 0 := by
          rw [complexPoissonIntegral_zero (hψ₁_mem.integrable hqp1),
            complexPoissonIntegral_zero (hψ₂_mem.integrable hqp1),
            complexPoissonIntegral_zero (hψ_mem.integrable hqp1),
            ← integral_sub (hψ₁_mem.integrable hqp1) (hψ₂_mem.integrable hqp1)]
          exact integral_congr_ae (Eventually.of_forall hψ_sub)
        have hC : boundaryRieszProj ψ₁c ((r : ℂ) * w) - boundaryRieszProj ψ₂c ((r : ℂ) * w) =
            boundaryRieszProj ψ_c ((r : ℂ) * w) := by
          rw [← boundaryRieszProj_sub (hψ₁_mem.integrable hqp1) (hψ₂_mem.integrable hqp1) hz]
          simp_rw [hψ_sub]
        dsimp [F₁, F₂]
        linear_combination hP0 - 2 * hC
      have hae_eq : (fun w ↦ -Complex.complexPoissonIntegral ψ_c 0 +
          2 * boundaryRieszProj ψ_c ((r : ℂ) * w)) =ᵐ[Complex.unitCircleMeasure]
          (fun w ↦ F₁ ((r : ℂ) * w)) - (fun w ↦ F₂ ((r : ℂ) * w)) := by
        filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
        rw [Complex.unitCircleSet_def] at hw
        exact hdiff_F w hw
      rw [eLpNorm_congr_ae hae_eq]
      calc
        eLpNorm ((fun w ↦ F₁ ((r : ℂ) * w)) - (fun w ↦ F₂ ((r : ℂ) * w)))
            (ENNReal.ofReal q) Complex.unitCircleMeasure
            ≤ eLpNorm (fun w ↦ F₁ ((r : ℂ) * w)) (ENNReal.ofReal q) Complex.unitCircleMeasure +
                eLpNorm (fun w ↦ F₂ ((r : ℂ) * w)) (ENNReal.ofReal q) Complex.unitCircleMeasure :=
              eLpNorm_sub_le hqp1
        _ ≤ ENNReal.ofReal M * (2 * N_e) + ENNReal.ofReal M * (2 * N_e) :=
              add_le_add (hb₁.trans (mul_le_mul_right hψ₁_le _))
                (hb₂.trans (mul_le_mul_right hψ₂_le _))
        _ = ENNReal.ofReal (4 * M) * N_e := by
              rw [show (4 : ℝ) * M = (2 : ℝ) * M + (2 : ℝ) * M by ring,
                ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
              ring
  let φ_re : ℂ → ℝ := fun w ↦ (φ w).re
  let φ_im : ℂ → ℝ := fun w ↦ (φ w).im
  have hφ_int : Integrable φ Complex.unitCircleMeasure := hφ.integrable hqp1
  have hre_int : Integrable φ_re Complex.unitCircleMeasure := Complex.reCLM.integrable_comp hφ_int
  have him_int : Integrable φ_im Complex.unitCircleMeasure := Complex.imCLM.integrable_comp hφ_int
  have hre_mem : MemLp (fun w ↦ (φ_re w : ℂ)) (ENNReal.ofReal q) Complex.unitCircleMeasure := by
    refine MemLp.mono' hφ.norm
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hre_int.aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm (φ w)
  have him_mem : MemLp (fun w ↦ (φ_im w : ℂ)) (ENNReal.ofReal q) Complex.unitCircleMeasure := by
    refine MemLp.mono' hφ.norm
      (Complex.continuous_ofReal.comp_aestronglyMeasurable him_int.aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_im_le_norm (φ w)
  have hre_le : eLpNorm (fun w ↦ (φ_re w : ℂ)) (ENNReal.ofReal q) Complex.unitCircleMeasure ≤
      eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure :=
    eLpNorm_mono_ae hre_mem.aestronglyMeasurable (Eventually.of_forall fun w ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_re_le_norm (φ w))
  have him_le : eLpNorm (fun w ↦ (φ_im w : ℂ)) (ENNReal.ofReal q) Complex.unitCircleMeasure ≤
      eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure :=
    eLpNorm_mono_ae him_mem.aestronglyMeasurable (Eventually.of_forall fun w ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_im_le_norm (φ w))
  let G_re : ℂ → ℂ := fun z ↦
    -Complex.complexPoissonIntegral (fun w ↦ (φ_re w : ℂ)) 0 +
      2 * boundaryRieszProj (fun w ↦ (φ_re w : ℂ)) z
  let G_im : ℂ → ℂ := fun z ↦
    -Complex.complexPoissonIntegral (fun w ↦ (φ_im w : ℂ)) 0 +
      2 * boundaryRieszProj (fun w ↦ (φ_im w : ℂ)) z
  have hGre := (hreal_case φ_re hre_mem).trans (mul_le_mul_right hre_le _)
  have hGim := (hreal_case φ_im him_mem).trans (mul_le_mul_right him_le _)
  have hP0_norm : eLpNorm (fun _ : ℂ ↦ Complex.complexPoissonIntegral φ 0)
      (ENNReal.ofReal q) Complex.unitCircleMeasure ≤
      eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure := by
    rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr hq0).ne' (IsProbabilityMeasure.ne_zero _),
      measure_univ, ENNReal.one_rpow, mul_one, complexPoissonIntegral_zero hφ_int, ← ofReal_norm]
    have h1 : ‖∫ w, φ w ∂Complex.unitCircleMeasure‖ ≤ ∫ w, ‖φ w‖ ∂Complex.unitCircleMeasure :=
      norm_integral_le_integral_norm _
    have h2 : ENNReal.ofReal (∫ w, ‖φ w‖ ∂Complex.unitCircleMeasure) =
        eLpNorm φ 1 Complex.unitCircleMeasure := by
      rw [eLpNorm_one_eq_lintegral_eNorm hφ_int.aestronglyMeasurable,
        ofReal_integral_norm_eq_lintegral_eNorm hφ_int]
    exact (ENNReal.ofReal_le_ofReal h1).trans
      (h2.trans_le (eLpNorm_le_eLpNorm_of_exponent_le hqp1))
  have hC_decomp : (fun w ↦ boundaryRieszProj φ ((r : ℂ) * w)) =ᵐ[Complex.unitCircleMeasure]
      (2⁻¹ : ℂ) • (((fun w ↦ G_re ((r : ℂ) * w)) +
        Complex.I • (fun w ↦ G_im ((r : ℂ) * w))) +
        (fun _ ↦ Complex.complexPoissonIntegral φ 0)) := by
    filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
    rw [Complex.unitCircleSet_def] at hw
    have hφ_split : φ = fun ζ ↦ (φ_re ζ : ℂ) + Complex.I * (φ_im ζ : ℂ) := by
      ext ζ; dsimp [φ_re, φ_im]; rw [mul_comm Complex.I, Complex.re_add_im]
    have hP0_split : Complex.complexPoissonIntegral φ 0 =
        Complex.complexPoissonIntegral (fun ζ ↦ (φ_re ζ : ℂ)) 0 +
          Complex.I * Complex.complexPoissonIntegral (fun ζ ↦ (φ_im ζ : ℂ)) 0 := by
      conv_lhs => rw [hφ_split]
      rw [complexPoissonIntegral_add (hre_mem.integrable hqp1)
        ((him_mem.integrable hqp1).const_mul Complex.I) (mem_ball_self zero_lt_one),
        complexPoissonIntegral_const_mul Complex.I (him_mem.integrable hqp1)
          (mem_ball_self zero_lt_one)]
    have hC_split : boundaryRieszProj φ ((r : ℂ) * w) =
        boundaryRieszProj (fun ζ ↦ (φ_re ζ : ℂ)) ((r : ℂ) * w) +
          Complex.I * boundaryRieszProj (fun ζ ↦ (φ_im ζ : ℂ)) ((r : ℂ) * w) := by
      have hz : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw, mul_one,
          Complex.norm_of_nonneg hr0]
        exact hr1
      conv_lhs => rw [hφ_split]
      rw [boundaryRieszProj_def, boundaryRieszProj_def, boundaryRieszProj_def]
      have hK : ContinuousOn (fun ζ : ℂ ↦ (1 - (r : ℂ) * w * conj ζ)⁻¹)
          Complex.unitCircleSet := by
        rw [Complex.unitCircleSet_def]
        refine (continuousOn_const.sub
          (continuousOn_const.mul hconj_cont.continuousOn)).inv₀ fun ζ hζ h0 ↦ ?_
        dsimp only [Pi.sub_apply, Pi.mul_apply] at h0
        have h1 : ‖(r : ℂ) * w * conj ζ‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
        rw [norm_mul, RCLike.norm_conj, mem_sphere_zero_iff_norm.mp hζ, mul_one] at h1
        exact (mem_ball_zero_iff.mp hz).ne h1
      obtain ⟨MK, hMK⟩ := Complex.isCompact_unitCircleSet.exists_bound_of_continuousOn hK
      have hi1 : Integrable (fun ζ ↦ (1 - (r : ℂ) * w * conj ζ)⁻¹ * (φ_re ζ : ℂ))
          Complex.unitCircleMeasure := by
        refine ((hre_mem.integrable hqp1).norm.const_mul MK).mono'
          ((Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
            (hK.comp_continuous Complex.continuous_unitCircleParam
              Complex.unitCircleParam_mem_unitCircleSet).aestronglyMeasurable).mul
            (hre_mem.integrable hqp1).aestronglyMeasurable) ?_
        filter_upwards [Complex.ae_mem_unitCircleSet] with ζ hζ
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hMK ζ hζ) (norm_nonneg _)
      have hi2 : Integrable (fun ζ ↦ (1 - (r : ℂ) * w * conj ζ)⁻¹ * (φ_im ζ : ℂ))
          Complex.unitCircleMeasure := by
        refine ((him_mem.integrable hqp1).norm.const_mul MK).mono'
          ((Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
            (hK.comp_continuous Complex.continuous_unitCircleParam
              Complex.unitCircleParam_mem_unitCircleSet).aestronglyMeasurable).mul
            (him_mem.integrable hqp1).aestronglyMeasurable) ?_
        filter_upwards [Complex.ae_mem_unitCircleSet] with ζ hζ
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hMK ζ hζ) (norm_nonneg _)
      have hi2_I : Integrable
          (fun ζ ↦ Complex.I * ((1 - (r : ℂ) * w * conj ζ)⁻¹ * (φ_im ζ : ℂ)))
          Complex.unitCircleMeasure := hi2.const_mul Complex.I
      rw [← integral_const_mul, ← integral_add hi1 hi2_I]
      refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
      dsimp only
      ring
    dsimp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, G_re, G_im]
    rw [hP0_split, hC_split]
    ring
  rw [eLpNorm_congr_ae hC_decomp, eLpNorm_const_smul]
  have hnorm_half : ‖(2⁻¹ : ℂ)‖ₑ = ENNReal.ofReal (1 / 2) := by
    rw [← ofReal_norm, norm_inv, Complex.norm_ofNat, one_div]
  rw [hnorm_half]
  have hsum1 := eLpNorm_add_le
    (f := (fun w ↦ G_re ((r : ℂ) * w)) + Complex.I • fun w ↦ G_im ((r : ℂ) * w))
    (g := fun _ ↦ Complex.complexPoissonIntegral φ 0)
    (μ := Complex.unitCircleMeasure) hqp1
  have hsum2 := eLpNorm_add_le
    (f := fun w ↦ G_re ((r : ℂ) * w))
    (g := Complex.I • fun w ↦ G_im ((r : ℂ) * w))
    (μ := Complex.unitCircleMeasure) hqp1
  have hI_smul : eLpNorm (Complex.I • fun w ↦ G_im ((r : ℂ) * w))
      (ENNReal.ofReal q) Complex.unitCircleMeasure =
      eLpNorm (fun w ↦ G_im ((r : ℂ) * w)) (ENNReal.ofReal q) Complex.unitCircleMeasure := by
    rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul]
  calc
    ENNReal.ofReal (1 / 2) * eLpNorm
        (((fun w ↦ G_re ((r : ℂ) * w)) + Complex.I • fun w ↦ G_im ((r : ℂ) * w)) +
          fun _ ↦ Complex.complexPoissonIntegral φ 0)
        (ENNReal.ofReal q) Complex.unitCircleMeasure
        ≤ ENNReal.ofReal (1 / 2) *
            ((ENNReal.ofReal (4 * M) * eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure +
              ENNReal.ofReal (4 * M) * eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure) +
              eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure) := by
          refine mul_le_mul_right (hsum1.trans (add_le_add ?_ hP0_norm)) _
          rw [hI_smul] at hsum2
          exact hsum2.trans (add_le_add hGre hGim)
    _ = ENNReal.ofReal A * eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure := by
          dsimp [A]
          have hcoef : ENNReal.ofReal (1 / 2) *
              (ENNReal.ofReal (4 * M) + ENNReal.ofReal (4 * M) + 1) =
              ENNReal.ofReal (4 * M + 1 / 2) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) zero_le_one,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
          rw [← hcoef]
          ring

private lemma riesz_gt_two {q : ℝ} (hq2 : 2 < q) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℂ),
      MemLp φ (ENNReal.ofReal q) Complex.unitCircleMeasure →
      ∀ {r : ℝ}, 0 ≤ r → r < 1 →
        eLpNorm (fun w ↦ boundaryRieszProj φ ((r : ℂ) * w))
          (ENNReal.ofReal q) Complex.unitCircleMeasure ≤
        ENNReal.ofReal A * eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure := by
  have hconj_cont : Continuous (conj : ℂ → ℂ) := (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hqp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq1.le
  set q' : ℝ := q / (q - 1)
  have hq'1 : 1 < q' := by
    dsimp [q']
    rw [one_lt_div (by linarith)]
    linarith
  have hq'3 : q' < 3 := by
    dsimp [q']
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hq'0 : 0 < q' := zero_lt_one.trans hq'1
  have hconj : q.HolderConjugate q' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq1, ?_⟩
    dsimp [q']
    field_simp [(show q - 1 ≠ 0 by linarith), hq0.ne']
    ring
  obtain ⟨A', hA'_pos, hA'⟩ := riesz_lt_three hq'1 hq'3
  refine ⟨max A' 1, lt_max_of_lt_left hA'_pos, fun φ hφ {r} hr0 hr1 ↦ ?_⟩
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp only [Complex.ofReal_zero, zero_mul]
    have hφ_int : Integrable φ Complex.unitCircleMeasure := hφ.integrable hqp1
    have hle1 : eLpNorm (fun _ : ℂ ↦ boundaryRieszProj φ 0)
        (ENNReal.ofReal q) Complex.unitCircleMeasure ≤
        eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure := by
      rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr hq0).ne' (IsProbabilityMeasure.ne_zero _),
        measure_univ, ENNReal.one_rpow, mul_one, boundaryRieszProj_zero_pt, ← ofReal_norm]
      have h1 : ‖∫ w, φ w ∂Complex.unitCircleMeasure‖ ≤ ∫ w, ‖φ w‖ ∂Complex.unitCircleMeasure :=
        norm_integral_le_integral_norm _
      have h2 : ENNReal.ofReal (∫ w, ‖φ w‖ ∂Complex.unitCircleMeasure) =
          eLpNorm φ 1 Complex.unitCircleMeasure := by
        rw [eLpNorm_one_eq_lintegral_eNorm hφ_int.aestronglyMeasurable,
          ofReal_integral_norm_eq_lintegral_eNorm hφ_int]
      exact (ENNReal.ofReal_le_ofReal h1).trans
        (h2.trans_le (eLpNorm_le_eLpNorm_of_exponent_le hqp1))
    calc
      eLpNorm (fun _ : ℂ ↦ boundaryRieszProj φ 0)
          (ENNReal.ofReal q) Complex.unitCircleMeasure
          ≤ 1 * eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure := by simpa using hle1
      _ ≤ ENNReal.ofReal (max A' 1) * eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure := by
          refine mul_le_mul_left ?_ _
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (le_max_right A' 1)
  · have hφ_int : Integrable φ Complex.unitCircleMeasure := hφ.integrable hqp1
    let h_rad : ℂ → ℂ := fun w ↦ boundaryRieszProj φ ((r : ℂ) * w)
    have hh_cont_ball : ContinuousOn (boundaryRieszProj φ) (ball (0 : ℂ) 1) :=
      (differentiableOn_boundaryRieszProj hφ_int).continuousOn
    have hh_cont_u : Continuous (fun s : UnitAddCircle ↦ h_rad (toUnitCircle s)) :=
      hh_cont_ball.comp_continuous (continuous_const.mul continuous_toUnitCircle)
        (mul_toUnitCircle_mem_ball hr0 hr1)
    set I_val : ℝ := ∫ s : UnitAddCircle, ‖h_rad (toUnitCircle s)‖ ^ q
    have hI_nn : 0 ≤ I_val := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q
    rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
    · have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
      have hptop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [eLpNorm_unitCircleMeasure_eq_unitAddCircle,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hh_cont_u.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le]
      have hl : (∫⁻ s : UnitAddCircle, ‖h_rad (toUnitCircle s)‖ₑ ^ q) =
          ENNReal.ofReal I_val := by
        rw [ofReal_integral_eq_lintegral_ofReal
          ((hh_cont_u.norm.rpow_const fun _ ↦ Or.inr hq0.le).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
        exact lintegral_congr fun s ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
      rw [hl, ← hI0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by positivity)]
      exact zero_le
    · let ψ : ℂ → ℂ := fun w ↦ ((‖h_rad w‖ ^ (q - 2) : ℝ) : ℂ) * h_rad w
      have hψ_cont_sph : ContinuousOn ψ (sphere (0 : ℂ) 1) := by
        have hhc : ContinuousOn h_rad (sphere (0 : ℂ) 1) :=
          hh_cont_ball.comp (continuous_const.mul continuous_id).continuousOn fun w hw ↦ by
            rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw, mul_one,
              Complex.norm_of_nonneg hr0]
            exact hr1
        exact (Complex.continuous_ofReal.comp_continuousOn
          (hhc.norm.rpow_const fun _ _ ↦ Or.inr (by linarith))).mul hhc
      have hψ_cont_u : Continuous (fun s : UnitAddCircle ↦ ψ (toUnitCircle s)) :=
        hψ_cont_sph.comp_continuous continuous_toUnitCircle toUnitCircle_mem_sphere
      have hψ_mem : MemLp ψ (ENNReal.ofReal q') Complex.unitCircleMeasure := by
        rw [memLp_unitCircleMeasure_iff_unitAddCircle]
        obtain ⟨Mψ, hMψ⟩ := isCompact_univ.exists_bound_of_continuousOn hψ_cont_u.continuousOn
        exact MemLp.of_bound hψ_cont_u.aestronglyMeasurable Mψ
          (Eventually.of_forall fun s ↦ hMψ s (mem_univ s))
      have hψ_int : Integrable ψ Complex.unitCircleMeasure :=
        hψ_mem.integrable (by simpa using ENNReal.ofReal_le_ofReal hq'1.le)
      have hψ_norm_pow : ∀ s : UnitAddCircle,
          ‖ψ (toUnitCircle s)‖ ^ q' = ‖h_rad (toUnitCircle s)‖ ^ q := fun s ↦ by
        dsimp [ψ]
        rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_add_one' (norm_nonneg _) (by linarith),
          show q - 2 + 1 = q - 1 by ring, ← Real.rpow_mul (norm_nonneg _)]
        congr 1
        dsimp [q']
        field_simp [(show q - 1 ≠ 0 by linarith)]
      have hψ_eLp : eLpNorm ψ (ENNReal.ofReal q') Complex.unitCircleMeasure =
          ENNReal.ofReal (I_val ^ (1 / q')) := by
        have hp'0 : ENNReal.ofReal q' ≠ 0 := (ENNReal.ofReal_pos.mpr hq'0).ne'
        have hp'top : ENNReal.ofReal q' ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [eLpNorm_unitCircleMeasure_eq_unitAddCircle,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp'top hψ_cont_u.aestronglyMeasurable,
          ENNReal.toReal_ofReal hq'0.le, ← ENNReal.ofReal_rpow_of_nonneg hI_pos.le (by positivity)]
        congr 1
        rw [ofReal_integral_eq_lintegral_ofReal
          ((hh_cont_u.norm.rpow_const fun _ ↦ Or.inr hq0.le).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
        refine lintegral_congr fun s ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq'0.le, hψ_norm_pow]
      have hfub : (I_val : ℂ) =
          ∫ u : UnitAddCircle, φ (toUnitCircle u) *
            conj (boundaryRieszProj ψ ((r : ℂ) * toUnitCircle u)) := by
        have hI_c : (I_val : ℂ) =
            ∫ s : UnitAddCircle, h_rad (toUnitCircle s) * conj (ψ (toUnitCircle s)) := by
          have hint_I : Integrable (fun s : UnitAddCircle ↦ ‖h_rad (toUnitCircle s)‖ ^ q) volume :=
            (hh_cont_u.norm.rpow_const fun _ ↦ Or.inr hq0.le).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint_I]
          refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          dsimp only [Complex.ofRealCLM_apply, ψ]
          rw [map_mul, Complex.conj_ofReal,
            show h_rad (toUnitCircle s) *
                (((‖h_rad (toUnitCircle s)‖ ^ (q - 2) : ℝ) : ℂ) * conj (h_rad (toUnitCircle s))) =
              ((‖h_rad (toUnitCircle s)‖ ^ (q - 2) : ℝ) : ℂ) *
                (h_rad (toUnitCircle s) * conj (h_rad (toUnitCircle s))) by ring,
            Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
          congr 1
          rcases eq_or_lt_of_le (norm_nonneg (h_rad (toUnitCircle s))) with h0 | hpos
          · rw [← h0, Real.zero_rpow hq0.ne', Real.zero_rpow (by linarith), zero_mul]
          · rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_add hpos]
            congr 1; ring
        let K_prod : UnitAddCircle × UnitAddCircle → ℂ := fun p_su ↦
          (1 - (r : ℂ) * toUnitCircle p_su.1 * conj (toUnitCircle p_su.2))⁻¹ *
            φ (toUnitCircle p_su.2) * conj (ψ (toUnitCircle p_su.1))
        have hK_kern_cont : Continuous (fun p_su : UnitAddCircle × UnitAddCircle ↦
            (1 - (r : ℂ) * toUnitCircle p_su.1 * conj (toUnitCircle p_su.2))⁻¹ *
              conj (ψ (toUnitCircle p_su.1))) := by
          refine Continuous.mul ?_ (hconj_cont.comp (hψ_cont_u.comp continuous_fst))
          refine Continuous.inv₀ ?_ fun p_su h0 ↦ ?_
          · exact continuous_const.sub ((continuous_const.mul
              (continuous_toUnitCircle.comp continuous_fst)).mul
                (hconj_cont.comp (continuous_toUnitCircle.comp continuous_snd)))
          · have h1 : ‖(r : ℂ) * toUnitCircle p_su.1 * conj (toUnitCircle p_su.2)‖ = 1 := by
              rw [(sub_eq_zero.mp h0).symm, norm_one]
            rw [norm_mul, norm_mul, Complex.norm_of_nonneg hr0, norm_toUnitCircle,
              RCLike.norm_conj, norm_toUnitCircle, mul_one, mul_one] at h1
            exact hr1.ne h1
        obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK_kern_cont.continuousOn
        have hφ_u_int := integrable_unitCircleMeasure_iff_unitAddCircle.mp hφ_int
        have hprod_int : Integrable K_prod (volume.prod volume) := by
          have hbase : Integrable (fun p_su : UnitAddCircle × UnitAddCircle ↦
              MK * ‖φ (toUnitCircle p_su.2)‖) (volume.prod volume) := by
            simpa [mul_comm MK] using
              (integrable_const MK (μ := (volume : Measure UnitAddCircle))).mul_prod hφ_u_int.norm
          have hmeas_φ : AEStronglyMeasurable
              (fun p_su : UnitAddCircle × UnitAddCircle ↦ φ (toUnitCircle p_su.2))
              (volume.prod volume) := by
            have h1 := (integrable_const (1 : ℂ) (μ := (volume : Measure UnitAddCircle))).mul_prod
              hφ_u_int
            simpa [one_mul] using h1.aestronglyMeasurable
          refine hbase.mono'
            ((hK_kern_cont.aestronglyMeasurable.fun_mul hmeas_φ).congr
              (Eventually.of_forall fun p_su ↦ by dsimp [K_prod]; ring))
            (Eventually.of_forall fun p_su ↦ ?_)
          dsimp [K_prod]
          rw [show (1 - (r : ℂ) * toUnitCircle p_su.1 * conj (toUnitCircle p_su.2))⁻¹ *
                φ (toUnitCircle p_su.2) * conj (ψ (toUnitCircle p_su.1)) =
              ((1 - (r : ℂ) * toUnitCircle p_su.1 * conj (toUnitCircle p_su.2))⁻¹ *
                conj (ψ (toUnitCircle p_su.1))) * φ (toUnitCircle p_su.2) by ring,
            norm_mul]
          exact mul_le_mul_of_nonneg_right (hMK p_su (mem_univ _)) (norm_nonneg _)
        have hleft : (∫ s : UnitAddCircle, h_rad (toUnitCircle s) * conj (ψ (toUnitCircle s))) =
            ∫ s : UnitAddCircle, ∫ u : UnitAddCircle, K_prod (s, u) := by
          refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          dsimp only [h_rad]
          rw [boundaryRieszProj_def, integral_unitCircleMeasure_eq_unitAddCircle,
            ← integral_mul_const]
        have hright : (∫ u : UnitAddCircle, ∫ s : UnitAddCircle, K_prod (s, u)) =
            ∫ u : UnitAddCircle, φ (toUnitCircle u) *
              conj (boundaryRieszProj ψ ((r : ℂ) * toUnitCircle u)) := by
          refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
          dsimp only [K_prod]
          have hpull : (fun s : UnitAddCircle ↦
              (1 - (r : ℂ) * toUnitCircle s * conj (toUnitCircle u))⁻¹ *
                φ (toUnitCircle u) * conj (ψ (toUnitCircle s))) =
              fun s : UnitAddCircle ↦ φ (toUnitCircle u) *
                conj ((1 - (r : ℂ) * toUnitCircle u * conj (toUnitCircle s))⁻¹ *
                  ψ (toUnitCircle s)) := by
            ext s
            simp only [map_mul, map_inv₀, map_sub, map_one, Complex.conj_ofReal,
              RingHomCompTriple.comp_apply, RingHom.id_apply]
            ring
          simp_rw [hpull]
          rw [integral_const_mul]
          congr 1
          have hcont_inner : Continuous (fun s : UnitAddCircle ↦
              (1 - (r : ℂ) * toUnitCircle u * conj (toUnitCircle s))⁻¹ * ψ (toUnitCircle s)) := by
            refine Continuous.mul ?_ hψ_cont_u
            refine Continuous.inv₀ (continuous_const.sub (continuous_const.mul
              (hconj_cont.comp continuous_toUnitCircle))) fun s h0 ↦ ?_
            have h1 : ‖(r : ℂ) * toUnitCircle u * conj (toUnitCircle s)‖ = 1 := by
              rw [(sub_eq_zero.mp h0).symm, norm_one]
            rw [norm_mul, norm_mul, Complex.norm_of_nonneg hr0, norm_toUnitCircle,
              RCLike.norm_conj, norm_toUnitCircle, mul_one, mul_one] at h1
            exact hr1.ne h1
          have hint_inner : Integrable (fun s : UnitAddCircle ↦
              (1 - (r : ℂ) * toUnitCircle u * conj (toUnitCircle s))⁻¹ * ψ (toUnitCircle s))
              volume :=
            hcont_inner.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hcomm := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint_inner
          dsimp only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
            Complex.conjCLE_apply] at hcomm
          rw [hcomm, boundaryRieszProj_def, integral_unitCircleMeasure_eq_unitAddCircle]
        rw [hI_c, hleft, ← integral_prod _ hprod_int, integral_prod_symm _ hprod_int, hright]
      have hCψ_cont : Continuous (fun u : UnitAddCircle ↦
          boundaryRieszProj ψ ((r : ℂ) * toUnitCircle u)) :=
        (differentiableOn_boundaryRieszProj hψ_int).continuousOn.comp_continuous
          (continuous_const.mul continuous_toUnitCircle) (mul_toUnitCircle_mem_ball hr0 hr1)
      have hφ_u_mem : MemLp (fun u : UnitAddCircle ↦ φ (toUnitCircle u))
          (ENNReal.ofReal q) volume := memLp_unitCircleMeasure_iff_unitAddCircle.mp hφ
      have hholder : ENNReal.ofReal I_val ≤
          eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure *
            eLpNorm (fun w ↦ boundaryRieszProj ψ ((r : ℂ) * w))
              (ENNReal.ofReal q') Complex.unitCircleMeasure := by
        have hI_le : I_val ≤ ∫ u : UnitAddCircle,
            ‖φ (toUnitCircle u)‖ * ‖boundaryRieszProj ψ ((r : ℂ) * toUnitCircle u)‖ := by
          have h1 : I_val = ‖(I_val : ℂ)‖ := by rw [Complex.norm_of_nonneg hI_pos.le]
          rw [h1, hfub]
          refine (norm_integral_le_integral_norm _).trans_eq
            (integral_congr_ae (Eventually.of_forall fun u ↦ ?_))
          dsimp only
          rw [norm_mul, RCLike.norm_conj]
        obtain ⟨MCψ, hMCψ⟩ := isCompact_univ.exists_bound_of_continuousOn hCψ_cont.continuousOn
        have hint_prod : Integrable (fun u : UnitAddCircle ↦
            ‖φ (toUnitCircle u)‖ * ‖boundaryRieszProj ψ ((r : ℂ) * toUnitCircle u)‖) volume := by
          have hφ_u_int := integrable_unitCircleMeasure_iff_unitAddCircle.mp hφ_int
          refine (hφ_u_int.norm.const_mul MCψ).mono'
            (hφ_u_int.norm.aestronglyMeasurable.fun_mul hCψ_cont.norm.aestronglyMeasurable)
            (Eventually.of_forall fun u ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm MCψ]
          exact mul_le_mul_of_nonneg_left (hMCψ u (mem_univ u)) (norm_nonneg _)
        have hlin_le : ENNReal.ofReal I_val ≤ ∫⁻ u : UnitAddCircle,
            ‖φ (toUnitCircle u)‖ₑ * ‖boundaryRieszProj ψ ((r : ℂ) * toUnitCircle u)‖ₑ := by
          refine (ENNReal.ofReal_le_ofReal hI_le).trans_eq ?_
          rw [ofReal_integral_eq_lintegral_ofReal hint_prod
            (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact lintegral_congr fun u ↦ by
            rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
        have hhold_enn := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure UnitAddCircle) hconj
          hφ_u_mem.aestronglyMeasurable.eNorm hCψ_cont.aestronglyMeasurable.eNorm
        rw [eLpNorm_unitCircleMeasure_eq_unitAddCircle, eLpNorm_unitCircleMeasure_eq_unitAddCircle,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
            ENNReal.ofReal_ne_top hφ_u_mem.aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq'0).ne'
            ENNReal.ofReal_ne_top hCψ_cont.aestronglyMeasurable,
          ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hq'0.le]
        exact hlin_le.trans hhold_enn
      have hdual_bound := hholder.trans (mul_le_mul_right (hA' ψ hψ_mem hr0 hr1) _)
      rw [hψ_eLp] at hdual_bound
      have hreal_bound : I_val ≤
          (eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure).toReal * A' *
            I_val ^ (1 / q') := by
        have hfin : eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure *
            (ENNReal.ofReal A' * ENNReal.ofReal (I_val ^ (1 / q'))) ≠ ⊤ :=
          ENNReal.mul_ne_top hφ.eLpNorm_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        have ht := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hdual_bound
        rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA'_pos.le,
          ENNReal.toReal_ofReal (Real.rpow_nonneg hI_pos.le _), ← mul_assoc] at ht
      have hdiv : I_val ^ (1 / q) ≤
          A' * (eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure).toReal := by
        have hprod_I : I_val ^ (1 / q) * I_val ^ (1 / q') = I_val := by
          rw [← Real.rpow_add hI_pos, one_div, one_div, hconj.inv_add_inv_eq_one, Real.rpow_one]
        conv_lhs at hreal_bound => rw [← hprod_I]
        have hcanc := le_of_mul_le_mul_right hreal_bound (Real.rpow_pos_of_pos hI_pos (1 / q'))
        linarith
      have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
      have hptop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
      have hl_eq : eLpNorm h_rad (ENNReal.ofReal q) Complex.unitCircleMeasure =
          ENNReal.ofReal (I_val ^ (1 / q)) := by
        rw [eLpNorm_unitCircleMeasure_eq_unitAddCircle,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hh_cont_u.aestronglyMeasurable,
          ENNReal.toReal_ofReal hq0.le, ← ENNReal.ofReal_rpow_of_nonneg hI_pos.le (by positivity)]
        congr 1
        rw [ofReal_integral_eq_lintegral_ofReal
          ((hh_cont_u.norm.rpow_const fun _ ↦ Or.inr hq0.le).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
        exact lintegral_congr fun s ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
      rw [hl_eq]
      calc
        ENNReal.ofReal (I_val ^ (1 / q))
            ≤ ENNReal.ofReal
                (A' * (eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure).toReal) :=
              ENNReal.ofReal_le_ofReal hdiv
        _ = ENNReal.ofReal A' * eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure := by
              rw [ENNReal.ofReal_mul hA'_pos.le, ENNReal.ofReal_toReal hφ.eLpNorm_ne_top]
        _ ≤ ENNReal.ofReal (max A' 1) * eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure :=
              mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left A' 1)) _

/-- **Theorem 1.1** (`main.tex:449-457`, M. Riesz's theorem): for every
$p \in (1, \infty)$, there exists a constant $A_p > 0$ such that for every
$\phi \in L^p(\mathbb{T})$, $C(\phi) = P_+(\phi) \in H^p(\mathbb{D})$ and
$\|C(\phi)\|_p \le A_p \|\phi\|_{L^p}$. -/
theorem rieszProjection_theorem {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p < ⊤) :
    ∃ A : ℝ, 0 < A ∧ ∀ φ : ℂ → ℂ, MemLp φ p Complex.unitCircleMeasure →
      MemAnalyticHardy p (boundaryRieszProj φ) ∧
        hardyNorm p (boundaryRieszProj φ) ≤ A * circleLpNorm p φ := by
  set q : ℝ := p.toReal
  have hp_eq : ENNReal.ofReal q = p := ENNReal.ofReal_toReal hptop.ne
  have hq1 : 1 < q := by
    rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one, hp_eq, ENNReal.ofReal_one]
    exact hp1
  have hslice_all : ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℂ),
      MemLp φ (ENNReal.ofReal q) Complex.unitCircleMeasure →
      ∀ {r : ℝ}, 0 ≤ r → r < 1 →
        eLpNorm (fun w ↦ boundaryRieszProj φ ((r : ℂ) * w))
          (ENNReal.ofReal q) Complex.unitCircleMeasure ≤
        ENNReal.ofReal A * eLpNorm φ (ENNReal.ofReal q) Complex.unitCircleMeasure := by
    rcases lt_or_ge q 3 with hlt | hge
    · exact riesz_lt_three hq1 hlt
    · exact riesz_gt_two (by linarith)
  obtain ⟨A, hA_pos, hA⟩ := hslice_all
  refine ⟨A, hA_pos, fun φ hφ ↦ ?_⟩
  rw [← hp_eq] at hφ
  have hφ_int : Integrable φ Complex.unitCircleMeasure :=
    hφ.integrable (by rw [hp_eq]; exact hp1.le)
  have hsup : hardyENorm p (boundaryRieszProj φ) ≤
      ENNReal.ofReal A * eLpNorm φ p Complex.unitCircleMeasure := by
    rw [hardyENorm_of_ne_top hptop.ne, ← hp_eq]
    exact iSup_le fun r ↦ hA φ hφ r.2.1.le r.2.2
  rw [hp_eq] at hφ
  have hfin : hardyENorm p (boundaryRieszProj φ) < ⊤ :=
    hsup.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.eLpNorm_lt_top)
  have hmem_an : MemAnalyticHardy p (boundaryRieszProj φ) := by
    rw [memAnalyticHardy_iff]
    exact ⟨hp1.le, differentiableOn_boundaryRieszProj hφ_int, hfin⟩
  refine ⟨hmem_an, ?_⟩
  rw [hardyNorm_def, circleLpNorm_def,
    ← ENNReal.toReal_ofReal hA_pos.le,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ.eLpNorm_ne_top) hsup

/-! ### Endpoint counterexamples at $p = 1$ and $p = \infty$ (`main.tex:466-470`) -/

/-- Endpoint counterexample at $p = 1$ (`main.tex:467-470`): for $f_1(z) = \frac{1 + z}{1 - z}$ on
$\mathbb{D}$, $f_1$ is analytic on $\mathbb{D}$, $\mathrm{Re} f_1 = P \in h^1(\mathbb{D})$,
yet $f_1 \notin H^1(\mathbb{D})$. -/
theorem riesz_counterexample_one :
    let f₁ : ℂ → ℂ := fun z ↦ (1 + z) / (1 - z)
    DifferentiableOn ℂ f₁ (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, (f₁ z).re = unitPoissonKernel z) ∧
      MemHarmonicHardy 1 (fun z ↦ ((f₁ z).re : ℂ)) ∧
      ¬ MemAnalyticHardy 1 f₁ := by
  intro f₁
  have h1z_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz h0 ↦
    (mem_ball_zero_iff.mp hz).ne (by rw [(sub_eq_zero.mp h0).symm, norm_one])
  have hf₁_diff : DifferentiableOn ℂ f₁ (ball (0 : ℂ) 1) :=
    ((differentiableOn_const 1).add differentiableOn_id).div
      ((differentiableOn_const 1).sub differentiableOn_id) h1z_ne
  have hre_eq : ∀ z ∈ ball (0 : ℂ) 1, (f₁ z).re = unitPoissonKernel z := by
    intro z hz
    dsimp [f₁]
    rw [unitPoissonKernel_def, Complex.div_re, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply z]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      Complex.sub_im, zero_add, zero_sub]
    have hden : Complex.normSq (1 - z) ≠ 0 := (Complex.normSq_pos.mpr (h1z_ne z hz)).ne'
    field_simp [hden]
    ring
  have hharm_re : MemHarmonicHardy 1 (fun z ↦ ((f₁ z).re : ℂ)) := by
    rw [memHarmonicHardy_iff]
    have hharm : InnerProductSpace.HarmonicOnNhd (fun z ↦ ((f₁ z).re : ℂ)) (ball (0 : ℂ) 1) := by
      have han : AnalyticOnNhd ℂ ((2⁻¹ : ℂ) • f₁) (ball (0 : ℂ) 1) :=
        (hf₁_diff.const_smul (2⁻¹ : ℂ)).analyticOnNhd isOpen_ball
      have hsum := Complex.harmonicOnNhd_add_conj_of_analyticOnNhd han han
      intro z hz
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mp (hsum z hz)
      filter_upwards [isOpen_ball.mem_nhds hz] with w _
      dsimp only [Pi.smul_apply, smul_eq_mul]
      apply Complex.ext
      · simp; ring
      · simp
    refine ⟨le_rfl, hharm, ?_⟩
    rw [hardyENorm_of_ne_top ENNReal.one_ne_top]
    refine lt_of_le_of_lt (b := 1) (iSup_le fun r ↦ ?_) ENNReal.one_lt_top
    rw [eLpNorm_unitCircleMeasure_eq_unitAddCircle]
    have hcont_u : Continuous (fun s : UnitAddCircle ↦
        (((f₁ ((r.1 : ℂ) * toUnitCircle s)).re : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Complex.continuous_re.comp
        (hf₁_diff.continuousOn.comp_continuous (continuous_const.mul continuous_toUnitCircle)
          (mul_toUnitCircle_mem_ball r.2.1.le r.2.2)))
    rw [eLpNorm_one_eq_lintegral_eNorm hcont_u.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm
        (hcont_u.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hint_eq : ∫ s : UnitAddCircle, ‖(((f₁ ((r.1 : ℂ) * toUnitCircle s)).re : ℝ) : ℂ)‖ = 1 := by
      have hcongr : (fun s : UnitAddCircle ↦
          ‖(((f₁ ((r.1 : ℂ) * toUnitCircle s)).re : ℝ) : ℂ)‖) =
          fun s : UnitAddCircle ↦
            poissonKernel 0 ((r.1 : ℂ)) (toUnitCircle s) := by
        ext s
        have hz := mul_toUnitCircle_mem_ball r.2.1.le r.2.2 s
        rw [hre_eq _ hz, Complex.norm_real]
        have hsymm : unitPoissonKernel ((r.1 : ℂ) * toUnitCircle s) =
            unitPoissonKernel ((r.1 : ℂ) * conj (toUnitCircle s)) := by
          have hc : conj ((r.1 : ℂ) * toUnitCircle s) = (r.1 : ℂ) * conj (toUnitCircle s) := by
            simp
          rw [← hc, unitPoissonKernel_def, unitPoissonKernel_def, RCLike.norm_conj,
            show (1 : ℂ) - conj ((r.1 : ℂ) * toUnitCircle s) =
              conj (1 - (r.1 : ℂ) * toUnitCircle s) by simp,
            RCLike.norm_conj]
        rw [hsymm, unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s),
          Real.norm_of_nonneg (poissonKernel_toUnitCircle_nonneg (by
            rw [Complex.norm_of_nonneg r.2.1.le]; exact r.2.2.le) s)]
      rw [hcongr]
      exact integral_poissonKernel_toUnitCircle (by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg r.2.1.le]; exact r.2.2)
    rw [hint_eq, ENNReal.ofReal_one]
  have hnot_H1 : ¬ MemAnalyticHardy 1 f₁ := by
    intro hmem
    let _ : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
    have hinv_mem : MemAnalyticHardy (ENNReal.ofReal 1)
        (fun z : ℂ ↦ (1 - z) ^ (-((1 / (1 : ℝ) : ℝ) : ℂ))) := by
      have heq : EqOn (fun z : ℂ ↦ (1 - z) ^ (-((1 / (1 : ℝ) : ℝ) : ℂ)))
          (fun z : ℂ ↦ (2⁻¹ : ℂ) * (f₁ z + 1)) (ball (0 : ℂ) 1) := by
        intro z hz
        simp only [div_one, Complex.ofReal_one, Complex.cpow_neg_one]
        dsimp [f₁]
        have hne := h1z_ne z hz
        field_simp [hne]
        ring
      rw [memAnalyticHardy_congr_ball heq, memAnalyticHardy_iff, ENNReal.ofReal_one]
      have hm1' := memAnalyticHardy_iff.mp hmem
      refine ⟨le_rfl, (hf₁_diff.add (differentiableOn_const 1)).const_mul _, ?_⟩
      rw [hardyENorm_of_ne_top ENNReal.one_ne_top]
      refine lt_of_le_of_lt (b := hardyENorm 1 f₁ + 1) (iSup_le fun r ↦ ?_)
        (ENNReal.add_lt_top.mpr ⟨hm1'.2.2, ENNReal.one_lt_top⟩)
      have hsm : (fun w ↦ (2⁻¹ : ℂ) * (f₁ ((r.1 : ℂ) * w) + 1)) =
          (2⁻¹ : ℂ) • ((fun w ↦ f₁ ((r.1 : ℂ) * w)) + fun _ ↦ 1) := by ext w; simp
      rw [hsm, eLpNorm_const_smul, ← ofReal_norm, norm_inv, Complex.norm_ofNat]
      refine (mul_le_of_le_one_left' (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))).trans ?_
      refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ ?_)
      · rw [hardyENorm_of_ne_top ENNReal.one_ne_top]
        exact le_iSup (fun s : Ioo (0 : ℝ) 1 ↦
          eLpNorm (fun w ↦ f₁ ((s.1 : ℂ) * w)) 1 Complex.unitCircleMeasure) r
      · rw [eLpNorm_const _ one_ne_zero (IsProbabilityMeasure.ne_zero _)]; simp
    exact Complex.DiskHardySpace.not_satisfiesHardyBound_powerSubOne 1
      ((memAnalyticHardy_ofReal_iff_satisfiesHardyBound le_rfl).mp hinv_mem).2
  exact ⟨hf₁_diff, hre_eq, hharm_re, hnot_H1⟩

/-- Endpoint counterexample at $p = \infty$ (`main.tex:467-470`): for $f_2(z) = i \log(1 - z)$ on
$\mathbb{D}$, $f_2$ is analytic on $\mathbb{D}$, $\mathrm{Re} f_2 \in h^\infty(\mathbb{D})$,
yet $f_2 \notin H^\infty(\mathbb{D})$. -/
theorem riesz_counterexample_top :
    let f₂ : ℂ → ℂ := fun z ↦ Complex.I * Complex.log (1 - z)
    DifferentiableOn ℂ f₂ (ball (0 : ℂ) 1) ∧
      MemHarmonicHardy ⊤ (fun z ↦ ((f₂ z).re : ℂ)) ∧
      ¬ MemAnalyticHardy ⊤ f₂ := by
  intro f₂
  have hslit : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ∈ Complex.slitPlane := by
    intro z hz
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hre_le : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm z)
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hf₂_diff : DifferentiableOn ℂ f₂ (ball (0 : ℂ) 1) := by
    intro z hz
    have hd : DifferentiableAt ℂ (fun ζ : ℂ ↦ 1 - ζ) z :=
      (differentiableAt_const 1).sub differentiableAt_id
    exact ((hd.clog (hslit z hz)).const_mul Complex.I).differentiableWithinAt
  have hharm_re : MemHarmonicHardy ⊤ (fun z ↦ ((f₂ z).re : ℂ)) := by
    rw [memHarmonicHardy_iff]
    have hharm : InnerProductSpace.HarmonicOnNhd (fun z ↦ ((f₂ z).re : ℂ)) (ball (0 : ℂ) 1) := by
      have han : AnalyticOnNhd ℂ ((2⁻¹ : ℂ) • f₂) (ball (0 : ℂ) 1) :=
        (hf₂_diff.const_smul (2⁻¹ : ℂ)).analyticOnNhd isOpen_ball
      have hsum := Complex.harmonicOnNhd_add_conj_of_analyticOnNhd han han
      intro z hz
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mp (hsum z hz)
      filter_upwards [isOpen_ball.mem_nhds hz] with w _
      dsimp only [Pi.smul_apply, smul_eq_mul]
      apply Complex.ext
      · simp; ring
      · simp
    refine ⟨le_top, hharm, ?_⟩
    rw [hardyENorm_top]
    refine lt_of_le_of_lt (b := ENNReal.ofReal Real.pi) (iSup_le fun ⟨z, hz⟩ ↦ ?_)
      ENNReal.ofReal_lt_top
    rw [← eNorm_eq_nnNorm, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [f₂]
    simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
      Complex.log_im, abs_neg]
    exact Complex.abs_arg_le_pi (1 - z)
  have hnot_Htop : ¬ MemAnalyticHardy ⊤ f₂ := by
    intro hmem
    have hfin := (memAnalyticHardy_iff.mp hmem).2.2
    set M : ℝ := (hardyENorm ⊤ f₂).toReal
    set δ : ℝ := min (1 / 2) (Real.exp (-(M + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
    have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set r : ℝ := 1 - δ
    have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by dsimp [r]; linarith)]
      dsimp [r]; linarith
    have hle_M : ‖f₂ (r : ℂ)‖ ≤ M := by
      dsimp [M]
      rw [← ENNReal.ofReal_le_iff_le_toReal hfin.ne, ofReal_norm, eNorm_eq_nnNorm, hardyENorm_top]
      exact le_iSup (fun ζ : ball (0 : ℂ) 1 ↦ (‖f₂ ζ.1‖₊ : ℝ≥0∞)) ⟨(r : ℂ), hr_ball⟩
    have h1r : (1 : ℂ) - (r : ℂ) = (δ : ℂ) := by
      dsimp [r]; push_cast; ring
    have hnorm_f₂ : ‖f₂ (r : ℂ)‖ = |Real.log δ| := by
      dsimp [f₂]
      rw [h1r, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_log hδ_pos.le,
        Complex.norm_real, Real.norm_eq_abs]
    have hlog_neg : Real.log δ ≤ -(M + 1) := by
      have h1 : Real.log δ ≤ Real.log (Real.exp (-(M + 1))) :=
        Real.log_le_log hδ_pos (min_le_right _ _)
      rwa [Real.log_exp] at h1
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    rw [hnorm_f₂, abs_of_neg (by linarith)] at hle_M
    linarith
  exact ⟨hf₂_diff, hharm_re, hnot_Htop⟩

end Papers.arxiv_2302_09623
