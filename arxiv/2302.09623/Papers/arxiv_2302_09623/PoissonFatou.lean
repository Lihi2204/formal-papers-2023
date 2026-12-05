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

public import Papers.arxiv_2302_09623.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Fatou's Radial Limit Theorem and the Poisson $L^p(\mathbb{T}) \to h^p(\mathbb{D})$ Isometry

This module establishes the measure-preserving identification between `UnitAddCircle` and
`Complex.unitCircleMeasure`, Fatou's radial limit theorem $P[\phi](r w) \to \phi(w)$ a.e. on
$\mathbb{T}$ (`main.tex:380`), and the exact Poisson $L^p(\mathbb{T}) \to h^p(\mathbb{D})$ norm
isometry $\|P[\phi]\|_p = \|\phi\|_{L^p}$ for all $1 \le p \le \infty$ (`main.tex:379, 381`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Papers.arxiv_2302_09623

local instance instProbUnitCirclePF :
    IsProbabilityMeasure Complex.unitCircleMeasure :=
  Complex.isProbabilityMeasure_unitCircleMeasure

/-! ### Measure-preserving closed embedding `UnitAddCircle → ℂ` -/

/-- Canonical parametrization `UnitAddCircle → ℂ` of the unit circle `sphere (0 : ℂ) 1`. -/
noncomputable def toUnitCircle (s : UnitAddCircle) : ℂ :=
  (AddCircle.toCircle s : ℂ)

theorem toUnitCircle_def (s : UnitAddCircle) :
    toUnitCircle s = (AddCircle.toCircle s : ℂ) := by
  rfl

theorem continuous_toUnitCircle : Continuous toUnitCircle :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

theorem injective_toUnitCircle : Function.Injective toUnitCircle :=
  Subtype.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)

theorem isClosedEmbedding_toUnitCircle : Topology.IsClosedEmbedding toUnitCircle :=
  continuous_toUnitCircle.isClosedEmbedding injective_toUnitCircle

theorem measurableEmbedding_toUnitCircle : MeasurableEmbedding toUnitCircle :=
  isClosedEmbedding_toUnitCircle.measurableEmbedding

theorem toUnitCircle_mem_sphere (s : UnitAddCircle) :
    toUnitCircle s ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, toUnitCircle_def, Circle.norm_coe]

@[simp]
theorem norm_toUnitCircle (s : UnitAddCircle) : ‖toUnitCircle s‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (toUnitCircle_mem_sphere s)

theorem toUnitCircle_mk (u : ℝ) :
    toUnitCircle (u : UnitAddCircle) = Complex.unitCircleParam (2 * Real.pi * u) := by
  rw [toUnitCircle_def, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    Complex.unitCircleParam_def]
  congr 1
  push_cast
  ring

private lemma map_mul_two_pi_restrict_Ioc :
    Measure.map (fun u : ℝ ↦ 2 * Real.pi * u) (volume.restrict (Ioc (0 : ℝ) 1)) =
      ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)) := by
  ext s hs
  rw [Measure.map_apply (measurable_const_mul _) hs, smul_apply, smul_eq_mul,
    Measure.restrict_apply hs, Measure.restrict_apply' measurableSet_Ioc]
  have hset : (fun u : ℝ ↦ 2 * Real.pi * u) ⁻¹' s ∩ Ioc (0 : ℝ) 1 =
      (fun u : ℝ ↦ 2 * Real.pi * u) ⁻¹' (s ∩ Ioc (0 : ℝ) (2 * Real.pi)) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ioc]
    refine ⟨fun ⟨hu, h0, h1⟩ ↦ ⟨hu, mul_pos Real.two_pi_pos h0, ?_⟩,
      fun ⟨hu, h0, h1⟩ ↦ ⟨hu, ?_, ?_⟩⟩
    · nlinarith [Real.two_pi_pos]
    · exact (mul_pos_iff_of_pos_left Real.two_pi_pos).mp h0
    · nlinarith [Real.two_pi_pos]
  rw [hset, Real.volume_preimage_mul_left Real.two_pi_pos.ne',
    abs_of_pos (inv_pos.mpr Real.two_pi_pos)]

/-- `toUnitCircle` pushes `volume` on `UnitAddCircle` onto `Complex.unitCircleMeasure`. -/
theorem measurePreserving_toUnitCircle :
    MeasurePreserving toUnitCircle (volume : Measure UnitAddCircle) Complex.unitCircleMeasure := by
  refine ⟨continuous_toUnitCircle.measurable, ?_⟩
  have hmk : Measure.map ((↑) : ℝ → UnitAddCircle) (volume.restrict (Ioc (0 : ℝ) 1)) =
      (volume : Measure UnitAddCircle) := by
    simpa using (AddCircle.measurePreserving_mk (1 : ℝ) 0).map_eq
  rw [← hmk, Measure.map_map continuous_toUnitCircle.measurable AddCircle.measurable_mk']
  have hcomp : toUnitCircle ∘ ((↑) : ℝ → UnitAddCircle) =
      Complex.unitCircleParam ∘ (fun u : ℝ ↦ 2 * Real.pi * u) := by
    ext u
    exact toUnitCircle_mk u
  rw [hcomp, ← Measure.map_map Complex.measurable_unitCircleParam (measurable_const_mul _),
    map_mul_two_pi_restrict_Ioc,
    Measure.map_smul, Complex.unitCircleMeasure_def]
  exact Complex.measurable_unitCircleParam.aemeasurable

theorem ae_unitCircleMeasure_iff_unitAddCircle {P : ℂ → Prop} :
    (∀ᵐ w ∂Complex.unitCircleMeasure, P w) ↔
      ∀ᵐ s : UnitAddCircle ∂volume, P (toUnitCircle s) := by
  rw [ae_iff, ae_iff, ← measurePreserving_toUnitCircle.map_eq,
    measurableEmbedding_toUnitCircle.map_apply]
  rfl

theorem integrable_unitCircleMeasure_iff_unitAddCircle {E : Type*} [NormedAddCommGroup E]
    {g : ℂ → E} :
    Integrable g Complex.unitCircleMeasure ↔
      Integrable (fun s : UnitAddCircle ↦ g (toUnitCircle s)) volume := by
  rw [← measurePreserving_toUnitCircle.map_eq, measurableEmbedding_toUnitCircle.integrable_map_iff]
  rfl

theorem integral_unitCircleMeasure_eq_unitAddCircle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℂ → E) :
    ∫ w, g w ∂Complex.unitCircleMeasure =
      ∫ s : UnitAddCircle, g (toUnitCircle s) ∂volume := by
  rw [← measurePreserving_toUnitCircle.map_eq, measurableEmbedding_toUnitCircle.integral_map]

theorem eLpNorm_unitCircleMeasure_eq_unitAddCircle {E : Type*} [NormedAddCommGroup E]
    (g : ℂ → E) (p : ℝ≥0∞) :
    eLpNorm g p Complex.unitCircleMeasure =
      eLpNorm (fun s : UnitAddCircle ↦ g (toUnitCircle s)) p volume := by
  rw [← measurePreserving_toUnitCircle.map_eq,
    measurableEmbedding_toUnitCircle.eLpNorm_map_measure (g := g) (p := p)
      (μ := (volume : Measure UnitAddCircle))]
  exact congrArg (fun h ↦ eLpNorm h p (volume : Measure UnitAddCircle)) (funext fun _ ↦ rfl)

theorem memLp_unitCircleMeasure_iff_unitAddCircle {E : Type*} [NormedAddCommGroup E]
    {g : ℂ → E} {p : ℝ≥0∞} :
    MemLp g p Complex.unitCircleMeasure ↔
      MemLp (fun s : UnitAddCircle ↦ g (toUnitCircle s)) p volume := by
  simp only [memLp_iff, eLpNorm_unitCircleMeasure_eq_unitAddCircle]

/-- Every radial slice of a function continuous on $\mathbb{D}$ belongs to $L^p(\mathbb{T})$. -/
theorem memLp_radial_slice_of_continuousOn {p : ℝ≥0∞} {f : ℂ → ℂ}
    (hf : ContinuousOn f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    MemLp (fun w : ℂ ↦ f ((r : ℂ) * w)) p Complex.unitCircleMeasure := by
  rw [memLp_unitCircleMeasure_iff_unitAddCircle]
  have hcont : Continuous (fun s : UnitAddCircle ↦ f ((r : ℂ) * toUnitCircle s)) :=
    hf.comp_continuous (continuous_const.mul continuous_toUnitCircle) fun s ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_toUnitCircle, mul_one, Complex.norm_of_nonneg hr0]
      exact hr1
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable M
    (Eventually.of_forall fun s ↦ hM s (mem_univ s))

/-! ### Dyadic Lebesgue-point Poisson estimate and Fatou's radial limit theorem -/

theorem mul_toUnitCircle_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : UnitAddCircle) :
    (r : ℂ) * toUnitCircle t ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, norm_toUnitCircle, mul_one, Complex.norm_of_nonneg hr0]
  exact hr1

theorem continuous_poissonKernel_toUnitCircle {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Continuous (fun s : UnitAddCircle ↦ poissonKernel 0 z (toUnitCircle s)) :=
  (TauCeti.continuousOn_poissonKernel (c := 0) (w := z) (s := sphere 0 1) fun h ↦
    (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous
    continuous_toUnitCircle toUnitCircle_mem_sphere

theorem poissonKernel_toUnitCircle_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) (s : UnitAddCircle) :
    0 ≤ poissonKernel 0 z (toUnitCircle s) :=
  TauCeti.poissonKernel_nonneg (by simpa [norm_toUnitCircle] using hz)

theorem integral_poissonKernel_toUnitCircle {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∫ s : UnitAddCircle, poissonKernel 0 z (toUnitCircle s) = 1 := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [hvol]
  have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (poissonKernel 0 z) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at h
  change ∫ s : UnitAddCircle, poissonKernel 0 z (AddCircle.toCircle s : ℂ)
    ∂AddCircle.haarAddCircle = 1
  rw [h]
  exact TauCeti.circleAverage_poissonKernel (by simpa using hz)

private lemma poissonKernel_toUnitCircle_le {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    (t s : UnitAddCircle) :
    poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) ≤
      2 * (1 - r) / ((1 - r) ^ 2 + dist s t ^ 2) := by
  set h : ℝ := 1 - r
  have hh_pos : 0 < h := sub_pos.mpr hr1
  have hr_pos : 0 < r := by linarith
  have hnum : ‖toUnitCircle s - 0‖ ^ 2 - ‖(r : ℂ) * toUnitCircle t - 0‖ ^ 2 = (1 + r) * h := by
    rw [sub_zero, sub_zero, norm_toUnitCircle, one_pow, norm_mul, norm_toUnitCircle, mul_one,
      Complex.norm_of_nonneg hr_pos.le]
    dsimp [h]
    ring
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (s - t)
  set v : ℝ := u - round u
  have hv_coe : (v : UnitAddCircle) = s - t := by
    rw [← hu]
    change ((u - (round u : ℝ) : ℝ) : UnitAddCircle) = (u : UnitAddCircle)
    rw [QuotientAddGroup.mk_sub, show ((round u : ℝ) : UnitAddCircle) = 0 by
      rw [show (round u : ℝ) = round u • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
        AddCircle.coe_period, smul_zero], sub_zero]
  have hv_abs : |v| = dist s t := by
    rw [dist_eq_norm, ← hu, AddCircle.norm_eq]
    simp [v]
  have hsin_ge : 2 * |v| ≤ |Real.sin (Real.pi * v)| := by
    have h1 := Real.mul_le_sin (x := Real.pi * |v|) (by positivity)
      (by nlinarith [Real.pi_pos, abs_sub_round u])
    rw [show 2 / Real.pi * (Real.pi * |v|) = 2 * |v| by field_simp [Real.pi_ne_zero]] at h1
    rcases le_or_gt 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0] at h1 ⊢
      exact h1.trans (le_abs_self _)
    · rw [abs_of_neg hv0] at h1 ⊢
      rw [show Real.pi * -v = -(Real.pi * v) by ring, Real.sin_neg] at h1
      linarith [neg_le_abs (Real.sin (Real.pi * v))]
  have hden_eq : ‖toUnitCircle s - 0 - ((r : ℂ) * toUnitCircle t - 0)‖ ^ 2 =
      h ^ 2 + 4 * r * Real.sin (Real.pi * v) ^ 2 := by
    rw [sub_zero, sub_zero, show toUnitCircle s - (r : ℂ) * toUnitCircle t =
        toUnitCircle t * (toUnitCircle (s - t) - (r : ℂ)) by
      rw [toUnitCircle_def, toUnitCircle_def, toUnitCircle_def, mul_sub, ← Circle.coe_mul,
        ← AddCircle.toCircle_add, add_sub_cancel, mul_comm (AddCircle.toCircle t : ℂ)],
      norm_mul, norm_toUnitCircle, one_mul, ← hv_coe, toUnitCircle_def,
      AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have h2 := Real.cos_two_mul' (Real.pi * v)
    rw [show 2 * (Real.pi * v) = 2 * Real.pi * v by ring] at h2
    dsimp [h]
    nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * v),
      Real.cos_sq_add_sin_sq (Real.pi * v), h2]
  have hsq : 4 * dist s t ^ 2 ≤ Real.sin (Real.pi * v) ^ 2 := by
    rw [← hv_abs, ← sq_abs (Real.sin (Real.pi * v))]
    nlinarith [hsin_ge, abs_nonneg v]
  rw [poissonKernel_def, hnum, hden_eq]
  exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by nlinarith)

private lemma setIntegral_closedBall_dyadic {φ : UnitAddCircle → ℝ}
    (hφ : Integrable φ volume) (t : UnitAddCircle) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    ∫ s in closedBall t ((2 : ℝ) ^ (N + 1) * h), φ s =
      (∫ s in closedBall t h, φ s) +
        ∑ k ∈ Finset.range (N + 1),
          ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), φ s := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, pow_zero, one_mul, pow_one, ← setIntegral_union
      disjoint_sdiff_self_right (measurableSet_closedBall.diff measurableSet_closedBall)
      hφ.integrableOn hφ.integrableOn,
      union_sdiff_cancel (closedBall_subset_closedBall (by linarith))]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← setIntegral_union disjoint_sdiff_self_right
      (measurableSet_closedBall.diff measurableSet_closedBall) hφ.integrableOn hφ.integrableOn,
      union_sdiff_cancel (closedBall_subset_closedBall (by
        rw [pow_succ (2 : ℝ) (n + 1)]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 1)]))]

private lemma tendsto_poissonKernel_norm_sub_zero_of_lebesgue {E : Type*} [NormedAddCommGroup E]
    {g : UnitAddCircle → E} (hg : Integrable g volume) {t : UnitAddCircle}
    (hleb : Tendsto (fun δ : ℝ ↦ ⨍ s in closedBall t δ, ‖g s - g t‖ ∂volume) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ ∫ s : UnitAddCircle,
      poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) * ‖g s - g t‖)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  let φ : UnitAddCircle → ℝ := fun s ↦ ‖g s - g t‖
  have hφ_int : Integrable φ volume := (hg.sub (integrable_const (g t))).norm
  have hφ_nn : ∀ s, 0 ≤ φ s := fun _ ↦ norm_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε₀ hε₀
  set ε : ℝ := ε₀ / 22
  have hε : 0 < ε := by positivity
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.mem_nhdsWithin_iff.mp (hleb.eventually (gt_mem_nhds hε))
  set η : ℝ := min (1 / 4) (η₀ / 3)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hball_le : ∀ {δ : ℝ}, 0 < δ → δ ≤ 2 * η → ∫ s in closedBall t δ, φ s ≤ 2 * δ * ε := by
    intro δ hδ_pos hδ_le
    have havg : ⨍ s in closedBall t δ, φ s ∂volume < ε := hη₀ ⟨by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hδ_pos]
      linarith [min_le_right (1 / 4 : ℝ) (η₀ / 3)], hδ_pos⟩
    rw [setAverage_eq, smul_eq_mul, Measure.real, AddCircle.volume_closedBall,
      min_eq_right (by linarith [min_le_left (1 / 4 : ℝ) (η₀ / 3)] : 2 * δ ≤ 1),
      ENNReal.toReal_ofReal (by positivity), inv_mul_lt_iff₀ (by positivity)] at havg
    linarith
  set Iφ : ℝ := ∫ s, φ s
  have hIφ_nn : 0 ≤ Iφ := integral_nonneg hφ_nn
  set h_max : ℝ := min (1 / 2) (min η (ε * η ^ 2 / (2 * (Iφ + 1))))
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self 1
    (lt_min (by norm_num) (lt_min hη_pos (by positivity)) : 0 < h_max))] with r ⟨hr_lo, hr_hi⟩
  set h : ℝ := 1 - r
  have hh_pos : 0 < h := sub_pos.mpr hr_hi
  have hh_lt : h < h_max := by dsimp [h]; linarith
  have hr_half : 1 / 2 ≤ r := by linarith [hh_lt.trans_le (min_le_left _ _)]
  have hh_lt_η : h < η := hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_tail : 2 * h / η ^ 2 * Iφ ≤ ε := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Iφ + 1))).mp
      (hh_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact (mul_le_mul_of_nonneg_left (show Iφ ≤ Iφ + 1 by linarith) (by positivity)).trans
      (by rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hη_pos 2)]; linarith)
  let w : ℂ := (r : ℂ) * toUnitCircle t
  have hw_ball : w ∈ ball (0 : ℂ) 1 := mul_toUnitCircle_mem_ball (by linarith) hr_hi t
  let K : UnitAddCircle → ℝ := fun s ↦ poissonKernel 0 w (toUnitCircle s)
  have hK_nn : ∀ s, 0 ≤ K s := poissonKernel_toUnitCircle_nonneg (mem_ball_zero_iff.mp hw_ball).le
  have hK_le : ∀ s, K s ≤ 2 * h / (h ^ 2 + dist s t ^ 2) :=
    poissonKernel_toUnitCircle_le hr_half hr_hi t
  have hKφ_int : Integrable (fun s ↦ K s * φ s) volume := by
    have hK_cont := continuous_poissonKernel_toUnitCircle hw_ball
    obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
    exact (hφ_int.const_mul MK).mono'
      (hK_cont.aestronglyMeasurable.mul hφ_int.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hK_nn s) (hφ_nn s))]
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hMK s (mem_univ s))) (hφ_nn s))
  have hpart_le : ∀ (S : Set UnitAddCircle) (c : ℝ), MeasurableSet S → (∀ s ∈ S, K s ≤ c) →
      ∫ s in S, K s * φ s ≤ c * ∫ s in S, φ s := fun S c hS hKc ↦ by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hKφ_int.integrableOn (hφ_int.const_mul _).integrableOn hS
      fun s hs ↦ mul_le_mul_of_nonneg_right (hKc s hs) (hφ_nn s)
  have hex_nat : ∃ n : ℕ, η ≤ (2 : ℝ) ^ n * h := by
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 2)).eventually (eventually_ge_atTop (η / h))).exists
    exact ⟨n, (div_le_iff₀ hh_pos).mp hn⟩
  classical
  let m : ℕ := Nat.find hex_nat
  have hm_ge : η ≤ (2 : ℝ) ^ m * h := Nat.find_spec hex_nat
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) fun hm0 ↦ by
    rw [hm0, pow_zero, one_mul] at hm_ge; linarith
  have hm_ge' : η ≤ (2 : ℝ) ^ (N + 1) * h := by simpa [hN] using hm_ge
  have hN1_le : (2 : ℝ) ^ (N + 1) * h ≤ 2 * η := by
    have := not_le.mp (Nat.find_min hex_nat (show N < m by rw [hN]; exact Nat.lt_succ_self N))
    rw [pow_succ']; linarith
  have hB0 : ∫ s in closedBall t h, K s * φ s ≤ 4 * ε :=
    (hpart_le _ (2 / h) measurableSet_closedBall fun s _ ↦ (hK_le s).trans (by
      rw [div_le_div_iff₀ (by positivity) hh_pos]; nlinarith [sq_nonneg (dist s t)])).trans <|
      (mul_le_mul_of_nonneg_left (hball_le hh_pos (by linarith)) (by positivity)).trans_eq
        (by field_simp [hh_pos.ne']; ring)
  have hAk : ∀ k ∈ Finset.range (N + 1),
      ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), K s * φ s ≤
        8 * (1 / 2 : ℝ) ^ k * ε := fun k hk ↦ by
    have hp : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num)
      (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have h1 := hpart_le (closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h))
      (2 * h / ((2 : ℝ) ^ k * h) ^ 2) (measurableSet_closedBall.diff measurableSet_closedBall)
      fun s hs ↦ (hK_le s).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        have hgt : (2 : ℝ) ^ k * h < dist s t := not_le.mp (by simpa using hs.2)
        have : (0 : ℝ) < (2 : ℝ) ^ k * h := by positivity
        nlinarith [sq_nonneg h]))
    have h2 : ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), φ s ≤
        2 * ((2 : ℝ) ^ (k + 1) * h) * ε :=
      (setIntegral_mono_set hφ_int.integrableOn (Eventually.of_forall hφ_nn)
        (Eventually.of_forall sdiff_subset)).trans (hball_le (by positivity) (by nlinarith))
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
    rw [pow_succ', mul_pow, one_div, inv_pow]
    field_simp [hh_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']; ring
  have hsum_le : ∑ k ∈ Finset.range (N + 1),
      ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), K s * φ s ≤
      16 * ε := by
    refine (Finset.sum_le_sum hAk).trans ?_
    rw [show ∑ k ∈ Finset.range (N + 1), 8 * (1 / 2 : ℝ) ^ k * ε =
      (8 * ε) * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hgeom : ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num), show ((1 / 2 : ℝ) ^ (N + 1) - 1) / (1 / 2 - 1) =
        2 * (1 - (1 / 2 : ℝ) ^ (N + 1)) by ring]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (N + 1)]
    nlinarith
  have hTail : ∫ s in (closedBall t ((2 : ℝ) ^ (N + 1) * h))ᶜ, K s * φ s ≤ ε :=
    (hpart_le _ (2 * h / η ^ 2) measurableSet_closedBall.compl fun s hs ↦
      (hK_le s).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        have hgt : η < dist s t := hm_ge'.trans_lt (not_le.mp (by simpa using hs))
        nlinarith [sq_nonneg h]))).trans <|
      (mul_le_mul_of_nonneg_left (setIntegral_le_integral hφ_int (Eventually.of_forall hφ_nn))
        (by positivity)).trans hh_tail
  have htot_nn : 0 ≤ ∫ s, K s * φ s := integral_nonneg fun s ↦ mul_nonneg (hK_nn s) (hφ_nn s)
  rw [dist_zero_right, Real.norm_of_nonneg htot_nn,
    ← integral_add_compl measurableSet_closedBall hKφ_int,
    setIntegral_closedBall_dyadic hKφ_int t hh_pos.le N]
  dsimp [ε] at hB0 hsum_le hTail
  linarith

/-- Almost-everywhere Lebesgue-point radial concentration of the Poisson kernel on
`UnitAddCircle`. -/
theorem ae_tendsto_poissonKernel_norm_sub_zero {E : Type*} [NormedAddCommGroup E]
    {g : UnitAddCircle → E} (hg : Integrable g volume) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      Tendsto (fun r : ℝ ↦ ∫ s : UnitAddCircle,
        poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) * ‖g s - g t‖)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    (μ := (volume : Measure UnitAddCircle)) hg.locallyIntegrable 1] with t ht
  exact tendsto_poissonKernel_norm_sub_zero_of_lebesgue hg
    (ht (fun _ : ℝ ↦ t) id tendsto_id (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦
      mem_closedBall_self (by simp only [id_eq, one_mul]; exact le_of_lt hδ)))

/-- **Fatou's Radial Limit Theorem** for the Poisson integral (`main.tex:380`): if
$\phi \in L^1(\mathbb{T})$, then $\lim_{r \to 1^-} P[\phi](r w) = \phi(w)$ for almost every
$w \in \mathbb{T}$ with respect to `Complex.unitCircleMeasure`. -/
theorem ae_tendsto_complexPoissonIntegral_radial {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) :
    ∀ᵐ w ∂Complex.unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ Complex.complexPoissonIntegral φ ((r : ℂ) * w))
        (𝓝[<] (1 : ℝ)) (𝓝 (φ w)) := by
  rw [ae_unitCircleMeasure_iff_unitAddCircle]
  have hg : Integrable (fun s : UnitAddCircle ↦ φ (toUnitCircle s)) volume :=
    integrable_unitCircleMeasure_iff_unitAddCircle.mp hφ
  filter_upwards [ae_tendsto_poissonKernel_norm_sub_zero hg] with t ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hz : (r : ℂ) * toUnitCircle t ∈ ball (0 : ℂ) 1 :=
    mul_toUnitCircle_mem_ball hr0.le hr1 t
  have hK_cont := continuous_poissonKernel_toUnitCircle hz
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  have hint_g : Integrable
      (fun s : UnitAddCircle ↦
        (poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) : ℂ) *
          φ (toUnitCircle s)) volume := by
    refine (hg.norm.const_mul MK).mono'
      ((Complex.continuous_ofReal.comp hK_cont).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _)
  have hint_c : Integrable
      (fun s : UnitAddCircle ↦
        (poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) : ℂ) *
          φ (toUnitCircle t)) volume :=
    ((Complex.continuous_ofReal.comp hK_cont).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hconst_eq : φ (toUnitCircle t) =
      ∫ s : UnitAddCircle,
        (poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) : ℂ) *
          φ (toUnitCircle t) := by
    have hK_int : Integrable
        (fun s : UnitAddCircle ↦ poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s))
        volume :=
      hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hofR : (∫ s : UnitAddCircle,
        (poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) : ℂ)) =
        Complex.ofReal (∫ s : UnitAddCircle,
          poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s)) :=
      Complex.ofRealCLM.integral_comp_comm hK_int
    rw [integral_mul_const, hofR, integral_poissonKernel_toUnitCircle hz,
      Complex.ofReal_one, one_mul]
  have hP_eq : Complex.complexPoissonIntegral φ ((r : ℂ) * toUnitCircle t) =
      ∫ s : UnitAddCircle,
        (poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) : ℂ) *
          φ (toUnitCircle s) := by
    rw [complexPoissonIntegral_eq_integral_unitCircleMeasure hφ hz,
      integral_unitCircleMeasure_eq_unitAddCircle]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)]
  have hdiff_eq : Complex.complexPoissonIntegral φ ((r : ℂ) * toUnitCircle t) -
      φ (toUnitCircle t) =
      (∫ s : UnitAddCircle,
        (poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) : ℂ) *
          φ (toUnitCircle s)) -
      ∫ s : UnitAddCircle,
        (poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) : ℂ) *
          φ (toUnitCircle t) := by
    rw [hP_eq, ← hconst_eq]
  rw [hdiff_eq, ← integral_sub hint_g hint_c]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  have hnn := poissonKernel_toUnitCircle_nonneg (mem_ball_zero_iff.mp hz).le s
  rw [← mul_sub, norm_mul, Complex.norm_of_nonneg hnn]

/-! ### Poisson $L^p(\mathbb{T}) \to h^p(\mathbb{D})$ isometry (`main.tex:379, 381`) -/

private lemma unitPoissonKernel_conj (ζ : ℂ) :
    unitPoissonKernel (conj ζ) = unitPoissonKernel ζ := by
  rw [unitPoissonKernel_def, unitPoissonKernel_def, RCLike.norm_conj,
    show (1 : ℂ) - conj ζ = conj (1 - ζ) by simp, RCLike.norm_conj]

private lemma poissonKernel_toUnitCircle_symm (r : ℝ) (t s : UnitAddCircle) :
    poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) =
      poissonKernel 0 ((r : ℂ) * toUnitCircle s) (toUnitCircle t) := by
  rw [← unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s),
    ← unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere t),
    ← unitPoissonKernel_conj ((r : ℂ) * toUnitCircle t * conj (toUnitCircle s))]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

private lemma rpow_integral_poissonKernel_le {q : ℝ} (hq : 1 ≤ q) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) {h : UnitAddCircle → ℝ} (hh_nn : ∀ s, 0 ≤ h s)
    (hh_q : Integrable (fun s ↦ h s ^ q) volume) (t : UnitAddCircle) :
    (∫ s : UnitAddCircle,
        poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) * h s) ^ q ≤
      ∫ s : UnitAddCircle,
        poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) * (h s ^ q) := by
  have hz : (r : ℂ) * toUnitCircle t ∈ ball (0 : ℂ) 1 := mul_toUnitCircle_mem_ball hr0 hr1 t
  let K : UnitAddCircle → ℝ := fun s ↦ poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s)
  have hK_cont : Continuous K := continuous_poissonKernel_toUnitCircle hz
  have hK_nn : ∀ s, 0 ≤ K s := poissonKernel_toUnitCircle_nonneg (mem_ball_zero_iff.mp hz).le
  have hK_int_one : ∫ s, K s = 1 := integral_poissonKernel_toUnitCircle hz
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  have hh_int : Integrable h volume := by
    refine ((hh_q.add (integrable_const 1))).mono' ?_ (Eventually.of_forall fun s ↦ ?_)
    · have hmeas : AEStronglyMeasurable (fun s ↦ (h s ^ q) ^ (1 / q)) volume :=
        ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / q)).comp_aestronglyMeasurable
          hh_q.aestronglyMeasurable)
      refine hmeas.congr (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [← Real.rpow_mul (hh_nn s), mul_one_div_cancel (zero_lt_one.trans_le hq).ne',
        Real.rpow_one]
    · change ‖h s‖ ≤ h s ^ q + 1
      rw [Real.norm_of_nonneg (hh_nn s)]
      rcases le_or_gt (h s) 1 with hle | hgt
      · have : 0 ≤ h s ^ q := Real.rpow_nonneg (hh_nn s) q
        linarith
      · have hle : h s ≤ h s ^ q := by
          simpa using Real.rpow_le_rpow_of_exponent_le hgt.le hq
        linarith
  have hint_Kh : Integrable (fun s ↦ K s * h s) volume := by
    refine (hh_int.const_mul MK).mono'
      (hK_cont.aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hK_nn s) (hh_nn s))]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hMK s (mem_univ s))) (hh_nn s)
  have hint_Khq : Integrable (fun s ↦ K s * (h s ^ q)) volume := by
    refine (hh_q.const_mul MK).mono' (hK_cont.aestronglyMeasurable.mul hh_q.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hK_nn s) (Real.rpow_nonneg (hh_nn s) q))]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hMK s (mem_univ s)))
      (Real.rpow_nonneg (hh_nn s) q)
  set A : ℝ := ∫ s, K s * h s
  have hA_nn : 0 ≤ A := integral_nonneg fun s ↦ mul_nonneg (hK_nn s) (hh_nn s)
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · rw [← hA0, Real.zero_rpow (zero_lt_one.trans_le hq).ne']
    exact integral_nonneg fun s ↦ mul_nonneg (hK_nn s) (Real.rpow_nonneg (hh_nn s) q)
  · rcases eq_or_lt_of_le hq with rfl | hq_gt
    · simp [A, K]
    · have hq_pos : 0 < q := zero_lt_one.trans hq_gt
      have hyoung : ∀ s, K s * (h s / A) ≤
          (1 / q) * (K s * (h s ^ q / A ^ q)) + (1 - 1 / q) * K s := fun s ↦ by
        have hu_nn : 0 ≤ (h s / A) ^ q := Real.rpow_nonneg (div_nonneg (hh_nn s) hA_pos.le) q
        have hw1 : 0 ≤ 1 / q := by positivity
        have hw2 : 0 ≤ 1 - 1 / q := sub_nonneg.mpr (div_le_one_of_le₀ hq hq_pos.le)
        have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hu_nn zero_le_one
          (by ring)
        rw [← Real.rpow_mul (div_nonneg (hh_nn s) hA_pos.le), mul_one_div_cancel hq_pos.ne',
          Real.rpow_one, Real.one_rpow, mul_one, mul_one,
          Real.div_rpow (hh_nn s) hA_pos.le] at hgm
        have hm := mul_le_mul_of_nonneg_left hgm (hK_nn s)
        linarith
      have hint_L : Integrable (fun s ↦ K s * (h s / A)) volume := by
        simpa [mul_div_assoc] using hint_Kh.div_const A
      have hint_R1 : Integrable (fun s ↦ (1 / q) * (K s * (h s ^ q / A ^ q))) volume := by
        simpa [mul_div_assoc] using (hint_Khq.div_const (A ^ q)).const_mul (1 / q)
      have hint_R2 : Integrable (fun s ↦ (1 - 1 / q) * K s) volume :=
        (hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
      have hint_le : ∫ s, K s * (h s / A) ≤
          ∫ s, ((1 / q) * (K s * (h s ^ q / A ^ q)) + (1 - 1 / q) * K s) :=
        integral_mono hint_L (hint_R1.add hint_R2) hyoung
      have hL_val : ∫ s, K s * (h s / A) = 1 := by
        have hfn : (fun s ↦ K s * (h s / A)) = fun s ↦ (K s * h s) / A :=
          funext fun s ↦ (mul_div_assoc _ _ _).symm
        rw [hfn, integral_div, div_self hA_pos.ne']
      have hR_val : ∫ s, ((1 / q) * (K s * (h s ^ q / A ^ q)) + (1 - 1 / q) * K s) =
          (1 / q) * ((∫ s, K s * (h s ^ q)) / A ^ q) + (1 - 1 / q) := by
        rw [integral_add hint_R1 hint_R2, integral_const_mul, integral_const_mul, hK_int_one,
          mul_one]
        congr 2
        have hfn : (fun s ↦ K s * (h s ^ q / A ^ q)) = fun s ↦ (K s * (h s ^ q)) / A ^ q :=
          funext fun s ↦ (mul_div_assoc _ _ _).symm
        rw [hfn]
        exact integral_div (A ^ q) _
      rw [hL_val, hR_val] at hint_le
      have h1 : 1 / q ≤ (1 / q) * ((∫ s, K s * (h s ^ q)) / A ^ q) := by linarith
      have h2 : 1 ≤ (∫ s, K s * (h s ^ q)) / A ^ q :=
        le_of_mul_le_mul_left (by simpa using h1) (by positivity : (0 : ℝ) < 1 / q)
      exact (one_le_div (Real.rpow_pos_of_pos hA_pos q)).mp h2

/-- Radial slice $L^p$ contractivity of the Poisson integral for every $p \in [1, \infty]$ and
$r \in [0, 1)$. -/
theorem eLpNorm_radial_complexPoissonIntegral_le {p : ℝ≥0∞} (hp : 1 ≤ p) {φ : ℂ → ℂ}
    (hφ : MemLp φ p Complex.unitCircleMeasure) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    eLpNorm (fun w : ℂ ↦ Complex.complexPoissonIntegral φ ((r : ℂ) * w))
        p Complex.unitCircleMeasure ≤
      eLpNorm φ p Complex.unitCircleMeasure := by
  have hφ_int : Integrable φ Complex.unitCircleMeasure := hφ.integrable hp
  by_cases htop : p = ⊤
  · subst htop
    have haesm : AEStronglyMeasurable
        (fun w : ℂ ↦ Complex.complexPoissonIntegral φ ((r : ℂ) * w))
        Complex.unitCircleMeasure :=
      (memLp_radial_slice_of_continuousOn (p := ⊤)
        (harmonicOnNhd_complexPoissonIntegral_of_integrable hφ_int).continuousOn
        hr0 hr1).aestronglyMeasurable
    rw [eLpNorm_exponent_top haesm]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hae_le : ∀ᵐ w ∂Complex.unitCircleMeasure,
        ‖φ w‖ ≤ (eLpNorm φ ⊤ Complex.unitCircleMeasure).toReal := by
      filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := Complex.unitCircleMeasure)] with w hw
      rw [← eLpNorm_exponent_top hφ.aestronglyMeasurable] at hw
      rw [← ENNReal.ofReal_le_iff_le_toReal hφ.eLpNorm_ne_top, ofReal_norm]
      exact hw
    filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
    rw [Complex.unitCircleSet_def] at hw
    have hz : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw, mul_one,
        Complex.norm_of_nonneg hr0]
      exact hr1
    rw [← ENNReal.ofReal_toReal hφ.eLpNorm_ne_top, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [complexPoissonIntegral_eq_integral_unitCircleMeasure hφ_int hz]
    have hK_nn : ∀ᵐ ζ ∂Complex.unitCircleMeasure,
        0 ≤ unitPoissonKernel ((r : ℂ) * w * conj ζ) := by
      filter_upwards [Complex.ae_mem_unitCircleSet] with ζ hζ
      rw [Complex.unitCircleSet_def] at hζ
      rw [unitPoissonKernel_mul_conj hζ]
      exact TauCeti.poissonKernel_nonneg (by
        rw [sub_zero, sub_zero, mem_sphere_zero_iff_norm.mp hζ]
        exact (mem_ball_zero_iff.mp hz).le)
    have hK_int : Integrable (fun ζ : ℂ ↦ unitPoissonKernel ((r : ℂ) * w * conj ζ))
        Complex.unitCircleMeasure := by
      have hc := continuous_poissonKernel_toUnitCircle hz
      rw [integrable_unitCircleMeasure_iff_unitAddCircle]
      refine (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
        (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      exact (unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)).symm
    have hK_one : ∫ ζ, unitPoissonKernel ((r : ℂ) * w * conj ζ) ∂Complex.unitCircleMeasure = 1 := by
      rw [integral_unitCircleMeasure_eq_unitAddCircle]
      simp_rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere _)]
      exact integral_poissonKernel_toUnitCircle hz
    have hint_prod : Integrable
        (fun ζ : ℂ ↦ (unitPoissonKernel ((r : ℂ) * w * conj ζ) : ℂ) * φ ζ)
        Complex.unitCircleMeasure := by
      rw [integrable_unitCircleMeasure_iff_unitAddCircle]
      have hc := continuous_poissonKernel_toUnitCircle hz
      obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      have hg := integrable_unitCircleMeasure_iff_unitAddCircle.mp hφ_int
      refine (hg.norm.const_mul MK).mono'
        (((Complex.continuous_ofReal.comp hc).congr fun s ↦ by
            change (poissonKernel 0 ((r : ℂ) * w) (toUnitCircle s) : ℂ) =
              (unitPoissonKernel ((r : ℂ) * w * conj (toUnitCircle s)) : ℂ)
            rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)]).aestronglyMeasurable.mul
          hg.aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ ?_)
      rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s), norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _)
    calc
      ‖∫ ζ, (unitPoissonKernel ((r : ℂ) * w * conj ζ) : ℂ) * φ ζ ∂Complex.unitCircleMeasure‖
          ≤ ∫ ζ, ‖(unitPoissonKernel ((r : ℂ) * w * conj ζ) : ℂ) * φ ζ‖
              ∂Complex.unitCircleMeasure := norm_integral_le_integral_norm _
      _ ≤ ∫ ζ, unitPoissonKernel ((r : ℂ) * w * conj ζ) *
            (eLpNorm φ ⊤ Complex.unitCircleMeasure).toReal ∂Complex.unitCircleMeasure := by
          refine integral_mono_ae hint_prod.norm (hK_int.mul_const _) ?_
          filter_upwards [hK_nn, hae_le] with ζ hnn hle
          rw [norm_mul, Complex.norm_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left hle hnn
      _ = (eLpNorm φ ⊤ Complex.unitCircleMeasure).toReal := by
          rw [integral_mul_const, hK_one, one_mul]
  · set q : ℝ := p.toReal
    have hq1 : 1 ≤ q := by simpa using ENNReal.toReal_mono htop hp
    have hq0 : 0 < q := zero_lt_one.trans_le hq1
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    rw [eLpNorm_unitCircleMeasure_eq_unitAddCircle, eLpNorm_unitCircleMeasure_eq_unitAddCircle]
    let g : UnitAddCircle → ℂ := fun s ↦ φ (toUnitCircle s)
    have hg_mem : MemLp g p volume := memLp_unitCircleMeasure_iff_unitAddCircle.mp hφ
    have hg_q : Integrable (fun s ↦ ‖g s‖ ^ q) volume := hg_mem.integrable_norm_rpow hp0 htop
    have hcont_rad : Continuous
        (fun t : UnitAddCircle ↦ Complex.complexPoissonIntegral φ ((r : ℂ) * toUnitCircle t)) :=
      (harmonicOnNhd_complexPoissonIntegral_of_integrable hφ_int).continuousOn.comp_continuous
        (continuous_const.mul continuous_toUnitCircle) (mul_toUnitCircle_mem_ball hr0 hr1)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 htop hcont_rad.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 htop hg_mem.aestronglyMeasurable]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have hlin1 : (∫⁻ t : UnitAddCircle,
        ‖Complex.complexPoissonIntegral φ ((r : ℂ) * toUnitCircle t)‖ₑ ^ q ∂volume) =
        ENNReal.ofReal (∫ t : UnitAddCircle,
          ‖Complex.complexPoissonIntegral φ ((r : ℂ) * toUnitCircle t)‖ ^ q ∂volume) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        ((hcont_rad.norm.rpow_const fun _ ↦ Or.inr hq0.le).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
      exact lintegral_congr fun t ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    have hlin2 : (∫⁻ s : UnitAddCircle, ‖g s‖ₑ ^ q ∂volume) =
        ENNReal.ofReal (∫ s : UnitAddCircle, ‖g s‖ ^ q ∂volume) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_q
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
      exact lintegral_congr fun s ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    rw [hlin1, hlin2]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpt : ∀ t : UnitAddCircle,
        ‖Complex.complexPoissonIntegral φ ((r : ℂ) * toUnitCircle t)‖ ^ q ≤
          ∫ s : UnitAddCircle,
            poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) * (‖g s‖ ^ q) := by
      intro t
      have hz := mul_toUnitCircle_mem_ball hr0 hr1 t
      have hP_eq : Complex.complexPoissonIntegral φ ((r : ℂ) * toUnitCircle t) =
          ∫ s : UnitAddCircle,
            (poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) : ℂ) * g s := by
        rw [complexPoissonIntegral_eq_integral_unitCircleMeasure hφ_int hz,
          integral_unitCircleMeasure_eq_unitAddCircle]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only [g]
        rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)]
      have hnorm_le : ‖Complex.complexPoissonIntegral φ ((r : ℂ) * toUnitCircle t)‖ ≤
          ∫ s : UnitAddCircle,
            poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) * ‖g s‖ := by
        rw [hP_eq]
        refine (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (Eventually.of_forall fun s ↦ ?_))
        dsimp only
        rw [norm_mul, Complex.norm_of_nonneg
          (poissonKernel_toUnitCircle_nonneg (mem_ball_zero_iff.mp hz).le s)]
      exact (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hq0.le).trans
        (rpow_integral_poissonKernel_le hq1 hr0 hr1 (fun _ ↦ norm_nonneg _) hg_q t)
    have hK_prod_cont : Continuous (fun p_ts : UnitAddCircle × UnitAddCircle ↦
        poissonKernel 0 ((r : ℂ) * toUnitCircle p_ts.1) (toUnitCircle p_ts.2)) := by
      have hnot : ∀ p_ts : UnitAddCircle × UnitAddCircle,
          (r : ℂ) * toUnitCircle p_ts.1 ∉ sphere (0 : ℂ) 1 := fun p_ts hs ↦
        (mem_ball_zero_iff.mp (mul_toUnitCircle_mem_ball hr0 hr1 p_ts.1)).ne
          (mem_sphere_zero_iff_norm.mp hs)
      rw [continuous_iff_continuousAt]
      intro p₀
      have hsub : ∀ p_ts : UnitAddCircle × UnitAddCircle,
          poissonKernel 0 ((r : ℂ) * toUnitCircle p_ts.1) (toUnitCircle p_ts.2) =
            (1 - ‖(r : ℂ) * toUnitCircle p_ts.1‖ ^ 2) /
              ‖toUnitCircle p_ts.2 - (r : ℂ) * toUnitCircle p_ts.1‖ ^ 2 := fun p_ts ↦ by
        simp [poissonKernel_def]
      rw [funext hsub]
      refine ContinuousAt.div ?_ ?_ ?_
      · exact (continuous_const.sub
          ((continuous_const.mul (continuous_toUnitCircle.comp continuous_fst)).norm.pow 2))
          |>.continuousAt
      · exact ((continuous_toUnitCircle.comp continuous_snd).sub
          (continuous_const.mul (continuous_toUnitCircle.comp continuous_fst))).norm.pow 2
          |>.continuousAt
      · refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ hnot p₀ ?_))
        rw [← heq]
        exact toUnitCircle_mem_sphere p₀.2
    obtain ⟨MK₂, hMK₂⟩ := isCompact_univ.exists_bound_of_continuousOn hK_prod_cont.continuousOn
    have hprod_int : Integrable (fun p_ts : UnitAddCircle × UnitAddCircle ↦
        poissonKernel 0 ((r : ℂ) * toUnitCircle p_ts.1) (toUnitCircle p_ts.2) *
          (‖g p_ts.2‖ ^ q)) (volume.prod volume) := by
      have hbase : Integrable (fun p_ts : UnitAddCircle × UnitAddCircle ↦
          MK₂ * (‖g p_ts.2‖ ^ q)) (volume.prod volume) := by
        simpa [mul_comm MK₂] using
          (integrable_const MK₂ (μ := (volume : Measure UnitAddCircle))).mul_prod hg_q
      have hmeas_snd : AEStronglyMeasurable (fun p_ts : UnitAddCircle × UnitAddCircle ↦
          ‖g p_ts.2‖ ^ q) (volume.prod volume) := by
        have h1 := (integrable_const (1 : ℝ) (μ := (volume : Measure UnitAddCircle))).mul_prod hg_q
        simpa [one_mul] using h1.aestronglyMeasurable
      refine hbase.mono' (hK_prod_cont.aestronglyMeasurable.mul hmeas_snd)
        (Eventually.of_forall fun p_ts ↦ ?_)
      have hnn1 := poissonKernel_toUnitCircle_nonneg
        (mem_ball_zero_iff.mp (mul_toUnitCircle_mem_ball hr0 hr1 p_ts.1)).le p_ts.2
      have hnn2 := Real.rpow_nonneg (norm_nonneg (g p_ts.2)) q
      rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hMK₂ p_ts (mem_univ _))) hnn2
    calc
      ∫ t : UnitAddCircle,
          ‖Complex.complexPoissonIntegral φ ((r : ℂ) * toUnitCircle t)‖ ^ q ∂volume
          ≤ ∫ t : UnitAddCircle, (∫ s : UnitAddCircle,
              poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) * (‖g s‖ ^ q)) :=
            integral_mono
              ((hcont_rad.norm.rpow_const fun _ ↦ Or.inr hq0.le).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              hprod_int.integral_prod_left hpt
      _ = ∫ s : UnitAddCircle, (∫ t : UnitAddCircle,
            poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) * (‖g s‖ ^ q)) := by
          rw [← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
      _ = ∫ s : UnitAddCircle, ‖g s‖ ^ q ∂volume := by
          refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          dsimp only
          simp_rw [poissonKernel_toUnitCircle_symm r _ s]
          rw [integral_mul_const, integral_poissonKernel_toUnitCircle
            (mul_toUnitCircle_mem_ball hr0 hr1 s), one_mul]

/-- Exact Poisson $L^p$ isometry in `ℝ≥0∞` (`main.tex:379, 381`): for every $p \in [1, \infty]$ and
$\phi \in L^p(\mathbb{T})$, `hardyENorm p (Complex.complexPoissonIntegral φ)` equals
`eLpNorm φ p Complex.unitCircleMeasure`. -/
theorem hardyENorm_complexPoissonIntegral {p : ℝ≥0∞} (hp : 1 ≤ p) {φ : ℂ → ℂ}
    (hφ : MemLp φ p Complex.unitCircleMeasure) :
    hardyENorm p (Complex.complexPoissonIntegral φ) =
      eLpNorm φ p Complex.unitCircleMeasure := by
  have hφ_int : Integrable φ Complex.unitCircleMeasure := hφ.integrable hp
  apply le_antisymm
  · by_cases htop : p = ⊤
    · subst htop
      rw [hardyENorm_top]
      refine iSup_le fun ⟨z, hz⟩ ↦ ?_
      have hae_le : ∀ᵐ w ∂Complex.unitCircleMeasure,
          ‖φ w‖ ≤ (eLpNorm φ ⊤ Complex.unitCircleMeasure).toReal := by
        filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := Complex.unitCircleMeasure)] with w hw
        rw [← eLpNorm_exponent_top hφ.aestronglyMeasurable] at hw
        rw [← ENNReal.ofReal_le_iff_le_toReal hφ.eLpNorm_ne_top, ofReal_norm]
        exact hw
      rw [← ENNReal.ofReal_toReal hφ.eLpNorm_ne_top, ← eNorm_eq_nnNorm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [complexPoissonIntegral_eq_integral_unitCircleMeasure hφ_int hz,
        integral_unitCircleMeasure_eq_unitAddCircle]
      have hc := continuous_poissonKernel_toUnitCircle hz
      obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      have hg := integrable_unitCircleMeasure_iff_unitAddCircle.mp hφ_int
      have hint_prod : Integrable
          (fun s : UnitAddCircle ↦
            (unitPoissonKernel (z * conj (toUnitCircle s)) : ℂ) * φ (toUnitCircle s)) volume := by
        refine (hg.norm.const_mul MK).mono'
          (((Complex.continuous_ofReal.comp hc).congr fun s ↦ by
              change (poissonKernel 0 z (toUnitCircle s) : ℂ) =
                (unitPoissonKernel (z * conj (toUnitCircle s)) : ℂ)
              rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)]).aestronglyMeasurable.mul
            hg.aestronglyMeasurable)
          (Eventually.of_forall fun s ↦ ?_)
        rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s), norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _)
      have hae_u : ∀ᵐ s : UnitAddCircle ∂volume,
          ‖φ (toUnitCircle s)‖ ≤ (eLpNorm φ ⊤ Complex.unitCircleMeasure).toReal :=
        ae_unitCircleMeasure_iff_unitAddCircle
          (P := fun w ↦ ‖φ w‖ ≤ (eLpNorm φ ⊤ Complex.unitCircleMeasure).toReal) |>.mp hae_le
      have hz_le : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
      calc
        ‖∫ s : UnitAddCircle,
            (unitPoissonKernel (z * conj (toUnitCircle s)) : ℂ) * φ (toUnitCircle s)‖
            ≤ ∫ s : UnitAddCircle,
                ‖(unitPoissonKernel (z * conj (toUnitCircle s)) : ℂ) * φ (toUnitCircle s)‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ s : UnitAddCircle,
              poissonKernel 0 z (toUnitCircle s) *
                (eLpNorm φ ⊤ Complex.unitCircleMeasure).toReal := by
            refine integral_mono_ae hint_prod.norm
              ((hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const
                _) ?_
            filter_upwards [hae_u] with s hs
            rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s), norm_mul,
              Complex.norm_of_nonneg (poissonKernel_toUnitCircle_nonneg hz_le s)]
            exact mul_le_mul_of_nonneg_left hs (poissonKernel_toUnitCircle_nonneg hz_le s)
        _ = (eLpNorm φ ⊤ Complex.unitCircleMeasure).toReal := by
            rw [integral_mul_const, integral_poissonKernel_toUnitCircle hz, one_mul]
    · rw [hardyENorm_of_ne_top htop]
      exact iSup_le fun r ↦ eLpNorm_radial_complexPoissonIntegral_le hp hφ r.2.1.le r.2.2
  · let rad : ℕ → ℝ := fun n ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)
    have hrad_mem : ∀ n : ℕ, rad n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
      dsimp [rad]
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hgt : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨sub_pos.mpr ((div_lt_one hpos).mpr hgt), sub_lt_self 1 (by positivity)⟩
    have hrad_lim : Tendsto rad atTop (𝓝[<] (1 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hrad_mem n).2⟩
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [rad] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    by_cases htop : p = ⊤
    · subst htop
      rw [eLpNorm_exponent_top hφ.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      filter_upwards [ae_tendsto_complexPoissonIntegral_radial hφ_int,
        Complex.ae_mem_unitCircleSet] with w hlim hw
      rw [Complex.unitCircleSet_def] at hw
      have hseq : Tendsto
          (fun n : ℕ ↦ ‖Complex.complexPoissonIntegral φ ((rad n : ℂ) * w)‖ₑ)
          atTop (𝓝 ‖φ w‖ₑ) := by
        have h1 : Tendsto
            (fun n : ℕ ↦ ENNReal.ofReal ‖Complex.complexPoissonIntegral φ ((rad n : ℂ) * w)‖)
            atTop (𝓝 (ENNReal.ofReal ‖φ w‖)) :=
          (ENNReal.continuous_ofReal.tendsto _).comp
            (continuous_norm.continuousAt.tendsto.comp (hlim.comp hrad_lim))
        simpa [ofReal_norm] using h1
      refine le_of_tendsto hseq (Eventually.of_forall fun n ↦ ?_)
      rw [hardyENorm_top]
      have hz : (rad n : ℂ) * w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw, mul_one,
          Complex.norm_of_nonneg (hrad_mem n).1.le]
        exact (hrad_mem n).2
      rw [eNorm_eq_nnNorm]
      exact le_iSup (fun z : ball (0 : ℂ) 1 ↦ (‖Complex.complexPoissonIntegral φ z.1‖₊ : ℝ≥0∞))
        ⟨(rad n : ℂ) * w, hz⟩
    · set q : ℝ := p.toReal
      have hq1 : 1 ≤ q := by simpa using ENNReal.toReal_mono htop hp
      have hq0 : 0 < q := zero_lt_one.trans_le hq1
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      rw [hardyENorm_of_ne_top htop, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 htop
        hφ.aestronglyMeasurable]
      set S := ⨆ r : Ioo (0 : ℝ) 1,
        eLpNorm (fun w : ℂ ↦ Complex.complexPoissonIntegral φ ((r.1 : ℂ) * w)) p
          Complex.unitCircleMeasure
      have hfn_meas : ∀ n : ℕ, AEMeasurable
          (fun w : ℂ ↦ ‖Complex.complexPoissonIntegral φ ((rad n : ℂ) * w)‖ₑ ^ q)
          Complex.unitCircleMeasure := fun n ↦
        ((memLp_radial_slice_of_continuousOn (p := p)
          (harmonicOnNhd_complexPoissonIntegral_of_integrable hφ_int).continuousOn
          (hrad_mem n).1.le (hrad_mem n).2).aestronglyMeasurable.eNorm.pow_const q)
      have hfatou : ∫⁻ w, liminf
          (fun n : ℕ ↦ ‖Complex.complexPoissonIntegral φ ((rad n : ℂ) * w)‖ₑ ^ q) atTop
          ∂Complex.unitCircleMeasure ≤
          liminf (fun n : ℕ ↦ ∫⁻ w,
            ‖Complex.complexPoissonIntegral φ ((rad n : ℂ) * w)‖ₑ ^ q ∂Complex.unitCircleMeasure)
            atTop :=
        lintegral_liminf_le' hfn_meas
      have hae_eq : ∀ᵐ w ∂Complex.unitCircleMeasure,
          ‖φ w‖ₑ ^ q = liminf
            (fun n : ℕ ↦ ‖Complex.complexPoissonIntegral φ ((rad n : ℂ) * w)‖ₑ ^ q) atTop := by
        filter_upwards [ae_tendsto_complexPoissonIntegral_radial hφ_int] with w hlim
        have htend : Tendsto
            (fun n : ℕ ↦ ‖Complex.complexPoissonIntegral φ ((rad n : ℂ) * w)‖ₑ ^ q)
            atTop (𝓝 (‖φ w‖ₑ ^ q)) := by
          have h1 : Tendsto
              (fun n : ℕ ↦
                ENNReal.ofReal (‖Complex.complexPoissonIntegral φ ((rad n : ℂ) * w)‖ ^ q))
              atTop (𝓝 (ENNReal.ofReal (‖φ w‖ ^ q))) :=
            (ENNReal.continuous_ofReal.tendsto _).comp
              (((Real.continuous_rpow_const hq0.le).tendsto _).comp
                (continuous_norm.continuousAt.tendsto.comp (hlim.comp hrad_lim)))
          simpa [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le] using h1
        exact htend.liminf_eq.symm
      have hbound : ∀ n : ℕ,
          ∫⁻ w, ‖Complex.complexPoissonIntegral φ ((rad n : ℂ) * w)‖ₑ ^ q
            ∂Complex.unitCircleMeasure ≤ S ^ q := fun n ↦ by
        have hslice : eLpNorm (fun w : ℂ ↦ Complex.complexPoissonIntegral φ ((rad n : ℂ) * w))
            p Complex.unitCircleMeasure ≤ S :=
          le_iSup (fun r : Ioo (0 : ℝ) 1 ↦
            eLpNorm (fun w : ℂ ↦ Complex.complexPoissonIntegral φ ((r.1 : ℂ) * w)) p
              Complex.unitCircleMeasure) ⟨rad n, hrad_mem n⟩
        have hmem_n := memLp_radial_slice_of_continuousOn (p := p)
          (harmonicOnNhd_complexPoissonIntegral_of_integrable hφ_int).continuousOn
          (hrad_mem n).1.le (hrad_mem n).2
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 htop hmem_n.aestronglyMeasurable] at hslice
        have hpow := ENNReal.rpow_le_rpow hslice hq0.le
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hpow
      have hlin_le : ∫⁻ w, ‖φ w‖ₑ ^ q ∂Complex.unitCircleMeasure ≤ S ^ q := by
        calc
          ∫⁻ w, ‖φ w‖ₑ ^ q ∂Complex.unitCircleMeasure
              = ∫⁻ w, liminf
                  (fun n : ℕ ↦ ‖Complex.complexPoissonIntegral φ ((rad n : ℂ) * w)‖ₑ ^ q) atTop
                  ∂Complex.unitCircleMeasure := lintegral_congr_ae hae_eq
          _ ≤ liminf (fun n : ℕ ↦ ∫⁻ w,
                ‖Complex.complexPoissonIntegral φ ((rad n : ℂ) * w)‖ₑ ^ q
                  ∂Complex.unitCircleMeasure) atTop := hfatou
          _ ≤ S ^ q :=
              liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall hbound))
      calc
        (∫⁻ w, ‖φ w‖ₑ ^ q ∂Complex.unitCircleMeasure) ^ (1 / q)
            ≤ (S ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow hlin_le (by positivity)
        _ = S := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- Real-valued norm isometry $\|P[\phi]\|_p = \|\phi\|_{L^p}$ for every $p \in [1, \infty]$ and
$\phi \in L^p(\mathbb{T})$ (`main.tex:379, 381`). -/
theorem hardyNorm_complexPoissonIntegral {p : ℝ≥0∞} (hp : 1 ≤ p) {φ : ℂ → ℂ}
    (hφ : MemLp φ p Complex.unitCircleMeasure) :
    hardyNorm p (Complex.complexPoissonIntegral φ) = circleLpNorm p φ := by
  rw [hardyNorm_def, circleLpNorm_def, hardyENorm_complexPoissonIntegral hp hφ]

/-- For every $p \in [1, \infty]$ and $\phi \in L^p(\mathbb{T})$, $P[\phi] \in h^p(\mathbb{D})$. -/
theorem memHarmonicHardy_complexPoissonIntegral {p : ℝ≥0∞} (hp : 1 ≤ p) {φ : ℂ → ℂ}
    (hφ : MemLp φ p Complex.unitCircleMeasure) :
    MemHarmonicHardy p (Complex.complexPoissonIntegral φ) := by
  rw [memHarmonicHardy_iff]
  refine ⟨hp, harmonicOnNhd_complexPoissonIntegral_of_integrable (hφ.integrable hp), ?_⟩
  rw [hardyENorm_complexPoissonIntegral hp hφ]
  exact hφ.eLpNorm_lt_top

end Papers.arxiv_2302_09623
