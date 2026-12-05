module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingwei Ma, Yahong Guo, Zhenqiu Zhang,
   "Radial symmetry and Liouville theorem for master equations", arXiv:2306.11554,
   https://arxiv.org/abs/2306.11554. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11554.Definitions
public import Papers.arxiv_2306_11554.OperatorProperties
public import Papers.arxiv_2306_11554.KernelBounds
public import Papers.arxiv_2306_11554.ParabolicHolderBounds

/-!
# Integrability and Extremum Bounds in $\mathcal{L}(\mathbb{R}^n \times \mathbb{R})$

This module proves that any function
$w \in C^{2s+\epsilon, s+\epsilon}_{x,t,\mathrm{loc}}(U \times \mathbb{R}) \cap
\mathcal{L}(\mathbb{R}^n \times \mathbb{R})$ has well-defined $(\partial_t - \Delta)^s w(x,t)$
at every $(x,t) \in U \times \mathbb{R}$, and deduces the antisymmetric minimum, maximum, and
zero-propagation inequalities directly under $w \in \mathcal{L}(\mathbb{R}^n \times \mathbb{R})$.
-/

noncomputable section

namespace Papers.arxiv_2306_11554

open MeasureTheory Set Filter
open scoped Topology

public section

private theorem aestronglyMeasurable_integral_left_of_prod {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {f : α × β → ℝ}
    (hf : AEStronglyMeasurable f (μ.prod ν)) :
    AEStronglyMeasurable (fun y : β ↦ ∫ x : α, f (x, y) ∂μ) ν := by
  refine (hf.stronglyMeasurable_mk.integral_prod_left' (μ := μ)).aestronglyMeasurable.congr ?_
  have hswap : (fun p : β × α ↦ f p.swap) =ᵐ[ν.prod μ] (fun p : β × α ↦ hf.mk f p.swap) :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
      hf.ae_eq_mk
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
  exact integral_congr_ae (hy.mono fun _ hx ↦ hx.symm)

private theorem measurableEmbedding_subLeft (c : ℝ) :
    MeasurableEmbedding (fun t : ℝ ↦ c - t) :=
  (Homeomorph.subLeft c).measurableEmbedding

/-- Shifted Gaussian comparison for all $\sigma > 0$:
$\exp(-\|x - y\|^2 / (4\sigma)) \le \exp(\|x\|^2 / 4) \exp(-\|y\|^2 / (4(\sigma + 1)))$. -/
theorem exp_neg_sub_norm_sq_div_le {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) ≤
      Real.exp (‖x‖ ^ 2 / 4) * Real.exp (-‖y‖ ^ 2 / (4 * (σ + 1))) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
    simpa [sub_add_cancel, norm_sub_rev] using norm_add_le (y - x) x
  have hsq1 : ‖y‖ ^ 2 ≤ (‖x - y‖ + ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 : 0 ≤ (‖x - y‖ - σ * ‖x‖) ^ 2 := sq_nonneg _
  have hquad : σ * ‖y‖ ^ 2 ≤ (σ + 1) * ‖x - y‖ ^ 2 + σ * (σ + 1) * ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg x, norm_nonneg (x - y)]
  have hd1 : 0 < 4 * σ := by positivity
  have hd2 : 0 < 4 * (σ + 1) := by positivity
  rw [neg_div, neg_div, ← sub_eq_add_neg,
    div_sub_div _ _ (by norm_num : (4 : ℝ) ≠ 0) hd2.ne',
    ← neg_div, div_le_div_iff₀ hd1 (mul_pos (by positivity : (0 : ℝ) < 4) hd2)]
  nlinarith

/-- Near-time Gaussian comparison for $0 < \sigma \le 1/3$:
$\exp(-\|x - y\|^2 / (8\sigma)) \le \exp(\|x\|^2 / 2) \exp(-\|y\|^2 / (4(\sigma + 1)))$. -/
theorem exp_neg_sub_norm_sq_div_eight_sigma_le {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 3) :
    Real.exp (-‖x - y‖ ^ 2 / (8 * σ)) ≤
      Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-‖y‖ ^ 2 / (4 * (σ + 1))) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
    simpa [sub_add_cancel, norm_sub_rev] using norm_add_le (y - x) x
  have hsq1 : ‖y‖ ^ 2 ≤ (‖x - y‖ + ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 : 0 ≤ (‖x - y‖ - ‖x‖) ^ 2 := sq_nonneg _
  have hquad : ‖y‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖x‖ ^ 2 := by nlinarith
  have hd1 : 0 < 8 * σ := by positivity
  have hd2 : 0 < 4 * (σ + 1) := by positivity
  have h1 : ‖y‖ ^ 2 / (4 * (σ + 1)) ≤
      (2 * ‖x - y‖ ^ 2 + 2 * ‖x‖ ^ 2) / (4 * (σ + 1)) :=
    div_le_div_of_nonneg_right hquad hd2.le
  have h2 : (2 * ‖x - y‖ ^ 2) / (4 * (σ + 1)) ≤ ‖x - y‖ ^ 2 / (8 * σ) := by
    rw [div_le_div_iff₀ hd2 hd1]
    nlinarith [sq_nonneg ‖x - y‖]
  have h3 : (2 * ‖x‖ ^ 2) / (4 * (σ + 1)) ≤ ‖x‖ ^ 2 / 2 := by
    rw [div_le_div_iff₀ hd2 (by positivity : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg ‖x‖]
  rw [add_div] at h1
  rw [neg_div, neg_div]
  linarith

private theorem spatialIntegral_symm_shift_on_closedBall {n : ℕ} (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t τ r : ℝ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hint : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      (w x t - w y τ) * fractionalHeatKernel n s x t y τ) (Metric.closedBall x r)) :
    (∫ y in Metric.closedBall x r,
      (w x t - w y τ) * fractionalHeatKernel n s x t y τ) =
    ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      ((w x t - w x τ) +
        (1 / 2 : ℝ) * (2 * w x τ - w (x - z) τ - w (x + z) τ)) *
        (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) := by
  have hB_meas : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    Metric.isClosed_closedBall.measurableSet
  have hpre : (fun z : EuclideanSpace ℝ (Fin n) ↦ x - z) ⁻¹' Metric.closedBall x r =
      Metric.closedBall 0 r := by
    ext z; simp [Metric.mem_closedBall, dist_eq_norm]
  have hsub := Measure.measurePreserving_sub_left volume x
  have hint_sub : IntegrableOn ((fun y : EuclideanSpace ℝ (Fin n) ↦
      (w x t - w y τ) * fractionalHeatKernel n s x t y τ) ∘ fun z ↦ x - z)
      (Metric.closedBall 0 r) := by
    rw [← hpre]
    exact (hsub.integrableOn_comp_preimage (Homeomorph.subLeft x).measurableEmbedding).mpr hint
  have hint_z : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦
      (w x t - w (x - z) τ) *
        (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)))
      (Metric.closedBall 0 r) := by
    refine hint_sub.congr_fun (fun z _ ↦ ?_) hB_meas
    simp [fractionalHeatKernel_def, sub_sub_cancel]
  have hneg := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have hpre_neg : Neg.neg ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r =
      Metric.closedBall 0 r := by
    ext z; simp [Metric.mem_closedBall, dist_eq_norm]
  have hint_neg_comp : IntegrableOn ((fun z : EuclideanSpace ℝ (Fin n) ↦
      (w x t - w (x - z) τ) *
        (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s))) ∘ Neg.neg)
      (Metric.closedBall 0 r) := by
    rw [← hpre_neg]
    exact (hneg.integrableOn_comp_preimage
      (Homeomorph.neg (EuclideanSpace ℝ (Fin n))).measurableEmbedding).mpr hint_z
  have hint_neg : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦
      (w x t - w (x + z) τ) *
        (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)))
      (Metric.closedBall 0 r) := by
    refine hint_neg_comp.congr_fun (fun z _ ↦ ?_) hB_meas
    simp [sub_neg_eq_add]
  have hsum : (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      (w x t - w (x - z) τ) *
        (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s))) =
      ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        (w x t - w (x + z) τ) *
          (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) := by
    have hpre_eq := hneg.setIntegral_preimage_emb
      (Homeomorph.neg (EuclideanSpace ℝ (Fin n))).measurableEmbedding
      (fun z ↦ (w x t - w (x - z) τ) *
        (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
    rw [hpre_neg] at hpre_eq
    rw [← hpre_eq]
    refine setIntegral_congr_fun hB_meas fun z _ ↦ ?_
    simp [sub_neg_eq_add]
  have havg : (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      (w x t - w (x - z) τ) *
        (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s))) =
      (1 / 2 : ℝ) *
        ((∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
            (w x t - w (x - z) τ) *
              (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s))) +
         (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
            (w x t - w (x + z) τ) *
              (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)))) := by
    rw [← hsum]; ring
  rw [← hpre, ← hsub.setIntegral_preimage_emb (Homeomorph.subLeft x).measurableEmbedding, hpre]
  simp_rw [fractionalHeatKernel_def, sub_sub_cancel]
  rw [havg, ← integral_add hint_z hint_neg, ← integral_const_mul]
  refine setIntegral_congr_fun hB_meas fun z _ ↦ ?_
  ring

/-- Local parabolic Hölder regularity
$C^{2s+\epsilon, s+\epsilon}_{x,t,\mathrm{loc}}(U \times \mathbb{R})$ together with slow growth
$w \in \mathcal{L}(\mathbb{R}^n \times \mathbb{R})$ implies a.e.-slice spatial integrability and
outer temporal integrability on $(-\infty, t)$ for $(\partial_t - \Delta)^s w(x,t)$. -/
theorem integrable_fractionalHeatIntegrand_of_isSlowlyIncreasing {n : ℕ} {s ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_loc : IsParabolicHolderLoc n (s + ε) U Set.univ w)
    (hw_slow : IsSlowlyIncreasing n s w)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) volume)
    (t : ℝ) :
    (∀ᵐ τ ∂(volume.restrict (Set.Iio t)), Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (w x t - w y τ) * fractionalHeatKernel n s x t y τ)) ∧
    IntegrableOn (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
      (w x t - w y τ) * fractionalHeatKernel n s x t y τ) (Set.Iio t) := by
  let p_exp : ℝ := (n : ℝ) / 2 + 1 + s
  have hp_pos : 0 < p_exp := by dsimp [p_exp]; positivity
  let S_weight : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
    |w p.1 p.2| * Real.exp (-‖p.1‖ ^ 2 / (4 * ((t + 1) - p.2))) /
      (1 + ((t + 1) - p.2) ^ p_exp)
  have hmeas_all : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (w x t - w p.1 p.2) * fractionalHeatKernel n s x t p.1 p.2) volume := by
    simp_rw [fractionalHeatKernel_def, div_eq_mul_inv]
    exact ((aestronglyMeasurable_const.sub hw_meas).mul
      ((Real.measurable_exp.comp
        (((measurable_const.sub measurable_fst).norm.pow_const 2).neg.mul
          (measurable_inv.comp
            (measurable_const.mul
              (measurable_const.sub measurable_snd))))).mul
        (measurable_inv.comp
          (((measurable_const (a := t)).sub
              (measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ))).pow_const
            p_exp))).aestronglyMeasurable)
  have hmeas_prod : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (w x t - w p.1 p.2) * fractionalHeatKernel n s x t p.1 p.2)
      (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  have hae_slice_meas : ∀ᵐ τ : ℝ, AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (w x t - w y τ) * fractionalHeatKernel n s x t y τ) volume := by
    have hswap : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (w x t - w p.swap.1 p.swap.2) * fractionalHeatKernel n s x t p.swap.1 p.swap.2) =ᵐ[
        volume.prod volume]
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ hmeas_prod.mk _ p.swap) :=
      (Measure.measurePreserving_swap (μ := volume)
        (ν := volume)).quasiMeasurePreserving.ae_eq_comp hmeas_prod.ae_eq_mk
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with τ hτ
    exact (hmeas_prod.stronglyMeasurable_mk.comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable.congr
      (hτ.mono fun _ hy ↦ hy.symm)
  have hS_prod : IntegrableOn S_weight
      ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Set.Iio (t + 1)) :=
    hw_slow.2 (t + 1)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ, integrable_prod_iff'] at hS_prod
  · have hS_ae_y_t : ∀ᵐ τ ∂(volume.restrict (Set.Iio t)),
        Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ S_weight (y, τ)) volume :=
      ae_restrict_of_ae_restrict_of_subset (Set.Iio_subset_Iio (by linarith)) hS_prod.1
    have hslice : ∀ᵐ τ ∂(volume.restrict (Set.Iio t)), Integrable
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          (w x t - w y τ) * fractionalHeatKernel n s x t y τ) := by
      rw [ae_restrict_iff' measurableSet_Iio] at hS_ae_y_t ⊢
      filter_upwards [hS_ae_y_t, hae_slice_meas] with τ hS_τ hmeas_τ hτ
      have hS_τ' : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ S_weight (y, τ)) volume :=
        hS_τ hτ
      have hdt : 0 < t - τ := sub_pos.mpr hτ
      have hdt1 : 0 < (t + 1) - τ := by linarith
      set σ : ℝ := t - τ
      set C_w : ℝ := Real.exp (‖x‖ ^ 2 / 4) * (1 + (σ + 1) ^ p_exp) / σ ^ p_exp
      have hCw0 : 0 < C_w := by positivity
      have hdom1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          (|w x t| / σ ^ p_exp) * Real.exp (-(1 / (4 * σ)) * ‖x - y‖ ^ 2)) :=
        (integrable_gaussian_euclidean n (by positivity : 0 < 1 / (4 * σ)) x).const_mul _
      have hdom2 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ C_w * S_weight (y, τ)) :=
        hS_τ'.const_mul C_w
      refine (hdom1.add hdom2).mono' hmeas_τ ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, fractionalHeatKernel_def, abs_mul,
        abs_of_pos (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hdt _))]
      have hdiff : |w x t - w y τ| ≤ |w x t| + |w y τ| := abs_sub _ _
      have h1 : |w x t| * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp) =
          (|w x t| / σ ^ p_exp) * Real.exp (-(1 / (4 * σ)) * ‖x - y‖ ^ 2) := by
        simp only [div_eq_mul_inv]; ring_nf
      have h2 : |w y τ| * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp) ≤
          C_w * S_weight (y, τ) := by
        have hexp := exp_neg_sub_norm_sq_div_le x y hdt
        have h1_eq : (t + 1) - τ = σ + 1 := by dsimp [σ]; ring
        have hden1 : 0 < 1 + (σ + 1) ^ p_exp := by positivity
        have hden2 : 0 < σ ^ p_exp := by positivity
        dsimp [C_w, S_weight]
        rw [h1_eq]
        have hrew : Real.exp (‖x‖ ^ 2 / 4) * (1 + (σ + 1) ^ p_exp) / σ ^ p_exp *
            (|w y τ| * Real.exp (-‖y‖ ^ 2 / (4 * (σ + 1))) / (1 + (σ + 1) ^ p_exp)) =
            |w y τ| * ((Real.exp (‖x‖ ^ 2 / 4) * Real.exp (-‖y‖ ^ 2 / (4 * (σ + 1)))) /
              σ ^ p_exp) := by
          field_simp [hden1.ne', hden2.ne']
        rw [hrew]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hexp hden2.le) (abs_nonneg _)
      calc |w x t - w y τ| * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp)
          ≤ (|w x t| + |w y τ|) * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp) :=
            mul_le_mul_of_nonneg_right hdiff (by positivity)
        _ = |w x t| * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp) +
              |w y τ| * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp) := by ring
        _ ≤ (|w x t| / σ ^ p_exp) * Real.exp (-(1 / (4 * σ)) * ‖x - y‖ ^ 2) +
              C_w * S_weight (y, τ) := add_le_add h1.le h2
    refine ⟨hslice, ?_⟩
    obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
    set r : ℝ := min 1 r₀
    have hr0 : 0 < r := lt_min zero_lt_one hr₀
    have hr_le1 : r ≤ 1 := min_le_left _ _
    have hr2_le1 : r ^ 2 ≤ 1 := by nlinarith
    have hrU : Metric.closedBall x r ⊆ U :=
      (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans hr₀U
    have hw_cyl := hw_loc.1 (Metric.closedBall x r) (isCompact_closedBall x r) hrU
      (Set.Icc (t - r ^ 2) (t + r ^ 2)) isCompact_Icc (subset_univ _)
    obtain ⟨C₁, C₂, hC₁0, hC₂0, hCt, hCxx⟩ :=
      parabolic_second_diff_bound (by positivity : 0 < s + ε) hr0 (sq_pos_of_pos hr0) hw_cyl
    set β : ℝ := min (s + ε) 1
    have hsβ : s < β := lt_min (by linarith) hs1
    have hsplit : Set.Iio t = Set.Iic (t - r ^ 2) ∪ Set.Ioo (t - r ^ 2) t := by
      ext τ; simp only [mem_Iio, mem_union, mem_Iic, mem_Ioo]
      rcases le_or_gt τ (t - r ^ 2) with h1 | h1
      · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ by linarith [sq_pos_of_pos hr0]⟩
      · exact ⟨fun h2 ↦ Or.inr ⟨h1, h2⟩, fun h ↦ by rcases h with h | ⟨_, h2⟩ <;> linarith⟩
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · -- Far past: τ ∈ (-∞, t - r^2]
      have hfar_prod := Integrable.const_mul
        (integrableOn_shifted_kernel_Ici (n := n) hs0 (sq_pos_of_pos hr0)) |w x t|
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        Measure.restrict_univ, integrable_prod_iff'] at hfar_prod
      · have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ici (r ^ 2) = Set.Iic (t - r ^ 2) := by
          ext τ; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
        have hint_k : IntegrableOn
            (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
              ‖|w x t| * (Real.exp (-‖(y, t - τ).1‖ ^ 2 / (4 * (y, t - τ).2)) /
                (y, t - τ).2 ^ p_exp)‖)
            (Set.Iic (t - r ^ 2)) := by
          rw [← hpre]
          exact ((Measure.measurePreserving_sub_left volume t).integrableOn_comp_preimage
            (measurableEmbedding_subLeft t)).mpr hfar_prod.2
        set C_far : ℝ := Real.exp (‖x‖ ^ 2 / 4) * (2 * ((r ^ 2 + 1) / r ^ 2) ^ p_exp)
        have hCfar0 : 0 ≤ C_far := by positivity
        have hS_int_t : IntegrableOn
            (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n), ‖S_weight (y, τ)‖)
            (Set.Iio (t + 1)) := hS_prod.2
        have hint_S_far : IntegrableOn
            (fun τ : ℝ ↦ C_far * ∫ y : EuclideanSpace ℝ (Fin n), S_weight (y, τ))
            (Set.Iic (t - r ^ 2)) := by
          have h1 : IntegrableOn
              (fun τ : ℝ ↦ C_far * ∫ y : EuclideanSpace ℝ (Fin n), ‖S_weight (y, τ)‖)
              (Set.Iic (t - r ^ 2)) :=
            (hS_int_t.mono_set
              (Set.Iic_subset_Iio.mpr
                (show t - r ^ 2 < t + 1 by linarith [sq_pos_of_pos hr0]))).const_mul C_far
          refine IntegrableOn.congr_fun h1 (fun τ hτ ↦ ?_) measurableSet_Iic
          simp only [mem_Iic] at hτ
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          exact Real.norm_of_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
            (add_nonneg zero_le_one (Real.rpow_nonneg (by linarith [sq_pos_of_pos hr0]) _)))
        refine (hint_k.add hint_S_far).mono'
          (aestronglyMeasurable_integral_left_of_prod hmeas_prod).restrict ?_
        have hS_ae_far := ae_restrict_of_ae_restrict_of_subset
          (Set.Iic_subset_Iio.mpr
            (show t - r ^ 2 < t + 1 by linarith [sq_pos_of_pos hr0])) hS_prod.1
        rw [ae_restrict_iff' measurableSet_Iic] at hS_ae_far ⊢
        filter_upwards [hS_ae_far] with τ hS_τ hτ
        have hS_τ' := hS_τ hτ
        simp only [mem_Iic] at hτ
        have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
        have hdt : 0 < t - τ := by linarith
        set σ : ℝ := t - τ
        have hσ_ge : r ^ 2 ≤ σ := by dsimp [σ]; linarith
        have hint_rhs1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
            ‖|w x t| * (Real.exp (-‖(y, t - τ).1‖ ^ 2 / (4 * (y, t - τ).2)) /
              (y, t - τ).2 ^ p_exp)‖) := by
          have h1 := ((integrable_gaussian_euclidean n (by positivity : 0 < 1 / (4 * σ)) 0)
            |>.div_const (σ ^ p_exp)).const_mul |w x t|
          refine h1.norm.congr (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only [σ]; simp only [div_eq_mul_inv, zero_sub, norm_neg]; congr 3; ring_nf
        refine (norm_integral_le_integral_norm _).trans ?_
        have hshift := Measure.measurePreserving_sub_left volume x
        have hdom_y : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
            |w x t| * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp) +
              C_far * S_weight (y, τ)) := by
          have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
              |w x t| * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp)) := by
            have hg := ((integrable_gaussian_euclidean n (by positivity : 0 < 1 / (4 * σ)) x)
              |>.div_const (σ ^ p_exp)).const_mul |w x t|
            refine hg.congr (Filter.Eventually.of_forall fun y ↦ ?_)
            simp only [div_eq_mul_inv]; ring_nf
          exact h1.add (hS_τ'.const_mul C_far)
        refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          hdom_y ?_).trans ?_
        · filter_upwards with y
          rw [Real.norm_eq_abs, fractionalHeatKernel_def, abs_mul,
            abs_of_pos (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hdt _))]
          have hdiff : |w x t - w y τ| ≤ |w x t| + |w y τ| := abs_sub _ _
          have h1_eq : (t + 1) - τ = σ + 1 := by dsimp [σ]; ring
          have hratio : σ + 1 ≤ ((r ^ 2 + 1) / r ^ 2) * σ := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hr2]
            nlinarith
          have hpow_le : 1 + (σ + 1) ^ p_exp ≤
              (2 * ((r ^ 2 + 1) / r ^ 2) ^ p_exp) * σ ^ p_exp := by
            have h1 : (1 : ℝ) ≤ (σ + 1) ^ p_exp :=
              Real.one_le_rpow (by linarith) hp_pos.le
            have h2 : (σ + 1) ^ p_exp ≤ ((r ^ 2 + 1) / r ^ 2) ^ p_exp * σ ^ p_exp := by
              rw [← Real.mul_rpow (by positivity) hdt.le]
              exact Real.rpow_le_rpow (by positivity) hratio hp_pos.le
            linarith
          have hden1 : 0 < 1 + (σ + 1) ^ p_exp := by positivity
          have hden2 : 0 < σ ^ p_exp := by positivity
          have hexp := exp_neg_sub_norm_sq_div_le x y hdt
          have h2 : |w y τ| * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp) ≤
              C_far * S_weight (y, τ) := by
            dsimp [C_far, S_weight]
            rw [h1_eq]
            have hrew : Real.exp (‖x‖ ^ 2 / 4) * (2 * ((r ^ 2 + 1) / r ^ 2) ^ p_exp) *
                (|w y τ| * Real.exp (-‖y‖ ^ 2 / (4 * (σ + 1))) / (1 + (σ + 1) ^ p_exp)) =
                |w y τ| * ((Real.exp (‖x‖ ^ 2 / 4) * Real.exp (-‖y‖ ^ 2 / (4 * (σ + 1)))) *
                  (2 * ((r ^ 2 + 1) / r ^ 2) ^ p_exp) / (1 + (σ + 1) ^ p_exp)) := by ring
            rw [hrew]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [div_le_div_iff₀ hden2 hden1]
            calc Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) * (1 + (σ + 1) ^ p_exp)
                ≤ (Real.exp (‖x‖ ^ 2 / 4) * Real.exp (-‖y‖ ^ 2 / (4 * (σ + 1)))) *
                    ((2 * ((r ^ 2 + 1) / r ^ 2) ^ p_exp) * σ ^ p_exp) :=
                  mul_le_mul hexp hpow_le hden1.le (by positivity)
              _ = Real.exp (‖x‖ ^ 2 / 4) * Real.exp (-‖y‖ ^ 2 / (4 * (σ + 1))) *
                    (2 * ((r ^ 2 + 1) / r ^ 2) ^ p_exp) * σ ^ p_exp := by ring
          calc |w x t - w y τ| * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp)
              ≤ (|w x t| + |w y τ|) * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp) :=
                mul_le_mul_of_nonneg_right hdiff (by positivity)
            _ = |w x t| * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp) +
                  |w y τ| * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp) := by ring
            _ ≤ |w x t| * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp) +
                  C_far * S_weight (y, τ) := add_le_add le_rfl h2
        · change _ ≤ _ + C_far * ∫ y : EuclideanSpace ℝ (Fin n), S_weight (y, τ)
          rw [integral_add
            (by
              have hg := ((integrable_gaussian_euclidean n (by positivity : 0 < 1 / (4 * σ)) x)
                |>.div_const (σ ^ p_exp)).const_mul |w x t|
              refine hg.congr (Filter.Eventually.of_forall fun y ↦ ?_)
              simp only [div_eq_mul_inv]; ring_nf)
            (hS_τ'.const_mul C_far)]
          refine add_le_add ?_ (le_of_eq (integral_const_mul C_far _))
          rw [← hshift.integral_comp (Homeomorph.subLeft x).measurableEmbedding]
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
            hint_rhs1 (Filter.Eventually.of_forall fun z ↦ ?_)
          dsimp only [σ]
          simp only [sub_sub_cancel, Real.norm_of_nonneg (by positivity : 0 ≤ |w x t| *
            (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ p_exp))]
          exact le_rfl
      · simp_rw [div_eq_mul_inv]
        exact (measurable_const.mul ((Real.measurable_exp.comp
          ((measurable_fst.norm.pow_const 2).neg.mul
            (measurable_inv.comp
              (measurable_const.mul
                (measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)))))).mul
          (measurable_inv.comp
            ((measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)).pow_const
              p_exp)))).aestronglyMeasurable
    · -- Near time: τ ∈ (t - r^2, t)
      obtain ⟨C_abs, hC_abs0, h_abs⟩ := rpow_mul_exp_neg_le (lt_trans hs0 hsβ)
      obtain ⟨C_tail, hC_tail0, h_tail⟩ := rpow_mul_exp_neg_le hp_pos
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
      set C_near : ℝ := (C₁ + (1 / 2 : ℝ) * C₂ * 4 ^ β * C_abs) *
        (8 * Real.pi) ^ ((n : ℝ) / 2)
      have hC_near0 : 0 ≤ C_near := by positivity
      have hint_near_rpow : IntegrableOn
          (fun τ : ℝ ↦ C_near * (t - τ) ^ (β - 1 - s))
          (Set.Ioo (t - r ^ 2) t) := by
        have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ioo (0 : ℝ) (r ^ 2) = Set.Ioo (t - r ^ 2) t := by
          ext τ; simp only [mem_preimage, mem_Ioo]
          constructor <;> intro h <;> constructor <;> linarith
        have h_ioo : IntegrableOn (fun σ : ℝ ↦ C_near * σ ^ (β - 1 - s))
            (Set.Ioo (0 : ℝ) (r ^ 2)) := by
          have h1 : IntegrableOn (fun σ : ℝ ↦ σ ^ (β - 1 - s)) (Set.Ioo (0 : ℝ) (r ^ 2)) := by
            rw [intervalIntegral.integrableOn_Ioo_rpow_iff hr2_pos]
            linarith
          exact h1.const_mul C_near
        rw [← hpre]
        exact ((Measure.measurePreserving_sub_left volume t).integrableOn_comp_preimage
          (measurableEmbedding_subLeft t)).mpr h_ioo
      set K_tail : ℝ := (8 / r ^ 2) ^ p_exp * C_tail
      have hK_tail0 : 0 ≤ K_tail := by positivity
      have hG8_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          |w x t| * K_tail * Real.exp (-(1 / 8 : ℝ) * ‖x - y‖ ^ 2)) volume :=
        (integrable_gaussian_euclidean n (by positivity : 0 < (1 / 8 : ℝ)) x).const_mul _
      set C_tail_S : ℝ :=
        (K_tail + (3 : ℝ) ^ p_exp) * Real.exp (‖x‖ ^ 2 / 2) * (1 + (2 : ℝ) ^ p_exp)
      have hC_tail_S0 : 0 ≤ C_tail_S := by positivity
      have hint_tail_1 : IntegrableOn
          (fun _ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
            |w x t| * K_tail * Real.exp (-(1 / 8 : ℝ) * ‖x - y‖ ^ 2))
          (Set.Ioo (t - r ^ 2) t) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have hS_int_t : IntegrableOn
          (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n), ‖S_weight (y, τ)‖)
          (Set.Iio (t + 1)) := hS_prod.2
      have hint_tail_2 : IntegrableOn
          (fun τ : ℝ ↦ C_tail_S * ∫ y : EuclideanSpace ℝ (Fin n), S_weight (y, τ))
          (Set.Ioo (t - r ^ 2) t) := by
        have h1 : IntegrableOn
            (fun τ : ℝ ↦ C_tail_S * ∫ y : EuclideanSpace ℝ (Fin n), ‖S_weight (y, τ)‖)
            (Set.Ioo (t - r ^ 2) t) :=
          (hS_int_t.mono_set
            (fun _ (h : _ ∈ Set.Ioo (t - r ^ 2) t) ↦ show _ < t + 1 by linarith [h.2])).const_mul
            C_tail_S
        refine IntegrableOn.congr_fun h1 (fun τ hτ ↦ ?_) measurableSet_Ioo
        simp only [mem_Ioo] at hτ
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        exact Real.norm_of_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          (add_nonneg zero_le_one (Real.rpow_nonneg (by linarith [hτ.2]) _)))
      refine ((hint_near_rpow.add hint_tail_1).add hint_tail_2).mono'
        (aestronglyMeasurable_integral_left_of_prod hmeas_prod).restrict ?_
      have hS_ae_near := ae_restrict_of_ae_restrict_of_subset
        (fun _ (h : _ ∈ Set.Ioo (t - r ^ 2) t) ↦ show _ < t + 1 by linarith [h.2]) hS_prod.1
      have hslice_near := ae_restrict_of_ae_restrict_of_subset
        (fun _ (h : _ ∈ Set.Ioo (t - r ^ 2) t) ↦ h.2) hslice
      rw [ae_restrict_iff' measurableSet_Ioo] at hS_ae_near hslice_near ⊢
      filter_upwards [hS_ae_near, hslice_near] with τ hS_τ hslice_τ hτ
      simp only [mem_Ioo] at hτ
      have hS_τ' := hS_τ hτ
      have hslice_τ' := hslice_τ hτ
      have hdt0 : 0 < t - τ := sub_pos.mpr hτ.2
      have hdt_lt : t - τ < r ^ 2 := by linarith [hτ.1]
      have hdt_lt1 : t - τ < 1 := lt_of_lt_of_le hdt_lt hr2_le1
      set σ : ℝ := t - τ
      have hB_meas : MeasurableSet (Metric.closedBall x r) :=
        Metric.isClosed_closedBall.measurableSet
      have huniv_split : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) =
          Metric.closedBall x r ∪ (Metric.closedBall x r)ᶜ :=
        (Set.union_compl_self _).symm
      rw [← setIntegral_univ, huniv_split,
        setIntegral_union disjoint_compl_right hB_meas.compl hslice_τ'.integrableOn
          hslice_τ'.integrableOn]
      refine (norm_add_le _ _).trans ?_
      rw [add_assoc]
      refine add_le_add ?_ ?_
      · -- Ball part ‖x - y‖ ≤ r
        rw [spatialIntegral_symm_shift_on_closedBall s x t τ r hslice_τ'.integrableOn]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hB0_meas : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
          Metric.isClosed_closedBall.measurableSet
        rw [← integral_indicator hB0_meas]
        have hdom_z : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
            ((C₁ + (1 / 2 : ℝ) * C₂ * 4 ^ β * C_abs) *
              σ ^ (-((n : ℝ) / 2 + 1 + s - β))) *
              Real.exp (-(1 / (8 * σ)) * ‖0 - z‖ ^ 2)) volume :=
          (integrable_gaussian_euclidean n (by positivity : 0 < 1 / (8 * σ)) 0).const_mul _
        refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun z ↦ by
          by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r
          · simp only [Set.indicator_of_mem hz]; exact norm_nonneg _
          · simp only [Set.indicator_of_notMem hz]; exact le_rfl) hdom_z ?_).trans ?_
        · filter_upwards with z
          by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r
          · have hker_pos : 0 < Real.exp (-‖z‖ ^ 2 / (4 * σ)) / σ ^ p_exp :=
              div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hdt0 _)
            simp only [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul, zero_sub, norm_neg]
            rw [abs_of_pos hker_pos]
            have hz_le : ‖z‖ ≤ r := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hz
            have hxz_pos : x + z ∈ Metric.closedBall x r := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hz_le
            have hxz_neg : x - z ∈ Metric.closedBall x r := by
              simpa [Metric.mem_closedBall, dist_eq_norm, norm_neg] using hz_le
            have hx_mem : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr0.le
            have ht_mem : t ∈ Set.Icc (t - r ^ 2) (t + r ^ 2) := ⟨by linarith, by linarith⟩
            have hτ_mem : τ ∈ Set.Icc (t - r ^ 2) (t + r ^ 2) := ⟨hτ.1.le, by linarith⟩
            have ht_b : |w x t - w x τ| ≤ C₁ * σ ^ β := by
              simpa [σ, abs_of_pos hdt0] using hCt x hx_mem t ht_mem τ hτ_mem
            have hxx_b : |2 * w x τ - w (x - z) τ - w (x + z) τ| ≤ C₂ * ‖z‖ ^ (2 * β) := by
              have h1 := hCxx x hx_mem z hxz_pos hxz_neg τ hτ_mem
              have h2 : 2 * w x τ - w (x - z) τ - w (x + z) τ =
                  -(w (x + z) τ + w (x - z) τ - 2 * w x τ) := by ring
              rwa [h2, abs_neg]
            have ha0 : 0 ≤ ‖z‖ ^ 2 / (4 * σ) := by positivity
            have hz_pow : ‖z‖ ^ (2 * β) = (4 * σ) ^ β * (‖z‖ ^ 2 / (4 * σ)) ^ β := by
              rw [← Real.mul_rpow (by positivity) ha0, mul_div_cancel₀ _ (by positivity)]
              rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
            have hexp_le1 : Real.exp (-‖z‖ ^ 2 / (4 * σ)) ≤
                Real.exp (-(1 / (8 * σ)) * ‖z‖ ^ 2) := by
              refine Real.exp_le_exp.mpr ?_
              have h1 : ‖z‖ ^ 2 / (8 * σ) ≤ ‖z‖ ^ 2 / (4 * σ) := by gcongr; linarith
              have h2 : (1 / (8 * σ)) * ‖z‖ ^ 2 = ‖z‖ ^ 2 / (8 * σ) := by ring
              rw [neg_div]; linarith
            have hexp_le2 : -(‖z‖ ^ 2 / (4 * σ)) / 2 = -(1 / (8 * σ)) * ‖z‖ ^ 2 := by ring_nf
            have hbrack : |(w x t - w x τ) +
                  (1 / 2 : ℝ) * (2 * w x τ - w (x - z) τ - w (x + z) τ)| *
                Real.exp (-‖z‖ ^ 2 / (4 * σ)) ≤
                (C₁ + (1 / 2 : ℝ) * C₂ * 4 ^ β * C_abs) * σ ^ β *
                  Real.exp (-(1 / (8 * σ)) * ‖z‖ ^ 2) := by
              have ha_tri : |(w x t - w x τ) +
                  (1 / 2 : ℝ) * (2 * w x τ - w (x - z) τ - w (x + z) τ)| ≤
                  C₁ * σ ^ β + (1 / 2 : ℝ) * (C₂ * ‖z‖ ^ (2 * β)) := by
                calc _ ≤ |w x t - w x τ| +
                        |(1 / 2 : ℝ) * (2 * w x τ - w (x - z) τ - w (x + z) τ)| := abs_add_le _ _
                  _ = |w x t - w x τ| +
                        (1 / 2 : ℝ) * |2 * w x τ - w (x - z) τ - w (x + z) τ| := by
                      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
                  _ ≤ C₁ * σ ^ β + (1 / 2 : ℝ) * (C₂ * ‖z‖ ^ (2 * β)) :=
                      add_le_add ht_b (mul_le_mul_of_nonneg_left hxx_b (by positivity))
              calc |(w x t - w x τ) +
                      (1 / 2 : ℝ) * (2 * w x τ - w (x - z) τ - w (x + z) τ)| *
                    Real.exp (-‖z‖ ^ 2 / (4 * σ))
                  ≤ (C₁ * σ ^ β + (1 / 2 : ℝ) * (C₂ * ‖z‖ ^ (2 * β))) *
                      Real.exp (-‖z‖ ^ 2 / (4 * σ)) :=
                    mul_le_mul_of_nonneg_right ha_tri (Real.exp_pos _).le
                _ = C₁ * σ ^ β * Real.exp (-‖z‖ ^ 2 / (4 * σ)) +
                      ((1 / 2 : ℝ) * C₂ * 4 ^ β * σ ^ β) *
                        ((‖z‖ ^ 2 / (4 * σ)) ^ β * Real.exp (-(‖z‖ ^ 2 / (4 * σ)))) := by
                    rw [hz_pow, Real.mul_rpow (by positivity) hdt0.le, neg_div]; ring
                _ ≤ C₁ * σ ^ β * Real.exp (-(1 / (8 * σ)) * ‖z‖ ^ 2) +
                      ((1 / 2 : ℝ) * C₂ * 4 ^ β * σ ^ β) *
                        (C_abs * Real.exp (-(‖z‖ ^ 2 / (4 * σ)) / 2)) :=
                    add_le_add (mul_le_mul_of_nonneg_left hexp_le1 (by positivity))
                      (mul_le_mul_of_nonneg_left (h_abs ha0) (by positivity))
                _ = _ := by rw [hexp_le2]; ring
            have hden_pos : 0 < σ ^ p_exp := Real.rpow_pos_of_pos hdt0 _
            calc |(w x t - w x τ) +
                    (1 / 2 : ℝ) * (2 * w x τ - w (x - z) τ - w (x + z) τ)| *
                  (Real.exp (-‖z‖ ^ 2 / (4 * σ)) / σ ^ p_exp)
                = (|(w x t - w x τ) +
                      (1 / 2 : ℝ) * (2 * w x τ - w (x - z) τ - w (x + z) τ)| *
                    Real.exp (-‖z‖ ^ 2 / (4 * σ))) / σ ^ p_exp := by ring
              _ ≤ ((C₁ + (1 / 2 : ℝ) * C₂ * 4 ^ β * C_abs) * σ ^ β *
                    Real.exp (-(1 / (8 * σ)) * ‖z‖ ^ 2)) / σ ^ p_exp :=
                  div_le_div_of_nonneg_right hbrack hden_pos.le
              _ = ((C₁ + (1 / 2 : ℝ) * C₂ * 4 ^ β * C_abs) *
                    σ ^ (-((n : ℝ) / 2 + 1 + s - β))) *
                    Real.exp (-(1 / (8 * σ)) * ‖z‖ ^ 2) := by
                  rw [Real.rpow_neg hdt0.le]
                  have hpow : σ ^ p_exp = σ ^ β * σ ^ ((n : ℝ) / 2 + 1 + s - β) := by
                    dsimp [p_exp]; rw [← Real.rpow_add hdt0]; congr 1; ring
                  rw [hpow]
                  have hβ_ne : σ ^ β ≠ 0 := (Real.rpow_pos_of_pos hdt0 _).ne'
                  have hrem_ne : σ ^ ((n : ℝ) / 2 + 1 + s - β) ≠ 0 :=
                    (Real.rpow_pos_of_pos hdt0 _).ne'
                  field_simp [hβ_ne, hrem_ne]
          · simp only [Set.indicator_of_notMem hz]
            positivity
        · dsimp only
          have hgauss := integral_gaussian_euclidean n (by positivity : 0 < 1 / (8 * σ)) 0
          rw [integral_const_mul, hgauss]
          have hpi_eq : Real.pi / (1 / (8 * σ)) = (8 * Real.pi) * σ := by field_simp
          rw [hpi_eq, Real.mul_rpow (by positivity) hdt0.le]
          have hmul : (C₁ + (1 / 2 : ℝ) * C₂ * 4 ^ β * C_abs) *
              σ ^ (-((n : ℝ) / 2 + 1 + s - β)) *
              ((8 * Real.pi) ^ ((n : ℝ) / 2) * σ ^ ((n : ℝ) / 2)) =
              C_near * (σ ^ (-((n : ℝ) / 2 + 1 + s - β)) * σ ^ ((n : ℝ) / 2)) := by
            dsimp only [C_near]; ring
          rw [hmul, ← Real.rpow_add hdt0]
          dsimp only [σ]
          ring_nf
          exact le_rfl
      · -- Outer tail part r < ‖x - y‖
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_indicator hB_meas.compl]
        have hdom_tail : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
            |w x t| * K_tail * Real.exp (-(1 / 8 : ℝ) * ‖x - y‖ ^ 2) +
              C_tail_S * S_weight (y, τ)) volume :=
          hG8_int.add (hS_τ'.const_mul C_tail_S)
        refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun y ↦ by
          by_cases hy : y ∈ (Metric.closedBall x r)ᶜ
          · simp only [Set.indicator_of_mem hy]; exact norm_nonneg _
          · simp only [Set.indicator_of_notMem hy]; exact le_rfl) hdom_tail ?_).trans ?_
        · filter_upwards with y
          by_cases hy : y ∈ (Metric.closedBall x r)ᶜ
          · have hker_pos : 0 < Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp :=
              div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hdt0 _)
            simp only [Set.indicator_of_mem hy, Real.norm_eq_abs, fractionalHeatKernel_def,
              abs_mul]
            rw [abs_of_pos hker_pos]
            have hy_gt : r < ‖x - y‖ := by
              have hnot : ¬dist y x ≤ r := by simpa [Metric.mem_closedBall] using hy
              rw [dist_comm, dist_eq_norm] at hnot
              exact lt_of_not_ge hnot
            have hr_sq : r ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith
            have hpre_bound : Real.exp (-(r ^ 2 / (8 * σ))) / σ ^ p_exp ≤ K_tail := by
              have ha0 : 0 ≤ r ^ 2 / (8 * σ) := by positivity
              have hpow_eq : σ ^ (-p_exp) =
                  (8 / r ^ 2) ^ p_exp * (r ^ 2 / (8 * σ)) ^ p_exp := by
                rw [Real.rpow_neg hdt0.le, ← Real.inv_rpow hdt0.le,
                  ← Real.mul_rpow (by positivity) ha0]
                congr 1; field_simp
              calc Real.exp (-(r ^ 2 / (8 * σ))) / σ ^ p_exp
                  = σ ^ (-p_exp) * Real.exp (-(r ^ 2 / (8 * σ))) := by
                    rw [div_eq_mul_inv, ← Real.rpow_neg hdt0.le, mul_comm]
                _ = (8 / r ^ 2) ^ p_exp *
                      ((r ^ 2 / (8 * σ)) ^ p_exp * Real.exp (-(r ^ 2 / (8 * σ)))) := by
                    rw [hpow_eq]; ring
                _ ≤ (8 / r ^ 2) ^ p_exp * (C_tail * Real.exp (-(r ^ 2 / (8 * σ)) / 2)) :=
                    mul_le_mul_of_nonneg_left (h_tail ha0) (by positivity)
                _ ≤ (8 / r ^ 2) ^ p_exp * (C_tail * 1) := by
                    gcongr
                    exact Real.exp_le_one_iff.mpr (by linarith)
                _ = K_tail := by dsimp [K_tail]; ring
            have hkern_split : Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp ≤
                K_tail * Real.exp (-‖x - y‖ ^ 2 / 8) := by
              have hexp_split : Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) ≤
                  Real.exp (-(r ^ 2 / (8 * σ))) * Real.exp (-‖x - y‖ ^ 2 / 8) := by
                rw [← Real.exp_add]
                refine Real.exp_le_exp.mpr ?_
                have h1 : r ^ 2 / (8 * σ) ≤ ‖x - y‖ ^ 2 / (8 * σ) :=
                  div_le_div_of_nonneg_right hr_sq (by positivity)
                have h2 : ‖x - y‖ ^ 2 / 8 ≤ ‖x - y‖ ^ 2 / (8 * σ) :=
                  div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
                have h3 : ‖x - y‖ ^ 2 / (4 * σ) = 2 * (‖x - y‖ ^ 2 / (8 * σ)) := by ring_nf
                rw [neg_div, neg_div]; linarith
              calc Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp
                  ≤ (Real.exp (-(r ^ 2 / (8 * σ))) * Real.exp (-‖x - y‖ ^ 2 / 8)) / σ ^ p_exp :=
                    div_le_div_of_nonneg_right hexp_split (by positivity)
                _ = (Real.exp (-(r ^ 2 / (8 * σ))) / σ ^ p_exp) * Real.exp (-‖x - y‖ ^ 2 / 8) := by
                    ring
                _ ≤ K_tail * Real.exp (-‖x - y‖ ^ 2 / 8) :=
                    mul_le_mul_of_nonneg_right hpre_bound (Real.exp_pos _).le
            have hdiff : |w x t - w y τ| ≤ |w x t| + |w y τ| := abs_sub _ _
            have h1 : |w x t| * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp) ≤
                |w x t| * K_tail * Real.exp (-(1 / 8 : ℝ) * ‖x - y‖ ^ 2) := by
              calc |w x t| * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp)
                  ≤ |w x t| * (K_tail * Real.exp (-‖x - y‖ ^ 2 / 8)) :=
                    mul_le_mul_of_nonneg_left hkern_split (abs_nonneg _)
                _ = |w x t| * K_tail * Real.exp (-(1 / 8 : ℝ) * ‖x - y‖ ^ 2) := by
                    rw [← mul_assoc]; congr 2; ring
            have h2 : |w y τ| * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp) ≤
                C_tail_S * S_weight (y, τ) := by
              have h1_eq : (t + 1) - τ = σ + 1 := by dsimp [σ]; ring
              have hpow1 : 1 + (σ + 1) ^ p_exp ≤ 1 + (2 : ℝ) ^ p_exp := by
                have hle : (σ + 1) ^ p_exp ≤ (2 : ℝ) ^ p_exp :=
                  Real.rpow_le_rpow (by positivity) (by linarith) hp_pos.le
                linarith
              have hden1 : 0 < 1 + (σ + 1) ^ p_exp := by positivity
              have hfrac : 1 ≤ (1 + (2 : ℝ) ^ p_exp) / (1 + (σ + 1) ^ p_exp) :=
                (one_le_div hden1).mpr hpow1
              have hker_y : Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp ≤
                  (K_tail + (3 : ℝ) ^ p_exp) * Real.exp (‖x‖ ^ 2 / 2) *
                    Real.exp (-‖y‖ ^ 2 / (4 * (σ + 1))) := by
                rcases le_or_gt σ (1 / 3 : ℝ) with hσ_small | hσ_large
                · have hexp_split2 : Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) ≤
                      Real.exp (-(r ^ 2 / (8 * σ))) * Real.exp (-‖x - y‖ ^ 2 / (8 * σ)) := by
                    rw [← Real.exp_add]
                    refine Real.exp_le_exp.mpr ?_
                    have h1 : r ^ 2 / (8 * σ) ≤ ‖x - y‖ ^ 2 / (8 * σ) :=
                      div_le_div_of_nonneg_right hr_sq (by positivity)
                    have h3 : ‖x - y‖ ^ 2 / (4 * σ) = 2 * (‖x - y‖ ^ 2 / (8 * σ)) := by ring_nf
                    rw [neg_div, neg_div]; linarith
                  have hexp8s := exp_neg_sub_norm_sq_div_eight_sigma_le x y hdt0 hσ_small
                  calc Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp
                      ≤ (Real.exp (-(r ^ 2 / (8 * σ))) *
                            Real.exp (-‖x - y‖ ^ 2 / (8 * σ))) / σ ^ p_exp :=
                        div_le_div_of_nonneg_right hexp_split2 (by positivity)
                    _ = (Real.exp (-(r ^ 2 / (8 * σ))) / σ ^ p_exp) *
                          Real.exp (-‖x - y‖ ^ 2 / (8 * σ)) := by ring
                    _ ≤ K_tail *
                          (Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-‖y‖ ^ 2 / (4 * (σ + 1)))) :=
                        mul_le_mul hpre_bound hexp8s (Real.exp_pos _).le hK_tail0
                    _ ≤ (K_tail + (3 : ℝ) ^ p_exp) * Real.exp (‖x‖ ^ 2 / 2) *
                          Real.exp (-‖y‖ ^ 2 / (4 * (σ + 1))) := by
                        rw [← mul_assoc]
                        gcongr; linarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 3) p_exp]
                · have hpow_le3 : σ ^ (-p_exp) ≤ (3 : ℝ) ^ p_exp := by
                    rw [Real.rpow_neg hdt0.le, ← Real.inv_rpow hdt0.le]
                    exact Real.rpow_le_rpow (by positivity)
                      ((inv_le_comm₀ hdt0 (by positivity)).mpr (by linarith)) hp_pos.le
                  have hexp4 := exp_neg_sub_norm_sq_div_le x y hdt0
                  have hexp_x : Real.exp (‖x‖ ^ 2 / 4) ≤ Real.exp (‖x‖ ^ 2 / 2) :=
                    Real.exp_le_exp.mpr (by linarith [sq_nonneg ‖x‖])
                  calc Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp
                      = σ ^ (-p_exp) * Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) := by
                        rw [div_eq_mul_inv, ← Real.rpow_neg hdt0.le, mul_comm]
                    _ ≤ (3 : ℝ) ^ p_exp *
                          (Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-‖y‖ ^ 2 / (4 * (σ + 1)))) :=
                        mul_le_mul hpow_le3
                          (hexp4.trans (mul_le_mul_of_nonneg_right hexp_x (Real.exp_pos _).le))
                          (Real.exp_pos _).le (by positivity)
                    _ ≤ (K_tail + (3 : ℝ) ^ p_exp) * Real.exp (‖x‖ ^ 2 / 2) *
                          Real.exp (-‖y‖ ^ 2 / (4 * (σ + 1))) := by
                        rw [← mul_assoc]
                        gcongr; linarith
              dsimp [C_tail_S, S_weight]
              rw [h1_eq]
              have hrew : (K_tail + (3 : ℝ) ^ p_exp) * Real.exp (‖x‖ ^ 2 / 2) *
                  (1 + (2 : ℝ) ^ p_exp) *
                  (|w y τ| * Real.exp (-‖y‖ ^ 2 / (4 * (σ + 1))) / (1 + (σ + 1) ^ p_exp)) =
                  |w y τ| * (((K_tail + (3 : ℝ) ^ p_exp) * Real.exp (‖x‖ ^ 2 / 2) *
                    Real.exp (-‖y‖ ^ 2 / (4 * (σ + 1)))) *
                      ((1 + (2 : ℝ) ^ p_exp) / (1 + (σ + 1) ^ p_exp))) := by ring
              rw [hrew]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact hker_y.trans (le_mul_of_one_le_right (by positivity) hfrac)
            calc |w x t - w y τ| * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp)
                ≤ (|w x t| + |w y τ|) *
                    (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp) :=
                  mul_le_mul_of_nonneg_right hdiff (by positivity)
              _ = |w x t| * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp) +
                    |w y τ| * (Real.exp (-‖x - y‖ ^ 2 / (4 * σ)) / σ ^ p_exp) := by ring
              _ ≤ |w x t| * K_tail * Real.exp (-(1 / 8 : ℝ) * ‖x - y‖ ^ 2) +
                    C_tail_S * S_weight (y, τ) := add_le_add h1 h2
          · simp only [Set.indicator_of_notMem hy]
            exact add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hK_tail0) (Real.exp_pos _).le)
              (mul_nonneg hC_tail_S0 (div_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
                (add_nonneg zero_le_one (Real.rpow_nonneg (by linarith [hτ.2]) _))))
        · change _ ≤ _ + C_tail_S * ∫ y : EuclideanSpace ℝ (Fin n), S_weight (y, τ)
          rw [integral_add hG8_int (hS_τ'.const_mul C_tail_S)]
          exact add_le_add le_rfl (le_of_eq (integral_const_mul C_tail_S _))
  · dsimp only [S_weight]
    simp_rw [div_eq_mul_inv]
    rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine AEStronglyMeasurable.mono_measure ?_ Measure.restrict_le_self
    exact ((hw_meas.measurable_mk.norm.aestronglyMeasurable.congr
      (hw_meas.ae_eq_mk.mono fun _ h ↦ congrArg abs h.symm)).mul
      (Real.measurable_exp.comp
        ((measurable_fst.norm.pow_const 2).neg.mul
          (measurable_inv.comp
            ((measurable_const (a := (4 : ℝ))).mul
              ((measurable_const (a := t + 1)).sub
                (measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ))))))).aestronglyMeasurable)
      |>.mul
      (measurable_inv.comp
        ((measurable_const (a := (1 : ℝ))).add
          (((measurable_const (a := t + 1)).sub
              (measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ))).pow_const
            p_exp))).aestronglyMeasurable

/-- Temporal integrability of the reflected spatial integral
$\tau \mapsto \int_{\Sigma_{\nu,\lambda}} K_{n,s}(x,t;y^{\nu,\lambda},\tau)\,dy$ on $(-\infty, t)$
for $x \in \Sigma_{\nu,\lambda}$ and $s > 0$. -/
theorem integrableOn_fractionalHeatKernel_reflect_Iio (n : ℕ) {s : ℝ} (hs0 : 0 < s)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ leftHalfSpace ν lam) (t : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ ∫ y in leftHalfSpace ν lam,
      fractionalHeatKernel n s x t (reflectAcross ν lam y) τ) (Set.Iio t) := by
  have hH_open : IsOpen (leftHalfSpace ν lam) :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hH_meas : MeasurableSet (leftHalfSpace ν lam) := hH_open.measurableSet
  have hν_sq : inner ℝ ν ν = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hx_lt : inner ℝ x ν < lam := by simpa [leftHalfSpace_def] using hx
  set d : ℝ := lam - inner ℝ x ν
  have hd0 : 0 < d := sub_pos.mpr hx_lt
  have hdist_refl : ∀ y ∈ leftHalfSpace ν lam, d ≤ ‖x - reflectAcross ν lam y‖ := by
    intro y hy
    have hy_lt : inner ℝ y ν < lam := by simpa [leftHalfSpace_def] using hy
    have hinner : d ≤ inner ℝ (reflectAcross ν lam y - x) ν := by
      simp only [reflectAcross_def, inner_sub_left, inner_smul_left,
        RCLike.conj_to_real, hν_sq, mul_one]
      dsimp [d]; linarith
    calc d ≤ |inner ℝ (reflectAcross ν lam y - x) ν| := hinner.trans (le_abs_self _)
      _ ≤ ‖reflectAcross ν lam y - x‖ * ‖ν‖ := abs_real_inner_le_norm _ _
      _ = ‖x - reflectAcross ν lam y‖ := by rw [hν, mul_one, norm_sub_rev]
  have hmeas_t : AEStronglyMeasurable
      (fun τ : ℝ ↦ ∫ y in leftHalfSpace ν lam,
        fractionalHeatKernel n s x t (reflectAcross ν lam y) τ) (volume.restrict (Set.Iio t)) := by
    have hrefl_meas : Measurable (reflectAcross ν lam) :=
      (isometry_reflectAcross hν lam).continuous.measurable
    have hmeas_ker : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        fractionalHeatKernel n s x t (reflectAcross ν lam p.1) p.2) := by
      simp only [fractionalHeatKernel_def]
      simp_rw [div_eq_mul_inv]
      exact (Real.measurable_exp.comp
        (((measurable_const.sub (hrefl_meas.comp measurable_fst)).norm.pow_const 2).neg.mul
          (measurable_inv.comp
            (measurable_const.mul (measurable_const.sub measurable_snd))))).mul
        (measurable_inv.comp
          (((measurable_const (a := t)).sub
              (measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ))).pow_const
            ((n : ℝ) / 2 + 1 + s)))
    exact aestronglyMeasurable_integral_left_of_prod hmeas_ker.aestronglyMeasurable
  have hsplit : Set.Iio t = Set.Iic (t - 1) ∪ Set.Ioo (t - 1) t := by
    ext τ; simp only [mem_Iio, mem_union, mem_Iic, mem_Ioo]
    rcases le_or_gt τ (t - 1) with h1 | h1
    · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ by linarith⟩
    · exact ⟨fun h2 ↦ Or.inr ⟨h1, h2⟩, fun h ↦ by rcases h with h | ⟨_, h2⟩ <;> linarith⟩
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · -- Far past: τ ≤ t - 1
    have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ici (1 : ℝ) = Set.Iic (t - 1) := by
      ext τ; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
    have hint_rpow : IntegrableOn
        (fun τ : ℝ ↦ (4 * Real.pi) ^ ((n : ℝ) / 2) * (t - τ) ^ (-(1 + s)))
        (Set.Iic (t - 1)) := by
      have h_ici : IntegrableOn
          (fun σ : ℝ ↦ (4 * Real.pi) ^ ((n : ℝ) / 2) * σ ^ (-(1 + s))) (Set.Ici (1 : ℝ)) :=
        ((integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1)
          (by norm_num : (0 : ℝ) < 1 / 2)).mono_set
          (Set.Ici_subset_Ioi.mpr (by norm_num : (1 / 2 : ℝ) < 1))).const_mul _
      rw [← hpre]
      exact ((Measure.measurePreserving_sub_left volume t).integrableOn_comp_preimage
        (measurableEmbedding_subLeft t)).mpr h_ici
    refine hint_rpow.mono' (hmeas_t.mono_set (Set.Iic_subset_Iio.mpr (by linarith))) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Iic] with τ hτ
    simp only [mem_Iic] at hτ
    have hτ_lt : τ < t := by linarith
    have hdt : 0 < t - τ := sub_pos.mpr hτ_lt
    have hnonneg : 0 ≤ ∫ y in leftHalfSpace ν lam,
        fractionalHeatKernel n s x t (reflectAcross ν lam y) τ :=
      setIntegral_nonneg hH_meas fun y _ ↦
        (fractionalHeatKernel_pos n s x (reflectAcross ν lam y) hτ_lt).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hK_int_all : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        fractionalHeatKernel n s x t z τ) volume := by
      have ha : 0 < 1 / (4 * (t - τ)) := by positivity
      have h1 := (integrable_gaussian_euclidean n ha x).div_const ((t - τ) ^ ((n : ℝ) / 2 + 1 + s))
      refine h1.congr (Filter.Eventually.of_forall fun z ↦ ?_)
      simp only [fractionalHeatKernel_def, div_eq_mul_inv]; ring_nf
    have hK_int_refl : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        fractionalHeatKernel n s x t (reflectAcross ν lam y) τ) volume :=
      ((measurePreserving_reflectAcross hν lam).integrable_comp_emb
        (measurableEmbedding_reflectAcross hν lam)).mpr hK_int_all
    calc (∫ y in leftHalfSpace ν lam, fractionalHeatKernel n s x t (reflectAcross ν lam y) τ)
        ≤ ∫ y : EuclideanSpace ℝ (Fin n),
            fractionalHeatKernel n s x t (reflectAcross ν lam y) τ :=
          setIntegral_le_integral hK_int_refl
            (Filter.Eventually.of_forall fun y ↦
              (fractionalHeatKernel_pos n s x (reflectAcross ν lam y) hτ_lt).le)
      _ = ∫ z : EuclideanSpace ℝ (Fin n), fractionalHeatKernel n s x t z τ :=
          (measurePreserving_reflectAcross hν lam).integral_comp
            (measurableEmbedding_reflectAcross hν lam)
            (fun z ↦ fractionalHeatKernel n s x t z τ)
      _ = (4 * Real.pi) ^ ((n : ℝ) / 2) * (t - τ) ^ (-(1 + s)) := by
          have ha : 0 < 1 / (4 * (t - τ)) := by positivity
          have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ fractionalHeatKernel n s x t z τ) =
              (fun z ↦ (1 / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
                Real.exp (-(1 / (4 * (t - τ))) * ‖x - z‖ ^ 2)) := by
            ext z; simp only [fractionalHeatKernel_def, div_eq_mul_inv]; ring_nf
          rw [heq, integral_const_mul, integral_gaussian_euclidean n ha x]
          have hpi_eq : Real.pi / (1 / (4 * (t - τ))) = (4 * Real.pi) * (t - τ) := by field_simp
          rw [hpi_eq, Real.mul_rpow (by positivity) hdt.le, Real.rpow_neg hdt.le]
          have hpow : (t - τ) ^ ((n : ℝ) / 2 + 1 + s) =
              (t - τ) ^ ((n : ℝ) / 2) * (t - τ) ^ (1 + s) := by
            rw [← Real.rpow_add hdt]; congr 1; ring
          rw [hpow]
          have h1_ne : (t - τ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
          have h2_ne : (t - τ) ^ (1 + s) ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
          field_simp [h1_ne, h2_ne]
  · -- Near time: τ ∈ (t - 1, t)
    let p_exp : ℝ := (n : ℝ) / 2 + 1 + s
    have hp_pos : 0 < p_exp := by dsimp [p_exp]; positivity
    obtain ⟨C_tail, hC_tail0, h_tail⟩ := rpow_mul_exp_neg_le hp_pos
    set K₀ : ℝ := (8 / d ^ 2) ^ p_exp * C_tail * (8 * Real.pi) ^ ((n : ℝ) / 2)
    have hK₀ : 0 ≤ K₀ := by positivity
    refine (integrableOn_const (C := K₀) (hs := measure_Ioo_lt_top.ne)).mono'
      (hmeas_t.mono_set (fun _ (h : _ ∈ Set.Ioo (t - 1) t) ↦ h.2)) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with τ hτ
    simp only [mem_Ioo] at hτ
    have hdt : 0 < t - τ := sub_pos.mpr hτ.2
    have hdt_lt1 : t - τ < 1 := by linarith [hτ.1]
    set σ : ℝ := t - τ
    have hnonneg : 0 ≤ ∫ y in leftHalfSpace ν lam,
        fractionalHeatKernel n s x t (reflectAcross ν lam y) τ :=
      setIntegral_nonneg hH_meas fun y _ ↦
        (fractionalHeatKernel_pos n s x (reflectAcross ν lam y) hτ.2).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hdom_all : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        ((8 / d ^ 2) ^ p_exp * C_tail) * Real.exp (-(1 / (8 * σ)) * ‖x - z‖ ^ 2)) volume :=
      (integrable_gaussian_euclidean n (by positivity : 0 < 1 / (8 * σ)) x).const_mul _
    have hdom_refl : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((8 / d ^ 2) ^ p_exp * C_tail) *
          Real.exp (-(1 / (8 * σ)) * ‖x - reflectAcross ν lam y‖ ^ 2)) volume :=
      ((measurePreserving_reflectAcross hν lam).integrable_comp_emb
        (measurableEmbedding_reflectAcross hν lam)).mpr hdom_all
    calc (∫ y in leftHalfSpace ν lam, fractionalHeatKernel n s x t (reflectAcross ν lam y) τ)
        ≤ ∫ y in leftHalfSpace ν lam,
            ((8 / d ^ 2) ^ p_exp * C_tail) *
              Real.exp (-(1 / (8 * σ)) * ‖x - reflectAcross ν lam y‖ ^ 2) := by
          refine setIntegral_mono_on (integrableOn_fractionalHeatKernel_reflect s hν lam hx hτ.2)
            hdom_refl.integrableOn hH_meas fun y hy ↦ ?_
          have hd_le := hdist_refl y hy
          have hd_sq : d ^ 2 ≤ ‖x - reflectAcross ν lam y‖ ^ 2 := by nlinarith
          simp only [fractionalHeatKernel_def]
          have hexp_split : Real.exp (-‖x - reflectAcross ν lam y‖ ^ 2 / (4 * σ)) ≤
              Real.exp (-(d ^ 2 / (8 * σ))) *
                Real.exp (-(1 / (8 * σ)) * ‖x - reflectAcross ν lam y‖ ^ 2) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have h1 : d ^ 2 / (8 * σ) ≤ ‖x - reflectAcross ν lam y‖ ^ 2 / (8 * σ) :=
              div_le_div_of_nonneg_right hd_sq (by positivity)
            have h2 : -(1 / (8 * σ)) * ‖x - reflectAcross ν lam y‖ ^ 2 =
                -(‖x - reflectAcross ν lam y‖ ^ 2 / (8 * σ)) := by ring
            have h3 : ‖x - reflectAcross ν lam y‖ ^ 2 / (4 * σ) =
                2 * (‖x - reflectAcross ν lam y‖ ^ 2 / (8 * σ)) := by ring_nf
            rw [neg_div]; linarith
          have ha0 : 0 ≤ d ^ 2 / (8 * σ) := by positivity
          have hpow_eq : σ ^ (-p_exp) = (8 / d ^ 2) ^ p_exp * (d ^ 2 / (8 * σ)) ^ p_exp := by
            rw [Real.rpow_neg hdt.le, ← Real.inv_rpow hdt.le,
              ← Real.mul_rpow (by positivity) ha0]
            congr 1; field_simp
          have hpre_bound : Real.exp (-(d ^ 2 / (8 * σ))) / σ ^ p_exp ≤
              (8 / d ^ 2) ^ p_exp * C_tail := by
            calc Real.exp (-(d ^ 2 / (8 * σ))) / σ ^ p_exp
                = σ ^ (-p_exp) * Real.exp (-(d ^ 2 / (8 * σ))) := by
                  rw [div_eq_mul_inv, ← Real.rpow_neg hdt.le, mul_comm]
              _ = (8 / d ^ 2) ^ p_exp *
                    ((d ^ 2 / (8 * σ)) ^ p_exp * Real.exp (-(d ^ 2 / (8 * σ)))) := by
                  rw [hpow_eq]; ring
              _ ≤ (8 / d ^ 2) ^ p_exp * (C_tail * Real.exp (-(d ^ 2 / (8 * σ)) / 2)) :=
                  mul_le_mul_of_nonneg_left (h_tail ha0) (by positivity)
              _ ≤ (8 / d ^ 2) ^ p_exp * (C_tail * 1) := by
                  gcongr; exact Real.exp_le_one_iff.mpr (by linarith)
              _ = (8 / d ^ 2) ^ p_exp * C_tail := by ring
          calc Real.exp (-‖x - reflectAcross ν lam y‖ ^ 2 / (4 * σ)) / σ ^ p_exp
              ≤ (Real.exp (-(d ^ 2 / (8 * σ))) *
                    Real.exp (-(1 / (8 * σ)) * ‖x - reflectAcross ν lam y‖ ^ 2)) / σ ^ p_exp :=
                div_le_div_of_nonneg_right hexp_split (by positivity)
            _ = (Real.exp (-(d ^ 2 / (8 * σ))) / σ ^ p_exp) *
                  Real.exp (-(1 / (8 * σ)) * ‖x - reflectAcross ν lam y‖ ^ 2) := by ring
            _ ≤ ((8 / d ^ 2) ^ p_exp * C_tail) *
                  Real.exp (-(1 / (8 * σ)) * ‖x - reflectAcross ν lam y‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hpre_bound (Real.exp_pos _).le
      _ ≤ ∫ y : EuclideanSpace ℝ (Fin n),
            ((8 / d ^ 2) ^ p_exp * C_tail) *
              Real.exp (-(1 / (8 * σ)) * ‖x - reflectAcross ν lam y‖ ^ 2) :=
          setIntegral_le_integral hdom_refl (Filter.Eventually.of_forall fun _ ↦ by positivity)
      _ = ∫ z : EuclideanSpace ℝ (Fin n),
            ((8 / d ^ 2) ^ p_exp * C_tail) * Real.exp (-(1 / (8 * σ)) * ‖x - z‖ ^ 2) :=
          (measurePreserving_reflectAcross hν lam).integral_comp
            (measurableEmbedding_reflectAcross hν lam)
            (fun z ↦ ((8 / d ^ 2) ^ p_exp * C_tail) * Real.exp (-(1 / (8 * σ)) * ‖x - z‖ ^ 2))
      _ ≤ K₀ := by
          rw [integral_const_mul, integral_gaussian_euclidean n (by positivity : 0 < 1 / (8 * σ)) x]
          have hpi_eq : Real.pi / (1 / (8 * σ)) = (8 * Real.pi) * σ := by field_simp
          rw [hpi_eq]
          have hrpow_le : ((8 * Real.pi) * σ) ^ ((n : ℝ) / 2) ≤ (8 * Real.pi) ^ ((n : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by positivity)
          dsimp only [K₀]
          exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)

/-- Antisymmetric minimum-point inequality (`\eqref{NRP7}`) for
$w \in C^{2s+\epsilon, s+\epsilon}_{x,t,\mathrm{loc}}(U \times \mathbb{R}) \cap
\mathcal{L}(\mathbb{R}^n \times \mathbb{R})$. -/
theorem fractionalHeatOp_min_le_of_antisymm_slow {n : ℕ} {s ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_loc : IsParabolicHolderLoc n (s + ε) U Set.univ w)
    (hw_slow : IsSlowlyIncreasing n s w)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) volume)
    (hw_anti : ∀ (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ),
      w (reflectAcross ν lam y) τ = -w y τ)
    {x : EuclideanSpace ℝ (Fin n)} (hxU : x ∈ U) (hxH : x ∈ leftHalfSpace ν lam) (t : ℝ)
    (hmin : ∀ y ∈ leftHalfSpace ν lam, ∀ τ ∈ Set.Iio t, w x t ≤ w y τ) :
    fractionalHeatOp n s w x t ≤
      2 * fractionalHeatConst n s * w x t *
        ∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
          fractionalHeatKernel n s x t (reflectAcross ν lam y) τ := by
  obtain ⟨hint_y, hint_t_lhs⟩ :=
    integrable_fractionalHeatIntegrand_of_isSlowlyIncreasing hs0 hs1 hε hU hxU hw_loc hw_slow
      hw_meas t
  have hint_t_rhs := integrableOn_fractionalHeatKernel_reflect_Iio n hs0 hν lam hxH t
  have hH_meas : MeasurableSet (leftHalfSpace ν lam) :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hC_pos := fractionalHeatConst_pos n hs0 hs1
  rw [fractionalHeatOp_def]
  have hstep : (∫ τ in Set.Iio t, ∫ y : EuclideanSpace ℝ (Fin n),
        (w x t - w y τ) * fractionalHeatKernel n s x t y τ) ≤
      (2 * w x t) * ∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
        fractionalHeatKernel n s x t (reflectAcross ν lam y) τ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_ae_restrict hint_t_lhs (hint_t_rhs.const_mul _) ?_
    filter_upwards [hint_y, ae_restrict_mem measurableSet_Iio] with τ hy_int hτ
    rw [spatialIntegral_halfSpace_antisymm s hν lam hw_anti x t τ hy_int]
    have hK_int := integrableOn_fractionalHeatKernel_reflect s hν lam hxH hτ
    have hint1 : IntegrableOn
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          (w x t - w y τ) * fractionalHeatKernel n s x t y τ +
          (w x t + w y τ) * fractionalHeatKernel n s x t (reflectAcross ν lam y) τ)
        (leftHalfSpace ν lam) := by
      refine hy_int.integrableOn.add ?_
      have hcomp_int : Integrable
          ((fun z : EuclideanSpace ℝ (Fin n) ↦
            (w x t - w z τ) * fractionalHeatKernel n s x t z τ) ∘ reflectAcross ν lam) :=
        ((measurePreserving_reflectAcross hν lam).integrable_comp_emb
          (measurableEmbedding_reflectAcross hν lam)).mpr hy_int
      refine hcomp_int.integrableOn.congr_fun (fun y _ ↦ ?_) hH_meas
      simp only [Function.comp_apply, hw_anti]; ring
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint1 (hK_int.const_mul _) hH_meas fun y hy ↦ ?_
    have hdiff_nonpos : w x t - w y τ ≤ 0 := sub_nonpos.mpr (hmin y hy τ hτ)
    have hK_lt := (fractionalHeatKernel_reflectAcross_lt s hν hxH hy hτ).le
    have h1 : (w x t - w y τ) * fractionalHeatKernel n s x t y τ ≤
        (w x t - w y τ) * fractionalHeatKernel n s x t (reflectAcross ν lam y) τ :=
      mul_le_mul_of_nonpos_left hK_lt hdiff_nonpos
    linarith
  calc fractionalHeatConst n s *
        ∫ τ in Set.Iio t, ∫ y : EuclideanSpace ℝ (Fin n),
          (w x t - w y τ) * fractionalHeatKernel n s x t y τ
      ≤ fractionalHeatConst n s *
          ((2 * w x t) * ∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
            fractionalHeatKernel n s x t (reflectAcross ν lam y) τ) :=
        mul_le_mul_of_nonneg_left hstep hC_pos.le
    _ = 2 * fractionalHeatConst n s * w x t *
          ∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
            fractionalHeatKernel n s x t (reflectAcross ν lam y) τ := by ring

/-- Antisymmetric maximum-point inequality (`\eqref{MPUB7}`) for
$w \in C^{2s+\epsilon, s+\epsilon}_{x,t,\mathrm{loc}}(U \times \mathbb{R}) \cap
\mathcal{L}(\mathbb{R}^n \times \mathbb{R})$. -/
theorem fractionalHeatOp_max_ge_of_antisymm_slow {n : ℕ} {s ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_loc : IsParabolicHolderLoc n (s + ε) U Set.univ w)
    (hw_slow : IsSlowlyIncreasing n s w)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) volume)
    (hw_anti : ∀ (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ),
      w (reflectAcross ν lam y) τ = -w y τ)
    {x : EuclideanSpace ℝ (Fin n)} (hxU : x ∈ U) (hxH : x ∈ leftHalfSpace ν lam) (t : ℝ)
    (hmax : ∀ y ∈ leftHalfSpace ν lam, ∀ τ ∈ Set.Iio t, w y τ ≤ w x t) :
    2 * fractionalHeatConst n s * w x t *
      ∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
        fractionalHeatKernel n s x t (reflectAcross ν lam y) τ ≤
      fractionalHeatOp n s w x t := by
  obtain ⟨hint_y, hint_t_lhs⟩ :=
    integrable_fractionalHeatIntegrand_of_isSlowlyIncreasing hs0 hs1 hε hU hxU hw_loc hw_slow
      hw_meas t
  have hint_t_rhs := integrableOn_fractionalHeatKernel_reflect_Iio n hs0 hν lam hxH t
  have hH_meas : MeasurableSet (leftHalfSpace ν lam) :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hC_pos := fractionalHeatConst_pos n hs0 hs1
  rw [fractionalHeatOp_def]
  have hstep : (2 * w x t) * ∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
        fractionalHeatKernel n s x t (reflectAcross ν lam y) τ ≤
      ∫ τ in Set.Iio t, ∫ y : EuclideanSpace ℝ (Fin n),
        (w x t - w y τ) * fractionalHeatKernel n s x t y τ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_ae_restrict (hint_t_rhs.const_mul _) hint_t_lhs ?_
    filter_upwards [hint_y, ae_restrict_mem measurableSet_Iio] with τ hy_int hτ
    rw [spatialIntegral_halfSpace_antisymm s hν lam hw_anti x t τ hy_int]
    have hK_int := integrableOn_fractionalHeatKernel_reflect s hν lam hxH hτ
    have hint1 : IntegrableOn
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          (w x t - w y τ) * fractionalHeatKernel n s x t y τ +
          (w x t + w y τ) * fractionalHeatKernel n s x t (reflectAcross ν lam y) τ)
        (leftHalfSpace ν lam) := by
      refine hy_int.integrableOn.add ?_
      have hcomp_int : Integrable
          ((fun z : EuclideanSpace ℝ (Fin n) ↦
            (w x t - w z τ) * fractionalHeatKernel n s x t z τ) ∘ reflectAcross ν lam) :=
        ((measurePreserving_reflectAcross hν lam).integrable_comp_emb
          (measurableEmbedding_reflectAcross hν lam)).mpr hy_int
      refine hcomp_int.integrableOn.congr_fun (fun y _ ↦ ?_) hH_meas
      simp only [Function.comp_apply, hw_anti]; ring
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hK_int.const_mul _) hint1 hH_meas fun y hy ↦ ?_
    have hdiff_nonneg : 0 ≤ w x t - w y τ := sub_nonneg.mpr (hmax y hy τ hτ)
    have hK_lt := (fractionalHeatKernel_reflectAcross_lt s hν hxH hy hτ).le
    have h1 : (w x t - w y τ) * fractionalHeatKernel n s x t (reflectAcross ν lam y) τ ≤
        (w x t - w y τ) * fractionalHeatKernel n s x t y τ :=
      mul_le_mul_of_nonneg_left hK_lt hdiff_nonneg
    linarith
  calc 2 * fractionalHeatConst n s * w x t *
        ∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
          fractionalHeatKernel n s x t (reflectAcross ν lam y) τ
      = fractionalHeatConst n s *
          ((2 * w x t) * ∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
            fractionalHeatKernel n s x t (reflectAcross ν lam y) τ) := by ring
    _ ≤ fractionalHeatConst n s *
          ∫ τ in Set.Iio t, ∫ y : EuclideanSpace ℝ (Fin n),
            (w x t - w y τ) * fractionalHeatKernel n s x t y τ :=
        mul_le_mul_of_nonneg_left hstep hC_pos.le

/-- Strong zero-propagation identity (`\eqref{NRP9}` / `\eqref{w=0}` / `\eqref{MR12}`) for
$w \in C^{2s+\epsilon, s+\epsilon}_{x,t,\mathrm{loc}}(U \times \mathbb{R}) \cap
\mathcal{L}(\mathbb{R}^n \times \mathbb{R})$. -/
theorem fractionalHeatOp_strict_zero_of_antisymm_slow {n : ℕ} {s ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_loc : IsParabolicHolderLoc n (s + ε) U Set.univ w)
    (hw_slow : IsSlowlyIncreasing n s w)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) volume)
    (hw_anti : ∀ (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ),
      w (reflectAcross ν lam y) τ = -w y τ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀U : x₀ ∈ U) (hx₀H : x₀ ∈ leftHalfSpace ν lam) (t₀ : ℝ)
    (hw_zero_pt : w x₀ t₀ = 0)
    (hw_nonneg : ∀ y ∈ leftHalfSpace ν lam, ∀ τ ∈ Set.Iio t₀, 0 ≤ w y τ)
    (hop_zero : fractionalHeatOp n s w x₀ t₀ = 0) :
    ∀ᵐ τ ∂(volume.restrict (Set.Iio t₀)), ∀ᵐ y ∂(volume.restrict (leftHalfSpace ν lam)),
      w y τ = 0 := by
  obtain ⟨hint_y, hint_t⟩ :=
    integrable_fractionalHeatIntegrand_of_isSlowlyIncreasing hs0 hs1 hε hU hx₀U hw_loc hw_slow
      hw_meas t₀
  have hH_open : IsOpen (leftHalfSpace ν lam) :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hH_meas : MeasurableSet (leftHalfSpace ν lam) := hH_open.measurableSet
  have hC_pos := fractionalHeatConst_pos n hs0 hs1
  have hfold : ∀ᵐ τ ∂(volume.restrict (Set.Iio t₀)),
      -(∫ y : EuclideanSpace ℝ (Fin n),
        (w x₀ t₀ - w y τ) * fractionalHeatKernel n s x₀ t₀ y τ) =
      ∫ y in leftHalfSpace ν lam,
        w y τ * (fractionalHeatKernel n s x₀ t₀ y τ -
          fractionalHeatKernel n s x₀ t₀ (reflectAcross ν lam y) τ) := by
    filter_upwards [hint_y] with τ hy_int
    rw [spatialIntegral_halfSpace_antisymm s hν lam hw_anti x₀ t₀ τ hy_int, ← integral_neg]
    refine setIntegral_congr_fun hH_meas fun y _ ↦ ?_
    rw [hw_zero_pt]
    ring
  have hint_t_neg : IntegrableOn
      (fun τ : ℝ ↦ -(∫ y : EuclideanSpace ℝ (Fin n),
        (w x₀ t₀ - w y τ) * fractionalHeatKernel n s x₀ t₀ y τ)) (Set.Iio t₀) :=
    hint_t.neg
  have hint_pos_t : IntegrableOn
      (fun τ : ℝ ↦ ∫ y in leftHalfSpace ν lam,
        w y τ * (fractionalHeatKernel n s x₀ t₀ y τ -
          fractionalHeatKernel n s x₀ t₀ (reflectAcross ν lam y) τ)) (Set.Iio t₀) :=
    hint_t_neg.congr hfold
  have hnonneg_t : ∀ τ ∈ Set.Iio t₀,
      0 ≤ ∫ y in leftHalfSpace ν lam,
        w y τ * (fractionalHeatKernel n s x₀ t₀ y τ -
          fractionalHeatKernel n s x₀ t₀ (reflectAcross ν lam y) τ) := by
    intro τ hτ
    refine setIntegral_nonneg hH_meas fun y hy ↦ ?_
    exact mul_nonneg (hw_nonneg y hy τ hτ)
      (sub_nonneg.mpr (fractionalHeatKernel_reflectAcross_lt s hν hx₀H hy hτ).le)
  have hint_zero_t : (∫ τ in Set.Iio t₀,
      ∫ y in leftHalfSpace ν lam,
        w y τ * (fractionalHeatKernel n s x₀ t₀ y τ -
          fractionalHeatKernel n s x₀ t₀ (reflectAcross ν lam y) τ)) = 0 := by
    rw [← setIntegral_congr_ae measurableSet_Iio ((ae_restrict_iff' measurableSet_Iio).mp hfold),
      integral_neg]
    rw [fractionalHeatOp_def] at hop_zero
    have h1 : (∫ τ in Set.Iio t₀, ∫ y : EuclideanSpace ℝ (Fin n),
        (w x₀ t₀ - w y τ) * fractionalHeatKernel n s x₀ t₀ y τ) = 0 :=
      (mul_eq_zero.mp hop_zero).resolve_left hC_pos.ne'
    simp [h1]
  have hae_t := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun τ ↦ by
      by_cases hτ : τ ∈ Set.Iio t₀
      · simp [Set.indicator_of_mem hτ, hnonneg_t τ hτ]
      · simp [Set.indicator_of_notMem hτ])
    (hint_pos_t.integrable_indicator measurableSet_Iio)).mp (by
      rw [integral_indicator measurableSet_Iio]; exact hint_zero_t)
  filter_upwards [(ae_restrict_iff' measurableSet_Iio).mpr (hae_t.mono fun _ h _ ↦ h),
    hint_y, ae_restrict_mem measurableSet_Iio] with τ hτ_zero hy_int hτ
  simp only [Pi.zero_apply, Set.indicator_of_mem hτ] at hτ_zero
  have hint_pos_y : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        w y τ * (fractionalHeatKernel n s x₀ t₀ y τ -
          fractionalHeatKernel n s x₀ t₀ (reflectAcross ν lam y) τ)) (leftHalfSpace ν lam) := by
    have heq_y : (fun y : EuclideanSpace ℝ (Fin n) ↦
        w y τ * (fractionalHeatKernel n s x₀ t₀ y τ -
          fractionalHeatKernel n s x₀ t₀ (reflectAcross ν lam y) τ)) =
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          -((w x₀ t₀ - w y τ) * fractionalHeatKernel n s x₀ t₀ y τ +
            (w x₀ t₀ + w y τ) * fractionalHeatKernel n s x₀ t₀ (reflectAcross ν lam y) τ)) := by
      ext y; rw [hw_zero_pt]; ring
    rw [heq_y]
    refine (hy_int.integrableOn.add ?_).neg
    have hcomp_int : Integrable
        ((fun z : EuclideanSpace ℝ (Fin n) ↦
          (w x₀ t₀ - w z τ) * fractionalHeatKernel n s x₀ t₀ z τ) ∘ reflectAcross ν lam) :=
      ((measurePreserving_reflectAcross hν lam).integrable_comp_emb
        (measurableEmbedding_reflectAcross hν lam)).mpr hy_int
    refine hcomp_int.integrableOn.congr_fun (fun y _ ↦ ?_) hH_meas
    simp only [Function.comp_apply, hw_anti]; ring
  have hae_y := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun y ↦ by
      by_cases hy : y ∈ leftHalfSpace ν lam
      · simp [Set.indicator_of_mem hy, mul_nonneg (hw_nonneg y hy τ hτ)
          (sub_nonneg.mpr (fractionalHeatKernel_reflectAcross_lt s hν hx₀H hy hτ).le)]
      · simp [Set.indicator_of_notMem hy])
    (hint_pos_y.integrable_indicator hH_meas)).mp (by
      rw [integral_indicator hH_meas]; exact hτ_zero)
  rw [ae_restrict_iff' hH_meas]
  filter_upwards [hae_y] with y hy_zero hy
  simp only [Pi.zero_apply, Set.indicator_of_mem hy] at hy_zero
  have hker_pos : 0 < fractionalHeatKernel n s x₀ t₀ y τ -
      fractionalHeatKernel n s x₀ t₀ (reflectAcross ν lam y) τ :=
    sub_pos.mpr (fractionalHeatKernel_reflectAcross_lt s hν hx₀H hy hτ)
  exact (mul_eq_zero.mp hy_zero).resolve_right hker_pos.ne'

end

end Papers.arxiv_2306_11554

end
