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

public import Papers.arxiv_2306_11554.ParabolicHolderBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Singular-Integral Well-Definedness and Dominated Convergence for $(\partial_t - \Delta)^s$

This module establishes:
- `Papers.arxiv_2306_11554.integrable_fractionalHeatIntegrand_of_bdd`: spatial integrability
  for every $\tau < t$ and outer temporal integrability on $(-\infty, t)$ for bounded functions
  in $C^{2s+\epsilon, s+\epsilon}_{x,t,\mathrm{loc}}(\Omega \times \mathbb{R})$.
- `Papers.arxiv_2306_11554.fractionalHeatOp_tendsto_of_uniform_bound`: Dominated Convergence
  limit passage $(\partial_t - \Delta)^s u_k(x_k, t_k) \to (\partial_t - \Delta)^s u(x_0, t_0)$
  under local uniform convergence and uniform global and local parabolic bounds.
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
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
  exact integral_congr_ae (hy.mono fun _ hx ↦ hx.symm)

/-- Local parabolic Hölder regularity $C^{2s+\epsilon, s+\epsilon}_{x,t,\mathrm{loc}}$ together with
a global bound implies spatial integrability for every $\tau < t$ and outer temporal
integrability on $(-\infty, t)$ for the singular integral defining
$(\partial_t - \Delta)^s u(x,t)$. -/
theorem integrable_fractionalHeatIntegrand_of_bdd {n : ℕ} {s ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_loc : IsParabolicHolderLoc n (s + ε) U Set.univ u)
    (hu_meas : AEStronglyMeasurable (Function.uncurry u) volume)
    (hu_slice : ∀ τ : ℝ, AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ u y τ) volume)
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ), |u y τ| ≤ M) (t : ℝ) :
    (∀ τ < t, Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (u x t - u y τ) * fractionalHeatKernel n s x t y τ)) ∧
    IntegrableOn (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
      (u x t - u y τ) * fractionalHeatKernel n s x t y τ) (Set.Iio t) := by
  obtain ⟨M, hM0, hM⟩ := hu_bdd
  have hslice : ∀ τ < t, Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (u x t - u y τ) * fractionalHeatKernel n s x t y τ) := by
    intro τ hτ
    have hdt : 0 < t - τ := sub_pos.mpr hτ
    have ha : 0 < 1 / (4 * (t - τ)) := by positivity
    have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (2 * M / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
          Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2)) :=
      (integrable_gaussian_euclidean n ha x).const_mul _
    simp_rw [fractionalHeatKernel_def, div_eq_mul_inv]
    refine hdom.mono' (((aestronglyMeasurable_const.sub (hu_slice τ)).mul
      ((Real.measurable_exp.comp
        (((measurable_const.sub measurable_id).norm.pow_const 2).neg.mul
          (measurable_const (a := (4 * (t - τ))⁻¹)))).mul_const
        ((t - τ) ^ ((n : ℝ) / 2 + 1 + s))⁻¹).aestronglyMeasurable)) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (mul_pos (Real.exp_pos _) (inv_pos.mpr (Real.rpow_pos_of_pos hdt _)))]
    have hdiff : |u x t - u y τ| ≤ 2 * M := by
      calc |u x t - u y τ| ≤ |u x t| + |u y τ| := abs_sub _ _
        _ ≤ M + M := add_le_add (hM x t) (hM y τ)
        _ = 2 * M := by ring
    calc |u x t - u y τ| * (Real.exp (-‖x - y‖ ^ 2 * (4 * (t - τ))⁻¹) *
            ((t - τ) ^ ((n : ℝ) / 2 + 1 + s))⁻¹)
        ≤ (2 * M) * (Real.exp (-‖x - y‖ ^ 2 * (4 * (t - τ))⁻¹) *
            ((t - τ) ^ ((n : ℝ) / 2 + 1 + s))⁻¹) :=
          mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ = (2 * M / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
            Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) := by
          simp only [div_eq_mul_inv]; ring_nf
  refine ⟨hslice, ?_⟩
  obtain ⟨r, hr0, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hu_cyl := hu_loc.1 (Metric.closedBall x r) (isCompact_closedBall x r) hrU
    (Set.Icc (t - r ^ 2) (t + r ^ 2)) isCompact_Icc (subset_univ _)
  obtain ⟨C₁, C₂, hC₁0, hC₂0, hCt, hCxx⟩ :=
    parabolic_second_diff_bound (by positivity : 0 < s + ε) hr0 (sq_pos_of_pos hr0) hu_cyl
  set β : ℝ := min (s + ε) 1
  have hsβ : s < β := lt_min (by linarith) hs1
  have hsplit : Set.Iio t = Set.Iic (t - r ^ 2) ∪ Set.Ioo (t - r ^ 2) t := by
    ext τ; simp only [mem_Iio, mem_union, mem_Iic, mem_Ioo]
    rcases le_or_gt τ (t - r ^ 2) with h1 | h1
    · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ by linarith [sq_pos_of_pos hr0]⟩
    · exact ⟨fun h2 ↦ Or.inr ⟨h1, h2⟩, fun h ↦ by rcases h with h | ⟨_, h2⟩ <;> linarith⟩
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hfar_prod := Integrable.const_mul
        (integrableOn_shifted_kernel_Ici (n := n) hs0 (sq_pos_of_pos hr0)) (2 * M)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ, integrable_prod_iff'] at hfar_prod
    · have h_out := hfar_prod.2
      have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ici (r ^ 2) = Set.Iic (t - r ^ 2) := by
        ext τ; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
      rw [← hpre]
      have hint_pre := ((Measure.measurePreserving_sub_left volume t).integrableOn_comp_preimage
        (measurableEmbedding_subLeft t)).mpr h_out
      rw [hpre] at hint_pre ⊢
      refine hint_pre.mono' ?_ ?_
      · have hmeas_all : AEStronglyMeasurable
            (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
              (u x t - u p.1 p.2) * fractionalHeatKernel n s x t p.1 p.2) volume := by
          simp_rw [fractionalHeatKernel_def, div_eq_mul_inv]
          exact ((aestronglyMeasurable_const.sub hu_meas).mul
            ((Real.measurable_exp.comp
              (((measurable_const.sub measurable_fst).norm.pow_const 2).neg.mul
                (measurable_inv.comp
                  (measurable_const.mul
                    (measurable_const.sub measurable_snd))))).mul
              (measurable_inv.comp
                (((measurable_const (a := t)).sub
                    (measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ))).pow_const
                  ((n : ℝ) / 2 + 1 + s)))).aestronglyMeasurable)
        rw [Measure.volume_eq_prod] at hmeas_all
        exact (aestronglyMeasurable_integral_left_of_prod hmeas_all).restrict
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Iic] with τ hτ
        simp only [mem_Iic] at hτ
        have hτ_lt : τ < t := by linarith [sq_pos_of_pos hr0]
        have hdt : 0 < t - τ := sub_pos.mpr hτ_lt
        have hint_rhs : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
            ‖(2 * M) * (Real.exp (-‖(y, t - τ).1‖ ^ 2 / (4 * (y, t - τ).2)) /
              (y, t - τ).2 ^ ((n : ℝ) / 2 + 1 + s))‖) := by
          have ha : 0 < 1 / (4 * (t - τ)) := by positivity
          have h1 := ((integrable_gaussian_euclidean n ha 0).div_const
            ((t - τ) ^ ((n : ℝ) / 2 + 1 + s))).const_mul (2 * M)
          refine (h1.norm).congr (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only; simp only [div_eq_mul_inv, zero_sub, norm_neg]; congr 3; ring_nf
        refine (norm_integral_le_integral_norm _).trans ?_
        have hshift := Measure.measurePreserving_sub_left volume x
        rw [← hshift.integral_comp (Homeomorph.subLeft x).measurableEmbedding]
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          hint_rhs ?_
        filter_upwards with z
        simp only [fractionalHeatKernel_def, sub_sub_cancel]
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_mul,
          abs_of_pos (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hdt _))]
        have hdiff : |u x t - u (x - z) τ| ≤ 2 * M := by
          calc |u x t - u (x - z) τ| ≤ |u x t| + |u (x - z) τ| := abs_sub _ _
            _ ≤ M + M := add_le_add (hM x t) (hM (x - z) τ)
            _ = 2 * M := by ring
        exact mul_le_mul_of_nonneg_right hdiff (by positivity)
    · simp_rw [div_eq_mul_inv]
      exact (measurable_const.mul ((Real.measurable_exp.comp
        ((measurable_fst.norm.pow_const 2).neg.mul
          (measurable_inv.comp
            (measurable_const.mul
              (measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)))))).mul
        (measurable_inv.comp
          ((measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)).pow_const
            ((n : ℝ) / 2 + 1 + s))))).aestronglyMeasurable
  · obtain ⟨C_abs, hC_abs0, h_abs⟩ := rpow_mul_exp_neg_le (lt_trans hs0 hsβ)
    have hnear_prod := integrableOn_symm_shifted_near (n := n) hs0 hsβ hr0 hC₁0
      (by positivity : 0 ≤ max C₂ (4 * M / r ^ (2 * β)))
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ, integrable_prod_iff'] at hnear_prod
    · have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ioo (0 : ℝ) (r ^ 2) = Set.Ioo (t - r ^ 2) t := by
        ext τ; simp only [mem_preimage, mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith
      rw [← hpre]
      have hint_pre := ((Measure.measurePreserving_sub_left volume t).integrableOn_comp_preimage
        (measurableEmbedding_subLeft t)).mpr hnear_prod.2
      rw [hpre] at hint_pre ⊢
      refine hint_pre.mono' ?_ ?_
      · have hmeas_all : AEStronglyMeasurable
            (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
              (u x t - u p.1 p.2) * fractionalHeatKernel n s x t p.1 p.2) volume := by
          simp_rw [fractionalHeatKernel_def, div_eq_mul_inv]
          exact ((aestronglyMeasurable_const.sub hu_meas).mul
            ((Real.measurable_exp.comp
              (((measurable_const.sub measurable_fst).norm.pow_const 2).neg.mul
                (measurable_inv.comp
                  (measurable_const.mul
                    (measurable_const.sub measurable_snd))))).mul
              (measurable_inv.comp
                (((measurable_const (a := t)).sub
                    (measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ))).pow_const
                  ((n : ℝ) / 2 + 1 + s)))).aestronglyMeasurable)
        rw [Measure.volume_eq_prod] at hmeas_all
        exact (aestronglyMeasurable_integral_left_of_prod hmeas_all).restrict
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with τ hτ
        simp only [mem_Ioo] at hτ
        have hτ_lt : τ < t := hτ.2
        have hdt0 : 0 < t - τ := sub_pos.mpr hτ_lt
        have hint_slice_rhs : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
            ‖(C₁ * (z, t - τ).2 ^ β +
                (1 / 2 : ℝ) * (max C₂ (4 * M / r ^ (2 * β)) * ‖(z, t - τ).1‖ ^ (2 * β))) *
              (Real.exp (-‖(z, t - τ).1‖ ^ 2 / (4 * (z, t - τ).2)) /
                (z, t - τ).2 ^ ((n : ℝ) / 2 + 1 + s))‖) := by
          let σ : ℝ := t - τ
          let C₂' : ℝ := max C₂ (4 * M / r ^ (2 * β))
          let K_dom : ℝ := (C₁ + (1 / 2 : ℝ) * C₂' * 4 ^ β * C_abs) *
            σ ^ (-((n : ℝ) / 2 + 1 + s - β))
          have hC₂'0 : 0 ≤ C₂' := by positivity
          have hdom_z : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
              K_dom * Real.exp (-(1 / (8 * σ)) * ‖0 - z‖ ^ 2)) :=
            (integrable_gaussian_euclidean n (by positivity : 0 < 1 / (8 * σ)) 0).const_mul K_dom
          have hmeas_z : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin n) ↦
              ‖(C₁ * σ ^ β + (1 / 2 : ℝ) * (C₂' * ‖z‖ ^ (2 * β))) *
                (Real.exp (-‖z‖ ^ 2 / (4 * σ)) / σ ^ ((n : ℝ) / 2 + 1 + s))‖) volume := by
            have hc : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦
                ‖(C₁ * σ ^ β + (1 / 2 : ℝ) * (C₂' * ‖z‖ ^ (2 * β))) *
                  (Real.exp (-‖z‖ ^ 2 / (4 * σ)) / σ ^ ((n : ℝ) / 2 + 1 + s))‖) := by
              fun_prop
            exact hc.aestronglyMeasurable
          refine hdom_z.mono' hmeas_z ?_
          filter_upwards with z
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
            Real.norm_of_nonneg (by positivity)]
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
          have ht1 : C₁ * σ ^ β * Real.exp (-‖z‖ ^ 2 / (4 * σ)) ≤
              C₁ * σ ^ β * Real.exp (-(1 / (8 * σ)) * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
          have ht2 : (1 / 2 : ℝ) * (C₂' * ‖z‖ ^ (2 * β)) * Real.exp (-‖z‖ ^ 2 / (4 * σ)) ≤
              (1 / 2 : ℝ) * C₂' * 4 ^ β * C_abs * σ ^ β *
                Real.exp (-(1 / (8 * σ)) * ‖z‖ ^ 2) := by
            calc (1 / 2 : ℝ) * (C₂' * ‖z‖ ^ (2 * β)) * Real.exp (-‖z‖ ^ 2 / (4 * σ))
                = ((1 / 2 : ℝ) * C₂' * 4 ^ β * σ ^ β) *
                    ((‖z‖ ^ 2 / (4 * σ)) ^ β * Real.exp (-(‖z‖ ^ 2 / (4 * σ)))) := by
                  rw [hz_pow, Real.mul_rpow (by positivity) hdt0.le, neg_div]; ring
              _ ≤ ((1 / 2 : ℝ) * C₂' * 4 ^ β * σ ^ β) *
                    (C_abs * Real.exp (-(‖z‖ ^ 2 / (4 * σ)) / 2)) :=
                  mul_le_mul_of_nonneg_left (h_abs ha0) (by positivity)
              _ = (1 / 2 : ℝ) * C₂' * 4 ^ β * C_abs * σ ^ β *
                    Real.exp (-(1 / (8 * σ)) * ‖z‖ ^ 2) := by
                  rw [hexp_le2]; ring
          have hbrack : (C₁ * σ ^ β + (1 / 2 : ℝ) * (C₂' * ‖z‖ ^ (2 * β))) *
              Real.exp (-‖z‖ ^ 2 / (4 * σ)) ≤
              (C₁ + (1 / 2 : ℝ) * C₂' * 4 ^ β * C_abs) * σ ^ β *
                Real.exp (-(1 / (8 * σ)) * ‖z‖ ^ 2) := by
            calc (C₁ * σ ^ β + (1 / 2 : ℝ) * (C₂' * ‖z‖ ^ (2 * β))) *
                    Real.exp (-‖z‖ ^ 2 / (4 * σ))
                = C₁ * σ ^ β * Real.exp (-‖z‖ ^ 2 / (4 * σ)) +
                    (1 / 2 : ℝ) * (C₂' * ‖z‖ ^ (2 * β)) * Real.exp (-‖z‖ ^ 2 / (4 * σ)) := by ring
              _ ≤ C₁ * σ ^ β * Real.exp (-(1 / (8 * σ)) * ‖z‖ ^ 2) +
                    (1 / 2 : ℝ) * C₂' * 4 ^ β * C_abs * σ ^ β *
                      Real.exp (-(1 / (8 * σ)) * ‖z‖ ^ 2) := add_le_add ht1 ht2
              _ = _ := by ring
          have hden_pos : 0 < σ ^ ((n : ℝ) / 2 + 1 + s) := Real.rpow_pos_of_pos hdt0 _
          calc (C₁ * σ ^ β + (1 / 2 : ℝ) * (C₂' * ‖z‖ ^ (2 * β))) *
                  (Real.exp (-‖z‖ ^ 2 / (4 * σ)) / σ ^ ((n : ℝ) / 2 + 1 + s))
              = ((C₁ * σ ^ β + (1 / 2 : ℝ) * (C₂' * ‖z‖ ^ (2 * β))) *
                  Real.exp (-‖z‖ ^ 2 / (4 * σ))) / σ ^ ((n : ℝ) / 2 + 1 + s) := by ring
            _ ≤ ((C₁ + (1 / 2 : ℝ) * C₂' * 4 ^ β * C_abs) * σ ^ β *
                  Real.exp (-(1 / (8 * σ)) * ‖z‖ ^ 2)) / σ ^ ((n : ℝ) / 2 + 1 + s) :=
                div_le_div_of_nonneg_right hbrack hden_pos.le
            _ = K_dom * Real.exp (-(1 / (8 * σ)) * ‖0 - z‖ ^ 2) := by
                simp only [K_dom, zero_sub, norm_neg]
                rw [Real.rpow_neg hdt0.le]
                have hpow : σ ^ ((n : ℝ) / 2 + 1 + s) =
                    σ ^ β * σ ^ ((n : ℝ) / 2 + 1 + s - β) := by
                  rw [← Real.rpow_add hdt0]; congr 1; ring
                rw [hpow]
                have hβ_ne : σ ^ β ≠ 0 := (Real.rpow_pos_of_pos hdt0 _).ne'
                have hrem_ne : σ ^ ((n : ℝ) / 2 + 1 + s - β) ≠ 0 :=
                  (Real.rpow_pos_of_pos hdt0 _).ne'
                dsimp only [σ]
                field_simp [hβ_ne, hrem_ne]
        rw [spatialIntegral_symm_shift s x t τ (hslice τ hτ_lt)]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          hint_slice_rhs ?_
        filter_upwards with z
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_mul,
          abs_of_pos (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hdt0 _))]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hx_mem : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr0.le
        have ht_mem : t ∈ Set.Icc (t - r ^ 2) (t + r ^ 2) :=
          ⟨by linarith [sq_pos_of_pos hr0], by linarith [sq_pos_of_pos hr0]⟩
        have hτ_mem : τ ∈ Set.Icc (t - r ^ 2) (t + r ^ 2) :=
          ⟨by linarith, by linarith [sq_pos_of_pos hr0]⟩
        have ht_bound : |u x t - u x τ| ≤ C₁ * (t - τ) ^ β := by
          have h := hCt x hx_mem t ht_mem τ hτ_mem
          rwa [abs_of_pos hdt0] at h
        have hxx_bound : |2 * u x τ - u (x - z) τ - u (x + z) τ| ≤
            max C₂ (4 * M / r ^ (2 * β)) * ‖z‖ ^ (2 * β) := by
          rcases le_or_gt ‖z‖ r with hzr | hzr
          · have hxp : x + z ∈ Metric.closedBall x r := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hzr
            have hxm : x - z ∈ Metric.closedBall x r := by
              simpa [Metric.mem_closedBall, dist_eq_norm, norm_neg] using hzr
            have h := hCxx x hx_mem z hxp hxm τ hτ_mem
            have heq : |2 * u x τ - u (x - z) τ - u (x + z) τ| =
                |u (x + z) τ + u (x - z) τ - 2 * u x τ| := by
              rw [← abs_neg]; congr 1; ring
            rw [heq]
            exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          · have hr_pow : r ^ (2 * β) ≤ ‖z‖ ^ (2 * β) :=
              Real.rpow_le_rpow hr0.le hzr.le (by positivity)
            have hr_ne : r ^ (2 * β) ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
            have h4M : |2 * u x τ - u (x - z) τ - u (x + z) τ| ≤
                (4 * M / r ^ (2 * β)) * r ^ (2 * β) := by
              have htri1 := abs_sub (2 * u x τ - u (x - z) τ) (u (x + z) τ)
              have htri2 := abs_sub (2 * u x τ) (u (x - z) τ)
              have h2u : |2 * u x τ| = 2 * |u x τ| := by
                rw [abs_mul, abs_of_pos zero_lt_two]
              have hsum : |2 * u x τ - u (x - z) τ - u (x + z) τ| ≤ 4 * M := by
                linarith [hM x τ, hM (x - z) τ, hM (x + z) τ]
              calc |2 * u x τ - u (x - z) τ - u (x + z) τ| ≤ 4 * M := hsum
                _ = (4 * M / r ^ (2 * β)) * r ^ (2 * β) := by field_simp
            exact h4M.trans
              (mul_le_mul (le_max_right _ _) hr_pow (by positivity) (by positivity))
        calc |(u x t - u x τ) + (1 / 2 : ℝ) * (2 * u x τ - u (x - z) τ - u (x + z) τ)|
            ≤ |u x t - u x τ| +
                |(1 / 2 : ℝ) * (2 * u x τ - u (x - z) τ - u (x + z) τ)| := abs_add_le _ _
          _ = |u x t - u x τ| +
                (1 / 2 : ℝ) * |2 * u x τ - u (x - z) τ - u (x + z) τ| := by
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
          _ ≤ C₁ * (t - τ) ^ β +
                (1 / 2 : ℝ) * (max C₂ (4 * M / r ^ (2 * β)) * ‖z‖ ^ (2 * β)) :=
              add_le_add ht_bound (mul_le_mul_of_nonneg_left hxx_bound (by positivity))
    · simp_rw [div_eq_mul_inv]
      exact (((measurable_const.mul
          ((measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)).pow_const β)).add
        (measurable_const.mul (measurable_const.mul (measurable_fst.norm.pow_const (2 * β))))).mul
        ((Real.measurable_exp.comp ((measurable_fst.norm.pow_const 2).neg.mul
          (measurable_inv.comp (measurable_const.mul
            (measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)))))).mul
          (measurable_inv.comp ((measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)).pow_const
            ((n : ℝ) / 2 + 1 + s))))).aestronglyMeasurable

/-! ### Dominated Convergence Stability for $(\partial_t - \Delta)^s$ -/

/-- Dominated Convergence limit theorem for $(\partial_t - \Delta)^s u_k(x_k, t_k)$:
if $u_k \to u$ locally uniformly on compact sets, $u$ is jointly continuous,
$(x_k, t_k) \to (x_0, t_0)$, $u_k$ are uniformly globally bounded by $M$, and $u_k$ satisfy
uniform local parabolic second-difference bounds of order $\beta > s$, then
$(\partial_t - \Delta)^s u_k(x_k, t_k) \to (\partial_t - \Delta)^s u(x_0, t_0)$. -/
theorem fractionalHeatOp_tendsto_of_uniform_bound {n : ℕ} {s β r M C₁ C₂ : ℝ}
    (hs0 : 0 < s) (_hs1 : s < 1) (hsβ : s < β)
    (hr0 : 0 < r) (_hM0 : 0 ≤ M) (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x_seq : ℕ → EuclideanSpace ℝ (Fin n)} {t_seq : ℕ → ℝ}
    (hx_lim : Tendsto x_seq atTop (nhds x₀)) (ht_lim : Tendsto t_seq atTop (nhds t₀))
    {u_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cont : Continuous (Function.uncurry u))
    (hu_unif : ∀ K : Set (EuclideanSpace ℝ (Fin n) × ℝ), IsCompact K →
      TendstoUniformlyOn (fun k (p : EuclideanSpace ℝ (Fin n) × ℝ) ↦ u_seq k p.1 p.2)
        (Function.uncurry u) atTop K)
    (hu_meas : ∀ k : ℕ, AEStronglyMeasurable (Function.uncurry (u_seq k)) volume)
    (hu_slice : ∀ (k : ℕ) (τ : ℝ),
      AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ u_seq k y τ) volume)
    (hu_t : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      AEStronglyMeasurable (fun τ : ℝ ↦ u_seq k x τ) volume)
    (hu_bdd : ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ), |u_seq k y τ| ≤ M)
    (hu_lim_bdd : ∀ (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ), |u y τ| ≤ M)
    (hu_loc : ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) (σ : ℝ),
      ‖z‖ < r → 0 < σ → σ < r ^ 2 →
      |u_seq k (x_seq k) (t_seq k) - u_seq k (x_seq k) (t_seq k - σ)| ≤ C₁ * σ ^ β ∧
      |2 * u_seq k (x_seq k) (t_seq k - σ) - u_seq k (x_seq k - z) (t_seq k - σ) -
        u_seq k (x_seq k + z) (t_seq k - σ)| ≤ C₂ * ‖z‖ ^ (2 * β)) :
    Tendsto (fun k ↦ fractionalHeatOp n s (u_seq k) (x_seq k) (t_seq k)) atTop
      (nhds (fractionalHeatOp n s u x₀ t₀)) := by
  let C₂' : ℝ := max C₂ (4 * M / r ^ (2 * β))
  have hC₂'0 : 0 ≤ C₂' := le_max_of_le_left hC₂0
  let Φ : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ →
      EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun w x t p ↦
      ((w x t - w x (t - p.2)) +
        (1 / 2 : ℝ) * (2 * w x (t - p.2) - w (x - p.1) (t - p.2) - w (x + p.1) (t - p.2))) *
      (Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) / p.2 ^ ((n : ℝ) / 2 + 1 + s))
  let G_dom : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p ↦ if p.2 < r ^ 2 then
      (C₁ * p.2 ^ β + (1 / 2 : ℝ) * (C₂' * ‖p.1‖ ^ (2 * β))) *
        (Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) / p.2 ^ ((n : ℝ) / 2 + 1 + s))
    else
      (2 * M) * (Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) / p.2 ^ ((n : ℝ) / 2 + 1 + s))
  have hΦ_bound : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      (∀ y τ, |w y τ| ≤ M) →
      (∀ z σ, ‖z‖ < r → 0 < σ → σ < r ^ 2 →
        |w x t - w x (t - σ)| ≤ C₁ * σ ^ β ∧
        |2 * w x (t - σ) - w (x - z) (t - σ) - w (x + z) (t - σ)| ≤ C₂ * ‖z‖ ^ (2 * β)) →
      ∀ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Set.Ioi (0 : ℝ),
        ‖Φ w x t p‖ ≤ G_dom p := by
    intro w x t hw_bdd hw_loc p hp
    have hσ0 : 0 < p.2 := hp.2
    simp only [Φ, G_dom]
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hσ0 _))]
    split_ifs with hσ_lt
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rcases lt_or_ge ‖p.1‖ r with hzr | hzr
      · have ht_b : |w x t - w x (t - p.2)| ≤ C₁ * p.2 ^ β :=
          (hw_loc p.1 p.2 hzr hσ0 hσ_lt).1
        have hxx_b : |2 * w x (t - p.2) - w (x - p.1) (t - p.2) - w (x + p.1) (t - p.2)| ≤
            C₂' * ‖p.1‖ ^ (2 * β) :=
          ((hw_loc p.1 p.2 hzr hσ0 hσ_lt).2).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        calc |(w x t - w x (t - p.2)) +
                (1 / 2 : ℝ) * (2 * w x (t - p.2) - w (x - p.1) (t - p.2) - w (x + p.1) (t - p.2))|
            ≤ |w x t - w x (t - p.2)| +
                (1 / 2 : ℝ) *
                  |2 * w x (t - p.2) - w (x - p.1) (t - p.2) - w (x + p.1) (t - p.2)| := by
              calc _ ≤ |w x t - w x (t - p.2)| +
                      |(1 / 2 : ℝ) * (2 * w x (t - p.2) - w (x - p.1) (t - p.2) -
                        w (x + p.1) (t - p.2))| := abs_add_le _ _
                _ = _ := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
          _ ≤ C₁ * p.2 ^ β + (1 / 2 : ℝ) * (C₂' * ‖p.1‖ ^ (2 * β)) :=
              add_le_add ht_b (mul_le_mul_of_nonneg_left hxx_b (by positivity))
      · have hr_pow : r ^ (2 * β) ≤ ‖p.1‖ ^ (2 * β) :=
          Real.rpow_le_rpow hr0.le hzr (mul_nonneg zero_le_two (lt_trans hs0 hsβ).le)
        have hr_ne : r ^ (2 * β) ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
        have h_2m : |(w x t - w x (t - p.2)) +
              (1 / 2 : ℝ) * (2 * w x (t - p.2) - w (x - p.1) (t - p.2) - w (x + p.1) (t - p.2))| ≤
            2 * M := by
          have h1 := abs_sub (w x t - (1 / 2 : ℝ) * w (x - p.1) (t - p.2))
            ((1 / 2 : ℝ) * w (x + p.1) (t - p.2))
          have h2 := abs_sub (w x t) ((1 / 2 : ℝ) * w (x - p.1) (t - p.2))
          have h3 : (w x t - w x (t - p.2)) +
              (1 / 2 : ℝ) * (2 * w x (t - p.2) - w (x - p.1) (t - p.2) - w (x + p.1) (t - p.2)) =
              (w x t - (1 / 2 : ℝ) * w (x - p.1) (t - p.2)) -
                (1 / 2 : ℝ) * w (x + p.1) (t - p.2) := by ring
          rw [h3]
          simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)] at h1 h2
          linarith [hw_bdd x t, hw_bdd (x - p.1) (t - p.2), hw_bdd (x + p.1) (t - p.2)]
        calc |(w x t - w x (t - p.2)) +
                (1 / 2 : ℝ) * (2 * w x (t - p.2) - w (x - p.1) (t - p.2) - w (x + p.1) (t - p.2))|
            ≤ 2 * M := h_2m
          _ = (1 / 2 : ℝ) * ((4 * M / r ^ (2 * β)) * r ^ (2 * β)) := by field_simp; ring
          _ ≤ (1 / 2 : ℝ) * (C₂' * ‖p.1‖ ^ (2 * β)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (le_max_right _ _) hr_pow (Real.rpow_nonneg hr0.le _) hC₂'0)
                (by positivity)
          _ ≤ C₁ * p.2 ^ β + (1 / 2 : ℝ) * (C₂' * ‖p.1‖ ^ (2 * β)) := by
              linarith [mul_nonneg hC₁0 (Real.rpow_nonneg hσ0.le β)]
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h1 := abs_sub (w x t - (1 / 2 : ℝ) * w (x - p.1) (t - p.2))
        ((1 / 2 : ℝ) * w (x + p.1) (t - p.2))
      have h2 := abs_sub (w x t) ((1 / 2 : ℝ) * w (x - p.1) (t - p.2))
      have h3 : (w x t - w x (t - p.2)) +
          (1 / 2 : ℝ) * (2 * w x (t - p.2) - w (x - p.1) (t - p.2) - w (x + p.1) (t - p.2)) =
          (w x t - (1 / 2 : ℝ) * w (x - p.1) (t - p.2)) -
            (1 / 2 : ℝ) * w (x + p.1) (t - p.2) := by ring
      rw [h3]
      simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)] at h1 h2
      linarith [hw_bdd x t, hw_bdd (x - p.1) (t - p.2), hw_bdd (x + p.1) (t - p.2)]
  have hG_int : IntegrableOn G_dom
      ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Set.Ioi (0 : ℝ)) := by
    have hsplit : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Set.Ioi (0 : ℝ) =
        (Set.univ ×ˢ Set.Ioo (0 : ℝ) (r ^ 2)) ∪ (Set.univ ×ˢ Set.Ici (r ^ 2)) := by
      ext p; simp only [mem_prod, mem_univ, true_and, mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      rcases lt_or_ge p.2 (r ^ 2) with h1 | h1
      · exact ⟨fun h0 ↦ Or.inl ⟨h0, h1⟩, fun h ↦ by rcases h with ⟨h0, _⟩ | h2 <;> linarith⟩
      · exact ⟨fun _ ↦ Or.inr h1, fun _ ↦ lt_of_lt_of_le (sq_pos_of_pos hr0) h1⟩
    rw [hsplit]
    have hfar_int : IntegrableOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          (2 * M) * (Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) / p.2 ^ ((n : ℝ) / 2 + 1 + s)))
        (Set.univ ×ˢ Set.Ici (r ^ 2)) :=
      Integrable.const_mul
        (integrableOn_shifted_kernel_Ici (n := n) hs0 (sq_pos_of_pos hr0)) (2 * M)
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_symm_shifted_near (n := n) hs0 hsβ hr0 hC₁0 hC₂'0).congr_fun
        (fun p hp ↦ ?_) (MeasurableSet.prod MeasurableSet.univ measurableSet_Ioo)
      simp only [G_dom, hp.2.2, ↓reduceIte]
    · refine hfar_int.congr_fun
        (fun p hp ↦ ?_) (MeasurableSet.prod MeasurableSet.univ measurableSet_Ici)
      simp only [G_dom, not_lt.mpr hp.2, ↓reduceIte]
  have hΦ_meas : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      AEStronglyMeasurable (Function.uncurry w) volume →
      AEStronglyMeasurable (fun τ : ℝ ↦ w x τ) volume →
      AEStronglyMeasurable (Φ w x t)
        (volume.restrict ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Set.Ioi (0 : ℝ))) := by
    intro w x t hw_m hw_t
    have hm1 : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ w x (t - p.2)) volume := by
      rw [Measure.volume_eq_prod]
      exact (hw_t.comp_measurePreserving
        (Measure.measurePreserving_sub_left volume t)).comp_snd
    have hm2 : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ w (x - p.1) (t - p.2)) volume := by
      rw [Measure.volume_eq_prod] at hw_m ⊢
      exact hw_m.comp_measurePreserving
        ((Measure.measurePreserving_sub_left volume x).prod
          (Measure.measurePreserving_sub_left volume t))
    have hm3 : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ w (x + p.1) (t - p.2)) volume := by
      rw [Measure.volume_eq_prod] at hw_m ⊢
      exact hw_m.comp_measurePreserving
        ((measurePreserving_add_left volume x).prod
          (Measure.measurePreserving_sub_left volume t))
    have hker_m : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) / p.2 ^ ((n : ℝ) / 2 + 1 + s)) := by
      simp_rw [div_eq_mul_inv]
      exact (Real.measurable_exp.comp
        ((measurable_fst.norm.pow_const 2).neg.mul
          (measurable_inv.comp
            (measurable_const.mul
              (measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)))))).mul
        (measurable_inv.comp
          ((measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)).pow_const
            ((n : ℝ) / 2 + 1 + s)))
    exact (((aestronglyMeasurable_const.sub hm1).add
      (aestronglyMeasurable_const.mul
        (((aestronglyMeasurable_const.mul hm1).sub hm2).sub hm3))).mul
      hker_m.aestronglyMeasurable).restrict
  have h_rewrite : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      AEStronglyMeasurable (Function.uncurry w) volume →
      (∀ τ : ℝ, AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ w y τ) volume) →
      AEStronglyMeasurable (fun τ : ℝ ↦ w x τ) volume →
      (∀ y τ, |w y τ| ≤ M) →
      (∀ z σ, ‖z‖ < r → 0 < σ → σ < r ^ 2 →
        |w x t - w x (t - σ)| ≤ C₁ * σ ^ β ∧
        |2 * w x (t - σ) - w (x - z) (t - σ) - w (x + z) (t - σ)| ≤ C₂ * ‖z‖ ^ (2 * β)) →
      (∫ τ in Set.Iio t, ∫ y : EuclideanSpace ℝ (Fin n),
        (w x t - w y τ) * fractionalHeatKernel n s x t y τ) =
      ∫ p : EuclideanSpace ℝ (Fin n) × ℝ in Set.univ ×ˢ Set.Ioi (0 : ℝ), Φ w x t p := by
    intro w x t hw_m hw_sl hw_t hw_bdd hw_loc
    have hΦ_int : IntegrableOn (Φ w x t)
        ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Set.Ioi (0 : ℝ)) :=
      hG_int.mono' (hΦ_meas w x t hw_m hw_t)
        (by filter_upwards [ae_restrict_mem
              (MeasurableSet.prod MeasurableSet.univ measurableSet_Ioi)] with p hp
            exact hΦ_bound w x t hw_bdd hw_loc p hp)
    have hpre : (fun σ : ℝ ↦ t - σ) ⁻¹' Set.Iio t = Set.Ioi (0 : ℝ) := by
      ext σ; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith
    rw [← hpre, ← (Measure.measurePreserving_sub_left volume t).setIntegral_preimage_emb
      (measurableEmbedding_subLeft t), hpre]
    have h_inner : ∀ σ ∈ Set.Ioi (0 : ℝ),
        (∫ y : EuclideanSpace ℝ (Fin n),
          (w x t - w y (t - σ)) * fractionalHeatKernel n s x t y (t - σ)) =
        ∫ z : EuclideanSpace ℝ (Fin n), Φ w x t (z, σ) := by
      intro σ hσ
      simp only [mem_Ioi] at hσ
      have hslice_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          (w x t - w y (t - σ)) * fractionalHeatKernel n s x t y (t - σ)) := by
        have ha : 0 < 1 / (4 * σ) := by positivity
        have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
            (2 * M / σ ^ ((n : ℝ) / 2 + 1 + s)) *
              Real.exp (-(1 / (4 * σ)) * ‖x - y‖ ^ 2)) :=
          (integrable_gaussian_euclidean n ha x).const_mul _
        simp_rw [fractionalHeatKernel_def, sub_sub_cancel, div_eq_mul_inv]
        refine hdom.mono' (((aestronglyMeasurable_const.sub (hw_sl (t - σ))).mul
          ((Real.measurable_exp.comp
            (((measurable_const.sub measurable_id).norm.pow_const 2).neg.mul
              (measurable_const (a := (4 * σ)⁻¹)))).mul_const
            (σ ^ ((n : ℝ) / 2 + 1 + s))⁻¹).aestronglyMeasurable)) ?_
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (mul_pos (Real.exp_pos _) (inv_pos.mpr (Real.rpow_pos_of_pos hσ _)))]
        have hdiff : |w x t - w y (t - σ)| ≤ 2 * M := by
          calc |w x t - w y (t - σ)| ≤ |w x t| + |w y (t - σ)| := abs_sub _ _
            _ ≤ M + M := add_le_add (hw_bdd x t) (hw_bdd y (t - σ))
            _ = 2 * M := by ring
        calc |w x t - w y (t - σ)| * (Real.exp (-‖x - y‖ ^ 2 * (4 * σ)⁻¹) *
                (σ ^ ((n : ℝ) / 2 + 1 + s))⁻¹)
            ≤ (2 * M) * (Real.exp (-‖x - y‖ ^ 2 * (4 * σ)⁻¹) *
                (σ ^ ((n : ℝ) / 2 + 1 + s))⁻¹) :=
              mul_le_mul_of_nonneg_right hdiff (by positivity)
          _ = (2 * M / σ ^ ((n : ℝ) / 2 + 1 + s)) * Real.exp (-(1 / (4 * σ)) * ‖x - y‖ ^ 2) := by
              simp only [div_eq_mul_inv]; ring_nf
      simpa [Φ, sub_sub_cancel] using spatialIntegral_symm_shift s x t (t - σ) hslice_int
    rw [setIntegral_congr_fun measurableSet_Ioi h_inner]
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      at hΦ_int
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod_symm _ hΦ_int]
  have hu_lim_slice :
      ∀ τ : ℝ, AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ u y τ) volume :=
    fun τ ↦ (hu_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hu_lim_t : AEStronglyMeasurable (fun τ : ℝ ↦ u x₀ τ) volume :=
    (hu_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have h_eval_lim : ∀ (y_seq : ℕ → EuclideanSpace ℝ (Fin n)) (τ_seq : ℕ → ℝ)
      (y₀ : EuclideanSpace ℝ (Fin n)) (τ₀ : ℝ),
      Tendsto y_seq atTop (nhds y₀) → Tendsto τ_seq atTop (nhds τ₀) →
      Tendsto (fun k ↦ u_seq k (y_seq k) (τ_seq k)) atTop (nhds (u y₀ τ₀)) := by
    intro y_seq τ_seq y₀ τ₀ hy_l hτ_l
    have hK_comp : IsCompact (Metric.closedBall (y₀, τ₀) 1) := isCompact_closedBall (y₀, τ₀) 1
    have h_ev : ∀ᶠ k in atTop, (y_seq k, τ_seq k) ∈ Metric.closedBall (y₀, τ₀) 1 :=
      (hy_l.prodMk_nhds hτ_l).eventually (Metric.closedBall_mem_nhds (y₀, τ₀) zero_lt_one)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 := Metric.tendstoUniformlyOn_iff.mp (hu_unif _ hK_comp) (ε / 2) (half_pos hε)
    have h2 := Metric.tendsto_atTop.mp
      (hu_cont.continuousAt.tendsto.comp (hy_l.prodMk_nhds hτ_l)) (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h1
    obtain ⟨N₂, hN₂⟩ := h2
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp h_ev
    refine ⟨max N₁ (max N₂ N₃), fun k hk ↦ ?_⟩
    have hk1 : N₁ ≤ k := le_of_max_le_left hk
    have hk2 : N₂ ≤ k := le_of_max_le_left (le_of_max_le_right hk)
    have hk3 : N₃ ≤ k := le_of_max_le_right (le_of_max_le_right hk)
    have hd1 : dist (u_seq k (y_seq k) (τ_seq k)) (u (y_seq k) (τ_seq k)) < ε / 2 := by
      rw [dist_comm]; exact hN₁ k hk1 (y_seq k, τ_seq k) (hN₃ k hk3)
    have hd2 : dist (u (y_seq k) (τ_seq k)) (u y₀ τ₀) < ε / 2 := hN₂ k hk2
    calc dist (u_seq k (y_seq k) (τ_seq k)) (u y₀ τ₀)
        ≤ dist (u_seq k (y_seq k) (τ_seq k)) (u (y_seq k) (τ_seq k)) +
            dist (u (y_seq k) (τ_seq k)) (u y₀ τ₀) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hd1 hd2
      _ = ε := add_halves ε
  have hu_lim_loc : ∀ z σ, ‖z‖ < r → 0 < σ → σ < r ^ 2 →
      |u x₀ t₀ - u x₀ (t₀ - σ)| ≤ C₁ * σ ^ β ∧
      |2 * u x₀ (t₀ - σ) - u (x₀ - z) (t₀ - σ) - u (x₀ + z) (t₀ - σ)| ≤ C₂ * ‖z‖ ^ (2 * β) := by
    intro z σ hzr hσ0 hσ_lt
    refine ⟨?_, ?_⟩
    · have h1 := h_eval_lim x_seq t_seq x₀ t₀ hx_lim ht_lim
      have h2 := h_eval_lim x_seq (fun k ↦ t_seq k - σ) x₀ (t₀ - σ) hx_lim (ht_lim.sub_const σ)
      exact le_of_tendsto' (h1.sub h2).abs fun k ↦ (hu_loc k z σ hzr hσ0 hσ_lt).1
    · have h1 := h_eval_lim x_seq (fun k ↦ t_seq k - σ) x₀ (t₀ - σ) hx_lim (ht_lim.sub_const σ)
      have h2 := h_eval_lim (fun k ↦ x_seq k - z) (fun k ↦ t_seq k - σ) (x₀ - z) (t₀ - σ)
        (hx_lim.sub_const z) (ht_lim.sub_const σ)
      have h3 := h_eval_lim (fun k ↦ x_seq k + z) (fun k ↦ t_seq k - σ) (x₀ + z) (t₀ - σ)
        (hx_lim.add_const z) (ht_lim.sub_const σ)
      exact le_of_tendsto' (((tendsto_const_nhds.mul h1).sub h2).sub h3).abs
        fun k ↦ (hu_loc k z σ hzr hσ0 hσ_lt).2
  have h_dom_conv : Tendsto
      (fun k ↦ ∫ p : EuclideanSpace ℝ (Fin n) × ℝ in Set.univ ×ˢ Set.Ioi (0 : ℝ),
        Φ (u_seq k) (x_seq k) (t_seq k) p)
      atTop
      (nhds (∫ p : EuclideanSpace ℝ (Fin n) × ℝ in Set.univ ×ˢ Set.Ioi (0 : ℝ), Φ u x₀ t₀ p)) := by
    refine tendsto_integral_of_dominated_convergence G_dom
      (fun k ↦ hΦ_meas (u_seq k) (x_seq k) (t_seq k) (hu_meas k) (hu_t k (x_seq k))) hG_int ?_ ?_
    · intro k
      filter_upwards [ae_restrict_mem
        (MeasurableSet.prod MeasurableSet.univ measurableSet_Ioi)] with p hp
      exact hΦ_bound (u_seq k) (x_seq k) (t_seq k) (hu_bdd k) (hu_loc k) p hp
    · filter_upwards [ae_restrict_mem
        (MeasurableSet.prod MeasurableSet.univ measurableSet_Ioi)] with p _
      have h1 := h_eval_lim x_seq t_seq x₀ t₀ hx_lim ht_lim
      have h2 := h_eval_lim x_seq (fun k ↦ t_seq k - p.2) x₀ (t₀ - p.2)
        hx_lim (ht_lim.sub_const p.2)
      have h3 := h_eval_lim (fun k ↦ x_seq k - p.1) (fun k ↦ t_seq k - p.2) (x₀ - p.1) (t₀ - p.2)
        (hx_lim.sub_const p.1) (ht_lim.sub_const p.2)
      have h4 := h_eval_lim (fun k ↦ x_seq k + p.1) (fun k ↦ t_seq k - p.2) (x₀ + p.1) (t₀ - p.2)
        (hx_lim.add_const p.1) (ht_lim.sub_const p.2)
      exact (((h1.sub h2).add
        (tendsto_const_nhds.mul (((tendsto_const_nhds.mul h2).sub h3).sub h4))).mul_const _)
  simp_rw [fractionalHeatOp_def,
    h_rewrite _ _ _ (hu_meas _) (hu_slice _) (hu_t _ _) (hu_bdd _) (hu_loc _)]
  rw [h_rewrite u x₀ t₀ hu_cont.aestronglyMeasurable hu_lim_slice hu_lim_t hu_lim_bdd hu_lim_loc]
  exact h_dom_conv.const_mul (fractionalHeatConst n s)

end

end Papers.arxiv_2306_11554

end
