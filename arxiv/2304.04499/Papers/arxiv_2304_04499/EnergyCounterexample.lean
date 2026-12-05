module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariia O. Savchenko, Igor I. Skrypnik,
   Yevgeniia A. Yevgenieva, "A note on the weak Harnack inequality for unbounded minimizers of
   elliptic functionals with generalized Orlicz growth", arXiv:2304.04499,
   https://arxiv.org/abs/2304.04499, DOI: https://doi.org/10.1007/s10231-025-01553-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04499.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable

/-! # Section 2.2 Counterexample: Necessity of Upper and Lower `Φ` Bounds

Formalizes the 1D counterexample for the unguarded Lemma 2.2 `(2.3)` claim in
Savchenko–Skrypnik–Yevgenieva (`arXiv:2304.04499`):
- `lem2_2_counterexample_unbounded`: under `(Φ)` alone (without `0 < Φ^-` and `Φ^+ < ∞`), even in
  dimension `n = 1` a nonnegative function `u ∈ DG^-_Φ(Ω)` on `Ω = B_1(0)` can satisfy
  `Φ^-_{B_r(0)}(m / r) = 0` while `|∇(u - m)_-|^p ∉ L^1(B_{r/2}(0))`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_04499

open MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped InnerProductSpace Topology Gradient

private lemma rpow_neg_two_thirds_integrableOn_ball :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) => |x.ofLp 0| ^ (-(2 / 3 : ℝ)))
      (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) volume := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (PiLp.volume_preserving_ofLp (Fin 1))
  have hball : ball (0 : EuclideanSpace ℝ (Fin 1)) 1 = e ⁻¹' Ioo (-1) 1 := by
    ext x
    simp [e, mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_lt]
  have hint_pos : IntegrableOn (fun t : ℝ => |t| ^ (-(2 / 3 : ℝ))) (Ioo 0 1) volume := by
    refine ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      (by norm_num : (-1 : ℝ) < -(2 / 3))).congr_fun (fun t ht => ?_) measurableSet_Ioo
    rw [abs_of_pos ht.1]
  have hint_neg : IntegrableOn (fun t : ℝ => |t| ^ (-(2 / 3 : ℝ))) (Ioo (-1) 0) volume := by
    have hmap : MeasurePreserving (fun t : ℝ => -t) volume volume := Measure.measurePreserving_neg _
    have hcomp := (hmap.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr
      hint_pos
    have hpre : (fun t : ℝ => -t) ⁻¹' Ioo 0 1 = Ioo (-1) 0 := by
      ext t; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun t _ => by simp) measurableSet_Ioo
  have hint_Ioo : IntegrableOn (fun t : ℝ => |t| ^ (-(2 / 3 : ℝ))) (Ioo (-1) 1) volume := by
    have h0 : Ioo (-1 : ℝ) 1 =ᵐ[volume] Ioo (-1) 0 ∪ Ioo 0 1 := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (t := ({0} : Set ℝ)) (fun t ht => ?_)
          (measure_singleton (0 : ℝ)),
        measure_mono_null (t := (∅ : Set ℝ)) (fun t ht => ?_) measure_empty⟩
      · rcases lt_trichotomy t 0 with h | rfl | h
        · exact absurd (Or.inl ⟨ht.1.1, h⟩) ht.2
        · simp
        · exact absurd (Or.inr ⟨h, ht.1.2⟩) ht.2
      · rcases ht.1 with h | h <;>
          exact absurd ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩ ht.2
    exact (hint_neg.union hint_pos).congr_set_ae h0
  rw [hball]
  exact (he_mp.integrableOn_comp_preimage e.measurableEmbedding).mpr hint_Ioo

private lemma deriv_counterex_value (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => 3 + 3 * if 0 ≤ s then s ^ (1 / 3 : ℝ) else -((-s) ^ (1 / 3 : ℝ)))
      (|t| ^ (-(2 / 3 : ℝ))) t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hsub : (fun s : ℝ =>
        3 + 3 * if 0 ≤ s then s ^ (1 / 3 : ℝ) else -((-s) ^ (1 / 3 : ℝ))) =ᶠ[𝓝 t]
        fun s : ℝ => 3 - 3 * (-s) ^ (1 / 3 : ℝ) := by
      filter_upwards [Iio_mem_nhds hneg] with s hs
      simp [not_le.mpr hs]; ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ hsub
    have hd : HasDerivAt (fun y : ℝ => (-y) ^ (1 / 3 : ℝ))
        ((1 / 3 : ℝ) * (-t) ^ ((1 / 3 : ℝ) - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl (neg_pos.mpr hneg).ne')).comp t
        (hasDerivAt_neg t)
    convert (hasDerivAt_const t (3 : ℝ)).sub (hd.const_mul (3 : ℝ)) using 1
    rw [abs_of_neg hneg, show (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) by norm_num]; ring
  · have hsub : (fun s : ℝ =>
        3 + 3 * if 0 ≤ s then s ^ (1 / 3 : ℝ) else -((-s) ^ (1 / 3 : ℝ))) =ᶠ[𝓝 t]
        fun s : ℝ => 3 + 3 * s ^ (1 / 3 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hpos] with s hs
      simp [hs.le]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hsub
    have hd : HasDerivAt (fun y : ℝ => y ^ (1 / 3 : ℝ))
        ((1 / 3 : ℝ) * t ^ ((1 / 3 : ℝ) - 1)) t :=
      Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hpos.ne')
    convert (hasDerivAt_const t (3 : ℝ)).add (hd.const_mul (3 : ℝ)) using 1
    rw [abs_of_pos hpos, show (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) by norm_num]; ring

private lemma continuous_counterex_value :
    Continuous (fun t : ℝ => 3 + 3 * if 0 ≤ t then t ^ (1 / 3 : ℝ) else -((-t) ^ (1 / 3 : ℝ))) := by
  have h1 : ContinuousOn (fun t : ℝ => 3 + 3 * t ^ (1 / 3 : ℝ)) (Ici 0) :=
    continuous_const.continuousOn.add (continuous_const.continuousOn.mul
      (continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).continuousOn)
  have h2 : ContinuousOn (fun t : ℝ => 3 + -(3 * (-t) ^ (1 / 3 : ℝ))) (Iic 0) :=
    continuous_const.continuousOn.add ((continuous_const.mul
      (continuous_neg.rpow_const (fun _ => Or.inr (by norm_num)))).neg).continuousOn
  have hgl := ContinuousOn.union_of_isClosed (f := fun t : ℝ =>
      3 + 3 * if 0 ≤ t then t ^ (1 / 3 : ℝ) else -((-t) ^ (1 / 3 : ℝ)))
    (fun t (ht : 0 ≤ t) => (h1 t ht).congr (fun s (hs : 0 ≤ s) => by simp [hs]) (by simp [ht]))
    (fun t (ht : t ≤ 0) => (h2 t ht).congr (fun s (hs : s ≤ 0) => by
      rcases eq_or_lt_of_le hs with rfl | hlt
      · simp
      · simp [not_le.mpr hlt, mul_neg]) (by
        rcases eq_or_lt_of_le ht with rfl | hlt
        · simp
        · simp [not_le.mpr hlt, mul_neg]))
    isClosed_Ici isClosed_Iic
  simpa [Ici_union_Iic, continuousOn_univ] using hgl

private lemma dg_minus_of_1d_counterex
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 1))) = ball 0 1)
    {Φ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (hΦ_eq : ∀ x v, Φ x v = (if x.ofLp 0 = 0 then 1 else |x.ofLp 0| ^ (2 / 3 : ℝ)) * v ^ (2 : ℝ))
    {u : W1p volume Ω 1}
    (hu_val : W1p.value u =ᵐ[volume.restrict (Ω : Set _)] fun x =>
      3 + 3 * if 0 ≤ x.ofLp 0 then (x.ofLp 0) ^ (1 / 3 : ℝ) else -((-x.ofLp 0) ^ (1 / 3 : ℝ)))
    (hu_grad : W1p.gradient u =ᵐ[volume.restrict (Ω : Set _)] fun x =>
      (|x.ofLp 0| ^ (-(2 / 3 : ℝ))) • EuclideanSpace.single (0 : Fin 1) 1)
    (hu_mem : MemW1Phi Φ Ω u) :
    ∃ c > 0, IsDeGiorgiMinus Φ Ω c 3 u := by
  obtain ⟨c₀, hc₀, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin 1))
  refine ⟨4 * (2 * c₀ + 1) ^ 2 + 1, by positivity,
    (isDeGiorgiMinus_iff _ _ _ _ _).mpr
      ⟨(memW1Phi_iff _ _ _).mp hu_mem, by positivity, by norm_num, ?_⟩⟩
  intro x₀ r hr hb k σ hσ
  let r₁ := r * (1 - σ); let r₂ := r * (1 - σ / 2)
  have hr₁ : 0 ≤ r₁ := mul_nonneg hr.le (sub_nonneg.mpr hσ.2.le)
  have hr₁₂ : r₁ < r₂ := mul_lt_mul_of_pos_left (by linarith [hσ.1]) hr
  have hr₂r : r₂ < r := mul_lt_of_lt_one_right hr (by linarith [hσ.1])
  obtain ⟨η, hη_cd, hη_rng, hη_one, hη_tsupp, hη_grad, _⟩ := hcut x₀ hr₁ hr₁₂
  have hη_mem : ∀ x, η x ∈ Icc (0 : ℝ) 1 := fun x => hη_rng (mem_range_self x)
  have hr₂_sub : closedBall x₀ r₂ ⊆ ball x₀ r := closedBall_subset_ball hr₂r
  have hbr_sub : ball x₀ r ⊆ (Ω : Set _) := (ball_subset_ball (by linarith)).trans hb
  have hη_tsΩ : tsupport η ⊆ (Ω : Set _) := hη_tsupp.trans (hr₂_sub.trans hbr_sub)
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => (η x) ^ 2
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := hη_cd.pow 2
  have hg_ts : tsupport g ⊆ tsupport η :=
    closure_minimal (fun x hx => subset_tsupport η fun h0 => hx (by simp [g, h0]))
      (isClosed_tsupport η)
  have hg_cpt : HasCompactSupport g :=
    (isCompact_closedBall x₀ r₂).of_isClosed_subset (isClosed_tsupport g) (hg_ts.trans hη_tsupp)
  have hg_lip : ∃ L, LipschitzWith L g := by
    obtain ⟨M, -, -, hMg⟩ := (hg_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hg_cpt
    refine ⟨Real.toNNReal M, lipschitzWith_of_nnNorm_fderiv_le (hg_cd.differentiable (by simp))
      fun x => ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm,
      Real.coe_toNNReal M ((norm_nonneg (∇ g 0)).trans (hMg 0)),
      show ‖fderiv ℝ g x‖ = ‖∇ g x‖ by rw [_root_.gradient, LinearIsometryEquiv.norm_map]]
    exact hMg x
  obtain ⟨L, hg_lip⟩ := hg_lip
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isFiniteMeasure_restrict.mpr (hΩ ▸ measure_ball_lt_top.ne)
  let v : W1p volume Ω 1 := W1p.posPart ENNReal.one_ne_top (W1p.const k - u)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hibp := W1p.setIntegral_lineDeriv_mul_value_eq_neg ENNReal.one_ne_top v hg_lip hg_cpt
    (hg_ts.trans hη_tsΩ) e₀
  have hsub_val : W1p.value (W1p.const k - u : W1p volume Ω 1) =ᵐ[volume.restrict (Ω : Set _)]
      fun x => k - W1p.value u x := by
    have h0 : ⇑(W1p.value (W1p.const k : W1p volume Ω 1)) =ᵐ[volume.restrict (Ω : Set _)]
        fun _ => k := by
      rw [W1p.value_const]; exact Lp.coeFn_const 1 _ k
    filter_upwards [W1p.value_sub_ae (W1p.const k : W1p volume Ω 1) u, h0] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2]
  have hv_val : W1p.value v =ᵐ[volume.restrict (Ω : Set _)]
      fun x => max (k - W1p.value u x) 0 := by
    filter_upwards [Lp.coeFn_posPart (W1p.value (W1p.const k - u : W1p volume Ω 1)), hsub_val]
      with x hx1 hx2
    dsimp only [v]
    rw [W1p.value_posPart, hx1, hx2]
  have hv_grad : W1p.gradient v =ᵐ[volume.restrict (Ω : Set _)]
      {x | W1p.value u x < k}.indicator (fun x => -W1p.gradient u x) := by
    have hg_sub : W1p.gradient (W1p.const k - u : W1p volume Ω 1) =ᵐ[volume.restrict (Ω : Set _)]
        fun x => -W1p.gradient u x := by
      rw [W1p.gradient_sub, W1p.gradient_const, zero_sub]
      exact Lp.coeFn_neg (W1p.gradient u)
    filter_upwards [W1p.gradient_posPart_ae (mu := volume) (Omega := Ω) ENNReal.one_ne_top
      (W1p.const k - u), hsub_val, hg_sub] with x hx1 hx2 hx3
    rw [hx1]
    by_cases hlt : W1p.value u x < k
    · have hp : 0 < W1p.value (W1p.const k - u : W1p volume Ω 1) x := by linarith
      simp only [mem_ofPred_eq, hlt, indicator_of_mem, hp, hx3]
    · have hp : ¬ (0 < W1p.value (W1p.const k - u : W1p volume Ω 1) x) := by linarith
      simp only [mem_ofPred_eq, hlt, not_false_eq_true, indicator_of_notMem, hp]
  have hx0_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))), x.ofLp 0 ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (t := ({(0 : EuclideanSpace ℝ (Fin 1))} : Set _)) (fun x hx => ?_)
      (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton 0)) bot_le)
    simp only [mem_ofPred_eq, not_not] at hx
    ext i; fin_cases i; exact hx
  have hg_ld (x : EuclideanSpace ℝ (Fin 1)) :
      lineDeriv ℝ g x e₀ = 2 * η x * ⟪∇ η x, e₀⟫_ℝ := by
    have hfd : HasFDerivAt g ((2 * η x) • fderiv ℝ η x) x := by
      have hηd := (hη_cd.differentiable (by simp) x).hasFDerivAt
      simpa [g, two_mul] using hηd.pow 2
    rw [hfd.differentiableAt.lineDeriv_eq_fderiv, hfd.fderiv, smul_apply,
      smul_eq_mul, ← innerSL_apply_apply]
    simp [_root_.gradient]
  have hlt_m : MeasurableSet {x | W1p.value u x < k} :=
    measurableSet_lt (Lp.stronglyMeasurable (W1p.value u)).measurable measurable_const
  have hrhs_ae : (fun x => - (g x * ⟪W1p.gradient v x, e₀⟫_ℝ)) =ᵐ[volume.restrict (Ω : Set _)]
      {x | W1p.value u x < k}.indicator (fun x => g x * Φ x ‖W1p.gradient u x‖) := by
    filter_upwards [hv_grad, hu_grad, hx0_ae] with x hvg hug hx0
    by_cases hlt : W1p.value u x < k
    · rw [hvg, indicator_of_mem (show x ∈ {y | W1p.value u y < k} from hlt),
        indicator_of_mem (show x ∈ {y | W1p.value u y < k} from hlt),
        hug, inner_neg_left, mul_neg, neg_neg, real_inner_smul_left,
        show ⟪e₀, e₀⟫_ℝ = 1 by simp [e₀], mul_one, norm_smul, he₀, mul_one,
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hΦ_eq]
      simp only [hx0, ite_false]
      have hxp : 0 < |x.ofLp 0| := abs_pos.mpr hx0
      congr 1
      rw [← Real.rpow_mul hxp.le, ← Real.rpow_add hxp]
      norm_num
    · simp [hvg, hlt]
  have hrhs_eq : - ∫ x in (Ω : Set _), g x * ⟪W1p.gradient v x, e₀⟫_ℝ ∂volume =
      ∫ x in ball x₀ r ∩ {x | W1p.value u x < k}, g x * Φ x ‖W1p.gradient u x‖ ∂volume := by
    have hind_eq :
        {x | W1p.value u x < k}.indicator (fun x => g x * Φ x ‖W1p.gradient u x‖) =
        (ball x₀ r ∩ {x | W1p.value u x < k}).indicator
          (fun x => g x * Φ x ‖W1p.gradient u x‖) := by
      ext x
      by_cases hxs : x ∈ ball x₀ r
      · by_cases hxk : W1p.value u x < k <;> simp [hxs, hxk]
      · have hη0 : η x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hxs (hr₂_sub (hη_tsupp h))
        simp [hxs, g, hη0]
    rw [← integral_neg, integral_congr_ae hrhs_ae, hind_eq,
      integral_indicator (measurableSet_ball.inter hlt_m),
      Measure.restrict_restrict (measurableSet_ball.inter hlt_m),
      inter_eq_left.mpr (inter_subset_left.trans hbr_sub)]
  have hint_gΦ : IntegrableOn (fun x => g x * Φ x ‖W1p.gradient u x‖)
      (ball x₀ r ∩ {x | W1p.value u x < k}) volume := by
    refine (((memW1Phi_iff _ _ _).mp hu_mem).mono_set
      (inter_subset_left.trans hbr_sub)).bdd_mul (c := 1)
      (hg_cd.continuous.aestronglyMeasurable.restrict) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hη_mem x).1 (hη_mem x).2
  let M_grad := (2 * c₀ + 1) / (σ * r)
  have hη_grad_bd (x : EuclideanSpace ℝ (Fin 1)) : ‖∇ η x‖ ≤ M_grad := by
    refine (hη_grad x).trans ?_
    dsimp only [M_grad, r₁, r₂]
    have hsr : 0 < σ * r := mul_pos hσ.1 hr
    rw [show r * (1 - σ / 2) - r * (1 - σ) = σ * r / 2 by ring, div_div_eq_mul_div, mul_comm c₀ 2]
    exact div_le_div_of_nonneg_right (by linarith) hsr.le
  have hint_phi_rhs : IntegrableOn (fun x => Φ x (max (k - W1p.value u x) 0 / r))
      (ball x₀ r ∩ {x | W1p.value u x < k}) volume := by
    have hm_u : Measurable (W1p.value u : EuclideanSpace ℝ (Fin 1) → ℝ) :=
      (Lp.stronglyMeasurable (W1p.value u)).measurable
    have hm0 : Measurable (fun x : EuclideanSpace ℝ (Fin 1) => x.ofLp 0) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable
    have hwm : Measurable (fun x : EuclideanSpace ℝ (Fin 1) =>
        if x.ofLp 0 = 0 then 1 else |x.ofLp 0| ^ (2 / 3 : ℝ)) :=
      Measurable.ite (hm0 (measurableSet_singleton (0 : ℝ))) measurable_const
        ((continuous_abs.measurable.comp hm0).pow_const _)
    have haes : AEStronglyMeasurable (fun x => Φ x (max (k - W1p.value u x) 0 / r))
        (volume.restrict (ball x₀ r ∩ {x | W1p.value u x < k})) := by
      simp_rw [hΦ_eq]
      exact (hwm.mul ((((measurable_const.sub hm_u).max measurable_const).div_const r).pow_const
        2)).aestronglyMeasurable
    have hbd_val : ∀ᵐ x ∂volume.restrict (ball x₀ r ∩ {x | W1p.value u x < k}),
        ‖Φ x (max (k - W1p.value u x) 0 / r)‖ ≤ ((|k| + 6) / r) ^ (2 : ℝ) := by
      have hu_res := ae_restrict_of_ae_restrict_of_subset
        (s := ball x₀ r ∩ {x | W1p.value u x < k}) (inter_subset_left.trans hbr_sub) hu_val
      filter_upwards [hu_res, ae_restrict_mem (measurableSet_ball.inter hlt_m)] with x hxu ⟨hxb, _⟩
      have hx1 : |x.ofLp 0| < 1 := by
        have hxΩ : x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := hΩ ▸ hbr_sub hxb
        simpa [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using hxΩ
      have hxu_abs : |W1p.value u x| ≤ 6 := by
        rw [hxu]
        have hrp : |if 0 ≤ x.ofLp 0 then x.ofLp 0 ^ (1 / 3 : ℝ)
            else -((-x.ofLp 0) ^ (1 / 3 : ℝ))| ≤ 1 := by
          split_ifs with hp
          · rw [abs_of_nonneg (Real.rpow_nonneg hp _)]
            exact Real.rpow_le_one hp (le_of_lt (by linarith [abs_lt.mp hx1])) (by norm_num)
          · rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
            exact Real.rpow_le_one (by linarith) (le_of_lt (by linarith [abs_lt.mp hx1]))
              (by norm_num)
        linarith [abs_add_le 3 (3 * if 0 ≤ x.ofLp 0 then x.ofLp 0 ^ (1 / 3 : ℝ)
          else -((-x.ofLp 0) ^ (1 / 3 : ℝ))), abs_mul 3 (if 0 ≤ x.ofLp 0 then
          x.ofLp 0 ^ (1 / 3 : ℝ) else -((-x.ofLp 0) ^ (1 / 3 : ℝ)))]
      have hw_le : (if x.ofLp 0 = 0 then 1 else |x.ofLp 0| ^ (2 / 3 : ℝ)) ≤ 1 := by
        split_ifs
        · exact le_rfl
        · exact Real.rpow_le_one (abs_nonneg _) hx1.le (by norm_num)
      have hw_nn : 0 ≤ (if x.ofLp 0 = 0 then (1 : ℝ) else |x.ofLp 0| ^ (2 / 3 : ℝ)) := by
        split_ifs <;> positivity
      have hmax_le : max (k - W1p.value u x) 0 / r ≤ (|k| + 6) / r :=
        div_le_div_of_nonneg_right (max_le (by linarith [le_abs_self k, neg_le_abs (W1p.value u x)])
          (by positivity)) hr.le
      rw [hΦ_eq, Real.norm_of_nonneg (mul_nonneg hw_nn
        (Real.rpow_nonneg (div_nonneg (le_max_right _ _) hr.le) _))]
      calc (if x.ofLp 0 = 0 then 1 else |x.ofLp 0| ^ (2 / 3 : ℝ)) *
              (max (k - W1p.value u x) 0 / r) ^ (2 : ℝ)
          ≤ 1 * ((|k| + 6) / r) ^ (2 : ℝ) := by gcongr
        _ = _ := one_mul _
    exact IntegrableOn.of_bound ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top)
      haes _ hbd_val
  have hlhs_le : ∫ x in (Ω : Set _), lineDeriv ℝ g x e₀ * W1p.value v x ∂volume ≤
      (1 / 2 : ℝ) * ∫ x in ball x₀ r ∩ {x | W1p.value u x < k},
          g x * Φ x ‖W1p.gradient u x‖ ∂volume +
        2 * M_grad ^ 2 * r ^ 2 * ∫ x in ball x₀ r ∩ {x | W1p.value u x < k},
          Φ x (max (k - W1p.value u x) 0 / r) ∂volume := by
    let S := ball x₀ r ∩ {x | W1p.value u x < k}
    have hsupp : ∫ x in (Ω : Set _), lineDeriv ℝ g x e₀ * W1p.value v x ∂volume =
        ∫ x in S, lineDeriv ℝ g x e₀ * max (k - W1p.value u x) 0 ∂volume := by
      have hae : (fun x => lineDeriv ℝ g x e₀ * W1p.value v x) =ᵐ[volume.restrict (Ω : Set _)]
          S.indicator (fun x => lineDeriv ℝ g x e₀ * max (k - W1p.value u x) 0) := by
        filter_upwards [hv_val] with x hxv
        by_cases hxS : x ∈ S
        · rw [indicator_of_mem hxS, hxv]
        · rw [indicator_of_notMem hxS]
          rcases not_and_or.mp hxS with hxb | hxk
          · have hxts : x ∉ tsupport g := fun h => hxb (hr₂_sub (hη_tsupp (hg_ts h)))
            simp [lineDeriv_of_notMem_tsupport hxts]
          · simp only [mem_ofPred_eq, not_lt] at hxk
            rw [hxv, max_eq_right (sub_nonpos.mpr hxk), mul_zero]
      rw [integral_congr_ae hae, integral_indicator (measurableSet_ball.inter hlt_m),
        Measure.restrict_restrict (measurableSet_ball.inter hlt_m),
        inter_eq_left.mpr (inter_subset_left.trans hbr_sub)]
    have hint_lhs : IntegrableOn (fun x => lineDeriv ℝ g x e₀ * max (k - W1p.value u x) 0)
        S volume := by
      have hint_v := W1p.integrable_lineDeriv_mul_value v hg_lip hg_cpt e₀
      refine Integrable.congr (hint_v.mono_measure
        (Measure.restrict_mono (inter_subset_left.trans hbr_sub) le_rfl)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (inter_subset_left.trans hbr_sub)
        hv_val] with x hxv
      rw [hxv]
    have hpt : ∀ᵐ x ∂volume.restrict S,
        lineDeriv ℝ g x e₀ * max (k - W1p.value u x) 0 ≤
          (1 / 2 : ℝ) * (g x * Φ x ‖W1p.gradient u x‖) +
          2 * M_grad ^ 2 * r ^ 2 * Φ x (max (k - W1p.value u x) 0 / r) := by
      have hx0_S := ae_restrict_of_ae_restrict_of_subset (s := S)
        (inter_subset_left.trans hbr_sub) hx0_ae
      have hg_S := ae_restrict_of_ae_restrict_of_subset (s := S)
        (inter_subset_left.trans hbr_sub) hu_grad
      filter_upwards [hx0_S, hg_S] with x hx0 hug
      let m := max (k - W1p.value u x) 0
      have hm_nn : 0 ≤ m := le_max_right _ _
      have hη_nn : 0 ≤ η x := (hη_mem x).1
      have hxp : 0 < |x.ofLp 0| := abs_pos.mpr hx0
      let a := |x.ofLp 0| ^ (1 / 3 : ℝ)
      have ha_pos : 0 < a := Real.rpow_pos_of_pos hxp _
      have ha2 : a ^ 2 = |x.ofLp 0| ^ (2 / 3 : ℝ) := by
        dsimp only [a]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxp.le]; norm_num
      have hgrad_n : ‖W1p.gradient u x‖ = a ^ (-2 : ℝ) := by
        rw [hug, norm_smul, he₀, mul_one, Real.norm_of_nonneg (Real.rpow_nonneg hxp.le _)]
        dsimp only [a]; rw [← Real.rpow_mul hxp.le]; norm_num
      have hΦ_grad : Φ x ‖W1p.gradient u x‖ = a⁻¹ ^ 2 := by
        rw [hΦ_eq]; simp only [hx0, ite_false]
        rw [← ha2, hgrad_n, ← Real.rpow_mul ha_pos.le, ← Real.rpow_natCast a 2,
          ← Real.rpow_add ha_pos, inv_pow, ← Real.rpow_neg_one, ← Real.rpow_natCast a 2,
          ← Real.rpow_mul ha_pos.le]
        norm_num
      have hΦ_m : r ^ 2 * Φ x (m / r) = a ^ 2 * m ^ 2 := by
        rw [hΦ_eq]; simp only [hx0, ite_false]
        rw [← ha2, Real.rpow_two, div_pow]; field_simp [hr.ne']
      have hld_bd : lineDeriv ℝ g x e₀ ≤ 2 * η x * M_grad := by
        rw [hg_ld]
        have hcs : ⟪∇ η x, e₀⟫_ℝ ≤ M_grad :=
          (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by
            simpa [he₀] using hη_grad_bd x))
        have h1 : 0 ≤ 2 * η x := mul_nonneg zero_le_two hη_nn
        exact mul_le_mul_of_nonneg_left hcs h1
      have hsq : 2 * η x * M_grad * m ≤ (1 / 2 : ℝ) * ((η x) ^ 2 * a⁻¹ ^ 2) +
          2 * M_grad ^ 2 * (a ^ 2 * m ^ 2) := by
        have hpos_sq := sq_nonneg (η x * a⁻¹ - 2 * M_grad * m * a)
        have hcancel : a⁻¹ * a = 1 := inv_mul_cancel₀ ha_pos.ne'
        have hid : (η x * a⁻¹ - 2 * M_grad * m * a) ^ 2 =
            (η x) ^ 2 * a⁻¹ ^ 2 - 4 * η x * M_grad * m + 4 * M_grad ^ 2 * (a ^ 2 * m ^ 2) := by
          rw [show (η x * a⁻¹ - 2 * M_grad * m * a) ^ 2 =
            (η x) ^ 2 * a⁻¹ ^ 2 - 4 * η x * M_grad * m * (a⁻¹ * a) +
              4 * M_grad ^ 2 * (a ^ 2 * m ^ 2) by ring, hcancel, mul_one]
        linarith
      calc lineDeriv ℝ g x e₀ * m
          ≤ (2 * η x * M_grad) * m := mul_le_mul_of_nonneg_right hld_bd hm_nn
        _ ≤ (1 / 2 : ℝ) * ((η x) ^ 2 * a⁻¹ ^ 2) + 2 * M_grad ^ 2 * (a ^ 2 * m ^ 2) := hsq
        _ = (1 / 2 : ℝ) * (g x * Φ x ‖W1p.gradient u x‖) +
            2 * M_grad ^ 2 * r ^ 2 * Φ x (max (k - W1p.value u x) 0 / r) := by
          rw [hΦ_grad, show 2 * M_grad ^ 2 * (a ^ 2 * m ^ 2) =
            2 * M_grad ^ 2 * (r ^ 2 * Φ x (m / r)) by rw [hΦ_m]]; simp [g, m]; ring
    rw [hsupp]
    refine (integral_mono_ae hint_lhs ((hint_gΦ.const_mul (1 / 2)).add
      (hint_phi_rhs.const_mul (2 * M_grad ^ 2 * r ^ 2))) hpt).trans_eq ?_
    dsimp only [S, Pi.add_apply]
    rw [integral_add (hint_gΦ.const_mul (1 / 2)) (hint_phi_rhs.const_mul (2 * M_grad ^ 2 * r ^ 2)),
      integral_const_mul, integral_const_mul]
  have hmain : ∫ x in ball x₀ r ∩ {x | W1p.value u x < k},
      g x * Φ x ‖W1p.gradient u x‖ ∂volume ≤
      4 * M_grad ^ 2 * r ^ 2 * ∫ x in ball x₀ r ∩ {x | W1p.value u x < k},
        Φ x (max (k - W1p.value u x) 0 / r) ∂volume := by
    linarith only [hibp, hrhs_eq, hlhs_le]
  have hleft_sub : ∫ x in ball x₀ r₁ ∩ {x | W1p.value u x < k}, Φ x ‖W1p.gradient u x‖ ∂volume ≤
      ∫ x in ball x₀ r ∩ {x | W1p.value u x < k}, g x * Φ x ‖W1p.gradient u x‖ ∂volume := by
    have hΦ_nonneg : ∀ x ∈ (Ω : Set _), 0 ≤ Φ x ‖W1p.gradient u x‖ := fun x _ => by
      rw [hΦ_eq]
      refine mul_nonneg ?_ (by positivity)
      split_ifs <;> positivity
    have hleft_eq : ∫ x in ball x₀ r₁ ∩ {x | W1p.value u x < k}, Φ x ‖W1p.gradient u x‖ ∂volume =
        ∫ x in ball x₀ r₁ ∩ {x | W1p.value u x < k},
          g x * Φ x ‖W1p.gradient u x‖ ∂volume := by
      refine setIntegral_congr_fun (measurableSet_ball.inter hlt_m) fun x hx => ?_
      have h1 : η x = 1 := hη_one (ball_subset_closedBall hx.1)
      simp [g, h1]
    rw [hleft_eq]
    refine setIntegral_mono_set hint_gΦ ?_
      (inter_subset_inter_left {x | W1p.value u x < k}
        (ball_subset_ball (mul_le_of_le_one_right hr.le (sub_le_self 1 hσ.1.le)))).eventuallySubset
    filter_upwards [ae_restrict_mem (measurableSet_ball.inter hlt_m)] with x hx
    exact mul_nonneg (sq_nonneg _) (hΦ_nonneg x (hbr_sub hx.1))
  have hconst_le : 4 * M_grad ^ 2 * r ^ 2 ≤ (4 * (2 * c₀ + 1) ^ 2 + 1) / σ ^ (3 : ℝ) := by
    have h2 : 4 * M_grad ^ 2 * r ^ 2 = 4 * (2 * c₀ + 1) ^ 2 / σ ^ 2 := by
      dsimp only [M_grad]; field_simp [hr.ne', hσ.1.ne']
    rw [h2, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpow : σ ^ 3 ≤ σ ^ 2 := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
      exact mul_le_of_le_one_right (sq_nonneg _) hσ.2.le
    exact (div_le_div_of_nonneg_left (by positivity) (pow_pos hσ.1 3) hpow).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_pos hσ.1 3).le)
  have hrhs_nn : 0 ≤ ∫ x in ball x₀ r ∩ {x | W1p.value u x < k},
      Φ x (max (k - W1p.value u x) 0 / r) ∂volume := by
    refine integral_nonneg fun x => ?_
    rw [hΦ_eq]
    exact mul_nonneg (by split_ifs <;> positivity) (by positivity)
  exact (hleft_sub.trans hmain).trans (mul_le_mul_of_nonneg_right hconst_le hrhs_nn)

/-- **Counterexample for Lemma 2.2 `(2.3)`**: under `(Φ)` alone (without `0 < Φ^-` and `Φ^+ < ∞`),
even in dimension `n = 1` a nonnegative function `u ∈ DG^-_Φ(Ω)` on `Ω = B_1(0)` can have
`Φ^-_{B_r(0)}(m / r) = 0` and `|∇(u - m)_-|^p = |x|^{-1} ∉ L^1(B_{r/2}(0))`. -/
theorem lem2_2_counterexample_unbounded :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 1))) (Φ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (c : ℝ) (u : W1p volume Ω 1),
      (Ω : Set (EuclideanSpace ℝ (Fin 1))) = ball 0 1 ∧
      IsGenOrliczGrowth Φ Ω (3 / 2) 3 ∧
      IsDeGiorgiMinus Φ Ω c 3 u ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x) ∧
      ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 32) ⊆ ball 0 (1 / 32) ∧
      ball (0 : EuclideanSpace ℝ (Fin 1)) (8 * (1 / 32)) ⊆ (Ω : Set _) ∧
      phiInf Φ (ball 0 (1 / 32)) (5 / (1 / 32)) = 0 ∧
      ¬ IntegrableOn (fun x => ‖W1p.gradient u x‖ ^ (3 / 2 : ℝ))
          (ball 0 ((1 / 32) * (1 - 1 / 2)) ∩ {x | W1p.value u x < 5}) volume := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ball 0 1, isOpen_ball⟩
  let w : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x => if x.ofLp 0 = 0 then 1 else |x.ofLp 0| ^ (2 / 3 : ℝ)
  let Φ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x v => w x * v ^ (2 : ℝ)
  have hw_pos : ∀ x, 0 < w x := fun x => by
    dsimp only [w]; split_ifs with h
    · exact zero_lt_one
    · exact Real.rpow_pos_of_pos (abs_pos.mpr h) _
  have hw_meas : Measurable w := by
    have hm0 : Measurable (fun x : EuclideanSpace ℝ (Fin 1) => x.ofLp 0) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable
    exact Measurable.ite (hm0 (measurableSet_singleton (0 : ℝ))) measurable_const
      ((continuous_abs.measurable.comp hm0).pow_const _)
  have hΦ : IsGenOrliczGrowth Φ Ω (3 / 2) 3 :=
    { hp := by norm_num
      hpq := by norm_num
      meas := fun v _ => (hw_meas.mul_const (v ^ (2 : ℝ))).aestronglyMeasurable
      nonneg := fun x _ v hv => mul_nonneg (hw_pos x).le (Real.rpow_nonneg hv 2)
      zero_eq := fun x _ => by simp [Φ]
      pos_of_pos := fun x _ v hv => mul_pos (hw_pos x) (Real.rpow_pos_of_pos hv 2)
      mono := fun x _ _ hv _ _ hvw => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hv hvw (by norm_num)) (hw_pos x).le
      growth := fun x _ v w' hv hvw => by
        have hvw1 : 1 ≤ w' / v := (one_le_div hv).2 hvw
        have hratio : Φ x w' / Φ x v = (w' / v) ^ (2 : ℝ) := by
          dsimp only [Φ]
          rw [Real.div_rpow (hv.le.trans hvw) hv.le]
          field_simp [(hw_pos x).ne', (Real.rpow_pos_of_pos hv 2).ne']
        rw [hratio]
        exact ⟨Real.rpow_le_rpow_of_exponent_le hvw1 (by norm_num),
          Real.rpow_le_rpow_of_exponent_le hvw1 (by norm_num)⟩ }
  let f : ℝ → ℝ := fun t => 3 + 3 * if 0 ≤ t then t ^ (1 / 3 : ℝ) else -((-t) ^ (1 / 3 : ℝ))
  let uf : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => f (x.ofLp 0)
  let D : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    fun x => (|x.ofLp 0| ^ (-(2 / 3 : ℝ))) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hf_cont : Continuous f := continuous_counterex_value
  have huf_cont : Continuous uf :=
    hf_cont.comp (PiLp.continuous_apply 2 (fun _ => ℝ) 0)
  have huf_bd : ∀ x ∈ (Ω : Set _), ‖uf x‖ ≤ 6 := fun x hx => by
    have hx1 : |x.ofLp 0| < 1 := by
      simpa [Ω, mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using hx
    have hrp : |if 0 ≤ x.ofLp 0 then x.ofLp 0 ^ (1 / 3 : ℝ)
        else -((-x.ofLp 0) ^ (1 / 3 : ℝ))| ≤ 1 := by
      split_ifs with hp
      · rw [abs_of_nonneg (Real.rpow_nonneg hp _)]
        exact Real.rpow_le_one hp (le_of_lt (by linarith [abs_lt.mp hx1])) (by norm_num)
      · rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        exact Real.rpow_le_one (by linarith) (le_of_lt (by linarith [abs_lt.mp hx1])) (by norm_num)
    rw [Real.norm_eq_abs]
    dsimp only [uf, f]
    linarith [abs_add_le 3 (3 * if 0 ≤ x.ofLp 0 then x.ofLp 0 ^ (1 / 3 : ℝ)
      else -((-x.ofLp 0) ^ (1 / 3 : ℝ))), abs_mul 3 (if 0 ≤ x.ofLp 0 then
      x.ofLp 0 ^ (1 / 3 : ℝ) else -((-x.ofLp 0) ^ (1 / 3 : ℝ)))]
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isFiniteMeasure_restrict.mpr (by dsimp [Ω]; exact measure_ball_lt_top.ne)
  have huf_memLp : MemLp uf 1 (volume.restrict (Ω : Set _)) :=
    memLp_one_iff_integrable.mpr (IntegrableOn.of_bound measure_ball_lt_top
      huf_cont.aestronglyMeasurable 6 (by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx; exact huf_bd x hx))
  have hD_meas : Measurable D := by
    have hm0 : Measurable (fun x : EuclideanSpace ℝ (Fin 1) => x.ofLp 0) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable
    exact ((continuous_abs.measurable.comp hm0).pow_const _).smul measurable_const
  have hD_norm (x : EuclideanSpace ℝ (Fin 1)) : ‖D x‖ ≤ |x.ofLp 0| ^ (-(2 / 3 : ℝ)) := by
    dsimp only [D]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simpa [one_mul, Real.norm_eq_abs] using PiLp.norm_apply_le v 0)
  have hD_memLp : MemLp D 1 (volume.restrict (Ω : Set _)) :=
    memLp_one_iff_integrable.mpr ((rpow_neg_two_thirds_integrableOn_ball).mono'
      hD_meas.aestronglyMeasurable (.of_forall hD_norm))
  have hD_fderiv : ∀ x ∈ (Ω : Set _) \ {(0 : EuclideanSpace ℝ (Fin 1))},
      HasFDerivAt uf (D x) x := fun x ⟨_, hx0⟩ => by
    have hx0' : x.ofLp 0 ≠ 0 := fun h => hx0 (by ext i; fin_cases i; exact h)
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => y.ofLp 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    change HasFDerivAt
      ((fun s : ℝ => 3 + 3 * if 0 ≤ s then s ^ (1 / 3 : ℝ) else -((-s) ^ (1 / 3 : ℝ))) ∘
        fun y : EuclideanSpace ℝ (Fin 1) => y.ofLp 0) _ x
    exact (deriv_counterex_value (x.ofLp 0) hx0').comp_hasFDerivAt x hp
  have hwfd : HasWeakFDerivOn volume Ω uf D :=
    hasWeakFDerivOn_of_hasFDerivAt_off_countable (Set.countable_singleton 0) huf_cont.continuousOn
      (IntegrableOn.locallyIntegrableOn (hD_memLp.integrable le_rfl)) hD_fderiv
  obtain ⟨u, hu_val, hu_grad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    huf_memLp hD_memLp hwfd
  have htoDual (x : EuclideanSpace ℝ (Fin 1)) :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm (D x) =
        (|x.ofLp 0| ^ (-(2 / 3 : ℝ))) • EuclideanSpace.single (0 : Fin 1) 1 := by
    dsimp only [D]
    rw [map_smul]
    congr 1
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
    simp only [LinearIsometryEquiv.apply_symm_apply]
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hu_grad' : W1p.gradient u =ᵐ[volume.restrict (Ω : Set _)] fun x =>
      (|x.ofLp 0| ^ (-(2 / 3 : ℝ))) • EuclideanSpace.single (0 : Fin 1) 1 := by
    filter_upwards [hu_grad] with x hx; rw [hx, htoDual]
  have hx0_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))), x.ofLp 0 ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (t := ({(0 : EuclideanSpace ℝ (Fin 1))} : Set _)) (fun x hx => ?_)
      (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton 0)) bot_le)
    simp only [mem_ofPred_eq, not_not] at hx
    ext i; fin_cases i; exact hx
  have hu_mem : MemW1Phi Φ Ω u := by
    have hae : (fun x => Φ x ‖W1p.gradient u x‖) =ᵐ[volume.restrict (Ω : Set _)]
        fun x => |x.ofLp 0| ^ (-(2 / 3 : ℝ)) := by
      filter_upwards [hu_grad', hx0_ae] with x hug hx0
      have hxp : 0 < |x.ofLp 0| := abs_pos.mpr hx0
      have he0 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
      simp only [Φ, w, hx0, ite_false, hug, norm_smul, he0, mul_one,
        Real.norm_of_nonneg (Real.rpow_nonneg hxp.le _)]
      rw [← Real.rpow_mul hxp.le, ← Real.rpow_add hxp]
      norm_num
    exact (memW1Phi_iff _ _ _).mpr
      (Integrable.congr rpow_neg_two_thirds_integrableOn_ball hae.symm)
  obtain ⟨c, hc, hDG⟩ := dg_minus_of_1d_counterex (Ω := Ω) rfl (fun _ _ => rfl)
    hu_val hu_grad' hu_mem
  have hu_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x := by
    filter_upwards [hu_val, ae_restrict_mem Ω.isOpen.measurableSet] with x hxu hxΩ
    have hx1 : |x.ofLp 0| < 1 := by
      simpa [Ω, mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using hxΩ
    rw [hxu]
    dsimp only [uf, f]
    split_ifs with hp
    · positivity [Real.rpow_nonneg hp (1 / 3 : ℝ)]
    · have : (-x.ofLp 0) ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one (by linarith)
        (le_of_lt (by linarith [abs_lt.mp hx1])) (by norm_num)
      linarith
  have hphiInf_zero : phiInf Φ (ball 0 (1 / 32)) (5 / (1 / 32)) = 0 := by
    refine le_antisymm ?_ (phiInf_nonneg fun x hx =>
      hΦ.nonneg x (ball_subset_ball (by norm_num) hx) _ (by norm_num))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    let t := min (1 / 64 : ℝ) ((ε / (2 * (5 / (1 / 32 : ℝ)) ^ (2 : ℝ))) ^ (3 / 2 : ℝ))
    have ht0 : 0 < t := by positivity
    have htb : t < 1 / 32 := (min_le_left _ _).trans_lt (by norm_num)
    let xε : EuclideanSpace ℝ (Fin 1) := t • EuclideanSpace.single (0 : Fin 1) 1
    have hxε_mem : xε ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 32) := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht0.le]
      simpa using htb
    have hbd_below : BddBelow ((fun x => Φ x (5 / (1 / 32))) '' ball 0 (1 / 32)) :=
      ⟨0, fun _ ⟨x, _, hfx⟩ => hfx ▸ mul_nonneg (hw_pos x).le (by norm_num)⟩
    refine (phiInf_le hbd_below hxε_mem).trans ?_
    have hxε0 : xε.ofLp 0 = t := by simp [xε]
    simp only [Φ, w, hxε0, ht0.ne', ite_false, abs_of_pos ht0]
    have ht_pow : t ^ (2 / 3 : ℝ) ≤ ε / (2 * (5 / (1 / 32 : ℝ)) ^ (2 : ℝ)) := by
      refine (Real.rpow_le_rpow ht0.le (min_le_right _ _) (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    exact (mul_le_mul_of_nonneg_right ht_pow (by positivity)).trans
      (by norm_num; linarith)
  have hnot_int : ¬ IntegrableOn (fun x => ‖W1p.gradient u x‖ ^ (3 / 2 : ℝ))
      (ball 0 ((1 / 32) * (1 - 1 / 2)) ∩ {x | W1p.value u x < 5}) volume := by
    intro hint
    have hsub1 : ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 64) ⊆ (Ω : Set _) :=
      ball_subset_ball (by norm_num)
    have hball_ae : ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 64) =ᵐ[volume]
        (ball 0 ((1 / 32) * (1 - 1 / 2)) ∩ {x | W1p.value u x < 5}) := by
      rw [show (1 / 32 : ℝ) * (1 - 1 / 2) = 1 / 64 by norm_num, ae_eq_set]
      refine ⟨measure_mono_null (t := (Ω : Set _) ∩ {x | W1p.value u x ≠ uf x})
          (fun x ⟨hxb, hnot⟩ => ?_) ?_,
        measure_mono_null (t := (∅ : Set _)) (fun x hx => ?_) measure_empty⟩
      · refine ⟨hsub1 hxb, fun hEq => hnot ⟨hxb, ?_⟩⟩
        have hx64 : |x.ofLp 0| < 1 / 64 := by
          simpa [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using hxb
        have hlt5 : uf x < 5 := by
          dsimp only [uf, f]
          split_ifs with hp
          · have h13 : (x.ofLp 0) ^ (1 / 3 : ℝ) < (1 / 4 : ℝ) :=
              calc (x.ofLp 0) ^ (1 / 3 : ℝ)
                  < (1 / 64 : ℝ) ^ (1 / 3 : ℝ) :=
                    Real.rpow_lt_rpow hp (abs_lt.mp hx64).2 (by norm_num : (0 : ℝ) < 1 / 3)
                _ = 1 / 4 := by
                    rw [show (1 / 64 : ℝ) = (1 / 4) ^ (3 : ℝ) by norm_num,
                      ← Real.rpow_mul (by norm_num)]
                    norm_num
            linarith
          · have : 0 ≤ (-x.ofLp 0) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
            linarith
        simpa [hEq] using hlt5
      · have hu_ae : ∀ᵐ x ∂volume.restrict (Ω : Set _), W1p.value u x = uf x := hu_val
        rw [ae_iff, Measure.restrict_apply' Ω.isOpen.measurableSet, inter_comm] at hu_ae
        exact hu_ae
      · exact absurd hx.1.1 hx.2
    have hint_ball : IntegrableOn (fun x => ‖W1p.gradient u x‖ ^ (3 / 2 : ℝ))
        (ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 64)) volume := hint.congr_set_ae hball_ae
    let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
      (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.toMeasurableEquiv.trans
        (MeasurableEquiv.funUnique (Fin 1) ℝ)
    have he_mp : MeasurePreserving e volume volume :=
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
        (PiLp.volume_preserving_ofLp (Fin 1))
    have hIoo_sub : e ⁻¹' Ioo 0 (1 / 64) ⊆ ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 64) :=
      fun x hx => by
        change x.ofLp 0 ∈ Ioo 0 (1 / 64) at hx
        rw [mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
          sq_abs, Real.sqrt_sq_eq_abs, abs_of_pos hx.1]
        exact hx.2
    have hint_pre :
        IntegrableOn (fun x => |x.ofLp 0| ^ (-1 : ℝ)) (e ⁻¹' Ioo 0 (1 / 64)) volume := by
      refine Integrable.congr (hint_ball.mono_set hIoo_sub) ?_
      have hg_sub := ae_restrict_of_ae_restrict_of_subset (hIoo_sub.trans hsub1) hu_grad'
      filter_upwards [hg_sub] with x hug
      have he0 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
      rw [hug, norm_smul, he0, mul_one, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _)]
      norm_num
    have hint_r : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioo 0 (1 / 64)) volume :=
      ((he_mp.integrableOn_comp_preimage e.measurableEmbedding).mp
        (hint_pre.congr_fun (fun x hx => by
          have hx0 : 0 < x.ofLp 0 := by simpa [e] using hx.1
          simp [e, abs_of_pos hx0]) (measurableSet_Ioo.preimage e.measurable)))
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 64)] at hint_r
    linarith
  exact ⟨Ω, Φ, c, u, rfl, hΦ, hDG, hu_nonneg, subset_rfl, ball_subset_ball (by norm_num),
    hphiInf_zero, hnot_int⟩

end Papers.arxiv_2304_04499
