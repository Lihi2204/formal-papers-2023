module

/- Source paper attribution (adapted work):
   Adapted from: Lukas Schoug, "Scaling properties of a random Yule tree embedded in R^D",
   arXiv:2312.05182, https://arxiv.org/abs/2312.05182. Copyright (c) 2023 Lukas Schoug,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2312_05182.Connection

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Witness for the Upper Radial Limit in the Planar Renewal Equation

This module complements `Papers.arxiv_2312_05182.Connection` with a concrete witness showing
why the unclipped upper radial limit $s_0(\alpha) = d \cos\alpha - \sqrt{r^2 - d^2 \sin^2\alpha}$
in Equation (4.1) (`\eqref{eq:connection_equation}`) strictly exceeds the true planar avoidance
probability $q_r^\lambda(t, x)$ in the regime $d - r < t < \sqrt{d^2 - r^2}$, and hence why the
clipped upper limit $\min(t, s_0(\alpha))$ in `yuleAvoidProb_two_functional_eq` is necessary.

## Main declaration

- `Papers.arxiv_2312_05182.erratum_eq_connection_equation_unclipped_gt`:
  for $d = 5$, $r = 3$, $t = 3$, $\lambda = 1$, and $\|x\| = 5$, the unclipped right-hand side of
  `\eqref{eq:connection_equation}` is strictly greater than `yuleAvoidProb 2 1 3 3 x`.

## Source correspondence

- `random_tree_mprf_revised.tex` (`arXiv:2312.05182`, revised
  2024-06-24): Section 4.2, Equation (4.1) (`\label{eq:connection_equation}`, line 457).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

public section

namespace Papers.arxiv_2312_05182

private lemma infEDist_segment_eq_iInf {E : Type*} [PseudoMetricSpace E]
    (y : E) {γ : ℝ → E} (hγ : Continuous γ) {L : ℝ} (hL : 0 ≤ L) :
    Metric.infEDist y (γ '' Icc 0 L) =
      ⨅ p : ℕ × ℕ, if p.1 ≤ p.2 + 1 then
        edist y (γ (((p.1 : ℝ) / ((p.2 + 1 : ℕ) : ℝ)) * L)) else ⊤ := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨k, m⟩ ↦ ?_
    split_ifs with hkm
    · refine Metric.infEDist_le_edist_of_mem
        ⟨((k : ℝ) / ((m + 1 : ℕ) : ℝ)) * L, ⟨by positivity, ?_⟩, rfl⟩
      exact mul_le_of_le_one_left hL ((div_le_one (by positivity)).mpr (by exact_mod_cast hkm))
    · exact le_top
  · rw [Metric.infEDist]
    refine le_iInf fun z ↦ le_iInf fun ⟨τ, hτ, hz⟩ ↦ ?_
    subst hz
    rcases eq_or_lt_of_le hL with rfl | hL_pos
    · have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      subst hτ0; refine (iInf_le _ (0, 0)).trans ?_; simp
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hγ.continuousAt ε hε
      obtain ⟨m, hm⟩ := exists_nat_gt (L / δ)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have harg_nn : 0 ≤ (τ / L) * ((m + 1 : ℕ) : ℝ) :=
        mul_nonneg (div_nonneg hτ.1 hL_pos.le) hm1_pos.le
      let k := Nat.floor ((τ / L) * ((m + 1 : ℕ) : ℝ))
      have hk_le : k ≤ m + 1 := Nat.floor_le_of_le (by
        have h1 : τ / L ≤ 1 := (div_le_one hL_pos).mpr hτ.2; nlinarith)
      let τ' : ℝ := ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) * L
      have hk_hi : (τ / L) * ((m + 1 : ℕ) : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hτ'_le : τ' ≤ τ := by
        dsimp only [τ']; rw [div_mul_eq_mul_div, div_le_iff₀ hm1_pos]
        have := mul_le_mul_of_nonneg_right (Nat.floor_le harg_nn) hL_pos.le
        rwa [mul_right_comm, div_mul_cancel₀ _ hL_pos.ne'] at this
      have hτ_sub : τ - τ' < δ := by
        have hstep : τ - τ' < L / ((m + 1 : ℕ) : ℝ) := by
          dsimp only [τ']
          rw [div_mul_eq_mul_div, sub_div' hm1_pos.ne', div_lt_div_iff₀ hm1_pos hm1_pos]
          have := mul_lt_mul_of_pos_right hk_hi hL_pos
          rw [mul_right_comm, div_mul_cancel₀ _ hL_pos.ne'] at this; nlinarith
        have hLδ : L / ((m + 1 : ℕ) : ℝ) < δ := by
          rw [div_lt_iff₀ hm1_pos]; have hm' : L < (m : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hm
          push_cast; nlinarith
        linarith
      have hdist_lt : dist τ' τ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτ'_le), neg_sub]; exact hτ_sub
      calc (⨅ p : ℕ × ℕ, if p.1 ≤ p.2 + 1 then
              edist y (γ (((p.1 : ℝ) / ((p.2 + 1 : ℕ) : ℝ)) * L)) else ⊤)
          ≤ edist y (γ τ') := by convert iInf_le _ (k, m); simp [hk_le, τ']
        _ ≤ edist y (γ τ) + edist (γ τ) (γ τ') := edist_triangle _ _ _
        _ ≤ edist y (γ τ) + (ε : ℝ≥0∞) := by
            gcongr; rw [edist_comm, edist_dist]
            exact (ENNReal.ofReal_le_ofReal (hδ hdist_lt).le).trans_eq ENNReal.ofReal_coe_nnreal

private lemma measurable_infDist_yuleTreeSet_comp {α : Type*} [MeasurableSpace α] (D : ℕ)
    {fy : α → EuclideanSpace ℝ (Fin D)} (hfy : Measurable fy)
    {ft : α → ℝ} (hft : Measurable ft) {fω : α → YuleSampleSpace D} (hfω : Measurable fω) :
    Measurable (fun a : α ↦ Metric.infDist (fy a) (yuleTreeSet 0 (ft a) (fω a))) := by
  have hm_node : ∀ u : List Bool, Measurable
      (fun a : α ↦ Metric.infEDist (fy a) (yuleNodeSeg 0 (ft a) u (fω a))) := fun u ↦ by
    have hm_seg : Measurable (fun a : α ↦ yuleSegLen (ft a) u (fω a)) := by
      simp only [yuleSegLen_def]
      exact Measurable.ite
        (measurableSet_le hft (measurable_const : Measurable fun _ : α ↦ (0 : ℝ)))
        measurable_const (ENNReal.measurable_toReal.comp
          (((ENNReal.continuous_ofReal.measurable.comp hft).min
            ((measurable_yuleSplitTime u).comp hfω)).sub ((measurable_yuleBirthTime u).comp hfω)))
    have hm_ray : Measurable (fun a : α ↦
        Metric.infEDist (fy a) ((fun τ : ℝ ↦ yuleBirthPos 0 u (fω a) +
          τ • ((fω a u).2 : EuclideanSpace ℝ (Fin D))) '' Icc 0 (yuleSegLen (ft a) u (fω a)))) := by
      rw [show (fun a : α ↦ Metric.infEDist (fy a) ((fun τ : ℝ ↦ yuleBirthPos 0 u (fω a) +
          τ • ((fω a u).2 : EuclideanSpace ℝ (Fin D))) '' Icc 0 (yuleSegLen (ft a) u (fω a)))) =
          fun a ↦ ⨅ p : ℕ × ℕ, if p.1 ≤ p.2 + 1 then
            edist (fy a) (yuleBirthPos 0 u (fω a) +
              (((p.1 : ℝ) / ((p.2 + 1 : ℕ) : ℝ)) * yuleSegLen (ft a) u (fω a)) •
                ((fω a u).2 : EuclideanSpace ℝ (Fin D))) else ⊤ by
        ext a; exact infEDist_segment_eq_iInf _ (by fun_prop) (yuleSegLen_nonneg _ _ _)]
      refine Measurable.iInf fun p ↦ ?_
      by_cases hkm : p.1 ≤ p.2 + 1
      · simp only [hkm, ↓reduceIte]
        exact continuous_edist.measurable.comp (hfy.prodMk
          (((measurable_yuleBirthPos 0 u).comp hfω).add ((measurable_const.mul hm_seg).smul
            (measurable_subtype_coe.comp
              (measurable_snd.comp ((measurable_pi_apply u).comp hfω))))))
      · simp [hkm]
    rw [show (fun a : α ↦ Metric.infEDist (fy a) (yuleNodeSeg 0 (ft a) u (fω a))) =
        fun a ↦ if yuleBirthTime u (fω a) ≤ ENNReal.ofReal (max (ft a) 0) then
          Metric.infEDist (fy a) ((fun τ : ℝ ↦ yuleBirthPos 0 u (fω a) +
            τ • ((fω a u).2 : EuclideanSpace ℝ (Fin D))) '' Icc 0 (yuleSegLen (ft a) u (fω a)))
        else ⊤ by ext a; simp only [yuleNodeSeg_def]; split_ifs <;> simp]
    exact Measurable.ite (measurableSet_le ((measurable_yuleBirthTime u).comp hfω)
      (ENNReal.continuous_ofReal.measurable.comp (hft.max measurable_const)))
      hm_ray measurable_const
  rw [show (fun a : α ↦ Metric.infDist (fy a) (yuleTreeSet 0 (ft a) (fω a))) =
      fun a ↦ (min (edist (fy a) 0)
        (⨅ u : List Bool, Metric.infEDist (fy a) (yuleNodeSeg 0 (ft a) u (fω a)))).toReal by
    ext a; rw [Metric.infDist, yuleTreeSet_def, Metric.infEDist_union, Metric.infEDist_singleton,
      Metric.infEDist_iUnion]]
  exact ENNReal.measurable_toReal.comp
    ((continuous_edist.measurable.comp (hfy.prodMk measurable_const)).min (Measurable.iInf hm_node))

private lemma measurable_yuleAvoidProbRadial (D : ℕ) [NeZero D] (lam r : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ yuleAvoidProbRadial D lam r q.1 q.2) := by
  simp only [yuleAvoidProbRadial_def, NeZero.pos D, ↓reduceDIte]
  let S : Set ((ℝ × ℝ) × YuleSampleSpace D) :=
    {z | r < Metric.infDist (EuclideanSpace.single ⟨0, NeZero.pos D⟩ z.1.2)
      (yuleTreeSet 0 z.1.1 z.2)}
  have hm_single : Measurable (fun z : (ℝ × ℝ) × YuleSampleSpace D ↦
      (EuclideanSpace.single ⟨0, NeZero.pos D⟩ z.1.2 : EuclideanSpace ℝ (Fin D))) := by
    rw [show (fun z : (ℝ × ℝ) × YuleSampleSpace D ↦
        (EuclideanSpace.single ⟨0, NeZero.pos D⟩ z.1.2 : EuclideanSpace ℝ (Fin D))) =
        fun z ↦ z.1.2 •
          (EuclideanSpace.single ⟨0, NeZero.pos D⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin D)) by
      ext z j; simp]
    exact (measurable_snd.comp measurable_fst).smul measurable_const
  have hS : MeasurableSet S := measurableSet_lt
    (measurable_const : Measurable fun _ : (ℝ × ℝ) × YuleSampleSpace D ↦ r)
    (measurable_infDist_yuleTreeSet_comp D hm_single (measurable_fst.comp measurable_fst)
      measurable_snd)
  rw [show (fun q : ℝ × ℝ ↦
      yuleAvoidProb D lam r q.1 (EuclideanSpace.single ⟨0, NeZero.pos D⟩ q.2)) =
      fun q : ℝ × ℝ ↦ ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) (q, ω) ∂(yuleMeasure D lam) by
    ext q; rw [yuleAvoidProb_def]
    exact (integral_indicator_one (μ := yuleMeasure D lam)
      (hS.preimage (measurable_prodMk_left (x := q)))).symm]
  exact (stronglyMeasurable_const.indicator hS).integral_prod_right'.measurable

private lemma yuleAvoidProbRadial_eq_one_of_nonpos {r t d : ℝ}
    (ht : t ≤ 0) (hr : 0 ≤ r) (hrd : r < d) :
    yuleAvoidProbRadial 2 1 r t d = 1 := by
  simp only [yuleAvoidProbRadial_def, show (0 : ℕ) < 2 by norm_num, ↓reduceDIte,
    yuleAvoidProb_def]
  have hd : 0 ≤ d := hr.trans hrd.le
  have huniv : {ω : YuleSampleSpace 2 |
      r < Metric.infDist (EuclideanSpace.single ⟨0, by norm_num⟩ d) (yuleTreeSet 0 t ω)} =
      Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_univ, iff_true, yuleTreeSet_of_nonpos 0 ht ω,
      Metric.infDist_singleton, dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg hd]
    exact hrd
  rw [huniv, probReal_univ]

private lemma intervalIntegrable_inner_slice {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (fun q : ℝ × ℝ ↦ F q.1 q.2))
    (hF_nn : ∀ α s, 0 ≤ F α s) (hF_le : ∀ α s, 0 ≤ s → F α s ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) {b : ℝ → ℝ} (hb_meas : Measurable b)
    (hb_bounds : ∀ α ∈ Icc (-a) a, 0 ≤ b α ∧ b α ≤ 5) :
    IntervalIntegrable (fun α ↦ ∫ s in (0 : ℝ)..(b α), F α s) volume (-a) a := by
  let g : ℝ → ℝ := fun α ↦ ∫ s in Ioc (0 : ℝ) 5, (if s ≤ b α then F α s else 0)
  have hg_int : IntervalIntegrable g volume (-a) a := by
    refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (5 : ℝ)) intervalIntegrable_const ?_ ?_
    · have hm : Measurable (fun q : ℝ × ℝ ↦ if q.2 ≤ b q.1 then F q.1 q.2 else 0) :=
        Measurable.ite (measurableSet_le measurable_snd (hb_meas.comp measurable_fst))
          hF_meas measurable_const
      exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · refine ae_of_all _ fun α ↦ ?_
      dsimp only [g]
      have hnn : 0 ≤ ∫ s in Ioc (0 : ℝ) 5, (if s ≤ b α then F α s else 0) :=
        setIntegral_nonneg measurableSet_Ioc fun s _ ↦ by split_ifs; exacts [hF_nn α s, le_rfl]
      rw [Real.norm_of_nonneg hnn]
      calc ∫ s in Ioc (0 : ℝ) 5, (if s ≤ b α then F α s else 0)
          ≤ ∫ _ in Ioc (0 : ℝ) 5, (1 : ℝ) := by
            refine setIntegral_mono_on ?_ (integrableOn_const (by simp))
              measurableSet_Ioc fun s hs ↦ ?_
            · refine Integrable.of_bound
                ((Measurable.ite (measurableSet_le measurable_id measurable_const)
                  (hF_meas.comp (measurable_const.prodMk measurable_id))
                  measurable_const).aestronglyMeasurable) 1
                (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
              split_ifs
              · rw [Real.norm_of_nonneg (hF_nn α s)]; exact hF_le α s hs.1.le
              · simp
            · split_ifs; exacts [hF_le α s hs.1.le, zero_le_one]
        _ = 5 := by simp [Measure.real, Real.volume_Ioc]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hg_int ⊢
  refine hg_int.congr_fun (fun α hα ↦ ?_) measurableSet_Ioc
  have hb := hb_bounds α ⟨hα.1.le, hα.2⟩
  dsimp only [g]
  rw [intervalIntegral.integral_of_le hb.1, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  by_cases hs : s ∈ Ioc (0 : ℝ) 5
  · by_cases hle : s ≤ b α
    · have hs' : s ∈ Ioc (0 : ℝ) (b α) := ⟨hs.1, hle⟩
      simp [hs, hs', hle]
    · have hs' : s ∉ Ioc (0 : ℝ) (b α) := fun h ↦ hle h.2
      simp [hs, hs', hle]
  · have hs' : s ∉ Ioc (0 : ℝ) (b α) := fun h ↦ hs ⟨h.1, h.2.trans hb.2⟩
    simp [hs, hs']

/-- Witness for Equation (4.1) (`\eqref{eq:connection_equation}`, line 457): for
`d = 5`, `r = 3`, `t = 3`, `lam = 1` (so `d - r = 2 < t < 4 = √(d^2 - r^2)`), the unclipped
inner integral up to `s_0(α) = d cos α - √(r^2 - d^2 sin^2 α)` strictly exceeds the true
avoidance probability `yuleAvoidProb 2 1 3 3 x` for `‖x‖ = 5`, because `s_0(α) > t` on a
positive-measure subarc of `(-arcsin(3/5), arcsin(3/5))` where `t - s < 0`. -/
theorem erratum_eq_connection_equation_unclipped_gt {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 5) :
    yuleAvoidProb 2 1 3 3 x <
      Real.exp (-1 * 3) * planarNoBranchAvoidProb 3 3 5 +
        (1 / (2 * Real.pi)) * (∫ α in (-Real.arcsin (3 / 5))..(Real.arcsin (3 / 5)),
          ∫ s in (0 : ℝ)..(5 * Real.cos α - Real.sqrt (3 ^ 2 - 5 ^ 2 * Real.sin α ^ 2)),
            Real.exp (-1 * s) * (yuleAvoidProbRadial 2 1 3 (3 - s)
              (Real.sqrt (5 ^ 2 + s ^ 2 - 2 * 5 * s * Real.cos α))) ^ 2) +
        (1 / (2 * Real.pi)) * (∫ α in (Real.arcsin (3 / 5))..(2 * Real.pi - Real.arcsin (3 / 5)),
          ∫ s in (0 : ℝ)..3, Real.exp (-1 * s) * (yuleAvoidProbRadial 2 1 3 (3 - s)
            (Real.sqrt (5 ^ 2 + s ^ 2 - 2 * 5 * s * Real.cos α))) ^ 2) := by
  rw [yuleAvoidProb_two_functional_eq (by norm_num : (0 : ℝ) < 1) hx (by norm_num : (0 : ℝ) ≤ 3)
    (by norm_num : (3 : ℝ) < 5) (by norm_num : (5 : ℝ) - 3 ≤ 3)]
  have hpi : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  suffices hlt :
      (∫ α in (-Real.arcsin (3 / 5))..(Real.arcsin (3 / 5)),
        ∫ s in (0 : ℝ)..(min 3 (5 * Real.cos α - Real.sqrt (3 ^ 2 - 5 ^ 2 * Real.sin α ^ 2))),
          Real.exp (-1 * s) * (yuleAvoidProbRadial 2 1 3 (3 - s)
            (Real.sqrt (5 ^ 2 + s ^ 2 - 2 * 5 * s * Real.cos α))) ^ 2) <
      ∫ α in (-Real.arcsin (3 / 5))..(Real.arcsin (3 / 5)),
        ∫ s in (0 : ℝ)..(5 * Real.cos α - Real.sqrt (3 ^ 2 - 5 ^ 2 * Real.sin α ^ 2)),
          Real.exp (-1 * s) * (yuleAvoidProbRadial 2 1 3 (3 - s)
            (Real.sqrt (5 ^ 2 + s ^ 2 - 2 * 5 * s * Real.cos α))) ^ 2 by
    linarith [mul_lt_mul_of_pos_left hlt hpi]
  set α₀ : ℝ := Real.arcsin (3 / 5)
  let s₀ : ℝ → ℝ := fun α ↦ 5 * Real.cos α - Real.sqrt (3 ^ 2 - 5 ^ 2 * Real.sin α ^ 2)
  let F : ℝ → ℝ → ℝ := fun α s ↦
    Real.exp (-1 * s) * (yuleAvoidProbRadial 2 1 3 (3 - s)
      (Real.sqrt (5 ^ 2 + s ^ 2 - 2 * 5 * s * Real.cos α))) ^ 2
  have hα₀_pos : 0 < α₀ := Real.arcsin_pos.mpr (by norm_num)
  have hα₀_lt : α₀ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by norm_num)
  have hsin_α₀ : Real.sin α₀ = 3 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos_α₀ : Real.cos α₀ = 4 / 5 := by
    rw [Real.cos_arcsin]
    have hsq : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hs₀_α₀ : s₀ α₀ = 4 := by
    dsimp only [s₀]; rw [hcos_α₀, hsin_α₀]; norm_num
  have hs₀_cont : Continuous s₀ := by
    dsimp only [s₀]; fun_prop
  have hdisc_nn : ∀ α ∈ Icc (-α₀) α₀, 0 ≤ 3 ^ 2 - 5 ^ 2 * Real.sin α ^ 2 := by
    intro α hα
    have hlo : -(3 / 5 : ℝ) ≤ Real.sin α := by
      have := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith [hα.1], by linarith [hα.2]⟩ hα.1
      rwa [Real.sin_neg, hsin_α₀] at this
    have hhi : Real.sin α ≤ 3 / 5 := by
      have := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [hα.1], by linarith [hα.2]⟩ ⟨by linarith, by linarith⟩ hα.2
      rwa [hsin_α₀] at this
    nlinarith
  have hs₀_bounds : ∀ α ∈ Icc (-α₀) α₀, 0 ≤ s₀ α ∧ s₀ α ≤ 5 := by
    intro α hα
    have hdisc := hdisc_nn α hα
    have hcos_pos : 0 < Real.cos α :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hcos_ge : 4 / 5 ≤ Real.cos α := by nlinarith [Real.sin_sq_add_cos_sq α]
    have hsqrt_le : Real.sqrt (3 ^ 2 - 5 ^ 2 * Real.sin α ^ 2) ≤ 3 := by
      calc Real.sqrt (3 ^ 2 - 5 ^ 2 * Real.sin α ^ 2)
          ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sin α)])
        _ = 3 := Real.sqrt_sq (by norm_num)
    have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
    have hsqrt_nn : 0 ≤ Real.sqrt (3 ^ 2 - 5 ^ 2 * Real.sin α ^ 2) := Real.sqrt_nonneg _
    dsimp only [s₀]
    exact ⟨by linarith, by linarith⟩
  have hF_meas : Measurable (fun q : ℝ × ℝ ↦ F q.1 q.2) :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).mul
      (((measurable_yuleAvoidProbRadial 2 1 3).comp
        ((measurable_const.sub measurable_snd).prodMk
          (Real.continuous_sqrt.measurable.comp (by fun_prop)))).pow_const 2))
  have hF_nn : ∀ α s, 0 ≤ F α s := fun α s ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hF_le : ∀ α s, 0 ≤ s → F α s ≤ 1 := fun α s hs ↦
    (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith))
      (pow_le_pow_left₀ (yuleAvoidProbRadial_nonneg _ _ _ _ _)
        (yuleAvoidProbRadial_le_one _ _ _ _ _) 2) (sq_nonneg _) zero_le_one).trans_eq (by norm_num)
  have hF_int_slice : ∀ (α : ℝ) {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable (F α) volume a b := by
    intro α a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine Integrable.of_bound
      ((hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (hF_nn α s)]
    exact hF_le α s (ha.trans hs.1.le)
  have hint_clip : IntervalIntegrable (fun α ↦ ∫ s in (0 : ℝ)..(min 3 (s₀ α)), F α s)
      volume (-α₀) α₀ :=
    intervalIntegrable_inner_slice hF_meas hF_nn hF_le hα₀_pos.le
      (measurable_const.min hs₀_cont.measurable)
      (fun α hα ↦ ⟨le_min (by norm_num) (hs₀_bounds α hα).1,
        (min_le_right 3 _).trans (hs₀_bounds α hα).2⟩)
  have hint_unclip : IntervalIntegrable (fun α ↦ ∫ s in (0 : ℝ)..(s₀ α), F α s)
      volume (-α₀) α₀ :=
    intervalIntegrable_inner_slice hF_meas hF_nn hF_le hα₀_pos.le hs₀_cont.measurable hs₀_bounds
  have hdiff_eq : ∀ α ∈ Icc (-α₀) α₀,
      (∫ s in (0 : ℝ)..(s₀ α), F α s) - (∫ s in (0 : ℝ)..(min 3 (s₀ α)), F α s) =
        ∫ s in (min 3 (s₀ α))..(s₀ α), F α s := by
    intro α hα
    have h0m : 0 ≤ min 3 (s₀ α) := le_min (by norm_num) (hs₀_bounds α hα).1
    have hms : min 3 (s₀ α) ≤ s₀ α := min_le_right 3 (s₀ α)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hF_int_slice α le_rfl h0m) (hF_int_slice α h0m hms)
    linarith
  have hdiff_nn : ∀ α ∈ Icc (-α₀) α₀,
      0 ≤ (∫ s in (0 : ℝ)..(s₀ α), F α s) - (∫ s in (0 : ℝ)..(min 3 (s₀ α)), F α s) := by
    intro α hα
    rw [hdiff_eq α hα]
    exact intervalIntegral.integral_nonneg (min_le_right 3 (s₀ α)) fun s _ ↦ hF_nn α s
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hs₀_cont.continuousAt (1 / 2) (by norm_num)
  let δ' : ℝ := min (δ / 2) α₀
  have hδ'_pos : 0 < δ' := lt_min (by linarith) hα₀_pos
  have hδ'_le_α₀ : δ' ≤ α₀ := min_le_right (δ / 2) α₀
  have hdiff_ge : ∀ α ∈ Icc (α₀ - δ') α₀,
      (1 / 2) * Real.exp (-4) ≤
        (∫ s in (0 : ℝ)..(s₀ α), F α s) - (∫ s in (0 : ℝ)..(min 3 (s₀ α)), F α s) := by
    intro α hα
    have hα_mem : α ∈ Icc (-α₀) α₀ := ⟨by linarith [hα.1], hα.2⟩
    have hdist : dist α α₀ < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hα.2]), neg_sub]
      have hle : δ' ≤ δ / 2 := min_le_left (δ / 2) α₀
      linarith [hα.1]
    have hs₀_gt : (7 / 2 : ℝ) < s₀ α := by
      have hsub := hδ hdist
      rw [hs₀_α₀, Real.dist_eq, abs_lt] at hsub
      linarith
    have hmin_eq : min 3 (s₀ α) = 3 := min_eq_left (by linarith)
    rw [hdiff_eq α hα_mem, hmin_eq]
    have hsplit : (∫ s in (3 : ℝ)..(s₀ α), F α s) =
        (∫ s in (3 : ℝ)..(7 / 2), F α s) + (∫ s in (7 / 2)..(s₀ α), F α s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hF_int_slice α (by norm_num) (by norm_num))
        (hF_int_slice α (by norm_num) hs₀_gt.le)).symm
    have htail_nn : 0 ≤ ∫ s in (7 / 2)..(s₀ α), F α s :=
      intervalIntegral.integral_nonneg hs₀_gt.le fun s _ ↦ hF_nn α s
    have hmain_ge : (1 / 2) * Real.exp (-4) ≤ ∫ s in (3 : ℝ)..(7 / 2), F α s := by
      have hconst : (∫ _ in (3 : ℝ)..(7 / 2), Real.exp (-4)) = (1 / 2) * Real.exp (-4) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (hF_int_slice α (by norm_num) (by norm_num)) fun s hs ↦ ?_
      have hdisc := hdisc_nn α hα_mem
      set q := Real.sqrt (3 ^ 2 - 5 ^ 2 * Real.sin α ^ 2)
      have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
      have hq_sq : q ^ 2 = 25 * Real.cos α ^ 2 - 16 := by
        rw [Real.sq_sqrt hdisc]; nlinarith [Real.sin_sq_add_cos_sq α]
      have hq_lt : q < 5 * Real.cos α - s := by
        have : s < s₀ α := lt_of_le_of_lt hs.2 hs₀_gt
        dsimp only [s₀] at this
        linarith
      have hrad : 9 < 5 ^ 2 + s ^ 2 - 2 * 5 * s * Real.cos α := by nlinarith
      have hsqrt_gt : 3 < Real.sqrt (5 ^ 2 + s ^ 2 - 2 * 5 * s * Real.cos α) :=
        Real.lt_sqrt_of_sq_lt (by linarith)
      have hyule : yuleAvoidProbRadial 2 1 3 (3 - s)
          (Real.sqrt (5 ^ 2 + s ^ 2 - 2 * 5 * s * Real.cos α)) = 1 :=
        yuleAvoidProbRadial_eq_one_of_nonpos (by linarith [hs.1]) (by norm_num) hsqrt_gt
      dsimp only [F]
      rw [hyule, one_pow, mul_one]
      exact Real.exp_le_exp.mpr (by linarith [hs.2])
    linarith
  have hdiff_int : IntervalIntegrable
      (fun α ↦ (∫ s in (0 : ℝ)..(s₀ α), F α s) - (∫ s in (0 : ℝ)..(min 3 (s₀ α)), F α s))
      volume (-α₀) α₀ := hint_unclip.sub hint_clip
  have hmid_in : α₀ - δ' ∈ uIcc (-α₀) α₀ := by
    rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith, by linarith⟩
  have hdiff_int1 := hdiff_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hmid_in)
  have hdiff_int2 := hdiff_int.mono_set (uIcc_subset_uIcc hmid_in right_mem_uIcc)
  have hpos : 0 < ∫ α in (-α₀)..α₀,
      ((∫ s in (0 : ℝ)..(s₀ α), F α s) - (∫ s in (0 : ℝ)..(min 3 (s₀ α)), F α s)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hdiff_int1 hdiff_int2]
    have h1 : 0 ≤ ∫ α in (-α₀)..(α₀ - δ'),
        ((∫ s in (0 : ℝ)..(s₀ α), F α s) - (∫ s in (0 : ℝ)..(min 3 (s₀ α)), F α s)) :=
      intervalIntegral.integral_nonneg (by linarith) fun α hα ↦
        hdiff_nn α ⟨hα.1, by linarith [hα.2]⟩
    have h2 : δ' * ((1 / 2) * Real.exp (-4)) ≤ ∫ α in (α₀ - δ')..α₀,
        ((∫ s in (0 : ℝ)..(s₀ α), F α s) - (∫ s in (0 : ℝ)..(min 3 (s₀ α)), F α s)) := by
      have hconst : (∫ _ in (α₀ - δ')..α₀, ((1 / 2) * Real.exp (-4))) =
          δ' * ((1 / 2) * Real.exp (-4)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        hdiff_int2 hdiff_ge
    have hprod_pos : 0 < δ' * ((1 / 2) * Real.exp (-4)) := by positivity
    linarith
  rw [intervalIntegral.integral_sub hint_unclip hint_clip] at hpos
  linarith

end Papers.arxiv_2312_05182
