module

/- Source paper attribution (adapted work):
   Adapted from: Lukas Schoug, "Scaling properties of a random Yule tree embedded in R^D",
   arXiv:2312.05182, https://arxiv.org/abs/2312.05182. Copyright (c) 2023 Lukas Schoug,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2312_05182.Asymptotics
public import Papers.arxiv_2312_05182.Radius

import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Large-Intensity Radius Concentration, 0-1 Amplification, and Theorem 1.1

This module formalizes Proposition 4.4, Lemma 4.5, Corollary 4.6, and
Theorem 1.1 of Lukas Schoug, *Scaling properties of a random Yule
tree embedded in $\mathbb{R}^{\mathfrak{D}}$* (`arXiv:2312.05182`), building on
`Papers.arxiv_2312_05182.Radius` and `Papers.arxiv_2312_05182.Asymptotics`.

## Main declarations

- `Papers.arxiv_2312_05182.remShift`, `Papers.arxiv_2312_05182.measurable_remShift_uncurry`,
  `Papers.arxiv_2312_05182.yuleMeasure_restrict_remShift_apply`,
  `Papers.arxiv_2312_05182.yuleMeasure_real_yuleLeafCount_gt_and_forall_le`,
  `Papers.arxiv_2312_05182.yuleTreeSet_remShift_yuleShift_subset`:
  residual waiting-time shift, memoryless subtree conditioning at a stopping time, and the
  conditional independence bound across active leaves at time `t₁`.
- `Papers.arxiv_2312_05182.exists_lambda_prob_yuleTreeRadius_le_half_sub`:
  Proposition 4.4, exponential upper bound
  $\mathbb{P}(\mathcal{R}_\lambda(1) \le 1/2 - \epsilon) \le (1 + \alpha) e^{-\epsilon \lambda}$
  for sufficiently large $\lambda$.
- `Papers.arxiv_2312_05182.exists_lambda_prob_yuleTreeRadius_le_sub`:
  Lemma 4.5, $0$–$1$ amplification from a uniform lower bound
  $\mathbb{P}(\mathcal{R}_\lambda(1) \ge d) \ge p$ to exponential tail decay below $d - \epsilon$.
- `Papers.arxiv_2312_05182.ae_liminf_yuleTreeRadius_div_ge`:
  Corollary 4.6, almost-sure lower bound
  $\liminf_{t \to \infty} \mathcal{R}_\lambda(t)/t \ge d$.
- `Papers.arxiv_2312_05182.thm_main_result`:
  Theorem 1.1, combining the large-intensity radius lower tail,
  almost-sure linear growth rate $\ge 1/2$, and intensity-invariance of
  $\liminf_{t \to \infty} \mathcal{R}_\lambda(t)/t$ under standard Lean axioms.

## Source correspondence

- `random_tree_mprf_revised.tex` (`arXiv:2312.05182`):
  Section 4.1 (`\label{sec:radius}`, lines 355–444) and Theorem 1.1 (`\label{thm:main_result}`,
  lines 132–138).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_2312_05182

/-! ### 1. Leaf-level conditioning and memoryless subtree shifts -/

section SubtreeConditioning

/-- Residual waiting-time shift subtracting `ENNReal.ofReal s` from `(ω []).1`. -/
def remShift {D : ℕ} (s : ℝ) (ω : YuleSampleSpace D) : YuleSampleSpace D
  | [] => ((ω []).1 - ENNReal.ofReal s, (ω []).2)
  | b :: v => ω (b :: v)

theorem remShift_def {D : ℕ} (s : ℝ) (ω : YuleSampleSpace D) :
    remShift s ω = fun u : List Bool ↦ match u with
      | [] => ((ω []).1 - ENNReal.ofReal s, (ω []).2)
      | b :: v => ω (b :: v) := by
  funext u; cases u <;> rfl

/-- Joint measurability of `(s, ω) ↦ remShift s ω`. -/
@[fun_prop] theorem measurable_remShift_uncurry (D : ℕ) :
    Measurable (fun p : ℝ × YuleSampleSpace D ↦ remShift p.1 p.2) := by
  refine measurable_pi_iff.mpr fun v ↦ ?_; cases v with
  | nil =>
    exact ((measurable_fst.comp ((measurable_pi_apply []).comp measurable_snd)).sub
      (ENNReal.measurable_ofReal.comp measurable_fst)).prodMk
      (measurable_snd.comp ((measurable_pi_apply []).comp measurable_snd))
  | cons b w => exact (measurable_pi_apply (b :: w)).comp measurable_snd

/-- Memoryless property at the root: restricting `yuleMeasure D lam` to
`ENNReal.ofReal s < (ω []).1` and pushing forward along `remShift s` scales `yuleMeasure D lam` by
`ENNReal.ofReal (Real.exp (-lam * s))`. -/
theorem yuleMeasure_restrict_remShift_apply (D : ℕ) [NeZero D] {lam s : ℝ}
    (hlam : 0 < lam) (hs : 0 ≤ s) {B : Set (YuleSampleSpace D)} (hB : MeasurableSet B) :
    yuleMeasure D lam ({ω | ENNReal.ofReal s < (ω []).1} ∩ remShift s ⁻¹' B) =
      ENNReal.ofReal (Real.exp (-lam * s)) * yuleMeasure D lam B := by
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp (NeZero.pos D)
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) := inferInstance
  let P0 := (expWaitingMeasure lam).prod
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))
  let S_nil : Set (List Bool) := {[]}; let S_rest : Set (List Bool) := {[]}ᶜ
  let nilPt : ↥S_nil := ⟨[], Set.mem_singleton []⟩
  let Out0 := (↥S_nil → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) ×
    (↥S_rest → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
  let splitNil : YuleSampleSpace D → Out0 := fun ω ↦ (S_nil.domRestrict ω, S_rest.domRestrict ω)
  have hsplit_meas : Measurable splitNil :=
    (measurable_pi_iff.mpr fun w ↦ measurable_pi_apply w.1).prodMk
      (measurable_pi_iff.mpr fun w ↦ measurable_pi_apply w.1)
  have hsplit_law : (yuleMeasure D lam).map splitNil =
      (Measure.infinitePi fun _ : ↥S_nil ↦ P0).prod (Measure.infinitePi fun _ : ↥S_rest ↦ P0) :=
    TauCeti.Probability.infinitePi_map_pair_domRestrict (fun _ : List Bool ↦ P0)
      (Set.disjoint_singleton_left.mpr (Set.notMem_compl_iff.mpr rfl))
  let glue : Out0 → YuleSampleSpace D := fun q v ↦
    if hv : v = [] then q.1 nilPt else q.2 ⟨v, hv⟩
  have hglue_meas : Measurable glue := by
    refine measurable_pi_iff.mpr fun v ↦ ?_; by_cases hv : v = []
    · subst hv; exact (measurable_pi_apply nilPt).comp measurable_fst
    · have heq : (fun q : Out0 ↦ glue q v) = fun q ↦ q.2 ⟨v, hv⟩ :=
        funext fun q ↦ by simp [glue, hv]
      rw [heq]; exact (measurable_pi_apply (⟨v, hv⟩ : ↥S_rest)).comp measurable_snd
  have hglue_split : glue ∘ splitNil = id := funext fun ω ↦ funext fun v ↦ by
    by_cases hv : v = []
    · subst hv; simp [glue, splitNil, nilPt]
    · simp [glue, splitNil, hv]
  let remNil : (↥S_nil → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) →
      (↥S_nil → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :=
    fun z w ↦ ((z w).1 - ENNReal.ofReal s, (z w).2)
  have hremNil_meas : Measurable remNil :=
    measurable_pi_iff.mpr fun z ↦
      ((measurable_fst.comp (measurable_pi_apply z)).sub measurable_const).prodMk
        (measurable_snd.comp (measurable_pi_apply z))
  let remOut : Out0 → Out0 := Prod.map remNil id
  have hremOut_meas : Measurable remOut := hremNil_meas.prodMap measurable_id
  have hcomm : remShift s = glue ∘ remOut ∘ splitNil := funext fun ω ↦ funext fun v ↦ by
    cases v <;> simp [remShift, glue, remOut, remNil, splitNil, nilPt]
  let μ_nil := Measure.infinitePi fun _ : ↥S_nil ↦ P0
  let μ_rest := Measure.infinitePi fun _ : ↥S_rest ↦ P0
  have hnil_law :
      (μ_nil.restrict {z : ↥S_nil → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 |
        ENNReal.ofReal s < (z nilPt).1}).map remNil =
      ENNReal.ofReal (Real.exp (-lam * s)) • μ_nil := by
    let ev0 : (↥S_nil → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) →
        ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 := fun z ↦ z nilPt
    let inv0 : ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 →
        (↥S_nil → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) := fun p _ ↦ p
    have hev0_meas : Measurable ev0 := measurable_pi_apply nilPt
    have hinv0_meas : Measurable inv0 := measurable_pi_iff.mpr fun _ ↦ measurable_id
    have hev0_law : μ_nil.map ev0 = P0 := Measure.infinitePi_map_eval (fun _ : ↥S_nil ↦ P0) nilPt
    have hinv_ev : inv0 ∘ ev0 = id := funext fun z ↦ funext fun w ↦ by
      rcases w with ⟨w, hw⟩; cases hw; rfl
    have hsub_meas : Measurable (fun x : ℝ≥0∞ ↦ x - ENNReal.ofReal s) :=
      measurable_id.sub_const _
    have h1d : ((expWaitingMeasure lam).restrict (Ioi (ENNReal.ofReal s))).map
        (· - ENNReal.ofReal s) =
        ENNReal.ofReal (Real.exp (-lam * s)) • expWaitingMeasure lam := by
      refine Measure.ext_of_Iic _ _ fun x ↦ ?_
      rw [Measure.map_apply hsub_meas measurableSet_Iic,
        Measure.restrict_apply (hsub_meas measurableSet_Iic),
        smul_apply, smul_eq_mul]
      cases x with
      | top =>
        have hpre_top : ((· - ENNReal.ofReal s) ⁻¹' Iic ⊤) ∩ Ioi (ENNReal.ofReal s) =
            Ioi (ENNReal.ofReal s) := by ext τ; simp
        rw [hpre_top, Iic_top, measure_univ, mul_one, expWaitingMeasure_Ioi_ofReal hlam.le hs]
      | coe r =>
        have hr_nn : 0 ≤ (r : ℝ) := r.coe_nonneg
        have hcoe : ((r : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := ENNReal.ofReal_coe_nnreal.symm
        have hpre_r : ((· - ENNReal.ofReal s) ⁻¹' Iic (ENNReal.ofReal (r : ℝ))) ∩
            Ioi (ENNReal.ofReal s) =
            Iic (ENNReal.ofReal (s + (r : ℝ))) \ Iic (ENNReal.ofReal s) := by
          ext τ; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, Set.mem_sdiff, not_le]
          rw [ENNReal.ofReal_add hs hr_nn, add_comm]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨tsub_le_iff_right.mp h1, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨tsub_le_iff_right.mpr h1, h2⟩⟩
        rw [hcoe, hpre_r,
          measure_sdiff (Iic_subset_Iic.mpr (ENNReal.ofReal_le_ofReal (by linarith)))
            measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
          expWaitingMeasure_Iic_ofReal hlam.le (by linarith),
          expWaitingMeasure_Iic_ofReal hlam.le hs,
          expWaitingMeasure_Iic_ofReal hlam.le hr_nn,
          ← ENNReal.ofReal_sub _ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))),
          ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        congr 1
        rw [show -lam * (s + (r : ℝ)) = (-lam * s) + (-lam * (r : ℝ)) by ring, Real.exp_add]
        ring
    have hprod_1d : ((P0.restrict (Ioi (ENNReal.ofReal s) ×ˢ univ)).map
        (Prod.map (· - ENNReal.ofReal s) id)) =
        ENNReal.ofReal (Real.exp (-lam * s)) • P0 := by
      dsimp [P0]
      rw [← Measure.restrict_prod_eq_prod_univ,
        ← Measure.map_prod_map _ _ hsub_meas measurable_id,
        Measure.map_id, h1d, Measure.prod_smul_left]
    have hlift : (μ_nil.restrict
        {z : ↥S_nil → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 |
          ENNReal.ofReal s < (z nilPt).1}) =
        ((P0.restrict (Ioi (ENNReal.ofReal s) ×ˢ univ))).map inv0 := by
      have hpre_ev : ev0 ⁻¹' (Ioi (ENNReal.ofReal s) ×ˢ univ) =
          {z : ↥S_nil → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 |
            ENNReal.ofReal s < (z nilPt).1} := by ext z; simp [ev0]
      rw [← hpre_ev, ← hev0_law,
        Measure.restrict_map hev0_meas (measurableSet_Ioi.prod MeasurableSet.univ),
        Measure.map_map hinv0_meas hev0_meas, hinv_ev, Measure.map_id]
    have hcomp_inv : remNil ∘ inv0 = inv0 ∘ Prod.map (· - ENNReal.ofReal s) id := rfl
    have hmap_inv : (P0.restrict (Ioi (ENNReal.ofReal s) ×ˢ univ)).map
        (inv0 ∘ Prod.map (· - ENNReal.ofReal s) id) =
        ((P0.restrict (Ioi (ENNReal.ofReal s) ×ˢ univ)).map
          (Prod.map (· - ENNReal.ofReal s) id)).map inv0 :=
      (Measure.map_map hinv0_meas (hsub_meas.prodMap measurable_id)).symm
    rw [hlift, Measure.map_map hremNil_meas hinv0_meas, hcomp_inv,
      hmap_inv, hprod_1d, Measure.map_smul, ← hev0_law,
      Measure.map_map hinv0_meas hev0_meas, hinv_ev, Measure.map_id]
    exact hinv0_meas.aemeasurable
  let A_out : Set Out0 := {q : Out0 | ENNReal.ofReal s < (q.1 nilPt).1}
  have hA_out_meas : MeasurableSet A_out :=
    measurableSet_lt measurable_const
      (measurable_fst.comp ((measurable_pi_apply nilPt).comp measurable_fst))
  have hpre_all : {ω : YuleSampleSpace D | ENNReal.ofReal s < (ω []).1} ∩ remShift s ⁻¹' B =
      splitNil ⁻¹' (A_out ∩ remOut ⁻¹' (glue ⁻¹' B)) := by
    ext ω; simp [A_out, splitNil, remOut, hcomm, nilPt]
  rw [hpre_all, ← Measure.map_apply hsplit_meas (hA_out_meas.inter (hremOut_meas (hglue_meas hB))),
    hsplit_law]
  have hrestr : ((μ_nil.prod μ_rest).restrict A_out) =
      (μ_nil.restrict
        {z : ↥S_nil → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 |
          ENNReal.ofReal s < (z nilPt).1}).prod μ_rest := by
    have hA_prod : A_out =
        {z : ↥S_nil → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 |
          ENNReal.ofReal s < (z nilPt).1} ×ˢ univ := by
      ext ⟨z1, z2⟩
      change ENNReal.ofReal s < (z1 nilPt).1 ↔
        z1 ∈ {z | ENNReal.ofReal s < (z nilPt).1} ∧ z2 ∈ univ
      simp
    rw [hA_prod, Measure.restrict_prod_eq_prod_univ]
  rw [Set.inter_comm A_out _, ← Measure.restrict_apply (hremOut_meas (hglue_meas hB)), hrestr,
    ← Measure.map_apply hremOut_meas (hglue_meas hB),
    ← Measure.map_prod_map _ _ hremNil_meas measurable_id,
    Measure.map_id, hnil_law, Measure.prod_smul_left, smul_apply, smul_eq_mul,
    ← hsplit_law, Measure.map_apply hsplit_meas (hglue_meas hB), ← Set.preimage_comp,
    hglue_split, Set.preimage_id]

private lemma yuleBirthPos_eq_zero_of_yuleBirthTime_eq_zero {D : ℕ}
    (u : List Bool) (ω : YuleSampleSpace D) (h : yuleBirthTime u ω = 0) :
    yuleBirthPos 0 u ω = 0 := by
  induction u generalizing ω with
  | nil => simp [yuleBirthPos_nil]
  | cons b w ih =>
    rw [yuleBirthTime_cons, add_eq_zero] at h
    rw [yuleBirthPos_cons, h.1, ENNReal.toReal_zero, zero_smul, add_zero, ih _ h.2]

/-- Descending subtree embedding from an active leaf `u` at time `t₁` into
`yuleTreeSet 0 (t₁ + t₂)`. -/
theorem yuleTreeSet_remShift_yuleShift_subset {D : ℕ} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    {u : List Bool} {ω : YuleSampleSpace D} (hleaf : isYuleLeafAt t₁ u ω) :
    yuleTreeSet
        (yuleBirthPos 0 u ω + (t₁ - (yuleBirthTime u ω).toReal) •
          ((ω u).2 : EuclideanSpace ℝ (Fin D)))
        t₂ (remShift (t₁ - (yuleBirthTime u ω).toReal) (yuleShift u ω)) ⊆
      yuleTreeSet 0 (t₁ + t₂) ω := by
  rw [isYuleLeafAt_def, max_eq_left ht₁] at hleaf
  let s := t₁ - (yuleBirthTime u ω).toReal
  let z := yuleBirthPos 0 u ω + s • ((ω u).2 : EuclideanSpace ℝ (Fin D))
  let ω' := remShift s (yuleShift u ω)
  have hfin_u : yuleBirthTime u ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hleaf.1
  have hs_nn : 0 ≤ s := sub_nonneg.mpr
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hleaf.1).trans_eq (ENNReal.toReal_ofReal ht₁))
  have hofReal_s : ENNReal.ofReal s = ENNReal.ofReal t₁ - yuleBirthTime u ω := by
    rw [ENNReal.ofReal_sub t₁ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin_u]
  have hs_lt_wait : ENNReal.ofReal s < (ω u).1 := by
    rw [hofReal_s]
    exact ENNReal.sub_lt_of_lt_add hleaf.1 (by simpa [yuleSplitTime_def, add_comm] using hleaf.2)
  have hs_add1 : yuleBirthTime u ω + ENNReal.ofReal s = ENNReal.ofReal t₁ := by
    rw [hofReal_s, add_tsub_cancel_of_le hleaf.1]
  have hs_add2 : ENNReal.ofReal s + ((ω u).1 - ENNReal.ofReal s) = (ω u).1 :=
    add_tsub_cancel_of_le hs_lt_wait.le
  rcases eq_or_lt_of_le (add_nonneg ht₁ ht₂) with h0 | ht12_pos
  · have ht₁0 : t₁ = 0 := by linarith
    have ht₂0 : t₂ = 0 := by linarith
    subst ht₁0 ht₂0
    have hbt0 : yuleBirthTime u ω = 0 := by simpa using hleaf.1
    rw [add_zero, yuleTreeSet_of_nonpos _ le_rfl, yuleTreeSet_of_nonpos _ le_rfl]
    simp [yuleBirthPos_eq_zero_of_yuleBirthTime_eq_zero u ω hbt0, hbt0]
  have hbu_le12 : yuleBirthTime u ω ≤ ENNReal.ofReal (t₁ + t₂) :=
    hleaf.1.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hs_le_seg : s ≤ yuleSegLen (t₁ + t₂) u ω := by
    rw [yuleSegLen_of_pos ht12_pos]
    have hmin_le : ENNReal.ofReal t₁ ≤ min (ENNReal.ofReal (t₁ + t₂)) (yuleSplitTime u ω) :=
      le_min (ENNReal.ofReal_le_ofReal (by linarith)) hleaf.2.le
    have hs_eq_toReal : s = (ENNReal.ofReal t₁ - yuleBirthTime u ω).toReal := by
      rw [ENNReal.toReal_sub_of_le hleaf.1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht₁]
    rw [hs_eq_toReal]
    exact ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (tsub_le_self.trans (min_le_left _ _)))
      (tsub_le_tsub_right hmin_le _)
  have hz_mem : z ∈ yuleTreeSet 0 (t₁ + t₂) ω := by
    refine subset_yuleTreeSet_yuleNodeSeg 0 (t₁ + t₂) u ω ?_
    rw [yuleNodeSeg_def, max_eq_left ht12_pos.le, ite_eq_left hbu_le12]
    exact ⟨s, ⟨hs_nn, hs_le_seg⟩, rfl⟩
  rintro y (hyz | hy_v)
  · exact hyz.symm ▸ hz_mem
  rcases mem_iUnion.mp hy_v with ⟨v, hv⟩
  rw [yuleNodeSeg_def, max_eq_left ht₂] at hv
  split_ifs at hv with hbv'
  · rcases hv with ⟨θ, hθ, rfl⟩
    cases v with
    | nil =>
      refine subset_yuleTreeSet_yuleNodeSeg 0 (t₁ + t₂) u ω ?_
      rw [yuleNodeSeg_def, max_eq_left ht12_pos.le, ite_eq_left hbu_le12]
      have hdir : ((ω' []).2 : EuclideanSpace ℝ (Fin D)) =
          ((ω u).2 : EuclideanSpace ℝ (Fin D)) := by
        simp [ω', remShift, yuleShift_def]
      have hpos_nil : yuleBirthPos z [] ω' + θ • ((ω' []).2 : EuclideanSpace ℝ (Fin D)) =
          yuleBirthPos 0 u ω + (s + θ) • ((ω u).2 : EuclideanSpace ℝ (Fin D)) := by
        simp [z, hdir, add_assoc, add_smul]
      change yuleBirthPos z [] ω' + θ • ((ω' []).2 : EuclideanSpace ℝ (Fin D)) ∈ _
      rw [hpos_nil]; refine ⟨s + θ, ⟨by linarith [hθ.1], ?_⟩, rfl⟩
      rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
      · rw [yuleSegLen_of_nonpos le_rfl, Set.Icc_self, Set.mem_singleton_iff] at hθ
        subst hθ; simpa using hs_le_seg
      · rw [yuleSegLen_of_pos ht₂_pos, yuleSplitTime_nil, yuleBirthTime_nil, tsub_zero] at hθ
        have hfin_min : min (ENNReal.ofReal t₂) ((ω u).1 - ENNReal.ofReal s) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
        have hadd_min : ENNReal.ofReal s + min (ENNReal.ofReal t₂) ((ω u).1 - ENNReal.ofReal s) =
            min (ENNReal.ofReal (t₁ + t₂)) (yuleSplitTime u ω) - yuleBirthTime u ω := by
          rw [ENNReal.ofReal_add ht₁ ht₂, yuleSplitTime_def]
          rcases le_total (ENNReal.ofReal t₂) ((ω u).1 - ENNReal.ofReal s) with h | h
          · have hle_split :
                ENNReal.ofReal t₁ + ENNReal.ofReal t₂ ≤ yuleBirthTime u ω + (ω u).1 := by
              rw [← hs_add1, ← hs_add2, add_assoc]
              exact add_le_add_right (add_le_add_right h _) _
            rw [min_eq_left h, min_eq_left hle_split, ← hs_add1, add_assoc,
              ENNReal.add_sub_cancel_left hfin_u]
          · have hsplit_le :
                yuleBirthTime u ω + (ω u).1 ≤ ENNReal.ofReal t₁ + ENNReal.ofReal t₂ := by
              rw [← hs_add1, ← hs_add2, add_assoc]
              exact add_le_add_right (add_le_add_right h _) _
            rw [min_eq_right h, hs_add2, min_eq_right hsplit_le,
              ENNReal.add_sub_cancel_left hfin_u]
        have hsum_enn := ENNReal.toReal_add (ENNReal.ofReal_ne_top (r := s)) hfin_min
        rw [ENNReal.toReal_ofReal hs_nn, hadd_min] at hsum_enn
        have hω'_nil0 : (remShift (t₁ - (yuleBirthTime u ω).toReal) (yuleShift u ω) []).1 =
            (ω u).1 - ENNReal.ofReal s := by simp [remShift, s]
        rw [hω'_nil0] at hθ
        rw [yuleSegLen_of_pos ht12_pos]; linarith [hθ.2]
    | cons b w =>
      refine subset_yuleTreeSet_yuleNodeSeg 0 (t₁ + t₂) (u ++ (b :: w)) ω ?_
      have hrem_shift : yuleShift [b] ω' = yuleShift (u ++ [b]) ω := funext fun r ↦ by
        simp [ω', remShift, yuleShift_def, List.append_assoc]
      have hω'_nil1 : (ω' []).1 = (ω u).1 - ENNReal.ofReal s := by
        simp [ω', remShift, yuleShift_def]
      have hbt_eq : yuleBirthTime (u ++ (b :: w)) ω =
          ENNReal.ofReal t₁ + yuleBirthTime (b :: w) ω' := by
        have heq1 : u ++ (b :: w) = (u ++ [b]) ++ w := by simp [List.append_assoc]
        rw [heq1, yuleBirthTime_append, yuleBirthTime_append_singleton, yuleSplitTime_def,
          yuleBirthTime_cons, ← hrem_shift, hω'_nil1, ← hs_add1, ← hs_add2,
          ENNReal.add_sub_cancel_left (ENNReal.ofReal_ne_top (r := s)),
          add_assoc (yuleBirthTime u ω), add_assoc (ENNReal.ofReal s), ← add_assoc]
      have hbt_le : yuleBirthTime (u ++ (b :: w)) ω ≤ ENNReal.ofReal (t₁ + t₂) := by
        rw [hbt_eq, ENNReal.ofReal_add ht₁ ht₂]; exact add_le_add_right hbv' _
      have hbp_eq : yuleBirthPos z (b :: w) ω' = yuleBirthPos 0 (u ++ (b :: w)) ω := by
        have hfin_rem : ((ω u).1 - ENNReal.ofReal s) ≠ ⊤ := by
          have h1 : (ω' []).1 + yuleBirthTime w (yuleShift [b] ω') ≤ ENNReal.ofReal t₂ := by
            simpa [yuleBirthTime_cons] using hbv'
          rw [hω'_nil1] at h1
          exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans h1)
        have hrem_toReal : ((ω u).1 - ENNReal.ofReal s).toReal = ((ω u).1).toReal - s := by
          have hfin_wu : (ω u).1 ≠ ⊤ := by
            by_contra htop; simp [htop] at hfin_rem
          rw [ENNReal.toReal_sub_of_le hs_lt_wait.le hfin_wu, ENNReal.toReal_ofReal hs_nn]
        have heq1 : u ++ (b :: w) = (u ++ [b]) ++ w := by simp [List.append_assoc]
        rw [heq1, yuleBirthPos_append, yuleBirthPos_cons, hrem_shift]
        have hω'_nil2 : ((ω' []).2 : EuclideanSpace ℝ (Fin D)) =
            ((ω u).2 : EuclideanSpace ℝ (Fin D)) := by simp [ω', remShift, yuleShift_def]
        rw [hω'_nil1, hω'_nil2, hrem_toReal]
        have hpos_ub : yuleBirthPos 0 (u ++ [b]) ω =
            yuleBirthPos 0 u ω + ((ω u).1).toReal • ((ω u).2 : EuclideanSpace ℝ (Fin D)) := by
          simp [yuleBirthPos_append, yuleBirthPos_cons, yuleBirthPos_nil]
        rw [hpos_ub]; congr 1; dsimp [z]; module
      rw [yuleNodeSeg_def, max_eq_left ht12_pos.le, ite_eq_left hbt_le, hbp_eq]
      change yuleBirthPos 0 (u ++ b :: w) ω + θ • ((ω' (b :: w)).2 : EuclideanSpace ℝ (Fin D)) ∈ _
      rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
      · have hlen0 : yuleSegLen 0 (b :: w) ω' = 0 := yuleSegLen_of_nonpos le_rfl (b :: w) ω'
        rw [hlen0, Set.Icc_self, Set.mem_singleton_iff] at hθ
        rw [hθ, zero_smul, add_zero]
        exact ⟨0, ⟨le_rfl, yuleSegLen_nonneg _ _ _⟩, by simp⟩
      · have hlen_eq : yuleSegLen t₂ (b :: w) ω' = yuleSegLen (t₁ + t₂) (u ++ (b :: w)) ω := by
          rw [yuleSegLen_of_pos ht₂_pos, yuleSegLen_of_pos ht12_pos, yuleSplitTime_def,
            yuleSplitTime_def, hbt_eq, ENNReal.ofReal_add ht₁ ht₂]
          have hdir_w : (ω' (b :: w)).1 = (ω (u ++ (b :: w))).1 := rfl
          rw [hdir_w, add_assoc (ENNReal.ofReal t₁)]
          rcases le_total (ENNReal.ofReal t₂) (yuleBirthTime (b :: w) ω' + (ω (u ++ (b :: w))).1)
            with h | h
          · rw [min_eq_left h, min_eq_left (add_le_add_right h _),
              tsub_add_eq_tsub_tsub, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
          · rw [min_eq_right h, min_eq_right (add_le_add_right h _),
              tsub_add_eq_tsub_tsub, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
        have hdir_eq : ((ω' (b :: w)).2 : EuclideanSpace ℝ (Fin D)) =
            ((ω (u ++ (b :: w))).2 : EuclideanSpace ℝ (Fin D)) := rfl
        rw [← hlen_eq, hdir_eq]
        exact ⟨θ, hθ, rfl⟩
  · exact False.elim (Set.notMem_empty y hv)

/-- Conditional independence bound across all active leaves at time `t₁`: if
`M < yuleLeafCount D t₁ ω` and each active leaf's shifted subtree satisfies a fiber-wise bound
`≤ exp (-lam * s) * q`, then the joint event has probability `≤ q ^ ⌈M⌉₊`. -/
theorem yuleMeasure_real_yuleLeafCount_gt_and_forall_le (D : ℕ) [NeZero D]
    {lam t₁ M q : ℝ} (hlam : 0 < lam) (ht₁ : 0 < t₁) (hM : 0 < M) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {F : ℝ → EuclideanSpace ℝ (Fin D) → YuleSampleSpace D → Prop}
    (hF_joint : MeasurableSet
      {p : (ℝ × EuclideanSpace ℝ (Fin D)) × YuleSampleSpace D | F p.1.1 p.1.2 p.2})
    (hF_fib : ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin D)), s ∈ Icc 0 t₁ →
      (yuleMeasure D lam).real {ω | ENNReal.ofReal s < (ω []).1 ∧ F s x ω} ≤
        Real.exp (-lam * s) * q) :
    (yuleMeasure D lam).real
      {ω | M < (yuleLeafCount D t₁ ω : ℝ) ∧
        ∀ u : List Bool, isYuleLeafAt t₁ u ω →
          F (t₁ - (yuleBirthTime u ω).toReal) (yuleBirthPos 0 u ω) (yuleShift u ω)} ≤
      q ^ ⌈M⌉₊ := by
  let P := yuleMeasure D lam
  let E : Set (YuleSampleSpace D) :=
    {ω | M < (yuleLeafCount D t₁ ω : ℝ) ∧
      ∀ u : List Bool, isYuleLeafAt t₁ u ω →
        F (t₁ - (yuleBirthTime u ω).toReal) (yuleBirthPos 0 u ω) (yuleShift u ω)}
  let PrefixFreeFinsets : Type :=
    {A : Finset (List Bool) // (∀ u ∈ A, ∀ v ∈ A, u <+: v → u = v) ∧ M < (A.card : ℝ)}
  let LeafEq (A : Finset (List Bool)) : Set (YuleSampleSpace D) :=
    {ω | {u : List Bool | isYuleLeafAt t₁ u ω} = (A : Set (List Bool))}
  let E_A (A : PrefixFreeFinsets) : Set (YuleSampleSpace D) :=
    LeafEq A.1 ∩
      {ω | ∀ u ∈ A.1, F (t₁ - (yuleBirthTime u ω).toReal) (yuleBirthPos 0 u ω) (yuleShift u ω)}
  have hE_sub : E ⊆ ⋃ A : PrefixFreeFinsets, E_A A := by
    intro ω ⟨hM_lt, hF_all⟩
    have hpos_cnt : 0 < yuleLeafCount D t₁ ω := by
      by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0
      rw [h0, Nat.cast_zero] at hM_lt; linarith
    have hfin : {u : List Bool | isYuleLeafAt t₁ u ω}.Finite := by
      rw [← encard_lt_top_iff, lt_top_iff_ne_top, ← yuleLeafEncard_def]
      intro htop; simp [yuleLeafCount_eq_toNat_encard, htop] at hpos_cnt
    let A0 : Finset (List Bool) := hfin.toFinset
    have hA0_coe : (A0 : Set (List Bool)) = {u : List Bool | isYuleLeafAt t₁ u ω} :=
      hfin.coe_toFinset
    have hA0_pf : ∀ u ∈ A0, ∀ v ∈ A0, u <+: v → u = v := fun u hu v hv hpre ↦
      isPrefix_eq_of_isYuleLeafAt (hfin.mem_toFinset.mp hu) (hfin.mem_toFinset.mp hv) hpre
    have hA0_card : M < (A0.card : ℝ) := by
      have hnc : yuleLeafCount D t₁ ω = A0.card := by
        rw [yuleLeafCount_def, ← hA0_coe, Set.ncard_coe_finset]
      rwa [← hnc]
    refine mem_iUnion.mpr ⟨⟨A0, hA0_pf, hA0_card⟩, hA0_coe.symm, fun u hu ↦ ?_⟩
    exact hF_all u (hfin.mem_toFinset.mp hu)
  have hLeaf_disj : Pairwise (Disjoint on fun A : PrefixFreeFinsets ↦ LeafEq A.1) := fun A B hne ↦
    Set.disjoint_left.mpr fun ω hA hB ↦ hne (Subtype.ext (Finset.coe_inj.mp (hA.symm.trans hB)))
  have hLeaf_meas : ∀ A : Finset (List Bool), MeasurableSet (LeafEq A) := fun A ↦ by
    have heq : LeafEq A =
        (⋂ u ∈ A, {ω | isYuleLeafAt t₁ u ω}) ∩
          (⋂ w : List Bool, if w ∈ A then univ else {ω | ¬ isYuleLeafAt t₁ w ω}) := by
      ext ω; simp only [LeafEq, Set.mem_ofPred_eq, mem_inter_iff, mem_iInter]; constructor
      · intro h; refine ⟨fun u hu ↦ ?_, fun w ↦ ?_⟩
        · have : u ∈ (A : Set (List Bool)) := hu; rwa [← h] at this
        · split_ifs with hw
          · exact mem_univ ω
          · intro hleaf
            have : w ∈ {u | isYuleLeafAt t₁ u ω} := hleaf
            rw [h] at this; exact hw this
      · rintro ⟨h1, h2⟩; ext w; simp only [Set.mem_ofPred_eq, Finset.mem_coe]
        refine ⟨fun hw ↦ ?_, h1 w⟩
        by_contra hnot; have h2w := h2 w; rw [ite_eq_right hnot] at h2w; exact h2w hw
    rw [heq]
    refine (Finset.measurableSet_biInter _ fun u _ ↦ ?_).inter (MeasurableSet.iInter fun w ↦ ?_)
    · exact (measurableSet_le (measurable_yuleBirthTime u) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_yuleSplitTime u))
    · split_ifs
      · exact MeasurableSet.univ
      · exact ((measurableSet_le (measurable_yuleBirthTime w) measurable_const).inter
          (measurableSet_lt measurable_const (measurable_yuleSplitTime w))).compl
  have hEA_bound : ∀ A : PrefixFreeFinsets,
      P (E_A A) ≤ P (LeafEq A.1) * ENNReal.ofReal (q ^ ⌈M⌉₊) := by
    intro ⟨A, hA_pf, hA_card⟩
    let S_A : Set (List Bool) := {w : List Bool | ∀ u ∈ A, ¬ u <+: w}
    let idx := (A : Set (List Bool))
    let Out := S_A → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1
    let In := idx → YuleSampleSpace D
    let Φ : YuleSampleSpace D → Out × In :=
      fun ω ↦ (S_A.domRestrict ω, fun u : idx ↦ yuleShift u.1 ω)
    have hΦ_meas : Measurable Φ :=
      (measurable_pi_iff.mpr fun w ↦ measurable_pi_apply w.1).prodMk
        (measurable_pi_iff.mpr fun u : idx ↦ measurable_yuleShift u.1)
    have hΦ_law : P.map Φ = (P.map S_A.domRestrict).prod
        (Measure.infinitePi fun _ : idx ↦ P) :=
      yuleMeasure_map_domRestrict_prod_antichain D lam (A := idx) hA_pf
    have hsp_in_SA : ∀ u ∈ A, ∀ z ∈ strictPrefixes u, z ∈ S_A := fun u hu z hz v hv hpre ↦ by
      have heq := hA_pf v hv u hu (hpre.trans (mem_strictPrefixes.mp hz).1); subst heq
      rcases (mem_strictPrefixes.mp hz).1 with ⟨k, hk⟩; rcases hpre with ⟨k', hk'⟩
      cases k with
      | nil => exact (mem_strictPrefixes.mp hz).2 (by simpa using hk)
      | cons c k1 =>
        rw [← hk', List.append_assoc] at hk
        have hlen := congrArg List.length hk; simp at hlen
    have hSA_pref_closed : ∀ w ∈ S_A, ∀ z ∈ strictPrefixes w, z ∈ S_A :=
      fun w hw z hz u hu hpre ↦ hw u hu (hpre.trans (mem_strictPrefixes.mp hz).1)
    let b_out : Out → List Bool → ℝ≥0∞ := fun ω_out w ↦
      ((strictPrefixes w).map (fun z ↦ if hz : z ∈ S_A then (ω_out ⟨z, hz⟩).1 else 0)).sum
    let x_out : Out → List Bool → EuclideanSpace ℝ (Fin D) := fun ω_out w ↦
      ((strictPrefixes w).map (fun z ↦
        if hz : z ∈ S_A then
          ((ω_out ⟨z, hz⟩).1).toReal • ((ω_out ⟨z, hz⟩).2 : EuclideanSpace ℝ (Fin D))
        else 0)).sum
    let sp_out : Out → List Bool → ℝ≥0∞ := fun ω_out w ↦
      b_out ω_out w + if hw : w ∈ S_A then (ω_out ⟨w, hw⟩).1 else 0
    have hb_out_meas : ∀ w, Measurable (fun ω_out : Out ↦ b_out ω_out w) := fun w ↦ by
      dsimp [b_out]; induction strictPrefixes w with
      | nil => exact measurable_const
      | cons z zs ih =>
        simp only [List.map_cons, List.sum_cons]; refine Measurable.add ?_ ih
        split_ifs with hz
        · exact measurable_fst.comp (measurable_pi_apply (⟨z, hz⟩ : S_A))
        · exact measurable_const
    have hx_out_meas : ∀ w, Measurable (fun ω_out : Out ↦ x_out ω_out w) := fun w ↦ by
      dsimp [x_out]; induction strictPrefixes w with
      | nil => exact measurable_const
      | cons z zs ih =>
        simp only [List.map_cons, List.sum_cons]; refine Measurable.add ?_ ih
        split_ifs with hz
        · exact (ENNReal.measurable_toReal.comp
              (measurable_fst.comp (measurable_pi_apply (⟨z, hz⟩ : S_A)))).smul
            (measurable_subtype_coe.comp
              (measurable_snd.comp (measurable_pi_apply (⟨z, hz⟩ : S_A))))
        · exact measurable_const
    have hsp_out_meas : ∀ w, Measurable (fun ω_out : Out ↦ sp_out ω_out w) := fun w ↦ by
      dsimp [sp_out]; refine (hb_out_meas w).add ?_
      split_ifs with hw
      · exact measurable_fst.comp (measurable_pi_apply (⟨w, hw⟩ : S_A))
      · exact measurable_const
    let G_out : Set Out :=
      (⋂ u ∈ A, {ω_out | b_out ω_out u ≤ ENNReal.ofReal t₁}) ∩
        (⋂ w : List Bool, if hw : w ∈ S_A then
          {ω_out | ¬ (b_out ω_out w ≤ ENNReal.ofReal t₁ ∧ ENNReal.ofReal t₁ < sp_out ω_out w)}
        else univ)
    have hG_out_meas : MeasurableSet G_out := by
      refine (Finset.measurableSet_biInter _ fun u _ ↦
        measurableSet_le (hb_out_meas u) measurable_const).inter (MeasurableSet.iInter fun w ↦ ?_)
      split_ifs with hw
      · exact ((measurableSet_le (hb_out_meas w) measurable_const).inter
          (measurableSet_lt measurable_const (hsp_out_meas w))).compl
      · exact MeasurableSet.univ
    let L_set : Set (Out × In) :=
      {p | p.1 ∈ G_out ∧ ∀ u : (A : Set (List Bool)),
        ENNReal.ofReal (t₁ - (b_out p.1 u.1).toReal) < (p.2 u []).1}
    let B_set : Set (Out × In) :=
      {p | p.1 ∈ G_out ∧ ∀ u : (A : Set (List Bool)),
        ENNReal.ofReal (t₁ - (b_out p.1 u.1).toReal) < (p.2 u []).1 ∧
          F (t₁ - (b_out p.1 u.1).toReal) (x_out p.1 u.1) (p.2 u)}
    have hL_meas : MeasurableSet L_set := by
      have heq : L_set = (G_out ×ˢ univ) ∩
          ⋂ u : (A : Set (List Bool)), {p : Out × In |
            ENNReal.ofReal (t₁ - (b_out p.1 u.1).toReal) < (p.2 u []).1} := by
        ext p; simp [L_set]
      rw [heq]; refine (hG_out_meas.prod MeasurableSet.univ).inter (MeasurableSet.iInter fun u ↦ ?_)
      exact measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_const.sub
          (ENNReal.measurable_toReal.comp ((hb_out_meas u.1).comp measurable_fst))))
        (measurable_fst.comp
          ((measurable_pi_apply []).comp ((measurable_pi_apply u).comp measurable_snd)))
    have hB_meas : MeasurableSet B_set := by
      have heq : B_set = L_set ∩
          ⋂ u : (A : Set (List Bool)), {p : Out × In |
            F (t₁ - (b_out p.1 u.1).toReal) (x_out p.1 u.1) (p.2 u)} := by
        ext p; simp only [B_set, L_set, Set.mem_ofPred_eq, mem_inter_iff, mem_iInter]
        exact ⟨fun ⟨hG, h⟩ ↦ ⟨⟨hG, fun u ↦ (h u).1⟩, fun u ↦ (h u).2⟩,
          fun ⟨⟨hG, h1⟩, h2⟩ ↦ ⟨hG, fun u ↦ ⟨h1 u, h2 u⟩⟩⟩
      rw [heq]; refine hL_meas.inter (MeasurableSet.iInter fun u ↦ ?_)
      exact hF_joint.preimage (((measurable_const.sub (ENNReal.measurable_toReal.comp
        ((hb_out_meas u.1).comp measurable_fst))).prodMk
        ((hx_out_meas u.1).comp measurable_fst)).prodMk
        ((measurable_pi_apply u).comp measurable_snd))
    have hb_eq : ∀ (ω : YuleSampleSpace D) (w : List Bool),
        (∀ z ∈ strictPrefixes w, z ∈ S_A) → b_out (S_A.domRestrict ω) w = yuleBirthTime w ω := by
      intro ω w hsub; rw [yuleBirthTime_def]; dsimp [b_out]; congr 1
      exact List.map_congr_left fun z hz ↦ by simp [hsub z hz]
    have hx_eq : ∀ (ω : YuleSampleSpace D) (w : List Bool),
        (∀ z ∈ strictPrefixes w, z ∈ S_A) → x_out (S_A.domRestrict ω) w = yuleBirthPos 0 w ω := by
      intro ω w hsub; rw [yuleBirthPos_def, zero_add]; dsimp [x_out]; congr 1
      exact List.map_congr_left fun z hz ↦ by simp [hsub z hz]
    have hsp_eq : ∀ (ω : YuleSampleSpace D) (w : List Bool),
        w ∈ S_A → sp_out (S_A.domRestrict ω) w = yuleSplitTime w ω := by
      intro ω w hw; rw [yuleSplitTime_def]; dsimp [sp_out]
      rw [hb_eq ω w (hSA_pref_closed w hw)]; simp only [hw, ↓reduceIte]
    have hleaf_iff : ∀ ω : YuleSampleSpace D, ω ∈ LeafEq A ↔ Φ ω ∈ L_set := by
      intro ω; have hb_u : ∀ u ∈ A, b_out (S_A.domRestrict ω) u = yuleBirthTime u ω :=
        fun u hu ↦ hb_eq ω u (hsp_in_SA u hu)
      have hsp_u : ∀ u ∈ A,
          (yuleBirthTime u ω ≤ ENNReal.ofReal t₁ ∧
            ENNReal.ofReal (t₁ - (yuleBirthTime u ω).toReal) < (ω u).1) ↔
          isYuleLeafAt t₁ u ω := by
        intro u _; rw [isYuleLeafAt_def, max_eq_left ht₁.le, yuleSplitTime_def]
        refine and_congr_right fun hbu ↦ ?_
        have hfin : yuleBirthTime u ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbu
        rw [ENNReal.ofReal_sub t₁ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · calc ENNReal.ofReal t₁
              = (ENNReal.ofReal t₁ - yuleBirthTime u ω) + yuleBirthTime u ω :=
                (tsub_add_cancel_of_le hbu).symm
            _ < (ω u).1 + yuleBirthTime u ω := ENNReal.add_lt_add_right hfin h
            _ = yuleBirthTime u ω + (ω u).1 := add_comm _ _
        · have hcomm_lt : ENNReal.ofReal t₁ < (ω u).1 + yuleBirthTime u ω := by
            rwa [add_comm]
          exact ENNReal.sub_lt_of_lt_add hbu hcomm_lt
      simp only [LeafEq, Set.mem_ofPred_eq, L_set, G_out, Φ, mem_inter_iff, mem_iInter]; constructor
      · intro hset; refine ⟨⟨fun u hu ↦ ?_, fun w ↦ ?_⟩, fun u ↦ ?_⟩
        · rw [hb_u u hu]; have hlu : isYuleLeafAt t₁ u ω := by
            have : u ∈ (A : Set (List Bool)) := hu; rwa [← hset] at this
          simpa [isYuleLeafAt_def, max_eq_left ht₁.le] using hlu.1
        · split_ifs with hw
          · change ¬ (b_out (S_A.domRestrict ω) w ≤ ENNReal.ofReal t₁ ∧
              ENNReal.ofReal t₁ < sp_out (S_A.domRestrict ω) w)
            rw [hb_eq ω w (hSA_pref_closed w hw), hsp_eq ω w hw]; intro ⟨h1, h2⟩
            have hlw : w ∈ {z | isYuleLeafAt t₁ z ω} := by
              simpa [isYuleLeafAt_def, max_eq_left ht₁.le] using And.intro h1 h2
            rw [hset] at hlw; exact hw w (Finset.mem_coe.mp hlw) ⟨[], by simp⟩
          · exact mem_univ _
        · rw [hb_u u.1 u.2, yuleShift_apply, List.append_nil]
          have hlu : isYuleLeafAt t₁ u.1 ω := by
            change u.1 ∈ {z | isYuleLeafAt t₁ z ω}; rw [hset]; exact u.2
          exact ((hsp_u u.1 u.2).mpr hlu).2
      · rintro ⟨⟨hb_all, hSA_not⟩, hsp_all⟩; ext w; simp only [Set.mem_ofPred_eq, Finset.mem_coe]
        constructor
        · intro hlw; by_contra hw_not
          have hw_SA : w ∈ S_A := fun u hu hpre ↦ by
            have hlu : isYuleLeafAt t₁ u ω := by
              rw [← hsp_u u hu]; refine ⟨by have := hb_all u hu; rwa [hb_u u hu] at this, ?_⟩
              have := hsp_all ⟨u, Finset.mem_coe.mpr hu⟩
              rwa [hb_u u hu, yuleShift_apply, List.append_nil] at this
            exact hw_not (isPrefix_eq_of_isYuleLeafAt hlu hlw hpre ▸ hu)
          have hnot := hSA_not w
          simp only [hw_SA, ↓reduceDIte] at hnot
          change ¬ (b_out (S_A.domRestrict ω) w ≤ ENNReal.ofReal t₁ ∧
            ENNReal.ofReal t₁ < sp_out (S_A.domRestrict ω) w) at hnot
          rw [hb_eq ω w (hSA_pref_closed w hw_SA), hsp_eq ω w hw_SA] at hnot
          rw [isYuleLeafAt_def, max_eq_left ht₁.le] at hlw; exact hnot hlw
        · intro hw; rw [← hsp_u w hw]
          refine ⟨by have := hb_all w hw; rwa [hb_u w hw] at this, ?_⟩
          have := hsp_all ⟨w, Finset.mem_coe.mpr hw⟩
          rwa [hb_u w hw, yuleShift_apply, List.append_nil] at this
    have hEA_sub_B : E_A ⟨A, hA_pf, hA_card⟩ ⊆ Φ ⁻¹' B_set := by
      intro ω ⟨hleaf, hF⟩; have hL := (hleaf_iff ω).mp hleaf
      refine ⟨hL.1, fun u ↦ ⟨hL.2 u, ?_⟩⟩
      rw [hb_eq ω u.1 (hsp_in_SA u.1 u.2), hx_eq ω u.1 (hsp_in_SA u.1 u.2)]; exact hF u.1 u.2
    let μ_out := P.map S_A.domRestrict
    let μ_in := Measure.infinitePi fun _ : (A : Set (List Bool)) ↦ P
    have hq_pow_le : ENNReal.ofReal q ^ A.card ≤ ENNReal.ofReal (q ^ ⌈M⌉₊) := by
      rw [← ENNReal.ofReal_pow hq.1]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hq.1 hq.2 (Nat.ceil_le.mpr hA_card.le))
    calc P (E_A ⟨A, hA_pf, hA_card⟩) ≤ P (Φ ⁻¹' B_set) := measure_mono hEA_sub_B
      _ = (μ_out.prod μ_in) B_set := by rw [← Measure.map_apply hΦ_meas hB_meas, hΦ_law]
      _ = ∫⁻ ω_out, μ_in (Prod.mk ω_out ⁻¹' B_set) ∂μ_out := Measure.prod_apply hB_meas
      _ ≤ ∫⁻ ω_out, μ_in (Prod.mk ω_out ⁻¹' L_set) * ENNReal.ofReal (q ^ ⌈M⌉₊) ∂μ_out := by
          refine lintegral_mono fun ω_out ↦ ?_
          by_cases hG : ω_out ∈ G_out
          · have hsec_B : Prod.mk ω_out ⁻¹' B_set =
                ((Finset.univ : Finset idx) : Set idx).pi fun u : idx ↦
                  Set.ofPred fun ω' : YuleSampleSpace D ↦
                    ENNReal.ofReal (t₁ - (b_out ω_out u.1).toReal) < (ω' []).1 ∧
                    F (t₁ - (b_out ω_out u.1).toReal) (x_out ω_out u.1) ω' := by
              ext ω_in
              change (ω_out ∈ G_out ∧ ∀ u : idx, _) ↔
                ∀ u ∈ ((Finset.univ : Finset idx) : Set idx), _
              exact ⟨fun h u _ ↦ h.2 u, fun h ↦ ⟨hG, fun u ↦ h u (Finset.mem_univ u)⟩⟩
            have hsec_L : Prod.mk ω_out ⁻¹' L_set =
                ((Finset.univ : Finset idx) : Set idx).pi fun u : idx ↦
                  Set.ofPred fun ω' : YuleSampleSpace D ↦
                    ENNReal.ofReal (t₁ - (b_out ω_out u.1).toReal) < (ω' []).1 := by
              ext ω_in
              change (ω_out ∈ G_out ∧ ∀ u : idx, _) ↔
                ∀ u ∈ ((Finset.univ : Finset idx) : Set idx), _
              exact ⟨fun h u _ ↦ h.2 u, fun h ↦ ⟨hG, fun u ↦ h u (Finset.mem_univ u)⟩⟩
            have hmeas_B : ∀ u : idx, MeasurableSet
                {ω' : YuleSampleSpace D |
                  ENNReal.ofReal (t₁ - (b_out ω_out u.1).toReal) < (ω' []).1 ∧
                  F (t₁ - (b_out ω_out u.1).toReal) (x_out ω_out u.1) ω'} := fun u ↦ by
              rw [Set.ofPred_and]
              exact (measurableSet_lt measurable_const
                (measurable_fst.comp (measurable_pi_apply []))).inter
                (((measurable_const (a := (t₁ - (b_out ω_out u.1).toReal,
                  x_out ω_out u.1))).prodMk measurable_id) hF_joint)
            have hmeas_L : ∀ u : idx, MeasurableSet
                {ω' : YuleSampleSpace D |
                  ENNReal.ofReal (t₁ - (b_out ω_out u.1).toReal) < (ω' []).1} := fun _ ↦
              measurableSet_lt measurable_const (measurable_fst.comp (measurable_pi_apply []))
            rw [hsec_B, hsec_L,
              Measure.infinitePi_pi _ fun u _ ↦ hmeas_B u,
              Measure.infinitePi_pi _ fun u _ ↦ hmeas_L u]
            have hterm : ∀ u : idx,
                P {ω' | ENNReal.ofReal (t₁ - (b_out ω_out u.1).toReal) < (ω' []).1 ∧
                    F (t₁ - (b_out ω_out u.1).toReal) (x_out ω_out u.1) ω'} ≤
                  P {ω' | ENNReal.ofReal (t₁ - (b_out ω_out u.1).toReal) < (ω' []).1} *
                    ENNReal.ofReal q := by
              intro u
              have hbu_le : b_out ω_out u.1 ≤ ENNReal.ofReal t₁ :=
                (mem_iInter₂.mp hG.1 u.1 u.2 : b_out ω_out u.1 ≤ ENNReal.ofReal t₁)
              have hs_nn : 0 ≤ t₁ - (b_out ω_out u.1).toReal :=
                sub_nonneg.mpr ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hbu_le).trans_eq
                  (ENNReal.toReal_ofReal ht₁.le))
              have hfib := hF_fib (t₁ - (b_out ω_out u.1).toReal) (x_out ω_out u.1)
                ⟨hs_nn, sub_le_self t₁ ENNReal.toReal_nonneg⟩
              have hfib_enn : P {ω' | ENNReal.ofReal (t₁ - (b_out ω_out u.1).toReal) < (ω' []).1 ∧
                  F (t₁ - (b_out ω_out u.1).toReal) (x_out ω_out u.1) ω'} ≤
                  ENNReal.ofReal (Real.exp (-lam * (t₁ - (b_out ω_out u.1).toReal)) * q) := by
                rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
                exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hfib)
              have hwait_p : P {ω' | ENNReal.ofReal (t₁ - (b_out ω_out u.1).toReal) < (ω' []).1} =
                  ENNReal.ofReal (Real.exp (-lam * (t₁ - (b_out ω_out u.1).toReal))) := by
                rw [show {ω' : YuleSampleSpace D |
                    ENNReal.ofReal (t₁ - (b_out ω_out u.1).toReal) < (ω' []).1} =
                    (fun ω' ↦ (ω' []).1) ⁻¹' Ioi (ENNReal.ofReal _) from rfl,
                  (measurePreserving_fst_eval_yuleMeasure D lam []).measure_preimage
                    measurableSet_Ioi.nullMeasurableSet, expWaitingMeasure_Ioi_ofReal hlam.le hs_nn]
              rw [hwait_p, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]; exact hfib_enn
            calc (∏ u : idx, P {ω' | ENNReal.ofReal (t₁ - (b_out ω_out u.1).toReal) < (ω' []).1 ∧
                    F (t₁ - (b_out ω_out u.1).toReal) (x_out ω_out u.1) ω'})
                ≤ ∏ u : idx, (P {ω' | ENNReal.ofReal (t₁ - (b_out ω_out u.1).toReal) < (ω' []).1} *
                    ENNReal.ofReal q) :=
                  Finset.prod_le_prod fun u _ ↦ hterm u
              _ = (∏ u : idx, P {ω' | ENNReal.ofReal (t₁ - (b_out ω_out u.1).toReal) < (ω' []).1}) *
                    ENNReal.ofReal q ^ A.card := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const]
                  congr 2; exact Finset.card_attach
              _ ≤ (∏ u : idx, P {ω' | ENNReal.ofReal (t₁ - (b_out ω_out u.1).toReal) < (ω' []).1}) *
                    ENNReal.ofReal (q ^ ⌈M⌉₊) := by gcongr
          · have hempty : Prod.mk ω_out ⁻¹' B_set = ∅ := by
              ext ω_in
              change (ω_out ∈ G_out ∧ _) ↔ False
              exact ⟨fun h ↦ hG h.1, False.elim⟩
            rw [hempty, measure_empty]; simp
      _ = (μ_out.prod μ_in) L_set * ENNReal.ofReal (q ^ ⌈M⌉₊) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← Measure.prod_apply hL_meas]
      _ = P (LeafEq A) * ENNReal.ofReal (q ^ ⌈M⌉₊) := by
          have hpreL : Φ ⁻¹' L_set = LeafEq A := Set.ext fun ω ↦ (hleaf_iff ω).symm
          rw [← hΦ_law, Measure.map_apply hΦ_meas hL_meas, hpreL]
  rw [measureReal_def, ← ENNReal.toReal_ofReal (pow_nonneg hq.1 _)]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
  calc P E ≤ P (⋃ A : PrefixFreeFinsets, E_A A) := measure_mono hE_sub
    _ ≤ ∑' A : PrefixFreeFinsets, P (E_A A) := measure_iUnion_le _
    _ ≤ ∑' A : PrefixFreeFinsets, P (LeafEq A.1) * ENNReal.ofReal (q ^ ⌈M⌉₊) :=
        tsum_le_tsum hEA_bound
    _ = (∑' A : PrefixFreeFinsets, P (LeafEq A.1)) * ENNReal.ofReal (q ^ ⌈M⌉₊) :=
        ENNReal.tsum_mul_right
    _ = P (⋃ A : PrefixFreeFinsets, LeafEq A.1) * ENNReal.ofReal (q ^ ⌈M⌉₊) := by
        rw [measure_iUnion hLeaf_disj fun A ↦ hLeaf_meas A.1]
    _ ≤ 1 * ENNReal.ofReal (q ^ ⌈M⌉₊) := by gcongr; exact prob_le_one
    _ = ENNReal.ofReal (q ^ ⌈M⌉₊) := one_mul _

/-- Lower-tail exponential bound on the active leaf count at time `t₁`. -/
theorem prob_yuleLeafCount_le_exp_bound (D : ℕ) [NeZero D]
    {lam t₁ a : ℝ} (hlam : 0 < lam) (ht₁ : 0 < t₁) (ha₀ : 0 < a) (ha₁ : a < 1) :
    (yuleMeasure D lam).real
        {ω | (yuleLeafCount D t₁ ω : ℝ) ≤ Real.exp (a * t₁ * lam)} ≤
      Real.exp (-(1 - a) * t₁ * lam) *
        (1 + ∑' n : ℕ, Real.exp (-(n + 1 : ℝ) * t₁ * lam) / ((n + 2 : ℕ) : ℝ)) := by
  let y := Real.exp (-lam * t₁)
  have hy_mem : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩
  have hlaw_N : HasLaw (yuleLeafCount D t₁) (firstSuccessMeasure y) (yuleMeasure D lam) :=
    hasLaw_firstSuccessMeasure_of_pmf (measurable_yuleLeafCount D t₁).aemeasurable
      ⟨hy_mem.1, hy_mem.2.le⟩ fun k hk ↦ yuleMeasure_real_yuleLeafCount_eq D hlam.le ht₁.le hk
  have hM_eq : (1 : ℝ) * y ^ (-a) = Real.exp (a * t₁ * lam) := by
    rw [one_mul, Real.rpow_def_of_pos hy_mem.1]; dsimp [y]; rw [Real.log_exp]; congr 1; ring
  have hts := hasLaw_firstSuccessMeasure_real_le_mul_tsum hlaw_N hy_mem ha₀ ha₁ zero_lt_one
  rw [hM_eq, one_mul] at hts; refine hts.trans_eq ?_
  rw [(summable_rpow_sub_div_succ hy_mem a).tsum_eq_zero_add]
  have h0 : y ^ (((0 : ℕ) : ℝ) + 1 - a) / ((0 + 1 : ℕ) : ℝ) = Real.exp (-(1 - a) * t₁ * lam) := by
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, div_one]
    rw [Real.rpow_def_of_pos hy_mem.1]; dsimp [y]; rw [Real.log_exp]; congr 1; ring
  have htsum_eq :
      ∑' b : ℕ, y ^ (((b + 1 : ℕ) : ℝ) + 1 - a) / ((b + 1 + 1 : ℕ) : ℝ) =
      Real.exp (-(1 - a) * t₁ * lam) *
        ∑' n : ℕ, Real.exp (-(n + 1 : ℝ) * t₁ * lam) / ((n + 2 : ℕ) : ℝ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hexp : y ^ (((n + 1 : ℕ) : ℝ) + 1 - a) =
        Real.exp (-(1 - a) * t₁ * lam) * Real.exp (-(n + 1 : ℝ) * t₁ * lam) := by
      rw [Real.rpow_def_of_pos hy_mem.1, ← Real.exp_add]; dsimp [y]; rw [Real.log_exp]
      congr 1; push_cast; ring
    rw [hexp, mul_div_assoc]
  rw [h0, htsum_eq, ← mul_one_add]

end SubtreeConditioning

/-! ### 2. Proposition 4.4, Lemma 4.5, Corollary 4.6, and Theorem 1.1 -/

section RadiusBounds

private lemma yuleMeasure_real_yuleTreeRadius_one_le_zero_of_pos (D : ℕ) [NeZero D]
    {lam : ℝ} (hlam : 0 < lam) :
    (yuleMeasure D lam).real {ω | yuleTreeRadius 1 ω ≤ 0} = 0 := by
  have hsub : {ω : YuleSampleSpace D | yuleTreeRadius 1 ω ≤ 0} ⊆ {ω | (ω []).1 ≤ 0} := by
    intro ω hle; by_contra hnot; change ¬ (ω []).1 ≤ 0 at hnot; rw [not_le] at hnot
    by_cases htop : (ω []).1 = ⊤
    · have ht_mem : (1 : ℝ) • ((ω []).2 : EuclideanSpace ℝ (Fin D)) ∈ yuleTreeSet 0 1 ω := by
        rw [yuleTreeSet_of_lt_root_wait 0 zero_le_one (by simp [htop])]
        exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
      have hnorm : ‖(1 : ℝ) • ((ω []).2 : EuclideanSpace ℝ (Fin D))‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_one, norm_eq_of_mem_sphere, mul_one]
      linarith [(hnorm ▸ norm_le_yuleTreeRadius ht_mem).trans hle]
    · let s := min 1 ((ω []).1).toReal
      have hs_pos : 0 < s := lt_min zero_lt_one (ENNReal.toReal_pos hnot.ne' htop)
      have hs_le : ENNReal.ofReal s ≤ (ω []).1 :=
        (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq (ENNReal.ofReal_toReal htop)
      have hs_mem : s • ((ω []).2 : EuclideanSpace ℝ (Fin D)) ∈ yuleTreeSet 0 1 ω := by
        refine subset_yuleTreeSet_yuleNodeSeg 0 1 [] ω ?_
        rw [yuleNodeSeg_def, max_eq_left zero_le_one, ite_eq_left (by simp),
          yuleSegLen_of_pos zero_lt_one, yuleSplitTime_nil, yuleBirthTime_nil, tsub_zero]
        refine ⟨s, ⟨hs_pos.le, ?_⟩, by simp⟩
        rw [ENNReal.toReal_min ENNReal.ofReal_ne_top htop, ENNReal.toReal_ofReal zero_le_one]
      have hnorm : ‖s • ((ω []).2 : EuclideanSpace ℝ (Fin D))‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le, norm_eq_of_mem_sphere, mul_one]
      linarith [(hnorm ▸ norm_le_yuleTreeRadius hs_mem).trans hle]
  have hnull : yuleMeasure D lam {ω | (ω []).1 ≤ 0} = 0 := by
    rw [show {ω : YuleSampleSpace D | (ω []).1 ≤ 0} =
        (fun ω ↦ (ω []).1) ⁻¹' Iic 0 from rfl,
      (measurePreserving_fst_eval_yuleMeasure D lam []).measure_preimage
        measurableSet_Iic.nullMeasurableSet, ← ENNReal.ofReal_zero,
      expWaitingMeasure_Iic_ofReal hlam.le le_rfl]; simp
  rw [measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero]

private lemma yuleMeasure_real_yuleTreeRadius_one_eq_zero (D : ℕ) [NeZero D]
    {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 < r) (hr1 : r < 1) :
    (yuleMeasure D lam).real {ω | yuleTreeRadius 1 ω = r} = 0 := by
  have hmap := yuleMeasure_map_yuleTreeRadius_div D zero_le_one hlam (lam * 1)
  rw [one_mul, mul_div_cancel_left₀ 1 hlam.ne'] at hmap
  have hev := congrArg (fun ν : Measure ℝ ↦ ν.real {r}) hmap
  rw [map_measureReal_apply ((measurable_yuleTreeRadius D (lam * 1)).div_const lam)
        (measurableSet_singleton r),
      map_measureReal_apply (measurable_yuleTreeRadius D 1) (measurableSet_singleton r)] at hev
  rw [show {ω : YuleSampleSpace D | yuleTreeRadius 1 ω = r} =
        yuleTreeRadius 1 ⁻¹' {r} from rfl,
    ← hev, show (fun ω ↦ yuleTreeRadius (lam * 1) ω / lam) ⁻¹' {r} =
      {ω | yuleTreeRadius (lam * 1) ω = lam * r} by ext ω; simp [div_eq_iff hlam.ne', mul_comm],
    measureReal_def, yuleMeasure_one_yuleTreeRadius_eq_zero D (mul_pos hlam hr0)
      (mul_lt_mul_of_pos_left (by linarith) hlam), ENNReal.toReal_zero]

private lemma half_le_uniformSphereMeasure_inner_nonneg (D : ℕ) [NeZero D]
    (x : EuclideanSpace ℝ (Fin D)) :
    (1 / 2 : ℝ) ≤ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))).real
      {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 |
        0 ≤ ⟪x, (ν : EuclideanSpace ℝ (Fin D))⟫_ℝ} := by
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp (NeZero.pos D)
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) := inferInstance
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))
  let g : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) := LinearIsometryEquiv.neg ℝ
  let negSph : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 :=
    Subtype.map g (fun y hy ↦ by simpa using hy)
  have hneg_meas : Measurable negSph := g.continuous.measurable.subtype_map _
  have hneg_map : μ.map negSph = μ := g.map_uniformSphereMeasure
  let S_pos := {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 |
    0 ≤ ⟪x, (ν : EuclideanSpace ℝ (Fin D))⟫_ℝ}
  let S_neg := {ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 |
    ⟪x, (ν : EuclideanSpace ℝ (Fin D))⟫_ℝ ≤ 0}
  have hS_pos_meas : MeasurableSet S_pos :=
    measurableSet_le measurable_const
      ((continuous_const.inner continuous_subtype_val).measurable)
  have heq_prob : μ.real S_neg = μ.real S_pos := by
    have hpre : negSph ⁻¹' S_pos = S_neg := by
      ext ν
      change 0 ≤ ⟪x, -(ν : EuclideanSpace ℝ (Fin D))⟫_ℝ ↔
        ⟪x, (ν : EuclideanSpace ℝ (Fin D))⟫_ℝ ≤ 0
      rw [inner_neg_right]; exact neg_nonneg
    rw [← hpre, ← map_measureReal_apply hneg_meas hS_pos_meas, hneg_map]
  have huniv : S_pos ∪ S_neg = Set.univ := by
    ext ν; simp only [mem_union, S_pos, S_neg, Set.mem_ofPred_eq, mem_univ, iff_true]
    exact le_total 0 ⟪x, (ν : EuclideanSpace ℝ (Fin D))⟫_ℝ
  have huniv_m : μ.real Set.univ = 1 := probReal_univ
  have hsum : (1 : ℝ) ≤ μ.real S_pos + μ.real S_neg :=
    calc (1 : ℝ) = μ.real Set.univ := huniv_m.symm
      _ = μ.real (S_pos ∪ S_neg) := by rw [huniv]
      _ ≤ μ.real S_pos + μ.real S_neg := measureReal_union_le S_pos S_neg
  linarith

/-- **Proposition 4.4**: for `D ≥ 1`, `0 < α`, and `0 < ε`, there
exists `lam₀ > 0` such that $\mathbb{P}(\mathcal{R}_\lambda(1) \le 1/2 - \epsilon) \le
(1 + \alpha) e^{-\epsilon \lambda}$ for all `lam ≥ lam₀`. -/
theorem exists_lambda_prob_yuleTreeRadius_le_half_sub (D : ℕ) [NeZero D]
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀,
      (yuleMeasure D lam).real {ω | yuleTreeRadius 1 ω ≤ 1 / 2 - ε} ≤
        (1 + α) * Real.exp (-ε * lam) := by
  by_cases hε_half : 1 / 2 ≤ ε
  · refine ⟨1, zero_lt_one, fun lam hlam ↦ ?_⟩
    have hsub : {ω : YuleSampleSpace D | yuleTreeRadius 1 ω ≤ 1 / 2 - ε} ⊆
        {ω | yuleTreeRadius 1 ω ≤ 0} := fun ω h ↦ by
      change yuleTreeRadius 1 ω ≤ 1 / 2 - ε at h; change yuleTreeRadius 1 ω ≤ 0; linarith
    rw [le_antisymm ((measureReal_mono hsub).trans_eq
      (yuleMeasure_real_yuleTreeRadius_one_le_zero_of_pos D (zero_lt_one.trans_le hlam)))
      measureReal_nonneg]
    positivity
  push Not at hε_half
  let t₁ : ℝ := 1 / 2 + ε; let c : ℝ := 1 / 2 - ε
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; linarith
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_lt1 : c < 1 := by dsimp [c]; linarith
  have ht₁_add_c : t₁ + c = 1 := by dsimp [t₁, c]; ring
  let S_tail : ℝ → ℝ := fun lam ↦
    ∑' n : ℕ, Real.exp (-(n + 1 : ℝ) * t₁ * lam) / ((n + 2 : ℕ) : ℝ)
  let B_term : ℝ → ℝ := fun lam ↦ Real.exp (ε * lam - (1 / 4) * Real.exp (ε * lam))
  have hB_tend : Tendsto B_term atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ u - (1 / 4) * Real.exp u) atTop atBot := by
      have hdiv : Tendsto (fun u : ℝ ↦ Real.exp u * (u * Real.exp (-u) - 1 / 4)) atTop atBot := by
        refine Tendsto.atTop_mul_neg (by norm_num : -(1 / 4 : ℝ) < 0) Real.tendsto_exp_atTop ?_
        have hq := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        simp only [pow_one] at hq
        simpa using hq.sub tendsto_const_nhds
      refine hdiv.congr fun u ↦ ?_
      have hmul : Real.exp u * (u * Real.exp (-u)) = u * (Real.exp u * Real.exp (-u)) := by ring
      rw [mul_sub, hmul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]; ring
    exact Real.tendsto_exp_atBot.comp (h1.comp (tendsto_id.const_mul_atTop hε))
  have hsum_tend : Tendsto (fun lam ↦ S_tail lam + B_term lam) atTop (𝓝 0) := by
    simpa only [add_zero] using (firstSuccess_tail_series_tendsto_zero ht₁_pos).add hB_tend
  obtain ⟨L1, hL1⟩ := eventually_atTop.mp (hsum_tend.eventually (Iio_mem_nhds hα))
  refine ⟨max L1 1, by positivity, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_right L1 1).trans hlam)
  let P := yuleMeasure D lam
  have _ : IsProbabilityMeasure P := inferInstance
  let a : ℝ := 1 / (1 + 2 * ε)
  have ha₀ : 0 < a := by dsimp [a]; positivity
  have ha₁ : a < 1 := by dsimp [a]; rw [div_lt_one (by positivity)]; linarith
  have hat₁ : a * t₁ = 1 / 2 := by
    dsimp [a, t₁]; field_simp [show 1 + 2 * ε ≠ 0 by positivity]
  have h1at₁ : (1 - a) * t₁ = ε := by
    dsimp [a, t₁]; field_simp [show 1 + 2 * ε ≠ 0 by positivity]; ring
  let M : ℝ := Real.exp (lam / 2)
  have hlow_N : P.real {ω | (yuleLeafCount D t₁ ω : ℝ) ≤ M} ≤
      Real.exp (-ε * lam) * (1 + S_tail lam) := by
    have hb := prob_yuleLeafCount_le_exp_bound D hlam_pos ht₁_pos ha₀ ha₁
    rw [hat₁, show (1 / 2 : ℝ) * lam = lam / 2 by ring, neg_mul, h1at₁] at hb; exact hb
  let q : ℝ := 1 - (1 / 2) * Real.exp (-lam * c)
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := by
    have he : 0 < Real.exp (-lam * c) := Real.exp_pos _
    have he1 : Real.exp (-lam * c) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  let F : ℝ → EuclideanSpace ℝ (Fin D) → YuleSampleSpace D → Prop := fun s x ω' ↦
    ¬ (0 ≤ ⟪x, ((ω' []).2 : EuclideanSpace ℝ (Fin D))⟫_ℝ ∧ ENNReal.ofReal (s + c) < (ω' []).1)
  have hF_joint : MeasurableSet
      {p : (ℝ × EuclideanSpace ℝ (Fin D)) × YuleSampleSpace D | F p.1.1 p.1.2 p.2} := by
    have hev0 : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin D)) × YuleSampleSpace D ↦ p.2 []) :=
      (continuous_apply []).comp continuous_snd
    have h1 : MeasurableSet {p : (ℝ × EuclideanSpace ℝ (Fin D)) × YuleSampleSpace D |
        0 ≤ ⟪p.1.2, ((p.2 []).2 : EuclideanSpace ℝ (Fin D))⟫_ℝ} :=
      measurableSet_le measurable_const
        ((continuous_snd.comp continuous_fst).inner (continuous_subtype_val.comp
          (continuous_snd.comp hev0))).measurable
    have h2 : MeasurableSet {p : (ℝ × EuclideanSpace ℝ (Fin D)) × YuleSampleSpace D |
        ENNReal.ofReal (p.1.1 + c) < (p.2 []).1} :=
      measurableSet_lt
        (ENNReal.measurable_ofReal.comp ((measurable_fst.comp measurable_fst).add measurable_const))
        (measurable_fst.comp ((measurable_pi_apply []).comp measurable_snd))
    exact (h1.inter h2).compl
  have hF_fib : ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin D)), s ∈ Icc 0 t₁ →
      P.real {ω' | ENNReal.ofReal s < (ω' []).1 ∧ F s x ω'} ≤ Real.exp (-lam * s) * q := by
    intro s x hs
    have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp (NeZero.pos D)
    have : Nontrivial (EuclideanSpace ℝ (Fin D)) := inferInstance
    let μ_sph := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))
    let G_dir : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :=
      {ν | 0 ≤ ⟪x, (ν : EuclideanSpace ℝ (Fin D))⟫_ℝ}
    have hG_meas : MeasurableSet G_dir :=
      measurableSet_le measurable_const ((continuous_const.inner continuous_subtype_val).measurable)
    let ev : YuleSampleSpace D → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 :=
      fun ω' ↦ ω' []
    have hev_law : P.map ev = (expWaitingMeasure lam).prod μ_sph :=
      (measurePreserving_eval_yuleMeasure D lam []).map_eq
    let S_box : Set (ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :=
      (Ioi (ENNReal.ofReal s) ×ˢ univ) \ (Ioi (ENNReal.ofReal (s + c)) ×ˢ G_dir)
    have hS_meas : MeasurableSet S_box :=
      (measurableSet_Ioi.prod MeasurableSet.univ).diff (measurableSet_Ioi.prod hG_meas)
    have hpre : {ω' : YuleSampleSpace D | ENNReal.ofReal s < (ω' []).1 ∧ F s x ω'} =
        ev ⁻¹' S_box := by
      ext ω'; simp only [ev, S_box, F, G_dir, Set.mem_ofPred_eq, mem_preimage, Set.mem_sdiff,
        mem_prod, mem_Ioi, mem_univ, and_true, not_and]
      exact and_congr_right fun _ ↦ ⟨fun h h2 h1 ↦ h h1 h2, fun h h1 h2 ↦ h h2 h1⟩
    have hsub_box : Ioi (ENNReal.ofReal (s + c)) ×ˢ G_dir ⊆ Ioi (ENNReal.ofReal s) ×ˢ univ := by
      rintro ⟨τ, ν⟩ ⟨hτ, _⟩
      exact ⟨((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.1).mpr (by linarith)).trans hτ, mem_univ _⟩
    have hbox_meas : ((expWaitingMeasure lam).prod μ_sph) S_box =
        ENNReal.ofReal (Real.exp (-lam * s) - Real.exp (-lam * (s + c))) +
          ENNReal.ofReal (Real.exp (-lam * (s + c))) * μ_sph G_dirᶜ := by
      rw [measure_sdiff hsub_box (measurableSet_Ioi.prod hG_meas).nullMeasurableSet
        (measure_ne_top _ _), Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
        expWaitingMeasure_Ioi_ofReal hlam_pos.le hs.1,
        expWaitingMeasure_Ioi_ofReal hlam_pos.le (by linarith [hs.1])]
      have hprob_G : μ_sph G_dir + μ_sph G_dirᶜ = 1 :=
        (measure_add_measure_compl hG_meas).trans measure_univ
      have hsc : -lam * (s + c) = -lam * s + -lam * c := by ring
      have hexp_diff : ENNReal.ofReal (Real.exp (-lam * s)) =
          ENNReal.ofReal (Real.exp (-lam * s) - Real.exp (-lam * s + -lam * c)) +
            ENNReal.ofReal (Real.exp (-lam * s + -lam * c)) := by
        rw [← hsc, ← ENNReal.ofReal_add (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
          (Real.exp_nonneg _), sub_add_cancel]
      have hB_split : ENNReal.ofReal (Real.exp (-lam * s + -lam * c)) =
          ENNReal.ofReal (Real.exp (-lam * s + -lam * c)) * μ_sph G_dirᶜ +
            ENNReal.ofReal (Real.exp (-lam * s + -lam * c)) * μ_sph G_dir :=
        calc ENNReal.ofReal (Real.exp (-lam * s + -lam * c))
            = ENNReal.ofReal (Real.exp (-lam * s + -lam * c)) *
                (μ_sph G_dirᶜ + μ_sph G_dir) := by
              rw [add_comm (μ_sph G_dirᶜ), hprob_G, mul_one]
          _ = ENNReal.ofReal (Real.exp (-lam * s + -lam * c)) * μ_sph G_dirᶜ +
              ENNReal.ofReal (Real.exp (-lam * s + -lam * c)) * μ_sph G_dir :=
              mul_add _ _ _
      rw [hsc, hexp_diff]
      conv_lhs => arg 1; arg 2; rw [hB_split]
      rw [← add_assoc, ENNReal.add_sub_cancel_right
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ← hsc]
    rw [measureReal_def, hpre,
      ← Measure.map_apply (measurePreserving_eval_yuleMeasure D lam []).measurable hS_meas,
      hev_law, hbox_meas, ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))),
      ENNReal.toReal_ofReal (Real.exp_nonneg _), ← measureReal_def]
    have hcompl_G : μ_sph.real G_dirᶜ ≤ 1 / 2 := by
      rw [probReal_compl_eq_one_sub hG_meas]
      linarith [half_le_uniformSphereMeasure_inner_nonneg D x]
    have hexp_split : Real.exp (-lam * (s + c)) = Real.exp (-lam * s) * Real.exp (-lam * c) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : Real.exp (-lam * (s + c)) * μ_sph.real G_dirᶜ ≤
        Real.exp (-lam * (s + c)) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hcompl_G (Real.exp_nonneg _)
    dsimp [q]; rw [hexp_split] at h1 ⊢; linarith
  have hsub_high :
      {ω : YuleSampleSpace D | M < (yuleLeafCount D t₁ ω : ℝ) ∧ yuleTreeRadius 1 ω < c} ⊆
      {ω | M < (yuleLeafCount D t₁ ω : ℝ) ∧
        ∀ u : List Bool, isYuleLeafAt t₁ u ω →
          F (t₁ - (yuleBirthTime u ω).toReal) (yuleBirthPos 0 u ω) (yuleShift u ω)} := by
    rintro ω ⟨hM_lt, hrad_lt⟩
    refine ⟨hM_lt, fun u hleaf ⟨hinner, hwait⟩ ↦ ?_⟩
    rw [isYuleLeafAt_def, max_eq_left ht₁_pos.le] at hleaf
    have hbu_le1 : yuleBirthTime u ω ≤ ENNReal.ofReal 1 :=
      hleaf.1.trans (ENNReal.ofReal_le_ofReal (by linarith))
    have hfin_u : yuleBirthTime u ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbu_le1
    have hsub_eq : ENNReal.ofReal (t₁ - (yuleBirthTime u ω).toReal) =
        ENNReal.ofReal t₁ - yuleBirthTime u ω := by
      rw [ENNReal.ofReal_sub t₁ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin_u]
    have h1_le_sp : ENNReal.ofReal 1 ≤ yuleSplitTime u ω := by
      rw [show ENNReal.ofReal 1 = ENNReal.ofReal (t₁ + c) by rw [ht₁_add_c],
        yuleSplitTime_def, ENNReal.ofReal_add ht₁_pos.le hc_pos.le]
      have hsum_le : ENNReal.ofReal t₁ + ENNReal.ofReal c ≤
          yuleBirthTime u ω + ENNReal.ofReal (t₁ - (yuleBirthTime u ω).toReal + c) := by
        rw [ENNReal.ofReal_add (sub_nonneg.mpr ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
          hleaf.1).trans_eq (ENNReal.toReal_ofReal ht₁_pos.le))) hc_pos.le,
          hsub_eq, ← add_assoc, add_tsub_cancel_of_le hleaf.1]
      have hwait_le : ENNReal.ofReal (t₁ - (yuleBirthTime u ω).toReal + c) ≤ (ω u).1 :=
        (by simpa using hwait :
          ENNReal.ofReal (t₁ - (yuleBirthTime u ω).toReal + c) < (ω u).1).le
      exact hsum_le.trans (add_le_add_right hwait_le _)
    have hlen_ge : c ≤ yuleSegLen 1 u ω := by
      rw [yuleSegLen_of_pos zero_lt_one, min_eq_left h1_le_sp,
        ENNReal.toReal_sub_of_le hbu_le1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal zero_le_one]
      have hbt_le_t₁ : (yuleBirthTime u ω).toReal ≤ t₁ := (ENNReal.toReal_mono
        ENNReal.ofReal_ne_top hleaf.1).trans_eq (ENNReal.toReal_ofReal ht₁_pos.le)
      linarith
    have hpt_mem : yuleBirthPos 0 u ω + c • ((ω u).2 : EuclideanSpace ℝ (Fin D)) ∈
        yuleTreeSet 0 1 ω := by
      refine subset_yuleTreeSet_yuleNodeSeg 0 1 u ω ?_
      rw [yuleNodeSeg_def, max_eq_left zero_le_one, ite_eq_left hbu_le1]
      exact ⟨c, ⟨hc_pos.le, hlen_ge⟩, rfl⟩
    have hinner' : 0 ≤ ⟪yuleBirthPos 0 u ω, ((ω u).2 : EuclideanSpace ℝ (Fin D))⟫_ℝ := by
      simpa using hinner
    have hsq : c ^ 2 ≤ ‖yuleBirthPos 0 u ω + c • ((ω u).2 : EuclideanSpace ℝ (Fin D))‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hc_pos.le,
        norm_eq_of_mem_sphere (ω u).2, mul_one, real_inner_smul_right]
      nlinarith [sq_nonneg ‖yuleBirthPos 0 u ω‖, mul_nonneg hinner' hc_pos.le]
    have hnorm_ge : c ≤ ‖yuleBirthPos 0 u ω + c • ((ω u).2 : EuclideanSpace ℝ (Fin D))‖ := by
      nlinarith [norm_nonneg (yuleBirthPos 0 u ω + c • ((ω u).2 : EuclideanSpace ℝ (Fin D)))]
    linarith [hnorm_ge.trans (norm_le_yuleTreeRadius hpt_mem)]
  have hhigh_bound : P.real {ω | M < (yuleLeafCount D t₁ ω : ℝ) ∧ yuleTreeRadius 1 ω < c} ≤
      Real.exp (-ε * lam) * B_term lam := by
    have hcond := (measureReal_mono hsub_high).trans
      (yuleMeasure_real_yuleLeafCount_gt_and_forall_le D hlam_pos ht₁_pos (Real.exp_pos _) hq_mem
        hF_joint hF_fib)
    have hq_exp : q ≤ Real.exp (-(1 / 2) * Real.exp (-lam * c)) := by
      simpa [q, sub_eq_add_neg, add_comm] using
        Real.add_one_le_exp (-(1 / 2) * Real.exp (-lam * c))
    have hpow_exp : q ^ ⌈M⌉₊ ≤ Real.exp (-(1 / 4) * Real.exp (ε * lam)) := by
      calc q ^ ⌈M⌉₊ ≤ (Real.exp (-(1 / 2) * Real.exp (-lam * c))) ^ ⌈M⌉₊ :=
            pow_le_pow_left₀ hq_mem.1 hq_exp _
        _ = Real.exp ((⌈M⌉₊ : ℝ) * (-(1 / 2) * Real.exp (-lam * c))) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (M * (-(1 / 2) * Real.exp (-lam * c))) := by
            refine Real.exp_le_exp.mpr ?_
            have hceil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
            have hneg : -(1 / 2) * Real.exp (-lam * c) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_nonneg _)
            nlinarith
        _ = Real.exp (-(1 / 2) * Real.exp (ε * lam)) := by
            congr 1; dsimp [M, c]
            calc Real.exp (lam / 2) * (-(1 / 2) * Real.exp (-lam * (1 / 2 - ε)))
                = -(1 / 2) * (Real.exp (lam / 2) * Real.exp (-lam * (1 / 2 - ε))) := by ring
              _ = -(1 / 2) * Real.exp (lam / 2 + -lam * (1 / 2 - ε)) := by rw [← Real.exp_add]
              _ = -(1 / 2) * Real.exp (ε * lam) := by congr 2; ring
        _ ≤ Real.exp (-(1 / 4) * Real.exp (ε * lam)) := by
            refine Real.exp_le_exp.mpr ?_; have := Real.exp_pos (ε * lam); linarith
    refine hcond.trans (hpow_exp.trans_eq ?_)
    dsimp [B_term]; rw [← Real.exp_add]; congr 1; ring
  have hlt_eq_le : P.real {ω | yuleTreeRadius 1 ω ≤ c} = P.real {ω | yuleTreeRadius 1 ω < c} := by
    have hunion : {ω : YuleSampleSpace D | yuleTreeRadius 1 ω ≤ c} =
        {ω | yuleTreeRadius 1 ω < c} ∪ {ω | yuleTreeRadius 1 ω = c} := by
      ext ω; simp [le_iff_lt_or_eq]
    have hdisj : Disjoint {ω : YuleSampleSpace D | yuleTreeRadius 1 ω < c}
        {ω | yuleTreeRadius 1 ω = c} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ ne_of_lt h1 h2
    rw [hunion, measureReal_union (μ := P) hdisj
      ((measurable_yuleTreeRadius D 1) (measurableSet_singleton c)),
      yuleMeasure_real_yuleTreeRadius_one_eq_zero D hlam_pos hc_pos hc_lt1, add_zero]
  have hcov : {ω : YuleSampleSpace D | yuleTreeRadius 1 ω < c} ⊆
      {ω | (yuleLeafCount D t₁ ω : ℝ) ≤ M} ∪
        {ω | M < (yuleLeafCount D t₁ ω : ℝ) ∧ yuleTreeRadius 1 ω < c} := fun ω hlt ↦ by
    by_cases hM_le : (yuleLeafCount D t₁ ω : ℝ) ≤ M
    exacts [Or.inl hM_le, Or.inr ⟨not_le.mp hM_le, hlt⟩]
  have hα_lt : S_tail lam + B_term lam < α := by
    have := hL1 lam ((le_max_left L1 1).trans hlam); simpa using this
  rw [hlt_eq_le]
  calc P.real {ω | yuleTreeRadius 1 ω < c}
      ≤ P.real ({ω | (yuleLeafCount D t₁ ω : ℝ) ≤ M} ∪
          {ω | M < (yuleLeafCount D t₁ ω : ℝ) ∧ yuleTreeRadius 1 ω < c}) := measureReal_mono hcov
    _ ≤ P.real {ω | (yuleLeafCount D t₁ ω : ℝ) ≤ M} +
          P.real {ω | M < (yuleLeafCount D t₁ ω : ℝ) ∧ yuleTreeRadius 1 ω < c} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-ε * lam) * (1 + S_tail lam) + Real.exp (-ε * lam) * B_term lam :=
        add_le_add hlow_N hhigh_bound
    _ = (1 + (S_tail lam + B_term lam)) * Real.exp (-ε * lam) := by ring
    _ ≤ (1 + α) * Real.exp (-ε * lam) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

/-- **Lemma 4.5**: if $\mathbb{P}(\mathcal{R}_\lambda(1) \ge d)
\ge p > 0$ for all $\lambda \ge \lambda_0$, then for every $\alpha > 0$, $\beta \in (0, 1)$, and
$\epsilon > 0$, there exists $\lambda_* > 0$ such that
$\mathbb{P}(\mathcal{R}_\lambda(1) \le d - \epsilon) \le (1 + \alpha)
e^{-\epsilon \beta \lambda / 2}$ for all $\lambda \ge \lambda_*$. -/
theorem exists_lambda_prob_yuleTreeRadius_le_sub (D : ℕ) [NeZero D]
    {d p lam₀ α β ε : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (hp : 0 < p) (hlam₀ : 0 < lam₀)
    (hprob : ∀ lam ≥ lam₀, p ≤ (yuleMeasure D lam).real {ω | d ≤ yuleTreeRadius 1 ω})
    (hα : 0 < α) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ lamStar > 0, ∀ lam ≥ lamStar,
      (yuleMeasure D lam).real {ω | yuleTreeRadius 1 ω ≤ d - ε} ≤
        (1 + α) * Real.exp (-ε * β * lam / 2) := by
  by_cases hdε : d ≤ ε
  · refine ⟨max lam₀ 1, by positivity, fun lam hlam ↦ ?_⟩
    have hsub : {ω : YuleSampleSpace D | yuleTreeRadius 1 ω ≤ d - ε} ⊆
        {ω | yuleTreeRadius 1 ω ≤ 0} := fun ω h ↦ by
      change yuleTreeRadius 1 ω ≤ d - ε at h; change yuleTreeRadius 1 ω ≤ 0; linarith
    rw [le_antisymm ((measureReal_mono hsub).trans_eq
      (yuleMeasure_real_yuleTreeRadius_one_le_zero_of_pos D
        (zero_lt_one.trans_le ((le_max_right lam₀ 1).trans hlam))))
      measureReal_nonneg]
    positivity
  push Not at hdε
  have hp_le1 : p ≤ 1 := (hprob lam₀ le_rfl).trans measureReal_le_one
  let t₁ : ℝ := ε / 2; let t₂ : ℝ := 1 - ε / 2
  have ht₁_pos : 0 < t₁ := half_pos hε
  have ht₂_pos : 0 < t₂ := by dsimp [t₂]; linarith [hd.2]
  have ht₁_add_t₂ : t₁ + t₂ = 1 := by dsimp [t₁, t₂]; ring
  let S_tail : ℝ → ℝ := fun lam ↦
    ∑' n : ℕ, Real.exp (-(n + 1 : ℝ) * t₁ * lam) / ((n + 2 : ℕ) : ℝ)
  let B_term : ℝ → ℝ := fun lam ↦
    Real.exp (ε * β * lam / 2 - p * Real.exp ((1 - β) * ε * lam / 2))
  have hB_tend : Tendsto B_term atTop (𝓝 0) := by
    let c1 : ℝ := ε * β / 2; let c2 : ℝ := (1 - β) * ε / 2
    have hc2_pos : 0 < c2 := by dsimp [c2]; have := hβ.2; positivity
    have hdiv : Tendsto (fun lam : ℝ ↦ Real.exp (c2 * lam) *
        (c1 / c2 * ((c2 * lam) * Real.exp (-(c2 * lam))) - p)) atTop atBot := by
      refine Tendsto.atTop_mul_neg (by linarith : -p < 0)
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc2_pos)) ?_
      have hq := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hc2_pos)
      simp only [pow_one] at hq
      simpa using (tendsto_const_nhds.mul hq).sub tendsto_const_nhds
    refine Real.tendsto_exp_atBot.comp (hdiv.congr fun lam ↦ ?_)
    have hmul : Real.exp (c2 * lam) * (c1 / c2 * (c2 * lam * Real.exp (-(c2 * lam)))) =
        (c1 / c2 * c2) * lam * (Real.exp (c2 * lam) * Real.exp (-(c2 * lam))) := by ring
    have hcancel : c1 / c2 * c2 = c1 := div_mul_cancel₀ c1 hc2_pos.ne'
    have hc2_ne : (1 - β) * ε / 2 ≠ 0 := hc2_pos.ne'
    rw [mul_sub, hmul, hcancel, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    dsimp [c1, c2]; field_simp [hc2_ne]
  have hsum_tend : Tendsto (fun lam ↦ S_tail lam + B_term lam) atTop (𝓝 0) := by
    simpa only [add_zero] using (firstSuccess_tail_series_tendsto_zero ht₁_pos).add hB_tend
  obtain ⟨L1, hL1⟩ := eventually_atTop.mp (hsum_tend.eventually (Iio_mem_nhds hα))
  refine ⟨max (max L1 1) (max lam₀ (lam₀ / t₂)), by positivity, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one
    ((le_max_right L1 1).trans ((le_max_left _ _).trans hlam))
  have hlam_t₂ : lam₀ ≤ lam * t₂ :=
    (div_le_iff₀ ht₂_pos).mp ((le_max_right lam₀ _).trans ((le_max_right _ _).trans hlam))
  let P := yuleMeasure D lam
  have _ : IsProbabilityMeasure P := inferInstance
  let M : ℝ := Real.exp ((1 - β) * ε * lam / 2)
  have hlow_N : P.real {ω | (yuleLeafCount D t₁ ω : ℝ) ≤ M} ≤
      Real.exp (-ε * β * lam / 2) * (1 + S_tail lam) := by
    have hb := prob_yuleLeafCount_le_exp_bound D hlam_pos ht₁_pos (sub_pos.mpr hβ.2)
      (sub_lt_self 1 hβ.1)
    have h1 : (1 - β) * t₁ * lam = (1 - β) * ε * lam / 2 := by dsimp [t₁]; ring
    have h2 : -(1 - (1 - β)) * t₁ * lam = -ε * β * lam / 2 := by dsimp [t₁]; ring
    rw [h1, h2] at hb; exact hb
  have hp_t₂ : p ≤ P.real {ω | d - ε / 2 ≤ yuleTreeRadius t₂ ω} := by
    have hmap := yuleMeasure_map_yuleTreeRadius_div D hlam_pos.le ht₂_pos t₂
    rw [div_self ht₂_pos.ne'] at hmap
    have hev := congrArg (fun ν : Measure ℝ ↦ ν.real (Ici d)) hmap
    rw [map_measureReal_apply ((measurable_yuleTreeRadius D t₂).div_const t₂) measurableSet_Ici,
      map_measureReal_apply (measurable_yuleTreeRadius D 1) measurableSet_Ici] at hev
    have hpre : (fun ω : YuleSampleSpace D ↦ yuleTreeRadius t₂ ω / t₂) ⁻¹' Ici d =
        {ω | d * t₂ ≤ yuleTreeRadius t₂ ω} := by ext ω; simp [le_div_iff₀ ht₂_pos]
    rw [hpre] at hev
    have hsub_d : {ω : YuleSampleSpace D | d * t₂ ≤ yuleTreeRadius t₂ ω} ⊆
        {ω | d - ε / 2 ≤ yuleTreeRadius t₂ ω} := fun ω h ↦ by
      have h1 : d * (1 - ε / 2) ≤ yuleTreeRadius t₂ ω := h
      change d - ε / 2 ≤ yuleTreeRadius t₂ ω; nlinarith [hd.2]
    exact (hprob (lam * t₂) hlam_t₂).trans (hev ▸ measureReal_mono hsub_d)
  let q : ℝ := 1 - p
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  let F : ℝ → EuclideanSpace ℝ (Fin D) → YuleSampleSpace D → Prop := fun s _ ω' ↦
    yuleTreeRadius t₂ (remShift s ω') < d - ε / 2
  have hF_joint : MeasurableSet
      {p : (ℝ × EuclideanSpace ℝ (Fin D)) × YuleSampleSpace D | F p.1.1 p.1.2 p.2} :=
    measurableSet_lt
      ((measurable_yuleTreeRadius D t₂).comp ((measurable_remShift_uncurry D).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))) measurable_const
  have hF_fib : ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin D)), s ∈ Icc 0 t₁ →
      P.real {ω' | ENNReal.ofReal s < (ω' []).1 ∧ F s x ω'} ≤ Real.exp (-lam * s) * q := by
    intro s x hs
    have hB_meas : MeasurableSet {ω' : YuleSampleSpace D | yuleTreeRadius t₂ ω' < d - ε / 2} :=
      measurableSet_lt (measurable_yuleTreeRadius D t₂) measurable_const
    rw [measureReal_def, show {ω' : YuleSampleSpace D | ENNReal.ofReal s < (ω' []).1 ∧ F s x ω'} =
        {ω' | ENNReal.ofReal s < (ω' []).1} ∩
          remShift s ⁻¹' {ω' | yuleTreeRadius t₂ ω' < d - ε / 2} from rfl,
      yuleMeasure_restrict_remShift_apply D hlam_pos hs.1 hB_meas,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ← measureReal_def]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    have hcompl : {ω' : YuleSampleSpace D | yuleTreeRadius t₂ ω' < d - ε / 2} =
        ({ω' : YuleSampleSpace D | d - ε / 2 ≤ yuleTreeRadius t₂ ω'})ᶜ := by
      ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    rw [hcompl, probReal_compl_eq_one_sub
      (measurableSet_le measurable_const (measurable_yuleTreeRadius D t₂))]
    dsimp [q]; linarith
  have hsub_high :
      {ω : YuleSampleSpace D | M < (yuleLeafCount D t₁ ω : ℝ) ∧ yuleTreeRadius 1 ω < d - ε} ⊆
      {ω | M < (yuleLeafCount D t₁ ω : ℝ) ∧
        ∀ u : List Bool, isYuleLeafAt t₁ u ω →
          F (t₁ - (yuleBirthTime u ω).toReal) (yuleBirthPos 0 u ω) (yuleShift u ω)} := by
    rintro ω ⟨hM_lt, hrad_lt⟩; refine ⟨hM_lt, fun u hleaf ↦ ?_⟩; by_contra hnot; rw [not_lt] at hnot
    let s_u := t₁ - (yuleBirthTime u ω).toReal
    let z_u := yuleBirthPos 0 u ω + s_u • ((ω u).2 : EuclideanSpace ℝ (Fin D))
    let ω'_u := remShift s_u (yuleShift u ω)
    have hleaf' := hleaf; rw [isYuleLeafAt_def, max_eq_left ht₁_pos.le] at hleaf'
    have hfin_u : yuleBirthTime u ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hleaf'.1
    have hs_nn : 0 ≤ s_u := sub_nonneg.mpr ((ENNReal.toReal_mono
      ENNReal.ofReal_ne_top hleaf'.1).trans_eq (ENNReal.toReal_ofReal ht₁_pos.le))
    have hz_in_t₁ : z_u ∈ yuleTreeSet 0 t₁ ω := by
      refine subset_yuleTreeSet_yuleNodeSeg 0 t₁ u ω ?_
      rw [yuleNodeSeg_def, max_eq_left ht₁_pos.le, ite_eq_left hleaf'.1,
        yuleSegLen_of_pos ht₁_pos, min_eq_left hleaf'.2.le,
        ENNReal.toReal_sub_of_le hleaf'.1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht₁_pos.le]
      exact ⟨s_u, ⟨hs_nn, le_rfl⟩, rfl⟩
    have hz_norm : ‖z_u‖ ≤ ε / 2 :=
      (norm_le_yuleTreeRadius hz_in_t₁).trans ((yuleTreeRadius_le_max t₁ ω).trans_eq
        (max_eq_left ht₁_pos.le))
    have hinc := yuleTreeSet_remShift_yuleShift_subset ht₁_pos.le ht₂_pos.le hleaf
    rw [ht₁_add_t₂, yuleTreeSet_eq_translate z_u t₂ ω'_u] at hinc
    have hrad_ge : yuleTreeRadius t₂ ω'_u ≤ yuleTreeRadius 1 ω + ε / 2 := by
      refine csSup_le ⟨0, ⟨0, Or.inl rfl, norm_zero⟩⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      have htri : ‖w‖ ≤ ‖z_u + w‖ + ‖z_u‖ := by
        conv_lhs => rw [show w = (z_u + w) - z_u by abel]
        exact norm_sub_le (z_u + w) z_u
      linarith [norm_le_yuleTreeRadius (hinc ⟨w, hw, rfl⟩)]
    have hnot' : d - ε / 2 ≤ yuleTreeRadius t₂ ω'_u := hnot
    have hrad' : yuleTreeRadius 1 ω < d - ε := hrad_lt
    linarith
  have hhigh_bound : P.real {ω | M < (yuleLeafCount D t₁ ω : ℝ) ∧ yuleTreeRadius 1 ω < d - ε} ≤
      Real.exp (-ε * β * lam / 2) * B_term lam := by
    have hcond := (measureReal_mono hsub_high).trans
      (yuleMeasure_real_yuleLeafCount_gt_and_forall_le D hlam_pos ht₁_pos (Real.exp_pos _) hq_mem
        hF_joint hF_fib)
    have hq_exp : q ≤ Real.exp (-p) := by
      simpa [q, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-p)
    have hpow_exp : q ^ ⌈M⌉₊ ≤ Real.exp (-p * M) := by
      calc q ^ ⌈M⌉₊ ≤ (Real.exp (-p)) ^ ⌈M⌉₊ := pow_le_pow_left₀ hq_mem.1 hq_exp _
        _ = Real.exp ((⌈M⌉₊ : ℝ) * (-p)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (-p * M) := by
            refine Real.exp_le_exp.mpr ?_; have hceil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M; nlinarith
    refine hcond.trans (hpow_exp.trans_eq ?_)
    dsimp [B_term, M]; rw [← Real.exp_add]; congr 1; ring
  have hlt_eq_le :
      P.real {ω | yuleTreeRadius 1 ω ≤ d - ε} = P.real {ω | yuleTreeRadius 1 ω < d - ε} := by
    have hunion : {ω : YuleSampleSpace D | yuleTreeRadius 1 ω ≤ d - ε} =
        {ω | yuleTreeRadius 1 ω < d - ε} ∪ {ω | yuleTreeRadius 1 ω = d - ε} := by
      ext ω; simp [le_iff_lt_or_eq]
    have hdisj : Disjoint {ω : YuleSampleSpace D | yuleTreeRadius 1 ω < d - ε}
        {ω | yuleTreeRadius 1 ω = d - ε} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ ne_of_lt h1 h2
    rw [hunion, measureReal_union (μ := P) hdisj
      ((measurable_yuleTreeRadius D 1) (measurableSet_singleton (d - ε))),
      yuleMeasure_real_yuleTreeRadius_one_eq_zero D hlam_pos (by linarith) (by linarith [hd.2]),
      add_zero]
  have hcov : {ω : YuleSampleSpace D | yuleTreeRadius 1 ω < d - ε} ⊆
      {ω | (yuleLeafCount D t₁ ω : ℝ) ≤ M} ∪
        {ω | M < (yuleLeafCount D t₁ ω : ℝ) ∧ yuleTreeRadius 1 ω < d - ε} := fun ω hlt ↦ by
    by_cases hM_le : (yuleLeafCount D t₁ ω : ℝ) ≤ M
    exacts [Or.inl hM_le, Or.inr ⟨not_le.mp hM_le, hlt⟩]
  have hα_lt : S_tail lam + B_term lam < α := by
    have := hL1 lam ((le_max_left L1 1).trans ((le_max_left _ _).trans hlam)); simpa using this
  rw [hlt_eq_le]
  calc P.real {ω | yuleTreeRadius 1 ω < d - ε}
      ≤ P.real ({ω | (yuleLeafCount D t₁ ω : ℝ) ≤ M} ∪
          {ω | M < (yuleLeafCount D t₁ ω : ℝ) ∧ yuleTreeRadius 1 ω < d - ε}) :=
        measureReal_mono hcov
    _ ≤ P.real {ω | (yuleLeafCount D t₁ ω : ℝ) ≤ M} +
          P.real {ω | M < (yuleLeafCount D t₁ ω : ℝ) ∧ yuleTreeRadius 1 ω < d - ε} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-ε * β * lam / 2) * (1 + S_tail lam) +
          Real.exp (-ε * β * lam / 2) * B_term lam := add_le_add hlow_N hhigh_bound
    _ = (1 + (S_tail lam + B_term lam)) * Real.exp (-ε * β * lam / 2) := by ring
    _ ≤ (1 + α) * Real.exp (-ε * β * lam / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

/-- **Corollary 4.6**: if $\mathbb{P}(\mathcal{R}_\lambda(1)
\ge d) \ge p > 0$ for all $\lambda \ge \lambda_0$, then almost surely
$\liminf_{t \to \infty} \mathcal{R}_\lambda(t) / t \ge d$ for every `lam > 0`. -/
theorem ae_liminf_yuleTreeRadius_div_ge (D : ℕ) [NeZero D]
    {d p lam₀ lam : ℝ} (hd : 0 < d) (hp : 0 < p) (hlam₀ : 0 < lam₀)
    (hprob : ∀ lam' ≥ lam₀, p ≤ (yuleMeasure D lam').real {ω | d ≤ yuleTreeRadius 1 ω})
    (hlam : 0 < lam) :
    ∀ᵐ ω ∂(yuleMeasure D lam),
      d ≤ Filter.liminf (fun t : ℝ ↦ yuleTreeRadius t ω / t) atTop := by
  have hd_le1 : d ≤ 1 := by
    have hpos_m : 0 < (yuleMeasure D lam₀).real {ω | d ≤ yuleTreeRadius 1 ω} :=
      hp.trans_le (hprob lam₀ le_rfl)
    have hne : {ω : YuleSampleSpace D | d ≤ yuleTreeRadius 1 ω}.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; simp [hempty] at hpos_m
    obtain ⟨ω₀, hω₀⟩ := hne
    exact hω₀.trans ((yuleTreeRadius_le_max 1 ω₀).trans_eq (max_eq_left zero_le_one))
  suffices hstep : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂(yuleMeasure D lam),
      d - ε ≤ Filter.liminf (fun t : ℝ ↦ yuleTreeRadius t ω / t) atTop by
    have hall : ∀ᵐ ω ∂(yuleMeasure D lam), ∀ m : ℕ,
        d - 1 / ((m + 1 : ℕ) : ℝ) ≤ Filter.liminf (fun t : ℝ ↦ yuleTreeRadius t ω / t) atTop :=
      ae_all_iff.mpr fun m ↦ hstep (1 / ((m + 1 : ℕ) : ℝ)) (by positivity)
    filter_upwards [hall] with ω hω
    have htend : Tendsto (fun m : ℕ ↦ d - 1 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 (d - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (by simpa [Nat.cast_add_one] using
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    rw [sub_zero] at htend
    exact le_of_tendsto htend (Eventually.of_forall hω)
  intro ε hε
  obtain ⟨lamStar, _, hlamStar⟩ := exists_lambda_prob_yuleTreeRadius_le_sub D
    ⟨hd.le, hd_le1⟩ hp hlam₀ hprob zero_lt_one
    ⟨(by norm_num : (0 : ℝ) < 1 / 2), (by norm_num : (1 / 2 : ℝ) < 1)⟩ (half_pos hε)
  let E (k : ℕ) : Set (YuleSampleSpace D) := {ω | yuleTreeRadius (k : ℝ) ω / (k : ℝ) ≤ d - ε / 2}
  let c : ℝ := (ε / 2) * (1 / 2) * lam / 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hE_bound : ∀ k : ℕ, max 1 ⌈lamStar / lam⌉₊ ≤ k →
      (yuleMeasure D lam).real (E k) ≤ 2 * Real.exp (-c * (k : ℝ)) := by
    intro k hk; have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hlamk : lamStar ≤ lam * (k : ℝ) :=
      ((div_le_iff₀ hlam).mp (Nat.ceil_le.mp ((le_max_right _ _).trans hk))).trans_eq
        (mul_comm _ _)
    have hmap := yuleMeasure_map_yuleTreeRadius_div D hlam.le hk_pos (k : ℝ)
    rw [div_self hk_pos.ne'] at hmap
    have hev := congrArg (fun ν : Measure ℝ ↦ ν.real (Iic (d - ε / 2))) hmap
    rw [map_measureReal_apply ((measurable_yuleTreeRadius D (k : ℝ)).div_const (k : ℝ))
        measurableSet_Iic,
      map_measureReal_apply (measurable_yuleTreeRadius D 1) measurableSet_Iic] at hev
    have hpre_E : (fun ω : YuleSampleSpace D ↦ yuleTreeRadius (k : ℝ) ω / (k : ℝ)) ⁻¹'
        Iic (d - ε / 2) = E k := rfl
    rw [hpre_E] at hev
    have hle : (yuleMeasure D (lam * (k : ℝ))).real (yuleTreeRadius 1 ⁻¹' Iic (d - ε / 2)) ≤
        (1 + 1) * Real.exp (-(ε / 2) * (1 / 2) * (lam * (k : ℝ)) / 2) :=
      hlamStar (lam * (k : ℝ)) hlamk
    rw [← hev] at hle
    refine hle.trans_eq ?_; dsimp [c]; ring_nf
  let K0 := max 1 ⌈lamStar / lam⌉₊
  have hsumm_real : Summable (fun k : ℕ ↦ (yuleMeasure D lam).real (E k)) := by
    rw [← summable_nat_add_iff K0]
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc_pos))).mul_left (2 * Real.exp (-c * (K0 : ℝ))))
    refine (hE_bound (k + K0) (Nat.le_add_left K0 k)).trans_eq ?_
    dsimp [c]; rw [Nat.cast_add, mul_add, Real.exp_add, ← Real.exp_nat_mul,
      mul_comm (k : ℝ)]; ring
  have hsumm : (∑' k : ℕ, (yuleMeasure D lam) (E k)) ≠ ⊤ := by
    have hcongr : (∑' k : ℕ, (yuleMeasure D lam) (E k)) =
        ∑' k : ℕ, ENNReal.ofReal ((yuleMeasure D lam).real (E k)) :=
      tsum_congr fun k ↦ (ENNReal.ofReal_toReal (measure_ne_top (yuleMeasure D lam) (E k))).symm
    rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm_real]
    exact ENNReal.ofReal_ne_top
  have hae_ev : ∀ᵐ ω ∂(yuleMeasure D lam), ∀ᶠ k : ℕ in atTop,
      d - ε / 2 < yuleTreeRadius (k : ℝ) ω / (k : ℝ) := by
    have hbc := MeasureTheory.measure_limsup_atTop_eq_zero hsumm
    have hae_not : ∀ᵐ ω ∂(yuleMeasure D lam), ω ∉ limsup E atTop :=
      ae_iff.mpr (by simpa using hbc)
    filter_upwards [hae_not] with ω hω
    simp only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion, mem_iInter,
      mem_iUnion, not_forall, not_exists, E, Set.mem_ofPred_eq, not_le] at hω
    obtain ⟨K, hK⟩ := hω; exact eventually_atTop.mpr ⟨K, fun k hk ↦ hK k hk⟩
  filter_upwards [hae_ev] with ω hω
  exact le_liminf_yuleTreeRadius_div_of_eventually_nat ω
    (by linarith : d - ε < d - ε / 2) (hω.mono fun k hk ↦ hk.le)

/-- **Theorem 1.1**: for `D ≥ 1`,
1. For every `α > 0` and `ε > 0`, there exists `lam₀ > 0` such that
   $\mathbb{P}(\mathcal{R}_\lambda(1) \le 1/2 - \epsilon) \le (1 + \alpha) e^{-\epsilon \lambda}$
   for all `lam ≥ lam₀`;
2. For every `lam > 0`, almost surely $\liminf_{t \to \infty} \mathcal{R}_\lambda(t)/t \ge 1/2$;
3. The law of $\liminf_{t \to \infty} \mathcal{R}_\lambda(t)/t$ is independent of `lam > 0`. -/
theorem thm_main_result (D : ℕ) [NeZero D] :
    (∀ {α ε : ℝ}, 0 < α → 0 < ε →
      ∃ lam₀ > 0, ∀ lam ≥ lam₀,
        (yuleMeasure D lam).real {ω | yuleTreeRadius 1 ω ≤ 1 / 2 - ε} ≤
          (1 + α) * Real.exp (-ε * lam)) ∧
    (∀ {lam : ℝ}, 0 < lam →
      ∀ᵐ ω ∂(yuleMeasure D lam),
        (1 / 2 : ℝ) ≤ Filter.liminf (fun t : ℝ ↦ yuleTreeRadius t ω / t) atTop) ∧
    (∀ {lam₁ lam₂ : ℝ}, 0 < lam₁ → 0 < lam₂ →
      (yuleMeasure D lam₁).map
          (fun ω ↦ Filter.liminf (fun t : ℝ ↦ yuleTreeRadius t ω / t) atTop) =
        (yuleMeasure D lam₂).map
          (fun ω ↦ Filter.liminf (fun t : ℝ ↦ yuleTreeRadius t ω / t) atTop)) := by
  refine ⟨fun hα hε ↦ exists_lambda_prob_yuleTreeRadius_le_half_sub D hα hε,
    fun {lam} hlam ↦ ?_,
    fun hlam₁ hlam₂ ↦ yuleMeasure_map_liminf_yuleTreeRadius_div D hlam₁ hlam₂⟩
  have hae_n : ∀ᵐ ω ∂(yuleMeasure D lam), ∀ n : ℕ,
      1 / 2 - 1 / ((n + 3 : ℕ) : ℝ) ≤
        Filter.liminf (fun t : ℝ ↦ yuleTreeRadius t ω / t) atTop := by
    rw [ae_all_iff]; intro n
    let ε_n : ℝ := 1 / ((n + 3 : ℕ) : ℝ); let d_n : ℝ := 1 / 2 - ε_n
    have hε_pos : 0 < ε_n := by dsimp [ε_n]; positivity
    have hd_pos : 0 < d_n := by
      dsimp [d_n, ε_n]
      have h3 : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
      have hdiv3 : 1 / ((n + 3 : ℕ) : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
      linarith
    obtain ⟨lam₁, hlam₁_pos, hlam₁⟩ :=
      exists_lambda_prob_yuleTreeRadius_le_half_sub D zero_lt_one hε_pos
    let lam₀ := max lam₁ (Real.log 4 / ε_n)
    refine @ae_liminf_yuleTreeRadius_div_ge D _ d_n (1 / 2) lam₀ lam hd_pos
      (by norm_num : (0 : ℝ) < 1 / 2) (lt_of_lt_of_le hlam₁_pos (le_max_left _ _))
      (fun lam' hlam' ↦ ?_) hlam
    have hupper := hlam₁ lam' ((le_max_left _ _).trans hlam')
    have hlog : Real.log 4 ≤ ε_n * lam' := by
      have h1 := (div_le_iff₀ hε_pos).mp ((le_max_right _ _).trans hlam')
      linarith [mul_comm lam' ε_n]
    have hexp_le : 2 * Real.exp (-ε_n * lam') ≤ 1 / 2 := by
      have h1 : Real.exp (-ε_n * lam') ≤ 1 / 4 := by
        rw [show -ε_n * lam' = -(ε_n * lam') by ring, Real.exp_neg,
          inv_le_comm₀ (Real.exp_pos _) (by norm_num), show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]
        calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp (ε_n * lam') := Real.exp_le_exp.mpr hlog
      linarith
    have huniv : (yuleMeasure D lam').real
        ({ω | yuleTreeRadius 1 ω ≤ d_n} ∪ {ω | d_n ≤ yuleTreeRadius 1 ω}) = 1 := by
      have heq : {ω : YuleSampleSpace D | yuleTreeRadius 1 ω ≤ d_n} ∪
          {ω | d_n ≤ yuleTreeRadius 1 ω} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_univ, iff_true]
        exact le_total _ _
      rw [heq, probReal_univ]
    have hu := measureReal_union_le (μ := yuleMeasure D lam')
      {ω | yuleTreeRadius 1 ω ≤ d_n} {ω | d_n ≤ yuleTreeRadius 1 ω}
    dsimp [d_n] at hu; linarith
  filter_upwards [hae_n] with ω hω
  have htend : Tendsto (fun n : ℕ ↦ 1 / 2 - 1 / ((n + 3 : ℕ) : ℝ)) atTop (𝓝 (1 / 2 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (by simpa [show ∀ n : ℕ, ((n + 3 : ℕ) : ℝ) = (n : ℝ) + 3 by intro n; push_cast; ring] using
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  rw [sub_zero] at htend
  exact le_of_tendsto htend (Eventually.of_forall hω)

end RadiusBounds

end Papers.arxiv_2312_05182
