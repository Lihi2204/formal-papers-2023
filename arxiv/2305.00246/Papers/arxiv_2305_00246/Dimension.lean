module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Dekking, Karoly Simon, Balazs
   Szekely, Nora Szekeres, "The interior of randomly perturbed self-similar sets on the line",
   arXiv:2305.00246, https://arxiv.org/abs/2305.00246, DOI:
   https://doi.org/10.1016/j.aim.2024.109724. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00246.Main
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import PaperLib.Topology.MetricSpace.LowerBoxDimension

import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Dimension Theory of Random Iterated Function Systems

Formalizes Fact `\label{prop:S_dim}` and equation `\label{z61}` in Section 2 of Michel Dekking,
Károly Simon, Balázs Székely, and Nóra Szekeres, *The interior of randomly perturbed self-similar
sets on the line* (`arXiv:2305.00246`), under standard Lean axioms (`attractor_volume_pos_ae`,
`attractor_upperBoxDim_le`, `attractor_dimH_ge_ae`, `attractor_dimensions_ae`, and concrete
subcritical/supercritical witnesses).
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2305_00246

open RandomIFS (seqPrefix seqPrefix_def seqPrefix_zero seqPrefix_add seqPrefix_succ)

private lemma goodSampleSet_ae {L : ℕ} (F : RandomIFS L) :
    ∀ᵐ ω : SampleSpace L ∂F.probMeasure, ω ∈ F.goodSampleSet := by
  rw [ae_iff]; change F.probMeasure F.goodSampleSetᶜ = 0
  rw [measure_compl (measurableSet_goodSampleSet F) (measure_ne_top _ _),
    measure_univ, F.probMeasure_goodSampleSet_eq_one, tsub_self]

private lemma ae_of_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : Measurable f) (hmap : μ.map f = ν)
    {P : β → Prop} (hP : ∀ᵐ y ∂ν, P y) : ∀ᵐ x ∂μ, P (f x) := by
  rw [ae_iff] at hP ⊢; let B := {y | ¬ P y}
  refine measure_mono_null (t := f ⁻¹' toMeasurable ν B) (fun _ ↦ @subset_toMeasurable _ _ ν B _) ?_
  rw [← Measure.map_apply hf (measurableSet_toMeasurable ν B), hmap, measure_toMeasurable, hP]

/-- **Fact `\label{prop:S_dim}`, equation `\label{z61}`**: if `F` is a random iterated function
system on `ℝ` with `0 < L` and similarity dimension `1 < F.simDim`, then `F.attractor ω` has
strictly positive `1`-dimensional Lebesgue measure for `F.probMeasure`-almost every `ω`. -/
theorem attractor_volume_pos_ae {L : ℕ} (hL : 0 < L) (F : RandomIFS L) (hdim : 1 < F.simDim) :
    ∀ᵐ ω : SampleSpace L ∂F.probMeasure, 0 < volume (F.attractor ω) := by
  filter_upwards [main_theorem hL F hdim] with ω hne
  exact (isOpen_interior.measure_pos volume hne).trans_le (measure_mono interior_subset)

/-! ### Deterministic Upper Box-Counting Dimension Bound -/

private lemma upperBoxDim_Icc_le_one {α β : ℝ} (hαβ : α < β) :
    Metric.upperBoxDim (Icc α β) ≤ 1 := by
  let d : ℝ := β - α; have hd : 0 < d := sub_pos.2 hαβ; let f : ℝ → ℝ := fun x ↦ d * x + α
  have himg : f '' Icc (0 : ℝ) 1 = Icc α β := by
    ext y; refine ⟨fun ⟨x, ⟨hx0, hx1⟩, hy⟩ ↦ hy ▸ ⟨by nlinarith, by dsimp [f, d]; nlinarith⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨(y - α) / d, ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2
        (by linarith)⟩, by dsimp [f]; rw [mul_div_cancel₀ _ hd.ne', sub_add_cancel]⟩⟩
  have hbi : BiLipschitzOnWith (Real.toNNReal d⁻¹) (Real.toNNReal d) f (Icc (0 : ℝ) 1) := by
    refine biLipschitzOnWith_iff_dist.2 fun x _ y _ ↦ ?_
    have hdist : dist (f x) (f y) = d * dist x y := by
      dsimp [f]; rw [Real.dist_eq, Real.dist_eq,
        show d * x + α - (d * y + α) = d * (x - y) by ring, abs_mul, abs_of_pos hd]
    exact ⟨by rw [Real.coe_toNNReal _ (inv_nonneg.2 hd.le), hdist, inv_mul_cancel_left₀ hd.ne'],
      by rw [Real.coe_toNNReal _ hd.le, hdist]⟩
  rw [← himg, hbi.upperBoxDim_image, Metric.upperBoxDim_Icc_zero_one]

private lemma sum_rWord_rpow_simDim_le_one {L : ℕ} (hL : 0 < L) (F : RandomIFS L) :
    ∀ (N : ℕ) (W : Finset (List (Fin L))), (∀ w ∈ W, w.length ≤ N) →
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ <+: w₂ → w₁ = w₂) → ∑ w ∈ W, |F.rWord w| ^ F.simDim ≤ 1 := by
  intro N; induction N with
  | zero =>
    intro W hlen _; have hsub : W ⊆ {[]} := fun w hw ↦
      Finset.mem_singleton.2 (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hlen w hw)))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq (by simp)
  | succ N ih =>
    intro W hlen hpf; classical
    by_cases hnil : [] ∈ W
    · have hsub : W ⊆ {[]} := fun w hw ↦
        Finset.mem_singleton.2 (hpf [] hnil w hw List.nil_prefix).symm
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ ↦ by positivity).trans_eq (by simp)
    · let Ui (i : Fin L) := W.preimage (i :: ·) fun _ _ _ _ h ↦ (List.cons.inj h).2
      have hUi_le : ∀ i, ∑ u ∈ Ui i, |F.rWord u| ^ F.simDim ≤ 1 := fun i ↦
        ih (Ui i) (fun u hu ↦ by have := hlen _ (Finset.mem_preimage.1 hu); simp at this; omega)
          fun u₁ hu₁ u₂ hu₂ hp ↦ (List.cons.inj (hpf _ (Finset.mem_preimage.1 hu₁) _
            (Finset.mem_preimage.1 hu₂) (List.cons_prefix_cons.2 ⟨rfl, hp⟩))).2
      have hW_sub : W ⊆ Finset.univ.biUnion fun i ↦ (Ui i).image (i :: ·) := by
        intro w hw
        cases w with
        | nil => exact absurd hw hnil
        | cons i u =>
          exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
            Finset.mem_image_of_mem _ (Finset.mem_preimage.2 hw)⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L)))
          (fun i ↦ (Ui i).image (i :: ·)) := fun i _ j _ hij ↦
        Finset.disjoint_left.2 fun w hwi hwj ↦ by
          rcases Finset.mem_image.1 hwi with ⟨_, _, rfl⟩
          rcases Finset.mem_image.1 hwj with ⟨_, _, heq⟩; exact hij (List.cons.inj heq).1.symm
      refine (Finset.sum_le_sum_of_subset_of_nonneg hW_sub fun _ _ _ ↦ by positivity).trans ?_
      rw [Finset.sum_biUnion hdisj]
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (F.sum_abs_r_rpow_simDim hL)
      rw [Finset.sum_image fun _ _ _ _ h ↦ (List.cons.inj h).2]
      calc ∑ u ∈ Ui i, |F.rWord (i :: u)| ^ F.simDim
          = |F.r i| ^ F.simDim * ∑ u ∈ Ui i, |F.rWord u| ^ F.simDim := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by
              rw [F.rWord_cons, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        _ ≤ |F.r i| ^ F.simDim := mul_le_of_le_one_right (by positivity) (hUi_le i)

private def padSeq {L : ℕ} (hL : 0 < L) (w : List (Fin L)) (k : ℕ) : Fin L :=
  if hk : k < w.length then w[k] else ⟨0, hL⟩
private lemma seqPrefix_padSeq {L : ℕ} (hL : 0 < L) (w : List (Fin L)) :
    seqPrefix (padSeq hL w) w.length = w :=
  List.ext_getElem (by simp [seqPrefix_def]) fun k _ hk2 ↦ by
    simp only [seqPrefix_def, List.getElem_ofFn, padSeq, hk2, ↓reduceDIte]
private lemma abs_rWord_le_of_prefix {L : ℕ} (F : RandomIFS L) {u v : List (Fin L)}
    (hpre : u <+: v) : |F.rWord v| ≤ |F.rWord u| := by
  rcases hpre with ⟨t, rfl⟩; rw [F.rWord_append, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (F.abs_rWord_le_one t)

private lemma attractor_upperBoxDim_le_simDim {L : ℕ} (hL : 0 < L) (F : RandomIFS L)
    {ω : SampleSpace L} (hω : ω ∈ F.goodSampleSet) :
    Metric.upperBoxDim (F.attractor ω) ≤ ENNReal.ofReal F.simDim := by
  obtain ⟨α, β, hS⟩ := F.exists_isSupportingInterval
  have hsub : F.attractor ω ⊆ Icc α β := by rintro _ ⟨s, rfl⟩; exact F.codingMap_mem_Icc hS hω s
  let D : ℝ := max (β - α) 2; have hD_pos : 0 < D := by positivity
  have _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  let rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin L ↦ |F.r i|
  have hrmin_pos : 0 < rmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ abs_pos.2 (F.r_ne_zero i)
  have hrmin_le : ∀ i, rmin ≤ |F.r i| := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  let rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin L ↦ |F.r i|
  have hrmax_ge : ∀ i, |F.r i| ≤ rmax := fun i ↦ Finset.le_sup' (f := (|F.r ·|)) (Finset.mem_univ i)
  have hrmax_nn : 0 ≤ rmax := (abs_nonneg _).trans (hrmax_ge ⟨0, hL⟩)
  have hrmax_lt : rmax < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun i _ ↦ F.abs_r_lt_one i
  let s : ℝ≥0 := Real.toNNReal F.simDim
  have hs_coe : (s : ℝ) = F.simDim := Real.coe_toNNReal F.simDim F.simDim_nonneg
  let C : ℝ≥0 := ⟨(D / rmin) ^ F.simDim, by positivity⟩
  refine Metric.upperBoxDim_le_of_hasBoxScaling (C := C) (s := s)
    ⟨isCompact_Icc.isBounded.subset hsub, fun ε hε0 hε1 ↦ ?_⟩; classical
  have hε_pos : (0 : ℝ) < (ε : ℝ) := hε0
  have hε_lt_D : (ε : ℝ) < D := by linarith [show (ε : ℝ) ≤ 1 from hε1, le_max_right (β - α) 2]
  obtain ⟨N, hN_lt⟩ : ∃ N : ℕ, rmax ^ N * D < (ε : ℝ) :=
    ((tendsto_order.1 (by simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hrmax_nn hrmax_lt).mul_const D)).2 _ hε_pos).exists
  let ambient : Finset (List (Fin L)) :=
    (Finset.Icc 1 N).biUnion fun n ↦ Finset.univ.image fun w : Fin n → Fin L ↦ List.ofFn w
  have hmem_amb : ∀ w, w ∈ ambient ↔ 1 ≤ w.length ∧ w.length ≤ N := fun w ↦ by
    simp only [ambient, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨_, hn, _, h⟩ ↦ h ▸ by simpa using hn,
      fun hw ↦ ⟨w.length, hw, fun j ↦ w[j.1], List.ofFn_getElem⟩⟩
  let W_ε := ambient.filter fun w ↦ |F.rWord w| * D ≤ (ε : ℝ) ∧ (ε : ℝ) < |F.rWord w.dropLast| * D
  have hW_pf : ∀ w₁ ∈ W_ε, ∀ w₂ ∈ W_ε, w₁ <+: w₂ → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ ⟨t, ht⟩; subst ht; by_contra hne
    have hpre_dl : w₁ <+: (w₁ ++ t).dropLast :=
      (List.dropLast_append_of_ne_nil fun h0 : t = [] ↦ hne (by simp [h0])) ▸ ⟨t.dropLast, rfl⟩
    linarith [(Finset.mem_filter.1 hw₁).2.1, (Finset.mem_filter.1 hw₂).2.2,
      mul_le_mul_of_nonneg_right (abs_rWord_le_of_prefix F hpre_dl) hD_pos.le]
  have hW_sum := sum_rWord_rpow_simDim_le_one hL F N W_ε
    (fun w hw ↦ ((hmem_amb w).1 (Finset.mem_filter.1 hw).1).2) hW_pf
  have hW_term_ge : ∀ w ∈ W_ε, (rmin * (ε : ℝ) / D) ^ F.simDim ≤ |F.rWord w| ^ F.simDim := by
    intro w hw
    have hw_ne := List.ne_nil_of_length_pos ((hmem_amb w).1 (Finset.mem_filter.1 hw).1).1
    have hrw : |F.rWord w| * D = |F.r (w.getLast hw_ne)| * (|F.rWord w.dropLast| * D) := by
      conv_lhs => rw [← List.dropLast_append_getLast hw_ne]
      rw [F.rWord_append, F.rWord_cons, F.rWord_nil, mul_one, abs_mul]; ring
    have hge : rmin * (ε : ℝ) ≤ |F.rWord w| * D := hrw ▸
      (mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hw).2.2.le hrmin_pos.le).trans
        (mul_le_mul_of_nonneg_right (hrmin_le _) (by positivity))
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hD_pos).2 hge) F.simDim_nonneg
  have hW_card_le : (W_ε.card : ℝ) ≤ (D / rmin) ^ F.simDim * (ε : ℝ)⁻¹ ^ F.simDim := by
    have hmul_le : (W_ε.card : ℝ) * (rmin * (ε : ℝ) / D) ^ F.simDim ≤ 1 :=
      (by simp : (W_ε.card : ℝ) * _ = ∑ _w ∈ W_ε, _).trans_le
        ((Finset.sum_le_sum hW_term_ge).trans hW_sum)
    have h := (le_inv_mul_iff₀' (by positivity)).2 hmul_le; rw [mul_one] at h
    exact h.trans_eq <| by
      rw [← Real.inv_rpow (by positivity), show (rmin * (ε : ℝ) / D)⁻¹ = (D / rmin) * (ε : ℝ)⁻¹
        by field_simp, Real.mul_rpow (by positivity) (by positivity)]
  let centers : Finset ℝ := W_ε.image fun w ↦ F.codingMap ω (padSeq hL w)
  have hcenters_sub : (centers : Set ℝ) ⊆ F.attractor ω := fun x hx ↦ by
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨w, _, rfl⟩; exact ⟨padSeq hL w, rfl⟩
  have hprefix_le : ∀ (sq : ℕ → Fin L) (m : ℕ), |F.rWord (seqPrefix sq m)| ≤ rmax ^ m := by
    intro sq m; induction m with
    | zero => simp
    | succ m ih =>
      rw [seqPrefix_succ, F.rWord_append, F.rWord_cons, F.rWord_nil, mul_one, abs_mul, pow_succ]
      exact mul_le_mul ih (hrmax_ge (sq m)) (abs_nonneg _) (pow_nonneg hrmax_nn m)
  have hcov : Metric.IsCover ε (F.attractor ω) (centers : Set ℝ) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]; rintro _ ⟨sq, rfl⟩
    have hN_le := (mul_le_mul_of_nonneg_right (hprefix_le sq N) hD_pos.le).trans hN_lt.le
    have hex : ∃ n : ℕ, |F.rWord (seqPrefix sq n)| * D ≤ (ε : ℝ) := ⟨N, hN_le⟩
    have hn_spec : |F.rWord (seqPrefix sq (Nat.find hex))| * D ≤ (ε : ℝ) := Nat.find_spec hex
    have hn_le_N : Nat.find hex ≤ N := Nat.find_min' hex hN_le
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hex) fun h0 ↦ by
      rw [h0] at hn_spec; simp at hn_spec; linarith
    have hm_gt := lt_of_not_ge (Nat.find_min hex (by omega : m < Nat.find hex))
    rw [hm_eq] at hn_spec hn_le_N; let w := seqPrefix sq (m + 1)
    have hw_mem : w ∈ W_ε := Finset.mem_filter.2 ⟨(hmem_amb w).2
      ⟨by simp [w, seqPrefix_def], by simp [w, seqPrefix_def, hn_le_N]⟩, hn_spec,
      by simpa [w, seqPrefix_succ] using hm_gt⟩
    refine mem_iUnion₂.2 ⟨F.codingMap ω (padSeq hL w),
      Finset.mem_coe.2 (Finset.mem_image_of_mem _ hw_mem), ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq]
    have h1 := F.codingMap_eq_iterMap hω sq (m + 1)
    have h2 := F.codingMap_eq_iterMap hω (padSeq hL w) w.length; rw [seqPrefix_padSeq hL w] at h2
    have hω_w := F.shiftSample_mem_goodSampleSet hω w
    have hy1 := F.codingMap_mem_Icc hS hω_w fun k ↦ sq (m + 1 + k)
    have hy2 := F.codingMap_mem_Icc hS hω_w fun k ↦ padSeq hL w (w.length + k)
    have hdiff_D : |F.codingMap (shiftSample ω w) (fun k ↦ sq (m + 1 + k)) -
        F.codingMap (shiftSample ω w) (fun k ↦ padSeq hL w (w.length + k))| ≤ D :=
      (abs_le.2 ⟨by linarith [hy1.1, hy2.2], by linarith [hy1.2, hy2.1]⟩).trans (le_max_left _ _)
    rw [show F.codingMap ω sq = _ from h1, show F.codingMap ω (padSeq hL w) = _ from h2,
      F.iterMap_def, F.iterMap_def, add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left hdiff_D (abs_nonneg _)).trans hn_spec
  have hcov_le : Metric.coveringNumber ε (F.attractor ω) ≤ W_ε.card :=
    (hcov.coveringNumber_le_encard hcenters_sub).trans <|
      (Set.encard_coe_eq_coe_finsetCard centers).trans_le (Nat.cast_le.2 Finset.card_image_le)
  have hnn_le : (W_ε.card : ℝ≥0) ≤ C * ε⁻¹ ^ (s : ℝ) := by
    rw [← NNReal.coe_le_coe]; push_cast; rw [hs_coe]; exact hW_card_le
  exact (ENat.toENNReal_mono hcov_le).trans (by simpa using ENNReal.coe_le_coe.2 hnn_le)

/-- Deterministic upper bound on the upper box-counting dimension of `F.attractor ω` on
`F.goodSampleSet`. -/
theorem attractor_upperBoxDim_le {L : ℕ} (hL : 0 < L) (F : RandomIFS L)
    {ω : SampleSpace L} (hω : ω ∈ F.goodSampleSet) :
    Metric.upperBoxDim (F.attractor ω) ≤ ENNReal.ofReal (min 1 F.simDim) := by
  rcases le_total 1 F.simDim with h1 | h1
  · rw [min_eq_left h1, ENNReal.ofReal_one]; obtain ⟨α, β, hS⟩ := F.exists_isSupportingInterval
    have hsub : F.attractor ω ⊆ Icc α β := by rintro _ ⟨s, rfl⟩; exact F.codingMap_mem_Icc hS hω s
    exact (Metric.upperBoxDim_mono hsub).trans (upperBoxDim_Icc_le_one hS.1)
  · rw [min_eq_right h1]; exact attractor_upperBoxDim_le_simDim hL F hω

/-! ### Riesz Energy & Almost-Sure Hausdorff Dimension Lower Bound -/

private lemma rWord_eq_pow_of_homogeneous {M : ℕ} (H : RandomIFS M) {a : ℝ}
    (hr : ∀ j : Fin M, H.r j = a) (u : List (Fin M)) : H.rWord u = a ^ u.length := by
  induction u with
  | nil => simp
  | cons j u ih => rw [H.rWord_cons, hr j, ih, List.length_cons, pow_succ']

private lemma continuous_codingMap_of_homogeneous {M : ℕ} (hM : 0 < M) (H : RandomIFS M)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ j : Fin M, H.r j = a)
    {ω : SampleSpace M} (hω : ω ∈ H.goodSampleSet) : Continuous (H.codingMap ω) := by
  have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩; obtain ⟨α, β, hS⟩ := H.exists_isSupportingInterval
  let B : ℝ := max |α| |β|; let fn : ℕ → (ℕ → Fin M) → ℝ := fun N sq ↦ H.TWord ω (seqPrefix sq N)
  have hfn_cont : ∀ N, Continuous (fn N) := fun N ↦ by
    dsimp only [fn, seqPrefix_def]
    exact Continuous.comp (g := fun w : Fin N → Fin M ↦ H.TWord ω (List.ofFn w))
      continuous_of_discreteTopology (continuous_pi fun j : Fin N ↦ continuous_apply j.1)
  have hunif : TendstoUniformly fn (H.codingMap ω) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    have htend : Tendsto (fun N : ℕ ↦ a ^ N * B) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).mul_const B
    filter_upwards [(tendsto_order.1 htend).2 ε hε] with N hN sq
    have hmem := H.codingMap_mem_Icc hS (H.shiftSample_mem_goodSampleSet hω (seqPrefix sq N))
      fun k ↦ sq (N + k)
    have habs : |H.codingMap (shiftSample ω (seqPrefix sq N)) fun k ↦ sq (N + k)| ≤ B :=
      abs_le.2 ⟨by linarith [neg_abs_le α, le_max_left |α| |β|, hmem.1],
        by linarith [le_abs_self β, le_max_right |α| |β|, hmem.2]⟩
    rw [Real.dist_eq, H.codingMap_eq_iterMap hω sq N, H.iterMap_def]; dsimp [fn]
    rw [add_sub_cancel_right, abs_mul, rWord_eq_pow_of_homogeneous H hr,
      show (seqPrefix sq N).length = N by simp [seqPrefix_def], abs_of_pos (pow_pos ha0 N)]
    exact (mul_le_mul_of_nonneg_left habs (pow_nonneg ha0.le N)).trans_lt hN
  exact hunif.continuous (Eventually.of_forall hfn_cont).frequently

private noncomputable def safeCodingMap {M : ℕ} (H : RandomIFS M)
    (p : SampleSpace M × (ℕ → Fin M)) : ℝ :=
  (H.goodSampleSet ×ˢ univ).indicator (fun q ↦ H.codingMap q.1 q.2) p

private lemma measurable_safeCodingMap {M : ℕ} (H : RandomIFS M) :
    Measurable (safeCodingMap H) := by
  let g : ℕ → SampleSpace M × (ℕ → Fin M) → ℝ := fun N p ↦
    (H.goodSampleSet ×ˢ univ).indicator (fun q ↦ H.TWord q.1 (seqPrefix q.2 N)) p
  have hg_meas : ∀ N, Measurable (g N) := fun N ↦ by
    let cyl (w : Fin N → Fin M) : Set (ℕ → Fin M) :=
      ⋂ j : Fin N, (fun sq : ℕ → Fin M ↦ sq j.1) ⁻¹' {w j}
    have hcyl_meas : ∀ w, MeasurableSet (cyl w) := fun w ↦ MeasurableSet.iInter fun j ↦
      (measurableSet_singleton (w j)).preimage (measurable_pi_apply j.1)
    have hg_eq : g N = fun p ↦ ∑ w : Fin N → Fin M, (H.goodSampleSet ×ˢ cyl w).indicator
        (fun q : SampleSpace M × (ℕ → Fin M) ↦ H.TWord q.1 (List.ofFn w)) p := by
      ext ⟨ω, sq⟩; by_cases hω : ω ∈ H.goodSampleSet
      · let w₀ : Fin N → Fin M := fun j ↦ sq j.1
        have hw₀ : (ω, sq) ∈ H.goodSampleSet ×ˢ cyl w₀ := ⟨hω, mem_iInter.2 fun _ ↦ rfl⟩
        rw [Finset.sum_eq_single w₀]
        · simp [g, hω, Set.indicator_of_mem hw₀, w₀, seqPrefix_def]
        · intro w _ hne; have hnot : (ω, sq) ∉ H.goodSampleSet ×ˢ cyl w := fun ⟨_, hc⟩ ↦
            hne (funext fun j ↦ (mem_iInter.1 hc j).symm)
          simp [Set.indicator_of_notMem hnot]
        · exact fun habs ↦ absurd (Finset.mem_univ w₀) habs
      · simp [g, hω]
    rw [hg_eq]; exact Finset.measurable_sum Finset.univ fun w _ ↦
      ((H.measurable_TWord (List.ofFn w)).comp measurable_fst).indicator
        ((measurableSet_goodSampleSet H).prod (hcyl_meas w))
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.2 fun ⟨ω, sq⟩ ↦ ?_)
  by_cases hω : ω ∈ H.goodSampleSet
  · simp only [g, safeCodingMap, mem_prod, mem_univ, and_true, hω, Set.indicator_of_mem,
      ← H.sum_range_codingMap_eq_TWord]
    exact (H.summable_codingMap_terms hω sq).hasSum.tendsto_sum_nat
  · simp [g, safeCodingMap, hω]

private noncomputable def uniformFinMeasure (M : ℕ) : Measure (Fin M) :=
  (M : ℝ≥0∞)⁻¹ • Measure.sum fun i : Fin M ↦ Measure.dirac i

private lemma isProbabilityMeasure_uniformFinMeasure {M : ℕ} (hM : 0 < M) :
    IsProbabilityMeasure (uniformFinMeasure M) := ⟨by
  rw [uniformFinMeasure, smul_apply, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hM.ne') (ENNReal.natCast_ne_top M)⟩

private noncomputable def uniformSeqMeasure (M : ℕ) : Measure (ℕ → Fin M) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure M

private lemma isProbabilityMeasure_uniformSeqMeasure {M : ℕ} (hM : 0 < M) :
    IsProbabilityMeasure (uniformSeqMeasure M) := by
  have _ := isProbabilityMeasure_uniformFinMeasure hM; rw [uniformSeqMeasure]; infer_instance

private def seqCyl {M : ℕ} (k : ℕ) (w : Fin k → Fin M) : Set (ℕ → Fin M) :=
  Set.pi (↑(Finset.range k)) fun m ↦ if hm : m < k then {w ⟨m, hm⟩} else univ
private def prefixEqSet (M k : ℕ) : Set ((ℕ → Fin M) × (ℕ → Fin M)) :=
  ⋃ w : Fin k → Fin M, seqCyl k w ×ˢ seqCyl k w
private lemma measurableSet_prefixEqSet (M k : ℕ) : MeasurableSet (prefixEqSet M k) :=
  MeasurableSet.iUnion fun w ↦ by
    have hc : MeasurableSet (seqCyl k w) := MeasurableSet.pi (Finset.countable_toSet _) fun _ hm ↦
      by simp only [Finset.mem_range.1 hm, ↓reduceDIte]; exact measurableSet_singleton _
    exact hc.prod hc

private lemma mem_prefixEqSet {M k : ℕ} {p : (ℕ → Fin M) × (ℕ → Fin M)}
    (hp : ∀ m < k, p.1 m = p.2 m) : p ∈ prefixEqSet M k :=
  mem_iUnion.2 ⟨fun j ↦ p.1 j.1, fun _ hm ↦ by simp [Finset.mem_range.1 hm], fun m hm ↦ by
    simp only [Finset.mem_range.1 hm, ↓reduceDIte, mem_singleton_iff]
    exact (hp m (Finset.mem_range.1 hm)).symm⟩

private lemma uniformSeqMeasure_prod_prefixEqSet_le {M : ℕ} (hM : 0 < M) (k : ℕ) :
    (uniformSeqMeasure M |>.prod (uniformSeqMeasure M)) (prefixEqSet M k) ≤ ((M : ℝ≥0∞)⁻¹) ^ k := by
  have _ := isProbabilityMeasure_uniformFinMeasure hM
  have _ := isProbabilityMeasure_uniformSeqMeasure hM
  have hcyl_val : ∀ w : Fin k → Fin M, uniformSeqMeasure M (seqCyl k w) = ((M : ℝ≥0∞)⁻¹) ^ k :=
    fun w ↦ by
      rw [uniformSeqMeasure, seqCyl, Measure.infinitePi_pi _ fun _ hm ↦ by
        simp only [Finset.mem_range.1 hm, ↓reduceDIte]; exact measurableSet_singleton _]
      have hterm : ∀ m ∈ Finset.range k, uniformFinMeasure M
          (if hm : m < k then {w ⟨m, hm⟩} else univ) = (M : ℝ≥0∞)⁻¹ := fun m hm ↦ by
        simp only [Finset.mem_range.1 hm, ↓reduceDIte, uniformFinMeasure, smul_apply,
          Measure.sum_apply _ (measurableSet_singleton _), tsum_fintype,
          Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_singleton, smul_eq_mul]
        simp
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  calc (uniformSeqMeasure M |>.prod (uniformSeqMeasure M)) (prefixEqSet M k)
      ≤ ∑ w : Fin k → Fin M,
          (uniformSeqMeasure M |>.prod (uniformSeqMeasure M)) (seqCyl k w ×ˢ seqCyl k w) :=
        measure_iUnion_fintype_le _ _
    _ = ((M : ℝ≥0∞) ^ k * ((M : ℝ≥0∞)⁻¹) ^ k) * ((M : ℝ≥0∞)⁻¹) ^ k := by
        simp [Measure.prod_prod, hcyl_val, Finset.sum_const, Fintype.card_fin, mul_assoc]
    _ = ((M : ℝ≥0∞)⁻¹) ^ k := by
        rw [← mul_pow, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hM.ne')
          (ENNReal.natCast_ne_top M), one_pow, one_mul]

private lemma uniformSeqMeasure_prod_diag_eq_zero {M : ℕ} (hM : 2 ≤ M) :
    (uniformSeqMeasure M |>.prod (uniformSeqMeasure M))
      {p : (ℕ → Fin M) × (ℕ → Fin M) | p.1 = p.2} = 0 := by
  have hle : ∀ k : ℕ, (uniformSeqMeasure M |>.prod (uniformSeqMeasure M))
      {p : (ℕ → Fin M) × (ℕ → Fin M) | p.1 = p.2} ≤ ((M : ℝ≥0∞)⁻¹) ^ k := fun k ↦ by
    have hsub : {p : (ℕ → Fin M) × (ℕ → Fin M) | p.1 = p.2} ⊆ prefixEqSet M k :=
      fun _ hp ↦ mem_prefixEqSet fun m _ ↦ congrFun hp m
    exact (measure_mono hsub).trans (uniformSeqMeasure_prod_prefixEqSet_le (by omega) k)
  have hlt1 : (M : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 (Nat.one_lt_cast.2 (by omega))
  exact le_antisymm
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1) hle) zero_le

private lemma ennreal_rpow_le_rpow_of_nonpos {x y : ℝ≥0∞} {z : ℝ} (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z := by
  rw [← neg_neg z, ENNReal.rpow_neg y (-z), ENNReal.rpow_neg x (-z)]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hxy (neg_nonneg.2 hz))

private noncomputable def rieszBound (B t : ℝ) : ℝ≥0∞ :=
  1 + ENNReal.ofReal (2 * B * (2 : ℝ) ^ t) * (1 - ENNReal.ofReal ((2 : ℝ) ^ (t - 1)))⁻¹

private lemma lintegral_edist_rpow_withDensity_le {φ : ℝ → ℝ} {t₀ θ₀ B t : ℝ}
    (hφ : IsOpenIntervalDensity φ t₀ θ₀) (hB0 : 0 ≤ B) (hB : ∀ x, φ x ≤ B)
    (ht0 : 0 < t) (z : ℝ) :
    ∫⁻ x, edist x z ^ (-t) ∂(volume.withDensity fun x ↦ ENNReal.ofReal (φ x)) ≤
      rieszBound B t := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (φ x)
  have _ := hφ.isProbabilityMeasure_withDensity
  let g : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Icc (z - (2⁻¹ : ℝ) ^ n) (z + (2⁻¹ : ℝ) ^ n)).indicator
    fun _ ↦ ENNReal.ofReal (((2⁻¹ : ℝ) ^ (n + 1)) ^ (-t))
  have hμz : μ {z} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton z),
      setLIntegral_measure_zero _ _ Real.volume_singleton]
  have hne_ae : ∀ᵐ x ∂μ, x ≠ z := mem_ae_iff.2 (by convert hμz; ext; simp)
  have hae : ∀ᵐ x ∂μ, edist x z ^ (-t) ≤ 1 + ∑' n : ℕ, g n x := by
    filter_upwards [hne_ae] with x hne
    rcases le_or_gt 1 |x - z| with h1 | hlt1
    · have he : (1 : ℝ≥0∞) ≤ edist x z := by
        rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1
      exact ((ennreal_rpow_le_rpow_of_nonpos he (by linarith)).trans_eq
        (ENNReal.one_rpow (-t))).trans (self_le_add_right 1 _)
    · have hpos : 0 < |x - z| := abs_pos.2 (sub_ne_zero.2 hne)
      have hex : ∃ m : ℕ, (2⁻¹ : ℝ) ^ m ≤ |x - z| :=
        (((tendsto_order.1 (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num))).2 |x - z| hpos).exists).imp fun _ hm ↦ hm.le
      classical
      have hm_le : (2⁻¹ : ℝ) ^ Nat.find hex ≤ |x - z| := Nat.find_spec hex
      obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hex) fun h0 ↦ by
        rw [h0] at hm_le; simp at hm_le; linarith
      have hn_gt := lt_of_not_ge (Nat.find_min hex (by omega : n < Nat.find hex))
      rw [hn_eq] at hm_le; obtain ⟨hl, hu⟩ := abs_lt.1 hn_gt
      have hlo : ENNReal.ofReal ((2⁻¹ : ℝ) ^ (n + 1)) ≤ edist x z := by
        rw [edist_dist, Real.dist_eq]; exact ENNReal.ofReal_le_ofReal hm_le
      have hx_mem : x ∈ Icc (z - (2⁻¹ : ℝ) ^ n) (z + (2⁻¹ : ℝ) ^ n) := ⟨by linarith, by linarith⟩
      have hker : edist x z ^ (-t) ≤ g n x := by
        change edist x z ^ (-t) ≤ (Icc _ _).indicator _ x; rw [Set.indicator_of_mem hx_mem]
        exact (ennreal_rpow_le_rpow_of_nonpos hlo (by linarith)).trans_eq
          (ENNReal.ofReal_rpow_of_pos (p := -t) (pow_pos (by norm_num) (n + 1)))
      exact hker.trans ((le_tsum (fun m ↦ g m x) n).trans le_add_self)
  have hgn_le : ∀ n : ℕ, ∫⁻ x, g n x ∂μ ≤
      ENNReal.ofReal (2 * B * (2 : ℝ) ^ t) * (ENNReal.ofReal ((2 : ℝ) ^ (t - 1))) ^ n := fun n ↦ by
    have hμ_In : μ (Icc (z - (2⁻¹ : ℝ) ^ n) (z + (2⁻¹ : ℝ) ^ n)) ≤
        ENNReal.ofReal B * ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ n) := by
      rw [withDensity_apply _ measurableSet_Icc]
      refine (setLIntegral_mono' measurableSet_Icc fun x _ ↦
        ENNReal.ofReal_le_ofReal (hB x)).trans_eq ?_
      rw [setLIntegral_const, Real.volume_Icc,
        show (z + (2⁻¹ : ℝ) ^ n) - (z - (2⁻¹ : ℝ) ^ n) = 2 * (2⁻¹ : ℝ) ^ n by ring]
    have hprod_eq : (((2⁻¹ : ℝ) ^ (n + 1)) ^ (-t)) * (B * (2 * (2⁻¹ : ℝ) ^ n)) =
        (2 * B * (2 : ℝ) ^ t) * ((2 : ℝ) ^ (t - 1)) ^ n := by
      have h2_inv : (2⁻¹ : ℝ) ^ (-t) = (2 : ℝ) ^ t := by
        rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      have h2t : ((2⁻¹ : ℝ) ^ (n + 1)) ^ (-t) = (2 : ℝ) ^ t * ((2 : ℝ) ^ t) ^ n := by
        rw [← Real.rpow_natCast (2⁻¹ : ℝ) (n + 1), ← Real.rpow_mul (by norm_num),
          mul_comm _ (-t), Real.rpow_mul (by norm_num), Real.rpow_natCast, h2_inv, pow_succ']
      have hqt : ((2 : ℝ) ^ t) ^ n * (2⁻¹ : ℝ) ^ n = ((2 : ℝ) ^ (t - 1)) ^ n := by
        rw [← mul_pow, show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
      rw [h2t, show (2 : ℝ) ^ t * ((2 : ℝ) ^ t) ^ n * (B * (2 * (2⁻¹ : ℝ) ^ n)) =
        (2 * B * (2 : ℝ) ^ t) * (((2 : ℝ) ^ t) ^ n * (2⁻¹ : ℝ) ^ n) by ring, hqt]
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
    refine (mul_le_mul_of_nonneg_left hμ_In zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_mul (by positivity), hprod_eq,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  calc ∫⁻ x, edist x z ^ (-t) ∂μ ≤ ∫⁻ x, (1 + ∑' n : ℕ, g n x) ∂μ := lintegral_mono_ae hae
    _ = 1 + ∑' n : ℕ, ∫⁻ x, g n x ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun n ↦ (measurable_const.indicator measurableSet_Icc).aemeasurable]
    _ ≤ 1 + ∑' n : ℕ, ENNReal.ofReal (2 * B * (2 : ℝ) ^ t) *
          (ENNReal.ofReal ((2 : ℝ) ^ (t - 1))) ^ n := add_le_add le_rfl (tsum_le_tsum hgn_le)
    _ = rieszBound B t := by rw [rieszBound, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

private lemma ennreal_ofReal_mul_edist_rpow_neg {c x y t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    ENNReal.ofReal (c * |x - y|) ^ (-t) = ENNReal.ofReal (c ^ (-t)) * edist x y ^ (-t) := by
  rcases eq_or_ne x y with rfl | hne
  · simp [ENNReal.zero_rpow_of_neg (by linarith : -t < 0),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hc (-t))).ne']
  · have hpos : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hne)
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_pos (p := -t) (mul_pos hc hpos),
      ENNReal.ofReal_rpow_of_pos (p := -t) hpos, Real.mul_rpow hc.le hpos.le,
      ENNReal.ofReal_mul (by positivity)]

private lemma lintegral_edist_rpow_diverge_le {M : ℕ} (H : RandomIFS M)
    {a B t : ℝ} (ha0 : 0 < a) (hr : ∀ j : Fin M, H.r j = a)
    (hB0 : 0 ≤ B) (hB : ∀ m : Fin M, ∀ x : ℝ, H.φ m x ≤ B) (ht0 : 0 < t)
    {k : ℕ} {i j : ℕ → Fin M} (hpref : ∀ m < k, i m = j m) (hdiff : i k ≠ j k) :
    ∫⁻ ω, H.goodSampleSet.indicator
        (fun ω' ↦ edist (safeCodingMap H (ω', i)) (safeCodingMap H (ω', j)) ^ (-t)) ω
        ∂H.probMeasure ≤ ENNReal.ofReal ((a ^ (k + 1)) ^ (-t)) * rieszBound B t := by
  classical
  let w : List (Fin M) := seqPrefix i k
  have hw_j : seqPrefix j k = w := List.ext_getElem (by simp [w, seqPrefix_def]) fun m hm1 _ ↦ by
    simp only [w, seqPrefix_def, List.getElem_ofFn]
    exact (hpref m (by simpa [seqPrefix_def] using hm1)).symm
  let S_one : Set (List (Fin M)) := {[i k]}; let S_compl : Set (List (Fin M)) := S_oneᶜ
  let S_T := S_compl → Fin M → ℝ
  let extCompl : S_T → SampleSpace M := fun g v ↦ if hv : v ∈ S_compl then g ⟨v, hv⟩ else 0
  have hext_meas : Measurable extCompl := measurable_pi_iff.2 fun v ↦ by
    by_cases hv : v ∈ S_compl
    · simpa [extCompl, hv] using measurable_pi_apply (⟨v, hv⟩ : S_compl)
    · simp [extCompl, hv]
  let resCompl : SampleSpace M → S_T := fun ω' v ↦ ω' v.1
  let i_tail : ℕ → Fin M := fun m ↦ i (k + 2 + m); let j_tail : ℕ → Fin M := fun m ↦ j (k + 1 + m)
  let Z_fn : S_T → ℝ := fun g ↦
    let ω₀ := extCompl g
    a⁻¹ * (ω₀ [] (j k) - ω₀ [] (i k)) + safeCodingMap H (shiftSample ω₀ [j k], j_tail) -
      a * safeCodingMap H (shiftSample ω₀ [i k, i (k + 1)], i_tail)
  have hZ_fn_meas : Measurable Z_fn := by
    have hm0 : Measurable fun g : S_T ↦ (extCompl g) [] := (measurable_pi_apply []).comp hext_meas
    have hm3 : Measurable fun g : S_T ↦ safeCodingMap H (shiftSample (extCompl g) [j k], j_tail) :=
      (measurable_safeCodingMap H).comp
        (((measurable_shiftSample [j k]).comp hext_meas).prodMk measurable_const)
    have hm4 : Measurable fun g : S_T ↦
        safeCodingMap H (shiftSample (extCompl g) [i k, i (k + 1)], i_tail) :=
      (measurable_safeCodingMap H).comp
        (((measurable_shiftSample [i k, i (k + 1)]).comp hext_meas).prodMk measurable_const)
    exact ((((measurable_pi_apply (j k)).comp hm0).sub
      ((measurable_pi_apply (i k)).comp hm0)).const_mul a⁻¹ |>.add hm3).sub (hm4.const_mul a)
  let X : SampleSpace M → ℝ := fun ω' ↦ ω' [i k] (i (k + 1))
  let Z : SampleSpace M → ℝ := Z_fn ∘ resCompl
  have hX_meas : Measurable X := (measurable_pi_apply (i (k + 1))).comp (measurable_pi_apply [i k])
  have hZ_meas : Measurable Z :=
    hZ_fn_meas.comp (measurable_pi_iff.2 fun v ↦ measurable_pi_apply v.1)
  have hInd : IndepFun X Z H.probMeasure := by
    have hind_all : iIndepFun (fun (v : List (Fin M)) (ω' : SampleSpace M) ↦ ω' v) H.probMeasure :=
      H.probMeasure_def ▸ iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
    exact (hind_all.indepFun_set S_one S_compl disjoint_compl_right
      fun v ↦ measurable_pi_apply v).comp ((measurable_pi_apply (i (k + 1))).comp
        (measurable_pi_apply (⟨[i k], mem_singleton [i k]⟩ : S_one))) hZ_fn_meas
  have hpt : ∀ ω : SampleSpace M,
      H.goodSampleSet.indicator
        (fun ω₁ ↦ edist (safeCodingMap H (ω₁, i)) (safeCodingMap H (ω₁, j)) ^ (-t)) ω ≤
      ENNReal.ofReal ((a ^ (k + 1)) ^ (-t)) *
        edist (X (shiftSample ω w)) (Z (shiftSample ω w)) ^ (-t) := fun ω ↦ by
    by_cases hω : ω ∈ H.goodSampleSet
    · rw [Set.indicator_of_mem hω]; let ω' := shiftSample ω w
      have hω' : ω' ∈ H.goodSampleSet := H.shiftSample_mem_goodSampleSet hω w
      have h_sh : ∀ u : List (Fin M), (∀ v, u ++ v ∈ S_compl) →
          shiftSample (extCompl (resCompl ω')) u = shiftSample ω' u := fun u hu ↦ by
        ext v m; rw [shiftSample_def, shiftSample_def]; simp [extCompl, resCompl, hu v]
      have h_nil : (extCompl (resCompl ω')) [] = ω' [] := by
        have hv : ([] : List (Fin M)) ∈ S_compl := by simp [S_compl, S_one]
        simp [extCompl, resCompl, hv]
      let ci := H.codingMap (shiftSample ω' [i k, i (k + 1)]) i_tail
      let cj := H.codingMap (shiftSample ω' [j k]) j_tail
      have hZ_eq : Z ω' = a⁻¹ * (ω' [] (j k) - ω' [] (i k)) + cj - a * ci := by
        dsimp [Z, Z_fn, ci, cj]; rw [h_nil,
          h_sh [j k] fun v ↦ by simp [S_compl, S_one, hdiff.symm],
          h_sh [i k, i (k + 1)] fun v ↦ by simp [S_compl, S_one]]
        simp [safeCodingMap, H.shiftSample_mem_goodSampleSet hω' [j k],
          H.shiftSample_mem_goodSampleSet hω' [i k, i (k + 1)]]
      have hlen_w : w.length = k := by simp [w, seqPrefix_def]
      have hexp_i : H.codingMap ω i =
          a ^ (k + 2) * ci + (H.TWord ω w + a ^ k * (ω' [] (i k) + a * X ω')) := by
        have h := H.codingMap_eq_iterMap hω i (k + 2)
        have hpr : seqPrefix i (k + 2) = w ++ [i k, i (k + 1)] := by
          simp [w, seqPrefix_succ, List.append_assoc]
        rw [hpr, H.iterMap_def, ← shiftSample_append ω w [i k, i (k + 1)],
          rWord_eq_pow_of_homogeneous H hr, H.TWord_append, rWord_eq_pow_of_homogeneous H hr,
          H.TWord_cons, H.TWord_cons, H.TWord_nil, hr (i k), hr (i (k + 1))] at h
        simpa [hlen_w, ci, i_tail, X, ω', shiftSample_def] using h
      have hexp_j : H.codingMap ω j = a ^ (k + 1) * cj + (H.TWord ω w + a ^ k * ω' [] (j k)) := by
        have h := H.codingMap_eq_iterMap hω j (k + 1)
        have hpr : seqPrefix j (k + 1) = w ++ [j k] := by rw [seqPrefix_succ, hw_j]
        rw [hpr, H.iterMap_def, ← shiftSample_append ω w [j k],
          rWord_eq_pow_of_homogeneous H hr, H.TWord_append, rWord_eq_pow_of_homogeneous H hr,
          H.TWord_cons, H.TWord_nil, hr (j k)] at h
        simpa [hlen_w, cj, j_tail, ω'] using h
      have hdiff_eq : safeCodingMap H (ω, i) - safeCodingMap H (ω, j) =
          a ^ (k + 1) * (X ω' - Z ω') := by
        simp only [safeCodingMap, mem_prod, mem_univ, and_true, hω, Set.indicator_of_mem,
          hexp_i, hexp_j, hZ_eq]
        calc (a ^ (k + 2) * ci + (H.TWord ω w + a ^ k * (ω' [] (i k) + a * X ω'))) -
              (a ^ (k + 1) * cj + (H.TWord ω w + a ^ k * ω' [] (j k)))
            = a ^ k * (a * X ω' - ((a * a⁻¹) * (ω' [] (j k) - ω' [] (i k)) + a * cj - a ^ 2 * ci))
              := by rw [mul_inv_cancel₀ ha0.ne', pow_succ, pow_succ]; ring
          _ = a ^ (k + 1) * (X ω' - (a⁻¹ * (ω' [] (j k) - ω' [] (i k)) + cj - a * ci)) := by
              rw [pow_succ]; ring
      rw [edist_dist, Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos (pow_pos ha0 (k + 1)),
        ennreal_ofReal_mul_edist_rpow_neg (pow_pos ha0 (k + 1)) ht0]
    · simp [Set.indicator_of_notMem hω]
  have hker_meas : Measurable fun q : ℝ × ℝ ↦ edist q.1 q.2 ^ (-t) :=
    (ENNReal.continuous_rpow_const (y := -t)).measurable.comp continuous_edist.measurable
  have hXZ_ker_meas : Measurable fun ω' : SampleSpace M ↦ edist (X ω') (Z ω') ^ (-t) :=
    hker_meas.comp (hX_meas.prodMk hZ_meas)
  have hlawX : H.probMeasure.map X =
      volume.withDensity fun x ↦ ENNReal.ofReal (H.φ (i (k + 1)) x) := by
    change H.probMeasure.map ((fun v : Fin M → ℝ ↦ v (i (k + 1))) ∘ fun ω' ↦ ω' [i k]) = _
    rw [← Measure.map_map (measurable_pi_apply (i (k + 1))) (measurable_pi_apply [i k]),
      H.probMeasure_def, Measure.infinitePi_map_eval, H.marginal_law (i (k + 1))]
  have h_ind_int : ∫⁻ ω', edist (X ω') (Z ω') ^ (-t) ∂H.probMeasure ≤ rieszBound B t := by
    have hmp :=
      (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hZ_meas.aemeasurable).1 hInd
    rw [← lintegral_map hker_meas (hX_meas.prodMk hZ_meas), hmp,
      lintegral_prod_symm _ hker_meas.aemeasurable]
    exact (lintegral_mono fun z ↦ hlawX ▸ lintegral_edist_rpow_withDensity_le
      (H.isDensity (i (k + 1))) hB0 (hB (i (k + 1))) ht0 z).trans_eq (by simp)
  refine ((lintegral_mono hpt).trans_eq
    (lintegral_const_mul _ (hXZ_ker_meas.comp (measurable_shiftSample w)))).trans ?_
  rw [(H.measurePreserving_shiftSample w).lintegral_comp hXZ_ker_meas]
  exact mul_le_mul_of_nonneg_left h_ind_int zero_le

private lemma homogeneous_attractor_dimH_ge_ae {M : ℕ} (hM : 2 ≤ M) (H : RandomIFS M)
    {a t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ j : Fin M, H.r j = a)
    (ht0 : 0 < t) (ht1 : t < 1) (htH : t < H.simDim) :
    ∀ᵐ ω : SampleSpace M ∂H.probMeasure, ENNReal.ofReal t ≤ dimH (H.attractor ω) := by
  have hM_pos : 0 < M := by omega
  have _ := isProbabilityMeasure_uniformSeqMeasure hM_pos; let ν := uniformSeqMeasure M
  let bMax (j : Fin M) : ℝ := max (Classical.choose (H.isDensity j).bddAbove) 0
  let B : ℝ := ∑ m : Fin M, bMax m; have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hB : ∀ m : Fin M, ∀ x : ℝ, H.φ m x ≤ B := fun m x ↦
    (Classical.choose_spec (H.isDensity m).bddAbove ⟨x, rfl⟩).trans <| (le_max_left _ 0).trans <|
      Finset.single_le_sum (f := bMax) (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ m)
  have hker_meas : Measurable fun q : ℝ × ℝ ↦ edist q.1 q.2 ^ (-t) :=
    (ENNReal.continuous_rpow_const (y := -t)).measurable.comp continuous_edist.measurable
  let Ψ : SampleSpace M → (ℕ → Fin M) × (ℕ → Fin M) → ℝ≥0∞ := fun ω p ↦ H.goodSampleSet.indicator
    (fun ω' ↦ edist (safeCodingMap H (ω', p.1)) (safeCodingMap H (ω', p.2)) ^ (-t)) ω
  have hΨ_meas : Measurable (Function.uncurry Ψ) := by
    let ΩP := SampleSpace M × ((ℕ → Fin M) × (ℕ → Fin M))
    have hf1 : Measurable fun q : ΩP ↦ safeCodingMap H (q.1, q.2.1) :=
      (measurable_safeCodingMap H).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hf2 : Measurable fun q : ΩP ↦ safeCodingMap H (q.1, q.2.2) :=
      (measurable_safeCodingMap H).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have heq : Function.uncurry Ψ = (H.goodSampleSet ×ˢ univ).indicator
        fun q ↦ edist (safeCodingMap H (q.1, q.2.1)) (safeCodingMap H (q.1, q.2.2)) ^ (-t) := by
      ext ⟨ω, p⟩; by_cases hω : ω ∈ H.goodSampleSet <;> simp [Ψ, hω]
    exact heq ▸ (hker_meas.comp (hf1.prodMk hf2)).indicator
      ((measurableSet_goodSampleSet H).prod MeasurableSet.univ)
  have hC_φ_lt : rieszBound B t < ⊤ := by
    have hq_lt : ENNReal.ofReal ((2 : ℝ) ^ (t - 1)) < 1 := ENNReal.ofReal_one ▸
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_iff_lt.2 hq_lt))⟩
  let gk : ℕ → (ℕ → Fin M) × (ℕ → Fin M) → ℝ≥0∞ := fun k ↦
    (prefixEqSet M k).indicator fun _ ↦ ENNReal.ofReal ((a ^ (k + 1)) ^ (-t)) * rieszBound B t
  have hae_p : ∀ᵐ p ∂(ν.prod ν), ∫⁻ ω, Ψ ω p ∂H.probMeasure ≤ ∑' k : ℕ, gk k p := by
    have hne : ∀ᵐ p : (ℕ → Fin M) × (ℕ → Fin M) ∂(ν.prod ν), p.1 ≠ p.2 := mem_ae_iff.2 <| by
      rw [show {p : (ℕ → Fin M) × (ℕ → Fin M) | p.1 ≠ p.2}ᶜ = {p | p.1 = p.2} by ext; simp]
      exact uniformSeqMeasure_prod_diag_eq_zero hM
    filter_upwards [hne] with p hp; classical
    have hex : ∃ m : ℕ, p.1 m ≠ p.2 m := Function.ne_iff.1 hp
    let k := Nat.find hex
    have hpref : ∀ m < k, p.1 m = p.2 m := fun m hm ↦ not_ne_iff.1 (Nat.find_min hex hm)
    have hle := lintegral_edist_rpow_diverge_le H ha0 hr hB0 hB ht0 hpref (Nat.find_spec hex)
    have hgk : ENNReal.ofReal ((a ^ (k + 1)) ^ (-t)) * rieszBound B t = gk k p := by
      change _ = (prefixEqSet M k).indicator _ p; rw [Set.indicator_of_mem (mem_prefixEqSet hpref)]
    exact (hle.trans_eq hgk).trans (le_tsum (fun m ↦ gk m p) k)
  have hgk_bound : ∀ k : ℕ, ∫⁻ p, gk k p ∂(ν.prod ν) ≤
      (ENNReal.ofReal (a ^ (-t)) * rieszBound B t) *
        (ENNReal.ofReal ((M : ℝ)⁻¹ * a ^ (-t))) ^ k := fun k ↦ by
    have hinv : (M : ℝ≥0∞)⁻¹ = ENNReal.ofReal (M : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hM_pos), ENNReal.ofReal_natCast]
    have hPref_le : (ν.prod ν) (prefixEqSet M k) ≤ (ENNReal.ofReal (M : ℝ)⁻¹) ^ k := by
      simpa [hinv] using uniformSeqMeasure_prod_prefixEqSet_le hM_pos k
    have hpow_a : (a ^ (k + 1)) ^ (-t) = a ^ (-t) * (a ^ (-t)) ^ k := by
      rw [← Real.rpow_natCast a (k + 1), ← Real.rpow_mul ha0.le, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, Real.rpow_add ha0, mul_comm (k : ℝ) (-t),
        Real.rpow_mul ha0.le, Real.rpow_natCast, mul_comm]
    rw [lintegral_indicator (measurableSet_prefixEqSet M k), setLIntegral_const]
    refine (mul_le_mul_of_nonneg_left hPref_le zero_le).trans_eq ?_
    rw [hpow_a, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_mul (by positivity), mul_pow]; ring
  have hratio_lt : (M : ℝ)⁻¹ * a ^ (-t) < 1 := by
    have hsum : 1 < ∑ j : Fin M, |H.r j| ^ t := (H.lt_simDim_iff hM_pos).1 htH
    simp only [hr, abs_of_pos ha0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hinv_lt : ((M : ℝ) * a ^ t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsum
    rwa [mul_inv, ← Real.rpow_neg ha0.le] at hinv_lt
  have htotal_lt : ∫⁻ ω, (∫⁻ p, Ψ ω p ∂(ν.prod ν)) ∂H.probMeasure < ⊤ := by
    have hsum_le : ∫⁻ ω, (∫⁻ p, Ψ ω p ∂(ν.prod ν)) ∂H.probMeasure ≤
        (ENNReal.ofReal (a ^ (-t)) * rieszBound B t) *
          (1 - ENNReal.ofReal ((M : ℝ)⁻¹ * a ^ (-t)))⁻¹ := by
      rw [lintegral_lintegral_swap hΨ_meas.aemeasurable]
      calc ∫⁻ p, (∫⁻ ω, Ψ ω p ∂H.probMeasure) ∂(ν.prod ν)
          ≤ ∫⁻ p, (∑' k : ℕ, gk k p) ∂(ν.prod ν) := lintegral_mono_ae hae_p
        _ ≤ ∑' k : ℕ, (ENNReal.ofReal (a ^ (-t)) * rieszBound B t) *
              (ENNReal.ofReal ((M : ℝ)⁻¹ * a ^ (-t))) ^ k := by
            rw [lintegral_tsum fun k ↦
              (measurable_const.indicator (measurableSet_prefixEqSet M k)).aemeasurable]
            exact tsum_le_tsum hgk_bound
        _ = (ENNReal.ofReal (a ^ (-t)) * rieszBound B t) *
              (1 - ENNReal.ofReal ((M : ℝ)⁻¹ * a ^ (-t)))⁻¹ := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hr_enn_lt : ENNReal.ofReal ((M : ℝ)⁻¹ * a ^ (-t)) < 1 :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hratio_lt
    exact hsum_le.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC_φ_lt)
      (ENNReal.inv_lt_top.2 (tsub_pos_iff_lt.2 hr_enn_lt)))
  filter_upwards [goodSampleSet_ae H,
    ae_lt_top hΨ_meas.lintegral_prod_right' htotal_lt.ne] with ω hω hfin
  let μ_ω : Measure ℝ := ν.map (H.codingMap ω)
  have hcod_cont := continuous_codingMap_of_homogeneous hM_pos H ha0 ha1 hr hω
  have hcod_meas := hcod_cont.measurable
  have hattr_meas : MeasurableSet (H.attractor ω) :=
    (isCompact_range hcod_cont).isClosed.measurableSet
  have hμ_attr : μ_ω (H.attractor ω) = 1 := by
    rw [Measure.map_apply hcod_meas hattr_meas, H.attractor_def, preimage_range, measure_univ]
  have hμ_rest : μ_ω.restrict (H.attractor ω) = μ_ω := by
    ext S hS; rw [Measure.restrict_apply hS, Measure.map_apply hcod_meas (hS.inter hattr_meas),
      Measure.map_apply hcod_meas hS]; congr 1; ext sq; simp [H.attractor_def]
  refine MeasureTheory.ofReal_le_dimH_of_lintegral_edist_rpow_lt_top ht0.le hattr_meas
    (by rw [hμ_attr]; exact one_ne_zero) (by rw [hμ_attr]; exact ENNReal.one_ne_top) ?_
  rw [hμ_rest, ← lintegral_prod _ hker_meas.aemeasurable,
    Measure.map_prod_map ν ν hcod_meas hcod_meas,
    lintegral_map hker_meas (hcod_meas.prodMap hcod_meas)]
  exact (lintegral_congr fun p ↦ by simp [Ψ, safeCodingMap, hω]).trans_lt hfin

/-- **Fact `\label{prop:S_dim}` (lower bound)**: for any RIFS `F` on `ℝ` with `0 < L`,
`ENNReal.ofReal (min 1 F.simDim) ≤ dimH (F.attractor ω)` for `F.probMeasure`-almost every `ω`. -/
theorem attractor_dimH_ge_ae {L : ℕ} (hL : 0 < L) (F : RandomIFS L) :
    ∀ᵐ ω : SampleSpace L ∂F.probMeasure,
      ENNReal.ofReal (min 1 F.simDim) ≤ dimH (F.attractor ω) := by
  rcases eq_or_lt_of_le F.simDim_nonneg with hs0 | hs_pos
  · exact Eventually.of_forall fun _ ↦ by
      rw [← hs0, min_eq_right zero_le_one, ENNReal.ofReal_zero]; exact zero_le
  · let s₀ : ℝ := min 1 F.simDim; have hs₀_pos : 0 < s₀ := lt_min zero_lt_one hs_pos
    let tm : ℕ → ℝ := fun m ↦ (1 - 1 / ((m : ℝ) + 2)) * s₀
    have hae_m : ∀ m : ℕ, ∀ᵐ ω : SampleSpace L ∂F.probMeasure,
        ENNReal.ofReal (tm m) ≤ dimH (F.attractor ω) := fun m ↦ by
      have hdiv_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      have hdiv_lt : (1 : ℝ) / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      have htm_pos : 0 < tm m := mul_pos (by linarith) hs₀_pos
      have htm_lt_s₀ : tm m < s₀ := (mul_lt_iff_lt_one_left hs₀_pos).2 (by linarith)
      have htm_lt_1 : tm m < 1 := htm_lt_s₀.trans_le (min_le_left _ _)
      have htm_lt_F : tm m < F.simDim := htm_lt_s₀.trans_le (min_le_right _ _)
      obtain ⟨n, hn, U, a, hU, ha0, ha1, hr, hsub, hdimH⟩ :=
        exists_homogeneous_subRIFS hL F (ε := (F.simDim - tm m) / 2) (by linarith)
      let H := F.subsystem n hn U; have hrH : ∀ j : Fin U.card, H.r j = a := hr
      have htH : tm m < H.simDim := by linarith
      have hM2 : 2 ≤ U.card := by
        by_contra hlt2
        have hsum : 1 < ∑ j : Fin U.card, |H.r j| ^ tm m := (H.lt_simDim_iff hU.card_pos).1 htH
        simp only [hrH, abs_of_pos ha0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hsum
        have hU_real : (U.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : U.card ≤ 1)
        linarith [Real.rpow_lt_one ha0.le ha1 htm_pos,
          mul_le_mul_of_nonneg_right hU_real (by positivity : 0 ≤ a ^ tm m)]
      filter_upwards [ae_of_map_eq (F.measurable_subtreeMap _)
        (F.map_subsystemMap_eq_probMeasure n hn U)
        (homogeneous_attractor_dimH_ge_ae hM2 H ha0 ha1 hrH htm_pos htm_lt_1 htH),
        goodSampleSet_ae F] with ω hH_dim hgood
      exact hH_dim.trans (dimH_mono (hsub ω hgood))
    filter_upwards [ae_all_iff.2 hae_m] with ω hω
    have hinv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun m ↦ by dsimp only [Function.comp_apply]; push_cast; ring
    have htend_tm : Tendsto tm atTop (𝓝 s₀) := by
      simpa [tm] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const s₀
    exact le_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_tm) hω

/-- **Fact `\label{prop:S_dim}` (Dimension of an RIFS)**: for any RIFS `F` on `ℝ` with `0 < L`,
for `F.probMeasure`-almost every realization `ω`, the Hausdorff dimension, lower box-counting
dimension, and upper box-counting dimension of `F.attractor ω` all coincide and equal
`min(1, F.simDim)`. -/
theorem attractor_dimensions_ae {L : ℕ} (hL : 0 < L) (F : RandomIFS L) :
    ∀ᵐ ω : SampleSpace L ∂F.probMeasure,
      dimH (F.attractor ω) = Metric.lowerBoxDim (F.attractor ω) ∧
      Metric.lowerBoxDim (F.attractor ω) = Metric.upperBoxDim (F.attractor ω) ∧
      Metric.upperBoxDim (F.attractor ω) = ENNReal.ofReal (min 1 F.simDim) := by
  filter_upwards [attractor_dimH_ge_ae hL F, goodSampleSet_ae F] with ω hlo hgood
  have h1 := Metric.dimH_le_lowerBoxDim (F.attractor ω)
  have h2 := Metric.lowerBoxDim_le_upperBoxDim (F.attractor ω)
  have h3 := attractor_upperBoxDim_le hL F hgood
  exact ⟨le_antisymm h1 (h2.trans (h3.trans hlo)), le_antisymm h2 (h3.trans (hlo.trans h1)),
    le_antisymm h3 ((hlo.trans h1).trans h2)⟩

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity instantiation of `attractor_dimensions_ae` on the
subcritical witness `twoFifthsUniformRIFS` (`simDim < 1`). -/
theorem attractor_dimensions_ae_twoFifthsUniformRIFS :
    ∀ᵐ ω : SampleSpace 2 ∂twoFifthsUniformRIFS.probMeasure,
      dimH (twoFifthsUniformRIFS.attractor ω) =
        Metric.lowerBoxDim (twoFifthsUniformRIFS.attractor ω) ∧
      Metric.lowerBoxDim (twoFifthsUniformRIFS.attractor ω) =
        Metric.upperBoxDim (twoFifthsUniformRIFS.attractor ω) ∧
      Metric.upperBoxDim (twoFifthsUniformRIFS.attractor ω) =
        ENNReal.ofReal twoFifthsUniformRIFS.simDim := by
  have hmin := min_eq_right simDim_twoFifthsUniformRIFS_lt_one.le
  simpa only [hmin] using attractor_dimensions_ae (by norm_num) twoFifthsUniformRIFS

/-- Non-vacuity instantiation of `attractor_dimensions_ae` and `attractor_volume_pos_ae` on the
supercritical witness `uniformTwoThirdsRIFS`
(`1 < simDim`). -/
theorem attractor_dimensions_ae_uniformTwoThirdsRIFS :
    ∀ᵐ ω : SampleSpace 2 ∂uniformTwoThirdsRIFS.probMeasure,
      dimH (uniformTwoThirdsRIFS.attractor ω) = 1 ∧
      Metric.lowerBoxDim (uniformTwoThirdsRIFS.attractor ω) = 1 ∧
      Metric.upperBoxDim (uniformTwoThirdsRIFS.attractor ω) = 1 ∧
      0 < volume (uniformTwoThirdsRIFS.attractor ω) := by
  have hmin : ENNReal.ofReal (min 1 uniformTwoThirdsRIFS.simDim) = 1 := by
    rw [min_eq_left one_lt_simDim_uniformTwoThirdsRIFS.le, ENNReal.ofReal_one]
  filter_upwards [attractor_dimensions_ae (by norm_num) uniformTwoThirdsRIFS,
    attractor_volume_pos_ae (by norm_num) uniformTwoThirdsRIFS
      one_lt_simDim_uniformTwoThirdsRIFS] with ω ⟨h1, h2, h3⟩ hvol
  rw [hmin] at h3; exact ⟨by rw [h1, h2, h3], by rw [h2, h3], h3, hvol⟩

end Papers.arxiv_2305_00246
