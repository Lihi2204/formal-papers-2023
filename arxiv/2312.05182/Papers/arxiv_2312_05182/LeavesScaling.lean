module

/- Source paper attribution (adapted work):
   Adapted from: Lukas Schoug, "Scaling properties of a random Yule tree embedded in R^D",
   arXiv:2312.05182, https://arxiv.org/abs/2312.05182. Copyright (c) 2023 Lukas Schoug,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2312_05182.Model

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Active Leaves and Scaling Law for the Euclidean Yule Tree

This module formalizes the active leaf count $\mathcal{N}_\lambda(t)$, almost-sure non-explosion of
the continuous-time Euclidean Yule tree $\mathcal{T}_\lambda^x(t) \subseteq \mathbb{R}^D$
(Proposition 2.2), and the space-time scaling relation on
`TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin D))` (Lemma 4.1) from
`arXiv:2312.05182`.

## Main declarations

- `Papers.arxiv_2312_05182.isYuleLeafAt`, `Papers.arxiv_2312_05182.yuleLeafEncard`,
  `Papers.arxiv_2312_05182.yuleLeafCount`:
  active leaf predicate at time `t`, extended cardinality in `ℕ∞`, natural-number leaf count
  $\mathcal{N}(t)$, prefix-freeness, and Borel measurability.
- `Papers.arxiv_2312_05182.yuleMeasure_yuleLeafEncard_eq_top`,
  `Papers.arxiv_2312_05182.ae_finite_isYuleLeafAt`,
  `Papers.arxiv_2312_05182.ae_finite_yuleBirthTime_le`:
  almost-sure non-explosion of active leaves and of all nodes born on or before `max t 0`.
- `Papers.arxiv_2312_05182.yuleMeasure_real_yuleLeafCount_eq`,
  `Papers.arxiv_2312_05182.yuleMeasure_yuleLeafCount_eq_zero`,
  `Papers.arxiv_2312_05182.integral_yuleLeafCount`:
  Proposition 2.2 geometric (`\mathrm{Fs}(e^{-\lambda t})`) distribution and expectation
  $\mathbb{E}[\mathcal{N}_\lambda(t)] = e^{\lambda t}$.
- `Papers.arxiv_2312_05182.scaleYuleSample`, `Papers.arxiv_2312_05182.scaleNonemptyCompacts`,
  `Papers.arxiv_2312_05182.measurePreserving_scaleYuleSample`,
  `Papers.arxiv_2312_05182.yuleTreeSet_scaleYuleSample`,
  `Papers.arxiv_2312_05182.yuleMeasure_map_scaleNonemptyCompacts_yuleTreeCompact`,
  `Papers.arxiv_2312_05182.yuleTreeCompact_three_way_scaling`:
  measure-preserving sample rescaling, pointwise geometric scaling of `yuleTreeSet` and
  `yuleTreeCompact`, Lemma 4.1 equality in law on `NonemptyCompacts`, and the repaired three-way
  scaling identity.
- `Papers.arxiv_2312_05182.yuleMeasure_map_scale_inv_one_two_ne`:
  concrete counterexample at $\lambda = 1$, $t = 2$ witnessing that
  $\mathcal{T}_1(\lambda t) / \lambda$ does not have the same law as $\mathcal{T}_{\lambda t}(1)$.

## Source correspondence

- `random_tree_mprf_revised.tex` (`arXiv:2312.05182`):
  - Proposition 2.2 (`\label{prop:number_of_leaves}`, lines 201–208):
    `Papers.arxiv_2312_05182.yuleMeasure_real_yuleLeafCount_eq`,
    `Papers.arxiv_2312_05182.yuleMeasure_yuleLeafCount_eq_zero`,
    `Papers.arxiv_2312_05182.integral_yuleLeafCount`.
  - Lemma 4.1 (`\label{lem:scaling}`, lines 320–329):
    `Papers.arxiv_2312_05182.measurePreserving_scaleYuleSample`,
    `Papers.arxiv_2312_05182.yuleTreeSet_scaleYuleSample`,
    `Papers.arxiv_2312_05182.yuleMeasure_map_scaleNonemptyCompacts_yuleTreeCompact`,
    `Papers.arxiv_2312_05182.yuleTreeCompact_three_way_scaling`.

## Formalization Notes

- In `arXiv:2312.05182`, the second sentence of Lemma 4.1 lists
  $\mathcal{T}_1(\lambda t) / \lambda$ alongside $\mathcal{T}_\lambda(t) / t$ and
  $\mathcal{T}_{\lambda t}(1)$. Applying the first sentence of Lemma 4.1 gives
  $\mathcal{T}_1(\lambda t) / \lambda \stackrel{d}{=} \mathcal{T}_\lambda(t)$ and
  $\mathcal{T}_1(\lambda t) / (\lambda t) \stackrel{d}{=} \mathcal{T}_{\lambda t}(1)
  \stackrel{d}{=} \mathcal{T}_\lambda(t) / t$; see
  `Papers.arxiv_2312_05182.yuleTreeCompact_three_way_scaling` and the counterexample
  `Papers.arxiv_2312_05182.yuleMeasure_map_scale_inv_one_two_ne` at $\lambda = 1$, $t = 2$.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2312_05182

/-! ### 1. Active leaves $\mathcal{N}_\lambda(t)$, Proposition 2.2, and non-explosion -/

section ActiveLeaves

/-- Node `u` is an active leaf at time `t` when born on or before `max t 0` and splitting strictly
after `max t 0`. -/
def isYuleLeafAt {D : ℕ} (t : ℝ) (u : List Bool) (ω : YuleSampleSpace D) : Prop :=
  yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0) ∧ ENNReal.ofReal (max t 0) < yuleSplitTime u ω

theorem isYuleLeafAt_def {D : ℕ} (t : ℝ) (u : List Bool) (ω : YuleSampleSpace D) :
    isYuleLeafAt t u ω ↔
      yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0) ∧ ENNReal.ofReal (max t 0) < yuleSplitTime u ω :=
  Iff.rfl

/-- Extended cardinality in `ℕ∞` of active leaves at time `t`. -/
def yuleLeafEncard (D : ℕ) (t : ℝ) (ω : YuleSampleSpace D) : ℕ∞ :=
  {u : List Bool | isYuleLeafAt t u ω}.encard

theorem yuleLeafEncard_def (D : ℕ) (t : ℝ) (ω : YuleSampleSpace D) :
    yuleLeafEncard D t ω = {u : List Bool | isYuleLeafAt t u ω}.encard := rfl

/-- Natural-number count $\mathcal{N}(t)$ of active leaves at time `t`. -/
def yuleLeafCount (D : ℕ) (t : ℝ) (ω : YuleSampleSpace D) : ℕ :=
  {u : List Bool | isYuleLeafAt t u ω}.ncard

theorem yuleLeafCount_def (D : ℕ) (t : ℝ) (ω : YuleSampleSpace D) :
    yuleLeafCount D t ω = {u : List Bool | isYuleLeafAt t u ω}.ncard := rfl

theorem yuleLeafCount_eq_toNat_encard (D : ℕ) (t : ℝ) (ω : YuleSampleSpace D) :
    yuleLeafCount D t ω = ENat.toNat (yuleLeafEncard D t ω) := rfl

/-- Active leaves at any time `t` form a prefix-free antichain in `List Bool`. -/
theorem isPrefix_eq_of_isYuleLeafAt {D : ℕ} {t : ℝ} {u v : List Bool} {ω : YuleSampleSpace D}
    (hu : isYuleLeafAt t u ω) (hv : isYuleLeafAt t v ω) (hpre : u <+: v) : u = v := by
  rcases hpre with ⟨w, rfl⟩; cases w with
  | nil => simp
  | cons b w' =>
    have hle : yuleSplitTime u ω ≤ yuleBirthTime (u ++ b :: w') ω := by
      rw [← yuleBirthTime_append_singleton u b]; exact yuleBirthTime_le_of_isPrefix ⟨w', by simp⟩ ω
    exact False.elim (not_lt_of_ge (hle.trans hv.1) hu.2)

theorem toENNReal_yuleLeafEncard (D : ℕ) (t : ℝ) (ω : YuleSampleSpace D) :
    (yuleLeafEncard D t ω : ℝ≥0∞) =
      ∑' u : List Bool,
        ({u : List Bool | isYuleLeafAt t u ω}).indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
  rw [yuleLeafEncard_def, ← ENNReal.tsum_set_one,
    _root_.tsum_subtype {u : List Bool | isYuleLeafAt t u ω} (fun _ ↦ (1 : ℝ≥0∞))]

private lemma measurable_ennreal_tsum {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) : Measurable (fun x ↦ ∑' i, f i x) := by
  simp_rw [tsum_eq_iSup_sum]; exact .iSup fun s ↦ s.measurable_fun_sum fun i _ ↦ hf i

/-- Joint measurability of `(t, ω) ↦ yuleLeafEncard D t ω`. -/
theorem measurable_yuleLeafEncard_uncurry (D : ℕ) :
    Measurable (fun p : ℝ × YuleSampleSpace D ↦ yuleLeafEncard D p.1 p.2) := by
  classical
  have hc : Measurable (fun p : ℝ × YuleSampleSpace D ↦ ENNReal.ofReal (max p.1 0)) :=
    ENNReal.measurable_ofReal.comp (measurable_fst.max measurable_const)
  have htsum : Measurable (fun p : ℝ × YuleSampleSpace D ↦ (yuleLeafEncard D p.1 p.2 : ℝ≥0∞)) := by
    simp_rw [toENNReal_yuleLeafEncard]
    refine measurable_ennreal_tsum fun u ↦ ?_
    have heq : (fun p : ℝ × YuleSampleSpace D ↦
        ({w : List Bool | isYuleLeafAt p.1 w p.2}).indicator (fun _ ↦ (1 : ℝ≥0∞)) u) =
        {p : ℝ × YuleSampleSpace D | isYuleLeafAt p.1 u p.2}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext p; by_cases h : isYuleLeafAt p.1 u p.2 <;> simp [h]
    rw [heq]; refine measurable_const.indicator ?_
    exact (measurableSet_le ((measurable_yuleBirthTime u).comp measurable_snd) hc).inter
      (measurableSet_lt hc ((measurable_yuleSplitTime u).comp measurable_snd))
  rw [ENat.measurable_iff]; intro n
  have hpre : (fun p : ℝ × YuleSampleSpace D ↦ yuleLeafEncard D p.1 p.2) ⁻¹' {(n : ℕ∞)} =
      (fun p : ℝ × YuleSampleSpace D ↦ (yuleLeafEncard D p.1 p.2 : ℝ≥0∞)) ⁻¹' {(n : ℝ≥0∞)} := by
    ext p; simp [← ENat.toENNReal_inj]
  rw [hpre]; exact htsum (measurableSet_singleton _)

@[fun_prop] theorem measurable_yuleLeafEncard (D : ℕ) (t : ℝ) :
    Measurable (yuleLeafEncard D t) :=
  (measurable_yuleLeafEncard_uncurry D).comp (measurable_const.prodMk measurable_id)

@[fun_prop] theorem measurable_yuleLeafCount (D : ℕ) (t : ℝ) :
    Measurable (yuleLeafCount D t) := by
  rw [funext (yuleLeafCount_eq_toNat_encard D t)]
  exact measurable_from_top.comp (measurable_yuleLeafEncard D t)

theorem yuleLeafEncard_of_lt_root_wait {D : ℕ} {t : ℝ} (ht : 0 ≤ t) {ω : YuleSampleSpace D}
    (hwait : ENNReal.ofReal t < (ω []).1) : yuleLeafEncard D t ω = 1 := by
  have heq : {u : List Bool | isYuleLeafAt t u ω} = {[]} := by
    ext u; simp only [mem_singleton_iff, Set.mem_ofPred_eq, isYuleLeafAt_def, max_eq_left ht]
    cases u with
    | nil => simp [hwait]
    | cons b v =>
      simp only [yuleBirthTime_cons, reduceCtorEq, iff_false, not_and]
      exact fun h ↦ absurd (hwait.trans_le (le_self_add.trans h)) (lt_irrefl _)
  simp [yuleLeafEncard_def, heq]

theorem yuleLeafEncard_of_root_wait_le {D : ℕ} {t : ℝ} (ht : 0 ≤ t) {ω : YuleSampleSpace D}
    (hwait : (ω []).1 ≤ ENNReal.ofReal t) :
    yuleLeafEncard D t ω =
      yuleLeafEncard D (t - ((ω []).1).toReal) (yuleShift [false] ω) +
        yuleLeafEncard D (t - ((ω []).1).toReal) (yuleShift [true] ω) := by
  let s := ((ω []).1).toReal
  have hfin : (ω []).1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwait
  have hs_le : s ≤ t := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hwait).trans_eq
    (ENNReal.toReal_ofReal ht)
  have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs_le
  have hsub : ENNReal.ofReal (t - s) = ENNReal.ofReal t - (ω []).1 := by
    rw [ENNReal.ofReal_sub t ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
  have ht_eq : ENNReal.ofReal t = (ω []).1 + ENNReal.ofReal (t - s) := by
    rw [hsub, add_tsub_cancel_of_le hwait]
  have hchild : ∀ (b : Bool) (v : List Bool),
      isYuleLeafAt t (b :: v) ω ↔ isYuleLeafAt (t - s) v (yuleShift [b] ω) := fun b v ↦ by
    simp only [isYuleLeafAt_def, max_eq_left ht, max_eq_left hts_nn, yuleBirthTime_cons,
      yuleSplitTime_cons]
    refine and_congr ?_ ?_
    · rw [hsub]; exact (ENNReal.le_sub_iff_add_le_left hfin hwait).symm
    · conv_lhs => rw [ht_eq]
      exact ENNReal.add_lt_add_iff_left hfin
  have hset : {u : List Bool | isYuleLeafAt t u ω} =
      ((false :: ·) '' {v | isYuleLeafAt (t - s) v (yuleShift [false] ω)}) ∪
        ((true :: ·) '' {v | isYuleLeafAt (t - s) v (yuleShift [true] ω)}) := by
    ext u; cases u with
    | nil => simp [isYuleLeafAt_def, max_eq_left ht, not_lt.mpr hwait]
    | cons b v => cases b <;> simp [hchild]
  have hdisj : Disjoint
      ((false :: ·) '' {v | isYuleLeafAt (t - s) v (yuleShift [false] ω)})
      ((true :: ·) '' {v | isYuleLeafAt (t - s) v (yuleShift [true] ω)}) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ by dsimp at h1 h2; cases h1.trans h2.symm
  rw [yuleLeafEncard_def, hset, encard_union_eq hdisj,
    (List.cons_injective (a := false)).encard_image,
    (List.cons_injective (a := true)).encard_image, yuleLeafEncard_def, yuleLeafEncard_def]

private lemma yuleMeasure_forall_birthTime_replicate_le_eq_zero (D : ℕ) [NeZero D] {lam s : ℝ}
    (hlam : 0 ≤ lam) (hs : 0 ≤ s) (u : List Bool) :
    yuleMeasure D lam
      {ω | ∀ m : ℕ, yuleBirthTime (u ++ List.replicate m false) ω ≤ ENNReal.ofReal s} = 0 := by
  have hshift : {ω : YuleSampleSpace D |
        ∀ m : ℕ, yuleBirthTime (u ++ List.replicate m false) ω ≤ ENNReal.ofReal s} ⊆
      yuleShift u ⁻¹' {ω | ∀ m : ℕ, yuleBirthTime (List.replicate m false) ω ≤ ENNReal.ofReal s} :=
    fun ω h m ↦ le_add_self.trans (by simpa [yuleBirthTime_append] using h m)
  have hmeas_root : MeasurableSet {ω : YuleSampleSpace D |
      ∀ m : ℕ, yuleBirthTime (List.replicate m false) ω ≤ ENNReal.ofReal s} := by
    rw [show {ω : YuleSampleSpace D |
        ∀ m : ℕ, yuleBirthTime (List.replicate m false) ω ≤ ENNReal.ofReal s} =
      ⋂ m : ℕ, {ω | yuleBirthTime (List.replicate m false) ω ≤ ENNReal.ofReal s} by ext; simp]
    exact MeasurableSet.iInter fun m ↦
      measurableSet_le (measurable_yuleBirthTime _) measurable_const
  refine measure_mono_null hshift ?_
  rw [(measurePreserving_yuleShift D lam u).measure_preimage hmeas_root.nullMeasurableSet]
  have hinj : Function.Injective (fun m : ℕ ↦ List.replicate m false) := fun m₁ m₂ h ↦ by
    simpa using congrArg List.length h
  let P0 := (expWaitingMeasure lam).prod
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))
  have hindep : iIndepFun (fun (m : ℕ) (ω : YuleSampleSpace D) ↦ (ω (List.replicate m false)).1)
      (yuleMeasure D lam) := by
    rw [yuleMeasure_def]
    exact (iIndepFun_infinitePi (P := fun _ : List Bool ↦ P0)
      (X := fun _ (p : ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) ↦ p.1)
      (fun _ ↦ measurable_fst)).precomp hinj
  have hle_pow : ∀ n : ℕ, yuleMeasure D lam
      {ω | ∀ m : ℕ, yuleBirthTime (List.replicate m false) ω ≤ ENNReal.ofReal s} ≤
        ENNReal.ofReal ((1 - Real.exp (-lam * s)) ^ n) := fun n ↦ by
    have hsub : {ω : YuleSampleSpace D |
          ∀ m : ℕ, yuleBirthTime (List.replicate m false) ω ≤ ENNReal.ofReal s} ⊆
        ⋂ m ∈ Finset.range n, (fun ω : YuleSampleSpace D ↦ (ω (List.replicate m false)).1) ⁻¹'
          Iic (ENNReal.ofReal s) :=
      fun ω hω ↦ mem_iInter₂.mpr fun m _ ↦ le_add_self.trans (by
        have h1 := hω (m + 1)
        rwa [List.replicate_succ', yuleBirthTime_append_singleton, yuleSplitTime_def] at h1)
    refine (measure_mono hsub).trans ?_
    rw [hindep.meas_biInter (fun m _ ↦ ⟨Iic (ENNReal.ofReal s), measurableSet_Iic, rfl⟩)]
    have hterm : ∀ m ∈ Finset.range n, yuleMeasure D lam
        ((fun ω : YuleSampleSpace D ↦ (ω (List.replicate m false)).1) ⁻¹' Iic (ENNReal.ofReal s)) =
        ENNReal.ofReal (1 - Real.exp (-lam * s)) := fun m _ ↦ by
      rw [(measurePreserving_fst_eval_yuleMeasure D lam _).measure_preimage
        measurableSet_Iic.nullMeasurableSet, expWaitingMeasure_Iic_ofReal hlam hs]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range,
      ENNReal.ofReal_pow (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
  by_cases h0 : lam * s = 0
  · refine nonpos_iff_eq_zero.mp ((hle_pow 1).trans ?_)
    have : -lam * s = 0 := by linarith
    simp [this]
  · have hpos : 0 < lam * s := lt_of_le_of_ne (mul_nonneg hlam hs) (Ne.symm h0)
    have hlt1 : 1 - Real.exp (-lam * s) < 1 := by linarith [Real.exp_pos (-lam * s)]
    have hnn : 0 ≤ 1 - Real.exp (-lam * s) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 - Real.exp (-lam * s)) ^ n))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1)
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hle_pow)

/-- `yuleLeafEncard D t` is almost surely nonzero for `0 ≤ lam`, `0 ≤ t`. -/
theorem yuleMeasure_yuleLeafEncard_eq_zero (D : ℕ) [NeZero D] {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    yuleMeasure D lam {ω | yuleLeafEncard D t ω = 0} = 0 := by
  refine measure_mono_null (fun ω hω ↦ ?_)
    (yuleMeasure_forall_birthTime_replicate_le_eq_zero D hlam ht [])
  simp only [Set.mem_ofPred_eq, yuleLeafEncard_def, encard_eq_zero,
    eq_empty_iff_forall_notMem] at hω ⊢
  intro m; simp only [List.nil_append]
  induction m with
  | zero => simp
  | succ m ih =>
    have hnot := hω (List.replicate m false)
    rw [isYuleLeafAt_def, max_eq_left ht, not_and, not_lt] at hnot
    rw [List.replicate_succ', yuleBirthTime_append_singleton]; exact hnot ih

private lemma lintegral_prod_add_eq_nat {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℕ∞} (hf : Measurable f) (hf0 : P {ω | f ω = 0} = 0)
    {k : ℕ} (c : Prop) [Decidable c]
    [∀ q : Ω × Ω, Decidable (c ∧ f q.1 + f q.2 = (k : ℕ∞))] :
    ∫⁻ q : Ω × Ω, (if c ∧ f q.1 + f q.2 = (k : ℕ∞) then (1 : ℝ≥0∞) else 0) ∂(P.prod P) =
      if c then
        ∑ j ∈ Finset.Ico 1 k,
          P {ω | f ω = (j : ℕ∞)} * P {ω | f ω = ((k - j : ℕ) : ℕ∞)}
      else 0 := by
  by_cases hc : c
  · rw [ite_eq_left hc]
    have hnull : (P.prod P) ({ω | f ω = 0} ×ˢ univ ∪ univ ×ˢ {ω | f ω = 0}) = 0 :=
      measure_union_null (by rw [Measure.prod_prod, hf0, zero_mul])
        (by rw [Measure.prod_prod, hf0, mul_zero])
    let R : ℕ → Set (Ω × Ω) := fun j ↦
      {ω | f ω = (j : ℕ∞)} ×ˢ {ω | f ω = ((k - j : ℕ) : ℕ∞)}
    have hR_meas : ∀ j, MeasurableSet (R j) := fun j ↦
      (hf (measurableSet_singleton _)).prod (hf (measurableSet_singleton _))
    have hR_disj : Set.PairwiseDisjoint (Finset.Ico 1 k : Set ℕ) R :=
      fun j₁ _ j₂ _ hne ↦ Set.disjoint_left.mpr fun q hq1 hq2 ↦
        hne (Nat.cast_injective (hq1.1.symm.trans hq2.1))
    have hae_eq : (fun q : Ω × Ω ↦ if c ∧ f q.1 + f q.2 = (k : ℕ∞) then (1 : ℝ≥0∞) else 0)
        =ᵐ[P.prod P] (⋃ j ∈ Finset.Ico 1 k, R j).indicator 1 := by
      have hae_s0 : ∀ᵐ q ∂(P.prod P), q ∉ ({ω | f ω = 0} ×ˢ univ ∪ univ ×ˢ {ω | f ω = 0}) := by
        rw [ae_iff, show {q : Ω × Ω | ¬ q ∉ ({ω | f ω = 0} ×ˢ univ ∪ univ ×ˢ {ω | f ω = 0})} =
          ({ω | f ω = 0} ×ˢ univ ∪ univ ×ˢ {ω | f ω = 0}) by ext q; exact not_not]
        exact hnull
      filter_upwards [hae_s0] with q hq0
      simp only [mem_union, mem_prod, Set.mem_ofPred_eq, mem_univ, and_true, true_and,
        not_or] at hq0
      have hiff : f q.1 + f q.2 = (k : ℕ∞) ↔ q ∈ ⋃ j ∈ Finset.Ico 1 k, R j := by
        constructor
        · intro hsum
          cases h1 : f q.1 with
          | top => rw [h1, top_add] at hsum; exact absurd hsum (ENat.top_ne_natCast _)
          | coe j₁ =>
            cases h2 : f q.2 with
            | top => rw [h2, add_top] at hsum; exact absurd hsum (ENat.top_ne_natCast _)
            | coe j₂ =>
              rw [h1, h2, ← Nat.cast_add, Nat.cast_inj] at hsum
              have hj1 : 1 ≤ j₁ := Nat.pos_of_ne_zero fun z ↦ hq0.1 (by rw [h1, z, Nat.cast_zero])
              have hj2 : 1 ≤ j₂ := Nat.pos_of_ne_zero fun z ↦ hq0.2 (by rw [h2, z, Nat.cast_zero])
              refine mem_iUnion₂.mpr ⟨j₁, Finset.mem_Ico.mpr ⟨hj1, by omega⟩, ?_⟩
              exact ⟨h1, by change f q.2 = _; rw [h2]; congr 1; omega⟩
        · rintro hmem; rcases mem_iUnion₂.mp hmem with ⟨j, hj, hqj1, hqj2⟩
          rw [Finset.mem_Ico] at hj; rw [hqj1, hqj2, ← Nat.cast_add]; congr 1; omega
      by_cases hmem : q ∈ ⋃ j ∈ Finset.Ico 1 k, R j
      · rw [ite_eq_left ⟨hc, hiff.mpr hmem⟩, indicator_of_mem hmem]; rfl
      · rw [ite_eq_right (fun h ↦ hmem (hiff.mp h.2)), indicator_of_notMem hmem]
    rw [lintegral_congr_ae hae_eq,
      lintegral_indicator_one (Finset.measurableSet_biUnion _ fun j _ ↦ hR_meas j),
      measure_biUnion_finset hR_disj (fun j _ ↦ hR_meas j)]
    exact Finset.sum_congr rfl fun j _ ↦ Measure.prod_prod _ _
  · rw [ite_eq_right hc]
    have h0 : ∀ q : Ω × Ω, (if c ∧ f q.1 + f q.2 = (k : ℕ∞) then (1 : ℝ≥0∞) else 0) = 0 :=
      fun q ↦ ite_eq_right fun h ↦ hc h.1
    simp_rw [h0, lintegral_zero]

private lemma yuleMeasure_yuleLeafEncard_split (D : ℕ) [NeZero D] {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) (k : ℕ) :
    yuleMeasure D lam {ω | yuleLeafEncard D t ω = (k : ℕ∞)} =
      (if k = 1 then ENNReal.ofReal (Real.exp (-lam * t)) else 0) +
        ∫⁻ τ, ∫⁻ q, (if τ ≤ ENNReal.ofReal t ∧
            yuleLeafEncard D (t - τ.toReal) q.1 +
              yuleLeafEncard D (t - τ.toReal) q.2 = (k : ℕ∞) then (1 : ℝ≥0∞) else 0)
          ∂((yuleMeasure D lam).prod (yuleMeasure D lam)) ∂(expWaitingMeasure lam) := by
  let E1 : Set (YuleSampleSpace D) := {ω | ENNReal.ofReal t < (ω []).1}
  let E2 : Set (YuleSampleSpace D) := {ω | (ω []).1 ≤ ENNReal.ofReal t}
  let Ek : Set (YuleSampleSpace D) := {ω | yuleLeafEncard D t ω = (k : ℕ∞)}
  have hm2 : MeasurableSet E2 :=
    measurableSet_le (measurable_fst.comp (measurable_pi_apply [])) measurable_const
  have hmk : MeasurableSet Ek := (measurable_yuleLeafEncard D t) (measurableSet_singleton _)
  have hsplit : yuleMeasure D lam Ek =
      yuleMeasure D lam (E1 ∩ Ek) + yuleMeasure D lam (E2 ∩ Ek) := by
    have hdisj : Disjoint (E1 ∩ Ek) (E2 ∩ Ek) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦
        not_lt_of_ge (show (ω []).1 ≤ ENNReal.ofReal t from h2.1)
          (show ENNReal.ofReal t < (ω []).1 from h1.1)
    rw [← measure_union hdisj (hm2.inter hmk)]
    congr 1; ext ω
    by_cases h : ENNReal.ofReal t < (ω []).1
    · simp [E1, E2, Ek, h, not_le_of_gt h]
    · simp [E1, E2, Ek, h, not_lt.mp h]
  have hpart1 : yuleMeasure D lam (E1 ∩ Ek) =
      if k = 1 then ENNReal.ofReal (Real.exp (-lam * t)) else 0 := by
    have heq_set : E1 ∩ Ek = if k = 1 then E1 else ∅ := by
      ext ω; split_ifs with hk1
      · subst hk1; simp only [E1, Ek, mem_inter_iff, Set.mem_ofPred_eq, Nat.cast_one,
          and_iff_left_iff_imp]; exact yuleLeafEncard_of_lt_root_wait ht
      · simp only [E1, Ek, mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false,
          not_and]; intro hw; rw [yuleLeafEncard_of_lt_root_wait ht hw]; exact mod_cast Ne.symm hk1
    rw [heq_set]; split_ifs with hk1
    · rw [show E1 = (fun ω : YuleSampleSpace D ↦ (ω []).1) ⁻¹' Ioi (ENNReal.ofReal t) from rfl,
        (measurePreserving_fst_eval_yuleMeasure D lam []).measure_preimage
          measurableSet_Ioi.nullMeasurableSet, expWaitingMeasure_Ioi_ofReal hlam ht]
    · simp
  let G : ℝ≥0∞ × (YuleSampleSpace D × YuleSampleSpace D) → ℝ≥0∞ := fun z ↦
    if z.1 ≤ ENNReal.ofReal t ∧ yuleLeafEncard D (t - z.1.toReal) z.2.1 +
      yuleLeafEncard D (t - z.1.toReal) z.2.2 = (k : ℕ∞) then 1 else 0
  have hG_meas : Measurable G := by
    classical
    have hmL1 : Measurable (fun z : ℝ≥0∞ × (YuleSampleSpace D × YuleSampleSpace D) ↦
        yuleLeafEncard D (t - z.1.toReal) z.2.1) :=
      (measurable_yuleLeafEncard_uncurry D).comp
        ((measurable_const.sub (ENNReal.measurable_toReal.comp measurable_fst)).prodMk
          (measurable_fst.comp measurable_snd))
    have hmL2 : Measurable (fun z : ℝ≥0∞ × (YuleSampleSpace D × YuleSampleSpace D) ↦
        yuleLeafEncard D (t - z.1.toReal) z.2.2) :=
      (measurable_yuleLeafEncard_uncurry D).comp
        ((measurable_const.sub (ENNReal.measurable_toReal.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_snd))
    have hmSum : MeasurableSet {z : ℝ≥0∞ × (YuleSampleSpace D × YuleSampleSpace D) |
        yuleLeafEncard D (t - z.1.toReal) z.2.1 +
          yuleLeafEncard D (t - z.1.toReal) z.2.2 = (k : ℕ∞)} := by
      have heq_u : {z : ℝ≥0∞ × (YuleSampleSpace D × YuleSampleSpace D) |
          yuleLeafEncard D (t - z.1.toReal) z.2.1 +
            yuleLeafEncard D (t - z.1.toReal) z.2.2 = (k : ℕ∞)} =
          ⋃ j ∈ Finset.range (k + 1),
            {z | yuleLeafEncard D (t - z.1.toReal) z.2.1 = (j : ℕ∞)} ∩
              {z | yuleLeafEncard D (t - z.1.toReal) z.2.2 = ((k - j : ℕ) : ℕ∞)} := by
        ext z; simp only [Set.mem_ofPred_eq, mem_iUnion, Finset.mem_range, mem_inter_iff]
        constructor
        · intro hsum
          cases h1 : yuleLeafEncard D (t - z.1.toReal) z.2.1 with
          | top => rw [h1, top_add] at hsum; exact absurd hsum (ENat.top_ne_natCast k)
          | coe j₁ =>
            cases h2 : yuleLeafEncard D (t - z.1.toReal) z.2.2 with
            | top => rw [h2, add_top] at hsum; exact absurd hsum (ENat.top_ne_natCast k)
            | coe j₂ =>
              rw [h1, h2, ← Nat.cast_add, Nat.cast_inj] at hsum
              exact ⟨j₁, by omega, rfl, by congr 1; omega⟩
        · rintro ⟨j, _, h1, h2⟩; rw [h1, h2, ← Nat.cast_add]; congr 1; omega
      rw [heq_u]
      exact Finset.measurableSet_biUnion _ fun j _ ↦
        (hmL1 (measurableSet_singleton _)).inter (hmL2 (measurableSet_singleton _))
    exact Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter hmSum)
      measurable_const measurable_const
  have hpart2_lint : yuleMeasure D lam (E2 ∩ Ek) =
      ∫⁻ τ, ∫⁻ q, G (τ, q) ∂((yuleMeasure D lam).prod (yuleMeasure D lam))
        ∂(expWaitingMeasure lam) := by
    rw [← lintegral_indicator_one (hm2.inter hmk)]
    have hcongr : ∀ ω : YuleSampleSpace D,
        (E2 ∩ Ek).indicator (1 : YuleSampleSpace D → ℝ≥0∞) ω =
        G ((ω []).1, (yuleShift [false] ω, yuleShift [true] ω)) := fun ω ↦ by
      by_cases hw : (ω []).1 ≤ ENNReal.ofReal t
      · have hrec := yuleLeafEncard_of_root_wait_le ht hw
        by_cases hk' : yuleLeafEncard D t ω = (k : ℕ∞)
        · have hm : ω ∈ E2 ∩ Ek := ⟨hw, hk'⟩
          rw [indicator_of_mem hm]; dsimp [G]; rw [← hrec]; simp [hw, hk']
        · have hm : ω ∉ E2 ∩ Ek := fun h ↦ hk' h.2
          rw [indicator_of_notMem hm]; dsimp [G]; rw [← hrec]; simp [hw, hk']
      · have hm : ω ∉ E2 ∩ Ek := fun h ↦ hw h.1
        rw [indicator_of_notMem hm]; dsimp [G]; simp [hw]
    simp_rw [hcongr]
    have hm_push : Measurable (fun ω : YuleSampleSpace D ↦
        ((ω []).1, (yuleShift [false] ω, yuleShift [true] ω))) :=
      (measurable_fst.comp (measurable_pi_apply [])).prodMk
        ((measurable_yuleShift [false]).prodMk (measurable_yuleShift [true]))
    rw [← lintegral_map hG_meas hm_push, yuleMeasure_map_root_wait_children D lam,
      lintegral_prod G hG_meas.aemeasurable]
  change yuleMeasure D lam Ek = _; rw [hsplit, hpart1, hpart2_lint]

/-- Exact geometric distribution of `yuleLeafEncard D t` in `ℝ≥0∞` (`0 ≤ lam`, `0 ≤ t`, `1 ≤ k`). -/
theorem yuleMeasure_yuleLeafEncard_eq_nat (D : ℕ) [NeZero D] {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {t : ℝ}, 0 ≤ t →
      yuleMeasure D lam {ω | yuleLeafEncard D t ω = (k : ℕ∞)} =
        ENNReal.ofReal (Real.exp (-lam * t) * (1 - Real.exp (-lam * t)) ^ (k - 1)) := by
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk t ht
    let G : ℝ≥0∞ × (YuleSampleSpace D × YuleSampleSpace D) → ℝ≥0∞ := fun z ↦
      if z.1 ≤ ENNReal.ofReal t ∧ yuleLeafEncard D (t - z.1.toReal) z.2.1 +
        yuleLeafEncard D (t - z.1.toReal) z.2.2 = (k : ℕ∞) then 1 else 0
    rw [yuleMeasure_yuleLeafEncard_split D hlam ht k]
    change (if k = 1 then ENNReal.ofReal (Real.exp (-lam * t)) else 0) +
      ∫⁻ τ, ∫⁻ q, G (τ, q) ∂((yuleMeasure D lam).prod (yuleMeasure D lam))
        ∂(expWaitingMeasure lam) = _
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hzero_inner : ∀ τ,
          ∫⁻ q, G (τ, q) ∂((yuleMeasure D lam).prod (yuleMeasure D lam)) = 0 := fun τ ↦ by
        by_cases hτ : τ ≤ ENNReal.ofReal t
        · have hs_le : τ.toReal ≤ t :=
            (ENNReal.toReal_mono ENNReal.ofReal_ne_top hτ).trans_eq (ENNReal.toReal_ofReal ht)
          have hconv := lintegral_prod_add_eq_nat (k := 1) (yuleMeasure D lam)
            (measurable_yuleLeafEncard D (t - τ.toReal))
            (yuleMeasure_yuleLeafEncard_eq_zero D hlam (sub_nonneg.mpr hs_le))
            (τ ≤ ENNReal.ofReal t)
          rw [ite_eq_left hτ, Finset.Ico_self, Finset.sum_empty] at hconv
          exact hconv
        · exact (lintegral_congr fun q ↦ ite_eq_right fun h ↦ hτ h.1).trans lintegral_zero
      rw [lintegral_congr hzero_inner, lintegral_zero, add_zero, ite_eq_left rfl, tsub_self,
        pow_zero, mul_one]
    · rw [ite_eq_right hk2.ne', zero_add]
      let φ : ℝ → ℝ := fun s ↦
        (k - 1 : ℕ) * Real.exp (-2 * lam * (t - s)) * (1 - Real.exp (-lam * (t - s))) ^ (k - 2)
      have hφ_cont : Continuous φ := by fun_prop
      have hinner : ∀ τ, ∫⁻ q, G (τ, q) ∂((yuleMeasure D lam).prod (yuleMeasure D lam)) =
          (Iic (ENNReal.ofReal t)).indicator (fun z ↦ ENNReal.ofReal (φ z.toReal)) τ := fun τ ↦ by
        by_cases hτ : τ ≤ ENNReal.ofReal t
        · conv_rhs => rw [indicator_of_mem hτ]
          have hs_le : τ.toReal ≤ t :=
            (ENNReal.toReal_mono ENNReal.ofReal_ne_top hτ).trans_eq (ENNReal.toReal_ofReal ht)
          have hts : 0 ≤ t - τ.toReal := sub_nonneg.mpr hs_le
          have hconv := lintegral_prod_add_eq_nat (k := k) (yuleMeasure D lam)
            (measurable_yuleLeafEncard D (t - τ.toReal))
            (yuleMeasure_yuleLeafEncard_eq_zero D hlam hts)
            (τ ≤ ENNReal.ofReal t)
          rw [ite_eq_left hτ] at hconv
          rw [show ∫⁻ q, G (τ, q) ∂((yuleMeasure D lam).prod (yuleMeasure D lam)) = _ from hconv]
          have hterm : ∀ j ∈ Finset.Ico 1 k,
              yuleMeasure D lam {ω | yuleLeafEncard D (t - τ.toReal) ω = (j : ℕ∞)} *
                yuleMeasure D lam {ω | yuleLeafEncard D (t - τ.toReal) ω = ((k - j : ℕ) : ℕ∞)} =
              ENNReal.ofReal (Real.exp (-2 * lam * (t - τ.toReal)) *
                (1 - Real.exp (-lam * (t - τ.toReal))) ^ (k - 2)) := fun j hj ↦ by
            rw [Finset.mem_Ico] at hj
            rw [ih j hj.2 hj.1 hts, ih (k - j) (by omega) (by omega) hts,
              ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _)
                (pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) _))]
            congr 1
            have hexp_mul : Real.exp (-lam * (t - τ.toReal)) * Real.exp (-lam * (t - τ.toReal)) =
                Real.exp (-2 * lam * (t - τ.toReal)) := by rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (-lam * (t - τ.toReal)) *
                (1 - Real.exp (-lam * (t - τ.toReal))) ^ (j - 1) *
                (Real.exp (-lam * (t - τ.toReal)) *
                  (1 - Real.exp (-lam * (t - τ.toReal))) ^ (k - j - 1))
                = (Real.exp (-lam * (t - τ.toReal)) * Real.exp (-lam * (t - τ.toReal))) *
                  ((1 - Real.exp (-lam * (t - τ.toReal))) ^ (j - 1) *
                    (1 - Real.exp (-lam * (t - τ.toReal))) ^ (k - j - 1)) := by ring
              _ = Real.exp (-2 * lam * (t - τ.toReal)) *
                  (1 - Real.exp (-lam * (t - τ.toReal))) ^ (k - 2) := by
                rw [hexp_mul, ← pow_add, show (j - 1) + (k - j - 1) = k - 2 by omega]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
            nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; exact (mul_assoc _ _ _).symm
        · conv_rhs => rw [indicator_of_notMem hτ]
          exact (lintegral_congr fun q ↦ ite_eq_right fun h ↦ hτ h.1).trans lintegral_zero
      rw [lintegral_congr hinner, lintegral_indicator measurableSet_Iic]
      have hφ_nn : ∀ τ ∈ Iic (ENNReal.ofReal t), 0 ≤ φ τ.toReal := fun τ hτ ↦ by
        have hs_le : τ.toReal ≤ t :=
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top hτ).trans_eq (ENNReal.toReal_ofReal ht)
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))
          (pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) _)
      have hφ_bdd : IntegrableOn (fun τ : ℝ≥0∞ ↦ φ τ.toReal) (Iic (ENNReal.ofReal t))
          (expWaitingMeasure lam) := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (s := Icc (0 : ℝ) t) hφ_cont.continuousOn
        refine Integrable.of_bound ((hφ_cont.measurable.comp
          ENNReal.measurable_toReal).aestronglyMeasurable) (max C 0) ?_
        rw [ae_restrict_iff' measurableSet_Iic]
        refine ae_of_all _ fun τ (hτ : τ ≤ ENNReal.ofReal t) ↦ ?_
        have hs_le : τ.toReal ≤ t :=
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top hτ).trans_eq (ENNReal.toReal_ofReal ht)
        exact (hC τ.toReal ⟨ENNReal.toReal_nonneg, hs_le⟩).trans (le_max_left _ _)
      have hφ_ae_nn : 0 ≤ᵐ[(expWaitingMeasure lam).restrict (Iic (ENNReal.ofReal t))]
          fun τ : ℝ≥0∞ ↦ φ τ.toReal := by
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Iic]; exact ae_of_all _ hφ_nn
      rw [← ofReal_integral_eq_lintegral_ofReal hφ_bdd hφ_ae_nn,
        setIntegral_Iic_expWaitingMeasure hlam ht hφ_cont.measurable]; congr 1
      let F : ℝ → ℝ := fun s ↦ -Real.exp (-lam * t) * (1 - Real.exp (-lam * (t - s))) ^ (k - 1)
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt F (lam * Real.exp (-lam * s) * φ s) s := fun s _ ↦ by
        have hd1 : HasDerivAt (fun r : ℝ ↦ -lam * (t - r)) ((-lam) * (0 - 1)) s :=
          ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-lam)
        have hd2 : HasDerivAt (fun r : ℝ ↦ 1 - Real.exp (-lam * (t - r)))
            (0 - Real.exp (-lam * (t - s)) * ((-lam) * (0 - 1))) s :=
          (hasDerivAt_const s 1).sub hd1.exp
        refine ((hd2.pow (k - 1)).const_mul (-Real.exp (-lam * t))).congr_deriv ?_
        have hexp_eq : Real.exp (-lam * s) * Real.exp (-2 * lam * (t - s)) =
            Real.exp (-lam * t) * Real.exp (-lam * (t - s)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [show k - 1 - 1 = k - 2 by omega]; dsimp [φ]
        calc -Real.exp (-lam * t) * (((k - 1 : ℕ) : ℝ) *
              (1 - Real.exp (-lam * (t - s))) ^ (k - 2) *
              (0 - Real.exp (-lam * (t - s)) * (-lam * (0 - 1))))
            = lam * ((k - 1 : ℕ) : ℝ) * (Real.exp (-lam * t) * Real.exp (-lam * (t - s))) *
              (1 - Real.exp (-lam * (t - s))) ^ (k - 2) := by ring
          _ = lam * Real.exp (-lam * s) * (((k - 1 : ℕ) : ℝ) * Real.exp (-2 * lam * (t - s)) *
              (1 - Real.exp (-lam * (t - s))) ^ (k - 2)) := by rw [← hexp_eq]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 t)]
      simp [F, zero_pow (show k - 1 ≠ 0 by omega)]

/-- Under `yuleMeasure D lam` (`0 ≤ lam`, `0 ≤ t`), the active leaf count never explodes (`≠ ⊤`). -/
theorem yuleMeasure_yuleLeafEncard_eq_top (D : ℕ) [NeZero D] {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    yuleMeasure D lam {ω | yuleLeafEncard D t ω = ⊤} = 0 := by
  let P := yuleMeasure D lam
  let E : ℕ → Set (YuleSampleSpace D) := fun n ↦ {ω | yuleLeafEncard D t ω = ((n + 1 : ℕ) : ℕ∞)}
  have hE_meas : ∀ n, MeasurableSet (E n) :=
    fun n ↦ (measurable_yuleLeafEncard D t) (measurableSet_singleton _)
  have hE_disj : Pairwise (Disjoint on E) := fun m n hmn ↦
    Set.disjoint_left.mpr fun ω hm hn ↦ hmn (Nat.succ.inj (Nat.cast_injective (hm.symm.trans hn)))
  have hsum : P (⋃ n : ℕ, E n) = 1 := by
    rw [measure_iUnion hE_disj hE_meas]
    let p := Real.exp (-lam * t)
    have hp_pos : 0 < p := Real.exp_pos _
    have hq_nn : 0 ≤ 1 - p := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have hq_lt : 1 - p < 1 := by linarith
    have hterm : ∀ n : ℕ, P (E n) = ENNReal.ofReal (p * (1 - p) ^ n) := fun n ↦ by
      simpa [E, p] using yuleMeasure_yuleLeafEncard_eq_nat D hlam (Nat.succ_pos n) ht
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hp_pos.le (pow_nonneg hq_nn n))
      ((summable_geometric_of_lt_one hq_nn hq_lt).mul_left p), tsum_mul_left,
      tsum_geometric_of_lt_one hq_nn hq_lt, sub_sub_cancel, mul_inv_cancel₀ hp_pos.ne',
      ENNReal.ofReal_one]
  have hsub : {ω : YuleSampleSpace D | yuleLeafEncard D t ω = ⊤} ⊆ (⋃ n : ℕ, E n)ᶜ :=
    fun ω htop hmem ↦ by
      rcases mem_iUnion.mp hmem with ⟨n, hn⟩
      exact ENat.top_ne_natCast (n + 1) (htop.symm.trans hn)
  exact measure_mono_null hsub
    (by rw [prob_compl_eq_one_sub (MeasurableSet.iUnion hE_meas), hsum, tsub_self])

/-- Almost surely under `yuleMeasure D lam` (`0 ≤ lam`), active leaves at time `t` are finite. -/
theorem ae_finite_isYuleLeafAt (D : ℕ) [NeZero D] {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    ∀ᵐ ω ∂(yuleMeasure D lam), {u : List Bool | isYuleLeafAt t u ω}.Finite := by
  have heq : ∀ ω : YuleSampleSpace D,
      {u : List Bool | isYuleLeafAt t u ω} = {u : List Bool | isYuleLeafAt (max t 0) u ω} :=
    fun ω ↦ by ext u; simp [isYuleLeafAt_def]
  simp_rw [heq, ← encard_lt_top_iff, lt_top_iff_ne_top, ← yuleLeafEncard_def]
  rw [ae_iff]; simpa using yuleMeasure_yuleLeafEncard_eq_top D hlam (le_max_right t 0)

/-- Almost surely under `yuleMeasure D lam` (`0 ≤ lam`), only finitely many nodes are born on or
before `max t 0`. -/
theorem ae_finite_yuleBirthTime_le (D : ℕ) [NeZero D] {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    ∀ᵐ ω ∂(yuleMeasure D lam),
      {u : List Bool | yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0)}.Finite := by
  let c := max t 0; have hc : 0 ≤ c := le_max_right t 0
  have hbad : ∀ᵐ ω ∂(yuleMeasure D lam), ∀ u : List Bool, ¬ ∀ m : ℕ,
      yuleBirthTime (u ++ List.replicate m false) ω ≤ ENNReal.ofReal c := by
    rw [ae_all_iff]; intro u; rw [ae_iff]; simp only [not_not]
    exact yuleMeasure_forall_birthTime_replicate_le_eq_zero D hlam hc u
  filter_upwards [ae_finite_isYuleLeafAt D hlam c, hbad] with ω hfin_leaf hno_ray
  classical
  let L := hfin_leaf.toFinset; let M := L.sup List.length + 1
  have hbound : {u : List Bool | yuleBirthTime u ω ≤ ENNReal.ofReal c} ⊆
      {u : List Bool | u.length < M} := by
    intro w hw; simp only [Set.mem_ofPred_eq] at hw ⊢
    by_contra! hge; refine hno_ray w fun m ↦ ?_
    induction m with
    | zero => simpa using hw
    | succ m ih =>
      let z := w ++ List.replicate m false
      have hz_len : M ≤ z.length := by simp [z]; omega
      have hz_not_leaf : ¬ isYuleLeafAt c z ω := fun hleaf ↦ by
        have hmemL : z ∈ L := hfin_leaf.mem_toFinset.mpr hleaf
        have hleL : z.length ≤ L.sup List.length := Finset.le_sup (f := List.length) hmemL
        dsimp only [M] at hz_len; omega
      rw [isYuleLeafAt_def, max_eq_left hc, not_and, not_lt] at hz_not_leaf
      have hsp : yuleBirthTime (z ++ [false]) ω ≤ ENNReal.ofReal c := by
        rw [yuleBirthTime_append_singleton]; exact hz_not_leaf ih
      rwa [show z ++ [false] = w ++ List.replicate (m + 1) false by
        simp [z, List.replicate_succ', List.append_assoc]] at hsp
  refine Set.Finite.subset ?_ hbound
  have hfin_len : ∀ n : ℕ, {u : List Bool | u.length = n}.Finite := fun n ↦ by
    induction n with
    | zero =>
      rw [show {u : List Bool | u.length = 0} = {[]} by ext u; cases u <;> simp]
      exact finite_singleton []
    | succ n ih =>
      refine ((ih.image (false :: ·)).union (ih.image (true :: ·))).subset ?_
      rintro (_ | ⟨b, u⟩) h; · simp at h
      cases b <;> simp_all
  rw [show {u : List Bool | u.length < M} = ⋃ n ∈ Finset.range M, {u | u.length = n} by ext; simp]
  exact (Finset.finite_toSet _).biUnion fun n _ ↦ hfin_len n

/-- `yuleLeafCount D t` is almost surely positive (`= 0` has measure `0`) for `0 ≤ lam`, `0 ≤ t`. -/
theorem yuleMeasure_yuleLeafCount_eq_zero (D : ℕ) [NeZero D] {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    yuleMeasure D lam {ω | yuleLeafCount D t ω = 0} = 0 := by
  have hsub : {ω : YuleSampleSpace D | yuleLeafCount D t ω = 0} ⊆
      {ω | yuleLeafEncard D t ω = 0} ∪ {ω | yuleLeafEncard D t ω = ⊤} := by
    intro ω h0; simp only [Set.mem_ofPred_eq, yuleLeafCount_eq_toNat_encard] at h0
    cases h : yuleLeafEncard D t ω with
    | top => exact Or.inr h
    | coe n => rw [h, ENat.toNat_natCast] at h0; subst h0; exact Or.inl h
  exact measure_mono_null hsub (measure_union_null
    (yuleMeasure_yuleLeafEncard_eq_zero D hlam ht)
    (yuleMeasure_yuleLeafEncard_eq_top D hlam ht))

/-- **Proposition 2.2**: for `0 ≤ lam`, `0 ≤ t`, and `1 ≤ k`,
$\mathbb{P}(\mathcal{N}_\lambda(t) = k) = e^{-\lambda t} (1 - e^{-\lambda t})^{k - 1}$. -/
theorem yuleMeasure_real_yuleLeafCount_eq (D : ℕ) [NeZero D] {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) {k : ℕ} (hk : 1 ≤ k) :
    (yuleMeasure D lam).real {ω | yuleLeafCount D t ω = k} =
      Real.exp (-lam * t) * (1 - Real.exp (-lam * t)) ^ (k - 1) := by
  have heq : {ω : YuleSampleSpace D | yuleLeafCount D t ω = k} =
      {ω | yuleLeafEncard D t ω = (k : ℕ∞)} := by
    ext ω; simp only [Set.mem_ofPred_eq, yuleLeafCount_eq_toNat_encard]
    cases h : yuleLeafEncard D t ω with
    | top => simp [show 0 ≠ k by omega]
    | coe n => simp
  rw [measureReal_def, heq, yuleMeasure_yuleLeafEncard_eq_nat D hlam hk ht,
    ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _)
      (pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) _))]

private lemma lintegral_yuleLeafCount_eq (D : ℕ) [NeZero D] {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    ∫⁻ ω, (yuleLeafCount D t ω : ℝ≥0∞) ∂(yuleMeasure D lam) =
      ENNReal.ofReal (Real.exp (lam * t)) := by
  have hdecomp : ∀ ω : YuleSampleSpace D, (yuleLeafCount D t ω : ℝ≥0∞) =
      ∑' k : ℕ, (yuleLeafCount D t ⁻¹' {k}).indicator (fun _ ↦ (k : ℝ≥0∞)) ω := fun ω ↦ by
    rw [tsum_eq_single (yuleLeafCount D t ω)]
    · simp
    · intro k hk; exact indicator_of_notMem (fun h : yuleLeafCount D t ω = k ↦ hk h.symm) _
  simp_rw [hdecomp]
  rw [lintegral_tsum (fun k ↦ (measurable_const.indicator
    ((measurable_yuleLeafCount D t) (measurableSet_singleton k))).aemeasurable)]
  have hterm : ∀ k : ℕ,
      ∫⁻ ω, (yuleLeafCount D t ⁻¹' {k}).indicator (fun _ ↦ (k : ℝ≥0∞)) ω ∂(yuleMeasure D lam) =
        (k : ℝ≥0∞) * yuleMeasure D lam {ω' | yuleLeafCount D t ω' = k} := fun k ↦ by
    rw [lintegral_indicator ((measurable_yuleLeafCount D t) (measurableSet_singleton k)),
      setLIntegral_const]; rfl
  simp_rw [hterm]
  have hshift : (∑' k : ℕ, (k : ℝ≥0∞) * yuleMeasure D lam {ω' | yuleLeafCount D t ω' = k}) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * yuleMeasure D lam {ω' | yuleLeafCount D t ω' = n + 1} := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]; simp
  rw [hshift]
  let p := Real.exp (-lam * t)
  have hp_pos : 0 < p := Real.exp_pos _
  have hq_nn : 0 ≤ 1 - p := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hq_lt : 1 - p < 1 := by linarith
  have hq_norm : ‖1 - p‖ < 1 := by rwa [Real.norm_of_nonneg hq_nn]
  have hprob : ∀ n : ℕ,
      ((n + 1 : ℕ) : ℝ≥0∞) * yuleMeasure D lam {ω' | yuleLeafCount D t ω' = n + 1} =
      ENNReal.ofReal (((n : ℝ) + 1) * (p * (1 - p) ^ n)) := fun n ↦ by
    have heq : {ω' : YuleSampleSpace D | yuleLeafCount D t ω' = n + 1} =
        {ω' | yuleLeafEncard D t ω' = ((n + 1 : ℕ) : ℕ∞)} := by
      ext ω; simp only [Set.mem_ofPred_eq, yuleLeafCount_eq_toNat_encard]
      cases h : yuleLeafEncard D t ω with
      | top => exact iff_of_false (by simp) (ENat.top_ne_natCast (n + 1))
      | coe m => rw [ENat.toNat_natCast]; exact Nat.cast_inj.symm
    rw [heq, yuleMeasure_yuleLeafEncard_eq_nat D hlam (Nat.succ_pos n) ht,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; simp [p]
  simp_rw [hprob]
  have hs1 : Summable (fun n : ℕ ↦ (n : ℝ) * (1 - p) ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hq_norm).summable
  have hs2 : Summable (fun n : ℕ ↦ (1 - p) ^ n) := summable_geometric_of_lt_one hq_nn hq_lt
  have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) * (p * (1 - p) ^ n)) =
      fun n : ℕ ↦ p * ((n : ℝ) * (1 - p) ^ n + (1 - p) ^ n) := by ext n; ring
  have hsum_all : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * (p * (1 - p) ^ n)) := by
    rw [heq]; exact (hs1.add hs2).mul_left p
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (by positivity) (mul_nonneg hp_pos.le (pow_nonneg hq_nn n))) hsum_all]
  congr 1; rw [heq]
  rw [tsum_mul_left, hs1.tsum_add hs2, tsum_coe_mul_geometric_of_norm_lt_one hq_norm,
    tsum_geometric_of_lt_one hq_nn hq_lt, show 1 - (1 - p) = p by ring,
    show p * ((1 - p) / p ^ 2 + p⁻¹) = p⁻¹ by field_simp [hp_pos.ne']; ring]
  dsimp [p]; rw [← Real.exp_neg]; congr 1; ring

/-- Integrability of `(yuleLeafCount D t ω : ℝ)` under `yuleMeasure D lam` (`0 ≤ lam`, `0 ≤ t`). -/
theorem integrable_yuleLeafCount (D : ℕ) [NeZero D] {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    Integrable (fun ω ↦ (yuleLeafCount D t ω : ℝ)) (yuleMeasure D lam) := by
  refine ⟨(measurable_from_top.comp (measurable_yuleLeafCount D t)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [show ∀ ω : YuleSampleSpace D, ‖(yuleLeafCount D t ω : ℝ)‖ₑ =
    (yuleLeafCount D t ω : ℝ≥0∞) from fun _ ↦ by simp]
  rw [lintegral_yuleLeafCount_eq D hlam ht]; exact ENNReal.ofReal_lt_top

/-- **Proposition 2.2**: for `0 ≤ lam` and `0 ≤ t`,
$\mathbb{E}[\mathcal{N}_\lambda(t)] = e^{\lambda t}$. -/
theorem integral_yuleLeafCount (D : ℕ) [NeZero D] {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    ∫ ω, (yuleLeafCount D t ω : ℝ) ∂(yuleMeasure D lam) = Real.exp (lam * t) := by
  have h := ofReal_integral_eq_lintegral_ofReal (integrable_yuleLeafCount D hlam ht)
    (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
  simp_rw [ENNReal.ofReal_natCast] at h
  rw [lintegral_yuleLeafCount_eq D hlam ht] at h
  have := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] at this

end ActiveLeaves

/-! ### 2. Space-time scaling law (Lemma 4.1) and hyperspace counterexample -/

section Scaling

/-- Sample-space scaling dividing every waiting time `(ω u).1` by `ENNReal.ofReal s` while keeping
unit directions `(ω u).2` unchanged. -/
def scaleYuleSample {D : ℕ} (s : ℝ) (ω : YuleSampleSpace D) : YuleSampleSpace D :=
  fun u ↦ ((ω u).1 / ENNReal.ofReal s, (ω u).2)

theorem scaleYuleSample_def {D : ℕ} (s : ℝ) (ω : YuleSampleSpace D) :
    scaleYuleSample s ω = fun u ↦ ((ω u).1 / ENNReal.ofReal s, (ω u).2) := rfl

@[simp, grind =] theorem scaleYuleSample_fst {D : ℕ} (s : ℝ) (ω : YuleSampleSpace D)
    (u : List Bool) : (scaleYuleSample s ω u).1 = (ω u).1 / ENNReal.ofReal s := rfl

@[simp, grind =] theorem scaleYuleSample_snd {D : ℕ} (s : ℝ) (ω : YuleSampleSpace D)
    (u : List Bool) : (scaleYuleSample s ω u).2 = (ω u).2 := rfl

@[fun_prop] theorem measurable_scaleYuleSample {D : ℕ} (s : ℝ) :
    Measurable (scaleYuleSample (D := D) s) :=
  measurable_pi_iff.mpr fun u ↦
    ((measurable_fst.comp (measurable_pi_apply u)).div measurable_const).prodMk
      (measurable_snd.comp (measurable_pi_apply u))

/-- Sample scaling `scaleYuleSample s` (`0 < s`, `0 ≤ lam`) pushes `yuleMeasure D lam` forward to
`yuleMeasure D (lam * s)`. -/
theorem measurePreserving_scaleYuleSample (D : ℕ) [NeZero D] {lam s : ℝ}
    (hlam : 0 ≤ lam) (hs : 0 < s) :
    MeasurePreserving (scaleYuleSample s) (yuleMeasure D lam) (yuleMeasure D (lam * s)) where
  measurable := measurable_scaleYuleSample s
  map_eq := by
    have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp (NeZero.pos D)
    have : Nontrivial (EuclideanSpace ℝ (Fin D)) := inferInstance
    have hd : Measurable (· / ENNReal.ofReal s : ℝ≥0∞ → ℝ≥0∞) := by fun_prop
    rw [yuleMeasure_def, yuleMeasure_def,
      show scaleYuleSample (D := D) s = fun ω u ↦ Prod.map (· / ENNReal.ofReal s) id (ω u) from rfl,
      Measure.infinitePi_map_pi _ (fun _ ↦ hd.prodMap measurable_id)]
    congr with u
    rw [← Measure.map_prod_map _ _ hd measurable_id, Measure.map_id,
      expWaitingMeasure_map_div_ofReal hlam hs]

/-- Scalar dilation on `NonemptyCompacts (EuclideanSpace ℝ (Fin D))` sending `K` to
`(c • ·) '' K`. -/
def scaleNonemptyCompacts {D : ℕ} (c : ℝ)
    (K : NonemptyCompacts (EuclideanSpace ℝ (Fin D))) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin D)) :=
  K.map (c • ·) (continuous_const_smul c)

theorem scaleNonemptyCompacts_def {D : ℕ} (c : ℝ)
    (K : NonemptyCompacts (EuclideanSpace ℝ (Fin D))) :
    scaleNonemptyCompacts c K = K.map (c • ·) (continuous_const_smul c) := rfl

@[simp, grind =] theorem coe_scaleNonemptyCompacts {D : ℕ} (c : ℝ)
    (K : NonemptyCompacts (EuclideanSpace ℝ (Fin D))) :
    (scaleNonemptyCompacts c K : Set (EuclideanSpace ℝ (Fin D))) = (c • ·) '' (K : Set _) :=
  NonemptyCompacts.coe_map _ K

@[simp, grind =] theorem scaleNonemptyCompacts_one {D : ℕ}
    (K : NonemptyCompacts (EuclideanSpace ℝ (Fin D))) :
    scaleNonemptyCompacts 1 K = K :=
  NonemptyCompacts.ext (by simp)

@[fun_prop] theorem continuous_scaleNonemptyCompacts {D : ℕ} (c : ℝ) :
    Continuous (scaleNonemptyCompacts (D := D) c) :=
  (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))).uniformContinuous.nonemptyCompacts_map
    |>.continuous

@[fun_prop] theorem measurable_scaleNonemptyCompacts {D : ℕ} (c : ℝ) :
    Measurable (scaleNonemptyCompacts (D := D) c) :=
  (continuous_scaleNonemptyCompacts c).measurable

private lemma list_sum_div_ennreal (l : List ℝ≥0∞) (c : ℝ≥0∞) :
    (l.map (· / c)).sum = l.sum / c := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ENNReal.add_div, ih]

private lemma smul_list_sum {E : Type*} [AddCommMonoid E] [DistribSMul ℝ E] (c : ℝ) (l : List E) :
    c • l.sum = (l.map (c • ·)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [smul_add, ih]

@[simp, grind =] theorem yuleBirthTime_scaleYuleSample {D : ℕ} (s : ℝ) (u : List Bool)
    (ω : YuleSampleSpace D) :
    yuleBirthTime u (scaleYuleSample s ω) = yuleBirthTime u ω / ENNReal.ofReal s := by
  rw [yuleBirthTime_def, yuleBirthTime_def, ← list_sum_div_ennreal, List.map_map]; rfl

@[simp, grind =] theorem yuleSplitTime_scaleYuleSample {D : ℕ} (s : ℝ) (u : List Bool)
    (ω : YuleSampleSpace D) :
    yuleSplitTime u (scaleYuleSample s ω) = yuleSplitTime u ω / ENNReal.ofReal s := by
  rw [yuleSplitTime_def, yuleSplitTime_def, yuleBirthTime_scaleYuleSample, scaleYuleSample_fst,
    ENNReal.add_div]

theorem yuleBirthPos_scaleYuleSample {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) {s : ℝ} (hs : 0 < s)
    (u : List Bool) (ω : YuleSampleSpace D) :
    yuleBirthPos (s⁻¹ • x) u (scaleYuleSample s ω) = s⁻¹ • yuleBirthPos x u ω := by
  rw [yuleBirthPos_def, yuleBirthPos_def, smul_add, smul_list_sum, List.map_map]; congr 2
  refine List.map_congr_left fun w _ ↦ ?_
  simp only [Function.comp_apply, scaleYuleSample_fst, scaleYuleSample_snd, ENNReal.toReal_div,
    ENNReal.toReal_ofReal hs.le, div_eq_inv_mul, mul_smul]

theorem yuleSegLen_scaleYuleSample {D : ℕ} (t : ℝ) {s : ℝ} (hs : 0 < s) (u : List Bool)
    (ω : YuleSampleSpace D) :
    yuleSegLen (t / s) u (scaleYuleSample s ω) = s⁻¹ * yuleSegLen t u ω := by
  by_cases ht : t ≤ 0
  · rw [yuleSegLen_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hs.le), yuleSegLen_of_nonpos ht,
      mul_zero]
  · push Not at ht
    have hts : 0 < t / s := div_pos ht hs
    let c := ENNReal.ofReal s
    have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
    rw [yuleSegLen_of_pos hts, yuleSegLen_of_pos ht, ENNReal.ofReal_div_of_pos hs,
      yuleSplitTime_scaleYuleSample, yuleBirthTime_scaleYuleSample]
    have hmin_div : min (ENNReal.ofReal t / c) (yuleSplitTime u ω / c) =
        min (ENNReal.ofReal t) (yuleSplitTime u ω) / c := by
      rcases le_total (ENNReal.ofReal t) (yuleSplitTime u ω) with h | h
      · rw [min_eq_left h, min_eq_left (ENNReal.div_le_div_right h c)]
      · rw [min_eq_right h, min_eq_right (ENNReal.div_le_div_right h c)]
    rw [hmin_div, ← ENNReal.sub_div (fun _ _ ↦ hc0), ENNReal.toReal_div,
      ENNReal.toReal_ofReal hs.le, div_eq_inv_mul]

private lemma yuleBirthTime_scaleYuleSample_le_iff {D : ℕ} (t : ℝ) {s : ℝ} (hs : 0 < s)
    (u : List Bool) (ω : YuleSampleSpace D) :
    yuleBirthTime u (scaleYuleSample s ω) ≤ ENNReal.ofReal (max (t / s) 0) ↔
      yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0) := by
  have hmax : max (t / s) 0 = max t 0 / s := by
    by_cases ht : t ≤ 0
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg ht hs.le), max_eq_right ht, zero_div]
    · push Not at ht; rw [max_eq_left (div_pos ht hs).le, max_eq_left ht.le]
  let c := ENNReal.ofReal s
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [yuleBirthTime_scaleYuleSample, hmax, ENNReal.ofReal_div_of_pos hs,
    ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop), ENNReal.div_mul_cancel hc0 hctop]

/-- Pointwise node-segment scaling under `scaleYuleSample s` (`0 < s`). -/
theorem yuleNodeSeg_scaleYuleSample {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ) {s : ℝ}
    (hs : 0 < s) (u : List Bool) (ω : YuleSampleSpace D) :
    yuleNodeSeg (s⁻¹ • x) (t / s) u (scaleYuleSample s ω) =
      (s⁻¹ • ·) '' yuleNodeSeg x t u ω := by
  rw [yuleNodeSeg_def, yuleNodeSeg_def]
  by_cases hb : yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0)
  · rw [ite_eq_left ((yuleBirthTime_scaleYuleSample_le_iff t hs u ω).mpr hb), ite_eq_left hb,
      yuleBirthPos_scaleYuleSample x hs u ω, yuleSegLen_scaleYuleSample t hs u ω,
      scaleYuleSample_snd]
    ext y; simp only [mem_image, mem_Icc]; constructor
    · rintro ⟨r, ⟨hr0, hrL⟩, rfl⟩
      refine ⟨_, ⟨⟨s * r, ⟨mul_nonneg hs.le hr0, ?_⟩, rfl⟩, ?_⟩⟩
      · calc s * r ≤ s * (s⁻¹ * yuleSegLen t u ω) := mul_le_mul_of_nonneg_left hrL hs.le
          _ = yuleSegLen t u ω := mul_inv_cancel_left₀ hs.ne' _
      · rw [smul_add, smul_smul, inv_mul_cancel_left₀ hs.ne']
    · rintro ⟨_, ⟨⟨r, ⟨hr0, hrL⟩, rfl⟩, rfl⟩⟩
      refine ⟨s⁻¹ * r, ⟨mul_nonneg (inv_nonneg.mpr hs.le) hr0,
        mul_le_mul_of_nonneg_left hrL (inv_nonneg.mpr hs.le)⟩, ?_⟩
      rw [smul_add, smul_smul]
  · rw [ite_eq_right (mt (yuleBirthTime_scaleYuleSample_le_iff t hs u ω).mp hb),
      ite_eq_right hb, image_empty]

/-- Pointwise geometric scaling of `yuleTreeSet` (`0 < s`). -/
theorem yuleTreeSet_scaleYuleSample {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ) {s : ℝ}
    (hs : 0 < s) (ω : YuleSampleSpace D) :
    yuleTreeSet (s⁻¹ • x) (t / s) (scaleYuleSample s ω) = s⁻¹ • yuleTreeSet x t ω := by
  rw [yuleTreeSet_def, yuleTreeSet_def, ← image_smul, image_union, image_singleton, image_iUnion]
  congr 1; exact iUnion_congr fun u ↦ yuleNodeSeg_scaleYuleSample x t hs u ω

/-- Pointwise hyperspace scaling of `yuleTreeCompact` (`0 < s`). -/
theorem yuleTreeCompact_scaleYuleSample {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ) {s : ℝ}
    (hs : 0 < s) (ω : YuleSampleSpace D) :
    yuleTreeCompact (s⁻¹ • x) (t / s) (scaleYuleSample s ω) =
      scaleNonemptyCompacts s⁻¹ (yuleTreeCompact x t ω) := by
  refine NonemptyCompacts.ext ?_
  rw [coe_yuleTreeCompact, coe_scaleNonemptyCompacts, coe_yuleTreeCompact,
    yuleTreeSet_scaleYuleSample x t hs ω, ← image_smul]
  exact ((Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne')).image_closure
    (yuleTreeSet x t ω)).symm

/-- **Lemma 4.1**: for `0 ≤ lam` and `0 < s`,
$\mathcal{T}_\lambda(t) / s \stackrel{d}{=} \mathcal{T}_{\lambda s}(t / s)$ as random elements of
`TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin D))`. -/
theorem yuleMeasure_map_scaleNonemptyCompacts_yuleTreeCompact (D : ℕ) [NeZero D] {lam s : ℝ}
    (hlam : 0 ≤ lam) (hs : 0 < s) (t : ℝ) :
    (yuleMeasure D lam).map (fun ω ↦ scaleNonemptyCompacts s⁻¹ (yuleTreeCompact 0 t ω)) =
      (yuleMeasure D (lam * s)).map (yuleTreeCompact 0 (t / s)) := by
  have hpt : (fun ω : YuleSampleSpace D ↦ scaleNonemptyCompacts s⁻¹ (yuleTreeCompact 0 t ω)) =
      yuleTreeCompact 0 (t / s) ∘ scaleYuleSample s := by
    ext ω : 1
    simpa using (yuleTreeCompact_scaleYuleSample (0 : EuclideanSpace ℝ (Fin D)) t hs ω).symm
  rw [hpt, ← Measure.map_map (measurable_yuleTreeCompact _ _) (measurable_scaleYuleSample s),
    (measurePreserving_scaleYuleSample D hlam hs).map_eq]

/-- **Lemma 4.1 (repaired three-way scaling)**: for `0 < lam` and `0 < t`,
$\mathcal{T}_\lambda(t) / t \stackrel{d}{=} \mathcal{T}_{\lambda t}(1) \stackrel{d}{=}
\mathcal{T}_1(\lambda t) / (\lambda t)$, while
$\mathcal{T}_1(\lambda t) / \lambda \stackrel{d}{=} \mathcal{T}_\lambda(t)$. -/
theorem yuleTreeCompact_three_way_scaling (D : ℕ) [NeZero D] {lam t : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) :
    (yuleMeasure D lam).map (fun ω ↦ scaleNonemptyCompacts t⁻¹ (yuleTreeCompact 0 t ω)) =
        (yuleMeasure D (lam * t)).map (yuleTreeCompact 0 1) ∧
      (yuleMeasure D (lam * t)).map (yuleTreeCompact 0 1) =
        (yuleMeasure D 1).map
          (fun ω ↦ scaleNonemptyCompacts (lam * t)⁻¹ (yuleTreeCompact 0 (lam * t) ω)) ∧
      (yuleMeasure D 1).map
          (fun ω ↦ scaleNonemptyCompacts lam⁻¹ (yuleTreeCompact 0 (lam * t) ω)) =
        (yuleMeasure D lam).map (yuleTreeCompact 0 t) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [div_self ht.ne'] using
      yuleMeasure_map_scaleNonemptyCompacts_yuleTreeCompact D hlam.le ht t
  · have hlt := mul_pos hlam ht
    simpa [one_mul, div_self hlt.ne'] using
      (yuleMeasure_map_scaleNonemptyCompacts_yuleTreeCompact D zero_le_one hlt (lam * t)).symm
  · simpa [one_mul, mul_div_cancel_left₀ t hlam.ne'] using
      yuleMeasure_map_scaleNonemptyCompacts_yuleTreeCompact D zero_le_one hlam (lam * t)

/-- Concrete counterexample to the literal $\mathcal{T}_1(\lambda t) / \lambda$ term in the second
sentence of Lemma 4.1 at $\lambda = 1$, $t = 2$: the law of $\mathcal{T}_1(2) / 1$ differs from the
law of $\mathcal{T}_2(1)$ on `NonemptyCompacts (EuclideanSpace ℝ (Fin D))`. -/
theorem yuleMeasure_map_scale_inv_one_two_ne (D : ℕ) [NeZero D] :
    (yuleMeasure D 1).map
        (fun ω ↦ scaleNonemptyCompacts (1 : ℝ)⁻¹ (yuleTreeCompact 0 (1 * 2) ω)) ≠
      (yuleMeasure D (1 * 2)).map (yuleTreeCompact 0 1) := by
  intro heq
  let U : Set (NonemptyCompacts (EuclideanSpace ℝ (Fin D))) :=
    closedBall ({0} : NonemptyCompacts (EuclideanSpace ℝ (Fin D))) 1
  have hmeas_lhs : Measurable
      (fun ω : YuleSampleSpace D ↦
        scaleNonemptyCompacts (1 : ℝ)⁻¹ (yuleTreeCompact 0 (1 * 2) ω)) :=
    (measurable_scaleNonemptyCompacts _).comp (measurable_yuleTreeCompact _ _)
  have heval := congrArg (fun ν : Measure _ ↦ ν Uᶜ) heq
  rw [Measure.map_apply hmeas_lhs measurableSet_closedBall.compl,
    Measure.map_apply (measurable_yuleTreeCompact _ _) measurableSet_closedBall.compl] at heval
  have hrhs_zero : yuleTreeCompact (D := D) 0 1 ⁻¹' Uᶜ = ∅ := by
    ext ω; simp only [mem_preimage, mem_compl_iff, U, mem_closedBall, not_le,
      mem_empty_iff_false, iff_false, not_lt, TopologicalSpace.NonemptyCompacts.dist_eq]
    refine hausdorffDist_le_of_infDist zero_le_one ?_ ?_
    · intro a ha
      have hsub : (yuleTreeCompact (0 : EuclideanSpace ℝ (Fin D)) 1 ω :
          Set (EuclideanSpace ℝ (Fin D))) ⊆ closedBall 0 1 := by
        simpa using closure_minimal (yuleTreeSet_subset_closedBall 0 1 ω) isClosed_closedBall
      simpa using mem_closedBall.mp (hsub ha)
    · intro b hb
      rw [SetLike.mem_coe, NonemptyCompacts.mem_singleton] at hb; subst hb
      have h0 : (0 : EuclideanSpace ℝ (Fin D)) ∈
          (yuleTreeCompact (0 : EuclideanSpace ℝ (Fin D)) 1 ω :
            Set (EuclideanSpace ℝ (Fin D))) :=
        subset_closure (mem_yuleTreeSet_self 0 1 ω)
      exact (infDist_le_dist_of_mem h0).trans (by simp)
  rw [hrhs_zero, measure_empty] at heval
  have hsub_wait : (fun ω : YuleSampleSpace D ↦ (ω []).1) ⁻¹' Ioi (ENNReal.ofReal 2) ⊆
      (fun ω : YuleSampleSpace D ↦
        scaleNonemptyCompacts (1 : ℝ)⁻¹ (yuleTreeCompact 0 (1 * 2) ω)) ⁻¹' Uᶜ := by
    intro ω hwait
    simp only [mem_preimage, mem_Ioi] at hwait
    simp only [mem_preimage, mem_compl_iff, U, mem_closedBall, inv_one, one_mul,
      scaleNonemptyCompacts_one, TopologicalSpace.NonemptyCompacts.dist_eq, not_le]
    let z : EuclideanSpace ℝ (Fin D) := (2 : ℝ) • ((ω []).2 : EuclideanSpace ℝ (Fin D))
    let K2 : NonemptyCompacts (EuclideanSpace ℝ (Fin D)) :=
      yuleTreeCompact (0 : EuclideanSpace ℝ (Fin D)) 2 ω
    let Z0 : NonemptyCompacts (EuclideanSpace ℝ (Fin D)) := {0}
    have hz_mem : z ∈ (K2 : Set (EuclideanSpace ℝ (Fin D))) := by
      refine subset_closure ?_
      rw [yuleTreeSet_of_lt_root_wait 0 (by norm_num : (0 : ℝ) ≤ 2) hwait]
      exact ⟨2, ⟨by norm_num, le_rfl⟩, by simp [z]⟩
    have hz_dist : infDist z (Z0 : Set (EuclideanSpace ℝ (Fin D))) = 2 := by
      have hcoe : (Z0 : Set (EuclideanSpace ℝ (Fin D))) = {0} := by ext y; simp [Z0]
      rw [hcoe, infDist_singleton, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
        norm_eq_of_mem_sphere (ω []).2, mul_one]
    have hfin_edist : hausdorffEDist (K2 : Set (EuclideanSpace ℝ (Fin D)))
        (Z0 : Set (EuclideanSpace ℝ (Fin D))) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K2.nonempty Z0.nonempty
        K2.isCompact.isBounded Z0.isCompact.isBounded
    have hle := infDist_le_hausdorffDist_of_mem hz_mem hfin_edist
    linarith
  have hpos : 0 < yuleMeasure D 1
      ((fun ω : YuleSampleSpace D ↦ (ω []).1) ⁻¹' Ioi (ENNReal.ofReal 2)) := by
    rw [(measurePreserving_fst_eval_yuleMeasure D 1 []).measure_preimage
      measurableSet_Ioi.nullMeasurableSet,
      expWaitingMeasure_Ioi_ofReal zero_le_one (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  exact absurd (hpos.trans_le ((measure_mono hsub_wait).trans_eq heval)) (lt_irrefl 0)

end Scaling

end Papers.arxiv_2312_05182
