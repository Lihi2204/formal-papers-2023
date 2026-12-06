module

/- Source paper attribution (adapted work):
M. N. M. van Lieshout, "Optimal decision rules for marked point process models",
arXiv:2309.03752 (v1, 2023-09-07), https://arxiv.org/abs/2309.03752.
Copyright © 2023 M. N. M. van Lieshout.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Sec. 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2309_03752.BorelMDP
public import Papers.arxiv_2309_03752.HardCoreBirth
public import Papers.arxiv_2309_03752.HardCorePatterns

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure

/-!
# Hard-Core Birth-Death-Growth Kernel and Optimal Stationary Policy Existence

Formalizes the transition dynamics and `(D)`-regime dynamic programming foundation of Section 3.1
of van Lieshout (`arXiv:2309.03752v1`, lines 526–576): the hard-core
birth-death-growth Markov kernel `hardCoreBDGKernel` on `HardCorePattern W K`, its Campbell–Mecke
expectation formula, uniform `(D)`-regime boundedness, and existence of an optimal deterministic
stationary policy.

## Main declarations

* `Papers.arxiv_2309_03752.hardCoreBDGKernel`,
  `Papers.arxiv_2309_03752.isMarkovKernel_hardCoreBDGKernel`,
  `Papers.arxiv_2309_03752.integral_sum_hardCoreBDGKernel`.
* `Papers.arxiv_2309_03752.hardCoreEnnrealOptValue_bdd`,
  `Papers.arxiv_2309_03752.hardCoreOptValue_eq_iSup_markovPolicy`,
  `Papers.arxiv_2309_03752.hardCoreOptValue_eq_bellmanOp`,
  `Papers.arxiv_2309_03752.tendsto_hardCoreDpIter_optValue`,
  `Papers.arxiv_2309_03752.hardCorePolicyValue_stationaryPolicy_eq_optValue_iff`,
  `Papers.arxiv_2309_03752.exists_optimal_stationaryPolicy_hardCore`.

## Source correspondence

* `mdp-arxiv.tex` (`arXiv:2309.03752v1`), Section 3.1
  (lines 526–576): `hardCoreBDGKernel`, `isMarkovKernel_hardCoreBDGKernel`,
  `integral_sum_hardCoreBDGKernel`, `hardCoreEnnrealOptValue_bdd`,
  `hardCoreOptValue_eq_iSup_markovPolicy`, `hardCoreOptValue_eq_bellmanOp`,
  `tendsto_hardCoreDpIter_optValue`, `hardCorePolicyValue_stationaryPolicy_eq_optValue_iff`,
  `exists_optimal_stationaryPolicy_hardCore`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_03752

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

private lemma integrable_of_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    Integrable f μ := (integrable_const B).mono' hf.aestronglyMeasurable (Eventually.of_forall hB)
private lemma integrable_of_mem_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, f x ∈ Icc (0 : ℝ) B) : Integrable f μ :=
  integrable_of_norm_le hf fun x ↦ by rw [Real.norm_of_nonneg (hB x).1]; exact (hB x).2
private lemma prob_integral_mem_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, f x ∈ Icc (0 : ℝ) B) : (∫ x, f x ∂μ) ∈ Icc (0 : ℝ) B :=
  ⟨integral_nonneg fun x ↦ (hB x).1, (integral_mono (integrable_of_mem_Icc hf hB)
    (integrable_const B) fun x ↦ (hB x).2).trans_eq (by simp)⟩
private def hardCoreBernSurv (pd : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - pd) • Measure.dirac true + ENNReal.ofReal pd • Measure.dirac false
private lemma isProbabilityMeasure_hardCoreBernSurv {pd : ℝ} (hpd : pd ∈ Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (hardCoreBernSurv pd) := by
  refine ⟨?_⟩; simp only [hardCoreBernSurv, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hpd.2.le) hpd.1.le, sub_add_cancel, ENNReal.ofReal_one]
private lemma integral_hardCoreBernSurv_ite {pd : ℝ} (hpd : pd ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    (∫ b : Bool, (if b = true then c else 0) ∂hardCoreBernSurv pd) = (1 - pd) * c := by
  have h1 : IsFiniteMeasure (ENNReal.ofReal (1 - pd) • Measure.dirac true) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have h2 : IsFiniteMeasure (ENNReal.ofReal pd • Measure.dirac false) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  let f : Bool → ℝ := fun b ↦ if b = true then c else 0
  change (∫ b, f b ∂(ENNReal.ofReal (1 - pd) • Measure.dirac true +
    ENNReal.ofReal pd • Measure.dirac false)) = (1 - pd) * c
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_measure,
    integral_smul_measure, integral_dirac f true, integral_dirac f false]
  simp [f, ENNReal.toReal_ofReal (sub_nonneg.mpr hpd.2.le)]
/-- Induced self-map on `Mark K` from a growth function `g` mapping `[0, K]` into `[0, K]`. -/
def hardCoreGrowMark {K : ℝ} {g : ℝ → ℝ}
    (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K)) (m : Mark K) : Mark K := ⟨g m.1, hg_maps m.2⟩
/-- Continuity of `hardCoreGrowMark hg_maps` when `g` is continuous on `[0, K]`. -/
theorem continuous_hardCoreGrowMark {K : ℝ} {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 K))
    (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K)) : Continuous (hardCoreGrowMark hg_maps) :=
  Continuous.subtype_mk (hg_cont.comp_continuous continuous_subtype_val Subtype.prop) _
/-- Coercion of the `k`-fold iterate of `hardCoreGrowMark hg_maps` to `ℝ`. -/
theorem iterate_hardCoreGrowMark_coe {K : ℝ} {g : ℝ → ℝ}
    (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K)) (k : ℕ) (l : Mark K) :
    (((hardCoreGrowMark hg_maps)^[k] l : Mark K) : ℝ) = g^[k] (l : ℝ) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply, iterate_succ_apply]; exact ih (hardCoreGrowMark hg_maps l)
private def hardCoreGrowPt {K : ℝ} {g : ℝ → ℝ} (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K))
    (p : Plane × Mark K) : Plane × Mark K := (p.1, hardCoreGrowMark hg_maps p.2)
private lemma measurable_hardCoreGrowPt {K : ℝ} {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 K))
    (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K)) : Measurable (hardCoreGrowPt hg_maps) :=
  measurable_id.prodMap (continuous_hardCoreGrowMark hg_cont hg_maps).measurable
private def insertMaskedCfg {S : Type*} [MetricSpace S] (m : ℕ)
    (keep : Fin m → Bool) (u : Fin m → S) (acc : PointConfig S) : PointConfig S :=
  ⟨{p | ∃ i : Fin m, keep i = true ∧ u i = p} ∪ acc.pts, (IsLocallyFiniteSet.of_finite
    ((finite_range u).subset (by rintro _ ⟨i, _, hi⟩; exact ⟨i, hi⟩))).union acc.isLocallyFinite⟩
private lemma measurable_insertMaskedCfg {α S : Type*} [MeasurableSpace α] [MetricSpace S]
    [ProperSpace S] [MeasurableSpace S] [BorelSpace S] :
    ∀ (m : ℕ) {keep : Fin m → α → Bool} {u : Fin m → α → S} {acc : α → PointConfig S},
      (∀ i, Measurable (keep i)) → (∀ i, Measurable (u i)) → Measurable acc →
      Measurable fun x ↦ insertMaskedCfg m (fun i ↦ keep i x) (fun i ↦ u i x) (acc x)
  | 0, keep, u, acc, _, _, hacc => by
    have heq : (fun x ↦ insertMaskedCfg 0 (fun i ↦ keep i x) (fun i ↦ u i x) (acc x)) = acc := by
      ext x p; simp [insertMaskedCfg]
    rw [heq]; exact hacc
  | m + 1, keep, u, acc, hkeep, hu, hacc => by
    have ih := measurable_insertMaskedCfg m (keep := fun i ↦ keep i.succ) (u := fun i ↦ u i.succ)
      (acc := acc) (fun i ↦ hkeep i.succ) (fun i ↦ hu i.succ) hacc
    have heq : (fun x ↦ insertMaskedCfg (m + 1) (fun i ↦ keep i x) (fun i ↦ u i x) (acc x)) =
        fun x ↦ if keep 0 x = true then
          (insertMaskedCfg m (fun i ↦ keep i.succ x) (fun i ↦ u i.succ x) (acc x)).insertPt (u 0 x)
        else insertMaskedCfg m (fun i ↦ keep i.succ x) (fun i ↦ u i.succ x) (acc x) := by
      ext x p; cases hk0 : keep 0 x
      · simp [insertMaskedCfg, hk0, Fin.exists_fin_succ]
      · simp only [insertMaskedCfg, hk0, ↓reduceIte, PointConfig.pts_insertPt, mem_union,
          mem_insert_iff, mem_ofPred_eq, Fin.exists_fin_succ, true_and]
        exact ⟨by rintro ((rfl | h) | h); exacts [Or.inl rfl, Or.inr (Or.inl h), Or.inr (Or.inr h)],
          by rintro (rfl | h | h); exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr h), Or.inr h]⟩
    exact heq ▸ Measurable.ite (measurableSet_eq_fun (hkeep 0) (measurable_const (a := true)))
      (measurable_insertPt_pair.comp ((hu 0).prodMk ih)) ih
private abbrev HardCoreNoise (K : ℝ) : Type := (ℕ → Bool) × PointConfig Plane × (ℕ → Mark K)
section KernelHelpers
variable {W : Set Plane} (hW : IsCompact W) {K : ℝ}
private def patTuple (hK : 0 < K) (a : HardCorePattern W K) : Fin a.card → Plane × Mark K :=
  (a.toSimple hK.le).toSortedTuple hK.le a.card
private lemma patTuple_props (hK : 0 < K) (a : HardCorePattern W K) :
    Injective (patTuple hK a) ∧ range (patTuple hK a) = a.cfg.pts ∧
      Finset.univ.map ⟨patTuple hK a, (SimpleMarkedPattern.isSortedTuple_toSortedTuple hW hK.le
        (HardCorePattern.card_toSimple hK.le a)).injective⟩ = a.toFinset hW := by
  have hrng : range (patTuple hK a) = a.cfg.pts := by
    simpa [patTuple] using SimpleMarkedPattern.range_toSortedTuple hW hK.le
      (HardCorePattern.card_toSimple hK.le a)
  refine ⟨(SimpleMarkedPattern.isSortedTuple_toSortedTuple hW hK.le
    (HardCorePattern.card_toSimple hK.le a)).injective, hrng, ?_⟩
  ext p; rw [Finset.mem_map, HardCorePattern.mem_toFinset, ← hrng, mem_range]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩⟩
private def hardCoreEmbedZero (hK : 0 < K) (ω : PointConfig Plane) : SimpleMarkedPattern W K where
  cfg := ⟨(fun w : Plane ↦ (w, (⟨0, le_rfl, hK.le⟩ : Mark K))) '' (hardCoreClean W K ω).pts,
    IsLocallyFiniteSet.of_finite
      (((isHardCoreGroundSet_hardCoreClean W K ω).finite_pts hW.isBounded).image _)⟩
  isSimpleMarked := ⟨by
      rintro _ ⟨w, hw, rfl⟩; exact ⟨(isHardCoreGroundSet_hardCoreClean W K ω).1 hw, trivial⟩,
    by rintro _ ⟨w₁, _, rfl⟩ _ ⟨w₂, _, rfl⟩ heq
       exact congrArg (fun w : Plane ↦ (w, (⟨0, le_rfl, hK.le⟩ : Mark K))) heq⟩
private lemma measurable_hardCoreEmbedZero (hK : 0 < K) : Measurable (hardCoreEmbedZero hW hK) := by
  rw [SimpleMarkedPattern.measurable_to_iff, measurable_pointConfig_iff]; intro Λ _ hΛm
  let emb : Plane → Plane × Mark K := fun w ↦ (w, ⟨0, le_rfl, hK.le⟩)
  have hemb_inj : Injective emb := fun _ _ h ↦ congrArg Prod.fst h
  have heq : (fun ω : PointConfig Plane ↦ (((hardCoreEmbedZero hW hK ω).cfg.pts ∩ Λ).ncard)) =
      fun ω ↦ ((hardCoreClean W K ω).pts ∩ (emb ⁻¹' Λ)).ncard := by
    ext ω
    have hset : (emb '' (hardCoreClean W K ω).pts) ∩ Λ =
        emb '' ((hardCoreClean W K ω).pts ∩ (emb ⁻¹' Λ)) := by
      ext p; simp only [mem_inter_iff, mem_image, mem_preimage]
      exact ⟨by rintro ⟨⟨w, hw, rfl⟩, hpΛ⟩; exact ⟨w, ⟨hw, hpΛ⟩, rfl⟩,
        by rintro ⟨w, ⟨hw, hwΛ⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, hwΛ⟩⟩
    change ((emb '' (hardCoreClean W K ω).pts) ∩ Λ).ncard = _
    rw [hset, Set.ncard_image_of_injective _ hemb_inj]
  exact heq ▸ (measurable_ncard_inter_pointConfig
    (hΛm.preimage (measurable_id.prodMk measurable_const))).comp (measurable_hardCoreClean hW K)
private def cleanBirthCard (hK : 0 < K) (ω : PointConfig Plane) : ℕ :=
  (hardCoreEmbedZero hW hK ω).card
private def cleanBirthPt (hK : 0 < K) (k : ℕ) (ω : PointConfig Plane) (j : Fin k) : Plane :=
  ((hardCoreEmbedZero hW hK ω).toSortedTuple hK.le k j).1
private abbrev cleanPt (hK : 0 < K) (ω : PointConfig Plane) :
    Fin (cleanBirthCard hW hK ω) → Plane := cleanBirthPt hW hK (cleanBirthCard hW hK ω) ω
private lemma cleanBirthPt_props (hK : 0 < K) (ω : PointConfig Plane) :
    Injective (cleanPt hW hK ω) ∧ range (cleanPt hW hK ω) = (hardCoreClean W K ω).pts := by
  let z := hardCoreEmbedZero hW hK ω; let u_z := z.toSortedTuple hK.le z.card
  have hu_range : range u_z = z.cfg.pts := SimpleMarkedPattern.range_toSortedTuple hW hK.le rfl
  have hu_inj : Injective u_z :=
    (SimpleMarkedPattern.isSortedTuple_toSortedTuple hW hK.le (x := z) rfl).injective
  refine ⟨fun j₁ j₂ heq ↦ hu_inj (z.isSimpleMarked.2 (hu_range ▸ ⟨j₁, rfl⟩)
    (hu_range ▸ ⟨j₂, rfl⟩) heq), ?_⟩
  ext w; rw [mem_range]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hw ↦ ?_⟩
  · rcases (hu_range ▸ ⟨j, rfl⟩ : u_z j ∈ z.cfg.pts) with ⟨w', hw', hw'_eq⟩
    exact ((congrArg Prod.fst hw'_eq).trans hj) ▸ hw'
  · have hmem : (w, (⟨0, le_rfl, hK.le⟩ : Mark K)) ∈ z.cfg.pts := ⟨w, hw, rfl⟩
    obtain ⟨j, hj⟩ := hu_range.symm ▸ hmem; exact ⟨j, congrArg Prod.fst hj⟩
private lemma cleanBirthCard_le (hK : 0 < K) :
    ∃ N : ℕ, ∀ ω : PointConfig Plane, cleanBirthCard hW hK ω ≤ N := by
  obtain ⟨N, hN⟩ := exists_card_le_hardCorePattern hW hK
  refine ⟨N, fun ω ↦ hN ⟨(hardCoreEmbedZero hW hK ω).cfg,
    ⟨(hardCoreEmbedZero hW hK ω).isSimpleMarked.1, ?_⟩⟩⟩
  rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hne
  exact (isHardCoreGroundSet_hardCoreClean W K ω).2 hw₁ hw₂ fun h ↦ hne (by simp [h])
private lemma measurableSet_mem_unionBall_pair (hK : 0 < K) :
    MeasurableSet {q : HardCorePattern W K × Plane | q.2 ∈ unionBall hW K q.1} := by
  classical
  have hstep (m : ℕ) : Measurable fun q : HardCorePattern W K × Plane ↦
      if ∃ i : Fin m, dist q.2 (((q.1.toSimple hK.le).toSortedTuple hK.le m i).1) ≤ K
      then true else false := by
    have hu : {q : HardCorePattern W K × Plane |
        ∃ i : Fin m, dist q.2 (((q.1.toSimple hK.le).toSortedTuple hK.le m i).1) ≤ K} =
        ⋃ i : Fin m, {q | dist q.2 (((q.1.toSimple hK.le).toSortedTuple hK.le m i).1) ≤ K} := by
      ext q; simp
    refine Measurable.ite (hu ▸ MeasurableSet.iUnion fun i ↦ measurableSet_le ?_ measurable_const)
      measurable_const measurable_const
    exact (continuous_fst.dist continuous_snd).measurable.comp (measurable_snd.prodMk
      (measurable_fst.comp ((measurable_pi_apply i).comp
        ((SimpleMarkedPattern.measurable_toSortedTuple hK.le m).comp
          ((HardCorePattern.measurable_toSimple hK.le).comp measurable_fst)))))
  have hm := measurable_of_countable_fibers
    (HardCorePattern.measurable_card.comp measurable_fst) hstep
  convert hm (measurableSet_singleton true) using 1; ext ⟨a, w⟩
  have hrng : range ((a.toSimple hK.le).toSortedTuple hK.le a.card) = a.cfg.pts :=
    (patTuple_props hW hK a).2.1
  simp only [comp_apply, mem_ofPred_eq, mem_unionBall_iff hW, mem_preimage,
    mem_singleton_iff, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not, ← hrng,
    mem_range, exists_exists_eq_and]
private def hardCoreSurvPts (hK : 0 < K) {g : ℝ → ℝ} (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K))
    (a : HardCorePattern W K) (S : ℕ → Bool) : Set (Plane × Mark K) :=
  {p | ∃ i : Fin a.card, S i.1 = true ∧ hardCoreGrowPt hg_maps (patTuple hK a i) = p}
private def hardCoreBirthPts (hK : 0 < K) (a : HardCorePattern W K) (ω : PointConfig Plane)
    (M : ℕ → Mark K) : Set (Plane × Mark K) :=
  {p | ∃ j : Fin (cleanBirthCard hW hK ω), cleanPt hW hK ω j ∉ unionBall hW K a ∧
      (cleanPt hW hK ω j, M j.1) = p}
private lemma isHardCoreMarkedSet_surv_union_birth (hK : 0 < K) {g : ℝ → ℝ}
    (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K)) (a : HardCorePattern W K) (ξ : HardCoreNoise K) :
    IsHardCoreMarkedSet W K
        (hardCoreSurvPts hK hg_maps a ξ.1 ∪ hardCoreBirthPts hW hK a ξ.2.1 ξ.2.2) ∧
      Disjoint (hardCoreSurvPts hK hg_maps a ξ.1) (hardCoreBirthPts hW hK a ξ.2.1 ξ.2.2) := by
  have hu_a_mem (i : Fin a.card) : patTuple hK a i ∈ a.cfg.pts :=
    (patTuple_props hW hK a).2.1 ▸ ⟨i, rfl⟩
  obtain ⟨hv_inj, hv_range⟩ := cleanBirthPt_props hW hK ξ.2.1
  have hv_mem (j : Fin (cleanBirthCard hW hK ξ.2.1)) :
      cleanPt hW hK ξ.2.1 j ∈ (hardCoreClean W K ξ.2.1).pts :=
    hv_range ▸ ⟨j, rfl⟩
  have hclean := isHardCoreGroundSet_hardCoreClean W K ξ.2.1
  have hcross : ∀ p₁ ∈ hardCoreSurvPts hK hg_maps a ξ.1,
      ∀ p₂ ∈ hardCoreBirthPts hW hK a ξ.2.1 ξ.2.2, K < dist p₁.1 p₂.1 := by
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, hj_not, rfl⟩
    change K < dist (patTuple hK a i).1 _; rw [dist_comm]
    exact not_le.mp fun hle ↦ hj_not ((mem_unionBall_iff hW).mpr ⟨_, hu_a_mem i, hle⟩)
  refine ⟨⟨?_, ?_⟩, Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
    have hgt := hcross p hp₁ p hp₂; rw [dist_self] at hgt; linarith⟩
  · rintro p (⟨i, _, rfl⟩ | ⟨j, _, rfl⟩)
    exacts [⟨(a.isHardCoreMarked.1 (hu_a_mem i)).1, trivial⟩, ⟨hclean.1 (hv_mem j), trivial⟩]
  · rintro p₁ (hp₁ | hp₁) p₂ (hp₂ | hp₂) hne
    · rcases hp₁ with ⟨i₁, _, hp₁_eq⟩; rcases hp₂ with ⟨i₂, _, hp₂_eq⟩; subst hp₁_eq hp₂_eq
      change K < dist (patTuple hK a i₁).1 (patTuple hK a i₂).1
      exact a.isHardCoreMarked.2 (hu_a_mem i₁) (hu_a_mem i₂)
        fun h ↦ hne (congrArg (hardCoreGrowPt hg_maps) h)
    · exact hcross p₁ hp₁ p₂ hp₂
    · rw [dist_comm]; exact hcross p₂ hp₂ p₁ hp₁
    · rcases hp₁ with ⟨j₁, _, hp₁_eq⟩; rcases hp₂ with ⟨j₂, _, hp₂_eq⟩; subst hp₁_eq hp₂_eq
      exact hclean.2 (hv_mem j₁) (hv_mem j₂) (hv_inj.ne fun h ↦ hne (by subst h; rfl))
private def hardCoreNextPattern (hK : 0 < K) {g : ℝ → ℝ} (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K))
    (q : HardCorePattern W K × HardCoreNoise K) : HardCorePattern W K where
  cfg := ⟨hardCoreSurvPts hK hg_maps q.1 q.2.1 ∪ hardCoreBirthPts hW hK q.1 q.2.2.1 q.2.2.2,
    IsLocallyFiniteSet.of_finite <| ((finite_range (fun i : Fin q.1.card ↦
          hardCoreGrowPt hg_maps (patTuple hK q.1 i))).subset
        (by rintro _ ⟨i, _, hi⟩; exact ⟨i, hi⟩)).union
        ((finite_range (fun j : Fin (cleanBirthCard hW hK q.2.2.1) ↦
          (cleanPt hW hK q.2.2.1 j, q.2.2.2 j.1))).subset (by rintro _ ⟨j, _, hj⟩; exact ⟨j, hj⟩))⟩
  isHardCoreMarked := (isHardCoreMarkedSet_surv_union_birth hW hK hg_maps q.1 q.2).1
private lemma measurable_cleanBirthPt (hK : 0 < K) (k : ℕ) (j : Fin k) :
    Measurable fun ω : PointConfig Plane ↦ cleanBirthPt hW hK k ω j :=
  measurable_fst.comp ((measurable_pi_apply j).comp
    ((SimpleMarkedPattern.measurable_toSortedTuple hK.le k).comp
      (measurable_hardCoreEmbedZero hW hK)))
private lemma measurable_hardCoreNextPattern (hK : 0 < K) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 K)) (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K)) :
    Measurable (hardCoreNextPattern hW hK hg_maps) := by
  classical
  rw [HardCorePattern.measurable_to_iff]
  let F (m k : ℕ) (q : HardCorePattern W K × HardCoreNoise K) : PointConfig (Plane × Mark K) :=
    insertMaskedCfg m (fun i ↦ q.2.1 i.1)
      (fun i ↦ hardCoreGrowPt hg_maps ((q.1.toSimple hK.le).toSortedTuple hK.le m i))
      (insertMaskedCfg k
        (fun j ↦ if cleanBirthPt hW hK k q.2.2.1 j ∈ unionBall hW K q.1 then false else true)
        (fun j ↦ (cleanBirthPt hW hK k q.2.2.1 j, q.2.2.2 j.1)) PointConfig.empty)
  have hF_meas (m k : ℕ) : Measurable (F m k) := by
    refine measurable_insertMaskedCfg m
      (fun i ↦ (measurable_pi_apply i.1).comp (measurable_fst.comp measurable_snd))
      (fun i ↦ (measurable_hardCoreGrowPt hg_cont hg_maps).comp ((measurable_pi_apply i).comp
        ((SimpleMarkedPattern.measurable_toSortedTuple hK.le m).comp
          ((HardCorePattern.measurable_toSimple hK.le).comp measurable_fst)))) ?_
    refine measurable_insertMaskedCfg k (fun j ↦ ?_) (fun j ↦ ?_) measurable_const
    · exact Measurable.ite ((measurable_fst.prodMk ((measurable_cleanBirthPt hW hK k j).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))
        (measurableSet_mem_unionBall_pair hW hK)) measurable_const measurable_const
    · exact ((measurable_cleanBirthPt hW hK k j).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
        ((measurable_pi_apply j.1).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hall := measurable_of_countable_fibers
    (HardCorePattern.measurable_card.comp measurable_fst) fun m ↦ measurable_of_countable_fibers
        (SimpleMarkedPattern.measurable_card.comp ((measurable_hardCoreEmbedZero hW hK).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))) fun k ↦ hF_meas m k
  have heq : (fun q : HardCorePattern W K × HardCoreNoise K ↦
      (hardCoreNextPattern hW hK hg_maps q).cfg) =
      fun q ↦ F q.1.card (cleanBirthCard hW hK q.2.2.1) q := by
    ext ⟨a, ξ⟩ p; simp [hardCoreNextPattern, F, insertMaskedCfg, hardCoreSurvPts, hardCoreBirthPts,
      cleanPt, cleanBirthCard, patTuple]
  exact heq ▸ hall
private lemma measurable_sum_hardCorePattern (hK : 0 < K) {φ : Plane × Mark K → ℝ}
    (hφ : Measurable φ) : Measurable fun x' : HardCorePattern W K ↦ ∑ p ∈ x'.toFinset hW, φ p := by
  have hstep (m : ℕ) : Measurable fun x' : HardCorePattern W K ↦
      ∑ i : Fin m, φ ((x'.toSimple hK.le).toSortedTuple hK.le m i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hφ.comp ((measurable_pi_apply i).comp
      ((SimpleMarkedPattern.measurable_toSortedTuple hK.le m).comp
        (HardCorePattern.measurable_toSimple hK.le)))
  convert measurable_of_countable_fibers HardCorePattern.measurable_card hstep using 1
  ext x'; rw [← (patTuple_props hW hK x').2.2, Finset.sum_map]; rfl
/-- Uniform norm bound on pattern sums over `x' : HardCorePattern W K` of cardinality `≤ N`. -/
theorem norm_sum_hardCorePattern_le {φ : Plane × Mark K → ℝ} {C : ℝ}
    (hφ_bdd : ∀ p, p.1 ∈ W → ‖φ p‖ ≤ C) {N : ℕ} {x' : HardCorePattern W K} (hx' : x'.card ≤ N) :
    ‖∑ p ∈ x'.toFinset hW, φ p‖ ≤ (N : ℝ) * max C 0 := by
  calc ‖∑ p ∈ x'.toFinset hW, φ p‖ ≤ ∑ p ∈ x'.toFinset hW, ‖φ p‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ x'.toFinset hW, max C 0 := Finset.sum_le_sum fun p hp ↦
        (hφ_bdd p ((x'.isHardCoreMarked.1 ((HardCorePattern.mem_toFinset hW x').mp hp)).1)).trans
          (le_max_left C 0)
    _ = (x'.card : ℝ) * max C 0 := by
        rw [Finset.sum_const, HardCorePattern.card_toFinset, nsmul_eq_mul]
    _ ≤ (N : ℝ) * max C 0 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx') (le_max_right C 0)

/-- Bochner integrability of finite configuration sums against any finite measure on
`HardCorePattern W K` when `φ` is measurable and bounded on `W × [0, K]`. -/
theorem integrable_sum_hardCorePattern (hK : 0 < K) {φ : Plane × Mark K → ℝ}
    (hφ_meas : Measurable φ) {C : ℝ} (hφ_bdd : ∀ p, p.1 ∈ W → ‖φ p‖ ≤ C)
    (μ : Measure (HardCorePattern W K)) [IsFiniteMeasure μ] :
    Integrable (fun x' : HardCorePattern W K ↦ ∑ p ∈ x'.toFinset hW, φ p) μ :=
  let ⟨_, hN⟩ := exists_card_le_hardCorePattern hW hK
  integrable_of_norm_le (measurable_sum_hardCorePattern hW hK hφ_meas)
    fun x' ↦ norm_sum_hardCorePattern_le hW hφ_bdd (hN x')
private lemma sum_hardCoreNextPattern_eq (hK : 0 < K) {g : ℝ → ℝ}
    (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K))
    (φ : Plane × Mark K → ℝ) (a : HardCorePattern W K) (ξ : HardCoreNoise K) :
    (∑ p ∈ (hardCoreNextPattern hW hK hg_maps (a, ξ)).toFinset hW, φ p) = (∑ i : Fin a.card,
        if ξ.1 i.1 = true then φ (hardCoreGrowPt hg_maps (patTuple hK a i)) else 0) +
      (∑ j : Fin (cleanBirthCard hW hK ξ.2.1),
        (unionBall hW K a)ᶜ.indicator (fun w ↦ φ (w, ξ.2.2 j.1)) (cleanPt hW hK ξ.2.1 j)) := by
  classical
  let hs_fin : (hardCoreSurvPts hK hg_maps a ξ.1).Finite := (finite_range
    (fun i : Fin a.card ↦ hardCoreGrowPt hg_maps (patTuple hK a i))).subset
    (by rintro _ ⟨i, _, hi⟩; exact ⟨i, hi⟩)
  let hb_fin : (hardCoreBirthPts hW hK a ξ.2.1 ξ.2.2).Finite := (finite_range
    (fun j : Fin (cleanBirthCard hW hK ξ.2.1) ↦ (cleanPt hW hK ξ.2.1 j, ξ.2.2 j.1))).subset
    (by rintro _ ⟨j, _, hj⟩; exact ⟨j, hj⟩)
  have htoFin : (hardCoreNextPattern hW hK hg_maps (a, ξ)).toFinset hW =
      hs_fin.toFinset ∪ hb_fin.toFinset := by
    ext p; simp only [HardCorePattern.mem_toFinset, Finset.mem_union, Set.Finite.mem_toFinset]; rfl
  have hdisj_fin : Disjoint hs_fin.toFinset hb_fin.toFinset := by
    rw [← Finset.disjoint_coe, hs_fin.coe_toFinset, hb_fin.coe_toFinset]
    exact (isHardCoreMarkedSet_surv_union_birth hW hK hg_maps a ξ).2
  rw [htoFin, Finset.sum_union hdisj_fin]; congr 1
  · obtain ⟨hu_a_inj, hu_a_range, _⟩ := patTuple_props hW hK a
    have hg_inj : Injective
        (fun i : Fin a.card ↦ hardCoreGrowPt hg_maps (patTuple hK a i)) := fun i₁ i₂ heq ↦
      hu_a_inj ((a.isHardCoreMarked.isSimpleMarkedSet hK.le).2
        (hu_a_range ▸ ⟨i₁, rfl⟩) (hu_a_range ▸ ⟨i₂, rfl⟩) (Prod.ext_iff.mp heq).1)
    have hs_eq : hs_fin.toFinset = (Finset.univ.filter fun i : Fin a.card ↦ ξ.1 i.1 = true).map
        ⟨fun i ↦ hardCoreGrowPt hg_maps (patTuple hK a i), hg_inj⟩ := by
      ext p; simp [hardCoreSurvPts]
    rw [hs_eq, Finset.sum_map, Finset.sum_filter]; rfl
  · obtain ⟨hv_inj, _⟩ := cleanBirthPt_props hW hK ξ.2.1
    have hb_inj : Injective (fun j : Fin (cleanBirthCard hW hK ξ.2.1) ↦
        (cleanPt hW hK ξ.2.1 j, ξ.2.2 j.1)) :=
      fun _ _ heq ↦ hv_inj (Prod.ext_iff.mp heq).1
    have hb_eq : hb_fin.toFinset = (Finset.univ.filter fun j : Fin (cleanBirthCard hW hK ξ.2.1) ↦
          cleanPt hW hK ξ.2.1 j ∉ unionBall hW K a).map ⟨fun j ↦ (cleanPt hW hK ξ.2.1 j, ξ.2.2 j.1),
            hb_inj⟩ := by ext p; simp [hardCoreBirthPts]
    rw [hb_eq, Finset.sum_map, Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : cleanPt hW hK ξ.2.1 j ∈ unionBall hW K a <;>
      simp [hj]
end KernelHelpers
private def hardCoreNoiseMeasure {K : ℝ} {pd : ℝ} (hpd : pd ∈ Ioo (0 : ℝ) 1)
    (P_hc : Measure (PointConfig Plane)) (ν : Measure (Mark K)) : Measure (HardCoreNoise K) :=
  let _ : IsProbabilityMeasure (hardCoreBernSurv pd) := isProbabilityMeasure_hardCoreBernSurv hpd
  (Measure.infinitePi fun _ : ℕ ↦ hardCoreBernSurv pd).prod
    (P_hc.prod (Measure.infinitePi fun _ : ℕ ↦ ν))
private lemma isProbabilityMeasure_hardCoreNoiseMeasure {W : Set Plane} {K : ℝ}
    {pd : ℝ} (hpd : pd ∈ Ioo (0 : ℝ) 1) {β : ℝ}
    (P_hc : Measure (PointConfig Plane)) (hP : IsHardCoreBirthLaw W K β P_hc)
    (ν : Measure (Mark K)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (hardCoreNoiseMeasure hpd P_hc ν) := by
  let _ : IsProbabilityMeasure (hardCoreBernSurv pd) := isProbabilityMeasure_hardCoreBernSurv hpd
  let _ : IsProbabilityMeasure P_hc := hP.isProb
  dsimp only [hardCoreNoiseMeasure]; infer_instance
section KernelAPI
variable {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
  {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 K))
  (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K))
  {pd : ℝ} (hpd : pd ∈ Ioo (0 : ℝ) 1) {β : ℝ}

/-- Hard-core birth-death-growth Markov transition kernel on `HardCorePattern W K`. -/
def hardCoreBDGKernel (P_hc : Measure (PointConfig Plane)) (hP : IsHardCoreBirthLaw W K β P_hc)
    (ν : Measure (Mark K)) [IsProbabilityMeasure ν] :
    Kernel (HardCorePattern W K × HardCorePattern W K) (HardCorePattern W K) where
  toFun xa :=
    (hardCoreNoiseMeasure hpd P_hc ν).map (fun ξ ↦ hardCoreNextPattern hW hK hg_maps (xa.2, ξ))
  measurable' := by
    let _ : IsProbabilityMeasure (hardCoreNoiseMeasure hpd P_hc ν) :=
      isProbabilityMeasure_hardCoreNoiseMeasure hpd P_hc hP ν
    let Ψ : (HardCorePattern W K × HardCorePattern W K) × HardCoreNoise K → HardCorePattern W K :=
      fun p ↦ hardCoreNextPattern hW hK hg_maps (p.1.2, p.2)
    have hΨ : Measurable Ψ := (measurable_hardCoreNextPattern hW hK hg_cont hg_maps).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    let κ₀ := (Kernel.id ×ₖ Kernel.const (HardCorePattern W K × HardCorePattern W K)
      (hardCoreNoiseMeasure hpd P_hc ν)).map Ψ
    convert κ₀.measurable using 1; ext xa
    rw [Kernel.map_apply _ hΨ, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hΨ measurable_prodMk_left]; rfl
private lemma hardCoreBDGKernel_apply (P_hc : Measure (PointConfig Plane))
    (hP : IsHardCoreBirthLaw W K β P_hc) (ν : Measure (Mark K)) [IsProbabilityMeasure ν]
    (xa : HardCorePattern W K × HardCorePattern W K) :
    hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν xa = (hardCoreNoiseMeasure hpd P_hc ν).map
        (fun ξ ↦ hardCoreNextPattern hW hK hg_maps (xa.2, ξ)) := rfl

/-- `hardCoreBDGKernel` depends on `(x, a)` solely through the retained pattern `a`. -/
theorem hardCoreBDGKernel_eq_of_snd_eq (P_hc : Measure (PointConfig Plane))
    (hP : IsHardCoreBirthLaw W K β P_hc) (ν : Measure (Mark K)) [IsProbabilityMeasure ν]
    (x₁ x₂ a : HardCorePattern W K) :
    hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν (x₁, a) =
      hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν (x₂, a) := by
  exact (hardCoreBDGKernel_apply hW hK hg_cont hg_maps hpd P_hc hP ν (x₁, a)).trans
    (hardCoreBDGKernel_apply hW hK hg_cont hg_maps hpd P_hc hP ν (x₂, a)).symm

/-- `hardCoreBDGKernel` is a Markov kernel. -/
instance isMarkovKernel_hardCoreBDGKernel (P_hc : Measure (PointConfig Plane))
    (hP : IsHardCoreBirthLaw W K β P_hc) (ν : Measure (Mark K)) [IsProbabilityMeasure ν] :
    IsMarkovKernel (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν) := by
  let _ : IsProbabilityMeasure (hardCoreNoiseMeasure hpd P_hc ν) :=
    isProbabilityMeasure_hardCoreNoiseMeasure hpd P_hc hP ν
  refine ⟨fun xa ↦ ?_⟩; rw [hardCoreBDGKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_hardCoreNextPattern hW hK hg_cont hg_maps).comp
      (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance

/-- **Campbell–Mecke Bochner expectation formula** for `hardCoreBDGKernel`. -/
theorem integral_sum_hardCoreBDGKernel (hβ : 0 ≤ β)
    (P_hc : Measure (PointConfig Plane)) (hP : IsHardCoreBirthLaw W K β P_hc)
    (ν : Measure (Mark K)) [IsProbabilityMeasure ν]
    {φ : Plane × Mark K → ℝ} (hφ_meas : Measurable φ) {C : ℝ}
    (hφ_bdd : ∀ p, p.1 ∈ W → ‖φ p‖ ≤ C) (x a : HardCorePattern W K) :
    ∫ x', (∑ p ∈ x'.toFinset hW, φ p)
        ∂hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν (x, a) =
      (1 - pd) * (∑ p ∈ a.toFinset hW, φ (p.1, ⟨g p.2.1, hg_maps p.2.2⟩)) +
        β * ∫ w in W, (unionBall hW K a)ᶜ.indicator (fun w ↦ ∫ l : Mark K, φ (w, l) ∂ν) w
          ∂volume := by
  let _ : IsProbabilityMeasure (hardCoreBernSurv pd) := isProbabilityMeasure_hardCoreBernSurv hpd
  let _ : IsProbabilityMeasure P_hc := hP.isProb
  let μS := Measure.infinitePi fun _ : ℕ ↦ hardCoreBernSurv pd
  let μM := Measure.infinitePi fun _ : ℕ ↦ ν
  have hstep_meas :
      Measurable (fun ξ : HardCoreNoise K ↦ hardCoreNextPattern hW hK hg_maps (a, ξ)) :=
    (measurable_hardCoreNextPattern hW hK hg_cont hg_maps).comp
      (measurable_const.prodMk measurable_id)
  rw [hardCoreBDGKernel_apply, integral_map hstep_meas.aemeasurable
    (measurable_sum_hardCorePattern hW hK hφ_meas).aestronglyMeasurable]
  simp_rw [sum_hardCoreNextPattern_eq hW hK hg_maps φ a]
  let fSurv : (ℕ → Bool) → ℝ := fun S ↦ ∑ i : Fin a.card,
    if S i.1 = true then φ (hardCoreGrowPt hg_maps (patTuple hK a i)) else 0
  let fBirth : PointConfig Plane × (ℕ → Mark K) → ℝ := fun q ↦ ∑ j : Fin (cleanBirthCard hW hK q.1),
      (unionBall hW K a)ᶜ.indicator (fun w ↦ φ (w, q.2 j.1)) (cleanPt hW hK q.1 j)
  have hfSurv_term_int (i : Fin a.card) : Integrable (fun S : ℕ → Bool ↦
        if S i.1 = true then φ (hardCoreGrowPt hg_maps (patTuple hK a i)) else 0) μS :=
    integrable_of_norm_le (Measurable.ite
      (measurableSet_eq_fun (measurable_pi_apply i.1) (measurable_const (a := true)))
      measurable_const measurable_const)
      (B := |φ (hardCoreGrowPt hg_maps (patTuple hK a i))|) (fun S ↦ by split_ifs <;> simp)
  have hfSurv_int : Integrable fSurv μS :=
    integrable_finsetSum Finset.univ fun i _ ↦ hfSurv_term_int i
  have hfBirth_meas : Measurable fBirth := by
    have hk (k : ℕ) : Measurable fun q : PointConfig Plane × (ℕ → Mark K) ↦
        ∑ j : Fin k, (unionBall hW K a)ᶜ.indicator (fun w ↦ φ (w, q.2 j.1))
          (cleanBirthPt hW hK k q.1 j) := by
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      let hwFn : PointConfig Plane × (ℕ → Mark K) → Plane := fun q ↦ cleanBirthPt hW hK k q.1 j
      have hw : Measurable hwFn := (measurable_cleanBirthPt hW hK k j).comp measurable_fst
      have hterm_eq : (fun q : PointConfig Plane × (ℕ → Mark K) ↦
          (unionBall hW K a)ᶜ.indicator (fun w ↦ φ (w, q.2 j.1)) (hwFn q)) =
          (hwFn ⁻¹' (unionBall hW K a)ᶜ).indicator (fun q ↦ φ (hwFn q, q.2 j.1)) := by
        ext q; by_cases hmem : hwFn q ∈ unionBall hW K a <;> simp [hmem]
      exact hterm_eq ▸
        (hφ_meas.comp (hw.prodMk ((measurable_pi_apply j.1).comp measurable_snd))).indicator
          (hw (measurableSet_unionBall hW K a).compl)
    exact measurable_of_countable_fibers (SimpleMarkedPattern.measurable_card.comp
      ((measurable_hardCoreEmbedZero hW hK).comp measurable_fst)) hk
  obtain ⟨N, hN⟩ := cleanBirthCard_le hW hK
  have hv_memW (ω : PointConfig Plane) (j : Fin (cleanBirthCard hW hK ω)) : cleanPt hW hK ω j ∈ W :=
    (isHardCoreGroundSet_hardCoreClean W K ω).1 ((cleanBirthPt_props hW hK ω).2 ▸ ⟨j, rfl⟩)
  have hfBirth_int : Integrable fBirth (P_hc.prod μM) := by
    refine integrable_of_norm_le hfBirth_meas (B := (N : ℝ) * max C 0) fun q ↦ ?_
    calc ‖fBirth q‖ ≤ ∑ j : Fin (cleanBirthCard hW hK q.1),
            ‖(unionBall hW K a)ᶜ.indicator (fun w ↦ φ (w, q.2 j.1))
              (cleanPt hW hK q.1 j)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin (cleanBirthCard hW hK q.1), max C 0 := Finset.sum_le_sum fun j _ ↦ by
          by_cases hj : cleanPt hW hK q.1 j ∈ unionBall hW K a
          · simp [hj]
          · simp only [mem_compl_iff, hj, not_false_eq_true, indicator_of_mem]
            exact (hφ_bdd (cleanPt hW hK q.1 j, q.2 j.1) (hv_memW q.1 j)).trans (le_max_left C 0)
      _ = (cleanBirthCard hW hK q.1 : ℝ) * max C 0 := by simp [nsmul_eq_mul]
      _ ≤ (N : ℝ) * max C 0 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN q.1)) (le_max_right C 0)
  change ∫ ξ : (ℕ → Bool) × (PointConfig Plane × (ℕ → Mark K)),
      (fSurv ξ.1 + fBirth ξ.2) ∂(μS.prod (P_hc.prod μM)) = _
  have h1_int := hfSurv_int.comp_fst (P_hc.prod μM); have h2_int := hfBirth_int.comp_snd μS
  rw [integral_add h1_int h2_int]; congr 1
  · rw [integral_prod _ h1_int]; simp_rw [integral_const, probReal_univ, one_smul]; dsimp [fSurv]
    rw [integral_finsetSum Finset.univ (f := fun (i : Fin a.card) (S : ℕ → Bool) ↦
      if S i.1 = true then φ (hardCoreGrowPt hg_maps (patTuple hK a i)) else 0)
      (fun i _ ↦ hfSurv_term_int i)]
    have hterm (i : Fin a.card) : (∫ S : ℕ → Bool,
        (if S i.1 = true then φ (hardCoreGrowPt hg_maps (patTuple hK a i)) else 0) ∂μS) =
        (1 - pd) * φ (hardCoreGrowPt hg_maps (patTuple hK a i)) := by
      have hmp := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ hardCoreBernSurv pd) i.1).map_eq
      rw [← integral_hardCoreBernSurv_ite hpd, ← hmp,
        integral_map (measurable_pi_apply i.1).aemeasurable
          (measurable_of_finite _).aestronglyMeasurable]
    simp_rw [hterm, ← Finset.mul_sum, ← (patTuple_props hW hK a).2.2, Finset.sum_map]; rfl
  · rw [integral_prod _ h2_int]; simp_rw [integral_const, probReal_univ, one_smul]
    rw [integral_prod _ hfBirth_int]
    let ψ : Plane → ℝ := (unionBall hW K a)ᶜ.indicator (fun w ↦ ∫ l : Mark K, φ (w, l) ∂ν)
    have hψ_meas : Measurable ψ :=
      ((hφ_meas.stronglyMeasurable.integral_prod_right').measurable).indicator
        (measurableSet_unionBall hW K a).compl
    have hψ_bdd : ∀ w ∈ W, ‖ψ w‖ ≤ max C 0 := fun w hw ↦ by
      dsimp only [ψ]; by_cases hmem : w ∈ unionBall hW K a; · simp [hmem]
      simp only [mem_compl_iff, hmem, not_false_eq_true, indicator_of_mem]
      exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun l ↦
        (hφ_bdd (w, l) hw).trans (le_max_left C 0))).trans_eq (by simp)
    have hinner (ω : PointConfig Plane) : (∫ M : ℕ → Mark K, fBirth (ω, M) ∂μM) =
        ∑ j : Fin (cleanBirthCard hW hK ω), ψ (cleanPt hW hK ω j) := by
      dsimp only [fBirth]
      rw [integral_finsetSum Finset.univ
        (f := fun (j : Fin (cleanBirthCard hW hK ω)) (M : ℕ → Mark K) ↦
          (unionBall hW K a)ᶜ.indicator (fun w ↦ φ (w, M j.1)) (cleanPt hW hK ω j))
        (fun j _ ↦ by
          by_cases hj : cleanPt hW hK ω j ∈ unionBall hW K a
          · simp [hj]
          · simp only [mem_compl_iff, hj, not_false_eq_true, indicator_of_mem]
            exact integrable_of_norm_le
              (hφ_meas.comp (measurable_const.prodMk (measurable_pi_apply j.1))) (B := max C 0)
              fun M ↦ (hφ_bdd (cleanPt hW hK ω j, M j.1) (hv_memW ω j)).trans (le_max_left C 0))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : cleanPt hW hK ω j ∈ unionBall hW K a; · simp [ψ, hj]
      simp only [ψ, mem_compl_iff, hj, not_false_eq_true, indicator_of_mem]
      have hmp := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) j.1).map_eq
      rw [← hmp, integral_map (measurable_pi_apply j.1).aemeasurable
        (hφ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
    simp_rw [hinner]
    have hae : (fun ω : PointConfig Plane ↦ ∑ j : Fin (cleanBirthCard hW hK ω),
        ψ (cleanPt hW hK ω j)) =ᵐ[P_hc]
        fun ω ↦ ∑ w ∈ (ω.finite_inter hW.isBounded).toFinset, ψ w := by
      filter_upwards [hP.ae_hardCore] with ω hω
      obtain ⟨hv_inj, hv_range⟩ := cleanBirthPt_props hW hK ω
      have hfin_eq : Finset.univ.map ⟨cleanPt hW hK ω, hv_inj⟩ =
          (ω.finite_inter hW.isBounded).toFinset := by
        ext w; simp only [Finset.mem_map, Finset.mem_univ, Embedding.coeFn_mk, true_and,
          Set.Finite.mem_toFinset, mem_inter_iff]
        rw [← mem_range, hv_range, hardCoreClean_of_isHardCoreGroundSet hω]
        exact ⟨fun hw ↦ ⟨hw, hω.1 hw⟩, And.left⟩
      rw [← hfin_eq, Finset.sum_map]; rfl
    rw [integral_congr_ae hae]; exact integral_sum_isHardCoreBirthLaw hW hβ hP hψ_meas hψ_bdd
end KernelAPI

/-! ### 2. `(D)`-regime boundedness and optimal stationary policy existence -/
/-- Measurable greedy selector on `HardCorePattern.actions hW` for any Markov kernel. -/
theorem hardCoreMeasurableSelection {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    (trans : Kernel (HardCorePattern W K × HardCorePattern W K) (HardCorePattern W K)) (R α : ℝ) :
    ∀ u : HardCorePattern W K → ℝ≥0∞, Measurable u →
      ∃ π : StationaryPolicy (HardCorePattern.actions hW), ∀ x,
        ENNReal.ofReal (hardCoreMarkReward hW R x (π.act x)) +
            ENNReal.ofReal α * ∫⁻ x', u x' ∂trans (x, π.act x) =
          ennrealBellmanOp (HardCorePattern.actions_nonempty hW) trans
            (hardCoreMarkReward hW R) α u x := fun u hu ↦ by
  obtain ⟨π_fn, hπ_meas, hπ_mem, hπ_max⟩ := HardCorePattern.exists_measurable_argmax_actions hW
    ((ENNReal.measurable_ofReal.comp (measurable_hardCoreMarkReward hW hK.le R)).add
      (measurable_const.mul hu.lintegral_kernel))
  exact ⟨⟨π_fn, hπ_meas, hπ_mem⟩, hπ_max⟩
section HardCoreMDP
variable {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
  {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 K))
  (hg_maps : MapsTo g (Icc 0 K) (Icc 0 K))
  {pd : ℝ} (hpd : pd ∈ Ioo (0 : ℝ) 1) {β : ℝ}
  (P_hc : Measure (PointConfig Plane)) (hP : IsHardCoreBirthLaw W K β P_hc)
  (ν : Measure (Mark K)) [IsProbabilityMeasure ν]

/-- Uniform `(D)`-regime upper bound on `ennrealOptValue` for `0 ≤ R` and `α ∈ [0, 1)`. -/
theorem hardCoreEnnrealOptValue_bdd {R : ℝ} (hR : 0 ≤ R) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) :
    ∃ M : ℝ≥0, ∀ x : HardCorePattern W K,
      ennrealOptValue (feasibleActions := HardCorePattern.actions hW)
        (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν)
        (hardCoreMarkReward hW R) α x ≤ M := by
  obtain ⟨B, hB0, hB⟩ := exists_hardCoreMarkReward_le hW hR hK
  let M : ℝ≥0 := ⟨B / (1 - α), div_nonneg hB0 (sub_pos.mpr hα.2).le⟩
  refine ⟨M, fun x ↦ iSup_le fun ϕ ↦ ?_⟩; rw [ennrealPolicyValue_def]
  have hpt (ω : ℕ → HardCorePattern W K × HardCorePattern W K) :
      (∑' i : ℕ, ennrealStepReward (hardCoreMarkReward hW R) α i (ω i)) ≤ (M : ℝ≥0∞) := by
    have hle (i : ℕ) : ennrealStepReward (hardCoreMarkReward hW R) α i (ω i) ≤
        ENNReal.ofReal (α ^ i * B) := by
      rw [ennrealStepReward_def]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hB _ _) (pow_nonneg hα.1 i))
    have hsum : HasSum (fun i : ℕ ↦ α ^ i * B) (B / (1 - α)) := by
      simpa [div_eq_inv_mul, mul_comm] using (hasSum_geometric_of_lt_one hα.1 hα.2).mul_right B
    calc (∑' i : ℕ, ennrealStepReward (hardCoreMarkReward hW R) α i (ω i))
        ≤ ∑' i : ℕ, ENNReal.ofReal (α ^ i * B) := tsum_le_tsum hle
      _ = ENNReal.ofReal (∑' i : ℕ, α ^ i * B) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (pow_nonneg hα.1 i) hB0)
            hsum.summable).symm
      _ = (M : ℝ≥0∞) := by
          rw [hsum.tsum_eq]; exact ENNReal.ofReal_coe_nnreal (p := M)
  exact (lintegral_mono hpt).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
/-- Finiteness of `ennrealOptValue` for `hardCoreBDGKernel` when `0 ≤ R` and `α ∈ [0, 1)`. -/
theorem hardCoreEnnrealOptValue_lt_top {R : ℝ} (hR : 0 ≤ R) {α : ℝ}
    (hα : α ∈ Ico (0 : ℝ) 1) (x : HardCorePattern W K) :
    ennrealOptValue (feasibleActions := HardCorePattern.actions hW)
      (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν) (hardCoreMarkReward hW R) α x < ⊤ :=
  let ⟨_, hM⟩ := hardCoreEnnrealOptValue_bdd hW hK hg_cont hg_maps hpd P_hc hP ν hR hα
  (hM x).trans_lt ENNReal.coe_lt_top

/-- **Sufficiency of deterministic Markov policies** for the hard-core MDP. -/
theorem hardCoreOptValue_eq_iSup_markovPolicy {R : ℝ} (hR : 0 ≤ R)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (x : HardCorePattern W K) :
    optValue (feasibleActions := HardCorePattern.actions hW)
        (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν) (hardCoreMarkReward hW R) α x =
      ⨆ π : MarkovPolicy (HardCorePattern.actions hW),
        policyValue (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν)
          (hardCoreMarkReward hW R) α π.toRandPolicy x :=
  optValue_eq_iSup_markovPolicy (HardCorePattern.actions_nonempty hW)
    _ (measurable_hardCoreMarkReward hW hK.le R) hα.1 (hardCoreMeasurableSelection hW hK _ R α)
    (hardCoreEnnrealOptValue_lt_top hW hK hg_cont hg_maps hpd P_hc hP ν hR hα x)

/-- **Bellman optimality equation** for the hard-core MDP in the `(D)` regime. -/
theorem hardCoreOptValue_eq_bellmanOp {R : ℝ} (hR : 0 ≤ R)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (x : HardCorePattern W K) :
    optValue (feasibleActions := HardCorePattern.actions hW)
        (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν) (hardCoreMarkReward hW R) α x =
      bellmanOp (HardCorePattern.actions_nonempty hW)
        (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν) (hardCoreMarkReward hW R) α
        (optValue (feasibleActions := HardCorePattern.actions hW)
          (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν) (hardCoreMarkReward hW R) α) x :=
  optValue_eq_bellmanOp (HardCorePattern.actions_nonempty hW)
    _ (measurable_hardCoreMarkReward hW hK.le R)
    hα.1 (hardCoreMeasurableSelection hW hK _ R α) (fun y a _ ↦ hardCoreMarkReward_nonneg hW hR y a)
    (hardCoreEnnrealOptValue_lt_top hW hK hg_cont hg_maps hpd P_hc hP ν hR hα) x

/-- **Dynamic programming value-iteration convergence** for the hard-core MDP. -/
theorem tendsto_hardCoreDpIter_optValue {R : ℝ} (hR : 0 ≤ R)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (x : HardCorePattern W K) :
    Tendsto (fun n ↦ dpIter (HardCorePattern.actions_nonempty hW)
        (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν) (hardCoreMarkReward hW R) α n x)
      atTop (𝓝 (optValue (feasibleActions := HardCorePattern.actions hW)
        (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν) (hardCoreMarkReward hW R) α x)) :=
  tendsto_dpIter_optValue (HardCorePattern.actions_nonempty hW)
    _ (measurable_hardCoreMarkReward hW hK.le R)
    hα.1 (hardCoreMeasurableSelection hW hK _ R α) (fun y a _ ↦ hardCoreMarkReward_nonneg hW hR y a)
    (hardCoreEnnrealOptValue_lt_top hW hK hg_cont hg_maps hpd P_hc hP ν hR hα) x

/-- **Stationary policy optimality criterion** for the hard-core MDP. -/
theorem hardCorePolicyValue_stationaryPolicy_eq_optValue_iff {R : ℝ} (hR : 0 ≤ R)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (π : StationaryPolicy (HardCorePattern.actions hW)) :
    (∀ x, policyValue (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν)
        (hardCoreMarkReward hW R) α π.toRandPolicy x =
      optValue (feasibleActions := HardCorePattern.actions hW)
        (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν) (hardCoreMarkReward hW R) α x) ↔
    (∀ x, policyValue (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν)
        (hardCoreMarkReward hW R) α π.toRandPolicy x =
      bellmanOp (HardCorePattern.actions_nonempty hW)
        (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν) (hardCoreMarkReward hW R) α
        (policyValue (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν)
          (hardCoreMarkReward hW R) α π.toRandPolicy) x) :=
  policyValue_stationaryPolicy_eq_optValue_iff (HardCorePattern.actions_nonempty hW)
    _ (measurable_hardCoreMarkReward hW hK.le R)
    hα.1 (hardCoreMeasurableSelection hW hK _ R α) (fun y a _ ↦ hardCoreMarkReward_nonneg hW hR y a)
    (hardCoreEnnrealOptValue_lt_top hW hK hg_cont hg_maps hpd P_hc hP ν hR hα) π

/-- **Existence of an optimal deterministic stationary policy** for the hard-core MDP. -/
theorem exists_optimal_stationaryPolicy_hardCore {R : ℝ} (hR : 0 ≤ R)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) : ∃ π : StationaryPolicy (HardCorePattern.actions hW),
      (∀ x, ennrealPolicyValue (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν)
          (hardCoreMarkReward hW R) α π.toRandPolicy x =
        ennrealOptValue (feasibleActions := HardCorePattern.actions hW)
          (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν) (hardCoreMarkReward hW R) α x) ∧
      (∀ x, policyValue (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν)
          (hardCoreMarkReward hW R) α π.toRandPolicy x =
        optValue (feasibleActions := HardCorePattern.actions hW)
          (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν) (hardCoreMarkReward hW R) α x) :=
  exists_optimal_stationaryPolicy_of_bdd (HardCorePattern.actions_nonempty hW)
    (hardCoreBDGKernel hW hK hg_cont hg_maps hpd P_hc hP ν)
    (measurable_hardCoreMarkReward hW hK.le R) hα.1 (hardCoreMeasurableSelection hW hK _ R α) hα.2
    (hardCoreEnnrealOptValue_bdd hW hK hg_cont hg_maps hpd P_hc hP ν hR hα)
end HardCoreMDP


end Papers.arxiv_2309_03752
