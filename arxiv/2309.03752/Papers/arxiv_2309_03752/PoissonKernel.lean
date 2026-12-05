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
public import Papers.arxiv_2309_03752.LogisticThreshold
public import Papers.arxiv_2309_03752.Patterns

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure

/-!
# Marked Poisson Birth-Death-Growth Transition Kernel and Reward Finiteness

Formalizes Section 2.1 of van Lieshout (`arXiv:2309.03752v1`): the marked Poisson
birth-death-growth Markov kernel
`poissonBDGKernel`, Campbell–Mecke expectation identities, trajectory cardinality bounds, and
finiteness of `α`-discounted expected rewards for all randomized history-dependent policies.

## Main declarations

* `Papers.arxiv_2309_03752.poissonBirthMeasure`,
  `Papers.arxiv_2309_03752.poissonBDGKernel`,
  `Papers.arxiv_2309_03752.isMarkovKernel_poissonBDGKernel`,
  `Papers.arxiv_2309_03752.lintegral_sum_poissonBDGKernel`,
  `Papers.arxiv_2309_03752.lintegral_card_poissonBDGKernel`,
  `Papers.arxiv_2309_03752.integral_sum_poissonBDGKernel`.
* `Papers.arxiv_2309_03752.lintegral_card_trajLaw_poissonBDGKernel_le`,
  `Papers.arxiv_2309_03752.poissonEnnrealPolicyValue_le`,
  `Papers.arxiv_2309_03752.poissonEnnrealPolicyValue_lt_top`,
  `Papers.arxiv_2309_03752.poissonPolicyValue_le`,
  `Papers.arxiv_2309_03752.poissonEnnrealOptValue_lt_top`,
  `Papers.arxiv_2309_03752.poissonOptValue_le`.

## Source correspondence

* `mdp-arxiv.tex` (`arXiv:2309.03752v1`), Section 2.1
  (`\label{S:Defs}`, lines 201–284): `poissonBirthMeasure`,
  `poissonBDGKernel`, `isMarkovKernel_poissonBDGKernel`, `lintegral_sum_poissonBDGKernel`,
  `lintegral_card_poissonBDGKernel`, `integral_sum_poissonBDGKernel`,
  `lintegral_card_trajLaw_poissonBDGKernel_le`, `poissonEnnrealPolicyValue_le`,
  `poissonEnnrealPolicyValue_lt_top`, `poissonPolicyValue_le`, `poissonEnnrealOptValue_lt_top`,
  `poissonOptValue_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_03752

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Marked Poisson birth-death-growth Markov transition kernel -/

/-- Marked Poisson birth configuration measure on `Plane × Mark K` with homogeneous spatial rate
`β` on `W` and independent mark distribution `ν`. -/
def poissonBirthMeasure (W : Set Plane) {K : ℝ} (β : ℝ) (ν : Measure (Mark K))
    [IsProbabilityMeasure ν] : Measure (PointConfig (Plane × Mark K)) :=
  poissonConfigMeasure (Real.toNNReal β) ((volume.restrict W).prod ν)

/-- Defining equation for `poissonBirthMeasure`. -/
theorem poissonBirthMeasure_def (W : Set Plane) {K : ℝ} (β : ℝ) (ν : Measure (Mark K))
    [IsProbabilityMeasure ν] : poissonBirthMeasure W β ν =
      poissonConfigMeasure (Real.toNNReal β) ((volume.restrict W).prod ν) := by
  rw [poissonBirthMeasure]

/-- `poissonBirthMeasure W β ν` is a probability measure. -/
instance instIsProbabilityMeasurePoissonBirthMeasure (W : Set Plane) {K : ℝ} (β : ℝ)
    (ν : Measure (Mark K)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (poissonBirthMeasure W β ν) := by
  rw [poissonBirthMeasure_def]; infer_instance

private lemma isFiniteMeasure_birthIntensity {W : Set Plane} (hW : IsCompact W) {K : ℝ}
    (ν : Measure (Mark K)) [IsProbabilityMeasure ν] :
    IsFiniteMeasure ((volume.restrict W).prod ν) := by
  have : IsFiniteMeasure (volume.restrict W) := ⟨by simp [hW.measure_lt_top]⟩; infer_instance

private lemma nullSingletonClass_birthIntensity (W : Set Plane) {K : ℝ}
    (ν : Measure (Mark K)) [IsProbabilityMeasure ν] :
    NullSingletonClass ((volume.restrict W).prod ν) :=
  ⟨fun p ↦ by
    rw [show ({p} : Set (Plane × Mark K)) = {p.1} ×ˢ {p.2} by ext q; simp [Prod.ext_iff],
      Measure.prod_prod]
    have hw0 : (volume.restrict W) {p.1} = 0 :=
      le_antisymm ((Measure.restrict_le_self {p.1}).trans_eq (measure_singleton p.1)) zero_le
    simp [hw0]⟩

private lemma ae_isSimpleMarkedSet_poissonBirthMeasure {W : Set Plane} (hW : IsCompact W) {K : ℝ}
    (β : ℝ) (ν : Measure (Mark K)) [IsProbabilityMeasure ν] :
    ∀ᵐ η ∂poissonBirthMeasure W β ν, IsSimpleMarkedSet W K η.pts := by
  let S := Plane × Mark K
  let D₀ : Set S := W ×ˢ Set.univ
  let Λ : Measure S := (volume.restrict W).prod ν
  have : IsFiniteMeasure Λ := isFiniteMeasure_birthIntensity hW ν
  have : NullSingletonClass Λ := nullSingletonClass_birthIntensity W ν
  let z : ℝ≥0 := Real.toNNReal β
  have hsub_ae : ∀ᵐ η ∂poissonConfigMeasure z Λ, η.pts ⊆ D₀ := by
    have hcm : MeasurableSet D₀ᶜ := (measurableSet_windowProd hW K).compl
    have hΛc : Λ D₀ᶜ = 0 := by
      rw [show D₀ᶜ = Wᶜ ×ˢ (Set.univ : Set (Mark K)) from Set.ext fun ⟨w, _⟩ ↦
          ⟨fun h ↦ ⟨fun hw ↦ h ⟨hw, trivial⟩, trivial⟩, fun ⟨hw, _⟩ ⟨hw', _⟩ ↦ hw hw'⟩,
        Measure.prod_prod, Measure.restrict_apply hW.isClosed.measurableSet.compl,
        compl_inter_self, measure_empty, zero_mul]
    have hv := poissonConfigMeasure_inter_eq_empty z Λ hcm
    rw [hΛc, mul_zero, ENNReal.expNeg_zero, ENNReal.coe_one] at hv
    rw [ae_iff, ← (prob_compl_eq_zero_iff (measurableSet_pts_inter_eq_empty hcm)).mpr hv]
    congr 1; ext η; simp [subset_def, eq_empty_iff_forall_notMem]
  let Bad : Set (PointConfig S) := {η | η.pts ⊆ D₀ ∧ ¬ IsSimpleMarkedSet W K η.pts}
  have hBad_meas : MeasurableSet Bad := by
    have hsub_m : MeasurableSet {η : PointConfig S | η.pts ⊆ D₀} := by
      convert measurableSet_pts_inter_eq_empty (measurableSet_windowProd hW K).compl using 1
      ext η; simp only [mem_ofPred_eq, subset_def, eq_empty_iff_forall_notMem, mem_inter_iff,
        mem_compl_iff, not_and, not_not]; rfl
    exact hsub_m.inter (measurableSet_isSimpleMarkedSet hW K).compl
  let D : Set (S × S) := {q | q.1.1 = q.2.1}
  have hDm : MeasurableSet D :=
    measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
  let F : (Fin 2 → S) × PointConfig S → ℝ≥0∞ := fun r ↦ D.indicator 1 (r.1 0, r.1 1)
  have hF : Measurable F := (measurable_one.indicator hDm).comp
    (((measurable_pi_apply 0).comp measurable_fst).prodMk
      ((measurable_pi_apply 1).comp measurable_fst))
  have hle : ∀ η : PointConfig S, Bad.indicator (1 : PointConfig S → ℝ≥0∞) η ≤
      ∑' x : distinctTuples 2 η.pts, F (x.1, η.eraseSet (range x.1)) := fun η ↦ by
    by_cases hη : η ∈ Bad
    · have ⟨hsub, hns⟩ := hη
      rw [isSimpleMarkedSet_iff, not_and] at hns
      have hns' := hns hsub; push Not at hns'
      obtain ⟨p₁, hp₁, p₂, hp₂, heq, hne⟩ := hns'
      let u : Fin 2 → S := ![p₁, p₂]
      have hu : u ∈ distinctTuples 2 η.pts := by
        rw [mem_distinctTuples_iff]; refine ⟨fun i j hij ↦ ?_, fun _ ⟨i, hi⟩ ↦ ?_⟩
        · fin_cases i <;> fin_cases j <;>
            first | rfl | exact False.elim (hne hij) | exact False.elim (hne hij.symm)
        · subst hi; fin_cases i <;> assumption
      have hFu : F (u, η.eraseSet (range u)) = 1 := by
        have hmemD : (p₁, p₂) ∈ D := heq; simp [F, u, hmemD]
      rw [indicator_of_mem hη, Pi.one_apply, ← hFu]
      exact le_tsum (fun x : distinctTuples 2 η.pts ↦ F (x.1, η.eraseSet (range x.1))) ⟨u, hu⟩
    · simp [hη]
  have hBad0 : poissonConfigMeasure z Λ Bad = 0 := by
    refine le_antisymm ((lintegral_indicator_one hBad_meas).symm.trans_le
      ((lintegral_mono hle).trans ?_)) zero_le
    rw [lintegral_tsum_distinctTuples_poissonConfigMeasure z Λ 2 hF]
    have hpi0 : ∫⁻ u : Fin 2 → S, ∫⁻ _ω, F (u, _ω) ∂poissonConfigMeasure z Λ
        ∂Measure.pi (fun _ ↦ Λ) = 0 := by
      have hg : Measurable fun q : S × S ↦ D.indicator (1 : S × S → ℝ≥0∞) q :=
        measurable_one.indicator hDm
      have h1 : (fun u : Fin 2 → S ↦ ∫⁻ _ω, F (u, _ω) ∂poissonConfigMeasure z Λ) =
          fun u ↦ (fun q : S × S ↦ D.indicator (1 : S × S → ℝ≥0∞) q)
            (MeasurableEquiv.piFinTwo (fun _ ↦ S) u) := by ext u; simp [F]
      rw [h1, (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ Λ)).lintegral_comp hg,
        lintegral_prod _ hg.aemeasurable]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun p₁ ↦ ?_)
      have hslice : (fun p₂ : S ↦ D.indicator (1 : S × S → ℝ≥0∞) (p₁, p₂)) =
          ({p₁.1} ×ˢ (Set.univ : Set (Mark K))).indicator 1 := by
        ext p₂; by_cases h : p₁.1 = p₂.1 <;> simp [D, h, eq_comm]
      dsimp only [Pi.zero_apply]
      rw [hslice, lintegral_indicator_one ((measurableSet_singleton p₁.1).prod MeasurableSet.univ),
        Measure.prod_prod]
      have hw0 : (volume.restrict W) {p₁.1} = 0 :=
        le_antisymm ((Measure.restrict_le_self {p₁.1}).trans_eq (measure_singleton p₁.1)) zero_le
      simp [hw0]
    rw [hpi0, mul_zero]
  rw [poissonBirthMeasure_def]
  have hBad_ae : ∀ᵐ η ∂poissonConfigMeasure z Λ, η ∉ Bad := by
    rw [ae_iff, ← hBad0]; congr 1; ext η; simp
  filter_upwards [hsub_ae, hBad_ae] with η hsub hnot
  by_contra hns; exact hnot ⟨hsub, hns⟩

private lemma ae_union_poissonBirthMeasure {W : Set Plane} (hW : IsCompact W) {K : ℝ}
    (β : ℝ) (ν : Measure (Mark K)) [IsProbabilityMeasure ν] (s : SimpleMarkedPattern W K) :
    ∀ᵐ η ∂poissonBirthMeasure W β ν,
      IsSimpleMarkedSet W K (s.cfg.union η).pts ∧ Disjoint s.cfg.pts η.pts := by
  let Λ : Measure (Plane × Mark K) := (volume.restrict W).prod ν
  have : IsFiniteMeasure Λ := isFiniteMeasure_birthIntensity hW ν
  have : NullSingletonClass Λ := nullSingletonClass_birthIntensity W ν
  let Fs : Set Plane := Prod.fst '' s.cfg.pts
  have hFs_fin : Fs.Finite := (s.finite_pts hW).image Prod.fst
  let V : Set (Plane × Mark K) := Fs ×ˢ Set.univ
  have hVm : MeasurableSet V := hFs_fin.measurableSet.prod MeasurableSet.univ
  have hΛV : Λ V = 0 := by
    rw [Measure.prod_prod]
    have hw0 : (volume.restrict W) Fs = 0 :=
      le_antisymm ((Measure.restrict_le_self Fs).trans_eq (hFs_fin.measure_zero volume)) zero_le
    simp [hw0]
  have hv := poissonConfigMeasure_inter_eq_empty (Real.toNNReal β) Λ hVm
  rw [hΛV, mul_zero, ENNReal.expNeg_zero, ENNReal.coe_one] at hv
  have hdisj_ae : ∀ᵐ η ∂poissonBirthMeasure W β ν, η.pts ∩ V = ∅ := by
    rw [poissonBirthMeasure_def, ae_iff]
    exact (prob_compl_eq_zero_iff (measurableSet_pts_inter_eq_empty hVm)).mpr hv
  filter_upwards [ae_isSimpleMarkedSet_poissonBirthMeasure hW β ν, hdisj_ae] with η hη hV0
  have hdisj_fst : Disjoint (Prod.fst '' s.cfg.pts) (Prod.fst '' η.pts) := by
    rw [Set.disjoint_left]; rintro w ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
    have hmem : p₂ ∈ η.pts ∩ V := ⟨hp₂, ⟨p₁, hp₁, heq.symm⟩, trivial⟩
    rwa [hV0] at hmem
  rw [PointConfig.pts_union]
  exact ⟨s.isSimpleMarked.disjoint_union hη hdisj_fst, Set.disjoint_left.mpr fun p hp₁ hp₂ ↦
    Set.disjoint_left.mp hdisj_fst ⟨p, hp₁, rfl⟩ ⟨p, hp₂, rfl⟩⟩

private def bernSurv (pd : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - pd) • Measure.dirac true + ENNReal.ofReal pd • Measure.dirac false
private lemma isProbabilityMeasure_bernSurv {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (bernSurv pd) := ⟨by
  rw [bernSurv, add_apply, smul_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hpd.2.le) hpd.1.le, sub_add_cancel, ENNReal.ofReal_one]⟩
private lemma lintegral_bernSurv (pd : ℝ) (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂bernSurv pd = ENNReal.ofReal (1 - pd) * f true + ENNReal.ofReal pd * f false := by
  rw [bernSurv, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]
private def survSeqMeasure {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) : Measure (ℕ → Bool) :=
  let _ : IsProbabilityMeasure (bernSurv pd) := isProbabilityMeasure_bernSurv hpd
  Measure.infinitePi (fun _ : ℕ ↦ bernSurv pd)
private lemma isProbabilityMeasure_survSeqMeasure {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (survSeqMeasure hpd) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (bernSurv pd) := fun _ ↦ isProbabilityMeasure_bernSurv hpd
  dsimp only [survSeqMeasure]; infer_instance
private def growPt {K : ℝ} (hK : 0 < K) {lam : ℝ} (hlam : 0 < lam)
    (p : Plane × Mark K) : Plane × Mark K := (p.1, logisticMarkMap K hK lam hlam.le p.2)
private lemma measurable_growPt {K : ℝ} (hK : 0 < K) {lam : ℝ} (hlam : 0 < lam) :
    Measurable (growPt hK hlam) :=
  measurable_fst.prodMk ((continuous_logisticMarkMap K hK lam hlam.le).measurable.comp
    measurable_snd)
private lemma injOn_growPt {W : Set Plane} {K : ℝ} (hK : 0 < K) {lam : ℝ} (hlam : 0 < lam)
    {s : Set (Plane × Mark K)} (hs : IsSimpleMarkedSet W K s) : Set.InjOn (growPt hK hlam) s :=
  fun _ hp₁ _ hp₂ heq ↦ hs.2 hp₁ hp₂ (by simpa [growPt] using congrArg Prod.fst heq)
private lemma isSimpleMarkedSet_image_growPt {W : Set Plane} {K : ℝ} (hK : 0 < K)
    {lam : ℝ} (hlam : 0 < lam) {s : Set (Plane × Mark K)} (hs : IsSimpleMarkedSet W K s) :
    IsSimpleMarkedSet W K (growPt hK hlam '' s) :=
  ⟨by rintro _ ⟨p, hp, rfl⟩; exact ⟨(hs.1 hp).1, trivial⟩,
   by rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ heq; exact congrArg _ (hs.2 hp₁ hp₂ heq)⟩
private def survThin {W : Set Plane} {K : ℝ}
    (a : SimpleMarkedPattern W K) (S : ℕ → Bool) : SimpleMarkedPattern W K :=
  a.subOfMask a.card (fun i : Fin a.card ↦ S i.1)

private lemma measurable_survThin {W : Set Plane} {K : ℝ} :
    Measurable fun q : SimpleMarkedPattern W K × (ℕ → Bool) ↦
      survThin (W := W) (K := K) q.1 q.2 := by
  let Q := SimpleMarkedPattern W K × (ℕ → Bool)
  exact measurable_of_countable_fibers (SimpleMarkedPattern.measurable_card.comp measurable_fst)
    (F := fun m (q : Q) ↦ q.1.subOfMask m (fun i : Fin m ↦ q.2 i.1)) fun m ↦
    measurable_of_countable_fibers
      (Measurable.of_eval fun i : Fin m ↦ (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) i.1).comp
        (measurable_snd : Measurable (Prod.snd : Q → _)))
      (F := fun mask (q : Q) ↦ q.1.subOfMask m mask)
      fun mask ↦ (SimpleMarkedPattern.measurable_subOfMask m mask).comp measurable_fst

private def growPattern {W : Set Plane} {K : ℝ} (hW : IsCompact W) (hK : 0 < K)
    {lam : ℝ} (hlam : 0 < lam) (y : SimpleMarkedPattern W K) : SimpleMarkedPattern W K :=
  ⟨⟨growPt hK hlam '' y.cfg.pts, IsLocallyFiniteSet.of_finite ((y.finite_pts hW).image _)⟩,
   isSimpleMarkedSet_image_growPt hK hlam y.isSimpleMarked⟩

private lemma measurable_union_tuple_cfg (K : ℝ) :
    ∀ m : ℕ, Measurable fun q : (Fin m → Plane × Mark K) × PointConfig (Plane × Mark K) ↦
      (⟨range q.1, IsLocallyFiniteSet.of_finite (finite_range q.1)⟩ :
        PointConfig (Plane × Mark K)).union q.2
  | 0 => by
    convert (measurable_snd : Measurable (Prod.snd :
        (Fin 0 → Plane × Mark K) × PointConfig (Plane × Mark K) → _)) using 1
    ext ⟨u, η⟩ p; simp [range_eq_empty]
  | m + 1 => by
    have hinit : Measurable fun q : (Fin (m + 1) → Plane × Mark K) × PointConfig (Plane × Mark K) ↦
        (Fin.init q.1, q.2) :=
      (Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk
        measurable_snd
    convert measurable_insertPt_pair.comp (((measurable_pi_apply (Fin.last m)).comp
      measurable_fst).prodMk ((measurable_union_tuple_cfg K m).comp hinit)) using 1
    ext ⟨u, η⟩ p; simp only [Function.comp_apply, PointConfig.pts_insertPt, PointConfig.pts_union]
    conv_lhs => rw [← Fin.snoc_init_self u]
    rw [Fin.range_snoc, insert_union]
private lemma measurable_growPattern {W : Set Plane} {K : ℝ} (hW : IsCompact W) (hK : 0 < K)
    {lam : ℝ} (hlam : 0 < lam) : Measurable (growPattern hW hK hlam) := by
  let F : ℕ → SimpleMarkedPattern W K → PointConfig (Plane × Mark K) := fun m y ↦
    (⟨range (fun i : Fin m ↦ growPt hK hlam (y.toSortedTuple hK.le m i)),
      IsLocallyFiniteSet.of_finite (finite_range _)⟩ : PointConfig (Plane × Mark K)).union
      PointConfig.empty
  have hF (m : ℕ) : Measurable (F m) := (measurable_union_tuple_cfg K m).comp
    ((Measurable.of_eval fun i ↦ (measurable_growPt hK hlam).comp
      ((measurable_pi_apply i).comp (SimpleMarkedPattern.measurable_toSortedTuple hK.le m))
      ).prodMk measurable_const)
  rw [SimpleMarkedPattern.measurable_to_iff]
  convert measurable_of_countable_fibers SimpleMarkedPattern.measurable_card hF using 1
  ext y p; simp only [growPattern, F, SimpleMarkedPattern.cfg_mk, PointConfig.union_empty,
    PointConfig.pts_mk, ← y.range_toSortedTuple hW hK.le rfl, ← range_comp]; rfl
private lemma toFinset_growPattern {W : Set Plane} {K : ℝ} (hW : IsCompact W) (hK : 0 < K)
    {lam : ℝ} (hlam : 0 < lam) (y : SimpleMarkedPattern W K) :
    (growPattern hW hK hlam y).toFinset hW = (y.toFinset hW).image (growPt hK hlam) := by
  classical ext q; simp [growPattern]
private lemma measurable_cfg_union {W : Set Plane} {K : ℝ} (hW : IsCompact W) (hK : 0 ≤ K) :
    Measurable fun q : SimpleMarkedPattern W K × PointConfig (Plane × Mark K) ↦
      q.1.cfg.union q.2 := by
  let F : ℕ → SimpleMarkedPattern W K × PointConfig (Plane × Mark K) →
      PointConfig (Plane × Mark K) := fun m q ↦
    (⟨range (q.1.toSortedTuple hK m), IsLocallyFiniteSet.of_finite (finite_range _)⟩ :
      PointConfig (Plane × Mark K)).union q.2
  have hF (m : ℕ) : Measurable (F m) := (measurable_union_tuple_cfg K m).comp
    (((SimpleMarkedPattern.measurable_toSortedTuple hK m).comp measurable_fst).prodMk
      measurable_snd)
  convert measurable_of_countable_fibers
    (SimpleMarkedPattern.measurable_card.comp measurable_fst) hF using 1
  ext ⟨s, η⟩ p; simp only [F, Function.comp_apply, PointConfig.pts_union]
  rw [s.range_toSortedTuple hW hK rfl]
private def unionBirthPattern {W : Set Plane} {K : ℝ}
    (s : SimpleMarkedPattern W K) (η : PointConfig (Plane × Mark K)) : SimpleMarkedPattern W K :=
  let _ := Classical.propDecidable
  if h : IsSimpleMarkedSet W K (s.cfg.union η).pts then ⟨s.cfg.union η, h⟩ else s
private lemma measurable_unionBirthPattern {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    (hK : 0 ≤ K) : Measurable fun q : SimpleMarkedPattern W K × PointConfig (Plane × Mark K) ↦
      unionBirthPattern q.1 q.2 := by
  classical
  rw [SimpleMarkedPattern.measurable_to_iff]
  have hm_u := measurable_cfg_union hW hK
  have heq : (fun q : SimpleMarkedPattern W K × PointConfig (Plane × Mark K) ↦
      (unionBirthPattern q.1 q.2).cfg) =
      fun q ↦ if IsSimpleMarkedSet W K (q.1.cfg.union q.2).pts then q.1.cfg.union q.2
        else q.1.cfg := by ext q; dsimp only [unionBirthPattern]; split_ifs <;> rfl
  rw [heq]; exact Measurable.ite ((measurableSet_isSimpleMarkedSet hW K).preimage hm_u) hm_u
    (SimpleMarkedPattern.measurable_cfg.comp measurable_fst)
private def poissonBDGStep {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {lam : ℝ} (hlam : 0 < lam) (q : (SimpleMarkedPattern W K × SimpleMarkedPattern W K) ×
      ((ℕ → Bool) × PointConfig (Plane × Mark K))) : SimpleMarkedPattern W K :=
  unionBirthPattern (growPattern hW hK hlam (survThin q.1.2 q.2.1)) q.2.2
private lemma measurable_poissonBDGStep {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {lam : ℝ} (hlam : 0 < lam) : Measurable (poissonBDGStep hW hK hlam) :=
  (measurable_unionBirthPattern hW hK.le).comp
    (((measurable_growPattern hW hK hlam).comp (measurable_survThin.comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))).prodMk
      (measurable_snd.comp measurable_snd))

/-- Marked Poisson birth-death-growth Markov transition kernel on `SimpleMarkedPattern W K`. -/
def poissonBDGKernel {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    (β : ℝ) (ν : Measure (Mark K)) [IsProbabilityMeasure ν] :
    Kernel (SimpleMarkedPattern W K × SimpleMarkedPattern W K) (SimpleMarkedPattern W K) :=
  (Kernel.deterministic (poissonBDGStep hW hK hlam) (measurable_poissonBDGStep hW hK hlam)) ∘ₖ
    (Kernel.id ×ₖ Kernel.const _ ((survSeqMeasure hpd).prod (poissonBirthMeasure W β ν)))

private lemma poissonBDGKernel_def {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    (β : ℝ) (ν : Measure (Mark K)) [IsProbabilityMeasure ν] :
    poissonBDGKernel hW hK hlam hpd β ν =
      (Kernel.deterministic (poissonBDGStep hW hK hlam) (measurable_poissonBDGStep hW hK hlam)) ∘ₖ
        (Kernel.id ×ₖ Kernel.const _ ((survSeqMeasure hpd).prod (poissonBirthMeasure W β ν))) := rfl

/-- `poissonBDGKernel` is a Markov kernel. -/
instance isMarkovKernel_poissonBDGKernel {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    (β : ℝ) (ν : Measure (Mark K)) [IsProbabilityMeasure ν] :
    IsMarkovKernel (poissonBDGKernel hW hK hlam hpd β ν) := by
  have : IsProbabilityMeasure (survSeqMeasure hpd) := isProbabilityMeasure_survSeqMeasure hpd
  rw [poissonBDGKernel_def]; infer_instance

private lemma lintegral_poissonBDGKernel_raw {W : Set Plane} (hW : IsCompact W) {K : ℝ}
    (hK : 0 < K) {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    (β : ℝ) (ν : Measure (Mark K)) [IsProbabilityMeasure ν]
    (x a : SimpleMarkedPattern W K) {f : SimpleMarkedPattern W K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x', f x' ∂poissonBDGKernel hW hK hlam hpd β ν (x, a) =
      ∫⁻ S, ∫⁻ η, f (unionBirthPattern (growPattern hW hK hlam (survThin a S)) η)
        ∂poissonBirthMeasure W β ν ∂survSeqMeasure hpd := by
  have : IsProbabilityMeasure (survSeqMeasure hpd) := isProbabilityMeasure_survSeqMeasure hpd
  have hfg : Measurable (f ∘ poissonBDGStep hW hK hlam) :=
    hf.comp (measurable_poissonBDGStep hW hK hlam)
  rw [poissonBDGKernel_def, Kernel.lintegral_comp _ _ _ hf]
  have hdet : ∀ q, (∫⁻ x', f x' ∂Kernel.deterministic (poissonBDGStep hW hK hlam)
      (measurable_poissonBDGStep hW hK hlam) q) = f (poissonBDGStep hW hK hlam q) :=
    fun _ ↦ Kernel.lintegral_deterministic' (measurable_poissonBDGStep hW hK hlam) hf
  simp_rw [hdet]
  change ∫⁻ b, (f ∘ poissonBDGStep hW hK hlam) b
    ∂(Kernel.id ×ₖ Kernel.const _ ((survSeqMeasure hpd).prod
      (poissonBirthMeasure W β ν))) (x, a) = _
  rw [Kernel.lintegral_id_prod hfg _ (x, a), Kernel.const_apply]
  exact lintegral_prod _ (hfg.comp (measurable_const.prodMk measurable_id)).aemeasurable

private lemma measurable_patternSum_ennreal {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    {φ : Plane × Mark K → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable fun x : SimpleMarkedPattern W K ↦ ∑ p ∈ x.toFinset hW, φ p := by
  let D : Set (Plane × Mark K) := W ×ˢ Set.univ
  have hΨ : Measurable fun x : SimpleMarkedPattern W K ↦ ∑' p : ↑(x.cfg.pts ∩ D), φ p.1 :=
    (measurable_tsum_window_prod (isBounded_windowProd hW K) (measurableSet_windowProd hW K)
      (hφ.comp measurable_snd)).comp ((measurable_const (a := ())).prodMk
        SimpleMarkedPattern.measurable_cfg)
  convert hΨ using 1; ext x
  have hD : x.cfg.pts ∩ D = (x.toFinset hW : Set (Plane × Mark K)) := by
    rw [inter_eq_left.mpr x.isSimpleMarked.1, SimpleMarkedPattern.coe_toFinset]
  let e : ↑(x.cfg.pts ∩ D) ≃ ↑(x.toFinset hW) := Equiv.subtypeEquivRight fun p ↦ by rw [hD]; rfl
  rw [← e.symm.tsum_eq (fun p : ↑(x.cfg.pts ∩ D) ↦ φ p.1), tsum_fintype, Finset.univ_eq_attach]
  exact (Finset.sum_attach (x.toFinset hW) φ).symm

private lemma sum_survThin_eq {W : Set Plane} {K : ℝ} (hW : IsCompact W) (hK : 0 ≤ K)
    (a : SimpleMarkedPattern W K) (S : ℕ → Bool) (g : Plane × Mark K → ℝ≥0∞) :
    (∑ p ∈ (survThin a S).toFinset hW, g p) =
      ∑ i : Fin a.card, if S i.1 = true then g (a.toSortedTuple hK a.card i) else 0 := by
  classical
  let m := a.card
  have hmem : a.cfg ∈ range (SortedTuple.toPointConfig (K := K) (m := m)) := by
    rw [SortedTuple.range_toPointConfig]; exact ⟨a.finite_pts hW, rfl⟩
  let u := a.toSortedTuple hK m
  have hu_eq : decodeSortedRange m ⟨a.cfg, hmem⟩ = u :=
    (isSortedTuple_decodeSortedRange m ⟨a.cfg, hmem⟩).eq_of_range_eq
      (a.isSortedTuple_toSortedTuple hW hK rfl)
      ((range_decodeSortedRange m ⟨a.cfg, hmem⟩).trans (a.range_toSortedTuple hW hK rfl).symm)
  have hfin_eq : (survThin a S).toFinset hW =
      (Finset.univ.filter fun i : Fin m ↦ S i.1 = true).image u := by
    ext p; simp only [SimpleMarkedPattern.mem_toFinset, survThin, SimpleMarkedPattern.subOfMask_def]
    rw [dite_eq_left hmem]
    simp only [mem_ofPred_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [m] at hu_eq u ⊢; simp_rw [hu_eq]
  rw [hfin_eq, Finset.sum_image (fun i _ j _ hij ↦
    (a.isSortedTuple_toSortedTuple hW hK rfl).injective hij), Finset.sum_filter]

private lemma lintegral_survGrow_sum {W : Set Plane} {K : ℝ} (hW : IsCompact W) (hK : 0 < K)
    {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    (a : SimpleMarkedPattern W K) (φ : Plane × Mark K → ℝ≥0∞) :
    ∫⁻ S, (∑ p ∈ (growPattern hW hK hlam (survThin a S)).toFinset hW, φ p) ∂survSeqMeasure hpd =
      ENNReal.ofReal (1 - pd) *
        ∑ p ∈ a.toFinset hW, φ (p.1, logisticMarkMap K hK lam hlam.le p.2) := by
  classical
  have hprob : ∀ _ : ℕ, IsProbabilityMeasure (bernSurv pd) :=
    fun _ ↦ isProbabilityMeasure_bernSurv hpd
  have hpt (S : ℕ → Bool) :
      (∑ p ∈ (growPattern hW hK hlam (survThin a S)).toFinset hW, φ p) =
        ∑ i : Fin a.card,
          if S i.1 = true then φ (growPt hK hlam (a.toSortedTuple hK.le a.card i)) else 0 := by
    rw [toFinset_growPattern, Finset.sum_image]
    · exact sum_survThin_eq hW hK.le a S (fun p ↦ φ (growPt hK hlam p))
    · exact fun p₁ hp₁ p₂ hp₂ heq ↦ injOn_growPt hK hlam (survThin a S).isSimpleMarked
        ((SimpleMarkedPattern.mem_toFinset hW _).mp hp₁)
        ((SimpleMarkedPattern.mem_toFinset hW _).mp hp₂) heq
  simp_rw [hpt]
  rw [lintegral_finsetSum Finset.univ
    (f := fun (i : Fin a.card) (S : ℕ → Bool) ↦
      if S i.1 = true then φ (growPt hK hlam (a.toSortedTuple hK.le a.card i)) else 0)
    fun i _ ↦ Measurable.ite ((measurableSet_singleton true).preimage (measurable_pi_apply i.1))
      measurable_const measurable_const]
  have hterm (i : Fin a.card) :
      (∫⁻ S, (if S i.1 = true then φ (growPt hK hlam (a.toSortedTuple hK.le a.card i)) else 0)
        ∂survSeqMeasure hpd) =
        ENNReal.ofReal (1 - pd) * φ (growPt hK hlam (a.toSortedTuple hK.le a.card i)) := by
    let g : Bool → ℝ≥0∞ := fun b ↦
      if b = true then φ (growPt hK hlam (a.toSortedTuple hK.le a.card i)) else 0
    have hmp := @measurePreserving_eval_infinitePi _ _ _ (fun _ : ℕ ↦ bernSurv pd) hprob i.1
    change ∫⁻ S, g (Function.eval i.1 S) ∂Measure.infinitePi (fun _ : ℕ ↦ bernSurv pd) = _
    rw [hmp.lintegral_comp (Measurable.of_discrete (f := g)), lintegral_bernSurv]; simp [g]
  simp_rw [hterm, ← Finset.mul_sum]; congr 1
  have hu_fin : (Finset.univ : Finset (Fin a.card)).image (a.toSortedTuple hK.le a.card) =
      a.toFinset hW := by
    ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, SimpleMarkedPattern.mem_toFinset]
    rw [← a.range_toSortedTuple hW hK.le rfl, mem_range]
  rw [← hu_fin, Finset.sum_image (fun i _ j _ hij ↦
    (a.isSortedTuple_toSortedTuple hW hK.le rfl).injective hij)]; rfl

/-- **One-step Campbell–Mecke and Bernoulli-survival `lintegral` identity** for additive pattern
sums under `poissonBDGKernel`. -/
theorem lintegral_sum_poissonBDGKernel {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    (β : ℝ) (ν : Measure (Mark K)) [IsProbabilityMeasure ν]
    (x a : SimpleMarkedPattern W K) {φ : Plane × Mark K → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x', (∑ p ∈ x'.toFinset hW, φ p) ∂poissonBDGKernel hW hK hlam hpd β ν (x, a) =
      ENNReal.ofReal (1 - pd) *
          (∑ p ∈ a.toFinset hW, φ (p.1, logisticMarkMap K hK lam hlam.le p.2)) +
        ENNReal.ofReal β * ∫⁻ p, φ p ∂((volume.restrict W).prod ν) := by
  classical
  have : IsProbabilityMeasure (survSeqMeasure hpd) := isProbabilityMeasure_survSeqMeasure hpd
  let Λ := (volume.restrict W).prod ν
  have : IsFiniteMeasure Λ := isFiniteMeasure_birthIntensity hW ν
  have : NullSingletonClass Λ := nullSingletonClass_birthIntensity W ν
  rw [lintegral_poissonBDGKernel_raw hW hK hlam hpd β ν x a (measurable_patternSum_ennreal hW hφ)]
  have hinner (s : SimpleMarkedPattern W K) :
      ∫⁻ η, (∑ p ∈ (unionBirthPattern s η).toFinset hW, φ p) ∂poissonBirthMeasure W β ν =
        (∑ p ∈ s.toFinset hW, φ p) + ENNReal.ofReal β * ∫⁻ p, φ p ∂Λ := by
    have hae : (fun η ↦ ∑ p ∈ (unionBirthPattern s η).toFinset hW, φ p)
        =ᵐ[poissonBirthMeasure W β ν]
        fun η ↦ (∑ p ∈ s.toFinset hW, φ p) + ∑' p : η.pts, φ p.1 := by
      filter_upwards [ae_union_poissonBirthMeasure hW β ν s] with η ⟨hsimp, hdisj⟩
      have hu : unionBirthPattern s η = ⟨s.cfg.union η, hsimp⟩ := by
        dsimp only [unionBirthPattern]; rw [dite_eq_left hsimp]
      have hη_fin : η.pts.Finite :=
        ((SimpleMarkedPattern.mk (s.cfg.union η) hsimp).finite_pts hW).subset
          (by rw [SimpleMarkedPattern.cfg_mk, PointConfig.pts_union]; exact Set.subset_union_right)
      have hfin_u : (unionBirthPattern s η).toFinset hW = s.toFinset hW ∪ hη_fin.toFinset := by
        rw [hu]; ext p; simp [PointConfig.pts_union]
      have hdisj_fin : Disjoint (s.toFinset hW) hη_fin.toFinset :=
        Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ Set.disjoint_left.mp hdisj
          ((SimpleMarkedPattern.mem_toFinset hW s).mp hp₁) (hη_fin.mem_toFinset.mp hp₂)
      let e : hη_fin.toFinset ≃ η.pts :=
        ⟨fun p ↦ ⟨p.1, hη_fin.mem_toFinset.mp p.2⟩, fun p ↦ ⟨p.1, hη_fin.mem_toFinset.mpr p.2⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hfin_u, Finset.sum_union hdisj_fin, ← e.tsum_eq (fun p : η.pts ↦ φ p.1), tsum_fintype,
        Finset.univ_eq_attach]
      congr 1; exact (Finset.sum_attach hη_fin.toFinset φ).symm
    rw [lintegral_congr_ae hae, lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one, poissonBirthMeasure_def]
    dsimp only [Λ]
    rw [lintegral_tsum_poissonConfigMeasure (Real.toNNReal β) ((volume.restrict W).prod ν)
      (F := fun q ↦ φ q.1) (hφ.comp measurable_fst)]
    simp_rw [show ∀ p, (∫⁻ _ω, φ p
      ∂poissonConfigMeasure (Real.toNNReal β) ((volume.restrict W).prod ν)) = φ p from
      fun _ ↦ by simp]; rfl
  simp_rw [hinner]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_survGrow_sum hW hK hlam hpd a φ]

/-- **One-step cardinality `lintegral` identity** under `poissonBDGKernel`. -/
theorem lintegral_card_poissonBDGKernel {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    (β : ℝ) (ν : Measure (Mark K)) [IsProbabilityMeasure ν] (x a : SimpleMarkedPattern W K) :
    ∫⁻ x', (x'.card : ℝ≥0∞) ∂poissonBDGKernel hW hK hlam hpd β ν (x, a) =
      ENNReal.ofReal (1 - pd) * (a.card : ℝ≥0∞) + ENNReal.ofReal β * volume W := by
  simp_rw [show ∀ y : SimpleMarkedPattern W K,
      (y.card : ℝ≥0∞) = ∑ _p ∈ y.toFinset hW, (1 : ℝ≥0∞) from fun y ↦ by
    rw [Finset.sum_const, SimpleMarkedPattern.card_toFinset, nsmul_eq_mul, mul_one]]
  rw [lintegral_sum_poissonBDGKernel hW hK hlam hpd β ν x a measurable_const]
  simp [← Set.univ_prod_univ, Measure.prod_prod]

/-- **One-step real Bochner expectation identity** for affine mark-additive value functions. -/
theorem integral_sum_poissonBDGKernel {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    {β : ℝ} (hβ : 0 ≤ β) (ν : Measure (Mark K)) [IsProbabilityMeasure ν]
    {c₀ R : ℝ} (hc₀ : 0 ≤ c₀) (hR : 0 ≤ R) {ψ : Mark K → ℝ} (hψ_meas : Measurable ψ)
    {C : ℝ} (hψ_nn : ∀ m, 0 ≤ ψ m) (hψ_bdd : ∀ m, ψ m ≤ C) (x a : SimpleMarkedPattern W K) :
    Integrable (fun x' : SimpleMarkedPattern W K ↦ c₀ + R * ∑ p ∈ x'.toFinset hW, ψ p.2)
        (poissonBDGKernel hW hK hlam hpd β ν (x, a)) ∧
      (∫ x', (c₀ + R * ∑ p ∈ x'.toFinset hW, ψ p.2) ∂poissonBDGKernel hW hK hlam hpd β ν (x, a)) =
        c₀ + R * (1 - pd) * (∑ p ∈ a.toFinset hW, ψ (logisticMarkMap K hK lam hlam.le p.2)) +
          R * β * volume.real W * ∫ m : Mark K, ψ m ∂ν := by
  let μ := poissonBDGKernel hW hK hlam hpd β ν (x, a)
  let φ : Plane × Mark K → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (ψ p.2)
  have hφ_meas : Measurable φ := ENNReal.measurable_ofReal.comp (hψ_meas.comp measurable_snd)
  let G : SimpleMarkedPattern W K → ℝ≥0∞ :=
    fun x' ↦ ENNReal.ofReal c₀ + ENNReal.ofReal R * ∑ p ∈ x'.toFinset hW, φ p
  have hG_meas : Measurable G :=
    measurable_const.add (measurable_const.mul (measurable_patternSum_ennreal hW hφ_meas))
  have hsum_lt : ∀ s : Finset (Plane × Mark K), (∑ p ∈ s, φ p) < ⊤ :=
    fun _ ↦ ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  have hG_lt_top : ∀ x', G x' < ⊤ := fun x' ↦ ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hsum_lt _)⟩
  have htoReal : ∀ x', (G x').toReal = c₀ + R * ∑ p ∈ x'.toFinset hW, ψ p.2 := fun x' ↦ by
    dsimp only [G, φ]; rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hsum_lt _)).ne,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₀, ENNReal.toReal_ofReal hR,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    congr 2; exact Finset.sum_congr rfl fun p _ ↦ ENNReal.toReal_ofReal (hψ_nn p.2)
  have hψ_lint_lt : (∫⁻ m : Mark K, ENNReal.ofReal (ψ m) ∂ν) < ⊤ :=
    (lintegral_mono fun m ↦ ENNReal.ofReal_le_ofReal
      ((hψ_bdd m).trans (le_max_left C 0))).trans_lt (by simp [ENNReal.ofReal_lt_top])
  have hprod_lint : ∫⁻ p, φ p ∂((volume.restrict W).prod ν) =
      volume W * ∫⁻ m : Mark K, ENNReal.ofReal (ψ m) ∂ν := by
    have : IsFiniteMeasure ((volume.restrict W).prod ν) := isFiniteMeasure_birthIntensity hW ν
    have : IsFiniteMeasure (volume.restrict W) := ⟨by simp [hW.measure_lt_top]⟩
    rw [lintegral_prod _ hφ_meas.aemeasurable]; simp [φ, mul_comm]
  have h1 : ENNReal.ofReal (1 - pd) *
      (∑ p ∈ a.toFinset hW, φ (p.1, logisticMarkMap K hK lam hlam.le p.2)) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top)
  have h2 : ENNReal.ofReal β * (volume W * ∫⁻ m : Mark K, ENNReal.ofReal (ψ m) ∂ν) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hW.measure_lt_top hψ_lint_lt)
  have hG_lint : ∫⁻ x', G x' ∂μ = ENNReal.ofReal c₀ + ENNReal.ofReal R * (ENNReal.ofReal (1 - pd) *
      (∑ p ∈ a.toFinset hW, φ (p.1, logisticMarkMap K hK lam hlam.le p.2)) +
      ENNReal.ofReal β * (volume W * ∫⁻ m : Mark K, ENNReal.ofReal (ψ m) ∂ν)) := by
    dsimp only [G]; rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (measurable_patternSum_ennreal hW hφ_meas),
      lintegral_sum_poissonBDGKernel hW hK hlam hpd β ν x a hφ_meas, hprod_lint]
  have hG_lint_lt : ∫⁻ x', G x' ∂μ < ⊤ := by
    rw [hG_lint]; exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)⟩
  have hint : Integrable (fun x' ↦ (G x').toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hG_meas.aemeasurable hG_lint_lt.ne
  have hint_ψ : Integrable ψ ν := ⟨hψ_meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hψ_nn)).mpr hψ_lint_lt⟩
  rw [funext htoReal] at hint; refine ⟨hint, ?_⟩
  rw [← funext htoReal, integral_toReal hG_meas.aemeasurable (Eventually.of_forall hG_lt_top),
    hG_lint, ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)).ne,
    ENNReal.toReal_ofReal hc₀, ENNReal.toReal_mul, ENNReal.toReal_ofReal hR,
    ENNReal.toReal_add h1.ne h2.ne, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hpd.2.le),
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ, ENNReal.toReal_mul,
    ← Measure.real_def, ← ofReal_integral_eq_lintegral_ofReal hint_ψ (Eventually.of_forall hψ_nn),
    ENNReal.toReal_ofReal (integral_nonneg hψ_nn),
    Finset.sum_congr rfl fun p _ ↦ ENNReal.toReal_ofReal (hψ_nn _)]
  ring

/-! ### 2. Trajectory cardinality bounds and finiteness of discounted expected rewards -/

private lemma card_le_of_mem_actions {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    {x a : SimpleMarkedPattern W K} (ha : a ∈ x.actions hW) : a.card ≤ x.card := by
  rw [← SimpleMarkedPattern.card_toFinset hW a, ← SimpleMarkedPattern.card_toFinset hW x]
  exact Finset.card_le_card ((SimpleMarkedPattern.toFinset_subset_iff_le hW).mpr
    ((SimpleMarkedPattern.mem_actions_iff hW).mp ha))

/-- Expected cardinality bound at epoch `i` along `trajLaw` for `poissonBDGKernel`. -/
theorem lintegral_card_trajLaw_poissonBDGKernel_le {W : Set Plane} (hW : IsCompact W)
    {K : ℝ} (hK : 0 < K) {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    {β : ℝ} (hβ : 0 ≤ β) (ν : Measure (Mark K)) [IsProbabilityMeasure ν]
    (ϕ : RandPolicy (SimpleMarkedPattern.actions hW)) (x : SimpleMarkedPattern W K) :
    ∀ i : ℕ, ∫⁻ ω, ((ω i).1.card : ℝ≥0∞) ∂trajLaw (poissonBDGKernel hW hK hlam hpd β ν) ϕ x ≤
      ENNReal.ofReal ((x.card : ℝ) * (1 - pd) ^ i +
        β * volume.real W * ∑ k ∈ Finset.range i, (1 - pd) ^ k)
  | 0 => by
    have hu : Measurable fun y : SimpleMarkedPattern W K ↦ (y.card : ℝ≥0∞) :=
      (Measurable.of_discrete (f := Nat.cast)).comp SimpleMarkedPattern.measurable_card
    rw [lintegral_trajLaw_zero _ ϕ x (f := fun xa ↦ (xa.1.card : ℝ≥0∞)) (hu.comp measurable_fst)]
    simp
  | i + 1 => by
    let trans := poissonBDGKernel hW hK hlam hpd β ν
    have h1pd : 0 ≤ 1 - pd := sub_nonneg.mpr hpd.2.le
    have hu : Measurable fun y : SimpleMarkedPattern W K ↦ (y.card : ℝ≥0∞) :=
      (Measurable.of_discrete (f := Nat.cast)).comp SimpleMarkedPattern.measurable_card
    have hg : Measurable fun y : SimpleMarkedPattern W K ↦
        ENNReal.ofReal (1 - pd) * (y.card : ℝ≥0∞) + ENNReal.ofReal β * volume W :=
      (measurable_const.mul hu).add measurable_const
    rw [lintegral_trajLaw_succ_fst trans ϕ x i hu]
    refine (lintegral_trajLaw_le_of_feasible trans ϕ x hu.lintegral_kernel hg (fun y a ha ↦ ?_) i
      ).trans ?_
    · rw [lintegral_card_poissonBDGKernel hW hK hlam hpd β ν y a]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_of_mem_actions hW ha)) zero_le) le_rfl
    · have hu_i : Measurable fun ω : ℕ → SimpleMarkedPattern W K × SimpleMarkedPattern W K ↦
          ((ω i).1.card : ℝ≥0∞) := hu.comp (measurable_fst.comp (measurable_pi_apply i))
      rw [lintegral_add_left (hu_i.const_mul _), lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ hu_i]
      have ih := lintegral_card_trajLaw_poissonBDGKernel_le hW hK hlam hpd hβ ν ϕ x i
      have hA_nn : 0 ≤ (x.card : ℝ) * (1 - pd) ^ i +
          β * volume.real W * ∑ k ∈ Finset.range i, (1 - pd) ^ k :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1pd i))
          (mul_nonneg (mul_nonneg hβ measureReal_nonneg)
            (Finset.sum_nonneg fun k _ ↦ pow_nonneg h1pd k))
      have hvol_eq : volume W = ENNReal.ofReal (volume.real W) :=
        (ENNReal.ofReal_toReal hW.measure_lt_top.ne).symm
      refine (add_le_add (mul_le_mul_of_nonneg_left ih zero_le) le_rfl).trans_eq ?_
      rw [hvol_eq, ← ENNReal.ofReal_mul h1pd, ← ENNReal.ofReal_mul hβ,
        ← ENNReal.ofReal_add (mul_nonneg h1pd hA_nn) (mul_nonneg hβ measureReal_nonneg)]
      congr 1; rw [Finset.sum_range_succ', pow_zero,
        show (∑ k ∈ Finset.range i, (1 - pd) ^ (k + 1)) =
          (1 - pd) * ∑ k ∈ Finset.range i, (1 - pd) ^ k by simp_rw [pow_succ', ← Finset.mul_sum],
        pow_succ']; ring

private lemma geom_sum_one_sub {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ i : ℕ, ∑ k ∈ Finset.range i, (1 - pd) ^ k = (1 - (1 - pd) ^ i) / pd
  | 0 => by simp
  | i + 1 => by
    rw [Finset.sum_range_succ, geom_sum_one_sub hpd i]
    have hne : pd ≠ 0 := hpd.1.ne'; field_simp [hne]; ring

/-- Geometric-series step bound term for the marked Poisson birth-death-growth process. -/
def stepBoundTerm (K R pd β volW α : ℝ) (c0 i : ℕ) : ℝ :=
  R * K * (c0 : ℝ) * (α * (1 - pd)) ^ i + (R * K * β * volW / pd) * (α ^ i - (α * (1 - pd)) ^ i)

private lemma stepBoundTerm_eq_and_nonneg {K R pd β volW α : ℝ} (hK : 0 < K) (hR : 0 ≤ R)
    (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 ≤ β) (hvol : 0 ≤ volW) (hα₀ : 0 ≤ α) (c0 i : ℕ) :
    stepBoundTerm K R pd β volW α c0 i =
      R * K * α ^ i * ((c0 : ℝ) * (1 - pd) ^ i + β * volW * ∑ k ∈ Finset.range i, (1 - pd) ^ k) ∧
    0 ≤ stepBoundTerm K R pd β volW α c0 i := by
  have h1pd : 0 ≤ 1 - pd := sub_nonneg.mpr hpd.2.le
  have heq : stepBoundTerm K R pd β volW α c0 i =
      R * K * α ^ i *
        ((c0 : ℝ) * (1 - pd) ^ i + β * volW * ∑ k ∈ Finset.range i, (1 - pd) ^ k) := by
    dsimp only [stepBoundTerm]; rw [geom_sum_one_sub hpd i, mul_pow]
    have hne : pd ≠ 0 := hpd.1.ne'; field_simp [hne]
  refine ⟨heq, heq ▸ mul_nonneg (mul_nonneg (mul_nonneg hR hK.le) (pow_nonneg hα₀ i))
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1pd i))
      (mul_nonneg (mul_nonneg hβ hvol) (Finset.sum_nonneg fun k _ ↦ pow_nonneg h1pd k)))⟩

/-- Closed-form geometric series sum of `stepBoundTerm` for `0 ≤ α < 1`. -/
theorem hasSum_stepBoundTerm {K R pd β volW α : ℝ}
    (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (c0 : ℕ) :
    HasSum (stepBoundTerm K R pd β volW α c0)
      (R * K * (c0 : ℝ) / (1 - α * (1 - pd)) +
        R * K * β * volW * α / ((1 - α) * (1 - α * (1 - pd)))) := by
  have hq0 : 0 ≤ α * (1 - pd) := mul_nonneg hα₀ (sub_nonneg.mpr hpd.2.le)
  have hq1 : α * (1 - pd) < 1 := by nlinarith [hpd.1, hpd.2]
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have h1q : 0 < 1 - α * (1 - pd) := sub_pos.mpr hq1
  have hg1 := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (R * K * (c0 : ℝ))
  have hg2 := ((hasSum_geometric_of_lt_one hα₀ hα₁).sub
    (hasSum_geometric_of_lt_one hq0 hq1)).mul_left (R * K * β * volW / pd)
  have hsum_eq : R * K * (c0 : ℝ) * (1 - α * (1 - pd))⁻¹ +
      (R * K * β * volW / pd) * ((1 - α)⁻¹ - (1 - α * (1 - pd))⁻¹) =
      R * K * (c0 : ℝ) / (1 - α * (1 - pd)) +
        R * K * β * volW * α / ((1 - α) * (1 - α * (1 - pd))) := by
    have hne : pd ≠ 0 := hpd.1.ne'; field_simp [hne, h1α.ne', h1q.ne']; ring
  exact hsum_eq ▸ hg1.add hg2

/-- Step-`i` discounted expected reward upper bound under `poissonBDGKernel`. -/
theorem lintegral_stepReward_poissonBDGKernel_le {W : Set Plane} (hW : IsCompact W)
    {K : ℝ} (hK : 0 < K) {R : ℝ} (hR : 0 ≤ R) {lam : ℝ} (hlam : 0 < lam)
    {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 ≤ β)
    (ν : Measure (Mark K)) [IsProbabilityMeasure ν] {α : ℝ} (hα₀ : 0 ≤ α)
    (ϕ : RandPolicy (SimpleMarkedPattern.actions hW)) (x : SimpleMarkedPattern W K) (i : ℕ) :
    ∫⁻ ω, ennrealStepReward (markReward hW R) α i (ω i)
        ∂trajLaw (poissonBDGKernel hW hK hlam hpd β ν) ϕ x ≤
      ENNReal.ofReal (stepBoundTerm K R pd β (volume.real W) α x.card i) := by
  have hpt : ∀ ω : ℕ → SimpleMarkedPattern W K × SimpleMarkedPattern W K,
      ennrealStepReward (markReward hW R) α i (ω i) ≤
        ENNReal.ofReal (R * K * α ^ i) * ((ω i).1.card : ℝ≥0∞) := fun ω ↦ by
    rw [ennrealStepReward_def, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hR hK.le) (pow_nonneg hα₀ i))]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      (markReward_le_mul_card hW hR (ω i).1 (ω i).2) (pow_nonneg hα₀ i)).trans_eq (by ring))
  have hu_m : Measurable fun ω : ℕ → SimpleMarkedPattern W K × SimpleMarkedPattern W K ↦
      ((ω i).1.card : ℝ≥0∞) :=
    ((Measurable.of_discrete (f := Nat.cast)).comp SimpleMarkedPattern.measurable_card).comp
      (measurable_fst.comp (measurable_pi_apply i))
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul _ hu_m]
  refine (mul_le_mul_of_nonneg_left
    (lintegral_card_trajLaw_poissonBDGKernel_le hW hK hlam hpd hβ ν ϕ x i) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hR hK.le) (pow_nonneg hα₀ i)),
    (stepBoundTerm_eq_and_nonneg hK hR hpd hβ measureReal_nonneg hα₀ x.card i).1]

/-- Explicit `ℝ≥0∞` upper bound on `ennrealPolicyValue` for `poissonBDGKernel`. -/
theorem poissonEnnrealPolicyValue_le {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {R : ℝ} (hR : 0 ≤ R) {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    {β : ℝ} (hβ : 0 ≤ β) (ν : Measure (Mark K)) [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (ϕ : RandPolicy (SimpleMarkedPattern.actions hW)) (x : SimpleMarkedPattern W K) :
    ennrealPolicyValue (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α ϕ x ≤
      ENNReal.ofReal (R * K * (x.card : ℝ) / (1 - α * (1 - pd)) +
        R * K * β * volume.real W * α / ((1 - α) * (1 - α * (1 - pd)))) := by
  have hhas := hasSum_stepBoundTerm (K := K) (R := R) (β := β) (volW := volume.real W)
    hpd hα₀ hα₁ x.card
  rw [ennrealPolicyValue_eq_tsum_lintegral _ (measurable_markReward hW R) α ϕ x]
  refine (tsum_le_tsum fun i ↦
    lintegral_stepReward_poissonBDGKernel_le hW hK hR hlam hpd hβ ν hα₀ ϕ x i).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun i ↦ (stepBoundTerm_eq_and_nonneg hK hR hpd hβ measureReal_nonneg hα₀ x.card i).2)
    hhas.summable, hhas.tsum_eq]

/-- Finiteness of `ennrealPolicyValue` for `0 ≤ α < 1` and `R > 0`. -/
theorem poissonEnnrealPolicyValue_lt_top {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    {β : ℝ} (hβ : 0 < β) {ν : Measure (Mark K)} [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (ϕ : RandPolicy (SimpleMarkedPattern.actions hW)) (x : SimpleMarkedPattern W K) :
    ennrealPolicyValue (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α ϕ x < ⊤ :=
  (poissonEnnrealPolicyValue_le hW hK hR.le hlam hpd hβ.le ν hα₀ hα₁ ϕ x).trans_lt
    ENNReal.ofReal_lt_top

/-- Uniform finiteness of `ennrealOptValue` for `0 ≤ α < 1`. -/
theorem poissonEnnrealOptValue_lt_top {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    {β : ℝ} (hβ : 0 < β) {ν : Measure (Mark K)} [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x : SimpleMarkedPattern W K) :
    ennrealOptValue (feasibleActions := SimpleMarkedPattern.actions hW)
      (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α x < ⊤ := by
  rw [ennrealOptValue_def]
  exact (iSup_le fun ϕ ↦ poissonEnnrealPolicyValue_le hW hK hR.le hlam hpd hβ.le ν hα₀ hα₁ ϕ x
    ).trans_lt ENNReal.ofReal_lt_top

/-- Explicit real-valued upper bound on `optValue` for `poissonBDGKernel`. -/
theorem poissonOptValue_le {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    {β : ℝ} (hβ : 0 < β) {ν : Measure (Mark K)} [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x : SimpleMarkedPattern W K) :
    optValue (feasibleActions := SimpleMarkedPattern.actions hW)
        (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α x ≤
      R * K * (x.card : ℝ) / (1 - α * (1 - pd)) +
        R * K * β * volume.real W * α / ((1 - α) * (1 - α * (1 - pd))) := by
  have hrhs_nn := (hasSum_stepBoundTerm (K := K) (R := R) (β := β) (volW := volume.real W)
    hpd hα₀ hα₁ x.card).nonneg fun i ↦
      (stepBoundTerm_eq_and_nonneg hK hR.le hpd hβ.le measureReal_nonneg hα₀ x.card i).2
  rw [optValue_def, ennrealOptValue_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (iSup_le fun ϕ ↦ poissonEnnrealPolicyValue_le hW hK hR.le hlam hpd hβ.le ν hα₀ hα₁ ϕ x)
    ).trans_eq (ENNReal.toReal_ofReal hrhs_nn)

/-- Explicit real-valued upper bound on `policyValue` for `poissonBDGKernel`. -/
theorem poissonPolicyValue_le {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    {β : ℝ} (hβ : 0 < β) {ν : Measure (Mark K)} [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (ϕ : RandPolicy (SimpleMarkedPattern.actions hW)) (x : SimpleMarkedPattern W K) :
    policyValue (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α ϕ x ≤
      R * K * (x.card : ℝ) / (1 - α * (1 - pd)) +
        R * K * β * volume.real W * α / ((1 - α) * (1 - α * (1 - pd))) :=
  (policyValue_le_optValue _ _ _ ϕ (poissonEnnrealOptValue_lt_top hW hK hR hlam hpd hβ hα₀ hα₁ x)
    ).trans (poissonOptValue_le hW hK hR hlam hpd hβ hα₀ hα₁ x)


end Papers.arxiv_2309_03752
