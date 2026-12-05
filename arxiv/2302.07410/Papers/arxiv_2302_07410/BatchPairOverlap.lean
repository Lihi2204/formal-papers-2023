module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio D Palomo, Jamol Pender, "Overlap
   Times in the $GI^B/GI/\infty$ Queue", arXiv:2302.07410, https://arxiv.org/abs/2302.07410v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07410/README.md.
-/

public import Papers.arxiv_2302_07410.BatchOrderStats
public import Papers.arxiv_2302_07410.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Pairwise Batch Overlap Tail Distributions in $GI^B/GI/\infty$

This module formalizes the tail distributions of the pairwise batch overlap time $O_{n,n+k}$
for batches separated by $k \ge 1$ arrival epochs under both the last-of-each-batch-to-leave
and first-of-each-batch-to-leave definitions, together with their specializations to
$M^B/M/\infty$ and $GI^B/D/\infty$.

## Main declarations

- `Papers.arxiv_2302_07410.probReal_batchLastOverlap_gt`,
  `Papers.arxiv_2302_07410.probReal_batchLastOverlap_gt_of_withDensity`:
  `Theorem \ref{ssdist_max_gen}` (`main.tex:219-238`, equation (11)) for last-of-each-batch-to-leave
  overlap in $GI^B/GI/\infty$.
- `Papers.arxiv_2302_07410.probReal_batchLastOverlap_gt_expMeasure`:
  `Corollary \ref{ssdist_max}` (`main.tex:260-277`, equation (12)) for last-of-each-batch-to-leave
  overlap in $M^B/M/\infty$.
- `Papers.arxiv_2302_07410.probReal_batchLastOverlap_gt_dirac`,
  `Papers.arxiv_2302_07410.probReal_batchLastOverlap_gt_dirac_of_nullSingleton`:
  `Corollary \ref{ssdist_max_det}` (`main.tex:281-296`, equation (13)) for
  last-of-each-batch-to-leave overlap in $GI^B/D/\infty$.
- `Papers.arxiv_2302_07410.probReal_batchFirstOverlap_gt`,
  `Papers.arxiv_2302_07410.probReal_batchFirstOverlap_gt_of_withDensity`:
  `Theorem \ref{ssdist_min_gen}` (`main.tex:309-329`, equation (16)) for
  first-of-each-batch-to-leave overlap in $GI^B/GI/\infty$.
- `Papers.arxiv_2302_07410.probReal_batchFirstOverlap_gt_expMeasure`:
  `Corollary \ref{ssdist_min}` (`main.tex:351-371`, equation (17)) for first-of-each-batch-to-leave
  overlap in $M^B/M/\infty$.

## Source correspondence

Corresponds to Section  (`main.tex:219-371`, equations (11)–(13) and
(16)–(17)) of `main.tex` (`arXiv:2302.07410`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2302_07410

/-! ### 1. Private Independence, Disintegration, and Support Helpers -/

section Helpers

private lemma indepFun_const_unit {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} : IndepFun X (fun _ : Ω ↦ ()) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  rcases Set.eq_empty_or_nonempty t with rfl | ⟨⟨⟩, ht⟩
  · simp
  · have ht_univ : t = Set.univ := by ext ⟨⟩; simp [ht]
    subst ht_univ
    simp

private lemma indepFun_prodMk_of_indep {Ω α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y₁ : Ω → β₁} {Y₂ : Ω → β₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hXY : IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) P)
    (hX : IndepFun X₁ X₂ P) (hY : IndepFun Y₁ Y₂ P) :
    IndepFun (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) P := by
  have hX_law := (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hX₁.aemeasurable)
    (hasLaw_map hX₂.aemeasurable)).mp hX
  have hY_law := (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hY₁.aemeasurable)
    (hasLaw_map hY₂.aemeasurable)).mp hY
  have hXY_law := (indepFun_iff_hasLaw_prodMk_prod hX_law hY_law).mp hXY
  let swap : (α₁ × α₂) × (β₁ × β₂) → (α₁ × β₁) × (α₂ × β₂) :=
    fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hswap_meas : Measurable swap := by fun_prop
  have hswap_law : HasLaw (fun ω ↦ ((X₁ ω, Y₁ ω), (X₂ ω, Y₂ ω)))
      ((((P.map X₁).prod (P.map X₂)).prod ((P.map Y₁).prod (P.map Y₂))).map swap) P :=
    HasLaw.fun_comp ⟨hswap_meas.aemeasurable, rfl⟩ hXY_law
  have hprod_eq :
      (((P.map X₁).prod (P.map X₂)).prod ((P.map Y₁).prod (P.map Y₂))).map swap =
        ((P.map X₁).prod (P.map Y₁)).prod ((P.map X₂).prod (P.map Y₂)) := by
    refine (Measure.prod_eq
      (μν := (((P.map X₁).prod (P.map X₂)).prod ((P.map Y₁).prod (P.map Y₂))).map swap)
      fun U V hU hV ↦ ?_).symm
    rw [Measure.map_apply hswap_meas (hU.prod hV)]
    have hpre : swap ⁻¹' (U ×ˢ V) =
        {p : (α₁ × α₂) × (β₁ × β₂) | (p.1.1, p.2.1) ∈ U ∧ (p.1.2, p.2.2) ∈ V} := rfl
    have hpre_meas : MeasurableSet
        {p : (α₁ × α₂) × (β₁ × β₂) | (p.1.1, p.2.1) ∈ U ∧ (p.1.2, p.2.2) ∈ V} :=
      hswap_meas (hU.prod hV)
    rw [hpre, Measure.prod_apply hpre_meas]
    have hinner : ∀ x : α₁ × α₂,
        ((P.map Y₁).prod (P.map Y₂))
          (Prod.mk x ⁻¹' {p : (α₁ × α₂) × (β₁ × β₂) | (p.1.1, p.2.1) ∈ U ∧ (p.1.2, p.2.2) ∈ V}) =
          (P.map Y₁) (Prod.mk x.1 ⁻¹' U) * (P.map Y₂) (Prod.mk x.2 ⁻¹' V) := fun x ↦ by
      have hset : Prod.mk x ⁻¹'
          {p : (α₁ × α₂) × (β₁ × β₂) | (p.1.1, p.2.1) ∈ U ∧ (p.1.2, p.2.2) ∈ V} =
          (Prod.mk x.1 ⁻¹' U) ×ˢ (Prod.mk x.2 ⁻¹' V) := rfl
      rw [hset, Measure.prod_prod]
    simp_rw [hinner]
    rw [lintegral_prod_mul (measurable_measure_prodMk_left hU).aemeasurable
      (measurable_measure_prodMk_left hV).aemeasurable,
      Measure.prod_apply hU, Measure.prod_apply hV]
  rw [hprod_eq] at hswap_law
  have h1_law : HasLaw (fun ω ↦ (X₁ ω, Y₁ ω)) ((P.map X₁).prod (P.map Y₁)) P := by
    refine ⟨(hX₁.prodMk hY₁).aemeasurable, ?_⟩
    have hfst := congr_arg (Measure.map Prod.fst) hswap_law.map_eq
    rwa [Measure.map_map measurable_fst ((hX₁.prodMk hY₁).prodMk (hX₂.prodMk hY₂)),
      Measure.map_fst_prod, measure_univ, one_smul] at hfst
  have h2_law : HasLaw (fun ω ↦ (X₂ ω, Y₂ ω)) ((P.map X₂).prod (P.map Y₂)) P := by
    refine ⟨(hX₂.prodMk hY₂).aemeasurable, ?_⟩
    have hsnd := congr_arg (Measure.map Prod.snd) hswap_law.map_eq
    rwa [Measure.map_map measurable_snd ((hX₁.prodMk hY₁).prodMk (hX₂.prodMk hY₂)),
      Measure.map_snd_prod, measure_univ, one_smul] at hsnd
  exact (indepFun_iff_hasLaw_prodMk_prod h1_law h2_law).mpr hswap_law

private lemma iIndepFun_service_row {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μA μS : Measure ℝ} {μB : Measure ℕ} {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    {B : ℕ → Ω → ℕ} (hq : IsGIBInfQueue μA μS μB ξ S B P) (n : ℕ) :
    iIndepFun (S n) P :=
  hq.iIndepFun_service.precomp (g := Prod.mk n) (Prod.mk_right_injective n)

private lemma indepFun_service_rows {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μA μS : Measure ℝ} {μB : Measure ℕ} {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    {B : ℕ → Ω → ℕ} (hq : IsGIBInfQueue μA μS μB ξ S B P) {n m : ℕ} (hnm : n ≠ m) :
    IndepFun (fun ω j ↦ S n j ω) (fun ω j ↦ S m j ω) P := by
  let S₁ : Set (ℕ × ℕ) := {p | p.1 = n}
  let S₂ : Set (ℕ × ℕ) := {p | p.1 = m}
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    exact hnm (hp₁.symm.trans hp₂)
  have hind := hq.iIndepFun_service.indepFun_set S₁ S₂ hdisj
    (fun p ↦ hq.measurable_service p.1 p.2)
  exact hind.comp
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨(n, j), rfl⟩ : S₁))
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨(m, j), rfl⟩ : S₂))

private lemma indepFun_service_row_batch {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μA μS : Measure ℝ} {μB : Measure ℕ} {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    {B : ℕ → Ω → ℕ} (hq : IsGIBInfQueue μA μS μB ξ S B P) (n : ℕ) :
    IndepFun (fun ω j ↦ S n j ω) (B n) P :=
  hq.indepFun_processes.symm.comp
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (n, j))
    ((measurable_pi_apply n).comp measurable_snd)

private lemma queue_batches_and_interarrival_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μA μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ}
    (hq : IsGIBInfQueue μA μS μB ξ S B P) {n k : ℕ} (hk : 0 < k) :
    IndepFun (fun ω ↦ ((fun j ↦ S n j ω, B n ω), arrivalTime ξ (n + k) ω - arrivalTime ξ n ω))
      (fun ω ↦ (fun j ↦ S (n + k) j ω, B (n + k) ω)) P ∧
    IndepFun (fun ω ↦ arrivalTime ξ (n + k) ω - arrivalTime ξ n ω)
      (fun ω ↦ (fun j ↦ S n j ω, B n ω)) P := by
  have hne : n ≠ n + k := by omega
  have hξ_all_meas : Measurable (fun ω m ↦ ξ m ω) :=
    measurable_pi_iff.mpr hq.measurable_interarrival
  have hB_all_meas : Measurable (fun ω m ↦ B m ω) :=
    measurable_pi_iff.mpr hq.measurable_batch
  have hS_all_meas : Measurable (fun ω (p : ℕ × ℕ) ↦ S p.1 p.2 ω) :=
    measurable_pi_iff.mpr fun p ↦ hq.measurable_service p.1 p.2
  have hSn_meas : Measurable (fun ω j ↦ S n j ω) :=
    measurable_pi_iff.mpr (hq.measurable_service n)
  have hSm_meas : Measurable (fun ω j ↦ S (n + k) j ω) :=
    measurable_pi_iff.mpr (hq.measurable_service (n + k))
  have hBn_meas : Measurable (B n) := hq.measurable_batch n
  have hBm_meas : Measurable (B (n + k)) := hq.measurable_batch (n + k)
  let ΔA : Ω → ℝ := fun ω ↦ arrivalTime ξ (n + k) ω - arrivalTime ξ n ω
  have hΔA_meas : Measurable ΔA :=
    (measurable_arrivalTime hq.measurable_interarrival (n + k)).sub
      (measurable_arrivalTime hq.measurable_interarrival n)
  let φΔ : (ℕ → ℝ) → ℝ := fun x ↦ (∑ i ∈ Finset.range (n + k), x i) - ∑ i ∈ Finset.range n, x i
  have hφΔ_meas : Measurable φΔ :=
    (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).sub
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  have hΔA_eq : ΔA = φΔ ∘ fun ω m ↦ ξ m ω := by
    ext ω
    simp [ΔA, φΔ, arrivalTime_def]
  have hξS_B : IndepFun (fun ω ↦ (fun m ↦ ξ m ω, fun p : ℕ × ℕ ↦ S p.1 p.2 ω))
      (fun ω m ↦ B m ω) P := by
    have hstep := indepFun_prodMk_of_indep hξ_all_meas hB_all_meas hS_all_meas measurable_const
      (hq.indepFun_processes.comp measurable_id (measurable_id.prodMk measurable_const))
      hq.indepFun_interarrival_batch indepFun_const_unit
    exact hstep.comp measurable_id measurable_fst
  have hξ_SB : IndepFun (fun ω m ↦ ξ m ω)
      (fun ω ↦ (fun p : ℕ × ℕ ↦ S p.1 p.2 ω, fun m ↦ B m ω)) P := by
    have hstep := indepFun_prodMk_of_indep hξ_all_meas hS_all_meas measurable_const hB_all_meas
      (hξS_B.comp measurable_id (measurable_const.prodMk measurable_id))
      (hq.indepFun_processes.comp measurable_fst measurable_id)
      indepFun_const_unit.symm
    exact hstep.comp measurable_fst measurable_id
  have hS_pair_indep : IndepFun (fun ω ↦ (fun j ↦ S n j ω, fun j ↦ S (n + k) j ω))
      (fun ω ↦ (B n ω, B (n + k) ω)) P :=
    hq.indepFun_processes.symm.comp
      ((measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (n, j)).prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (n + k, j)))
      (((measurable_pi_apply n).comp measurable_snd).prodMk
        ((measurable_pi_apply (n + k)).comp measurable_snd))
  have hSB_indep : IndepFun (fun ω ↦ (fun j ↦ S n j ω, B n ω))
      (fun ω ↦ (fun j ↦ S (n + k) j ω, B (n + k) ω)) P :=
    indepFun_prodMk_of_indep hSn_meas hSm_meas hBn_meas hBm_meas hS_pair_indep
      (indepFun_service_rows hq hne) (hq.iIndepFun_batch.indepFun hne)
  have hΔA_SB : IndepFun ΔA
      (fun ω ↦ ((fun j ↦ S n j ω, B n ω), (fun j ↦ S (n + k) j ω, B (n + k) ω))) P := by
    rw [hΔA_eq]
    exact hξ_SB.comp hφΔ_meas
      ((((measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (n, j)).comp measurable_fst).prodMk
        ((measurable_pi_apply n).comp measurable_snd)).prodMk
       (((measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (n + k, j)).comp measurable_fst).prodMk
        ((measurable_pi_apply (n + k)).comp measurable_snd)))
  refine ⟨?_, hΔA_SB.comp measurable_id measurable_fst⟩
  have hleft := indepFun_prodMk_of_indep
    (hSn_meas.prodMk hBn_meas) (hSm_meas.prodMk hBm_meas) hΔA_meas measurable_const
    (hΔA_SB.symm.comp measurable_id (measurable_id.prodMk measurable_const))
    hSB_indep indepFun_const_unit
  exact hleft.comp measurable_id measurable_fst

private lemma hasLaw_arrivalTime_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μA μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ}
    (hq : IsGIBInfQueue μA μS μB ξ S B P) (n k : ℕ) :
    HasLaw (fun ω ↦ arrivalTime ξ (n + k) ω - arrivalTime ξ n ω) (μA.convolutionPower k) P := by
  have heq : (fun ω ↦ arrivalTime ξ (n + k) ω - arrivalTime ξ n ω) =
      ∑ i ∈ Finset.Ico n (n + k), ξ i := by
    ext ω
    simp [arrivalTime_add_sub_eq_sum]
  rw [heq]
  have hlaw := hq.iIndepFun_interarrival.hasLaw_finset_sum_convolutionPower
    hq.hasLaw_interarrival (Finset.Ico n (n + k))
  rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at hlaw

private lemma probReal_add_lt_of_indepFun {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝓧} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hX : Measurable X) (hY_law : HasLaw Y ν P)
    (hYX : IndepFun Y X P) {f : 𝓧 → ℝ} (hf : Measurable f) (t : ℝ) :
    P.real {ω | t + Y ω < f (X ω)} = ∫ x, P.real {ω | t + x < f (X ω)} ∂ν := by
  have hprod := (indepFun_iff_hasLaw_prodMk_prod hY_law (hasLaw_map hX.aemeasurable)).mp hYX
  let E : Set (ℝ × 𝓧) := {z | t + z.1 < f z.2}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt (measurable_const.add measurable_fst) (hf.comp measurable_snd)
  rw [hprod.measureReal_eq (p := fun z : ℝ × 𝓧 ↦ t + z.1 < f z.2) hE_meas,
    Measure.real, Measure.prod_apply hE_meas]
  have hsec : ∀ x : ℝ, (P.map X) (Prod.mk x ⁻¹' E) =
      ENNReal.ofReal (P.real {ω | t + x < f (X ω)}) := fun x ↦ by
    have hpre : Prod.mk x ⁻¹' E = {u : 𝓧 | t + x < f u} := rfl
    rw [hpre, Measure.map_apply hX (measurableSet_lt measurable_const hf), Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top P _)]
    rfl
  simp_rw [hsec]
  have hm_sec : Measurable fun x : ℝ ↦ P.real {ω | t + x < f (X ω)} := by
    have heq : (fun x : ℝ ↦ P.real {ω | t + x < f (X ω)}) =
        fun x : ℝ ↦ ((P.map X) (Prod.mk x ⁻¹' E)).toReal := by
      ext x
      rw [hsec x, ENNReal.toReal_ofReal measureReal_nonneg]
    rw [heq]
    exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hE_meas)
  have hint_sec : Integrable (fun x : ℝ ↦ P.real {ω | t + x < f (X ω)}) ν := by
    refine Integrable.of_bound hm_sec.aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sec
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

private lemma integrable_pow_add_prod {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ u, 0 ≤ g u) (hg_le : ∀ u, g u ≤ 1)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (μB : Measure ℕ) [IsFiniteMeasure μB] (t : ℝ) :
    Integrable (fun z : ℝ × ℕ ↦ (g (t + z.1)) ^ z.2) (ν.prod μB) := by
  have hm_pair : Measurable (fun z : ℝ × ℕ ↦ (g (t + z.1)) ^ z.2) :=
    (hg_meas.comp (measurable_const.add measurable_fst)).pow measurable_snd
  refine Integrable.of_bound hm_pair.aestronglyMeasurable 1 ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hg_nn _) _)]
  exact pow_le_one₀ (hg_nn _) (hg_le _)

private lemma ae_nonneg_convolutionPower_expMeasure {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    ∀ᵐ x ∂((expMeasure lam).convolutionPower k), 0 ≤ x := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hlaw := Measure.hasLaw_sum_pi_convolutionPower (expMeasure lam) k
  have hle_m : Measurable (fun x : ℝ ↦ 0 ≤ x) :=
    (measurableSet_Ici (a := (0 : ℝ))).mem
  refine (hlaw.ae_iff (p := fun x : ℝ ↦ 0 ≤ x) hle_m).mp ?_
  have hall : ∀ i : Fin k, ∀ᵐ x : Fin k → ℝ ∂(Measure.pi fun _ : Fin k ↦ expMeasure lam),
      0 < x i := by
    intro i
    have hmap : (Measure.pi fun _ : Fin k ↦ expMeasure lam).map (Function.eval i) =
        expMeasure lam := by
      rw [Measure.pi_map_eval (fun _ : Fin k ↦ expMeasure lam) i]
      simp
    have hlt_m : Measurable (fun y : ℝ ↦ 0 < y) :=
      (measurableSet_Ioi (a := (0 : ℝ))).mem
    have hev : (∀ᵐ x : Fin k → ℝ ∂(Measure.pi fun _ : Fin k ↦ expMeasure lam), 0 < x i) ↔
        ∀ᵐ y : ℝ ∂((Measure.pi fun _ : Fin k ↦ expMeasure lam).map (Function.eval i)),
          0 < y :=
      HasLaw.ae_iff ⟨(measurable_pi_apply i).aemeasurable, rfl⟩ hlt_m
    rw [hev, hmap]
    exact TauCeti.Probability.ae_pos_expMeasure lam
  rw [← ae_all_iff] at hall
  filter_upwards [hall] with x hx
  exact Finset.sum_nonneg fun i _ ↦ le_of_lt (hx i)

private lemma ae_nonneg_convolutionPower_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μA : Measure ℝ} {ξ : ℕ → Ω → ℝ}
    (hξ_law : ∀ i, HasLaw (ξ i) μA P)
    (hξ_indep : iIndepFun ξ P) (hξ_nn : ∀ i ω, 0 ≤ ξ i ω) (k : ℕ) :
    ∀ᵐ x ∂(μA.convolutionPower k), 0 ≤ x := by
  have hlaw := hξ_indep.hasLaw_finset_sum_convolutionPower hξ_law (Finset.range k)
  rw [Finset.card_range] at hlaw
  have hle_m : Measurable (fun x : ℝ ↦ 0 ≤ x) :=
    (measurableSet_Ici (a := (0 : ℝ))).mem
  refine (hlaw.ae_iff (p := fun x : ℝ ↦ 0 ≤ x) hle_m).mp ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Finset.sum_apply]
  exact Finset.sum_nonneg fun i _ ↦ hξ_nn i ω

private lemma nullSingletonClass_convolutionPower_of_pos {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {k : ℕ} (hk : 0 < k) :
    NullSingletonClass (μ.convolutionPower k) := by
  rcases Nat.exists_eq_succ_of_ne_zero hk.ne' with ⟨m, rfl⟩
  rw [Measure.convolutionPower_succ']
  refine ⟨fun c ↦ ?_⟩
  rw [← lintegral_indicator_one (measurableSet_singleton c)]
  have hconv_apply : ∫⁻ a, ({c} : Set ℝ).indicator 1 a ∂(μ ∗ μ.convolutionPower m) =
      ∫⁻ x, ∫⁻ y, ({c} : Set ℝ).indicator 1 (x + y) ∂(μ.convolutionPower m) ∂μ :=
    Measure.lintegral_conv (measurable_const.indicator (measurableSet_singleton c))
  rw [hconv_apply, lintegral_lintegral_swap]
  · have hinner : ∀ y : ℝ, ∫⁻ x, ({c} : Set ℝ).indicator 1 (x + y) ∂μ = 0 := by
      intro y
      have : ∫⁻ x, ({c} : Set ℝ).indicator 1 (x + y) ∂μ =
          ∫⁻ x, ({c - y} : Set ℝ).indicator 1 x ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
        by_cases h : x + y = c
        · have hx : x = c - y := by linarith
          rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h', ite_eq_left_iff.mpr fun h' ↦ absurd hx h']
        · have hx : x ≠ c - y := by intro h'; exact h (by linarith)
          rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h,
            ite_eq_right_iff.mpr fun h' ↦ absurd h' hx]
      rw [this, lintegral_indicator_one (measurableSet_singleton (c - y)), measure_singleton]
    simp_rw [hinner]
    exact lintegral_zero
  · exact ((measurable_const.indicator (measurableSet_singleton c)).comp
      measurable_add).aemeasurable

private lemma probReal_batchStatPairOverlap_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μA μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ}
    (hq : IsGIBInfQueue μA μS μB ξ S B P)
    {stat : (ℕ → Ω → ℝ) → (Ω → ℕ) → Ω → ℝ} {fStat : (ℕ → ℝ) × ℕ → ℝ}
    (hfStat_meas : Measurable fStat)
    (hfStat_eq : ∀ (X : ℕ → Ω → ℝ) (C : Ω → ℕ) ω, fStat (fun j ↦ X j ω, C ω) = stat X C ω)
    (hstat_nn : ∀ m ω, 0 ≤ stat (S m) (B m) ω)
    {φ : ℝ → ℝ} (hstat_tail : ∀ m u, P.real {ω | u < stat (S m) (B m) ω} = φ u)
    {n k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < pairOverlap (arrivalTime ξ n) (stat (S n) (B n))
      (arrivalTime ξ (n + k)) (stat (S (n + k)) (B (n + k))) ω} =
      (∫ x, φ (t + x) ∂(μA.convolutionPower k)) * φ t := by
  have : IsProbabilityMeasure μA := (hq.hasLaw_interarrival 0).isProbabilityMeasure_iff.mp ‹_›
  let ΔA : Ω → ℝ := fun ω ↦ arrivalTime ξ (n + k) ω - arrivalTime ξ n ω
  have hevent : {ω | t < pairOverlap (arrivalTime ξ n) (stat (S n) (B n))
      (arrivalTime ξ (n + k)) (stat (S (n + k)) (B (n + k))) ω} =
      (fun ω ↦ stat (S n) (B n) ω - ΔA ω) ⁻¹' Set.Ioi t ∩
        (stat (S (n + k)) (B (n + k))) ⁻¹' Set.Ioi t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
    rw [pairOverlap_gt_iff ht (hstat_nn (n + k) ω)]
    exact and_congr_left fun _ ↦ lt_sub_iff_add_lt.symm
  obtain ⟨hind_pair, hind_ΔA⟩ := queue_batches_and_interarrival_indep hq (n := n) hk
  have hind_events : IndepFun
      (fun ω ↦ stat (S n) (B n) ω - ΔA ω)
      (stat (S (n + k)) (B (n + k))) P := by
    have hcomp := hind_pair.comp
      ((hfStat_meas.comp measurable_fst).sub measurable_snd) hfStat_meas
    have h1 : (fun ω ↦ stat (S n) (B n) ω - ΔA ω) =
        ((fun z : ((ℕ → ℝ) × ℕ) × ℝ ↦ fStat z.1 - z.2) ∘
          fun ω ↦ ((fun j ↦ S n j ω, B n ω), ΔA ω)) := by
      ext ω
      simp [hfStat_eq]
    have h2 : stat (S (n + k)) (B (n + k)) =
        (fStat ∘ fun ω ↦ (fun j ↦ S (n + k) j ω, B (n + k) ω)) := by
      ext ω
      simp [hfStat_eq]
    rw [h1, h2]
    exact hcomp
  have hset1 : (fun ω ↦ stat (S n) (B n) ω - ΔA ω) ⁻¹' Set.Ioi t =
      {ω | t + ΔA ω < stat (S n) (B n) ω} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
    exact lt_sub_iff_add_lt
  have hinter := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_events)
    (Set.Ioi t) (Set.Ioi t) measurableSet_Ioi measurableSet_Ioi
  rw [hevent]
  simp only [Measure.real, hinter, ENNReal.toReal_mul]
  rw [hset1]
  change P.real {ω | t + ΔA ω < stat (S n) (B n) ω} *
    P.real {ω | t < stat (S (n + k)) (B (n + k)) ω} = _
  have hfactor1 : P.real {ω | t + ΔA ω < stat (S n) (B n) ω} =
      ∫ x, φ (t + x) ∂(μA.convolutionPower k) := by
    have hSn_meas : Measurable (fun ω j ↦ S n j ω) :=
      measurable_pi_iff.mpr (hq.measurable_service n)
    have hdis := probReal_add_lt_of_indepFun (hSn_meas.prodMk (hq.measurable_batch n))
      (hasLaw_arrivalTime_sub hq n k) hind_ΔA hfStat_meas t
    have hsub_eq : {ω | t + ΔA ω < stat (S n) (B n) ω} =
        {ω | t + ΔA ω < fStat (fun j ↦ S n j ω, B n ω)} := by
      ext ω
      simp [hfStat_eq]
    rw [hsub_eq, hdis]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hx_set : {ω | t + x < fStat (fun j ↦ S n j ω, B n ω)} =
        {ω | t + x < stat (S n) (B n) ω} := by
      ext ω
      simp [hfStat_eq]
    rw [hx_set, hstat_tail n (t + x)]
  rw [hfactor1, hstat_tail (n + k) t]

end Helpers

/-! ### 2. Last of Each Batch to Leave (`Theorem \ref{ssdist_max_gen}` and Corollaries) -/

section LastOfBatch

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Tail distribution of the pairwise overlap time $O_{n,n+k}$ under the last-of-each-batch-to-leave
rule in the $GI^B/GI/\infty$ queue (`Theorem \ref{ssdist_max_gen}`, equation (11),
`main.tex:219-238`). -/
theorem probReal_batchLastOverlap_gt {μA μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ}
    (hq : IsGIBInfQueue μA μS μB ξ S B P) {n k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < batchLastOverlap (arrivalTime ξ n) (S n) (B n)
      (arrivalTime ξ (n + k)) (S (n + k)) (B (n + k)) ω} =
      (1 - ∫ x, (∫ b, (cdf μS (t + x)) ^ b ∂μB) ∂(μA.convolutionPower k)) *
        (1 - ∫ b, (cdf μS t) ^ b ∂μB) := by
  have : IsProbabilityMeasure μA := (hq.hasLaw_interarrival 0).isProbabilityMeasure_iff.mp ‹_›
  have : IsProbabilityMeasure μS := (hq.hasLaw_service 0 0).isProbabilityMeasure_iff.mp ‹_›
  have : IsProbabilityMeasure μB := (hq.hasLaw_batch n).isProbabilityMeasure_iff.mp ‹_›
  let fMax : (ℕ → ℝ) × ℕ → ℝ := batchMax (fun j z ↦ z.1 j) Prod.snd
  have hfMax_meas : Measurable fMax :=
    measurable_batchMax (fun j ↦ (measurable_pi_apply j).comp measurable_fst) measurable_snd
  have hfMax_eq : ∀ (X : ℕ → Ω → ℝ) (C : Ω → ℕ) ω,
      fMax (fun j ↦ X j ω, C ω) = batchMax X C ω := fun X C ω ↦ by
    simp only [fMax, batchMax_def]
  have hstat_nn : ∀ m ω, 0 ≤ batchMax (S m) (B m) ω := fun m ω ↦
    batchMax_nonneg fun j ↦ hq.service_nonneg m j ω
  have hstat_tail : ∀ m u, P.real {ω | u < batchMax (S m) (B m) ω} =
      1 - ∫ b, (cdf μS u) ^ b ∂μB := fun m u ↦
    probReal_batchMax_gt_eq_integral (hq.measurable_service m) (hq.measurable_batch m)
      (hq.hasLaw_service m) (hq.hasLaw_batch m) (iIndepFun_service_row hq m)
      (indepFun_service_row_batch hq m) (hq.batch_pos m) u
  simp_rw [batchLastOverlap_def]
  rw [probReal_batchStatPairOverlap_gt hq hfMax_meas hfMax_eq hstat_nn hstat_tail hk ht]
  have hint_prod := integrable_pow_add_prod (monotone_cdf μS).measurable (cdf_nonneg μS)
    (cdf_le_one μS) (μA.convolutionPower k) μB t
  rw [integral_sub (integrable_const 1) hint_prod.integral_prod_left, integral_const,
    probReal_univ, one_smul]

/-- Density-integral form of `Theorem \ref{ssdist_max_gen}` (`main.tex:233`) when the $k$-fold
inter-arrival convolution has density $h_k$ on $(0, \infty)$. -/
theorem probReal_batchLastOverlap_gt_of_withDensity {μA μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ}
    (hq : IsGIBInfQueue μA μS μB ξ S B P) {n k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t)
    {h_k : ℝ → ℝ}
    (hconv : μA.convolutionPower k =
      (volume.restrict (Set.Ioi 0)).withDensity fun x ↦ ENNReal.ofReal (h_k x))
    (hh_meas : AEMeasurable h_k (volume.restrict (Set.Ioi 0)))
    (hh_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] h_k) :
    P.real {ω | t < batchLastOverlap (arrivalTime ξ n) (S n) (B n)
      (arrivalTime ξ (n + k)) (S (n + k)) (B (n + k)) ω} =
      (1 - ∫ x in Set.Ioi 0, h_k x * (∫ b, (cdf μS (t + x)) ^ b ∂μB)) *
        (1 - ∫ b, (cdf μS t) ^ b ∂μB) := by
  rw [probReal_batchLastOverlap_gt hq hk ht, hconv,
    TauCeti.Probability.integral_withDensity_ofReal hh_meas hh_nn]
  simp only [smul_eq_mul]

/-- Tail distribution of the pairwise overlap time $O_{n,n+k}$ under the last-of-each-batch-to-leave
rule in the $M^B/M/\infty$ queue (`Corollary \ref{ssdist_max}`, equation (12),
`main.tex:260-277`). -/
theorem probReal_batchLastOverlap_gt_expMeasure {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ}
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hq : IsGIBInfQueue (expMeasure lam) (expMeasure mu) μB ξ S B P)
    {n k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < batchLastOverlap (arrivalTime ξ n) (S n) (B n)
      (arrivalTime ξ (n + k)) (S (n + k)) (B (n + k)) ω} =
      (1 - ∫ b, (∑ m ∈ Finset.range (b + 1),
        (b.choose m : ℝ) * (-1 : ℝ) ^ m * Real.exp (-(mu * t * m)) *
          (lam / (lam + mu * m)) ^ k) ∂μB) *
        (1 - ∫ b, (1 - Real.exp (-(mu * t))) ^ b ∂μB) := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  have : IsProbabilityMeasure μB := (hq.hasLaw_batch n).isProbabilityMeasure_iff.mp ‹_›
  rw [probReal_batchLastOverlap_gt hq hk ht]
  have hcdf_t : ∀ b : ℕ, (cdf (expMeasure mu) t) ^ b = (1 - Real.exp (-(mu * t))) ^ b := by
    intro b
    have hsurv := survivalFun_expMeasure_of_nonneg hmu ht
    rw [survivalFun_def, neg_mul] at hsurv
    have : cdf (expMeasure mu) t = 1 - Real.exp (-(mu * t)) := by linarith
    rw [this]
  simp_rw [hcdf_t]
  congr 2
  have hint_prod := integrable_pow_add_prod (monotone_cdf (expMeasure mu)).measurable
    (cdf_nonneg _) (cdf_le_one _) ((expMeasure lam).convolutionPower k) μB t
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
  dsimp only
  have hae :
      (fun x : ℝ ↦ (cdf (expMeasure mu) (t + x)) ^ b) =ᵐ[(expMeasure lam).convolutionPower k]
        fun x : ℝ ↦ ∑ m ∈ Finset.range (b + 1),
          (b.choose m : ℝ) * (-1 : ℝ) ^ m * Real.exp (-(mu * t * m)) *
            Real.exp (-((mu * (m : ℝ)) * x)) := by
    filter_upwards [ae_nonneg_convolutionPower_expMeasure hlam k] with x hx
    have htx : 0 ≤ t + x := add_nonneg ht hx
    have hsurv := survivalFun_expMeasure_of_nonneg hmu htx
    rw [survivalFun_def, neg_mul] at hsurv
    have hcdf_tx : cdf (expMeasure mu) (t + x) = 1 - Real.exp (-(mu * (t + x))) := by linarith
    rw [hcdf_tx]
    have hsub : (1 - Real.exp (-(mu * (t + x)))) ^ b =
        (-Real.exp (-(mu * (t + x))) + 1) ^ b := by ring
    rw [hsub, add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, mul_one, neg_pow, ← Real.exp_nat_mul]
    have hexp : Real.exp ((m : ℝ) * -(mu * (t + x))) =
        Real.exp (-(mu * t * m)) * Real.exp (-((mu * (m : ℝ)) * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  rw [integral_congr_ae hae, integral_finsetSum]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul,
      integral_exp_neg_mul_convolutionPower_expMeasure hlam
        (mul_nonneg hmu.le (Nat.cast_nonneg m)) k]
  · intro m _
    exact (integrable_exp_neg_mul_convolutionPower_expMeasure hlam
      (mul_nonneg hmu.le (Nat.cast_nonneg m)) k).const_mul _

/-- Tail distribution of the pairwise overlap time $O_{n,n+k}$ under the last-of-each-batch-to-leave
rule in the deterministic-service $GI^B/D/\infty$ queue (`Corollary \ref{ssdist_max_det}`,
equation (13), `main.tex:281-296`). -/
theorem probReal_batchLastOverlap_gt_dirac {μA : Measure ℝ}
    {μB : Measure ℕ} {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ}
    {Δ : ℝ} (hq : IsGIBInfQueue μA (Measure.dirac Δ) μB ξ S B P)
    {n k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < batchLastOverlap (arrivalTime ξ n) (S n) (B n)
      (arrivalTime ξ (n + k)) (S (n + k)) (B (n + k)) ω} =
      if t < Δ then (μA.convolutionPower k).real (Set.Iio (Δ - t)) else 0 := by
  have : IsProbabilityMeasure μA := (hq.hasLaw_interarrival 0).isProbabilityMeasure_iff.mp ‹_›
  have : IsProbabilityMeasure μB := (hq.hasLaw_batch n).isProbabilityMeasure_iff.mp ‹_›
  rw [probReal_batchLastOverlap_gt hq hk ht]
  have hB0 : ∀ᵐ b ∂μB, 1 ≤ b := by
    have hle_m : Measurable (fun b : ℕ ↦ 1 ≤ b) :=
      (measurableSet_Ici (a := (1 : ℕ))).mem
    refine ((hq.hasLaw_batch n).ae_iff (p := fun b : ℕ ↦ 1 ≤ b) hle_m).mp ?_
    exact Filter.Eventually.of_forall (hq.batch_pos n)
  have hcdf_u : ∀ u : ℝ, ∫ b, (cdf (Measure.dirac Δ) u) ^ b ∂μB = if Δ ≤ u then 1 else 0 := by
    intro u
    have hae : (fun b : ℕ ↦ (cdf (Measure.dirac Δ) u) ^ b) =ᵐ[μB]
        fun _ ↦ if Δ ≤ u then 1 else 0 := by
      filter_upwards [hB0] with b hb
      rw [TauCeti.Probability.cdf_dirac]
      split_ifs with hle
      · exact one_pow b
      · exact zero_pow (by omega)
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  rw [hcdf_u t]
  have hinner : (fun x : ℝ ↦ ∫ b, (cdf (Measure.dirac Δ) (t + x)) ^ b ∂μB) =
      (Set.Ici (Δ - t)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    rw [hcdf_u (t + x), Set.indicator_apply]
    simp only [Set.mem_Ici, sub_le_iff_le_add']
  rw [hinner, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one]
  have hcompl := measureReal_add_measureReal_compl (μ := μA.convolutionPower k)
    (measurableSet_Iio (a := Δ - t))
  rw [probReal_univ, Set.compl_Iio] at hcompl
  by_cases htΔ : t < Δ
  · have hnot : ¬ Δ ≤ t := not_le.mpr htΔ
    simp only [htΔ, hnot, ↓reduceIte]
    linarith
  · have hle : Δ ≤ t := not_lt.mp htΔ
    simp only [htΔ, hle, ↓reduceIte]
    ring

/-- Continuous inter-arrival specialization of `Corollary \ref{ssdist_max_det}` (`main.tex:284`)
expressing $\mathbb{P}(O_{n,n+k} > t) = F^{(k)}((\Delta - t)^+)$ via the cumulative distribution
function of the $k$-fold arrival convolution when $\mu_A$ has no atoms. -/
theorem probReal_batchLastOverlap_gt_dirac_of_nullSingleton {μA : Measure ℝ}
    [NullSingletonClass μA]
    {μB : Measure ℕ} {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ}
    {Δ : ℝ} (hq : IsGIBInfQueue μA (Measure.dirac Δ) μB ξ S B P)
    {n k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < batchLastOverlap (arrivalTime ξ n) (S n) (B n)
      (arrivalTime ξ (n + k)) (S (n + k)) (B (n + k)) ω} =
      cdf (μA.convolutionPower k) (max (Δ - t) 0) := by
  have : IsProbabilityMeasure μA := (hq.hasLaw_interarrival 0).isProbabilityMeasure_iff.mp ‹_›
  have : NullSingletonClass (μA.convolutionPower k) :=
    nullSingletonClass_convolutionPower_of_pos hk
  rw [probReal_batchLastOverlap_gt_dirac hq hk ht, cdf_eq_real]
  by_cases htΔ : t < Δ
  · have hpos : 0 ≤ Δ - t := by linarith
    simp only [htΔ, ↓reduceIte, max_eq_left hpos]
    have hsplit : Set.Iic (Δ - t) = Set.Iio (Δ - t) ∪ {Δ - t} := Set.Iio_union_right.symm
    rw [hsplit, measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl _))
      (measurableSet_singleton (Δ - t))]
    simp [Measure.real, measure_singleton]
  · have hle : Δ - t ≤ 0 := by linarith
    simp only [htΔ, ↓reduceIte, max_eq_right hle]
    have hsplit : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := Set.Iio_union_right.symm
    rw [hsplit, measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl _))
      (measurableSet_singleton (0 : ℝ))]
    have hnn := ae_nonneg_convolutionPower_of_hasLaw
      hq.hasLaw_interarrival hq.iIndepFun_interarrival hq.interarrival_nonneg k
    have hzero : (μA.convolutionPower k) (Set.Iio 0) = 0 := by
      rw [ae_iff] at hnn
      convert hnn using 2
      ext a
      simp [not_le]
    simp [Measure.real, hzero, measure_singleton]

end LastOfBatch

/-! ### 3. First of Each Batch to Leave (`Theorem \ref{ssdist_min_gen}` and Corollary) -/

section FirstOfBatch

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Tail distribution of the pairwise overlap time $O_{n,n+k}$ under the
first-of-each-batch-to-leave rule in the $GI^B/GI/\infty$ queue (`Theorem \ref{ssdist_min_gen}`,
equation (16), `main.tex:309-329`). -/
theorem probReal_batchFirstOverlap_gt {μA μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ}
    (hq : IsGIBInfQueue μA μS μB ξ S B P) {n k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < batchFirstOverlap (arrivalTime ξ n) (S n) (B n)
      (arrivalTime ξ (n + k)) (S (n + k)) (B (n + k)) ω} =
      (∫ x, (∫ b, (survivalFun μS (t + x)) ^ b ∂μB) ∂(μA.convolutionPower k)) *
        (∫ b, (survivalFun μS t) ^ b ∂μB) := by
  let fMin : (ℕ → ℝ) × ℕ → ℝ := batchMin (fun j z ↦ z.1 j) Prod.snd
  have hfMin_meas : Measurable fMin :=
    measurable_batchMin (fun j ↦ (measurable_pi_apply j).comp measurable_fst) measurable_snd
  have hfMin_eq : ∀ (X : ℕ → Ω → ℝ) (C : Ω → ℕ) ω,
      fMin (fun j ↦ X j ω, C ω) = batchMin X C ω := fun X C ω ↦ by
    simp only [fMin, batchMin_def]
  have hstat_nn : ∀ m ω, 0 ≤ batchMin (S m) (B m) ω := fun m ω ↦
    batchMin_nonneg fun j ↦ hq.service_nonneg m j ω
  have hstat_tail : ∀ m u, P.real {ω | u < batchMin (S m) (B m) ω} =
      ∫ b, (survivalFun μS u) ^ b ∂μB := fun m u ↦
    probReal_batchMin_gt_eq_integral (hq.measurable_service m) (hq.measurable_batch m)
      (hq.hasLaw_service m) (hq.hasLaw_batch m) (iIndepFun_service_row hq m)
      (indepFun_service_row_batch hq m) (hq.batch_pos m) u
  simp_rw [batchFirstOverlap_def]
  exact probReal_batchStatPairOverlap_gt hq hfMin_meas hfMin_eq hstat_nn hstat_tail hk ht

/-- Density-integral form of `Theorem \ref{ssdist_min_gen}` (`main.tex:324`) when the $k$-fold
inter-arrival convolution has density $h_k$ on $(0, \infty)$. -/
theorem probReal_batchFirstOverlap_gt_of_withDensity {μA μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ}
    (hq : IsGIBInfQueue μA μS μB ξ S B P) {n k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t)
    {h_k : ℝ → ℝ}
    (hconv : μA.convolutionPower k =
      (volume.restrict (Set.Ioi 0)).withDensity fun x ↦ ENNReal.ofReal (h_k x))
    (hh_meas : AEMeasurable h_k (volume.restrict (Set.Ioi 0)))
    (hh_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] h_k) :
    P.real {ω | t < batchFirstOverlap (arrivalTime ξ n) (S n) (B n)
      (arrivalTime ξ (n + k)) (S (n + k)) (B (n + k)) ω} =
      (∫ x in Set.Ioi 0, h_k x * (∫ b, (survivalFun μS (t + x)) ^ b ∂μB)) *
        (∫ b, (survivalFun μS t) ^ b ∂μB) := by
  rw [probReal_batchFirstOverlap_gt hq hk ht, hconv,
    TauCeti.Probability.integral_withDensity_ofReal hh_meas hh_nn]
  simp only [smul_eq_mul]

/-- Tail distribution of the pairwise overlap time $O_{n,n+k}$ under the
first-of-each-batch-to-leave rule in the $M^B/M/\infty$ queue (`Corollary \ref{ssdist_min}`,
equation (17), `main.tex:351-371`). -/
theorem probReal_batchFirstOverlap_gt_expMeasure {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ}
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hq : IsGIBInfQueue (expMeasure lam) (expMeasure mu) μB ξ S B P)
    {n k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < batchFirstOverlap (arrivalTime ξ n) (S n) (B n)
      (arrivalTime ξ (n + k)) (S (n + k)) (B (n + k)) ω} =
      (∫ b, Real.exp (-(mu * t * b)) * (lam / (lam + mu * b)) ^ k ∂μB) *
        (∫ b, Real.exp (-(mu * t * b)) ∂μB) := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  have : IsProbabilityMeasure μB := (hq.hasLaw_batch n).isProbabilityMeasure_iff.mp ‹_›
  rw [probReal_batchFirstOverlap_gt hq hk ht]
  have hsurv_t : ∀ b : ℕ, (survivalFun (expMeasure mu) t) ^ b = Real.exp (-(mu * t * b)) := by
    intro b
    rw [survivalFun_expMeasure_of_nonneg hmu ht, ← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [hsurv_t]
  congr 1
  have hint_prod := integrable_pow_add_prod (antitone_survivalFun (expMeasure mu)).measurable
    (survivalFun_nonneg _) (survivalFun_le_one _) ((expMeasure lam).convolutionPower k) μB t
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
  dsimp only
  have hae : (fun x : ℝ ↦ (survivalFun (expMeasure mu) (t + x)) ^ b) =ᵐ[
      (expMeasure lam).convolutionPower k]
      fun x : ℝ ↦ Real.exp (-(mu * t * b)) * Real.exp (-((mu * (b : ℝ)) * x)) := by
    filter_upwards [ae_nonneg_convolutionPower_expMeasure hlam k] with x hx
    have htx : 0 ≤ t + x := add_nonneg ht hx
    rw [survivalFun_expMeasure_of_nonneg hmu htx, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_exp_neg_mul_convolutionPower_expMeasure hlam
      (mul_nonneg hmu.le (Nat.cast_nonneg b)) k]

end FirstOfBatch

end Papers.arxiv_2302_07410
