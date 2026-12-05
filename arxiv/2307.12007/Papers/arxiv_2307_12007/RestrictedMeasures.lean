module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham De, "Meromorphic Continuation Of
   Global Zeta Function For Number Fields", arXiv:2307.12007 (v1),
   https://arxiv.org/abs/2307.12007v1, DOI: https://doi.org/10.51483/IJPAMR.4.1.2024.109-125.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PontryaginTopology
public import PaperLib.Topology.Algebra.Group.PontryaginDuality
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2307_12007.RestrictedProducts

import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Haar Measures, Integration, and Pure Tensors on Restricted Direct Products

This module formalizes the measure-theoretic part of Section 1.3 (`\label{prop2}` and
`\label{prop3}`(i)–(ii)) of Subham De, *Meromorphic Continuation Of Global Zeta Function For Number
Fields* (`arXiv:2307.12007v1`), in Lean with standard axioms. Orthogonality on compact open
subgroups, `\label{prop3}`(iii), dual Haar volume duality, and Section 1.3
counterexamples are formalized in `Papers.arxiv-2307.12007.RestrictedFourier`.

## Main declarations

* `Papers.arxiv_2307_12007.probSubgroupMeasure`,
  `Papers.arxiv_2307_12007.stageHaarMeasure`,
  `Papers.arxiv_2307_12007.restrictedHaarMeasure`: normalized compact-subgroup Haar measures,
  finite-stage product Haar measures on $G_S$, and the glued left Haar measure
  $dg = \prod_\nu dg_\nu$ on `RestrictedDirectProduct I_inf G H`.
* `Papers.arxiv_2307_12007.isHaarMeasure_restrictedHaarMeasure`,
  `Papers.arxiv_2307_12007.restrictedHaarMeasure_comap_stageSubgroup`,
  `Papers.arxiv_2307_12007.restrictedHaarMeasure_restrict_stageSubgroup`,
  `Papers.arxiv_2307_12007.unique_restrictedHaarMeasure`: existence, stage-restriction
  compatibility for every finite $S \supseteq I_\infty$, and uniqueness of $dg$.
* `Papers.arxiv_2307_12007.tendsto_integral_stageSubgroup_of_integrable`,
  `Papers.arxiv_2307_12007.lintegral_eq_iSup_stageSubgroup`: stage exhaustion for $L^1(G, dg)$
  and nonnegative measurable functions.
* `Papers.arxiv_2307_12007.restrictedTensorProd`,
  `Papers.arxiv_2307_12007.continuous_restrictedTensorProd`,
  `Papers.arxiv_2307_12007.integral_stageSubgroup_restrictedTensorProd`,
  `Papers.arxiv_2307_12007.integrable_restrictedTensorProd_of_prod_lt_top`,
  `Papers.arxiv_2307_12007.integral_restrictedTensorProd_of_prod_lt_top`: pure tensor products
  $\prod_\nu f_\nu(g_\nu)$, continuity, stage-integral factorization, and Fubini factorization
  under $\prod_\nu \int_{G_\nu} \|f_\nu(g_\nu)\|\,dg_\nu < \infty$.

## Source correspondence

* Section 1.3 (`arXiv:2307.12007v1`, lines 207–247):
  - `\label{prop2}` (eq. `\label{2}`, lines 208–223): `stageHaarMeasure`,
    `restrictedHaarMeasure`, `isHaarMeasure_restrictedHaarMeasure`,
    `restrictedHaarMeasure_restrict_stageSubgroup`, `unique_restrictedHaarMeasure`.
  - `\label{prop3}`(i) (lines 228–233): `tendsto_integral_stageSubgroup_of_integrable`,
    `lintegral_eq_iSup_stageSubgroup`.
  - `\label{prop3}`(ii) (eq. `\label{4}`, lines 234–247): `restrictedTensorProd`,
    `continuous_restrictedTensorProd`, `integral_stageSubgroup_restrictedTensorProd`,
    `integrable_restrictedTensorProd_of_prod_lt_top`,
    `integral_restrictedTensorProd_of_prod_lt_top`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped BigOperators ENNReal NNReal Pointwise RestrictedProduct Topology

namespace Papers.arxiv_2307_12007

attribute [local instance] Classical.propDecidable

/-! ### Section 1: Stage Product Haar Measures and Restricted-Product Haar Measure -/

section StageAndRestrictedHaar

/-- Probability-normalized Haar measure `(μ₀ H₀)⁻¹ • μ₀.comap Subtype.val` on a compact open
subgroup `H₀ ≤ G₀`. -/
@[expose] def probSubgroupMeasure {G₀ : Type*} [Group G₀]
    [MeasurableSpace G₀] (μ₀ : Measure G₀) (H₀ : Subgroup G₀) : Measure H₀ :=
  (μ₀ (H₀ : Set G₀))⁻¹ • μ₀.comap Subtype.val

theorem probSubgroupMeasure_def {G₀ : Type*} [Group G₀]
    [MeasurableSpace G₀] (μ₀ : Measure G₀) (H₀ : Subgroup G₀) :
    probSubgroupMeasure μ₀ H₀ = (μ₀ (H₀ : Set G₀))⁻¹ • μ₀.comap Subtype.val := rfl

theorem probSubgroupMeasure_eq_comap_of_measure_eq_one {G₀ : Type*} [Group G₀]
    [MeasurableSpace G₀] {μ₀ : Measure G₀} {H₀ : Subgroup G₀} (h1 : μ₀ (H₀ : Set G₀) = 1) :
    probSubgroupMeasure μ₀ H₀ = μ₀.comap Subtype.val := by
  simp [probSubgroupMeasure_def, h1]

private lemma comap_subtype_val_subgroup_apply {G₀ : Type*} [Group G₀] [MeasurableSpace G₀]
    (μ₀ : Measure G₀) {H₀ : Subgroup G₀} (hmeas : MeasurableSet (H₀ : Set G₀)) (A : Set H₀) :
    (μ₀.comap Subtype.val) A = μ₀ (Subtype.val '' A) :=
  (MeasurableEmbedding.subtype_coe hmeas).comap_apply μ₀ A

theorem isProbabilityMeasure_probSubgroupMeasure {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    [T2Space G₀]
    [MeasurableSpace G₀] [BorelSpace G₀] (μ₀ : Measure G₀) [IsHaarMeasure μ₀]
    {H₀ : Subgroup G₀} (hOpen : IsOpen (H₀ : Set G₀)) (hCompact : IsCompact (H₀ : Set G₀)) :
    IsProbabilityMeasure (probSubgroupMeasure μ₀ H₀) := by
  have hmeas : MeasurableSet (H₀ : Set G₀) := hCompact.isClosed.measurableSet
  have hpos : 0 < μ₀ (H₀ : Set G₀) := hOpen.measure_pos μ₀ ⟨1, H₀.one_mem⟩
  refine ⟨?_⟩
  rw [probSubgroupMeasure_def, smul_apply, comap_subtype_val_subgroup_apply μ₀ hmeas,
    Set.image_univ, Subtype.range_coe, smul_eq_mul,
    ENNReal.inv_mul_cancel hpos.ne' hCompact.measure_lt_top.ne]

theorem isHaarMeasure_probSubgroupMeasure {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [T2Space G₀]
    [MeasurableSpace G₀] [BorelSpace G₀] (μ₀ : Measure G₀) [IsHaarMeasure μ₀]
    {H₀ : Subgroup G₀} (hOpen : IsOpen (H₀ : Set G₀)) (hCompact : IsCompact (H₀ : Set G₀)) :
    IsHaarMeasure (probSubgroupMeasure μ₀ H₀) := by
  have hmeas : MeasurableSet (H₀ : Set G₀) := hCompact.isClosed.measurableSet
  have _ : IsProbabilityMeasure (probSubgroupMeasure μ₀ H₀) :=
    isProbabilityMeasure_probSubgroupMeasure μ₀ hOpen hCompact
  have _ : IsMulLeftInvariant (probSubgroupMeasure μ₀ H₀) := by
    refine ⟨fun h ↦ Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply (measurable_const_mul h) hA, probSubgroupMeasure_def, smul_apply,
      smul_apply, comap_subtype_val_subgroup_apply μ₀ hmeas,
      comap_subtype_val_subgroup_apply μ₀ hmeas]
    congr 1
    have himg : Subtype.val '' ((fun x : H₀ ↦ h * x) ⁻¹' A) =
        (fun y : G₀ ↦ (h : G₀) * y) ⁻¹' (Subtype.val '' A) := by
      ext y; refine ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨h * x, hx, rfl⟩, ?_⟩
      rintro ⟨x, hx, hy⟩
      have hhy : (h : G₀) * y = (x : G₀) := hy.symm
      have hyH : y ∈ H₀ := by
        have hx' : (h : G₀) * y ∈ H₀ := hhy ▸ x.2
        simpa using H₀.mul_mem (H₀.inv_mem h.2) hx'
      refine ⟨⟨y, hyH⟩, ?_, rfl⟩
      have hx' : h * ⟨y, hyH⟩ = x := Subtype.ext hhy
      change h * ⟨y, hyH⟩ ∈ A; rwa [hx']
    rw [himg, measure_preimage_mul]
  have _ : IsOpenPosMeasure (probSubgroupMeasure μ₀ H₀) := by
    refine ⟨fun U hU hUne ↦ ?_⟩
    rw [probSubgroupMeasure_def, smul_apply, comap_subtype_val_subgroup_apply μ₀ hmeas, smul_eq_mul]
    have hUpos := (hOpen.isOpenMap_subtype_val U hU).measure_pos μ₀ (hUne.image Subtype.val)
    exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hCompact.measure_lt_top.ne) hUpos.ne').ne'
  exact ⟨⟩

theorem isMulLeftInvariant_infinitePi {ι : Type*} {H : ι → Type*} [∀ i, Group (H i)]
    [∀ i, MeasurableSpace (H i)] [∀ i, MeasurableMul (H i)]
    (μ : ∀ i, Measure (H i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsMulLeftInvariant (μ i)] :
    IsMulLeftInvariant (Measure.infinitePi μ) := by
  refine ⟨fun h ↦ Measure.eq_infinitePi μ fun s t ht ↦ ?_⟩
  rw [Measure.map_apply (measurable_const_mul h) (.pi s.countable_toSet fun _ _ ↦ ht _)]
  have hpre : (fun x : ∀ i, H i ↦ h * x) ⁻¹' (Set.pi (s : Set ι) t) =
      Set.pi (s : Set ι) (fun i ↦ (fun y : H i ↦ h i * y) ⁻¹' t i) := by ext x; simp
  rw [hpre, Measure.infinitePi_pi μ (fun i hi ↦ (measurable_const_mul (h i)) (ht i))]
  exact Finset.prod_congr rfl fun i _ ↦ measure_preimage_mul (μ i) (h i) (t i)

theorem isHaarMeasure_infinitePi {ι : Type*} {H : ι → Type*} [∀ i, Group (H i)]
    [∀ i, TopologicalSpace (H i)] [∀ i, MeasurableSpace (H i)]
    [∀ i, OpensMeasurableSpace (H i)] [∀ i, MeasurableMul (H i)]
    (μ : ∀ i, Measure (H i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsHaarMeasure (μ i)] :
    IsHaarMeasure (Measure.infinitePi μ) := by
  have _ := isMulLeftInvariant_infinitePi μ
  have _ : IsOpenPosMeasure (Measure.infinitePi μ) := by
    refine ⟨fun U hU ⟨x, hxU⟩ ↦ ne_of_gt ?_⟩
    obtain ⟨s, t, hst, hsub⟩ := isOpen_pi_iff.mp hU x hxU
    calc (0 : ℝ≥0∞)
        < Measure.infinitePi μ (Set.pi (s : Set ι) t) := by
          rw [Measure.infinitePi_pi μ (fun i hi ↦ (hst i hi).1.measurableSet)]
          exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi ↦
            ((hst i hi).1.measure_pos (μ i) ⟨x i, (hst i hi).2⟩).ne')
      _ ≤ Measure.infinitePi μ U := measure_mono hsub
  exact ⟨⟩

section RestrictedHaar

variable {I : Type*} (I_inf : Finset I) {G : I → Type*}
  [∀ ν, Group (G ν)] [∀ ν, TopologicalSpace (G ν)]
  [∀ ν, MeasurableSpace (G ν)] (H : ∀ ν, Subgroup (G ν))

/-- Product Haar measure on `(∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)` for a finite stage
`S ⊇ I_inf`, scaled by `∏ᶠ ν, if ν ∉ S then μ ν (H ν) else 1`. -/
@[expose] def stageProdMeasure (μ : ∀ ν, Measure (G ν)) (S : Finset I) :
    Measure ((∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)) :=
  ((∏ᶠ ν, if ν ∉ S then μ ν (H ν) else 1) • Measure.pi (fun ν : S ↦ μ ν)).prod
    (Measure.infinitePi (fun ν : {ν // ν ∉ S} ↦ probSubgroupMeasure (μ ν.1) (H ν.1)))

/-- Stage product Haar measure `dg_S` on `stageSubgroup I_inf H S` (`I_inf ⊆ S`). -/
@[expose] def stageHaarMeasure
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    (μ : ∀ ν, Measure (G ν)) {S : Finset I} (hS : I_inf ⊆ S) :
    Measure (stageSubgroup I_inf H S) :=
  (stageProdMeasure H μ S).map (stageSubgroupEquiv I_inf H S hS).symm

theorem stageHaarMeasure_def
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    (μ : ∀ ν, Measure (G ν)) {S : Finset I} (hS : I_inf ⊆ S) :
    stageHaarMeasure I_inf H μ hS =
      (stageProdMeasure H μ S).map (stageSubgroupEquiv I_inf H S hS).symm := rfl

private lemma borelSpace_stageProd [Countable I] [∀ ν, SecondCountableTopology (G ν)]
    [∀ ν, BorelSpace (G ν)] (S : Finset I) :
    BorelSpace ((∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)) := by
  have _ : ∀ ν : {ν // ν ∉ S}, SecondCountableTopology (H ν.1) :=
    fun ν ↦ inferInstanceAs (SecondCountableTopology (H ν.1 : Set (G ν.1)))
  have _ : ∀ ν : {ν // ν ∉ S}, BorelSpace (H ν.1) :=
    fun ν ↦ Subtype.borelSpace (· ∈ (H ν.1 : Set (G ν.1)))
  have _ : BorelSpace (∀ ν : S, G ν) := Pi.borelSpace
  have _ : BorelSpace (∀ ν : {ν // ν ∉ S}, H ν) := Pi.borelSpace
  exact Prod.borelSpace

private lemma stagePrefactor_ne_zero_and_ne_top
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S : Finset I} (hS : I_inf ⊆ S) :
    (∏ᶠ ν, if ν ∉ S then μ ν (H ν) else 1) ≠ 0 ∧
      (∏ᶠ ν, if ν ∉ S then μ ν (H ν) else 1) ≠ ⊤ := by
  have hsupp : (Function.mulSupport fun ν ↦ if ν ∉ S then μ ν (H ν) else 1).Finite :=
    (Filter.mem_cofinite.mp hμ_norm).subset fun ν hν ↦ by
      simp only [Function.mem_mulSupport, ne_eq] at hν ⊢
      by_cases hνS : ν ∈ S <;> simp_all
  rw [finprod_eq_prod _ hsupp]
  refine ⟨Finset.prod_ne_zero_iff.mpr fun ν _ ↦ ?_, ENNReal.prod_ne_top fun ν _ ↦ ?_⟩
  · by_cases hνS : ν ∈ S
    · simp [hνS]
    · simp only [hνS, not_false_eq_true, ↓reduceIte]
      exact ((hOpen ν fun hm ↦ hνS (hS hm)).measure_pos (μ ν) ⟨1, (H ν).one_mem⟩).ne'
  · by_cases hνS : ν ∈ S
    · simp [hνS]
    · simp only [hνS, not_false_eq_true, ↓reduceIte]
      exact (hCompact ν fun hm ↦ hνS (hS hm)).measure_lt_top.ne

theorem isHaarMeasure_stageProdMeasure [Countable I]
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, SecondCountableTopology (G ν)]
    [∀ ν, BorelSpace (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S : Finset I} (hS : I_inf ⊆ S) :
    IsHaarMeasure (stageProdMeasure H μ S) := by
  have _ := borelSpace_stageProd H S
  have _ : ∀ ν : {ν // ν ∉ S}, IsProbabilityMeasure (probSubgroupMeasure (μ ν.1) (H ν.1)) :=
    fun ν ↦ isProbabilityMeasure_probSubgroupMeasure (μ ν.1)
      (hOpen ν.1 fun hm ↦ ν.2 (hS hm)) (hCompact ν.1 fun hm ↦ ν.2 (hS hm))
  have _ : ∀ ν : {ν // ν ∉ S}, IsHaarMeasure (probSubgroupMeasure (μ ν.1) (H ν.1)) :=
    fun ν ↦ isHaarMeasure_probSubgroupMeasure (μ ν.1)
      (hOpen ν.1 fun hm ↦ ν.2 (hS hm)) (hCompact ν.1 fun hm ↦ ν.2 (hS hm))
  have _ := isHaarMeasure_infinitePi
    (fun ν : {ν // ν ∉ S} ↦ probSubgroupMeasure (μ ν.1) (H ν.1))
  obtain ⟨hne0, hnetop⟩ := stagePrefactor_ne_zero_and_ne_top I_inf H hOpen hCompact μ hμ_norm hS
  have _ := IsHaarMeasure.smul (Measure.pi (fun ν : S ↦ μ ν)) hne0 hnetop
  unfold stageProdMeasure; infer_instance

theorem isHaarMeasure_stageHaarMeasure [Countable I]
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, SecondCountableTopology (G ν)]
    [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S : Finset I} (hS : I_inf ⊆ S) :
    IsHaarMeasure (stageHaarMeasure I_inf H μ hS) := by
  have _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
  have _ := borelSpace_stageProd H S
  have _ := isHaarMeasure_stageProdMeasure I_inf H hOpen hCompact μ hμ_norm hS
  rw [stageHaarMeasure_def]
  exact (stageSubgroupEquiv I_inf H S hS).symm.isHaarMeasure_map (stageProdMeasure H μ S)

omit [∀ ν, MeasurableSpace (G ν)] in
/-- When `I` is countable and each `G ν` is second-countable, `RestrictedDirectProduct I_inf G H`
is second-countable. -/
theorem secondCountableTopology_restrictedDirectProduct [Countable I]
    [∀ ν, SecondCountableTopology (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν))) :
    SecondCountableTopology (RestrictedDirectProduct I_inf G H) := by
  let idx := {S : Finset I // I_inf ⊆ S}
  let U : idx → Set (RestrictedDirectProduct I_inf G H) :=
    fun S ↦ (stageSubgroup I_inf H S.1 : Set (RestrictedDirectProduct I_inf G H))
  have hU_cov : ⋃ S : idx, U S = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, U, SetLike.mem_coe]
    have hfin : {ν : I | x ν ∉ refSubgroup I_inf H ν}.Finite := Filter.mem_cofinite.mp x.2
    refine ⟨⟨I_inf ∪ hfin.toFinset, Finset.subset_union_left⟩, fun ν hν ↦ ?_⟩
    by_contra hxν; exact hν (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hxν))
  have hU_sc : ∀ S : idx, SecondCountableTopology (U S) := fun S ↦ by
    have _ : ∀ ν : {ν // ν ∉ S.1}, SecondCountableTopology (H ν.1) :=
      fun ν ↦ inferInstanceAs (SecondCountableTopology (H ν.1 : Set (G ν.1)))
    have _ : SecondCountableTopology ((∀ ν : S.1, G ν) × (∀ ν : {ν // ν ∉ S.1}, H ν)) :=
      inferInstance
    exact (stageSubgroupEquiv I_inf H S.1 S.2).toHomeomorph.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover
    (fun S : idx ↦ isOpen_stageSubgroup I_inf H hOpen S.1) hU_cov

private lemma openSubgroup_inclusion_isOpenEmbedding
    {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    {U₁ U₂ : Subgroup G₀} (hle : U₁ ≤ U₂) (hU₁_open : IsOpen (U₁ : Set G₀)) :
    Topology.IsOpenEmbedding (Subgroup.inclusion hle) := by
  have hrange : Set.range (Subgroup.inclusion hle) = Subtype.val ⁻¹' (U₁ : Set G₀) := by
    ext y; exact ⟨by rintro ⟨x, rfl⟩; exact x.2, fun hy ↦ ⟨⟨y.1, hy⟩, rfl⟩⟩
  exact ⟨Topology.IsEmbedding.subtypeVal.of_comp_iff.mp Topology.IsEmbedding.subtypeVal,
    hrange ▸ hU₁_open.preimage continuous_subtype_val⟩

private lemma isHaarMeasure_comap_openMonoidHom
    {U₁ U₂ : Type*} [Group U₁] [TopologicalSpace U₁] [IsTopologicalGroup U₁]
    [MeasurableSpace U₁] [BorelSpace U₁]
    [Group U₂] [TopologicalSpace U₂] [IsTopologicalGroup U₂]
    [MeasurableSpace U₂] [BorelSpace U₂]
    (φ : U₁ →* U₂) (hemb : Topology.IsOpenEmbedding φ)
    (ν₂ : Measure U₂) [IsHaarMeasure ν₂] :
    IsHaarMeasure (ν₂.comap φ) := by
  have hm : MeasurableEmbedding φ := hemb.measurableEmbedding
  have _ : IsFiniteMeasureOnCompacts (ν₂.comap φ) :=
    ⟨fun K hK ↦ hm.comap_apply ν₂ K ▸ (hK.image hemb.continuous).measure_lt_top⟩
  have _ : IsOpenPosMeasure (ν₂.comap φ) :=
    ⟨fun U hU hUne ↦
      hm.comap_apply ν₂ U ▸ ((hemb.isOpenMap U hU).measure_pos ν₂ (hUne.image _)).ne'⟩
  have _ : IsMulLeftInvariant (ν₂.comap φ) := by
    refine ⟨fun h ↦ Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply (measurable_const_mul h) hA, hm.comap_apply, hm.comap_apply]
    have himg : φ '' ((fun x : U₁ ↦ h * x) ⁻¹' A) = (fun y : U₂ ↦ φ h * y) ⁻¹' (φ '' A) := by
      ext y; refine ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨h * x, hx, map_mul φ h x⟩, ?_⟩
      rintro ⟨x, hx, hy⟩
      have hy' : φ h * y = φ x := hy.symm
      exact ⟨h⁻¹ * x, by
        change h * (h⁻¹ * x) ∈ A; simpa using hx, by
        rw [map_mul, map_inv, ← eq_inv_mul_of_mul_eq hy']⟩
    rw [himg, measure_preimage_mul]
  exact ⟨⟩

private lemma eq_of_isMulLeftInvariant_apply_eq
    {G₀ : Type*} [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
    [LocallyCompactSpace G₀] [SecondCountableTopology G₀]
    [MeasurableSpace G₀] [BorelSpace G₀]
    (m₁ m₂ : Measure G₀) [IsHaarMeasure m₁] [IsHaarMeasure m₂]
    {B : Set G₀} (hB_pos : 0 < m₂ B) (hB_top : m₂ B ≠ ⊤) (hB_eq : m₁ B = m₂ B) :
    m₁ = m₂ := by
  have _ : ContinuousMul G₀ := IsTopologicalGroup.toContinuousMul
  have hsmul := isMulLeftInvariant_eq_smul m₁ m₂
  have heval := congrArg (fun m : Measure G₀ ↦ m B) hsmul
  rw [hB_eq, smul_apply, ENNReal.smul_def, smul_eq_mul] at heval
  have hc : haarScalarFactor m₁ m₂ = 1 :=
    ENNReal.coe_eq_one.mp ((ENNReal.mul_eq_right hB_pos.ne' hB_top).mp heval.symm)
  rw [hsmul, hc, one_smul]

/-- Stage compatibility of product Haar measures: for `I_inf ⊆ T₁ ⊆ T₂`, pulling back
`stageHaarMeasure I_inf H μ hT₂` along `Subgroup.inclusion` recovers
`stageHaarMeasure I_inf H μ hT₁`. -/
theorem stageHaarMeasure_comap_inclusion [Countable I]
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, SecondCountableTopology (G ν)]
    [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {T₁ T₂ : Finset I} (h₁ : I_inf ⊆ T₁) (h₁₂ : T₁ ⊆ T₂) :
    (stageHaarMeasure I_inf H μ (h₁.trans h₁₂)).comap
      (Subgroup.inclusion (stageSubgroup_mono I_inf H h₁₂)) =
      stageHaarMeasure I_inf H μ h₁ := by
  let h₂ : I_inf ⊆ T₂ := h₁.trans h₁₂
  let ι₁₂ := Subgroup.inclusion (stageSubgroup_mono I_inf H h₁₂)
  have _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
  have _ := locallyCompactSpace_restrictedDirectProduct I_inf H hOpen hCompact
  have _ := secondCountableTopology_restrictedDirectProduct I_inf H hOpen
  have hT₁_open := isOpen_stageSubgroup I_inf H hOpen T₁
  have _ : LocallyCompactSpace (stageSubgroup I_inf H T₁) :=
    ((stageSubgroup I_inf H T₁).isClosed_of_isOpen hT₁_open).locallyCompactSpace
  have _ : SecondCountableTopology (stageSubgroup I_inf H T₁) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ := isHaarMeasure_stageHaarMeasure I_inf H hOpen hCompact μ hμ_norm h₁
  have _ := isHaarMeasure_stageHaarMeasure I_inf H hOpen hCompact μ hμ_norm h₂
  have _ := isHaarMeasure_comap_openMonoidHom ι₁₂
    (openSubgroup_inclusion_isOpenEmbedding (stageSubgroup_mono I_inf H h₁₂) hT₁_open)
    (stageHaarMeasure I_inf H μ h₂)
  choose K hK_comp hK_nhds using fun ν : T₁ ↦ exists_compact_mem_nhds (1 : G ν.1)
  have hK_pos : ∀ ν : T₁, 0 < μ ν.1 (K ν) := fun ν ↦
    (isOpen_interior.measure_pos (μ ν.1) ⟨1, mem_interior_iff_mem_nhds.mpr (hK_nhds ν)⟩).trans_le
      (measure_mono interior_subset)
  let e₁ := stageSubgroupEquiv I_inf H T₁ h₁
  let e₂ := stageSubgroupEquiv I_inf H T₂ h₂
  let B : Set (stageSubgroup I_inf H T₁) := e₁.symm '' ((Set.univ.pi K) ×ˢ Set.univ)
  have _ : ∀ ν : {ν // ν ∉ T₁}, IsProbabilityMeasure (probSubgroupMeasure (μ ν.1) (H ν.1)) :=
    fun ν ↦ isProbabilityMeasure_probSubgroupMeasure (μ ν.1)
      (hOpen ν.1 fun hm ↦ ν.2 (h₁ hm)) (hCompact ν.1 fun hm ↦ ν.2 (h₁ hm))
  have _ : ∀ ν : {ν // ν ∉ T₂}, IsProbabilityMeasure (probSubgroupMeasure (μ ν.1) (H ν.1)) :=
    fun ν ↦ isProbabilityMeasure_probSubgroupMeasure (μ ν.1)
      (hOpen ν.1 fun hm ↦ ν.2 (h₂ hm)) (hCompact ν.1 fun hm ↦ ν.2 (h₂ hm))
  have _ := borelSpace_stageProd H T₁; have _ := borelSpace_stageProd H T₂
  have hB_meas : MeasurableSet B :=
    e₁.symm.toHomeomorph.isOpenEmbedding.measurableEmbedding.measurableSet_image.mpr
      ((MeasurableSet.univ_pi fun ν ↦ (hK_comp ν).isClosed.measurableSet).prod MeasurableSet.univ)
  have hmeas₁ : stageHaarMeasure I_inf H μ h₁ B =
      (∏ᶠ ν, if ν ∉ T₁ then μ ν (H ν) else 1) * ∏ ν : T₁, μ ν.1 (K ν) := by
    rw [stageHaarMeasure_def,
      Measure.map_apply (e₁.symm.continuous.measurable (f := ⇑e₁.symm)) hB_meas,
      Set.preimage_image_eq _ e₁.symm.injective, stageProdMeasure, Measure.prod_prod,
      smul_apply, smul_eq_mul, Measure.pi_pi, measure_univ, mul_one]
  let K₂ : ∀ ν : T₂, Set (G ν.1) :=
    fun ν ↦ if hν : ν.1 ∈ T₁ then K ⟨ν.1, hν⟩ else (H ν.1 : Set (G ν.1))
  have hm_ι₁₂ : MeasurableEmbedding ι₁₂ :=
    (openSubgroup_inclusion_isOpenEmbedding (stageSubgroup_mono I_inf H h₁₂) hT₁_open)
      |>.measurableEmbedding
  have hpre₂ : e₂.symm ⁻¹' (ι₁₂ '' B) = (Set.univ.pi K₂) ×ˢ Set.univ := by
    ext ⟨p₁, p₂⟩
    simp only [Set.mem_preimage, Set.mem_image, B, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_pi, K₂]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨q₁, q₂⟩, hq₁, rfl⟩, hxq⟩ ν _
      have hcoord : p₁ ν = (ι₁₂ (e₁.symm (q₁, q₂)) : RestrictedDirectProduct I_inf G H) ν.1 := by
        have h1 : (e₂.symm (p₁, p₂) : RestrictedDirectProduct I_inf G H) ν.1 = p₁ ν := by
          simpa [e₂] using (stageSubgroupEquiv_apply_fst I_inf H T₂ h₂ (e₂.symm (p₁, p₂)) ν).symm
        rw [← h1]
        exact congrArg (fun z : stageSubgroup I_inf H T₂ ↦
          (z : RestrictedDirectProduct I_inf G H) ν.1) hxq.symm
      split_ifs with hν
      · have hq : (e₁.symm (q₁, q₂) : RestrictedDirectProduct I_inf G H) ν.1 = q₁ ⟨ν.1, hν⟩ := by
          simpa [e₁] using
            (stageSubgroupEquiv_apply_fst I_inf H T₁ h₁ (e₁.symm (q₁, q₂)) ⟨ν.1, hν⟩).symm
        rw [hcoord]
        change (e₁.symm (q₁, q₂) : RestrictedDirectProduct I_inf G H) ν.1 ∈ K ⟨ν.1, hν⟩
        rw [hq]; exact hq₁ _ trivial
      · rw [hcoord]
        exact (mem_stageSubgroup_iff_of_subset I_inf H h₁).mp (e₁.symm (q₁, q₂)).2 ν.1 hν
    · intro hp
      let q₁ : ∀ ν : T₁, G ν.1 := fun ν ↦ p₁ ⟨ν.1, h₁₂ ν.2⟩
      let q₂ : ∀ ν : {ν // ν ∉ T₁}, H ν.1 := fun ν ↦
        if hν₂ : ν.1 ∈ T₂ then ⟨p₁ ⟨ν.1, hν₂⟩, by simpa [ν.2] using hp ⟨ν.1, hν₂⟩ trivial⟩
        else p₂ ⟨ν.1, hν₂⟩
      refine ⟨e₁.symm (q₁, q₂), ⟨(q₁, q₂), fun ν _ ↦ ?_, rfl⟩,
        Subtype.ext (RestrictedProduct.ext _ _ fun ν ↦ ?_)⟩
      · simpa [ν.2] using hp ⟨ν.1, h₁₂ ν.2⟩ trivial
      · by_cases hν₁ : ν ∈ T₁
        · have hl : (ι₁₂ (e₁.symm (q₁, q₂)) : RestrictedDirectProduct I_inf G H) ν =
              q₁ ⟨ν, hν₁⟩ := by
            change (e₁.symm (q₁, q₂) : RestrictedDirectProduct I_inf G H) ν = _
            rw [← stageSubgroupEquiv_apply_fst I_inf H T₁ h₁ (e₁.symm (q₁, q₂)) ⟨ν, hν₁⟩]
            exact congrArg (fun z ↦ z.1 ⟨ν, hν₁⟩) (e₁.apply_symm_apply (q₁, q₂))
          have hr : (e₂.symm (p₁, p₂) : RestrictedDirectProduct I_inf G H) ν =
              p₁ ⟨ν, h₁₂ hν₁⟩ := by
            rw [← stageSubgroupEquiv_apply_fst I_inf H T₂ h₂ (e₂.symm (p₁, p₂)) ⟨ν, h₁₂ hν₁⟩]
            exact congrArg (fun z ↦ z.1 ⟨ν, h₁₂ hν₁⟩) (e₂.apply_symm_apply (p₁, p₂))
          exact hl.trans hr.symm
        · have hl : (ι₁₂ (e₁.symm (q₁, q₂)) : RestrictedDirectProduct I_inf G H) ν =
              (q₂ ⟨ν, hν₁⟩ : G ν) := by
            change (e₁.symm (q₁, q₂) : RestrictedDirectProduct I_inf G H) ν = _
            rw [← stageSubgroupEquiv_apply_snd_coe I_inf H T₁ h₁ (e₁.symm (q₁, q₂)) ⟨ν, hν₁⟩]
            exact congrArg (fun z ↦ (z.2 ⟨ν, hν₁⟩ : G ν)) (e₁.apply_symm_apply (q₁, q₂))
          refine hl.trans ?_
          dsimp only [q₂]; by_cases hν₂ : ν ∈ T₂
          · simp only [hν₂, ↓reduceDIte]
            rw [← stageSubgroupEquiv_apply_fst I_inf H T₂ h₂ (e₂.symm (p₁, p₂)) ⟨ν, hν₂⟩]
            exact (congrArg (fun z ↦ z.1 ⟨ν, hν₂⟩) (e₂.apply_symm_apply (p₁, p₂))).symm
          · simp only [hν₂, ↓reduceDIte]
            rw [← stageSubgroupEquiv_apply_snd_coe I_inf H T₂ h₂ (e₂.symm (p₁, p₂)) ⟨ν, hν₂⟩]
            exact (congrArg (fun z ↦ (z.2 ⟨ν, hν₂⟩ : G ν))
              (e₂.apply_symm_apply (p₁, p₂))).symm
  have hprod_split : (∏ ν : T₂, μ ν.1 (K₂ ν)) =
      (∏ ν : T₁, μ ν.1 (K ν)) * ∏ ν ∈ T₂ \ T₁, μ ν (H ν) := by
    dsimp only [K₂]
    rw [Finset.prod_coe_sort T₂ (fun ν ↦ μ ν (if hν : ν ∈ T₁ then K ⟨ν, hν⟩ else ↑(H ν)))]
    conv_lhs => rw [← Finset.union_sdiff_of_subset h₁₂]
    rw [Finset.prod_union Finset.sdiff_disjoint.symm,
      ← Finset.prod_attach T₁ (fun ν ↦ μ ν (if hν : ν ∈ T₁ then K ⟨ν, hν⟩ else ↑(H ν)))]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun ν _ ↦ by simp [ν.2])
      (Finset.prod_congr rfl fun ν hν ↦ by simp [(Finset.mem_sdiff.mp hν).2])
  have hpref_split : (∏ᶠ ν, if ν ∉ T₂ then μ ν (H ν) else 1) * (∏ ν ∈ T₂ \ T₁, μ ν (H ν)) =
      ∏ᶠ ν, if ν ∉ T₁ then μ ν (H ν) else 1 := by
    have hsupp₁ : (Function.mulSupport fun ν ↦ if ν ∉ T₁ then μ ν (H ν) else 1).Finite :=
      (Filter.mem_cofinite.mp hμ_norm).subset fun ν hν ↦ by
        simp only [Function.mem_mulSupport, ne_eq] at hν ⊢; by_cases hν₁ : ν ∈ T₁ <;> simp_all
    let F := hsupp₁.toFinset ∪ T₂
    have hsubF : T₂ \ T₁ ⊆ F := Finset.sdiff_subset.trans Finset.subset_union_right
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := F)
          (fun ν hν ↦ Finset.mem_union_left _ (hsupp₁.mem_toFinset.mpr hν)),
        finprod_eq_prod_of_mulSupport_subset _ (s := F)
          (fun ν hν ↦ Finset.mem_union_left _ (hsupp₁.mem_toFinset.mpr (by
            simp only [Function.mem_mulSupport, ne_eq] at hν ⊢
            by_cases hν₂ : ν ∈ T₂
            · simp [hν₂] at hν
            · have hν₁ : ν ∉ T₁ := fun hm ↦ hν₂ (h₁₂ hm); simpa [hν₂, hν₁] using hν))),
        ← Finset.prod_sdiff hsubF, ← Finset.prod_sdiff hsubF]
    have htriv : (∏ x ∈ T₂ \ T₁, if x ∉ T₂ then μ x (H x) else 1) = 1 :=
      Finset.prod_eq_one fun ν hν ↦ by simp [(Finset.mem_sdiff.mp hν).1]
    rw [htriv, mul_one]
    have hrest : (∏ ν ∈ F \ (T₂ \ T₁), if ν ∉ T₂ then μ ν (H ν) else 1) =
        ∏ ν ∈ F \ (T₂ \ T₁), if ν ∉ T₁ then μ ν (H ν) else 1 := by
      refine Finset.prod_congr rfl fun ν hν ↦ ?_
      have hnot_diff : ν ∉ T₂ \ T₁ := (Finset.mem_sdiff.mp hν).2
      by_cases hν₂ : ν ∈ T₂
      · have hν₁ : ν ∈ T₁ := by by_contra h1; exact hnot_diff (Finset.mem_sdiff.mpr ⟨hν₂, h1⟩)
        simp [hν₂, hν₁]
      · have hν₁ : ν ∉ T₁ := fun hm ↦ hν₂ (h₁₂ hm); simp [hν₂, hν₁]
    have hdiff : (∏ ν ∈ T₂ \ T₁, if ν ∉ T₁ then μ ν (H ν) else 1) = ∏ ν ∈ T₂ \ T₁, μ ν (H ν) :=
      Finset.prod_congr rfl fun ν hν ↦ by
        simp [(Finset.mem_sdiff.mp hν).2]
    rw [hrest, hdiff]
  have hmeas₂ : ((stageHaarMeasure I_inf H μ h₂).comap ι₁₂) B =
      stageHaarMeasure I_inf H μ h₁ B := by
    rw [hm_ι₁₂.comap_apply, stageHaarMeasure_def,
      Measure.map_apply (e₂.symm.continuous.measurable (f := ⇑e₂.symm))
        (hm_ι₁₂.measurableSet_image.mpr hB_meas),
      hpre₂, stageProdMeasure, Measure.prod_prod, smul_apply, smul_eq_mul, Measure.pi_pi,
      measure_univ, mul_one, hprod_split, mul_left_comm, hpref_split, hmeas₁, mul_comm]
  obtain ⟨hne0, hnetop⟩ := stagePrefactor_ne_zero_and_ne_top I_inf H hOpen hCompact μ hμ_norm h₁
  refine eq_of_isMulLeftInvariant_apply_eq _ _ ?_ ?_ hmeas₂
  · rw [hmeas₁]; exact ENNReal.mul_pos hne0 (Finset.prod_ne_zero_iff.mpr fun ν _ ↦ (hK_pos ν).ne')
  · rw [hmeas₁]
    exact ENNReal.mul_ne_top hnetop (ENNReal.prod_ne_top fun ν _ ↦ (hK_comp ν).measure_lt_top.ne)

/-- Canonical finite stage containing `I_inf` and all places where `μ ν (H ν) ≠ 1`. -/
def defaultStage (μ : ∀ ν, Measure (G ν)) : Finset I :=
  if h : {ν : I | μ ν (H ν) ≠ 1}.Finite then I_inf ∪ h.toFinset else I_inf

omit [∀ ν, TopologicalSpace (G ν)] in
theorem subset_defaultStage (μ : ∀ ν, Measure (G ν)) :
    I_inf ⊆ defaultStage I_inf H μ := by
  dsimp [defaultStage]; split_ifs
  · exact Finset.subset_union_left
  · exact Subset.rfl

/-- The **restricted-product left Haar measure** $dg = \prod_\nu dg_\nu$ on
`RestrictedDirectProduct I_inf G H`, constructed by summing left coset translates of
`stageHaarMeasure` over the quotient by `stageSubgroup I_inf H (defaultStage I_inf H μ)`. -/
def restrictedHaarMeasure
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    (μ : ∀ ν, Measure (G ν)) : Measure (RestrictedDirectProduct I_inf G H) :=
  Measure.sum fun q : RestrictedDirectProduct I_inf G H ⧸
      stageSubgroup I_inf H (defaultStage I_inf H μ) ↦
    (stageHaarMeasure I_inf H μ (subset_defaultStage I_inf H μ)).map
      fun u : stageSubgroup I_inf H (defaultStage I_inf H μ) ↦
        Quotient.out q * (u : RestrictedDirectProduct I_inf G H)

/-- Existence of the restricted-product left Haar measure. -/
theorem isHaarMeasure_restrictedHaarMeasure [Countable I]
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, SecondCountableTopology (G ν)]
    [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1) :
    IsHaarMeasure (restrictedHaarMeasure I_inf H μ) := by
  let U₀ := stageSubgroup I_inf H (defaultStage I_inf H μ)
  let μ₀ := stageHaarMeasure I_inf H μ (subset_defaultStage I_inf H μ)
  have _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
  have _ := locallyCompactSpace_restrictedDirectProduct I_inf H hOpen hCompact
  have _ := secondCountableTopology_restrictedDirectProduct I_inf H hOpen
  have hU₀_open := isOpen_stageSubgroup I_inf H hOpen (defaultStage I_inf H μ)
  have hU₀_closed := U₀.isClosed_of_isOpen hU₀_open
  have _ := isHaarMeasure_stageHaarMeasure I_inf H hOpen hCompact μ hμ_norm
    (subset_defaultStage I_inf H μ)
  let φ : (RestrictedDirectProduct I_inf G H ⧸ U₀) → U₀ → RestrictedDirectProduct I_inf G H :=
    fun q u ↦ Quotient.out q * (u : RestrictedDirectProduct I_inf G H)
  have hφ_cont : ∀ q, Continuous (φ q) := fun _ ↦ continuous_const.mul continuous_subtype_val
  have hφ_meas : ∀ q, Measurable (φ q) := fun q ↦ (hφ_cont q).measurable
  have _ : IsMulLeftInvariant (restrictedHaarMeasure I_inf H μ) := by
    refine ⟨fun g ↦ ?_⟩
    change (Measure.sum fun q ↦ μ₀.map (φ q)).map (g * ·) = Measure.sum fun q ↦ μ₀.map (φ q)
    rw [Measure.map_sum (measurable_const_mul g).aemeasurable]
    have hstep : ∀ q : RestrictedDirectProduct I_inf G H ⧸ U₀,
        (μ₀.map (φ q)).map (g * ·) = μ₀.map (φ (g • q)) := fun q ↦ by
      rw [Measure.map_map (measurable_const_mul g) (hφ_meas q)]
      have hmem : (Quotient.out (g • q))⁻¹ * (g * Quotient.out q) ∈ U₀ := by
        have hmk : QuotientGroup.mk (s := U₀) (Quotient.out (g • q)) =
            QuotientGroup.mk (s := U₀) (g * Quotient.out q) := by
          change QuotientGroup.mk (s := U₀) (Quotient.out (g • q)) =
            g • QuotientGroup.mk (s := U₀) (Quotient.out q)
          rw [QuotientGroup.out_eq', QuotientGroup.out_eq']
        exact QuotientGroup.eq.mp hmk
      let u₀ : U₀ := ⟨(Quotient.out (g • q))⁻¹ * (g * Quotient.out q), hmem⟩
      have hcomp : ((g * ·) ∘ φ q) = φ (g • q) ∘ (u₀ * ·) := by ext u; simp [φ, u₀, mul_assoc]
      rw [hcomp, ← Measure.map_map (hφ_meas (g • q)) (measurable_const_mul u₀),
        map_mul_left_eq_self μ₀ u₀]
    simp_rw [hstep]
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA]
    exact (MulAction.toPerm g).tsum_eq (fun q ↦ (μ₀.map (φ q)) A)
  have _ : IsOpenPosMeasure (restrictedHaarMeasure I_inf H μ) := by
    refine ⟨fun V hV ⟨g, hgV⟩ ↦ ne_of_gt ?_⟩
    let q : RestrictedDirectProduct I_inf G H ⧸ U₀ := QuotientGroup.mk g
    have hgq : (Quotient.out q)⁻¹ * g ∈ U₀ := by rw [← QuotientGroup.eq]; simp [q]
    calc (0 : ℝ≥0∞)
        < μ₀ (φ q ⁻¹' V) :=
          ((hφ_cont q).isOpen_preimage V hV).measure_pos μ₀
            ⟨⟨(Quotient.out q)⁻¹ * g, hgq⟩, by change Quotient.out q * _ ∈ V; simpa using hgV⟩
      _ = (μ₀.map (φ q)) V := (Measure.map_apply (hφ_meas q) hV.measurableSet).symm
      _ ≤ (Measure.sum fun q' ↦ μ₀.map (φ q')) V := Measure.le_sum (fun q' ↦ μ₀.map (φ q')) q V
      _ = restrictedHaarMeasure I_inf H μ V := rfl
  have _ : IsFiniteMeasureOnCompacts (restrictedHaarMeasure I_inf H μ) := by
    refine ⟨fun K hK ↦ ?_⟩
    obtain ⟨F, hKF⟩ := hK.elim_finite_subcover
      (fun q : RestrictedDirectProduct I_inf G H ⧸ U₀ ↦
        (fun x ↦ (Quotient.out q)⁻¹ * x) ⁻¹' (U₀ : Set _))
      (fun _ ↦ hU₀_open.preimage (continuous_const.mul continuous_id))
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨QuotientGroup.mk x, by
        change (Quotient.out _)⁻¹ * x ∈ U₀; rw [← QuotientGroup.eq]; simp⟩)
    have hclosed_emb : ∀ q, Topology.IsClosedEmbedding (φ q) := fun q ↦
      (Homeomorph.mulLeft (Quotient.out q)).isClosedEmbedding.comp
        (Topology.IsClosedEmbedding.subtypeVal hU₀_closed)
    have hdisj : ∀ q ∉ F, μ₀ (φ q ⁻¹' K) = 0 := fun q hqF ↦ by
      have hemp : φ q ⁻¹' K = ∅ := by
        ext u; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]; intro huK
        rcases Set.mem_iUnion₂.mp (hKF huK) with ⟨q', hq'F, huW⟩
        have hmem2 : (Quotient.out q')⁻¹ * Quotient.out q ∈ U₀ := by
          have hw : (Quotient.out q')⁻¹ * (Quotient.out q * (u : _)) ∈ U₀ := huW
          simpa [mul_assoc] using U₀.mul_mem hw (U₀.inv_mem u.2)
        have hqq' : q' = q := by simpa using QuotientGroup.eq.mpr hmem2
        exact hqF (hqq' ▸ hq'F)
      simp [hemp]
    calc restrictedHaarMeasure I_inf H μ K
        = ∑' q, (μ₀.map (φ q)) K := by
          rw [restrictedHaarMeasure, Measure.sum_apply _ hK.isClosed.measurableSet]
      _ = ∑ q ∈ F, μ₀ (φ q ⁻¹' K) := by
          rw [← tsum_eq_sum (L := .unconditional _) (f := fun q ↦ μ₀ (φ q ⁻¹' K)) hdisj]
          congr 1; ext q; exact Measure.map_apply (hφ_meas q) hK.isClosed.measurableSet
      _ < ⊤ := ENNReal.sum_lt_top.mpr fun q _ ↦
          ((hclosed_emb q).isCompact_preimage hK).measure_lt_top
  exact ⟨⟩

private lemma restrictedHaarMeasure_comap_defaultStage [Countable I]
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, SecondCountableTopology (G ν)]
    [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1) :
    (restrictedHaarMeasure I_inf H μ).comap
      (stageSubgroup I_inf H (defaultStage I_inf H μ)).subtype =
      stageHaarMeasure I_inf H μ (subset_defaultStage I_inf H μ) := by
  have _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
  let U₀ := stageSubgroup I_inf H (defaultStage I_inf H μ)
  let μ₀ := stageHaarMeasure I_inf H μ (subset_defaultStage I_inf H μ)
  have _ := isHaarMeasure_stageHaarMeasure I_inf H hOpen hCompact μ hμ_norm
    (subset_defaultStage I_inf H μ)
  have hm_sub : MeasurableEmbedding U₀.subtype :=
    MeasurableEmbedding.subtype_coe
      (U₀.isClosed_of_isOpen
        (isOpen_stageSubgroup I_inf H hOpen (defaultStage I_inf H μ))).measurableSet
  refine Measure.ext fun A hA ↦ ?_
  rw [hm_sub.comap_apply, restrictedHaarMeasure,
    Measure.sum_apply _ (hm_sub.measurableSet_image.mpr hA)]
  let q₁ : RestrictedDirectProduct I_inf G H ⧸ U₀ := QuotientGroup.mk 1
  rw [tsum_eq_single q₁]
  · rw [Measure.map_apply (by fun_prop) (hm_sub.measurableSet_image.mpr hA)]
    have hq₁ : Quotient.out q₁ ∈ U₀ := by
      simpa using U₀.inv_mem (QuotientGroup.eq.mp (Quotient.out_eq q₁))
    let u₁ : U₀ := ⟨Quotient.out q₁, hq₁⟩
    have hpre : (fun u : U₀ ↦ Quotient.out q₁ * (u : RestrictedDirectProduct I_inf G H)) ⁻¹'
        (U₀.subtype '' A) = (u₁ * ·) ⁻¹' A := by
      ext u; simp only [Set.mem_preimage, Subgroup.coe_subtype, Set.mem_image, u₁]
      exact ⟨by rintro ⟨x, hx, hxu⟩; have : u₁ * u = x := Subtype.ext hxu.symm; rwa [this],
        fun hu ↦ ⟨u₁ * u, hu, rfl⟩⟩
    rw [hpre, measure_preimage_mul]
  · intro q hq
    rw [Measure.map_apply (by fun_prop) (hm_sub.measurableSet_image.mpr hA)]
    have hemp : (fun u : U₀ ↦ Quotient.out q * (u : RestrictedDirectProduct I_inf G H)) ⁻¹'
        (U₀.subtype '' A) = ∅ := by
      ext u; simp only [Set.mem_preimage, Subgroup.coe_subtype, Set.mem_image,
        Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x _ hxu
      have hqU₀ : Quotient.out q ∈ U₀ := by
        rw [eq_mul_inv_of_mul_eq hxu.symm]; exact U₀.mul_mem x.2 (U₀.inv_mem u.2)
      apply hq
      have hmk : QuotientGroup.mk (Quotient.out q) = q₁ :=
        QuotientGroup.eq.mpr (by simpa using U₀.inv_mem hqU₀)
      simpa [Quotient.out_eq] using hmk
    rw [hemp, measure_empty]

private lemma eq_of_isMulLeftInvariant_comap_eq
    {G₀ : Type*} [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
    [LocallyCompactSpace G₀] [SecondCountableTopology G₀]
    [MeasurableSpace G₀] [BorelSpace G₀]
    (m₁ m₂ : Measure G₀) [IsHaarMeasure m₁] [IsHaarMeasure m₂]
    {U : Subgroup G₀} (hU : IsOpen (U : Set G₀))
    (hcomap : m₁.comap U.subtype = m₂.comap U.subtype) :
    m₁ = m₂ := by
  have _ : LocallyCompactSpace U := (U.isClosed_of_isOpen hU).locallyCompactSpace
  have _ := isHaarMeasure_comap_openMonoidHom U.subtype hU.isOpenEmbedding_subtypeVal m₂
  have hm : MeasurableEmbedding U.subtype :=
    MeasurableEmbedding.subtype_coe (U.isClosed_of_isOpen hU).measurableSet
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : U)
  have hK_pos : 0 < m₂ (U.subtype '' K) := hm.comap_apply m₂ K ▸
    (isOpen_interior.measure_pos _ ⟨1, mem_interior_iff_mem_nhds.mpr hK_nhds⟩).trans_le
      (measure_mono interior_subset)
  refine eq_of_isMulLeftInvariant_apply_eq m₁ m₂ hK_pos
    (hm.comap_apply m₂ K ▸ hK_comp.measure_lt_top.ne) ?_
  rw [← hm.comap_apply, ← hm.comap_apply, hcomap]

/-- **Stage restriction identity**: for EVERY finite set `S ⊇ I_inf`, pulling back
`restrictedHaarMeasure I_inf H μ` to `stageSubgroup I_inf H S` equals
`stageHaarMeasure I_inf H μ hS`. -/
theorem restrictedHaarMeasure_comap_stageSubgroup [Countable I]
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, SecondCountableTopology (G ν)]
    [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S : Finset I} (hS : I_inf ⊆ S) :
    (restrictedHaarMeasure I_inf H μ).comap (stageSubgroup I_inf H S).subtype =
      stageHaarMeasure I_inf H μ hS := by
  let S₀ := defaultStage I_inf H μ
  let S' := S ∪ S₀
  have hS'_sub : I_inf ⊆ S' := hS.trans Finset.subset_union_left
  have _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
  have _ := locallyCompactSpace_restrictedDirectProduct I_inf H hOpen hCompact
  have _ := secondCountableTopology_restrictedDirectProduct I_inf H hOpen
  have _ := isHaarMeasure_restrictedHaarMeasure I_inf H hOpen hCompact μ hμ_norm
  have hS₀_open := isOpen_stageSubgroup I_inf H hOpen S₀
  have hS'_open := isOpen_stageSubgroup I_inf H hOpen S'
  have hS'_closed := (stageSubgroup I_inf H S').isClosed_of_isOpen hS'_open
  have _ : LocallyCompactSpace (stageSubgroup I_inf H S') := hS'_closed.locallyCompactSpace
  have _ : SecondCountableTopology (stageSubgroup I_inf H S') :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ := isHaarMeasure_comap_openMonoidHom (stageSubgroup I_inf H S').subtype
    hS'_open.isOpenEmbedding_subtypeVal (restrictedHaarMeasure I_inf H μ)
  have _ := isHaarMeasure_stageHaarMeasure I_inf H hOpen hCompact μ hμ_norm hS'_sub
  let ι₀ : stageSubgroup I_inf H S₀ →* stageSubgroup I_inf H S' :=
    Subgroup.inclusion (stageSubgroup_mono I_inf H Finset.subset_union_right)
  have hemb₀ : Topology.IsOpenEmbedding ι₀ := openSubgroup_inclusion_isOpenEmbedding
    (stageSubgroup_mono I_inf H Finset.subset_union_right) hS₀_open
  have hm_S' : MeasurableEmbedding (stageSubgroup I_inf H S').subtype :=
    MeasurableEmbedding.subtype_coe hS'_closed.measurableSet
  have hm_S₀ : MeasurableEmbedding (stageSubgroup I_inf H S₀).subtype :=
    MeasurableEmbedding.subtype_coe
      ((stageSubgroup I_inf H S₀).isClosed_of_isOpen hS₀_open).measurableSet
  have _ : LocallyCompactSpace (stageSubgroup I_inf H S₀) :=
    ((stageSubgroup I_inf H S₀).isClosed_of_isOpen hS₀_open).locallyCompactSpace
  have _ := isHaarMeasure_stageHaarMeasure I_inf H hOpen hCompact μ hμ_norm
    (subset_defaultStage I_inf H μ)
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : stageSubgroup I_inf H S₀)
  have hK₀_pos : 0 < stageHaarMeasure I_inf H μ (subset_defaultStage I_inf H μ) K₀ :=
    (isOpen_interior.measure_pos _ ⟨1, mem_interior_iff_mem_nhds.mpr hK₀_nhds⟩).trans_le
      (measure_mono interior_subset)
  have hB₀_eq : ((restrictedHaarMeasure I_inf H μ).comap
      (stageSubgroup I_inf H S').subtype) (ι₀ '' K₀) =
      stageHaarMeasure I_inf H μ hS'_sub (ι₀ '' K₀) := by
    rw [hm_S'.comap_apply, ← hemb₀.measurableEmbedding.comap_apply,
      stageHaarMeasure_comap_inclusion I_inf H hOpen hCompact μ hμ_norm
        (subset_defaultStage I_inf H μ) Finset.subset_union_right,
      ← restrictedHaarMeasure_comap_defaultStage I_inf H hOpen hCompact μ hμ_norm,
      hm_S₀.comap_apply, Set.image_image]; rfl
  have heq_S' : (restrictedHaarMeasure I_inf H μ).comap (stageSubgroup I_inf H S').subtype =
      stageHaarMeasure I_inf H μ hS'_sub := by
    refine eq_of_isMulLeftInvariant_apply_eq _ _ ?_ ?_ hB₀_eq
    · rw [← hemb₀.measurableEmbedding.comap_apply,
        stageHaarMeasure_comap_inclusion I_inf H hOpen hCompact μ hμ_norm
          (subset_defaultStage I_inf H μ) Finset.subset_union_right]; exact hK₀_pos
    · exact (hK₀_comp.image hemb₀.continuous).measure_lt_top.ne
  let ιS : stageSubgroup I_inf H S →* stageSubgroup I_inf H S' :=
    Subgroup.inclusion (stageSubgroup_mono I_inf H Finset.subset_union_left)
  have hm_ιS : MeasurableEmbedding ιS :=
    (openSubgroup_inclusion_isOpenEmbedding (stageSubgroup_mono I_inf H Finset.subset_union_left)
      (isOpen_stageSubgroup I_inf H hOpen S)).measurableEmbedding
  have hm_S : MeasurableEmbedding (stageSubgroup I_inf H S).subtype :=
    MeasurableEmbedding.subtype_coe
      ((stageSubgroup I_inf H S).isClosed_of_isOpen
        (isOpen_stageSubgroup I_inf H hOpen S)).measurableSet
  have hcomap_S : ((restrictedHaarMeasure I_inf H μ).comap
      (stageSubgroup I_inf H S').subtype).comap ιS =
      (restrictedHaarMeasure I_inf H μ).comap (stageSubgroup I_inf H S).subtype := by
    refine Measure.ext fun A hA ↦ ?_
    rw [hm_ιS.comap_apply, hm_S'.comap_apply, hm_S.comap_apply, Set.image_image]; rfl
  rw [← hcomap_S, heq_S',
    stageHaarMeasure_comap_inclusion I_inf H hOpen hCompact μ hμ_norm hS Finset.subset_union_left]

/-- Restriction of `restrictedHaarMeasure` to `(stageSubgroup I_inf H S : Set _)` equals the
pushforward of `stageHaarMeasure` along `Subtype.val`. -/
theorem restrictedHaarMeasure_restrict_stageSubgroup [Countable I]
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, SecondCountableTopology (G ν)]
    [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S : Finset I} (hS : I_inf ⊆ S) :
    (restrictedHaarMeasure I_inf H μ).restrict
      (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)) =
      (stageHaarMeasure I_inf H μ hS).map Subtype.val := by
  have _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
  have hm_val : MeasurableEmbedding
      (Subtype.val : stageSubgroup I_inf H S → RestrictedDirectProduct I_inf G H) :=
    MeasurableEmbedding.subtype_coe
      ((stageSubgroup I_inf H S).isClosed_of_isOpen
        (isOpen_stageSubgroup I_inf H hOpen S)).measurableSet
  rw [← restrictedHaarMeasure_comap_stageSubgroup I_inf H hOpen hCompact μ hμ_norm hS]
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.restrict_apply hA, Measure.map_apply hm_val.measurable hA]
  change (restrictedHaarMeasure I_inf H μ) (A ∩ (stageSubgroup I_inf H S : Set _)) =
    ((restrictedHaarMeasure I_inf H μ).comap
      (Subtype.val : stageSubgroup I_inf H S → RestrictedDirectProduct I_inf G H))
      (Subtype.val ⁻¹' A)
  rw [hm_val.comap_apply]
  congr 1; ext x; simp

/-- **Uniqueness of the restricted-product Haar measure**: any left Haar measure
`μ'` on `RestrictedDirectProduct I_inf G H` whose pullback to some finite stage `S ⊇ I_inf` agrees
with `stageHaarMeasure I_inf H μ hS` equals `restrictedHaarMeasure I_inf H μ`. -/
theorem unique_restrictedHaarMeasure [Countable I]
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, SecondCountableTopology (G ν)]
    [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    (μ' : Measure (RestrictedDirectProduct I_inf G H)) [IsHaarMeasure μ']
    {S : Finset I} (hS : I_inf ⊆ S)
    (hμ'_stage : μ'.comap (stageSubgroup I_inf H S).subtype = stageHaarMeasure I_inf H μ hS) :
    μ' = restrictedHaarMeasure I_inf H μ := by
  have _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
  have _ := locallyCompactSpace_restrictedDirectProduct I_inf H hOpen hCompact
  have _ := secondCountableTopology_restrictedDirectProduct I_inf H hOpen
  have _ := isHaarMeasure_restrictedHaarMeasure I_inf H hOpen hCompact μ hμ_norm
  refine eq_of_isMulLeftInvariant_comap_eq μ' (restrictedHaarMeasure I_inf H μ)
    (isOpen_stageSubgroup I_inf H hOpen S) ?_
  rw [hμ'_stage, restrictedHaarMeasure_comap_stageSubgroup I_inf H hOpen hCompact μ hμ_norm hS]

end RestrictedHaar

end StageAndRestrictedHaar

/-! ### Section 2: Stage Exhaustion and Pure Tensor Products (`\label{prop3}`(i)–(ii)) -/

section StageExhaustionAndTensors

variable {I : Type*} (I_inf : Finset I) {G : I → Type*} [∀ ν, Group (G ν)]
  [∀ ν, TopologicalSpace (G ν)] [∀ ν, MeasurableSpace (G ν)] (H : ∀ ν, Subgroup (G ν))

/-- **Stage exhaustion for $L^1$ functions (`\label{prop3}`(i))**. -/
theorem tendsto_integral_stageSubgroup_of_integrable [Countable I]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (_hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν))
    (_hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : RestrictedDirectProduct I_inf G H → E}
    (hf : Integrable f (restrictedHaarMeasure I_inf H μ)) :
    Tendsto
      (fun S : Finset I ↦
        ∫ g in (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)),
          f g ∂(restrictedHaarMeasure I_inf H μ))
      atTop (nhds (∫ g, f g ∂(restrictedHaarMeasure I_inf H μ))) := by
  have h_eq : ∀ S : Finset I,
      ∫ g in (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)),
        f g ∂(restrictedHaarMeasure I_inf H μ) =
      ∫ g, (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)).indicator f g
        ∂(restrictedHaarMeasure I_inf H μ) := fun S ↦
    (integral_indicator (isOpen_stageSubgroup I_inf H hOpen S).measurableSet).symm
  simp_rw [h_eq]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun g ↦ ‖f g‖)
    (Eventually.of_forall fun S ↦
      hf.aestronglyMeasurable.indicator (isOpen_stageSubgroup I_inf H hOpen S).measurableSet)
    (Eventually.of_forall fun S ↦ Eventually.of_forall fun g ↦ norm_indicator_le_norm_self f g)
    hf.norm (Eventually.of_forall fun g ↦ ?_)
  have hfin : {ν : I | g ν ∉ refSubgroup I_inf H ν}.Finite := Filter.mem_cofinite.mp g.2
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨hfin.toFinset, fun S hS ↦ ?_⟩)
  have hgS : g ∈ stageSubgroup I_inf H S := fun ν hν ↦ by
    by_contra hxν; exact hν (hS (hfin.mem_toFinset.mpr hxν))
  exact (Set.indicator_of_mem hgS f).symm

omit [∀ ν, MeasurableSpace (G ν)] in
/-- **Stage exhaustion for nonnegative measurable functions (`\label{prop3}`(i))**. -/
theorem lintegral_eq_iSup_stageSubgroup [Countable I]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (f : RestrictedDirectProduct I_inf G H → ℝ≥0∞) (hf : Measurable f)
    (dg : Measure (RestrictedDirectProduct I_inf G H)) :
    ∫⁻ g, f g ∂dg =
      ⨆ S : {S : Finset I // I_inf ⊆ S},
        ∫⁻ g in (stageSubgroup I_inf H S.1 : Set (RestrictedDirectProduct I_inf G H)),
          f g ∂dg := by
  refine le_antisymm ?_ (iSup_le fun S ↦ setLIntegral_le_lintegral _ _)
  let enc : Encodable I := Encodable.ofCountable I
  let A : ℕ → Finset I := Nat.rec I_inf fun n acc ↦ acc ∪ (@Encodable.decode₂ I enc n).toFinset
  have hA_sub : ∀ n, I_inf ⊆ A n := fun n ↦ by
    induction n with
    | zero => exact Subset.rfl
    | succ _ ih => exact ih.trans Finset.subset_union_left
  have hA_mono : Monotone A := monotone_nat_of_le_succ fun _ ↦ Finset.subset_union_left
  let S_seq : ℕ → {S : Finset I // I_inf ⊆ S} := fun n ↦ ⟨A n, hA_sub n⟩
  let f_seq : ℕ → RestrictedDirectProduct I_inf G H → ℝ≥0∞ := fun n ↦
    (stageSubgroup I_inf H (S_seq n).1 : Set (RestrictedDirectProduct I_inf G H)).indicator f
  have hf_meas : ∀ n, Measurable (f_seq n) := fun n ↦
    hf.indicator (isOpen_stageSubgroup I_inf H hOpen (S_seq n).1).measurableSet
  have hf_mono : Monotone f_seq := fun m n hmn g ↦ by
    dsimp [f_seq]
    by_cases hg : g ∈ stageSubgroup I_inf H (S_seq m).1
    · rw [Set.indicator_of_mem hg,
        Set.indicator_of_mem (stageSubgroup_mono I_inf H (hA_mono hmn) hg)]
    · rw [Set.indicator_of_notMem hg]; exact bot_le
  have hf_tendsto : ∀ g, Tendsto (fun n ↦ f_seq n g) atTop (nhds (f g)) := fun g ↦ by
    have hfin : {ν : I | g ν ∉ refSubgroup I_inf H ν}.Finite := Filter.mem_cofinite.mp g.2
    refine tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨(hfin.toFinset.sup (@Encodable.encode I enc)) + 1, fun n hn ↦ ?_⟩)
    have hgN : g ∈ stageSubgroup I_inf H (S_seq n).1 := fun ν hν ↦ by
      by_contra hxν
      have hlt : @Encodable.encode I enc ν < n :=
        lt_of_lt_of_le
          (Nat.lt_succ_of_le (Finset.le_sup (hfin.mem_toFinset.mpr hxν))) hn
      have hsub_A : ∀ m, @Encodable.encode I enc ν < m → ν ∈ A m := by
        intro m hkm; induction m with
        | zero => omega
        | succ m ih =>
          dsimp [A]; rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt' | heq
          · exact Finset.mem_union_left _ (ih hlt')
          · refine Finset.mem_union_right _ ?_
            simp only [Option.mem_toFinset, Option.mem_def]
            rw [← heq]
            exact @Encodable.decode₂_encode I enc ν
      exact hν (hsub_A n hlt)
    exact (Set.indicator_of_mem hgN f).symm
  have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := dg)
    (fun n ↦ (hf_meas n).aemeasurable)
    (Eventually.of_forall fun g m n hmn ↦ hf_mono hmn g)
    (Eventually.of_forall hf_tendsto)
  have hmono_int : Monotone fun n ↦ ∫⁻ g, f_seq n g ∂dg :=
    fun _ _ hmn ↦ lintegral_mono fun g ↦ hf_mono hmn g
  calc ∫⁻ g, f g ∂dg
      = ⨆ n : ℕ, ∫⁻ g, f_seq n g ∂dg := tendsto_nhds_unique hlim (tendsto_atTop_iSup hmono_int)
    _ ≤ ⨆ S : {S : Finset I // I_inf ⊆ S},
          ∫⁻ g in (stageSubgroup I_inf H S.1 : Set (RestrictedDirectProduct I_inf G H)),
            f g ∂dg := iSup_le fun n ↦ by
        rw [lintegral_indicator (isOpen_stageSubgroup I_inf H hOpen (S_seq n).1).measurableSet]
        exact le_iSup (fun S : {S : Finset I // I_inf ⊆ S} ↦
          ∫⁻ g in (stageSubgroup I_inf H S.1 : Set _), f g ∂dg) (S_seq n)

/-- **Pure tensor product** $f(g) = \prod_\nu f_\nu(g_\nu)$ on
`RestrictedDirectProduct I_inf G H`. -/
@[expose] def restrictedTensorProd (f : ∀ ν, G ν → ℂ) (g : RestrictedDirectProduct I_inf G H) : ℂ :=
  ∏ᶠ ν, f ν (g ν)

omit [∀ ν, TopologicalSpace (G ν)] [∀ ν, MeasurableSpace (G ν)] in
lemma restrictedTensorProd_def (f : ∀ ν, G ν → ℂ) (g : RestrictedDirectProduct I_inf G H) :
    restrictedTensorProd I_inf H f g = ∏ᶠ ν, f ν (g ν) := rfl

omit [∀ ν, TopologicalSpace (G ν)] [∀ ν, MeasurableSpace (G ν)] in
@[simp, grind =]
theorem restrictedTensorProd_apply (f : ∀ ν, G ν → ℂ) (g : RestrictedDirectProduct I_inf G H) :
    restrictedTensorProd I_inf H f g = ∏ᶠ ν, f ν (g ν) := rfl

omit [∀ ν, TopologicalSpace (G ν)] [∀ ν, MeasurableSpace (G ν)] in
/-- On `stageSubgroup I_inf H S` (`I_inf ⊆ S`), `restrictedTensorProd I_inf H f g` reduces to
`∏ ν ∈ S, f ν (g ν)` whenever `f ν` equals `1` on `H ν` outside `S`. -/
theorem restrictedTensorProd_eq_prod_of_mem_stageSubgroup {f : ∀ ν, G ν → ℂ} {S : Finset I}
    (hS : I_inf ⊆ S) (hf_unram : ∀ ν ∉ S, ∀ h ∈ H ν, f ν h = 1)
    {g : RestrictedDirectProduct I_inf G H} (hg : g ∈ stageSubgroup I_inf H S) :
    restrictedTensorProd I_inf H f g = ∏ ν ∈ S, f ν (g ν) := by
  rw [restrictedTensorProd_apply]
  refine finprod_eq_prod_of_mulSupport_subset _ fun ν hν ↦ ?_
  by_contra hnotS
  exact hν (hf_unram ν hnotS (g ν) ((mem_stageSubgroup_iff_of_subset I_inf H hS).mp hg ν hnotS))

private lemma continuous_finset_prod_complex {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [∀ ν, MeasurableSpace (G ν)] in
/-- **Continuity of pure tensors (`\label{prop3}`(ii))**. -/
theorem continuous_restrictedTensorProd
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    {f : ∀ ν, G ν → ℂ} (hf_cont : ∀ ν, Continuous (f ν))
    {S₀ : Finset I} (hf_unram : ∀ ν ∉ S₀, ∀ h ∈ H ν, f ν h = 1) :
    Continuous (restrictedTensorProd I_inf H f) := by
  rw [continuous_iff_continuousAt]; intro g
  have hfin : {ν : I | g ν ∉ refSubgroup I_inf H ν}.Finite := Filter.mem_cofinite.mp g.2
  let S := I_inf ∪ S₀ ∪ hfin.toFinset
  have hS_inf : I_inf ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hS_S₀ : S₀ ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hgS : g ∈ stageSubgroup I_inf H S := fun ν hν ↦ by
    by_contra hxν; exact hν (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hxν))
  have hcont_fin : Continuous fun x : RestrictedDirectProduct I_inf G H ↦ ∏ ν ∈ S, f ν (x ν) :=
    continuous_finset_prod_complex S _
      fun ν _ ↦ (hf_cont ν).comp (RestrictedProduct.continuous_eval ν)
  exact hcont_fin.continuousAt.congr
    (Filter.mem_of_superset ((isOpen_stageSubgroup I_inf H hOpen S).mem_nhds hgS) fun x hx ↦
      (restrictedTensorProd_eq_prod_of_mem_stageSubgroup I_inf H hS_inf
        (fun ν hν ↦ hf_unram ν fun hm ↦ hν (hS_S₀ hm)) hx).symm)

private lemma integrable_and_integral_fin_pi_prod
    (n : ℕ) {Y : Fin n → Type*} [∀ i, MeasurableSpace (Y i)]
    (ν : ∀ i, Measure (Y i)) [∀ i, SigmaFinite (ν i)]
    (g : ∀ i, Y i → ℂ) (hg : ∀ i, Integrable (g i) (ν i)) :
    Integrable (fun z : ∀ i, Y i ↦ ∏ i, g i (z i)) (Measure.pi ν) ∧
      (∫ z : ∀ i, Y i, ∏ i, g i (z i) ∂Measure.pi ν) = ∏ i, ∫ w, g i w ∂ν i := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero]
    have hfin : IsFiniteMeasure (Measure.pi ν) :=
      ⟨by rw [Measure.pi_univ]; simp⟩
    exact ⟨integrable_const (1 : ℂ), by
      rw [← setIntegral_univ, setIntegral_const, Measure.real, Measure.pi_univ]; simp⟩
  | succ n ih =>
    obtain ⟨ih_int, ih_eq⟩ := ih
      (fun j : Fin n ↦ ν ((0 : Fin (n + 1)).succAbove j))
      (fun j ↦ g ((0 : Fin (n + 1)).succAbove j))
      (fun j ↦ hg ((0 : Fin (n + 1)).succAbove j))
    let e₀ := MeasurableEquiv.piFinSuccAbove Y 0
    let mp₀ := measurePreserving_piFinSuccAbove ν 0
    have hprod_int : Integrable (fun p : Y 0 × (∀ j : Fin n, Y ((0 : Fin (n + 1)).succAbove j)) ↦
        g 0 p.1 * ∏ j : Fin n, g ((0 : Fin (n + 1)).succAbove j) (p.2 j))
        ((ν 0).prod (Measure.pi fun j : Fin n ↦ ν ((0 : Fin (n + 1)).succAbove j))) :=
      (hg 0).mul_prod ih_int
    have hcomp₀ : (fun z : ∀ i : Fin (n + 1), Y i ↦
        g 0 (e₀ z).1 * ∏ j : Fin n, g ((0 : Fin (n + 1)).succAbove j) ((e₀ z).2 j)) =
        fun z ↦ ∏ i : Fin (n + 1), g i (z i) := funext fun z ↦ by
      rw [Fin.prod_univ_succAbove _ 0]; rfl
    refine ⟨hcomp₀ ▸ (mp₀.integrable_comp_emb e₀.measurableEmbedding).mpr hprod_int, ?_⟩
    rw [← hcomp₀]
    have hid := (measurePreserving_piFinSuccAbove ν 0).integral_comp'
      (fun p : Y 0 × (∀ j : Fin n, Y ((0 : Fin (n + 1)).succAbove j)) ↦
        g 0 p.1 * ∏ j : Fin n, g ((0 : Fin (n + 1)).succAbove j) (p.2 j))
    have hmul := integral_prod_mul
      (μ := ν 0) (ν := Measure.pi fun j : Fin n ↦ ν ((0 : Fin (n + 1)).succAbove j))
      (f := g 0) (g := fun z : ∀ j : Fin n, Y ((0 : Fin (n + 1)).succAbove j) ↦
        ∏ j : Fin n, g ((0 : Fin (n + 1)).succAbove j) (z j))
    rw [hid, hmul, ih_eq, Fin.prod_univ_succAbove _ 0]

private lemma integrable_and_integral_fintype_pi_prod {α : Type*} [Fintype α] {X : α → Type*}
    [∀ a, MeasurableSpace (X a)] (μ : ∀ a, Measure (X a)) [∀ a, SigmaFinite (μ a)]
    (f : ∀ a, X a → ℂ) (hf : ∀ a, Integrable (f a) (μ a)) :
    Integrable (fun x : ∀ a, X a ↦ ∏ a, f a (x a)) (Measure.pi μ) ∧
      (∫ x : ∀ a, X a, ∏ a, f a (x a) ∂Measure.pi μ) = ∏ a, ∫ y, f a y ∂μ a := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  obtain ⟨hfin_int, hfin_eq⟩ := integrable_and_integral_fin_pi_prod (Fintype.card α)
    (fun i ↦ μ (e i)) (fun i ↦ f (e i)) (fun i ↦ hf (e i))
  let mp := measurePreserving_piCongrLeft (fun a ↦ μ a) e
  have hcomp_e : (fun z : ∀ i, X (e i) ↦
      ∏ a : α, f a (MeasurableEquiv.piCongrLeft X e z a)) =
      fun z ↦ ∏ i, f (e i) (z i) := funext fun z ↦
    (e.prod_comp fun a ↦ f a (MeasurableEquiv.piCongrLeft X e z a)).symm.trans
      (Finset.prod_congr rfl fun i _ ↦ by rw [MeasurableEquiv.piCongrLeft_apply_apply])
  refine ⟨(mp.integrable_comp_emb (MeasurableEquiv.piCongrLeft X e).measurableEmbedding).mp ?_, ?_⟩
  · change Integrable (fun z ↦ ∏ a : α, f a (MeasurableEquiv.piCongrLeft X e z a))
      (Measure.pi fun i ↦ μ (e i))
    rwa [hcomp_e]
  · rw [← mp.integral_comp', hcomp_e, hfin_eq, ← e.prod_comp fun a ↦ ∫ y, f a y ∂μ a]

/-- **Stage integral factorization (`\label{prop3}`(ii))**. -/
theorem integral_stageSubgroup_restrictedTensorProd [Countable I]
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, SecondCountableTopology (G ν)]
    [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S : Finset I} (hS : I_inf ⊆ S) (hS_norm : ∀ ν ∉ S, μ ν (H ν) = 1)
    {f : ∀ ν, G ν → ℂ}
    (hf_int : ∀ ν ∈ S, Integrable (f ν) (μ ν))
    (hf_unram : ∀ ν ∉ S, ∀ h ∈ H ν, f ν h = 1) :
    (∫ g in (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)),
      restrictedTensorProd I_inf H f g ∂(restrictedHaarMeasure I_inf H μ)) =
      ∏ ν ∈ S, ∫ x, f ν x ∂μ ν := by
  have _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
  have _ := borelSpace_stageProd H S
  have _ : ∀ ν : {ν // ν ∉ S}, IsProbabilityMeasure (probSubgroupMeasure (μ ν.1) (H ν.1)) :=
    fun ν ↦ isProbabilityMeasure_probSubgroupMeasure (μ ν.1)
      (hOpen ν.1 fun hm ↦ ν.2 (hS hm)) (hCompact ν.1 fun hm ↦ ν.2 (hS hm))
  have _ : IsProbabilityMeasure
      (Measure.infinitePi (fun ν : {ν // ν ∉ S} ↦ probSubgroupMeasure (μ ν.1) (H ν.1))) :=
    inferInstance
  have _ : ∀ ν : S, SigmaFinite (μ ν.1) := fun ν ↦ inferInstance
  have _ : SigmaFinite (Measure.pi fun ν : S ↦ μ ν.1) := inferInstance
  obtain ⟨hpi_int, hpi_eq⟩ := integrable_and_integral_fintype_pi_prod
    (fun ν : S ↦ μ ν.1) (fun ν : S ↦ f ν.1) (fun ν : S ↦ hf_int ν.1 ν.2)
  let eS := stageSubgroupEquiv I_inf H S hS
  let ψS : (∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν) → RestrictedDirectProduct I_inf G H :=
    Subtype.val ∘ eS.symm
  have hm_val : Measurable
      (Subtype.val : stageSubgroup I_inf H S → RestrictedDirectProduct I_inf G H) :=
    (MeasurableEmbedding.subtype_coe
      ((stageSubgroup I_inf H S).isClosed_of_isOpen
        (isOpen_stageSubgroup I_inf H hOpen S)).measurableSet).measurable
  have hm_eS : Measurable (⇑eS.symm) := eS.symm.continuous.measurable (f := ⇑eS.symm)
  have hemb_ψS : MeasurableEmbedding ψS :=
    (MeasurableEmbedding.subtype_coe
      ((stageSubgroup I_inf H S).isClosed_of_isOpen
        (isOpen_stageSubgroup I_inf H hOpen S)).measurableSet).comp
      eS.symm.toHomeomorph.measurableEmbedding
  have hpref_one : (∏ᶠ ν, if ν ∉ S then μ ν (H ν) else 1) = 1 :=
    finprod_eq_one_of_forall_eq_one fun ν ↦ by by_cases hνS : ν ∈ S <;> simp [hνS, hS_norm]
  have hintegrand : ∀ p : (∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν),
      restrictedTensorProd I_inf H f (ψS p) = (∏ ν : S, f ν.1 (p.1 ν)) * (1 : ℂ) :=
    fun ⟨p₁, p₂⟩ ↦ by
      dsimp [ψS]
      change restrictedTensorProd I_inf H f (eS.symm (p₁, p₂) : _) = _
      rw [restrictedTensorProd_eq_prod_of_mem_stageSubgroup I_inf H hS hf_unram
          (eS.symm (p₁, p₂)).2,
        ← Finset.prod_attach S, mul_one]
      refine Finset.prod_congr rfl fun ν _ ↦ ?_
      have hcoord := stageSubgroupEquiv_apply_fst I_inf H S hS (eS.symm (p₁, p₂)) ν
      simpa [eS] using congrArg (f ν.1) hcoord.symm
  rw [← setIntegral_univ,
    restrictedHaarMeasure_restrict_stageSubgroup I_inf H hOpen hCompact μ hμ_norm hS,
    stageHaarMeasure_def]
  change ∫ x in univ, restrictedTensorProd I_inf H f x
    ∂((stageProdMeasure H μ S).map ⇑eS.symm).map Subtype.val = _
  rw [Measure.map_map hm_val hm_eS, setIntegral_univ]
  change ∫ x, restrictedTensorProd I_inf H f x ∂((stageProdMeasure H μ S).map ψS) = _
  rw [hemb_ψS.integral_map]
  simp_rw [hintegrand]
  rw [stageProdMeasure, hpref_one, one_smul]
  have hinter : ∫ p : (∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν),
      (∏ ν : S, f ν.1 (p.1 ν)) * (1 : ℂ)
        ∂((Measure.pi fun ν : S ↦ μ ν.1).prod
          (Measure.infinitePi fun ν : {ν // ν ∉ S} ↦ probSubgroupMeasure (μ ν.1) (H ν.1))) =
      (∫ x : ∀ ν : S, G ν, ∏ ν : S, f ν.1 (x ν) ∂Measure.pi fun ν : S ↦ μ ν.1) *
        ∫ _ : ∀ ν : {ν // ν ∉ S}, H ν, (1 : ℂ)
          ∂Measure.infinitePi fun ν : {ν // ν ∉ S} ↦ probSubgroupMeasure (μ ν.1) (H ν.1) :=
    integral_prod_mul (f := fun x : ∀ ν : S, G ν ↦ ∏ ν : S, f ν.1 (x ν))
      (g := fun _ : ∀ ν : {ν // ν ∉ S}, H ν ↦ (1 : ℂ))
  rw [hinter, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul, mul_one, hpi_eq, Finset.prod_coe_sort S (fun ν ↦ ∫ x, f ν x ∂μ ν)]

private lemma lintegral_fin_pi_prod
    (n : ℕ) {Y : Fin n → Type*} [∀ i, MeasurableSpace (Y i)]
    (ν : ∀ i, Measure (Y i)) [∀ i, SigmaFinite (ν i)]
    (g : ∀ i, Y i → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    (∫⁻ z : ∀ i, Y i, ∏ i, g i (z i) ∂Measure.pi ν) = ∏ i, ∫⁻ w, g i w ∂ν i := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, lintegral_const, Measure.pi_univ, one_mul]
  | succ n ih =>
    let e₀ := MeasurableEquiv.piFinSuccAbove Y 0
    have hcomp₀ : (fun z : ∀ i : Fin (n + 1), Y i ↦
        g 0 (e₀ z).1 * ∏ j : Fin n, g ((0 : Fin (n + 1)).succAbove j) ((e₀ z).2 j)) =
        fun z ↦ ∏ i : Fin (n + 1), g i (z i) := funext fun z ↦ by
      rw [Fin.prod_univ_succAbove _ 0]; rfl
    rw [← hcomp₀]
    have hid := (measurePreserving_piFinSuccAbove ν 0).lintegral_comp_emb
      (MeasurableEquiv.piFinSuccAbove Y 0).measurableEmbedding
      (fun p : Y 0 × (∀ j : Fin n, Y ((0 : Fin (n + 1)).succAbove j)) ↦
        g 0 p.1 * ∏ j : Fin n, g ((0 : Fin (n + 1)).succAbove j) (p.2 j))
    have hlmul := lintegral_prod_mul
      (μ := ν 0) (ν := Measure.pi fun j : Fin n ↦ ν ((0 : Fin (n + 1)).succAbove j))
      (f := g 0) (g := fun z : ∀ j : Fin n, Y ((0 : Fin (n + 1)).succAbove j) ↦
        ∏ j : Fin n, g ((0 : Fin (n + 1)).succAbove j) (z j))
      (hg 0).aemeasurable
      (Finset.measurable_prod Finset.univ fun j _ ↦
        (hg ((0 : Fin (n + 1)).succAbove j)).comp (measurable_pi_apply j)).aemeasurable
    rw [hid, hlmul,
      ih (fun j : Fin n ↦ ν ((0 : Fin (n + 1)).succAbove j))
        (fun j ↦ g ((0 : Fin (n + 1)).succAbove j))
        (fun j ↦ hg ((0 : Fin (n + 1)).succAbove j)),
      Fin.prod_univ_succAbove _ 0]

private lemma lintegral_fintype_pi_prod {α : Type*} [Fintype α] {X : α → Type*}
    [∀ a, MeasurableSpace (X a)] (μ : ∀ a, Measure (X a)) [∀ a, SigmaFinite (μ a)]
    (f : ∀ a, X a → ℝ≥0∞) (hf : ∀ a, Measurable (f a)) :
    (∫⁻ x : ∀ a, X a, ∏ a, f a (x a) ∂Measure.pi μ) = ∏ a, ∫⁻ y, f a y ∂μ a := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let mp := measurePreserving_piCongrLeft (fun a ↦ μ a) e
  have hcomp_e : (fun z : ∀ i, X (e i) ↦
      ∏ a : α, f a (MeasurableEquiv.piCongrLeft X e z a)) =
      fun z ↦ ∏ i, f (e i) (z i) := funext fun z ↦
    (e.prod_comp fun a ↦ f a (MeasurableEquiv.piCongrLeft X e z a)).symm.trans
      (Finset.prod_congr rfl fun i _ ↦ by rw [MeasurableEquiv.piCongrLeft_apply_apply])
  rw [← mp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft X e).measurableEmbedding, hcomp_e,
    lintegral_fin_pi_prod (Fintype.card α) (fun i ↦ μ (e i)) (fun i ↦ f (e i)) (fun i ↦ hf (e i)),
    ← e.prod_comp fun a ↦ ∫⁻ y, f a y ∂μ a]

private lemma lintegral_stageSubgroup_enorm_restrictedTensorProd [Countable I]
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, SecondCountableTopology (G ν)]
    [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S : Finset I} (hS : I_inf ⊆ S) (hS_norm : ∀ ν ∉ S, μ ν (H ν) = 1)
    {f : ∀ ν, G ν → ℂ} (hf_cont : ∀ ν, Continuous (f ν))
    (hf_int : ∀ ν, Integrable (f ν) (μ ν))
    (hf_unram : ∀ ν ∉ S, ∀ h ∈ H ν, f ν h = 1) :
    (∫⁻ g in (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)),
      ‖restrictedTensorProd I_inf H f g‖ₑ ∂(restrictedHaarMeasure I_inf H μ)) =
      ∏ ν ∈ S, ENNReal.ofReal (∫ x, ‖f ν x‖ ∂μ ν) := by
  have _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
  have _ := borelSpace_stageProd H S
  have _ : ∀ ν : {ν // ν ∉ S}, IsProbabilityMeasure (probSubgroupMeasure (μ ν.1) (H ν.1)) :=
    fun ν ↦ isProbabilityMeasure_probSubgroupMeasure (μ ν.1)
      (hOpen ν.1 fun hm ↦ ν.2 (hS hm)) (hCompact ν.1 fun hm ↦ ν.2 (hS hm))
  have _ : IsProbabilityMeasure
      (Measure.infinitePi (fun ν : {ν // ν ∉ S} ↦ probSubgroupMeasure (μ ν.1) (H ν.1))) :=
    inferInstance
  let eS := stageSubgroupEquiv I_inf H S hS
  let ψS : (∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν) → RestrictedDirectProduct I_inf G H :=
    Subtype.val ∘ eS.symm
  have hm_val : Measurable
      (Subtype.val : stageSubgroup I_inf H S → RestrictedDirectProduct I_inf G H) :=
    (MeasurableEmbedding.subtype_coe
      ((stageSubgroup I_inf H S).isClosed_of_isOpen
        (isOpen_stageSubgroup I_inf H hOpen S)).measurableSet).measurable
  have hm_eS : Measurable (⇑eS.symm) := eS.symm.continuous.measurable (f := ⇑eS.symm)
  have hψS_meas : Measurable ψS := hm_val.comp hm_eS
  have hf_meas : Measurable (fun g ↦ ‖restrictedTensorProd I_inf H f g‖ₑ) :=
    (continuous_restrictedTensorProd I_inf H hOpen hf_cont hf_unram).eNorm.measurable
  rw [restrictedHaarMeasure_restrict_stageSubgroup I_inf H hOpen hCompact μ hμ_norm hS,
    stageHaarMeasure_def]
  change ∫⁻ g, ‖restrictedTensorProd I_inf H f g‖ₑ
    ∂((stageProdMeasure H μ S).map ⇑eS.symm).map Subtype.val = _
  rw [Measure.map_map hm_val hm_eS, lintegral_map hf_meas hψS_meas]
  have hintegrand : ∀ p : (∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν),
      ‖restrictedTensorProd I_inf H f (ψS p)‖ₑ = (∏ ν : S, ‖f ν.1 (p.1 ν)‖ₑ) * (1 : ℝ≥0∞) :=
    fun ⟨p₁, p₂⟩ ↦ by
      dsimp [ψS]
      change ‖restrictedTensorProd I_inf H f (eS.symm (p₁, p₂) : _)‖ₑ = _
      rw [restrictedTensorProd_eq_prod_of_mem_stageSubgroup I_inf H hS hf_unram
          (eS.symm (p₁, p₂)).2,
        ← ofReal_norm, norm_prod,
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _, ← Finset.prod_attach S, mul_one]
      refine Finset.prod_congr rfl fun ν _ ↦ ?_
      have hcoord := stageSubgroupEquiv_apply_fst I_inf H S hS (eS.symm (p₁, p₂)) ν
      rw [ofReal_norm]
      simpa [eS] using congrArg (fun x ↦ ‖f ν.1 x‖ₑ) hcoord.symm
  simp_rw [hintegrand]
  have hpref_one : (∏ᶠ ν, if ν ∉ S then μ ν (H ν) else 1) = 1 :=
    finprod_eq_one_of_forall_eq_one fun ν ↦ by by_cases hνS : ν ∈ S <;> simp [hνS, hS_norm]
  rw [stageProdMeasure, hpref_one, one_smul]
  have hlprod := lintegral_prod_mul (μ := Measure.pi fun ν : S ↦ μ ν.1)
    (ν := Measure.infinitePi fun ν : {ν // ν ∉ S} ↦ probSubgroupMeasure (μ ν.1) (H ν.1))
    (f := fun p₁ : ∀ ν : S, G ν ↦ ∏ ν : S, ‖f ν.1 (p₁ ν)‖ₑ)
    (g := fun _ : ∀ ν : {ν // ν ∉ S}, H ν ↦ (1 : ℝ≥0∞))
    (Finset.measurable_prod Finset.univ fun ν _ ↦
      (hf_cont ν.1).eNorm.measurable.comp (measurable_pi_apply ν)).aemeasurable
    aemeasurable_const
  rw [hlprod, lintegral_const, measure_univ, one_mul,
    lintegral_fintype_pi_prod (fun ν : S ↦ μ ν.1) (fun ν : S ↦ fun x ↦ ‖f ν.1 x‖ₑ)
      (fun ν : S ↦ (hf_cont ν.1).eNorm.measurable),
    mul_one, Finset.prod_coe_sort S fun ν ↦ ∫⁻ y, ‖f ν y‖ₑ ∂μ ν]
  exact Finset.prod_congr rfl fun ν _ ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hf_int ν)).symm

/-- **Global $L^1$ integrability of pure tensors (`\label{prop3}`(ii))**. -/
theorem integrable_restrictedTensorProd_of_prod_lt_top [Countable I]
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, SecondCountableTopology (G ν)]
    [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S₀ : Finset I} (hS₀ : I_inf ⊆ S₀) (hS₀_norm : ∀ ν ∉ S₀, μ ν (H ν) = 1)
    {f : ∀ ν, G ν → ℂ} (hf_cont : ∀ ν, Continuous (f ν))
    (hf_int : ∀ ν, Integrable (f ν) (μ ν))
    (hf_unram : ∀ ν ∉ S₀, ∀ h ∈ H ν, f ν h = 1)
    (hprod_lt : (∏' ν, ENNReal.ofReal (∫ x, ‖f ν x‖ ∂μ ν)) < ⊤) :
    Integrable (restrictedTensorProd I_inf H f) (restrictedHaarMeasure I_inf H μ) := by
  let dg := restrictedHaarMeasure I_inf H μ
  let a : I → ℝ≥0∞ := fun ν ↦ ENNReal.ofReal (∫ x, ‖f ν x‖ ∂μ ν)
  refine ⟨(continuous_restrictedTensorProd I_inf H hOpen hf_cont hf_unram).aestronglyMeasurable, ?_⟩
  change (∫⁻ g, ‖restrictedTensorProd I_inf H f g‖ₑ ∂dg) < ⊤
  rw [lintegral_eq_iSup_stageSubgroup I_inf H hOpen _
    (continuous_restrictedTensorProd I_inf H hOpen hf_cont hf_unram).eNorm.measurable dg]
  have ha_ge_one : ∀ ν ∉ S₀, 1 ≤ a ν := fun ν hν ↦ by
    have hH_meas := (hCompact ν fun hm ↦ hν (hS₀ hm)).isClosed.measurableSet
    have h1 : (1 : ℝ) ≤ ∫ x, ‖f ν x‖ ∂μ ν := by
      calc (1 : ℝ) = ∫ x in (H ν : Set (G ν)), (1 : ℝ) ∂μ ν := by
            simp [Measure.real, hS₀_norm ν hν]
        _ = ∫ x in (H ν : Set (G ν)), ‖f ν x‖ ∂μ ν :=
            setIntegral_congr_fun hH_meas fun x hx ↦ by simp [hf_unram ν hν x hx]
        _ ≤ ∫ x, ‖f ν x‖ ∂μ ν :=
            setIntegral_le_integral (hf_int ν).norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
    simpa [a] using ENNReal.ofReal_le_ofReal h1
  have hmono : Monotone (fun s : {s : Finset I // S₀ ⊆ s} ↦ ∏ ν ∈ s.1, a ν) := fun s t hst ↦
    Finset.prod_le_prod_of_subset_of_one_le hst fun ν _ hnot ↦ ha_ge_one ν fun hm ↦ hnot (s.2 hm)
  have hhas : HasProd a (⨆ s : {s : Finset I // S₀ ⊆ s}, ∏ ν ∈ s.1, a ν) := by
    have hcof : Tendsto (fun s : Finset I ↦ (⟨S₀ ∪ s, Finset.subset_union_left⟩ :
        {s : Finset I // S₀ ⊆ s})) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b.1, fun s hs ↦ show b.1 ⊆ S₀ ∪ s from
        hs.trans Finset.subset_union_right⟩
    refine ((tendsto_atTop_iSup hmono).comp hcof).congr'
      (eventually_atTop.mpr ⟨S₀, fun s hs ↦ ?_⟩)
    dsimp only [Function.comp_apply]; rw [Finset.union_eq_right.mpr hs]
  have htprod : ∏' ν, a ν = ⨆ s : {s : Finset I // S₀ ⊆ s}, ∏ ν ∈ s.1, a ν := hhas.tprod_eq
  refine lt_of_le_of_lt (iSup_le fun S ↦ ?_) (htprod ▸ hprod_lt)
  let S' := S.1 ∪ S₀
  calc (∫⁻ g in (stageSubgroup I_inf H S.1 : Set _), ‖restrictedTensorProd I_inf H f g‖ₑ ∂dg)
      ≤ ∫⁻ g in (stageSubgroup I_inf H S' : Set _), ‖restrictedTensorProd I_inf H f g‖ₑ ∂dg :=
        lintegral_mono_set (stageSubgroup_mono I_inf H Finset.subset_union_left)
    _ = ∏ ν ∈ S', a ν :=
        lintegral_stageSubgroup_enorm_restrictedTensorProd I_inf H hOpen hCompact μ hμ_norm
          (hS₀.trans Finset.subset_union_right)
          (fun ν hν ↦ hS₀_norm ν fun hm ↦ hν (Finset.mem_union_right _ hm))
          hf_cont hf_int (fun ν hν ↦ hf_unram ν fun hm ↦ hν (Finset.mem_union_right _ hm))
    _ ≤ ⨆ s : {s : Finset I // S₀ ⊆ s}, ∏ ν ∈ s.1, a ν :=
        le_iSup (fun s : {s : Finset I // S₀ ⊆ s} ↦ ∏ ν ∈ s.1, a ν)
          ⟨S', Finset.subset_union_right⟩

/-- **Global Fubini factorization for pure tensors (`\label{prop3}`(ii), eq. `\label{4}`)**: under
the hypotheses of `integrable_restrictedTensorProd_of_prod_lt_top`, the global integral of
`restrictedTensorProd I_inf H f` factors as `∏' ν, ∫ x, f ν x ∂μ ν`. -/
theorem integral_restrictedTensorProd_of_prod_lt_top [Countable I]
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, SecondCountableTopology (G ν)]
    [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S₀ : Finset I} (hS₀ : I_inf ⊆ S₀) (hS₀_norm : ∀ ν ∉ S₀, μ ν (H ν) = 1)
    {f : ∀ ν, G ν → ℂ} (hf_cont : ∀ ν, Continuous (f ν))
    (hf_int : ∀ ν, Integrable (f ν) (μ ν))
    (hf_unram : ∀ ν ∉ S₀, ∀ h ∈ H ν, f ν h = 1)
    (hprod_lt : (∏' ν, ENNReal.ofReal (∫ x, ‖f ν x‖ ∂μ ν)) < ⊤) :
    (∫ g, restrictedTensorProd I_inf H f g ∂(restrictedHaarMeasure I_inf H μ)) =
      ∏' ν, ∫ x, f ν x ∂μ ν := by
  have hint := integrable_restrictedTensorProd_of_prod_lt_top I_inf H hOpen hCompact μ hμ_norm
    hS₀ hS₀_norm hf_cont hf_int hf_unram hprod_lt
  have htend := tendsto_integral_stageSubgroup_of_integrable I_inf H hOpen hCompact μ hμ_norm hint
  have hhas : HasProd (fun ν ↦ ∫ x, f ν x ∂μ ν)
      (∫ g, restrictedTensorProd I_inf H f g ∂(restrictedHaarMeasure I_inf H μ)) := by
    refine htend.congr' (eventually_atTop.mpr ⟨S₀, fun S hS ↦ ?_⟩)
    exact integral_stageSubgroup_restrictedTensorProd I_inf H hOpen hCompact μ hμ_norm
      (hS₀.trans hS) (fun ν hν ↦ hS₀_norm ν fun hm ↦ hν (hS hm))
      (fun ν _ ↦ hf_int ν) (fun ν hν ↦ hf_unram ν fun hm ↦ hν (hS hm))
  exact hhas.tprod_eq.symm

end StageExhaustionAndTensors

end Papers.arxiv_2307_12007
