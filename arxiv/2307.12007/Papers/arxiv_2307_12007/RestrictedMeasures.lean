module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham De, "Meromorphic Continuation Of
   Global Zeta Function For Number Fields", arXiv:2307.12007 (v3),
   https://arxiv.org/abs/2307.12007v3, DOI: https://doi.org/10.51483/IJPAMR.4.1.2024.109-125.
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
public import Papers.arxiv_2307_12007.RestrictedRegularHaar

import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UrysohnsLemma

/-!
# Haar Measures, Integration, and Pure Tensors on Restricted Direct Products

This module formalizes the measure-theoretic part of Section 1.3 (Propositions 1.3.1–1.3.2) of
Subham De, *Meromorphic Continuation Of Global Zeta Function For Number Fields*
(`arXiv:2307.12007v3`), in Lean with standard Lean axioms, without countability or
second-countability assumptions. Orthogonality on compact open subgroups, Proposition 1.3.2(iii),
dual Haar volume duality, and Section 1.3 counterexamples are formalized in
`Papers.arxiv_2307_12007.RestrictedFourier`.

## Main declarations

* `Papers.arxiv_2307_12007.probSubgroupMeasure`,
  `Papers.arxiv_2307_12007.stageHaarMeasure`,
  `Papers.arxiv_2307_12007.restrictedHaarMeasure`: normalized compact-subgroup Haar measures,
  regular finite-stage product Haar measures on $G_S$, and the glued regular left Haar measure
  $dg = \prod_\nu dg_\nu$ on `RestrictedDirectProduct I_inf G H`.
* `Papers.arxiv_2307_12007.isHaarMeasure_restrictedHaarMeasure`,
  `Papers.arxiv_2307_12007.regular_restrictedHaarMeasure`,
  `Papers.arxiv_2307_12007.restrictedHaarMeasure_comap_stageSubgroup`,
  `Papers.arxiv_2307_12007.restrictedHaarMeasure_restrict_stageSubgroup`,
  `Papers.arxiv_2307_12007.unique_restrictedHaarMeasure`: existence, regularity, stage-restriction
  compatibility for every finite $S \supseteq I_\infty$, and uniqueness of $dg$.
* `Papers.arxiv_2307_12007.tendsto_integral_stageSubgroup_of_integrable`,
  `Papers.arxiv_2307_12007.lintegral_eq_iSup_stageSubgroup`: stage exhaustion for $L^1(G, dg)$
  and nonnegative continuous functions.
* `Papers.arxiv_2307_12007.restrictedTensorProd`,
  `Papers.arxiv_2307_12007.continuous_restrictedTensorProd`,
  `Papers.arxiv_2307_12007.integral_stageSubgroup_restrictedTensorProd`,
  `Papers.arxiv_2307_12007.integrable_restrictedTensorProd_of_prod_lt_top`,
  `Papers.arxiv_2307_12007.integral_restrictedTensorProd_of_prod_lt_top`: pure tensor products
  $\prod_\nu f_\nu(g_\nu)$, continuity, stage-integral factorization, and Fubini factorization
  under $\prod_\nu \int_{G_\nu} \|f_\nu(g_\nu)\|\,dg_\nu < \infty$.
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
@[expose, nolint defsWithUnderscore]
def probSubgroupMeasure {G₀ : Type*} [Group G₀]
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
  have htop : μ₀ (H₀ : Set G₀) ≠ ⊤ := hCompact.measure_lt_top.ne
  refine ⟨?_⟩
  rw [probSubgroupMeasure_def, smul_apply, comap_subtype_val_subgroup_apply μ₀ hmeas,
    Set.image_univ, Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hpos.ne' htop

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
    have himg : Subtype.val '' ((h * ·) ⁻¹' A) = ((h : G₀) * ·) ⁻¹' (Subtype.val '' A) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨h * y, hy, by simp⟩
      · rintro ⟨y, hy, hxy⟩
        have hxH : x ∈ H₀ := by
          have hx_eq : x = (h : G₀)⁻¹ * (y : G₀) := eq_inv_mul_of_mul_eq hxy.symm
          rw [hx_eq]
          exact H₀.mul_mem (H₀.inv_mem h.2) y.2
        refine ⟨⟨x, hxH⟩, ?_, rfl⟩
        have hmul : h * ⟨x, hxH⟩ = y := Subtype.ext hxy.symm
        simpa [hmul] using hy
    rw [himg, measure_preimage_mul]
  have _ : IsOpenPosMeasure (probSubgroupMeasure μ₀ H₀) := by
    refine ⟨fun U hU ⟨u, hu⟩ ↦ ?_⟩
    rw [probSubgroupMeasure_def, smul_apply, comap_subtype_val_subgroup_apply μ₀ hmeas, smul_eq_mul]
    have hU_open : IsOpen (Subtype.val '' U) := hOpen.isOpenEmbedding_subtypeVal.isOpenMap U hU
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hCompact.measure_lt_top.ne)
      ((hU_open.measure_pos μ₀ ⟨u.1, u, hu, rfl⟩).ne')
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

private def stageCompactHaarProb
    [∀ ν, IsTopologicalGroup (G ν)]
    (S : Finset I) (hCompact : ∀ ν ∉ S, IsCompact (H ν : Set (G ν))) :
    @Measure (∀ ν : {ν // ν ∉ S}, H ν) (borel (∀ ν : {ν // ν ∉ S}, H ν)) :=
  let _ : ∀ ν : {ν // ν ∉ S}, CompactSpace (H ν) :=
    fun ν ↦ isCompact_iff_compactSpace.mp (hCompact ν.1 ν.2)
  let _ : MeasurableSpace (∀ ν : {ν // ν ∉ S}, H ν) := borel _
  let _ : BorelSpace (∀ ν : {ν // ν ∉ S}, H ν) := ⟨rfl⟩
  TauCeti.haarProb (∀ ν : {ν // ν ∉ S}, H ν)

omit [∀ ν, MeasurableSpace (G ν)] in
private lemma isProbabilityMeasure_stageCompactHaarProb
    [∀ ν, IsTopologicalGroup (G ν)]
    (S : Finset I) (hCompact : ∀ ν ∉ S, IsCompact (H ν : Set (G ν))) :
    @IsProbabilityMeasure _ (borel _) (stageCompactHaarProb H S hCompact) := by
  let _ : ∀ ν : {ν // ν ∉ S}, CompactSpace (H ν) :=
    fun ν ↦ isCompact_iff_compactSpace.mp (hCompact ν.1 ν.2)
  let _ : MeasurableSpace (∀ ν : {ν // ν ∉ S}, H ν) := borel _
  let _ : BorelSpace (∀ ν : {ν // ν ∉ S}, H ν) := ⟨rfl⟩
  exact TauCeti.isProbabilityMeasure_haarProb _

omit [∀ ν, MeasurableSpace (G ν)] in
private lemma isHaarMeasure_stageCompactHaarProb
    [∀ ν, IsTopologicalGroup (G ν)]
    (S : Finset I) (hCompact : ∀ ν ∉ S, IsCompact (H ν : Set (G ν))) :
    @IsHaarMeasure _ _ _ (borel _) (stageCompactHaarProb H S hCompact) := by
  let _ : ∀ ν : {ν // ν ∉ S}, CompactSpace (H ν) :=
    fun ν ↦ isCompact_iff_compactSpace.mp (hCompact ν.1 ν.2)
  let _ : MeasurableSpace (∀ ν : {ν // ν ∉ S}, H ν) := borel _
  let _ : BorelSpace (∀ ν : {ν // ν ∉ S}, H ν) := ⟨rfl⟩
  exact TauCeti.isHaarMeasure_haarProb _

/-- Regular product Haar measure on `(∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)` (with `borel`)
for a finite stage `S ⊇ I_inf`, scaled by `∏ᶠ ν, if ν ∉ S then μ ν (H ν) else 1`. -/
@[nolint defsWithUnderscore]
def stageProdMeasure (μ : ∀ ν, Measure (G ν)) (S : Finset I) :
    @Measure ((∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν))
      (borel ((∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν))) :=
  if h : (∀ ν, IsTopologicalGroup (G ν)) ∧ (∀ ν, LocallyCompactSpace (G ν)) ∧
      (∀ ν, T2Space (G ν)) ∧ (∀ ν, BorelSpace (G ν)) ∧
      (∀ ν, IsHaarMeasure (μ ν)) ∧ (∀ ν ∉ S, IsCompact (H ν : Set (G ν))) then
    let _ := h.1
    let _ := h.2.1
    let _ := h.2.2.1
    let _ := h.2.2.2.1
    let _ := h.2.2.2.2.1
    let hComp := h.2.2.2.2.2
    let _ : ∀ ν : {ν // ν ∉ S}, CompactSpace (H ν) :=
      fun ν ↦ isCompact_iff_compactSpace.mp (hComp ν.1 ν.2)
    let _ : MeasurableSpace (∀ ν : S, G ν) := borel _
    let _ : BorelSpace (∀ ν : S, G ν) := ⟨rfl⟩
    let _ : MeasurableSpace (∀ ν : {ν // ν ∉ S}, H ν) := borel _
    let _ : BorelSpace (∀ ν : {ν // ν ∉ S}, H ν) := ⟨rfl⟩
    let _ : MeasurableSpace ((∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)) := borel _
    let _ : BorelSpace ((∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)) := ⟨rfl⟩
    let _ : IsHaarMeasure (finsetPiRegularHaar μ S) := isHaarMeasure_finsetPiRegularHaar μ S
    let _ : IsHaarMeasure (stageCompactHaarProb H S hComp) :=
      isHaarMeasure_stageCompactHaarProb H S hComp
    (∏ᶠ ν, if ν ∉ S then μ ν (H ν) else 1) •
      prodRegularHaar (finsetPiRegularHaar μ S) (stageCompactHaarProb H S hComp)
  else 0

private lemma stageProdMeasure_eq
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (S : Finset I) (hCompact : ∀ ν ∉ S, IsCompact (H ν : Set (G ν))) :
    let _ : ∀ ν : {ν // ν ∉ S}, CompactSpace (H ν) :=
      fun ν ↦ isCompact_iff_compactSpace.mp (hCompact ν.1 ν.2)
    let _ : CompactSpace (∀ ν : {ν // ν ∉ S}, H ν) := Pi.compactSpace
    let _ : LocallyCompactSpace (∀ ν : {ν // ν ∉ S}, H ν) := inferInstance
    let _ : MeasurableSpace (∀ ν : S, G ν) := borel _
    let _ : BorelSpace (∀ ν : S, G ν) := ⟨rfl⟩
    let _ : MeasurableSpace (∀ ν : {ν // ν ∉ S}, H ν) := borel _
    let _ : BorelSpace (∀ ν : {ν // ν ∉ S}, H ν) := ⟨rfl⟩
    let _ : MeasurableSpace ((∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)) := borel _
    let _ : BorelSpace ((∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)) := ⟨rfl⟩
    let _ : IsHaarMeasure (finsetPiRegularHaar μ S) := isHaarMeasure_finsetPiRegularHaar μ S
    let _ : IsHaarMeasure (stageCompactHaarProb H S hCompact) :=
      isHaarMeasure_stageCompactHaarProb H S hCompact
    stageProdMeasure H μ S = (∏ᶠ ν, if ν ∉ S then μ ν (H ν) else 1) •
      prodRegularHaar (finsetPiRegularHaar μ S) (stageCompactHaarProb H S hCompact) := by
  dsimp only [stageProdMeasure]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hCompact⟩)

/-- Stage product Haar measure `dg_S` on `stageSubgroup I_inf H S` (`I_inf ⊆ S`). -/
@[expose, nolint defsWithUnderscore]
def stageHaarMeasure
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    (μ : ∀ ν, Measure (G ν)) {S : Finset I} (hS : I_inf ⊆ S) :
    Measure (stageSubgroup I_inf H S) :=
  @Measure.map _ _ (borel _) _ (stageSubgroupEquiv I_inf H S hS).symm (stageProdMeasure H μ S)

theorem stageHaarMeasure_def
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    (μ : ∀ ν, Measure (G ν)) {S : Finset I} (hS : I_inf ⊆ S) :
    stageHaarMeasure I_inf H μ hS =
      @Measure.map _ _ (borel _) _ (stageSubgroupEquiv I_inf H S hS).symm
        (stageProdMeasure H μ S) := rfl

private lemma stagePrefactor_ne_zero_and_ne_top
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S : Finset I} (hS : I_inf ⊆ S) :
    (∏ᶠ ν, if ν ∉ S then μ ν (H ν) else 1) ≠ 0 ∧
      (∏ᶠ ν, if ν ∉ S then μ ν (H ν) else 1) ≠ ⊤ := by
  have hfin : (Function.mulSupport fun ν ↦ if ν ∉ S then μ ν (H ν) else 1).Finite :=
    (Filter.mem_cofinite.mp hμ_norm).subset fun ν hν ↦ by
      simp only [Function.mem_mulSupport, ne_eq] at hν ⊢
      by_cases hνS : ν ∈ S <;> simp_all
  rw [finprod_eq_prod _ hfin]
  refine ⟨Finset.prod_ne_zero_iff.mpr fun ν _ ↦ ?_, ENNReal.prod_ne_top fun ν _ ↦ ?_⟩
  · by_cases hνS : ν ∈ S
    · simp only [hνS]; norm_num
    · simp only [hνS]; norm_num
      exact (hOpen ν fun hm ↦ hνS (hS hm)).measure_pos (μ ν) ⟨1, (H ν).one_mem⟩ |>.ne'
  · by_cases hνS : ν ∈ S
    · simp only [hνS]; norm_num
    · simp only [hνS]
      exact (hCompact ν fun hm ↦ hνS (hS hm)).measure_lt_top.ne

private lemma stageProdMeasure_isHaar_and_regular
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S : Finset I} (hS : I_inf ⊆ S) :
    @IsHaarMeasure _ _ _ (borel _) (stageProdMeasure H μ S) ∧
      @Measure.Regular _ (borel _) _ (stageProdMeasure H μ S) := by
  have hCompS : ∀ ν ∉ S, IsCompact (H ν : Set (G ν)) :=
    fun ν hν ↦ hCompact ν fun hm ↦ hν (hS hm)
  let _ : ∀ ν : {ν // ν ∉ S}, CompactSpace (H ν) :=
    fun ν ↦ isCompact_iff_compactSpace.mp (hCompS ν.1 ν.2)
  have _ : CompactSpace (∀ ν : {ν // ν ∉ S}, H ν) := Pi.compactSpace
  have _ : LocallyCompactSpace (∀ ν : {ν // ν ∉ S}, H ν) := inferInstance
  let _ : MeasurableSpace (∀ ν : S, G ν) := borel _
  have _ : BorelSpace (∀ ν : S, G ν) := ⟨rfl⟩
  let _ : MeasurableSpace (∀ ν : {ν // ν ∉ S}, H ν) := borel _
  have _ : BorelSpace (∀ ν : {ν // ν ∉ S}, H ν) := ⟨rfl⟩
  let _ : MeasurableSpace ((∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)) := borel _
  have _ : BorelSpace ((∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)) := ⟨rfl⟩
  have _ : IsHaarMeasure (finsetPiRegularHaar μ S) := isHaarMeasure_finsetPiRegularHaar μ S
  have _ : IsHaarMeasure (stageCompactHaarProb H S hCompS) :=
    isHaarMeasure_stageCompactHaarProb H S hCompS
  rw [stageProdMeasure_eq H μ S hCompS]
  obtain ⟨hne0, hnetop⟩ := stagePrefactor_ne_zero_and_ne_top I_inf H hOpen hCompact μ hμ_norm hS
  exact ⟨IsHaarMeasure.smul _ hne0 hnetop, Measure.Regular.smul hnetop⟩

theorem isHaarMeasure_stageProdMeasure
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S : Finset I} (hS : I_inf ⊆ S) :
    @IsHaarMeasure _ _ _ (borel _) (stageProdMeasure H μ S) :=
  (stageProdMeasure_isHaar_and_regular I_inf H hOpen hCompact μ hμ_norm hS).1

private lemma regular_stageProdMeasure
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S : Finset I} (hS : I_inf ⊆ S) :
    @Measure.Regular _ (borel _) _ (stageProdMeasure H μ S) :=
  (stageProdMeasure_isHaar_and_regular I_inf H hOpen hCompact μ hμ_norm hS).2

theorem isHaarMeasure_stageHaarMeasure
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S : Finset I} (hS : I_inf ⊆ S) :
    IsHaarMeasure (stageHaarMeasure I_inf H μ hS) := by
  have _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
  have _ : BorelSpace (stageSubgroup I_inf H S) :=
    Subtype.borelSpace
      (p := fun x : RestrictedDirectProduct I_inf G H ↦ x ∈ stageSubgroup I_inf H S)
  let _ : MeasurableSpace ((∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)) := borel _
  have _ : BorelSpace ((∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)) := ⟨rfl⟩
  have _ := isHaarMeasure_stageProdMeasure I_inf H hOpen hCompact μ hμ_norm hS
  rw [stageHaarMeasure_def]
  exact (stageSubgroupEquiv I_inf H S hS).symm.isHaarMeasure_map (stageProdMeasure H μ S)

private lemma regular_stageHaarMeasure
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S : Finset I} (hS : I_inf ⊆ S) :
    (stageHaarMeasure I_inf H μ hS).Regular := by
  have _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
  have _ : BorelSpace (stageSubgroup I_inf H S) :=
    Subtype.borelSpace
      (p := fun x : RestrictedDirectProduct I_inf G H ↦ x ∈ stageSubgroup I_inf H S)
  let _ : MeasurableSpace ((∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)) := borel _
  have _ : BorelSpace ((∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)) := ⟨rfl⟩
  have _ := regular_stageProdMeasure I_inf H hOpen hCompact μ hμ_norm hS
  rw [stageHaarMeasure_def]
  exact Measure.Regular.map (μ := stageProdMeasure H μ S)
    (stageSubgroupEquiv I_inf H S hS).symm.toHomeomorph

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
    Topology.IsOpenEmbedding (Subgroup.inclusion hle) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_subtype_val.subtype_mk _) (Subgroup.inclusion_injective hle) fun U hU ↦ by
      have himg : (Subgroup.inclusion hle) '' U =
          (Subtype.val : U₂ → G₀) ⁻¹' ((Subtype.val : U₁ → G₀) '' U) := by
        ext ⟨x, hx⟩
        simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨y, hy, congrArg Subtype.val hxy⟩,
          fun ⟨y, hy, hxy⟩ ↦ ⟨y, hy, Subtype.ext hxy⟩⟩
      rw [himg]
      exact (hU₁_open.isOpenEmbedding_subtypeVal.isOpenMap U hU).preimage continuous_subtype_val

private lemma isHaarMeasure_comap_openMonoidHom
    {U₁ U₂ : Type*} [Group U₁] [TopologicalSpace U₁] [IsTopologicalGroup U₁]
    [MeasurableSpace U₁] [BorelSpace U₁]
    [Group U₂] [TopologicalSpace U₂] [IsTopologicalGroup U₂]
    [MeasurableSpace U₂] [BorelSpace U₂]
    (φ : U₁ →* U₂) (hemb : Topology.IsOpenEmbedding φ)
    (ν₂ : Measure U₂) [IsHaarMeasure ν₂] :
    IsHaarMeasure (ν₂.comap φ) := by
  have hm : MeasurableEmbedding φ := hemb.measurableEmbedding
  refine
    { lt_top_of_isCompact := fun K hK ↦ by
        rw [hm.comap_apply]; exact (hK.image hemb.continuous).measure_lt_top
      map_mul_left_eq_self := fun g ↦ by
        refine Measure.ext fun A hA ↦ ?_
        rw [Measure.map_apply (measurable_const_mul g) hA, hm.comap_apply, hm.comap_apply]
        have himg : φ '' ((g * ·) ⁻¹' A) = (φ g * ·) ⁻¹' (φ '' A) := by
          ext y; simp only [Set.mem_image, Set.mem_preimage]
          refine ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨g * x, hx, map_mul φ g x⟩, ?_⟩
          rintro ⟨z, hz, hy⟩
          have hz_eq : φ (g⁻¹ * z) = y := by
            rw [map_mul, map_inv, hy, inv_mul_cancel_left]
          exact ⟨g⁻¹ * z, by simpa using hz, hz_eq⟩
        rw [himg, measure_preimage_mul]
      open_pos := fun U hU hUne ↦ by
        rw [hm.comap_apply]
        exact ((hemb.isOpenMap U hU).measure_pos ν₂ (hUne.image φ)).ne' }

private lemma eq_of_isMulLeftInvariant_apply_eq_of_regular
    {G₀ : Type*} [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
    [LocallyCompactSpace G₀] [MeasurableSpace G₀] [BorelSpace G₀]
    (m₁ m₂ : Measure G₀) [IsHaarMeasure m₁] [IsHaarMeasure m₂] [m₁.Regular] [m₂.Regular]
    {B : Set G₀} (hB_pos : 0 < m₂ B) (hB_top : m₂ B ≠ ⊤) (hB_eq : m₁ B = m₂ B) :
    m₁ = m₂ := by
  have hsmul := Measure.isMulLeftInvariant_eq_smul_of_regular m₁ m₂
  have hB' := congrArg (fun μ : Measure G₀ ↦ μ B) hsmul
  simp only [smul_apply, hB_eq] at hB'
  have hc_coe : (Measure.haarScalarFactor m₁ m₂ : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj hB_pos.ne' hB_top).mp (by simpa [smul_eq_mul] using hB'.symm)
  have hc : Measure.haarScalarFactor m₁ m₂ = 1 := ENNReal.coe_inj.mp hc_coe
  rw [hsmul, hc, one_smul]

private lemma pref_split_finprod
    {I : Type*} {G : I → Type*} [∀ ν, Group (G ν)]
    [∀ ν, MeasurableSpace (G ν)] (H : ∀ ν, Subgroup (G ν))
    (μ : ∀ ν, Measure (G ν)) (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {T₁ T₂ : Finset I} (h₁₂ : T₁ ⊆ T₂) :
    (∏ᶠ ν, if ν ∉ T₂ then μ ν (H ν) else 1) * (∏ ν ∈ T₂ \ T₁, μ ν (H ν)) =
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
    Finset.prod_congr rfl fun ν hν ↦ by simp [(Finset.mem_sdiff.mp hν).2]
  rw [hrest, hdiff]

private lemma continuous_finset_prod_complex {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_and_integral_stageHaarMeasure_finset_prod
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S : Finset I} (hS : I_inf ⊆ S) (f : ∀ ν, G ν → ℂ)
    (hf_cont : ∀ ν ∈ S, Continuous (f ν)) (hf_int : ∀ ν ∈ S, Integrable (f ν) (μ ν)) :
    Integrable
      (fun x : stageSubgroup I_inf H S ↦
        ∏ ν : S, f ν.1 ((x : RestrictedDirectProduct I_inf G H) ν.1))
      (stageHaarMeasure I_inf H μ hS) ∧
    (∫ x : stageSubgroup I_inf H S,
      ∏ ν : S, f ν.1 ((x : RestrictedDirectProduct I_inf G H) ν.1)
      ∂stageHaarMeasure I_inf H μ hS) =
      (∏ᶠ ν, if ν ∉ S then μ ν (H ν) else 1).toReal • ∏ ν ∈ S, ∫ y, f ν y ∂μ ν := by
  have _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
  have hCompS : ∀ ν ∉ S, IsCompact (H ν : Set (G ν)) :=
    fun ν hν ↦ hCompact ν fun hm ↦ hν (hS hm)
  let _ : ∀ ν : {ν // ν ∉ S}, CompactSpace (H ν) :=
    fun ν ↦ isCompact_iff_compactSpace.mp (hCompS ν.1 ν.2)
  have _ : CompactSpace (∀ ν : {ν // ν ∉ S}, H ν) := Pi.compactSpace
  have _ : LocallyCompactSpace (∀ ν : {ν // ν ∉ S}, H ν) := inferInstance
  let _ : MeasurableSpace (∀ ν : S, G ν) := borel _
  have _ : BorelSpace (∀ ν : S, G ν) := ⟨rfl⟩
  let _ : MeasurableSpace (∀ ν : {ν // ν ∉ S}, H ν) := borel _
  have _ : BorelSpace (∀ ν : {ν // ν ∉ S}, H ν) := ⟨rfl⟩
  let _ : MeasurableSpace ((∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)) := borel _
  have _ : BorelSpace ((∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)) := ⟨rfl⟩
  let _ : BorelSpace (stageSubgroup I_inf H S) :=
    Subtype.borelSpace
      (p := fun x : RestrictedDirectProduct I_inf G H ↦ x ∈ stageSubgroup I_inf H S)
  let _ : IsHaarMeasure (finsetPiRegularHaar μ S) := isHaarMeasure_finsetPiRegularHaar μ S
  let _ : IsHaarMeasure (stageCompactHaarProb H S hCompS) :=
    isHaarMeasure_stageCompactHaarProb H S hCompS
  let _ : IsProbabilityMeasure (stageCompactHaarProb H S hCompS) :=
    isProbabilityMeasure_stageCompactHaarProb H S hCompS
  let e := stageSubgroupEquiv I_inf H S hS
  have he_emb : MeasurableEmbedding e.symm.toHomeomorph := e.symm.toHomeomorph.measurableEmbedding
  have hm_def : stageHaarMeasure I_inf H μ hS =
      Measure.map e.symm.toHomeomorph (stageProdMeasure H μ S) := rfl
  have hcomp_eq : (fun p : (∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν) ↦
      ∏ ν : S, f ν.1 ((e.symm.toHomeomorph p : RestrictedDirectProduct I_inf G H) ν.1)) =
      fun p ↦ (∏ ν : S, f ν.1 (p.1 ν)) * (1 : ℂ) := by
    ext ⟨p₁, p₂⟩
    rw [mul_one]
    refine Finset.prod_congr rfl fun ν _ ↦ ?_
    have h1 := stageSubgroupEquiv_apply_fst I_inf H S hS (e.symm (p₁, p₂)) ν
    have h2 : stageSubgroupEquiv I_inf H S hS (e.symm (p₁, p₂)) = (p₁, p₂) :=
      e.apply_symm_apply (p₁, p₂)
    rw [h2] at h1
    exact congrArg (f ν.1) h1.symm
  obtain ⟨hg_int, hg_eq⟩ := integrable_and_integral_finsetPiRegularHaar_prod μ S f hf_cont hf_int
  have hg_cont : Continuous (fun x : ∀ ν : S, G ν ↦ ∏ ν : S, f ν.1 (x ν)) :=
    continuous_finset_prod_complex Finset.univ _
      fun ν _ ↦ (hf_cont ν.1 ν.2).comp (continuous_apply ν)
  obtain ⟨hp_int, hp_eq⟩ := integrable_and_integral_prodRegularHaar_mul
    (finsetPiRegularHaar μ S) (stageCompactHaarProb H S hCompS)
    hg_cont hg_int continuous_const (integrable_const (1 : ℂ))
  obtain ⟨_, hpref_top⟩ := stagePrefactor_ne_zero_and_ne_top I_inf H hOpen hCompact μ hμ_norm hS
  have hF_cont : Continuous (fun x : stageSubgroup I_inf H S ↦
      ∏ ν : S, f ν.1 ((x : RestrictedDirectProduct I_inf G H) ν.1)) :=
    continuous_finset_prod_complex Finset.univ _ fun ν _ ↦
      (hf_cont ν.1 ν.2).comp
        ((RestrictedProduct.continuous_eval ν.1).comp continuous_subtype_val)
  refine ⟨?_, ?_⟩
  · rw [hm_def]
    refine (integrable_map_measure hF_cont.aestronglyMeasurable
      he_emb.measurable.aemeasurable).mpr ?_
    rw [stageProdMeasure_eq H μ S hCompS]
    change Integrable (fun p ↦
      ∏ ν : S, f ν.1 ((e.symm.toHomeomorph p : RestrictedDirectProduct I_inf G H) ν.1)) _
    rw [hcomp_eq]
    exact hp_int.smul_measure hpref_top
  · rw [hm_def, he_emb.integral_map, stageProdMeasure_eq H μ S hCompS, integral_smul_measure]
    simp_rw [hcomp_eq]
    rw [hp_eq, hg_eq, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
      mul_one]

private lemma integral_stageHaarMeasure_finset_prod
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S : Finset I} (hS : I_inf ⊆ S) (f : ∀ ν, G ν → ℂ)
    (hf_cont : ∀ ν ∈ S, Continuous (f ν)) (hf_int : ∀ ν ∈ S, Integrable (f ν) (μ ν)) :
    (∫ x : stageSubgroup I_inf H S,
      ∏ ν : S, f ν.1 ((x : RestrictedDirectProduct I_inf G H) ν.1)
      ∂stageHaarMeasure I_inf H μ hS) =
      (∏ᶠ ν, if ν ∉ S then μ ν (H ν) else 1).toReal • ∏ ν ∈ S, ∫ y, f ν y ∂μ ν :=
  (integrable_and_integral_stageHaarMeasure_finset_prod I_inf H hOpen hCompact μ hμ_norm hS f
    hf_cont hf_int).2

/-- Stage compatibility of product Haar measures: for `I_inf ⊆ T₁ ⊆ T₂`, pulling back
`stageHaarMeasure I_inf H μ hT₂` along `Subgroup.inclusion` recovers
`stageHaarMeasure I_inf H μ hT₁`. -/
theorem stageHaarMeasure_comap_inclusion
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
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
  have hT₁_open := isOpen_stageSubgroup I_inf H hOpen T₁
  have hT₂_open := isOpen_stageSubgroup I_inf H hOpen T₂
  have _ : LocallyCompactSpace (stageSubgroup I_inf H T₁) :=
    ((stageSubgroup I_inf H T₁).isClosed_of_isOpen hT₁_open).locallyCompactSpace
  have _ : LocallyCompactSpace (stageSubgroup I_inf H T₂) :=
    ((stageSubgroup I_inf H T₂).isClosed_of_isOpen hT₂_open).locallyCompactSpace
  have _ : BorelSpace (stageSubgroup I_inf H T₁) :=
    Subtype.borelSpace
      (p := fun x : RestrictedDirectProduct I_inf G H ↦ x ∈ stageSubgroup I_inf H T₁)
  have _ : BorelSpace (stageSubgroup I_inf H T₂) :=
    Subtype.borelSpace
      (p := fun x : RestrictedDirectProduct I_inf G H ↦ x ∈ stageSubgroup I_inf H T₂)
  have _ := isHaarMeasure_stageHaarMeasure I_inf H hOpen hCompact μ hμ_norm h₁
  have _ := isHaarMeasure_stageHaarMeasure I_inf H hOpen hCompact μ hμ_norm h₂
  have _ := regular_stageHaarMeasure I_inf H hOpen hCompact μ hμ_norm h₁
  have _ := regular_stageHaarMeasure I_inf H hOpen hCompact μ hμ_norm h₂
  have hemb_ι₁₂ : Topology.IsOpenEmbedding ι₁₂ :=
    openSubgroup_inclusion_isOpenEmbedding (stageSubgroup_mono I_inf H h₁₂) hT₁_open
  have _ := isHaarMeasure_comap_openMonoidHom ι₁₂ hemb_ι₁₂ (stageHaarMeasure I_inf H μ h₂)
  have _ : ((stageHaarMeasure I_inf H μ h₂).comap ι₁₂).Regular :=
    Measure.Regular.comap' (stageHaarMeasure I_inf H μ h₂) hemb_ι₁₂
  let m₁ := (stageHaarMeasure I_inf H μ h₂).comap ι₁₂
  let m₂ := stageHaarMeasure I_inf H μ h₁
  have hsmul := Measure.isMulLeftInvariant_eq_smul_of_regular m₁ m₂
  suffices hsf : Measure.haarScalarFactor m₁ m₂ = 1 by
    change m₁ = m₂; rw [hsmul, hsf, one_smul]
  choose φ hφ_supp hφ_nn hφ_pos using fun ν : T₁ ↦ exists_continuous_nonneg_pos (1 : G ν.1)
  let f : ∀ ν : I, G ν → ℂ := fun ν x ↦
    if hν : ν ∈ T₁ then ((φ ⟨ν, hν⟩ x : ℝ) : ℂ)
    else (H ν : Set (G ν)).indicator (fun _ ↦ (1 : ℂ)) x
  have hf_cont : ∀ ν ∈ T₂, Continuous (f ν) := fun ν _ ↦ by
    dsimp only [f]
    split_ifs with hν
    · exact Complex.continuous_ofReal.comp (φ ⟨ν, hν⟩).continuous
    · have h_op : IsOpen (H ν : Set (G ν)) := hOpen ν fun hm ↦ hν (h₁ hm)
      have h_cl : IsClosed (H ν : Set (G ν)) := (H ν).isClosed_of_isOpen h_op
      rw [continuous_iff_continuousAt]; intro x
      by_cases hx : x ∈ (H ν : Set (G ν))
      · exact (continuousAt_const (y := (1 : ℂ))).congr
          (Filter.eventually_of_mem (h_op.mem_nhds hx) fun y hy ↦
            (Set.indicator_of_mem hy (fun _ ↦ (1 : ℂ))).symm)
      · exact (continuousAt_const (y := (0 : ℂ))).congr
          (Filter.eventually_of_mem (h_cl.isOpen_compl.mem_nhds hx) fun y hy ↦
            (Set.indicator_of_notMem hy (fun _ ↦ (1 : ℂ))).symm)
  have hf_int : ∀ ν ∈ T₂, Integrable (f ν) (μ ν) := fun ν hν₂ ↦ by
    by_cases hν : ν ∈ T₁
    · have hfeq : f ν = fun x ↦ ((φ ⟨ν, hν⟩ x : ℝ) : ℂ) := funext fun x ↦ by simp [f, hν]
      rw [hfeq]
      have hsupp : HasCompactSupport (fun x ↦ ((φ ⟨ν, hν⟩ x : ℝ) : ℂ)) :=
        HasCompactSupport.of_support_subset_isCompact (hφ_supp ⟨ν, hν⟩) fun x hx ↦
          subset_tsupport _ fun h0 ↦ hx (by simp [h0])
      exact (Complex.continuous_ofReal.comp (φ ⟨ν, hν⟩).continuous).integrable_of_hasCompactSupport
        hsupp
    · have hc := hCompact ν fun hm ↦ hν (h₁ hm)
      have hfeq : f ν = (H ν : Set (G ν)).indicator (fun _ ↦ (1 : ℂ)) :=
        funext fun x ↦ by simp [f, hν]
      rw [hfeq]
      exact (integrableOn_const hc.measure_lt_top.ne).integrable_indicator
        hc.isClosed.measurableSet
  let F₁ : stageSubgroup I_inf H T₁ → ℂ := fun x ↦
    ∏ ν : T₁, f ν.1 ((x : RestrictedDirectProduct I_inf G H) ν.1)
  let F₂ : stageSubgroup I_inf H T₂ → ℂ := fun y ↦
    ∏ ν : T₂, f ν.1 ((y : RestrictedDirectProduct I_inf G H) ν.1)
  obtain ⟨hc₁_0, hc₁_top⟩ := stagePrefactor_ne_zero_and_ne_top I_inf H hOpen hCompact μ hμ_norm h₁
  have hm₂_int : ∫ x, F₁ x ∂m₂ =
      (∏ᶠ ν, if ν ∉ T₁ then μ ν (H ν) else 1).toReal • ∏ ν ∈ T₁, ∫ y, f ν y ∂μ ν :=
    integral_stageHaarMeasure_finset_prod I_inf H hOpen hCompact μ hμ_norm h₁ f
      (fun ν hν ↦ hf_cont ν (h₁₂ hν)) (fun ν hν ↦ hf_int ν (h₁₂ hν))
  have hint_pos : ∀ ν ∈ T₁, ∫ y, f ν y ∂μ ν ≠ 0 := fun ν hν ↦ by
    have hr : 0 < ∫ y, φ ⟨ν, hν⟩ y ∂μ ν :=
      (φ ⟨ν, hν⟩).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (hφ_supp ⟨ν, hν⟩) (hφ_nn ⟨ν, hν⟩) (hφ_pos ⟨ν, hν⟩)
    have hfeq : f ν = fun y ↦ ((φ ⟨ν, hν⟩ y : ℝ) : ℂ) := by ext y; simp [f, hν]
    rw [hfeq, integral_complex_ofReal]
    exact Complex.ofReal_ne_zero.mpr hr.ne'
  have hm₂_ne : ∫ x, F₁ x ∂m₂ ≠ 0 := by
    rw [hm₂_int, Complex.real_smul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hc₁_0 hc₁_top).ne')
      (Finset.prod_ne_zero_iff.mpr hint_pos)
  have hF_ext_eq : ∀ x : stageSubgroup I_inf H T₁, F₂ (ι₁₂ x) = F₁ x := fun x ↦ by
    have hF₂ : F₂ (ι₁₂ x) = ∏ ν ∈ T₂, f ν ((x : RestrictedDirectProduct I_inf G H) ν) :=
      Finset.prod_coe_sort T₂ (fun ν ↦ f ν ((x : RestrictedDirectProduct I_inf G H) ν))
    have hF₁ : F₁ x = ∏ ν ∈ T₁, f ν ((x : RestrictedDirectProduct I_inf G H) ν) :=
      Finset.prod_coe_sort T₁ (fun ν ↦ f ν ((x : RestrictedDirectProduct I_inf G H) ν))
    rw [hF₂, hF₁, ← Finset.union_sdiff_of_subset h₁₂, Finset.prod_union Finset.sdiff_disjoint.symm]
    have hdiff : (∏ ν ∈ T₂ \ T₁, f ν ((x : RestrictedDirectProduct I_inf G H) ν)) = 1 := by
      refine Finset.prod_eq_one fun ν hν ↦ ?_
      have hnot₁ := (Finset.mem_sdiff.mp hν).2
      have hx_mem : (x : RestrictedDirectProduct I_inf G H) ν ∈ H ν :=
        (mem_stageSubgroup_iff_of_subset I_inf H h₁).mp x.2 ν hnot₁
      simp [f, hnot₁, Set.indicator_of_mem hx_mem]
    rw [hdiff, mul_one]
  have hF_ext_zero : ∀ y ∉ Set.range ι₁₂, F₂ y = 0 := fun y hy ↦ by
    have hnot : ¬ (y : RestrictedDirectProduct I_inf G H) ∈ stageSubgroup I_inf H T₁ := fun hy₁ ↦
      hy ⟨⟨y.1, hy₁⟩, rfl⟩
    rw [mem_stageSubgroup_iff_of_subset I_inf H h₁] at hnot
    push Not at hnot
    obtain ⟨ν, hν₁, hν_not⟩ := hnot
    have hν₂ : ν ∈ T₂ := by
      by_contra hnot₂
      exact hν_not ((mem_stageSubgroup_iff_of_subset I_inf H h₂).mp y.2 ν hnot₂)
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨ν, hν₂⟩ : T₂)) ?_
    simp [f, hν₁, Set.indicator_of_notMem hν_not]
  have hm₁_int : ∫ x, F₁ x ∂m₁ = ∫ y, F₂ y ∂(stageHaarMeasure I_inf H μ h₂) := by
    have hm_ι : MeasurableEmbedding ι₁₂ := hemb_ι₁₂.measurableEmbedding
    have hmap : m₁.map ι₁₂ = (stageHaarMeasure I_inf H μ h₂).restrict (Set.range ι₁₂) :=
      hm_ι.map_comap _
    have h1 : ∫ x, F₁ x ∂m₁ = ∫ y in Set.range ι₁₂, F₂ y ∂(stageHaarMeasure I_inf H μ h₂) := by
      rw [← hmap, hm_ι.integral_map]
      exact integral_congr_ae (.of_forall fun x ↦ (hF_ext_eq x).symm)
    rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact hF_ext_zero
  have hm₂_int_eq : ∫ x, F₁ x ∂m₁ = ∫ x, F₁ x ∂m₂ := by
    rw [hm₁_int, integral_stageHaarMeasure_finset_prod I_inf H hOpen hCompact μ hμ_norm h₂ f
        hf_cont hf_int,
      hm₂_int]
    have hsplit_prod : (∏ ν ∈ T₂, ∫ y, f ν y ∂μ ν) =
        (∏ ν ∈ T₁, ∫ y, f ν y ∂μ ν) * ∏ ν ∈ T₂ \ T₁, ∫ y, f ν y ∂μ ν := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset h₁₂]
      exact Finset.prod_union Finset.sdiff_disjoint.symm
    have hdiff_int : (∏ ν ∈ T₂ \ T₁, ∫ y, f ν y ∂μ ν) =
        (((∏ ν ∈ T₂ \ T₁, μ ν (H ν)).toReal : ℝ) : ℂ) := by
      have h_each : ∀ ν ∈ T₂ \ T₁, ∫ y, f ν y ∂μ ν = ((μ ν (H ν)).toReal : ℂ) := fun ν hν ↦ by
        have hnot₁ := (Finset.mem_sdiff.mp hν).2
        have hc := (hCompact ν fun hm ↦ hnot₁ (h₁ hm)).isClosed.measurableSet
        have hf_eq : f ν = (H ν : Set (G ν)).indicator (fun _ ↦ (1 : ℂ)) := by
          ext y; simp [f, hnot₁]
        rw [hf_eq, integral_indicator hc, setIntegral_const, Complex.real_smul, mul_one,
          Measure.real]
      rw [Finset.prod_congr rfl h_each, ← Complex.ofReal_prod, ENNReal.toReal_prod]
    rw [hsplit_prod, hdiff_int, Complex.real_smul, Complex.real_smul]
    calc ((∏ᶠ ν, if ν ∉ T₂ then μ ν (H ν) else 1).toReal : ℂ) *
          ((∏ ν ∈ T₁, ∫ y, f ν y ∂μ ν) * (((∏ ν ∈ T₂ \ T₁, μ ν (H ν)).toReal : ℝ) : ℂ))
        = (((∏ᶠ ν, if ν ∉ T₂ then μ ν (H ν) else 1).toReal *
            (∏ ν ∈ T₂ \ T₁, μ ν (H ν)).toReal : ℝ) : ℂ) * ∏ ν ∈ T₁, ∫ y, f ν y ∂μ ν := by
          push_cast; ring
      _ = ((∏ᶠ ν, if ν ∉ T₁ then μ ν (H ν) else 1).toReal : ℂ) * ∏ ν ∈ T₁, ∫ y, f ν y ∂μ ν := by
          congr 2
          rw [← ENNReal.toReal_mul, pref_split_finprod H μ hμ_norm h₁₂]
  have h_scale : Measure.haarScalarFactor m₁ m₂ • ∫ x, F₁ x ∂m₂ = ∫ x, F₁ x ∂m₂ := by
    rw [← integral_smul_nnreal_measure, ← hsmul, hm₂_int_eq]
  rw [NNReal.smul_def, Complex.real_smul] at h_scale
  have hcoe : ((Measure.haarScalarFactor m₁ m₂ : ℝ) : ℂ) = 1 :=
    mul_right_cancel₀ hm₂_ne (by simpa using h_scale)
  exact NNReal.coe_inj.mp (Complex.ofReal_injective hcoe)

/-- Canonical finite stage containing `I_inf` and all places where `μ ν (H ν) ≠ 1`. -/
@[nolint defsWithUnderscore]
def defaultStage (μ : ∀ ν, Measure (G ν)) : Finset I :=
  if h : {ν : I | μ ν (H ν) ≠ 1}.Finite then I_inf ∪ h.toFinset else I_inf

omit [∀ ν, TopologicalSpace (G ν)] in
theorem subset_defaultStage (μ : ∀ ν, Measure (G ν)) :
    I_inf ⊆ defaultStage I_inf H μ := by
  dsimp only [defaultStage]; split_ifs
  · exact Finset.subset_union_left
  · exact Subset.rfl

/-- The **restricted-product left Haar measure** $dg = \prod_\nu dg_\nu$ on
`RestrictedDirectProduct I_inf G H`, constructed as the regular Riesz–Markov–Kakutani Haar
measure glued from `stageHaarMeasure I_inf H μ (subset_defaultStage I_inf H μ)`. -/
@[nolint defsWithUnderscore]
def restrictedHaarMeasure
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    (μ : ∀ ν, Measure (G ν)) : Measure (RestrictedDirectProduct I_inf G H) :=
  if h : (∀ ν, IsTopologicalGroup (G ν)) ∧ (∀ ν, LocallyCompactSpace (G ν)) ∧
      (∀ ν, T2Space (G ν)) ∧ (∀ ν, BorelSpace (G ν)) ∧
      (∀ ν, IsHaarMeasure (μ ν)) ∧ (∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν))) ∧
      (∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν))) ∧
      (∀ᶠ ν in cofinite, μ ν (H ν) = 1) ∧
      BorelSpace (RestrictedDirectProduct I_inf G H) then
    let _ := h.1
    let _ := h.2.1
    let _ := h.2.2.1
    let _ := h.2.2.2.1
    let _ := h.2.2.2.2.1
    let hOpen := h.2.2.2.2.2.1
    let hCompact := h.2.2.2.2.2.2.1
    let hμ_norm := h.2.2.2.2.2.2.2.1
    let _ := h.2.2.2.2.2.2.2.2
    let _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
    let _ := locallyCompactSpace_restrictedDirectProduct I_inf H hOpen hCompact
    let _ : IsHaarMeasure (stageHaarMeasure I_inf H μ (subset_defaultStage I_inf H μ)) :=
      isHaarMeasure_stageHaarMeasure I_inf H hOpen hCompact μ hμ_norm
        (subset_defaultStage I_inf H μ)
    restrictedRegularHaar (isOpen_stageSubgroup I_inf H hOpen (defaultStage I_inf H μ))
      (stageHaarMeasure I_inf H μ (subset_defaultStage I_inf H μ))
  else 0

private lemma restrictedHaarMeasure_eq
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1) :
    let _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
    let _ := locallyCompactSpace_restrictedDirectProduct I_inf H hOpen hCompact
    let _ : IsHaarMeasure (stageHaarMeasure I_inf H μ (subset_defaultStage I_inf H μ)) :=
      isHaarMeasure_stageHaarMeasure I_inf H hOpen hCompact μ hμ_norm
        (subset_defaultStage I_inf H μ)
    restrictedHaarMeasure I_inf H μ =
      restrictedRegularHaar (isOpen_stageSubgroup I_inf H hOpen (defaultStage I_inf H μ))
        (stageHaarMeasure I_inf H μ (subset_defaultStage I_inf H μ)) := by
  dsimp only [restrictedHaarMeasure]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hOpen, hCompact, hμ_norm, inferInstance⟩)

/-- Existence of the restricted-product left Haar measure (`Proposition 1.3.1`). -/
theorem isHaarMeasure_restrictedHaarMeasure
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1) :
    IsHaarMeasure (restrictedHaarMeasure I_inf H μ) := by
  have _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
  have _ := locallyCompactSpace_restrictedDirectProduct I_inf H hOpen hCompact
  have _ := isHaarMeasure_stageHaarMeasure I_inf H hOpen hCompact μ hμ_norm
    (subset_defaultStage I_inf H μ)
  rw [restrictedHaarMeasure_eq I_inf H hOpen hCompact μ hμ_norm]
  exact isHaarMeasure_restrictedRegularHaar
    (isOpen_stageSubgroup I_inf H hOpen (defaultStage I_inf H μ))
    (stageHaarMeasure I_inf H μ (subset_defaultStage I_inf H μ))

/-- Regularity of the restricted-product left Haar measure (`Proposition 1.3.1`). -/
theorem regular_restrictedHaarMeasure
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1) :
    (restrictedHaarMeasure I_inf H μ).Regular := by
  have _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
  have _ := locallyCompactSpace_restrictedDirectProduct I_inf H hOpen hCompact
  have _ := isHaarMeasure_stageHaarMeasure I_inf H hOpen hCompact μ hμ_norm
    (subset_defaultStage I_inf H μ)
  rw [restrictedHaarMeasure_eq I_inf H hOpen hCompact μ hμ_norm]
  exact regular_restrictedRegularHaar
    (isOpen_stageSubgroup I_inf H hOpen (defaultStage I_inf H μ))
    (stageHaarMeasure I_inf H μ (subset_defaultStage I_inf H μ))

private lemma restrictedHaarMeasure_comap_defaultStage
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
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
  have _ := locallyCompactSpace_restrictedDirectProduct I_inf H hOpen hCompact
  have _ := isHaarMeasure_stageHaarMeasure I_inf H hOpen hCompact μ hμ_norm
    (subset_defaultStage I_inf H μ)
  have _ := regular_stageHaarMeasure I_inf H hOpen hCompact μ hμ_norm
    (subset_defaultStage I_inf H μ)
  rw [restrictedHaarMeasure_eq I_inf H hOpen hCompact μ hμ_norm]
  exact restrictedRegularHaar_comap_subgroup
    (isOpen_stageSubgroup I_inf H hOpen (defaultStage I_inf H μ))
    (stageHaarMeasure I_inf H μ (subset_defaultStage I_inf H μ))

private lemma eq_of_isMulLeftInvariant_comap_eq_of_regular
    {G₀ : Type*} [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
    [LocallyCompactSpace G₀] [MeasurableSpace G₀] [BorelSpace G₀]
    (m₁ m₂ : Measure G₀) [IsHaarMeasure m₁] [IsHaarMeasure m₂] [m₁.Regular] [m₂.Regular]
    {U : Subgroup G₀} (hU : IsOpen (U : Set G₀))
    (hcomap : m₁.comap U.subtype = m₂.comap U.subtype) :
    m₁ = m₂ := by
  have _ : LocallyCompactSpace U := (U.isClosed_of_isOpen hU).locallyCompactSpace
  have _ : BorelSpace U := Subtype.borelSpace (fun x : G₀ ↦ x ∈ U)
  have _ := isHaarMeasure_comap_openMonoidHom U.subtype hU.isOpenEmbedding_subtypeVal m₂
  have hm : MeasurableEmbedding U.subtype := hU.isOpenEmbedding_subtypeVal.measurableEmbedding
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : U)
  have hK_pos : 0 < m₂ (U.subtype '' K) := hm.comap_apply m₂ K ▸
    (isOpen_interior.measure_pos _ ⟨1, mem_interior_iff_mem_nhds.mpr hK_nhds⟩).trans_le
      (measure_mono interior_subset)
  refine eq_of_isMulLeftInvariant_apply_eq_of_regular m₁ m₂ hK_pos
    (hm.comap_apply m₂ K ▸ hK_comp.measure_lt_top.ne) ?_
  rw [← hm.comap_apply, ← hm.comap_apply, hcomap]

/-- **Stage restriction identity (`Proposition 1.3.1`)**: for EVERY finite set `S ⊇ I_inf`,
pulling back `restrictedHaarMeasure I_inf H μ` to `stageSubgroup I_inf H S` equals
`stageHaarMeasure I_inf H μ hS`. -/
theorem restrictedHaarMeasure_comap_stageSubgroup
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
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
  have _ := isHaarMeasure_restrictedHaarMeasure I_inf H hOpen hCompact μ hμ_norm
  have _ := regular_restrictedHaarMeasure I_inf H hOpen hCompact μ hμ_norm
  have hS₀_open := isOpen_stageSubgroup I_inf H hOpen S₀
  have hS'_open := isOpen_stageSubgroup I_inf H hOpen S'
  have hS'_closed := (stageSubgroup I_inf H S').isClosed_of_isOpen hS'_open
  have _ : LocallyCompactSpace (stageSubgroup I_inf H S') := hS'_closed.locallyCompactSpace
  have _ : BorelSpace (stageSubgroup I_inf H S') :=
    Subtype.borelSpace
      (p := fun x : RestrictedDirectProduct I_inf G H ↦ x ∈ stageSubgroup I_inf H S')
  have _ : BorelSpace (stageSubgroup I_inf H S₀) :=
    Subtype.borelSpace
      (p := fun x : RestrictedDirectProduct I_inf G H ↦ x ∈ stageSubgroup I_inf H S₀)
  have _ := isHaarMeasure_comap_openMonoidHom (stageSubgroup I_inf H S').subtype
    hS'_open.isOpenEmbedding_subtypeVal (restrictedHaarMeasure I_inf H μ)
  have _ : ((restrictedHaarMeasure I_inf H μ).comap (stageSubgroup I_inf H S').subtype).Regular :=
    Measure.Regular.comap' (restrictedHaarMeasure I_inf H μ) hS'_open.isOpenEmbedding_subtypeVal
  have _ := isHaarMeasure_stageHaarMeasure I_inf H hOpen hCompact μ hμ_norm hS'_sub
  have _ := regular_stageHaarMeasure I_inf H hOpen hCompact μ hμ_norm hS'_sub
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
    refine eq_of_isMulLeftInvariant_apply_eq_of_regular _ _ ?_ ?_ hB₀_eq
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
theorem restrictedHaarMeasure_restrict_stageSubgroup
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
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

/-- **Uniqueness of the restricted-product Haar measure (`Proposition 1.3.1`)**: any regular left
Haar measure `μ'` on `RestrictedDirectProduct I_inf G H` whose pullback to some finite stage
`S ⊇ I_inf` agrees with `stageHaarMeasure I_inf H μ hS` equals
`restrictedHaarMeasure I_inf H μ`. -/
theorem unique_restrictedHaarMeasure
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    (μ' : Measure (RestrictedDirectProduct I_inf G H)) [IsHaarMeasure μ'] [μ'.Regular]
    {S : Finset I} (hS : I_inf ⊆ S)
    (hμ'_stage : μ'.comap (stageSubgroup I_inf H S).subtype = stageHaarMeasure I_inf H μ hS) :
    μ' = restrictedHaarMeasure I_inf H μ := by
  have _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
  have _ := locallyCompactSpace_restrictedDirectProduct I_inf H hOpen hCompact
  have _ := isHaarMeasure_restrictedHaarMeasure I_inf H hOpen hCompact μ hμ_norm
  have _ := regular_restrictedHaarMeasure I_inf H hOpen hCompact μ hμ_norm
  refine eq_of_isMulLeftInvariant_comap_eq_of_regular μ' (restrictedHaarMeasure I_inf H μ)
    (isOpen_stageSubgroup I_inf H hOpen S) ?_
  rw [hμ'_stage, restrictedHaarMeasure_comap_stageSubgroup I_inf H hOpen hCompact μ hμ_norm hS]

end RestrictedHaar

end StageAndRestrictedHaar

/-! ### Section 2: Stage Exhaustion and Pure Tensor Products (`Proposition 1.3.2(i)–(ii)`) -/

section StageExhaustionAndTensors

variable {I : Type*} (I_inf : Finset I) {G : I → Type*} [∀ ν, Group (G ν)]
  [∀ ν, TopologicalSpace (G ν)] [∀ ν, MeasurableSpace (G ν)] (H : ∀ ν, Subgroup (G ν))

/-- **Stage exhaustion for $L^1$ functions (`Proposition 1.3.2(i)`)**. -/
theorem tendsto_integral_stageSubgroup_of_integrable
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : RestrictedDirectProduct I_inf G H → E}
    (hf : Integrable f (restrictedHaarMeasure I_inf H μ)) :
    Tendsto
      (fun S : Finset I ↦
        ∫ g in (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)),
          f g ∂(restrictedHaarMeasure I_inf H μ))
      atTop (nhds (∫ g, f g ∂(restrictedHaarMeasure I_inf H μ))) := by
  classical
  have _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
  have _ := locallyCompactSpace_restrictedDirectProduct I_inf H hOpen hCompact
  have _ := regular_restrictedHaarMeasure I_inf H hOpen hCompact μ hμ_norm
  let _ : SemilatticeSup (Finset I) := inferInstance
  have _ : Nonempty (Finset I) := ⟨∅⟩
  have hU_cov : (⋃ S : Finset I,
      (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H))) = Set.univ := by
    ext g; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, SetLike.mem_coe]
    have hfin : {ν : I | g ν ∉ refSubgroup I_inf H ν}.Finite := Filter.mem_cofinite.mp g.2
    refine ⟨I_inf ∪ hfin.toFinset, fun ν hν ↦ ?_⟩
    by_contra hxν; exact hν (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hxν))
  exact tendsto_integral_monotone_open_of_regular
    (fun S ↦ isOpen_stageSubgroup I_inf H hOpen S)
    (fun _ _ h ↦ stageSubgroup_mono I_inf H h) hU_cov hf

omit [∀ ν, MeasurableSpace (G ν)] in
/-- **Stage exhaustion for nonnegative continuous functions (`Proposition 1.3.2(i)`)**. -/
theorem lintegral_eq_iSup_stageSubgroup
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (f : RestrictedDirectProduct I_inf G H → ℝ≥0∞) (hf : Continuous f)
    (dg : Measure (RestrictedDirectProduct I_inf G H)) [dg.Regular] :
    ∫⁻ g, f g ∂dg =
      ⨆ S : {S : Finset I // I_inf ⊆ S},
        ∫⁻ g in (stageSubgroup I_inf H S.1 : Set (RestrictedDirectProduct I_inf G H)),
          f g ∂dg := by
  let _ : SemilatticeSup {S : Finset I // I_inf ⊆ S} :=
    { le := fun a b ↦ a.1 ≤ b.1
      le_refl := fun _ ↦ le_rfl
      le_trans := fun _ _ _ hab hbc ↦ hab.trans hbc
      le_antisymm := fun _ _ hab hba ↦ Subtype.ext (hab.antisymm hba)
      sup := fun a b ↦ ⟨a.1 ∪ b.1, a.2.trans Finset.subset_union_left⟩
      le_sup_left := fun _ _ ↦ Finset.subset_union_left
      le_sup_right := fun _ _ ↦ Finset.subset_union_right
      sup_le := fun _ _ _ hac hbc ↦ Finset.union_subset hac hbc }
  have _ : Nonempty {S : Finset I // I_inf ⊆ S} := ⟨⟨I_inf, Subset.rfl⟩⟩
  have hU_open : ∀ S : {S : Finset I // I_inf ⊆ S},
      IsOpen (stageSubgroup I_inf H S.1 : Set (RestrictedDirectProduct I_inf G H)) :=
    fun S ↦ isOpen_stageSubgroup I_inf H hOpen S.1
  have hU_mono : Monotone
      (fun S : {S : Finset I // I_inf ⊆ S} ↦
        (stageSubgroup I_inf H S.1 : Set (RestrictedDirectProduct I_inf G H))) :=
    fun _ _ h ↦ stageSubgroup_mono I_inf H h
  have hU_cov : (⋃ S : {S : Finset I // I_inf ⊆ S},
      (stageSubgroup I_inf H S.1 : Set (RestrictedDirectProduct I_inf G H))) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, SetLike.mem_coe]
    have hfin : {ν : I | x ν ∉ refSubgroup I_inf H ν}.Finite := Filter.mem_cofinite.mp x.2
    refine ⟨⟨I_inf ∪ hfin.toFinset, Finset.subset_union_left⟩, fun ν hν ↦ ?_⟩
    by_contra hxν; exact hν (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hxν))
  exact lintegral_eq_iSup_monotone_open_of_continuous_of_regular hU_open hU_mono hU_cov hf

/-- **Pure tensor product** $f(g) = \prod_\nu f_\nu(g_\nu)$ on
`RestrictedDirectProduct I_inf G H`. -/
@[expose, nolint defsWithUnderscore]
def restrictedTensorProd (f : ∀ ν, G ν → ℂ) (g : RestrictedDirectProduct I_inf G H) : ℂ :=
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

omit [∀ ν, MeasurableSpace (G ν)] in
/-- **Continuity of pure tensors (`Proposition 1.3.2(ii)`)**. -/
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

private lemma integrableOn_and_integral_stageSubgroup_restrictedTensorProd
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S : Finset I} (hS : I_inf ⊆ S) (hS_norm : ∀ ν ∉ S, μ ν (H ν) = 1)
    {f : ∀ ν, G ν → ℂ}
    (hf_cont : ∀ ν ∈ S, Continuous (f ν))
    (hf_int : ∀ ν ∈ S, Integrable (f ν) (μ ν))
    (hf_unram : ∀ ν ∉ S, ∀ h ∈ H ν, f ν h = 1) :
    IntegrableOn (restrictedTensorProd I_inf H f)
      (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H))
      (restrictedHaarMeasure I_inf H μ) ∧
    (∫ g in (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)),
      restrictedTensorProd I_inf H f g ∂(restrictedHaarMeasure I_inf H μ)) =
      ∏ ν ∈ S, ∫ x, f ν x ∂μ ν := by
  have _ := isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
  have hS_meas :
      MeasurableSet (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)) :=
    (isOpen_stageSubgroup I_inf H hOpen S).measurableSet
  have hm_val : MeasurableEmbedding
      (Subtype.val : stageSubgroup I_inf H S → RestrictedDirectProduct I_inf G H) :=
    MeasurableEmbedding.subtype_coe
      ((stageSubgroup I_inf H S).isClosed_of_isOpen
        (isOpen_stageSubgroup I_inf H hOpen S)).measurableSet
  have hpref_one : (∏ᶠ ν, if ν ∉ S then μ ν (H ν) else 1) = 1 :=
    finprod_eq_one_of_forall_eq_one fun ν ↦ by by_cases hνS : ν ∈ S <;> simp [hνS, hS_norm]
  have hcomp_eq : (fun x : stageSubgroup I_inf H S ↦
      restrictedTensorProd I_inf H f (x : RestrictedDirectProduct I_inf G H)) =
      fun x : stageSubgroup I_inf H S ↦
        ∏ ν : S, f ν.1 ((x : RestrictedDirectProduct I_inf G H) ν.1) := by
    ext x
    rw [restrictedTensorProd_eq_prod_of_mem_stageSubgroup I_inf H hS hf_unram x.2,
      ← Finset.prod_coe_sort S]
  obtain ⟨h_stage_int, h_stage_eq⟩ := integrable_and_integral_stageHaarMeasure_finset_prod
    I_inf H hOpen hCompact μ hμ_norm hS f hf_cont hf_int
  have hFS_cont : Continuous (fun g : RestrictedDirectProduct I_inf G H ↦ ∏ ν ∈ S, f ν (g ν)) :=
    continuous_finset_prod_complex S _
      fun ν hν ↦ (hf_cont ν hν).comp (RestrictedProduct.continuous_eval ν)
  have h_ae : restrictedTensorProd I_inf H f =ᵐ[
      (restrictedHaarMeasure I_inf H μ).restrict
        (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H))]
      fun g ↦ ∏ ν ∈ S, f ν (g ν) :=
    ae_restrict_of_forall_mem hS_meas fun g hg ↦
      restrictedTensorProd_eq_prod_of_mem_stageSubgroup I_inf H hS hf_unram hg
  have haesm : AEStronglyMeasurable (restrictedTensorProd I_inf H f)
      ((restrictedHaarMeasure I_inf H μ).restrict
        (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H))) :=
    hFS_cont.aestronglyMeasurable.congr h_ae.symm
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn,
      restrictedHaarMeasure_restrict_stageSubgroup I_inf H hOpen hCompact μ hμ_norm hS,
      integrable_map_measure]
    · simp_rw [Function.comp_def, hcomp_eq]
      exact h_stage_int
    · simpa [restrictedHaarMeasure_restrict_stageSubgroup I_inf H hOpen hCompact μ hμ_norm hS] using
        haesm
    · exact hm_val.measurable.aemeasurable
  · rw [← setIntegral_univ,
      restrictedHaarMeasure_restrict_stageSubgroup I_inf H hOpen hCompact μ hμ_norm hS,
      setIntegral_univ, hm_val.integral_map]
    simp_rw [hcomp_eq]
    rw [h_stage_eq, hpref_one, ENNReal.toReal_one, one_smul]

/-- **Stage integral factorization (`Proposition 1.3.2(ii)`)**. -/
theorem integral_stageSubgroup_restrictedTensorProd
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    {S : Finset I} (hS : I_inf ⊆ S) (hS_norm : ∀ ν ∉ S, μ ν (H ν) = 1)
    {f : ∀ ν, G ν → ℂ}
    (hf_cont : ∀ ν ∈ S, Continuous (f ν))
    (hf_int : ∀ ν ∈ S, Integrable (f ν) (μ ν))
    (hf_unram : ∀ ν ∉ S, ∀ h ∈ H ν, f ν h = 1) :
    (∫ g in (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)),
      restrictedTensorProd I_inf H f g ∂(restrictedHaarMeasure I_inf H μ)) =
      ∏ ν ∈ S, ∫ x, f ν x ∂μ ν :=
  (integrableOn_and_integral_stageSubgroup_restrictedTensorProd I_inf H hOpen hCompact μ hμ_norm
    hS hS_norm hf_cont hf_int hf_unram).2

private lemma lintegral_stageSubgroup_enorm_restrictedTensorProd
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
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
  let f_norm : ∀ ν, G ν → ℂ := fun ν x ↦ ((‖f ν x‖ : ℝ) : ℂ)
  have hf_norm_cont : ∀ ν ∈ S, Continuous (f_norm ν) := fun ν _ ↦
    Complex.continuous_ofReal.comp (hf_cont ν).norm
  have hf_norm_int : ∀ ν ∈ S, Integrable (f_norm ν) (μ ν) := fun ν _ ↦ (hf_int ν).norm.ofReal
  have hf_norm_unram : ∀ ν ∉ S, ∀ h ∈ H ν, f_norm ν h = 1 := fun ν hν h hh ↦ by
    simp [f_norm, hf_unram ν hν h hh]
  obtain ⟨hfn_int, hfn_eq⟩ := integrableOn_and_integral_stageSubgroup_restrictedTensorProd
    I_inf H hOpen hCompact μ hμ_norm hS hS_norm hf_norm_cont hf_norm_int hf_norm_unram
  have hS_meas :
      MeasurableSet (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)) :=
    (isOpen_stageSubgroup I_inf H hOpen S).measurableSet
  have hnorm_ae :
      (fun g ↦ ‖restrictedTensorProd I_inf H f g‖) =ᵐ[
        (restrictedHaarMeasure I_inf H μ).restrict
          (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H))]
        fun g ↦ (restrictedTensorProd I_inf H f_norm g).re := by
    refine ae_restrict_of_forall_mem hS_meas fun g hg ↦ ?_
    dsimp only
    rw [restrictedTensorProd_eq_prod_of_mem_stageSubgroup I_inf H hS hf_unram hg,
      restrictedTensorProd_eq_prod_of_mem_stageSubgroup I_inf H hS hf_norm_unram hg,
      norm_prod, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hnorm_int : Integrable (fun g ↦ ‖restrictedTensorProd I_inf H f g‖)
      ((restrictedHaarMeasure I_inf H μ).restrict
        (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H))) :=
    hfn_int.re.congr hnorm_ae.symm
  have h_enorm_eq :
      (∫⁻ g in (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)),
        ‖restrictedTensorProd I_inf H f g‖ₑ ∂(restrictedHaarMeasure I_inf H μ)) =
        ENNReal.ofReal
          (∫ g in (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)),
            ‖restrictedTensorProd I_inf H f g‖ ∂(restrictedHaarMeasure I_inf H μ)) := by
    have h1 := (ofReal_integral_norm_eq_lintegral_eNorm hnorm_int).symm
    simp only [Real.norm_of_nonneg (norm_nonneg _), eNorm_norm] at h1
    exact h1
  have hint_real_eq :
      (∫ g in (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)),
        ‖restrictedTensorProd I_inf H f g‖ ∂(restrictedHaarMeasure I_inf H μ)) =
        ∏ ν ∈ S, ∫ x, ‖f ν x‖ ∂μ ν := by
    have hre :
        (∫ g in (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)),
          (restrictedTensorProd I_inf H f_norm g).re ∂(restrictedHaarMeasure I_inf H μ)) =
        (∫ g in (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)),
          restrictedTensorProd I_inf H f_norm g ∂(restrictedHaarMeasure I_inf H μ)).re := by
      simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hfn_int
    rw [integral_congr_ae hnorm_ae, hre, hfn_eq]
    have hprod_eq : (∏ ν ∈ S, ∫ x, f_norm ν x ∂μ ν) =
        ((∏ ν ∈ S, ∫ x, ‖f ν x‖ ∂μ ν : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun ν _ ↦ integral_complex_ofReal
    rw [hprod_eq, Complex.ofReal_re]
  rw [h_enorm_eq, hint_real_eq,
    ENNReal.ofReal_prod_of_nonneg fun ν _ ↦ integral_nonneg fun _ ↦ norm_nonneg _]

/-- **Global $L^1$ integrability of pure tensors (`Proposition 1.3.2(ii)`)**. -/
theorem integrable_restrictedTensorProd_of_prod_lt_top
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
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
  have _ := isHaarMeasure_restrictedHaarMeasure I_inf H hOpen hCompact μ hμ_norm
  have _ := regular_restrictedHaarMeasure I_inf H hOpen hCompact μ hμ_norm
  have hf_glob_cont : Continuous (restrictedTensorProd I_inf H f) :=
    continuous_restrictedTensorProd I_inf H hOpen hf_cont hf_unram
  refine ⟨hf_glob_cont.aestronglyMeasurable, ?_⟩
  change (∫⁻ g, ‖restrictedTensorProd I_inf H f g‖ₑ ∂dg) < ⊤
  rw [lintegral_eq_iSup_stageSubgroup I_inf H hOpen _ hf_glob_cont.eNorm dg]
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

/-- **Global Fubini factorization for pure tensors (`Proposition 1.3.2(ii)`, eq. (1.6))**: under
the hypotheses of `integrable_restrictedTensorProd_of_prod_lt_top`, the global integral of
`restrictedTensorProd I_inf H f` factors as `∏' ν, ∫ x, f ν x ∂μ ν`. -/
theorem integral_restrictedTensorProd_of_prod_lt_top
    [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, BorelSpace (G ν)]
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
      (fun ν _ ↦ hf_cont ν) (fun ν _ ↦ hf_int ν)
      (fun ν hν ↦ hf_unram ν fun hm ↦ hν (hS hm))
  exact hhas.tprod_eq.symm

end StageExhaustionAndTensors

end Papers.arxiv_2307_12007
