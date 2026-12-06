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

public import PaperLib.Analysis.Fourier.IdempotentMeasure.Basic
public import PaperLib.Analysis.Fourier.PontryaginTopology
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.FourierInversion
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.PlancherelMeasure
public import PaperLib.Topology.Algebra.Group.PontryaginDuality
public import Papers.arxiv_2307_12007.RestrictedMeasures
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Polish

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.UrysohnsLemma

/-!
# Dual Haar Measures, Subgroup Orthogonality, and Pure Tensor Fourier Transforms

This module formalizes the dual-measure, subgroup-orthogonality, volume-duality, and pure-tensor
Fourier transform results of Section 1.3 (Proposition 1.3.2(iii) and equations on lines 254–288) of
Subham De, *Meromorphic Continuation Of Global Zeta Function For Number Fields*
(`arXiv:2307.12007v1`), in Lean with standard Lean axioms. Fourier inversion on $V^1(G)$ is
formalized in `Papers.arxiv_2307_12007.FourierInversion`, and the Section 1.3
counterexample is formalized in `Papers.arxiv_2307_12007.FourierInversionCounterexample`.

## Main declarations

* `Papers.arxiv_2307_12007.mem_pontryaginAnnihilator_iff_mem_dualAnnihilator`: identification
  between `Subgroup.pontryaginAnnihilator` and `PontryaginDual.dualAnnihilator`.
* `Papers.arxiv_2307_12007.dualHaarMeasure`: the dual (Plancherel) Haar measure
  $d\chi_0 = \widehat{dg_0}$ on `PontryaginDual G₀` associated to a regular Haar measure on `G₀`.
* `Papers.arxiv_2307_12007.probSubgroupMeasure_eq_haarProb`,
  `Papers.arxiv_2307_12007.setIntegral_char_subgroup_eq_ite`,
  `Papers.arxiv_2307_12007.l1FourierTransform_indicator_subgroup`: character orthogonality on a
  compact open subgroup $H_0 \le G_0$, evaluating $\int_{H_0} \chi(g)\,dg_0$ and
  $\widehat{\mathbf{1}_{H_0}}(\chi)$ to $\mathrm{Vol}(H_0)$ for $\chi \in H_0^\perp$ and $0$
  otherwise.
* `Papers.arxiv_2307_12007.dualHaarMeasure_pontryaginAnnihilator_mul_eq_one`,
  `Papers.arxiv_2307_12007.dualHaarMeasure_pontryaginAnnihilator_eq_one_of_eq_one`: dual volume
  identity $\mathrm{Vol}(H_0) \cdot \mathrm{Vol}(H_0^*) = 1$ and $\mathrm{Vol}(H_0^*) = 1$ when
  $\mathrm{Vol}(H_0) = 1$.
* `Papers.arxiv_2307_12007.l1FourierTransform_restrictedTensorProd`,
  `Papers.arxiv_2307_12007.haarScalarFactor_dualHaarMeasure_eq_one`,
  `Papers.arxiv_2307_12007.map_dualHaarMeasure_pontryaginDualRestrictedEquiv`,
  `Papers.arxiv_2307_12007.integrable_l1FourierTransform_restrictedTensorProd`: product
  factorization $\hat{f}(\chi) = \prod_\nu \widehat{f_\nu}(\chi_\nu)$, identification of the dual
  Haar measure $d\chi = \widehat{dg}$ with the restricted product $\prod_\nu d\chi_\nu$ (with
  Haar scalar factor $1$), and $L^1(\widehat{G}, d\chi)$ integrability of $\hat{f}$ for pure
  tensors (Proposition 1.3.2(iii)).

## Source correspondence

* Section 1.3 (`arXiv:2307.12007v1`, lines 248–288):
  - Proposition 1.3.2(iii) (lines 248–252): `l1FourierTransform_restrictedTensorProd`,
    `integrable_l1FourierTransform_restrictedTensorProd`.
  - Dual measure & orthogonality (lines 254–276): `dualHaarMeasure`,
    `setIntegral_char_subgroup_eq_ite`, `l1FourierTransform_indicator_subgroup`,
    `mem_pontryaginAnnihilator_iff_mem_dualAnnihilator`.
  - Volume duality (lines 284–288): `dualHaarMeasure_pontryaginAnnihilator_mul_eq_one`,
    `dualHaarMeasure_pontryaginAnnihilator_eq_one_of_eq_one`,
    `haarScalarFactor_dualHaarMeasure_eq_one`,
    `map_dualHaarMeasure_pontryaginDualRestrictedEquiv`.

## Formalization notes

* In `arXiv:2307.12007v1`, Proposition 1.3.2(iii) (lines 248–252) asserts that
  $\hat{f} \in L^1(\hat{G})$ without assuming $\widehat{f_\nu} \in L^1(\widehat{G_\nu})$ at
  the finitely many ramified places $\nu \in S_0$ where $f_\nu \ne \mathbf{1}_{H_\nu}$, and prints
  $\hat{f_\nu}(g) = \prod_\nu \hat{f_\nu}(g_\nu)$ with $g \in G$ rather than $\chi \in \hat{G}$.
  `l1FourierTransform_restrictedTensorProd` and `integrable_l1FourierTransform_restrictedTensorProd`
  evaluate $\hat{f}(\chi)$ at $\chi \in \widehat{G}$ under the hypothesis that $\widehat{f_\nu}$ is
  integrable for $\nu \in S_0$; a counterexample on the circle group showing necessity of this
  hypothesis is proved in `Papers.arxiv_2307_12007.FourierInversionCounterexample`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory MeasureTheory.Measure PontryaginDual Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Pointwise RestrictedProduct

namespace Papers.arxiv_2307_12007

attribute [local instance] Classical.propDecidable

/-! ### Section 1: Dual Haar Measures, Subgroup Orthogonality, and Volume Duality -/

section SubgroupOrthogonality

/-- Equivalence between `Subgroup.pontryaginAnnihilator` and `PontryaginDual.dualAnnihilator`. -/
theorem mem_pontryaginAnnihilator_iff_mem_dualAnnihilator
    {G₀ : Type*} [CommGroup G₀] [TopologicalSpace G₀]
    {H₀ : Subgroup G₀} {χ : PontryaginDual G₀} :
    χ ∈ H₀.pontryaginAnnihilator ↔ χ ∈ PontryaginDual.dualAnnihilator H₀ :=
  Iff.rfl

/-- The **dual Haar measure** $d\chi_0 = \widehat{dg_0}$ on `PontryaginDual G₀` associated to a
regular Haar measure `μ₀` on a locally compact Hausdorff abelian group `G₀`, given by
`PontryaginDual.plancherelMeasure μ₀`. -/
@[expose, nolint defsWithUnderscore]
def dualHaarMeasure {G₀ : Type*} [CommGroup G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [LocallyCompactSpace G₀] [T2Space G₀]
    [MeasurableSpace G₀] [BorelSpace G₀]
    (μ₀ : Measure G₀) [μ₀.IsHaarMeasure] [μ₀.Regular]
    [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)] :
    Measure (PontryaginDual G₀) :=
  PontryaginDual.plancherelMeasure μ₀

theorem dualHaarMeasure_def {G₀ : Type*} [CommGroup G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [LocallyCompactSpace G₀] [T2Space G₀]
    [MeasurableSpace G₀] [BorelSpace G₀]
    (μ₀ : Measure G₀) [μ₀.IsHaarMeasure] [μ₀.Regular]
    [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)] :
    dualHaarMeasure μ₀ = PontryaginDual.plancherelMeasure μ₀ := rfl

instance isHaarMeasure_dualHaarMeasure {G₀ : Type*} [CommGroup G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [LocallyCompactSpace G₀] [T2Space G₀]
    [MeasurableSpace G₀] [BorelSpace G₀]
    (μ₀ : Measure G₀) [μ₀.IsHaarMeasure] [μ₀.Regular]
    [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)] :
    (dualHaarMeasure μ₀).IsHaarMeasure :=
  PontryaginDual.plancherelMeasure_isHaarMeasure μ₀

instance regular_dualHaarMeasure {G₀ : Type*} [CommGroup G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [LocallyCompactSpace G₀] [T2Space G₀]
    [MeasurableSpace G₀] [BorelSpace G₀]
    (μ₀ : Measure G₀) [μ₀.IsHaarMeasure] [μ₀.Regular]
    [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)] :
    (dualHaarMeasure μ₀).Regular :=
  PontryaginDual.plancherelMeasure_regular μ₀

/-- On a compact open subgroup `H₀ ≤ G₀`, `probSubgroupMeasure μ₀ H₀` agrees with the canonical
compact-group Haar probability measure `TauCeti.haarProb H₀`. -/
theorem probSubgroupMeasure_eq_haarProb {G₀ : Type*} [CommGroup G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [T2Space G₀]
    [MeasurableSpace G₀] [BorelSpace G₀] (μ₀ : Measure G₀) [IsHaarMeasure μ₀]
    {H₀ : Subgroup G₀} (hOpen : IsOpen (H₀ : Set G₀)) (hCompact : IsCompact (H₀ : Set G₀)) :
    let _ : MeasurableSpace H₀ := Subtype.instMeasurableSpace
    have _ : BorelSpace H₀ := Subtype.borelSpace (p := fun x : G₀ ↦ x ∈ H₀)
    have _ : CompactSpace H₀ := isCompact_iff_compactSpace.mp hCompact
    probSubgroupMeasure μ₀ H₀ = TauCeti.haarProb H₀ := by
  intro _ _ _
  have _ : IsProbabilityMeasure (probSubgroupMeasure μ₀ H₀) :=
    isProbabilityMeasure_probSubgroupMeasure μ₀ hOpen hCompact
  have _ : IsHaarMeasure (probSubgroupMeasure μ₀ H₀) :=
    isHaarMeasure_probSubgroupMeasure μ₀ hOpen hCompact
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure (probSubgroupMeasure μ₀ H₀)
    (TauCeti.haarProb H₀)

private def restrictCharacterToSubgroup {G₀ : Type*} [CommGroup G₀] [TopologicalSpace G₀]
    (H₀ : Subgroup G₀) (χ : PontryaginDual G₀) : PontryaginDual H₀ :=
  PontryaginDual.map ⟨H₀.subtype, continuous_subtype_val⟩ χ

private lemma restrictCharacterToSubgroup_eq_one_iff {G₀ : Type*} [CommGroup G₀]
    [TopologicalSpace G₀] {H₀ : Subgroup G₀} {χ : PontryaginDual G₀} :
    restrictCharacterToSubgroup H₀ χ = 1 ↔ χ ∈ H₀.pontryaginAnnihilator := by
  refine ⟨fun h s hs ↦ ?_, fun h ↦ PontryaginDual.ext fun x ↦ h x.1 x.2⟩
  exact DFunLike.congr_fun h ⟨s, hs⟩

/-- **Character orthogonality on a compact open subgroup** (`main.tex` line 265): for a compact
open subgroup `H₀ ≤ G₀` and any continuous unitary character `χ : PontryaginDual G₀`,
$$\int_{H_0} \chi(g)\,dg_0 = \begin{cases} \mathrm{Vol}(H_0) & \text{if } \chi|_{H_0} = 1,\\
0 & \text{otherwise.} \end{cases}$$ -/
theorem setIntegral_char_subgroup_eq_ite {G₀ : Type*} [CommGroup G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [T2Space G₀]
    [MeasurableSpace G₀] [BorelSpace G₀] (μ₀ : Measure G₀) [IsHaarMeasure μ₀]
    {H₀ : Subgroup G₀} (hOpen : IsOpen (H₀ : Set G₀)) (hCompact : IsCompact (H₀ : Set G₀))
    (χ : PontryaginDual G₀) :
    ∫ x in (H₀ : Set G₀), (χ x : ℂ) ∂μ₀ =
      if χ ∈ H₀.pontryaginAnnihilator then (μ₀.real (H₀ : Set G₀) : ℂ) else 0 := by
  let _ : MeasurableSpace H₀ := Subtype.instMeasurableSpace
  have _ : BorelSpace H₀ := Subtype.borelSpace (p := fun x : G₀ ↦ x ∈ H₀)
  have _ : CompactSpace H₀ := isCompact_iff_compactSpace.mp hCompact
  have hmeas : MeasurableSet (H₀ : Set G₀) := hCompact.isClosed.measurableSet
  have hpos : 0 < μ₀ (H₀ : Set G₀) := hOpen.measure_pos μ₀ ⟨1, H₀.one_mem⟩
  have htop : μ₀ (H₀ : Set G₀) ≠ ⊤ := hCompact.measure_lt_top.ne
  have hcomap_eq : μ₀.comap Subtype.val = μ₀ (H₀ : Set G₀) • probSubgroupMeasure μ₀ H₀ := by
    rw [probSubgroupMeasure_def, smul_smul, ENNReal.mul_inv_cancel hpos.ne' htop, one_smul]
  have hset : (∫ x in (H₀ : Set G₀), (χ x : ℂ) ∂μ₀) =
      ∫ y : H₀, ((restrictCharacterToSubgroup H₀ χ y : Circle) : ℂ) ∂(μ₀.comap Subtype.val) := by
    rw [← integral_subtype_comap hmeas]
    rfl
  rw [hset, hcomap_eq, integral_smul_measure, probSubgroupMeasure_eq_haarProb μ₀ hOpen hCompact,
    PontryaginDual.integral_haarProb_eq_ite (restrictCharacterToSubgroup H₀ χ), Measure.real]
  by_cases hχ : χ ∈ H₀.pontryaginAnnihilator
  · have hres1 : restrictCharacterToSubgroup H₀ χ = 1 :=
      restrictCharacterToSubgroup_eq_one_iff.mpr hχ
    simp only [hχ, hres1, ↓reduceIte, Complex.real_smul, mul_one]
  · have hres_ne : restrictCharacterToSubgroup H₀ χ ≠ 1 :=
      fun h ↦ hχ (restrictCharacterToSubgroup_eq_one_iff.mp h)
    simp only [hχ, hres_ne, ↓reduceIte, smul_zero]

/-- **Fourier transform of the indicator of a compact open subgroup** (`main.tex` lines 263–271):
$$\widehat{\mathbf{1}_{H_0}}(\chi) =
\begin{cases} \mathrm{Vol}(H_0) & \text{if } \chi \in H_0^\perp,\\
0 & \text{otherwise.} \end{cases}$$ -/
theorem l1FourierTransform_indicator_subgroup {G₀ : Type*} [CommGroup G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [T2Space G₀]
    [MeasurableSpace G₀] [BorelSpace G₀] (μ₀ : Measure G₀) [IsHaarMeasure μ₀]
    {H₀ : Subgroup G₀} (hOpen : IsOpen (H₀ : Set G₀)) (hCompact : IsCompact (H₀ : Set G₀))
    (χ : PontryaginDual G₀) :
    l1FourierTransform μ₀ ((H₀ : Set G₀).indicator (fun _ ↦ (1 : ℂ))) χ =
      if χ ∈ H₀.pontryaginAnnihilator then (μ₀.real (H₀ : Set G₀) : ℂ) else 0 := by
  have hmeas : MeasurableSet (H₀ : Set G₀) := hCompact.isClosed.measurableSet
  rw [l1FourierTransform_def]
  have hfun : (fun x : G₀ ↦ (H₀ : Set G₀).indicator (fun _ ↦ (1 : ℂ)) x * star (χ x : ℂ)) =
      (H₀ : Set G₀).indicator (fun x ↦ ((χ⁻¹ x : Circle) : ℂ)) := by
    ext x
    by_cases hx : x ∈ H₀
    · simp only [Set.indicator_of_mem hx, one_mul, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj,
        RCLike.star_def]
    · simp [hx]
  rw [hfun, integral_indicator hmeas, setIntegral_char_subgroup_eq_ite μ₀ hOpen hCompact χ⁻¹]
  have hinv_iff : χ⁻¹ ∈ H₀.pontryaginAnnihilator ↔ χ ∈ H₀.pontryaginAnnihilator :=
    ⟨fun h ↦ inv_inv χ ▸ H₀.pontryaginAnnihilator.inv_mem h,
     fun h ↦ H₀.pontryaginAnnihilator.inv_mem h⟩
  by_cases hχ : χ ∈ H₀.pontryaginAnnihilator
  · simp only [hinv_iff.mpr hχ, hχ, ↓reduceIte]
  · simp only [mt hinv_iff.mp hχ, hχ, ↓reduceIte]

/-- **Dual volume identity** (`main.tex` line 286): for a compact open subgroup $H_0 \le G_0$ and
regular Haar measure $\mu_0$ on $G_0$,
$$\mathrm{Vol}(H_0) \cdot \mathrm{Vol}(H_0^*) = 1$$
with respect to $\mu_0$ and `dualHaarMeasure μ₀`. -/
theorem dualHaarMeasure_pontryaginAnnihilator_mul_eq_one {G₀ : Type*} [CommGroup G₀]
    [TopologicalSpace G₀] [IsTopologicalGroup G₀] [LocallyCompactSpace G₀] [T2Space G₀]
    [MeasurableSpace G₀] [BorelSpace G₀]
    (μ₀ : Measure G₀) [μ₀.IsHaarMeasure] [μ₀.Regular]
    [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)]
    {H₀ : Subgroup G₀} (hOpen : IsOpen (H₀ : Set G₀)) (hCompact : IsCompact (H₀ : Set G₀)) :
    μ₀.real (H₀ : Set G₀) *
      (dualHaarMeasure μ₀).real (H₀.pontryaginAnnihilator : Set (PontryaginDual G₀)) = 1 := by
  let f₀ : G₀ → ℂ := (H₀ : Set G₀).indicator (fun _ ↦ (1 : ℂ))
  have hclosed : IsClosed (H₀ : Set G₀) := H₀.isClosed_of_isOpen hOpen
  have hmeas : MeasurableSet (H₀ : Set G₀) := hclosed.measurableSet
  have hf₀_cont : Continuous f₀ :=
    continuous_indicator (by simp [frontier, hOpen.interior_eq]) continuousOn_const
  have hf₀_int : Integrable f₀ μ₀ :=
    (integrableOn_const hCompact.measure_lt_top.ne).integrable_indicator hmeas
  have hhat_eq : l1FourierTransform μ₀ f₀ =
      (H₀.pontryaginAnnihilator : Set (PontryaginDual G₀)).indicator
        (fun _ ↦ (μ₀.real (H₀ : Set G₀) : ℂ)) := by
    ext χ
    rw [l1FourierTransform_indicator_subgroup μ₀ hOpen hCompact χ]
    by_cases hχ : χ ∈ H₀.pontryaginAnnihilator
    · simp only [hχ, ↓reduceIte]
      exact (Set.indicator_of_mem hχ (fun _ ↦ (μ₀.real (H₀ : Set G₀) : ℂ))).symm
    · simp only [hχ, ↓reduceIte]
      exact (Set.indicator_of_notMem hχ (fun _ ↦ (μ₀.real (H₀ : Set G₀) : ℂ))).symm
  have _ : CompactSpace H₀.pontryaginAnnihilator :=
    Subgroup.compactSpace_pontryaginAnnihilator_of_openSubgroup ⟨H₀, hOpen⟩
  have hperp_comp : IsCompact (H₀.pontryaginAnnihilator : Set (PontryaginDual G₀)) :=
    isCompact_iff_compactSpace.mpr inferInstance
  have hhat_int : Integrable (l1FourierTransform μ₀ f₀) (dualHaarMeasure μ₀) := by
    rw [hhat_eq]
    exact (integrableOn_const hperp_comp.measure_lt_top.ne).integrable_indicator
      hperp_comp.isClosed.measurableSet
  have hinv := PontryaginDual.eq_l1InverseFourierTransform_l1FourierTransform_of_continuous
    μ₀ hf₀_cont hf₀_int hhat_int 1
  have hf₀_one : f₀ 1 = 1 := Set.indicator_of_mem H₀.one_mem _
  rw [hf₀_one, l1InverseFourierTransform_apply, hhat_eq, ← dualHaarMeasure_def] at hinv
  have hhint : (∫ χ : PontryaginDual G₀,
      (H₀.pontryaginAnnihilator : Set (PontryaginDual G₀)).indicator
        (fun _ ↦ (μ₀.real (H₀ : Set G₀) : ℂ)) χ * ((χ 1 : Circle) : ℂ)
        ∂(dualHaarMeasure μ₀)) =
      (((μ₀.real (H₀ : Set G₀) *
        (dualHaarMeasure μ₀).real (H₀.pontryaginAnnihilator : Set (PontryaginDual G₀)) : ℝ)) :
        ℂ) := by
    have h1 : (fun χ : PontryaginDual G₀ ↦
        (H₀.pontryaginAnnihilator : Set (PontryaginDual G₀)).indicator
          (fun _ ↦ (μ₀.real (H₀ : Set G₀) : ℂ)) χ * ((χ 1 : Circle) : ℂ)) =
        (H₀.pontryaginAnnihilator : Set (PontryaginDual G₀)).indicator
          (fun _ ↦ (μ₀.real (H₀ : Set G₀) : ℂ)) := by
      ext χ
      by_cases hχ : χ ∈ H₀.pontryaginAnnihilator
      · simp only [Set.indicator_of_mem hχ, _root_.map_one, Circle.coe_one, mul_one]
      · simp only [Set.indicator_of_notMem hχ, zero_mul]
    rw [h1, integral_indicator hperp_comp.isClosed.measurableSet, setIntegral_const,
      Complex.real_smul, Complex.ofReal_mul, mul_comm]
  rw [hhint] at hinv
  exact Complex.ofReal_injective hinv.symm

/-- When $\mathrm{Vol}(H_0) = 1$, the dual annihilator also has unit volume
$\mathrm{Vol}(H_0^*) = 1$ (`main.tex` line 288). -/
theorem dualHaarMeasure_pontryaginAnnihilator_eq_one_of_eq_one {G₀ : Type*} [CommGroup G₀]
    [TopologicalSpace G₀] [IsTopologicalGroup G₀] [LocallyCompactSpace G₀] [T2Space G₀]
    [MeasurableSpace G₀] [BorelSpace G₀]
    (μ₀ : Measure G₀) [μ₀.IsHaarMeasure] [μ₀.Regular]
    [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)]
    {H₀ : Subgroup G₀} (hOpen : IsOpen (H₀ : Set G₀)) (hCompact : IsCompact (H₀ : Set G₀))
    (h1 : μ₀ (H₀ : Set G₀) = 1) :
    dualHaarMeasure μ₀ (H₀.pontryaginAnnihilator : Set (PontryaginDual G₀)) = 1 := by
  have hmul := dualHaarMeasure_pontryaginAnnihilator_mul_eq_one μ₀ hOpen hCompact
  have hreal1 : μ₀.real (H₀ : Set G₀) = 1 := by simp [Measure.real, h1]
  rw [hreal1, one_mul] at hmul
  have _ : CompactSpace H₀.pontryaginAnnihilator :=
    Subgroup.compactSpace_pontryaginAnnihilator_of_openSubgroup ⟨H₀, hOpen⟩
  have hperp_comp : IsCompact (H₀.pontryaginAnnihilator : Set (PontryaginDual G₀)) :=
    isCompact_iff_compactSpace.mpr inferInstance
  exact (ENNReal.toReal_eq_one_iff _).mp hmul

end SubgroupOrthogonality

/-! ### Section 2: Fourier Transform of Pure Tensors on Restricted Direct Products
(Proposition 1.3.2(iii)) -/

section RestrictedTensorFourier

variable {I : Type*} (I_inf : Finset I) {G : I → Type*}
  [∀ ν, CommGroup (G ν)] [∀ ν, TopologicalSpace (G ν)]
  [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
  [∀ ν, T2Space (G ν)]
  [∀ ν, MeasurableSpace (G ν)] [∀ ν, BorelSpace (G ν)]
  (H : ∀ ν, Subgroup (G ν))

omit [∀ ν, T2Space (G ν)] [∀ ν, MeasurableSpace (G ν)] [∀ ν, BorelSpace (G ν)] in
private lemma dual_isCompact_and_isOpen (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν))) :
    (∀ ν ∉ I_inf, IsOpen ((H ν).pontryaginAnnihilator : Set (PontryaginDual (G ν)))) ∧
      (∀ ν ∉ I_inf, IsCompact ((H ν).pontryaginAnnihilator : Set (PontryaginDual (G ν)))) :=
  ⟨fun _ hν ↦ (isCompact_and_isOpen_pontryaginAnnihilator_of_notMem I_inf H hOpen hCompact hν).2,
   fun _ hν ↦ (isCompact_and_isOpen_pontryaginAnnihilator_of_notMem I_inf H hOpen hCompact hν).1⟩

omit [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
  [∀ ν, T2Space (G ν)] [∀ ν, MeasurableSpace (G ν)] [∀ ν, BorelSpace (G ν)] in
/-- Pointwise identity factoring `restrictedTensorProd I_inf H f g * star (χ g : ℂ)` as a pure
tensor on `RestrictedDirectProduct I_inf G H`. -/
theorem restrictedTensorProd_mul_star_char_eq (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    {S₀ : Finset I} (_hS₀ : I_inf ⊆ S₀)
    {f : ∀ ν, G ν → ℂ} (hf_unram : ∀ ν ∉ S₀, ∀ h ∈ H ν, f ν h = 1)
    (χ : PontryaginDual (RestrictedDirectProduct I_inf G H))
    (g : RestrictedDirectProduct I_inf G H) :
    restrictedTensorProd I_inf H f g * star (χ g : ℂ) =
      restrictedTensorProd I_inf H
        (fun ν x ↦ f ν x * star ((PontryaginDual.map (singleFactor I_inf H ν) χ x : Circle) : ℂ))
        g := by
  let ψ : ∀ ν, PontryaginDual (G ν) := fun ν ↦ PontryaginDual.map (singleFactor I_inf H ν) χ
  have hχ_eq : (χ g : ℂ) = ∏ᶠ ν, (ψ ν (g ν) : ℂ) := by
    rw [pontryaginDual_eq_finprod_singleFactor I_inf H hOpen χ g]
    have hsupp : (Function.mulSupport fun ν ↦ χ (singleFactor I_inf H ν (g ν))).Finite := by
      have hcof : ∀ᶠ ν in cofinite, χ (singleFactor I_inf H ν (g ν)) = 1 := by
        filter_upwards [eventually_pontryaginDual_mem_annihilator I_inf H hOpen χ,
          (eventually_mem_refSubgroup_iff_eventually_mem I_inf H).mp g.2] with ν h₁ h₂
          using h₁ (g ν) h₂
      exact (Filter.mem_cofinite.mp hcof).subset fun ν hν ↦ hν
    exact map_finprod (MonoidHom.mk ⟨fun z : Circle ↦ (z : ℂ), rfl⟩ fun _ _ ↦ rfl) hsupp
  have hfin_f : (Function.mulSupport fun ν ↦ f ν (g ν)).Finite := by
    have hcof : ∀ᶠ ν in cofinite, f ν (g ν) = 1 := by
      filter_upwards [S₀.finite_toSet.compl_mem_cofinite,
        (eventually_mem_refSubgroup_iff_eventually_mem I_inf H).mp g.2] with ν h₁ h₂
        using hf_unram ν h₁ (g ν) h₂
    exact (Filter.mem_cofinite.mp hcof).subset fun ν hν ↦ hν
  have hfin_ψ : (Function.mulSupport fun ν ↦ (ψ ν (g ν) : ℂ)).Finite := by
    have hcof : ∀ᶠ ν in cofinite, (ψ ν (g ν) : ℂ) = 1 := by
      filter_upwards [eventually_pontryaginDual_mem_annihilator I_inf H hOpen χ,
        (eventually_mem_refSubgroup_iff_eventually_mem I_inf H).mp g.2] with ν h₁ h₂
        using congrArg (fun z : Circle ↦ (z : ℂ)) (h₁ (g ν) h₂)
    exact (Filter.mem_cofinite.mp hcof).subset fun ν hν ↦ hν
  let F : Finset I := S₀ ∪ hfin_f.toFinset ∪ hfin_ψ.toFinset
  have hsub_f : (Function.mulSupport fun ν ↦ f ν (g ν)) ⊆ F :=
    fun ν hν ↦ Finset.mem_union_left _ (Finset.mem_union_right _ (hfin_f.mem_toFinset.mpr hν))
  have hsub_ψ : (Function.mulSupport fun ν ↦ (ψ ν (g ν) : ℂ)) ⊆ F :=
    fun ν hν ↦ Finset.mem_union_right _ (hfin_ψ.mem_toFinset.mpr hν)
  have hsub_prod :
      (Function.mulSupport fun ν ↦ f ν (g ν) * star (ψ ν (g ν) : ℂ)) ⊆ F := by
    intro ν hν
    by_contra hnot
    have hf1 : f ν (g ν) = 1 := by
      by_contra hne; exact hnot (hsub_f hne)
    have hψ1 : (ψ ν (g ν) : ℂ) = 1 := by
      by_contra hne; exact hnot (hsub_ψ hne)
    exact hν (by simp [hf1, hψ1])
  rw [restrictedTensorProd_apply, restrictedTensorProd_apply, hχ_eq,
    finprod_eq_prod_of_mulSupport_subset _ hsub_f,
    finprod_eq_prod_of_mulSupport_subset _ hsub_ψ,
    finprod_eq_prod_of_mulSupport_subset _ hsub_prod,
    star_prod, ← Finset.prod_mul_distrib]

/-- **Product factorization of the global Fourier transform of a pure tensor
(Proposition 1.3.2(iii))**: for $f(g) = \prod_\nu f_\nu(g_\nu)$ with
$f_\nu = \mathbf{1}_{H_\nu}$ outside a finite set $S_0 \supseteq I_\infty$ and
$\prod_\nu \int_{G_\nu} \|f_\nu\| < \infty$,
$$\hat{f}(\chi) = \prod_\nu \widehat{f_\nu}(\chi_\nu)$$
for every $\chi \in \widehat{G}$, where $\chi_\nu$ are the local coordinates of $\chi$ under
`pontryaginDualRestrictedEquiv`. -/
theorem l1FourierTransform_restrictedTensorProd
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
    (hprod_lt : (∏' ν, ENNReal.ofReal (∫ x, ‖f ν x‖ ∂μ ν)) < ⊤)
    (χ : PontryaginDual (RestrictedDirectProduct I_inf G H)) :
    l1FourierTransform (restrictedHaarMeasure I_inf H μ)
      (restrictedTensorProd I_inf H f) χ =
      ∏' ν, l1FourierTransform (μ ν) (f ν)
        (pontryaginDualRestrictedEquiv I_inf H hOpen hCompact χ ν) := by
  let ψ : ∀ ν, PontryaginDual (G ν) :=
    fun ν ↦ pontryaginDualRestrictedEquiv I_inf H hOpen hCompact χ ν
  let h : ∀ ν, G ν → ℂ := fun ν x ↦ f ν x * star (ψ ν x : ℂ)
  have hfin_ψ : {ν : I | ψ ν ∉ (H ν).pontryaginAnnihilator}.Finite :=
    Filter.mem_cofinite.mp (eventually_pontryaginDual_mem_annihilator I_inf H hOpen χ)
  let S₁ : Finset I := S₀ ∪ hfin_ψ.toFinset
  have hS₁ : I_inf ⊆ S₁ := hS₀.trans Finset.subset_union_left
  have hS₁_norm : ∀ ν ∉ S₁, μ ν (H ν) = 1 :=
    fun ν hν ↦ hS₀_norm ν fun hm ↦ hν (Finset.mem_union_left _ hm)
  have hh_cont : ∀ ν, Continuous (h ν) := fun ν ↦
    (hf_cont ν).mul (continuous_star.comp (continuous_subtype_val.comp (map_continuous (ψ ν))))
  have hh_int : ∀ ν, Integrable (h ν) (μ ν) := fun ν ↦
    PontryaginDual.integrable_mul_star_char (hf_int ν) (ψ ν)
  have hh_unram : ∀ ν ∉ S₁, ∀ g ∈ H ν, h ν g = 1 := fun ν hν g hg ↦ by
    have hnotS₀ : ν ∉ S₀ := fun hm ↦ hν (Finset.mem_union_left _ hm)
    have hmem_ann : ψ ν ∈ (H ν).pontryaginAnnihilator := by
      by_contra hnot
      exact hν (Finset.mem_union_right _ (hfin_ψ.mem_toFinset.mpr hnot))
    simp [h, hf_unram ν hnotS₀ g hg, hmem_ann g hg]
  have hh_norm : ∀ ν, ∫ x, ‖h ν x‖ ∂μ ν = ∫ x, ‖f ν x‖ ∂μ ν := fun ν ↦
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [h]; rw [norm_mul, norm_star, Circle.norm_coe, mul_one])
  have hh_prod_lt : (∏' ν, ENNReal.ofReal (∫ x, ‖h ν x‖ ∂μ ν)) < ⊤ := by
    simp_rw [hh_norm]; exact hprod_lt
  rw [l1FourierTransform_def]
  have hfun : (fun g : RestrictedDirectProduct I_inf G H ↦
      restrictedTensorProd I_inf H f g * star (χ g : ℂ)) =
      restrictedTensorProd I_inf H h :=
    funext fun g ↦ restrictedTensorProd_mul_star_char_eq I_inf H hOpen hS₀ hf_unram χ g
  rw [hfun, integral_restrictedTensorProd_of_prod_lt_top I_inf H hOpen hCompact μ hμ_norm
    hS₁ hS₁_norm hh_cont hh_int hh_unram hh_prod_lt]
  rfl

private lemma indicator_subgroup_continuous {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] (H₀ : Subgroup G₀) (hOpen : IsOpen (H₀ : Set G₀)) :
    Continuous ((H₀ : Set G₀).indicator (fun _ ↦ (1 : ℂ))) := by
  have hClosed : IsClosed (H₀ : Set G₀) := H₀.isClosed_of_isOpen hOpen
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ (H₀ : Set G₀)
  · exact (continuousAt_const (y := (1 : ℂ))).congr
      (Filter.eventually_of_mem (hOpen.mem_nhds hx) fun y hy ↦
        (Set.indicator_of_mem hy (fun _ ↦ (1 : ℂ))).symm)
  · exact (continuousAt_const (y := (0 : ℂ))).congr
      (Filter.eventually_of_mem (hClosed.isOpen_compl.mem_nhds hx) fun y hy ↦
        (Set.indicator_of_notMem hy (fun _ ↦ (1 : ℂ))).symm)

private lemma dual_norm_cofinite
    [∀ ν, MeasurableSpace (PontryaginDual (G ν))]
    [∀ ν, BorelSpace (PontryaginDual (G ν))]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)] [∀ ν, (μ ν).Regular]
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1) :
    ∀ᶠ ν in cofinite, dualHaarMeasure (μ ν) ((H ν).pontryaginAnnihilator) = 1 := by
  filter_upwards [I_inf.finite_toSet.compl_mem_cofinite, hμ_norm] with ν hν h1
  exact dualHaarMeasure_pontryaginAnnihilator_eq_one_of_eq_one (μ ν)
    (hOpen ν hν) (hCompact ν hν) h1

/-- The Haar scalar factor between the pushforward of
`dualHaarMeasure (restrictedHaarMeasure I_inf H μ)` along `pontryaginDualRestrictedEquiv` and
the restricted-product Haar measure built from `dualHaarMeasure (μ ν)` equals `1`
(`main.tex` lines 284–288). -/
theorem haarScalarFactor_dualHaarMeasure_eq_one
    [IsTopologicalGroup (RestrictedDirectProduct I_inf G H)]
    [LocallyCompactSpace (RestrictedDirectProduct I_inf G H)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    [∀ ν, MeasurableSpace (PontryaginDual (G ν))]
    [∀ ν, BorelSpace (PontryaginDual (G ν))]
    [MeasurableSpace (PontryaginDual (RestrictedDirectProduct I_inf G H))]
    [BorelSpace (PontryaginDual (RestrictedDirectProduct I_inf G H))]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)] (hReg : ∀ ν, (μ ν).Regular)
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    [(restrictedHaarMeasure I_inf H μ).IsHaarMeasure]
    [(restrictedHaarMeasure I_inf H μ).Regular]
    [IsTopologicalGroup (RestrictedDirectProduct I_inf
      (fun ν ↦ PontryaginDual (G ν)) (fun ν ↦ (H ν).pontryaginAnnihilator))]
    [MeasurableSpace (RestrictedDirectProduct I_inf
      (fun ν ↦ PontryaginDual (G ν)) (fun ν ↦ (H ν).pontryaginAnnihilator))]
    [BorelSpace (RestrictedDirectProduct I_inf
      (fun ν ↦ PontryaginDual (G ν)) (fun ν ↦ (H ν).pontryaginAnnihilator))]
    [(restrictedHaarMeasure I_inf
      (fun ν ↦ (H ν).pontryaginAnnihilator) (fun ν ↦ dualHaarMeasure (μ ν))).IsHaarMeasure] :
    Measure.haarScalarFactor
      ((dualHaarMeasure (restrictedHaarMeasure I_inf H μ)).map
        (pontryaginDualRestrictedEquiv I_inf H hOpen hCompact))
      (restrictedHaarMeasure I_inf
        (fun ν ↦ (H ν).pontryaginAnnihilator) (fun ν ↦ dualHaarMeasure (μ ν))) = 1 := by
  have _ := hReg
  let G_res := RestrictedDirectProduct I_inf G H
  let H_dual : ∀ ν, Subgroup (PontryaginDual (G ν)) := fun ν ↦ (H ν).pontryaginAnnihilator
  let G_dual := RestrictedDirectProduct I_inf (fun ν ↦ PontryaginDual (G ν)) H_dual
  let dg := restrictedHaarMeasure I_inf H μ
  obtain ⟨hOpen_dual, hCompact_dual⟩ := dual_isCompact_and_isOpen I_inf H hOpen hCompact
  have _ : LocallyCompactSpace G_dual :=
    locallyCompactSpace_restrictedDirectProduct I_inf H_dual hOpen_dual hCompact_dual
  have hμ_dual_norm : ∀ᶠ ν in cofinite, dualHaarMeasure (μ ν) (H_dual ν) = 1 :=
    dual_norm_cofinite I_inf H hOpen hCompact μ hμ_norm
  have _ : IsHaarMeasure (restrictedHaarMeasure I_inf H_dual (fun ν ↦ dualHaarMeasure (μ ν))) :=
    isHaarMeasure_restrictedHaarMeasure I_inf H_dual hOpen_dual hCompact_dual
      (fun ν ↦ dualHaarMeasure (μ ν)) hμ_dual_norm
  have _ : (restrictedHaarMeasure I_inf H_dual (fun ν ↦ dualHaarMeasure (μ ν))).Regular :=
    regular_restrictedHaarMeasure I_inf H_dual hOpen_dual hCompact_dual
      (fun ν ↦ dualHaarMeasure (μ ν)) hμ_dual_norm
  let eDual := pontryaginDualRestrictedEquiv I_inf H hOpen hCompact
  have _ : IsHaarMeasure ((dualHaarMeasure dg).map eDual) :=
    eDual.isHaarMeasure_map (dualHaarMeasure dg)
  have _ : ((dualHaarMeasure dg).map eDual).Regular :=
    Measure.Regular.map (μ := dualHaarMeasure dg) eDual.toHomeomorph
  let m₁ := (dualHaarMeasure dg).map eDual
  let m₂ := restrictedHaarMeasure I_inf H_dual (fun ν ↦ dualHaarMeasure (μ ν))
  have hsmul : m₁ = Measure.haarScalarFactor m₁ m₂ • m₂ :=
    Measure.isMulLeftInvariant_eq_smul_of_regular m₁ m₂
  let hfin_norm : {ν : I | μ ν (H ν) ≠ 1}.Finite := Filter.mem_cofinite.mp hμ_norm
  let S₀ : Finset I := I_inf ∪ hfin_norm.toFinset
  have hS₀ : I_inf ⊆ S₀ := Finset.subset_union_left
  have hS₀_norm : ∀ ν ∉ S₀, μ ν (H ν) = 1 := fun ν hν ↦ by
    by_contra hne; exact hν (Finset.mem_union_right _ (hfin_norm.mem_toFinset.mpr hne))
  have hS₀_dual_norm : ∀ ν ∉ S₀, dualHaarMeasure (μ ν) (H_dual ν) = 1 := fun ν hν ↦
    dualHaarMeasure_pontryaginAnnihilator_eq_one_of_eq_one (μ ν)
      (hOpen ν fun hm ↦ hν (hS₀ hm)) (hCompact ν fun hm ↦ hν (hS₀ hm)) (hS₀_norm ν hν)
  choose φ hφ_supp hφ_nn hφ_pos using fun ν : S₀ ↦ exists_continuous_nonneg_pos (1 : G ν.1)
  let φ_cc : ∀ ν : S₀, C_c(G ν.1, ℂ) := fun ν ↦
    ⟨⟨fun x ↦ ((φ ν x : ℝ) : ℂ), Complex.continuous_ofReal.comp (φ ν).continuous⟩,
      HasCompactSupport.of_support_subset_isCompact (hφ_supp ν) fun x hx ↦
        subset_tsupport _ fun h0 ↦ hx (by simp [h0])⟩
  let h_loc : ∀ ν, G ν → ℂ := fun ν x ↦
    if hν : ν ∈ S₀ then φ_cc ⟨ν, hν⟩ x
    else (H ν : Set (G ν)).indicator (fun _ ↦ (1 : ℂ)) x
  have hh_cont : ∀ ν, Continuous (h_loc ν) := fun ν ↦ by
    dsimp only [h_loc]
    split_ifs with hν
    · exact (φ_cc ⟨ν, hν⟩).continuous
    · exact indicator_subgroup_continuous (H ν) (hOpen ν fun hm ↦ hν (hS₀ hm))
  have hh_int : ∀ ν, Integrable (h_loc ν) (μ ν) := fun ν ↦ by
    by_cases hν : ν ∈ S₀
    · have heq : h_loc ν = φ_cc ⟨ν, hν⟩ := funext fun x ↦ by simp [h_loc, hν]
      rw [heq]; exact (φ_cc ⟨ν, hν⟩).continuous.integrable_of_hasCompactSupport
        (φ_cc ⟨ν, hν⟩).hasCompactSupport
    · have hc := hCompact ν fun hm ↦ hν (hS₀ hm)
      have heq : h_loc ν = (H ν : Set (G ν)).indicator (fun _ ↦ (1 : ℂ)) :=
        funext fun x ↦ by simp [h_loc, hν]
      rw [heq]
      exact (integrableOn_const hc.measure_lt_top.ne).integrable_indicator
        hc.isClosed.measurableSet
  have hh_unram : ∀ ν ∉ S₀, ∀ g ∈ H ν, h_loc ν g = 1 := fun ν hν g hg ↦ by
    simp [h_loc, hν, Set.indicator_of_mem hg]
  have hh_prod_lt : (∏' ν, ENNReal.ofReal (∫ x, ‖h_loc ν x‖ ∂μ ν)) < ⊤ := by
    have hprod_one : (∏' ν, ENNReal.ofReal (∫ x, ‖h_loc ν x‖ ∂μ ν)) =
        ∏ ν ∈ S₀, ENNReal.ofReal (∫ x, ‖h_loc ν x‖ ∂μ ν) := by
      refine tprod_eq_prod fun ν hnotS₀ ↦ ?_
      have hc := (hCompact ν fun hm ↦ hnotS₀ (hS₀ hm)).isClosed.measurableSet
      have heq : (fun x ↦ ‖h_loc ν x‖) = (H ν : Set (G ν)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ H ν <;> simp [h_loc, hnotS₀, hx]
      rw [heq, integral_indicator hc, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        hS₀_norm ν hnotS₀, ENNReal.toReal_one, ENNReal.ofReal_one]
    rw [hprod_one]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  let h_glob : G_res → ℂ := restrictedTensorProd I_inf H h_loc
  have h_glob_cont : Continuous h_glob :=
    continuous_restrictedTensorProd I_inf H hOpen hh_cont hh_unram
  have h_glob_supp : HasCompactSupport h_glob := by
    let _ : ∀ ν : {ν // ν ∉ S₀}, CompactSpace (H ν) := fun ν ↦
      isCompact_iff_compactSpace.mp (hCompact ν.1 fun hm ↦ ν.2 (hS₀ hm))
    let K_stage : Set ((∀ ν : S₀, G ν) × (∀ ν : {ν // ν ∉ S₀}, H ν)) :=
      (Set.univ.pi fun ν : S₀ ↦ tsupport (φ ν : G ν.1 → ℝ)) ×ˢ Set.univ
    have hK_stage : IsCompact K_stage :=
      (isCompact_univ_pi fun ν ↦ hφ_supp ν).prod isCompact_univ
    let K : Set G_res := Subtype.val '' ((stageSubgroupEquiv I_inf H S₀ hS₀).symm '' K_stage)
    have hK : IsCompact K :=
      (hK_stage.image (stageSubgroupEquiv I_inf H S₀ hS₀).symm.continuous).image
        continuous_subtype_val
    refine HasCompactSupport.of_support_subset_isCompact hK fun g hg ↦ ?_
    by_contra hnotK
    apply hg
    by_cases hgS : g ∈ stageSubgroup I_inf H S₀
    · let p := stageSubgroupEquiv I_inf H S₀ hS₀ ⟨g, hgS⟩
      have hp_not : p ∉ K_stage := fun hpK ↦ hnotK ⟨⟨g, hgS⟩, ⟨p, hpK, by simp [p]⟩, rfl⟩
      have hp1_not : p.1 ∉ Set.univ.pi fun ν : S₀ ↦ tsupport (φ ν : G ν.1 → ℝ) := fun hmem ↦
        hp_not ⟨hmem, Set.mem_univ _⟩
      simp only [Set.mem_univ_pi, not_forall] at hp1_not
      obtain ⟨ν, hν_not⟩ := hp1_not
      have hcoord : p.1 ν = g ν := stageSubgroupEquiv_apply_fst I_inf H S₀ hS₀ ⟨g, hgS⟩ ν
      have hφ0 : φ ν (g ν) = 0 := image_eq_zero_of_notMem_tsupport (hcoord ▸ hν_not)
      dsimp only [h_glob]
      rw [restrictedTensorProd_eq_prod_of_mem_stageSubgroup I_inf H hS₀ hh_unram hgS]
      exact Finset.prod_eq_zero ν.2 (by simp [h_loc, φ_cc, ν.2, hφ0])
    · have hgS' := hgS
      rw [mem_stageSubgroup_iff_of_subset I_inf H hS₀] at hgS'
      push Not at hgS'
      obtain ⟨ν, hνS₀, hνH⟩ := hgS'
      have hfin : (Function.mulSupport fun ι ↦ h_loc ι (g ι)).Finite := by
        have hcof : ∀ᶠ ι in cofinite, h_loc ι (g ι) = 1 := by
          filter_upwards [S₀.finite_toSet.compl_mem_cofinite,
            (eventually_mem_refSubgroup_iff_eventually_mem I_inf H).mp g.2] with ι h₁ h₂
            using hh_unram ι h₁ (g ι) h₂
        exact (Filter.mem_cofinite.mp hcof).subset fun ι hι ↦ hι
      dsimp only [h_glob]
      rw [restrictedTensorProd_apply,
        finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset ∪ {ν})
          fun ι hι ↦ Finset.mem_union_left _ (hfin.mem_toFinset.mpr hι)]
      exact Finset.prod_eq_zero (Finset.mem_union_right _ (Finset.mem_singleton_self ν))
        (by simp [h_loc, hνS₀, Set.indicator_of_notMem hνH])
  let h_cc : C_c(G_res, ℂ) := ⟨⟨h_glob, h_glob_cont⟩, h_glob_supp⟩
  let I_rhs : ℝ := ∫ g : G_res, ‖h_cc g‖ ^ 2 ∂dg
  have hI_pos : 0 < I_rhs := by
    have hnorm_cont : Continuous (fun g : G_res ↦ ‖h_cc g‖ ^ 2) := h_cc.continuous.norm.pow 2
    have hnorm_supp : HasCompactSupport (fun g : G_res ↦ ‖h_cc g‖ ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact h_glob_supp fun g hg ↦
        subset_tsupport _ fun h0 ↦ hg (by simp [h_cc, h0])
    have h1_ne : ‖h_cc 1‖ ^ 2 ≠ 0 := by
      have h_one : h_cc 1 = ∏ ν : S₀, ((φ ν 1 : ℝ) : ℂ) := by
        change restrictedTensorProd I_inf H h_loc 1 = _
        rw [restrictedTensorProd_eq_prod_of_mem_stageSubgroup I_inf H hS₀ hh_unram
            (stageSubgroup I_inf H S₀).one_mem,
          ← Finset.prod_coe_sort]
        exact Finset.prod_congr rfl fun ν _ ↦ by simp [h_loc, φ_cc, ν.2]
      have hprod_ne : h_cc 1 ≠ 0 := by
        rw [h_one]
        exact Finset.prod_ne_zero_iff.mpr fun ν _ ↦
          Complex.ofReal_ne_zero.mpr (hφ_pos ν)
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hprod_ne)
    exact hnorm_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hnorm_supp
      (fun g ↦ sq_nonneg _) (x := 1) h1_ne
  let sq_loc : ∀ ν, G ν → ℂ := fun ν x ↦ ((‖h_loc ν x‖ ^ 2 : ℝ) : ℂ)
  have hsq_cont : ∀ ν, Continuous (sq_loc ν) := fun ν ↦
    Complex.continuous_ofReal.comp ((hh_cont ν).norm.pow 2)
  have hsq_int : ∀ ν, Integrable (sq_loc ν) (μ ν) := fun ν ↦ by
    by_cases hν : ν ∈ S₀
    · have heq : sq_loc ν = fun x ↦ ((‖(φ_cc ⟨ν, hν⟩ : G ν → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
        ext x; simp [sq_loc, h_loc, hν]
      rw [heq]
      have hsupp : HasCompactSupport (fun x ↦ ((‖(φ_cc ⟨ν, hν⟩ : G ν → ℂ) x‖ ^ 2 : ℝ) : ℂ)) :=
        HasCompactSupport.of_support_subset_isCompact (φ_cc ⟨ν, hν⟩).hasCompactSupport fun x hx ↦
          subset_tsupport _ fun h0 ↦ hx (by simp [h0])
      exact (Complex.continuous_ofReal.comp
        ((φ_cc ⟨ν, hν⟩).continuous.norm.pow 2)).integrable_of_hasCompactSupport hsupp
    · have hc := hCompact ν fun hm ↦ hν (hS₀ hm)
      have heq : sq_loc ν = (H ν : Set (G ν)).indicator (fun _ ↦ (1 : ℂ)) := by
        ext x; by_cases hx : x ∈ H ν <;> simp [sq_loc, h_loc, hν, hx]
      rw [heq]
      exact (integrableOn_const hc.measure_lt_top.ne).integrable_indicator
        hc.isClosed.measurableSet
  have hsq_unram : ∀ ν ∉ S₀, ∀ g ∈ H ν, sq_loc ν g = 1 := fun ν hν g hg ↦ by
    simp [sq_loc, hh_unram ν hν g hg]
  have hsq_prod_lt : (∏' ν, ENNReal.ofReal (∫ x, ‖sq_loc ν x‖ ∂μ ν)) < ⊤ := by
    have hprod_one : (∏' ν, ENNReal.ofReal (∫ x, ‖sq_loc ν x‖ ∂μ ν)) =
        ∏ ν ∈ S₀, ENNReal.ofReal (∫ x, ‖sq_loc ν x‖ ∂μ ν) := by
      refine tprod_eq_prod fun ν hnotS₀ ↦ ?_
      have hc := (hCompact ν fun hm ↦ hnotS₀ (hS₀ hm)).isClosed.measurableSet
      have heq : (fun x ↦ ‖sq_loc ν x‖) = (H ν : Set (G ν)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ H ν <;> simp [sq_loc, h_loc, hnotS₀, hx]
      rw [heq, integral_indicator hc, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        hS₀_norm ν hnotS₀, ENNReal.toReal_one, ENNReal.ofReal_one]
    rw [hprod_one]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  have hsq_glob : (fun g : G_res ↦ ((‖h_cc g‖ ^ 2 : ℝ) : ℂ)) =
      restrictedTensorProd I_inf H sq_loc := by
    ext g
    have hfin : {ν : I | g ν ∉ refSubgroup I_inf H ν}.Finite := Filter.mem_cofinite.mp g.2
    let F := S₀ ∪ hfin.toFinset
    have hF_inf : I_inf ⊆ F := hS₀.trans Finset.subset_union_left
    have hgF : g ∈ stageSubgroup I_inf H F := fun ν hν ↦ by
      by_contra hx; exact hν (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hx))
    have h_eq : h_cc g = ∏ ν ∈ F, h_loc ν (g ν) := by
      change restrictedTensorProd I_inf H h_loc g = _
      exact restrictedTensorProd_eq_prod_of_mem_stageSubgroup I_inf H hF_inf
        (fun ν hν ↦ hh_unram ν fun hm ↦ hν (Finset.mem_union_left _ hm)) hgF
    have hsq_eq : restrictedTensorProd I_inf H sq_loc g = ∏ ν ∈ F, sq_loc ν (g ν) :=
      restrictedTensorProd_eq_prod_of_mem_stageSubgroup I_inf H hF_inf
        (fun ν hν ↦ hsq_unram ν fun hm ↦ hν (Finset.mem_union_left _ hm)) hgF
    rw [h_eq, hsq_eq, norm_prod, ← Finset.prod_pow, Complex.ofReal_prod]
  have hI_rhs_eq : ((I_rhs : ℝ) : ℂ) =
      ∏ ν ∈ S₀, ((∫ x, ‖h_loc ν x‖ ^ 2 ∂(μ ν) : ℝ) : ℂ) := by
    have hcast : ((I_rhs : ℝ) : ℂ) = ∫ g : G_res, ((‖h_cc g‖ ^ 2 : ℝ) : ℂ) ∂dg := by
      dsimp only [I_rhs]; exact integral_complex_ofReal.symm
    rw [hcast, hsq_glob, integral_restrictedTensorProd_of_prod_lt_top I_inf H hOpen hCompact μ
      hμ_norm hS₀ hS₀_norm hsq_cont hsq_int hsq_unram hsq_prod_lt]
    rw [tprod_eq_prod fun ν hnotS₀ ↦ ?_]
    · refine Finset.prod_congr rfl fun ν _ ↦ ?_
      exact integral_complex_ofReal
    · have hc := (hCompact ν fun hm ↦ hnotS₀ (hS₀ hm)).isClosed.measurableSet
      have heq : sq_loc ν = (H ν : Set (G ν)).indicator (fun _ ↦ (1 : ℂ)) := by
        ext x; by_cases hx : x ∈ H ν <;> simp [sq_loc, h_loc, hnotS₀, hx]
      rw [heq, integral_indicator hc, setIntegral_const, Complex.real_smul, mul_one, Measure.real,
        hS₀_norm ν hnotS₀, ENNReal.toReal_one, Complex.ofReal_one]
  let sqhat_loc : ∀ ν, PontryaginDual (G ν) → ℂ := fun ν η ↦
    ((‖l1FourierTransform (μ ν) (h_loc ν) η‖ ^ 2 : ℝ) : ℂ)
  have hsqhat_out : ∀ ν ∉ S₀,
      sqhat_loc ν = (H_dual ν : Set (PontryaginDual (G ν))).indicator (fun _ ↦ (1 : ℂ)) := by
    intro ν hν
    have hnotI : ν ∉ I_inf := fun hm ↦ hν (hS₀ hm)
    ext η
    have hl : l1FourierTransform (μ ν) (h_loc ν) η =
        if η ∈ (H ν).pontryaginAnnihilator then (1 : ℂ) else 0 := by
      have hloc_eq : h_loc ν = (H ν : Set (G ν)).indicator (fun _ ↦ (1 : ℂ)) :=
        funext fun x ↦ by simp [h_loc, hν]
      rw [hloc_eq, l1FourierTransform_indicator_subgroup (μ ν) (hOpen ν hnotI)
        (hCompact ν hnotI) η]
      simp [Measure.real, hS₀_norm ν hν]
    by_cases hη : η ∈ H_dual ν
    · have hη' : η ∈ (H ν).pontryaginAnnihilator := hη
      dsimp only [sqhat_loc]
      simp only [hl, hη', ↓reduceIte, Set.indicator_of_mem hη]
      norm_num
    · have hη' : η ∉ (H ν).pontryaginAnnihilator := hη
      dsimp only [sqhat_loc]
      simp only [hl, hη', ↓reduceIte, Set.indicator_of_notMem hη]
      norm_num
  have hsqhat_cont : ∀ ν, Continuous (sqhat_loc ν) := fun ν ↦ by
    by_cases hν : ν ∈ S₀
    · have heq : sqhat_loc ν = fun η ↦
          ((‖l1FourierTransform (μ ν) (φ_cc ⟨ν, hν⟩) η‖ ^ 2 : ℝ) : ℂ) := by
        ext η; simp [sqhat_loc, h_loc, hν]
      rw [heq]
      exact Complex.continuous_ofReal.comp
        (PontryaginDual.continuous_norm_sq_l1FourierTransform (μ ν) (φ_cc ⟨ν, hν⟩))
    · rw [hsqhat_out ν hν]
      exact indicator_subgroup_continuous (H_dual ν)
        (hOpen_dual ν fun hm ↦ hν (hS₀ hm))
  have hsqhat_int : ∀ ν, Integrable (sqhat_loc ν) (dualHaarMeasure (μ ν)) := fun ν ↦ by
    by_cases hν : ν ∈ S₀
    · have heq : sqhat_loc ν = fun η ↦
          ((‖l1FourierTransform (μ ν) (φ_cc ⟨ν, hν⟩) η‖ ^ 2 : ℝ) : ℂ) := by
        ext η; simp [sqhat_loc, h_loc, hν]
      rw [heq]
      exact (PontryaginDual.integrable_norm_sq_l1FourierTransform (μ ν) (φ_cc ⟨ν, hν⟩)).ofReal
    · have hnotI : ν ∉ I_inf := fun hm ↦ hν (hS₀ hm)
      rw [hsqhat_out ν hν]
      exact (integrableOn_const (hCompact_dual ν hnotI).measure_lt_top.ne).integrable_indicator
        (hCompact_dual ν hnotI).isClosed.measurableSet
  have hsqhat_unram : ∀ ν ∉ S₀, ∀ η ∈ H_dual ν, sqhat_loc ν η = 1 := fun ν hν η hη ↦ by
    rw [hsqhat_out ν hν, Set.indicator_of_mem hη]
  have hsqhat_prod_lt :
      (∏' ν, ENNReal.ofReal (∫ η, ‖sqhat_loc ν η‖ ∂dualHaarMeasure (μ ν))) < ⊤ := by
    have hprod_one :
        (∏' ν, ENNReal.ofReal (∫ η, ‖sqhat_loc ν η‖ ∂dualHaarMeasure (μ ν))) =
          ∏ ν ∈ S₀, ENNReal.ofReal (∫ η, ‖sqhat_loc ν η‖ ∂dualHaarMeasure (μ ν)) := by
      refine tprod_eq_prod fun ν hnotS₀ ↦ ?_
      have hnotI : ν ∉ I_inf := fun hm ↦ hnotS₀ (hS₀ hm)
      have heq : (fun η ↦ ‖sqhat_loc ν η‖) =
          (H_dual ν : Set (PontryaginDual (G ν))).indicator (fun _ ↦ (1 : ℝ)) := by
        ext η
        rw [hsqhat_out ν hnotS₀]
        by_cases hη : η ∈ H_dual ν <;> simp [hη]
      rw [heq, integral_indicator (hCompact_dual ν hnotI).isClosed.measurableSet,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real, hS₀_dual_norm ν hnotS₀,
        ENNReal.toReal_one, ENNReal.ofReal_one]
    rw [hprod_one]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  have hsqhat_glob :
      (fun ψ : G_dual ↦ ((‖l1FourierTransform dg h_cc (eDual.symm ψ)‖ ^ 2 : ℝ) : ℂ)) =
        restrictedTensorProd I_inf H_dual sqhat_loc := by
    ext ψ
    have hft := l1FourierTransform_restrictedTensorProd I_inf H hOpen hCompact μ hμ_norm
      hS₀ hS₀_norm hh_cont hh_int hh_unram hh_prod_lt (eDual.symm ψ)
    have hft' : l1FourierTransform dg h_cc (eDual.symm ψ) =
        ∏' ν, l1FourierTransform (μ ν) (h_loc ν) (ψ ν) := by
      simpa [dg, h_cc, h_glob, eDual] using hft
    have hfin_ψ : {ν : I | ψ ν ∉ refSubgroup I_inf H_dual ν}.Finite := Filter.mem_cofinite.mp ψ.2
    let F := S₀ ∪ hfin_ψ.toFinset
    have hF_inf : I_inf ⊆ F := hS₀.trans Finset.subset_union_left
    have hψF : ψ ∈ stageSubgroup I_inf H_dual F := fun ν hν ↦ by
      by_contra hx; exact hν (Finset.mem_union_right _ (hfin_ψ.mem_toFinset.mpr hx))
    have hft_fin : l1FourierTransform dg h_cc (eDual.symm ψ) =
        ∏ ν ∈ F, l1FourierTransform (μ ν) (h_loc ν) (ψ ν) := by
      rw [hft']
      refine tprod_eq_prod fun ν hnotF ↦ ?_
      have hnotS₀ : ν ∉ S₀ := fun hm ↦ hnotF (Finset.mem_union_left _ hm)
      have hnotI : ν ∉ I_inf := fun hm ↦ hnotS₀ (hS₀ hm)
      have hmem : ψ ν ∈ H_dual ν := (mem_stageSubgroup_iff_of_subset I_inf H_dual hF_inf).mp hψF ν
        hnotF
      have hloc_eq : h_loc ν = (H ν : Set (G ν)).indicator (fun _ ↦ (1 : ℂ)) :=
        funext fun x ↦ by simp [h_loc, hnotS₀]
      rw [hloc_eq, l1FourierTransform_indicator_subgroup (μ ν) (hOpen ν hnotI)
        (hCompact ν hnotI) (ψ ν)]
      have hmem' : ψ ν ∈ (H ν).pontryaginAnnihilator := hmem
      simp [hmem', Measure.real, hS₀_norm ν hnotS₀]
    have hsq_fin : restrictedTensorProd I_inf H_dual sqhat_loc ψ = ∏ ν ∈ F, sqhat_loc ν (ψ ν) :=
      restrictedTensorProd_eq_prod_of_mem_stageSubgroup I_inf H_dual hF_inf
        (fun ν hν ↦ hsqhat_unram ν fun hm ↦ hν (Finset.mem_union_left _ hm)) hψF
    rw [hft_fin, hsq_fin, norm_prod, ← Finset.prod_pow, Complex.ofReal_prod]
  have hplanch := PontryaginDual.integral_norm_sq_l1FourierTransform_eq dg h_cc
  have he_emb : MeasurableEmbedding eDual.toHomeomorph := eDual.toHomeomorph.measurableEmbedding
  have hmap_int : ∫ χ : PontryaginDual G_res, ‖l1FourierTransform dg h_cc χ‖ ^ 2
        ∂(dualHaarMeasure dg) =
      ∫ ψ : G_dual, ‖l1FourierTransform dg h_cc (eDual.symm ψ)‖ ^ 2 ∂m₁ := by
    change _ = ∫ ψ : G_dual, ‖l1FourierTransform dg h_cc (eDual.symm ψ)‖ ^ 2
      ∂((dualHaarMeasure dg).map eDual.toHomeomorph)
    rw [he_emb.integral_map]
    refine integral_congr_ae (.of_forall fun χ ↦ ?_)
    dsimp only
    have hχ : eDual.symm (eDual.toHomeomorph χ) = χ := eDual.symm_apply_apply χ
    rw [hχ]
  have hm₂_int_eq : ((∫ ψ : G_dual, ‖l1FourierTransform dg h_cc (eDual.symm ψ)‖ ^ 2 ∂m₂ : ℝ) : ℂ) =
      ((I_rhs : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, hsqhat_glob,
      integral_restrictedTensorProd_of_prod_lt_top I_inf H_dual hOpen_dual hCompact_dual
        (fun ν ↦ dualHaarMeasure (μ ν)) hμ_dual_norm hS₀ hS₀_dual_norm
        hsqhat_cont hsqhat_int hsqhat_unram hsqhat_prod_lt]
    rw [tprod_eq_prod fun ν hnotS₀ ↦ ?_, hI_rhs_eq]
    · refine Finset.prod_congr rfl fun ν hν ↦ ?_
      have heq : sqhat_loc ν = fun η ↦
          ((‖l1FourierTransform (μ ν) (φ_cc ⟨ν, hν⟩) η‖ ^ 2 : ℝ) : ℂ) := by
        ext η; simp [sqhat_loc, h_loc, hν]
      have hloc_eq : h_loc ν = φ_cc ⟨ν, hν⟩ := funext fun x ↦ by simp [h_loc, hν]
      rw [heq, integral_complex_ofReal, hloc_eq]
      exact congrArg ((↑) : ℝ → ℂ)
        (PontryaginDual.integral_norm_sq_l1FourierTransform_eq (μ ν) (φ_cc ⟨ν, hν⟩))
    · have hnotI : ν ∉ I_inf := fun hm ↦ hnotS₀ (hS₀ hm)
      rw [hsqhat_out ν hnotS₀, integral_indicator (hCompact_dual ν hnotI).isClosed.measurableSet,
        setIntegral_const, Complex.real_smul, mul_one, Measure.real, hS₀_dual_norm ν hnotS₀,
        ENNReal.toReal_one, Complex.ofReal_one]
  have hm₂_int_real :
      ∫ ψ : G_dual, ‖l1FourierTransform dg h_cc (eDual.symm ψ)‖ ^ 2 ∂m₂ = I_rhs :=
    Complex.ofReal_injective hm₂_int_eq
  have hscale : (Measure.haarScalarFactor m₁ m₂ : ℝ) * I_rhs = I_rhs := by
    calc (Measure.haarScalarFactor m₁ m₂ : ℝ) * I_rhs
        = Measure.haarScalarFactor m₁ m₂ •
            ∫ ψ : G_dual, ‖l1FourierTransform dg h_cc (eDual.symm ψ)‖ ^ 2 ∂m₂ := by
          rw [hm₂_int_real]; rfl
      _ = ∫ ψ : G_dual, ‖l1FourierTransform dg h_cc (eDual.symm ψ)‖ ^ 2 ∂m₁ := by
          rw [← integral_smul_nnreal_measure, ← hsmul]
      _ = ∫ χ : PontryaginDual G_res, ‖l1FourierTransform dg h_cc χ‖ ^ 2 ∂(dualHaarMeasure dg) :=
          hmap_int.symm
      _ = I_rhs := hplanch
  exact NNReal.coe_inj.mp (mul_right_cancel₀ hI_pos.ne' (by simpa using hscale))

/-- Pushforward of `dualHaarMeasure (restrictedHaarMeasure I_inf H μ)` along
`pontryaginDualRestrictedEquiv` equals the restricted-product Haar measure built from the local
dual Haar measures `dualHaarMeasure (μ ν)` (`main.tex` lines 284–288). -/
theorem map_dualHaarMeasure_pontryaginDualRestrictedEquiv
    [IsTopologicalGroup (RestrictedDirectProduct I_inf G H)]
    [LocallyCompactSpace (RestrictedDirectProduct I_inf G H)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    [∀ ν, MeasurableSpace (PontryaginDual (G ν))]
    [∀ ν, BorelSpace (PontryaginDual (G ν))]
    [MeasurableSpace (PontryaginDual (RestrictedDirectProduct I_inf G H))]
    [BorelSpace (PontryaginDual (RestrictedDirectProduct I_inf G H))]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)] (hReg : ∀ ν, (μ ν).Regular)
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    [(restrictedHaarMeasure I_inf H μ).IsHaarMeasure]
    [(restrictedHaarMeasure I_inf H μ).Regular]
    [IsTopologicalGroup (RestrictedDirectProduct I_inf
      (fun ν ↦ PontryaginDual (G ν)) (fun ν ↦ (H ν).pontryaginAnnihilator))]
    [MeasurableSpace (RestrictedDirectProduct I_inf
      (fun ν ↦ PontryaginDual (G ν)) (fun ν ↦ (H ν).pontryaginAnnihilator))]
    [BorelSpace (RestrictedDirectProduct I_inf
      (fun ν ↦ PontryaginDual (G ν)) (fun ν ↦ (H ν).pontryaginAnnihilator))] :
    (dualHaarMeasure (restrictedHaarMeasure I_inf H μ)).map
      (pontryaginDualRestrictedEquiv I_inf H hOpen hCompact) =
      restrictedHaarMeasure I_inf
        (fun ν ↦ (H ν).pontryaginAnnihilator) (fun ν ↦ dualHaarMeasure (μ ν)) := by
  have _ := hReg
  let H_dual : ∀ ν, Subgroup (PontryaginDual (G ν)) := fun ν ↦ (H ν).pontryaginAnnihilator
  let G_dual := RestrictedDirectProduct I_inf (fun ν ↦ PontryaginDual (G ν)) H_dual
  obtain ⟨hOpen_dual, hCompact_dual⟩ := dual_isCompact_and_isOpen I_inf H hOpen hCompact
  have _ : LocallyCompactSpace G_dual :=
    locallyCompactSpace_restrictedDirectProduct I_inf H_dual hOpen_dual hCompact_dual
  have hμ_dual_norm : ∀ᶠ ν in cofinite, dualHaarMeasure (μ ν) (H_dual ν) = 1 :=
    dual_norm_cofinite I_inf H hOpen hCompact μ hμ_norm
  have _ : IsHaarMeasure (restrictedHaarMeasure I_inf H_dual (fun ν ↦ dualHaarMeasure (μ ν))) :=
    isHaarMeasure_restrictedHaarMeasure I_inf H_dual hOpen_dual hCompact_dual
      (fun ν ↦ dualHaarMeasure (μ ν)) hμ_dual_norm
  have _ : (restrictedHaarMeasure I_inf H_dual (fun ν ↦ dualHaarMeasure (μ ν))).Regular :=
    regular_restrictedHaarMeasure I_inf H_dual hOpen_dual hCompact_dual
      (fun ν ↦ dualHaarMeasure (μ ν)) hμ_dual_norm
  let eDual := pontryaginDualRestrictedEquiv I_inf H hOpen hCompact
  have _ : IsHaarMeasure ((dualHaarMeasure (restrictedHaarMeasure I_inf H μ)).map eDual) :=
    eDual.isHaarMeasure_map (dualHaarMeasure (restrictedHaarMeasure I_inf H μ))
  have _ : ((dualHaarMeasure (restrictedHaarMeasure I_inf H μ)).map eDual).Regular :=
    Measure.Regular.map (μ := dualHaarMeasure (restrictedHaarMeasure I_inf H μ)) eDual.toHomeomorph
  have hsmul := Measure.isMulLeftInvariant_eq_smul_of_regular
    ((dualHaarMeasure (restrictedHaarMeasure I_inf H μ)).map eDual)
    (restrictedHaarMeasure I_inf H_dual (fun ν ↦ dualHaarMeasure (μ ν)))
  rw [hsmul, haarScalarFactor_dualHaarMeasure_eq_one I_inf H hOpen hCompact μ hReg hμ_norm,
    one_smul]

/-- Pushforward of `dualHaarMeasure (restrictedHaarMeasure I_inf H μ)` along
`pontryaginDualRestrictedEquiv` is a nonzero finite scalar multiple of the restricted-product
Haar measure built from the local dual Haar measures `dualHaarMeasure (μ ν)` (in fact, by
`map_dualHaarMeasure_pontryaginDualRestrictedEquiv`, the scalar factor is `1`). -/
theorem exists_haarScalarFactor_dualHaarMeasure
    [IsTopologicalGroup (RestrictedDirectProduct I_inf G H)]
    [LocallyCompactSpace (RestrictedDirectProduct I_inf G H)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    [∀ ν, MeasurableSpace (PontryaginDual (G ν))]
    [∀ ν, BorelSpace (PontryaginDual (G ν))]
    [MeasurableSpace (PontryaginDual (RestrictedDirectProduct I_inf G H))]
    [BorelSpace (PontryaginDual (RestrictedDirectProduct I_inf G H))]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)] (hReg : ∀ ν, (μ ν).Regular)
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    [(restrictedHaarMeasure I_inf H μ).IsHaarMeasure]
    [(restrictedHaarMeasure I_inf H μ).Regular]
    [IsTopologicalGroup (RestrictedDirectProduct I_inf
      (fun ν ↦ PontryaginDual (G ν)) (fun ν ↦ (H ν).pontryaginAnnihilator))]
    [MeasurableSpace (RestrictedDirectProduct I_inf
      (fun ν ↦ PontryaginDual (G ν)) (fun ν ↦ (H ν).pontryaginAnnihilator))]
    [BorelSpace (RestrictedDirectProduct I_inf
      (fun ν ↦ PontryaginDual (G ν)) (fun ν ↦ (H ν).pontryaginAnnihilator))] :
    ∃ c : ℝ≥0, c ≠ 0 ∧
      (dualHaarMeasure (restrictedHaarMeasure I_inf H μ)).map
        (pontryaginDualRestrictedEquiv I_inf H hOpen hCompact) =
        c • restrictedHaarMeasure I_inf
          (fun ν ↦ (H ν).pontryaginAnnihilator) (fun ν ↦ dualHaarMeasure (μ ν)) := by
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_smul]
  exact map_dualHaarMeasure_pontryaginDualRestrictedEquiv
    I_inf H hOpen hCompact μ hReg hμ_norm

/-- **Integrability of the global Fourier transform of a pure tensor (Proposition 1.3.2(iii))**:
when $f_\nu = \mathbf{1}_{H_\nu}$ outside a finite set $S_0 \supseteq I_\infty$ and each
$\widehat{f_\nu}$ is integrable for $\nu \in S_0$, $\hat{f}$ is integrable on $\widehat{G}$ with
respect to `dualHaarMeasure (restrictedHaarMeasure I_inf H μ)`. -/
theorem integrable_l1FourierTransform_restrictedTensorProd
    [IsTopologicalGroup (RestrictedDirectProduct I_inf G H)]
    [LocallyCompactSpace (RestrictedDirectProduct I_inf G H)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    [∀ ν, MeasurableSpace (PontryaginDual (G ν))]
    [∀ ν, BorelSpace (PontryaginDual (G ν))]
    [MeasurableSpace (PontryaginDual (RestrictedDirectProduct I_inf G H))]
    [BorelSpace (PontryaginDual (RestrictedDirectProduct I_inf G H))]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)] (hReg : ∀ ν, (μ ν).Regular)
    (hμ_norm : ∀ᶠ ν in cofinite, μ ν (H ν) = 1)
    [(restrictedHaarMeasure I_inf H μ).IsHaarMeasure]
    [(restrictedHaarMeasure I_inf H μ).Regular]
    {S₀ : Finset I} (hS₀ : I_inf ⊆ S₀) (hS₀_norm : ∀ ν ∉ S₀, μ ν (H ν) = 1)
    {f : ∀ ν, G ν → ℂ} (hf_cont : ∀ ν, Continuous (f ν))
    (hf_int : ∀ ν, Integrable (f ν) (μ ν))
    (hf_ind : ∀ ν ∉ S₀, f ν = (H ν : Set (G ν)).indicator (fun _ ↦ (1 : ℂ)))
    (hf_hat_int : ∀ ν ∈ S₀,
      Integrable (l1FourierTransform (μ ν) (f ν)) (dualHaarMeasure (μ ν))) :
    Integrable
      (l1FourierTransform (restrictedHaarMeasure I_inf H μ)
        (restrictedTensorProd I_inf H f))
      (dualHaarMeasure (restrictedHaarMeasure I_inf H μ)) := by
  have _ := hReg
  let H_dual : ∀ ν, Subgroup (PontryaginDual (G ν)) := fun ν ↦ (H ν).pontryaginAnnihilator
  let G_dual := RestrictedDirectProduct I_inf (fun ν ↦ PontryaginDual (G ν)) H_dual
  let _ : MeasurableSpace G_dual := borel G_dual
  have _ : BorelSpace G_dual := ⟨rfl⟩
  obtain ⟨hOpen_dual, hCompact_dual⟩ := dual_isCompact_and_isOpen I_inf H hOpen hCompact
  have _ : IsTopologicalGroup G_dual :=
    isTopologicalGroup_restrictedDirectProduct I_inf H_dual hOpen_dual
  have _ : LocallyCompactSpace G_dual :=
    locallyCompactSpace_restrictedDirectProduct I_inf H_dual hOpen_dual hCompact_dual
  have hμ_dual_norm : ∀ᶠ ν in cofinite, dualHaarMeasure (μ ν) (H_dual ν) = 1 :=
    dual_norm_cofinite I_inf H hOpen hCompact μ hμ_norm
  have hS₀_dual_norm : ∀ ν ∉ S₀, dualHaarMeasure (μ ν) (H_dual ν) = 1 := fun ν hν ↦
    dualHaarMeasure_pontryaginAnnihilator_eq_one_of_eq_one (μ ν)
      (hOpen ν fun hm ↦ hν (hS₀ hm)) (hCompact ν fun hm ↦ hν (hS₀ hm)) (hS₀_norm ν hν)
  have hf_unram : ∀ ν ∉ S₀, ∀ h ∈ H ν, f ν h = 1 := fun ν hν h hh ↦ by
    rw [hf_ind ν hν, Set.indicator_of_mem hh]
  have hprod_lt : (∏' ν, ENNReal.ofReal (∫ x, ‖f ν x‖ ∂μ ν)) < ⊤ := by
    have hprod_one : (∏' ν, ENNReal.ofReal (∫ x, ‖f ν x‖ ∂μ ν)) =
        ∏ ν ∈ S₀, ENNReal.ofReal (∫ x, ‖f ν x‖ ∂μ ν) := by
      refine tprod_eq_prod fun ν hnotS₀ ↦ ?_
      have hmeas : MeasurableSet (H ν : Set (G ν)) :=
        (hCompact ν fun hm ↦ hnotS₀ (hS₀ hm)).isClosed.measurableSet
      have hint1 : ∫ x, ‖f ν x‖ ∂μ ν = 1 := by
        rw [hf_ind ν hnotS₀]
        have hnorm_ind : (fun x : G ν ↦ ‖(H ν : Set (G ν)).indicator (fun _ ↦ (1 : ℂ)) x‖) =
            (H ν : Set (G ν)).indicator (fun _ ↦ (1 : ℝ)) := by
          ext x; by_cases hx : x ∈ H ν <;> simp [hx]
        rw [hnorm_ind, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, hS₀_norm ν hnotS₀, ENNReal.toReal_one]
      simp [hint1]
    rw [hprod_one]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  let eDual := pontryaginDualRestrictedEquiv I_inf H hOpen hCompact
  let fhat_loc : ∀ ν, PontryaginDual (G ν) → ℂ := fun ν ↦ l1FourierTransform (μ ν) (f ν)
  have hfhat_cont : ∀ ν, Continuous (fhat_loc ν) :=
    fun ν ↦ PontryaginDual.continuous_l1FourierTransform (hf_int ν)
  have hfhat_int_all : ∀ ν, Integrable (fhat_loc ν) (dualHaarMeasure (μ ν)) := fun ν ↦ by
    by_cases hν : ν ∈ S₀
    · exact hf_hat_int ν hν
    · have hnotI : ν ∉ I_inf := fun hm ↦ hν (hS₀ hm)
      have hformula : fhat_loc ν =
          (H_dual ν : Set (PontryaginDual (G ν))).indicator
            (fun _ ↦ ((μ ν).real (H ν : Set (G ν)) : ℂ)) := by
        ext χ
        dsimp only [fhat_loc]
        rw [hf_ind ν hν,
          l1FourierTransform_indicator_subgroup (μ ν) (hOpen ν hnotI) (hCompact ν hnotI) χ]
        by_cases hχ : χ ∈ H_dual ν
        · have hχ' : χ ∈ (H ν).pontryaginAnnihilator := hχ
          simp only [hχ', ↓reduceIte]
          exact (Set.indicator_of_mem hχ (fun _ ↦ ((μ ν).real (H ν : Set (G ν)) : ℂ))).symm
        · have hχ' : χ ∉ (H ν).pontryaginAnnihilator := hχ
          simp only [hχ', ↓reduceIte]
          exact (Set.indicator_of_notMem hχ (fun _ ↦ ((μ ν).real (H ν : Set (G ν)) : ℂ))).symm
      rw [hformula]
      exact (integrableOn_const (hCompact_dual ν hnotI).measure_lt_top.ne).integrable_indicator
        (hCompact_dual ν hnotI).isClosed.measurableSet
  have hfhat_unram : ∀ ν ∉ S₀, ∀ χ ∈ H_dual ν, fhat_loc ν χ = 1 := fun ν hν χ hχ ↦ by
    have hnotI : ν ∉ I_inf := fun hm ↦ hν (hS₀ hm)
    dsimp only [fhat_loc]
    rw [hf_ind ν hν,
      l1FourierTransform_indicator_subgroup (μ ν) (hOpen ν hnotI) (hCompact ν hnotI) χ]
    dsimp only [H_dual] at hχ
    simp only [hχ, ↓reduceIte, Measure.real, hS₀_norm ν hν, ENNReal.toReal_one, Complex.ofReal_one]
  have hfhat_prod_lt :
      (∏' ν, ENNReal.ofReal (∫ χ, ‖fhat_loc ν χ‖ ∂(dualHaarMeasure (μ ν)))) < ⊤ := by
    have hprod_one :
        (∏' ν, ENNReal.ofReal (∫ χ, ‖fhat_loc ν χ‖ ∂(dualHaarMeasure (μ ν)))) =
          ∏ ν ∈ S₀, ENNReal.ofReal (∫ χ, ‖fhat_loc ν χ‖ ∂(dualHaarMeasure (μ ν))) := by
      refine tprod_eq_prod fun ν hnotS₀ ↦ ?_
      have hnotI : ν ∉ I_inf := fun hm ↦ hnotS₀ (hS₀ hm)
      have hformula : fhat_loc ν =
          (H_dual ν : Set (PontryaginDual (G ν))).indicator (fun _ ↦ (1 : ℂ)) := by
        ext χ
        by_cases hχ : χ ∈ H_dual ν
        · rw [hfhat_unram ν hnotS₀ χ hχ, Set.indicator_of_mem hχ]
        · dsimp only [fhat_loc]
          rw [hf_ind ν hnotS₀,
            l1FourierTransform_indicator_subgroup (μ ν) (hOpen ν hnotI) (hCompact ν hnotI) χ]
          have hχ' : χ ∉ (H ν).pontryaginAnnihilator := hχ
          simp only [hχ', ↓reduceIte]
          exact (Set.indicator_of_notMem hχ (fun _ ↦ (1 : ℂ))).symm
      have hint1 : ∫ χ, ‖fhat_loc ν χ‖ ∂(dualHaarMeasure (μ ν)) = 1 := by
        rw [hformula]
        have hnorm_ind :
            (fun χ : PontryaginDual (G ν) ↦
              ‖(H_dual ν : Set (PontryaginDual (G ν))).indicator (fun _ ↦ (1 : ℂ)) χ‖) =
              (H_dual ν : Set (PontryaginDual (G ν))).indicator (fun _ ↦ (1 : ℝ)) := by
          ext χ; by_cases hχ : χ ∈ H_dual ν <;> simp [hχ]
        rw [hnorm_ind, integral_indicator (hCompact_dual ν hnotI).isClosed.measurableSet,
          setIntegral_const, smul_eq_mul, mul_one, Measure.real, hS₀_dual_norm ν hnotS₀,
          ENNReal.toReal_one]
      simp [hint1]
    rw [hprod_one]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  have htensor_int : Integrable (restrictedTensorProd I_inf H_dual fhat_loc)
      (restrictedHaarMeasure I_inf H_dual (fun ν ↦ dualHaarMeasure (μ ν))) :=
    integrable_restrictedTensorProd_of_prod_lt_top I_inf H_dual hOpen_dual hCompact_dual
      (fun ν ↦ dualHaarMeasure (μ ν)) hμ_dual_norm hS₀ hS₀_dual_norm
      hfhat_cont hfhat_int_all hfhat_unram hfhat_prod_lt
  have hmap_int : Integrable (restrictedTensorProd I_inf H_dual fhat_loc)
      ((dualHaarMeasure (restrictedHaarMeasure I_inf H μ)).map eDual) := by
    rw [map_dualHaarMeasure_pontryaginDualRestrictedEquiv I_inf H hOpen hCompact μ hReg hμ_norm]
    exact htensor_int
  have hcomp_eq : (restrictedTensorProd I_inf H_dual fhat_loc) ∘ eDual =
      l1FourierTransform (restrictedHaarMeasure I_inf H μ) (restrictedTensorProd I_inf H f) := by
    ext χ
    dsimp only [Function.comp_apply]
    rw [restrictedTensorProd_apply,
      l1FourierTransform_restrictedTensorProd I_inf H hOpen hCompact μ hμ_norm
        hS₀ hS₀_norm hf_cont hf_int hf_unram hprod_lt χ]
    have hfin_supp : (Function.mulSupport fun ν ↦ fhat_loc ν (eDual χ ν)).Finite := by
      have hcof : ∀ᶠ ν in cofinite, fhat_loc ν (eDual χ ν) = 1 := by
        filter_upwards [S₀.finite_toSet.compl_mem_cofinite,
          (eventually_mem_refSubgroup_iff_eventually_mem I_inf H_dual).mp (eDual χ).2] with ν h₁ h₂
          using hfhat_unram ν h₁ (eDual χ ν) h₂
      exact (Filter.mem_cofinite.mp hcof).subset fun ν hν ↦ hν
    rw [finprod_eq_prod _ hfin_supp,
      tprod_eq_prod fun ν hν ↦ Function.notMem_mulSupport.mp fun hm ↦
        hν (hfin_supp.mem_toFinset.mpr hm)]
  rw [← hcomp_eq]
  exact (eDual.toHomeomorph.measurableEmbedding.integrable_map_iff).mp hmap_int

end RestrictedTensorFourier

end Papers.arxiv_2307_12007
