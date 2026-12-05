module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "On a characterization of
   shifts of Haar distributions on compact open subgroups of a compact Abelian group",
   arXiv:2304.00417v1, https://arxiv.org/abs/2304.00417. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_00417/README.md.
-/

public import Papers.arxiv_2304_00417.Defs
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
public import TauCeti.RepresentationTheory.Compact.Haar

import PaperLib.Analysis.Fourier.IdempotentMeasure.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Metrizable.Basic

/-!
# Haar Distributions on Compact Subgroups, AC Components, and Riemann–Lebesgue Separation

This module continues `Papers.arxiv_2304_00417.Defs` and develops under standard Lean axioms
the normalized subgroup Haar distribution $m_K$, non-zero absolutely continuous components with
respect to Haar measure, and Riemann–Lebesgue uniform separation from $1$ on compact Abelian groups
and $\mathbb{R}^n \times K$ (`arXiv:2304.00417v1`).

## Main declarations

* `Papers.arxiv_2304_00417.haarDist`, `Papers.arxiv_2304_00417.subgroupHaar`,
  `Papers.arxiv_2304_00417.lcaCharFun_subgroupHaar`: normalized Haar probability distributions on
  compact subgroups, characteristic function formula, support, and invariance properties.
* `Papers.arxiv_2304_00417.HasNonzeroACPart`,
  `Papers.arxiv_2304_00417.exists_charFun_re_le_of_compactSpace`,
  `Papers.arxiv_2304_00417.exists_charFun_re_le_of_piReal_prod_compact`: non-vanishing absolutely
  continuous component with respect to Haar measure, inheritance under symmetrization and open
  subgroups, and Riemann–Lebesgue separation from $1$ on compact Abelian groups and
  $\mathbb{R}^n \times K$.

## Source correspondence

* Section 1 (`arXiv:2304.00417v1`, lines 160–170): `haarDist`, `subgroupHaar`,
  `lcaCharFun_subgroupHaar`.
* Section 2 (`arXiv:2304.00417v1`, lines 177–185, 316–334, 375–378): `HasNonzeroACPart`,
  `exists_charFun_re_le_of_compactSpace`.
* Section 4 (`arXiv:2304.00417v1`, lines 679–683): `exists_charFun_re_le_of_piReal_prod_compact`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal MeasureTheory NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2304_00417

private def homeomorphToAdd (X : Type*) [TopologicalSpace X] : Multiplicative X ≃ₜ X where
  toFun := Multiplicative.toAdd
  invFun := Multiplicative.ofAdd
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_toAdd
  continuous_invFun := continuous_ofAdd

/-! ### 1. Normalized Haar Distributions $m_K$ on Compact Subgroups -/

/-- Normalized Haar probability distribution $m_X$ on a compact Abelian group $X$. -/
def haarDist (X : Type*) [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] : Measure X :=
  (TauCeti.haarProb (Multiplicative X)).map Multiplicative.toAdd

instance instIsProbabilityMeasureHaarDist (X : Type*) [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :
    IsProbabilityMeasure (haarDist X) :=
  (Measure.isProbabilityMeasure_map_iff continuous_toAdd.measurable.aemeasurable).mpr inferInstance

instance instIsAddHaarMeasureHaarDist (X : Type*) [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :
    (haarDist X).IsAddHaarMeasure := by
  let m0 : Measure (Multiplicative X) := TauCeti.haarProb (Multiplicative X)
  have hinv : ∀ (a : X) {s : Set X}, MeasurableSet s →
      haarDist X ((fun x ↦ a + x) ⁻¹' s) = haarDist X s := by
    intro a s hs
    rw [haarDist, Measure.map_apply continuous_toAdd.measurable
      ((continuous_const_add a).measurable hs),
      Measure.map_apply continuous_toAdd.measurable hs]
    change m0 ((fun g ↦ Multiplicative.ofAdd a * g) ⁻¹' (Multiplicative.toAdd ⁻¹' s)) =
      m0 (Multiplicative.toAdd ⁻¹' s)
    have hs' : MeasurableSet (Multiplicative.toAdd ⁻¹' s) := continuous_toAdd.measurable hs
    rw [← Measure.map_apply (measurable_const_mul (Multiplicative.ofAdd a)) hs',
      Measure.IsMulLeftInvariant.map_mul_left_eq_self]
  exact
    { map_add_left_eq_self := fun a ↦ by
        ext s hs
        rw [Measure.map_apply (measurable_const_add a) hs]
        exact hinv a hs
      lt_top_of_isCompact := fun K _ ↦ measure_lt_top _ _
      open_pos := fun U hU hne ↦ by
        rw [haarDist, Measure.map_apply continuous_toAdd.measurable hU.measurableSet]
        exact ((hU.preimage continuous_toAdd).measure_pos m0
          (hne.preimage Multiplicative.toAdd.surjective)).ne' }

instance instRegularHaarDist (X : Type*) [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :
    (haarDist X).Regular := by
  have heq : haarDist X = (TauCeti.haarProb (Multiplicative X)).map (homeomorphToAdd X) := rfl
  rw [heq]
  exact Measure.Regular.map (homeomorphToAdd X)

/-- Characteristic function of the normalized Haar distribution $m_X$ on a compact Abelian group:
$\widehat{m_X}(0) = 1$ and $\widehat{m_X}(y) = 0$ for $y \ne 0$. -/
theorem lcaCharFun_haarDist (X : Type*) [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :
    ∀ y : DualGroup X, (y = 0 → lcaCharFun (haarDist X) y = 1) ∧
      (y ≠ 0 → lcaCharFun (haarDist X) y = 0) := by
  classical
  intro y
  refine ⟨fun hy ↦ by subst hy; simp, fun hy ↦ ?_⟩
  have hne : Additive.toMul y ≠ 1 := fun h ↦ hy (Additive.toMul.injective h)
  have hint := PontryaginDual.integral_haarProb_eq_ite (Additive.toMul y)
  rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hint
  rw [lcaCharFun_def, haarDist]
  have hmap := integral_map (μ := TauCeti.haarProb (Multiplicative X))
    continuous_toAdd.measurable.aemeasurable (f := fun x : X ↦ (charPair x y : ℂ))
    (continuous_subtype_val.comp (continuous_charPair_left y)).aestronglyMeasurable
  exact hmap.trans hint

/-- The normalized **Haar distribution $m_K$ on a compact subgroup** $K \le X$ (`§1`, lines
164–170), pushed forward to $X$ as a probability measure supported on $K$. -/
def subgroupHaar {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [MeasurableSpace X] [BorelSpace X] (K : AddSubgroup X) [CompactSpace K] : Measure X :=
  (haarDist K).map K.subtype

lemma subgroupHaar_def {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [MeasurableSpace X] [BorelSpace X] (K : AddSubgroup X) [CompactSpace K] :
    subgroupHaar K = (haarDist K).map K.subtype := rfl

instance instIsProbabilityMeasureSubgroupHaar {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
    (K : AddSubgroup X) [CompactSpace K] :
    IsProbabilityMeasure (subgroupHaar K) :=
  (Measure.isProbabilityMeasure_map_iff continuous_subtype_val.measurable.aemeasurable).mpr
    inferInstance

/-- **Characteristic function of $m_K$**: $\widehat{m_K}(y) = 1$ if
$y \in A(Y, K)$ and $\widehat{m_K}(y) = 0$ if $y \notin A(Y, K)$. -/
theorem lcaCharFun_subgroupHaar {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
    (K : AddSubgroup X) [CompactSpace K] (y : DualGroup X) :
    (y ∈ annihilatorDual K → lcaCharFun (subgroupHaar K) y = 1) ∧
    (y ∉ annihilatorDual K → lcaCharFun (subgroupHaar K) y = 0) := by
  let yK : DualGroup K := Additive.ofMul ((Additive.toMul y).comp
    ⟨K.subtype.toMultiplicative,
      continuous_ofAdd.comp (continuous_subtype_val.comp continuous_toAdd)⟩)
  have hmap := lcaCharFun_map_continuousAddMonoidHom K.subtype continuous_subtype_val
    (haarDist K) y
  have hyK_zero : yK = 0 ↔ y ∈ annihilatorDual K := by
    constructor
    · intro h0 x hx
      exact DFunLike.congr_fun (congrArg Additive.toMul h0) (Multiplicative.ofAdd (⟨x, hx⟩ : K))
    · intro hy
      exact dualGroup_ext fun k ↦ hy k.1 k.2
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · rw [subgroupHaar_def, hmap]
    exact (lcaCharFun_haarDist K yK).1 (hyK_zero.mpr hy)
  · rw [subgroupHaar_def, hmap]
    exact (lcaCharFun_haarDist K yK).2 (mt hyK_zero.mp hy)

/-- Support of $m_K$ equals $K$ when $X$ is Hausdorff. -/
theorem support_subgroupHaar {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (K : AddSubgroup X) [CompactSpace K] :
    (subgroupHaar K).support = (K : Set X) := by
  have hK_closed : IsClosed (K : Set X) :=
    (Subtype.range_coe (s := (K : Set X)) ▸ isCompact_range continuous_subtype_val).isClosed
  refine Subset.antisymm ?_ fun x hx ↦ ?_
  · refine Measure.support_subset_of_isClosed hK_closed ?_
    rw [mem_ae_iff, subgroupHaar_def]
    rw [Measure.map_apply (f := (K.subtype : K → X)) continuous_subtype_val.measurable
      hK_closed.isOpen_compl.measurableSet]
    have hempty : K.subtype ⁻¹' (K : Set X)ᶜ = ∅ := by ext k; simp
    rw [hempty, measure_empty]
  · rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨O, hOU, hO_open, hxO⟩ := mem_nhds_iff.mp hU
    have hpos : 0 < (haarDist K) (K.subtype ⁻¹' O) :=
      (hO_open.preimage continuous_subtype_val).measure_pos (haarDist K) ⟨⟨x, hx⟩, hxO⟩
    have hsub : (subgroupHaar K) O ≤ (subgroupHaar K) U := measure_mono hOU
    rw [subgroupHaar_def,
      Measure.map_apply (f := (K.subtype : K → X)) continuous_subtype_val.measurable
        hO_open.measurableSet] at hsub
    exact hpos.trans_le hsub

/-- Translation invariance of $m_K$: $m_K * E_k = m_K$ for every $k \in K$. -/
theorem subgroupHaar_conv_dirac_of_mem {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (K : AddSubgroup X) [CompactSpace K]
    {k : X} (hk : k ∈ K) :
    subgroupHaar K ∗ Measure.dirac k = subgroupHaar K := by
  refine eq_of_lcaCharFun_eq (funext fun y ↦ ?_)
  rw [lcaCharFun_conv, lcaCharFun_dirac]
  by_cases hy : y ∈ annihilatorDual K
  · rw [(lcaCharFun_subgroupHaar K y).1 hy, hy k hk, Circle.coe_one, mul_one]
  · rw [(lcaCharFun_subgroupHaar K y).2 hy, zero_mul]

/-- Pushing $m_K$ forward under an automorphism $\alpha \in \mathrm{Aut}(X)$ with $\alpha(K) = K$
leaves $m_K$ invariant. -/
theorem map_aut_subgroupHaar_eq_self {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (K : AddSubgroup X) [CompactSpace K]
    (α : X ≃ₜ+ X) (hK : K.map α.toAddMonoidHom = K) :
    (subgroupHaar K).map α = subgroupHaar K := by
  refine eq_of_lcaCharFun_eq (funext fun y ↦ ?_)
  rw [lcaCharFun_map_aut]
  have hann : adjointAut α y ∈ annihilatorDual K ↔ y ∈ annihilatorDual K := by
    simp only [mem_annihilatorDual, charPair_adjointAut]
    refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ h (α x) (hK ▸ ⟨x, hx, rfl⟩)⟩
    have hx' : x ∈ K.map α.toAddMonoidHom := hK.symm ▸ hx
    rcases hx' with ⟨z, hz, rfl⟩
    exact h z hz
  by_cases hy : y ∈ annihilatorDual K
  · rw [(lcaCharFun_subgroupHaar K _).1 (hann.mpr hy), (lcaCharFun_subgroupHaar K y).1 hy]
  · rw [(lcaCharFun_subgroupHaar K _).2 (mt hann.mp hy), (lcaCharFun_subgroupHaar K y).2 hy]

/-! ### 2. Non-Zero Absolutely Continuous Component & Riemann–Lebesgue Separation -/

/-- A measure $\mu$ on $X$ **has a non-zero absolutely continuous component** with respect to a
reference Haar measure $m_X$ (`§2`, line 276) if $\mu$ is not mutually singular with respect to
$m_X$. -/
def HasNonzeroACPart {X : Type*} [MeasurableSpace X] (μ mX : Measure X) : Prop :=
  ¬ (μ ⟂ₘ mX)

lemma hasNonzeroACPart_def {X : Type*} [MeasurableSpace X] (μ mX : Measure X) :
    HasNonzeroACPart μ mX ↔ ¬ (μ ⟂ₘ mX) := Iff.rfl

theorem HasNonzeroACPart.withDensity_rnDeriv_ne_zero {X : Type*} [MeasurableSpace X]
    {μ mX : Measure X} [μ.HaveLebesgueDecomposition mX] (h : HasNonzeroACPart μ mX) :
    mX.withDensity (μ.rnDeriv mX) ≠ 0 :=
  mt (Measure.withDensity_rnDeriv_eq_zero μ mX).mp h

theorem hasNonzeroACPart_iff_of_isAddHaarMeasure {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ m₁ m₂ : Measure X) [m₁.IsAddHaarMeasure] [m₂.IsAddHaarMeasure] :
    HasNonzeroACPart μ m₁ ↔ HasNonzeroACPart μ m₂ := by
  have h12 : m₁ = Measure.addHaarScalarFactor m₁ m₂ • m₂ := m₁.isAddLeftInvariant_eq_smul m₂
  have hc_pos : 0 < Measure.addHaarScalarFactor m₁ m₂ :=
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure m₁ m₂
  have hac1 : m₁ ≪ m₂ := by
    rw [h12]; exact Measure.AbsolutelyContinuous.rfl.smul_left _
  have hac2 : m₂ ≪ m₁ := by
    intro s hmul
    rw [h12, smul_apply, ENNReal.smul_def, smul_eq_mul] at hmul
    rcases _root_.mul_eq_zero.mp hmul with hc0 | hs0
    · exact (hc_pos.ne' (ENNReal.coe_eq_zero.mp hc0)).elim
    · exact hs0
  rw [hasNonzeroACPart_def, hasNonzeroACPart_def]
  exact not_congr (Measure.MutuallySingular.congr_ac Measure.AbsolutelyContinuous.rfl
    Measure.AbsolutelyContinuous.rfl hac1 hac2)

/-- If $\mu$ has a non-zero absolutely continuous component with respect to $m_X$, so does its
symmetrization $\mu * \bar{\mu}$ (`§2`, line 290). -/
theorem HasNonzeroACPart.symmetrizeMeasure {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ mX : Measure X}
    [IsProbabilityMeasure μ] [mX.IsAddHaarMeasure] (h : HasNonzeroACPart μ mX) :
    HasNonzeroACPart (symmetrizeMeasure μ) mX := by
  have _ : SigmaFinite mX := inferInstance
  let ac := mX.withDensity (μ.rnDeriv mX)
  have hac_ne : ac ≠ 0 := h.withDensity_rnDeriv_ne_zero
  let s := μ.singularPart mX
  have hs : μ = ac + s := by
    dsimp [ac, s]; rw [add_comm]; exact Measure.haveLebesgueDecomposition_add μ mX
  have _ : IsFiniteMeasure s := ⟨(Measure.singularPart_le μ mX Set.univ).trans_lt
    (measure_lt_top μ _)⟩
  have hconv_le : ac ∗ reflectMeasure μ ≤ Papers.arxiv_2304_00417.symmetrizeMeasure μ := by
    calc ac ∗ reflectMeasure μ ≤ ac ∗ reflectMeasure μ + s ∗ reflectMeasure μ :=
          Measure.le_add_right le_rfl
      _ = (ac + s) ∗ reflectMeasure μ := (Measure.add_conv ac s (reflectMeasure μ)).symm
      _ = Papers.arxiv_2304_00417.symmetrizeMeasure μ := by rw [← hs, symmetrizeMeasure_def]
  have hac_ac : ac ∗ reflectMeasure μ ≪ mX := by
    rw [Measure.conv_comm]
    exact Measure.conv_absolutelyContinuous (withDensity_absolutelyContinuous mX (μ.rnDeriv mX))
  have hpos : (ac ∗ reflectMeasure μ) Set.univ ≠ 0 := by
    rw [Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ, preimage_univ,
      Measure.prod_apply MeasurableSet.univ]
    simp only [preimage_univ, measure_univ]
    exact (lintegral_one (μ := ac)).symm ▸ Measure.measure_univ_ne_zero.mpr hac_ne
  intro hsing
  have hsing' : ac ∗ reflectMeasure μ ⟂ₘ mX := hsing.mono hconv_le le_rfl
  have hself : ac ∗ reflectMeasure μ ⟂ₘ ac ∗ reflectMeasure μ :=
    hsing'.mono_ac Measure.AbsolutelyContinuous.rfl hac_ac
  exact hpos (by rw [(Measure.MutuallySingular.self_iff _).mp hself]; simp)

/-- If $\mu$ has a non-zero absolutely continuous component with respect to $m_X$, then its closed
support has strictly positive Haar measure $m_X(\mathrm{supp}\,\mu) > 0$ (`§2`, line 319). -/
theorem HasNonzeroACPart.measure_support_pos {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ mX : Measure X} (h : HasNonzeroACPart μ mX) :
    0 < mX μ.support := by
  by_contra hnot
  have h0 : mX μ.support = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  exact h ⟨μ.supportᶜ, μ.isOpen_compl_support.measurableSet, Measure.measure_compl_support,
    by simpa using h0⟩

/-- Open-subgroup restriction inheritance of a non-zero AC component (`§4`, lines 654–656). -/
theorem HasNonzeroACPart.comap_openAddSubgroup {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ mX : Measure X} (H : OpenAddSubgroup X) (hsupp : μ (H : Set X)ᶜ = 0)
    (h : HasNonzeroACPart μ mX) :
    HasNonzeroACPart (μ.comap ((↑) : H → X)) (mX.comap ((↑) : H → X)) := by
  have hemb : MeasurableEmbedding ((↑) : H → X) :=
    MeasurableEmbedding.subtype_coe H.isOpen.measurableSet
  intro ⟨S, hS_meas, hμS, hmS⟩
  apply h
  refine ⟨(((↑) : H → X) '' S) ∪ (H : Set X)ᶜ,
    (hemb.measurableSet_image.mpr hS_meas).union H.isOpen.measurableSet.compl, ?_, ?_⟩
  · refine measure_union_null ?_ hsupp
    rwa [← hemb.comap_apply]
  · have hcompl : (((↑) : H → X) '' S ∪ (H : Set X)ᶜ)ᶜ ⊆ ((↑) : H → X) '' Sᶜ := by
      intro x hx
      simp only [mem_compl_iff, mem_union, not_or, not_not] at hx
      exact ⟨⟨x, hx.2⟩, fun hs ↦ hx.1 ⟨⟨x, hx.2⟩, hs, rfl⟩, rfl⟩
    refine measure_mono_null hcompl ?_
    rwa [← hemb.comap_apply]

/-- Helper: if a probability measure $\mu$ satisfies $\hat{\mu}(y) = 1$, then $(x, y) = 1$ for
$\mu$-a.e. $x \in X$. -/
theorem ae_charPair_eq_one_of_lcaCharFun_eq_one {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {y : DualGroup X} (hy : lcaCharFun μ y = 1) :
    ∀ᵐ x ∂μ, charPair x y = 1 := by
  let g : X → ℝ := fun x ↦ 1 - (charPair x y : ℂ).re
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp [g]
    have hle : (charPair x y : ℂ).re ≤ ‖(charPair x y : ℂ)‖ := Complex.re_le_norm _
    rw [Circle.norm_coe] at hle
    linarith
  have hre_int : Integrable (fun x : X ↦ (charPair x y : ℂ).re) μ :=
    Complex.reCLM.integrable_comp (integrable_charPair μ y)
  have hg_int : Integrable g μ := (integrable_const (1 : ℝ)).sub hre_int
  have hint_zero : ∫ x, g x ∂μ = 0 := by
    have hre : ∫ x, (charPair x y : ℂ).re ∂μ = (lcaCharFun μ y).re :=
      Complex.reCLM.integral_comp_comm (integrable_charPair μ y)
    change ∫ x, (1 - (charPair x y : ℂ).re) ∂μ = 0
    rw [integral_sub (integrable_const (1 : ℝ)) hre_int, hre, hy]
    simp
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hg_nn) hg_int).mp hint_zero
  refine hae.mono fun x hx ↦ ?_
  have hre1 : (charPair x y : ℂ).re = 1 := by dsimp [g] at hx; linarith
  have hnorm : ‖(charPair x y : ℂ)‖ = 1 := Circle.norm_coe _
  have hsq := Complex.normSq_eq_norm_sq (charPair x y : ℂ)
  rw [hnorm, one_pow, Complex.normSq_apply, hre1] at hsq
  have him0 : (charPair x y : ℂ).im = 0 := by nlinarith
  exact Circle.ext (Complex.ext hre1 him0)

/-- **Riemann–Lebesgue uniform separation from $1$ on compact Abelian groups**: if
$\mu$ is a probability measure on a compact Abelian group $X$ with non-zero absolutely continuous
component with respect to $m_X$, and $\hat{\mu}(y) \ne 1$ for all $y \ne 0$, then there exists
$C < 1$ with $0 \le C$ such that $\mathrm{Re}\,\hat{\mu}(y) \le C$ for all $y \ne 0$. -/
theorem exists_charFun_re_le_of_compactSpace {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ mX : Measure X}
    [IsProbabilityMeasure μ] [mX.IsAddHaarMeasure]
    (hac : HasNonzeroACPart μ mX) (hne1 : ∀ y : DualGroup X, y ≠ 0 → lcaCharFun μ y ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ C < 1 ∧ ∀ y : DualGroup X, y ≠ 0 → (lcaCharFun μ y).re ≤ C := by
  classical
  have hac_haar : HasNonzeroACPart μ (haarDist X) :=
    (hasNonzeroACPart_iff_of_isAddHaarMeasure μ mX (haarDist X)).mp hac
  let m₀ := haarDist X
  let ac := m₀.withDensity (μ.rnDeriv m₀)
  let s := μ.singularPart m₀
  have hdec : μ = ac + s := by
    dsimp [ac, s]; rw [add_comm]; exact Measure.haveLebesgueDecomposition_add μ m₀
  have _ : IsFiniteMeasure ac :=
    ⟨(Measure.withDensity_rnDeriv_le μ m₀ Set.univ).trans_lt (measure_lt_top μ _)⟩
  have _ : IsFiniteMeasure s :=
    ⟨(Measure.singularPart_le μ m₀ Set.univ).trans_lt (measure_lt_top μ _)⟩
  have hac_ne : ac ≠ 0 := hac_haar.withDensity_rnDeriv_ne_zero
  have hac_pos : 0 < ac.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hac_ne).ne' (measure_ne_top ac _)
  have hmass_sum : ac.real Set.univ + s.real Set.univ = 1 := by
    have h1 : (ac + s).real Set.univ = 1 := by rw [← hdec, probReal_univ]
    rwa [measureReal_add_apply] at h1
  let f : Multiplicative X → ℂ := fun g ↦ ((μ.rnDeriv m₀ (Multiplicative.toAdd g)).toReal : ℂ)
  have hf_int : Integrable f (TauCeti.haarProb (Multiplicative X)) := by
    have h1 : Integrable (fun x : X ↦ ((μ.rnDeriv m₀ x).toReal : ℂ)) m₀ :=
      Complex.ofRealCLM.integrable_comp Measure.integrable_toReal_rnDeriv
    rwa [show m₀ = (TauCeti.haarProb (Multiplicative X)).map Multiplicative.toAdd from rfl,
      integrable_map_measure h1.aestronglyMeasurable continuous_toAdd.measurable.aemeasurable]
      at h1
  have hac_eq_l1 : ∀ y : DualGroup X,
      lcaCharFun ac y =
        ∫ g, f g * star ((Additive.toMul (-y)) g : ℂ) ∂(TauCeti.haarProb (Multiplicative X)) := by
    intro y
    rw [lcaCharFun_def]
    dsimp [ac]
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ m₀)
      (Measure.rnDeriv_lt_top μ m₀)]
    have hm₀_eq : m₀ = (TauCeti.haarProb (Multiplicative X)).map Multiplicative.toAdd := rfl
    rw [hm₀_eq, integral_map continuous_toAdd.measurable.aemeasurable]
    · refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      change ((μ.rnDeriv m₀ (Multiplicative.toAdd g)).toReal : ℝ) •
          ((charPair (Multiplicative.toAdd g) y : Circle) : ℂ) =
        f g * star (((Additive.toMul (-y)) g : Circle) : ℂ)
      rw [Complex.real_smul]
      congr 1
      change ((Additive.toMul y) g : ℂ) = star (((Additive.toMul (-y)) g : Circle) : ℂ)
      rw [toMul_neg, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj]; simp
    · exact (Complex.ofRealCLM.integrable_comp
        Measure.integrable_toReal_rnDeriv).aestronglyMeasurable.smul
        (continuous_subtype_val.comp (continuous_charPair_left y)).aestronglyMeasurable
  let ε : ℝ := ac.real Set.univ / 2
  have hε : 0 < ε := half_pos hac_pos
  have hfin_mul := PontryaginDual.finite_le_norm_l1FourierTransform hf_int hε
  let S : Set (DualGroup X) := {y : DualGroup X | y ≠ 0 ∧ ε ≤ ‖lcaCharFun ac y‖}
  have hS_fin : S.Finite := by
    let emb : DualGroup X → PontryaginDual (Multiplicative X) := fun y ↦ Additive.toMul (-y)
    have hemb_inj : Injective emb := fun y₁ y₂ h ↦ neg_injective (Additive.toMul.injective h)
    refine Finite.of_finite_image (f := emb) ?_ hemb_inj.injOn
    refine hfin_mul.subset ?_
    rintro _ ⟨y, ⟨-, hyε⟩, rfl⟩
    change ε ≤ ‖∫ g, f g * star ((Additive.toMul (-y)) g : ℂ) ∂_‖
    rwa [← hac_eq_l1 y]
  have hre_lt_one : ∀ y ∈ S, (lcaCharFun μ y).re < 1 := fun y hy ↦ by
    by_contra hge
    push Not at hge
    have hle : (lcaCharFun μ y).re ≤ 1 := lcaCharFun_re_le_one μ y
    have hre1 : (lcaCharFun μ y).re = 1 := le_antisymm hle hge
    have hnorm_le : ‖lcaCharFun μ y‖ ≤ 1 := norm_lcaCharFun_le_one μ y
    have hsq := Complex.normSq_eq_norm_sq (lcaCharFun μ y)
    have him0 : (lcaCharFun μ y).im = 0 := by
      have h2 : ‖lcaCharFun μ y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (lcaCharFun μ y)]
      rw [← hsq, Complex.normSq_apply, hre1] at h2
      nlinarith
    exact hne1 y hy.1 (Complex.ext hre1 him0)
  let c₀ : ℝ := 1 - ac.real Set.univ / 2
  have hc₀_nn : 0 ≤ c₀ := by
    dsimp [c₀]
    have hac_le1 : ac.real Set.univ ≤ 1 := by linarith [measureReal_nonneg (μ := s) (s := Set.univ)]
    linarith
  have hc₀_lt : c₀ < 1 := by dsimp [c₀]; linarith
  by_cases hS_nonempty : S.Nonempty
  · let SF : Finset (DualGroup X) := hS_fin.toFinset
    have hSF_ne : SF.Nonempty := hS_fin.toFinset_nonempty.mpr hS_nonempty
    let mS : ℝ := SF.sup' hSF_ne fun y ↦ (lcaCharFun μ y).re
    have hmS_lt : mS < 1 := (Finset.sup'_lt_iff hSF_ne).mpr fun y hy ↦
      hre_lt_one y (hS_fin.mem_toFinset.mp hy)
    refine ⟨max c₀ mS, le_max_of_le_left hc₀_nn, max_lt hc₀_lt hmS_lt, fun y hy ↦ ?_⟩
    by_cases hyS : y ∈ S
    · exact (Finset.le_sup' (f := fun z ↦ (lcaCharFun μ z).re)
        (hS_fin.mem_toFinset.mpr hyS)).trans (le_max_right c₀ mS)
    · have hlt : ‖lcaCharFun ac y‖ < ε := by
        by_contra hge; exact hyS ⟨hy, not_lt.mp hge⟩
      have hdecomp : lcaCharFun μ y = lcaCharFun ac y + lcaCharFun s y := by
        conv_lhs => rw [hdec]
        exact lcaCharFun_add_measure ac s y
      have hre_le : (lcaCharFun μ y).re ≤ c₀ := by
        rw [hdecomp, Complex.add_re]
        have h1 : (lcaCharFun ac y).re ≤ ε := (Complex.re_le_norm _).trans hlt.le
        have h2 : (lcaCharFun s y).re ≤ s.real Set.univ :=
          (Complex.re_le_norm _).trans (norm_lcaCharFun_le_measureReal_univ s y)
        dsimp [c₀, ε] at h1 ⊢
        linarith
      exact hre_le.trans (le_max_left c₀ mS)
  · rw [not_nonempty_iff_eq_empty] at hS_nonempty
    refine ⟨c₀, hc₀_nn, hc₀_lt, fun y hy ↦ ?_⟩
    have hyS : y ∉ S := by rw [hS_nonempty]; exact notMem_empty y
    have hlt : ‖lcaCharFun ac y‖ < ε := by
      by_contra hge; exact hyS ⟨hy, not_lt.mp hge⟩
    have hdecomp : lcaCharFun μ y = lcaCharFun ac y + lcaCharFun s y := by
      conv_lhs => rw [hdec]
      exact lcaCharFun_add_measure ac s y
    rw [hdecomp, Complex.add_re]
    have h1 : (lcaCharFun ac y).re ≤ ε := (Complex.re_le_norm _).trans hlt.le
    have h2 : (lcaCharFun s y).re ≤ s.real Set.univ :=
      (Complex.re_le_norm _).trans (norm_lcaCharFun_le_measureReal_univ s y)
    dsimp [c₀, ε] at h1 ⊢
    linarith

private lemma exists_compact_norm_integral_lt_piReal_prod_compact {n : ℕ} {K : Type*}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    {g : (Fin n → ℝ) × K → ℂ} (hg : Integrable g ((volume : Measure (Fin n → ℝ)).prod (haarDist K)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ℝ) (F : Finset (DualGroup K)), 0 < R ∧
      ∀ (ξ : Fin n → ℝ) (l : DualGroup K), (R < ‖ξ‖ ∨ l ∉ F) →
        ‖∫ p, g p * (charPair p.1 (piRealDualEquiv n ξ) : ℂ) * (charPair p.2 l : ℂ)
          ∂((volume : Measure (Fin n → ℝ)).prod (haarDist K))‖ < ε := by
  classical
  let mProd := (volume : Measure (Fin n → ℝ)).prod (haarDist K)
  have _ : mProd.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume (haarDist K)
  have _ : PolishSpace K := polishSpace_of_lca K
  have _ : SigmaCompactSpace K := inferInstance
  have _ : TopologicalSpace.PseudoMetrizableSpace ((Fin n → ℝ) × K) := inferInstance
  have _ : mProd.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure mProd
  obtain ⟨h, hh_supp, hgh, hh_cont, hh_int⟩ :=
    hg.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  let hSlice : (Fin n → ℝ) → C(K, ℂ) := fun x ↦
    ⟨fun k ↦ h (x, k), hh_cont.comp (continuous_const.prodMk continuous_id)⟩
  have hhSlice_cont : Continuous hSlice :=
    ContinuousMap.continuous_of_continuous_uncurry _ hh_cont
  obtain ⟨CR, hCR_comp, hCR_supp⟩ : ∃ CR : Set (Fin n → ℝ), IsCompact CR ∧
      ∀ x ∉ CR, ∀ k : K, h (x, k) = 0 := by
    refine ⟨Prod.fst '' tsupport h, hh_supp.image continuous_fst, fun x hx k ↦ ?_⟩
    by_contra hne
    exact hx ⟨(x, k), subset_tsupport h hne, rfl⟩
  have himg_comp : IsCompact (hSlice '' CR) := hCR_comp.image hhSlice_cont
  let volCR : ℝ := (volume : Measure (Fin n → ℝ)).real CR
  let δ : ℝ := ε / (4 * (volCR + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨T, _, hT_fin, hT_cov⟩ := himg_comp.elim_finite_subcover_image
    (b := hSlice '' CR) (c := fun φ : C(K, ℂ) ↦ Metric.ball φ δ)
    (fun _ _ ↦ Metric.isOpen_ball)
    (fun φ hφ ↦ Set.mem_biUnion hφ (Metric.mem_ball_self hδ))
  have htrig : ∀ φ ∈ T, ∃ c : DualGroup K →₀ ℂ,
      ∀ k : K, ‖φ k - ∑ l ∈ c.support, c l * (charPair (-k) l : ℂ)‖ < δ := by
    intro φ _
    let φM : C(Multiplicative K, ℂ) := ⟨fun g ↦ φ (Multiplicative.toAdd g),
      φ.continuous.comp continuous_toAdd⟩
    have hclos : φM ∈ closure
        ((PontryaginDual.charSpan (⊤ : Subgroup (PontryaginDual (Multiplicative K))) :
          StarSubalgebra ℂ C(Multiplicative K, ℂ)) : Set C(Multiplicative K, ℂ)) :=
      (PontryaginDual.charSpan_top_closure_eq_univ (G := Multiplicative K)) ▸ Set.mem_univ φM
    obtain ⟨p, hp_mem, hp_dist⟩ := Metric.mem_closure_iff.mp hclos δ hδ
    have hspan : p ∈ Submodule.span ℂ
        (Set.range fun γ : PontryaginDual (Multiplicative K) ↦
          PontryaginDual.toContinuousMapℂ γ) := by
      have hp' : p ∈ Submodule.span ℂ
          (Set.range fun γ : (⊤ : Subgroup (PontryaginDual (Multiplicative K))) ↦
            PontryaginDual.toContinuousMapℂ γ.1) := hp_mem
      clear hp_mem hp_dist
      induction hp' using Submodule.span_induction with
      | mem _ hx => obtain ⟨γ, rfl⟩ := hx; exact Submodule.subset_span ⟨γ.1, rfl⟩
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul c _ _ ha => exact Submodule.smul_mem _ c ha
    obtain ⟨cm, hcm⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
    let eD : PontryaginDual (Multiplicative K) ≃ DualGroup K :=
      { toFun := fun γ ↦ -Additive.ofMul γ
        invFun := fun l ↦ Additive.toMul (-l)
        left_inv := fun γ ↦ by simp
        right_inv := fun l ↦ by simp }
    refine ⟨cm.embDomain eD.toEmbedding, fun k ↦ ?_⟩
    have hpt : dist (φM (Multiplicative.ofAdd k)) (p (Multiplicative.ofAdd k)) < δ :=
      (ContinuousMap.dist_apply_le_dist (Multiplicative.ofAdd k)).trans_lt hp_dist
    rw [dist_eq_norm] at hpt
    have hp_eq : p (Multiplicative.ofAdd k) =
        ∑ l ∈ (cm.embDomain eD.toEmbedding).support,
          (cm.embDomain eD.toEmbedding) l * (charPair (-k) l : ℂ) := by
      rw [← hcm]
      simp only [Finsupp.sum, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, PontryaginDual.toContinuousMapℂ_apply,
        Finsupp.support_embDomain, Finset.sum_map]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Finsupp.embDomain_apply_self]
      congr 1
      change (γ (Multiplicative.ofAdd k) : ℂ) = (charPair (-k) (-Additive.ofMul γ) : ℂ)
      rw [charPair_neg_left, charPair_neg_right, inv_inv]
      rfl
    rw [← hp_eq]
    exact hpt
  choose cMap hcMap using fun (φ : T) ↦ htrig φ.1 φ.2
  let _ : Fintype T := hT_fin.fintype
  let F : Finset (DualGroup K) := (Finset.univ : Finset T).biUnion fun φ ↦ (cMap φ).support
  have hK_ortho : ∀ (x : Fin n → ℝ) (l : DualGroup K), l ∉ F →
      ‖∫ k : K, h (x, k) * (charPair k l : ℂ) ∂(haarDist K)‖ ≤ 2 * δ * CR.indicator 1 x := by
    intro x l hl
    by_cases hxCR : x ∈ CR
    · simp only [Set.indicator_of_mem hxCR, Pi.one_apply, mul_one]
      have hmem : hSlice x ∈ ⋃ i ∈ T, Metric.ball i δ := hT_cov ⟨x, hxCR, rfl⟩
      simp only [Set.mem_iUnion] at hmem
      rcases hmem with ⟨φ, hφT, hφ_ball⟩
      let cL : C(K, ℂ) :=
        ⟨fun k ↦ (charPair k l : ℂ), continuous_subtype_val.comp (continuous_charPair_left l)⟩
      let q : K → ℂ := fun k ↦ ∑ m ∈ (cMap ⟨φ, hφT⟩).support,
        (cMap ⟨φ, hφT⟩) m * (charPair (-k) m : ℂ)
      have hq_zero : ∫ k : K, q k * (charPair k l : ℂ) ∂(haarDist K) = 0 := by
        dsimp [q]
        simp_rw [Finset.sum_mul]
        rw [integral_finsetSum]
        · refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hml : l - m ≠ 0 := fun heq ↦ hl (Finset.mem_biUnion.mpr
            ⟨⟨φ, hφT⟩, Finset.mem_univ _, sub_eq_zero.mp heq ▸ hm⟩)
          have heq_fn : (fun k : K ↦ (cMap ⟨φ, hφT⟩) m * (charPair (-k) m : ℂ) *
              (charPair k l : ℂ)) =
              fun k : K ↦ (cMap ⟨φ, hφT⟩) m * (charPair k (l - m) : ℂ) := by
            ext k
            rw [mul_assoc, ← Circle.coe_mul, charPair_neg_left, charPair_sub_right]
            congr 2
            exact mul_comm _ _
          rw [heq_fn, integral_const_mul, ← lcaCharFun_def, (lcaCharFun_haarDist K (l - m)).2 hml,
            mul_zero]
        · intro m _
          let qm : C(K, ℂ) := ⟨fun k ↦ (cMap ⟨φ, hφT⟩) m * (charPair (-k) m : ℂ),
            continuous_const.mul (continuous_subtype_val.comp
              ((continuous_charPair_left m).comp continuous_neg))⟩
          exact ContinuousMap.integrable (qm * cL) (haarDist K)
      have hq_cont : Continuous q := continuous_finsetSum _ fun m _ ↦
        continuous_const.mul (continuous_subtype_val.comp
          ((continuous_charPair_left m).comp continuous_neg))
      have hsub_int : ∫ k : K, h (x, k) * (charPair k l : ℂ) ∂(haarDist K) =
          ∫ k : K, (h (x, k) - q k) * (charPair k l : ℂ) ∂(haarDist K) := by
        have hi1 : Integrable (fun k : K ↦ h (x, k) * (charPair k l : ℂ)) (haarDist K) :=
          ContinuousMap.integrable (hSlice x * cL) (haarDist K)
        have hi2 : Integrable (fun k : K ↦ q k * (charPair k l : ℂ)) (haarDist K) :=
          ContinuousMap.integrable (⟨q, hq_cont⟩ * cL) (haarDist K)
        simp_rw [sub_mul]
        rw [integral_sub hi1 hi2, hq_zero, sub_zero]
      rw [hsub_int]
      refine (norm_integral_le_of_norm_le_const (C := 2 * δ) ?_).trans ?_
      · refine Eventually.of_forall fun k ↦ ?_
        rw [norm_mul, Circle.norm_coe, mul_one]
        have h1 : ‖hSlice x k - φ k‖ < δ := by
          rw [← dist_eq_norm]
          exact (ContinuousMap.dist_apply_le_dist k).trans_lt hφ_ball
        have h2 : ‖φ k - q k‖ < δ := hcMap ⟨φ, hφT⟩ k
        calc ‖h (x, k) - q k‖ = ‖(hSlice x k - φ k) + (φ k - q k)‖ :=
              congrArg norm (by dsimp [hSlice]; ring)
          _ ≤ ‖hSlice x k - φ k‖ + ‖φ k - q k‖ := norm_add_le _ _
          _ ≤ 2 * δ := by linarith
      · simp
    · simp only [Set.indicator_of_notMem hxCR, mul_zero]
      have h0 : ∀ k : K, h (x, k) = 0 := hCR_supp x hxCR
      simp [h0]
  let hFourK : DualGroup K → (Fin n → ℝ) → ℂ := fun l x ↦
    ∫ k : K, h (x, k) * (charPair k l : ℂ) ∂(haarDist K)
  have hRL : ∀ l ∈ F, ∀ᶠ ξ : Fin n → ℝ in cocompact (Fin n → ℝ),
      ‖∫ x : Fin n → ℝ, hFourK l x * (charPair x (piRealDualEquiv n ξ) : ℂ) ∂volume‖ < ε / 2 := by
    intro l _
    let wLin : (Fin n → ℝ) ≃ₗ[ℝ] StrongDual ℝ (Fin n → ℝ) :=
      { toFun := fun ξ ↦ LinearMap.toContinuousLinearMap
          { toFun := fun x ↦ -∑ i : Fin n, ξ i * x i
            map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]; ring
            map_smul' := fun r x ↦ by simp [mul_left_comm, Finset.mul_sum] }
        invFun := fun L i ↦ -L (Pi.single i 1)
        left_inv := fun ξ ↦ by ext i; simp [Pi.single_apply]
        right_inv := fun L ↦ by
          ext x
          have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
            ext i; simp [Pi.single_apply]
          conv_rhs => rw [hx, map_sum]
          simp [map_smul, smul_eq_mul, mul_comm]
        map_add' := fun ξ₁ ξ₂ ↦ by ext x; simp [add_mul, Finset.sum_add_distrib]; ring
        map_smul' := fun r ξ ↦ by ext x; simp [mul_assoc, Finset.mul_sum] }
    let wMap : (Fin n → ℝ) ≃L[ℝ] StrongDual ℝ (Fin n → ℝ) := wLin.toContinuousLinearEquiv
    have hlim := (tendsto_integral_exp_smul_cocompact (hFourK l)
      (volume : Measure (Fin n → ℝ))).comp wMap.toHomeomorph.toCocompactMap.cocompact_tendsto'
    have heq_fn : (fun ξ : Fin n → ℝ ↦
        ∫ x : Fin n → ℝ, hFourK l x * (charPair x (piRealDualEquiv n ξ) : ℂ) ∂volume) =
        ((fun w : StrongDual ℝ (Fin n → ℝ) ↦ ∫ v, Real.fourierChar (-w v) • hFourK l v ∂volume) ∘
          wMap.toHomeomorph.toCocompactMap.toFun) := by
      ext ξ
      dsimp only [Function.comp_apply]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Circle.smul_def, smul_eq_mul, mul_comm, charPair_piRealDualEquiv]
      congr 1
      have hw : -(wMap.toHomeomorph.toCocompactMap.toFun ξ) x = ∑ i : Fin n, ξ i * x i :=
        neg_neg _
      rw [hw, Real.fourierChar_apply, AddCircle.toCircle_apply_mk, div_one]
      congr 1
    rw [← heq_fn] at hlim
    exact (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)).mono fun ξ hξ ↦ by
      simpa using hξ
  have hRL_all : ∀ᶠ ξ : Fin n → ℝ in cocompact (Fin n → ℝ), ∀ l ∈ F,
      ‖∫ x : Fin n → ℝ, hFourK l x * (charPair x (piRealDualEquiv n ξ) : ℂ) ∂volume‖ < ε / 2 :=
    (Filter.eventually_all_finset F).mpr hRL
  rw [← Metric.cobounded_eq_cocompact] at hRL_all
  obtain ⟨R₀, -, hR₀⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hRL_all
  let R : ℝ := max R₀ 1
  refine ⟨R, F, by dsimp [R]; positivity, fun ξ l hcond ↦ ?_⟩
  have hc_meas : AEStronglyMeasurable
      (fun p : (Fin n → ℝ) × K ↦
        (charPair p.1 (piRealDualEquiv n ξ) : ℂ) * (charPair p.2 l : ℂ)) mProd :=
    ((continuous_subtype_val.comp ((continuous_charPair_left _).comp continuous_fst)).mul
      (continuous_subtype_val.comp
        ((continuous_charPair_left l).comp continuous_snd))).aestronglyMeasurable
  have hc_bdd : ∀ᵐ p : (Fin n → ℝ) × K ∂mProd,
      ‖(charPair p.1 (piRealDualEquiv n ξ) : ℂ) * (charPair p.2 l : ℂ)‖ ≤ 1 :=
    Eventually.of_forall fun p ↦ by simp [Circle.norm_coe]
  have hgi : Integrable
      (fun p : (Fin n → ℝ) × K ↦
        g p * (charPair p.1 (piRealDualEquiv n ξ) : ℂ) * (charPair p.2 l : ℂ)) mProd :=
    (hg.bdd_mul hc_meas hc_bdd).congr (Eventually.of_forall fun p ↦ by dsimp only; ring)
  have hhi : Integrable
      (fun p : (Fin n → ℝ) × K ↦
        h p * (charPair p.1 (piRealDualEquiv n ξ) : ℂ) * (charPair p.2 l : ℂ)) mProd :=
    (hh_int.bdd_mul hc_meas hc_bdd).congr (Eventually.of_forall fun p ↦ by dsimp only; ring)
  have hdiff :
      ‖(∫ p, g p * (charPair p.1 (piRealDualEquiv n ξ) : ℂ) * (charPair p.2 l : ℂ) ∂mProd) -
        ∫ p, h p * (charPair p.1 (piRealDualEquiv n ξ) : ℂ) * (charPair p.2 l : ℂ) ∂mProd‖ ≤
      ε / 2 := by
    rw [← integral_sub hgi hhi]
    refine (norm_integral_le_of_norm_le (hg.sub hh_int).norm
      (Eventually.of_forall fun p ↦ ?_)).trans hgh
    have hsub : g p * (charPair p.1 (piRealDualEquiv n ξ) : ℂ) * (charPair p.2 l : ℂ) -
        h p * (charPair p.1 (piRealDualEquiv n ξ) : ℂ) * (charPair p.2 l : ℂ) =
        (g p - h p) * (charPair p.1 (piRealDualEquiv n ξ) : ℂ) * (charPair p.2 l : ℂ) := by ring
    rw [hsub, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one]
    exact le_rfl
  have hfub : ∫ p, h p * (charPair p.1 (piRealDualEquiv n ξ) : ℂ) * (charPair p.2 l : ℂ) ∂mProd =
      ∫ x : Fin n → ℝ, hFourK l x * (charPair x (piRealDualEquiv n ξ) : ℂ) ∂volume := by
    rw [integral_prod _ hhi]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have heq_in : (fun k : K ↦
        h (x, k) * (charPair x (piRealDualEquiv n ξ) : ℂ) * (charPair k l : ℂ)) =
        fun k : K ↦ (charPair x (piRealDualEquiv n ξ) : ℂ) * (h (x, k) * (charPair k l : ℂ)) := by
      ext k; ring
    rw [heq_in, integral_const_mul, mul_comm]
  have hh_lt : ‖∫ p, h p * (charPair p.1 (piRealDualEquiv n ξ) : ℂ) * (charPair p.2 l : ℂ) ∂mProd‖ <
      ε / 2 := by
    rw [hfub]
    by_cases hlF : l ∈ F
    · have hR : R < ‖ξ‖ := hcond.resolve_right (not_not.mpr hlF)
      exact hR₀ ((le_max_left R₀ 1).trans hR.le) l hlF
    · have hind_int : Integrable (CR.indicator (1 : (Fin n → ℝ) → ℝ)) volume :=
        (integrableOn_const (C := (1 : ℝ)) hCR_comp.measure_ne_top).integrable_indicator
          hCR_comp.isClosed.measurableSet
      have hbound : ‖∫ x : Fin n → ℝ, hFourK l x * (charPair x (piRealDualEquiv n ξ) : ℂ) ∂volume‖ ≤
          ∫ x : Fin n → ℝ, 2 * δ * CR.indicator 1 x ∂volume := by
        refine norm_integral_le_of_norm_le (hind_int.const_mul (2 * δ))
          (Eventually.of_forall fun x ↦ ?_)
        rw [norm_mul, Circle.norm_coe, mul_one]
        exact hK_ortho x l hlF
      rw [integral_const_mul, integral_indicator_one hCR_comp.isClosed.measurableSet] at hbound
      have hlt : 2 * δ * volCR < ε / 2 := by
        have hvol_nn : 0 ≤ volCR := measureReal_nonneg
        have h1 : 2 * δ * volCR < 2 * δ * (volCR + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one volCR) (by positivity)
        have h2 : 2 * δ * (volCR + 1) = ε / 2 := by dsimp [δ]; field_simp; ring
        linarith
      exact hbound.trans_lt hlt
  calc ‖∫ p, g p * (charPair p.1 (piRealDualEquiv n ξ) : ℂ) * (charPair p.2 l : ℂ) ∂mProd‖
      ≤ ‖(∫ p, g p * (charPair p.1 (piRealDualEquiv n ξ) : ℂ) * (charPair p.2 l : ℂ) ∂mProd) -
          ∫ p, h p * (charPair p.1 (piRealDualEquiv n ξ) : ℂ) * (charPair p.2 l : ℂ) ∂mProd‖ +
        ‖∫ p, h p * (charPair p.1 (piRealDualEquiv n ξ) : ℂ) * (charPair p.2 l : ℂ) ∂mProd‖ :=
        (norm_le_insert' _ _).trans_eq (add_comm _ _)
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hdiff hh_lt
    _ = ε := add_halves ε

/-- **Riemann–Lebesgue uniform separation from $1$ on $\mathbb{R}^n \times K$**:
if $K$ is a compact Abelian group, $\mu$ is a probability measure on $\mathbb{R}^n \times K$ with
non-zero absolutely continuous component with respect to $m_{\mathbb{R}^n \times K}$, and
$\hat{\mu}(y) \ne 1$ for all $y \ne 0$, then there exists $C < 1$ with $0 \le C$ such that
$\mathrm{Re}\,\hat{\mu}((s, l)) \le C$ for every
$(s, l) \in \widehat{\mathbb{R}^n} \times \widehat{K}$ with $l \ne 0$. -/
theorem exists_charFun_re_le_of_piReal_prod_compact {n : ℕ} {K : Type*}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    {μ mX : Measure ((Fin n → ℝ) × K)} [IsProbabilityMeasure μ] [mX.IsAddHaarMeasure]
    (hac : HasNonzeroACPart μ mX)
    (hne1 : ∀ y : DualGroup ((Fin n → ℝ) × K), y ≠ 0 → lcaCharFun μ y ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ C < 1 ∧
      ∀ (ξ : Fin n → ℝ) (l : DualGroup K), l ≠ 0 →
        (lcaCharFun μ ((dualProdEquiv (Fin n → ℝ) K).symm (piRealDualEquiv n ξ, l))).re ≤ C := by
  classical
  let mProd := (volume : Measure (Fin n → ℝ)).prod (haarDist K)
  have _ : mProd.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume (haarDist K)
  have hac_prod : HasNonzeroACPart μ mProd :=
    (hasNonzeroACPart_iff_of_isAddHaarMeasure μ mX mProd).mp hac
  let ac := mProd.withDensity (μ.rnDeriv mProd)
  let s := μ.singularPart mProd
  have hdec : μ = ac + s := by
    dsimp [ac, s]; rw [add_comm]; exact Measure.haveLebesgueDecomposition_add μ mProd
  have _ : IsFiniteMeasure ac :=
    ⟨(Measure.withDensity_rnDeriv_le μ mProd Set.univ).trans_lt (measure_lt_top μ _)⟩
  have _ : IsFiniteMeasure s :=
    ⟨(Measure.singularPart_le μ mProd Set.univ).trans_lt (measure_lt_top μ _)⟩
  have hac_ne : ac ≠ 0 := hac_prod.withDensity_rnDeriv_ne_zero
  have hac_pos : 0 < ac.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hac_ne).ne' (measure_ne_top ac _)
  have hmass_sum : ac.real Set.univ + s.real Set.univ = 1 := by
    have h1 : (ac + s).real Set.univ = 1 := by rw [← hdec, probReal_univ]
    rwa [measureReal_add_apply] at h1
  let g : (Fin n → ℝ) × K → ℂ := fun p ↦ ((μ.rnDeriv mProd p).toReal : ℂ)
  have hg_int : Integrable g mProd :=
    Complex.ofRealCLM.integrable_comp Measure.integrable_toReal_rnDeriv
  let ε : ℝ := ac.real Set.univ / 2
  have hε : 0 < ε := half_pos hac_pos
  obtain ⟨R, F, _, hRL⟩ := exists_compact_norm_integral_lt_piReal_prod_compact hg_int hε
  let yOf : (Fin n → ℝ) → DualGroup K → DualGroup ((Fin n → ℝ) × K) := fun ξ l ↦
    (dualProdEquiv (Fin n → ℝ) K).symm (piRealDualEquiv n ξ, l)
  have hac_cf : ∀ (ξ : Fin n → ℝ) (l : DualGroup K),
      lcaCharFun ac (yOf ξ l) =
        ∫ p, g p * (charPair p.1 (piRealDualEquiv n ξ) : ℂ) * (charPair p.2 l : ℂ) ∂mProd := by
    intro ξ l
    rw [lcaCharFun_def]
    dsimp [ac]
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ mProd)
      (Measure.rnDeriv_lt_top μ mProd)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    change ((μ.rnDeriv mProd p).toReal : ℝ) •
        ((charPair p (yOf ξ l) : Circle) : ℂ) =
      g p * (charPair p.1 (piRealDualEquiv n ξ) : ℂ) * (charPair p.2 l : ℂ)
    rw [Complex.real_smul, charPair_dualProdEquiv_symm, Circle.coe_mul, mul_assoc]
  let c₀ : ℝ := 1 - ac.real Set.univ / 2
  have hc₀_nn : 0 ≤ c₀ := by
    dsimp [c₀]
    have hac_le1 : ac.real Set.univ ≤ 1 := by linarith [measureReal_nonneg (μ := s) (s := Set.univ)]
    linarith
  have hc₀_lt : c₀ < 1 := by dsimp [c₀]; linarith
  let Fnz : Finset (DualGroup K) := F.erase 0
  let Kset : Set ((Fin n → ℝ) × DualGroup K) :=
    Metric.closedBall (0 : Fin n → ℝ) R ×ˢ (Fnz : Set (DualGroup K))
  have hKset_comp : IsCompact Kset :=
    (ProperSpace.isCompact_closedBall (0 : Fin n → ℝ) R).prod Fnz.finite_toSet.isCompact
  let reFun : (Fin n → ℝ) × DualGroup K → ℝ := fun q ↦ (lcaCharFun μ (yOf q.1 q.2)).re
  have hreFun_cont : Continuous reFun := by
    have hcont_yOf : Continuous (fun q : (Fin n → ℝ) × DualGroup K ↦ yOf q.1 q.2) :=
      (dualProdEquiv (Fin n → ℝ) K).symm.continuous.comp
        (((piRealDualEquiv n).continuous.comp continuous_fst).prodMk continuous_snd)
    exact Complex.continuous_re.comp ((continuous_lcaCharFun μ).comp hcont_yOf)
  have hre_lt_on_K : ∀ q ∈ Kset, reFun q < 1 := fun ⟨ξ, l⟩ hq ↦ by
    have hl0 : l ≠ 0 := (Finset.mem_erase.mp hq.2).1
    have hy0 : yOf ξ l ≠ 0 := fun h0 ↦ by
      have hpair := congrArg (dualProdEquiv (Fin n → ℝ) K) h0
      rw [(dualProdEquiv (Fin n → ℝ) K).apply_symm_apply, map_zero] at hpair
      exact hl0 (congrArg Prod.snd hpair)
    by_contra hge
    push Not at hge
    have hle : (lcaCharFun μ (yOf ξ l)).re ≤ 1 := lcaCharFun_re_le_one μ _
    have hre1 : (lcaCharFun μ (yOf ξ l)).re = 1 := le_antisymm hle hge
    have hnorm_le : ‖lcaCharFun μ (yOf ξ l)‖ ≤ 1 := norm_lcaCharFun_le_one μ _
    have hsq := Complex.normSq_eq_norm_sq (lcaCharFun μ (yOf ξ l))
    have him0 : (lcaCharFun μ (yOf ξ l)).im = 0 := by
      have h2 : ‖lcaCharFun μ (yOf ξ l)‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (lcaCharFun μ (yOf ξ l))]
      rw [← hsq, Complex.normSq_apply, hre1] at h2
      nlinarith
    exact hne1 (yOf ξ l) hy0 (Complex.ext hre1 him0)
  by_cases hKne : Kset.Nonempty
  · obtain ⟨qmax, hqmax_mem, hqmax_ge⟩ :=
      hKset_comp.exists_isMaxOn hKne hreFun_cont.continuousOn
    let mK : ℝ := reFun qmax
    have hmK_lt : mK < 1 := hre_lt_on_K qmax hqmax_mem
    refine ⟨max c₀ mK, le_max_of_le_left hc₀_nn, max_lt hc₀_lt hmK_lt, fun ξ l hl0 ↦ ?_⟩
    by_cases hmem : (ξ, l) ∈ Kset
    · exact (hqmax_ge hmem).trans (le_max_right c₀ mK)
    · have hout : R < ‖ξ‖ ∨ l ∉ F := by
        by_contra hnot
        push Not at hnot
        exact hmem ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hnot.1,
          Finset.mem_erase.mpr ⟨hl0, hnot.2⟩⟩
      have hlt : ‖lcaCharFun ac (yOf ξ l)‖ < ε := by
        rw [hac_cf ξ l]; exact hRL ξ l hout
      have hdecomp : lcaCharFun μ (yOf ξ l) =
          lcaCharFun ac (yOf ξ l) + lcaCharFun s (yOf ξ l) := by
        conv_lhs => rw [hdec]
        exact lcaCharFun_add_measure ac s (yOf ξ l)
      have hre_le : (lcaCharFun μ (yOf ξ l)).re ≤ c₀ := by
        rw [hdecomp, Complex.add_re]
        have h1 : (lcaCharFun ac (yOf ξ l)).re ≤ ε := (Complex.re_le_norm _).trans hlt.le
        have h2 : (lcaCharFun s (yOf ξ l)).re ≤ s.real Set.univ :=
          (Complex.re_le_norm _).trans (norm_lcaCharFun_le_measureReal_univ s (yOf ξ l))
        dsimp [c₀, ε] at h1 ⊢
        linarith
      exact hre_le.trans (le_max_left c₀ mK)
  · rw [not_nonempty_iff_eq_empty] at hKne
    refine ⟨c₀, hc₀_nn, hc₀_lt, fun ξ l hl0 ↦ ?_⟩
    have hmem : (ξ, l) ∉ Kset := by rw [hKne]; exact notMem_empty _
    have hout : R < ‖ξ‖ ∨ l ∉ F := by
      by_contra hnot
      push Not at hnot
      exact hmem ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hnot.1,
        Finset.mem_erase.mpr ⟨hl0, hnot.2⟩⟩
    have hlt : ‖lcaCharFun ac (yOf ξ l)‖ < ε := by
      rw [hac_cf ξ l]; exact hRL ξ l hout
    have hdecomp : lcaCharFun μ (yOf ξ l) =
        lcaCharFun ac (yOf ξ l) + lcaCharFun s (yOf ξ l) := by
      conv_lhs => rw [hdec]
      exact lcaCharFun_add_measure ac s (yOf ξ l)
    rw [hdecomp, Complex.add_re]
    have h1 : (lcaCharFun ac (yOf ξ l)).re ≤ ε := (Complex.re_le_norm _).trans hlt.le
    have h2 : (lcaCharFun s (yOf ξ l)).re ≤ s.real Set.univ :=
      (Complex.re_le_norm _).trans (norm_lcaCharFun_le_measureReal_univ s (yOf ξ l))
    dsimp [c₀, ε] at h1 ⊢
    linarith

end Papers.arxiv_2304_00417
