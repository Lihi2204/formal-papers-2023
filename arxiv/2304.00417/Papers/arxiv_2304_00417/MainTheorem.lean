module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "On a characterization of
   shifts of Haar distributions on compact open subgroups of a compact Abelian group",
   arXiv:2304.00417v1, https://arxiv.org/abs/2304.00417. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2304_00417.CondSymmetry
public import Papers.arxiv_2304_00417.OddOrderFunctionalEq

import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Characterization of Shifts of Haar Distributions on Compact Abelian Groups

This module formalizes Section 2 (Theorem 2.1, Corollaries 2.7 and 2.8, Proposition 2.9) and
Section 3.1 (Proposition 3.2 and the Remark 3.1 shifted-Haar criterion) of Gennadiy Feldman,
`arXiv:2304.00417v1`, under standard Lean axioms:

1. **Main theorem**:
   `exists_openAddSubgroup_haar_shift_of_charFunFunctionalEq` and
   `exists_openAddSubgroup_haar_shift_of_isSymmetricCondDistrib` prove that if $X$ is a
   second-countable compact Hausdorff Abelian group whose totally disconnected quotient $X / c_X$
   is an odd $p$-adic product $\mathbf{P}_{p > 2}(\Delta_p^{n_p} \times F_p)$,
   $\alpha \in \mathrm{Aut}(X)$ satisfies $I \pm \alpha \in \mathrm{Aut}(X)$, at least one of
   $\mu_1, \mu_2$ has a non-zero absolutely continuous component with respect to $m_X$
   (`HasNonzeroACPart`), and the conditional distribution of $L_2 = \xi_1 + \alpha\xi_2$ given
   $L_1 = \xi_1 + \xi_2$ is symmetric, then $\mu_j = m_G * E_{x_j}$ ($j = 1, 2$) for some
   $\alpha$-invariant compact open subgroup $G \le X$ and $x_1, x_2 \in X$ (and when $X$ is
   nondiscrete, `not_discreteTopology_openAddSubgroup` confirms that $G$ is itself nondiscrete).
2. **Connected groups and finite-dimensional tori**:
   `eq_haarDist_of_connectedSpace` specializes the main theorem to connected compact Abelian groups;
   `mutuallySingular_haarDist_of_torus_isLCAGaussian` deduces that Gaussian distributions on
   $\mathbb{T}^n$ ($n \ge 1$) satisfying the conditional-symmetry hypothesis are mutually singular
   with respect to Haar measure $m_{\mathbb{T}^n}$.
3. **Haar distribution criterion and open-subgroup converse**:
   `isSymmetricCondDistrib_haarDist_iff` proves that conditional symmetry for $m_X$-distributed
   independent variables holds if and only if $X^{(2)} \subseteq (I - \alpha)(X)$;
   `isSymmetricCondDistrib_subgroupHaar_of_isOpen` and
   `isSymmetricCondDistrib_subgroupHaar_conv_dirac_iff` show that for every $\alpha$-invariant
   compact open subgroup $K \le X$ (with $I \pm \alpha \in \mathrm{Aut}(X)$), shifts
   $m_K * E_{x_j}$ satisfy conditional symmetry if and only if $2(x_1 + \alpha x_2) \in K$.

## Main declarations

* `Papers.arxiv_2304_00417.exists_openAddSubgroup_haar_shift_of_charFunFunctionalEq`,
  `Papers.arxiv_2304_00417.exists_openAddSubgroup_haar_shift_of_isSymmetricCondDistrib`,
  `Papers.arxiv_2304_00417.not_discreteTopology_openAddSubgroup`,
  `Papers.arxiv_2304_00417.eq_haarDist_of_connectedSpace`,
  `Papers.arxiv_2304_00417.mutuallySingular_haarDist_of_torus_isLCAGaussian`,
  `Papers.arxiv_2304_00417.not_mutuallySingular_haarDist_torus_zero`,
  `Papers.arxiv_2304_00417.isSymmetricCondDistrib_haarDist_iff`,
  `Papers.arxiv_2304_00417.absolutelyContinuous_subgroupHaar_of_isOpen`,
  `Papers.arxiv_2304_00417.isSymmetricCondDistrib_subgroupHaar_of_isOpen`,
  `Papers.arxiv_2304_00417.isSymmetricCondDistrib_haarDist_of_isTopAut`,
  `Papers.arxiv_2304_00417.isSymmetricCondDistrib_subgroupHaar_conv_dirac_iff`.

## Source correspondence

* `main.tex` (`arXiv:2304.00417v1`):
  * Theorem 2.1 (lines 187–209, proof lines 284–393):
    `exists_openAddSubgroup_haar_shift_of_charFunFunctionalEq`,
    `exists_openAddSubgroup_haar_shift_of_isSymmetricCondDistrib`.
  * Corollary 2.7 (lines 407–410): `eq_haarDist_of_connectedSpace`.
  * Corollary 2.8 (lines 417–421):
    `mutuallySingular_haarDist_of_torus_isLCAGaussian`.
  * Proposition 2.9 (lines 425–447): `isSymmetricCondDistrib_haarDist_iff`.
  * Proposition 3.2 (lines 455–471) & Remark 3.1 (line 473):
    `absolutelyContinuous_subgroupHaar_of_isOpen`,
    `isSymmetricCondDistrib_subgroupHaar_of_isOpen`,
    `isSymmetricCondDistrib_subgroupHaar_conv_dirac_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal MeasureTheory NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2304_00417

/-! ### 1. Open Subgroup Instances, Automorphism Symmetry, Connected Component, and Steinhaus -/

section Helpers

scoped instance instCompactSpaceToAddSubgroupOpenAddSubgroup {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X]
    (G : OpenAddSubgroup X) : CompactSpace G.toAddSubgroup :=
  isCompact_iff_compactSpace.mp G.isClosed.isCompact

/-- Every open subgroup of a nondiscrete topological additive group is nondiscrete. -/
theorem not_discreteTopology_openAddSubgroup {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] (hndisc : ¬ DiscreteTopology X) (G : OpenAddSubgroup X) :
    ¬ DiscreteTopology G := by
  intro hdisc
  apply hndisc
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have h0_open_G : IsOpen ({(0 : G)} : Set G) := isOpen_discrete _
  have himg : ((↑) : G → X) '' ({(0 : G)} : Set G) = ({(0 : X)} : Set X) := by
    ext x; simp
  rw [← himg]
  exact G.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ h0_open_G

private lemma discreteTopology_dualGroup_of_compact (X : Type*) [AddCommGroup X]
    [TopologicalSpace X] [CompactSpace X] :
    DiscreteTopology (DualGroup X) := by
  have _ : CompactSpace (Multiplicative X) := inferInstance
  have _ : DiscreteTopology (PontryaginDual (Multiplicative X)) := inferInstance
  let hHomeo : DualGroup X ≃ₜ PontryaginDual (Multiplicative X) :=
    { toFun := Additive.toMul
      invFun := Additive.ofMul
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_toMul
      continuous_invFun := continuous_ofMul }
  exact hHomeo.discreteTopology_iff.mpr inferInstance

private lemma adjointAut_equiv_id_add {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {α : X ≃ₜ+ X} (hIadd : IsTopAut (fun x : X ↦ x + α x)) (y : DualGroup X) :
    adjointAut hIadd.equiv y = y + adjointAut α y := by
  refine dualGroup_ext fun x ↦ ?_
  rw [charPair_adjointAut, hIadd.equiv_apply, charPair_add_left, charPair_add_right,
    charPair_adjointAut]

private lemma adjointAut_equiv_id_sub {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {α : X ≃ₜ+ X} (hIsub : IsTopAut (fun x : X ↦ x - α x)) (y : DualGroup X) :
    adjointAut hIsub.equiv y = y - adjointAut α y := by
  refine dualGroup_ext fun x ↦ ?_
  rw [charPair_adjointAut, hIsub.equiv_apply, charPair_sub_left, charPair_sub_right,
    charPair_adjointAut]

private lemma isTopAut_id_add_symm {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {α : X ≃ₜ+ X} (hIadd : IsTopAut (fun x : X ↦ x + α x)) :
    IsTopAut (fun x : X ↦ x + α.symm x) := by
  let e : X ≃ₜ+ X := α.symm.trans hIadd.equiv
  refine ⟨e, funext fun x ↦ ?_⟩
  change hIadd.equiv (α.symm x) = x + α.symm x
  rw [hIadd.equiv_apply, α.apply_symm_apply, add_comm]

private lemma isTopAut_id_sub_symm {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] {α : X ≃ₜ+ X} (hIsub : IsTopAut (fun x : X ↦ x - α x)) :
    IsTopAut (fun x : X ↦ x - α.symm x) := by
  let negEquiv : X ≃ₜ+ X :=
    { toFun := Neg.neg, invFun := Neg.neg, left_inv := neg_neg, right_inv := neg_neg,
      map_add' := neg_add, continuous_toFun := continuous_neg, continuous_invFun := continuous_neg }
  let e : X ≃ₜ+ X := (α.symm.trans hIsub.equiv).trans negEquiv
  refine ⟨e, funext fun x ↦ ?_⟩
  change -(hIsub.equiv (α.symm x)) = x - α.symm x
  rw [hIsub.equiv_apply, α.apply_symm_apply, neg_sub]

private lemma charFunFunctionalEq_symm {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] {α : X ≃ₜ+ X} {μ₁ μ₂ : Measure X}
    (heq : CharFunFunctionalEq α μ₁ μ₂) :
    CharFunFunctionalEq α.symm μ₂ μ₁ := by
  intro u v
  have h := heq u ((adjointAut α).symm v)
  have hv_id : adjointAut α ((adjointAut α).symm v) = v := (adjointAut α).apply_symm_apply v
  rw [hv_id, adjointAut_symm] at h
  simpa only [mul_comm] using h

private lemma connectedComponentOfZero_map_aut {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] (α : X ≃ₜ+ X) :
    (AddSubgroup.connectedComponentOfZero X).map α.toAddMonoidHom =
      AddSubgroup.connectedComponentOfZero X := by
  ext x
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    change α z ∈ connectedComponent (0 : X)
    have himg := α.continuous.image_connectedComponent_subset (0 : X)
    have h0 : α.toHomeomorph 0 = 0 := map_zero α
    rw [h0] at himg
    exact himg ⟨z, hz, rfl⟩
  · intro hx
    refine ⟨α.symm x, ?_, α.apply_symm_apply x⟩
    change α.symm x ∈ connectedComponent (0 : X)
    have himg := α.symm.continuous.image_connectedComponent_subset (0 : X)
    have h0 : α.symm.toHomeomorph 0 = 0 := map_zero α.symm
    rw [h0] at himg
    exact himg ⟨x, hx, rfl⟩

private lemma openAddSubgroup_has_connectedComponentOfZero {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] (G : OpenAddSubgroup X) :
    AddSubgroup.connectedComponentOfZero X ≤ G.toAddSubgroup := by
  intro x hx
  have hclopen : IsClopen (G : Set X) := ⟨G.isClosed, G.isOpen⟩
  exact (hclopen.connectedComponent_subset G.zero_mem) hx

private lemma isOddPadicProduct_quotient_connectedComponentOfZero_of_open {X : Type*}
    [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X]
    (hQuot : IsOddPadicProduct (X ⧸ AddSubgroup.connectedComponentOfZero X))
    (G : OpenAddSubgroup X) :
    IsOddPadicProduct (G.toAddSubgroup ⧸ AddSubgroup.connectedComponentOfZero G.toAddSubgroup) := by
  let Gs := G.toAddSubgroup
  let cX := AddSubgroup.connectedComponentOfZero X
  let cG := AddSubgroup.connectedComponentOfZero Gs
  have hcX_closed : IsClosed (cX : Set X) := isClosed_connectedComponent
  have _ : CompactSpace (X ⧸ cX) := inferInstance
  have _ : T1Space (X ⧸ cX) := QuotientAddGroup.t1Space_iff.mpr hcX_closed
  have hcXG : cX ≤ Gs := openAddSubgroup_has_connectedComponentOfZero G
  have hc_sub : ∀ g : Gs, g ∈ cG ↔ g.1 ∈ cX := fun g ↦ by
    change g ∈ connectedComponent (0 : Gs) ↔ g.1 ∈ connectedComponent (0 : X)
    constructor
    · intro hg
      have himg : ((↑) : Gs → X) '' connectedComponent (0 : Gs) ⊆ connectedComponent (0 : X) := by
        simpa using continuous_subtype_val.image_connectedComponent_subset (0 : Gs)
      exact himg ⟨g, hg, rfl⟩
    · intro hg
      have hemb : IsInducing ((↑) : Gs → X) := IsInducing.subtypeVal
      let s : Set Gs := ((↑) : Gs → X) ⁻¹' (cX : Set X)
      have hs_conn : IsPreconnected s := by
        rw [← hemb.isPreconnected_image]
        have himg_eq : ((↑) : Gs → X) '' s = (cX : Set X) := by
          ext x
          exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, hcXG hx⟩, hx, rfl⟩⟩
        rw [himg_eq]
        exact isPreconnected_connectedComponent
      exact hs_conn.subset_connectedComponent (show (0 : Gs) ∈ s from mem_connectedComponent) hg
  let qHom : Gs →+ X ⧸ cX := (QuotientAddGroup.mk' cX).comp Gs.subtype
  have hqHom_cont : Continuous qHom := QuotientAddGroup.continuous_mk.comp continuous_subtype_val
  let K : AddSubgroup (X ⧸ cX) := qHom.range
  have hK_closed : IsClosed (K : Set (X ⧸ cX)) := by
    have heq : (K : Set (X ⧸ cX)) = qHom '' Set.univ := by ext z; simp [K]
    rw [heq]
    exact (isCompact_univ.image hqHom_cont).isClosed
  have hK_odd : IsOddPadicProduct K := IsOddPadicProduct.closedSubgroup hQuot K hK_closed
  have hker_eq : qHom.ker = cG := by
    ext g
    rw [AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk g.1 = (0 : X ⧸ cX) ↔ g ∈ cG
    rw [QuotientAddGroup.eq_zero_iff]
    exact (hc_sub g).symm
  let eAlg : (Gs ⧸ cG) ≃+ K :=
    (QuotientAddGroup.quotientAddEquivOfEq hker_eq.symm).trans
      (QuotientAddGroup.quotientKerEquivRange qHom)
  have heAlg_cont : Continuous eAlg := by
    refine (QuotientAddGroup.isQuotientMap_mk cG).continuous_iff.mpr ?_
    exact hqHom_cont.subtype_mk fun g ↦ ⟨g, rfl⟩
  have _ : CompactSpace (Gs ⧸ cG) := inferInstance
  have _ : T2Space K := inferInstance
  let hHomeo : (Gs ⧸ cG) ≃ₜ K :=
    Continuous.homeoOfEquivCompactToT2 (f := eAlg.toEquiv) heAlg_cont
  let eTop : (Gs ⧸ cG) ≃ₜ+ K :=
    { toAddEquiv := eAlg
      continuous_toFun := hHomeo.continuous
      continuous_invFun := hHomeo.symm.continuous }
  exact isOddPadicProduct_of_equiv eTop hK_odd

private lemma finite_and_le_torsion_charFunOneSubgroup_of_hasNonzeroACPart {X : Type*}
    [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hac : HasNonzeroACPart μ (haarDist X)) :
    Finite (charFunOneSubgroup μ) ∧
      charFunOneSubgroup μ ≤ AddCommGroup.torsion (DualGroup X) := by
  have _ : DiscreteTopology (DualGroup X) := discreteTopology_dualGroup_of_compact X
  have hpos : 0 < haarDist X μ.support := hac.measure_support_pos
  have hnhds : μ.support - μ.support ∈ 𝓝 (0 : X) :=
    MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos (haarDist X) μ.support
      Measure.isClosed_support.measurableSet hpos
  let H₀ : AddSubgroup X := AddSubgroup.closure μ.support
  have hsub : μ.support - μ.support ⊆ (H₀ : Set X) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact H₀.sub_mem (AddSubgroup.subset_closure ha) (AddSubgroup.subset_closure hb)
  have hH₀_open : IsOpen (H₀ : Set X) :=
    AddSubgroup.isOpen_of_mem_nhds H₀ (Filter.mem_of_superset hnhds hsub)
  have hH₀_le : H₀ ≤ annihilatorPrimal (charFunOneSubgroup μ) :=
    (AddSubgroup.closure_le _).mpr (support_subset_annihilatorPrimal_charFunOneSubgroup μ)
  have hE_le : charFunOneSubgroup μ ≤ annihilatorDual H₀ :=
    fun y hy x hx ↦ hH₀_le hx y hy
  have _ : CompactSpace (annihilatorDual H₀) :=
    isCompact_iff_compactSpace.mp (isCompact_annihilatorDual_of_isOpen hH₀_open)
  have _ : DiscreteTopology (annihilatorDual H₀) := inferInstance
  have _ : Finite (annihilatorDual H₀) := finite_of_compact_of_discrete
  have hE_fin : Finite (charFunOneSubgroup μ) :=
    Finite.of_injective (fun y : charFunOneSubgroup μ ↦ (⟨y.1, hE_le y.2⟩ : annihilatorDual H₀))
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  refine ⟨hE_fin, fun y hy ↦ ?_⟩
  let z : annihilatorDual H₀ := ⟨y, hE_le hy⟩
  obtain ⟨n, hn_pos, hnz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite z)
  rw [AddCommGroup.mem_torsion]
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, congrArg Subtype.val hnz⟩

private lemma map_aut_eq_of_finite_of_le {Y : Type*} [AddCommGroup Y] {E : AddSubgroup Y}
    (hfin : Finite E) (φ : Y ≃+ Y) (hle : ∀ y ∈ E, φ y ∈ E) :
    E.map φ.toAddMonoidHom = E := by
  let _ : Finite E := hfin
  let f : E → E := fun y ↦ ⟨φ y.1, hle y.1 y.2⟩
  have hf_inj : Injective f := fun a b h ↦ Subtype.ext (φ.injective (congrArg Subtype.val h))
  have hf_surj : Surjective f := (Finite.injective_iff_bijective.mp hf_inj).2
  ext y
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hle w hw
  · intro hy
    obtain ⟨w, hw⟩ := hf_surj ⟨y, hy⟩
    exact ⟨w.1, w.2, congrArg Subtype.val hw⟩

end Helpers

/-! ### 2. Main Theorem -/

section MainTheorem

private theorem eq_haarDist_of_charFunOneSubgroup_eq_bot {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (α : X ≃ₜ+ X)
    (hQuot : IsOddPadicProduct (X ⧸ AddSubgroup.connectedComponentOfZero X))
    (hIadd : IsTopAut (fun x : X ↦ x + α x))
    (hIsub : IsTopAut (fun x : X ↦ x - α x))
    (ν₁ ν₂ : Measure X) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hac₁ : HasNonzeroACPart ν₁ (haarDist X))
    (hnonneg₁ : ∀ y : DualGroup X, 0 ≤ (lcaCharFun ν₁ y).re ∧ (lcaCharFun ν₁ y).im = 0)
    (hnonneg₂ : ∀ y : DualGroup X, 0 ≤ (lcaCharFun ν₂ y).re ∧ (lcaCharFun ν₂ y).im = 0)
    (hneg₁ : ∀ y : DualGroup X, lcaCharFun ν₁ (-y) = lcaCharFun ν₁ y)
    (heq : CharFunFunctionalEq α ν₁ ν₂)
    (hbot₁ : charFunOneSubgroup ν₁ = ⊥) :
    ν₁ = haarDist X ∧ ν₂ = haarDist X := by
  let cX := AddSubgroup.connectedComponentOfZero X
  have hcX_closed : IsClosed (cX : Set X) := isClosed_connectedComponent
  have _ : CompactSpace (X ⧸ cX) := inferInstance
  have _ : T1Space (X ⧸ cX) := QuotientAddGroup.t1Space_iff.mpr hcX_closed
  have hNoTwoY : ∀ y : DualGroup X, 2 • y = 0 → y = 0 := fun y hy2 ↦ by
    have htors : y ∈ AddCommGroup.torsion (DualGroup X) := by
      rw [AddCommGroup.mem_torsion]
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, hy2⟩
    rw [← annihilatorDual_connectedComponentOfZero_eq_torsion] at htors
    let ψ := (quotientDualEquiv cX hcX_closed).symm ⟨y, htors⟩
    obtain ⟨m, _, hm_odd, hm_kill⟩ := ((isOddPadicProduct_iff_pontryaginDual (X ⧸ cX)).mp hQuot).1 ψ
    have hmy : m • y = 0 := by
      have h1 := congrArg (quotientDualEquiv cX hcX_closed) hm_kill
      rw [map_nsmul, map_zero, (quotientDualEquiv cX hcX_closed).apply_symm_apply] at h1
      exact congrArg Subtype.val h1
    have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm_odd
    exact AddSubgroup.mem_bot.mp (AddSubgroup.mem_of_nsmul_mem_of_coprime (H := ⊥)
      (AddSubgroup.mem_bot.mpr hy2) (AddSubgroup.mem_bot.mpr hmy) hcop)
  let φ_add : DualGroup X ≃ₜ+ DualGroup X := adjointAut hIadd.equiv
  let φ_sub : DualGroup X ≃ₜ+ DualGroup X := adjointAut hIsub.equiv
  have hφ_add_apply : ∀ y : DualGroup X, φ_add y = y + adjointAut α y :=
    adjointAut_equiv_id_add hIadd
  have hφ_sub_apply : ∀ y : DualGroup X, φ_sub y = y - adjointAut α y :=
    adjointAut_equiv_id_sub hIsub
  let f₁ : DualGroup X → ℝ := fun y ↦ (lcaCharFun ν₁ y).re
  let f₂ : DualGroup X → ℝ := fun y ↦ (lcaCharFun ν₂ y).re
  have hmul_re : ∀ a b : DualGroup X,
      (lcaCharFun ν₁ a * lcaCharFun ν₂ b).re = f₁ a * f₂ b := fun a b ↦ by
    rw [Complex.mul_re, (hnonneg₁ a).2, (hnonneg₂ b).2, mul_zero, sub_zero]
  have heq4 : ∀ y : DualGroup X, f₁ (φ_sub y) = f₁ (φ_add y) * f₂ (2 • adjointAut α y) := fun y ↦ by
    have h := congrArg Complex.re (heq (adjointAut α y) (-y))
    rw [hmul_re, hmul_re] at h
    have ha1 : adjointAut α y + (-y) = -(φ_sub y) := by rw [hφ_sub_apply]; abel
    have hb1 : adjointAut α y + adjointAut α (-y) = 0 := by rw [map_neg, add_neg_cancel]
    have ha2 : adjointAut α y - (-y) = φ_add y := by rw [hφ_add_apply]; abel
    have hb2 : adjointAut α y - adjointAut α (-y) = 2 • adjointAut α y := by
      rw [map_neg, sub_neg_eq_add, two_nsmul]
    rw [ha1, hb1, ha2, hb2] at h
    have hf1_neg : f₁ (-(φ_sub y)) = f₁ (φ_sub y) := congrArg Complex.re (hneg₁ (φ_sub y))
    have hf2_zero : f₂ 0 = 1 := by dsimp [f₂]; rw [lcaCharFun_zero_of_prob, Complex.one_re]
    rw [hf1_neg, hf2_zero, mul_one] at h
    exact h
  have heq5 : ∀ y : DualGroup X, f₂ (φ_sub y) = f₁ (2 • y) * f₂ (φ_add y) := fun y ↦ by
    have h := congrArg Complex.re (heq y (-y))
    rw [hmul_re, hmul_re] at h
    have ha1 : y + (-y) = 0 := add_neg_cancel y
    have hb1 : y + adjointAut α (-y) = φ_sub y := by rw [map_neg, hφ_sub_apply, sub_eq_add_neg]
    have ha2 : y - (-y) = 2 • y := by rw [sub_neg_eq_add, two_nsmul]
    have hb2 : y - adjointAut α (-y) = φ_add y := by rw [map_neg, sub_neg_eq_add, hφ_add_apply]
    rw [ha1, hb1, ha2, hb2] at h
    have hf1_zero : f₁ 0 = 1 := by dsimp [f₁]; rw [lcaCharFun_zero_of_prob, Complex.one_re]
    rw [hf1_zero, one_mul] at h
    exact h
  let b : DualGroup X → DualGroup X := fun y ↦ φ_add (φ_sub.symm y)
  let c : DualGroup X → DualGroup X := fun y ↦ 2 • adjointAut α (φ_sub.symm y)
  let d : DualGroup X → DualGroup X := fun y ↦ 2 • φ_sub.symm y
  have heq6 : ∀ y : DualGroup X, f₁ y = f₁ (b y) * f₂ (c y) := fun y ↦ by
    simpa [b, c, φ_sub.apply_symm_apply] using heq4 (φ_sub.symm y)
  have heq7 : ∀ y : DualGroup X, f₂ y = f₁ (d y) * f₂ (b y) := fun y ↦ by
    simpa [b, d, φ_sub.apply_symm_apply] using heq5 (φ_sub.symm y)
  have hb_ne : ∀ {y : DualGroup X}, y ≠ 0 → b y ≠ 0 := fun hy h0 ↦
    hy (φ_sub.symm.map_eq_zero_iff.mp (φ_add.map_eq_zero_iff.mp h0))
  have hc_ne : ∀ {y : DualGroup X}, y ≠ 0 → c y ≠ 0 := fun hy h0 ↦
    hy (φ_sub.symm.map_eq_zero_iff.mp ((adjointAut α).map_eq_zero_iff.mp (hNoTwoY _ h0)))
  have hd_ne : ∀ {y : DualGroup X}, y ≠ 0 → d y ≠ 0 := fun hy h0 ↦
    hy (φ_sub.symm.map_eq_zero_iff.mp (hNoTwoY _ h0))
  have hne1 : ∀ y : DualGroup X, y ≠ 0 → lcaCharFun ν₁ y ≠ 1 := fun y hy h1 ↦
    hy (AddSubgroup.mem_bot.mp (hbot₁ ▸ mem_charFunOneSubgroup.mpr h1))
  obtain ⟨C, hC_nn, hC_lt, hC_bound⟩ := exists_charFun_re_le_of_compactSpace hac₁ hne1
  have hpow_bound : ∀ (n : ℕ) {y : DualGroup X}, y ≠ 0 →
      f₁ y ≤ C ^ (2 ^ n) ∧ f₂ y ≤ C ^ (2 ^ n) := by
    intro n
    induction n with
    | zero =>
      intro y hy
      rw [pow_zero, pow_one]
      refine ⟨hC_bound y hy, ?_⟩
      rw [heq7 y]
      calc f₁ (d y) * f₂ (b y) ≤ C * 1 :=
            mul_le_mul (hC_bound (d y) (hd_ne hy)) (lcaCharFun_re_le_one ν₂ (b y))
              (hnonneg₂ (b y)).1 hC_nn
        _ = C := mul_one C
    | succ n ih =>
      intro y hy
      have hpow_split : C ^ (2 ^ (n + 1)) = C ^ (2 ^ n) * C ^ (2 ^ n) := by
        rw [pow_succ, mul_two, pow_add]
      rw [hpow_split]
      refine ⟨?_, ?_⟩
      · rw [heq6 y]
        exact mul_le_mul (ih (hb_ne hy)).1 (ih (hc_ne hy)).2
          (hnonneg₂ (c y)).1 (pow_nonneg hC_nn _)
      · rw [heq7 y]
        exact mul_le_mul (ih (hd_ne hy)).1 (ih (hb_ne hy)).2
          (hnonneg₂ (b y)).1 (pow_nonneg hC_nn _)
  have htend : Tendsto (fun n : ℕ ↦ C ^ (2 ^ n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hC_nn hC_lt).comp
      (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)
  have hf_zero : ∀ {y : DualGroup X}, y ≠ 0 → lcaCharFun ν₁ y = 0 ∧ lcaCharFun ν₂ y = 0 :=
    fun {y} hy ↦ by
      have hf1_le : f₁ y ≤ 0 := ge_of_tendsto' htend fun n ↦ (hpow_bound n hy).1
      have hf2_le : f₂ y ≤ 0 := ge_of_tendsto' htend fun n ↦ (hpow_bound n hy).2
      have hf1_eq : f₁ y = 0 := le_antisymm hf1_le (hnonneg₁ y).1
      have hf2_eq : f₂ y = 0 := le_antisymm hf2_le (hnonneg₂ y).1
      exact ⟨Complex.ext hf1_eq (hnonneg₁ y).2, Complex.ext hf2_eq (hnonneg₂ y).2⟩
  refine ⟨eq_of_lcaCharFun_eq (funext fun y ↦ ?_), eq_of_lcaCharFun_eq (funext fun y ↦ ?_)⟩
  · by_cases hy : y = 0
    · subst hy; rw [lcaCharFun_zero_of_prob, (lcaCharFun_haarDist X 0).1 rfl]
    · rw [(hf_zero hy).1, (lcaCharFun_haarDist X y).2 hy]
  · by_cases hy : y = 0
    · subst hy; rw [lcaCharFun_zero_of_prob, (lcaCharFun_haarDist X 0).1 rfl]
    · rw [(hf_zero hy).2, (lcaCharFun_haarDist X y).2 hy]

private theorem exists_openAddSubgroup_haar_of_nonneg_symm {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (α : X ≃ₜ+ X)
    (hQuot : IsOddPadicProduct (X ⧸ AddSubgroup.connectedComponentOfZero X))
    (hIadd : IsTopAut (fun x : X ↦ x + α x))
    (hIsub : IsTopAut (fun x : X ↦ x - α x))
    (ν₁ ν₂ : Measure X) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hac₁ : HasNonzeroACPart ν₁ (haarDist X))
    (hnonneg₁ : ∀ y : DualGroup X, 0 ≤ (lcaCharFun ν₁ y).re ∧ (lcaCharFun ν₁ y).im = 0)
    (hnonneg₂ : ∀ y : DualGroup X, 0 ≤ (lcaCharFun ν₂ y).re ∧ (lcaCharFun ν₂ y).im = 0)
    (hneg₁ : ∀ y : DualGroup X, lcaCharFun ν₁ (-y) = lcaCharFun ν₁ y)
    (heq : CharFunFunctionalEq α ν₁ ν₂) :
    ∃ (G : OpenAddSubgroup X),
      ν₁ = subgroupHaar G.toAddSubgroup ∧
      ν₂ = subgroupHaar G.toAddSubgroup ∧
      G.toAddSubgroup.map α.toAddMonoidHom = G.toAddSubgroup := by
  let cX := AddSubgroup.connectedComponentOfZero X
  have hcX_closed : IsClosed (cX : Set X) := isClosed_connectedComponent
  have _ : IsClosed (cX : Set X) := hcX_closed
  have _ : CompactSpace (X ⧸ cX) := inferInstance
  have _ : T1Space (X ⧸ cX) := QuotientAddGroup.t1Space_iff.mpr hcX_closed
  have hcX_α : cX.map α.toAddMonoidHom = cX := connectedComponentOfZero_map_aut α
  have hcX_add : cX.map hIadd.equiv.toAddMonoidHom = cX :=
    connectedComponentOfZero_map_aut hIadd.equiv
  let αQ : (X ⧸ cX) ≃ₜ+ (X ⧸ cX) := quotientAut α cX hcX_α
  have hαQ_add : IsTopAut (fun q : X ⧸ cX ↦ q + αQ q) :=
    isTopAut_id_add_quotientAut hcX_α hIadd hcX_add
  let ν₁Q : Measure (X ⧸ cX) := ν₁.map (QuotientAddGroup.mk' cX)
  let ν₂Q : Measure (X ⧸ cX) := ν₂.map (QuotientAddGroup.mk' cX)
  have hν₁Q_nn : ∀ ψ : DualGroup (X ⧸ cX),
      0 ≤ (lcaCharFun ν₁Q ψ).re ∧ (lcaCharFun ν₁Q ψ).im = 0 := fun ψ ↦ by
    let y := quotientDualEquiv cX hcX_closed ψ
    have hy : lcaCharFun ν₁Q ψ = lcaCharFun ν₁ y.1 := by
      rw [lcaCharFun_map_quotientMk hcX_closed ν₁ y,
        (quotientDualEquiv cX hcX_closed).symm_apply_apply]
    rw [hy]; exact hnonneg₁ y.1
  have hν₂Q_nn : ∀ ψ : DualGroup (X ⧸ cX),
      0 ≤ (lcaCharFun ν₂Q ψ).re ∧ (lcaCharFun ν₂Q ψ).im = 0 := fun ψ ↦ by
    let y := quotientDualEquiv cX hcX_closed ψ
    have hy : lcaCharFun ν₂Q ψ = lcaCharFun ν₂ y.1 := by
      rw [lcaCharFun_map_quotientMk hcX_closed ν₂ y,
        (quotientDualEquiv cX hcX_closed).symm_apply_apply]
    rw [hy]; exact hnonneg₂ y.1
  obtain ⟨hQ_eq, _, hQ_img⟩ := charFun_eq_and_zero_or_one_of_oddProfinite hQuot αQ hαQ_add
    hν₁Q_nn hν₂Q_nn (heq.map_quotientMk hcX_closed hcX_α)
  have hbY_eq : ∀ y ∈ AddCommGroup.torsion (DualGroup X), lcaCharFun ν₁ y = lcaCharFun ν₂ y := by
    intro y hy
    rw [← annihilatorDual_connectedComponentOfZero_eq_torsion] at hy
    rw [lcaCharFun_map_quotientMk hcX_closed ν₁ ⟨y, hy⟩,
      lcaCharFun_map_quotientMk hcX_closed ν₂ ⟨y, hy⟩]
    exact hQ_eq _
  obtain ⟨hE_fin, hE_le_tors⟩ := finite_and_le_torsion_charFunOneSubgroup_of_hasNonzeroACPart hac₁
  let E : AddSubgroup (DualGroup X) := charFunOneSubgroup ν₁
  let _ : Finite E := hE_fin
  have hE_le_E₂ : E ≤ charFunOneSubgroup ν₂ := fun y hy ↦ by
    rw [mem_charFunOneSubgroup, ← hbY_eq y (hE_le_tors hy)]
    exact hy
  have hE_α_mem : ∀ y ∈ E, adjointAut α y ∈ E := by
    intro y hy
    have hy_ann : y ∈ annihilatorDual cX := by
      rw [annihilatorDual_connectedComponentOfZero_eq_torsion]; exact hE_le_tors hy
    let ψ := (quotientDualEquiv cX hcX_closed).symm ⟨y, hy_ann⟩
    have hψ_mem : ψ ∈ {w : DualGroup (X ⧸ cX) | lcaCharFun ν₁Q w = 1 ∧ lcaCharFun ν₂Q w = 1} :=
      ⟨(lcaCharFun_map_quotientMk hcX_closed ν₁ ⟨y, hy_ann⟩).symm.trans hy,
        (lcaCharFun_map_quotientMk hcX_closed ν₂ ⟨y, hy_ann⟩).symm.trans (hE_le_E₂ hy)⟩
    have hadj_ψ : adjointAut αQ ψ ∈
        {w : DualGroup (X ⧸ cX) | lcaCharFun ν₁Q w = 1 ∧ lcaCharFun ν₂Q w = 1} := by
      rw [← hQ_img]; exact ⟨ψ, hψ_mem, rfl⟩
    let z := quotientDualEquiv cX hcX_closed (adjointAut αQ ψ)
    have hz_val : z.1 = adjointAut α y := by
      dsimp [z, αQ, ψ]
      rw [coe_quotientDualEquiv_adjointAut_quotientAut,
        (quotientDualEquiv cX hcX_closed).apply_symm_apply]
    rw [mem_charFunOneSubgroup, ← hz_val, lcaCharFun_map_quotientMk hcX_closed ν₁ z,
      (quotientDualEquiv cX hcX_closed).symm_apply_apply]
    exact hadj_ψ.1
  have hE_α : E.map (adjointAut α).toAddMonoidHom = E :=
    map_aut_eq_of_finite_of_le hE_fin (adjointAut α).toAddEquiv hE_α_mem
  have hE_add : E.map (adjointAut hIadd.equiv).toAddMonoidHom = E :=
    map_aut_eq_of_finite_of_le hE_fin (adjointAut hIadd.equiv).toAddEquiv fun y hy ↦ by
      change adjointAut hIadd.equiv y ∈ E
      rw [adjointAut_equiv_id_add hIadd]
      exact E.add_mem hy (hE_α_mem y hy)
  have hE_sub : E.map (adjointAut hIsub.equiv).toAddMonoidHom = E :=
    map_aut_eq_of_finite_of_le hE_fin (adjointAut hIsub.equiv).toAddEquiv fun y hy ↦ by
      change adjointAut hIsub.equiv y ∈ E
      rw [adjointAut_equiv_id_sub hIsub]
      exact E.sub_mem hy (hE_α_mem y hy)
  have hE_finSet : (E : Set (DualGroup X)).Finite := Set.finite_coe_iff.mp hE_fin
  have hE_closed : IsClosed (E : Set (DualGroup X)) := hE_finSet.isClosed
  have hE_cpt : IsCompact (E : Set (DualGroup X)) := hE_finSet.isCompact
  have hG_closed : IsClosed (annihilatorPrimal E : Set X) := isClosed_annihilatorPrimal E
  have hG_open : IsOpen (annihilatorPrimal E : Set X) :=
    isOpen_annihilatorPrimal_of_isCompact hE_cpt
  let G : OpenAddSubgroup X := ⟨annihilatorPrimal E, hG_open⟩
  let G_sub : AddSubgroup X := G.toAddSubgroup
  have _ : CompactSpace G_sub := isCompact_iff_compactSpace.mp hG_closed.isCompact
  have hG_α : G_sub.map α.toAddMonoidHom = G_sub :=
    (map_aut_annihilatorPrimal_eq_iff hE_closed α).mpr hE_α
  have hG_add : G_sub.map hIadd.equiv.toAddMonoidHom = G_sub :=
    (map_aut_annihilatorPrimal_eq_iff hE_closed hIadd.equiv).mpr hE_add
  have hG_sub : G_sub.map hIsub.equiv.toAddMonoidHom = G_sub :=
    (map_aut_annihilatorPrimal_eq_iff hE_closed hIsub.equiv).mpr hE_sub
  let αG : G_sub ≃ₜ+ G_sub := restrictAut α G_sub hG_α
  have hIadd_G : IsTopAut (fun g : G_sub ↦ g + αG g) :=
    isTopAut_id_add_restrictAut hG_α hIadd hG_add
  have hIsub_G : IsTopAut (fun g : G_sub ↦ g - αG g) :=
    isTopAut_id_sub_restrictAut hG_α hIsub hG_sub
  have hsupp₁ : ν₁ (G_sub : Set X)ᶜ = 0 := measure_compl_annihilatorPrimal_charFunOneSubgroup ν₁
  have hsupp₂ : ν₂ (G_sub : Set X)ᶜ = 0 := by
    have hle_G : annihilatorPrimal (charFunOneSubgroup ν₂) ≤ G_sub :=
      annihilatorPrimal_antitone hE_le_E₂
    exact measure_mono_null (compl_subset_compl.mpr hle_G)
      (measure_compl_annihilatorPrimal_charFunOneSubgroup ν₂)
  let ν₁G : Measure G_sub := ν₁.comap ((↑) : G_sub → X)
  let ν₂G : Measure G_sub := ν₂.comap ((↑) : G_sub → X)
  have _ : IsProbabilityMeasure ν₁G := isProbabilityMeasure_comap_subtype hG_closed hsupp₁
  have _ : IsProbabilityMeasure ν₂G := isProbabilityMeasure_comap_subtype hG_closed hsupp₂
  have hac₁_G_comap : HasNonzeroACPart ν₁G ((haarDist X).comap ((↑) : G → X)) :=
    HasNonzeroACPart.comap_openAddSubgroup G hsupp₁ hac₁
  have _ : ((haarDist X).comap ((↑) : G_sub → X)).IsAddHaarMeasure :=
    OpenAddSubgroup.instIsAddHaarMeasureComap (haarDist X) G
  have hac₁_G : HasNonzeroACPart ν₁G (haarDist G_sub) :=
    (hasNonzeroACPart_iff_of_isAddHaarMeasure ν₁G
      ((haarDist X).comap ((↑) : G_sub → X)) (haarDist G_sub)).mp hac₁_G_comap
  have hnn₁_G : ∀ ψ : DualGroup G_sub, 0 ≤ (lcaCharFun ν₁G ψ).re ∧ (lcaCharFun ν₁G ψ).im = 0 :=
    fun ψ ↦ by
      obtain ⟨y, hy⟩ := exists_charPair_extension_of_isClosed hG_closed ψ
      rw [lcaCharFun_comap_of_extension hG_closed hsupp₁ hy]
      exact hnonneg₁ y
  have hnn₂_G : ∀ ψ : DualGroup G_sub, 0 ≤ (lcaCharFun ν₂G ψ).re ∧ (lcaCharFun ν₂G ψ).im = 0 :=
    fun ψ ↦ by
      obtain ⟨y, hy⟩ := exists_charPair_extension_of_isClosed hG_closed ψ
      rw [lcaCharFun_comap_of_extension hG_closed hsupp₂ hy]
      exact hnonneg₂ y
  have hneg₁_G : ∀ ψ : DualGroup G_sub, lcaCharFun ν₁G (-ψ) = lcaCharFun ν₁G ψ := fun ψ ↦ by
    obtain ⟨y, hy⟩ := exists_charPair_extension_of_isClosed hG_closed ψ
    have hny : ∀ g : G_sub, charPair g.1 (-y) = charPair g (-ψ) := fun g ↦ by
      rw [charPair_neg_right, charPair_neg_right, hy g]
    rw [lcaCharFun_comap_of_extension hG_closed hsupp₁ hny,
      lcaCharFun_comap_of_extension hG_closed hsupp₁ hy, hneg₁ y]
  have heq_G : CharFunFunctionalEq αG ν₁G ν₂G := heq.comap_of_isClosed hG_closed hG_α hsupp₁ hsupp₂
  have hbot₁_G : charFunOneSubgroup ν₁G = ⊥ := charFunOneSubgroup_comap_eq_bot ν₁
  have hQuot_G : IsOddPadicProduct (G_sub ⧸ AddSubgroup.connectedComponentOfZero G_sub) :=
    isOddPadicProduct_quotient_connectedComponentOfZero_of_open hQuot G
  obtain ⟨hν₁G_eq, hν₂G_eq⟩ := eq_haarDist_of_charFunOneSubgroup_eq_bot αG hQuot_G hIadd_G hIsub_G
    ν₁G ν₂G hac₁_G hnn₁_G hnn₂_G hneg₁_G heq_G hbot₁_G
  refine ⟨G, ?_, ?_, hG_α⟩
  · calc ν₁ = ν₁G.map ((↑) : G_sub → X) := (map_subtype_comap_of_isClosed hG_closed hsupp₁).symm
      _ = (haarDist G_sub).map G_sub.subtype := by rw [hν₁G_eq]; rfl
      _ = subgroupHaar G_sub := subgroupHaar_def G_sub |>.symm
  · calc ν₂ = ν₂G.map ((↑) : G_sub → X) := (map_subtype_comap_of_isClosed hG_closed hsupp₂).symm
      _ = (haarDist G_sub).map G_sub.subtype := by rw [hν₂G_eq]; rfl
      _ = subgroupHaar G_sub := subgroupHaar_def G_sub |>.symm

private theorem exists_openAddSubgroup_haar_shift_of_hasNonzeroACPart_left {X : Type*}
    [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (α : X ≃ₜ+ X)
    (hQuot : IsOddPadicProduct (X ⧸ AddSubgroup.connectedComponentOfZero X))
    (hIadd : IsTopAut (fun x : X ↦ x + α x))
    (hIsub : IsTopAut (fun x : X ↦ x - α x))
    (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hac₁ : HasNonzeroACPart μ₁ (haarDist X))
    (heq : CharFunFunctionalEq α μ₁ μ₂) :
    ∃ (G : OpenAddSubgroup X) (x₁ x₂ : X),
      μ₁ = subgroupHaar G.toAddSubgroup ∗ Measure.dirac x₁ ∧
      μ₂ = subgroupHaar G.toAddSubgroup ∗ Measure.dirac x₂ ∧
      G.toAddSubgroup.map α.toAddMonoidHom = G.toAddSubgroup := by
  let ν₁ := symmetrizeMeasure μ₁
  let ν₂ := symmetrizeMeasure μ₂
  have hnn₁ : ∀ y : DualGroup X, 0 ≤ (lcaCharFun ν₁ y).re ∧ (lcaCharFun ν₁ y).im = 0 := fun y ↦ by
    dsimp [ν₁]; rw [lcaCharFun_symmetrizeMeasure]; exact ⟨sq_nonneg _, Complex.ofReal_im _⟩
  have hnn₂ : ∀ y : DualGroup X, 0 ≤ (lcaCharFun ν₂ y).re ∧ (lcaCharFun ν₂ y).im = 0 := fun y ↦ by
    dsimp [ν₂]; rw [lcaCharFun_symmetrizeMeasure]; exact ⟨sq_nonneg _, Complex.ofReal_im _⟩
  obtain ⟨G, hν₁, hν₂, hG_α⟩ := exists_openAddSubgroup_haar_of_nonneg_symm α hQuot hIadd hIsub
    ν₁ ν₂ hac₁.symmetrizeMeasure hnn₁ hnn₂ (lcaCharFun_symmetrizeMeasure_neg μ₁)
    heq.symmetrizeMeasure
  obtain ⟨x₁, hx₁⟩ := exists_eq_subgroupHaar_conv_dirac G.toAddSubgroup μ₁ hν₁
  obtain ⟨x₂, hx₂⟩ := exists_eq_subgroupHaar_conv_dirac G.toAddSubgroup μ₂ hν₂
  exact ⟨G, x₁, x₂, hx₁, hx₂, hG_α⟩

/-- Measure-level characterization of shifted subgroup Haar distributions: if $X$ is a
second-countable compact Hausdorff Abelian group whose totally disconnected quotient $X / c_X$ is
an odd $p$-adic product $\mathbf{P}_{p > 2}(\Delta_p^{n_p} \times F_p)$,
$\alpha \in \mathrm{Aut}(X)$ satisfies $I \pm \alpha \in \mathrm{Aut}(X)$, at least one of the
probability distributions $\mu_1, \mu_2$ has a non-zero absolutely continuous component with
respect to $m_X$, and `CharFunFunctionalEq α μ₁ μ₂` holds, then $\mu_j = m_G * E_{x_j}$
($j = 1, 2$) for some $\alpha$-invariant compact open subgroup $G \le X$ and $x_1, x_2 \in X$. -/
theorem exists_openAddSubgroup_haar_shift_of_charFunFunctionalEq {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (α : X ≃ₜ+ X)
    (hQuot : IsOddPadicProduct (X ⧸ AddSubgroup.connectedComponentOfZero X))
    (hIadd : IsTopAut (fun x : X ↦ x + α x))
    (hIsub : IsTopAut (fun x : X ↦ x - α x))
    (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hac : HasNonzeroACPart μ₁ (haarDist X) ∨ HasNonzeroACPart μ₂ (haarDist X))
    (heq : CharFunFunctionalEq α μ₁ μ₂) :
    ∃ (G : OpenAddSubgroup X) (x₁ x₂ : X),
      μ₁ = subgroupHaar G.toAddSubgroup ∗ Measure.dirac x₁ ∧
      μ₂ = subgroupHaar G.toAddSubgroup ∗ Measure.dirac x₂ ∧
      G.toAddSubgroup.map α.toAddMonoidHom = G.toAddSubgroup := by
  rcases hac with hac₁ | hac₂
  · exact exists_openAddSubgroup_haar_shift_of_hasNonzeroACPart_left α hQuot hIadd hIsub μ₁ μ₂
      hac₁ heq
  · obtain ⟨G, x₂, x₁, hx₂, hx₁, hG_symm⟩ :=
      exists_openAddSubgroup_haar_shift_of_hasNonzeroACPart_left α.symm hQuot
        (isTopAut_id_add_symm hIadd) (isTopAut_id_sub_symm hIsub) μ₂ μ₁ hac₂
        (charFunFunctionalEq_symm heq)
    have hG_α : G.toAddSubgroup.map α.toAddMonoidHom = G.toAddSubgroup :=
      map_symm_eq_of_map_eq hG_symm
    exact ⟨G, x₁, x₂, hx₁, hx₂, hG_α⟩

/-- Characterization of shifts of Haar distributions on compact open subgroups of a compact Abelian
group: let $X$ be a nondiscrete second-countable compact Hausdorff Abelian group,
$\alpha \in \mathrm{Aut}(X)$ a topological automorphism with $I \pm \alpha \in \mathrm{Aut}(X)$, and
$\xi_1, \xi_2$ independent $X$-valued random variables whose quotient group $X / c_X$ is
topologically isomorphic to an odd $p$-adic product $\mathbf{P}_{p > 2}(\Delta_p^{n_p} \times F_p)$
and such that at least one of the distributions $\mu_j = P \circ \xi_j^{-1}$ has a non-zero
absolutely continuous component with respect to $m_X$. If the conditional distribution of
$L_2 = \xi_1 + \alpha\xi_2$ given $L_1 = \xi_1 + \xi_2$ is symmetric, then
$\mu_j = m_G * E_{x_j}$ ($j = 1, 2$) for some compact open subgroup $G \le X$ with $\alpha(G) = G$
and elements $x_1, x_2 \in X$. -/
theorem exists_openAddSubgroup_haar_shift_of_isSymmetricCondDistrib {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (hX_nd : ¬ DiscreteTopology X)
    (α : X ≃ₜ+ X)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → X} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) (hindep : IndepFun ξ₁ ξ₂ P)
    (hQuot : IsOddPadicProduct (X ⧸ AddSubgroup.connectedComponentOfZero X))
    (hIadd : IsTopAut (fun x : X ↦ x + α x))
    (hIsub : IsTopAut (fun x : X ↦ x - α x))
    (hac : HasNonzeroACPart (P.map ξ₁) (haarDist X) ∨ HasNonzeroACPart (P.map ξ₂) (haarDist X))
    (hsym : IsSymmetricCondDistrib (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ (G : OpenAddSubgroup X) (x₁ x₂ : X),
      P.map ξ₁ = subgroupHaar G.toAddSubgroup ∗ Measure.dirac x₁ ∧
      P.map ξ₂ = subgroupHaar G.toAddSubgroup ∗ Measure.dirac x₂ ∧
      G.toAddSubgroup.map α.toAddMonoidHom = G.toAddSubgroup ∧
      ¬ DiscreteTopology G := by
  have _ : IsProbabilityMeasure (P.map ξ₁) :=
    (Measure.isProbabilityMeasure_map_iff hξ₁.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map ξ₂) :=
    (Measure.isProbabilityMeasure_map_iff hξ₂.aemeasurable).mpr inferInstance
  have heq : CharFunFunctionalEq α (P.map ξ₁) (P.map ξ₂) :=
    (isSymmetricCondDistrib_linearForms_iff_charFunFunctionalEq α P hξ₁ hξ₂ hindep).mp hsym
  obtain ⟨G, x₁, x₂, hx₁, hx₂, hG_α⟩ :=
    exists_openAddSubgroup_haar_shift_of_charFunFunctionalEq α hQuot hIadd hIsub
      (P.map ξ₁) (P.map ξ₂) hac heq
  exact ⟨G, x₁, x₂, hx₁, hx₂, hG_α, not_discreteTopology_openAddSubgroup hX_nd G⟩

end MainTheorem

/-! ### 3. Corollaries on Connected Compact Groups and Tori -/

section ConnectedAndTorusCorollaries

private lemma openAddSubgroup_eq_top_of_connectedSpace {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ConnectedSpace X] (G : OpenAddSubgroup X) :
    G.toAddSubgroup = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hclopen : IsClopen (G : Set X) := ⟨G.isClosed, G.isOpen⟩
  have huniv := hclopen.eq_univ ⟨0, G.zero_mem⟩
  exact SetLike.mem_coe.mp (huniv ▸ Set.mem_univ x)

private lemma subgroupHaar_openAddSubgroup_conv_dirac_of_connectedSpace {X : Type*}
    [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X]
    [ConnectedSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (G : OpenAddSubgroup X) (x : X) :
    subgroupHaar G.toAddSubgroup ∗ Measure.dirac x = haarDist X := by
  have hG_top : G.toAddSubgroup = ⊤ := openAddSubgroup_eq_top_of_connectedSpace G
  have hann : annihilatorDual G.toAddSubgroup = ⊥ := by rw [hG_top, annihilatorDual_top]
  refine eq_of_lcaCharFun_eq (funext fun y ↦ ?_)
  rw [lcaCharFun_conv, lcaCharFun_dirac]
  by_cases hy : y = 0
  · subst hy
    have hmem : (0 : DualGroup X) ∈ annihilatorDual G.toAddSubgroup :=
      (annihilatorDual G.toAddSubgroup).zero_mem
    rw [(lcaCharFun_subgroupHaar G.toAddSubgroup 0).1 hmem,
      (lcaCharFun_haarDist X 0).1 rfl, charPair_zero_right, Circle.coe_one, mul_one]
  · have hnot : y ∉ annihilatorDual G.toAddSubgroup := by
      rw [hann, AddSubgroup.mem_bot]; exact hy
    rw [(lcaCharFun_subgroupHaar G.toAddSubgroup y).2 hnot,
      (lcaCharFun_haarDist X y).2 hy, zero_mul]

/-- Characterization of the Haar distribution on a connected compact Abelian group: let $X$ be a
second-countable compact connected Hausdorff Abelian group, $\alpha \in \mathrm{Aut}(X)$ satisfy
$I \pm \alpha \in \mathrm{Aut}(X)$, and $\xi_1, \xi_2$ be independent $X$-valued random variables
at least one of whose distributions has a non-zero absolutely continuous component with respect to
$m_X$. If the conditional distribution of $L_2 = \xi_1 + \alpha\xi_2$ given $L_1 = \xi_1 + \xi_2$
is symmetric, then $P \circ \xi_1^{-1} = P \circ \xi_2^{-1} = m_X$. -/
theorem eq_haarDist_of_connectedSpace {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [CompactSpace X] [ConnectedSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (α : X ≃ₜ+ X)
    (hIadd : IsTopAut (fun x : X ↦ x + α x))
    (hIsub : IsTopAut (fun x : X ↦ x - α x))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → X} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) (hindep : IndepFun ξ₁ ξ₂ P)
    (hac : HasNonzeroACPart (P.map ξ₁) (haarDist X) ∨ HasNonzeroACPart (P.map ξ₂) (haarDist X))
    (hsym : IsSymmetricCondDistrib (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    P.map ξ₁ = haarDist X ∧ P.map ξ₂ = haarDist X := by
  have hc_top : AddSubgroup.connectedComponentOfZero X = ⊤ := by
    ext x
    change x ∈ connectedComponent (0 : X) ↔ x ∈ (⊤ : AddSubgroup X)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    simp
  have _ : Subsingleton (X ⧸ AddSubgroup.connectedComponentOfZero X) := by
    refine ⟨fun q₁ q₂ ↦ ?_⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    exact QuotientAddGroup.eq.mpr (by rw [hc_top]; trivial)
  have hQuot : IsOddPadicProduct (X ⧸ AddSubgroup.connectedComponentOfZero X) :=
    isOddPadicProduct_of_subsingleton
  have _ : IsProbabilityMeasure (P.map ξ₁) :=
    (Measure.isProbabilityMeasure_map_iff hξ₁.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map ξ₂) :=
    (Measure.isProbabilityMeasure_map_iff hξ₂.aemeasurable).mpr inferInstance
  have heq : CharFunFunctionalEq α (P.map ξ₁) (P.map ξ₂) :=
    (isSymmetricCondDistrib_linearForms_iff_charFunFunctionalEq α P hξ₁ hξ₂ hindep).mp hsym
  obtain ⟨G, x₁, x₂, h₁, h₂, _⟩ :=
    exists_openAddSubgroup_haar_shift_of_charFunFunctionalEq α hQuot hIadd hIsub
      (P.map ξ₁) (P.map ξ₂) hac heq
  rw [h₁, h₂, subgroupHaar_openAddSubgroup_conv_dirac_of_connectedSpace G x₁,
    subgroupHaar_openAddSubgroup_conv_dirac_of_connectedSpace G x₂]
  exact ⟨rfl, rfl⟩

/-- Singularity of Gaussian distributions on the $n$-dimensional torus $\mathbb{T}^n$ ($n \ge 1$)
under conditional symmetry: if $\alpha \in \mathrm{Aut}(\mathbb{T}^n)$ satisfies
$I \pm \alpha \in \mathrm{Aut}(\mathbb{T}^n)$ and $\xi_1, \xi_2$ are independent
$\mathbb{T}^n$-valued random variables having Gaussian distributions $\gamma_1, \gamma_2$ such
that the conditional distribution of $L_2 = \xi_1 + \alpha\xi_2$ given $L_1 = \xi_1 + \xi_2$ is
symmetric, then $\gamma_1$ and $\gamma_2$ are mutually singular with respect to
$m_{\mathbb{T}^n}$. -/
theorem mutuallySingular_haarDist_of_torus_isLCAGaussian {n : ℕ} (hn : 0 < n)
    (α : (Fin n → AddCircle (1 : ℝ)) ≃ₜ+ (Fin n → AddCircle (1 : ℝ)))
    (hIadd : IsTopAut (fun x : Fin n → AddCircle (1 : ℝ) ↦ x + α x))
    (hIsub : IsTopAut (fun x : Fin n → AddCircle (1 : ℝ) ↦ x - α x))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → Fin n → AddCircle (1 : ℝ)}
    (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) (hindep : IndepFun ξ₁ ξ₂ P)
    (hγ₁ : IsLCAGaussian (P.map ξ₁)) (hγ₂ : IsLCAGaussian (P.map ξ₂))
    (hsym : IsSymmetricCondDistrib (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    (P.map ξ₁) ⟂ₘ haarDist (Fin n → AddCircle (1 : ℝ)) ∧
      (P.map ξ₂) ⟂ₘ haarDist (Fin n → AddCircle (1 : ℝ)) := by
  let T := Fin n → AddCircle (1 : ℝ)
  have _ : SecondCountableTopology (AddCircle (1 : ℝ)) :=
    Topology.IsOpenQuotientMap.secondCountableTopology
      ⟨QuotientAddGroup.mk_surjective, QuotientAddGroup.continuous_mk,
        QuotientAddGroup.isOpenMap_coe⟩
  have half_ne : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
    rw [ne_eq, AddCircle.coe_eq_zero_iff]
    rintro ⟨k, hk⟩
    rw [zsmul_one] at hk
    have h2 : (2 : ℝ) * (k : ℝ) = 1 := by linarith
    have hint : (2 : ℤ) * k = 1 := by exact_mod_cast h2
    omega
  let x₀ : T := Pi.single ⟨0, hn⟩ ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ half_ne (by
    have h := congrFun h0 ⟨0, hn⟩
    rw [Pi.zero_apply] at h
    simpa [x₀] using h)
  obtain ⟨y₀, hy₀_pair⟩ := exists_charPair_ne_one_of_ne_zero hx₀
  have hy₀ : y₀ ≠ 0 := fun h0 ↦ hy₀_pair (by rw [h0, charPair_zero_right])
  have hnot_haar : ∀ {γ : Measure T}, IsLCAGaussian γ → γ ≠ haarDist T := by
    rintro γ ⟨_, x, φ, _, _, _, hcf⟩ heq
    have h1 := hcf y₀
    rw [heq, (lcaCharFun_haarDist T y₀).2 hy₀] at h1
    have hnorm := congrArg norm h1
    rw [norm_zero, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le] at hnorm
    exact (Real.exp_pos (-φ y₀)).ne' hnorm.symm
  refine ⟨by_contra fun hnot₁ ↦ hnot_haar hγ₁ ?_, by_contra fun hnot₂ ↦ hnot_haar hγ₂ ?_⟩
  · exact (eq_haarDist_of_connectedSpace α hIadd hIsub P hξ₁ hξ₂ hindep (Or.inl hnot₁) hsym).1
  · exact (eq_haarDist_of_connectedSpace α hIadd hIsub P hξ₁ hξ₂ hindep (Or.inr hnot₂) hsym).2

/-- Necessity of `0 < n` in `mutuallySingular_haarDist_of_torus_isLCAGaussian`: for $n = 0$,
$\mathbb{T}^0$ is a discrete singleton group on which the unique probability measure is both
Gaussian and equal to $m_{\mathbb{T}^0}$, hence not singular with respect to $m_{\mathbb{T}^0}$. -/
theorem not_mutuallySingular_haarDist_torus_zero :
    let T := Fin 0 → AddCircle (1 : ℝ)
    let α : T ≃ₜ+ T := ContinuousAddEquiv.refl T
    let P : Measure T := Measure.dirac 0
    IsTopAut (fun x : T ↦ x + α x) ∧
      IsTopAut (fun x : T ↦ x - α x) ∧
      IndepFun (id : T → T) id P ∧
      IsLCAGaussian (P.map id) ∧
      IsSymmetricCondDistrib (fun ω ↦ ω + α ω) (fun ω ↦ ω + ω) P ∧
      ¬ (P.map id ⟂ₘ haarDist T) := by
  intro T α P
  have hadd : (fun x : T ↦ x + α x) = (α : T → T) := funext fun _ ↦ Subsingleton.elim _ _
  have hsub : (fun x : T ↦ x - α x) = (α : T → T) := funext fun _ ↦ Subsingleton.elim _ _
  have hindep : IndepFun (id : T → T) id P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    rcases Set.eq_empty_or_nonempty s with rfl | hs
    · simp
    · rcases Set.eq_empty_or_nonempty t with rfl | ht
      · simp
      · have hs_univ : s = Set.univ := Set.ext fun x ↦
          ⟨fun _ ↦ trivial, fun _ ↦ hs.elim fun y hy ↦ Subsingleton.elim x y ▸ hy⟩
        have ht_univ : t = Set.univ := Set.ext fun x ↦
          ⟨fun _ ↦ trivial, fun _ ↦ ht.elim fun y hy ↦ Subsingleton.elim x y ▸ hy⟩
        simp [hs_univ, ht_univ]
  have hmap : P.map id = Measure.dirac (0 : T) := by simp [P]
  have hhaar : haarDist T = Measure.dirac (0 : T) := by
    refine eq_of_lcaCharFun_eq (funext fun y ↦ ?_)
    have hy : y = 0 := dualGroup_ext fun x ↦ by
      rw [Subsingleton.elim x 0, charPair_zero_left, charPair_zero_left]
    subst hy
    rw [(lcaCharFun_haarDist T 0).1 rfl, lcaCharFun_zero_of_prob]
  have hsym : IsSymmetricCondDistrib (fun ω ↦ ω + α ω) (fun ω ↦ ω + ω) P := by
    have _ : SecondCountableTopology T := inferInstance
    change IsSymmetricCondDistrib (fun ω ↦ id ω + α (id ω)) (fun ω ↦ id ω + id ω) P
    rw [isSymmetricCondDistrib_linearForms_iff α P measurable_id measurable_id hindep]
    intro u v
    have hu : u = 0 := dualGroup_ext fun x ↦ by
      rw [Subsingleton.elim x 0, charPair_zero_left, charPair_zero_left]
    have hv : v = 0 := dualGroup_ext fun x ↦ by
      rw [Subsingleton.elim x 0, charPair_zero_left, charPair_zero_left]
    subst hu hv
    simp
  refine ⟨⟨α, hadd.symm⟩, ⟨α, hsub.symm⟩, hindep, hmap ▸ isLCAGaussian_dirac 0, hsym, ?_⟩
  rw [hmap, hhaar, Measure.MutuallySingular.self_iff]
  exact IsProbabilityMeasure.ne_zero (Measure.dirac 0)

end ConnectedAndTorusCorollaries

/-! ### 4. Conditional Symmetry Criterion for Haar Distribution -/

section HaarCriterion

/-- For a second-countable compact Hausdorff Abelian group $X$, $\alpha \in \mathrm{Aut}(X)$, and
independent identically distributed $X$-valued random variables $\xi_1, \xi_2$ with distribution
$m_X$, the conditional distribution of $L_2 = \xi_1 + \alpha\xi_2$ given $L_1 = \xi_1 + \xi_2$ is
symmetric if and only if $X^{(2)} = \{2x : x \in X\} \subseteq (I - \alpha)(X)$. -/
theorem isSymmetricCondDistrib_haarDist_iff {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (α : X ≃ₜ+ X)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → X} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) (hindep : IndepFun ξ₁ ξ₂ P)
    (hlaw₁ : P.map ξ₁ = haarDist X) (hlaw₂ : P.map ξ₂ = haarDist X) :
    IsSymmetricCondDistrib (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P ↔
      {z : X | ∃ x : X, z = 2 • x} ⊆ Set.range (fun x : X ↦ x - α x) := by
  classical
  have hprod : ∀ a b : DualGroup X,
      lcaCharFun (haarDist X) a * lcaCharFun (haarDist X) b =
        if a = 0 ∧ b = 0 then (1 : ℂ) else 0 := fun a b ↦ by
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · simp [ha, hb, (lcaCharFun_haarDist X 0).1 rfl]
      · simp [ha, hb, (lcaCharFun_haarDist X b).2 hb]
    · simp [ha, (lcaCharFun_haarDist X a).2 ha]
  have hker_iff :
      IsSymmetricCondDistrib (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P ↔
        ∀ v : DualGroup X, v - adjointAut α v = 0 → 2 • v = 0 := by
    rw [isSymmetricCondDistrib_linearForms_iff α P hξ₁ hξ₂ hindep, hlaw₁, hlaw₂]
    refine ⟨fun h v hv ↦ ?_, fun h u v ↦ ?_⟩
    · specialize h v v
      rw [hprod, hprod] at h
      have hrhs : v - v = 0 ∧ v - adjointAut α v = 0 := ⟨sub_self v, hv⟩
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc hrhs).elim] at h
      by_contra h2v
      have hlhs : ¬ (v + v = 0 ∧ v + adjointAut α v = 0) := by
        rintro ⟨hvv, -⟩; exact h2v (by rwa [two_nsmul])
      rw [ite_eq_right_iff.mpr fun hc ↦ (hlhs hc).elim] at h
      exact zero_ne_one h
    · rw [hprod, hprod]
      have hiff : (u + v = 0 ∧ u + adjointAut α v = 0) ↔
          (u - v = 0 ∧ u - adjointAut α v = 0) := by
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
        · have hv_ker : v - adjointAut α v = 0 := by
            calc v - adjointAut α v = (u + v) - (u + adjointAut α v) := by abel
              _ = 0 := by rw [h1, h2, sub_zero]
          have hv2 : v + v = 0 := by rw [← two_nsmul]; exact h v hv_ker
          have huv : u - v = 0 := by
            calc u - v = (u + v) - (v + v) := by abel
              _ = 0 := by rw [h1, hv2, sub_zero]
          exact ⟨huv, by calc u - adjointAut α v = (u - v) + (v - adjointAut α v) := by abel
            _ = 0 := by rw [huv, hv_ker, add_zero]⟩
        · have hv_ker : v - adjointAut α v = 0 := by
            calc v - adjointAut α v = (u - adjointAut α v) - (u - v) := by abel
              _ = 0 := by rw [h2, h1, sub_zero]
          have hv2 : v + v = 0 := by rw [← two_nsmul]; exact h v hv_ker
          have huv : u + v = 0 := by
            calc u + v = (u - v) + (v + v) := by abel
              _ = 0 := by rw [h1, hv2, add_zero]
          exact ⟨huv, by calc u + adjointAut α v = (u + v) - (v - adjointAut α v) := by abel
            _ = 0 := by rw [huv, hv_ker, sub_zero]⟩
      by_cases hl : u + v = 0 ∧ u + adjointAut α v = 0
      · simp [hl, hiff.mp hl]
      · simp [hl, mt hiff.mpr hl]
  let Kneg : AddSubgroup X := (AddMonoidHom.id X - α.toAddMonoidHom).range
  have hKneg_coe : (Kneg : Set X) = Set.range (fun x : X ↦ x - α x) := rfl
  have hKneg_closed : IsClosed (Kneg : Set X) := by
    rw [hKneg_coe]
    exact (isCompact_range (continuous_id.sub α.continuous)).isClosed
  have hann_Kneg : ∀ v : DualGroup X, v ∈ annihilatorDual Kneg ↔ v - adjointAut α v = 0 := by
    intro v
    rw [mem_annihilatorDual]
    constructor
    · intro hv
      refine dualGroup_ext fun x ↦ ?_
      rw [charPair_zero_right, charPair_sub_right, charPair_adjointAut, ← charPair_sub_left]
      exact hv (x - α x) ⟨x, rfl⟩
    · rintro hv _ ⟨x, rfl⟩
      change charPair (x - α x) v = 1
      rw [charPair_sub_left, ← charPair_adjointAut, ← charPair_sub_right, hv, charPair_zero_right]
  rw [hker_iff]
  constructor
  · rintro hker _ ⟨x, rfl⟩
    rw [← hKneg_coe]
    change 2 • x ∈ Kneg
    rw [← annihilatorPrimal_annihilatorDual hKneg_closed, mem_annihilatorPrimal]
    intro v hv
    rw [charPair_nsmul_left, ← charPair_nsmul_right, hker v ((hann_Kneg v).mp hv),
      charPair_zero_right]
  · intro hsub v hv
    refine dualGroup_ext fun x ↦ ?_
    obtain ⟨w, hw⟩ := hsub ⟨x, rfl⟩
    rw [charPair_zero_right, charPair_nsmul_right, ← charPair_nsmul_left, ← hw,
      charPair_sub_left, ← charPair_adjointAut, ← charPair_sub_right, hv, charPair_zero_right]

end HaarCriterion

/-! ### 5. Compact Open Subgroup Converse and Shifted-Haar Criterion -/

section OpenSubgroupConverse

/-- When $K \le X$ is an open subgroup of a second-countable compact Hausdorff Abelian group $X$,
the subgroup Haar distribution $m_K$ is absolutely continuous with respect to $m_X$. -/
theorem absolutelyContinuous_subgroupHaar_of_isOpen {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (K : AddSubgroup X) [CompactSpace K] (hK_open : IsOpen (K : Set X)) :
    subgroupHaar K ≪ haarDist X := by
  let Ko : OpenAddSubgroup X := ⟨K, hK_open⟩
  let m_comap : Measure K := (haarDist X).comap ((↑) : K → X)
  have _ : m_comap.IsAddHaarMeasure := OpenAddSubgroup.instIsAddHaarMeasureComap (haarDist X) Ko
  have h_eq : haarDist K = Measure.addHaarScalarFactor (haarDist K) m_comap • m_comap :=
    (haarDist K).isAddLeftInvariant_eq_smul m_comap
  have hemb : MeasurableEmbedding ((↑) : K → X) :=
    MeasurableEmbedding.subtype_coe hK_open.measurableSet
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [subgroupHaar_def,
    Measure.map_apply (f := (K.subtype : K → X)) continuous_subtype_val.measurable hs, h_eq,
    smul_apply, hemb.comap_apply]
  have hsub : ((↑) : K → X) '' (K.subtype ⁻¹' s) ⊆ s := Set.image_preimage_subset _ _
  rw [measure_mono_null hsub h0, smul_zero]

private lemma annihilatorDual_map_id_add_and_sub_of_isOpen {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X]
    {K : AddSubgroup X} (hK_open : IsOpen (K : Set X)) {α : X ≃ₜ+ X}
    (hIadd : IsTopAut (fun x : X ↦ x + α x))
    (hIsub : IsTopAut (fun x : X ↦ x - α x))
    (hαK : K.map α.toAddMonoidHom = K) :
    (annihilatorDual K).map (adjointAut hIadd.equiv).toAddMonoidHom = annihilatorDual K ∧
      (annihilatorDual K).map (adjointAut hIsub.equiv).toAddMonoidHom = annihilatorDual K := by
  have _ : DiscreteTopology (DualGroup X) := discreteTopology_dualGroup_of_compact X
  let L := annihilatorDual K
  have _ : CompactSpace L :=
    isCompact_iff_compactSpace.mp (isCompact_annihilatorDual_of_isOpen hK_open)
  have _ : DiscreteTopology L := inferInstance
  have hL_fin : Finite L := finite_of_compact_of_discrete
  have hL_α : L.map (adjointAut α).toAddMonoidHom = L :=
    annihilatorDual_map_adjointAut_of_map_eq hαK
  have hL_α_mem : ∀ y ∈ L, adjointAut α y ∈ L := fun y hy ↦ hL_α.le ⟨y, hy, rfl⟩
  refine ⟨map_aut_eq_of_finite_of_le hL_fin (adjointAut hIadd.equiv).toAddEquiv fun y hy ↦ ?_,
    map_aut_eq_of_finite_of_le hL_fin (adjointAut hIsub.equiv).toAddEquiv fun y hy ↦ ?_⟩
  · change adjointAut hIadd.equiv y ∈ L
    rw [adjointAut_equiv_id_add hIadd]
    exact L.add_mem hy (hL_α_mem y hy)
  · change adjointAut hIsub.equiv y ∈ L
    rw [adjointAut_equiv_id_sub hIsub]
    exact L.sub_mem hy (hL_α_mem y hy)

/-- Let $X$ be a second-countable compact Hausdorff Abelian group, $K \le X$ a compact open
subgroup, and $\alpha \in \mathrm{Aut}(X)$ satisfy $I \pm \alpha \in \mathrm{Aut}(X)$ and
$\alpha(K) = K$. For independent random variables $\xi_1, \xi_2$ with distributions
$P \circ \xi_j^{-1} = m_K * E_{x_j}$ ($x_1, x_2 \in X$), the conditional distribution of
$L_2 = \xi_1 + \alpha\xi_2$ given $L_1 = \xi_1 + \xi_2$ is symmetric if and only if
$2(x_1 + \alpha x_2) \in K$. -/
theorem isSymmetricCondDistrib_subgroupHaar_conv_dirac_iff {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (K : AddSubgroup X) [CompactSpace K] (hK_open : IsOpen (K : Set X))
    (α : X ≃ₜ+ X)
    (hIadd : IsTopAut (fun x : X ↦ x + α x))
    (hIsub : IsTopAut (fun x : X ↦ x - α x))
    (hαK : K.map α.toAddMonoidHom = K)
    (x₁ x₂ : X)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → X} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) (hindep : IndepFun ξ₁ ξ₂ P)
    (hlaw₁ : P.map ξ₁ = subgroupHaar K ∗ Measure.dirac x₁)
    (hlaw₂ : P.map ξ₂ = subgroupHaar K ∗ Measure.dirac x₂) :
    IsSymmetricCondDistrib (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P ↔
      2 • (x₁ + α x₂) ∈ K := by
  classical
  let L := annihilatorDual K
  have hK_closed : IsClosed (K : Set X) := K.isClosed_of_isOpen hK_open
  obtain ⟨_, hL_sub⟩ := annihilatorDual_map_id_add_and_sub_of_isOpen hK_open hIadd hIsub hαK
  have hL_α : L.map (adjointAut α).toAddMonoidHom = L :=
    annihilatorDual_map_adjointAut_of_map_eq hαK
  have hsub_mem_iff : ∀ v : DualGroup X, v - adjointAut α v ∈ L ↔ v ∈ L := fun v ↦ by
    rw [← adjointAut_equiv_id_sub hIsub]
    refine ⟨fun hv ↦ ?_, fun hv ↦ hL_sub.le ⟨v, hv, rfl⟩⟩
    obtain ⟨w, hw, hw_eq⟩ := hL_sub.ge hv
    exact (adjointAut hIsub.equiv).injective hw_eq ▸ hw
  have hpos_iff : ∀ u v : DualGroup X,
      (u + v ∈ L ∧ u + adjointAut α v ∈ L) ↔ (u ∈ L ∧ v ∈ L) := fun u v ↦ by
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ⟨L.add_mem hu hv,
      L.add_mem hu (hL_α.le ⟨v, hv, rfl⟩)⟩⟩
    have hv : v ∈ L := (hsub_mem_iff v).mp (by
      have heq : v - adjointAut α v = (u + v) - (u + adjointAut α v) := by abel
      rw [heq]; exact L.sub_mem h1 h2)
    exact ⟨by have heq : u = (u + v) - v := by abel
              rw [heq]; exact L.sub_mem h1 hv, hv⟩
  have hneg_iff : ∀ u v : DualGroup X,
      (u - v ∈ L ∧ u - adjointAut α v ∈ L) ↔ (u ∈ L ∧ v ∈ L) := fun u v ↦ by
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ⟨L.sub_mem hu hv,
      L.sub_mem hu (hL_α.le ⟨v, hv, rfl⟩)⟩⟩
    have hv : v ∈ L := (hsub_mem_iff v).mp (by
      have heq : v - adjointAut α v = (u - adjointAut α v) - (u - v) := by abel
      rw [heq]; exact L.sub_mem h2 h1)
    exact ⟨by have heq : u = (u - v) + v := by abel
              rw [heq]; exact L.add_mem h1 hv, hv⟩
  have hcf_shift : ∀ (z : X) (y : DualGroup X),
      lcaCharFun (subgroupHaar K ∗ Measure.dirac z) y =
        if y ∈ L then (charPair z y : ℂ) else 0 := fun z y ↦ by
    rw [lcaCharFun_conv, lcaCharFun_dirac]
    by_cases hy : y ∈ L
    · simp [hy, (lcaCharFun_subgroupHaar K y).1 hy]
    · simp [hy, (lcaCharFun_subgroupHaar K y).2 hy]
  have hmemK_iff : 2 • (x₁ + α x₂) ∈ K ↔ ∀ v ∈ L, charPair (2 • (x₁ + α x₂)) v = 1 := by
    conv_lhs => rw [← annihilatorPrimal_annihilatorDual hK_closed]
    exact mem_annihilatorPrimal
  rw [isSymmetricCondDistrib_linearForms_iff α P hξ₁ hξ₂ hindep, hlaw₁, hlaw₂, hmemK_iff]
  constructor
  · intro h v hv
    specialize h 0 v
    rw [zero_add, zero_add, zero_sub, zero_sub, hcf_shift, hcf_shift, hcf_shift, hcf_shift] at h
    have hv_α : adjointAut α v ∈ L := hL_α.le ⟨v, hv, rfl⟩
    have hnv : -v ∈ L := L.neg_mem hv
    have hnv_α : -adjointAut α v ∈ L := L.neg_mem hv_α
    simp only [hv, hv_α, hnv, hnv_α, ↓reduceIte] at h
    rw [← Circle.coe_mul, ← Circle.coe_mul] at h
    have hcirc : charPair x₁ v * charPair x₂ (adjointAut α v) =
        charPair x₁ (-v) * charPair x₂ (-adjointAut α v) := Circle.coe_injective h
    rw [charPair_adjointAut, charPair_neg_right, charPair_neg_right, charPair_adjointAut,
      ← charPair_add_left, ← mul_inv, ← charPair_add_left] at hcirc
    have hsq : (charPair (x₁ + α x₂) v) ^ 2 = 1 := by
      rw [sq, mul_eq_one_iff_eq_inv]; exact hcirc
    rwa [← charPair_nsmul_left] at hsq
  · intro h2 u v
    rw [hcf_shift, hcf_shift, hcf_shift, hcf_shift]
    by_cases huv : u ∈ L ∧ v ∈ L
    · obtain ⟨h1, h2L⟩ := (hpos_iff u v).mpr huv
      obtain ⟨h3, h4⟩ := (hneg_iff u v).mpr huv
      simp only [h1, h2L, h3, h4, ↓reduceIte, ← Circle.coe_mul]
      refine congrArg ((↑) : Circle → ℂ) ?_
      have hsq : (charPair (x₁ + α x₂) v) ^ 2 = 1 := by
        rw [← charPair_nsmul_left]; exact h2 v huv.2
      have hinv : charPair (x₁ + α x₂) v = (charPair (x₁ + α x₂) v)⁻¹ :=
        mul_eq_one_iff_eq_inv.mp (by rwa [← sq])
      rw [charPair_add_left] at hinv
      calc charPair x₁ (u + v) * charPair x₂ (u + adjointAut α v)
          = (charPair x₁ u * charPair x₂ u) * (charPair x₁ v * charPair (α x₂) v) := by
            rw [charPair_add_right, charPair_add_right, charPair_adjointAut]; ac_rfl
        _ = (charPair x₁ u * charPair x₂ u) * (charPair x₁ v * charPair (α x₂) v)⁻¹ := by
            rw [← hinv]
        _ = charPair x₁ (u - v) * charPair x₂ (u - adjointAut α v) := by
            rw [mul_inv, charPair_sub_right, charPair_sub_right, charPair_adjointAut]; ac_rfl
    · have hnot_pos : ¬ (u + v ∈ L ∧ u + adjointAut α v ∈ L) := mt (hpos_iff u v).mp huv
      have hnot_neg : ¬ (u - v ∈ L ∧ u - adjointAut α v ∈ L) := mt (hneg_iff u v).mp huv
      by_cases h1 : u + v ∈ L
      · have h2' : u + adjointAut α v ∉ L := fun hc ↦ hnot_pos ⟨h1, hc⟩
        by_cases h3 : u - v ∈ L
        · have h4' : u - adjointAut α v ∉ L := fun hc ↦ hnot_neg ⟨h3, hc⟩
          simp [h1, h2', h3, h4']
        · simp [h1, h2', h3]
      · by_cases h3 : u - v ∈ L
        · have h4' : u - adjointAut α v ∉ L := fun hc ↦ hnot_neg ⟨h3, hc⟩
          simp [h1, h3, h4']
        · simp [h1, h3]

/-- Converse to the main theorem for compact open subgroups (`main.tex` Proposition 3.2):
if $X$ is a second-countable compact Hausdorff Abelian group, $K \le X$ is a
compact open subgroup, $\alpha \in \mathrm{Aut}(X)$ satisfies $I \pm \alpha \in \mathrm{Aut}(X)$
and $\alpha(K) = K$, and $\xi_1, \xi_2$ are independent identically distributed $X$-valued random
variables with distribution $m_K$, then the conditional distribution of $L_2 = \xi_1 + \alpha\xi_2$
given $L_1 = \xi_1 + \xi_2$ is symmetric. (Note: `main.tex` line 456 prints $m_X$ in the
proposition statement where $m_K$ is intended, matching the proof at lines 467–471.) -/
theorem isSymmetricCondDistrib_subgroupHaar_of_isOpen {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (K : AddSubgroup X) [CompactSpace K] (hK_open : IsOpen (K : Set X))
    (α : X ≃ₜ+ X)
    (hIadd : IsTopAut (fun x : X ↦ x + α x))
    (hIsub : IsTopAut (fun x : X ↦ x - α x))
    (hαK : K.map α.toAddMonoidHom = K)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → X} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) (hindep : IndepFun ξ₁ ξ₂ P)
    (hlaw₁ : P.map ξ₁ = subgroupHaar K) (hlaw₂ : P.map ξ₂ = subgroupHaar K) :
    IsSymmetricCondDistrib (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P := by
  have h0 : subgroupHaar K ∗ Measure.dirac (0 : X) = subgroupHaar K :=
    subgroupHaar_conv_dirac_of_mem K K.zero_mem
  refine (isSymmetricCondDistrib_subgroupHaar_conv_dirac_iff K hK_open α hIadd hIsub hαK 0 0 P
    hξ₁ hξ₂ hindep (hlaw₁.trans h0.symm) (hlaw₂.trans h0.symm)).mpr ?_
  rw [map_zero, add_zero, smul_zero]
  exact K.zero_mem

/-- Literal $m_X$ reading of `main.tex` Proposition 3.2 (lines 455–457): if $I - \alpha \in
\mathrm{Aut}(X)$ and $\xi_1, \xi_2$ are independent $m_X$-distributed random variables, then the
conditional distribution of $L_2 = \xi_1 + \alpha\xi_2$ given $L_1 = \xi_1 + \xi_2$ is symmetric
(immediate from `isSymmetricCondDistrib_haarDist_iff`). -/
theorem isSymmetricCondDistrib_haarDist_of_isTopAut {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (α : X ≃ₜ+ X) (hIsub : IsTopAut (fun x : X ↦ x - α x))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → X} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) (hindep : IndepFun ξ₁ ξ₂ P)
    (hlaw₁ : P.map ξ₁ = haarDist X) (hlaw₂ : P.map ξ₂ = haarDist X) :
    IsSymmetricCondDistrib (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P := by
  rw [isSymmetricCondDistrib_haarDist_iff α P hξ₁ hξ₂ hindep hlaw₁ hlaw₂]
  intro z _
  obtain ⟨x, hx⟩ := hIsub.equiv.surjective z
  exact ⟨x, by dsimp only; rw [← hIsub.equiv_apply, hx]⟩

end OpenSubgroupConverse

end Papers.arxiv_2304_00417
