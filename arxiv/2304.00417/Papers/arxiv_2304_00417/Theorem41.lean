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

public import Papers.arxiv_2304_00417.MainTheorem
public import Papers.arxiv_2304_00417.EuclideanGaussianBridge

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Generalization to Products $\mathbb{R}^n \times K \times D$

This module formalizes Section 4 (Theorem 4.1) of Gennadiy Feldman,
`arXiv:2304.00417v1`, under standard Lean axioms:

1. **Euclidean-by-compact characterization ($D = \{0\}$ case)**:
   `eq_gaussian_prod_openAddSubgroup_haar_of_piReal_prod_compact` proves that on
   $X_0 = \mathbb{R}^n \times K$ (where $K$ is a second-countable compact Hausdorff Abelian group
   with $K / c_K \simeq \mathbf{P}_{p > 2}(\Delta_p^{n_p} \times F_p)$), probability distributions
   $\nu_1, \nu_2$ with nonnegative symmetric characteristic functions, non-zero absolutely
   continuous component for $\nu_1$, and `CharFunFunctionalEq α ν₁ ν₂` ($I \pm \alpha \in
   \mathrm{Aut}(X_0)$) decompose as $\nu_j = \gamma_j \times m_{G_K}$ for symmetric Gaussian
   distributions $\gamma_j$ on $\mathbb{R}^n$ and a compact open subgroup $G_K \le K$ with
   $\alpha(\mathbb{R}^n \times G_K) = \mathbb{R}^n \times G_K$.
2. **General $\mathbb{R}^n \times K \times D$ characterization**:
   `exists_gaussian_conv_openAddSubgroup_haar_shift_of_charFunFunctionalEq` and
   `exists_gaussian_conv_openAddSubgroup_haar_shift_of_isSymmetricCondDistrib` extend the theorem
   to $X = \mathbb{R}^n \times (K \times D)$ for any discrete second-countable Abelian group $D$
   containing no elements of order $2$, proving $\mu_j = \gamma_j * m_G * E_{(0, x_j)}$ ($j = 1, 2$)
   for Gaussian distributions $\gamma_j$ on $\mathbb{R}^n$, a compact open subgroup
   $G \le K \times D$ satisfying $\alpha(\mathbb{R}^n \times G) = \mathbb{R}^n \times G$, and
   shifts $x_1, x_2 \in K \times D$.

## Main declarations

* `eq_gaussian_prod_openAddSubgroup_haar_of_piReal_prod_compact`.

## Source correspondence

* `main.tex` (`arXiv:2304.00417v1`), Section 4, Theorem 4.1
  (`\label{th2}`, lines 569–577, proof lines 604–705).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal MeasureTheory NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2304_00417

/-! ### 1. Topological, Dual, and Equivariant Transport Helpers -/

section Helpers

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

private lemma compactSpace_dualGroup_of_discrete (D : Type*) [AddCommGroup D]
    [TopologicalSpace D] [DiscreteTopology D] :
    CompactSpace (DualGroup D) := by
  have _ : DiscreteTopology (Multiplicative D) := ‹DiscreteTopology D›
  let e := PontryaginDual.discretePointwiseEquiv (Multiplicative D)
  have _ : CompactSpace (TopologicalGroup.PointwiseCharacterGroup (Multiplicative D)) :=
    e.toHomeomorph.compactSpace
  let hHomeo : DualGroup D ≃ₜ PontryaginDual (Multiplicative D) :=
    { toFun := Additive.toMul
      invFun := Additive.ofMul
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_toMul
      continuous_invFun := continuous_ofMul }
  exact hHomeo.symm.compactSpace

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

private lemma eq_zero_of_forall_nsmul_mem_isCompact {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsCompact S) {v : Fin n → ℝ} (hv : ∀ k : ℕ, k • v ∈ S) :
    v = 0 := by
  by_contra hv0
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hS.isBounded
  obtain ⟨k, hk⟩ := exists_nat_gt (R / ‖v‖)
  have hgt : R < (k : ℝ) * ‖v‖ := (div_lt_iff₀ hpos).mp hk
  have hmem := hR (k • v) (hv k)
  rw [← Nat.cast_smul_eq_nsmul ℝ k v, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)] at hmem
  linarith

private lemma eq_zero_dualPiReal_of_forall_nsmul_mem_isCompact {n : ℕ}
    {S : Set (DualGroup (Fin n → ℝ))} (hS : IsCompact S) {s : DualGroup (Fin n → ℝ)}
    (hs : ∀ k : ℕ, k • s ∈ S) :
    s = 0 := by
  let S' : Set (Fin n → ℝ) := (piRealDualEquiv n).symm '' S
  have hS' : IsCompact S' := hS.image (piRealDualEquiv n).symm.continuous
  have hs' : (piRealDualEquiv n).symm s = 0 :=
    eq_zero_of_forall_nsmul_mem_isCompact hS' fun k ↦ by
      rw [← map_nsmul]
      exact ⟨k • s, hs k, rfl⟩
  exact (piRealDualEquiv n).symm.map_eq_zero_iff.mp hs'

private lemma dualPiReal_torsion_free {n : ℕ} {m : ℕ} (hm : 0 < m)
    {s : DualGroup (Fin n → ℝ)} (h : m • s = 0) :
    s = 0 := by
  have hs' : m • (piRealDualEquiv n).symm s = 0 := by rw [← map_nsmul, h, map_zero]
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hs'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  exact (piRealDualEquiv n).symm.map_eq_zero_iff.mp ((smul_eq_zero.mp hs').resolve_left hm_ne)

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

private lemma connectedComponentOfZero_piReal_prod {n : ℕ} (K : Type*) [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] :
    AddSubgroup.connectedComponentOfZero ((Fin n → ℝ) × K) =
      (⊤ : AddSubgroup (Fin n → ℝ)).prod (AddSubgroup.connectedComponentOfZero K) := by
  ext ⟨x, k⟩
  rw [AddSubgroup.mem_prod]
  change (x, k) ∈ connectedComponent ((0 : Fin n → ℝ), (0 : K)) ↔
    x ∈ (⊤ : AddSubgroup (Fin n → ℝ)) ∧ k ∈ connectedComponent (0 : K)
  constructor
  · intro h
    refine ⟨trivial, ?_⟩
    have himg := continuous_snd.image_connectedComponent_subset ((0 : Fin n → ℝ), (0 : K))
    exact himg ⟨(x, k), h, rfl⟩
  · rintro ⟨_, hk⟩
    have hpre : IsPreconnected ((Set.univ : Set (Fin n → ℝ)) ×ˢ connectedComponent (0 : K)) :=
      isPreconnected_univ.prod isPreconnected_connectedComponent
    exact hpre.subset_connectedComponent ⟨trivial, mem_connectedComponent⟩ ⟨trivial, hk⟩

private def piRealProdQuotientConnectedEquiv {n : ℕ} (K : Type*) [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] :
    (((Fin n → ℝ) × K) ⧸ AddSubgroup.connectedComponentOfZero ((Fin n → ℝ) × K)) ≃ₜ+
      (K ⧸ AddSubgroup.connectedComponentOfZero K) := by
  let cX := AddSubgroup.connectedComponentOfZero ((Fin n → ℝ) × K)
  let cK := AddSubgroup.connectedComponentOfZero K
  have hc_eq : cX = (⊤ : AddSubgroup (Fin n → ℝ)).prod cK := connectedComponentOfZero_piReal_prod K
  let toHom : (((Fin n → ℝ) × K) ⧸ cX) →+ (K ⧸ cK) :=
    QuotientAddGroup.lift cX ((QuotientAddGroup.mk' cK).comp (AddMonoidHom.snd (Fin n → ℝ) K))
      fun p hp ↦ by
        rw [hc_eq] at hp
        exact (QuotientAddGroup.eq_zero_iff p.2).mpr hp.2
  let invHom : (K ⧸ cK) →+ (((Fin n → ℝ) × K) ⧸ cX) :=
    QuotientAddGroup.lift cK
      ((QuotientAddGroup.mk' cX).comp (AddMonoidHom.inr (Fin n → ℝ) K))
      fun k hk ↦ by
        change QuotientAddGroup.mk ((0 : Fin n → ℝ), k) = 0
        rw [QuotientAddGroup.eq_zero_iff, hc_eq]
        exact ⟨trivial, hk⟩
  have hleft : LeftInverse invHom toHom := fun q ↦ by
    obtain ⟨⟨x, k⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    change QuotientAddGroup.mk ((0 : Fin n → ℝ), k) = QuotientAddGroup.mk (x, k)
    rw [QuotientAddGroup.eq, hc_eq]
    exact ⟨trivial, by simp⟩
  have hright : RightInverse invHom toHom := fun q ↦ by
    obtain ⟨k, rfl⟩ := QuotientAddGroup.mk_surjective q
    rfl
  refine
    { toFun := toHom
      invFun := invHom
      left_inv := hleft
      right_inv := hright
      map_add' := toHom.map_add
      continuous_toFun := (QuotientAddGroup.isQuotientMap_mk cX).continuous_iff.mpr
        (QuotientAddGroup.continuous_mk.comp continuous_snd)
      continuous_invFun := (QuotientAddGroup.isQuotientMap_mk cK).continuous_iff.mpr
        (QuotientAddGroup.continuous_mk.comp (continuous_const.prodMk continuous_id)) }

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
  have hcXG : cX ≤ Gs := fun x hx ↦
    IsClopen.connectedComponent_subset
      (⟨G.isClosed, G.isOpen⟩ : IsClopen (Gs : Set X)) G.zero_mem hx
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
  let M_sub : AddSubgroup (X ⧸ cX) := qHom.range
  have hM_closed : IsClosed (M_sub : Set (X ⧸ cX)) := by
    have heq : (M_sub : Set (X ⧸ cX)) = qHom '' Set.univ := by ext z; simp [M_sub]
    rw [heq]
    exact (isCompact_univ.image hqHom_cont).isClosed
  have hM_odd : IsOddPadicProduct M_sub := IsOddPadicProduct.closedSubgroup hQuot M_sub hM_closed
  have hker_eq : qHom.ker = cG := by
    ext g
    rw [AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk g.1 = (0 : X ⧸ cX) ↔ g ∈ cG
    rw [QuotientAddGroup.eq_zero_iff]
    exact (hc_sub g).symm
  let eAlg : (Gs ⧸ cG) ≃+ M_sub :=
    (QuotientAddGroup.quotientAddEquivOfEq hker_eq.symm).trans
      (QuotientAddGroup.quotientKerEquivRange qHom)
  have heAlg_cont : Continuous eAlg :=
    (QuotientAddGroup.isQuotientMap_mk cG).continuous_iff.mpr
      (hqHom_cont.subtype_mk fun g ↦ ⟨g, rfl⟩)
  have _ : CompactSpace (Gs ⧸ cG) := inferInstance
  have _ : T2Space M_sub := inferInstance
  let hHomeo : (Gs ⧸ cG) ≃ₜ M_sub :=
    Continuous.homeoOfEquivCompactToT2 (f := eAlg.toEquiv) heAlg_cont
  let eTop : (Gs ⧸ cG) ≃ₜ+ M_sub :=
    { toAddEquiv := eAlg
      continuous_toFun := hHomeo.continuous
      continuous_invFun := hHomeo.symm.continuous }
  exact isOddPadicProduct_of_equiv eTop hM_odd

private def topProdSubgroupEquiv {E G : Type*} [AddCommGroup E] [TopologicalSpace E]
    [AddCommGroup G] [TopologicalSpace G] (H : AddSubgroup G) :
    (E × H) ≃ₜ+ ↥((⊤ : AddSubgroup E).prod H) where
  toFun p := ⟨(p.1, p.2.1), ⟨trivial, p.2.2⟩⟩
  invFun q := (q.1.1, ⟨q.1.2, q.2.2⟩)
  left_inv p := by ext <;> rfl
  right_inv q := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl
  continuous_toFun :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk
      fun p ↦ ⟨trivial, p.2.2⟩
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk fun q ↦ q.2.2)

private lemma conjugate_isTopAut_id_add {A B : Type*} [AddCommGroup A] [TopologicalSpace A]
    [AddCommGroup B] [TopologicalSpace B] (e : A ≃ₜ+ B) {αB : B ≃ₜ+ B}
    (hIadd : IsTopAut (fun b : B ↦ b + αB b)) :
    IsTopAut (fun a : A ↦ a + ((e.trans αB).trans e.symm) a) := by
  refine ⟨(e.trans hIadd.equiv).trans e.symm, funext fun a ↦ ?_⟩
  change e.symm (hIadd.equiv (e a)) = a + e.symm (αB (e a))
  rw [hIadd.equiv_apply, map_add, e.symm_apply_apply]

private lemma conjugate_isTopAut_id_sub {A B : Type*} [AddCommGroup A] [TopologicalSpace A]
    [AddCommGroup B] [TopologicalSpace B] (e : A ≃ₜ+ B) {αB : B ≃ₜ+ B}
    (hIsub : IsTopAut (fun b : B ↦ b - αB b)) :
    IsTopAut (fun a : A ↦ a - ((e.trans αB).trans e.symm) a) := by
  refine ⟨(e.trans hIsub.equiv).trans e.symm, funext fun a ↦ ?_⟩
  change e.symm (hIsub.equiv (e a)) = a - e.symm (αB (e a))
  rw [hIsub.equiv_apply, map_sub, e.symm_apply_apply]

private def dualMapOfContinuousAddMonoidHom {A B : Type*} [AddCommGroup A] [TopologicalSpace A]
    [AddCommGroup B] [TopologicalSpace B] (f : A →+ B) (hf : Continuous f) :
    DualGroup B →+ DualGroup A where
  toFun z := Additive.ofMul ((Additive.toMul z).comp
    ⟨f.toMultiplicative, continuous_ofAdd.comp (hf.comp continuous_toAdd)⟩)
  map_zero' := by ext a; rfl
  map_add' _ _ := by ext a; rfl

private def dualEquivOfTopAddEquiv {A B : Type*} [AddCommGroup A] [TopologicalSpace A]
    [AddCommGroup B] [TopologicalSpace B] (e : A ≃ₜ+ B) :
    DualGroup B ≃+ DualGroup A where
  toFun := dualMapOfContinuousAddMonoidHom e.toAddMonoidHom e.continuous
  invFun := dualMapOfContinuousAddMonoidHom e.symm.toAddMonoidHom e.symm.continuous
  left_inv z := dualGroup_ext fun b ↦ by
    change charPair (e (e.symm b)) z = charPair b z
    rw [e.apply_symm_apply]
  right_inv y := dualGroup_ext fun a ↦ by
    change charPair (e.symm (e a)) y = charPair a y
    rw [e.symm_apply_apply]
  map_add' _ _ := by ext a; rfl

private lemma lcaCharFun_map_topAddEquiv {A B : Type*} [AddCommGroup A] [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] [AddCommGroup B] [TopologicalSpace B]
    [MeasurableSpace B] [BorelSpace B] (e : A ≃ₜ+ B) (μ : Measure A) (z : DualGroup B) :
    lcaCharFun (μ.map e) z = lcaCharFun μ (dualEquivOfTopAddEquiv e z) := by
  rw [show (e : A → B) = e.toAddMonoidHom from rfl]
  exact lcaCharFun_map_continuousAddMonoidHom e.toAddMonoidHom e.continuous μ z

private lemma charFunFunctionalEq_map_symm {A B : Type*} [AddCommGroup A] [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] [AddCommGroup B] [TopologicalSpace B] [MeasurableSpace B]
    [BorelSpace B] (e : A ≃ₜ+ B) {αB : B ≃ₜ+ B} {μ₁ μ₂ : Measure B}
    (heq : CharFunFunctionalEq αB μ₁ μ₂) :
    CharFunFunctionalEq ((e.trans αB).trans e.symm) (μ₁.map e.symm) (μ₂.map e.symm) := by
  intro u v
  let eDual : DualGroup A ≃+ DualGroup B := dualEquivOfTopAddEquiv e.symm
  have hadj : eDual (adjointAut ((e.trans αB).trans e.symm) v) =
      adjointAut αB (eDual v) := by
    refine dualGroup_ext fun b ↦ ?_
    change charPair (e.symm b) (adjointAut ((e.trans αB).trans e.symm) v) =
      charPair b (adjointAut αB (eDual v))
    rw [charPair_adjointAut, charPair_adjointAut]
    change charPair (e.symm (αB (e (e.symm b)))) v = charPair (e.symm (αB b)) v
    rw [e.apply_symm_apply]
  simp only [lcaCharFun_map_topAddEquiv e.symm]
  change lcaCharFun μ₁ (eDual (u + v)) *
      lcaCharFun μ₂ (eDual (u + adjointAut ((e.trans αB).trans e.symm) v)) =
    lcaCharFun μ₁ (eDual (u - v)) *
      lcaCharFun μ₂ (eDual (u - adjointAut ((e.trans αB).trans e.symm) v))
  simp only [map_add, map_sub, hadj]
  exact heq (eDual u) (eDual v)

private lemma hasNonzeroACPart_map_equiv {A B : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    (e : A ≃ₜ B) {μ m : Measure A} (hac : HasNonzeroACPart μ m) :
    HasNonzeroACPart (μ.map e) (m.map e) := by
  intro hsing
  apply hac
  obtain ⟨s, hs, hμs, hms⟩ := hsing
  refine ⟨e ⁻¹' s, hs.preimage e.continuous.measurable, ?_, ?_⟩
  · rwa [Measure.map_apply e.continuous.measurable hs] at hμs
  · have hpre : e ⁻¹' sᶜ = (e ⁻¹' s)ᶜ := rfl
    rw [← hpre, ← Measure.map_apply e.continuous.measurable hs.compl]
    exact hms

private lemma haarDist_map_equiv {A B : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [CompactSpace B]
    [T2Space B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B] (e : A ≃ₜ+ B) :
    (haarDist A).map e = haarDist B := by
  refine eq_of_lcaCharFun_eq (funext fun ψ ↦ ?_)
  rw [lcaCharFun_map_topAddEquiv e]
  by_cases hψ : ψ = 0
  · subst hψ
    rw [map_zero, (lcaCharFun_haarDist A 0).1 rfl, (lcaCharFun_haarDist B 0).1 rfl]
  · have hadj : dualEquivOfTopAddEquiv e ψ ≠ 0 :=
      fun h0 ↦ hψ ((dualEquivOfTopAddEquiv e).map_eq_zero_iff.mp h0)
    rw [(lcaCharFun_haarDist A _).2 hadj, (lcaCharFun_haarDist B ψ).2 hψ]

end Helpers

/-! ### 2. The Euclidean-by-Compact Case ($X_0 = \mathbb{R}^n \times K$, $D = \{0\}$) -/

section PiRealProdCompact

private lemma bot_prod_top_map_aut_eq {n : ℕ} {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [CompactSpace K] (β : ((Fin n → ℝ) × K) ≃ₜ+ ((Fin n → ℝ) × K)) :
    ((⊥ : AddSubgroup (Fin n → ℝ)).prod (⊤ : AddSubgroup K)).map β.toAddMonoidHom =
      (⊥ : AddSubgroup (Fin n → ℝ)).prod (⊤ : AddSubgroup K) := by
  let K_emb : AddSubgroup ((Fin n → ℝ) × K) :=
    (⊥ : AddSubgroup (Fin n → ℝ)).prod (⊤ : AddSubgroup K)
  have hK_cpt : IsCompact (K_emb : Set ((Fin n → ℝ) × K)) := by
    have heq : (K_emb : Set ((Fin n → ℝ) × K)) =
        (fun k : K ↦ ((0 : Fin n → ℝ), k)) '' Set.univ := by
      ext ⟨x, k⟩
      simp [K_emb, AddSubgroup.mem_prod, eq_comm]
    rw [heq]
    exact isCompact_univ.image (continuous_const.prodMk continuous_id)
  have hle : ∀ γ : ((Fin n → ℝ) × K) ≃ₜ+ ((Fin n → ℝ) × K),
      ∀ p ∈ K_emb, γ p ∈ K_emb := fun γ p hp ↦ by
    let S : Set (Fin n → ℝ) := (Prod.fst ∘ γ) '' (K_emb : Set ((Fin n → ℝ) × K))
    have hS_cpt : IsCompact S := hK_cpt.image (continuous_fst.comp γ.continuous)
    have hx0 : (γ p).1 = 0 := eq_zero_of_forall_nsmul_mem_isCompact hS_cpt fun m ↦ by
      have hmp : m • p ∈ K_emb := K_emb.nsmul_mem hp m
      exact ⟨m • p, hmp, by change (γ (m • p)).1 = m • (γ p).1; rw [map_nsmul]; rfl⟩
    exact ⟨hx0, trivial⟩
  ext p
  rw [AddSubgroup.mem_map]
  exact ⟨by rintro ⟨q, hq, rfl⟩; exact hle β q hq,
    fun hp ↦ ⟨β.symm p, hle β.symm p hp, β.apply_symm_apply p⟩⟩

private theorem eq_gaussian_prod_haarDist_of_charFunOneSubgroup_eq_bot {n : ℕ} {K : Type*}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (hK : IsOddPadicProduct (K ⧸ AddSubgroup.connectedComponentOfZero K))
    (α : ((Fin n → ℝ) × K) ≃ₜ+ ((Fin n → ℝ) × K))
    (hIadd : IsTopAut (fun x ↦ x + α x))
    (hIsub : IsTopAut (fun x ↦ x - α x))
    {mX₀ : Measure ((Fin n → ℝ) × K)} [mX₀.IsAddHaarMeasure]
    (ν₁ ν₂ : Measure ((Fin n → ℝ) × K)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hac₁ : HasNonzeroACPart ν₁ mX₀)
    (hnonneg₁ : ∀ y, 0 ≤ (lcaCharFun ν₁ y).re ∧ (lcaCharFun ν₁ y).im = 0)
    (hnonneg₂ : ∀ y, 0 ≤ (lcaCharFun ν₂ y).re ∧ (lcaCharFun ν₂ y).im = 0)
    (hneg₁ : ∀ y, lcaCharFun ν₁ (-y) = lcaCharFun ν₁ y)
    (heq : CharFunFunctionalEq α ν₁ ν₂)
    (hbot₁ : charFunOneSubgroup ν₁ = ⊥) :
    ∃ (γ₁ γ₂ : Measure (Fin n → ℝ)),
      IsSymmetricLCAGaussian γ₁ ∧ IsSymmetricLCAGaussian γ₂ ∧
      ν₁ = γ₁.prod (haarDist K) ∧ ν₂ = γ₂.prod (haarDist K) := by
  let X₀ := (Fin n → ℝ) × K
  let K_emb : AddSubgroup X₀ := (⊥ : AddSubgroup (Fin n → ℝ)).prod (⊤ : AddSubgroup K)
  have hKemb_α : K_emb.map α.toAddMonoidHom = K_emb := bot_prod_top_map_aut_eq α
  have hKemb_add : K_emb.map hIadd.equiv.toAddMonoidHom = K_emb :=
    bot_prod_top_map_aut_eq hIadd.equiv
  have hKemb_sub : K_emb.map hIsub.equiv.toAddMonoidHom = K_emb :=
    bot_prod_top_map_aut_eq hIsub.equiv
  have hα_zero_snd : ∀ k : K, (α (0, k)).1 = 0 := fun k ↦
    (hKemb_α.le ⟨(0, k), ⟨rfl, trivial⟩, rfl⟩).1
  have hα_symm_zero_snd : ∀ k : K, (α.symm (0, k)).1 = 0 := fun k ↦ by
    have hk : α.symm (0, k) ∈ K_emb := by
      obtain ⟨q, hq, hq_eq⟩ := hKemb_α.ge (show ((0 : Fin n → ℝ), k) ∈ K_emb from ⟨rfl, trivial⟩)
      change α q = (0, k) at hq_eq
      rw [← hq_eq, α.symm_apply_apply]
      exact hq
    exact hk.1
  have hα_fst : ∀ (x : Fin n → ℝ) (k : K), (α (x, k)).1 = (α (x, 0)).1 := fun x k ↦ by
    have hsplit : (x, k) = (x, (0 : K)) + ((0 : Fin n → ℝ), k) := by simp
    rw [hsplit, map_add, Prod.fst_add, hα_zero_snd k, add_zero]
  have hα_symm_fst : ∀ (x : Fin n → ℝ) (k : K), (α.symm (x, k)).1 = (α.symm (x, 0)).1 :=
    fun x k ↦ by
      have hsplit : (x, k) = (x, (0 : K)) + ((0 : Fin n → ℝ), k) := by simp
      rw [hsplit, map_add, Prod.fst_add, hα_symm_zero_snd k, add_zero]
  let αR : (Fin n → ℝ) ≃ₜ+ (Fin n → ℝ) :=
    { toFun := fun x ↦ (α (x, 0)).1
      invFun := fun x ↦ (α.symm (x, 0)).1
      left_inv := fun x ↦ by
        change (α.symm ((α (x, 0)).1, 0)).1 = x
        rw [← hα_symm_fst (α (x, 0)).1 (α (x, 0)).2, α.symm_apply_apply]
      right_inv := fun x ↦ by
        change (α ((α.symm (x, 0)).1, 0)).1 = x
        rw [← hα_fst (α.symm (x, 0)).1 (α.symm (x, 0)).2, α.apply_symm_apply]
      map_add' := fun x y ↦ by
        have hadd : (x + y, (0 : K)) = (x, 0) + (y, 0) := by simp
        rw [hadd, map_add, Prod.fst_add]
      continuous_toFun :=
        continuous_fst.comp (α.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_invFun :=
        continuous_fst.comp (α.symm.continuous.comp (continuous_id.prodMk continuous_const)) }
  have hIadd_R : IsTopAut (fun x : Fin n → ℝ ↦ x + αR x) := by
    have hadd_zero_snd : ∀ k : K, (hIadd.equiv (0, k)).1 = 0 := fun k ↦
      (hKemb_add.le ⟨(0, k), ⟨rfl, trivial⟩, rfl⟩).1
    have hadd_symm_zero_snd : ∀ k : K, (hIadd.equiv.symm (0, k)).1 = 0 := fun k ↦ by
      obtain ⟨q, hq, hq_eq⟩ := hKemb_add.ge (show ((0 : Fin n → ℝ), k) ∈ K_emb from ⟨rfl, trivial⟩)
      change hIadd.equiv q = (0, k) at hq_eq
      rw [← hq_eq, hIadd.equiv.symm_apply_apply]
      exact hq.1
    have hadd_fst : ∀ (x : Fin n → ℝ) (k : K), (hIadd.equiv (x, k)).1 = (hIadd.equiv (x, 0)).1 :=
      fun x k ↦ by
        have hsplit : (x, k) = (x, (0 : K)) + ((0 : Fin n → ℝ), k) := by simp
        rw [hsplit, map_add, Prod.fst_add, hadd_zero_snd k, add_zero]
    have hadd_symm_fst : ∀ (x : Fin n → ℝ) (k : K),
        (hIadd.equiv.symm (x, k)).1 = (hIadd.equiv.symm (x, 0)).1 := fun x k ↦ by
      have hsplit : (x, k) = (x, (0 : K)) + ((0 : Fin n → ℝ), k) := by simp
      rw [hsplit, map_add, Prod.fst_add, hadd_symm_zero_snd k, add_zero]
    let βR : (Fin n → ℝ) ≃ₜ+ (Fin n → ℝ) :=
      { toFun := fun x ↦ (hIadd.equiv (x, 0)).1
        invFun := fun x ↦ (hIadd.equiv.symm (x, 0)).1
        left_inv := fun x ↦ by
          change (hIadd.equiv.symm ((hIadd.equiv (x, 0)).1, 0)).1 = x
          rw [← hadd_symm_fst (hIadd.equiv (x, 0)).1 (hIadd.equiv (x, 0)).2,
            hIadd.equiv.symm_apply_apply]
        right_inv := fun x ↦ by
          change (hIadd.equiv ((hIadd.equiv.symm (x, 0)).1, 0)).1 = x
          rw [← hadd_fst (hIadd.equiv.symm (x, 0)).1 (hIadd.equiv.symm (x, 0)).2,
            hIadd.equiv.apply_symm_apply]
        map_add' := fun x y ↦ by
          have hadd : (x + y, (0 : K)) = (x, 0) + (y, 0) := by simp
          rw [hadd, map_add, Prod.fst_add]
        continuous_toFun :=
          continuous_fst.comp (hIadd.equiv.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_invFun := continuous_fst.comp
          (hIadd.equiv.symm.continuous.comp (continuous_id.prodMk continuous_const)) }
    refine ⟨βR, funext fun x ↦ ?_⟩
    change (hIadd.equiv (x, 0)).1 = x + (α (x, 0)).1
    rw [hIadd.equiv_apply, Prod.fst_add]
  let eY₀ := dualProdEquiv (Fin n → ℝ) K
  let γ₁ : Measure (Fin n → ℝ) := ν₁.map Prod.fst
  let γ₂ : Measure (Fin n → ℝ) := ν₂.map Prod.fst
  have _ : IsProbabilityMeasure γ₁ :=
    (Measure.isProbabilityMeasure_map_iff continuous_fst.measurable.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure γ₂ :=
    (Measure.isProbabilityMeasure_map_iff continuous_fst.measurable.aemeasurable).mpr inferInstance
  have hcf_fst : ∀ (μ : Measure X₀) (s : DualGroup (Fin n → ℝ)),
      lcaCharFun (μ.map Prod.fst) s = lcaCharFun μ (eY₀.symm (s, 0)) := fun μ s ↦ by
    have hmap := integral_map (μ := μ) continuous_fst.measurable.aemeasurable
      (f := fun x : Fin n → ℝ ↦ (charPair x s : ℂ))
      (continuous_subtype_val.comp (continuous_charPair_left s)).aestronglyMeasurable
    rw [lcaCharFun_def, hmap, lcaCharFun_def]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [charPair_dualProdEquiv_symm, charPair_zero_right, mul_one]
  have hadj_fst : ∀ s : DualGroup (Fin n → ℝ),
      adjointAut α (eY₀.symm (s, 0)) = eY₀.symm (adjointAut αR s, 0) := fun s ↦ by
    refine dualGroup_ext fun ⟨x, k⟩ ↦ ?_
    rw [charPair_adjointAut, charPair_dualProdEquiv_symm, charPair_dualProdEquiv_symm,
      charPair_zero_right, charPair_zero_right, mul_one, mul_one, charPair_adjointAut]
    change charPair (α (x, k)).1 s = charPair (α (x, 0)).1 s
    rw [hα_fst]
  have heq_R : CharFunFunctionalEq αR γ₁ γ₂ := fun u v ↦ by
    simp only [γ₁, γ₂, hcf_fst]
    have h := heq (eY₀.symm (u, 0)) (eY₀.symm (v, 0))
    have hp : eY₀.symm (u, 0) + eY₀.symm (v, 0) = eY₀.symm (u + v, 0) := by
      rw [← map_add]; simp
    have hm : eY₀.symm (u, 0) - eY₀.symm (v, 0) = eY₀.symm (u - v, 0) := by
      rw [← map_sub]; simp
    have hpα : eY₀.symm (u, 0) + adjointAut α (eY₀.symm (v, 0)) =
        eY₀.symm (u + adjointAut αR v, 0) := by rw [hadj_fst, ← map_add]; simp
    have hmα : eY₀.symm (u, 0) - adjointAut α (eY₀.symm (v, 0)) =
        eY₀.symm (u - adjointAut αR v, 0) := by rw [hadj_fst, ← map_sub]; simp
    rwa [hp, hm, hpα, hmα] at h
  obtain ⟨hγ₁_sym, hγ₂_sym, _, _, _, _⟩ :=
    isSymmetricLCAGaussian_of_nonneg_charFun_piReal hIadd_R
      (fun s ↦ by rw [hcf_fst]; exact ⟨(hnonneg₁ _).2, (hnonneg₁ _).1⟩)
      (fun s ↦ by rw [hcf_fst]; exact ⟨(hnonneg₂ _).2, (hnonneg₂ _).1⟩)
      heq_R
  let cK := AddSubgroup.connectedComponentOfZero K
  have hcK_closed : IsClosed (cK : Set K) := isClosed_connectedComponent
  have _ : CompactSpace (K ⧸ cK) := inferInstance
  have _ : T1Space (K ⧸ cK) := QuotientAddGroup.t1Space_iff.mpr hcK_closed
  have hNoTwoL : ∀ l : DualGroup K, 2 • l = 0 → l = 0 := fun l hl2 ↦ by
    have htors : l ∈ AddCommGroup.torsion (DualGroup K) := by
      rw [AddCommGroup.mem_torsion]
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, hl2⟩
    rw [← annihilatorDual_connectedComponentOfZero_eq_torsion] at htors
    let ψ := (quotientDualEquiv cK hcK_closed).symm ⟨l, htors⟩
    obtain ⟨m, _, hm_odd, hm_kill⟩ := ((isOddPadicProduct_iff_pontryaginDual (K ⧸ cK)).mp hK).1 ψ
    have hml : m • l = 0 := by
      have h1 := congrArg (quotientDualEquiv cK hcK_closed) hm_kill
      rw [map_nsmul, map_zero, (quotientDualEquiv cK hcK_closed).apply_symm_apply] at h1
      exact congrArg Subtype.val h1
    have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm_odd
    exact AddSubgroup.mem_bot.mp (AddSubgroup.mem_of_nsmul_mem_of_coprime (H := ⊥)
      (AddSubgroup.mem_bot.mpr hl2) (AddSubgroup.mem_bot.mpr hml) hcop)
  have hann_Kemb : ∀ y : DualGroup X₀, y ∈ annihilatorDual K_emb ↔ (eY₀ y).2 = 0 := fun y ↦ by
    obtain ⟨⟨s, l⟩, rfl⟩ := eY₀.symm.surjective y
    rw [eY₀.apply_symm_apply, mem_annihilatorDual]
    constructor
    · intro h
      refine dualGroup_ext fun k ↦ ?_
      have hk := h (0, k) ⟨rfl, trivial⟩
      rw [charPair_dualProdEquiv_symm, charPair_zero_left, one_mul] at hk
      rw [charPair_zero_right]
      exact hk
    · rintro rfl ⟨x, k⟩ ⟨rfl, _⟩
      rw [charPair_dualProdEquiv_symm, charPair_zero_left, charPair_zero_right, mul_one]
  have hR_α : (annihilatorDual K_emb).map (adjointAut α).toAddMonoidHom = annihilatorDual K_emb :=
    annihilatorDual_map_adjointAut_of_map_eq hKemb_α
  have hR_add : (annihilatorDual K_emb).map (adjointAut hIadd.equiv).toAddMonoidHom =
      annihilatorDual K_emb :=
    annihilatorDual_map_adjointAut_of_map_eq hKemb_add
  have hR_sub : (annihilatorDual K_emb).map (adjointAut hIsub.equiv).toAddMonoidHom =
      annihilatorDual K_emb :=
    annihilatorDual_map_adjointAut_of_map_eq hKemb_sub
  let φ_add : DualGroup X₀ ≃ₜ+ DualGroup X₀ := adjointAut hIadd.equiv
  let φ_sub : DualGroup X₀ ≃ₜ+ DualGroup X₀ := adjointAut hIsub.equiv
  have hφ_add_apply : ∀ y, φ_add y = y + adjointAut α y := adjointAut_equiv_id_add hIadd
  have hφ_sub_apply : ∀ y, φ_sub y = y - adjointAut α y := adjointAut_equiv_id_sub hIsub
  let f₁ : DualGroup X₀ → ℝ := fun y ↦ (lcaCharFun ν₁ y).re
  let f₂ : DualGroup X₀ → ℝ := fun y ↦ (lcaCharFun ν₂ y).re
  have hmul_re : ∀ a b : DualGroup X₀,
      (lcaCharFun ν₁ a * lcaCharFun ν₂ b).re = f₁ a * f₂ b := fun a b ↦ by
    rw [Complex.mul_re, (hnonneg₁ a).2, (hnonneg₂ b).2, mul_zero, sub_zero]
  have heq4 : ∀ y, f₁ (φ_sub y) = f₁ (φ_add y) * f₂ (2 • adjointAut α y) := fun y ↦ by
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
  have heq5 : ∀ y, f₂ (φ_sub y) = f₁ (2 • y) * f₂ (φ_add y) := fun y ↦ by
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
  let b : DualGroup X₀ → DualGroup X₀ := fun y ↦ φ_add (φ_sub.symm y)
  let c : DualGroup X₀ → DualGroup X₀ := fun y ↦ 2 • adjointAut α (φ_sub.symm y)
  let d : DualGroup X₀ → DualGroup X₀ := fun y ↦ 2 • φ_sub.symm y
  have heq6 : ∀ y, f₁ y = f₁ (b y) * f₂ (c y) := fun y ↦ by
    simpa [b, c, φ_sub.apply_symm_apply] using heq4 (φ_sub.symm y)
  have heq7 : ∀ y, f₂ y = f₁ (d y) * f₂ (b y) := fun y ↦ by
    simpa [b, d, φ_sub.apply_symm_apply] using heq5 (φ_sub.symm y)
  have hmem_inv : ∀ (ψ : DualGroup X₀ ≃ₜ+ DualGroup X₀)
      (_ : (annihilatorDual K_emb).map ψ.toAddMonoidHom = annihilatorDual K_emb)
      {y : DualGroup X₀}, (eY₀ (ψ y)).2 = 0 ↔ (eY₀ y).2 = 0 := fun ψ hψ {y} ↦ by
    rw [← hann_Kemb, ← hann_Kemb]
    refine ⟨fun h ↦ ?_, fun h ↦ hψ.le ⟨y, h, rfl⟩⟩
    obtain ⟨w, hw, hw_eq⟩ := hψ.ge h
    exact ψ.injective hw_eq ▸ hw
  have hφ_sub_symm_ne : ∀ {y}, (eY₀ y).2 ≠ 0 → (eY₀ (φ_sub.symm y)).2 ≠ 0 := fun {y} hy h0 ↦
    hy (by
      have h := (hmem_inv φ_sub hR_sub (y := φ_sub.symm y)).mpr h0
      rwa [φ_sub.apply_symm_apply] at h)
  have hb_ne : ∀ {y}, (eY₀ y).2 ≠ 0 → (eY₀ (b y)).2 ≠ 0 := fun {y} hy h0 ↦
    hφ_sub_symm_ne hy ((hmem_inv φ_add hR_add).mp h0)
  have hc_ne : ∀ {y}, (eY₀ y).2 ≠ 0 → (eY₀ (c y)).2 ≠ 0 := fun {y} hy h0 ↦ by
    have h2 : 2 • (eY₀ (adjointAut α (φ_sub.symm y))).2 = 0 := by
      simpa [c, map_nsmul] using h0
    exact hφ_sub_symm_ne hy ((hmem_inv (adjointAut α) hR_α).mp (hNoTwoL _ h2))
  have hd_ne : ∀ {y}, (eY₀ y).2 ≠ 0 → (eY₀ (d y)).2 ≠ 0 := fun {y} hy h0 ↦ by
    have h2 : 2 • (eY₀ (φ_sub.symm y)).2 = 0 := by simpa [d, map_nsmul] using h0
    exact hφ_sub_symm_ne hy (hNoTwoL _ h2)
  have hne1 : ∀ y : DualGroup X₀, y ≠ 0 → lcaCharFun ν₁ y ≠ 1 := fun y hy h1 ↦
    hy (AddSubgroup.mem_bot.mp (hbot₁ ▸ mem_charFunOneSubgroup.mpr h1))
  obtain ⟨C, hC_nn, hC_lt, hC_bound0⟩ := exists_charFun_re_le_of_piReal_prod_compact hac₁ hne1
  have hC_bound : ∀ {y : DualGroup X₀}, (eY₀ y).2 ≠ 0 → f₁ y ≤ C := fun {y} hy ↦ by
    obtain ⟨⟨s, l⟩, rfl⟩ := eY₀.symm.surjective y
    rw [eY₀.apply_symm_apply] at hy
    obtain ⟨ξ, rfl⟩ := (piRealDualEquiv n).surjective s
    exact hC_bound0 ξ l hy
  have hpow_bound : ∀ (m : ℕ) {y : DualGroup X₀}, (eY₀ y).2 ≠ 0 →
      f₁ y ≤ C ^ (2 ^ m) ∧ f₂ y ≤ C ^ (2 ^ m) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [pow_zero, pow_one]
      refine ⟨hC_bound hy, ?_⟩
      rw [heq7 y]
      calc f₁ (d y) * f₂ (b y) ≤ C * 1 :=
            mul_le_mul (hC_bound (hd_ne hy)) (lcaCharFun_re_le_one ν₂ (b y))
              (hnonneg₂ (b y)).1 hC_nn
        _ = C := mul_one C
    | succ m ih =>
      intro y hy
      have hpow_split : C ^ (2 ^ (m + 1)) = C ^ (2 ^ m) * C ^ (2 ^ m) := by
        rw [pow_succ, mul_two, pow_add]
      rw [hpow_split]
      refine ⟨?_, ?_⟩
      · rw [heq6 y]
        exact mul_le_mul (ih (hb_ne hy)).1 (ih (hc_ne hy)).2
          (hnonneg₂ (c y)).1 (pow_nonneg hC_nn _)
      · rw [heq7 y]
        exact mul_le_mul (ih (hd_ne hy)).1 (ih (hb_ne hy)).2
          (hnonneg₂ (b y)).1 (pow_nonneg hC_nn _)
  have htend : Tendsto (fun m : ℕ ↦ C ^ (2 ^ m)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hC_nn hC_lt).comp
      (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)
  have hf_zero : ∀ {y : DualGroup X₀}, (eY₀ y).2 ≠ 0 →
      lcaCharFun ν₁ y = 0 ∧ lcaCharFun ν₂ y = 0 := fun {y} hy ↦ by
    have hf1_eq : f₁ y = 0 :=
      le_antisymm (ge_of_tendsto' htend fun m ↦ (hpow_bound m hy).1) (hnonneg₁ y).1
    have hf2_eq : f₂ y = 0 :=
      le_antisymm (ge_of_tendsto' htend fun m ↦ (hpow_bound m hy).2) (hnonneg₂ y).1
    exact ⟨Complex.ext hf1_eq (hnonneg₁ y).2, Complex.ext hf2_eq (hnonneg₂ y).2⟩
  refine ⟨γ₁, γ₂, hγ₁_sym, hγ₂_sym,
    eq_of_lcaCharFun_eq (funext fun y ↦ ?_),
    eq_of_lcaCharFun_eq (funext fun y ↦ ?_)⟩
  · obtain ⟨⟨s, l⟩, rfl⟩ := eY₀.symm.surjective y
    rw [lcaCharFun_prod]
    by_cases hl : l = 0
    · subst hl
      rw [(lcaCharFun_haarDist K 0).1 rfl, mul_one, ← hcf_fst]
    · have hy_ne : (eY₀ (eY₀.symm (s, l))).2 ≠ 0 := by rwa [eY₀.apply_symm_apply]
      rw [(hf_zero hy_ne).1, (lcaCharFun_haarDist K l).2 hl, mul_zero]
  · obtain ⟨⟨s, l⟩, rfl⟩ := eY₀.symm.surjective y
    rw [lcaCharFun_prod]
    by_cases hl : l = 0
    · subst hl
      rw [(lcaCharFun_haarDist K 0).1 rfl, mul_one, ← hcf_fst]
    · have hy_ne : (eY₀ (eY₀.symm (s, l))).2 ≠ 0 := by rwa [eY₀.apply_symm_apply]
      rw [(hf_zero hy_ne).2, (lcaCharFun_haarDist K l).2 hl, mul_zero]

/-- Characterization of symmetric product distributions $\gamma_j \times m_{G_K}$ on
$X_0 = \mathbb{R}^n \times K$ ($D = \{0\}$ case of Theorem 4.1): if $K$ is a second-countable
compact Hausdorff Abelian group with $K / c_K \simeq \mathbf{P}_{p > 2}(\Delta_p^{n_p} \times F_p)$,
$\alpha \in \mathrm{Aut}(X_0)$ satisfies $I \pm \alpha \in \mathrm{Aut}(X_0)$, $\nu_1, \nu_2$ are
probability distributions on $X_0$ with nonnegative real characteristic functions, $\hat{\nu}_1$
is even, $\nu_1$ has a non-zero absolutely continuous component with respect to $m_{X_0}$, and
`CharFunFunctionalEq α ν₁ ν₂` holds, then there exist symmetric Gaussian distributions
$\gamma_1, \gamma_2$ on $\mathbb{R}^n$ and an open subgroup $G_K \le K$ such that
$\nu_j = \gamma_j \times m_{G_K}$ ($j = 1, 2$) and
$\alpha(\mathbb{R}^n \times G_K) = \mathbb{R}^n \times G_K$. -/
theorem eq_gaussian_prod_openAddSubgroup_haar_of_piReal_prod_compact {n : ℕ} {K : Type*}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (hK : IsOddPadicProduct (K ⧸ AddSubgroup.connectedComponentOfZero K))
    (α : ((Fin n → ℝ) × K) ≃ₜ+ ((Fin n → ℝ) × K))
    (hIadd : IsTopAut (fun x ↦ x + α x))
    (hIsub : IsTopAut (fun x ↦ x - α x))
    {mX₀ : Measure ((Fin n → ℝ) × K)} [mX₀.IsAddHaarMeasure]
    (ν₁ ν₂ : Measure ((Fin n → ℝ) × K)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hac₁ : HasNonzeroACPart ν₁ mX₀)
    (hnonneg₁ : ∀ y, 0 ≤ (lcaCharFun ν₁ y).re ∧ (lcaCharFun ν₁ y).im = 0)
    (hnonneg₂ : ∀ y, 0 ≤ (lcaCharFun ν₂ y).re ∧ (lcaCharFun ν₂ y).im = 0)
    (hneg₁ : ∀ y, lcaCharFun ν₁ (-y) = lcaCharFun ν₁ y)
    (heq : CharFunFunctionalEq α ν₁ ν₂) :
    ∃ (γ₁ γ₂ : Measure (Fin n → ℝ)) (G_K : OpenAddSubgroup K),
      IsSymmetricLCAGaussian γ₁ ∧ IsSymmetricLCAGaussian γ₂ ∧
      ν₁ = γ₁.prod (subgroupHaar G_K.toAddSubgroup) ∧
      ν₂ = γ₂.prod (subgroupHaar G_K.toAddSubgroup) ∧
      ((⊤ : AddSubgroup (Fin n → ℝ)).prod G_K.toAddSubgroup).map α.toAddMonoidHom =
        (⊤ : AddSubgroup (Fin n → ℝ)).prod G_K.toAddSubgroup := by
  let X₀ := (Fin n → ℝ) × K
  let eY₀ := dualProdEquiv (Fin n → ℝ) K
  let cX₀ := AddSubgroup.connectedComponentOfZero X₀
  have hcX₀_closed : IsClosed (cX₀ : Set X₀) := isClosed_connectedComponent
  have _ : IsClosed (cX₀ : Set X₀) := hcX₀_closed
  have _ : T1Space (X₀ ⧸ cX₀) := QuotientAddGroup.t1Space_iff.mpr hcX₀_closed
  have hQuot₀ : IsOddPadicProduct (X₀ ⧸ cX₀) :=
    isOddPadicProduct_of_equiv (piRealProdQuotientConnectedEquiv K) hK
  have _ : CompactSpace (X₀ ⧸ cX₀) :=
    (piRealProdQuotientConnectedEquiv K).toHomeomorph.symm.compactSpace
  have hcX₀_α : cX₀.map α.toAddMonoidHom = cX₀ := connectedComponentOfZero_map_aut α
  have hcX₀_add : cX₀.map hIadd.equiv.toAddMonoidHom = cX₀ :=
    connectedComponentOfZero_map_aut hIadd.equiv
  let αQ : (X₀ ⧸ cX₀) ≃ₜ+ (X₀ ⧸ cX₀) := quotientAut α cX₀ hcX₀_α
  have hαQ_add : IsTopAut (fun q : X₀ ⧸ cX₀ ↦ q + αQ q) :=
    isTopAut_id_add_quotientAut hcX₀_α hIadd hcX₀_add
  let ν₁Q : Measure (X₀ ⧸ cX₀) := ν₁.map (QuotientAddGroup.mk' cX₀)
  let ν₂Q : Measure (X₀ ⧸ cX₀) := ν₂.map (QuotientAddGroup.mk' cX₀)
  have hν₁Q_nn : ∀ ψ : DualGroup (X₀ ⧸ cX₀),
      0 ≤ (lcaCharFun ν₁Q ψ).re ∧ (lcaCharFun ν₁Q ψ).im = 0 := fun ψ ↦ by
    let y := quotientDualEquiv cX₀ hcX₀_closed ψ
    have hy : lcaCharFun ν₁Q ψ = lcaCharFun ν₁ y.1 := by
      rw [lcaCharFun_map_quotientMk hcX₀_closed ν₁ y,
        (quotientDualEquiv cX₀ hcX₀_closed).symm_apply_apply]
    rw [hy]; exact hnonneg₁ y.1
  have hν₂Q_nn : ∀ ψ : DualGroup (X₀ ⧸ cX₀),
      0 ≤ (lcaCharFun ν₂Q ψ).re ∧ (lcaCharFun ν₂Q ψ).im = 0 := fun ψ ↦ by
    let y := quotientDualEquiv cX₀ hcX₀_closed ψ
    have hy : lcaCharFun ν₂Q ψ = lcaCharFun ν₂ y.1 := by
      rw [lcaCharFun_map_quotientMk hcX₀_closed ν₂ y,
        (quotientDualEquiv cX₀ hcX₀_closed).symm_apply_apply]
    rw [hy]; exact hnonneg₂ y.1
  obtain ⟨hQ_eq, _, hQ_img⟩ := charFun_eq_and_zero_or_one_of_oddProfinite hQuot₀ αQ hαQ_add
    hν₁Q_nn hν₂Q_nn (heq.map_quotientMk hcX₀_closed hcX₀_α)
  have _ : DiscreteTopology (DualGroup K) := discreteTopology_dualGroup_of_compact K
  have hpos : 0 < mX₀ ν₁.support := hac₁.measure_support_pos
  have hnhds : ν₁.support - ν₁.support ∈ 𝓝 (0 : X₀) :=
    MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos mX₀ ν₁.support
      Measure.isClosed_support.measurableSet hpos
  let H₀ : AddSubgroup X₀ := AddSubgroup.closure ν₁.support
  have hsub : ν₁.support - ν₁.support ⊆ (H₀ : Set X₀) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact H₀.sub_mem (AddSubgroup.subset_closure ha) (AddSubgroup.subset_closure hb)
  have hH₀_open : IsOpen (H₀ : Set X₀) :=
    AddSubgroup.isOpen_of_mem_nhds H₀ (Filter.mem_of_superset hnhds hsub)
  have hH₀_le : H₀ ≤ annihilatorPrimal (charFunOneSubgroup ν₁) :=
    (AddSubgroup.closure_le _).mpr (support_subset_annihilatorPrimal_charFunOneSubgroup ν₁)
  have hE₀_le_ann : charFunOneSubgroup ν₁ ≤ annihilatorDual H₀ :=
    fun y hy x hx ↦ hH₀_le hx y hy
  have hAnn_cpt : IsCompact (annihilatorDual H₀ : Set (DualGroup X₀)) :=
    isCompact_annihilatorDual_of_isOpen hH₀_open
  have hAnn_fst_zero : ∀ y ∈ annihilatorDual H₀, (eY₀ y).1 = 0 := fun y hy ↦ by
    let S₁ : Set (DualGroup (Fin n → ℝ)) :=
      (Prod.fst ∘ eY₀) '' (annihilatorDual H₀ : Set (DualGroup X₀))
    have hS₁_cpt : IsCompact S₁ := hAnn_cpt.image (continuous_fst.comp eY₀.continuous)
    exact eq_zero_dualPiReal_of_forall_nsmul_mem_isCompact hS₁_cpt fun m ↦
      ⟨m • y, (annihilatorDual H₀).nsmul_mem hy m, by simp [map_nsmul]⟩
  let S₂ : Set (DualGroup K) := (Prod.snd ∘ eY₀) '' (annihilatorDual H₀ : Set (DualGroup X₀))
  have hS₂_fin : S₂.Finite :=
    (hAnn_cpt.image (continuous_snd.comp eY₀.continuous)).finite_of_discrete
  let E₀ : AddSubgroup (DualGroup X₀) := charFunOneSubgroup ν₁
  have hE₀_fin : Finite E₀ := by
    let _ : Finite S₂ := hS₂_fin.to_subtype
    refine Finite.of_injective
      (fun y : E₀ ↦ (⟨(eY₀ y.1).2, ⟨y.1, hE₀_le_ann y.2, rfl⟩⟩ : S₂))
      fun a b h ↦ Subtype.ext (eY₀.injective (Prod.ext ?_ (Subtype.mk.inj h)))
    rw [hAnn_fst_zero a.1 (hE₀_le_ann a.2), hAnn_fst_zero b.1 (hE₀_le_ann b.2)]
  let _ : Finite E₀ := hE₀_fin
  have hE₀_le_ann_cX₀ : E₀ ≤ annihilatorDual cX₀ := fun y hy ↦ by
    have hy_ann : y ∈ annihilatorDual H₀ := hE₀_le_ann hy
    have hy1 : (eY₀ y).1 = 0 := hAnn_fst_zero y hy_ann
    let l := (eY₀ y).2
    have hl_tors : l ∈ AddCommGroup.torsion (DualGroup K) := by
      let subL : AddSubgroup (DualGroup K) :=
        (annihilatorDual H₀).map ((AddMonoidHom.snd _ _).comp eY₀.toAddMonoidHom)
      have hsubL_fin : Finite subL := by
        have hsub_eq : (subL : Set (DualGroup K)) = S₂ := by
          ext z; simp [subL, S₂]; rfl
        exact Set.finite_coe_iff.mpr (hsub_eq ▸ hS₂_fin)
      let _ : Finite subL := hsubL_fin
      let z : subL := ⟨l, ⟨y, hy_ann, rfl⟩⟩
      obtain ⟨m, hm_pos, hmz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite z)
      rw [AddCommGroup.mem_torsion]
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm_pos, congrArg Subtype.val hmz⟩
    rw [← annihilatorDual_connectedComponentOfZero_eq_torsion] at hl_tors
    intro ⟨x, k⟩ hxk
    dsimp only [cX₀] at hxk
    rw [connectedComponentOfZero_piReal_prod] at hxk
    have hy_eq : y = eY₀.symm (0, l) :=
      eY₀.injective (by rw [eY₀.apply_symm_apply]; exact Prod.ext hy1 rfl)
    rw [hy_eq, charPair_dualProdEquiv_symm, charPair_zero_right, one_mul]
    exact hl_tors k hxk.2
  have hE₀_le_E₂ : E₀ ≤ charFunOneSubgroup ν₂ := fun y hy ↦ by
    have hy_ann := hE₀_le_ann_cX₀ hy
    rw [mem_charFunOneSubgroup, lcaCharFun_map_quotientMk hcX₀_closed ν₂ ⟨y, hy_ann⟩,
      ← hQ_eq _, ← lcaCharFun_map_quotientMk hcX₀_closed ν₁ ⟨y, hy_ann⟩]
    exact hy
  have hE₀_α_mem : ∀ y ∈ E₀, adjointAut α y ∈ E₀ := fun y hy ↦ by
    have hy_ann := hE₀_le_ann_cX₀ hy
    let ψ := (quotientDualEquiv cX₀ hcX₀_closed).symm ⟨y, hy_ann⟩
    have hψ_mem : ψ ∈ {w : DualGroup (X₀ ⧸ cX₀) | lcaCharFun ν₁Q w = 1 ∧ lcaCharFun ν₂Q w = 1} :=
      ⟨(lcaCharFun_map_quotientMk hcX₀_closed ν₁ ⟨y, hy_ann⟩).symm.trans hy,
        (lcaCharFun_map_quotientMk hcX₀_closed ν₂ ⟨y, hy_ann⟩).symm.trans (hE₀_le_E₂ hy)⟩
    have hadj_ψ : adjointAut αQ ψ ∈
        {w : DualGroup (X₀ ⧸ cX₀) | lcaCharFun ν₁Q w = 1 ∧ lcaCharFun ν₂Q w = 1} := by
      rw [← hQ_img]; exact ⟨ψ, hψ_mem, rfl⟩
    let z := quotientDualEquiv cX₀ hcX₀_closed (adjointAut αQ ψ)
    have hz_val : z.1 = adjointAut α y := by
      dsimp [z, αQ, ψ]
      rw [coe_quotientDualEquiv_adjointAut_quotientAut,
        (quotientDualEquiv cX₀ hcX₀_closed).apply_symm_apply]
    rw [mem_charFunOneSubgroup, ← hz_val, lcaCharFun_map_quotientMk hcX₀_closed ν₁ z,
      (quotientDualEquiv cX₀ hcX₀_closed).symm_apply_apply]
    exact hadj_ψ.1
  have hE₀_α : E₀.map (adjointAut α).toAddMonoidHom = E₀ :=
    map_aut_eq_of_finite_of_le hE₀_fin (adjointAut α).toAddEquiv hE₀_α_mem
  have hE₀_add : E₀.map (adjointAut hIadd.equiv).toAddMonoidHom = E₀ :=
    map_aut_eq_of_finite_of_le hE₀_fin (adjointAut hIadd.equiv).toAddEquiv fun y hy ↦ by
      change adjointAut hIadd.equiv y ∈ E₀
      rw [adjointAut_equiv_id_add hIadd]
      exact E₀.add_mem hy (hE₀_α_mem y hy)
  have hE₀_sub : E₀.map (adjointAut hIsub.equiv).toAddMonoidHom = E₀ :=
    map_aut_eq_of_finite_of_le hE₀_fin (adjointAut hIsub.equiv).toAddEquiv fun y hy ↦ by
      change adjointAut hIsub.equiv y ∈ E₀
      rw [adjointAut_equiv_id_sub hIsub]
      exact E₀.sub_mem hy (hE₀_α_mem y hy)
  let E_K : AddSubgroup (DualGroup K) :=
    E₀.map ((AddMonoidHom.snd _ _).comp eY₀.toAddMonoidHom)
  have hEK_fin : (E_K : Set (DualGroup K)).Finite := by
    have heq_set : (E_K : Set (DualGroup K)) = (Prod.snd ∘ eY₀) '' (E₀ : Set (DualGroup X₀)) := by
      ext l; simp [E_K]; rfl
    rw [heq_set]
    exact (Set.finite_coe_iff.mp hE₀_fin).image _
  let G_K : OpenAddSubgroup K :=
    ⟨annihilatorPrimal E_K, isOpen_annihilatorPrimal_of_isCompact hEK_fin.isCompact⟩
  have hann_E₀ : annihilatorPrimal E₀ =
      (⊤ : AddSubgroup (Fin n → ℝ)).prod G_K.toAddSubgroup := by
    ext ⟨x, k⟩
    rw [mem_annihilatorPrimal, AddSubgroup.mem_prod]
    constructor
    · intro h
      refine ⟨trivial, fun l hl ↦ ?_⟩
      obtain ⟨y, hy, rfl⟩ := hl
      have hy1 : (eY₀ y).1 = 0 := hAnn_fst_zero y (hE₀_le_ann hy)
      have hy_eq : y = eY₀.symm (0, (eY₀ y).2) :=
        eY₀.injective (by rw [eY₀.apply_symm_apply]; exact Prod.ext hy1 rfl)
      have hk := h y hy
      rw [hy_eq, charPair_dualProdEquiv_symm] at hk
      dsimp only at hk
      rw [charPair_zero_right, one_mul] at hk
      exact hk
    · rintro ⟨_, hk⟩ y hy
      have hy1 : (eY₀ y).1 = 0 := hAnn_fst_zero y (hE₀_le_ann hy)
      have hy_eq : y = eY₀.symm (0, (eY₀ y).2) :=
        eY₀.injective (by rw [eY₀.apply_symm_apply]; exact Prod.ext hy1 rfl)
      rw [hy_eq, charPair_dualProdEquiv_symm]
      dsimp only
      rw [charPair_zero_right, one_mul]
      exact hk (eY₀ y).2 ⟨y, hy, rfl⟩
  have hE₀_closed : IsClosed (E₀ : Set (DualGroup X₀)) :=
    (Set.finite_coe_iff.mp hE₀_fin).isClosed
  let H_sub : AddSubgroup X₀ := (⊤ : AddSubgroup (Fin n → ℝ)).prod G_K.toAddSubgroup
  have hH_open_set : IsOpen (H_sub : Set X₀) := isOpen_univ.prod G_K.isOpen
  let H_open : OpenAddSubgroup X₀ := ⟨H_sub, hH_open_set⟩
  have hH_closed : IsClosed (H_sub : Set X₀) := by
    dsimp only [H_sub]; rw [← hann_E₀]; exact isClosed_annihilatorPrimal E₀
  have hH_α : H_sub.map α.toAddMonoidHom = H_sub := by
    dsimp only [H_sub]; rw [← hann_E₀]
    exact (map_aut_annihilatorPrimal_eq_iff hE₀_closed α).mpr hE₀_α
  have hH_add : H_sub.map hIadd.equiv.toAddMonoidHom = H_sub := by
    dsimp only [H_sub]; rw [← hann_E₀]
    exact (map_aut_annihilatorPrimal_eq_iff hE₀_closed hIadd.equiv).mpr hE₀_add
  have hH_sub : H_sub.map hIsub.equiv.toAddMonoidHom = H_sub := by
    dsimp only [H_sub]; rw [← hann_E₀]
    exact (map_aut_annihilatorPrimal_eq_iff hE₀_closed hIsub.equiv).mpr hE₀_sub
  have hsupp₁ : ν₁ (H_sub : Set X₀)ᶜ = 0 := by
    dsimp only [H_sub]; rw [← hann_E₀]; exact measure_compl_annihilatorPrimal_charFunOneSubgroup ν₁
  have hsupp₂ : ν₂ (H_sub : Set X₀)ᶜ = 0 := by
    have hle_H : annihilatorPrimal (charFunOneSubgroup ν₂) ≤ H_sub := by
      dsimp only [H_sub]; rw [← hann_E₀]; exact annihilatorPrimal_antitone hE₀_le_E₂
    exact measure_mono_null (compl_subset_compl.mpr hle_H)
      (measure_compl_annihilatorPrimal_charFunOneSubgroup ν₂)
  let αH : H_sub ≃ₜ+ H_sub := restrictAut α H_sub hH_α
  have hIadd_H : IsTopAut (fun z : H_sub ↦ z + αH z) :=
    isTopAut_id_add_restrictAut hH_α hIadd hH_add
  have hIsub_H : IsTopAut (fun z : H_sub ↦ z - αH z) :=
    isTopAut_id_sub_restrictAut hH_α hIsub hH_sub
  let ν₁H : Measure H_sub := ν₁.comap ((↑) : H_sub → X₀)
  let ν₂H : Measure H_sub := ν₂.comap ((↑) : H_sub → X₀)
  have _ : IsProbabilityMeasure ν₁H := isProbabilityMeasure_comap_subtype hH_closed hsupp₁
  have _ : IsProbabilityMeasure ν₂H := isProbabilityMeasure_comap_subtype hH_closed hsupp₂
  have hac₁_H : HasNonzeroACPart ν₁H (mX₀.comap ((↑) : H_open → X₀)) :=
    HasNonzeroACPart.comap_openAddSubgroup H_open hsupp₁ hac₁
  have _ : (mX₀.comap ((↑) : H_sub → X₀)).IsAddHaarMeasure :=
    OpenAddSubgroup.instIsAddHaarMeasureComap mX₀ H_open
  have heq_H : CharFunFunctionalEq αH ν₁H ν₂H :=
    heq.comap_of_isClosed hH_closed hH_α hsupp₁ hsupp₂
  have hbot_H : charFunOneSubgroup ν₁H = ⊥ := by
    rw [eq_bot_iff]
    intro ψ hψ
    obtain ⟨y, hy⟩ := exists_charPair_extension_of_isClosed hH_closed ψ
    have hy1 : y ∈ E₀ := by
      rw [mem_charFunOneSubgroup, ← lcaCharFun_comap_of_extension hH_closed hsupp₁ hy]
      exact hψ
    refine AddSubgroup.mem_bot.mpr (dualGroup_ext fun z ↦ ?_)
    rw [← hy z, charPair_zero_right]
    have hzH : z.1 ∈ annihilatorPrimal E₀ := hann_E₀.symm ▸ z.2
    exact hzH y hy1
  let eSub := topProdSubgroupEquiv (E := Fin n → ℝ) G_K.toAddSubgroup
  let X₀' := (Fin n → ℝ) × G_K.toAddSubgroup
  let α' : X₀' ≃ₜ+ X₀' := (eSub.trans αH).trans eSub.symm
  have hIadd' : IsTopAut (fun z : X₀' ↦ z + α' z) := conjugate_isTopAut_id_add eSub hIadd_H
  have hIsub' : IsTopAut (fun z : X₀' ↦ z - α' z) := conjugate_isTopAut_id_sub eSub hIsub_H
  let ν₁' : Measure X₀' := ν₁H.map eSub.symm
  let ν₂' : Measure X₀' := ν₂H.map eSub.symm
  have _ : IsProbabilityMeasure ν₁' :=
    (Measure.isProbabilityMeasure_map_iff eSub.symm.continuous.measurable.aemeasurable).mpr
      inferInstance
  have _ : IsProbabilityMeasure ν₂' :=
    (Measure.isProbabilityMeasure_map_iff eSub.symm.continuous.measurable.aemeasurable).mpr
      inferInstance
  let m' : Measure X₀' := (mX₀.comap ((↑) : H_sub → X₀)).map eSub.symm
  have _ : m'.IsAddHaarMeasure := inferInstance
  have hac₁' : HasNonzeroACPart ν₁' m' := hasNonzeroACPart_map_equiv eSub.symm.toHomeomorph hac₁_H
  let eSubDual := dualEquivOfTopAddEquiv eSub.symm
  have hnn₁' : ∀ ψ : DualGroup X₀', 0 ≤ (lcaCharFun ν₁' ψ).re ∧ (lcaCharFun ν₁' ψ).im = 0 :=
    fun ψ ↦ by
      dsimp only [ν₁']
      rw [lcaCharFun_map_topAddEquiv eSub.symm]
      obtain ⟨y, hy⟩ := exists_charPair_extension_of_isClosed hH_closed (eSubDual ψ)
      rw [lcaCharFun_comap_of_extension hH_closed hsupp₁ hy]
      exact hnonneg₁ y
  have hnn₂' : ∀ ψ : DualGroup X₀', 0 ≤ (lcaCharFun ν₂' ψ).re ∧ (lcaCharFun ν₂' ψ).im = 0 :=
    fun ψ ↦ by
      dsimp only [ν₂']
      rw [lcaCharFun_map_topAddEquiv eSub.symm]
      obtain ⟨y, hy⟩ := exists_charPair_extension_of_isClosed hH_closed (eSubDual ψ)
      rw [lcaCharFun_comap_of_extension hH_closed hsupp₂ hy]
      exact hnonneg₂ y
  have hneg₁' : ∀ ψ : DualGroup X₀', lcaCharFun ν₁' (-ψ) = lcaCharFun ν₁' ψ := fun ψ ↦ by
    dsimp only [ν₁']
    rw [lcaCharFun_map_topAddEquiv eSub.symm, lcaCharFun_map_topAddEquiv eSub.symm, map_neg]
    obtain ⟨y, hy⟩ := exists_charPair_extension_of_isClosed hH_closed (eSubDual ψ)
    have hny : ∀ z : H_sub, charPair z.1 (-y) = charPair z (-eSubDual ψ) := fun z ↦ by
      rw [charPair_neg_right, charPair_neg_right, hy z]
    rw [lcaCharFun_comap_of_extension hH_closed hsupp₁ hny,
      lcaCharFun_comap_of_extension hH_closed hsupp₁ hy, hneg₁ y]
  have heq' : CharFunFunctionalEq α' ν₁' ν₂' := charFunFunctionalEq_map_symm eSub heq_H
  have hbot₁' : charFunOneSubgroup ν₁' = ⊥ := by
    rw [eq_bot_iff]
    intro ψ hψ
    dsimp only [ν₁'] at hψ
    rw [mem_charFunOneSubgroup, lcaCharFun_map_topAddEquiv eSub.symm] at hψ
    have h0 : eSubDual ψ = 0 :=
      AddSubgroup.mem_bot.mp (hbot_H ▸ mem_charFunOneSubgroup.mpr hψ)
    exact eSubDual.map_eq_zero_iff.mp h0
  have hGK_odd : IsOddPadicProduct
      (G_K.toAddSubgroup ⧸ AddSubgroup.connectedComponentOfZero G_K.toAddSubgroup) :=
    isOddPadicProduct_quotient_connectedComponentOfZero_of_open hK G_K
  have _ : CompactSpace G_K.toAddSubgroup := isCompact_iff_compactSpace.mp G_K.isClosed.isCompact
  obtain ⟨γ₁, γ₂, hγ₁, hγ₂, hν₁'_eq, hν₂'_eq⟩ :=
    eq_gaussian_prod_haarDist_of_charFunOneSubgroup_eq_bot hGK_odd α' hIadd' hIsub'
      ν₁' ν₂' hac₁' hnn₁' hnn₂' hneg₁' heq' hbot₁'
  have _ : IsProbabilityMeasure γ₁ := hγ₁.1
  have _ : IsProbabilityMeasure γ₂ := hγ₂.1
  have hcomp_map : (((↑) : H_sub → X₀) ∘ eSub) = Prod.map id G_K.toAddSubgroup.subtype := rfl
  have hback : ∀ (ν : Measure X₀) (hsupp : ν (H_sub : Set X₀)ᶜ = 0)
      (γ : Measure (Fin n → ℝ)) [IsProbabilityMeasure γ],
      (ν.comap ((↑) : H_sub → X₀)).map eSub.symm = γ.prod (haarDist G_K.toAddSubgroup) →
      ν = γ.prod (subgroupHaar G_K.toAddSubgroup) := fun ν hsupp γ _ hmap_eq ↦ by
    have h1 : ν.comap ((↑) : H_sub → X₀) =
        (γ.prod (haarDist G_K.toAddSubgroup)).map eSub := by
      rw [← hmap_eq]
      symm
      calc Measure.map (⇑eSub) (Measure.map (⇑eSub.symm) (ν.comap ((↑) : H_sub → X₀)))
          = Measure.map (eSub ∘ eSub.symm) (ν.comap ((↑) : H_sub → X₀)) :=
              Measure.map_map eSub.continuous.measurable eSub.symm.continuous.measurable
        _ = Measure.map id (ν.comap ((↑) : H_sub → X₀)) := by congr 1
        _ = ν.comap ((↑) : H_sub → X₀) := Measure.map_id
    calc ν = (ν.comap ((↑) : H_sub → X₀)).map ((↑) : H_sub → X₀) :=
            (map_subtype_comap_of_isClosed hH_closed hsupp).symm
      _ = (γ.prod (haarDist G_K.toAddSubgroup)).map (((↑) : H_sub → X₀) ∘ eSub) := by
            rw [h1]
            exact Measure.map_map continuous_subtype_val.measurable
              (eSub.continuous.measurable : Measurable (⇑eSub))
      _ = (γ.prod (haarDist G_K.toAddSubgroup)).map (Prod.map id G_K.toAddSubgroup.subtype) := by
            rw [hcomp_map]
      _ = (γ.map id).prod ((haarDist G_K.toAddSubgroup).map G_K.toAddSubgroup.subtype) :=
            (Measure.map_prod_map γ (haarDist G_K.toAddSubgroup)
              measurable_id continuous_subtype_val.measurable).symm
      _ = γ.prod (subgroupHaar G_K.toAddSubgroup) := by rw [Measure.map_id]; rfl
  exact ⟨γ₁, γ₂, G_K, hγ₁, hγ₂, hback ν₁ hsupp₁ γ₁ hν₁'_eq, hback ν₂ hsupp₂ γ₂ hν₂'_eq, hH_α⟩

end PiRealProdCompact

/-! ### 3. Reduction from $X = \mathbb{R}^n \times (K \times D)$ to $D = \{0\}$ and Theorem 4.1 -/

section GeneralProductTheorem

private lemma isOddPadicProduct_compact_openAddSubgroup_prod_discrete {K D : Type*}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [AddCommGroup D] [TopologicalSpace D] [DiscreteTopology D]
    (hK : IsOddPadicProduct (K ⧸ AddSubgroup.connectedComponentOfZero K))
    (hD : ∀ d : D, 2 • d = 0 → d = 0)
    (N : OpenAddSubgroup (K × D)) (hN_cpt : IsCompact (N : Set (K × D))) :
    let _ : CompactSpace N.toAddSubgroup := isCompact_iff_compactSpace.mp hN_cpt
    IsOddPadicProduct (N.toAddSubgroup ⧸ AddSubgroup.connectedComponentOfZero N.toAddSubgroup) := by
  let _ : CompactSpace N.toAddSubgroup := isCompact_iff_compactSpace.mp hN_cpt
  let Ns := N.toAddSubgroup
  let cK := AddSubgroup.connectedComponentOfZero K
  let cN := AddSubgroup.connectedComponentOfZero Ns
  have hcKD : AddSubgroup.connectedComponentOfZero (K × D) =
      cK.prod (⊥ : AddSubgroup D) := by
    ext ⟨k, d⟩
    rw [AddSubgroup.mem_prod, AddSubgroup.mem_bot]
    change (k, d) ∈ connectedComponent ((0 : K), (0 : D)) ↔
      k ∈ connectedComponent (0 : K) ∧ d = 0
    constructor
    · intro h
      have hk := continuous_fst.image_connectedComponent_subset ((0 : K), (0 : D)) ⟨(k, d), h, rfl⟩
      have hd_mem :=
        continuous_snd.image_connectedComponent_subset ((0 : K), (0 : D)) ⟨(k, d), h, rfl⟩
      have hd0 : connectedComponent (0 : D) ⊆ {(0 : D)} :=
        (isClopen_discrete {(0 : D)}).connectedComponent_subset (Set.mem_singleton 0)
      exact ⟨hk, Set.mem_singleton_iff.mp (hd0 hd_mem)⟩
    · rintro ⟨hk, rfl⟩
      have hpre : IsPreconnected ((connectedComponent (0 : K)) ×ˢ ({(0 : D)} : Set D)) :=
        isPreconnected_connectedComponent.prod isPreconnected_singleton
      exact hpre.subset_connectedComponent
        ⟨mem_connectedComponent, Set.mem_singleton 0⟩ ⟨hk, Set.mem_singleton 0⟩
  have hcKDN : AddSubgroup.connectedComponentOfZero (K × D) ≤ Ns := fun p hp ↦
    IsClopen.connectedComponent_subset
      (⟨N.isClosed, N.isOpen⟩ : IsClopen (Ns : Set (K × D))) N.zero_mem hp
  have hcN_mem : ∀ z : Ns, z ∈ cN ↔ z.1.1 ∈ cK ∧ z.1.2 = 0 := fun z ↦ by
    change z ∈ connectedComponent (0 : Ns) ↔ z.1.1 ∈ cK ∧ z.1.2 = 0
    rw [← AddSubgroup.mem_bot (x := z.1.2), ← AddSubgroup.mem_prod, ← hcKD]
    constructor
    · intro hz
      have himg : ((↑) : Ns → K × D) '' connectedComponent (0 : Ns) ⊆
          connectedComponent (0 : K × D) := by
        simpa using continuous_subtype_val.image_connectedComponent_subset (0 : Ns)
      exact himg ⟨z, hz, rfl⟩
    · intro hz
      have hemb : IsInducing ((↑) : Ns → K × D) := IsInducing.subtypeVal
      let s : Set Ns :=
        ((↑) : Ns → K × D) ⁻¹' (AddSubgroup.connectedComponentOfZero (K × D) : Set _)
      have hs_conn : IsPreconnected s := by
        rw [← hemb.isPreconnected_image]
        have himg_eq : ((↑) : Ns → K × D) '' s =
            (AddSubgroup.connectedComponentOfZero (K × D) : Set (K × D)) := by
          ext p
          exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hp ↦ ⟨⟨p, hcKDN hp⟩, hp, rfl⟩⟩
        rw [himg_eq]
        exact isPreconnected_connectedComponent
      exact hs_conn.subset_connectedComponent (show (0 : Ns) ∈ s from mem_connectedComponent) hz
  let QN := Ns ⧸ cN
  have hcN_closed : IsClosed (cN : Set Ns) := isClosed_connectedComponent
  have _ : CompactSpace QN := inferInstance
  have _ : T1Space QN := QuotientAddGroup.t1Space_iff.mpr hcN_closed
  let πD : QN →+ D :=
    QuotientAddGroup.lift cN ((AddMonoidHom.snd K D).comp Ns.subtype) fun z hz ↦
      (hcN_mem z).mp hz |>.2
  have hπD_cont : Continuous πD :=
    (QuotientAddGroup.isQuotientMap_mk cN).continuous_iff.mpr
      (continuous_snd.comp continuous_subtype_val)
  let K_ker : AddSubgroup QN := πD.ker
  have hKker_open : IsOpen (K_ker : Set QN) :=
    (isOpen_discrete ({(0 : D)} : Set D)).preimage hπD_cont
  have hKker_closed : IsClosed (K_ker : Set QN) := K_ker.isClosed_of_isOpen hKker_open
  have _ : CompactSpace K_ker := isCompact_iff_compactSpace.mp hKker_closed.isCompact
  have _ : DiscreteTopology (QN ⧸ K_ker) := QuotientAddGroup.discreteTopology hKker_open
  have _ : Finite (QN ⧸ K_ker) := finite_of_compact_of_discrete
  have hNoTwo_quot : ∀ u : QN ⧸ K_ker, 2 • u = 0 → u = 0 := fun u hu2 ↦ by
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective u
    have hq2 : 2 • q ∈ K_ker := (QuotientAddGroup.eq_zero_iff (2 • q)).mp hu2
    change πD (2 • q) = 0 at hq2
    rw [map_nsmul] at hq2
    have hq0 : q ∈ K_ker := hD (πD q) hq2
    exact (QuotientAddGroup.eq_zero_iff q).mpr hq0
  let MF : ℕ := Nat.card (QN ⧸ K_ker)
  have hMF_pos : 0 < MF := Nat.card_pos
  have hMF_odd : Odd MF := by
    by_contra hnot_odd
    have hdvd : 2 ∣ MF := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot_odd)
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨u, hu⟩ := exists_prime_addOrderOf_dvd_card' (G := QN ⧸ K_ker) 2 hdvd
    have hu2 : 2 • u = 0 := hu ▸ addOrderOf_nsmul_eq_zero u
    rw [hNoTwo_quot u hu2, addOrderOf_zero] at hu
    omega
  have hMF_mem : ∀ q : QN, MF • q ∈ K_ker := fun q ↦ by
    rw [← QuotientAddGroup.eq_zero_iff]
    change QuotientAddGroup.mk (MF • q) = (0 : QN ⧸ K_ker)
    rw [QuotientAddGroup.mk_nsmul]
    exact card_nsmul_eq_zero'
  let N_K : OpenAddSubgroup K :=
    ⟨Ns.comap (AddMonoidHom.inl K D),
      N.isOpen.preimage (continuous_id.prodMk continuous_const)⟩
  have hNK_odd : IsOddPadicProduct
      (N_K.toAddSubgroup ⧸ AddSubgroup.connectedComponentOfZero N_K.toAddSubgroup) :=
    isOddPadicProduct_quotient_connectedComponentOfZero_of_open hK N_K
  let cNK := AddSubgroup.connectedComponentOfZero N_K.toAddSubgroup
  have hcNK_mem : ∀ k : N_K.toAddSubgroup, k ∈ cNK ↔ k.1 ∈ cK := fun k ↦ by
    have hk_eq := hcN_mem ⟨(k.1, 0), k.2⟩
    change k ∈ connectedComponent (0 : N_K.toAddSubgroup) ↔ k.1 ∈ cK
    refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
    · exact continuous_subtype_val.image_connectedComponent_subset (0 : N_K.toAddSubgroup)
        ⟨k, hk, rfl⟩
    · have hcNK_le : cK ≤ N_K.toAddSubgroup := fun x hx ↦ hcKDN (hcKD.symm ▸ ⟨hx, rfl⟩)
      have hemb : IsInducing ((↑) : N_K.toAddSubgroup → K) := IsInducing.subtypeVal
      let s : Set N_K.toAddSubgroup := ((↑) : N_K.toAddSubgroup → K) ⁻¹' (cK : Set K)
      have hs_conn : IsPreconnected s := by
        rw [← hemb.isPreconnected_image]
        have himg : ((↑) : N_K.toAddSubgroup → K) '' s = (cK : Set K) := by
          ext x
          exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, hcNK_le hx⟩, hx, rfl⟩⟩
        rw [himg]
        exact isPreconnected_connectedComponent
      exact hs_conn.subset_connectedComponent (show (0 : N_K.toAddSubgroup) ∈ s from
        mem_connectedComponent) hk
  let inlNK : N_K.toAddSubgroup →+ K_ker :=
    { toFun := fun k ↦ ⟨QuotientAddGroup.mk ⟨(k.1, 0), k.2⟩, rfl⟩
      map_zero' := Subtype.ext rfl
      map_add' := fun a b ↦ Subtype.ext (by
        change QuotientAddGroup.mk (⟨((a + b).1, 0), (a + b).2⟩ : Ns) =
          QuotientAddGroup.mk ⟨(a.1, 0), a.2⟩ + QuotientAddGroup.mk ⟨(b.1, 0), b.2⟩
        rw [← QuotientAddGroup.mk_add]
        congr 1; ext <;> simp) }
  have hinlNK_cont : Continuous inlNK :=
    (QuotientAddGroup.continuous_mk.comp
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk fun k ↦ k.2)).subtype_mk
      fun _ ↦ rfl
  have hinlNK_surj : Surjective inlNK := by
    rintro ⟨q, hq⟩
    obtain ⟨⟨⟨k, d⟩, hkd⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hd0 : d = 0 := hq
    subst hd0
    exact ⟨⟨k, hkd⟩, rfl⟩
  have hinlNK_ker : inlNK.ker = cNK := by
    ext k
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
    change QuotientAddGroup.mk (⟨(k.1, 0), k.2⟩ : Ns) = 0 ↔ k ∈ cNK
    rw [QuotientAddGroup.eq_zero_iff, hcN_mem, hcNK_mem]
    simp
  let eKerAlg : (N_K.toAddSubgroup ⧸ cNK) ≃+ K_ker :=
    (QuotientAddGroup.quotientAddEquivOfEq hinlNK_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective inlNK hinlNK_surj)
  have heKer_cont : Continuous eKerAlg :=
    (QuotientAddGroup.isQuotientMap_mk cNK).continuous_iff.mpr hinlNK_cont
  have _ : CompactSpace N_K.toAddSubgroup := isCompact_iff_compactSpace.mp N_K.isClosed.isCompact
  have _ : CompactSpace (N_K.toAddSubgroup ⧸ cNK) := inferInstance
  have _ : T2Space K_ker := inferInstance
  let hHomeoKer : (N_K.toAddSubgroup ⧸ cNK) ≃ₜ K_ker :=
    Continuous.homeoOfEquivCompactToT2 (f := eKerAlg.toEquiv) heKer_cont
  let eKerTop : (N_K.toAddSubgroup ⧸ cNK) ≃ₜ+ K_ker :=
    { toAddEquiv := eKerAlg
      continuous_toFun := hHomeoKer.continuous
      continuous_invFun := hHomeoKer.symm.continuous }
  have hKker_odd : IsOddPadicProduct K_ker := isOddPadicProduct_of_equiv eKerTop.symm hNK_odd
  obtain ⟨hKker_tors, hKker_soc⟩ := (isOddPadicProduct_iff_pontryaginDual K_ker).mp hKker_odd
  let res : DualGroup QN →+ DualGroup K_ker :=
    (subgroupDualEquiv K_ker hKker_closed).symm.toAddMonoidHom.comp
      (QuotientAddGroup.mk' (annihilatorDual K_ker))
  have hres_pair : ∀ (ψ : DualGroup QN) (k : K_ker), charPair k (res ψ) = charPair k.1 ψ :=
    fun ψ k ↦ charPair_subgroupDualEquiv_symm_mk hKker_closed ψ k
  have hres_ker : ∀ ψ : DualGroup QN, res ψ = 0 ↔ ψ ∈ annihilatorDual K_ker := fun ψ ↦ by
    dsimp [res]
    rw [AddEquiv.map_eq_zero_iff]
    exact QuotientAddGroup.eq_zero_iff ψ
  have _ : CompactSpace (DualGroup (QN ⧸ K_ker)) := compactSpace_dualGroup_of_discrete (QN ⧸ K_ker)
  have _ : DiscreteTopology (DualGroup (QN ⧸ K_ker)) :=
    discreteTopology_dualGroup_of_compact (QN ⧸ K_ker)
  have _ : Finite (DualGroup (QN ⧸ K_ker)) := finite_of_compact_of_discrete
  have _ : Finite (annihilatorDual K_ker) :=
    Finite.of_equiv (DualGroup (QN ⧸ K_ker)) (quotientDualEquiv K_ker hKker_closed).toEquiv
  refine (isOddPadicProduct_iff_pontryaginDual QN).mpr ⟨fun ψ ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨m₁, hm₁_pos, hm₁_odd, hm₁_kill⟩ := hKker_tors (res ψ)
    refine ⟨MF * m₁, Nat.mul_pos hMF_pos hm₁_pos, hMF_odd.mul hm₁_odd, dualGroup_ext fun q ↦ ?_⟩
    rw [charPair_zero_right, mul_comm MF m₁, mul_nsmul, charPair_nsmul_right, ← charPair_nsmul_left]
    have hq_mem : MF • q ∈ K_ker := hMF_mem q
    rw [← hres_pair (m₁ • ψ) ⟨MF • q, hq_mem⟩, map_nsmul, hm₁_kill, charPair_zero_right]
  · classical
    let S := AddCommGroup.pSocle (DualGroup QN) p.1
    let T := AddCommGroup.pSocle (DualGroup K_ker) p.1
    let _ : Finite T := hKker_soc p
    have hres_S : ∀ s : S, res s.1 ∈ T := fun s ↦ by
      rw [AddCommGroup.mem_pSocle_iff, ← map_nsmul, AddCommGroup.mem_pSocle_iff.mp s.2, map_zero]
    let toPair : S → T × annihilatorDual K_ker := fun s ↦
      let t : T := ⟨res s.1, hres_S s⟩
      have hex : ∃ s' : S, res s'.1 = t.1 := ⟨s, rfl⟩
      let s₀ : S := Classical.choose hex
      have hs₀ : res s₀.1 = res s.1 := Classical.choose_spec hex
      (t, ⟨s.1 - s₀.1, (hres_ker _).mp (by rw [map_sub, hs₀, sub_self])⟩)
    refine Finite.of_injective toPair fun s₁ s₂ h ↦ Subtype.ext ?_
    have ht_eq : (toPair s₁).1 = (toPair s₂).1 := congrArg Prod.fst h
    have hex₁ : ∃ s' : S, res s'.1 = res s₁.1 := ⟨s₁, rfl⟩
    have hex₂ : ∃ s' : S, res s'.1 = res s₂.1 := ⟨s₂, rfl⟩
    have hres_eq : res s₁.1 = res s₂.1 := Subtype.mk.inj ht_eq
    have hchoose_eq : Classical.choose hex₁ = Classical.choose hex₂ := by
      congr 1; exact funext fun _ ↦ propext (by rw [hres_eq])
    have hdiff : s₁.1 - (Classical.choose hex₁).1 = s₂.1 - (Classical.choose hex₂).1 :=
      Subtype.mk.inj (congrArg Prod.snd h)
    rw [hchoose_eq] at hdiff
    exact sub_left_injective hdiff

end GeneralProductTheorem

end Papers.arxiv_2304_00417
