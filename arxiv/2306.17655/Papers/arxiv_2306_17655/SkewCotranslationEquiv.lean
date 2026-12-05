module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, "Groupoid morphisms as an
   algebraic structure for nonautonomous dynamics", arXiv:2306.17655,
   https://arxiv.org/abs/2306.17655. Original paper copyright (c) 2023 the author, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2306_17655.SkewProduct
public import Papers.arxiv_2306_17655.GroupoidCotranslation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Topology.WithTopology

/-!
# Skew-Product and Cotranslation Correspondence

Formalization and sharp topological/algebraic repair of Theorem 3.8 and Remark 3.9 in Section 3 of
Néstor Jara, *Groupoid morphisms as an algebraic structure for nonautonomous dynamics*
(`arXiv:2306.17655`, `main.tex`, lines 360–410).

## Main declarations
- **Bundles**: `PointedTransitiveSkewProduct`, `TransitiveSkewProduct`,
  `ContinuousCotranslation`, `BilateralContinuousCotranslation`,
  `continuousCotranslationEquivBilateral`, `IsSkewProduct.globalStabilizer`.
- **Theorem 3.8 repaired**: `PointedTransitiveSkewProduct.toHomeoFun`,
  `PointedTransitiveSkewProduct.continuous_toHomeoFun_forwardCompactOpen`,
  `PointedTransitiveSkewProduct.continuous_toHomeoFun_bilateral`,
  `PointedTransitiveSkewProduct.toContinuousCotranslation`,
  `PointedTransitiveSkewProduct.toBilateralCotranslation`,
  `ContinuousCotranslation.toSkewMap`,
  `ContinuousCotranslation.toPointedTransitiveSkewProduct`,
  `pointedSkewEquivContinuousCotranslation`,
  `pointedSkewEquivBilateralCotranslation`,
  `pointedSkewEquivContinuousCotranslationOfCompact`,
  `pointedSkewEquivContinuousCotranslationOfLocallyConnected`,
  `pointedSkewEquivBilateralCotranslationOfCompact`,
  `pointedSkewEquivBilateralCotranslationOfLocallyConnected`.
- **Unpointed & autonomous**: `rightShiftRel`, `rightShiftSetoid`,
  `unpointedSkewEquivCotranslationQuotient`,
  `unpointedSkewEquivCotranslationQuotientOfCompact`,
  `unpointedSkewEquivCotranslationQuotientOfLocallyConnected`,
  `isAutonomous_iff_subsingleton_hull`,
  `PointedTransitiveSkewProduct.isAutonomous_iff_subsingleton_hull`,
  `pointedAutonomousSkewProduct`, `pointedShearSkewProduct`,
  `pointedShearSkewProduct_not_subsingleton`,
  `pointedShearSkewProduct_not_autonomous`.
- **Counterexamples**: `dijkstraStep`, `dijkstraCotranslation`,
  `dijkstraBilateralCotranslation`, `dijkstraHull`, `dijkstraAction`,
  `not_continuous_dijkstraAction_one`, `not_isSkewProduct_dijkstraHull`,
  `not_exists_isSkewProduct_dijkstraHull`, `sinShiftCotranslation`,
  `sinShiftCotranslationRightShift`, `sinShiftCotranslation_ne_rightShift`,
  `sinShiftCotranslation_same_unpointed`, `permFinThreeCotranslationFun`,
  `permFinThreeCotranslation`, `permFinThreeSkewProduct`,
  `permFinThree_card_hull`, `permFinThree_globalKernel_eq_bot`,
  `permFinThree_stabilizer_vs_kernel`.

## Source correspondence & errata
Section 3 (`lines 360–410`) of `main.tex` (`arXiv:2306.17655`):
Theorem 3.8 (`lines 363–389`) corresponds to `pointedSkewEquivContinuousCotranslation` (and
specializations) and `unpointedSkewEquivCotranslationQuotient`; Remark 3.9 (,
`lines 391–394`) corresponds to `isAutonomous_iff_subsingleton_hull` and
`pointedAutonomousSkewProduct`. Errata notes:
1. **Inversion continuity**: `σ (h, ψ) (k, x) = ψ (k * h, (ψ (h, ·))⁻¹ (x))` needs continuous
   inversion in `Homeomorph.forwardCompactOpen` (holds for compact Hausdorff or locally compact,
   locally connected Hausdorff `X`; fails on `Homeomorph.dijkstraSet`).
2. **Basepoint and nonemptiness**: unpointed `(Y, σ)` determines `Z` up to `rightShiftRel`
   (`sinShiftCotranslation` vs. `sinShiftCotranslationRightShift`), with `Y.Nonempty`.
3. **Point stabilizer vs. global kernel**: `lines 368–371` write `G / globalKernel` rather than
   `G / stabilizer G ψ₀`; on `Equiv.Perm (Fin 3)` via `permFinThreeCotranslation`, `Nat.card Y = 3`
   while `globalKernel = ⊥` has index `6`.
-/

@[expose] public section

open Set Filter Topology
open scoped Topology

namespace Papers.arxiv_2306_17655

/-! ### 1. Bundles for skew-products and continuous cotranslations -/

section Bundles

/-- A pointed transitive skew-product dynamical system `(X, G, Y, σ, ψ₀)`. -/
structure PointedTransitiveSkewProduct (X G : Type*)
    [TopologicalSpace X] [Group G] [TopologicalSpace G] where
  /-- Underlying admissible hull `Y ⊆ C(G × X, X)`. -/ hull : Set C(G × X, X)
  /-- Left group action `σ : G → Y → Y`. -/ action : G → hull → hull
  /-- Distinguished base element `ψ₀ ∈ Y`. -/ base : hull
  /-- Proof that `(X, G, hull, action)` is a skew-product dynamical system. -/
  isSkew : IsSkewProduct X G hull action
  /-- Proof that `action` is transitive on `hull`. -/ isTrans : IsTransitiveSkewProduct hull action
/-- An unpointed nonempty transitive skew-product dynamical system `(X, G, Y, σ)`. -/
structure TransitiveSkewProduct (X G : Type*)
    [TopologicalSpace X] [Group G] [TopologicalSpace G] where
  /-- Underlying admissible hull `Y ⊆ C(G × X, X)`. -/ hull : Set C(G × X, X)
  /-- Left group action `σ : G → Y → Y`. -/ action : G → hull → hull
  /-- Nonemptiness of the transitive hull `Y`. -/ nonempty : hull.Nonempty
  /-- Proof that `(X, G, hull, action)` is a skew-product dynamical system. -/
  isSkew : IsSkewProduct X G hull action
  /-- Proof that `action` is transitive on `hull`. -/ isTrans : IsTransitiveSkewProduct hull action

section BundleAPI
variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]

/-- Extensionality for `PointedTransitiveSkewProduct`. -/
@[ext] theorem PointedTransitiveSkewProduct.ext {P₁ P₂ : PointedTransitiveSkewProduct X G}
    (hhull : P₁.hull = P₂.hull) (hbase : P₁.base.1 = P₂.base.1)
    (haction : ∀ (g : G) (ψ : C(G × X, X)) (h₁ : ψ ∈ P₁.hull) (h₂ : ψ ∈ P₂.hull),
      (P₁.action g ⟨ψ, h₁⟩).1 = (P₂.action g ⟨ψ, h₂⟩).1) : P₁ = P₂ := by
  rcases P₁ with ⟨Y₁, σ₁, b₁, _, _⟩; rcases P₂ with ⟨Y₂, σ₂, b₂, _, _⟩
  dsimp only at hhull hbase haction; subst hhull; obtain rfl : b₁ = b₂ := Subtype.ext hbase
  obtain rfl : σ₁ = σ₂ := funext fun g ↦ funext fun ψ ↦ Subtype.ext (haction g ψ.1 ψ.2 ψ.2); rfl
/-- Extensionality for `TransitiveSkewProduct`. -/
@[ext] theorem TransitiveSkewProduct.ext {T₁ T₂ : TransitiveSkewProduct X G}
    (hhull : T₁.hull = T₂.hull)
    (haction : ∀ (g : G) (ψ : C(G × X, X)) (h₁ : ψ ∈ T₁.hull) (h₂ : ψ ∈ T₂.hull),
      (T₁.action g ⟨ψ, h₁⟩).1 = (T₂.action g ⟨ψ, h₂⟩).1) : T₁ = T₂ := by
  rcases T₁ with ⟨Y₁, σ₁, _, _, _⟩; rcases T₂ with ⟨Y₂, σ₂, _, _, _⟩
  dsimp only at hhull haction; subst hhull
  obtain rfl : σ₁ = σ₂ := funext fun g ↦ funext fun ψ ↦ Subtype.ext (haction g ψ.1 ψ.2 ψ.2); rfl
/-- Forget the basepoint of a `PointedTransitiveSkewProduct`. -/
def PointedTransitiveSkewProduct.toTransitiveSkewProduct
    (P : PointedTransitiveSkewProduct X G) : TransitiveSkewProduct X G where
  hull := P.hull; action := P.action; nonempty := ⟨P.base.1, P.base.2⟩
  isSkew := P.isSkew; isTrans := P.isTrans
/-- Hull projection of `PointedTransitiveSkewProduct.toTransitiveSkewProduct`. -/
@[simp] theorem PointedTransitiveSkewProduct.toTransitiveSkewProduct_hull
    (P : PointedTransitiveSkewProduct X G) : P.toTransitiveSkewProduct.hull = P.hull := rfl
/-- Action projection of `PointedTransitiveSkewProduct.toTransitiveSkewProduct`. -/
@[simp] theorem PointedTransitiveSkewProduct.toTransitiveSkewProduct_action
    (P : PointedTransitiveSkewProduct X G) : P.toTransitiveSkewProduct.action = P.action := rfl
/-- The normal subgroup `{g : G | ∀ ψ : Y, σ g ψ = ψ}` fixing every element of `Y`. -/
def IsSkewProduct.globalStabilizer {Y : Set C(G × X, X)} {σ : G → Y → Y}
    (hsp : IsSkewProduct X G Y σ) : Subgroup G where
  carrier := {g : G | ∀ ψ : Y, σ g ψ = ψ}
  one_mem' ψ := hsp.2.1 ψ
  mul_mem' {a b} ha hb ψ := by rw [hsp.2.2.1, hb ψ, ha ψ]
  inv_mem' {a} ha ψ := by
    have h := congrArg (σ a⁻¹) (ha ψ); rw [← hsp.2.2.1, inv_mul_cancel, hsp.2.1] at h; exact h.symm
/-- Membership characterization for `IsSkewProduct.globalStabilizer`. -/
@[simp] theorem IsSkewProduct.mem_globalStabilizer_iff {Y : Set C(G × X, X)} {σ : G → Y → Y}
    (hsp : IsSkewProduct X G Y σ) (g : G) :
    g ∈ hsp.globalStabilizer ↔ ∀ ψ : Y, σ g ψ = ψ := Iff.rfl
/-- Normality of `IsSkewProduct.globalStabilizer`. -/
instance IsSkewProduct.instNormalGlobalStabilizer {Y : Set C(G × X, X)} {σ : G → Y → Y}
    (hsp : IsSkewProduct X G Y σ) : hsp.globalStabilizer.Normal where
  conj_mem a ha g ψ := by
    rw [hsp.2.2.1, hsp.2.2.1, ha (σ g⁻¹ ψ), ← hsp.2.2.1, mul_inv_cancel, hsp.2.1]
end BundleAPI

section CotranslationBundles
variable (X G : Type*) [TopologicalSpace X] [Group G] [TopologicalSpace G]
/-- A continuous cotranslation `G × G → Homeomorph.WithForwardCompactOpen X X`. -/
abbrev ContinuousCotranslation : Type _ :=
  {Z : G → G → Homeomorph.WithForwardCompactOpen X X //
    Continuous (Function.uncurry Z) ∧ IsCotranslation (fun g h ↦ (Z g h).ofTopology)}
/-- A continuous cotranslation `G × G → (X ≃ₜ X)` into Arens's bilateral compact-open
topology. -/
abbrev BilateralContinuousCotranslation : Type _ :=
  {Z : G → G → (X ≃ₜ X) // Continuous (Function.uncurry Z) ∧ IsCotranslation Z}
end CotranslationBundles
private lemma continuous_withForwardCompactOpen_iff {A X : Type*} [tA : TopologicalSpace A]
    [TopologicalSpace X] (f : A → Homeomorph.WithForwardCompactOpen X X) :
    Continuous f ↔ Continuous (fun a ↦ (f a).ofTopology.toContinuousMap) := by
  have h1 : Continuous f ↔
      Continuous[tA, Homeomorph.forwardCompactOpen] (fun a ↦ (f a).ofTopology) :=
    ⟨fun hf ↦ @Continuous.comp _ _ _ tA _ Homeomorph.forwardCompactOpen _ _
      (WithTopology.continuous_ofTopology Homeomorph.forwardCompactOpen) hf,
     fun hf ↦ @Continuous.comp _ _ _ tA Homeomorph.forwardCompactOpen _ _ _
      (WithTopology.continuous_toTopology Homeomorph.forwardCompactOpen) hf⟩
  rw [h1]; let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.forwardCompactOpen
  exact Homeomorph.isInducing_toContinuousMap_forwardCompactOpen.continuous_iff
section BilateralEquiv
variable (X G : Type*) [TopologicalSpace X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
/-- Unconditional equivalence between `ContinuousCotranslation` and
`BilateralContinuousCotranslation` for any topological space `X` and topological group `G`. -/
def continuousCotranslationEquivBilateral :
    ContinuousCotranslation X G ≃ BilateralContinuousCotranslation X G where
  toFun Z :=
    ⟨fun g h ↦ (Z.1 g h).ofTopology, by
      rw [Homeomorph.isInducing_bilateralEmbedding.continuous_iff]
      have hfwd : Continuous (fun p : G × G ↦ (Z.1 p.1 p.2).ofTopology.toContinuousMap) :=
        (continuous_withForwardCompactOpen_iff _).mp Z.2.1
      have hbilat : (fun p : G × G ↦ Homeomorph.bilateralEmbedding ((Z.1 p.1 p.2).ofTopology)) =
          fun p : G × G ↦ ((Z.1 p.1 p.2).ofTopology.toContinuousMap,
            (Z.1 (p.2 * p.1) p.2⁻¹).ofTopology.toContinuousMap) := by
        funext ⟨g, h⟩; refine Prod.ext (Homeomorph.bilateralEmbedding_fst _) ?_
        rw [Homeomorph.bilateralEmbedding_snd]; have hinv := Z.2.2.inv_eq g h
        change ((Z.1 g h).ofTopology⁻¹).toContinuousMap = _; rw [hinv]
      change Continuous (fun p : G × G ↦ Homeomorph.bilateralEmbedding ((Z.1 p.1 p.2).ofTopology))
      rw [hbilat]; exact Continuous.prodMk hfwd
        (hfwd.comp ((continuous_snd.mul continuous_fst).prodMk continuous_snd.inv)), Z.2.2⟩
  invFun W := ⟨fun g h ↦ WithTopology.toTopology Homeomorph.forwardCompactOpen (W.1 g h),
    Homeomorph.continuous_toWithForwardCompactOpen.comp W.2.1, W.2.2⟩
  left_inv _ := Subtype.ext (funext₂ fun _ _ ↦ rfl)
  right_inv _ := Subtype.ext (funext₂ fun _ _ ↦ rfl)
end BilateralEquiv
/-- Forward evaluation of `continuousCotranslationEquivBilateral`. -/
@[simp] theorem continuousCotranslationEquivBilateral_apply {X G : Type*} [TopologicalSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Z : ContinuousCotranslation X G) (g h : G) :
    (continuousCotranslationEquivBilateral X G Z).1 g h = (Z.1 g h).ofTopology := rfl
/-- Inverse evaluation of `continuousCotranslationEquivBilateral`. -/
@[simp] theorem continuousCotranslationEquivBilateral_symm_apply {X G : Type*}
    [TopologicalSpace X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (W : BilateralContinuousCotranslation X G) (g h : G) :
    ((continuousCotranslationEquivBilateral X G).symm W).1 g h =
      WithTopology.toTopology Homeomorph.forwardCompactOpen (W.1 g h) := rfl
end Bundles
/-! ### 2. Forward construction: from pointed skew-products to continuous cotranslations -/
section SkewToCotranslation
variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
/-- Extract `Z g h := hY.homeomorphAt (σ g ψ₀).2 h` from `P`. -/
noncomputable def PointedTransitiveSkewProduct.toHomeoFun
    (P : PointedTransitiveSkewProduct X G) (g h : G) : X ≃ₜ X :=
  P.isSkew.1.homeomorphAt (P.action g P.base).2 h
/-- Evaluating `P.toHomeoFun g h` at `x` yields `(P.action g P.base).1 (h, x)`. -/
@[simp, grind =] theorem PointedTransitiveSkewProduct.toHomeoFun_apply
    (P : PointedTransitiveSkewProduct X G) (g h : G) (x : X) :
    P.toHomeoFun g h x = (P.action g P.base).1 (h, x) :=
  P.isSkew.1.homeomorphAt_apply (P.action g P.base).2 h x
/-- The homeomorphism family `P.toHomeoFun` satisfies the cotranslation identity. -/
theorem PointedTransitiveSkewProduct.isCotranslation_toHomeoFun
    (P : PointedTransitiveSkewProduct X G) : IsCotranslation P.toHomeoFun := fun g h k ↦ by
  ext x; have h5 := P.isSkew.2.2.2.2 (P.action g P.base) k h x
  have hmul : P.action h (P.action g P.base) = P.action (h * g) P.base :=
    (P.isSkew.2.2.1 h g P.base).symm
  rw [Homeomorph.mul_apply, P.toHomeoFun_apply, P.toHomeoFun_apply, P.toHomeoFun_apply, ← hmul]
  exact h5.symm

section ForwardContinuity
variable [LocallyCompactSpace X] [LocallyCompactSpace G]
/-- Unconditional continuity of `P.toHomeoFun` into `Homeomorph.WithForwardCompactOpen X X`
whenever `X` and `G` are locally compact. -/
theorem PointedTransitiveSkewProduct.continuous_toHomeoFun_forwardCompactOpen
    (P : PointedTransitiveSkewProduct X G) :
    Continuous (fun p : G × G ↦
      WithTopology.toTopology Homeomorph.forwardCompactOpen (P.toHomeoFun p.1 p.2)) := by
  rw [continuous_withForwardCompactOpen_iff]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hcur : (Function.uncurry fun x : G × G ↦
      (WithTopology.toTopology Homeomorph.forwardCompactOpen
        (P.toHomeoFun x.1 x.2)).ofTopology.toContinuousMap) =
      fun q : (G × G) × X ↦ (P.action q.1.1 P.base).1 (q.1.2, q.2) := by
    funext ⟨⟨g, h⟩, x⟩; change (P.toHomeoFun g h).toContinuousMap x = _
    rw [Homeomorph.toContinuousMap_apply, P.toHomeoFun_apply]
  rw [hcur]
  have hact : Continuous (fun g : G ↦ (P.action g P.base).1) :=
    continuous_subtype_val.comp (P.isSkew.2.2.2.1.comp (continuous_id.prodMk continuous_const))
  exact (hact.comp continuous_fst.fst).eval (continuous_fst.snd.prodMk continuous_snd)
/-- Unconditional continuity of `P.toHomeoFun` into `X ≃ₜ X` (`bilateralCompactOpen`). -/
theorem PointedTransitiveSkewProduct.continuous_toHomeoFun_bilateral [IsTopologicalGroup G]
    (P : PointedTransitiveSkewProduct X G) : Continuous (Function.uncurry P.toHomeoFun) :=
  (continuousCotranslationEquivBilateral X G
    ⟨fun g h ↦ WithTopology.toTopology Homeomorph.forwardCompactOpen (P.toHomeoFun g h),
      P.continuous_toHomeoFun_forwardCompactOpen, P.isCotranslation_toHomeoFun⟩).2.1
/-- The `ContinuousCotranslation` induced by `P`. -/
noncomputable def PointedTransitiveSkewProduct.toContinuousCotranslation
    (P : PointedTransitiveSkewProduct X G) : ContinuousCotranslation X G :=
  ⟨fun g h ↦ WithTopology.toTopology Homeomorph.forwardCompactOpen (P.toHomeoFun g h),
    P.continuous_toHomeoFun_forwardCompactOpen, P.isCotranslation_toHomeoFun⟩
/-- Evaluation of `PointedTransitiveSkewProduct.toContinuousCotranslation`. -/
@[simp] theorem PointedTransitiveSkewProduct.toContinuousCotranslation_apply
    (P : PointedTransitiveSkewProduct X G) (g h : G) :
    (P.toContinuousCotranslation.1 g h).ofTopology = P.toHomeoFun g h := rfl
/-- The `BilateralContinuousCotranslation` unconditionally induced by `P`. -/
noncomputable def PointedTransitiveSkewProduct.toBilateralCotranslation [IsTopologicalGroup G]
    (P : PointedTransitiveSkewProduct X G) : BilateralContinuousCotranslation X G :=
  ⟨P.toHomeoFun, P.continuous_toHomeoFun_bilateral, P.isCotranslation_toHomeoFun⟩
/-- Evaluation of `PointedTransitiveSkewProduct.toBilateralCotranslation`. -/
@[simp] theorem PointedTransitiveSkewProduct.toBilateralCotranslation_apply [IsTopologicalGroup G]
    (P : PointedTransitiveSkewProduct X G) (g h : G) :
    P.toBilateralCotranslation.1 g h = P.toHomeoFun g h := rfl
end ForwardContinuity
end SkewToCotranslation

/-! ### 3. Converse construction: from continuous cotranslations to skew-products -/

section CotranslationToSkew
section BasicHull
variable {X G : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [Group G] [TopologicalSpace G]
/-- The continuous orbit map `ψ_g : C(G × X, X)` defined by `ψ_g (h, x) = (Z g h) x`. -/
def ContinuousCotranslation.toSkewMap (Z : ContinuousCotranslation X G) (g : G) : C(G × X, X) where
  toFun p := (Z.1 g p.1).ofTopology p.2
  continuous_toFun := by
    have hslice : Continuous (fun h : G ↦ (Z.1 g h).ofTopology.toContinuousMap) :=
      (continuous_withForwardCompactOpen_iff _).mp
        (Z.2.1.comp (continuous_const.prodMk continuous_id))
    have heq : (fun p : G × X ↦ ((Z.1 g p.1).ofTopology.toContinuousMap) p.2) =
        fun p : G × X ↦ (Z.1 g p.1).ofTopology p.2 :=
      funext fun p ↦ Homeomorph.toContinuousMap_apply _ _
    rw [← heq]; exact (hslice.comp continuous_fst).eval continuous_snd
/-- Evaluation of `ContinuousCotranslation.toSkewMap`. -/
@[simp, grind =] theorem ContinuousCotranslation.toSkewMap_apply
    (Z : ContinuousCotranslation X G) (g h : G) (x : X) :
    Z.toSkewMap g (h, x) = (Z.1 g h).ofTopology x := rfl
/-- The hull `Y := {ψ_g | g ∈ G} ⊆ C(G × X, X)` generated by `Z`. -/
def ContinuousCotranslation.hull (Z : ContinuousCotranslation X G) : Set C(G × X, X) :=
  range Z.toSkewMap
/-- Membership characterization for `ContinuousCotranslation.hull`. -/
@[simp, grind =] theorem ContinuousCotranslation.mem_hull_iff
    (Z : ContinuousCotranslation X G) (ψ : C(G × X, X)) :
    ψ ∈ Z.hull ↔ ∃ g : G, Z.toSkewMap g = ψ := Iff.rfl
/-- Every `Z.toSkewMap g` belongs to `Z.hull`. -/
theorem ContinuousCotranslation.toSkewMap_mem_hull (Z : ContinuousCotranslation X G) (g : G) :
    Z.toSkewMap g ∈ Z.hull := ⟨g, rfl⟩
/-- The hull `Z.hull` of any continuous cotranslation is admissible. -/
theorem ContinuousCotranslation.isAdmissibleHull_hull (Z : ContinuousCotranslation X G) :
    IsAdmissibleHull Z.hull := by
  rw [isAdmissibleHull_iff]; refine ⟨?_, ?_⟩
  · rintro _ ⟨g, rfl⟩ h
    exact ⟨(Z.1 g h).ofTopology, ContinuousMap.ext fun _ ↦ Homeomorph.toContinuousMap_apply _ _⟩
  · rintro _ ⟨g, rfl⟩ x
    change (Z.1 g 1).ofTopology x = x; rw [Z.2.2.apply_one g, Homeomorph.one_apply]
/-- At `ψ = Z.toSkewMap g`, `homeomorphAt` returns `(Z.1 g h).ofTopology`. -/
theorem ContinuousCotranslation.homeomorphAt_toSkewMap (Z : ContinuousCotranslation X G)
    (g h : G) :
    Z.isAdmissibleHull_hull.homeomorphAt (Z.toSkewMap_mem_hull g) h = (Z.1 g h).ofTopology :=
  (Z.isAdmissibleHull_hull.homeomorphAt_unique (Z.toSkewMap_mem_hull g) h
    (ContinuousMap.ext fun _ ↦ Homeomorph.toContinuousMap_apply _ _)).symm
section ActionOps
variable [ContinuousMul G]
/-- Canonical left shift `σ : G → Z.hull → Z.hull` given by
`σ h ψ (k, x) = ψ (k * h, (ψ (h, ·))⁻¹ x)`. -/
noncomputable def ContinuousCotranslation.action (Z : ContinuousCotranslation X G)
    (h : G) (ψ : Z.hull) : Z.hull :=
  ⟨⟨fun p ↦ ψ.1 (p.1 * h, (Z.isAdmissibleHull_hull.homeomorphAt ψ.2 h).symm p.2),
      ψ.1.continuous.comp ((continuous_fst.mul continuous_const).prodMk
        ((Z.isAdmissibleHull_hull.homeomorphAt ψ.2 h).symm.continuous.comp continuous_snd))⟩, by
    obtain ⟨g, hg⟩ := ψ.2; refine ⟨h * g, ContinuousMap.ext fun ⟨k, x⟩ ↦ ?_⟩
    have hhom : Z.isAdmissibleHull_hull.homeomorphAt ψ.2 h = (Z.1 g h).ofTopology := by
      refine (Z.isAdmissibleHull_hull.homeomorphAt_unique ψ.2 h ?_).symm
      ext y; simp [← hg, Homeomorph.toContinuousMap_apply]
    dsimp only [ContinuousMap.coe_mk]; rw [hhom, ← hg]
    have hx := congrArg (fun e : X ≃ₜ X ↦ e ((Z.1 g h).ofTopology.symm x)) (Z.2.2 g h k)
    simpa [toSkewMap_apply] using hx.symm⟩
/-- On `Z.toSkewMap g`, `Z.action h` yields `Z.toSkewMap (h * g)`. -/
@[simp] theorem ContinuousCotranslation.action_toSkewMap (Z : ContinuousCotranslation X G)
    (h g : G) :
    Z.action h ⟨Z.toSkewMap g, Z.toSkewMap_mem_hull g⟩ =
      ⟨Z.toSkewMap (h * g), Z.toSkewMap_mem_hull (h * g)⟩ := by
  ext ⟨k, x⟩
  have h1 : (Z.action h ⟨Z.toSkewMap g, Z.toSkewMap_mem_hull g⟩).1 (k, x) =
      (Z.toSkewMap g) (k * h,
        (Z.isAdmissibleHull_hull.homeomorphAt (Z.toSkewMap_mem_hull g) h).symm x) := rfl
  rw [h1, Z.homeomorphAt_toSkewMap g h]
  have hx := congrArg (fun e : X ≃ₜ X ↦ e ((Z.1 g h).ofTopology.symm x)) (Z.2.2 g h k)
  simpa [toSkewMap_apply] using hx
/-- `Z.action` is a transitive action on `Z.hull`. -/
theorem ContinuousCotranslation.isTransitiveSkewProduct_hull (Z : ContinuousCotranslation X G) :
    IsTransitiveSkewProduct Z.hull Z.action := by
  rw [isTransitiveSkewProduct_iff]; rintro ⟨_, ⟨g₁, rfl⟩⟩ ⟨_, ⟨g₂, rfl⟩⟩
  exact ⟨g₂ * g₁⁻¹, by rw [Z.action_toSkewMap, mul_assoc, inv_mul_cancel, mul_one]⟩
/-- Identity action law for `Z.action`. -/
theorem ContinuousCotranslation.action_one (Z : ContinuousCotranslation X G) (ψ : Z.hull) :
    Z.action 1 ψ = ψ := by rcases ψ with ⟨_, ⟨g, rfl⟩⟩; simp
/-- Multiplicative left-action law for `Z.action`. -/
theorem ContinuousCotranslation.action_mul (Z : ContinuousCotranslation X G) (g h : G)
    (ψ : Z.hull) : Z.action (g * h) ψ = Z.action g (Z.action h ψ) := by
  rcases ψ with ⟨_, ⟨k, rfl⟩⟩; simp [mul_assoc]
/-- Cocycle compatibility for `Z.action`. -/
theorem ContinuousCotranslation.action_cocycle (Z : ContinuousCotranslation X G)
    (ψ : Z.hull) (g h : G) (x : X) : (Z.action h ψ).1 (g, ψ.1 (h, x)) = ψ.1 (g * h, x) := by
  rcases ψ with ⟨_, ⟨k, rfl⟩⟩; rw [Z.action_toSkewMap]
  simpa [toSkewMap_apply] using (congrArg (fun e : X ≃ₜ X ↦ e x) (Z.2.2 k h g)).symm
end ActionOps
end BasicHull
section ConverseContinuity
variable {X G : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G]
/-- Joint continuity of `Z.action : G → Z.hull → Z.hull` whenever homeomorphism inversion is
continuous in `Homeomorph.forwardCompactOpen`. -/
theorem ContinuousCotranslation.continuous_action_of_continuousInv
    (hinv : @ContinuousInv (X ≃ₜ X) Homeomorph.forwardCompactOpen _)
    (Z : ContinuousCotranslation X G) : Continuous (Function.uncurry Z.action) := by
  refine Continuous.subtype_mk ?_ _; change Continuous (fun p : G × Z.hull ↦ (Z.action p.1 p.2).1)
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hslice_fwd : Continuous (fun p : G × Z.hull ↦
      WithTopology.toTopology Homeomorph.forwardCompactOpen
        (Z.isAdmissibleHull_hull.homeomorphAt p.2.2 p.1)) := by
    rw [continuous_withForwardCompactOpen_iff]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have heq : (Function.uncurry fun p : G × Z.hull ↦
        (WithTopology.toTopology Homeomorph.forwardCompactOpen
          (Z.isAdmissibleHull_hull.homeomorphAt p.2.2 p.1)).ofTopology.toContinuousMap) =
        fun q : (G × Z.hull) × X ↦ q.1.2.1 (q.1.1, q.2) := by
      funext ⟨⟨h, ψ⟩, x⟩; change (Z.isAdmissibleHull_hull.homeomorphAt ψ.2 h).toContinuousMap x = _
      rw [Homeomorph.toContinuousMap_apply, Z.isAdmissibleHull_hull.homeomorphAt_apply]
    rw [heq]; exact (continuous_subtype_val.comp continuous_fst.snd).eval
      (continuous_fst.fst.prodMk continuous_snd)
  have hslice_inv : Continuous (fun p : G × Z.hull ↦
      ((Z.isAdmissibleHull_hull.homeomorphAt p.2.2 p.1).symm).toContinuousMap) := by
    let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.forwardCompactOpen
    have hinv_cont : Continuous (fun p : G × Z.hull ↦
        (Z.isAdmissibleHull_hull.homeomorphAt p.2.2 p.1)⁻¹) :=
      @Continuous.comp _ _ _ _ Homeomorph.forwardCompactOpen Homeomorph.forwardCompactOpen _ _
        hinv.continuous_inv
        (@Continuous.comp _ _ _ _ _ Homeomorph.forwardCompactOpen _ _
          (WithTopology.continuous_ofTopology Homeomorph.forwardCompactOpen) hslice_fwd)
    exact Homeomorph.isInducing_toContinuousMap_forwardCompactOpen.continuous.comp hinv_cont
  have heval_inv : Continuous (fun q : (G × Z.hull) × (G × X) ↦
      (Z.isAdmissibleHull_hull.homeomorphAt q.1.2.2 q.1.1).symm q.2.2) := by
    have heq : (fun q : (G × Z.hull) × (G × X) ↦
        ((Z.isAdmissibleHull_hull.homeomorphAt q.1.2.2 q.1.1).symm.toContinuousMap) q.2.2) =
        fun q : (G × Z.hull) × (G × X) ↦
          (Z.isAdmissibleHull_hull.homeomorphAt q.1.2.2 q.1.1).symm q.2.2 :=
      funext fun q ↦ Homeomorph.toContinuousMap_apply _ _
    rw [← heq]; exact (hslice_inv.comp continuous_fst).eval continuous_snd.snd
  change Continuous (fun q : (G × Z.hull) × (G × X) ↦
    q.1.2.1 (q.2.1 * q.1.1, (Z.isAdmissibleHull_hull.homeomorphAt q.1.2.2 q.1.1).symm q.2.2))
  exact (continuous_subtype_val.comp continuous_fst.snd).eval
    ((continuous_snd.fst.mul continuous_fst.fst).prodMk heval_inv)
/-- Whenever homeomorphism inversion is continuous in `Homeomorph.forwardCompactOpen`,
`(X, G, Z.hull, Z.action)` is a skew-product dynamical system. -/
theorem ContinuousCotranslation.isSkewProduct_hull_of_continuousInv
    (hinv : @ContinuousInv (X ≃ₜ X) Homeomorph.forwardCompactOpen _)
    (Z : ContinuousCotranslation X G) : IsSkewProduct X G Z.hull Z.action := by
  rw [isSkewProduct_iff]; exact ⟨Z.isAdmissibleHull_hull, Z.action_one, Z.action_mul,
    Z.continuous_action_of_continuousInv hinv, Z.action_cocycle⟩
/-- Construct a `PointedTransitiveSkewProduct` from a `ContinuousCotranslation`
when homeomorphism inversion is continuous in `Homeomorph.forwardCompactOpen`. -/
noncomputable def ContinuousCotranslation.toPointedTransitiveSkewProduct
    (hinv : @ContinuousInv (X ≃ₜ X) Homeomorph.forwardCompactOpen _)
    (Z : ContinuousCotranslation X G) : PointedTransitiveSkewProduct X G where
  hull := Z.hull; action := Z.action; base := ⟨Z.toSkewMap 1, Z.toSkewMap_mem_hull 1⟩
  isSkew := Z.isSkewProduct_hull_of_continuousInv hinv; isTrans := Z.isTransitiveSkewProduct_hull
/-- Construct a `TransitiveSkewProduct` from a `ContinuousCotranslation`. -/
noncomputable def ContinuousCotranslation.toTransitiveSkewProduct
    (hinv : @ContinuousInv (X ≃ₜ X) Homeomorph.forwardCompactOpen _)
    (Z : ContinuousCotranslation X G) : TransitiveSkewProduct X G :=
  (Z.toPointedTransitiveSkewProduct hinv).toTransitiveSkewProduct
end ConverseContinuity
/-- Locally-connected locally-compact Hausdorff specialization of
`ContinuousCotranslation.toTransitiveSkewProduct`. -/
noncomputable def ContinuousCotranslation.toTransitiveSkewProductOfLocallyConnected
    {X G : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [LocallyConnectedSpace X]
    [T2Space X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (Z : ContinuousCotranslation X G) : TransitiveSkewProduct X G :=
  let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.forwardCompactOpen
  Z.toTransitiveSkewProduct ⟨Homeomorph.continuous_symm_forwardCompactOpen_of_locallyConnected⟩
end CotranslationToSkew

/-! ### 4. Theorem 3.8 repaired: pointed and unpointed equivalences -/

section Equivalences
section PointedEquiv
variable {X G : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G]
/-- Left inverse identity for `pointedSkewEquivContinuousCotranslation`. -/
theorem PointedTransitiveSkewProduct.toContinuousCotranslation_toPointed_left_inv
    (hinv : @ContinuousInv (X ≃ₜ X) Homeomorph.forwardCompactOpen _)
    (P : PointedTransitiveSkewProduct X G) :
    P.toContinuousCotranslation.toPointedTransitiveSkewProduct hinv = P := by
  let Z := P.toContinuousCotranslation
  have hhull : Z.hull = P.hull := by
    ext ψ; constructor
    · rintro ⟨g, rfl⟩; have heq : Z.toSkewMap g = (P.action g P.base).1 := by ext ⟨h, x⟩; simp [Z]
      rw [heq]; exact (P.action g P.base).2
    · intro hψ; obtain ⟨g, hg⟩ := P.isTrans P.base ⟨ψ, hψ⟩
      exact ⟨g, by ext ⟨h, x⟩; simp [Z, hg]⟩
  have hbase : (Z.toPointedTransitiveSkewProduct hinv).base.1 = P.base.1 := by
    ext ⟨h, x⟩; simp [ContinuousCotranslation.toPointedTransitiveSkewProduct, Z, P.isSkew.2.1]
  refine PointedTransitiveSkewProduct.ext hhull hbase ?_; intro g ψ h₁ h₂; ext ⟨k, x⟩
  have hx := P.isSkew.2.2.2.2 ⟨ψ, h₂⟩ k g ((P.isSkew.1.homeomorphAt h₂ g).symm x)
  have hcancel : ψ (g, (P.isSkew.1.homeomorphAt h₂ g).symm x) = x := by
    rw [← P.isSkew.1.homeomorphAt_apply h₂ g]
    exact (P.isSkew.1.homeomorphAt h₂ g).apply_symm_apply x
  rw [hcancel] at hx
  have hhom : Z.isAdmissibleHull_hull.homeomorphAt h₁ g = P.isSkew.1.homeomorphAt h₂ g :=
    (Z.isAdmissibleHull_hull.homeomorphAt_unique h₁ g
      (P.isSkew.1.homeomorphAt_toContinuousMap h₂ g)).symm
  have hact : ((Z.toPointedTransitiveSkewProduct hinv).action g ⟨ψ, h₁⟩).1 (k, x) =
      ψ (k * g, (Z.isAdmissibleHull_hull.homeomorphAt h₁ g).symm x) := rfl
  rw [hact, hhom]; exact hx.symm
/-- Right inverse identity for `pointedSkewEquivContinuousCotranslation`. -/
theorem ContinuousCotranslation.toPointed_toContinuousCotranslation_right_inv
    (hinv : @ContinuousInv (X ≃ₜ X) Homeomorph.forwardCompactOpen _)
    (Z : ContinuousCotranslation X G) :
    (Z.toPointedTransitiveSkewProduct hinv).toContinuousCotranslation = Z := by
  ext g h : 3
  have heq : ((Z.toPointedTransitiveSkewProduct hinv).toContinuousCotranslation.1 g h).ofTopology =
      (Z.1 g h).ofTopology := by
    ext x; have h1 := (Z.toPointedTransitiveSkewProduct hinv).toHomeoFun_apply g h x
    change (Z.toPointedTransitiveSkewProduct hinv).toHomeoFun g h x = (Z.1 g h).ofTopology x
    rw [h1]; change (Z.action g ⟨Z.toSkewMap 1, Z.toSkewMap_mem_hull 1⟩).1 (h, x) = _
    simp [mul_one]
  exact congrArg (WithTopology.toTopology Homeomorph.forwardCompactOpen) heq
/-- **Theorem 3.8 repaired (general form)**: when homeomorphism inversion is continuous in
`Homeomorph.forwardCompactOpen`, pointed transitive skew-product dynamical systems correspond
bijectively to continuous cotranslations `G × G → Homeomorph.WithForwardCompactOpen X X`. -/
noncomputable def pointedSkewEquivContinuousCotranslation
    (hinv : @ContinuousInv (X ≃ₜ X) Homeomorph.forwardCompactOpen _) :
    PointedTransitiveSkewProduct X G ≃ ContinuousCotranslation X G where
  toFun := PointedTransitiveSkewProduct.toContinuousCotranslation
  invFun := ContinuousCotranslation.toPointedTransitiveSkewProduct hinv
  left_inv := PointedTransitiveSkewProduct.toContinuousCotranslation_toPointed_left_inv hinv
  right_inv := ContinuousCotranslation.toPointed_toContinuousCotranslation_right_inv hinv
/-- Forward evaluation of `pointedSkewEquivContinuousCotranslation`. -/
@[simp] theorem pointedSkewEquivContinuousCotranslation_apply
    (hinv : @ContinuousInv (X ≃ₜ X) Homeomorph.forwardCompactOpen _)
    (P : PointedTransitiveSkewProduct X G) :
    pointedSkewEquivContinuousCotranslation hinv P = P.toContinuousCotranslation := rfl
/-- Inverse evaluation of `pointedSkewEquivContinuousCotranslation`. -/
@[simp] theorem pointedSkewEquivContinuousCotranslation_symm_apply
    (hinv : @ContinuousInv (X ≃ₜ X) Homeomorph.forwardCompactOpen _)
    (Z : ContinuousCotranslation X G) :
    (pointedSkewEquivContinuousCotranslation hinv).symm Z =
      Z.toPointedTransitiveSkewProduct hinv := rfl
/-- Bilateral counterpart of `pointedSkewEquivContinuousCotranslation`. -/
noncomputable def pointedSkewEquivBilateralCotranslation
    (hinv : @ContinuousInv (X ≃ₜ X) Homeomorph.forwardCompactOpen _) :
    PointedTransitiveSkewProduct X G ≃ BilateralContinuousCotranslation X G :=
  (pointedSkewEquivContinuousCotranslation hinv).trans (continuousCotranslationEquivBilateral X G)
/-- Forward evaluation of `pointedSkewEquivBilateralCotranslation`. -/
@[simp] theorem pointedSkewEquivBilateralCotranslation_apply
    (hinv : @ContinuousInv (X ≃ₜ X) Homeomorph.forwardCompactOpen _)
    (P : PointedTransitiveSkewProduct X G) :
    pointedSkewEquivBilateralCotranslation hinv P = P.toBilateralCotranslation := rfl
end PointedEquiv
section Specializations
variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G]
/-- Compact-Hausdorff specialization of `pointedSkewEquivContinuousCotranslation`. -/
noncomputable def pointedSkewEquivContinuousCotranslationOfCompact [CompactSpace X] [T2Space X] :
    PointedTransitiveSkewProduct X G ≃ ContinuousCotranslation X G :=
  let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.forwardCompactOpen
  pointedSkewEquivContinuousCotranslation
    ⟨Homeomorph.continuous_symm_forwardCompactOpen_of_compact_t2⟩
/-- Locally-connected locally-compact Hausdorff specialization of
`pointedSkewEquivContinuousCotranslation`. -/
noncomputable def pointedSkewEquivContinuousCotranslationOfLocallyConnected
    [LocallyCompactSpace X] [LocallyConnectedSpace X] [T2Space X] :
    PointedTransitiveSkewProduct X G ≃ ContinuousCotranslation X G :=
  let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.forwardCompactOpen
  pointedSkewEquivContinuousCotranslation
    ⟨Homeomorph.continuous_symm_forwardCompactOpen_of_locallyConnected⟩
/-- Bilateral compact-Hausdorff specialization of Theorem 3.8 repaired. -/
noncomputable def pointedSkewEquivBilateralCotranslationOfCompact [CompactSpace X] [T2Space X] :
    PointedTransitiveSkewProduct X G ≃ BilateralContinuousCotranslation X G :=
  let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.forwardCompactOpen
  pointedSkewEquivBilateralCotranslation
    ⟨Homeomorph.continuous_symm_forwardCompactOpen_of_compact_t2⟩
/-- Bilateral locally-connected Hausdorff specialization of Theorem 3.8 repaired. -/
noncomputable def pointedSkewEquivBilateralCotranslationOfLocallyConnected
    [LocallyCompactSpace X] [LocallyConnectedSpace X] [T2Space X] :
    PointedTransitiveSkewProduct X G ≃ BilateralContinuousCotranslation X G :=
  let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.forwardCompactOpen
  pointedSkewEquivBilateralCotranslation
    ⟨Homeomorph.continuous_symm_forwardCompactOpen_of_locallyConnected⟩
end Specializations

section UnpointedQuotient
section RelDefs
variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
/-- Right base-translation equivalence relation on `ContinuousCotranslation X G`:
`Z₂` is a right base-shift of `Z₁` if `∃ g₀ : G, ∀ g h, Z₂ g h = Z₁ (g * g₀) h`. -/
def rightShiftRel (Z₁ Z₂ : ContinuousCotranslation X G) : Prop :=
  ∃ g₀ : G, ∀ g h : G, Z₂.1 g h = Z₁.1 (g * g₀) h
/-- Definitional unfolding of `rightShiftRel`. -/
theorem rightShiftRel_def (Z₁ Z₂ : ContinuousCotranslation X G) :
    rightShiftRel Z₁ Z₂ = ∃ g₀ : G, ∀ g h : G, Z₂.1 g h = Z₁.1 (g * g₀) h := rfl
/-- Characterization of `rightShiftRel`. -/
@[simp, grind =] theorem rightShiftRel_iff (Z₁ Z₂ : ContinuousCotranslation X G) :
    rightShiftRel Z₁ Z₂ ↔ ∃ g₀ : G, ∀ g h : G, Z₂.1 g h = Z₁.1 (g * g₀) h := Iff.rfl
end RelDefs
section RelSetoid
variable (X G : Type*) [TopologicalSpace X] [Group G] [TopologicalSpace G]
/-- `rightShiftRel` is an equivalence relation on `ContinuousCotranslation X G`. -/
theorem equivalence_rightShiftRel : Equivalence (rightShiftRel (X := X) (G := G)) where
  refl _ := ⟨1, fun g h ↦ by rw [mul_one]⟩
  symm := by
    rintro Z₁ Z₂ ⟨g₀, hshift⟩; refine ⟨g₀⁻¹, fun g h ↦ ?_⟩
    have h1 := hshift (g * g₀⁻¹) h; rw [mul_assoc, inv_mul_cancel, mul_one] at h1; exact h1.symm
  trans := by
    rintro Z₁ Z₂ Z₃ ⟨g₁, h1⟩ ⟨g₂, h2⟩
    exact ⟨g₂ * g₁, fun g h ↦ by rw [h2 g h, h1 (g * g₂) h, mul_assoc]⟩
/-- Setoid on `ContinuousCotranslation X G` given by `rightShiftRel`. -/
def rightShiftSetoid : Setoid (ContinuousCotranslation X G) where
  r := rightShiftRel; iseqv := equivalence_rightShiftRel X G
end RelSetoid
section QuotientEquiv
variable {X G : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G]
/-- Two pointed systems with the same unpointed `TransitiveSkewProduct` yield right-shift
equivalent continuous cotranslations. -/
theorem toContinuousCotranslation_rightShiftRel_of_eq
    {P₁ P₂ : PointedTransitiveSkewProduct X G}
    (heq : P₁.toTransitiveSkewProduct = P₂.toTransitiveSkewProduct) :
    rightShiftRel P₁.toContinuousCotranslation P₂.toContinuousCotranslation := by
  have hhull : P₁.hull = P₂.hull := congrArg TransitiveSkewProduct.hull heq
  have hmem : P₂.base.1 ∈ P₁.hull := by rw [hhull]; exact P₂.base.2
  obtain ⟨g₀, hg₀⟩ := P₁.isTrans P₁.base ⟨P₂.base.1, hmem⟩
  refine ⟨g₀, fun g h ↦ ?_⟩; apply WithTopology.ofTopology_injective; ext x
  have hact_eq : (P₂.action g P₂.base).1 = (P₁.action g ⟨P₂.base.1, hmem⟩).1 := by
    rcases P₁ with ⟨_, _, _, _, _⟩; rcases P₂ with ⟨_, _, _, _, _⟩; cases heq; rfl
  change P₂.toHomeoFun g h x = P₁.toHomeoFun (g * g₀) h x
  rw [P₂.toHomeoFun_apply, P₁.toHomeoFun_apply, hact_eq, ← hg₀, P₁.isSkew.2.2.1]
/-- Right-shift equivalent continuous cotranslations induce the same unpointed
`TransitiveSkewProduct`. -/
theorem toTransitiveSkewProduct_eq_of_rightShiftRel [IsTopologicalGroup G]
    (hinv : @ContinuousInv (X ≃ₜ X) Homeomorph.forwardCompactOpen _)
    {Z₁ Z₂ : ContinuousCotranslation X G} (hrel : rightShiftRel Z₁ Z₂) :
    Z₁.toTransitiveSkewProduct hinv = Z₂.toTransitiveSkewProduct hinv := by
  obtain ⟨g₀, hg₀⟩ := hrel
  have hmap : ∀ g : G, Z₂.toSkewMap g = Z₁.toSkewMap (g * g₀) := fun g ↦ by
    ext ⟨h, x⟩; change (Z₂.1 g h).ofTopology x = (Z₁.1 (g * g₀) h).ofTopology x; rw [hg₀ g h]
  have hhull : Z₁.hull = Z₂.hull := by
    ext ψ; constructor
    · rintro ⟨g, rfl⟩; exact ⟨g * g₀⁻¹, by rw [hmap, mul_assoc, inv_mul_cancel, mul_one]⟩
    · rintro ⟨g, rfl⟩; exact ⟨g * g₀, (hmap g).symm⟩
  refine TransitiveSkewProduct.ext hhull ?_; intro g ψ h₁ h₂; ext ⟨k, x⟩
  have hhom : Z₁.isAdmissibleHull_hull.homeomorphAt h₁ g =
      Z₂.isAdmissibleHull_hull.homeomorphAt h₂ g :=
    (Z₁.isAdmissibleHull_hull.homeomorphAt_unique h₁ g
      (Z₂.isAdmissibleHull_hull.homeomorphAt_toContinuousMap h₂ g)).symm
  have h1 : ((Z₁.toTransitiveSkewProduct hinv).action g ⟨ψ, h₁⟩).1 (k, x) =
      ψ (k * g, (Z₁.isAdmissibleHull_hull.homeomorphAt h₁ g).symm x) := rfl
  have h2 : ((Z₂.toTransitiveSkewProduct hinv).action g ⟨ψ, h₂⟩).1 (k, x) =
      ψ (k * g, (Z₂.isAdmissibleHull_hull.homeomorphAt h₂ g).symm x) := rfl
  rw [h1, h2, hhom]
/-- **Theorem 3.8 repaired (unpointed quotient correspondence)**: unpointed nonempty transitive
skew-product dynamical systems correspond bijectively to `ContinuousCotranslation X G` modulo
`rightShiftRel`. -/
noncomputable def unpointedSkewEquivCotranslationQuotient [IsTopologicalGroup G]
    (hinv : @ContinuousInv (X ≃ₜ X) Homeomorph.forwardCompactOpen _) :
    TransitiveSkewProduct X G ≃ Quotient (rightShiftSetoid X G) where
  toFun T := Quotient.mk (rightShiftSetoid X G)
    (PointedTransitiveSkewProduct.toContinuousCotranslation
      ⟨T.hull, T.action, ⟨T.nonempty.some, T.nonempty.some_mem⟩, T.isSkew, T.isTrans⟩)
  invFun := Quotient.lift (fun Z ↦ Z.toTransitiveSkewProduct hinv)
    fun _ _ hrel ↦ toTransitiveSkewProduct_eq_of_rightShiftRel hinv hrel
  left_inv T := congrArg PointedTransitiveSkewProduct.toTransitiveSkewProduct
    (PointedTransitiveSkewProduct.toContinuousCotranslation_toPointed_left_inv hinv
      ⟨T.hull, T.action, ⟨T.nonempty.some, T.nonempty.some_mem⟩, T.isSkew, T.isTrans⟩)
  right_inv q := by
    induction q using Quotient.ind with
    | _ Z =>
      apply Quotient.sound
      let P := Z.toPointedTransitiveSkewProduct hinv; let T := P.toTransitiveSkewProduct
      let P' : PointedTransitiveSkewProduct X G :=
        ⟨T.hull, T.action, ⟨T.nonempty.some, T.nonempty.some_mem⟩, T.isSkew, T.isTrans⟩
      have hrel := toContinuousCotranslation_rightShiftRel_of_eq
        (show P'.toTransitiveSkewProduct = P.toTransitiveSkewProduct from rfl)
      rw [ContinuousCotranslation.toPointed_toContinuousCotranslation_right_inv hinv Z] at hrel
      exact hrel
end QuotientEquiv
section QuotientSpecializations
variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G]
/-- Compact Hausdorff specialization of `unpointedSkewEquivCotranslationQuotient`. -/
noncomputable def unpointedSkewEquivCotranslationQuotientOfCompact [CompactSpace X] [T2Space X] :
    TransitiveSkewProduct X G ≃ Quotient (rightShiftSetoid X G) :=
  let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.forwardCompactOpen
  unpointedSkewEquivCotranslationQuotient
    ⟨Homeomorph.continuous_symm_forwardCompactOpen_of_compact_t2⟩
/-- Locally-connected locally-compact Hausdorff specialization of
`unpointedSkewEquivCotranslationQuotient`. -/
noncomputable def unpointedSkewEquivCotranslationQuotientOfLocallyConnected
    [LocallyCompactSpace X] [LocallyConnectedSpace X] [T2Space X] :
    TransitiveSkewProduct X G ≃ Quotient (rightShiftSetoid X G) :=
  let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.forwardCompactOpen
  unpointedSkewEquivCotranslationQuotient
    ⟨Homeomorph.continuous_symm_forwardCompactOpen_of_locallyConnected⟩
end QuotientSpecializations
end UnpointedQuotient
section AutonomousAndWitnesses
/-- A continuous cotranslation `Z` is autonomous iff its transitive hull `Z.hull` is
`Subsingleton`. -/
theorem isAutonomous_iff_subsingleton_hull {X G : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [Group G] [TopologicalSpace G] (Z : ContinuousCotranslation X G) :
    IsAutonomousCotranslation (fun g h ↦ (Z.1 g h).ofTopology) ↔ Subsingleton Z.hull := by
  rw [isAutonomousCotranslation_def]; constructor
  · intro hauto; refine ⟨fun ⟨_, ⟨g₁, rfl⟩⟩ ⟨_, ⟨g₂, rfl⟩⟩ ↦ ?_⟩
    ext ⟨h, x⟩; exact congrArg (fun e : X ≃ₜ X ↦ e x) (hauto g₁ h g₂)
  · intro hsub g h k
    have heq : (⟨Z.toSkewMap g, Z.toSkewMap_mem_hull g⟩ : Z.hull) =
        ⟨Z.toSkewMap k, Z.toSkewMap_mem_hull k⟩ := hsub.allEq _ _
    ext x; exact congrArg (fun ψ : Z.hull ↦ ψ.1 (h, x)) heq
/-- A pointed transitive skew-product `P` corresponds to an autonomous cotranslation iff its hull
`P.hull` is `Subsingleton`. -/
theorem PointedTransitiveSkewProduct.isAutonomous_iff_subsingleton_hull {X G : Type*}
    [TopologicalSpace X] [Group G] [TopologicalSpace G]
    (P : PointedTransitiveSkewProduct X G) :
    IsAutonomousCotranslation P.toHomeoFun ↔ Subsingleton P.hull := by
  rw [isAutonomousCotranslation_def]; constructor
  · intro hauto; refine ⟨fun ψ₁ ψ₂ ↦ ?_⟩
    obtain ⟨g₁, rfl⟩ := P.isTrans P.base ψ₁; obtain ⟨g₂, rfl⟩ := P.isTrans P.base ψ₂
    ext ⟨h, x⟩; simpa using congrArg (fun e : X ≃ₜ X ↦ e x) (hauto g₁ h g₂)
  · intro hsub g h k; ext x
    have heq : P.action g P.base = P.action k P.base := hsub.allEq _ _; simp [heq]
section AutonomousWitness
variable (G X : Type*) [TopologicalSpace X] [Group G] [TopologicalSpace G] [MulAction G X]
  [ContinuousSMul G X]
/-- Pointed transitive skew-product arising from a continuous left group action of `G` on `X`. -/
def pointedAutonomousSkewProduct : PointedTransitiveSkewProduct X G where
  hull := {actionContinuousMap G X}; action _ ψ := ψ
  base := ⟨actionContinuousMap G X, mem_singleton _⟩
  isSkew := isSkewProduct_singleton_actionContinuousMap G X
  isTrans := isTransitiveSkewProduct_singleton_actionContinuousMap G X
/-- The hull of `pointedAutonomousSkewProduct G X` is a subsingleton. -/
theorem subsingleton_pointedAutonomousSkewProduct_hull :
    Subsingleton (pointedAutonomousSkewProduct G X).hull :=
  ⟨fun ψ₁ ψ₂ ↦ Subtype.ext ((mem_singleton_iff.mp ψ₁.2).trans (mem_singleton_iff.mp ψ₂.2).symm)⟩
end AutonomousWitness
/-- Pointed transitive skew-product witness from `shearFamily`. -/
noncomputable def pointedShearSkewProduct :
    PointedTransitiveSkewProduct (EuclideanSpace ℝ (Fin 2)) (Multiplicative ℤ) where
  hull := diffEqHull shearFamily; action := diffEqShift shearFamily
  base := ⟨diffEqMap shearFamily 0, mem_diffEqHull shearFamily 0⟩
  isSkew := isSkewProduct_shearFamily; isTrans := isTransitiveSkewProduct_shearFamily
/-- `pointedShearSkewProduct` has a non-subsingleton hull. -/
theorem pointedShearSkewProduct_not_subsingleton : ¬ Subsingleton pointedShearSkewProduct.hull :=
  not_subsingleton_diffEqHull_shearFamily
/-- The cotranslation induced by `pointedShearSkewProduct` is not autonomous. -/
theorem pointedShearSkewProduct_not_autonomous :
    ¬ IsAutonomousCotranslation pointedShearSkewProduct.toHomeoFun := by
  rw [PointedTransitiveSkewProduct.isAutonomous_iff_subsingleton_hull]
  exact pointedShearSkewProduct_not_subsingleton
end AutonomousAndWitnesses
end Equivalences

/-! ### 5. Statement-sharpness counterexamples for Theorem 3.8 -/

section Counterexamples

section DijkstraCounterexample
private lemma lt_four_pow (k : ℕ) : k < 4 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk; · decide
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    calc k + 1 ≤ k + k := by omega
      _ < 4 ^ k + 4 ^ k := by omega
      _ ≤ 4 ^ (k + 1) := by rw [pow_succ']; omega
private lemma four_pow_succ_disjoint {a b : ℕ} (hab : a < b) : 4 ^ (a + 1) + a < 4 ^ (b + 1) := by
  have ha := lt_trans (Nat.lt_succ_self a) (lt_four_pow (a + 1))
  have hb := Nat.pow_le_pow_right (by decide : 1 ≤ 4) (by omega : a + 2 ≤ b + 1)
  have h4 : 4 ^ (a + 2) = 4 * 4 ^ (a + 1) := pow_succ' 4 (a + 1); omega
/-- Index-block matcher identifying `[4 ^ (k + 1), 4 ^ (k + 1) + k]` for `k ≥ 1`. -/
def dijkstraMatch (n : ℕ) : Option ℕ :=
  (List.range (n + 1)).find? fun k ↦ 1 ≤ k ∧ 4 ^ (k + 1) ≤ n ∧ n ≤ 4 ^ (k + 1) + k
private lemma dijkstraMatch_eq_some_of_mem {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k) :
    dijkstraMatch (4 ^ (k + 1) + j) = some k := by
  rw [dijkstraMatch, List.find?_eq_some_iff_append]
  have hkn : k + 1 ≤ 4 ^ (k + 1) + j + 1 := by have := lt_four_pow (k + 1); omega
  refine ⟨by simp only [decide_eq_true_eq]; exact ⟨hk, by omega, by omega⟩, List.range k,
    (List.range (4 ^ (k + 1) + j + 1)).drop (k + 1), ?_, ?_⟩
  · have h1 := List.take_append_drop (k + 1) (List.range (4 ^ (k + 1) + j + 1))
    rw [List.take_range, Nat.min_eq_left hkn, List.range_succ, List.append_assoc,
      List.singleton_append] at h1; exact h1.symm
  · intro m hm; rw [List.mem_range] at hm
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_le]
    intro _ _; exact lt_of_lt_of_le (four_pow_succ_disjoint hm) (by omega)
private lemma dijkstraMatch_eq_none_of_not_mem {n : ℕ}
    (hnone : ∀ k : ℕ, 1 ≤ k → 4 ^ (k + 1) ≤ n → ¬ n ≤ 4 ^ (k + 1) + k) :
    dijkstraMatch n = none := by
  rw [dijkstraMatch, List.find?_eq_none]
  intro k _; simp only [decide_eq_true_eq, not_and]; exact hnone k
/-- Natural-number time-step homeomorphism sequence on `Homeomorph.dijkstraSet`. -/
noncomputable def dijkstraStepNat : ℕ → (Homeomorph.dijkstraSet ≃ₜ Homeomorph.dijkstraSet)
  | n => match h : dijkstraMatch n with
    | none => Homeomorph.refl _
    | some k =>
      let j := n - 4 ^ (k + 1)
      if j = 0 then Homeomorph.dijkstraHomeomorph k
      else if j = 1 then (Homeomorph.dijkstraHomeomorph k).symm
      else dijkstraStepNat j
termination_by n => n
decreasing_by
  have hspec : 1 ≤ k ∧ 4 ^ (k + 1) ≤ n ∧ n ≤ 4 ^ (k + 1) + k := by
    simpa only [decide_eq_true_eq] using List.find?_some h
  have hklt := lt_trans (Nat.lt_succ_self k) (lt_four_pow (k + 1)); omega
private lemma dijkstraStepNat_center {k : ℕ} (hk : 1 ≤ k) :
    dijkstraStepNat (4 ^ (k + 1)) = Homeomorph.dijkstraHomeomorph k := by
  rw [dijkstraStepNat, show 4 ^ (k + 1) = 4 ^ (k + 1) + 0 from rfl,
    dijkstraMatch_eq_some_of_mem hk (Nat.zero_le k)]; simp
private lemma dijkstraStepNat_center_add_one {k : ℕ} (hk : 1 ≤ k) :
    dijkstraStepNat (4 ^ (k + 1) + 1) = (Homeomorph.dijkstraHomeomorph k).symm := by
  rw [dijkstraStepNat, dijkstraMatch_eq_some_of_mem hk hk]; simp
private lemma dijkstraStepNat_shift {k j : ℕ} (hj2 : 2 ≤ j) (hjk : j ≤ k) :
    dijkstraStepNat (4 ^ (k + 1) + j) = dijkstraStepNat j := by
  rw [dijkstraStepNat, dijkstraMatch_eq_some_of_mem (by omega) hjk]; dsimp only
  rw [show 4 ^ (k + 1) + j - 4 ^ (k + 1) = j by omega]; split_ifs <;> [omega; omega; rfl]
private lemma dijkstraStepNat_eq_refl_of_lt_16 {n : ℕ} (hn : n < 16) :
    dijkstraStepNat n = Homeomorph.refl _ := by
  rw [dijkstraStepNat, dijkstraMatch_eq_none_of_not_mem]; intro k hk hlo
  have h16 := Nat.pow_le_pow_right (by decide : 1 ≤ 4) (by omega : 2 ≤ k + 1); omega
private lemma dijkstraStepNat_eq_refl_of_gap {k n : ℕ} (hk : 2 ≤ k)
    (hlo : 4 ^ k + (k - 1) < n) (hhi : n < 4 ^ (k + 1)) :
    dijkstraStepNat n = Homeomorph.refl _ := by
  rw [dijkstraStepNat, dijkstraMatch_eq_none_of_not_mem]; rintro m hm hm_lo hm_hi
  rcases lt_trichotomy m k with hmk | rfl | hmk
  · have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 4) (by omega : m + 1 ≤ k); omega
  · omega
  · have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 4) (by omega : k + 1 ≤ m + 1); omega
/-- Time-step homeomorphism family `ℤ → (dijkstraSet ≃ₜ dijkstraSet)` for Dijkstra's example. -/
noncomputable def dijkstraStep (n : ℤ) : Homeomorph.dijkstraSet ≃ₜ Homeomorph.dijkstraSet :=
  if 0 ≤ n then dijkstraStepNat n.toNat else Homeomorph.refl Homeomorph.dijkstraSet
/-- Continuous cotranslation on `Homeomorph.dijkstraSet` over `Multiplicative ℤ`. -/
noncomputable def dijkstraCotranslation :
    ContinuousCotranslation Homeomorph.dijkstraSet (Multiplicative ℤ) :=
  ⟨fun g h ↦ WithTopology.toTopology Homeomorph.forwardCompactOpen
      (((intCotranslationEquiv (Homeomorph.dijkstraSet ≃ₜ Homeomorph.dijkstraSet)).symm
        dijkstraStep).1 g h), continuous_of_discreteTopology,
    ((intCotranslationEquiv (Homeomorph.dijkstraSet ≃ₜ Homeomorph.dijkstraSet)).symm
      dijkstraStep).2⟩
/-- Bilateral continuous cotranslation corresponding to `dijkstraCotranslation`. -/
noncomputable def dijkstraBilateralCotranslation :
    BilateralContinuousCotranslation Homeomorph.dijkstraSet (Multiplicative ℤ) :=
  continuousCotranslationEquivBilateral _ _ dijkstraCotranslation
/-- Hull `Y ⊆ C(Multiplicative ℤ × dijkstraSet, dijkstraSet)` of `dijkstraCotranslation`. -/
noncomputable def dijkstraHull :
    Set C(Multiplicative ℤ × Homeomorph.dijkstraSet, Homeomorph.dijkstraSet) :=
  dijkstraCotranslation.hull
/-- Left shift action `σ` on `dijkstraHull` sending `(h, ψ_g)` to `ψ_{h * g}`. -/
noncomputable def dijkstraAction : Multiplicative ℤ → dijkstraHull → dijkstraHull :=
  dijkstraCotranslation.action
private lemma dijkstraStep_nonneg {n : ℤ} (hn : 0 ≤ n) :
    dijkstraStep n = dijkstraStepNat n.toNat := by simp [dijkstraStep, hn]
private lemma dijkstraCotranslation_eval (g m : ℤ) :
    (dijkstraCotranslation.1 (Multiplicative.ofAdd g) (Multiplicative.ofAdd m)).ofTopology =
      intAddCotranslationOfMap dijkstraStep g m := by
  change (((intCotranslationEquiv _).symm dijkstraStep).1
    (Multiplicative.ofAdd g) (Multiplicative.ofAdd m)) = _
  rw [intCotranslationEquiv_symm_apply, toAdd_ofAdd, toAdd_ofAdd]
private lemma dijkstraStep_four_pow_add (k j : ℕ) :
    dijkstraStep (((4 ^ (k + 1) : ℕ) : ℤ) + (j : ℤ)) = dijkstraStepNat (4 ^ (k + 1) + j) := by
  rw [dijkstraStep_nonneg (by positivity), ← Nat.cast_add, Int.toNat_natCast]
private lemma dijkstraCotranslation_prod_eq_of_ge {m : ℤ} :
    (∀ᶠ k in atTop,
      (dijkstraCotranslation.1 (Multiplicative.ofAdd ((4 ^ (k + 1) : ℕ) : ℤ))
        (Multiplicative.ofAdd m)).ofTopology =
      (dijkstraCotranslation.1 1 (Multiplicative.ofAdd m)).ofTopology) ∨ m = 1 := by
  rcases eq_or_ne m 1 with rfl | hm1; · exact Or.inr rfl
  refine Or.inl ?_; have h01 : (1 : Multiplicative ℤ) = Multiplicative.ofAdd 0 := rfl
  rcases le_or_gt m 0 with hm0 | hmpos
  · refine eventually_atTop.mpr ⟨m.natAbs + 2, fun k hk ↦ ?_⟩
    rw [h01, dijkstraCotranslation_eval, dijkstraCotranslation_eval]
    rcases eq_or_lt_of_le hm0 with rfl | hmneg; · simp
    have hnpos : ¬ (0 < m) := not_lt.mpr hm0; have hm_neg : m = -(m.natAbs : ℤ) := by omega
    have hL : intAddCotranslationOfMap dijkstraStep ((4 ^ (k + 1) : ℕ) : ℤ) m = 1 := by
      rw [intAddCotranslationOfMap_def]; simp only [hnpos, ↓reduceIte, hmneg.ne]
      refine List.prod_eq_one fun e he ↦ ?_
      rcases List.mem_map.mp he with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
      have hle : m.natAbs ≤ 4 ^ (k + 1) := by have := lt_four_pow (k + 1); omega
      have hsum : ((4 ^ (k + 1) : ℕ) : ℤ) + m + (j : ℤ) =
          ((4 ^ (k + 1) + j - m.natAbs : ℕ) : ℤ) := by rw [hm_neg]; omega
      have hgap : dijkstraStep (((4 ^ (k + 1) : ℕ) : ℤ) + m + (j : ℤ)) = Homeomorph.refl _ := by
        rw [hsum, dijkstraStep_nonneg (Int.natCast_nonneg _), Int.toNat_natCast]
        refine dijkstraStepNat_eq_refl_of_gap (k := k) (by omega) ?_ ?_
        · have hk4 := lt_four_pow k; have h4 := pow_succ' 4 k; omega
        · have hj_lt : j < m.natAbs := by omega
          omega
      rw [hgap]; exact inv_one
    have hR : intAddCotranslationOfMap dijkstraStep 0 m = 1 := by
      rw [intAddCotranslationOfMap_def]; simp only [hnpos, ↓reduceIte, hmneg.ne]
      refine List.prod_eq_one fun e he ↦ ?_
      rcases List.mem_map.mp he with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
      have hneg : ¬ (0 ≤ (0 : ℤ) + m + (j : ℤ)) := by omega
      simp only [dijkstraStep, hneg, ↓reduceIte]; exact inv_one
    rw [hL, hR]
  · refine eventually_atTop.mpr ⟨m.toNat + 1, fun k hk ↦ ?_⟩
    rw [h01, dijkstraCotranslation_eval, dijkstraCotranslation_eval]; have hk1 : 1 ≤ k := by omega
    have hprod_split : ∀ (A : ℤ → (Homeomorph.dijkstraSet ≃ₜ Homeomorph.dijkstraSet)) (n : ℤ),
        intAddCotranslationOfMap A n m =
          ((List.range (m.toNat - 2)).map (fun j : ℕ ↦ A (n + m - 1 - (j : ℤ)))).prod *
            A (n + 1) * A n := fun A n ↦ by
      rw [intAddCotranslationOfMap_def]; simp only [hmpos, ↓reduceIte]
      nth_rw 1 [show m.toNat = (m.toNat - 2) + 1 + 1 by omega]
      rw [List.range_succ, List.range_succ]
      simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one]
      rw [show n + m - 1 - ↑(m.toNat - 2) = n + 1 by omega,
        show n + m - 1 - ↑(m.toNat - 2 + 1) = n by omega]
    rw [hprod_split dijkstraStep ((4 ^ (k + 1) : ℕ) : ℤ), hprod_split dijkstraStep 0]
    have hcancelL :
        dijkstraStep (((4 ^ (k + 1) : ℕ) : ℤ) + 1) * dijkstraStep ((4 ^ (k + 1) : ℕ) : ℤ) =
          1 := by
      have h0 := dijkstraStep_four_pow_add k 0; simp only [Nat.cast_zero, add_zero] at h0
      have h1 := dijkstraStep_four_pow_add k 1; rw [Nat.cast_one] at h1
      rw [h1, h0, dijkstraStepNat_center_add_one hk1, dijkstraStepNat_center hk1]; ext x; simp
    have hcancelR : dijkstraStep (0 + 1) * dijkstraStep 0 = 1 := by
      rw [zero_add, dijkstraStep_nonneg (by decide), dijkstraStep_nonneg (by decide),
        dijkstraStepNat_eq_refl_of_lt_16 (by decide), dijkstraStepNat_eq_refl_of_lt_16 (by decide)]
      ext x; simp
    rw [mul_assoc _ (dijkstraStep _), hcancelL, mul_one, mul_assoc _ (dijkstraStep _), hcancelR,
      mul_one]
    refine congrArg List.prod (List.map_congr_left fun j hj ↦ ?_); rw [List.mem_range] at hj
    have hr_eq : m - 1 - (j : ℤ) = ((m.toNat - 1 - j : ℕ) : ℤ) := by omega
    rw [zero_add, add_sub_assoc, add_sub_assoc, hr_eq, dijkstraStep_four_pow_add k _,
      dijkstraStep_nonneg (Int.natCast_nonneg _), Int.toNat_natCast,
      dijkstraStepNat_shift (by omega) (by omega)]
private lemma tendsto_dijkstra_pow_map :
    Tendsto
      (fun k : ℕ ↦ dijkstraCotranslation.toSkewMap (Multiplicative.ofAdd ((4 ^ (k + 1) : ℕ) : ℤ)))
      atTop (𝓝 (dijkstraCotranslation.toSkewMap 1)) := by
  rw [ContinuousMap.tendsto_nhds_compactOpen]; intro K hK U hU hKU
  have hK₁_fin : (Prod.fst '' K).Finite := (hK.image continuous_fst).finite_of_discrete
  let Km : Multiplicative ℤ → Set Homeomorph.dijkstraSet :=
    fun m ↦ Prod.snd '' (K ∩ Prod.fst ⁻¹' {m})
  have hslice : ∀ m : Multiplicative ℤ, ∀ᶠ k in atTop,
      MapsTo ((dijkstraCotranslation.toSkewMap
        (Multiplicative.ofAdd ((4 ^ (k + 1) : ℕ) : ℤ))).curry m) (Km m) U := fun m ↦ by
    have hm_maps : MapsTo ((dijkstraCotranslation.toSkewMap 1).curry m) (Km m) U := by
      rintro x ⟨⟨m', x'⟩, ⟨hmem, hm'⟩, rfl⟩
      rw [mem_preimage, mem_singleton_iff] at hm'; subst hm'; exact hKU hmem
    have htend : Tendsto (fun k : ℕ ↦ (dijkstraCotranslation.toSkewMap
          (Multiplicative.ofAdd ((4 ^ (k + 1) : ℕ) : ℤ))).curry m)
        atTop (𝓝 ((dijkstraCotranslation.toSkewMap 1).curry m)) := by
      rcases dijkstraCotranslation_prod_eq_of_ge (m := m.toAdd) with hev | hm1
      · refine tendsto_nhds_of_eventually_eq ?_; filter_upwards [hev] with k hk; ext x
        simp only [ContinuousMap.curry_apply, ContinuousCotranslation.toSkewMap_apply]
        rw [← ofAdd_toAdd m, hk]
      · have hm_eq : m = Multiplicative.ofAdd 1 := by simpa using congrArg Multiplicative.ofAdd hm1
        subst hm_eq
        let _ : TopologicalSpace (Homeomorph.dijkstraSet ≃ₜ Homeomorph.dijkstraSet) :=
          Homeomorph.forwardCompactOpen
        have ht0 := Homeomorph.isInducing_toContinuousMap_forwardCompactOpen.tendsto_nhds_iff.mp
          Homeomorph.tendsto_dijkstraHomeomorph_forwardCompactOpen
        have h1 : (dijkstraCotranslation.toSkewMap 1).curry (Multiplicative.ofAdd 1) =
            (Homeomorph.refl Homeomorph.dijkstraSet).toContinuousMap := by
          ext x; rw [ContinuousMap.curry_apply, ContinuousCotranslation.toSkewMap_apply,
            Homeomorph.toContinuousMap_apply]
          have h01 : (1 : Multiplicative ℤ) = Multiplicative.ofAdd 0 := rfl
          rw [h01, dijkstraCotranslation_eval, intAddCotranslationOfMap_one,
            dijkstraStep_nonneg (by decide), dijkstraStepNat_eq_refl_of_lt_16 (by decide)]
        rw [h1]
        have hfn : (fun k : ℕ ↦
              (dijkstraCotranslation.toSkewMap
                (Multiplicative.ofAdd ((4 ^ (k + 1) : ℕ) : ℤ))).curry
                (Multiplicative.ofAdd 1)) =ᶠ[atTop]
            (fun k : ℕ ↦ (Homeomorph.dijkstraHomeomorph k).toContinuousMap) := by
          refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩; ext x
          rw [ContinuousMap.curry_apply, ContinuousCotranslation.toSkewMap_apply,
            Homeomorph.toContinuousMap_apply, dijkstraCotranslation_eval,
            intAddCotranslationOfMap_one, dijkstraStep_nonneg (Int.natCast_nonneg _),
            Int.toNat_natCast, dijkstraStepNat_center hk]
        exact ht0.congr' hfn.symm
    exact (ContinuousMap.tendsto_nhds_compactOpen.mp htend) (Km m)
      ((hK.inter_right ((isClosed_discrete {m}).preimage continuous_fst)).image continuous_snd)
      U hU hm_maps
  have hall := hK₁_fin.eventually_all.mpr fun m _ ↦ hslice m
  filter_upwards [hall] with k hk ⟨m, x⟩ hmx
  exact hk m (mem_image_of_mem Prod.fst hmx) ⟨(m, x), ⟨hmx, rfl⟩, rfl⟩
/-- `dijkstraAction (Multiplicative.ofAdd 1)` is not continuous on
`dijkstraHull`. -/
theorem not_continuous_dijkstraAction_one :
    ¬ Continuous (dijkstraAction (Multiplicative.ofAdd 1)) := by
  intro hcont
  let ψ : ℕ → dijkstraHull := fun k ↦ ⟨dijkstraCotranslation.toSkewMap
    (Multiplicative.ofAdd ((4 ^ (k + 1) : ℕ) : ℤ)), dijkstraCotranslation.toSkewMap_mem_hull _⟩
  let ψ₀ : dijkstraHull :=
    ⟨dijkstraCotranslation.toSkewMap 1, dijkstraCotranslation.toSkewMap_mem_hull 1⟩
  have ht_act : Tendsto (fun k ↦ dijkstraAction (Multiplicative.ofAdd 1) (ψ k)) atTop
      (𝓝 (dijkstraAction (Multiplicative.ofAdd 1) ψ₀)) :=
    (hcont.tendsto ψ₀).comp (tendsto_subtype_rng.mpr tendsto_dijkstra_pow_map)
  have ht_slice : Tendsto (fun k ↦ (dijkstraAction (Multiplicative.ofAdd 1) (ψ k)).1.curry
      (Multiplicative.ofAdd 1)) atTop
      (𝓝 ((dijkstraAction (Multiplicative.ofAdd 1) ψ₀).1.curry (Multiplicative.ofAdd 1))) :=
    ((ContinuousMap.continuous_precomp (ContinuousMap.prodMk
      (ContinuousMap.const _ (Multiplicative.ofAdd 1)) (ContinuousMap.id _))).comp
      continuous_subtype_val).continuousAt.tendsto.comp ht_act
  have hlhs : (fun k ↦ (dijkstraAction (Multiplicative.ofAdd 1) (ψ k)).1.curry
      (Multiplicative.ofAdd 1)) =ᶠ[atTop]
      fun k ↦ (Homeomorph.dijkstraHomeomorph k).symm.toContinuousMap := by
    refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩; ext x
    rw [ContinuousMap.curry_apply, Homeomorph.toContinuousMap_apply]
    have hact : (dijkstraAction (Multiplicative.ofAdd 1) (ψ k)).1 =
        dijkstraCotranslation.toSkewMap (Multiplicative.ofAdd (1 + ((4 ^ (k + 1) : ℕ) : ℤ))) :=
      congrArg Subtype.val (dijkstraCotranslation.action_toSkewMap _ _)
    have hs := dijkstraStep_four_pow_add k 1; rw [Nat.cast_one] at hs
    rw [hact, ContinuousCotranslation.toSkewMap_apply, dijkstraCotranslation_eval,
      intAddCotranslationOfMap_one, add_comm, hs, dijkstraStepNat_center_add_one hk]
  have hrhs : (dijkstraAction (Multiplicative.ofAdd 1) ψ₀).1.curry (Multiplicative.ofAdd 1) =
      (Homeomorph.refl Homeomorph.dijkstraSet).toContinuousMap := by
    ext x; rw [ContinuousMap.curry_apply, Homeomorph.toContinuousMap_apply]
    have hact : (dijkstraAction (Multiplicative.ofAdd 1) ψ₀).1 =
        dijkstraCotranslation.toSkewMap (Multiplicative.ofAdd 1) := by
      change (dijkstraCotranslation.action (Multiplicative.ofAdd 1)
        ⟨dijkstraCotranslation.toSkewMap 1, dijkstraCotranslation.toSkewMap_mem_hull 1⟩).1 = _
      simpa only [mul_one] using congrArg Subtype.val
        (dijkstraCotranslation.action_toSkewMap (Multiplicative.ofAdd 1) 1)
    rw [hact, ContinuousCotranslation.toSkewMap_apply, dijkstraCotranslation_eval,
      intAddCotranslationOfMap_one, dijkstraStep_nonneg (by decide),
      dijkstraStepNat_eq_refl_of_lt_16 (by decide)]
  rw [hrhs] at ht_slice
  let _ : TopologicalSpace (Homeomorph.dijkstraSet ≃ₜ Homeomorph.dijkstraSet) :=
    Homeomorph.forwardCompactOpen
  exact Homeomorph.not_tendsto_dijkstraHomeomorph_symm_forwardCompactOpen
    (Homeomorph.isInducing_toContinuousMap_forwardCompactOpen.tendsto_nhds_iff.mpr
      (ht_slice.congr' hlhs))
/-- `(dijkstraSet, Multiplicative ℤ, dijkstraHull, dijkstraAction)` is NOT a skew-product
dynamical system. -/
theorem not_isSkewProduct_dijkstraHull :
    ¬ IsSkewProduct Homeomorph.dijkstraSet (Multiplicative ℤ) dijkstraHull dijkstraAction :=
  fun hsp ↦ not_continuous_dijkstraAction_one
    (hsp.2.2.2.1.comp (continuous_const.prodMk continuous_id))
/-- No action `σ` realizing `σ h ψ_g = ψ_{h * g}` on `dijkstraHull` can form a
skew-product dynamical system. -/
theorem not_exists_isSkewProduct_dijkstraHull :
    ¬ ∃ σ : Multiplicative ℤ → dijkstraHull → dijkstraHull,
      (∀ h g : Multiplicative ℤ, σ h ⟨dijkstraCotranslation.toSkewMap g,
          dijkstraCotranslation.toSkewMap_mem_hull g⟩ =
        ⟨dijkstraCotranslation.toSkewMap (h * g),
          dijkstraCotranslation.toSkewMap_mem_hull (h * g)⟩) ∧
      IsSkewProduct Homeomorph.dijkstraSet (Multiplicative ℤ) dijkstraHull σ := by
  rintro ⟨σ, hσ, hsp⟩
  have heq : σ = dijkstraAction := by
    funext h ⟨_, ⟨g, rfl⟩⟩; exact (hσ h g).trans (dijkstraCotranslation.action_toSkewMap h g).symm
  rw [heq] at hsp; exact not_isSkewProduct_dijkstraHull hsp
end DijkstraCounterexample

section SinShiftCounterexample
/-- Continuity of `a ↦ Homeomorph.addRight (c a)` into `WithForwardCompactOpen`. -/
theorem continuous_addRight_forwardCompactOpen {A : Type*} [TopologicalSpace A]
    {c : A → ℝ} (hc : Continuous c) :
    Continuous (fun a : A ↦
      WithTopology.toTopology Homeomorph.forwardCompactOpen (Homeomorph.addRight (c a))) := by
  rw [continuous_withForwardCompactOpen_iff]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have heq : (Function.uncurry fun a : A ↦ (WithTopology.toTopology Homeomorph.forwardCompactOpen
        (Homeomorph.addRight (c a))).ofTopology.toContinuousMap) = fun p : A × ℝ ↦ p.2 + c p.1 := by
    funext ⟨a, x⟩; change (Homeomorph.addRight (c a)).toContinuousMap x = x + c a
    rw [Homeomorph.toContinuousMap_apply]; rfl
  rw [heq]; exact continuous_snd.add (hc.comp continuous_fst)
/-- Shifted sine-shift maps satisfy the cotranslation identity. -/
theorem isCotranslation_sinShift (shift : ℝ) :
    IsCotranslation (fun r t : Multiplicative ℝ ↦ Homeomorph.addRight
      (Real.sin (r.toAdd + shift + t.toAdd) - Real.sin (r.toAdd + shift))) := by
  intro g h k; ext x
  change x + (Real.sin (g.toAdd + shift + (k.toAdd + h.toAdd)) - Real.sin (g.toAdd + shift)) =
    (x + (Real.sin (g.toAdd + shift + h.toAdd) - Real.sin (g.toAdd + shift))) +
      (Real.sin ((h.toAdd + g.toAdd) + shift + k.toAdd) - Real.sin ((h.toAdd + g.toAdd) + shift))
  ring_nf
/-- Nonautonomous sine-shift continuous cotranslation on `(ℝ, Multiplicative ℝ)`. -/
noncomputable def sinShiftCotranslation : ContinuousCotranslation ℝ (Multiplicative ℝ) :=
  ⟨fun r t ↦ WithTopology.toTopology Homeomorph.forwardCompactOpen
      (Homeomorph.addRight (Real.sin (r.toAdd + t.toAdd) - Real.sin r.toAdd)),
    continuous_addRight_forwardCompactOpen <| (Real.continuous_sin.comp
        (continuous_toAdd.comp continuous_fst |>.add (continuous_toAdd.comp continuous_snd))).sub
        (Real.continuous_sin.comp (continuous_toAdd.comp continuous_fst)),
    by simpa only [add_zero] using isCotranslation_sinShift 0⟩
/-- Right-shifted sine-shift continuous cotranslation `Z' r t x = Z (r + 1) t x`. -/
noncomputable def sinShiftCotranslationRightShift : ContinuousCotranslation ℝ (Multiplicative ℝ) :=
  ⟨fun r t ↦ WithTopology.toTopology Homeomorph.forwardCompactOpen
      (Homeomorph.addRight (Real.sin (r.toAdd + 1 + t.toAdd) - Real.sin (r.toAdd + 1))),
    continuous_addRight_forwardCompactOpen <| (Real.continuous_sin.comp
        (((continuous_toAdd.comp continuous_fst).add continuous_const).add
          (continuous_toAdd.comp continuous_snd))).sub
        (Real.continuous_sin.comp ((continuous_toAdd.comp continuous_fst).add continuous_const)),
    isCotranslation_sinShift 1⟩
/-- `sinShiftCotranslation` and `sinShiftCotranslationRightShift` are
distinct continuous cotranslations. -/
theorem sinShiftCotranslation_ne_rightShift :
    sinShiftCotranslation ≠ sinShiftCotranslationRightShift := by
  intro heq
  have h0 := congrArg (fun Z : ContinuousCotranslation ℝ (Multiplicative ℝ) ↦
    (Z.1 1 (Multiplicative.ofAdd Real.pi)).ofTopology 0) heq
  change 0 + (Real.sin (0 + Real.pi) - Real.sin 0) =
    0 + (Real.sin (0 + 1 + Real.pi) - Real.sin (0 + 1)) at h0
  simp only [zero_add, Real.sin_zero, sub_zero, Real.sin_pi, Real.sin_add_pi] at h0
  have hpos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  linarith
/-- Yet `sinShiftCotranslation` and `sinShiftCotranslationRightShift` induce
the exact same unpointed `TransitiveSkewProduct`. -/
theorem sinShiftCotranslation_same_unpointed :
    rightShiftRel sinShiftCotranslation sinShiftCotranslationRightShift ∧
      sinShiftCotranslation.toTransitiveSkewProductOfLocallyConnected =
        sinShiftCotranslationRightShift.toTransitiveSkewProductOfLocallyConnected := by
  have hrel : rightShiftRel sinShiftCotranslation sinShiftCotranslationRightShift :=
    ⟨Multiplicative.ofAdd 1, fun g h ↦ by
      apply WithTopology.ofTopology_injective; ext x
      simp [sinShiftCotranslation, sinShiftCotranslationRightShift]⟩
  exact ⟨hrel, toTransitiveSkewProduct_eq_of_rightShiftRel _ hrel⟩
end SinShiftCounterexample

section PermFinThreeCounterexample
/-- Explicit nonautonomous cotranslation on `ℝ` over `Equiv.Perm (Fin 3)` given by
`Z g h x = x + (h * g) 0 - g 0`. -/
def permFinThreeCotranslationFun (g h : Equiv.Perm (Fin 3)) : ℝ ≃ₜ ℝ :=
  Homeomorph.addRight (((((h * g) (0 : Fin 3) : ℕ) : ℝ) - ((g (0 : Fin 3) : ℕ) : ℝ)))
/-- Evaluation of `permFinThreeCotranslationFun`. -/
@[simp] theorem permFinThreeCotranslationFun_apply (g h : Equiv.Perm (Fin 3)) (x : ℝ) :
    permFinThreeCotranslationFun g h x =
      x + ((((h * g) (0 : Fin 3) : ℕ) : ℝ) - ((g (0 : Fin 3) : ℕ) : ℝ)) := rfl
/-- `permFinThreeCotranslationFun` satisfies the cotranslation identity. -/
theorem isCotranslation_permFinThreeCotranslationFun :
    IsCotranslation permFinThreeCotranslationFun := fun g h k ↦ by
  ext x; simp only [permFinThreeCotranslationFun_apply]
  change x + ((((k * h * g) (0 : Fin 3) : ℕ) : ℝ) - ((g (0 : Fin 3) : ℕ) : ℝ)) =
    (x + ((((h * g) (0 : Fin 3) : ℕ) : ℝ) - ((g (0 : Fin 3) : ℕ) : ℝ))) +
      ((((k * (h * g)) (0 : Fin 3) : ℕ) : ℝ) - (((h * g) (0 : Fin 3) : ℕ) : ℝ))
  rw [mul_assoc k h g]; ring
/-- The point-stabilizer `MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)` is non-normal
and has index `3`. -/
theorem permFinThree_pointStabilizer_not_normal :
    ¬ (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)).Normal ∧
      Nat.card (Equiv.Perm (Fin 3) ⧸
        MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)) = 3 := by
  constructor
  · intro hnorm
    let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2; let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hconj := hnorm.conj_mem s12 (by rw [MulAction.mem_stabilizer_iff]; decide) s01
    rw [MulAction.mem_stabilizer_iff] at hconj
    have hval : (s01 * s12 * s01⁻¹) (0 : Fin 3) = (0 : Fin 3) := hconj; revert hval; decide
  · have hbij : Function.Bijective (fun q :
        Equiv.Perm (Fin 3) ⧸ MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) ↦
        Quotient.liftOn q (fun g ↦ g (0 : Fin 3)) (fun a b hab ↦ by
          have hab' : (a⁻¹ * b) 0 = 0 := by
            simpa [MulAction.mem_stabilizer_iff] using QuotientGroup.leftRel_apply.mp hab
          calc a 0 = a ((a⁻¹ * b) 0) := by rw [hab']
            _ = b 0 := by simp [Equiv.Perm.mul_apply])) := by
      constructor
      · rintro ⟨a⟩ ⟨b⟩ hab; change a 0 = b 0 at hab; change Quotient.mk _ a = Quotient.mk _ b
        rw [QuotientGroup.eq, MulAction.mem_stabilizer_iff]; change (a⁻¹ * b) 0 = 0
        rw [Equiv.Perm.mul_apply, ← hab]; exact Equiv.symm_apply_apply a (0 : Fin 3)
      · intro i; exact ⟨Quotient.mk _ (Equiv.swap 0 i), by simp⟩
    rw [Nat.card_eq_of_bijective _ hbij]; simp
/-- Discrete topology on `Equiv.Perm (Fin 3)` for the `S₃` counterexample. -/
local instance instTopologicalSpacePermFinThree : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
/-- Discrete topology witness on `Equiv.Perm (Fin 3)` for the `S₃` counterexample. -/
local instance instDiscreteTopologyPermFinThree : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
/-- Continuous cotranslation on `(ℝ, Equiv.Perm (Fin 3))` from `permFinThreeCotranslationFun`. -/
def permFinThreeCotranslation : ContinuousCotranslation ℝ (Equiv.Perm (Fin 3)) :=
  ⟨fun g h ↦ WithTopology.toTopology Homeomorph.forwardCompactOpen
      (permFinThreeCotranslationFun g h),
    continuous_of_discreteTopology, isCotranslation_permFinThreeCotranslationFun⟩
/-- The pointed transitive skew-product induced by `permFinThreeCotranslation`. -/
noncomputable def permFinThreeSkewProduct : PointedTransitiveSkewProduct ℝ (Equiv.Perm (Fin 3)) :=
  let _ : TopologicalSpace (ℝ ≃ₜ ℝ) := Homeomorph.forwardCompactOpen
  permFinThreeCotranslation.toPointedTransitiveSkewProduct
    ⟨Homeomorph.continuous_symm_forwardCompactOpen_of_locallyConnected⟩
private lemma permFinThree_toSkewMap_eq_iff (g₁ g₂ : Equiv.Perm (Fin 3)) :
    permFinThreeCotranslation.toSkewMap g₁ = permFinThreeCotranslation.toSkewMap g₂ ↔
      g₁ (0 : Fin 3) = g₂ (0 : Fin 3) := by
  refine ⟨fun heq ↦ by_contra fun hne ↦ ?_, fun h0 ↦ by ext ⟨h, x⟩; change x + _ = x + _; simp [h0]⟩
  have h0 := congrArg
    (fun ψ : C(Equiv.Perm (Fin 3) × ℝ, ℝ) ↦ ψ (Equiv.swap (g₁ 0) (g₂ 0), 0)) heq
  have hsub : (((g₂ (0 : Fin 3) : ℕ) : ℝ) - ((g₁ (0 : Fin 3) : ℕ) : ℝ)) =
      (((g₁ (0 : Fin 3) : ℕ) : ℝ) - ((g₂ (0 : Fin 3) : ℕ) : ℝ)) := by
    simpa [permFinThreeCotranslation, permFinThreeCotranslationFun_apply, Equiv.Perm.mul_apply]
      using h0
  have hnat : (g₂ (0 : Fin 3) : ℕ) = (g₁ (0 : Fin 3) : ℕ) := by
    exact_mod_cast (by linarith : ((g₂ (0 : Fin 3) : ℕ) : ℝ) = ((g₁ (0 : Fin 3) : ℕ) : ℝ))
  exact hne (Fin.ext hnat.symm)
/-- The transitive hull of `permFinThreeSkewProduct` has cardinality `3`. -/
theorem permFinThree_card_hull : Nat.card permFinThreeSkewProduct.hull = 3 := by
  let f : permFinThreeSkewProduct.hull → Fin 3 := fun ψ ↦ (Classical.choose ψ.2) (0 : Fin 3)
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨ψ₁, h₁⟩ ⟨ψ₂, h₂⟩ heq ↦ Subtype.ext ((Classical.choose_spec h₁).symm.trans
      (((permFinThree_toSkewMap_eq_iff _ _).mpr heq).trans (Classical.choose_spec h₂))),
      fun i ↦ ⟨⟨permFinThreeCotranslation.toSkewMap (Equiv.swap 0 i),
        permFinThreeCotranslation.toSkewMap_mem_hull _⟩, by
        simpa [f] using (permFinThree_toSkewMap_eq_iff _ _).mp
          (Classical.choose_spec (permFinThreeCotranslation.toSkewMap_mem_hull (Equiv.swap 0 i)))⟩⟩
  rw [Nat.card_eq_of_bijective f hbij]; simp
/-- The global kernel `{g | ∀ ψ : Y, σ g ψ = ψ}` of `permFinThreeSkewProduct` is
trivial (`⊥`), even though `Y` has size `3`. -/
theorem permFinThree_globalKernel_eq_bot : permFinThreeSkewProduct.isSkew.globalStabilizer = ⊥ := by
  rw [eq_bot_iff]; intro h hh; rw [Subgroup.mem_bot]; ext i
  let g : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  have hact' : permFinThreeCotranslation.toSkewMap (h * g) =
      permFinThreeCotranslation.toSkewMap g := by
    simpa [permFinThreeSkewProduct, ContinuousCotranslation.toPointedTransitiveSkewProduct] using
      congrArg Subtype.val (hh ⟨permFinThreeCotranslation.toSkewMap g,
        permFinThreeCotranslation.toSkewMap_mem_hull g⟩)
  have h0 : (h * g) 0 = g 0 := (permFinThree_toSkewMap_eq_iff (h * g) g).mp hact'
  change Fin.val (h i) = Fin.val i
  rw [show h i = i by simpa [g, Equiv.Perm.mul_apply] using h0]
/-- Proof stabilizer-vs-kernel discrepancy: `Nat.card Y = 3`, while
`Nat.card (Equiv.Perm (Fin 3) ⧸ globalKernel) = 6 ≠ 3`. -/
theorem permFinThree_stabilizer_vs_kernel :
    Nat.card permFinThreeSkewProduct.hull = 3 ∧
      Nat.card (Equiv.Perm (Fin 3) ⧸ permFinThreeSkewProduct.isSkew.globalStabilizer) = 6 ∧
      Nat.card permFinThreeSkewProduct.hull ≠
        Nat.card (Equiv.Perm (Fin 3) ⧸ permFinThreeSkewProduct.isSkew.globalStabilizer) := by
  have hcardY := permFinThree_card_hull; have hker := permFinThree_globalKernel_eq_bot
  have hquot :
      Nat.card (Equiv.Perm (Fin 3) ⧸ permFinThreeSkewProduct.isSkew.globalStabilizer) = 6 := by
    rw [hker]
    have hbij : Function.Bijective (QuotientGroup.quotientBot.toEquiv :
        (Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup (Equiv.Perm (Fin 3)))) → Equiv.Perm (Fin 3)) :=
      QuotientGroup.quotientBot.bijective
    rw [Nat.card_eq_of_bijective _ hbij, Nat.card_perm, Nat.card_fin]; decide
  exact ⟨hcardY, hquot, by omega⟩
end PermFinThreeCounterexample
end Counterexamples
end Papers.arxiv_2306_17655
