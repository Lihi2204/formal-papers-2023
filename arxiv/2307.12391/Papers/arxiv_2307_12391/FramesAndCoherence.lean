module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henning Krause, "An analogue of Stone duality via support", arXiv:2307.12391 (July 23, 2023;
J. Pure Appl. Algebra, 2024, https://doi.org/10.1016/j.jpaa.2024.107621),
https://arxiv.org/abs/2307.12391v1. Original paper copyright (c) 2023 Henning Krause, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Order.Category.FrameLimit
public import Papers.arxiv_2307_12391.BoundedLatticesAndHochster

/-!
# Frames, Coherent Ideal Frames, and Stone Duality via Support

This module formalizes the connection between classical Stone duality for frames and open support
duality for bounded distributive lattices via ideal frames, following Section 5 of Henning Krause,
"An analogue of Stone duality via support" (`arXiv:2307.12391v1`).

1. **Stone adjunction and spatial frames**: Universe-polymorphic Stone adjunction bijection
   `stoneHomEquiv : C(X, Locale.PT F) ≃ FrameHom F (Opens X)` compatible on `Type u` with
   `Locale.adjunctionTopToLocalePT.homEquiv`, and spatial reflection `Locale.spatialOpenOrderIso`
   for spatial frames.
2. **Spatiality of ideal frames and principal embedding**: Spatiality instance
   `Order.Ideal.instIsSpatial` on the coherent frame `Order.Ideal L` of a bounded distributive
   lattice `L`, and the principal-ideal bounded lattice embedding
   `principalBoundedLatticeHom : BoundedLatticeHom L (Order.Ideal L)` for any bounded lattice `L`.
3. **Universal property of `Order.Ideal L`**: Natural bijection
   `idealFrameHomEquiv : FrameHom (Order.Ideal L) F ≃ BoundedLatticeHom L F` given by restriction
   along `principalBoundedLatticeHom L` with explicit join-extension inverse `I ↦ ⨆ a ∈ I, φ a`,
   together with the left-adjoint functor `idealFrameFunctor : BddDistLat ⥤ Frm` and adjunction
   `idealFrameAdjunction : idealFrameFunctor ⊣ forget₂ Frm BddDistLat`.
4. **Point space and open-set lattice of `HochsterDual L`**: Homeomorphism
   `ptIdealHomeomorphHochsterDual : Locale.PT (Order.Ideal L) ≃ₜ HochsterDual L` sending a point
   `p` to `{a : L | ¬ p (Order.Ideal.principal a)}`, union decomposition
   `openOfElementHom_ideal_eq_biUnion`, identification of `U(principal a)` with `HochsterDual.supp`,
   and the frame isomorphism `idealOrderIsoOpensHochsterDual : Order.Ideal L ≃o
   Opens (HochsterDual L)` sending `I ↦ ⋃ a ∈ I, HochsterDual.supp a` with inverse
   `U ↦ {a : L | HochsterDual.supp a ⊆ U}`.
5. **Alternative proof of open support duality and Sierpiński / dual-classifier rewritings**:
   Composite equivalence `stoneViaIdealOpenHomEquiv` agreeing with `bddLatOpenHomEquiv`, frame
   structure on `C(X, Prop)` and `stoneSierpinskiEquiv`, and dual-classifier rewritings via
   `idealOrderIsoSupBotHomPropDual : Order.Ideal L ≃o (SupBotHom L Propᵒᵈ)ᵒᵈ`.

## Main declarations

- `Papers.arxiv_2307_12391.stoneHomEquiv`,
  `Papers.arxiv_2307_12391.adjunctionTopToLocalePT_homEquiv_apply`,
  `Papers.arxiv_2307_12391.adjunctionTopToLocalePT_homEquiv_symm_apply`: universe-polymorphic
  Stone adjunction bijection `C(X, Locale.PT F) ≃ FrameHom F (Opens X)` and agreement with
  `Locale.adjunctionTopToLocalePT`.
- `Papers.arxiv_2307_12391.instIsSpatialOrderIdeal`,
  `Papers.arxiv_2307_12391.iSup_principal_eq`,
  `Papers.arxiv_2307_12391.principalBoundedLatticeHom`: spatiality of `Order.Ideal L` for
  bounded distributive `L`, join representation by principal ideals, and principal-ideal embedding.
- `Papers.arxiv_2307_12391.idealFrameHomEquiv`, `Papers.arxiv_2307_12391.idealMapFrameHom`,
  `Papers.arxiv_2307_12391.idealFrameFunctor`, `Papers.arxiv_2307_12391.idealFrameAdjunction`:
  `FrameHom (Order.Ideal L) F ≃ BoundedLatticeHom L F`, functoriality of `Order.Ideal`, and
  adjunction `idealFrameFunctor ⊣ forget₂ Frm BddDistLat`.
- `Papers.arxiv_2307_12391.openOfElementHom_ideal_eq_biUnion`,
  `Papers.arxiv_2307_12391.ptIdealHomeomorphHochsterDual`,
  `Papers.arxiv_2307_12391.ptIdealHomeomorphHochsterDual_symm_preimage_openPrincipal`,
  `Papers.arxiv_2307_12391.idealOrderIsoOpensHochsterDual`,
  `Papers.arxiv_2307_12391.coe_idealOrderIsoOpensHochsterDual_eq_preimage_spatialOpenOrderIso`:
  homeomorphism `Locale.PT (Order.Ideal L) ≃ₜ HochsterDual L` and order isomorphism
  `Order.Ideal L ≃o Opens (HochsterDual L)`.
- `Papers.arxiv_2307_12391.stoneViaIdealOpenHomEquiv`,
  `Papers.arxiv_2307_12391.stoneViaIdealOpenHomEquiv_eq_bddLatOpenHomEquiv`,
  `Papers.arxiv_2307_12391.instFrameContinuousProp`,
  `Papers.arxiv_2307_12391.stoneSierpinskiEquiv`,
  `Papers.arxiv_2307_12391.idealOrderIsoSupBotHomPropDual`,
  `Papers.arxiv_2307_12391.instCoframeSupBotHomPropDual`,
  `Papers.arxiv_2307_12391.supBotHomPropDualFrameHomEquiv`,
  `Papers.arxiv_2307_12391.supBotHomPropDualOrderIsoContinuousProp`,
  `Papers.arxiv_2307_12391.isEmpty_orderIso_ideal_supBotHomPropDual_withTop_nat`: Stone-duality
  recovery of `bddLatOpenHomEquiv`, Sierpiński frame rewriting, and dual-classifier rewritings.

## Source correspondence

From Henning Krause, "An analogue of Stone duality via support" (`arXiv:2307.12391v1`,
`main.tex`, Section 5, lines 560–645):
- Stone adjunction and spatial frames: `stoneHomEquiv`,
  `adjunctionTopToLocalePT_homEquiv_apply`, `adjunctionTopToLocalePT_homEquiv_symm_apply`,
  `stoneHomEquiv_id` (reusing `Order.IsSpatial` and `Locale.spatialOpenOrderIso`).
- Spatiality of $\mathrm{Id}(L)$ and principal-ideal embedding: `instIsSpatialOrderIdeal`
  (reusing `Order.Ideal.instFrame` and `Order.Ideal.instIsCoherentFrame`),
  `principalBoundedLatticeHom`.
- Universal property of $\mathrm{Id}(L)$: `idealFrameHomEquiv`,
  `idealFrameHomEquiv_naturality_left`, `idealFrameHomEquiv_naturality_right`, `idealFrameFunctor`,
  `idealFrameAdjunction`.
- Identification $\mathrm{Pt}(\mathrm{Id}(L)) \cong \mathrm{Spc}(L)^\vee$:
  `openOfElementHom_ideal_eq_biUnion`, `ptIdealHomeomorphHochsterDual`,
  `ptIdealHomeomorphHochsterDual_symm_preimage_openPrincipal`,
  `ptIdealHomeomorphHochsterDual_preimage_supp`,
  `ptIdealHomeomorphHochsterDual_image_openPrincipal`.
- Ideal-open isomorphism: `idealOrderIsoOpensHochsterDual`,
  `coe_idealOrderIsoOpensHochsterDual_apply`, `mem_idealOrderIsoOpensHochsterDual_symm_iff`,
  `coe_idealOrderIsoOpensHochsterDual_eq_preimage_spatialOpenOrderIso`.
- Remarks (1), (2), (3) (lines 631–645): `stoneViaIdealOpenHomEquiv`,
  `stoneViaIdealOpenHomEquiv_eq_bddLatOpenHomEquiv`, `instFrameContinuousProp`,
  `stoneSierpinskiEquiv`, `idealOrderIsoSupBotHomPropDual`, `instCoframeSupBotHomPropDual`,
  `supBotHomPropDualFrameHomEquiv`, `supBotHomPropDualOrderIsoContinuousProp`.

## Formalization Notes

- **Order orientation on $\mathrm{Hom}_{\mathrm{JSLat}}(L, \mathbf{2}^{\mathrm{op}})$ (Section 5,
  Remark (3), lines 639–644; cf. Section 2, Remark (1), lines 434–435)**: The source identifies the
  ideal lattice $\mathrm{Id}(L)$ (ordered by inclusion) with
  $\mathrm{Hom}_{\mathrm{JSLat}}(L, \mathbf{2}^{\mathrm{op}})$ via $\mathfrak{p} \mapsto
  \mathfrak{p}^{-1}(1)$, implicitly ordering maps $L \to \mathbf{2}^{\mathrm{op}}$ by the order of
  $\mathbf{2}$ ($0 < 1$, i.e. $\mathfrak{p}^{-1}(1) \subseteq \mathfrak{q}^{-1}(1)$). Under the
  standard pointwise partial order inherited from the codomain $\mathbf{2}^{\mathrm{op}}$
  (`SupBotHom L Propᵒᵈ` in Mathlib, where $\mathfrak{p} \le \mathfrak{q}$ means
  $\mathfrak{q}^{-1}(1) \subseteq \mathfrak{p}^{-1}(1)$), the bijection $\mathfrak{p} \mapsto
  \mathfrak{p}^{-1}(1)$ is order-reversing: `Order.Ideal L ≃o (SupBotHom L Propᵒᵈ)ᵒᵈ`
  (`idealOrderIsoSupBotHomPropDual`), whereas `IsEmpty (Order.Ideal (WithTop ℕ) ≃o
  SupBotHom (WithTop ℕ) Propᵒᵈ)` (`isEmpty_orderIso_ideal_supBotHomPropDual_withTop_nat`).
  Consequently, `SupBotHom L Propᵒᵈ` carries the dual `Order.Coframe` structure while
  `(SupBotHom L Propᵒᵈ)ᵒᵈ` carries the `Order.Frame` structure, and the two rewritten formulas of
  Remark (3) are formalized with `(SupBotHom L Propᵒᵈ)ᵒᵈ`:
  `FrameHom (SupBotHom L Propᵒᵈ)ᵒᵈ Prop ≃ BoundedLatticeHom L Prop` and
  `(SupBotHom L Propᵒᵈ)ᵒᵈ ≃o C(HochsterDual L, Prop)`.
-/

@[expose] public section

namespace Papers.arxiv_2307_12391

universe u v w

open CategoryTheory Opposite TopologicalSpace
open scoped Papers.arxiv_2307_12391

/-! ### Stone adjunction and spatial frames -/

section StoneDuality

/-- Universe-polymorphic Stone adjunction bijection `C(X, Locale.PT F) ≃ FrameHom F (Opens X)`
sending a continuous map `f` to `a ↦ ⟨f ⁻¹' Locale.openOfElementHom F a, ...⟩` and a frame morphism
`φ` to `x ↦ (a ↦ x ∈ φ a)`. -/
def stoneHomEquiv (X : Type v) [TopologicalSpace X] (F : Type u) [Order.Frame F] :
    C(X, Locale.PT F) ≃ FrameHom F (Opens X) where
  toFun f := (Opens.comap f).comp (Locale.spatialOpenHom F)
  invFun φ :=
    { toFun := fun x ↦ (Locale.localePointOfSpacePoint X x).comp φ
      continuous_toFun := continuous_def.mpr fun s hs ↦ by
        obtain ⟨a, rfl⟩ := (Locale.PT.isOpen_iff F s).mp hs; exact (φ a).isOpen }
  left_inv _ := ContinuousMap.ext fun _ ↦ FrameHom.ext fun _ ↦ rfl
  right_inv _ := FrameHom.ext fun _ ↦ Opens.ext rfl

/-- Unfolding equation for `stoneHomEquiv`. -/
lemma stoneHomEquiv_def (X : Type v) [TopologicalSpace X] (F : Type u) [Order.Frame F]
    (f : C(X, Locale.PT F)) :
    stoneHomEquiv X F f = (Opens.comap f).comp (Locale.spatialOpenHom F) := rfl
@[simp, grind =] lemma stoneHomEquiv_apply {X : Type v} [TopologicalSpace X]
    {F : Type u} [Order.Frame F] (f : C(X, Locale.PT F)) (a : F) :
    stoneHomEquiv X F f a = Opens.comap f (Locale.spatialOpenHom F a) := rfl
/-- Underlying-set formula for `stoneHomEquiv`: `(stoneHomEquiv X F f a : Set X) =
f ⁻¹' Locale.openOfElementHom F a`. -/
lemma coe_stoneHomEquiv_apply {X : Type v} [TopologicalSpace X] {F : Type u} [Order.Frame F]
    (f : C(X, Locale.PT F)) (a : F) :
    (stoneHomEquiv X F f a : Set X) = f ⁻¹' Locale.openOfElementHom F a := rfl
@[simp, grind =] lemma stoneHomEquiv_symm_apply {X : Type v} [TopologicalSpace X]
    {F : Type u} [Order.Frame F] (φ : FrameHom F (Opens X)) (x : X) (a : F) :
    (stoneHomEquiv X F).symm φ x a ↔ x ∈ φ a := Iff.rfl

/-- Applying `stoneHomEquiv` to the identity map on `Locale.PT F` recovers `Locale.spatialOpenHom F`
(which underlies `Locale.spatialOpenOrderIso F` when `F` is spatial). -/
@[simp] theorem stoneHomEquiv_id (F : Type u) [Order.Frame F] :
    stoneHomEquiv (Locale.PT F) F (ContinuousMap.id (Locale.PT F)) = Locale.spatialOpenHom F :=
  FrameHom.ext fun _ ↦ Opens.ext rfl

/-- Naturality of `stoneHomEquiv` in the topological space variable `X`. -/
theorem stoneHomEquiv_naturality_left {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] {F : Type u} [Order.Frame F]
    (g : C(X, Y)) (f : C(Y, Locale.PT F)) :
    stoneHomEquiv X F (f.comp g) = (Opens.comap g).comp (stoneHomEquiv Y F f) :=
  FrameHom.ext fun _ ↦ Opens.ext rfl

/-- Naturality of `stoneHomEquiv` in the frame variable `F`. -/
theorem stoneHomEquiv_naturality_right {X : Type v} [TopologicalSpace X]
    {F₁ : Type u} {F₂ : Type w} [Order.Frame F₁] [Order.Frame F₂]
    (ψ : FrameHom F₁ F₂) (f : C(X, Locale.PT F₂)) :
    stoneHomEquiv X F₁ ⟨fun x ↦ (f x).comp ψ, continuous_def.mpr fun s hs ↦ by
        obtain ⟨a, rfl⟩ := (Locale.PT.isOpen_iff F₁ s).mp hs
        exact f.continuous.isOpen_preimage _ ⟨ψ a, rfl⟩⟩ =
      (stoneHomEquiv X F₂ f).comp ψ :=
  FrameHom.ext fun _ ↦ Opens.ext rfl

/-- On `Type u`, the forward direction of `Locale.adjunctionTopToLocalePT.homEquiv` agrees with
`(stoneHomEquiv X F).symm`. -/
theorem adjunctionTopToLocalePT_homEquiv_apply (X : TopCat.{u}) (F : Type u) [Order.Frame F]
    (φ : topToLocale.obj X ⟶ Locale.of F) :
    (Locale.adjunctionTopToLocalePT.homEquiv X (Locale.of F) φ).hom =
      (stoneHomEquiv X F).symm φ.unop.hom :=
  ContinuousMap.ext fun _ ↦ FrameHom.ext fun _ ↦ rfl

/-- On `Type u`, the inverse direction of `Locale.adjunctionTopToLocalePT.homEquiv` agrees with
`stoneHomEquiv X F`. -/
theorem adjunctionTopToLocalePT_homEquiv_symm_apply (X : TopCat.{u}) (F : Type u) [Order.Frame F]
    (f : X ⟶ Locale.pt.obj (Locale.of F)) :
    ((Locale.adjunctionTopToLocalePT.homEquiv X (Locale.of F)).symm f).unop.hom =
      stoneHomEquiv X F f.hom :=
  FrameHom.ext fun _ ↦ Opens.ext rfl

end StoneDuality

/-! ### Spatiality of `Order.Ideal L` and principal-ideal embedding -/

/-- For every bounded distributive lattice `L`, its coherent ideal frame `Order.Ideal L` is
spatial. -/
scoped instance instIsSpatialOrderIdeal (L : Type u)
    [DistribLattice L] [BoundedOrder L] : Order.IsSpatial (Order.Ideal L) where
  exists_pt_of_not_le {I J} hIJ := by
    let e := Order.JIdeal.orderIsoIdealFiniteSup L
    obtain ⟨ξ, hξI, hξJ⟩ := (Order.JIdeal.isSpatial_of_isFiniteCover
      (Order.isFiniteCover_finiteSupTopology (D := L))).exists_pt_of_not_le
        (mt e.symm.le_iff_le.mp hIJ)
    exact ⟨ξ.comp (e.symm : FrameHom (Order.Ideal L) (Order.JIdeal (Order.finiteSupTopology L))),
      hξI, hξJ⟩

section PrincipalEmbedding

/-- Every ideal of a join-semilattice with bottom is the supremum in `Order.Ideal L` of the
principal ideals of its elements. -/
theorem iSup_principal_eq {L : Type u} [SemilatticeSup L] [OrderBot L] (I : Order.Ideal L) :
    (⨆ a ∈ I, Order.Ideal.principal a) = I :=
  le_antisymm (iSup₂_le fun _ ha ↦ Order.Ideal.principal_le_iff.mpr ha) fun _ ha ↦
    le_biSup Order.Ideal.principal ha Order.Ideal.mem_principal_self

/-- The embedding `L → Order.Ideal L` of any bounded lattice into its ideal lattice sending `a` to
`Order.Ideal.principal a`. -/
def principalBoundedLatticeHom (L : Type u) [Lattice L] [BoundedOrder L] :
    BoundedLatticeHom L (Order.Ideal L) where
  toFun := Order.Ideal.principal
  map_sup' a b := le_antisymm
    (Order.Ideal.principal_le_iff.mpr
      ⟨a, Order.Ideal.mem_principal_self, b, Order.Ideal.mem_principal_self, le_rfl⟩)
    (sup_le (Order.Ideal.principal_le_iff.mpr (Order.Ideal.mem_principal.mpr le_sup_left))
      (Order.Ideal.principal_le_iff.mpr (Order.Ideal.mem_principal.mpr le_sup_right)))
  map_inf' a b := by ext x; simp [le_inf_iff]
  map_top' := Order.Ideal.principal_top
  map_bot' := Order.Ideal.principal_bot

/-- Unfolding equation for `principalBoundedLatticeHom`. -/
lemma principalBoundedLatticeHom_def (L : Type u) [Lattice L] [BoundedOrder L] :
    ⇑(principalBoundedLatticeHom L) = Order.Ideal.principal := rfl
@[simp, grind =] lemma principalBoundedLatticeHom_apply {L : Type u} [Lattice L] [BoundedOrder L]
    (a : L) : principalBoundedLatticeHom L a = Order.Ideal.principal a := rfl

/-- `principalBoundedLatticeHom L` is injective (in fact order-reflecting). -/
theorem principalBoundedLatticeHom_injective (L : Type u) [Lattice L] [BoundedOrder L] :
    Function.Injective (principalBoundedLatticeHom L) := fun a b hab ↦ by
  change Order.Ideal.principal a = Order.Ideal.principal b at hab
  exact le_antisymm (Order.Ideal.mem_principal.mp (hab ▸ Order.Ideal.mem_principal_self))
    (Order.Ideal.mem_principal.mp (hab.symm ▸ Order.Ideal.mem_principal_self))

end PrincipalEmbedding

/-! ### Universal property of `Order.Ideal L` and the `BddDistLat ⊣ Frm` adjunction -/

section IdealFrameHomEquiv

/-- Natural bijection `FrameHom (Order.Ideal L) F ≃ BoundedLatticeHom L F` induced by restriction
along `principalBoundedLatticeHom L`, whose inverse sends `φ : BoundedLatticeHom L F` to
`I ↦ ⨆ a ∈ I, φ a`. -/
def idealFrameHomEquiv (L : Type u) [DistribLattice L] [BoundedOrder L]
    (F : Type v) [Order.Frame F] : FrameHom (Order.Ideal L) F ≃ BoundedLatticeHom L F where
  toFun ψ := (ψ : BoundedLatticeHom (Order.Ideal L) F).comp (principalBoundedLatticeHom L)
  invFun φ :=
    { toFun := fun I ↦ ⨆ a ∈ I, φ a
      map_inf' := fun I J ↦ by
        refine le_antisymm (iSup₂_le fun _ ha ↦ le_inf (le_biSup φ ha.1) (le_biSup φ ha.2)) ?_
        rw [iSup₂_inf_eq]; refine iSup₂_le fun a ha ↦ ?_
        rw [inf_iSup₂_eq]; refine iSup₂_le fun b hb ↦ ?_
        rw [← map_inf φ]; exact le_biSup φ ⟨I.lower inf_le_left ha, J.lower inf_le_right hb⟩
      map_top' := eq_top_iff.mpr (map_top φ ▸ le_biSup φ (Set.mem_univ (⊤ : L)))
      map_sSup' := fun 𝒮 ↦ by
        refine le_antisymm ?_ (sSup_le fun _ ⟨I, hI, hEq⟩ ↦
          hEq ▸ iSup₂_le fun _ ha ↦ le_biSup φ (le_sSup hI ha))
        let u : F := sSup ((fun I : Order.Ideal L ↦ ⨆ a ∈ I, φ a) '' 𝒮)
        let K : Order.Ideal L :=
          { carrier := {x : L | φ x ≤ u}
            lower' := fun _ _ hyx hx ↦ (OrderHomClass.mono φ hyx).trans hx
            nonempty' := ⟨⊥, by simp⟩
            directed' := fun x hx y hy ↦ ⟨x ⊔ y, show φ (x ⊔ y) ≤ u by
              rw [map_sup]; exact sup_le hx hy, le_sup_left, le_sup_right⟩ }
        have hle : sSup 𝒮 ≤ K := sSup_le fun I hI _ ha ↦ le_sSup_of_le ⟨I, hI, rfl⟩ (le_biSup φ ha)
        exact iSup₂_le fun _ ha ↦ hle ha }
  left_inv ψ := FrameHom.ext fun I ↦ by
    change (⨆ a ∈ I, ψ (Order.Ideal.principal a)) = ψ I; rw [← map_iSup₂, iSup_principal_eq]
  right_inv φ := BoundedLatticeHom.ext fun a ↦ le_antisymm
    (iSup₂_le fun _ hb ↦ OrderHomClass.mono φ (Order.Ideal.mem_principal.mp hb))
    (le_biSup φ Order.Ideal.mem_principal_self)

/-- Unfolding equation for `idealFrameHomEquiv`. -/
lemma idealFrameHomEquiv_def (L : Type u) [DistribLattice L] [BoundedOrder L]
    (F : Type v) [Order.Frame F] (ψ : FrameHom (Order.Ideal L) F) :
    idealFrameHomEquiv L F ψ =
      (ψ : BoundedLatticeHom (Order.Ideal L) F).comp (principalBoundedLatticeHom L) := rfl
@[simp, grind =] lemma idealFrameHomEquiv_apply {L : Type u} [DistribLattice L] [BoundedOrder L]
    {F : Type v} [Order.Frame F] (ψ : FrameHom (Order.Ideal L) F) (a : L) :
    idealFrameHomEquiv L F ψ a = ψ (Order.Ideal.principal a) := rfl
@[simp, grind =] lemma idealFrameHomEquiv_symm_apply {L : Type u} [DistribLattice L]
    [BoundedOrder L] {F : Type v} [Order.Frame F] (φ : BoundedLatticeHom L F) (I : Order.Ideal L) :
    (idealFrameHomEquiv L F).symm φ I = ⨆ a ∈ I, φ a := rfl
lemma idealFrameHomEquiv_symm_principal {L : Type u} [DistribLattice L] [BoundedOrder L]
    {F : Type v} [Order.Frame F] (φ : BoundedLatticeHom L F) (a : L) :
    (idealFrameHomEquiv L F).symm φ (Order.Ideal.principal a) = φ a :=
  DFunLike.congr_fun ((idealFrameHomEquiv L F).apply_symm_apply φ) a

/-- Covariant frame morphism `Order.Ideal L₁ → Order.Ideal L₂` induced by a bounded lattice
morphism `f : BoundedLatticeHom L₁ L₂` between bounded distributive lattices. -/
def idealMapFrameHom {L₁ : Type u} {L₂ : Type v}
    [DistribLattice L₁] [BoundedOrder L₁] [DistribLattice L₂] [BoundedOrder L₂]
    (f : BoundedLatticeHom L₁ L₂) : FrameHom (Order.Ideal L₁) (Order.Ideal L₂) :=
  (idealFrameHomEquiv L₁ (Order.Ideal L₂)).symm ((principalBoundedLatticeHom L₂).comp f)

/-- Unfolding equation for `idealMapFrameHom`. -/
lemma idealMapFrameHom_def {L₁ : Type u} {L₂ : Type v}
    [DistribLattice L₁] [BoundedOrder L₁] [DistribLattice L₂] [BoundedOrder L₂]
    (f : BoundedLatticeHom L₁ L₂) (I : Order.Ideal L₁) :
    idealMapFrameHom f I = ⨆ a ∈ I, Order.Ideal.principal (f a) := rfl
@[simp, grind =] lemma idealMapFrameHom_principal {L₁ : Type u} {L₂ : Type v}
    [DistribLattice L₁] [BoundedOrder L₁] [DistribLattice L₂] [BoundedOrder L₂]
    (f : BoundedLatticeHom L₁ L₂) (a : L₁) :
    idealMapFrameHom f (Order.Ideal.principal a) = Order.Ideal.principal (f a) :=
  idealFrameHomEquiv_symm_principal ((principalBoundedLatticeHom L₂).comp f) a
@[simp] lemma idealMapFrameHom_id (L : Type u) [DistribLattice L] [BoundedOrder L] :
    idealMapFrameHom (BoundedLatticeHom.id L) = FrameHom.id (Order.Ideal L) :=
  (idealFrameHomEquiv L (Order.Ideal L)).injective (BoundedLatticeHom.ext fun a ↦ by simp)
@[simp] lemma idealMapFrameHom_comp {L₁ : Type u} {L₂ : Type v} {L₃ : Type w}
    [DistribLattice L₁] [BoundedOrder L₁] [DistribLattice L₂] [BoundedOrder L₂]
    [DistribLattice L₃] [BoundedOrder L₃]
    (g : BoundedLatticeHom L₂ L₃) (f : BoundedLatticeHom L₁ L₂) :
    idealMapFrameHom (g.comp f) = (idealMapFrameHom g).comp (idealMapFrameHom f) :=
  (idealFrameHomEquiv L₁ (Order.Ideal L₃)).injective (BoundedLatticeHom.ext fun a ↦ by simp)

/-- Naturality of `idealFrameHomEquiv` in the bounded distributive lattice variable `L`. -/
theorem idealFrameHomEquiv_naturality_left {L₁ : Type u} {L₂ : Type v} {F : Type w}
    [DistribLattice L₁] [BoundedOrder L₁] [DistribLattice L₂] [BoundedOrder L₂] [Order.Frame F]
    (f : BoundedLatticeHom L₁ L₂) (ψ : FrameHom (Order.Ideal L₂) F) :
    idealFrameHomEquiv L₁ F (ψ.comp (idealMapFrameHom f)) = (idealFrameHomEquiv L₂ F ψ).comp f :=
  BoundedLatticeHom.ext fun a ↦ by simp

/-- Naturality of `idealFrameHomEquiv` in the frame variable `F`. -/
theorem idealFrameHomEquiv_naturality_right {L : Type u} {F₁ : Type v} {F₂ : Type w}
    [DistribLattice L] [BoundedOrder L] [Order.Frame F₁] [Order.Frame F₂]
    (g : FrameHom F₁ F₂) (ψ : FrameHom (Order.Ideal L) F₁) :
    idealFrameHomEquiv L F₂ (g.comp ψ) =
      (g : BoundedLatticeHom F₁ F₂).comp (idealFrameHomEquiv L F₁ ψ) :=
  BoundedLatticeHom.ext fun _ ↦ rfl

/-- The free-frame functor `BddDistLat ⥤ Frm` sending a bounded distributive lattice `L` to its
coherent ideal frame `Order.Ideal L`. -/
def idealFrameFunctor : BddDistLat.{u} ⥤ Frm.{u} where
  obj L := Frm.of (Order.Ideal L)
  map f := Frm.ofHom (idealMapFrameHom f.hom)
  map_id L := Frm.hom_ext (idealMapFrameHom_id L)
  map_comp f g := Frm.hom_ext (idealMapFrameHom_comp g.hom f.hom)

/-- The ideal-frame functor `idealFrameFunctor : BddDistLat ⥤ Frm` is left adjoint to the
forgetful functor `forget₂ Frm BddDistLat`. -/
def idealFrameAdjunction : idealFrameFunctor.{u} ⊣ forget₂ Frm.{u} BddDistLat.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv L F :=
        { toFun ψ := BddDistLat.ofHom (idealFrameHomEquiv L F ψ.hom)
          invFun φ := Frm.ofHom ((idealFrameHomEquiv L F).symm φ.hom)
          left_inv ψ := Frm.hom_ext ((idealFrameHomEquiv L F).symm_apply_apply ψ.hom)
          right_inv φ := BddDistLat.hom_ext ((idealFrameHomEquiv L F).apply_symm_apply φ.hom) }
      homEquiv_naturality_left_symm {L' L F} f g :=
        Frm.hom_ext <| (idealFrameHomEquiv L' F).injective <| by
          change idealFrameHomEquiv L' F ((idealFrameHomEquiv L' F).symm (g.hom.comp f.hom)) =
            idealFrameHomEquiv L' F
              (((idealFrameHomEquiv L F).symm g.hom).comp (idealMapFrameHom f.hom))
          rw [(idealFrameHomEquiv L' F).apply_symm_apply, idealFrameHomEquiv_naturality_left,
            (idealFrameHomEquiv L F).apply_symm_apply]
      homEquiv_naturality_right {L F F'} f g :=
        BddDistLat.hom_ext (idealFrameHomEquiv_naturality_right g.hom f.hom) }

end IdealFrameHomEquiv

/-! ### Point space identification `Locale.PT (Order.Ideal L) ≃ₜ HochsterDual L` and `Opens` -/

section HochsterIdentification

variable {L : Type u} [DistribLattice L] [BoundedOrder L]

/-- Every basic open `Locale.openOfElementHom (Order.Ideal L) I` in `Locale.PT (Order.Ideal L)`
is the union of the principal basic opens `U(principal a)` over `a ∈ I`. -/
theorem openOfElementHom_ideal_eq_biUnion (I : Order.Ideal L) :
    Locale.openOfElementHom (Order.Ideal L) I =
      ⋃ a ∈ I, Locale.openOfElementHom (Order.Ideal L) (Order.Ideal.principal a) := by
  conv_lhs => rw [← iSup_principal_eq I]
  rw [map_iSup₂]; simp only [Set.iSup_eq_iUnion]

variable (L) in
/-- Canonical homeomorphism `Locale.PT (Order.Ideal L) ≃ₜ HochsterDual L` sending a frame point
`p : Locale.PT (Order.Ideal L)` to the prime ideal `{a : L | ¬ p (Order.Ideal.principal a)}`. -/
def ptIdealHomeomorphHochsterDual : Locale.PT (Order.Ideal L) ≃ₜ HochsterDual L where
  toEquiv := (idealFrameHomEquiv L Prop).trans (HochsterDual.equivBoundedLatticeHomProp L).symm
  continuous_toFun := continuous_generateFrom_iff.mpr <| by
    rintro _ ⟨a, rfl⟩; refine ⟨Order.Ideal.principal a, Set.ext fun p ↦ ?_⟩
    change p (Order.Ideal.principal a) ↔ a ∉ (((HochsterDual.equivBoundedLatticeHomProp L).symm
      (idealFrameHomEquiv L Prop p)).toPrime.toIdeal)
    rw [HochsterDual.mem_equivBoundedLatticeHomProp_symm_iff, idealFrameHomEquiv_apply, not_not]
  continuous_invFun := continuous_def.mpr fun s hs ↦ by
    obtain ⟨I, rfl⟩ := (Locale.PT.isOpen_iff (Order.Ideal L) s).mp hs
    have hpre : ((idealFrameHomEquiv L Prop).symm ∘ HochsterDual.equivBoundedLatticeHomProp L) ⁻¹'
        Locale.openOfElementHom (Order.Ideal L) I = ⋃ a ∈ I, HochsterDual.supp a := by
      rw [openOfElementHom_ideal_eq_biUnion, Set.preimage_iUnion₂]
      refine Set.iUnion₂_congr fun a _ ↦ Set.ext fun P ↦ ?_
      change (idealFrameHomEquiv L Prop).symm (HochsterDual.equivBoundedLatticeHomProp L P)
          (Order.Ideal.principal a) ↔ P ∈ HochsterDual.supp a
      rw [idealFrameHomEquiv_symm_principal]; rfl
    change IsOpen (((idealFrameHomEquiv L Prop).symm ∘
      HochsterDual.equivBoundedLatticeHomProp L) ⁻¹' Locale.openOfElementHom (Order.Ideal L) I)
    rw [hpre]; exact isOpen_biUnion fun a _ ↦ HochsterDual.isOpen_supp a

@[simp, grind =] lemma mem_ptIdealHomeomorphHochsterDual_iff
    (p : Locale.PT (Order.Ideal L)) (a : L) :
    a ∈ (ptIdealHomeomorphHochsterDual L p).toPrime.toIdeal ↔ ¬ p (Order.Ideal.principal a) := by
  change a ∈ (((HochsterDual.equivBoundedLatticeHomProp L).symm
    (idealFrameHomEquiv L Prop p)).toPrime.toIdeal) ↔ ¬ p (Order.Ideal.principal a)
  rw [HochsterDual.mem_equivBoundedLatticeHomProp_symm_iff, idealFrameHomEquiv_apply]

/-- Carrier-set formula for `ptIdealHomeomorphHochsterDual`: the underlying prime ideal of `L` is
`{a : L | ¬ p (Order.Ideal.principal a)}`. -/
theorem coe_ptIdealHomeomorphHochsterDual_toIdeal (p : Locale.PT (Order.Ideal L)) :
    ((ptIdealHomeomorphHochsterDual L p).toPrime.toIdeal : Set L) =
      {a : L | ¬ p (Order.Ideal.principal a)} :=
  Set.ext (mem_ptIdealHomeomorphHochsterDual_iff p)

@[simp, grind =] lemma ptIdealHomeomorphHochsterDual_symm_apply_iff
    (P : HochsterDual L) (I : Order.Ideal L) :
    (ptIdealHomeomorphHochsterDual L).symm P I ↔ ∃ a ∈ I, a ∉ P.toPrime.toIdeal := by
  change (⨆ a ∈ I, (a ∉ P.toPrime.toIdeal)) ↔ ∃ a ∈ I, a ∉ P.toPrime.toIdeal
  simp only [iSup_Prop_eq, exists_prop]

/-- Under `(ptIdealHomeomorphHochsterDual L).symm`, the principal open
`Locale.openOfElementHom (Order.Ideal L) (Order.Ideal.principal a)` pulls back to
`HochsterDual.supp a`. -/
@[grind =] theorem ptIdealHomeomorphHochsterDual_symm_preimage_openPrincipal (a : L) :
    (ptIdealHomeomorphHochsterDual L).symm ⁻¹'
      Locale.openOfElementHom (Order.Ideal L) (Order.Ideal.principal a) = HochsterDual.supp a := by
  ext P
  change (idealFrameHomEquiv L Prop).symm (HochsterDual.equivBoundedLatticeHomProp L P)
      (Order.Ideal.principal a) ↔ P ∈ HochsterDual.supp a
  rw [idealFrameHomEquiv_symm_principal]; rfl

/-- Under `ptIdealHomeomorphHochsterDual L`, `HochsterDual.supp a` pulls back to
`Locale.openOfElementHom (Order.Ideal L) (Order.Ideal.principal a)`. -/
@[simp, grind =] theorem ptIdealHomeomorphHochsterDual_preimage_supp (a : L) :
    ptIdealHomeomorphHochsterDual L ⁻¹' HochsterDual.supp a =
      Locale.openOfElementHom (Order.Ideal L) (Order.Ideal.principal a) := by
  ext p
  change a ∉ (ptIdealHomeomorphHochsterDual L p).toPrime.toIdeal ↔ p (Order.Ideal.principal a)
  rw [mem_ptIdealHomeomorphHochsterDual_iff, not_not]

/-- `ptIdealHomeomorphHochsterDual L` maps `Locale.openOfElementHom (Order.Ideal L) (principal a)`
bijectively onto `HochsterDual.supp a`. -/
theorem ptIdealHomeomorphHochsterDual_image_openPrincipal (a : L) :
    ptIdealHomeomorphHochsterDual L ''
      Locale.openOfElementHom (Order.Ideal L) (Order.Ideal.principal a) = HochsterDual.supp a := by
  ext P
  refine ⟨fun ⟨p, hp, hpP⟩ ↦ hpP ▸ ?_, fun hP ↦ ⟨(ptIdealHomeomorphHochsterDual L).symm P, ?_,
      (ptIdealHomeomorphHochsterDual L).apply_symm_apply P⟩⟩
  · rwa [← ptIdealHomeomorphHochsterDual_preimage_supp] at hp
  · rwa [← Set.mem_preimage, ptIdealHomeomorphHochsterDual_symm_preimage_openPrincipal]

variable (L) in
/-- Order isomorphism `Order.Ideal L ≃o Opens (HochsterDual L)` sending an ideal `I` to
`⋃ a ∈ I, HochsterDual.supp a` with inverse `U ↦ {a : L | HochsterDual.supp a ⊆ U}`, deduced from
spatiality of `Order.Ideal L` and `ptIdealHomeomorphHochsterDual L`. -/
def idealOrderIsoOpensHochsterDual : Order.Ideal L ≃o Opens (HochsterDual L) :=
  let toOpen : Order.Ideal L → Opens (HochsterDual L) := fun I ↦
    ⟨⋃ a ∈ I, HochsterDual.supp a, isOpen_biUnion fun a _ ↦ HochsterDual.isOpen_supp a⟩
  have hmem : ∀ (I : Order.Ideal L) (P : HochsterDual L),
      P ∈ toOpen I ↔ (ptIdealHomeomorphHochsterDual L).symm P I := fun I P ↦ by
    change (P ∈ ⋃ a ∈ I, HochsterDual.supp a) ↔ _
    rw [ptIdealHomeomorphHochsterDual_symm_apply_iff]
    simp only [Set.mem_iUnion, HochsterDual.mem_supp, exists_prop]
  have hrel : ∀ {I J : Order.Ideal L}, toOpen I ≤ toOpen J ↔ I ≤ J := fun {I J} ↦
    ⟨fun h ↦ Order.IsSpatial.le_of_forall_pt fun p hpI ↦ by
        let P := ptIdealHomeomorphHochsterDual L p
        have hP : (ptIdealHomeomorphHochsterDual L).symm P = p :=
          (ptIdealHomeomorphHochsterDual L).symm_apply_apply p
        exact hP ▸ (hmem J P).mp (h ((hmem I P).mpr (hP.symm ▸ hpI))),
      fun hIJ _ hPI ↦
        let ⟨a, haI, haP⟩ := Set.mem_iUnion₂.mp hPI; Set.mem_iUnion₂.mpr ⟨a, hIJ haI, haP⟩⟩
  { toFun := toOpen
    invFun := fun U ↦
      { carrier := {a : L | HochsterDual.supp a ⊆ U}
        lower' := fun _ _ hab hb P hPa ↦ hb fun hbP ↦ hPa (P.toPrime.toIdeal.lower hab hbP)
        nonempty' := ⟨⊥, by simp⟩
        directed' := fun a ha b hb ↦ ⟨a ⊔ b, show HochsterDual.supp (a ⊔ b) ⊆ U by
          rw [HochsterDual.supp_sup]; exact Set.union_subset ha hb, le_sup_left, le_sup_right⟩ }
    left_inv := fun I ↦ Order.Ideal.ext <| Set.ext fun a ↦ by
      have hsupp : (toOpen (Order.Ideal.principal a) : Set (HochsterDual L)) =
          HochsterDual.supp a := by
        ext P
        change (P ∈ ⋃ b ∈ Order.Ideal.principal a, HochsterDual.supp b) ↔ P ∈ HochsterDual.supp a
        simp only [Set.mem_iUnion, Order.Ideal.mem_principal, HochsterDual.mem_supp, exists_prop]
        exact ⟨fun ⟨_, hba, hbP⟩ haP ↦ hbP (P.toPrime.toIdeal.lower hba haP),
          fun haP ↦ ⟨a, le_rfl, haP⟩⟩
      change HochsterDual.supp a ⊆ (toOpen I : Set (HochsterDual L)) ↔ a ∈ I
      rw [← hsupp, SetLike.coe_subset_coe, hrel, Order.Ideal.principal_le_iff]
    right_inv := fun U ↦ Opens.ext <| Set.Subset.antisymm (Set.iUnion₂_subset fun _ ha ↦ ha)
      fun P hPU ↦ by
        obtain ⟨_, ⟨a, rfl⟩, haP, haU⟩ :=
          HochsterDual.isTopologicalBasis_range_supp.isOpen_iff.mp U.isOpen P hPU
        exact Set.mem_iUnion₂.mpr ⟨a, haU, haP⟩
    map_rel_iff' := hrel }

@[simp, grind =] theorem coe_idealOrderIsoOpensHochsterDual_apply (I : Order.Ideal L) :
    (idealOrderIsoOpensHochsterDual L I : Set (HochsterDual L)) = ⋃ a ∈ I, HochsterDual.supp a :=
  rfl
@[simp, grind =] theorem mem_idealOrderIsoOpensHochsterDual_symm_iff
    (U : Opens (HochsterDual L)) (a : L) :
    a ∈ (idealOrderIsoOpensHochsterDual L).symm U ↔ HochsterDual.supp a ⊆ U := Iff.rfl
@[simp] theorem idealOrderIsoOpensHochsterDual_principal (a : L) :
    idealOrderIsoOpensHochsterDual L (Order.Ideal.principal a) = HochsterDual.suppOpensHom L a := by
  ext P
  simp only [SetLike.mem_coe, coe_idealOrderIsoOpensHochsterDual_apply, Set.mem_iUnion,
    Order.Ideal.mem_principal, HochsterDual.mem_supp, HochsterDual.mem_suppOpensHom, exists_prop]
  exact ⟨fun ⟨_, hba, hbP⟩ haP ↦ hbP (P.toPrime.toIdeal.lower hba haP), fun haP ↦ ⟨a, le_rfl, haP⟩⟩

/-- `idealOrderIsoOpensHochsterDual L` agrees with the spatial frame isomorphism
`Locale.spatialOpenOrderIso (Order.Ideal L)` transported along `ptIdealHomeomorphHochsterDual L`. -/
theorem coe_idealOrderIsoOpensHochsterDual_eq_preimage_spatialOpenOrderIso (I : Order.Ideal L) :
    (idealOrderIsoOpensHochsterDual L I : Set (HochsterDual L)) =
      (ptIdealHomeomorphHochsterDual L).symm ⁻¹'
        (Locale.spatialOpenOrderIso (Order.Ideal L) I : Set (Locale.PT (Order.Ideal L))) := by
  ext P; rw [coe_idealOrderIsoOpensHochsterDual_apply]
  change (P ∈ ⋃ a ∈ I, HochsterDual.supp a) ↔ (ptIdealHomeomorphHochsterDual L).symm P I
  rw [ptIdealHomeomorphHochsterDual_symm_apply_iff]
  simp only [Set.mem_iUnion, HochsterDual.mem_supp, exists_prop]

end HochsterIdentification

/-! ### Remarks (1), (2), and (3): Stone recovery, Sierpiński frame, and dual classifiers -/

section Remarks

/-- Remark (1): equivalence `C(X, HochsterDual L) ≃ BoundedLatticeHom L (Opens X)` for a bounded
distributive lattice `L`, constructed via Stone duality by composing
`ptIdealHomeomorphHochsterDual`, `stoneHomEquiv`, and `idealFrameHomEquiv`. -/
def stoneViaIdealOpenHomEquiv (X : Type v) [TopologicalSpace X]
    (L : Type u) [DistribLattice L] [BoundedOrder L] :
    C(X, HochsterDual L) ≃ BoundedLatticeHom L (Opens X) :=
  let ePt : C(X, HochsterDual L) ≃ C(X, Locale.PT (Order.Ideal L)) :=
    { toFun := fun f ↦ ⟨(ptIdealHomeomorphHochsterDual L).symm ∘ f,
        (ptIdealHomeomorphHochsterDual L).continuous_symm.comp f.continuous⟩
      invFun := fun g ↦ ⟨ptIdealHomeomorphHochsterDual L ∘ g,
        (ptIdealHomeomorphHochsterDual L).continuous.comp g.continuous⟩
      left_inv := fun f ↦
        ContinuousMap.ext fun x ↦ (ptIdealHomeomorphHochsterDual L).apply_symm_apply (f x)
      right_inv := fun g ↦
        ContinuousMap.ext fun x ↦ (ptIdealHomeomorphHochsterDual L).symm_apply_apply (g x) }
  (ePt.trans (stoneHomEquiv X (Order.Ideal L))).trans (idealFrameHomEquiv L (Opens X))

/-- The Stone-duality equivalence `stoneViaIdealOpenHomEquiv X L` coincides with the open-support
equivalence `bddLatOpenHomEquiv X L`. -/
theorem stoneViaIdealOpenHomEquiv_eq_bddLatOpenHomEquiv (X : Type v) [TopologicalSpace X]
    (L : Type u) [DistribLattice L] [BoundedOrder L] :
    stoneViaIdealOpenHomEquiv X L = bddLatOpenHomEquiv X L := by
  ext f a x; rw [bddLatOpenHomEquiv_apply]
  change ((ptIdealHomeomorphHochsterDual L).symm (f x)) (Order.Ideal.principal a) ↔
    a ∉ (f x).toPrime.toIdeal
  rw [ptIdealHomeomorphHochsterDual_symm_apply_iff]; simp only [Order.Ideal.mem_principal]
  exact ⟨fun ⟨_, hba, hb⟩ ha ↦ hb ((f x).toPrime.toIdeal.lower hba ha), fun ha ↦ ⟨a, le_rfl, ha⟩⟩

/-- Arbitrary joins on `C(X, Prop)` transported along `opensOrderIsoContinuousProp X`. -/
scoped instance instSupSetContinuousProp
    {X : Type v} [TopologicalSpace X] : SupSet C(X, Prop) where
  sSup S := opensOrderIsoContinuousProp X (⨆ f ∈ S, (opensOrderIsoContinuousProp X).symm f)
/-- Arbitrary meets on `C(X, Prop)` transported along `opensOrderIsoContinuousProp X`. -/
scoped instance instInfSetContinuousProp
    {X : Type v} [TopologicalSpace X] : InfSet C(X, Prop) where
  sInf S := opensOrderIsoContinuousProp X (⨅ f ∈ S, (opensOrderIsoContinuousProp X).symm f)
/-- Heyting pseudocomplement on `C(X, Prop)` transported along `opensOrderIsoContinuousProp X`. -/
scoped instance instComplContinuousProp
    {X : Type v} [TopologicalSpace X] : Compl C(X, Prop) where
  compl f := opensOrderIsoContinuousProp X ((opensOrderIsoContinuousProp X).symm f)ᶜ
/-- Heyting implication on `C(X, Prop)` transported along `opensOrderIsoContinuousProp X`. -/
scoped instance instHImpContinuousProp
    {X : Type v} [TopologicalSpace X] : HImp C(X, Prop) where
  himp f g := opensOrderIsoContinuousProp X
    ((opensOrderIsoContinuousProp X).symm f ⇨ (opensOrderIsoContinuousProp X).symm g)

/-- Frame structure on `C(X, Prop)` transported from `Opens X` along
`opensOrderIsoContinuousProp X`, definitionally extending the existing `PartialOrder`, `Lattice`,
and `BoundedOrder` instances on `C(X, Prop)`. -/
scoped instance instFrameContinuousProp
    {X : Type v} [TopologicalSpace X] : Order.Frame C(X, Prop) :=
  let e := (opensOrderIsoContinuousProp X).symm
  e.injective.frame e (fun {_ _} ↦ e.le_iff_le) (fun {_ _} ↦ e.lt_iff_lt) e.map_sup e.map_inf
    (fun _ ↦ e.apply_symm_apply _) (fun _ ↦ e.apply_symm_apply _)
    e.map_top e.map_bot (fun _ ↦ e.apply_symm_apply _) (fun _ _ ↦ e.apply_symm_apply _)

@[scoped simp] lemma continuousProp_sSup_apply {X : Type v} [TopologicalSpace X]
    (S : Set C(X, Prop)) (x : X) : sSup S x ↔ ∃ f ∈ S, f x := by
  change x ∈ (⨆ f ∈ S, (opensOrderIsoContinuousProp X).symm f : Opens X) ↔ ∃ f ∈ S, f x
  simp only [Opens.iSup_mk, Opens.carrier_eq_coe, Opens.mem_mk, Set.mem_iUnion, exists_prop,
    SetLike.mem_coe, opensOrderIsoContinuousProp_symm_apply]

/-- Remark (2): Sierpiński-space rewriting of Stone duality:
`C(X, Locale.PT F) ≃ FrameHom F C(X, Prop)`. -/
def stoneSierpinskiEquiv (X : Type v) [TopologicalSpace X] (F : Type u) [Order.Frame F] :
    C(X, Locale.PT F) ≃ FrameHom F C(X, Prop) :=
  let eHom : FrameHom F (Opens X) ≃ FrameHom F C(X, Prop) :=
    { toFun := fun φ ↦ (opensOrderIsoContinuousProp X : FrameHom (Opens X) C(X, Prop)).comp φ
      invFun := fun ψ ↦
        ((opensOrderIsoContinuousProp X).symm : FrameHom C(X, Prop) (Opens X)).comp ψ
      left_inv := fun φ ↦
        FrameHom.ext fun a ↦ (opensOrderIsoContinuousProp X).symm_apply_apply (φ a)
      right_inv := fun ψ ↦
        FrameHom.ext fun a ↦ (opensOrderIsoContinuousProp X).apply_symm_apply (ψ a) }
  (stoneHomEquiv X F).trans eHom

@[simp, grind =] lemma stoneSierpinskiEquiv_apply {X : Type v} [TopologicalSpace X]
    {F : Type u} [Order.Frame F] (f : C(X, Locale.PT F)) (a : F) (x : X) :
    stoneSierpinskiEquiv X F f a x ↔ f x a := Iff.rfl
@[simp, grind =] lemma stoneSierpinskiEquiv_symm_apply {X : Type v} [TopologicalSpace X]
    {F : Type u} [Order.Frame F] (ψ : FrameHom F C(X, Prop)) (x : X) (a : F) :
    (stoneSierpinskiEquiv X F).symm ψ x a ↔ ψ a x :=
  opensOrderIsoContinuousProp_symm_apply (ψ a) x

/-- Order isomorphism `Order.Ideal L ≃o (SupBotHom L Propᵒᵈ)ᵒᵈ` upgrading
`idealEquivSupBotHomPropDual` (`I ↦ OrderDual.toDual (a ↦ OrderDual.toDual (a ∈ I))`). -/
def idealOrderIsoSupBotHomPropDual (L : Type u) [SemilatticeSup L] [OrderBot L] :
    Order.Ideal L ≃o (SupBotHom L Propᵒᵈ)ᵒᵈ where
  toEquiv := idealEquivSupBotHomPropDual.trans OrderDual.toDual
  map_rel_iff' {I J} := by
    change idealEquivSupBotHomPropDual J ≤ idealEquivSupBotHomPropDual I ↔ I ≤ J
    exact ⟨fun h a haI ↦ h a haI, fun h _ haI ↦ h haI⟩

@[simp, grind =] lemma idealOrderIsoSupBotHomPropDual_apply {L : Type u}
    [SemilatticeSup L] [OrderBot L] (I : Order.Ideal L) (a : L) :
    OrderDual.ofDual (OrderDual.ofDual (idealOrderIsoSupBotHomPropDual L I) a) ↔ a ∈ I := Iff.rfl
@[simp, grind =] lemma mem_idealOrderIsoSupBotHomPropDual_symm_iff {L : Type u}
    [SemilatticeSup L] [OrderBot L] (φ : (SupBotHom L Propᵒᵈ)ᵒᵈ) (a : L) :
    a ∈ (idealOrderIsoSupBotHomPropDual L).symm φ ↔
      OrderDual.ofDual (OrderDual.ofDual φ a) := Iff.rfl

/-- Dual order isomorphism `SupBotHom L Propᵒᵈ ≃o (Order.Ideal L)ᵒᵈ` under the pointwise partial
order on `SupBotHom L Propᵒᵈ`. -/
def supBotHomPropDualOrderIsoIdealDual (L : Type u) [SemilatticeSup L] [OrderBot L] :
    SupBotHom L Propᵒᵈ ≃o (Order.Ideal L)ᵒᵈ :=
  (idealOrderIsoSupBotHomPropDual L).dual.symm

/-- Binary meet on `SupBotHom L Propᵒᵈ` transported from `(Order.Ideal L)ᵒᵈ`. -/
scoped instance instMinSupBotHomPropDual
    {L : Type u} [SemilatticeSup L] [OrderBot L] : Min (SupBotHom L Propᵒᵈ) where
  min φ ψ := (supBotHomPropDualOrderIsoIdealDual L).symm
    (supBotHomPropDualOrderIsoIdealDual L φ ⊓ supBotHomPropDualOrderIsoIdealDual L ψ)
/-- Top element on `SupBotHom L Propᵒᵈ` transported from `(Order.Ideal L)ᵒᵈ`. -/
scoped instance instTopSupBotHomPropDual
    {L : Type u} [SemilatticeSup L] [OrderBot L] : Top (SupBotHom L Propᵒᵈ) where
  top := (supBotHomPropDualOrderIsoIdealDual L).symm ⊤
/-- Arbitrary joins on `SupBotHom L Propᵒᵈ` transported from `(Order.Ideal L)ᵒᵈ`. -/
scoped instance instSupSetSupBotHomPropDual
    {L : Type u} [SemilatticeSup L] [OrderBot L] : SupSet (SupBotHom L Propᵒᵈ) where
  sSup S := (supBotHomPropDualOrderIsoIdealDual L).symm
    (⨆ φ ∈ S, supBotHomPropDualOrderIsoIdealDual L φ)
/-- Arbitrary meets on `SupBotHom L Propᵒᵈ` transported from `(Order.Ideal L)ᵒᵈ`. -/
scoped instance instInfSetSupBotHomPropDual
    {L : Type u} [SemilatticeSup L] [OrderBot L] : InfSet (SupBotHom L Propᵒᵈ) where
  sInf S := (supBotHomPropDualOrderIsoIdealDual L).symm
    (⨅ φ ∈ S, supBotHomPropDualOrderIsoIdealDual L φ)
/-- Co-Heyting negation on `SupBotHom L Propᵒᵈ` transported from `(Order.Ideal L)ᵒᵈ`. -/
scoped instance instHNotSupBotHomPropDual
    {L : Type u} [DistribLattice L] [BoundedOrder L] : HNot (SupBotHom L Propᵒᵈ) where
  hnot φ := (supBotHomPropDualOrderIsoIdealDual L).symm (￢supBotHomPropDualOrderIsoIdealDual L φ)
/-- Co-Heyting subtraction on `SupBotHom L Propᵒᵈ` transported from `(Order.Ideal L)ᵒᵈ`. -/
scoped instance instSDiffSupBotHomPropDual
    {L : Type u} [DistribLattice L] [BoundedOrder L] : SDiff (SupBotHom L Propᵒᵈ) where
  sdiff φ ψ := (supBotHomPropDualOrderIsoIdealDual L).symm
    (supBotHomPropDualOrderIsoIdealDual L φ \ supBotHomPropDualOrderIsoIdealDual L ψ)

/-- Coframe structure on `SupBotHom L Propᵒᵈ` for a bounded distributive lattice `L` (extending the
canonical `PartialOrder`, `SemilatticeSup`, and `OrderBot` instances), from which
`OrderDual.instFrame` automatically equips `(SupBotHom L Propᵒᵈ)ᵒᵈ` with its `Order.Frame`
structure isomorphic to `Order.Ideal L`. -/
scoped instance instCoframeSupBotHomPropDual
    {L : Type u} [DistribLattice L] [BoundedOrder L] : Order.Coframe (SupBotHom L Propᵒᵈ) :=
  let e := supBotHomPropDualOrderIsoIdealDual L
  e.injective.coframe e (fun {_ _} ↦ e.le_iff_le) (fun {_ _} ↦ e.lt_iff_lt) e.map_sup
    (fun _ _ ↦ e.apply_symm_apply _) (fun _ ↦ e.apply_symm_apply _)
    (fun _ ↦ e.apply_symm_apply _) (e.apply_symm_apply _) e.map_bot
    (fun _ ↦ e.apply_symm_apply _) (fun _ _ ↦ e.apply_symm_apply _)

/-- Remark (3), first rewritten isomorphism:
`FrameHom (SupBotHom L Propᵒᵈ)ᵒᵈ Prop ≃ BoundedLatticeHom L Prop`. -/
def supBotHomPropDualFrameHomEquiv (L : Type u) [DistribLattice L] [BoundedOrder L] :
    FrameHom (SupBotHom L Propᵒᵈ)ᵒᵈ Prop ≃ BoundedLatticeHom L Prop :=
  let eIso : FrameHom (SupBotHom L Propᵒᵈ)ᵒᵈ Prop ≃ FrameHom (Order.Ideal L) Prop :=
    { toFun := fun p ↦
        p.comp (idealOrderIsoSupBotHomPropDual L : FrameHom (Order.Ideal L) (SupBotHom L Propᵒᵈ)ᵒᵈ)
      invFun := fun q ↦
        q.comp ((idealOrderIsoSupBotHomPropDual L).symm :
          FrameHom (SupBotHom L Propᵒᵈ)ᵒᵈ (Order.Ideal L))
      left_inv := fun p ↦
        FrameHom.ext fun φ ↦ congrArg p ((idealOrderIsoSupBotHomPropDual L).apply_symm_apply φ)
      right_inv := fun q ↦
        FrameHom.ext fun I ↦ congrArg q ((idealOrderIsoSupBotHomPropDual L).symm_apply_apply I) }
  eIso.trans (idealFrameHomEquiv L Prop)

@[simp, grind =] lemma supBotHomPropDualFrameHomEquiv_apply {L : Type u}
    [DistribLattice L] [BoundedOrder L] (p : FrameHom (SupBotHom L Propᵒᵈ)ᵒᵈ Prop) (a : L) :
    supBotHomPropDualFrameHomEquiv L p a =
      p (idealOrderIsoSupBotHomPropDual L (Order.Ideal.principal a)) := rfl
@[simp, grind =] lemma supBotHomPropDualFrameHomEquiv_symm_apply {L : Type u}
    [DistribLattice L] [BoundedOrder L] (φ : BoundedLatticeHom L Prop)
    (ψ : (SupBotHom L Propᵒᵈ)ᵒᵈ) :
    (supBotHomPropDualFrameHomEquiv L).symm φ ψ ↔
      ∃ a : L, OrderDual.ofDual (OrderDual.ofDual ψ a) ∧ φ a := by
  change (⨆ a ∈ (idealOrderIsoSupBotHomPropDual L).symm ψ, φ a) ↔ _
  simp only [iSup_Prop_eq, mem_idealOrderIsoSupBotHomPropDual_symm_iff, exists_prop]

/-- Remark (3), second rewritten isomorphism:
`(SupBotHom L Propᵒᵈ)ᵒᵈ ≃o C(HochsterDual L, Prop)`. -/
def supBotHomPropDualOrderIsoContinuousProp (L : Type u) [DistribLattice L] [BoundedOrder L] :
    (SupBotHom L Propᵒᵈ)ᵒᵈ ≃o C(HochsterDual L, Prop) :=
  (idealOrderIsoSupBotHomPropDual L).symm.trans
    ((idealOrderIsoOpensHochsterDual L).trans (opensOrderIsoContinuousProp (HochsterDual L)))

@[simp, grind =] lemma supBotHomPropDualOrderIsoContinuousProp_apply {L : Type u}
    [DistribLattice L] [BoundedOrder L] (ψ : (SupBotHom L Propᵒᵈ)ᵒᵈ) (P : HochsterDual L) :
    supBotHomPropDualOrderIsoContinuousProp L ψ P ↔
      ∃ a : L, OrderDual.ofDual (OrderDual.ofDual ψ a) ∧ a ∉ P.toPrime.toIdeal := by
  change P ∈ (idealOrderIsoOpensHochsterDual L
      ((idealOrderIsoSupBotHomPropDual L).symm ψ) : Set (HochsterDual L)) ↔ _
  rw [coe_idealOrderIsoOpensHochsterDual_apply]
  simp only [Set.mem_iUnion, mem_idealOrderIsoSupBotHomPropDual_symm_iff,
    HochsterDual.mem_supp, exists_prop]
@[simp, grind =] lemma supBotHomPropDualOrderIsoContinuousProp_symm_apply {L : Type u}
    [DistribLattice L] [BoundedOrder L] (f : C(HochsterDual L, Prop)) (a : L) :
    OrderDual.ofDual (OrderDual.ofDual ((supBotHomPropDualOrderIsoContinuousProp L).symm f) a) ↔
      ∀ P ∈ HochsterDual.supp a, f P := by
  change a ∈ (idealOrderIsoOpensHochsterDual L).symm
      ((opensOrderIsoContinuousProp (HochsterDual L)).symm f) ↔ _
  rw [mem_idealOrderIsoOpensHochsterDual_symm_iff]
  exact ⟨fun h P hP ↦ (opensOrderIsoContinuousProp_symm_apply f P).mp (h hP),
    fun h P hP ↦ (opensOrderIsoContinuousProp_symm_apply f P).mpr (h P hP)⟩

/-- Witness for the order-dual orientation note in Remark (3): for the bounded distributive lattice
`L = WithTop ℕ`, no order isomorphism `Order.Ideal (WithTop ℕ) ≃o SupBotHom (WithTop ℕ) Propᵒᵈ`
exists under the pointwise partial order on `SupBotHom (WithTop ℕ) Propᵒᵈ`, because
`Order.Ideal (WithTop ℕ)` contains the non-minimal limit ideal `{x | x < ⊤}` without an immediate
predecessor whereas every proper ideal of `WithTop ℕ` has an immediate successor. -/
theorem isEmpty_orderIso_ideal_supBotHomPropDual_withTop_nat :
    IsEmpty (Order.Ideal (WithTop ℕ) ≃o SupBotHom (WithTop ℕ) Propᵒᵈ) := by
  refine ⟨fun e ↦ ?_⟩
  let d : Order.Ideal (WithTop ℕ) ≃o (Order.Ideal (WithTop ℕ))ᵒᵈ :=
    e.trans (supBotHomPropDualOrderIsoIdealDual (WithTop ℕ))
  let Iω : Order.Ideal (WithTop ℕ) :=
    { carrier := {x : WithTop ℕ | x < ⊤}
      lower' := fun _ _ hxy hx ↦ lt_of_le_of_lt hxy hx
      nonempty' := ⟨0, WithTop.coe_lt_top 0⟩
      directed' := fun x hx y hy ↦
        ⟨x ⊔ y, show x ⊔ y < ⊤ from sup_lt_iff.mpr ⟨hx, hy⟩, le_sup_left, le_sup_right⟩ }
  have hbot_lt : (⊥ : Order.Ideal (WithTop ℕ)) < Iω := by
    refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have h1 : ((1 : ℕ) : WithTop ℕ) ∈ Iω := WithTop.coe_lt_top 1
    rw [← h] at h1; change ((1 : ℕ) : WithTop ℕ) ≤ (⊥ : WithTop ℕ) at h1
    exact not_lt_of_ge h1 (by decide : (⊥ : WithTop ℕ) < ((1 : ℕ) : WithTop ℕ))
  have hdense : ∀ J : Order.Ideal (WithTop ℕ), J < Iω →
      ∃ K : Order.Ideal (WithTop ℕ), J < K ∧ K < Iω := fun J hJ ↦ by
    obtain ⟨x, hxI, hxJ⟩ := Set.not_subset.mp (mt SetLike.coe_subset_coe.mp hJ.not_ge)
    cases x with
    | top => exact False.elim (lt_irrefl (⊤ : WithTop ℕ) hxI)
    | coe n =>
      refine ⟨Order.Ideal.principal (WithTop.some n), ?_, ?_⟩
      · refine lt_of_le_of_ne (fun y hyJ ↦ ?_)
          (fun hEq ↦ hxJ (hEq ▸ Order.Ideal.mem_principal_self))
        cases y with
        | top => exact False.elim (lt_irrefl (⊤ : WithTop ℕ) (hJ.le hyJ))
        | coe m =>
          rw [Order.Ideal.mem_principal]; refine WithTop.coe_le_coe.mpr ?_
          by_contra hmn; exact hxJ (J.lower (WithTop.coe_le_coe.mpr (Nat.le_of_not_ge hmn)) hyJ)
      · refine lt_of_le_of_ne
          (Order.Ideal.principal_le_iff.mpr (WithTop.coe_lt_top n)) fun hEq ↦ ?_
        have hsucc : WithTop.some (n + 1) ∈ Order.Ideal.principal (WithTop.some n) :=
          hEq ▸ WithTop.coe_lt_top (n + 1)
        exact Nat.not_succ_le_self n (WithTop.coe_le_coe.mp (Order.Ideal.mem_principal.mp hsucc))
  let I : Order.Ideal (WithTop ℕ) := OrderDual.ofDual (d Iω)
  have hI_lt_top : I < ⊤ :=
    lt_of_lt_of_le (OrderDual.toDual_lt_toDual.mp (d.lt_iff_lt.mpr hbot_lt)) le_top
  have hno_cov : ∀ K : Order.Ideal (WithTop ℕ), I < K →
      ∃ Z : Order.Ideal (WithTop ℕ), I < Z ∧ Z < K := fun K hIK ↦ by
    have hJ : d.symm (OrderDual.toDual K) < Iω := by
      have h1 : OrderDual.toDual K < d Iω := OrderDual.toDual_lt_toDual.mpr hIK
      simpa only [d.symm_apply_apply] using d.symm.lt_iff_lt.mpr h1
    obtain ⟨W, hJW, hWI⟩ := hdense (d.symm (OrderDual.toDual K)) hJ
    refine ⟨OrderDual.ofDual (d W), OrderDual.toDual_lt_toDual.mp (d.lt_iff_lt.mpr hWI), ?_⟩
    have hWK : OrderDual.toDual K < d W := by
      simpa only [d.apply_symm_apply] using d.lt_iff_lt.mpr hJW
    exact hWK
  by_cases hall : ∀ n : ℕ, WithTop.some n ∈ I
  · obtain ⟨Z, hIZ, hZtop⟩ := hno_cov ⊤ hI_lt_top
    obtain ⟨z, hzZ, hzI⟩ := Set.not_subset.mp (mt SetLike.coe_subset_coe.mp hIZ.not_ge)
    cases z with
    | coe n => exact hzI (hall n)
    | top => exact hZtop.ne (Order.Ideal.top_of_top_mem hzZ)
  · push Not at hall; classical
    let m : ℕ := Nat.find hall
    have hm_not : WithTop.some m ∉ I := Nat.find_spec hall
    have hI_le : I ≤ Order.Ideal.principal (WithTop.some m) := fun x hx ↦ by
      cases x with
      | top => exact False.elim (hI_lt_top.ne (Order.Ideal.top_of_top_mem hx))
      | coe k =>
        rw [Order.Ideal.mem_principal]; refine WithTop.coe_le_coe.mpr ?_
        by_contra hkm; exact hm_not (I.lower (WithTop.coe_le_coe.mpr (Nat.le_of_not_ge hkm)) hx)
    have hI_lt : I < Order.Ideal.principal (WithTop.some m) :=
      lt_of_le_of_ne hI_le fun hEq ↦ hm_not (hEq ▸ Order.Ideal.mem_principal_self)
    obtain ⟨Z, hIZ, hZm⟩ := hno_cov (Order.Ideal.principal (WithTop.some m)) hI_lt
    obtain ⟨z, hzZ, hzI⟩ := Set.not_subset.mp (mt SetLike.coe_subset_coe.mp hIZ.not_ge)
    have hzm : z ≤ WithTop.some m := Order.Ideal.mem_principal.mp (hZm.le hzZ)
    cases z with
    | top => exact absurd (top_le_iff.mp hzm) WithTop.coe_ne_top
    | coe k =>
      rcases lt_or_eq_of_le (WithTop.coe_le_coe.mp hzm) with hlt | rfl
      · exact hzI (of_not_not (Nat.find_min hall hlt))
      · exact hZm.not_ge (Order.Ideal.principal_le_iff.mpr hzZ)

end Remarks

end Papers.arxiv_2307_12391
