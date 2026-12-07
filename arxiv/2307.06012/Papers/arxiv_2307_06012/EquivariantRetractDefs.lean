module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel S. Gevorgyan, "Yu. M. Smirnov's
   General Equivariant Shape Theory", arXiv:2307.06012 (v4), https://arxiv.org/abs/2307.06012,
   DOI: https://doi.org/10.1016/j.topol.2013.04.015. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric
public import PaperLib.Topology.FixedPoint.EquivariantRetract.Defs

/-!
# Section 2 Definitions: Equivariant Retracts, Invariant Metrics, and Morita Systems

This module provides 1:1 recalls inside `namespace Papers.arxiv_2307_06012` of the Section 2
definitions and auxiliary lemmas from `main.tex` (`arXiv:2307.06012v4`, lines 68–185), reusing
the canonical definitions in `PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric` and
`PaperLib.Topology.FixedPoint.EquivariantRetract.Defs`:

* `Papers.arxiv_2307_06012.TopGSpace`: topological $G$-spaces (`main.tex:80-81`).
* `Papers.arxiv_2307_06012.supDistMetricSpace`, `supDist_isOpen_iff`,
  `Papers.arxiv_2307_06012.isIsometricSMul_supDist`: Palais's invariant metrizability of
  metrizable $G$-spaces for compact $G$ (`main.tex:83-87`).
* `Papers.arxiv_2307_06012.IsEquivariantRetract`, `IsEquivariantAE`, `IsEquivariantANE`,
  `IsEquivariantAR`, `IsEquivariantANR`, `IsEquivariantAE.isEquivariantANE`,
  `IsEquivariantAR.isEquivariantANR`: equivariant absolute (neighborhood) extensors and
  retracts (`main.tex:115-130`), plus metrizable $G$-ANE $\to$ $G$-ANR and $G$-AE $\to$ $G$-AR.
* `Papers.arxiv_2307_06012.EquivariantHomotopyCat`, `EquivariantHomotopyCat.homMk_id`,
  `EquivariantHomotopyCat.homMk_comp`, `EquivariantHomotopyCat.homMk_eq_iff`,
  `EquivariantHomotopyCat.hom_ind`, `isEquivariantANRObjectProperty`, `EquivariantANRCat`:
  $\mathrm{H}\text{-}G\text{-}\mathrm{TOP}$ and $\mathrm{H}\text{-}G\text{-}\mathrm{ANR}$
  (`main.tex:135-138`).
* `Papers.arxiv_2307_06012.IsAssociatedInverseSystem`,
  `Papers.arxiv_2307_06012.ObjectProperty.isDenseSubcategory_iff`: Morita's associated inverse
  systems (Definition 1, `main.tex:166-185`) and dense subcategories (`main.tex:439-443`).
-/

public section

open CategoryTheory Opposite PaperLib PaperLib.CategoryTheory PaperLib.MulAction
  PaperLib.TopologicalSpace TopologicalSpace

universe u u₁ u₂ v w

namespace Papers.arxiv_2307_06012

/-! ### 1. Topological $G$-Spaces and Compact-Group Invariant Metrics (`main.tex:70-87`) -/

/-- Bundled topological $G$-space with continuous left $G$-action (`main.tex:80-81`). -/
abbrev TopGSpace (G : Type v) [Monoid G] [TopologicalSpace G] :=
  PaperLib.MulAction.TopGSpace.{u, v} G

/-- Compact-group supremum invariant pseudometric $d_G(x, y) = \sup_{g \in G} d(g x, g y)$
(`main.tex:83-87`). -/
noncomputable abbrev supDist (G : Type v) {X : Type u} [PseudoMetricSpace X] [SMul G X] :=
  PaperLib.MulAction.supDist (X := X) G

/-- Compact-group supremum invariant `PseudoMetricSpace` inducing the ambient topology
(`main.tex:87`). -/
noncomputable abbrev supDistPseudoMetricSpace (G : Type v) (X : Type u) [Group G]
    [TopologicalSpace G] [CompactSpace G] [PseudoMetricSpace X] [MulAction G X]
    [ContinuousSMul G X] : PseudoMetricSpace X :=
  PaperLib.MulAction.supDistPseudoMetricSpace G X

/-- Open-set characterization of the topology induced by `supDist` (`main.tex:87`). -/
theorem supDist_isOpen_iff (G : Type v) (X : Type u) [Group G] [TopologicalSpace G]
    [CompactSpace G] [PseudoMetricSpace X] [MulAction G X] [ContinuousSMul G X] (s : Set X) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, supDist G x y < ε → y ∈ s := by
  rw [@Metric.isOpen_iff X (supDistPseudoMetricSpace G X) s]
  refine forall₂_congr fun x _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦
    forall_congr' fun y ↦ imp_congr_left ?_
  rw [@Metric.mem_ball X (supDistPseudoMetricSpace G X)]
  exact iff_of_eq (congrArg (· < ε) (PaperLib.MulAction.supDist_comm y x))

/-- **Palais's invariant metrizability (`main.tex:87`)**: any metrizable $G$-space (for a compact
group $G$) admits a compatible $G$-invariant metric `supDistMetricSpace G X`. -/
noncomputable abbrev supDistMetricSpace (G : Type v) (X : Type u) [Group G] [TopologicalSpace G]
    [CompactSpace G] [MetricSpace X] [MulAction G X] [ContinuousSMul G X] : MetricSpace X :=
  PaperLib.MulAction.supDistMetricSpace G X

/-- The $G$-action on `X` is isometric with respect to `supDistMetricSpace G X`
(`main.tex:83-87`). -/
theorem isIsometricSMul_supDist (G : Type v) (X : Type u) [Group G] [TopologicalSpace G]
    [CompactSpace G] [PseudoMetricSpace X] [MulAction G X] [ContinuousSMul G X] :
    @IsIsometricSMul G X (supDistPseudoMetricSpace G X).toPseudoEMetricSpace _ :=
  PaperLib.MulAction.isIsometricSMul_supDist

/-! ### 2. Equivariant Retracts, $G$-ANR, $G$-AR, $G$-ANE, and $G$-AE (`main.tex:115-130`) -/

/-- `Y` is a $G$-equivariant retract of `X` (`main.tex:115-116`). -/
abbrev IsEquivariantRetract (G : Type v) (Y : Type u₁) (X : Type u₂) [Monoid G]
    [TopologicalSpace Y] [TopologicalSpace X] [MulAction G Y] [MulAction G X] : Prop :=
  PaperLib.TopologicalSpace.IsEquivariantRetract G Y X

/-- `Y` is a $G$-equivariant absolute extensor (`G`-AE) for metrizable $G$-spaces
(`main.tex:125-130`). -/
abbrev IsEquivariantAE (G : Type v) (Y : Type u) [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] : Prop :=
  PaperLib.TopologicalSpace.IsEquivariantAE G Y

/-- `Y` is a $G$-equivariant absolute neighborhood extensor (`G`-ANE) for metrizable $G$-spaces
(`main.tex:125-130`). -/
abbrev IsEquivariantANE (G : Type v) (Y : Type u) [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] : Prop :=
  PaperLib.TopologicalSpace.IsEquivariantANE G Y

/-- `Y` is a $G$-equivariant absolute retract (`G`-AR) (`main.tex:118-123`). -/
abbrev IsEquivariantAR (G : Type v) (Y : Type u) [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] : Prop :=
  PaperLib.TopologicalSpace.IsEquivariantAR G Y

/-- `Y` is a $G$-equivariant absolute neighborhood retract (`G`-ANR) (`main.tex:118-123`). -/
abbrev IsEquivariantANR (G : Type v) (Y : Type u) [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] : Prop :=
  PaperLib.TopologicalSpace.IsEquivariantANR G Y

/-- Every $G$-AE space is a $G$-ANE space (`main.tex:125-130`). -/
theorem IsEquivariantAE.isEquivariantANE {G : Type v} {Y : Type u} [Group G]
    [TopologicalSpace G] [TopologicalSpace Y] [MulAction G Y]
    (h : IsEquivariantAE G Y) : IsEquivariantANE G Y :=
  PaperLib.TopologicalSpace.IsEquivariantAE.isEquivariantANE h

/-- Every $G$-AR space is a $G$-ANR space (`main.tex:118-123`). -/
theorem IsEquivariantAR.isEquivariantANR {G : Type v} {Y : Type u} [Group G]
    [TopologicalSpace G] [TopologicalSpace Y] [MulAction G Y]
    (h : IsEquivariantAR G Y) : IsEquivariantANR G Y :=
  PaperLib.TopologicalSpace.IsEquivariantAR.isEquivariantANR h

/-- Every metrizable $G$-AE space is a $G$-AR space (`main.tex:132-133`). -/
theorem isEquivariantAR_of_metrizableSpace_of_ae {G : Type v} {Y : Type u} [Group G]
    [TopologicalSpace G] [TopologicalSpace Y] [MetrizableSpace Y] [MulAction G Y]
    (h : IsEquivariantAE G Y) : IsEquivariantAR G Y :=
  PaperLib.TopologicalSpace.isEquivariantAR_of_metrizableSpace_of_ae h

/-- Every metrizable $G$-ANE space is a $G$-ANR space (`main.tex:132-133`). -/
theorem isEquivariantANR_of_metrizableSpace_of_ane {G : Type v} {Y : Type u} [Group G]
    [TopologicalSpace G] [TopologicalSpace Y] [MetrizableSpace Y] [MulAction G Y]
    (h : IsEquivariantANE G Y) : IsEquivariantANR G Y :=
  PaperLib.TopologicalSpace.isEquivariantANR_of_metrizableSpace_of_ane h

/-! ### 3. $\mathrm{H}\text{-}G\text{-}\mathrm{TOP}$, $\mathrm{H}\text{-}G\text{-}\mathrm{ANR}$,
and Definition 1 (`main.tex:135-185`) -/

/-- The equivariant homotopy category $\mathrm{H}\text{-}G\text{-}\mathrm{TOP}$
(`main.tex:135-137`). -/
abbrev EquivariantHomotopyCat (G : Type v) [Group G] [TopologicalSpace G] :=
  PaperLib.CategoryTheory.EquivariantHomotopyCat.{u, v} G

namespace EquivariantHomotopyCat

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- Construct a morphism in `EquivariantHomotopyCat G` from an `EquivariantMap`. -/
abbrev homMk {X Y : EquivariantHomotopyCat.{u, v} G}
    (f : EquivariantMap G X.toTopGSpace Y.toTopGSpace) : X ⟶ Y :=
  PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk f

@[simp]
theorem homMk_id (X : EquivariantHomotopyCat.{u, v} G) :
    homMk (X := X) (Y := X) (EquivariantMap.id G X.toTopGSpace) = 𝟙 X := rfl

@[simp]
theorem homMk_comp {X Y Z : EquivariantHomotopyCat.{u, v} G}
    (f : EquivariantMap G X.toTopGSpace Y.toTopGSpace)
    (g : EquivariantMap G Y.toTopGSpace Z.toTopGSpace) :
    homMk (X := X) (Y := Z) (g.comp f) = homMk (X := X) (Y := Y) f ≫ homMk (X := Y) (Y := Z) g :=
  rfl

/-- Two equivariant maps represent the same morphism in `EquivariantHomotopyCat G` iff they are
equivariantly homotopic. -/
theorem homMk_eq_iff {X Y : EquivariantHomotopyCat.{u, v} G}
    {f g : EquivariantMap G X.toTopGSpace Y.toTopGSpace} :
    homMk (X := X) (Y := Y) f = homMk (X := X) (Y := Y) g ↔ EquivariantHomotopic f g :=
  PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_eq_iff f g

/-- Induction principle for morphisms in `EquivariantHomotopyCat G`. -/
theorem hom_ind {X Y : EquivariantHomotopyCat.{u, v} G}
    {motive : (X ⟶ Y) → Prop}
    (h : ∀ f : EquivariantMap G X.toTopGSpace Y.toTopGSpace, motive (homMk (X := X) (Y := Y) f))
    (f : X ⟶ Y) : motive f :=
  PaperLib.CategoryTheory.EquivariantHomotopyCat.hom_ind h f

end EquivariantHomotopyCat

/-- The `ObjectProperty` selecting $G$-ANR objects in $\mathrm{H}\text{-}G\text{-}\mathrm{TOP}$
(`main.tex:138`). -/
abbrev isEquivariantANRObjectProperty (G : Type v) [Group G] [TopologicalSpace G] :=
  PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G

/-- The full subcategory $\mathrm{H}\text{-}G\text{-}\mathrm{ANR}$ of
$\mathrm{H}\text{-}G\text{-}\mathrm{TOP}$ (`main.tex:138`). -/
abbrev EquivariantANRCat (G : Type v) [Group G] [TopologicalSpace G] :=
  PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G

/-- **Definition 1 (Morita \cite{morita}, `main.tex:166-185`)**: associated inverse system
predicate in a full subcategory `P` of `C`. -/
abbrev IsAssociatedInverseSystem {C : Type*} [Category* C]
    (P : _root_.CategoryTheory.ObjectProperty C) (X : C)
    {Λ : Type*} [Preorder Λ] (F : Λᵒᵖ ⥤ P.FullSubcategory)
    (p : ∀ k : Λ, X ⟶ (F.obj (op k)).obj) : Prop :=
  PaperLib.CategoryTheory.IsAssociatedInverseSystem P X F p

/-- Equivalence unfolding Definition 1 (`main.tex:166-185`) into Morita's conditions
$1^\circ$, $2^\circ$, and $3^\circ$. -/
theorem isAssociatedInverseSystem_iff {C : Type*} [Category* C]
    {P : _root_.CategoryTheory.ObjectProperty C} {X : C}
    {Λ : Type*} [Preorder Λ] {F : Λᵒᵖ ⥤ P.FullSubcategory}
    {p : ∀ k : Λ, X ⟶ (F.obj (op k)).obj} :
    IsAssociatedInverseSystem P X F p ↔
      (∀ ⦃k₁ k₂ : Λ⦄ (h : k₁ ≤ k₂), p k₂ ≫ P.ι.map (F.map (homOfLE h).op) = p k₁) ∧
        (∀ (Q : P.FullSubcategory) (f : X ⟶ Q.obj),
          ∃ (k : Λ) (fk : F.obj (op k) ⟶ Q), p k ≫ P.ι.map fk = f) ∧
        (∀ (k : Λ) (Q : P.FullSubcategory) (fk gk : F.obj (op k) ⟶ Q),
          p k ≫ P.ι.map fk = p k ≫ P.ι.map gk →
            ∃ (k' : Λ) (h : k ≤ k'),
              F.map (homOfLE h).op ≫ fk = F.map (homOfLE h).op ≫ gk) :=
  PaperLib.CategoryTheory.isAssociatedInverseSystem_iff

/-- Density of a full subcategory `P` of `C` via associated inverse systems
(`main.tex:439-443`). -/
abbrev IsDenseSubcategory {C : Type*} [Category* C]
    (P : _root_.CategoryTheory.ObjectProperty C) : Prop :=
  PaperLib.CategoryTheory.ObjectProperty.IsDenseSubcategory.{w} P

/-- Equivalence unfolding `IsDenseSubcategory` into existence of an associated inverse system for
every object (`main.tex:439-443`). -/
theorem ObjectProperty.isDenseSubcategory_iff.{w₀, v₀, u₀} {C : Type u₀} [Category.{v₀} C]
    (P : _root_.CategoryTheory.ObjectProperty C) :
    IsDenseSubcategory.{w₀} P ↔
      ∀ X : C, ∃ (Λ : Type w₀) (_ : Preorder Λ) (_ : IsDirectedOrder Λ) (_ : Nonempty Λ)
        (F : Λᵒᵖ ⥤ P.FullSubcategory) (p : ∀ k : Λ, X ⟶ (F.obj (op k)).obj),
        IsAssociatedInverseSystem P X F p :=
  PaperLib.CategoryTheory.ObjectProperty.isDenseSubcategory_iff P

end Papers.arxiv_2307_06012
