module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.Metrizable.Basic
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy

/-!
# Equivariant Retracts, Compact-Group Invariant Metrics, and Equivariant Shape Categories

Self-contained definitions for `arXiv:2307.06012` replacing the removed
`PaperLib.Topology.EquivariantRetract.Defs` module:

* `EquivariantMap.subtypeVal`: canonical inclusion of a `SubMulAction`.
* `TopologicalSpace.ZMod2Witness`: swap action of `Multiplicative (ZMod 2)` on `Bool`.
* `MulAction.supDistPseudoMetricSpace`, `MulAction.supDistMetricSpace`,
  `MulAction.isIsometricSMul_supDist`: compact-group supremum invariant metric inducing the
  original topology.
* `MulAction.TopGSpace`: bundled topological `G`-spaces.
* `TopologicalSpace.IsEquivariantRetract`, `IsEquivariantAE`, `IsEquivariantANE`,
  `IsEquivariantAR`, `IsEquivariantANR`: equivariant absolute (neighborhood) extensors and
  retracts.
* `CategoryTheory.EquivariantHomotopyCat`, `isEquivariantANRObjectProperty`,
  `EquivariantANRCat`, `IsAssociatedInverseSystem`, `ObjectProperty.IsDenseSubcategory`:
  equivariant homotopy category, `H-G-ANR` full subcategory, and Morita's associated inverse
  systems / dense subcategories.
-/

@[expose] public section

open CategoryTheory Filter Metric MulAction Opposite Set TopologicalSpace Topology

noncomputable section

universe u u₁ u₂ v

/-! ### 1. Subspace Inclusion and `ZMod 2` Swap Witness -/

/-- Canonical equivariant inclusion of an invariant subspace `A : SubMulAction G X` into `X`. -/
def EquivariantMap.subtypeVal (G : Type v) {X : Type u} [TopologicalSpace X] [SMul G X]
    (A : SubMulAction G X) : EquivariantMap G A X where
  toContinuousMap := ⟨Subtype.val, continuous_subtype_val⟩
  map_smul' _ _ := rfl

namespace TopologicalSpace.ZMod2Witness

/-- Swap action of `Multiplicative (ZMod 2)` on `Bool`. -/
scoped instance instMulActionZMod2Bool : MulAction (Multiplicative (ZMod 2)) Bool where
  smul g b := if g = 1 then b else !b
  one_smul b := by change (if (1 : Multiplicative (ZMod 2)) = 1 then b else !b) = b; simp
  mul_smul g₁ g₂ b := by
    change (if g₁ * g₂ = 1 then b else !b) =
      if g₁ = 1 then (if g₂ = 1 then b else !b) else !(if g₂ = 1 then b else !b)
    rcases eq_or_ne g₁ 1 with rfl | h₁ <;> rcases eq_or_ne g₂ 1 with rfl | h₂
    · simp
    · simp [h₂]
    · simp [h₁]
    · obtain rfl := eq_ofAdd_one_of_ne_one h₁
      obtain rfl := eq_ofAdd_one_of_ne_one h₂
      have hmul : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
        decide
      have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
      simp [hmul, hne]

end TopologicalSpace.ZMod2Witness

/-! ### 2. Compact-Group Supremum Invariant Metric -/

namespace MulAction

section SupDist

variable (G : Type v) (X : Type u) [Group G] [TopologicalSpace G] [CompactSpace G]
  [PseudoMetricSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Compact-group supremum invariant pseudometric
$d_G(x, y) = \sup_{g \in G} d(g \cdot x, g \cdot y)$. -/
def supDist (x y : X) : ℝ :=
  ⨆ g : G, dist (g • x) (g • y)

private lemma supDist_bddAbove (x y : X) :
    BddAbove (Set.range fun g : G ↦ dist (g • x) (g • y)) := by
  have hc : Continuous (fun g : G ↦ dist (g • x) (g • y)) :=
    (continuous_smul.comp (continuous_id.prodMk continuous_const)).dist
      (continuous_smul.comp (continuous_id.prodMk continuous_const))
  exact (isCompact_univ.image hc).bddAbove.mono (by rw [Set.image_univ])

lemma dist_smul_le_supDist (g : G) (x y : X) : dist (g • x) (g • y) ≤ supDist G X x y :=
  le_ciSup (supDist_bddAbove G X x y) g

lemma dist_le_supDist (x y : X) : dist x y ≤ supDist G X x y := by
  simpa using dist_smul_le_supDist G X 1 x y

lemma supDist_le_iff {x y : X} {r : ℝ} :
    supDist G X x y ≤ r ↔ ∀ g : G, dist (g • x) (g • y) ≤ r := by
  constructor
  · intro h g
    exact (dist_smul_le_supDist G X g x y).trans h
  · intro h
    exact ciSup_le h

lemma supDist_nonneg (x y : X) : 0 ≤ supDist G X x y :=
  dist_nonneg.trans (dist_le_supDist G X x y)

lemma supDist_self (x : X) : supDist G X x x = 0 := by
  apply le_antisymm _ (supDist_nonneg G X x x)
  exact ciSup_le fun g ↦ by simp

omit [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G X] in
lemma supDist_comm (x y : X) : supDist G X x y = supDist G X y x := by
  simp only [supDist, dist_comm]

lemma supDist_triangle (x y z : X) :
    supDist G X x z ≤ supDist G X x y + supDist G X y z := by
  refine ciSup_le fun g ↦ ?_
  calc dist (g • x) (g • z)
      ≤ dist (g • x) (g • y) + dist (g • y) (g • z) := dist_triangle _ _ _
    _ ≤ supDist G X x y + supDist G X y z :=
      add_le_add (dist_smul_le_supDist G X g x y) (dist_smul_le_supDist G X g y z)

lemma supDist_smul (h : G) (x y : X) :
    supDist G X (h • x) (h • y) = supDist G X x y := by
  apply le_antisymm
  · refine ciSup_le fun g ↦ ?_
    rw [← mul_smul, ← mul_smul]
    exact dist_smul_le_supDist G X (g * h) x y
  · refine ciSup_le fun g ↦ ?_
    have h1 : g • x = (g * h⁻¹) • (h • x) := by rw [mul_smul, inv_smul_smul]
    have h2 : g • y = (g * h⁻¹) • (h • y) := by rw [mul_smul, inv_smul_smul]
    rw [h1, h2]
    exact dist_smul_le_supDist G X (g * h⁻¹) (h • x) (h • y)

theorem supDist_isOpen_iff (s : Set X) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, supDist G X x y < ε → y ∈ s := by
  rw [Metric.isOpen_iff]
  constructor
  · intro hs x hx
    obtain ⟨ε, hε, hball⟩ := hs x hx
    exact ⟨ε, hε, fun y hy ↦
      hball (Metric.mem_ball.mpr (by rw [dist_comm]; exact (dist_le_supDist G X x y).trans_lt hy))⟩
  · intro hs x hx
    obtain ⟨ε, hε, hball⟩ := hs x hx
    have hcont : Continuous (fun p : G × X ↦ dist (p.1 • x) (p.1 • p.2)) :=
      (continuous_smul.comp (continuous_fst.prodMk continuous_const)).dist continuous_smul
    have hopen : IsOpen {p : G × X | dist (p.1 • x) (p.1 • p.2) < ε / 2} :=
      isOpen_lt hcont continuous_const
    have hsub : (Set.univ : Set G) ×ˢ ({x} : Set X) ⊆
        {p : G × X | dist (p.1 • x) (p.1 • p.2) < ε / 2} := by
      rintro ⟨g, y⟩ ⟨-, rfl⟩
      simp [half_pos hε]
    obtain ⟨U, V, -, hV_open, hGU, hxV, hUV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hopen hsub
    obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV_open x (hxV rfl)
    refine ⟨δ, hδ, fun y hy ↦ hball y ?_⟩
    have hle : supDist G X x y ≤ ε / 2 := by
      refine ciSup_le fun g ↦ ?_
      have hmem : (g, y) ∈ U ×ˢ V := ⟨hGU (Set.mem_univ g), hδV hy⟩
      exact (hUV hmem).le
    linarith

/-- Compact-group supremum invariant `PseudoMetricSpace` inducing the original topology on `X`. -/
@[instance_reducible]
def supDistPseudoMetricSpace : PseudoMetricSpace X :=
  PseudoMetricSpace.ofDistTopology (supDist G X) (supDist_self G X) (supDist_comm G X)
    (supDist_triangle G X) (supDist_isOpen_iff G X)

/-- The action of `G` on `X` is isometric for `supDistPseudoMetricSpace G X`. -/
theorem isIsometricSMul_supDist :
    @IsIsometricSMul G X (supDistPseudoMetricSpace G X).toPseudoEMetricSpace _ :=
  @IsIsometricSMul.mk G X (supDistPseudoMetricSpace G X).toPseudoEMetricSpace _ fun g ↦
    @Isometry.of_dist_eq X X (supDistPseudoMetricSpace G X) (supDistPseudoMetricSpace G X)
      (g • ·) fun x y ↦ supDist_smul G X g x y

end SupDist

/-- Compact-group supremum invariant `MetricSpace` inducing the original topology on `X`. -/
@[instance_reducible]
def supDistMetricSpace (G : Type v) (X : Type u) [Group G] [TopologicalSpace G] [CompactSpace G]
    [MetricSpace X] [MulAction G X] [ContinuousSMul G X] : MetricSpace X :=
  { supDistPseudoMetricSpace G X with
    eq_of_dist_eq_zero := fun {x y} h ↦ by
      have hle : dist x y ≤ 0 := (dist_le_supDist G X x y).trans h.le
      exact dist_le_zero.mp hle }

/-! ### 3. Bundled Topological `G`-Spaces -/

/-- Bundled topological `G`-space with continuous `G`-action. -/
structure TopGSpace (G : Type v) [Monoid G] [TopologicalSpace G] : Type (max (u + 1) v) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Topology on the carrier. -/
  [topology : TopologicalSpace carrier]
  /-- Action of `G` on the carrier. -/
  [action : MulAction G carrier]
  /-- Continuity of the `G`-action. -/
  [continuousSMul : ContinuousSMul G carrier]

namespace TopGSpace

variable {G : Type v} [Monoid G] [TopologicalSpace G]

instance instCoeSort : CoeSort (TopGSpace.{u, v} G) (Type u) := ⟨TopGSpace.carrier⟩

attribute [instance] topology action continuousSMul

/-- Bundle a topological `G`-space into `TopGSpace G`. -/
abbrev of (G : Type v) [Monoid G] [TopologicalSpace G] (X : Type u) [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] : TopGSpace.{u, v} G :=
  ⟨X⟩

end TopGSpace

end MulAction

/-! ### 4. Equivariant Retracts and Equivariant Absolute (Neighborhood) Extensors/Retracts -/

namespace TopologicalSpace

/-- `X` is a `G`-equivariant retract of `Y`: there exist equivariant maps `incl : X → Y` and
`retract : Y → X` with `retract ∘ incl = id`. -/
def IsEquivariantRetract (G : Type v) (X : Type u₁) (Y : Type u₂) [Monoid G]
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y] : Prop :=
  ∃ (incl : EquivariantMap G X Y) (retract : EquivariantMap G Y X),
    retract.comp incl = EquivariantMap.id G X

/-- `Y` is a `G`-equivariant absolute extensor (`G`-AE) for metrizable `G`-spaces. -/
structure IsEquivariantAE (G : Type v) (Y : Type u) [Monoid G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] : Prop where
  /-- The `G`-action on `Y` is jointly continuous. -/
  continuousSMul : ContinuousSMul G Y
  /-- Every equivariant map from a closed invariant subset of a metrizable `G`-space extends
  globally. -/
  exists_extension : ∀ (Z : Type (max u v)) [TopologicalSpace Z] [MetrizableSpace Z]
    [MulAction G Z] [ContinuousSMul G Z] (A : SubMulAction G Z),
    IsClosed (A : Set Z) → ∀ f : EquivariantMap G A Y,
    ∃ F : EquivariantMap G Z Y, ∀ a : A, F a.1 = f a

/-- `Y` is a `G`-equivariant absolute neighborhood extensor (`G`-ANE) for metrizable `G`-spaces. -/
structure IsEquivariantANE (G : Type v) (Y : Type u) [Monoid G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] : Prop where
  /-- The `G`-action on `Y` is jointly continuous. -/
  continuousSMul : ContinuousSMul G Y
  /-- Every equivariant map from a closed invariant subset of a metrizable `G`-space extends to an
  open invariant neighborhood. -/
  exists_extension : ∀ {Z : Type (max u v)} [TopologicalSpace Z] [MetrizableSpace Z]
    [MulAction G Z] [ContinuousSMul G Z] {A : SubMulAction G Z},
    IsClosed (A : Set Z) → ∀ f : EquivariantMap G A Y,
    ∃ (U : SubMulAction G Z) (_ : IsOpen (U : Set Z)) (hAU : (A : Set Z) ⊆ (U : Set Z))
      (F : EquivariantMap G U Y), ∀ a : A, F ⟨a.1, hAU a.2⟩ = f a

/-- `Y` is a `G`-equivariant absolute retract (`G`-AR): a metrizable `G`-space that is a
`G`-retract of every metrizable `G`-space containing it as a closed invariant subspace. -/
structure IsEquivariantAR (G : Type v) (Y : Type u) [Monoid G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] : Prop where
  /-- `Y` is metrizable. -/
  metrizableSpace : MetrizableSpace Y
  /-- The `G`-action on `Y` is jointly continuous. -/
  continuousSMul : ContinuousSMul G Y
  /-- Every closed equivariant embedding `Y ↪ Z` into a metrizable `G`-space admits a global
  equivariant retraction. -/
  exists_retraction : ∀ (Z : Type (max u v)) [TopologicalSpace Z] [MetrizableSpace Z]
    [MulAction G Z] [ContinuousSMul G Z] (e : EquivariantMap G Y Z),
    IsClosedEmbedding e →
    ∃ r : EquivariantMap G Z Y, r.comp e = EquivariantMap.id G Y

/-- `Y` is a `G`-equivariant absolute neighborhood retract (`G`-ANR): a metrizable `G`-space that
is a `G`-neighborhood retract of every metrizable `G`-space containing it as a closed invariant
subspace. -/
structure IsEquivariantANR (G : Type v) (Y : Type u) [Monoid G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] : Prop where
  /-- `Y` is metrizable. -/
  metrizableSpace : MetrizableSpace Y
  /-- The `G`-action on `Y` is jointly continuous. -/
  continuousSMul : ContinuousSMul G Y
  /-- Every closed equivariant embedding `Y ↪ Z` into a metrizable `G`-space admits an
  equivariant retraction on an open invariant neighborhood. -/
  exists_nbhd_retraction : ∀ (Z : Type (max u v)) [TopologicalSpace Z] [MetrizableSpace Z]
    [MulAction G Z] [ContinuousSMul G Z] (e : EquivariantMap G Y Z),
    IsClosedEmbedding e →
    ∃ (U : SubMulAction G Z) (_ : IsOpen (U : Set Z)) (hU : Set.range e ⊆ (U : Set Z))
      (r : EquivariantMap G U Y), ∀ y : Y, r ⟨e y, hU ⟨y, rfl⟩⟩ = y

theorem IsEquivariantAE.isEquivariantANE {G : Type v} {Y : Type u} [Monoid G]
    [TopologicalSpace G] [TopologicalSpace Y] [MulAction G Y]
    (h : IsEquivariantAE G Y) : IsEquivariantANE G Y where
  continuousSMul := h.continuousSMul
  exists_extension {Z _ _ _ _ A} hA f := by
    obtain ⟨F, hF⟩ := h.exists_extension Z A hA f
    exact ⟨⊤, isOpen_univ, Set.subset_univ _, F.comp (EquivariantMap.subtypeVal G ⊤), hF⟩

theorem IsEquivariantAR.isEquivariantANR {G : Type v} {Y : Type u} [Monoid G]
    [TopologicalSpace G] [TopologicalSpace Y] [MulAction G Y]
    (h : IsEquivariantAR G Y) : IsEquivariantANR G Y where
  metrizableSpace := h.metrizableSpace
  continuousSMul := h.continuousSMul
  exists_nbhd_retraction Z _ _ _ _ e he := by
    obtain ⟨r, hr⟩ := h.exists_retraction Z e he
    refine ⟨⊤, isOpen_univ, Set.subset_univ _, r.comp (EquivariantMap.subtypeVal G ⊤), fun y ↦ ?_⟩
    exact congrArg (fun φ : EquivariantMap G Y Y ↦ φ y) hr

theorem isEquivariantAR_of_metrizableSpace_of_ae {G : Type v} {Y : Type u} [Monoid G]
    [TopologicalSpace G] [TopologicalSpace Y] [MetrizableSpace Y] [MulAction G Y]
    (h : IsEquivariantAE G Y) : IsEquivariantAR G Y where
  metrizableSpace := inferInstance
  continuousSMul := h.continuousSMul
  exists_retraction Z _ _ _ _ e he := by
    let A : SubMulAction G Z :=
      { carrier := Set.range e
        smul_mem' := fun g _ hy ↦ by
          obtain ⟨y, rfl⟩ := hy
          exact ⟨g • y, e.map_smul g y⟩ }
    let eh : EquivariantHomeomorph G Y A :=
      { toHomeomorph := he.isEmbedding.toHomeomorph
        map_smul' := fun g y ↦ Subtype.ext (e.map_smul g y) }
    obtain ⟨r, hr⟩ := h.exists_extension Z A he.isClosed_range eh.symm.toEquivariantMap
    refine ⟨r, EquivariantMap.ext fun y ↦ ?_⟩
    have h1 : r (e y) = eh.symm (eh y) := hr (eh y)
    rw [eh.symm_apply_apply] at h1
    exact h1

theorem isEquivariantANR_of_metrizableSpace_of_ane {G : Type v} {Y : Type u} [Monoid G]
    [TopologicalSpace G] [TopologicalSpace Y] [MetrizableSpace Y] [MulAction G Y]
    (h : IsEquivariantANE G Y) : IsEquivariantANR G Y where
  metrizableSpace := inferInstance
  continuousSMul := h.continuousSMul
  exists_nbhd_retraction Z _ _ _ _ e he := by
    let A : SubMulAction G Z :=
      { carrier := Set.range e
        smul_mem' := fun g _ hy ↦ by
          obtain ⟨y, rfl⟩ := hy
          exact ⟨g • y, e.map_smul g y⟩ }
    let eh : EquivariantHomeomorph G Y A :=
      { toHomeomorph := he.isEmbedding.toHomeomorph
        map_smul' := fun g y ↦ Subtype.ext (e.map_smul g y) }
    obtain ⟨U, hU_open, hAU, r, hr⟩ := h.exists_extension he.isClosed_range eh.symm.toEquivariantMap
    refine ⟨U, hU_open, hAU, r, fun y ↦ ?_⟩
    have h1 : r ⟨e y, hAU ⟨y, rfl⟩⟩ = eh.symm (eh y) := hr (eh y)
    rw [eh.symm_apply_apply] at h1
    exact h1

end TopologicalSpace

/-! ### 5. Equivariant Homotopy Category and Morita's Associated Inverse Systems -/

namespace CategoryTheory

/-- The equivariant homotopy category $\mathrm{H}\text{-}G\text{-}\mathrm{TOP}$ whose objects are
topological `G`-spaces and whose morphisms are `G`-equivariant homotopy classes of continuous
`G`-equivariant maps. -/
structure EquivariantHomotopyCat (G : Type v) [Monoid G] [TopologicalSpace G] :
    Type (max (u + 1) v) where
  /-- Underlying bundled topological `G`-space. -/
  toTopGSpace : TopGSpace.{u, v} G

namespace EquivariantHomotopyCat

variable {G : Type v} [Monoid G] [TopologicalSpace G]

instance instCategory : Category.{u} (EquivariantHomotopyCat.{u, v} G) where
  Hom X Y := EquivariantHomotopyClasses G X.toTopGSpace Y.toTopGSpace
  id X := EquivariantHomotopyClasses.mk (EquivariantMap.id G X.toTopGSpace)
  comp {X Y Z} f g :=
    Quotient.liftOn₂ f g
      (fun f₀ g₀ ↦ EquivariantHomotopyClasses.mk (g₀.comp f₀))
      (fun _ _ _ _ hf hg ↦ EquivariantHomotopyClasses.mk_eq_mk_iff.mpr
        ((EquivariantHomotopic.comp_left hf _).trans (EquivariantHomotopic.comp_right hg _)))
  id_comp {X Y} f := by
    induction f using EquivariantHomotopyClasses.ind with | h f₀ =>
    rfl
  comp_id {X Y} f := by
    induction f using EquivariantHomotopyClasses.ind with | h f₀ =>
    rfl
  assoc {W X Y Z} f g h := by
    induction f using EquivariantHomotopyClasses.ind with | h f₀ =>
    induction g using EquivariantHomotopyClasses.ind with | h g₀ =>
    induction h using EquivariantHomotopyClasses.ind with | h h₀ =>
    rfl

/-- Construct a morphism in `EquivariantHomotopyCat G` from an `EquivariantMap`. -/
def homMk {X Y : EquivariantHomotopyCat.{u, v} G}
    (f : EquivariantMap G X.toTopGSpace Y.toTopGSpace) : X ⟶ Y :=
  EquivariantHomotopyClasses.mk f

@[simp]
theorem homMk_id (X : EquivariantHomotopyCat.{u, v} G) :
    homMk (X := X) (Y := X) (EquivariantMap.id G X.toTopGSpace) = 𝟙 X := rfl

@[simp]
theorem homMk_comp {X Y Z : EquivariantHomotopyCat.{u, v} G}
    (f : EquivariantMap G X.toTopGSpace Y.toTopGSpace)
    (g : EquivariantMap G Y.toTopGSpace Z.toTopGSpace) :
    homMk (X := X) (Y := Z) (g.comp f) = homMk (X := X) (Y := Y) f ≫ homMk (X := Y) (Y := Z) g :=
  rfl

@[simp]
theorem homMk_eq_iff {X Y : EquivariantHomotopyCat.{u, v} G}
    {f g : EquivariantMap G X.toTopGSpace Y.toTopGSpace} :
    homMk (X := X) (Y := Y) f = homMk (X := X) (Y := Y) g ↔ EquivariantHomotopic f g :=
  EquivariantHomotopyClasses.mk_eq_mk_iff

/-- Induction principle for morphisms in `EquivariantHomotopyCat G`. -/
theorem hom_ind {X Y : EquivariantHomotopyCat.{u, v} G}
    {motive : (X ⟶ Y) → Prop}
    (h : ∀ f : EquivariantMap G X.toTopGSpace Y.toTopGSpace, motive (homMk (X := X) (Y := Y) f))
    (f : X ⟶ Y) : motive f :=
  EquivariantHomotopyClasses.ind h f

end EquivariantHomotopyCat

/-- The `ObjectProperty` picking out `G`-ANR objects in `EquivariantHomotopyCat G`. -/
def isEquivariantANRObjectProperty (G : Type v) [Monoid G] [TopologicalSpace G] :
    ObjectProperty (EquivariantHomotopyCat.{u, v} G) :=
  fun X ↦ IsEquivariantANR G X.toTopGSpace

/-- The full subcategory $\mathrm{H}\text{-}G\text{-}\mathrm{ANR}$ of
`EquivariantHomotopyCat G`. -/
abbrev EquivariantANRCat (G : Type v) [Monoid G] [TopologicalSpace G] :=
  (isEquivariantANRObjectProperty.{u, v} G).FullSubcategory

/-- Morita's associated inverse system predicate: an inverse system `D : Iᵒᵖ ⥤ P.FullSubcategory`
with cone projections `p : ∀ i, X ⟶ (D.obj (op i)).obj` is associated with `X` iff it satisfies
conditions $1^\circ$ (cone compatibility), $2^\circ$ (factorization through some stage), and
$3^\circ$ (eventual equalization). -/
def IsAssociatedInverseSystem {C : Type*} [Category C] (P : ObjectProperty C) (X : C)
    {I : Type*} [PartialOrder I] (D : Iᵒᵖ ⥤ P.FullSubcategory)
    (p : ∀ i : I, X ⟶ (D.obj (op i)).obj) : Prop :=
  (∀ {i₁ i₂ : I} (h : i₁ ≤ i₂), p i₂ ≫ (D.map (homOfLE h).op).hom = p i₁) ∧
  (∀ (Q : P.FullSubcategory) (f : X ⟶ Q.obj),
    ∃ (i : I) (fi : D.obj (op i) ⟶ Q), p i ≫ fi.hom = f) ∧
  (∀ (i : I) (Q : P.FullSubcategory) (fi gi : D.obj (op i) ⟶ Q),
    p i ≫ fi.hom = p i ≫ gi.hom →
    ∃ (i' : I) (h : i ≤ i'), D.map (homOfLE h).op ≫ fi = D.map (homOfLE h).op ≫ gi)

theorem isAssociatedInverseSystem_iff {C : Type*} [Category C] (P : ObjectProperty C) (X : C)
    {I : Type*} [PartialOrder I] (D : Iᵒᵖ ⥤ P.FullSubcategory)
    (p : ∀ i : I, X ⟶ (D.obj (op i)).obj) :
    IsAssociatedInverseSystem P X D p ↔
      (∀ {i₁ i₂ : I} (h : i₁ ≤ i₂), p i₂ ≫ (D.map (homOfLE h).op).hom = p i₁) ∧
      (∀ (Q : P.FullSubcategory) (f : X ⟶ Q.obj),
        ∃ (i : I) (fi : D.obj (op i) ⟶ Q), p i ≫ fi.hom = f) ∧
      (∀ (i : I) (Q : P.FullSubcategory) (fi gi : D.obj (op i) ⟶ Q),
        p i ≫ fi.hom = p i ≫ gi.hom →
        ∃ (i' : I) (h : i ≤ i'), D.map (homOfLE h).op ≫ fi = D.map (homOfLE h).op ≫ gi) :=
  Iff.rfl

/-- A full subcategory `P` of `C` is dense (in the sense of Mardešić–Segal / Morita) if every
object `X : C` admits an associated inverse system in `P` indexed by a nonempty directed poset. -/
def ObjectProperty.IsDenseSubcategory.{w, v₀, u₀} {C : Type u₀} [Category.{v₀} C]
    (P : ObjectProperty C) : Prop :=
  ∀ X : C, ∃ (I : Type w) (_ : PartialOrder I) (_ : Nonempty I) (_ : IsDirectedOrder I)
    (D : Iᵒᵖ ⥤ P.FullSubcategory) (p : ∀ i : I, X ⟶ (D.obj (op i)).obj),
    IsAssociatedInverseSystem P X D p

theorem ObjectProperty.isDenseSubcategory_iff.{w, v₀, u₀} {C : Type u₀} [Category.{v₀} C]
    (P : ObjectProperty C) :
    P.IsDenseSubcategory.{w} ↔
      ∀ X : C, ∃ (I : Type w) (_ : PartialOrder I) (_ : Nonempty I) (_ : IsDirectedOrder I)
        (D : Iᵒᵖ ⥤ P.FullSubcategory) (p : ∀ i : I, X ⟶ (D.obj (op i)).obj),
        IsAssociatedInverseSystem P X D p :=
  Iff.rfl

end CategoryTheory
