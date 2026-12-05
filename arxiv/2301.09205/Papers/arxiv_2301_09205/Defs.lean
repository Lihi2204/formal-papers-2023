module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suddhasattwa Das, "The categorical basis of
   dynamical entropy", arXiv:2301.09205, https://arxiv.org/abs/2301.09205, DOI:
   https://doi.org/10.1007/s10485-024-09763-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.TopologicalEntropy.OpenCover
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Comma.Basic
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Shared Categorical and Topological Entropy Carriers (`arXiv:2301.09205`)

Core carrier abbreviations, bundled structures, and predicates for the formalization of
Suddhasattwa Das, *The categorical basis of dynamical entropy* (`arXiv:2301.09205`):

- `EpsCat` and `UnitScaleCat`: reverse-ordered scale preorders $(0, 1]^{\mathrm{op}}$ and
  $[0, 1]^{\mathrm{op}}$.
- `OpenCover` and `UniformDiskCover`: bundled open covers and uniform disk covers of a
  topological or pseudometric space.
- `CommaQualifier`, `IsQualifyingPair`, `IsOrderedQualifyingPair`, `IsPaperQualifyingPair`:
  qualifying pairs of functors lifting comma morphisms to base morphisms.
- `PreRightAdjoint`, `HasPreRightAdjoint`, `PostRightAdjoint`, `HasPostRightAdjoint`:
  pre- and post-right adjoint functors.
- `EntanglementEdge`: directed entanglement edge between diagram functors.
- `RatesCat`, `NonemptyFinset`, `EntropyQuiver`: rate-sequence category
  $\mathcal{Z} = \mathbb{N} \Rightarrow \mathbb{R}_{\ge 0\infty}$, nonempty finite subsets, and
  the three-vertex topological entropy entanglement quiver.
-/

@[expose] public section

namespace Papers.arxiv_2301_09205

open CategoryTheory Set Dynamics
open scoped ENNReal Papers.arxiv_2301_09205

section ScaleCarriers

/-- The scale preorder category $(0, 1]^{\mathrm{op}}$ ordered by reverse inequality. -/
abbrev EpsCat : Type := OrderDual (Set.Ioc (0 : ℝ) 1)

/-- Construct an object of `EpsCat` from $r \in (0, 1]$. -/
def mkEps (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) : EpsCat := OrderDual.toDual ⟨r, hr0, hr1⟩

/-- Definitional unfolding of `mkEps`. -/
theorem mkEps_def (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    mkEps r hr0 hr1 = OrderDual.toDual ⟨r, hr0, hr1⟩ := rfl

/-- Underlying real value in $(0, 1]$ of an object of `EpsCat`. -/
def epsVal (e : EpsCat) : ℝ := (OrderDual.ofDual e).1

/-- Definitional unfolding of `epsVal`. -/
theorem epsVal_def (e : EpsCat) : epsVal e = (OrderDual.ofDual e).1 := rfl

@[simp, grind =] theorem epsVal_mkEps (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    epsVal (mkEps r hr0 hr1) = r := rfl

/-- Every scale in `EpsCat` is strictly positive. -/
theorem epsVal_pos (e : EpsCat) : 0 < epsVal e := (OrderDual.ofDual e).2.1

/-- Every scale in `EpsCat` is at most $1$. -/
theorem epsVal_le_one (e : EpsCat) : epsVal e ≤ 1 := (OrderDual.ofDual e).2.2

/-- Every scale in `EpsCat` lies in `Set.Ioc (0 : ℝ) 1`. -/
theorem epsVal_mem_Ioc (e : EpsCat) : epsVal e ∈ Set.Ioc (0 : ℝ) 1 := (OrderDual.ofDual e).2

/-- Extensionality for `EpsCat` via underlying real values. -/
@[scoped ext] theorem EpsCat.ext {a b : EpsCat} (h : epsVal a = epsVal b) : a = b :=
  OrderDual.toDual.injective.eq_iff.mp (by simpa [epsVal] using Subtype.ext h)

@[simp] theorem mkEps_epsVal (e : EpsCat) : mkEps (epsVal e) (epsVal_pos e) (epsVal_le_one e) = e :=
  rfl

@[scoped simp, scoped grind =] theorem eps_le_iff {a b : EpsCat} :
    a ≤ b ↔ epsVal b ≤ epsVal a := Iff.rfl

/-- Strict order characterization in `EpsCat` via reverse strict inequality in `ℝ`. -/
theorem eps_lt_iff {a b : EpsCat} : a < b ↔ epsVal b < epsVal a := Iff.rfl

/-- The coarsest unit scale $1 \in (0, 1]^{\mathrm{op}}$ (bottom element of `EpsCat`). -/
def oneEps : EpsCat := mkEps 1 zero_lt_one le_rfl

/-- Definitional unfolding of `oneEps`. -/
theorem oneEps_def : oneEps = mkEps 1 zero_lt_one le_rfl := rfl

@[simp, grind =] theorem epsVal_oneEps : epsVal oneEps = 1 := rfl

/-- Default inhabitant `oneEps` of `EpsCat`. -/
scoped instance instInhabitedEpsCat : Inhabited EpsCat := ⟨oneEps⟩

/-- The completed unit scale preorder category $[0, 1]^{\mathrm{op}}$. -/
abbrev UnitScaleCat : Type := OrderDual (Set.Icc (0 : ℝ) 1)

/-- Construct an object of `UnitScaleCat` from $r \in [0, 1]$. -/
def mkUnitScale (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : UnitScaleCat := OrderDual.toDual ⟨r, hr0, hr1⟩

/-- Definitional unfolding of `mkUnitScale`. -/
theorem mkUnitScale_def (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    mkUnitScale r hr0 hr1 = OrderDual.toDual ⟨r, hr0, hr1⟩ := rfl

/-- Underlying real value in $[0, 1]$ of an object of `UnitScaleCat`. -/
def unitScaleVal (u : UnitScaleCat) : ℝ := (OrderDual.ofDual u).1

/-- Definitional unfolding of `unitScaleVal`. -/
theorem unitScaleVal_def (u : UnitScaleCat) : unitScaleVal u = (OrderDual.ofDual u).1 := rfl

@[simp, grind =] theorem unitScaleVal_mkUnitScale (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    unitScaleVal (mkUnitScale r hr0 hr1) = r := rfl

/-- Every element of `UnitScaleCat` has nonnegative real value. -/
theorem unitScaleVal_nonneg (u : UnitScaleCat) : 0 ≤ unitScaleVal u := (OrderDual.ofDual u).2.1

/-- Every element of `UnitScaleCat` has real value at most $1$. -/
theorem unitScaleVal_le_one (u : UnitScaleCat) : unitScaleVal u ≤ 1 := (OrderDual.ofDual u).2.2

/-- Extensionality for `UnitScaleCat` via underlying real values. -/
@[scoped ext] theorem UnitScaleCat.ext {a b : UnitScaleCat} (h : unitScaleVal a = unitScaleVal b) :
    a = b := OrderDual.toDual.injective.eq_iff.mp (by simpa [unitScaleVal] using Subtype.ext h)

@[scoped simp, scoped grind =] theorem unitScale_le_iff {a b : UnitScaleCat} :
    a ≤ b ↔ unitScaleVal b ≤ unitScaleVal a := Iff.rfl

/-- Strict order characterization in `UnitScaleCat` via reverse strict inequality in `ℝ`. -/
theorem unitScale_lt_iff {a b : UnitScaleCat} : a < b ↔ unitScaleVal b < unitScaleVal a := Iff.rfl

/-- The top element $0 \in [0, 1]^{\mathrm{op}}$ of `UnitScaleCat`. -/
def zeroUnitScale : UnitScaleCat := mkUnitScale 0 le_rfl zero_le_one

/-- The bottom element $1 \in [0, 1]^{\mathrm{op}}$ of `UnitScaleCat`. -/
def oneUnitScale : UnitScaleCat := mkUnitScale 1 zero_le_one le_rfl

@[simp, grind =] theorem unitScaleVal_zeroUnitScale : unitScaleVal zeroUnitScale = 0 := rfl

@[simp, grind =] theorem unitScaleVal_oneUnitScale : unitScaleVal oneUnitScale = 1 := rfl

end ScaleCarriers

section CoverCarriers

/-- Bundled open cover of a topological space $\Omega$. -/
@[ext] structure OpenCover (Ω : Type*) [TopologicalSpace Ω] where
  /-- Collection of open subsets in the cover. -/
  sets : Set (Set Ω)
  /-- Every set in `sets` is open and `Set.univ ⊆ ⋃₀ sets`. -/
  isOpenCover_univ : IsOpenCover Set.univ sets

/-- Coarseness-to-fineness preorder on `OpenCover Ω`: `a ≤ b` iff `b` refines `a`. -/
instance instPreorderOpenCover {Ω : Type*} [TopologicalSpace Ω] : Preorder (OpenCover Ω) where
  le a b := IsCoverRefinement b.sets a.sets
  le_refl a := IsCoverRefinement.refl a.sets
  le_trans _ _ _ hab hbc := hbc.trans hab

@[simp, grind =] theorem openCover_le_iff {Ω : Type*} [TopologicalSpace Ω] {a b : OpenCover Ω} :
    a ≤ b ↔ IsCoverRefinement b.sets a.sets := Iff.rfl

/-- Uniform disk cover of a pseudometric space $\Omega$ with centers and uniform ball radius. -/
@[ext] structure UniformDiskCover (Ω : Type*) [PseudoMetricSpace Ω] where
  /-- Set of centers of the open balls in the cover. -/
  centers : Set Ω
  /-- Common ball radius in $(0, 1]^{\mathrm{op}}$. -/
  grain : EpsCat
  /-- Every point of $\Omega$ lies in `Metric.ball y (epsVal grain)` for some `y ∈ centers`. -/
  covers_univ : ∀ x : Ω, ∃ y ∈ centers, x ∈ Metric.ball y (epsVal grain)

/-- Preorder on `UniformDiskCover Ω`: `C₁ ≤ C₂` iff `C₂.centers ⊆ C₁.centers` and
`C₁.grain ≤ C₂.grain`. -/
instance instPreorderUniformDiskCover {Ω : Type*} [PseudoMetricSpace Ω] :
    Preorder (UniformDiskCover Ω) where
  le C₁ C₂ := C₂.centers ⊆ C₁.centers ∧ C₁.grain ≤ C₂.grain
  le_refl _ := ⟨Subset.rfl, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₂₃.1.trans h₁₂.1, h₁₂.2.trans h₂₃.2⟩

@[simp, grind =] theorem uniformDiskCover_le_iff {Ω : Type*} [PseudoMetricSpace Ω]
    {C₁ C₂ : UniformDiskCover Ω} :
    C₁ ≤ C₂ ↔ C₂.centers ⊆ C₁.centers ∧ C₁.grain ≤ C₂.grain := Iff.rfl

end CoverCarriers

section CategoricalCarriers

/-- A comma qualifier for `F, G : C ⥤ D` assigns to every morphism `F.obj x ⟶ G.obj y` in `D` a
morphism `x ⟶ y` in `C` naturally with respect to commutative squares. -/
@[ext] structure CommaQualifier {C D : Type*} [Category* C] [Category* D] (F G : C ⥤ D) where
  /-- Underlying morphism qualification map `(F.obj x ⟶ G.obj y) → (x ⟶ y)`. -/
  qualify : ∀ {x y : C}, (F.obj x ⟶ G.obj y) → (x ⟶ y)
  /-- Naturality of `qualify` with respect to morphisms in `Comma F G`. -/
  naturality :
    ∀ {x x' y y' : C} (f : x ⟶ x') (g : y ⟶ y') (φ : F.obj x ⟶ G.obj y)
      (φ' : F.obj x' ⟶ G.obj y'),
      F.map f ≫ φ' = φ ≫ G.map g → f ≫ qualify φ' = qualify φ ≫ g

/-- Two functors `F, G : C ⥤ D` form a qualifying pair if there exists a comma qualifier
lifting `Comma F G` to `Comma (𝟭 C) (𝟭 C)` over `C × C`. -/
def IsQualifyingPair {C D : Type*} [Category* C] [Category* D] (F G : C ⥤ D) : Prop :=
  Nonempty (CommaQualifier F G)

/-- An ordered qualifying pair `(F, G)` combines `IsQualifyingPair F G` with `Nonempty (G ⟶ F)`
(matching `D ⟶ L` for `(F, G) = (L, D)`). -/
def IsOrderedQualifyingPair {C D : Type*} [Category* C] [Category* D] (F G : C ⥤ D) : Prop :=
  Nonempty (G ⟶ F) ∧ IsQualifyingPair F G

/-- Qualifying pair predicate pairing `IsQualifyingPair F G` with a natural transformation
`Nonempty (F ⟶ G)`. -/
def IsPaperQualifyingPair {C D : Type*} [Category* C] [Category* D] (F G : C ⥤ D) : Prop :=
  Nonempty (F ⟶ G) ∧ IsQualifyingPair F G

/-- A pre-right adjoint to `T : A ⥤ B` consists of a functor `right : B ⥤ A` together with a
natural transformation `counit : right ⋙ T ⟶ 𝟭 B` ($T \circ T^* \Rightarrow \mathrm{Id}_B$). -/
structure PreRightAdjoint {A B : Type*} [Category* A] [Category* B] (T : A ⥤ B) where
  /-- Companion functor $T^* : B \to A$. -/
  right : B ⥤ A
  /-- Natural transformation $T \circ T^* \Rightarrow \mathrm{Id}_B$. -/
  counit : right ⋙ T ⟶ 𝟭 B

/-- Predicate asserting that `T : A ⥤ B` admits a pre-right adjoint. -/
def HasPreRightAdjoint {A B : Type*} [Category* A] [Category* B] (T : A ⥤ B) : Prop :=
  Nonempty (PreRightAdjoint T)

/-- A post-right adjoint to `T : A ⥤ B` consists of a functor `right : B ⥤ A` together with a
natural transformation `unit : 𝟭 B ⟶ right ⋙ T` ($\mathrm{Id}_B \Rightarrow T \circ T^*$). -/
structure PostRightAdjoint {A B : Type*} [Category* A] [Category* B] (T : A ⥤ B) where
  /-- Companion functor $T^* : B \to A$. -/
  right : B ⥤ A
  /-- Natural transformation $\mathrm{Id}_B \Rightarrow T \circ T^*$. -/
  unit : 𝟭 B ⟶ right ⋙ T

/-- Predicate asserting that `T : A ⥤ B` admits a post-right adjoint. -/
def HasPostRightAdjoint {A B : Type*} [Category* A] [Category* B] (T : A ⥤ B) : Prop :=
  Nonempty (PostRightAdjoint T)

section EntanglementDef

universe u

/-- An entanglement edge from `F₁ : C₁ ⥤ S` to `F₂ : C₂ ⥤ S` consists of a small parameterization
category `Param`, a left projection `leftFunctor : Param ⥤ C₁` equipped with a post-right adjoint,
a right projection `rightFunctor : Param ⥤ C₂`, and a natural transformation
`entangle : leftFunctor ⋙ F₁ ⟶ rightFunctor ⋙ F₂`. -/
structure EntanglementEdge {S : Type*} [Category* S]
    {C₁ C₂ : Type u} [SmallCategory C₁] [SmallCategory C₂]
    (F₁ : C₁ ⥤ S) (F₂ : C₂ ⥤ S) where
  /-- Parameterization category $A_{i, j}$. -/
  Param : Type u
  /-- Small category structure on `Param`. -/
  [instCat : SmallCategory Param]
  /-- Left projection functor $F_{i, j} : A_{i, j} \to C_i$. -/
  leftFunctor : Param ⥤ C₁
  /-- Post-right adjoint witness for `leftFunctor`. -/
  postRightAdj : PostRightAdjoint leftFunctor
  /-- Right projection functor $G_{i, j} : A_{i, j} \to C_j$. -/
  rightFunctor : Param ⥤ C₂
  /-- Entanglement natural transformation $F_1 \circ F_{i, j} \Rightarrow F_2 \circ G_{i, j}$. -/
  entangle : leftFunctor ⋙ F₁ ⟶ rightFunctor ⋙ F₂

/-- Small category instance on the parameterization category `e.Param` of an entanglement edge. -/
instance instSmallCategoryEntanglementEdgeParam {S : Type*} [Category* S]
    {C₁ C₂ : Type u} [SmallCategory C₁] [SmallCategory C₂]
    {F₁ : C₁ ⥤ S} {F₂ : C₂ ⥤ S} (e : EntanglementEdge F₁ F₂) :
    SmallCategory e.Param :=
  e.instCat

end EntanglementDef

/-- Category of non-decreasing complexity growth sequences $\mathcal{Z} := \mathbb{N} \Rightarrow
\mathbb{R}_{\ge 0\infty}$. -/
abbrev RatesCat : Type := ℕ ⥤ ℝ≥0∞

/-- Nonempty finite subsets of $\Omega$, ordered by subset inclusion `A.1 ⊆ B.1`. -/
abbrev NonemptyFinset (Ω : Type*) : Type _ := {A : Finset Ω // A.Nonempty}

/-- Directed edge family on `Fin 3` for the topological entropy entanglement network:
`0 → 1` (`OpenCover` to spanning), `1 → 2` (spanning to separation), `2 → 0` (separation to
`OpenCover`), and `2 → 1` (direct separation to halved spanning). -/
inductive EntropyQuiver : Fin 3 → Fin 3 → Type
  /-- Edge `0 → 1` from open covers to metric spanning via expanded exhaustive disk covers. -/
  | zeroToOne : EntropyQuiver 0 1
  /-- Edge `1 → 2` from metric spanning to metric separation via `etaTwoThree`. -/
  | oneToTwo : EntropyQuiver 1 2
  /-- Edge `2 → 0` from metric separation to open covers via exhaustive disk covers. -/
  | twoToZero : EntropyQuiver 2 0
  /-- Direct edge `2 → 1` from metric separation to halved metric spanning via `etaThreeTwo`. -/
  | twoToOne : EntropyQuiver 2 1

end CategoricalCarriers

end Papers.arxiv_2301_09205
