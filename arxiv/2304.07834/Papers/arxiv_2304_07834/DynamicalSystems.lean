module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Schmidt, "Open Maps Preserve
   Stability", arXiv:2304.07834, https://arxiv.org/abs/2304.07834v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity

/-!
# Continuous-Time Dynamical Systems, Related Vector Fields, and Integral Curves

This module formalizes continuous-time dynamical systems, maps of systems, local and maximal
integral curves, complete dynamical systems, the solution map, and equilibrium points in Lean with
standard axioms, corresponding to Section 2 of James Schmidt, "Open Maps Preserve Stability"
(`arXiv:2304.07834`).

Smooth manifolds are modeled as finite-dimensional Hausdorff second-countable boundaryless smooth
real manifolds equipped with smooth vector fields `ContMDiffSection I E ∞ (TangentSpace I)`.
Definitions and lemmas that hold without finite-dimensionality or second-countability are stated at
their natural Mathlib generality.

## Main declarations

* `Papers.arxiv_2304_07834.AreRelatedVectorFields`,
  `Papers.arxiv_2304_07834.IsSystemMap`: $f$-relatedness $Tf \circ X = Y \circ f$ and smooth
  system maps intertwining vector fields.
* `Papers.arxiv_2304_07834.DynamicalSystem`: bundled smooth finite-dimensional Hausdorff
  second-countable boundaryless dynamical systems $(M, X)$, `DynamicalSystem.Hom`, and
  `CategoryTheory.LargeCategory` instance.
* `Papers.arxiv_2304_07834.openERealInterval`,
  `Papers.arxiv_2304_07834.maximalNegEndpoint`,
  `Papers.arxiv_2304_07834.maximalPosEndpoint`,
  `Papers.arxiv_2304_07834.IsMaximalSolutionInterval`: extended-real open intervals
  $(-\delta, \varepsilon)$, maximal existence endpoints, and non-extendable maximal solutions.
* `Papers.arxiv_2304_07834.exists_local_smooth_solution`,
  `Papers.arxiv_2304_07834.maximalIntegralCurveInterval_eq_openERealInterval`,
  `Papers.arxiv_2304_07834.existsUnique_maximal_solution`,
  `Papers.arxiv_2304_07834.not_exists_real_maximal_interval_zero`: local smooth existence,
  existence and uniqueness of maximal solutions, and finite-endpoint counterexample on
  $(\mathbb{R}, 0)$.
* `Papers.arxiv_2304_07834.unitTimeVectorField`,
  `Papers.arxiv_2304_07834.openIntervalManifold`,
  `Papers.arxiv_2304_07834.intervalUnitVectorField`,
  `Papers.arxiv_2304_07834.isMIntegralCurveOn_Ioo_iff_isSystemMap`,
  `Papers.arxiv_2304_07834.isMIntegralCurve_iff_isSystemMap`: equivalence between integral
  curves and maps of dynamical systems out of $((a, b), \frac{d}{dt})$ or
  $(\mathbb{R}, \frac{d}{dt})$.
* `Papers.arxiv_2304_07834.CompleteDynamicalSystem`,
  `Papers.arxiv_2304_07834.realTimeCompleteSystem`: the category $\mathsf{DySys}$ of complete
  dynamical systems and $(\mathbb{R}, \frac{d}{dt})$.
* `Papers.arxiv_2304_07834.IntegralCurveSpace`,
  `Papers.arxiv_2304_07834.CompleteDynamicalSystem.homRealTimeEquiv`,
  `Papers.arxiv_2304_07834.solutionMap`,
  `Papers.arxiv_2304_07834.solutionMapEquiv`: the space $\mathscr{M}_X$ of global integral
  curves, $\mathsf{DySys}((\mathbb{R}, \frac{d}{dt}), (M, X)) \simeq \mathscr{M}_X$, and the
  bijective solution map $x_0 \mapsto \varphi_{X, x_0}$.
* `Papers.arxiv_2304_07834.IsEquilibriumPoint`,
  `Papers.arxiv_2304_07834.isEquilibriumPoint_iff_forall_solutionMap_eq`: equilibrium points
  $X(x_e) = 0$ and stationary trajectories.

## Source correspondence

* Definition 2.1 (`OpenMaps.tex:64-66`): `DynamicalSystem`.
* Definition 2.2 (`OpenMaps.tex:73-74`): `AreRelatedVectorFields`.
* Definition 2.3 (`OpenMaps.tex:81-83`): `IsSystemMap`, `DynamicalSystem.Hom`.
* Definition 2.4 (`OpenMaps.tex:86-89`) and Remark 2.1 (`OpenMaps.tex:91-92`):
  `openERealInterval`, `IsMaximalSolutionInterval`, `maximalNegEndpoint`, `maximalPosEndpoint`.
* Theorem 1 (`OpenMaps.tex:96-98`): `exists_local_smooth_solution`,
  `maximalIntegralCurveInterval_eq_openERealInterval`, `existsUnique_maximal_solution`,
  `not_exists_real_maximal_interval_zero`.
* Definition 2.5 (`OpenMaps.tex:105-107`) and equivalence (`OpenMaps.tex:108`):
  `unitTimeVectorField`, `openIntervalManifold`, `intervalUnitVectorField`,
  `isMIntegralCurveOn_Ioo_iff_isSystemMap`, `isMIntegralCurveOn_symmIoo_iff_isSystemMap`,
  `isMIntegralCurve_iff_isSystemMap`.
* Definition 2.6 (`OpenMaps.tex:109-114`): `CompleteDynamicalSystem`,
  `CompleteDynamicalSystem.Hom`, `realTimeCompleteSystem`.
* Definition 2.7 (`OpenMaps.tex:119-121`) and Notation 3.1 (`OpenMaps.tex:146-147`):
  `IntegralCurveSpace`, `CompleteDynamicalSystem.homRealTimeEquiv`, `solutionMap`,
  `solutionMapEquiv`.
* Definition 2.8 (`OpenMaps.tex:127-129`) and Remark 2.2 (`OpenMaps.tex:130-132`):
  `IsEquilibriumPoint`, `isEquilibriumPoint_iff_forall_solutionMap_eq`.

## Formalization Notes

* In Theorem 1 of `arXiv:2304.07834v1` (`OpenMaps.tex:96-98`), the maximal existence interval is
  written with positive symbols $\varepsilon, \delta > 0$ and the initial-value equation is printed
  with a typographical slip $\varphi_{X, x_0}(0) = 0$ in place of $\varphi_{X, x_0}(0) = x_0$
  (stated in Definition 2.4, `OpenMaps.tex:87`, and used throughout). As noted in Remark 2.1
  (`OpenMaps.tex:91-92`), complete trajectories have domain all of $\mathbb{R}$, so the maximal
  endpoints $\delta, \varepsilon$ range in $(0, \infty] \subseteq \overline{\mathbb{R}}$ (`EReal`)
  rather than finite reals; `not_exists_real_maximal_interval_zero` shows that no finite real pair
  $(\delta, \varepsilon)$ bounds every local solution interval of $(\mathbb{R}, 0)$ through $0$,
  while `exists_local_smooth_solution` and `existsUnique_maximal_solution` formalize both local
  finite existence and unique extended-real maximal existence with $\varphi_{X, x_0}(0) = x_0$.
-/

public section

open Bundle Function Set TopologicalSpace
open scoped CategoryTheory ContDiff Manifold Topology

namespace Papers.arxiv_2304_07834

/-! ### Related vector fields and maps of dynamical systems -/

section RelatedVectorFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

/-- Two vector fields `X` on `M` and `Y` on `N` are `f`-related if the differential of `f` pushes
`X x` forward to `Y (f x)` at every point `x : M`. -/
@[expose] def AreRelatedVectorFields (f : M → N) (X : (x : M) → TangentSpace I x)
    (Y : (y : N) → TangentSpace J y) : Prop :=
  ∀ x : M, mfderiv I J f x (X x) = Y (f x)

section API

variable {I J} {f : M → N} {g : N → P}
  {X : (x : M) → TangentSpace I x} {Y : (y : N) → TangentSpace J y}
  {Z : (z : P) → TangentSpace K z}

theorem areRelatedVectorFields_def :
    AreRelatedVectorFields I J f X Y ↔ ∀ x : M, mfderiv I J f x (X x) = Y (f x) := Iff.rfl

@[grind =]
theorem areRelatedVectorFields_iff :
    AreRelatedVectorFields I J f X Y ↔ ∀ x : M, mfderiv I J f x (X x) = Y (f x) := Iff.rfl

/-- Characterization of `f`-relatedness via the tangent map `Tf : TM → TN`:
`Tf (X x) = Y (f x)` for every `x : M`. -/
theorem areRelatedVectorFields_iff_tangentMap :
    AreRelatedVectorFields I J f X Y ↔
      ∀ x : M, tangentMap I J f ⟨x, X x⟩ = ⟨f x, Y (f x)⟩ :=
  ⟨fun h x ↦ congrArg (fun v ↦ (⟨f x, v⟩ : TangentBundle J N)) (h x),
    fun h x ↦ congrArg Bundle.TotalSpace.snd (h x)⟩

/-- Every vector field is related to itself along the identity map. -/
theorem areRelatedVectorFields_id (X : (x : M) → TangentSpace I x) :
    AreRelatedVectorFields I I id X X := fun x ↦ by simp

/-- Relatedness of vector fields is preserved under composition of differentiable maps. -/
theorem AreRelatedVectorFields.comp (hg : AreRelatedVectorFields J K g Y Z)
    (hf : AreRelatedVectorFields I J f X Y) (hfd : MDifferentiable I J f)
    (hgd : MDifferentiable J K g) : AreRelatedVectorFields I K (g ∘ f) X Z := fun x ↦ by
  rw [mfderiv_comp x (hgd (f x)) (hfd x), ContinuousLinearMap.comp_apply, hf x, hg (f x)]
  rfl

end API

/-- A map `f : M → N` is a map (morphism) of smooth continuous-time dynamical systems from
`(M, X)` to `(N, Y)` if `f` is smooth and `X` and `Y` are `f`-related. -/
@[expose] def IsSystemMap [IsManifold I 1 M] [IsManifold J 1 N] (f : M → N)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (Y : ContMDiffSection J E' ∞ (TangentSpace J : N → Type _)) : Prop :=
  ContMDiff I J ∞ f ∧ AreRelatedVectorFields I J f X Y

section SystemMapAPI

variable {I J} [IsManifold I 1 M] [IsManifold J 1 N] [IsManifold K 1 P] {f : M → N} {g : N → P}
  {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)}
  {Y : ContMDiffSection J E' ∞ (TangentSpace J : N → Type _)}
  {Z : ContMDiffSection K E'' ∞ (TangentSpace K : P → Type _)}

theorem isSystemMap_def :
    IsSystemMap I J f X Y ↔ ContMDiff I J ∞ f ∧ AreRelatedVectorFields I J f X Y := Iff.rfl

@[grind =]
theorem isSystemMap_iff :
    IsSystemMap I J f X Y ↔ ContMDiff I J ∞ f ∧ (∀ x : M, mfderiv I J f x (X x) = Y (f x)) :=
  Iff.rfl

/-- A map of dynamical systems is smooth. -/
theorem IsSystemMap.contMDiff (hf : IsSystemMap I J f X Y) : ContMDiff I J ∞ f := hf.1

/-- A map of dynamical systems is continuous. -/
theorem IsSystemMap.continuous (hf : IsSystemMap I J f X Y) : Continuous f := hf.1.continuous

/-- A map of dynamical systems is differentiable on the manifold. -/
theorem IsSystemMap.mdifferentiable (hf : IsSystemMap I J f X Y) : MDifferentiable I J f :=
  hf.1.mdifferentiable (by simp)

/-- The vector fields of a map of dynamical systems are related along the map. -/
theorem IsSystemMap.areRelatedVectorFields (hf : IsSystemMap I J f X Y) :
    AreRelatedVectorFields I J f X Y := hf.2

/-- The identity map is a map of dynamical systems from `(M, X)` to itself. -/
theorem isSystemMap_id (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    IsSystemMap I I id X X := ⟨contMDiff_id, areRelatedVectorFields_id X⟩

/-- The composition of two maps of dynamical systems is a map of dynamical systems. -/
theorem IsSystemMap.comp (hg : IsSystemMap J K g Y Z) (hf : IsSystemMap I J f X Y) :
    IsSystemMap I K (g ∘ f) X Z :=
  ⟨hg.contMDiff.comp hf.contMDiff,
    hg.areRelatedVectorFields.comp hf.areRelatedVectorFields hf.mdifferentiable hg.mdifferentiable⟩

/-- A map of dynamical systems sends local integral curves to local integral curves. -/
theorem IsSystemMap.map_isMIntegralCurveOn (hf : IsSystemMap I J f X Y)
    {γ : ℝ → M} {s : Set ℝ} (hγ : IsMIntegralCurveOn γ X s) : IsMIntegralCurveOn (f ∘ γ) Y s :=
  hγ.map_of_mfderiv_eq (fun t _ ↦ hf.mdifferentiable (γ t)) (fun t _ ↦ hf.2 (γ t))

/-- A map of dynamical systems sends global integral curves to global integral curves. -/
theorem IsSystemMap.map_isMIntegralCurve (hf : IsSystemMap I J f X Y)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) : IsMIntegralCurve (f ∘ γ) Y := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn] at hγ ⊢
  exact hf.map_isMIntegralCurveOn hγ

end SystemMapAPI

end RelatedVectorFields

/-! ### Bundled continuous-time dynamical systems -/

universe u

/-- A bundled continuous-time dynamical system `(M, X)` consisting of a smooth finite-dimensional
Hausdorff second-countable boundaryless real manifold `M` and a smooth vector field `X` on `M`. -/
structure DynamicalSystem : Type (u + 1) where
  /-- The underlying finite-dimensional real normed model vector space. -/
  ModelSpace : Type u
  /-- Normed additive commutative group structure on `ModelSpace`. -/
  [normedAddCommGroup : NormedAddCommGroup ModelSpace]
  /-- Real normed space structure on `ModelSpace`. -/
  [normedSpace : NormedSpace ℝ ModelSpace]
  /-- Finite-dimensionality of `ModelSpace` over `ℝ`. -/
  [finiteDimensional : FiniteDimensional ℝ ModelSpace]
  /-- The topological model space for charts. -/
  ChartSpace : Type u
  /-- Topology on `ChartSpace`. -/
  [topologicalSpaceChart : TopologicalSpace ChartSpace]
  /-- The model with corners on `ModelSpace` and `ChartSpace`. -/
  model : ModelWithCorners ℝ ModelSpace ChartSpace
  /-- The state-space manifold `M`. -/
  Carrier : Type u
  /-- Manifold topology on `Carrier`. -/
  [topologicalSpace : TopologicalSpace Carrier]
  /-- Smooth charted space structure on `Carrier`. -/
  [chartedSpace : ChartedSpace ChartSpace Carrier]
  /-- Smooth manifold structure on `Carrier`. -/
  [isManifold : IsManifold model ∞ Carrier]
  /-- Boundaryless condition on `Carrier`. -/
  [boundaryless : BoundarylessManifold model Carrier]
  /-- Hausdorff separation on `Carrier`. -/
  [t2Space : T2Space Carrier]
  /-- Second-countability on `Carrier`. -/
  [secondCountable : SecondCountableTopology Carrier]
  /-- The governing smooth vector field `X ∈ 𝔛(M)`. -/
  vectorField :
    let _ := normedAddCommGroup; let _ := normedSpace; let _ := topologicalSpaceChart
    let _ := topologicalSpace; let _ := chartedSpace; let _ := isManifold
    ContMDiffSection model ModelSpace ∞ (TangentSpace model : Carrier → Type u)

namespace DynamicalSystem

/-- Normed additive commutative group instance on `S.ModelSpace`. -/
instance instNormedAddCommGroupModel (S : DynamicalSystem.{u}) :
    NormedAddCommGroup S.ModelSpace := S.normedAddCommGroup

/-- Real normed space instance on `S.ModelSpace`. -/
instance instNormedSpaceModel (S : DynamicalSystem.{u}) :
    NormedSpace ℝ S.ModelSpace := S.normedSpace

/-- Finite-dimensionality instance on `S.ModelSpace`. -/
instance instFiniteDimensionalModel (S : DynamicalSystem.{u}) :
    FiniteDimensional ℝ S.ModelSpace := S.finiteDimensional

/-- Topological space instance on `S.ChartSpace`. -/
instance instTopologicalSpaceChart (S : DynamicalSystem.{u}) :
    TopologicalSpace S.ChartSpace := S.topologicalSpaceChart

/-- Topological space instance on `S.Carrier`. -/
instance instTopologicalSpaceCarrier (S : DynamicalSystem.{u}) :
    TopologicalSpace S.Carrier := S.topologicalSpace

/-- Charted space instance on `S.Carrier`. -/
instance instChartedSpaceCarrier (S : DynamicalSystem.{u}) :
    ChartedSpace S.ChartSpace S.Carrier := S.chartedSpace

/-- Smooth manifold instance on `S.Carrier`. -/
instance instIsManifoldCarrier (S : DynamicalSystem.{u}) :
    IsManifold S.model ∞ S.Carrier := S.isManifold

/-- Boundaryless manifold instance on `S.Carrier`. -/
instance instBoundarylessManifoldCarrier (S : DynamicalSystem.{u}) :
    BoundarylessManifold S.model S.Carrier := S.boundaryless

/-- Hausdorff space instance on `S.Carrier`. -/
instance instT2SpaceCarrier (S : DynamicalSystem.{u}) :
    T2Space S.Carrier := S.t2Space

/-- Second-countable topology instance on `S.Carrier`. -/
instance instSecondCountableTopologyCarrier (S : DynamicalSystem.{u}) :
    SecondCountableTopology S.Carrier := S.secondCountable

/-- Coercion of a dynamical system to its underlying state-space manifold. -/
instance instCoeSort : CoeSort DynamicalSystem.{u} (Type u) := ⟨DynamicalSystem.Carrier⟩

/-- The model space of a finite-dimensional dynamical system is complete. -/
instance instCompleteSpaceModel (S : DynamicalSystem.{u}) : CompleteSpace S.ModelSpace :=
  FiniteDimensional.completeSpace ℝ S.ModelSpace

/-- A morphism of continuous-time dynamical systems `S → T` is a smooth map of underlying
manifolds whose differential intertwines the governing vector fields. -/
structure Hom (S T : DynamicalSystem.{u}) where
  /-- The underlying map of state-space manifolds. -/
  toFun : S.Carrier → T.Carrier
  /-- Smoothness and relatedness of the governing vector fields. -/
  isSystemMap_toFun : IsSystemMap S.model T.model toFun S.vectorField T.vectorField

/-- Coercion of a morphism of dynamical systems to a map of underlying manifolds. -/
instance instDFunLikeHom (S T : DynamicalSystem.{u}) :
    DFunLike (Hom S T) S.Carrier (fun _ ↦ T.Carrier) where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem Hom.ext {S T : DynamicalSystem.{u}} {f g : Hom S T} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem Hom.coe_mk {S T : DynamicalSystem.{u}} (f : S.Carrier → T.Carrier)
    (hf : IsSystemMap S.model T.model f S.vectorField T.vectorField) : ⇑(Hom.mk f hf) = f := rfl

/-- Every morphism of dynamical systems satisfies `IsSystemMap`. -/
theorem Hom.isSystemMap {S T : DynamicalSystem.{u}} (f : Hom S T) :
    IsSystemMap S.model T.model f S.vectorField T.vectorField := f.isSystemMap_toFun

/-- Every morphism of dynamical systems is smooth. -/
theorem Hom.contMDiff {S T : DynamicalSystem.{u}} (f : Hom S T) :
    ContMDiff S.model T.model ∞ (f : S.Carrier → T.Carrier) := f.isSystemMap.contMDiff

/-- Every morphism of dynamical systems is continuous. -/
theorem Hom.continuous {S T : DynamicalSystem.{u}} (f : Hom S T) :
    Continuous (f : S.Carrier → T.Carrier) := f.isSystemMap.continuous

/-- Every morphism of dynamical systems is differentiable. -/
theorem Hom.mdifferentiable {S T : DynamicalSystem.{u}} (f : Hom S T) :
    MDifferentiable S.model T.model (f : S.Carrier → T.Carrier) := f.isSystemMap.mdifferentiable

/-- Every morphism of dynamical systems intertwines the source and target vector fields. -/
theorem Hom.areRelatedVectorFields {S T : DynamicalSystem.{u}} (f : Hom S T) :
    AreRelatedVectorFields S.model T.model f S.vectorField T.vectorField :=
  f.isSystemMap.areRelatedVectorFields

/-- The identity morphism of a continuous-time dynamical system. -/
@[expose] def Hom.id (S : DynamicalSystem.{u}) : Hom S S :=
  ⟨_root_.id, by exact isSystemMap_id S.vectorField⟩

@[simp, grind =]
theorem Hom.id_apply (S : DynamicalSystem.{u}) (x : S.Carrier) : Hom.id S x = x := rfl

/-- Composition of morphisms of continuous-time dynamical systems. -/
@[expose] def Hom.comp {R S T : DynamicalSystem.{u}} (f : Hom R S) (g : Hom S T) : Hom R T :=
  ⟨g ∘ f, by exact g.isSystemMap.comp f.isSystemMap⟩

@[simp, grind =]
theorem Hom.comp_apply {R S T : DynamicalSystem.{u}} (f : Hom R S) (g : Hom S T) (x : R.Carrier) :
    Hom.comp f g x = g (f x) := rfl

/-- Continuous-time dynamical systems and smooth system maps form a category. -/
instance instCategory : CategoryTheory.LargeCategory DynamicalSystem.{u} where
  Hom := Hom
  id := Hom.id
  comp f g := Hom.comp f g
  id_comp _ := Hom.ext fun _ ↦ rfl
  comp_id _ := Hom.ext fun _ ↦ rfl
  assoc _ _ _ := Hom.ext fun _ ↦ rfl

/-- Coercion of categorical morphisms `S ⟶ T` in `DynamicalSystem` to functions. -/
instance instDFunLikeQuiverHom (S T : DynamicalSystem.{u}) :
    DFunLike (S ⟶ T) S.Carrier (fun _ ↦ T.Carrier) := instDFunLikeHom S T

@[simp]
theorem id_apply (S : DynamicalSystem.{u}) (x : S.Carrier) : (𝟙 S : S ⟶ S) x = x := rfl

@[simp]
theorem comp_apply {R S T : DynamicalSystem.{u}} (f : R ⟶ S) (g : S ⟶ T) (x : R.Carrier) :
    (f ≫ g) x = g (f x) := rfl

end DynamicalSystem

/-! ### Extended-real solution intervals and existence and uniqueness of maximal solutions -/

/-- The open real interval `(-δ, ε) = {t : ℝ | -δ < t ∧ t < ε}` with extended-real radii
`δ, ε : EReal`, allowing unbounded rays and `ℝ = (-∞, ∞)` when `δ = ⊤` or `ε = ⊤`. -/
@[expose] def openERealInterval (δ ε : EReal) : Set ℝ :=
  {t : ℝ | -δ < (t : EReal) ∧ (t : EReal) < ε}

theorem openERealInterval_def (δ ε : EReal) :
    openERealInterval δ ε = {t : ℝ | -δ < (t : EReal) ∧ (t : EReal) < ε} := rfl

@[simp, grind =]
theorem mem_openERealInterval {δ ε : EReal} {t : ℝ} :
    t ∈ openERealInterval δ ε ↔ -δ < (t : EReal) ∧ (t : EReal) < ε := Iff.rfl

/-- For finite real radii `δ` and `ε`, `openERealInterval δ ε` is `Set.Ioo (-δ) ε`. -/
@[simp]
theorem openERealInterval_coe (δ ε : ℝ) :
    openERealInterval (δ : EReal) (ε : EReal) = Ioo (-δ) ε := by
  ext t; simp [openERealInterval, ← EReal.coe_neg]

/-- When both radii are `⊤`, `openERealInterval ⊤ ⊤` is all of `ℝ`. -/
@[simp]
theorem openERealInterval_top_top : openERealInterval ⊤ ⊤ = univ := by
  ext t; simp [openERealInterval, EReal.coe_lt_top, EReal.bot_lt_coe]

/-- Zero lies in `openERealInterval δ ε` if and only if both `δ` and `ε` are strictly positive. -/
theorem zero_mem_openERealInterval_iff {δ ε : EReal} :
    (0 : ℝ) ∈ openERealInterval δ ε ↔ 0 < δ ∧ 0 < ε := by
  simp only [mem_openERealInterval, EReal.coe_zero, EReal.neg_lt_zero]

/-- Every `openERealInterval δ ε` is an open subset of `ℝ`. -/
theorem isOpen_openERealInterval (δ ε : EReal) : IsOpen (openERealInterval δ ε) := by
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨ht1, ht2⟩
  obtain ⟨a, ha1, ha2⟩ := EReal.exists_between_coe_real ht1
  obtain ⟨b, hb1, hb2⟩ := EReal.exists_between_coe_real ht2
  refine Filter.mem_of_superset
    (Ioo_mem_nhds (EReal.coe_lt_coe_iff.mp ha2) (EReal.coe_lt_coe_iff.mp hb1)) fun s hs ↦
      ⟨ha1.trans (EReal.coe_lt_coe_iff.mpr hs.1), (EReal.coe_lt_coe_iff.mpr hs.2).trans hb2⟩

/-- When `0 < δ` and `0 < ε`, the endpoints `-δ` and `ε` of `openERealInterval δ ε` are uniquely
determined by the underlying set of real numbers. -/
theorem openERealInterval_inj {δ₁ ε₁ δ₂ ε₂ : EReal}
    (hδ₁ : 0 < δ₁) (hε₁ : 0 < ε₁) (hδ₂ : 0 < δ₂) (hε₂ : 0 < ε₂)
    (heq : openERealInterval δ₁ ε₁ = openERealInterval δ₂ ε₂) : δ₁ = δ₂ ∧ ε₁ = ε₂ := by
  have hε_le : ∀ {δ ε δ' ε' : EReal}, 0 < δ → 0 < ε →
      openERealInterval δ ε ⊆ openERealInterval δ' ε' → ε ≤ ε' := by
    intro δ ε δ' ε' hδ hε hsub; by_contra! hlt
    obtain ⟨t, ht1, ht2⟩ := EReal.exists_between_coe_real (max_lt hε hlt)
    have hneg : -δ < (t : EReal) :=
      (EReal.neg_lt_zero.mpr hδ).trans_le ((le_max_left 0 ε').trans ht1.le)
    exact not_lt_of_ge ((le_max_right (0 : EReal) ε').trans ht1.le) (hsub ⟨hneg, ht2⟩).2
  have hδ_le : ∀ {δ ε δ' ε' : EReal}, 0 < δ → 0 < ε →
      openERealInterval δ ε ⊆ openERealInterval δ' ε' → δ ≤ δ' := by
    intro δ ε δ' ε' hδ hε hsub; by_contra! hlt
    obtain ⟨t, ht1, ht2⟩ := EReal.exists_between_coe_real
      (lt_min (EReal.neg_lt_zero.mpr hδ) (EReal.neg_lt_neg_iff.mpr hlt))
    have hmem := hsub ⟨ht1, (ht2.le.trans (min_le_left 0 (-δ'))).trans_lt hε⟩
    exact not_lt_of_ge (ht2.le.trans (min_le_right 0 (-δ'))) hmem.1
  exact ⟨le_antisymm (hδ_le hδ₁ hε₁ heq.subset) (hδ_le hδ₂ hε₂ heq.symm.subset),
    le_antisymm (hε_le hδ₁ hε₁ heq.subset) (hε_le hδ₂ hε₂ heq.symm.subset)⟩

section MaximalEndpoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The negative-time radius `δ ∈ [-∞, ∞]` of the maximal integral curve interval `(-δ, ε)`
of `X` starting at `x₀`. -/
@[expose] noncomputable def maximalNegEndpoint (X : (x : M) → TangentSpace I x) (x₀ : M) : EReal :=
  sSup ((fun t : ℝ ↦ ((-t : ℝ) : EReal)) '' maximalIntegralCurveInterval X x₀)

/-- The positive-time radius `ε ∈ [-∞, ∞]` of the maximal integral curve interval `(-δ, ε)`
of `X` starting at `x₀`. -/
@[expose] noncomputable def maximalPosEndpoint (X : (x : M) → TangentSpace I x) (x₀ : M) : EReal :=
  sSup ((fun t : ℝ ↦ (t : EReal)) '' maximalIntegralCurveInterval X x₀)

theorem maximalNegEndpoint_def (X : (x : M) → TangentSpace I x) (x₀ : M) :
    maximalNegEndpoint X x₀ =
      sSup ((fun t : ℝ ↦ ((-t : ℝ) : EReal)) '' maximalIntegralCurveInterval X x₀) := rfl

theorem maximalPosEndpoint_def (X : (x : M) → TangentSpace I x) (x₀ : M) :
    maximalPosEndpoint X x₀ =
      sSup ((fun t : ℝ ↦ (t : EReal)) '' maximalIntegralCurveInterval X x₀) := rfl

/-- A curve `φ : ℝ → M` on `(-δ, ε)` (`δ, ε : EReal`) is a maximal solution of `X` with initial
condition `x₀` if `0 < δ`, `0 < ε`, `φ 0 = x₀`, `φ` is an integral curve of `X` on `(-δ, ε)`,
and no strictly larger `openERealInterval δ' ε' ⊃ openERealInterval δ ε` supports an integral
curve `ψ` of `X` with `ψ 0 = x₀`. -/
def IsMaximalSolutionInterval (X : (x : M) → TangentSpace I x) (x₀ : M) (δ ε : EReal)
    (φ : ℝ → M) : Prop :=
  0 < δ ∧ 0 < ε ∧ φ 0 = x₀ ∧ IsMIntegralCurveOn φ X (openERealInterval δ ε) ∧
    ¬ ∃ (δ' ε' : EReal) (ψ : ℝ → M), openERealInterval δ ε ⊂ openERealInterval δ' ε' ∧
      ψ 0 = x₀ ∧ IsMIntegralCurveOn ψ X (openERealInterval δ' ε')

theorem isMaximalSolutionInterval_def (X : (x : M) → TangentSpace I x) (x₀ : M) (δ ε : EReal)
    (φ : ℝ → M) : IsMaximalSolutionInterval X x₀ δ ε φ ↔
      0 < δ ∧ 0 < ε ∧ φ 0 = x₀ ∧ IsMIntegralCurveOn φ X (openERealInterval δ ε) ∧
        ¬ ∃ (δ' ε' : EReal) (ψ : ℝ → M), openERealInterval δ ε ⊂ openERealInterval δ' ε' ∧
          ψ 0 = x₀ ∧ IsMIntegralCurveOn ψ X (openERealInterval δ' ε') := Iff.rfl

end MaximalEndpoints

section ExistenceAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma contMDiff_one_of_section (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) := X.contMDiff.of_le (by simp)

variable [BoundarylessManifold I M]

/-- Smoothness of any integral curve of a smooth vector field on an open set of times. -/
theorem contMDiffOn_of_isMIntegralCurveOn_open
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s) (hγ : IsMIntegralCurveOn γ X s) : CMDiff[s] ∞ γ := by
  intro t₀ ht₀; rw [contMDiffWithinAt_iff_nat]; intro n _
  exact (TauCeti.Manifold.contMDiffOn_succ_of_isMIntegralCurveOn n hs.uniqueDiffOn hγ
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    (fun _ _ ↦ (X.contMDiff.of_le (by exact_mod_cast le_top)).contMDiffAt) t₀ ht₀).of_le
      (Nat.cast_le.mpr (Nat.le_succ n))

/-- Smoothness of `maximalIntegralCurve X x₀` on its maximal interval of existence. -/
theorem contMDiffOn_maximalIntegralCurve_self [T2Space M]
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (x₀ : M) :
    CMDiff[maximalIntegralCurveInterval X x₀] ∞ (maximalIntegralCurve X x₀) :=
  contMDiffOn_of_isMIntegralCurveOn_open X isOpen_maximalIntegralCurveInterval
    (isMIntegralCurveOn_maximalIntegralCurve (contMDiff_one_of_section X))

variable [CompleteSpace E]

/-- Local existence of a smooth integral curve on a finite open interval `(-δ, ε)` around `0` for
any smooth vector field on a boundaryless manifold over a complete model space. -/
theorem exists_local_smooth_solution (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x₀ : M) :
    ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ φ : ℝ → M,
      CMDiff[Ioo (-δ) ε] ∞ φ ∧ φ 0 = x₀ ∧ IsMIntegralCurveOn φ X (Ioo (-δ) ε) := by
  obtain ⟨φ, hφ0, hφ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (0 : ℝ)
    (contMDiff_one_of_section X).contMDiffAt (x₀ := x₀)
  obtain ⟨ε, hε, hφε⟩ := isMIntegralCurveAt_iff'.mp hφ
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hφε
  exact ⟨ε, hε, ε, hε, φ, contMDiffOn_of_isMIntegralCurveOn_open X isOpen_Ioo hφε, hφ0, hφε⟩

/-- The negative-time endpoint `maximalNegEndpoint X x₀` of a smooth vector field is strictly
positive. -/
theorem maximalNegEndpoint_pos (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x₀ : M) : 0 < maximalNegEndpoint X x₀ := by
  have h0 := zero_mem_maximalIntegralCurveInterval (contMDiff_one_of_section X).contMDiffAt
    (x := x₀)
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_maximalIntegralCurveInterval (v := X) (x := x₀)) 0 h0
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  exact (EReal.coe_pos.mpr (by linarith : (0 : ℝ) < ε / 2)).trans_le
    (le_sSup ⟨-(ε / 2), hball ⟨by linarith, by linarith⟩, by simp⟩)

/-- The positive-time endpoint `maximalPosEndpoint X x₀` of a smooth vector field is strictly
positive. -/
theorem maximalPosEndpoint_pos (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x₀ : M) : 0 < maximalPosEndpoint X x₀ := by
  have h0 := zero_mem_maximalIntegralCurveInterval (contMDiff_one_of_section X).contMDiffAt
    (x := x₀)
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_maximalIntegralCurveInterval (v := X) (x := x₀)) 0 h0
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  exact (EReal.coe_pos.mpr (by linarith : (0 : ℝ) < ε / 2)).trans_le
    (le_sSup ⟨ε / 2, hball ⟨by linarith, by linarith⟩, rfl⟩)

/-- The maximal integral curve interval of a smooth vector field `X` starting at `x₀` is the open
extended-real interval `(-maximalNegEndpoint X x₀, maximalPosEndpoint X x₀)`. -/
theorem maximalIntegralCurveInterval_eq_openERealInterval
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (x₀ : M) :
    maximalIntegralCurveInterval X x₀ =
      openERealInterval (maximalNegEndpoint X x₀) (maximalPosEndpoint X x₀) := by
  have h0 : (0 : ℝ) ∈ maximalIntegralCurveInterval X x₀ :=
    zero_mem_maximalIntegralCurveInterval (contMDiff_one_of_section X).contMDiffAt
  ext t; constructor
  · intro ht
    obtain ⟨r, hr, hsub⟩ :=
      Metric.isOpen_iff.mp (isOpen_maximalIntegralCurveInterval (v := X) (x := x₀)) t ht
    rw [Real.ball_eq_Ioo] at hsub
    have htl : t - r / 2 ∈ maximalIntegralCurveInterval X x₀ := hsub ⟨by linarith, by linarith⟩
    have htr : t + r / 2 ∈ maximalIntegralCurveInterval X x₀ := hsub ⟨by linarith, by linarith⟩
    refine ⟨?_, (EReal.coe_lt_coe_iff.mpr (by linarith : t < t + r / 2)).trans_le
      (le_sSup ⟨t + r / 2, htr, rfl⟩)⟩
    rw [EReal.neg_lt_comm, ← EReal.coe_neg]
    exact (EReal.coe_lt_coe_iff.mpr (by linarith : -t < -(t - r / 2))).trans_le
      (le_sSup ⟨t - r / 2, htl, rfl⟩)
  · rintro ⟨ht_neg, ht_pos⟩
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [maximalPosEndpoint, lt_sSup_iff] at ht_pos
      obtain ⟨_, ⟨s, hs, rfl⟩, hts⟩ := ht_pos
      exact ordConnected_maximalIntegralCurveInterval.out h0 hs
        ⟨ht0, (EReal.coe_lt_coe_iff.mp hts).le⟩
    · rw [EReal.neg_lt_comm, ← EReal.coe_neg, maximalNegEndpoint, lt_sSup_iff] at ht_neg
      obtain ⟨_, ⟨s, hs, rfl⟩, hts⟩ := ht_neg
      exact ordConnected_maximalIntegralCurveInterval.out hs h0
        ⟨(by linarith [EReal.coe_lt_coe_iff.mp hts] : s < t).le, ht0.le⟩

variable [T2Space M]

/-- Every integral curve on an open extended-real interval containing `0` is contained in the
maximal integral curve interval and agrees with `maximalIntegralCurve` there. -/
theorem subset_and_eqOn_maximalIntegralCurve_of_openERealInterval
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) {x₀ : M} {δ' ε' : EReal}
    {γ : ℝ → M} (hδ' : 0 < δ') (hε' : 0 < ε') (hγ0 : γ 0 = x₀)
    (hγ : IsMIntegralCurveOn γ X (openERealInterval δ' ε')) :
    openERealInterval δ' ε' ⊆
        openERealInterval (maximalNegEndpoint X x₀) (maximalPosEndpoint X x₀) ∧
      EqOn γ (maximalIntegralCurve X x₀) (openERealInterval δ' ε') := by
  have hv := contMDiff_one_of_section X
  rw [← maximalIntegralCurveInterval_eq_openERealInterval X x₀]
  have hpt : ∀ t ∈ openERealInterval δ' ε',
      t ∈ maximalIntegralCurveInterval X x₀ ∧ γ t = maximalIntegralCurve X x₀ t := by
    intro t ⟨ht1, ht2⟩
    obtain ⟨a, ha1, ha2⟩ := EReal.exists_between_coe_real
      (lt_min (EReal.neg_lt_zero.mpr hδ') ht1)
    obtain ⟨b, hb1, hb2⟩ := EReal.exists_between_coe_real (max_lt hε' ht2)
    have ha0 : a < 0 := EReal.coe_lt_coe_iff.mp (ha2.trans_le (min_le_left 0 (t : EReal)))
    have hat : a < t := EReal.coe_lt_coe_iff.mp (ha2.trans_le (min_le_right 0 (t : EReal)))
    have h0b : 0 < b :=
      EReal.coe_lt_coe_iff.mp ((le_max_left (0 : EReal) (t : EReal)).trans_lt hb1)
    have htb : t < b :=
      EReal.coe_lt_coe_iff.mp ((le_max_right (0 : EReal) (t : EReal)).trans_lt hb1)
    have hγ_ab : IsMIntegralCurveOn γ X (Ioo a b) := hγ.mono fun s hs ↦
      ⟨ha1.trans (EReal.coe_lt_coe_iff.mpr hs.1), (EReal.coe_lt_coe_iff.mpr hs.2).trans hb2⟩
    exact ⟨hγ_ab.subset_maximalIntegralCurveInterval ⟨ha0, h0b⟩ hγ0 ⟨hat, htb⟩,
      (hγ_ab.eqOn_maximalIntegralCurve hv ⟨ha0, h0b⟩ hγ0 ⟨hat, htb⟩).symm⟩
  exact ⟨fun t ht ↦ (hpt t ht).1, fun t ht ↦ (hpt t ht).2⟩

/-- The maximal integral curve on `(-maximalNegEndpoint X x₀, maximalPosEndpoint X x₀)` satisfies
`IsMaximalSolutionInterval`. -/
theorem isMaximalSolutionInterval_maximalIntegralCurve
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (x₀ : M) :
    IsMaximalSolutionInterval X x₀ (maximalNegEndpoint X x₀) (maximalPosEndpoint X x₀)
      (maximalIntegralCurve X x₀) := by
  have hδ := maximalNegEndpoint_pos X x₀
  have hε := maximalPosEndpoint_pos X x₀
  have heq := maximalIntegralCurveInterval_eq_openERealInterval X x₀
  refine ⟨hδ, hε, maximalIntegralCurve_zero,
    heq ▸ isMIntegralCurveOn_maximalIntegralCurve (contMDiff_one_of_section X), ?_⟩
  rintro ⟨δ', ε', ψ, hssub, hψ0, hψ⟩
  obtain ⟨hδ', hε'⟩ := zero_mem_openERealInterval_iff.mp
    (hssub.1 (zero_mem_openERealInterval_iff.mpr ⟨hδ, hε⟩))
  exact hssub.2 (subset_and_eqOn_maximalIntegralCurve_of_openERealInterval X hδ' hε' hψ0 hψ).1

/-- Existence and uniqueness of maximal smooth solutions for a smooth vector field `X` on a
Hausdorff boundaryless manifold over a complete real normed space: there exist unique extended-real
radii `δ, ε > 0` admitting a maximal solution on `(-δ, ε)` through `x₀`, realized smoothly by
`maximalIntegralCurve X x₀`, and every integral curve `γ` on `(-δ', ε')` (`δ', ε' > 0`) with
`γ 0 = x₀` satisfies `(-δ', ε') ⊆ (-δ, ε)` and agrees with `maximalIntegralCurve X x₀` on
`(-δ', ε')`. -/
theorem existsUnique_maximal_solution (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x₀ : M) :
    0 < maximalNegEndpoint X x₀ ∧ 0 < maximalPosEndpoint X x₀ ∧
      CMDiff[openERealInterval (maximalNegEndpoint X x₀) (maximalPosEndpoint X x₀)] ∞
        (maximalIntegralCurve X x₀) ∧
      maximalIntegralCurve X x₀ 0 = x₀ ∧
      IsMaximalSolutionInterval X x₀ (maximalNegEndpoint X x₀) (maximalPosEndpoint X x₀)
        (maximalIntegralCurve X x₀) ∧
      (∀ (δ₁ ε₁ : EReal) (ψ : ℝ → M), IsMaximalSolutionInterval X x₀ δ₁ ε₁ ψ →
        δ₁ = maximalNegEndpoint X x₀ ∧ ε₁ = maximalPosEndpoint X x₀ ∧
          EqOn ψ (maximalIntegralCurve X x₀)
            (openERealInterval (maximalNegEndpoint X x₀) (maximalPosEndpoint X x₀))) ∧
      (∀ (δ' ε' : ℝ), 0 < δ' → 0 < ε' → ∀ γ : ℝ → M,
        γ 0 = x₀ → IsMIntegralCurveOn γ X (Ioo (-δ') ε') →
          Ioo (-δ') ε' ⊆ openERealInterval (maximalNegEndpoint X x₀) (maximalPosEndpoint X x₀) ∧
            EqOn γ (maximalIntegralCurve X x₀) (Ioo (-δ') ε')) := by
  have hδ := maximalNegEndpoint_pos X x₀
  have hε := maximalPosEndpoint_pos X x₀
  have heq := maximalIntegralCurveInterval_eq_openERealInterval X x₀
  refine ⟨hδ, hε, heq ▸ contMDiffOn_maximalIntegralCurve_self X x₀, maximalIntegralCurve_zero,
    isMaximalSolutionInterval_maximalIntegralCurve X x₀, ?_, ?_⟩
  · rintro δ₁ ε₁ ψ ⟨hδ₁, hε₁, hψ0, hψ, hnoext⟩
    obtain ⟨hsub, heqOn⟩ :=
      subset_and_eqOn_maximalIntegralCurve_of_openERealInterval X hδ₁ hε₁ hψ0 hψ
    have hint_eq : openERealInterval δ₁ ε₁ =
        openERealInterval (maximalNegEndpoint X x₀) (maximalPosEndpoint X x₀) := by
      by_contra hne
      exact hnoext ⟨maximalNegEndpoint X x₀, maximalPosEndpoint X x₀, maximalIntegralCurve X x₀,
        ⟨hsub, fun hsup ↦ hne (Subset.antisymm hsub hsup)⟩, maximalIntegralCurve_zero,
        heq ▸ isMIntegralCurveOn_maximalIntegralCurve (contMDiff_one_of_section X)⟩
    obtain ⟨rfl, rfl⟩ := openERealInterval_inj hδ₁ hε₁ hδ hε hint_eq
    exact ⟨rfl, rfl, heqOn⟩
  · intro δ' ε' hδ' hε' γ hγ0 hγ
    rw [← openERealInterval_coe] at hγ ⊢
    exact subset_and_eqOn_maximalIntegralCurve_of_openERealInterval X
      (EReal.coe_pos.mpr hδ') (EReal.coe_pos.mpr hε') hγ0 hγ

end ExistenceAndUniqueness

/-- For the zero smooth vector field on `ℝ` at `x₀ = 0`, no finite real pair `δ, ε > 0` can bound
the domain `(-δ', ε')` of every smooth integral curve `γ` passing through `0`: the constant curve
`0` is an integral curve on `(-(δ + 1), ε + 1)`. -/
theorem not_exists_real_maximal_interval_zero :
    ¬ ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ δ' > (0 : ℝ), ∀ ε' > (0 : ℝ), ∀ γ : ℝ → ℝ, γ 0 = 0 →
      IsMIntegralCurveOn γ
        (0 : ContMDiffSection 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type)) (Ioo (-δ') ε') →
      Ioo (-δ') ε' ⊆ Ioo (-δ) ε := by
  rintro ⟨δ, hδ, ε, hε, hmax⟩
  have hγ : IsMIntegralCurveOn (fun _ : ℝ ↦ (0 : ℝ))
      (0 : ContMDiffSection 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type))
      (Ioo (-(δ + 1)) (ε + 1)) :=
    (isMIntegralCurve_const (x := (0 : ℝ)) rfl).isMIntegralCurveOn _
  have hsub := hmax (δ + 1) (by linarith) (ε + 1) (by linarith) (fun _ ↦ 0) rfl hγ
  have hmem : ε + 1 / 2 ∈ Ioo (-(δ + 1)) (ε + 1) := ⟨by linarith, by linarith⟩
  linarith [(hsub hmem).2]

/-! ### Integral curves as maps of dynamical systems -/

/-- The constant unit vector field `d/dt` on `ℝ`, sending every `t : ℝ` to `1 ∈ T_t ℝ`. -/
@[expose] def unitTimeVectorField :
    ContMDiffSection 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) where
  toFun _ := (1 : ℝ)
  contMDiff_toFun := by
    exact contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const

@[simp, grind =]
theorem unitTimeVectorField_apply (t : ℝ) : unitTimeVectorField t = (1 : ℝ) := rfl

/-- The unit vector field `d/dt` on `ℝ` is complete: for every `t₀ : ℝ`, `t ↦ t + t₀` is a global
integral curve starting at `t₀`. -/
theorem isCompleteVectorField_unitTimeVectorField :
    TauCeti.IsCompleteVectorField unitTimeVectorField :=
  TauCeti.isCompleteVectorField_of_forall_exists_isMIntegralCurve fun t₀ ↦
    ⟨fun t ↦ t + t₀, zero_add t₀, by
      rw [isMIntegralCurve_iff_isMIntegralCurveOn, TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn]
      intro t _
      change HasDerivWithinAt (fun s : ℝ ↦ s + t₀) (1 : ℝ) univ t
      simpa only [id_eq] using ((hasDerivAt_id t).add_const t₀).hasDerivWithinAt⟩

/-- The open interval `(a, b) ⊆ ℝ` viewed as an open submanifold `Opens ℝ`. -/
@[expose] def openIntervalManifold (a b : ℝ) : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩

@[simp]
theorem coe_openIntervalManifold (a b : ℝ) : (openIntervalManifold a b : Set ℝ) = Ioo a b := rfl

/-- The constant unit vector field `d/dt` restricted to the open submanifold `(a, b) ⊆ ℝ`. -/
noncomputable def intervalUnitVectorField (a b : ℝ) :
    ContMDiffSection 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ) : openIntervalManifold a b → Type) where
  toFun t := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t).symm (unitTimeVectorField t)
  contMDiff_toFun := by
    intro t₀
    rw [Bundle.contMDiffAt_section_iff]
    have hsec : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun x : ℝ ↦ TotalSpace.mk' ℝ x (unitTimeVectorField x)) (t₀ : ℝ) :=
      unitTimeVectorField.contMDiff.contMDiffAt
    have hcomp := hsec.comp t₀
      (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (U := openIntervalManifold a b)).contMDiffAt
    rw [Bundle.contMDiffAt_totalSpace_iff] at hcomp
    apply hcomp.2.congr_of_eventuallyEq
    filter_upwards [
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : openIntervalManifold a b → Type)
        t₀).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt ℝ
          (TangentSpace 𝓘(ℝ, ℝ) : openIntervalManifold a b → Type) t₀),
      continuousAt_subtype_val.eventually
        ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) (t₀ : ℝ)).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) (t₀ : ℝ))),
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℝ, ℝ)) t₀] with y hyU hyM hsymm
    let eU := trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : openIntervalManifold a b → Type) t₀
    let eM := trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) (t₀ : ℝ)
    set v : TangentSpace 𝓘(ℝ, ℝ) y :=
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) y).symm (unitTimeVectorField y)
    have hz : eU.symmL ℝ y (eU.continuousLinearMapAt ℝ y v) = v :=
      eU.symmL_continuousLinearMapAt hyU v
    have happ := hsymm (eU.continuousLinearMapAt ℝ y v)
    change TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) y
        (eU.symmL ℝ y (eU.continuousLinearMapAt ℝ y v)) =
      eM.symmL ℝ (y : ℝ) (eU.continuousLinearMapAt ℝ y v) at happ
    rw [hz, ContinuousLinearEquiv.apply_symm_apply] at happ
    have h2 := congrArg (eM.continuousLinearMapAt ℝ (y : ℝ)) happ
    rw [eM.continuousLinearMapAt_symmL hyM,
      eM.continuousLinearMapAt_apply_of_mem (R := ℝ) hyM,
      eU.continuousLinearMapAt_apply_of_mem (R := ℝ) hyU] at h2
    exact h2.symm

/-- Evaluating `intervalUnitVectorField a b` through `tangentSpaceOpenEquiv` yields `1`. -/
theorem intervalUnitVectorField_apply (a b : ℝ) (t : openIntervalManifold a b) :
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t (intervalUnitVectorField a b t) =
      (1 : ℝ) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

section IntegralCurveAsSystemMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- Equivalence between local integral curves on `(a, b)` and maps of dynamical systems
`((a, b), d/dt) → (M, X)`. -/
theorem isMIntegralCurveOn_Ioo_iff_isSystemMap
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (a b : ℝ) (φ : ℝ → M) :
    IsMIntegralCurveOn φ X (Ioo a b) ↔
      IsSystemMap 𝓘(ℝ, ℝ) I (φ ∘ Subtype.val) (intervalUnitVectorField a b) X := by
  constructor
  · intro hφ
    have hsmooth_on : CMDiff[Ioo a b] ∞ φ :=
      contMDiffOn_of_isMIntegralCurveOn_open X isOpen_Ioo hφ
    have hsmooth_sub : CMDiff ∞ (φ ∘ (Subtype.val : openIntervalManifold a b → ℝ)) := fun t ↦
      contMDiffAt_subtype_iff.mpr ((hsmooth_on t.1 t.2).contMDiffAt (Ioo_mem_nhds t.2.1 t.2.2))
    refine ⟨hsmooth_sub, fun t ↦ ?_⟩
    have hAt : IsMIntegralCurveAt φ X (t : ℝ) :=
      hφ.isMIntegralCurveAt (Ioo_mem_nhds t.2.1 t.2.2)
    have hvel : TauCeti.Manifold.curveVelocity I φ t = X (φ t) := by
      rw [← TauCeti.Manifold.curveVelocityWithin_univ]
      exact TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
        (IsMIntegralCurveAt.hasMFDerivAt hAt).hasMFDerivWithinAt uniqueDiffWithinAt_univ
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I φ (t : ℝ) :=
      ((hsmooth_on t.1 t.2).contMDiffAt (Ioo_mem_nhds t.2.1 t.2.2)).mdifferentiableAt (by simp)
    rw [mfderiv_comp t hmd (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe, intervalUnitVectorField_apply,
      ← TauCeti.Manifold.curveVelocity_apply]
    exact hvel
  · rintro ⟨hsmooth, hrel⟩
    rw [isMIntegralCurveOn_iff_isMIntegralCurveAt isOpen_Ioo]
    intro t ht
    refine Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ ?_
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I φ s :=
      (contMDiffAt_subtype_iff.mp (hsmooth (⟨s, hs⟩ : openIntervalManifold a b))).mdifferentiableAt
        (by simp)
    have hder := TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd
    have hs_eq := hrel ⟨s, hs⟩
    rw [mfderiv_comp (⟨s, hs⟩ : openIntervalManifold a b) hmd
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe, intervalUnitVectorField_apply] at hs_eq
    have hvel : TauCeti.Manifold.curveVelocity I φ s = X (φ s) := by
      rw [TauCeti.Manifold.curveVelocity_apply]
      exact hs_eq
    rwa [hvel] at hder

/-- Specialization of `isMIntegralCurveOn_Ioo_iff_isSystemMap` to symmetric intervals `(-ε, ε)`. -/
theorem isMIntegralCurveOn_symmIoo_iff_isSystemMap
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (ε : ℝ) (φ : ℝ → M) :
    IsMIntegralCurveOn φ X (Ioo (-ε) ε) ↔
      IsSystemMap 𝓘(ℝ, ℝ) I (φ ∘ Subtype.val) (intervalUnitVectorField (-ε) ε) X :=
  isMIntegralCurveOn_Ioo_iff_isSystemMap X (-ε) ε φ

/-- Equivalence between global integral curves `φ : ℝ → M` and maps of dynamical systems
`(ℝ, d/dt) → (M, X)`. -/
theorem isMIntegralCurve_iff_isSystemMap
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (φ : ℝ → M) :
    IsMIntegralCurve φ X ↔ IsSystemMap 𝓘(ℝ, ℝ) I φ unitTimeVectorField X := by
  constructor
  · intro hφ
    refine ⟨TauCeti.Manifold.contMDiff_of_isMIntegralCurve hφ X.contMDiff, fun t ↦ ?_⟩
    have harg : (unitTimeVectorField t : TangentSpace 𝓘(ℝ, ℝ) t) = (1 : ℝ) := rfl
    rw [harg, ← TauCeti.Manifold.curveVelocity_apply, ← TauCeti.Manifold.curveVelocityWithin_univ]
    exact TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (hφ t).hasMFDerivWithinAt uniqueDiffWithinAt_univ
  · rintro ⟨hsmooth, hrel⟩ t
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I φ t :=
      (hsmooth t).mdifferentiableAt (by simp)
    have hder := TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd
    have harg : (unitTimeVectorField t : TangentSpace 𝓘(ℝ, ℝ) t) = (1 : ℝ) := rfl
    have hvel : TauCeti.Manifold.curveVelocity I φ t = X (φ t) := by
      rw [TauCeti.Manifold.curveVelocity_apply, ← harg]
      exact hrel t
    rwa [hvel] at hder

end IntegralCurveAsSystemMap

/-! ### Category of complete dynamical systems, integral curve space, and solution map -/

/-- A complete continuous-time dynamical system `(M, X)` is a smooth dynamical system whose
governing vector field `X` is complete (every initial state admits a global integral curve defined
for all `t ∈ ℝ`). -/
structure CompleteDynamicalSystem : Type (u + 1) extends DynamicalSystem.{u} where
  /-- Completeness of the governing vector field. -/
  complete : TauCeti.IsCompleteVectorField vectorField

namespace CompleteDynamicalSystem

/-- Coercion of a complete dynamical system to its underlying state-space manifold. -/
instance instCoeSort : CoeSort CompleteDynamicalSystem.{u} (Type u) := ⟨fun S ↦ S.Carrier⟩

/-- Morphisms in the category `DySys` of complete continuous-time dynamical systems are smooth
system maps between the underlying dynamical systems. -/
structure Hom (S T : CompleteDynamicalSystem.{u}) where
  /-- The underlying map of state-space manifolds. -/
  toFun : S.Carrier → T.Carrier
  /-- Smoothness and relatedness of the governing vector fields. -/
  isSystemMap_toFun : IsSystemMap S.model T.model toFun S.vectorField T.vectorField

/-- Coercion of a morphism of complete dynamical systems to a map of underlying manifolds. -/
instance instDFunLikeHom (S T : CompleteDynamicalSystem.{u}) :
    DFunLike (Hom S T) S.Carrier (fun _ ↦ T.Carrier) where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem Hom.ext {S T : CompleteDynamicalSystem.{u}} {f g : Hom S T} (h : ∀ x, f x = g x) :
    f = g := DFunLike.ext f g h

@[simp, grind =]
theorem Hom.coe_mk {S T : CompleteDynamicalSystem.{u}} (f : S.Carrier → T.Carrier)
    (hf : IsSystemMap S.model T.model f S.vectorField T.vectorField) : ⇑(Hom.mk f hf) = f := rfl

/-- Every morphism of complete dynamical systems satisfies `IsSystemMap`. -/
theorem Hom.isSystemMap {S T : CompleteDynamicalSystem.{u}} (f : Hom S T) :
    IsSystemMap S.model T.model f S.vectorField T.vectorField := f.isSystemMap_toFun

/-- Every morphism of complete dynamical systems is smooth. -/
theorem Hom.contMDiff {S T : CompleteDynamicalSystem.{u}} (f : Hom S T) :
    ContMDiff S.model T.model ∞ (f : S.Carrier → T.Carrier) := f.isSystemMap.contMDiff

/-- Every morphism of complete dynamical systems is continuous. -/
theorem Hom.continuous {S T : CompleteDynamicalSystem.{u}} (f : Hom S T) :
    Continuous (f : S.Carrier → T.Carrier) := f.isSystemMap.continuous

/-- Every morphism of complete dynamical systems is differentiable. -/
theorem Hom.mdifferentiable {S T : CompleteDynamicalSystem.{u}} (f : Hom S T) :
    MDifferentiable S.model T.model (f : S.Carrier → T.Carrier) := f.isSystemMap.mdifferentiable

/-- Every morphism of complete dynamical systems intertwines the source and target vector fields. -/
theorem Hom.areRelatedVectorFields {S T : CompleteDynamicalSystem.{u}} (f : Hom S T) :
    AreRelatedVectorFields S.model T.model f S.vectorField T.vectorField :=
  f.isSystemMap.areRelatedVectorFields

/-- Forgetful conversion of a morphism of complete dynamical systems to a morphism of dynamical
systems. -/
@[expose] def Hom.toDynamicalSystemHom {S T : CompleteDynamicalSystem.{u}} (f : Hom S T) :
    DynamicalSystem.Hom S.toDynamicalSystem T.toDynamicalSystem :=
  ⟨f.toFun, by exact f.isSystemMap_toFun⟩

@[simp]
theorem Hom.coe_toDynamicalSystemHom {S T : CompleteDynamicalSystem.{u}} (f : Hom S T) :
    ⇑f.toDynamicalSystemHom = ⇑f := rfl

/-- The identity morphism of a complete continuous-time dynamical system. -/
@[expose] def Hom.id (S : CompleteDynamicalSystem.{u}) : Hom S S :=
  ⟨_root_.id, by exact isSystemMap_id S.vectorField⟩

@[simp, grind =]
theorem Hom.id_apply (S : CompleteDynamicalSystem.{u}) (x : S.Carrier) : Hom.id S x = x := rfl

/-- Composition of morphisms of complete continuous-time dynamical systems. -/
@[expose] def Hom.comp {R S T : CompleteDynamicalSystem.{u}} (f : Hom R S) (g : Hom S T) :
    Hom R T :=
  ⟨g ∘ f, by exact g.isSystemMap.comp f.isSystemMap⟩

@[simp, grind =]
theorem Hom.comp_apply {R S T : CompleteDynamicalSystem.{u}} (f : Hom R S) (g : Hom S T)
    (x : R.Carrier) : Hom.comp f g x = g (f x) := rfl

/-- Complete continuous-time dynamical systems and smooth system maps form the category `DySys`. -/
instance instCategory : CategoryTheory.LargeCategory CompleteDynamicalSystem.{u} where
  Hom := Hom
  id := Hom.id
  comp f g := Hom.comp f g
  id_comp _ := Hom.ext fun _ ↦ rfl
  comp_id _ := Hom.ext fun _ ↦ rfl
  assoc _ _ _ := Hom.ext fun _ ↦ rfl

/-- Coercion of categorical morphisms `S ⟶ T` in `CompleteDynamicalSystem` to functions. -/
instance instDFunLikeQuiverHom (S T : CompleteDynamicalSystem.{u}) :
    DFunLike (S ⟶ T) S.Carrier (fun _ ↦ T.Carrier) := instDFunLikeHom S T

@[simp]
theorem id_apply (S : CompleteDynamicalSystem.{u}) (x : S.Carrier) : (𝟙 S : S ⟶ S) x = x := rfl

@[simp]
theorem comp_apply {R S T : CompleteDynamicalSystem.{u}} (f : R ⟶ S) (g : S ⟶ T) (x : R.Carrier) :
    (f ≫ g) x = g (f x) := rfl

end CompleteDynamicalSystem

/-- The canonical complete continuous-time dynamical system `(ℝ, d/dt)` with constant unit vector
field. -/
@[expose] noncomputable def realTimeCompleteSystem : CompleteDynamicalSystem.{0} where
  ModelSpace := ℝ
  ChartSpace := ℝ
  model := 𝓘(ℝ, ℝ)
  Carrier := ℝ
  vectorField := unitTimeVectorField
  complete := by exact isCompleteVectorField_unitTimeVectorField

theorem realTimeCompleteSystem_carrier : realTimeCompleteSystem.Carrier = ℝ := rfl

theorem realTimeCompleteSystem_vectorField :
    realTimeCompleteSystem.vectorField = unitTimeVectorField := rfl

section IntegralCurveSpaceAndSolutionMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The space `𝓜_X` of global integral curves `γ : ℝ → M` of a smooth vector field `X`. -/
structure IntegralCurveSpace (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) where
  /-- Underlying trajectory `ℝ → M`. -/
  toFun : ℝ → M
  /-- Proof that `toFun` is a global integral curve of `X`. -/
  isMIntegralCurve_toFun : IsMIntegralCurve toFun X

namespace IntegralCurveSpace

variable {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)}

/-- Coercion of an element of `IntegralCurveSpace X` to a trajectory `ℝ → M`. -/
instance instDFunLike : DFunLike (IntegralCurveSpace X) ℝ (fun _ ↦ M) where
  coe := IntegralCurveSpace.toFun
  coe_injective γ η h := by cases γ; cases η; congr

@[ext]
theorem ext {γ η : IntegralCurveSpace X} (h : ∀ t, γ t = η t) : γ = η := DFunLike.ext γ η h

@[simp, grind =]
theorem coe_mk (φ : ℝ → M) (hφ : IsMIntegralCurve φ X) : ⇑(IntegralCurveSpace.mk φ hφ) = φ := rfl

/-- Every element of `IntegralCurveSpace X` is a global integral curve of `X`. -/
theorem isMIntegralCurve (γ : IntegralCurveSpace X) : IsMIntegralCurve γ X :=
  γ.isMIntegralCurve_toFun

/-- Every element of `IntegralCurveSpace X` is continuous. -/
theorem continuous (γ : IntegralCurveSpace X) : Continuous (γ : ℝ → M) :=
  γ.isMIntegralCurve.continuous

/-- Pushforward `f_* : 𝓜_X → 𝓜_Y` of global integral curves along a map of dynamical systems
`f : (M, X) → (N, Y)`. -/
@[expose] def map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {Y : ContMDiffSection J E' ∞ (TangentSpace J : N → Type _)} {f : M → N}
    (hf : IsSystemMap I J f X Y) (γ : IntegralCurveSpace X) : IntegralCurveSpace Y :=
  ⟨f ∘ γ, by exact hf.map_isMIntegralCurve γ.isMIntegralCurve⟩

@[simp, grind =]
theorem map_apply {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {Y : ContMDiffSection J E' ∞ (TangentSpace J : N → Type _)} {f : M → N}
    (hf : IsSystemMap I J f X Y) (γ : IntegralCurveSpace X) (t : ℝ) : γ.map hf t = f (γ t) := rfl

variable [BoundarylessManifold I M]

/-- Every element of `IntegralCurveSpace X` is smooth. -/
theorem contMDiff (γ : IntegralCurveSpace X) : CMDiff ∞ (γ : ℝ → M) :=
  TauCeti.Manifold.contMDiff_of_isMIntegralCurve γ.isMIntegralCurve X.contMDiff

/-- Every element of `IntegralCurveSpace X` is a smooth map of dynamical systems
`(ℝ, d/dt) → (M, X)`. -/
theorem isSystemMap (γ : IntegralCurveSpace X) : IsSystemMap 𝓘(ℝ, ℝ) I γ unitTimeVectorField X :=
  (isMIntegralCurve_iff_isSystemMap X γ).mp γ.isMIntegralCurve

/-- On a Hausdorff manifold, two global integral curves in `IntegralCurveSpace X` are equal as soon
as they agree at `t = 0`. -/
theorem ext_zero [T2Space M] {γ η : IntegralCurveSpace X} (h : γ 0 = η 0) : γ = η := by
  have hv : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) := X.contMDiff.of_le (by simp)
  ext t
  rw [← γ.isMIntegralCurve.maximalIntegralCurve_eq hv t, h,
    η.isMIntegralCurve.maximalIntegralCurve_eq hv t]

end IntegralCurveSpace

/-- Canonical bijection `DySys((ℝ, d/dt), S) ≃ 𝓜_{S.vectorField}` identifying morphisms from
`(ℝ, d/dt)` into a complete dynamical system `S` with global integral curves of `S`. -/
@[expose] noncomputable def CompleteDynamicalSystem.homRealTimeEquiv
    (S : CompleteDynamicalSystem.{0}) :
    (realTimeCompleteSystem ⟶ S) ≃ IntegralCurveSpace S.vectorField where
  toFun f :=
    { toFun := f.toFun
      isMIntegralCurve_toFun := by
        exact (isMIntegralCurve_iff_isSystemMap S.vectorField f.toFun).mpr f.isSystemMap }
  invFun γ :=
    { toFun := γ.toFun
      isSystemMap_toFun := by
        exact (isMIntegralCurve_iff_isSystemMap S.vectorField γ.toFun).mp γ.isMIntegralCurve }
  left_inv _ := CompleteDynamicalSystem.Hom.ext fun _ ↦ rfl
  right_inv _ := IntegralCurveSpace.ext fun _ ↦ rfl

@[simp]
theorem CompleteDynamicalSystem.homRealTimeEquiv_apply (S : CompleteDynamicalSystem.{0})
    (f : realTimeCompleteSystem ⟶ S) (t : ℝ) : S.homRealTimeEquiv f t = f t := rfl

@[simp]
theorem CompleteDynamicalSystem.homRealTimeEquiv_symm_apply (S : CompleteDynamicalSystem.{0})
    (γ : IntegralCurveSpace S.vectorField) (t : ℝ) :
    (S.homRealTimeEquiv.symm γ : realTimeCompleteSystem ⟶ S) t = γ t := rfl

section SolutionMap

variable [CompleteSpace E] [BoundarylessManifold I M] [T2Space M]

/-- The solution map `φ_{X, (·)} : M → 𝓜_X` of a complete smooth vector field `X`, sending each
initial state `x₀ : M` to the unique global integral curve `t ↦ globalFlow X t x₀` starting at
`x₀`. -/
noncomputable def solutionMap (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (x₀ : M) : IntegralCurveSpace X where
  toFun t := TauCeti.globalFlow X (by exact X.contMDiff.of_le (by simp)) hX t x₀
  isMIntegralCurve_toFun := by
    exact TauCeti.isMIntegralCurve_globalFlow (X.contMDiff.of_le (by simp)) hX x₀

theorem solutionMap_apply (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (x₀ : M) (t : ℝ) :
    solutionMap X hX x₀ t = maximalIntegralCurve X x₀ t :=
  TauCeti.globalFlow_apply (X.contMDiff.of_le (by simp)) hX t x₀

/-- Evaluating the solution map at time `0` recovers the initial condition `x₀`. -/
@[simp, grind =]
theorem solutionMap_zero (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (x₀ : M) : solutionMap X hX x₀ 0 = x₀ := by
  rw [solutionMap_apply, maximalIntegralCurve_zero]

/-- Every global integral curve `γ ∈ 𝓜_X` is the solution starting at its initial value `γ 0`. -/
@[simp, grind =]
theorem solutionMap_eval_zero (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (γ : IntegralCurveSpace X) :
    solutionMap X hX (γ 0) = γ :=
  IntegralCurveSpace.ext_zero (solutionMap_zero X hX (γ 0))

/-- Flow property `φ_{X, x₀}(t + s) = φ_{X, φ_{X, x₀}(s)}(t)` of the solution map. -/
theorem solutionMap_add (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (t s : ℝ) (x₀ : M) :
    solutionMap X hX x₀ (t + s) = solutionMap X hX (solutionMap X hX x₀ s) t :=
  (TauCeti.globalFlow X (X.contMDiff.of_le (by simp)) hX).map_add t s x₀

/-- Joint smoothness of `(t, x₀) ↦ solutionMap X hX x₀ t`. -/
theorem contMDiff_solutionMap_uncurry (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ solutionMap X hX p.2 p.1) :=
  TauCeti.contMDiff_globalFlow_uncurry hX (by simp) X.contMDiff

/-- Naturality `f_* (φ_{X, x₀}) = φ_{Y, f x₀}` of the solution map along a map of complete
dynamical systems. -/
theorem IsSystemMap.map_solutionMap
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N]
    {X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)}
    {Y : ContMDiffSection J E' ∞ (TangentSpace J : N → Type _)}
    (hX : TauCeti.IsCompleteVectorField X) (hY : TauCeti.IsCompleteVectorField Y)
    {f : M → N} (hf : IsSystemMap I J f X Y) (x₀ : M) :
    (solutionMap X hX x₀).map hf = solutionMap Y hY (f x₀) :=
  IntegralCurveSpace.ext_zero (by rw [IntegralCurveSpace.map_apply, solutionMap_zero,
    solutionMap_zero])

/-- Existence and uniqueness for a complete vector field packaged as a bijection `M ≃ 𝓜_X`
between initial states and global integral curves, inverse to evaluation at `t = 0`. -/
@[expose] noncomputable def solutionMapEquiv
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) : M ≃ IntegralCurveSpace X where
  toFun := solutionMap X hX
  invFun γ := γ 0
  left_inv x₀ := solutionMap_zero X hX x₀
  right_inv γ := solutionMap_eval_zero X hX γ

@[simp]
theorem solutionMapEquiv_apply (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (x₀ : M) :
    solutionMapEquiv X hX x₀ = solutionMap X hX x₀ := rfl

@[simp]
theorem solutionMapEquiv_symm_apply (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (γ : IntegralCurveSpace X) :
    (solutionMapEquiv X hX).symm γ = γ 0 := rfl

end SolutionMap

end IntegralCurveSpaceAndSolutionMap

/-- The bundled solution map `S.Carrier → IntegralCurveSpace S.vectorField` of a complete
continuous-time dynamical system `S`. -/
@[expose] noncomputable def CompleteDynamicalSystem.solutionMap
    (S : CompleteDynamicalSystem.{u}) :
    S.Carrier → IntegralCurveSpace S.vectorField :=
  Papers.arxiv_2304_07834.solutionMap S.vectorField S.complete

/-- Bundled bijection `S.Carrier ≃ IntegralCurveSpace S.vectorField` between initial states and
global integral curves of a complete continuous-time dynamical system `S`. -/
noncomputable def CompleteDynamicalSystem.solutionMapEquiv (S : CompleteDynamicalSystem.{u}) :
    S.Carrier ≃ IntegralCurveSpace S.vectorField :=
  Papers.arxiv_2304_07834.solutionMapEquiv S.vectorField S.complete

/-- Naturality of the bundled solution map along any morphism `f : S ⟶ T` in `DySys`. -/
theorem CompleteDynamicalSystem.Hom.map_solutionMap {S T : CompleteDynamicalSystem.{u}}
    (f : S ⟶ T) (x₀ : S.Carrier) :
    (S.solutionMap x₀).map f.isSystemMap = T.solutionMap (f x₀) :=
  f.isSystemMap.map_solutionMap S.complete T.complete x₀

/-- The categorical solution map `S.Carrier → (realTimeCompleteSystem ⟶ S)` sending `x₀` to
the morphism `(ℝ, d/dt) → (M, X)` representing `φ_{X, x₀}`. -/
@[expose] noncomputable def CompleteDynamicalSystem.solutionHom
    (S : CompleteDynamicalSystem.{0}) (x₀ : S.Carrier) : realTimeCompleteSystem ⟶ S :=
  S.homRealTimeEquiv.symm (S.solutionMap x₀)

@[simp, grind =]
theorem CompleteDynamicalSystem.solutionHom_apply (S : CompleteDynamicalSystem.{0})
    (x₀ : S.Carrier) (t : ℝ) :
    S.solutionHom x₀ t = S.solutionMap x₀ t := rfl

/-! ### Equilibrium points -/

section Equilibria

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A point `x_e : M` is an equilibrium point of a vector field `X` if `X x_e = 0`. -/
@[expose] def IsEquilibriumPoint (X : (x : M) → TangentSpace I x) (x_e : M) : Prop := X x_e = 0

theorem isEquilibriumPoint_def (X : (x : M) → TangentSpace I x) (x_e : M) :
    IsEquilibriumPoint X x_e ↔ X x_e = 0 := Iff.rfl

@[simp, grind =]
theorem isEquilibriumPoint_iff {X : (x : M) → TangentSpace I x} {x_e : M} :
    IsEquilibriumPoint X x_e ↔ X x_e = 0 := Iff.rfl

/-- Related vector fields preserve equilibrium points: if `X` and `Y` are `f`-related along a map
`f` and `x_e` is an equilibrium point of `X`, then `f x_e` is an equilibrium point of `Y`. -/
theorem AreRelatedVectorFields.isEquilibriumPoint
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → N} {X : (x : M) → TangentSpace I x} {Y : (y : N) → TangentSpace J y}
    (hrel : AreRelatedVectorFields I J f X Y) {x_e : M} (hx : IsEquilibriumPoint X x_e) :
    IsEquilibriumPoint Y (f x_e) := by
  rw [isEquilibriumPoint_iff] at hx ⊢; rw [← hrel x_e, hx, map_zero]

/-- A point `x_e` is an equilibrium point of `X` if and only if the constant curve at `x_e` is a
global integral curve of `X`. -/
theorem isEquilibriumPoint_iff_isMIntegralCurve_const {X : (x : M) → TangentSpace I x} {x_e : M} :
    IsEquilibriumPoint X x_e ↔ IsMIntegralCurve (fun _ : ℝ ↦ x_e) X :=
  isMIntegralCurve_const_iff.symm

/-- For a complete smooth vector field `X`, a point `x_e` is an equilibrium point if and only if
the solution starting at `x_e` stays at `x_e` for all `t ∈ ℝ`. -/
theorem isEquilibriumPoint_iff_forall_solutionMap_eq
    [CompleteSpace E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : TauCeti.IsCompleteVectorField X) (x_e : M) :
    IsEquilibriumPoint X x_e ↔ ∀ t : ℝ, solutionMap X hX x_e t = x_e := by
  rw [isEquilibriumPoint_iff,
    ← TauCeti.forall_globalFlow_eq_self_iff (X.contMDiff.of_le (by simp)) hX x_e]
  rfl

end Equilibria

end Papers.arxiv_2304_07834
