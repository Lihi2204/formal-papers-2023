module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iosif Petrakis, "Topologies of open complemented subsets", arXiv:2312.17095 (v1),
https://arxiv.org/abs/2312.17095. Original paper copyright (c) 2023 Iosif Petrakis, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_17095.MetricTopology
public import Papers.arxiv_2312_17095.Categories

import Mathlib.Tactic.Linarith

/-!
# Pointwise and Uniform Metric Continuity: Definitions, Categories, and Ball Equivalences

Formalization of the first half of Section 7 ("Pointwise and uniformly continuous functions between
metric spaces", lines 3244–3323) of Iosif Petrakis, "Topologies of open complemented subsets"
(`arXiv:2312.17095v1`), covering:

* Positive-real moduli of pointwise continuity (`IsPointwiseContAtMod`, `IsPointwiseContMod`,
  `PointwiseContFun`) and uniform continuity (`IsUniformContMod`, `UniformContFun`) from
  `\label{def: mscont}`.
* Strong extensionality of pointwise continuous functions (`\label{rem: secont}`), identity and
  composition closure (`\label{prp: compcont}`), and the metric categories `(Metr, pContMod)` and
  `(Metr, uContMod)` (`\label{def: metriccats}`) embedding hom-injectively into
  `(SetExtIneq, StrExtFun)`.
* Complemented-ball neighborhoods `B_d(x₀)` (`CompSubset.metricBallAt`) and `B_d(A)`
  (`CompSubset.metricBallOn`), repaired centered-ball continuity correspondences
  (`\label{rem: cequiv}`), and counterexamples on `[0, 1]` and `ℝ` when centeredness or radius
  uniqueness fails.

## Main declarations

* Continuity predicates and bundled maps: `Papers.«arxiv-2312.17095».PosReal`,
  `Papers.«arxiv-2312.17095».IsPointwiseContAtMod`,
  `Papers.«arxiv-2312.17095».IsPointwiseContMod`,
  `Papers.«arxiv-2312.17095».PointwiseContFun`,
  `Papers.«arxiv-2312.17095».IsUniformContMod`,
  `Papers.«arxiv-2312.17095».UniformContFun`.
* Strong extensionality and composition:
  `Papers.«arxiv-2312.17095».IsPointwiseContMod.isStronglyExtensional`,
  `Papers.«arxiv-2312.17095».PointwiseContFun.isStronglyExtensional`,
  `Papers.«arxiv-2312.17095».PointwiseContFun.id`,
  `Papers.«arxiv-2312.17095».PointwiseContFun.comp`,
  `Papers.«arxiv-2312.17095».UniformContFun.id`,
  `Papers.«arxiv-2312.17095».UniformContFun.comp`.
* Metric categories: `Papers.«arxiv-2312.17095».MetrCat`,
  `Papers.«arxiv-2312.17095».MetrPContCat`, `Papers.«arxiv-2312.17095».MetrUContCat`,
  `Papers.«arxiv-2312.17095».MetrPContCat.toSetExtIneqHom`,
  `Papers.«arxiv-2312.17095».MetrUContCat.toMetrPContHom`,
  `Papers.«arxiv-2312.17095».MetrUContCat.toSetExtIneqHom`.
* Complemented-ball neighborhoods and repaired `\label{rem: cequiv}`:
  `Papers.«arxiv-2312.17095».CompSubset.metricBallAt`,
  `Papers.«arxiv-2312.17095».CompSubset.metricBallOn`,
  `Papers.«arxiv-2312.17095».IsPointwiseContMod.ball_le_preimage`,
  `Papers.«arxiv-2312.17095».isPointwiseContMod_iff_centeredBallMap`,
  `Papers.«arxiv-2312.17095».pointwiseContMod_equiv_centeredBallMap_real`,
  `Papers.«arxiv-2312.17095».isUniformContMod_iff_centeredBallMap`,
  `Papers.«arxiv-2312.17095».not_wellDefined_ballMap_unitInterval`,
  `Papers.«arxiv-2312.17095».not_pointwiseCont_radius_of_ballMap_real`,
  `Papers.«arxiv-2312.17095».not_wellDefined_unifBallMap_real`,
  `Papers.«arxiv-2312.17095».not_uniformCont_radius_of_ballMap_real`.

## Source correspondence

* `main.tex`, Section 7 (`\label{sec: csmetriccont}`, lines
  3244–3323): Definition `\label{def: mscont}` (lines 3254–3264); Remark `\label{rem: secont}`
  (lines 3267–3282); Proposition `\label{prp: compcont}` (lines 3287–3299); Definition
  `\label{def: metriccats}` (lines 3302–3304); and Remark `\label{rem: cequiv}` (lines 3307–3322).

## Formalization notes

* In Remark `\label{rem: cequiv}` (lines 3307–3322), the claimed two-way correspondence between
  continuity moduli (`ω_f`, `Ω_f`) and complemented-ball maps `ω*_{f,x} : B_e(f x) → B_d(x)` /
  `Ω*_f : B_e(f(X)) → B_d(X)` satisfying `ω*_{f,x}(B(f x, ε)) ⊆ f⁻¹(B(f x, ε))` has three gaps:
  (1) On bounded metric spaces such as `[0, 1]`, distinct radii give the same ball
  `B(0, 2) = B(0, 3)`, so `B(f x, ε) ↦ B(x, ω_{f,x}(ε))` is not well-defined as a function on
  `B_e(f x)` (`not_wellDefined_ballMap_unitInterval`). (2) Even on `X = Y = ℝ` (where balls
  determine unique centers and radii), an arbitrary `ω*_{f,0} : B_e(0) → B_d(0)` satisfying the
  inclusion need not be centered at `0`, and taking its radius need not give a modulus of
  continuity (`not_pointwiseCont_radius_of_ballMap_real`). (3) In `(ii)`, whenever `f` identifies
  two distinct points (`f x₁ = f x₂` with `x₁ ≠ x₂`), `B(f x, ε) ↦ B(x, Ω_f(ε))` is not
  well-defined (`not_wellDefined_unifBallMap_real`), and taking the radius of an uncentered
  `Ω*_f(B(f x, ε)) ≤ f⁻¹(B(f x, ε))` fails uniform continuity
  (`not_uniformCont_radius_of_ballMap_real`). Stating the correspondence for centered ball maps
  `(x, ε) ↦ B(x, r)` resolves all three issues (`isPointwiseContMod_iff_centeredBallMap`,
  `pointwiseContMod_equiv_centeredBallMap_real`, `isUniformContMod_iff_centeredBallMap`).
* In Proposition `\label{prp: compcont}`(i) (line 3290), `\id_{[0, +\infty)}` is a typographic
  slip for `\id_{(0, +\infty)}` matching Definition `\label{def: mscont}`.
-/

@[expose] public section

namespace Papers.arxiv_2312_17095

open CategoryTheory
open scoped Papers.arxiv_2312_17095

universe u v w

attribute [local instance 100] metricIneq isExtIneq_metricIneq isTightIneq_metricIneq
  isApartness_metricIneq isSymmIneq_metricIneq isCotransIneq_metricIneq

/-! ### Positive reals and constructive metric continuity (`def: mscont`, `rem: secont`) -/

/-- The Bishop set `(0, +∞)` of strictly positive real numbers. -/
abbrev PosReal := {ε : ℝ // 0 < ε}

namespace PosReal

/-- Construct a `SetoidFun` between `PosReal` and `PosReal` from any map `PosReal → PosReal`. -/
def toSetoidFun (φ : PosReal → PosReal) : SetoidFun PosReal PosReal where
  toFun := φ
  map_equiv {ε₁ ε₂} h := by
    have heq : (ε₁ : ℝ) = (ε₂ : ℝ) := h
    rw [Subtype.ext heq]

@[simp, grind =] theorem toSetoidFun_apply (φ : PosReal → PosReal) (ε : PosReal) :
    toSetoidFun φ ε = φ ε := rfl

end PosReal

section ContinuityDefs

variable {X : Type u} {Y : Type v} {Z : Type w}
  [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- Lift an ordinary function `f : X → Y` between metric spaces to a `SetoidFun X Y`. -/
def metricSetoidFun (f : X → Y) : SetoidFun X Y where
  toFun := f
  map_equiv h := congrArg f h

@[simp, grind =] theorem metricSetoidFun_apply (f : X → Y) (x : X) :
    metricSetoidFun f x = f x := rfl

/-- A function `f : X → Y` is pointwise continuous at `x₀` with modulus `ω : (0, +∞) → (0, +∞)`
if `∀ ε > 0, ∀ x, d(x, x₀) < ω(ε) → e(f x, f x₀) < ε`. -/
def IsPointwiseContAtMod (f : X → Y) (x₀ : X) (ω : PosReal → PosReal) : Prop :=
  ∀ ε : PosReal, ∀ x : X, dist x x₀ < (ω ε).1 → dist (f x) (f x₀) < ε.1

theorem isPointwiseContAtMod_def (f : X → Y) (x₀ : X) (ω : PosReal → PosReal) :
    IsPointwiseContAtMod f x₀ ω ↔
      ∀ ε : PosReal, ∀ x : X, dist x x₀ < (ω ε).1 → dist (f x) (f x₀) < ε.1 := Iff.rfl

/-- Contrapositive form of `IsPointwiseContAtMod`: `ε ≤ e(f x, f x₀) → ω(ε) ≤ d(x, x₀)`. -/
theorem IsPointwiseContAtMod.le_dist_of_le_dist {f : X → Y} {x₀ : X} {ω : PosReal → PosReal}
    (hf : IsPointwiseContAtMod f x₀ ω) {ε : PosReal} {x : X} (h : ε.1 ≤ dist (f x) (f x₀)) :
    (ω ε).1 ≤ dist x x₀ :=
  not_lt.mp fun hlt ↦ not_lt_of_ge h (hf ε x hlt)

/-- Positive-distance contrapositive (`rem: secont`): `0 < e(f x, f x₀) → 0 < d(x, x₀)`. -/
theorem IsPointwiseContAtMod.dist_pos_imp {f : X → Y} {x₀ : X} {ω : PosReal → PosReal}
    (hf : IsPointwiseContAtMod f x₀ ω) {x : X} (hpos : 0 < dist (f x) (f x₀)) :
    0 < dist x x₀ :=
  lt_of_lt_of_le (ω ⟨dist (f x) (f x₀), hpos⟩).2 (hf.le_dist_of_le_dist le_rfl)

/-- A function `f : X → Y` is pointwise continuous on `X` with modulus
`ω : X → (0, +∞) → (0, +∞)` if `ω x₀` is a modulus of pointwise continuity of `f` at `x₀` for
every `x₀ : X`. -/
def IsPointwiseContMod (f : X → Y) (ω : X → PosReal → PosReal) : Prop :=
  ∀ x₀ : X, IsPointwiseContAtMod f x₀ (ω x₀)

theorem isPointwiseContMod_def (f : X → Y) (ω : X → PosReal → PosReal) :
    IsPointwiseContMod f ω ↔ ∀ x₀ : X, IsPointwiseContAtMod f x₀ (ω x₀) := Iff.rfl

/-- `rem: secont`: every pointwise continuous function `(f, ω_f)` between metric spaces is
strongly extensional with respect to `metricIneq`. -/
theorem IsPointwiseContMod.isStronglyExtensional {f : X → Y} {ω : X → PosReal → PosReal}
    (hf : IsPointwiseContMod f ω) : (metricSetoidFun f).IsStronglyExtensional :=
  fun x x' hpos ↦ by
    change 0 < dist x x'
    change 0 < dist (f x) (f x') at hpos
    exact (hf x').dist_pos_imp (x := x) hpos

/-- A function `f : X → Y` is uniformly continuous with modulus `Ω : (0, +∞) → (0, +∞)` if
`∀ ε > 0, ∀ x x', d(x, x') < Ω(ε) → e(f x, f x') < ε`. -/
def IsUniformContMod (f : X → Y) (Ω : PosReal → PosReal) : Prop :=
  ∀ ε : PosReal, ∀ x x' : X, dist x x' < (Ω ε).1 → dist (f x) (f x') < ε.1

theorem isUniformContMod_def (f : X → Y) (Ω : PosReal → PosReal) :
    IsUniformContMod f Ω ↔
      ∀ ε : PosReal, ∀ x x' : X, dist x x' < (Ω ε).1 → dist (f x) (f x') < ε.1 := Iff.rfl

/-- Every modulus of uniform continuity `Ω` defines a constant-in-`x` modulus of pointwise
continuity `fun _ ↦ Ω`. -/
theorem IsUniformContMod.isPointwiseContMod {f : X → Y} {Ω : PosReal → PosReal}
    (hf : IsUniformContMod f Ω) : IsPointwiseContMod f (fun _ ↦ Ω) :=
  fun x₀ ε x h ↦ hf ε x x₀ h

/-- Strong extensionality of a uniformly continuous function `(f, Ω)`. -/
theorem IsUniformContMod.isStronglyExtensional {f : X → Y} {Ω : PosReal → PosReal}
    (hf : IsUniformContMod f Ω) : (metricSetoidFun f).IsStronglyExtensional :=
  hf.isPointwiseContMod.isStronglyExtensional

end ContinuityDefs

/-- `prp: compcont`(i): identity modulus for pointwise continuity (`ω_{id, x} = id_{(0, +∞)}`). -/
theorem isPointwiseContMod_id (X : Type u) [MetricSpace X] :
    IsPointwiseContMod (id : X → X) (fun _ ε ↦ ε) :=
  fun _ _ _ h ↦ h

/-- `prp: compcont`(i): identity modulus for uniform continuity (`Ω_{id} = id_{(0, +∞)}`). -/
theorem isUniformContMod_id (X : Type u) [MetricSpace X] :
    IsUniformContMod (id : X → X) id :=
  fun _ _ _ h ↦ h

section ContinuityComp

variable {X : Type u} {Y : Type v} {Z : Type w}
  [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- `prp: compcont`(ii): composition of pointwise continuity moduli
`ω_{g ∘ f, x} := ω_{f, x} ∘ ω_{g, f x}`. -/
theorem IsPointwiseContMod.comp {g : Y → Z} {ωg : Y → PosReal → PosReal}
    (hg : IsPointwiseContMod g ωg) {f : X → Y} {ωf : X → PosReal → PosReal}
    (hf : IsPointwiseContMod f ωf) :
    IsPointwiseContMod (fun x ↦ g (f x)) (fun x ε ↦ ωf x (ωg (f x) ε)) :=
  fun x₀ ε x hlt ↦ hg (f x₀) ε (f x) (hf x₀ (ωg (f x₀) ε) x hlt)

/-- `prp: compcont`(iii): composition of uniform continuity moduli `Ω_{g ∘ f} := Ω_f ∘ Ω_g`. -/
theorem IsUniformContMod.comp {g : Y → Z} {Ωg : PosReal → PosReal}
    (hg : IsUniformContMod g Ωg) {f : X → Y} {Ωf : PosReal → PosReal}
    (hf : IsUniformContMod f Ωf) :
    IsUniformContMod (fun x ↦ g (f x)) (Ωf ∘ Ωg) :=
  fun ε x x' hlt ↦ hg ε (f x) (f x') (hf (Ωg ε) x x' hlt)

end ContinuityComp

/-- Bundled pointwise continuous function `(f, ω_f)` between metric spaces (`def: mscont`). -/
@[ext]
structure PointwiseContFun (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] where
  /-- The underlying function `X → Y`. -/
  toFun : X → Y
  /-- Pointwise modulus of continuity `ω_f : X → (0, +∞) → (0, +∞)`. -/
  mod : X → PosReal → PosReal
  /-- Proof that `ω_f` witnesses pointwise continuity of `toFun` on `X`. -/
  isCont : IsPointwiseContMod toFun mod

namespace PointwiseContFun

/-- Function coercion evaluating a `PointwiseContFun` at points of `X`. -/
instance instCoeFun {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] :
    CoeFun (PointwiseContFun X Y) (fun _ ↦ X → Y) := ⟨PointwiseContFun.toFun⟩

/-- Equality on `(f, ω_f)` pairs reduced to standard equality of underlying functions. -/
instance instSetoid (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    Setoid (PointwiseContFun X Y) where
  r f g := ∀ x : X, f x = g x
  iseqv := ⟨fun _ _ ↦ rfl, fun h x ↦ (h x).symm, fun h1 h2 x ↦ (h1 x).trans (h2 x)⟩

theorem equiv_def {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (f g : PointwiseContFun X Y) : (f ≈ g) ↔ ∀ x : X, f x = g x := Iff.rfl
@[simp, grind =] theorem equiv_iff {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (f g : PointwiseContFun X Y) : (f ≈ g) ↔ ∀ x : X, f x = g x := Iff.rfl

/-- Identity `PointwiseContFun` (`prp: compcont`(i)). -/
def id (X : Type u) [MetricSpace X] : PointwiseContFun X X :=
  ⟨_root_.id, fun _ ε ↦ ε, isPointwiseContMod_id X⟩

/-- Underlying `StrExtFun` in `SetExtIneqCat` (with shared universe `u`). -/
def toStrExtFun {X Y : Type u} [MetricSpace X] [MetricSpace Y] (f : PointwiseContFun X Y) :
    StrExtFun (SetIneqCat.mk X) (SetIneqCat.mk Y) :=
  ⟨metricSetoidFun f.toFun, f.isCont.isStronglyExtensional⟩

section API

variable {X : Type u} {Y : Type v} {Z : Type w}
  [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

theorem toFun_mk (f : X → Y) (ω : X → PosReal → PosReal)
    (h : IsPointwiseContMod f ω) (x : X) : (PointwiseContFun.mk f ω h) x = f x := rfl

/-- Underlying `SetoidFun X Y` induced by `f.toFun`. -/
def toSetoidFun (f : PointwiseContFun X Y) : SetoidFun X Y := metricSetoidFun f.toFun

@[simp, grind =] theorem toSetoidFun_apply (f : PointwiseContFun X Y) (x : X) :
    f.toSetoidFun x = f x := rfl

/-- Strong extensionality of a bundled `PointwiseContFun` (`rem: secont`). -/
theorem isStronglyExtensional (f : PointwiseContFun X Y) : f.toSetoidFun.IsStronglyExtensional :=
  f.isCont.isStronglyExtensional

@[simp, grind =] theorem id_apply (x : X) : (PointwiseContFun.id X) x = x := rfl
@[simp, grind =] theorem id_mod (x : X) (ε : PosReal) : (PointwiseContFun.id X).mod x ε = ε := rfl

/-- Composition of `PointwiseContFun`s (`prp: compcont`(ii)). -/
def comp (g : PointwiseContFun Y Z) (f : PointwiseContFun X Y) : PointwiseContFun X Z :=
  ⟨fun x ↦ g (f x), fun x ε ↦ f.mod x (g.mod (f x) ε), g.isCont.comp f.isCont⟩

@[simp, grind =] theorem comp_apply (g : PointwiseContFun Y Z) (f : PointwiseContFun X Y)
    (x : X) : (g.comp f) x = g (f x) := rfl
@[simp, grind =] theorem comp_mod (g : PointwiseContFun Y Z) (f : PointwiseContFun X Y)
    (x : X) (ε : PosReal) : (g.comp f).mod x ε = f.mod x (g.mod (f x) ε) := rfl

/-- Composition preserves `PointwiseContFun` setoid equivalence. -/
theorem comp_congr {g g' : PointwiseContFun Y Z} {f f' : PointwiseContFun X Y}
    (hg : g ≈ g') (hf : f ≈ f') : g.comp f ≈ g'.comp f' :=
  fun x ↦ (congrArg g (hf x)).trans (hg (f' x))

end API

end PointwiseContFun

/-- Bundled uniformly continuous function `(f, Ω_f)` between metric spaces (`def: mscont`). -/
@[ext]
structure UniformContFun (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] where
  /-- The underlying function `X → Y`. -/
  toFun : X → Y
  /-- Modulus of uniform continuity `Ω_f : (0, +∞) → (0, +∞)`. -/
  mod : PosReal → PosReal
  /-- Proof that `Ω_f` witnesses uniform continuity of `toFun` on `X`. -/
  isUnifCont : IsUniformContMod toFun mod

namespace UniformContFun

/-- Function coercion evaluating a `UniformContFun` at points of `X`. -/
instance instCoeFun {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] :
    CoeFun (UniformContFun X Y) (fun _ ↦ X → Y) := ⟨UniformContFun.toFun⟩

/-- Equality on `(f, Ω_f)` pairs reduced to standard equality of underlying functions. -/
instance instSetoid (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    Setoid (UniformContFun X Y) where
  r f g := ∀ x : X, f x = g x
  iseqv := ⟨fun _ _ ↦ rfl, fun h x ↦ (h x).symm, fun h1 h2 x ↦ (h1 x).trans (h2 x)⟩

theorem equiv_def {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (f g : UniformContFun X Y) : (f ≈ g) ↔ ∀ x : X, f x = g x := Iff.rfl
@[simp, grind =] theorem equiv_iff {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (f g : UniformContFun X Y) : (f ≈ g) ↔ ∀ x : X, f x = g x := Iff.rfl

/-- Identity `UniformContFun` (`prp: compcont`(i)). -/
def id (X : Type u) [MetricSpace X] : UniformContFun X X :=
  ⟨_root_.id, _root_.id, isUniformContMod_id X⟩

section API

variable {X : Type u} {Y : Type v} {Z : Type w}
  [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

theorem toFun_mk (f : X → Y) (Ω : PosReal → PosReal)
    (h : IsUniformContMod f Ω) (x : X) : (UniformContFun.mk f Ω h) x = f x := rfl

/-- View a `UniformContFun` as a `PointwiseContFun` with constant-in-`x` modulus `fun _ ↦ Ω`. -/
def toPointwiseContFun (f : UniformContFun X Y) : PointwiseContFun X Y :=
  ⟨f.toFun, fun _ ↦ f.mod, f.isUnifCont.isPointwiseContMod⟩

@[simp, grind =] theorem toPointwiseContFun_apply (f : UniformContFun X Y) (x : X) :
    f.toPointwiseContFun x = f x := rfl
@[simp, grind =] theorem toPointwiseContFun_mod (f : UniformContFun X Y) (x : X) (ε : PosReal) :
    f.toPointwiseContFun.mod x ε = f.mod ε := rfl

/-- Underlying `SetoidFun X Y` induced by `f.toFun`. -/
def toSetoidFun (f : UniformContFun X Y) : SetoidFun X Y := metricSetoidFun f.toFun

@[simp, grind =] theorem toSetoidFun_apply (f : UniformContFun X Y) (x : X) :
    f.toSetoidFun x = f x := rfl

/-- Strong extensionality of a bundled `UniformContFun`. -/
theorem isStronglyExtensional (f : UniformContFun X Y) : f.toSetoidFun.IsStronglyExtensional :=
  f.isUnifCont.isStronglyExtensional

@[simp, grind =] theorem id_apply (x : X) : (UniformContFun.id X) x = x := rfl
@[simp, grind =] theorem id_mod (ε : PosReal) : (UniformContFun.id X).mod ε = ε := rfl

/-- Composition of `UniformContFun`s (`prp: compcont`(iii)). -/
def comp (g : UniformContFun Y Z) (f : UniformContFun X Y) : UniformContFun X Z :=
  ⟨fun x ↦ g (f x), f.mod ∘ g.mod, g.isUnifCont.comp f.isUnifCont⟩

@[simp, grind =] theorem comp_apply (g : UniformContFun Y Z) (f : UniformContFun X Y) (x : X) :
    (g.comp f) x = g (f x) := rfl
@[simp, grind =] theorem comp_mod (g : UniformContFun Y Z) (f : UniformContFun X Y) (ε : PosReal) :
    (g.comp f).mod ε = f.mod (g.mod ε) := rfl

/-- Composition preserves `UniformContFun` setoid equivalence. -/
theorem comp_congr {g g' : UniformContFun Y Z} {f f' : UniformContFun X Y}
    (hg : g ≈ g') (hf : f ≈ f') : g.comp f ≈ g'.comp f' :=
  fun x ↦ (congrArg g (hf x)).trans (hg (f' x))

end API

end UniformContFun

/-! ### Categories `(Metr, pContMod)` and `(Metr, uContMod)` (`def: metriccats`) -/

/-- Bundled metric space object shared by the metric categories (`def: metriccats`). -/
structure MetrCat : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The metric space structure on `carrier`. -/
  [metricSpace : MetricSpace carrier]

attribute [scoped instance] MetrCat.metricSpace

namespace MetrCat

/-- Construct a `MetrCat` object from a `MetricSpace` carrier. -/
@[reducible] def of (X : Type u) [MetricSpace X] : MetrCat.{u} := ⟨X⟩

/-- Forgetful object map into `(SetExtIneq, StrExtFun)` via `metricIneq`. -/
@[reducible] def toSetExtIneq (X : MetrCat.{u}) : SetExtIneqCat.{u} :=
  @SetExtIneqCat.of X.carrier (metricIneq X.carrier) (isExtIneq_metricIneq X.carrier)

end MetrCat

/-- Bundled object of `(Metr, pContMod)`, metric spaces with pointwise continuous functions. -/
@[ext] structure MetrPContCat : Type (u + 1) where
  /-- The underlying `MetrCat` object. -/
  toMetr : MetrCat.{u}

namespace MetrPContCat

/-- Construct an object of `(Metr, pContMod)` from a `MetricSpace` carrier. -/
@[reducible] def of (X : Type u) [MetricSpace X] : MetrPContCat.{u} := ⟨MetrCat.of X⟩

/-- The category `(Metr, pContMod)` of metric spaces and pointwise continuous functions modulo
function equality. -/
instance instCategory : Category.{u} MetrPContCat.{u} where
  Hom X Y := Quotient (PointwiseContFun.instSetoid X.toMetr.carrier Y.toMetr.carrier)
  id X := Quotient.mk' (PointwiseContFun.id X.toMetr.carrier)
  comp f g := Quotient.liftOn₂ f g (fun f' g' ↦ Quotient.mk' (g'.comp f')) fun _ _ _ _ hf hg ↦
    Quotient.sound (PointwiseContFun.comp_congr hg hf)
  id_comp f := Quotient.inductionOn f fun _ ↦ Quotient.sound fun _ ↦ rfl
  comp_id f := Quotient.inductionOn f fun _ ↦ Quotient.sound fun _ ↦ rfl
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ ↦ Quotient.sound fun _ ↦ rfl

/-- Quotient morphism constructor in `MetrPContCat`. -/
def homMk {X Y : MetrPContCat.{u}}
    (f : PointwiseContFun X.toMetr.carrier Y.toMetr.carrier) : X ⟶ Y := Quotient.mk' f
/-- Definitional characterization of `𝟙 X` in `MetrPContCat`. -/
theorem id_def (X : MetrPContCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (PointwiseContFun.id X.toMetr.carrier) := rfl
@[simp] theorem homMk_id (X : MetrPContCat.{u}) :
    homMk (PointwiseContFun.id X.toMetr.carrier) = (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : MetrPContCat.{u}}
    (f : PointwiseContFun X.toMetr.carrier Y.toMetr.carrier)
    (g : PointwiseContFun Y.toMetr.carrier Z.toMetr.carrier) :
    homMk f ≫ homMk g = homMk (g.comp f) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : MetrPContCat.{u}}
    (f g : PointwiseContFun X.toMetr.carrier Y.toMetr.carrier) :
    homMk f = homMk g ↔ ∀ x : X.toMetr.carrier, f x = g x := Quotient.eq

/-- Forgetful map embedding hom-sets of `(Metr, pContMod)` into `(SetExtIneq, StrExtFun)`. -/
def toSetExtIneqHom {X Y : MetrPContCat.{u}} :
    (X ⟶ Y) → (X.toMetr.toSetExtIneq ⟶ Y.toMetr.toSetExtIneq) :=
  Quotient.lift (fun f ↦ SetExtIneqCat.homMk
    (@StrExtFun.mk X.toMetr.toSetExtIneq.toSetIneq Y.toMetr.toSetExtIneq.toSetIneq
      (@SetoidFun.mk X.toMetr.carrier Y.toMetr.carrier
        (metricIneq X.toMetr.carrier).toSetoid (metricIneq Y.toMetr.carrier).toSetoid
        f.toFun (fun h ↦ congrArg f h))
      f.isStronglyExtensional))
    fun _ _ h ↦ Quotient.sound h

@[simp] theorem toSetExtIneqHom_homMk {X Y : MetrPContCat.{u}}
    (f : PointwiseContFun X.toMetr.carrier Y.toMetr.carrier) :
    toSetExtIneqHom (homMk f) = SetExtIneqCat.homMk
      ⟨⟨f.toFun, fun h ↦ congrArg f h⟩, f.isStronglyExtensional⟩ := rfl

/-- The forgetful map from `(Metr, pContMod)` to `(SetExtIneq, StrExtFun)` is hom-injective. -/
theorem toSetExtIneqHom_injective {X Y : MetrPContCat.{u}} :
    Function.Injective (toSetExtIneqHom (X := X) (Y := Y)) := fun q₁ q₂ h ↦
  Quotient.inductionOn₂ q₁ q₂ (fun f₁ f₂ h' ↦ by
    refine Quotient.sound fun x ↦ ?_
    exact ((@SetExtIneqCat.homMk_eq_iff X.toMetr.toSetExtIneq Y.toMetr.toSetExtIneq
      ⟨⟨f₁.toFun, fun h ↦ congrArg f₁ h⟩, f₁.isStronglyExtensional⟩
      ⟨⟨f₂.toFun, fun h ↦ congrArg f₂ h⟩, f₂.isStronglyExtensional⟩).mp h') x) h

end MetrPContCat

/-- Bundled object of `(Metr, uContMod)`, metric spaces with uniformly continuous functions. -/
@[ext] structure MetrUContCat : Type (u + 1) where
  /-- The underlying `MetrCat` object. -/
  toMetr : MetrCat.{u}

namespace MetrUContCat

/-- Construct an object of `(Metr, uContMod)` from a `MetricSpace` carrier. -/
@[reducible] def of (X : Type u) [MetricSpace X] : MetrUContCat.{u} := ⟨MetrCat.of X⟩

/-- The category `(Metr, uContMod)` of metric spaces and uniformly continuous functions modulo
function equality. -/
instance instCategory : Category.{u} MetrUContCat.{u} where
  Hom X Y := Quotient (UniformContFun.instSetoid X.toMetr.carrier Y.toMetr.carrier)
  id X := Quotient.mk' (UniformContFun.id X.toMetr.carrier)
  comp f g := Quotient.liftOn₂ f g (fun f' g' ↦ Quotient.mk' (g'.comp f')) fun _ _ _ _ hf hg ↦
    Quotient.sound (UniformContFun.comp_congr hg hf)
  id_comp f := Quotient.inductionOn f fun _ ↦ Quotient.sound fun _ ↦ rfl
  comp_id f := Quotient.inductionOn f fun _ ↦ Quotient.sound fun _ ↦ rfl
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ ↦ Quotient.sound fun _ ↦ rfl

/-- Quotient morphism constructor in `MetrUContCat`. -/
def homMk {X Y : MetrUContCat.{u}}
    (f : UniformContFun X.toMetr.carrier Y.toMetr.carrier) : X ⟶ Y := Quotient.mk' f
/-- Definitional characterization of `𝟙 X` in `MetrUContCat`. -/
theorem id_def (X : MetrUContCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (UniformContFun.id X.toMetr.carrier) := rfl
@[simp] theorem homMk_id (X : MetrUContCat.{u}) :
    homMk (UniformContFun.id X.toMetr.carrier) = (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : MetrUContCat.{u}}
    (f : UniformContFun X.toMetr.carrier Y.toMetr.carrier)
    (g : UniformContFun Y.toMetr.carrier Z.toMetr.carrier) :
    homMk f ≫ homMk g = homMk (g.comp f) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : MetrUContCat.{u}}
    (f g : UniformContFun X.toMetr.carrier Y.toMetr.carrier) :
    homMk f = homMk g ↔ ∀ x : X.toMetr.carrier, f x = g x := Quotient.eq

/-- Forgetful map embedding hom-sets of `(Metr, uContMod)` into `(Metr, pContMod)`. -/
def toMetrPContHom {X Y : MetrUContCat.{u}} :
    (X ⟶ Y) → (MetrPContCat.mk X.toMetr ⟶ MetrPContCat.mk Y.toMetr) :=
  Quotient.lift (fun f ↦ MetrPContCat.homMk f.toPointwiseContFun) fun _ _ h ↦ Quotient.sound h

@[simp] theorem toMetrPContHom_homMk {X Y : MetrUContCat.{u}}
    (f : UniformContFun X.toMetr.carrier Y.toMetr.carrier) :
    toMetrPContHom (homMk f) = MetrPContCat.homMk f.toPointwiseContFun := rfl

/-- The forgetful map from `(Metr, uContMod)` to `(Metr, pContMod)` is hom-injective. -/
theorem toMetrPContHom_injective {X Y : MetrUContCat.{u}} :
    Function.Injective (toMetrPContHom (X := X) (Y := Y)) := fun q₁ q₂ h ↦
  Quotient.inductionOn₂ q₁ q₂ (fun f₁ f₂ h' ↦ by
    change @MetrPContCat.homMk ⟨X.toMetr⟩ ⟨Y.toMetr⟩ f₁.toPointwiseContFun =
      @MetrPContCat.homMk ⟨X.toMetr⟩ ⟨Y.toMetr⟩ f₂.toPointwiseContFun at h'
    exact Quotient.sound ((@MetrPContCat.homMk_eq_iff ⟨X.toMetr⟩ ⟨Y.toMetr⟩
      f₁.toPointwiseContFun f₂.toPointwiseContFun).mp h')) h

/-- Forgetful map embedding hom-sets of `(Metr, uContMod)` into `(SetExtIneq, StrExtFun)`. -/
def toSetExtIneqHom {X Y : MetrUContCat.{u}} :
    (X ⟶ Y) → (X.toMetr.toSetExtIneq ⟶ Y.toMetr.toSetExtIneq) :=
  fun f ↦ MetrPContCat.toSetExtIneqHom (toMetrPContHom f)

/-- The forgetful map from `(Metr, uContMod)` to `(SetExtIneq, StrExtFun)` is hom-injective. -/
theorem toSetExtIneqHom_injective {X Y : MetrUContCat.{u}} :
    Function.Injective (toSetExtIneqHom (X := X) (Y := Y)) :=
  MetrPContCat.toSetExtIneqHom_injective.comp toMetrPContHom_injective

end MetrUContCat

/-- Intended-domain non-vacuity morphism `x ↦ 2 * x` on `ℝ` inhabiting `MetrUContCat` and
`MetrPContCat` as a non-identity endomorphism. -/
noncomputable def realDoubleUniformCont : UniformContFun ℝ ℝ where
  toFun x := 2 * x
  mod ε := ⟨ε.1 / 2, half_pos ε.2⟩
  isUnifCont ε x x' hlt := by
    rw [Real.dist_eq] at hlt ⊢
    have hmul : |2 * x - 2 * x'| = 2 * |x - x'| := by
      have hfac : 2 * x - 2 * x' = 2 * (x - x') := by ring
      rw [hfac, abs_mul, abs_of_pos two_pos]
    linarith

@[simp] theorem realDoubleUniformCont_apply (x : ℝ) : realDoubleUniformCont x = 2 * x := rfl

theorem realDoubleUniformCont_ne_id :
    MetrUContCat.homMk realDoubleUniformCont ≠ 𝟙 (MetrUContCat.of ℝ) := fun heq ↦ by
  have h1 := ((@MetrUContCat.homMk_eq_iff (MetrUContCat.of ℝ) (MetrUContCat.of ℝ)
    realDoubleUniformCont (UniformContFun.id ℝ)).mp heq) (1 : ℝ)
  simp at h1

/-! ### Complemented-ball neighborhoods and repaired `\label{rem: cequiv}` -/

namespace CompSubset

section BallNeighborhoods

variable {X : Type u} [MetricSpace X]

/-- The set `B_d(x₀) := {B(x, ε) ∈ B(X) | x₀ ∈ [d_x < ε]}` of complemented balls containing `x₀`. -/
def metricBallAt (x₀ : X) : ExtSubset (CompSubset X) where
  carrier := {G : CompSubset X | G ∈ metricBallSet X ∧ x₀ ∈ G.pos}
  isExt' {G H} hGH hG := by rw [equiv_iff_eq] at hGH; exact hGH ▸ hG

theorem metricBallAt_def (x₀ : X) (G : CompSubset X) :
    G ∈ metricBallAt x₀ ↔ G ∈ metricBallSet X ∧ x₀ ∈ G.pos := Iff.rfl
@[simp, grind =] theorem mem_metricBallAt_iff {x₀ : X} {G : CompSubset X} :
    G ∈ metricBallAt x₀ ↔ G ∈ metricBallSet X ∧ x₀ ∈ G.pos := Iff.rfl

theorem metricBall_mem_metricBallAt {x x₀ : X} {ε : ℝ} (hε : 0 < ε) (hx₀ : dist x x₀ < ε) :
    metricBall x ε ∈ metricBallAt x₀ := ⟨metricBall_mem_metricBallSet x hε, hx₀⟩

theorem metricBall_self_mem_metricBallAt (x : X) {ε : ℝ} (hε : 0 < ε) :
    metricBall x ε ∈ metricBallAt x :=
  metricBall_mem_metricBallAt hε (by simpa [dist_self] using hε)

/-- The set `B_d(A) := {B(x, ε) ∈ B(X) | ∃ a ∈ A, a ∈ [d_x < ε]}` of balls meeting `A`. -/
def metricBallOn (A : ExtSubset X) : ExtSubset (CompSubset X) where
  carrier := {G : CompSubset X | G ∈ metricBallSet X ∧ ∃ a ∈ A, a ∈ G.pos}
  isExt' {G H} hGH hG := by rw [equiv_iff_eq] at hGH; exact hGH ▸ hG

theorem metricBallOn_def (A : ExtSubset X) (G : CompSubset X) :
    G ∈ metricBallOn A ↔ G ∈ metricBallSet X ∧ ∃ a ∈ A, a ∈ G.pos := Iff.rfl
@[simp, grind =] theorem mem_metricBallOn_iff {A : ExtSubset X} {G : CompSubset X} :
    G ∈ metricBallOn A ↔ G ∈ metricBallSet X ∧ ∃ a ∈ A, a ∈ G.pos := Iff.rfl

/-- `B_d(x₀)` coincides with `B_d({x₀})`. -/
theorem metricBallAt_eq_metricBallOn_singleton (x₀ : X) :
    metricBallAt x₀ = metricBallOn (ExtSubset.singleton x₀) := by
  ext G
  simp only [mem_metricBallAt_iff, mem_metricBallOn_iff, ExtSubset.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, x₀, rfl, h2⟩, fun ⟨h1, a, ha, haG⟩ ↦ ⟨h1, G.pos.isExt ha haG⟩⟩

end BallNeighborhoods

end CompSubset

section BallContinuityEquiv

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- Forward implication of `\label{rem: cequiv}`(i): a pointwise continuity modulus `ω` induces the
centered ball assignment `(x₀, ε) ↦ B(x₀, ω x₀ ε)` satisfying
`B(x₀, ω x₀ ε) ≤ f⁻¹(B(f x₀, ε))`. -/
theorem IsPointwiseContMod.ball_le_preimage {f : X → Y} {ω : X → PosReal → PosReal}
    (hf : IsPointwiseContMod f ω) (x₀ : X) (ε : PosReal) :
    CompSubset.metricBall x₀ (ω x₀ ε).1 ≤
      CompSubset.preimage (metricSetoidFun f) hf.isStronglyExtensional
        (CompSubset.metricBall (f x₀) ε.1) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [CompSubset.pos_preimage, ExtSubset.mem_preimage_iff, CompSubset.pos_metricBall,
      ExtSubset.mem_metricOpenBall_iff, metricSetoidFun_apply, dist_comm]
    rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_comm] at hx
    exact hf x₀ ε x hx
  · rw [CompSubset.neg_metricBall, ExtSubset.mem_metricBallCompl_iff, dist_comm]
    rw [CompSubset.neg_preimage, ExtSubset.mem_preimage_iff, CompSubset.neg_metricBall,
      ExtSubset.mem_metricBallCompl_iff, metricSetoidFun_apply, dist_comm] at hx
    exact (hf x₀).le_dist_of_le_dist hx

/-- Centered `\label{rem: cequiv}`(i): `IsPointwiseContMod f ω` holds iff `f` is strongly
extensional and `B(x₀, ω x₀ ε) ≤ f⁻¹(B(f x₀, ε))` for all `x₀ : X` and `ε : PosReal`. -/
theorem isPointwiseContMod_iff_centeredBallMap (f : X → Y) (ω : X → PosReal → PosReal) :
    IsPointwiseContMod f ω ↔
      ∃ hf : (metricSetoidFun f).IsStronglyExtensional,
        ∀ (x₀ : X) (ε : PosReal),
          CompSubset.metricBall x₀ (ω x₀ ε).1 ≤
            CompSubset.preimage (metricSetoidFun f) hf (CompSubset.metricBall (f x₀) ε.1) := by
  refine ⟨fun hcont ↦ ⟨hcont.isStronglyExtensional, fun x₀ ε ↦ hcont.ball_le_preimage x₀ ε⟩,
    fun ⟨_, hball⟩ x₀ ε x hx ↦ ?_⟩
  have hx' : x ∈ (CompSubset.metricBall x₀ (ω x₀ ε).1).pos := by
    rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_comm]; exact hx
  have hmem := (hball x₀ ε).1 hx'
  rw [CompSubset.pos_preimage, ExtSubset.mem_preimage_iff, CompSubset.pos_metricBall,
    ExtSubset.mem_metricOpenBall_iff, metricSetoidFun_apply, dist_comm] at hmem
  exact hmem

/-- Canonical bijection on `ℝ` (`\label{rem: cequiv}`(i) repaired via centered ball maps):
pointwise continuity moduli for `f : ℝ → ℝ` correspond bijectively to centered complemented-ball
assignments `(x, ε) ↦ G_{x, ε} ∈ B_d(x)` with `G_{x, ε} = B(x, r)` and
`G_{x, ε} ≤ f⁻¹(B(f x, ε))`. -/
noncomputable def pointwiseContMod_equiv_centeredBallMap_real (f : ℝ → ℝ) :
    {ω : ℝ → PosReal → PosReal // IsPointwiseContMod f ω} ≃
      {Φ : ∀ (x : ℝ) (_ : PosReal), ↥(CompSubset.metricBallAt x) //
        ∃ hf : (metricSetoidFun f).IsStronglyExtensional,
          ∀ (x : ℝ) (ε : PosReal),
            (Φ x ε).1 ≤
              CompSubset.preimage (metricSetoidFun f) hf (CompSubset.metricBall (f x) ε.1) ∧
            ∃ r : PosReal, (Φ x ε).1 = CompSubset.metricBall x r.1} where
  toFun ω :=
    ⟨fun x ε ↦ ⟨CompSubset.metricBall x (ω.1 x ε).1,
        CompSubset.metricBall_self_mem_metricBallAt x (ω.1 x ε).2⟩,
     ⟨ω.2.isStronglyExtensional, fun x ε ↦ ⟨ω.2.ball_le_preimage x ε, ω.1 x ε, rfl⟩⟩⟩
  invFun Φ :=
    ⟨fun x ε ↦ Classical.choose (Φ.2.2 x ε).2, fun x ε z hz ↦ by
      let r := Classical.choose (Φ.2.2 x ε).2
      have hr : (Φ.1 x ε).1 = CompSubset.metricBall x r.1 :=
        Classical.choose_spec (Φ.2.2 x ε).2
      have hz' : z ∈ (Φ.1 x ε).1.pos := by
        rw [hr, CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_comm]; exact hz
      have hpre := (Φ.2.2 x ε).1.1 hz'
      rw [CompSubset.pos_preimage, ExtSubset.mem_preimage_iff, CompSubset.pos_metricBall,
        ExtSubset.mem_metricOpenBall_iff, metricSetoidFun_apply, dist_comm] at hpre
      exact hpre⟩
  left_inv ω := by
    apply Subtype.ext; ext x ε
    have hball : ∃ r : PosReal,
        (CompSubset.metricBall x (ω.1 x ε).1) = CompSubset.metricBall x r.1 :=
      (And.intro (ω.2.ball_le_preimage x ε) ⟨ω.1 x ε, rfl⟩).2
    have hspec := Classical.choose_spec hball
    exact ((real_metricBall_eq_iff (Classical.choose hball).2 (ω.1 x ε).2).mp hspec.symm).2
  right_inv Φ := by
    apply Subtype.ext; funext x ε; apply Subtype.ext
    exact (Classical.choose_spec (Φ.2.2 x ε).2).symm

/-- Centered `\label{rem: cequiv}`(ii): `IsUniformContMod f Ω` holds iff `f` is strongly extensional
and `B(x₀, Ω ε) ≤ f⁻¹(B(f x₀, ε))` for all `x₀ : X` and `ε : PosReal`. -/
theorem isUniformContMod_iff_centeredBallMap (f : X → Y) (Ω : PosReal → PosReal) :
    IsUniformContMod f Ω ↔
      ∃ hf : (metricSetoidFun f).IsStronglyExtensional,
        ∀ (x₀ : X) (ε : PosReal),
          CompSubset.metricBall x₀ (Ω ε).1 ≤
            CompSubset.preimage (metricSetoidFun f) hf (CompSubset.metricBall (f x₀) ε.1) := by
  refine ⟨fun hunif ↦ ⟨hunif.isStronglyExtensional, fun x₀ ε ↦
      hunif.isPointwiseContMod.ball_le_preimage x₀ ε⟩,
    fun ⟨_, hball⟩ ε x x' hx ↦ ?_⟩
  have hx' : x ∈ (CompSubset.metricBall x' (Ω ε).1).pos := by
    rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_comm]; exact hx
  have hmem := (hball x' ε).1 hx'
  rw [CompSubset.pos_preimage, ExtSubset.mem_preimage_iff, CompSubset.pos_metricBall,
    ExtSubset.mem_metricOpenBall_iff, metricSetoidFun_apply, dist_comm] at hmem
  exact hmem

end BallContinuityEquiv

/-! ### Counterexamples for unguarded `\label{rem: cequiv}` -/

/-- Counterexample on `[0, 1]` to well-definedness of `B(f x, ε) ↦ B(x, ω_{f, x}(ε))` as a
function on `B_e(f x)`: for `f = id` with `ω_{id, x}(ε) := min ε 3 / 4`, we have
`B(0, 2) = B(0, 3)` in `[0, 1]` whereas `B(0, ω 0 2) ≠ B(0, ω 0 3)`. -/
theorem not_wellDefined_ballMap_unitInterval :
    let I01 := Set.Icc (0 : ℝ) 1
    let x₀ : I01 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    let ω : I01 → PosReal → PosReal :=
      fun _ ε ↦ ⟨min ε.1 3 / 4, div_pos (lt_min ε.2 (by norm_num)) (by norm_num)⟩
    let ε₂ : PosReal := ⟨2, two_pos⟩
    let ε₃ : PosReal := ⟨3, by norm_num⟩
    IsPointwiseContMod (id : I01 → I01) ω ∧
      CompSubset.metricBall (id x₀) ε₂.1 = CompSubset.metricBall (id x₀) ε₃.1 ∧
      CompSubset.metricBall x₀ (ω x₀ ε₂).1 ≠ CompSubset.metricBall x₀ (ω x₀ ε₃).1 := by
  let I01 := Set.Icc (0 : ℝ) 1
  let _ : Ineq I01 := metricIneq I01
  let x₀ : I01 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let ω : I01 → PosReal → PosReal :=
    fun _ ε ↦ ⟨min ε.1 3 / 4, div_pos (lt_min ε.2 (by norm_num)) (by norm_num)⟩
  let ε₂ : PosReal := ⟨2, two_pos⟩
  let ε₃ : PosReal := ⟨3, by norm_num⟩
  refine ⟨fun _ ε _ hlt ↦ lt_of_lt_of_le hlt (by have := min_le_left ε.1 3; linarith [ε.2]),
    not_unique_radius_metricBall_unitInterval, fun heq ↦ ?_⟩
  let z : I01 := ⟨5 / 8, by constructor <;> norm_num⟩
  have hz3 : z ∈ (CompSubset.metricBall x₀ (ω x₀ ε₃).1).pos := by
    dsimp only [ω, ε₃]
    change dist x₀ z < min (3 : ℝ) 3 / 4
    rw [Subtype.dist_eq, Real.dist_eq]; norm_num
  have hz2 : z ∈ (CompSubset.metricBall x₀ (ω x₀ ε₂).1).pos := by rw [heq]; exact hz3
  dsimp only [ω, ε₂] at hz2
  change dist x₀ z < min (2 : ℝ) 3 / 4 at hz2
  rw [Subtype.dist_eq, Real.dist_eq] at hz2; norm_num at hz2

/-- Even on `X = Y = ℝ`, an arbitrary `ω*_{f, 0} : B_e(0) → B_d(0)` satisfying
`ω*_{f, 0}(B(0, ε)) ≤ f⁻¹(B(0, ε))` need not be centered at `0`, and taking its radius need not
yield a modulus of pointwise continuity of `f` at `0`. -/
theorem not_pointwiseCont_radius_of_ballMap_real :
    let f : ℝ → ℝ := fun t ↦ if t < 0 then 2 * t else t
    let B : CompSubset ℝ := CompSubset.metricBall (1 / 4 : ℝ) (3 / 4 : ℝ)
    B ∈ CompSubset.metricBallAt (0 : ℝ) ∧
      ∃ (ω : ℝ → PosReal → PosReal) (hf : IsPointwiseContMod f ω),
        B ≤ CompSubset.preimage (metricSetoidFun f) hf.isStronglyExtensional
          (CompSubset.metricBall (f 0) 1) ∧
        ¬ IsPointwiseContAtMod f 0 (fun ε ↦ if ε.1 = 1 then ⟨3 / 4, by norm_num⟩ else ε) := by
  let f : ℝ → ℝ := fun t ↦ if t < 0 then 2 * t else t
  let B : CompSubset ℝ := CompSubset.metricBall (1 / 4 : ℝ) (3 / 4 : ℝ)
  let ω : ℝ → PosReal → PosReal := fun _ ε ↦ ⟨ε.1 / 2, half_pos ε.2⟩
  have hf : IsPointwiseContMod f ω := fun x₀ ε x hx ↦ by
    change dist x x₀ < ε.1 / 2 at hx
    rw [Real.dist_eq] at hx ⊢
    rcases abs_lt.mp hx with ⟨h1, h2⟩
    dsimp [f]; rw [abs_lt]; split_ifs <;> constructor <;> linarith
  refine ⟨CompSubset.metricBall_mem_metricBallAt (by norm_num) (by rw [Real.dist_eq]; norm_num),
    ω, hf, ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩, fun hcont ↦ ?_⟩
  · rw [CompSubset.pos_preimage, ExtSubset.mem_preimage_iff, CompSubset.pos_metricBall,
      ExtSubset.mem_metricOpenBall_iff, metricSetoidFun_apply, Real.dist_eq]
    rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, Real.dist_eq] at ht
    have ht' := abs_lt.mp ht
    dsimp [f]; simp only [lt_irrefl, ↓reduceIte]; split_ifs <;> rw [abs_lt] <;> constructor <;>
      linarith
  · rw [CompSubset.neg_preimage, ExtSubset.mem_preimage_iff, CompSubset.neg_metricBall,
      ExtSubset.mem_metricBallCompl_iff, metricSetoidFun_apply, Real.dist_eq] at ht
    rw [CompSubset.neg_metricBall, ExtSubset.mem_metricBallCompl_iff, Real.dist_eq]
    dsimp [f] at ht; simp only [lt_irrefl, ↓reduceIte] at ht
    by_contra hlt
    have ht' := abs_lt.mp (not_le.mp hlt)
    split_ifs at ht <;> rcases le_abs.mp ht with h | h <;> linarith
  · have hlt := hcont ⟨1, zero_lt_one⟩ (-5 / 8) (by
      change dist (-5 / 8 : ℝ) 0 < _
      rw [Real.dist_eq]
      simp only [↓reduceIte]
      norm_num)
    change dist (f (-5 / 8)) (f 0) < 1 at hlt
    rw [Real.dist_eq] at hlt; dsimp [f] at hlt; norm_num at hlt

/-- The clamping ramp `x ↦ max 0 (min x 1)` on `ℝ` is uniformly continuous with modulus `id`. -/
theorem isUniformContMod_ramp_real :
    IsUniformContMod (fun x : ℝ ↦ max 0 (min x 1)) id := by
  intro ε x x' hlt
  change dist (max 0 (min x 1)) (max 0 (min x' 1)) < ε.1
  change dist x x' < ε.1 at hlt
  rw [Real.dist_eq] at hlt ⊢
  rcases abs_lt.mp hlt with ⟨h1, h2⟩
  have hmin : -(ε.1) < min x 1 - min x' 1 ∧ min x 1 - min x' 1 < ε.1 := by
    rcases min_cases x 1 with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
      rcases min_cases x' 1 with ⟨hx', _⟩ | ⟨hx', _⟩ <;>
      rw [hx, hx'] <;> constructor <;> linarith
  rw [abs_lt]
  rcases max_cases 0 (min x 1) with ⟨hzx, _⟩ | ⟨hzx, _⟩ <;>
    rcases max_cases 0 (min x' 1) with ⟨hzx', _⟩ | ⟨hzx', _⟩ <;>
    rw [hzx, hzx'] <;> constructor <;> linarith [ε.2]

/-- Counterexample to `\label{rem: cequiv}`(ii): for `f(x) = max 0 (min x 1)` on `ℝ`,
`B(f 0, 1) = B(f (-1), 1)` yet `B(0, Ω 1) ≠ B(-1, Ω 1)` for `Ω = id`. -/
theorem not_wellDefined_unifBallMap_real :
    let f : ℝ → ℝ := fun x ↦ max 0 (min x 1)
    let Ω : PosReal → PosReal := id
    IsUniformContMod f Ω ∧
      CompSubset.metricBall (f 0) 1 = CompSubset.metricBall (f (-1)) 1 ∧
      CompSubset.metricBall (0 : ℝ) (Ω ⟨1, zero_lt_one⟩).1 ≠
        CompSubset.metricBall (-1 : ℝ) (Ω ⟨1, zero_lt_one⟩).1 := by
  let f : ℝ → ℝ := fun x ↦ max 0 (min x 1)
  have hf0 : f 0 = 0 := by dsimp [f]; norm_num
  have hfm1 : f (-1) = 0 := by dsimp [f]; norm_num
  refine ⟨isUniformContMod_ramp_real, ?_, fun heq ↦ ?_⟩
  · change CompSubset.metricBall (f 0) 1 = CompSubset.metricBall (f (-1)) 1
    rw [hf0, hfm1]
  · have hne := (real_metricBall_eq_iff zero_lt_one zero_lt_one).mp heq
    norm_num at hne

/-- Counterexample to the converse of `\label{rem: cequiv}`(ii): for `f(x) = max 0 (min x 1)` on
`ℝ`, `B(-2, 2) ∈ B_d(ℝ)` satisfies `B(-2, 2) ≤ f⁻¹(B(f 0, 1/2))`, yet radius `2` fails uniform
continuity for `f` at `ε = 1/2`. -/
theorem not_uniformCont_radius_of_ballMap_real :
    let f : ℝ → ℝ := fun x ↦ max 0 (min x 1)
    let B : CompSubset ℝ := CompSubset.metricBall (-2 : ℝ) 2
    B ∈ CompSubset.metricBallOn (ExtSubset.univ ℝ) ∧
      B ≤ CompSubset.preimage (metricSetoidFun f) isUniformContMod_ramp_real.isStronglyExtensional
        (CompSubset.metricBall (f 0) (1 / 2)) ∧
      ¬ IsUniformContMod f (fun _ ↦ ⟨2, two_pos⟩) := by
  let f : ℝ → ℝ := fun x ↦ max 0 (min x 1)
  let B : CompSubset ℝ := CompSubset.metricBall (-2 : ℝ) 2
  have hf0 : f 0 = 0 := by dsimp [f]; norm_num
  refine ⟨⟨CompSubset.metricBall_mem_metricBallSet (-2) two_pos, -1, ExtSubset.mem_univ (-1),
      by rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, Real.dist_eq]; norm_num⟩,
    ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩, fun hunif ↦ ?_⟩
  · rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, Real.dist_eq] at hz
    have hfz : max 0 (min z 1) = 0 :=
      max_eq_left (min_le_of_left_le (by linarith [(abs_lt.mp hz).1, (abs_lt.mp hz).2]))
    rw [CompSubset.pos_preimage, ExtSubset.mem_preimage_iff, CompSubset.pos_metricBall,
      ExtSubset.mem_metricOpenBall_iff, metricSetoidFun_apply]
    change dist (max 0 (min (0 : ℝ) 1)) (max 0 (min z 1)) < 1 / 2
    rw [hfz]; norm_num
  · rw [CompSubset.neg_preimage, ExtSubset.mem_preimage_iff, CompSubset.neg_metricBall,
      ExtSubset.mem_metricBallCompl_iff, metricSetoidFun_apply] at hz
    change 1 / 2 ≤ dist (max 0 (min (0 : ℝ) 1)) (max 0 (min z 1)) at hz
    have hz0 : max 0 (min (0 : ℝ) 1) = 0 := by norm_num
    rw [hz0, Real.dist_eq, zero_sub, abs_neg] at hz
    have hzpos : 0 < z := by
      by_contra hle
      have hfz : max 0 (min z 1) = 0 := max_eq_left (min_le_of_left_le (not_lt.mp hle))
      rw [hfz] at hz; norm_num at hz
    rw [CompSubset.neg_metricBall, ExtSubset.mem_metricBallCompl_iff, Real.dist_eq,
      abs_of_neg (by linarith : (-2 : ℝ) - z < 0)]
    linarith
  · have hlt := hunif ⟨1 / 2, by norm_num⟩ 0 1 (by rw [Real.dist_eq]; norm_num)
    change dist (f 0) (f 1) < 1 / 2 at hlt
    have hf1 : f 1 = 1 := by dsimp [f]; norm_num
    rw [hf0, hf1, Real.dist_eq] at hlt; norm_num at hlt

end Papers.arxiv_2312_17095
