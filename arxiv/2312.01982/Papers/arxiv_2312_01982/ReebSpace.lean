module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Curry, Washington Mio, Tom Needham,
   Osman Berat Okutan, Florian Russold, "Stability and Approximations for Decorated Reeb
   Spaces", arXiv:2312.01982, https://arxiv.org/abs/2312.01982. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_01982/README.md.
-/

public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Continuum

/-!
# Reeb Spaces, Smoothings, Reeb Radius, Metrization, and Filtration Decorations

This module formalizes the foundational continuous theory of Reeb spaces, $\varepsilon$-smoothings,
the Reeb radius quasimetric, the symmetrized Reeb-space metric, and filtration decorations in Lean
with standard axioms.

Given a continuous map $f : X \to M$, the Reeb space $R_f$ is the quotient of $X$ identifying
points that belong to the same connected component of a fiber $f^{-1}(\{v\})$. When $M$ is a
metric space and $\varepsilon \ge 0$, the thickened space
$T_f^\varepsilon = \{(x, v) \in X \times M \mid d_M(f(x), v) \le \varepsilon\}$ with second-factor
projection $f^\varepsilon(x, v) = v$ induces the $\varepsilon$-smoothing map
$\pi_f^\varepsilon : X \to R_{f^\varepsilon}$ and its image $R_f^\varepsilon$.

On a compact, Hausdorff, connected, locally path-connected domain $X$, the Reeb radius
$\rho_f(x, y) = \inf_\gamma \sup_{t \in [0, 1]} d_M(f(x), f(\gamma(t)))$ characterizes closed-ball
preimage components and $\varepsilon$-smoothings, satisfies the directed triangle inequality,
separates Reeb fibers, is jointly continuous on $X \times X$, metrizes the quotient topology of
$R_f$ via $d_f([x], [y]) = 2 \max(\rho_f(x, y), \rho_f(y, x))$ without topology diamonds, is
bi-Lipschitz equivalent to the Bauer–Ge–Wang Reeb metric $\partial_f$, and defines the filtration
decoration $D_f : R_f \to \mathcal{F}_{\mathbb{R}}$ sending $[x]$ to $(X, \rho_f(x, \cdot))$.

## Main declarations

- `Papers.arxiv_2312_01982.TopologicalField`,
  `Papers.arxiv_2312_01982.TopologicalField.ofContinuous`:
  bundled $M$-fields $(X, f)$ with compact, Hausdorff, connected, locally path-connected carrier.
- `Papers.arxiv_2312_01982.reebRel`, `Papers.arxiv_2312_01982.reebSetoid`,
  `Papers.arxiv_2312_01982.ReebSpace`, `Papers.arxiv_2312_01982.reebQuotientMap`,
  `Papers.arxiv_2312_01982.reebInducedMap`: Reeb equivalence relation, quotient space $R_f$,
  quotient map $\pi_f$, and factored continuous map $\bar{f}$.
- `Papers.arxiv_2312_01982.ThickenedSpace`, `Papers.arxiv_2312_01982.thickenedMap`,
  `Papers.arxiv_2312_01982.reebSmoothingInclusion`, `Papers.arxiv_2312_01982.reebSmoothingMap`,
  `Papers.arxiv_2312_01982.ReebSmoothing`,
  `Papers.arxiv_2312_01982.reebSmoothingZeroHomeomorph`:
  $\varepsilon$-thickening $T_f^\varepsilon$, $\varepsilon$-smoothing $R_f^\varepsilon$, and
  the canonical homeomorphism $R_f^0 \simeq R_f$.
- `Papers.arxiv_2312_01982.pathReebCost`, `Papers.arxiv_2312_01982.reebRadius`,
  `Papers.arxiv_2312_01982.bauerReebDist`, `Papers.arxiv_2312_01982.exists_reebRadius_ne_symm`:
  Reeb radius $\rho_f$, Bauer–Ge–Wang Reeb distance $\partial_f$, comparison inequalities
  $\rho_f \le \partial_f \le 2\rho_f$, and an explicit asymmetry witness on $[0, 1]$.
- `Papers.arxiv_2312_01982.mem_connectedComponentIn_preimage_closedBall_iff_reebRadius_le`,
  `Papers.arxiv_2312_01982.reebSmoothingMap_eq_iff`: closed-ball component characterization of
  $\rho_f(x, y) \le r$ and Reeb-radius characterization of
  $\pi_f^\varepsilon(x) = \pi_f^\varepsilon(y)$.
- `Papers.arxiv_2312_01982.reebRadius_triangle`,
  `Papers.arxiv_2312_01982.reebRadius_eq_zero_iff`,
  `Papers.arxiv_2312_01982.reebRadius_congr`,
  `Papers.arxiv_2312_01982.continuous_reebRadius`,
  `Papers.arxiv_2312_01982.continuous_reebRadius_right`: quasimetric laws and continuity of
  $\rho_f$.
- `Papers.arxiv_2312_01982.reebSpaceDist`, `Papers.arxiv_2312_01982.instMetricSpaceReebSpace`,
  `Papers.arxiv_2312_01982.dist_reebQuotientMap`, `Papers.arxiv_2312_01982.bauerReebMetric`,
  `Papers.arxiv_2312_01982.filtrationDecorationTop`: topology-compatible metrization of $R_f$,
  bi-Lipschitz comparison with $\partial_f$, and filtration decoration $D_f$.

## Source correspondence

- Section 2.1: `TopologicalField`, `ReebSpace`, `reebQuotientMap`, `reebInducedMap`,
  `ThickenedSpace`, `thickenedMap`, `reebSmoothingMap`, `ReebSmoothing`,
  `reebSmoothing_zero_eq_univ`, `reebSmoothingZeroHomeomorph`.
- Section 2.2: `reebRadius`,
  `bauerReebDist`, `reebRadius_le_bauerReebDist`, `bauerReebDist_le_two_mul_reebRadius`,
  `exists_reebRadius_ne_symm`, `mem_connectedComponentIn_preimage_closedBall_iff_reebRadius_le`,
  `reebSmoothingMap_eq_iff`.
- Section 2.3:
  `reebRadius_triangle`, `reebRadius_eq_zero_iff`, `reebRadius_congr`, `reebSpaceDist`,
  `instMetricSpaceReebSpace`, `half_mul_dist_le_bauerReebMetric`, `bauerReebMetric_le_dist`,
  `exists_bauerReebMetric_ne_dist`.
- Section 2.4: `filtrationDecorationTop`,
  `filtrationDecorationTop_reebQuotientMap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_01982

open Filter Function Set Topology

/-- Scoped local path-connectedness instance on $[0, 1]$ via convexity of `Icc 0 1`. -/
scoped instance instLocallyPathConnectedSpaceUnitInterval :
    LocallyPathConnectedSpace unitInterval := by
  exact (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

/-! ### Bundled $M$-Fields -/

/-- A bundled $M$-field $(X, f) \in \mathcal{F}_M$, consisting of a compact, Hausdorff, connected,
locally path-connected topological space $X$ together with a continuous map $f : X \to M$. -/
structure TopologicalField.{u, v} (M : Type v) [TopologicalSpace M] :
    Type (max (u + 1) v) where
  /-- The underlying compact, Hausdorff, connected, locally path-connected domain $X$. -/
  carrier : Type u
  /-- The topology on `carrier`. -/
  [instTopologicalSpace : TopologicalSpace carrier]
  /-- Compactness of `carrier`. -/
  [instCompactSpace : CompactSpace carrier]
  /-- Hausdorff separation on `carrier`. -/
  [instT2Space : T2Space carrier]
  /-- Connectedness of `carrier`. -/
  [instConnectedSpace : ConnectedSpace carrier]
  /-- Local path-connectedness of `carrier`. -/
  [instLocallyPathConnectedSpace : LocallyPathConnectedSpace carrier]
  /-- The continuous field map $f : X \to M$. -/
  map : C(carrier, M)

universe u v

attribute [local instance]
  TopologicalField.instTopologicalSpace
  TopologicalField.instCompactSpace
  TopologicalField.instT2Space
  TopologicalField.instConnectedSpace
  TopologicalField.instLocallyPathConnectedSpace

/-- Construct a `TopologicalField M` from a continuous map $f : C(X, M)$ on a compact, Hausdorff,
connected, locally path-connected space $X$. -/
def TopologicalField.ofContinuous {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {M : Type v} [TopologicalSpace M]
    (f : C(X, M)) : TopologicalField.{u, v} M where
  carrier := X
  map := f

@[simp, grind =]
theorem TopologicalField.ofContinuous_carrier {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [ConnectedSpace X] [LocallyPathConnectedSpace X] {M : Type v} [TopologicalSpace M]
    (f : C(X, M)) : (TopologicalField.ofContinuous f).carrier = X :=
  rfl

@[simp, grind =]
theorem TopologicalField.ofContinuous_map {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [ConnectedSpace X] [LocallyPathConnectedSpace X] {M : Type v} [TopologicalSpace M]
    (f : C(X, M)) : (TopologicalField.ofContinuous f).map = f :=
  rfl

/-! ### Reeb Equivalence Relation and Reeb Space -/

section ReebQuotient

variable {X : Type u} [TopologicalSpace X]

private theorem isClosed_connectedComponentIn_of_isClosed {F : Set X} (hF : IsClosed F) (x : X) :
    IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · refine closure_subset_iff_isClosed.mp ?_
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (hF.closure_subset_iff.mpr (connectedComponentIn_subset F x))
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

variable {M : Type v} [TopologicalSpace M]

/-- Two points $x, y \in X$ are Reeb-equivalent with respect to $f : C(X, M)$ when $y$ lies in the
connected component of $x$ inside the fiber $f^{-1}(\{f(x)\})$. -/
def reebRel (f : C(X, M)) (x y : X) : Prop :=
  y ∈ connectedComponentIn (f ⁻¹' {f x}) x

/-- Unfolding characterization of `reebRel`. -/
theorem reebRel_def (f : C(X, M)) (x y : X) :
    reebRel f x y ↔ y ∈ connectedComponentIn (f ⁻¹' {f x}) x :=
  Iff.rfl

/-- Reeb-equivalent points lie in the same fiber of $f$. -/
theorem eq_of_reebRel {f : C(X, M)} {x y : X} (h : reebRel f x y) : f x = f y :=
  (mem_singleton_iff.mp (connectedComponentIn_subset (f ⁻¹' {f x}) x h)).symm

/-- Reflexivity of the Reeb relation. -/
@[refl]
theorem reebRel_refl (f : C(X, M)) (x : X) : reebRel f x x :=
  mem_connectedComponentIn (mem_singleton (f x))

/-- Symmetry of the Reeb relation. -/
@[symm]
theorem reebRel_symm {f : C(X, M)} {x y : X} (h : reebRel f x y) : reebRel f y x := by
  have hxy : f x = f y := eq_of_reebRel h
  have hcomp : connectedComponentIn (f ⁻¹' {f x}) x = connectedComponentIn (f ⁻¹' {f x}) y :=
    connectedComponentIn_eq h
  change x ∈ connectedComponentIn (f ⁻¹' {f y}) y
  rw [← hxy, ← hcomp]
  exact reebRel_refl f x

/-- Transitivity of the Reeb relation. -/
@[trans]
theorem reebRel_trans {f : C(X, M)} {x y z : X} (hxy : reebRel f x y) (hyz : reebRel f y z) :
    reebRel f x z := by
  have hfx : f x = f y := eq_of_reebRel hxy
  have hcomp : connectedComponentIn (f ⁻¹' {f x}) x = connectedComponentIn (f ⁻¹' {f x}) y :=
    connectedComponentIn_eq hxy
  change z ∈ connectedComponentIn (f ⁻¹' {f x}) x
  rw [hcomp, hfx]
  exact hyz

/-- The setoid on $X$ identifying points in the same connected component of a level set of $f$. -/
def reebSetoid (f : C(X, M)) : Setoid X where
  r := reebRel f
  iseqv := by exact ⟨reebRel_refl f, reebRel_symm, reebRel_trans⟩

/-- Unfolding characterization of `(reebSetoid f).r`. -/
theorem reebSetoid_rel_iff (f : C(X, M)) (x y : X) : (reebSetoid f).r x y ↔ reebRel f x y :=
  Iff.rfl

/-- The Reeb space $R_f = X / {\sim}$ of a continuous map $f : C(X, M)$. -/
def ReebSpace (f : C(X, M)) : Type u :=
  Quotient (reebSetoid f)

/-- The quotient topology on `ReebSpace f` coinduced from $X$. -/
@[instance_reducible]
instance instTopologicalSpaceReebSpace (f : C(X, M)) : TopologicalSpace (ReebSpace f) :=
  instTopologicalSpaceQuotient

/-- `ReebSpace f` is nonempty whenever $X$ is nonempty. -/
instance instNonemptyReebSpace [Nonempty X] (f : C(X, M)) : Nonempty (ReebSpace f) := by
  exact Nonempty.map (Quotient.mk (reebSetoid f)) inferInstance

/-- `ReebSpace f` is a subsingleton whenever $X$ is a subsingleton. -/
instance instSubsingletonReebSpace [Subsingleton X] (f : C(X, M)) : Subsingleton (ReebSpace f) := by
  exact inferInstanceAs (Subsingleton (Quotient (reebSetoid f)))

/-- `ReebSpace f` is compact whenever $X$ is compact. -/
instance instCompactSpaceReebSpace [CompactSpace X] (f : C(X, M)) : CompactSpace (ReebSpace f) := by
  exact Quotient.compactSpace

/-- `ReebSpace f` is connected whenever $X$ is connected. -/
instance instConnectedSpaceReebSpace [ConnectedSpace X] (f : C(X, M)) :
    ConnectedSpace (ReebSpace f) := by
  exact (Quotient.mk_surjective (s := reebSetoid f)).connectedSpace continuous_coinduced_rng

/-- `ReebSpace f` is locally path-connected whenever $X$ is locally path-connected. -/
instance instLocallyPathConnectedSpaceReebSpace [LocallyPathConnectedSpace X] (f : C(X, M)) :
    LocallyPathConnectedSpace (ReebSpace f) := by
  exact Quotient.locallyPathConnectedSpace

/-- The canonical Reeb quotient map $\pi_f : C(X, R_f)$. -/
def reebQuotientMap (f : C(X, M)) : C(X, ReebSpace f) :=
  ⟨Quotient.mk (reebSetoid f), by exact continuous_quotient_mk'⟩

/-- `reebQuotientMap f` is a topological quotient map. -/
theorem isQuotientMap_reebQuotientMap (f : C(X, M)) : IsQuotientMap (reebQuotientMap f) :=
  isQuotientMap_quotient_mk'

/-- `reebQuotientMap f` is surjective. -/
theorem reebQuotientMap_surjective (f : C(X, M)) : Surjective (reebQuotientMap f) :=
  Quotient.mk_surjective

@[simp, grind =]
theorem reebQuotientMap_eq_iff (f : C(X, M)) {x y : X} :
    reebQuotientMap f x = reebQuotientMap f y ↔ reebRel f x y :=
  Quotient.eq

/-- Quotient induction principle for `ReebSpace f`. -/
theorem ReebSpace.ind {f : C(X, M)} {P : ReebSpace f → Prop}
    (h : ∀ x : X, P (reebQuotientMap f x)) (q : ReebSpace f) : P q :=
  Quotient.ind h q

/-- Descend a function $\varphi : X \to \alpha$ constant on Reeb classes to `ReebSpace f`. -/
def ReebSpace.lift {α : Sort*} (f : C(X, M)) (φ : X → α)
    (hφ : ∀ x y : X, reebQuotientMap f x = reebQuotientMap f y → φ x = φ y) : ReebSpace f → α :=
  Quotient.lift φ (by intro x y hxy; exact hφ x y (Quotient.sound hxy))

@[simp, grind =]
theorem ReebSpace.lift_reebQuotientMap {α : Sort*} (f : C(X, M)) (φ : X → α)
    (hφ : ∀ x y : X, reebQuotientMap f x = reebQuotientMap f y → φ x = φ y) (x : X) :
    ReebSpace.lift f φ hφ (reebQuotientMap f x) = φ x :=
  rfl

/-- The continuous map $\bar{f} : C(R_f, M)$ induced by factoring $f : C(X, M)$ through $R_f$. -/
def reebInducedMap (f : C(X, M)) : C(ReebSpace f, M) :=
  ⟨Quotient.lift f (by intro _ _ h; exact eq_of_reebRel h),
    by exact continuous_quot_lift _ f.continuous⟩

@[simp, grind =]
theorem reebInducedMap_reebQuotientMap (f : C(X, M)) (x : X) :
    reebInducedMap f (reebQuotientMap f x) = f x :=
  rfl

@[simp, grind =]
theorem reebInducedMap_comp_reebQuotientMap (f : C(X, M)) :
    (reebInducedMap f).comp (reebQuotientMap f) = f := by
  ext x
  rfl

end ReebQuotient

/-! ### $\varepsilon$-Smoothing of Reeb Spaces -/

section ReebSmoothing

variable {X : Type u} [TopologicalSpace X]

section PseudoMetric

variable {M : Type v} [PseudoMetricSpace M]

/-- The $\varepsilon$-thickened space
$T_f^\varepsilon = \{(x, v) \in X \times M \mid d_M(f(x), v) \le \varepsilon\}$. -/
def ThickenedSpace (f : C(X, M)) (ε : ℝ) : Type (max u v) :=
  {p : X × M // dist (f p.1) p.2 ≤ ε}

@[ext]
theorem ThickenedSpace.ext {f : C(X, M)} {ε : ℝ} {p q : ThickenedSpace f ε} (h : p.1 = q.1) :
    p = q :=
  Subtype.ext h

/-- Subspace topology on `ThickenedSpace f ε` inherited from $X \times M$. -/
@[instance_reducible]
instance instTopologicalSpaceThickenedSpace (f : C(X, M)) (ε : ℝ) :
    TopologicalSpace (ThickenedSpace f ε) :=
  instTopologicalSpaceSubtype

/-- The second-coordinate continuous map $f^\varepsilon : C(T_f^\varepsilon, M)$ sending
$(x, v) \mapsto v$. -/
def thickenedMap (f : C(X, M)) (ε : ℝ) : C(ThickenedSpace f ε, M) :=
  ⟨fun p ↦ p.1.2, by exact continuous_snd.comp continuous_subtype_val⟩

@[simp, grind =]
theorem thickenedMap_apply (f : C(X, M)) (ε : ℝ) (p : ThickenedSpace f ε) :
    thickenedMap f ε p = p.1.2 :=
  rfl

/-- Graph inclusion $X \hookrightarrow T_f^\varepsilon$ sending $x \mapsto (x, f(x))$ for
$\varepsilon \ge 0$. -/
def reebSmoothingInclusion (f : C(X, M)) {ε : ℝ} (hε : 0 ≤ ε) : C(X, ThickenedSpace f ε) :=
  ⟨fun x ↦ ⟨(x, f x), by simpa using hε⟩,
    by exact (continuous_id.prodMk f.continuous).subtype_mk fun x ↦ by simpa using hε⟩

@[simp, grind =]
theorem reebSmoothingInclusion_coe (f : C(X, M)) {ε : ℝ} (hε : 0 ≤ ε) (x : X) :
    (reebSmoothingInclusion f hε x).1 = (x, f x) :=
  rfl

@[simp, grind =]
theorem thickenedMap_reebSmoothingInclusion (f : C(X, M)) {ε : ℝ} (hε : 0 ≤ ε) (x : X) :
    thickenedMap f ε (reebSmoothingInclusion f hε x) = f x :=
  rfl

/-- The $\varepsilon$-smoothing map $\pi_f^\varepsilon : C(X, R_{f^\varepsilon})$ sending
$x \mapsto [(x, f(x))]$ in $R_{f^\varepsilon}$. -/
def reebSmoothingMap (f : C(X, M)) {ε : ℝ} (hε : 0 ≤ ε) : C(X, ReebSpace (thickenedMap f ε)) :=
  (reebQuotientMap (thickenedMap f ε)).comp (reebSmoothingInclusion f hε)

/-- Unfolding formula for `reebSmoothingMap`. -/
theorem reebSmoothingMap_apply (f : C(X, M)) {ε : ℝ} (hε : 0 ≤ ε) (x : X) :
    reebSmoothingMap f hε x = reebQuotientMap (thickenedMap f ε) (reebSmoothingInclusion f hε x) :=
  rfl

/-- The $\varepsilon$-smoothed Reeb space $R_f^\varepsilon \subseteq R_{f^\varepsilon}$, defined as
the image of $X$ under $\pi_f^\varepsilon$. -/
def ReebSmoothing (f : C(X, M)) {ε : ℝ} (hε : 0 ≤ ε) : Set (ReebSpace (thickenedMap f ε)) :=
  range (reebSmoothingMap f hε)

/-- Unfolding characterization of membership in `ReebSmoothing f hε`. -/
theorem mem_reebSmoothing_iff (f : C(X, M)) {ε : ℝ} (hε : 0 ≤ ε)
    (q : ReebSpace (thickenedMap f ε)) :
    q ∈ ReebSmoothing f hε ↔ ∃ x : X, reebSmoothingMap f hε x = q :=
  Iff.rfl

end PseudoMetric

section ZeroSmoothing

variable {M : Type v} [MetricSpace M]

private theorem reebSmoothingInclusion_zero_fst (f : C(X, M)) (p : ThickenedSpace f 0) :
    reebSmoothingInclusion f (le_refl (0 : ℝ)) p.1.1 = p :=
  ThickenedSpace.ext (Prod.ext rfl (dist_le_zero.mp p.2))

private theorem reebRel_thickenedMap_zero_iff (f : C(X, M)) (x y : X) :
    reebRel f x y ↔
      reebRel (thickenedMap f 0) (reebSmoothingInclusion f (le_refl (0 : ℝ)) x)
        (reebSmoothingInclusion f (le_refl (0 : ℝ)) y) := by
  let i₀ := reebSmoothingInclusion f (le_refl (0 : ℝ))
  let r₀ : ThickenedSpace f 0 → X := fun p ↦ p.1.1
  have hr₀ : Continuous r₀ := continuous_fst.comp continuous_subtype_val
  constructor
  · intro h
    have himg : i₀ '' (f ⁻¹' {f x}) ⊆ thickenedMap f 0 ⁻¹' {thickenedMap f 0 (i₀ x)} := by
      rintro _ ⟨z, hz, rfl⟩
      simpa [i₀] using hz
    exact connectedComponentIn_mono (i₀ x) himg
      (i₀.continuous.continuousOn.mapsTo_connectedComponentIn (mem_singleton (f x)) h)
  · intro h
    have himg :
        r₀ '' (thickenedMap f 0 ⁻¹' {thickenedMap f 0 (i₀ x)}) ⊆ f ⁻¹' {f x} := by
      rintro _ ⟨p, hp, rfl⟩
      have hfp : f p.1.1 = p.1.2 := dist_le_zero.mp p.2
      have hp' : p.1.2 = f x := hp
      simpa [r₀] using hfp.trans hp'
    have hx_mem : i₀ x ∈ thickenedMap f 0 ⁻¹' {thickenedMap f 0 (i₀ x)} := mem_singleton _
    have hmap := hr₀.continuousOn.mapsTo_connectedComponentIn hx_mem h
    exact connectedComponentIn_mono x himg hmap

/-- At $\varepsilon = 0$, the smoothing map $\pi_f^0$ is surjective, so $R_f^0 = R_{f^0}$. -/
@[simp]
theorem reebSmoothing_zero_eq_univ (f : C(X, M)) :
    ReebSmoothing f (le_refl (0 : ℝ)) = univ := by
  apply eq_univ_of_forall
  intro q
  induction q using ReebSpace.ind with
  | h p =>
    refine ⟨p.1.1, ?_⟩
    rw [reebSmoothingMap_apply, reebSmoothingInclusion_zero_fst f p]

/-- Canonical homeomorphism $R_f^0 \simeq R_f$ identifying the $0$-smoothed Reeb space with the
Reeb space itself. -/
def reebSmoothingZeroHomeomorph (f : C(X, M)) :
    ReebSmoothing f (le_refl (0 : ℝ)) ≃ₜ ReebSpace f where
  toFun q := ReebSpace.lift (thickenedMap f 0) (fun p ↦ reebQuotientMap f p.1.1)
    (by
      intro p₁ p₂ hp
      rw [reebQuotientMap_eq_iff] at hp ⊢
      rw [reebRel_thickenedMap_zero_iff]
      rwa [reebSmoothingInclusion_zero_fst f p₁, reebSmoothingInclusion_zero_fst f p₂]) q.1
  invFun := ReebSpace.lift f
    (fun x : X ↦ (⟨reebSmoothingMap f (le_refl (0 : ℝ)) x, ⟨x, rfl⟩⟩ :
      ReebSmoothing f (le_refl (0 : ℝ))))
    (by
      intro x y hxy
      apply Subtype.ext
      dsimp only
      rw [reebSmoothingMap_apply, reebSmoothingMap_apply, reebQuotientMap_eq_iff]
      rw [reebQuotientMap_eq_iff] at hxy
      exact (reebRel_thickenedMap_zero_iff f x y).mp hxy)
  left_inv := by
    rintro ⟨q, hq⟩
    induction q using ReebSpace.ind with
    | h p =>
      apply Subtype.ext
      dsimp only
      change reebSmoothingMap f (le_refl (0 : ℝ)) p.1.1 = reebQuotientMap (thickenedMap f 0) p
      rw [reebSmoothingMap_apply, reebSmoothingInclusion_zero_fst f p]
  right_inv := by
    intro q
    induction q using ReebSpace.ind with
    | h x => rfl
  continuous_toFun := by
    have hφ : Continuous (ReebSpace.lift (thickenedMap f 0) (fun p ↦ reebQuotientMap f p.1.1)
        (fun p₁ p₂ hp ↦ by
          rw [reebQuotientMap_eq_iff] at hp ⊢
          rw [reebRel_thickenedMap_zero_iff]
          rwa [reebSmoothingInclusion_zero_fst f p₁, reebSmoothingInclusion_zero_fst f p₂])) :=
      (isQuotientMap_reebQuotientMap (thickenedMap f 0)).continuous_iff.mpr
        ((reebQuotientMap f).continuous.comp (continuous_fst.comp continuous_subtype_val))
    exact hφ.comp continuous_subtype_val
  continuous_invFun := by
    rw [(isQuotientMap_reebQuotientMap f).continuous_iff]
    exact (reebSmoothingMap f (le_refl (0 : ℝ))).continuous.subtype_mk _

@[simp, grind =]
theorem reebSmoothingZeroHomeomorph_apply_reebSmoothingMap (f : C(X, M)) (x : X) :
    reebSmoothingZeroHomeomorph f ⟨reebSmoothingMap f (le_refl (0 : ℝ)) x, ⟨x, rfl⟩⟩ =
      reebQuotientMap f x :=
  rfl

@[simp, grind =]
theorem reebSmoothingZeroHomeomorph_symm_reebQuotientMap (f : C(X, M)) (x : X) :
    (reebSmoothingZeroHomeomorph f).symm (reebQuotientMap f x) =
      ⟨reebSmoothingMap f (le_refl (0 : ℝ)) x, ⟨x, rfl⟩⟩ :=
  rfl

end ZeroSmoothing

end ReebSmoothing

/-! ### Reeb Radius and Bauer–Ge–Wang Reeb Distance -/

section ReebRadiusBasic

variable {X : Type u} [TopologicalSpace X] {M : Type v} [PseudoMetricSpace M]

/-- Maximum excursion $\sup_{t \in [0, 1]} d_M(f(x), f(\gamma(t)))$ from the starting value $f(x)$
along a continuous path $\gamma$ from $x$ to $y$. -/
noncomputable def pathReebCost (f : C(X, M)) {x y : X} (γ : Path x y) : ℝ :=
  sSup (range fun t : unitInterval ↦ dist (f x) (f (γ t)))

private theorem bddAbove_range_dist_path (f : C(X, M)) {x y : X} (γ : Path x y) :
    BddAbove (range fun t : unitInterval ↦ dist (f x) (f (γ t))) :=
  (isCompact_range (continuous_const.dist (f.continuous.comp γ.continuous))).bddAbove

/-- At every time $t \in [0, 1]$, $d_M(f(x), f(\gamma(t))) \le \mathrm{pathReebCost}(f, \gamma)$. -/
theorem dist_le_pathReebCost (f : C(X, M)) {x y : X} (γ : Path x y) (t : unitInterval) :
    dist (f x) (f (γ t)) ≤ pathReebCost f γ :=
  le_csSup (bddAbove_range_dist_path f γ) (mem_range_self t)

/-- `pathReebCost f γ` is nonnegative. -/
theorem pathReebCost_nonneg (f : C(X, M)) {x y : X} (γ : Path x y) : 0 ≤ pathReebCost f γ := by
  have h0 := dist_le_pathReebCost f γ 0
  simpa using h0

/-- Endpoint distance is bounded by `pathReebCost f γ`. -/
theorem dist_endpoints_le_pathReebCost (f : C(X, M)) {x y : X} (γ : Path x y) :
    dist (f x) (f y) ≤ pathReebCost f γ := by
  simpa using dist_le_pathReebCost f γ 1

/-- Universal upper-bound characterization of `pathReebCost f γ`. -/
theorem pathReebCost_le_iff (f : C(X, M)) {x y : X} (γ : Path x y) {c : ℝ} :
    pathReebCost f γ ≤ c ↔ ∀ t : unitInterval, dist (f x) (f (γ t)) ≤ c :=
  ⟨fun h t ↦ (dist_le_pathReebCost f γ t).trans h,
    fun h ↦ csSup_le (range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact h t)⟩

@[simp, grind =]
theorem pathReebCost_refl (f : C(X, M)) (x : X) : pathReebCost f (Path.refl x) = 0 :=
  le_antisymm ((pathReebCost_le_iff f (Path.refl x)).mpr fun _ ↦ by simp)
    (pathReebCost_nonneg f (Path.refl x))

/-- Subadditivity of `pathReebCost` under path concatenation. -/
theorem pathReebCost_trans (f : C(X, M)) {x y z : X} (α : Path x y) (β : Path y z) :
    pathReebCost f (α.trans β) ≤ pathReebCost f α + pathReebCost f β := by
  rw [pathReebCost_le_iff]
  intro t
  have ht : (α.trans β) t ∈ range α ∪ range β := by
    rw [← Path.trans_range]
    exact mem_range_self t
  rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]
    exact (dist_le_pathReebCost f α s).trans
      (le_add_of_nonneg_right (pathReebCost_nonneg f β))
  · rw [← hs]
    exact (dist_triangle (f x) (f y) (f (β s))).trans
      (add_le_add (dist_endpoints_le_pathReebCost f α) (dist_le_pathReebCost f β s))

/-- The Reeb radius $\rho_f(x, y) = \inf_\gamma \sup_{t \in [0, 1]} d_M(f(x), f(\gamma(t)))$,
infimized over all continuous paths $\gamma : [0, 1] \to X$ from $x$ to $y$. -/
noncomputable def reebRadius (f : C(X, M)) (x y : X) : ℝ :=
  sInf (range (pathReebCost f (x := x) (y := y)))

/-- Unfolding characterization of `reebRadius`. -/
theorem reebRadius_def (f : C(X, M)) (x y : X) :
    reebRadius f x y = sInf (range (pathReebCost f (x := x) (y := y))) :=
  rfl

/-- The Bauer–Ge–Wang Reeb distance $\partial_f(x, y) = \inf_\gamma \mathrm{diam}(f(\gamma([0,1])))$
infimized over all continuous paths $\gamma$ from $x$ to $y$. -/
noncomputable def bauerReebDist (f : C(X, M)) (x y : X) : ℝ :=
  sInf (range fun γ : Path x y ↦ Metric.diam (range fun t : unitInterval ↦ f (γ t)))

/-- Unfolding characterization of `bauerReebDist`. -/
theorem bauerReebDist_def (f : C(X, M)) (x y : X) :
    bauerReebDist f x y =
      sInf (range fun γ : Path x y ↦ Metric.diam (range fun t : unitInterval ↦ f (γ t))) :=
  rfl

/-- The set of path Reeb costs between $x$ and $y$ is bounded below by $0$. -/
theorem bddBelow_range_pathReebCost (f : C(X, M)) (x y : X) :
    BddBelow (range (pathReebCost f (x := x) (y := y))) :=
  ⟨0, by rintro _ ⟨γ, rfl⟩; exact pathReebCost_nonneg f γ⟩

private theorem bddBelow_range_diam_path (f : C(X, M)) (x y : X) :
    BddBelow (range fun γ : Path x y ↦ Metric.diam (range fun t : unitInterval ↦ f (γ t))) :=
  ⟨0, by rintro _ ⟨_, rfl⟩; exact Metric.diam_nonneg⟩

private theorem range_map_path_symm (f : C(X, M)) {x y : X} (γ : Path x y) :
    (range fun t : unitInterval ↦ f (γ.symm t)) = range fun t : unitInterval ↦ f (γ t) := by
  ext v
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨unitInterval.symm t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨unitInterval.symm t, by simp⟩

/-- Any path $\gamma$ from $x$ to $y$ bounds $\rho_f(x, y)$ from above. -/
theorem reebRadius_le_pathReebCost (f : C(X, M)) {x y : X} (γ : Path x y) :
    reebRadius f x y ≤ pathReebCost f γ :=
  csInf_le (bddBelow_range_pathReebCost f x y) (mem_range_self γ)

/-- Any path $\gamma$ from $x$ to $y$ bounds $\partial_f(x, y)$ from above by the diameter of its
image under $f$. -/
theorem bauerReebDist_le_diam (f : C(X, M)) {x y : X} (γ : Path x y) :
    bauerReebDist f x y ≤ Metric.diam (range fun t : unitInterval ↦ f (γ t)) :=
  csInf_le (bddBelow_range_diam_path f x y) (mem_range_self γ)

section PathConnectedDomain

variable [ConnectedSpace X] [LocallyPathConnectedSpace X]

private theorem nonempty_path (x y : X) : Nonempty (Path x y) := by
  have : PathConnectedSpace X := .of_locallyPathConnectedSpace
  exact PathConnectedSpace.joined x y

/-- Universal lower-bound characterization of `reebRadius f x y`. -/
theorem le_reebRadius_iff (f : C(X, M)) {x y : X} {c : ℝ} :
    c ≤ reebRadius f x y ↔ ∀ γ : Path x y, c ≤ pathReebCost f γ := by
  have : Nonempty (Path x y) := nonempty_path x y
  rw [reebRadius, le_csInf_iff (bddBelow_range_pathReebCost f x y) (range_nonempty _)]
  exact ⟨fun h γ ↦ h _ (mem_range_self γ), by rintro h _ ⟨γ, rfl⟩; exact h γ⟩

/-- Strict upper bounds on `reebRadius f x y` are witnessed by concrete paths. -/
theorem exists_path_pathReebCost_lt_of_reebRadius_lt {f : C(X, M)} {x y : X} {r : ℝ}
    (h : reebRadius f x y < r) : ∃ γ : Path x y, pathReebCost f γ < r := by
  have : Nonempty (Path x y) := nonempty_path x y
  obtain ⟨_, ⟨γ, rfl⟩, hγ⟩ :=
    (csInf_lt_iff (bddBelow_range_pathReebCost f x y) (range_nonempty _)).mp h
  exact ⟨γ, hγ⟩

/-- `reebRadius f x y` is nonnegative. -/
theorem reebRadius_nonneg (f : C(X, M)) (x y : X) : 0 ≤ reebRadius f x y :=
  (le_reebRadius_iff f).mpr fun γ ↦ pathReebCost_nonneg f γ

@[simp, grind =]
theorem reebRadius_self (f : C(X, M)) (x : X) : reebRadius f x x = 0 :=
  le_antisymm ((reebRadius_le_pathReebCost f (Path.refl x)).trans_eq (pathReebCost_refl f x))
    (reebRadius_nonneg f x x)

/-- Distance in $M$ between $f(x)$ and $f(y)$ is bounded above by $\rho_f(x, y)$. -/
theorem dist_map_le_reebRadius (f : C(X, M)) (x y : X) : dist (f x) (f y) ≤ reebRadius f x y :=
  (le_reebRadius_iff f).mpr fun γ ↦ dist_endpoints_le_pathReebCost f γ

/-- Directed triangle inequality for the Reeb radius:
$\rho_f(x, z) \le \rho_f(x, y) + \rho_f(y, z)$. -/
theorem reebRadius_triangle (f : C(X, M)) (x y z : X) :
    reebRadius f x z ≤ reebRadius f x y + reebRadius f y z := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨α, hα⟩ := exists_path_pathReebCost_lt_of_reebRadius_lt
    (lt_add_of_pos_right (reebRadius f x y) hε2)
  obtain ⟨β, hβ⟩ := exists_path_pathReebCost_lt_of_reebRadius_lt
    (lt_add_of_pos_right (reebRadius f y z) hε2)
  calc
    reebRadius f x z ≤ pathReebCost f (α.trans β) := reebRadius_le_pathReebCost f (α.trans β)
    _ ≤ pathReebCost f α + pathReebCost f β := pathReebCost_trans f α β
    _ < reebRadius f x y + reebRadius f y z + ε := by linarith

/-- Four-point Lipschitz bound for `reebRadius`:
$|\rho_f(x, y) - \rho_f(x', y')| \le \max(\rho_f(x, x'), \rho_f(x', x))
+ \max(\rho_f(y, y'), \rho_f(y', y))$. -/
theorem abs_reebRadius_sub_le (f : C(X, M)) (x y x' y' : X) :
    |reebRadius f x y - reebRadius f x' y'| ≤
      max (reebRadius f x x') (reebRadius f x' x) +
        max (reebRadius f y y') (reebRadius f y' y) := by
  rw [abs_le]
  have h1 := reebRadius_triangle f x x' y
  have h2 := reebRadius_triangle f x' y' y
  have h3 := reebRadius_triangle f x' x y'
  have h4 := reebRadius_triangle f x y y'
  have hm1 := le_max_left (reebRadius f x x') (reebRadius f x' x)
  have hm2 := le_max_right (reebRadius f x x') (reebRadius f x' x)
  have hm3 := le_max_left (reebRadius f y y') (reebRadius f y' y)
  have hm4 := le_max_right (reebRadius f y y') (reebRadius f y' y)
  constructor <;> linarith

/-- Universal lower-bound characterization of `bauerReebDist f x y`. -/
theorem le_bauerReebDist_iff (f : C(X, M)) {x y : X} {c : ℝ} :
    c ≤ bauerReebDist f x y ↔
      ∀ γ : Path x y, c ≤ Metric.diam (range fun t : unitInterval ↦ f (γ t)) := by
  have : Nonempty (Path x y) := nonempty_path x y
  rw [bauerReebDist, le_csInf_iff (bddBelow_range_diam_path f x y) (range_nonempty _)]
  exact ⟨fun h γ ↦ h _ (mem_range_self γ), by rintro h _ ⟨γ, rfl⟩; exact h γ⟩

/-- Strict upper bounds on `bauerReebDist f x y` are witnessed by concrete paths. -/
theorem exists_path_diam_lt_of_bauerReebDist_lt {f : C(X, M)} {x y : X} {r : ℝ}
    (h : bauerReebDist f x y < r) :
    ∃ γ : Path x y, Metric.diam (range fun t : unitInterval ↦ f (γ t)) < r := by
  have : Nonempty (Path x y) := nonempty_path x y
  obtain ⟨_, ⟨γ, rfl⟩, hγ⟩ :=
    (csInf_lt_iff (bddBelow_range_diam_path f x y) (range_nonempty _)).mp h
  exact ⟨γ, hγ⟩

/-- `bauerReebDist f x y` is nonnegative. -/
theorem bauerReebDist_nonneg (f : C(X, M)) (x y : X) : 0 ≤ bauerReebDist f x y :=
  (le_bauerReebDist_iff f).mpr fun _ ↦ Metric.diam_nonneg

@[simp, grind =]
theorem bauerReebDist_self (f : C(X, M)) (x : X) : bauerReebDist f x x = 0 := by
  refine le_antisymm ?_ (bauerReebDist_nonneg f x x)
  refine (bauerReebDist_le_diam f (Path.refl x)).trans ?_
  refine Metric.diam_le_of_forall_dist_le le_rfl ?_
  rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
  simp

/-- Symmetry of the Bauer–Ge–Wang Reeb distance $\partial_f(x, y) = \partial_f(y, x)$. -/
theorem bauerReebDist_comm (f : C(X, M)) (x y : X) :
    bauerReebDist f x y = bauerReebDist f y x := by
  refine le_antisymm ?_ ?_
  · refine (le_bauerReebDist_iff f).mpr fun γ ↦ ?_
    rw [← range_map_path_symm f γ]
    exact bauerReebDist_le_diam f γ.symm
  · refine (le_bauerReebDist_iff f).mpr fun γ ↦ ?_
    rw [← range_map_path_symm f γ]
    exact bauerReebDist_le_diam f γ.symm

/-- Lower comparison $\rho_f(x, y) \le \partial_f(x, y)$ between Reeb radius and Bauer–Ge–Wang
Reeb distance. -/
theorem reebRadius_le_bauerReebDist (f : C(X, M)) (x y : X) :
    reebRadius f x y ≤ bauerReebDist f x y := by
  refine (le_bauerReebDist_iff f).mpr fun γ ↦ (reebRadius_le_pathReebCost f γ).trans ?_
  rw [pathReebCost_le_iff]
  intro t
  have hbdd : Bornology.IsBounded (range fun s : unitInterval ↦ f (γ s)) :=
    (isCompact_range (f.continuous.comp γ.continuous)).isBounded
  exact Metric.dist_le_diam_of_mem hbdd ⟨0, by simp⟩ (mem_range_self t)

/-- Upper comparison $\partial_f(x, y) \le 2\rho_f(x, y)$ between Bauer–Ge–Wang Reeb distance and
Reeb radius. -/
theorem bauerReebDist_le_two_mul_reebRadius (f : C(X, M)) (x y : X) :
    bauerReebDist f x y ≤ 2 * reebRadius f x y := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨γ, hγ⟩ := exists_path_pathReebCost_lt_of_reebRadius_lt
    (lt_add_of_pos_right (reebRadius f x y) (half_pos hε))
  have hdiam : Metric.diam (range fun t : unitInterval ↦ f (γ t)) ≤ 2 * pathReebCost f γ := by
    refine Metric.diam_le_of_forall_dist_le (mul_nonneg zero_le_two (pathReebCost_nonneg f γ)) ?_
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    calc
      dist (f (γ s)) (f (γ t)) ≤ dist (f (γ s)) (f x) + dist (f x) (f (γ t)) :=
        dist_triangle _ _ _
      _ = dist (f x) (f (γ s)) + dist (f x) (f (γ t)) := by rw [dist_comm (f (γ s)) (f x)]
      _ ≤ pathReebCost f γ + pathReebCost f γ :=
        add_le_add (dist_le_pathReebCost f γ s) (dist_le_pathReebCost f γ t)
      _ = 2 * pathReebCost f γ := by ring
  linarith [bauerReebDist_le_diam f γ]

/-- Triangle inequality for the Bauer–Ge–Wang Reeb distance. -/
theorem bauerReebDist_triangle (f : C(X, M)) (x y z : X) :
    bauerReebDist f x z ≤ bauerReebDist f x y + bauerReebDist f y z := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨α, hα⟩ := exists_path_diam_lt_of_bauerReebDist_lt
    (lt_add_of_pos_right (bauerReebDist f x y) hε2)
  obtain ⟨β, hβ⟩ := exists_path_diam_lt_of_bauerReebDist_lt
    (lt_add_of_pos_right (bauerReebDist f y z) hε2)
  let Sα := range fun t : unitInterval ↦ f (α t)
  let Sβ := range fun t : unitInterval ↦ f (β t)
  have hbα : Bornology.IsBounded Sα :=
    (isCompact_range (f.continuous.comp α.continuous)).isBounded
  have hbβ : Bornology.IsBounded Sβ :=
    (isCompact_range (f.continuous.comp β.continuous)).isBounded
  have hyα : f y ∈ Sα := ⟨1, by simp⟩
  have hyβ : f y ∈ Sβ := ⟨0, by simp⟩
  have hdiam : Metric.diam (range fun t : unitInterval ↦ f ((α.trans β) t)) ≤
      Metric.diam Sα + Metric.diam Sβ := by
    refine Metric.diam_le_of_forall_dist_le
      (add_nonneg Metric.diam_nonneg Metric.diam_nonneg) ?_
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    dsimp only
    have hs : (α.trans β) s ∈ range α ∪ range β := by
      rw [← Path.trans_range]; exact mem_range_self s
    have ht : (α.trans β) t ∈ range α ∪ range β := by
      rw [← Path.trans_range]; exact mem_range_self t
    rcases hs with ⟨s', hs'⟩ | ⟨s', hs'⟩ <;> rcases ht with ⟨t', ht'⟩ | ⟨t', ht'⟩
    · rw [← hs', ← ht']
      exact (Metric.dist_le_diam_of_mem hbα (mem_range_self s') (mem_range_self t')).trans
        (le_add_of_nonneg_right Metric.diam_nonneg)
    · rw [← hs', ← ht']
      exact (dist_triangle _ (f y) _).trans
        (add_le_add (Metric.dist_le_diam_of_mem hbα (mem_range_self s') hyα)
          (Metric.dist_le_diam_of_mem hbβ hyβ (mem_range_self t')))
    · rw [← hs', ← ht']
      refine (dist_triangle _ (f y) _).trans ?_
      have h1 := Metric.dist_le_diam_of_mem hbβ (mem_range_self s') hyβ
      have h2 := Metric.dist_le_diam_of_mem hbα hyα (mem_range_self t')
      linarith
    · rw [← hs', ← ht']
      exact (Metric.dist_le_diam_of_mem hbβ (mem_range_self s') (mem_range_self t')).trans
        (le_add_of_nonneg_left Metric.diam_nonneg)
  linarith [bauerReebDist_le_diam f (α.trans β)]

end PathConnectedDomain

/-! ### Continuity of the Reeb Radius -/

private theorem reebRadius_bounds_of_mem_pathComponentIn_ball (f : C(X, M)) {z₀ z : X} {r : ℝ}
    (hz : z ∈ pathComponentIn (f ⁻¹' Metric.ball (f z₀) r) z₀) :
    reebRadius f z₀ z ≤ r ∧ reebRadius f z z₀ ≤ 2 * r := by
  obtain ⟨γ, hγ⟩ := hz
  have hle : ∀ t : unitInterval, dist (f (γ t)) (f z₀) ≤ r := fun t ↦ (hγ t).le
  refine ⟨(reebRadius_le_pathReebCost f γ).trans ?_,
    (reebRadius_le_pathReebCost f γ.symm).trans ?_⟩
  · rw [pathReebCost_le_iff]
    intro t
    rw [dist_comm]
    exact hle t
  · rw [pathReebCost_le_iff]
    intro t
    calc
      dist (f z) (f (γ.symm t)) = dist (f (γ 1)) (f (γ (unitInterval.symm t))) := by simp
      _ ≤ dist (f (γ 1)) (f z₀) + dist (f z₀) (f (γ (unitInterval.symm t))) :=
        dist_triangle _ _ _
      _ = dist (f (γ 1)) (f z₀) + dist (f (γ (unitInterval.symm t))) (f z₀) := by
        rw [dist_comm (f z₀)]
      _ ≤ r + r := add_le_add (hle 1) (hle (unitInterval.symm t))
      _ = 2 * r := by ring

section Continuity

variable [ConnectedSpace X] [LocallyPathConnectedSpace X]

/-- Joint continuity of the Reeb radius $(x, y) \mapsto \rho_f(x, y)$ on $X \times X$. -/
theorem continuous_reebRadius (f : C(X, M)) :
    Continuous fun p : X × X ↦ reebRadius f p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let r : ℝ := ε / 4
  have hr : 0 < r := by positivity
  have hr4 : 4 * r = ε := by dsimp [r]; ring
  let V₁ := pathComponentIn (f ⁻¹' Metric.ball (f x₀) r) x₀
  let V₂ := pathComponentIn (f ⁻¹' Metric.ball (f y₀) r) y₀
  have hV₁ : V₁ ∈ 𝓝 x₀ := pathComponentIn_mem_nhds
    ((Metric.isOpen_ball.preimage f.continuous).mem_nhds (Metric.mem_ball_self hr))
  have hV₂ : V₂ ∈ 𝓝 y₀ := pathComponentIn_mem_nhds
    ((Metric.isOpen_ball.preimage f.continuous).mem_nhds (Metric.mem_ball_self hr))
  filter_upwards [prod_mem_nhds hV₁ hV₂] with p hp
  rcases p with ⟨x, y⟩
  rcases hp with ⟨hx, hy⟩
  obtain ⟨hx₁, hx₂⟩ := reebRadius_bounds_of_mem_pathComponentIn_ball f hx
  obtain ⟨hy₁, hy₂⟩ := reebRadius_bounds_of_mem_pathComponentIn_ball f hy
  have hub₁ : reebRadius f x y ≤ reebRadius f x₀ y₀ + 3 * r := by
    have ht₁ := reebRadius_triangle f x x₀ y
    have ht₂ := reebRadius_triangle f x₀ y₀ y
    linarith
  have hub₂ : reebRadius f x₀ y₀ ≤ reebRadius f x y + 3 * r := by
    have ht₁ := reebRadius_triangle f x₀ x y₀
    have ht₂ := reebRadius_triangle f x y y₀
    linarith
  dsimp only
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Continuity of the Reeb radius $y \mapsto \rho_f(x, y)$ in its second argument. -/
theorem continuous_reebRadius_right (f : C(X, M)) (x : X) :
    Continuous fun y : X ↦ reebRadius f x y :=
  (continuous_reebRadius f).comp (continuous_const.prodMk continuous_id)

/-- Continuity of the Reeb radius $x \mapsto \rho_f(x, y)$ in its first argument. -/
theorem continuous_reebRadius_left (f : C(X, M)) (y : X) :
    Continuous fun x : X ↦ reebRadius f x y :=
  (continuous_reebRadius f).comp (continuous_id.prodMk continuous_const)

end Continuity

end ReebRadiusBasic

/-! ### Asymmetry Witness for the Reeb Radius -/

section AsymmetryWitness

/-- The quadratic function $f(t) = (3t - 1)^2$ on $X = [0, 1]$ used to witness asymmetry of the
Reeb radius and strict separation from the Bauer–Ge–Wang Reeb metric. -/
private def asymmetricQuadraticField : C(unitInterval, ℝ) :=
  ⟨fun t ↦ (3 * (t : ℝ) - 1) ^ 2, by fun_prop⟩

private theorem reebRadius_asymmetricQuadraticField_zero_one :
    reebRadius asymmetricQuadraticField (0 : unitInterval) (1 : unitInterval) = 3 := by
  let f := asymmetricQuadraticField
  have hle : reebRadius f 0 1 ≤ 3 := by
    let γ : Path (0 : unitInterval) (1 : unitInterval) := ⟨ContinuousMap.id unitInterval, rfl, rfl⟩
    refine (reebRadius_le_pathReebCost f γ).trans ((pathReebCost_le_iff f γ).mpr fun t ↦ ?_)
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    change dist ((3 * (0 : ℝ) - 1) ^ 2) ((3 * (t : ℝ) - 1) ^ 2) ≤ 3
    rw [Real.dist_eq, abs_le]
    constructor <;> nlinarith
  have hge : 3 ≤ reebRadius f 0 1 := by
    have hd := dist_map_le_reebRadius f 0 1
    have hd' : dist (f 0) (f 1) = 3 := by
      change dist ((3 * (0 : ℝ) - 1) ^ 2) ((3 * (1 : ℝ) - 1) ^ 2) = 3
      rw [Real.dist_eq]
      norm_num
    linarith
  exact le_antisymm hle hge

private theorem reebRadius_asymmetricQuadraticField_one_zero :
    reebRadius asymmetricQuadraticField (1 : unitInterval) (0 : unitInterval) = 4 := by
  let f := asymmetricQuadraticField
  have hle : reebRadius f 1 0 ≤ 4 := by
    let γ : Path (0 : unitInterval) (1 : unitInterval) := ⟨ContinuousMap.id unitInterval, rfl, rfl⟩
    refine (reebRadius_le_pathReebCost f γ.symm).trans
      ((pathReebCost_le_iff f γ.symm).mpr fun t ↦ ?_)
    let s : unitInterval := γ.symm t
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    change dist ((3 * (1 : ℝ) - 1) ^ 2) ((3 * (s : ℝ) - 1) ^ 2) ≤ 4
    rw [Real.dist_eq, abs_le]
    constructor <;> nlinarith
  have hge : 4 ≤ reebRadius f 1 0 := by
    rw [le_reebRadius_iff]
    intro γ
    have hconn : IsPreconnected (range fun t : unitInterval ↦ (γ t : ℝ)) :=
      isPreconnected_range (continuous_subtype_val.comp γ.continuous)
    have h0 : (0 : ℝ) ∈ range fun t : unitInterval ↦ (γ t : ℝ) := ⟨1, by simp⟩
    have h1 : (1 : ℝ) ∈ range fun t : unitInterval ↦ (γ t : ℝ) := ⟨0, by simp⟩
    have hmem : (1 / 3 : ℝ) ∈ range fun t : unitInterval ↦ (γ t : ℝ) :=
      hconn.Icc_subset h0 h1 ⟨by norm_num, by norm_num⟩
    obtain ⟨t₀, ht₀⟩ := hmem
    dsimp only at ht₀
    have hval : dist (f 1) (f (γ t₀)) = 4 := by
      change dist ((3 * (1 : ℝ) - 1) ^ 2) ((3 * (γ t₀ : ℝ) - 1) ^ 2) = 4
      rw [ht₀, Real.dist_eq]
      norm_num
    exact hval ▸ dist_le_pathReebCost f γ t₀
  exact le_antisymm hle hge

/-- Explicit witness on $X = [0, 1]$, $M = \mathbb{R}$ showing that the Reeb radius is not
symmetric: there exist $f : C([0, 1], \mathbb{R})$ and $x, y \in [0, 1]$ with
$\rho_f(x, y) \ne \rho_f(y, x)$. -/
theorem exists_reebRadius_ne_symm :
    ∃ (f : C(unitInterval, ℝ)) (x y : unitInterval),
      reebRadius f x y ≠ reebRadius f y x := by
  refine ⟨asymmetricQuadraticField, 0, 1, ?_⟩
  rw [reebRadius_asymmetricQuadraticField_zero_one, reebRadius_asymmetricQuadraticField_one_zero]
  norm_num

end AsymmetryWitness

/-! ### Closed-Ball Component Characterization and Smoothing Theorem -/

section CompactDomain

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [LocallyPathConnectedSpace X]
  {M : Type v} [MetricSpace M]

/-- A point $y \in X$ belongs to the connected component of $x$ inside the closed-ball preimage
$f^{-1}(\overline{B}_r(f(x)))$ if and only if $\rho_f(x, y) \le r$. -/
theorem mem_connectedComponentIn_preimage_closedBall_iff_reebRadius_le
    (f : C(X, M)) (x y : X) (r : ℝ) :
    y ∈ connectedComponentIn (f ⁻¹' Metric.closedBall (f x) r) x ↔ reebRadius f x y ≤ r := by
  constructor
  · intro hy
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let V : Set X := f ⁻¹' Metric.ball (f x) (r + ε)
    have hV_open : IsOpen V := Metric.isOpen_ball.preimage f.continuous
    have hsub : f ⁻¹' Metric.closedBall (f x) r ⊆ V :=
      preimage_mono (Metric.closedBall_subset_ball (lt_add_of_pos_right r hε))
    have hxF : x ∈ f ⁻¹' Metric.closedBall (f x) r :=
      connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩
    have hxV : x ∈ V := hsub hxF
    have hyV : y ∈ connectedComponentIn V x := connectedComponentIn_mono x hsub hy
    rw [connectedComponentIn_eq_image hxV] at hyV
    obtain ⟨⟨y', hy'V⟩, hcomp, rfl⟩ := hyV
    have : LocallyPathConnectedSpace V := hV_open.locallyPathConnectedSpace
    rw [← pathComponent_eq_connectedComponent] at hcomp
    obtain ⟨γV⟩ := hcomp
    let γ : Path x y' := γV.map continuous_subtype_val
    refine (reebRadius_le_pathReebCost f γ).trans ((pathReebCost_le_iff f γ).mpr fun t ↦ ?_)
    rw [dist_comm]
    exact ((γV t).2).le
  · intro hle
    have hr : 0 ≤ r := (reebRadius_nonneg f x y).trans hle
    let C : ℕ → Set X := fun n ↦
      connectedComponentIn (f ⁻¹' Metric.closedBall (f x) (r + 1 / ((n : ℝ) + 1))) x
    have hxC : ∀ n : ℕ, x ∈ C n := fun n ↦ by
      apply mem_connectedComponentIn
      simp only [mem_preimage, Metric.mem_closedBall, dist_self]
      positivity
    have hyC : ∀ n : ℕ, y ∈ C n := fun n ↦ by
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨γ, hγ⟩ :=
        exists_path_pathReebCost_lt_of_reebRadius_lt (lt_add_of_le_of_pos hle hpos)
      have hrange : range γ ⊆ f ⁻¹' Metric.closedBall (f x) (r + 1 / ((n : ℝ) + 1)) := by
        rintro _ ⟨t, rfl⟩
        simp only [mem_preimage, Metric.mem_closedBall, dist_comm]
        exact (dist_le_pathReebCost f γ t).trans hγ.le
      exact (isPreconnected_range γ.continuous).subset_connectedComponentIn
        ⟨0, by simp⟩ hrange ⟨1, by simp⟩
    have hanti : Antitone C := fun m n hmn ↦ by
      refine connectedComponentIn_mono x (preimage_mono (Metric.closedBall_subset_closedBall ?_))
      gcongr
    have hdir : Directed (· ⊇ ·) C := fun m n ↦
      ⟨max m n, hanti (le_max_left m n), hanti (le_max_right m n)⟩
    have hcomp : ∀ n : ℕ, IsCompact (C n) := fun n ↦
      (isClosed_connectedComponentIn_of_isClosed
        (Metric.isClosed_closedBall.preimage f.continuous) x).isCompact
    have hconn : IsConnected (⋂ n : ℕ, C n) :=
      TauCeti.isConnected_iInter_of_directed hdir (fun n ↦ ⟨x, hxC n⟩) hcomp
        (fun _ ↦ isPreconnected_connectedComponentIn)
    have hiInter_sub : (⋂ n : ℕ, C n) ⊆ f ⁻¹' Metric.closedBall (f x) r := by
      intro z hz
      simp only [mem_preimage, Metric.mem_closedBall]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have hz_n : z ∈ f ⁻¹' Metric.closedBall (f x) (r + 1 / ((n : ℝ) + 1)) :=
        connectedComponentIn_subset _ x (mem_iInter.mp hz n)
      exact hz_n.trans (by linarith)
    exact hconn.isPreconnected.subset_connectedComponentIn
      (mem_iInter.mpr hxC) hiInter_sub (mem_iInter.mpr hyC)

/-- Two points $x, y \in X$ have the same image under the $\varepsilon$-smoothing map
$\pi_f^\varepsilon$ if and only if $f(x) = f(y)$ and $\rho_f(x, y) \le \varepsilon$. -/
theorem reebSmoothingMap_eq_iff (f : C(X, M)) {ε : ℝ} (hε : 0 ≤ ε) (x y : X) :
    reebSmoothingMap f hε x = reebSmoothingMap f hε y ↔ f x = f y ∧ reebRadius f x y ≤ ε := by
  rw [reebSmoothingMap_apply, reebSmoothingMap_apply, reebQuotientMap_eq_iff,
    ← mem_connectedComponentIn_preimage_closedBall_iff_reebRadius_le]
  let ix := reebSmoothingInclusion f hε x
  let iy := reebSmoothingInclusion f hε y
  change iy ∈ connectedComponentIn (thickenedMap f ε ⁻¹' {f x}) ix ↔
    f x = f y ∧ y ∈ connectedComponentIn (f ⁻¹' Metric.closedBall (f x) ε) x
  constructor
  · intro h
    have hfy : f x = f y :=
      (mem_singleton_iff.mp (connectedComponentIn_subset (thickenedMap f ε ⁻¹' {f x}) ix h)).symm
    refine ⟨hfy, ?_⟩
    let π₁ : ThickenedSpace f ε → X := fun p ↦ p.1.1
    have hπ₁ : Continuous π₁ := continuous_fst.comp continuous_subtype_val
    have himg : π₁ '' (thickenedMap f ε ⁻¹' {f x}) ⊆ f ⁻¹' Metric.closedBall (f x) ε := by
      rintro _ ⟨p, hp, rfl⟩
      have hpfx : p.1.2 = f x := hp
      simp only [mem_preimage, Metric.mem_closedBall, π₁]
      exact hpfx ▸ p.2
    exact connectedComponentIn_mono x himg
      (hπ₁.continuousOn.mapsTo_connectedComponentIn (mem_singleton (f x)) h)
  · rintro ⟨hxy, hy⟩
    let S : Set X := f ⁻¹' Metric.closedBall (f x) ε
    let sec : S → ThickenedSpace f ε := fun z ↦ ⟨(z.1, f x), z.2⟩
    have hsec : Continuous sec :=
      (continuous_subtype_val.prodMk continuous_const).subtype_mk fun z ↦ z.2
    have hxS : x ∈ S := by
      simp [S, hε]
    rw [connectedComponentIn_eq_image hxS] at hy
    obtain ⟨⟨y', hy'S⟩, hcomp, rfl⟩ := hy
    have hsec_sub : sec '' connectedComponent (⟨x, hxS⟩ : S) ⊆ thickenedMap f ε ⁻¹' {f x} := by
      rintro _ ⟨_, _, rfl⟩
      rfl
    have hpre : IsPreconnected (sec '' connectedComponent (⟨x, hxS⟩ : S)) :=
      isPreconnected_connectedComponent.image sec hsec.continuousOn
    have hix : ix ∈ sec '' connectedComponent (⟨x, hxS⟩ : S) :=
      ⟨⟨x, hxS⟩, mem_connectedComponent, rfl⟩
    have hiy : iy ∈ sec '' connectedComponent (⟨x, hxS⟩ : S) := by
      refine ⟨⟨y', hy'S⟩, hcomp, ?_⟩
      exact ThickenedSpace.ext (Prod.ext rfl hxy)
    exact hpre.subset_connectedComponentIn hix hsec_sub hiy

/-! ### Quasimetric Properties of the Reeb Radius -/

/-- The Reeb radius $\rho_f(x, y)$ vanishes if and only if $[x] = [y]$ in $R_f$. -/
theorem reebRadius_eq_zero_iff (f : C(X, M)) (x y : X) :
    reebRadius f x y = 0 ↔ reebQuotientMap f x = reebQuotientMap f y := by
  have hle : reebRadius f x y = 0 ↔ reebRadius f x y ≤ 0 :=
    ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (reebRadius_nonneg f x y)⟩
  rw [hle, ← mem_connectedComponentIn_preimage_closedBall_iff_reebRadius_le,
    Metric.closedBall_zero, reebQuotientMap_eq_iff, reebRel_def]

/-- Congruence of the Reeb radius across Reeb equivalence classes: if $[x] = [x']$ and
$[y] = [y']$ in $R_f$, then $\rho_f(x, y) = \rho_f(x', y')$. -/
theorem reebRadius_congr (f : C(X, M)) {x x' y y' : X}
    (hx : reebQuotientMap f x = reebQuotientMap f x')
    (hy : reebQuotientMap f y = reebQuotientMap f y') :
    reebRadius f x y = reebRadius f x' y' := by
  have hxx' : reebRadius f x x' = 0 := (reebRadius_eq_zero_iff f x x').mpr hx
  have hx'x : reebRadius f x' x = 0 := (reebRadius_eq_zero_iff f x' x).mpr hx.symm
  have hyy' : reebRadius f y y' = 0 := (reebRadius_eq_zero_iff f y y').mpr hy
  have hy'y : reebRadius f y' y = 0 := (reebRadius_eq_zero_iff f y' y).mpr hy.symm
  refine le_antisymm ?_ ?_
  · calc
      reebRadius f x y ≤ reebRadius f x x' + reebRadius f x' y := reebRadius_triangle f x x' y
      _ ≤ reebRadius f x x' + (reebRadius f x' y' + reebRadius f y' y) :=
        add_le_add_right (reebRadius_triangle f x' y' y) _
      _ = reebRadius f x' y' := by rw [hxx', hy'y]; ring
  · calc
      reebRadius f x' y' ≤ reebRadius f x' x + reebRadius f x y' := reebRadius_triangle f x' x y'
      _ ≤ reebRadius f x' x + (reebRadius f x y + reebRadius f y y') :=
        add_le_add_right (reebRadius_triangle f x y y') _
      _ = reebRadius f x y := by rw [hx'x, hyy']; ring

/-- Congruence of the Bauer–Ge–Wang Reeb distance across Reeb equivalence classes. -/
theorem bauerReebDist_congr (f : C(X, M)) {x x' y y' : X}
    (hx : reebQuotientMap f x = reebQuotientMap f x')
    (hy : reebQuotientMap f y = reebQuotientMap f y') :
    bauerReebDist f x y = bauerReebDist f x' y' := by
  have hxx' : bauerReebDist f x x' = 0 := le_antisymm
    ((bauerReebDist_le_two_mul_reebRadius f x x').trans_eq (by
      rw [(reebRadius_eq_zero_iff f x x').mpr hx, mul_zero]))
    (bauerReebDist_nonneg f x x')
  have hx'x : bauerReebDist f x' x = 0 := by rw [bauerReebDist_comm, hxx']
  have hyy' : bauerReebDist f y y' = 0 := le_antisymm
    ((bauerReebDist_le_two_mul_reebRadius f y y').trans_eq (by
      rw [(reebRadius_eq_zero_iff f y y').mpr hy, mul_zero]))
    (bauerReebDist_nonneg f y y')
  have hy'y : bauerReebDist f y' y = 0 := by rw [bauerReebDist_comm, hyy']
  refine le_antisymm ?_ ?_
  · calc
      bauerReebDist f x y ≤ bauerReebDist f x x' + bauerReebDist f x' y :=
        bauerReebDist_triangle f x x' y
      _ ≤ bauerReebDist f x x' + (bauerReebDist f x' y' + bauerReebDist f y' y) :=
        add_le_add_right (bauerReebDist_triangle f x' y' y) _
      _ = bauerReebDist f x' y' := by rw [hxx', hy'y]; ring
  · calc
      bauerReebDist f x' y' ≤ bauerReebDist f x' x + bauerReebDist f x y' :=
        bauerReebDist_triangle f x' x y'
      _ ≤ bauerReebDist f x' x + (bauerReebDist f x y + bauerReebDist f y y') :=
        add_le_add_right (bauerReebDist_triangle f x y y') _
      _ = bauerReebDist f x y := by rw [hx'x, hyy']; ring

/-! ### Metrizing the Reeb Space -/

/-- The symmetrized Reeb distance $d_f([x], [y]) = 2 \max(\rho_f(x, y), \rho_f(y, x))$ on $R_f$. -/
noncomputable def reebSpaceDist (f : C(X, M)) : ReebSpace f → ReebSpace f → ℝ :=
  Quotient.lift₂ (fun x y ↦ 2 * max (reebRadius f x y) (reebRadius f y x))
    (by
      intro x₁ y₁ x₂ y₂ h₁ h₂
      have hx : reebQuotientMap f x₁ = reebQuotientMap f x₂ := Quotient.sound h₁
      have hy : reebQuotientMap f y₁ = reebQuotientMap f y₂ := Quotient.sound h₂
      rw [reebRadius_congr f hx hy, reebRadius_congr f hy hx])

@[simp, grind =]
theorem reebSpaceDist_reebQuotientMap (f : C(X, M)) (x y : X) :
    reebSpaceDist f (reebQuotientMap f x) (reebQuotientMap f y) =
      2 * max (reebRadius f x y) (reebRadius f y x) :=
  rfl

/-- Reflexivity of `reebSpaceDist f`. -/
theorem reebSpaceDist_self (f : C(X, M)) (q : ReebSpace f) : reebSpaceDist f q q = 0 := by
  induction q using ReebSpace.ind with
  | h x => simp

/-- Symmetry of `reebSpaceDist f`. -/
theorem reebSpaceDist_comm (f : C(X, M)) (q₁ q₂ : ReebSpace f) :
    reebSpaceDist f q₁ q₂ = reebSpaceDist f q₂ q₁ := by
  induction q₁ using ReebSpace.ind with
  | h x =>
    induction q₂ using ReebSpace.ind with
    | h y => simp [max_comm]

/-- Triangle inequality for `reebSpaceDist f`. -/
theorem reebSpaceDist_triangle (f : C(X, M)) (q₁ q₂ q₃ : ReebSpace f) :
    reebSpaceDist f q₁ q₃ ≤ reebSpaceDist f q₁ q₂ + reebSpaceDist f q₂ q₃ := by
  induction q₁ using ReebSpace.ind with
  | h x =>
    induction q₂ using ReebSpace.ind with
    | h y =>
      induction q₃ using ReebSpace.ind with
      | h z =>
        simp only [reebSpaceDist_reebQuotientMap]
        have hxz : reebRadius f x z ≤
            max (reebRadius f x y) (reebRadius f y x) +
              max (reebRadius f y z) (reebRadius f z y) :=
          (reebRadius_triangle f x y z).trans
            (add_le_add (le_max_left _ _) (le_max_left _ _))
        have hzx : reebRadius f z x ≤
            max (reebRadius f x y) (reebRadius f y x) +
              max (reebRadius f y z) (reebRadius f z y) := by
          have ht := reebRadius_triangle f z y x
          have h1 := le_max_right (reebRadius f y z) (reebRadius f z y)
          have h2 := le_max_right (reebRadius f x y) (reebRadius f y x)
          linarith
        have hmax := max_le hxz hzx
        linarith

/-- Separation of points by `reebSpaceDist f`. -/
theorem eq_of_reebSpaceDist_eq_zero (f : C(X, M)) {q₁ q₂ : ReebSpace f}
    (h : reebSpaceDist f q₁ q₂ = 0) : q₁ = q₂ := by
  induction q₁ using ReebSpace.ind with
  | h x =>
    induction q₂ using ReebSpace.ind with
    | h y =>
      simp only [reebSpaceDist_reebQuotientMap, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h
      have hxy : reebRadius f x y = 0 := le_antisymm
        ((le_max_left (reebRadius f x y) (reebRadius f y x)).trans_eq h)
        (reebRadius_nonneg f x y)
      exact (reebRadius_eq_zero_iff f x y).mp hxy

/-- Open sets in the quotient topology on `ReebSpace f` coincide with $\varepsilon$-ball open sets
of `reebSpaceDist f`. -/
theorem reebSpace_isOpen_iff (f : C(X, M)) (s : Set (ReebSpace f)) :
    IsOpen s ↔ ∀ q ∈ s, ∃ ε > 0, ∀ q', reebSpaceDist f q q' < ε → q' ∈ s := by
  constructor
  · intro hs q hq
    induction q using ReebSpace.ind with
    | h x₀ =>
      let K : Set X := reebQuotientMap f ⁻¹' sᶜ
      have hK_closed : IsClosed K := hs.isClosed_compl.preimage (reebQuotientMap f).continuous
      have hK_comp : IsCompact K := hK_closed.isCompact
      let g : X → ℝ := fun y ↦ 2 * max (reebRadius f x₀ y) (reebRadius f y x₀)
      have hg_cont : Continuous g :=
        continuous_const.mul
          ((continuous_reebRadius_right f x₀).max (continuous_reebRadius_left f x₀))
      by_cases hKne : K.Nonempty
      · obtain ⟨y₀, hy₀K, hy₀min⟩ := hK_comp.exists_isMinOn hKne hg_cont.continuousOn
        have hpos : 0 < g y₀ := by
          have hnonneg : 0 ≤ g y₀ := by
            have := reebRadius_nonneg f x₀ y₀
            have := reebRadius_nonneg f y₀ x₀
            dsimp [g]
            positivity
          refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
          have heq : reebQuotientMap f x₀ = reebQuotientMap f y₀ :=
            eq_of_reebSpaceDist_eq_zero f hzero.symm
          exact hy₀K (heq ▸ hq)
        refine ⟨g y₀, hpos, fun q' hlt ↦ ?_⟩
        induction q' using ReebSpace.ind with
        | h y =>
          by_contra hy_not
          have hyK : y ∈ K := hy_not
          have hmin : g y₀ ≤ g y := isMinOn_iff.mp hy₀min y hyK
          change g y < g y₀ at hlt
          linarith
      · rw [not_nonempty_iff_eq_empty] at hKne
        refine ⟨1, zero_lt_one, fun q' _ ↦ ?_⟩
        induction q' using ReebSpace.ind with
        | h y =>
          by_contra hy_not
          have hyK : y ∈ K := hy_not
          rw [hKne] at hyK
          exact hyK
  · intro h
    rw [← (isQuotientMap_reebQuotientMap f).isOpen_preimage, isOpen_iff_mem_nhds]
    intro x₀ hx₀
    obtain ⟨ε, hε, hball⟩ := h (reebQuotientMap f x₀) hx₀
    let U : Set X := {x : X | 2 * max (reebRadius f x₀ x) (reebRadius f x x₀) < ε}
    have hU_open : IsOpen U := isOpen_lt
      (continuous_const.mul
        ((continuous_reebRadius_right f x₀).max (continuous_reebRadius_left f x₀)))
      continuous_const
    have hx₀U : x₀ ∈ U := by
      simpa [U] using hε
    exact mem_of_superset (hU_open.mem_nhds hx₀U) fun x hx ↦ hball (reebQuotientMap f x) hx

/-- The metric space structure on `ReebSpace f` with distance
$d_f([x], [y]) = 2 \max(\rho_f(x, y), \rho_f(y, x))$, whose induced topology coincides
definitionally with the quotient topology `instTopologicalSpaceReebSpace f`. -/
@[instance_reducible]
noncomputable instance instMetricSpaceReebSpace (f : C(X, M)) : MetricSpace (ReebSpace f) :=
  MetricSpace.ofDistTopology (reebSpaceDist f) (by exact reebSpaceDist_self f)
    (by exact reebSpaceDist_comm f) (by exact reebSpaceDist_triangle f)
    (by exact reebSpace_isOpen_iff f) (by intro _ _; exact eq_of_reebSpaceDist_eq_zero f)

/-- Evaluation of the Reeb-space metric on quotient classes $[x], [y] \in R_f$:
$d_f([x], [y]) = 2 \max(\rho_f(x, y), \rho_f(y, x))$. -/
@[simp, grind =]
theorem dist_reebQuotientMap (f : C(X, M)) (x y : X) :
    dist (reebQuotientMap f x) (reebQuotientMap f y) =
      2 * max (reebRadius f x y) (reebRadius f y x) :=
  rfl

/-- `dist` on `ReebSpace f` agrees with `reebSpaceDist f`. -/
theorem dist_eq_reebSpaceDist (f : C(X, M)) (q₁ q₂ : ReebSpace f) :
    dist q₁ q₂ = reebSpaceDist f q₁ q₂ :=
  rfl

/-- The induced map $\bar{f} : R_f \to M$ is $(1/2)$-Lipschitz with respect to $d_f$. -/
theorem dist_reebInducedMap_le (f : C(X, M)) (q₁ q₂ : ReebSpace f) :
    dist (reebInducedMap f q₁) (reebInducedMap f q₂) ≤ (1 / 2 : ℝ) * dist q₁ q₂ := by
  induction q₁ using ReebSpace.ind with
  | h x =>
    induction q₂ using ReebSpace.ind with
    | h y =>
      simp only [reebInducedMap_reebQuotientMap, dist_reebQuotientMap]
      have h1 : dist (f x) (f y) ≤ reebRadius f x y := dist_map_le_reebRadius f x y
      have h2 : reebRadius f x y ≤ max (reebRadius f x y) (reebRadius f y x) := le_max_left _ _
      linarith

/-- Quotient-lifted Bauer–Ge–Wang Reeb metric $\partial_f$ on `ReebSpace f`. -/
noncomputable def bauerReebMetric (f : C(X, M)) : ReebSpace f → ReebSpace f → ℝ :=
  Quotient.lift₂ (bauerReebDist f)
    (by intro _ _ _ _ h₁ h₂; exact bauerReebDist_congr f (Quotient.sound h₁) (Quotient.sound h₂))

@[simp, grind =]
theorem bauerReebMetric_reebQuotientMap (f : C(X, M)) (x y : X) :
    bauerReebMetric f (reebQuotientMap f x) (reebQuotientMap f y) = bauerReebDist f x y :=
  rfl

/-- Lower bi-Lipschitz bound $(1 / 2) d_f(q_1, q_2) \le \partial_f(q_1, q_2)$ on `ReebSpace f`. -/
theorem half_mul_dist_le_bauerReebMetric (f : C(X, M)) (q₁ q₂ : ReebSpace f) :
    (1 / 2 : ℝ) * dist q₁ q₂ ≤ bauerReebMetric f q₁ q₂ := by
  induction q₁ using ReebSpace.ind with
  | h x =>
    induction q₂ using ReebSpace.ind with
    | h y =>
      simp only [dist_reebQuotientMap, bauerReebMetric_reebQuotientMap]
      have h1 : reebRadius f x y ≤ bauerReebDist f x y := reebRadius_le_bauerReebDist f x y
      have h2 : reebRadius f y x ≤ bauerReebDist f x y := by
        rw [bauerReebDist_comm f x y]
        exact reebRadius_le_bauerReebDist f y x
      have hm : max (reebRadius f x y) (reebRadius f y x) ≤ bauerReebDist f x y := max_le h1 h2
      linarith

/-- Upper bi-Lipschitz bound $\partial_f(q_1, q_2) \le d_f(q_1, q_2)$ on `ReebSpace f`. -/
theorem bauerReebMetric_le_dist (f : C(X, M)) (q₁ q₂ : ReebSpace f) :
    bauerReebMetric f q₁ q₂ ≤ dist q₁ q₂ := by
  induction q₁ using ReebSpace.ind with
  | h x =>
    induction q₂ using ReebSpace.ind with
    | h y =>
      simp only [dist_reebQuotientMap, bauerReebMetric_reebQuotientMap]
      have h1 : bauerReebDist f x y ≤ 2 * reebRadius f x y :=
        bauerReebDist_le_two_mul_reebRadius f x y
      have h2 : reebRadius f x y ≤ max (reebRadius f x y) (reebRadius f y x) := le_max_left _ _
      linarith

/-- Explicit witness showing that the symmetrized Reeb metric $d_f$ and the Bauer–Ge–Wang Reeb
metric $\partial_f$ on $R_f$ are not equal in general. -/
theorem exists_bauerReebMetric_ne_dist :
    ∃ (f : C(unitInterval, ℝ)) (q₁ q₂ : ReebSpace f),
      bauerReebMetric f q₁ q₂ ≠ dist q₁ q₂ := by
  let f := asymmetricQuadraticField
  refine ⟨f, reebQuotientMap f 0, reebQuotientMap f 1, ?_⟩
  have hdist : dist (reebQuotientMap f 0) (reebQuotientMap f 1) = 8 := by
    rw [dist_reebQuotientMap, reebRadius_asymmetricQuadraticField_zero_one,
      reebRadius_asymmetricQuadraticField_one_zero]
    norm_num
  have hb : bauerReebMetric f (reebQuotientMap f 0) (reebQuotientMap f 1) ≤ 6 := by
    rw [bauerReebMetric_reebQuotientMap]
    exact (bauerReebDist_le_two_mul_reebRadius f 0 1).trans (by
      rw [reebRadius_asymmetricQuadraticField_zero_one]; norm_num)
  linarith

/-! ### Filtration Decoration for Reeb Spaces -/

/-- The filtration decoration $D_f : R_f \to \mathcal{F}_{\mathbb{R}}$ assigning to each Reeb
equivalence class $[x] \in R_f$ the $\mathbb{R}$-field $(X, \rho_f(x, \cdot))$. -/
noncomputable def filtrationDecorationTop (f : C(X, M)) :
    ReebSpace f → TopologicalField.{u, 0} ℝ :=
  Quotient.lift
    (fun x : X ↦ TopologicalField.ofContinuous ⟨fun y ↦ reebRadius f x y,
      by exact continuous_reebRadius_right f x⟩)
    fun x x' h ↦ by
      congr 1
      ext y
      exact reebRadius_congr f (Quotient.sound h) rfl

/-- On a quotient class $[x] \in R_f$, `filtrationDecorationTop f` evaluates to the bundled
$\mathbb{R}$-field $(X, \rho_f(x, \cdot))$. -/
@[simp, grind =]
theorem filtrationDecorationTop_reebQuotientMap (f : C(X, M)) (x : X) :
    filtrationDecorationTop f (reebQuotientMap f x) =
      TopologicalField.ofContinuous ⟨fun y ↦ reebRadius f x y,
        by exact continuous_reebRadius_right f x⟩ :=
  rfl

@[simp, grind =]
theorem filtrationDecorationTop_carrier (f : C(X, M)) (q : ReebSpace f) :
    (filtrationDecorationTop f q).carrier = X := by
  induction q using ReebSpace.ind with
  | h x => rfl

end CompactDomain

end Papers.arxiv_2312_01982
