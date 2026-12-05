module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, "Convex Environmental
   Contours for Non-Stationary Processes", arXiv:2305.09239, https://arxiv.org/abs/2305.09239.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Convex Geometry of Environmental Contours, Failure Classes, and Support Half-Spaces

This module formalizes the Euclidean convex-geometric foundations for environmental contours from
`arXiv:2305.09239` on the canonical $d$-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)`:

- Affine hyperplanes (`hyperplane`), closed lower and upper half-spaces (`lowerHalfSpace`,
  `upperHalfSpace`), the convex failure class $\mathcal{E}(\mathcal{B})$ (`failureClass`), and the
  directional support function $B(\mathcal{B}, u) = \sup_{v \in \mathcal{B}} \langle u, v \rangle$
  (`dirSupport`), linked to `ConvexBody.innerSupportFun` via `dirSupport_coe_convexBody`.
- Characterization of $\mathcal{E}(\mathcal{B})$ via disjointness from $\mathrm{int}(\mathcal{B})$
  for closed $\mathcal{B}$ (`mem_failureClass_iff_disjoint_interior`) and membership of supporting
  upper half-spaces $\Pi^+(u, B(\mathcal{B}, u))$ in $\mathcal{E}(\mathcal{B})$ for
  $u \in S^{d-1}$ (`upperHalfSpace_dirSupport_mem_failureClass`).
- Unit-sphere hyperplane separation for convex sets $\mathcal{B}, \mathcal{F}$ in $\mathbb{R}^d$
  satisfying $\mathcal{B} \cap \mathcal{F} \subseteq \partial \mathcal{B}$ when
  $\mathrm{int}(\mathcal{B}) \neq \emptyset$ and $\mathcal{F} \neq \emptyset$
  (`exists_separating_sphere_of_inter_subset_frontier`), paired with explicit two-dimensional
  compact convex segment counterexamples (`horizSegment2D`, `vertSegment2D`,
  `not_exists_separating_sphere_horizSegment2D_vertSegment2D`) demonstrating that nonempty interior
  is essential.
- Intersection representation of nonempty compact convex sets $\mathcal{B} \subseteq \mathbb{R}^d$
  as $\bigcap_{u \in S^{d-1}} \Pi^-(u, B(\mathcal{B}, u))$
  (`eq_biInter_lowerHalfSpace_dirSupport`).
- Closed convex-hull valid-contour constructions (`hullContourSet`, `paddedHullContourSet`),
  compactness and support-function dominance under upper boundedness on $S^{d-1}$
  (`isCompact_hullContourSet`, `le_dirSupport_hullContourSet`), singleton collapse when
  $C(u) \le \langle u, x \rangle$ (`hullContourSet_eq_singleton_of_forall_le`), interior-point
  criteria under a uniform radial gap or continuity (`mem_interior_hullContourSet_of_forall_sub_ge`,
  `mem_interior_hullContourSet_of_continuousOn`), and unconditional nonempty interior for positive
  radial padding $\varepsilon > 0$ (`mem_interior_paddedHullContourSet`).

## Main declarations

- `hyperplane`, `lowerHalfSpace`, `upperHalfSpace`: affine hyperplanes and closed half-spaces in
  `EuclideanSpace ℝ (Fin d)`.
- `failureClass`: the class $\mathcal{E}(\mathcal{B})$ of convex sets $\mathcal{F}$ with
  $\mathcal{F} \cap \mathcal{B} \subseteq \partial \mathcal{B}$.
- `dirSupport`, `dirSupport_coe_convexBody`: directional support function $B(\mathcal{B}, u)$ and
  agreement with `ConvexBody.innerSupportFun`.
- `upperHalfSpace_dirSupport_mem_failureClass`: supporting upper half-spaces belong to
  $\mathcal{E}(\mathcal{B})$.
- `exists_separating_sphere_of_inter_subset_frontier`: separating unit-normal hyperplane theorem
  for convex sets with $\mathrm{int}(\mathcal{B}) \neq \emptyset$ and
  $\mathcal{B} \cap \mathcal{F} \subseteq \partial \mathcal{B}$.
- `horizSegment2D`, `vertSegment2D`, `not_exists_separating_sphere_horizSegment2D_vertSegment2D`:
  orthogonal compact convex segments in $\mathbb{R}^2$ showing separation fails when
  $\mathrm{int}(\mathcal{B}) = \emptyset$.
- `eq_biInter_lowerHalfSpace_dirSupport`: representation of a nonempty compact convex set as the
  intersection of its supporting lower half-spaces over $S^{d-1}$.
- `hullContourSet`, `paddedHullContourSet`, `le_dirSupport_hullContourSet`,
  `mem_interior_hullContourSet_of_forall_sub_ge`, `mem_interior_hullContourSet_of_continuousOn`,
  `mem_interior_paddedHullContourSet`: closed convex-hull contour constructions and their
  compactness, support, and interior properties.

## Source correspondence

Source paper: `main.tex` (`arXiv:2305.09239`).

- `\label{sec:classiccontour}`: `failureClass`, `hyperplane`, `empty_mem_failureClass`,
  `nonempty_failureClass`, `mem_failureClass_iff_disjoint_interior`,
  `upperHalfSpace_dirSupport_mem_failureClass`.
- `\label{def:halfspace}`: `lowerHalfSpace`, `upperHalfSpace`, `isClosed_lowerHalfSpace`,
  `isClosed_upperHalfSpace`, `convex_lowerHalfSpace`, `convex_upperHalfSpace`,
  `lowerHalfSpace_mono`, `upperHalfSpace_anti`.
- `\label{prop:sephyper}`: `exists_separating_sphere_of_inter_subset_frontier`, `horizSegment2D`,
  `vertSegment2D`, `vertSegment2D_mem_failureClass_horizSegment2D`,
  `not_exists_separating_sphere_horizSegment2D_vertSegment2D`,
  `univ_mem_failureClass_of_interior_eq_empty`.
- `\label{def:Bu}`: `dirSupport`, `dirSupport_def`, `dirSupport_coe_convexBody`,
  `le_dirSupport_of_mem`, `dirSupport_le_iff`, `exists_mem_eq_dirSupport`.
- `\label{eq:BrepbyB}`: `eq_biInter_lowerHalfSpace_dirSupport`.
- `\label{def:convhB}`, `\label{prop:validcont}`: `hullContourSet`, `paddedHullContourSet`,
  `paddedHullContourSet_zero`, `isClosed_hullContourSet`, `isCompact_hullContourSet`,
  `convex_hullContourSet`, `nonempty_hullContourSet`, `le_dirSupport_hullContourSet`,
  `hullContourSet_eq_singleton_of_forall_le`, `interior_hullContourSet_eq_empty_of_forall_le`,
  `mem_interior_hullContourSet_of_forall_sub_ge`, `mem_interior_hullContourSet_of_continuousOn`,
  `isClosed_paddedHullContourSet`, `isCompact_paddedHullContourSet`,
  `convex_paddedHullContourSet`, `le_dirSupport_paddedHullContourSet`,
  `mem_interior_paddedHullContourSet`.

## Formalization notes

- In Proposition 2.1, separating convex sets
  $\mathcal{B}, \mathcal{F} \subseteq \mathbb{R}^d$ satisfying
  $\mathcal{B} \cap \mathcal{F} \subseteq \partial \mathcal{B}$ by a unit-normal hyperplane
  requires $\mathrm{int}(\mathcal{B}) \neq \emptyset$ and $\mathcal{F} \neq \emptyset$
  (`exists_separating_sphere_of_inter_subset_frontier`). When
  $\mathrm{int}(\mathcal{B}) = \emptyset$ for a closed set $\mathcal{B}$,
  $\partial \mathcal{B} = \mathcal{B}$, so $\mathbb{R}^d \in \mathcal{E}(\mathcal{B})$
  (`univ_mem_failureClass_of_interior_eq_empty`) and the orthogonal planar segments `horizSegment2D`
  and `vertSegment2D` satisfy $\mathcal{B} \cap \mathcal{F} \subseteq \partial \mathcal{B}$ yet
  admit no separating unit-normal hyperplane
  (`not_exists_separating_sphere_horizSegment2D_vertSegment2D`).
- In Eq. (2.6), reconstructing a compact convex set
  $\mathcal{B} \subseteq \mathbb{R}^d$ as $\bigcap_{u \in S^{d-1}} \Pi^-(u, B(\mathcal{B}, u))$
  requires $\mathcal{B} \neq \emptyset$ (`eq_biInter_lowerHalfSpace_dirSupport`).
- In Eq. (5.7), when $C(u) \le \langle u, x \rangle$ for all
  $u \in S^{d-1}$, the closed convex hull `hullContourSet x C` collapses to $\{x\}$ with empty
  interior (`hullContourSet_eq_singleton_of_forall_le`,
  `interior_hullContourSet_eq_empty_of_forall_le`). Nonempty interior holds when
  $C(u) - \langle u, x \rangle \ge r > 0$ on $S^{d-1}$
  (`mem_interior_hullContourSet_of_forall_sub_ge`, automatic under continuity and pointwise
  positivity via `mem_interior_hullContourSet_of_continuousOn`) or unconditionally for the
  $\varepsilon$-padded hull `paddedHullContourSet x ε C` with $\varepsilon > 0$
  (`mem_interior_paddedHullContourSet`).
-/

public section

open Bornology Set
open scoped InnerProductSpace

namespace Papers.arxiv_2305_09239

/-! ### Hyperplanes, half-spaces, failure classes, and directional support functions -/

section BasicDefs

variable {d : ℕ}

/-- The affine hyperplane $\Pi(u, c) = \{ v \in \mathbb{R}^d \mid \langle u, v \rangle = c \}$ in
`EuclideanSpace ℝ (Fin d)`. -/
def hyperplane (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ⟪u, v⟫_ℝ = c}

/-- Definitional unfolding of `hyperplane`. -/
theorem hyperplane_def (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    hyperplane u c = {v | ⟪u, v⟫_ℝ = c} := (rfl)

/-- Membership criterion for `hyperplane`. -/
@[simp, grind =]
theorem mem_hyperplane {u v : EuclideanSpace ℝ (Fin d)} {c : ℝ} :
    v ∈ hyperplane u c ↔ ⟪u, v⟫_ℝ = c :=
  Iff.rfl

/-- The closed lower half-space
$\Pi^-(u, c) = \{ v \in \mathbb{R}^d \mid \langle u, v \rangle \le c \}$ in
`EuclideanSpace ℝ (Fin d)`. -/
def lowerHalfSpace (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ⟪u, v⟫_ℝ ≤ c}

/-- Definitional unfolding of `lowerHalfSpace`. -/
theorem lowerHalfSpace_def (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    lowerHalfSpace u c = {v | ⟪u, v⟫_ℝ ≤ c} := (rfl)

/-- Membership criterion for `lowerHalfSpace`. -/
@[simp, grind =]
theorem mem_lowerHalfSpace {u v : EuclideanSpace ℝ (Fin d)} {c : ℝ} :
    v ∈ lowerHalfSpace u c ↔ ⟪u, v⟫_ℝ ≤ c :=
  Iff.rfl

/-- The closed upper half-space
$\Pi^+(u, c) = \{ v \in \mathbb{R}^d \mid c \le \langle u, v \rangle \}$ in
`EuclideanSpace ℝ (Fin d)`. -/
def upperHalfSpace (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | c ≤ ⟪u, v⟫_ℝ}

/-- Definitional unfolding of `upperHalfSpace`. -/
theorem upperHalfSpace_def (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    upperHalfSpace u c = {v | c ≤ ⟪u, v⟫_ℝ} := (rfl)

/-- Membership criterion for `upperHalfSpace`. -/
@[simp, grind =]
theorem mem_upperHalfSpace {u v : EuclideanSpace ℝ (Fin d)} {c : ℝ} :
    v ∈ upperHalfSpace u c ↔ c ≤ ⟪u, v⟫_ℝ :=
  Iff.rfl

/-- The failure class $\mathcal{E}(\mathcal{B})$ associated with a region
$\mathcal{B} \subseteq \mathbb{R}^d$, consisting of all convex sets $\mathcal{F}$ whose intersection
with $\mathcal{B}$ is contained in the topological boundary $\partial \mathcal{B}$. -/
def failureClass (B : Set (EuclideanSpace ℝ (Fin d))) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {F | Convex ℝ F ∧ F ∩ B ⊆ frontier B}

/-- Definitional unfolding of `failureClass`. -/
theorem failureClass_def (B : Set (EuclideanSpace ℝ (Fin d))) :
    failureClass B = {F | Convex ℝ F ∧ F ∩ B ⊆ frontier B} := (rfl)

/-- Membership criterion for `failureClass`. -/
@[simp, grind =]
theorem mem_failureClass {B F : Set (EuclideanSpace ℝ (Fin d))} :
    F ∈ failureClass B ↔ Convex ℝ F ∧ F ∩ B ⊆ frontier B :=
  Iff.rfl

/-- The directional support function
$B(\mathcal{B}, u) = \sup \{ \langle u, v \rangle \mid v \in \mathcal{B} \}$ of a set
$\mathcal{B} \subseteq \mathbb{R}^d$ in direction $u \in \mathbb{R}^d$. -/
noncomputable def dirSupport (B : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun v ↦ ⟪u, v⟫_ℝ) '' B)

/-- Definitional unfolding of `dirSupport`. -/
theorem dirSupport_def (B : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) :
    dirSupport B u = sSup ((fun v ↦ ⟪u, v⟫_ℝ) '' B) := (rfl)

/-- On the carrier of a `ConvexBody`, `dirSupport` agrees with `ConvexBody.innerSupportFun`. -/
@[simp, grind =]
theorem dirSupport_coe_convexBody (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) :
    dirSupport (K : Set (EuclideanSpace ℝ (Fin d))) u = K.innerSupportFun u := by
  rw [dirSupport_def, ConvexBody.innerSupportFun_def]
  congr 1
  ext r
  simp only [mem_image, real_inner_comm]

/-- The directional support function of a singleton $\{v\}$ in direction $u$ equals
$\langle u, v \rangle$. -/
@[simp, grind =]
theorem dirSupport_singleton (v u : EuclideanSpace ℝ (Fin d)) :
    dirSupport {v} u = ⟪u, v⟫_ℝ := by
  rw [dirSupport_def, image_singleton, csSup_singleton]

/-- Every affine hyperplane $\Pi(u, c)$ is closed. -/
theorem isClosed_hyperplane (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    IsClosed (hyperplane u c) :=
  isClosed_eq (continuous_const.inner continuous_id) continuous_const

/-- Every lower half-space $\Pi^-(u, c)$ is closed. -/
theorem isClosed_lowerHalfSpace (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    IsClosed (lowerHalfSpace u c) :=
  isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- Every upper half-space $\Pi^+(u, c)$ is closed. -/
theorem isClosed_upperHalfSpace (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    IsClosed (upperHalfSpace u c) :=
  isClosed_le continuous_const (continuous_const.inner continuous_id)

/-- Every affine hyperplane $\Pi(u, c)$ is convex. -/
theorem convex_hyperplane (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Convex ℝ (hyperplane u c) := by
  intro x hx y hy a b _ _ hab
  simp only [mem_hyperplane] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy, ← add_mul, hab,
    one_mul]

/-- Every lower half-space $\Pi^-(u, c)$ is convex. -/
theorem convex_lowerHalfSpace (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Convex ℝ (lowerHalfSpace u c) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_lowerHalfSpace] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc a * ⟪u, x⟫_ℝ + b * ⟪u, y⟫_ℝ ≤ a * c + b * c :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = c := by rw [← add_mul, hab, one_mul]

/-- Every upper half-space $\Pi^+(u, c)$ is convex. -/
theorem convex_upperHalfSpace (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Convex ℝ (upperHalfSpace u c) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_upperHalfSpace] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    _ ≤ a * ⟪u, x⟫_ℝ + b * ⟪u, y⟫_ℝ :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- The lower half-space $\Pi^-(u, c)$ is monotone in the threshold $c$. -/
theorem lowerHalfSpace_mono (u : EuclideanSpace ℝ (Fin d)) :
    Monotone (lowerHalfSpace u) :=
  fun _ _ hc _ hv ↦ hv.trans hc

/-- The upper half-space $\Pi^+(u, c)$ is antitone in the threshold $c$. -/
theorem upperHalfSpace_anti (u : EuclideanSpace ℝ (Fin d)) :
    Antitone (upperHalfSpace u) :=
  fun _ _ hc _ hv ↦ hc.trans hv

/-- The empty set belongs to $\mathcal{E}(\mathcal{B})$ for every $\mathcal{B}$. -/
theorem empty_mem_failureClass (B : Set (EuclideanSpace ℝ (Fin d))) :
    ∅ ∈ failureClass B :=
  ⟨convex_empty, by simp⟩

/-- The failure class $\mathcal{E}(\mathcal{B})$ is always nonempty. -/
theorem nonempty_failureClass (B : Set (EuclideanSpace ℝ (Fin d))) :
    (failureClass B).Nonempty :=
  ⟨∅, empty_mem_failureClass B⟩

/-- For a closed set $\mathcal{B}$ and a convex set $\mathcal{F}$, membership
$\mathcal{F} \in \mathcal{E}(\mathcal{B})$ holds if and only if $\mathcal{F}$ is disjoint from
$\mathrm{int}(\mathcal{B})$. -/
theorem mem_failureClass_iff_disjoint_interior {B F : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsClosed B) (hF : Convex ℝ F) :
    F ∈ failureClass B ↔ Disjoint F (interior B) := by
  rw [mem_failureClass, hB.frontier_eq, disjoint_left]
  exact ⟨fun ⟨_, hsub⟩ _ hxF hx_int ↦ (hsub ⟨hxF, interior_subset hx_int⟩).2 hx_int,
    fun hdisj ↦ ⟨hF, fun _ ⟨hxF, hxB⟩ ↦ ⟨hxB, hdisj hxF⟩⟩⟩

private lemma bddAbove_inner_image_of_isBounded {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB_bdd : IsBounded B) (u : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun v ↦ ⟪u, v⟫_ℝ) '' B) := by
  obtain ⟨R, hR⟩ := hB_bdd.exists_pos_norm_le
  refine ⟨‖u‖ * R, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (real_inner_le_norm u v).trans
    (mul_le_mul_of_nonneg_left (hR.2 v hv) (norm_nonneg u))

/-- Every element $v$ of a bounded set $\mathcal{B} \subseteq \mathbb{R}^d$ satisfies
$\langle u, v \rangle \le B(\mathcal{B}, u)$. -/
theorem le_dirSupport_of_mem {B : Set (EuclideanSpace ℝ (Fin d))} (hB_bdd : IsBounded B)
    {v u : EuclideanSpace ℝ (Fin d)} (hv : v ∈ B) :
    ⟪u, v⟫_ℝ ≤ dirSupport B u :=
  le_csSup (bddAbove_inner_image_of_isBounded hB_bdd u) ⟨v, hv, rfl⟩

/-- For a nonempty bounded set $\mathcal{B} \subseteq \mathbb{R}^d$, $B(\mathcal{B}, u) \le c$
holds if and only if $\mathcal{B} \subseteq \Pi^-(u, c)$. -/
theorem dirSupport_le_iff {B : Set (EuclideanSpace ℝ (Fin d))} (hB_ne : B.Nonempty)
    (hB_bdd : IsBounded B) {u : EuclideanSpace ℝ (Fin d)} {c : ℝ} :
    dirSupport B u ≤ c ↔ B ⊆ lowerHalfSpace u c := by
  refine ⟨fun hc v hv ↦ (le_dirSupport_of_mem hB_bdd hv).trans hc, fun hsub ↦ ?_⟩
  refine csSup_le (hB_ne.image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hsub hv

/-- On a nonempty compact set $\mathcal{B} \subseteq \mathbb{R}^d$, the directional support
function $B(\mathcal{B}, u)$ is attained at some point $v \in \mathcal{B}$. -/
theorem exists_mem_eq_dirSupport {B : Set (EuclideanSpace ℝ (Fin d))} (hB_cpt : IsCompact B)
    (hB_ne : B.Nonempty) (u : EuclideanSpace ℝ (Fin d)) :
    ∃ v ∈ B, ⟪u, v⟫_ℝ = dirSupport B u := by
  have hcont : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪u, w⟫_ℝ :=
    Continuous.inner (𝕜 := ℝ) continuous_const continuous_id
  obtain ⟨v, hv, hmax⟩ := hB_cpt.exists_isMaxOn hB_ne hcont.continuousOn
  refine ⟨v, hv, le_antisymm (le_dirSupport_of_mem hB_cpt.isBounded hv) ?_⟩
  exact (dirSupport_le_iff hB_ne hB_cpt.isBounded).mpr fun w hw ↦ hmax hw

/-- For any nonempty closed bounded set $\mathcal{B} \subseteq \mathbb{R}^d$ and unit vector
$u \in S^{d-1}$, the supporting upper half-space $\Pi^+(u, B(\mathcal{B}, u))$ belongs to the
failure class $\mathcal{E}(\mathcal{B})$. -/
theorem upperHalfSpace_dirSupport_mem_failureClass {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB_closed : IsClosed B) (hB_ne : B.Nonempty) (hB_bdd : IsBounded B)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    upperHalfSpace u (dirSupport B u) ∈ failureClass B := by
  rw [mem_failureClass_iff_disjoint_interior hB_closed (convex_upperHalfSpace u (dirSupport B u)),
    disjoint_right]
  have hsub : B ⊆ lowerHalfSpace u (dirSupport B u) :=
    (dirSupport_le_iff hB_ne hB_bdd).mp le_rfl
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
  have hu_inner : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  intro v hv_int hv_upper
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv_int)
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hvδ_mem : v + δ • u ∈ B := by
    apply hball
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hδ.le, hu_norm,
      mul_one]
    exact half_lt_self hε
  have hle : ⟪u, v + δ • u⟫_ℝ ≤ dirSupport B u := hsub hvδ_mem
  rw [inner_add_right, real_inner_smul_right, hu_inner, mul_one] at hle
  rw [mem_upperHalfSpace] at hv_upper
  linarith

/-- Whenever a closed set $\mathcal{B} \subseteq \mathbb{R}^d$ has empty interior, the entire space
`Set.univ` belongs to $\mathcal{E}(\mathcal{B})$. -/
theorem univ_mem_failureClass_of_interior_eq_empty {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB_closed : IsClosed B) (hB_int : interior B = ∅) :
    univ ∈ failureClass B :=
  (mem_failureClass_iff_disjoint_interior hB_closed convex_univ).mpr (by simp [hB_int])

end BasicDefs

/-! ### Separating hyperplanes and two-dimensional empty-interior counterexamples -/

private lemma exists_unit_vector_of_strongDual_ne_zero {d : ℕ}
    {f : StrongDual ℝ (EuclideanSpace ℝ (Fin d))} (hf : f ≠ 0) :
    ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∃ a : ℝ, 0 < a ∧
      ∀ x : EuclideanSpace ℝ (Fin d), ⟪u, x⟫_ℝ = a * f x := by
  let w : EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hf
    simpa [w] using congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) hw0
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  refine ⟨‖w‖⁻¹ • w, ?_, ‖w‖⁻¹, inv_pos.mpr hw_pos, fun x ↦ ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  · rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply]

/-- Unit-sphere hyperplane separation: if $\mathcal{B}, \mathcal{F} \subseteq \mathbb{R}^d$ are
convex sets such that $\mathrm{int}(\mathcal{B})$ and $\mathcal{F}$ are nonempty and
$\mathcal{B} \cap \mathcal{F} \subseteq \partial \mathcal{B}$, then there exist $u \in S^{d-1}$
and $c \in \mathbb{R}$ with $\mathcal{B} \subseteq \Pi^-(u, c)$ and
$\mathcal{F} \subseteq \Pi^+(u, c)$. -/
theorem exists_separating_sphere_of_inter_subset_frontier {d : ℕ}
    {B F : Set (EuclideanSpace ℝ (Fin d))} (hB : Convex ℝ B) (hF : Convex ℝ F)
    (hB_int : (interior B).Nonempty) (hF_ne : F.Nonempty) (hBF : B ∩ F ⊆ frontier B) :
    ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∃ c : ℝ,
      B ⊆ lowerHalfSpace u c ∧ F ⊆ upperHalfSpace u c := by
  have hdisj : Disjoint (interior B) F := by
    rw [disjoint_left]
    intro x hx_int hxF
    exact (hBF ⟨interior_subset hx_int, hxF⟩).2 hx_int
  obtain ⟨f, t, hf_int, hf_F⟩ := geometric_hahn_banach_open hB.interior isOpen_interior hF hdisj
  obtain ⟨x₀, hx₀⟩ := hB_int
  obtain ⟨y₀, hy₀⟩ := hF_ne
  have hf_ne : f ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) ((hf_int x₀ hx₀).trans_le (hf_F y₀ hy₀))
  obtain ⟨u, hu, a, ha_pos, hu_apply⟩ := exists_unit_vector_of_strongDual_ne_zero hf_ne
  refine ⟨u, hu, a * t, ?_, ?_⟩
  · obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    intro x hx
    rw [mem_lowerHalfSpace]
    by_contra hlt_x
    have hgt : a * t < ⟪u, x⟫_ℝ := lt_of_not_ge hlt_x
    let D : ℝ := max (⟪u, x⟫_ℝ - ⟪u, x₀⟫_ℝ) 1
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let s : ℝ := min (1 / 2) ((⟪u, x⟫_ℝ - a * t) / (2 * D))
    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos (sub_pos.mpr hgt) (by linarith))
    have hs_lt_one : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let p : EuclideanSpace ℝ (Fin d) := (1 - s) • x + s • x₀
    have hp_int : p ∈ interior B := by
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨s * r₀, mul_pos hs_pos hr₀, fun w hw ↦ ?_⟩
      have hwp : ‖w - p‖ < s * r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      let x' : EuclideanSpace ℝ (Fin d) := x₀ + s⁻¹ • (w - p)
      have hx'_mem : x' ∈ B := by
        apply hball₀
        rw [Metric.mem_ball, dist_self_add_left, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
        exact (inv_mul_lt_iff₀ hs_pos).mpr hwp
      have hw_eq : (1 - s) • x + s • x' = w := by
        calc (1 - s) • x + s • (x₀ + s⁻¹ • (w - p))
            = p + (s * s⁻¹) • (w - p) := by simp [p, smul_add, add_assoc, smul_smul]
          _ = w := by rw [mul_inv_cancel₀ hs_pos.ne', one_smul, add_sub_cancel]
      rw [← hw_eq]
      exact hB hx hx'_mem (sub_nonneg.mpr hs_lt_one.le) hs_pos.le (sub_add_cancel 1 s)
    have hp_le : ⟪u, p⟫_ℝ ≤ a * t := by
      rw [hu_apply p]
      exact mul_le_mul_of_nonneg_left (hf_int p hp_int).le ha_pos.le
    rw [show ⟪u, p⟫_ℝ = (1 - s) * ⟪u, x⟫_ℝ + s * ⟪u, x₀⟫_ℝ by
      simp [p, inner_add_right, real_inner_smul_right]] at hp_le
    have hsD : s * (⟪u, x⟫_ℝ - ⟪u, x₀⟫_ℝ) ≤ (⟪u, x⟫_ℝ - a * t) / 2 := by
      calc s * (⟪u, x⟫_ℝ - ⟪u, x₀⟫_ℝ)
          ≤ s * D := mul_le_mul_of_nonneg_left (le_max_left _ _) hs_pos.le
        _ ≤ ((⟪u, x⟫_ℝ - a * t) / (2 * D)) * D :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hD_pos.le
        _ = (⟪u, x⟫_ℝ - a * t) / 2 := by
            field_simp [hD_pos.ne']
    linarith
  · intro y hy
    rw [mem_upperHalfSpace, hu_apply y]
    exact mul_le_mul_of_nonneg_left (hf_F y hy) ha_pos.le

/-- The horizontal unit-interval segment $[-1, 1] \times \{0\}$ in `EuclideanSpace ℝ (Fin 2)`. -/
def horizSegment2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | v 0 ∈ Icc (-1) 1 ∧ v 1 = 0}

/-- Definitional unfolding of `horizSegment2D`. -/
theorem horizSegment2D_def :
    horizSegment2D = {v : EuclideanSpace ℝ (Fin 2) | v 0 ∈ Icc (-1) 1 ∧ v 1 = 0} := (rfl)

/-- Membership criterion for `horizSegment2D`. -/
@[simp, grind =]
theorem mem_horizSegment2D {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ horizSegment2D ↔ v 0 ∈ Icc (-1) 1 ∧ v 1 = 0 :=
  Iff.rfl

/-- The vertical unit-interval segment $\{0\} \times [-1, 1]$ in `EuclideanSpace ℝ (Fin 2)`. -/
def vertSegment2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | v 0 = 0 ∧ v 1 ∈ Icc (-1) 1}

/-- Definitional unfolding of `vertSegment2D`. -/
theorem vertSegment2D_def :
    vertSegment2D = {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0 ∧ v 1 ∈ Icc (-1) 1} := (rfl)

/-- Membership criterion for `vertSegment2D`. -/
@[simp, grind =]
theorem mem_vertSegment2D {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ vertSegment2D ↔ v 0 = 0 ∧ v 1 ∈ Icc (-1) 1 :=
  Iff.rfl

private lemma horizSegment2D_eq_image :
    horizSegment2D =
      (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) '' Icc (-1) 1 := by
  ext v
  simp only [mem_horizSegment2D, mem_image]
  refine ⟨fun ⟨hv0, hv1⟩ ↦ ⟨v 0, hv0, ?_⟩, ?_⟩
  · ext i
    fin_cases i <;> simp [hv1]
  · rintro ⟨t, ht, rfl⟩
    simpa using ht

private lemma vertSegment2D_eq_image :
    vertSegment2D =
      (fun t : ℝ ↦ t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) '' Icc (-1) 1 := by
  ext v
  simp only [mem_vertSegment2D, mem_image]
  refine ⟨fun ⟨hv0, hv1⟩ ↦ ⟨v 1, hv1, ?_⟩, ?_⟩
  · ext i
    fin_cases i <;> simp [hv0]
  · rintro ⟨t, ht, rfl⟩
    simpa using ht

/-- The horizontal segment `horizSegment2D` is compact. -/
theorem isCompact_horizSegment2D : IsCompact horizSegment2D := by
  rw [horizSegment2D_eq_image]
  exact isCompact_Icc.image (continuous_id.smul continuous_const)

/-- The horizontal segment `horizSegment2D` is convex. -/
theorem convex_horizSegment2D : Convex ℝ horizSegment2D := by
  rw [horizSegment2D_eq_image]
  exact (convex_Icc (-1 : ℝ) 1).linear_image
    (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))

/-- The horizontal segment `horizSegment2D` is nonempty. -/
theorem nonempty_horizSegment2D : horizSegment2D.Nonempty :=
  ⟨0, ⟨⟨by norm_num, zero_le_one⟩, rfl⟩⟩

/-- The horizontal segment `horizSegment2D` has empty interior in `EuclideanSpace ℝ (Fin 2)`. -/
theorem interior_horizSegment2D_eq_empty : interior horizSegment2D = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hw_mem : v + (ε / 2) • e₁ ∈ horizSegment2D := by
    apply hball
    rw [Metric.mem_ball, dist_self_add_left, norm_smul,
      Real.norm_of_nonneg (half_pos hε).le, PiLp.norm_single, norm_one, mul_one]
    exact half_lt_self hε
  have hv1 : v 1 = 0 := (interior_subset hv).2
  have hw1 : (v + (ε / 2) • e₁) 1 = 0 := hw_mem.2
  have he1 : e₁ 1 = 1 := by simp [e₁]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv1, he1, mul_one, zero_add] at hw1
  linarith [half_pos hε]

/-- The vertical segment `vertSegment2D` is compact. -/
theorem isCompact_vertSegment2D : IsCompact vertSegment2D := by
  rw [vertSegment2D_eq_image]
  exact isCompact_Icc.image (continuous_id.smul continuous_const)

/-- The vertical segment `vertSegment2D` is convex. -/
theorem convex_vertSegment2D : Convex ℝ vertSegment2D := by
  rw [vertSegment2D_eq_image]
  exact (convex_Icc (-1 : ℝ) 1).linear_image
    (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))

/-- The vertical segment `vertSegment2D` is nonempty. -/
theorem nonempty_vertSegment2D : vertSegment2D.Nonempty :=
  ⟨0, ⟨rfl, ⟨by norm_num, zero_le_one⟩⟩⟩

/-- The intersection `horizSegment2D ∩ vertSegment2D` is contained in `frontier horizSegment2D`. -/
theorem horizSegment2D_inter_vertSegment2D_subset_frontier :
    horizSegment2D ∩ vertSegment2D ⊆ frontier horizSegment2D := by
  rw [isCompact_horizSegment2D.isClosed.frontier_eq, interior_horizSegment2D_eq_empty, sdiff_empty]
  exact inter_subset_left

/-- The vertical segment `vertSegment2D` belongs to `failureClass horizSegment2D`. -/
theorem vertSegment2D_mem_failureClass_horizSegment2D :
    vertSegment2D ∈ failureClass horizSegment2D :=
  ⟨convex_vertSegment2D,
    (inter_comm vertSegment2D horizSegment2D).subset.trans
      horizSegment2D_inter_vertSegment2D_subset_frontier⟩

/-- Because `horizSegment2D` is closed with empty interior, `Set.univ` lies in
`failureClass horizSegment2D`. -/
theorem univ_mem_failureClass_horizSegment2D :
    univ ∈ failureClass horizSegment2D :=
  univ_mem_failureClass_of_interior_eq_empty isCompact_horizSegment2D.isClosed
    interior_horizSegment2D_eq_empty

/-- Counterexample when $\mathrm{int}(\mathcal{B}) = \emptyset$: although `horizSegment2D` and
`vertSegment2D` are nonempty compact convex sets in $\mathbb{R}^2$ satisfying
$\mathcal{B} \cap \mathcal{F} \subseteq \partial \mathcal{B}$, no unit vector $u \in S^1$ and
threshold $c \in \mathbb{R}$ separate them into $\Pi^-(u, c)$ and $\Pi^+(u, c)$. -/
theorem not_exists_separating_sphere_horizSegment2D_vertSegment2D :
    ¬ ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ c : ℝ,
      horizSegment2D ⊆ lowerHalfSpace u c ∧ vertSegment2D ⊆ upperHalfSpace u c := by
  rintro ⟨u, hu, c, hH, hV⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have h0H : (0 : EuclideanSpace ℝ (Fin 2)) ∈ horizSegment2D :=
    ⟨⟨by norm_num, zero_le_one⟩, rfl⟩
  have h0V : (0 : EuclideanSpace ℝ (Fin 2)) ∈ vertSegment2D :=
    ⟨rfl, ⟨by norm_num, zero_le_one⟩⟩
  have hc0 : c = 0 := by
    have h1 : 0 ≤ c := by simpa using hH h0H
    have h2 : c ≤ 0 := by simpa using hV h0V
    linarith
  subst hc0
  have he₀_pos : e₀ ∈ horizSegment2D := by simp [e₀]
  have he₀_neg : -e₀ ∈ horizSegment2D := by simp [e₀]
  have he₁_pos : e₁ ∈ vertSegment2D := by simp [e₁]
  have he₁_neg : -e₁ ∈ vertSegment2D := by simp [e₁]
  have hu0_le : u 0 ≤ 0 := by
    simpa [e₀, EuclideanSpace.inner_single_right] using hH he₀_pos
  have hu0_ge : 0 ≤ u 0 := by
    have h : ⟪u, -e₀⟫_ℝ ≤ 0 := hH he₀_neg
    rw [inner_neg_right] at h
    have h' : -(u 0) ≤ 0 := by simpa [e₀, EuclideanSpace.inner_single_right] using h
    linarith
  have hu1_ge : 0 ≤ u 1 := by
    simpa [e₁, EuclideanSpace.inner_single_right] using hV he₁_pos
  have hu1_le : u 1 ≤ 0 := by
    have h : 0 ≤ ⟪u, -e₁⟫_ℝ := hV he₁_neg
    rw [inner_neg_right] at h
    have h' : 0 ≤ -(u 1) := by simpa [e₁, EuclideanSpace.inner_single_right] using h
    linarith
  have hu_zero : u = 0 := by
    ext i
    fin_cases i <;> simp <;> linarith
  rw [hu_zero, Metric.mem_sphere, dist_self] at hu
  exact zero_ne_one hu

/-! ### Supporting half-space intersection representation -/

/-- Every nonempty compact convex set $\mathcal{B} \subseteq \mathbb{R}^d$ equals the intersection
of its supporting lower half-spaces $\Pi^-(u, B(\mathcal{B}, u))$ over all unit directions
$u \in S^{d-1}$. -/
theorem eq_biInter_lowerHalfSpace_dirSupport {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_cpt : IsCompact B) (hB_conv : Convex ℝ B)
    (hB_ne : B.Nonempty) :
    B = ⋂ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      lowerHalfSpace u (dirSupport B u) := by
  refine Subset.antisymm
    (subset_iInter₂ fun u _ v hv ↦ le_dirSupport_of_mem hB_cpt.isBounded hv) ?_
  intro x hx
  by_contra hxB
  obtain ⟨f, c, hfB, hfx⟩ := geometric_hahn_banach_closed_point hB_conv hB_cpt.isClosed hxB
  obtain ⟨y₀, hy₀⟩ := hB_ne
  have hf_ne : f ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) ((hfB y₀ hy₀).trans hfx)
  obtain ⟨u, hu, a, ha_pos, hu_apply⟩ := exists_unit_vector_of_strongDual_ne_zero hf_ne
  have hdir_le : dirSupport B u ≤ a * c := by
    refine (dirSupport_le_iff ⟨y₀, hy₀⟩ hB_cpt.isBounded).mpr fun y hy ↦ ?_
    rw [mem_lowerHalfSpace, hu_apply y]
    exact mul_le_mul_of_nonneg_left (hfB y hy).le ha_pos.le
  have hx_le : ⟪u, x⟫_ℝ ≤ dirSupport B u := mem_iInter₂.mp hx u hu
  have hx_gt : a * c < ⟪u, x⟫_ℝ := by
    rw [hu_apply x]
    exact mul_lt_mul_of_pos_left hfx ha_pos
  linarith

/-- If a nonempty compact convex set $\mathcal{B} \subseteq \mathbb{R}^d$ satisfies
$B(\mathcal{B}, u) = C(u)$ for every $u \in S^{d-1}$, then
$\mathcal{B} = \bigcap_{u \in S^{d-1}} \Pi^-(u, C(u))$. -/
theorem eq_biInter_lowerHalfSpace_of_dirSupport_eq {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} {C : EuclideanSpace ℝ (Fin d) → ℝ}
    (hB_cpt : IsCompact B) (hB_conv : Convex ℝ B) (hB_ne : B.Nonempty)
    (h_eq : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, dirSupport B u = C u) :
    B = ⋂ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, lowerHalfSpace u (C u) := by
  rw [eq_biInter_lowerHalfSpace_dirSupport hB_cpt hB_conv hB_ne]
  exact iInter₂_congr fun u hu ↦ by rw [h_eq u hu]

/-- Two nonempty compact convex sets in $\mathbb{R}^d$ with equal directional support functions on
$S^{d-1}$ are equal. -/
theorem eq_of_dirSupport_eq {d : ℕ}
    {B₁ B₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hB₁_cpt : IsCompact B₁) (hB₁_conv : Convex ℝ B₁) (hB₁_ne : B₁.Nonempty)
    (hB₂_cpt : IsCompact B₂) (hB₂_conv : Convex ℝ B₂) (hB₂_ne : B₂.Nonempty)
    (h_eq : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      dirSupport B₁ u = dirSupport B₂ u) :
    B₁ = B₂ := by
  rw [eq_biInter_lowerHalfSpace_dirSupport hB₁_cpt hB₁_conv hB₁_ne,
    eq_biInter_lowerHalfSpace_dirSupport hB₂_cpt hB₂_conv hB₂_ne]
  exact iInter₂_congr fun u hu ↦ by rw [h_eq u hu]

/-! ### Closed convex-hull contour constructions -/

section HullContour

/-- The closed convex-hull contour region
$\mathrm{cl}(\mathrm{conv}\{ x + (C(u) - \langle u, x \rangle)^+ u : u \in S^{d-1} \})$
centered at $x \in \mathbb{R}^d$ for a directional threshold function
$C \colon \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def hullContourSet {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  closure (convexHull ℝ
    ((fun u ↦ x + max (C u - ⟪u, x⟫_ℝ) 0 • u) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))

/-- Definitional unfolding of `hullContourSet`. -/
theorem hullContourSet_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → ℝ) :
    hullContourSet x C = closure (convexHull ℝ
      ((fun u ↦ x + max (C u - ⟪u, x⟫_ℝ) 0 • u) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) := (rfl)

/-- The $\varepsilon$-padded closed convex-hull contour region
$\mathrm{cl}(\mathrm{conv}\{ x + \max(C(u) - \langle u, x \rangle, \varepsilon) u
: u \in S^{d-1} \})$ centered at $x \in \mathbb{R}^d$ with radial floor
$\varepsilon \in \mathbb{R}$. -/
noncomputable def paddedHullContourSet {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (C : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  closure (convexHull ℝ
    ((fun u ↦ x + max (C u - ⟪u, x⟫_ℝ) ε • u) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))

/-- Definitional unfolding of `paddedHullContourSet`. -/
theorem paddedHullContourSet_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (C : EuclideanSpace ℝ (Fin d) → ℝ) :
    paddedHullContourSet x ε C = closure (convexHull ℝ
      ((fun u ↦ x + max (C u - ⟪u, x⟫_ℝ) ε • u) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) := (rfl)

/-- At radial floor $\varepsilon = 0$, `paddedHullContourSet` reduces definitionally to
`hullContourSet`. -/
@[simp, grind =]
theorem paddedHullContourSet_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → ℝ) :
    paddedHullContourSet x 0 C = hullContourSet x C := (rfl)

private lemma mem_paddedHullContourSet_gen {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (C : EuclideanSpace ℝ (Fin d) → ℝ) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    x + max (C u - ⟪u, x⟫_ℝ) ε • u ∈ paddedHullContourSet x ε C :=
  subset_closure (subset_convexHull ℝ _ ⟨u, hu, rfl⟩)

/-- For every center $x$, padding $\varepsilon$, and directional function $C$,
`paddedHullContourSet x ε C` is closed. -/
theorem isClosed_paddedHullContourSet {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (C : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClosed (paddedHullContourSet x ε C) :=
  isClosed_closure

/-- For every center $x$ and directional function $C$, `hullContourSet x C` is closed. -/
theorem isClosed_hullContourSet {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClosed (hullContourSet x C) :=
  isClosed_paddedHullContourSet x 0 C

/-- For every center $x$, padding $\varepsilon$, and directional function $C$,
`paddedHullContourSet x ε C` is convex. -/
theorem convex_paddedHullContourSet {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (C : EuclideanSpace ℝ (Fin d) → ℝ) :
    Convex ℝ (paddedHullContourSet x ε C) :=
  (convex_convexHull ℝ _).closure

/-- For every center $x$ and directional function $C$, `hullContourSet x C` is convex. -/
theorem convex_hullContourSet {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → ℝ) :
    Convex ℝ (hullContourSet x C) :=
  convex_paddedHullContourSet x 0 C

/-- Whenever $C$ is bounded above on $S^{d-1}$, `paddedHullContourSet x ε C` is compact. -/
theorem isCompact_paddedHullContourSet {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    {C : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC : BddAbove (C '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    IsCompact (paddedHullContourSet x ε C) := by
  obtain ⟨M, hM⟩ := hC
  let R : ℝ := max |ε| |M + ‖x‖|
  refine IsCompact.of_isClosed_subset (isCompact_closedBall x R) isClosed_closure ?_
  refine Metric.isClosed_closedBall.closure_subset_iff.mpr
    (convexHull_min ?_ (convex_closedBall x R))
  rintro _ ⟨u, hu, rfl⟩
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
  have hCu_le : C u ≤ M := hM ⟨u, hu, rfl⟩
  have hux_abs : |⟪u, x⟫_ℝ| ≤ ‖x‖ := by
    simpa [hu_norm] using abs_real_inner_le_norm u x
  have hux_neg : -⟪u, x⟫_ℝ ≤ ‖x‖ := (neg_le_abs _).trans hux_abs
  have hsub_le : C u - ⟪u, x⟫_ℝ ≤ R := by
    calc C u - ⟪u, x⟫_ℝ ≤ M + ‖x‖ := by linarith
      _ ≤ |M + ‖x‖| := le_abs_self _
      _ ≤ R := le_max_right _ _
  have ht_abs : |max (C u - ⟪u, x⟫_ℝ) ε| ≤ R := by
    refine abs_le.mpr ⟨?_, max_le hsub_le ((le_abs_self ε).trans (le_max_left _ _))⟩
    calc -R ≤ -|ε| := neg_le_neg (le_max_left _ _)
      _ ≤ ε := neg_abs_le ε
      _ ≤ max (C u - ⟪u, x⟫_ℝ) ε := le_max_right _ _
  rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
  exact ht_abs

/-- Whenever $C$ is bounded above on $S^{d-1}$, `hullContourSet x C` is compact. -/
theorem isCompact_hullContourSet {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC : BddAbove (C '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    IsCompact (hullContourSet x C) :=
  isCompact_paddedHullContourSet x 0 hC

/-- When $C$ is bounded above on $S^{d-1}$, the directional support of `paddedHullContourSet x ε C`
dominates $C$ in every unit direction $u \in S^{d-1}$. -/
theorem le_dirSupport_paddedHullContourSet {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    {C : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC : BddAbove (C '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    C u ≤ dirSupport (paddedHullContourSet x ε C) u := by
  have hmem := mem_paddedHullContourSet_gen x ε C hu
  have hle := le_dirSupport_of_mem (u := u) (isCompact_paddedHullContourSet x ε hC).isBounded hmem
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
  have hu_inner : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  rw [inner_add_right, real_inner_smul_right, hu_inner, mul_one] at hle
  linarith [le_max_left (C u - ⟪u, x⟫_ℝ) ε]

/-- When $C$ is bounded above on $S^{d-1}$, the directional support of `hullContourSet x C`
dominates $C$ in every unit direction $u \in S^{d-1}$. -/
theorem le_dirSupport_hullContourSet {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC : BddAbove (C '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    C u ≤ dirSupport (hullContourSet x C) u :=
  le_dirSupport_paddedHullContourSet x 0 hC hu

private lemma single_mem_sphere {d : ℕ} (i : Fin d) :
    EuclideanSpace.single i (1 : ℝ) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]

/-- In positive dimension $d \ge 1$, `paddedHullContourSet x ε C` is nonempty. -/
theorem nonempty_paddedHullContourSet {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (C : EuclideanSpace ℝ (Fin d) → ℝ) :
    (paddedHullContourSet x ε C).Nonempty :=
  ⟨_, mem_paddedHullContourSet_gen x ε C (single_mem_sphere ⟨0, NeZero.pos d⟩)⟩

/-- In positive dimension $d \ge 1$, `hullContourSet x C` is nonempty. -/
theorem nonempty_hullContourSet {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → ℝ) :
    (hullContourSet x C).Nonempty :=
  nonempty_paddedHullContourSet x 0 C

/-- In positive dimension $d \ge 1$, if $C(u) \le \langle u, x \rangle$ for all $u \in S^{d-1}$,
then `hullContourSet x C` collapses to the singleton $\{x\}$. -/
theorem hullContourSet_eq_singleton_of_forall_le {d : ℕ} [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) {C : EuclideanSpace ℝ (Fin d) → ℝ}
    (hle : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, C u ≤ ⟪u, x⟫_ℝ) :
    hullContourSet x C = {x} := by
  have himg : ((fun u ↦ x + max (C u - ⟪u, x⟫_ℝ) 0 • u) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) = {x} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      have hmax : max (C u - ⟪u, x⟫_ℝ) 0 = 0 := max_eq_right (sub_nonpos.mpr (hle u hu))
      simp [hmax]
    · intro y hy
      let u₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
      have hu₀ : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
        single_mem_sphere ⟨0, NeZero.pos d⟩
      refine ⟨u₀, hu₀, ?_⟩
      have hmax : max (C u₀ - ⟪u₀, x⟫_ℝ) 0 = 0 := max_eq_right (sub_nonpos.mpr (hle u₀ hu₀))
      dsimp only
      rw [mem_singleton_iff.mp hy, hmax, zero_smul, add_zero]
  rw [hullContourSet_def, himg, convexHull_singleton, isClosed_singleton.closure_eq]

/-- In positive dimension $d \ge 1$, if $C(u) \le \langle u, x \rangle$ for all $u \in S^{d-1}$,
then `hullContourSet x C` has empty interior. -/
theorem interior_hullContourSet_eq_empty_of_forall_le {d : ℕ} [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) {C : EuclideanSpace ℝ (Fin d) → ℝ}
    (hle : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, C u ≤ ⟪u, x⟫_ℝ) :
    interior (hullContourSet x C) = ∅ := by
  rw [hullContourSet_eq_singleton_of_forall_le x hle, eq_empty_iff_forall_notMem]
  intro v hv
  have hvx : v = x := interior_subset hv
  subst hvx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv)
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have hmem : v + (ε / 2) • e₀ ∈ ({v} : Set (EuclideanSpace ℝ (Fin d))) := by
    apply hball
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (half_pos hε).le,
      PiLp.norm_single, norm_one, mul_one]
    exact half_lt_self hε
  have hzero : (ε / 2) • e₀ = 0 := by simpa using hmem
  have hnorm : ‖(ε / 2) • e₀‖ = 0 := by rw [hzero, norm_zero]
  rw [norm_smul, Real.norm_of_nonneg (half_pos hε).le, PiLp.norm_single, norm_one,
    mul_one] at hnorm
  linarith [half_pos hε]

private lemma mem_interior_paddedHullContourSet_of_forall_max_ge {d : ℕ} [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (C : EuclideanSpace ℝ (Fin d) → ℝ)
    {r : ℝ} (hr : 0 < r)
    (hge : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      r ≤ max (C u - ⟪u, x⟫_ℝ) ε) :
    x ∈ interior (paddedHullContourSet x ε C) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨r / (d : ℝ), div_pos hr hd_pos, fun y hy ↦ ?_⟩
  have hyx_lt : ‖y - x‖ < r / (d : ℝ) := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  let z : EuclideanSpace ℝ (Fin d) := y - x
  have hcoord : ∀ i : Fin d,
      x + ((d : ℝ) * z i) • EuclideanSpace.single i (1 : ℝ) ∈ paddedHullContourSet x ε C := by
    intro i
    let eᵢ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    have he_pos : eᵢ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := single_mem_sphere i
    have he_neg : -eᵢ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simpa [Metric.mem_sphere] using he_pos
    set c₁ : ℝ := max (C eᵢ - ⟪eᵢ, x⟫_ℝ) ε
    set c₂ : ℝ := max (C (-eᵢ) - ⟪-eᵢ, x⟫_ℝ) ε
    have hc₁ : r ≤ c₁ := hge eᵢ he_pos
    have hc₂ : r ≤ c₂ := hge (-eᵢ) he_neg
    have hp_pos : x + c₁ • eᵢ ∈ paddedHullContourSet x ε C :=
      mem_paddedHullContourSet_gen x ε C he_pos
    have hp_neg : x - c₂ • eᵢ ∈ paddedHullContourSet x ε C := by
      have hneg_eq : x - c₂ • eᵢ = x + max (C (-eᵢ) - ⟪-eᵢ, x⟫_ℝ) ε • (-eᵢ) := by
        rw [sub_eq_add_neg, ← smul_neg]
      rw [hneg_eq]
      exact mem_paddedHullContourSet_gen x ε C he_neg
    set wᵢ : ℝ := (d : ℝ) * z i
    have hzi_abs : |z i| ≤ ‖z‖ := by
      have hinner : z i = ⟪eᵢ, z⟫_ℝ := by simp [eᵢ, EuclideanSpace.inner_single_left]
      rw [hinner]
      have he_norm : ‖eᵢ‖ = 1 := by simpa [Metric.mem_sphere] using he_pos
      simpa [he_norm] using abs_real_inner_le_norm eᵢ z
    have hwᵢ_abs : |wᵢ| < r := by
      rw [abs_mul, abs_of_pos hd_pos]
      calc (d : ℝ) * |z i| ≤ (d : ℝ) * ‖z‖ := mul_le_mul_of_nonneg_left hzi_abs hd_pos.le
        _ < (d : ℝ) * (r / (d : ℝ)) := mul_lt_mul_of_pos_left hyx_lt hd_pos
        _ = r := mul_div_cancel₀ r hd_ne
    have hwᵢ_bounds := abs_lt.mp hwᵢ_abs
    have hsum_pos : 0 < c₁ + c₂ := by linarith
    set a : ℝ := (c₁ - wᵢ) / (c₁ + c₂)
    set b : ℝ := (wᵢ + c₂) / (c₁ + c₂)
    have ha_nonneg : 0 ≤ a := div_nonneg (by linarith) hsum_pos.le
    have hb_nonneg : 0 ≤ b := div_nonneg (by linarith) hsum_pos.le
    have hab : a + b = 1 := by
      rw [← add_div, show c₁ - wᵢ + (wᵢ + c₂) = c₁ + c₂ by ring, div_self hsum_pos.ne']
    have hcomb : a • (x - c₂ • eᵢ) + b • (x + c₁ • eᵢ) = x + wᵢ • eᵢ := by
      have hcoef : b * c₁ - a * c₂ = wᵢ := by
        dsimp only [a, b]
        field_simp [hsum_pos.ne']
        ring
      calc a • (x - c₂ • eᵢ) + b • (x + c₁ • eᵢ)
          = (a + b) • x + (b * c₁ - a * c₂) • eᵢ := by module
        _ = x + wᵢ • eᵢ := by rw [hab, one_smul, hcoef]
    rw [← hcomb]
    exact (convex_paddedHullContourSet x ε C) hp_neg hp_pos ha_nonneg hb_nonneg hab
  have hsum_weights : ∑ _i : Fin d, (d : ℝ)⁻¹ = 1 := by
    simp [mul_inv_cancel₀ hd_ne]
  have hmem_avg :
      ∑ i : Fin d, (d : ℝ)⁻¹ • (x + ((d : ℝ) * z i) • EuclideanSpace.single i (1 : ℝ)) ∈
        paddedHullContourSet x ε C :=
    (convex_paddedHullContourSet x ε C).sum_mem
      (fun _ _ ↦ inv_nonneg.mpr hd_pos.le) hsum_weights fun i _ ↦ hcoord i
  have havg_eq :
      ∑ i : Fin d, (d : ℝ)⁻¹ • (x + ((d : ℝ) * z i) • EuclideanSpace.single i (1 : ℝ)) = y := by
    have hz_sum : ∑ i : Fin d, z i • EuclideanSpace.single i (1 : ℝ) = z := by
      ext j
      change EuclideanSpace.proj (𝕜 := ℝ) j
          (∑ i : Fin d, z i • EuclideanSpace.single i (1 : ℝ)) = z j
      rw [map_sum]
      simp
    calc ∑ i : Fin d, (d : ℝ)⁻¹ • (x + ((d : ℝ) * z i) • EuclideanSpace.single i (1 : ℝ))
        = ∑ i : Fin d, ((d : ℝ)⁻¹ • x + z i • EuclideanSpace.single i (1 : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_add, smul_smul, inv_mul_cancel_left₀ hd_ne]
      _ = (∑ _i : Fin d, (d : ℝ)⁻¹) • x +
            ∑ i : Fin d, z i • EuclideanSpace.single i (1 : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_smul]
      _ = y := by
          rw [hsum_weights, one_smul, hz_sum, add_sub_cancel]
  rwa [havg_eq] at hmem_avg

/-- In positive dimension $d \ge 1$, if $C(u) - \langle u, x \rangle \ge r > 0$ for every
$u \in S^{d-1}$, then the center $x$ lies in the interior of `hullContourSet x C`. -/
theorem mem_interior_hullContourSet_of_forall_sub_ge {d : ℕ} [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) {C : EuclideanSpace ℝ (Fin d) → ℝ}
    {r : ℝ} (hr : 0 < r)
    (hge : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, r ≤ C u - ⟪u, x⟫_ℝ) :
    x ∈ interior (hullContourSet x C) :=
  mem_interior_paddedHullContourSet_of_forall_max_ge x 0 C hr
    fun u hu ↦ (hge u hu).trans (le_max_left _ _)

/-- In positive dimension $d \ge 1$, if $C$ is continuous on $S^{d-1}$ and satisfies
$C(u) - \langle u, x \rangle > 0$ for every $u \in S^{d-1}$, then the center $x$ lies in the
interior of `hullContourSet x C`. -/
theorem mem_interior_hullContourSet_of_continuousOn {d : ℕ} [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) {C : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC_cont : ContinuousOn C (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hpos : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < C u - ⟪u, x⟫_ℝ) :
    x ∈ interior (hullContourSet x C) := by
  have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, single_mem_sphere ⟨0, NeZero.pos d⟩⟩
  have hsub_cont :
      ContinuousOn (fun u ↦ C u - ⟪u, x⟫_ℝ) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    hC_cont.sub (continuous_id.inner continuous_const).continuousOn
  obtain ⟨u₀, hu₀, hmin⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn hsphere_ne hsub_cont
  exact mem_interior_hullContourSet_of_forall_sub_ge x (hpos u₀ hu₀) fun u hu ↦ hmin hu

/-- In positive dimension $d \ge 1$, for every positive radial floor $\varepsilon > 0$ and every
directional function $C$, the center $x$ unconditionally lies in the interior of
`paddedHullContourSet x ε C`. -/
theorem mem_interior_paddedHullContourSet {d : ℕ} [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε)
    (C : EuclideanSpace ℝ (Fin d) → ℝ) :
    x ∈ interior (paddedHullContourSet x ε C) :=
  mem_interior_paddedHullContourSet_of_forall_max_ge x ε C hε fun _ _ ↦ le_max_right _ _

end HullContour

end Papers.arxiv_2305_09239
