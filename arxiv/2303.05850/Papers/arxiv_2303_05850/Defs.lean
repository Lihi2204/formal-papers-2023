module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasil Zhelinski, Boyan Zlatanov, "On the UC
   and UC* properties and the existence of best proximity points in metric spaces",
   arXiv:2303.05850 (v2), https://arxiv.org/abs/2303.05850. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Convex.Uniform.Modulus

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Core Definitions for $UC$, $UC^*$, $RUC^*$, $BUC$, and Best Proximity Points

This module defines the fundamental cyclic mapping, best proximity point, coupled best proximity
point, $UC$, $UC^*$, restricted $UC^*$ ($RUC^*$), bounded $UC$ ($BUC$), $\phi$-uniformly convex
set, and directional modulus of convexity predicates from Zhelinski and Zlatanov
(`arXiv:2303.05850v2`), built on the canonical set distance `Metric.setDist` from
`PaperLib.Geometry.FermatSteiner.Basic`, `TauCeti.modulusOfConvexity`, and Mathlib's
`UniformConvexSpace` / `StrictConvexSpace`.

## Main declarations

- `setDist_eq_sInf`, `setDist_eq_zero_of_not_disjoint`, `setDist_le_of_tendsto`: bridge lemmas
  relating canonical `Metric.setDist A B` to $\inf\{\rho(a, b) : a \in A, b \in B\}$.
- `IsCyclicPairMap`, `IsBestProximityPt`, `IsCyclicContraction`, `IsSuzukiCyclicContraction`:
  cyclic maps $T$ swapping $A$ and $B$, best proximity points $\rho(x, Tx) = \mathrm{dist}(A, B)$,
  Eldred–Veeramani cyclic contractions, and Suzuki–Kikkawa–Vetro generalized cyclic contractions.
- `HasUC`, `HasUCStarCond`, `HasUCStar`, `HasRUCStar`, `HasBUC`: the $UC$, $UC^*$, restricted
  $UC^*$ ($RUC^*$), and bounded $UC$ ($BUC$) properties for ordered pairs $(A, B)$, including
  `hasUC_of_setDist_eq_zero` and `HasUC.mono`.
- `IsCoupledBestProximityPt`, `IsCoupledCyclicPair`, `IsCoupledCyclicContraction`: coupled best
  proximity points and cyclic contraction pairs $(F, G)$ on $A \times A$ and $B \times B$.
- `HasPositivePropertyAbout`, `IsUniformlyConvexSetAbout`: positive-property gauges $\phi$ and sets
  uniformly convex about $\phi$.
- `directionalModulusOfConvexity`, `IsUCED`, `IsUniformlyConvexInDirection`,
  `strictConvexSpace_iff_norm_add_lt_two`, `UniformConvexSpace.isUCED`: directional modulus of
  convexity $\delta_{\|\cdot\|}(z, \varepsilon)$, uniform convexity in every direction ($UCED$),
  uniform convexity in a single direction $z$, strict convexity characterization on the unit sphere,
  and the implication from uniform convexity to $UCED$.

## Source correspondence

- `Annual_FMI_Zhelinski-Zlatanov-revised.tex` (`arXiv:2303.05850v2`):
  - `\label{Definition:1}` (L85–91): bridged via `UniformConvexSpace`,
    `TauCeti.modulusOfConvexity`, and `UniformConvexSpace.isUCED`
  - `\label{Definition:2}` (L93–95): `IsCyclicPairMap`
  - `\label{Definition:3}` (L97–100): `Metric.setDist`, `IsBestProximityPt`
  - `\label{Definition:4}` (L102–108): `IsCyclicContraction`
  - `\label{Definition:8}` (L136–138): `strictConvexSpace_iff_norm_add_lt_two`
  - `\label{Definition:10}` (L151–156): `HasUC`
  - `\label{Proposition:12}` (L167–170): `hasUC_of_setDist_eq_zero`
  - `\label{Proposition:13}` (L172–175): `HasUC.mono`
  - `\label{Definition:17}` (L241–249): `directionalModulusOfConvexity`, `IsUCED`,
    `UniformConvexSpace.isUCED`
  - `\label{Definition:19}` (L257–270): `HasUCStarCond`, `HasUCStar`
  - Definition 19a (L274–286): `HasRUCStar`
  - `\label{Definition:22}` (L298–302): `IsCoupledBestProximityPt`
  - `\label{Definition:23}` (L304–306): `IsCoupledCyclicPair`
  - `\label{Definition:24}` (L308–315): `IsCoupledCyclicContraction`
  - `\label{Definition:27}` (L381–393): `HasBUC`
  - `\label{Definition:38}` (L705–710): `HasPositivePropertyAbout`
  - `\label{Definition:40}` (L740–742): `IsUniformlyConvexSetAbout`
  - `\label{Definition:47}` (L972–975): `IsUniformlyConvexInDirection`
-/

@[expose] public section

namespace Papers.arxiv_2303_05850

open Filter Metric Set
open scoped Topology

section SetDistance

variable {X : Type*} [PseudoMetricSpace X]

/-- Distance between two subsets $A, B \subseteq X$ of a pseudometric space, defined as
$\inf\{\rho(a, b) : a \in A, b \in B\}$ (and `0` if either set is empty). -/
noncomputable def setDist (A B : Set X) : ℝ :=
  sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, d = dist a b}

/-- Equivalence between `setDist A B` and the explicit real infimum
$\inf\{\rho(a, b) : a \in A, b \in B\}$. -/
theorem setDist_eq_sInf (A B : Set X) :
    setDist A B = sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, d = dist a b} := rfl

private lemma bddBelow_setDistSet (A B : Set X) :
    BddBelow {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, d = dist a b} :=
  ⟨0, by rintro d ⟨a, _, b, _, rfl⟩; exact dist_nonneg⟩

private lemma nonempty_setDistSet {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, d = dist a b}.Nonempty :=
  let ⟨a, ha⟩ := hA; let ⟨b, hb⟩ := hB; ⟨dist a b, a, ha, b, hb, rfl⟩

/-- `setDist A B` is always nonnegative. -/
theorem setDist_nonneg (A B : Set X) : 0 ≤ setDist A B :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ dist_nonneg

/-- Symmetry of `setDist`. -/
theorem setDist_comm (A B : Set X) : setDist A B = setDist B A := by
  unfold setDist
  congr 1; ext d
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, h.trans (dist_comm a b)⟩,
    fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, h.trans (dist_comm b a)⟩⟩

/-- For every `a ∈ A` and `b ∈ B`, `setDist A B ≤ dist a b`. -/
theorem setDist_le_dist {A B : Set X} {a b : X} (ha : a ∈ A) (hb : b ∈ B) :
    setDist A B ≤ dist a b :=
  csInf_le (bddBelow_setDistSet A B) ⟨a, ha, b, hb, rfl⟩

/-- Lower-bound characterization of `setDist` on nonempty subsets. -/
theorem le_setDist_iff {A B : Set X} {r : ℝ} (hA : A.Nonempty) (hB : B.Nonempty) :
    r ≤ setDist A B ↔ ∀ a ∈ A, ∀ b ∈ B, r ≤ dist a b := by
  refine ⟨fun h a ha b hb ↦ h.trans (setDist_le_dist ha hb), fun h ↦ ?_⟩
  refine le_csInf (nonempty_setDistSet hA hB) ?_
  rintro d ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

/-- Strict upper-bound characterization of `setDist` on nonempty subsets. -/
theorem setDist_lt_iff {A B : Set X} {r : ℝ} (hA : A.Nonempty) (hB : B.Nonempty) :
    setDist A B < r ↔ ∃ a ∈ A, ∃ b ∈ B, dist a b < r := by
  rw [setDist, csInf_lt_iff (bddBelow_setDistSet A B) (nonempty_setDistSet hA hB)]
  exact ⟨fun ⟨_, ⟨a, ha, b, hb, hd'⟩, hd⟩ ↦ ⟨a, ha, b, hb, hd' ▸ hd⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨dist a b, ⟨a, ha, b, hb, rfl⟩, h⟩⟩

/-- Antitonicity of `setDist` under set inclusion on nonempty subsets. -/
theorem setDist_le_setDist_of_subset {A A' B B' : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAA' : A ⊆ A') (hBB' : B ⊆ B') : setDist A' B' ≤ setDist A B :=
  (le_setDist_iff hA hB).mpr fun _ ha _ hb ↦ setDist_le_dist (hAA' ha) (hBB' hb)

/-- Distance from a singleton `{x}` to `B` coincides with `Metric.infDist x B`. -/
theorem setDist_singleton_left (x : X) (B : Set X) : setDist {x} B = infDist x B := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · have hemp : {d : ℝ | ∃ a ∈ ({x} : Set X), ∃ b ∈ (∅ : Set X), d = dist a b} = ∅ := by ext; simp
    rw [setDist, hemp, Real.sInf_empty, infDist_empty]
  · refine le_antisymm ?_ ?_
    · rw [le_infDist hB]
      intro b hb
      exact setDist_le_dist (mem_singleton x) hb
    · rw [le_setDist_iff (singleton_nonempty x) hB]
      rintro a rfl b hb
      exact infDist_le_dist_of_mem hb

/-- Taking the closure of the left subset does not change `setDist`. -/
theorem setDist_closure_left (A B : Set X) : setDist (closure A) B = setDist A B := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [closure_empty]
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [setDist]
  refine le_antisymm
    (setDist_le_setDist_of_subset hA hB subset_closure Subset.rfl) ?_
  rw [le_setDist_iff hA.closure hB]
  intro a ha b hb
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨a', ha', haa'⟩ := Metric.mem_closure_iff.mp ha ε hε
  linarith [setDist_le_dist ha' hb, dist_triangle a' a b, dist_comm a a']

/-- If two subsets intersect, their set distance is `0`. -/
theorem setDist_eq_zero_of_not_disjoint {A B : Set X} (h : ¬ Disjoint A B) :
    setDist A B = 0 := by
  obtain ⟨x, hxA, hxB⟩ := not_disjoint_iff.mp h
  exact le_antisymm (by simpa using setDist_le_dist hxA hxB) (setDist_nonneg A B)

/-- If sequences `x n ∈ A` and `y n ∈ B` satisfy `dist (x n) (y n) → r`, then `setDist A B ≤ r`. -/
theorem setDist_le_of_tendsto {A B : Set X} {x y : ℕ → X} (hx : ∀ n, x n ∈ A) (hy : ∀ n, y n ∈ B)
    {r : ℝ} (hlim : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 r)) :
    setDist A B ≤ r :=
  ge_of_tendsto' hlim fun n ↦ setDist_le_dist (hx n) (hy n)

end SetDistance

section CyclicMaps

variable {X : Type*}

/-- A map $T : X \to X$ is a *cyclic map* on the pair $(A, B)$ if $T(A) \subseteq B$ and
$T(B) \subseteq A$. -/
def IsCyclicPairMap (A B : Set X) (T : X → X) : Prop :=
  MapsTo T A B ∧ MapsTo T B A

/-- Unfolding identity for `IsCyclicPairMap`. -/
theorem isCyclicPairMap_def (A B : Set X) (T : X → X) :
    IsCyclicPairMap A B T = (MapsTo T A B ∧ MapsTo T B A) := rfl

/-- Characterization of `IsCyclicPairMap`. -/
@[simp, grind =]
theorem isCyclicPairMap_iff {A B : Set X} {T : X → X} :
    IsCyclicPairMap A B T ↔ MapsTo T A B ∧ MapsTo T B A := Iff.rfl

/-- Symmetry of `IsCyclicPairMap` in `A` and `B`. -/
theorem IsCyclicPairMap.symm {A B : Set X} {T : X → X} (h : IsCyclicPairMap A B T) :
    IsCyclicPairMap B A T :=
  ⟨h.2, h.1⟩

/-- Even iterates of a cyclic map starting in `A` remain in `A`. -/
theorem IsCyclicPairMap.iterate_even_mem {A B : Set X} {T : X → X} (h : IsCyclicPairMap A B T)
    {x₀ : X} (hx₀ : x₀ ∈ A) (n : ℕ) : T^[2 * n] x₀ ∈ A := by
  induction n with
  | zero => simpa using hx₀
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Function.iterate_succ_apply']
    exact h.2 (by rw [Function.iterate_succ_apply']; exact h.1 ih)

/-- Odd iterates of a cyclic map starting in `A` lie in `B`. -/
theorem IsCyclicPairMap.iterate_odd_mem {A B : Set X} {T : X → X} (h : IsCyclicPairMap A B T)
    {x₀ : X} (hx₀ : x₀ ∈ A) (n : ℕ) : T^[2 * n + 1] x₀ ∈ B := by
  rw [Function.iterate_succ_apply']
  exact h.1 (h.iterate_even_mem hx₀ n)

end CyclicMaps

section CyclicAndProximity

variable {X : Type*} [PseudoMetricSpace X]

/-- A point $x \in A$ is a *best proximity point* of $T$ in $A$ with respect to $(A, B)$ if
$\rho(x, Tx) = \mathrm{dist}(A, B)$. -/
def IsBestProximityPt (A B : Set X) (T : X → X) (x : X) : Prop :=
  x ∈ A ∧ dist x (T x) = setDist A B

/-- Unfolding identity for `IsBestProximityPt`. -/
theorem isBestProximityPt_def (A B : Set X) (T : X → X) (x : X) :
    IsBestProximityPt A B T x = (x ∈ A ∧ dist x (T x) = setDist A B) := rfl

/-- Characterization of `IsBestProximityPt`. -/
@[simp, grind =]
theorem isBestProximityPt_iff {A B : Set X} {T : X → X} {x : X} :
    IsBestProximityPt A B T x ↔ x ∈ A ∧ dist x (T x) = setDist A B := Iff.rfl

/-- A cyclic map $T$ on $(A, B)$ is a *cyclic contraction map* with constant $\alpha \in [0, 1)$
(covering both $\alpha \in (0, 1)$ in Definition 4 and $k \in [0, 1)$ in Theorem 31)
if $\rho(Tx, Ty) \le \alpha \rho(x, y) + (1 - \alpha) \mathrm{dist}(A, B)$ for all $x \in A$ and
$y \in B$. -/
def IsCyclicContraction (A B : Set X) (α : ℝ) (T : X → X) : Prop :=
  IsCyclicPairMap A B T ∧ 0 ≤ α ∧ α < 1 ∧
    ∀ x ∈ A, ∀ y ∈ B, dist (T x) (T y) ≤ α * dist x y + (1 - α) * setDist A B

/-- Unfolding identity for `IsCyclicContraction`. -/
theorem isCyclicContraction_def (A B : Set X) (α : ℝ) (T : X → X) :
    IsCyclicContraction A B α T = (IsCyclicPairMap A B T ∧ 0 ≤ α ∧ α < 1 ∧
      ∀ x ∈ A, ∀ y ∈ B, dist (T x) (T y) ≤ α * dist x y + (1 - α) * setDist A B) := rfl

/-- Characterization of `IsCyclicContraction`. -/
@[grind =]
theorem isCyclicContraction_iff {A B : Set X} {α : ℝ} {T : X → X} :
    IsCyclicContraction A B α T ↔ IsCyclicPairMap A B T ∧ 0 ≤ α ∧ α < 1 ∧
      ∀ x ∈ A, ∀ y ∈ B, dist (T x) (T y) ≤ α * dist x y + (1 - α) * setDist A B := Iff.rfl

/-- A cyclic map $T$ on $(A, B)$ satisfies the Suzuki–Kikkawa–Vetro generalized cyclic
contraction condition with constant $k \in [0, 1)$ if
$\rho(Tx, Ty) \le k \max\{\rho(x, y), \rho(x, Tx), \rho(y, Ty)\} + (1 - k) \mathrm{dist}(A, B)$
for all $x \in A$ and $y \in B$. -/
def IsSuzukiCyclicContraction (A B : Set X) (k : ℝ) (T : X → X) : Prop :=
  IsCyclicPairMap A B T ∧ 0 ≤ k ∧ k < 1 ∧
    ∀ x ∈ A, ∀ y ∈ B,
      dist (T x) (T y) ≤ k * max (dist x y) (max (dist x (T x)) (dist y (T y))) +
        (1 - k) * setDist A B

/-- Unfolding identity for `IsSuzukiCyclicContraction`. -/
theorem isSuzukiCyclicContraction_def (A B : Set X) (k : ℝ) (T : X → X) :
    IsSuzukiCyclicContraction A B k T = (IsCyclicPairMap A B T ∧ 0 ≤ k ∧ k < 1 ∧
      ∀ x ∈ A, ∀ y ∈ B,
        dist (T x) (T y) ≤ k * max (dist x y) (max (dist x (T x)) (dist y (T y))) +
          (1 - k) * setDist A B) := rfl

/-- Every `IsCyclicContraction` is an `IsSuzukiCyclicContraction`. -/
theorem IsCyclicContraction.isSuzukiCyclicContraction {A B : Set X} {α : ℝ} {T : X → X}
    (h : IsCyclicContraction A B α T) : IsSuzukiCyclicContraction A B α T := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun x hx y hy ↦ ?_⟩
  calc dist (T x) (T y)
      ≤ α * dist x y + (1 - α) * setDist A B := h.2.2.2 x hx y hy
    _ ≤ α * max (dist x y) (max (dist x (T x)) (dist y (T y))) + (1 - α) * setDist A B := by
        gcongr
        · exact h.2.1
        · exact le_max_left _ _

end CyclicAndProximity

section UCProperties

variable {X : Type*} [PseudoMetricSpace X]

/-- An ordered pair $(A, B)$ of nonempty subsets satisfies *property $UC$* if for all sequences
$\{x_n\}, \{z_n\} \subset A$ and $\{y_n\} \subset B$ with
$\lim_{n\to\infty} \rho(x_n, y_n) = \lim_{n\to\infty} \rho(z_n, y_n) = \mathrm{dist}(A, B)$,
we have $\lim_{n\to\infty} \rho(x_n, z_n) = 0$. -/
def HasUC (A B : Set X) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧
    ∀ (x z y : ℕ → X), (∀ n, x n ∈ A) → (∀ n, z n ∈ A) → (∀ n, y n ∈ B) →
      Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 (setDist A B)) →
      Tendsto (fun n ↦ dist (z n) (y n)) atTop (𝓝 (setDist A B)) →
      Tendsto (fun n ↦ dist (x n) (z n)) atTop (𝓝 0)

/-- Unfolding identity for `HasUC`. -/
theorem hasUC_def (A B : Set X) :
    HasUC A B = (A.Nonempty ∧ B.Nonempty ∧
      ∀ (x z y : ℕ → X), (∀ n, x n ∈ A) → (∀ n, z n ∈ A) → (∀ n, y n ∈ B) →
        Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 (setDist A B)) →
        Tendsto (fun n ↦ dist (z n) (y n)) atTop (𝓝 (setDist A B)) →
        Tendsto (fun n ↦ dist (x n) (z n)) atTop (𝓝 0)) := rfl

/-- The sequential $(m > n)$ convergence condition appearing in the definition of
property $UC^*$ (and property $RUC^*$, Definition 19a). -/
def HasUCStarCond (A B : Set X) : Prop :=
  ∀ (x z y : ℕ → X), (∀ n, x n ∈ A) → (∀ n, z n ∈ A) → (∀ n, y n ∈ B) →
    Tendsto (fun n ↦ dist (z n) (y n)) atTop (𝓝 (setDist A B)) →
    (∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ n → n < m →
      dist (x m) (y n) ≤ setDist A B + ε) →
    ∀ ε > 0, ∃ N₁ : ℕ, ∀ m n : ℕ, N₁ ≤ n → n < m → dist (x m) (z n) ≤ ε

/-- Unfolding identity for `HasUCStarCond`. -/
theorem hasUCStarCond_def (A B : Set X) :
    HasUCStarCond A B =
      (∀ (x z y : ℕ → X), (∀ n, x n ∈ A) → (∀ n, z n ∈ A) → (∀ n, y n ∈ B) →
        Tendsto (fun n ↦ dist (z n) (y n)) atTop (𝓝 (setDist A B)) →
        (∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ n → n < m →
          dist (x m) (y n) ≤ setDist A B + ε) →
        ∀ ε > 0, ∃ N₁ : ℕ, ∀ m n : ℕ, N₁ ≤ n → n < m → dist (x m) (z n) ≤ ε) := rfl

/-- An ordered pair $(A, B)$ of nonempty subsets satisfies *property $UC^*$* if $(A, B)$ satisfies
property $UC$ and `HasUCStarCond A B`. -/
def HasUCStar (A B : Set X) : Prop :=
  HasUC A B ∧ HasUCStarCond A B

/-- Unfolding identity for `HasUCStar`. -/
theorem hasUCStar_def (A B : Set X) : HasUCStar A B = (HasUC A B ∧ HasUCStarCond A B) := rfl

/-- An ordered pair $(A, B)$ of nonempty subsets satisfies *restricted property $UC^*$ ($RUC^*$)*
(Definition 19a in `arXiv:2303.05850v2`) if `HasUCStarCond A B` holds, without assuming
property $UC$. -/
def HasRUCStar (A B : Set X) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ HasUCStarCond A B

/-- Unfolding identity for `HasRUCStar`. -/
theorem hasRUCStar_def (A B : Set X) :
    HasRUCStar A B = (A.Nonempty ∧ B.Nonempty ∧ HasUCStarCond A B) := rfl

/-- Characterization of `HasRUCStar`. -/
@[simp, grind =]
theorem hasRUCStar_iff {A B : Set X} :
    HasRUCStar A B ↔ A.Nonempty ∧ B.Nonempty ∧ HasUCStarCond A B := Iff.rfl

/-- An ordered pair $(A, B)$ of nonempty subsets satisfies the *bounded property $UC$ ($BUC$)* if
for all bounded sequences $\{x_n\}, \{z_n\} \subset A$ and arbitrary sequence $\{y_n\} \subset B$
with $\lim_{n\to\infty} \rho(x_n, y_n) = \lim_{n\to\infty} \rho(z_n, y_n) = \mathrm{dist}(A, B)$,
we have $\lim_{n\to\infty} \rho(x_n, z_n) = 0$. -/
def HasBUC (A B : Set X) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧
    ∀ (x z y : ℕ → X), (∀ n, x n ∈ A) → (∀ n, z n ∈ A) → (∀ n, y n ∈ B) →
      Bornology.IsBounded (range x) → Bornology.IsBounded (range z) →
      Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 (setDist A B)) →
      Tendsto (fun n ↦ dist (z n) (y n)) atTop (𝓝 (setDist A B)) →
      Tendsto (fun n ↦ dist (x n) (z n)) atTop (𝓝 0)

/-- Unfolding identity for `HasBUC`. -/
theorem hasBUC_def (A B : Set X) :
    HasBUC A B = (A.Nonempty ∧ B.Nonempty ∧
      ∀ (x z y : ℕ → X), (∀ n, x n ∈ A) → (∀ n, z n ∈ A) → (∀ n, y n ∈ B) →
        Bornology.IsBounded (range x) → Bornology.IsBounded (range z) →
        Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 (setDist A B)) →
        Tendsto (fun n ↦ dist (z n) (y n)) atTop (𝓝 (setDist A B)) →
        Tendsto (fun n ↦ dist (x n) (z n)) atTop (𝓝 0)) := rfl

/-- Property $UC$ implies property $BUC$. -/
theorem HasUC.hasBUC {A B : Set X} (h : HasUC A B) : HasBUC A B :=
  ⟨h.1, h.2.1, fun x z y hx hz hy _ _ hxy hzy ↦ h.2.2 x z y hx hz hy hxy hzy⟩

/-- Property $UC^*$ implies property $UC$. -/
theorem HasUCStar.hasUC {A B : Set X} (h : HasUCStar A B) : HasUC A B := h.1

/-- Property $UC^*$ implies `HasUCStarCond`. -/
theorem HasUCStar.hasUCStarCond {A B : Set X} (h : HasUCStar A B) : HasUCStarCond A B := h.2

/-- Property $UC^*$ implies property $RUC^*$. -/
theorem HasUCStar.hasRUCStar {A B : Set X} (h : HasUCStar A B) : HasRUCStar A B :=
  ⟨h.1.1, h.1.2.1, h.2⟩

/-- **Proposition 12** (Suzuki–Kikkawa–Vetro): every ordered pair $(A, B)$ of nonempty subsets
with $\mathrm{dist}(A, B) = 0$ satisfies property $UC$. -/
theorem hasUC_of_setDist_eq_zero {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hd : setDist A B = 0) : HasUC A B := by
  refine ⟨hA, hB, fun x z y _ _ _ hxy hzy ↦ ?_⟩
  rw [hd] at hxy hzy
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hxy.add hzy)
  exact (dist_triangle (x n) (y n) (z n)).trans_eq (by rw [dist_comm (y n)])

/-- **Proposition 13** (Suzuki–Kikkawa–Vetro): if $A \subseteq A'$, $B \subseteq B'$ are nonempty
with $\mathrm{dist}(A, B) = \mathrm{dist}(A', B')$ and $(A', B')$ satisfies $UC$, then $(A, B)$
satisfies $UC$. -/
theorem HasUC.mono {A A' B B' : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAA' : A ⊆ A') (hBB' : B ⊆ B') (hd : setDist A B = setDist A' B')
    (hUC : HasUC A' B') : HasUC A B := by
  refine ⟨hA, hB, fun x z y hx hz hy hxy hzy ↦ ?_⟩
  rw [hd] at hxy hzy
  exact hUC.2.2 x z y (fun n ↦ hAA' (hx n)) (fun n ↦ hAA' (hz n)) (fun n ↦ hBB' (hy n)) hxy hzy

/-- Subset monotonicity for `HasBUC` when `setDist A B = setDist A' B'`. -/
theorem HasBUC.mono {A A' B B' : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAA' : A ⊆ A') (hBB' : B ⊆ B') (hd : setDist A B = setDist A' B')
    (hBUC : HasBUC A' B') : HasBUC A B := by
  refine ⟨hA, hB, fun x z y hx hz hy hbx hbz hxy hzy ↦ ?_⟩
  rw [hd] at hxy hzy
  exact hBUC.2.2 x z y (fun n ↦ hAA' (hx n)) (fun n ↦ hAA' (hz n)) (fun n ↦ hBB' (hy n))
    hbx hbz hxy hzy

end UCProperties

section CoupledCyclicMaps

variable {X : Type*}

/-- An ordered pair of maps $(F, G)$ is a *coupled cyclic pair* on $(A, B)$ if
$F(A \times A) \subseteq B$ and $G(B \times B) \subseteq A$. -/
def IsCoupledCyclicPair (A B : Set X) (F G : X × X → X) : Prop :=
  MapsTo F (A ×ˢ A) B ∧ MapsTo G (B ×ˢ B) A

/-- Unfolding identity for `IsCoupledCyclicPair`. -/
theorem isCoupledCyclicPair_def (A B : Set X) (F G : X × X → X) :
    IsCoupledCyclicPair A B F G = (MapsTo F (A ×ˢ A) B ∧ MapsTo G (B ×ˢ B) A) := rfl

end CoupledCyclicMaps

section CoupledProximity

variable {X : Type*} [PseudoMetricSpace X]

/-- A pair $(x, y) \in A \times A$ is a *coupled best proximity point* of $F : X \times X \to X$
with respect to $(A, B)$ if $\rho(x, F(x, y)) = \rho(y, F(y, x)) = \mathrm{dist}(A, B)$. -/
def IsCoupledBestProximityPt (A B : Set X) (F : X × X → X) (p : X × X) : Prop :=
  p.1 ∈ A ∧ p.2 ∈ A ∧ dist p.1 (F (p.1, p.2)) = setDist A B ∧
    dist p.2 (F (p.2, p.1)) = setDist A B

/-- Unfolding identity for `IsCoupledBestProximityPt`. -/
theorem isCoupledBestProximityPt_def (A B : Set X) (F : X × X → X) (p : X × X) :
    IsCoupledBestProximityPt A B F p =
      (p.1 ∈ A ∧ p.2 ∈ A ∧ dist p.1 (F (p.1, p.2)) = setDist A B ∧
        dist p.2 (F (p.2, p.1)) = setDist A B) := rfl

/-- An ordered pair of maps $(F, G)$ is a *coupled cyclic contraction* on $(A, B)$ with constants
$\alpha, \beta \ge 0$, $\alpha + \beta < 1$, if $(F, G)$ is a coupled cyclic pair and
$\rho(F(x, y), G(u, v)) \le \alpha \rho(x, u) + \beta \rho(y, v) +
(1 - (\alpha + \beta))\mathrm{dist}(A, B)$ for all $(x, y) \in A \times A$ and
$(u, v) \in B \times B$. -/
def IsCoupledCyclicContraction (A B : Set X) (α β : ℝ) (F G : X × X → X) : Prop :=
  IsCoupledCyclicPair A B F G ∧ 0 ≤ α ∧ 0 ≤ β ∧ α + β < 1 ∧
    ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ B, ∀ v ∈ B,
      dist (F (x, y)) (G (u, v)) ≤
        α * dist x u + β * dist y v + (1 - (α + β)) * setDist A B

/-- Unfolding identity for `IsCoupledCyclicContraction`. -/
theorem isCoupledCyclicContraction_def (A B : Set X) (α β : ℝ) (F G : X × X → X) :
    IsCoupledCyclicContraction A B α β F G =
      (IsCoupledCyclicPair A B F G ∧ 0 ≤ α ∧ 0 ≤ β ∧ α + β < 1 ∧
        ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ B, ∀ v ∈ B,
          dist (F (x, y)) (G (u, v)) ≤
            α * dist x u + β * dist y v + (1 - (α + β)) * setDist A B) := rfl

end CoupledProximity

section PositiveProperty

variable {E : Type*} [PseudoMetricSpace E]

/-- A gauge function $\phi : E \to \mathbb{R} \to \mathbb{R}$ has the *positive property about $A$*
if $\phi(x, \varepsilon) > 0$ for all $x \in A$ and $\varepsilon > 0$
($\phi : A \times \mathbb{R}^+ \to \mathbb{R}^+$), and for every bounded subset $A' \subseteq A$
and every $\varepsilon_0 > 0$, $\phi(x, \varepsilon)$ is uniformly bounded below by a positive
constant $\delta > 0$ for all $x \in A'$ and $\varepsilon \ge \varepsilon_0$. -/
def HasPositivePropertyAbout (A : Set E) (φ : E → ℝ → ℝ) : Prop :=
  (∀ x ∈ A, ∀ ε > 0, 0 < φ x ε) ∧
    ∀ A' ⊆ A, Bornology.IsBounded A' → ∀ ε₀ > 0, ∃ δ > 0, ∀ x ∈ A', ∀ ε ≥ ε₀, δ ≤ φ x ε

/-- Unfolding identity for `HasPositivePropertyAbout`. -/
theorem hasPositivePropertyAbout_def (A : Set E) (φ : E → ℝ → ℝ) :
    HasPositivePropertyAbout A φ =
      ((∀ x ∈ A, ∀ ε > 0, 0 < φ x ε) ∧
        ∀ A' ⊆ A, Bornology.IsBounded A' → ∀ ε₀ > 0, ∃ δ > 0,
          ∀ x ∈ A', ∀ ε ≥ ε₀, δ ≤ φ x ε) := rfl

end PositiveProperty

section UniformlyConvexSetsAndDirections

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset $A$ of a real normed space is a *uniformly convex set about $\phi$* if $\phi$ has the
positive property about $A$ and for every $\varepsilon > 0$ and $x, y \in A$ with
$\|x - y\| \ge \varepsilon$, $\phi(\frac{x+y}{2}, \varepsilon) > 0$ and
$B(\frac{x+y}{2}, \phi(\frac{x+y}{2}, \varepsilon)) \subseteq A$. -/
def IsUniformlyConvexSetAbout (A : Set E) (φ : E → ℝ → ℝ) : Prop :=
  HasPositivePropertyAbout A φ ∧
    ∀ ε > 0, ∀ x ∈ A, ∀ y ∈ A, ε ≤ ‖x - y‖ →
      0 < φ ((2 : ℝ)⁻¹ • (x + y)) ε ∧
        ball ((2 : ℝ)⁻¹ • (x + y)) (φ ((2 : ℝ)⁻¹ • (x + y)) ε) ⊆ A

/-- Unfolding identity for `IsUniformlyConvexSetAbout`. -/
theorem isUniformlyConvexSetAbout_def (A : Set E) (φ : E → ℝ → ℝ) :
    IsUniformlyConvexSetAbout A φ = (HasPositivePropertyAbout A φ ∧
      ∀ ε > 0, ∀ x ∈ A, ∀ y ∈ A, ε ≤ ‖x - y‖ →
        0 < φ ((2 : ℝ)⁻¹ • (x + y)) ε ∧
          ball ((2 : ℝ)⁻¹ • (x + y)) (φ ((2 : ℝ)⁻¹ • (x + y)) ε) ⊆ A) := rfl

end UniformlyConvexSetsAndDirections

section DirectionalConvexity

/-- The modulus of convexity $\delta_{\|\cdot\|}(z, \varepsilon)$ of a real seminormed space $E$
in the direction $z \in E$ at separation $\varepsilon \in \mathbb{R}$, capped at $1$ when no
admissible pair exists. -/
noncomputable def directionalModulusOfConvexity (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (z : E) (ε : ℝ) : ℝ :=
  sInf (insert 1 {d : ℝ | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ε ≤ ‖x - y‖ ∧
    (∃ lam : ℝ, x - y = lam • z) ∧ d = 1 - ‖(2 : ℝ)⁻¹ • (x + y)‖})

/-- Unfolding identity for `directionalModulusOfConvexity`. -/
theorem directionalModulusOfConvexity_def (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (z : E) (ε : ℝ) :
    directionalModulusOfConvexity E z ε =
      sInf (insert 1 {d : ℝ | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ε ≤ ‖x - y‖ ∧
        (∃ lam : ℝ, x - y = lam • z) ∧ d = 1 - ‖(2 : ℝ)⁻¹ • (x + y)‖}) := rfl

private lemma directionalModulus_bddBelow {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (z : E) (ε : ℝ) :
    BddBelow (insert 1 {d : ℝ | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ε ≤ ‖x - y‖ ∧
      (∃ lam : ℝ, x - y = lam • z) ∧ d = 1 - ‖(2 : ℝ)⁻¹ • (x + y)‖}) := by
  refine ⟨0, ?_⟩
  rintro d (rfl | ⟨x, y, hx, hy, -, -, rfl⟩)
  · norm_num
  · rw [norm_smul_of_nonneg (by positivity)]
    linarith [norm_add_le x y]

/-- Lower-bound characterization for `directionalModulusOfConvexity E z ε`. -/
theorem le_directionalModulusOfConvexity_iff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {z : E} {ε a : ℝ} :
    a ≤ directionalModulusOfConvexity E z ε ↔ a ≤ 1 ∧
      ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ε ≤ ‖x - y‖ → (∃ lam : ℝ, x - y = lam • z) →
        a ≤ 1 - ‖(2 : ℝ)⁻¹ • (x + y)‖ := by
  rw [directionalModulusOfConvexity,
    le_csInf_iff (directionalModulus_bddBelow z ε) (insert_nonempty _ _)]
  constructor
  · intro h
    exact ⟨h _ (mem_insert _ _), fun x y hx hy hxy hdir ↦
      h _ (mem_insert_of_mem _ ⟨x, y, hx, hy, hxy, hdir, rfl⟩)⟩
  · rintro ⟨ha, h⟩ d (rfl | ⟨x, y, hx, hy, hxy, hdir, rfl⟩)
    · exact ha
    · exact h x y hx hy hxy hdir

/-- For any nonzero direction $z \neq 0$ in a normed space and $\varepsilon \le 2$, taking
$x = \|z\|^{-1} z$ and $y = -x$ witnesses $1$ in the defining infimum set, so
`directionalModulusOfConvexity E z ε` equals the bare infimum of Definition 17 without the
`insert 1` guard. -/
theorem directionalModulusOfConvexity_eq_sInf_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {z : E} (hz : z ≠ 0) {ε : ℝ} (hε : ε ≤ 2) :
    directionalModulusOfConvexity E z ε =
      sInf {d : ℝ | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ε ≤ ‖x - y‖ ∧
        (∃ lam : ℝ, x - y = lam • z) ∧ d = 1 - ‖(2 : ℝ)⁻¹ • (x + y)‖} := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let x : E := ‖z‖⁻¹ • z
  have hx : ‖x‖ = 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
  have h1_mem : (1 : ℝ) ∈ {d : ℝ | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ε ≤ ‖x - y‖ ∧
      (∃ lam : ℝ, x - y = lam • z) ∧ d = 1 - ‖(2 : ℝ)⁻¹ • (x + y)‖} := by
    refine ⟨x, -x, hx, by simpa using hx, ?_, ⟨2 * ‖z‖⁻¹, ?_⟩, ?_⟩
    · rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul_of_nonneg two_pos.le, hx, mul_one]
      exact hε
    · rw [sub_neg_eq_add, ← two_smul ℝ x, show x = ‖z‖⁻¹ • z from rfl, smul_smul]
    · simp
  rw [directionalModulusOfConvexity, insert_eq_of_mem h1_mem]

/-- A real seminormed space $E$ is *uniformly convex in the direction $z$* if
$\delta_{\|\cdot\|}(z, \varepsilon) > 0$ for every $\varepsilon \in (0, 2]$. -/
def IsUniformlyConvexInDirection (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (z : E) : Prop :=
  ∀ ε ∈ Ioc (0 : ℝ) 2, 0 < directionalModulusOfConvexity E z ε

/-- Unfolding identity for `IsUniformlyConvexInDirection`. -/
theorem isUniformlyConvexInDirection_def (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (z : E) :
    IsUniformlyConvexInDirection E z =
      (∀ ε ∈ Ioc (0 : ℝ) 2, 0 < directionalModulusOfConvexity E z ε) := rfl

/-- A real seminormed space $E$ is *uniformly convex in every direction ($UCED$)* if it is
uniformly convex in every nonzero direction $z \in E \setminus \{0\}$ (`\label{Definition:17}` in
`arXiv:2303.05850v2`). -/
def IsUCED (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ z : E, z ≠ 0 → IsUniformlyConvexInDirection E z

/-- Unfolding identity for `IsUCED`. -/
theorem isUCED_def (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsUCED E = (∀ z : E, z ≠ 0 → IsUniformlyConvexInDirection E z) := rfl

/-- In any real seminormed space, `IsUCED E` is equivalent to directional uniform convexity in
every vector $z \in E$ (including $z = 0$, where no positive separation chord
$x - y = \lambda \cdot 0$ exists). -/
theorem isUCED_iff_forall {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsUCED E ↔ ∀ z : E, IsUniformlyConvexInDirection E z := by
  refine ⟨fun h z ↦ ?_, fun h z _ ↦ h z⟩
  by_cases hz : z = 0
  · subst hz
    intro ε hε
    have h1 : (1 : ℝ) ≤ directionalModulusOfConvexity E (0 : E) ε := by
      rw [le_directionalModulusOfConvexity_iff]
      refine ⟨le_rfl, fun x y _ _ hxy ⟨lam, hlam⟩ ↦ ?_⟩
      exfalso
      rw [smul_zero] at hlam
      rw [hlam, norm_zero] at hxy
      linarith [hε.1]
    exact zero_lt_one.trans_le h1
  · exact h z hz

/-- Compatibility with Definition 1 and `TauCeti.modulusOfConvexity`: a real normed space is a
`UniformConvexSpace` if and only if `TauCeti.modulusOfConvexity E ε > 0` for all
$\varepsilon \in (0, 2]$. -/
theorem uniformConvexSpace_iff_modulusOfConvexity_pos_Ioc {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] :
    UniformConvexSpace E ↔ ∀ ε ∈ Ioc (0 : ℝ) 2, 0 < TauCeti.modulusOfConvexity E ε := by
  rw [TauCeti.uniformConvexSpace_iff_modulusOfConvexity_pos]
  refine ⟨fun h ε hε ↦ h ε hε.1, fun h ε hε ↦ ?_⟩
  by_cases hε2 : ε ≤ 2
  · exact h ε ⟨hε, hε2⟩
  · rw [TauCeti.modulusOfConvexity_eq_one_of_two_lt E (not_le.mp hε2)]
    exact zero_lt_one

/-- Compatibility with Definition 8 (`\label{Definition:8}`,
`Annual_FMI_Zhelinski-Zlatanov-revised.tex:136-138`): a real normed space is a `StrictConvexSpace`
if and only if $\|x + y\| < 2$ for all distinct unit vectors $x, y \in S_X$. -/
theorem strictConvexSpace_iff_norm_add_lt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    StrictConvexSpace ℝ E ↔
      ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y → ‖x + y‖ < 2 := by
  refine ⟨fun _ x y hx hy hne ↦ ?_, fun h ↦
    StrictConvexSpace.of_norm_add_ne_two fun x y hx hy hne ↦ (h x y hx hy hne).ne⟩
  have hle : ‖x + y‖ ≤ 2 := by linarith [norm_add_le x y]
  refine hle.lt_of_ne fun heq ↦ hne (eq_of_norm_eq_of_norm_add_eq (hx.trans hy.symm) ?_)
  linarith

/-- Every uniformly convex real normed space is uniformly convex in every direction (`IsUCED`),
linking Definition 1 and Definition 17. -/
theorem UniformConvexSpace.isUCED {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] : IsUCED E := by
  intro z _ ε hε
  refine (TauCeti.modulusOfConvexity_pos E hε.1).trans_le ?_
  rw [le_directionalModulusOfConvexity_iff]
  refine ⟨TauCeti.modulusOfConvexity_le_one E ε, fun x y hx hy hxy _ ↦ ?_⟩
  have h := TauCeti.modulusOfConvexity_le E hx.le hy.le hxy
  rw [norm_smul_of_nonneg (by positivity)]
  linarith

end DirectionalConvexity

end Papers.arxiv_2303_05850
