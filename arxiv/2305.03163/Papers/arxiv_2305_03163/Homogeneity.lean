module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bargetz, Adam Bartoš, Wiesław
   Kubiś, Franz Luggin, "Homogeneous isosceles-free spaces", arXiv:2305.03163,
   https://arxiv.org/abs/2305.03163, DOI: https://doi.org/10.1007/s13398-024-01587-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Algebra.Group.Fin.Basic

/-!
# Homogeneity of Metric Spaces

This module formalizes the first half of Section 2 of Christian Bargetz, Adam Bartoš, Wiesław
Kubiś, and Franz Luggin, *Homogeneous isosceles-free spaces* (`arXiv:2305.03163`,
`main.tex`, lines 203–286) in Lean under standard Lean axioms.

## Main declarations

- `distSet`, `mem_distSet`, `dist_mem_distSet`, `zero_mem_distSet`, `nonneg_of_mem_distSet`,
  `distSet_isometryEquiv`: pairwise distance sets.
- `IsHomogeneousOfDegree`, `IsUltrahomogeneous`, `IsUniquelyHomogeneousOfDegree`,
  `IsUniquelyUltrahomogeneous`, `IsAbsolutelyHomogeneous`: metric homogeneity hierarchy and
  characterizations (`isHomogeneousOfDegree_one_iff`, `isUltrahomogeneous_iff`,
  `isUniquelyHomogeneousOfDegree_one_iff`, `isUniquelyHomogeneousOfDegree_iff`,
  `isUniquelyUltrahomogeneous_iff`).
- `IsQuasiInvariant`, `isQuasiInvariant_of_disjoint_dist`, `TwoSquareSpace`,
  `isQuasiInvariant_twoSquareSpace_zero`, `isQuasiInvariant_twoSquareSpace_one`,
  `IsQuasiInvariant.restrictIsometryEquiv`, `IsQuasiInvariant.isHomogeneousOfDegree`,
  `IsQuasiInvariant.isUltrahomogeneous`, `IsQuasiInvariant.isUniquelyHomogeneousOfDegree`,
  `IsQuasiInvariant.isUniquelyUltrahomogeneous`,
  `exists_isQuasiInvariant_not_isUniquelyHomogeneousOfDegree_one`: quasi-invariant subspaces.

## Source correspondence

- Distance set (`main.tex` line 206): `distSet`.
- Homogeneity notions (`main.tex` lines 215–223, 386): `IsHomogeneousOfDegree`,
  `IsUltrahomogeneous`, `IsUniquelyHomogeneousOfDegree`, `IsUniquelyUltrahomogeneous`,
  `IsAbsolutelyHomogeneous`, `isUniquelyHomogeneousOfDegree_iff`.
- Quasi-invariant subspaces and `\label{fig:quasi-invariant}` (`main.tex` lines 225–274):
  `IsQuasiInvariant`, `TwoSquareSpace`, `isQuasiInvariant_twoSquareSpace_zero`,
  `isQuasiInvariant_twoSquareSpace_one`, `isQuasiInvariant_of_disjoint_dist`.
- `\label{thm:ultrahom_subspace}` (`main.tex` lines 276–286):
  `IsQuasiInvariant.restrictIsometryEquiv`, `IsQuasiInvariant.exists_restrictIsometryEquiv`,
  `IsQuasiInvariant.isHomogeneousOfDegree`, `IsQuasiInvariant.isUltrahomogeneous`,
  `IsQuasiInvariant.existsUnique_aut_extending`, `IsQuasiInvariant.isUniquelyHomogeneousOfDegree`,
  `IsQuasiInvariant.isUniquelyUltrahomogeneous`,
  `exists_isQuasiInvariant_not_isUniquelyHomogeneousOfDegree_one`.

## Formalization Notes

- Statement discrepancy in `\label{thm:ultrahom_subspace}` (`arXiv:2305.03163`, `main.tex`
  lines 276–285): line 284 asserts that if $F \in \mathrm{Aut}(X)$ is the unique automorphism
  extending $f$, then $F|_Y$ is the unique automorphism of $Y$ extending $f$. For $n = 1$, an
  automorphism of $Y$ need not lift to $\mathrm{Aut}(X)$ (as illustrated by $D_3$ in `\label{Dn}`,
  `main.tex` lines 1230–1253). We prove this six-point counterexample in
  `exists_isQuasiInvariant_not_isUniquelyHomogeneousOfDegree_one`, establish uniqueness of the
  ambient extension for all $n$ (`IsQuasiInvariant.existsUnique_aut_extending`), and prove the
  subspace conclusion unconditionally for all $n \ge 2$
  (`IsQuasiInvariant.isUniquelyHomogeneousOfDegree`) and for unique ultrahomogeneity
  (`IsQuasiInvariant.isUniquelyUltrahomogeneous`).
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Distance set -/

/-- The set $\mathrm{Dist}(X) = \{d(x, y) : x, y \in X\}$ of pairwise distances in $X$. -/
def distSet (X : Type*) [PseudoMetricSpace X] : Set ℝ := Set.range fun p : X × X ↦ dist p.1 p.2

/-- Definitional expansion of `distSet`. -/
theorem distSet_def (X : Type*) [PseudoMetricSpace X] :
    distSet X = Set.range fun p : X × X ↦ dist p.1 p.2 := rfl

section DistSet
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

@[simp, grind =]
theorem mem_distSet {r : ℝ} : r ∈ distSet X ↔ ∃ x y : X, dist x y = r := by
  simp [distSet, Prod.exists]

/-- Every pairwise distance `dist x y` belongs to `distSet X`. -/
theorem dist_mem_distSet (x y : X) : dist x y ∈ distSet X := mem_distSet.mpr ⟨x, y, rfl⟩

/-- Zero belongs to `distSet X` whenever `X` is nonempty. -/
theorem zero_mem_distSet [Nonempty X] : (0 : ℝ) ∈ distSet X :=
  let ⟨x⟩ := ‹Nonempty X›; mem_distSet.mpr ⟨x, x, dist_self x⟩

/-- Every element of `distSet X` is nonnegative. -/
theorem nonneg_of_mem_distSet {r : ℝ} (hr : r ∈ distSet X) : 0 ≤ r := by
  rcases mem_distSet.mp hr with ⟨x, y, rfl⟩; exact dist_nonneg

/-- Isometric pseudometric spaces have identical distance sets. -/
theorem distSet_isometryEquiv (e : X ≃ᵢ Y) : distSet X = distSet Y := by
  ext r; simp only [mem_distSet]
  exact ⟨fun ⟨x, y, h⟩ ↦ ⟨e x, e y, (e.dist_eq x y).trans h⟩,
    fun ⟨x, y, h⟩ ↦ ⟨e.symm x, e.symm y, (e.symm.dist_eq x y).trans h⟩⟩

end DistSet

/-! ### Metric homogeneity notions -/

/-- A pseudometric space $X$ is $n$-homogeneous if every isometric bijection between finite subsets
$A, B \subseteq X$ with $|A| \le n$ extends to an isometric automorphism of $X$. -/
def IsHomogeneousOfDegree (X : Type*) [PseudoMetricSpace X] (n : ℕ) : Prop :=
  ∀ (A B : Set X) (f : A ≃ᵢ B), A.Finite → A.ncard ≤ n → ∃ F : X ≃ᵢ X, ∀ a : A, F a = f a

/-- A pseudometric space $X$ is ultrahomogeneous if it is $n$-homogeneous for every $n > 0$. -/
def IsUltrahomogeneous (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ n : ℕ, 0 < n → IsHomogeneousOfDegree X n

/-- A pseudometric space $X$ is uniquely $n$-homogeneous if every isometric bijection between
nonempty finite subsets $A, B \subseteq X$ with $|A| \le n$ extends to a unique automorphism. -/
def IsUniquelyHomogeneousOfDegree (X : Type*) [PseudoMetricSpace X] (n : ℕ) : Prop :=
  ∀ (A B : Set X) (f : A ≃ᵢ B),
    A.Nonempty → A.Finite → A.ncard ≤ n → ∃! F : X ≃ᵢ X, ∀ a : A, F a = f a

/-- A pseudometric space $X$ is uniquely ultrahomogeneous if it is uniquely $n$-homogeneous for
every $n > 0$. -/
def IsUniquelyUltrahomogeneous (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ n : ℕ, 0 < n → IsUniquelyHomogeneousOfDegree X n

/-- A pseudometric space $X$ is absolutely homogeneous if every isometric bijection between subsets
$A, B \subseteq X$ extends to an isometric automorphism of $X$. -/
def IsAbsolutelyHomogeneous (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (A B : Set X) (f : A ≃ᵢ B), ∃ F : X ≃ᵢ X, ∀ a : A, F a = f a

/-- Definitional expansion of `IsHomogeneousOfDegree`. -/
theorem isHomogeneousOfDegree_def (X : Type*) [PseudoMetricSpace X] (n : ℕ) :
    IsHomogeneousOfDegree X n =
      ∀ (A B : Set X) (f : A ≃ᵢ B), A.Finite → A.ncard ≤ n → ∃ F : X ≃ᵢ X, ∀ a : A, F a = f a :=
  rfl

/-- Definitional expansion of `IsUltrahomogeneous`. -/
theorem isUltrahomogeneous_def (X : Type*) [PseudoMetricSpace X] :
    IsUltrahomogeneous X = ∀ n : ℕ, 0 < n → IsHomogeneousOfDegree X n := rfl

/-- Definitional expansion of `IsUniquelyHomogeneousOfDegree`. -/
theorem isUniquelyHomogeneousOfDegree_def (X : Type*) [PseudoMetricSpace X] (n : ℕ) :
    IsUniquelyHomogeneousOfDegree X n =
      ∀ (A B : Set X) (f : A ≃ᵢ B),
        A.Nonempty → A.Finite → A.ncard ≤ n → ∃! F : X ≃ᵢ X, ∀ a : A, F a = f a := rfl

/-- Definitional expansion of `IsUniquelyUltrahomogeneous`. -/
theorem isUniquelyUltrahomogeneous_def (X : Type*) [PseudoMetricSpace X] :
    IsUniquelyUltrahomogeneous X = ∀ n : ℕ, 0 < n → IsUniquelyHomogeneousOfDegree X n := rfl

/-- Definitional expansion of `IsAbsolutelyHomogeneous`. -/
theorem isAbsolutelyHomogeneous_def (X : Type*) [PseudoMetricSpace X] :
    IsAbsolutelyHomogeneous X = ∀ (A B : Set X) (f : A ≃ᵢ B), ∃ F : X ≃ᵢ X, ∀ a : A, F a = f a :=
  rfl

/-- Every pseudometric space is $0$-homogeneous. -/
theorem isHomogeneousOfDegree_zero (X : Type*) [PseudoMetricSpace X] :
    IsHomogeneousOfDegree X 0 := fun A _ _ hfin hcard ↦ by
  have hA : A = ∅ := (Set.ncard_eq_zero hfin).mp (Nat.eq_zero_of_le_zero hcard)
  subst hA; exact ⟨IsometryEquiv.refl X, fun ⟨_, ha⟩ ↦ ha.elim⟩

section Homogeneity
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Monotonicity of `IsHomogeneousOfDegree` in the degree $n$. -/
theorem IsHomogeneousOfDegree.mono {m n : ℕ} (h : IsHomogeneousOfDegree X n) (hmn : m ≤ n) :
    IsHomogeneousOfDegree X m := fun A B f hfin hcard ↦ h A B f hfin (hcard.trans hmn)

/-- Monotonicity of `IsUniquelyHomogeneousOfDegree` in the degree $n$. -/
theorem IsUniquelyHomogeneousOfDegree.mono {m n : ℕ} (h : IsUniquelyHomogeneousOfDegree X n)
    (hmn : m ≤ n) : IsUniquelyHomogeneousOfDegree X m :=
  fun A B f hne hfin hcard ↦ h A B f hne hfin (hcard.trans hmn)

/-- Unique $n$-homogeneity implies $n$-homogeneity. -/
theorem IsUniquelyHomogeneousOfDegree.isHomogeneousOfDegree {n : ℕ}
    (h : IsUniquelyHomogeneousOfDegree X n) : IsHomogeneousOfDegree X n := fun A B f hfin hcard ↦ by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨IsometryEquiv.refl X, fun ⟨_, ha⟩ ↦ ha.elim⟩
  · exact (h A B f hne hfin hcard).exists

/-- An ultrahomogeneous space is $n$-homogeneous for every natural number $n$. -/
theorem IsUltrahomogeneous.isHomogeneousOfDegree (h : IsUltrahomogeneous X) (n : ℕ) :
    IsHomogeneousOfDegree X n :=
  (Nat.eq_zero_or_pos n).elim (fun hn ↦ hn ▸ isHomogeneousOfDegree_zero X) (h n)

/-- An absolutely homogeneous space is $n$-homogeneous for every natural number $n$. -/
theorem IsAbsolutelyHomogeneous.isHomogeneousOfDegree (h : IsAbsolutelyHomogeneous X) (n : ℕ) :
    IsHomogeneousOfDegree X n := fun A B f _ _ ↦ h A B f

/-- An absolutely homogeneous space is ultrahomogeneous. -/
theorem IsAbsolutelyHomogeneous.isUltrahomogeneous (h : IsAbsolutelyHomogeneous X) :
    IsUltrahomogeneous X := fun n _ ↦ h.isHomogeneousOfDegree n

/-- A uniquely ultrahomogeneous space is ultrahomogeneous. -/
theorem IsUniquelyUltrahomogeneous.isUltrahomogeneous (h : IsUniquelyUltrahomogeneous X) :
    IsUltrahomogeneous X := fun n hn ↦ (h n hn).isHomogeneousOfDegree

private def singletonIsometryEquiv (x y : X) : ({x} : Set X) ≃ᵢ ({y} : Set X) where
  toFun _ := ⟨y, Set.mem_singleton y⟩
  invFun _ := ⟨x, Set.mem_singleton x⟩
  left_inv a := Subtype.ext (Set.mem_singleton_iff.mp a.2).symm
  right_inv b := Subtype.ext (Set.mem_singleton_iff.mp b.2).symm
  isometry_toFun a₁ a₂ := by
    simp [Subtype.ext ((Set.mem_singleton_iff.mp a₁.2).trans (Set.mem_singleton_iff.mp a₂.2).symm)]

/-- A pseudometric space is $1$-homogeneous iff its automorphism group acts transitively. -/
theorem isHomogeneousOfDegree_one_iff :
    IsHomogeneousOfDegree X 1 ↔ ∀ x y : X, ∃ F : X ≃ᵢ X, F x = y := by
  refine ⟨fun h x y ↦ ?_, fun h A B f hfin hcard ↦ ?_⟩
  · obtain ⟨F, hF⟩ := h {x} {y} (singletonIsometryEquiv x y) (Set.finite_singleton x) (by simp)
    exact ⟨F, hF ⟨x, Set.mem_singleton x⟩⟩
  · rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨IsometryEquiv.refl X, fun ⟨_, ha⟩ ↦ ha.elim⟩
    · obtain ⟨F, hF⟩ := h x (f ⟨x, hx⟩)
      exact ⟨F, fun a ↦ by
        rw [show a = ⟨x, hx⟩ from Subtype.ext ((Set.ncard_le_one_iff hfin).mp hcard a.2 hx), hF]⟩

/-- A pseudometric space is ultrahomogeneous iff every finite partial isometry extends. -/
theorem isUltrahomogeneous_iff :
    IsUltrahomogeneous X ↔
      ∀ (A B : Set X) (f : A ≃ᵢ B), A.Finite → ∃ F : X ≃ᵢ X, ∀ a : A, F a = f a :=
  ⟨fun h A B f hfin ↦ h (A.ncard + 1) (Nat.succ_pos _) A B f hfin (Nat.le_succ _),
    fun h _ _ A B f hfin _ ↦ h A B f hfin⟩

/-- A pseudometric space is uniquely $1$-homogeneous iff point-to-point automorphisms are unique. -/
theorem isUniquelyHomogeneousOfDegree_one_iff :
    IsUniquelyHomogeneousOfDegree X 1 ↔ ∀ x y : X, ∃! F : X ≃ᵢ X, F x = y := by
  refine ⟨fun h x y ↦ ?_, fun h A B f ⟨x, hx⟩ hfin hcard ↦ ?_⟩
  · obtain ⟨F, hF, huniq⟩ := h {x} {y} (singletonIsometryEquiv x y) (Set.singleton_nonempty x)
      (Set.finite_singleton x) (by simp)
    exact ⟨F, hF ⟨x, Set.mem_singleton x⟩,
      fun G hG ↦ huniq G fun a ↦ (congrArg G (Set.mem_singleton_iff.mp a.2)).trans hG⟩
  · obtain ⟨F, hF, huniq⟩ := h x (f ⟨x, hx⟩)
    refine ⟨F, fun a ↦ ?_, fun G hG ↦ huniq G (hG ⟨x, hx⟩)⟩
    rw [show a = ⟨x, hx⟩ from Subtype.ext ((Set.ncard_le_one_iff hfin).mp hcard a.2 hx), hF]

/-- For $n > 0$, unique $n$-homogeneity holds iff $n$-homogeneity and unique $1$-homogeneity hold.
-/
theorem isUniquelyHomogeneousOfDegree_iff {n : ℕ} (hn : 0 < n) :
    IsUniquelyHomogeneousOfDegree X n ↔
      IsHomogeneousOfDegree X n ∧ IsUniquelyHomogeneousOfDegree X 1 := by
  refine ⟨fun h ↦ ⟨h.isHomogeneousOfDegree, h.mono hn⟩,
    fun ⟨h_hom, h_uniq1⟩ A B f ⟨x, hx⟩ hfin hc ↦ ?_⟩
  obtain ⟨F, hF⟩ := h_hom A B f hfin hc
  obtain ⟨_, _, huniq⟩ := isUniquelyHomogeneousOfDegree_one_iff.mp h_uniq1 x (f ⟨x, hx⟩)
  exact ⟨F, hF, fun G hG ↦ (huniq G (hG ⟨x, hx⟩)).trans (huniq F (hF ⟨x, hx⟩)).symm⟩

/-- Unique ultrahomogeneity is equivalent to ultrahomogeneity and unique $1$-homogeneity. -/
theorem isUniquelyUltrahomogeneous_iff :
    IsUniquelyUltrahomogeneous X ↔ IsUltrahomogeneous X ∧ IsUniquelyHomogeneousOfDegree X 1 :=
  ⟨fun h ↦ ⟨h.isUltrahomogeneous, h 1 Nat.one_pos⟩, fun ⟨h_ultra, h_uniq1⟩ n hn ↦
    (isUniquelyHomogeneousOfDegree_iff hn).mpr ⟨h_ultra n hn, h_uniq1⟩⟩

/-- Canonical isometric equivalence between a subset `A` and its image `e '' A` under
`e : X ≃ᵢ Y`. -/
def subtypeImageIsometryEquiv (e : X ≃ᵢ Y) (A : Set X) : A ≃ᵢ (e '' A : Set Y) where
  toFun a := ⟨e a.1, a.1, a.2, rfl⟩
  invFun b := ⟨e.symm b.1, by rcases b.2 with ⟨x, hx, hxe⟩; simpa [← hxe] using hx⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)
  isometry_toFun := Isometry.of_dist_eq fun a₁ a₂ ↦ e.dist_eq a₁.1 a₂.1

private lemma conjPartialIsometryEquiv_spec (e : X ≃ᵢ Y) {A B : Set Y} (f : A ≃ᵢ B) {F : X ≃ᵢ X}
    (hF : ∀ x : (e.symm '' A : Set X),
      F x.1 = ((subtypeImageIsometryEquiv e.symm A).symm.trans
        (f.trans (subtypeImageIsometryEquiv e.symm B)) x).1)
    (a : A) : (e.symm.trans (F.trans e)) a.1 = (f a).1 := by
  have ha := congrArg e (hF ⟨e.symm a.1, a.1, a.2, rfl⟩)
  have hsymm : (subtypeImageIsometryEquiv e.symm A).symm ⟨e.symm a.1, a.1, a.2, rfl⟩ = a :=
    Subtype.ext (e.apply_symm_apply a.1)
  change e (F (e.symm a.1)) = (f a).1
  exact ha.trans (by
    change e (e.symm (f ((subtypeImageIsometryEquiv e.symm A).symm _)).1) = _
    rw [hsymm, e.apply_symm_apply])

private lemma IsHomogeneousOfDegree.of_isometryEquiv {n : ℕ} (e : X ≃ᵢ Y)
    (hX : IsHomogeneousOfDegree X n) : IsHomogeneousOfDegree Y n := fun A B f hfin hcard ↦ by
  have hcard' : (e.symm '' A : Set X).ncard ≤ n := by
    rwa [Set.ncard_image_of_injective A e.symm.injective]
  obtain ⟨F, hF⟩ := hX _ _
    ((subtypeImageIsometryEquiv e.symm A).symm.trans (f.trans (subtypeImageIsometryEquiv e.symm B)))
    (hfin.image _) hcard'
  exact ⟨e.symm.trans (F.trans e), conjPartialIsometryEquiv_spec e f hF⟩

/-- Isometric equivalence preserves $n$-homogeneity. -/
theorem isHomogeneousOfDegree_congr (e : X ≃ᵢ Y) {n : ℕ} :
    IsHomogeneousOfDegree X n ↔ IsHomogeneousOfDegree Y n :=
  ⟨IsHomogeneousOfDegree.of_isometryEquiv e, IsHomogeneousOfDegree.of_isometryEquiv e.symm⟩

/-- Isometric equivalence preserves ultrahomogeneity. -/
theorem isUltrahomogeneous_congr (e : X ≃ᵢ Y) : IsUltrahomogeneous X ↔ IsUltrahomogeneous Y :=
  forall₂_congr fun _ _ ↦ isHomogeneousOfDegree_congr e

private lemma IsUniquelyHomogeneousOfDegree.one_of_isometryEquiv (e : X ≃ᵢ Y)
    (hX : IsUniquelyHomogeneousOfDegree X 1) : IsUniquelyHomogeneousOfDegree Y 1 := by
  rw [isUniquelyHomogeneousOfDegree_one_iff] at hX ⊢; intro y₁ y₂
  obtain ⟨F, hF, huniq⟩ := hX (e.symm y₁) (e.symm y₂)
  refine ⟨e.symm.trans (F.trans e), by simp [hF], fun G hG ↦ ?_⟩
  have hFG := huniq (e.trans (G.trans e.symm)) (by simp [hG])
  exact IsometryEquiv.ext fun y ↦ by simpa using congrArg e (DFunLike.congr_fun hFG (e.symm y))

/-- Isometric equivalence preserves unique $n$-homogeneity. -/
theorem isUniquelyHomogeneousOfDegree_congr (e : X ≃ᵢ Y) {n : ℕ} :
    IsUniquelyHomogeneousOfDegree X n ↔ IsUniquelyHomogeneousOfDegree Y n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor <;> intro _ A _ _ hne hfin hcard <;>
      exact absurd ((Set.ncard_eq_zero hfin).mp (Nat.eq_zero_of_le_zero hcard)) hne.ne_empty
  · rw [isUniquelyHomogeneousOfDegree_iff hn, isUniquelyHomogeneousOfDegree_iff hn,
      isHomogeneousOfDegree_congr e]
    exact and_congr_right' ⟨IsUniquelyHomogeneousOfDegree.one_of_isometryEquiv e,
      IsUniquelyHomogeneousOfDegree.one_of_isometryEquiv e.symm⟩

/-- Isometric equivalence preserves unique ultrahomogeneity. -/
theorem isUniquelyUltrahomogeneous_congr (e : X ≃ᵢ Y) :
    IsUniquelyUltrahomogeneous X ↔ IsUniquelyUltrahomogeneous Y :=
  forall₂_congr fun _ _ ↦ isUniquelyHomogeneousOfDegree_congr e

private lemma IsAbsolutelyHomogeneous.of_isometryEquiv (e : X ≃ᵢ Y)
    (hX : IsAbsolutelyHomogeneous X) : IsAbsolutelyHomogeneous Y := fun A B f ↦ by
  obtain ⟨F, hF⟩ := hX _ _
    ((subtypeImageIsometryEquiv e.symm A).symm.trans (f.trans (subtypeImageIsometryEquiv e.symm B)))
  exact ⟨e.symm.trans (F.trans e), conjPartialIsometryEquiv_spec e f hF⟩

/-- Isometric equivalence preserves absolute homogeneity. -/
theorem isAbsolutelyHomogeneous_congr (e : X ≃ᵢ Y) :
    IsAbsolutelyHomogeneous X ↔ IsAbsolutelyHomogeneous Y :=
  ⟨IsAbsolutelyHomogeneous.of_isometryEquiv e, IsAbsolutelyHomogeneous.of_isometryEquiv e.symm⟩

end Homogeneity

/-! ### Quasi-invariant subspaces and the two-square space -/

/-- A subset $Y \subseteq X$ of a metric space is quasi-invariant if every $F \in \mathrm{Aut}(X)$
whose image $F[Y]$ meets $Y$ satisfies $F[Y] = Y$. -/
def IsQuasiInvariant {X : Type*} [MetricSpace X] (Y : Set X) : Prop :=
  ∀ F : X ≃ᵢ X, (F '' Y ∩ Y).Nonempty → F '' Y = Y

/-- Definitional expansion of `IsQuasiInvariant`. -/
theorem isQuasiInvariant_def {X : Type*} [MetricSpace X] (Y : Set X) :
    IsQuasiInvariant Y = (∀ F : X ≃ᵢ X, (F '' Y ∩ Y).Nonempty → F '' Y = Y) := rfl

/-- Disjointness of intra-$Y$ and cross-boundary distances implies quasi-invariance. -/
theorem isQuasiInvariant_of_disjoint_dist {X : Type*} [MetricSpace X] {Y : Set X}
    (h : Disjoint (Set.image2 dist Y Y) (Set.image2 dist Yᶜ Y)) : IsQuasiInvariant Y := by
  intro F ⟨z, ⟨y₀, hy₀, hFy₀⟩, hz⟩; subst hFy₀; apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩; by_contra hFy
    exact Set.disjoint_left.mp h
      ((F.dist_eq y y₀).symm ▸ Set.mem_image2_of_mem hy hy₀) (Set.mem_image2_of_mem hFy hz)
  · intro y hy; refine ⟨F.symm y, ?_, F.apply_symm_apply y⟩; by_contra hx
    have hd : dist (F.symm y) y₀ = dist y (F y₀) := by simpa using (F.dist_eq (F.symm y) y₀).symm
    exact Set.disjoint_left.mp h
      (hd.symm ▸ Set.mem_image2_of_mem hy hz) (Set.mem_image2_of_mem hx hy₀)

/-- Eight-point space $\mathrm{Fin}\;4 \times \mathrm{Fin}\;2$ of two unit $4$-cliques at distance
$2$. -/
@[ext]
structure TwoSquareSpace where
  /-- Index within the four-point component. -/
  i : Fin 4
  /-- Index selecting one of the two components. -/
  j : Fin 2
  deriving DecidableEq

/-- Canonical equivalence between `TwoSquareSpace` and `Fin 4 × Fin 2`. -/
def TwoSquareSpace.equivProd : TwoSquareSpace ≃ Fin 4 × Fin 2 :=
  ⟨fun p ↦ (p.i, p.j), fun q ↦ ⟨q.1, q.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finite-type instance on `TwoSquareSpace`. -/
instance : Fintype TwoSquareSpace := Fintype.ofEquiv _ TwoSquareSpace.equivProd.symm

/-- Metric space structure on `TwoSquareSpace`. -/
instance : MetricSpace TwoSquareSpace where
  dist p q := if p.j ≠ q.j then 2 else if p.i ≠ q.i then 1 else 0
  dist_self p := by simp
  dist_comm p q := by simp [ne_comm]
  dist_triangle p q r := by
    by_cases hpj : p.j = r.j <;> by_cases hpi : p.i = r.i <;> by_cases hqj : p.j = q.j <;>
      by_cases hqi : p.i = q.i <;> by_cases hrj : q.j = r.j <;> by_cases hri : q.i = r.i <;>
      simp_all <;> norm_num
  eq_of_dist_eq_zero {p q} h := by
    by_cases hj : p.j = q.j <;> by_cases hi : p.i = q.i
    · exact TwoSquareSpace.ext hi hj
    · simp [hj, hi] at h
    · simp [hj] at h
    · simp [hj] at h

@[simp, grind =]
theorem TwoSquareSpace.dist_eq (p q : TwoSquareSpace) :
    dist p q = if p.j ≠ q.j then 2 else if p.i ≠ q.i then 1 else 0 := rfl

private lemma isQuasiInvariant_twoSquareSpace_layer (b : Fin 2) :
    IsQuasiInvariant {p : TwoSquareSpace | p.j = b} := by
  apply isQuasiInvariant_of_disjoint_dist; rw [Set.disjoint_left]
  rintro r ⟨p, hp, q, hq, rfl⟩ ⟨u, hu, v, hv, huv⟩
  have hpq : p.j = q.j := hp.trans hq.symm
  have huv_ne : u.j ≠ v.j := fun h ↦ hu (h.trans hv)
  simp only [TwoSquareSpace.dist_eq, hpq, ne_eq, not_true_eq_false, ↓reduceIte, huv_ne,
    not_false_eq_true] at huv
  split_ifs at huv <;> norm_num at huv

/-- The first four-point clique `{p : TwoSquareSpace | p.j = 0}` is quasi-invariant. -/
theorem isQuasiInvariant_twoSquareSpace_zero :
    IsQuasiInvariant {p : TwoSquareSpace | p.j = 0} := isQuasiInvariant_twoSquareSpace_layer 0

/-- The second four-point clique `{p : TwoSquareSpace | p.j = 1}` is quasi-invariant. -/
theorem isQuasiInvariant_twoSquareSpace_one :
    IsQuasiInvariant {p : TwoSquareSpace | p.j = 1} := isQuasiInvariant_twoSquareSpace_layer 1

section QuasiInvariantSubspace
variable {X : Type*} [MetricSpace X] {Y : Set X}

/-- Restriction of an ambient automorphism $F : X \simeq_i X$ stabilizing $Y$ (`F '' Y = Y`). -/
def IsQuasiInvariant.restrictIsometryEquiv {F : X ≃ᵢ X} (hF : F '' Y = Y) : Y ≃ᵢ Y where
  toFun y := ⟨F y.1, hF.subset (Set.mem_image_of_mem F y.2)⟩
  invFun y := ⟨F.symm y.1, by obtain ⟨x, hx, hFx⟩ := hF.symm.subset y.2; simpa [← hFx] using hx⟩
  left_inv y := Subtype.ext (F.symm_apply_apply y.1)
  right_inv y := Subtype.ext (F.apply_symm_apply y.1)
  isometry_toFun := Isometry.of_dist_eq fun y₁ y₂ ↦ F.dist_eq y₁.1 y₂.1

@[simp, grind =]
theorem IsQuasiInvariant.coe_restrictIsometryEquiv_apply {F : X ≃ᵢ X} (hF : F '' Y = Y) (y : Y) :
    ((IsQuasiInvariant.restrictIsometryEquiv hF y : Y) : X) = F y := rfl

@[simp, grind =]
theorem IsQuasiInvariant.coe_restrictIsometryEquiv_symm_apply {F : X ≃ᵢ X} (hF : F '' Y = Y)
    (y : Y) : (((IsQuasiInvariant.restrictIsometryEquiv hF).symm y : Y) : X) = F.symm y := rfl

/-- Evaluation of `IsQuasiInvariant.restrictIsometryEquiv` as a subtype element. -/
theorem IsQuasiInvariant.restrictIsometryEquiv_apply {F : X ≃ᵢ X} (hF : F '' Y = Y) (y : Y) :
    IsQuasiInvariant.restrictIsometryEquiv hF y =
      ⟨F y.1, hF.subset (Set.mem_image_of_mem F y.2)⟩ := rfl

private def valImageIsometryEquiv (A : Set Y) : A ≃ᵢ (Subtype.val '' A : Set X) where
  toFun a := ⟨a.1.1, a.1, a.2, rfl⟩
  invFun x :=
    have hxY : x.1 ∈ Y := by rcases x.2 with ⟨y, _, hyx⟩; exact hyx ▸ y.2
    ⟨⟨x.1, hxY⟩, by rcases x.2 with ⟨y, hy, hyx⟩; exact (Subtype.ext hyx : y = ⟨x.1, hxY⟩) ▸ hy⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Every finite partial isometry of a quasi-invariant subspace $Y \subseteq X$ of an
$n$-homogeneous metric space $X$ extends to the restriction of an ambient automorphism of $X$. -/
theorem IsQuasiInvariant.exists_restrictIsometryEquiv (hY : IsQuasiInvariant Y) {n : ℕ}
    (hX : IsHomogeneousOfDegree X n) (A B : Set Y) (f : A ≃ᵢ B) (hfin : A.Finite)
    (hcard : A.ncard ≤ n) : ∃ (F : X ≃ᵢ X) (hF : F '' Y = Y),
      ∀ a : A, IsQuasiInvariant.restrictIsometryEquiv hF a = f a := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨IsometryEquiv.refl X, Set.image_id Y, fun ⟨_, ha⟩ ↦ ha.elim⟩
  · let f' := (valImageIsometryEquiv A).symm.trans (f.trans (valImageIsometryEquiv B))
    have hcard' : (Subtype.val '' A : Set X).ncard ≤ n := by
      rwa [Set.ncard_image_of_injective A Subtype.val_injective]
    obtain ⟨F, hFext⟩ := hX _ _ f' (hfin.image _) hcard'
    have hFy₀ : F y₀.1 = (f ⟨y₀, hy₀⟩).1.1 := hFext ⟨y₀.1, y₀, hy₀, rfl⟩
    have hFY := hY F ⟨F y₀.1, Set.mem_image_of_mem F y₀.2, hFy₀ ▸ (f ⟨y₀, hy₀⟩).1.2⟩
    exact ⟨F, hFY, fun a ↦ Subtype.ext (hFext ⟨a.1.1, a.1, a.2, rfl⟩)⟩

/-- A quasi-invariant subspace of an $n$-homogeneous metric space is $n$-homogeneous. -/
theorem IsQuasiInvariant.isHomogeneousOfDegree (hY : IsQuasiInvariant Y) {n : ℕ}
    (hX : IsHomogeneousOfDegree X n) : IsHomogeneousOfDegree Y n := fun A B f hfin hcard ↦
  let ⟨_, hF, hext⟩ := hY.exists_restrictIsometryEquiv hX A B f hfin hcard
  ⟨IsQuasiInvariant.restrictIsometryEquiv hF, hext⟩

/-- A quasi-invariant subspace of an ultrahomogeneous metric space is ultrahomogeneous. -/
theorem IsQuasiInvariant.isUltrahomogeneous (hY : IsQuasiInvariant Y) (hX : IsUltrahomogeneous X) :
    IsUltrahomogeneous Y := fun n hn ↦ hY.isHomogeneousOfDegree (hX n hn)

/-- In a uniquely $n$-homogeneous metric space $X$, every partial isometry between nonempty finite
subsets $A, B \subseteq Y$ of a quasi-invariant subspace with $|A| \le n$ extends to a unique
ambient automorphism $F \in \mathrm{Aut}(X)$, and $F$ stabilizes $Y$. -/
theorem IsQuasiInvariant.existsUnique_aut_extending (hY : IsQuasiInvariant Y) {n : ℕ}
    (hX : IsUniquelyHomogeneousOfDegree X n) (A B : Set Y) (f : A ≃ᵢ B) (hne : A.Nonempty)
    (hfin : A.Finite) (hcard : A.ncard ≤ n) :
    ∃! F : X ≃ᵢ X, F '' Y = Y ∧ ∀ a : A, F a.1.1 = (f a).1.1 := by
  let f' := (valImageIsometryEquiv A).symm.trans (f.trans (valImageIsometryEquiv B))
  have hcard' : (Subtype.val '' A : Set X).ncard ≤ n := by
    rwa [Set.ncard_image_of_injective A Subtype.val_injective]
  obtain ⟨F, hFext, huniq⟩ := hX _ _ f' (hne.image _) (hfin.image _) hcard'
  obtain ⟨y₀, hy₀⟩ := hne
  have hFy₀ : F y₀.1 = (f ⟨y₀, hy₀⟩).1.1 := hFext ⟨y₀.1, y₀, hy₀, rfl⟩
  have hFY := hY F ⟨F y₀.1, Set.mem_image_of_mem F y₀.2, hFy₀ ▸ (f ⟨y₀, hy₀⟩).1.2⟩
  refine ⟨F, ⟨hFY, fun a ↦ hFext ⟨a.1.1, a.1, a.2, rfl⟩⟩, fun G ⟨_, hG⟩ ↦ huniq G ?_⟩
  rintro ⟨_, a, ha, rfl⟩; exact hG ⟨a, ha⟩

private lemma eq_of_dist_eq_of_isUniquelyHomogeneousOfDegree_two
    (hX : IsUniquelyHomogeneousOfDegree X 2) {x y z : X} (hd : dist x y = dist x z) : y = z := by
  classical
  by_cases hyx : y = x; · subst hyx; rw [dist_self, eq_comm, dist_eq_zero] at hd; exact hd
  have hzx : z ≠ x := by rintro rfl; rw [dist_self, dist_eq_zero] at hd; exact hyx hd.symm
  let f : ({x, y} : Set X) ≃ᵢ ({x, z} : Set X) :=
    { toFun := fun a ↦ if (a : X) = x then ⟨x, Set.mem_insert x {z}⟩
        else ⟨z, Set.mem_insert_of_mem x (Set.mem_singleton z)⟩
      invFun := fun b ↦ if (b : X) = x then ⟨x, Set.mem_insert x {y}⟩
        else ⟨y, Set.mem_insert_of_mem x (Set.mem_singleton y)⟩
      left_inv := fun a ↦ Subtype.ext <| by
        rcases a.2 with hax | hay; · simp [hax]
        rw [Set.mem_singleton_iff] at hay; simp [hay, hyx, hzx]
      right_inv := fun b ↦ Subtype.ext <| by
        rcases b.2 with hbx | hbz; · simp [hbx]
        rw [Set.mem_singleton_iff] at hbz; simp [hbz, hyx, hzx]
      isometry_toFun := Isometry.of_dist_eq fun a₁ a₂ ↦ by
        change dist ((if (a₁ : X) = x then _ else _ : ({x, z} : Set X)) : X)
          ((if (a₂ : X) = x then _ else _ : ({x, z} : Set X)) : X) = dist (a₁ : X) (a₂ : X)
        rcases a₁.2 with ha₁ | ha₁ <;> rcases a₂.2 with ha₂ | ha₂
        · simp [ha₁, ha₂]
        · rw [Set.mem_singleton_iff] at ha₂; simp [ha₁, ha₂, hyx, hd]
        · rw [Set.mem_singleton_iff] at ha₁
          simp [ha₁, ha₂, hyx, dist_comm z x, dist_comm y x, hd]
        · rw [Set.mem_singleton_iff] at ha₁ ha₂; simp [ha₁, ha₂, hyx] }
  obtain ⟨F, hF, _⟩ := hX _ _ f ⟨x, Set.mem_insert x {y}⟩ ((Set.finite_singleton y).insert x)
    ((Set.ncard_insert_le x {y}).trans (by simp))
  have hFx : F x = x := by simpa [f] using hF ⟨x, Set.mem_insert x {y}⟩
  have hFy : F y = z := by
    simpa [f, hyx] using hF ⟨y, Set.mem_insert_of_mem x (Set.mem_singleton y)⟩
  obtain ⟨_, _, hu⟩ := isUniquelyHomogeneousOfDegree_one_iff.mp
    (((isUniquelyHomogeneousOfDegree_iff (by omega : 0 < 2)).mp hX).2) x x
  exact (DFunLike.congr_fun ((hu F hFx).trans (hu (.refl X) rfl).symm) y).symm.trans hFy

/-- For every $n \ge 2$, a quasi-invariant subspace of a uniquely $n$-homogeneous metric space is
uniquely $n$-homogeneous. -/
theorem IsQuasiInvariant.isUniquelyHomogeneousOfDegree (hY : IsQuasiInvariant Y) {n : ℕ}
    (hn : 2 ≤ n) (hX : IsUniquelyHomogeneousOfDegree X n) : IsUniquelyHomogeneousOfDegree Y n := by
  have hY_hom : IsHomogeneousOfDegree Y n := hY.isHomogeneousOfDegree hX.isHomogeneousOfDegree
  rw [isUniquelyHomogeneousOfDegree_iff (by omega : 0 < n)]
  refine ⟨hY_hom, isUniquelyHomogeneousOfDegree_one_iff.mpr fun y₁ y₂ ↦ ?_⟩
  obtain ⟨g, hg⟩ := isHomogeneousOfDegree_one_iff.mp (hY_hom.mono (by omega : 1 ≤ n)) y₁ y₂
  refine ⟨g, hg, fun g' hg' ↦ IsometryEquiv.ext fun z ↦ Subtype.ext ?_⟩
  refine eq_of_dist_eq_of_isUniquelyHomogeneousOfDegree_two (hX.mono hn) (x := y₂) ?_
  calc dist (y₂ : X) (g' z : X) = dist (g' y₁) (g' z) := by rw [hg']; rfl
    _ = dist (g y₁) (g z) := (g'.dist_eq y₁ z).trans (g.dist_eq y₁ z).symm
    _ = dist (y₂ : X) (g z : X) := by rw [hg]; rfl

/-- A quasi-invariant subspace of a uniquely ultrahomogeneous metric space is uniquely
ultrahomogeneous. -/
theorem IsQuasiInvariant.isUniquelyUltrahomogeneous (hY : IsQuasiInvariant Y)
    (hX : IsUniquelyUltrahomogeneous X) : IsUniquelyUltrahomogeneous Y := by
  rw [isUniquelyUltrahomogeneous_iff]
  have hY2 := hY.isUniquelyHomogeneousOfDegree le_rfl (hX 2 (by omega))
  exact ⟨hY.isUltrahomogeneous hX.isUltrahomogeneous, hY2.mono (by omega : 1 ≤ 2)⟩

end QuasiInvariantSubspace

/-! #### Six-point counterexample for unique $1$-homogeneity on quasi-invariant subspaces -/

@[ext]
private structure TwistedTwoTriangle where
  i : Fin 3
  b : Fin 2
  deriving DecidableEq

private def TwistedTwoTriangle.ndist (p q : TwistedTwoTriangle) : ℕ :=
  if p.b = q.b then if p.i = q.i then 0 else 2
  else if p.b = 0 then 4 + (q.i - p.i).val else 4 + (p.i - q.i).val

private instance : Fintype TwistedTwoTriangle :=
  Fintype.ofEquiv (Fin 3 × Fin 2) ⟨fun q ↦ ⟨q.1, q.2⟩, fun p ↦ (p.i, p.b), fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance : MetricSpace TwistedTwoTriangle where
  dist p q := (p.ndist q : ℝ)
  dist_self p := by exact_mod_cast (by decide : ∀ x : TwistedTwoTriangle, x.ndist x = 0) p
  dist_comm p q := by
    exact_mod_cast (by decide : ∀ x y : TwistedTwoTriangle, x.ndist y = y.ndist x) p q
  dist_triangle p q r := by
    exact_mod_cast
      (by decide : ∀ x y z : TwistedTwoTriangle, x.ndist z ≤ x.ndist y + y.ndist z) p q r
  eq_of_dist_eq_zero {p q} h :=
    (by decide : ∀ x y : TwistedTwoTriangle, x.ndist y = 0 → x = y) p q (Nat.cast_eq_zero.mp h)

private lemma TwistedTwoTriangle.dist_eq (p q : TwistedTwoTriangle) : dist p q = (p.ndist q : ℝ) :=
  rfl

private def TwistedTwoTriangle.rot (k : Fin 3) : TwistedTwoTriangle ≃ᵢ TwistedTwoTriangle where
  toFun p := ⟨p.i + k, p.b⟩
  invFun p := ⟨p.i - k, p.b⟩
  left_inv p := TwistedTwoTriangle.ext (add_sub_cancel_right p.i k) rfl
  right_inv p := TwistedTwoTriangle.ext (sub_add_cancel p.i k) rfl
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    rw [TwistedTwoTriangle.dist_eq, TwistedTwoTriangle.dist_eq]
    exact_mod_cast (by decide : ∀ (c : Fin 3) (x y : TwistedTwoTriangle),
      TwistedTwoTriangle.ndist ⟨x.i + c, x.b⟩ ⟨y.i + c, y.b⟩ = x.ndist y) k p q

private def TwistedTwoTriangle.flip (k : Fin 3) : TwistedTwoTriangle ≃ᵢ TwistedTwoTriangle where
  toFun p := ⟨k - p.i, p.b + 1⟩
  invFun p := ⟨k - p.i, p.b + 1⟩
  left_inv := (by decide : ∀ (c : Fin 3) (x : TwistedTwoTriangle),
    (⟨c - (c - x.i), x.b + 1 + 1⟩ : TwistedTwoTriangle) = x) k
  right_inv := (by decide : ∀ (c : Fin 3) (x : TwistedTwoTriangle),
    (⟨c - (c - x.i), x.b + 1 + 1⟩ : TwistedTwoTriangle) = x) k
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    rw [TwistedTwoTriangle.dist_eq, TwistedTwoTriangle.dist_eq]
    exact_mod_cast (by decide : ∀ (c : Fin 3) (x y : TwistedTwoTriangle),
      TwistedTwoTriangle.ndist ⟨c - x.i, x.b + 1⟩ ⟨c - y.i, y.b + 1⟩ = x.ndist y) k p q

private lemma TwistedTwoTriangle.eq_refl_of_fix_zero (F : TwistedTwoTriangle ≃ᵢ TwistedTwoTriangle)
    (h0 : F ⟨0, 0⟩ = ⟨0, 0⟩) : F = IsometryEquiv.refl TwistedTwoTriangle := by
  have h1 : ∀ j : Fin 3, F ⟨j, 1⟩ = ⟨j, 1⟩ := fun j ↦ by
    have hd := F.dist_eq ⟨0, 0⟩ ⟨j, 1⟩
    rw [h0, TwistedTwoTriangle.dist_eq, TwistedTwoTriangle.dist_eq] at hd
    exact (by decide : ∀ (c : Fin 3) (q : TwistedTwoTriangle),
      TwistedTwoTriangle.ndist ⟨0, 0⟩ q = TwistedTwoTriangle.ndist ⟨0, 0⟩ ⟨c, 1⟩ → q = ⟨c, 1⟩)
      j (F ⟨j, 1⟩) (Nat.cast_injective hd)
  have h2 : ∀ i : Fin 3, F ⟨i, 0⟩ = ⟨i, 0⟩ := fun i ↦ by
    have hd := F.dist_eq ⟨0, 1⟩ ⟨i, 0⟩
    rw [h1 0, TwistedTwoTriangle.dist_eq, TwistedTwoTriangle.dist_eq] at hd
    exact (by decide : ∀ (c : Fin 3) (q : TwistedTwoTriangle),
      TwistedTwoTriangle.ndist ⟨0, 1⟩ q = TwistedTwoTriangle.ndist ⟨0, 1⟩ ⟨c, 0⟩ → q = ⟨c, 0⟩)
      i (F ⟨i, 0⟩) (Nat.cast_injective hd)
  refine IsometryEquiv.ext fun ⟨i, b⟩ ↦ ?_
  rcases (by fin_omega : b = 0 ∨ b = 1) with rfl | rfl; · exact h2 i
  exact h1 i

/-- Six-point counterexample showing that unique $1$-homogeneity need not pass to a nonempty
quasi-invariant subspace (unlike unique $n$-homogeneity for $n \ge 2$). -/
theorem exists_isQuasiInvariant_not_isUniquelyHomogeneousOfDegree_one :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X) (Y : Set X),
      Y.Nonempty ∧ IsQuasiInvariant Y ∧ IsUniquelyHomogeneousOfDegree X 1 ∧
        ¬ IsUniquelyHomogeneousOfDegree Y 1 := by
  let Y₀ : Set TwistedTwoTriangle := {p | p.b = 0}
  refine ⟨TwistedTwoTriangle, inferInstance, inferInstance, Y₀, ⟨⟨0, 0⟩, rfl⟩, ?_, ?_, ?_⟩
  · apply isQuasiInvariant_of_disjoint_dist; rw [Set.disjoint_left]
    rintro _ ⟨p, hp, q, hq, rfl⟩ ⟨u, hu, v, hv, huv⟩
    rw [TwistedTwoTriangle.dist_eq, TwistedTwoTriangle.dist_eq] at huv
    have hle : p.ndist q ≤ 2 :=
      (by decide : ∀ x y : TwistedTwoTriangle, x.b = 0 → y.b = 0 → x.ndist y ≤ 2) p q hp hq
    have hge : 4 ≤ u.ndist v :=
      (by decide : ∀ x y : TwistedTwoTriangle, x.b ≠ 0 → y.b = 0 → 4 ≤ x.ndist y) u v hu hv
    have heq := Nat.cast_injective huv; omega
  · rw [isUniquelyHomogeneousOfDegree_one_iff]
    have htrans : ∀ p : TwistedTwoTriangle, ∃ E : TwistedTwoTriangle ≃ᵢ TwistedTwoTriangle,
        E ⟨0, 0⟩ = p := fun ⟨i, b⟩ ↦ by
      rcases (by fin_omega : b = 0 ∨ b = 1) with rfl | rfl
      · exact ⟨TwistedTwoTriangle.rot i, TwistedTwoTriangle.ext (zero_add i) rfl⟩
      · exact ⟨TwistedTwoTriangle.flip i, TwistedTwoTriangle.ext (sub_zero i) rfl⟩
    intro p q; obtain ⟨Ep, hEp⟩ := htrans p; obtain ⟨Eqv, hEqv⟩ := htrans q
    refine ⟨Ep.symm.trans Eqv, by simp [← hEp, hEqv], fun G hG ↦ IsometryEquiv.ext fun x ↦ ?_⟩
    have hid := TwistedTwoTriangle.eq_refl_of_fix_zero (Eqv.symm * G * Ep)
      (by simp [IsometryEquiv.mul_apply, hEp, hG, ← hEqv])
    have hx : (Eqv.symm * G * Ep) (Ep.symm x) = Ep.symm x := DFunLike.congr_fun hid (Ep.symm x)
    simpa [IsometryEquiv.mul_apply] using congrArg Eqv hx
  · rw [isUniquelyHomogeneousOfDegree_one_iff]; intro huniq
    let swap12 : Y₀ ≃ᵢ Y₀ :=
      { toFun := fun p ↦ ⟨⟨-p.1.i, 0⟩, rfl⟩
        invFun := fun p ↦ ⟨⟨-p.1.i, 0⟩, rfl⟩
        left_inv := fun p ↦ Subtype.ext (TwistedTwoTriangle.ext (neg_neg p.1.i) p.2.symm)
        right_inv := fun p ↦ Subtype.ext (TwistedTwoTriangle.ext (neg_neg p.1.i) p.2.symm)
        isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
          change (TwistedTwoTriangle.ndist ⟨-p.1.i, 0⟩ ⟨-q.1.i, 0⟩ : ℝ) =
            (TwistedTwoTriangle.ndist p.1 q.1 : ℝ)
          have hp : p.1 = ⟨p.1.i, 0⟩ := TwistedTwoTriangle.ext rfl p.2
          have hq : q.1 = ⟨q.1.i, 0⟩ := TwistedTwoTriangle.ext rfl q.2
          rw [hp, hq]
          exact_mod_cast (by decide : ∀ i₁ i₂ : Fin 3,
            TwistedTwoTriangle.ndist ⟨-i₁, 0⟩ ⟨-i₂, 0⟩ =
              TwistedTwoTriangle.ndist ⟨i₁, 0⟩ ⟨i₂, 0⟩) p.1.i q.1.i }
    obtain ⟨_, _, hu⟩ := huniq ⟨⟨0, 0⟩, rfl⟩ ⟨⟨0, 0⟩, rfl⟩
    have h_eq : swap12 = IsometryEquiv.refl Y₀ :=
      (hu swap12 (Subtype.ext (by simp [swap12]))).trans (hu (IsometryEquiv.refl Y₀) rfl).symm
    have h1 : (-1 : Fin 3) = 1 :=
      congrArg (fun u : Y₀ ↦ u.1.i) (DFunLike.congr_fun h_eq ⟨⟨1, 0⟩, rfl⟩)
    exact absurd h1 (by decide)


end Papers.arxiv_2305_03163
