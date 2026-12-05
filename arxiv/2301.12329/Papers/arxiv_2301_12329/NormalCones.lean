module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orestes Bueno, John Cotrina, Yboon García,
   "Existence and uniqueness of maximal elements for preference relations: Variational
   approach", arXiv:2301.12329 (v1), https://arxiv.org/abs/2301.12329v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_12329/README.md.
-/

public import Papers.arxiv_2301_12329.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Variational Inequalities, Normal Cones, and Preference Maximal Elements

This module formalizes the introductory definitions of Section 3 and all of Section 3.1 of
Orestes Bueno, John Cotrina, and Yboon García, *"Existence and uniqueness of maximal elements for
preference relations: Variational approach"* (`arXiv:2301.12329v1`). It introduces the sets of
maxima and maximal elements of a binary relation on a subset, the solution sets of the set-valued
Stampacchia and Minty variational inequality problems on real inner product spaces, the
unconstrained normal cone $\mathscr{N}_A(x)$, the preference normal cone correspondence
$N(x) = \mathscr{N}_{U^s(x)}(x)$, and the strict preference normal cone correspondence $N^*(x)$,
together with their algebraic, convex-geometric, and topological properties and the concrete
examples and counterexamples of Section 3.1.

## Main declarations

- `prefMaximaSet`, `prefMaximalSet`: the sets $\mathscr{M}_\succeq(S)$ of maxima and
  $\mathscr{ME}_\succeq(S)$ of maximal elements of a binary relation $R$ on $S$, with inclusion
  (`prefMaximaSet_subset_prefMaximalSet`), equality under completeness
  (`prefMaximaSet_eq_prefMaximalSet_of_complete`, `prefMaximaSet_eq_prefMaximalSet`), and
  contour-set characterizations (`prefMaximaSet_eq_biInter_inter`,
  `prefMaximalSet_eq_disjoint_strictUpperContourSet`).
- `svipSolSet`, `mvipSolSet`: solution sets $\mathrm{SVIP}(T, S)$ and $\mathrm{MVIP}(T, S)$ of
  the set-valued Stampacchia and Minty variational inequality problems on a real inner product
  space.
- `setNormalCone`, `prefNormalCone`: the normal cone $\mathscr{N}_A(x)$ of an arbitrary subset
  $A$ at $x$ and the preference normal cone correspondence $N(x) = \mathscr{N}_{U^s(x)}(x)$, their
  closedness, convexity, conic properties, dual characterization under completeness
  (`mem_prefNormalCone_iff_forall_pos_inner_imp_of_complete`,
  `mem_prefNormalCone_iff_forall_pos_inner_imp`), non-triviality under strict-contour convexity
  (`prefNormalCone_diff_zero_nonempty_of_convex`,
  `prefNormalCone_diff_zero_nonempty_euclideanSpace`), and closed graph under upper
  semicontinuity (`IsUpperSemicontinuousRel.isClosedRelGraph_prefNormalCone`,
  `isClosedRelGraph_prefNormalCone_euclideanSpace`).
- `example32Rel`, `milasiConeOn`, `milasiSet`, `milasiRel`: explicit normal cone calculation on
  $\mathbb{R}$ and the two-dimensional subspace counterexample on
  $\mathbb{R} \times \{0\} \subseteq \mathbb{R}^2$ refuting strict negativity of nonzero elements
  of $M_1(x)$.
- `strictPrefNormalCone`, `example38Rel`, `exists_nondegenerate_normalCone_witness`: the strict
  preference normal cone $N^*(x)$, preference convexity from non-empty $N^*$ values under
  rationality (`IsPreferenceRel.isConvexPreferenceRel_of_strictPrefNormalCone_nonempty`),
  the identity $N(x) = N^*(x) \cup \{0\}$ and non-emptiness of $N^*(x)$ under lower
  semicontinuity (`IsLowerSemicontinuousRel.prefNormalCone_eq_strictPrefNormalCone_union_zero`,
  `IsLowerSemicontinuousRel.strictPrefNormalCone_nonempty_of_isStrictConvex`), the planar
  counterexample showing that lower semicontinuity cannot be dropped, and a joint non-vacuity
  witness on $\mathbb{R}^2$.

## Source correspondence

Formalizes Section 3 intro and Section 3.1 (, lines 298–492 of `main.tex`,
`arXiv:2301.12329v1`):
- Maxima and maximal elements (lines 303–313): `prefMaximaSet`, `prefMaximalSet`,
  `prefMaximaSet_subset_prefMaximalSet`, `prefMaximaSet_eq_prefMaximalSet_of_complete`,
  `prefMaximaSet_eq_prefMaximalSet`, `prefMaximaSet_eq_biInter_inter`,
  `prefMaximaSet_eq_biInter_upperContourSetOn_inter`,
  `prefMaximalSet_eq_disjoint_strictUpperContourSet`,
  `prefMaximalSet_eq_strictUpperContourSetOn_empty`, `prefMaximalSet_univ_iff`.
- Stampacchia and Minty variational inequalities (lines 315–327): `svipSolSet`, `mvipSolSet`.
- Normal cone $\mathscr{N}_A(x)$ and preference normal cone $N(x)$ (,
  lines 329–362): `setNormalCone`, `setNormalCone_eq_ite`, `zero_mem_setNormalCone`,
  `setNormalCone_nonempty`, `isClosed_setNormalCone`, `convex_setNormalCone`,
  `add_mem_setNormalCone`, `smul_mem_setNormalCone`, `setNormalCone_sdiff_singleton_self`,
  `prefNormalCone`, `prefNormalCone_of_mem_prefMaximalSet_univ`, `isClosed_prefNormalCone`,
  `convex_prefNormalCone`.
- Lemma 3.1 (lines 363–368): `mem_prefNormalCone_iff_forall_pos_inner_imp_of_complete`,
  `mem_prefNormalCone_iff_forall_pos_inner_imp`.
- Example 3.2 (, lines 370–385): `example32Rel`, `strictUpperContourSet_example32Rel`,
  `prefNormalCone_example32Rel`.
- Remark 3.3 (, lines 387–404): `milasiConeOn`, `milasiConeOn_univ`,
  `milasiSet`, `milasiRel`, `isContinuousRelOn_milasiRel`,
  `isStrictConvexPreferenceRelOn_milasiRel`, `prefMaximalSet_milasiRel`,
  `strictUpperContourSetOn_milasiRel`, `milasiConeOn_milasiRel`,
  `exists_mem_milasiConeOn_diff_zero_inner_eq_zero`.
- Lemma 3.4 (, lines 407–409): `setNormalCone_diff_zero_nonempty_of_convex`,
  `prefNormalCone_diff_zero_nonempty_of_convex`,
  `prefNormalCone_diff_zero_nonempty_euclideanSpace`.
- Proposition 3.5 (, lines 412–417):
  `IsUpperSemicontinuousRel.isClosedRelGraph_prefNormalCone`,
  `isClosedRelGraph_prefNormalCone_euclideanSpace`.
- Strict normal cone $N^*(x)$ (lines 419–424): `strictPrefNormalCone`,
  `strictPrefNormalCone_eq_ite`, `strictPrefNormalCone_of_mem_prefMaximalSet_univ`,
  `smul_mem_strictPrefNormalCone`, `add_mem_strictPrefNormalCone`,
  `convex_strictPrefNormalCone`, `strictPrefNormalCone_subset_prefNormalCone`.
- Proposition 3.6 (lines 425–447):
  `IsPreferenceRel.isConvexPreferenceRel_of_strictPrefNormalCone_nonempty`,
  `isConvexPreferenceRel_of_strictPrefNormalCone_nonempty_euclideanSpace`.
- Proposition 3.7 (, lines 450–462):
  - Item 1 (line 453):
    `IsLowerSemicontinuousRel.prefNormalCone_eq_strictPrefNormalCone_union_zero`,
    `IsLowerSemicontinuousRel.prefNormalCone_diff_zero_subset_strictPrefNormalCone`,
    `prefNormalCone_eq_strictPrefNormalCone_union_zero_euclideanSpace`.
  - Item 2 (line 454):
    `IsLowerSemicontinuousRel.strictPrefNormalCone_nonempty_of_isStrictConvex`,
    `IsLowerSemicontinuousRel.strictPrefNormalCone_diff_zero_nonempty_of_isStrictConvex`,
    `strictPrefNormalCone_nonempty_euclideanSpace`.
- Example 3.8 (lines 464–491): `example38Rel`, `strictUpperContourSet_example38Rel`,
  `not_isLowerSemicontinuousRel_example38Rel`, `prefNormalCone_example38Rel`,
  `strictPrefNormalCone_example38Rel`,
  `prefNormalCone_example38Rel_ne_strictPrefNormalCone_union_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_12329

open Order

open Set Topology
open scoped InnerProductSpace

/-! ### Maxima and maximal elements of a binary relation -/

section MaximaAndMaximalElements

variable {X : Type*}

/-- The set $\mathscr{M}_\succeq(S) = \{x \in S \mid \forall y \in S,\, R(x, y)\}$ of maxima of a
subset $S \subseteq X$ with respect to a binary relation $R$. -/
def prefMaximaSet (S : Set X) (R : X → X → Prop) : Set X :=
  {x : X | x ∈ S ∧ ∀ y ∈ S, R x y}

/-- Definitional equality expanding `prefMaximaSet`. -/
lemma prefMaximaSet_def (S : Set X) (R : X → X → Prop) :
    prefMaximaSet S R = {x : X | x ∈ S ∧ ∀ y ∈ S, R x y} := rfl

@[simp, grind =]
lemma mem_prefMaximaSet_iff {S : Set X} {R : X → X → Prop} {x : X} :
    x ∈ prefMaximaSet S R ↔ x ∈ S ∧ ∀ y ∈ S, R x y := Iff.rfl

@[simp]
lemma prefMaximaSet_empty (R : X → X → Prop) : prefMaximaSet (∅ : Set X) R = ∅ := by
  ext x
  simp only [mem_prefMaximaSet_iff, mem_empty_iff_false, false_and]

/-- Every maximum of $S$ belongs to $S$. -/
lemma prefMaximaSet_subset (S : Set X) (R : X → X → Prop) : prefMaximaSet S R ⊆ S :=
  fun _ hx ↦ (mem_prefMaximaSet_iff.mp hx).1

/-- The set $\mathscr{ME}_\succeq(S) = \{x \in S \mid \forall y \in S,\, \neg (y \succ_R x)\}$ of
maximal elements of a subset $S \subseteq X$ with respect to a binary relation $R$. -/
def prefMaximalSet (S : Set X) (R : X → X → Prop) : Set X :=
  {x : X | x ∈ S ∧ ∀ y ∈ S, ¬ StrictPart R y x}

/-- Definitional equality expanding `prefMaximalSet`. -/
lemma prefMaximalSet_def (S : Set X) (R : X → X → Prop) :
    prefMaximalSet S R = {x : X | x ∈ S ∧ ∀ y ∈ S, ¬ StrictPart R y x} := rfl

@[simp, grind =]
lemma mem_prefMaximalSet_iff {S : Set X} {R : X → X → Prop} {x : X} :
    x ∈ prefMaximalSet S R ↔ x ∈ S ∧ ∀ y ∈ S, ¬ StrictPart R y x := Iff.rfl

@[simp]
lemma prefMaximalSet_empty (R : X → X → Prop) : prefMaximalSet (∅ : Set X) R = ∅ := by
  ext x
  simp only [mem_prefMaximalSet_iff, mem_empty_iff_false, false_and]

/-- Every maximal element of $S$ belongs to $S$. -/
lemma prefMaximalSet_subset (S : Set X) (R : X → X → Prop) : prefMaximalSet S R ⊆ S :=
  fun _ hx ↦ (mem_prefMaximalSet_iff.mp hx).1

/-- On the whole space `Set.univ`, $x$ is a maximal element of $R$ if and only if its strict upper
contour set $U_R^s(x)$ is empty. -/
@[simp high, grind =]
theorem prefMaximalSet_univ_iff {R : X → X → Prop} {x : X} :
    x ∈ prefMaximalSet univ R ↔ strictUpperContourSet R x = ∅ := by
  simp only [mem_prefMaximalSet_iff, mem_univ, forall_const, true_and, eq_empty_iff_forall_notMem,
    mem_strictUpperContourSet_iff]

/-- Every maximum of $R$ on $S$ is a maximal element of $R$ on $S$:
$\mathscr{M}_\succeq(S) \subseteq \mathscr{ME}_\succeq(S)$. -/
theorem prefMaximaSet_subset_prefMaximalSet (S : Set X) (R : X → X → Prop) :
    prefMaximaSet S R ⊆ prefMaximalSet S R := by
  intro x hx
  rcases mem_prefMaximaSet_iff.mp hx with ⟨hxS, hmax⟩
  exact mem_prefMaximalSet_iff.mpr ⟨hxS, fun y hyS hstrict ↦
    (strictPart_iff.mp hstrict).2 (hmax y hyS)⟩

/-- If $R$ is complete on $S$, the sets of maxima and maximal elements on $S$ coincide:
$\mathscr{M}_\succeq(S) = \mathscr{ME}_\succeq(S)$. -/
theorem prefMaximaSet_eq_prefMaximalSet_of_complete {S : Set X} {R : X → X → Prop}
    (hcomp : ∀ x ∈ S, ∀ y ∈ S, R x y ∨ R y x) :
    prefMaximaSet S R = prefMaximalSet S R := by
  refine Subset.antisymm (prefMaximaSet_subset_prefMaximalSet S R) fun x hx ↦ ?_
  rcases mem_prefMaximalSet_iff.mp hx with ⟨hxS, hmax⟩
  refine mem_prefMaximaSet_iff.mpr ⟨hxS, fun y hyS ↦ ?_⟩
  rcases hcomp x hxS y hyS with hxy | hyx
  · exact hxy
  · by_contra hnot
    exact hmax y hyS (strictPart_iff.mpr ⟨hyx, hnot⟩)

/-- For a total binary relation $R$, the sets of maxima and maximal elements on any subset $S$
coincide: $\mathscr{M}_\succeq(S) = \mathscr{ME}_\succeq(S)$. -/
theorem prefMaximaSet_eq_prefMaximalSet (S : Set X) (R : X → X → Prop) [Std.Total R] :
    prefMaximaSet S R = prefMaximalSet S R :=
  prefMaximaSet_eq_prefMaximalSet_of_complete fun x _ y _ ↦ Std.Total.total x y

/-- Upper-contour intersection characterization of maxima:
$\mathscr{M}_\succeq(S) = \left(\bigcap_{x \in S} U_R(x)\right) \cap S$. -/
theorem prefMaximaSet_eq_biInter_inter (S : Set X) (R : X → X → Prop) :
    prefMaximaSet S R = (⋂ x ∈ S, upperContourSet R x) ∩ S := by
  ext z
  simp only [mem_prefMaximaSet_iff, mem_inter_iff, mem_iInter, mem_upperContourSet_iff, and_comm]

/-- Subset-restricted upper-contour intersection characterization of maxima:
$\mathscr{M}_\succeq(S) = \left(\bigcap_{x \in S} U_{R, S}(x)\right) \cap S$. -/
theorem prefMaximaSet_eq_biInter_upperContourSetOn_inter (S : Set X) (R : X → X → Prop) :
    prefMaximaSet S R = (⋂ x ∈ S, upperContourSetOn S R x) ∩ S := by
  ext z
  simp only [mem_prefMaximaSet_iff, mem_inter_iff, mem_iInter, mem_upperContourSetOn_iff]
  exact ⟨fun ⟨hzS, hz⟩ ↦ ⟨fun y hyS ↦ ⟨hzS, hz y hyS⟩, hzS⟩,
    fun ⟨hz, hzS⟩ ↦ ⟨hzS, fun y hyS ↦ (hz y hyS).2⟩⟩

/-- Strict-upper-contour disjointness characterization of maximal elements:
$\mathscr{ME}_\succeq(S) = \{x \in S \mid U_R^s(x) \cap S = \emptyset\}$. -/
theorem prefMaximalSet_eq_disjoint_strictUpperContourSet (S : Set X) (R : X → X → Prop) :
    prefMaximalSet S R = {x : X | x ∈ S ∧ strictUpperContourSet R x ∩ S = ∅} := by
  ext x
  simp only [mem_prefMaximalSet_iff, mem_ofPred_eq, eq_empty_iff_forall_notMem, mem_inter_iff,
    mem_strictUpperContourSet_iff]
  exact and_congr_right' ⟨fun h y ⟨hyx, hyS⟩ ↦ h y hyS hyx, fun h y hyS hyx ↦ h y ⟨hyx, hyS⟩⟩

/-- Subset-restricted strict-upper-contour characterization of maximal elements:
$\mathscr{ME}_\succeq(S) = \{x \in S \mid U_{R, S}^s(x) = \emptyset\}$. -/
theorem prefMaximalSet_eq_strictUpperContourSetOn_empty (S : Set X) (R : X → X → Prop) :
    prefMaximalSet S R = {x : X | x ∈ S ∧ strictUpperContourSetOn S R x = ∅} := by
  ext x
  simp only [mem_prefMaximalSet_iff, mem_ofPred_eq, eq_empty_iff_forall_notMem,
    mem_strictUpperContourSetOn_iff, not_and]

end MaximaAndMaximalElements

/-! ### Set-valued Stampacchia and Minty variational inequalities -/

section VariationalInequalities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The solution set $\mathrm{SVIP}(T, S)$ of the set-valued Stampacchia variational inequality
problem associated with $T : E \to \mathrm{Set}\, E$ and $S \subseteq E$, consisting of all
$x \in S$ for which there exists $x^* \in T(x)$ satisfying $\langle x^*, y - x \rangle \ge 0$ for
every $y \in S$. -/
def svipSolSet (T : E → Set E) (S : Set E) : Set E :=
  {x : E | x ∈ S ∧ ∃ xStar ∈ T x, ∀ y ∈ S, 0 ≤ ⟪xStar, y - x⟫_ℝ}

/-- Definitional equality expanding `svipSolSet`. -/
lemma svipSolSet_def (T : E → Set E) (S : Set E) :
    svipSolSet T S = {x : E | x ∈ S ∧ ∃ xStar ∈ T x, ∀ y ∈ S, 0 ≤ ⟪xStar, y - x⟫_ℝ} := rfl

@[simp, grind =]
lemma mem_svipSolSet_iff {T : E → Set E} {S : Set E} {x : E} :
    x ∈ svipSolSet T S ↔ x ∈ S ∧ ∃ xStar ∈ T x, ∀ y ∈ S, 0 ≤ ⟪xStar, y - x⟫_ℝ := Iff.rfl

@[simp]
lemma svipSolSet_empty (T : E → Set E) : svipSolSet T (∅ : Set E) = ∅ := by
  ext x
  simp only [mem_svipSolSet_iff, mem_empty_iff_false, false_and]

/-- Every Stampacchia variational inequality solution lies in the constraint set $S$. -/
lemma svipSolSet_subset (T : E → Set E) (S : Set E) : svipSolSet T S ⊆ S :=
  fun _ hx ↦ (mem_svipSolSet_iff.mp hx).1

/-- The solution set $\mathrm{MVIP}(T, S)$ of the set-valued Minty variational inequality problem
associated with $T : E \to \mathrm{Set}\, E$ and $S \subseteq E$, consisting of all $x \in S$ such
that $\langle y^*, x - y \rangle \le 0$ for every $y \in S$ and every $y^* \in T(y)$. -/
def mvipSolSet (T : E → Set E) (S : Set E) : Set E :=
  {x : E | x ∈ S ∧ ∀ y ∈ S, ∀ yStar ∈ T y, ⟪yStar, x - y⟫_ℝ ≤ 0}

/-- Definitional equality expanding `mvipSolSet`. -/
lemma mvipSolSet_def (T : E → Set E) (S : Set E) :
    mvipSolSet T S = {x : E | x ∈ S ∧ ∀ y ∈ S, ∀ yStar ∈ T y, ⟪yStar, x - y⟫_ℝ ≤ 0} := rfl

@[simp, grind =]
lemma mem_mvipSolSet_iff {T : E → Set E} {S : Set E} {x : E} :
    x ∈ mvipSolSet T S ↔ x ∈ S ∧ ∀ y ∈ S, ∀ yStar ∈ T y, ⟪yStar, x - y⟫_ℝ ≤ 0 := Iff.rfl

@[simp]
lemma mvipSolSet_empty (T : E → Set E) : mvipSolSet T (∅ : Set E) = ∅ := by
  ext x
  simp only [mem_mvipSolSet_iff, mem_empty_iff_false, false_and]

/-- Every Minty variational inequality solution lies in the constraint set $S$. -/
lemma mvipSolSet_subset (T : E → Set E) (S : Set E) : mvipSolSet T S ⊆ S :=
  fun _ hx ↦ (mem_mvipSolSet_iff.mp hx).1

end VariationalInequalities

/-! ### Unconstrained normal cone and preference normal cone correspondence -/

section NormalCones

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normal cone $\mathscr{N}_A(x) = \{x^* \in E \mid \forall y \in A,\,
\langle x^*, y - x \rangle \le 0\}$ of an arbitrary subset $A \subseteq E$ at $x \in E$ (equal to
`Set.univ` when $A = \emptyset$). -/
def setNormalCone (A : Set E) (x : E) : Set E :=
  {xStar : E | ∀ y ∈ A, ⟪xStar, y - x⟫_ℝ ≤ 0}

/-- Definitional equality expanding `setNormalCone`. -/
lemma setNormalCone_def (A : Set E) (x : E) :
    setNormalCone A x = {xStar : E | ∀ y ∈ A, ⟪xStar, y - x⟫_ℝ ≤ 0} := rfl

@[simp, grind =]
lemma mem_setNormalCone_iff {A : Set E} {x xStar : E} :
    xStar ∈ setNormalCone A x ↔ ∀ y ∈ A, ⟪xStar, y - x⟫_ℝ ≤ 0 := Iff.rfl

@[simp]
lemma setNormalCone_empty (x : E) : setNormalCone (∅ : Set E) x = univ := by
  ext xStar
  simp only [mem_setNormalCone_iff, mem_empty_iff_false, IsEmpty.forall_iff, implies_true,
    mem_univ]

/-- Piecewise representation of `setNormalCone` separating the non-empty
and empty cases. -/
theorem setNormalCone_eq_ite (A : Set E) (x : E) :
    setNormalCone A x =
      by classical exact if A.Nonempty then {xStar : E | ∀ y ∈ A, ⟪xStar, y - x⟫_ℝ ≤ 0}
        else univ := by
  classical
  split_ifs with hA
  · rfl
  · rw [not_nonempty_iff_eq_empty.mp hA, setNormalCone_empty]

@[simp]
lemma setNormalCone_singleton_self (x : E) : setNormalCone {x} x = univ := by
  ext xStar
  simp only [mem_setNormalCone_iff, mem_singleton_iff, forall_eq, sub_self, inner_zero_right,
    le_rfl, mem_univ]

/-- Removing the basepoint $x$ from $A$ leaves the normal cone $\mathscr{N}_A(x)$ unchanged, so
$\mathscr{N}_A(x)$ coincides with the polar cone of $(A \setminus \{x\}) - x$. -/
theorem setNormalCone_sdiff_singleton_self (A : Set E) (x : E) :
    setNormalCone (A \ {x}) x = setNormalCone A x := by
  ext xStar
  simp only [mem_setNormalCone_iff, mem_sdiff, mem_singleton_iff]
  refine ⟨fun h y hy ↦ ?_, fun h y ⟨hy, _⟩ ↦ h y hy⟩
  rcases eq_or_ne y x with rfl | hne
  · simp only [sub_self, inner_zero_right, le_rfl]
  · exact h y ⟨hy, hne⟩

/-- Antitonicity of `setNormalCone` in the set argument. -/
@[gcongr]
lemma setNormalCone_anti {A B : Set E} (hAB : A ⊆ B) (x : E) :
    setNormalCone B x ⊆ setNormalCone A x :=
  fun _ hx y hy ↦ hx y (hAB hy)

/-- Zero always belongs to the normal cone $\mathscr{N}_A(x)$. -/
lemma zero_mem_setNormalCone (A : Set E) (x : E) : (0 : E) ∈ setNormalCone A x := by
  simp only [mem_setNormalCone_iff, inner_zero_left, le_rfl, implies_true]

/-- The normal cone $\mathscr{N}_A(x)$ is always non-empty since it contains $0$. -/
theorem setNormalCone_nonempty (A : Set E) (x : E) : (setNormalCone A x).Nonempty :=
  ⟨0, zero_mem_setNormalCone A x⟩

/-- The normal cone $\mathscr{N}_A(x)$ is closed in $E$. -/
theorem isClosed_setNormalCone (A : Set E) (x : E) : IsClosed (setNormalCone A x) := by
  have heq : setNormalCone A x = ⋂ y ∈ A, {xStar : E | ⟪xStar, y - x⟫_ℝ ≤ 0} := by
    ext xStar
    simp only [mem_setNormalCone_iff, mem_iInter, mem_ofPred_eq]
  rw [heq]
  exact isClosed_biInter fun y _ ↦
    isClosed_le (Continuous.inner (𝕜 := ℝ) continuous_id' continuous_const) continuous_const

/-- The normal cone $\mathscr{N}_A(x)$ is closed under addition. -/
theorem add_mem_setNormalCone {A : Set E} {x xStar yStar : E}
    (hx : xStar ∈ setNormalCone A x) (hy : yStar ∈ setNormalCone A x) :
    xStar + yStar ∈ setNormalCone A x := by
  refine mem_setNormalCone_iff.mpr fun y hyA ↦ ?_
  rw [inner_add_left]
  exact add_nonpos (mem_setNormalCone_iff.mp hx y hyA) (mem_setNormalCone_iff.mp hy y hyA)

/-- The normal cone $\mathscr{N}_A(x)$ is closed under non-negative scalar multiplication. -/
theorem smul_mem_setNormalCone {A : Set E} {x xStar : E} {c : ℝ} (hc : 0 ≤ c)
    (hx : xStar ∈ setNormalCone A x) :
    c • xStar ∈ setNormalCone A x := by
  refine mem_setNormalCone_iff.mpr fun y hyA ↦ ?_
  rw [real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hc (mem_setNormalCone_iff.mp hx y hyA)

/-- The normal cone $\mathscr{N}_A(x)$ is convex over $\mathbb{R}$. -/
theorem convex_setNormalCone (A : Set E) (x : E) : Convex ℝ (setNormalCone A x) :=
  fun _ hx _ hy _ _ ha hb _ ↦
    add_mem_setNormalCone (smul_mem_setNormalCone ha hx) (smul_mem_setNormalCone hb hy)

/-- The preference normal cone correspondence $N(x) := \mathscr{N}_{U_R^s(x)}(x)$ associated with a
binary relation $R$ on a real inner product space $E$. -/
def prefNormalCone (R : E → E → Prop) (x : E) : Set E :=
  setNormalCone (strictUpperContourSet R x) x

/-- Definitional equality expanding `prefNormalCone`. -/
lemma prefNormalCone_def (R : E → E → Prop) (x : E) :
    prefNormalCone R x = setNormalCone (strictUpperContourSet R x) x := rfl

@[simp, grind =]
lemma mem_prefNormalCone_iff {R : E → E → Prop} {x xStar : E} :
    xStar ∈ prefNormalCone R x ↔ ∀ y ∈ strictUpperContourSet R x, ⟪xStar, y - x⟫_ℝ ≤ 0 :=
  Iff.rfl

/-- Whenever the strict upper contour set at $x$ is empty, $N(x) = E$. -/
theorem prefNormalCone_of_strictUpperContourSet_eq_empty {R : E → E → Prop} {x : E}
    (h : strictUpperContourSet R x = ∅) :
    prefNormalCone R x = univ := by
  rw [prefNormalCone_def, h, setNormalCone_empty]

/-- At any global maximal element $x \in \mathscr{ME}_\succeq(E)$, the preference normal cone is
the whole space: $N(x) = E$. -/
theorem prefNormalCone_of_mem_prefMaximalSet_univ {R : E → E → Prop} {x : E}
    (hx : x ∈ prefMaximalSet univ R) :
    prefNormalCone R x = univ :=
  prefNormalCone_of_strictUpperContourSet_eq_empty (prefMaximalSet_univ_iff.mp hx)

/-- Zero always belongs to the preference normal cone $N(x)$. -/
lemma zero_mem_prefNormalCone (R : E → E → Prop) (x : E) : (0 : E) ∈ prefNormalCone R x :=
  zero_mem_setNormalCone _ x

/-- The preference normal cone $N(x)$ is always non-empty. -/
theorem prefNormalCone_nonempty (R : E → E → Prop) (x : E) : (prefNormalCone R x).Nonempty :=
  setNormalCone_nonempty _ x

/-- The preference normal cone $N(x)$ is closed in $E$. -/
theorem isClosed_prefNormalCone (R : E → E → Prop) (x : E) : IsClosed (prefNormalCone R x) :=
  isClosed_setNormalCone _ x

/-- The preference normal cone $N(x)$ is closed under addition. -/
theorem add_mem_prefNormalCone {R : E → E → Prop} {x xStar yStar : E}
    (hx : xStar ∈ prefNormalCone R x) (hy : yStar ∈ prefNormalCone R x) :
    xStar + yStar ∈ prefNormalCone R x :=
  add_mem_setNormalCone hx hy

/-- The preference normal cone $N(x)$ is closed under non-negative scalar multiplication. -/
theorem smul_mem_prefNormalCone {R : E → E → Prop} {x xStar : E} {c : ℝ} (hc : 0 ≤ c)
    (hx : xStar ∈ prefNormalCone R x) :
    c • xStar ∈ prefNormalCone R x :=
  smul_mem_setNormalCone hc hx

/-- The preference normal cone $N(x)$ is convex over $\mathbb{R}$. -/
theorem convex_prefNormalCone (R : E → E → Prop) (x : E) : Convex ℝ (prefNormalCone R x) :=
  convex_setNormalCone _ x

/-- For a complete binary relation $R$ on $E$, $x^* \in N(x)$ holds if and only if every $y \in E$
satisfying $\langle x^*, y - x \rangle > 0$ satisfies $R(x, y)$. -/
theorem mem_prefNormalCone_iff_forall_pos_inner_imp_of_complete {R : E → E → Prop}
    (hcomp : ∀ x y : E, R x y ∨ R y x) {x xStar : E} :
    xStar ∈ prefNormalCone R x ↔ ∀ y : E, 0 < ⟪xStar, y - x⟫_ℝ → R x y := by
  rw [mem_prefNormalCone_iff]
  refine ⟨fun hx y hpos ↦ ?_, fun h y hy ↦ ?_⟩
  · rcases hcomp x y with hxy | hyx
    · exact hxy
    · by_contra hnot
      have hle := hx y (mem_strictUpperContourSet_iff.mpr (strictPart_iff.mpr ⟨hyx, hnot⟩))
      linarith
  · by_contra hnot
    have hxy := h y (not_le.mp hnot)
    exact (strictPart_iff.mp (mem_strictUpperContourSet_iff.mp hy)).2 hxy

/-- Typeclass form of
`mem_prefNormalCone_iff_forall_pos_inner_imp_of_complete` for a total
binary relation `[Std.Total R]`. -/
theorem mem_prefNormalCone_iff_forall_pos_inner_imp {R : E → E → Prop} [Std.Total R]
    {x xStar : E} :
    xStar ∈ prefNormalCone R x ↔ ∀ y : E, 0 < ⟪xStar, y - x⟫_ℝ → R x y :=
  mem_prefNormalCone_iff_forall_pos_inner_imp_of_complete Std.Total.total

end NormalCones

/-! ### Explicit normal cone calculation on $\mathbb{R}$ and planar subspace counterexample -/

section Example32AndRemark33

/-- The binary relation on $\mathbb{R}$ defined by $x \succeq y \iff y = x \vee y = 1$. -/
def example32Rel (x y : ℝ) : Prop := y = x ∨ y = 1

/-- Definitional equality expanding `example32Rel`. -/
lemma example32Rel_def (x y : ℝ) : example32Rel x y = (y = x ∨ y = 1) := rfl

@[simp, grind =]
lemma example32Rel_iff {x y : ℝ} : example32Rel x y ↔ y = x ∨ y = 1 := Iff.rfl

/-- For `example32Rel`, the strict upper contour set $U^s(x)$ equals
$\mathbb{R} \setminus
\{1\}$ at $x = 1$ and $\emptyset$ for $x \ne 1$. -/
theorem strictUpperContourSet_example32Rel (x : ℝ) :
    strictUpperContourSet example32Rel x = if x = 1 then ({1} : Set ℝ)ᶜ else ∅ := by
  split_ifs with hx
  · subst hx
    ext y
    simp only [mem_strictUpperContourSet_iff, strictPart_iff, example32Rel_iff, or_true, true_and,
      or_self, mem_compl_iff, mem_singleton_iff]
  · ext y
    simp only [mem_strictUpperContourSet_iff, strictPart_iff, example32Rel_iff, hx, or_false,
      mem_empty_iff_false, iff_false]
    rintro ⟨rfl, hnot⟩
    exact hnot (Or.inl rfl)

/-- For `example32Rel`, the preference normal cone $N(x)$ equals $\{0\}$
at $x = 1$ and
$\mathbb{R}$ (`Set.univ`) for $x \ne 1$. -/
theorem prefNormalCone_example32Rel (x : ℝ) :
    prefNormalCone example32Rel x = if x = 1 then {0} else univ := by
  rw [prefNormalCone_def, strictUpperContourSet_example32Rel]
  split_ifs with hx
  · subst hx
    ext xStar
    simp only [mem_setNormalCone_iff, mem_compl_iff, mem_singleton_iff, RCLike.inner_apply,
      conj_trivial]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have h2 := h 2 (by norm_num)
      have h0 := h 0 (by norm_num)
      linarith
    · rintro rfl y _
      simp only [mul_zero, le_rfl]
  · exact setNormalCone_empty x

/-- The subset-restricted preference normal cone correspondence
$M_1(x) := \mathscr{N}_{U_{R, S}^s(x)}(x)$ associated with $R$ on $S \subseteq E$. -/
def milasiConeOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) (R : E → E → Prop) (x : E) : Set E :=
  setNormalCone (strictUpperContourSetOn S R x) x

/-- Definitional equality expanding `milasiConeOn`. -/
lemma milasiConeOn_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) (R : E → E → Prop) (x : E) :
    milasiConeOn S R x = setNormalCone (strictUpperContourSetOn S R x) x := rfl

@[simp, grind =]
lemma mem_milasiConeOn_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {R : E → E → Prop} {x xStar : E} :
    xStar ∈ milasiConeOn S R x ↔ ∀ y ∈ strictUpperContourSetOn S R x, ⟪xStar, y - x⟫_ℝ ≤ 0 :=
  Iff.rfl

@[simp]
lemma milasiConeOn_univ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E → E → Prop) (x : E) :
    milasiConeOn univ R x = prefNormalCone R x := by
  rw [milasiConeOn_def, strictUpperContourSetOn_univ, prefNormalCone_def]

private lemma inner_fin_two (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The horizontal axis $X = \mathbb{R} \times \{0\} \subseteq \mathbb{R}^2$. -/
def milasiSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 = 0}

/-- Definitional equality expanding `milasiSet`. -/
lemma milasiSet_def : milasiSet = {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} := rfl

@[simp, grind =]
lemma mem_milasiSet_iff {p : EuclideanSpace ℝ (Fin 2)} : p ∈ milasiSet ↔ p 1 = 0 := Iff.rfl

/-- The coordinatewise preference relation $(x, 0) \succeq (y, 0) \iff x \ge y$ supported on
$X = \mathbb{R} \times \{0\} \subseteq \mathbb{R}^2$. -/
def milasiRel (p q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p ∈ milasiSet ∧ q ∈ milasiSet ∧ q 0 ≤ p 0

/-- Definitional equality expanding `milasiRel`. -/
lemma milasiRel_def (p q : EuclideanSpace ℝ (Fin 2)) :
    milasiRel p q = (p ∈ milasiSet ∧ q ∈ milasiSet ∧ q 0 ≤ p 0) := rfl

@[simp, grind =]
lemma milasiRel_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    milasiRel p q ↔ p ∈ milasiSet ∧ q ∈ milasiSet ∧ q 0 ≤ p 0 := Iff.rfl

/-- `milasiRel` is continuous on `milasiSet`
($\mathbb{R} \times \{0\}$). -/
theorem isContinuousRelOn_milasiRel : IsContinuousRelOn milasiSet milasiRel := by
  let c : milasiSet → ℝ := fun p ↦ p.1 0
  have hc : Continuous c := (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  rw [isContinuousRelOn_iff, isUpperSemicontinuousRelOn_iff, isLowerSemicontinuousRelOn_iff,
    isUpperSemicontinuousRel_iff, isLowerSemicontinuousRel_iff]
  refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
  · have heq : strictLowerContourSet (InvImage milasiRel (Subtype.val : milasiSet → _)) p =
        c ⁻¹' Iio (c p) := by
      ext q
      simp only [mem_strictLowerContourSet_iff, strictPart_iff, InvImage, milasiRel_iff, p.2, q.2,
        true_and, not_le, mem_preimage, mem_Iio, c]
      exact ⟨fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ ⟨hlt.le, hlt⟩⟩
    exact heq ▸ isOpen_Iio.preimage hc
  · have heq : strictUpperContourSet (InvImage milasiRel (Subtype.val : milasiSet → _)) p =
        c ⁻¹' Ioi (c p) := by
      ext q
      simp only [mem_strictUpperContourSet_iff, strictPart_iff, InvImage, milasiRel_iff, p.2, q.2,
        true_and, not_le, mem_preimage, mem_Ioi, c]
      exact ⟨fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ ⟨hlt.le, hlt⟩⟩
    exact heq ▸ isOpen_Ioi.preimage hc

/-- For $(x, 0) \in X = \mathbb{R} \times \{0\}$, the restricted strict upper contour set of
`milasiRel` is $(x, +\infty) \times \{0\}$. -/
theorem strictUpperContourSetOn_milasiRel (x : ℝ) :
    strictUpperContourSetOn milasiSet milasiRel !₂[x, 0] =
      {q : EuclideanSpace ℝ (Fin 2) | x < q 0 ∧ q 1 = 0} := by
  ext q
  simp only [mem_strictUpperContourSetOn_iff, strictPart_iff, milasiRel_iff, mem_milasiSet_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, true_and, mem_ofPred_eq]
  refine ⟨fun ⟨hq1, ⟨_, hle⟩, hnot⟩ ↦ ⟨lt_of_le_of_ne hle fun h ↦ hnot ⟨hq1, h.ge⟩, hq1⟩,
    fun ⟨hlt, hq1⟩ ↦ ⟨hq1, ⟨hq1, hlt.le⟩, fun ⟨_, hle⟩ ↦ (not_le_of_gt hlt) hle⟩⟩

/-- `milasiRel` is strictly-contour convex ($\text{convex}^s$) on
`milasiSet`. -/
theorem isStrictConvexPreferenceRelOn_milasiRel :
    IsStrictConvexPreferenceRelOn milasiSet milasiRel := by
  rw [isStrictConvexPreferenceRelOn_iff]
  intro p hp
  have hp_eq : p = !₂[p 0, 0] := by
    ext i
    fin_cases i
    · rfl
    · exact mem_milasiSet_iff.mp hp
  rw [hp_eq, strictUpperContourSetOn_milasiRel]
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  rcases hq₁ with ⟨hq₁0, hq₁1⟩
  rcases hq₂ with ⟨hq₂0, hq₂1⟩
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, by simp [hq₁1, hq₂1]⟩
  calc
    p 0 = (a + b) * p 0 := by rw [hab, one_mul]
    _ = a * p 0 + b * p 0 := add_mul a b (p 0)
    _ < a * q₁ 0 + b * q₂ 0 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢
        subst hab
        simpa using hq₂0
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hq₁0 ha_pos)
          (mul_le_mul_of_nonneg_left hq₂0.le hb)

/-- `milasiRel` has no maximal elements (is non-satiated) on
`milasiSet`. -/
theorem prefMaximalSet_milasiRel : prefMaximalSet milasiSet milasiRel = ∅ := by
  ext p
  simp only [mem_prefMaximalSet_iff, mem_empty_iff_false, iff_false, not_and, not_forall, not_not]
  intro hp
  refine ⟨!₂[p 0 + 1, 0], rfl, strictPart_iff.mpr ⟨?_, ?_⟩⟩
  · exact milasiRel_iff.mpr ⟨rfl, hp, by change p 0 ≤ p 0 + 1; linarith⟩
  · intro h
    have hle := (milasiRel_iff.mp h).2.2
    change p 0 + 1 ≤ p 0 at hle
    linarith

/-- For $(x, 0) \in \mathbb{R} \times \{0\}$, the restricted normal cone $M_1(x, 0)$ equals the
closed left half-plane $\{(x^*, y^*) \in \mathbb{R}^2 \mid x^* \le 0\}$. -/
theorem milasiConeOn_milasiRel (x : ℝ) :
    milasiConeOn milasiSet milasiRel !₂[x, 0] =
      {v : EuclideanSpace ℝ (Fin 2) | v 0 ≤ 0} := by
  rw [milasiConeOn_def, strictUpperContourSetOn_milasiRel]
  ext v
  simp only [mem_setNormalCone_iff, mem_ofPred_eq]
  constructor
  · intro hv
    have htest := hv !₂[x + 1, 0] ⟨by change x < x + 1; linarith, rfl⟩
    rw [inner_fin_two] at htest
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at htest
    linarith
  · intro hv0 q ⟨hq0, hq1⟩
    rw [inner_fin_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hq1, sub_zero, mul_zero, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hv0 (sub_nonneg.mpr hq0.le)

/-- Counterexample on $X = \mathbb{R} \times \{0\} \subseteq \mathbb{R}^2$: although
`milasiRel` is continuous, $\text{convex}^s$, and has no maximal
elements on $X$, the nonzero
normal vector $(0, 1) \in M_1(x, 0) \setminus \{0\}$ satisfies
$\langle (0, 1), q - (x, 0) \rangle = 0$ for every $q \in U_{R, X}^s(x, 0)$. -/
theorem exists_mem_milasiConeOn_diff_zero_inner_eq_zero (x : ℝ) :
    !₂[(0 : ℝ), 1] ∈ milasiConeOn milasiSet milasiRel !₂[x, 0] \ {0} ∧
      ∀ q ∈ strictUpperContourSetOn milasiSet milasiRel !₂[x, 0],
        ⟪(!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)), q - !₂[x, 0]⟫_ℝ = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [milasiConeOn_milasiRel, mem_ofPred_eq]
    exact le_rfl
  · intro h0
    have h1 : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
    change (1 : ℝ) = 0 at h1
    norm_num at h1
  · intro q hq
    rw [strictUpperContourSetOn_milasiRel] at hq
    rw [inner_fin_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hq.2, zero_mul, sub_self, mul_zero, add_zero]

end Example32AndRemark33

/-! ### Non-triviality and closedness of the preference normal cone -/

section NonemptinessAndClosedness

/-- In a nontrivial finite-dimensional real inner product space $E$, if $A \subseteq E$ is convex
and $x \notin \mathrm{int}(A)$, then $\mathscr{N}_A(x) \setminus \{0\}$ is non-empty. -/
theorem setNormalCone_diff_zero_nonempty_of_convex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {A : Set E} {x : E}
    (hA : Convex ℝ A) (hx : x ∉ interior A) :
    (setNormalCone A x \ {0}).Nonempty := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact ⟨v, by simp, hv⟩
  · by_cases hspan : affineSpan ℝ A = ⊤
    · have hint : (interior A).Nonempty := hA.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
      obtain ⟨f, hf0, hf⟩ := _root_.geometric_hahn_banach_of_nonempty_interior_point hA hx hint
      let xStar : E := (InnerProductSpace.toDual ℝ E).symm f
      have hx0 : xStar ≠ 0 := by simpa [xStar] using hf0
      refine ⟨xStar, mem_setNormalCone_iff.mpr fun y hy ↦ ?_, hx0⟩
      rw [InnerProductSpace.toDual_symm_apply, map_sub, sub_nonpos]
      exact hf y hy
    · have hdir : (affineSpan ℝ A).direction ≠ ⊤ := by
        intro htop
        apply hspan
        rw [eq_top_iff]
        intro z _
        have hz : z -ᵥ y₀ ∈ (affineSpan ℝ A).direction := by
          rw [htop]
          trivial
        simpa only [vsub_vadd] using
          AffineSubspace.vadd_mem_of_mem_direction hz (subset_affineSpan ℝ A hy₀)
      have horth_ne : (affineSpan ℝ A).directionᗮ ≠ ⊥ :=
        mt Submodule.orthogonal_eq_bot_iff.mp hdir
      rw [Submodule.ne_bot_iff] at horth_ne
      obtain ⟨v, hv, hv0⟩ := horth_ne
      have hconst : ∀ y ∈ A, ⟪v, y - x⟫_ℝ = ⟪v, y₀ - x⟫_ℝ := by
        intro y hy
        have hy_dir : y - y₀ ∈ (affineSpan ℝ A).direction :=
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ A hy) (subset_affineSpan ℝ A hy₀)
        have horth : ⟪v, y - y₀⟫_ℝ = 0 := (Submodule.mem_orthogonal' _ v).mp hv _ hy_dir
        have hdecomp : y - x = (y - y₀) + (y₀ - x) := (sub_add_sub_cancel y y₀ x).symm
        rw [hdecomp, inner_add_right, horth, zero_add]
      rcases le_or_gt ⟪v, y₀ - x⟫_ℝ 0 with hle | hgt
      · refine ⟨v, mem_setNormalCone_iff.mpr fun y hy ↦ ?_, hv0⟩
        rw [hconst y hy]
        exact hle
      · refine ⟨-v, mem_setNormalCone_iff.mpr fun y hy ↦ ?_, neg_ne_zero.mpr hv0⟩
        rw [inner_neg_left, hconst y hy]
        linarith

/-- In a nontrivial finite-dimensional real inner product space $E$, if the strict upper contour
set $U_R^s(x)$ is convex, then $N(x) \setminus \{0\} \ne \emptyset$. -/
theorem prefNormalCone_diff_zero_nonempty_of_convex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {R : E → E → Prop} {x : E}
    (hconv : Convex ℝ (strictUpperContourSet R x)) :
    (prefNormalCone R x \ {0}).Nonempty := by
  have hx_not_mem : x ∉ strictUpperContourSet R x := by
    rw [mem_strictUpperContourSet_iff, strictPart_iff]
    exact fun ⟨hxx, hnot⟩ ↦ hnot hxx
  exact setNormalCone_diff_zero_nonempty_of_convex hconv
    (fun hx_int ↦ hx_not_mem (interior_subset hx_int))

/-- Specialization of `prefNormalCone_diff_zero_nonempty_of_convex` to
$\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`) for $n \ge 1$. -/
theorem prefNormalCone_diff_zero_nonempty_euclideanSpace
    {n : ℕ} [NeZero n] {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop}
    {x : EuclideanSpace ℝ (Fin n)} (hconv : Convex ℝ (strictUpperContourSet R x)) :
    (prefNormalCone R x \ {0}).Nonempty :=
  prefNormalCone_diff_zero_nonempty_of_convex hconv

/-- If a binary relation $R$ on a real inner product space $E$ is upper semicontinuous, then its
preference normal cone correspondence $N$ has closed graph in $E \times E$. -/
theorem IsUpperSemicontinuousRel.isClosedRelGraph_prefNormalCone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : E → E → Prop} (hR : IsUpperSemicontinuousRel R) :
    IsClosedRelGraph (prefNormalCone R) := by
  rw [isClosedRelGraph_iff]
  have heq : {p : E × E | p.2 ∈ prefNormalCone R p.1} =
      ⋂ y : E, ({p : E × E | p.1 ∉ strictLowerContourSet R y} ∪
        {p : E × E | ⟪p.2, y - p.1⟫_ℝ ≤ 0}) := by
    ext ⟨x, xStar⟩
    simp only [mem_ofPred_eq, mem_prefNormalCone_iff, mem_strictUpperContourSet_iff, mem_iInter,
      mem_union, mem_strictLowerContourSet_iff, imp_iff_not_or]
  rw [heq]
  refine isClosed_iInter fun y ↦ IsClosed.union ?_ ?_
  · exact ((isUpperSemicontinuousRel_iff.mp hR y).preimage continuous_fst).isClosed_compl
  · exact isClosed_le
      (Continuous.inner (𝕜 := ℝ) continuous_snd (continuous_const.sub continuous_fst))
      continuous_const

/-- Specialization of
`IsUpperSemicontinuousRel.isClosedRelGraph_prefNormalCone` to
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). -/
theorem isClosedRelGraph_prefNormalCone_euclideanSpace
    {n : ℕ} {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop}
    (hR : IsUpperSemicontinuousRel R) :
    IsClosedRelGraph (prefNormalCone R) :=
  hR.isClosedRelGraph_prefNormalCone

end NonemptinessAndClosedness

/-! ### Strict preference normal cone $N^*(x)$ and its relationship with $N(x)$ -/

section StrictPrefNormalCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The strict preference normal cone correspondence
$N^*(x) = \{x^* \in E \mid \forall y \in U_R^s(x),\, \langle x^*, y - x \rangle < 0\}$ associated
with a binary relation $R$ on $E$ (equal to `Set.univ` when $x \in \mathscr{ME}_\succeq(E)$). -/
def strictPrefNormalCone (R : E → E → Prop) (x : E) : Set E :=
  {xStar : E | ∀ y ∈ strictUpperContourSet R x, ⟪xStar, y - x⟫_ℝ < 0}

/-- Definitional equality expanding `strictPrefNormalCone`. -/
lemma strictPrefNormalCone_def (R : E → E → Prop) (x : E) :
    strictPrefNormalCone R x =
      {xStar : E | ∀ y ∈ strictUpperContourSet R x, ⟪xStar, y - x⟫_ℝ < 0} := rfl

@[simp, grind =]
lemma mem_strictPrefNormalCone_iff {R : E → E → Prop} {x xStar : E} :
    xStar ∈ strictPrefNormalCone R x ↔
      ∀ y ∈ strictUpperContourSet R x, ⟪xStar, y - x⟫_ℝ < 0 := Iff.rfl

/-- Whenever the strict upper contour set at $x$ is empty, $N^*(x) = E$. -/
theorem strictPrefNormalCone_of_strictUpperContourSet_eq_empty {R : E → E → Prop} {x : E}
    (h : strictUpperContourSet R x = ∅) :
    strictPrefNormalCone R x = univ := by
  ext xStar
  simp only [mem_strictPrefNormalCone_iff, h, mem_empty_iff_false, IsEmpty.forall_iff,
    implies_true, mem_univ]

/-- At any global maximal element $x \in \mathscr{ME}_\succeq(E)$, $N^*(x) = E$. -/
theorem strictPrefNormalCone_of_mem_prefMaximalSet_univ {R : E → E → Prop} {x : E}
    (hx : x ∈ prefMaximalSet univ R) :
    strictPrefNormalCone R x = univ :=
  strictPrefNormalCone_of_strictUpperContourSet_eq_empty (prefMaximalSet_univ_iff.mp hx)

/-- Piecewise representation of `strictPrefNormalCone` separating $x
\notin
\mathscr{ME}_\succeq(E)$ and $x \in \mathscr{ME}_\succeq(E)$. -/
theorem strictPrefNormalCone_eq_ite (R : E → E → Prop) (x : E) :
    strictPrefNormalCone R x =
      by classical exact if x ∈ prefMaximalSet univ R then univ
        else {xStar : E | ∀ y ∈ strictUpperContourSet R x, ⟪xStar, y - x⟫_ℝ < 0} := by
  classical
  split_ifs with hx
  · exact strictPrefNormalCone_of_mem_prefMaximalSet_univ hx
  · rfl

/-- Zero belongs to $N^*(x)$ if and only if $x \in \mathscr{ME}_\succeq(E)$. -/
theorem zero_mem_strictPrefNormalCone_iff {R : E → E → Prop} {x : E} :
    (0 : E) ∈ strictPrefNormalCone R x ↔ x ∈ prefMaximalSet univ R := by
  simp only [mem_strictPrefNormalCone_iff, inner_zero_left, lt_irrefl, imp_false,
    prefMaximalSet_univ_iff, eq_empty_iff_forall_notMem]

/-- Positive conic scaling of $N^*(x)$: if $c > 0$ and $x^* \in N^*(x)$, then
$c \cdot x^* \in N^*(x)$. -/
theorem smul_mem_strictPrefNormalCone {R : E → E → Prop} {x xStar : E} {c : ℝ} (hc : 0 < c)
    (hx : xStar ∈ strictPrefNormalCone R x) :
    c • xStar ∈ strictPrefNormalCone R x := by
  refine mem_strictPrefNormalCone_iff.mpr fun y hy ↦ ?_
  rw [real_inner_smul_left]
  exact mul_neg_of_pos_of_neg hc (mem_strictPrefNormalCone_iff.mp hx y hy)

/-- Closure of $N^*(x)$ under addition. -/
theorem add_mem_strictPrefNormalCone {R : E → E → Prop} {x xStar yStar : E}
    (hx : xStar ∈ strictPrefNormalCone R x) (hy : yStar ∈ strictPrefNormalCone R x) :
    xStar + yStar ∈ strictPrefNormalCone R x := by
  refine mem_strictPrefNormalCone_iff.mpr fun y hyU ↦ ?_
  rw [inner_add_left]
  exact add_neg (mem_strictPrefNormalCone_iff.mp hx y hyU)
    (mem_strictPrefNormalCone_iff.mp hy y hyU)

/-- Convexity of the strict preference normal cone $N^*(x)$ over $\mathbb{R}$. -/
theorem convex_strictPrefNormalCone (R : E → E → Prop) (x : E) :
    Convex ℝ (strictPrefNormalCone R x) := by
  intro xStar hx yStar hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa using hy
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [add_zero] at hab
      subst hab
      simpa using hx
    · exact add_mem_strictPrefNormalCone (smul_mem_strictPrefNormalCone ha_pos hx)
        (smul_mem_strictPrefNormalCone hb_pos hy)

/-- Inclusion $N^*(x) \subseteq N(x)$ for every $x \in E$. -/
theorem strictPrefNormalCone_subset_prefNormalCone (R : E → E → Prop) (x : E) :
    strictPrefNormalCone R x ⊆ prefNormalCone R x :=
  fun _ hx y hy ↦ (mem_strictPrefNormalCone_iff.mp hx y hy).le

/-- If $R$ is a rational preference relation on a real inner product space $E$ and $N^*(x)$ is
non-empty for every $x \in E$, then $R$ is convex (`IsConvexPreferenceRel R`). -/
theorem IsPreferenceRel.isConvexPreferenceRel_of_strictPrefNormalCone_nonempty
    {R : E → E → Prop} (hR : IsPreferenceRel R)
    (hne : ∀ x : E, (strictPrefNormalCone R x).Nonempty) :
    IsConvexPreferenceRel R := by
  rw [isConvexPreferenceRel_iff]
  intro x
  let yStar : E → E := fun y ↦ (hne y).some
  have hyStar : ∀ y : E, yStar y ∈ strictPrefNormalCone R y := fun y ↦ (hne y).some_mem
  have hU_eq : upperContourSet R x =
      ⋂ y ∉ upperContourSet R x, {z : E | ⟪yStar y, z - y⟫_ℝ < 0} := by
    ext z
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun hzx y hy_not ↦ ?_, fun hz ↦ ?_⟩
    · have hxy : StrictPart R x y :=
        hR.strictPart_iff_not.mpr (fun hyx ↦ hy_not (mem_upperContourSet_iff.mpr hyx))
      have hzy : StrictPart R z y :=
        hR.strictPart_of_rel_of_strictPart (mem_upperContourSet_iff.mp hzx) hxy
      exact mem_strictPrefNormalCone_iff.mp (hyStar y) z (mem_strictUpperContourSet_iff.mpr hzy)
    · by_contra hz_not
      have hlt := hz z hz_not
      simp only [sub_self, inner_zero_right, lt_irrefl] at hlt
  rw [hU_eq]
  refine convex_iInter fun y ↦ convex_iInter fun _ ↦ ?_
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [mem_ofPred_eq] at hz₁ hz₂ ⊢
  have hcomb : a • z₁ + b • z₂ - y = a • (z₁ - y) + b • (z₂ - y) := by
    calc
      a • z₁ + b • z₂ - y = a • z₁ + b • z₂ - (a + b) • y := by rw [hab, one_smul]
      _ = a • (z₁ - y) + b • (z₂ - y) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa using hz₂
  · exact add_lt_of_lt_of_nonpos (mul_neg_of_pos_of_neg ha_pos hz₁)
      (mul_nonpos_of_nonneg_of_nonpos hb hz₂.le)

/-- Specialization of `IsPreferenceRel.isConvexPreferenceRel_of_strictPrefNormalCone_nonempty`
to $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). -/
theorem isConvexPreferenceRel_of_strictPrefNormalCone_nonempty_euclideanSpace
    {n : ℕ} {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop}
    (hR : IsPreferenceRel R) (hne : ∀ x, (strictPrefNormalCone R x).Nonempty) :
    IsConvexPreferenceRel R :=
  IsPreferenceRel.isConvexPreferenceRel_of_strictPrefNormalCone_nonempty hR hne

/-- For any lower semicontinuous binary relation $R$ on a real inner product space $E$,
$N(x) = N^*(x) \cup \{0\}$ for every $x \in E$. -/
theorem IsLowerSemicontinuousRel.prefNormalCone_eq_strictPrefNormalCone_union_zero
    {R : E → E → Prop} (hR : IsLowerSemicontinuousRel R) (x : E) :
    prefNormalCone R x = strictPrefNormalCone R x ∪ {0} := by
  refine Subset.antisymm (fun xStar hx ↦ ?_) ?_
  · rcases eq_or_ne xStar 0 with rfl | hx0
    · exact Or.inr (mem_singleton 0)
    · refine Or.inl (mem_strictPrefNormalCone_iff.mpr fun y hy ↦ ?_)
      obtain ⟨r, hr, hball⟩ :=
        Metric.isOpen_iff.mp (isLowerSemicontinuousRel_iff.mp hR x) y hy
      have hnorm : 0 < ‖xStar‖ := norm_pos_iff.mpr hx0
      let ε : ℝ := r / (2 * ‖xStar‖)
      have hε : 0 < ε := by positivity
      have hy'_ball : y + ε • xStar ∈ Metric.ball y r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hε.le]
        have hcalc : ε * ‖xStar‖ = r / 2 := by
          dsimp [ε]
          field_simp
        linarith
      have hy'_mem : y + ε • xStar ∈ strictUpperContourSet R x := hball hy'_ball
      have hle : ⟪xStar, (y + ε • xStar) - x⟫_ℝ ≤ 0 :=
        mem_prefNormalCone_iff.mp hx (y + ε • xStar) hy'_mem
      have hsub : y + ε • xStar - x = (y - x) + ε • xStar := by abel
      rw [hsub, inner_add_right, real_inner_smul_right] at hle
      have hpos : 0 < ε * ⟪xStar, xStar⟫_ℝ := mul_pos hε (real_inner_self_pos.mpr hx0)
      linarith
  · refine union_subset (strictPrefNormalCone_subset_prefNormalCone R x) ?_
    rw [singleton_subset_iff]
    exact zero_mem_prefNormalCone R x

/-- Under lower semicontinuity of $R$, every nonzero element of $N(x)$ belongs to $N^*(x)$. -/
theorem IsLowerSemicontinuousRel.prefNormalCone_diff_zero_subset_strictPrefNormalCone
    {R : E → E → Prop} (hR : IsLowerSemicontinuousRel R) (x : E) :
    prefNormalCone R x \ {0} ⊆ strictPrefNormalCone R x := by
  rintro xStar ⟨hx, hx0⟩
  rw [hR.prefNormalCone_eq_strictPrefNormalCone_union_zero x] at hx
  exact hx.resolve_right hx0

/-- Specialization of
`IsLowerSemicontinuousRel.prefNormalCone_eq_strictPrefNormalCone_union_zero`
to
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). -/
theorem prefNormalCone_eq_strictPrefNormalCone_union_zero_euclideanSpace
    {n : ℕ} {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop}
    (hR : IsLowerSemicontinuousRel R) (x : EuclideanSpace ℝ (Fin n)) :
    prefNormalCone R x = strictPrefNormalCone R x ∪ {0} :=
  hR.prefNormalCone_eq_strictPrefNormalCone_union_zero x

/-- In a nontrivial finite-dimensional real inner product space $E$, if $R$ is lower
semicontinuous and strictly-contour convex ($\text{convex}^s$), then $N^*(x) \setminus \{0\}$ is
non-empty for every $x \in E$. -/
theorem IsLowerSemicontinuousRel.strictPrefNormalCone_diff_zero_nonempty_of_isStrictConvex
    [FiniteDimensional ℝ E] [Nontrivial E] {R : E → E → Prop}
    (hlsc : IsLowerSemicontinuousRel R) (hconv : IsStrictConvexPreferenceRel R) (x : E) :
    (strictPrefNormalCone R x \ {0}).Nonempty := by
  obtain ⟨xStar, hxN, hx0⟩ :=
    prefNormalCone_diff_zero_nonempty_of_convex (isStrictConvexPreferenceRel_iff.mp hconv x)
  exact ⟨xStar, hlsc.prefNormalCone_diff_zero_subset_strictPrefNormalCone x ⟨hxN, hx0⟩, hx0⟩

/-- In a finite-dimensional real inner product space $E$, if $R$ is lower semicontinuous and
strictly-contour convex ($\text{convex}^s$), then $N^*(x)$ is non-empty for every $x \in E$. -/
theorem IsLowerSemicontinuousRel.strictPrefNormalCone_nonempty_of_isStrictConvex
    [FiniteDimensional ℝ E] {R : E → E → Prop}
    (hlsc : IsLowerSemicontinuousRel R) (hconv : IsStrictConvexPreferenceRel R) (x : E) :
    (strictPrefNormalCone R x).Nonempty := by
  by_cases hnt : Nontrivial E
  · obtain ⟨xStar, hxStar, _⟩ :=
      hlsc.strictPrefNormalCone_diff_zero_nonempty_of_isStrictConvex hconv x
    exact ⟨xStar, hxStar⟩
  · have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    have hemp : strictUpperContourSet R x = ∅ := by
      ext y
      rw [Subsingleton.elim y x]
      simp only [mem_strictUpperContourSet_iff, strictPart_iff, mem_empty_iff_false, iff_false]
      exact fun ⟨hxx, hnot⟩ ↦ hnot hxx
    rw [strictPrefNormalCone_of_strictUpperContourSet_eq_empty hemp]
    exact ⟨0, mem_univ 0⟩

/-- Specialization to $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`): if $R$ is lower semicontinuous
and $\text{convex}^s$, then $N^*(x)$ is non-empty for every $x \in \mathbb{R}^n$. -/
theorem strictPrefNormalCone_nonempty_euclideanSpace
    {n : ℕ} {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop}
    (hlsc : IsLowerSemicontinuousRel R) (hconv : IsStrictConvexPreferenceRel R)
    (x : EuclideanSpace ℝ (Fin n)) :
    (strictPrefNormalCone R x).Nonempty :=
  hlsc.strictPrefNormalCone_nonempty_of_isStrictConvex hconv x

end StrictPrefNormalCone

/-! ### Counterexample showing lower semicontinuity is needed for $N = N^* \cup \{0\}$ -/

section Example38

/-- The binary relation on $\mathbb{R}^2$ defined by
$(x, y) \succeq (a, b) \iff x \ge a \wedge y = 0 \wedge b = 0$. -/
def example38Rel (p q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  q 0 ≤ p 0 ∧ p 1 = 0 ∧ q 1 = 0

/-- Definitional equality expanding `example38Rel`. -/
lemma example38Rel_def (p q : EuclideanSpace ℝ (Fin 2)) :
    example38Rel p q = (q 0 ≤ p 0 ∧ p 1 = 0 ∧ q 1 = 0) := rfl

@[simp, grind =]
lemma example38Rel_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    example38Rel p q ↔ q 0 ≤ p 0 ∧ p 1 = 0 ∧ q 1 = 0 := Iff.rfl

/-- For `example38Rel` on $\mathbb{R}^2$, the strict upper contour set
$U^s(p)$ equals
$(p_0, +\infty) \times \{0\}$ when $p_1 = 0$ and $\emptyset$ when $p_1 \ne 0$. -/
theorem strictUpperContourSet_example38Rel (p : EuclideanSpace ℝ (Fin 2)) :
    strictUpperContourSet example38Rel p =
      if p 1 = 0 then {q : EuclideanSpace ℝ (Fin 2) | p 0 < q 0 ∧ q 1 = 0} else ∅ := by
  split_ifs with hp1
  · ext q
    simp only [mem_strictUpperContourSet_iff, strictPart_iff, example38Rel_iff, hp1, and_true,
      true_and, mem_ofPred_eq]
    refine ⟨fun ⟨⟨hle, hq1⟩, hnot⟩ ↦ ⟨lt_of_le_of_ne hle fun h ↦ hnot ⟨h.ge, hq1⟩, hq1⟩,
      fun ⟨hlt, hq1⟩ ↦ ⟨⟨hlt.le, hq1⟩, fun ⟨hle, _⟩ ↦ (not_le_of_gt hlt) hle⟩⟩
  · ext q
    simp only [mem_strictUpperContourSet_iff, strictPart_iff, example38Rel_iff, hp1, and_false,
      false_and, mem_empty_iff_false]

/-- `example38Rel` is not lower semicontinuous on $\mathbb{R}^2$. -/
theorem not_isLowerSemicontinuousRel_example38Rel :
    ¬ IsLowerSemicontinuousRel example38Rel := by
  intro hlsc
  have hopen : IsOpen (strictUpperContourSet example38Rel 0) :=
    isLowerSemicontinuousRel_iff.mp hlsc 0
  have h01 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
  have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
  rw [strictUpperContourSet_example38Rel, ite_eq_left h01] at hopen
  have hmem : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      {q : EuclideanSpace ℝ (Fin 2) | (0 : EuclideanSpace ℝ (Fin 2)) 0 < q 0 ∧ q 1 = 0} :=
    ⟨by rw [h00]; exact zero_lt_one, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen !₂[(1 : ℝ), 0] hmem
  let q' : EuclideanSpace ℝ (Fin 2) := !₂[1, r / 2]
  have hdist : dist q' !₂[(1 : ℝ), 0] < r := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have hd0 : dist (q' 0) ((!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0) = 0 := dist_self 1
    have hd1 : dist (q' 1) ((!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1) = r / 2 := by
      change dist (r / 2) (0 : ℝ) = r / 2
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    rw [hd0, hd1]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rw [Real.sqrt_sq (half_pos hr).le]
    linarith
  have hq'1 : q' 1 = 0 := (hball hdist).2
  change r / 2 = 0 at hq'1
  linarith

/-- For `example38Rel` on $\mathbb{R}^2$, the preference normal cone
$N(p)$ equals
$\{(x^*, y^*) \in \mathbb{R}^2 \mid x^* \le 0\}$ when $p_1 = 0$ and $\mathbb{R}^2$ (`Set.univ`)
when $p_1 \ne 0$. -/
theorem prefNormalCone_example38Rel (p : EuclideanSpace ℝ (Fin 2)) :
    prefNormalCone example38Rel p =
      if p 1 = 0 then {v : EuclideanSpace ℝ (Fin 2) | v 0 ≤ 0} else univ := by
  rw [prefNormalCone_def, strictUpperContourSet_example38Rel]
  split_ifs with hp1
  · ext v
    simp only [mem_setNormalCone_iff, mem_ofPred_eq]
    constructor
    · intro hv
      have htest := hv !₂[p 0 + 1, 0] ⟨by change p 0 < p 0 + 1; linarith, rfl⟩
      rw [inner_fin_two] at htest
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hp1] at htest
      linarith
    · intro hv0 q ⟨hq0, hq1⟩
      rw [inner_fin_two]
      simp only [PiLp.sub_apply, hq1, hp1, sub_self, mul_zero, add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hv0 (sub_nonneg.mpr hq0.le)
  · exact setNormalCone_empty p

/-- For `example38Rel` on $\mathbb{R}^2$, the strict preference normal
cone $N^*(p)$ equals
$\{(x^*, y^*) \in \mathbb{R}^2 \mid x^* < 0\}$ when $p_1 = 0$ and $\mathbb{R}^2$ (`Set.univ`) when
$p_1 \ne 0$. -/
theorem strictPrefNormalCone_example38Rel (p : EuclideanSpace ℝ (Fin 2)) :
    strictPrefNormalCone example38Rel p =
      if p 1 = 0 then {v : EuclideanSpace ℝ (Fin 2) | v 0 < 0} else univ := by
  rw [strictPrefNormalCone_def, strictUpperContourSet_example38Rel]
  split_ifs with hp1
  · ext v
    simp only [mem_ofPred_eq]
    constructor
    · intro hv
      have htest := hv !₂[p 0 + 1, 0] ⟨by change p 0 < p 0 + 1; linarith, rfl⟩
      rw [inner_fin_two] at htest
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hp1] at htest
      linarith
    · intro hv0 q ⟨hq0, hq1⟩
      rw [inner_fin_two]
      simp only [PiLp.sub_apply, hq1, hp1, sub_self, mul_zero, add_zero]
      exact mul_neg_of_neg_of_pos hv0 (sub_pos.mpr hq0)
  · ext v
    simp only [mem_empty_iff_false, IsEmpty.forall_iff, implies_true, mem_ofPred_eq, mem_univ]

/-- For every $x \in \mathbb{R}$, `example38Rel` satisfies
$N(x, 0) \ne N^*(x, 0) \cup \{(0, 0)\}$, witnessed by
$(0, 1) \in N(x, 0) \setminus (N^*(x, 0) \cup \{(0, 0)\})$. -/
theorem prefNormalCone_example38Rel_ne_strictPrefNormalCone_union_zero (x : ℝ) :
    prefNormalCone example38Rel !₂[x, 0] ≠
      strictPrefNormalCone example38Rel !₂[x, 0] ∪ {0} := by
  intro heq
  have hx1 : (!₂[x, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
  have hmem : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈
      prefNormalCone example38Rel !₂[x, 0] := by
    rw [prefNormalCone_example38Rel, ite_eq_left hx1, mem_ofPred_eq]
    exact le_rfl
  rw [heq, strictPrefNormalCone_example38Rel, ite_eq_left hx1, mem_union, mem_ofPred_eq,
    mem_singleton_iff] at hmem
  rcases hmem with hlt | h0
  · exact lt_irrefl (0 : ℝ) hlt
  · have h1 : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
    change (1 : ℝ) = 0 at h1
    norm_num at h1

end Example38

/-! ### Non-vacuity witness -/

/-- Joint non-vacuity witness on $\mathbb{R}^2$: the coordinate preference
$p \succeq q \iff p_0 \ge q_0$ is a non-degenerate rational, continuous, strictly-contour convex
relation whose preference normal cone has closed graph and whose strict preference normal cone is
non-empty everywhere. -/
theorem exists_nondegenerate_normalCone_witness :
    ∃ R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop,
      IsPreferenceRel R ∧ IsContinuousRel R ∧ IsStrictConvexPreferenceRel R ∧
        (∀ x, (strictPrefNormalCone R x).Nonempty) ∧
        IsClosedRelGraph (prefNormalCone R) ∧
        StrictPart R !₂[1, 0] !₂[0, 0] ∧ ¬ StrictPart R !₂[0, 0] !₂[1, 0] := by
  let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ p 0
  let R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop := fun p q ↦ c q ≤ c p
  have hrep : RepresentsPreference R c := representsPreference_iff.mpr fun _ _ ↦ Iff.rfl
  have hR : IsPreferenceRel R := hrep.isPreferenceRel
  have hc : Continuous c := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hL : ∀ x, strictLowerContourSet R x = c ⁻¹' Iio (c x) := fun x ↦ by
    ext y
    simp only [mem_strictLowerContourSet_iff, hrep.strictPart_iff, mem_preimage, mem_Iio]
  have hU : ∀ x, strictUpperContourSet R x = c ⁻¹' Ioi (c x) := fun x ↦ by
    ext y
    simp only [mem_strictUpperContourSet_iff, hrep.strictPart_iff, mem_preimage, mem_Ioi]
  have husc : IsUpperSemicontinuousRel R := fun x ↦ hL x ▸ isOpen_Iio.preimage hc
  have hlsc : IsLowerSemicontinuousRel R := fun x ↦ hU x ▸ isOpen_Ioi.preimage hc
  have hconv : IsConvexPreferenceRel R := by
    rw [isConvexPreferenceRel_iff]
    intro x p hp q hq a b ha hb hab
    rw [mem_upperContourSet_iff] at hp hq ⊢
    change c x ≤ a * c p + b * c q
    calc
      c x = (a + b) * c x := by rw [hab, one_mul]
      _ = a * c x + b * c x := add_mul a b (c x)
      _ ≤ a * c p + b * c q := add_le_add (mul_le_mul_of_nonneg_left hp ha)
        (mul_le_mul_of_nonneg_left hq hb)
  have hsconv : IsStrictConvexPreferenceRel R :=
    (IsPreferenceRel.isConvexPreferenceRel_iff_isStrictConvexPreferenceRel hR).mp hconv
  refine ⟨R, hR, ⟨husc, hlsc⟩, hsconv,
    fun x ↦ hlsc.strictPrefNormalCone_nonempty_of_isStrictConvex hsconv x,
    husc.isClosedRelGraph_prefNormalCone, ?_, ?_⟩
  · rw [hrep.strictPart_iff]
    change (0 : ℝ) < 1
    exact zero_lt_one
  · rw [hrep.strictPart_iff]
    change ¬ ((1 : ℝ) < 0)
    exact not_lt_of_ge zero_le_one

end Papers.arxiv_2301_12329

