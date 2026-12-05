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

public import PaperLib.Order.Extension.PreferenceContinuity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Preliminaries on Binary Relations, Contour Sets, Convexity, and Semicontinuity

This module formalizes Section 2 of Orestes Bueno, John Cotrina, and Yboon García,
*"Existence and uniqueness of maximal elements for preference relations: Variational approach"*
(`arXiv:2301.12329v1`). It develops subset-restricted strict contour sets, the $m$-finite
intersection property ($m$-FIP) and finite intersection property (FIP) for binary relations,
strict convexity of preference relations and its equivalence with convexity under rationality,
upper and lower semicontinuity and continuity of general binary relations, closed-graph and
open-fibre hemicontinuity criteria for set-valued correspondences, and the concrete separation
examples of Section 2.

## Main declarations

- `strictUpperContourSetOn`, `strictLowerContourSetOn`: subset-restricted strict upper and lower
  contour sets $U_{R, S}^s(x)$ and $L_{R, S}^s(x)$.
- `HasMFIP`, `HasMFIPOn`, `HasFIP`, `HasFIPOn`: the $m$-FIP and finite intersection property for
  binary relations on types and subsets, with `Finset` upper-contour characterizations
  (`hasFIP_iff_finset_inter_nonempty`, `hasFIPOn_iff_finset_inter_nonempty`),
  completeness-implies-$2$-FIP (`hasMFIP_two_of_total`, `hasMFIPOn_two_of_complete`),
  transitivity-plus-$2$-FIP lifting (`hasFIP_of_isTrans_of_hasMFIP_two`,
  `hasFIPOn_of_trans_of_hasMFIPOn_two`), and FIP for rational preference relations
  (`IsPreferenceRel.hasFIP`, `IsPreferenceRelOn.hasFIPOn`).
- `example25Set`, `example25Rel`, `example26aRel`, `example26bRel`: concrete binary relations on
  $[0, 4]$ and $[0, 1]$ separating completeness, $2$-FIP, transitivity, and the finite
  intersection property.
- `IsStrictConvexPreferenceRel`, `IsStrictConvexPreferenceRelOn`: strict-contour convexity
  ($\text{convex}^s$), equivalence with weak-contour convexity for rational preference relations
  (`IsPreferenceRel.isConvexPreferenceRel_iff_isStrictConvexPreferenceRel`,
  `IsPreferenceRelOn.isConvexPreferenceRelOn_iff_isStrictConvexPreferenceRelOn`), and
  separation witnesses `example28Rel` and `example29Rel` on $[0, 1]$.
- `IsUpperSemicontinuousRel`, `IsLowerSemicontinuousRel`, `IsContinuousRel`,
  `IsUpperSemicontinuousRelOn`, `IsLowerSemicontinuousRelOn`, `IsContinuousRelOn`,
  `IsClosedRelGraph`: topological upper/lower semicontinuity and continuity of binary relations via
  open strict contour sets, equivalence with closed weak contour sets under completeness,
  closed-graph correspondences, upper hemicontinuity from bounded range and closed graph
  (`IsClosedRelGraph.upperHemicontinuous_of_isBounded_iUnion`), lower hemicontinuity of strict
  contour correspondences via open fibres, and joint non-vacuity witness
  `exists_nondegenerate_preliminaries_witness`.

## Source correspondence

Formalizes Section 2 (, lines 115–296 of `main.tex`, `arXiv:2301.12329v1`):
- Subset-restricted strict contour sets (lines 116–137): `strictUpperContourSetOn`,
  `strictLowerContourSetOn` (together with `Order.IsPreferenceRel`, `Order.IsPreferenceRelOn`,
  `Order.upperContourSet`, `Order.lowerContourSet`, `Order.strictUpperContourSet`,
  `Order.strictLowerContourSet`, `Order.upperContourSetOn`, `Order.lowerContourSetOn` from
  `PaperLib.Order.Extension.PreferenceContour`).
- Definition 2.1 (lines 139–141): `HasMFIP`, `HasMFIPOn`, `HasFIP`, `HasFIPOn`.
- Remark 2.2 (lines 144–149):
  - Item 1 (line 146): `hasFIP_iff_finset_inter_nonempty`,
    `hasFIP_iff_finset_nonempty_inter_nonempty`, `hasFIPOn_iff_finset_inter_nonempty`,
    `hasFIPOn_iff_finset_nonempty_inter_nonempty`.
  - Item 2 (line 147): `hasMFIP_two_of_total`, `hasMFIP_two_of_complete`,
    `hasMFIPOn_two_of_complete`.
- Proposition 2.3 (, lines 152–162): `hasFIP_of_isTrans_of_hasMFIP_two`,
  `hasFIP_of_trans_of_hasMFIP_two`, `hasFIPOn_of_trans_of_hasMFIPOn_two`.
- Corollary 2.4 (lines 165–167): `IsPreferenceRel.hasFIP`, `IsPreferenceRelOn.hasFIPOn`.
- Example 2.5 (, lines 170–176): `example25Set`, `example25Rel`,
  `mem_biInter_upperContourSetOn_example25Rel`, `hasFIPOn_example25Rel`,
  `hasFIP_example25Rel_subtype`, `not_refl_example25Rel`, `not_complete_example25Rel`,
  `not_trans_example25Rel`.
- Example 2.6 (, Figure 1 , lines 177–219):
  - Item (a): `example26aRel`, `complete_example26aRel`, `hasMFIPOn_two_example26aRel`,
    `not_trans_example26aRel`, `upperContourSetOn_example26aRel_zero`,
    `upperContourSetOn_example26aRel_half`, `upperContourSetOn_example26aRel_one`,
    `inter_upperContourSetOn_example26aRel_eq_empty`, `not_hasFIPOn_example26aRel`.
  - Item (b): `example26bRel`, `isTrans_example26bRel`, `trans_on_Icc_example26bRel`,
    `inter_upperContourSetOn_example26bRel_eq_empty`, `not_hasMFIPOn_two_example26bRel`,
    `not_complete_example26bRel`, `not_hasFIPOn_example26bRel`.
- Strict-contour convexity and Proposition 2.7 (, lines 221–230):
  `IsStrictConvexPreferenceRel`, `IsStrictConvexPreferenceRelOn`,
  `IsPreferenceRel.isConvexPreferenceRel_iff_isStrictConvexPreferenceRel`,
  `IsPreferenceRelOn.isConvexPreferenceRelOn_iff_isStrictConvexPreferenceRelOn`.
- Example 2.8 (lines 235–248): `example28Rel`, `upperContourSetOn_example28Rel`,
  `not_isConvexPreferenceRelOn_example28Rel`, `strictUpperContourSetOn_example28Rel`,
  `isStrictConvexPreferenceRelOn_example28Rel`.
- Example 2.9 (lines 250–271): `example29Rel`, `upperContourSetOn_example29Rel`,
  `strictUpperContourSetOn_example29Rel`,
  `isConvexPreferenceRelOn_and_not_isStrictConvexPreferenceRelOn_example29Rel`.
- Semicontinuity of binary relations and correspondences (lines 274–296):
  `IsUpperSemicontinuousRel`, `IsLowerSemicontinuousRel`, `IsContinuousRel`,
  `IsUpperSemicontinuousRelOn`, `IsLowerSemicontinuousRelOn`, `IsContinuousRelOn`,
  `isUpperSemicontinuousRel_iff_isClosed_upperContourSet`,
  `isLowerSemicontinuousRel_iff_isClosed_lowerContourSet`,
  `isContinuousRel_iff_isContinuousPreferenceRel`, `IsClosedRelGraph`,
  `IsClosedRelGraph.upperHemicontinuous_of_isBounded_iUnion`,
  `isUpperSemicontinuousRel_iff_hasOpenLowerSections_strictUpperContourSet`,
  `IsUpperSemicontinuousRel.lowerHemicontinuous_strictUpperContourSet`,
  `isLowerSemicontinuousRel_iff_hasOpenLowerSections_strictLowerContourSet`,
  `IsLowerSemicontinuousRel.lowerHemicontinuous_strictLowerContourSet`.

## Formalization Notes

- In Section 2, line 295 (`arXiv:2301.12329v1`), the text writes: "if the binary relation
  $\succeq$ on $\mathbb{R}^n$ is upper (resp. lower) semicontinuous then
  $U^s : \mathbb{R}^n \rightrightarrows \mathbb{R}^n$ (resp. $L^s$) has open fibres, hence it is
  lower (resp. upper) hemicontinuous." Because open fibres imply *lower* hemicontinuity in both
  cases (as recalled in line 293), lower semicontinuity of $\succeq$ implies that $L^s$ has open
  fibres and is therefore *lower* hemicontinuous
  (`IsLowerSemicontinuousRel.lowerHemicontinuous_strictLowerContourSet`), rather than upper
  hemicontinuous. Indeed, the usual order $(\cdot \ge \cdot)$ on $\mathbb{R}$ and on
  $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`) is continuous (hence lower semicontinuous), yet its
  strict lower contour correspondence $L^s(x) = \{y \mid x > y\}$ is not upper hemicontinuous
  (`not_upperHemicontinuous_strictLowerContourSet_ge`,
  `not_upperHemicontinuous_strictLowerContourSet_euclideanSpace_one`). (Also on line 290, the
  ambient product space for the graph of $T : \mathbb{R}^n \rightrightarrows \mathbb{R}^m$ has a
  minor typographical slip $\mathbb{R}^n \times \mathbb{R}^n$ for
  $\mathbb{R}^n \times \mathbb{R}^m$.)
-/

@[expose] public section

namespace Papers.arxiv_2301_12329

open Order

open Filter Set Topology

/-! ### Subset-restricted strict contour sets -/

section RestrictedStrictContours

variable {E : Type*}

/-- The restricted strict upper contour set
$U_{R, S}^s(x) = \{y \in E \mid y \in S \wedge y \succ_R x\}$ of $R$ on $S \subseteq E$. -/
def strictUpperContourSetOn (S : Set E) (R : E → E → Prop) (x : E) : Set E :=
  {y : E | y ∈ S ∧ StrictPart R y x}

/-- Definitional equality expanding `strictUpperContourSetOn`. -/
lemma strictUpperContourSetOn_def (S : Set E) (R : E → E → Prop) (x : E) :
    strictUpperContourSetOn S R x = {y : E | y ∈ S ∧ StrictPart R y x} := rfl

@[simp, grind =] lemma mem_strictUpperContourSetOn_iff {S : Set E} {R : E → E → Prop} {x y : E} :
    y ∈ strictUpperContourSetOn S R x ↔ y ∈ S ∧ StrictPart R y x := Iff.rfl

/-- The restricted strict lower contour set
$L_{R, S}^s(x) = \{y \in E \mid y \in S \wedge x \succ_R y\}$ of $R$ on $S \subseteq E$. -/
def strictLowerContourSetOn (S : Set E) (R : E → E → Prop) (x : E) : Set E :=
  {y : E | y ∈ S ∧ StrictPart R x y}

/-- Definitional equality expanding `strictLowerContourSetOn`. -/
lemma strictLowerContourSetOn_def (S : Set E) (R : E → E → Prop) (x : E) :
    strictLowerContourSetOn S R x = {y : E | y ∈ S ∧ StrictPart R x y} := rfl

@[simp, grind =] lemma mem_strictLowerContourSetOn_iff {S : Set E} {R : E → E → Prop} {x y : E} :
    y ∈ strictLowerContourSetOn S R x ↔ y ∈ S ∧ StrictPart R x y := Iff.rfl

/-- Restricted strict upper contour set on $S$ equals $S \cap U_R^s(x)$. -/
lemma strictUpperContourSetOn_eq_inter (S : Set E) (R : E → E → Prop) (x : E) :
    strictUpperContourSetOn S R x = S ∩ strictUpperContourSet R x := rfl

/-- Restricted strict lower contour set on $S$ equals $S \cap L_R^s(x)$. -/
lemma strictLowerContourSetOn_eq_inter (S : Set E) (R : E → E → Prop) (x : E) :
    strictLowerContourSetOn S R x = S ∩ strictLowerContourSet R x := rfl

@[simp, grind =] lemma strictUpperContourSetOn_univ (R : E → E → Prop) (x : E) :
    strictUpperContourSetOn univ R x = strictUpperContourSet R x := by
  ext y
  simp only [mem_strictUpperContourSetOn_iff, mem_univ, true_and, mem_strictUpperContourSet_iff]

@[simp, grind =] lemma strictLowerContourSetOn_univ (R : E → E → Prop) (x : E) :
    strictLowerContourSetOn univ R x = strictLowerContourSet R x := by
  ext y
  simp only [mem_strictLowerContourSetOn_iff, mem_univ, true_and, mem_strictLowerContourSet_iff]

@[simp, grind =] lemma strictUpperContourSetOn_empty (R : E → E → Prop) (x : E) :
    strictUpperContourSetOn ∅ R x = ∅ := by
  ext y; simp only [mem_strictUpperContourSetOn_iff, mem_empty_iff_false, false_and]

@[simp, grind =] lemma strictLowerContourSetOn_empty (R : E → E → Prop) (x : E) :
    strictLowerContourSetOn ∅ R x = ∅ := by
  ext y; simp only [mem_strictLowerContourSetOn_iff, mem_empty_iff_false, false_and]

@[simp, grind =] lemma strictUpperContourSetOn_flip (S : Set E) (R : E → E → Prop) (x : E) :
    strictUpperContourSetOn S (flip R) x = strictLowerContourSetOn S R x := rfl

@[simp, grind =] lemma strictLowerContourSetOn_flip (S : Set E) (R : E → E → Prop) (x : E) :
    strictLowerContourSetOn S (flip R) x = strictUpperContourSetOn S R x := rfl

/-- Every restricted strict upper contour set is contained in the restricted weak upper contour
set. -/
lemma strictUpperContourSetOn_subset_upperContourSetOn (S : Set E) (R : E → E → Prop) (x : E) :
    strictUpperContourSetOn S R x ⊆ upperContourSetOn S R x :=
  fun _ hy ↦ mem_upperContourSetOn_iff.mpr
    ⟨(mem_strictUpperContourSetOn_iff.mp hy).1,
      (strictPart_iff.mp (mem_strictUpperContourSetOn_iff.mp hy).2).1⟩

/-- Every restricted strict lower contour set is contained in the restricted weak lower contour
set. -/
lemma strictLowerContourSetOn_subset_lowerContourSetOn (S : Set E) (R : E → E → Prop) (x : E) :
    strictLowerContourSetOn S R x ⊆ lowerContourSetOn S R x :=
  fun _ hy ↦ mem_lowerContourSetOn_iff.mpr
    ⟨(mem_strictLowerContourSetOn_iff.mp hy).1,
      (strictPart_iff.mp (mem_strictLowerContourSetOn_iff.mp hy).2).1⟩

end RestrictedStrictContours

/-! ### The $m$-FIP and finite intersection property -/

section FIP

variable {X E : Type*}

/-- A binary relation $R$ on $X$ has the $m$-finite intersection property ($m$-FIP) if for every
$m$-tuple $x_1, \dots, x_m \in X$ there exists $z \in X$ such that $R(z, x_i)$ for all $i$. -/
def HasMFIP (m : ℕ) (R : X → X → Prop) : Prop :=
  ∀ x : Fin m → X, ∃ z : X, ∀ i : Fin m, R z (x i)

/-- Definitional equality expanding `HasMFIP`. -/
lemma hasMFIP_def (m : ℕ) (R : X → X → Prop) :
    HasMFIP m R = ∀ x : Fin m → X, ∃ z : X, ∀ i : Fin m, R z (x i) := rfl

@[simp, grind =] lemma hasMFIP_iff {m : ℕ} {R : X → X → Prop} :
    HasMFIP m R ↔ ∀ x : Fin m → X, ∃ z : X, ∀ i : Fin m, R z (x i) := Iff.rfl

/-- A binary relation $R$ on $E$ has the $m$-FIP on a subset $S \subseteq E$ if for every $m$-tuple
$x_1, \dots, x_m \in S$ there exists $z \in S$ such that $R(z, x_i)$ for all $i$. -/
def HasMFIPOn (S : Set E) (m : ℕ) (R : E → E → Prop) : Prop :=
  ∀ x : Fin m → E, (∀ i : Fin m, x i ∈ S) → ∃ z ∈ S, ∀ i : Fin m, R z (x i)

/-- Definitional equality expanding `HasMFIPOn`. -/
lemma hasMFIPOn_def (S : Set E) (m : ℕ) (R : E → E → Prop) :
    HasMFIPOn S m R =
      ∀ x : Fin m → E, (∀ i : Fin m, x i ∈ S) → ∃ z ∈ S, ∀ i : Fin m, R z (x i) := rfl

@[simp, grind =] lemma hasMFIPOn_iff {S : Set E} {m : ℕ} {R : E → E → Prop} :
    HasMFIPOn S m R ↔
      ∀ x : Fin m → E, (∀ i : Fin m, x i ∈ S) → ∃ z ∈ S, ∀ i : Fin m, R z (x i) := Iff.rfl

/-- A binary relation $R$ on $X$ has the finite intersection property if it has the $m$-FIP for
every positive integer $m \ge 1$. -/
def HasFIP (R : X → X → Prop) : Prop := ∀ m : ℕ, 0 < m → HasMFIP m R

/-- Definitional equality expanding `HasFIP`. -/
lemma hasFIP_def (R : X → X → Prop) : HasFIP R = ∀ m : ℕ, 0 < m → HasMFIP m R := rfl

@[simp, grind =] lemma hasFIP_iff {R : X → X → Prop} :
    HasFIP R ↔ ∀ m : ℕ, 0 < m → HasMFIP m R := Iff.rfl

/-- A binary relation $R$ on $E$ has the finite intersection property on $S \subseteq E$ if it has
the $m$-FIP on $S$ for every positive integer $m \ge 1$. -/
def HasFIPOn (S : Set E) (R : E → E → Prop) : Prop := ∀ m : ℕ, 0 < m → HasMFIPOn S m R

/-- Definitional equality expanding `HasFIPOn`. -/
lemma hasFIPOn_def (S : Set E) (R : E → E → Prop) :
    HasFIPOn S R = ∀ m : ℕ, 0 < m → HasMFIPOn S m R := rfl

@[simp, grind =] lemma hasFIPOn_iff {S : Set E} {R : E → E → Prop} :
    HasFIPOn S R ↔ ∀ m : ℕ, 0 < m → HasMFIPOn S m R := Iff.rfl

@[simp high, grind =] lemma hasMFIPOn_univ {m : ℕ} {R : E → E → Prop} :
    HasMFIPOn univ m R ↔ HasMFIP m R := by
  simp only [hasMFIPOn_iff, hasMFIP_iff, mem_univ, implies_true, forall_true_left, true_and]

@[simp high, grind =] lemma hasFIPOn_univ {R : E → E → Prop} :
    HasFIPOn univ R ↔ HasFIP R := by
  simp only [hasFIPOn_iff, hasFIP_iff, hasMFIPOn_univ]

/-- A relation $R$ has the $m$-FIP on $S \subseteq E$ if and only if its pullback to the subtype
$S$ has the $m$-FIP. -/
lemma hasMFIPOn_iff_invImage_subtypeVal {S : Set E} {m : ℕ} {R : E → E → Prop} :
    HasMFIPOn S m R ↔ HasMFIP m (InvImage R (Subtype.val : S → E)) := by
  refine ⟨fun h x ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨z, hzS, hz⟩ := h (fun i ↦ (x i).1) (fun i ↦ (x i).2)
    exact ⟨⟨z, hzS⟩, hz⟩
  · obtain ⟨⟨z, hzS⟩, hz⟩ := h (fun i ↦ ⟨x i, hx i⟩)
    exact ⟨z, hzS, hz⟩

/-- A relation $R$ has the finite intersection property on $S \subseteq E$ if and only if its
pullback to the subtype $S$ has the finite intersection property. -/
lemma hasFIPOn_iff_invImage_subtypeVal {S : Set E} {R : E → E → Prop} :
    HasFIPOn S R ↔ HasFIP (InvImage R (Subtype.val : S → E)) := by
  simp only [hasFIPOn_iff, hasFIP_iff, hasMFIPOn_iff_invImage_subtypeVal]

/-- On a nonempty type $X$, $R$ has the $0$-FIP unconditionally. -/
lemma hasMFIP_zero [Nonempty X] (R : X → X → Prop) : HasMFIP 0 R :=
  fun _ ↦ ⟨Classical.arbitrary X, fun i ↦ Fin.elim0 i⟩

/-- On a nonempty subset $S \subseteq E$, $R$ has the $0$-FIP on $S$ unconditionally. -/
lemma hasMFIPOn_zero {S : Set E} (hS : S.Nonempty) (R : E → E → Prop) : HasMFIPOn S 0 R :=
  fun _ _ ↦ ⟨hS.some, hS.some_mem, fun i ↦ Fin.elim0 i⟩

/-- On a nonempty type $X$, the finite intersection property holds iff $R$ has the $m$-FIP for all
$m \in \mathbb{N}$ (including $m = 0$). -/
lemma hasFIP_iff_forall [Nonempty X] {R : X → X → Prop} :
    HasFIP R ↔ ∀ m : ℕ, HasMFIP m R :=
  ⟨fun h m ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · exact hasMFIP_zero R
    · exact h m hm,
   fun h m _ ↦ h m⟩

/-- On a nonempty subset $S \subseteq E$, `HasFIPOn S R` holds iff `HasMFIPOn S m R` holds for all
$m \in \mathbb{N}$ (including $m = 0$). -/
lemma hasFIPOn_iff_forall {S : Set E} (hS : S.Nonempty) {R : E → E → Prop} :
    HasFIPOn S R ↔ ∀ m : ℕ, HasMFIPOn S m R := by
  have : Nonempty S := hS.to_subtype
  simp only [hasFIPOn_iff_invImage_subtypeVal, hasMFIPOn_iff_invImage_subtypeVal,
    hasFIP_iff_forall]

/-- Downward monotonicity in $m$: if $1 \le m \le n$ and $R$ has the $n$-FIP, then $R$ has the
$m$-FIP. -/
lemma HasMFIP.mono_le {m n : ℕ} {R : X → X → Prop} (hm : 0 < m) (hmn : m ≤ n)
    (hn : HasMFIP n R) : HasMFIP m R := by
  intro x
  let x' : Fin n → X := fun j ↦ if hj : j.1 < m then x ⟨j.1, hj⟩ else x ⟨0, hm⟩
  obtain ⟨z, hz⟩ := hn x'
  refine ⟨z, fun i ↦ ?_⟩
  have hi : i.1 < m := i.2
  simpa [x', hi] using hz ⟨i.1, hi.trans_le hmn⟩

/-- Downward monotonicity in $m$ on $S$: if $1 \le m \le n$ and $R$ has the $n$-FIP on $S$, then
$R$ has the $m$-FIP on $S$. -/
lemma HasMFIPOn.mono_le {S : Set E} {m n : ℕ} {R : E → E → Prop} (hm : 0 < m) (hmn : m ≤ n)
    (hn : HasMFIPOn S n R) : HasMFIPOn S m R := by
  rw [hasMFIPOn_iff_invImage_subtypeVal] at hn ⊢
  exact hn.mono_le hm hmn

/-- A binary relation $R$ on $X$ has the finite intersection property if and only if every nonempty
finite intersection of upper contour sets $\{U_R(x)\}_{x \in X}$ is nonempty. -/
theorem hasFIP_iff_finset_nonempty_inter_nonempty {R : X → X → Prop} :
    HasFIP R ↔ ∀ F : Finset X, F.Nonempty → (⋂ x ∈ F, upperContourSet R x).Nonempty := by
  classical
  refine ⟨fun h F hF ↦ ?_, fun h m hm x ↦ ?_⟩
  · have hcard : 0 < F.card := Finset.card_pos.mpr hF
    let e := F.equivFin
    obtain ⟨z, hz⟩ := h F.card hcard (fun i ↦ (e.symm i).1)
    refine ⟨z, mem_iInter₂.mpr fun y hy ↦ ?_⟩
    rw [mem_upperContourSet_iff]
    simpa using hz (e ⟨y, hy⟩)
  · let F : Finset X := Finset.univ.image x
    have hF : F.Nonempty := ⟨x ⟨0, hm⟩, Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
    obtain ⟨z, hz⟩ := h F hF
    refine ⟨z, fun i ↦ ?_⟩
    exact mem_upperContourSet_iff.mp
      (mem_iInter₂.mp hz (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i)))

/-- On a nonempty type $X$, $R$ has the finite intersection property if and only if the family of
upper contour sets $\{U_R(x)\}_{x \in X}$ has nonempty intersection over every finite subset
$F \subseteq X$. -/
theorem hasFIP_iff_finset_inter_nonempty [Nonempty X] {R : X → X → Prop} :
    HasFIP R ↔ ∀ F : Finset X, (⋂ x ∈ F, upperContourSet R x).Nonempty := by
  rw [hasFIP_iff_finset_nonempty_inter_nonempty]
  refine ⟨fun h F ↦ ?_, fun h F _ ↦ h F⟩
  rcases F.eq_empty_or_nonempty with rfl | hF
  · exact ⟨Classical.arbitrary X, by simp⟩
  · exact h F hF

/-- A binary relation $R$ has the finite intersection property on $S \subseteq E$ if and only if
every nonempty finite subset $F \subseteq S$ has nonempty intersection of restricted upper contour
sets $\bigcap_{x \in F} U_{R, S}(x)$ inside $S$. -/
theorem hasFIPOn_iff_finset_nonempty_inter_nonempty {S : Set E} {R : E → E → Prop} :
    HasFIPOn S R ↔
      ∀ F : Finset E, (↑F : Set E) ⊆ S → F.Nonempty →
        (S ∩ ⋂ x ∈ F, upperContourSetOn S R x).Nonempty := by
  classical
  refine ⟨fun h F hFS hF ↦ ?_, fun h m hm x hxS ↦ ?_⟩
  · have hcard : 0 < F.card := Finset.card_pos.mpr hF
    let e := F.equivFin
    obtain ⟨z, hzS, hz⟩ := h F.card hcard (fun i ↦ (e.symm i).1)
      (fun i ↦ hFS (e.symm i).2)
    refine ⟨z, hzS, mem_iInter₂.mpr fun y hy ↦ mem_upperContourSetOn_iff.mpr ⟨hzS, ?_⟩⟩
    simpa using hz (e ⟨y, hy⟩)
  · let F : Finset E := Finset.univ.image x
    have hFS : (↑F : Set E) ⊆ S := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩
      exact hxS i
    have hF : F.Nonempty := ⟨x ⟨0, hm⟩, Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
    obtain ⟨z, hzS, hz⟩ := h F hFS hF
    refine ⟨z, hzS, fun i ↦ ?_⟩
    exact (mem_upperContourSetOn_iff.mp
      (mem_iInter₂.mp hz (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i)))).2

/-- On a nonempty subset $S \subseteq E$, $R$ has the finite intersection property on $S$ if and
only if for every finite subset $F \subseteq S$, $S \cap \bigcap_{x \in F} U_{R, S}(x)$ is
nonempty. -/
theorem hasFIPOn_iff_finset_inter_nonempty {S : Set E} (hS : S.Nonempty) {R : E → E → Prop} :
    HasFIPOn S R ↔
      ∀ F : Finset E, (↑F : Set E) ⊆ S →
        (S ∩ ⋂ x ∈ F, upperContourSetOn S R x).Nonempty := by
  rw [hasFIPOn_iff_finset_nonempty_inter_nonempty]
  refine ⟨fun h F hFS ↦ ?_, fun h F hFS _ ↦ h F hFS⟩
  rcases F.eq_empty_or_nonempty with rfl | hF
  · exact ⟨hS.some, hS.some_mem, by simp⟩
  · exact h F hFS hF

/-- Every complete binary relation $R$ on $X$ satisfies the $2$-FIP. -/
theorem hasMFIP_two_of_complete {R : X → X → Prop} (hcomp : ∀ x y : X, R x y ∨ R y x) :
    HasMFIP 2 R := by
  intro x
  rcases hcomp (x 0) (x 1) with h01 | h10
  · refine ⟨x 0, ?_⟩
    intro i
    fin_cases i
    · exact (hcomp (x 0) (x 0)).elim id id
    · exact h01
  · refine ⟨x 1, ?_⟩
    intro i
    fin_cases i
    · exact h10
    · exact (hcomp (x 1) (x 1)).elim id id

/-- Every total binary relation `[Std.Total R]` satisfies the $2$-FIP. -/
theorem hasMFIP_two_of_total (R : X → X → Prop) [Std.Total R] : HasMFIP 2 R :=
  hasMFIP_two_of_complete Std.Total.total

/-- Every binary relation complete on $S \subseteq E$ satisfies `HasMFIPOn S 2 R`. -/
theorem hasMFIPOn_two_of_complete {S : Set E} {R : E → E → Prop}
    (hcomp : ∀ x ∈ S, ∀ y ∈ S, R x y ∨ R y x) : HasMFIPOn S 2 R := by
  rw [hasMFIPOn_iff_invImage_subtypeVal]
  exact hasMFIP_two_of_complete fun x y ↦ hcomp x.1 x.2 y.1 y.2

/-- If $R$ is transitive and has the $2$-FIP, then $R$ has the finite intersection property. -/
theorem hasFIP_of_trans_of_hasMFIP_two {R : X → X → Prop}
    (htrans : ∀ x y z : X, R x y → R y z → R x z) (h2 : HasMFIP 2 R) : HasFIP R := by
  have h1 : HasMFIP 1 R := h2.mono_le Nat.one_pos (by decide)
  intro m hm
  induction m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact h1
    · intro x
      obtain ⟨y, hy⟩ := ih hk (fun i : Fin k ↦ x i.castSucc)
      obtain ⟨z, hz⟩ := h2 ![y, x (Fin.last k)]
      refine ⟨z, Fin.lastCases ?_ ?_⟩
      · simpa using hz 1
      · intro i
        exact htrans z y (x i.castSucc) (by simpa using hz 0) (hy i)

/-- Typeclass form: if `[IsTrans X R]` and `HasMFIP 2 R`, then `HasFIP R`. -/
theorem hasFIP_of_isTrans_of_hasMFIP_two {R : X → X → Prop} [IsTrans X R]
    (h2 : HasMFIP 2 R) : HasFIP R :=
  hasFIP_of_trans_of_hasMFIP_two IsTrans.trans h2

/-- Subset form: if $R$ is transitive on $S \subseteq E$ and satisfies `HasMFIPOn S 2 R`, then
`HasFIPOn S R`. -/
theorem hasFIPOn_of_trans_of_hasMFIPOn_two {S : Set E} {R : E → E → Prop}
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R y z → R x z)
    (h2 : HasMFIPOn S 2 R) : HasFIPOn S R := by
  rw [hasFIPOn_iff_invImage_subtypeVal]
  rw [hasMFIPOn_iff_invImage_subtypeVal] at h2
  exact hasFIP_of_trans_of_hasMFIP_two (fun x y z ↦ htrans x.1 x.2 y.1 y.2 z.1 z.2) h2

/-- Every rational preference relation has the finite intersection property. -/
theorem IsPreferenceRel.hasFIP {R : X → X → Prop} (hR : IsPreferenceRel R) :
    HasFIP R :=
  hasFIP_of_trans_of_hasMFIP_two (fun _ _ _ ↦ hR.trans) (hasMFIP_two_of_complete hR.complete)

/-- Every rational preference relation on a subset $S \subseteq E$ has the finite intersection
property on $S$. -/
theorem IsPreferenceRelOn.hasFIPOn {S : Set E} {R : E → E → Prop}
    (hR : IsPreferenceRelOn S R) : HasFIPOn S R :=
  hasFIPOn_of_trans_of_hasMFIPOn_two
    (fun _ hx _ hy _ hz ↦ hR.trans hx hy hz)
    (hasMFIPOn_two_of_complete fun _ hx _ hy ↦ hR.complete hx hy)

end FIP

/-! ### Separation examples for completeness, $2$-FIP, transitivity, and FIP -/

section FIPExamples

/-- The interval $X = [0, 4] \subseteq \mathbb{R}$ used in the example separating the finite
intersection property from reflexivity, completeness, and transitivity. -/
def example25Set : Set ℝ := Icc 0 4

/-- Definitional equality expanding `example25Set`. -/
lemma example25Set_def : example25Set = Icc 0 4 := rfl

@[simp, grind =]
lemma mem_example25Set_iff {x : ℝ} : x ∈ example25Set ↔ 0 ≤ x ∧ x ≤ 4 := Iff.rfl

/-- The binary relation on $[0, 4]$ defined by
$x \succeq y \iff \frac{y}{2} + 2 \le x \le 4 \wedge (x, y) \ne (7/2, 2)$. -/
def example25Rel (x y : ℝ) : Prop :=
  y / 2 + 2 ≤ x ∧ x ≤ 4 ∧ (x, y) ≠ (7 / 2, 2)

/-- Definitional equality expanding `example25Rel`. -/
lemma example25Rel_def (x y : ℝ) :
    example25Rel x y = (y / 2 + 2 ≤ x ∧ x ≤ 4 ∧ (x, y) ≠ (7 / 2, 2)) := rfl

@[simp, grind =]
lemma example25Rel_iff {x y : ℝ} :
    example25Rel x y ↔ y / 2 + 2 ≤ x ∧ x ≤ 4 ∧ (x, y) ≠ (7 / 2, 2) := Iff.rfl

/-- For `example25Rel` on $X = [0, 4]$, the point $4$ lies in $\bigcap_{y \in X} U_{R, X}(y)$. -/
theorem mem_biInter_upperContourSetOn_example25Rel :
    (4 : ℝ) ∈ ⋂ y ∈ example25Set, upperContourSetOn example25Set example25Rel y := by
  refine mem_iInter₂.mpr fun y hy ↦ ?_
  rcases mem_example25Set_iff.mp hy with ⟨hy0, hy4⟩
  refine mem_upperContourSetOn_iff.mpr ⟨by norm_num [example25Set], ?_⟩
  rw [example25Rel_iff]
  refine ⟨by linarith, le_rfl, fun h ↦ ?_⟩
  have h1 := congrArg Prod.fst h
  norm_num at h1

/-- `example25Rel` has the finite intersection property on `example25Set` ($[0, 4]$). -/
theorem hasFIPOn_example25Rel : HasFIPOn example25Set example25Rel := by
  intro m _ x hx
  refine ⟨4, by norm_num [example25Set], fun i ↦ ?_⟩
  have hmem := mem_iInter₂.mp mem_biInter_upperContourSetOn_example25Rel (x i) (hx i)
  exact (mem_upperContourSetOn_iff.mp hmem).2

/-- `example25Rel` restricted to the subtype `↥example25Set` has the finite intersection
property. -/
theorem hasFIP_example25Rel_subtype :
    HasFIP (InvImage example25Rel (Subtype.val : example25Set → ℝ)) :=
  hasFIPOn_iff_invImage_subtypeVal.mp hasFIPOn_example25Rel

/-- `example25Rel` is not reflexive on `example25Set` (for instance, $0 \not\succeq 0$). -/
theorem not_refl_example25Rel : ¬ ∀ x ∈ example25Set, example25Rel x x := by
  intro h
  have h0 := h 0 (by norm_num [example25Set])
  rw [example25Rel_iff] at h0
  linarith [h0.1]

/-- `example25Rel` is not complete on `example25Set` (for instance, $0$ and $1$ are
incomparable). -/
theorem not_complete_example25Rel :
    ¬ ∀ x ∈ example25Set, ∀ y ∈ example25Set, example25Rel x y ∨ example25Rel y x := by
  intro h
  have h01 := h 0 (by norm_num [example25Set]) 1 (by norm_num [example25Set])
  rcases h01 with h1 | h2 <;> rw [example25Rel_iff] at * <;> linarith

/-- `example25Rel` is not transitive on `example25Set`: $7/2 \succeq 3$ and $3 \succeq 2$, yet
$7/2 \not\succeq 2$. -/
theorem not_trans_example25Rel :
    example25Rel (7 / 2) 3 ∧ example25Rel 3 2 ∧ ¬ example25Rel (7 / 2) 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [example25Rel_iff]
    refine ⟨by norm_num, by norm_num, fun h ↦ ?_⟩
    have h2 := congrArg Prod.snd h
    norm_num at h2
  · rw [example25Rel_iff]
    refine ⟨by norm_num, by norm_num, fun h ↦ ?_⟩
    have h1 := congrArg Prod.fst h
    norm_num at h1
  · rw [example25Rel_iff]
    rintro ⟨_, _, hne⟩
    exact hne rfl

/-- The complete, non-transitive relation $\succeq_a$ on $[0, 1]$: its graph is the upper triangle
$\{(x, y) \mid 0 \le x \le y \le 1\}$ with $(0, 1/2)$ and $(1/2, 1)$ removed and $(1, 1/2)$ and
$(1/2, 0)$ adjoined. -/
def example26aRel (x y : ℝ) : Prop :=
  ((0 ≤ x ∧ x ≤ y ∧ y ≤ 1) ∧ (x, y) ≠ (0, 1 / 2) ∧ (x, y) ≠ (1 / 2, 1)) ∨
    (x, y) = (1, 1 / 2) ∨ (x, y) = (1 / 2, 0)

/-- Definitional equality expanding `example26aRel`. -/
lemma example26aRel_def (x y : ℝ) :
    example26aRel x y =
      (((0 ≤ x ∧ x ≤ y ∧ y ≤ 1) ∧ (x, y) ≠ (0, 1 / 2) ∧ (x, y) ≠ (1 / 2, 1)) ∨
        (x, y) = (1, 1 / 2) ∨ (x, y) = (1 / 2, 0)) := rfl

@[simp, grind =]
lemma example26aRel_iff {x y : ℝ} :
    example26aRel x y ↔
      ((0 ≤ x ∧ x ≤ y ∧ y ≤ 1) ∧ (x, y) ≠ (0, 1 / 2) ∧ (x, y) ≠ (1 / 2, 1)) ∨
        (x, y) = (1, 1 / 2) ∨ (x, y) = (1 / 2, 0) := Iff.rfl

private lemma complete_example26aRel_of_le {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    example26aRel x y ∨ example26aRel y x := by
  by_cases h1 : (x, y) = (0, 1 / 2)
  · exact Or.inr (example26aRel_iff.mpr
      (Or.inr (Or.inr (Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)))))
  · by_cases h2 : (x, y) = (1 / 2, 1)
    · exact Or.inr (example26aRel_iff.mpr
        (Or.inr (Or.inl (Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2)))))
    · exact Or.inl (example26aRel_iff.mpr (Or.inl ⟨⟨hx0, hxy, hy1⟩, h1, h2⟩))

/-- `example26aRel` is complete on $[0, 1]$. -/
theorem complete_example26aRel :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, example26aRel x y ∨ example26aRel y x := by
  rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩
  rcases le_total x y with hxy | hyx
  · exact complete_example26aRel_of_le hx0 hxy hy1
  · exact (complete_example26aRel_of_le hy0 hyx hx1).symm

/-- `example26aRel` has the $2$-FIP on $[0, 1]$. -/
theorem hasMFIPOn_two_example26aRel : HasMFIPOn (Icc (0 : ℝ) 1) 2 example26aRel :=
  hasMFIPOn_two_of_complete complete_example26aRel

/-- `example26aRel` is not transitive on $[0, 1]$: $0 \succeq_a 1$ and $1 \succeq_a 1/2$, yet
$0 \not\succeq_a 1/2$. -/
theorem not_trans_example26aRel :
    example26aRel 0 1 ∧ example26aRel 1 (1 / 2) ∧ ¬ example26aRel 0 (1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [example26aRel_iff]
    left
    refine ⟨⟨le_rfl, zero_le_one, le_rfl⟩, fun h ↦ ?_, fun h ↦ ?_⟩
    · have hs := congrArg Prod.snd h; norm_num at hs
    · have hf := congrArg Prod.fst h; norm_num at hf
  · rw [example26aRel_iff]
    exact Or.inr (Or.inl rfl)
  · rw [example26aRel_iff]
    rintro (⟨_, hne, _⟩ | h | h)
    · exact hne rfl
    · have hf := congrArg Prod.fst h; norm_num at hf
    · have hs := congrArg Prod.snd h; norm_num at hs

/-- Upper contour set of `example26aRel` at $0$ on $[0, 1]$ is $\{0, 1/2\}$. -/
theorem upperContourSetOn_example26aRel_zero :
    upperContourSetOn (Icc (0 : ℝ) 1) example26aRel 0 = {0, 1 / 2} := by
  ext y
  simp only [mem_upperContourSetOn_iff, mem_Icc, example26aRel_iff, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨hy0, _⟩, ⟨⟨_, hy0', _⟩, _, _⟩ | h | h⟩
    · left; linarith
    · have hs := congrArg Prod.snd h; norm_num at hs
    · right; exact congrArg Prod.fst h
  · rintro (rfl | rfl)
    · refine ⟨⟨le_rfl, zero_le_one⟩, Or.inl ⟨⟨le_rfl, le_rfl, zero_le_one⟩, ?_, ?_⟩⟩
      · intro h; have hs := congrArg Prod.snd h; norm_num at hs
      · intro h; have hf := congrArg Prod.fst h; norm_num at hf
    · exact ⟨⟨by norm_num, by norm_num⟩, Or.inr (Or.inr rfl)⟩

/-- Upper contour set of `example26aRel` at $1/2$ on $[0, 1]$ is $(0, 1/2] \cup \{1\}$. -/
theorem upperContourSetOn_example26aRel_half :
    upperContourSetOn (Icc (0 : ℝ) 1) example26aRel (1 / 2) = Ioc 0 (1 / 2) ∪ {1} := by
  ext y
  simp only [mem_upperContourSetOn_iff, mem_Icc, example26aRel_iff, mem_union, mem_Ioc,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨hy0, _⟩, ⟨⟨_, hyhalf, _⟩, hne1, _⟩ | h | h⟩
    · left
      refine ⟨lt_of_le_of_ne hy0 fun h0 ↦ hne1 (Prod.ext h0.symm rfl), hyhalf⟩
    · right; exact congrArg Prod.fst h
    · have hs := congrArg Prod.snd h; norm_num at hs
  · rintro (⟨hy0, hyhalf⟩ | rfl)
    · refine ⟨⟨hy0.le, by linarith⟩, Or.inl ⟨⟨hy0.le, hyhalf, by norm_num⟩, ?_, ?_⟩⟩
      · intro h; have hf := congrArg Prod.fst h; linarith
      · intro h; have hs := congrArg Prod.snd h; norm_num at hs
    · exact ⟨⟨zero_le_one, le_rfl⟩, Or.inr (Or.inl rfl)⟩

/-- Upper contour set of `example26aRel` at $1$ on $[0, 1]$ is $[0, 1] \setminus \{1/2\}$. -/
theorem upperContourSetOn_example26aRel_one :
    upperContourSetOn (Icc (0 : ℝ) 1) example26aRel 1 = Icc 0 1 \ {1 / 2} := by
  ext y
  simp only [mem_upperContourSetOn_iff, mem_Icc, example26aRel_iff, Set.mem_sdiff,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨hy0, hy1⟩, ⟨_, _, hne2⟩ | h | h⟩
    · exact ⟨⟨hy0, hy1⟩, fun hyh ↦ hne2 (Prod.ext hyh rfl)⟩
    · have hs := congrArg Prod.snd h; norm_num at hs
    · have hs := congrArg Prod.snd h; norm_num at hs
  · rintro ⟨⟨hy0, hy1⟩, hyhalf⟩
    refine ⟨⟨hy0, hy1⟩, Or.inl ⟨⟨hy0, hy1, le_rfl⟩, ?_, fun h ↦ hyhalf (congrArg Prod.fst h)⟩⟩
    intro h; have hs := congrArg Prod.snd h; norm_num at hs

/-- The three-fold intersection $U_a(0) \cap U_a(1/2) \cap U_a(1)$ on $[0, 1]$ is empty. -/
theorem inter_upperContourSetOn_example26aRel_eq_empty :
    upperContourSetOn (Icc (0 : ℝ) 1) example26aRel 0 ∩
      upperContourSetOn (Icc (0 : ℝ) 1) example26aRel (1 / 2) ∩
      upperContourSetOn (Icc (0 : ℝ) 1) example26aRel 1 = ∅ := by
  rw [upperContourSetOn_example26aRel_zero, upperContourSetOn_example26aRel_half,
    upperContourSetOn_example26aRel_one]
  ext y
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_union, mem_Ioc, Set.mem_sdiff,
    mem_empty_iff_false, iff_false]
  rintro ⟨⟨rfl | rfl, h2⟩, _, hnot⟩
  · rcases h2 with ⟨h0, _⟩ | h01
    · exact lt_irrefl (0 : ℝ) h0
    · norm_num at h01
  · exact hnot rfl

/-- `example26aRel` does not have the finite intersection property on $[0, 1]$. -/
theorem not_hasFIPOn_example26aRel : ¬ HasFIPOn (Icc (0 : ℝ) 1) example26aRel := by
  intro h
  obtain ⟨z, hzIcc, hz⟩ := h 3 (by decide) ![0, 1 / 2, 1] (by
    intro i
    fin_cases i <;> norm_num)
  have hz0 : z ∈ upperContourSetOn (Icc (0 : ℝ) 1) example26aRel 0 :=
    mem_upperContourSetOn_iff.mpr ⟨hzIcc, by simpa using hz 0⟩
  have hz1 : z ∈ upperContourSetOn (Icc (0 : ℝ) 1) example26aRel (1 / 2) :=
    mem_upperContourSetOn_iff.mpr ⟨hzIcc, by simpa using hz 1⟩
  have hz2 : z ∈ upperContourSetOn (Icc (0 : ℝ) 1) example26aRel 1 :=
    mem_upperContourSetOn_iff.mpr ⟨hzIcc, by simpa using hz 2⟩
  have hmem : z ∈ (∅ : Set ℝ) :=
    inter_upperContourSetOn_example26aRel_eq_empty ▸ ⟨⟨hz0, hz1⟩, hz2⟩
  exact hmem

/-- The transitive, incomplete relation $\succeq_b$ on $[0, 1]$ defined by
$(0 \le x \le y \le 1/2) \vee (1/2 \le y \le x \le 1)$. -/
def example26bRel (x y : ℝ) : Prop :=
  (0 ≤ x ∧ x ≤ y ∧ y ≤ 1 / 2) ∨ (1 / 2 ≤ y ∧ y ≤ x ∧ x ≤ 1)

/-- Definitional equality expanding `example26bRel`. -/
lemma example26bRel_def (x y : ℝ) :
    example26bRel x y = ((0 ≤ x ∧ x ≤ y ∧ y ≤ 1 / 2) ∨ (1 / 2 ≤ y ∧ y ≤ x ∧ x ≤ 1)) := rfl

@[simp, grind =] lemma example26bRel_iff {x y : ℝ} :
    example26bRel x y ↔ (0 ≤ x ∧ x ≤ y ∧ y ≤ 1 / 2) ∨ (1 / 2 ≤ y ∧ y ≤ x ∧ x ≤ 1) := Iff.rfl

/-- `example26bRel` is transitive on $\mathbb{R}$. -/
theorem isTrans_example26bRel : IsTrans ℝ example26bRel := by
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  rw [example26bRel_iff] at hxy hyz ⊢
  rcases hxy with ⟨hx0, hxy, hyh⟩ | ⟨hyh, hyx, hx1⟩ <;>
    rcases hyz with ⟨_, hyz, hzh⟩ | ⟨hzh, hzy, _⟩
  · exact Or.inl ⟨hx0, hxy.trans hyz, hzh⟩
  · exact Or.inl ⟨hx0, by linarith, by linarith⟩
  · exact Or.inr ⟨hyh.trans hyz, hzh.trans (hyh.trans hyx), hx1⟩
  · exact Or.inr ⟨hzh, hzy.trans hyx, hx1⟩

/-- `example26bRel` is transitive on $[0, 1]$. -/
theorem trans_on_Icc_example26bRel :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      example26bRel x y → example26bRel y z → example26bRel x z :=
  fun x _ y _ z _ ↦ isTrans_example26bRel.trans x y z

/-- For `example26bRel` on $[0, 1]$, $U_b(0) \cap U_b(1) = \emptyset$. -/
theorem inter_upperContourSetOn_example26bRel_eq_empty :
    upperContourSetOn (Icc (0 : ℝ) 1) example26bRel 0 ∩
      upperContourSetOn (Icc (0 : ℝ) 1) example26bRel 1 = ∅ := by
  ext z
  simp only [mem_inter_iff, mem_upperContourSetOn_iff, mem_Icc, example26bRel_iff,
    mem_empty_iff_false, iff_false]
  rintro ⟨⟨_, ⟨_, hz0, _⟩ | ⟨hfalse, _, _⟩⟩, ⟨_, ⟨_, _, hfalse'⟩ | ⟨_, h1z, _⟩⟩⟩ <;> linarith

/-- `example26bRel` does not satisfy the $2$-FIP on $[0, 1]$. -/
theorem not_hasMFIPOn_two_example26bRel : ¬ HasMFIPOn (Icc (0 : ℝ) 1) 2 example26bRel := by
  intro h
  obtain ⟨z, hzIcc, hz⟩ := h ![0, 1] (by
    intro i
    fin_cases i <;> norm_num)
  have hmem : z ∈ upperContourSetOn (Icc (0 : ℝ) 1) example26bRel 0 ∩
      upperContourSetOn (Icc (0 : ℝ) 1) example26bRel 1 :=
    ⟨mem_upperContourSetOn_iff.mpr ⟨hzIcc, by simpa using hz 0⟩,
      mem_upperContourSetOn_iff.mpr ⟨hzIcc, by simpa using hz 1⟩⟩
  rw [inter_upperContourSetOn_example26bRel_eq_empty] at hmem
  exact hmem

/-- `example26bRel` is not complete on $[0, 1]$. -/
theorem not_complete_example26bRel :
    ¬ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, example26bRel x y ∨ example26bRel y x :=
  fun hcomp ↦ not_hasMFIPOn_two_example26bRel (hasMFIPOn_two_of_complete hcomp)

/-- `example26bRel` does not have the finite intersection property on $[0, 1]$. -/
theorem not_hasFIPOn_example26bRel : ¬ HasFIPOn (Icc (0 : ℝ) 1) example26bRel :=
  fun hfip ↦ not_hasMFIPOn_two_example26bRel (hfip 2 (by decide))

end FIPExamples

/-! ### Strict-contour convexity ($\text{convex}^s$) and equivalence under rationality -/

section StrictConvexity

variable {E : Type*}

/-- A binary relation $R$ on a real module $E$ is strictly-contour convex ($\text{convex}^s$) if
every strict upper contour set $U_R^s(x)$ is convex over $\mathbb{R}$. -/
def IsStrictConvexPreferenceRel [AddCommMonoid E] [Module ℝ E] (R : E → E → Prop) : Prop :=
  ∀ x : E, Convex ℝ (strictUpperContourSet R x)

/-- Definitional equality expanding `IsStrictConvexPreferenceRel`. -/
lemma isStrictConvexPreferenceRel_def [AddCommMonoid E] [Module ℝ E] (R : E → E → Prop) :
    IsStrictConvexPreferenceRel R = ∀ x : E, Convex ℝ (strictUpperContourSet R x) := rfl

@[simp, grind =] lemma isStrictConvexPreferenceRel_iff [AddCommMonoid E] [Module ℝ E]
    {R : E → E → Prop} :
    IsStrictConvexPreferenceRel R ↔ ∀ x : E, Convex ℝ (strictUpperContourSet R x) := Iff.rfl

/-- A binary relation $R$ on a real module $E$ is strictly-contour convex ($\text{convex}^s$) on
$S \subseteq E$ if every restricted strict upper contour set $U_{R, S}^s(x)$ is convex over
$\mathbb{R}$ for $x \in S$. -/
def IsStrictConvexPreferenceRelOn [AddCommMonoid E] [Module ℝ E] (S : Set E)
    (R : E → E → Prop) : Prop :=
  ∀ x ∈ S, Convex ℝ (strictUpperContourSetOn S R x)

/-- Definitional equality expanding `IsStrictConvexPreferenceRelOn`. -/
lemma isStrictConvexPreferenceRelOn_def [AddCommMonoid E] [Module ℝ E] (S : Set E)
    (R : E → E → Prop) :
    IsStrictConvexPreferenceRelOn S R = ∀ x ∈ S, Convex ℝ (strictUpperContourSetOn S R x) := rfl

@[simp, grind =] lemma isStrictConvexPreferenceRelOn_iff [AddCommMonoid E] [Module ℝ E]
    {S : Set E} {R : E → E → Prop} :
    IsStrictConvexPreferenceRelOn S R ↔ ∀ x ∈ S, Convex ℝ (strictUpperContourSetOn S R x) :=
  Iff.rfl

@[simp high, grind =] lemma isStrictConvexPreferenceRelOn_univ [AddCommMonoid E] [Module ℝ E]
    {R : E → E → Prop} :
    IsStrictConvexPreferenceRelOn univ R ↔ IsStrictConvexPreferenceRel R := by
  simp only [isStrictConvexPreferenceRelOn_iff, isStrictConvexPreferenceRel_iff, mem_univ,
    forall_const, strictUpperContourSetOn_univ]

@[simp high] lemma isStrictConvexPreferenceRelOn_empty [AddCommMonoid E] [Module ℝ E]
    (R : E → E → Prop) : IsStrictConvexPreferenceRelOn ∅ R := fun _ hx ↦ False.elim hx

/-- On a convex subset $S$ of a real vector space $E$, a rational preference relation $R$ on $S$
has convex weak upper contour sets if and only if it has convex strict upper contour sets
($\text{convex}^s$). -/
theorem IsPreferenceRelOn.isConvexPreferenceRelOn_iff_isStrictConvexPreferenceRelOn
    [AddCommGroup E] [Module ℝ E] {S : Set E} {R : E → E → Prop} (hS : Convex ℝ S)
    (hR : IsPreferenceRelOn S R) :
    IsConvexPreferenceRelOn S R ↔ IsStrictConvexPreferenceRelOn S R := by
  rw [isConvexPreferenceRelOn_iff, isStrictConvexPreferenceRelOn_iff]
  constructor
  · intro hconv x hxS y hy z hz a b ha hb hab
    rcases mem_strictUpperContourSetOn_iff.mp hy with ⟨hyS, hyx⟩
    rcases mem_strictUpperContourSetOn_iff.mp hz with ⟨hzS, hzx⟩
    have hwS : a • y + b • z ∈ S := hS hyS hzS ha hb hab
    refine mem_strictUpperContourSetOn_iff.mpr ⟨hwS, ?_⟩
    rcases hR.complete hyS hzS with hyz | hzy
    · have hyUz : y ∈ upperContourSetOn S R z := mem_upperContourSetOn_iff.mpr ⟨hyS, hyz⟩
      have hzUz : z ∈ upperContourSetOn S R z := mem_upperContourSetOn_iff.mpr ⟨hzS, hR.refl hzS⟩
      have hwz : R (a • y + b • z) z :=
        (mem_upperContourSetOn_iff.mp (hconv z hzS hyUz hzUz ha hb hab)).2
      exact strictPart_iff.mpr
        ⟨hR.trans hwS hzS hxS hwz (strictPart_iff.mp hzx).1,
          fun hxw ↦ (strictPart_iff.mp hzx).2 (hR.trans hxS hwS hzS hxw hwz)⟩
    · have hyUy : y ∈ upperContourSetOn S R y := mem_upperContourSetOn_iff.mpr ⟨hyS, hR.refl hyS⟩
      have hzUy : z ∈ upperContourSetOn S R y := mem_upperContourSetOn_iff.mpr ⟨hzS, hzy⟩
      have hwy : R (a • y + b • z) y :=
        (mem_upperContourSetOn_iff.mp (hconv y hyS hyUy hzUy ha hb hab)).2
      exact strictPart_iff.mpr
        ⟨hR.trans hwS hyS hxS hwy (strictPart_iff.mp hyx).1,
          fun hxw ↦ (strictPart_iff.mp hyx).2 (hR.trans hxS hwS hyS hxw hwy)⟩
  · intro hsconv x hxS y hy z hz a b ha hb hab
    rcases mem_upperContourSetOn_iff.mp hy with ⟨hyS, hyx⟩
    rcases mem_upperContourSetOn_iff.mp hz with ⟨hzS, hzx⟩
    let w := a • y + b • z
    have hwS : w ∈ S := hS hyS hzS ha hb hab
    refine mem_upperContourSetOn_iff.mpr ⟨hwS, ?_⟩
    by_contra hnot
    have hxw : StrictPart R x w := by
      rcases hR.complete hxS hwS with hxw' | hwx'
      · exact strictPart_iff.mpr ⟨hxw', hnot⟩
      · exact (hnot hwx').elim
    have hyUw : y ∈ strictUpperContourSetOn S R w :=
      mem_strictUpperContourSetOn_iff.mpr ⟨hyS, strictPart_iff.mpr
        ⟨hR.trans hyS hxS hwS hyx (strictPart_iff.mp hxw).1,
          fun hwy ↦ (strictPart_iff.mp hxw).2 (hR.trans hwS hyS hxS hwy hyx)⟩⟩
    have hzUw : z ∈ strictUpperContourSetOn S R w :=
      mem_strictUpperContourSetOn_iff.mpr ⟨hzS, strictPart_iff.mpr
        ⟨hR.trans hzS hxS hwS hzx (strictPart_iff.mp hxw).1,
          fun hwz ↦ (strictPart_iff.mp hxw).2 (hR.trans hwS hzS hxS hwz hzx)⟩⟩
    have hww : w ∈ strictUpperContourSetOn S R w :=
      hsconv w hwS hyUw hzUw ha hb hab
    exact (strictPart_iff.mp (mem_strictUpperContourSetOn_iff.mp hww).2).2
      (strictPart_iff.mp (mem_strictUpperContourSetOn_iff.mp hww).2).1

/-- For a rational preference relation $R$ on a real vector space $E$, weak-contour convexity and
strict-contour convexity ($\text{convex}^s$) are equivalent. -/
theorem IsPreferenceRel.isConvexPreferenceRel_iff_isStrictConvexPreferenceRel
    [AddCommGroup E] [Module ℝ E] {R : E → E → Prop} (hR : IsPreferenceRel R) :
    IsConvexPreferenceRel R ↔ IsStrictConvexPreferenceRel R := by
  rw [← isConvexPreferenceRelOn_univ, ← isStrictConvexPreferenceRelOn_univ]
  exact IsPreferenceRelOn.isConvexPreferenceRelOn_iff_isStrictConvexPreferenceRelOn
    (hR := isPreferenceRelOn_univ.mpr hR)
    convex_univ

end StrictConvexity

/-! ### Separation examples for convexity vs. strict-contour convexity -/

section ConvexityExamples

/-- The non-rational relation on $[0, 1]$ defined by $x \succeq y \iff x = 0 \vee y = x$, which is
$\text{convex}^s$ on $[0, 1]$ without being convex on $[0, 1]$. -/
def example28Rel (x y : ℝ) : Prop := x = 0 ∨ y = x

/-- Definitional equality expanding `example28Rel`. -/
lemma example28Rel_def (x y : ℝ) : example28Rel x y = (x = 0 ∨ y = x) := rfl

@[simp, grind =]
lemma example28Rel_iff {x y : ℝ} : example28Rel x y ↔ x = 0 ∨ y = x := Iff.rfl

/-- For `example28Rel` and $x \in [0, 1]$, the restricted upper contour set on $[0, 1]$ is
$\{0, x\}$. -/
theorem upperContourSetOn_example28Rel {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    upperContourSetOn (Icc (0 : ℝ) 1) example28Rel x = {0, x} := by
  ext y
  simp only [mem_upperContourSetOn_iff, example28Rel_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl | hxy⟩
    · exact Or.inl rfl
    · exact Or.inr hxy.symm
  · rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, zero_le_one⟩, Or.inl rfl⟩
    · exact ⟨hx, Or.inr rfl⟩

/-- `example28Rel` is not convex on $[0, 1]$. -/
theorem not_isConvexPreferenceRelOn_example28Rel :
    ¬ IsConvexPreferenceRelOn (Icc (0 : ℝ) 1) example28Rel := by
  intro hconv
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hc := isConvexPreferenceRelOn_iff.mp hconv 1 h1
  rw [upperContourSetOn_example28Rel h1] at hc
  have hmem := hc (by simp : (0 : ℝ) ∈ ({0, 1} : Set ℝ)) (by simp : (1 : ℝ) ∈ ({0, 1} : Set ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at hmem

/-- For `example28Rel` and $x \in [0, 1]$, the restricted strict upper contour set on $[0, 1]$ is
$\emptyset$ when $x = 0$ and $\{0\}$ otherwise. -/
theorem strictUpperContourSetOn_example28Rel {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    strictUpperContourSetOn (Icc (0 : ℝ) 1) example28Rel x = if x = 0 then ∅ else {0} := by
  split_ifs with hx0
  · subst hx0
    ext y
    rw [mem_strictUpperContourSetOn_iff, strictPart_iff, example28Rel_iff, example28Rel_iff]
    constructor
    · rintro ⟨_, _, hnot⟩
      exact (hnot (Or.inl rfl)).elim
    · exact False.elim
  · ext y
    rw [mem_strictUpperContourSetOn_iff, strictPart_iff, example28Rel_iff, example28Rel_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨rfl | hxy, hnot⟩⟩
      · rfl
      · exact (hnot (Or.inr hxy.symm)).elim
    · rintro rfl
      refine ⟨⟨le_rfl, zero_le_one⟩, Or.inl rfl, ?_⟩
      rintro (h | h)
      · exact hx0 h
      · exact hx0 h.symm

/-- `example28Rel` is $\text{convex}^s$ (`IsStrictConvexPreferenceRelOn`) on $[0, 1]$. -/
theorem isStrictConvexPreferenceRelOn_example28Rel :
    IsStrictConvexPreferenceRelOn (Icc (0 : ℝ) 1) example28Rel := by
  rw [isStrictConvexPreferenceRelOn_iff]
  intro x hx
  rw [strictUpperContourSetOn_example28Rel hx]
  split_ifs
  · exact convex_empty
  · exact convex_singleton 0

/-- The non-rational relation on $[0, 1]$ defined by
$x \succeq y \iff y = 0 \vee (y \in (0, 1] \setminus \{1/2\} \wedge x = y) \vee
(y = 1/2 \wedge x = 0)$, which is convex on $[0, 1]$ without being $\text{convex}^s$ on
$[0, 1]$. -/
def example29Rel (x y : ℝ) : Prop :=
  y = 0 ∨ (y ∈ Ioc (0 : ℝ) 1 \ {1 / 2} ∧ x = y) ∨ (y = 1 / 2 ∧ x = 0)

/-- Definitional equality expanding `example29Rel`. -/
lemma example29Rel_def (x y : ℝ) :
    example29Rel x y =
      (y = 0 ∨ (y ∈ Ioc (0 : ℝ) 1 \ {1 / 2} ∧ x = y) ∨ (y = 1 / 2 ∧ x = 0)) := rfl

@[simp, grind =]
lemma example29Rel_iff {x y : ℝ} :
    example29Rel x y ↔
      y = 0 ∨ (y ∈ Ioc (0 : ℝ) 1 \ {1 / 2} ∧ x = y) ∨ (y = 1 / 2 ∧ x = 0) := Iff.rfl

/-- Explicit formula for the restricted upper contour set of `example29Rel` on $[0, 1]$: $[0, 1]$
at $x = 0$, $\{0\}$ at $x = 1/2$, and $\{x\}$ otherwise. -/
theorem upperContourSetOn_example29Rel {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    upperContourSetOn (Icc (0 : ℝ) 1) example29Rel x =
      if x = 0 then Icc 0 1 else if x = 1 / 2 then {0} else {x} := by
  rcases hx with ⟨hx0, hx1⟩
  split_ifs with hz hh
  · subst hz
    ext y
    simp only [mem_upperContourSetOn_iff, example29Rel_iff, true_or, and_true]
  · subst hh
    ext y
    rw [mem_upperContourSetOn_iff, example29Rel_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, h0 | ⟨⟨_, hne⟩, _⟩ | ⟨_, hy0⟩⟩
      · norm_num at h0
      · exact (hne (mem_singleton_iff.mpr rfl)).elim
      · exact hy0
    · rintro rfl
      exact ⟨⟨le_rfl, zero_le_one⟩, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · have hxIoc : x ∈ Ioc (0 : ℝ) 1 \ {1 / 2} :=
      ⟨⟨lt_of_le_of_ne hx0 (Ne.symm hz), hx1⟩, hh⟩
    ext y
    rw [mem_upperContourSetOn_iff, example29Rel_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, h0 | ⟨_, rfl⟩ | ⟨hh', _⟩⟩
      · exact (hz h0).elim
      · rfl
      · exact (hh hh').elim
    · rintro rfl
      exact ⟨⟨hx0, hx1⟩, Or.inr (Or.inl ⟨hxIoc, rfl⟩)⟩

/-- Explicit formula for the restricted strict upper contour set of `example29Rel` on $[0, 1]$:
$(0, 1/2) \cup (1/2, 1]$ at $x = 0$ and $\emptyset$ for $x \in (0, 1]$. -/
theorem strictUpperContourSetOn_example29Rel {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    strictUpperContourSetOn (Icc (0 : ℝ) 1) example29Rel x =
      if x = 0 then Ioo 0 (1 / 2) ∪ Ioc (1 / 2) 1 else ∅ := by
  rcases hx with ⟨hx0, hx1⟩
  split_ifs with hz
  · subst hz
    ext y
    rw [mem_strictUpperContourSetOn_iff, strictPart_iff, example29Rel_iff, example29Rel_iff,
      mem_Icc, mem_union, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨⟨hy0, hy1⟩, _, hnot⟩
      have hy_ne0 : y ≠ 0 := fun hyz ↦ hnot (Or.inl hyz)
      have hy_ne_half : y ≠ 1 / 2 := fun hyh ↦ hnot (Or.inr (Or.inr ⟨hyh, rfl⟩))
      have hy_pos : 0 < y := lt_of_le_of_ne hy0 hy_ne0.symm
      rcases lt_trichotomy y (1 / 2) with hlt | heq | hgt
      · exact Or.inl ⟨hy_pos, hlt⟩
      · exact (hy_ne_half heq).elim
      · exact Or.inr ⟨hgt, hy1⟩
    · rintro (⟨hy0, hyh⟩ | ⟨hyh, hy1⟩)
      · refine ⟨⟨hy0.le, by linarith⟩, Or.inl rfl, ?_⟩
        rintro (rfl | ⟨_, h0y⟩ | ⟨rfl, _⟩) <;> linarith
      · refine ⟨⟨by linarith, hy1⟩, Or.inl rfl, ?_⟩
        rintro (rfl | ⟨_, h0y⟩ | ⟨rfl, _⟩) <;> linarith
  · ext y
    rw [mem_strictUpperContourSetOn_iff, strictPart_iff, example29Rel_iff, example29Rel_iff]
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨_, ⟨h0 | ⟨hxIoc, rfl⟩ | ⟨rfl, rfl⟩, hnot⟩⟩
    · exact hz h0
    · exact hnot (Or.inr (Or.inl ⟨hxIoc, rfl⟩))
    · exact hnot (Or.inl rfl)

/-- `example29Rel` is convex on $[0, 1]$ (`IsConvexPreferenceRelOn`) yet fails strict-contour
convexity (`IsStrictConvexPreferenceRelOn`) on $[0, 1]$. -/
theorem isConvexPreferenceRelOn_and_not_isStrictConvexPreferenceRelOn_example29Rel :
    IsConvexPreferenceRelOn (Icc (0 : ℝ) 1) example29Rel ∧
      ¬ IsStrictConvexPreferenceRelOn (Icc (0 : ℝ) 1) example29Rel := by
  constructor
  · rw [isConvexPreferenceRelOn_iff]
    intro x hx
    rw [upperContourSetOn_example29Rel hx]
    split_ifs
    · exact convex_Icc 0 1
    · exact convex_singleton 0
    · exact convex_singleton x
  · intro hsconv
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hc := isStrictConvexPreferenceRelOn_iff.mp hsconv 0 h0
    rw [strictUpperContourSetOn_example29Rel h0, ite_eq_left rfl] at hc
    have h14 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) ∪ Ioc (1 / 2) 1 :=
      Or.inl ⟨by norm_num, by norm_num⟩
    have h34 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) ∪ Ioc (1 / 2) 1 :=
      Or.inr ⟨by norm_num, by norm_num⟩
    have hmid := hc h14 h34 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    norm_num at hmid

end ConvexityExamples

/-! ### Topological semicontinuity of binary relations and correspondences -/

section SemicontinuityAndCorrespondences

section BinaryRelationSemicontinuity

variable {X : Type*} [TopologicalSpace X]

/-- A binary relation $R$ on a topological space $X$ is upper semicontinuous if every strict lower
contour set $L_R^s(x) = \{y \in X \mid x \succ_R y\}$ is open in $X$. -/
def IsUpperSemicontinuousRel (R : X → X → Prop) : Prop :=
  ∀ x : X, IsOpen (strictLowerContourSet R x)

/-- Definitional equality expanding `IsUpperSemicontinuousRel`. -/
lemma isUpperSemicontinuousRel_def (R : X → X → Prop) :
    IsUpperSemicontinuousRel R = ∀ x : X, IsOpen (strictLowerContourSet R x) := rfl

@[simp, grind =] lemma isUpperSemicontinuousRel_iff {R : X → X → Prop} :
    IsUpperSemicontinuousRel R ↔ ∀ x : X, IsOpen (strictLowerContourSet R x) := Iff.rfl

/-- A binary relation $R$ on a topological space $X$ is lower semicontinuous if every strict upper
contour set $U_R^s(x) = \{y \in X \mid y \succ_R x\}$ is open in $X$. -/
def IsLowerSemicontinuousRel (R : X → X → Prop) : Prop :=
  ∀ x : X, IsOpen (strictUpperContourSet R x)

/-- Definitional equality expanding `IsLowerSemicontinuousRel`. -/
lemma isLowerSemicontinuousRel_def (R : X → X → Prop) :
    IsLowerSemicontinuousRel R = ∀ x : X, IsOpen (strictUpperContourSet R x) := rfl

@[simp, grind =] lemma isLowerSemicontinuousRel_iff {R : X → X → Prop} :
    IsLowerSemicontinuousRel R ↔ ∀ x : X, IsOpen (strictUpperContourSet R x) := Iff.rfl

/-- A binary relation $R$ on a topological space $X$ is continuous (in the strict-contour sense) if
it is both upper and lower semicontinuous. -/
def IsContinuousRel (R : X → X → Prop) : Prop :=
  IsUpperSemicontinuousRel R ∧ IsLowerSemicontinuousRel R

/-- Definitional equality expanding `IsContinuousRel`. -/
lemma isContinuousRel_def (R : X → X → Prop) :
    IsContinuousRel R = (IsUpperSemicontinuousRel R ∧ IsLowerSemicontinuousRel R) := rfl

@[simp, grind =] lemma isContinuousRel_iff {R : X → X → Prop} :
    IsContinuousRel R ↔ IsUpperSemicontinuousRel R ∧ IsLowerSemicontinuousRel R := Iff.rfl

/-- Upper semicontinuity of `flip R` is equivalent to lower semicontinuity of $R$. -/
@[grind =] lemma isUpperSemicontinuousRel_flip_iff {R : X → X → Prop} :
    IsUpperSemicontinuousRel (flip R) ↔ IsLowerSemicontinuousRel R := by
  simp only [isUpperSemicontinuousRel_iff, isLowerSemicontinuousRel_iff, strictLowerContourSet_flip]

/-- Lower semicontinuity of `flip R` is equivalent to upper semicontinuity of $R$. -/
@[grind =] lemma isLowerSemicontinuousRel_flip_iff {R : X → X → Prop} :
    IsLowerSemicontinuousRel (flip R) ↔ IsUpperSemicontinuousRel R := by
  simp only [isLowerSemicontinuousRel_iff, isUpperSemicontinuousRel_iff, strictUpperContourSet_flip]

/-- Strict-contour continuity is invariant under `flip`. -/
@[grind =] lemma isContinuousRel_flip_iff {R : X → X → Prop} :
    IsContinuousRel (flip R) ↔ IsContinuousRel R := by
  simp only [isContinuousRel_iff, isUpperSemicontinuousRel_flip_iff,
    isLowerSemicontinuousRel_flip_iff, and_comm]

/-- A binary relation $R$ on $X$ is upper semicontinuous on $S \subseteq X$ if its pullback to the
subspace $S$ is upper semicontinuous. -/
def IsUpperSemicontinuousRelOn (S : Set X) (R : X → X → Prop) : Prop :=
  IsUpperSemicontinuousRel (InvImage R (Subtype.val : S → X))

/-- Definitional equality expanding `IsUpperSemicontinuousRelOn`. -/
lemma isUpperSemicontinuousRelOn_def (S : Set X) (R : X → X → Prop) :
    IsUpperSemicontinuousRelOn S R =
      IsUpperSemicontinuousRel (InvImage R (Subtype.val : S → X)) := rfl

@[simp, grind =] lemma isUpperSemicontinuousRelOn_iff {S : Set X} {R : X → X → Prop} :
    IsUpperSemicontinuousRelOn S R ↔
      IsUpperSemicontinuousRel (InvImage R (Subtype.val : S → X)) := Iff.rfl

/-- A binary relation $R$ on $X$ is lower semicontinuous on $S \subseteq X$ if its pullback to the
subspace $S$ is lower semicontinuous. -/
def IsLowerSemicontinuousRelOn (S : Set X) (R : X → X → Prop) : Prop :=
  IsLowerSemicontinuousRel (InvImage R (Subtype.val : S → X))

/-- Definitional equality expanding `IsLowerSemicontinuousRelOn`. -/
lemma isLowerSemicontinuousRelOn_def (S : Set X) (R : X → X → Prop) :
    IsLowerSemicontinuousRelOn S R =
      IsLowerSemicontinuousRel (InvImage R (Subtype.val : S → X)) := rfl

@[simp, grind =] lemma isLowerSemicontinuousRelOn_iff {S : Set X} {R : X → X → Prop} :
    IsLowerSemicontinuousRelOn S R ↔
      IsLowerSemicontinuousRel (InvImage R (Subtype.val : S → X)) := Iff.rfl

/-- A binary relation $R$ on $X$ is continuous on $S \subseteq X$ if its pullback to the subspace
$S$ is continuous. -/
def IsContinuousRelOn (S : Set X) (R : X → X → Prop) : Prop :=
  IsContinuousRel (InvImage R (Subtype.val : S → X))

/-- Definitional equality expanding `IsContinuousRelOn`. -/
lemma isContinuousRelOn_def (S : Set X) (R : X → X → Prop) :
    IsContinuousRelOn S R = IsContinuousRel (InvImage R (Subtype.val : S → X)) := rfl

@[simp, grind =] lemma isContinuousRelOn_iff {S : Set X} {R : X → X → Prop} :
    IsContinuousRelOn S R ↔
      IsUpperSemicontinuousRelOn S R ∧ IsLowerSemicontinuousRelOn S R := Iff.rfl

@[grind =] lemma isUpperSemicontinuousRelOn_flip_iff {S : Set X} {R : X → X → Prop} :
    IsUpperSemicontinuousRelOn S (flip R) ↔ IsLowerSemicontinuousRelOn S R :=
  isUpperSemicontinuousRel_flip_iff (R := InvImage R (Subtype.val : S → X))

@[grind =] lemma isLowerSemicontinuousRelOn_flip_iff {S : Set X} {R : X → X → Prop} :
    IsLowerSemicontinuousRelOn S (flip R) ↔ IsUpperSemicontinuousRelOn S R :=
  isLowerSemicontinuousRel_flip_iff (R := InvImage R (Subtype.val : S → X))

@[grind =] lemma isContinuousRelOn_flip_iff {S : Set X} {R : X → X → Prop} :
    IsContinuousRelOn S (flip R) ↔ IsContinuousRelOn S R :=
  isContinuousRel_flip_iff (R := InvImage R (Subtype.val : S → X))

@[simp high, grind =] lemma isUpperSemicontinuousRelOn_univ {R : X → X → Prop} :
    IsUpperSemicontinuousRelOn univ R ↔ IsUpperSemicontinuousRel R := by
  have hc : Continuous (fun y : X ↦ (⟨y, mem_univ y⟩ : (univ : Set X))) :=
    continuous_id.subtype_mk mem_univ
  exact ⟨fun h x ↦ (h ⟨x, mem_univ x⟩).preimage hc,
    fun h x ↦ (h x.1).preimage continuous_subtype_val⟩

@[simp high, grind =] lemma isLowerSemicontinuousRelOn_univ {R : X → X → Prop} :
    IsLowerSemicontinuousRelOn univ R ↔ IsLowerSemicontinuousRel R := by
  rw [← isUpperSemicontinuousRelOn_flip_iff, isUpperSemicontinuousRelOn_univ,
    isUpperSemicontinuousRel_flip_iff]

@[simp high, grind =] lemma isContinuousRelOn_univ {R : X → X → Prop} :
    IsContinuousRelOn univ R ↔ IsContinuousRel R := by
  simp only [isContinuousRelOn_iff, isContinuousRel_iff, isUpperSemicontinuousRelOn_univ,
    isLowerSemicontinuousRelOn_univ]

@[simp high] lemma isUpperSemicontinuousRelOn_empty (R : X → X → Prop) :
    IsUpperSemicontinuousRelOn ∅ R := fun x ↦ False.elim x.2

@[simp high] lemma isLowerSemicontinuousRelOn_empty (R : X → X → Prop) :
    IsLowerSemicontinuousRelOn ∅ R := fun x ↦ False.elim x.2

@[simp high] lemma isContinuousRelOn_empty (R : X → X → Prop) :
    IsContinuousRelOn ∅ R :=
  ⟨isUpperSemicontinuousRelOn_empty R, isLowerSemicontinuousRelOn_empty R⟩

/-- For a total binary relation $R$, upper semicontinuity holds if and only if every weak upper
contour set $U_R(x)$ is closed in $X$. -/
theorem isUpperSemicontinuousRel_iff_isClosed_upperContourSet {R : X → X → Prop} [Std.Total R] :
    IsUpperSemicontinuousRel R ↔ ∀ x : X, IsClosed (upperContourSet R x) := by
  rw [isUpperSemicontinuousRel_iff]
  refine forall_congr' fun x ↦ ?_
  rw [strictLowerContourSet_eq_compl_upperContourSet R x, isOpen_compl_iff]

/-- Explicit completeness hypothesis form of
`isUpperSemicontinuousRel_iff_isClosed_upperContourSet`. -/
lemma isUpperSemicontinuousRel_iff_isClosed_upperContourSet_of_complete {R : X → X → Prop}
    (hcomp : ∀ x y : X, R x y ∨ R y x) :
    IsUpperSemicontinuousRel R ↔ ∀ x : X, IsClosed (upperContourSet R x) := by
  have : Std.Total R := ⟨hcomp⟩
  exact isUpperSemicontinuousRel_iff_isClosed_upperContourSet

/-- For a total binary relation $R$, lower semicontinuity holds if and only if every weak lower
contour set $L_R(x)$ is closed in $X$. -/
theorem isLowerSemicontinuousRel_iff_isClosed_lowerContourSet {R : X → X → Prop} [Std.Total R] :
    IsLowerSemicontinuousRel R ↔ ∀ x : X, IsClosed (lowerContourSet R x) := by
  rw [isLowerSemicontinuousRel_iff]
  refine forall_congr' fun x ↦ ?_
  rw [strictUpperContourSet_eq_compl_lowerContourSet R x, isOpen_compl_iff]

/-- Explicit completeness hypothesis form of
`isLowerSemicontinuousRel_iff_isClosed_lowerContourSet`. -/
lemma isLowerSemicontinuousRel_iff_isClosed_lowerContourSet_of_complete {R : X → X → Prop}
    (hcomp : ∀ x y : X, R x y ∨ R y x) :
    IsLowerSemicontinuousRel R ↔ ∀ x : X, IsClosed (lowerContourSet R x) := by
  have : Std.Total R := ⟨hcomp⟩
  exact isLowerSemicontinuousRel_iff_isClosed_lowerContourSet

/-- For a total binary relation $R$, strict-contour continuity (`IsContinuousRel R`) coincides with
weak-contour preference continuity (`IsContinuousPreferenceRel R`). -/
theorem isContinuousRel_iff_isContinuousPreferenceRel {R : X → X → Prop} [Std.Total R] :
    IsContinuousRel R ↔ IsContinuousPreferenceRel R := by
  rw [isContinuousRel_iff, isUpperSemicontinuousRel_iff_isClosed_upperContourSet,
    isLowerSemicontinuousRel_iff_isClosed_lowerContourSet, isContinuousPreferenceRel_iff,
    forall_and]

/-- Explicit completeness hypothesis form of
`isContinuousRel_iff_isContinuousPreferenceRel`. -/
lemma isContinuousRel_iff_isContinuousPreferenceRel_of_complete {R : X → X → Prop}
    (hcomp : ∀ x y : X, R x y ∨ R y x) :
    IsContinuousRel R ↔ IsContinuousPreferenceRel R := by
  have : Std.Total R := ⟨hcomp⟩
  exact isContinuousRel_iff_isContinuousPreferenceRel

/-- A correspondence $T : V \to \mathrm{Set}\, W$ between topological spaces is closed if its graph
$\{(v, w) \in V \times W \mid w \in T(v)\}$ is closed in $V \times W$. -/
def IsClosedRelGraph {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    (T : V → Set W) : Prop :=
  IsClosed {p : V × W | p.2 ∈ T p.1}

/-- Definitional equality expanding `IsClosedRelGraph`. -/
lemma isClosedRelGraph_def {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    (T : V → Set W) :
    IsClosedRelGraph T = IsClosed {p : V × W | p.2 ∈ T p.1} := rfl

@[simp, grind =]
lemma isClosedRelGraph_iff {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    {T : V → Set W} :
    IsClosedRelGraph T ↔ IsClosed {p : V × W | p.2 ∈ T p.1} := Iff.rfl

/-- If $T : V \to \mathrm{Set}\, W$ from a first-countable space $V$ into a proper pseudometric
space $W$ has bounded range $\bigcup_{x \in V} T(x)$ and closed graph, then $T$ is upper
hemicontinuous. -/
theorem IsClosedRelGraph.upperHemicontinuous_of_isBounded_iUnion
    {V W : Type*} [TopologicalSpace V] [FirstCountableTopology V]
    [PseudoMetricSpace W] [ProperSpace W] {T : V → Set W}
    (hbdd : Bornology.IsBounded (⋃ x : V, T x)) (hcl : IsClosedRelGraph T) :
    UpperHemicontinuous T := by
  rw [upperHemicontinuous_iff]
  intro x₀
  refine UpperHemicontinuousAt.of_sequences (K := closure (⋃ x : V, T x))
    hbdd.isCompact_closure.isSeqCompact
    (Eventually.of_forall fun x ↦ (subset_iUnion T x).trans subset_closure)
    fun x hx y hy y₀ hy₀ ↦ ?_
  have hmem : ∀ n : ℕ, (x n, y n) ∈ {p : V × W | p.2 ∈ T p.1} := hy
  exact (isClosedRelGraph_iff.mp hcl).isSeqClosed hmem (hx.prodMk_nhds hy₀)

/-- Upper semicontinuity of a binary relation $R$ on $X$ holds if and only if its strict upper
contour correspondence $U_R^s : X \to \mathrm{Set}\, X$ has open fibres (`HasOpenLowerSections`). -/
theorem isUpperSemicontinuousRel_iff_hasOpenLowerSections_strictUpperContourSet
    {R : X → X → Prop} :
    IsUpperSemicontinuousRel R ↔ HasOpenLowerSections (strictUpperContourSet R) := by
  rw [isUpperSemicontinuousRel_iff, hasOpenLowerSections_iff_isOpen]
  refine forall_congr' fun y ↦ ?_
  have heq : {x : X | y ∈ strictUpperContourSet R x} = strictLowerContourSet R y := by
    ext x
    simp only [mem_ofPred, mem_strictUpperContourSet_iff, mem_strictLowerContourSet_iff]
  rw [heq]

/-- If $R$ is an upper semicontinuous binary relation on $X$, then its strict upper contour
correspondence $U_R^s$ is lower hemicontinuous. -/
theorem IsUpperSemicontinuousRel.lowerHemicontinuous_strictUpperContourSet
    {R : X → X → Prop} (hR : IsUpperSemicontinuousRel R) :
    LowerHemicontinuous (strictUpperContourSet R) :=
  (isUpperSemicontinuousRel_iff_hasOpenLowerSections_strictUpperContourSet.mp
    hR).lowerHemicontinuous

/-- Lower semicontinuity of a binary relation $R$ on $X$ holds if and only if its strict lower
contour correspondence $L_R^s : X \to \mathrm{Set}\, X$ has open fibres (`HasOpenLowerSections`). -/
theorem isLowerSemicontinuousRel_iff_hasOpenLowerSections_strictLowerContourSet
    {R : X → X → Prop} :
    IsLowerSemicontinuousRel R ↔ HasOpenLowerSections (strictLowerContourSet R) := by
  rw [isLowerSemicontinuousRel_iff, hasOpenLowerSections_iff_isOpen]
  refine forall_congr' fun y ↦ ?_
  have heq : {x : X | y ∈ strictLowerContourSet R x} = strictUpperContourSet R y := by
    ext x
    simp only [mem_ofPred, mem_strictLowerContourSet_iff, mem_strictUpperContourSet_iff]
  rw [heq]

/-- If $R$ is a lower semicontinuous binary relation on $X$, then its strict lower contour
correspondence $L_R^s$ is lower hemicontinuous. -/
theorem IsLowerSemicontinuousRel.lowerHemicontinuous_strictLowerContourSet
    {R : X → X → Prop} (hR : IsLowerSemicontinuousRel R) :
    LowerHemicontinuous (strictLowerContourSet R) :=
  (isLowerSemicontinuousRel_iff_hasOpenLowerSections_strictLowerContourSet.mp
    hR).lowerHemicontinuous

end BinaryRelationSemicontinuity

/-! ### Counterexample to upper hemicontinuity of $L^s$ under lower semicontinuity -/

/-- The usual weak inequality $(\cdot \ge \cdot)$ on $\mathbb{R}$ is continuous (in particular
lower semicontinuous), yet its strict lower contour correspondence $L^s(x) = (-\infty, x)$ is not
upper hemicontinuous. -/
theorem not_upperHemicontinuous_strictLowerContourSet_ge :
    IsContinuousRel (· ≥ · : ℝ → ℝ → Prop) ∧
      ¬ UpperHemicontinuous (strictLowerContourSet (· ≥ · : ℝ → ℝ → Prop)) := by
  have hL : ∀ x : ℝ, strictLowerContourSet (· ≥ · : ℝ → ℝ → Prop) x = Iio x := by
    intro x
    ext y
    simp only [mem_strictLowerContourSet_iff, strictPart_iff, ge_iff_le, not_le, mem_Iio]
    exact ⟨fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ ⟨hlt.le, hlt⟩⟩
  have hU : ∀ x : ℝ, strictUpperContourSet (· ≥ · : ℝ → ℝ → Prop) x = Ioi x := by
    intro x
    ext y
    simp only [mem_strictUpperContourSet_iff, strictPart_iff, ge_iff_le, not_le, mem_Ioi]
    exact ⟨fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ ⟨hlt.le, hlt⟩⟩
  refine ⟨⟨fun x ↦ hL x ▸ isOpen_Iio, fun x ↦ hU x ▸ isOpen_Ioi⟩, fun huhc ↦ ?_⟩
  have hev : ∀ᶠ x' in 𝓝 (0 : ℝ),
      strictLowerContourSet (· ≥ · : ℝ → ℝ → Prop) x' ⊆ Iio (0 : ℝ) :=
    huhc.forall_isOpen 0 (Iio 0) isOpen_Iio (by rw [hL 0])
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hsub⟩ := hev
  have hdist : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have hmem : (0 : ℝ) ∈ strictLowerContourSet (· ≥ · : ℝ → ℝ → Prop) (ε / 2) := by
    rw [hL (ε / 2), mem_Iio]
    linarith
  have hlt := hsub hdist hmem
  exact lt_irrefl (0 : ℝ) hlt

/-- On $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`), coordinatewise $(\cdot \ge \cdot)$ is continuous
(in particular lower semicontinuous), yet its strict lower contour correspondence is not upper
hemicontinuous. -/
theorem not_upperHemicontinuous_strictLowerContourSet_euclideanSpace_one :
    let R : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Prop := fun x y ↦ x 0 ≥ y 0
    IsContinuousRel R ∧ ¬ UpperHemicontinuous (strictLowerContourSet R) := by
  intro R
  let c : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have hc : Continuous c := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hL : ∀ x, strictLowerContourSet R x = c ⁻¹' Iio (c x) := by
    intro x
    ext y
    simp only [mem_strictLowerContourSet_iff, strictPart_iff, R, c, ge_iff_le, not_le,
      mem_preimage, mem_Iio]
    exact ⟨fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ ⟨hlt.le, hlt⟩⟩
  have hU : ∀ x, strictUpperContourSet R x = c ⁻¹' Ioi (c x) := by
    intro x
    ext y
    simp only [mem_strictUpperContourSet_iff, strictPart_iff, R, c, ge_iff_le, not_le,
      mem_preimage, mem_Ioi]
    exact ⟨fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ ⟨hlt.le, hlt⟩⟩
  refine ⟨⟨fun x ↦ hL x ▸ isOpen_Iio.preimage hc, fun x ↦ hU x ▸ isOpen_Ioi.preimage hc⟩,
    fun huhc ↦ ?_⟩
  have hev : ∀ᶠ x' in 𝓝 (0 : EuclideanSpace ℝ (Fin 1)),
      strictLowerContourSet R x' ⊆ c ⁻¹' Iio 0 :=
    huhc.forall_isOpen 0 (c ⁻¹' Iio 0) (isOpen_Iio.preimage hc) (by simp [hL 0, c])
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hsub⟩ := hev
  let x' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ ε / 2)
  have hx'0 : c x' = ε / 2 := rfl
  have hdist : dist x' 0 < ε := by
    rw [dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs]
    change √((ε / 2) ^ 2) < ε
    rw [Real.sqrt_sq (half_pos hε).le]
    linarith
  have hmem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ strictLowerContourSet R x' := by
    rw [hL x', hx'0, mem_preimage, mem_Iio]
    simp only [c, PiLp.zero_apply]
    linarith
  have hlt : c (0 : EuclideanSpace ℝ (Fin 1)) < 0 := hsub hdist hmem
  simp only [c, PiLp.zero_apply, lt_self_iff_false] at hlt

end SemicontinuityAndCorrespondences

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness on $\mathbb{R}$: the usual order $(\cdot \ge \cdot)$ is a non-degenerate
rational, weak- and strict-contour convex, continuous binary relation satisfying the finite
intersection property. -/
theorem exists_nondegenerate_preliminaries_witness :
    ∃ R : ℝ → ℝ → Prop,
      IsPreferenceRel R ∧ HasFIP R ∧ IsConvexPreferenceRel R ∧
        IsStrictConvexPreferenceRel R ∧ IsContinuousRel R ∧
        StrictPart R 1 0 ∧ ¬ StrictPart R 0 1 := by
  let R : ℝ → ℝ → Prop := (· ≥ ·)
  have hrep : RepresentsPreference R id := representsPreference_iff.mpr fun _ _ ↦ Iff.rfl
  have hR : IsPreferenceRel R := hrep.isPreferenceRel
  have hconv : IsConvexPreferenceRel R := by
    rw [isConvexPreferenceRel_iff]
    intro x
    have hU : upperContourSet R x = Ici x := rfl
    rw [hU]
    exact convex_Ici x
  refine ⟨R, hR, IsPreferenceRel.hasFIP hR, hconv,
    (IsPreferenceRel.isConvexPreferenceRel_iff_isStrictConvexPreferenceRel hR).mp hconv,
    not_upperHemicontinuous_strictLowerContourSet_ge.1,
    hrep.strictPart_iff.mpr zero_lt_one, ?_⟩
  rw [hrep.strictPart_iff]
  exact not_lt_of_ge zero_le_one

end Papers.arxiv_2301_12329

