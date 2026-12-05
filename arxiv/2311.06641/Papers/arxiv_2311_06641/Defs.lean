module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Nishimura, Efe A. Ok, "Best Complete
   Approximations of Preference Relations", arXiv:2311.06641 (v1),
   https://arxiv.org/abs/2311.06641v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Extension.PreferenceContour
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FinCases

/-!
# Preference Relations, Completions, Top-Difference Metric, and Index

This module formalizes the foundational definitions and basic propositions of Nishimura and Ok,
"Best Complete Approximations of Preference Relations" (`arXiv:2311.06641v1`, Sections 2.1, 2.2,
3.1, 3.3, and 4.2) using canonical order-theoretic carriers (`IsPreorder`,
`Order.IsPreferenceRel`, `Order.StrictPart`, `AntisymmRel`, `Finset`).

## Main declarations

- `Papers.arxiv_2311_06641.Comparable`, `Papers.arxiv_2311_06641.IsCompletion`,
  `Papers.arxiv_2311_06641.IsStrictCompletion`, `Papers.arxiv_2311_06641.IsMaximalCompletion`
- `Papers.arxiv_2311_06641.maximalElements`, `Papers.arxiv_2311_06641.maximumElements`
- `Papers.arxiv_2311_06641.ksbDist`,
  `Papers.arxiv_2311_06641.strictCompletion_minimizes_ksbDist` (Proposition 1)
- `Papers.arxiv_2311_06641.topDiffOn`, `Papers.arxiv_2311_06641.topDiffDist`,
  `Papers.arxiv_2311_06641.IsBestCompleteApprox`, `Papers.arxiv_2311_06641.bcaSet`
- `Papers.arxiv_2311_06641.downSet`, `Papers.arxiv_2311_06641.upSet`,
  `Papers.arxiv_2311_06641.strictUpSet`, `Papers.arxiv_2311_06641.score`,
  `Papers.arxiv_2311_06641.completeIndex`, `Papers.arxiv_2311_06641.preorderIndex`,
  `Papers.arxiv_2311_06641.preorderIndex_bounds` (Equation (1))

## Source correspondence

- `main.tex` (Section 2.1): definitions of preference relations,
  completions, strict completions, maximal completions, maximal and maximum elements.
- `main.tex` (Section 2.2, Section 3.1): `ksbDist`, `topDiffOn`,
  `topDiffDist`, `IsBestCompleteApprox`, `bcaSet`, metric/semimetric properties.
- `main.tex` (Proposition 1, line 1084):
  `strictCompletion_minimizes_ksbDist`.
- `main.tex` (Section 4.2, Equation (1) line 1242): `downSet`,
  `upSet`, `strictUpSet`, `score`, `completeIndex`, `preorderIndex`, `preorderIndex_bounds`,
  `preorderIndex_eq_sSup_maximal`, and extremal index formulas (`completeIndex_topRel`,
  `preorderIndex_eq_rel`, `completeIndex_of_isLinearOrder`).

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2311_06641

open Finset
open scoped symmDiff

section RelationsAndCompletions

variable {X : Type*}

/-- Two elements $x, y \in X$ are $R$-comparable when $R(x, y)$ or $R(y, x)$ holds. -/
def Comparable (R : X → X → Prop) (x y : X) : Prop := R x y ∨ R y x

/-- Definitional equality expanding `Comparable`. -/
lemma comparable_def (R : X → X → Prop) (x y : X) :
    Comparable R x y = (R x y ∨ R y x) := (rfl)

/-- Characterization of `Comparable` as $R(x, y) \vee R(y, x)$. -/
@[simp, grind =] lemma comparable_iff {R : X → X → Prop} {x y : X} :
    Comparable R x y ↔ R x y ∨ R y x := Iff.rfl

/-- Symmetry of comparability. -/
lemma Comparable.symm {R : X → X → Prop} {x y : X} (h : Comparable R x y) :
    Comparable R y x := Or.symm h

/-- A complete preference relation $R'$ is a completion of $R$ when $R \subseteq R'$ and
`Order.StrictPart R ⊆ Order.StrictPart R'`. -/
def IsCompletion (R R' : X → X → Prop) : Prop :=
  Order.IsPreferenceRel R' ∧ R ≤ R' ∧ Order.StrictPart R ≤ Order.StrictPart R'

/-- Definitional equality expanding `IsCompletion`. -/
lemma isCompletion_def (R R' : X → X → Prop) :
    IsCompletion R R' =
      (Order.IsPreferenceRel R' ∧ R ≤ R' ∧ Order.StrictPart R ≤ Order.StrictPart R') := (rfl)

/-- Characterization of `IsCompletion`. -/
@[simp, grind =] lemma isCompletion_iff {R R' : X → X → Prop} :
    IsCompletion R R' ↔
      Order.IsPreferenceRel R' ∧ R ≤ R' ∧ Order.StrictPart R ≤ Order.StrictPart R' := Iff.rfl

/-- Extraction of `Order.IsPreferenceRel` from a completion. -/
lemma IsCompletion.isPreferenceRel {R R' : X → X → Prop} (h : IsCompletion R R') :
    Order.IsPreferenceRel R' := h.1

/-- Extraction of weak relation containment from a completion. -/
lemma IsCompletion.le {R R' : X → X → Prop} (h : IsCompletion R R') : R ≤ R' := h.2.1

/-- Extraction of strict relation containment from a completion. -/
lemma IsCompletion.strictPart_le {R R' : X → X → Prop} (h : IsCompletion R R') :
    Order.StrictPart R ≤ Order.StrictPart R' := h.2.2

/-- A completion preserves indifference (`AntisymmRel`). -/
lemma IsCompletion.antisymmRel_le {R R' : X → X → Prop} (h : IsCompletion R R') :
    AntisymmRel R ≤ AntisymmRel R' :=
  fun _ _ ⟨h1, h2⟩ ↦ ⟨h.le _ _ h1, h.le _ _ h2⟩

/-- A complete preference relation is a completion of itself. -/
lemma isCompletion_self_of_isPreferenceRel {R : X → X → Prop} (hR : Order.IsPreferenceRel R) :
    IsCompletion R R := ⟨hR, le_rfl, le_rfl⟩

/-- The only completion of a complete preference relation $R$ is $R$ itself. -/
lemma isCompletion_iff_eq_of_isPreferenceRel {R R' : X → X → Prop}
    (hR : Order.IsPreferenceRel R) : IsCompletion R R' ↔ R' = R := by
  constructor
  · intro h
    funext x y
    apply propext
    refine ⟨fun hxy ↦ ?_, fun hxy ↦ h.le x y hxy⟩
    by_contra hnot
    have hstrict : Order.StrictPart R y x := hR.strictPart_iff_not.mpr hnot
    exact (h.strictPart_le y x hstrict).2 hxy
  · rintro rfl
    exact isCompletion_self_of_isPreferenceRel hR

/-- A completion $R'$ of $R$ is strict when any two $R$-incomparable elements are strictly ranked
by $R'$. -/
def IsStrictCompletion (R R' : X → X → Prop) : Prop :=
  IsCompletion R R' ∧
    ∀ x y : X, ¬ Comparable R x y → Order.StrictPart R' x y ∨ Order.StrictPart R' y x

/-- Definitional equality expanding `IsStrictCompletion`. -/
lemma isStrictCompletion_def (R R' : X → X → Prop) :
    IsStrictCompletion R R' =
      (IsCompletion R R' ∧
        ∀ x y : X, ¬ Comparable R x y → Order.StrictPart R' x y ∨ Order.StrictPart R' y x) :=
  (rfl)

/-- Characterization of `IsStrictCompletion`. -/
@[simp, grind =] lemma isStrictCompletion_iff {R R' : X → X → Prop} :
    IsStrictCompletion R R' ↔
      IsCompletion R R' ∧
        ∀ x y : X, ¬ Comparable R x y → Order.StrictPart R' x y ∨ Order.StrictPart R' y x :=
  Iff.rfl

/-- Extraction of `IsCompletion` from `IsStrictCompletion`. -/
lemma IsStrictCompletion.isCompletion {R R' : X → X → Prop} (h : IsStrictCompletion R R') :
    IsCompletion R R' := h.1

/-- Any strict completion of a partial order is a linear order (`IsLinearOrder`). -/
lemma IsStrictCompletion.isLinearOrder {R R' : X → X → Prop}
    (hR : IsPartialOrder X R) (h : IsStrictCompletion R R') : IsLinearOrder X R' := by
  have hpre := h.isCompletion.isPreferenceRel.isPreorder
  have htot := h.isCompletion.isPreferenceRel.stdTotal
  refine { toIsPartialOrder := { toIsPreorder := hpre, antisymm := fun x y hxy hyx ↦ ?_ },
           total := htot.total }
  by_cases hc : Comparable R x y
  · rcases hc with hr | hr
    · by_cases hyxR : R y x
      · exact hR.antisymm x y hr hyxR
      · exact False.elim ((h.isCompletion.strictPart_le x y ⟨hr, hyxR⟩).2 hyx)
    · by_cases hxyR : R x y
      · exact hR.antisymm x y hxyR hr
      · exact False.elim ((h.isCompletion.strictPart_le y x ⟨hr, hxyR⟩).2 hxy)
  · rcases h.2 x y hc with hs | hs
    · exact False.elim (hs.2 hyx)
    · exact False.elim (hs.2 hxy)

/-- A completion $R'$ of $R$ is maximal if it is not properly contained in any completion $R''$ of
$R$. -/
def IsMaximalCompletion (R R' : X → X → Prop) : Prop :=
  IsCompletion R R' ∧ ∀ R'' : X → X → Prop, IsCompletion R R'' → R' ≤ R'' → R'' ≤ R'

/-- Definitional equality expanding `IsMaximalCompletion`. -/
lemma isMaximalCompletion_def (R R' : X → X → Prop) :
    IsMaximalCompletion R R' =
      (IsCompletion R R' ∧ ∀ R'' : X → X → Prop, IsCompletion R R'' → R' ≤ R'' → R'' ≤ R') :=
  (rfl)

/-- Characterization of `IsMaximalCompletion`. -/
@[simp, grind =] lemma isMaximalCompletion_iff {R R' : X → X → Prop} :
    IsMaximalCompletion R R' ↔
      IsCompletion R R' ∧ ∀ R'' : X → X → Prop, IsCompletion R R'' → R' ≤ R'' → R'' ≤ R' :=
  Iff.rfl

/-- Extraction of `IsCompletion` from `IsMaximalCompletion`. -/
lemma IsMaximalCompletion.isCompletion {R R' : X → X → Prop} (h : IsMaximalCompletion R R') :
    IsCompletion R R' := h.1

/-- Equivalently, no completion $R''$ of $R$ satisfies $R' < R''$. -/
lemma isMaximalCompletion_iff_not_lt {R R' : X → X → Prop} :
    IsMaximalCompletion R R' ↔
      IsCompletion R R' ∧ ¬ ∃ R'' : X → X → Prop, IsCompletion R R'' ∧ R' < R'' := by
  simp only [isMaximalCompletion_iff, lt_iff_le_not_ge, not_exists, not_and, not_not]

/-- A preorder $R$ on $X$ admits at least one completion, obtained by extending the quotient partial
order on `Antisymmetrization X R` to a linear order. -/
theorem exists_isCompletion {R : X → X → Prop} (hR : IsPreorder X R) :
    ∃ R' : X → X → Prop, IsCompletion R R' := by
  let _ : Preorder X :=
    { le := R
      le_refl := fun x ↦ @Std.Refl.refl X R hR.toRefl x
      le_trans := fun _ _ _ h1 h2 ↦ @IsTrans.trans X R hR.toIsTrans _ _ _ h1 h2 }
  let Q := Antisymmetrization X (· ≤ ·)
  obtain ⟨s, hsLin, hle⟩ := extend_partialOrder (α := Q) (· ≤ ·)
  let R' : X → X → Prop :=
    fun x y ↦ s (toAntisymmetrization (· ≤ ·) x) (toAntisymmetrization (· ≤ ·) y)
  refine ⟨R', ?_, ?_, ?_⟩
  · refine ⟨fun x y ↦ ?_, fun x y z hxy hyz ↦ ?_⟩
    · exact @Std.Total.total Q s hsLin.toTotal _ _
    · exact @IsTrans.trans Q s hsLin.toIsTrans _ _ _ hxy hyz
  · intro x y hxy
    exact hle _ _ (toAntisymmetrization_mono hxy)
  · intro x y hxy
    refine ⟨hle _ _ (toAntisymmetrization_mono hxy.1), fun hyx ↦ ?_⟩
    have heq := @Std.Antisymm.antisymm Q s hsLin.toAntisymm _ _
      (hle _ _ (toAntisymmetrization_mono hxy.1)) hyx
    have hrel : AntisymmRel (· ≤ · : X → X → Prop) x y :=
      (toAntisymmetrization_eq (r := (· ≤ ·)) x y).mp heq
    exact hxy.2 hrel.2

/-- Every pullback `InvImage R f` of a preorder is a preorder. -/
lemma isPreorder_invImage {Y : Type*} {R : X → X → Prop} (f : Y → X)
    (hR : IsPreorder X R) : IsPreorder Y (InvImage R f) :=
  { refl := fun y ↦ @Std.Refl.refl X R hR.toRefl (f y)
    trans := fun a b c hab hbc ↦ @IsTrans.trans X R hR.toIsTrans (f a) (f b) (f c) hab hbc }

/-- Every complete preference relation on $X$ is a completion of the equality relation on $X$.
-/
theorem isCompletion_eq_iff_isPreferenceRel {R' : X → X → Prop} :
    IsCompletion (· = · : X → X → Prop) R' ↔ Order.IsPreferenceRel R' :=
  ⟨fun h ↦ h.isPreferenceRel, fun hR' ↦
    ⟨hR', by rintro x _ rfl; exact hR'.refl x,
      fun _ _ ⟨heq, hne⟩ ↦ False.elim (hne heq.symm)⟩⟩

/-- The unique maximal completion of the equality relation on $X$ is the everywhere-indifferent
relation $X \times X$. -/
theorem isMaximalCompletion_eq_iff_topRel {R' : X → X → Prop} :
    IsMaximalCompletion (· = · : X → X → Prop) R' ↔ R' = (fun _ _ : X ↦ True) := by
  have htop : IsCompletion (· = · : X → X → Prop) (fun _ _ : X ↦ True) :=
    isCompletion_eq_iff_isPreferenceRel.mpr
      ⟨fun _ _ ↦ Or.inl trivial, fun _ _ _ _ _ ↦ trivial⟩
  refine ⟨fun h ↦ ?_, ?_⟩
  · funext x y
    exact propext ⟨fun _ ↦ trivial, fun _ ↦
      h.2 (fun _ _ : X ↦ True) htop (fun _ _ _ ↦ trivial) x y trivial⟩
  · rintro rfl
    exact ⟨htop, fun _ _ _ _ _ _ ↦ trivial⟩

/-- A binary relation $R$ is a completion of itself if and only if $R$ is complete. -/
theorem isCompletion_self_iff {R : X → X → Prop} :
    IsCompletion R R ↔ Order.IsPreferenceRel R :=
  ⟨fun h ↦ h.isPreferenceRel, isCompletion_self_of_isPreferenceRel⟩

/-- A completion $R'$ of a partial order $R$ is strict if and only if $R'$ is a linear order.
-/
theorem isStrictCompletion_iff_isLinearOrder_of_isPartialOrder {R R' : X → X → Prop}
    (hR : IsPartialOrder X R) (hcomp : IsCompletion R R') :
    IsStrictCompletion R R' ↔ IsLinearOrder X R' := by
  refine ⟨IsStrictCompletion.isLinearOrder hR, fun hlin ↦ ⟨hcomp, fun x y hnc ↦ ?_⟩⟩
  have hne : x ≠ y := by
    rintro rfl
    exact hnc (Or.inl (@Std.Refl.refl X R hR.toRefl x))
  rcases @Std.Total.total X R' hlin.toTotal x y with hxy | hyx
  · exact Or.inl ⟨hxy, fun hyx ↦ hne (@Std.Antisymm.antisymm X R' hlin.toAntisymm x y hxy hyx)⟩
  · exact Or.inr ⟨hyx, fun hxy ↦ hne (@Std.Antisymm.antisymm X R' hlin.toAntisymm x y hxy hyx)⟩

end RelationsAndCompletions

section MaximalAndMaximum

variable {X : Type*}

/-- The finset $M(S, R)$ of all $R$-maximal elements in $S$. -/
noncomputable def maximalElements (S : Finset X) (R : X → X → Prop) : Finset X := by
  classical exact S.filter fun x ↦ ∀ y ∈ S, ¬ Order.StrictPart R y x

/-- Membership characterization for `maximalElements`. -/
@[simp, grind =] lemma mem_maximalElements_iff {S : Finset X} {R : X → X → Prop} {x : X} :
    x ∈ maximalElements S R ↔ x ∈ S ∧ ∀ y ∈ S, ¬ Order.StrictPart R y x := by
  classical
  unfold maximalElements
  exact Finset.mem_filter

/-- `maximalElements S R` is a subset of `S`. -/
lemma maximalElements_subset (S : Finset X) (R : X → X → Prop) :
    maximalElements S R ⊆ S := by
  intro x hx
  exact (mem_maximalElements_iff.mp hx).1

/-- `maximalElements ∅ R` is empty. -/
@[simp] lemma maximalElements_empty (R : X → X → Prop) :
    maximalElements (∅ : Finset X) R = ∅ := by
  ext x; simp

/-- `maximalElements {x} R` is `{x}`. -/
@[simp] lemma maximalElements_singleton (x : X) (R : X → X → Prop) :
    maximalElements ({x} : Finset X) R = {x} := by
  ext y
  simp only [mem_maximalElements_iff, Finset.mem_singleton]
  constructor
  · exact And.left
  · rintro rfl
    exact ⟨rfl, fun z hz ↦ by subst hz; exact Order.strictPart_irrefl R z⟩

/-- Congruence on `maximalElements` when `Order.StrictPart` agrees on `S`. -/
lemma maximalElements_congr {S : Finset X} {R₁ R₂ : X → X → Prop}
    (h : ∀ x ∈ S, ∀ y ∈ S, Order.StrictPart R₁ x y ↔ Order.StrictPart R₂ x y) :
    maximalElements S R₁ = maximalElements S R₂ := by
  ext x
  simp only [mem_maximalElements_iff]
  constructor <;> rintro ⟨hx, hmax⟩ <;> refine ⟨hx, fun y hy hlt ↦ hmax y hy ?_⟩
  · exact (h y hy x hx).mpr hlt
  · exact (h y hy x hx).mp hlt

/-- For a preorder $R$, every $x \in S$ is bounded above by some $m \in M(S, R)$. -/
lemma exists_mem_maximalElements_rel {S : Finset X} {R : X → X → Prop}
    (hR : IsPreorder X R) {x : X} (hx : x ∈ S) :
    ∃ m ∈ maximalElements S R, R m x := by
  let inst : Preorder X :=
    { le := flip R
      le_refl := fun a ↦ @Std.Refl.refl X R hR.toRefl a
      le_trans := fun _ _ _ h1 h2 ↦ @IsTrans.trans X R hR.toIsTrans _ _ _ h2 h1 }
  obtain ⟨m, hxm, hmmax⟩ := @Finset.exists_le_maximal X inst x S hx
  refine ⟨m, mem_maximalElements_iff.mpr ⟨hmmax.prop, fun y hy hlt ↦ ?_⟩, hxm⟩
  exact hlt.2 (hmmax.le_of_ge hy hlt.1)

/-- For a preorder $R$, $M(S, R)$ is nonempty whenever $S$ is nonempty. -/
lemma maximalElements_nonempty {S : Finset X} {R : X → X → Prop}
    (hR : IsPreorder X R) (hS : S.Nonempty) : (maximalElements S R).Nonempty := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨m, hm, _⟩ := exists_mem_maximalElements_rel hR hx
  exact ⟨m, hm⟩

/-- The finset $m(S, R)$ of all $R$-maximum elements in $S$. -/
noncomputable def maximumElements (S : Finset X) (R : X → X → Prop) : Finset X := by
  classical exact S.filter fun x ↦ ∀ y ∈ S, R x y

/-- Membership characterization for `maximumElements`. -/
@[simp, grind =] lemma mem_maximumElements_iff {S : Finset X} {R : X → X → Prop} {x : X} :
    x ∈ maximumElements S R ↔ x ∈ S ∧ ∀ y ∈ S, R x y := by
  classical
  unfold maximumElements
  exact Finset.mem_filter

/-- `maximumElements S R` is a subset of `maximalElements S R`. -/
lemma maximumElements_subset_maximalElements (S : Finset X) (R : X → X → Prop) :
    maximumElements S R ⊆ maximalElements S R := by
  intro x hx
  obtain ⟨hxS, hmax⟩ := mem_maximumElements_iff.mp hx
  exact mem_maximalElements_iff.mpr ⟨hxS, fun y hy hlt ↦ hlt.2 (hmax y hy)⟩

/-- When $R$ is complete (`Order.IsPreferenceRel R`), `maximumElements S R = maximalElements S R`.
-/
lemma maximumElements_eq_maximalElements_of_isPreferenceRel {S : Finset X} {R : X → X → Prop}
    (hR : Order.IsPreferenceRel R) : maximumElements S R = maximalElements S R := by
  ext x
  simp only [mem_maximumElements_iff, mem_maximalElements_iff]
  constructor
  · rintro ⟨hx, hmax⟩
    exact ⟨hx, fun y hy hlt ↦ hlt.2 (hmax y hy)⟩
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    exact hR.not_strictPart_iff.mp (hmax y hy)

/-- When $R$ is complete, $m(S, R)$ is nonempty whenever $S$ is nonempty. -/
lemma maximumElements_nonempty_of_isPreferenceRel {S : Finset X} {R : X → X → Prop}
    (hR : Order.IsPreferenceRel R) (hS : S.Nonempty) : (maximumElements S R).Nonempty := by
  rw [maximumElements_eq_maximalElements_of_isPreferenceRel hR]
  exact maximalElements_nonempty hR.isPreorder hS

/-- If $M(S, R)$ is a singleton for a preorder $R$, then $m(S, R) = M(S, R)$. -/
lemma maximumElements_eq_maximalElements_of_card_eq_one {S : Finset X} {R : X → X → Prop}
    (hR : IsPreorder X R) (hcard : (maximalElements S R).card = 1) :
    maximumElements S R = maximalElements S R := by
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard
  apply Finset.Subset.antisymm (maximumElements_subset_maximalElements S R)
  intro x hx
  have hmx : x = m := by simpa [hm] using hx
  subst hmx
  have hmS : x ∈ S := maximalElements_subset S R (by simp [hm])
  refine mem_maximumElements_iff.mpr ⟨hmS, fun y hy ↦ ?_⟩
  obtain ⟨m', hm', hrel⟩ := exists_mem_maximalElements_rel hR hy
  have heq : m' = x := by simpa [hm] using hm'
  exact heq ▸ hrel

/-- If $R_1 \le R_2$, then $m(S, R_1) \subseteq m(S, R_2)$. -/
lemma maximumElements_mono {S : Finset X} {R₁ R₂ : X → X → Prop} (hle : R₁ ≤ R₂) :
    maximumElements S R₁ ⊆ maximumElements S R₂ := by
  intro x hx
  obtain ⟨hxS, hmax⟩ := mem_maximumElements_iff.mp hx
  exact mem_maximumElements_iff.mpr ⟨hxS, fun y hy ↦ hle x y (hmax y hy)⟩

/-- If $R'$ is a completion of $R$, then $m(S, R') \subseteq M(S, R)$. -/
lemma maximumElements_subset_maximalElements_of_isCompletion {S : Finset X}
    {R R' : X → X → Prop} (hcomp : IsCompletion R R') :
    maximumElements S R' ⊆ maximalElements S R := by
  intro x hx
  obtain ⟨hxS, hmax⟩ := mem_maximumElements_iff.mp hx
  refine mem_maximalElements_iff.mpr ⟨hxS, fun y hy hlt ↦ ?_⟩
  exact (hcomp.strictPart_le y x hlt).2 (hmax y hy)

end MaximalAndMaximum

section Metrics

variable {X : Type*}

/-- The Kemeny–Snell–Bogart distance $d_{\mathrm{KSB}}(R_1, R_2) = |R_1 \triangle R_2|$ between
two binary relations on $X$. -/
noncomputable def ksbDist [Fintype X] (R₁ R₂ : X → X → Prop) : ℕ := by
  classical
  exact ((Finset.univ.filter fun p : X × X ↦ R₁ p.1 p.2) ∆
    (Finset.univ.filter fun p : X × X ↦ R₂ p.1 p.2)).card

/-- Characterization of `ksbDist` with explicit decidability instances. -/
lemma ksbDist_eq_card_symmDiff [Fintype X] [DecidableEq X]
    (R₁ R₂ : X → X → Prop) [DecidableRel R₁] [DecidableRel R₂] :
    ksbDist R₁ R₂ =
      ((Finset.univ.filter fun p : X × X ↦ R₁ p.1 p.2) ∆
        (Finset.univ.filter fun p : X × X ↦ R₂ p.1 p.2)).card := by
  classical
  unfold ksbDist
  congr 1
  ext p
  simp only [Finset.mem_symmDiff, Finset.mem_filter]

/-- `ksbDist` as a sum of pairwise disagreement indicators over $X \times X$. -/
lemma ksbDist_eq_sum [Fintype X] (R₁ R₂ : X → X → Prop) :
    ksbDist R₁ R₂ =
      ∑ p : X × X, @ite ℕ (R₁ p.1 p.2 ↔ R₂ p.1 p.2) (Classical.propDecidable _) 0 1 := by
  classical
  unfold ksbDist
  have hfilt :
      ((Finset.univ.filter fun p : X × X ↦ R₁ p.1 p.2) ∆
        (Finset.univ.filter fun p : X × X ↦ R₂ p.1 p.2)) =
        Finset.univ.filter fun p : X × X ↦ ¬ (R₁ p.1 p.2 ↔ R₂ p.1 p.2) := by
    ext p
    simp only [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  convert congrArg Finset.card hfilt using 1
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with h1 <;> simp_all

/-- Symmetry of `ksbDist`. -/
lemma ksbDist_comm [Fintype X] (R₁ R₂ : X → X → Prop) : ksbDist R₁ R₂ = ksbDist R₂ R₁ := by
  classical
  unfold ksbDist
  congr 1
  exact symmDiff_comm _ _

/-- `ksbDist R R = 0`. -/
@[simp] lemma ksbDist_self [Fintype X] (R : X → X → Prop) : ksbDist R R = 0 := by
  classical
  unfold ksbDist
  rw [symmDiff_self]
  simp

/-- `ksbDist R₁ R₂ = 0 ↔ R₁ = R₂`. -/
lemma ksbDist_eq_zero_iff [Fintype X] {R₁ R₂ : X → X → Prop} :
    ksbDist R₁ R₂ = 0 ↔ R₁ = R₂ := by
  classical
  rw [ksbDist_eq_sum, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext x y
    have hp := h (x, y) (Finset.mem_univ _)
    apply propext
    by_cases hxy : (R₁ x y ↔ R₂ x y)
    · exact hxy
    · simp [hxy] at hp
  · rintro rfl p _
    simp

/-- **Proposition 1** (`main.tex` line 1084): Every strict completion $R'$ of a preference relation
$R$ minimizes $d_{\mathrm{KSB}}(R, \cdot)$ over all complete preference relations on $X$. -/
theorem strictCompletion_minimizes_ksbDist [Fintype X] {R R' Q : X → X → Prop}
    (hR' : IsStrictCompletion R R') (hQ : Order.IsPreferenceRel Q) :
    ksbDist R R' ≤ ksbDist R Q := by
  classical
  suffices h2 : 2 * ksbDist R R' ≤ 2 * ksbDist R Q by omega
  have hsum (T : X → X → Prop) :
      2 * ksbDist R T =
        ∑ x : X, ∑ y : X,
          (@ite ℕ (R x y ↔ T x y) (Classical.propDecidable _) 0 1 +
            @ite ℕ (R y x ↔ T y x) (Classical.propDecidable _) 0 1) := by
    rw [ksbDist_eq_sum, ← Finset.univ_product_univ (α := X) (β := X), Finset.sum_product]
    dsimp only
    have hswap :
        (∑ x : X, ∑ y : X, @ite ℕ (R x y ↔ T x y) (Classical.propDecidable _) 0 1) =
          ∑ x : X, ∑ y : X, @ite ℕ (R y x ↔ T y x) (Classical.propDecidable _) 0 1 := by
      rw [Finset.sum_comm]
    rw [two_mul]
    conv_lhs => rhs; rw [hswap]
    simp only [← Finset.sum_add_distrib]
  rw [hsum R', hsum Q]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hxy : R x y <;> by_cases hyx : R y x
  · have h1 : R' x y := hR'.isCompletion.le x y hxy
    have h2 : R' y x := hR'.isCompletion.le y x hyx
    simp [hxy, hyx, h1, h2]
  · have hs : Order.StrictPart R x y := ⟨hxy, hyx⟩
    have hs' := hR'.isCompletion.strictPart_le x y hs
    simp [hxy, hyx, hs'.1, hs'.2]
  · have hs : Order.StrictPart R y x := ⟨hyx, hxy⟩
    have hs' := hR'.isCompletion.strictPart_le y x hs
    simp [hxy, hyx, hs'.1, hs'.2]
  · have hnc : ¬ Comparable R x y := fun h ↦ h.elim hxy hyx
    have hQ_tot := hQ.complete x y
    rcases hR'.2 x y hnc with hs | hs
    · rcases hQ_tot with hq | hq
      · simp [hxy, hyx, hs.1, hs.2, hq]
      · simp [hxy, hyx, hs.1, hs.2, hq]
    · rcases hQ_tot with hq | hq
      · simp [hxy, hyx, hs.1, hs.2, hq]
      · simp [hxy, hyx, hs.1, hs.2, hq]

/-- The local top-difference $\Delta_S(R_1, R_2) = |M(S, R_1) \triangle M(S, R_2)|$ on a menu
$S \subseteq X$. -/
noncomputable def topDiffOn {Y : Type*} (S : Finset Y) (R₁ R₂ : Y → Y → Prop) : ℕ := by
  classical exact (maximalElements S R₁ ∆ maximalElements S R₂).card

/-- Characterization of `topDiffOn` with an explicit `[DecidableEq Y]` instance. -/
lemma topDiffOn_eq_card_symmDiff {Y : Type*} [DecidableEq Y] (S : Finset Y)
    (R₁ R₂ : Y → Y → Prop) :
    topDiffOn S R₁ R₂ = (maximalElements S R₁ ∆ maximalElements S R₂).card := by
  classical
  unfold topDiffOn
  congr 1
  ext x
  simp only [Finset.mem_symmDiff]

/-- `topDiffOn ∅ R₁ R₂ = 0`. -/
@[simp] lemma topDiffOn_empty {Y : Type*} (R₁ R₂ : Y → Y → Prop) :
    topDiffOn (∅ : Finset Y) R₁ R₂ = 0 := by
  classical
  unfold topDiffOn
  rw [maximalElements_empty, maximalElements_empty]
  simp

/-- Symmetry of `topDiffOn`. -/
lemma topDiffOn_comm {Y : Type*} (S : Finset Y) (R₁ R₂ : Y → Y → Prop) :
    topDiffOn S R₁ R₂ = topDiffOn S R₂ R₁ := by
  classical
  unfold topDiffOn
  congr 1
  exact symmDiff_comm _ _

/-- `topDiffOn S R R = 0`. -/
@[simp] lemma topDiffOn_self {Y : Type*} (S : Finset Y) (R : Y → Y → Prop) :
    topDiffOn S R R = 0 := by
  classical
  unfold topDiffOn
  rw [symmDiff_self]
  simp

/-- `topDiffOn S R₁ R₂ = 0 ↔ maximalElements S R₁ = maximalElements S R₂`. -/
lemma topDiffOn_eq_zero_iff {Y : Type*} (S : Finset Y) (R₁ R₂ : Y → Y → Prop) :
    topDiffOn S R₁ R₂ = 0 ↔ maximalElements S R₁ = maximalElements S R₂ := by
  classical
  unfold topDiffOn
  rw [Finset.card_eq_zero]
  exact Finset.symmDiff_eq_empty

/-- Triangle inequality for `topDiffOn`. -/
lemma topDiffOn_triangle {Y : Type*} (S : Finset Y) (R₁ R₂ R₃ : Y → Y → Prop) :
    topDiffOn S R₁ R₃ ≤ topDiffOn S R₁ R₂ + topDiffOn S R₂ R₃ := by
  classical
  unfold topDiffOn
  have hsub : maximalElements S R₁ ∆ maximalElements S R₃ ⊆
      (maximalElements S R₁ ∆ maximalElements S R₂) ∪
      (maximalElements S R₂ ∆ maximalElements S R₃) := by
    intro x hx
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
    tauto
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- The top-difference semimetric $D(R_1, R_2) = \sum_{S \subseteq X} \Delta_S(R_1, R_2)$. -/
noncomputable def topDiffDist [Fintype X] (R₁ R₂ : X → X → Prop) : ℕ :=
  ∑ S : Finset X, topDiffOn S R₁ R₂

/-- Definitional equality expanding `topDiffDist` as a sum over all menus `S : Finset X`. -/
lemma topDiffDist_eq_sum [Fintype X] (R₁ R₂ : X → X → Prop) :
    topDiffDist R₁ R₂ = ∑ S : Finset X, topDiffOn S R₁ R₂ := (rfl)

/-- Symmetry of `topDiffDist`. -/
lemma topDiffDist_comm [Fintype X] (R₁ R₂ : X → X → Prop) :
    topDiffDist R₁ R₂ = topDiffDist R₂ R₁ := by
  rw [topDiffDist_eq_sum, topDiffDist_eq_sum]
  exact Finset.sum_congr rfl fun S _ ↦ topDiffOn_comm S R₁ R₂

/-- `topDiffDist R R = 0`. -/
@[simp] lemma topDiffDist_self [Fintype X] (R : X → X → Prop) : topDiffDist R R = 0 := by
  rw [topDiffDist_eq_sum]
  simp

/-- Triangle inequality for `topDiffDist`. -/
lemma topDiffDist_triangle [Fintype X] (R₁ R₂ R₃ : X → X → Prop) :
    topDiffDist R₁ R₃ ≤ topDiffDist R₁ R₂ + topDiffDist R₂ R₃ := by
  simp only [topDiffDist_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun S _ ↦ topDiffOn_triangle S R₁ R₂ R₃

/-- Two relations have zero top-difference distance iff they have the same `Order.StrictPart`. -/
theorem topDiffDist_eq_zero_iff_strictPart_eq [Fintype X] {R₁ R₂ : X → X → Prop} :
    topDiffDist R₁ R₂ = 0 ↔ Order.StrictPart R₁ = Order.StrictPart R₂ := by
  classical
  rw [topDiffDist_eq_sum, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext x y
    apply propext
    have hxy := (topDiffOn_eq_zero_iff {x, y} R₁ R₂).mp (h {x, y} (Finset.mem_univ _))
    constructor <;> intro hs
    · have hy1 : y ∉ maximalElements ({x, y} : Finset X) R₁ := by
        simp only [mem_maximalElements_iff, Finset.mem_insert, Finset.mem_singleton, or_true,
          true_and, not_forall, not_not]
        exact ⟨x, Or.inl rfl, hs⟩
      have hy2 : y ∉ maximalElements ({x, y} : Finset X) R₂ := hxy ▸ hy1
      simp only [mem_maximalElements_iff, Finset.mem_insert, Finset.mem_singleton, or_true,
        true_and, not_forall, not_not] at hy2
      obtain ⟨z, hz, hzy⟩ := hy2
      rcases hz with rfl | rfl
      · exact hzy
      · exact False.elim (Order.strictPart_irrefl R₂ z hzy)
    · have hy2 : y ∉ maximalElements ({x, y} : Finset X) R₂ := by
        simp only [mem_maximalElements_iff, Finset.mem_insert, Finset.mem_singleton, or_true,
          true_and, not_forall, not_not]
        exact ⟨x, Or.inl rfl, hs⟩
      have hy1 : y ∉ maximalElements ({x, y} : Finset X) R₁ := hxy.symm ▸ hy2
      simp only [mem_maximalElements_iff, Finset.mem_insert, Finset.mem_singleton, or_true,
        true_and, not_forall, not_not] at hy1
      obtain ⟨z, hz, hzy⟩ := hy1
      rcases hz with rfl | rfl
      · exact hzy
      · exact False.elim (Order.strictPart_irrefl R₁ z hzy)
  · intro h S _
    rw [topDiffOn_eq_zero_iff]
    exact maximalElements_congr fun x _ y _ ↦ by rw [h]

/-- On complete preference relations, `topDiffDist` is a bona fide metric (`D = 0 ↔ R₁ = R₂`). -/
theorem topDiffDist_eq_zero_iff_eq_of_isPreferenceRel [Fintype X] {R₁ R₂ : X → X → Prop}
    (h₁ : Order.IsPreferenceRel R₁) (h₂ : Order.IsPreferenceRel R₂) :
    topDiffDist R₁ R₂ = 0 ↔ R₁ = R₂ := by
  rw [topDiffDist_eq_zero_iff_strictPart_eq]
  constructor
  · intro h
    funext x y
    have hsym := congrFun (congrFun h y) x
    rw [h₁.strictPart_iff_not, h₂.strictPart_iff_not] at hsym
    exact propext (by tauto)
  · rintro rfl; rfl

/-- On partial orders, `topDiffDist` is a bona fide metric (`D = 0 ↔ R₁ = R₂`). -/
theorem topDiffDist_eq_zero_iff_eq_of_isPartialOrder [Fintype X] {R₁ R₂ : X → X → Prop}
    (h₁ : IsPartialOrder X R₁) (h₂ : IsPartialOrder X R₂) :
    topDiffDist R₁ R₂ = 0 ↔ R₁ = R₂ := by
  rw [topDiffDist_eq_zero_iff_strictPart_eq]
  constructor
  · intro h
    funext x y
    apply propext
    constructor <;> intro hr
    · by_cases heq : x = y
      · subst heq; exact @Std.Refl.refl X R₂ h₂.toRefl x
      · have hs : Order.StrictPart R₁ x y := ⟨hr, fun hyx ↦ heq (h₁.antisymm x y hr hyx)⟩
        exact (h ▸ hs).1
    · by_cases heq : x = y
      · subst heq; exact @Std.Refl.refl X R₁ h₁.toRefl x
      · have hs : Order.StrictPart R₂ x y := ⟨hr, fun hyx ↦ heq (h₂.antisymm x y hr hyx)⟩
        exact (h.symm ▸ hs).1
  · rintro rfl; rfl

/-- Triangle inequality for the Kemeny–Snell–Bogart distance `ksbDist`. -/
theorem ksbDist_triangle [Fintype X] (R₁ R₂ R₃ : X → X → Prop) :
    ksbDist R₁ R₃ ≤ ksbDist R₁ R₂ + ksbDist R₂ R₃ := by
  classical
  unfold ksbDist
  have hsub :
      (Finset.univ.filter fun p : X × X ↦ R₁ p.1 p.2) ∆
        (Finset.univ.filter fun p : X × X ↦ R₃ p.1 p.2) ⊆
      ((Finset.univ.filter fun p : X × X ↦ R₁ p.1 p.2) ∆
        (Finset.univ.filter fun p : X × X ↦ R₂ p.1 p.2)) ∪
      ((Finset.univ.filter fun p : X × X ↦ R₂ p.1 p.2) ∆
        (Finset.univ.filter fun p : X × X ↦ R₃ p.1 p.2)) := by
    intro p hp
    simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp ⊢
    tauto
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- The top-difference distance between equality and $X \times X$ vanishes. -/
theorem topDiffDist_eq_topRel [Fintype X] :
    topDiffDist (· = · : X → X → Prop) (fun _ _ : X ↦ True) = 0 := by
  refine topDiffDist_eq_zero_iff_strictPart_eq.mpr ?_
  funext x y
  apply propext
  constructor <;> rintro ⟨h1, h2⟩
  · exact False.elim (h2 h1.symm)
  · exact False.elim (h2 trivial)

end Metrics

section BestCompleteApprox

variable {X : Type*} [Fintype X]

/-- A complete preference relation $R'$ is a best complete approximation of $R$ if it minimizes
$D(R, \cdot)$ over all complete preference relations on $X$. -/
def IsBestCompleteApprox (R R' : X → X → Prop) : Prop :=
  Order.IsPreferenceRel R' ∧ ∀ R'' : X → X → Prop, Order.IsPreferenceRel R'' →
    topDiffDist R R' ≤ topDiffDist R R''

/-- Definitional equality expanding `IsBestCompleteApprox`. -/
lemma isBestCompleteApprox_def (R R' : X → X → Prop) :
    IsBestCompleteApprox R R' =
      (Order.IsPreferenceRel R' ∧ ∀ R'' : X → X → Prop, Order.IsPreferenceRel R'' →
        topDiffDist R R' ≤ topDiffDist R R'') := (rfl)

/-- Characterization of `IsBestCompleteApprox`. -/
@[simp, grind =] lemma isBestCompleteApprox_iff {R R' : X → X → Prop} :
    IsBestCompleteApprox R R' ↔
      Order.IsPreferenceRel R' ∧ ∀ R'' : X → X → Prop, Order.IsPreferenceRel R'' →
        topDiffDist R R' ≤ topDiffDist R R'' := Iff.rfl

/-- Extraction of `Order.IsPreferenceRel` from `IsBestCompleteApprox`. -/
lemma IsBestCompleteApprox.isPreferenceRel {R R' : X → X → Prop}
    (h : IsBestCompleteApprox R R') : Order.IsPreferenceRel R' := h.1

/-- Optimality inequality from `IsBestCompleteApprox`. -/
lemma IsBestCompleteApprox.dist_le {R R' R'' : X → X → Prop}
    (h : IsBestCompleteApprox R R') (hR'' : Order.IsPreferenceRel R'') :
    topDiffDist R R' ≤ topDiffDist R R'' := h.2 R'' hR''

/-- The set $\mathrm{bca}(R)$ of all best complete approximations of $R$. -/
def bcaSet (R : X → X → Prop) : Set (X → X → Prop) := {R' | IsBestCompleteApprox R R'}

/-- Characterization of membership in `bcaSet`. -/
@[simp, grind =] lemma mem_bcaSet_iff {R R' : X → X → Prop} :
    R' ∈ bcaSet R ↔ IsBestCompleteApprox R R' := Iff.rfl

/-- For any relation $R$ on finite $X$, `bcaSet R` is nonempty. -/
theorem bcaSet_nonempty (R : X → X → Prop) : (bcaSet R).Nonempty := by
  let S : Set ℕ := {n | ∃ R' : X → X → Prop, Order.IsPreferenceRel R' ∧ topDiffDist R R' = n}
  have hS : S.Nonempty :=
    ⟨topDiffDist R (fun _ _ ↦ True), fun _ _ ↦ True,
      ⟨fun _ _ ↦ Or.inl trivial, fun _ _ _ _ _ ↦ trivial⟩, rfl⟩
  obtain ⟨R', hR', hmin⟩ := Nat.sInf_mem hS
  refine ⟨R', hR', fun R'' hR'' ↦ ?_⟩
  rw [hmin]
  exact Nat.sInf_le ⟨R'', hR'', rfl⟩

/-- When $R$ is already complete (`Order.IsPreferenceRel R`), $\mathrm{bca}(R) = \{R\}$. -/
theorem isBestCompleteApprox_iff_eq_of_isPreferenceRel {R R' : X → X → Prop}
    (hR : Order.IsPreferenceRel R) : IsBestCompleteApprox R R' ↔ R' = R := by
  constructor
  · intro h
    have h0 : topDiffDist R R' = 0 :=
      Nat.eq_zero_of_le_zero (topDiffDist_self R ▸ h.dist_le hR)
    exact ((topDiffDist_eq_zero_iff_eq_of_isPreferenceRel hR h.isPreferenceRel).mp h0).symm
  · rintro rfl
    exact ⟨hR, fun _ _ ↦ by rw [topDiffDist_self]; exact Nat.zero_le _⟩

/-- For a complete preference relation $R$, `bcaSet R` is the singleton `{R}`. -/
theorem bcaSet_eq_singleton_of_isPreferenceRel {R : X → X → Prop}
    (hR : Order.IsPreferenceRel R) : bcaSet R = {R} := by
  ext R'
  rw [mem_bcaSet_iff, Set.mem_singleton_iff, isBestCompleteApprox_iff_eq_of_isPreferenceRel hR]

/-- Unconditional non-vacuity witness on `Fin 3` admitting a best complete maximal completion
and a distinct strict linear completion. -/
theorem exists_nondegenerate_bca_witness :
    ∃ (R R' Q : Fin 3 → Fin 3 → Prop),
      IsPartialOrder (Fin 3) R ∧ IsBestCompleteApprox R R' ∧ IsMaximalCompletion R R' ∧
        IsStrictCompletion R Q ∧ IsLinearOrder (Fin 3) Q := by
  let R : Fin 3 → Fin 3 → Prop := fun u v ↦ u = v ∨ (u = 0 ∧ v = 1)
  let f : Fin 3 → ℕ := fun u ↦ if u = 1 then 1 else 0
  let R' : Fin 3 → Fin 3 → Prop := fun u v ↦ f u ≤ f v
  let g : Fin 3 → ℕ := fun u ↦ if u = 2 then 0 else u.1 + 1
  let Q : Fin 3 → Fin 3 → Prop := fun u v ↦ g u ≤ g v
  have hR : IsPartialOrder (Fin 3) R :=
    { refl := fun _ ↦ Or.inl rfl
      trans := fun u v w huv hvw ↦ by
        rcases huv with rfl | ⟨rfl, rfl⟩
        · exact hvw
        · rcases hvw with rfl | ⟨h10, _⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd h10 (by decide)
      antisymm := fun u v huv hvu ↦ by
        rcases huv with rfl | ⟨rfl, rfl⟩
        · rfl
        · rcases hvu with h10 | ⟨h10, _⟩ <;> exact absurd h10 (by decide) }
  have hR'_pref : Order.IsPreferenceRel R' :=
    ⟨fun u v ↦ le_total (f u) (f v), fun _ _ _ h1 h2 ↦ h1.trans h2⟩
  have hR'_comp : IsCompletion R R' := by
    refine ⟨hR'_pref, fun u v huv ↦ ?_, fun u v ⟨huv, hvu⟩ ↦ ?_⟩
    · rcases huv with rfl | ⟨rfl, rfl⟩
      · exact le_rfl
      · decide
    · rcases huv with rfl | ⟨rfl, rfl⟩
      · exact absurd (Or.inl rfl) hvu
      · exact ⟨by decide, by decide⟩
  have hR'_max : IsMaximalCompletion R R' := by
    refine ⟨hR'_comp, fun R'' hR'' hle u v huv ↦ ?_⟩
    by_contra hnot
    have hsp01 : Order.StrictPart R'' 0 1 :=
      hR''.strictPart_le 0 1 ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩
    have h20 : R'' 2 0 := hle 2 0 (by decide)
    fin_cases u <;> fin_cases v
    all_goals first
      | exact hnot (by decide)
      | exact hsp01.2 huv
      | exact hsp01.2 (hR''.isPreferenceRel.trans huv h20)
  have hg_inj : Function.Injective g := by decide
  have hQ_lin : IsLinearOrder (Fin 3) Q :=
    { refl := fun _ ↦ le_rfl
      trans := fun _ _ _ h1 h2 ↦ h1.trans h2
      antisymm := fun _ _ h1 h2 ↦ hg_inj (le_antisymm h1 h2)
      total := fun u v ↦ le_total (g u) (g v) }
  have hQ_comp : IsCompletion R Q := by
    refine ⟨⟨fun u v ↦ le_total (g u) (g v), fun _ _ _ h1 h2 ↦ h1.trans h2⟩,
      fun u v huv ↦ ?_, fun u v ⟨huv, hvu⟩ ↦ ?_⟩
    · rcases huv with rfl | ⟨rfl, rfl⟩
      · exact le_rfl
      · decide
    · rcases huv with rfl | ⟨rfl, rfl⟩
      · exact absurd (Or.inl rfl) hvu
      · exact ⟨by decide, by decide⟩
  have hQ_strict : IsStrictCompletion R Q :=
    (isStrictCompletion_iff_isLinearOrder_of_isPartialOrder hR hQ_comp).mpr hQ_lin
  have hone_le : ∀ R'' : Fin 3 → Fin 3 → Prop,
      Order.IsPreferenceRel R'' → 1 ≤ topDiffDist R R'' := by
    intro R'' hR''
    by_contra hlt
    have h0 : topDiffDist R R'' = 0 := by omega
    have hsp : Order.StrictPart R = Order.StrictPart R'' :=
      topDiffDist_eq_zero_iff_strictPart_eq.mp h0
    have hsp01 : Order.StrictPart R'' 0 1 := hsp ▸ ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩
    have hn12 : ¬ Order.StrictPart R'' 2 1 := by
      rw [← hsp]
      rintro ⟨h21, _⟩
      exact absurd h21 (by decide)
    have hn02 : ¬ Order.StrictPart R'' 0 2 := by
      rw [← hsp]
      rintro ⟨h02, _⟩
      exact absurd h02 (by decide)
    exact hsp01.2 (hR''.trans (hR''.not_strictPart_iff.mp hn12)
      (hR''.not_strictPart_iff.mp hn02))
  have hdist1 : topDiffDist R R' = 1 := by
    rw [topDiffDist_eq_sum]
    have hterm : ∀ S : Finset (Fin 3),
        topDiffOn S R R' = if S = ({1, 2} : Finset (Fin 3)) then 1 else 0 := by
      intro S
      by_cases hS : S = ({1, 2} : Finset (Fin 3))
      · subst hS
        have hM1 : maximalElements ({1, 2} : Finset (Fin 3)) R = {1, 2} := by
          ext z; fin_cases z <;> simp [mem_maximalElements_iff, Order.strictPart_iff, R]
        have hM2 : maximalElements ({1, 2} : Finset (Fin 3)) R' = {2} := by
          ext z; fin_cases z <;> simp [mem_maximalElements_iff, Order.strictPart_iff, R', f]
        have hsd : ({1, 2} : Finset (Fin 3)) ∆ {2} = {1} := by
          ext z; fin_cases z <;> simp [Finset.mem_symmDiff]
        simp [topDiffOn_eq_card_symmDiff, hM1, hM2, hsd]
      · simp only [hS, ↓reduceIte]
        rw [topDiffOn_eq_zero_iff]
        ext x
        simp only [mem_maximalElements_iff, Order.strictPart_iff]
        fin_cases x
        · constructor <;> rintro ⟨hx, _⟩ <;> refine ⟨hx, fun y _ ↦ ?_⟩
          · fin_cases y <;> simp [R', f]
          · fin_cases y <;> simp [R]
        · constructor <;> rintro ⟨hx, hmax⟩ <;> refine ⟨hx, fun y hy ↦ ?_⟩
          · have h1 : (1 : Fin 3) ∈ S := hx
            have hn0 : (0 : Fin 3) ∉ S := fun h0 ↦ hmax 0 h0 (by simp [R])
            have hn2 : (2 : Fin 3) ∉ S := fun h2 ↦
              hS (by ext z; fin_cases z <;> simp [h1, hn0, h2])
            fin_cases y
            · exact absurd hy hn0
            · simp [R', f]
            · exact absurd hy hn2
          · have hn0 : (0 : Fin 3) ∉ S := fun h0 ↦ hmax 0 h0 (by simp [R', f])
            fin_cases y
            · exact absurd hy hn0
            · simp [R]
            · simp [R]
        · constructor <;> rintro ⟨hx, _⟩ <;> refine ⟨hx, fun y _ ↦ ?_⟩
          · fin_cases y <;> simp [R', f]
          · fin_cases y <;> simp [R]
    simp [hterm]
  have hR'_bca : IsBestCompleteApprox R R' :=
    ⟨hR'_pref, fun R'' hR'' ↦ hdist1 ▸ hone_le R'' hR''⟩
  exact ⟨R, R', Q, hR, hR'_bca, hR'_max, hQ_strict, hQ_lin⟩

end BestCompleteApprox

section IndexTheory

variable {X : Type*} [Fintype X]

/-- The weak down-set (principal ideal) $x^{\downarrow, R} = \{y \in X \mid R(x, y)\}$. -/
noncomputable def downSet (R : X → X → Prop) (x : X) : Finset X := by
  classical exact Finset.univ.filter fun y ↦ R x y

/-- Membership characterization for `downSet`. -/
@[simp, grind =] lemma mem_downSet_iff {R : X → X → Prop} {x y : X} :
    y ∈ downSet R x ↔ R x y := by
  classical
  unfold downSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The weak up-set (principal filter) $x^{\uparrow, R} = \{y \in X \mid R(y, x)\}$. -/
noncomputable def upSet (R : X → X → Prop) (x : X) : Finset X := by
  classical exact Finset.univ.filter fun y ↦ R y x

/-- Membership characterization for `upSet`. -/
@[simp, grind =] lemma mem_upSet_iff {R : X → X → Prop} {x y : X} :
    y ∈ upSet R x ↔ R y x := by
  classical
  unfold upSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The strict up-set $x^{\uparrow, \succ} = \{y \in X \mid y \succ_R x\}$. -/
noncomputable def strictUpSet (R : X → X → Prop) (x : X) : Finset X := by
  classical exact Finset.univ.filter fun y ↦ Order.StrictPart R y x

/-- Membership characterization for `strictUpSet`. -/
@[simp, grind =] lemma mem_strictUpSet_iff {R : X → X → Prop} {x y : X} :
    y ∈ strictUpSet R x ↔ Order.StrictPart R y x := by
  classical
  unfold strictUpSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- For a complete preference relation $R$, $x^{\downarrow, R}$ is the complement of
$x^{\uparrow, \succ}$, so $|x^{\downarrow, R}| + |x^{\uparrow, \succ}| = |X|$. -/
lemma card_downSet_add_card_strictUpSet {R : X → X → Prop}
    (hR : Order.IsPreferenceRel R) (x : X) :
    (downSet R x).card + (strictUpSet R x).card = Fintype.card X := by
  classical
  have hdisj : Disjoint (downSet R x) (strictUpSet R x) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact (mem_strictUpSet_iff.mp hy2).2 (mem_downSet_iff.mp hy1)
  have hunion : downSet R x ∪ strictUpSet R x = Finset.univ := by
    ext y
    simp only [Finset.mem_union, mem_downSet_iff, mem_strictUpSet_iff, Finset.mem_univ, iff_true]
    rw [hR.strictPart_iff_not]
    exact em (R x y)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- For any reflexive relation $R$, $x \in x^{\downarrow, R}$ and $|x^{\downarrow, R}| \ge 1$. -/
lemma one_le_card_downSet {R : X → X → Prop} (hR : Std.Refl R) (x : X) :
    1 ≤ (downSet R x).card :=
  Finset.card_pos.mpr ⟨x, mem_downSet_iff.mpr (@Std.Refl.refl X R hR x)⟩

/-- For any relation $R$, $x \notin x^{\uparrow, \succ}$, so $|x^{\uparrow, \succ}| + 1 \le |X|$. -/
lemma card_strictUpSet_add_one_le (R : X → X → Prop) (x : X) :
    (strictUpSet R x).card + 1 ≤ Fintype.card X := by
  have hx : x ∉ strictUpSet R x := by
    rw [mem_strictUpSet_iff]
    exact Order.strictPart_irrefl R x
  exact Finset.card_lt_univ_of_notMem hx

/-- The $R$-score of $x \in X$, defined as $\mathrm{score}(x, R) := 2^{|x^{\downarrow, R}|}$. -/
noncomputable def score (R : X → X → Prop) (x : X) : ℕ :=
  2 ^ (downSet R x).card

/-- Definitional equality expanding `score`. -/
lemma score_def (R : X → X → Prop) (x : X) : score R x = 2 ^ (downSet R x).card := (rfl)

/-- The index $\mathbb{I}(R) = \sum_{x \in X} \mathrm{score}(x, R)$ for a complete preorder $R$. -/
noncomputable def completeIndex (R : X → X → Prop) : ℕ :=
  ∑ x : X, score R x

/-- Definitional equality expanding `completeIndex`. -/
lemma completeIndex_def (R : X → X → Prop) : completeIndex R = ∑ x : X, score R x := (rfl)

/-- Monotonicity of `completeIndex` under relation containment. -/
lemma completeIndex_mono {R₁ R₂ : X → X → Prop} (h : R₁ ≤ R₂) :
    completeIndex R₁ ≤ completeIndex R₂ := by
  refine Finset.sum_le_sum fun x _ ↦ Nat.pow_le_pow_right (by omega) (Finset.card_le_card ?_)
  intro y hy
  exact mem_downSet_iff.mpr (h x y (mem_downSet_iff.mp hy))

/-- Strict monotonicity of `completeIndex` under strict relation containment on complete preorders.
-/
lemma completeIndex_lt_of_lt {R₁ R₂ : X → X → Prop} (_h₁ : Order.IsPreferenceRel R₁)
    (hlt : R₁ < R₂) : completeIndex R₁ < completeIndex R₂ := by
  obtain ⟨hle, hnot⟩ := lt_iff_le_not_ge.mp hlt
  have hex : ∃ x y : X, R₂ x y ∧ ¬ R₁ x y := by
    by_contra h
    push Not at h
    exact hnot h
  obtain ⟨x₀, y₀, hy2, hy1⟩ := hex
  have hsub : ∀ x : X, downSet R₁ x ⊆ downSet R₂ x := fun x y hy ↦
    mem_downSet_iff.mpr (hle x y (mem_downSet_iff.mp hy))
  have hss : downSet R₁ x₀ ⊂ downSet R₂ x₀ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub x₀, fun heq ↦ by
      have hm : y₀ ∈ downSet R₁ x₀ := heq ▸ mem_downSet_iff.mpr hy2
      exact hy1 (mem_downSet_iff.mp hm)⟩
  refine Finset.sum_lt_sum
    (fun x _ ↦ Nat.pow_le_pow_right (by omega) (Finset.card_le_card (hsub x)))
    ⟨x₀, Finset.mem_univ x₀, ?_⟩
  exact Nat.pow_lt_pow_right (by omega) (Finset.card_lt_card hss)

/-- Upper bound `completeIndex R ≤ |X| * 2^|X|`. -/
lemma completeIndex_le_card_mul_two_pow (R : X → X → Prop) :
    completeIndex R ≤ Fintype.card X * 2 ^ Fintype.card X := by
  calc
    completeIndex R = ∑ x : X, 2 ^ (downSet R x).card := rfl
    _ ≤ ∑ _x : X, 2 ^ Fintype.card X :=
      Finset.sum_le_sum fun x _ ↦ Nat.pow_le_pow_right (by omega) (Finset.card_le_univ _)
    _ = Fintype.card X * 2 ^ Fintype.card X := by simp

private lemma two_mul_pow_sub_one_le_completeIndex_aux :
    ∀ (n : ℕ) (Y : Type*) [Fintype Y], Fintype.card Y = n →
      ∀ R : Y → Y → Prop, Order.IsPreferenceRel R →
        2 * (2 ^ n - 1) ≤ completeIndex R
  | 0, Y, _, _hn, R, _ => by simp
  | n + 1, Y, _, hn, R, hR => by
    classical
    have hne : (Finset.univ : Finset Y).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ, hn]; omega)
    obtain ⟨x₀, hx₀⟩ := maximalElements_nonempty hR.isPreorder hne
    have hx₀_top : ∀ y : Y, R x₀ y := fun y ↦
      hR.not_strictPart_iff.mp ((mem_maximalElements_iff.mp hx₀).2 y (Finset.mem_univ y))
    have hdown_x₀ : downSet R x₀ = Finset.univ := by
      ext y; simp [hx₀_top y]
    have hscore_x₀ : score R x₀ = 2 ^ (n + 1) := by
      simp [score_def, hdown_x₀, Finset.card_univ, hn]
    let Y' := {y : Y // y ≠ x₀}
    let R' : Y' → Y' → Prop := InvImage R Subtype.val
    have hR' : Order.IsPreferenceRel R' :=
      ⟨fun a b ↦ hR.complete a.1 b.1, fun _ _ _ hab hbc ↦ hR.trans hab hbc⟩
    have hcardY' : Fintype.card Y' = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn]
      omega
    have hIH := two_mul_pow_sub_one_le_completeIndex_aux n Y' hcardY' R' hR'
    have hrest : completeIndex R' ≤ ∑ y ∈ Finset.univ.erase x₀, score R y := by
      let e : Y' ≃ {y : Y // y ∈ Finset.univ.erase x₀} :=
        Equiv.subtypeEquivRight fun y ↦ by simp
      have hsum :
          ∑ y : Y', score R' y =
            ∑ y : {y : Y // y ∈ Finset.univ.erase x₀}, score R' (e.symm y) :=
        Fintype.sum_equiv e (fun y ↦ score R' y) (fun y ↦ score R' (e.symm y)) (fun y ↦ by simp)
      rw [completeIndex_def, hsum, ← Finset.sum_coe_sort (Finset.univ.erase x₀) (fun y ↦ score R y)]
      refine Finset.sum_le_sum fun y _ ↦ Nat.pow_le_pow_right (by omega) ?_
      have hinj : Function.Injective (Subtype.val : Y' → Y) := Subtype.val_injective
      rw [← Finset.card_map ⟨Subtype.val, hinj⟩]
      refine Finset.card_le_card fun z hz ↦ ?_
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      have hw' : R' (e.symm y) w := mem_downSet_iff.mp hw
      exact mem_downSet_iff.mpr hw'
    have hsplit : completeIndex R = score R x₀ + ∑ y ∈ Finset.univ.erase x₀, score R y := by
      rw [completeIndex_def, ← Finset.add_sum_erase Finset.univ (score R) (Finset.mem_univ x₀)]
    rw [hsplit, hscore_x₀]
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    have h1n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-- Lower bound `2 * (2^|X| - 1) ≤ completeIndex R` for any complete preference relation $R$. -/
lemma two_mul_pow_sub_one_le_completeIndex {R : X → X → Prop} (hR : Order.IsPreferenceRel R) :
    2 * (2 ^ Fintype.card X - 1) ≤ completeIndex R :=
  two_mul_pow_sub_one_le_completeIndex_aux (Fintype.card X) X rfl R hR

/-- The index of the everywhere-indifferent relation $X \times X$ is $|X| \cdot 2^{|X|}$. -/
theorem completeIndex_topRel :
    completeIndex (fun _ _ : X ↦ True) = Fintype.card X * 2 ^ Fintype.card X := by
  have hdown : ∀ x : X, downSet (fun _ _ : X ↦ True) x = Finset.univ := by
    intro x; ext y; simp
  simp [completeIndex_def, score_def, hdown]

private lemma completeIndex_of_isLinearOrder_aux :
    ∀ (n : ℕ) (Y : Type*) [Fintype Y], Fintype.card Y = n →
      ∀ T : Y → Y → Prop, IsLinearOrder Y T → completeIndex T = 2 * (2 ^ n - 1)
  | 0, Y, _, hn, T, _ => by
    have hempty : IsEmpty Y := Fintype.card_eq_zero_iff.mp hn
    simp [completeIndex_def]
  | n + 1, Y, _, hn, T, hT => by
    classical
    have hpref : Order.IsPreferenceRel T :=
      ⟨@Std.Total.total Y T hT.toTotal,
        fun _ _ _ h1 h2 ↦ @IsTrans.trans Y T hT.toIsTrans _ _ _ h1 h2⟩
    have hne : (Finset.univ : Finset Y).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ, hn]; omega)
    obtain ⟨x₀, hx₀⟩ := maximalElements_nonempty hpref.isPreorder hne
    have hx₀_top : ∀ y : Y, T x₀ y := fun y ↦
      hpref.not_strictPart_iff.mp ((mem_maximalElements_iff.mp hx₀).2 y (Finset.mem_univ y))
    have hdown_x₀ : downSet T x₀ = Finset.univ := by ext y; simp [hx₀_top y]
    have hscore_x₀ : score T x₀ = 2 ^ (n + 1) := by
      simp [score_def, hdown_x₀, Finset.card_univ, hn]
    let Y' := {y : Y // y ≠ x₀}
    let T' : Y' → Y' → Prop := InvImage T Subtype.val
    have hT' : IsLinearOrder Y' T' :=
      { refl := fun a ↦ @Std.Refl.refl Y T hT.toRefl a.1
        trans := fun _ _ _ h1 h2 ↦ @IsTrans.trans Y T hT.toIsTrans _ _ _ h1 h2
        antisymm := fun a b h1 h2 ↦ Subtype.ext (@Std.Antisymm.antisymm Y T hT.toAntisymm _ _ h1 h2)
        total := fun a b ↦ @Std.Total.total Y T hT.toTotal a.1 b.1 }
    have hcardY' : Fintype.card Y' = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn]
      omega
    have hIH := completeIndex_of_isLinearOrder_aux n Y' hcardY' T' hT'
    have hrest : completeIndex T' = ∑ y ∈ Finset.univ.erase x₀, score T y := by
      let e : Y' ≃ {y : Y // y ∈ Finset.univ.erase x₀} :=
        Equiv.subtypeEquivRight fun y ↦ by simp
      have hsum :
          ∑ y : Y', score T' y =
            ∑ y : {y : Y // y ∈ Finset.univ.erase x₀}, score T' (e.symm y) :=
        Fintype.sum_equiv e (fun y ↦ score T' y) (fun y ↦ score T' (e.symm y)) (fun y ↦ by simp)
      rw [completeIndex_def, hsum, ← Finset.sum_coe_sort (Finset.univ.erase x₀) (fun y ↦ score T y)]
      refine Finset.sum_congr rfl fun y _ ↦ congrArg (2 ^ ·) ?_
      have hinj : Function.Injective (Subtype.val : Y' → Y) := Subtype.val_injective
      rw [← Finset.card_map ⟨Subtype.val, hinj⟩]
      congr 1
      ext z
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_downSet_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hz
        refine ⟨⟨z, fun heq ↦ ?_⟩, hz, rfl⟩
        rw [heq] at hz
        have hyeq : y.1 = x₀ := @Std.Antisymm.antisymm Y T hT.toAntisymm y.1 x₀ hz (hx₀_top y.1)
        exact (Finset.mem_erase.mp y.2).1 hyeq
    have hsplit : completeIndex T = score T x₀ + ∑ y ∈ Finset.univ.erase x₀, score T y := by
      rw [completeIndex_def, ← Finset.add_sum_erase Finset.univ (score T) (Finset.mem_univ x₀)]
    rw [hsplit, hscore_x₀, ← hrest, hIH]
    have h1n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    omega

/-- The index of any linear order $R$ on $X$ is $2(2^{|X|} - 1)$. -/
theorem completeIndex_of_isLinearOrder {R : X → X → Prop} (hR : IsLinearOrder X R) :
    completeIndex R = 2 * (2 ^ Fintype.card X - 1) :=
  completeIndex_of_isLinearOrder_aux (Fintype.card X) X rfl R hR

/-- The index of a preorder $R$, defined as $\max \{\mathbb{I}(R') : R' \in \mathbb{P}_C(X, R)\}$.
-/
noncomputable def preorderIndex (R : X → X → Prop) : ℕ :=
  sSup {n : ℕ | ∃ R' : X → X → Prop, IsCompletion R R' ∧ completeIndex R' = n}

/-- Definitional equality expanding `preorderIndex`. -/
lemma preorderIndex_def (R : X → X → Prop) :
    preorderIndex R =
      sSup {n : ℕ | ∃ R' : X → X → Prop, IsCompletion R R' ∧ completeIndex R' = n} := (rfl)

/-- Boundedness of the index set of completions. -/
lemma bddAbove_completeIndex_completions (R : X → X → Prop) :
    BddAbove {n : ℕ | ∃ R' : X → X → Prop, IsCompletion R R' ∧ completeIndex R' = n} :=
  ⟨Fintype.card X * 2 ^ Fintype.card X, fun _ ⟨R', _, heq⟩ ↦
    heq ▸ completeIndex_le_card_mul_two_pow R'⟩

/-- Every completion $R'$ of $R$ has `completeIndex R' ≤ preorderIndex R`. -/
lemma completeIndex_le_preorderIndex {R R' : X → X → Prop} (h : IsCompletion R R') :
    completeIndex R' ≤ preorderIndex R :=
  le_csSup (bddAbove_completeIndex_completions R) ⟨R', h, rfl⟩

/-- Every preorder $R$ on finite $X$ admits a completion attaining `preorderIndex R`. -/
lemma exists_isCompletion_completeIndex_eq {R : X → X → Prop} (hR : IsPreorder X R) :
    ∃ R' : X → X → Prop, IsCompletion R R' ∧ completeIndex R' = preorderIndex R := by
  obtain ⟨R₀, hR₀⟩ := exists_isCompletion hR
  rw [preorderIndex_def]
  exact @Nat.sSup_mem {n : ℕ | ∃ R' : X → X → Prop, IsCompletion R R' ∧ completeIndex R' = n}
    ⟨completeIndex R₀, R₀, hR₀, rfl⟩ (bddAbove_completeIndex_completions R)

/-- For a complete preference relation $R$, `preorderIndex R = completeIndex R`. -/
lemma preorderIndex_of_isPreferenceRel {R : X → X → Prop} (hR : Order.IsPreferenceRel R) :
    preorderIndex R = completeIndex R := by
  apply le_antisymm
  · refine csSup_le ⟨completeIndex R, R, isCompletion_self_of_isPreferenceRel hR, rfl⟩ ?_
    rintro _ ⟨R', hcomp, rfl⟩
    rw [(isCompletion_iff_eq_of_isPreferenceRel hR).mp hcomp]
  · exact completeIndex_le_preorderIndex (isCompletion_self_of_isPreferenceRel hR)

private lemma exists_isMaximalCompletion_ge {Y : Type*} [Finite Y]
    {R R₁ : Y → Y → Prop} (hR₁ : IsCompletion R R₁) :
    ∃ R₂ : Y → Y → Prop, IsMaximalCompletion R R₂ ∧ R₁ ≤ R₂ := by
  have : Fintype Y := Fintype.ofFinite Y
  classical
  let M := Finset.univ.filter fun R' : Y → Y → Prop ↦ IsCompletion R R'
  let S₁ := M.filter fun R' ↦ R₁ ≤ R'
  have hS₁ : S₁.Nonempty := ⟨R₁, Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR₁⟩, le_rfl⟩⟩
  obtain ⟨R₂, hR₂S, hmax⟩ := S₁.exists_max_image (fun R' ↦ (Finset.univ.filter fun p : Y × Y ↦
    R' p.1 p.2).card) hS₁
  have hR₂ : IsCompletion R R₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hR₂S).1).2
  have h12 : R₁ ≤ R₂ := (Finset.mem_filter.mp hR₂S).2
  refine ⟨R₂, ⟨hR₂, fun R₃ hR₃ h23 ↦ ?_⟩, h12⟩
  have h3S : R₃ ∈ S₁ := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR₃⟩, h12.trans h23⟩
  have hcard := hmax R₃ h3S
  have hsub : (Finset.univ.filter fun p : Y × Y ↦ R₂ p.1 p.2) ⊆
      (Finset.univ.filter fun p : Y × Y ↦ R₃ p.1 p.2) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact h23 p.1 p.2 hp
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro x y hyx
  have hx : (x, y) ∈ Finset.univ.filter fun p : Y × Y ↦ R₃ p.1 p.2 := by simp [hyx]
  rw [← heq] at hx
  simpa using hx

/-- The index of a preorder equals the supremum of `completeIndex` over its maximal completions. -/
theorem preorderIndex_eq_sSup_maximal {R : X → X → Prop} (hR : IsPreorder X R) :
    preorderIndex R =
      sSup {n : ℕ | ∃ R' : X → X → Prop, IsMaximalCompletion R R' ∧ completeIndex R' = n} := by
  obtain ⟨R₀, hR₀⟩ := exists_isCompletion hR
  apply le_antisymm
  · obtain ⟨R', hcomp, heq⟩ := exists_isCompletion_completeIndex_eq hR
    obtain ⟨R'', hmax, hle⟩ := exists_isMaximalCompletion_ge hcomp
    rw [← heq]
    calc
      completeIndex R' ≤ completeIndex R'' := completeIndex_mono hle
      _ ≤ sSup {n : ℕ | ∃ R'' : X → X → Prop, IsMaximalCompletion R R'' ∧ completeIndex R'' = n} :=
        le_csSup ⟨Fintype.card X * 2 ^ Fintype.card X,
          fun _ ⟨R'', _, h⟩ ↦ h ▸ completeIndex_le_card_mul_two_pow R''⟩ ⟨R'', hmax, rfl⟩
  · obtain ⟨R', hmax, _⟩ := exists_isMaximalCompletion_ge hR₀
    refine csSup_le ⟨completeIndex R', R', hmax, rfl⟩ ?_
    rintro _ ⟨R'', hmax', rfl⟩
    exact completeIndex_le_preorderIndex hmax'.isCompletion

/-- Every preorder $R$ on finite $X$ admits a maximal completion attaining `preorderIndex R`. -/
theorem exists_isMaximalCompletion_completeIndex_eq {R : X → X → Prop} (hR : IsPreorder X R) :
    ∃ R' : X → X → Prop, IsMaximalCompletion R R' ∧ completeIndex R' = preorderIndex R := by
  obtain ⟨R₁, hcomp, heq⟩ := exists_isCompletion_completeIndex_eq hR
  obtain ⟨R₂, hmax, hle⟩ := exists_isMaximalCompletion_ge hcomp
  refine ⟨R₂, hmax, le_antisymm (completeIndex_le_preorderIndex hmax.isCompletion) ?_⟩
  rw [← heq]
  exact completeIndex_mono hle

/-- **Equation (1)** (`main.tex` line 1242): For any preorder $R$ on $X$,
$2(2^{|X|} - 1) \le \mathbb{I}(R) \le |X| \cdot 2^{|X|}$. -/
theorem preorderIndex_bounds {R : X → X → Prop} (hR : IsPreorder X R) :
    2 * (2 ^ Fintype.card X - 1) ≤ preorderIndex R ∧
      preorderIndex R ≤ Fintype.card X * 2 ^ Fintype.card X := by
  obtain ⟨R', hcomp, heq⟩ := exists_isCompletion_completeIndex_eq hR
  rw [← heq]
  exact ⟨two_mul_pow_sub_one_le_completeIndex hcomp.isPreferenceRel,
    completeIndex_le_card_mul_two_pow R'⟩

/-- The index of the equality relation on $X$ is $|X| \cdot 2^{|X|}$. -/
theorem preorderIndex_eq_rel :
    preorderIndex (· = · : X → X → Prop) = Fintype.card X * 2 ^ Fintype.card X := by
  have hpre : IsPreorder X (· = · : X → X → Prop) :=
    { refl := fun _ ↦ rfl, trans := fun _ _ _ h1 h2 ↦ h1.trans h2 }
  apply le_antisymm
  · exact (preorderIndex_bounds hpre).2
  · rw [← completeIndex_topRel (X := X)]
    refine completeIndex_le_preorderIndex ⟨⟨fun _ _ ↦ Or.inl trivial, fun _ _ _ _ _ ↦ trivial⟩,
      fun _ _ _ ↦ trivial, fun x y ⟨heq, hne⟩ ↦ False.elim (hne heq.symm)⟩

/-- The index of any linear order $R$ on $X$ is $2(2^{|X|} - 1)$. -/
theorem preorderIndex_of_isLinearOrder {R : X → X → Prop} (hR : IsLinearOrder X R) :
    preorderIndex R = 2 * (2 ^ Fintype.card X - 1) := by
  have hpref : Order.IsPreferenceRel R :=
    ⟨@Std.Total.total X R hR.toTotal, fun _ _ _ h1 h2 ↦ @IsTrans.trans X R hR.toIsTrans _ _ _ h1 h2⟩
  rw [preorderIndex_of_isPreferenceRel hpref, completeIndex_of_isLinearOrder hR]

end IndexTheory

end Papers.arxiv_2311_06641
