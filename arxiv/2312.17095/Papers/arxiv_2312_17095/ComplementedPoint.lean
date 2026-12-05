module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iosif Petrakis, "Topologies of open complemented subsets", arXiv:2312.17095 (v1),
https://arxiv.org/abs/2312.17095. Original paper copyright (c) 2023 Iosif Petrakis, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_17095.ComplementedSubset

/-!
# Complemented Points

Formalization of Section 5 ("Complemented points", lines 2591–2935) of Iosif Petrakis,
"Topologies of open complemented subsets" (`arXiv:2312.17095v1`), together with the Type (I) swap
algebra structures on `CompSubset` and `CompField` (Section 4, lines 2297–2299, 2552–2556).

## Main declarations

* Points, copoints, membership, potential points (`\label{def: cpoint}`, `\label{def: notation1}`):
  `compPoint`, `compCopoint`, `PointMem`, `PointNotMem`, `PointSet`, `PointAt`, `PointIn`,
  `CoPointSet`, `CoPointAt`, `CoPointIn`, `IsPotentialPoint`, `IsPotentialPointColl`.
* Point membership algebra (`\label{prp: cpoint1}`): `le_iff_forall_pointSet_le_of_isInhabited`,
  `le_iff_forall_pointSet_le_and_notMem`, `eq_iff_forall_pointSet_le_of_isInhabited`, and parts
  `(i)`–`(xii)`.
* Complemented-subset inequality and Type (I) swap algebras (`\label{def: csineq}`,
  `\label{cor: csineq1}`, `\label{rem: cfield1}`): `CompSubset.instIneq`,
  `CompSubset.botSubset_ineq_topSubset`, `CompSubset.compPoint_ineq_imp`,
  `CompSubset.instSwapAlgebra`, `CompSubset.instSwapAlgebra_isTypeI`,
  `CompField.instSwapAlgebra`, `CompField.instSwapAlgebra_isTypeI`.
* Overlapping and disjointness (`\label{def: cineq}`): `Overlaps`, `LiteralDisj`, `CanonDisj`.
* Operations and maps (`\label{prp: cpoint2}`, `\label{prp: finvpoint1}`,
  `\label{prp: finvpoint2}`, `\label{prp: fimagepoint}`):
  `eq_sUnion_pointIn_of_isInhabited`, `iUnion_mem_pointAt`, `iInter_mem_pointAt`,
  `compPointPreimage`, `isLeftIneqAdjoint_iff_inversesPoints`, `compPointImage`,
  `isIneqInj_iff_preservesPoints`,
  `exists_isStronglyExtensional_comp_isIneqInj_iff_isIneqInj`.
* Canonical points (`\label{def: canonicalpoint}`, `\label{prp: ccpoint1}`,
  `\label{prp: ccpoint2}`): `canonPoint`, `canonCopoint`, `CanonPointSet`, `CanonPointIn`,
  `CanonCoPointSet`, `CanonCoPointIn`, `canonPoint_ineq_iff`, `le_iff_forall_canonPointSet`.
* Errata and sharpness counterexamples (`Papers.«arxiv-2312.17095».*`):
  `not_le_iff_forall_pointSet_le_of_empty`, `not_eq_iff_forall_pointSet_le_of_empty`,
  `not_literalDisj_canonPoints`, `not_eq_sUnion_pointIn_of_empty`,
  `not_pointAt_iUnion_of_empty`, `not_pointAt_iInter_of_empty`, `not_pointAt_sUnion_of_empty`,
  `not_pointAt_sInter_of_empty`, `not_isLeftIneqAdjoint_iff_inversesPoints_without_symm`,
  `not_isIneqInj_imp_leftRetract_of_empty`,
  `not_isIneqInj_imp_leftRetract_without_cotrans_codomain`,
  `not_isIneqInj_imp_leftRetract_without_cotrans_domain`,
  `not_compPointImage_le_compl_image_imp_le_compl_without_isEmbedding`,
  `not_canonPoint_disj_without_symm`, `not_le_sUnion_canonPointIn`.

## Source correspondence

* `main.tex`, Section 5 (`\label{sec: cp}`, lines 2591–2935) and
  Section 4 (lines 2297–2299, 2552–2556).
-/

@[expose] public section

namespace Papers.arxiv_2312_17095

open scoped Papers.arxiv_2312_17095

universe u v w

namespace CompSubset

/-! ### Complemented points, copoints, membership, and collections (`def: cpoint`) -/

/-- The extensional collection `Point(X)` of all complemented points of `X`. -/
def PointSet (X : Type u) [Ineq X] : ExtSubset (CompSubset X) :=
  ⟨{p : CompSubset X | ∃ x : X, p.pos = ExtSubset.singleton x},
   fun hpq hp ↦ by rw [← (equiv_iff_eq _ _).mp hpq]; exact hp⟩

/-- The extensional collection `-Point(X)` of all complemented copoints of `X`. -/
def CoPointSet (X : Type u) [Ineq X] : ExtSubset (CompSubset X) :=
  ⟨{p : CompSubset X | ∃ x : X, p.neg = ExtSubset.singleton x},
   fun hpq hp ↦ by rw [← (equiv_iff_eq _ _).mp hpq]; exact hp⟩

section PointsBasic

variable {X : Type u} [Ineq X]

/-- Complemented point `(x, P) := ({x}, P)` for `x : X` and `P : ExtSubset X` with `{x} ≬ P`. -/
def compPoint (x : X) (P : ExtSubset X) (hdisj : (ExtSubset.singleton x).Disj P) :
    CompSubset X :=
  ⟨ExtSubset.singleton x, P, hdisj⟩

/-- Complemented copoint `(P, x) := (P, {x})` for `x : X` and `P` with `P ≬ {x}`. -/
def compCopoint (x : X) (P : ExtSubset X) (hdisj : P.Disj (ExtSubset.singleton x)) :
    CompSubset X :=
  ⟨P, ExtSubset.singleton x, hdisj⟩

@[simp, grind =] theorem pos_compPoint (x : X) (P : ExtSubset X)
    (hdisj : (ExtSubset.singleton x).Disj P) : (compPoint x P hdisj).pos = ExtSubset.singleton x :=
  rfl
@[simp, grind =] theorem neg_compPoint (x : X) (P : ExtSubset X)
    (hdisj : (ExtSubset.singleton x).Disj P) : (compPoint x P hdisj).neg = P := rfl
@[simp, grind =] theorem pos_compCopoint (x : X) (P : ExtSubset X)
    (hdisj : P.Disj (ExtSubset.singleton x)) : (compCopoint x P hdisj).pos = P := rfl
@[simp, grind =] theorem neg_compCopoint (x : X) (P : ExtSubset X)
    (hdisj : P.Disj (ExtSubset.singleton x)) :
    (compCopoint x P hdisj).neg = ExtSubset.singleton x := rfl

/-- Under symmetry, the complement of a complemented point is the corresponding copoint. -/
theorem compl_compPoint [IsSymmIneq X] (x : X) (P : ExtSubset X)
    (hdisj : (ExtSubset.singleton x).Disj P) :
    (compPoint x P hdisj).compl = compCopoint x P hdisj.symm := rfl

/-- Equivalent points `x ≈ y` and equal negative parts yield equal complemented points. -/
theorem compPoint_congr {x y : X} (hxy : x ≈ y) {P Q : ExtSubset X} (hPQ : P = Q)
    (hx : (ExtSubset.singleton x).Disj P) (hy : (ExtSubset.singleton y).Disj Q) :
    compPoint x P hx = compPoint y Q hy :=
  CompSubset.ext (ExtSubset.singleton_congr hxy) hPQ
/-- Elementhood `p ε A` of a complemented subset `p` in `A`, defined as `p ≤ A`. -/
def PointMem (p A : CompSubset X) : Prop := p ≤ A
theorem pointMem_def (p A : CompSubset X) : p.PointMem A ↔ p ≤ A := Iff.rfl
/-- Inclusion characterization of a complemented point `(x, P) ≤ A`. -/
@[grind =] theorem compPoint_le_iff {x : X} {P : ExtSubset X}
    {hdisj : (ExtSubset.singleton x).Disj P} {A : CompSubset X} :
    compPoint x P hdisj ≤ A ↔ x ∈ A.pos ∧ A.neg ≤ P := by
  simp only [le_iff, pos_compPoint, neg_compPoint, ExtSubset.singleton_le_iff]
/-- Elementhood characterization `(x, P) ε A ↔ x ∈ A¹ ∧ A⁰ ≤ P`. -/
@[simp, grind =] theorem compPoint_pointMem_iff {x : X} {P : ExtSubset X}
    {hdisj : (ExtSubset.singleton x).Disj P} {A : CompSubset X} :
    (compPoint x P hdisj).PointMem A ↔ x ∈ A.pos ∧ A.neg ≤ P := compPoint_le_iff
/-- Non-elementhood `p ¬ε A` of a complemented subset `p` in `A`, defined as `p ≤ -A`. -/
def PointNotMem [IsSymmIneq X] (p A : CompSubset X) : Prop := p ≤ A.compl
theorem pointNotMem_def [IsSymmIneq X] (p A : CompSubset X) :
    p.PointNotMem A ↔ p ≤ A.compl := Iff.rfl
/-- Inclusion characterization `(x, P) ≤ -A ↔ x ∈ A⁰ ∧ A¹ ≤ P`. -/
@[grind =] theorem compPoint_le_compl_iff [IsSymmIneq X] {x : X} {P : ExtSubset X}
    {hdisj : (ExtSubset.singleton x).Disj P} {A : CompSubset X} :
    compPoint x P hdisj ≤ A.compl ↔ x ∈ A.neg ∧ A.pos ≤ P := by
  simp only [compPoint_le_iff, pos_compl, neg_compl]
/-- Non-elementhood characterization `(x, P) ¬ε A ↔ x ∈ A⁰ ∧ A¹ ≤ P`. -/
@[simp, grind =] theorem compPoint_pointNotMem_iff [IsSymmIneq X] {x : X} {P : ExtSubset X}
    {hdisj : (ExtSubset.singleton x).Disj P} {A : CompSubset X} :
    (compPoint x P hdisj).PointNotMem A ↔ x ∈ A.neg ∧ A.pos ≤ P := compPoint_le_compl_iff
/-- The extensional collection `Point(x)` of complemented points over `x : X`. -/
def PointAt (x : X) : ExtSubset (CompSubset X) :=
  ⟨{p : CompSubset X | p.pos = ExtSubset.singleton x},
   fun hpq hp ↦ by rw [← (equiv_iff_eq _ _).mp hpq]; exact hp⟩
/-- The extensional collection `Point(A)` of complemented points belonging to `A`. -/
def PointIn (A : CompSubset X) : ExtSubset (CompSubset X) :=
  ⟨{p : CompSubset X | ∃ x : X, p.pos = ExtSubset.singleton x ∧ x ∈ A.pos ∧ A.neg ≤ p.neg},
   fun hpq hp ↦ by rw [← (equiv_iff_eq _ _).mp hpq]; exact hp⟩
/-- The extensional collection `-Point(x)` of complemented copoints over `x : X`. -/
def CoPointAt (x : X) : ExtSubset (CompSubset X) :=
  ⟨{p : CompSubset X | p.neg = ExtSubset.singleton x},
   fun hpq hp ↦ by rw [← (equiv_iff_eq _ _).mp hpq]; exact hp⟩
/-- The extensional collection `-Point(A)` of complemented copoints associated to `Point(A)`. -/
def CoPointIn (A : CompSubset X) : ExtSubset (CompSubset X) :=
  ⟨{p : CompSubset X | ∃ x : X, p.neg = ExtSubset.singleton x ∧ x ∈ A.pos ∧ A.neg ≤ p.pos},
   fun hpq hp ↦ by rw [← (equiv_iff_eq _ _).mp hpq]; exact hp⟩
@[simp, grind =] theorem mem_PointSet_iff {p : CompSubset X} :
    p ∈ PointSet X ↔ ∃ x : X, p.pos = ExtSubset.singleton x := Iff.rfl
@[simp, grind =] theorem mem_PointAt_iff {x : X} {p : CompSubset X} :
    p ∈ PointAt x ↔ p.pos = ExtSubset.singleton x := Iff.rfl
@[simp, grind =] theorem mem_CoPointSet_iff {p : CompSubset X} :
    p ∈ CoPointSet X ↔ ∃ x : X, p.neg = ExtSubset.singleton x := Iff.rfl
@[simp, grind =] theorem mem_CoPointAt_iff {x : X} {p : CompSubset X} :
    p ∈ CoPointAt x ↔ p.neg = ExtSubset.singleton x := Iff.rfl
/-- Membership in `Point(A)` is equivalent to being in `Point(X)` and included in `A`. -/
@[simp, grind =] theorem mem_PointIn_iff {A p : CompSubset X} :
    p ∈ PointIn A ↔ p ∈ PointSet X ∧ p ≤ A := by
  constructor
  · rintro ⟨x, hxpos, hxA, hneg⟩
    refine ⟨⟨x, hxpos⟩, ?_, hneg⟩
    rw [hxpos]; exact ExtSubset.singleton_le_iff.mpr hxA
  · rintro ⟨⟨x, hxpos⟩, hpos, hneg⟩
    refine ⟨x, hxpos, ?_, hneg⟩
    rw [hxpos] at hpos; exact ExtSubset.singleton_le_iff.mp hpos
/-- Every `compPoint x P hdisj` belongs to `Point(X)`. -/
theorem compPoint_mem_pointSet (x : X) (P : ExtSubset X)
    (hdisj : (ExtSubset.singleton x).Disj P) : compPoint x P hdisj ∈ PointSet X := ⟨x, rfl⟩
/-- Every `compPoint x P hdisj` belongs to `Point(x)`. -/
theorem compPoint_mem_pointAt (x : X) (P : ExtSubset X)
    (hdisj : (ExtSubset.singleton x).Disj P) : compPoint x P hdisj ∈ PointAt x := rfl
/-- Every `compCopoint x P hdisj` belongs to `-Point(X)`. -/
theorem compCopoint_mem_coPointSet (x : X) (P : ExtSubset X)
    (hdisj : P.Disj (ExtSubset.singleton x)) : compCopoint x P hdisj ∈ CoPointSet X := ⟨x, rfl⟩
/-- Every `compCopoint x P hdisj` belongs to `-Point(x)`. -/
theorem compCopoint_mem_coPointAt (x : X) (P : ExtSubset X)
    (hdisj : P.Disj (ExtSubset.singleton x)) : compCopoint x P hdisj ∈ CoPointAt x := rfl
/-- A copoint belongs to `-Point(X)` iff its complement belongs to `Point(X)`. -/
theorem mem_coPointSet_iff_compl [IsSymmIneq X] {p : CompSubset X} :
    p ∈ CoPointSet X ↔ p.compl ∈ PointSet X := Iff.rfl
/-- A copoint belongs to `-Point(A)` iff its complement belongs to `Point(A)`. -/
theorem mem_coPointIn_iff_compl [IsSymmIneq X] {A p : CompSubset X} :
    p ∈ CoPointIn A ↔ p.compl ∈ PointIn A := by
  change (∃ x : X, p.neg = ExtSubset.singleton x ∧ x ∈ A.pos ∧ A.neg ≤ p.pos) ↔ _
  rw [mem_PointIn_iff, mem_PointSet_iff]
  constructor
  · rintro ⟨x, hxneg, hxA, hpos⟩
    refine ⟨⟨x, hxneg⟩, ?_, hpos⟩
    rw [pos_compl, hxneg]; exact ExtSubset.singleton_le_iff.mpr hxA
  · rintro ⟨⟨x, hxpos⟩, hle⟩
    rw [pos_compl] at hxpos
    rw [le_iff, pos_compl, neg_compl, hxpos, ExtSubset.singleton_le_iff] at hle
    exact ⟨x, hxpos, hle.1, hle.2⟩
/-- `p` is a potential point of `A` if `A⁰ ≤ p⁰`. -/
def IsPotentialPoint (p A : CompSubset X) : Prop := A.neg ≤ p.neg
theorem isPotentialPoint_def (p A : CompSubset X) : p.IsPotentialPoint A ↔ A.neg ≤ p.neg :=
  Iff.rfl
@[simp, grind =] theorem isPotentialPoint_compPoint_iff {x : X} {P : ExtSubset X}
    {hdisj : (ExtSubset.singleton x).Disj P} {A : CompSubset X} :
    (compPoint x P hdisj).IsPotentialPoint A ↔ A.neg ≤ P := Iff.rfl
/-- `p` is a potential point of a collection `ℱ` if it is a potential point of every `A ∈ ℱ`. -/
def IsPotentialPointColl (p : CompSubset X) (ℱ : ExtSubset (CompSubset X)) : Prop :=
  ∀ A ∈ ℱ, p.IsPotentialPoint A
theorem isPotentialPointColl_def (p : CompSubset X) (ℱ : ExtSubset (CompSubset X)) :
    p.IsPotentialPointColl ℱ ↔ ∀ A ∈ ℱ, p.IsPotentialPoint A := Iff.rfl
@[simp, grind =] theorem isPotentialPointColl_compPoint_iff {x : X} {P : ExtSubset X}
    {hdisj : (ExtSubset.singleton x).Disj P} {ℱ : ExtSubset (CompSubset X)} :
    (compPoint x P hdisj).IsPotentialPointColl ℱ ↔ ∀ A ∈ ℱ, A.neg ≤ P := Iff.rfl
/-- Left union inclusion `A ≤ A ∪ B` (requiring only `[Ineq X]`). -/
theorem le_union_left (A B : CompSubset X) : A ≤ A.union B :=
  ⟨fun _ h ↦ Or.inl h, fun _ h ↦ h.1⟩
/-- Right union inclusion `B ≤ A ∪ B` (requiring only `[Ineq X]`). -/
theorem le_union_right (A B : CompSubset X) : B ≤ A.union B :=
  ⟨fun _ h ↦ Or.inr h, fun _ h ↦ h.2⟩

end PointsBasic

/-! ### Point membership algebra (`prp: cpoint1`) -/

section PointProp1

variable {X : Type u} [Ineq X]
/-- Any `x ∈ A¹` gives a complemented point `(x, A⁰)` belonging to `A`. -/
theorem compPoint_self_mem (A : CompSubset X) {x : X} (hx : x ∈ A.pos) :
    ∃ h : (ExtSubset.singleton x).Disj A.neg, compPoint x A.neg h ≤ A :=
  ⟨fun _ hy z hz ↦ A.disj _ (A.pos.isExt (Setoid.symm hy) hx) z hz,
   compPoint_le_iff.mpr ⟨hx, le_rfl⟩⟩
/-- Exact characterization of point-implication `(∀ p ∈ Point(X), p ≤ A → p ≤ B)`:
equivalent to `A¹ ≤ B¹ ∧ (A.IsInhabited → B⁰ ≤ A⁰)`. -/
theorem forall_pointSet_le_iff {A B : CompSubset X} :
    (∀ p ∈ PointSet X, p ≤ A → p ≤ B) ↔ A.pos ≤ B.pos ∧ (A.IsInhabited → B.neg ≤ A.neg) := by
  constructor
  · intro h
    refine ⟨fun x hxA ↦ ?_, fun ⟨a, haA⟩ ↦ ?_⟩
    · obtain ⟨hdisj, hpA⟩ := compPoint_self_mem A hxA
      exact (compPoint_le_iff.mp (h _ (compPoint_mem_pointSet x A.neg hdisj) hpA)).1
    · obtain ⟨hdisj, hpA⟩ := compPoint_self_mem A haA
      exact (compPoint_le_iff.mp (h _ (compPoint_mem_pointSet a A.neg hdisj) hpA)).2
  · rintro ⟨hpos, hneg⟩ p ⟨x, hxpos⟩ hpA
    have hxA : x ∈ A.pos := by
      rw [← ExtSubset.singleton_le_iff, ← hxpos]; exact hpA.1
    exact ⟨fun z hz ↦ hpos (hpA.1 hz), (hneg ⟨x, hxA⟩).trans hpA.2⟩
/-- Repaired `prp: cpoint1`(i) for inhabited `A`: `A ≤ B ↔ ∀ p ∈ Point(X), p ≤ A → p ≤ B`. -/
theorem le_iff_forall_pointSet_le_of_isInhabited {A B : CompSubset X} (hA : A.IsInhabited) :
    A ≤ B ↔ ∀ p ∈ PointSet X, p ≤ A → p ≤ B := by
  rw [forall_pointSet_le_iff, le_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2 hA⟩⟩
/-- Unconditional `prp: cpoint1`(i) using both `ε` and `¬ε` on `Point(X)`. -/
theorem le_iff_forall_pointSet_le_and_notMem [IsSymmIneq X] {A B : CompSubset X} :
    A ≤ B ↔ ∀ p ∈ PointSet X, (p ≤ A → p ≤ B) ∧ (p ≤ B.compl → p ≤ A.compl) := by
  refine ⟨fun hAB _ _ ↦
      ⟨fun hpA ↦ hpA.trans hAB, fun hpB ↦ hpB.trans ((le_iff_compl_le_compl A B).mp hAB)⟩,
    fun h ↦ ⟨fun x hxA ↦ ?_, fun x hxB ↦ ?_⟩⟩
  · obtain ⟨hdisj, hpA⟩ := compPoint_self_mem A hxA
    exact (compPoint_le_iff.mp ((h _ (compPoint_mem_pointSet x A.neg hdisj)).1 hpA)).1
  · obtain ⟨hdisj, hpB⟩ := compPoint_self_mem B.compl hxB
    exact (compPoint_le_compl_iff.mp ((h _ (compPoint_mem_pointSet x B.pos hdisj)).2 hpB)).1
/-- Repaired line 2698 for inhabited `A` or `B`: `A = B ↔ ∀ p ∈ Point(X), p ≤ A ↔ p ≤ B`. -/
theorem eq_iff_forall_pointSet_le_of_isInhabited {A B : CompSubset X}
    (hAB : A.IsInhabited ∨ B.IsInhabited) :
    A = B ↔ ∀ p ∈ PointSet X, p ≤ A ↔ p ≤ B := by
  refine ⟨fun heq _ _ ↦ heq ▸ Iff.rfl, fun h ↦ ?_⟩
  have hAB' : A.IsInhabited ∧ B.IsInhabited := by
    rcases hAB with ⟨a, ha⟩ | ⟨b, hb⟩
    · obtain ⟨hdisj, hpA⟩ := compPoint_self_mem A ha
      have hpB := (h _ (compPoint_mem_pointSet a A.neg hdisj)).mp hpA
      exact ⟨⟨a, ha⟩, ⟨a, (compPoint_le_iff.mp hpB).1⟩⟩
    · obtain ⟨hdisj, hpB⟩ := compPoint_self_mem B hb
      have hpA := (h _ (compPoint_mem_pointSet b B.neg hdisj)).mpr hpB
      exact ⟨⟨b, (compPoint_le_iff.mp hpA).1⟩, ⟨b, hb⟩⟩
  exact le_antisymm
    ((le_iff_forall_pointSet_le_of_isInhabited hAB'.1).mpr fun p hp hpA ↦ (h p hp).mp hpA)
    ((le_iff_forall_pointSet_le_of_isInhabited hAB'.2).mpr fun p hp hpB ↦ (h p hp).mpr hpB)
/-- `prp: cpoint1`(ii): `(x, P) ≤ A ∨ (x, P) ≤ B → (x, P) ≤ A ∪ B`. -/
theorem cpoint1_union_of_or {x : X} {P : ExtSubset X} {h : (ExtSubset.singleton x).Disj P}
    {A B : CompSubset X} (hab : compPoint x P h ≤ A ∨ compPoint x P h ≤ B) :
    compPoint x P h ≤ A.union B :=
  hab.elim (fun hA ↦ hA.trans (le_union_left A B)) (fun hB ↦ hB.trans (le_union_right A B))
/-- Complemented subset `(A¹, A⁰ ∩ B⁰)` used in `prp: cpoint1`(iii). -/
def unionPieceLeft (A B : CompSubset X) : CompSubset X :=
  ⟨A.pos, A.neg.inter B.neg, A.disj.mono le_rfl fun _ h ↦ h.1⟩
/-- Complemented subset `(B¹, A⁰ ∩ B⁰)` used in `prp: cpoint1`(iii). -/
def unionPieceRight (A B : CompSubset X) : CompSubset X :=
  ⟨B.pos, A.neg.inter B.neg, B.disj.mono le_rfl fun _ h ↦ h.2⟩
@[simp, grind =] theorem pos_unionPieceLeft (A B : CompSubset X) :
    (unionPieceLeft A B).pos = A.pos := rfl
@[simp, grind =] theorem neg_unionPieceLeft (A B : CompSubset X) :
    (unionPieceLeft A B).neg = A.neg.inter B.neg := rfl
@[simp, grind =] theorem pos_unionPieceRight (A B : CompSubset X) :
    (unionPieceRight A B).pos = B.pos := rfl
@[simp, grind =] theorem neg_unionPieceRight (A B : CompSubset X) :
    (unionPieceRight A B).neg = A.neg.inter B.neg := rfl
/-- `prp: cpoint1`(iii): `(x, P) ≤ A ∪ B ↔ (x, P) ≤ (A¹, A⁰ ∩ B⁰) ∨ (x, P) ≤ (B¹, A⁰ ∩ B⁰)`. -/
theorem cpoint1_union_iff {x : X} {P : ExtSubset X} {h : (ExtSubset.singleton x).Disj P}
    {A B : CompSubset X} :
    compPoint x P h ≤ A.union B ↔
      compPoint x P h ≤ unionPieceLeft A B ∨ compPoint x P h ≤ unionPieceRight A B := by
  simp only [compPoint_le_iff, pos_union, neg_union, ExtSubset.mem_union_iff,
    pos_unionPieceLeft, neg_unionPieceLeft, pos_unionPieceRight, neg_unionPieceRight]
  exact ⟨fun ⟨hx, hn⟩ ↦ hx.elim (fun hA ↦ Or.inl ⟨hA, hn⟩) (fun hB ↦ Or.inr ⟨hB, hn⟩),
    fun hu ↦ hu.elim (fun ⟨hA, hn⟩ ↦ ⟨Or.inl hA, hn⟩) (fun ⟨hB, hn⟩ ↦ ⟨Or.inr hB, hn⟩)⟩
/-- `prp: cpoint1`(iv): if `(x, P)` is a potential point of `A` and `B`, then
`(x, P) ≤ A ∪ B → (x, P) ≤ A ∨ (x, P) ≤ B`. -/
theorem cpoint1_union_of_isPotentialPoint {x : X} {P : ExtSubset X}
    {h : (ExtSubset.singleton x).Disj P} {A B : CompSubset X}
    (hpA : (compPoint x P h).IsPotentialPoint A)
    (hpB : (compPoint x P h).IsPotentialPoint B) (hu : compPoint x P h ≤ A.union B) :
    compPoint x P h ≤ A ∨ compPoint x P h ≤ B :=
  (compPoint_le_iff.mp hu).1.elim (fun hA ↦ Or.inl (compPoint_le_iff.mpr ⟨hA, hpA⟩))
    (fun hB ↦ Or.inr (compPoint_le_iff.mpr ⟨hB, hpB⟩))
/-- `prp: cpoint1`(v): `(x, P) ≤ A ∩ B ↔ (x, P) ≤ A ∧ (x, P) ≤ B`. -/
theorem cpoint1_inter_iff {x : X} {P : ExtSubset X} {h : (ExtSubset.singleton x).Disj P}
    {A B : CompSubset X} :
    compPoint x P h ≤ A.inter B ↔ compPoint x P h ≤ A ∧ compPoint x P h ≤ B := by
  simp only [compPoint_le_iff, pos_inter, neg_inter, ExtSubset.mem_inter_iff,
    ExtSubset.le_iff, ExtSubset.mem_union_iff]
  exact ⟨fun ⟨⟨hxA, hxB⟩, hn⟩ ↦ ⟨⟨hxA, fun z hz ↦ hn z (Or.inl hz)⟩,
      ⟨hxB, fun z hz ↦ hn z (Or.inr hz)⟩⟩,
    fun ⟨⟨hxA, hnA⟩, ⟨hxB, hnB⟩⟩ ↦ ⟨⟨hxA, hxB⟩, fun z hz ↦ hz.elim (hnA z) (hnB z)⟩⟩
/-- `prp: cpoint1`(vi): `(x, P) ¬ε A ∪ B ↔ (x, P) ¬ε A ∧ (x, P) ¬ε B`. -/
theorem cpoint1_compl_union_iff [IsSymmIneq X] {x : X} {P : ExtSubset X}
    {h : (ExtSubset.singleton x).Disj P} {A B : CompSubset X} :
    compPoint x P h ≤ (A.union B).compl ↔ compPoint x P h ≤ A.compl ∧ compPoint x P h ≤ B.compl :=
  compl_union A B ▸ cpoint1_inter_iff
/-- `prp: cpoint1`(vii): `(x, P) ¬ε A ∨ (x, P) ¬ε B → (x, P) ¬ε A ∩ B`. -/
theorem cpoint1_compl_inter_of_or [IsSymmIneq X] {x : X} {P : ExtSubset X}
    {h : (ExtSubset.singleton x).Disj P} {A B : CompSubset X}
    (hab : compPoint x P h ≤ A.compl ∨ compPoint x P h ≤ B.compl) :
    compPoint x P h ≤ (A.inter B).compl :=
  compl_inter A B ▸ cpoint1_union_of_or hab
/-- `prp: cpoint1`(viii): `(x, P) ¬ε A ∩ B ↔ (x, P) ≤ (A⁰, A¹ ∩ B¹) ∨ (x, P) ≤ (B⁰, A¹ ∩ B¹)`. -/
theorem cpoint1_compl_inter_iff [IsSymmIneq X] {x : X} {P : ExtSubset X}
    {h : (ExtSubset.singleton x).Disj P} {A B : CompSubset X} :
    compPoint x P h ≤ (A.inter B).compl ↔
      compPoint x P h ≤ unionPieceLeft A.compl B.compl ∨
        compPoint x P h ≤ unionPieceRight A.compl B.compl :=
  compl_inter A B ▸ cpoint1_union_iff
/-- `prp: cpoint1`(ix): if `(x, P)` is a potential point of `-A` and `-B`, then
`(x, P) ¬ε A ∩ B → (x, P) ¬ε A ∨ (x, P) ¬ε B`. -/
theorem cpoint1_compl_inter_of_isPotentialPoint [IsSymmIneq X] {x : X} {P : ExtSubset X}
    {h : (ExtSubset.singleton x).Disj P} {A B : CompSubset X}
    (hpA : (compPoint x P h).IsPotentialPoint A.compl)
    (hpB : (compPoint x P h).IsPotentialPoint B.compl) (hu : compPoint x P h ≤ (A.inter B).compl) :
    compPoint x P h ≤ A.compl ∨ compPoint x P h ≤ B.compl :=
  cpoint1_union_of_isPotentialPoint hpA hpB (compl_inter A B ▸ hu)
/-- Disjointness of any `Q ∈ ℱ¹` from `⋂ ℱ⁰`, forming `(Q, ⋂ ℱ⁰)` in `prp: cpoint1`(x). -/
def sUnionPiece (ℱ : ExtSubset (CompSubset X)) {Q : ExtSubset X} (hQ : Q ∈ posColl ℱ) :
    CompSubset X :=
  ⟨Q, ExtSubset.sInter (negColl ℱ), fun x hx y hy ↦ by
    rcases (mem_posColl_iff ℱ Q).mp hQ with ⟨A, hA, rfl⟩
    exact A.disj x hx y
      (ExtSubset.mem_sInter_iff.mp hy A.neg ((mem_negColl_iff ℱ A.neg).mpr ⟨A, hA, rfl⟩))⟩
/-- Disjointness of any `Q ∈ ℱ⁰` from `⋂ ℱ¹`, forming `(Q, ⋂ ℱ¹)` in `prp: cpoint1`(x). -/
def sInterComplPiece [IsSymmIneq X] (ℱ : ExtSubset (CompSubset X)) {Q : ExtSubset X}
    (hQ : Q ∈ negColl ℱ) : CompSubset X :=
  ⟨Q, ExtSubset.sInter (posColl ℱ), fun x hx y hy ↦ by
    rcases (mem_negColl_iff ℱ Q).mp hQ with ⟨A, hA, rfl⟩
    exact A.disj.symm x hx y
      (ExtSubset.mem_sInter_iff.mp hy A.pos ((mem_posColl_iff ℱ A.pos).mpr ⟨A, hA, rfl⟩))⟩
/-- `prp: cpoint1`(x) part 1: `(x, P) ≤ ⋃ ℱ ↔ ∃ Q ∈ ℱ¹, (x, P) ≤ (Q, ⋂ ℱ⁰)`. -/
theorem cpoint1_sUnion_iff {x : X} {P : ExtSubset X} {h : (ExtSubset.singleton x).Disj P}
    {ℱ : ExtSubset (CompSubset X)} :
    compPoint x P h ≤ sUnion ℱ ↔
      ∃ Q : ExtSubset X, ∃ hQ : Q ∈ posColl ℱ, compPoint x P h ≤ sUnionPiece ℱ hQ := by
  simp only [compPoint_le_iff, mem_pos_sUnion, neg_sUnion, sUnionPiece]
  refine ⟨fun ⟨⟨A, hA, hxA⟩, hneg⟩ ↦ ⟨A.pos, (mem_posColl_iff ℱ A.pos).mpr ⟨A, hA, rfl⟩, hxA, hneg⟩,
    fun ⟨Q, hQ, hxQ, hneg⟩ ↦ ?_⟩
  rcases (mem_posColl_iff ℱ Q).mp hQ with ⟨A, hA, rfl⟩; exact ⟨⟨A, hA, hxQ⟩, hneg⟩
/-- `prp: cpoint1`(x) part 2: `(x, P) ≤ ⋂ ℱ ↔ ∀ A ∈ ℱ, (x, P) ≤ A`. -/
theorem cpoint1_sInter_iff {x : X} {P : ExtSubset X} {h : (ExtSubset.singleton x).Disj P}
    {ℱ : ExtSubset (CompSubset X)} :
    compPoint x P h ≤ sInter ℱ ↔ ∀ A ∈ ℱ, compPoint x P h ≤ A := by
  simp only [compPoint_le_iff, mem_pos_sInter, ExtSubset.le_iff, mem_neg_sInter]
  exact ⟨fun ⟨hx, hneg⟩ A hA ↦ ⟨hx A hA, fun z hz ↦ hneg z ⟨A, hA, hz⟩⟩,
    fun hA ↦ ⟨fun A hAmem ↦ (hA A hAmem).1, fun z ⟨A, hAmem, hz⟩ ↦ (hA A hAmem).2 z hz⟩⟩
/-- `prp: cpoint1`(x) part 3: `(x, P) ¬ε ⋃ ℱ ↔ ∀ A ∈ ℱ, (x, P) ¬ε A`. -/
theorem cpoint1_compl_sUnion_iff [IsSymmIneq X] {x : X} {P : ExtSubset X}
    {h : (ExtSubset.singleton x).Disj P} {ℱ : ExtSubset (CompSubset X)} :
    compPoint x P h ≤ (sUnion ℱ).compl ↔ ∀ A ∈ ℱ, compPoint x P h ≤ A.compl := by
  simp only [compPoint_le_compl_iff, mem_neg_sUnion, ExtSubset.le_iff, mem_pos_sUnion]
  exact ⟨fun ⟨hx, hpos⟩ A hA ↦ ⟨hx A hA, fun z hz ↦ hpos z ⟨A, hA, hz⟩⟩,
    fun hA ↦ ⟨fun A hAmem ↦ (hA A hAmem).1, fun z ⟨A, hAmem, hz⟩ ↦ (hA A hAmem).2 z hz⟩⟩
/-- `prp: cpoint1`(x) part 4: `(x, P) ¬ε ⋂ ℱ ↔ ∃ Q ∈ ℱ⁰, (x, P) ≤ (Q, ⋂ ℱ¹)`. -/
theorem cpoint1_compl_sInter_iff [IsSymmIneq X] {x : X} {P : ExtSubset X}
    {h : (ExtSubset.singleton x).Disj P} {ℱ : ExtSubset (CompSubset X)} :
    compPoint x P h ≤ (sInter ℱ).compl ↔
      ∃ Q : ExtSubset X, ∃ hQ : Q ∈ negColl ℱ, compPoint x P h ≤ sInterComplPiece ℱ hQ := by
  rw [compPoint_le_compl_iff, mem_neg_sInter, pos_sInter]
  refine ⟨fun ⟨⟨A, hA, hxA⟩, hpos⟩ ↦
      ⟨A.neg, (mem_negColl_iff ℱ A.neg).mpr ⟨A, hA, rfl⟩, compPoint_le_iff.mpr ⟨hxA, hpos⟩⟩,
    fun ⟨Q, hQ, hle⟩ ↦ ?_⟩
  rcases (mem_negColl_iff ℱ Q).mp hQ with ⟨A, hA, rfl⟩
  have hle' := compPoint_le_iff.mp hle; exact ⟨⟨A, hA, hle'.1⟩, hle'.2⟩
/-- `prp: cpoint1`(xi) part 1: if `(x, P)` is a potential point of `ℱ`, then
`(x, P) ≤ ⋃ ℱ ↔ ∃ A ∈ ℱ, (x, P) ≤ A`. -/
theorem cpoint1_sUnion_of_isPotentialPointColl {x : X} {P : ExtSubset X}
    {h : (ExtSubset.singleton x).Disj P} {ℱ : ExtSubset (CompSubset X)}
    (hp : (compPoint x P h).IsPotentialPointColl ℱ) :
    compPoint x P h ≤ sUnion ℱ ↔ ∃ A ∈ ℱ, compPoint x P h ≤ A := by
  simp only [compPoint_le_iff, mem_pos_sUnion]
  exact ⟨fun ⟨⟨A, hA, hxA⟩, _⟩ ↦ ⟨A, hA, hxA, hp A hA⟩,
    fun ⟨A, hA, hxA, _⟩ ↦ ⟨⟨A, hA, hxA⟩, fun z hz ↦ hp A hA (mem_neg_sUnion.mp hz A hA)⟩⟩

end PointProp1

/-- Complement map `A ↦ -A` bundled as a `SetoidFun (CompSubset X) (CompSubset X)`. -/
def complMap (X : Type u) [Ineq X] [IsSymmIneq X] : SetoidFun (CompSubset X) (CompSubset X) :=
  ⟨CompSubset.compl, fun hAB ↦
    (equiv_iff_eq _ _).mpr <| congrArg CompSubset.compl ((equiv_iff_eq _ _).mp hAB)⟩
@[simp, grind =] theorem complMap_apply {X : Type u} [Ineq X] [IsSymmIneq X] (A : CompSubset X) :
    complMap X A = A.compl := rfl

section PointProp1Cont

variable {X : Type u} [Ineq X]
/-- Non-vacuous form of `prp: cpoint1`(xi) part 2: if `(x, P)` is a potential point of `-ℱ`,
then `(x, P) ¬ε ⋂ ℱ ↔ ∃ A ∈ ℱ, (x, P) ¬ε A`. -/
theorem cpoint1_compl_sInter_of_isPotentialPointColl_compl [IsSymmIneq X] {x : X} {P : ExtSubset X}
    {h : (ExtSubset.singleton x).Disj P} {ℱ : ExtSubset (CompSubset X)}
    (hp : (compPoint x P h).IsPotentialPointColl (ExtSubset.image (complMap X) ℱ)) :
    compPoint x P h ≤ (sInter ℱ).compl ↔ ∃ A ∈ ℱ, compPoint x P h ≤ A.compl := by
  have hp' : ∀ A ∈ ℱ, A.pos ≤ P := fun A hA ↦ hp A.compl ⟨A, hA, Setoid.refl _⟩
  simp only [compPoint_le_compl_iff, mem_neg_sInter]
  exact ⟨fun ⟨⟨A, hA, hxA⟩, _⟩ ↦ ⟨A, hA, hxA, hp' A hA⟩,
    fun ⟨A, hA, hxA, _⟩ ↦ ⟨⟨A, hA, hxA⟩, fun z hz ↦ hp' A hA (mem_pos_sInter.mp hz A hA)⟩⟩
/-- Literal `prp: cpoint1`(xi) part 2: when `(x, P)` is a potential point of `ℱ`, both sides of
`(x, P) ¬ε ⋂ ℱ ↔ ∃ A ∈ ℱ, (x, P) ¬ε A` are false. -/
theorem cpoint1_compl_sInter_of_isPotentialPointColl [IsSymmIneq X] {x : X} {P : ExtSubset X}
    {h : (ExtSubset.singleton x).Disj P} {ℱ : ExtSubset (CompSubset X)}
    (hp : (compPoint x P h).IsPotentialPointColl ℱ) :
    compPoint x P h ≤ (sInter ℱ).compl ↔ ∃ A ∈ ℱ, compPoint x P h ≤ A.compl := by
  refine ⟨fun hc ↦ ?_, fun ⟨A, hA, hc⟩ ↦ ?_⟩
  · rcases mem_neg_sInter.mp (compPoint_le_compl_iff.mp hc).1 with ⟨A, hA, hxA⟩
    exact False.elim (Ineq.irrefl x (h x (ExtSubset.mem_singleton_self x) x (hp A hA hxA)))
  · exact False.elim (Ineq.irrefl x
      (h x (ExtSubset.mem_singleton_self x) x (hp A hA (compPoint_le_compl_iff.mp hc).1)))
/-- `prp: cpoint1`(xii): if `B ∈ ℱ`, then `B ≤ ⋃ ℱ`. -/
theorem cpoint1_mem_le_sUnion {B : CompSubset X} {ℱ : ExtSubset (CompSubset X)} (hB : B ∈ ℱ) :
    B ≤ sUnion ℱ := compSubset_le_sUnion hB le_rfl

end PointProp1Cont

/-! ### Inequality on `CompSubset` and Type (I) swap algebras (`def: csineq`, `cor: csineq1`) -/

section IneqAndSwapAlgebra

variable {X : Type u}
/-- `def: csineq`: inequality on `CompSubset X` defined by existence of a complemented point
belonging to one and not belonging to the other. -/
instance instIneq [Ineq X] [IsSymmIneq X] : Ineq (CompSubset X) where
  toSetoid := CompSubset.instSetoid
  ineq A B := ∃ p ∈ PointSet X, (p ≤ A ∧ p ≤ B.compl) ∨ (p ≤ B ∧ p ≤ A.compl)
  irrefl_of_equiv {A B} hAB := by
    rw [equiv_iff_eq] at hAB; subst hAB
    rintro ⟨p, ⟨x, hxpos⟩, h⟩
    rcases h with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;>
    · have hx1 : x ∈ A.pos := by rw [← ExtSubset.singleton_le_iff, ← hxpos]; exact hp1.1
      have hx2 : x ∈ A.neg := by
        rw [← pos_compl A, ← ExtSubset.singleton_le_iff, ← hxpos]; exact hp2.1
      exact Ineq.irrefl x (A.disj x hx1 x hx2)
theorem ineq_def [Ineq X] [IsSymmIneq X] (A B : CompSubset X) :
    (A ≠ᵢ B) ↔ ∃ p ∈ PointSet X, (p ≤ A ∧ p ≤ B.compl) ∨ (p ≤ B ∧ p ≤ A.compl) := Iff.rfl
/-- Elementwise characterization of `A ≠ᵢ B` on `CompSubset X`:
`∃ x, (x ∈ A¹ ∧ x ∈ B⁰) ∨ (x ∈ B¹ ∧ x ∈ A⁰)`. -/
theorem ineq_iff_exists_pos_neg [Ineq X] [IsSymmIneq X] (A B : CompSubset X) :
    (A ≠ᵢ B) ↔ ∃ x : X, (x ∈ A.pos ∧ x ∈ B.neg) ∨ (x ∈ B.pos ∧ x ∈ A.neg) := by
  constructor
  · rintro ⟨p, ⟨x, hxpos⟩, ⟨hpA, hpB⟩ | ⟨hpB, hpA⟩⟩
    · exact ⟨x, Or.inl ⟨by rw [← ExtSubset.singleton_le_iff, ← hxpos]; exact hpA.1,
        by rw [← pos_compl B, ← ExtSubset.singleton_le_iff, ← hxpos]; exact hpB.1⟩⟩
    · exact ⟨x, Or.inr ⟨by rw [← ExtSubset.singleton_le_iff, ← hxpos]; exact hpB.1,
        by rw [← pos_compl A, ← ExtSubset.singleton_le_iff, ← hxpos]; exact hpA.1⟩⟩
  · rintro ⟨x, ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩⟩
    · have hdisj : (ExtSubset.singleton x).Disj (A.neg.union B.pos) := fun y hy z hz ↦ hz.elim
        (fun hzA ↦ A.disj y (A.pos.isExt (Setoid.symm hy) hxA) z hzA)
        (fun hzB ↦ IsSymmIneq.symm (B.disj z hzB y (B.neg.isExt (Setoid.symm hy) hxB)))
      exact ⟨compPoint x (A.neg.union B.pos) hdisj, compPoint_mem_pointSet _ _ _,
        Or.inl ⟨compPoint_le_iff.mpr ⟨hxA, fun _ ↦ Or.inl⟩,
          compPoint_le_compl_iff.mpr ⟨hxB, fun _ ↦ Or.inr⟩⟩⟩
    · have hdisj : (ExtSubset.singleton x).Disj (B.neg.union A.pos) := fun y hy z hz ↦ hz.elim
        (fun hzB ↦ B.disj y (B.pos.isExt (Setoid.symm hy) hxB) z hzB)
        (fun hzA ↦ IsSymmIneq.symm (A.disj z hzA y (A.neg.isExt (Setoid.symm hy) hxA)))
      exact ⟨compPoint x (B.neg.union A.pos) hdisj, compPoint_mem_pointSet _ _ _,
        Or.inr ⟨compPoint_le_iff.mpr ⟨hxB, fun _ ↦ Or.inl⟩,
          compPoint_le_compl_iff.mpr ⟨hxA, fun _ ↦ Or.inr⟩⟩⟩
/-- Extensionality of the complemented-subset inequality. -/
instance instIsExtIneq [Ineq X] [IsSymmIneq X] : IsExtIneq (CompSubset X) where
  ext {A A' B B'} hA hB h := by rw [equiv_iff_eq] at hA hB; subst hA; subst hB; exact h
/-- Symmetry of the complemented-subset inequality. -/
instance instIsSymmIneq [Ineq X] [IsSymmIneq X] : IsSymmIneq (CompSubset X) where
  symm := fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h.symm⟩
/-- `cor: csineq1`(i): if `X` is inhabited, then `0_X ≠ᵢ 1_X`. -/
theorem botSubset_ineq_topSubset (X : Type u) [Ineq X] [IsExtIneq X] [IsSymmIneq X] [Nonempty X] :
    botSubset X ≠ᵢ topSubset X :=
  (ineq_iff_exists_pos_neg _ _).mpr
    ⟨Classical.arbitrary X, Or.inr ⟨ExtSubset.mem_univ _, ExtSubset.mem_univ _⟩⟩
/-- `cor: csineq1`(ii): if `(x, P) ≠ᵢ (y, Q)`, then `x ≠ᵢ y`. -/
theorem compPoint_ineq_imp [Ineq X] [IsExtIneq X] [IsSymmIneq X] {x y : X} {P Q : ExtSubset X}
    {hP : (ExtSubset.singleton x).Disj P} {hQ : (ExtSubset.singleton y).Disj Q}
    (hne : compPoint x P hP ≠ᵢ compPoint y Q hQ) : x ≠ᵢ y := by
  rcases (ineq_iff_exists_pos_neg _ _).mp hne with ⟨z, ⟨hzx, hzQ⟩ | ⟨hzy, hzP⟩⟩
  · exact IsSymmIneq.symm
      (IsExtIneq.ext (Setoid.refl y) hzx (hQ y (ExtSubset.mem_singleton_self y) z hzQ))
  · exact IsExtIneq.ext (Setoid.refl x) hzy (hP x (ExtSubset.mem_singleton_self x) z hzP)
/-- Type (I) swap algebra structure on `CompSubset X` (`main.tex` lines 2297–2299). -/
noncomputable def instSwapAlgebra (X : Type u) [Ineq X] [IsExtIneq X] [IsSymmIneq X] [Nonempty X] :
    SwapAlgebra (CompSubset X) where
  setoid := CompSubset.instSetoid
  ineq := (· ≠ᵢ ·)
  irrefl_of_equiv := Ineq.irrefl_of_equiv
  sup := CompSubset.union
  inf := CompSubset.inter
  zero := botSubset X
  one := topSubset X
  compl := CompSubset.compl
  zeroOf := CompSubset.zeroOf
  oneOf := CompSubset.oneOf
  sup_congr h₁ h₂ := by
    have ha := (equiv_iff_eq _ _).mp h₁; have hb := (equiv_iff_eq _ _).mp h₂
    subst ha; subst hb; exact (equiv_iff_eq _ _).mpr rfl
  inf_congr h₁ h₂ := by
    have ha := (equiv_iff_eq _ _).mp h₁; have hb := (equiv_iff_eq _ _).mp h₂
    subst ha; subst hb; exact (equiv_iff_eq _ _).mpr rfl
  compl_congr h := by have ha := (equiv_iff_eq _ _).mp h; subst ha; exact (equiv_iff_eq _ _).mpr rfl
  zeroOf_congr h := by
    have ha := (equiv_iff_eq _ _).mp h; subst ha; exact (equiv_iff_eq _ _).mpr rfl
  oneOf_congr h := by
    have ha := (equiv_iff_eq _ _).mp h; subst ha; exact (equiv_iff_eq _ _).mpr rfl
  sup_idem a := (equiv_iff_eq _ _).mpr (by ext x <;> simp)
  sup_comm a b := (equiv_iff_eq _ _).mpr (by ext x <;> simp [or_comm, and_comm])
  sup_assoc a b c := (equiv_iff_eq _ _).mpr (by ext x <;> simp [or_assoc, and_assoc])
  sup_inf_left a b c := (equiv_iff_eq _ _).mpr (by ext x <;> simp <;> tauto)
  zero_ineq_one := botSubset_ineq_topSubset X
  compl_zero := (equiv_iff_eq _ _).mpr compl_botSubset
  compl_compl a := (equiv_iff_eq _ _).mpr (compl_compl a)
  compl_sup a b := (equiv_iff_eq _ _).mpr (compl_union a b)
  sup_compl a := (equiv_iff_eq _ _).mpr (union_compl a)
  inf_compl a := (equiv_iff_eq _ _).mpr (inter_compl a)
  zeroOf_sup a := (equiv_iff_eq _ _).mpr (zeroOf_union a)
  zero_sup a := (equiv_iff_eq _ _).mpr (botSubset_union a)
/-- `CompSubset.instSwapAlgebra X` is a swap algebra of Type (I). -/
theorem instSwapAlgebra_isTypeI (X : Type u) [Ineq X] [IsExtIneq X] [IsSymmIneq X] [Nonempty X] :
    (instSwapAlgebra X).IsTypeI := by
  rw [SwapAlgebra.isTypeI_iff]
  intro a b
  change ((a.union b).inter a ≈ a)
  exact (equiv_iff_eq _ _).mpr (by ext x <;> simp <;> tauto)
/-- Totality in `CompSubset.instSwapAlgebra X` coincides with `CompSubset.IsTotal`. -/
theorem instSwapAlgebra_isTotal_iff (X : Type u) [Ineq X] [IsExtIneq X] [IsSymmIneq X]
    [Nonempty X] (A : CompSubset X) :
    (instSwapAlgebra X).IsTotal A ↔ A.IsTotal := by
  rw [SwapAlgebra.isTotal_iff]
  change A.oneOf ≈ topSubset X ↔ A.IsTotal
  rw [equiv_iff_eq, isTotal_def]
  exact ⟨fun h ↦ congrArg CompSubset.pos h, fun h ↦ CompSubset.ext h rfl⟩

end IneqAndSwapAlgebra

end CompSubset

namespace CompField

section SwapAlgebraInst

variable {X : Type u} [Ineq X] [IsExtIneq X] [IsSymmIneq X]
/-- Every field of complemented subsets `F` carries a Type (I) swap algebra structure
(`rem: cfield1`, line 2553). -/
noncomputable def instSwapAlgebra [Nonempty X] (F : CompField X) : SwapAlgebra ↥F where
  setoid := instIneqSubtype.toSetoid
  ineq := (· ≠ᵢ ·)
  irrefl_of_equiv h hne := Ineq.irrefl_of_equiv h hne
  sup a b := ⟨a.1.union b.1, F.union_mem a.2 b.2⟩
  inf a b := ⟨a.1.inter b.1, F.inter_mem a.2 b.2⟩
  zero := ⟨CompSubset.botSubset X, F.botSubset_mem⟩
  one := ⟨CompSubset.topSubset X, F.topSubset_mem⟩
  compl a := ⟨a.1.compl, F.compl_mem a.2⟩
  zeroOf a := ⟨a.1.zeroOf, F.zeroOf_mem a.2⟩
  oneOf a := ⟨a.1.oneOf, F.oneOf_mem a.2⟩
  sup_congr h₁ h₂ := (CompSubset.instSwapAlgebra X).sup_congr h₁ h₂
  inf_congr h₁ h₂ := (CompSubset.instSwapAlgebra X).inf_congr h₁ h₂
  compl_congr h := (CompSubset.instSwapAlgebra X).compl_congr h
  zeroOf_congr h := (CompSubset.instSwapAlgebra X).zeroOf_congr h
  oneOf_congr h := (CompSubset.instSwapAlgebra X).oneOf_congr h
  sup_idem a := (CompSubset.instSwapAlgebra X).sup_idem a.1
  sup_comm a b := (CompSubset.instSwapAlgebra X).sup_comm a.1 b.1
  sup_assoc a b c := (CompSubset.instSwapAlgebra X).sup_assoc a.1 b.1 c.1
  sup_inf_left a b c := (CompSubset.instSwapAlgebra X).sup_inf_left a.1 b.1 c.1
  zero_ineq_one := (subtype_ineq_iff _ _).mpr (CompSubset.botSubset_ineq_topSubset X)
  compl_zero := (CompSubset.instSwapAlgebra X).compl_zero
  compl_compl a := (CompSubset.instSwapAlgebra X).compl_compl a.1
  compl_sup a b := (CompSubset.instSwapAlgebra X).compl_sup a.1 b.1
  sup_compl a := (CompSubset.instSwapAlgebra X).sup_compl a.1
  inf_compl a := (CompSubset.instSwapAlgebra X).inf_compl a.1
  zeroOf_sup a := (CompSubset.instSwapAlgebra X).zeroOf_sup a.1
  zero_sup a := (CompSubset.instSwapAlgebra X).zero_sup a.1
/-- `CompField.instSwapAlgebra F` is of Type (I) (`rem: cfield1`, line 2553). -/
theorem instSwapAlgebra_isTypeI [Nonempty X] (F : CompField X) :
    (instSwapAlgebra F).IsTypeI := by
  rw [SwapAlgebra.isTypeI_iff]
  intro a b
  exact CompSubset.instSwapAlgebra_isTypeI X a.1 b.1
/-- Totality in `CompField.instSwapAlgebra F` coincides with `CompSubset.IsTotal` on the
underlying complemented subset. -/
theorem instSwapAlgebra_isTotal_iff [Nonempty X] (F : CompField X) (a : ↥F) :
    (instSwapAlgebra F).IsTotal a ↔ a.1.IsTotal := by
  rw [SwapAlgebra.isTotal_iff]
  exact CompSubset.instSwapAlgebra_isTotal_iff X a.1

end SwapAlgebraInst

end CompField

/-! ### Overlapping and disjointness (`def: cineq`, lines 2725–2735) -/

namespace CompSubset

section OverlapsAndDisj

variable {X : Type u} [Ineq X]
/-- Two complemented subsets overlap (`A ≬ B`) if some complemented point belongs to both. -/
def Overlaps (A B : CompSubset X) : Prop := ∃ p ∈ PointSet X, p ≤ A ∧ p ≤ B
theorem overlaps_def (A B : CompSubset X) :
    A.Overlaps B ↔ ∃ p ∈ PointSet X, p ≤ A ∧ p ≤ B := Iff.rfl
/-- `A.Overlaps B` holds iff `A¹` and `B¹` share an element (`∃ x, x ∈ A¹ ∧ x ∈ B¹`). -/
theorem overlaps_iff_exists_mem_pos (A B : CompSubset X) :
    A.Overlaps B ↔ ∃ x : X, x ∈ A.pos ∧ x ∈ B.pos := by
  constructor
  · rintro ⟨p, ⟨x, hxpos⟩, hpA, hpB⟩
    refine ⟨x, ?_, ?_⟩
    · rw [← ExtSubset.singleton_le_iff, ← hxpos]; exact hpA.1
    · rw [← ExtSubset.singleton_le_iff, ← hxpos]; exact hpB.1
  · rintro ⟨x, hxA, hxB⟩
    have hdisj : (ExtSubset.singleton x).Disj (A.neg.union B.neg) := fun y hy z hz ↦
      hz.elim (fun hA ↦ A.disj y (A.pos.isExt (Setoid.symm hy) hxA) z hA)
        (fun hB ↦ B.disj y (B.pos.isExt (Setoid.symm hy) hxB) z hB)
    exact ⟨compPoint x (A.neg.union B.neg) hdisj, compPoint_mem_pointSet _ _ _,
      compPoint_le_iff.mpr ⟨hxA, fun _ h ↦ Or.inl h⟩,
      compPoint_le_iff.mpr ⟨hxB, fun _ h ↦ Or.inr h⟩⟩
/-- `A.Overlaps B` is equivalent to `A.pos.Overlaps B.pos`. -/
theorem overlaps_iff_pos_overlaps (A B : CompSubset X) :
    A.Overlaps B ↔ A.pos.Overlaps B.pos :=
  (overlaps_iff_exists_mem_pos A B).trans (ExtSubset.overlaps_iff_exists_mem A.pos B.pos).symm
/-- Line 2734: `A.Overlaps B ↔ ∃ p ∈ Point(A), ∃ q ∈ Point(B), p = q`. -/
theorem overlaps_iff_exists_pointIn (A B : CompSubset X) :
    A.Overlaps B ↔ ∃ p ∈ PointIn A, ∃ q ∈ PointIn B, p = q := by
  constructor
  · rintro ⟨p, hp, hpA, hpB⟩
    exact ⟨p, mem_PointIn_iff.mpr ⟨hp, hpA⟩, p, mem_PointIn_iff.mpr ⟨hp, hpB⟩, rfl⟩
  · rintro ⟨p, hpA, q, hqB, rfl⟩
    rcases mem_PointIn_iff.mp hpA with ⟨hp, hpA'⟩
    rcases mem_PointIn_iff.mp hqB with ⟨_, hqB'⟩
    exact ⟨p, hp, hpA', hqB'⟩
/-- Literal `def: cineq` disjointness: every `(x, P) ∈ Point(X)` satisfies
`(x, P) ¬ε A ∨ (x, P) ¬ε B`. (Collapses on inhabited sets; see `not_literalDisj_canonPoints`.) -/
def LiteralDisj [IsSymmIneq X] (A B : CompSubset X) : Prop :=
  ∀ p ∈ PointSet X, p ≤ A.compl ∨ p ≤ B.compl
theorem literalDisj_def [IsSymmIneq X] (A B : CompSubset X) :
    A.LiteralDisj B ↔ ∀ p ∈ PointSet X, p ≤ A.compl ∨ p ≤ B.compl := Iff.rfl
/-- Line 2735 for `LiteralDisj`: `(x, P).LiteralDisj (y, Q) → x ≠ᵢ y`. -/
theorem compPoint_literalDisj_imp [IsExtIneq X] [IsSymmIneq X] {x y : X} {P Q : ExtSubset X}
    {hP : (ExtSubset.singleton x).Disj P} {hQ : (ExtSubset.singleton y).Disj Q}
    (h : (compPoint x P hP).LiteralDisj (compPoint y Q hQ)) : x ≠ᵢ y := by
  have he : (ExtSubset.singleton x).Disj (ExtSubset.extEmpty X) := ExtSubset.disj_extEmpty _
  rcases h _ (compPoint_mem_pointSet x (ExtSubset.extEmpty X) he) with hA | hB
  · exact False.elim (Ineq.irrefl x
      (hP x (ExtSubset.mem_singleton_self x) x (compPoint_le_compl_iff.mp hA).1))
  · exact False.elim (ExtSubset.notMem_extEmpty y
      ((compPoint_le_compl_iff.mp hB).2 (ExtSubset.mem_singleton_self y)))

end OverlapsAndDisj

/-! ### Operations on complemented points (`prp: cpoint2`, lines 2742–2791) -/

section PointProp2

variable {X : Type u} {Y : Type v}
/-- `sUnion (Point(A))` always has the same positive part as `A` (`(⋃ Point(A))¹ = A¹`). -/
theorem pos_sUnion_pointIn [Ineq X] (A : CompSubset X) :
    (sUnion (PointIn A)).pos = A.pos := by
  ext x; simp only [mem_pos_sUnion, mem_PointIn_iff, mem_PointSet_iff]
  refine ⟨fun ⟨p, ⟨_, hpA⟩, hxp⟩ ↦ hpA.1 hxp, fun hxA ↦ ?_⟩
  obtain ⟨hdisj, hpA⟩ := compPoint_self_mem A hxA
  exact ⟨compPoint x A.neg hdisj, ⟨compPoint_mem_pointSet x A.neg hdisj, hpA⟩,
    ExtSubset.mem_singleton_self x⟩
/-- Unconditional inclusion `⋃ Point(A) ≤ A`. -/
theorem sUnion_pointIn_le [Ineq X] (A : CompSubset X) : sUnion (PointIn A) ≤ A :=
  ⟨fun _ hx ↦ by rw [← pos_sUnion_pointIn A]; exact hx,
   fun _ hx ↦ mem_neg_sUnion.mpr fun _ hp ↦ (mem_PointIn_iff.mp hp).2.2 hx⟩
/-- Repaired `prp: cpoint2`(i): when `A` is inhabited, `A = ⋃ Point(A)`. -/
theorem eq_sUnion_pointIn_of_isInhabited [Ineq X] {A : CompSubset X} (hA : A.IsInhabited) :
    A = sUnion (PointIn A) := by
  refine le_antisymm ?_ (sUnion_pointIn_le A)
  refine ⟨fun _ hx ↦ ?_, fun _ hx ↦ ?_⟩
  · rw [pos_sUnion_pointIn A]; exact hx
  · rcases hA with ⟨a, haA⟩
    obtain ⟨hdisj, hpA⟩ := compPoint_self_mem A haA
    exact mem_neg_sUnion.mp hx (compPoint a A.neg hdisj)
      (mem_PointIn_iff.mpr ⟨compPoint_mem_pointSet a A.neg hdisj, hpA⟩)
/-- Repaired `prp: cpoint2`(ii) (indexed union): `Point(x)` is closed under nonempty indexed
unions. -/
theorem iUnion_mem_pointAt [Ineq X] {I : Sort v} [Nonempty I] {x : X}
    {f : I → CompSubset X} (hf : ∀ i : I, f i ∈ PointAt x) : iUnion f ∈ PointAt x := by
  change (iUnion f).pos = ExtSubset.singleton x
  ext y; simp only [pos_iUnion, ExtSubset.mem_iUnion_iff]
  refine ⟨fun ⟨i, hy⟩ ↦ (mem_PointAt_iff.mp (hf i)) ▸ hy,
    fun hy ↦ ⟨Classical.arbitrary I, (mem_PointAt_iff.mp (hf (Classical.arbitrary I))) ▸ hy⟩⟩
/-- Repaired `prp: cpoint2`(ii) (indexed intersection): `Point(x)` is closed under nonempty
indexed intersections. -/
theorem iInter_mem_pointAt [Ineq X] {I : Sort v} [Nonempty I] {x : X}
    {f : I → CompSubset X} (hf : ∀ i : I, f i ∈ PointAt x) : iInter f ∈ PointAt x := by
  change (iInter f).pos = ExtSubset.singleton x
  ext y; simp only [pos_iInter, ExtSubset.mem_iInter_iff]
  refine ⟨fun h ↦ (mem_PointAt_iff.mp (hf (Classical.arbitrary I))) ▸ h (Classical.arbitrary I),
    fun hy i ↦ (mem_PointAt_iff.mp (hf i)) ▸ hy⟩
/-- Repaired `prp: cpoint2`(ii) (collection union): `Point(x)` is closed under inhabited
collection unions. -/
theorem sUnion_mem_pointAt [Ineq X] {x : X} {ℱ : ExtSubset (CompSubset X)}
    (hne : ∃ p, p ∈ ℱ) (hℱ : ℱ ≤ PointAt x) : sUnion ℱ ∈ PointAt x := by
  change (sUnion ℱ).pos = ExtSubset.singleton x
  ext y; simp only [mem_pos_sUnion]
  refine ⟨fun ⟨p, hp, hyp⟩ ↦ (mem_PointAt_iff.mp (hℱ hp)) ▸ hyp,
    fun hy ↦ let ⟨p₀, hp₀⟩ := hne; ⟨p₀, hp₀, (mem_PointAt_iff.mp (hℱ hp₀)) ▸ hy⟩⟩
/-- Repaired `prp: cpoint2`(ii) (collection intersection): `Point(x)` is closed under inhabited
collection intersections. -/
theorem sInter_mem_pointAt [Ineq X] {x : X} {ℱ : ExtSubset (CompSubset X)}
    (hne : ∃ p, p ∈ ℱ) (hℱ : ℱ ≤ PointAt x) : sInter ℱ ∈ PointAt x := by
  change (sInter ℱ).pos = ExtSubset.singleton x
  ext y; simp only [mem_pos_sInter]
  refine ⟨fun hy ↦ let ⟨p₀, hp₀⟩ := hne; (mem_PointAt_iff.mp (hℱ hp₀)) ▸ hy p₀ hp₀,
    fun hy p hp ↦ (mem_PointAt_iff.mp (hℱ hp)) ▸ hy⟩
/-- `prp: cpoint2`(iii): if `A` is inhabited and `A ≤ (x, P)`, then `A ∈ Point(x)`. -/
theorem mem_pointAt_of_isInhabited_le [Ineq X] {A : CompSubset X} (hA : A.IsInhabited)
    {x : X} {P : ExtSubset X} {hP : (ExtSubset.singleton x).Disj P}
    (hle : A ≤ compPoint x P hP) : A ∈ PointAt x := by
  rw [mem_PointAt_iff]
  refine le_antisymm hle.1 (ExtSubset.singleton_le_iff.mpr ?_)
  rcases hA with ⟨a, haA⟩
  exact A.pos.isExt (ExtSubset.mem_singleton_iff.mp (hle.1 haA)) haA
/-- `prp: cpoint2`(iv): `(x, ∅_X) ≤ A ↔ x ∈ A¹ ∧ A⁰ = ∅_X`. -/
theorem compPoint_extEmpty_le_iff [Ineq X] [IsExtIneq X] {x : X} {A : CompSubset X}
    (h : (ExtSubset.singleton x).Disj (ExtSubset.extEmpty X)) :
    compPoint x (ExtSubset.extEmpty X) h ≤ A ↔ x ∈ A.pos ∧ A.neg = ExtSubset.extEmpty X := by
  rw [compPoint_le_iff, ExtSubset.le_extEmpty_iff]
/-- `prp: cpoint2`(v): product of points belongs to `Point((x, y))` and preserves inclusion. -/
theorem compPoint_prod_mem_pointAt [Ineq X] [Ineq Y] {x : X} {y : Y}
    {P : ExtSubset X} {Q : ExtSubset Y}
    {hP : (ExtSubset.singleton x).Disj P} {hQ : (ExtSubset.singleton y).Disj Q} :
    (compPoint x P hP).prod (compPoint y Q hQ) ∈ PointAt (x, y) := by
  rw [mem_PointAt_iff]
  ext p; simp only [pos_prod, pos_compPoint, ExtSubset.mem_prod_iff,
    ExtSubset.mem_singleton_iff, prodSetoid_equiv_iff]
/-- `prp: cpoint2`(v): if `(x, P) ≤ A` and `(y, Q) ≤ C`, then `(x, P) × (y, Q) ≤ A × C`. -/
theorem compPoint_prod_le_prod [Ineq X] [Ineq Y] {x : X} {y : Y}
    {P : ExtSubset X} {Q : ExtSubset Y}
    {hP : (ExtSubset.singleton x).Disj P} {hQ : (ExtSubset.singleton y).Disj Q}
    {A : CompSubset X} {C : CompSubset Y}
    (hpA : compPoint x P hP ≤ A) (hqC : compPoint y Q hQ ≤ C) :
    (compPoint x P hP).prod (compPoint y Q hQ) ≤ A.prod C := by
  rw [compPoint_le_iff] at hpA hqC
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rcases ExtSubset.mem_prod_iff.mp hp with ⟨hx, hy⟩
    exact ExtSubset.mem_prod_iff.mpr
      ⟨A.pos.isExt (Setoid.symm hx) hpA.1, C.pos.isExt (Setoid.symm hy) hqC.1⟩
  · rcases hp with hAC | hAC
    · exact Or.inl (ExtSubset.mem_prod_iff.mpr
        ⟨hpA.2 (ExtSubset.mem_prod_iff.mp hAC).1, ExtSubset.mem_univ p.2⟩)
    · exact Or.inr (ExtSubset.mem_prod_iff.mpr
        ⟨ExtSubset.mem_univ p.1, hqC.2 (ExtSubset.mem_prod_iff.mp hAC).2⟩)
/-- `prp: cpoint2`(vi): every complemented point satisfies `p ≤ 1_X` and `p ≤ -0_X`. -/
theorem pointSet_le_topSubset_and_compl_botSubset [Ineq X] [IsExtIneq X] [IsSymmIneq X]
    {p : CompSubset X} (_ : p ∈ PointSet X) :
    p ≤ topSubset X ∧ p ≤ (botSubset X).compl :=
  ⟨le_topSubset p, (compl_botSubset (X := X)) ▸ le_topSubset p⟩
/-- `prp: cpoint2`(vii): monotonicity of point membership (`p ≤ A → A ≤ B → p ≤ B`). -/
theorem point_le_of_le [Ineq X] {p A B : CompSubset X} (hp : p ≤ A) (hAB : A ≤ B) : p ≤ B :=
  hp.trans hAB
/-- `prp: cpoint2`(viii): antitonicity of point non-membership (`p ≤ -B → A ≤ B → p ≤ -A`). -/
theorem point_le_compl_of_le [Ineq X] [IsSymmIneq X] {p A B : CompSubset X}
    (hp : p ≤ B.compl) (hAB : A ≤ B) : p ≤ A.compl :=
  hp.trans ((le_iff_compl_le_compl A B).mp hAB)

end PointProp2

/-! ### Maps and complemented points (`prp: finvpoint1`, `prp: finvpoint2`, `prp: fimagepoint`) -/

section PointMaps

variable {X : Type u} {Y : Type v}
/-- Point inversion `f⁻¹(y, Q) := (g(y), f⁻¹(Q))` for a strongly extensional `f` with left
inverse `g` (`prp: finvpoint1`(i)). -/
def compPointPreimage [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hf : f.IsStronglyExtensional)
    {g : SetoidFun Y X} (hinv : g.IsLeftInverse f)
    (y : Y) (Q : ExtSubset Y) (hQ : (ExtSubset.singleton y).Disj Q) : CompSubset X :=
  compPoint (g y) (ExtSubset.preimage f Q) fun _ hx _ hz ↦ by
    have hfx : f _ ≈ y := Setoid.trans (f.map_equiv hx) (hinv y)
    exact hf (IsExtIneq.ext (Setoid.symm hfx) (Setoid.refl _)
      (hQ y (ExtSubset.mem_singleton_self y) _ (ExtSubset.mem_preimage_iff.mp hz)))
@[simp, grind =] theorem pos_compPointPreimage [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hf : f.IsStronglyExtensional)
    {g : SetoidFun Y X} (hinv : g.IsLeftInverse f)
    (y : Y) (Q : ExtSubset Y) (hQ : (ExtSubset.singleton y).Disj Q) :
    (compPointPreimage hf hinv y Q hQ).pos = ExtSubset.singleton (g y) := rfl
@[simp, grind =] theorem neg_compPointPreimage [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hf : f.IsStronglyExtensional)
    {g : SetoidFun Y X} (hinv : g.IsLeftInverse f)
    (y : Y) (Q : ExtSubset Y) (hQ : (ExtSubset.singleton y).Disj Q) :
    (compPointPreimage hf hinv y Q hQ).neg = ExtSubset.preimage f Q := rfl
/-- `prp: finvpoint1`(i): `f⁻¹(y, Q) ∈ Point(g(y)) ⊆ Point(X)`. -/
theorem compPointPreimage_mem_pointAt [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hf : f.IsStronglyExtensional)
    {g : SetoidFun Y X} (hinv : g.IsLeftInverse f)
    (y : Y) (Q : ExtSubset Y) (hQ : (ExtSubset.singleton y).Disj Q) :
    compPointPreimage hf hinv y Q hQ ∈ PointAt (g y) := rfl
/-- `prp: finvpoint1`(ii): `(y, Q) ≤ B → f⁻¹(y, Q) ≤ f⁻¹(B)`. -/
theorem compPointPreimage_le_preimage [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hf : f.IsStronglyExtensional)
    {g : SetoidFun Y X} (hinv : g.IsLeftInverse f)
    {y : Y} {Q : ExtSubset Y} {hQ : (ExtSubset.singleton y).Disj Q} {B : CompSubset Y}
    (hmem : compPoint y Q hQ ≤ B) :
    compPointPreimage hf hinv y Q hQ ≤ preimage f hf B := by
  rcases compPoint_le_iff.mp hmem with ⟨hyB, hQB⟩
  refine compPoint_le_iff.mpr ⟨?_, fun x hx ↦ ?_⟩
  · exact ExtSubset.mem_preimage_iff.mpr (B.pos.isExt (Setoid.symm (hinv y)) hyB)
  · exact ExtSubset.mem_preimage_iff.mpr (hQB (ExtSubset.mem_preimage_iff.mp hx))
/-- `prp: finvpoint1`(iii): `(y, Q) ¬ε B → f⁻¹(y, Q) ¬ε f⁻¹(B)`. -/
theorem compPointPreimage_le_compl_preimage [Ineq X] [IsSymmIneq X]
    [Ineq Y] [IsExtIneq Y] [IsSymmIneq Y]
    {f : SetoidFun X Y} (hf : f.IsStronglyExtensional)
    {g : SetoidFun Y X} (hinv : g.IsLeftInverse f)
    {y : Y} {Q : ExtSubset Y} {hQ : (ExtSubset.singleton y).Disj Q} {B : CompSubset Y}
    (hmem : compPoint y Q hQ ≤ B.compl) :
    compPointPreimage hf hinv y Q hQ ≤ (preimage f hf B).compl := by
  rw [← preimage_compl f hf B]
  exact compPointPreimage_le_preimage hf hinv hmem
/-- `prp: finvpoint2` (symmetric case): `g` is a left inequality-adjoint to `f` iff `f`
inverses points with `g` and `g` inverses points with `f`. -/
theorem isLeftIneqAdjoint_iff_inversesPoints [Ineq X] [IsExtIneq X] [IsSymmIneq X]
    [Ineq Y] [IsExtIneq Y] [IsSymmIneq Y]
    (f : SetoidFun X Y) (g : SetoidFun Y X) :
    g.IsLeftIneqAdjoint f ↔
      (∀ (y : Y) (Q : ExtSubset Y), (ExtSubset.singleton y).Disj Q →
        (ExtSubset.singleton (g y)).Disj (ExtSubset.preimage f Q)) ∧
      (∀ (x : X) (P : ExtSubset X), (ExtSubset.singleton x).Disj P →
        (ExtSubset.singleton (f x)).Disj (ExtSubset.preimage g P)) := by
  constructor
  · intro hadj
    refine ⟨fun y Q hQ z hz w hw ↦ ?_, fun x P hP z hz w hw ↦ ?_⟩
    · have hfy : y ≠ᵢ f w := IsExtIneq.ext (Setoid.refl y) (Setoid.refl (f w))
        (hQ y (ExtSubset.mem_singleton_self y) (f w) (ExtSubset.mem_preimage_iff.mp hw))
      have hgz : g y ≈ z := Setoid.symm (ExtSubset.mem_singleton_iff.mp hz)
      exact IsExtIneq.ext hgz (Setoid.refl w) ((hadj w y).mpr hfy)
    · have hgx : g w ≠ᵢ x := IsSymmIneq.symm
        (hP x (ExtSubset.mem_singleton_self x) (g w) (ExtSubset.mem_preimage_iff.mp hw))
      have hyw : f x ≠ᵢ w := IsSymmIneq.symm ((hadj x w).mp hgx)
      exact IsExtIneq.ext (Setoid.symm hz) (Setoid.refl w) hyw
  · rintro ⟨hfg, hgf⟩ x y
    constructor
    · intro hgyx
      have hdisj : (ExtSubset.singleton x).Disj (ExtSubset.singleton (g y)) := fun a ha b hb ↦
        IsSymmIneq.symm (IsExtIneq.ext (Setoid.symm hb) (Setoid.symm ha) hgyx)
      have hres := hgf x (ExtSubset.singleton (g y)) hdisj
      exact hres (f x) (ExtSubset.mem_singleton_self (f x)) y
        (ExtSubset.mem_preimage_iff.mpr (ExtSubset.mem_singleton_self (g y))) |> IsSymmIneq.symm
    · intro hyfx
      have hdisj : (ExtSubset.singleton y).Disj (ExtSubset.singleton (f x)) := fun a ha b hb ↦
        IsExtIneq.ext (Setoid.symm ha) (Setoid.symm hb) hyfx
      have hres := hfg y (ExtSubset.singleton (f x)) hdisj
      exact hres (g y) (ExtSubset.mem_singleton_self (g y)) x
        (ExtSubset.mem_preimage_iff.mpr (ExtSubset.mem_singleton_self (f x)))
/-- Point preservation `f(x, P) := (f(x), f(P))` for an inequality-injection `f`. -/
def compPointImage [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hfinj : f.IsIneqInj)
    (x : X) (P : ExtSubset X) (hP : (ExtSubset.singleton x).Disj P) : CompSubset Y :=
  compPoint (f x) (ExtSubset.image f P) fun y hy z hz ↦ by
    rcases ExtSubset.mem_image_iff.mp hz with ⟨p, hpP, hfp⟩
    exact IsExtIneq.ext (Setoid.symm hy) hfp (hfinj (hP x (ExtSubset.mem_singleton_self x) p hpP))
@[simp, grind =] theorem pos_compPointImage [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hfinj : f.IsIneqInj)
    (x : X) (P : ExtSubset X) (hP : (ExtSubset.singleton x).Disj P) :
    (compPointImage hfinj x P hP).pos = ExtSubset.singleton (f x) := rfl
@[simp, grind =] theorem neg_compPointImage [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hfinj : f.IsIneqInj)
    (x : X) (P : ExtSubset X) (hP : (ExtSubset.singleton x).Disj P) :
    (compPointImage hfinj x P hP).neg = ExtSubset.image f P := rfl
/-- `prp: fimagepoint` `(ii) ↔ (iii)`: `f` is an inequality-injection iff `f` preserves
complemented points. -/
theorem isIneqInj_iff_preservesPoints [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    (f : SetoidFun X Y) :
    f.IsIneqInj ↔
      ∀ (x : X) (P : ExtSubset X), (ExtSubset.singleton x).Disj P →
        (ExtSubset.singleton (f x)).Disj (ExtSubset.image f P) := by
  constructor
  · intro hfinj x P hP y hy z hz
    rcases ExtSubset.mem_image_iff.mp hz with ⟨p, hpP, hfp⟩
    exact IsExtIneq.ext (Setoid.symm hy) hfp (hfinj (hP x (ExtSubset.mem_singleton_self x) p hpP))
  · intro hpres x x' hxx'
    have hdisj : (ExtSubset.singleton x).Disj (ExtSubset.singleton x') := fun a ha b hb ↦
      IsExtIneq.ext (Setoid.symm ha) (Setoid.symm hb) hxx'
    exact hpres x (ExtSubset.singleton x') hdisj (f x) (ExtSubset.mem_singleton_self (f x)) (f x')
      ⟨x', ExtSubset.mem_singleton_self x', Setoid.refl (f x')⟩
/-- Unconditional implication `(i) → (ii)` of `prp: fimagepoint`: if `g` is strongly extensional
and `g ∘ f` is an inequality-injection, then `f` is an inequality-injection. -/
theorem isIneqInj_of_comp_isIneqInj [Ineq X] [Ineq Y] {f : SetoidFun X Y}
    {g : SetoidFun Y X} (hgse : g.IsStronglyExtensional) (hgf : (g.comp f).IsIneqInj) :
    f.IsIneqInj :=
  fun _ _ h ↦ hgse (hgf h)
/-- Repaired `prp: fimagepoint` `(i) ↔ (ii)`: when `X` is inhabited and both `X` and `Y` carry
apartness relations, `f` is an inequality-injection iff there exists a strongly extensional
`g : SetoidFun Y X` with `g ∘ f` an inequality-injection. -/
theorem exists_isStronglyExtensional_comp_isIneqInj_iff_isIneqInj
    [Ineq X] [IsApartness X] [Nonempty X]
    [Ineq Y] [IsApartness Y]
    (f : SetoidFun X Y) :
    (∃ g : SetoidFun Y X, g.IsStronglyExtensional ∧ (g.comp f).IsIneqInj) ↔ f.IsIneqInj := by
  classical
  refine ⟨fun ⟨g, hgse, hgf⟩ ↦ isIneqInj_of_comp_isIneqInj hgse hgf, fun hfinj ↦ ?_⟩
  let rY : Y → Y → Prop := fun y₁ y₂ ↦ ¬ (y₁ ≠ᵢ y₂)
  have hrY_eqv : Equivalence rY :=
    ⟨fun y ↦ Ineq.irrefl y, fun h h' ↦ h (IsSymmIneq.symm h'),
     fun {a b c} hab hbc hac ↦ (IsCotransIneq.cotrans hac b).elim
       (fun hba ↦ hab (IsSymmIneq.symm hba))
       (fun hbc' ↦ hbc hbc')⟩
  let x₀ := Classical.arbitrary X
  let pickRaw : Y → X := fun y ↦
    if h : ∃ x : X, rY (f x) y then Classical.choose h else x₀
  have hpick_congr : ∀ y₁ y₂ : Y, rY y₁ y₂ → pickRaw y₁ = pickRaw y₂ := fun y₁ y₂ h₁₂ ↦ by
    have hiff : (∃ x : X, rY (f x) y₁) ↔ (∃ x : X, rY (f x) y₂) :=
      ⟨fun ⟨x, hx⟩ ↦ ⟨x, hrY_eqv.trans hx h₁₂⟩,
       fun ⟨x, hx⟩ ↦ ⟨x, hrY_eqv.trans hx (hrY_eqv.symm h₁₂)⟩⟩
    have hpred : (fun x : X ↦ rY (f x) y₁) = (fun x : X ↦ rY (f x) y₂) :=
      funext fun x ↦ propext ⟨fun hx ↦ hrY_eqv.trans hx h₁₂,
        fun hx ↦ hrY_eqv.trans hx (hrY_eqv.symm h₁₂)⟩
    dsimp only [pickRaw]
    split_ifs with h1 h2 h2'
    · grind
    · exact False.elim (h2 (hiff.mp h1))
    · exact False.elim (h1 (hiff.mpr h2'))
    · rfl
  let g : SetoidFun Y X := ⟨pickRaw, fun {y₁ y₂} hy ↦ by
    have heq : pickRaw y₁ = pickRaw y₂ := hpick_congr y₁ y₂ (Ineq.irrefl_of_equiv hy)
    rw [heq]⟩
  refine ⟨g, fun {y₁ y₂} hgy ↦ ?_, fun {x₁ x₂} hxx' ↦ ?_⟩
  · by_contra hn
    have hgeq : g y₁ = g y₂ := hpick_congr y₁ y₂ hn
    exact Ineq.irrefl (g y₂) (hgeq ▸ hgy)
  · have hmem1 : ∃ x : X, rY (f x) (f x₁) := ⟨x₁, Ineq.irrefl (f x₁)⟩
    have hmem2 : ∃ x : X, rY (f x) (f x₂) := ⟨x₂, Ineq.irrefl (f x₂)⟩
    have hq1 : g (f x₁) = Classical.choose hmem1 := by
      change pickRaw (f x₁) = _; simp only [pickRaw]; split_ifs; rfl
    have hq2 : g (f x₂) = Classical.choose hmem2 := by
      change pickRaw (f x₂) = _; simp only [pickRaw]; split_ifs; rfl
    have hnr1 : ¬ (g (f x₁) ≠ᵢ x₁) := fun hineq ↦
      (hq1 ▸ Classical.choose_spec hmem1) (hfinj hineq)
    have hnr2 : ¬ (g (f x₂) ≠ᵢ x₂) := fun hineq ↦
      (hq2 ▸ Classical.choose_spec hmem2) (hfinj hineq)
    rcases IsCotransIneq.cotrans hxx' (g (f x₁)) with h1 | h2
    · exact False.elim (hnr1 h1)
    · rcases IsCotransIneq.cotrans (IsSymmIneq.symm h2) (g (f x₂)) with h3 | h4
      · exact False.elim (hnr2 h3)
      · exact IsSymmIneq.symm h4
/-- Remark (line 2838): if `f` preserves points and `(x, P) ≤ A`, then `f(x, P) ≤ f(A)`. -/
theorem compPointImage_le_image [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hfinj : f.IsIneqInj) {x : X} {P : ExtSubset X}
    {hP : (ExtSubset.singleton x).Disj P} {A : CompSubset X}
    (hmem : compPoint x P hP ≤ A) :
    compPointImage hfinj x P hP ≤ image f hfinj A := by
  rcases compPoint_le_iff.mp hmem with ⟨hxA, hPA⟩
  refine compPoint_le_iff.mpr ⟨⟨x, hxA, Setoid.refl (f x)⟩, ?_⟩
  rintro _ ⟨a, haA, hfa⟩
  exact ⟨a, hPA haA, hfa⟩

end PointMaps

/-! ### Canonical complemented points (`def: canonicalpoint`, `prp: ccpoint1`, `prp: ccpoint2`) -/

/-- The extensional collection `cPoint(X)` of all canonical complemented points of `X`. -/
def CanonPointSet (X : Type u) [Ineq X] [IsExtIneq X] :
    ExtSubset (CompSubset X) :=
  ⟨{p : CompSubset X |
      ∃ x : X, p.pos = ExtSubset.singleton x ∧ p.neg = (ExtSubset.singleton x).ineqCompl},
   fun hpq hp ↦ by rw [← (equiv_iff_eq _ _).mp hpq]; exact hp⟩
/-- The extensional collection `-cPoint(X)` of all canonical complemented copoints of `X`. -/
def CanonCoPointSet (X : Type u) [Ineq X] [IsExtIneq X] :
    ExtSubset (CompSubset X) :=
  ⟨{p : CompSubset X |
      ∃ x : X, p.neg = ExtSubset.singleton x ∧ p.pos = (ExtSubset.singleton x).ineqCompl},
   fun hpq hp ↦ by rw [← (equiv_iff_eq _ _).mp hpq]; exact hp⟩

section CanonicalPoints

variable {X : Type u} [Ineq X] [IsExtIneq X] [IsSymmIneq X]
/-- The canonical complemented point `x := ({x}, {x}^{≠_X})` (`def: canonicalpoint`). -/
def canonPoint (x : X) : CompSubset X :=
  compPoint x (ExtSubset.singleton x).ineqCompl fun _ hy _ hz ↦
    IsSymmIneq.symm (ExtSubset.mem_ineqCompl_iff.mp hz _ hy)
/-- The canonical complemented copoint `-x := ({x}^{≠_X}, {x})` (`def: canonicalpoint`). -/
def canonCopoint (x : X) : CompSubset X := (canonPoint x).compl
@[simp, grind =] theorem pos_canonPoint (x : X) :
    (canonPoint x).pos = ExtSubset.singleton x := rfl
@[simp, grind =] theorem neg_canonPoint (x : X) :
    (canonPoint x).neg = (ExtSubset.singleton x).ineqCompl := rfl
@[simp, grind =] theorem pos_canonCopoint (x : X) :
    (canonCopoint x).pos = (ExtSubset.singleton x).ineqCompl := rfl
@[simp, grind =] theorem neg_canonCopoint (x : X) :
    (canonCopoint x).neg = ExtSubset.singleton x := rfl
/-- `canonPoint x` equals `(ExtSubset.singleton x).toCompSubset`. -/
theorem canonPoint_eq_toCompSubset (x : X) :
    canonPoint x = (ExtSubset.singleton x).toCompSubset := rfl
/-- Line 2869: `canonPoint x ≠ᵢ canonPoint y ↔ x ≠ᵢ y`. -/
@[simp, grind =] theorem canonPoint_ineq_iff (x y : X) :
    canonPoint x ≠ᵢ canonPoint y ↔ x ≠ᵢ y := by
  refine ⟨compPoint_ineq_imp, fun hxy ↦ ?_⟩
  exact (ineq_iff_exists_pos_neg _ _).mpr ⟨x, Or.inl
    ⟨ExtSubset.mem_singleton_self x, ExtSubset.mem_singleton_ineqCompl_iff.mpr hxy⟩⟩
/-- Canonical point inclusion in `A` (`prp: ccpoint1`(i)): `canonPoint x ≤ A ↔ x ∈ A¹`. -/
@[grind =] theorem canonPoint_le_iff {x : X} {A : CompSubset X} :
    canonPoint x ≤ A ↔ x ∈ A.pos := by
  rw [le_iff, pos_canonPoint, neg_canonPoint, ExtSubset.singleton_le_iff]
  exact ⟨fun h ↦ h.1, fun hxA ↦ ⟨hxA, fun z hz ↦
    ExtSubset.mem_singleton_ineqCompl_iff.mpr
      (IsSymmIneq.symm (A.disj x hxA z hz))⟩⟩
/-- Canonical point non-membership in `A` (`prp: ccpoint1`(i)): `canonPoint x ≤ -A ↔ x ∈ A⁰`. -/
@[grind =] theorem canonPoint_le_compl_iff {x : X} {A : CompSubset X} :
    canonPoint x ≤ A.compl ↔ x ∈ A.neg := by
  rw [canonPoint_le_iff, pos_compl]
/-- `prp: ccpoint1`(ii): `canonPoint x ≤ (x, P) ≤ (x, ∅_X)` for every `(x, P) ∈ Point(X)`. -/
theorem canonPoint_le_compPoint {x : X} {P : ExtSubset X}
    (hP : (ExtSubset.singleton x).Disj P)
    (he : (ExtSubset.singleton x).Disj (ExtSubset.extEmpty X)) :
    canonPoint x ≤ compPoint x P hP ∧ compPoint x P hP ≤ compPoint x (ExtSubset.extEmpty X) he :=
  ⟨canonPoint_le_iff.mpr (ExtSubset.mem_singleton_self x),
   compPoint_le_iff.mpr ⟨ExtSubset.mem_singleton_self x, ExtSubset.extEmpty_le P⟩⟩
/-- The extensional collection `cPoint(A)` of canonical complemented points belonging to `A`. -/
def CanonPointIn (A : CompSubset X) : ExtSubset (CompSubset X) :=
  ⟨{p : CompSubset X | ∃ x : X, x ∈ A.pos ∧ p = canonPoint x},
   fun hpq hp ↦ by rw [← (equiv_iff_eq _ _).mp hpq]; exact hp⟩
/-- The extensional collection `-cPoint(A)` of canonical copoints associated to `cPoint(A)`. -/
def CanonCoPointIn (A : CompSubset X) : ExtSubset (CompSubset X) :=
  ⟨{p : CompSubset X | ∃ x : X, x ∈ A.pos ∧ p = canonCopoint x},
   fun hpq hp ↦ by rw [← (equiv_iff_eq _ _).mp hpq]; exact hp⟩
@[simp, grind =] theorem mem_CanonPointSet_iff {p : CompSubset X} :
    p ∈ CanonPointSet X ↔ ∃ x : X, p = canonPoint x := by
  change (∃ x : X, p.pos = ExtSubset.singleton x ∧ p.neg = (ExtSubset.singleton x).ineqCompl) ↔ _
  exact ⟨fun ⟨x, hp1, hp2⟩ ↦ ⟨x, CompSubset.ext hp1 hp2⟩, fun ⟨x, h⟩ ↦ ⟨x, h ▸ rfl, h ▸ rfl⟩⟩
@[simp, grind =] theorem mem_CanonPointIn_iff {A p : CompSubset X} :
    p ∈ CanonPointIn A ↔ ∃ x : X, x ∈ A.pos ∧ p = canonPoint x := Iff.rfl
@[simp, grind =] theorem mem_CanonCoPointSet_iff {p : CompSubset X} :
    p ∈ CanonCoPointSet X ↔ ∃ x : X, p = canonCopoint x := by
  change (∃ x : X, p.neg = ExtSubset.singleton x ∧ p.pos = (ExtSubset.singleton x).ineqCompl) ↔ _
  exact ⟨fun ⟨x, hp1, hp2⟩ ↦ ⟨x, CompSubset.ext hp2 hp1⟩, fun ⟨x, h⟩ ↦ ⟨x, h ▸ rfl, h ▸ rfl⟩⟩
@[simp, grind =] theorem mem_CanonCoPointIn_iff {A p : CompSubset X} :
    p ∈ CanonCoPointIn A ↔ ∃ x : X, x ∈ A.pos ∧ p = canonCopoint x := Iff.rfl
/-- Membership in `cPoint(A)` is equivalent to being in `cPoint(X)` and included in `A`. -/
theorem mem_CanonPointIn_iff_mem_and_le {A p : CompSubset X} :
    p ∈ CanonPointIn A ↔ p ∈ CanonPointSet X ∧ p ≤ A := by
  rw [mem_CanonPointSet_iff]
  exact ⟨fun ⟨x, hxA, h⟩ ↦ h ▸ ⟨⟨x, rfl⟩, canonPoint_le_iff.mpr hxA⟩,
    fun ⟨⟨x, h⟩, hpA⟩ ↦ h ▸ ⟨x, canonPoint_le_iff.mp (h ▸ hpA), rfl⟩⟩
/-- `⋃ cPoint(A) = \boldsymbol{\mu}(A¹)` unconditionally. -/
theorem sUnion_canonPointIn_eq_toCompSubset (A : CompSubset X) :
    sUnion (CanonPointIn A) = A.pos.toCompSubset := by
  ext y
  · simp only [mem_pos_sUnion, mem_CanonPointIn_iff, ExtSubset.toCompSubset_pos]
    exact ⟨fun ⟨p, ⟨x, hxA, heq⟩, hyp⟩ ↦ by
        rw [heq, pos_canonPoint, ExtSubset.mem_singleton_iff] at hyp
        exact A.pos.isExt (Setoid.symm hyp) hxA,
      fun hyA ↦ ⟨canonPoint y, ⟨y, hyA, rfl⟩, ExtSubset.mem_singleton_self y⟩⟩
  · simp only [mem_neg_sUnion, mem_CanonPointIn_iff, ExtSubset.toCompSubset_neg,
      ExtSubset.mem_ineqCompl_iff]
    exact ⟨fun h x hxA ↦ ExtSubset.mem_singleton_ineqCompl_iff.mp
        (h (canonPoint x) ⟨x, hxA, rfl⟩ : y ∈ (canonPoint x).neg),
      fun h p ⟨x, hxA, heq⟩ ↦ heq ▸ ExtSubset.mem_singleton_ineqCompl_iff.mpr (h x hxA)⟩
/-- Repaired `prp: ccpoint1`(iii): `⋃ cPoint(A) ≤ A` unconditionally. -/
theorem sUnion_canonPointIn_le (A : CompSubset X) : sUnion (CanonPointIn A) ≤ A :=
  sUnion_canonPointIn_eq_toCompSubset A ▸ ⟨le_rfl, neg_le_pos_ineqCompl A⟩
/-- When `A` is `1`-tight, `A = ⋃ cPoint(A)`. -/
theorem IsOneTight.eq_sUnion_canonPointIn {A : CompSubset X} (hA : A.IsOneTight) :
    A = sUnion (CanonPointIn A) :=
  (sUnion_canonPointIn_eq_toCompSubset A).symm ▸ hA.eq_toCompSubset
/-- `prp: ccpoint1`(iv): `canonPoint x ≤ A ∪ B ↔ canonPoint x ≤ A ∨ canonPoint x ≤ B`. -/
theorem canonPoint_union_iff (x : X) (A B : CompSubset X) :
    canonPoint x ≤ A.union B ↔ canonPoint x ≤ A ∨ canonPoint x ≤ B := by
  simp only [canonPoint_le_iff, pos_union, ExtSubset.mem_union_iff]
/-- `prp: ccpoint1`(v): `canonPoint x ≤ -(A ∩ B) ↔ canonPoint x ≤ -A ∨ canonPoint x ≤ -B`. -/
theorem canonPoint_compl_inter_iff (x : X) (A B : CompSubset X) :
    canonPoint x ≤ (A.inter B).compl ↔ canonPoint x ≤ A.compl ∨ canonPoint x ≤ B.compl := by
  simp only [canonPoint_le_compl_iff, neg_inter, ExtSubset.mem_union_iff]
/-- `prp: ccpoint1`(vi): `canonPoint x ≤ ⋃ i, G i ↔ ∃ i, canonPoint x ≤ G i`. -/
theorem canonPoint_iUnion_iff {I : Sort v} (x : X) (G : I → CompSubset X) :
    canonPoint x ≤ iUnion G ↔ ∃ i : I, canonPoint x ≤ G i := by
  simp only [canonPoint_le_iff, pos_iUnion, ExtSubset.mem_iUnion_iff]
/-- `prp: ccpoint1`(vi) (collection form): `canonPoint x ≤ ⋃ ℱ ↔ ∃ A ∈ ℱ, canonPoint x ≤ A`. -/
theorem canonPoint_sUnion_iff (x : X) (ℱ : ExtSubset (CompSubset X)) :
    canonPoint x ≤ sUnion ℱ ↔ ∃ A ∈ ℱ, canonPoint x ≤ A := by
  simp only [canonPoint_le_iff, mem_pos_sUnion]
/-- `prp: ccpoint1`(vii): `canonPoint x ≤ -(⋂ i, G i) ↔ ∃ i, canonPoint x ≤ -(G i)`. -/
theorem canonPoint_compl_iInter_iff {I : Sort v} (x : X) (G : I → CompSubset X) :
    canonPoint x ≤ (iInter G).compl ↔ ∃ i : I, canonPoint x ≤ (G i).compl := by
  simp only [canonPoint_le_compl_iff, neg_iInter, ExtSubset.mem_iUnion_iff]
/-- `prp: ccpoint1`(vii) (collection form): `canonPoint x ≤ -(⋂ ℱ) ↔ ∃ A ∈ ℱ, canonPoint x ≤ -A`. -/
theorem canonPoint_compl_sInter_iff (x : X) (ℱ : ExtSubset (CompSubset X)) :
    canonPoint x ≤ (sInter ℱ).compl ↔ ∃ A ∈ ℱ, canonPoint x ≤ A.compl := by
  simp only [canonPoint_le_compl_iff, mem_neg_sInter]
/-- `prp: ccpoint1`(viii): `canonPoint x ≤ f⁻¹(H) ↔ canonPoint (f x) ≤ H`. -/
theorem canonPoint_preimage_iff {Y : Type v} [Ineq Y] [IsExtIneq Y] [IsSymmIneq Y]
    (f : SetoidFun X Y) (hf : f.IsStronglyExtensional) (H : CompSubset Y) (x : X) :
    canonPoint x ≤ preimage f hf H ↔ canonPoint (f x) ≤ H := by
  simp only [canonPoint_le_iff, pos_preimage, ExtSubset.mem_preimage_iff]
/-- `prp: ccpoint2`: `A ≤ B ↔ ∀ p ∈ cPoint(X), (p ≤ A → p ≤ B) ∧ (p ≤ -B → p ≤ -A)`. -/
theorem le_iff_forall_canonPointSet (A B : CompSubset X) :
    A ≤ B ↔ ∀ p ∈ CanonPointSet X, (p ≤ A → p ≤ B) ∧ (p ≤ B.compl → p ≤ A.compl) := by
  simp only [mem_CanonPointSet_iff]
  refine ⟨fun hAB p ⟨x, h⟩ ↦ h ▸ ⟨fun hpA ↦ hpA.trans hAB,
      fun hpB ↦ hpB.trans ((le_iff_compl_le_compl A B).mp hAB)⟩,
    fun h ↦ ⟨fun x hxA ↦ ?_, fun x hxB ↦ ?_⟩⟩
  · exact canonPoint_le_iff.mp ((h (canonPoint x) ⟨x, rfl⟩).1 (canonPoint_le_iff.mpr hxA))
  · exact canonPoint_le_compl_iff.mp
      ((h (canonPoint x) ⟨x, rfl⟩).2 (canonPoint_le_compl_iff.mpr hxB))
/-- Disjointness via canonical complemented points (`def: cineq`, repaired):
`∀ p ∈ cPoint(X), p ≤ -A ∨ p ≤ -B`. -/
def CanonDisj (A B : CompSubset X) : Prop :=
  ∀ p ∈ CanonPointSet X, p ≤ A.compl ∨ p ≤ B.compl
theorem canonDisj_def (A B : CompSubset X) :
    A.CanonDisj B ↔ ∀ p ∈ CanonPointSet X, p ≤ A.compl ∨ p ≤ B.compl := Iff.rfl
/-- `A.CanonDisj B` holds iff `∀ x : X, x ∈ A⁰ ∨ x ∈ B⁰`. -/
theorem canonDisj_iff_forall_mem_neg (A B : CompSubset X) :
    A.CanonDisj B ↔ ∀ x : X, x ∈ A.neg ∨ x ∈ B.neg := by
  simp only [CanonDisj, mem_CanonPointSet_iff]
  exact ⟨fun h x ↦ by simpa only [canonPoint_le_compl_iff] using h (canonPoint x) ⟨x, rfl⟩,
    fun h p ⟨x, heq⟩ ↦ heq ▸ by simpa only [canonPoint_le_compl_iff] using h x⟩
/-- `CanonDisj` implies positive disjointness of positive parts (`A¹ ≬ B¹`) and
`A¹ ≤ B⁰ ∧ B¹ ≤ A⁰`. -/
theorem CanonDisj.pos_disj_and_le_neg {A B : CompSubset X} (h : A.CanonDisj B) :
    A.pos.Disj B.pos ∧ A.pos ≤ B.neg ∧ B.pos ≤ A.neg := by
  have hneg := (canonDisj_iff_forall_mem_neg A B).mp h
  have hAB : A.pos ≤ B.neg := fun x hxA ↦
    (hneg x).resolve_left fun hxA0 ↦ Ineq.irrefl x (A.disj x hxA x hxA0)
  have hBA : B.pos ≤ A.neg := fun x hxB ↦
    (hneg x).resolve_right fun hxB0 ↦ Ineq.irrefl x (B.disj x hxB x hxB0)
  exact ⟨fun x hxA y hyB ↦ A.disj x hxA y (hBA hyB), hAB, hBA⟩
/-- Line 2735 under `CanonDisj`: `(x, P).CanonDisj (y, Q) → x ≠ᵢ y`. -/
theorem compPoint_canonDisj_imp {x y : X} {P Q : ExtSubset X}
    {hP : (ExtSubset.singleton x).Disj P} {hQ : (ExtSubset.singleton y).Disj Q}
    (h : (compPoint x P hP).CanonDisj (compPoint y Q hQ)) : x ≠ᵢ y :=
  (h.pos_disj_and_le_neg).1 x (ExtSubset.mem_singleton_self x) y (ExtSubset.mem_singleton_self y)

end CanonicalPoints

end CompSubset

/-! ### Source-errata and sharpness counterexamples -/

section ErrataCounterexamples

@[instance_reducible] private def asymBoolIneq : Ineq Bool where
  r := Eq
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
  ineq a b := a = false ∧ b = true
  irrefl_of_equiv := by rintro a b rfl ⟨rfl, h⟩; cases h

private theorem isExtIneq_asymBool : @IsExtIneq Bool asymBoolIneq :=
  @IsExtIneq.mk Bool asymBoolIneq fun {_ _ _ _} hx hy h ↦ by cases hx; cases hy; exact h
/-- Counterexample to `prp: cpoint1`(i) without inhabitedness: on canonical `Bool`,
`(∅, ∅)` and `(∅, {true})` satisfy `∀ p ∈ Point(Bool), p ≤ A → p ≤ B` yet `¬ (A ≤ B)`. -/
theorem not_le_iff_forall_pointSet_le_of_empty :
    ∃ A B : CompSubset Bool,
      (∀ p ∈ CompSubset.PointSet Bool, p ≤ A → p ≤ B) ∧ ¬ (A ≤ B) := by
  let A : CompSubset Bool := ⟨ExtSubset.extEmpty Bool, ExtSubset.extEmpty Bool,
    ExtSubset.extEmpty_disj _⟩
  let B : CompSubset Bool := ⟨ExtSubset.extEmpty Bool, ExtSubset.singleton true,
    ExtSubset.extEmpty_disj _⟩
  exact ⟨A, B, CompSubset.forall_pointSet_le_iff.mpr ⟨le_rfl, fun ⟨x, hx⟩ ↦
    False.elim (ExtSubset.notMem_extEmpty x hx)⟩, fun hAB ↦
    ExtSubset.notMem_extEmpty true (hAB.2 (ExtSubset.mem_singleton_self true))⟩
/-- Counterexample to line 2698 without inhabitedness: `(∅, ∅)` and `(∅, {true})` on canonical
`Bool` agree on all complemented points (`p ≤ A ↔ p ≤ B`) yet `A ≠ B`. -/
theorem not_eq_iff_forall_pointSet_le_of_empty :
    ∃ A B : CompSubset Bool,
      (∀ p ∈ CompSubset.PointSet Bool, p ≤ A ↔ p ≤ B) ∧ A ≠ B := by
  let A : CompSubset Bool := ⟨ExtSubset.extEmpty Bool, ExtSubset.extEmpty Bool,
    ExtSubset.extEmpty_disj _⟩
  let B : CompSubset Bool := ⟨ExtSubset.extEmpty Bool, ExtSubset.singleton true,
    ExtSubset.extEmpty_disj _⟩
  refine ⟨A, B, fun p ⟨x, hxpos⟩ ↦ ⟨fun hpA ↦ False.elim (ExtSubset.notMem_extEmpty x
      (by rw [← ExtSubset.singleton_le_iff, ← hxpos]; exact hpA.1)),
    fun hpB ↦ False.elim (ExtSubset.notMem_extEmpty x
      (by rw [← ExtSubset.singleton_le_iff, ← hxpos]; exact hpB.1))⟩,
    fun heq ↦ ExtSubset.notMem_extEmpty true (heq ▸ ExtSubset.mem_singleton_self true :
      true ∈ A.neg)⟩
/-- Counterexample to `def: cineq` (`LiteralDisj`, line 2728): on canonical `Bool`,
`canonPoint false` and `canonPoint true` are `CanonDisj` yet fail `LiteralDisj` at `(false, ∅)`. -/
theorem not_literalDisj_canonPoints :
    ∃ A B : CompSubset Bool, A.CanonDisj B ∧ ¬ A.LiteralDisj B := by
  refine ⟨CompSubset.canonPoint false, CompSubset.canonPoint true,
    (CompSubset.canonDisj_iff_forall_mem_neg _ _).mpr fun x ↦ by
      cases x
      · exact Or.inr (ExtSubset.mem_singleton_ineqCompl_iff.mpr (by change false ≠ true; decide))
      · exact Or.inl (ExtSubset.mem_singleton_ineqCompl_iff.mpr (by change true ≠ false; decide)),
    fun hlit ↦ ?_⟩
  rcases hlit _ (CompSubset.compPoint_mem_pointSet false (ExtSubset.extEmpty Bool)
      (ExtSubset.disj_extEmpty _)) with hA | hB
  · exact ExtSubset.notMem_extEmpty false
      ((CompSubset.compPoint_le_compl_iff.mp hA).2 (ExtSubset.mem_singleton_self false))
  · exact ExtSubset.notMem_extEmpty true
      ((CompSubset.compPoint_le_compl_iff.mp hB).2 (ExtSubset.mem_singleton_self true))
/-- Counterexample to `prp: cpoint2`(i) without inhabitedness: `(∅, ∅) ≠ ⋃ Point(∅, ∅)`. -/
theorem not_eq_sUnion_pointIn_of_empty :
    ∃ A : CompSubset Bool, A ≠ CompSubset.sUnion (CompSubset.PointIn A) := by
  let A : CompSubset Bool := ⟨ExtSubset.extEmpty Bool, ExtSubset.extEmpty Bool,
    ExtSubset.extEmpty_disj _⟩
  refine ⟨A, fun heq ↦ ExtSubset.notMem_extEmpty true ?_⟩
  have hmem : true ∈ (CompSubset.sUnion (CompSubset.PointIn A)).neg :=
    CompSubset.mem_neg_sUnion.mpr fun p hp ↦ by
      rcases CompSubset.mem_PointIn_iff.mp hp with ⟨⟨x, hxpos⟩, hpA⟩
      exact False.elim (ExtSubset.notMem_extEmpty x
        (by rw [← ExtSubset.singleton_le_iff, ← hxpos]; exact hpA.1))
  change true ∈ A.neg; rw [heq]; exact hmem
/-- Counterexample to `prp: cpoint2`(ii) for empty indexed unions on `Bool`. -/
theorem not_pointAt_iUnion_of_empty :
    ∃ (x : Bool) (f : Empty → CompSubset Bool),
      (∀ i : Empty, f i ∈ CompSubset.PointAt x) ∧
      CompSubset.iUnion f ∉ CompSubset.PointAt x :=
  ⟨false, Empty.elim, fun i ↦ Empty.elim i, fun h ↦ by
    have hm : false ∈ (CompSubset.iUnion (Empty.elim : Empty → CompSubset Bool)).pos := by
      rw [CompSubset.mem_PointAt_iff.mp h]; exact ExtSubset.mem_singleton_self false
    rcases ExtSubset.mem_iUnion_iff.mp hm with ⟨i, _⟩; exact Empty.elim i⟩
/-- Counterexample to `prp: cpoint2`(ii) for empty indexed intersections on `Bool`. -/
theorem not_pointAt_iInter_of_empty :
    ∃ (x : Bool) (f : Empty → CompSubset Bool),
      (∀ i : Empty, f i ∈ CompSubset.PointAt x) ∧
      CompSubset.iInter f ∉ CompSubset.PointAt x :=
  ⟨false, Empty.elim, fun i ↦ Empty.elim i, fun h ↦ by
    have hm : true ∈ (CompSubset.iInter (Empty.elim : Empty → CompSubset Bool)).pos :=
      ExtSubset.mem_iInter_iff.mpr fun i ↦ Empty.elim i
    rw [CompSubset.mem_PointAt_iff.mp h] at hm; cases hm⟩
/-- Counterexample to `prp: cpoint2`(ii) for empty collection unions on `Bool`. -/
theorem not_pointAt_sUnion_of_empty :
    ∃ (x : Bool) (ℱ : ExtSubset (CompSubset Bool)),
      ℱ ≤ CompSubset.PointAt x ∧ CompSubset.sUnion ℱ ∉ CompSubset.PointAt x :=
  ⟨false, ExtSubset.weakEmpty (CompSubset Bool),
   fun _ h ↦ False.elim (ExtSubset.notMem_weakEmpty _ h), fun h ↦ by
    have hm : false ∈ (CompSubset.sUnion (ExtSubset.weakEmpty (CompSubset Bool))).pos := by
      rw [CompSubset.mem_PointAt_iff.mp h]; exact ExtSubset.mem_singleton_self false
    rcases CompSubset.mem_pos_sUnion.mp hm with ⟨_, hA, _⟩; exact ExtSubset.notMem_weakEmpty _ hA⟩
/-- Counterexample to `prp: cpoint2`(ii) for empty collection intersections on `Bool`. -/
theorem not_pointAt_sInter_of_empty :
    ∃ (x : Bool) (ℱ : ExtSubset (CompSubset Bool)),
      ℱ ≤ CompSubset.PointAt x ∧ CompSubset.sInter ℱ ∉ CompSubset.PointAt x :=
  ⟨false, ExtSubset.weakEmpty (CompSubset Bool),
   fun _ h ↦ False.elim (ExtSubset.notMem_weakEmpty _ h), fun h ↦ by
    have hm : true ∈ (CompSubset.sInter (ExtSubset.weakEmpty (CompSubset Bool))).pos :=
      CompSubset.mem_pos_sInter.mpr fun _ hA ↦ False.elim (ExtSubset.notMem_weakEmpty _ hA)
    rw [CompSubset.mem_PointAt_iff.mp h] at hm; cases hm⟩
/-- Counterexample to `prp: finvpoint2` without symmetry (`IsSymmIneq`): both directions fail on
`Bool` with `asymBoolIneq`. -/
theorem not_isLeftIneqAdjoint_iff_inversesPoints_without_symm :
    ∃ (iX iY : Ineq Bool) (_ : @IsExtIneq Bool iX) (_ : @IsExtIneq Bool iY)
      (f : @SetoidFun Bool Bool iX.toSetoid iY.toSetoid)
      (g : @SetoidFun Bool Bool iY.toSetoid iX.toSetoid),
      @SetoidFun.IsLeftIneqAdjoint Bool Bool iX iY g f ∧
      ¬ (∀ (x : Bool) (P : @ExtSubset Bool iX.toSetoid),
          @ExtSubset.Disj Bool iX (@ExtSubset.singleton Bool iX.toSetoid x) P →
          @ExtSubset.Disj Bool iY (@ExtSubset.singleton Bool iY.toSetoid (f x))
            (@ExtSubset.preimage Bool Bool iY.toSetoid iX.toSetoid g P)) ∧
      ∃ (f' : @SetoidFun Bool Bool iX.toSetoid iX.toSetoid)
        (g' : @SetoidFun Bool Bool iX.toSetoid iX.toSetoid),
        (∀ (y : Bool) (Q : @ExtSubset Bool iX.toSetoid),
           @ExtSubset.Disj Bool iX (@ExtSubset.singleton Bool iX.toSetoid y) Q →
           @ExtSubset.Disj Bool iX (@ExtSubset.singleton Bool iX.toSetoid (g' y))
             (@ExtSubset.preimage Bool Bool iX.toSetoid iX.toSetoid f' Q)) ∧
        (∀ (x : Bool) (P : @ExtSubset Bool iX.toSetoid),
           @ExtSubset.Disj Bool iX (@ExtSubset.singleton Bool iX.toSetoid x) P →
           @ExtSubset.Disj Bool iX (@ExtSubset.singleton Bool iX.toSetoid (f' x))
             (@ExtSubset.preimage Bool Bool iX.toSetoid iX.toSetoid g' P)) ∧
        ¬ @SetoidFun.IsLeftIneqAdjoint Bool Bool iX iX g' f' := by
  let cf : @SetoidFun Bool Bool asymBoolIneq.toSetoid asymBoolIneq.toSetoid :=
    ⟨fun _ ↦ false, fun _ ↦ rfl⟩
  let ct : @SetoidFun Bool Bool asymBoolIneq.toSetoid asymBoolIneq.toSetoid :=
    ⟨fun _ ↦ true, fun _ ↦ rfl⟩
  refine ⟨asymBoolIneq, asymBoolIneq, isExtIneq_asymBool, isExtIneq_asymBool, cf, ct,
    fun _ _ ↦ ⟨fun h ↦ False.elim (Bool.noConfusion h.1),
      fun h ↦ False.elim (Bool.noConfusion h.2)⟩,
    fun h ↦ ?_, cf, cf, ?_, ?_, fun hadj ↦ ?_⟩
  · have hbad := h false (@ExtSubset.singleton Bool asymBoolIneq.toSetoid true)
      fun _ ha _ hb ↦ by cases ha; cases hb; exact ⟨rfl, rfl⟩
    exact False.elim (Bool.noConfusion (hbad false rfl false
      ((@ExtSubset.mem_preimage_iff Bool Bool asymBoolIneq.toSetoid asymBoolIneq.toSetoid ct
        (@ExtSubset.singleton Bool asymBoolIneq.toSetoid true) false).mpr rfl)).2)
  · intro y Q hQ z hz w hw; cases hz
    have hwQ := (@ExtSubset.mem_preimage_iff Bool Bool asymBoolIneq.toSetoid
      asymBoolIneq.toSetoid cf Q w).mp hw
    cases y
    · exact False.elim (Bool.noConfusion (hQ false rfl false hwQ).2)
    · exact False.elim (Bool.noConfusion (hQ true rfl false hwQ).1)
  · intro x P hP z hz w hw; cases hz
    have hwP := (@ExtSubset.mem_preimage_iff Bool Bool asymBoolIneq.toSetoid
      asymBoolIneq.toSetoid cf P w).mp hw
    cases x
    · exact False.elim (Bool.noConfusion (hP false rfl false hwP).2)
    · exact False.elim (Bool.noConfusion (hP true rfl false hwP).1)
  · exact False.elim (Bool.noConfusion ((hadj true true).mp
      (show @Ineq.ineq Bool asymBoolIneq (cf true) true from ⟨rfl, rfl⟩)).1)
/-- Counterexample to `prp: fimagepoint` `(ii) → (i)` when `X` is empty (`Empty → Bool`). -/
theorem not_isIneqInj_imp_leftRetract_of_empty :
    let _ : Ineq Empty := Ineq.ofEq Empty
    ∃ f : SetoidFun Empty Bool, f.IsIneqInj ∧
      ¬ ∃ g : SetoidFun Bool Empty, g.IsStronglyExtensional ∧ (g.comp f).IsIneqInj := by
  let iE : Ineq Empty := Ineq.ofEq Empty
  exact ⟨⟨Empty.elim, fun {x} ↦ Empty.elim x⟩, fun {x} ↦ Empty.elim x, fun ⟨g, _⟩ ↦
    Empty.elim (g false)⟩
/-- Counterexample to `prp: fimagepoint` `(ii) → (i)` when the codomain lacks cotransitivity:
`f : Bool → Fin 3` (`false ↦ 0`, `true ↦ 1`) where `0 ≠ᵢ 1` and `1 ≠ᵢ 0` only. -/
theorem not_isIneqInj_imp_leftRetract_without_cotrans_codomain :
    ∃ (iY : Ineq (Fin 3)) (_ : @IsExtIneq (Fin 3) iY) (_ : @IsSymmIneq (Fin 3) iY)
      (f : @SetoidFun Bool (Fin 3) Bool.instIneq.toSetoid iY.toSetoid),
      @SetoidFun.IsIneqInj Bool (Fin 3) Bool.instIneq iY f ∧
      ¬ ∃ g : @SetoidFun (Fin 3) Bool iY.toSetoid Bool.instIneq.toSetoid,
          @SetoidFun.IsStronglyExtensional (Fin 3) Bool iY Bool.instIneq g ∧
          @SetoidFun.IsIneqInj Bool Bool Bool.instIneq Bool.instIneq (g.comp f) := by
  let iY : Ineq (Fin 3) :=
    { r := Eq, iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
      ineq := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
      irrefl_of_equiv := by rintro a b rfl (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h }
  let hExtY : @IsExtIneq (Fin 3) iY :=
    @IsExtIneq.mk (Fin 3) iY fun {_ _ _ _} hx hy h ↦ by cases hx; cases hy; exact h
  let hSymmY : @IsSymmIneq (Fin 3) iY := @IsSymmIneq.mk (Fin 3) iY fun {_ _} h ↦
    h.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩) (fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩)
  let f : @SetoidFun Bool (Fin 3) Bool.instIneq.toSetoid iY.toSetoid :=
    ⟨fun b ↦ if b then 1 else 0, fun h ↦ congrArg (fun b ↦ if b then (1 : Fin 3) else 0) h⟩
  refine ⟨iY, hExtY, hSymmY, f, fun a b hab ↦ ?_, fun ⟨g, hgse, hgf⟩ ↦ ?_⟩
  · cases a <;> cases b <;> [exact False.elim (hab rfl); exact Or.inl ⟨rfl, rfl⟩;
      exact Or.inr ⟨rfl, rfl⟩; exact False.elim (hab rfl)]
  · have h01 : g 0 ≠ g 1 := hgf (show false ≠ true by decide)
    have h02 : ¬ (g 0 ≠ g 2) := fun h ↦ by
      rcases hgse h with ⟨_, h21⟩ | ⟨_, h20⟩ <;> [cases h21; cases h20]
    have h21 : ¬ (g 2 ≠ g 1) := fun h ↦ by
      rcases hgse h with ⟨h20, _⟩ | ⟨h21, _⟩ <;> [cases h20; cases h21]
    cases h2 : g 2 <;> cases h0 : g 0 <;> cases h1 : g 1
    · exact h01 (h0.trans h1.symm)
    · exact h21 (by rw [h2, h1]; decide)
    · exact h02 (by rw [h0, h2]; decide)
    · exact h02 (by rw [h0, h2]; decide)
    · exact h02 (by rw [h0, h2]; decide)
    · exact h02 (by rw [h0, h2]; decide)
    · exact h21 (by rw [h2, h1]; decide)
    · exact h01 (h0.trans h1.symm)

private def fin4PathEdge (a b : Fin 4) : Bool :=
  (a == 0 && b == 2) || (a == 2 && b == 0) || (a == 1 && b == 3) ||
  (a == 3 && b == 1) || (a == 2 && b == 3) || (a == 3 && b == 2)
/-- Counterexample to `prp: fimagepoint` `(ii) → (i)` when the domain lacks cotransitivity:
`f : Fin 4 → Fin 3` (`0 ↦ 0, 1 ↦ 0, 2 ↦ 1, 3 ↦ 2`) with symmetric bipartite path `0-2-3-1`. -/
theorem not_isIneqInj_imp_leftRetract_without_cotrans_domain :
    let iY : Ineq (Fin 3) := Ineq.ofEq (Fin 3)
    ∃ (iX : Ineq (Fin 4)) (_ : @IsExtIneq (Fin 4) iX) (_ : @IsSymmIneq (Fin 4) iX)
      (f : @SetoidFun (Fin 4) (Fin 3) iX.toSetoid iY.toSetoid),
      @SetoidFun.IsIneqInj (Fin 4) (Fin 3) iX iY f ∧
      ¬ ∃ g : @SetoidFun (Fin 3) (Fin 4) iY.toSetoid iX.toSetoid,
          @SetoidFun.IsStronglyExtensional (Fin 3) (Fin 4) iY iX g ∧
          @SetoidFun.IsIneqInj (Fin 4) (Fin 4) iX iX (g.comp f) := by
  let iY : Ineq (Fin 3) := Ineq.ofEq (Fin 3)
  let iX : Ineq (Fin 4) :=
    { r := Eq, iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
      ineq := fun a b ↦ fin4PathEdge a b = true
      irrefl_of_equiv := by rintro a b rfl hab; revert a hab; decide }
  let hExtX : @IsExtIneq (Fin 4) iX :=
    @IsExtIneq.mk (Fin 4) iX fun {_ _ _ _} hx hy h ↦ by cases hx; cases hy; exact h
  let hSymmX : @IsSymmIneq (Fin 4) iX := @IsSymmIneq.mk (Fin 4) iX fun {a b} hab ↦
    (by decide : ∀ u v : Fin 4, fin4PathEdge u v = true → fin4PathEdge v u = true) a b hab
  let fFun : Fin 4 → Fin 3 := fun a ↦ match a with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2
  let f : @SetoidFun (Fin 4) (Fin 3) iX.toSetoid iY.toSetoid := ⟨fFun, fun h ↦ congrArg fFun h⟩
  refine ⟨iX, hExtX, hSymmX, f, fun a b hab ↦
    (by decide : ∀ u v : Fin 4, fin4PathEdge u v = true → fFun u ≠ fFun v) a b hab,
    fun ⟨g, _, hgf⟩ ↦ ?_⟩
  exact (by decide : ∀ x y z : Fin 4,
      ¬ (fin4PathEdge x y = true ∧ fin4PathEdge x z = true ∧ fin4PathEdge y z = true))
    (g 0) (g 1) (g 2)
    ⟨hgf (show fin4PathEdge 0 2 = true by decide),
     hgf (show fin4PathEdge 1 3 = true by decide),
     hgf (show fin4PathEdge 2 3 = true by decide)⟩
/-- Counterexample to lines 2838–2840: for the non-embedding inequality-injection
`f : Fin 3 → Bool` (`0 ↦ false, 1 ↦ true, 2 ↦ true`), `f(1, {0}) ≤ -f({0}, {2})` yet
`(1, {0}) ≰ -({0}, {2})`. -/
theorem not_compPointImage_le_compl_image_imp_le_compl_without_isEmbedding :
    ∃ (iX : Ineq (Fin 3)) (_ : @IsExtIneq (Fin 3) iX) (_ : @IsSymmIneq (Fin 3) iX)
      (f : @SetoidFun (Fin 3) Bool iX.toSetoid Bool.instIneq.toSetoid)
      (hfinj : @SetoidFun.IsIneqInj (Fin 3) Bool iX Bool.instIneq f)
      (A : @CompSubset (Fin 3) iX) (x : Fin 3) (P : @ExtSubset (Fin 3) iX.toSetoid)
      (hP : @ExtSubset.Disj (Fin 3) iX (@ExtSubset.singleton (Fin 3) iX.toSetoid x) P),
      @CompSubset.compPointImage (Fin 3) Bool iX Bool.instIneq _ f hfinj x P hP ≤
        (@CompSubset.image (Fin 3) Bool iX Bool.instIneq _ f hfinj A).compl ∧
      ¬ @CompSubset.compPoint (Fin 3) iX x P hP ≤
        (@CompSubset.compl (Fin 3) iX ‹_› A) := by
  let e3 : Fin 3 → Fin 3 → Bool := fun a b ↦
    (a == 0 && (b == 1 || b == 2)) || ((a == 1 || a == 2) && b == 0)
  let iX : Ineq (Fin 3) :=
    { r := Eq, iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
      ineq := fun a b ↦ e3 a b = true
      irrefl_of_equiv := by rintro a b rfl hab; revert a hab; decide }
  let hExtX : @IsExtIneq (Fin 3) iX :=
    @IsExtIneq.mk (Fin 3) iX fun {_ _ _ _} hx hy h ↦ by cases hx; cases hy; exact h
  let hSymmX : @IsSymmIneq (Fin 3) iX := @IsSymmIneq.mk (Fin 3) iX fun {a b} hab ↦
    (by decide : ∀ u v : Fin 3, e3 u v = true → e3 v u = true) a b hab
  let fFun : Fin 3 → Bool := fun a ↦ decide (a ≠ 0)
  let f : @SetoidFun (Fin 3) Bool iX.toSetoid Bool.instIneq.toSetoid :=
    ⟨fFun, fun h ↦ congrArg fFun h⟩
  let hfinj : @SetoidFun.IsIneqInj (Fin 3) Bool iX Bool.instIneq f := fun a b hab ↦
    (by decide : ∀ u v : Fin 3, e3 u v = true → fFun u ≠ fFun v) a b hab
  let A : @CompSubset (Fin 3) iX := @CompSubset.mk (Fin 3) iX
    (@ExtSubset.singleton (Fin 3) iX.toSetoid 0)
    (@ExtSubset.singleton (Fin 3) iX.toSetoid 2)
    (fun a ha b hb ↦ by cases ha; cases hb; change e3 0 2 = true; decide)
  let P : @ExtSubset (Fin 3) iX.toSetoid := @ExtSubset.singleton (Fin 3) iX.toSetoid 0
  let hP : @ExtSubset.Disj (Fin 3) iX (@ExtSubset.singleton (Fin 3) iX.toSetoid 1) P :=
    fun a ha b hb ↦ by cases ha; cases hb; change e3 1 0 = true; decide
  refine ⟨iX, hExtX, hSymmX, f, hfinj, A, 1, P, hP, ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩, fun hle ↦ ?_⟩
  · change y = true at hy; exact ⟨2, rfl, hy ▸ rfl⟩
  · rcases hy with ⟨a, ha, hfa⟩; cases ha; exact ⟨0, rfl, hfa.symm ▸ rfl⟩
  · cases (hle.1 rfl : (1 : Fin 3) ∈ @ExtSubset.singleton (Fin 3) iX.toSetoid 2)
/-- Counterexample to `canonPoint x` well-definedness (`def: canonicalpoint`) without symmetry:
on `Bool` with `asymBoolIneq`, `{true}` is not positively disjoint from `{true}^{≠_X}`. -/
theorem not_canonPoint_disj_without_symm :
    ∃ (iB : Ineq Bool) (hExt : @IsExtIneq Bool iB) (x : Bool),
      ¬ @ExtSubset.Disj Bool iB (@ExtSubset.singleton Bool iB.toSetoid x)
          (@ExtSubset.ineqCompl Bool iB hExt (@ExtSubset.singleton Bool iB.toSetoid x)) :=
  ⟨asymBoolIneq, isExtIneq_asymBool, true, fun h ↦
    absurd (h true rfl false (fun _ hy ↦ ⟨rfl, hy⟩)).1 (by decide)⟩
/-- Counterexample to `prp: ccpoint1`(iii) (`A ⊆ ⋃ cPoint(A)`, line 2883) on canonical `Bool`:
for `A = ({true}, ∅)`, `A ⊈ ⋃ cPoint(A)` since `false ∈ (⋃ cPoint(A))⁰` while `false ∉ ∅`. -/
theorem not_le_sUnion_canonPointIn :
    ∃ A : CompSubset Bool, ¬ (A ≤ CompSubset.sUnion (CompSubset.CanonPointIn A)) := by
  let A : CompSubset Bool := ⟨ExtSubset.singleton true, ExtSubset.extEmpty Bool,
    ExtSubset.disj_extEmpty _⟩
  refine ⟨A, fun hle ↦ ExtSubset.notMem_extEmpty false (hle.2 ?_)⟩
  rw [CompSubset.sUnion_canonPointIn_eq_toCompSubset A]
  intro _ hy; cases hy; exact show false ≠ true by decide

end ErrataCounterexamples

end Papers.arxiv_2312_17095
