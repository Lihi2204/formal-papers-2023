module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Szilasi, "A note on the converse
   Bricard property of projective planes", arXiv:2311.17209, https://arxiv.org/abs/2311.17209.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Configuration
public import PaperLib.Combinatorics.Configuration.Tactical

import PaperLib.Combinatorics.Configuration.AffinePlane
import PaperLib.Combinatorics.Configuration.Polarity

/-!
# Projective Plane Incidence Properties and Duality of the Bricard Property

This module formalizes the incidence-geometric foundations and duality theory from Sections 1 and 3
of Zoltán Szilasi's *"A note on the converse Bricard property of projective planes"*
(`arXiv:2311.17209`), proved under standard Lean axioms on `Configuration.ProjectivePlane`.

## Main declarations

- `Collinear`, `Concurrent`, `IsTriangle` (`sideBC`, `sideAC`, `sideAB`, `dualSides`),
  permutation lemmas, and `Iso.*` preservation.
- `IsProjectivePlaneAxioms`, `isProjectivePlaneAxioms_iff_nonempty_projectivePlane`: equivalence
  between axioms (P1)–(P3) and `Nonempty (Configuration.ProjectivePlane P L)`.
- `CentrallyPerspectiveFrom`, `AxiallyPerspectiveFrom`, `DesarguesProperty` `(D11)`,
  `LittleDesarguesProperty` `(D10)`, `IsMoufangPlane`, `D9Property` `(D9)`, `FanoProperty`, and
  `(D11) → (D10) → (D9)`.
- `BricardProperty`, `ConverseBricardProperty`, and
  `bricardProperty_dual_iff_converseBricardProperty`: duality between the Bricard property on
  `(Dual L, Dual P)` and the converse Bricard property on `(P, L)`.
- Concrete witnesses on `(ZMod 7, Configuration.FanoCyclicLine)` and
  `(ZMod 13, Configuration.CyclicLine 13 {0, 1, 3, 9})`.

## Source correspondence

- Section 1 (`bricard.tex`, lines 52–96):
  `IsProjectivePlaneAxioms`, `isProjectivePlaneAxioms_iff_nonempty_projectivePlane`, `Collinear`,
  `Concurrent`, `IsTriangle`, `CentrallyPerspectiveFrom`, `AxiallyPerspectiveFrom`,
  `DesarguesProperty`, `LittleDesarguesProperty`, `IsMoufangPlane`, `D9Property`, `FanoProperty`,
  `littleDesarguesProperty_of_desarguesProperty`, `d9Property_of_littleDesarguesProperty`,
  `BricardProperty`, `ConverseBricardProperty`.
- Section 3 (`bricard.tex`, lines 161–184):
  `bricardProperty_dual_iff_converseBricardProperty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_17209

open Configuration

section MkHelpers

private lemma exists_ne_point {P : Type*} (L : Type*) [Membership P L] [ProjectivePlane P L]
    (p : P) : ∃ q : P, p ≠ q := by
  classical
  obtain ⟨p₁, p₂, -, -, l₂, -, h₁₂, -, -, h₂₂, -⟩ :=
    ProjectivePlane.exists_config (P := P) (L := L)
  have hne : p₁ ≠ p₂ := fun h ↦ h₁₂ (h ▸ h₂₂)
  exact if hp : p = p₁ then ⟨p₂, hp ▸ hne⟩ else ⟨p₁, hp⟩

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

/-- A line equals `HasLines.mkLine hpq` iff it passes through both `p` and `q`. -/
lemma mkLine_eq_iff {p q : P} (hpq : p ≠ q) {l : L} :
    HasLines.mkLine (L := L) hpq = l ↔ p ∈ l ∧ q ∈ l :=
  ⟨by rintro rfl; exact HasLines.mkLine_ax (L := L) hpq, fun ⟨hp, hq⟩ ↦
    PartialLinear.eq_of_ne_point hpq (HasLines.mkLine_ax (L := L) hpq).1
      (HasLines.mkLine_ax (L := L) hpq).2 hp hq⟩

/-- A point equals `HasPoints.mkPoint hlm` iff it lies on both `l` and `m`. -/
lemma mkPoint_eq_iff {l m : L} (hlm : l ≠ m) {p : P} :
    HasPoints.mkPoint (P := P) hlm = p ↔ p ∈ l ∧ p ∈ m :=
  ⟨by rintro rfl; exact HasPoints.mkPoint_ax (P := P) hlm, fun ⟨hl, hm⟩ ↦
    PartialLinear.eq_of_ne_line hlm (HasPoints.mkPoint_ax (P := P) hlm).1 hl
      (HasPoints.mkPoint_ax (P := P) hlm).2 hm⟩

/-- Congruence for `HasLines.mkLine` across equal point pairs. -/
lemma mkLine_congr {p₁ q₁ p₂ q₂ : P} (hp : p₁ = p₂) (hq : q₁ = q₂) (h₁ : p₁ ≠ q₁)
    (h₂ : p₂ ≠ q₂) : HasLines.mkLine (L := L) h₁ = HasLines.mkLine (L := L) h₂ := by
  subst hp; subst hq; exact (mkLine_eq_iff (L := L) h₁).mpr (HasLines.mkLine_ax (L := L) h₂)

/-- Congruence for `HasPoints.mkPoint` across equal line pairs. -/
lemma mkPoint_congr {l₁ m₁ l₂ m₂ : L} (hl : l₁ = l₂) (hm : m₁ = m₂) (h₁ : l₁ ≠ m₁)
    (h₂ : l₂ ≠ m₂) : HasPoints.mkPoint (P := P) h₁ = HasPoints.mkPoint (P := P) h₂ := by
  subst hl; subst hm; exact (mkPoint_eq_iff (P := P) h₁).mpr (HasPoints.mkPoint_ax (P := P) h₂)

/-- Symmetry of `HasLines.mkLine` in its two point arguments. -/
lemma mkLine_symm {p q : P} (hpq : p ≠ q) :
    HasLines.mkLine (L := L) hpq.symm = HasLines.mkLine (L := L) hpq :=
  (mkLine_eq_iff (L := L) hpq.symm).mpr
    ⟨(HasLines.mkLine_ax (L := L) hpq).2, (HasLines.mkLine_ax (L := L) hpq).1⟩

/-- Symmetry of `HasPoints.mkPoint` in its two line arguments. -/
lemma mkPoint_symm {l m : L} (hlm : l ≠ m) :
    HasPoints.mkPoint (P := P) hlm.symm = HasPoints.mkPoint (P := P) hlm :=
  (mkPoint_eq_iff (P := P) hlm.symm).mpr
    ⟨(HasPoints.mkPoint_ax (P := P) hlm).2, (HasPoints.mkPoint_ax (P := P) hlm).1⟩

private lemma exists_line_through_two (p q : P) : ∃ l : L, p ∈ l ∧ q ∈ l := by
  by_cases hpq : p = q
  · subst hpq; obtain ⟨_, hp⟩ := exists_ne_point L p
    exact ⟨HasLines.mkLine hp, (HasLines.mkLine_ax hp).1, (HasLines.mkLine_ax hp).1⟩
  · exact ⟨HasLines.mkLine hpq, HasLines.mkLine_ax hpq⟩

private lemma exists_mem_both (l m : L) : ∃ p : P, p ∈ l ∧ p ∈ m := by
  by_cases hlm : l = m
  · subst hlm
    obtain ⟨p, -, -, -, -, -, hp, -⟩ := ProjectivePlane.exists_three_points_mem (P := P) l
    exact ⟨p, hp, hp⟩
  · exact ⟨HasPoints.mkPoint hlm, HasPoints.mkPoint_ax hlm⟩

/-- An incidence isomorphism commutes with `HasLines.mkLine`. -/
lemma Iso.mkLine_eq {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂] (e : Iso P₁ L₁ P₂ L₂)
    {p q : P₁} (hpq : p ≠ q) :
    e.lineEquiv (HasLines.mkLine hpq) = HasLines.mkLine (e.pointEquiv.injective.ne hpq) := by
  symm; rw [mkLine_eq_iff, e.mem_iff, e.mem_iff]; exact HasLines.mkLine_ax hpq

/-- An incidence isomorphism commutes with `HasPoints.mkPoint`. -/
lemma Iso.mkPoint_eq {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂] (e : Iso P₁ L₁ P₂ L₂)
    {l m : L₁} (hlm : l ≠ m) :
    e.pointEquiv (HasPoints.mkPoint hlm) = HasPoints.mkPoint (e.lineEquiv.injective.ne hlm) := by
  symm; rw [mkPoint_eq_iff, e.mem_iff, e.mem_iff]; exact HasPoints.mkPoint_ax hlm

end MkHelpers

section CollinearConcurrentTriangle

variable {P L : Type*} [Membership P L]

variable (L) in
/-- Three points `A`, `B`, `C` are *collinear* if there exists a line incident with all three. -/
def Collinear (A B C : P) : Prop := ∃ l : L, A ∈ l ∧ B ∈ l ∧ C ∈ l

variable (L) in
/-- Definitional unfolding of `Collinear`. -/
lemma collinear_def (A B C : P) : Collinear L A B C = ∃ l : L, A ∈ l ∧ B ∈ l ∧ C ∈ l := rfl

/-- Characterization of `Collinear`. -/
@[simp, grind =] lemma collinear_iff {A B C : P} :
    Collinear L A B C ↔ ∃ l : L, A ∈ l ∧ B ∈ l ∧ C ∈ l := Iff.rfl

/-- Swapping the first two points preserves collinearity. -/
lemma Collinear.perm12 {A B C : P} (h : Collinear L A B C) : Collinear L B A C :=
  let ⟨l, hA, hB, hC⟩ := h; ⟨l, hB, hA, hC⟩

/-- Swapping the last two points preserves collinearity. -/
lemma Collinear.perm23 {A B C : P} (h : Collinear L A B C) : Collinear L A C B :=
  let ⟨l, hA, hB, hC⟩ := h; ⟨l, hA, hC, hB⟩

/-- Swapping the first and third points preserves collinearity. -/
lemma Collinear.perm13 {A B C : P} (h : Collinear L A B C) : Collinear L C B A :=
  let ⟨l, hA, hB, hC⟩ := h; ⟨l, hC, hB, hA⟩

/-- Cyclic rotation `(A, B, C) ↦ (B, C, A)` preserves collinearity. -/
lemma Collinear.rotate {A B C : P} (h : Collinear L A B C) : Collinear L B C A := h.perm12.perm23

/-- Inverse cyclic rotation `(A, B, C) ↦ (C, A, B)` preserves collinearity. -/
lemma Collinear.rotate' {A B C : P} (h : Collinear L A B C) : Collinear L C A B := h.perm23.perm12

/-- For distinct `A, B` in a projective plane, `C ∈ mkLine A B` iff `A, B, C` are collinear. -/
lemma mem_mkLine_iff_collinear [ProjectivePlane P L] {A B C : P} (hAB : A ≠ B) :
    C ∈ HasLines.mkLine (L := L) hAB ↔ Collinear L A B C :=
  ⟨fun hC ↦ ⟨HasLines.mkLine hAB, (HasLines.mkLine_ax hAB).1, (HasLines.mkLine_ax hAB).2, hC⟩,
   fun ⟨_, hA, hB, hC⟩ ↦ (((mkLine_eq_iff (L := L) hAB).mpr ⟨hA, hB⟩).symm) ▸ hC⟩

/-- Any triple with equal first two points is collinear in a projective plane. -/
lemma collinear_self_left [ProjectivePlane P L] (A B : P) : Collinear L A A B :=
  let ⟨l, hA, hB⟩ := exists_line_through_two (L := L) A B; ⟨l, hA, hA, hB⟩

/-- Any triple with equal last two points is collinear in a projective plane. -/
lemma collinear_self_right [ProjectivePlane P L] (A B : P) : Collinear L A B B :=
  (collinear_self_left B A).perm13

/-- Any triple with equal first and third points is collinear in a projective plane. -/
lemma collinear_self_mid [ProjectivePlane P L] (A B : P) : Collinear L A B A :=
  (collinear_self_left A B).perm23

/-- Incidence isomorphisms preserve and reflect collinearity. -/
@[grind =] lemma Iso.collinear_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) {A B C : P₁} :
    Collinear L₂ (e.pointEquiv A) (e.pointEquiv B) (e.pointEquiv C) ↔ Collinear L₁ A B C :=
  ⟨fun ⟨l, hA, hB, hC⟩ ↦ ⟨e.lineEquiv.symm l, e.pointEquiv_mem_iff.mp hA,
     e.pointEquiv_mem_iff.mp hB, e.pointEquiv_mem_iff.mp hC⟩,
   fun ⟨l, hA, hB, hC⟩ ↦ ⟨e.lineEquiv l, e.mem_iff.mpr hA, e.mem_iff.mpr hB, e.mem_iff.mpr hC⟩⟩

variable (P) in
/-- Three lines `l₁`, `l₂`, `l₃` are *concurrent* if there exists a point incident with all
three. -/
def Concurrent (l₁ l₂ l₃ : L) : Prop := ∃ O : P, O ∈ l₁ ∧ O ∈ l₂ ∧ O ∈ l₃

variable (P) in
/-- Definitional unfolding of `Concurrent`. -/
lemma concurrent_def (l₁ l₂ l₃ : L) :
    Concurrent P l₁ l₂ l₃ = ∃ O : P, O ∈ l₁ ∧ O ∈ l₂ ∧ O ∈ l₃ := rfl

/-- Characterization of `Concurrent`. -/
@[simp, grind =] lemma concurrent_iff {l₁ l₂ l₃ : L} :
    Concurrent P l₁ l₂ l₃ ↔ ∃ O : P, O ∈ l₁ ∧ O ∈ l₂ ∧ O ∈ l₃ := Iff.rfl

/-- Swapping the first two lines preserves concurrency. -/
lemma Concurrent.perm12 {l₁ l₂ l₃ : L} (h : Concurrent P l₁ l₂ l₃) : Concurrent P l₂ l₁ l₃ :=
  let ⟨O, h₁, h₂, h₃⟩ := h; ⟨O, h₂, h₁, h₃⟩

/-- Swapping the last two lines preserves concurrency. -/
lemma Concurrent.perm23 {l₁ l₂ l₃ : L} (h : Concurrent P l₁ l₂ l₃) : Concurrent P l₁ l₃ l₂ :=
  let ⟨O, h₁, h₂, h₃⟩ := h; ⟨O, h₁, h₃, h₂⟩

/-- Swapping the first and third lines preserves concurrency. -/
lemma Concurrent.perm13 {l₁ l₂ l₃ : L} (h : Concurrent P l₁ l₂ l₃) : Concurrent P l₃ l₂ l₁ :=
  let ⟨O, h₁, h₂, h₃⟩ := h; ⟨O, h₃, h₂, h₁⟩

/-- Concurrency in `(P, L)` is equivalent to collinearity in `(Dual L, Dual P)`. -/
lemma concurrent_iff_collinear_dual {l₁ l₂ l₃ : L} : Concurrent P l₁ l₂ l₃ ↔
    Collinear (Dual P) (Dual.toDual l₁) (Dual.toDual l₂) (Dual.toDual l₃) :=
  ⟨fun ⟨O, h₁, h₂, h₃⟩ ↦ ⟨Dual.toDual O, Dual.mem_toDual.mpr h₁,
     Dual.mem_toDual.mpr h₂, Dual.mem_toDual.mpr h₃⟩,
   fun ⟨O, h₁, h₂, h₃⟩ ↦ ⟨Dual.ofDual O, h₁, h₂, h₃⟩⟩

/-- Collinearity in `(Dual L, Dual P)` is equivalent to concurrency in `(P, L)`. -/
lemma collinear_dual_iff_concurrent {l₁ l₂ l₃ : Dual L} : Collinear (Dual P) l₁ l₂ l₃ ↔
    Concurrent P (Dual.ofDual l₁) (Dual.ofDual l₂) (Dual.ofDual l₃) :=
  ⟨fun ⟨O, h₁, h₂, h₃⟩ ↦ ⟨Dual.ofDual O, Dual.ofDual_mem.mpr h₁,
     Dual.ofDual_mem.mpr h₂, Dual.ofDual_mem.mpr h₃⟩,
   fun ⟨O, h₁, h₂, h₃⟩ ↦ ⟨Dual.toDual O, h₁, h₂, h₃⟩⟩

/-- For distinct `l₁, l₂` in a projective plane, `mkPoint l₁ l₂ ∈ l₃` iff `l₁, l₂, l₃` are
concurrent. -/
lemma mkPoint_mem_iff_concurrent [ProjectivePlane P L] {l₁ l₂ l₃ : L} (hl₁₂ : l₁ ≠ l₂) :
    HasPoints.mkPoint (P := P) hl₁₂ ∈ l₃ ↔ Concurrent P l₁ l₂ l₃ :=
  ⟨fun h₃ ↦ ⟨HasPoints.mkPoint (P := P) hl₁₂, (HasPoints.mkPoint_ax (P := P) hl₁₂).1,
     (HasPoints.mkPoint_ax (P := P) hl₁₂).2, h₃⟩,
   fun ⟨_, h₁, h₂, h₃⟩ ↦ (((mkPoint_eq_iff (P := P) hl₁₂).mpr ⟨h₁, h₂⟩).symm) ▸ h₃⟩

/-- Incidence isomorphisms preserve and reflect concurrency. -/
@[grind =] lemma Iso.concurrent_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) {l₁ l₂ l₃ : L₁} :
    Concurrent P₂ (e.lineEquiv l₁) (e.lineEquiv l₂) (e.lineEquiv l₃) ↔ Concurrent P₁ l₁ l₂ l₃ :=
  ⟨fun ⟨O, h₁, h₂, h₃⟩ ↦ ⟨e.pointEquiv.symm O, e.mem_lineEquiv_iff.mp h₁,
     e.mem_lineEquiv_iff.mp h₂, e.mem_lineEquiv_iff.mp h₃⟩,
   fun ⟨O, h₁, h₂, h₃⟩ ↦ ⟨e.pointEquiv O, e.mem_iff.mpr h₁, e.mem_iff.mpr h₂, e.mem_iff.mpr h₃⟩⟩

variable (L) in
/-- An ordered triple `(A, B, C)` of points forms a *triangle* if its vertices are not
collinear. -/
def IsTriangle (A B C : P) : Prop := ¬ Collinear L A B C

variable (L) in
/-- Definitional unfolding of `IsTriangle`. -/
lemma isTriangle_def (A B C : P) : IsTriangle L A B C = ¬ Collinear L A B C := rfl

/-- Characterization of `IsTriangle`. -/
@[simp, grind =] lemma isTriangle_iff {A B C : P} :
    IsTriangle L A B C ↔ ¬ Collinear L A B C := Iff.rfl

/-- Swapping the first two vertices preserves the triangle property. -/
lemma IsTriangle.perm12 {A B C : P} (h : IsTriangle L A B C) : IsTriangle L B A C :=
  fun hc ↦ h hc.perm12

/-- Swapping the last two vertices preserves the triangle property. -/
lemma IsTriangle.perm23 {A B C : P} (h : IsTriangle L A B C) : IsTriangle L A C B :=
  fun hc ↦ h hc.perm23

/-- Cyclic rotation `(A, B, C) ↦ (B, C, A)` preserves the triangle property. -/
lemma IsTriangle.rotate {A B C : P} (h : IsTriangle L A B C) : IsTriangle L B C A :=
  h.perm12.perm23

/-- Inverse cyclic rotation `(A, B, C) ↦ (C, A, B)` preserves the triangle property. -/
lemma IsTriangle.rotate' {A B C : P} (h : IsTriangle L A B C) : IsTriangle L C A B :=
  h.perm23.perm12

/-- Incidence isomorphisms preserve and reflect triangles. -/
@[grind =] lemma Iso.isTriangle_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) {A B C : P₁} :
    IsTriangle L₂ (e.pointEquiv A) (e.pointEquiv B) (e.pointEquiv C) ↔ IsTriangle L₁ A B C := by
  simp only [Papers.arxiv_2311_17209.isTriangle_iff, Iso.collinear_iff e]

section TriangleSides

variable [ProjectivePlane P L]

/-- The first two vertices of a triangle are distinct. -/
lemma IsTriangle.ne₁₂ {A B C : P} (h : IsTriangle L A B C) : A ≠ B :=
  fun heq ↦ h (heq ▸ collinear_self_left A C)

/-- The first and third vertices of a triangle are distinct. -/
lemma IsTriangle.ne₁₃ {A B C : P} (h : IsTriangle L A B C) : A ≠ C :=
  fun heq ↦ h (heq ▸ collinear_self_mid A B)

/-- The last two vertices of a triangle are distinct. -/
lemma IsTriangle.ne₂₃ {A B C : P} (h : IsTriangle L A B C) : B ≠ C :=
  fun heq ↦ h (heq ▸ collinear_self_right A B)

/-- Side line opposite vertex `A` in triangle `A B C` (joining `B` and `C`). -/
def IsTriangle.sideBC {A B C : P} (h : IsTriangle L A B C) : L := HasLines.mkLine h.ne₂₃

/-- Side line opposite vertex `B` in triangle `A B C` (joining `A` and `C`). -/
def IsTriangle.sideAC {A B C : P} (h : IsTriangle L A B C) : L := HasLines.mkLine h.ne₁₃

/-- Side line opposite vertex `C` in triangle `A B C` (joining `A` and `B`). -/
def IsTriangle.sideAB {A B C : P} (h : IsTriangle L A B C) : L := HasLines.mkLine h.ne₁₂

/-- Definitional unfolding of `IsTriangle.sideBC`. -/
lemma IsTriangle.sideBC_def {A B C : P} (h : IsTriangle L A B C) :
    h.sideBC = HasLines.mkLine h.ne₂₃ := rfl

/-- Definitional unfolding of `IsTriangle.sideAC`. -/
lemma IsTriangle.sideAC_def {A B C : P} (h : IsTriangle L A B C) :
    h.sideAC = HasLines.mkLine h.ne₁₃ := rfl

/-- Definitional unfolding of `IsTriangle.sideAB`. -/
lemma IsTriangle.sideAB_def {A B C : P} (h : IsTriangle L A B C) :
    h.sideAB = HasLines.mkLine h.ne₁₂ := rfl

/-- Vertex `B` lies on `h.sideBC`. -/
@[simp] lemma IsTriangle.mem_sideBC_left {A B C : P} (h : IsTriangle L A B C) : B ∈ h.sideBC :=
  (HasLines.mkLine_ax h.ne₂₃).1

/-- Vertex `C` lies on `h.sideBC`. -/
@[simp] lemma IsTriangle.mem_sideBC_right {A B C : P} (h : IsTriangle L A B C) : C ∈ h.sideBC :=
  (HasLines.mkLine_ax h.ne₂₃).2

/-- Vertex `A` lies on `h.sideAC`. -/
@[simp] lemma IsTriangle.mem_sideAC_left {A B C : P} (h : IsTriangle L A B C) : A ∈ h.sideAC :=
  (HasLines.mkLine_ax h.ne₁₃).1

/-- Vertex `C` lies on `h.sideAC`. -/
@[simp] lemma IsTriangle.mem_sideAC_right {A B C : P} (h : IsTriangle L A B C) : C ∈ h.sideAC :=
  (HasLines.mkLine_ax h.ne₁₃).2

/-- Vertex `A` lies on `h.sideAB`. -/
@[simp] lemma IsTriangle.mem_sideAB_left {A B C : P} (h : IsTriangle L A B C) : A ∈ h.sideAB :=
  (HasLines.mkLine_ax h.ne₁₂).1

/-- Vertex `B` lies on `h.sideAB`. -/
@[simp] lemma IsTriangle.mem_sideAB_right {A B C : P} (h : IsTriangle L A B C) : B ∈ h.sideAB :=
  (HasLines.mkLine_ax h.ne₁₂).2

/-- Characterization of `h.sideBC = l`. -/
lemma IsTriangle.sideBC_eq_iff {A B C : P} (h : IsTriangle L A B C) {l : L} :
    h.sideBC = l ↔ B ∈ l ∧ C ∈ l := mkLine_eq_iff h.ne₂₃

/-- Characterization of `h.sideAC = l`. -/
lemma IsTriangle.sideAC_eq_iff {A B C : P} (h : IsTriangle L A B C) {l : L} :
    h.sideAC = l ↔ A ∈ l ∧ C ∈ l := mkLine_eq_iff h.ne₁₃

/-- Characterization of `h.sideAB = l`. -/
lemma IsTriangle.sideAB_eq_iff {A B C : P} (h : IsTriangle L A B C) {l : L} :
    h.sideAB = l ↔ A ∈ l ∧ B ∈ l := mkLine_eq_iff h.ne₁₂

/-- Vertex `A` does not lie on `h.sideBC`. -/
@[simp] lemma IsTriangle.not_mem_sideBC {A B C : P} (h : IsTriangle L A B C) : A ∉ h.sideBC :=
  fun hA ↦ h ⟨h.sideBC, hA, h.mem_sideBC_left, h.mem_sideBC_right⟩

/-- Vertex `B` does not lie on `h.sideAC`. -/
@[simp] lemma IsTriangle.not_mem_sideAC {A B C : P} (h : IsTriangle L A B C) : B ∉ h.sideAC :=
  fun hB ↦ h ⟨h.sideAC, h.mem_sideAC_left, hB, h.mem_sideAC_right⟩

/-- Vertex `C` does not lie on `h.sideAB`. -/
@[simp] lemma IsTriangle.not_mem_sideAB {A B C : P} (h : IsTriangle L A B C) : C ∉ h.sideAB :=
  fun hC ↦ h ⟨h.sideAB, h.mem_sideAB_left, h.mem_sideAB_right, hC⟩

/-- Sides `sideAB` and `sideAC` of a triangle are distinct. -/
lemma IsTriangle.sideAB_ne_sideAC {A B C : P} (h : IsTriangle L A B C) : h.sideAB ≠ h.sideAC :=
  fun heq ↦ h.not_mem_sideAC (heq ▸ h.mem_sideAB_right)

/-- Sides `sideAB` and `sideBC` of a triangle are distinct. -/
lemma IsTriangle.sideAB_ne_sideBC {A B C : P} (h : IsTriangle L A B C) : h.sideAB ≠ h.sideBC :=
  fun heq ↦ h.not_mem_sideBC (heq ▸ h.mem_sideAB_left)

/-- Sides `sideAC` and `sideBC` of a triangle are distinct. -/
lemma IsTriangle.sideAC_ne_sideBC {A B C : P} (h : IsTriangle L A B C) : h.sideAC ≠ h.sideBC :=
  fun heq ↦ h.not_mem_sideBC (heq ▸ h.mem_sideAC_left)

/-- An incidence isomorphism transports `sideBC`. -/
lemma Iso.sideBC_eq {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂] (e : Iso P₁ L₁ P₂ L₂)
    {A B C : P₁} (h : IsTriangle L₁ A B C) :
    e.lineEquiv h.sideBC = ((Iso.isTriangle_iff e).mpr h).sideBC := Iso.mkLine_eq e h.ne₂₃

/-- An incidence isomorphism transports `sideAC`. -/
lemma Iso.sideAC_eq {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂] (e : Iso P₁ L₁ P₂ L₂)
    {A B C : P₁} (h : IsTriangle L₁ A B C) :
    e.lineEquiv h.sideAC = ((Iso.isTriangle_iff e).mpr h).sideAC := Iso.mkLine_eq e h.ne₁₃

/-- An incidence isomorphism transports `sideAB`. -/
lemma Iso.sideAB_eq {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂] (e : Iso P₁ L₁ P₂ L₂)
    {A B C : P₁} (h : IsTriangle L₁ A B C) :
    e.lineEquiv h.sideAB = ((Iso.isTriangle_iff e).mpr h).sideAB := Iso.mkLine_eq e h.ne₁₂

/-- The three sides `(BC, AC, AB)` of a triangle form a triangle in `(Dual L, Dual P)`. -/
theorem IsTriangle.dualSides {A B C : P} (h : IsTriangle L A B C) :
    IsTriangle (Dual P) (Dual.toDual h.sideBC) (Dual.toDual h.sideAC) (Dual.toDual h.sideAB) := by
  rw [isTriangle_iff, ← concurrent_iff_collinear_dual]; rintro ⟨X, hBC, hAC, hAB⟩
  exact h.not_mem_sideBC ((PartialLinear.eq_of_ne_line h.sideAB_ne_sideAC hAB
    h.mem_sideAB_left hAC h.mem_sideAC_left) ▸ hBC)

/-- In `h.dualSides`, the side opposite `h.sideBC` corresponds to vertex `A`. -/
lemma IsTriangle.dualSides_sideBC {A B C : P} (h : IsTriangle L A B C) :
    Dual.ofDual h.dualSides.sideBC = A := Dual.toDual.injective (by
  rw [Dual.toDual_ofDual, h.dualSides.sideBC_eq_iff]
  exact ⟨Dual.mem_toDual.mpr h.mem_sideAC_left, Dual.mem_toDual.mpr h.mem_sideAB_left⟩)

/-- In `h.dualSides`, the side opposite `h.sideAC` corresponds to vertex `B`. -/
lemma IsTriangle.dualSides_sideAC {A B C : P} (h : IsTriangle L A B C) :
    Dual.ofDual h.dualSides.sideAC = B := Dual.toDual.injective (by
  rw [Dual.toDual_ofDual, h.dualSides.sideAC_eq_iff]
  exact ⟨Dual.mem_toDual.mpr h.mem_sideBC_left, Dual.mem_toDual.mpr h.mem_sideAB_right⟩)

/-- In `h.dualSides`, the side opposite `h.sideAB` corresponds to vertex `C`. -/
lemma IsTriangle.dualSides_sideAB {A B C : P} (h : IsTriangle L A B C) :
    Dual.ofDual h.dualSides.sideAB = C := Dual.toDual.injective (by
  rw [Dual.toDual_ofDual, h.dualSides.sideAB_eq_iff]
  exact ⟨Dual.mem_toDual.mpr h.mem_sideBC_right, Dual.mem_toDual.mpr h.mem_sideAC_right⟩)

end TriangleSides

end CollinearConcurrentTriangle

section ProjectivePlaneAxioms

/-- Classical projective-plane incidence axioms (P1)–(P3): unique joining lines for distinct
points, unique intersection points for distinct lines, and four points with no three collinear. -/
structure IsProjectivePlaneAxioms (P L : Type*) [Membership P L] : Prop where
  /-- Axiom (P1): every two distinct points lie on a unique common line. -/
  p1 : ∀ A B : P, A ≠ B → ∃! l : L, A ∈ l ∧ B ∈ l
  /-- Axiom (P2): every two distinct lines intersect at a unique common point. -/
  p2 : ∀ m n : L, m ≠ n → ∃! p : P, p ∈ m ∧ p ∈ n
  /-- Axiom (P3): there exist four pairwise distinct points, no three of which are collinear. -/
  p3 : ∃ A B C D : P, A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D ∧
    ¬ Collinear L A B C ∧ ¬ Collinear L A B D ∧ ¬ Collinear L A C D ∧ ¬ Collinear L B C D

variable {P L : Type*} [Membership P L]

/-- Explicit characterization of `IsProjectivePlaneAxioms`. -/
lemma isProjectivePlaneAxioms_iff : IsProjectivePlaneAxioms P L ↔
    (∀ A B : P, A ≠ B → ∃! l : L, A ∈ l ∧ B ∈ l) ∧
    (∀ m n : L, m ≠ n → ∃! p : P, p ∈ m ∧ p ∈ n) ∧
    (∃ A B C D : P, A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D ∧
      ¬ Collinear L A B C ∧ ¬ Collinear L A B D ∧
      ¬ Collinear L A C D ∧ ¬ Collinear L B C D) :=
  ⟨fun h ↦ ⟨h.p1, h.p2, h.p3⟩, fun ⟨hp1, hp2, hp3⟩ ↦ ⟨hp1, hp2, hp3⟩⟩

private lemma iso_projectivePlaneAxioms_fwd {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂] (e : Iso P₁ L₁ P₂ L₂)
    (h : IsProjectivePlaneAxioms P₁ L₁) : IsProjectivePlaneAxioms P₂ L₂ := by
  refine ⟨fun A B hAB ↦ ?_, fun m n hmn ↦ ?_, ?_⟩
  · obtain ⟨l, ⟨hAl, hBl⟩, huniq⟩ := h.p1 (e.pointEquiv.symm A) (e.pointEquiv.symm B)
      (e.pointEquiv.symm.injective.ne hAB)
    refine ⟨e.lineEquiv l, ⟨e.mem_lineEquiv_iff.mpr hAl, e.mem_lineEquiv_iff.mpr hBl⟩,
      fun l' ⟨hAl', hBl'⟩ ↦ e.lineEquiv.symm.injective ?_⟩
    simpa using huniq (e.lineEquiv.symm l') ⟨e.symm.mem_iff.mpr hAl', e.symm.mem_iff.mpr hBl'⟩
  · obtain ⟨p, ⟨hpm, hpn⟩, huniq⟩ := h.p2 (e.lineEquiv.symm m) (e.lineEquiv.symm n)
      (e.lineEquiv.symm.injective.ne hmn)
    refine ⟨e.pointEquiv p, ⟨e.pointEquiv_mem_iff.mpr hpm, e.pointEquiv_mem_iff.mpr hpn⟩,
      fun p' ⟨hpm', hpn'⟩ ↦ e.pointEquiv.symm.injective ?_⟩
    simpa using huniq (e.pointEquiv.symm p') ⟨e.symm.mem_iff.mpr hpm', e.symm.mem_iff.mpr hpn'⟩
  · obtain ⟨A, B, C, D, h12, h13, h14, h23, h24, h34, h1, h2, h3, h4⟩ := h.p3
    exact ⟨e.pointEquiv A, e.pointEquiv B, e.pointEquiv C, e.pointEquiv D,
      e.pointEquiv.injective.ne h12, e.pointEquiv.injective.ne h13, e.pointEquiv.injective.ne h14,
      e.pointEquiv.injective.ne h23, e.pointEquiv.injective.ne h24, e.pointEquiv.injective.ne h34,
      mt (Iso.collinear_iff e).mp h1, mt (Iso.collinear_iff e).mp h2,
      mt (Iso.collinear_iff e).mp h3, mt (Iso.collinear_iff e).mp h4⟩

/-- Incidence isomorphisms preserve and reflect `IsProjectivePlaneAxioms`. -/
lemma Iso.isProjectivePlaneAxioms_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) : IsProjectivePlaneAxioms P₁ L₁ ↔ IsProjectivePlaneAxioms P₂ L₂ :=
  ⟨iso_projectivePlaneAxioms_fwd e, iso_projectivePlaneAxioms_fwd e.symm⟩

/-- Equivalence between the paper's projective-plane axioms (P1)–(P3) and
`Nonempty (Configuration.ProjectivePlane P L)`. -/
theorem isProjectivePlaneAxioms_iff_nonempty_projectivePlane :
    IsProjectivePlaneAxioms P L ↔ Nonempty (Configuration.ProjectivePlane P L) := by
  classical
  constructor
  · intro h
    obtain ⟨A, B, C, D, hAB, hAC, hAD, hBC, hBD, _, hABC, hABD, hACD, hBCD⟩ := h.p3
    obtain ⟨lAD, ⟨hAlAD, hDlAD⟩, _⟩ := h.p1 A D hAD
    obtain ⟨lBC, ⟨hBlBC, hClBC⟩, _⟩ := h.p1 B C hBC
    obtain ⟨lBD, ⟨hBlBD, hDlBD⟩, _⟩ := h.p1 B D hBD
    obtain ⟨lAB, ⟨hAlAB, hBlAB⟩, _⟩ := h.p1 A B hAB
    obtain ⟨lAC, ⟨hAlAC, hClAC⟩, _⟩ := h.p1 A C hAC
    refine ⟨{
      exists_point := fun l ↦ by
        by_contra hnot; push Not at hnot; exact hABC ⟨l, hnot A, hnot B, hnot C⟩
      exists_line := fun p ↦ by
        by_contra hnot; push Not at hnot
        obtain ⟨_, _, huniq₁⟩ := h.p2 lAB lBC fun heq ↦ hABC ⟨lAB, hAlAB, hBlAB, heq ▸ hClBC⟩
        obtain ⟨_, _, huniq₂⟩ := h.p2 lAB lAC fun heq ↦ hABC ⟨lAB, hAlAB, hBlAB, heq ▸ hClAC⟩
        exact hAB ((huniq₂ A ⟨hAlAB, hAlAC⟩).trans ((huniq₂ p ⟨hnot lAB, hnot lAC⟩).symm.trans
          ((huniq₁ p ⟨hnot lAB, hnot lBC⟩).trans (huniq₁ B ⟨hBlAB, hBlBC⟩).symm)))
      eq_or_eq := fun {p₁ p₂ _ _} h₁₁ h₂₁ h₁₂ h₂₂ ↦ (eq_or_ne p₁ p₂).imp_right
        fun hp ↦ (h.p1 p₁ p₂ hp).unique ⟨h₁₁, h₂₁⟩ ⟨h₁₂, h₂₂⟩
      mkPoint := fun {m n} hmn ↦ (h.p2 m n hmn).choose
      mkPoint_ax := fun {m n} hmn ↦ (h.p2 m n hmn).choose_spec.1
      mkLine := fun {p q} hpq ↦ (h.p1 p q hpq).choose
      mkLine_ax := fun {p q} hpq ↦ (h.p1 p q hpq).choose_spec.1
      exists_config := ⟨A, B, C, lAD, lBC, lBD, fun hmem ↦ hABC ⟨lBC, hmem, hBlBC, hClBC⟩,
        fun hmem ↦ hABD ⟨lBD, hmem, hBlBD, hDlBD⟩, fun hmem ↦ hABD ⟨lAD, hAlAD, hmem, hDlAD⟩,
        hBlBC, hBlBD, fun hmem ↦ hACD ⟨lAD, hAlAD, hmem, hDlAD⟩, hClBC,
        fun hmem ↦ hBCD ⟨lBD, hBlBD, hmem, hDlBD⟩⟩ }⟩
  · rintro ⟨hp⟩
    refine ⟨fun A B hAB ↦ HasLines.existsUnique_line P L A B hAB,
      fun m n hmn ↦ HasPoints.existsUnique_point P L m n hmn, ?_⟩
    obtain ⟨_, p₂, _, _, l₂, l₃, _, _, _, h₂₂, h₂₃, _, h₃₂, h₃₃⟩ :=
      ProjectivePlane.exists_config (P := P) (L := L)
    have hl₂₃ : l₂ ≠ l₃ := fun heq ↦ h₃₃ (heq ▸ h₃₂)
    obtain ⟨x₁, x₂, x₃, hx₁₂, hx₁₃, hx₂₃, hx₁, hx₂, hx₃⟩ :=
      ProjectivePlane.exists_three_points_mem (P := P) l₂
    obtain ⟨y₁, y₂, y₃, hy₁₂, hy₁₃, hy₂₃, hy₁, hy₂, hy₃⟩ :=
      ProjectivePlane.exists_three_points_mem (P := P) l₃
    have pick₂ : ∀ (l : L) (q a b c : P), a ≠ b → a ≠ c → b ≠ c →
        a ∈ l → b ∈ l → c ∈ l → ∃ u v : P, u ≠ v ∧ u ≠ q ∧ v ≠ q ∧ u ∈ l ∧ v ∈ l :=
      fun l q a b c hab hac hbc ha hb hc ↦
        if haq : a = q then ⟨b, c, hbc, haq ▸ hab.symm, haq ▸ hac.symm, hb, hc⟩
        else if hbq : b = q then ⟨a, c, hac, haq, hbq ▸ hbc.symm, ha, hc⟩
        else ⟨a, b, hab, haq, hbq, ha, hb⟩
    obtain ⟨B, C, hBC, hBp₂, hCp₂, hBl₂, hCl₂⟩ :=
      pick₂ l₂ p₂ x₁ x₂ x₃ hx₁₂ hx₁₃ hx₂₃ hx₁ hx₂ hx₃
    obtain ⟨A, D, hAD, hAp₂, hDp₂, hAl₃, hDl₃⟩ :=
      pick₂ l₃ p₂ y₁ y₂ y₃ hy₁₂ hy₁₃ hy₂₃ hy₁ hy₂ hy₃
    have hBl₃ : B ∉ l₃ := fun hm ↦ hBp₂ (PartialLinear.eq_of_ne_line hl₂₃ hBl₂ h₂₂ hm h₂₃)
    have hCl₃ : C ∉ l₃ := fun hm ↦ hCp₂ (PartialLinear.eq_of_ne_line hl₂₃ hCl₂ h₂₂ hm h₂₃)
    have hAl₂ : A ∉ l₂ := fun hm ↦ hAp₂ (PartialLinear.eq_of_ne_line hl₂₃ hm h₂₂ hAl₃ h₂₃)
    have hDl₂ : D ∉ l₂ := fun hm ↦ hDp₂ (PartialLinear.eq_of_ne_line hl₂₃ hm h₂₂ hDl₃ h₂₃)
    refine ⟨A, B, C, D, ne_of_mem_of_not_mem hAl₃ hBl₃, ne_of_mem_of_not_mem hAl₃ hCl₃,
      hAD, hBC, ne_of_mem_of_not_mem hBl₂ hDl₂, ne_of_mem_of_not_mem hCl₂ hDl₂,
      fun ⟨_, hA, hB, hC⟩ ↦ hAl₂ ((PartialLinear.eq_of_ne_point hBC hB hC hBl₂ hCl₂) ▸ hA),
      fun ⟨_, hA, hB, hD⟩ ↦ hBl₃ ((PartialLinear.eq_of_ne_point hAD hA hD hAl₃ hDl₃) ▸ hB),
      fun ⟨_, hA, hC, hD⟩ ↦ hCl₃ ((PartialLinear.eq_of_ne_point hAD hA hD hAl₃ hDl₃) ▸ hC),
      fun ⟨_, hB, hC, hD⟩ ↦ hDl₂ ((PartialLinear.eq_of_ne_point hBC hB hC hBl₂ hCl₂) ▸ hD)⟩

end ProjectivePlaneAxioms

section PerspectivityAndIncidenceProperties

variable {P L : Type*} [Membership P L]

variable (P L) in
/-- Two triangles `A₁ B₁ C₁` and `A₂ B₂ C₂` are *centrally perspective* from `O` if each pair of
corresponding vertices `(A₁, A₂)`, `(B₁, B₂)`, `(C₁, C₂)` is collinear with `O`. -/
def CentrallyPerspectiveFrom {A₁ B₁ C₁ A₂ B₂ C₂ : P}
    (_h₁ : IsTriangle L A₁ B₁ C₁) (_h₂ : IsTriangle L A₂ B₂ C₂) (O : P) : Prop :=
  Collinear L A₁ A₂ O ∧ Collinear L B₁ B₂ O ∧ Collinear L C₁ C₂ O

/-- Definitional unfolding of `CentrallyPerspectiveFrom`. -/
lemma centrallyPerspectiveFrom_def {A₁ B₁ C₁ A₂ B₂ C₂ : P}
    (h₁ : IsTriangle L A₁ B₁ C₁) (h₂ : IsTriangle L A₂ B₂ C₂) (O : P) :
    CentrallyPerspectiveFrom P L h₁ h₂ O =
      (Collinear L A₁ A₂ O ∧ Collinear L B₁ B₂ O ∧ Collinear L C₁ C₂ O) := rfl

/-- Characterization of `CentrallyPerspectiveFrom`. -/
@[simp, grind =] lemma centrallyPerspectiveFrom_iff {A₁ B₁ C₁ A₂ B₂ C₂ : P}
    {h₁ : IsTriangle L A₁ B₁ C₁} {h₂ : IsTriangle L A₂ B₂ C₂} {O : P} :
    CentrallyPerspectiveFrom P L h₁ h₂ O ↔
      Collinear L A₁ A₂ O ∧ Collinear L B₁ B₂ O ∧ Collinear L C₁ C₂ O := Iff.rfl

/-- Symmetry of central perspectivity between two triangles. -/
lemma CentrallyPerspectiveFrom.symm {A₁ B₁ C₁ A₂ B₂ C₂ : P}
    {h₁ : IsTriangle L A₁ B₁ C₁} {h₂ : IsTriangle L A₂ B₂ C₂} {O : P}
    (h : CentrallyPerspectiveFrom P L h₁ h₂ O) : CentrallyPerspectiveFrom P L h₂ h₁ O :=
  ⟨h.1.perm12, h.2.1.perm12, h.2.2.perm12⟩

/-- When corresponding vertices are distinct, central perspectivity from `O` is equivalent to `O`
lying on the three joining lines `A₁A₂`, `B₁B₂`, `C₁C₂`. -/
lemma centrallyPerspectiveFrom_iff_mem_mkLine [ProjectivePlane P L] {A₁ B₁ C₁ A₂ B₂ C₂ : P}
    {h₁ : IsTriangle L A₁ B₁ C₁} {h₂ : IsTriangle L A₂ B₂ C₂} {O : P}
    (hA : A₁ ≠ A₂) (hB : B₁ ≠ B₂) (hC : C₁ ≠ C₂) : CentrallyPerspectiveFrom P L h₁ h₂ O ↔
    O ∈ HasLines.mkLine (L := L) hA ∧ O ∈ HasLines.mkLine (L := L) hB ∧
      O ∈ HasLines.mkLine (L := L) hC := by
  simp only [centrallyPerspectiveFrom_iff, mem_mkLine_iff_collinear]

/-- Incidence isomorphisms preserve and reflect central perspectivity. -/
@[grind =] lemma Iso.centrallyPerspectiveFrom_iff {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂] (e : Iso P₁ L₁ P₂ L₂)
    {A₁ B₁ C₁ A₂ B₂ C₂ : P₁} {h₁ : IsTriangle L₁ A₁ B₁ C₁} {h₂ : IsTriangle L₁ A₂ B₂ C₂}
    {O : P₁} : CentrallyPerspectiveFrom P₂ L₂ ((Iso.isTriangle_iff e).mpr h₁)
      ((Iso.isTriangle_iff e).mpr h₂) (e.pointEquiv O) ↔
      CentrallyPerspectiveFrom P₁ L₁ h₁ h₂ O := by
  simp only [Papers.arxiv_2311_17209.centrallyPerspectiveFrom_iff, Iso.collinear_iff e]

section ProjectiveProperties

variable [ProjectivePlane P L]

variable (P L) in
/-- Two triangles `A₁ B₁ C₁` and `A₂ B₂ C₂` are *axially perspective* from `l` if each pair of
corresponding side lines intersects at a point on `l`. -/
def AxiallyPerspectiveFrom {A₁ B₁ C₁ A₂ B₂ C₂ : P}
    (h₁ : IsTriangle L A₁ B₁ C₁) (h₂ : IsTriangle L A₂ B₂ C₂) (l : L) : Prop :=
  (∃ R : P, R ∈ h₁.sideAB ∧ R ∈ h₂.sideAB ∧ R ∈ l) ∧
  (∃ Q : P, Q ∈ h₁.sideAC ∧ Q ∈ h₂.sideAC ∧ Q ∈ l) ∧
  (∃ P₀ : P, P₀ ∈ h₁.sideBC ∧ P₀ ∈ h₂.sideBC ∧ P₀ ∈ l)

/-- Definitional unfolding of `AxiallyPerspectiveFrom`. -/
lemma axiallyPerspectiveFrom_def {A₁ B₁ C₁ A₂ B₂ C₂ : P}
    (h₁ : IsTriangle L A₁ B₁ C₁) (h₂ : IsTriangle L A₂ B₂ C₂) (l : L) :
    AxiallyPerspectiveFrom P L h₁ h₂ l =
      ((∃ R : P, R ∈ h₁.sideAB ∧ R ∈ h₂.sideAB ∧ R ∈ l) ∧
       (∃ Q : P, Q ∈ h₁.sideAC ∧ Q ∈ h₂.sideAC ∧ Q ∈ l) ∧
       (∃ P₀ : P, P₀ ∈ h₁.sideBC ∧ P₀ ∈ h₂.sideBC ∧ P₀ ∈ l)) := rfl

/-- Characterization of `AxiallyPerspectiveFrom`. -/
@[simp, grind =] lemma axiallyPerspectiveFrom_iff {A₁ B₁ C₁ A₂ B₂ C₂ : P}
    {h₁ : IsTriangle L A₁ B₁ C₁} {h₂ : IsTriangle L A₂ B₂ C₂} {l : L} :
    AxiallyPerspectiveFrom P L h₁ h₂ l ↔
      (∃ R : P, R ∈ h₁.sideAB ∧ R ∈ h₂.sideAB ∧ R ∈ l) ∧
      (∃ Q : P, Q ∈ h₁.sideAC ∧ Q ∈ h₂.sideAC ∧ Q ∈ l) ∧
      (∃ P₀ : P, P₀ ∈ h₁.sideBC ∧ P₀ ∈ h₂.sideBC ∧ P₀ ∈ l) := Iff.rfl

/-- Symmetry of axial perspectivity between two triangles. -/
lemma AxiallyPerspectiveFrom.symm {A₁ B₁ C₁ A₂ B₂ C₂ : P}
    {h₁ : IsTriangle L A₁ B₁ C₁} {h₂ : IsTriangle L A₂ B₂ C₂} {l : L}
    (h : AxiallyPerspectiveFrom P L h₁ h₂ l) : AxiallyPerspectiveFrom P L h₂ h₁ l :=
  ⟨let ⟨R, h1, h2, hl⟩ := h.1; ⟨R, h2, h1, hl⟩, let ⟨Q, h1, h2, hl⟩ := h.2.1; ⟨Q, h2, h1, hl⟩,
   let ⟨P₀, h1, h2, hl⟩ := h.2.2; ⟨P₀, h2, h1, hl⟩⟩

/-- When corresponding sides are distinct, axial perspectivity from `l` is equivalent to the three
side-intersection points lying on `l`. -/
lemma axiallyPerspectiveFrom_iff_mkPoint_mem {A₁ B₁ C₁ A₂ B₂ C₂ : P}
    {h₁ : IsTriangle L A₁ B₁ C₁} {h₂ : IsTriangle L A₂ B₂ C₂} {l : L}
    (hAB : h₁.sideAB ≠ h₂.sideAB) (hAC : h₁.sideAC ≠ h₂.sideAC)
    (hBC : h₁.sideBC ≠ h₂.sideBC) : AxiallyPerspectiveFrom P L h₁ h₂ l ↔
    HasPoints.mkPoint (P := P) hAB ∈ l ∧ HasPoints.mkPoint (P := P) hAC ∈ l ∧
      HasPoints.mkPoint (P := P) hBC ∈ l := by
  simp only [axiallyPerspectiveFrom_iff, mkPoint_mem_iff_concurrent, concurrent_iff]

/-- Central perspectivity of dual side triangles from `Dual.toDual l` is equivalent to axial
perspectivity of the original triangles from `l`. -/
lemma centrallyPerspectiveFrom_dualSides_iff_axiallyPerspectiveFrom {A₁ B₁ C₁ A₂ B₂ C₂ : P}
    (h₁ : IsTriangle L A₁ B₁ C₁) (h₂ : IsTriangle L A₂ B₂ C₂) (l : L) :
    CentrallyPerspectiveFrom (Dual L) (Dual P) h₁.dualSides h₂.dualSides (Dual.toDual l) ↔
      AxiallyPerspectiveFrom P L h₁ h₂ l := by
  simp only [centrallyPerspectiveFrom_iff, axiallyPerspectiveFrom_iff,
    collinear_dual_iff_concurrent, concurrent_iff, Dual.ofDual_toDual]
  exact ⟨fun ⟨hBC, hAC, hAB⟩ ↦ ⟨hAB, hAC, hBC⟩, fun ⟨hAB, hAC, hBC⟩ ↦ ⟨hBC, hAC, hAB⟩⟩

/-- Incidence isomorphisms preserve and reflect axial perspectivity. -/
@[grind =] lemma Iso.axiallyPerspectiveFrom_iff {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂] [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) {A₁ B₁ C₁ A₂ B₂ C₂ : P₁}
    {h₁ : IsTriangle L₁ A₁ B₁ C₁} {h₂ : IsTriangle L₁ A₂ B₂ C₂} {l : L₁} :
    AxiallyPerspectiveFrom P₂ L₂ ((Iso.isTriangle_iff e).mpr h₁)
      ((Iso.isTriangle_iff e).mpr h₂) (e.lineEquiv l) ↔
      AxiallyPerspectiveFrom P₁ L₁ h₁ h₂ l := by
  have hside : ∀ {s₁ s₂ : L₁} {s₁' s₂' : L₂}, e.lineEquiv s₁ = s₁' → e.lineEquiv s₂ = s₂' →
      ((∃ R : P₂, R ∈ s₁' ∧ R ∈ s₂' ∧ R ∈ e.lineEquiv l) ↔
        ∃ R : P₁, R ∈ s₁ ∧ R ∈ s₂ ∧ R ∈ l) := by
    rintro s₁ s₂ _ _ rfl rfl
    exact ⟨fun ⟨R, h1, h2, hl⟩ ↦ ⟨e.pointEquiv.symm R, e.mem_lineEquiv_iff.mp h1,
      e.mem_lineEquiv_iff.mp h2, e.mem_lineEquiv_iff.mp hl⟩,
      fun ⟨R, h1, h2, hl⟩ ↦ ⟨e.pointEquiv R, e.mem_iff.mpr h1, e.mem_iff.mpr h2, e.mem_iff.mpr hl⟩⟩
  dsimp only [AxiallyPerspectiveFrom]
  exact and_congr (hside (Iso.sideAB_eq e h₁) (Iso.sideAB_eq e h₂))
    (and_congr (hside (Iso.sideAC_eq e h₁) (Iso.sideAC_eq e h₂))
      (hside (Iso.sideBC_eq e h₁) (Iso.sideBC_eq e h₂)))

variable (P L) in
/-- **Desargues' property (D11)**: any two triangles perspective from a point are perspective from
a line. -/
def DesarguesProperty : Prop :=
  ∀ {A₁ B₁ C₁ A₂ B₂ C₂ : P} (h₁ : IsTriangle L A₁ B₁ C₁) (h₂ : IsTriangle L A₂ B₂ C₂) (O : P),
    CentrallyPerspectiveFrom P L h₁ h₂ O → ∃ l : L, AxiallyPerspectiveFrom P L h₁ h₂ l

variable (P L) in
/-- Definitional unfolding of `DesarguesProperty`. -/
lemma desarguesProperty_def : DesarguesProperty P L =
    (∀ {A₁ B₁ C₁ A₂ B₂ C₂ : P} (h₁ : IsTriangle L A₁ B₁ C₁) (h₂ : IsTriangle L A₂ B₂ C₂)
      (O : P), CentrallyPerspectiveFrom P L h₁ h₂ O →
      ∃ l : L, AxiallyPerspectiveFrom P L h₁ h₂ l) := rfl

private lemma iso_desarguesProperty_fwd {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂] [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) (hD : DesarguesProperty P₁ L₁) : DesarguesProperty P₂ L₂ := by
  intro A₁ B₁ C₁ A₂ B₂ C₂ h₁ h₂ O hpersp
  obtain ⟨l, hl⟩ := hD ((Iso.isTriangle_iff e.symm).mpr h₁) ((Iso.isTriangle_iff e.symm).mpr h₂)
    (e.pointEquiv.symm O) ((Iso.centrallyPerspectiveFrom_iff e.symm).mpr hpersp)
  exact ⟨e.lineEquiv l, by simpa using (Iso.axiallyPerspectiveFrom_iff e).mpr hl⟩

/-- Incidence isomorphisms preserve and reflect `DesarguesProperty`. -/
lemma Iso.desarguesProperty_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) :
    DesarguesProperty P₁ L₁ ↔ DesarguesProperty P₂ L₂ :=
  ⟨iso_desarguesProperty_fwd e, iso_desarguesProperty_fwd e.symm⟩

/-- Given distinct side pairs `sideAB₁ ≠ sideAB₂` and `sideAC₁ ≠ sideAC₂`, the intersection points
`A₁B₁ ∩ A₂B₂` and `A₁C₁ ∩ A₂C₂` are distinct iff `A₁ ≠ A₂`. -/
lemma mkPoint_sideAB_ne_sideAC_iff {A₁ B₁ C₁ A₂ B₂ C₂ : P}
    {h₁ : IsTriangle L A₁ B₁ C₁} {h₂ : IsTriangle L A₂ B₂ C₂}
    (hAB : h₁.sideAB ≠ h₂.sideAB) (hAC : h₁.sideAC ≠ h₂.sideAC) :
    HasPoints.mkPoint (P := P) hAB ≠ HasPoints.mkPoint (P := P) hAC ↔ A₁ ≠ A₂ := by
  constructor
  · intro hne heq; subst heq
    exact hne (((mkPoint_eq_iff hAB).mpr ⟨h₁.mem_sideAB_left, h₂.mem_sideAB_left⟩).trans
      ((mkPoint_eq_iff hAC).mpr ⟨h₁.mem_sideAC_left, h₂.mem_sideAC_left⟩).symm)
  · intro hA heq
    have h1 := PartialLinear.eq_of_ne_line h₁.sideAB_ne_sideAC (HasPoints.mkPoint_ax hAB).1
      h₁.mem_sideAB_left (heq ▸ (HasPoints.mkPoint_ax hAC).1) h₁.mem_sideAC_left
    have h2 := PartialLinear.eq_of_ne_line h₂.sideAB_ne_sideAC (HasPoints.mkPoint_ax hAB).2
      h₂.mem_sideAB_left (heq ▸ (HasPoints.mkPoint_ax hAC).2) h₂.mem_sideAC_left
    exact hA (h1.symm.trans h2)

variable (P L) in
/-- **Little Desargues property (D10)**: if two triangles are centrally perspective from `O`, and
`O` lies on the line joining `A₁B₁ ∩ A₂B₂` and `A₁C₁ ∩ A₂C₂`, then they are axially
perspective. -/
def LittleDesarguesProperty : Prop :=
  ∀ {A₁ B₁ C₁ A₂ B₂ C₂ : P} (h₁ : IsTriangle L A₁ B₁ C₁) (h₂ : IsTriangle L A₂ B₂ C₂) (O : P),
    CentrallyPerspectiveFrom P L h₁ h₂ O →
    ∀ (hAB : h₁.sideAB ≠ h₂.sideAB) (hAC : h₁.sideAC ≠ h₂.sideAC)
      (hRQ : HasPoints.mkPoint (P := P) hAB ≠ HasPoints.mkPoint (P := P) hAC),
      O ∈ HasLines.mkLine (L := L) hRQ → ∃ l : L, AxiallyPerspectiveFrom P L h₁ h₂ l

variable (P L) in
/-- Definitional unfolding of `LittleDesarguesProperty`. -/
lemma littleDesarguesProperty_def : LittleDesarguesProperty P L =
    (∀ {A₁ B₁ C₁ A₂ B₂ C₂ : P} (h₁ : IsTriangle L A₁ B₁ C₁) (h₂ : IsTriangle L A₂ B₂ C₂)
      (O : P), CentrallyPerspectiveFrom P L h₁ h₂ O →
      ∀ (hAB : h₁.sideAB ≠ h₂.sideAB) (hAC : h₁.sideAC ≠ h₂.sideAC)
        (hRQ : HasPoints.mkPoint (P := P) hAB ≠ HasPoints.mkPoint (P := P) hAC),
        O ∈ HasLines.mkLine (L := L) hRQ → ∃ l : L, AxiallyPerspectiveFrom P L h₁ h₂ l) := rfl

private lemma iso_littleDesarguesProperty_fwd {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂] [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) (hD10 : LittleDesarguesProperty P₁ L₁) :
    LittleDesarguesProperty P₂ L₂ := by
  intro A₁ B₁ C₁ A₂ B₂ C₂ h₁ h₂ O hpersp hAB hAC hRQ hO
  have h₁' := (Iso.isTriangle_iff e.symm).mpr h₁; have h₂' := (Iso.isTriangle_iff e.symm).mpr h₂
  have hAB' : h₁'.sideAB ≠ h₂'.sideAB := by
    rw [← Iso.sideAB_eq e.symm h₁, ← Iso.sideAB_eq e.symm h₂]
    exact e.symm.lineEquiv.injective.ne hAB
  have hAC' : h₁'.sideAC ≠ h₂'.sideAC := by
    rw [← Iso.sideAC_eq e.symm h₁, ← Iso.sideAC_eq e.symm h₂]
    exact e.symm.lineEquiv.injective.ne hAC
  have hRQ1 : e.symm.pointEquiv (HasPoints.mkPoint hAB) = HasPoints.mkPoint (P := P₁) hAB' :=
    (Iso.mkPoint_eq e.symm hAB).trans (mkPoint_congr (Iso.sideAB_eq e.symm h₁)
      (Iso.sideAB_eq e.symm h₂) _ _)
  have hRQ2 : e.symm.pointEquiv (HasPoints.mkPoint hAC) = HasPoints.mkPoint (P := P₁) hAC' :=
    (Iso.mkPoint_eq e.symm hAC).trans (mkPoint_congr (Iso.sideAC_eq e.symm h₁)
      (Iso.sideAC_eq e.symm h₂) _ _)
  have hRQ' : HasPoints.mkPoint (P := P₁) hAB' ≠ HasPoints.mkPoint (P := P₁) hAC' :=
    hRQ1 ▸ hRQ2 ▸ e.symm.pointEquiv.injective.ne hRQ
  have hline : e.symm.lineEquiv (HasLines.mkLine hRQ) = HasLines.mkLine (L := L₁) hRQ' :=
    (Iso.mkLine_eq e.symm hRQ).trans (mkLine_congr (L := L₁) hRQ1 hRQ2 _ hRQ')
  obtain ⟨l, hl⟩ := hD10 h₁' h₂' (e.symm.pointEquiv O)
    ((Iso.centrallyPerspectiveFrom_iff e.symm).mpr hpersp) hAB' hAC' hRQ'
    (hline ▸ e.symm.mem_iff.mpr hO)
  exact ⟨e.lineEquiv l, by simpa using (Iso.axiallyPerspectiveFrom_iff e).mpr hl⟩

/-- Incidence isomorphisms preserve and reflect `LittleDesarguesProperty`. -/
lemma Iso.littleDesarguesProperty_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) :
    LittleDesarguesProperty P₁ L₁ ↔ LittleDesarguesProperty P₂ L₂ :=
  ⟨iso_littleDesarguesProperty_fwd e, iso_littleDesarguesProperty_fwd e.symm⟩

/-- Every Desarguesian projective plane satisfies the little Desargues property `(D10)`. -/
theorem littleDesarguesProperty_of_desarguesProperty (h : DesarguesProperty P L) :
    LittleDesarguesProperty P L := fun h₁ h₂ O hpersp _ _ _ _ ↦ h h₁ h₂ O hpersp

variable (P L) in
/-- A projective plane is a *Moufang plane* if it satisfies the little Desargues property
`(D10)`. -/
def IsMoufangPlane : Prop := LittleDesarguesProperty P L

variable (P L) in
/-- Definitional unfolding of `IsMoufangPlane`. -/
lemma isMoufangPlane_def : IsMoufangPlane P L = LittleDesarguesProperty P L := rfl

/-- Every Desarguesian projective plane is a Moufang plane. -/
theorem isMoufangPlane_of_desarguesProperty (h : DesarguesProperty P L) : IsMoufangPlane P L :=
  littleDesarguesProperty_of_desarguesProperty h

/-- Incidence isomorphisms preserve and reflect being a Moufang plane. -/
lemma Iso.isMoufangPlane_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) :
    IsMoufangPlane P₁ L₁ ↔ IsMoufangPlane P₂ L₂ := Iso.littleDesarguesProperty_iff e

variable (P L) in
/-- **Property (D9)**: if two triangles `A₁B₁C₁` and `A₂B₂C₂` are centrally perspective from `O`,
and both `(A₁, B₂, C₁)` and `(A₂, B₁, C₂)` are collinear, then the triangles are axially
perspective. -/
def D9Property : Prop :=
  ∀ {A₁ B₁ C₁ A₂ B₂ C₂ : P} (h₁ : IsTriangle L A₁ B₁ C₁) (h₂ : IsTriangle L A₂ B₂ C₂) (O : P),
    CentrallyPerspectiveFrom P L h₁ h₂ O → Collinear L A₁ B₂ C₁ → Collinear L A₂ B₁ C₂ →
    ∃ l : L, AxiallyPerspectiveFrom P L h₁ h₂ l

variable (P L) in
/-- Definitional unfolding of `D9Property`. -/
lemma d9Property_def : D9Property P L =
    (∀ {A₁ B₁ C₁ A₂ B₂ C₂ : P} (h₁ : IsTriangle L A₁ B₁ C₁) (h₂ : IsTriangle L A₂ B₂ C₂)
      (O : P), CentrallyPerspectiveFrom P L h₁ h₂ O →
      Collinear L A₁ B₂ C₁ → Collinear L A₂ B₁ C₂ →
      ∃ l : L, AxiallyPerspectiveFrom P L h₁ h₂ l) := rfl

private lemma iso_d9Property_fwd {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂] [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) (hD9 : D9Property P₁ L₁) : D9Property P₂ L₂ := by
  intro A₁ B₁ C₁ A₂ B₂ C₂ h₁ h₂ O hpersp h121 h212
  obtain ⟨l, hl⟩ := hD9 ((Iso.isTriangle_iff e.symm).mpr h₁) ((Iso.isTriangle_iff e.symm).mpr h₂)
    (e.symm.pointEquiv O) ((Iso.centrallyPerspectiveFrom_iff e.symm).mpr hpersp)
    ((Iso.collinear_iff e.symm).mpr h121) ((Iso.collinear_iff e.symm).mpr h212)
  exact ⟨e.lineEquiv l, by simpa using (Iso.axiallyPerspectiveFrom_iff e).mpr hl⟩

/-- Incidence isomorphisms preserve and reflect `D9Property`. -/
lemma Iso.d9Property_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) :
    D9Property P₁ L₁ ↔ D9Property P₂ L₂ := ⟨iso_d9Property_fwd e, iso_d9Property_fwd e.symm⟩

private lemma axiallyPerspective_of_sideAC_ne {A₁ B₁ C₁ A₂ B₂ C₂ : P}
    (h₁ : IsTriangle L A₁ B₁ C₁) (h₂ : IsTriangle L A₂ B₂ C₂) (hAC : h₁.sideAC ≠ h₂.sideAC)
    (hdeg : h₁.sideAB = h₂.sideAB ∨ h₁.sideBC = h₂.sideBC ∨
      ∃ X Y : P, (∃ R, R ∈ h₁.sideAB ∧ R ∈ h₂.sideAB ∧ (R = X ∨ R = Y)) ∧
        (∃ Q, Q ∈ h₁.sideAC ∧ Q ∈ h₂.sideAC ∧ (Q = X ∨ Q = Y)) ∧
        (∃ P₀, P₀ ∈ h₁.sideBC ∧ P₀ ∈ h₂.sideBC ∧ (P₀ = X ∨ P₀ = Y))) :
    ∃ l : L, AxiallyPerspectiveFrom P L h₁ h₂ l := by
  set Q := HasPoints.mkPoint (P := P) hAC
  have hQ : Q ∈ h₁.sideAC ∧ Q ∈ h₂.sideAC := HasPoints.mkPoint_ax (P := P) hAC
  rcases hdeg with hAB | hBC | ⟨X, Y, hR, hQ', hP⟩
  · obtain ⟨P₀, hP₁, hP₂⟩ := exists_mem_both h₁.sideBC h₂.sideBC
    obtain ⟨l, hlQ, hlP⟩ := exists_line_through_two (L := L) Q P₀
    obtain ⟨R, hR₁, hRl⟩ := exists_mem_both h₁.sideAB l
    exact ⟨l, ⟨R, hR₁, hAB ▸ hR₁, hRl⟩, ⟨Q, hQ.1, hQ.2, hlQ⟩, ⟨P₀, hP₁, hP₂, hlP⟩⟩
  · obtain ⟨R, hR₁, hR₂⟩ := exists_mem_both h₁.sideAB h₂.sideAB
    obtain ⟨l, hlQ, hlR⟩ := exists_line_through_two (L := L) Q R
    obtain ⟨P₀, hP₁, hPl⟩ := exists_mem_both h₁.sideBC l
    exact ⟨l, ⟨R, hR₁, hR₂, hlR⟩, ⟨Q, hQ.1, hQ.2, hlQ⟩, ⟨P₀, hP₁, hBC ▸ hP₁, hPl⟩⟩
  · obtain ⟨l, hlX, hlY⟩ := exists_line_through_two (L := L) X Y
    rcases hR with ⟨R, hR₁, hR₂, rfl | rfl⟩ <;>
    rcases hQ' with ⟨Q', hQ₁, hQ₂, hQq⟩ <;> rcases hP with ⟨P₀, hP₁, hP₂, hPp⟩
    all_goals exact ⟨l, ⟨R, hR₁, hR₂, by assumption⟩,
      ⟨Q', hQ₁, hQ₂, hQq.elim (fun h ↦ h ▸ hlX) (fun h ↦ h ▸ hlY)⟩,
      ⟨P₀, hP₁, hP₂, hPp.elim (fun h ↦ h ▸ hlX) (fun h ↦ h ▸ hlY)⟩⟩

private lemma d9_center_on_sideAC {A₁ B₁ C₁ A₂ B₂ C₂ O : P}
    (h₁ : IsTriangle L A₁ B₁ C₁) (h₂ : IsTriangle L A₂ B₂ C₂)
    (hpersp : CentrallyPerspectiveFrom P L h₁ h₂ O)
    (hB₂m : B₂ ∈ h₁.sideAC) (hAC_ne : h₁.sideAC ≠ h₂.sideAC) (hOm : O ∈ h₁.sideAC) :
    AxiallyPerspectiveFrom P L h₁ h₂ h₁.sideAC := by
  have hQ := HasPoints.mkPoint_ax (P := P) hAC_ne
  obtain ⟨_, hB₁lB, hB₂lB, hOlB⟩ := hpersp.2.1
  have hOB₂ : O = B₂ := not_not.mp fun hne ↦
    h₁.not_mem_sideAC ((PartialLinear.eq_of_ne_point hne hOlB hB₂lB hOm hB₂m) ▸ hB₁lB)
  by_cases hA₁B₂ : A₁ = B₂
  · obtain ⟨_, hC₁lC, hC₂lC, hOlC⟩ := hpersp.2.2
    have hlC := PartialLinear.eq_of_ne_point (fun heq ↦ h₁.ne₁₃ (hA₁B₂.trans heq.symm))
      hC₁lC (hOB₂ ▸ hOlC) h₁.mem_sideAC_right hB₂m
    exact ⟨⟨A₁, h₁.mem_sideAB_left, hA₁B₂ ▸ h₂.mem_sideAB_right, h₁.mem_sideAC_left⟩,
      ⟨_, hQ.1, hQ.2, hQ.1⟩, ⟨C₁, h₁.mem_sideBC_right,
        (h₂.sideBC_eq_iff.mpr ⟨hB₂m, hlC ▸ hC₂lC⟩) ▸ h₁.mem_sideAC_right, h₁.mem_sideAC_right⟩⟩
  · obtain ⟨_, hA₁lA, hA₂lA, hOlA⟩ := hpersp.1
    have hA₂m : A₂ ∈ h₁.sideAC := (PartialLinear.eq_of_ne_point hA₁B₂ hA₁lA (hOB₂ ▸ hOlA)
      h₁.mem_sideAC_left hB₂m) ▸ hA₂lA
    by_cases hC₁B₂ : C₁ = B₂
    · exact ⟨⟨A₁, h₁.mem_sideAB_left, (h₂.sideAB_eq_iff.mpr ⟨hA₂m, hB₂m⟩) ▸ h₁.mem_sideAC_left,
        h₁.mem_sideAC_left⟩, ⟨_, hQ.1, hQ.2, hQ.1⟩,
        ⟨C₁, h₁.mem_sideBC_right, hC₁B₂ ▸ h₂.mem_sideBC_left, h₁.mem_sideAC_right⟩⟩
    · obtain ⟨_, hC₁lC, hC₂lC, hOlC⟩ := hpersp.2.2
      have hC₂m : C₂ ∈ h₁.sideAC := (PartialLinear.eq_of_ne_point hC₁B₂ hC₁lC (hOB₂ ▸ hOlC)
        h₁.mem_sideAC_right hB₂m) ▸ hC₂lC
      exact False.elim (h₂.ne₁₃ ((PartialLinear.eq_of_ne_line hAC_ne hA₂m hQ.1 h₂.mem_sideAC_left
        hQ.2).trans (PartialLinear.eq_of_ne_line hAC_ne hC₂m hQ.1 h₂.mem_sideAC_right hQ.2).symm))

/-- Every Moufang plane (satisfier of `(D10)`) satisfies property `(D9)`. -/
theorem d9Property_of_littleDesarguesProperty (hD10 : LittleDesarguesProperty P L) :
    D9Property P L := by
  intro A₁ B₁ C₁ A₂ B₂ C₂ h₁ h₂ O hpersp h121 h212
  have hB₂m : B₂ ∈ h₁.sideAC := (mem_mkLine_iff_collinear h₁.ne₁₃).mpr h121.perm23
  have hB₁n : B₁ ∈ h₂.sideAC := (mem_mkLine_iff_collinear h₂.ne₁₃).mpr h212.perm23
  have hAC_ne : h₁.sideAC ≠ h₂.sideAC := fun heq ↦ h₁.not_mem_sideAC (heq ▸ hB₁n)
  set Q := HasPoints.mkPoint (P := P) hAC_ne
  have hQ := HasPoints.mkPoint_ax (P := P) hAC_ne
  by_cases hAB_eq : h₁.sideAB = h₂.sideAB
  · exact axiallyPerspective_of_sideAC_ne h₁ h₂ hAC_ne (Or.inl hAB_eq)
  by_cases hBC_eq : h₁.sideBC = h₂.sideBC
  · exact axiallyPerspective_of_sideAC_ne h₁ h₂ hAC_ne (Or.inr (Or.inl hBC_eq))
  set R := HasPoints.mkPoint (P := P) hAB_eq; set P₀ := HasPoints.mkPoint (P := P) hBC_eq
  have hR := HasPoints.mkPoint_ax (P := P) hAB_eq; have hP := HasPoints.mkPoint_ax (P := P) hBC_eq
  by_cases hA_eq : A₁ = A₂
  · exact axiallyPerspective_of_sideAC_ne h₁ h₂ hAC_ne (Or.inr (Or.inr ⟨A₁, P₀,
      ⟨A₁, h₁.mem_sideAB_left, hA_eq ▸ h₂.mem_sideAB_left, Or.inl rfl⟩,
      ⟨A₁, h₁.mem_sideAC_left, hA_eq ▸ h₂.mem_sideAC_left, Or.inl rfl⟩,
      ⟨P₀, hP.1, hP.2, Or.inr rfl⟩⟩))
  by_cases hC_eq : C₁ = C₂
  · exact axiallyPerspective_of_sideAC_ne h₁ h₂ hAC_ne (Or.inr (Or.inr ⟨C₁, R,
      ⟨R, hR.1, hR.2, Or.inr rfl⟩,
      ⟨C₁, h₁.mem_sideAC_right, hC_eq ▸ h₂.mem_sideAC_right, Or.inl rfl⟩,
      ⟨C₁, h₁.mem_sideBC_right, hC_eq ▸ h₂.mem_sideBC_right, Or.inl rfl⟩⟩))
  by_cases hRP_eq : R = P₀
  · exact axiallyPerspective_of_sideAC_ne h₁ h₂ hAC_ne (Or.inr (Or.inr ⟨R, Q,
      ⟨R, hR.1, hR.2, Or.inl rfl⟩, ⟨Q, hQ.1, hQ.2, Or.inr rfl⟩,
      ⟨P₀, hP.1, hP.2, Or.inl hRP_eq.symm⟩⟩))
  by_cases hOm : O ∈ h₁.sideAC
  · exact ⟨h₁.sideAC, d9_center_on_sideAC h₁ h₂ hpersp hB₂m hAC_ne hOm⟩
  by_cases hOn : O ∈ h₂.sideAC
  · exact ⟨h₂.sideAC, (d9_center_on_sideAC h₂ h₁ hpersp.symm hB₁n hAC_ne.symm hOn).symm⟩
  have hB₁A₂ : B₁ ≠ A₂ := fun heq ↦ by
    obtain ⟨_, hA₁lA, hA₂lA, hOlA⟩ := hpersp.1; obtain ⟨_, hB₁lB, hB₂lB, hOlB⟩ := hpersp.2.1
    have hOR := PartialLinear.eq_of_ne_line hAB_eq ((h₁.sideAB_eq_iff.mpr
      ⟨hA₁lA, heq ▸ hA₂lA⟩).symm ▸ hOlA) hR.1 ((h₂.sideAB_eq_iff.mpr
      ⟨heq ▸ hB₁lB, hB₂lB⟩).symm ▸ hOlB) hR.2
    exact hOn (by rw [hOR, PartialLinear.eq_of_ne_line hAB_eq hR.1 h₁.mem_sideAB_right hR.2
      (heq ▸ h₂.mem_sideAB_left)]; exact hB₁n)
  have hB₁C₂ : B₁ ≠ C₂ := fun heq ↦ by
    obtain ⟨_, hC₁lC, hC₂lC, hOlC⟩ := hpersp.2.2; obtain ⟨_, hB₁lB, hB₂lB, hOlB⟩ := hpersp.2.1
    have hOP := PartialLinear.eq_of_ne_line hBC_eq ((h₁.sideBC_eq_iff.mpr
      ⟨heq ▸ hC₂lC, hC₁lC⟩).symm ▸ hOlC) hP.1 ((h₂.sideBC_eq_iff.mpr
      ⟨hB₂lB, heq ▸ hB₁lB⟩).symm ▸ hOlB) hP.2
    exact hOn (by rw [hOP, PartialLinear.eq_of_ne_line hBC_eq hP.1 h₁.mem_sideBC_left hP.2
      (heq ▸ h₂.mem_sideBC_right)]; exact hB₁n)
  have hRB₁ : R ≠ B₁ := fun heq ↦ h₂.not_mem_sideAC ((PartialLinear.eq_of_ne_point hB₁A₂
    (heq ▸ hR.2) h₂.mem_sideAB_left hB₁n h₂.mem_sideAC_left) ▸ h₂.mem_sideAB_right)
  have hPB₁ : P₀ ≠ B₁ := fun heq ↦ h₂.not_mem_sideAC ((PartialLinear.eq_of_ne_point hB₁C₂
    (heq ▸ hP.2) h₂.mem_sideBC_right hB₁n h₂.mem_sideAC_right) ▸ h₂.mem_sideBC_left)
  have ht₁ : IsTriangle L O A₂ C₂ := fun ⟨_, hOl, hA₂l, hC₂l⟩ ↦
    hOn ((h₂.sideAC_eq_iff.mpr ⟨hA₂l, hC₂l⟩).symm ▸ hOl)
  have ht₂ : IsTriangle L B₁ R P₀ := fun ⟨_, hB₁l, hRl, hP₀l⟩ ↦ h₁.sideAB_ne_sideBC
    ((PartialLinear.eq_of_ne_point hRB₁.symm hB₁l hRl h₁.mem_sideAB_right hR.1).symm.trans
      (PartialLinear.eq_of_ne_point hPB₁.symm hB₁l hP₀l h₁.mem_sideBC_left hP.1))
  have hpersp' : CentrallyPerspectiveFrom P L ht₁ ht₂ B₂ :=
    ⟨hpersp.2.1.rotate', ⟨h₂.sideAB, h₂.mem_sideAB_left, hR.2, h₂.mem_sideAB_right⟩,
      ⟨h₂.sideBC, h₂.mem_sideBC_right, hP.2, h₂.mem_sideBC_left⟩⟩
  have hside₁₂ : ht₁.sideAB ≠ ht₂.sideAB := fun heq ↦ hOn ((PartialLinear.eq_of_ne_point hB₁A₂
    (heq ▸ ht₂.mem_sideAB_left) ht₁.mem_sideAB_right hB₁n h₂.mem_sideAC_left) ▸
    ht₁.mem_sideAB_left)
  have hside₁₃ : ht₁.sideAC ≠ ht₂.sideAC := fun heq ↦ hOn ((PartialLinear.eq_of_ne_point hB₁C₂
    (heq ▸ ht₂.mem_sideAC_left) ht₁.mem_sideAC_right hB₁n h₂.mem_sideAC_right) ▸
    ht₁.mem_sideAC_left)
  have hptR : HasPoints.mkPoint (P := P) hside₁₂ = A₁ := by
    obtain ⟨_, hA₁lA, hA₂lA, hOlA⟩ := hpersp.1
    exact (mkPoint_eq_iff hside₁₂).mpr ⟨(ht₁.sideAB_eq_iff.mpr ⟨hOlA, hA₂lA⟩).symm ▸ hA₁lA,
      (ht₂.sideAB_eq_iff.mpr ⟨h₁.mem_sideAB_right, hR.1⟩).symm ▸ h₁.mem_sideAB_left⟩
  have hptQ : HasPoints.mkPoint (P := P) hside₁₃ = C₁ := by
    obtain ⟨_, hC₁lC, hC₂lC, hOlC⟩ := hpersp.2.2
    exact (mkPoint_eq_iff hside₁₃).mpr ⟨(ht₁.sideAC_eq_iff.mpr ⟨hOlC, hC₂lC⟩).symm ▸ hC₁lC,
      (ht₂.sideAC_eq_iff.mpr ⟨h₁.mem_sideBC_left, hP.1⟩).symm ▸ h₁.mem_sideBC_right⟩
  have hRQ' : HasPoints.mkPoint (P := P) hside₁₂ ≠ HasPoints.mkPoint (P := P) hside₁₃ :=
    hptR ▸ hptQ ▸ h₁.ne₁₃
  have hm_eq : HasLines.mkLine (L := L) hRQ' = h₁.sideAC := (mkLine_eq_iff hRQ').mpr
    ⟨hptR.symm ▸ h₁.mem_sideAC_left, hptQ.symm ▸ h₁.mem_sideAC_right⟩
  obtain ⟨_, ⟨X, hX₁, hX₂, hXl⟩, ⟨Y, hY₁, hY₂, hYl⟩, ⟨Z, hZ₁, hZ₂, hZl⟩⟩ :=
    hD10 ht₁ ht₂ B₂ hpersp' hside₁₂ hside₁₃ hRQ' (hm_eq ▸ hB₂m)
  have hZQ : Z = Q := PartialLinear.eq_of_ne_line hAC_ne ((h₁.sideAC_eq_iff.mpr
    ⟨(hptR ▸ PartialLinear.eq_of_ne_line hside₁₂ hX₁ (HasPoints.mkPoint_ax hside₁₂).1 hX₂
      (HasPoints.mkPoint_ax hside₁₂).2) ▸ hXl,
     (hptQ ▸ PartialLinear.eq_of_ne_line hside₁₃ hY₁ (HasPoints.mkPoint_ax hside₁₃).1 hY₂
      (HasPoints.mkPoint_ax hside₁₃).2) ▸ hYl⟩).symm ▸ hZl) hQ.1
    ((ht₁.sideBC_eq_iff.mpr ⟨h₂.mem_sideAC_left, h₂.mem_sideAC_right⟩).symm ▸ hZ₁) hQ.2
  exact ⟨ht₂.sideBC, ⟨R, hR.1, hR.2, ht₂.mem_sideBC_left⟩,
    ⟨Q, hQ.1, hQ.2, hZQ ▸ hZ₂⟩, ⟨P₀, hP.1, hP.2, ht₂.mem_sideBC_right⟩⟩

/-- Every Desarguesian projective plane satisfies property `(D9)`. -/
theorem d9Property_of_desarguesProperty (h : DesarguesProperty P L) : D9Property P L :=
  d9Property_of_littleDesarguesProperty (littleDesarguesProperty_of_desarguesProperty h)

/-- Opposite sides `AB` and `CD` of a quadrangle `(A, B, C, D)` are distinct. -/
lemma quadSideAB_ne_CD {A B C D : P} (hABC : IsTriangle L A B C) (hACD : IsTriangle L A C D) :
    hABC.sideAB ≠ hACD.sideBC := fun heq ↦ hABC.not_mem_sideAB (heq ▸ hACD.mem_sideBC_left)

/-- Opposite sides `AC` and `BD` of a quadrangle `(A, B, C, D)` are distinct. -/
lemma quadSideAC_ne_BD {A B C D : P} (hABC : IsTriangle L A B C) (hABD : IsTriangle L A B D) :
    hABC.sideAC ≠ hABD.sideBC := fun heq ↦ hABC.not_mem_sideAC (heq ▸ hABD.mem_sideBC_left)

/-- Opposite sides `AD` and `BC` of a quadrangle `(A, B, C, D)` are distinct. -/
lemma quadSideAD_ne_BC {A B C D : P} (hABC : IsTriangle L A B C) (hABD : IsTriangle L A B D) :
    hABD.sideAC ≠ hABC.sideBC := fun heq ↦ hABC.not_mem_sideBC (heq ▸ hABD.mem_sideAC_left)

variable (P L) in
/-- **The Fano property**: no complete quadrangle (four points, no three collinear) has collinear
diagonal points. -/
def FanoProperty : Prop :=
  ∀ {A B C D : P} (hABC : IsTriangle L A B C) (hABD : IsTriangle L A B D)
    (hACD : IsTriangle L A C D) (_hBCD : IsTriangle L B C D),
    ¬ Collinear L (HasPoints.mkPoint (P := P) (quadSideAB_ne_CD hABC hACD))
      (HasPoints.mkPoint (P := P) (quadSideAC_ne_BD hABC hABD))
      (HasPoints.mkPoint (P := P) (quadSideAD_ne_BC hABC hABD))

variable (P L) in
/-- Definitional unfolding of `FanoProperty`. -/
lemma fanoProperty_def : FanoProperty P L =
    (∀ {A B C D : P} (hABC : IsTriangle L A B C) (hABD : IsTriangle L A B D)
      (hACD : IsTriangle L A C D) (_hBCD : IsTriangle L B C D),
      ¬ Collinear L (HasPoints.mkPoint (P := P) (quadSideAB_ne_CD hABC hACD))
        (HasPoints.mkPoint (P := P) (quadSideAC_ne_BD hABC hABD))
        (HasPoints.mkPoint (P := P) (quadSideAD_ne_BC hABC hABD))) := rfl

/-- Equivalent formulation of `FanoProperty` via explicit side lines and diagonal points. -/
lemma fanoProperty_iff_forall_mem :
    FanoProperty P L ↔
      ∀ {A B C D : P}, A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
        IsTriangle L A B C → IsTriangle L A B D → IsTriangle L A C D → IsTriangle L B C D →
        ∀ {P₁ P₂ P₃ : P} {lAB lCD lAC lBD lAD lBC : L},
          A ∈ lAB → B ∈ lAB → C ∈ lCD → D ∈ lCD → A ∈ lAC → C ∈ lAC →
          B ∈ lBD → D ∈ lBD → A ∈ lAD → D ∈ lAD → B ∈ lBC → C ∈ lBC →
          P₁ ∈ lAB → P₁ ∈ lCD → P₂ ∈ lAC → P₂ ∈ lBD → P₃ ∈ lAD → P₃ ∈ lBC →
          ¬ Collinear L P₁ P₂ P₃ := by
  constructor
  · intro hF A B C D _ _ _ _ _ _ hABC hABD hACD hBCD P₁ P₂ P₃ lAB lCD lAC lBD lAD lBC
      hA1 hB1 hC2 hD2 hA3 hC3 hB4 hD4 hA5 hD5 hB6 hC6 h11 h12 h21 h22 h31 h32
    rw [((mkPoint_eq_iff (quadSideAB_ne_CD hABC hACD) (p := P₁)).mpr ⟨(hABC.sideAB_eq_iff.mpr
        ⟨hA1, hB1⟩).symm ▸ h11, (hACD.sideBC_eq_iff.mpr ⟨hC2, hD2⟩).symm ▸ h12⟩).symm,
      ((mkPoint_eq_iff (quadSideAC_ne_BD hABC hABD) (p := P₂)).mpr ⟨(hABC.sideAC_eq_iff.mpr
        ⟨hA3, hC3⟩).symm ▸ h21, (hABD.sideBC_eq_iff.mpr ⟨hB4, hD4⟩).symm ▸ h22⟩).symm,
      ((mkPoint_eq_iff (quadSideAD_ne_BC hABC hABD) (p := P₃)).mpr ⟨(hABD.sideAC_eq_iff.mpr
        ⟨hA5, hD5⟩).symm ▸ h31, (hABC.sideBC_eq_iff.mpr ⟨hB6, hC6⟩).symm ▸ h32⟩).symm]
    exact hF hABC hABD hACD hBCD
  · intro h A B C D hABC hABD hACD hBCD
    exact h hABC.ne₁₂ hABC.ne₁₃ hABD.ne₁₃ hABC.ne₂₃ hABD.ne₂₃ hACD.ne₂₃ hABC hABD hACD hBCD
      hABC.mem_sideAB_left hABC.mem_sideAB_right hACD.mem_sideBC_left hACD.mem_sideBC_right
      hABC.mem_sideAC_left hABC.mem_sideAC_right hABD.mem_sideBC_left hABD.mem_sideBC_right
      hABD.mem_sideAC_left hABD.mem_sideAC_right hABC.mem_sideBC_left hABC.mem_sideBC_right
      (HasPoints.mkPoint_ax _).1 (HasPoints.mkPoint_ax _).2 (HasPoints.mkPoint_ax _).1
      (HasPoints.mkPoint_ax _).2 (HasPoints.mkPoint_ax _).1 (HasPoints.mkPoint_ax _).2

private lemma iso_fanoProperty_fwd {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂] [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) (hF : FanoProperty P₁ L₁) : FanoProperty P₂ L₂ := by
  intro A B C D hABC hABD hACD hBCD hcoll
  have hABC' := (Iso.isTriangle_iff e.symm).mpr hABC
  have hABD' := (Iso.isTriangle_iff e.symm).mpr hABD
  have hACD' := (Iso.isTriangle_iff e.symm).mpr hACD
  have hcoll' := (Iso.collinear_iff e.symm).mpr hcoll
  rw [(Iso.mkPoint_eq e.symm _).trans (mkPoint_congr (Iso.sideAB_eq e.symm hABC)
      (Iso.sideBC_eq e.symm hACD) _ (quadSideAB_ne_CD hABC' hACD')),
    (Iso.mkPoint_eq e.symm _).trans (mkPoint_congr (Iso.sideAC_eq e.symm hABC)
      (Iso.sideBC_eq e.symm hABD) _ (quadSideAC_ne_BD hABC' hABD')),
    (Iso.mkPoint_eq e.symm _).trans (mkPoint_congr (Iso.sideAC_eq e.symm hABD)
      (Iso.sideBC_eq e.symm hABC) _ (quadSideAD_ne_BC hABC' hABD'))] at hcoll'
  exact hF hABC' hABD' hACD' ((Iso.isTriangle_iff e.symm).mpr hBCD) hcoll'

/-- Incidence isomorphisms preserve and reflect `FanoProperty`. -/
lemma Iso.fanoProperty_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) :
    FanoProperty P₁ L₁ ↔ FanoProperty P₂ L₂ :=
  ⟨iso_fanoProperty_fwd e, iso_fanoProperty_fwd e.symm⟩

end ProjectiveProperties

end PerspectivityAndIncidenceProperties

section BricardAndDuality

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

/-- Vertex `A'` of triangle `A'B'C'` cannot coincide with `l ∩ sideB'C'`. -/
lemma ne_mkPoint_sideBC {A' B' C' : P} (h₂ : IsTriangle L A' B' C') {l : L}
    (hl : l ≠ h₂.sideBC) : A' ≠ HasPoints.mkPoint (P := P) hl := fun heq ↦
  let hm := (HasPoints.mkPoint_ax (P := P) hl).2; h₂.not_mem_sideBC (by rw [← heq] at hm; exact hm)

/-- Vertex `B'` of triangle `A'B'C'` cannot coincide with `l ∩ sideA'C'`. -/
lemma ne_mkPoint_sideAC {A' B' C' : P} (h₂ : IsTriangle L A' B' C') {l : L}
    (hl : l ≠ h₂.sideAC) : B' ≠ HasPoints.mkPoint (P := P) hl := fun heq ↦
  let hm := (HasPoints.mkPoint_ax (P := P) hl).2; h₂.not_mem_sideAC (by rw [← heq] at hm; exact hm)

/-- Vertex `C'` of triangle `A'B'C'` cannot coincide with `l ∩ sideA'B'`. -/
lemma ne_mkPoint_sideAB {A' B' C' : P} (h₂ : IsTriangle L A' B' C') {l : L}
    (hl : l ≠ h₂.sideAB) : C' ≠ HasPoints.mkPoint (P := P) hl := fun heq ↦
  let hm := (HasPoints.mkPoint_ax (P := P) hl).2; h₂.not_mem_sideAB (by rw [← heq] at hm; exact hm)

/-- Side `sideBC` of triangle `ABC` is distinct from any line passing through `A`. -/
lemma sideBC_ne_mkLine {A B C : P} (h₁ : IsTriangle L A B C) {p : P} (hp : A ≠ p) :
    h₁.sideBC ≠ HasLines.mkLine (L := L) hp :=
  fun heq ↦ h₁.not_mem_sideBC (heq ▸ (HasLines.mkLine_ax (L := L) hp).1)

/-- Side `sideAC` of triangle `ABC` is distinct from any line passing through `B`. -/
lemma sideAC_ne_mkLine {A B C : P} (h₁ : IsTriangle L A B C) {p : P} (hp : B ≠ p) :
    h₁.sideAC ≠ HasLines.mkLine (L := L) hp :=
  fun heq ↦ h₁.not_mem_sideAC (heq ▸ (HasLines.mkLine_ax (L := L) hp).1)

/-- Side `sideAB` of triangle `ABC` is distinct from any line passing through `C`. -/
lemma sideAB_ne_mkLine {A B C : P} (h₁ : IsTriangle L A B C) {p : P} (hp : C ≠ p) :
    h₁.sideAB ≠ HasLines.mkLine (L := L) hp :=
  fun heq ↦ h₁.not_mem_sideAB (heq ▸ (HasLines.mkLine_ax (L := L) hp).1)

variable (P L) in
/-- **The Bricard property**: given triangles `ABC` and `A'B'C'` with `A ≠ A'`, `B ≠ B'`,
`C ≠ C'` and distinct corresponding sides, if `A'P`, `B'Q`, `C'R` are concurrent (where
`P = BC ∩ B'C'`, `Q = AC ∩ A'C'`, `R = AB ∩ A'B'`), then `BC ∩ AA'`, `AC ∩ BB'`, `AB ∩ CC'` are
collinear. -/
def BricardProperty : Prop :=
  ∀ {A B C A' B' C' : P} (h₁ : IsTriangle L A B C) (h₂ : IsTriangle L A' B' C')
    (hA : A ≠ A') (hB : B ≠ B') (hC : C ≠ C')
    (hBC : h₁.sideBC ≠ h₂.sideBC) (hAC : h₁.sideAC ≠ h₂.sideAC) (hAB : h₁.sideAB ≠ h₂.sideAB),
    Concurrent P (HasLines.mkLine (L := L) (ne_mkPoint_sideBC h₂ hBC))
      (HasLines.mkLine (L := L) (ne_mkPoint_sideAC h₂ hAC))
      (HasLines.mkLine (L := L) (ne_mkPoint_sideAB h₂ hAB)) →
    Collinear L (HasPoints.mkPoint (P := P) (sideBC_ne_mkLine h₁ hA))
      (HasPoints.mkPoint (P := P) (sideAC_ne_mkLine h₁ hB))
      (HasPoints.mkPoint (P := P) (sideAB_ne_mkLine h₁ hC))

variable (P L) in
/-- Definitional unfolding of `BricardProperty`. -/
lemma bricardProperty_def : BricardProperty P L =
    (∀ {A B C A' B' C' : P} (h₁ : IsTriangle L A B C) (h₂ : IsTriangle L A' B' C')
      (hA : A ≠ A') (hB : B ≠ B') (hC : C ≠ C') (hBC : h₁.sideBC ≠ h₂.sideBC)
      (hAC : h₁.sideAC ≠ h₂.sideAC) (hAB : h₁.sideAB ≠ h₂.sideAB),
      Concurrent P (HasLines.mkLine (L := L) (ne_mkPoint_sideBC h₂ hBC))
        (HasLines.mkLine (L := L) (ne_mkPoint_sideAC h₂ hAC))
        (HasLines.mkLine (L := L) (ne_mkPoint_sideAB h₂ hAB)) →
      Collinear L (HasPoints.mkPoint (P := P) (sideBC_ne_mkLine h₁ hA))
        (HasPoints.mkPoint (P := P) (sideAC_ne_mkLine h₁ hB))
        (HasPoints.mkPoint (P := P) (sideAB_ne_mkLine h₁ hC))) := rfl

variable (P L) in
/-- **The converse Bricard property**: given triangles `ABC` and `A'B'C'` with `A ≠ A'`, `B ≠ B'`,
`C ≠ C'` and distinct corresponding sides, if `BC ∩ AA'`, `AC ∩ BB'`, `AB ∩ CC'` are collinear,
then `A'P`, `B'Q`, `C'R` are concurrent (where `P = BC ∩ B'C'`, `Q = AC ∩ A'C'`,
`R = AB ∩ A'B'`). -/
def ConverseBricardProperty : Prop :=
  ∀ {A B C A' B' C' : P} (h₁ : IsTriangle L A B C) (h₂ : IsTriangle L A' B' C')
    (hA : A ≠ A') (hB : B ≠ B') (hC : C ≠ C')
    (hBC : h₁.sideBC ≠ h₂.sideBC) (hAC : h₁.sideAC ≠ h₂.sideAC) (hAB : h₁.sideAB ≠ h₂.sideAB),
    Collinear L (HasPoints.mkPoint (P := P) (sideBC_ne_mkLine h₁ hA))
      (HasPoints.mkPoint (P := P) (sideAC_ne_mkLine h₁ hB))
      (HasPoints.mkPoint (P := P) (sideAB_ne_mkLine h₁ hC)) →
    Concurrent P (HasLines.mkLine (L := L) (ne_mkPoint_sideBC h₂ hBC))
      (HasLines.mkLine (L := L) (ne_mkPoint_sideAC h₂ hAC))
      (HasLines.mkLine (L := L) (ne_mkPoint_sideAB h₂ hAB))

variable (P L) in
/-- Definitional unfolding of `ConverseBricardProperty`. -/
lemma converseBricardProperty_def : ConverseBricardProperty P L =
    (∀ {A B C A' B' C' : P} (h₁ : IsTriangle L A B C) (h₂ : IsTriangle L A' B' C')
      (hA : A ≠ A') (hB : B ≠ B') (hC : C ≠ C') (hBC : h₁.sideBC ≠ h₂.sideBC)
      (hAC : h₁.sideAC ≠ h₂.sideAC) (hAB : h₁.sideAB ≠ h₂.sideAB),
      Collinear L (HasPoints.mkPoint (P := P) (sideBC_ne_mkLine h₁ hA))
        (HasPoints.mkPoint (P := P) (sideAC_ne_mkLine h₁ hB))
        (HasPoints.mkPoint (P := P) (sideAB_ne_mkLine h₁ hC)) →
      Concurrent P (HasLines.mkLine (L := L) (ne_mkPoint_sideBC h₂ hBC))
        (HasLines.mkLine (L := L) (ne_mkPoint_sideAC h₂ hAC))
        (HasLines.mkLine (L := L) (ne_mkPoint_sideAB h₂ hAB))) := rfl

private lemma iso_bricard_concurrent_iff {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂] [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) {A B C A' B' C' : P₁}
    (h₁ : IsTriangle L₁ A B C) (h₂ : IsTriangle L₁ A' B' C')
    (hBC : h₁.sideBC ≠ h₂.sideBC) (hAC : h₁.sideAC ≠ h₂.sideAC) (hAB : h₁.sideAB ≠ h₂.sideAB)
    (hBC' : ((Iso.isTriangle_iff e).mpr h₁).sideBC ≠ ((Iso.isTriangle_iff e).mpr h₂).sideBC)
    (hAC' : ((Iso.isTriangle_iff e).mpr h₁).sideAC ≠ ((Iso.isTriangle_iff e).mpr h₂).sideAC)
    (hAB' : ((Iso.isTriangle_iff e).mpr h₁).sideAB ≠ ((Iso.isTriangle_iff e).mpr h₂).sideAB) :
    Concurrent P₂
      (HasLines.mkLine (L := L₂) (ne_mkPoint_sideBC ((Iso.isTriangle_iff e).mpr h₂) hBC'))
      (HasLines.mkLine (L := L₂) (ne_mkPoint_sideAC ((Iso.isTriangle_iff e).mpr h₂) hAC'))
      (HasLines.mkLine (L := L₂) (ne_mkPoint_sideAB ((Iso.isTriangle_iff e).mpr h₂) hAB')) ↔
      Concurrent P₁ (HasLines.mkLine (L := L₁) (ne_mkPoint_sideBC h₂ hBC))
        (HasLines.mkLine (L := L₁) (ne_mkPoint_sideAC h₂ hAC))
        (HasLines.mkLine (L := L₁) (ne_mkPoint_sideAB h₂ hAB)) := by
  rw [← (Iso.mkLine_eq e _).trans (mkLine_congr rfl ((Iso.mkPoint_eq e hBC).trans
      (mkPoint_congr (Iso.sideBC_eq e h₁) (Iso.sideBC_eq e h₂) _ hBC'))
      _ (ne_mkPoint_sideBC ((Iso.isTriangle_iff e).mpr h₂) hBC')),
    ← (Iso.mkLine_eq e _).trans (mkLine_congr rfl ((Iso.mkPoint_eq e hAC).trans
      (mkPoint_congr (Iso.sideAC_eq e h₁) (Iso.sideAC_eq e h₂) _ hAC'))
      _ (ne_mkPoint_sideAC ((Iso.isTriangle_iff e).mpr h₂) hAC')),
    ← (Iso.mkLine_eq e _).trans (mkLine_congr rfl ((Iso.mkPoint_eq e hAB).trans
      (mkPoint_congr (Iso.sideAB_eq e h₁) (Iso.sideAB_eq e h₂) _ hAB'))
      _ (ne_mkPoint_sideAB ((Iso.isTriangle_iff e).mpr h₂) hAB')), Iso.concurrent_iff e]

private lemma iso_bricard_collinear_iff {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂] [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) {A B C A' B' C' : P₁} (h₁ : IsTriangle L₁ A B C)
    (hA : A ≠ A') (hB : B ≠ B') (hC : C ≠ C')
    (hA' : e.pointEquiv A ≠ e.pointEquiv A') (hB' : e.pointEquiv B ≠ e.pointEquiv B')
    (hC' : e.pointEquiv C ≠ e.pointEquiv C') :
    Collinear L₂
      (HasPoints.mkPoint (P := P₂) (sideBC_ne_mkLine ((Iso.isTriangle_iff e).mpr h₁) hA'))
      (HasPoints.mkPoint (P := P₂) (sideAC_ne_mkLine ((Iso.isTriangle_iff e).mpr h₁) hB'))
      (HasPoints.mkPoint (P := P₂) (sideAB_ne_mkLine ((Iso.isTriangle_iff e).mpr h₁) hC')) ↔
      Collinear L₁ (HasPoints.mkPoint (P := P₁) (sideBC_ne_mkLine h₁ hA))
        (HasPoints.mkPoint (P := P₁) (sideAC_ne_mkLine h₁ hB))
        (HasPoints.mkPoint (P := P₁) (sideAB_ne_mkLine h₁ hC)) := by
  rw [← (Iso.mkPoint_eq e _).trans (mkPoint_congr (Iso.sideBC_eq e h₁) (Iso.mkLine_eq e hA)
      _ (sideBC_ne_mkLine ((Iso.isTriangle_iff e).mpr h₁) hA')),
    ← (Iso.mkPoint_eq e _).trans (mkPoint_congr (Iso.sideAC_eq e h₁) (Iso.mkLine_eq e hB)
      _ (sideAC_ne_mkLine ((Iso.isTriangle_iff e).mpr h₁) hB')),
    ← (Iso.mkPoint_eq e _).trans (mkPoint_congr (Iso.sideAB_eq e h₁) (Iso.mkLine_eq e hC)
      _ (sideAB_ne_mkLine ((Iso.isTriangle_iff e).mpr h₁) hC')), Iso.collinear_iff e]

private lemma iso_bricard_sides_ne {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂] [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) {A B C A' B' C' : P₂}
    (h₁ : IsTriangle L₂ A B C) (h₂ : IsTriangle L₂ A' B' C')
    (hBC : h₁.sideBC ≠ h₂.sideBC) (hAC : h₁.sideAC ≠ h₂.sideAC) (hAB : h₁.sideAB ≠ h₂.sideAB) :
    ((Iso.isTriangle_iff e.symm).mpr h₁).sideBC ≠ ((Iso.isTriangle_iff e.symm).mpr h₂).sideBC ∧
    ((Iso.isTriangle_iff e.symm).mpr h₁).sideAC ≠ ((Iso.isTriangle_iff e.symm).mpr h₂).sideAC ∧
    ((Iso.isTriangle_iff e.symm).mpr h₁).sideAB ≠ ((Iso.isTriangle_iff e.symm).mpr h₂).sideAB :=
  ⟨by rw [← Iso.sideBC_eq e.symm h₁, ← Iso.sideBC_eq e.symm h₂]
      exact e.symm.lineEquiv.injective.ne hBC,
   by rw [← Iso.sideAC_eq e.symm h₁, ← Iso.sideAC_eq e.symm h₂]
      exact e.symm.lineEquiv.injective.ne hAC,
   by rw [← Iso.sideAB_eq e.symm h₁, ← Iso.sideAB_eq e.symm h₂]
      exact e.symm.lineEquiv.injective.ne hAB⟩

private lemma iso_bricardProperty_fwd {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂] [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) (hBric : BricardProperty P₁ L₁) : BricardProperty P₂ L₂ := by
  intro A B C A' B' C' h₁ h₂ hA hB hC hBC hAC hAB hconc
  obtain ⟨hBC', hAC', hAB'⟩ := iso_bricard_sides_ne e h₁ h₂ hBC hAC hAB
  exact (iso_bricard_collinear_iff e.symm h₁ hA hB hC (e.symm.pointEquiv.injective.ne hA)
    (e.symm.pointEquiv.injective.ne hB) (e.symm.pointEquiv.injective.ne hC)).mp
    (hBric _ _ _ _ _ hBC' hAC' hAB'
      ((iso_bricard_concurrent_iff e.symm h₁ h₂ hBC hAC hAB hBC' hAC' hAB').mpr hconc))

/-- Incidence isomorphisms preserve and reflect `BricardProperty`. -/
lemma Iso.bricardProperty_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) :
    BricardProperty P₁ L₁ ↔ BricardProperty P₂ L₂ :=
  ⟨iso_bricardProperty_fwd e, iso_bricardProperty_fwd e.symm⟩

private lemma iso_converseBricardProperty_fwd {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂] [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) (hCB : ConverseBricardProperty P₁ L₁) :
    ConverseBricardProperty P₂ L₂ := by
  intro A B C A' B' C' h₁ h₂ hA hB hC hBC hAC hAB hcoll
  obtain ⟨hBC', hAC', hAB'⟩ := iso_bricard_sides_ne e h₁ h₂ hBC hAC hAB
  exact (iso_bricard_concurrent_iff e.symm h₁ h₂ hBC hAC hAB hBC' hAC' hAB').mp
    (hCB _ _ _ _ _ hBC' hAC' hAB'
      ((iso_bricard_collinear_iff e.symm h₁ hA hB hC (e.symm.pointEquiv.injective.ne hA)
        (e.symm.pointEquiv.injective.ne hB) (e.symm.pointEquiv.injective.ne hC)).mpr hcoll))

/-- Incidence isomorphisms preserve and reflect `ConverseBricardProperty`. -/
lemma Iso.converseBricardProperty_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) :
    ConverseBricardProperty P₁ L₁ ↔ ConverseBricardProperty P₂ L₂ :=
  ⟨iso_converseBricardProperty_fwd e, iso_converseBricardProperty_fwd e.symm⟩

private lemma dualSides_of_dualTriangle {a b c : Dual L} (ht : IsTriangle (Dual P) a b c) :
    IsTriangle L (Dual.ofDual ht.sideBC) (Dual.ofDual ht.sideAC) (Dual.ofDual ht.sideAB) := by
  rintro ⟨l, h1, h2, h3⟩
  have heq : Dual.toDual l = c := PartialLinear.eq_of_ne_line (P := Dual L) (L := Dual P)
    (IsTriangle.sideAC_ne_sideBC ht) (Dual.ofDual_mem.mp h2) ht.mem_sideAC_right
    (Dual.ofDual_mem.mp h1) ht.mem_sideBC_right
  have hl3 : Dual.toDual l ∈ ht.sideAB := Dual.ofDual_mem.mp h3
  rw [heq] at hl3; exact ht.not_mem_sideAB hl3

private lemma dualSides_of_dualTriangle_eqs {a b c : Dual L} (ht : IsTriangle (Dual P) a b c) :
    let h := dualSides_of_dualTriangle ht
    h.sideBC = Dual.ofDual a ∧ h.sideAC = Dual.ofDual b ∧ h.sideAB = Dual.ofDual c :=
  ⟨(dualSides_of_dualTriangle ht).sideBC_eq_iff.mpr
      ⟨Dual.ofDual_mem.mp ht.mem_sideAC_left, Dual.ofDual_mem.mp ht.mem_sideAB_left⟩,
   (dualSides_of_dualTriangle ht).sideAC_eq_iff.mpr
      ⟨Dual.ofDual_mem.mp ht.mem_sideBC_left, Dual.ofDual_mem.mp ht.mem_sideAB_right⟩,
   (dualSides_of_dualTriangle ht).sideAB_eq_iff.mpr
      ⟨Dual.ofDual_mem.mp ht.mem_sideBC_right, Dual.ofDual_mem.mp ht.mem_sideAC_right⟩⟩

end BricardAndDuality

private lemma dual_mkPoint_eq_mkLine {P : Type*} (L : Type*) [Membership P L] [ProjectivePlane P L]
    {x y : Dual P} {u v : P} (hxy : x ≠ y) (huv : u ≠ v) (hx : Dual.ofDual x = u)
    (hy : Dual.ofDual y = v) : Dual.ofDual (HasPoints.mkPoint (P := Dual L) (L := Dual P) hxy) =
      HasLines.mkLine (L := L) huv := by
  symm; rw [mkLine_eq_iff]; have hax := HasPoints.mkPoint_ax (P := Dual L) (L := Dual P) hxy
  exact ⟨Dual.mem_toDual.mp (hx ▸ Dual.toDual_ofDual _ ▸ hax.1),
    Dual.mem_toDual.mp (hy ▸ Dual.toDual_ofDual _ ▸ hax.2)⟩

private lemma dual_mkLine_eq_mkPoint (P : Type*) {L : Type*} [Membership P L] [ProjectivePlane P L]
    {x y : Dual L} {l m : L} (hxy : x ≠ y) (hlm : l ≠ m) (hx : Dual.ofDual x = l)
    (hy : Dual.ofDual y = m) : Dual.ofDual (HasLines.mkLine (P := Dual L) (L := Dual P) hxy) =
      HasPoints.mkPoint (P := P) hlm := by
  symm; rw [mkPoint_eq_iff]; have hax := HasLines.mkLine_ax (P := Dual L) (L := Dual P) hxy
  exact ⟨hx ▸ Dual.ofDual_mem.mp hax.1, hy ▸ Dual.ofDual_mem.mp hax.2⟩

/-- **Duality between the Bricard property and its converse**: a projective plane `(P, L)`
satisfies the converse Bricard property if and only if its dual projective plane
`(Dual L, Dual P)` satisfies the Bricard property. -/
theorem bricardProperty_dual_iff_converseBricardProperty (P L : Type*) [Membership P L]
    [ProjectivePlane P L] :
    BricardProperty (Configuration.Dual L) (Configuration.Dual P) ↔
      ConverseBricardProperty P L := by
  constructor
  · intro hBD A B C A' B' C' h₁ h₂ hA hB hC hBC hAC hAB hcoll
    set ht₁ := h₂.dualSides; set ht₂ := h₁.dualSides
    have ha : Dual.toDual h₂.sideBC ≠ Dual.toDual h₁.sideBC := Dual.toDual.injective.ne hBC.symm
    have hb : Dual.toDual h₂.sideAC ≠ Dual.toDual h₁.sideAC := Dual.toDual.injective.ne hAC.symm
    have hc : Dual.toDual h₂.sideAB ≠ Dual.toDual h₁.sideAB := Dual.toDual.injective.ne hAB.symm
    have hBC' : ht₁.sideBC ≠ ht₂.sideBC := fun heq ↦ hA
      (h₁.dualSides_sideBC.symm.trans ((congrArg Dual.ofDual heq).symm.trans h₂.dualSides_sideBC))
    have hAC' : ht₁.sideAC ≠ ht₂.sideAC := fun heq ↦ hB
      (h₁.dualSides_sideAC.symm.trans ((congrArg Dual.ofDual heq).symm.trans h₂.dualSides_sideAC))
    have hAB' : ht₁.sideAB ≠ ht₂.sideAB := fun heq ↦ hC
      (h₁.dualSides_sideAB.symm.trans ((congrArg Dual.ofDual heq).symm.trans h₂.dualSides_sideAB))
    have hcol_dual := hBD ht₁ ht₂ ha hb hc hBC' hAC' hAB' (by
      obtain ⟨l, hl1, hl2, hl3⟩ := hcoll
      refine ⟨Dual.toDual l, ?_, ?_, ?_⟩
      · exact Dual.ofDual_mem.mp ((dual_mkLine_eq_mkPoint P (ne_mkPoint_sideBC ht₂ hBC')
          (sideBC_ne_mkLine h₁ hA) rfl ((dual_mkPoint_eq_mkLine L hBC' hA.symm
            h₂.dualSides_sideBC h₁.dualSides_sideBC).trans (mkLine_symm hA))).symm ▸ hl1)
      · exact Dual.ofDual_mem.mp ((dual_mkLine_eq_mkPoint P (ne_mkPoint_sideAC ht₂ hAC')
          (sideAC_ne_mkLine h₁ hB) rfl ((dual_mkPoint_eq_mkLine L hAC' hB.symm
            h₂.dualSides_sideAC h₁.dualSides_sideAC).trans (mkLine_symm hB))).symm ▸ hl2)
      · exact Dual.ofDual_mem.mp ((dual_mkLine_eq_mkPoint P (ne_mkPoint_sideAB ht₂ hAB')
          (sideAB_ne_mkLine h₁ hC) rfl ((dual_mkPoint_eq_mkLine L hAB' hC.symm
            h₂.dualSides_sideAB h₁.dualSides_sideAB).trans (mkLine_symm hC))).symm ▸ hl3))
    rwa [collinear_dual_iff_concurrent,
      dual_mkPoint_eq_mkLine L (sideBC_ne_mkLine ht₁ ha) (ne_mkPoint_sideBC h₂ hBC)
        h₂.dualSides_sideBC ((dual_mkLine_eq_mkPoint P ha hBC.symm rfl rfl).trans
          (mkPoint_symm hBC)),
      dual_mkPoint_eq_mkLine L (sideAC_ne_mkLine ht₁ hb) (ne_mkPoint_sideAC h₂ hAC)
        h₂.dualSides_sideAC ((dual_mkLine_eq_mkPoint P hb hAC.symm rfl rfl).trans
          (mkPoint_symm hAC)),
      dual_mkPoint_eq_mkLine L (sideAB_ne_mkLine ht₁ hc) (ne_mkPoint_sideAB h₂ hAB)
        h₂.dualSides_sideAB ((dual_mkLine_eq_mkPoint P hc hAB.symm rfl rfl).trans
          (mkPoint_symm hAB))] at hcol_dual
  · intro hCB a b c a' b' c' ht₁ ht₂ ha hb hc hbc hac hab hconc
    have h₁ := dualSides_of_dualTriangle ht₂; have h₂ := dualSides_of_dualTriangle ht₁
    obtain ⟨hs1_bc, hs1_ac, hs1_ab⟩ := dualSides_of_dualTriangle_eqs ht₂
    obtain ⟨hs2_bc, hs2_ac, hs2_ab⟩ := dualSides_of_dualTriangle_eqs ht₁
    have hA : Dual.ofDual ht₂.sideBC ≠ Dual.ofDual ht₁.sideBC := Dual.ofDual.injective.ne hbc.symm
    have hB : Dual.ofDual ht₂.sideAC ≠ Dual.ofDual ht₁.sideAC := Dual.ofDual.injective.ne hac.symm
    have hC : Dual.ofDual ht₂.sideAB ≠ Dual.ofDual ht₁.sideAB := Dual.ofDual.injective.ne hab.symm
    have hBC : h₁.sideBC ≠ h₂.sideBC := hs1_bc ▸ hs2_bc ▸ Dual.ofDual.injective.ne ha.symm
    have hAC : h₁.sideAC ≠ h₂.sideAC := hs1_ac ▸ hs2_ac ▸ Dual.ofDual.injective.ne hb.symm
    have hAB : h₁.sideAB ≠ h₂.sideAB := hs1_ab ▸ hs2_ab ▸ Dual.ofDual.injective.ne hc.symm
    have hconc_primal := hCB h₁ h₂ hA hB hC hBC hAC hAB (by
      obtain ⟨l, hl1, hl2, hl3⟩ := hconc; refine ⟨Dual.ofDual l, ?_, ?_, ?_⟩
      · rw [← dual_mkLine_eq_mkPoint P (ne_mkPoint_sideBC ht₂ hbc) (sideBC_ne_mkLine h₁ hA)
          hs1_bc.symm ((dual_mkPoint_eq_mkLine L hbc hA.symm rfl rfl).trans (mkLine_symm hA))]
        exact Dual.ofDual_mem.mpr hl1
      · rw [← dual_mkLine_eq_mkPoint P (ne_mkPoint_sideAC ht₂ hac) (sideAC_ne_mkLine h₁ hB)
          hs1_ac.symm ((dual_mkPoint_eq_mkLine L hac hB.symm rfl rfl).trans (mkLine_symm hB))]
        exact Dual.ofDual_mem.mpr hl2
      · rw [← dual_mkLine_eq_mkPoint P (ne_mkPoint_sideAB ht₂ hab) (sideAB_ne_mkLine h₁ hC)
          hs1_ab.symm ((dual_mkPoint_eq_mkLine L hab hC.symm rfl rfl).trans (mkLine_symm hC))]
        exact Dual.ofDual_mem.mpr hl3)
    rw [collinear_dual_iff_concurrent,
      dual_mkPoint_eq_mkLine L (sideBC_ne_mkLine ht₁ ha) (ne_mkPoint_sideBC h₂ hBC)
        rfl ((dual_mkLine_eq_mkPoint P ha hBC.symm hs2_bc.symm hs1_bc.symm).trans
          (mkPoint_symm hBC)),
      dual_mkPoint_eq_mkLine L (sideAC_ne_mkLine ht₁ hb) (ne_mkPoint_sideAC h₂ hAC)
        rfl ((dual_mkLine_eq_mkPoint P hb hAC.symm hs2_ac.symm hs1_ac.symm).trans
          (mkPoint_symm hAC)),
      dual_mkPoint_eq_mkLine L (sideAB_ne_mkLine ht₁ hc) (ne_mkPoint_sideAB h₂ hAB)
        rfl ((dual_mkLine_eq_mkPoint P hc hAB.symm hs2_ab.symm hs1_ab.symm).trans
          (mkPoint_symm hAB))]
    exact hconc_primal

section Witnesses

private lemma tri7 (a b c : ZMod 7) (h : ¬ ∃ l : FanoCyclicLine, a ∈ l ∧ b ∈ l ∧ c ∈ l) :
    IsTriangle FanoCyclicLine a b c := h

private lemma tri13 (a b c : ZMod 13)
    (h : ¬ ∃ l : CyclicLine 13 {0, 1, 3, 9}, a ∈ l ∧ b ∈ l ∧ c ∈ l) :
    IsTriangle (CyclicLine 13 {0, 1, 3, 9}) a b c := h

/-- The cyclic Fano plane `(ZMod 7, FanoCyclicLine)` satisfies `(P1)`–`(P3)`. -/
theorem isProjectivePlaneAxioms_fanoCyclic : IsProjectivePlaneAxioms (ZMod 7) FanoCyclicLine :=
  isProjectivePlaneAxioms_iff_nonempty_projectivePlane.mpr ⟨instProjectivePlaneFanoCyclic⟩

/-- Non-vacuity witness for `LittleDesarguesProperty` on `(ZMod 7, FanoCyclicLine)`: triangles
`(0, 1, 2)` and `(1, 5, 4)` with center `1` and axis `⟨1⟩`. -/
theorem littleDesargues_witness_fanoCyclic :
    ∃ (hp : ProjectivePlane (ZMod 7) FanoCyclicLine), let _ := hp
      ∃ (h₁ : IsTriangle FanoCyclicLine (0 : ZMod 7) 1 2)
        (h₂ : IsTriangle FanoCyclicLine (1 : ZMod 7) 5 4)
        (hAB : h₁.sideAB ≠ h₂.sideAB) (hAC : h₁.sideAC ≠ h₂.sideAC)
        (hRQ : HasPoints.mkPoint (P := ZMod 7) hAB ≠ HasPoints.mkPoint (P := ZMod 7) hAC),
        CentrallyPerspectiveFrom (ZMod 7) FanoCyclicLine h₁ h₂ 1 ∧
        (1 : ZMod 7) ∈ HasLines.mkLine (L := FanoCyclicLine) hRQ ∧
        ∃ l : FanoCyclicLine, AxiallyPerspectiveFrom (ZMod 7) FanoCyclicLine h₁ h₂ l := by
  refine ⟨instProjectivePlaneFanoCyclic, ?_⟩
  have h₁ := tri7 0 1 2 (by decide); have h₂ := tri7 1 5 4 (by decide)
  have hs1 := (h₁.sideAB_eq_iff (l := ⟨0⟩)).mpr (by decide)
  have hs2 := (h₂.sideAB_eq_iff (l := ⟨5⟩)).mpr (by decide)
  have hs3 := (h₁.sideAC_eq_iff (l := ⟨6⟩)).mpr (by decide)
  have hs4 := (h₂.sideAC_eq_iff (l := ⟨1⟩)).mpr (by decide)
  have hAB : h₁.sideAB ≠ h₂.sideAB := by rw [hs1, hs2]; decide
  have hAC : h₁.sideAC ≠ h₂.sideAC := by rw [hs3, hs4]; decide
  have hR : HasPoints.mkPoint (P := ZMod 7) hAB = 1 := by rw [mkPoint_eq_iff, hs1, hs2]; decide
  have hQ : HasPoints.mkPoint (P := ZMod 7) hAC = 2 := by rw [mkPoint_eq_iff, hs3, hs4]; decide
  have hRQ : HasPoints.mkPoint (P := ZMod 7) hAB ≠ HasPoints.mkPoint (P := ZMod 7) hAC := by
    rw [hR, hQ]; decide
  have hlRQ : HasLines.mkLine (L := FanoCyclicLine) hRQ = ⟨1⟩ := by
    rw [mkLine_eq_iff, hR, hQ]; decide
  refine ⟨h₁, h₂, hAB, hAC, hRQ, ⟨⟨⟨0⟩, by decide⟩, ⟨⟨5⟩, by decide⟩, ⟨⟨1⟩, by decide⟩⟩,
    by rw [hlRQ]; decide, ⟨⟨1⟩, ⟨1, hs1 ▸ by decide, hs2 ▸ by decide, by decide⟩,
      ⟨2, hs3 ▸ by decide, hs4 ▸ by decide, by decide⟩,
      ⟨4, (h₁.sideBC_eq_iff (l := ⟨1⟩)).mpr (by decide) ▸ by decide,
        (h₂.sideBC_eq_iff (l := ⟨4⟩)).mpr (by decide) ▸ by decide, by decide⟩⟩⟩

/-- Non-vacuity witness for `BricardProperty` and `ConverseBricardProperty` on
`(ZMod 7, FanoCyclicLine)`: vertex-disjoint triangles `(0, 1, 2)` and `(4, 5, 3)`. -/
theorem bricard_and_converseBricard_witness_fanoCyclic :
    ∃ (hp : ProjectivePlane (ZMod 7) FanoCyclicLine), let _ := hp
      ∃ (h₁ : IsTriangle FanoCyclicLine (0 : ZMod 7) 1 2)
        (h₂ : IsTriangle FanoCyclicLine (4 : ZMod 7) 5 3)
        (hA : (0 : ZMod 7) ≠ 4) (hB : (1 : ZMod 7) ≠ 5) (hC : (2 : ZMod 7) ≠ 3)
        (hBC : h₁.sideBC ≠ h₂.sideBC) (hAC : h₁.sideAC ≠ h₂.sideAC) (hAB : h₁.sideAB ≠ h₂.sideAB),
        Concurrent (ZMod 7) (HasLines.mkLine (L := FanoCyclicLine) (ne_mkPoint_sideBC h₂ hBC))
          (HasLines.mkLine (L := FanoCyclicLine) (ne_mkPoint_sideAC h₂ hAC))
          (HasLines.mkLine (L := FanoCyclicLine) (ne_mkPoint_sideAB h₂ hAB)) ∧
        Collinear FanoCyclicLine (HasPoints.mkPoint (P := ZMod 7) (sideBC_ne_mkLine h₁ hA))
          (HasPoints.mkPoint (P := ZMod 7) (sideAC_ne_mkLine h₁ hB))
          (HasPoints.mkPoint (P := ZMod 7) (sideAB_ne_mkLine h₁ hC)) := by
  refine ⟨instProjectivePlaneFanoCyclic, ?_⟩
  have h₁ := tri7 0 1 2 (by decide); have h₂ := tri7 4 5 3 (by decide)
  have hs1 := (h₁.sideBC_eq_iff (l := ⟨1⟩)).mpr (by decide)
  have hs2 := (h₂.sideBC_eq_iff (l := ⟨2⟩)).mpr (by decide)
  have hs3 := (h₁.sideAC_eq_iff (l := ⟨6⟩)).mpr (by decide)
  have hs4 := (h₂.sideAC_eq_iff (l := ⟨3⟩)).mpr (by decide)
  have hs5 := (h₁.sideAB_eq_iff (l := ⟨0⟩)).mpr (by decide)
  have hs6 := (h₂.sideAB_eq_iff (l := ⟨4⟩)).mpr (by decide)
  have hBC : h₁.sideBC ≠ h₂.sideBC := by rw [hs1, hs2]; decide
  have hAC : h₁.sideAC ≠ h₂.sideAC := by rw [hs3, hs4]; decide
  have hAB : h₁.sideAB ≠ h₂.sideAB := by rw [hs5, hs6]; decide
  have hP : HasPoints.mkPoint (P := ZMod 7) hBC = 2 := by rw [mkPoint_eq_iff, hs1, hs2]; decide
  have hQ : HasPoints.mkPoint (P := ZMod 7) hAC = 6 := by rw [mkPoint_eq_iff, hs3, hs4]; decide
  have hR : HasPoints.mkPoint (P := ZMod 7) hAB = 0 := by rw [mkPoint_eq_iff, hs5, hs6]; decide
  have hA : (0 : ZMod 7) ≠ 4 := by decide
  have hB : (1 : ZMod 7) ≠ 5 := by decide
  have hC : (2 : ZMod 7) ≠ 3 := by decide
  have hD : HasPoints.mkPoint (P := ZMod 7) (sideBC_ne_mkLine h₁ hA) = 4 := by
    rw [mkPoint_eq_iff, hs1, (mkLine_eq_iff (l := ⟨4⟩) hA).mpr (by decide)]; decide
  have hE : HasPoints.mkPoint (P := ZMod 7) (sideAC_ne_mkLine h₁ hB) = 6 := by
    rw [mkPoint_eq_iff, hs3, (mkLine_eq_iff (l := ⟨5⟩) hB).mpr (by decide)]; decide
  have hF : HasPoints.mkPoint (P := ZMod 7) (sideAB_ne_mkLine h₁ hC) = 3 := by
    rw [mkPoint_eq_iff, hs5, (mkLine_eq_iff (l := ⟨2⟩) hC).mpr (by decide)]; decide
  have hm1 : HasLines.mkLine (L := FanoCyclicLine) (ne_mkPoint_sideBC h₂ hBC) = ⟨1⟩ := by
    rw [mkLine_eq_iff, hP]; decide
  have hm2 : HasLines.mkLine (L := FanoCyclicLine) (ne_mkPoint_sideAC h₂ hAC) = ⟨5⟩ := by
    rw [mkLine_eq_iff, hQ]; decide
  have hm3 : HasLines.mkLine (L := FanoCyclicLine) (ne_mkPoint_sideAB h₂ hAB) = ⟨0⟩ := by
    rw [mkLine_eq_iff, hR]; decide
  exact ⟨h₁, h₂, hA, hB, hC, hBC, hAC, hAB, by rw [hm1, hm2, hm3]; exact ⟨1, by decide⟩,
    by rw [hD, hE, hF]; exact ⟨⟨3⟩, by decide⟩⟩

/-- `(ZMod 7, FanoCyclicLine)` fails `FanoProperty` on quadrangle `(0, 1, 2, 5)`, whereas
`(ZMod 13, CyclicLine 13 {0, 1, 3, 9})` has non-collinear diagonal points `3, 8, 4`. -/
theorem fanoProperty_fanoCyclic_vs_baerThirteen :
    (∃ (hp : ProjectivePlane (ZMod 7) FanoCyclicLine),
      ¬ @FanoProperty (ZMod 7) FanoCyclicLine _ hp) ∧
    (∃ (hp : ProjectivePlane (ZMod 13) (CyclicLine 13 ({0, 1, 3, 9} : Finset (ZMod 13)))),
      let _ := hp
      ∃ (hABC : IsTriangle (CyclicLine 13 {0, 1, 3, 9}) (0 : ZMod 13) 1 2)
        (hABD : IsTriangle (CyclicLine 13 {0, 1, 3, 9}) (0 : ZMod 13) 1 5)
        (hACD : IsTriangle (CyclicLine 13 {0, 1, 3, 9}) (0 : ZMod 13) 2 5)
        (_hBCD : IsTriangle (CyclicLine 13 {0, 1, 3, 9}) (1 : ZMod 13) 2 5),
        ¬ Collinear (CyclicLine 13 {0, 1, 3, 9})
          (HasPoints.mkPoint (P := ZMod 13) (quadSideAB_ne_CD hABC hACD))
          (HasPoints.mkPoint (P := ZMod 13) (quadSideAC_ne_BD hABC hABD))
          (HasPoints.mkPoint (P := ZMod 13) (quadSideAD_ne_BC hABC hABD))) := by
  constructor
  · refine ⟨instProjectivePlaneFanoCyclic, fun hF ↦ ?_⟩
    have hABC := tri7 0 1 2 (by decide); have hABD := tri7 0 1 5 (by decide)
    have hACD := tri7 0 2 5 (by decide); have hBCD := tri7 1 2 5 (by decide)
    have h1 : HasPoints.mkPoint (P := ZMod 7) (quadSideAB_ne_CD hABC hACD) = 3 := by
      rw [mkPoint_eq_iff, (hABC.sideAB_eq_iff (l := ⟨0⟩)).mpr (by decide),
        (hACD.sideBC_eq_iff (l := ⟨2⟩)).mpr (by decide)]; decide
    have h2 : HasPoints.mkPoint (P := ZMod 7) (quadSideAC_ne_BD hABC hABD) = 6 := by
      rw [mkPoint_eq_iff, (hABC.sideAC_eq_iff (l := ⟨6⟩)).mpr (by decide),
        (hABD.sideBC_eq_iff (l := ⟨5⟩)).mpr (by decide)]; decide
    have h3 : HasPoints.mkPoint (P := ZMod 7) (quadSideAD_ne_BC hABC hABD) = 4 := by
      rw [mkPoint_eq_iff, (hABD.sideAC_eq_iff (l := ⟨4⟩)).mpr (by decide),
        (hABC.sideBC_eq_iff (l := ⟨1⟩)).mpr (by decide)]; decide
    exact hF hABC hABD hACD hBCD (by rw [h1, h2, h3]; exact ⟨⟨3⟩, by decide⟩)
  · let hp : ProjectivePlane (ZMod 13) (CyclicLine 13 ({0, 1, 3, 9} : Finset (ZMod 13))) := by
      rw [← baerThirteenDiffSet_def]; exact instProjectivePlaneBaerThirteen
    refine ⟨hp, ?_⟩
    have hABC := tri13 0 1 2 (by decide); have hABD := tri13 0 1 5 (by decide)
    have hACD := tri13 0 2 5 (by decide); have hBCD := tri13 1 2 5 (by decide)
    have h1 := (mkPoint_eq_iff (quadSideAB_ne_CD hABC hACD) (p := (3 : ZMod 13))).mpr
      ⟨((hABC.sideAB_eq_iff (l := ⟨0⟩)).mpr (by decide)) ▸ by decide,
       ((hACD.sideBC_eq_iff (l := ⟨2⟩)).mpr (by decide)) ▸ by decide⟩
    have h2 := (mkPoint_eq_iff (quadSideAC_ne_BD hABC hABD) (p := (8 : ZMod 13))).mpr
      ⟨((hABC.sideAC_eq_iff (l := ⟨12⟩)).mpr (by decide)) ▸ by decide,
       ((hABD.sideBC_eq_iff (l := ⟨5⟩)).mpr (by decide)) ▸ by decide⟩
    have h3 := (mkPoint_eq_iff (quadSideAD_ne_BC hABC hABD) (p := (4 : ZMod 13))).mpr
      ⟨((hABD.sideAC_eq_iff (l := ⟨4⟩)).mpr (by decide)) ▸ by decide,
       ((hABC.sideBC_eq_iff (l := ⟨1⟩)).mpr (by decide)) ▸ by decide⟩
    exact ⟨hABC, hABD, hACD, hBCD, by rw [h1, h2, h3, collinear_iff]; decide⟩

end Witnesses

end Papers.arxiv_2311_17209

end
