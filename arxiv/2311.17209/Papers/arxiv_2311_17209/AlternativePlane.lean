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
public import PaperLib.Algebra.NonAssociative.Alternative
public import PaperLib.Algebra.NonAssociative.Division
public import Papers.arxiv_2311_17209.IncidenceProperties

/-!
# Alternative Division Rings and the Moufang Plane $\mathbb{P}^2(R)$

This module formalizes Section 2 of Zoltán Szilasi's *"A note on the converse Bricard property of
projective planes"* (`arXiv:2311.17209`), proving under standard Lean axioms that alternative
division rings satisfy the inverse property directly from the alternative and Moufang identities,
and that the projective plane $\mathbb{P}^2(R)$ over any alternative division ring $R$ is a Moufang
plane.

## Main declarations

- `IsLoopAxioms`, `IsAlternativeDivisionRingAxioms`, `nonAssocRingOfAxioms`,
  `isAlternativeDivisionRingAxioms_iff`: equivalence between the classical loop-based axioms for
  an alternative division ring and `[NonAssocRing R] [NonAssocRing.IsDivisionRing R]
  [IsAlternative R]`.
- `altInv`, `altInv_mul_cancel`, `mul_altInv_cancel`, `altInv_mul_cancel_left`,
  `mul_altInv_cancel_left`, `mul_altInv_cancel_right`, `altInv_mul_cancel_right`: two-sided
  inverses and the inverse property in any alternative division ring, proved directly from the
  Moufang identities and cancellation.
- `ProjPoint`, `ProjLine`, `ProjMem`, `instProjectivePlaneProjPoint`: homogeneous coordinate
  construction of the projective plane $\mathbb{P}^2(R)$ over an alternative division ring `R`.
- `translation`, `shear`, `swapXZ`, `swapXY`, `exists_collineation_infVert_lineInf`: explicit
  collineations acting transitively on incident point-line pairs `(O, m)`.
- `littleDesarguesProperty_projPlane`, `isMoufangPlane_projPlane`, `d9Property_projPlane`,
  `isMoufangPlane_projPlane_rat`: $\mathbb{P}^2(R)$ satisfies `(D10)` and `(D9)` and is a Moufang
  plane, illustrated on `ℚ`.

## Source correspondence

- Section 2 (`bricard.tex`, lines 97–129):
  `IsLoopAxioms`, `IsAlternativeDivisionRingAxioms`, `altInv`, `altInv_mul_cancel_left`,
  `mul_altInv_cancel_left`, `mul_altInv_cancel_right`, `altInv_mul_cancel_right`, `ProjPoint`,
  `ProjLine`, `instProjectivePlaneProjPoint`, `littleDesarguesProperty_projPlane`,
  `isMoufangPlane_projPlane`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_17209

open Configuration

/-! ### 1. Alternative division ring axioms and the inverse property -/

section Axioms

/-- Loop axioms on a unital magma `(α, *, 1)`: two-sided identity `1` and unique left and right
division. -/
structure IsLoopAxioms (α : Type*) [Mul α] [One α] : Prop where
  /-- Left identity law `1 * x = x`. -/
  one_mul : ∀ x : α, 1 * x = x
  /-- Right identity law `x * 1 = x`. -/
  mul_one : ∀ x : α, x * 1 = x
  /-- Unique solvability of `a * x = b`. -/
  existsUnique_mul_left : ∀ a b : α, ∃! x : α, a * x = b
  /-- Unique solvability of `x * a = b`. -/
  existsUnique_mul_right : ∀ a b : α, ∃! x : α, x * a = b

/-- Explicit characterization of `IsLoopAxioms`. -/
lemma isLoopAxioms_iff (α : Type*) [Mul α] [One α] : IsLoopAxioms α ↔
    (∀ x : α, 1 * x = x) ∧ (∀ x : α, x * 1 = x) ∧
    (∀ a b : α, ∃! x : α, a * x = b) ∧ (∀ a b : α, ∃! x : α, x * a = b) :=
  ⟨fun h ↦ ⟨h.one_mul, h.mul_one, h.existsUnique_mul_left, h.existsUnique_mul_right⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Classical axioms for an alternative division ring `(R, +, *, 0, 1)`: zero absorption,
`(R \ {0}, *)` forms a loop with identity `1 ≠ 0`, left and right distributivity, and left and
right alternativity. -/
structure IsAlternativeDivisionRingAxioms (R : Type*) [AddCommGroup R] [Mul R] [One R] : Prop where
  /-- Right zero absorption `a * 0 = 0`. -/
  mul_zero : ∀ a : R, a * 0 = 0
  /-- Left zero absorption `0 * a = 0`. -/
  zero_mul : ∀ a : R, 0 * a = 0
  /-- Multiplicative identity is nonzero. -/
  one_ne_zero : (1 : R) ≠ 0
  /-- Product of nonzero elements is nonzero (closure of `R \ {0}` under `*`). -/
  mul_ne_zero : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → a * b ≠ 0
  /-- The nonzero elements `(R \ {0}, *, 1)` form a loop. -/
  loop_nonzero : @IsLoopAxioms {x : R // x ≠ 0}
    ⟨fun x y ↦ ⟨x.1 * y.1, mul_ne_zero x.2 y.2⟩⟩ ⟨⟨1, one_ne_zero⟩⟩
  /-- Left distributivity `a * (b + c) = a * b + a * c`. -/
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  /-- Right distributivity `(a + b) * c = a * c + b * c`. -/
  right_distrib : ∀ a b c : R, (a + b) * c = a * c + b * c
  /-- Left alternativity `(a * a) * b = a * (a * b)`. -/
  left_alt : ∀ a b : R, a * a * b = a * (a * b)
  /-- Right alternativity `(a * b) * b = a * (b * b)`. -/
  right_alt : ∀ a b : R, a * b * b = a * (b * b)

private lemma axioms_bijective_mul_left {R : Type*} [AddCommGroup R] [Mul R] [One R]
    (h : IsAlternativeDivisionRingAxioms R) {a : R} (ha : a ≠ 0) :
    Function.Bijective (a * ·) := by
  refine ⟨fun x y hxy ↦ ?_, fun b ↦ ?_⟩
  · dsimp only at hxy
    have hsub : a * (x - y) = 0 := by
      rw [sub_eq_add_neg, h.left_distrib]
      have hneg : a * (-y) = -(a * y) := eq_neg_of_add_eq_zero_left <| by
        rw [← h.left_distrib, neg_add_cancel, h.mul_zero]
      rw [hneg, hxy, add_neg_cancel]
    by_contra hne
    exact h.mul_ne_zero ha (sub_ne_zero.mpr hne) hsub
  · by_cases hb : b = 0
    · exact ⟨0, by dsimp only; rw [hb, h.mul_zero]⟩
    · obtain ⟨x, hx, -⟩ := @IsLoopAxioms.existsUnique_mul_left {x : R // x ≠ 0}
        ⟨fun u v ↦ ⟨u.1 * v.1, h.mul_ne_zero u.2 v.2⟩⟩ ⟨⟨1, h.one_ne_zero⟩⟩
        h.loop_nonzero ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨x.1, congrArg Subtype.val hx⟩

private lemma axioms_bijective_mul_right {R : Type*} [AddCommGroup R] [Mul R] [One R]
    (h : IsAlternativeDivisionRingAxioms R) {a : R} (ha : a ≠ 0) :
    Function.Bijective (· * a) := by
  refine ⟨fun x y hxy ↦ ?_, fun b ↦ ?_⟩
  · dsimp only at hxy
    have hsub : (x - y) * a = 0 := by
      rw [sub_eq_add_neg, h.right_distrib]
      have hneg : (-y) * a = -(y * a) := eq_neg_of_add_eq_zero_left <| by
        rw [← h.right_distrib, neg_add_cancel, h.zero_mul]
      rw [hneg, hxy, add_neg_cancel]
    by_contra hne
    exact h.mul_ne_zero (sub_ne_zero.mpr hne) ha hsub
  · by_cases hb : b = 0
    · exact ⟨0, by dsimp only; rw [hb, h.zero_mul]⟩
    · obtain ⟨x, hx, -⟩ := @IsLoopAxioms.existsUnique_mul_right {x : R // x ≠ 0}
        ⟨fun u v ↦ ⟨u.1 * v.1, h.mul_ne_zero u.2 v.2⟩⟩ ⟨⟨1, h.one_ne_zero⟩⟩
        h.loop_nonzero ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨x.1, congrArg Subtype.val hx⟩

/-- Construct a `NonAssocRing R` instance from `IsAlternativeDivisionRingAxioms R`. -/
@[instance_reducible]
def nonAssocRingOfAxioms (R : Type*) [AddCommGroup R] [Mul R] [One R]
    (h : IsAlternativeDivisionRingAxioms R) : NonAssocRing R where
  __ := (inferInstance : AddCommGroup R)
  mul := (· * ·)
  one := 1
  left_distrib := h.left_distrib
  right_distrib := h.right_distrib
  zero_mul := h.zero_mul
  mul_zero := h.mul_zero
  one_mul x := by
    by_cases hx : x = 0
    · rw [hx, h.mul_zero]
    · exact congrArg Subtype.val <| @IsLoopAxioms.one_mul {x : R // x ≠ 0}
        ⟨fun u v ↦ ⟨u.1 * v.1, h.mul_ne_zero u.2 v.2⟩⟩ ⟨⟨1, h.one_ne_zero⟩⟩
        h.loop_nonzero ⟨x, hx⟩
  mul_one x := by
    by_cases hx : x = 0
    · rw [hx, h.zero_mul]
    · exact congrArg Subtype.val <| @IsLoopAxioms.mul_one {x : R // x ≠ 0}
        ⟨fun u v ↦ ⟨u.1 * v.1, h.mul_ne_zero u.2 v.2⟩⟩ ⟨⟨1, h.one_ne_zero⟩⟩
        h.loop_nonzero ⟨x, hx⟩

/-- An alternative division ring from `IsAlternativeDivisionRingAxioms R` satisfies
`NonAssocRing.IsDivisionRing`. -/
theorem isDivisionRing_of_axioms (R : Type*) [AddCommGroup R] [Mul R] [One R]
    (h : IsAlternativeDivisionRingAxioms R) :
    @NonAssocRing.IsDivisionRing R (nonAssocRingOfAxioms R h).toNonUnitalNonAssocRing := by
  let instRing : NonAssocRing R := nonAssocRingOfAxioms R h
  have hnt : Nontrivial R := ⟨⟨1, 0, h.one_ne_zero⟩⟩
  rw [@NonAssocRing.isDivisionRing_iff R instRing.toNonUnitalNonAssocRing,
    @NonAssocRing.isLeftDivisionRing_iff R instRing.toNonUnitalNonAssocRing,
    @NonAssocRing.isRightDivisionRing_iff R instRing.toNonUnitalNonAssocRing]
  exact ⟨⟨hnt, fun _ ha ↦ axioms_bijective_mul_left h ha⟩,
    ⟨hnt, fun _ ha ↦ axioms_bijective_mul_right h ha⟩⟩

/-- An alternative division ring from `IsAlternativeDivisionRingAxioms R` satisfies
`IsAlternative`. -/
theorem isAlternative_of_axioms (R : Type*) [AddCommGroup R] [Mul R] [One R]
    (h : IsAlternativeDivisionRingAxioms R) : IsAlternative R where
  left_alt := h.left_alt
  right_alt := h.right_alt

/-- Over any `NonAssocRing R`, the loop-based axioms `IsAlternativeDivisionRingAxioms R` are
equivalent to `NonAssocRing.IsDivisionRing R ∧ IsAlternative R`. -/
theorem isAlternativeDivisionRingAxioms_iff (R : Type*) [NonAssocRing R] :
    IsAlternativeDivisionRingAxioms R ↔ NonAssocRing.IsDivisionRing R ∧ IsAlternative R := by
  constructor
  · intro h
    refine ⟨?_, isAlternative_of_axioms R h⟩
    rw [NonAssocRing.isDivisionRing_iff, NonAssocRing.isLeftDivisionRing_iff,
      NonAssocRing.isRightDivisionRing_iff]
    have hnt : Nontrivial R := ⟨⟨1, 0, h.one_ne_zero⟩⟩
    exact ⟨⟨hnt, fun _ ha ↦ axioms_bijective_mul_left h ha⟩,
      ⟨hnt, fun _ ha ↦ axioms_bijective_mul_right h ha⟩⟩
  · rintro ⟨_, halt⟩
    have hmul_ne : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := fun ha hb hab ↦ by
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hab with h0 | h0
      · exact ha h0
      · exact hb h0
    refine
      { mul_zero := mul_zero
        zero_mul := zero_mul
        one_ne_zero := one_ne_zero
        mul_ne_zero := hmul_ne
        loop_nonzero := ?_
        left_distrib := left_distrib
        right_distrib := right_distrib
        left_alt := halt.left_alt
        right_alt := halt.right_alt }
    exact @IsLoopAxioms.mk {x : R // x ≠ 0}
      ⟨fun u v ↦ ⟨u.1 * v.1, hmul_ne u.2 v.2⟩⟩ ⟨⟨1, one_ne_zero⟩⟩
      (fun x ↦ Subtype.ext (one_mul x.1)) (fun x ↦ Subtype.ext (mul_one x.1))
      (fun a b ↦ by
        obtain ⟨x, hx, huniq⟩ :=
          (NonAssocRing.IsLeftDivisionRing.bijective_mul_left a.1 a.2).existsUnique b.1
        have hx0 : x ≠ 0 := fun h0 ↦ b.2 (by rw [← hx, h0, mul_zero])
        exact ⟨⟨x, hx0⟩, Subtype.ext hx,
          fun y hy ↦ Subtype.ext (huniq y.1 (congrArg Subtype.val hy))⟩)
      (fun a b ↦ by
        obtain ⟨x, hx, huniq⟩ :=
          (NonAssocRing.IsRightDivisionRing.bijective_mul_right a.1 a.2).existsUnique b.1
        have hx0 : x ≠ 0 := fun h0 ↦ b.2 (by rw [← hx, h0, zero_mul])
        exact ⟨⟨x, hx0⟩, Subtype.ext hx,
          fun y hy ↦ Subtype.ext (huniq y.1 (congrArg Subtype.val hy))⟩)

end Axioms

section Cancellation

variable {R : Type*} [NonAssocRing R] [NonAssocRing.IsDivisionRing R]

/-- Left cancellation for multiplication by a nonzero element in a division ring. -/
lemma mul_left_cancel₀ {a : R} (ha : a ≠ 0) {b c : R} (h : a * b = a * c) : b = c :=
  (NonAssocRing.IsLeftDivisionRing.bijective_mul_left a ha).1 h

/-- Right cancellation for multiplication by a nonzero element in a division ring. -/
lemma mul_right_cancel₀ {a : R} (ha : a ≠ 0) {b c : R} (h : b * a = c * a) : b = c :=
  (NonAssocRing.IsRightDivisionRing.bijective_mul_right a ha).1 h

/-- Paper-local multiplicative inverse in an alternative division ring `R`, sending `0` to `0`
and nonzero `a` to the unique solution of `x * a = 1`. -/
noncomputable def altInv (a : R) : R := by
  classical
  exact if ha : a = 0 then 0 else
    Classical.choose ((NonAssocRing.IsRightDivisionRing.bijective_mul_right a ha).2 1)

/-- The inverse of `0` under `altInv` is `0`. -/
@[simp] lemma altInv_zero : altInv (0 : R) = 0 := by
  classical
  dsimp only [altInv]
  split_ifs with h
  · rfl
  · exact False.elim (h rfl)

/-- Left inverse cancellation: `altInv a * a = 1` for `a ≠ 0`. -/
@[simp] lemma altInv_mul_cancel {a : R} (ha : a ≠ 0) : altInv a * a = 1 := by
  classical
  dsimp only [altInv]
  split_ifs with h
  · exact False.elim (ha h)
  · exact Classical.choose_spec ((NonAssocRing.IsRightDivisionRing.bijective_mul_right a ha).2 1)

/-- The inverse of a nonzero element is nonzero. -/
lemma altInv_ne_zero {a : R} (ha : a ≠ 0) : altInv a ≠ 0 := fun h0 ↦ by
  have h1 := altInv_mul_cancel ha
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-- Uniqueness of left inverses in a division ring. -/
lemma altInv_eq_of_mul_eq_one_left {a b : R} (h : b * a = 1) : altInv a = b := by
  have ha : a ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, mul_zero] at h)
  exact mul_right_cancel₀ ha (by rw [altInv_mul_cancel ha, h])

/-- The inverse of `1` is `1`. -/
@[simp] lemma altInv_one : altInv (1 : R) = 1 := altInv_eq_of_mul_eq_one_left (one_mul 1)

/-- Negation commutes with `altInv`: `altInv (-a) = -altInv a`. -/
@[simp] lemma altInv_neg (a : R) : altInv (-a) = -altInv a := by
  by_cases ha : a = 0
  · rw [ha, neg_zero, altInv_zero, neg_zero]
  · exact altInv_eq_of_mul_eq_one_left (by rw [neg_mul_neg, altInv_mul_cancel ha])

end Cancellation

section InverseProperty

variable {R : Type*} [NonAssocRing R] [NonAssocRing.IsDivisionRing R] [IsAlternative R]

/-- Right inverse cancellation: `a * altInv a = 1` for `a ≠ 0`. -/
@[simp] lemma mul_altInv_cancel {a : R} (ha : a ≠ 0) : a * altInv a = 1 := by
  refine mul_right_cancel₀ ha ?_
  calc a * altInv a * a = a * (altInv a * a) := IsFlexible.flexible a (altInv a)
    _ = 1 * a := by rw [altInv_mul_cancel ha, mul_one, one_mul]

/-- Uniqueness of right inverses in an alternative division ring. -/
lemma altInv_eq_of_mul_eq_one_right {a b : R} (h : a * b = 1) : altInv a = b := by
  have ha : a ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_mul] at h)
  exact mul_left_cancel₀ ha (by rw [mul_altInv_cancel ha, h])

/-- Involution of `altInv`: `altInv (altInv a) = a`. -/
@[simp] lemma altInv_altInv (a : R) : altInv (altInv a) = a := by
  by_cases ha : a = 0
  · rw [ha, altInv_zero, altInv_zero]
  · exact altInv_eq_of_mul_eq_one_left (mul_altInv_cancel ha)

/-- Injectivity of `altInv`. -/
lemma altInv_inj : Function.Injective (altInv (R := R)) := fun a b h ↦ by
  rw [← altInv_altInv a, h, altInv_altInv]

/-- Left inverse property: `altInv a * (a * b) = b` for `a ≠ 0`. -/
lemma altInv_mul_cancel_left {a : R} (ha : a ≠ 0) (b : R) : altInv a * (a * b) = b := by
  refine mul_left_cancel₀ ha ?_
  calc a * (altInv a * (a * b)) = a * altInv a * a * b := (moufang_left a (altInv a) b).symm
    _ = a * b := by rw [mul_altInv_cancel ha, one_mul]

/-- Left inverse cancellation: `a * (altInv a * b) = b` for `a ≠ 0`. -/
lemma mul_altInv_cancel_left {a : R} (ha : a ≠ 0) (b : R) : a * (altInv a * b) = b := by
  have h := altInv_mul_cancel_left (altInv_ne_zero ha) b; rwa [altInv_altInv] at h

/-- Right inverse cancellation: `(b * a) * altInv a = b` for `a ≠ 0`. -/
lemma mul_altInv_cancel_right {a : R} (ha : a ≠ 0) (b : R) : b * a * altInv a = b := by
  refine mul_right_cancel₀ ha ?_
  calc b * a * altInv a * a = b * (a * (altInv a * a)) := (moufang_right a b (altInv a)).symm
    _ = b * a := by rw [altInv_mul_cancel ha, mul_one]

/-- Right inverse property: `(b * altInv a) * a = b` for `a ≠ 0`. -/
lemma altInv_mul_cancel_right {a : R} (ha : a ≠ 0) (b : R) : b * altInv a * a = b := by
  have h := mul_altInv_cancel_right (altInv_ne_zero ha) b; rwa [altInv_altInv] at h

end InverseProperty

/-! ### 2. Projective plane $\mathbb{P}^2(R)$ over an alternative division ring -/

/-- Points of the projective plane $\mathbb{P}^2(R)$: affine points `[x, y, 1]`, slope points at
infinity `[1, s, 0]`, and the vertical point at infinity `[0, 1, 0]`. -/
inductive ProjPoint (R : Type*)
  | affine (x y : R)
  | infSlope (s : R)
  | infVert

/-- Lines of the projective plane $\mathbb{P}^2(R)$: affine non-vertical lines `⟨a, 1, b⟩`,
vertical lines `⟨1, 0, c⟩`, and the line at infinity `⟨0, 0, 1⟩`. -/
inductive ProjLine (R : Type*)
  | slope (a b : R)
  | vert (c : R)
  | lineInf

section ProjectivePlaneDef

/-- Homogeneous point coordinates `(x, y, z)` in `R × R × R`. -/
def ProjPoint.coords {R : Type*} [Zero R] [One R] : ProjPoint R → R × R × R
  | .affine x y => (x, y, 1)
  | .infSlope s => (1, s, 0)
  | .infVert => (0, 1, 0)

/-- Homogeneous line coordinates `(a, b, c)` in `R × R × R`. -/
def ProjLine.coords {R : Type*} [Zero R] [One R] : ProjLine R → R × R × R
  | .slope a b => (a, 1, b)
  | .vert c => (1, 0, c)
  | .lineInf => (0, 0, 1)

/-- Incidence relation `[x, y, z] ∈ ⟨a, b, c⟩` given by `x * a + y * b + z * c = 0`. -/
def ProjMem {R : Type*} [Add R] [Mul R] [Zero R] [One R]
    (p : ProjPoint R) (l : ProjLine R) : Prop :=
  let (x, y, z) := p.coords
  let (a, b, c) := l.coords
  x * a + y * b + z * c = 0

/-- Membership instance for `ProjPoint R` in `ProjLine R`. -/
instance instMembershipProjPointProjLine {R : Type*} [Add R] [Mul R] [Zero R] [One R] :
    Membership (ProjPoint R) (ProjLine R) :=
  ⟨fun l p ↦ ProjMem p l⟩

/-- Incidence expressed via homogeneous coordinates. -/
lemma mem_iff_coords {R : Type*} [Add R] [Mul R] [Zero R] [One R]
    {p : ProjPoint R} {l : ProjLine R} :
    p ∈ l ↔ p.coords.1 * l.coords.1 + p.coords.2.1 * l.coords.2.1 +
      p.coords.2.2 * l.coords.2.2 = 0 :=
  Iff.rfl

/-- Equality of projective points characterized by homogeneous coordinates over a nontrivial
unital ring. -/
lemma projPoint_eq_iff {R : Type*} [NonAssocRing R] [Nontrivial R] {p q : ProjPoint R} :
    p = q ↔ p.coords = q.coords :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ by cases p <;> cases q <;> simp_all [ProjPoint.coords]⟩

/-- Equality of projective lines characterized by homogeneous coordinates over a nontrivial unital
ring. -/
lemma projLine_eq_iff {R : Type*} [NonAssocRing R] [Nontrivial R] {l₁ l₂ : ProjLine R} :
    l₁ = l₂ ↔ l₁.coords = l₂.coords :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ by cases l₁ <;> cases l₂ <;> simp_all [ProjLine.coords]⟩

section MemSimp

variable {R : Type*} [NonAssocRing R]

/-- Incidence of `affine x y` on `slope a b`. -/
@[simp] lemma affine_mem_slope (x y a b : R) :
    ProjPoint.affine x y ∈ ProjLine.slope a b ↔ x * a + y + b = 0 := by
  simp only [mem_iff_coords, ProjPoint.coords, ProjLine.coords, mul_one, one_mul]

/-- Incidence of `affine x y` on `vert c`. -/
@[simp] lemma affine_mem_vert (x y c : R) :
    ProjPoint.affine x y ∈ ProjLine.vert c ↔ x + c = 0 := by
  simp only [mem_iff_coords, ProjPoint.coords, ProjLine.coords, mul_one, mul_zero, add_zero,
    one_mul]

/-- An affine point never lies on the line at infinity. -/
@[simp] lemma affine_mem_lineInf [Nontrivial R] (x y : R) :
    ProjPoint.affine x y ∈ (ProjLine.lineInf : ProjLine R) ↔ False := by
  simp only [mem_iff_coords, ProjPoint.coords, ProjLine.coords, mul_zero, add_zero, zero_add,
    mul_one, one_ne_zero]

/-- Incidence of `infSlope s` on `slope a b`. -/
@[simp] lemma infSlope_mem_slope (s a b : R) :
    ProjPoint.infSlope s ∈ ProjLine.slope a b ↔ a + s = 0 := by
  simp only [mem_iff_coords, ProjPoint.coords, ProjLine.coords, one_mul, mul_one, zero_mul,
    add_zero]

/-- A slope point at infinity never lies on a vertical line. -/
@[simp] lemma infSlope_mem_vert [Nontrivial R] (s c : R) :
    ProjPoint.infSlope s ∈ ProjLine.vert c ↔ False := by
  simp only [mem_iff_coords, ProjPoint.coords, ProjLine.coords, one_mul, mul_zero, add_zero,
    zero_mul, one_ne_zero]

/-- Every slope point at infinity lies on the line at infinity. -/
@[simp] lemma infSlope_mem_lineInf (s : R) :
    ProjPoint.infSlope s ∈ (ProjLine.lineInf : ProjLine R) := by
  simp only [mem_iff_coords, ProjPoint.coords, ProjLine.coords, mul_zero, add_zero, zero_mul]

/-- The vertical point at infinity never lies on a slope line. -/
@[simp] lemma infVert_mem_slope [Nontrivial R] (a b : R) :
    (ProjPoint.infVert : ProjPoint R) ∈ ProjLine.slope a b ↔ False := by
  simp only [mem_iff_coords, ProjPoint.coords, ProjLine.coords, zero_mul, one_mul, zero_add,
    add_zero, one_ne_zero]

/-- The vertical point at infinity lies on every vertical line. -/
@[simp] lemma infVert_mem_vert (c : R) :
    (ProjPoint.infVert : ProjPoint R) ∈ ProjLine.vert c := by
  simp only [mem_iff_coords, ProjPoint.coords, ProjLine.coords, zero_mul, mul_zero, add_zero]

/-- The vertical point at infinity lies on the line at infinity. -/
@[simp] lemma infVert_mem_lineInf :
    (ProjPoint.infVert : ProjPoint R) ∈ (ProjLine.lineInf : ProjLine R) := by
  simp only [mem_iff_coords, ProjPoint.coords, ProjLine.coords, zero_mul, one_mul, add_zero]

end MemSimp

section PartialLinearHelpers

variable {R : Type*} [NonAssocRing R] [Nontrivial R]

private lemma mem_lineInf_cases {p : ProjPoint R} (hp : p ∈ (ProjLine.lineInf : ProjLine R)) :
    p = .infVert ∨ ∃ s : R, p = .infSlope s := by
  cases p with
  | affine _ _ => simp at hp
  | infSlope s => exact Or.inr ⟨s, rfl⟩
  | infVert => exact Or.inl rfl

private lemma mem_vert_cases {p : ProjPoint R} {c : R} (hp : p ∈ ProjLine.vert c) :
    p = .infVert ∨ ∃ y : R, p = .affine (-c) y := by
  cases p with
  | infSlope _ => simp at hp
  | infVert => exact Or.inl rfl
  | affine x y =>
    simp only [affine_mem_vert] at hp
    exact Or.inr ⟨y, congrArg₂ ProjPoint.affine (eq_neg_of_add_eq_zero_left hp) rfl⟩

private lemma proj_eq_or_eq_slope_slope [NoZeroDivisors R] {p₁ p₂ : ProjPoint R}
    {a₁ b₁ a₂ b₂ : R}
    (h₁₁ : p₁ ∈ ProjLine.slope a₁ b₁) (h₂₁ : p₂ ∈ ProjLine.slope a₁ b₁)
    (h₁₂ : p₁ ∈ ProjLine.slope a₂ b₂) (h₂₂ : p₂ ∈ ProjLine.slope a₂ b₂) :
    p₁ = p₂ ∨ ProjLine.slope a₁ b₁ = ProjLine.slope a₂ b₂ := by
  cases p₁ with
  | infVert => simp at h₁₁
  | infSlope s₁ =>
    simp only [infSlope_mem_slope] at h₁₁ h₁₂
    have ha : a₁ = a₂ := by rw [eq_neg_of_add_eq_zero_left h₁₁, eq_neg_of_add_eq_zero_left h₁₂]
    cases p₂ with
    | infVert => simp at h₂₁
    | infSlope s₂ =>
      simp only [infSlope_mem_slope] at h₂₁
      exact Or.inl <| congrArg ProjPoint.infSlope <|
        (eq_neg_of_add_eq_zero_right h₁₁).trans (eq_neg_of_add_eq_zero_right h₂₁).symm
    | affine x₂ y₂ =>
      simp only [affine_mem_slope] at h₂₁ h₂₂
      exact Or.inr <| congrArg₂ ProjLine.slope ha <| by
        rw [eq_neg_of_add_eq_zero_right h₂₁, eq_neg_of_add_eq_zero_right h₂₂, ha]
  | affine x₁ y₁ =>
    simp only [affine_mem_slope] at h₁₁ h₁₂
    cases p₂ with
    | infVert => simp at h₂₁
    | infSlope s₂ =>
      simp only [infSlope_mem_slope] at h₂₁ h₂₂
      have ha : a₁ = a₂ := by rw [eq_neg_of_add_eq_zero_left h₂₁, eq_neg_of_add_eq_zero_left h₂₂]
      exact Or.inr <| congrArg₂ ProjLine.slope ha <| by
        rw [eq_neg_of_add_eq_zero_right h₁₁, eq_neg_of_add_eq_zero_right h₁₂, ha]
    | affine x₂ y₂ =>
      simp only [affine_mem_slope] at h₂₁ h₂₂
      have hd : ∀ {a b' : R}, x₁ * a + y₁ + b' = 0 → x₂ * a + y₂ + b' = 0 →
          (x₁ - x₂) * a + (y₁ - y₂) = 0 := fun {a b'} h1 h2 ↦ by
        rw [sub_mul]
        calc x₁ * a - x₂ * a + (y₁ - y₂) = (x₁ * a + y₁ + b') - (x₂ * a + y₂ + b') := by abel
          _ = 0 := by rw [h1, h2, sub_self]
      have hprod : (x₁ - x₂) * (a₁ - a₂) = 0 := by
        rw [mul_sub]
        calc (x₁ - x₂) * a₁ - (x₁ - x₂) * a₂ =
            ((x₁ - x₂) * a₁ + (y₁ - y₂)) - ((x₁ - x₂) * a₂ + (y₁ - y₂)) := by abel
          _ = 0 := by rw [hd h₁₁ h₂₁, hd h₁₂ h₂₂, sub_self]
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hprod with hx | ha
      · have hx' : x₁ = x₂ := sub_eq_zero.mp hx
        have hy : y₁ = y₂ := by
          have h1 : y₁ + (x₁ * a₁ + b₁) = 0 := by rw [← h₁₁]; abel
          have h2 : y₂ + (x₂ * a₁ + b₁) = 0 := by rw [← h₂₁]; abel
          rw [eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2, hx']
        exact Or.inl (congrArg₂ ProjPoint.affine hx' hy)
      · have ha' : a₁ = a₂ := sub_eq_zero.mp ha
        exact Or.inr <| congrArg₂ ProjLine.slope ha' <| by
          rw [eq_neg_of_add_eq_zero_right h₁₁, eq_neg_of_add_eq_zero_right h₁₂, ha']

private lemma proj_eq_or_eq_slope_vert {p₁ p₂ : ProjPoint R} {a b c : R}
    (h₁₁ : p₁ ∈ ProjLine.slope a b) (h₂₁ : p₂ ∈ ProjLine.slope a b)
    (h₁₂ : p₁ ∈ ProjLine.vert c) (h₂₂ : p₂ ∈ ProjLine.vert c) :
    p₁ = p₂ ∨ ProjLine.slope a b = ProjLine.vert c := by
  rcases mem_vert_cases h₁₂ with rfl | ⟨y₁, rfl⟩
  · simp at h₁₁
  rcases mem_vert_cases h₂₂ with rfl | ⟨y₂, rfl⟩
  · simp at h₂₁
  simp only [affine_mem_slope] at h₁₁ h₂₁
  have h1 : y₁ + (-c * a + b) = 0 := by rw [← h₁₁]; abel
  have h2 : y₂ + (-c * a + b) = 0 := by rw [← h₂₁]; abel
  exact Or.inl <| congrArg (ProjPoint.affine (-c)) <|
    (eq_neg_of_add_eq_zero_left h1).trans (eq_neg_of_add_eq_zero_left h2).symm

private lemma proj_eq_or_eq_slope_lineInf {p₁ p₂ : ProjPoint R} {a b : R}
    (h₁₁ : p₁ ∈ ProjLine.slope a b) (h₂₁ : p₂ ∈ ProjLine.slope a b)
    (h₁₂ : p₁ ∈ (ProjLine.lineInf : ProjLine R))
    (h₂₂ : p₂ ∈ (ProjLine.lineInf : ProjLine R)) :
    p₁ = p₂ ∨ ProjLine.slope a b = ProjLine.lineInf := by
  rcases mem_lineInf_cases h₁₂ with rfl | ⟨s₁, rfl⟩
  · simp at h₁₁
  rcases mem_lineInf_cases h₂₂ with rfl | ⟨s₂, rfl⟩
  · simp at h₂₁
  simp only [infSlope_mem_slope] at h₁₁ h₂₁
  exact Or.inl <| congrArg ProjPoint.infSlope <|
    (eq_neg_of_add_eq_zero_right h₁₁).trans (eq_neg_of_add_eq_zero_right h₂₁).symm

private lemma proj_eq_or_eq_vert_vert {p₁ p₂ : ProjPoint R} {c₁ c₂ : R}
    (h₁₁ : p₁ ∈ ProjLine.vert c₁) (h₂₁ : p₂ ∈ ProjLine.vert c₁)
    (h₁₂ : p₁ ∈ ProjLine.vert c₂) (h₂₂ : p₂ ∈ ProjLine.vert c₂) :
    p₁ = p₂ ∨ ProjLine.vert c₁ = ProjLine.vert c₂ := by
  rcases mem_vert_cases h₁₁ with rfl | ⟨y₁, rfl⟩
  · rcases mem_vert_cases h₂₁ with rfl | ⟨y₂, rfl⟩
    · exact Or.inl rfl
    · simp only [affine_mem_vert] at h₂₂
      exact Or.inr <| congrArg ProjLine.vert
        ((eq_neg_of_add_eq_zero_right h₂₂).trans (neg_neg c₁)).symm
  · simp only [affine_mem_vert] at h₁₂
    exact Or.inr <| congrArg ProjLine.vert
      ((eq_neg_of_add_eq_zero_right h₁₂).trans (neg_neg c₁)).symm

private lemma proj_eq_or_eq_vert_lineInf {p₁ p₂ : ProjPoint R} {c : R}
    (h₁₁ : p₁ ∈ ProjLine.vert c) (h₂₁ : p₂ ∈ ProjLine.vert c)
    (h₁₂ : p₁ ∈ (ProjLine.lineInf : ProjLine R))
    (h₂₂ : p₂ ∈ (ProjLine.lineInf : ProjLine R)) :
    p₁ = p₂ ∨ ProjLine.vert c = ProjLine.lineInf := by
  rcases mem_lineInf_cases h₁₂ with rfl | ⟨s₁, rfl⟩
  · rcases mem_lineInf_cases h₂₂ with rfl | ⟨s₂, rfl⟩
    · exact Or.inl rfl
    · simp at h₂₁
  · simp at h₁₁

end PartialLinearHelpers

section PlaneInstance

variable {R : Type*} [NonAssocRing R] [NonAssocRing.IsDivisionRing R] [IsAlternative R]

/-- Any two points in `ProjPoint R` lie on a common line. -/
lemma exists_line_through (p₁ p₂ : ProjPoint R) :
    ∃ l : ProjLine R, p₁ ∈ l ∧ p₂ ∈ l := by
  cases p₁ with
  | affine x₁ y₁ =>
    cases p₂ with
    | affine x₂ y₂ =>
      by_cases hx : x₁ = x₂
      · exact ⟨ProjLine.vert (-x₁), by simp, by simp [hx]⟩
      · let a : R := altInv (x₁ - x₂) * (y₂ - y₁)
        let b : R := -(x₁ * a + y₁)
        refine ⟨ProjLine.slope a b, by simp [b], ?_⟩
        have hxa : (x₁ - x₂) * a = y₂ - y₁ := mul_altInv_cancel_left (sub_ne_zero.mpr hx) _
        simp only [affine_mem_slope, b]
        calc x₂ * a + y₂ + -(x₁ * a + y₁) = -((x₁ - x₂) * a) + (y₂ - y₁) := by rw [sub_mul]; abel
          _ = 0 := by rw [hxa, neg_add_cancel]
    | infSlope s => exact ⟨ProjLine.slope (-s) (-(x₁ * (-s) + y₁)), by simp, by simp⟩
    | infVert => exact ⟨ProjLine.vert (-x₁), by simp, by simp⟩
  | infSlope s₁ =>
    cases p₂ with
    | affine x₂ y₂ => exact ⟨ProjLine.slope (-s₁) (-(x₂ * (-s₁) + y₂)), by simp, by simp⟩
    | infSlope _ => exact ⟨ProjLine.lineInf, by simp, by simp⟩
    | infVert => exact ⟨ProjLine.lineInf, by simp, by simp⟩
  | infVert =>
    cases p₂ with
    | affine x₂ y₂ => exact ⟨ProjLine.vert (-x₂), by simp, by simp⟩
    | infSlope _ => exact ⟨ProjLine.lineInf, by simp, by simp⟩
    | infVert => exact ⟨ProjLine.lineInf, by simp, by simp⟩

/-- Any two lines in `ProjLine R` meet at a common point. -/
lemma exists_point_on_both (l₁ l₂ : ProjLine R) :
    ∃ p : ProjPoint R, p ∈ l₁ ∧ p ∈ l₂ := by
  cases l₁ with
  | slope a₁ b₁ =>
    cases l₂ with
    | slope a₂ b₂ =>
      by_cases ha : a₁ = a₂
      · exact ⟨ProjPoint.infSlope (-a₁), by simp, by simp [ha]⟩
      · let x : R := (b₂ - b₁) * altInv (a₁ - a₂)
        let y : R := -(x * a₁ + b₁)
        refine ⟨ProjPoint.affine x y, by simp only [affine_mem_slope, y]; abel, ?_⟩
        have hxa : x * (a₁ - a₂) = b₂ - b₁ := altInv_mul_cancel_right (sub_ne_zero.mpr ha) _
        simp only [affine_mem_slope, y]
        calc x * a₂ + -(x * a₁ + b₁) + b₂ = -(x * (a₁ - a₂)) + (b₂ - b₁) := by rw [mul_sub]; abel
          _ = 0 := by rw [hxa, neg_add_cancel]
    | vert c => exact ⟨ProjPoint.affine (-c) (-((-c) * a₁ + b₁)), by simp, by simp⟩
    | lineInf => exact ⟨ProjPoint.infSlope (-a₁), by simp, by simp⟩
  | vert c₁ =>
    cases l₂ with
    | slope a₂ b₂ => exact ⟨ProjPoint.affine (-c₁) (-((-c₁) * a₂ + b₂)), by simp, by simp⟩
    | vert _ => exact ⟨ProjPoint.infVert, by simp, by simp⟩
    | lineInf => exact ⟨ProjPoint.infVert, by simp, by simp⟩
  | lineInf =>
    cases l₂ with
    | slope a₂ b₂ => exact ⟨ProjPoint.infSlope (-a₂), by simp, by simp⟩
    | vert _ => exact ⟨ProjPoint.infVert, by simp, by simp⟩
    | lineInf => exact ⟨ProjPoint.infVert, by simp, by simp⟩

/-- The incidence structure `(ProjPoint R, ProjLine R)` over any alternative division ring `R`
is a projective plane. -/
noncomputable instance instProjectivePlaneProjPoint :
    Configuration.ProjectivePlane (ProjPoint R) (ProjLine R) where
  exists_point l := by
    cases l with
    | slope _ _ => exact ⟨ProjPoint.infVert, by simp⟩
    | vert _ => exact ⟨ProjPoint.infSlope 0, by simp⟩
    | lineInf => exact ⟨ProjPoint.affine 0 0, by simp⟩
  exists_line p := by
    cases p with
    | affine _ _ => exact ⟨ProjLine.lineInf, by simp⟩
    | infSlope _ => exact ⟨ProjLine.vert 0, by simp⟩
    | infVert => exact ⟨ProjLine.slope 0 0, by simp⟩
  eq_or_eq {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ := by
    cases l₁ <;> cases l₂
    · exact proj_eq_or_eq_slope_slope h₁₁ h₂₁ h₁₂ h₂₂
    · exact proj_eq_or_eq_slope_vert h₁₁ h₂₁ h₁₂ h₂₂
    · exact proj_eq_or_eq_slope_lineInf h₁₁ h₂₁ h₁₂ h₂₂
    · exact (proj_eq_or_eq_slope_vert h₁₂ h₂₂ h₁₁ h₂₁).imp id Eq.symm
    · exact proj_eq_or_eq_vert_vert h₁₁ h₂₁ h₁₂ h₂₂
    · exact proj_eq_or_eq_vert_lineInf h₁₁ h₂₁ h₁₂ h₂₂
    · exact (proj_eq_or_eq_slope_lineInf h₁₂ h₂₂ h₁₁ h₂₁).imp id Eq.symm
    · exact (proj_eq_or_eq_vert_lineInf h₁₂ h₂₂ h₁₁ h₂₁).imp id Eq.symm
    · exact Or.inr rfl
  mkPoint {l₁ l₂} _ := Classical.choose (exists_point_on_both l₁ l₂)
  mkPoint_ax {l₁ l₂} _ := Classical.choose_spec (exists_point_on_both l₁ l₂)
  mkLine {p₁ p₂} _ := Classical.choose (exists_line_through p₁ p₂)
  mkLine_ax {p₁ p₂} _ := Classical.choose_spec (exists_line_through p₁ p₂)
  exists_config := by
    refine ⟨ProjPoint.affine 1 1, ProjPoint.affine 0 0, ProjPoint.infSlope 0,
      ProjLine.vert 1, ProjLine.slope 0 0, ProjLine.vert 0, ?_⟩
    simp

end PlaneInstance

end ProjectivePlaneDef

/-! ### 3. Collineation group and Moufang property of $\mathbb{P}^2(R)$ -/

section Collineations

section AffineCollineations

variable {R : Type*} [NonAssocRing R] [Nontrivial R]

/-- Translation collineation `(x, y) ↦ (x + u, y + v)` fixing the line at infinity pointwise. -/
def translation (u v : R) : Configuration.Collineation (ProjPoint R) (ProjLine R) where
  pointEquiv :=
    { toFun := fun
        | .affine x y => .affine (x + u) (y + v)
        | .infSlope s => .infSlope s
        | .infVert => .infVert
      invFun := fun
        | .affine x y => .affine (x + -u) (y + -v)
        | .infSlope s => .infSlope s
        | .infVert => .infVert
      left_inv := fun p ↦ by cases p <;> simp
      right_inv := fun p ↦ by cases p <;> simp }
  lineEquiv :=
    { toFun := fun
        | .slope a b => .slope a (b - (u * a + v))
        | .vert c => .vert (c - u)
        | .lineInf => .lineInf
      invFun := fun
        | .slope a b => .slope a (b - (-u * a + -v))
        | .vert c => .vert (c - -u)
        | .lineInf => .lineInf
      left_inv := fun l ↦ by cases l <;> simp [neg_mul]; abel
      right_inv := fun l ↦ by cases l <;> simp [neg_mul]; abel }
  mem_iff' {p l} := by
    cases p <;> cases l <;> dsimp only [Equiv.coe_fn_mk] <;> simp only [affine_mem_slope,
      affine_mem_vert, affine_mem_lineInf, infSlope_mem_slope, infSlope_mem_vert,
      infSlope_mem_lineInf, infVert_mem_slope, infVert_mem_vert, infVert_mem_lineInf]
    · exact (congrArg (· = 0) (by rw [add_mul]; abel)).to_iff
    · exact (congrArg (· = 0) (by abel)).to_iff

/-- Action of `translation u v` on `affine x y`. -/
@[simp] lemma translation_pointEquiv_affine (u v x y : R) :
    (translation u v).pointEquiv (.affine x y) = .affine (x + u) (y + v) := rfl
/-- Action of `translation u v` on `infSlope s`. -/
@[simp] lemma translation_pointEquiv_infSlope (u v s : R) :
    (translation u v).pointEquiv (.infSlope s) = .infSlope s := rfl
/-- Action of `translation u v` on `infVert`. -/
@[simp] lemma translation_pointEquiv_infVert (u v : R) :
    (translation u v).pointEquiv .infVert = .infVert := rfl
/-- Action of `translation u v` on `slope a b`. -/
@[simp] lemma translation_lineEquiv_slope (u v a b : R) :
    (translation u v).lineEquiv (.slope a b) = .slope a (b - (u * a + v)) := rfl
/-- Action of `translation u v` on `vert c`. -/
@[simp] lemma translation_lineEquiv_vert (u v c : R) :
    (translation u v).lineEquiv (.vert c) = .vert (c - u) := rfl
/-- Action of `translation u v` on `lineInf`. -/
@[simp] lemma translation_lineEquiv_lineInf (u v : R) :
    (translation u v).lineEquiv .lineInf = .lineInf := rfl

/-- Vertical shear collineation `(x, y) ↦ (x, y + x * m)` fixing `infVert` and `lineInf`. -/
def shear (m : R) : Configuration.Collineation (ProjPoint R) (ProjLine R) where
  pointEquiv :=
    { toFun := fun
        | .affine x y => .affine x (y + x * m)
        | .infSlope s => .infSlope (s + m)
        | .infVert => .infVert
      invFun := fun
        | .affine x y => .affine x (y + x * -m)
        | .infSlope s => .infSlope (s + -m)
        | .infVert => .infVert
      left_inv := fun p ↦ by cases p <;> simp [mul_neg]
      right_inv := fun p ↦ by cases p <;> simp [mul_neg] }
  lineEquiv :=
    { toFun := fun
        | .slope a b => .slope (a - m) b
        | .vert c => .vert c
        | .lineInf => .lineInf
      invFun := fun
        | .slope a b => .slope (a - -m) b
        | .vert c => .vert c
        | .lineInf => .lineInf
      left_inv := fun l ↦ by cases l <;> simp
      right_inv := fun l ↦ by cases l <;> simp }
  mem_iff' {p l} := by
    cases p <;> cases l <;> dsimp only [Equiv.coe_fn_mk] <;> simp only [affine_mem_slope,
      affine_mem_vert, affine_mem_lineInf, infSlope_mem_slope, infSlope_mem_vert,
      infSlope_mem_lineInf, infVert_mem_slope, infVert_mem_vert, infVert_mem_lineInf]
    · exact (congrArg (· = 0) (by rw [mul_sub]; abel)).to_iff
    · exact (congrArg (· = 0) (by abel)).to_iff

/-- Action of `shear m` on `affine x y`. -/
@[simp] lemma shear_pointEquiv_affine (m x y : R) :
    (shear m).pointEquiv (.affine x y) = .affine x (y + x * m) := rfl
/-- Action of `shear m` on `infSlope s`. -/
@[simp] lemma shear_pointEquiv_infSlope (m s : R) :
    (shear m).pointEquiv (.infSlope s) = .infSlope (s + m) := rfl
/-- Action of `shear m` on `infVert`. -/
@[simp] lemma shear_pointEquiv_infVert (m : R) :
    (shear m).pointEquiv .infVert = .infVert := rfl
/-- Action of `shear m` on `slope a b`. -/
@[simp] lemma shear_lineEquiv_slope (m a b : R) :
    (shear m).lineEquiv (.slope a b) = .slope (a - m) b := rfl
/-- Action of `shear m` on `vert c`. -/
@[simp] lemma shear_lineEquiv_vert (m c : R) :
    (shear m).lineEquiv (.vert c) = .vert c := rfl
/-- Action of `shear m` on `lineInf`. -/
@[simp] lemma shear_lineEquiv_lineInf (m : R) :
    (shear m).lineEquiv .lineInf = .lineInf := rfl

end AffineCollineations

section ProjectiveSwaps

variable {R : Type*} [NonAssocRing R] [NonAssocRing.IsDivisionRing R] [IsAlternative R]

/-- Projective coordinate swap `x ↔ z`, sending `affine 0 y ↔ infSlope y`, `vert 0 ↔ lineInf`,
and `slope a b ↔ slope b a`, realized via the left inverse property. -/
noncomputable def swapXZ : Configuration.Collineation (ProjPoint R) (ProjLine R) where
  pointEquiv :=
    let f : ProjPoint R → ProjPoint R := fun
      | .affine x y => by
        classical exact if x = 0 then .infSlope y else .affine (altInv x) (altInv x * y)
      | .infSlope s => .affine 0 s
      | .infVert => .infVert
    have hinvol : ∀ p, f (f p) = p := fun p ↦ by
      classical
      cases p with
      | affine x y => by_cases hx : x = 0 <;> simp [f, hx, altInv_ne_zero, mul_altInv_cancel_left]
      | infSlope s => simp [f]
      | infVert => rfl
    ⟨f, f, hinvol, hinvol⟩
  lineEquiv :=
    let g : ProjLine R → ProjLine R := fun
      | .slope a b => .slope b a
      | .vert c => by classical exact if c = 0 then .lineInf else .vert (altInv c)
      | .lineInf => .vert 0
    have hinvol : ∀ l, g (g l) = l := fun l ↦ by
      classical
      cases l with
      | slope a b => rfl
      | vert c => by_cases hc : c = 0 <;> simp [g, hc, altInv_ne_zero]
      | lineInf => simp [g]
    ⟨g, g, hinvol, hinvol⟩
  mem_iff' {p l} := by
    classical
    cases p with
    | affine x y =>
      by_cases hx : x = 0
      · cases l with
        | slope a b =>
          dsimp only [Equiv.coe_fn_mk]
          simp only [hx, ↓reduceIte, infSlope_mem_slope, affine_mem_slope, zero_mul, zero_add]
          rw [add_comm]
        | vert c => by_cases hc : c = 0 <;> simp [hx, hc]
        | lineInf => simp [hx]
      · cases l with
        | slope a b =>
          dsimp only [Equiv.coe_fn_mk]
          simp only [hx, ↓reduceIte, affine_mem_slope]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have h1 : x * (altInv x * b + altInv x * y + a) = x * a + y + b := by
              rw [← left_distrib, left_distrib, mul_altInv_cancel_left hx (b + y)]; abel
            rw [← h1, h, mul_zero]
          · have h1 : altInv x * (x * a + y + b) = altInv x * b + altInv x * y + a := by
              rw [add_assoc (x * a) y b, left_distrib, altInv_mul_cancel_left hx a, left_distrib]
              abel
            rw [← h1, h, mul_zero]
        | vert c =>
          by_cases hc : c = 0
          · simp [hx, hc]
          · dsimp only [Equiv.coe_fn_mk]
            simp only [hx, hc, ↓reduceIte, affine_mem_vert]
            calc altInv x + altInv c = 0 ↔ altInv x = -altInv c := add_eq_zero_iff_eq_neg
              _ ↔ altInv x = altInv (-c) := by rw [altInv_neg]
              _ ↔ x = -c := altInv_inj.eq_iff
              _ ↔ x + c = 0 := add_eq_zero_iff_eq_neg.symm
        | lineInf => simp [hx, altInv_ne_zero hx]
    | infSlope s =>
      cases l with
      | slope a b =>
        dsimp only [Equiv.coe_fn_mk]
        simp only [affine_mem_slope, zero_mul, zero_add, infSlope_mem_slope]; rw [add_comm]
      | vert c => by_cases hc : c = 0 <;> simp [hc, altInv_ne_zero]
      | lineInf => simp
    | infVert =>
      cases l with
      | slope a b => simp
      | vert c => by_cases hc : c = 0 <;> simp [hc]
      | lineInf => simp

/-- Action of `swapXZ` on `affine 0 y`. -/
@[simp] lemma swapXZ_pointEquiv_affine_zero (y : R) :
    (swapXZ (R := R)).pointEquiv (.affine 0 y) = .infSlope y := by classical simp [swapXZ]
/-- Action of `swapXZ` on `affine x y` with `x ≠ 0`. -/
@[simp] lemma swapXZ_pointEquiv_affine_ne {x : R} (hx : x ≠ 0) (y : R) :
    (swapXZ (R := R)).pointEquiv (.affine x y) = .affine (altInv x) (altInv x * y) := by
  classical simp [swapXZ, hx]
/-- Action of `swapXZ` on `infSlope s`. -/
@[simp] lemma swapXZ_pointEquiv_infSlope (s : R) :
    (swapXZ (R := R)).pointEquiv (.infSlope s) = .affine 0 s := rfl
/-- Action of `swapXZ` on `infVert`. -/
@[simp] lemma swapXZ_pointEquiv_infVert : (swapXZ (R := R)).pointEquiv .infVert = .infVert := rfl
/-- Action of `swapXZ` on `slope a b`. -/
@[simp] lemma swapXZ_lineEquiv_slope (a b : R) :
    (swapXZ (R := R)).lineEquiv (.slope a b) = .slope b a := rfl
/-- Action of `swapXZ` on `vert 0`. -/
@[simp] lemma swapXZ_lineEquiv_vert_zero :
    (swapXZ (R := R)).lineEquiv (.vert 0) = .lineInf := by classical simp [swapXZ]
/-- Action of `swapXZ` on `vert c` with `c ≠ 0`. -/
@[simp] lemma swapXZ_lineEquiv_vert_ne {c : R} (hc : c ≠ 0) :
    (swapXZ (R := R)).lineEquiv (.vert c) = .vert (altInv c) := by classical simp [swapXZ, hc]
/-- Action of `swapXZ` on `lineInf`. -/
@[simp] lemma swapXZ_lineEquiv_lineInf : (swapXZ (R := R)).lineEquiv .lineInf = .vert 0 := rfl

/-- Projective coordinate swap `x ↔ y`, sending `affine x y ↦ affine y x`, `infVert ↔ infSlope 0`,
and `vert c ↔ slope 0 c`, realized via the right inverse property. -/
noncomputable def swapXY : Configuration.Collineation (ProjPoint R) (ProjLine R) where
  pointEquiv :=
    let f : ProjPoint R → ProjPoint R := fun
      | .affine x y => .affine y x
      | .infSlope s => by classical exact if s = 0 then .infVert else .infSlope (altInv s)
      | .infVert => .infSlope 0
    have hinvol : ∀ p, f (f p) = p := fun p ↦ by
      classical
      cases p with
      | affine x y => rfl
      | infSlope s => by_cases hs : s = 0 <;> simp [f, hs, altInv_ne_zero]
      | infVert => simp [f]
    ⟨f, f, hinvol, hinvol⟩
  lineEquiv :=
    let g : ProjLine R → ProjLine R := fun
      | .slope a b => by
        classical exact if a = 0 then .vert b else .slope (altInv a) (b * altInv a)
      | .vert c => .slope 0 c
      | .lineInf => .lineInf
    have hinvol : ∀ l, g (g l) = l := fun l ↦ by
      classical
      cases l with
      | slope a b =>
        by_cases ha : a = 0 <;> simp [g, ha, altInv_ne_zero, altInv_mul_cancel_right]
      | vert c => simp [g]
      | lineInf => rfl
    ⟨g, g, hinvol, hinvol⟩
  mem_iff' {p l} := by
    classical
    cases p with
    | affine x y =>
      cases l with
      | slope a b =>
        by_cases ha : a = 0
        · simp [ha]
        · dsimp only [Equiv.coe_fn_mk]
          simp only [ha, ↓reduceIte, affine_mem_slope]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have h1 : (y * altInv a + x + b * altInv a) * a = x * a + y + b := by
              have hsum : y * altInv a + x + b * altInv a = (y + b) * altInv a + x := by
                rw [right_distrib]; abel
              rw [hsum, right_distrib, altInv_mul_cancel_right ha (y + b)]; abel
            rw [← h1, h, zero_mul]
          · have h1 : (x * a + y + b) * altInv a = y * altInv a + x + b * altInv a := by
              rw [add_assoc (x * a) y b, right_distrib, mul_altInv_cancel_right ha x, right_distrib]
              abel
            rw [← h1, h, zero_mul]
      | vert c => simp
      | lineInf => simp
    | infSlope s =>
      by_cases hs : s = 0
      · cases l with
        | slope a b => by_cases ha : a = 0 <;> simp [hs, ha]
        | vert c => simp [hs]
        | lineInf => simp [hs]
      · cases l with
        | slope a b =>
          by_cases ha : a = 0
          · simp [hs, ha]
          · dsimp only [Equiv.coe_fn_mk]
            simp only [hs, ha, ↓reduceIte, infSlope_mem_slope]
            calc altInv a + altInv s = 0 ↔ altInv a = -altInv s := add_eq_zero_iff_eq_neg
              _ ↔ altInv a = altInv (-s) := by rw [altInv_neg]
              _ ↔ a = -s := altInv_inj.eq_iff
              _ ↔ a + s = 0 := add_eq_zero_iff_eq_neg.symm
        | vert c => simp [hs, altInv_ne_zero hs]
        | lineInf => simp [hs]
    | infVert =>
      cases l with
      | slope a b => by_cases ha : a = 0 <;> simp [ha, altInv_ne_zero]
      | vert c => simp
      | lineInf => simp

/-- Action of `swapXY` on `affine x y`. -/
@[simp] lemma swapXY_pointEquiv_affine (x y : R) :
    (swapXY (R := R)).pointEquiv (.affine x y) = .affine y x := rfl
/-- Action of `swapXY` on `infSlope 0`. -/
@[simp] lemma swapXY_pointEquiv_infSlope_zero :
    (swapXY (R := R)).pointEquiv (.infSlope 0) = .infVert := by classical simp [swapXY]
/-- Action of `swapXY` on `infSlope s` with `s ≠ 0`. -/
@[simp] lemma swapXY_pointEquiv_infSlope_ne {s : R} (hs : s ≠ 0) :
    (swapXY (R := R)).pointEquiv (.infSlope s) = .infSlope (altInv s) := by
  classical simp [swapXY, hs]
/-- Action of `swapXY` on `infVert`. -/
@[simp] lemma swapXY_pointEquiv_infVert : (swapXY (R := R)).pointEquiv .infVert = .infSlope 0 := rfl
/-- Action of `swapXY` on `slope 0 b`. -/
@[simp] lemma swapXY_lineEquiv_slope_zero (b : R) :
    (swapXY (R := R)).lineEquiv (.slope 0 b) = .vert b := by classical simp [swapXY]
/-- Action of `swapXY` on `slope a b` with `a ≠ 0`. -/
@[simp] lemma swapXY_lineEquiv_slope_ne {a : R} (ha : a ≠ 0) (b : R) :
    (swapXY (R := R)).lineEquiv (.slope a b) = .slope (altInv a) (b * altInv a) := by
  classical simp [swapXY, ha]
/-- Action of `swapXY` on `vert c`. -/
@[simp] lemma swapXY_lineEquiv_vert (c : R) :
    (swapXY (R := R)).lineEquiv (.vert c) = .slope 0 c := rfl
/-- Action of `swapXY` on `lineInf`. -/
@[simp] lemma swapXY_lineEquiv_lineInf : (swapXY (R := R)).lineEquiv .lineInf = .lineInf := rfl

private lemma exists_collineation_vert_lineInf (O : ProjPoint R) (c : R)
    (hO : O ∈ ProjLine.vert c) :
    ∃ g : Configuration.Collineation (ProjPoint R) (ProjLine R),
      g.pointEquiv O = .infVert ∧ g.lineEquiv (.vert c) = .lineInf := by
  cases O with
  | infSlope s => simp at hO
  | infVert => exact ⟨swapXZ * translation c 0, by simp, by simp⟩
  | affine x y =>
    simp only [affine_mem_vert] at hO
    have hcx : c - -x = 0 := by rw [sub_neg_eq_add, add_comm, hO]
    exact ⟨swapXY * swapXZ * translation (-x) (-y), by simp, by simp [hcx]⟩

/-- Transitivity on incident point-line pairs `(O, m)`: any flag `(O, m)` in $\mathbb{P}^2(R)$ can
be mapped to `(infVert, lineInf)` by a collineation. -/
theorem exists_collineation_infVert_lineInf (O : ProjPoint R) (m : ProjLine R) (hO : O ∈ m) :
    ∃ g : Configuration.Collineation (ProjPoint R) (ProjLine R),
      g.pointEquiv O = .infVert ∧ g.lineEquiv m = .lineInf := by
  cases m with
  | lineInf =>
    cases O with
    | affine x y => simp at hO
    | infVert => exact ⟨1, rfl, rfl⟩
    | infSlope s => exact ⟨swapXY * shear (-s), by simp, by simp⟩
  | vert c => exact exists_collineation_vert_lineInf O c hO
  | slope a b =>
    let h : Configuration.Collineation (ProjPoint R) (ProjLine R) := swapXY * shear a
    have hm : h.lineEquiv (.slope a b) = .vert b := by simp [h]
    obtain ⟨g₁, hg₁p, hg₁l⟩ := exists_collineation_vert_lineInf (h.pointEquiv O) b
      (hm ▸ h.mem_iff.mpr hO)
    exact ⟨g₁ * h, by simp [hg₁p], by simp [hm, hg₁l]⟩

end ProjectiveSwaps

end Collineations

/-! ### 4. Proof that $\mathbb{P}^2(R)$ is a Moufang plane -/

section MoufangHelpers

variable {R : Type*} [NonAssocRing R] [Nontrivial R]

private lemma infVert_ne_infSlope (s : R) :
    (ProjPoint.infVert : ProjPoint R) ≠ .infSlope s := fun h ↦
  (infSlope_mem_vert s (0 : R)).mp (h ▸ infVert_mem_vert 0)

omit [Nontrivial R] in
private lemma infSlope_inj {r q : R} (h : (ProjPoint.infSlope r : ProjPoint R) = .infSlope q) :
    r = q := by
  have h1 := congrArg ProjPoint.coords h
  simp only [ProjPoint.coords, Prod.mk.injEq] at h1
  exact h1.2.1

omit [Nontrivial R] in
private lemma not_mem_lineInf_affine {p : ProjPoint R}
    (hp : p ∉ (ProjLine.lineInf : ProjLine R)) : ∃ x y : R, p = .affine x y := by
  cases p with
  | affine x y => exact ⟨x, y, rfl⟩
  | infSlope s => exact False.elim (hp (infSlope_mem_lineInf s))
  | infVert => exact False.elim (hp infVert_mem_lineInf)

private lemma mem_of_mem_infVert {l : ProjLine R} (hl : (ProjPoint.infVert : ProjPoint R) ∈ l) :
    l = .lineInf ∨ ∃ c : R, l = .vert c := by
  cases l with
  | slope _ _ => simp at hl
  | vert c => exact Or.inr ⟨c, rfl⟩
  | lineInf => exact Or.inl rfl

private lemma mem_of_mem_infSlope {r : R} {l : ProjLine R} (hl : ProjPoint.infSlope r ∈ l) :
    l = .lineInf ∨ ∃ b : R, l = .slope (-r) b := by
  cases l with
  | slope a b =>
    simp only [infSlope_mem_slope] at hl
    exact Or.inr ⟨b, congrArg₂ ProjLine.slope (eq_neg_of_add_eq_zero_left hl) rfl⟩
  | vert _ => simp at hl
  | lineInf => exact Or.inl rfl

private lemma mem_slope_neg_cases {p : ProjPoint R} {s b : R} (hp : p ∈ ProjLine.slope (-s) b) :
    p = .infSlope s ∨ ∃ x y : R, p = .affine x y := by
  cases p with
  | infVert => simp at hp
  | affine x y => exact Or.inr ⟨x, y, rfl⟩
  | infSlope t =>
    simp only [infSlope_mem_slope] at hp
    exact Or.inl (congrArg ProjPoint.infSlope (by rw [eq_neg_of_add_eq_zero_right hp, neg_neg]))

private lemma eq_infSlope_of_mem_lineInf_mem_slope {p : ProjPoint R} {s b : R}
    (hinf : p ∈ (ProjLine.lineInf : ProjLine R)) (hsl : p ∈ ProjLine.slope (-s) b) :
    p = .infSlope s := by
  rcases mem_lineInf_cases hinf with rfl | ⟨t, rfl⟩
  · simp at hsl
  · simp only [infSlope_mem_slope] at hsl
    exact congrArg ProjPoint.infSlope (by rw [eq_neg_of_add_eq_zero_right hsl, neg_neg])

private lemma collinear_infVert_affine_affine {x₁ y₁ x₂ y₂ : R}
    (h : Collinear (ProjLine R) (.affine x₁ y₁) (.affine x₂ y₂) .infVert) : x₁ = x₂ := by
  rw [collinear_iff] at h
  obtain ⟨l, h1, h2, h3⟩ := h
  cases l with
  | slope _ _ => simp at h3
  | lineInf => simp at h1
  | vert c =>
    simp only [affine_mem_vert] at h1 h2
    exact (eq_neg_of_add_eq_zero_left h1).trans (eq_neg_of_add_eq_zero_left h2).symm

private lemma collinear_infVert_infSlope_left {s : R} {Y : ProjPoint R}
    (h : Collinear (ProjLine R) (.infSlope s) Y .infVert) :
    Y ∈ (ProjLine.lineInf : ProjLine R) := by
  rw [collinear_iff] at h
  obtain ⟨l, h1, h2, h3⟩ := h
  cases l with
  | slope _ _ => simp at h3
  | vert _ => simp at h1
  | lineInf => exact h2

private lemma collinear_infVert_affine_mem_lineInf {x y : R} {Y : ProjPoint R}
    (h : Collinear (ProjLine R) (.affine x y) Y .infVert)
    (hY : Y ∈ (ProjLine.lineInf : ProjLine R)) : Y = .infVert := by
  cases Y with
  | affine _ _ => simp at hY
  | infSlope s => exact False.elim (by simpa using collinear_infVert_infSlope_left h.perm12)
  | infVert => rfl

private lemma sideBC_inter_lineInf_of_vertex_infSlope
    {X₁ X₂ : ProjPoint R} {l₂ sBC₁ sBC₂ : ProjLine R} {s b₂ : R}
    (hX₁ : X₁ = .infSlope s) (hX₂ : X₂ ∈ l₂) (hl₂ : l₂ = .slope (-s) b₂)
    (hcoll : Collinear (ProjLine R) X₁ X₂ .infVert)
    (hmem₁ : X₁ ∈ sBC₁) (hmem₂ : X₂ ∈ sBC₂) :
    ∃ P₀ : ProjPoint R, P₀ ∈ sBC₁ ∧ P₀ ∈ sBC₂ ∧ P₀ ∈ (ProjLine.lineInf : ProjLine R) := by
  have hX₂eq : X₂ = .infSlope s := eq_infSlope_of_mem_lineInf_mem_slope
    (collinear_infVert_infSlope_left (hX₁ ▸ hcoll)) (hl₂ ▸ hX₂)
  exact ⟨.infSlope s, hX₁ ▸ hmem₁, hX₂eq ▸ hmem₂, infSlope_mem_lineInf s⟩

end MoufangHelpers

section MoufangProof

variable {R : Type*} [NonAssocRing R] [NonAssocRing.IsDivisionRing R] [IsAlternative R]

private lemma perm23_sides {A B C : ProjPoint R} (h : IsTriangle (ProjLine R) A B C) :
    h.perm23.sideAB = h.sideAC ∧ h.perm23.sideAC = h.sideAB ∧ h.perm23.sideBC = h.sideBC :=
  ⟨(h.perm23.sideAB_eq_iff).mpr ⟨h.mem_sideAC_left, h.mem_sideAC_right⟩,
   (h.perm23.sideAC_eq_iff).mpr ⟨h.mem_sideAB_left, h.mem_sideAB_right⟩,
   (h.perm23.sideBC_eq_iff).mpr ⟨h.mem_sideBC_right, h.mem_sideBC_left⟩⟩

private lemma sideBC_inter_lineInf_of_vert_lineInf_contra
    {A₁ B₁ C₁ A₂ B₂ C₂ : ProjPoint R} {q c₂ : R}
    (h₁ : IsTriangle (ProjLine R) A₁ B₁ C₁) (h₂ : IsTriangle (ProjLine R) A₂ B₂ C₂)
    (hCA : Collinear (ProjLine R) A₁ A₂ .infVert)
    (hCC : Collinear (ProjLine R) C₁ C₂ .infVert)
    (hs1AB : h₁.sideAB = .lineInf) (hs2AB : h₂.sideAB = .vert c₂)
    (hQ₁ : ProjPoint.infSlope q ∈ h₁.sideAC) (hQ₂ : ProjPoint.infSlope q ∈ h₂.sideAC) :
    False := by
  have hC₁_not_inf : C₁ ∉ (ProjLine.lineInf : ProjLine R) := hs1AB ▸ h₁.not_mem_sideAB
  obtain ⟨xC₁, yC₁, hC₁eq⟩ := not_mem_lineInf_affine hC₁_not_inf
  rcases mem_of_mem_infSlope hQ₁ with heq | ⟨b₁, hb₁⟩
  · exact hC₁_not_inf (heq ▸ h₁.mem_sideAC_right)
  have hA₁eq : A₁ = .infSlope q :=
    eq_infSlope_of_mem_lineInf_mem_slope (hs1AB ▸ h₁.mem_sideAB_left) (hb₁ ▸ h₁.mem_sideAC_left)
  rcases mem_lineInf_cases (collinear_infVert_infSlope_left (hA₁eq ▸ hCA)) with hA₂eq | ⟨s, hs⟩
  · have hs2AC : h₂.sideAC = .lineInf := PartialLinear.eq_of_ne_point
      (infVert_ne_infSlope q) (hA₂eq ▸ h₂.mem_sideAC_left) hQ₂
      infVert_mem_lineInf (infSlope_mem_lineInf q)
    have hC₂eq : C₂ = .infVert :=
      collinear_infVert_affine_mem_lineInf (hC₁eq ▸ hCC) (hs2AC ▸ h₂.mem_sideAC_right)
    exact h₂.ne₁₃ (hA₂eq.trans hC₂eq.symm)
  · exact (infSlope_mem_vert s c₂).mp (hs ▸ hs2AB ▸ h₂.mem_sideAB_left)

private lemma sideBC_inter_lineInf_of_vert_vert
    {A₁ B₁ C₁ A₂ B₂ C₂ : ProjPoint R} {q c₁ c₂ : R} (hc : c₁ ≠ c₂)
    (h₁ : IsTriangle (ProjLine R) A₁ B₁ C₁) (h₂ : IsTriangle (ProjLine R) A₂ B₂ C₂)
    (hpersp : CentrallyPerspectiveFrom (ProjPoint R) (ProjLine R) h₁ h₂ .infVert)
    (hs1AB : h₁.sideAB = .vert c₁) (hs2AB : h₂.sideAB = .vert c₂)
    (hQ₁ : ProjPoint.infSlope q ∈ h₁.sideAC) (hQ₂ : ProjPoint.infSlope q ∈ h₂.sideAC)
    (hA₁A₂ : A₁ ≠ A₂) (hA₁eq : A₁ = .infVert) :
    ∃ P₀ : ProjPoint R, P₀ ∈ h₁.sideBC ∧ P₀ ∈ h₂.sideBC ∧
      P₀ ∈ (ProjLine.lineInf : ProjLine R) := by
  rcases mem_vert_cases (hs2AB ▸ h₂.mem_sideAB_left) with hA₂V | ⟨yA₂, hA₂eq⟩
  · exact False.elim (hA₁A₂ (hA₁eq.trans hA₂V.symm))
  rcases mem_vert_cases (hs1AB ▸ h₁.mem_sideAB_right) with hB₁V | ⟨yB₁, hB₁eq⟩
  · exact False.elim (h₁.ne₁₂ (hA₁eq.trans hB₁V.symm))
  have hB₂eq : B₂ = .infVert := by
    rcases mem_vert_cases (hs2AB ▸ h₂.mem_sideAB_right) with hV | ⟨yB₂, hB₂⟩
    · exact hV
    · exact False.elim (hc (neg_inj.mp <|
        collinear_infVert_affine_affine (hB₁eq ▸ hB₂ ▸ hpersp.2.1)))
  have hs1AC : h₁.sideAC = .lineInf := PartialLinear.eq_of_ne_point (infVert_ne_infSlope q)
    (hA₁eq ▸ h₁.mem_sideAC_left) hQ₁ infVert_mem_lineInf (infSlope_mem_lineInf q)
  have hC₁_inf : C₁ ∈ (ProjLine.lineInf : ProjLine R) := hs1AC ▸ h₁.mem_sideAC_right
  rcases mem_lineInf_cases hC₁_inf with hV | ⟨s₁, hC₁eq⟩
  · exact False.elim (h₁.ne₁₃ (hA₁eq.trans hV.symm))
  rcases mem_of_mem_infSlope hQ₂ with heq | ⟨b₂, hb₂⟩
  · exact False.elim ((affine_mem_lineInf (-c₂) yA₂).mp (hA₂eq ▸ heq ▸ h₂.mem_sideAC_left))
  have hC₂eq : C₂ = .infSlope q := eq_infSlope_of_mem_lineInf_mem_slope
    (collinear_infVert_infSlope_left (hC₁eq ▸ hpersp.2.2)) (hb₂ ▸ h₂.mem_sideAC_right)
  have hs2BC : h₂.sideBC = .lineInf := PartialLinear.eq_of_ne_point (infVert_ne_infSlope q)
    (hB₂eq ▸ h₂.mem_sideBC_left) (hC₂eq ▸ h₂.mem_sideBC_right)
    infVert_mem_lineInf (infSlope_mem_lineInf q)
  exact ⟨C₁, h₁.mem_sideBC_right, hs2BC ▸ hC₁_inf, hC₁_inf⟩

private lemma sideBC_inter_lineInf_of_infVert_infSlope
    {A₁ B₁ C₁ A₂ B₂ C₂ : ProjPoint R} {q : R}
    (h₁ : IsTriangle (ProjLine R) A₁ B₁ C₁) (h₂ : IsTriangle (ProjLine R) A₂ B₂ C₂)
    (hpersp : CentrallyPerspectiveFrom (ProjPoint R) (ProjLine R) h₁ h₂ .infVert)
    (hAB : h₁.sideAB ≠ h₂.sideAB) (hAC : h₁.sideAC ≠ h₂.sideAC)
    (hR₁ : (ProjPoint.infVert : ProjPoint R) ∈ h₁.sideAB)
    (hR₂ : (ProjPoint.infVert : ProjPoint R) ∈ h₂.sideAB)
    (hQ₁ : ProjPoint.infSlope q ∈ h₁.sideAC) (hQ₂ : ProjPoint.infSlope q ∈ h₂.sideAC) :
    ∃ P₀ : ProjPoint R, P₀ ∈ h₁.sideBC ∧ P₀ ∈ h₂.sideBC ∧
      P₀ ∈ (ProjLine.lineInf : ProjLine R) := by
  have hRQ : HasPoints.mkPoint (P := ProjPoint R) hAB ≠
      HasPoints.mkPoint (P := ProjPoint R) hAC := by
    rw [(mkPoint_eq_iff hAB).mpr ⟨hR₁, hR₂⟩, (mkPoint_eq_iff hAC).mpr ⟨hQ₁, hQ₂⟩]
    exact infVert_ne_infSlope q
  have hA₁A₂ : A₁ ≠ A₂ := (mkPoint_sideAB_ne_sideAC_iff hAB hAC).mp hRQ
  rcases mem_of_mem_infVert hR₁ with hs1 | ⟨c₁, hc₁⟩ <;>
  rcases mem_of_mem_infVert hR₂ with hs2 | ⟨c₂, hc₂⟩
  · exact False.elim (hAB (hs1.trans hs2.symm))
  · exact False.elim (sideBC_inter_lineInf_of_vert_lineInf_contra h₁ h₂ hpersp.1 hpersp.2.2
      hs1 hc₂ hQ₁ hQ₂)
  · exact False.elim (sideBC_inter_lineInf_of_vert_lineInf_contra h₂ h₁ hpersp.1.perm12
      hpersp.2.2.perm12 hs2 hc₁ hQ₂ hQ₁)
  · have hc : c₁ ≠ c₂ := fun heq ↦ hAB (hc₁.trans (heq ▸ hc₂.symm))
    rcases mem_vert_cases (hc₁ ▸ h₁.mem_sideAB_left) with hA₁ | ⟨y₁, hA₁⟩
    · exact sideBC_inter_lineInf_of_vert_vert hc h₁ h₂ hpersp hc₁ hc₂ hQ₁ hQ₂ hA₁A₂ hA₁
    · rcases mem_vert_cases (hc₂ ▸ h₂.mem_sideAB_left) with hA₂ | ⟨y₂, hA₂⟩
      · obtain ⟨P₀, h2, h1, hinf⟩ := sideBC_inter_lineInf_of_vert_vert hc.symm h₂ h₁
          hpersp.symm hc₂ hc₁ hQ₂ hQ₁ hA₁A₂.symm hA₂
        exact ⟨P₀, h1, h2, hinf⟩
      · exact False.elim (hc (neg_inj.mp (collinear_infVert_affine_affine (hA₁ ▸ hA₂ ▸ hpersp.1))))

private lemma sideBC_inter_lineInf_of_sideAB_lineInf
    {A₁ B₁ C₁ A₂ B₂ C₂ : ProjPoint R} {r q : R} (hrq : r ≠ q)
    (h₁ : IsTriangle (ProjLine R) A₁ B₁ C₁) (h₂ : IsTriangle (ProjLine R) A₂ B₂ C₂)
    (hpersp : CentrallyPerspectiveFrom (ProjPoint R) (ProjLine R) h₁ h₂ .infVert)
    (hAB : h₁.sideAB ≠ h₂.sideAB) (hs1AB : h₁.sideAB = .lineInf)
    (hR₂ : ProjPoint.infSlope r ∈ h₂.sideAB)
    (hQ₁ : ProjPoint.infSlope q ∈ h₁.sideAC) (hQ₂ : ProjPoint.infSlope q ∈ h₂.sideAC) :
    ∃ P₀ : ProjPoint R, P₀ ∈ h₁.sideBC ∧ P₀ ∈ h₂.sideBC ∧
      P₀ ∈ (ProjLine.lineInf : ProjLine R) := by
  have hC₁_not_inf : C₁ ∉ (ProjLine.lineInf : ProjLine R) := hs1AB ▸ h₁.not_mem_sideAB
  obtain ⟨xC₁, yC₁, hC₁eq⟩ := not_mem_lineInf_affine hC₁_not_inf
  rcases mem_of_mem_infSlope hQ₁ with heq | ⟨bAC₁, hbAC₁⟩
  · exact False.elim (hC₁_not_inf (heq ▸ h₁.mem_sideAC_right))
  have hA₁eq : A₁ = .infSlope q :=
    eq_infSlope_of_mem_lineInf_mem_slope (hs1AB ▸ h₁.mem_sideAB_left) (hbAC₁ ▸ h₁.mem_sideAC_left)
  rcases mem_of_mem_infSlope hR₂ with heq | ⟨bAB₂, hbAB₂⟩
  · exact False.elim (hAB (hs1AB.trans heq.symm))
  have hA₂eq : A₂ = .infSlope r := eq_infSlope_of_mem_lineInf_mem_slope
    (collinear_infVert_infSlope_left (hA₁eq ▸ hpersp.1)) (hbAB₂ ▸ h₂.mem_sideAB_left)
  rcases mem_slope_neg_cases (hbAB₂ ▸ h₂.mem_sideAB_right) with hB₂s | ⟨xB₂, yB₂, hB₂eq⟩
  · exact False.elim (h₂.ne₁₂ (hA₂eq.trans hB₂s.symm))
  have hB₁eq : B₁ = .infVert :=
    collinear_infVert_affine_mem_lineInf (hB₂eq ▸ hpersp.2.1.perm12) (hs1AB ▸ h₁.mem_sideAB_right)
  have hs2AC : h₂.sideAC = .lineInf := PartialLinear.eq_of_ne_point
    (fun heq ↦ hrq (infSlope_inj heq)) (hA₂eq ▸ h₂.mem_sideAC_left) hQ₂
    (infSlope_mem_lineInf r) (infSlope_mem_lineInf q)
  have hC₂eq : C₂ = .infVert :=
    collinear_infVert_affine_mem_lineInf (hC₁eq ▸ hpersp.2.2) (hs2AC ▸ h₂.mem_sideAC_right)
  have h1BC : (ProjPoint.infVert : ProjPoint R) ∈ h₁.sideBC := by
    rw [(h₁.sideBC_eq_iff).mpr ⟨hB₁eq ▸ infVert_mem_vert (-xC₁), by simp [hC₁eq]⟩]; simp
  have h2BC : (ProjPoint.infVert : ProjPoint R) ∈ h₂.sideBC := by
    rw [(h₂.sideBC_eq_iff).mpr ⟨by simp [hB₂eq], hC₂eq ▸ infVert_mem_vert (-xB₂)⟩]; simp
  exact ⟨.infVert, h1BC, h2BC, infVert_mem_lineInf⟩

private lemma sideBC_inter_lineInf_of_all_slope_interior
    {A₁ B₁ C₁ A₂ B₂ C₂ : ProjPoint R} {r q bAB₁ bAB₂ bAC₁ bAC₂ : R}
    (h₁ : IsTriangle (ProjLine R) A₁ B₁ C₁) (h₂ : IsTriangle (ProjLine R) A₂ B₂ C₂)
    (hs1AB : h₁.sideAB = .slope (-r) bAB₁) (hs2AB : h₂.sideAB = .slope (-r) bAB₂)
    (hs1AC : h₁.sideAC = .slope (-q) bAC₁) (hs2AC : h₂.sideAC = .slope (-q) bAC₂)
    (xA xB xC yA₁ yA₂ yB₁ yB₂ yC₁ yC₂ : R)
    (hA₁ : A₁ = .affine xA yA₁) (hA₂ : A₂ = .affine xA yA₂)
    (hB₁ : B₁ = .affine xB yB₁) (hB₂ : B₂ = .affine xB yB₂)
    (hC₁ : C₁ = .affine xC yC₁) (hC₂ : C₂ = .affine xC yC₂) :
    ∃ P₀ : ProjPoint R, P₀ ∈ h₁.sideBC ∧ P₀ ∈ h₂.sideBC ∧
      P₀ ∈ (ProjLine.lineInf : ProjLine R) := by
  by_cases hxBC : xB = xC
  · have hs1BC : h₁.sideBC = .vert (-xB) :=
      (h₁.sideBC_eq_iff).mpr ⟨by simp [hB₁], by simp [hC₁, hxBC]⟩
    have hs2BC : h₂.sideBC = .vert (-xB) :=
      (h₂.sideBC_eq_iff).mpr ⟨by simp [hB₂], by simp [hC₂, hxBC]⟩
    exact ⟨.infVert, hs1BC ▸ infVert_mem_vert (-xB), hs2BC ▸ infVert_mem_vert (-xB),
      infVert_mem_lineInf⟩
  · have hslope_diff : ∀ {p₁ p₂ : ProjPoint R} {l : ProjLine R} {x₁ y₁ x₂ y₂ s b : R},
        p₁ = .affine x₁ y₁ → p₂ = .affine x₂ y₂ → l = .slope s b →
        p₁ ∈ l → p₂ ∈ l → y₁ - y₂ = -(x₁ - x₂) * s :=
      fun {p₁ p₂ l x₁ y₁ x₂ y₂ s b} hp hq hl hpl hql ↦ by
        rw [hp, hl, affine_mem_slope] at hpl; rw [hq, hl, affine_mem_slope] at hql
        have hd : (x₁ - x₂) * s + (y₁ - y₂) = 0 := by
          rw [sub_mul]
          calc x₁ * s - x₂ * s + (y₁ - y₂) = (x₁ * s + y₁ + b) - (x₂ * s + y₂ + b) := by abel
            _ = 0 := by rw [hpl, hql, sub_self]
        rw [eq_neg_of_add_eq_zero_right hd, neg_mul]
    have hBC_y : yB₁ - yC₁ = yB₂ - yC₂ := by
      calc yB₁ - yC₁ = (yA₁ - yC₁) - (yA₁ - yB₁) := by abel
        _ = -(xA - xC) * (-q) - -(xA - xB) * (-r) := by
          rw [hslope_diff hA₁ hC₁ hs1AC h₁.mem_sideAC_left h₁.mem_sideAC_right,
            hslope_diff hA₁ hB₁ hs1AB h₁.mem_sideAB_left h₁.mem_sideAB_right]
        _ = (yA₂ - yC₂) - (yA₂ - yB₂) := by
          rw [hslope_diff hA₂ hC₂ hs2AC h₂.mem_sideAC_left h₂.mem_sideAC_right,
            hslope_diff hA₂ hB₂ hs2AB h₂.mem_sideAB_left h₂.mem_sideAB_right]
        _ = yB₂ - yC₂ := by abel
    have hBC_slope : ∀ {p₁ p₂ : ProjPoint R} {l : ProjLine R} {y₁ y₂ : R},
        p₁ = .affine xB y₁ → p₂ = .affine xC y₂ → p₁ ∈ l → p₂ ∈ l → ∃ a b : R, l = .slope a b :=
      fun {p₁ p₂ l y₁ y₂} hp hq hpl hql ↦ by
        cases l with
        | slope a b => exact ⟨a, b, rfl⟩
        | lineInf => exact False.elim ((affine_mem_lineInf xB _).mp (hp ▸ hpl))
        | vert c =>
          rw [hp, affine_mem_vert] at hpl; rw [hq, affine_mem_vert] at hql
          exact False.elim (hxBC ((eq_neg_of_add_eq_zero_left hpl).trans
            (eq_neg_of_add_eq_zero_left hql).symm))
    obtain ⟨a₁, b₁, hs1BC⟩ := hBC_slope hB₁ hC₁ h₁.mem_sideBC_left h₁.mem_sideBC_right
    obtain ⟨a₂, b₂, hs2BC⟩ := hBC_slope hB₂ hC₂ h₂.mem_sideBC_left h₂.mem_sideBC_right
    have ha_eq : a₁ = a₂ := by
      refine mul_left_cancel₀ (sub_ne_zero.mpr hxBC) ?_
      have heq1 : -(xB - xC) * a₁ = -(xB - xC) * a₂ :=
        (hslope_diff hB₁ hC₁ hs1BC h₁.mem_sideBC_left h₁.mem_sideBC_right).symm.trans
          (hBC_y.trans (hslope_diff hB₂ hC₂ hs2BC h₂.mem_sideBC_left h₂.mem_sideBC_right))
      rwa [neg_mul, neg_mul, neg_inj] at heq1
    exact ⟨.infSlope (-a₁), by rw [hs1BC]; simp, by rw [hs2BC, ha_eq]; simp, infSlope_mem_lineInf _⟩

private lemma sideBC_inter_lineInf_of_infSlope_infSlope
    {A₁ B₁ C₁ A₂ B₂ C₂ : ProjPoint R} {r q : R} (hrq : r ≠ q)
    (h₁ : IsTriangle (ProjLine R) A₁ B₁ C₁) (h₂ : IsTriangle (ProjLine R) A₂ B₂ C₂)
    (hpersp : CentrallyPerspectiveFrom (ProjPoint R) (ProjLine R) h₁ h₂ .infVert)
    (hAB : h₁.sideAB ≠ h₂.sideAB) (hAC : h₁.sideAC ≠ h₂.sideAC)
    (hR₁ : ProjPoint.infSlope r ∈ h₁.sideAB) (hR₂ : ProjPoint.infSlope r ∈ h₂.sideAB)
    (hQ₁ : ProjPoint.infSlope q ∈ h₁.sideAC) (hQ₂ : ProjPoint.infSlope q ∈ h₂.sideAC) :
    ∃ P₀ : ProjPoint R, P₀ ∈ h₁.sideBC ∧ P₀ ∈ h₂.sideBC ∧
      P₀ ∈ (ProjLine.lineInf : ProjLine R) := by
  rcases mem_of_mem_infSlope hR₁ with hs1AB | ⟨bAB₁, hs1AB⟩
  · exact sideBC_inter_lineInf_of_sideAB_lineInf hrq h₁ h₂ hpersp hAB hs1AB hR₂ hQ₁ hQ₂
  rcases mem_of_mem_infSlope hR₂ with hs2AB | ⟨bAB₂, hs2AB⟩
  · obtain ⟨P₀, h2, h1, hinf⟩ := sideBC_inter_lineInf_of_sideAB_lineInf hrq h₂ h₁
      hpersp.symm hAB.symm hs2AB hR₁ hQ₂ hQ₁
    exact ⟨P₀, h1, h2, hinf⟩
  obtain ⟨p1ab, p1ac, p1bc⟩ := perm23_sides h₁
  obtain ⟨p2ab, p2ac, p2bc⟩ := perm23_sides h₂
  rcases mem_of_mem_infSlope hQ₁ with hs1AC | ⟨bAC₁, hs1AC⟩
  · obtain ⟨P₀, hP1, hP2, hPinf⟩ := sideBC_inter_lineInf_of_sideAB_lineInf hrq.symm h₁.perm23
      h₂.perm23 ⟨hpersp.1, hpersp.2.2, hpersp.2.1⟩ (p1ab ▸ p2ab ▸ hAC) (p1ab.trans hs1AC)
      (p2ab ▸ hQ₂) (p1ac ▸ hR₁) (p2ac ▸ hR₂)
    exact ⟨P₀, p1bc ▸ hP1, p2bc ▸ hP2, hPinf⟩
  rcases mem_of_mem_infSlope hQ₂ with hs2AC | ⟨bAC₂, hs2AC⟩
  · obtain ⟨P₀, hP2, hP1, hPinf⟩ := sideBC_inter_lineInf_of_sideAB_lineInf hrq.symm h₂.perm23
      h₁.perm23 ⟨hpersp.1.perm12, hpersp.2.2.perm12, hpersp.2.1.perm12⟩ (p1ab ▸ p2ab ▸ hAC.symm)
      (p2ab.trans hs2AC) (p1ab ▸ hQ₁) (p2ac ▸ hR₂) (p1ac ▸ hR₁)
    exact ⟨P₀, p1bc ▸ hP1, p2bc ▸ hP2, hPinf⟩
  have hA_aff : ∀ {A : ProjPoint R} {b₁ b₂ : R},
      A ∈ ProjLine.slope (-r) b₁ → A ∈ ProjLine.slope (-q) b₂ → ∃ x y : R, A = .affine x y :=
    fun hA1 hA2 ↦ by
      rcases mem_slope_neg_cases hA1 with rfl | haff
      · simp only [infSlope_mem_slope] at hA2
        exact False.elim (hrq (by rw [eq_neg_of_add_eq_zero_right hA2, neg_neg]))
      · exact haff
  obtain ⟨xA₁, yA₁, hA₁eq⟩ :=
    hA_aff (hs1AB ▸ h₁.mem_sideAB_left) (hs1AC ▸ h₁.mem_sideAC_left)
  obtain ⟨xA₂, yA₂, hA₂eq⟩ :=
    hA_aff (hs2AB ▸ h₂.mem_sideAB_left) (hs2AC ▸ h₂.mem_sideAC_left)
  have hxA : xA₁ = xA₂ := collinear_infVert_affine_affine (hA₁eq ▸ hA₂eq ▸ hpersp.1)
  rcases mem_slope_neg_cases (hs1AB ▸ h₁.mem_sideAB_right) with hB1 | ⟨xB₁, yB₁, hB₁eq⟩
  · exact sideBC_inter_lineInf_of_vertex_infSlope hB1 h₂.mem_sideAB_right hs2AB hpersp.2.1
      h₁.mem_sideBC_left h₂.mem_sideBC_left
  rcases mem_slope_neg_cases (hs2AB ▸ h₂.mem_sideAB_right) with hB2 | ⟨xB₂, yB₂, hB₂eq⟩
  · obtain ⟨P₀, h2, h1, hinf⟩ := sideBC_inter_lineInf_of_vertex_infSlope hB2 h₁.mem_sideAB_right
      hs1AB hpersp.2.1.perm12 h₂.mem_sideBC_left h₁.mem_sideBC_left
    exact ⟨P₀, h1, h2, hinf⟩
  rcases mem_slope_neg_cases (hs1AC ▸ h₁.mem_sideAC_right) with hC1 | ⟨xC₁, yC₁, hC₁eq⟩
  · exact sideBC_inter_lineInf_of_vertex_infSlope hC1 h₂.mem_sideAC_right hs2AC hpersp.2.2
      h₁.mem_sideBC_right h₂.mem_sideBC_right
  rcases mem_slope_neg_cases (hs2AC ▸ h₂.mem_sideAC_right) with hC2 | ⟨xC₂, yC₂, hC₂eq⟩
  · obtain ⟨P₀, h2, h1, hinf⟩ := sideBC_inter_lineInf_of_vertex_infSlope hC2 h₁.mem_sideAC_right
      hs1AC hpersp.2.2.perm12 h₂.mem_sideBC_right h₁.mem_sideBC_right
    exact ⟨P₀, h1, h2, hinf⟩
  have hxB : xB₁ = xB₂ := collinear_infVert_affine_affine (hB₁eq ▸ hB₂eq ▸ hpersp.2.1)
  have hxC : xC₁ = xC₂ := collinear_infVert_affine_affine (hC₁eq ▸ hC₂eq ▸ hpersp.2.2)
  exact sideBC_inter_lineInf_of_all_slope_interior h₁ h₂ hs1AB hs2AB hs1AC hs2AC
    xA₁ xB₁ xC₁ yA₁ yA₂ yB₁ yB₂ yC₁ yC₂ hA₁eq (hxA ▸ hA₂eq) hB₁eq (hxB ▸ hB₂eq)
    hC₁eq (hxC ▸ hC₂eq)

private lemma littleDesargues_normalized
    {A₁ B₁ C₁ A₂ B₂ C₂ : ProjPoint R}
    (h₁ : IsTriangle (ProjLine R) A₁ B₁ C₁) (h₂ : IsTriangle (ProjLine R) A₂ B₂ C₂)
    (hpersp : CentrallyPerspectiveFrom (ProjPoint R) (ProjLine R) h₁ h₂ .infVert)
    (hAB : h₁.sideAB ≠ h₂.sideAB) (hAC : h₁.sideAC ≠ h₂.sideAC)
    (hRQ : HasPoints.mkPoint (P := ProjPoint R) hAB ≠ HasPoints.mkPoint (P := ProjPoint R) hAC)
    (hline : HasLines.mkLine (L := ProjLine R) hRQ = .lineInf) :
    ∃ l : ProjLine R, AxiallyPerspectiveFrom (ProjPoint R) (ProjLine R) h₁ h₂ l := by
  set R₀ := HasPoints.mkPoint (P := ProjPoint R) hAB
  set Q := HasPoints.mkPoint (P := ProjPoint R) hAC
  have hRax : R₀ ∈ h₁.sideAB ∧ R₀ ∈ h₂.sideAB := HasPoints.mkPoint_ax (P := ProjPoint R) hAB
  have hQax : Q ∈ h₁.sideAC ∧ Q ∈ h₂.sideAC := HasPoints.mkPoint_ax (P := ProjPoint R) hAC
  have hRQax := HasLines.mkLine_ax (L := ProjLine R) hRQ
  have hR_inf : R₀ ∈ (ProjLine.lineInf : ProjLine R) := hline ▸ hRQax.1
  have hQ_inf : Q ∈ (ProjLine.lineInf : ProjLine R) := hline ▸ hRQax.2
  have hP_exists : ∃ P₀ : ProjPoint R,
      P₀ ∈ h₁.sideBC ∧ P₀ ∈ h₂.sideBC ∧ P₀ ∈ (ProjLine.lineInf : ProjLine R) := by
    rcases mem_lineInf_cases hR_inf with hRV | ⟨r, hRr⟩ <;>
    rcases mem_lineInf_cases hQ_inf with hQV | ⟨q, hQq⟩
    · exact False.elim (hRQ (hRV.trans hQV.symm))
    · exact sideBC_inter_lineInf_of_infVert_infSlope h₁ h₂ hpersp hAB hAC
        (hRV ▸ hRax.1) (hRV ▸ hRax.2) (hQq ▸ hQax.1) (hQq ▸ hQax.2)
    · obtain ⟨p1ab, p1ac, p1bc⟩ := perm23_sides h₁
      obtain ⟨p2ab, p2ac, p2bc⟩ := perm23_sides h₂
      obtain ⟨P₀, hP1, hP2, hPinf⟩ := sideBC_inter_lineInf_of_infVert_infSlope h₁.perm23 h₂.perm23
        ⟨hpersp.1, hpersp.2.2, hpersp.2.1⟩ (p1ab ▸ p2ab ▸ hAC) (p1ac ▸ p2ac ▸ hAB)
        (p1ab ▸ hQV ▸ hQax.1) (p2ab ▸ hQV ▸ hQax.2) (p1ac ▸ hRr ▸ hRax.1) (p2ac ▸ hRr ▸ hRax.2)
      exact ⟨P₀, p1bc ▸ hP1, p2bc ▸ hP2, hPinf⟩
    · refine sideBC_inter_lineInf_of_infSlope_infSlope (fun heq ↦ hRQ ?_) h₁ h₂ hpersp hAB hAC
        (hRr ▸ hRax.1) (hRr ▸ hRax.2) (hQq ▸ hQax.1) (hQq ▸ hQax.2)
      rw [hRr, hQq, heq]
  exact ⟨.lineInf, (axiallyPerspectiveFrom_iff).mpr
    ⟨⟨R₀, hRax.1, hRax.2, hR_inf⟩, ⟨Q, hQax.1, hQax.2, hQ_inf⟩, hP_exists⟩⟩

variable (R) in
/-- **Moufang theorem for $\mathbb{P}^2(R)$**: the projective plane over any alternative division
ring `R` satisfies the little Desargues property `(D10)`. -/
theorem littleDesarguesProperty_projPlane :
    LittleDesarguesProperty (ProjPoint R) (ProjLine R) := by
  intro A₁ B₁ C₁ A₂ B₂ C₂ h₁ h₂ O hpersp hAB hAC hRQ hO
  obtain ⟨g, hgO, hgm⟩ := exists_collineation_infVert_lineInf O (HasLines.mkLine hRQ) hO
  let e : Iso (ProjPoint R) (ProjLine R) (ProjPoint R) (ProjLine R) := g.toIso
  have h₁' := (Iso.isTriangle_iff e).mpr h₁
  have h₂' := (Iso.isTriangle_iff e).mpr h₂
  have hpersp' : CentrallyPerspectiveFrom (ProjPoint R) (ProjLine R) h₁' h₂' .infVert :=
    hgO ▸ (Iso.centrallyPerspectiveFrom_iff e).mpr hpersp
  have hAB' : h₁'.sideAB ≠ h₂'.sideAB := by
    rw [← Iso.sideAB_eq e h₁, ← Iso.sideAB_eq e h₂]
    exact e.lineEquiv.injective.ne hAB
  have hAC' : h₁'.sideAC ≠ h₂'.sideAC := by
    rw [← Iso.sideAC_eq e h₁, ← Iso.sideAC_eq e h₂]
    exact e.lineEquiv.injective.ne hAC
  have hRQ1 : e.pointEquiv (HasPoints.mkPoint hAB) = HasPoints.mkPoint (P := ProjPoint R) hAB' :=
    (Iso.mkPoint_eq e hAB).trans (mkPoint_congr (Iso.sideAB_eq e h₁) (Iso.sideAB_eq e h₂) _ hAB')
  have hRQ2 : e.pointEquiv (HasPoints.mkPoint hAC) = HasPoints.mkPoint (P := ProjPoint R) hAC' :=
    (Iso.mkPoint_eq e hAC).trans (mkPoint_congr (Iso.sideAC_eq e h₁) (Iso.sideAC_eq e h₂) _ hAC')
  have hRQ' : HasPoints.mkPoint (P := ProjPoint R) hAB' ≠
      HasPoints.mkPoint (P := ProjPoint R) hAC' := hRQ1 ▸ hRQ2 ▸ e.pointEquiv.injective.ne hRQ
  have hline : HasLines.mkLine (L := ProjLine R) hRQ' = .lineInf := by
    have hmk : e.lineEquiv (HasLines.mkLine hRQ) = HasLines.mkLine (L := ProjLine R) hRQ' :=
      (Iso.mkLine_eq e hRQ).trans (mkLine_congr (L := ProjLine R) hRQ1 hRQ2 _ hRQ')
    rw [← hmk]; exact hgm
  obtain ⟨l', hl'⟩ := littleDesargues_normalized h₁' h₂' hpersp' hAB' hAC' hRQ' hline
  refine ⟨e.lineEquiv.symm l', (Iso.axiallyPerspectiveFrom_iff e).mp ?_⟩
  simpa only [Equiv.apply_symm_apply] using hl'

variable (R) in
/-- The projective plane $\mathbb{P}^2(R)$ over any alternative division ring `R` is a Moufang
plane. -/
theorem isMoufangPlane_projPlane : IsMoufangPlane (ProjPoint R) (ProjLine R) := by
  rw [isMoufangPlane_def]
  exact littleDesarguesProperty_projPlane R

variable (R) in
/-- The projective plane $\mathbb{P}^2(R)$ over any alternative division ring `R` satisfies
property `(D9)`. -/
theorem d9Property_projPlane : D9Property (ProjPoint R) (ProjLine R) :=
  d9Property_of_littleDesarguesProperty (littleDesarguesProperty_projPlane R)

end MoufangProof

/-! ### 5. Sanity witness on `ℚ` -/

section RationalWitness

/-- Over `ℚ`, $\mathbb{P}^2(\mathbb{Q})$ is a Moufang plane. -/
theorem isMoufangPlane_projPlane_rat : IsMoufangPlane (ProjPoint ℚ) (ProjLine ℚ) :=
  isMoufangPlane_projPlane ℚ

/-- Non-vacuity witness on $\mathbb{P}^2(\mathbb{Q})$: `affine 0 0 ∉ lineInf`, `infVert ∈ lineInf`,
and `(affine 0 0, affine 1 0, affine 0 1)` forms a non-degenerate triangle. -/
theorem projPlane_rat_nonvacuous :
    ProjPoint.affine (0 : ℚ) 0 ∉ (ProjLine.lineInf : ProjLine ℚ) ∧
    (ProjPoint.infVert : ProjPoint ℚ) ∈ (ProjLine.lineInf : ProjLine ℚ) ∧
    IsTriangle (ProjLine ℚ) (ProjPoint.affine (0 : ℚ) 0)
      (ProjPoint.affine 1 0) (ProjPoint.affine 0 1) := by
  refine ⟨by simp, by simp, ?_⟩
  rw [isTriangle_iff, collinear_iff]
  rintro ⟨l, h1, h2, h3⟩
  cases l with
  | lineInf => simp at h1
  | vert c => simp only [affine_mem_vert] at h1 h2; linarith
  | slope a b => simp only [affine_mem_slope] at h1 h2 h3; linarith

end RationalWitness

end Papers.arxiv_2311_17209

end
