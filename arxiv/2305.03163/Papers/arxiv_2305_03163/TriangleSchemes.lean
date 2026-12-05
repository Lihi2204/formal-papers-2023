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

public import Papers.arxiv_2305_03163.IsoscelesFreePolish

import Mathlib.Tactic.FinCases

/-!
# Triangle Spaces, Metric Class Properties, and Ages

Formalization of triangles $T_{p, q, r}$, class distance sets, hereditariness, the amalgamation
property, and the finite age of a metric space from Section 4 of Christian Bargetz, Adam Bartoš,
Wiesław Kubiś, and Franz Luggin, *Homogeneous isosceles-free spaces* (`arXiv:2305.03163`,
`main.tex`, lines 209 and 972–985) in Lean under standard Lean
axioms.

## Main declarations

- `IsTriangle`, `isTriangle_def`, `IsNondegenerateTriangle`, `isNondegenerateTriangle_def`,
  `IsNondegenerateTriangle.isTriangle`, `isTriangle_dist`, `IsTriangle.swap₁₂`, `triDist`,
  `triDist_def`, `triDist_self`, `triDist_comm`, `triDist_nonneg`, `triDist_triangle`, `triSetoid`,
  `triDist_respects`, `TriangleSpace`, `TriangleSpace.ptA`, `TriangleSpace.ptB`,
  `TriangleSpace.ptC`, `TriangleSpace.eq_ptA_or_ptB_or_ptC`, `TriangleSpace.dist_mem`,
  `TriangleSpace.embedOfDist`, `TriangleSpace.isIsoscelesFree_iff`: triangles and $T_{p, q, r}$.
- `classDistSet`, `classDistSet_def`, `mem_classDistSet`, `nonneg_of_mem_classDistSet`,
  `IsHereditary`, `isHereditary_def`, `HasAP`, `hasAP_def`, `IsInAge`, `isInAge_def`,
  `isInAge_iff`, `uliftDownEmb`, `uliftEmb`, `dist_mem_class`, `isHereditary_isInAge`,
  `classDistSet_isInAge`, `hasAP_isInAge_of_homogeneous_isoscelesFree`: distance sets,
  hereditariness, the amalgamation property, and the finite age of a metric space.

## Source correspondence

- Triangles and $T_{p, q, r}$ (`main.tex` lines 974–981): `IsTriangle`,
  `IsNondegenerateTriangle`, `TriangleSpace`, `TriangleSpace.embedOfDist`,
  `TriangleSpace.isIsoscelesFree_iff`.
- Class distance set, hereditariness, and age (`main.tex` lines 209, 983–985): `classDistSet`,
  `IsHereditary`, `HasAP`, `IsInAge`, `isHereditary_isInAge`, `classDistSet_isInAge`,
  `hasAP_isInAge_of_homogeneous_isoscelesFree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

universe u v

/-! ### Triangles and the triangle space $T_{p, q, r}$ -/

section Triangles

/-- A triple `(p, q, r)` is a triangle if all entries are nonnegative and satisfy the triangle
inequalities. -/
def IsTriangle (p q r : ℝ) : Prop :=
  0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ p ≤ q + r ∧ q ≤ r + p ∧ r ≤ p + q

/-- Definitional expansion of `IsTriangle`. -/
theorem isTriangle_def (p q r : ℝ) :
    IsTriangle p q r = (0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ p ≤ q + r ∧ q ≤ r + p ∧ r ≤ p + q) := rfl

/-- A triple `(p, q, r)` is a nondegenerate triangle if all side lengths are strictly positive and
satisfy the triangle inequalities. -/
def IsNondegenerateTriangle (p q r : ℝ) : Prop :=
  0 < p ∧ 0 < q ∧ 0 < r ∧ p ≤ q + r ∧ q ≤ r + p ∧ r ≤ p + q

/-- Definitional expansion of `IsNondegenerateTriangle`. -/
theorem isNondegenerateTriangle_def (p q r : ℝ) :
    IsNondegenerateTriangle p q r =
      (0 < p ∧ 0 < q ∧ 0 < r ∧ p ≤ q + r ∧ q ≤ r + p ∧ r ≤ p + q) := rfl

/-- Every nondegenerate triangle is a triangle. -/
theorem IsNondegenerateTriangle.isTriangle {p q r : ℝ} (h : IsNondegenerateTriangle p q r) :
    IsTriangle p q r := ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Any three points in a pseudometric space form a triangle. -/
theorem isTriangle_dist {X : Type*} [PseudoMetricSpace X] (a b c : X) :
    IsTriangle (dist a b) (dist a c) (dist b c) :=
  ⟨dist_nonneg, dist_nonneg, dist_nonneg, by linarith [dist_triangle a c b, dist_comm b c],
    by linarith [dist_triangle a b c], by linarith [dist_triangle b a c, dist_comm b a]⟩

/-- Swapping the first two sides of a triangle yields a triangle. -/
theorem IsTriangle.swap₁₂ {p q r : ℝ} (h : IsTriangle p q r) : IsTriangle q p r :=
  ⟨h.2.1, h.1, h.2.2.1, by linarith [h.2.2.2.2.1], by linarith [h.2.2.2.1],
    by linarith [h.2.2.2.2.2]⟩

/-- Distance table on `Fin 3` with pairwise distances `p`, `q`, `r`. -/
def triDist (p q r : ℝ) (i j : Fin 3) : ℝ :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => p | 0, 2 | 2, 0 => q | 1, 2 | 2, 1 => r | _, _ => 0

/-- Definitional expansion of `triDist`. -/
theorem triDist_def (p q r : ℝ) (i j : Fin 3) :
    triDist p q r i j = match i.val, j.val with
      | 0, 1 | 1, 0 => p | 0, 2 | 2, 0 => q | 1, 2 | 2, 1 => r | _, _ => 0 := rfl

/-- Diagonal entries of `triDist` vanish. -/
theorem triDist_self (p q r : ℝ) (i : Fin 3) : triDist p q r i i = 0 := by fin_cases i <;> rfl

/-- `triDist` is symmetric. -/
theorem triDist_comm (p q r : ℝ) (i j : Fin 3) : triDist p q r i j = triDist p q r j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Every entry of `triDist` on a triangle is nonnegative. -/
theorem triDist_nonneg {p q r : ℝ} (h : IsTriangle p q r) (i j : Fin 3) :
    0 ≤ triDist p q r i j := by
  fin_cases i <;> fin_cases j <;> simp only [triDist] <;> linarith [h.1, h.2.1, h.2.2.1]

/-- `triDist` satisfies the triangle inequality whenever `IsTriangle p q r`. -/
theorem triDist_triangle {p q r : ℝ} (h : IsTriangle p q r) (i j k : Fin 3) :
    triDist p q r i k ≤ triDist p q r i j + triDist p q r j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [triDist] <;>
    linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]

/-- The separation equivalence relation on `Fin 3` identifying points at `triDist` zero. -/
def triSetoid (p q r : ℝ) (h : IsTriangle p q r) : Setoid (Fin 3) where
  r i j := triDist p q r i j = 0
  iseqv :=
    { refl := triDist_self p q r
      symm := fun {i j} hij ↦ (triDist_comm p q r j i).trans hij
      trans := fun {i j k} hij hjk ↦ le_antisymm
        ((triDist_triangle h i j k).trans (by rw [hij, hjk, add_zero])) (triDist_nonneg h i k) }

/-- Equivalence under `triSetoid` preserves `triDist`. -/
theorem triDist_respects {p q r : ℝ} (h : IsTriangle p q r) {i₁ i₂ j₁ j₂ : Fin 3}
    (hi : (triSetoid p q r h).r i₁ i₂) (hj : (triSetoid p q r h).r j₁ j₂) :
    triDist p q r i₁ j₁ = triDist p q r i₂ j₂ := by
  have hi' : triDist p q r i₁ i₂ = 0 := hi
  have hj' : triDist p q r j₁ j₂ = 0 := hj
  have h1 := triDist_triangle h i₁ i₂ j₁
  have h2 := triDist_triangle h i₂ j₂ j₁
  have h3 := triDist_triangle h i₂ i₁ j₂
  have h4 := triDist_triangle h i₁ j₁ j₂
  rw [triDist_comm p q r j₂ j₁] at h2
  rw [triDist_comm p q r i₂ i₁] at h3
  linarith

/-- The finite metric space $T_{p, q, r}$ formed by quotienting `Fin 3` by zero `triDist`. -/
def TriangleSpace (p q r : ℝ) (h : IsTriangle p q r) : Type := Quotient (triSetoid p q r h)

/-- Metric space structure on `TriangleSpace p q r h`. -/
noncomputable instance (p q r : ℝ) (h : IsTriangle p q r) :
    MetricSpace (TriangleSpace p q r h) where
  dist := Quotient.lift₂ (triDist p q r) fun _ _ _ _ hi hj ↦ triDist_respects h hi hj
  dist_self := Quotient.ind (triDist_self p q r)
  dist_comm := Quotient.ind₂ (triDist_comm p q r)
  dist_triangle := Quotient.ind fun i ↦ Quotient.ind fun j ↦ Quotient.ind fun k ↦
    triDist_triangle h i j k
  eq_of_dist_eq_zero {x y} := Quotient.ind₂ (fun _ _ hij ↦ Quotient.sound hij) x y

/-- Finite-type instance on `TriangleSpace p q r h`. -/
noncomputable instance (p q r : ℝ) (h : IsTriangle p q r) : Fintype (TriangleSpace p q r h) :=
  let _ : Finite (TriangleSpace p q r h) := Finite.of_surjective _ Quotient.exists_rep
  Fintype.ofFinite _

/-- The first canonical vertex of `TriangleSpace p q r h`. -/
def TriangleSpace.ptA {p q r : ℝ} (h : IsTriangle p q r) : TriangleSpace p q r h :=
  Quotient.mk (triSetoid p q r h) 0

/-- The second canonical vertex of `TriangleSpace p q r h`. -/
def TriangleSpace.ptB {p q r : ℝ} (h : IsTriangle p q r) : TriangleSpace p q r h :=
  Quotient.mk (triSetoid p q r h) 1

/-- The third canonical vertex of `TriangleSpace p q r h`. -/
def TriangleSpace.ptC {p q r : ℝ} (h : IsTriangle p q r) : TriangleSpace p q r h :=
  Quotient.mk (triSetoid p q r h) 2

/-- Nonemptiness of `TriangleSpace p q r h`. -/
instance (p q r : ℝ) (h : IsTriangle p q r) : Nonempty (TriangleSpace p q r h) :=
  ⟨TriangleSpace.ptA h⟩

@[simp, grind =] theorem TriangleSpace.dist_ptA_ptB {p q r : ℝ} (h : IsTriangle p q r) :
    dist (TriangleSpace.ptA h) (TriangleSpace.ptB h) = p := rfl

@[simp, grind =] theorem TriangleSpace.dist_ptA_ptC {p q r : ℝ} (h : IsTriangle p q r) :
    dist (TriangleSpace.ptA h) (TriangleSpace.ptC h) = q := rfl

@[simp, grind =] theorem TriangleSpace.dist_ptB_ptC {p q r : ℝ} (h : IsTriangle p q r) :
    dist (TriangleSpace.ptB h) (TriangleSpace.ptC h) = r := rfl

/-- Every point of `TriangleSpace p q r h` is one of `ptA`, `ptB`, or `ptC`. -/
theorem TriangleSpace.eq_ptA_or_ptB_or_ptC {p q r : ℝ} {h : IsTriangle p q r}
    (x : TriangleSpace p q r h) :
    x = TriangleSpace.ptA h ∨ x = TriangleSpace.ptB h ∨ x = TriangleSpace.ptC h := by
  induction x using Quotient.ind with | _ i =>
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Every pairwise distance in `TriangleSpace p q r h` belongs to `{0, p, q, r}`. -/
theorem TriangleSpace.dist_mem {p q r : ℝ} {h : IsTriangle p q r} (x y : TriangleSpace p q r h) :
    dist x y = 0 ∨ dist x y = p ∨ dist x y = q ∨ dist x y = r := by
  rcases TriangleSpace.eq_ptA_or_ptB_or_ptC x with rfl | rfl | rfl <;>
    rcases TriangleSpace.eq_ptA_or_ptB_or_ptC y with rfl | rfl | rfl <;> simp [dist_comm]

/-- Canonical isometric embedding of `TriangleSpace p q r h` into any metric space `X` realizing
the side lengths `p`, `q`, `r`. -/
def TriangleSpace.embedOfDist {X : Type*} [MetricSpace X] {p q r : ℝ} (h : IsTriangle p q r)
    {a b c : X} (hab : dist a b = p) (hac : dist a c = q) (hbc : dist b c = r) :
    IsometryEmbedding (TriangleSpace p q r h) X :=
  let f : Fin 3 → X := fun i ↦ match i.1 with | 0 => a | 1 => b | _ => c
  { toFun := Quotient.lift f fun i j hij ↦ by
      have hij' : triDist p q r i j = 0 := hij
      fin_cases i <;> fin_cases j <;> simp only [triDist] at hij' <;> dsimp only [f]
      all_goals first
        | exact dist_eq_zero.mp (hab.trans hij')
        | exact dist_eq_zero.mp (hac.trans hij')
        | exact (dist_eq_zero.mp (hab.trans hij')).symm
        | exact dist_eq_zero.mp (hbc.trans hij')
        | exact (dist_eq_zero.mp (hac.trans hij')).symm
        | exact (dist_eq_zero.mp (hbc.trans hij')).symm
    isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
      induction x using Quotient.ind with | _ i =>
      induction y using Quotient.ind with | _ j =>
      change dist (f i) (f j) = triDist p q r i j
      fin_cases i <;> fin_cases j <;> simp [f, triDist, hab, hac, hbc, dist_comm] }

@[simp, grind =] theorem TriangleSpace.embedOfDist_ptA {X : Type*} [MetricSpace X] {p q r : ℝ}
    (h : IsTriangle p q r) {a b c : X} (hab : dist a b = p) (hac : dist a c = q)
    (hbc : dist b c = r) :
    TriangleSpace.embedOfDist h hab hac hbc (TriangleSpace.ptA h) = a := rfl

@[simp, grind =] theorem TriangleSpace.embedOfDist_ptB {X : Type*} [MetricSpace X] {p q r : ℝ}
    (h : IsTriangle p q r) {a b c : X} (hab : dist a b = p) (hac : dist a c = q)
    (hbc : dist b c = r) :
    TriangleSpace.embedOfDist h hab hac hbc (TriangleSpace.ptB h) = b := rfl

@[simp, grind =] theorem TriangleSpace.embedOfDist_ptC {X : Type*} [MetricSpace X] {p q r : ℝ}
    (h : IsTriangle p q r) {a b c : X} (hab : dist a b = p) (hac : dist a c = q)
    (hbc : dist b c = r) :
    TriangleSpace.embedOfDist h hab hac hbc (TriangleSpace.ptC h) = c := rfl

/-- `TriangleSpace p q r h` is isosceles-free iff equal side lengths force the opposite side to
vanish. -/
theorem TriangleSpace.isIsoscelesFree_iff {p q r : ℝ} (h : IsTriangle p q r) :
    IsIsoscelesFree (TriangleSpace p q r h) ↔
      (p = q → r = 0) ∧ (p = r → q = 0) ∧ (q = r → p = 0) := by
  rw [isIsoscelesFree_def]
  refine ⟨fun hiso ↦ ⟨fun hpq ↦ ?_, fun hpr ↦ ?_, fun hqr ↦ ?_⟩,
    fun ⟨hpq, hpr, hqr⟩ x y z hxy ↦ ?_⟩
  · have hbc : TriangleSpace.ptB h = TriangleSpace.ptC h :=
      hiso (x := TriangleSpace.ptA h) (by simp [hpq])
    rw [← TriangleSpace.dist_ptB_ptC h, hbc, dist_self]
  · have hac : TriangleSpace.ptA h = TriangleSpace.ptC h := hiso (x := TriangleSpace.ptB h) (by
      rw [dist_comm (TriangleSpace.ptB h), TriangleSpace.dist_ptA_ptB,
        TriangleSpace.dist_ptB_ptC, hpr])
    rw [← TriangleSpace.dist_ptA_ptC h, hac, dist_self]
  · have hab : TriangleSpace.ptA h = TriangleSpace.ptB h := hiso (x := TriangleSpace.ptC h) (by
      rw [dist_comm (TriangleSpace.ptC h), TriangleSpace.dist_ptA_ptC,
        dist_comm (TriangleSpace.ptC h), TriangleSpace.dist_ptB_ptC, hqr])
    rw [← TriangleSpace.dist_ptA_ptB h, hab, dist_self]
  · rcases eq_or_ne y z with rfl | hyz
    · rfl
    · rcases eq_or_ne x y with rfl | hxy0
      · rw [dist_self, eq_comm, dist_eq_zero] at hxy; exact absurd hxy hyz
      · rcases eq_or_ne x z with rfl | hxz0
        · rw [dist_self, dist_eq_zero] at hxy; exact absurd hxy.symm hyz
        · rcases TriangleSpace.eq_ptA_or_ptB_or_ptC x with rfl | rfl | rfl <;>
            rcases TriangleSpace.eq_ptA_or_ptB_or_ptC y with rfl | rfl | rfl <;>
            rcases TriangleSpace.eq_ptA_or_ptB_or_ptC z with rfl | rfl | rfl <;>
            first
            | exact absurd rfl hyz | exact absurd rfl hxy0 | exact absurd rfl hxz0
            | (simp only [dist_comm (TriangleSpace.ptB h) (TriangleSpace.ptA h),
                dist_comm (TriangleSpace.ptC h) (TriangleSpace.ptA h),
                dist_comm (TriangleSpace.ptC h) (TriangleSpace.ptB h),
                TriangleSpace.dist_ptA_ptB, TriangleSpace.dist_ptA_ptC,
                TriangleSpace.dist_ptB_ptC] at hxy
               exfalso
               first
               | exact hyz (by rw [← dist_eq_zero]; simpa using hpq hxy)
               | exact hyz (by rw [← dist_eq_zero, dist_comm]; simpa using hpq hxy.symm)
               | exact hyz (by rw [← dist_eq_zero]; simpa using hpr hxy)
               | exact hyz (by rw [← dist_eq_zero, dist_comm]; simpa using hpr hxy.symm)
               | exact hyz (by rw [← dist_eq_zero]; simpa using hqr hxy)
               | exact hyz (by rw [← dist_eq_zero, dist_comm]; simpa using hqr hxy.symm))

end Triangles

/-! ### Classes of metric spaces: distance set, hereditariness, AP, and age -/

section ClassProperties

/-- The set $\mathrm{Dist}(\mathcal{F})$ of pairwise distances realized in `F`. -/
def classDistSet (F : ∀ (A : Type u) [MetricSpace A], Prop) : Set ℝ :=
  {r : ℝ | ∃ (A : Type u) (_ : MetricSpace A), F A ∧ r ∈ distSet A}

/-- Definitional expansion of `classDistSet`. -/
theorem classDistSet_def (F : ∀ (A : Type u) [MetricSpace A], Prop) :
    classDistSet F = {r : ℝ | ∃ (A : Type u) (_ : MetricSpace A), F A ∧ r ∈ distSet A} := rfl

@[simp, grind =] theorem mem_classDistSet {F : ∀ (A : Type u) [MetricSpace A], Prop} {r : ℝ} :
    r ∈ classDistSet F ↔ ∃ (A : Type u) (_ : MetricSpace A), F A ∧ r ∈ distSet A := Iff.rfl

/-- Every element of `classDistSet F` is nonnegative. -/
theorem nonneg_of_mem_classDistSet {F : ∀ (A : Type u) [MetricSpace A], Prop} {r : ℝ}
    (hr : r ∈ classDistSet F) : 0 ≤ r :=
  let ⟨_, _, _, hrA⟩ := mem_classDistSet.mp hr; nonneg_of_mem_distSet hrA

/-- A class `F` is hereditary if it is closed under isometric embeddings. -/
def IsHereditary (F : ∀ (A : Type u) [MetricSpace A], Prop) : Prop :=
  ∀ {A B : Type u} [MetricSpace A] [MetricSpace B], F B → Nonempty (IsometryEmbedding A B) → F A

/-- Definitional expansion of `IsHereditary`. -/
theorem isHereditary_def (F : ∀ (A : Type u) [MetricSpace A], Prop) :
    IsHereditary F = (∀ {A B : Type u} [MetricSpace A] [MetricSpace B],
      F B → Nonempty (IsometryEmbedding A B) → F A) := rfl

/-- A class `F` has the amalgamation property (AP) if embeddings `A → B, C` amalgamate in `F`. -/
def HasAP (F : ∀ (A : Type u) [MetricSpace A], Prop) : Prop :=
  ∀ (A : Type u) [MetricSpace A], F A → ∀ (B : Type u) [MetricSpace B], F B →
    ∀ (C : Type u) [MetricSpace C], F C → ∀ (φB : IsometryEmbedding A B)
    (φC : IsometryEmbedding A C), ∃ (Z : Type u) (_ : MetricSpace Z) (_ : F Z)
      (ψB : IsometryEmbedding B Z) (ψC : IsometryEmbedding C Z), ψB.comp φB = ψC.comp φC

/-- Definitional expansion of `HasAP`. -/
theorem hasAP_def (F : ∀ (A : Type u) [MetricSpace A], Prop) :
    HasAP F = (∀ (A : Type u) [MetricSpace A], F A → ∀ (B : Type u) [MetricSpace B], F B →
      ∀ (C : Type u) [MetricSpace C], F C → ∀ (φB : IsometryEmbedding A B)
      (φC : IsometryEmbedding A C), ∃ (Z : Type u) (_ : MetricSpace Z) (_ : F Z)
        (ψB : IsometryEmbedding B Z) (ψC : IsometryEmbedding C Z), ψB.comp φB = ψC.comp φC) :=
  rfl

/-- The age predicate $\mathrm{Age}(X)$: `A` is finite and embeds isometrically into `X`. -/
def IsInAge (X : Type v) [MetricSpace X] (A : Type u) [MetricSpace A] : Prop :=
  Finite A ∧ Nonempty (IsometryEmbedding A X)

/-- Definitional expansion of `IsInAge`. -/
theorem isInAge_def (X : Type v) [MetricSpace X] (A : Type u) [MetricSpace A] :
    IsInAge X A = (Finite A ∧ Nonempty (IsometryEmbedding A X)) := rfl

@[simp, grind =] theorem isInAge_iff (X : Type v) [MetricSpace X] (A : Type u) [MetricSpace A] :
    IsInAge X A ↔ Finite A ∧ Nonempty (IsometryEmbedding A X) := Iff.rfl

/-- Canonical projection `ULift.{u} X → X` as an isometric embedding. -/
def uliftDownEmb (X : Type v) [PseudoMetricSpace X] : IsometryEmbedding (ULift.{u} X) X :=
  ⟨ULift.down, Isometry.of_dist_eq fun _ _ ↦ rfl⟩

@[simp, grind =] theorem uliftDownEmb_apply {X : Type v} [PseudoMetricSpace X]
    (x : ULift.{u} X) : uliftDownEmb X x = x.down := rfl

/-- Universe-lifted isometric embedding `ULift.{u} X → ULift.{u} Y`. -/
def uliftEmb {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : IsometryEmbedding X Y) : IsometryEmbedding (ULift.{u} X) (ULift.{u} Y) :=
  ⟨fun x ↦ ⟨e x.down⟩, Isometry.of_dist_eq fun x y ↦ e.dist_eq x.down y.down⟩

@[simp, grind =] theorem uliftEmb_apply {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : IsometryEmbedding X Y) (x : ULift.{u} X) : uliftEmb e x = ⟨e x.down⟩ := rfl

/-- Every distance realized in a member `A` of `F` belongs to `classDistSet F`. -/
theorem dist_mem_class {F : ∀ (A : Type u) [MetricSpace A], Prop} {A : Type u}
    [MetricSpace A] (hA : F A) (x y : A) : dist x y ∈ classDistSet F :=
  mem_classDistSet.mpr ⟨A, inferInstance, hA, dist_mem_distSet x y⟩

/-- The age `IsInAge X` of any metric space `X` is hereditary. -/
theorem isHereditary_isInAge (X : Type v) [MetricSpace X] : IsHereditary (IsInAge.{u, v} X) :=
  fun ⟨_, ⟨eB⟩⟩ ⟨φ⟩ ↦ ⟨Finite.of_injective φ φ.injective, ⟨eB.comp φ⟩⟩

/-- The distance set of `IsInAge X` equals `distSet X`. -/
theorem classDistSet_isInAge (X : Type v) [MetricSpace X] :
    classDistSet (IsInAge.{u, v} X) = distSet X := by
  ext r; simp only [mem_classDistSet, isInAge_iff, mem_distSet]
  refine ⟨fun ⟨_, _, ⟨_, ⟨e⟩⟩, a, b, h⟩ ↦ ⟨e a, e b, (e.dist_eq a b).trans h⟩, ?_⟩
  rintro ⟨x, y, rfl⟩
  let T := ULift.{u} (TriangleSpace (dist x y) (dist x x) (dist y x) (isTriangle_dist x y x))
  exact ⟨T, inferInstance, ⟨inferInstance,
    ⟨(TriangleSpace.embedOfDist (isTriangle_dist x y x) rfl rfl rfl).comp (uliftDownEmb _)⟩⟩,
    ⟨TriangleSpace.ptA _⟩, ⟨TriangleSpace.ptB _⟩, TriangleSpace.dist_ptA_ptB _⟩

/-- The age `IsInAge X` of any $1$-homogeneous isosceles-free space `X` has AP. -/
theorem hasAP_isInAge_of_homogeneous_isoscelesFree (X : Type v) [MetricSpace X]
    [IsIsoscelesFree X] (h1 : IsHomogeneousOfDegree X 1) : HasAP (IsInAge.{u, v} X) := by
  intro A _ _ B _ ⟨_, ⟨eB⟩⟩ C _ ⟨_, ⟨eC⟩⟩ φB φC
  obtain ⟨F, hF⟩ : ∃ F : X ≃ᵢ X, ∀ a : A, F (eB (φB a)) = eC (φC a) := by
    rcases isEmpty_or_nonempty A with hA | hne
    · exact ⟨IsometryEquiv.refl X, fun a ↦ hA.elim a⟩
    · obtain ⟨a₀⟩ := hne
      obtain ⟨F, hFa⟩ := isHomogeneousOfDegree_one_iff.mp h1 (eB (φB a₀)) (eC (φC a₀))
      exact ⟨F, congrFun (IsIsoscelesFree.isometry_eq_of_eq_at
        (F.isometry.comp (eB.comp φB).isometry) (eC.comp φC).isometry hFa)⟩
  let g : B ⊕ C → X := Sum.elim (F ∘ eB) eC
  let Z : Type u := Quotient (Setoid.ker g)
  let gQ : Z → X := Quotient.lift g fun _ _ h ↦ h
  have hgQ_inj : Function.Injective gQ := fun u v huv ↦ by
    induction u using Quotient.ind; induction v using Quotient.ind; exact Quotient.sound huv
  let _ : MetricSpace Z := MetricSpace.induced gQ hgQ_inj inferInstance
  let eZ : IsometryEmbedding Z X := ⟨gQ, Isometry.of_dist_eq fun _ _ ↦ rfl⟩
  let ψB : IsometryEmbedding B Z := ⟨fun b ↦ Quotient.mk (Setoid.ker g) (Sum.inl b),
    Isometry.of_dist_eq fun b₁ b₂ ↦ by
      change dist (F (eB b₁)) (F (eB b₂)) = dist b₁ b₂; rw [F.dist_eq, eB.dist_eq]⟩
  let ψC : IsometryEmbedding C Z := ⟨fun c ↦ Quotient.mk (Setoid.ker g) (Sum.inr c),
    Isometry.of_dist_eq fun c₁ c₂ ↦ by change dist (eC c₁) (eC c₂) = _; exact eC.dist_eq c₁ c₂⟩
  refine ⟨Z, inferInstance, ⟨Finite.of_surjective _ Quotient.exists_rep, ⟨eZ⟩⟩, ψB, ψC, ?_⟩
  ext a; exact Quotient.sound (hF a)

end ClassProperties

end Papers.arxiv_2305_03163
