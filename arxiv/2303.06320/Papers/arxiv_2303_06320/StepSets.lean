module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuni Iwamasa, "Characterizations of the set
   of integer points in an integral bisubmodular polyhedron", arXiv:2303.06320 (v1),
   https://arxiv.org/abs/2303.06320v1. Original paper copyright (c) 2023 Yuni Iwamasa, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Hole-Freeness, Polyhedral Tangent Cones, and Step Sets

Foundational geometric and combinatorial primitives from Yuni Iwamasa, *Characterizations of the
set of integer points in an integral bisubmodular polyhedron* (`arXiv:2303.06320v1`, Sections 2
and 3):

1. **Hole-freeness (`IsHoleFree`)**: coincidence of `B ⊆ V → ℤ` with the integer points of its
   real convex hull.
2. **Polyhedral tangent cone (`polyTangentCone`)**: conical hull of `{q - p | q ∈ C}`, together
   with the positive-ray characterization `mem_polyTangentCone_iff_exists_pos_smul` for convex
   sets.
3. **Step sets (`rootStepSet`, `dirStepSet`, `feasibleDirStepSet`, `feasibleStepSet`)**: root-like
   step vectors `Φ ⊆ {-1, 0, 1}^V` of `ℓ¹` norm `1` or `2`, directed steps `Φ(p, q)`, and
   feasible steps `Φ_B(p, q)` and `Φ_B(p)`.

## Main declarations

- `Papers.arxiv_2303_06320.IsHoleFree`, `Papers.arxiv_2303_06320.isHoleFree_def`,
  `Papers.arxiv_2303_06320.isHoleFree_iff_forall_mem_convexHull`,
  `Papers.arxiv_2303_06320.isHoleFree_iff_image_eq_convexHull_inter_intPoints`.
- `Papers.arxiv_2303_06320.polyTangentCone`, `Papers.arxiv_2303_06320.polyTangentCone_def`,
  `Papers.arxiv_2303_06320.mem_polyTangentCone_iff_exists_pos_smul`.
- `Papers.arxiv_2303_06320.rootStepSet`, `Papers.arxiv_2303_06320.finite_rootStepSet`,
  `Papers.arxiv_2303_06320.mem_rootStepSet_iff_single_or_pair`.
- `Papers.arxiv_2303_06320.dirStepSet`,
  `Papers.arxiv_2303_06320.mem_dirStepSet_iff_forall_support`,
  `Papers.arxiv_2303_06320.coord_between_of_mem_dirStepSet`,
  `Papers.arxiv_2303_06320.eq_of_mem_dirStepSet_of_support_eq`,
  `Papers.arxiv_2303_06320.mem_dirStepSet_and_l1NormInt_eq_one_iff`,
  `Papers.arxiv_2303_06320.single_add_single_mem_dirStepSet_iff`.
- `Papers.arxiv_2303_06320.feasibleDirStepSet`, `Papers.arxiv_2303_06320.feasibleStepSet`.

## Source correspondence

- `arXiv:2303.06320v1`, Section 2 (Preliminaries): `Papers.arxiv_2303_06320.IsHoleFree`,
  `Papers.arxiv_2303_06320.polyTangentCone`, `Papers.arxiv_2303_06320.rootStepSet`,
  `Papers.arxiv_2303_06320.dirStepSet`, `Papers.arxiv_2303_06320.feasibleDirStepSet`.
- `arXiv:2303.06320v1`, Section 3.2: `Papers.arxiv_2303_06320.feasibleStepSet`.

## Formalization notes

None.
-/

@[expose] public section

namespace Combinatorics

section JumpSystem

/-- The integer `ℓ¹` norm `∑ u, |x u|` of a vector `x : V → ℤ`. -/
def l1NormInt {V : Type*} [Fintype V] (x : V → ℤ) : ℕ :=
  ∑ u : V, (x u).natAbs

/-- Definitional unfolding lemma for `l1NormInt`. -/
theorem l1NormInt_def {V : Type*} [Fintype V] (x : V → ℤ) :
    l1NormInt x = ∑ u : V, (x u).natAbs := rfl

/-- The `ℓ¹` norm of the zero vector is `0`. -/
@[simp, grind =] theorem l1NormInt_zero {V : Type*} [Fintype V] :
    l1NormInt (0 : V → ℤ) = 0 := by
  simp [l1NormInt_def]

/-- Negation preserves `l1NormInt`. -/
@[simp, grind =] theorem l1NormInt_neg {V : Type*} [Fintype V] (x : V → ℤ) :
    l1NormInt (-x) = l1NormInt x := by
  simp [l1NormInt_def]

/-- The `ℓ¹` norm of a single-coordinate vector `Pi.single u a` is `a.natAbs`. -/
@[simp, grind =] theorem l1NormInt_single {V : Type*} [Fintype V] [DecidableEq V]
    (u : V) (a : ℤ) : l1NormInt (Pi.single u a) = a.natAbs := by
  simp [l1NormInt_def, Pi.single_apply, apply_ite Int.natAbs]

/-- An integer vector has `ℓ¹` norm `1` iff it is a signed standard basis vector. -/
theorem l1NormInt_eq_one_iff {V : Type*} [Fintype V] [DecidableEq V] {x : V → ℤ} :
    l1NormInt x = 1 ↔ ∃ u : V, x = Pi.single u 1 ∨ x = Pi.single u (-1) := by
  constructor
  · intro h
    have hne : ∑ u : V, (x u).natAbs ≠ 0 := by rw [← l1NormInt_def, h]; omega
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hsplit := Finset.add_sum_erase Finset.univ (fun w : V ↦ (x w).natAbs) (Finset.mem_univ u)
    rw [← l1NormInt_def, h] at hsplit
    have hu1 : (x u).natAbs = 1 := by omega
    have hrest : ∑ w ∈ Finset.univ.erase u, (x w).natAbs = 0 := by omega
    have hzero : ∀ w, w ≠ u → x w = 0 := fun w hw ↦
      Int.natAbs_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hrest) w
        (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩))
    refine ⟨u, ?_⟩
    rcases Int.natAbs_eq_iff.mp hu1 with hpos | hneg
    · left; funext w; by_cases hw : w = u
      · subst hw; simp [hpos]
      · simp [Pi.single_eq_of_ne hw, hzero w hw]
    · right; funext w; by_cases hw : w = u
      · subst hw; simp [hneg]
      · simp [Pi.single_eq_of_ne hw, hzero w hw]
  · rintro ⟨u, rfl | rfl⟩ <;> simp

/-- The integer `ℓ¹` distance `‖p - q‖₁` between two vectors `p, q : V → ℤ`. -/
def l1DistInt {V : Type*} [Fintype V] (p q : V → ℤ) : ℕ :=
  l1NormInt (p - q)

/-- Definitional unfolding lemma for `l1DistInt`. -/
theorem l1DistInt_def {V : Type*} [Fintype V] (p q : V → ℤ) :
    l1DistInt p q = l1NormInt (p - q) := rfl

/-- The `ℓ¹` distance from a vector to itself is `0`. -/
@[simp, grind =] theorem l1DistInt_self {V : Type*} [Fintype V] (p : V → ℤ) :
    l1DistInt p p = 0 := by
  simp [l1DistInt_def]

/-- `l1DistInt` is symmetric. -/
theorem l1DistInt_comm {V : Type*} [Fintype V] (p q : V → ℤ) :
    l1DistInt p q = l1DistInt q p := by
  rw [l1DistInt_def, l1DistInt_def, ← l1NormInt_neg (p - q), neg_sub]

/-- Two integer vectors have `ℓ¹` distance `0` iff they are equal. -/
theorem l1DistInt_eq_zero_iff {V : Type*} [Fintype V] {p q : V → ℤ} :
    l1DistInt p q = 0 ↔ p = q := by
  rw [l1DistInt_def, l1NormInt_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h; funext u
    exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp (h u (Finset.mem_univ u)))
  · rintro rfl u _; simp

/-- The elementary step set `St(p, q)` from `p` toward `q`: unit `ℓ¹` steps decreasing the `ℓ¹`
distance to `q` by `1`. -/
def stepSet {V : Type*} [Fintype V] (p q : V → ℤ) : Set (V → ℤ) :=
  {s : V → ℤ | l1NormInt s = 1 ∧ l1DistInt (p + s) q + 1 = l1DistInt p q}

/-- Membership characterization for `stepSet`. -/
@[simp, grind =] theorem mem_stepSet_iff {V : Type*} [Fintype V] {p q s : V → ℤ} :
    s ∈ stepSet p q ↔ l1NormInt s = 1 ∧ l1DistInt (p + s) q + 1 = l1DistInt p q := Iff.rfl

/-- Positive unit step `Pi.single u 1` lies in `stepSet p q` iff `p u < q u`. -/
theorem piSingle_one_mem_stepSet_iff {V : Type*} [Fintype V] [DecidableEq V]
    {p q : V → ℤ} {u : V} :
    Pi.single u (1 : ℤ) ∈ stepSet p q ↔ p u < q u := by
  let s : V → ℤ := Pi.single u (1 : ℤ)
  have h1 := Finset.add_sum_erase Finset.univ
    (fun w : V ↦ ((p + s - q) w).natAbs) (Finset.mem_univ u)
  have h2 := Finset.add_sum_erase Finset.univ (fun w : V ↦ ((p - q) w).natAbs) (Finset.mem_univ u)
  have hrest : ∑ w ∈ Finset.univ.erase u, ((p + s - q) w).natAbs =
      ∑ w ∈ Finset.univ.erase u, ((p - q) w).natAbs :=
    Finset.sum_congr rfl fun w hw ↦ by
      simp [s, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hw)]
  change s ∈ stepSet p q ↔ p u < q u
  rw [mem_stepSet_iff, l1DistInt_def, l1DistInt_def, l1NormInt_def (p + s - q),
    l1NormInt_def (p - q), ← h1, ← h2, hrest]
  simp only [s, l1NormInt_single, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, Int.natAbs_one,
    true_and]
  omega

/-- Negative unit step `Pi.single u (-1)` lies in `stepSet p q` iff `q u < p u`. -/
theorem piSingle_neg_one_mem_stepSet_iff {V : Type*} [Fintype V] [DecidableEq V]
    {p q : V → ℤ} {u : V} :
    Pi.single u (-1 : ℤ) ∈ stepSet p q ↔ q u < p u := by
  let s : V → ℤ := Pi.single u (-1 : ℤ)
  have h1 := Finset.add_sum_erase Finset.univ
    (fun w : V ↦ ((p + s - q) w).natAbs) (Finset.mem_univ u)
  have h2 := Finset.add_sum_erase Finset.univ (fun w : V ↦ ((p - q) w).natAbs) (Finset.mem_univ u)
  have hrest : ∑ w ∈ Finset.univ.erase u, ((p + s - q) w).natAbs =
      ∑ w ∈ Finset.univ.erase u, ((p - q) w).natAbs :=
    Finset.sum_congr rfl fun w hw ↦ by
      simp [s, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hw)]
  change s ∈ stepSet p q ↔ q u < p u
  rw [mem_stepSet_iff, l1DistInt_def, l1DistInt_def, l1NormInt_def (p + s - q),
    l1NormInt_def (p - q), ← h1, ← h2, hrest]
  simp only [s, l1NormInt_single, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, Int.natAbs_neg,
    Int.natAbs_one, true_and]
  omega

/-- Explicit characterization of `stepSet p q` in terms of signed standard basis vectors. -/
theorem mem_stepSet_iff_exists_single {V : Type*} [Fintype V] [DecidableEq V]
    {p q s : V → ℤ} :
    s ∈ stepSet p q ↔
      ∃ u : V, (p u < q u ∧ s = Pi.single u 1) ∨ (q u < p u ∧ s = Pi.single u (-1)) := by
  constructor
  · intro hs
    obtain ⟨u, rfl | rfl⟩ := l1NormInt_eq_one_iff.mp hs.1
    · exact ⟨u, Or.inl ⟨piSingle_one_mem_stepSet_iff.mp hs, rfl⟩⟩
    · exact ⟨u, Or.inr ⟨piSingle_neg_one_mem_stepSet_iff.mp hs, rfl⟩⟩
  · rintro ⟨u, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · exact piSingle_one_mem_stepSet_iff.mpr h
    · exact piSingle_neg_one_mem_stepSet_iff.mpr h

/-- A set `J ⊆ V → ℤ` is a *jump system* if it satisfies the 2-step axiom: for any `p, q ∈ J` and
`σ ∈ stepSet p q`, either `p + σ ∈ J` or there exists `τ ∈ stepSet (p + σ) q` with `p + σ + τ ∈ J`.
-/
def IsJumpSystem {V : Type*} [Fintype V] (J : Set (V → ℤ)) : Prop :=
  ∀ p ∈ J, ∀ q ∈ J, ∀ σ ∈ stepSet p q,
    p + σ ∈ J ∨ ∃ τ ∈ stepSet (p + σ) q, p + σ + τ ∈ J

/-- The 2-step axiom of a jump system in dot-notation form. -/
theorem IsJumpSystem.two_step {V : Type*} [Fintype V] {J : Set (V → ℤ)} (hJ : IsJumpSystem J)
    {p q σ : V → ℤ} (hp : p ∈ J) (hq : q ∈ J) (hσ : σ ∈ stepSet p q) :
    p + σ ∈ J ∨ ∃ τ ∈ stepSet (p + σ) q, p + σ + τ ∈ J :=
  hJ p hp q hq σ hσ

private lemma coord_mem_box_of_mem_stepSet {V : Type*} [Fintype V] {p q σ l u : V → ℤ}
    (hp : ∀ v, l v ≤ p v ∧ p v ≤ u v) (hq : ∀ v, l v ≤ q v ∧ q v ≤ u v)
    (hσ : σ ∈ stepSet p q) : ∀ v, l v ≤ (p + σ) v ∧ (p + σ) v ≤ u v := by
  classical
  intro v
  rcases mem_stepSet_iff_exists_single.mp hσ with ⟨w, ⟨hw, rfl⟩ | ⟨hw, rfl⟩⟩
  · by_cases hvw : v = w
    · subst hvw; simp only [Pi.add_apply, Pi.single_eq_same]
      have := hp v; have := hq v; omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hvw, add_zero]; exact hp v
  · by_cases hvw : v = w
    · subst hvw; simp only [Pi.add_apply, Pi.single_eq_same]
      have := hp v; have := hq v; omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hvw, add_zero]; exact hp v

/-- Intersecting a jump system with an integer box preserves the jump-system property. -/
theorem IsJumpSystem.inter_box {V : Type*} [Fintype V] {J : Set (V → ℤ)} (hJ : IsJumpSystem J)
    (l u : V → ℤ) : IsJumpSystem (J ∩ {z : V → ℤ | ∀ v, l v ≤ z v ∧ z v ≤ u v}) := by
  intro p hp q hq σ hσ
  have hpσ_box := coord_mem_box_of_mem_stepSet hp.2 hq.2 hσ
  rcases hJ p hp.1 q hq.1 σ hσ with hpσJ | ⟨τ, hτ, hpστJ⟩
  · exact Or.inl ⟨hpσJ, hpσ_box⟩
  · exact Or.inr ⟨τ, hτ, hpστJ, coord_mem_box_of_mem_stepSet hpσ_box hq.2 hτ⟩

/-- A two-element set `{p, q}` is a jump system iff `l1DistInt p q ≤ 2`. -/
theorem isJumpSystem_pair_iff {V : Type*} [Fintype V] {p q : V → ℤ} :
    IsJumpSystem ({p, q} : Set (V → ℤ)) ↔ l1DistInt p q ≤ 2 := by
  classical
  constructor
  · intro hJ
    by_contra hgt
    have hpq : p ≠ q := fun h ↦ by subst h; simp at hgt
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hpq
    let σ : V → ℤ := if p u < q u then Pi.single u 1 else Pi.single u (-1)
    have hσ : σ ∈ stepSet p q := by
      dsimp [σ]; split_ifs with hlt
      · exact piSingle_one_mem_stepSet_iff.mpr hlt
      · exact piSingle_neg_one_mem_stepSet_iff.mpr (by omega)
    have hd1 : l1DistInt (p + σ) q + 1 = l1DistInt p q := (mem_stepSet_iff.mp hσ).2
    rcases hJ p (Set.mem_insert _ _) q (Set.mem_insert_of_mem _ rfl) σ hσ with h1 | ⟨τ, hτ, h2⟩
    · rcases h1 with hEq | hEq
      · have hσ0 : σ = 0 := by
          funext w; have := congrFun hEq w; simp only [Pi.add_apply] at this
          change σ w = 0; omega
        have := (mem_stepSet_iff.mp hσ).1; simp [hσ0] at this
      · rw [hEq, l1DistInt_self] at hd1; omega
    · have hd2 : l1DistInt (p + σ + τ) q + 1 = l1DistInt (p + σ) q := (mem_stepSet_iff.mp hτ).2
      rcases h2 with hEq | hEq
      · rw [hEq] at hd2; omega
      · rw [hEq, l1DistInt_self] at hd2; omega
  · intro hle a ha b hb σ hσ
    have hd1 : l1DistInt (a + σ) b + 1 = l1DistInt a b := (mem_stepSet_iff.mp hσ).2
    have hab_le : l1DistInt a b ≤ 2 := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · simp
      · exact hle
      · rwa [l1DistInt_comm]
      · simp
    by_cases h0 : l1DistInt (a + σ) b = 0
    · left; rw [l1DistInt_eq_zero_iff.mp h0]; exact hb
    · right
      have h1 : l1DistInt (a + σ) b = 1 := by omega
      refine ⟨b - (a + σ), ?_, by simpa using hb⟩
      rw [mem_stepSet_iff]
      refine ⟨?_, ?_⟩
      · rw [← l1NormInt_neg (b - (a + σ)), neg_sub]; exact h1
      · simp [h1]

end JumpSystem

end Combinatorics

namespace Papers.arxiv_2303_06320

open Combinatorics

/-! ### Hole-Freeness and Polyhedral Tangent Cone -/

section HoleFreeAndTangentCone

variable {V : Type*}

/-- A set `B ⊆ V → ℤ` of integer points is *hole-free* if `B` coincides with the set of integer
points lying in the real convex hull of `B`. -/
def IsHoleFree (B : Set (V → ℤ)) : Prop :=
  Pi.intCastAddMonoidHom V ⁻¹' convexHull ℝ (Pi.intCastAddMonoidHom V '' B) = B

/-- Definitional unfolding lemma for `IsHoleFree`. -/
theorem isHoleFree_def (B : Set (V → ℤ)) :
    IsHoleFree B =
      (Pi.intCastAddMonoidHom V ⁻¹' convexHull ℝ (Pi.intCastAddMonoidHom V '' B) = B) := rfl

private theorem subset_preimage_convexHull_intCast (B : Set (V → ℤ)) :
    B ⊆ Pi.intCastAddMonoidHom V ⁻¹' convexHull ℝ (Pi.intCastAddMonoidHom V '' B) :=
  fun _ hp ↦ subset_convexHull ℝ _ ⟨_, hp, rfl⟩

/-- Every integer point in `convexHull ℝ (Pi.intCastAddMonoidHom V '' B)` belongs to `B` if and
only if `B` is hole-free. -/
@[simp, grind =] theorem isHoleFree_iff_forall_mem_convexHull {B : Set (V → ℤ)} :
    IsHoleFree B ↔
      ∀ p : V → ℤ, Pi.intCastAddMonoidHom V p ∈ convexHull ℝ (Pi.intCastAddMonoidHom V '' B) →
        p ∈ B := by
  rw [isHoleFree_def, Set.Subset.antisymm_iff]
  exact ⟨fun h p hp ↦ h.1 hp, fun h ↦ ⟨fun p hp ↦ h p hp, subset_preimage_convexHull_intCast B⟩⟩

/-- Hole-freeness of `B` equivalently says that `Pi.intCastAddMonoidHom V '' B` equals the
intersection of its real convex hull with `intPoints V`. -/
theorem isHoleFree_iff_image_eq_convexHull_inter_intPoints {B : Set (V → ℤ)} :
    IsHoleFree B ↔
      Pi.intCastAddMonoidHom V '' B =
        convexHull ℝ (Pi.intCastAddMonoidHom V '' B) ∩ intPoints V := by
  constructor
  · intro hB; ext x; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨subset_convexHull ℝ _ ⟨p, hp, rfl⟩, ⟨p, rfl⟩⟩
    · rintro ⟨hx, ⟨p, rfl⟩⟩; exact ⟨p, isHoleFree_iff_forall_mem_convexHull.mp hB p hx, rfl⟩
  · intro hB; rw [isHoleFree_iff_forall_mem_convexHull]; intro p hp
    have hx : Pi.intCastAddMonoidHom V p ∈
        convexHull ℝ (Pi.intCastAddMonoidHom V '' B) ∩ intPoints V := ⟨hp, ⟨p, rfl⟩⟩
    rw [← hB] at hx; rcases hx with ⟨q, hq, hpq⟩
    have hinj : Function.Injective (Pi.intCastAddMonoidHom V) :=
      fun _ _ h ↦ funext fun u ↦ Int.cast_injective (congrFun h u)
    exact hinj hpq ▸ hq

/-- The *tangent cone* of `C ⊆ V → ℝ` at `p : V → ℝ`, defined as the conical hull of
`{q - p | q ∈ C}`. -/
def polyTangentCone (C : Set (V → ℝ)) (p : V → ℝ) : Set (V → ℝ) :=
  (PointedCone.hull ℝ ((· - p) '' C) : Set (V → ℝ))

/-- Definitional unfolding lemma for `polyTangentCone`. -/
theorem polyTangentCone_def (C : Set (V → ℝ)) (p : V → ℝ) :
    polyTangentCone C p = (PointedCone.hull ℝ ((· - p) '' C) : Set (V → ℝ)) := rfl

theorem mem_polyTangentCone_iff {C : Set (V → ℝ)} {p d : V → ℝ} :
    d ∈ polyTangentCone C p ↔ d ∈ PointedCone.hull ℝ ((· - p) '' C) := Iff.rfl

/-- Every difference `q - p` for `q ∈ C` lies in `polyTangentCone C p`. -/
theorem sub_mem_polyTangentCone {C : Set (V → ℝ)} {p q : V → ℝ} (hq : q ∈ C) :
    q - p ∈ polyTangentCone C p := PointedCone.subset_hull ⟨q, hq, rfl⟩

@[simp] theorem zero_mem_polyTangentCone (C : Set (V → ℝ)) (p : V → ℝ) :
    (0 : V → ℝ) ∈ polyTangentCone C p := (PointedCone.hull ℝ ((· - p) '' C)).zero_mem

/-- `polyTangentCone C p` is closed under vector addition. -/
theorem add_mem_polyTangentCone {C : Set (V → ℝ)} {p d₁ d₂ : V → ℝ}
    (h₁ : d₁ ∈ polyTangentCone C p) (h₂ : d₂ ∈ polyTangentCone C p) :
    d₁ + d₂ ∈ polyTangentCone C p := (PointedCone.hull ℝ ((· - p) '' C)).add_mem h₁ h₂

/-- `polyTangentCone C p` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_polyTangentCone {C : Set (V → ℝ)} {p d : V → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hd : d ∈ polyTangentCone C p) :
    t • d ∈ polyTangentCone C p := (PointedCone.hull ℝ ((· - p) '' C)).smul_mem ht hd

/-- `polyTangentCone` is monotone in the ambient set `C`. -/
theorem polyTangentCone_mono {C D : Set (V → ℝ)} (hCD : C ⊆ D) (p : V → ℝ) :
    polyTangentCone C p ⊆ polyTangentCone D p := Submodule.span_mono (Set.image_mono hCD)

/-- For a convex set `C ⊆ V → ℝ` and `p ∈ C`, a direction `d` lies in the tangent cone of `C` at
`p` if and only if `p + ε • d ∈ C` for some `ε > 0`. -/
theorem mem_polyTangentCone_iff_exists_pos_smul {C : Set (V → ℝ)} (hC : Convex ℝ C)
    {p : V → ℝ} (hp : p ∈ C) {d : V → ℝ} :
    d ∈ polyTangentCone C p ↔ ∃ ε : ℝ, 0 < ε ∧ p + ε • d ∈ C := by
  constructor
  · intro hd
    let S : Set (V → ℝ) := {x : V → ℝ | ∃ ε : ℝ, 0 < ε ∧ p + ε • x ∈ C}
    have hK_zero : (0 : V → ℝ) ∈ S := ⟨1, one_pos, by simpa using hp⟩
    have hK_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S := by
      rintro x ⟨ε₁, hε₁, hx⟩ y ⟨ε₂, hε₂, hy⟩
      let ε : ℝ := min ε₁ ε₂ / 2
      have hε : 0 < ε := by dsimp [ε]; positivity
      have hstep : ∀ {z : V → ℝ} {δ : ℝ}, 0 < δ → 2 * ε ≤ δ → p + δ • z ∈ C →
          p + (2 * ε) • z ∈ C := fun {z δ} hδ h2δ hz ↦ by
        have hcomb := hC.lineMap_mem hp hz ⟨by positivity, (div_le_one hδ).mpr h2δ⟩
        rwa [show AffineMap.lineMap p (p + δ • z) (2 * ε / δ) = p + (2 * ε) • z by
          ext u; simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]; rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hδ.ne']; ring] at hcomb
      have hx' := hstep hε₁ (by dsimp [ε]; linarith [min_le_left ε₁ ε₂]) hx
      have hy' := hstep hε₂ (by dsimp [ε]; linarith [min_le_right ε₁ ε₂]) hy
      refine ⟨ε, hε, ?_⟩
      have hmid := hC hx' hy' (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rwa [show (1 / 2 : ℝ) • (p + (2 * ε) • x) + (1 / 2 : ℝ) • (p + (2 * ε) • y) =
          p + ε • (x + y) by ext u; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
        at hmid
    have hK_smul : ∀ (c : Nonneg ℝ) (x : V → ℝ), x ∈ S → c • x ∈ S := by
      rintro ⟨c, hc⟩ x ⟨ε, hε, hx⟩
      rcases eq_or_lt_of_le hc with rfl | hcpos
      · simpa using hK_zero
      · refine ⟨ε / c, div_pos hε hcpos, ?_⟩
        rwa [show (ε / c) • ((⟨c, hc⟩ : Nonneg ℝ) • x) = ε • x by
          change (ε / c) • (c • x) = ε • x; rw [smul_smul, div_mul_cancel₀ _ hcpos.ne']]
    let K : PointedCone ℝ (V → ℝ) :=
      { carrier := S, add_mem' := fun hx hy ↦ hK_add _ hx _ hy, zero_mem' := hK_zero,
        smul_mem' := fun c _ hx ↦ hK_smul c _ hx }
    have hsub : ((· - p) '' C) ⊆ (K : Set (V → ℝ)) := by
      rintro _ ⟨q, hq, rfl⟩; exact ⟨1, one_pos, by simpa using hq⟩
    exact (Submodule.span_le.mpr hsub) hd
  · rintro ⟨ε, hε, hmem⟩
    have hcone : ε • d ∈ polyTangentCone C p := PointedCone.subset_hull ⟨p + ε • d, hmem, by simp⟩
    have hinv := smul_mem_polyTangentCone (inv_nonneg.mpr hε.le) hcone
    rwa [inv_smul_smul₀ hε.ne'] at hinv

end HoleFreeAndTangentCone

/-! ### Step Sets $\Phi$, $\Phi(p, q)$, $\Phi_B(p, q)$, and $\Phi_B(p)$ -/

section StepSets

/-- The root-like step set `Φ ⊆ V → ℤ`, consisting of `{-1, 0, 1}`-valued vectors of `ℓ¹` norm
`1` or `2`. -/
def rootStepSet (V : Type*) [Fintype V] : Set (V → ℤ) :=
  {α | (∀ u, α u ∈ ({-1, 0, 1} : Set ℤ)) ∧ (l1NormInt α = 1 ∨ l1NormInt α = 2)}

/-- Definitional unfolding lemma for `rootStepSet`. -/
theorem rootStepSet_def (V : Type*) [Fintype V] :
    rootStepSet V =
      {α | (∀ u, α u ∈ ({-1, 0, 1} : Set ℤ)) ∧ (l1NormInt α = 1 ∨ l1NormInt α = 2)} := rfl

variable {V : Type*} [Fintype V]

@[simp, grind =] theorem mem_rootStepSet_iff {α : V → ℤ} :
    α ∈ rootStepSet V ↔
      (∀ u, α u ∈ ({-1, 0, 1} : Set ℤ)) ∧ (l1NormInt α = 1 ∨ l1NormInt α = 2) := Iff.rfl

@[grind =] theorem neg_mem_rootStepSet_iff {α : V → ℤ} :
    -α ∈ rootStepSet V ↔ α ∈ rootStepSet V := by
  simp only [mem_rootStepSet_iff, Pi.neg_apply, l1NormInt_neg, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact and_congr (forall_congr' fun u ↦ by omega) Iff.rfl

/-- The zero vector does not belong to `rootStepSet V`. -/
theorem zero_notMem_rootStepSet : (0 : V → ℤ) ∉ rootStepSet V := by
  simp [mem_rootStepSet_iff]

/-- Every coordinate of `α ∈ rootStepSet V` has absolute value at most `1`. -/
theorem natAbs_le_one_of_mem_rootStepSet {α : V → ℤ} (hα : α ∈ rootStepSet V) (u : V) :
    (α u).natAbs ≤ 1 := by
  have hu := (mem_rootStepSet_iff.mp hα).1 u
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu; omega

/-- Every vector in `rootStepSet V` has `ℓ¹` norm `1` or `2`. -/
theorem l1NormInt_eq_one_or_two_of_mem_rootStepSet {α : V → ℤ} (hα : α ∈ rootStepSet V) :
    l1NormInt α = 1 ∨ l1NormInt α = 2 := (mem_rootStepSet_iff.mp hα).2

/-- The root-like step set `rootStepSet V` is finite. -/
theorem finite_rootStepSet : (rootStepSet V).Finite := by
  have hfin : ({-1, 0, 1} : Set ℤ).Finite := (Set.finite_singleton (1 : ℤ)).insert 0 |>.insert (-1)
  exact (Set.Finite.pi fun _ ↦ hfin).subset fun _ hα u _ ↦ (mem_rootStepSet_iff.mp hα).1 u

/-- Any signed basis vector `Pi.single u s` with `s ∈ {-1, 1}` belongs to `rootStepSet V`. -/
theorem single_mem_rootStepSet [DecidableEq V] (u : V) {s : ℤ}
    (hs : s ∈ ({-1, 1} : Set ℤ)) : Pi.single u s ∈ rootStepSet V := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs; refine ⟨fun v ↦ ?_, Or.inl ?_⟩
  · by_cases hv : v = u
    · subst hv; rcases hs with rfl | rfl <;> simp
    · simp [Pi.single_eq_of_ne hv]
  · rw [l1NormInt_single]; rcases hs with rfl | rfl <;> simp

/-- Any sum `Pi.single u su + Pi.single v sv` with `u ≠ v` and `su, sv ∈ {-1, 1}` belongs to
`rootStepSet V`. -/
theorem single_add_single_mem_rootStepSet [DecidableEq V] {u v : V} (huv : u ≠ v)
    {su sv : ℤ} (hsu : su ∈ ({-1, 1} : Set ℤ)) (hsv : sv ∈ ({-1, 1} : Set ℤ)) :
    Pi.single u su + Pi.single v sv ∈ rootStepSet V := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsu hsv; refine ⟨fun w ↦ ?_, Or.inr ?_⟩
  · by_cases hwu : w = u
    · subst hwu; simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne huv, add_zero]
      rcases hsu with rfl | rfl <;> simp
    · by_cases hwv : w = v
      · subst hwv; simp only [Pi.add_apply, Pi.single_eq_of_ne huv.symm, Pi.single_eq_same,
          zero_add]; rcases hsv with rfl | rfl <;> simp
      · simp [Pi.single_eq_of_ne hwu, Pi.single_eq_of_ne hwv]
  · rw [l1NormInt_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
    have hrest : ∑ w ∈ (Finset.univ.erase u).erase v,
        ((Pi.single u su + Pi.single v sv : V → ℤ) w).natAbs = 0 := Finset.sum_eq_zero fun w hw ↦ by
      simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)),
        Pi.single_eq_of_ne (Finset.ne_of_mem_erase hw)]
    rw [hrest, add_zero]; simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne huv,
      Pi.single_eq_of_ne huv.symm, add_zero, zero_add]
    rcases hsu with rfl | rfl <;> rcases hsv with rfl | rfl <;> simp

/-- Explicit decomposition of `rootStepSet V` into single and two-coordinate signed basis
vectors. -/
theorem mem_rootStepSet_iff_single_or_pair [DecidableEq V] {α : V → ℤ} :
    α ∈ rootStepSet V ↔
      (∃ u : V, ∃ s ∈ ({-1, 1} : Set ℤ), α = Pi.single u s) ∨
        (∃ u v : V, u ≠ v ∧ ∃ su ∈ ({-1, 1} : Set ℤ), ∃ sv ∈ ({-1, 1} : Set ℤ),
          α = Pi.single u su + Pi.single v sv) := by
  constructor
  · intro hα; rcases (mem_rootStepSet_iff.mp hα).2 with h1 | h2
    · rcases l1NormInt_eq_one_iff.mp h1 with ⟨u, rfl | rfl⟩
      · exact Or.inl ⟨u, 1, by simp, rfl⟩
      · exact Or.inl ⟨u, -1, by simp, rfl⟩
    · rcases Finset.exists_ne_zero_of_sum_ne_zero
          (by rw [← l1NormInt_def, h2]; omega : ∑ u : V, (α u).natAbs ≠ 0) with ⟨u, _, _⟩
      have hu_abs : (α u).natAbs = 1 := by
        have := natAbs_le_one_of_mem_rootStepSet hα u; omega
      have hrest1 : ∑ w ∈ Finset.univ.erase u, (α w).natAbs = 1 := by
        have := Finset.add_sum_erase Finset.univ (fun w ↦ (α w).natAbs) (Finset.mem_univ u)
        rw [← l1NormInt_def, h2, hu_abs] at this; omega
      rcases Finset.exists_ne_zero_of_sum_ne_zero
          (by omega : ∑ w ∈ Finset.univ.erase u, (α w).natAbs ≠ 0) with ⟨v, hv_mem, _⟩
      have hvu : v ≠ u := Finset.ne_of_mem_erase hv_mem
      have hv_abs : (α v).natAbs = 1 := by
        have := natAbs_le_one_of_mem_rootStepSet hα v; omega
      have hrest2 : ∑ w ∈ (Finset.univ.erase u).erase v, (α w).natAbs = 0 := by
        have := Finset.add_sum_erase (Finset.univ.erase u) (fun w ↦ (α w).natAbs) hv_mem
        rw [hrest1, hv_abs] at this; omega
      have hmem_pair : ∀ x, (α x).natAbs = 1 → α x ∈ ({-1, 1} : Set ℤ) := fun x hx ↦ by
        rcases (mem_rootStepSet_iff.mp hα).1 x with h | h | h
        · exact Or.inl h
        · simp [h] at hx
        · exact Or.inr h
      refine Or.inr ⟨u, v, hvu.symm, α u, hmem_pair u hu_abs, α v, hmem_pair v hv_abs,
        funext fun w ↦ ?_⟩
      by_cases hwu : w = u
      · subst hwu; simp [Pi.single_eq_of_ne hvu.symm]
      · by_cases hwv : w = v
        · subst hwv; simp [Pi.single_eq_of_ne hvu]
        · have hw0 : (α w).natAbs = 0 := (Finset.sum_eq_zero_iff.mp hrest2) w
            (Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩)
          simp [Pi.single_eq_of_ne hwu, Pi.single_eq_of_ne hwv, Int.natAbs_eq_zero.mp hw0]
  · rintro (⟨u, s, hs, rfl⟩ | ⟨u, v, huv, su, hsu, sv, hsv, rfl⟩)
    · exact single_mem_rootStepSet u hs
    · exact single_add_single_mem_rootStepSet huv hsu hsv

/-- The directed step set `Φ(p, q)` from `p` toward `q`, consisting of `α ∈ rootStepSet V`
satisfying `‖q - (p + α)‖₁ + ‖α‖₁ = ‖q - p‖₁`. -/
def dirStepSet (p q : V → ℤ) : Set (V → ℤ) :=
  {α ∈ rootStepSet V | l1NormInt (q - (p + α)) + l1NormInt α = l1NormInt (q - p)}

/-- Definitional unfolding lemma for `dirStepSet`. -/
theorem dirStepSet_def (p q : V → ℤ) :
    dirStepSet p q =
      {α ∈ rootStepSet V | l1NormInt (q - (p + α)) + l1NormInt α = l1NormInt (q - p)} := rfl

@[simp, grind =] theorem mem_dirStepSet_iff {p q α : V → ℤ} :
    α ∈ dirStepSet p q ↔
      α ∈ rootStepSet V ∧ l1NormInt (q - (p + α)) + l1NormInt α = l1NormInt (q - p) := Iff.rfl

theorem mem_dirStepSet_iff_int_sub {p q α : V → ℤ} :
    α ∈ dirStepSet p q ↔
      α ∈ rootStepSet V ∧
        (l1NormInt (q - (p + α)) : ℤ) = (l1NormInt (q - p) : ℤ) - (l1NormInt α : ℤ) := by
  rw [mem_dirStepSet_iff]; exact ⟨fun ⟨hα, hn⟩ ↦ ⟨hα, by omega⟩, fun ⟨hα, hn⟩ ↦ ⟨hα, by omega⟩⟩

private lemma natAbs_sub_add_natAbs_eq_iff_of_mem_set {a d : ℤ} (ha : a ∈ ({-1, 0, 1} : Set ℤ)) :
    (d - a).natAbs + a.natAbs = d.natAbs ↔ (a ≠ 0 → 0 < a * d) := by
  rcases ha with rfl | rfl | rfl <;> constructor <;> intro h <;> omega

/-- Coordinatewise sign characterization of `dirStepSet p q`. -/
theorem mem_dirStepSet_iff_forall_support {p q α : V → ℤ} :
    α ∈ dirStepSet p q ↔
      α ∈ rootStepSet V ∧ ∀ u, α u ≠ 0 → 0 < α u * (q u - p u) := by
  rw [mem_dirStepSet_iff]; refine and_congr_right fun hα ↦ ?_
  have hle : ∀ u : V, (q u - p u).natAbs ≤ (q u - (p u + α u)).natAbs + (α u).natAbs := fun u ↦ by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      Int.natAbs_add_le (q u - (p u + α u)) (α u)
  rw [show (l1NormInt (q - (p + α)) + l1NormInt α = l1NormInt (q - p)) ↔
      ∑ u : V, ((q u - (p u + α u)).natAbs + (α u).natAbs) = ∑ u : V, (q u - p u).natAbs by
      simp only [l1NormInt_def, Pi.sub_apply, Pi.add_apply, Finset.sum_add_distrib]]
  rw [show (∑ u : V, ((q u - (p u + α u)).natAbs + (α u).natAbs) = ∑ u : V, (q u - p u).natAbs) ↔
      ∀ u : V, (q u - (p u + α u)).natAbs + (α u).natAbs = (q u - p u).natAbs from
      ⟨fun hsum u ↦ by_contra fun hne ↦ by
        have := Finset.sum_lt_sum (fun v _ ↦ hle v)
          ⟨u, Finset.mem_univ u, lt_of_le_of_ne (hle u) (Ne.symm hne)⟩
        omega, fun hc ↦ Finset.sum_congr rfl fun u _ ↦ hc u⟩]
  refine forall_congr' fun u ↦ ?_
  rw [show q u - (p u + α u) = (q u - p u) - α u by ring]
  exact natAbs_sub_add_natAbs_eq_iff_of_mem_set ((mem_rootStepSet_iff.mp hα).1 u)

/-- A directed step `α ∈ dirStepSet p q` with `α u = 1` satisfies `p u < q u`. -/
theorem lt_of_mem_dirStepSet_of_eq_one {p q α : V → ℤ} (hα : α ∈ dirStepSet p q)
    {u : V} (hu : α u = 1) : p u < q u := by
  have := (mem_dirStepSet_iff_forall_support.mp hα).2 u (by simp [hu]); rw [hu, one_mul] at this
  omega

/-- A directed step `α ∈ dirStepSet p q` with `α u = -1` satisfies `q u < p u`. -/
theorem lt_of_mem_dirStepSet_of_eq_neg_one {p q α : V → ℤ} (hα : α ∈ dirStepSet p q)
    {u : V} (hu : α u = -1) : q u < p u := by
  have := (mem_dirStepSet_iff_forall_support.mp hα).2 u (by simp [hu]); rw [hu] at this; omega

/-- Every step `α ∈ dirStepSet p q` keeps `p + α` coordinatewise inside `[min (p u) (q u),
max (p u) (q u)]`. -/
theorem coord_between_of_mem_dirStepSet {p q α : V → ℤ} (hα : α ∈ dirStepSet p q) (u : V) :
    min (p u) (q u) ≤ (p + α) u ∧ (p + α) u ≤ max (p u) (q u) := by
  rcases (mem_rootStepSet_iff.mp (mem_dirStepSet_iff_forall_support.mp hα).1).1 u with
      hu | hu | hu
  · have := lt_of_mem_dirStepSet_of_eq_neg_one hα hu; rw [Pi.add_apply, hu]
    exact ⟨by rw [min_eq_right (by omega)]; omega, by rw [le_max_iff]; left; omega⟩
  · simp only [Pi.add_apply, hu, add_zero]; exact ⟨min_le_left _ _, le_max_left _ _⟩
  · have := lt_of_mem_dirStepSet_of_eq_one hα hu; rw [Pi.add_apply, hu]
    exact ⟨by rw [min_le_iff]; left; omega, by rw [max_eq_right (by omega)]; omega⟩

@[grind =] theorem neg_mem_dirStepSet_iff {p q α : V → ℤ} :
    -α ∈ dirStepSet q p ↔ α ∈ dirStepSet p q := by
  simp only [mem_dirStepSet_iff_forall_support, neg_mem_rootStepSet_iff, Pi.neg_apply, neg_ne_zero]
  exact and_congr_right fun _ ↦ forall_congr' fun u ↦ by
    rw [show (-α u) * (p u - q u) = α u * (q u - p u) by ring]

/-- A directed step `α ∈ dirStepSet p q` is uniquely determined by its support. -/
theorem eq_of_mem_dirStepSet_of_support_eq {p q α₁ α₂ : V → ℤ}
    (h₁ : α₁ ∈ dirStepSet p q) (h₂ : α₂ ∈ dirStepSet p q)
    (hsupp : Function.support α₁ = Function.support α₂) : α₁ = α₂ := by
  funext u; by_cases hu1 : α₁ u = 0
  · have : u ∉ Function.support α₂ := by rw [← hsupp]; simp [hu1]
    exact hu1.trans (by simpa using this : α₂ u = 0).symm
  · have hu2 : α₂ u ≠ 0 := by have : u ∈ Function.support α₁ := hu1; rwa [hsupp] at this
    have hp1 := (mem_dirStepSet_iff_forall_support.mp h₁).2 u hu1
    have hp2 := (mem_dirStepSet_iff_forall_support.mp h₂).2 u hu2
    rcases (mem_rootStepSet_iff.mp h₁.1).1 u with h1 | h1 | h1 <;>
      rcases (mem_rootStepSet_iff.mp h₂.1).1 u with h2 | h2 | h2 <;> try { simp_all; done }
    · rw [h1] at hp1; rw [h2] at hp2; omega
    · rw [h1] at hp1; rw [h2] at hp2; omega

/-- A vector `α` lies in `dirStepSet p q` with `l1NormInt α = 1` iff `α ∈ stepSet p q`. -/
theorem mem_dirStepSet_and_l1NormInt_eq_one_iff {p q α : V → ℤ} :
    α ∈ dirStepSet p q ∧ l1NormInt α = 1 ↔ α ∈ stepSet p q := by
  classical
  constructor
  · rintro ⟨hα, h1⟩; rw [mem_stepSet_iff]; refine ⟨h1, ?_⟩
    have hd := (mem_dirStepSet_iff.mp hα).2; rw [h1] at hd
    rwa [l1DistInt_def, l1DistInt_def, ← l1NormInt_neg (p + α - q), neg_sub,
      ← l1NormInt_neg (p - q), neg_sub]
  · intro hα; rcases mem_stepSet_iff_exists_single.mp hα with ⟨u, ⟨hu, rfl⟩ | ⟨hu, rfl⟩⟩ <;>
    · refine ⟨mem_dirStepSet_iff_forall_support.mpr
          ⟨single_mem_rootStepSet u (by simp), fun v hv ↦ ?_⟩, by simp⟩
      have hvu : v = u := by by_contra hne; exact hv (by simp [hne])
      subst hvu; simp only [Pi.single_eq_same]; omega

/-- Decomposition of a 2-step `Pi.single u su + Pi.single v sv ∈ dirStepSet p q` into two
sequential elementary steps in `stepSet`. -/
theorem single_add_single_mem_dirStepSet_iff [DecidableEq V] {p q : V → ℤ} {u v : V}
    (huv : u ≠ v) {su sv : ℤ} (hsu : su ∈ ({-1, 1} : Set ℤ)) (hsv : sv ∈ ({-1, 1} : Set ℤ)) :
    Pi.single u su + Pi.single v sv ∈ dirStepSet p q ↔
      Pi.single u su ∈ stepSet p q ∧ Pi.single v sv ∈ stepSet (p + Pi.single u su) q := by
  have hsu0 := hsu; have hsv0 := hsv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsu0 hsv0
  have h1 : Pi.single u su ∈ stepSet p q ↔ 0 < su * (q u - p u) := by
    rcases hsu0 with rfl | rfl
    · rw [piSingle_neg_one_mem_stepSet_iff]; omega
    · rw [piSingle_one_mem_stepSet_iff]; omega
  have h2 : Pi.single v sv ∈ stepSet (p + Pi.single u su) q ↔ 0 < sv * (q v - p v) := by
    have hpu : (p + (Pi.single u su : V → ℤ)) v = p v := by simp [Pi.single_eq_of_ne huv.symm]
    rcases hsv0 with rfl | rfl
    · rw [piSingle_neg_one_mem_stepSet_iff, hpu]; omega
    · rw [piSingle_one_mem_stepSet_iff, hpu]; omega
  rw [h1, h2, mem_dirStepSet_iff_forall_support]; constructor
  · rintro ⟨_, hsupp⟩
    refine ⟨by simpa [Pi.single_eq_of_ne huv] using hsupp u (by
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne huv, add_zero]
        rcases hsu0 with rfl | rfl <;> norm_num),
      by simpa [Pi.single_eq_of_ne huv.symm] using hsupp v (by
        simp only [Pi.add_apply, Pi.single_eq_of_ne huv.symm, Pi.single_eq_same, zero_add]
        rcases hsv0 with rfl | rfl <;> norm_num)⟩
  · rintro ⟨hsu_pos, hsv_pos⟩; refine ⟨single_add_single_mem_rootStepSet huv hsu hsv, fun w hw ↦ ?_⟩
    by_cases hwu : w = u
    · subst hwu; simpa [Pi.single_eq_of_ne huv] using hsu_pos
    · by_cases hwv : w = v
      · subst hwv; simpa [Pi.single_eq_of_ne huv.symm] using hsv_pos
      · exfalso; exact hw (by simp [Pi.single_eq_of_ne hwu, Pi.single_eq_of_ne hwv])

/-- Every directed step in `dirStepSet p q` belongs to `rootStepSet V`. -/
theorem dirStepSet_subset_rootStepSet (p q : V → ℤ) : dirStepSet p q ⊆ rootStepSet V :=
  fun _ h ↦ h.1

/-- `dirStepSet p q` is finite. -/
theorem finite_dirStepSet (p q : V → ℤ) : (dirStepSet p q).Finite :=
  finite_rootStepSet.subset (dirStepSet_subset_rootStepSet p q)

@[simp] theorem dirStepSet_self (p : V → ℤ) : dirStepSet p p = ∅ := by
  ext α; simp only [Set.mem_empty_iff_false, iff_false, mem_dirStepSet_iff_forall_support, not_and]
  intro hα hzero; have hne : ∑ u : V, (α u).natAbs ≠ 0 := by
    rw [← l1NormInt_def]; rcases l1NormInt_eq_one_or_two_of_mem_rootStepSet hα with h | h <;> omega
  rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨u, _, hu⟩
  have := hzero u (by simpa using hu); omega

/-- The feasible directed step set `Φ_B(p, q) = {α ∈ Φ(p, q) | p + α ∈ B}`. -/
def feasibleDirStepSet (B : Set (V → ℤ)) (p q : V → ℤ) : Set (V → ℤ) :=
  {α ∈ dirStepSet p q | p + α ∈ B}

/-- Definitional unfolding lemma for `feasibleDirStepSet`. -/
theorem feasibleDirStepSet_def (B : Set (V → ℤ)) (p q : V → ℤ) :
    feasibleDirStepSet B p q = {α ∈ dirStepSet p q | p + α ∈ B} := rfl

@[simp, grind =] theorem mem_feasibleDirStepSet_iff {B : Set (V → ℤ)} {p q α : V → ℤ} :
    α ∈ feasibleDirStepSet B p q ↔ α ∈ dirStepSet p q ∧ p + α ∈ B := Iff.rfl

/-- `feasibleDirStepSet B p q` is finite. -/
theorem finite_feasibleDirStepSet (B : Set (V → ℤ)) (p q : V → ℤ) :
    (feasibleDirStepSet B p q).Finite := (finite_dirStepSet p q).subset fun _ h ↦ h.1

/-- The feasible step set `Φ_B(p) = {α ∈ Φ | p + α ∈ B}`. -/
def feasibleStepSet (B : Set (V → ℤ)) (p : V → ℤ) : Set (V → ℤ) :=
  {α ∈ rootStepSet V | p + α ∈ B}

/-- Definitional unfolding lemma for `feasibleStepSet`. -/
theorem feasibleStepSet_def (B : Set (V → ℤ)) (p : V → ℤ) :
    feasibleStepSet B p = {α ∈ rootStepSet V | p + α ∈ B} := rfl

@[simp, grind =] theorem mem_feasibleStepSet_iff {B : Set (V → ℤ)} {p α : V → ℤ} :
    α ∈ feasibleStepSet B p ↔ α ∈ rootStepSet V ∧ p + α ∈ B := Iff.rfl

/-- Every feasible directed step belongs to `feasibleStepSet B p`. -/
theorem feasibleDirStepSet_subset_feasibleStepSet (B : Set (V → ℤ)) (p q : V → ℤ) :
    feasibleDirStepSet B p q ⊆ feasibleStepSet B p := fun _ ⟨hα, hpα⟩ ↦ ⟨hα.1, hpα⟩

/-- `feasibleStepSet B p` is finite. -/
theorem finite_feasibleStepSet (B : Set (V → ℤ)) (p : V → ℤ) :
    (feasibleStepSet B p).Finite := finite_rootStepSet.subset fun _ h ↦ h.1

end StepSets

end Papers.arxiv_2303_06320
