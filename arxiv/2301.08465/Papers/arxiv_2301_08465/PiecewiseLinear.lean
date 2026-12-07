module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Tang, "Hinged-rulers fold in
   $2-\Theta(\frac{1}{2^{n/4}})$", arXiv:2301.08465 (v2), https://arxiv.org/abs/2301.08465v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08465.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Piecewise-Linear Structure of the Step-Cover and Rationality of the Fit

Piecewise-linear decomposition of the hinged-ruler step-cover `stepCover` into domains
`linearDomain e' i j` where `stepCover` is a rational linear combination of the segment lengths,
refinement of each domain into rational polyhedral pieces `polyhedralPiece e' i j p` cut out by
homogeneous linear inequalities with rational coefficients, rationality of the worst-case fit
`fit n` proved via Fourier–Motzkin variable elimination, and a four-segment counterexample showing
that an unrefined domain `linearDomain e' i j` need not be convex.

## Main declarations

- `Papers.arxiv_2301_08465.linearDomain`: domain `D_{e', i, j}` where `hingeRange` is minimized
  at `e'` and the partial sums of `(e', a)` attain their maximum at `i` and minimum at `j`.
- `Papers.arxiv_2301_08465.stepCover_eq_on_linearDomain`: on `linearDomain e' i j`,
  `stepCover a = partialSum e' a i - partialSum e' a j`.
- `Papers.arxiv_2301_08465.stepCover_eq_ratLinear_on_linearDomain`: explicit rational linear
  combination formula for `stepCover` on `linearDomain e' i j`.
- `Papers.arxiv_2301_08465.iUnion_linearDomain`: the domains `linearDomain e' i j` cover `ℝ^n`.
- `Papers.arxiv_2301_08465.polyhedralPiece`: polyhedral piece of `linearDomain e' i j` cut out
  by rational half-spaces for fixed extremal partial-sum indices across all sign vectors.
- `Papers.arxiv_2301_08465.linearDomain_eq_iUnion_polyhedralPiece`: decomposition of
  `linearDomain e' i j` into rational polyhedral pieces.
- `Papers.arxiv_2301_08465.exists_ratHalfSpaces_polyhedralPiece`: representation of each
  `polyhedralPiece` as a finite intersection of closed rational half-spaces.
- `Papers.arxiv_2301_08465.exists_rat_eq_fit`: rationality of the worst-case fit `fit n`.
- `Papers.arxiv_2301_08465.exists_midpoint_not_mem_linearDomain_four`,
  `Papers.arxiv_2301_08465.ne_iInter_halfSpaces_linearDomain_four`: explicit `n = 4` interior
  counterexample showing that an individual `linearDomain e' i j` need not be convex or a single
  intersection of half-spaces.

## Source correspondence

Formalizes the piecewise-linear decomposition and rationality of the fit `p_n` in Section 1
(`stepcover.tex:81`) of Colin Tang (`arXiv:2301.08465v2`).

## Formalization Notes

Section 1 (`stepcover.tex:81`) remarks that each domain `D_{e', i, j}` is itself an intersection of
rational half-spaces. Because `g(e', a) ≤ g(e, a)` compares a linear form against a maximum of
linear forms, an unrefined `D_{e', i, j}` need not be convex
(`exists_midpoint_not_mem_linearDomain_four`, `ne_iInter_halfSpaces_linearDomain_four`); instead,
each `D_{e', i, j}` is a finite union of intersections of closed rational half-spaces
(`linearDomain_eq_iUnion_polyhedralPiece`, `exists_ratHalfSpaces_polyhedralPiece`), which suffices
for `p_n ∈ ℚ` (`exists_rat_eq_fit`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2301_08465

/-- Domain of segment-length vectors `a ∈ ℝ^n` where the folding range is minimized at the sign
choice `e'`, with partial sum `s_i` maximizing and `s_j` minimizing `s_k` along `(e', a)`. -/
def linearDomain {n : ℕ} (e' : Fin n → ℤˣ) (i j : Fin (n + 1)) : Set (Fin n → ℝ) :=
  {a | (∀ e : Fin n → ℤˣ, hingeRange e' a ≤ hingeRange e a) ∧
    (∀ k : Fin (n + 1), partialSum e' a k ≤ partialSum e' a i) ∧
    (∀ k : Fin (n + 1), partialSum e' a j ≤ partialSum e' a k)}

theorem linearDomain_def {n : ℕ} (e' : Fin n → ℤˣ) (i j : Fin (n + 1)) :
    linearDomain e' i j =
      {a | (∀ e : Fin n → ℤˣ, hingeRange e' a ≤ hingeRange e a) ∧
        (∀ k : Fin (n + 1), partialSum e' a k ≤ partialSum e' a i) ∧
        (∀ k : Fin (n + 1), partialSum e' a j ≤ partialSum e' a k)} := by
  simp only [linearDomain]

@[simp]
theorem mem_linearDomain_iff {n : ℕ} {e' : Fin n → ℤˣ} {i j : Fin (n + 1)} {a : Fin n → ℝ} :
    a ∈ linearDomain e' i j ↔
      (∀ e : Fin n → ℤˣ, hingeRange e' a ≤ hingeRange e a) ∧
        (∀ k : Fin (n + 1), partialSum e' a k ≤ partialSum e' a i) ∧
        (∀ k : Fin (n + 1), partialSum e' a j ≤ partialSum e' a k) := by
  simp [linearDomain]

/-- Rational coefficient vector expressing `s_i(e', a) - s_j(e', a)` as a homogeneous rational
linear form in the segment lengths `a`. -/
def stepLinearWeight {n : ℕ} (e' : Fin n → ℤˣ) (i j : Fin (n + 1)) (k : Fin n) : ℚ :=
  (if (k : ℕ) < i then ((e' k : ℤ) : ℚ) else 0) -
    (if (k : ℕ) < j then ((e' k : ℤ) : ℚ) else 0)

theorem stepLinearWeight_def {n : ℕ} (e' : Fin n → ℤˣ) (i j : Fin (n + 1)) :
    stepLinearWeight e' i j = fun k : Fin n ↦
      (if (k : ℕ) < i then ((e' k : ℤ) : ℚ) else 0) -
        (if (k : ℕ) < j then ((e' k : ℤ) : ℚ) else 0) := by
  ext k
  simp only [stepLinearWeight]

@[simp]
theorem stepLinearWeight_apply {n : ℕ} (e' : Fin n → ℤˣ) (i j : Fin (n + 1)) (k : Fin n) :
    stepLinearWeight e' i j k =
      (if (k : ℕ) < i then ((e' k : ℤ) : ℚ) else 0) -
        (if (k : ℕ) < j then ((e' k : ℤ) : ℚ) else 0) := by
  simp only [stepLinearWeight]

/-- Every partial-sum difference `s_i - s_j` is a homogeneous linear combination of the segment
lengths with rational coefficients given by `stepLinearWeight`. -/
theorem partialSum_sub_eq_ratLinear {n : ℕ} (e' : Fin n → ℤˣ) (a : Fin n → ℝ)
    (i j : Fin (n + 1)) :
    partialSum e' a i - partialSum e' a j =
      ∑ k : Fin n, (stepLinearWeight e' i j k : ℝ) * a k := by
  rw [partialSum_apply, partialSum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [stepLinearWeight_apply]
  split_ifs <;> push_cast <;> ring

private lemma hingeRange_eq_sub_of_bounds {n : ℕ} {e : Fin n → ℤˣ} {a : Fin n → ℝ}
    {i j : Fin (n + 1)}
    (hi : ∀ k : Fin (n + 1), partialSum e a k ≤ partialSum e a i)
    (hj : ∀ k : Fin (n + 1), partialSum e a j ≤ partialSum e a k) :
    hingeRange e a = partialSum e a i - partialSum e a j := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty (partialSum e a) = partialSum e a i :=
    le_antisymm ((Finset.sup'_le_iff Finset.univ_nonempty (partialSum e a)).mpr fun k _ ↦ hi k)
      (Finset.le_sup' (partialSum e a) (Finset.mem_univ i))
  have hinf : Finset.univ.inf' Finset.univ_nonempty (partialSum e a) = partialSum e a j :=
    le_antisymm (Finset.inf'_le (partialSum e a) (Finset.mem_univ j))
      ((Finset.le_inf'_iff Finset.univ_nonempty (partialSum e a)).mpr fun k _ ↦ hj k)
  rw [hingeRange_apply, hsup, hinf]

/-- On `linearDomain e' i j`, the folding range at `e'` equals `s_i - s_j`. -/
theorem hingeRange_eq_on_linearDomain {n : ℕ} {e' : Fin n → ℤˣ} {i j : Fin (n + 1)}
    {a : Fin n → ℝ} (ha : a ∈ linearDomain e' i j) :
    hingeRange e' a = partialSum e' a i - partialSum e' a j := by
  rcases mem_linearDomain_iff.mp ha with ⟨_, hi, hj⟩
  exact hingeRange_eq_sub_of_bounds hi hj

/-- On `linearDomain e' i j`, the step-cover `f(a)` coincides with the linear functional
`s_i(e', a) - s_j(e', a)`. -/
theorem stepCover_eq_on_linearDomain {n : ℕ} {e' : Fin n → ℤˣ} {i j : Fin (n + 1)}
    {a : Fin n → ℝ} (ha : a ∈ linearDomain e' i j) :
    stepCover a = partialSum e' a i - partialSum e' a j := by
  rcases mem_linearDomain_iff.mp ha with ⟨hmin, hi, hj⟩
  have hsc : stepCover a = hingeRange e' a :=
    le_antisymm (stepCover_le_hingeRange e' a) ((le_stepCover_iff a).mpr hmin)
  rw [hsc, hingeRange_eq_sub_of_bounds hi hj]

/-- On `linearDomain e' i j`, the step-cover `f(a)` is an explicit rational linear combination of
the segment lengths `(a_0, ..., a_{n - 1})`. -/
theorem stepCover_eq_ratLinear_on_linearDomain {n : ℕ} {e' : Fin n → ℤˣ} {i j : Fin (n + 1)}
    {a : Fin n → ℝ} (ha : a ∈ linearDomain e' i j) :
    stepCover a =
      ∑ k : Fin n,
        (((if (k : ℕ) < i then ((e' k : ℤ) : ℚ) else 0) -
          (if (k : ℕ) < j then ((e' k : ℤ) : ℚ) else 0)) : ℝ) * a k := by
  rw [stepCover_eq_on_linearDomain ha, partialSum_sub_eq_ratLinear]
  simp only [stepLinearWeight_apply, Rat.cast_sub]

/-- Every segment-length vector in `ℝ^n` belongs to at least one piecewise-linear domain
`linearDomain e' i j`. -/
theorem exists_mem_linearDomain {n : ℕ} (a : Fin n → ℝ) :
    ∃ (e' : Fin n → ℤˣ) (i j : Fin (n + 1)), a ∈ linearDomain e' i j := by
  obtain ⟨e', he'⟩ := exists_hingeRange_eq_stepCover a
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (partialSum e' a)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (partialSum e' a)
  refine ⟨e', i, j, mem_linearDomain_iff.mpr ⟨fun e ↦ he' ▸ stepCover_le_hingeRange e a,
    fun k ↦ hi ▸ Finset.le_sup' (partialSum e' a) (Finset.mem_univ k),
    fun k ↦ hj ▸ Finset.inf'_le (partialSum e' a) (Finset.mem_univ k)⟩⟩

/-- The finitely many piecewise-linear domains `linearDomain e' i j` cover the entire space
`ℝ^n`. -/
theorem iUnion_linearDomain (n : ℕ) :
    (⋃ (e' : Fin n → ℤˣ) (i : Fin (n + 1)) (j : Fin (n + 1)), linearDomain e' i j) =
      Set.univ := by
  ext a
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact exists_mem_linearDomain a

/-- The unit hypercube `[0, 1]^n` is covered by the domains `linearDomain e' i j`. -/
theorem unitCube_subset_iUnion_linearDomain (n : ℕ) :
    unitCube n ⊆
      ⋃ (e' : Fin n → ℤˣ) (i : Fin (n + 1)) (j : Fin (n + 1)), linearDomain e' i j := by
  rw [iUnion_linearDomain]
  exact Set.subset_univ _

/-- Refined polyhedral piece of `linearDomain e' i j` indexed by a choice `p e` of maximizing and
minimizing partial-sum indices for each sign vector `e`, cut out by rational half-spaces. -/
def polyhedralPiece {n : ℕ} (e' : Fin n → ℤˣ) (i j : Fin (n + 1))
    (p : (Fin n → ℤˣ) → Fin (n + 1) × Fin (n + 1)) : Set (Fin n → ℝ) :=
  {a | (∀ k : Fin (n + 1), partialSum e' a k ≤ partialSum e' a i) ∧
    (∀ k : Fin (n + 1), partialSum e' a j ≤ partialSum e' a k) ∧
    (∀ (e : Fin n → ℤˣ) (k : Fin (n + 1)), partialSum e a k ≤ partialSum e a (p e).1) ∧
    (∀ (e : Fin n → ℤˣ) (k : Fin (n + 1)), partialSum e a (p e).2 ≤ partialSum e a k) ∧
    (∀ e : Fin n → ℤˣ,
      partialSum e' a i - partialSum e' a j ≤ partialSum e a (p e).1 - partialSum e a (p e).2)}

theorem polyhedralPiece_def {n : ℕ} (e' : Fin n → ℤˣ) (i j : Fin (n + 1))
    (p : (Fin n → ℤˣ) → Fin (n + 1) × Fin (n + 1)) :
    polyhedralPiece e' i j p =
      {a | (∀ k : Fin (n + 1), partialSum e' a k ≤ partialSum e' a i) ∧
        (∀ k : Fin (n + 1), partialSum e' a j ≤ partialSum e' a k) ∧
        (∀ (e : Fin n → ℤˣ) (k : Fin (n + 1)), partialSum e a k ≤ partialSum e a (p e).1) ∧
        (∀ (e : Fin n → ℤˣ) (k : Fin (n + 1)), partialSum e a (p e).2 ≤ partialSum e a k) ∧
        (∀ e : Fin n → ℤˣ,
          partialSum e' a i - partialSum e' a j ≤
            partialSum e a (p e).1 - partialSum e a (p e).2)} := by
  simp only [polyhedralPiece]

@[simp]
theorem mem_polyhedralPiece_iff {n : ℕ} {e' : Fin n → ℤˣ} {i j : Fin (n + 1)}
    {p : (Fin n → ℤˣ) → Fin (n + 1) × Fin (n + 1)} {a : Fin n → ℝ} :
    a ∈ polyhedralPiece e' i j p ↔
      (∀ k : Fin (n + 1), partialSum e' a k ≤ partialSum e' a i) ∧
        (∀ k : Fin (n + 1), partialSum e' a j ≤ partialSum e' a k) ∧
        (∀ (e : Fin n → ℤˣ) (k : Fin (n + 1)), partialSum e a k ≤ partialSum e a (p e).1) ∧
        (∀ (e : Fin n → ℤˣ) (k : Fin (n + 1)), partialSum e a (p e).2 ≤ partialSum e a k) ∧
        (∀ e : Fin n → ℤˣ,
          partialSum e' a i - partialSum e' a j ≤
            partialSum e a (p e).1 - partialSum e a (p e).2) := by
  simp [polyhedralPiece]

/-- Every polyhedral piece `polyhedralPiece e' i j p` is contained in `linearDomain e' i j`. -/
theorem polyhedralPiece_subset_linearDomain {n : ℕ} (e' : Fin n → ℤˣ) (i j : Fin (n + 1))
    (p : (Fin n → ℤˣ) → Fin (n + 1) × Fin (n + 1)) :
    polyhedralPiece e' i j p ⊆ linearDomain e' i j := by
  intro a ha
  rcases mem_polyhedralPiece_iff.mp ha with ⟨hi, hj, _, _, hcmp⟩
  refine mem_linearDomain_iff.mpr ⟨fun e ↦ ?_, hi, hj⟩
  rw [hingeRange_eq_sub_of_bounds hi hj]
  exact (hcmp e).trans (partialSum_sub_le_hingeRange e a (p e).1 (p e).2)

/-- Each piecewise-linear domain `linearDomain e' i j` decomposes as the union of the rational
polyhedral pieces `polyhedralPiece e' i j p` over all extremal index choices `p`. -/
theorem linearDomain_eq_iUnion_polyhedralPiece {n : ℕ} (e' : Fin n → ℤˣ) (i j : Fin (n + 1)) :
    linearDomain e' i j =
      ⋃ p : (Fin n → ℤˣ) → Fin (n + 1) × Fin (n + 1), polyhedralPiece e' i j p := by
  classical
  apply Set.Subset.antisymm
  · intro a ha
    rcases mem_linearDomain_iff.mp ha with ⟨hmin, hi, hj⟩
    have hsup : ∀ e : Fin n → ℤˣ, ∃ u : Fin (n + 1),
        Finset.univ.sup' Finset.univ_nonempty (partialSum e a) = partialSum e a u :=
      fun e ↦ by
        obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (partialSum e a)
        exact ⟨u, hu⟩
    have hinf : ∀ e : Fin n → ℤˣ, ∃ v : Fin (n + 1),
        Finset.univ.inf' Finset.univ_nonempty (partialSum e a) = partialSum e a v :=
      fun e ↦ by
        obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (partialSum e a)
        exact ⟨v, hv⟩
    let p : (Fin n → ℤˣ) → Fin (n + 1) × Fin (n + 1) :=
      fun e ↦ (Classical.choose (hsup e), Classical.choose (hinf e))
    refine Set.mem_iUnion.mpr ⟨p, mem_polyhedralPiece_iff.mpr ⟨hi, hj, ?_, ?_, ?_⟩⟩
    · intro e k
      have hu := Classical.choose_spec (hsup e)
      change partialSum e a k ≤ partialSum e a (Classical.choose (hsup e))
      rw [← hu]
      exact Finset.le_sup' (partialSum e a) (Finset.mem_univ k)
    · intro e k
      have hv := Classical.choose_spec (hinf e)
      change partialSum e a (Classical.choose (hinf e)) ≤ partialSum e a k
      rw [← hv]
      exact Finset.inf'_le (partialSum e a) (Finset.mem_univ k)
    · intro e
      have hu := Classical.choose_spec (hsup e)
      have hv := Classical.choose_spec (hinf e)
      change partialSum e' a i - partialSum e' a j ≤
        partialSum e a (Classical.choose (hsup e)) - partialSum e a (Classical.choose (hinf e))
      rw [← hu, ← hv, ← hingeRange_apply, ← hingeRange_eq_sub_of_bounds hi hj]
      exact hmin e
  · exact Set.iUnion_subset (polyhedralPiece_subset_linearDomain e' i j)

/-- The unit hypercube `[0, 1]^n` decomposes as the finite union of its intersections with all
rational polyhedral pieces `polyhedralPiece e' i j p`. -/
theorem unitCube_eq_iUnion_inter_polyhedralPiece (n : ℕ) :
    unitCube n =
      ⋃ (e' : Fin n → ℤˣ) (i : Fin (n + 1)) (j : Fin (n + 1))
        (p : (Fin n → ℤˣ) → Fin (n + 1) × Fin (n + 1)),
        unitCube n ∩ polyhedralPiece e' i j p := by
  ext a
  simp only [Set.mem_iUnion, Set.mem_inter_iff]
  refine ⟨fun ha ↦ ?_, fun ⟨_, _, _, _, ha, _⟩ ↦ ha⟩
  obtain ⟨e', i, j, hlin⟩ := exists_mem_linearDomain a
  rw [linearDomain_eq_iUnion_polyhedralPiece] at hlin
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hlin
  exact ⟨e', i, j, p, ha, hp⟩

/-! ### Private polyhedral and Fourier–Motzkin helpers -/

private abbrev RatConstraint (m : ℕ) := (Fin m → ℚ) × ℚ

private def evalRatLinear {m : ℕ} (c : Fin m → ℚ) (x : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, (c k : ℝ) * x k

private def inRatPolyhedron {m : ℕ} (L : List (RatConstraint m)) (x : Fin m → ℝ) : Prop :=
  ∀ p ∈ L, evalRatLinear p.1 x ≤ (p.2 : ℝ)

private lemma continuous_evalRatLinear {m : ℕ} (c : Fin m → ℚ) :
    Continuous (evalRatLinear c) := by
  unfold evalRatLinear
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert k s hks ih =>
    simp only [Finset.sum_insert hks]
    exact (continuous_const.mul (continuous_apply k)).add ih

private lemma isClosed_satisfiesList {m : ℕ} (L : List (RatConstraint m)) :
    IsClosed {x : Fin m → ℝ | inRatPolyhedron L x} := by
  induction L with
  | nil =>
    have heq : {x : Fin m → ℝ | inRatPolyhedron [] x} = Set.univ := by
      ext x
      simp [inRatPolyhedron]
    rw [heq]
    exact isClosed_univ
  | cons p tl ih =>
    have heq : {x : Fin m → ℝ | inRatPolyhedron (p :: tl) x} =
        {x : Fin m → ℝ | evalRatLinear p.1 x ≤ (p.2 : ℝ)} ∩
          {x : Fin m → ℝ | inRatPolyhedron tl x} := by
      ext x
      simp [inRatPolyhedron]
    rw [heq]
    exact (isClosed_le (continuous_evalRatLinear p.1) continuous_const).inter ih

private noncomputable def pieceHalfSpaceVectors {n : ℕ} (e' : Fin n → ℤˣ) (i j : Fin (n + 1))
    (p : (Fin n → ℤˣ) → Fin (n + 1) × Fin (n + 1)) : List (Fin n → ℚ) :=
  let idx := (Finset.univ : Finset (Fin (n + 1))).toList
  let signs := (Finset.univ : Finset (Fin n → ℤˣ)).toList
  (idx.map fun k ↦ stepLinearWeight e' k i) ++
    (idx.map fun k ↦ stepLinearWeight e' j k) ++
    (signs.flatMap fun e ↦ idx.map fun k ↦ stepLinearWeight e k (p e).1) ++
    (signs.flatMap fun e ↦ idx.map fun k ↦ stepLinearWeight e (p e).2 k) ++
    (signs.map fun e m ↦ stepLinearWeight e' i j m - stepLinearWeight e (p e).1 (p e).2 m)

private lemma mem_polyhedralPiece_iff_halfSpaces {n : ℕ} (e' : Fin n → ℤˣ) (i j : Fin (n + 1))
    (p : (Fin n → ℤˣ) → Fin (n + 1) × Fin (n + 1)) (a : Fin n → ℝ) :
    a ∈ polyhedralPiece e' i j p ↔
      ∀ c ∈ pieceHalfSpaceVectors e' i j p, evalRatLinear c a ≤ 0 := by
  have hsub : ∀ (e : Fin n → ℤˣ) (u v : Fin (n + 1)),
      partialSum e a u ≤ partialSum e a v ↔ evalRatLinear (stepLinearWeight e u v) a ≤ 0 := by
    intro e u v
    rw [← sub_nonpos, partialSum_sub_eq_ratLinear]
    rfl
  have hcmp : ∀ e : Fin n → ℤˣ,
      partialSum e' a i - partialSum e' a j ≤ partialSum e a (p e).1 - partialSum e a (p e).2 ↔
        evalRatLinear
          (fun m ↦ stepLinearWeight e' i j m - stepLinearWeight e (p e).1 (p e).2 m) a ≤ 0 := by
    intro e
    rw [← sub_nonpos, partialSum_sub_eq_ratLinear, partialSum_sub_eq_ratLinear,
      ← Finset.sum_sub_distrib]
    have hsum : (∑ m : Fin n,
        ((stepLinearWeight e' i j m : ℝ) * a m -
          (stepLinearWeight e (p e).1 (p e).2 m : ℝ) * a m)) =
        evalRatLinear
          (fun m ↦ stepLinearWeight e' i j m - stepLinearWeight e (p e).1 (p e).2 m) a := by
      unfold evalRatLinear
      refine Finset.sum_congr rfl fun m _ ↦ by push_cast; ring
    rw [hsum]
  rw [mem_polyhedralPiece_iff]
  simp only [pieceHalfSpaceVectors, List.mem_append, List.mem_map, List.mem_flatMap,
    Finset.mem_toList, Finset.mem_univ, true_and]
  refine ⟨?_, fun hall ↦
    ⟨fun k ↦ (hsub e' k i).mpr (hall _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨k, rfl⟩))))),
      fun k ↦ (hsub e' j k).mpr (hall _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, rfl⟩))))),
      fun e k ↦ (hsub e k (p e).1).mpr (hall _ (Or.inl (Or.inl (Or.inr ⟨e, k, rfl⟩)))),
      fun e k ↦ (hsub e (p e).2 k).mpr (hall _ (Or.inl (Or.inr ⟨e, k, rfl⟩))),
      fun e ↦ (hcmp e).mpr (hall _ (Or.inr ⟨e, rfl⟩))⟩⟩
  rintro ⟨h1, h2, h3, h4, h5⟩ c ((((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨e, k, rfl⟩) | ⟨e, k, rfl⟩) | ⟨e, rfl⟩)
  · exact (hsub e' k i).mp (h1 k)
  · exact (hsub e' j k).mp (h2 k)
  · exact (hsub e k (p e).1).mp (h3 e k)
  · exact (hsub e (p e).2 k).mp (h4 e k)
  · exact (hcmp e).mp (h5 e)

/-- Every polyhedral piece `polyhedralPiece e' i j p` is a finite intersection of closed
half-spaces in `ℝ^n` whose defining linear forms have rational coefficients. -/
theorem exists_ratHalfSpaces_polyhedralPiece {n : ℕ} (e' : Fin n → ℤˣ) (i j : Fin (n + 1))
    (p : (Fin n → ℤˣ) → Fin (n + 1) × Fin (n + 1)) :
    ∃ S : Finset (Fin n → ℚ),
      polyhedralPiece e' i j p =
        ⋂ c ∈ S, {a : Fin n → ℝ | ∑ k : Fin n, (c k : ℝ) * a k ≤ 0} := by
  classical
  refine ⟨(pieceHalfSpaceVectors e' i j p).toFinset, ?_⟩
  ext a
  rw [mem_polyhedralPiece_iff_halfSpaces]
  simp [evalRatLinear]

private noncomputable def cubePieceConstraints {n : ℕ} (e' : Fin n → ℤˣ) (i j : Fin (n + 1))
    (p : (Fin n → ℤˣ) → Fin (n + 1) × Fin (n + 1)) : List (RatConstraint n) :=
  let coords := (Finset.univ : Finset (Fin n)).toList
  (coords.map fun m ↦ (fun k ↦ if k = m then (-1 : ℚ) else 0, (0 : ℚ))) ++
    (coords.map fun m ↦ (fun k ↦ if k = m then (1 : ℚ) else 0, (1 : ℚ))) ++
    ((pieceHalfSpaceVectors e' i j p).map fun c ↦ (c, (0 : ℚ)))

private lemma mem_unitCube_inter_polyhedralPiece_iff {n : ℕ} (e' : Fin n → ℤˣ)
    (i j : Fin (n + 1)) (p : (Fin n → ℤˣ) → Fin (n + 1) × Fin (n + 1)) (a : Fin n → ℝ) :
    a ∈ unitCube n ∩ polyhedralPiece e' i j p ↔
      inRatPolyhedron (cubePieceConstraints e' i j p) a := by
  have hbasis : ∀ (m : Fin n) (s : ℚ),
      evalRatLinear (fun k ↦ if k = m then s else 0) a = (s : ℝ) * a m := by
    intro m s
    unfold evalRatLinear
    have hsum : (∑ k : Fin n, ((if k = m then s else 0 : ℚ) : ℝ) * a k) =
        ∑ k : Fin n, if k = m then (s : ℝ) * a k else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq' Finset.univ m]
    simp
  rw [Set.mem_inter_iff, mem_unitCube_iff, mem_polyhedralPiece_iff_halfSpaces]
  simp only [inRatPolyhedron, cubePieceConstraints, List.mem_append, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hcube, hpiece⟩ q ((hq | hq) | hq)
    · rcases hq with ⟨m, rfl⟩
      rw [hbasis m (-1)]
      have hm := (hcube m).1
      push_cast
      linarith
    · rcases hq with ⟨m, rfl⟩
      rw [hbasis m 1]
      have hm := (hcube m).2
      push_cast
      linarith
    · rcases hq with ⟨c, hc, rfl⟩
      simpa using hpiece c hc
  · intro hall
    refine ⟨fun m ↦ ⟨?_, ?_⟩, fun c hc ↦ ?_⟩
    · have h1 := hall (fun k ↦ if k = m then (-1 : ℚ) else 0, 0) (Or.inl (Or.inl ⟨m, rfl⟩))
      rw [hbasis m (-1)] at h1
      push_cast at h1
      linarith
    · have h2 := hall (fun k ↦ if k = m then (1 : ℚ) else 0, 1) (Or.inl (Or.inr ⟨m, rfl⟩))
      rw [hbasis m 1] at h2
      push_cast at h2
      linarith
    · have h3 := hall (c, 0) (Or.inr ⟨c, hc, rfl⟩)
      simpa using h3

/-- Every polyhedral piece `polyhedralPiece e' i j p` is a closed subset of `ℝ^n`. -/
theorem isClosed_polyhedralPiece {n : ℕ} (e' : Fin n → ℤˣ) (i j : Fin (n + 1))
    (p : (Fin n → ℤˣ) → Fin (n + 1) × Fin (n + 1)) :
    IsClosed (polyhedralPiece e' i j p) := by
  have heq : polyhedralPiece e' i j p =
      {a : Fin n → ℝ |
        inRatPolyhedron ((pieceHalfSpaceVectors e' i j p).map fun c ↦ (c, 0)) a} := by
    ext a
    rw [mem_polyhedralPiece_iff_halfSpaces]
    simp [inRatPolyhedron]
  rw [heq]
  exact isClosed_satisfiesList _

private lemma list_exists_min {α : Type*} [LinearOrder α] :
    ∀ {l : List α}, l ≠ [] → ∃ m ∈ l, ∀ a ∈ l, m ≤ a
  | [], h => (h rfl).elim
  | [a], _ =>
    ⟨a, List.mem_singleton.mpr rfl, fun x hx ↦ le_of_eq (List.mem_singleton.mp hx).symm⟩
  | a :: b :: tl, _ => by
    obtain ⟨m, hm_mem, hm_le⟩ := list_exists_min (l := b :: tl) (List.cons_ne_nil b tl)
    rcases le_total a m with ham | hma
    · refine ⟨a, List.mem_cons_self .., fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact le_rfl
      · exact ham.trans (hm_le x hxtl)
    · refine ⟨m, List.mem_cons_of_mem a hm_mem, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact hma
      · exact hm_le x hxtl

private lemma exists_between_lists (A B : List ℝ) (h : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) :
    ∃ x : ℝ, (∀ a ∈ A, a ≤ x) ∧ (∀ b ∈ B, x ≤ b) := by
  by_cases hB : B = []
  · subst hB
    by_cases hA : A = []
    · subst hA
      exact ⟨0, by simp, by simp⟩
    · have hAneg : A.map Neg.neg ≠ [] := fun h0 ↦ hA (List.map_eq_nil_iff.mp h0)
      obtain ⟨m, hm_mem, hm_le⟩ := list_exists_min hAneg
      rcases List.mem_map.mp hm_mem with ⟨M, _, rfl⟩
      refine ⟨M, fun a ha ↦ ?_, by simp⟩
      exact neg_le_neg_iff.mp (hm_le (-a) (List.mem_map.mpr ⟨a, ha, rfl⟩))
  · obtain ⟨m, hm_mem, hm_le⟩ := list_exists_min hB
    exact ⟨m, fun a ha ↦ h a ha m hm_mem, hm_le⟩

private def tailVec {m : ℕ} (c : Fin (m + 1) → ℚ) : Fin m → ℚ :=
  fun k ↦ c k.succ

private lemma evalRatLinear_cons {m : ℕ} (c : Fin (m + 1) → ℚ) (x₀ : ℝ) (y : Fin m → ℝ) :
    evalRatLinear c (Fin.cons x₀ y) = (c 0 : ℝ) * x₀ + evalRatLinear (tailVec c) y := by
  unfold evalRatLinear tailVec
  rw [Fin.sum_univ_succ]
  simp

private def combineConstraint {m : ℕ} (p q : RatConstraint (m + 1)) : RatConstraint m :=
  (fun k ↦ (-q.1 0) * p.1 k.succ + p.1 0 * q.1 k.succ, (-q.1 0) * p.2 + p.1 0 * q.2)

private lemma evalRatLinear_combineConstraint {m : ℕ} (p q : RatConstraint (m + 1))
    (y : Fin m → ℝ) :
    evalRatLinear (combineConstraint p q).1 y =
      (-(q.1 0 : ℝ)) * evalRatLinear (tailVec p.1) y +
        (p.1 0 : ℝ) * evalRatLinear (tailVec q.1) y := by
  unfold evalRatLinear combineConstraint tailVec
  have hcongr : (∑ k : Fin m, (((-q.1 0) * p.1 k.succ + p.1 0 * q.1 k.succ : ℚ) : ℝ) * y k) =
      ∑ k : Fin m,
        ((-(q.1 0 : ℝ)) * ((p.1 k.succ : ℝ) * y k) +
          (p.1 0 : ℝ) * ((q.1 k.succ : ℝ) * y k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private def fmElimStep {m : ℕ} (L : List (RatConstraint (m + 1))) : List (RatConstraint m) :=
  let L₀ := L.filter fun p ↦ decide (p.1 0 = 0)
  let Lpos := L.filter fun p ↦ decide (0 < p.1 0)
  let Lneg := L.filter fun p ↦ decide (p.1 0 < 0)
  (L₀.map fun p ↦ (tailVec p.1, p.2)) ++
    (Lpos.flatMap fun p ↦ Lneg.map fun q ↦ combineConstraint p q)

private lemma satisfies_fmElimStep {m : ℕ} (L : List (RatConstraint (m + 1))) (y : Fin m → ℝ) :
    inRatPolyhedron (fmElimStep L) y ↔ ∃ x₀ : ℝ, inRatPolyhedron L (Fin.cons x₀ y) := by
  constructor
  · intro hy
    let Lpos := L.filter fun p ↦ decide (0 < p.1 0)
    let Lneg := L.filter fun p ↦ decide (p.1 0 < 0)
    let A : List ℝ :=
      Lneg.map fun q ↦ (evalRatLinear (tailVec q.1) y - (q.2 : ℝ)) / (-(q.1 0 : ℝ))
    let B : List ℝ :=
      Lpos.map fun p ↦ ((p.2 : ℝ) - evalRatLinear (tailVec p.1) y) / (p.1 0 : ℝ)
    have hAB : ∀ a ∈ A, ∀ b ∈ B, a ≤ b := by
      intro a ha b hb
      rcases List.mem_map.mp ha with ⟨q, hq_mem, rfl⟩
      rcases List.mem_map.mp hb with ⟨p, hp_mem, rfl⟩
      have hq_lt : q.1 0 < 0 := by simpa [Lneg] using (List.mem_filter.mp hq_mem).2
      have hp_pos : 0 < p.1 0 := by simpa [Lpos] using (List.mem_filter.mp hp_mem).2
      have hcomb_mem : combineConstraint p q ∈ fmElimStep L := by
        simp only [fmElimStep, List.mem_append, List.mem_flatMap, List.mem_map]
        exact Or.inr ⟨p, hp_mem, q, hq_mem, rfl⟩
      have hineq := hy (combineConstraint p q) hcomb_mem
      rw [evalRatLinear_combineConstraint] at hineq
      have hrhs : ((combineConstraint p q).2 : ℝ) =
          (-(q.1 0 : ℝ)) * (p.2 : ℝ) + (p.1 0 : ℝ) * (q.2 : ℝ) := by
        simp only [combineConstraint]; push_cast; ring
      rw [hrhs] at hineq
      have hα : (0 : ℝ) < (p.1 0 : ℝ) := Rat.cast_pos.mpr hp_pos
      have hδ : (0 : ℝ) < -(q.1 0 : ℝ) := neg_pos.mpr (Rat.cast_lt_zero.mpr hq_lt)
      have hcross : (p.1 0 : ℝ) * (evalRatLinear (tailVec q.1) y - (q.2 : ℝ)) ≤
          (-(q.1 0 : ℝ)) * ((p.2 : ℝ) - evalRatLinear (tailVec p.1) y) := by linarith
      have hmul := mul_le_mul_of_nonneg_right hcross (inv_nonneg.mpr (mul_pos hα hδ).le)
      have hα_ne : (p.1 0 : ℝ) ≠ 0 := hα.ne'
      have hq_ne : (q.1 0 : ℝ) ≠ 0 := (Rat.cast_lt_zero.mpr hq_lt).ne
      have hlhs_eq :
          (p.1 0 : ℝ) * (evalRatLinear (tailVec q.1) y - (q.2 : ℝ)) *
              ((p.1 0 : ℝ) * (-(q.1 0 : ℝ)))⁻¹ =
            (evalRatLinear (tailVec q.1) y - (q.2 : ℝ)) / (-(q.1 0 : ℝ)) := by
        field_simp [hα_ne, hq_ne]
      have hrhs_eq :
          (-(q.1 0 : ℝ)) * ((p.2 : ℝ) - evalRatLinear (tailVec p.1) y) *
              ((p.1 0 : ℝ) * (-(q.1 0 : ℝ)))⁻¹ =
            ((p.2 : ℝ) - evalRatLinear (tailVec p.1) y) / (p.1 0 : ℝ) := by
        field_simp [hα_ne, hq_ne]
      rwa [hlhs_eq, hrhs_eq] at hmul
    obtain ⟨x₀, hxA, hxB⟩ := exists_between_lists A B hAB
    refine ⟨x₀, fun p hp ↦ ?_⟩
    rw [evalRatLinear_cons]
    rcases lt_trichotomy (p.1 0) 0 with hlt | heq | hgt
    · have hp_neg : p ∈ Lneg := List.mem_filter.mpr ⟨hp, by simpa using hlt⟩
      have hbound := hxA ((evalRatLinear (tailVec p.1) y - (p.2 : ℝ)) / (-(p.1 0 : ℝ)))
        (List.mem_map.mpr ⟨p, hp_neg, rfl⟩)
      have hδ : (0 : ℝ) < -(p.1 0 : ℝ) := neg_pos.mpr (Rat.cast_lt_zero.mpr hlt)
      have hmul := mul_le_mul_of_nonneg_left hbound hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at hmul
      linarith
    · have hp_zero : (tailVec p.1, p.2) ∈ fmElimStep L := by
        simp only [fmElimStep, List.mem_append, List.mem_map, List.mem_filter]
        exact Or.inl ⟨p, ⟨hp, by simpa using heq⟩, rfl⟩
      simp only [heq, Rat.cast_zero, zero_mul, zero_add]
      exact hy (tailVec p.1, p.2) hp_zero
    · have hp_pos : p ∈ Lpos := List.mem_filter.mpr ⟨hp, by simpa using hgt⟩
      have hbound := hxB (((p.2 : ℝ) - evalRatLinear (tailVec p.1) y) / (p.1 0 : ℝ))
        (List.mem_map.mpr ⟨p, hp_pos, rfl⟩)
      have hα : (0 : ℝ) < (p.1 0 : ℝ) := Rat.cast_pos.mpr hgt
      have hmul := mul_le_mul_of_nonneg_left hbound hα.le
      rw [mul_div_cancel₀ _ hα.ne'] at hmul
      linarith
  · rintro ⟨x₀, hx₀⟩ r hr
    simp only [fmElimStep, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_filter, decide_eq_true_eq] at hr
    rcases hr with ⟨p, ⟨hp, hp0⟩, rfl⟩ | ⟨p, ⟨hp, hp_pos⟩, q, ⟨hq, hq_lt⟩, rfl⟩
    · have h := hx₀ p hp
      rwa [evalRatLinear_cons, hp0, Rat.cast_zero, zero_mul, zero_add] at h
    · have hp_ineq := hx₀ p hp
      have hq_ineq := hx₀ q hq
      rw [evalRatLinear_cons] at hp_ineq hq_ineq
      rw [evalRatLinear_combineConstraint]
      have hrhs : ((combineConstraint p q).2 : ℝ) =
          (-(q.1 0 : ℝ)) * (p.2 : ℝ) + (p.1 0 : ℝ) * (q.2 : ℝ) := by
        simp only [combineConstraint]; push_cast; ring
      rw [hrhs]
      have hα : (0 : ℝ) < (p.1 0 : ℝ) := Rat.cast_pos.mpr hp_pos
      have hδ : (0 : ℝ) < -(q.1 0 : ℝ) := neg_pos.mpr (Rat.cast_lt_zero.mpr hq_lt)
      have h1 := mul_le_mul_of_nonneg_left hp_ineq hδ.le
      have h2 := mul_le_mul_of_nonneg_left hq_ineq hα.le
      have hcancel :
          (-(q.1 0 : ℝ)) * ((p.1 0 : ℝ) * x₀) + (p.1 0 : ℝ) * ((q.1 0 : ℝ) * x₀) = 0 := by ring
      linarith

private def fmElimN : ∀ n : ℕ, List (RatConstraint (n + 1)) → List (RatConstraint 1)
  | 0, L => L
  | n + 1, L => fmElimN n (fmElimStep L)

private lemma cons_snoc_eq {n : ℕ} (x₀ : ℝ) (y : Fin n → ℝ) (z : ℝ) :
    Fin.cons (α := fun _ ↦ ℝ) x₀ (Fin.snoc (α := fun _ ↦ ℝ) y z) =
      Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons (α := fun _ ↦ ℝ) x₀ y) z := by
  ext i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [Fin.cons_zero, h0, Fin.snoc_castSucc, Fin.cons_zero]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · have hlast : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
      rw [Fin.cons_succ, Fin.snoc_last, hlast, Fin.snoc_last]
    · have hsucc : j.castSucc.succ = j.succ.castSucc := by ext; simp
      rw [Fin.cons_succ, Fin.snoc_castSucc, hsucc, Fin.snoc_castSucc, Fin.cons_succ]

private lemma satisfies_fmElimN :
    ∀ (n : ℕ) (L : List (RatConstraint (n + 1))) (z : ℝ),
      inRatPolyhedron (fmElimN n L) (fun _ ↦ z) ↔
        ∃ x : Fin n → ℝ, inRatPolyhedron L (Fin.snoc x z)
  | 0, L, z => by
    simp only [fmElimN]
    refine ⟨fun hz ↦ ⟨Fin.elim0, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hfn : Fin.snoc (α := fun _ ↦ ℝ) (Fin.elim0 : Fin 0 → ℝ) z = (fun _ : Fin 1 ↦ z) := by
        ext i
        have hi : i = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        rw [hi, Fin.snoc_last]
      rwa [hfn]
    · have hfn : Fin.snoc (α := fun _ ↦ ℝ) x z = (fun _ : Fin 1 ↦ z) := by
        ext i
        have hi : i = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        rw [hi, Fin.snoc_last]
      rwa [hfn] at hx
  | n + 1, L, z => by
    simp only [fmElimN, satisfies_fmElimN n (fmElimStep L) z]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · obtain ⟨x₀, hx₀⟩ := (satisfies_fmElimStep L (Fin.snoc y z)).mp hy
      rw [cons_snoc_eq] at hx₀
      exact ⟨Fin.cons x₀ y, hx₀⟩
    · refine ⟨Fin.tail x, (satisfies_fmElimStep L (Fin.snoc (Fin.tail x) z)).mpr ⟨x 0, ?_⟩⟩
      rwa [cons_snoc_eq, Fin.cons_self_tail]

private lemma evalRatLinear_snoc {n : ℕ} (c : Fin n → ℚ) (c_last : ℚ) (x : Fin n → ℝ) (z : ℝ) :
    evalRatLinear (Fin.snoc c c_last) (Fin.snoc x z) = evalRatLinear c x + (c_last : ℝ) * z := by
  unfold evalRatLinear
  rw [Fin.sum_univ_castSucc]
  simp

private lemma exists_rat_max_of_compact_rat_poly {n : ℕ} (L : List (RatConstraint n))
    (w : Fin n → ℚ)
    (hcompact : IsCompact {x : Fin n → ℝ | inRatPolyhedron L x})
    (hne : {x : Fin n → ℝ | inRatPolyhedron L x}.Nonempty) :
    ∃ (q : ℚ) (a : Fin n → ℝ),
      inRatPolyhedron L a ∧
        IsMaxOn (evalRatLinear w) {x : Fin n → ℝ | inRatPolyhedron L x} a ∧
        evalRatLinear w a = (q : ℝ) := by
  obtain ⟨a₀, ha₀_mem, ha₀_max⟩ :=
    hcompact.exists_isMaxOn hne (continuous_evalRatLinear w).continuousOn
  set M : ℝ := evalRatLinear w a₀
  let objUpper : RatConstraint (n + 1) := (Fin.snoc (-w) 1, 0)
  let objLower : RatConstraint (n + 1) := (Fin.snoc w (-1), 0)
  let L' : List (RatConstraint (n + 1)) :=
    objUpper :: objLower :: L.map (fun p ↦ (Fin.snoc p.1 0, p.2))
  have hL'_iff : ∀ (x : Fin n → ℝ) (z : ℝ),
      inRatPolyhedron L' (Fin.snoc x z) ↔ z = evalRatLinear w x ∧ inRatPolyhedron L x := by
    intro x z
    simp only [inRatPolyhedron, L', List.mem_cons, List.mem_map, forall_eq_or_imp]
    have hneg : evalRatLinear (-w) x = -evalRatLinear w x := by
      unfold evalRatLinear
      simp [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have hup : evalRatLinear objUpper.1 (Fin.snoc x z) ≤ (objUpper.2 : ℝ) ↔
        z ≤ evalRatLinear w x := by
      simp only [objUpper, evalRatLinear_snoc, hneg, Rat.cast_one, one_mul, Rat.cast_zero]
      constructor <;> intro h <;> linarith
    have hlo : evalRatLinear objLower.1 (Fin.snoc x z) ≤ (objLower.2 : ℝ) ↔
        evalRatLinear w x ≤ z := by
      simp only [objLower, evalRatLinear_snoc, Rat.cast_neg, Rat.cast_one, Rat.cast_zero]
      constructor <;> intro h <;> linarith
    rw [hup, hlo]
    refine ⟨fun ⟨h1, h2, hrest⟩ ↦ ⟨le_antisymm h1 h2, fun p hp ↦ ?_⟩,
      fun ⟨rfl, hx⟩ ↦ ⟨le_rfl, le_rfl, ?_⟩⟩
    · simpa [evalRatLinear_snoc] using hrest (Fin.snoc p.1 0, p.2) ⟨p, hp, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      simpa [evalRatLinear_snoc] using hx p hp
  let T : List (RatConstraint 1) := fmElimN n L'
  have hT_iff : ∀ z : ℝ,
      (∀ p ∈ T, (p.1 0 : ℝ) * z ≤ (p.2 : ℝ)) ↔
        ∃ x : Fin n → ℝ, z = evalRatLinear w x ∧ inRatPolyhedron L x := by
    intro z
    have h1 : inRatPolyhedron T (fun _ ↦ z) ↔ ∀ p ∈ T, (p.1 0 : ℝ) * z ≤ (p.2 : ℝ) := by
      simp [inRatPolyhedron, evalRatLinear]
    rw [← h1]
    exact (satisfies_fmElimN n L' z).trans (exists_congr fun x ↦ hL'_iff x z)
  have hM_T : ∀ p ∈ T, (p.1 0 : ℝ) * M ≤ (p.2 : ℝ) :=
    (hT_iff M).mpr ⟨a₀, rfl, ha₀_mem⟩
  let Tpos := T.filter fun p ↦ decide (0 < p.1 0)
  have hTpos_ne : Tpos ≠ [] := by
    intro hEmpty
    have hMp1_T : ∀ p ∈ T, (p.1 0 : ℝ) * (M + 1) ≤ (p.2 : ℝ) := by
      intro p hp
      have hnotpos : ¬ (0 < p.1 0) := fun hpos ↦ by
        have hmem : p ∈ Tpos := List.mem_filter.mpr ⟨hp, by simpa using hpos⟩
        rw [hEmpty] at hmem
        exact List.not_mem_nil hmem
      have hle0 : (p.1 0 : ℝ) ≤ 0 := Rat.cast_nonpos.mpr (not_lt.mp hnotpos)
      exact (mul_le_mul_of_nonpos_left (by linarith) hle0).trans (hM_T p hp)
    obtain ⟨x', hx'_eq, hx'_mem⟩ := (hT_iff (M + 1)).mp hMp1_T
    have hx'_le : evalRatLinear w x' ≤ M := ha₀_max hx'_mem
    linarith
  let U : List ℚ := Tpos.map fun p ↦ p.2 / p.1 0
  have hU_ne : U ≠ [] := fun hU ↦ hTpos_ne (List.map_eq_nil_iff.mp hU)
  obtain ⟨r, hr_mem, hr_min⟩ := list_exists_min hU_ne
  have hM_le_r : M ≤ (r : ℝ) := by
    rcases List.mem_map.mp hr_mem with ⟨p₀, hp₀_mem, rfl⟩
    have hp₀_T : p₀ ∈ T := (List.mem_filter.mp hp₀_mem).1
    have hp₀_pos : 0 < p₀.1 0 := by simpa [Tpos] using (List.mem_filter.mp hp₀_mem).2
    have hα : (0 : ℝ) < (p₀.1 0 : ℝ) := Rat.cast_pos.mpr hp₀_pos
    have hmul := mul_le_mul_of_nonneg_left (hM_T p₀ hp₀_T) (inv_nonneg.mpr hα.le)
    have hlhs : (p₀.1 0 : ℝ)⁻¹ * ((p₀.1 0 : ℝ) * M) = M := by field_simp [hα.ne']
    have hrhs : (p₀.1 0 : ℝ)⁻¹ * (p₀.2 : ℝ) = ((p₀.2 / p₀.1 0 : ℚ) : ℝ) := by
      push_cast; field_simp [hα.ne']
    rwa [hlhs, hrhs] at hmul
  have hr_T : ∀ p ∈ T, (p.1 0 : ℝ) * (r : ℝ) ≤ (p.2 : ℝ) := by
    intro p hp
    rcases lt_or_ge 0 (p.1 0) with hpos | hle0
    · have hp_pos : p ∈ Tpos := List.mem_filter.mpr ⟨hp, by simpa using hpos⟩
      have hr_le : r ≤ p.2 / p.1 0 := hr_min (p.2 / p.1 0) (List.mem_map.mpr ⟨p, hp_pos, rfl⟩)
      have hmul_q : p.1 0 * r ≤ p.2 := by
        have h := mul_le_mul_of_nonneg_left hr_le hpos.le
        rwa [mul_div_cancel₀ _ hpos.ne'] at h
      exact_mod_cast hmul_q
    · exact (mul_le_mul_of_nonpos_left hM_le_r (Rat.cast_nonpos.mpr hle0)).trans (hM_T p hp)
  obtain ⟨x', hx'_eq, hx'_mem⟩ := (hT_iff (r : ℝ)).mp hr_T
  exact ⟨r, a₀, ha₀_mem, ha₀_max, le_antisymm hM_le_r (hx'_eq ▸ ha₀_max hx'_mem)⟩

/-- On every nonempty intersection of `[0, 1]^n` with a rational polyhedral piece
`polyhedralPiece e' i j p`, the step-cover attains a rational maximum. -/
theorem exists_rat_max_on_polyhedralPiece {n : ℕ} (e' : Fin n → ℤˣ) (i j : Fin (n + 1))
    (p : (Fin n → ℤˣ) → Fin (n + 1) × Fin (n + 1))
    (hne : (unitCube n ∩ polyhedralPiece e' i j p).Nonempty) :
    ∃ (q : ℚ) (a : Fin n → ℝ),
      a ∈ unitCube n ∩ polyhedralPiece e' i j p ∧
        IsMaxOn stepCover (unitCube n ∩ polyhedralPiece e' i j p) a ∧
        stepCover a = (q : ℝ) := by
  let L := cubePieceConstraints e' i j p
  have hset : {x : Fin n → ℝ | inRatPolyhedron L x} = unitCube n ∩ polyhedralPiece e' i j p := by
    ext x
    exact (mem_unitCube_inter_polyhedralPiece_iff e' i j p x).symm
  have hcompact : IsCompact {x : Fin n → ℝ | inRatPolyhedron L x} := by
    have hsub : {x : Fin n → ℝ | inRatPolyhedron L x} ⊆ unitCube n := by
      rw [hset]
      exact Set.inter_subset_left
    exact (isCompact_unitCube n).of_isClosed_subset (isClosed_satisfiesList L) hsub
  have hne' : {x : Fin n → ℝ | inRatPolyhedron L x}.Nonempty := by rwa [hset]
  obtain ⟨q, a, ha_sat, ha_max, ha_eq⟩ :=
    exists_rat_max_of_compact_rat_poly L (stepLinearWeight e' i j) hcompact hne'
  have ha_mem : a ∈ unitCube n ∩ polyhedralPiece e' i j p :=
    (mem_unitCube_inter_polyhedralPiece_iff e' i j p a).mpr ha_sat
  rw [hset] at ha_max
  have heq_on : ∀ x ∈ unitCube n ∩ polyhedralPiece e' i j p,
      stepCover x = evalRatLinear (stepLinearWeight e' i j) x := by
    intro x hx
    rw [stepCover_eq_on_linearDomain (polyhedralPiece_subset_linearDomain e' i j p hx.2),
      partialSum_sub_eq_ratLinear]
    rfl
  refine ⟨q, a, ha_mem, fun x hx ↦ ?_, ?_⟩
  · change stepCover x ≤ stepCover a
    rw [heq_on x hx, heq_on a ha_mem]
    exact ha_max hx
  · rw [heq_on a ha_mem, ha_eq]

/-- The worst-case hinged-ruler fit `p_n` is a rational number for every `n : ℕ`. -/
theorem exists_rat_eq_fit (n : ℕ) : ∃ q : ℚ, (q : ℝ) = fit n := by
  obtain ⟨a₀, ha₀_cube, _, ha₀_fit⟩ := exists_fit_eq n
  obtain ⟨e', i, j, ha₀_lin⟩ := exists_mem_linearDomain a₀
  rw [linearDomain_eq_iUnion_polyhedralPiece] at ha₀_lin
  obtain ⟨p, ha₀_piece⟩ := Set.mem_iUnion.mp ha₀_lin
  have ha₀_mem : a₀ ∈ unitCube n ∩ polyhedralPiece e' i j p := ⟨ha₀_cube, ha₀_piece⟩
  obtain ⟨q, b, hb_mem, hb_max, hb_eq⟩ :=
    exists_rat_max_on_polyhedralPiece e' i j p ⟨a₀, ha₀_mem⟩
  refine ⟨q, le_antisymm ?_ ?_⟩
  · rw [← hb_eq]
    exact stepCover_le_fit hb_mem.1
  · rw [← ha₀_fit, ← hb_eq]
    exact hb_max ha₀_mem

/-! ### Non-convexity counterexample for an unrefined `linearDomain` (`n = 4`) -/

private lemma range_ge_pt1_of_pos (e : Fin 4 → ℤˣ) (he0 : e 0 = 1) :
    let a : Fin 4 → ℝ := ![4 / 5, 3 / 10, 19 / 20, 1 / 10]
    (11 / 10 : ℝ) ≤ hingeRange e a := by
  intro a
  rcases Int.units_eq_one_or (e 1) with h1 | h1 <;>
    rcases Int.units_eq_one_or (e 2) with h2 | h2
  · refine le_hingeRange_of_exists e a 3 0 ?_
    simp [partialSum_apply, Fin.sum_univ_succ, a, he0, h1, h2]; norm_num
  · refine le_hingeRange_of_exists e a 2 0 ?_
    simp [partialSum_apply, Fin.sum_univ_succ, a, he0, h1]; norm_num
  · refine le_hingeRange_of_exists e a 3 0 ?_
    simp [partialSum_apply, Fin.sum_univ_succ, a, he0, h1, h2]; norm_num
  · refine le_hingeRange_of_exists e a 1 3 ?_
    simp [partialSum_apply, Fin.sum_univ_succ, a, he0, h1, h2]; norm_num

private lemma range_ge_pt2_of_pos (e : Fin 4 → ℤˣ) (he0 : e 0 = 1) :
    let b : Fin 4 → ℝ := ![4 / 5, 3 / 10, 1 / 10, 19 / 20]
    (11 / 10 : ℝ) ≤ hingeRange e b := by
  intro b
  rcases Int.units_eq_one_or (e 1) with h1 | h1
  · refine le_hingeRange_of_exists e b 2 0 ?_
    simp [partialSum_apply, Fin.sum_univ_succ, b, he0, h1]; norm_num
  · rcases Int.units_eq_one_or (e 2) with h2 | h2 <;>
      rcases Int.units_eq_one_or (e 3) with h3 | h3
    · refine le_hingeRange_of_exists e b 4 0 ?_
      simp [partialSum_apply, Fin.sum_univ_succ, b, he0, h1, h2, h3]; norm_num
    · refine le_hingeRange_of_exists e b 1 4 ?_
      simp [partialSum_apply, Fin.sum_univ_succ, b, he0, h1, h2, h3]; norm_num
    · refine le_hingeRange_of_exists e b 4 0 ?_
      simp [partialSum_apply, Fin.sum_univ_succ, b, he0, h1, h2, h3]; norm_num
    · refine le_hingeRange_of_exists e b 1 4 ?_
      simp [partialSum_apply, Fin.sum_univ_succ, b, he0, h1, h2, h3]; norm_num

/-- For `n = 4`, `e' = (1, 1, -1, -1)`, `i = 2`, and `j = 0`, the interior points
`a = (4/5, 3/10, 19/20, 1/10)` and `b = (4/5, 3/10, 1/10, 19/20)` in `(0, 1)^4` both belong to
`unitCube 4 ∩ linearDomain e' 2 0`, whereas their midpoint `(a + b) / 2` does not belong to
`linearDomain e' 2 0`. -/
theorem exists_midpoint_not_mem_linearDomain_four :
    let e' : Fin 4 → ℤˣ := ![1, 1, -1, -1]
    let a : Fin 4 → ℝ := ![4 / 5, 3 / 10, 19 / 20, 1 / 10]
    let b : Fin 4 → ℝ := ![4 / 5, 3 / 10, 1 / 10, 19 / 20]
    (∀ k : Fin 4, 0 < a k ∧ a k < 1) ∧
      (∀ k : Fin 4, 0 < b k ∧ b k < 1) ∧
      a ∈ unitCube 4 ∩ linearDomain e' 2 0 ∧
      b ∈ unitCube 4 ∩ linearDomain e' 2 0 ∧
      (fun k ↦ (a k + b k) / 2) ∉ linearDomain e' 2 0 := by
  intro e' a b
  have ha_int : ∀ k : Fin 4, 0 < a k ∧ a k < 1 := fun k ↦ by fin_cases k <;> norm_num [a]
  have hb_int : ∀ k : Fin 4, 0 < b k ∧ b k < 1 := fun k ↦ by fin_cases k <;> norm_num [b]
  have ha_cube : a ∈ unitCube 4 :=
    mem_unitCube_iff.mpr fun k ↦ ⟨(ha_int k).1.le, (ha_int k).2.le⟩
  have hb_cube : b ∈ unitCube 4 :=
    mem_unitCube_iff.mpr fun k ↦ ⟨(hb_int k).1.le, (hb_int k).2.le⟩
  have ha_hi : ∀ k : Fin 5, partialSum e' a k ≤ partialSum e' a 2 := fun k ↦ by
    fin_cases k <;> simp [partialSum_apply, Fin.sum_univ_succ, e', a] <;> norm_num
  have ha_hj : ∀ k : Fin 5, partialSum e' a 0 ≤ partialSum e' a k := fun k ↦ by
    fin_cases k <;> simp [partialSum_apply, Fin.sum_univ_succ, e', a] <;> norm_num
  have ha_range : hingeRange e' a = 11 / 10 := by
    rw [hingeRange_eq_sub_of_bounds ha_hi ha_hj]
    simp [partialSum_apply, Fin.sum_univ_succ, e', a]; norm_num
  have ha_lin : a ∈ linearDomain e' 2 0 := by
    refine mem_linearDomain_iff.mpr ⟨fun e ↦ ?_, ha_hi, ha_hj⟩
    rw [ha_range]
    rcases Int.units_eq_one_or (e 0) with h0 | h0
    · exact range_ge_pt1_of_pos e h0
    · rw [← hingeRange_neg e a]
      exact range_ge_pt1_of_pos (-e) (by simp [h0])
  have hb_hi : ∀ k : Fin 5, partialSum e' b k ≤ partialSum e' b 2 := fun k ↦ by
    fin_cases k <;> simp [partialSum_apply, Fin.sum_univ_succ, e', b] <;> norm_num
  have hb_hj : ∀ k : Fin 5, partialSum e' b 0 ≤ partialSum e' b k := fun k ↦ by
    fin_cases k <;> simp [partialSum_apply, Fin.sum_univ_succ, e', b] <;> norm_num
  have hb_range : hingeRange e' b = 11 / 10 := by
    rw [hingeRange_eq_sub_of_bounds hb_hi hb_hj]
    simp [partialSum_apply, Fin.sum_univ_succ, e', b]; norm_num
  have hb_lin : b ∈ linearDomain e' 2 0 := by
    refine mem_linearDomain_iff.mpr ⟨fun e ↦ ?_, hb_hi, hb_hj⟩
    rw [hb_range]
    rcases Int.units_eq_one_or (e 0) with h0 | h0
    · exact range_ge_pt2_of_pos e h0
    · rw [← hingeRange_neg e b]
      exact range_ge_pt2_of_pos (-e) (by simp [h0])
  have hmid_not : (fun k ↦ (a k + b k) / 2) ∉ linearDomain e' 2 0 := by
    intro hmem
    let m : Fin 4 → ℝ := fun k ↦ (a k + b k) / 2
    let e'' : Fin 4 → ℤˣ := ![1, -1, 1, -1]
    have hmin := (mem_linearDomain_iff.mp hmem).1 e''
    have hm_ge : (11 / 10 : ℝ) ≤ hingeRange e' m := by
      refine le_hingeRange_of_exists e' m 2 0 ?_
      simp [partialSum_apply, Fin.sum_univ_succ, e', m, a, b]; norm_num
    have hm_le : hingeRange e'' m ≤ 41 / 40 := by
      have hbd := hingeRange_le_of_mem_Icc e'' m (l := 0) (u := 41 / 40) fun k ↦ by
        fin_cases k <;> simp [partialSum_apply, Fin.sum_univ_succ, e'', m, a, b] <;> norm_num
      linarith
    linarith
  exact ⟨ha_int, hb_int, ⟨ha_cube, ha_lin⟩, ⟨hb_cube, hb_lin⟩, hmid_not⟩

/-- Neither `linearDomain ![(1 : ℤˣ), 1, -1, -1] 2 0` nor its intersection with `[0, 1]^4` equals
an intersection of closed affine half-spaces `{x | ∑ k, c t k * x k ≤ d t}` in `ℝ^4`. -/
theorem ne_iInter_halfSpaces_linearDomain_four {ι : Type*} (c : ι → Fin 4 → ℝ) (d : ι → ℝ) :
    let e' : Fin 4 → ℤˣ := ![1, 1, -1, -1]
    linearDomain e' 2 0 ≠ (⋂ t : ι, {x : Fin 4 → ℝ | ∑ k : Fin 4, c t k * x k ≤ d t}) ∧
      unitCube 4 ∩ linearDomain e' 2 0 ≠
        ⋂ t : ι, {x : Fin 4 → ℝ | ∑ k : Fin 4, c t k * x k ≤ d t} := by
  intro e'
  obtain ⟨_, _, ha_mem, hb_mem, hmid_not⟩ := exists_midpoint_not_mem_linearDomain_four
  set S : Set (Fin 4 → ℝ) := ⋂ t : ι, {x : Fin 4 → ℝ | ∑ k : Fin 4, c t k * x k ≤ d t}
  have hmid_S : ∀ {x y : Fin 4 → ℝ}, x ∈ S → y ∈ S → (fun k ↦ (x k + y k) / 2) ∈ S := by
    intro x y hx hy
    refine Set.mem_iInter.mpr fun t ↦ ?_
    have hxt : ∑ k : Fin 4, c t k * x k ≤ d t := Set.mem_iInter.mp hx t
    have hyt : ∑ k : Fin 4, c t k * y k ≤ d t := Set.mem_iInter.mp hy t
    have havg : (∑ k : Fin 4, c t k * ((x k + y k) / 2)) =
        ((∑ k : Fin 4, c t k * x k) + ∑ k : Fin 4, c t k * y k) / 2 := by
      simp only [Fin.sum_univ_four]
      ring
    change ∑ k : Fin 4, c t k * ((x k + y k) / 2) ≤ d t
    rw [havg]
    linarith
  refine ⟨fun hEq ↦ hmid_not ?_, fun hEq ↦ hmid_not ?_⟩
  · have hmem := hmid_S (hEq ▸ ha_mem.2) (hEq ▸ hb_mem.2)
    rwa [← hEq] at hmem
  · have hmem := hmid_S (hEq ▸ ha_mem) (hEq ▸ hb_mem)
    rw [← hEq] at hmem
    exact hmem.2

end Papers.arxiv_2301_08465
