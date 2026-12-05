module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Linero Bas, Víctor Mañosa, Daniel
   Nieves Roldán, "On the accumulation points of non-periodic orbits of a difference equation of
   fourth order", arXiv:2306.12061, https://arxiv.org/abs/2306.12061v1, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127895. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12061.Basic

/-!
# Five-Case Decomposition and Block Transitions for Fourth-Order Max-Type Orbits

This module formalizes the five canonical non-negative configurations `IsCaseC1`–`IsCaseC5`,
their `10`- and `11`-step block evolutions and intermediate orbit values, the directed transition
graph and finite loop exits from `IsCaseC1` and `IsCaseC3`, the concrete `(3, 1, √2, 2)`
trajectory benchmark, and the finite-time arrival and infinite recurrence to `IsCaseC4` for
non-periodic orbits of $x_{n+4} = \max\{x_{n+3}, x_{n+2}, x_{n+1}, 0\} - x_n$ from
Antonio Linero Bas, Víctor Mañosa, and Daniel Nieves Roldán, *On the accumulation points of
non-periodic orbits of a difference equation of fourth order*
(`LinManNiev-2023.tex`, Sections 1–4).

## Main declarations

- **Canonical case predicates and exhaustiveness**: `IsCaseC1`, `IsCaseC2`, `IsCaseC3`, `IsCaseC4`,
  `IsCaseC5`, `coords_bounds_of_cases`, `maxDiff4V1_eq_of_cases`,
  `isGreatest_range_maxDiff4Orbit_of_cases`, `IsCaseC1.maxDiff4V1_eq`–`IsCaseC5.maxDiff4V1_eq`,
  `IsCaseC4.isGreatest_range_maxDiff4Orbit`, `cases_exhaust_of_nonneg_le_first`,
  `cases_exhaust_of_first_eq_V1`, `cases_exhaust_of_isGreatest_first`.
- **Exact block evolutions and intermediate orbit formulas**: `IsCaseC1.iterate_eleven`,
  `IsCaseC1.orbit_four_to_ten`, `IsCaseC1.orbit_signs_lt_eleven`,
  `IsCaseC1.orbit_lt_eleven_nonneg_or_eq`, `IsCaseC2.iterate_eight`, `IsCaseC2.iterate_ten`,
  `IsCaseC2.orbit_four_to_nine`, `IsCaseC2.orbit_signs_lt_ten`,
  `IsCaseC2.orbit_lt_ten_nonneg_or_eq`, `IsCaseC3.iterate_two`, `IsCaseC3.iterate_eleven`,
  `IsCaseC3.orbit_four_to_ten`, `IsCaseC3.orbit_signs_lt_eleven`,
  `IsCaseC3.orbit_lt_eleven_nonneg_or_eq`, `IsCaseC4.iterate_eleven`, `IsCaseC4.orbit_four_to_ten`,
  `IsCaseC4.orbit_signs_lt_eleven`, `IsCaseC4.orbit_lt_eleven_nonneg_or_eq`,
  `IsCaseC5.iterate_eleven`, `IsCaseC5.orbit_four_to_ten`, `IsCaseC5.orbit_signs_lt_eleven`,
  `IsCaseC5.orbit_lt_eleven_nonneg_or_eq`.
- **Directed transition graph and loop termination**: `IsCaseC4.isCaseC5_iterate_eleven`,
  `IsCaseC5.isCaseC2_iterate_eleven`, `IsCaseC5.isCaseC3_iterate_eleven`,
  `IsCaseC5.isCaseC2_or_isCaseC3_iterate_eleven`, `IsCaseC3.isCaseC3_iterate_eleven`,
  `IsCaseC3.isCaseC2_iterate_eleven`, `IsCaseC3.isCaseC3_or_isCaseC2_iterate_eleven`,
  `IsCaseC3.isMonotonicMaxDiff4_of_eq`, `IsCaseC3.iterate_eleven_mul`,
  `IsCaseC3.isCaseC3_iterate_eleven_mul`, `IsCaseC3.exists_iterate_eleven_mul_isCaseC2`,
  `IsCaseC2.isCaseC1_iterate_ten`, `IsCaseC2.isCaseC4_iterate_ten`,
  `IsCaseC2.isCaseC1_or_isCaseC4_iterate_ten`, `IsCaseC1.isCaseC1_iterate_eleven`,
  `IsCaseC1.isCaseC4_iterate_eleven`, `IsCaseC1.isCaseC1_or_isCaseC4_iterate_eleven`,
  `IsCaseC1.isMonotonicMaxDiff4_of_eq`, `IsCaseC1.iterate_eleven_mul`,
  `IsCaseC1.isCaseC1_iterate_eleven_mul`, `IsCaseC1.exists_iterate_eleven_mul_isCaseC4`,
  `IsCaseC4.isMonotonicMaxDiff4_of_eq`.
- **Concrete benchmark and non-periodic recurrence**: `isCaseC5_benchmark_sqrt_two`,
  `maxDiff4Homeomorph_iterate_eleven_benchmark_sqrt_two`,
  `isCaseC3_iterate_eleven_benchmark_sqrt_two`, `IsNonPeriodicMaxDiff4.not_isMonotonicMaxDiff4`,
  `IsCaseC1.lt_of_isNonPeriodicMaxDiff4`, `IsCaseC3.lt_of_isNonPeriodicMaxDiff4`,
  `IsCaseC4.lt_of_isNonPeriodicMaxDiff4`, `IsCaseC4.first_pos_of_isNonPeriodicMaxDiff4`,
  `IsNonPeriodicMaxDiff4.exists_iterate_isCaseC4_ge`,
  `IsNonPeriodicMaxDiff4.frequently_isCaseC4`, `IsNonPeriodicMaxDiff4.exists_equiv_isCaseC4`.

## Source correspondence

Corresponds to `LinManNiev-2023.tex`:
- Section 1, `\label{Diagrama}` and `\label{Table_cases}` (`lines 110–132`, cases `C_1`–`C_5`,
  transition arrows, and `10`- and `11`-step block evolutions): `IsCaseC1`–`IsCaseC5`,
  `IsCaseC1.iterate_eleven`, `IsCaseC2.iterate_ten`, `IsCaseC3.iterate_eleven`,
  `IsCaseC4.iterate_eleven`, `IsCaseC5.iterate_eleven`, `IsCaseC4.isCaseC5_iterate_eleven`,
  `IsCaseC5.isCaseC2_iterate_eleven`, `IsCaseC5.isCaseC3_iterate_eleven`,
  `IsCaseC3.isCaseC3_iterate_eleven`, `IsCaseC3.isCaseC2_iterate_eleven`,
  `IsCaseC2.isCaseC1_iterate_ten`, `IsCaseC2.isCaseC4_iterate_ten`,
  `IsCaseC1.isCaseC1_iterate_eleven`, `IsCaseC1.isCaseC4_iterate_eleven`.
- Section 1 benchmark (`line 134`, `(3, 1, √2, 2)` from `C_5` to `C_3`):
  `isCaseC5_benchmark_sqrt_two`, `maxDiff4Homeomorph_iterate_eleven_benchmark_sqrt_two`,
  `isCaseC3_iterate_eleven_benchmark_sqrt_two`.
- Section 2, `\label{Claim0}` (`lines 178, 193–200`, case exhaustiveness, finite loop exit from
  `C_1` and `C_3`, and infinite recurrence to `C_4`): `cases_exhaust_of_nonneg_le_first`,
  `cases_exhaust_of_first_eq_V1`, `IsCaseC3.exists_iterate_eleven_mul_isCaseC2`,
  `IsCaseC1.exists_iterate_eleven_mul_isCaseC4`, `IsCaseC4.lt_of_isNonPeriodicMaxDiff4`,
  `IsNonPeriodicMaxDiff4.exists_iterate_isCaseC4_ge`,
  `IsNonPeriodicMaxDiff4.frequently_isCaseC4`, `IsNonPeriodicMaxDiff4.exists_equiv_isCaseC4`.
- Section 3, `\label{Sec_condU}` and `\label{Sec_first}` (`lines 230–266`, intermediate orbit
  formulas and signs along `C_1`–`C_5` blocks): `IsCaseC1.orbit_four_to_ten`,
  `IsCaseC1.orbit_signs_lt_eleven`, `IsCaseC2.iterate_eight`, `IsCaseC2.orbit_four_to_nine`,
  `IsCaseC2.orbit_signs_lt_ten`, `IsCaseC3.iterate_two`, `IsCaseC3.orbit_four_to_ten`,
  `IsCaseC3.orbit_signs_lt_eleven`, `IsCaseC4.orbit_four_to_ten`, `IsCaseC4.orbit_signs_lt_eleven`,
  `IsCaseC5.orbit_four_to_ten`, `IsCaseC5.orbit_signs_lt_eleven`.
- Section 4 (`lines 390, 544`, coordinate bounds and shift-equivalence to `C_4`):
  `coords_bounds_of_cases`, `IsCaseC4.first_pos_of_isNonPeriodicMaxDiff4`,
  `IsNonPeriodicMaxDiff4.exists_equiv_isCaseC4`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_12061

/-! ### Canonical case predicates, coordinate bounds, and exhaustiveness -/
section CasePredicates
/-- Canonical configuration `C_1`: non-negative tuples satisfying `p 0 ≥ p 1 ≥ p 3 ≥ p 2 ≥ 0`. -/
def IsCaseC1 (p : EuclideanSpace ℝ (Fin 4)) : Prop :=
  p 0 ≥ p 1 ∧ p 1 ≥ p 3 ∧ p 3 ≥ p 2 ∧ p 2 ≥ 0
lemma isCaseC1_def (p : EuclideanSpace ℝ (Fin 4)) :
    IsCaseC1 p = (p 0 ≥ p 1 ∧ p 1 ≥ p 3 ∧ p 3 ≥ p 2 ∧ p 2 ≥ 0) := rfl
@[simp, grind =] lemma isCaseC1_iff {p : EuclideanSpace ℝ (Fin 4)} :
    IsCaseC1 p ↔ p 0 ≥ p 1 ∧ p 1 ≥ p 3 ∧ p 3 ≥ p 2 ∧ p 2 ≥ 0 := Iff.rfl
lemma isCaseC1_vec (x y z w : ℝ) :
    IsCaseC1 !₂[x, y, z, w] ↔ x ≥ y ∧ y ≥ w ∧ w ≥ z ∧ z ≥ 0 := Iff.rfl
/-- Canonical configuration `C_2`: non-negative tuples satisfying `p 0 ≥ p 2 ≥ max (p 1) (p 3)`
and `p 2 ≥ p 1 + p 3`. -/
def IsCaseC2 (p : EuclideanSpace ℝ (Fin 4)) : Prop :=
  p 0 ≥ p 2 ∧ p 2 ≥ max (p 1) (p 3) ∧ p 1 ≥ 0 ∧ p 3 ≥ 0 ∧ p 2 ≥ p 1 + p 3
lemma isCaseC2_def (p : EuclideanSpace ℝ (Fin 4)) :
    IsCaseC2 p = (p 0 ≥ p 2 ∧ p 2 ≥ max (p 1) (p 3) ∧ p 1 ≥ 0 ∧ p 3 ≥ 0 ∧ p 2 ≥ p 1 + p 3) := rfl
@[simp, grind =] lemma isCaseC2_iff {p : EuclideanSpace ℝ (Fin 4)} :
    IsCaseC2 p ↔ p 0 ≥ p 2 ∧ p 2 ≥ max (p 1) (p 3) ∧ p 1 ≥ 0 ∧ p 3 ≥ 0 ∧ p 2 ≥ p 1 + p 3 :=
  Iff.rfl
lemma isCaseC2_vec (x y z w : ℝ) :
    IsCaseC2 !₂[x, y, z, w] ↔ x ≥ z ∧ z ≥ max y w ∧ y ≥ 0 ∧ w ≥ 0 ∧ z ≥ y + w := Iff.rfl
/-- Canonical configuration `C_3`: non-negative tuples satisfying `p 0 ≥ p 2 ≥ max (p 1) (p 3)`
and `p 2 ≤ p 1 + p 3`. -/
def IsCaseC3 (p : EuclideanSpace ℝ (Fin 4)) : Prop :=
  p 0 ≥ p 2 ∧ p 2 ≥ max (p 1) (p 3) ∧ p 1 ≥ 0 ∧ p 3 ≥ 0 ∧ p 2 ≤ p 1 + p 3
lemma isCaseC3_def (p : EuclideanSpace ℝ (Fin 4)) :
    IsCaseC3 p = (p 0 ≥ p 2 ∧ p 2 ≥ max (p 1) (p 3) ∧ p 1 ≥ 0 ∧ p 3 ≥ 0 ∧ p 2 ≤ p 1 + p 3) := rfl
@[simp, grind =] lemma isCaseC3_iff {p : EuclideanSpace ℝ (Fin 4)} :
    IsCaseC3 p ↔ p 0 ≥ p 2 ∧ p 2 ≥ max (p 1) (p 3) ∧ p 1 ≥ 0 ∧ p 3 ≥ 0 ∧ p 2 ≤ p 1 + p 3 :=
  Iff.rfl
lemma isCaseC3_vec (x y z w : ℝ) :
    IsCaseC3 !₂[x, y, z, w] ↔ x ≥ z ∧ z ≥ max y w ∧ y ≥ 0 ∧ w ≥ 0 ∧ z ≤ y + w := Iff.rfl
/-- Canonical configuration `C_4`: non-negative tuples satisfying `p 0 ≥ p 3 ≥ p 1 ≥ p 2 ≥ 0`. -/
def IsCaseC4 (p : EuclideanSpace ℝ (Fin 4)) : Prop :=
  p 0 ≥ p 3 ∧ p 3 ≥ p 1 ∧ p 1 ≥ p 2 ∧ p 2 ≥ 0
lemma isCaseC4_def (p : EuclideanSpace ℝ (Fin 4)) :
    IsCaseC4 p = (p 0 ≥ p 3 ∧ p 3 ≥ p 1 ∧ p 1 ≥ p 2 ∧ p 2 ≥ 0) := rfl
@[simp, grind =] lemma isCaseC4_iff {p : EuclideanSpace ℝ (Fin 4)} :
    IsCaseC4 p ↔ p 0 ≥ p 3 ∧ p 3 ≥ p 1 ∧ p 1 ≥ p 2 ∧ p 2 ≥ 0 := Iff.rfl
lemma isCaseC4_vec (x y z w : ℝ) :
    IsCaseC4 !₂[x, y, z, w] ↔ x ≥ w ∧ w ≥ y ∧ y ≥ z ∧ z ≥ 0 := Iff.rfl
/-- Canonical configuration `C_5`: non-negative tuples satisfying `p 0 ≥ p 3 ≥ p 2 ≥ p 1 ≥ 0`. -/
def IsCaseC5 (p : EuclideanSpace ℝ (Fin 4)) : Prop :=
  p 0 ≥ p 3 ∧ p 3 ≥ p 2 ∧ p 2 ≥ p 1 ∧ p 1 ≥ 0
lemma isCaseC5_def (p : EuclideanSpace ℝ (Fin 4)) :
    IsCaseC5 p = (p 0 ≥ p 3 ∧ p 3 ≥ p 2 ∧ p 2 ≥ p 1 ∧ p 1 ≥ 0) := rfl
@[simp, grind =] lemma isCaseC5_iff {p : EuclideanSpace ℝ (Fin 4)} :
    IsCaseC5 p ↔ p 0 ≥ p 3 ∧ p 3 ≥ p 2 ∧ p 2 ≥ p 1 ∧ p 1 ≥ 0 := Iff.rfl
lemma isCaseC5_vec (x y z w : ℝ) :
    IsCaseC5 !₂[x, y, z, w] ↔ x ≥ w ∧ w ≥ z ∧ z ≥ y ∧ y ≥ 0 := Iff.rfl
/-- Any tuple satisfying one of `IsCaseC1`–`IsCaseC5` has non-negative coordinates `≤ p 0`. -/
theorem coords_bounds_of_cases {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC1 p ∨ IsCaseC2 p ∨ IsCaseC3 p ∨ IsCaseC4 p ∨ IsCaseC5 p) :
    0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ 0 ≤ p 3 ∧ p 1 ≤ p 0 ∧ p 2 ≤ p 0 ∧ p 3 ≤ p 0 := by
  rcases hp with ⟨h01, h13, h32, h2⟩ | ⟨h02, h2m, h1, h3, _⟩ | ⟨h02, h2m, h1, h3, _⟩ |
    ⟨h03, h31, h12, h2⟩ | ⟨h03, h32, h21, h1⟩
  · exact ⟨by linarith, by linarith, h2, by linarith, h01, by linarith, by linarith⟩
  · have h12 := (le_max_left (p 1) (p 3)).trans h2m
    have h32 := (le_max_right (p 1) (p 3)).trans h2m
    exact ⟨by linarith, h1, by linarith, h3, by linarith, h02, by linarith⟩
  · have h12 := (le_max_left (p 1) (p 3)).trans h2m
    have h32 := (le_max_right (p 1) (p 3)).trans h2m
    exact ⟨by linarith, h1, by linarith, h3, by linarith, h02, by linarith⟩
  · exact ⟨by linarith, by linarith, h2, by linarith, by linarith, by linarith, h03⟩
  · exact ⟨by linarith, h1, by linarith, by linarith, by linarith, by linarith, h03⟩
/-- On any tuple satisfying one of `IsCaseC1`–`IsCaseC5`, `maxDiff4V1 p = p 0`. -/
theorem maxDiff4V1_eq_of_cases {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC1 p ∨ IsCaseC2 p ∨ IsCaseC3 p ∨ IsCaseC4 p ∨ IsCaseC5 p) :
    maxDiff4V1 p = p 0 := by
  rcases coords_bounds_of_cases hp with ⟨_, h1, h2, h3, h10, h20, h30⟩
  exact maxDiff4V1_eq_first_of_nonneg h10 h20 h30 h1 h2 h3
/-- On any tuple satisfying one of `IsCaseC1`–`IsCaseC5`, `p 0` is greatest in the orbit range. -/
theorem isGreatest_range_maxDiff4Orbit_of_cases {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC1 p ∨ IsCaseC2 p ∨ IsCaseC3 p ∨ IsCaseC4 p ∨ IsCaseC5 p) :
    IsGreatest (Set.range (maxDiff4Orbit p)) (p 0) :=
  maxDiff4V1_eq_of_cases hp ▸ isGreatest_range_maxDiff4Orbit_V1 p
/-- For `p` in `IsCaseC1`, the Barbeau–Tanny invariant `maxDiff4V1 p` equals `p 0`. -/
theorem IsCaseC1.maxDiff4V1_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC1 p) :
    maxDiff4V1 p = p 0 := maxDiff4V1_eq_of_cases (Or.inl hp)
/-- For `p` in `IsCaseC2`, the Barbeau–Tanny invariant `maxDiff4V1 p` equals `p 0`. -/
theorem IsCaseC2.maxDiff4V1_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC2 p) :
    maxDiff4V1 p = p 0 := maxDiff4V1_eq_of_cases (Or.inr (Or.inl hp))
/-- For `p` in `IsCaseC3`, the Barbeau–Tanny invariant `maxDiff4V1 p` equals `p 0`. -/
theorem IsCaseC3.maxDiff4V1_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC3 p) :
    maxDiff4V1 p = p 0 := maxDiff4V1_eq_of_cases (Or.inr (Or.inr (Or.inl hp)))
/-- For `p` in `IsCaseC4`, the Barbeau–Tanny invariant `maxDiff4V1 p` equals `p 0`. -/
theorem IsCaseC4.maxDiff4V1_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p) :
    maxDiff4V1 p = p 0 := maxDiff4V1_eq_of_cases (Or.inr (Or.inr (Or.inr (Or.inl hp))))
/-- For `p` in `IsCaseC5`, the Barbeau–Tanny invariant `maxDiff4V1 p` equals `p 0`. -/
theorem IsCaseC5.maxDiff4V1_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC5 p) :
    maxDiff4V1 p = p 0 := maxDiff4V1_eq_of_cases (Or.inr (Or.inr (Or.inr (Or.inr hp))))
/-- For `p` in `IsCaseC4`, `p 0` is the greatest element of `Set.range (maxDiff4Orbit p)`. -/
theorem IsCaseC4.isGreatest_range_maxDiff4Orbit {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p) :
    IsGreatest (Set.range (maxDiff4Orbit p)) (p 0) :=
  isGreatest_range_maxDiff4Orbit_of_cases (Or.inr (Or.inr (Or.inr (Or.inl hp))))
/-- Every non-negative tuple dominated by `p 0` is either monotonic (`IsMonotonicMaxDiff4`) or
belongs to one of the five configurations `IsCaseC1`–`IsCaseC5`. -/
theorem cases_exhaust_of_nonneg_le_first {p : EuclideanSpace ℝ (Fin 4)}
    (h1 : 0 ≤ p 1) (h2 : 0 ≤ p 2) (h3 : 0 ≤ p 3)
    (h10 : p 1 ≤ p 0) (h20 : p 2 ≤ p 0) (h30 : p 3 ≤ p 0) :
    IsMonotonicMaxDiff4 p ∨ IsCaseC1 p ∨ IsCaseC2 p ∨ IsCaseC3 p ∨ IsCaseC4 p ∨ IsCaseC5 p := by
  rcases le_total (p 2) (p 1) with h21 | h12
  · rcases le_total (p 3) (p 1) with h31 | h13
    · rcases le_total (p 3) (p 2) with h32 | h23
      · exact Or.inl (isMonotonicMaxDiff4_iff.mpr ⟨h10, h21, h32, h3⟩)
      · exact Or.inr (Or.inl ⟨h10, h31, h23, h2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h30, h13, h21, h2⟩))))
  · rcases le_total (p 3) (p 2) with h32 | h23
    · rcases le_total (p 1 + p 3) (p 2) with hsum | hsum
      · exact Or.inr (Or.inr (Or.inl ⟨h20, max_le h12 h32, h1, h3, hsum⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h20, max_le h12 h32, h1, h3, hsum⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h30, h23, h12, h1⟩))))
/-- Any tuple satisfying `p 0 = maxDiff4V1 p` is either monotonic (`IsMonotonicMaxDiff4`) or
belongs to one of `IsCaseC1`–`IsCaseC5`. -/
theorem cases_exhaust_of_first_eq_V1 {p : EuclideanSpace ℝ (Fin 4)} (hp : p 0 = maxDiff4V1 p) :
    IsMonotonicMaxDiff4 p ∨ IsCaseC1 p ∨ IsCaseC2 p ∨ IsCaseC3 p ∨ IsCaseC4 p ∨ IsCaseC5 p := by
  rcases nonneg_coords_of_first_eq_V1 hp with ⟨_, h1, h2, h3, h10, h20, h30⟩
  exact cases_exhaust_of_nonneg_le_first h1 h2 h3 h10 h20 h30
/-- Any tuple whose first coordinate is greatest in `Set.range (maxDiff4Orbit p)` is either
monotonic (`IsMonotonicMaxDiff4`) or belongs to one of `IsCaseC1`–`IsCaseC5`. -/
theorem cases_exhaust_of_isGreatest_first {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsGreatest (Set.range (maxDiff4Orbit p)) (p 0)) :
    IsMonotonicMaxDiff4 p ∨ IsCaseC1 p ∨ IsCaseC2 p ∨ IsCaseC3 p ∨ IsCaseC4 p ∨ IsCaseC5 p := by
  rcases nonneg_coords_of_isGreatest_first hp with ⟨_, h1, h2, h3, h10, h20, h30⟩
  exact cases_exhaust_of_nonneg_le_first h1 h2 h3 h10 h20 h30
end CasePredicates

/-! ### Exact block evolutions and intermediate orbit formulas -/
section BlockEvolutions
private lemma max4_eq_first {a b c : ℝ} (hc : 0 ≤ c := by linarith) (hbc : b ≤ c := by linarith)
    (hac : a ≤ c := by linarith) : max (max (max c b) a) 0 = c := by
  rw [max_eq_left hbc, max_eq_left hac, max_eq_left hc]
private lemma max4_eq_second {a b c : ℝ} (hb : 0 ≤ b := by linarith) (hcb : c ≤ b := by linarith)
    (hab : a ≤ b := by linarith) : max (max (max c b) a) 0 = b := by
  rw [max_eq_right hcb, max_eq_left hab, max_eq_left hb]
private lemma max4_eq_third {a b c : ℝ} (ha : 0 ≤ a := by linarith) (hba : b ≤ a := by linarith)
    (hca : c ≤ a := by linarith) : max (max (max c b) a) 0 = a := by
  rw [max_eq_right (max_le hca hba), max_eq_left ha]
private lemma step_iter {p : EuclideanSpace ℝ (Fin 4)} {n : ℕ} {x y z w u : ℝ}
    (hn : maxDiff4Homeomorph^[n] p = !₂[x, y, z, w]) (hu : max (max (max w z) y) 0 - x = u) :
    maxDiff4Homeomorph^[n + 1] p = !₂[y, z, w, u] := by
  rw [Function.iterate_succ_apply', hn, maxDiff4Homeomorph_vec, hu]
private lemma orbit_of_iter {p : EuclideanSpace ℝ (Fin 4)} {n : ℕ} {x y z w : ℝ}
    (hn : maxDiff4Homeomorph^[n] p = !₂[x, y, z, w]) : maxDiff4Orbit p n = x := by
  rw [maxDiff4Orbit_def, hn, euclidean_fin4_vec_zero]
private lemma orbit_init_eqs (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4Orbit p 0 = p 0 ∧ maxDiff4Orbit p 1 = p 1 ∧
      maxDiff4Orbit p 2 = p 2 ∧ maxDiff4Orbit p 3 = p 3 :=
  ⟨maxDiff4Orbit_zero p, maxDiff4Orbit_one p, maxDiff4Orbit_two p, maxDiff4Orbit_three p⟩

private lemma steps10_spec (p : EuclideanSpace ℝ (Fin 4))
    (u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁ u₁₂ u₁₃ : ℝ)
    (s4 : max (max (max (p 3) (p 2)) (p 1)) 0 - p 0 = u₄)
    (s5 : max (max (max u₄ (p 3)) (p 2)) 0 - p 1 = u₅)
    (s6 : max (max (max u₅ u₄) (p 3)) 0 - p 2 = u₆)
    (s7 : max (max (max u₆ u₅) u₄) 0 - p 3 = u₇)
    (s8 : max (max (max u₇ u₆) u₅) 0 - u₄ = u₈) (s9 : max (max (max u₈ u₇) u₆) 0 - u₅ = u₉)
    (s10 : max (max (max u₉ u₈) u₇) 0 - u₆ = u₁₀) (s11 : max (max (max u₁₀ u₉) u₈) 0 - u₇ = u₁₁)
    (s12 : max (max (max u₁₁ u₁₀) u₉) 0 - u₈ = u₁₂)
    (s13 : max (max (max u₁₂ u₁₁) u₁₀) 0 - u₉ = u₁₃) :
    maxDiff4Homeomorph^[2] p = !₂[p 2, p 3, u₄, u₅] ∧
      maxDiff4Homeomorph^[8] p = !₂[u₈, u₉, u₁₀, u₁₁] ∧
      maxDiff4Homeomorph^[10] p = !₂[u₁₀, u₁₁, u₁₂, u₁₃] ∧
      maxDiff4Orbit p 4 = u₄ ∧ maxDiff4Orbit p 5 = u₅ ∧ maxDiff4Orbit p 6 = u₆ ∧
      maxDiff4Orbit p 7 = u₇ ∧ maxDiff4Orbit p 8 = u₈ ∧ maxDiff4Orbit p 9 = u₉ ∧
      maxDiff4Orbit p 10 = u₁₀ := by
  have i0 : maxDiff4Homeomorph^[0] p = !₂[p 0, p 1, p 2, p 3] :=
    euclidean_fin4_ext rfl rfl rfl rfl
  have i1 := step_iter i0 s4; have i2 := step_iter i1 s5; have i3 := step_iter i2 s6
  have i4 := step_iter i3 s7; have i5 := step_iter i4 s8; have i6 := step_iter i5 s9
  have i7 := step_iter i6 s10; have i8 := step_iter i7 s11; have i9 := step_iter i8 s12
  have i10 := step_iter i9 s13
  exact ⟨i2, i8, i10, orbit_of_iter i4, orbit_of_iter i5, orbit_of_iter i6, orbit_of_iter i7,
    orbit_of_iter i8, orbit_of_iter i9, orbit_of_iter i10⟩

private lemma steps11_spec (p : EuclideanSpace ℝ (Fin 4))
    (u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁ u₁₂ u₁₃ u₁₄ : ℝ)
    (s4 : max (max (max (p 3) (p 2)) (p 1)) 0 - p 0 = u₄)
    (s5 : max (max (max u₄ (p 3)) (p 2)) 0 - p 1 = u₅)
    (s6 : max (max (max u₅ u₄) (p 3)) 0 - p 2 = u₆)
    (s7 : max (max (max u₆ u₅) u₄) 0 - p 3 = u₇)
    (s8 : max (max (max u₇ u₆) u₅) 0 - u₄ = u₈) (s9 : max (max (max u₈ u₇) u₆) 0 - u₅ = u₉)
    (s10 : max (max (max u₉ u₈) u₇) 0 - u₆ = u₁₀) (s11 : max (max (max u₁₀ u₉) u₈) 0 - u₇ = u₁₁)
    (s12 : max (max (max u₁₁ u₁₀) u₉) 0 - u₈ = u₁₂)
    (s13 : max (max (max u₁₂ u₁₁) u₁₀) 0 - u₉ = u₁₃)
    (s14 : max (max (max u₁₃ u₁₂) u₁₁) 0 - u₁₀ = u₁₄) :
    maxDiff4Homeomorph^[2] p = !₂[p 2, p 3, u₄, u₅] ∧
      maxDiff4Homeomorph^[11] p = !₂[u₁₁, u₁₂, u₁₃, u₁₄] ∧
      (maxDiff4Orbit p 4 = u₄ ∧ maxDiff4Orbit p 5 = u₅ ∧ maxDiff4Orbit p 6 = u₆ ∧
        maxDiff4Orbit p 7 = u₇ ∧ maxDiff4Orbit p 8 = u₈ ∧ maxDiff4Orbit p 9 = u₉ ∧
        maxDiff4Orbit p 10 = u₁₀) := by
  rcases steps10_spec p u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁ u₁₂ u₁₃ s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 with
    ⟨i2, _, i10, o4, o5, o6, o7, o8, o9, o10⟩
  exact ⟨i2, step_iter i10 s14, ⟨o4, o5, o6, o7, o8, o9, o10⟩⟩

private lemma c1_block_data {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC1 p) :
    maxDiff4Homeomorph^[11] p = !₂[p 0, p 1 + p 2 - p 3, p 2, p 3] ∧
      (maxDiff4Orbit p 4 = p 1 - p 0 ∧ maxDiff4Orbit p 5 = p 3 - p 1 ∧
        maxDiff4Orbit p 6 = p 3 - p 2 ∧ maxDiff4Orbit p 7 = -p 2 ∧
        maxDiff4Orbit p 8 = p 0 - p 1 + p 3 - p 2 ∧ maxDiff4Orbit p 9 = p 0 - p 2 ∧
        maxDiff4Orbit p 10 = p 0 - p 3) := by
  rcases hp with ⟨h01, h13, h32, h2⟩
  exact (steps11_spec p (p 1 - p 0) (p 3 - p 1) (p 3 - p 2) (-p 2) (p 0 - p 1 + p 3 - p 2)
    (p 0 - p 2) (p 0 - p 3) (p 0) (p 1 + p 2 - p 3) (p 2) (p 3)
    (by rw [max4_eq_third]) (by rw [max4_eq_second]) (by rw [max4_eq_third])
    (by rw [max4_eq_first]; ring) (by rw [max4_eq_second]; ring) (by rw [max4_eq_first]; ring)
    (by rw [max4_eq_first]; ring) (by rw [max4_eq_second]; ring) (by rw [max4_eq_first]; ring)
    (by rw [max4_eq_second]; ring) (by rw [max4_eq_third]; ring)).2
/-- `11`-step block evolution for a tuple `p` in `IsCaseC1`. -/
theorem IsCaseC1.iterate_eleven {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC1 p) :
    maxDiff4Homeomorph^[11] p = !₂[p 0, p 1 + p 2 - p 3, p 2, p 3] := (c1_block_data hp).1
/-- Intermediate scalar orbit terms `maxDiff4Orbit p k` (`4 ≤ k ≤ 10`) for `p` in `IsCaseC1`. -/
theorem IsCaseC1.orbit_four_to_ten {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC1 p) :
    maxDiff4Orbit p 4 = p 1 - p 0 ∧ maxDiff4Orbit p 5 = p 3 - p 1 ∧
      maxDiff4Orbit p 6 = p 3 - p 2 ∧ maxDiff4Orbit p 7 = -p 2 ∧
      maxDiff4Orbit p 8 = p 0 - p 1 + p 3 - p 2 ∧ maxDiff4Orbit p 9 = p 0 - p 2 ∧
      maxDiff4Orbit p 10 = p 0 - p 3 := (c1_block_data hp).2
/-- Sign pattern across `k < 11` for `p` in `IsCaseC1`: indices `4, 5, 7` are `≤ 0` and all other
indices `k < 11` are `≥ 0`. -/
theorem IsCaseC1.orbit_signs_lt_eleven {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC1 p) :
    (∀ k < 11, k ≠ 4 → k ≠ 5 → k ≠ 7 → 0 ≤ maxDiff4Orbit p k) ∧
      maxDiff4Orbit p 4 ≤ 0 ∧ maxDiff4Orbit p 5 ≤ 0 ∧ maxDiff4Orbit p 7 ≤ 0 := by
  rcases orbit_init_eqs p with ⟨o0, o1, o2, o3⟩
  rcases hp.orbit_four_to_ten with ⟨o4, o5, o6, o7, o8, o9, o10⟩
  rcases hp with ⟨h01, h13, h32, h2⟩
  refine ⟨fun k hk h4 h5 h7 ↦ ?_, by linarith, by linarith, by linarith⟩
  interval_cases k <;> first | contradiction | linarith
/-- Every orbit term `maxDiff4Orbit p k` (`k < 11`) in `IsCaseC1` is either non-negative or equal
to one of the non-positive expressions `p 1 - p 0`, `p 3 - p 1`, or `-p 2`. -/
theorem IsCaseC1.orbit_lt_eleven_nonneg_or_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC1 p)
    {k : ℕ} (hk : k < 11) :
    0 ≤ maxDiff4Orbit p k ∨ maxDiff4Orbit p k = p 1 - p 0 ∨
      maxDiff4Orbit p k = p 3 - p 1 ∨ maxDiff4Orbit p k = -p 2 :=
  if h4 : k = 4 then Or.inr (Or.inl (h4 ▸ hp.orbit_four_to_ten.1))
  else if h5 : k = 5 then Or.inr (Or.inr (Or.inl (h5 ▸ hp.orbit_four_to_ten.2.1)))
  else if h7 : k = 7 then Or.inr (Or.inr (Or.inr (h7 ▸ hp.orbit_four_to_ten.2.2.2.1)))
  else Or.inl (hp.orbit_signs_lt_eleven.1 k hk h4 h5 h7)

private lemma c2_block_data {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC2 p) :
    maxDiff4Homeomorph^[8] p = !₂[p 0 - p 1, p 0 - p 2, p 0, p 0 - p 2 + p 1 + p 3] ∧
      maxDiff4Homeomorph^[10] p = !₂[p 0, p 0 - p 2 + p 1 + p 3, p 1, p 2] ∧
      (maxDiff4Orbit p 4 = p 2 - p 0 ∧ maxDiff4Orbit p 5 = p 2 - p 1 ∧
        maxDiff4Orbit p 6 = -p 1 ∧ maxDiff4Orbit p 7 = p 2 - p 1 - p 3 ∧
        maxDiff4Orbit p 8 = p 0 - p 1 ∧ maxDiff4Orbit p 9 = p 0 - p 2) := by
  rcases hp with ⟨h02, h2m, h1, h3, hsum⟩
  have h12 := (le_max_left (p 1) (p 3)).trans h2m
  have h32 := (le_max_right (p 1) (p 3)).trans h2m
  rcases steps10_spec p (p 2 - p 0) (p 2 - p 1) (-p 1) (p 2 - p 1 - p 3) (p 0 - p 1) (p 0 - p 2)
    (p 0) (p 0 - p 2 + p 1 + p 3) (p 1) (p 2)
    (by rw [max4_eq_second]) (by rw [max4_eq_third]) (by rw [max4_eq_first]; ring)
    (by rw [max4_eq_second]) (by rw [max4_eq_third]; ring) (by rw [max4_eq_first]; ring)
    (by rw [max4_eq_second]; ring) (by rw [max4_eq_first]; ring) (by rw [max4_eq_second]; ring)
    (by rw [max4_eq_third]; ring) with ⟨_, i8, i10, o4, o5, o6, o7, o8, o9, _⟩
  exact ⟨i8, i10, ⟨o4, o5, o6, o7, o8, o9⟩⟩
/-- `8`-step intermediate state for a tuple `p` in `IsCaseC2`. -/
theorem IsCaseC2.iterate_eight {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC2 p) :
    maxDiff4Homeomorph^[8] p = !₂[p 0 - p 1, p 0 - p 2, p 0, p 0 - p 2 + p 1 + p 3] :=
  (c2_block_data hp).1
/-- `10`-step block evolution for a tuple `p` in `IsCaseC2`. -/
theorem IsCaseC2.iterate_ten {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC2 p) :
    maxDiff4Homeomorph^[10] p = !₂[p 0, p 0 - p 2 + p 1 + p 3, p 1, p 2] := (c2_block_data hp).2.1
/-- Intermediate scalar orbit terms `maxDiff4Orbit p k` (`4 ≤ k ≤ 9`) for `p` in `IsCaseC2`. -/
theorem IsCaseC2.orbit_four_to_nine {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC2 p) :
    maxDiff4Orbit p 4 = p 2 - p 0 ∧ maxDiff4Orbit p 5 = p 2 - p 1 ∧
      maxDiff4Orbit p 6 = -p 1 ∧ maxDiff4Orbit p 7 = p 2 - p 1 - p 3 ∧
      maxDiff4Orbit p 8 = p 0 - p 1 ∧ maxDiff4Orbit p 9 = p 0 - p 2 := (c2_block_data hp).2.2
/-- Sign pattern across `k < 10` for `p` in `IsCaseC2`: indices `4, 6` are `≤ 0` and all other
indices `k < 10` are `≥ 0`. -/
theorem IsCaseC2.orbit_signs_lt_ten {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC2 p) :
    (∀ k < 10, k ≠ 4 → k ≠ 6 → 0 ≤ maxDiff4Orbit p k) ∧
      maxDiff4Orbit p 4 ≤ 0 ∧ maxDiff4Orbit p 6 ≤ 0 := by
  rcases orbit_init_eqs p with ⟨o0, o1, o2, o3⟩
  rcases hp.orbit_four_to_nine with ⟨o4, o5, o6, o7, o8, o9⟩
  rcases hp with ⟨h02, h2m, h1, h3, hsum⟩
  have h12 := (le_max_left (p 1) (p 3)).trans h2m
  refine ⟨fun k hk h4 h6 ↦ ?_, by linarith, by linarith⟩
  interval_cases k <;> first | contradiction | linarith
/-- Every orbit term `maxDiff4Orbit p k` (`k < 10`) in `IsCaseC2` is either non-negative or equal
to one of the non-positive expressions `p 2 - p 0` or `-p 1`. -/
theorem IsCaseC2.orbit_lt_ten_nonneg_or_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC2 p)
    {k : ℕ} (hk : k < 10) :
    0 ≤ maxDiff4Orbit p k ∨ maxDiff4Orbit p k = p 2 - p 0 ∨ maxDiff4Orbit p k = -p 1 :=
  if h4 : k = 4 then Or.inr (Or.inl (h4 ▸ hp.orbit_four_to_nine.1))
  else if h6 : k = 6 then Or.inr (Or.inr (h6 ▸ hp.orbit_four_to_nine.2.2.1))
  else Or.inl (hp.orbit_signs_lt_ten.1 k hk h4 h6)

private lemma c3_block_data {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC3 p) :
    maxDiff4Homeomorph^[2] p = !₂[p 2, p 3, p 2 - p 0, p 2 - p 1] ∧
      maxDiff4Homeomorph^[11] p = !₂[p 0, p 1, p 2, p 1 + p 3 - p 2] ∧
      (maxDiff4Orbit p 4 = p 2 - p 0 ∧ maxDiff4Orbit p 5 = p 2 - p 1 ∧
        maxDiff4Orbit p 6 = p 3 - p 2 ∧ maxDiff4Orbit p 7 = p 2 - p 1 - p 3 ∧
        maxDiff4Orbit p 8 = p 0 - p 1 ∧ maxDiff4Orbit p 9 = p 0 - p 2 ∧
        maxDiff4Orbit p 10 = p 0 - p 1 - p 3 + p 2) := by
  rcases hp with ⟨h02, h2m, h1, h3, hsum⟩
  have h12 := (le_max_left (p 1) (p 3)).trans h2m
  have h32 := (le_max_right (p 1) (p 3)).trans h2m
  exact steps11_spec p (p 2 - p 0) (p 2 - p 1) (p 3 - p 2) (p 2 - p 1 - p 3) (p 0 - p 1)
    (p 0 - p 2) (p 0 - p 1 - p 3 + p 2) (p 0) (p 1) (p 2) (p 1 + p 3 - p 2)
    (by rw [max4_eq_second]) (by rw [max4_eq_third]) (by rw [max4_eq_third])
    (by rw [max4_eq_second]) (by rw [max4_eq_third]; ring) (by rw [max4_eq_first]; ring)
    (by rw [max4_eq_second]; ring) (by rw [max4_eq_first]; ring) (by rw [max4_eq_first]; ring)
    (by rw [max4_eq_second]; ring) (by rw [max4_eq_third]; ring)
/-- `2`-step intermediate state for a tuple `p` in `IsCaseC3`. -/
theorem IsCaseC3.iterate_two {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC3 p) :
    maxDiff4Homeomorph^[2] p = !₂[p 2, p 3, p 2 - p 0, p 2 - p 1] := (c3_block_data hp).1
/-- `11`-step block evolution for a tuple `p` in `IsCaseC3`. -/
theorem IsCaseC3.iterate_eleven {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC3 p) :
    maxDiff4Homeomorph^[11] p = !₂[p 0, p 1, p 2, p 1 + p 3 - p 2] := (c3_block_data hp).2.1
/-- Intermediate scalar orbit terms `maxDiff4Orbit p k` (`4 ≤ k ≤ 10`) for `p` in `IsCaseC3`. -/
theorem IsCaseC3.orbit_four_to_ten {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC3 p) :
    maxDiff4Orbit p 4 = p 2 - p 0 ∧ maxDiff4Orbit p 5 = p 2 - p 1 ∧
      maxDiff4Orbit p 6 = p 3 - p 2 ∧ maxDiff4Orbit p 7 = p 2 - p 1 - p 3 ∧
      maxDiff4Orbit p 8 = p 0 - p 1 ∧ maxDiff4Orbit p 9 = p 0 - p 2 ∧
      maxDiff4Orbit p 10 = p 0 - p 1 - p 3 + p 2 := (c3_block_data hp).2.2
/-- Sign pattern across `k < 11` for `p` in `IsCaseC3`: indices `4, 6, 7` are `≤ 0` and all other
indices `k < 11` are `≥ 0`. -/
theorem IsCaseC3.orbit_signs_lt_eleven {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC3 p) :
    (∀ k < 11, k ≠ 4 → k ≠ 6 → k ≠ 7 → 0 ≤ maxDiff4Orbit p k) ∧
      maxDiff4Orbit p 4 ≤ 0 ∧ maxDiff4Orbit p 6 ≤ 0 ∧ maxDiff4Orbit p 7 ≤ 0 := by
  rcases orbit_init_eqs p with ⟨o0, o1, o2, o3⟩
  rcases hp.orbit_four_to_ten with ⟨o4, o5, o6, o7, o8, o9, o10⟩
  rcases hp with ⟨h02, h2m, h1, h3, hsum⟩
  have h12 := (le_max_left (p 1) (p 3)).trans h2m
  have h32 := (le_max_right (p 1) (p 3)).trans h2m
  refine ⟨fun k hk h4 h6 h7 ↦ ?_, by linarith, by linarith, by linarith⟩
  interval_cases k <;> first | contradiction | linarith
/-- Every orbit term `maxDiff4Orbit p k` (`k < 11`) in `IsCaseC3` is either non-negative or equal
to one of the non-positive expressions `p 2 - p 0`, `p 3 - p 2`, or `p 2 - p 1 - p 3`. -/
theorem IsCaseC3.orbit_lt_eleven_nonneg_or_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC3 p)
    {k : ℕ} (hk : k < 11) :
    0 ≤ maxDiff4Orbit p k ∨ maxDiff4Orbit p k = p 2 - p 0 ∨
      maxDiff4Orbit p k = p 3 - p 2 ∨ maxDiff4Orbit p k = p 2 - p 1 - p 3 :=
  if h4 : k = 4 then Or.inr (Or.inl (h4 ▸ hp.orbit_four_to_ten.1))
  else if h6 : k = 6 then Or.inr (Or.inr (Or.inl (h6 ▸ hp.orbit_four_to_ten.2.2.1)))
  else if h7 : k = 7 then Or.inr (Or.inr (Or.inr (h7 ▸ hp.orbit_four_to_ten.2.2.2.1)))
  else Or.inl (hp.orbit_signs_lt_eleven.1 k hk h4 h6 h7)

private lemma c4_block_data {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p) :
    maxDiff4Homeomorph^[11] p = !₂[p 0, p 2, p 3 + p 2 - p 1, p 3] ∧
      (maxDiff4Orbit p 4 = p 3 - p 0 ∧ maxDiff4Orbit p 5 = p 3 - p 1 ∧
        maxDiff4Orbit p 6 = p 3 - p 2 ∧ maxDiff4Orbit p 7 = -p 2 ∧
        maxDiff4Orbit p 8 = p 0 - p 2 ∧ maxDiff4Orbit p 9 = p 0 + p 1 - p 3 - p 2 ∧
        maxDiff4Orbit p 10 = p 0 - p 3) := by
  rcases hp with ⟨h03, h31, h12, h2⟩
  exact (steps11_spec p (p 3 - p 0) (p 3 - p 1) (p 3 - p 2) (-p 2) (p 0 - p 2)
    (p 0 + p 1 - p 3 - p 2) (p 0 - p 3) (p 0) (p 2) (p 3 + p 2 - p 1) (p 3)
    (by rw [max4_eq_first]) (by rw [max4_eq_second]) (by rw [max4_eq_third])
    (by rw [max4_eq_first]; ring) (by rw [max4_eq_second]; ring) (by rw [max4_eq_first]; ring)
    (by rw [max4_eq_second]; ring) (by rw [max4_eq_third]; ring) (by rw [max4_eq_first]; ring)
    (by rw [max4_eq_second]; ring) (by rw [max4_eq_third]; ring)).2
/-- `11`-step block evolution for a tuple `p` in `IsCaseC4`. -/
theorem IsCaseC4.iterate_eleven {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p) :
    maxDiff4Homeomorph^[11] p = !₂[p 0, p 2, p 3 + p 2 - p 1, p 3] := (c4_block_data hp).1
/-- Intermediate scalar orbit terms `maxDiff4Orbit p k` (`4 ≤ k ≤ 10`) for `p` in `IsCaseC4`. -/
theorem IsCaseC4.orbit_four_to_ten {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p) :
    maxDiff4Orbit p 4 = p 3 - p 0 ∧ maxDiff4Orbit p 5 = p 3 - p 1 ∧
      maxDiff4Orbit p 6 = p 3 - p 2 ∧ maxDiff4Orbit p 7 = -p 2 ∧
      maxDiff4Orbit p 8 = p 0 - p 2 ∧ maxDiff4Orbit p 9 = p 0 + p 1 - p 3 - p 2 ∧
      maxDiff4Orbit p 10 = p 0 - p 3 := (c4_block_data hp).2
/-- Sign pattern across `k < 11` for `p` in `IsCaseC4`: indices `4, 7` are `≤ 0` and all other
indices `k < 11` are `≥ 0`. -/
theorem IsCaseC4.orbit_signs_lt_eleven {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p) :
    (∀ k < 11, k ≠ 4 → k ≠ 7 → 0 ≤ maxDiff4Orbit p k) ∧
      maxDiff4Orbit p 4 ≤ 0 ∧ maxDiff4Orbit p 7 ≤ 0 := by
  rcases orbit_init_eqs p with ⟨o0, o1, o2, o3⟩
  rcases hp.orbit_four_to_ten with ⟨o4, o5, o6, o7, o8, o9, o10⟩
  rcases hp with ⟨h03, h31, h12, h2⟩
  refine ⟨fun k hk h4 h7 ↦ ?_, by linarith, by linarith⟩
  interval_cases k <;> first | contradiction | linarith
/-- Every orbit term `maxDiff4Orbit p k` (`k < 11`) in `IsCaseC4` is either non-negative or equal
to one of the non-positive expressions `p 3 - p 0` or `-p 2`. -/
theorem IsCaseC4.orbit_lt_eleven_nonneg_or_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p)
    {k : ℕ} (hk : k < 11) :
    0 ≤ maxDiff4Orbit p k ∨ maxDiff4Orbit p k = p 3 - p 0 ∨ maxDiff4Orbit p k = -p 2 :=
  if h4 : k = 4 then Or.inr (Or.inl (h4 ▸ hp.orbit_four_to_ten.1))
  else if h7 : k = 7 then Or.inr (Or.inr (h7 ▸ hp.orbit_four_to_ten.2.2.2.1))
  else Or.inl (hp.orbit_signs_lt_eleven.1 k hk h4 h7)

private lemma c5_block_data {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC5 p) :
    maxDiff4Homeomorph^[11] p = !₂[p 0, p 1, p 3, p 1 + p 3 - p 2] ∧
      (maxDiff4Orbit p 4 = p 3 - p 0 ∧ maxDiff4Orbit p 5 = p 3 - p 1 ∧
        maxDiff4Orbit p 6 = p 3 - p 2 ∧ maxDiff4Orbit p 7 = -p 1 ∧
        maxDiff4Orbit p 8 = p 0 - p 1 ∧ maxDiff4Orbit p 9 = p 0 - p 3 ∧
        maxDiff4Orbit p 10 = p 0 - p 1 - p 3 + p 2) := by
  rcases hp with ⟨h03, h32, h21, h1⟩
  exact (steps11_spec p (p 3 - p 0) (p 3 - p 1) (p 3 - p 2) (-p 1) (p 0 - p 1) (p 0 - p 3)
    (p 0 - p 1 - p 3 + p 2) (p 0) (p 1) (p 3) (p 1 + p 3 - p 2)
    (by rw [max4_eq_first]) (by rw [max4_eq_second]) (by rw [max4_eq_third])
    (by rw [max4_eq_second]; ring) (by rw [max4_eq_third]; ring) (by rw [max4_eq_first]; ring)
    (by rw [max4_eq_second]; ring) (by rw [max4_eq_third]; ring) (by rw [max4_eq_first]; ring)
    (by rw [max4_eq_second]; ring) (by rw [max4_eq_third]; ring)).2
/-- `11`-step block evolution for a tuple `p` in `IsCaseC5`. -/
theorem IsCaseC5.iterate_eleven {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC5 p) :
    maxDiff4Homeomorph^[11] p = !₂[p 0, p 1, p 3, p 1 + p 3 - p 2] := (c5_block_data hp).1
/-- Intermediate scalar orbit terms `maxDiff4Orbit p k` (`4 ≤ k ≤ 10`) for `p` in `IsCaseC5`. -/
theorem IsCaseC5.orbit_four_to_ten {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC5 p) :
    maxDiff4Orbit p 4 = p 3 - p 0 ∧ maxDiff4Orbit p 5 = p 3 - p 1 ∧
      maxDiff4Orbit p 6 = p 3 - p 2 ∧ maxDiff4Orbit p 7 = -p 1 ∧
      maxDiff4Orbit p 8 = p 0 - p 1 ∧ maxDiff4Orbit p 9 = p 0 - p 3 ∧
      maxDiff4Orbit p 10 = p 0 - p 1 - p 3 + p 2 := (c5_block_data hp).2
/-- Sign pattern across `k < 11` for `p` in `IsCaseC5`: indices `4, 7` are `≤ 0` and all other
indices `k < 11` are `≥ 0`. -/
theorem IsCaseC5.orbit_signs_lt_eleven {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC5 p) :
    (∀ k < 11, k ≠ 4 → k ≠ 7 → 0 ≤ maxDiff4Orbit p k) ∧
      maxDiff4Orbit p 4 ≤ 0 ∧ maxDiff4Orbit p 7 ≤ 0 := by
  rcases orbit_init_eqs p with ⟨o0, o1, o2, o3⟩
  rcases hp.orbit_four_to_ten with ⟨o4, o5, o6, o7, o8, o9, o10⟩
  rcases hp with ⟨h03, h32, h21, h1⟩
  refine ⟨fun k hk h4 h7 ↦ ?_, by linarith, by linarith⟩
  interval_cases k <;> first | contradiction | linarith
/-- Every orbit term `maxDiff4Orbit p k` (`k < 11`) in `IsCaseC5` is either non-negative or equal
to one of the non-positive expressions `p 3 - p 0` or `-p 1`. -/
theorem IsCaseC5.orbit_lt_eleven_nonneg_or_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC5 p)
    {k : ℕ} (hk : k < 11) :
    0 ≤ maxDiff4Orbit p k ∨ maxDiff4Orbit p k = p 3 - p 0 ∨ maxDiff4Orbit p k = -p 1 :=
  if h4 : k = 4 then Or.inr (Or.inl (h4 ▸ hp.orbit_four_to_ten.1))
  else if h7 : k = 7 then Or.inr (Or.inr (h7 ▸ hp.orbit_four_to_ten.2.2.2.1))
  else Or.inl (hp.orbit_signs_lt_eleven.1 k hk h4 h7)
end BlockEvolutions

/-! ### Directed transition graph and finite loop termination -/
section DirectedTransitions
/-- Transition `C_4 → C_5`: every tuple `p` in `IsCaseC4` evolves in `11` steps to `IsCaseC5`. -/
theorem IsCaseC4.isCaseC5_iterate_eleven {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p) :
    IsCaseC5 (maxDiff4Homeomorph^[11] p) := by
  rw [hp.iterate_eleven, isCaseC5_vec]
  rcases hp with ⟨h03, h31, h12, h2⟩
  exact ⟨h03, by linarith, by linarith, h2⟩
/-- Transition `C_5 → C_2`: if `p` is in `IsCaseC5` and `p 2 ≥ 2 * p 1`, then `F^[11] p` lies in
`IsCaseC2`. -/
theorem IsCaseC5.isCaseC2_iterate_eleven {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC5 p)
    (h : p 2 ≥ 2 * p 1) : IsCaseC2 (maxDiff4Homeomorph^[11] p) := by
  rw [hp.iterate_eleven, isCaseC2_vec]
  rcases hp with ⟨h03, h32, h21, h1⟩
  exact ⟨h03, max_le (by linarith) (by linarith), h1, by linarith, by linarith⟩
/-- Transition `C_5 → C_3`: if `p` is in `IsCaseC5` and `p 2 ≤ 2 * p 1`, then `F^[11] p` lies in
`IsCaseC3`. -/
theorem IsCaseC5.isCaseC3_iterate_eleven {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC5 p)
    (h : p 2 ≤ 2 * p 1) : IsCaseC3 (maxDiff4Homeomorph^[11] p) := by
  rw [hp.iterate_eleven, isCaseC3_vec]
  rcases hp with ⟨h03, h32, h21, h1⟩
  exact ⟨h03, max_le (by linarith) (by linarith), h1, by linarith, by linarith⟩
/-- Dichotomy from `IsCaseC5`: after `11` steps, the state enters either `IsCaseC2` or
`IsCaseC3`. -/
theorem IsCaseC5.isCaseC2_or_isCaseC3_iterate_eleven {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC5 p) :
    IsCaseC2 (maxDiff4Homeomorph^[11] p) ∨ IsCaseC3 (maxDiff4Homeomorph^[11] p) :=
  (le_total (2 * p 1) (p 2)).imp hp.isCaseC2_iterate_eleven hp.isCaseC3_iterate_eleven
/-- Self-loop transition `C_3 → C_3`: if `p` is in `IsCaseC3` and `2 * p 1 + p 3 ≥ 2 * p 2`, then
`F^[11] p` remains in `IsCaseC3`. -/
theorem IsCaseC3.isCaseC3_iterate_eleven {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC3 p)
    (h : 2 * p 1 + p 3 ≥ 2 * p 2) : IsCaseC3 (maxDiff4Homeomorph^[11] p) := by
  rw [hp.iterate_eleven, isCaseC3_vec]
  rcases hp with ⟨h02, h2m, h1, h3, hsum⟩
  have h12 := (le_max_left (p 1) (p 3)).trans h2m
  have h32 := (le_max_right (p 1) (p 3)).trans h2m
  exact ⟨h02, max_le h12 (by linarith), h1, by linarith, by linarith⟩
/-- Loop-exit transition `C_3 → C_2`: if `p` is in `IsCaseC3` and `2 * p 1 + p 3 ≤ 2 * p 2`, then
`F^[11] p` enters `IsCaseC2`. -/
theorem IsCaseC3.isCaseC2_iterate_eleven {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC3 p)
    (h : 2 * p 1 + p 3 ≤ 2 * p 2) : IsCaseC2 (maxDiff4Homeomorph^[11] p) := by
  rw [hp.iterate_eleven, isCaseC2_vec]
  rcases hp with ⟨h02, h2m, h1, h3, hsum⟩
  have h12 := (le_max_left (p 1) (p 3)).trans h2m
  have h32 := (le_max_right (p 1) (p 3)).trans h2m
  exact ⟨h02, max_le h12 (by linarith), h1, by linarith, by linarith⟩
/-- Dichotomy from `IsCaseC3`: after `11` steps, the state lies in either `IsCaseC3` or
`IsCaseC2`. -/
theorem IsCaseC3.isCaseC3_or_isCaseC2_iterate_eleven {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC3 p) :
    IsCaseC3 (maxDiff4Homeomorph^[11] p) ∨ IsCaseC2 (maxDiff4Homeomorph^[11] p) :=
  (le_total (2 * p 2) (2 * p 1 + p 3)).imp hp.isCaseC3_iterate_eleven hp.isCaseC2_iterate_eleven
/-- Degenerate `IsCaseC3` tuples with `p 1 = p 2` satisfy `IsMonotonicMaxDiff4`. -/
theorem IsCaseC3.isMonotonicMaxDiff4_of_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC3 p)
    (h : p 1 = p 2) : IsMonotonicMaxDiff4 p := by
  rcases hp with ⟨h02, h2m, _, h3, _⟩
  exact isMonotonicMaxDiff4_iff.mpr ⟨by linarith, by linarith, (le_max_right _ _).trans h2m, h3⟩
/-- Multi-loop formula in `IsCaseC3`: as long as `(m : ℝ) * (p 2 - p 1) ≤ p 3`, `m` blocks of `11`
steps evolve `p` to `!₂[p 0, p 1, p 2, p 3 - m * (p 2 - p 1)]`. -/
theorem IsCaseC3.iterate_eleven_mul {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC3 p) {m : ℕ}
    (hm : (m : ℝ) * (p 2 - p 1) ≤ p 3) :
    maxDiff4Homeomorph^[11 * m] p = !₂[p 0, p 1, p 2, p 3 - (m : ℝ) * (p 2 - p 1)] := by
  rcases hp with ⟨h02, h2m, h1, h3, _⟩
  have h12 := (le_max_left (p 1) (p 3)).trans h2m
  have h32 := (le_max_right (p 1) (p 3)).trans h2m
  induction m with
  | zero =>
    simp only [Nat.mul_zero, Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, sub_zero]
    exact euclidean_fin4_ext rfl rfl rfl rfl
  | succ k ih =>
    have hk_le : (k : ℝ) * (p 2 - p 1) ≤ ((k + 1 : ℕ) : ℝ) * (p 2 - p 1) := by
      push_cast; nlinarith
    have hk := ih (hk_le.trans hm)
    have hnonneg_k := mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr h12)
    have hc3_k : IsCaseC3 (maxDiff4Homeomorph^[11 * k] p) := by
      rw [hk, isCaseC3_vec]; push_cast at hm
      exact ⟨h02, max_le h12 (by linarith), h1, by linarith, by linarith⟩
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, hc3_k.iterate_eleven, hk]
    refine euclidean_fin4_ext rfl rfl rfl ?_
    rw [euclidean_fin4_vec_three, euclidean_fin4_vec_one, euclidean_fin4_vec_two,
      euclidean_fin4_vec_three]
    push_cast; ring
/-- Under `((k + 1 : ℕ) : ℝ) * (p 2 - p 1) ≤ p 3`, the `k`-th `11`-step iterate from `IsCaseC3`
remains in `IsCaseC3`. -/
theorem IsCaseC3.isCaseC3_iterate_eleven_mul {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC3 p)
    {k : ℕ} (hk : ((k + 1 : ℕ) : ℝ) * (p 2 - p 1) ≤ p 3) :
    IsCaseC3 (maxDiff4Homeomorph^[11 * k] p) := by
  have h12 := (le_max_left (p 1) (p 3)).trans hp.2.1
  have h32 := (le_max_right (p 1) (p 3)).trans hp.2.1
  have hk_le : (k : ℝ) * (p 2 - p 1) ≤ p 3 :=
    (by push_cast; nlinarith : (k : ℝ) * (p 2 - p 1) ≤ ((k + 1 : ℕ) : ℝ) * (p 2 - p 1)).trans hk
  rw [hp.iterate_eleven_mul hk_le, isCaseC3_vec]
  have hnonneg_k := mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr h12)
  push_cast at hk
  exact ⟨hp.1, max_le h12 (by linarith), hp.2.2.1, by linarith, by linarith⟩
/-- Finite loop exit `C_3* → C_2`: every tuple `p` in `IsCaseC3` with `p 2 > p 1` exits `IsCaseC3`
to `IsCaseC2` after `m ≥ 1` blocks of `11` steps. -/
theorem IsCaseC3.exists_iterate_eleven_mul_isCaseC2 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC3 p) (hlt : p 2 > p 1) :
    ∃ m ≥ 1, (∀ k < m, IsCaseC3 (maxDiff4Homeomorph^[11 * k] p)) ∧
      maxDiff4Homeomorph^[11 * m] p = !₂[p 0, p 1, p 2, p 3 - (m : ℝ) * (p 2 - p 1)] ∧
      IsCaseC2 (maxDiff4Homeomorph^[11 * m] p) := by
  have hd : 0 < p 2 - p 1 := sub_pos.mpr hlt
  have h32 := (le_max_right (p 1) (p 3)).trans hp.2.1
  have hsum := hp.2.2.2.2
  set m := ⌊p 3 / (p 2 - p 1)⌋₊
  have hm_le : (m : ℝ) * (p 2 - p 1) ≤ p 3 :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hp.2.2.2.1 hd.le))
  have hm_gt : p 3 < ((m + 1 : ℕ) : ℝ) * (p 2 - p 1) :=
    (div_lt_iff₀ hd).mp (by push_cast; exact Nat.lt_floor_add_one _)
  have hm_ge_one : 1 ≤ m := by
    by_contra! hm0; interval_cases m; push_cast at hm_gt; linarith
  have hiter := hp.iterate_eleven_mul hm_le
  refine ⟨m, hm_ge_one, fun k hk ↦ hp.isCaseC3_iterate_eleven_mul ?_, hiter, ?_⟩
  · have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    exact (mul_le_mul_of_nonneg_right hk1 hd.le).trans hm_le
  · rw [hiter, isCaseC2_vec]
    have hnonneg_m := mul_nonneg (Nat.cast_nonneg m) hd.le
    push_cast at hm_gt
    exact ⟨hp.1, max_le hlt.le (by linarith), hp.2.2.1, by linarith, by linarith⟩
/-- Transition `C_2 → C_1`: if `p` is in `IsCaseC2` and `p 0 - 2 * p 2 + p 1 + p 3 ≥ 0`, then
`F^[10] p` lies in `IsCaseC1`. -/
theorem IsCaseC2.isCaseC1_iterate_ten {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC2 p)
    (h : p 0 - 2 * p 2 + p 1 + p 3 ≥ 0) : IsCaseC1 (maxDiff4Homeomorph^[10] p) := by
  rw [hp.iterate_ten, isCaseC1_vec]
  rcases hp with ⟨h02, h2m, h1, h3, hsum⟩
  exact ⟨by linarith, by linarith, (le_max_left _ _).trans h2m, h1⟩
/-- Transition `C_2 → C_4`: if `p` is in `IsCaseC2` and `p 0 - 2 * p 2 + p 1 + p 3 ≤ 0`, then
`F^[10] p` lies in `IsCaseC4`. -/
theorem IsCaseC2.isCaseC4_iterate_ten {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC2 p)
    (h : p 0 - 2 * p 2 + p 1 + p 3 ≤ 0) : IsCaseC4 (maxDiff4Homeomorph^[10] p) := by
  rw [hp.iterate_ten, isCaseC4_vec]
  rcases hp with ⟨h02, _, h1, h3, _⟩
  exact ⟨h02, by linarith, by linarith, h1⟩
/-- Dichotomy from `IsCaseC2`: after `10` steps, the state enters either `IsCaseC1` or
`IsCaseC4`. -/
theorem IsCaseC2.isCaseC1_or_isCaseC4_iterate_ten {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC2 p) :
    IsCaseC1 (maxDiff4Homeomorph^[10] p) ∨ IsCaseC4 (maxDiff4Homeomorph^[10] p) :=
  (le_total 0 (p 0 - 2 * p 2 + p 1 + p 3)).imp hp.isCaseC1_iterate_ten hp.isCaseC4_iterate_ten
/-- Self-loop transition `C_1 → C_1`: if `p` is in `IsCaseC1` and `p 1 + p 2 ≥ 2 * p 3`, then
`F^[11] p` remains in `IsCaseC1`. -/
theorem IsCaseC1.isCaseC1_iterate_eleven {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC1 p)
    (h : p 1 + p 2 ≥ 2 * p 3) : IsCaseC1 (maxDiff4Homeomorph^[11] p) := by
  rw [hp.iterate_eleven, isCaseC1_vec]
  rcases hp with ⟨h01, _, h32, h2⟩
  exact ⟨by linarith, by linarith, h32, h2⟩
/-- Loop-exit transition `C_1 → C_4`: if `p` is in `IsCaseC1` and `p 1 + p 2 ≤ 2 * p 3`, then
`F^[11] p` enters `IsCaseC4`. -/
theorem IsCaseC1.isCaseC4_iterate_eleven {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC1 p)
    (h : p 1 + p 2 ≤ 2 * p 3) : IsCaseC4 (maxDiff4Homeomorph^[11] p) := by
  rw [hp.iterate_eleven, isCaseC4_vec]
  rcases hp with ⟨h01, h13, h32, h2⟩
  exact ⟨by linarith, by linarith, by linarith, h2⟩
/-- Dichotomy from `IsCaseC1`: after `11` steps, the state lies in either `IsCaseC1` or
`IsCaseC4`. -/
theorem IsCaseC1.isCaseC1_or_isCaseC4_iterate_eleven {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC1 p) :
    IsCaseC1 (maxDiff4Homeomorph^[11] p) ∨ IsCaseC4 (maxDiff4Homeomorph^[11] p) :=
  (le_total (2 * p 3) (p 1 + p 2)).imp hp.isCaseC1_iterate_eleven hp.isCaseC4_iterate_eleven
/-- Degenerate `IsCaseC1` tuples with `p 2 = p 3` satisfy `IsMonotonicMaxDiff4`. -/
theorem IsCaseC1.isMonotonicMaxDiff4_of_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC1 p)
    (h : p 2 = p 3) : IsMonotonicMaxDiff4 p := by
  rcases hp with ⟨h01, h13, _, h2⟩
  exact isMonotonicMaxDiff4_iff.mpr ⟨h01, by linarith, by linarith, by linarith⟩
/-- Multi-loop formula in `IsCaseC1`: as long as `(m : ℝ) * (p 3 - p 2) ≤ p 1 - p 2`, `m` blocks of
`11` steps evolve `p` to `!₂[p 0, p 1 - m * (p 3 - p 2), p 2, p 3]`. -/
theorem IsCaseC1.iterate_eleven_mul {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC1 p) {m : ℕ}
    (hm : (m : ℝ) * (p 3 - p 2) ≤ p 1 - p 2) :
    maxDiff4Homeomorph^[11 * m] p = !₂[p 0, p 1 - (m : ℝ) * (p 3 - p 2), p 2, p 3] := by
  rcases hp with ⟨h01, _, h32, h2⟩
  induction m with
  | zero =>
    simp only [Nat.mul_zero, Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, sub_zero]
    exact euclidean_fin4_ext rfl rfl rfl rfl
  | succ k ih =>
    have hk_le : (k : ℝ) * (p 3 - p 2) ≤ ((k + 1 : ℕ) : ℝ) * (p 3 - p 2) := by
      push_cast; nlinarith
    have hk := ih (hk_le.trans hm)
    have hnonneg_k := mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr h32)
    have hc1_k : IsCaseC1 (maxDiff4Homeomorph^[11 * k] p) := by
      rw [hk, isCaseC1_vec]; push_cast at hm
      exact ⟨by linarith, by linarith, h32, h2⟩
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, hc1_k.iterate_eleven, hk]
    refine euclidean_fin4_ext rfl ?_ rfl rfl
    rw [euclidean_fin4_vec_one, euclidean_fin4_vec_one, euclidean_fin4_vec_two,
      euclidean_fin4_vec_three]
    push_cast; ring
/-- Under `((k + 1 : ℕ) : ℝ) * (p 3 - p 2) ≤ p 1 - p 2`, the `k`-th `11`-step iterate from
`IsCaseC1` remains in `IsCaseC1`. -/
theorem IsCaseC1.isCaseC1_iterate_eleven_mul {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC1 p)
    {k : ℕ} (hk : ((k + 1 : ℕ) : ℝ) * (p 3 - p 2) ≤ p 1 - p 2) :
    IsCaseC1 (maxDiff4Homeomorph^[11 * k] p) := by
  have h01 := hp.1; have h32 := hp.2.2.1; have h2 := hp.2.2.2
  have hk_le : (k : ℝ) * (p 3 - p 2) ≤ p 1 - p 2 :=
    (by push_cast; nlinarith : (k : ℝ) * (p 3 - p 2) ≤ ((k + 1 : ℕ) : ℝ) * (p 3 - p 2)).trans hk
  rw [hp.iterate_eleven_mul hk_le, isCaseC1_vec]
  have hnonneg_k := mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr h32)
  push_cast at hk
  exact ⟨by linarith, by linarith, h32, h2⟩
/-- Finite loop exit `C_1* → C_4`: every tuple `p` in `IsCaseC1` with `p 3 > p 2` exits `IsCaseC1`
to `IsCaseC4` after `m ≥ 1` blocks of `11` steps. -/
theorem IsCaseC1.exists_iterate_eleven_mul_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC1 p) (hlt : p 3 > p 2) :
    ∃ m ≥ 1, (∀ k < m, IsCaseC1 (maxDiff4Homeomorph^[11 * k] p)) ∧
      maxDiff4Homeomorph^[11 * m] p = !₂[p 0, p 1 - (m : ℝ) * (p 3 - p 2), p 2, p 3] ∧
      IsCaseC4 (maxDiff4Homeomorph^[11 * m] p) := by
  have hd : 0 < p 3 - p 2 := sub_pos.mpr hlt
  have h01 := hp.1; have h13 := hp.2.1; have h2 := hp.2.2.2
  set m := ⌊(p 1 - p 2) / (p 3 - p 2)⌋₊
  have hm_le : (m : ℝ) * (p 3 - p 2) ≤ p 1 - p 2 :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (by linarith) hd.le))
  have hm_gt : p 1 - p 2 < ((m + 1 : ℕ) : ℝ) * (p 3 - p 2) :=
    (div_lt_iff₀ hd).mp (by push_cast; exact Nat.lt_floor_add_one _)
  have hm_ge_one : 1 ≤ m := by
    by_contra! hm0; interval_cases m; push_cast at hm_gt; linarith
  have hiter := hp.iterate_eleven_mul hm_le
  refine ⟨m, hm_ge_one, fun k hk ↦ hp.isCaseC1_iterate_eleven_mul ?_, hiter, ?_⟩
  · have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    exact (mul_le_mul_of_nonneg_right hk1 hd.le).trans hm_le
  · rw [hiter, isCaseC4_vec]; push_cast at hm_gt
    exact ⟨by linarith, by linarith, by linarith, h2⟩
/-- Degenerate `IsCaseC4` tuples with `p 2 = p 3` satisfy `IsMonotonicMaxDiff4`. -/
theorem IsCaseC4.isMonotonicMaxDiff4_of_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p)
    (h : p 2 = p 3) : IsMonotonicMaxDiff4 p := by
  rcases hp with ⟨h03, h31, h12, h2⟩
  exact isMonotonicMaxDiff4_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩
end DirectedTransitions

/-! ### Concrete `(3, 1, √2, 2)` trajectory benchmark -/
section ConcreteBenchmark
/-- The tuple `!₂[3, 1, √2, 2]` belongs to `IsCaseC5`. -/
theorem isCaseC5_benchmark_sqrt_two : IsCaseC5 !₂[(3 : ℝ), 1, √2, 2] := by
  rw [isCaseC5_vec]
  have h1 : (1 : ℝ) ≤ √2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have h2 : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact ⟨by norm_num, h2, h1, by norm_num⟩
/-- After `11` iterations of `maxDiff4Homeomorph`, `!₂[3, 1, √2, 2]` evolves to
`!₂[3, 1, 2, 3 - √2]`. -/
theorem maxDiff4Homeomorph_iterate_eleven_benchmark_sqrt_two :
    maxDiff4Homeomorph^[11] !₂[(3 : ℝ), 1, √2, 2] = !₂[3, 1, 2, 3 - √2] := by
  rw [isCaseC5_benchmark_sqrt_two.iterate_eleven]
  refine euclidean_fin4_ext rfl rfl rfl ?_
  rw [euclidean_fin4_vec_three, euclidean_fin4_vec_one, euclidean_fin4_vec_two,
    euclidean_fin4_vec_three, euclidean_fin4_vec_three]
  ring
/-- The evolved tuple `!₂[3, 1, 2, 3 - √2]` belongs to `IsCaseC3`. -/
theorem isCaseC3_iterate_eleven_benchmark_sqrt_two : IsCaseC3 !₂[(3 : ℝ), 1, 2, 3 - √2] := by
  rw [← maxDiff4Homeomorph_iterate_eleven_benchmark_sqrt_two]
  apply isCaseC5_benchmark_sqrt_two.isCaseC3_iterate_eleven
  rw [euclidean_fin4_vec_one, euclidean_fin4_vec_two, mul_one, Real.sqrt_le_iff]
  exact ⟨by norm_num, by norm_num⟩
end ConcreteBenchmark

/-! ### Finite-time arrival and infinite recurrence to `IsCaseC4` for non-periodic orbits -/
section NonPeriodicRecurrence
/-- A tuple generating a non-periodic orbit cannot satisfy `IsMonotonicMaxDiff4`. -/
theorem IsNonPeriodicMaxDiff4.not_isMonotonicMaxDiff4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsNonPeriodicMaxDiff4 p) : ¬ IsMonotonicMaxDiff4 p := fun hmono ↦
  isNonPeriodicMaxDiff4_iff.mp hp <| isPeriodicMaxDiff4_iff.mpr
    ⟨11, by omega, periodic_maxDiff4Orbit_eleven_of_isMonotonicMaxDiff4 hmono⟩
/-- Every non-periodic tuple in `IsCaseC1` satisfies the strict inequality `p 2 < p 3`. -/
theorem IsCaseC1.lt_of_isNonPeriodicMaxDiff4 {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC1 p)
    (hnp : IsNonPeriodicMaxDiff4 p) : p 2 < p 3 :=
  lt_of_le_of_ne hp.2.2.1 fun heq ↦ hnp.not_isMonotonicMaxDiff4 (hp.isMonotonicMaxDiff4_of_eq heq)
/-- Every non-periodic tuple in `IsCaseC3` satisfies the strict inequality `p 1 < p 2`. -/
theorem IsCaseC3.lt_of_isNonPeriodicMaxDiff4 {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC3 p)
    (hnp : IsNonPeriodicMaxDiff4 p) : p 1 < p 2 :=
  lt_of_le_of_ne ((le_max_left (p 1) (p 3)).trans hp.2.1) fun heq ↦
    hnp.not_isMonotonicMaxDiff4 (hp.isMonotonicMaxDiff4_of_eq heq)
/-- Every non-periodic tuple in `IsCaseC4` satisfies the strict inequality `p 2 < p 3`. -/
theorem IsCaseC4.lt_of_isNonPeriodicMaxDiff4 {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p)
    (hnp : IsNonPeriodicMaxDiff4 p) : p 2 < p 3 :=
  lt_of_le_of_ne (hp.2.2.1.trans hp.2.1) fun heq ↦
    hnp.not_isMonotonicMaxDiff4 (hp.isMonotonicMaxDiff4_of_eq heq)
/-- Every non-periodic tuple in `IsCaseC4` has strictly positive first coordinate `0 < p 0`. -/
theorem IsCaseC4.first_pos_of_isNonPeriodicMaxDiff4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) : 0 < p 0 :=
  lt_of_le_of_lt hp.2.2.2 ((hp.lt_of_isNonPeriodicMaxDiff4 hnp).trans_le hp.1)

private lemma exists_iterate_isCaseC4_of_isCaseC1 {q : EuclideanSpace ℝ (Fin 4)}
    (hq : IsCaseC1 q) (hnp : IsNonPeriodicMaxDiff4 q) :
    ∃ k : ℕ, IsCaseC4 (maxDiff4Homeomorph^[k] q) := by
  rcases hq.exists_iterate_eleven_mul_isCaseC4 (hq.lt_of_isNonPeriodicMaxDiff4 hnp) with
    ⟨m, _, _, _, hc4⟩
  exact ⟨11 * m, hc4⟩
private lemma exists_iterate_isCaseC4_of_isCaseC2 {q : EuclideanSpace ℝ (Fin 4)}
    (hq : IsCaseC2 q) (hnp : IsNonPeriodicMaxDiff4 q) :
    ∃ k : ℕ, IsCaseC4 (maxDiff4Homeomorph^[k] q) := by
  rcases hq.isCaseC1_or_isCaseC4_iterate_ten with hc1 | hc4
  · rcases exists_iterate_isCaseC4_of_isCaseC1 hc1 ((isNonPeriodicMaxDiff4_iterate q 10).mpr hnp)
      with ⟨k, hk⟩
    exact ⟨k + 10, by rwa [Function.iterate_add_apply]⟩
  · exact ⟨10, hc4⟩
private lemma exists_iterate_isCaseC4_of_isCaseC3 {q : EuclideanSpace ℝ (Fin 4)}
    (hq : IsCaseC3 q) (hnp : IsNonPeriodicMaxDiff4 q) :
    ∃ k : ℕ, IsCaseC4 (maxDiff4Homeomorph^[k] q) := by
  rcases hq.exists_iterate_eleven_mul_isCaseC2 (hq.lt_of_isNonPeriodicMaxDiff4 hnp) with
    ⟨m, _, _, _, hc2⟩
  rcases exists_iterate_isCaseC4_of_isCaseC2 hc2
    ((isNonPeriodicMaxDiff4_iterate q (11 * m)).mpr hnp) with ⟨k, hk⟩
  exact ⟨k + 11 * m, by rwa [Function.iterate_add_apply]⟩
private lemma exists_iterate_isCaseC4_of_isCaseC5 {q : EuclideanSpace ℝ (Fin 4)}
    (hq : IsCaseC5 q) (hnp : IsNonPeriodicMaxDiff4 q) :
    ∃ k : ℕ, IsCaseC4 (maxDiff4Homeomorph^[k] q) := by
  have hnp11 : IsNonPeriodicMaxDiff4 (maxDiff4Homeomorph^[11] q) :=
    (isNonPeriodicMaxDiff4_iterate q 11).mpr hnp
  rcases hq.isCaseC2_or_isCaseC3_iterate_eleven with hc2 | hc3
  · rcases exists_iterate_isCaseC4_of_isCaseC2 hc2 hnp11 with ⟨k, hk⟩
    exact ⟨k + 11, by rwa [Function.iterate_add_apply]⟩
  · rcases exists_iterate_isCaseC4_of_isCaseC3 hc3 hnp11 with ⟨k, hk⟩
    exact ⟨k + 11, by rwa [Function.iterate_add_apply]⟩

/-- Every non-periodic orbit visits `IsCaseC4` at or after any prescribed step `N : ℕ`. -/
theorem IsNonPeriodicMaxDiff4.exists_iterate_isCaseC4_ge {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsNonPeriodicMaxDiff4 p) (N : ℕ) :
    ∃ n ≥ N, IsCaseC4 (maxDiff4Homeomorph^[n] p) := by
  set pN := maxDiff4Homeomorph^[N] p
  rcases exists_fin_twelve_iterate_first_isGreatest pN with
    ⟨j, _, _, _, _, h1, h2, h3, h10, h20, h30⟩
  set q := maxDiff4Homeomorph^[j.val] pN
  have hq_eq : q = maxDiff4Homeomorph^[j.val + N] p := (Function.iterate_add_apply _ _ _ _).symm
  have hnp_q : IsNonPeriodicMaxDiff4 q :=
    hq_eq ▸ (isNonPeriodicMaxDiff4_iterate p (j.val + N)).mpr hp
  have hex : ∃ k : ℕ, IsCaseC4 (maxDiff4Homeomorph^[k] q) := by
    rcases cases_exhaust_of_nonneg_le_first h1 h2 h3 h10 h20 h30 with
      hmono | hc1 | hc2 | hc3 | hc4 | hc5
    · exact absurd hmono hnp_q.not_isMonotonicMaxDiff4
    · exact exists_iterate_isCaseC4_of_isCaseC1 hc1 hnp_q
    · exact exists_iterate_isCaseC4_of_isCaseC2 hc2 hnp_q
    · exact exists_iterate_isCaseC4_of_isCaseC3 hc3 hnp_q
    · exact ⟨0, hc4⟩
    · exact exists_iterate_isCaseC4_of_isCaseC5 hc5 hnp_q
  rcases hex with ⟨k, hk⟩
  refine ⟨k + (j.val + N), by omega, ?_⟩
  rw [Function.iterate_add_apply, ← hq_eq]
  exact hk
/-- Every non-periodic orbit visits `IsCaseC4` infinitely many times (`Filter.atTop`). -/
theorem IsNonPeriodicMaxDiff4.frequently_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsNonPeriodicMaxDiff4 p) :
    ∃ᶠ n in Filter.atTop, IsCaseC4 (maxDiff4Homeomorph^[n] p) :=
  Filter.frequently_atTop.mpr fun N ↦ hp.exists_iterate_isCaseC4_ge N
/-- Every non-periodic tuple `p` is shift-equivalent (`MaxDiff4Equiv`) to a tuple `q` in `IsCaseC4`
whose first coordinate `q 0 = maxDiff4V1 p` is greatest in `Set.range (maxDiff4Orbit p)`. -/
theorem IsNonPeriodicMaxDiff4.exists_equiv_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsNonPeriodicMaxDiff4 p) :
    ∃ q : EuclideanSpace ℝ (Fin 4),
      MaxDiff4Equiv p q ∧ IsCaseC4 q ∧
        IsGreatest (Set.range (maxDiff4Orbit p)) (q 0) ∧ q 0 = maxDiff4V1 p := by
  rcases hp.exists_iterate_isCaseC4_ge 0 with ⟨n, _, hc4⟩
  set q := maxDiff4Homeomorph^[n] p
  have hq0 : q 0 = maxDiff4V1 p := hc4.maxDiff4V1_eq.symm.trans (maxDiff4V1_iterate p n)
  exact ⟨q, maxDiff4Equiv_iterate p n, hc4, hq0.symm ▸ isGreatest_range_maxDiff4Orbit_V1 p, hq0⟩
end NonPeriodicRecurrence

end Papers.arxiv_2306_12061
