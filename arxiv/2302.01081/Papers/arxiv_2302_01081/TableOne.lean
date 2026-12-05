module

/- Source paper attribution (adapted work):
   Author: Amartya Goswami.
   Title: "$k$-spaces of non-domain-valued geometric points", arXiv:2302.01081 (v1),
   https://arxiv.org/abs/2302.01081v1 (Applied General Topology 25(2) (2024), 375-383).
   Copyright © 2023 Amartya Goswami. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0, Section 5, Disclaimer of Warranties).
   Adaptation: this Lean 4 module is an AI-generated formalization adapted and modified from
   the source paper; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.ZMod.Basic

/-!
# Example 2.1 and Table 1: Algebraic Subsets and Minimal-Degree Polynomials over `ℤ/4ℤ`

This module formalizes Section 2, Example 2.1 and Table 1 of Amartya Goswami,
*"$k$-spaces of non-domain-valued geometric points"* (`arXiv:2302.01081v1`).

Over the commutative ring `ℤ/4ℤ` (which has zero divisors), every subset `T ⊆ ℤ/4ℤ` is an
algebraic subset cut out by a single monic polynomial `∏ a ∈ T, (X - C a)` listed in Column 4
of Table 1. We formalize:

* Zero sets `polyZeroSetFour`, algebraic subsets `IsAlgebraicSubsetFour`, and the Column 4 nodal
  polynomials `tableOneMinPoly` across all `16` subsets of `ℤ/4ℤ`.
* Complete characterization of Column 2 of Table 1: nonzero constants for `∅`,
  unit-leading linear families for singletons (and `a = 2` degeneration to `{0, 2}` / `{1, 3}`),
  unit-leading quadratic families for `{0, 1}`, `{0, 2}`, `{0, 3}`, `{1, 2}`, `{2, 3}` (and
  `(a, b, c) = (2, 2, 0)` degeneration to `Set.univ`), constancy of the quadratic family on rows
  12–15, the explicit counterexample `X ^ 2 + 1` showing Column 2's row-10 condition
  `2 * a + 2 * c = 0` cuts out `∅` rather than `{1, 3}`, and its sharp repair `a + b + c = 0`.
* Minimal-degree optimality of Column 4 (`tableOneMinPoly T`) among all monic defining polynomials
  and the exact minimum degree (`0`, `1`, `2`, `3`) among all defining polynomials across all `16`
  subsets of `ℤ/4ℤ`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2302_01081

namespace ZMod

/-- The zero set `{x : ZMod 4 | f.eval x = 0}` of a univariate polynomial over `ZMod 4`. -/
def polyZeroSetFour (f : Polynomial (_root_.ZMod 4)) : Set (_root_.ZMod 4) :=
  {x : _root_.ZMod 4 | f.eval x = 0}

theorem polyZeroSetFour_def (f : Polynomial (_root_.ZMod 4)) :
    polyZeroSetFour f = {x : _root_.ZMod 4 | f.eval x = 0} :=
  rfl

@[simp, grind =]
theorem mem_polyZeroSetFour_iff {f : Polynomial (_root_.ZMod 4)} {x : _root_.ZMod 4} :
    x ∈ polyZeroSetFour f ↔ f.eval x = 0 :=
  Iff.rfl

/-- A subset `T : Set (ZMod 4)` is an algebraic subset of `ZMod 4` if it is the common zero locus
of some family `S : Set (Polynomial (_root_.ZMod 4))` of polynomials over `_root_.ZMod 4`. -/
def IsAlgebraicSubsetFour (T : Set (_root_.ZMod 4)) : Prop :=
  ∃ S : Set (Polynomial (_root_.ZMod 4)), {x : _root_.ZMod 4 | ∀ f ∈ S, f.eval x = 0} = T

theorem isAlgebraicSubsetFour_def (T : Set (_root_.ZMod 4)) :
    IsAlgebraicSubsetFour T =
      (∃ S : Set (Polynomial (_root_.ZMod 4)), {x : _root_.ZMod 4 | ∀ f ∈ S, f.eval x = 0} = T) :=
  rfl

@[simp, grind =]
theorem isAlgebraicSubsetFour_iff {T : Set (_root_.ZMod 4)} :
    IsAlgebraicSubsetFour T ↔
      ∃ S : Set (Polynomial (_root_.ZMod 4)), {x : _root_.ZMod 4 | ∀ f ∈ S, f.eval x = 0} = T :=
  Iff.rfl

/-- The monic nodal polynomial `∏ a ∈ T, (X - C a)` over `ZMod 4` assigned by Column 4 of Table 1
to each subset `T : Finset (_root_.ZMod 4)`. -/
noncomputable def tableOneMinPoly (T : Finset (_root_.ZMod 4)) : Polynomial (_root_.ZMod 4) :=
  ∏ a ∈ T, (Polynomial.X - Polynomial.C a)

theorem tableOneMinPoly_def (T : Finset (_root_.ZMod 4)) :
    tableOneMinPoly T = ∏ a ∈ T, (Polynomial.X - Polynomial.C a) :=
  rfl

@[simp, grind =]
theorem tableOneMinPoly_empty : tableOneMinPoly ∅ = 1 :=
  Finset.prod_empty

/-- Every `tableOneMinPoly T` is a monic polynomial over `_root_.ZMod 4`. -/
theorem monic_tableOneMinPoly (T : Finset (_root_.ZMod 4)) : (tableOneMinPoly T).Monic :=
  Polynomial.monic_prod_of_monic T _ fun a _ ↦ Polynomial.monic_X_sub_C a

/-- The degree of `tableOneMinPoly T` equals the cardinality of `T`. -/
@[simp, grind =]
theorem natDegree_tableOneMinPoly (T : Finset (_root_.ZMod 4)) :
    (tableOneMinPoly T).natDegree = T.card := by
  have : Nontrivial (_root_.ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  rw [tableOneMinPoly,
    Polynomial.natDegree_prod_of_monic T _ fun a _ ↦ Polynomial.monic_X_sub_C a]
  simp

/-- Explicit identification of `tableOneMinPoly T` with all `16` polynomials listed in Column 4 of
Table 1 across the `16` subsets of `_root_.ZMod 4`. -/
theorem tableOneMinPoly_column_four :
    let X : Polynomial (_root_.ZMod 4) := Polynomial.X
    tableOneMinPoly ∅ = 1 ∧
    tableOneMinPoly {0} = X ∧
    tableOneMinPoly {1} = X + 3 ∧
    tableOneMinPoly {2} = X + 2 ∧
    tableOneMinPoly {3} = X + 1 ∧
    tableOneMinPoly {0, 1} = X * (X + 3) ∧
    tableOneMinPoly {0, 2} = X * (X + 2) ∧
    tableOneMinPoly {0, 3} = X * (X + 1) ∧
    tableOneMinPoly {1, 2} = (X + 3) * (X + 2) ∧
    tableOneMinPoly {1, 3} = (X + 3) * (X + 1) ∧
    tableOneMinPoly {2, 3} = (X + 2) * (X + 1) ∧
    tableOneMinPoly {0, 1, 2} = X * (X + 3) * (X + 2) ∧
    tableOneMinPoly {0, 1, 3} = X * (X + 3) * (X + 1) ∧
    tableOneMinPoly {0, 2, 3} = X * (X + 2) * (X + 1) ∧
    tableOneMinPoly {1, 2, 3} = (X + 3) * (X + 2) * (X + 1) ∧
    tableOneMinPoly {0, 1, 2, 3} = X * (X + 3) * (X + 2) * (X + 1) := by
  have h0 : Polynomial.X - Polynomial.C (0 : _root_.ZMod 4) = Polynomial.X := by
    rw [map_zero, sub_zero]
  have h1 : Polynomial.X - Polynomial.C (1 : _root_.ZMod 4) = Polynomial.X + 3 := by
    rw [sub_eq_add_neg, ← map_neg]
    have hneg : (-1 : _root_.ZMod 4) = 3 := by decide
    rw [hneg, map_ofNat]
  have h2 : Polynomial.X - Polynomial.C (2 : _root_.ZMod 4) = Polynomial.X + 2 := by
    rw [sub_eq_add_neg, ← map_neg]
    have hneg : (-2 : _root_.ZMod 4) = 2 := by decide
    rw [hneg, map_ofNat]
  have h3 : Polynomial.X - Polynomial.C (3 : _root_.ZMod 4) = Polynomial.X + 1 := by
    rw [sub_eq_add_neg, ← map_neg]
    have hneg : (-3 : _root_.ZMod 4) = 1 := by decide
    rw [hneg, map_one]
  dsimp only
  refine ⟨rfl,
    by rw [tableOneMinPoly, Finset.prod_singleton, h0],
    by rw [tableOneMinPoly, Finset.prod_singleton, h1],
    by rw [tableOneMinPoly, Finset.prod_singleton, h2],
    by rw [tableOneMinPoly, Finset.prod_singleton, h3],
    by rw [tableOneMinPoly, Finset.prod_insert (by decide), Finset.prod_singleton, h0, h1],
    by rw [tableOneMinPoly, Finset.prod_insert (by decide), Finset.prod_singleton, h0, h2],
    by rw [tableOneMinPoly, Finset.prod_insert (by decide), Finset.prod_singleton, h0, h3],
    by rw [tableOneMinPoly, Finset.prod_insert (by decide), Finset.prod_singleton, h1, h2],
    by rw [tableOneMinPoly, Finset.prod_insert (by decide), Finset.prod_singleton, h1, h3],
    by rw [tableOneMinPoly, Finset.prod_insert (by decide), Finset.prod_singleton, h2, h3],
    by rw [tableOneMinPoly, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, h0, h1, h2, mul_assoc],
    by rw [tableOneMinPoly, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, h0, h1, h3, mul_assoc],
    by rw [tableOneMinPoly, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, h0, h2, h3, mul_assoc],
    by rw [tableOneMinPoly, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, h1, h2, h3, mul_assoc],
    by rw [tableOneMinPoly, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, h0, h1, h2, h3, mul_assoc, mul_assoc]⟩

/-- Every subset `T : Finset (ZMod 4)` is the exact zero set in `ZMod 4` of `tableOneMinPoly T`. -/
@[simp, grind =]
theorem polyZeroSetFour_tableOneMinPoly (T : Finset (_root_.ZMod 4)) :
    polyZeroSetFour (tableOneMinPoly T) = (T : Set (_root_.ZMod 4)) := by
  ext x
  simp only [mem_polyZeroSetFour_iff, Finset.mem_coe, tableOneMinPoly, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  constructor
  · intro h0
    by_contra hx
    have hsub : T ⊆ Finset.univ.erase x := by
      intro a ha
      exact Finset.mem_erase.mpr ⟨fun hax ↦ hx (hax ▸ ha), Finset.mem_univ a⟩
    have hprod_ne : ∏ a ∈ Finset.univ.erase x, (x - a) ≠ 0 := by
      fin_cases x <;> decide
    have hmul :
        (∏ a ∈ Finset.univ.erase x \ T, (x - a)) * (∏ a ∈ T, (x - a)) =
          ∏ a ∈ Finset.univ.erase x, (x - a) :=
      Finset.prod_sdiff hsub
    rw [h0, mul_zero] at hmul
    exact hprod_ne hmul.symm
  · intro hx
    exact Finset.prod_eq_zero hx (sub_self x)

/-- Every subset of `_root_.ZMod 4` is an algebraic subset of `_root_.ZMod 4`. -/
theorem isAlgebraicSubsetFour_every_subset (T : Set (_root_.ZMod 4)) : IsAlgebraicSubsetFour T := by
  classical
  refine ⟨{tableOneMinPoly T.toFinset}, ?_⟩
  ext x
  change (∀ f ∈ ({tableOneMinPoly T.toFinset} : Set (Polynomial (_root_.ZMod 4))), f.eval x = 0) ↔
    x ∈ T
  rw [Set.forall_mem_singleton, ← mem_polyZeroSetFour_iff, polyZeroSetFour_tableOneMinPoly,
    Finset.mem_coe, Set.mem_toFinset]

/-- Over `_root_.ZMod 4`, the quadratic family `a X^2 + b X + c` constrained by `a + b = 0` and
`2 * b = 0` (Table 1, Column 2, rows 12–15) evaluates identically to the constant `c` at every
`x : _root_.ZMod 4`. -/
theorem eval_quadratic_zmod_four_eq_const_of_constraints {a b c : _root_.ZMod 4}
    (hab : a + b = 0) (h2b : 2 * b = 0) (x : _root_.ZMod 4) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c).eval x = c := by
  have ha : a = -b := add_eq_zero_iff_eq_neg.mp hab
  subst ha
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]
  have hlin : ∀ b' x' : _root_.ZMod 4, 2 * b' = 0 → -b' * x' ^ 2 + b' * x' = 0 := by decide
  rw [hlin b x h2b, zero_add]

/-- Sharpness of degree `3` for `3`-element subsets in Table 1: no polynomial `f` over `ZMod 4`
with `f.natDegree ≤ 2` has a zero set in `_root_.ZMod 4` of cardinality `3`. -/
theorem card_polyZeroSetFour_ne_three_of_natDegree_le_two {f : Polynomial (_root_.ZMod 4)}
    (hf : f.natDegree ≤ 2) :
    (Finset.univ.filter fun x : _root_.ZMod 4 ↦ f.eval x = 0).card ≠ 3 := by
  have heval : ∀ x : _root_.ZMod 4, f.eval x = f.coeff 0 + f.coeff 1 * x + f.coeff 2 * x ^ 2 := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf) x]
    simp [Finset.sum_range_succ]
  have hdiff : f.eval 3 + f.eval 2 - f.eval 1 - f.eval 0 = 0 := by
    simp only [heval]
    have h4 : ((4 : ℕ) : _root_.ZMod 4) = 0 := by decide
    have h12 : ((12 : ℕ) : _root_.ZMod 4) = 0 := by decide
    calc
      (f.coeff 0 + f.coeff 1 * 3 + f.coeff 2 * 3 ^ 2) +
          (f.coeff 0 + f.coeff 1 * 2 + f.coeff 2 * 2 ^ 2) -
          (f.coeff 0 + f.coeff 1 * 1 + f.coeff 2 * 1 ^ 2) -
          (f.coeff 0 + f.coeff 1 * 0 + f.coeff 2 * 0 ^ 2)
        = f.coeff 1 * ((4 : ℕ) : _root_.ZMod 4) + f.coeff 2 * ((12 : ℕ) : _root_.ZMod 4) := by
          push_cast
          ring
      _ = 0 := by rw [h4, h12, mul_zero, mul_zero, add_zero]
  intro hcard
  let S : Finset (_root_.ZMod 4) := Finset.univ.filter fun x : _root_.ZMod 4 ↦ f.eval x = 0
  have hcomp : (Finset.univ \ S).card = 1 := by
    have hsub : S ⊆ Finset.univ := Finset.filter_subset _ _
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard]
    decide
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcomp
  have hy_mem : y ∈ Finset.univ \ S := hy ▸ Finset.mem_singleton_self y
  have hy_nz : f.eval y ≠ 0 := by
    simpa [S, Finset.mem_sdiff] using hy_mem
  have hall_other : ∀ x : _root_.ZMod 4, x ≠ y → f.eval x = 0 := by
    intro x hxy
    by_contra hxz
    have hx_mem : x ∈ Finset.univ \ S := by
      simp [S, hxz]
    rw [hy, Finset.mem_singleton] at hx_mem
    exact hxy hx_mem
  have hy_cases : ∀ z : _root_.ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases hy_cases y with rfl | rfl | rfl | rfl
  · have h1 := hall_other 1 (by decide)
    have h2 := hall_other 2 (by decide)
    have h3 := hall_other 3 (by decide)
    rw [h1, h2, h3] at hdiff
    simp only [add_zero, sub_zero, zero_sub, neg_eq_zero] at hdiff
    exact hy_nz hdiff
  · have h0 := hall_other 0 (by decide)
    have h2 := hall_other 2 (by decide)
    have h3 := hall_other 3 (by decide)
    rw [h0, h2, h3] at hdiff
    simp only [add_zero, sub_zero, zero_sub, neg_eq_zero] at hdiff
    exact hy_nz hdiff
  · have h0 := hall_other 0 (by decide)
    have h1 := hall_other 1 (by decide)
    have h3 := hall_other 3 (by decide)
    rw [h0, h1, h3] at hdiff
    simp only [zero_add, sub_zero] at hdiff
    exact hy_nz hdiff
  · have h0 := hall_other 0 (by decide)
    have h1 := hall_other 1 (by decide)
    have h2 := hall_other 2 (by decide)
    rw [h0, h1, h2] at hdiff
    simp only [add_zero, sub_zero] at hdiff
    exact hy_nz hdiff

/-! ### Column 2 of Table 1 and Minimal-Degree Sharpness -/

/-- Row 1 of Table 1, Column 2: every nonzero constant polynomial
`Polynomial.C c` (`c ∈ (ℤ/4ℤ) \ {0}`) has empty zero set in `_root_.ZMod 4`. -/
theorem tableOne_column_two_empty {c : _root_.ZMod 4} (hc : c ≠ 0) :
    polyZeroSetFour (Polynomial.C c) = ∅ := by
  ext x
  simp [hc]

/-- Row 16 of Table 1, Column 2: the zero polynomial (`a = 0, b = 0` in
`a * X + b`) cuts out all of `_root_.ZMod 4`. -/
@[simp]
theorem polyZeroSetFour_zero :
    polyZeroSetFour (0 : Polynomial (_root_.ZMod 4)) = Set.univ := by
  ext x
  simp

private theorem zmod_four_cases :
    ∀ z : _root_.ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by
  decide

/-- Non-monic degree-`1` defining polynomial `2 * X` cutting out `{0, 2}` over `_root_.ZMod 4`. -/
theorem polyZeroSetFour_two_mul_X :
    polyZeroSetFour ((2 : Polynomial (_root_.ZMod 4)) * Polynomial.X) = {0, 2} := by
  ext x
  simp only [mem_polyZeroSetFour_iff, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases zmod_four_cases x with rfl | rfl | rfl | rfl <;> decide

/-- Non-monic degree-`1` defining polynomial `2 * X + 2` cutting out `{1, 3}` over
`_root_.ZMod 4`. -/
theorem polyZeroSetFour_two_mul_X_add_two :
    polyZeroSetFour ((2 : Polynomial (_root_.ZMod 4)) * Polynomial.X + 2) = {1, 3} := by
  ext x
  simp only [mem_polyZeroSetFour_iff, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases zmod_four_cases x with rfl | rfl | rfl | rfl <;> decide

private theorem isUnit_zmod_four_iff {a : _root_.ZMod 4} :
    IsUnit a ↔ a = 1 ∨ a = 3 := by
  rcases zmod_four_cases a with rfl | rfl | rfl | rfl
  · refine ⟨fun ⟨u, hu⟩ ↦ ?_, by decide⟩
    have h0 : (u : _root_.ZMod 4) * 0 = 0 := mul_zero _
    have h1 : (1 : _root_.ZMod 4) = 0 := by
      calc (1 : _root_.ZMod 4) = (u⁻¹ : (_root_.ZMod 4)ˣ) * (u : _root_.ZMod 4) :=
            (Units.inv_mul u).symm
        _ = (u⁻¹ : (_root_.ZMod 4)ˣ) * 0 := by rw [hu]
        _ = 0 := mul_zero _
    exact absurd h1 (by decide)
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ isUnit_one⟩
  · refine ⟨fun ⟨u, hu⟩ ↦ ?_, by decide⟩
    have h4 : (2 : _root_.ZMod 4) * 2 = 0 := by decide
    have h0 : (u : _root_.ZMod 4) * 2 = 0 := by rw [hu, h4]
    have h2 : (2 : _root_.ZMod 4) = 0 := by
      calc (2 : _root_.ZMod 4) = (u⁻¹ : (_root_.ZMod 4)ˣ) * ((u : _root_.ZMod 4) * 2) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = 0 := by rw [h0, mul_zero]
    exact absurd h2 (by decide)
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨⟨3, 3, by decide, by decide⟩, rfl⟩⟩

/-- Rows 2–5 of Table 1, Column 2: when `IsUnit a`, the linear polynomials
`a * X` and `a * X + b` (under `a + b = 0`, `2 * a + b = 0`, `3 * a + b = 0`) cut out the
singletons `{0}`, `{1}`, `{2}`, `{3}` respectively; when `a = 2`, they cut out the two-element
subsets `{0, 2}` or `{1, 3}`. -/
theorem tableOne_column_two_singletons (a b : _root_.ZMod 4) :
    (IsUnit a →
      polyZeroSetFour (Polynomial.C a * Polynomial.X) = {0} ∧
      (a + b = 0 → polyZeroSetFour (Polynomial.C a * Polynomial.X + Polynomial.C b) = {1}) ∧
      (2 * a + b = 0 → polyZeroSetFour (Polynomial.C a * Polynomial.X + Polynomial.C b) = {2}) ∧
      (3 * a + b = 0 →
        polyZeroSetFour (Polynomial.C a * Polynomial.X + Polynomial.C b) = {3})) ∧
    (polyZeroSetFour (Polynomial.C 2 * Polynomial.X) = {0, 2} ∧
      (2 + b = 0 → polyZeroSetFour (Polynomial.C 2 * Polynomial.X + Polynomial.C b) = {1, 3}) ∧
      (2 * 2 + b = 0 →
        polyZeroSetFour (Polynomial.C 2 * Polynomial.X + Polynomial.C b) = {0, 2}) ∧
      (3 * 2 + b = 0 →
        polyZeroSetFour (Polynomial.C 2 * Polynomial.X + Polynomial.C b) = {1, 3})) := by
  refine ⟨fun ha ↦ ?_, ?_⟩
  · rw [isUnit_zmod_four_iff] at ha
    refine ⟨?_, fun hab ↦ ?_, fun h2ab ↦ ?_, fun h3ab ↦ ?_⟩
    · ext x
      simp only [mem_polyZeroSetFour_iff, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Set.mem_singleton_iff]
      rcases zmod_four_cases a with rfl | rfl | rfl | rfl <;>
        rcases zmod_four_cases x with rfl | rfl | rfl | rfl <;> revert ha <;> decide
    · ext x
      simp only [mem_polyZeroSetFour_iff, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Set.mem_singleton_iff]
      rcases zmod_four_cases a with rfl | rfl | rfl | rfl <;>
        rcases zmod_four_cases b with rfl | rfl | rfl | rfl <;>
        rcases zmod_four_cases x with rfl | rfl | rfl | rfl <;> revert ha hab <;> decide
    · ext x
      simp only [mem_polyZeroSetFour_iff, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Set.mem_singleton_iff]
      rcases zmod_four_cases a with rfl | rfl | rfl | rfl <;>
        rcases zmod_four_cases b with rfl | rfl | rfl | rfl <;>
        rcases zmod_four_cases x with rfl | rfl | rfl | rfl <;> revert ha h2ab <;> decide
    · ext x
      simp only [mem_polyZeroSetFour_iff, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Set.mem_singleton_iff]
      rcases zmod_four_cases a with rfl | rfl | rfl | rfl <;>
        rcases zmod_four_cases b with rfl | rfl | rfl | rfl <;>
        rcases zmod_four_cases x with rfl | rfl | rfl | rfl <;> revert ha h3ab <;> decide
  · refine ⟨?_, fun h2b ↦ ?_, fun h4b ↦ ?_, fun h6b ↦ ?_⟩
    · ext x
      simp only [mem_polyZeroSetFour_iff, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases zmod_four_cases x with rfl | rfl | rfl | rfl <;> decide
    · ext x
      simp only [mem_polyZeroSetFour_iff, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases zmod_four_cases b with rfl | rfl | rfl | rfl <;>
        rcases zmod_four_cases x with rfl | rfl | rfl | rfl <;> revert h2b <;> decide
    · ext x
      simp only [mem_polyZeroSetFour_iff, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases zmod_four_cases b with rfl | rfl | rfl | rfl <;>
        rcases zmod_four_cases x with rfl | rfl | rfl | rfl <;> revert h4b <;> decide
    · ext x
      simp only [mem_polyZeroSetFour_iff, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases zmod_four_cases b with rfl | rfl | rfl | rfl <;>
        rcases zmod_four_cases x with rfl | rfl | rfl | rfl <;> revert h6b <;> decide

private theorem quad_polyZeroSetFour_of_unit {a b c r s : _root_.ZMod 4}
    {P : _root_.ZMod 4 → _root_.ZMod 4 → _root_.ZMod 4 → Prop}
    (ha : IsUnit a) (hP : P a b c)
    (hcheck : ∀ a b c x : _root_.ZMod 4, (a = 1 ∨ a = 3) → P a b c →
      (a * x ^ 2 + b * x + c = 0 ↔ x = r ∨ x = s)) :
    polyZeroSetFour (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c) = {r, s} := by
  rw [isUnit_zmod_four_iff] at ha
  ext x
  simp only [mem_polyZeroSetFour_iff, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact hcheck a b c x ha hP

/-- Rows 6–9 and 11 of Table 1, Column 2: for `a, b, c : _root_.ZMod 4` with
`IsUnit a`, the five quadratic families cut out `{0, 1}`, `{0, 2}`, `{0, 3}`, `{1, 2}`, and
`{2, 3}` respectively; for `(a, b, c) = (2, 2, 0)`, row 6 yields `Set.univ`. -/
theorem tableOne_column_two_pairs_unit (a b c : _root_.ZMod 4) :
    (IsUnit a →
      (a + b = 0 ∧ c = 0 →
        polyZeroSetFour (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
          Polynomial.C c) = {0, 1}) ∧
      (2 * b = 0 ∧ c = 0 →
        polyZeroSetFour (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
          Polynomial.C c) = {0, 2}) ∧
      (a + 3 * b = 0 ∧ c = 0 →
        polyZeroSetFour (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
          Polynomial.C c) = {0, 3}) ∧
      (a - b = 0 ∧ 2 * a + c = 0 →
        polyZeroSetFour (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
          Polynomial.C c) = {1, 2}) ∧
      (a + b = 0 ∧ 2 * b + c = 0 →
        polyZeroSetFour (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
          Polynomial.C c) = {2, 3})) ∧
    (polyZeroSetFour (Polynomial.C (2 : _root_.ZMod 4) * Polynomial.X ^ 2 +
      Polynomial.C 2 * Polynomial.X + Polynomial.C 0) = Set.univ) := by
  refine ⟨fun ha ↦
    ⟨fun hP ↦ quad_polyZeroSetFour_of_unit (P := fun a b c ↦ a + b = 0 ∧ c = 0)
        ha hP (by decide),
      fun hP ↦ quad_polyZeroSetFour_of_unit (P := fun _ b c ↦ 2 * b = 0 ∧ c = 0)
        ha hP (by decide),
      fun hP ↦ quad_polyZeroSetFour_of_unit (P := fun a b c ↦ a + 3 * b = 0 ∧ c = 0)
        ha hP (by decide),
      fun hP ↦ quad_polyZeroSetFour_of_unit (P := fun a b c ↦ a - b = 0 ∧ 2 * a + c = 0)
        ha hP (by decide),
      fun hP ↦ quad_polyZeroSetFour_of_unit (P := fun a b c ↦ a + b = 0 ∧ 2 * b + c = 0)
        ha hP (by decide)⟩, ?_⟩
  ext x
  simp only [mem_polyZeroSetFour_iff, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Set.mem_univ, iff_true]
  rcases zmod_four_cases x with rfl | rfl | rfl | rfl <;> decide

/-- Row 10 (`{1, 3}`) of Table 1, Column 2 counterexample:
`X ^ 2 + 1` (`a = 1, b = 0, c = 1`) satisfies Column 2's constraints `2 * b = 0` and
`2 * a + 2 * c = 0`, yet `polyZeroSetFour (X ^ 2 + 1) = ∅ ≠ {1, 3}`. -/
theorem tableOne_row_ten_col_two_counterexample :
    let a : _root_.ZMod 4 := 1
    let b : _root_.ZMod 4 := 0
    let c : _root_.ZMod 4 := 1
    2 * b = 0 ∧ 2 * a + 2 * c = 0 ∧
      Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c =
        Polynomial.X ^ 2 + 1 ∧
      polyZeroSetFour (Polynomial.X ^ 2 + 1) = ∅ ∧
      polyZeroSetFour (Polynomial.X ^ 2 + 1) ≠ ({1, 3} : Set (_root_.ZMod 4)) := by
  dsimp only
  have hzero : polyZeroSetFour (Polynomial.X ^ 2 + 1) = ∅ := by
    ext x
    simp only [mem_polyZeroSetFour_iff, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Set.mem_empty_iff_false, iff_false]
    rcases zmod_four_cases x with rfl | rfl | rfl | rfl <;> decide
  refine ⟨by decide, by decide, by simp, hzero, ?_⟩
  rw [hzero]
  intro hemp
  have h1 : (1 : _root_.ZMod 4) ∈ (∅ : Set (_root_.ZMod 4)) := by
    rw [hemp]
    simp
  exact h1

/-- Sharp repair of Row 10 (`{1, 3}`) of Table 1, Column 2: replacing
`2 * a + 2 * c = 0` with `a + b + c = 0` (together with `2 * b = 0` and `IsUnit a`) yields
exact zero set `{1, 3}`. -/
theorem tableOne_row_ten_col_two_sharp {a b c : _root_.ZMod 4}
    (ha : IsUnit a) (h2b : 2 * b = 0) (habc : a + b + c = 0) :
    polyZeroSetFour (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c) = {1, 3} :=
  quad_polyZeroSetFour_of_unit (P := fun a b c ↦ 2 * b = 0 ∧ a + b + c = 0)
    ha ⟨h2b, habc⟩ (by decide)

private theorem not_forall_eval_eq_zero_of_monic_le_three {f : Polynomial (_root_.ZMod 4)}
    (hf : f.Monic) (hdeg : f.natDegree ≤ 3) :
    ¬ ∀ x : _root_.ZMod 4, f.eval x = 0 := by
  have heval : ∀ x : _root_.ZMod 4,
      f.eval x = f.coeff 0 + f.coeff 1 * x + f.coeff 2 * x ^ 2 + f.coeff 3 * x ^ 3 := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) x]
    simp [Finset.sum_range_succ, add_assoc]
  intro hall
  have h0 : f.coeff 0 = 0 := by
    simpa [heval 0] using hall 0
  have h1 : f.coeff 1 + f.coeff 2 + f.coeff 3 = 0 := by
    have := hall 1
    simp only [heval 1, h0, zero_add, mul_one, one_pow] at this
    exact this
  have h2 : 2 * f.coeff 1 = 0 := by
    have := hall 2
    simp only [heval 2, h0, zero_add] at this
    have h4 : ((2 : _root_.ZMod 4) ^ 2) = 0 := by decide
    have h8 : ((2 : _root_.ZMod 4) ^ 3) = 0 := by decide
    rw [h4, h8, mul_zero, mul_zero, add_zero, add_zero, mul_comm] at this
    exact this
  have h3 : 3 * f.coeff 1 + f.coeff 2 + 3 * f.coeff 3 = 0 := by
    have := hall 3
    simp only [heval 3, h0, zero_add] at this
    have h9 : ((3 : _root_.ZMod 4) ^ 2) = 1 := by decide
    have h27 : ((3 : _root_.ZMod 4) ^ 3) = 3 := by decide
    rw [h9, h27, mul_one] at this
    simpa [mul_comm, add_assoc] using this
  have hlead : f.coeff f.natDegree = 1 := hf.leadingCoeff
  have hd_cases : f.natDegree = 0 ∨ f.natDegree = 1 ∨ f.natDegree = 2 ∨ f.natDegree = 3 := by
    omega
  rcases hd_cases with hd | hd | hd | hd
  · rw [hd, h0] at hlead
    exact absurd hlead (by decide)
  · have hc2 : f.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hc3 : f.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hd] at hlead
    rw [hlead, hc2, hc3] at h1
    exact absurd h1 (by decide)
  · have hc3 : f.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hd] at hlead
    rw [hlead, hc3, add_zero] at h1
    rcases zmod_four_cases (f.coeff 1) with hc1 | hc1 | hc1 | hc1 <;>
      rw [hc1] at h1 h2 <;> revert h1 h2 <;> decide
  · rw [hd] at hlead
    rw [hlead] at h1 h3
    rcases zmod_four_cases (f.coeff 1) with hc1 | hc1 | hc1 | hc1 <;>
      rcases zmod_four_cases (f.coeff 2) with hc2 | hc2 | hc2 | hc2 <;>
      rw [hc1] at h1 h2 h3 <;> rw [hc2] at h1 h3 <;> revert h1 h2 h3 <;> decide

/-- Minimal-degree optimality of Column 4 (`tableOneMinPoly T`) among all monic defining
polynomials over `_root_.ZMod 4`: for every `T : Finset (_root_.ZMod 4)` and every monic
`f : Polynomial (_root_.ZMod 4)` with `polyZeroSetFour f = (T : Set (_root_.ZMod 4))`,
`T.card ≤ f.natDegree`. -/
theorem tableOne_monic_minimal_degree (T : Finset (_root_.ZMod 4))
    {f : Polynomial (_root_.ZMod 4)} (hf : f.Monic)
    (hzero : polyZeroSetFour f = (T : Set (_root_.ZMod 4))) :
    T.card ≤ f.natDegree := by
  have hcard_le : T.card ≤ 4 := le_trans (Finset.card_le_univ T) (by decide)
  have hcard_cases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3 ∨ T.card = 4 := by
    omega
  rcases hcard_cases with hc | hc | hc | hc | hc
  · omega
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
    have hfa : f.eval a = 0 := by
      have hmem : a ∈ polyZeroSetFour f := by
        rw [hzero, ha]
        simp
      exact hmem
    by_contra hlt
    have hd0 : f.natDegree = 0 := by omega
    have hlead : f.coeff 0 = 1 := by
      have := hf.leadingCoeff
      rwa [Polynomial.leadingCoeff, hd0] at this
    have heval0 : f.eval a = f.coeff 0 := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_of_eq hd0)) a]
      simp
    rw [heval0, hlead] at hfa
    exact absurd hfa (by decide)
  · by_contra hlt
    have hdeg : f.natDegree ≤ 1 := by omega
    have heval : ∀ x : _root_.ZMod 4, f.eval x = f.coeff 0 + f.coeff 1 * x := by
      intro x
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) x]
      simp [Finset.sum_range_succ]
    have hd_cases : f.natDegree = 0 ∨ f.natDegree = 1 := by omega
    have hlead : f.coeff f.natDegree = 1 := hf.leadingCoeff
    rcases hd_cases with hd | hd
    · rw [hd] at hlead
      have hall_ne : ∀ x : _root_.ZMod 4, x ∉ T := by
        intro x hx
        have hmem : x ∈ polyZeroSetFour f := by
          rw [hzero]
          exact hx
        rw [mem_polyZeroSetFour_iff, heval x, hlead] at hmem
        have hc1 : f.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hc1, zero_mul, add_zero] at hmem
        exact absurd hmem (by decide)
      have hemp : T = ∅ := Finset.eq_empty_of_forall_notMem hall_ne
      rw [hemp, Finset.card_empty] at hc
      omega
    · rw [hd] at hlead
      have huniq : ∀ x y : _root_.ZMod 4, x ∈ T → y ∈ T → x = y := by
        intro x y hx hy
        have hfx : f.eval x = 0 := by
          have : x ∈ polyZeroSetFour f := by rw [hzero]; exact hx
          exact this
        have hfy : f.eval y = 0 := by
          have : y ∈ polyZeroSetFour f := by rw [hzero]; exact hy
          exact this
        rw [heval x, hlead, one_mul] at hfx
        rw [heval y, hlead, one_mul] at hfy
        exact add_left_cancel (hfx.trans hfy.symm)
      have hle1 : T.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ huniq x y hx hy
      omega
  · by_contra hlt
    have hdeg : f.natDegree ≤ 2 := by omega
    have hfilter : (Finset.univ.filter fun x : _root_.ZMod 4 ↦ f.eval x = 0) = T := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change x ∈ polyZeroSetFour f ↔ x ∈ (T : Set (_root_.ZMod 4))
      rw [hzero]
    have hne3 := card_polyZeroSetFour_ne_three_of_natDegree_le_two hdeg
    rw [hfilter] at hne3
    exact hne3 hc
  · by_contra hlt
    have hdeg : f.natDegree ≤ 3 := by omega
    have huniv : T = Finset.univ := Finset.eq_univ_of_card T (by simpa using hc)
    have hall : ∀ x : _root_.ZMod 4, f.eval x = 0 := by
      intro x
      change x ∈ polyZeroSetFour f
      rw [hzero, huniv]
      simp
    exact not_forall_eval_eq_zero_of_monic_le_three hf hdeg hall

/-- The minimum `natDegree` among all (not necessarily monic) polynomials over `_root_.ZMod 4`
cutting out `T : Finset (_root_.ZMod 4)`. -/
def tableOneMinDeg (T : Finset (_root_.ZMod 4)) : ℕ :=
  if T = ∅ ∨ T = {0, 1, 2, 3} then 0
  else if T = {0} ∨ T = {1} ∨ T = {2} ∨ T = {3} ∨ T = {0, 2} ∨ T = {1, 3} then 1
  else if T = {0, 1} ∨ T = {0, 3} ∨ T = {1, 2} ∨ T = {2, 3} then 2
  else 3

theorem tableOneMinDeg_def (T : Finset (_root_.ZMod 4)) :
    tableOneMinDeg T =
      if T = ∅ ∨ T = {0, 1, 2, 3} then 0
      else if T = {0} ∨ T = {1} ∨ T = {2} ∨ T = {3} ∨ T = {0, 2} ∨ T = {1, 3} then 1
      else if T = {0, 1} ∨ T = {0, 3} ∨ T = {1, 2} ∨ T = {2, 3} then 2
      else 3 :=
  rfl

private def canonicalFinsetFour (b0 b1 b2 b3 : Bool) : Finset (_root_.ZMod 4) :=
  (if b0 then {0} else ∅) ∪ (if b1 then {1} else ∅) ∪
    (if b2 then {2} else ∅) ∪ (if b3 then {3} else ∅)

private theorem finset_zmod_four_cases (T : Finset (_root_.ZMod 4)) :
    T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {2} ∨ T = {3} ∨
    T = {0, 1} ∨ T = {0, 2} ∨ T = {0, 3} ∨ T = {1, 2} ∨ T = {1, 3} ∨ T = {2, 3} ∨
    T = {0, 1, 2} ∨ T = {0, 1, 3} ∨ T = {0, 2, 3} ∨ T = {1, 2, 3} ∨ T = {0, 1, 2, 3} := by
  classical
  cases h0 : decide ((0 : _root_.ZMod 4) ∈ T) <;>
    cases h1 : decide ((1 : _root_.ZMod 4) ∈ T) <;>
    cases h2 : decide ((2 : _root_.ZMod 4) ∈ T) <;>
    cases h3 : decide ((3 : _root_.ZMod 4) ∈ T) <;>
    · have hT : T = canonicalFinsetFour
          (decide ((0 : _root_.ZMod 4) ∈ T)) (decide ((1 : _root_.ZMod 4) ∈ T))
          (decide ((2 : _root_.ZMod 4) ∈ T)) (decide ((3 : _root_.ZMod 4) ∈ T)) := by
        ext x
        simp only [canonicalFinsetFour, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte,
          Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty]
        rcases zmod_four_cases x with rfl | rfl | rfl | rfl <;>
          simp_all only [decide_eq_true_eq, decide_eq_false_iff_not, true_or, or_true, false_or,
            or_false] <;>
          decide
      rw [hT, h0, h1, h2, h3]
      decide

private theorem one_le_natDegree_of_ne_empty_univ {T : Finset (_root_.ZMod 4)}
    (hne0 : T ≠ ∅) (hne4 : T ≠ {0, 1, 2, 3}) {f : Polynomial (_root_.ZMod 4)}
    (hzero : polyZeroSetFour f = (T : Set (_root_.ZMod 4))) :
    1 ≤ f.natDegree := by
  by_contra hlt
  have hdeg : f.natDegree = 0 := by omega
  have heval : ∀ x : _root_.ZMod 4, f.eval x = f.coeff 0 := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_of_eq hdeg)) x]
    simp
  by_cases hc0 : f.coeff 0 = 0
  · apply hne4
    ext x
    constructor
    · intro _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases zmod_four_cases x with rfl | rfl | rfl | rfl <;> decide
    · intro _
      have hmem : x ∈ polyZeroSetFour f := by
        rw [mem_polyZeroSetFour_iff, heval x, hc0]
      rwa [hzero] at hmem
  · apply hne0
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    have hmem : x ∈ polyZeroSetFour f := by
      rw [hzero]
      exact hx
    rw [mem_polyZeroSetFour_iff, heval x] at hmem
    exact hc0 hmem

private theorem linear_polyZeroSetFour_ne_adjacent_pairs (a b : _root_.ZMod 4) :
    polyZeroSetFour (Polynomial.C a * Polynomial.X + Polynomial.C b) ≠
      ({0, 1} : Set (_root_.ZMod 4)) ∧
    polyZeroSetFour (Polynomial.C a * Polynomial.X + Polynomial.C b) ≠
      ({0, 3} : Set (_root_.ZMod 4)) ∧
    polyZeroSetFour (Polynomial.C a * Polynomial.X + Polynomial.C b) ≠
      ({1, 2} : Set (_root_.ZMod 4)) ∧
    polyZeroSetFour (Polynomial.C a * Polynomial.X + Polynomial.C b) ≠
      ({2, 3} : Set (_root_.ZMod 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · intro h
      have h0 := Set.ext_iff.mp h 0
      have h1 := Set.ext_iff.mp h 1
      have h2 := Set.ext_iff.mp h 2
      have h3 := Set.ext_iff.mp h 3
      simp only [mem_polyZeroSetFour_iff, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Set.mem_insert_iff, Set.mem_singleton_iff]
        at h0 h1 h2 h3
      rcases zmod_four_cases a with rfl | rfl | rfl | rfl <;>
        rcases zmod_four_cases b with rfl | rfl | rfl | rfl <;>
        revert h0 h1 h2 h3 <;> decide

private theorem two_le_natDegree_of_adjacent_pair {T : Finset (_root_.ZMod 4)}
    (hT : T = {0, 1} ∨ T = {0, 3} ∨ T = {1, 2} ∨ T = {2, 3}) {f : Polynomial (_root_.ZMod 4)}
    (hzero : polyZeroSetFour f = (T : Set (_root_.ZMod 4))) :
    2 ≤ f.natDegree := by
  by_contra hlt
  have hdeg : f.natDegree ≤ 1 := by omega
  have hf_eq : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · have hc : f.coeff (n + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hc]
  rw [hf_eq] at hzero
  obtain ⟨h01, h03, h12, h23⟩ := linear_polyZeroSetFour_ne_adjacent_pairs (f.coeff 1) (f.coeff 0)
  rcases hT with rfl | rfl | rfl | rfl
  · exact h01 (by simpa using hzero)
  · exact h03 (by simpa using hzero)
  · exact h12 (by simpa using hzero)
  · exact h23 (by simpa using hzero)

private theorem three_le_natDegree_of_card_three {T : Finset (_root_.ZMod 4)} (hcard : T.card = 3)
    {f : Polynomial (_root_.ZMod 4)} (hzero : polyZeroSetFour f = (T : Set (_root_.ZMod 4))) :
    3 ≤ f.natDegree := by
  by_contra hlt
  have hdeg : f.natDegree ≤ 2 := by omega
  have hfilter : (Finset.univ.filter fun x : _root_.ZMod 4 ↦ f.eval x = 0) = T := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change x ∈ polyZeroSetFour f ↔ x ∈ (T : Set (_root_.ZMod 4))
    rw [hzero]
  have hne3 := card_polyZeroSetFour_ne_three_of_natDegree_le_two hdeg
  rw [hfilter] at hne3
  exact hne3 hcard

/-- Complete minimal-degree classification among all (not necessarily monic) defining polynomials
over `_root_.ZMod 4` across all `16` subsets of `_root_.ZMod 4`: exact minimum values (`0` for
`∅` and `univ`; `1` for `{0}`, `{1}`, `{2}`, `{3}`, `{0, 2}`, `{1, 3}`; `2` for `{0, 1}`,
`{0, 3}`, `{1, 2}`, `{2, 3}`; `3` for all four `3`-element subsets), achievability, and
universal lower bound. -/
theorem tableOne_general_minimal_degree :
    (tableOneMinDeg ∅ = 0 ∧
      tableOneMinDeg {0} = 1 ∧
      tableOneMinDeg {1} = 1 ∧
      tableOneMinDeg {2} = 1 ∧
      tableOneMinDeg {3} = 1 ∧
      tableOneMinDeg {0, 1} = 2 ∧
      tableOneMinDeg {0, 2} = 1 ∧
      tableOneMinDeg {0, 3} = 2 ∧
      tableOneMinDeg {1, 2} = 2 ∧
      tableOneMinDeg {1, 3} = 1 ∧
      tableOneMinDeg {2, 3} = 2 ∧
      tableOneMinDeg {0, 1, 2} = 3 ∧
      tableOneMinDeg {0, 1, 3} = 3 ∧
      tableOneMinDeg {0, 2, 3} = 3 ∧
      tableOneMinDeg {1, 2, 3} = 3 ∧
      tableOneMinDeg {0, 1, 2, 3} = 0) ∧
    (∀ T : Finset (_root_.ZMod 4),
      (∃ f : Polynomial (_root_.ZMod 4),
        polyZeroSetFour f = (T : Set (_root_.ZMod 4)) ∧
          f.natDegree = tableOneMinDeg T) ∧
      (∀ f : Polynomial (_root_.ZMod 4),
        polyZeroSetFour f = (T : Set (_root_.ZMod 4)) →
          tableOneMinDeg T ≤ f.natDegree)) := by
  have hvals :
      tableOneMinDeg ∅ = 0 ∧
      tableOneMinDeg {0} = 1 ∧
      tableOneMinDeg {1} = 1 ∧
      tableOneMinDeg {2} = 1 ∧
      tableOneMinDeg {3} = 1 ∧
      tableOneMinDeg {0, 1} = 2 ∧
      tableOneMinDeg {0, 2} = 1 ∧
      tableOneMinDeg {0, 3} = 2 ∧
      tableOneMinDeg {1, 2} = 2 ∧
      tableOneMinDeg {1, 3} = 1 ∧
      tableOneMinDeg {2, 3} = 2 ∧
      tableOneMinDeg {0, 1, 2} = 3 ∧
      tableOneMinDeg {0, 1, 3} = 3 ∧
      tableOneMinDeg {0, 2, 3} = 3 ∧
      tableOneMinDeg {1, 2, 3} = 3 ∧
      tableOneMinDeg {0, 1, 2, 3} = 0 := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨hvals, fun T ↦ ⟨?_, ?_⟩⟩
  · rcases finset_zmod_four_cases T with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨1, ?_, by simp [tableOneMinDeg]⟩
      ext x
      simp only [mem_polyZeroSetFour_iff, Polynomial.eval_one, Finset.coe_empty,
        Set.mem_empty_iff_false, iff_false]
      decide
    · exact ⟨tableOneMinPoly {0}, polyZeroSetFour_tableOneMinPoly _,
        by simp only [natDegree_tableOneMinPoly]; decide⟩
    · exact ⟨tableOneMinPoly {1}, polyZeroSetFour_tableOneMinPoly _,
        by simp only [natDegree_tableOneMinPoly]; decide⟩
    · exact ⟨tableOneMinPoly {2}, polyZeroSetFour_tableOneMinPoly _,
        by simp only [natDegree_tableOneMinPoly]; decide⟩
    · exact ⟨tableOneMinPoly {3}, polyZeroSetFour_tableOneMinPoly _,
        by simp only [natDegree_tableOneMinPoly]; decide⟩
    · exact ⟨tableOneMinPoly {0, 1}, polyZeroSetFour_tableOneMinPoly _,
        by simp only [natDegree_tableOneMinPoly]; decide⟩
    · refine ⟨(2 : Polynomial (_root_.ZMod 4)) * Polynomial.X, ?_, ?_⟩
      · simpa using polyZeroSetFour_two_mul_X
      · rw [hvals.2.2.2.2.2.2.1, ← Polynomial.C_ofNat,
          Polynomial.natDegree_C_mul_X _ (by decide)]
    · exact ⟨tableOneMinPoly {0, 3}, polyZeroSetFour_tableOneMinPoly _,
        by simp only [natDegree_tableOneMinPoly]; decide⟩
    · exact ⟨tableOneMinPoly {1, 2}, polyZeroSetFour_tableOneMinPoly _,
        by simp only [natDegree_tableOneMinPoly]; decide⟩
    · refine ⟨(2 : Polynomial (_root_.ZMod 4)) * Polynomial.X + 2, ?_, ?_⟩
      · simpa using polyZeroSetFour_two_mul_X_add_two
      · rw [hvals.2.2.2.2.2.2.2.2.2.1]
        have hd1 : ((2 : Polynomial (_root_.ZMod 4)) * Polynomial.X).natDegree = 1 := by
          rw [← Polynomial.C_ofNat, Polynomial.natDegree_C_mul_X _ (by decide)]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp [hd1]), hd1]
    · exact ⟨tableOneMinPoly {2, 3}, polyZeroSetFour_tableOneMinPoly _,
        by simp only [natDegree_tableOneMinPoly]; decide⟩
    · exact ⟨tableOneMinPoly {0, 1, 2}, polyZeroSetFour_tableOneMinPoly _,
        by simp only [natDegree_tableOneMinPoly]; decide⟩
    · exact ⟨tableOneMinPoly {0, 1, 3}, polyZeroSetFour_tableOneMinPoly _,
        by simp only [natDegree_tableOneMinPoly]; decide⟩
    · exact ⟨tableOneMinPoly {0, 2, 3}, polyZeroSetFour_tableOneMinPoly _,
        by simp only [natDegree_tableOneMinPoly]; decide⟩
    · exact ⟨tableOneMinPoly {1, 2, 3}, polyZeroSetFour_tableOneMinPoly _,
        by simp only [natDegree_tableOneMinPoly]; decide⟩
    · refine ⟨0, ?_, ?_⟩
      · ext x
        simp only [mem_polyZeroSetFour_iff, Polynomial.eval_zero, Finset.mem_coe,
          Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact zmod_four_cases x
      · rw [hvals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        simp
  · intro f hzero
    rcases finset_zmod_four_cases T with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [tableOneMinDeg]
    · rw [hvals.2.1]
      exact one_le_natDegree_of_ne_empty_univ (by decide) (by decide) hzero
    · rw [hvals.2.2.1]
      exact one_le_natDegree_of_ne_empty_univ (by decide) (by decide) hzero
    · rw [hvals.2.2.2.1]
      exact one_le_natDegree_of_ne_empty_univ (by decide) (by decide) hzero
    · rw [hvals.2.2.2.2.1]
      exact one_le_natDegree_of_ne_empty_univ (by decide) (by decide) hzero
    · rw [hvals.2.2.2.2.2.1]
      exact two_le_natDegree_of_adjacent_pair (Or.inl rfl) hzero
    · rw [hvals.2.2.2.2.2.2.1]
      exact one_le_natDegree_of_ne_empty_univ (by decide) (by decide) hzero
    · rw [hvals.2.2.2.2.2.2.2.1]
      exact two_le_natDegree_of_adjacent_pair (Or.inr (Or.inl rfl)) hzero
    · rw [hvals.2.2.2.2.2.2.2.2.1]
      exact two_le_natDegree_of_adjacent_pair (Or.inr (Or.inr (Or.inl rfl))) hzero
    · rw [hvals.2.2.2.2.2.2.2.2.2.1]
      exact one_le_natDegree_of_ne_empty_univ (by decide) (by decide) hzero
    · rw [hvals.2.2.2.2.2.2.2.2.2.2.1]
      exact two_le_natDegree_of_adjacent_pair (Or.inr (Or.inr (Or.inr rfl))) hzero
    · rw [hvals.2.2.2.2.2.2.2.2.2.2.2.1]
      exact three_le_natDegree_of_card_three (by decide) hzero
    · rw [hvals.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact three_le_natDegree_of_card_three (by decide) hzero
    · rw [hvals.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact three_le_natDegree_of_card_three (by decide) hzero
    · rw [hvals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact three_le_natDegree_of_card_three (by decide) hzero
    · simp [tableOneMinDeg]

end ZMod

end Papers.arxiv_2302_01081
