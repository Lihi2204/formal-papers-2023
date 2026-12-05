module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krassimira Vlachkova, "Testing tensor
   product B\'{e}zier surfaces for coincidence: A comprehensive solution", arXiv:2310.18337
   (v1), https://arxiv.org/abs/2310.18337. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18337.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monomial Conversions, Uniqueness, and Curve Irreducibility Criteria

Develops the monomial/Bernstein change-of-basis identities, Vandermonde uniqueness theorems,
and practical polynomial-composition irreducibility criteria built on `Defs.lean` for
`arXiv:2310.18337v1`:

- Curve and TPB monomial coefficients (`curveMonomialCoeff`, `tpbMonomialCoeff`) and their
  exact top/sub-top identification with finite differences (`curveDelta`, `curveDelta1`,
  `tpbRho`, `tpbRho10`, `tpbRho01`).
- Bernstein uniqueness over `[0, 1]` and `[0, 1]²` (`evalCurve_eq_iff`, `evalTPB_eq_iff`,
  `evalCurve_eqOn_univ_iff`, `evalTPB_eqOn_univ_iff`, `monomial_coeffs_unique`).
- Monomial-to-Bernstein conversion (`pow_eq_sum_bernstein`, `monomialToTPB`,
  `evalTPB_monomialToTPB`, `exists_evalTPB_eq_sum_monomial`).
- Curve irreducibility criteria (`isIrreducibleCurve_of_coord_deg_one`,
  `isIrreducibleCurve_of_top_pair_noncollinear`, `isIrreducibleCurve_of_prime_deg`,
  `isIrreducibleCurve_of_coprime_coord_deg`).

## Main declarations

- `Papers.arxiv_2310_18337.curveMonomialCoeff`,
  `Papers.arxiv_2310_18337.tpbMonomialCoeff`.
- `Papers.arxiv_2310_18337.evalCurve_eq_sum_monomial`,
  `Papers.arxiv_2310_18337.evalTPB_eq_sum_monomial`.
- `Papers.arxiv_2310_18337.curveMonomialCoeff_last`,
  `Papers.arxiv_2310_18337.curveMonomialCoeff_pred`,
  `Papers.arxiv_2310_18337.tpbMonomialCoeff_last_last`,
  `Papers.arxiv_2310_18337.tpbMonomialCoeff_pred_last`,
  `Papers.arxiv_2310_18337.tpbMonomialCoeff_last_pred`.
- `Papers.arxiv_2310_18337.evalCurve_eq_iff`, `Papers.arxiv_2310_18337.evalTPB_eq_iff`,
  `Papers.arxiv_2310_18337.monomial_coeffs_unique`.
- `Papers.arxiv_2310_18337.pow_eq_sum_bernstein`, `Papers.arxiv_2310_18337.monomialToTPB`,
  `Papers.arxiv_2310_18337.evalTPB_monomialToTPB`,
  `Papers.arxiv_2310_18337.exists_evalTPB_eq_sum_monomial`.
- `Papers.arxiv_2310_18337.isIrreducibleCurve_of_coord_deg_one`,
  `Papers.arxiv_2310_18337.isIrreducibleCurve_of_top_pair_noncollinear`,
  `Papers.arxiv_2310_18337.isIrreducibleCurve_of_prime_deg`,
  `Papers.arxiv_2310_18337.isIrreducibleCurve_of_coprime_coord_deg`.

## Source correspondence

- Equations `(ee1)` and `(e02)` monomial correspondence (`sec:1`, lines 133–160).
- Irreducibility Definition 2 (`sec:1`, lines 149–153).

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2310_18337

open Finset

section MonomialCoefficients

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Coefficient of `u^k` in `Bezier.evalCurve n c u` (`k : Fin (n + 1)`). -/
noncomputable def curveMonomialCoeff {n : ℕ} (c : Fin (n + 1) → E) (k : Fin (n + 1)) : E :=
  (n.choose k.1 : ℝ) • ∑ i : Fin (n + 1),
    (if i.1 ≤ k.1 then (-1 : ℝ) ^ (k.1 - i.1) * (k.1.choose i.1 : ℝ) else 0) • c i

/-- Definitional unfolding of `curveMonomialCoeff`. -/
lemma curveMonomialCoeff_def {n : ℕ} (c : Fin (n + 1) → E) :
    curveMonomialCoeff c = fun k ↦ (n.choose k.1 : ℝ) • ∑ i : Fin (n + 1),
      (if i.1 ≤ k.1 then (-1 : ℝ) ^ (k.1 - i.1) * (k.1.choose i.1 : ℝ) else 0) • c i := by rfl

/-- Evaluation formula for `curveMonomialCoeff`. -/
@[simp]
lemma curveMonomialCoeff_apply {n : ℕ} (c : Fin (n + 1) → E) (k : Fin (n + 1)) :
    curveMonomialCoeff c k = (n.choose k.1 : ℝ) • ∑ i : Fin (n + 1),
      (if i.1 ≤ k.1 then (-1 : ℝ) ^ (k.1 - i.1) * (k.1.choose i.1 : ℝ) else 0) • c i := by rfl

/-- Monomial coefficient `(p, q)` of a TPB surface `evalTPB ctrl`. -/
noncomputable def tpbMonomialCoeff {n m : ℕ} (ctrl : Fin (n + 1) → Fin (m + 1) → E)
    (k : Fin (n + 1)) (l : Fin (m + 1)) : E :=
  ((n.choose k.1 : ℝ) * (m.choose l.1 : ℝ)) • ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    (if i.1 ≤ k.1 ∧ j.1 ≤ l.1 then
      (-1 : ℝ) ^ ((k.1 - i.1) + (l.1 - j.1)) * (k.1.choose i.1 : ℝ) * (l.1.choose j.1 : ℝ)
    else 0) • ctrl i j

/-- Definitional unfolding of `tpbMonomialCoeff`. -/
lemma tpbMonomialCoeff_def {n m : ℕ} (ctrl : Fin (n + 1) → Fin (m + 1) → E) :
    tpbMonomialCoeff ctrl = fun k l ↦
      ((n.choose k.1 : ℝ) * (m.choose l.1 : ℝ)) • ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        (if i.1 ≤ k.1 ∧ j.1 ≤ l.1 then
          (-1 : ℝ) ^ ((k.1 - i.1) + (l.1 - j.1)) * (k.1.choose i.1 : ℝ) * (l.1.choose j.1 : ℝ)
        else 0) • ctrl i j := by rfl

/-- Evaluation formula for `tpbMonomialCoeff`. -/
@[simp]
lemma tpbMonomialCoeff_apply {n m : ℕ} (ctrl : Fin (n + 1) → Fin (m + 1) → E)
    (k : Fin (n + 1)) (l : Fin (m + 1)) :
    tpbMonomialCoeff ctrl k l =
      ((n.choose k.1 : ℝ) * (m.choose l.1 : ℝ)) • ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        (if i.1 ≤ k.1 ∧ j.1 ≤ l.1 then
          (-1 : ℝ) ^ ((k.1 - i.1) + (l.1 - j.1)) * (k.1.choose i.1 : ℝ) * (l.1.choose j.1 : ℝ)
        else 0) • ctrl i j := by rfl

private lemma bernsteinEval_eq_sum (n : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    Bezier.bernsteinEval n i.1 x = ∑ k : Fin (n + 1),
      (if i.1 ≤ k.1 then
        (n.choose k.1 : ℝ) * (-1 : ℝ) ^ (k.1 - i.1) * (k.1.choose i.1 : ℝ)
      else 0) * x ^ k.1 := by
  have hi : i.1 ≤ n := Nat.lt_succ_iff.mp i.isLt
  rw [Bezier.bernsteinEval_def, sub_eq_add_neg, add_pow, Finset.mul_sum]
  have hterm : ∑ m ∈ range (n - i.1 + 1), (n.choose i.1 : ℝ) * x ^ i.1 *
      ((1 : ℝ) ^ m * (-x) ^ (n - i.1 - m) * ((n - i.1).choose m : ℝ)) =
      ∑ r ∈ range (n - i.1 + 1),
        ((n.choose i.1 : ℝ) * (-1 : ℝ) ^ r * ((n - i.1).choose r : ℝ)) * x ^ (i.1 + r) := by
    rw [← Finset.sum_flip]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n - i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Nat.sub_sub_self hrn, Nat.choose_symm hrn, one_pow, one_mul, neg_eq_neg_one_mul, mul_pow,
      pow_add]
    ring
  rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (if i.1 ≤ k then
      (n.choose k : ℝ) * (-1 : ℝ) ^ (k - i.1) * (k.choose i.1 : ℝ) else 0) * x ^ k)]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.Icc i.1 n)
    (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
    fun k hk hnot ↦ by
      have hk1 : k < i.1 := by
        simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hk hnot
        omega
      simp [hk1.not_ge]]
  refine Finset.sum_bij (fun k _ ↦ k - i.1)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
    (fun r hr ↦ ⟨i.1 + r, Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _,
      by have := Finset.mem_range.mp hr; omega⟩, Nat.add_sub_cancel_left _ _⟩)
    fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨hik, hkn⟩
  have hcomb : (n.choose k : ℝ) * (k.choose i.1 : ℝ) =
      (n.choose i.1 : ℝ) * ((n - i.1).choose (k - i.1) : ℝ) := by
    exact_mod_cast Nat.choose_mul hik (n := n) (k := k)
  simp only [hik, ↓reduceIte, Nat.add_sub_cancel' hik]
  calc ((n.choose k : ℝ) * (-1 : ℝ) ^ (k - i.1) * (k.choose i.1 : ℝ)) * x ^ k
      = ((n.choose k : ℝ) * (k.choose i.1 : ℝ)) * (-1 : ℝ) ^ (k - i.1) * x ^ k := by ring
    _ = ((n.choose i.1 : ℝ) * (-1 : ℝ) ^ (k - i.1) * ((n - i.1).choose (k - i.1) : ℝ)) *
          x ^ k := by rw [hcomb]; ring

/-- Monomial expansion of `Bezier.evalCurve`. -/
lemma evalCurve_eq_sum_monomial {n : ℕ} (c : Fin (n + 1) → E) (t : ℝ) :
    Bezier.evalCurve n c t = ∑ k : Fin (n + 1), (t ^ k.1) • curveMonomialCoeff c k := by
  rw [Bezier.evalCurve_def]
  simp_rw [bernsteinEval_eq_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [curveMonomialCoeff_apply, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hik
  · simp only [smul_smul]; congr 1; ring
  · simp

/-- Top monomial coefficient of `Bezier.evalCurve` equals `curveDelta`. -/
lemma curveMonomialCoeff_last {n : ℕ} (c : Fin (n + 1) → E) :
    curveMonomialCoeff c ⟨n, Nat.lt_succ_self n⟩ = curveDelta c := by
  simp only [curveMonomialCoeff_apply, curveDelta_def, Nat.choose_self, Nat.cast_one, one_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Nat.lt_succ_iff.mp i.isLt, ↓reduceIte]

/-- Sub-top monomial coefficient of `Bezier.evalCurve` (`n ≥ 1`) equals `curveDelta1`. -/
lemma curveMonomialCoeff_pred {n : ℕ} (hn : 1 ≤ n) (c : Fin (n + 1) → E) :
    curveMonomialCoeff c ⟨n - 1, by omega⟩ = curveDelta1 c := by
  simp only [curveMonomialCoeff_apply, curveDelta1_def]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]
  congr 1
  by_cases hi : i.1 ≤ n - 1
  · simp only [hi, ↓reduceIte]
    have hin : i.1 ≤ n := by omega
    have h1 : n.choose (n - 1) = n := by
      rw [← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega,
        Nat.choose_one_right]
    have h2 : (n - 1).choose i.1 * n = n.choose i.1 * (n - i.1) := by
      have h := Nat.choose_mul_succ_eq (n - 1) i.1
      rw [Nat.sub_add_cancel hn] at h
      exact h
    have hmulNat : n.choose (n - 1) * (n - 1).choose i.1 * n = n.choose i.1 * (n - i.1) * n := by
      calc n.choose (n - 1) * (n - 1).choose i.1 * n
          = n.choose (n - 1) * ((n - 1).choose i.1 * n) := mul_assoc _ _ _
        _ = n * (n.choose i.1 * (n - i.1)) := by rw [h1, h2]
        _ = n.choose i.1 * (n - i.1) * n := by ring
    have hmul : (n.choose (n - 1) : ℝ) * ((n - 1).choose i.1 : ℝ) * n =
        (n.choose i.1 : ℝ) * ((n : ℝ) - i.1) * n := by
      rw [← Nat.cast_sub hin]
      exact_mod_cast hmulNat
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hEq : (n.choose (n - 1) : ℝ) * ((n - 1).choose i.1 : ℝ) =
        (n.choose i.1 : ℝ) * ((n : ℝ) - i.1) := by
      apply mul_right_cancel₀ hn0
      linear_combination hmul
    have hpow : (-1 : ℝ) ^ (n - 1 - i.1) = -(-1 : ℝ) ^ (n - i.1) := by
      have hexp : n - i.1 = (n - 1 - i.1) + 1 := by omega
      rw [hexp, pow_succ, mul_neg_one, neg_neg]
    calc (n.choose (n - 1) : ℝ) * ((-1 : ℝ) ^ (n - 1 - i.1) * ((n - 1).choose i.1 : ℝ))
        = (-1 : ℝ) ^ (n - 1 - i.1) *
            ((n.choose (n - 1) : ℝ) * ((n - 1).choose i.1 : ℝ)) := by ring
      _ = (-(-1 : ℝ) ^ (n - i.1)) * ((n.choose i.1 : ℝ) * ((n : ℝ) - i.1)) := by rw [hpow, hEq]
      _ = (-1 : ℝ) ^ (n - i.1) * (n.choose i.1 : ℝ) * ((i.1 : ℝ) - n) := by ring
  · have hin : i.1 = n := by have := i.isLt; omega
    simp [hin, show ¬ n ≤ n - 1 by omega]

/-- Monomial expansion of a TPB surface `evalTPB p u v`. -/
lemma evalTPB_eq_sum_monomial {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) (u v : ℝ) :
    evalTPB p u v = ∑ k : Fin (n + 1), ∑ l : Fin (m + 1),
      (u ^ k.1 * v ^ l.1) • tpbMonomialCoeff p k l := by
  rw [evalTPB_eq_evalCurve, evalCurve_eq_sum_monomial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrow : curveMonomialCoeff (fun i ↦ Bezier.evalCurve m (p i) v) k =
      ∑ l : Fin (m + 1), (v ^ l.1) • tpbMonomialCoeff p k l := by
    calc curveMonomialCoeff (fun i ↦ Bezier.evalCurve m (p i) v) k
        = (n.choose k.1 : ℝ) • ∑ i : Fin (n + 1),
            (if i.1 ≤ k.1 then (-1 : ℝ) ^ (k.1 - i.1) * (k.1.choose i.1 : ℝ) else 0) •
              ∑ l : Fin (m + 1), (v ^ l.1) • ((m.choose l.1 : ℝ) • ∑ j : Fin (m + 1),
                (if j.1 ≤ l.1 then (-1 : ℝ) ^ (l.1 - j.1) * (l.1.choose j.1 : ℝ) else 0) •
                  p i j) := by
          simp only [curveMonomialCoeff_apply, evalCurve_eq_sum_monomial]
      _ = ∑ i : Fin (n + 1), ∑ l : Fin (m + 1), ∑ j : Fin (m + 1),
            (v ^ l.1 * ((n.choose k.1 : ℝ) * (m.choose l.1 : ℝ)) *
              (if i.1 ≤ k.1 ∧ j.1 ≤ l.1 then
                (-1 : ℝ) ^ ((k.1 - i.1) + (l.1 - j.1)) * (k.1.choose i.1 : ℝ) *
                  (l.1.choose j.1 : ℝ)
              else 0)) • p i j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hi : i.1 ≤ k.1 <;> by_cases hj : j.1 ≤ l.1
          · simp only [hi, hj, and_self, ↓reduceIte, smul_smul]
            congr 1; rw [pow_add]; ring
          · simp [hi, hj]
          · simp [hi, hj]
          · simp [hi, hj]
      _ = ∑ l : Fin (m + 1), (v ^ l.1) • tpbMonomialCoeff p k l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [tpbMonomialCoeff_apply]
          simp_rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [smul_smul, mul_assoc]
  rw [hrow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_smul]

/-- Top monomial coefficient `(n, m)` of `evalTPB p` equals `tpbRho p`. -/
lemma tpbMonomialCoeff_last_last {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) :
    tpbMonomialCoeff p ⟨n, Nat.lt_succ_self n⟩ ⟨m, Nat.lt_succ_self m⟩ = tpbRho p := by
  simp only [tpbMonomialCoeff_apply, tpbRho_def, Nat.choose_self, Nat.cast_one, mul_one, one_smul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Nat.lt_succ_iff.mp i.isLt, Nat.lt_succ_iff.mp j.isLt, and_self, ↓reduceIte]

/-- Monomial coefficient `(n - 1, m)` of `evalTPB p` equals `n • tpbRho10 p` (`1 ≤ n`). -/
lemma tpbMonomialCoeff_pred_last {n m : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → Fin (m + 1) → E) :
    tpbMonomialCoeff p ⟨n - 1, by omega⟩ ⟨m, Nat.lt_succ_self m⟩ = (n : ℝ) • tpbRho10 p := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [tpbMonomialCoeff_apply, tpbRho10_def, Nat.choose_self, Nat.cast_one, mul_one,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_smul]
  congr 1
  have hjm : j.1 ≤ m := Nat.lt_succ_iff.mp j.isLt
  by_cases hi : i.1 ≤ n - 1
  · simp only [hi, hjm, and_self, ↓reduceIte]
    have hin : i.1 ≤ n := by omega
    have h1 : n.choose (n - 1) = n := by
      rw [← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega,
        Nat.choose_one_right]
    have h2 : (n - 1).choose i.1 * n = n.choose i.1 * (n - i.1) := by
      have h := Nat.choose_mul_succ_eq (n - 1) i.1
      rw [Nat.sub_add_cancel hn] at h
      exact h
    have hmulNat : n.choose (n - 1) * (n - 1).choose i.1 * n = n.choose i.1 * (n - i.1) * n := by
      calc n.choose (n - 1) * (n - 1).choose i.1 * n
          = n.choose (n - 1) * ((n - 1).choose i.1 * n) := mul_assoc _ _ _
        _ = n * (n.choose i.1 * (n - i.1)) := by rw [h1, h2]
        _ = n.choose i.1 * (n - i.1) * n := by ring
    have hmul : (n.choose (n - 1) : ℝ) * ((n - 1).choose i.1 : ℝ) * n =
        (n.choose i.1 : ℝ) * ((n : ℝ) - i.1) * n := by
      rw [← Nat.cast_sub hin]
      exact_mod_cast hmulNat
    have hEq : (n.choose (n - 1) : ℝ) * ((n - 1).choose i.1 : ℝ) =
        (n.choose i.1 : ℝ) * ((n : ℝ) - i.1) := by
      apply mul_right_cancel₀ hn0
      linear_combination hmul
    have hpow : (-1 : ℝ) ^ ((n - 1 - i.1) + (m - j.1)) =
        -(-1 : ℝ) ^ ((n - i.1) + (m - j.1)) := by
      have hexp : (n - i.1) + (m - j.1) = ((n - 1 - i.1) + (m - j.1)) + 1 := by omega
      rw [hexp, pow_succ, mul_neg_one, neg_neg]
    calc (n.choose (n - 1) : ℝ) *
          ((-1 : ℝ) ^ (n - 1 - i.1 + (m - j.1)) *
            ((n - 1).choose i.1 : ℝ) * (m.choose j.1 : ℝ))
        = (-1 : ℝ) ^ (n - 1 - i.1 + (m - j.1)) *
            ((n.choose (n - 1) : ℝ) * ((n - 1).choose i.1 : ℝ)) * (m.choose j.1 : ℝ) := by ring
      _ = (-(-1 : ℝ) ^ (n - i.1 + (m - j.1))) *
            ((n.choose i.1 : ℝ) * ((n : ℝ) - i.1)) * (m.choose j.1 : ℝ) := by rw [hpow, hEq]
      _ = (n : ℝ) * ((1 / (n : ℝ)) * ((-1 : ℝ) ^ (n - i.1 + (m - j.1)) * (n.choose i.1 : ℝ) *
            (m.choose j.1 : ℝ) * ((i.1 : ℝ) - n))) := by
          rw [← mul_assoc (n : ℝ) (1 / (n : ℝ)), mul_one_div_cancel hn0, one_mul]; ring
  · have hin : i.1 = n := by have := i.isLt; omega
    simp [hin, show ¬ n ≤ n - 1 by omega]

/-- Monomial coefficient `(n, m - 1)` of `evalTPB p` equals `m • tpbRho01 p` (`1 ≤ m`). -/
lemma tpbMonomialCoeff_last_pred {n m : ℕ} (hm : 1 ≤ m) (p : Fin (n + 1) → Fin (m + 1) → E) :
    tpbMonomialCoeff p ⟨n, Nat.lt_succ_self n⟩ ⟨m - 1, by omega⟩ = (m : ℝ) • tpbRho01 p := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [tpbMonomialCoeff_apply, tpbRho01_def, Nat.choose_self, Nat.cast_one, one_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_smul]
  congr 1
  have hin : i.1 ≤ n := Nat.lt_succ_iff.mp i.isLt
  by_cases hj : j.1 ≤ m - 1
  · simp only [hin, hj, and_self, ↓reduceIte]
    have hjm : j.1 ≤ m := by omega
    have h1 : m.choose (m - 1) = m := by
      rw [← Nat.choose_symm (by omega : m - 1 ≤ m), show m - (m - 1) = 1 by omega,
        Nat.choose_one_right]
    have h2 : (m - 1).choose j.1 * m = m.choose j.1 * (m - j.1) := by
      have h := Nat.choose_mul_succ_eq (m - 1) j.1
      rw [Nat.sub_add_cancel hm] at h
      exact h
    have hmulNat : m.choose (m - 1) * (m - 1).choose j.1 * m = m.choose j.1 * (m - j.1) * m := by
      calc m.choose (m - 1) * (m - 1).choose j.1 * m
          = m.choose (m - 1) * ((m - 1).choose j.1 * m) := mul_assoc _ _ _
        _ = m * (m.choose j.1 * (m - j.1)) := by rw [h1, h2]
        _ = m.choose j.1 * (m - j.1) * m := by ring
    have hmul : (m.choose (m - 1) : ℝ) * ((m - 1).choose j.1 : ℝ) * m =
        (m.choose j.1 : ℝ) * ((m : ℝ) - j.1) * m := by
      rw [← Nat.cast_sub hjm]
      exact_mod_cast hmulNat
    have hEq : (m.choose (m - 1) : ℝ) * ((m - 1).choose j.1 : ℝ) =
        (m.choose j.1 : ℝ) * ((m : ℝ) - j.1) := by
      apply mul_right_cancel₀ hm0
      linear_combination hmul
    have hpow : (-1 : ℝ) ^ ((n - i.1) + (m - 1 - j.1)) =
        -(-1 : ℝ) ^ ((n - i.1) + (m - j.1)) := by
      have hexp : (n - i.1) + (m - j.1) = ((n - i.1) + (m - 1 - j.1)) + 1 := by omega
      rw [hexp, pow_succ, mul_neg_one, neg_neg]
    calc (m.choose (m - 1) : ℝ) *
          ((-1 : ℝ) ^ (n - i.1 + (m - 1 - j.1)) *
            (n.choose i.1 : ℝ) * ((m - 1).choose j.1 : ℝ))
        = (-1 : ℝ) ^ (n - i.1 + (m - 1 - j.1)) * (n.choose i.1 : ℝ) *
            ((m.choose (m - 1) : ℝ) * ((m - 1).choose j.1 : ℝ)) := by ring
      _ = (-(-1 : ℝ) ^ (n - i.1 + (m - j.1))) * (n.choose i.1 : ℝ) *
            ((m.choose j.1 : ℝ) * ((m : ℝ) - j.1)) := by rw [hpow, hEq]
      _ = (m : ℝ) * ((1 / (m : ℝ)) * ((-1 : ℝ) ^ (n - i.1 + (m - j.1)) * (n.choose i.1 : ℝ) *
            (m.choose j.1 : ℝ) * ((j.1 : ℝ) - m))) := by
          rw [← mul_assoc (m : ℝ) (1 / (m : ℝ)), mul_one_div_cancel hm0, one_mul]; ring
  · have hjm : j.1 = m := by have := j.isLt; omega
    simp [hjm, show ¬ m ≤ m - 1 by omega]

end MonomialCoefficients

section UniquenessAndConversion

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Vandermonde uniqueness for vector polynomials vanishing on `[0, 1]`. -/
lemma eq_zero_of_sum_pow_eq_zero_on_Icc {n : ℕ} (w : Fin (n + 1) → E)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ k : Fin (n + 1), (t ^ k.1) • w k = 0) :
    ∀ k : Fin (n + 1), w k = 0 := by
  let x : Fin (n + 1) → ℝ := fun j ↦ (j.1 : ℝ) / ((n : ℝ) + 1)
  have hxIcc : ∀ j : Fin (n + 1), x j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), div_le_one_of_le₀ ?_ (by positivity)⟩
    have hj : (j.1 : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
    linarith
  have hxinj : Function.Injective x := fun j₁ j₂ h ↦ by
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hpos).mp h))
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.vandermonde x
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun i hi ↦
      sub_ne_zero.mpr (fun heq ↦ Finset.mem_Ioi.mp hi |>.ne' (hxinj heq))
  have hinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hdet.isUnit
  have hVx : ∀ j : Fin (n + 1), ∑ k : Fin (n + 1), V j k • w k = 0 := fun j ↦ by
    simpa [V, Matrix.vandermonde_apply] using hw (x j) (hxIcc j)
  intro k
  calc w k = ∑ l : Fin (n + 1), (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) k l • w l := by
        simp [Matrix.one_apply]
    _ = ∑ l : Fin (n + 1), ∑ j : Fin (n + 1), (V⁻¹ k j * V j l) • w l := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← hinv, Matrix.mul_apply, Finset.sum_smul]
    _ = ∑ j : Fin (n + 1), V⁻¹ k j • ∑ l : Fin (n + 1), V j l • w l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [smul_smul]
    _ = 0 := by simp [hVx]

/-- Vandermonde uniqueness for vector polynomials vanishing on all of `ℝ`. -/
lemma eq_zero_of_sum_pow_eq_zero_forall {n : ℕ} (w : Fin (n + 1) → E)
    (hw : ∀ t : ℝ, ∑ k : Fin (n + 1), (t ^ k.1) • w k = 0) :
    ∀ k : Fin (n + 1), w k = 0 :=
  eq_zero_of_sum_pow_eq_zero_on_Icc w fun t _ ↦ hw t

/-- Uniqueness of bivariate monomial coefficients from pointwise agreement on `ℝ²`. -/
theorem monomial_coeffs_unique {n m : ℕ} (w₁ w₂ : Fin (n + 1) → Fin (m + 1) → E)
    (h : ∀ s t : ℝ, ∑ k : Fin (n + 1), ∑ l : Fin (m + 1), (s ^ k.1 * t ^ l.1) • w₁ k l =
      ∑ k : Fin (n + 1), ∑ l : Fin (m + 1), (s ^ k.1 * t ^ l.1) • w₂ k l) :
    ∀ k l, w₁ k l = w₂ k l := by
  have houter : ∀ t : ℝ, ∀ k : Fin (n + 1),
      ∑ l : Fin (m + 1), (t ^ l.1) • (w₁ k l - w₂ k l) = 0 := fun t ↦
    eq_zero_of_sum_pow_eq_zero_forall _ fun s ↦ by
      have hdiff := sub_eq_zero.mpr (h s t)
      have h1 : ∀ k : Fin (n + 1),
          (s ^ k.1) • ∑ l : Fin (m + 1), (t ^ l.1) • (w₁ k l - w₂ k l) =
            ∑ l : Fin (m + 1), (s ^ k.1 * t ^ l.1) • w₁ k l -
              ∑ l : Fin (m + 1), (s ^ k.1 * t ^ l.1) • w₂ k l := fun k ↦ by
        simp_rw [Finset.smul_sum, smul_smul, smul_sub, Finset.sum_sub_distrib]
      simp_rw [h1, Finset.sum_sub_distrib]
      exact hdiff
  intro k l
  exact sub_eq_zero.mp (eq_zero_of_sum_pow_eq_zero_forall _ (fun t ↦ houter t k) l)

private lemma curveMonomialCoeff_eq_zero_iff {n : ℕ} (c : Fin (n + 1) → E) :
    (∀ k : Fin (n + 1), curveMonomialCoeff c k = 0) ↔ c = 0 := by
  constructor
  · intro h
    funext i
    induction hi : i.1 using Nat.strong_induction_on generalizing i with
    | ind m ih =>
      have hk := h i
      rw [curveMonomialCoeff_apply] at hk
      have hch : (n.choose i.1 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt)).ne'
      have hsum0 : ∑ j : Fin (n + 1),
          (if j.1 ≤ i.1 then (-1 : ℝ) ^ (i.1 - j.1) * (i.1.choose j.1 : ℝ) else 0) • c j = 0 :=
        (smul_eq_zero.mp hk).resolve_left hch
      have hsplit : ∑ j : Fin (n + 1),
          (if j.1 ≤ i.1 then (-1 : ℝ) ^ (i.1 - j.1) * (i.1.choose j.1 : ℝ) else 0) • c j =
          c i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          split_ifs with hjle
          · have hjlt : j.1 < m := by
              have : j.1 ≠ i.1 := fun hval ↦ hji (Fin.ext hval)
              omega
            rw [ih j.1 hjlt j rfl, Pi.zero_apply, smul_zero]
          · rw [zero_smul]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      rw [hsplit] at hsum0
      exact hsum0
  · rintro rfl k
    simp [curveMonomialCoeff_apply]

/-- Uniqueness of Bézier curve control points from pointwise agreement on `[0, 1]`. -/
theorem evalCurve_eq_iff {n : ℕ} (c₁ c₂ : Fin (n + 1) → E) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Bezier.evalCurve n c₁ t = Bezier.evalCurve n c₂ t) ↔ c₁ = c₂ := by
  constructor
  · intro h
    have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, Bezier.evalCurve n (c₁ - c₂) t = 0 := fun t ht ↦ by
      rw [Bezier.evalCurve_def]
      simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      rw [← Bezier.evalCurve_def, ← Bezier.evalCurve_def]
      exact h t ht
    have hw : ∀ k : Fin (n + 1), curveMonomialCoeff (c₁ - c₂) k = 0 :=
      eq_zero_of_sum_pow_eq_zero_on_Icc (curveMonomialCoeff (c₁ - c₂)) fun t ht ↦ by
        rw [← evalCurve_eq_sum_monomial]
        exact hdiff t ht
    exact sub_eq_zero.mp ((curveMonomialCoeff_eq_zero_iff (c₁ - c₂)).mp hw)
  · rintro rfl _ _; rfl

/-- Uniqueness of Bézier curve control points from pointwise agreement on all of `ℝ`. -/
theorem evalCurve_eqOn_univ_iff {n : ℕ} (c₁ c₂ : Fin (n + 1) → E) :
    (∀ t : ℝ, Bezier.evalCurve n c₁ t = Bezier.evalCurve n c₂ t) ↔ c₁ = c₂ :=
  ⟨fun h ↦ (evalCurve_eq_iff c₁ c₂).mp fun t _ ↦ h t, fun h t ↦ by rw [h]⟩

/-- Uniqueness of TPB surface control points from pointwise agreement on `[0, 1]²`. -/
theorem evalTPB_eq_iff {n m : ℕ} (p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E) :
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, evalTPB p₁ u v = evalTPB p₂ u v) ↔
      p₁ = p₂ := by
  constructor
  · intro h
    have h1 : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        (fun i ↦ Bezier.evalCurve m (p₁ i) u) = (fun i ↦ Bezier.evalCurve m (p₂ i) u) := by
      intro v hv
      have hu : ∀ u ∈ Set.Icc (0 : ℝ) 1,
          Bezier.evalCurve n (fun i ↦ Bezier.evalCurve m (p₁ i) v) u =
            Bezier.evalCurve n (fun i ↦ Bezier.evalCurve m (p₂ i) v) u := fun u hu ↦ by
        rw [← evalTPB_eq_evalCurve, ← evalTPB_eq_evalCurve]
        exact h u hu v hv
      exact (evalCurve_eq_iff _ _).mp hu
    funext i
    exact (evalCurve_eq_iff (p₁ i) (p₂ i)).mp fun v hv ↦ congrFun (h1 v hv) i
  · rintro rfl _ _ _ _; rfl

/-- Uniqueness of TPB surface control points from pointwise agreement on all of `ℝ²`. -/
theorem evalTPB_eqOn_univ_iff {n m : ℕ} (p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E) :
    (∀ u v : ℝ, evalTPB p₁ u v = evalTPB p₂ u v) ↔ p₁ = p₂ :=
  ⟨fun h ↦ (evalTPB_eq_iff p₁ p₂).mp fun u _ v _ ↦ h u v, fun h u v ↦ by rw [h]⟩

/-- Express the monomial `t ^ k` (`k ≤ n`) as a linear combination of degree-`n` Bernstein
polynomials. -/
theorem pow_eq_sum_bernstein (n k : ℕ) (hk : k ≤ n) (t : ℝ) :
    t ^ k = ∑ i : Fin (n + 1),
      ((i.1.choose k : ℝ) / (n.choose k : ℝ)) * Bezier.bernsteinEval n i.1 t := by
  have hnk : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hterm : ∀ i : Fin (n + 1),
      ((i.1.choose k : ℝ) / (n.choose k : ℝ)) * Bezier.bernsteinEval n i.1 t =
        if k ≤ i.1 then ((n - k).choose (i.1 - k) : ℝ) * t ^ i.1 * (1 - t) ^ (n - i.1)
        else 0 := by
    intro i
    rw [Bezier.bernsteinEval_def]
    by_cases hki : k ≤ i.1
    · simp only [hki, ↓reduceIte]
      have hcomb : (n.choose i.1 : ℝ) * (i.1.choose k : ℝ) =
          (n.choose k : ℝ) * ((n - k).choose (i.1 - k) : ℝ) := by
        exact_mod_cast Nat.choose_mul hki (n := n) (k := i.1)
      calc ((i.1.choose k : ℝ) / (n.choose k : ℝ)) *
            ((n.choose i.1 : ℝ) * t ^ i.1 * (1 - t) ^ (n - i.1))
          = (((n.choose i.1 : ℝ) * (i.1.choose k : ℝ)) / (n.choose k : ℝ)) *
              t ^ i.1 * (1 - t) ^ (n - i.1) := by ring
        _ = (((n.choose k : ℝ) * ((n - k).choose (i.1 - k) : ℝ)) / (n.choose k : ℝ)) *
              t ^ i.1 * (1 - t) ^ (n - i.1) := by rw [hcomb]
        _ = ((n - k).choose (i.1 - k) : ℝ) * t ^ i.1 * (1 - t) ^ (n - i.1) := by
              rw [mul_div_cancel_left₀ _ hnk]
    · simp only [hki, ↓reduceIte]
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hki)]
      simp
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    if k ≤ i then ((n - k).choose (i - k) : ℝ) * t ^ i * (1 - t) ^ (n - i) else 0)]
  rw [← Finset.sum_subset (s₁ := Finset.Icc k n)
    (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2))
    fun i hi hnot ↦ by
      have hlt : i < k := by
        simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hi hnot
        omega
      simp [hlt.not_ge]]
  have hbij : ∑ i ∈ Finset.Icc k n,
        (if k ≤ i then ((n - k).choose (i - k) : ℝ) * t ^ i * (1 - t) ^ (n - i) else 0) =
      ∑ r ∈ Finset.range (n - k + 1),
        ((n - k).choose r : ℝ) * t ^ (k + r) * (1 - t) ^ (n - k - r) := by
    refine Finset.sum_bij (fun i _ ↦ i - k)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega)
      (fun r hr ↦ ⟨k + r, Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _,
        by have := Finset.mem_range.mp hr; omega⟩, Nat.add_sub_cancel_left _ _⟩)
      fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hki, _⟩
    simp only [hki, ↓reduceIte, Nat.add_sub_cancel' hki, Nat.sub_sub]
  rw [hbij]
  have hbin : (t + (1 - t)) ^ (n - k) =
      ∑ r ∈ Finset.range (n - k + 1),
        t ^ r * (1 - t) ^ (n - k - r) * ((n - k).choose r : ℝ) := add_pow t (1 - t) (n - k)
  calc t ^ k = t ^ k * (t + (1 - t)) ^ (n - k) := by simp
    _ = t ^ k * ∑ r ∈ Finset.range (n - k + 1),
          t ^ r * (1 - t) ^ (n - k - r) * ((n - k).choose r : ℝ) := by rw [hbin]
    _ = ∑ r ∈ Finset.range (n - k + 1),
          ((n - k).choose r : ℝ) * t ^ (k + r) * (1 - t) ^ (n - k - r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [pow_add]
        ring

/-- Control points of a degree-`(n, m)` TPB surface realizing given monomial coefficients `w`. -/
noncomputable def monomialToTPB {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E)
    (i : Fin (n + 1)) (j : Fin (m + 1)) : E :=
  ∑ k : Fin (n + 1), ∑ l : Fin (m + 1),
    (((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ)) *
      ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ))) • w k l

/-- Definitional unfolding of `monomialToTPB`. -/
lemma monomialToTPB_def {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) :
    monomialToTPB w = fun i j ↦ ∑ k : Fin (n + 1), ∑ l : Fin (m + 1),
      (((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ)) *
        ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ))) • w k l := by rfl

/-- Evaluating `monomialToTPB w` at `(s, t)` recovers the monomial polynomial sum. -/
@[simp]
lemma evalTPB_monomialToTPB {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (s t : ℝ) :
    evalTPB (monomialToTPB w) s t =
      ∑ k : Fin (n + 1), ∑ l : Fin (m + 1), (s ^ k.1 * t ^ l.1) • w k l := by
  rw [evalTPB_apply]
  simp_rw [monomialToTPB_def, Finset.smul_sum, smul_smul]
  have h1 : ∀ k : Fin (n + 1),
      (∑ i : Fin (n + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
        (Bezier.bernsteinEval n i.1 s * Bezier.bernsteinEval m j.1 t *
          ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ) *
            ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)))) • w k l) =
      ∑ l : Fin (m + 1),
        ((∑ i : Fin (n + 1), ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ)) *
            Bezier.bernsteinEval n i.1 s) *
          (∑ j : Fin (m + 1), ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)) *
            Bezier.bernsteinEval m j.1 t)) • w k l := fun k ↦ by
    calc (∑ i : Fin (n + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
          (Bezier.bernsteinEval n i.1 s * Bezier.bernsteinEval m j.1 t *
            ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ) *
              ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)))) • w k l)
        = ∑ i : Fin (n + 1), ∑ l : Fin (m + 1), ∑ j : Fin (m + 1),
            (((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ)) * Bezier.bernsteinEval n i.1 s *
              (((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)) *
                Bezier.bernsteinEval m j.1 t)) • w k l := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1; ring
      _ = ∑ l : Fin (m + 1), ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
            (((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ)) * Bezier.bernsteinEval n i.1 s *
              (((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)) *
                Bezier.bernsteinEval m j.1 t)) • w k l := Finset.sum_comm
      _ = ∑ l : Fin (m + 1),
            ((∑ i : Fin (n + 1), ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ)) *
                Bezier.bernsteinEval n i.1 s) *
              (∑ j : Fin (m + 1), ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)) *
                Bezier.bernsteinEval m j.1 t)) • w k l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_smul]
  calc (∑ i : Fin (n + 1), ∑ j : Fin (m + 1), ∑ k : Fin (n + 1), ∑ l : Fin (m + 1),
        (Bezier.bernsteinEval n i.1 s * Bezier.bernsteinEval m j.1 t *
          ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ) *
            ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)))) • w k l)
      = ∑ i : Fin (n + 1), ∑ k : Fin (n + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
          (Bezier.bernsteinEval n i.1 s * Bezier.bernsteinEval m j.1 t *
            ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ) *
              ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)))) • w k l := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ k : Fin (n + 1), ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
          (Bezier.bernsteinEval n i.1 s * Bezier.bernsteinEval m j.1 t *
            ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ) *
              ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)))) • w k l := Finset.sum_comm
    _ = ∑ k : Fin (n + 1), ∑ l : Fin (m + 1),
          ((∑ i : Fin (n + 1), ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ)) *
              Bezier.bernsteinEval n i.1 s) *
            (∑ j : Fin (m + 1), ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)) *
              Bezier.bernsteinEval m j.1 t)) • w k l :=
        Finset.sum_congr rfl fun k _ ↦ h1 k
    _ = ∑ k : Fin (n + 1), ∑ l : Fin (m + 1), (s ^ k.1 * t ^ l.1) • w k l := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← pow_eq_sum_bernstein n k.1 (Nat.lt_succ_iff.mp k.isLt) s,
          ← pow_eq_sum_bernstein m l.1 (Nat.lt_succ_iff.mp l.isLt) t]

/-- Any bivariate vector polynomial of bidegree at most `(n, m)` admits a TPB representation. -/
theorem exists_evalTPB_eq_sum_monomial {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) :
    ∃ p : Fin (n + 1) → Fin (m + 1) → E,
      ∀ s t : ℝ, evalTPB p s t =
        ∑ k : Fin (n + 1), ∑ l : Fin (m + 1), (s ^ k.1 * t ^ l.1) • w k l :=
  ⟨monomialToTPB w, evalTPB_monomialToTPB w⟩

end UniquenessAndConversion

section CurveIrreducibilityCriteria

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private noncomputable def coordPoly {n : ℕ} (c : Fin (n + 1) → E) (f : E →ₗ[ℝ] ℝ) :
    Polynomial ℝ :=
  ∑ i : Fin (n + 1), Polynomial.C (f (curveMonomialCoeff c i)) * Polynomial.X ^ i.1

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (t : ℝ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t :=
  map_sum (Polynomial.evalRingHom t) f s

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℝ k) f s

private lemma coordPoly_eval {n : ℕ} (c : Fin (n + 1) → E) (f : E →ₗ[ℝ] ℝ) (t : ℝ) :
    (coordPoly c f).eval t = f (Bezier.evalCurve n c t) := by
  rw [evalCurve_eq_sum_monomial, map_sum]
  simp only [coordPoly, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma coordPoly_coeff {n : ℕ} (c : Fin (n + 1) → E) (f : E →ₗ[ℝ] ℝ) (k : ℕ) :
    (coordPoly c f).coeff k =
      if h : k < n + 1 then f (curveMonomialCoeff c ⟨k, h⟩) else 0 := by
  rw [coordPoly, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases h : k < n + 1
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro i _ hik
      have hne : i.1 ≠ k := fun hval ↦ hik (Fin.ext hval)
      simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : k ≠ i.1 := by have := i.isLt; omega
    simp [hne]

private lemma coordPoly_natDegree_le {n : ℕ} (c : Fin (n + 1) → E) (f : E →ₗ[ℝ] ℝ) :
    (coordPoly c f).natDegree ≤ n := by
  rw [coordPoly]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans
    (Nat.lt_succ_iff.mp i.isLt))

private noncomputable def compAuxPoly {d : ℕ} (q : Fin (d + 1) → E) (f : E →ₗ[ℝ] ℝ) :
    Polynomial ℝ :=
  ∑ k : Fin (d + 1), Polynomial.C (f (q k)) * Polynomial.X ^ k.1

private lemma coordPoly_eq_comp {n d : ℕ} {c : Fin (n + 1) → E} {q : Fin (d + 1) → E}
    {φ : Polynomial ℝ}
    (h : ∀ t : ℝ, Bezier.evalCurve n c t = ∑ k : Fin (d + 1), (φ.eval t ^ k.1) • q k)
    (f : E →ₗ[ℝ] ℝ) :
    coordPoly c f = (compAuxPoly q f).comp φ := by
  apply Polynomial.funext
  intro t
  rw [coordPoly_eval, h t, map_sum, Polynomial.eval_comp, compAuxPoly]
  simp only [eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma natDegree_comp_of_le {n d : ℕ} {c : Fin (n + 1) → E} {q : Fin (d + 1) → E}
    {φ : Polynomial ℝ}
    (h : ∀ t : ℝ, Bezier.evalCurve n c t = ∑ k : Fin (d + 1), (φ.eval t ^ k.1) • q k)
    (f : E →ₗ[ℝ] ℝ) :
    (compAuxPoly q f).natDegree * φ.natDegree ≤ n := by
  have hle := coordPoly_natDegree_le c f
  rw [coordPoly_eq_comp h f, Polynomial.natDegree_comp] at hle
  exact hle

/-- If a curve `c` has `1 ≤ n`, `curveDelta c ≠ 0`, and some linear functional sends
`Bezier.evalCurve n c` to a degree-1 polynomial, then `c` is irreducible. -/
theorem isIrreducibleCurve_of_coord_deg_one {n : ℕ} (hn : 1 ≤ n) (c : Fin (n + 1) → E)
    (hdelta : curveDelta c ≠ 0)
    (hdeg1 : ∃ f : E →ₗ[ℝ] ℝ, f (curveMonomialCoeff c ⟨1, by omega⟩) ≠ 0 ∧
      ∀ k : Fin (n + 1), 2 ≤ k.1 → f (curveMonomialCoeff c k) = 0) :
    IsIrreducibleCurve c := by
  rw [isIrreducibleCurve_iff, isDegreeElevated_iff, isPolynomialComposition_iff, not_or]
  refine ⟨⟨by omega, hdelta⟩, ?_⟩
  rintro ⟨d, q, φ, hφ, heq⟩
  rcases hdeg1 with ⟨f, hf1, hfge2⟩
  have hnat : (coordPoly c f).natDegree = 1 := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [coordPoly_coeff]
      split_ifs with hlt
      · exact hfge2 ⟨k, hlt⟩ hk
      · rfl
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [coordPoly_coeff]
      simpa [show 1 < n + 1 by omega] using hf1
  rw [coordPoly_eq_comp heq f, Polynomial.natDegree_comp] at hnat
  have hdiv : φ.natDegree ∣ 1 := ⟨(compAuxPoly q f).natDegree, by rw [← hnat, mul_comm]⟩
  have hle1 : φ.natDegree ≤ 1 := Nat.le_of_dvd (by decide) hdiv
  omega

/-- If `1 ≤ n` and two linear functionals take linearly independent values on the top pair
`curveMonomialCoeff c n` and `curveMonomialCoeff c (n - 1)`, then `c` is irreducible. -/
theorem isIrreducibleCurve_of_top_pair_noncollinear {n : ℕ} (hn : 1 ≤ n) (c : Fin (n + 1) → E)
    (hdet : ∃ f₁ f₂ : E →ₗ[ℝ] ℝ,
      f₁ (curveMonomialCoeff c ⟨n, Nat.lt_succ_self n⟩) *
        f₂ (curveMonomialCoeff c ⟨n - 1, by omega⟩) ≠
      f₂ (curveMonomialCoeff c ⟨n, Nat.lt_succ_self n⟩) *
        f₁ (curveMonomialCoeff c ⟨n - 1, by omega⟩)) :
    IsIrreducibleCurve c := by
  rcases hdet with ⟨f₁, f₂, hdet⟩
  have hdelta : curveDelta c ≠ 0 := by
    intro h0
    rw [← curveMonomialCoeff_last] at h0
    simp only [h0, map_zero, zero_mul] at hdet
    exact hdet rfl
  rw [isIrreducibleCurve_iff, isDegreeElevated_iff, isPolynomialComposition_iff, not_or]
  refine ⟨⟨by omega, hdelta⟩, ?_⟩
  rintro ⟨d, q, φ, hφ, heq⟩
  have htop_nz : f₁ (curveMonomialCoeff c ⟨n, Nat.lt_succ_self n⟩) ≠ 0 ∨
      f₂ (curveMonomialCoeff c ⟨n, Nat.lt_succ_self n⟩) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    simp only [hboth.1, hboth.2, zero_mul] at hdet
    exact hdet rfl
  have hdivn : ∃ kmax : ℕ, 1 ≤ kmax ∧ kmax * φ.natDegree = n ∧
      (∀ f : E →ₗ[ℝ] ℝ, (compAuxPoly q f).natDegree ≤ kmax) := by
    have extract : ∀ f₀ : E →ₗ[ℝ] ℝ,
        f₀ (curveMonomialCoeff c ⟨n, Nat.lt_succ_self n⟩) ≠ 0 →
        ∃ kmax : ℕ, 1 ≤ kmax ∧ kmax * φ.natDegree = n := fun f₀ hf0 ↦ by
      have hdeg : (coordPoly c f₀).natDegree = n := by
        apply le_antisymm (coordPoly_natDegree_le c f₀)
        apply Polynomial.le_natDegree_of_ne_zero
        rw [coordPoly_coeff]
        simpa [Nat.lt_succ_self n] using hf0
      rw [coordPoly_eq_comp heq f₀, Polynomial.natDegree_comp] at hdeg
      have hkpos : 1 ≤ (compAuxPoly q f₀).natDegree := by
        by_contra h0
        have : (compAuxPoly q f₀).natDegree = 0 := by omega
        rw [this, zero_mul] at hdeg
        omega
      exact ⟨_, hkpos, hdeg⟩
    rcases htop_nz with hf1 | hf2
    · rcases extract f₁ hf1 with ⟨kmax, hk1, hmul⟩
      refine ⟨kmax, hk1, hmul, fun f ↦ ?_⟩
      have hle := natDegree_comp_of_le heq f
      nlinarith
    · rcases extract f₂ hf2 with ⟨kmax, hk1, hmul⟩
      refine ⟨kmax, hk1, hmul, fun f ↦ ?_⟩
      have hle := natDegree_comp_of_le heq f
      nlinarith
  rcases hdivn with ⟨kmax, hk1, hkmul, hkbound⟩
  have hcoeff_formula : ∀ f : E →ₗ[ℝ] ℝ,
      f (curveMonomialCoeff c ⟨n, Nat.lt_succ_self n⟩) =
        (compAuxPoly q f).coeff kmax * (φ ^ kmax).coeff n ∧
      f (curveMonomialCoeff c ⟨n - 1, by omega⟩) =
        (compAuxPoly q f).coeff kmax * (φ ^ kmax).coeff (n - 1) := fun f ↦ by
    have hcomp := coordPoly_eq_comp heq f
    have hP_sum : compAuxPoly q f = ∑ k ∈ Finset.range (kmax + 1),
        Polynomial.C ((compAuxPoly q f).coeff k) * Polynomial.X ^ k := by
      have hle := hkbound f
      exact (Polynomial.as_sum_range_C_mul_X_pow (compAuxPoly q f)).trans
        (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle)) fun k hk hnot ↦ by
          have hkgt : (compAuxPoly q f).natDegree < k := by
            simp only [Finset.mem_range, not_lt] at hk hnot
            omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hkgt])
    have hexpand : coordPoly c f = ∑ k ∈ Finset.range (kmax + 1),
        Polynomial.C ((compAuxPoly q f).coeff k) * φ ^ k := by
      rw [hcomp]
      nth_rw 1 [hP_sum]
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    have hlt_zero : ∀ j ∈ ({n, n - 1} : Finset ℕ), ∀ k ∈ Finset.range kmax,
        (Polynomial.C ((compAuxPoly q f).coeff k) * φ ^ k).coeff j = 0 := fun j hj k hk ↦ by
      have hkr : k ≤ kmax - 1 := by have := Finset.mem_range.mp hk; omega
      have hdegk : (Polynomial.C ((compAuxPoly q f).coeff k) * φ ^ k).natDegree ≤ n - 2 := by
        refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_pow_le).trans ?_)
        calc k * φ.natDegree ≤ (kmax - 1) * φ.natDegree := Nat.mul_le_mul_right _ hkr
          _ = kmax * φ.natDegree - φ.natDegree := Nat.sub_mul kmax 1 φ.natDegree |>.trans (by simp)
          _ ≤ n - 2 := by omega
      have hjn : n - 1 ≤ j := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> omega
      have hn2 : 2 ≤ n := by
        calc 2 ≤ φ.natDegree := hφ
          _ ≤ kmax * φ.natDegree := Nat.le_mul_of_pos_left _ hk1
          _ = n := hkmul
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hcn : f (curveMonomialCoeff c ⟨n, Nat.lt_succ_self n⟩) = (coordPoly c f).coeff n := by
      rw [coordPoly_coeff]
      simp [Nat.lt_succ_self n]
    have hcp : f (curveMonomialCoeff c ⟨n - 1, by omega⟩) = (coordPoly c f).coeff (n - 1) := by
      rw [coordPoly_coeff]
      simp [show n - 1 < n + 1 by omega]
    rw [hcn, hcp, hexpand, coeff_finset_sum, coeff_finset_sum,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hs1 : ∑ x ∈ Finset.range kmax,
        (Polynomial.C ((compAuxPoly q f).coeff x) * φ ^ x).coeff n = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hlt_zero n (by simp) k hk
    have hs2 : ∑ x ∈ Finset.range kmax,
        (Polynomial.C ((compAuxPoly q f).coeff x) * φ ^ x).coeff (n - 1) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hlt_zero (n - 1) (by simp) k hk
    rw [hs1, hs2, zero_add, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    exact ⟨rfl, rfl⟩
  have h1 := hcoeff_formula f₁
  have h2 := hcoeff_formula f₂
  apply hdet
  rw [h1.1, h1.2, h2.1, h2.2]
  ring

/-- If `n` is prime and two linear functionals take linearly independent values on
`curveMonomialCoeff c n` and some `curveMonomialCoeff c k` (`1 ≤ k`), then `c` is irreducible. -/
theorem isIrreducibleCurve_of_prime_deg {n : ℕ} (hp : Nat.Prime n) (c : Fin (n + 1) → E)
    (hdet : ∃ (k : Fin (n + 1)) (f₁ f₂ : E →ₗ[ℝ] ℝ), 1 ≤ k.1 ∧
      f₁ (curveMonomialCoeff c ⟨n, Nat.lt_succ_self n⟩) * f₂ (curveMonomialCoeff c k) ≠
      f₂ (curveMonomialCoeff c ⟨n, Nat.lt_succ_self n⟩) * f₁ (curveMonomialCoeff c k)) :
    IsIrreducibleCurve c := by
  have hn : 1 ≤ n := hp.one_lt.le
  rcases hdet with ⟨k, f₁, f₂, hk1, hdet⟩
  have hdelta : curveDelta c ≠ 0 := by
    intro h0
    rw [← curveMonomialCoeff_last] at h0
    simp only [h0, map_zero, zero_mul] at hdet
    exact hdet rfl
  rw [isIrreducibleCurve_iff, isDegreeElevated_iff, isPolynomialComposition_iff, not_or]
  refine ⟨⟨by omega, hdelta⟩, ?_⟩
  rintro ⟨d, q, φ, hφ, heq⟩
  have htop_nz : f₁ (curveMonomialCoeff c ⟨n, Nat.lt_succ_self n⟩) ≠ 0 ∨
      f₂ (curveMonomialCoeff c ⟨n, Nat.lt_succ_self n⟩) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    simp only [hboth.1, hboth.2, zero_mul] at hdet
    exact hdet rfl
  have hφ_eq : φ.natDegree = n := by
    have extract : ∀ f₀ : E →ₗ[ℝ] ℝ,
        f₀ (curveMonomialCoeff c ⟨n, Nat.lt_succ_self n⟩) ≠ 0 → φ.natDegree = n := fun f₀ hf0 ↦ by
      have hdeg : (coordPoly c f₀).natDegree = n := by
        apply le_antisymm (coordPoly_natDegree_le c f₀)
        apply Polynomial.le_natDegree_of_ne_zero
        rw [coordPoly_coeff]
        simpa [Nat.lt_succ_self n] using hf0
      rw [coordPoly_eq_comp heq f₀, Polynomial.natDegree_comp] at hdeg
      have hdiv : φ.natDegree ∣ n := ⟨(compAuxPoly q f₀).natDegree, by rw [← hdeg, mul_comm]⟩
      rcases (Nat.dvd_prime hp).mp hdiv with h1 | hEq
      · omega
      · exact hEq
    rcases htop_nz with hf1 | hf2
    · exact extract f₁ hf1
    · exact extract f₂ hf2
  have hcoeff_formula : ∀ f : E →ₗ[ℝ] ℝ,
      f (curveMonomialCoeff c ⟨n, Nat.lt_succ_self n⟩) =
        (compAuxPoly q f).coeff 1 * φ.coeff n ∧
      f (curveMonomialCoeff c k) =
        (compAuxPoly q f).coeff 1 * φ.coeff k.1 := fun f ↦ by
    have hkbound : (compAuxPoly q f).natDegree ≤ 1 := by
      have hle := natDegree_comp_of_le heq f
      rw [hφ_eq] at hle
      nlinarith [hp.one_lt]
    have hcomp := coordPoly_eq_comp heq f
    have hP_sum : compAuxPoly q f =
        Polynomial.C ((compAuxPoly q f).coeff 0) +
        Polynomial.C ((compAuxPoly q f).coeff 1) * Polynomial.X := by
      have has := Polynomial.as_sum_range_C_mul_X_pow (compAuxPoly q f)
      have hsub : compAuxPoly q f = ∑ r ∈ Finset.range 2,
          Polynomial.C ((compAuxPoly q f).coeff r) * Polynomial.X ^ r :=
        has.trans (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkbound))
          fun r hr hnot ↦ by
            have hrgt : (compAuxPoly q f).natDegree < r := by
              simp only [Finset.mem_range, not_lt] at hr hnot; omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hrgt])
      rw [hsub, Finset.sum_range_succ, Finset.sum_range_one]
      simp [pow_zero, pow_one, mul_one]
    have hexpand : coordPoly c f =
        Polynomial.C ((compAuxPoly q f).coeff 0) +
        Polynomial.C ((compAuxPoly q f).coeff 1) * φ := by
      rw [hcomp, hP_sum]
      simp [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    have hcn : f (curveMonomialCoeff c ⟨n, Nat.lt_succ_self n⟩) = (coordPoly c f).coeff n := by
      rw [coordPoly_coeff]
      simp [Nat.lt_succ_self n]
    have hck : f (curveMonomialCoeff c k) = (coordPoly c f).coeff k.1 := by
      rw [coordPoly_coeff]
      simp [k.isLt]
    rw [hcn, hck, hexpand, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_C, Polynomial.coeff_C]
    simp [show n ≠ 0 by omega, show k.1 ≠ 0 by omega, Polynomial.coeff_C_mul]
  have h1 := hcoeff_formula f₁
  have h2 := hcoeff_formula f₂
  apply hdet
  rw [h1.1, h1.2, h2.1, h2.2]
  ring

/-- If `1 ≤ n`, `curveDelta c ≠ 0`, and two linear functionals send `c` to coordinate polynomials
of positive coprime degrees, then `c` is irreducible. -/
theorem isIrreducibleCurve_of_coprime_coord_deg {n : ℕ} (hn : 1 ≤ n) (c : Fin (n + 1) → E)
    (hdelta : curveDelta c ≠ 0)
    (hcop : ∃ f₁ f₂ : E →ₗ[ℝ] ℝ,
      1 ≤ (∑ i : Fin (n + 1),
        Polynomial.C (f₁ (curveMonomialCoeff c i)) * Polynomial.X ^ i.1).natDegree ∧
      1 ≤ (∑ i : Fin (n + 1),
        Polynomial.C (f₂ (curveMonomialCoeff c i)) * Polynomial.X ^ i.1).natDegree ∧
      Nat.Coprime
        (∑ i : Fin (n + 1),
          Polynomial.C (f₁ (curveMonomialCoeff c i)) * Polynomial.X ^ i.1).natDegree
        (∑ i : Fin (n + 1),
          Polynomial.C (f₂ (curveMonomialCoeff c i)) * Polynomial.X ^ i.1).natDegree) :
    IsIrreducibleCurve c := by
  rw [isIrreducibleCurve_iff, isDegreeElevated_iff, isPolynomialComposition_iff, not_or]
  refine ⟨⟨by omega, hdelta⟩, ?_⟩
  rintro ⟨d, q, φ, hφ, heq⟩
  rcases hcop with ⟨f₁, f₂, _, _, hcop⟩
  change Nat.Coprime (coordPoly c f₁).natDegree (coordPoly c f₂).natDegree at hcop
  rw [coordPoly_eq_comp heq f₁, coordPoly_eq_comp heq f₂,
    Polynomial.natDegree_comp, Polynomial.natDegree_comp] at hcop
  have hdiv1 : φ.natDegree ∣ (compAuxPoly q f₁).natDegree * φ.natDegree := dvd_mul_left _ _
  have hdiv2 : φ.natDegree ∣ (compAuxPoly q f₂).natDegree * φ.natDegree := dvd_mul_left _ _
  have hle1 : φ.natDegree ≤ 1 := by
    refine Nat.le_of_dvd (by decide) ?_
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hdiv1 hdiv2
  omega

end CurveIrreducibilityCriteria

end Papers.arxiv_2310_18337
