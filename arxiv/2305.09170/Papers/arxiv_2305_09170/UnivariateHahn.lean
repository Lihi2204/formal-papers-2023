module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
"Multivariate Hahn polynomials and difference equations", arXiv:2305.09170 (v3),
https://arxiv.org/abs/2305.09170. Original paper copyright (c) 2023-2025 Ryu Sasaki,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

/-!
# Single-Variable Hahn Polynomials and Difference Equations

This module formalizes single-variable Hahn polynomials (`hahnPoly`), their hypergeometric
representations, degree properties, the single-variable Hahn difference operator
(`univariateHahnDiffOp`), and the forward-shift and backward-shift relations from Sec. 3.1 of
`arXiv:2305.09170v3` under standard Lean axioms.

## Main declarations

* `hahnPoly`, `hahnPoly_def`, `hahnPoly_zero`, `hahnPoly_one`, `eval_hahnPoly`,
  `eval_zero_hahnPoly`, `eval_hahnPoly_eq_terminatingGeneralized`,
  `eval_hahnPoly_eq_generalized`, `degree_hahnPoly_le`, `natDegree_hahnPoly_le`,
  `coeff_hahnPoly_self`, `natDegree_hahnPoly`, `hahnPoly_ne_zero`.
* `univariateHahnDiffOp`, `univariateHahnDiffOp_apply`, `eval_univariateHahnDiffOp`,
  `univariateHahnDiffOp_eq_factored`.
* `hahnPoly_forward_shift`, `eval_hahnPoly_sub_eval_add_one`,
  `hahnPoly_forward_shift_paper_disproof`, `hahnPoly_backward_shift`,
  `hahnPoly_backward_shift_of_pos`, `eval_hahnPoly_backward_shift`,
  `univariateHahnDiffOp_hahnPoly`, `univariateHahnDiffOp_hahnPoly_of_pos`,
  `eval_univariateHahnDiffOp_hahnPoly`.

## Source correspondence

* `arXiv:2305.09170v3`, Sec. 3.1: `hahnPoly`, `univariateHahnDiffOp`,
  `hahnPoly_forward_shift`, `hahnPoly_forward_shift_paper_disproof`, `hahnPoly_backward_shift`,
  `univariateHahnDiffOp_hahnPoly`.

## Formalization Notes

* In `arXiv:2305.09170v3`, eq. `\label{Hfor}` (Sec. 3.1), the forward-shift left-hand side is
  written as `H_m(x; a, b, N) - H_m(x - 1; a, b, N)` instead of
  `H_m(x; a, b, N) - H_m(x + 1; a, b, N)`; see `hahnPoly_forward_shift_paper_disproof` and
  `hahnPoly_forward_shift`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open Polynomial Finset
open scoped Nat

section Helpers

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (x : ℝ) :
    (∑ k ∈ s, p k).eval x = ∑ k ∈ s, (p k).eval x := map_sum (evalRingHom x) p s

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (m : ℕ) :
    (∑ k ∈ s, p k).coeff m = ∑ k ∈ s, (p k).coeff m := map_sum (lcoeff ℝ m) p s

private lemma eval_ascPochhammer_succ_left (k : ℕ) (u : ℝ) :
    (ascPochhammer ℝ (k + 1)).eval u = u * (ascPochhammer ℝ k).eval (u + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_comp_neg_X_succ_right (k : ℕ) :
    (ascPochhammer ℝ (k + 1)).comp (-X) = (ascPochhammer ℝ k).comp (-X) * (-X + C (k : ℝ)) := by
  rw [ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp, C_eq_natCast]

private lemma ascPochhammer_comp_neg_X_sub_comp_add_one (k : ℕ) :
    (ascPochhammer ℝ (k + 1)).comp (-X) - ((ascPochhammer ℝ (k + 1)).comp (-X)).comp (X + 1) =
      C ((k + 1 : ℕ) : ℝ) * (ascPochhammer ℝ k).comp (-X) := by
  have hleft : ((ascPochhammer ℝ (k + 1)).comp (-X)).comp (X + 1) =
      (-(X + 1)) * (ascPochhammer ℝ k).comp (-X) := by
    rw [comp_assoc, neg_comp, X_comp, ascPochhammer_succ_left, mul_comp, X_comp, comp_assoc,
      add_comp, X_comp, one_comp]
    congr 2; ring
  rw [hleft, ascPochhammer_comp_neg_X_succ_right]
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring

private lemma X_mul_ascPochhammer_comp_neg_X_sub_one (k : ℕ) :
    X * ((ascPochhammer ℝ k).comp (-X)).comp (X - 1) = -((ascPochhammer ℝ (k + 1)).comp (-X)) := by
  have h1 : (ascPochhammer ℝ (k + 1)).comp (-X) =
      (-X) * ((ascPochhammer ℝ k).comp (-X)).comp (X - 1) := by
    rw [ascPochhammer_succ_left, mul_comp, X_comp, comp_assoc, comp_assoc, add_comp, X_comp,
      one_comp, neg_comp, X_comp]
    congr 2; ring
  rw [h1]; ring

private lemma backwardOp_ascPochhammer_comp_neg_X (a b N : ℝ) (k : ℕ) :
    (C N - X) * (X + C a) * (ascPochhammer ℝ k).comp (-X) -
      X * (C N - X + C b) * ((ascPochhammer ℝ k).comp (-X)).comp (X - 1) =
        C ((N - k) * (a + k)) * (ascPochhammer ℝ k).comp (-X) +
          C (a + b + k) * (ascPochhammer ℝ (k + 1)).comp (-X) := by
  have hsub : X * (C N - X + C b) * ((ascPochhammer ℝ k).comp (-X)).comp (X - 1) =
      -(C N - X + C b) * (ascPochhammer ℝ (k + 1)).comp (-X) := by
    calc
      X * (C N - X + C b) * ((ascPochhammer ℝ k).comp (-X)).comp (X - 1)
          = (C N - X + C b) * (X * ((ascPochhammer ℝ k).comp (-X)).comp (X - 1)) := by ring
      _ = -(C N - X + C b) * (ascPochhammer ℝ (k + 1)).comp (-X) := by
        rw [X_mul_ascPochhammer_comp_neg_X_sub_one]; ring
  rw [hsub, ascPochhammer_comp_neg_X_succ_right]; simp only [map_mul, map_add, map_sub]; ring

private lemma natDegree_ascPochhammer_comp_neg_X (k : ℕ) :
    ((ascPochhammer ℝ k).comp (-X)).natDegree = k := by
  rw [natDegree_comp, ascPochhammer_natDegree, natDegree_neg, natDegree_X, mul_one]

private lemma leadingCoeff_ascPochhammer_comp_neg_X (k : ℕ) :
    ((ascPochhammer ℝ k).comp (-X)).leadingCoeff = (-1 : ℝ) ^ k := by
  rw [leadingCoeff_comp (by simp), (monic_ascPochhammer ℝ k).leadingCoeff, one_mul,
    ascPochhammer_natDegree, leadingCoeff_neg, leadingCoeff_X]

private lemma degree_ascPochhammer_comp_neg_X (k : ℕ) :
    ((ascPochhammer ℝ k).comp (-X)).degree = k := by
  have hne : (ascPochhammer ℝ k).comp (-X) ≠ 0 := fun h0 ↦ by
    have hlc := leadingCoeff_ascPochhammer_comp_neg_X k
    rw [h0, leadingCoeff_zero] at hlc
    exact pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0) hlc.symm
  rw [degree_eq_natDegree hne, natDegree_ascPochhammer_comp_neg_X]

private lemma degree_sum_C_mul_ascPochhammer_comp_neg_X_le (c : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ range (m + 1), C (c k) * (ascPochhammer ℝ k).comp (-X)).degree ≤ m := by
  refine (degree_sum_le (range (m + 1)) _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hkm : (k : WithBot ℕ) ≤ m := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hk))
  exact (degree_mul_le _ _).trans
    ((add_le_add degree_C_le (degree_ascPochhammer_comp_neg_X k).le).trans (by simpa using hkm))

private lemma coeff_sum_C_mul_ascPochhammer_comp_neg_X_self (c : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ range (m + 1), C (c k) * (ascPochhammer ℝ k).comp (-X)).coeff m =
      c m * (-1 : ℝ) ^ m := by
  have hself : ((ascPochhammer ℝ m).comp (-X)).coeff m = (-1 : ℝ) ^ m := by
    rw [← leadingCoeff_ascPochhammer_comp_neg_X, ← coeff_natDegree,
      natDegree_ascPochhammer_comp_neg_X]
  rw [poly_coeff_sum, sum_eq_single m]
  · rw [coeff_C_mul, hself]
  · intro k hk hkm
    have hlt : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hk)) hkm
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt
      (by rw [natDegree_ascPochhammer_comp_neg_X]; exact hlt), mul_zero]
  · intro hm; exact absurd (mem_range.mpr (Nat.lt_succ_self m)) hm

private lemma eval_zero_sum_C_mul_ascPochhammer_comp_neg_X (c : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ range (m + 1), C (c k) * (ascPochhammer ℝ k).comp (-X)).eval 0 = c 0 := by
  rw [poly_eval_sum, sum_eq_single 0]
  · simp
  · intro k _ hk0; simp [ascPochhammer_ne_zero_eval_zero (S := ℝ) hk0]
  · intro h0; exact absurd (mem_range.mpr (Nat.succ_pos m)) h0

private lemma ascPochhammer_eval_neg_natCast_self (m : ℕ) :
    (ascPochhammer ℝ m).eval (-(m : ℝ)) = (-1 : ℝ) ^ m * (m.factorial : ℝ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer ℝ (m : ℝ) m,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]

private lemma cancel_neg_natCast_factorial (u d : ℝ) (m : ℕ) :
    ((ascPochhammer ℝ m).eval (-(m : ℝ)) * u / (d * (m.factorial : ℝ))) * (-1 : ℝ) ^ m = u / d := by
  rw [ascPochhammer_eval_neg_natCast_self]
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; simp
  calc
    ((-1 : ℝ) ^ m * (m.factorial : ℝ) * u / (d * (m.factorial : ℝ))) * (-1 : ℝ) ^ m
        = (((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * u * (m.factorial : ℝ)) / (d * (m.factorial : ℝ)) := by
          ring
    _ = u / d := by rw [hsign, one_mul, mul_div_mul_right _ _ hfac]

private lemma ascPochhammer_eval_neg_natCast_ne_zero {m N : ℕ} (hm : m ≤ N) :
    (ascPochhammer ℝ m).eval (-(N : ℝ)) ≠ 0 := fun h0 ↦ by
  rw [ascPochhammer_eval_eq_zero_iff] at h0
  rcases h0 with ⟨j, hjm, hj⟩
  have h2 : N = j := Nat.cast_injective (by linarith : (N : ℝ) = (j : ℝ))
  omega

private lemma ascPochhammer_eval_ne_zero_of_le {u : ℝ} {k m : ℕ} (hkm : k ≤ m)
    (hu : (ascPochhammer ℝ m).eval u ≠ 0) : (ascPochhammer ℝ k).eval u ≠ 0 := fun hk0 ↦ by
  apply hu; rw [ascPochhammer_eval_eq_zero_iff] at hk0 ⊢
  rcases hk0 with ⟨j, hjk, hj⟩
  exact ⟨j, lt_of_lt_of_le hjk hkm, hj⟩

private lemma ascPochhammer_factor_ne_zero {u : ℝ} {j m : ℕ} (hjm : j < m)
    (hu : (ascPochhammer ℝ m).eval u ≠ 0) : u + (j : ℝ) ≠ 0 := fun h0 ↦ by
  apply hu; rw [ascPochhammer_eval_eq_zero_iff]; exact ⟨j, hjm, by linarith⟩

end Helpers

/-! ### 1. Single-Variable Hahn Polynomials -/

/-- The single-variable Hahn polynomial `H_m(X; a, b, N) ∈ ℝ[X]` defined in the falling-factorial
basis `(-X)_k` by `∑ k ∈ range (m + 1), ((-m)_k (m + a + b - 1)_k / ((a)_k (-N)_k k!)) (-X)_k`. -/
noncomputable def hahnPoly (a b N : ℝ) (m : ℕ) : ℝ[X] :=
  ∑ k ∈ range (m + 1),
    C (((ascPochhammer ℝ k).eval (-(m : ℝ)) * (ascPochhammer ℝ k).eval ((m : ℝ) + a + b - 1)) /
      ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (-N) * (k.factorial : ℝ))) *
      (ascPochhammer ℝ k).comp (-X)

/-- Definitional expansion of `hahnPoly`. -/
theorem hahnPoly_def (a b N : ℝ) (m : ℕ) :
    hahnPoly a b N m =
      ∑ k ∈ range (m + 1),
        C (((ascPochhammer ℝ k).eval (-(m : ℝ)) * (ascPochhammer ℝ k).eval ((m : ℝ) + a + b - 1)) /
          ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (-N) * (k.factorial : ℝ))) *
          (ascPochhammer ℝ k).comp (-X) := rfl

/-- The degree-`0` Hahn polynomial is identically `1`. -/
@[simp, grind =] theorem hahnPoly_zero (a b N : ℝ) : hahnPoly a b N 0 = 1 := by simp [hahnPoly_def]

/-- For nonzero `a` and `N`, the degree-`1` Hahn polynomial is `1 - ((a + b) / (a * N)) X`. -/
theorem hahnPoly_one {a b N : ℝ} (ha : a ≠ 0) (hN : N ≠ 0) :
    hahnPoly a b N 1 = 1 - C ((a + b) / (a * N)) * X := by
  rw [hahnPoly_def, sum_range_succ, sum_range_one]
  simp only [ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
    map_one, one_comp, ascPochhammer_one, eval_X, Nat.factorial_one, X_comp]
  rw [show (-(1 : ℝ) * (1 + a + b - 1)) / (a * -N) = (a + b) / (a * N) by field_simp [ha, hN]; ring]
  ring

/-- Pointwise evaluation of `hahnPoly a b N m` at `x : ℝ`. -/
theorem eval_hahnPoly (a b N x : ℝ) (m : ℕ) :
    (hahnPoly a b N m).eval x =
      ∑ k ∈ range (m + 1),
        ((ascPochhammer ℝ k).eval (-(m : ℝ)) * (ascPochhammer ℝ k).eval ((m : ℝ) + a + b - 1) *
          (ascPochhammer ℝ k).eval (-x)) /
          ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (-N) * (k.factorial : ℝ)) := by
  rw [hahnPoly_def, poly_eval_sum]
  exact sum_congr rfl fun k _ ↦ by
    rw [eval_mul, eval_C, eval_comp, eval_neg, eval_X, div_mul_eq_mul_div]

/-- Every Hahn polynomial takes the value `1` at `x = 0`. -/
@[simp, grind =] theorem eval_zero_hahnPoly (a b N : ℝ) (m : ℕ) :
    (hahnPoly a b N m).eval 0 = 1 := by
  rw [hahnPoly_def, eval_zero_sum_C_mul_ascPochhammer_comp_neg_X]; simp

/-- Representation of `(hahnPoly a b N m).eval x` as the terminating `₃F₂(1)` hypergeometric sum. -/
theorem eval_hahnPoly_eq_terminatingGeneralized (a b N x : ℝ) (m : ℕ) :
    (hahnPoly a b N m).eval x =
      Hypergeometric.terminatingGeneralized m ![-(m : ℝ), (m : ℝ) + a + b - 1, -x] ![a, -N] 1 := by
  rw [eval_hahnPoly, Hypergeometric.terminatingGeneralized_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]; ring

/-- Representation of `(hahnPoly a b N m).eval x` as the generalized hypergeometric series
`₃F₂(-m, m + a + b - 1, -x; a, -N; 1)`. -/
theorem eval_hahnPoly_eq_generalized (a b N x : ℝ) (m : ℕ) :
    (hahnPoly a b N m).eval x =
      Hypergeometric.generalized ![-(m : ℝ), (m : ℝ) + a + b - 1, -x] ![a, -N] 1 := by
  rw [eval_hahnPoly_eq_terminatingGeneralized]
  exact Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) ![a, -N] 1 rfl

/-- Degree upper bound `(hahnPoly a b N m).degree ≤ m`. -/
theorem degree_hahnPoly_le (a b N : ℝ) (m : ℕ) : (hahnPoly a b N m).degree ≤ m :=
  degree_sum_C_mul_ascPochhammer_comp_neg_X_le _ m

/-- Natural-degree upper bound `(hahnPoly a b N m).natDegree ≤ m`. -/
theorem natDegree_hahnPoly_le (a b N : ℝ) (m : ℕ) : (hahnPoly a b N m).natDegree ≤ m :=
  natDegree_le_of_degree_le (degree_hahnPoly_le a b N m)

/-- Exact coefficient of `X ^ m` in `hahnPoly a b N m`. -/
theorem coeff_hahnPoly_self (a b N : ℝ) (m : ℕ) :
    (hahnPoly a b N m).coeff m =
      (ascPochhammer ℝ m).eval ((m : ℝ) + a + b - 1) /
        ((ascPochhammer ℝ m).eval a * (ascPochhammer ℝ m).eval (-N)) := by
  rw [hahnPoly_def, coeff_sum_C_mul_ascPochhammer_comp_neg_X_self]
  exact cancel_neg_natCast_factorial _ _ m

/-- For `0 < a`, `0 < b`, and `m ≤ N`, `hahnPoly a b N m` has exact degree `m`. -/
theorem natDegree_hahnPoly {a b : ℝ} {N m : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : m ≤ N) :
    (hahnPoly a b (N : ℝ) m).natDegree = m := by
  cases m with
  | zero => simp
  | succ m =>
    apply le_antisymm (natDegree_hahnPoly_le a b (N : ℝ) (m + 1))
    refine le_natDegree_of_ne_zero ?_
    rw [coeff_hahnPoly_self]
    have hnum : (ascPochhammer ℝ (m + 1)).eval (((m + 1 : ℕ) : ℝ) + a + b - 1) ≠ 0 :=
      (ascPochhammer_pos (m + 1) _ (by push_cast; linarith)).ne'
    exact div_ne_zero hnum (mul_ne_zero (ascPochhammer_pos (m + 1) a ha).ne'
      (ascPochhammer_eval_neg_natCast_ne_zero hm))

/-- Every Hahn polynomial `hahnPoly a b N m` is nonzero (since it evaluates to `1` at `0`). -/
theorem hahnPoly_ne_zero (a b N : ℝ) (m : ℕ) : hahnPoly a b N m ≠ 0 := fun h0 ↦ by
  have h1 := eval_zero_hahnPoly a b N m
  rw [h0, eval_zero] at h1; norm_num at h1

/-! ### 2. Shift Relations and the Hahn Difference Equation -/

/-- The single-variable Hahn difference operator on `ℝ[X]`, sending `p` to
`(N - X)(X + a)(p(X) - p(X + 1)) + X(N - X + b)(p(X) - p(X - 1))`. -/
noncomputable def univariateHahnDiffOp (a b N : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p :=
    (C N - X) * (X + C a) * (p - p.comp (X + 1)) +
      X * (C N - X + C b) * (p - p.comp (X - 1))
  map_add' p q := by simp only [add_comp]; ring
  map_smul' r p := by simp only [smul_eq_C_mul, mul_comp, C_comp, RingHom.id_apply]; ring

/-- Application formula for `univariateHahnDiffOp`. -/
theorem univariateHahnDiffOp_apply (a b N : ℝ) (p : ℝ[X]) :
    univariateHahnDiffOp a b N p =
      (C N - X) * (X + C a) * (p - p.comp (X + 1)) +
        X * (C N - X + C b) * (p - p.comp (X - 1)) := rfl

/-- Pointwise evaluation of `univariateHahnDiffOp a b N p` at `x : ℝ`. -/
theorem eval_univariateHahnDiffOp (a b N x : ℝ) (p : ℝ[X]) :
    (univariateHahnDiffOp a b N p).eval x =
      (N - x) * (x + a) * (p.eval x - p.eval (x + 1)) +
        x * (N - x + b) * (p.eval x - p.eval (x - 1)) := by
  simp [univariateHahnDiffOp_apply, eval_comp]

/-- Factorized form `(B(X) - D(X) e^{-∂})(1 - e^{∂})` of `univariateHahnDiffOp`. -/
theorem univariateHahnDiffOp_eq_factored (a b N : ℝ) (p : ℝ[X]) :
    univariateHahnDiffOp a b N p =
      (C N - X) * (X + C a) * (p - p.comp (X + 1)) -
        X * (C N - X + C b) * (p - p.comp (X + 1)).comp (X - 1) := by
  have hshift : (p.comp (X + 1)).comp (X - 1) = p := by
    rw [comp_assoc, add_comp, X_comp, one_comp, sub_add_cancel, comp_X]
  rw [univariateHahnDiffOp_apply, sub_comp, hshift]; ring

/-- Repaired forward-shift relation for single-variable Hahn polynomials in `ℝ[X]`:
`H_m(X; a, b, N) - H_m(X + 1; a, b, N)` equals
`(m (m + a + b - 1) / (a N)) H_{m - 1}(X; a + 1, b + 1, N - 1)`. -/
theorem hahnPoly_forward_shift (a b N : ℝ) (m : ℕ) :
    hahnPoly a b N m - (hahnPoly a b N m).comp (X + 1) =
      C ((m : ℝ) * ((m : ℝ) + a + b - 1) / (a * N)) *
        hahnPoly (a + 1) (b + 1) (N - 1) (m - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [hahnPoly_def, hahnPoly_def, Polynomial.sum_comp, ← sum_sub_distrib, sum_range_succ']
    simp only [ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
      map_one, one_comp, sub_self, add_zero, Nat.add_sub_cancel]
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_comp, C_comp, ← mul_sub, ascPochhammer_comp_neg_X_sub_comp_add_one, ← mul_assoc,
      ← mul_assoc, ← C_mul, ← C_mul]
    congr 2
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [eval_ascPochhammer_succ_left j (-((m + 1 : ℕ) : ℝ)),
      show -((m + 1 : ℕ) : ℝ) + 1 = -(m : ℝ) by push_cast; ring,
      eval_ascPochhammer_succ_left j (((m + 1 : ℕ) : ℝ) + a + b - 1),
      show ((m + 1 : ℕ) : ℝ) + a + b - 1 + 1 = (m : ℝ) + (a + 1) + (b + 1) - 1 by push_cast; ring,
      eval_ascPochhammer_succ_left j a, eval_ascPochhammer_succ_left j (-N),
      show -N + 1 = -(N - 1) by ring, Nat.factorial_succ, Nat.cast_mul]
    set u := (ascPochhammer ℝ j).eval (-(m : ℝ)) *
      (ascPochhammer ℝ j).eval ((m : ℝ) + (a + 1) + (b + 1) - 1)
    set v := (ascPochhammer ℝ j).eval (a + 1) * (ascPochhammer ℝ j).eval (-(N - 1)) *
      (j.factorial : ℝ)
    have hnum : (-((m + 1 : ℕ) : ℝ) * (ascPochhammer ℝ j).eval (-(m : ℝ)) *
        ((((m + 1 : ℕ) : ℝ) + a + b - 1) *
          (ascPochhammer ℝ j).eval ((m : ℝ) + (a + 1) + (b + 1) - 1))) * ((j + 1 : ℕ) : ℝ) =
        (-(((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + a + b - 1)) * u) * ((j + 1 : ℕ) : ℝ) := by ring
    have hden : a * (ascPochhammer ℝ j).eval (a + 1) * (-N * (ascPochhammer ℝ j).eval (-(N - 1))) *
        (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ)) = (-(a * N) * v) * ((j + 1 : ℕ) : ℝ) := by ring
    rw [div_mul_eq_mul_div, hnum, hden, mul_div_mul_right _ _ hj1, mul_div_mul_comm, neg_div_neg_eq]

/-- Pointwise evaluation of the forward-shift relation `hahnPoly_forward_shift`. -/
theorem eval_hahnPoly_sub_eval_add_one (a b N x : ℝ) (m : ℕ) :
    (hahnPoly a b N m).eval x - (hahnPoly a b N m).eval (x + 1) =
      ((m : ℝ) * ((m : ℝ) + a + b - 1) / (a * N)) *
        (hahnPoly (a + 1) (b + 1) (N - 1) (m - 1)).eval x := by
  simpa [eval_comp] using congrArg (eval x) (hahnPoly_forward_shift a b N m)

/-- Concrete counterexample showing that the literal backward difference
`H_m(x; a, b, N) - H_m(x - 1; a, b, N)` in the preprint's forward-shift equation disagrees with
`(m (m + a + b - 1) / (a N)) H_{m - 1}(x; a + 1, b + 1, N - 1)` at
`(a, b, N, m, x) = (1, 1, 3, 1, 1)`. -/
theorem hahnPoly_forward_shift_paper_disproof :
    (hahnPoly 1 1 3 1).eval 1 - (hahnPoly 1 1 3 1).eval (1 - 1) ≠
      ((1 : ℝ) * (1 + 1 + 1 - 1) / (1 * 3)) * (hahnPoly 2 2 2 0).eval 1 := by
  rw [hahnPoly_one (by norm_num) (by norm_num), hahnPoly_zero]; norm_num

/-- Backward-shift relation for single-variable Hahn polynomials in `ℝ[X]`, valid whenever
`(a)_{m + 1} ≠ 0` and `(-N)_{m + 1} ≠ 0`. -/
theorem hahnPoly_backward_shift (a b N : ℝ) (m : ℕ)
    (ha : (ascPochhammer ℝ (m + 1)).eval a ≠ 0)
    (hN : (ascPochhammer ℝ (m + 1)).eval (-N) ≠ 0) :
    (C N - X) * (X + C a) * hahnPoly (a + 1) (b + 1) (N - 1) m -
      X * (C N - X + C b) * (hahnPoly (a + 1) (b + 1) (N - 1) m).comp (X - 1) =
        C (a * N) * hahnPoly a b N (m + 1) := by
  let d : ℕ → ℝ := fun k ↦
    ((ascPochhammer ℝ k).eval (-(m : ℝ)) *
        (ascPochhammer ℝ k).eval ((m : ℝ) + (a + 1) + (b + 1) - 1)) /
      ((ascPochhammer ℝ k).eval (a + 1) * (ascPochhammer ℝ k).eval (-(N - 1)) * (k.factorial : ℝ))
  let c : ℕ → ℝ := fun k ↦
    ((ascPochhammer ℝ k).eval (-((m + 1 : ℕ) : ℝ)) *
        (ascPochhammer ℝ k).eval (((m + 1 : ℕ) : ℝ) + a + b - 1)) /
      ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (-N) * (k.factorial : ℝ))
  have hd_last : d (m + 1) = 0 := by
    simp only [d, ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_succ_self m), zero_mul, zero_div]
  have hlhs :
      (C N - X) * (X + C a) * hahnPoly (a + 1) (b + 1) (N - 1) m -
        X * (C N - X + C b) * (hahnPoly (a + 1) (b + 1) (N - 1) m).comp (X - 1) =
      (∑ k ∈ range (m + 1), C (d k * ((N - k) * (a + k))) * (ascPochhammer ℝ k).comp (-X)) +
        ∑ k ∈ range (m + 1), C (d k * (a + b + k)) * (ascPochhammer ℝ (k + 1)).comp (-X) := by
    rw [hahnPoly_def, Polynomial.sum_comp, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_comp, C_comp]
    calc
      (C N - X) * (X + C a) * (C (d k) * (ascPochhammer ℝ k).comp (-X)) -
          X * (C N - X + C b) * (C (d k) * ((ascPochhammer ℝ k).comp (-X)).comp (X - 1))
          = C (d k) * ((C N - X) * (X + C a) * (ascPochhammer ℝ k).comp (-X) -
              X * (C N - X + C b) * ((ascPochhammer ℝ k).comp (-X)).comp (X - 1)) := by ring
      _ = C (d k * ((N - k) * (a + k))) * (ascPochhammer ℝ k).comp (-X) +
            C (d k * (a + b + k)) * (ascPochhammer ℝ (k + 1)).comp (-X) := by
        rw [backwardOp_ascPochhammer_comp_neg_X]; simp only [map_mul]; ring
  have hsum1 :
      ∑ k ∈ range (m + 1), C (d k * ((N - k) * (a + k))) * (ascPochhammer ℝ k).comp (-X) =
        C (d 0 * (N * a)) * (ascPochhammer ℝ 0).comp (-X) +
          ∑ j ∈ range (m + 1),
            C (d (j + 1) * ((N - ((j + 1 : ℕ) : ℝ)) * (a + ((j + 1 : ℕ) : ℝ)))) *
              (ascPochhammer ℝ (j + 1)).comp (-X) := by
    have hpad : ∑ k ∈ range (m + 2), C (d k * ((N - k) * (a + k))) * (ascPochhammer ℝ k).comp (-X) =
        ∑ k ∈ range (m + 1), C (d k * ((N - k) * (a + k))) * (ascPochhammer ℝ k).comp (-X) := by
      rw [sum_range_succ, hd_last]; simp
    rw [← hpad, sum_range_succ', add_comm]
    simp only [Nat.cast_zero, sub_zero, add_zero]
  have hrhs : C (a * N) * hahnPoly a b N (m + 1) =
      C (a * N) * (C (c 0) * (ascPochhammer ℝ 0).comp (-X)) +
        ∑ j ∈ range (m + 1), C (a * N) * (C (c (j + 1)) * (ascPochhammer ℝ (j + 1)).comp (-X)) := by
    rw [hahnPoly_def, mul_sum, sum_range_succ', add_comm]
  rw [hlhs, hsum1, add_assoc, ← sum_add_distrib, hrhs]
  congr 1
  · simp [d, c]; ring
  · refine sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m + 1 := mem_range.mp hj
    rw [← add_mul, ← map_add, ← mul_assoc (C (a * N)), ← C_mul]
    congr 2
    have ha0 : a ≠ 0 := by simpa using ascPochhammer_factor_ne_zero (Nat.succ_pos m) ha
    have hN0 : N ≠ 0 := by simpa using ascPochhammer_factor_ne_zero (Nat.succ_pos m) hN
    have ha_j : (ascPochhammer ℝ j).eval (a + 1) ≠ 0 :=
      right_ne_zero_of_mul (eval_ascPochhammer_succ_left j a ▸
        ascPochhammer_eval_ne_zero_of_le (Nat.succ_le_of_lt hjm) ha)
    have hN_j : (ascPochhammer ℝ j).eval (-(N - 1)) ≠ 0 := by
      have hle := ascPochhammer_eval_ne_zero_of_le (Nat.succ_le_of_lt hjm) hN
      rw [eval_ascPochhammer_succ_left, show -N + 1 = -(N - 1) by ring] at hle
      exact right_ne_zero_of_mul hle
    have hjfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hterm1 :
        d (j + 1) * ((N - ((j + 1 : ℕ) : ℝ)) * (a + ((j + 1 : ℕ) : ℝ))) =
          -(((ascPochhammer ℝ j).eval (-(m : ℝ)) * (-(m : ℝ) + (j : ℝ))) *
            ((ascPochhammer ℝ j).eval ((m : ℝ) + (a + 1) + (b + 1) - 1) *
              ((m : ℝ) + (a + 1) + (b + 1) - 1 + (j : ℝ)))) /
            ((ascPochhammer ℝ j).eval (a + 1) * (ascPochhammer ℝ j).eval (-(N - 1)) *
              (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ))) := by
      by_cases hjlt : j < m
      · have haj1 : a + 1 + (j : ℝ) ≠ 0 := fun h0 ↦ by
          have h := ascPochhammer_factor_ne_zero (by omega : j + 1 < m + 1) ha
          push_cast at h; exact h (by linarith)
        have hNj1 : -(N - 1) + (j : ℝ) ≠ 0 := fun h0 ↦ by
          have h := ascPochhammer_factor_ne_zero (by omega : j + 1 < m + 1) hN
          push_cast at h; exact h (by linarith)
        simp only [d, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
        field_simp [ha_j, hN_j, hjfac, hj1, haj1, hNj1]; push_cast; ring
      · obtain rfl : j = m := by omega
        simp [hd_last]
    have hterm2 :
        a * N * c (j + 1) =
          -((-((m + 1 : ℕ) : ℝ) * (ascPochhammer ℝ j).eval (-(m : ℝ))) *
            ((((m + 1 : ℕ) : ℝ) + a + b - 1) *
              (ascPochhammer ℝ j).eval ((m : ℝ) + (a + 1) + (b + 1) - 1))) /
            ((ascPochhammer ℝ j).eval (a + 1) * (ascPochhammer ℝ j).eval (-(N - 1)) *
              (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ))) := by
      simp only [c]
      rw [eval_ascPochhammer_succ_left j (-((m + 1 : ℕ) : ℝ)),
        show -((m + 1 : ℕ) : ℝ) + 1 = -(m : ℝ) by push_cast; ring,
        eval_ascPochhammer_succ_left j (((m + 1 : ℕ) : ℝ) + a + b - 1),
        show (((m + 1 : ℕ) : ℝ) + a + b - 1) + 1 = (m : ℝ) + (a + 1) + (b + 1) - 1 by
          push_cast; ring,
        eval_ascPochhammer_succ_left j a, eval_ascPochhammer_succ_left j (-N),
        show -N + 1 = -(N - 1) by ring, Nat.factorial_succ, Nat.cast_mul]
      field_simp [ha0, hN0, ha_j, hN_j, hjfac, hj1]
    rw [hterm1, hterm2]; simp only [d]
    field_simp [ha_j, hN_j, hjfac, hj1]; push_cast; ring

/-- Backward-shift relation specialized to `0 < a` and `m + 1 ≤ N`. -/
theorem hahnPoly_backward_shift_of_pos {a : ℝ} (b : ℝ) {N m : ℕ} (ha : 0 < a) (hm : m + 1 ≤ N) :
    (C (N : ℝ) - X) * (X + C a) * hahnPoly (a + 1) (b + 1) ((N : ℝ) - 1) m -
      X * (C (N : ℝ) - X + C b) * (hahnPoly (a + 1) (b + 1) ((N : ℝ) - 1) m).comp (X - 1) =
        C (a * (N : ℝ)) * hahnPoly a b (N : ℝ) (m + 1) :=
  hahnPoly_backward_shift a b (N : ℝ) m (ascPochhammer_pos (m + 1) a ha).ne'
    (ascPochhammer_eval_neg_natCast_ne_zero hm)

/-- Pointwise evaluation of the backward-shift relation for Hahn polynomials. -/
theorem eval_hahnPoly_backward_shift (a b N x : ℝ) (m : ℕ)
    (ha : (ascPochhammer ℝ (m + 1)).eval a ≠ 0)
    (hN : (ascPochhammer ℝ (m + 1)).eval (-N) ≠ 0) :
    (N - x) * (x + a) * (hahnPoly (a + 1) (b + 1) (N - 1) m).eval x -
      x * (N - x + b) * (hahnPoly (a + 1) (b + 1) (N - 1) m).eval (x - 1) =
        a * N * (hahnPoly a b N (m + 1)).eval x := by
  simpa [eval_comp] using congrArg (eval x) (hahnPoly_backward_shift a b N m ha hN)

/-- The Hahn difference equation in `ℝ[X]`: `hahnPoly a b N m` is an eigenpolynomial of
`univariateHahnDiffOp a b N` with eigenvalue `m (m + a + b - 1)` whenever `(a)_m ≠ 0` and
`(-N)_m ≠ 0`. -/
theorem univariateHahnDiffOp_hahnPoly (a b N : ℝ) (m : ℕ)
    (ha : (ascPochhammer ℝ m).eval a ≠ 0)
    (hN : (ascPochhammer ℝ m).eval (-N) ≠ 0) :
    univariateHahnDiffOp a b N (hahnPoly a b N m) =
      C ((m : ℝ) * ((m : ℝ) + a + b - 1)) * hahnPoly a b N m := by
  cases m with
  | zero => simp [univariateHahnDiffOp_apply]
  | succ m =>
    have ha0 : a ≠ 0 := by simpa using ascPochhammer_factor_ne_zero (Nat.succ_pos m) ha
    have hN0 : N ≠ 0 := by simpa using ascPochhammer_factor_ne_zero (Nat.succ_pos m) hN
    rw [univariateHahnDiffOp_eq_factored, hahnPoly_forward_shift]
    simp only [Nat.add_sub_cancel, mul_comp, C_comp]
    set κ := ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + a + b - 1) / (a * N)
    calc
      (C N - X) * (X + C a) * (C κ * hahnPoly (a + 1) (b + 1) (N - 1) m) -
          X * (C N - X + C b) * (C κ * (hahnPoly (a + 1) (b + 1) (N - 1) m).comp (X - 1))
          = C κ * ((C N - X) * (X + C a) * hahnPoly (a + 1) (b + 1) (N - 1) m -
              X * (C N - X + C b) * (hahnPoly (a + 1) (b + 1) (N - 1) m).comp (X - 1)) := by ring
      _ = C (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + a + b - 1)) *
            hahnPoly a b N (m + 1) := by
          rw [hahnPoly_backward_shift a b N m ha hN, ← mul_assoc, ← C_mul,
            div_mul_cancel₀ _ (mul_ne_zero ha0 hN0)]

/-- The Hahn difference equation specialized to `0 < a` and `m ≤ N`. -/
theorem univariateHahnDiffOp_hahnPoly_of_pos {a : ℝ} (b : ℝ) {N m : ℕ}
    (ha : 0 < a) (hm : m ≤ N) :
    univariateHahnDiffOp a b (N : ℝ) (hahnPoly a b (N : ℝ) m) =
      C ((m : ℝ) * ((m : ℝ) + a + b - 1)) * hahnPoly a b (N : ℝ) m :=
  univariateHahnDiffOp_hahnPoly a b (N : ℝ) m (ascPochhammer_pos m a ha).ne'
    (ascPochhammer_eval_neg_natCast_ne_zero hm)

/-- Pointwise form of the single-variable Hahn difference equation. -/
theorem eval_univariateHahnDiffOp_hahnPoly (a b N x : ℝ) (m : ℕ)
    (ha : (ascPochhammer ℝ m).eval a ≠ 0)
    (hN : (ascPochhammer ℝ m).eval (-N) ≠ 0) :
    (N - x) * (x + a) * ((hahnPoly a b N m).eval x - (hahnPoly a b N m).eval (x + 1)) +
      x * (N - x + b) * ((hahnPoly a b N m).eval x - (hahnPoly a b N m).eval (x - 1)) =
        (m : ℝ) * ((m : ℝ) + a + b - 1) * (hahnPoly a b N m).eval x := by
  simpa [eval_univariateHahnDiffOp] using
    congrArg (eval x) (univariateHahnDiffOp_hahnPoly a b N m ha hN)

end Papers.arxiv_2305_09170
