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

public import Papers.arxiv_2305_09170.UnivariateHahn
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

/-!
# Spectral Factorization, Shape Invariance, and Rodrigues Formula for Hahn Polynomials

This module formalizes the hypergeometric binomial weight (`hahnBinomialWeight`), discrete
orthogonality, bidiagonal factorization (`hahnFactorOp`, `hahnSymMatrixOp`), shape invariance,
and Rodrigues raising operators (`hahnRodriguesOp`) for single-variable Hahn polynomials from
Sec. 3.1 of `arXiv:2305.09170v3` under standard Lean axioms.

## Main declarations

* `hahnBinomialWeight`, `hahnBinomialWeight_def`, `hahnBinomialWeight_eq_factorial`,
  `hahnBinomialWeight_pos`, `sum_hahnBinomialWeight_eq_one`, `hahnBinomialWeight_detailed_balance`,
  `sum_eval_univariateHahnDiffOp_mul_hahnBinomialWeight_eq_dirichlet`,
  `sum_eval_univariateHahnDiffOp_mul_hahnBinomialWeight_symm`,
  `sum_hahnPoly_mul_hahnPoly_hahnBinomialWeight_eq_zero`.
* `hahnFactorOp`, `hahnFactorOp_apply`, `adjoint_hahnFactorOp_apply`, `hahnSymMatrixOp`,
  `hahnSymMatrixOp_def`, `isSymmetric_hahnSymMatrixOp`, `inner_self_hahnSymMatrixOp_nonneg`,
  `hahnEigenvector`, `hahnEigenvector_apply`, `hahnSymMatrixOp_mul_sqrt_hahnBinomialWeight`,
  `hahnSymMatrixOp_hahnEigenvector`, `hahnFactorOp_comp_adjoint`, `sum_hahnEigenvalue_step`,
  `hahnRodriguesOp`, `hahnRodriguesOp_zero`, `hahnRodriguesOp_succ`,
  `adjoint_hahnFactorOp_hahnEigenvector`, `hahnRodriguesOp_hahnEigenvector_zero`,
  `exists_pos_hahnRodriguesOp_hahnEigenvector_zero`.

## Source correspondence

* `arXiv:2305.09170v3`, Sec. 3.1 (`\label{sec:SHahn}`, `W_2`): `hahnBinomialWeight`,
  `hahnFactorOp`, `hahnSymMatrixOp`, `hahnEigenvector`, `hahnFactorOp_comp_adjoint`,
  `hahnRodriguesOp`, `hahnRodriguesOp_hahnEigenvector_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open Polynomial Finset
open scoped Nat

section Helpers

private lemma eval_ascPochhammer_succ_left (k : ℕ) (u : ℝ) :
    (ascPochhammer ℝ (k + 1)).eval u = u * (ascPochhammer ℝ k).eval (u + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp
private lemma ascPochhammer_eval_neg_natCast_ne_zero {m N : ℕ} (hm : m ≤ N) :
    (ascPochhammer ℝ m).eval (-(N : ℝ)) ≠ 0 := fun h0 ↦ by
  rw [ascPochhammer_eval_eq_zero_iff] at h0
  rcases h0 with ⟨j, hjm, hj⟩
  have h2 : N = j := Nat.cast_injective (by linarith : (N : ℝ) = (j : ℝ))
  omega
private lemma hahnBinomialWeight_shift_ratio (a b : ℝ) (N j : ℕ) (hj : j ≤ N)
    (ha : 0 < a) (hb : 0 < b) :
    ((N.choose j : ℝ) * (ascPochhammer ℝ j).eval (a + 1) *
        (ascPochhammer ℝ (N - j)).eval (b + 1) / (ascPochhammer ℝ N).eval (a + 1 + (b + 1))) =
      ((a + b) * (a + b + 1) / (a * b * ((N : ℝ) + 1) * (a + b + (N : ℝ) + 1))) *
        ((((N + 1 : ℕ) : ℝ) - (j : ℝ)) * ((j : ℝ) + a)) *
        (((N + 1).choose j : ℝ) * (ascPochhammer ℝ j).eval a *
          (ascPochhammer ℝ (N + 1 - j)).eval b / (ascPochhammer ℝ (N + 1)).eval (a + b)) := by
  have hden_L : (ascPochhammer ℝ N).eval (a + 1 + (b + 1)) ≠ 0 :=
    (ascPochhammer_pos N _ (by linarith)).ne'
  have hden_R1 : a * b * ((N : ℝ) + 1) * (a + b + (N : ℝ) + 1) ≠ 0 := by positivity
  have hden_R2 : (ascPochhammer ℝ (N + 1)).eval (a + b) ≠ 0 :=
    (ascPochhammer_pos (N + 1) _ (add_pos ha hb)).ne'
  have hchoose : ((N + 1).choose j : ℝ) * (((N + 1 : ℕ) : ℝ) - (j : ℝ)) =
      ((N : ℝ) + 1) * (N.choose j : ℝ) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hj)
    have h2 := Nat.choose_mul_factorial_mul_factorial hj
    have hfac1 : (N + 1 - j)! = (N + 1 - j) * (N - j)! := by
      rw [show N + 1 - j = (N - j) + 1 by omega, Nat.factorial_succ]
    have hpos : 0 < j ! * (N - j)! := Nat.mul_pos j.factorial_pos (N - j).factorial_pos
    have hnat : (N + 1).choose j * (N + 1 - j) = (N + 1) * N.choose j := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc
        (N + 1).choose j * (N + 1 - j) * (j ! * (N - j)!)
            = (N + 1).choose j * j ! * (N + 1 - j)! := by rw [hfac1]; ring
        _ = (N + 1)! := h1
        _ = (N + 1) * N ! := Nat.factorial_succ N
        _ = (N + 1) * N.choose j * (j ! * (N - j)!) := by rw [← h2]; ring
    have hcast := congrArg (Nat.cast : ℕ → ℝ) hnat
    push_cast [Nat.cast_sub (Nat.le_succ_of_le hj)] at hcast ⊢; linarith
  have ha_s : a * (ascPochhammer ℝ j).eval (a + 1) =
      (ascPochhammer ℝ j).eval a * ((j : ℝ) + a) := by
    rw [← eval_ascPochhammer_succ_left, ascPochhammer_succ_eval]; ring
  have hb_s : b * (ascPochhammer ℝ (N - j)).eval (b + 1) =
      (ascPochhammer ℝ (N + 1 - j)).eval b := by
    rw [show N + 1 - j = (N - j) + 1 by omega, eval_ascPochhammer_succ_left]
  have hab_s : (a + b) * (a + b + 1) * (ascPochhammer ℝ N).eval (a + 1 + (b + 1)) =
      (ascPochhammer ℝ (N + 1)).eval (a + b) * (a + b + (N : ℝ) + 1) := by
    have h1 : (ascPochhammer ℝ (N + 2)).eval (a + b) =
        (a + b) * (a + b + 1) * (ascPochhammer ℝ N).eval (a + 1 + (b + 1)) := by
      rw [eval_ascPochhammer_succ_left, eval_ascPochhammer_succ_left,
        show a + b + 1 + 1 = a + 1 + (b + 1) by ring]; ring
    have h2 : (ascPochhammer ℝ (N + 2)).eval (a + b) =
        (ascPochhammer ℝ (N + 1)).eval (a + b) * (a + b + (N : ℝ) + 1) := by
      rw [ascPochhammer_succ_eval]; push_cast; ring
    linarith
  rw [div_mul_eq_mul_div, div_mul_div_comm, div_eq_div_iff hden_L (mul_ne_zero hden_R1 hden_R2)]
  linear_combination
    (ascPochhammer ℝ (N + 1)).eval (a + b) * (ascPochhammer ℝ (N - j)).eval (b + 1) *
      (N.choose j : ℝ) * (a + b + (N : ℝ) + 1) * ((N : ℝ) + 1) * b * ha_s +
    (ascPochhammer ℝ (N + 1)).eval (a + b) * (ascPochhammer ℝ j).eval a * ((j : ℝ) + a) *
      (N.choose j : ℝ) * (a + b + (N : ℝ) + 1) * ((N : ℝ) + 1) * hb_s -
    (ascPochhammer ℝ (N + 1)).eval (a + b) * (ascPochhammer ℝ j).eval a * ((j : ℝ) + a) *
      (ascPochhammer ℝ (N + 1 - j)).eval b * (a + b + (N : ℝ) + 1) * hchoose -
    ((N + 1).choose j : ℝ) * (((N + 1 : ℕ) : ℝ) - (j : ℝ)) * (ascPochhammer ℝ j).eval a *
      ((j : ℝ) + a) * (ascPochhammer ℝ (N + 1 - j)).eval b * hab_s

private lemma sqrt_mul_inner_reassoc {B C P W : ℝ} (hB : 0 ≤ B) :
    √B * (P * (C * √B * W)) = C * (B * P) * W := by
  calc
    √B * (P * (C * √B * W)) = C * ((√B * √B) * P) * W := by ring
    _ = C * (B * P) * W := by rw [Real.mul_self_sqrt hB]

end Helpers

/-! ### 1. Hypergeometric Binomial Weight and Orthogonality -/

/-- The hypergeometric binomial weight `W_2(x; a, b, N) = C(N, x) (a)_x (b)_{N - x} / (a + b)_N`. -/
noncomputable def hahnBinomialWeight (a b : ℝ) (N x : ℕ) : ℝ :=
  (N.choose x : ℝ) * (ascPochhammer ℝ x).eval a * (ascPochhammer ℝ (N - x)).eval b /
    (ascPochhammer ℝ N).eval (a + b)

/-- Definitional expansion of `hahnBinomialWeight`. -/
theorem hahnBinomialWeight_def (a b : ℝ) (N x : ℕ) :
    hahnBinomialWeight a b N x =
      (N.choose x : ℝ) * (ascPochhammer ℝ x).eval a * (ascPochhammer ℝ (N - x)).eval b /
        (ascPochhammer ℝ N).eval (a + b) := rfl
/-- Factorial expression `N! / (x! (N - x)!) * ((a)_x (b)_{N - x} / (a + b)_N)` for
`hahnBinomialWeight a b N x` when `x ≤ N`. -/
theorem hahnBinomialWeight_eq_factorial (a b : ℝ) {N x : ℕ} (hx : x ≤ N) :
    hahnBinomialWeight a b N x =
      ((N.factorial : ℝ) / ((x.factorial : ℝ) * ((N - x).factorial : ℝ))) *
        (((ascPochhammer ℝ x).eval a * (ascPochhammer ℝ (N - x)).eval b) /
          (ascPochhammer ℝ N).eval (a + b)) := by
  have hcast : ((N.choose x * x.factorial * (N - x).factorial : ℕ) : ℝ) = (N.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hx
  push_cast at hcast
  have hx_ne : (x.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr x.factorial_ne_zero
  have hnx_ne : ((N - x).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (N - x).factorial_ne_zero
  rw [hahnBinomialWeight_def, show (N.choose x : ℝ) =
    (N.factorial : ℝ) / ((x.factorial : ℝ) * ((N - x).factorial : ℝ)) by
      rw [eq_div_iff (mul_ne_zero hx_ne hnx_ne)]; linarith]
  ring
/-- Positivity of `hahnBinomialWeight a b N x` for `0 < a`, `0 < b`, and `x ≤ N`. -/
theorem hahnBinomialWeight_pos {a b : ℝ} {N x : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : x ≤ N) :
    0 < hahnBinomialWeight a b N x :=
  div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hx)) (ascPochhammer_pos x a ha))
    (ascPochhammer_pos (N - x) b hb)) (ascPochhammer_pos N (a + b) (add_pos ha hb))
/-- Normalization `∑ x ∈ range (N + 1), hahnBinomialWeight a b N x = 1` for `0 < a` and `0 < b`. -/
theorem sum_hahnBinomialWeight_eq_one {a b : ℝ} (N : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∑ x ∈ range (N + 1), hahnBinomialWeight a b N x = 1 := by
  simp_rw [hahnBinomialWeight_def]
  rw [← sum_div, ← ascPochhammer_eval_add_eq_sum]
  exact div_self (ascPochhammer_pos N (a + b) (add_pos ha hb)).ne'
/-- Detailed balance `B(x) W_2(x) = D(x + 1) W_2(x + 1)` for `x < N`. -/
theorem hahnBinomialWeight_detailed_balance (a b : ℝ) {N x : ℕ} (hx : x < N) :
    ((N : ℝ) - (x : ℝ)) * ((x : ℝ) + a) * hahnBinomialWeight a b N x =
      ((x : ℝ) + 1) * ((N : ℝ) - ((x : ℝ) + 1) + b) * hahnBinomialWeight a b N (x + 1) := by
  simp only [hahnBinomialWeight_def]
  rw [mul_div_assoc', mul_div_assoc']
  congr 1
  have hchoose : (N.choose x : ℝ) * ((N : ℝ) - (x : ℝ)) =
      ((x : ℝ) + 1) * (N.choose (x + 1) : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ)
      (show N.choose x * (N - x) = (x + 1) * N.choose (x + 1) by
        linarith [Nat.choose_succ_right_eq N x])
    push_cast [Nat.cast_sub hx.le] at h; exact h
  have hpa : (ascPochhammer ℝ (x + 1)).eval a = (ascPochhammer ℝ x).eval a * ((x : ℝ) + a) := by
    rw [ascPochhammer_succ_eval]; ring
  have hpb : (ascPochhammer ℝ (N - x)).eval b =
      (ascPochhammer ℝ (N - (x + 1))).eval b * ((N : ℝ) - ((x : ℝ) + 1) + b) := by
    rw [show N - x = (N - (x + 1)) + 1 by omega, ascPochhammer_succ_eval,
      Nat.cast_sub (Nat.succ_le_of_lt hx)]
    push_cast; ring
  rw [hpa, hpb]
  linear_combination
    (ascPochhammer ℝ x).eval a * ((x : ℝ) + a) * (ascPochhammer ℝ (N - (x + 1))).eval b *
      ((N : ℝ) - ((x : ℝ) + 1) + b) * hchoose
/-- Dirichlet-form identity for the `W_2`-weighted inner product of `univariateHahnDiffOp`. -/
theorem sum_eval_univariateHahnDiffOp_mul_hahnBinomialWeight_eq_dirichlet
    (a b : ℝ) (N : ℕ) (p q : ℝ[X]) :
    ∑ x ∈ range (N + 1),
        (univariateHahnDiffOp a b (N : ℝ) p).eval (x : ℝ) * q.eval (x : ℝ) *
          hahnBinomialWeight a b N x =
      ∑ x ∈ range N,
        ((N : ℝ) - (x : ℝ)) * ((x : ℝ) + a) * hahnBinomialWeight a b N x *
          (p.eval (x : ℝ) - p.eval ((x : ℝ) + 1)) *
          (q.eval (x : ℝ) - q.eval ((x : ℝ) + 1)) := by
  have hsplit :
      ∑ x ∈ range (N + 1),
          (univariateHahnDiffOp a b (N : ℝ) p).eval (x : ℝ) * q.eval (x : ℝ) *
            hahnBinomialWeight a b N x =
        (∑ x ∈ range (N + 1),
            ((N : ℝ) - (x : ℝ)) * ((x : ℝ) + a) * hahnBinomialWeight a b N x *
              (p.eval (x : ℝ) - p.eval ((x : ℝ) + 1)) * q.eval (x : ℝ)) +
          ∑ x ∈ range (N + 1),
            (x : ℝ) * ((N : ℝ) - (x : ℝ) + b) * hahnBinomialWeight a b N x *
              (p.eval (x : ℝ) - p.eval ((x : ℝ) - 1)) * q.eval (x : ℝ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by rw [eval_univariateHahnDiffOp]; ring
  rw [hsplit, sum_range_succ, sum_range_succ']
  simp only [sub_self, zero_mul, add_zero, Nat.cast_zero]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x hx ↦ ?_
  have hdb := hahnBinomialWeight_detailed_balance a b (mem_range.mp hx)
  push_cast
  rw [show (x : ℝ) + 1 - 1 = (x : ℝ) by ring]
  linear_combination -(p.eval ((x : ℝ) + 1) - p.eval (x : ℝ)) * q.eval ((x : ℝ) + 1) * hdb
/-- Symmetry of `univariateHahnDiffOp` with respect to the `hahnBinomialWeight` inner product. -/
theorem sum_eval_univariateHahnDiffOp_mul_hahnBinomialWeight_symm
    (a b : ℝ) (N : ℕ) (p q : ℝ[X]) :
    ∑ x ∈ range (N + 1),
        (univariateHahnDiffOp a b (N : ℝ) p).eval (x : ℝ) * q.eval (x : ℝ) *
          hahnBinomialWeight a b N x =
      ∑ x ∈ range (N + 1),
        p.eval (x : ℝ) * (univariateHahnDiffOp a b (N : ℝ) q).eval (x : ℝ) *
          hahnBinomialWeight a b N x := by
  rw [sum_eval_univariateHahnDiffOp_mul_hahnBinomialWeight_eq_dirichlet a b N p q]
  have hcomm :
      ∑ x ∈ range (N + 1),
          p.eval (x : ℝ) * (univariateHahnDiffOp a b (N : ℝ) q).eval (x : ℝ) *
            hahnBinomialWeight a b N x =
        ∑ x ∈ range (N + 1),
          (univariateHahnDiffOp a b (N : ℝ) q).eval (x : ℝ) * p.eval (x : ℝ) *
            hahnBinomialWeight a b N x := sum_congr rfl fun _ _ ↦ by ring
  rw [hcomm, sum_eval_univariateHahnDiffOp_mul_hahnBinomialWeight_eq_dirichlet a b N q p]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Discrete orthogonality of single-variable Hahn polynomials with respect to
`hahnBinomialWeight a b N` for `0 < a`, `0 < b`, `m ≤ N`, `m' ≤ N`, and `m ≠ m'`. -/
theorem sum_hahnPoly_mul_hahnPoly_hahnBinomialWeight_eq_zero {a b : ℝ} {N m m' : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hm : m ≤ N) (hm' : m' ≤ N) (hne : m ≠ m') :
    ∑ x ∈ range (N + 1),
        (hahnPoly a b (N : ℝ) m).eval (x : ℝ) * (hahnPoly a b (N : ℝ) m').eval (x : ℝ) *
          hahnBinomialWeight a b N x = 0 := by
  let S : ℝ := ∑ x ∈ range (N + 1),
    (hahnPoly a b (N : ℝ) m).eval (x : ℝ) * (hahnPoly a b (N : ℝ) m').eval (x : ℝ) *
      hahnBinomialWeight a b N x
  have hsym := sum_eval_univariateHahnDiffOp_mul_hahnBinomialWeight_symm a b N
    (hahnPoly a b (N : ℝ) m) (hahnPoly a b (N : ℝ) m')
  rw [univariateHahnDiffOp_hahnPoly_of_pos b ha hm,
    univariateHahnDiffOp_hahnPoly_of_pos b ha hm'] at hsym
  have hlhs : ∑ x ∈ range (N + 1),
      (C ((m : ℝ) * ((m : ℝ) + a + b - 1)) * hahnPoly a b (N : ℝ) m).eval (x : ℝ) *
        (hahnPoly a b (N : ℝ) m').eval (x : ℝ) * hahnBinomialWeight a b N x =
      ((m : ℝ) * ((m : ℝ) + a + b - 1)) * S := by
    simp only [S, mul_sum, eval_mul, eval_C]; exact sum_congr rfl fun _ _ ↦ by ring
  have hrhs : ∑ x ∈ range (N + 1),
      (hahnPoly a b (N : ℝ) m).eval (x : ℝ) *
        (C ((m' : ℝ) * ((m' : ℝ) + a + b - 1)) * hahnPoly a b (N : ℝ) m').eval (x : ℝ) *
        hahnBinomialWeight a b N x =
      ((m' : ℝ) * ((m' : ℝ) + a + b - 1)) * S := by
    simp only [S, mul_sum, eval_mul, eval_C]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, hrhs] at hsym
  have heig_ne :
      (m : ℝ) * ((m : ℝ) + a + b - 1) - (m' : ℝ) * ((m' : ℝ) + a + b - 1) ≠ 0 := by
    rw [show (m : ℝ) * ((m : ℝ) + a + b - 1) - (m' : ℝ) * ((m' : ℝ) + a + b - 1) =
      ((m : ℝ) - (m' : ℝ)) * ((m : ℝ) + (m' : ℝ) + a + b - 1) by ring]
    have hsub : (m : ℝ) - (m' : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
    have hge : (1 : ℝ) ≤ (m : ℝ) + (m' : ℝ) := by exact_mod_cast (show 1 ≤ m + m' by omega)
    exact mul_ne_zero hsub (by linarith)
  exact (mul_eq_zero.mp (by linarith :
    ((m : ℝ) * ((m : ℝ) + a + b - 1) - (m' : ℝ) * ((m' : ℝ) + a + b - 1)) * S = 0)).resolve_left
    heig_ne

/-! ### 2. Bidiagonal Factorization, Shape Invariance, and Rodrigues Formula -/

/-- The bidiagonal factorization operator `A(a, b, N) : ℝ^{N + 1} → ℝ^N` sending `f` to
`i ↦ √((N - i)(i + a)) f(i) - √((i + 1)(N - i - 1 + b)) f(i + 1)`. -/
noncomputable def hahnFactorOp (a b : ℝ) (N : ℕ) :
    EuclideanSpace ℝ (Fin (N + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun f := WithLp.toLp 2 fun i : Fin N ↦
    √(((N : ℝ) - (i.1 : ℝ)) * ((i.1 : ℝ) + a)) * f i.castSucc -
      √(((i.1 : ℝ) + 1) * ((N : ℝ) - (i.1 : ℝ) - 1 + b)) * f i.succ
  map_add' f g := by ext i; simp only [PiLp.add_apply]; ring
  map_smul' r f := by ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Coordinate formula for `hahnFactorOp`. -/
theorem hahnFactorOp_apply (a b : ℝ) (N : ℕ) (f : EuclideanSpace ℝ (Fin (N + 1))) (i : Fin N) :
    hahnFactorOp a b N f i =
      √(((N : ℝ) - (i.1 : ℝ)) * ((i.1 : ℝ) + a)) * f i.castSucc -
        √(((i.1 : ℝ) + 1) * ((N : ℝ) - (i.1 : ℝ) - 1 + b)) * f i.succ := rfl
/-- Explicit coordinate formula for the Hilbert-space adjoint `A(a, b, N)ᵀ` of `hahnFactorOp`. -/
theorem adjoint_hahnFactorOp_apply (a b : ℝ) (N : ℕ) (g : EuclideanSpace ℝ (Fin N))
    (x : Fin (N + 1)) :
    LinearMap.adjoint (hahnFactorOp a b N) g x =
      (if h : x.1 < N then √(((N : ℝ) - (x.1 : ℝ)) * ((x.1 : ℝ) + a)) * g ⟨x.1, h⟩ else 0) -
        (if h : 0 < x.1 then
          √((x.1 : ℝ) * ((N : ℝ) - (x.1 : ℝ) + b)) * g ⟨x.1 - 1, by omega⟩
        else 0) := by
  let B : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
    { toFun := fun g ↦ WithLp.toLp 2 fun x : Fin (N + 1) ↦
        (if h : x.1 < N then √(((N : ℝ) - (x.1 : ℝ)) * ((x.1 : ℝ) + a)) * g ⟨x.1, h⟩ else 0) -
          (if h : 0 < x.1 then
            √((x.1 : ℝ) * ((N : ℝ) - (x.1 : ℝ) + b)) * g ⟨x.1 - 1, by omega⟩
          else 0)
      map_add' := fun g₁ g₂ ↦ by ext x; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun r g ↦ by
        ext x; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hadj : B = LinearMap.adjoint (hahnFactorOp a b N) := by
    rw [LinearMap.eq_adjoint_iff]
    intro g' f
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hL :
        ∑ x : Fin (N + 1), f x * B g' x =
          (∑ x : Fin (N + 1),
              (if h : x.1 < N then
                √(((N : ℝ) - (x.1 : ℝ)) * ((x.1 : ℝ) + a)) * g' ⟨x.1, h⟩ else 0) * f x) -
            ∑ x : Fin (N + 1),
              (if h : 0 < x.1 then
                √((x.1 : ℝ) * ((N : ℝ) - (x.1 : ℝ) + b)) * g' ⟨x.1 - 1, by omega⟩
              else 0) * f x := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      change f x * ((if h : x.1 < N then _ else 0) - (if h : 0 < x.1 then _ else 0)) = _
      ring
    have h1 :
        ∑ x : Fin (N + 1),
            (if h : x.1 < N then
              √(((N : ℝ) - (x.1 : ℝ)) * ((x.1 : ℝ) + a)) * g' ⟨x.1, h⟩ else 0) * f x =
          ∑ i : Fin N,
            √(((N : ℝ) - (i.1 : ℝ)) * ((i.1 : ℝ) + a)) * g' i * f i.castSucc := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
      exact sum_congr rfl fun i _ ↦ by simp [i.isLt]
    have h2 :
        ∑ x : Fin (N + 1),
            (if h : 0 < x.1 then
              √((x.1 : ℝ) * ((N : ℝ) - (x.1 : ℝ) + b)) * g' ⟨x.1 - 1, by omega⟩ else 0) * f x =
          ∑ i : Fin N,
            √(((i.1 : ℝ) + 1) * ((N : ℝ) - (i.1 : ℝ) - 1 + b)) * g' i * f i.succ := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
      push_cast; ring_nf
    rw [hL, h1, h2, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [hahnFactorOp_apply]; ring
  rw [← hadj]; rfl
/-- The symmetric positive semi-definite matrix operator `H(a, b, N) = A(a, b, N)ᵀ A(a, b, N)` on
`EuclideanSpace ℝ (Fin (N + 1))`. -/
noncomputable def hahnSymMatrixOp (a b : ℝ) (N : ℕ) :
    EuclideanSpace ℝ (Fin (N + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
  LinearMap.adjoint (hahnFactorOp a b N) ∘ₗ hahnFactorOp a b N
/-- Definitional expansion of `hahnSymMatrixOp`. -/
theorem hahnSymMatrixOp_def (a b : ℝ) (N : ℕ) :
    hahnSymMatrixOp a b N = LinearMap.adjoint (hahnFactorOp a b N) ∘ₗ hahnFactorOp a b N := rfl
/-- `hahnSymMatrixOp a b N` is a symmetric linear operator. -/
theorem isSymmetric_hahnSymMatrixOp (a b : ℝ) (N : ℕ) :
    (hahnSymMatrixOp a b N).IsSymmetric :=
  LinearMap.isSymmetric_adjoint_comp_self (hahnFactorOp a b N)
/-- `hahnSymMatrixOp a b N` is positive semi-definite: `⟪f, H f⟫ = ‖A f‖² ≥ 0`. -/
theorem inner_self_hahnSymMatrixOp_nonneg (a b : ℝ) (N : ℕ) (f : EuclideanSpace ℝ (Fin (N + 1))) :
    0 ≤ inner ℝ f (hahnSymMatrixOp a b N f) := by
  rw [hahnSymMatrixOp_def, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  exact real_inner_self_nonneg
/-- The weighted Hahn vector `x ↦ H_m(x; a, b, N) √(W_2(x; a, b, N))` in
`EuclideanSpace ℝ (Fin (N + 1))`. -/
noncomputable def hahnEigenvector (a b : ℝ) (N m : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 fun x : Fin (N + 1) ↦
    (hahnPoly a b (N : ℝ) m).eval (x.1 : ℝ) * √(hahnBinomialWeight a b N x.1)
/-- Coordinate formula for `hahnEigenvector`. -/
theorem hahnEigenvector_apply (a b : ℝ) (N m : ℕ) (x : Fin (N + 1)) :
    hahnEigenvector a b N m x =
      (hahnPoly a b (N : ℝ) m).eval (x.1 : ℝ) * √(hahnBinomialWeight a b N x.1) := rfl
/-- Similarity (gauge) intertwining between `hahnSymMatrixOp` and `univariateHahnDiffOp` via the
ground-state factor `√(W_2(x; a, b, N))` for `0 < a` and `0 < b`. -/
theorem hahnSymMatrixOp_mul_sqrt_hahnBinomialWeight {a b : ℝ} (N : ℕ) (ha : 0 < a) (hb : 0 < b)
    (p : ℝ[X]) :
    hahnSymMatrixOp a b N
        (WithLp.toLp 2 fun x : Fin (N + 1) ↦ p.eval (x.1 : ℝ) * √(hahnBinomialWeight a b N x.1)) =
      WithLp.toLp 2 fun x : Fin (N + 1) ↦
        (univariateHahnDiffOp a b (N : ℝ) p).eval (x.1 : ℝ) * √(hahnBinomialWeight a b N x.1) := by
  have hB_nn : ∀ k ≤ N, 0 ≤ ((N : ℝ) - (k : ℝ)) * ((k : ℝ) + a) := fun k hk ↦ by
    have hkN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
    exact mul_nonneg (by linarith) (by positivity)
  have hD_nn : ∀ k ≤ N, 0 ≤ (k : ℝ) * ((N : ℝ) - (k : ℝ) + b) := fun k hk ↦ by
    have hkN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
    exact mul_nonneg (Nat.cast_nonneg k) (by linarith)
  have hsqrt_db : ∀ k < N,
      √(((k : ℝ) + 1) * ((N : ℝ) - ((k : ℝ) + 1) + b)) * √(hahnBinomialWeight a b N (k + 1)) =
        √(((N : ℝ) - (k : ℝ)) * ((k : ℝ) + a)) * √(hahnBinomialWeight a b N k) := fun k hk ↦ by
    have hd1 : 0 ≤ ((k : ℝ) + 1) * ((N : ℝ) - ((k : ℝ) + 1) + b) := by
      simpa [Nat.cast_add, Nat.cast_one] using hD_nn (k + 1) (Nat.succ_le_of_lt hk)
    rw [← Real.sqrt_mul hd1, ← Real.sqrt_mul (hB_nn k hk.le),
      hahnBinomialWeight_detailed_balance a b hk]
  let f : EuclideanSpace ℝ (Fin (N + 1)) :=
    WithLp.toLp 2 fun x : Fin (N + 1) ↦ p.eval (x.1 : ℝ) * √(hahnBinomialWeight a b N x.1)
  have hAf : ∀ i : Fin N, hahnFactorOp a b N f i =
      √(((N : ℝ) - (i.1 : ℝ)) * ((i.1 : ℝ) + a)) * √(hahnBinomialWeight a b N i.1) *
        (p.eval (i.1 : ℝ) - p.eval ((i.1 : ℝ) + 1)) := fun i ↦ by
    rw [hahnFactorOp_apply]
    simp only [f, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hdb := hsqrt_db i.1 i.isLt
    rw [show (N : ℝ) - (i.1 : ℝ) - 1 + b = (N : ℝ) - ((i.1 : ℝ) + 1) + b by ring]
    linear_combination -p.eval ((i.1 : ℝ) + 1) * hdb
  ext x
  rw [hahnSymMatrixOp_def, LinearMap.comp_apply, adjoint_hahnFactorOp_apply]
  change _ = (univariateHahnDiffOp a b (N : ℝ) p).eval (x.1 : ℝ) * √(hahnBinomialWeight a b N x.1)
  rw [eval_univariateHahnDiffOp]
  have hxle : x.1 ≤ N := Nat.lt_succ_iff.mp x.isLt
  have h1 :
      (if h : x.1 < N then
          √(((N : ℝ) - (x.1 : ℝ)) * ((x.1 : ℝ) + a)) * hahnFactorOp a b N f ⟨x.1, h⟩ else 0) =
      ((N : ℝ) - (x.1 : ℝ)) * ((x.1 : ℝ) + a) * (p.eval (x.1 : ℝ) - p.eval ((x.1 : ℝ) + 1)) *
        √(hahnBinomialWeight a b N x.1) := by
    split_ifs with h
    · rw [hAf ⟨x.1, h⟩, ← mul_assoc, ← mul_assoc, Real.mul_self_sqrt (hB_nn x.1 hxle)]; ring
    · have hxN : x.1 = N := by omega
      simp [hxN]
  have h2 :
      (if h : 0 < x.1 then
          √((x.1 : ℝ) * ((N : ℝ) - (x.1 : ℝ) + b)) * hahnFactorOp a b N f ⟨x.1 - 1, by omega⟩
        else 0) =
      -((x.1 : ℝ) * ((N : ℝ) - (x.1 : ℝ) + b) * (p.eval (x.1 : ℝ) - p.eval ((x.1 : ℝ) - 1)) *
        √(hahnBinomialWeight a b N x.1)) := by
    split_ifs with h
    · rw [hAf ⟨x.1 - 1, by omega⟩]
      have hcast : ((x.1 - 1 : ℕ) : ℝ) = (x.1 : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt h), Nat.cast_one]
      have hdb := (hsqrt_db (x.1 - 1) (by omega)).symm
      rw [Nat.sub_add_cancel (Nat.succ_le_of_lt h), hcast, sub_add_cancel] at hdb
      rw [hcast, sub_add_cancel, hdb, ← mul_assoc, ← mul_assoc,
        Real.mul_self_sqrt (hD_nn x.1 hxle)]; ring
    · have hx0 : x.1 = 0 := by omega
      simp [hx0]
  rw [h1, h2]; ring

/-- `hahnEigenvector a b N m` is an eigenvector of `hahnSymMatrixOp a b N` with eigenvalue
`m (m + a + b - 1)` for `0 < a`, `0 < b`, and `m ≤ N`. -/
theorem hahnSymMatrixOp_hahnEigenvector {a b : ℝ} {N m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hm : m ≤ N) :
    hahnSymMatrixOp a b N (hahnEigenvector a b N m) =
      ((m : ℝ) * ((m : ℝ) + a + b - 1)) • hahnEigenvector a b N m := by
  have hg := hahnSymMatrixOp_mul_sqrt_hahnBinomialWeight N ha hb (hahnPoly a b (N : ℝ) m)
  rw [univariateHahnDiffOp_hahnPoly_of_pos b ha hm] at hg
  ext x
  simpa [hahnEigenvector, eval_mul, eval_C, mul_assoc] using
    congrArg (fun v : EuclideanSpace ℝ (Fin (N + 1)) ↦ v x) hg

/-- **Shape invariance** of the single-variable Hahn system:
`A(a, b, N + 1) A(a, b, N + 1)ᵀ = A(a + 1, b + 1, N)ᵀ A(a + 1, b + 1, N) + (a + b) I`
on `EuclideanSpace ℝ (Fin (N + 1))` for `0 < a` and `0 < b`. -/
theorem hahnFactorOp_comp_adjoint {a b : ℝ} (N : ℕ) (ha : 0 < a) (hb : 0 < b) :
    hahnFactorOp a b (N + 1) ∘ₗ LinearMap.adjoint (hahnFactorOp a b (N + 1)) =
      LinearMap.adjoint (hahnFactorOp (a + 1) (b + 1) N) ∘ₗ hahnFactorOp (a + 1) (b + 1) N +
        (a + b) • LinearMap.id := by
  ext g i
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hahnFactorOp_apply, adjoint_hahnFactorOp_apply, adjoint_hahnFactorOp_apply,
    adjoint_hahnFactorOp_apply]
  have hi_le : (i.1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
  have hBi : 0 ≤ (((N + 1 : ℕ) : ℝ) - (i.1 : ℝ)) * ((i.1 : ℝ) + a) :=
    mul_nonneg (by push_cast; linarith) (by positivity)
  have hDi1 : 0 ≤ ((i.1 : ℝ) + 1) * (((N + 1 : ℕ) : ℝ) - (i.1 : ℝ) - 1 + b) :=
    mul_nonneg (by positivity) (by push_cast; linarith)
  have hB'i : 0 ≤ ((N : ℝ) - (i.1 : ℝ)) * ((i.1 : ℝ) + (a + 1)) :=
    mul_nonneg (by linarith) (by positivity)
  have hD'i : 0 ≤ (i.1 : ℝ) * ((N : ℝ) - (i.1 : ℝ) + (b + 1)) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta, Fin.val_succ, Nat.succ_pos,
    Nat.add_sub_cancel]
  rw [mul_sub, mul_sub, ← mul_assoc, Real.mul_self_sqrt hBi,
    show ((i.1 + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - ((i.1 + 1 : ℕ) : ℝ) + b) =
      ((i.1 : ℝ) + 1) * (((N + 1 : ℕ) : ℝ) - (i.1 : ℝ) - 1 + b) by push_cast; ring,
    ← mul_assoc (√(((i.1 : ℝ) + 1) * _)), Real.mul_self_sqrt hDi1, mul_dite, mul_dite]
  simp only [mul_zero]
  have hsup :
      (if h : i.1 + 1 < N + 1 then
          √(((i.1 : ℝ) + 1) * (((N + 1 : ℕ) : ℝ) - (i.1 : ℝ) - 1 + b)) *
            (√((((N + 1 : ℕ) : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) * (((i.1 + 1 : ℕ) : ℝ) + a)) *
              g ⟨i.1 + 1, h⟩) else 0) =
      (if h : i.1 < N then
          √(((N : ℝ) - (i.1 : ℝ)) * ((i.1 : ℝ) + (a + 1))) *
            (√(((i.1 : ℝ) + 1) * ((N : ℝ) - (i.1 : ℝ) - 1 + (b + 1))) * g (Fin.succ ⟨i.1, h⟩))
        else 0) := by
    by_cases h : i.1 < N
    · have h' : i.1 + 1 < N + 1 := Nat.succ_lt_succ h
      simp only [h, h', ↓reduceDIte]
      rw [show (((N + 1 : ℕ) : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) * (((i.1 + 1 : ℕ) : ℝ) + a) =
          ((N : ℝ) - (i.1 : ℝ)) * ((i.1 : ℝ) + (a + 1)) by push_cast; ring,
        show ((i.1 : ℝ) + 1) * (((N + 1 : ℕ) : ℝ) - (i.1 : ℝ) - 1 + b) =
          ((i.1 : ℝ) + 1) * ((N : ℝ) - (i.1 : ℝ) - 1 + (b + 1)) by push_cast; ring,
        show (⟨i.1 + 1, h'⟩ : Fin (N + 1)) = Fin.succ ⟨i.1, h⟩ from rfl]; ring
    · have h' : ¬(i.1 + 1 < N + 1) := by omega
      simp [h, h']
  have hsub :
      (if h : 0 < i.1 then
          √((((N + 1 : ℕ) : ℝ) - (i.1 : ℝ)) * ((i.1 : ℝ) + a)) *
            (√((i.1 : ℝ) * (((N + 1 : ℕ) : ℝ) - (i.1 : ℝ) + b)) * g ⟨i.1 - 1, by omega⟩) else 0) =
      (if h : 0 < i.1 then
          √((i.1 : ℝ) * ((N : ℝ) - (i.1 : ℝ) + (b + 1))) *
            (√(((N : ℝ) - ((i.1 - 1 : ℕ) : ℝ)) * (((i.1 - 1 : ℕ) : ℝ) + (a + 1))) *
              g (Fin.castSucc ⟨i.1 - 1, by omega⟩)) else 0) := by
    by_cases h : 0 < i.1
    · simp only [h, ↓reduceDIte]
      have hcast : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt h), Nat.cast_one]
      rw [show (((N + 1 : ℕ) : ℝ) - (i.1 : ℝ)) * ((i.1 : ℝ) + a) =
          ((N : ℝ) - ((i.1 - 1 : ℕ) : ℝ)) * (((i.1 - 1 : ℕ) : ℝ) + (a + 1)) by
          rw [hcast]; push_cast; ring,
        show (i.1 : ℝ) * (((N + 1 : ℕ) : ℝ) - (i.1 : ℝ) + b) =
          (i.1 : ℝ) * ((N : ℝ) - (i.1 : ℝ) + (b + 1)) by push_cast; ring,
        show (⟨i.1 - 1, by omega⟩ : Fin (N + 1)) = Fin.castSucc ⟨i.1 - 1, by omega⟩ from rfl]; ring
    · simp [h]
  have hrhs1 :
      (if h : i.1 < N then
          √(((N : ℝ) - (i.1 : ℝ)) * ((i.1 : ℝ) + (a + 1))) *
            hahnFactorOp (a + 1) (b + 1) N g ⟨i.1, h⟩ else 0) =
      ((N : ℝ) - (i.1 : ℝ)) * ((i.1 : ℝ) + (a + 1)) * g i -
        (if h : i.1 < N then
            √(((N : ℝ) - (i.1 : ℝ)) * ((i.1 : ℝ) + (a + 1))) *
              (√(((i.1 : ℝ) + 1) * ((N : ℝ) - (i.1 : ℝ) - 1 + (b + 1))) * g (Fin.succ ⟨i.1, h⟩))
          else 0) := by
    split_ifs with h
    · rw [hahnFactorOp_apply, show Fin.castSucc (⟨i.1, h⟩ : Fin N) = i from Fin.ext rfl, mul_sub,
        ← mul_assoc, Real.mul_self_sqrt hB'i]
    · have hiN : i.1 = N := by omega
      simp [hiN]
  have hrhs2 :
      (if h : 0 < i.1 then
          √((i.1 : ℝ) * ((N : ℝ) - (i.1 : ℝ) + (b + 1))) *
            hahnFactorOp (a + 1) (b + 1) N g ⟨i.1 - 1, by omega⟩ else 0) =
      (if h : 0 < i.1 then
          √((i.1 : ℝ) * ((N : ℝ) - (i.1 : ℝ) + (b + 1))) *
            (√(((N : ℝ) - ((i.1 - 1 : ℕ) : ℝ)) * (((i.1 - 1 : ℕ) : ℝ) + (a + 1))) *
              g (Fin.castSucc ⟨i.1 - 1, by omega⟩)) else 0) -
      (i.1 : ℝ) * ((N : ℝ) - (i.1 : ℝ) + (b + 1)) * g i := by
    split_ifs with h
    · rw [hahnFactorOp_apply, show Fin.succ (⟨i.1 - 1, by omega⟩ : Fin N) = i from
        Fin.ext (by simp; omega)]
      have hcast : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt h), Nat.cast_one]
      rw [show (((i.1 - 1 : ℕ) : ℝ) + 1) * ((N : ℝ) - ((i.1 - 1 : ℕ) : ℝ) - 1 + (b + 1)) =
        (i.1 : ℝ) * ((N : ℝ) - (i.1 : ℝ) + (b + 1)) by rw [hcast]; ring,
        mul_sub, ← mul_assoc (√((i.1 : ℝ) * _)) (√((i.1 : ℝ) * _)) (g i), Real.mul_self_sqrt hD'i]
    · have hi0 : i.1 = 0 := by omega
      simp [hi0]
  rw [hrhs1, hrhs2, hsup, hsub]; push_cast; ring

/-- Additive eigenvalue sum `∑ s ∈ range m, (a + s + b + s) = m (m + a + b - 1)`. -/
theorem sum_hahnEigenvalue_step (a b : ℝ) (m : ℕ) :
    ∑ s ∈ range m, (a + (s : ℝ) + b + (s : ℝ)) = (m : ℝ) * ((m : ℝ) + a + b - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The iterated Rodrigues operator
`A(a, b, N + m)ᵀ A(a + 1, b + 1, N + m - 1)ᵀ ⋯ A(a + m - 1, b + m - 1, N + 1)ᵀ`
mapping `EuclideanSpace ℝ (Fin (N + 1))` to `EuclideanSpace ℝ (Fin (N + m + 1))`. -/
noncomputable def hahnRodriguesOp (a b : ℝ) (N : ℕ) :
    (m : ℕ) → EuclideanSpace ℝ (Fin (N + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (N + m + 1))
  | 0 => LinearMap.id
  | m + 1 =>
    LinearMap.adjoint (hahnFactorOp a b (N + m + 1)) ∘ₗ hahnRodriguesOp (a + 1) (b + 1) N m

/-- Base case `hahnRodriguesOp a b N 0 = id`. -/
@[simp, grind =] theorem hahnRodriguesOp_zero (a b : ℝ) (N : ℕ) :
    hahnRodriguesOp a b N 0 = LinearMap.id := rfl

/-- Recursive step for `hahnRodriguesOp`. -/
theorem hahnRodriguesOp_succ (a b : ℝ) (N m : ℕ) :
    hahnRodriguesOp a b N (m + 1) =
      LinearMap.adjoint (hahnFactorOp a b (N + m + 1)) ∘ₗ hahnRodriguesOp (a + 1) (b + 1) N m :=
  rfl

/-- Single-step Rodrigues identity: `A(a, b, N + 1)ᵀ` maps the degree-`m` shifted Hahn eigenvector
to an explicit positive scalar multiple of the degree-`(m + 1)` Hahn eigenvector. -/
theorem adjoint_hahnFactorOp_hahnEigenvector {a b : ℝ} {N m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hm : m ≤ N) :
    LinearMap.adjoint (hahnFactorOp a b (N + 1)) (hahnEigenvector (a + 1) (b + 1) N m) =
      √(a * ((N : ℝ) + 1) * (a + b) * (a + b + 1) / (b * (a + b + (N : ℝ) + 1))) •
        hahnEigenvector a b (N + 1) (m + 1) := by
  let Cval : ℝ := (a + b) * (a + b + 1) / (a * b * ((N : ℝ) + 1) * (a + b + (N : ℝ) + 1))
  have hCpos : 0 < Cval := by positivity
  ext x
  rw [adjoint_hahnFactorOp_apply, PiLp.smul_apply, smul_eq_mul, hahnEigenvector_apply]
  have hxle : (x.1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp x.isLt)
  have h1 :
      (if h : x.1 < N + 1 then
          √((((N + 1 : ℕ) : ℝ) - (x.1 : ℝ)) * ((x.1 : ℝ) + a)) *
            hahnEigenvector (a + 1) (b + 1) N m ⟨x.1, h⟩ else 0) =
      √Cval * ((((N + 1 : ℕ) : ℝ) - (x.1 : ℝ)) * ((x.1 : ℝ) + a) *
          (hahnPoly (a + 1) (b + 1) (N : ℝ) m).eval (x.1 : ℝ)) *
        √(hahnBinomialWeight a b (N + 1) x.1) := by
    split_ifs with h
    · have hBx : 0 ≤ (((N + 1 : ℕ) : ℝ) - (x.1 : ℝ)) * ((x.1 : ℝ) + a) :=
        mul_nonneg (by linarith) (by positivity)
      have hsqrt_W : √(hahnBinomialWeight (a + 1) (b + 1) N x.1) =
          √Cval * √((((N + 1 : ℕ) : ℝ) - (x.1 : ℝ)) * ((x.1 : ℝ) + a)) *
            √(hahnBinomialWeight a b (N + 1) x.1) := by
        rw [hahnBinomialWeight_def,
          hahnBinomialWeight_shift_ratio a b N x.1 (Nat.lt_succ_iff.mp h) ha hb]
        change √(Cval * ((((N + 1 : ℕ) : ℝ) - (x.1 : ℝ)) * ((x.1 : ℝ) + a)) *
          hahnBinomialWeight a b (N + 1) x.1) = _
        rw [Real.sqrt_mul (mul_nonneg hCpos.le hBx), Real.sqrt_mul hCpos.le]
      rw [hahnEigenvector_apply, hsqrt_W]; exact sqrt_mul_inner_reassoc hBx
    · have hxN1 : x.1 = N + 1 := by omega
      simp [hxN1]
  have h2 :
      (if h : 0 < x.1 then
          √((x.1 : ℝ) * (((N + 1 : ℕ) : ℝ) - (x.1 : ℝ) + b)) *
            hahnEigenvector (a + 1) (b + 1) N m ⟨x.1 - 1, by omega⟩ else 0) =
      √Cval * ((x.1 : ℝ) * (((N + 1 : ℕ) : ℝ) - (x.1 : ℝ) + b) *
          (hahnPoly (a + 1) (b + 1) (N : ℝ) m).eval ((x.1 : ℝ) - 1)) *
        √(hahnBinomialWeight a b (N + 1) x.1) := by
    split_ifs with h
    · have hcast : ((x.1 - 1 : ℕ) : ℝ) = (x.1 : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt h), Nat.cast_one]
      have hdb := hahnBinomialWeight_detailed_balance a b (show x.1 - 1 < N + 1 by omega)
      rw [Nat.sub_add_cancel (Nat.succ_le_of_lt h)] at hdb
      have hDx : 0 ≤ (x.1 : ℝ) * (((N + 1 : ℕ) : ℝ) - (x.1 : ℝ) + b) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      have hsqrt_W : √(hahnBinomialWeight (a + 1) (b + 1) N (x.1 - 1)) =
          √Cval * √((x.1 : ℝ) * (((N + 1 : ℕ) : ℝ) - (x.1 : ℝ) + b)) *
            √(hahnBinomialWeight a b (N + 1) x.1) := by
        rw [hahnBinomialWeight_def,
          hahnBinomialWeight_shift_ratio a b N (x.1 - 1) (by omega) ha hb]
        change √(Cval * ((((N + 1 : ℕ) : ℝ) - ((x.1 - 1 : ℕ) : ℝ)) *
          (((x.1 - 1 : ℕ) : ℝ) + a)) * hahnBinomialWeight a b (N + 1) (x.1 - 1)) = _
        rw [mul_assoc, hdb, hcast, show ((x.1 : ℝ) - 1) + 1 = (x.1 : ℝ) by ring, ← mul_assoc,
          Real.sqrt_mul (mul_nonneg hCpos.le hDx), Real.sqrt_mul hCpos.le]
      rw [hahnEigenvector_apply, hsqrt_W, hcast]; exact sqrt_mul_inner_reassoc hDx
    · have hx0 : x.1 = 0 := by omega
      simp [hx0]
  rw [h1, h2]
  have hback := eval_hahnPoly_backward_shift a b ((N + 1 : ℕ) : ℝ) (x.1 : ℝ) m
    (ascPochhammer_pos (m + 1) a ha).ne'
    (ascPochhammer_eval_neg_natCast_ne_zero (Nat.succ_le_succ hm))
  rw [show ((N + 1 : ℕ) : ℝ) - 1 = (N : ℝ) by push_cast; ring] at hback
  have hfactor : √Cval * (a * ((N + 1 : ℕ) : ℝ)) =
      √(a * ((N : ℝ) + 1) * (a + b) * (a + b + 1) / (b * (a + b + (N : ℝ) + 1))) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ a * ((N + 1 : ℕ) : ℝ)), ← Real.sqrt_mul hCpos.le]
    congr 1; simp only [Cval]; push_cast
    have ha0 : a ≠ 0 := ha.ne'
    have hb0 : b ≠ 0 := hb.ne'
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have habN : a + b + (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [ha0, hb0, hN1, habN]
  linear_combination √Cval * √(hahnBinomialWeight a b (N + 1) x.1) * hback +
    (hahnPoly a b ((N + 1 : ℕ) : ℝ) (m + 1)).eval (x.1 : ℝ) *
      √(hahnBinomialWeight a b (N + 1) x.1) * hfactor

/-- Iterated Rodrigues formula for single-variable Hahn eigenvectors with explicit scaling constant
for `0 < a` and `0 < b`. -/
theorem hahnRodriguesOp_hahnEigenvector_zero {a b : ℝ} (N m : ℕ) (ha : 0 < a) (hb : 0 < b) :
    hahnRodriguesOp a b N m (hahnEigenvector (a + (m : ℝ)) (b + (m : ℝ)) N 0) =
      (∏ s ∈ range m,
        √((a + (s : ℝ)) * ((N + m - s : ℕ) : ℝ) * (a + b + 2 * (s : ℝ)) *
            (a + b + 2 * (s : ℝ) + 1) /
          ((b + (s : ℝ)) * (a + b + ((N + m : ℕ) : ℝ) + (s : ℝ))))) •
        hahnEigenvector a b (N + m) m := by
  induction m generalizing a b with
  | zero => simp
  | succ m ih =>
    rw [hahnRodriguesOp_succ, LinearMap.comp_apply,
      show a + ((m + 1 : ℕ) : ℝ) = (a + 1) + (m : ℝ) by push_cast; ring,
      show b + ((m + 1 : ℕ) : ℝ) = (b + 1) + (m : ℝ) by push_cast; ring,
      ih (by linarith) (by linarith), map_smul,
      adjoint_hahnFactorOp_hahnEigenvector ha hb (Nat.le_add_left m N), smul_smul,
      prod_range_succ']
    congr 1; congr 1
    · refine prod_congr rfl fun s _ ↦ ?_
      congr 1; rw [show N + (m + 1) - (s + 1) = N + m - s by omega]; push_cast; ring
    · congr 1; simp only [Nat.cast_zero, add_zero, Nat.sub_zero, mul_zero]; push_cast; ring

/-- Proportionality form of the Rodrigues formula: `hahnRodriguesOp a b N m` sends the shifted
ground state to a strictly positive scalar multiple of `hahnEigenvector a b (N + m) m`. -/
theorem exists_pos_hahnRodriguesOp_hahnEigenvector_zero {a b : ℝ} (N m : ℕ)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ hahnRodriguesOp a b N m (hahnEigenvector (a + (m : ℝ)) (b + (m : ℝ)) N 0) =
      c • hahnEigenvector a b (N + m) m := by
  let c : ℝ := ∏ s ∈ range m,
    √((a + (s : ℝ)) * ((N + m - s : ℕ) : ℝ) * (a + b + 2 * (s : ℝ)) *
      (a + b + 2 * (s : ℝ) + 1) / ((b + (s : ℝ)) * (a + b + ((N + m : ℕ) : ℝ) + (s : ℝ))))
  have hc : 0 < c := prod_pos fun s hs ↦ Real.sqrt_pos.mpr <| by
    have hsm : s < m := mem_range.mp hs
    have hpos_sub : (0 : ℝ) < ((N + m - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  exact ⟨c, hc, hahnRodriguesOp_hahnEigenvector_zero N m ha hb⟩

end Papers.arxiv_2305_09170
