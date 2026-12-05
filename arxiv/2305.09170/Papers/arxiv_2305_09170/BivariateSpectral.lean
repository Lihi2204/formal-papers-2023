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

public import Papers.arxiv_2305_09170.BivariateTypeTwo
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Genest–Vinet `${}_3F_2(1)$` Representation and 2D Reduced Hermitian Matrix

This module extends `Papers.arxiv-2305.09170.BivariateTypeTwo` with the Genest–Vinet
terminating `${}_3F_2(1)$` hypergeometric representation of `hahnTypeTwoBivPoly` and the
finite-dimensional symmetric factorization `H^{(i)} = B^T B` on `BivSimplex N` intertwining
`hahnReducedBivDiffOp` via `bivGroundState` (`arXiv:2305.09170v3`).

## Main declarations

* `Papers.arxiv_2305_09170.eval_hahnTypeTwoBivPoly_eq_terminatingGeneralized`,
  `Papers.arxiv_2305_09170.hahnTypeTwoBivPoly_anotherHahn_neg_slot_disproof`: Genest–Vinet
  `${}_3F_2(1)$` representation and negative-slot disproof benchmark.
* `Papers.arxiv_2305_09170.BivSimplex`, `Papers.arxiv_2305_09170.bivTrinomialWeight`,
  `Papers.arxiv_2305_09170.bivGroundState`,
  `Papers.arxiv_2305_09170.bivExchangeFactorOp`,
  `Papers.arxiv_2305_09170.bivReducedSymOp`,
  `Papers.arxiv_2305_09170.bivReducedSymOp_intertwining`: 2D simplex, trinomial weight,
  ground state, rectangular factor operator, reduced symmetric operator, and gauge intertwining.

## Source correspondence

* `main.tex` (`arXiv:2305.09170v3`):
  * `\label{rema:Genest}`:
    `eval_hahnTypeTwoBivPoly_eq_terminatingGeneralized`,
    `hahnTypeTwoBivPoly_anotherHahn_neg_slot_disproof`.
  * `\label{sec:hieig}`, `\label{Hupi1}`:
    `bivTrinomialWeight`, `bivGroundState`, `bivExchangeFactorOp`, `bivReducedSymOp`,
    `bivReducedSymOp_intertwining`.

## Formalization Notes

* In `\label{rema:Genest}`, the Genest–Vinet formula relates
  `hahnTypeTwoBivPoly` to
  `(-1)^m * (a_i)_m * (-x_i - x_{>i})_m * H_m(x_i; a_i, a_{>i}, x_i + x_{>i})`
  (with `N = x_i + x_{>i}` in the denominator slot `-N = -x_i - x_{>i}`, rather than
  `N = -x_i - x_{>i}` which flips `-N` to `+x_i + x_{>i}`), as witnessed by
  `hahnTypeTwoBivPoly_anotherHahn_neg_slot_disproof`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open MvPolynomial Finset

/-! ### Helper Lemmas -/

private lemma vec2_eq (v : Fin 2 → ℝ) : v = ![v 0, v 1] := by
  funext i; fin_cases i <;> rfl

private lemma eval_aeval_mv {R : Type*} [CommRing R] (v : Fin 2 → R)
    (q : MvPolynomial (Fin 2) R) (g : Polynomial R) :
    eval v (Polynomial.aeval q g) = g.eval (eval v q) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hcomp : (eval v).comp (algebraMap R (MvPolynomial (Fin 2) R)) = RingHom.id R := by
    ext r; simp
  rw [hcomp, Polynomial.eval₂_id]

private lemma ascPochhammer_eval_neg_sub_succ (n : ℕ) (x : ℝ) :
    (ascPochhammer ℝ n).eval (-x) - (ascPochhammer ℝ n).eval (-(x + 1)) =
      (n : ℝ) * (ascPochhammer ℝ (n - 1)).eval (-x) := by
  cases n with
  | zero => simp
  | succ n =>
    have h1 := congrArg (fun p : Polynomial ℝ ↦ p.eval (-x)) (ascPochhammer_succ_right ℝ n)
    have h2 := congrArg (fun p : Polynomial ℝ ↦ p.eval (-(x + 1))) (ascPochhammer_succ_left ℝ n)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast,
      Polynomial.eval_comp, Polynomial.eval_one, show -(x + 1) + 1 = -x by ring] at h1 h2
    rw [Nat.add_sub_cancel, h1, h2]; push_cast; ring

/-! ### 1. Genest–Vinet `${}_3F_2(1)$` Representation -/

private noncomputable def hahnTypeTwoGVPoly (α β : ℝ) (m : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ k ∈ range (m + 1),
    C ((-1 : ℝ) ^ m * (ascPochhammer ℝ k).eval (-(m : ℝ)) *
        (ascPochhammer ℝ k).eval ((m : ℝ) + α + β - 1) / (k.factorial : ℝ) *
        (ascPochhammer ℝ (m - k)).eval (α + (k : ℝ))) *
      Polynomial.aeval (-X 0) (ascPochhammer ℝ k) *
      Polynomial.aeval (-X 0 - X 1 + C (k : ℝ)) (ascPochhammer ℝ (m - k))

private lemma hahnTypeTwoGVPoly_zero (α β : ℝ) : hahnTypeTwoGVPoly α β 0 = 1 := by
  simp [hahnTypeTwoGVPoly]

private lemma eval_hahnTypeTwoGVPoly_zero_left (α β y : ℝ) (m : ℕ) :
    eval ![0, y] (hahnTypeTwoGVPoly α β m) =
      (-1 : ℝ) ^ m * (ascPochhammer ℝ m).eval α * (ascPochhammer ℝ m).eval (-y) := by
  rw [hahnTypeTwoGVPoly, map_sum, sum_eq_single 0]
  · simp [eval_aeval_mv]
  · intro k _ hk0; simp [eval_aeval_mv, ascPochhammer_ne_zero_eval_zero ℝ hk0]
  · simp

private lemma hahnTypeTwoGVPoly_forward_shift (α β : ℝ) (m : ℕ) :
    bivShift 0 1 (hahnTypeTwoGVPoly α β (m + 1)) -
      bivShift 1 0 (hahnTypeTwoGVPoly α β (m + 1)) =
      C (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + α + β - 1)) *
        hahnTypeTwoGVPoly (α + 1) (β + 1) m := by
  apply MvPolynomial.funext; intro v; rw [vec2_eq v]
  set x := v 0; set y := v 1
  simp only [hahnTypeTwoGVPoly, map_sub, map_mul, map_sum, eval_C, eval_bivShift, add_zero,
    eval_aeval_mv, map_neg, map_add, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← sum_sub_distrib]
  have hterm : ∀ k ∈ range (m + 2),
      (-1 : ℝ) ^ (m + 1) * (ascPochhammer ℝ k).eval (-((m + 1 : ℕ) : ℝ)) *
          (ascPochhammer ℝ k).eval (((m + 1 : ℕ) : ℝ) + α + β - 1) / (k.factorial : ℝ) *
          (ascPochhammer ℝ (m + 1 - k)).eval (α + (k : ℝ)) *
          (ascPochhammer ℝ k).eval (-x) *
          (ascPochhammer ℝ (m + 1 - k)).eval (-x - (y + 1) + (k : ℝ)) -
        (-1 : ℝ) ^ (m + 1) * (ascPochhammer ℝ k).eval (-((m + 1 : ℕ) : ℝ)) *
          (ascPochhammer ℝ k).eval (((m + 1 : ℕ) : ℝ) + α + β - 1) / (k.factorial : ℝ) *
          (ascPochhammer ℝ (m + 1 - k)).eval (α + (k : ℝ)) *
          (ascPochhammer ℝ k).eval (-(x + 1)) *
          (ascPochhammer ℝ (m + 1 - k)).eval (-(x + 1) - y + (k : ℝ)) =
      (-1 : ℝ) ^ (m + 1) * (ascPochhammer ℝ k).eval (-((m + 1 : ℕ) : ℝ)) *
          (ascPochhammer ℝ k).eval (((m + 1 : ℕ) : ℝ) + α + β - 1) / (k.factorial : ℝ) *
          (ascPochhammer ℝ (m + 1 - k)).eval (α + (k : ℝ)) *
          ((ascPochhammer ℝ (m + 1 - k)).eval (-x - y - 1 + (k : ℝ)) *
            ((k : ℝ) * (ascPochhammer ℝ (k - 1)).eval (-x))) := by
    intro k _
    rw [show -x - (y + 1) + (k : ℝ) = -x - y - 1 + (k : ℝ) by ring,
      show -(x + 1) - y + (k : ℝ) = -x - y - 1 + (k : ℝ) by ring]
    linear_combination
      (-1 : ℝ) ^ (m + 1) * (ascPochhammer ℝ k).eval (-((m + 1 : ℕ) : ℝ)) *
        (ascPochhammer ℝ k).eval (((m + 1 : ℕ) : ℝ) + α + β - 1) / (k.factorial : ℝ) *
        (ascPochhammer ℝ (m + 1 - k)).eval (α + (k : ℝ)) *
        (ascPochhammer ℝ (m + 1 - k)).eval (-x - y - 1 + (k : ℝ)) *
        (ascPochhammer_eval_neg_sub_succ k x)
  rw [sum_congr rfl hterm, sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hnegm : (ascPochhammer ℝ (k + 1)).eval (-((m + 1 : ℕ) : ℝ)) =
      -((m + 1 : ℕ) : ℝ) * (ascPochhammer ℝ k).eval (-(m : ℝ)) := by
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      show -((m + 1 : ℕ) : ℝ) + 1 = -(m : ℝ) by push_cast; ring]
  have hmid : (ascPochhammer ℝ (k + 1)).eval (((m + 1 : ℕ) : ℝ) + α + β - 1) =
      (((m + 1 : ℕ) : ℝ) + α + β - 1) *
        (ascPochhammer ℝ k).eval ((m : ℝ) + (α + 1) + (β + 1) - 1) := by
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      show ((m + 1 : ℕ) : ℝ) + α + β - 1 + 1 = (m : ℝ) + (α + 1) + (β + 1) - 1 by push_cast; ring]
  rw [show m + 1 - (k + 1) = m - k by omega, Nat.add_sub_cancel, hfac, hnegm, hmid,
    show -x - y - 1 + ((k + 1 : ℕ) : ℝ) = -x - y + (k : ℝ) by push_cast; ring,
    show α + ((k + 1 : ℕ) : ℝ) = α + 1 + (k : ℝ) by push_cast; ring, pow_succ]
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hk1_ne]

private lemma hahnTypeTwoBivPoly_eq_gv (α β : ℝ) (m : ℕ) :
    hahnTypeTwoBivPoly α β m = hahnTypeTwoGVPoly α β m := by
  induction m generalizing α β with
  | zero => rw [hahnTypeTwoBivPoly_zero, hahnTypeTwoGVPoly_zero]
  | succ m ih =>
    set D := hahnTypeTwoBivPoly α β (m + 1) - hahnTypeTwoGVPoly α β (m + 1)
    have hshift : bivShift 0 1 D - bivShift 1 0 D = 0 := by
      simp only [D, map_sub]
      rw [show bivShift 0 1 (hahnTypeTwoBivPoly α β (m + 1)) -
          bivShift 0 1 (hahnTypeTwoGVPoly α β (m + 1)) -
          (bivShift 1 0 (hahnTypeTwoBivPoly α β (m + 1)) -
            bivShift 1 0 (hahnTypeTwoGVPoly α β (m + 1))) =
          (bivShift 0 1 (hahnTypeTwoBivPoly α β (m + 1)) -
            bivShift 1 0 (hahnTypeTwoBivPoly α β (m + 1))) -
          (bivShift 0 1 (hahnTypeTwoGVPoly α β (m + 1)) -
            bivShift 1 0 (hahnTypeTwoGVPoly α β (m + 1))) by ring,
        hahnTypeTwoBivPoly_forward_shift, hahnTypeTwoGVPoly_forward_shift,
        Nat.add_sub_cancel, ih (α + 1) (β + 1), sub_self]
    have hzero : ∀ y : ℝ, eval ![0, y] D = 0 := fun y ↦ by
      rw [map_sub, eval_hahnTypeTwoGVPoly_zero_left]
      have h1 : eval ![0, y] (hahnTypeTwoBivPoly α β (m + 1)) =
          (-1 : ℝ) ^ (m + 1) * (ascPochhammer ℝ (m + 1)).eval α *
            (ascPochhammer ℝ (m + 1)).eval (-y) := by
        rw [eval_hahnTypeTwoBivPoly, sum_eq_single (m + 1)]
        · simp [add_sub_cancel_right]
        · intro k hk _
          have hne : m + 1 - k ≠ 0 := by have := mem_range.mp hk; omega
          rw [neg_zero, ascPochhammer_ne_zero_eval_zero ℝ hne, mul_zero, zero_mul]
        · simp
      linarith [h1]
    have hstep : ∀ x y : ℝ, eval ![x + 1, y] D = eval ![x, y + 1] D := fun x y ↦ by
      have he := congrArg (eval ![x, y]) hshift
      simp only [map_sub, eval_bivShift, add_zero, map_zero] at he; linarith
    have hnat : ∀ (n : ℕ) (y : ℝ), eval ![(n : ℝ), y] D = 0 := by
      intro n
      induction n with
      | zero => simpa using hzero
      | succ n ihn => intro y; push_cast; rw [hstep (n : ℝ) y, ihn (y + 1)]
    have hD : D = 0 := by
      refine MvPolynomial.funext_set
        (fun i ↦ if i = 0 then Set.range ((↑) : ℕ → ℝ) else Set.univ)
        (fun i ↦ by
          fin_cases i
          · simpa using Set.infinite_range_of_injective Nat.cast_injective
          · simpa using Set.infinite_univ)
        (fun x hx ↦ ?_)
      rw [vec2_eq x, map_zero]
      obtain ⟨n, hn⟩ := hx 0 (Set.mem_univ 0)
      change (n : ℝ) = x 0 at hn
      rw [← hn]; exact hnat n (x 1)
    exact sub_eq_zero.mp hD

/-- Genest–Vinet `${}_3F_2(1)$` representation of `hahnTypeTwoBivPoly`: when `(α)_m ≠ 0` and
`(-x - y)_m ≠ 0`,
`P_m(x, y; α, β) = (-1)^m (α)_m (-x - y)_m ₃F₂(-m, m + α + β - 1, -x; α, -x - y | 1)`. -/
theorem eval_hahnTypeTwoBivPoly_eq_terminatingGeneralized (α β x y : ℝ) (m : ℕ)
    (hα : (ascPochhammer ℝ m).eval α ≠ 0)
    (hxy : (ascPochhammer ℝ m).eval (-x - y) ≠ 0) :
    eval ![x, y] (hahnTypeTwoBivPoly α β m) =
      (-1 : ℝ) ^ m * (ascPochhammer ℝ m).eval α * (ascPochhammer ℝ m).eval (-x - y) *
        Hypergeometric.terminatingGeneralized m ![-(m : ℝ), (m : ℝ) + α + β - 1, -x]
          ![α, -x - y] 1 := by
  rw [hahnTypeTwoBivPoly_eq_gv, hahnTypeTwoGVPoly, map_sum,
    Hypergeometric.terminatingGeneralized_def, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsplit_a : (ascPochhammer ℝ m).eval α =
      (ascPochhammer ℝ k).eval α * (ascPochhammer ℝ (m - k)).eval (α + (k : ℝ)) := by
    have h := congrArg (fun p : Polynomial ℝ ↦ p.eval α) (ascPochhammer_mul ℝ k (m - k))
    simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast] at h
    rw [Nat.add_sub_of_le hkm] at h; exact h.symm
  have hsplit_xy : (ascPochhammer ℝ m).eval (-x - y) =
      (ascPochhammer ℝ k).eval (-x - y) *
        (ascPochhammer ℝ (m - k)).eval (-x - y + (k : ℝ)) := by
    have h := congrArg (fun p : Polynomial ℝ ↦ p.eval (-x - y)) (ascPochhammer_mul ℝ k (m - k))
    simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast] at h
    rw [Nat.add_sub_of_le hkm] at h; exact h.symm
  have hak_ne : (ascPochhammer ℝ k).eval α ≠ 0 := left_ne_zero_of_mul (hsplit_a ▸ hα)
  have hxyk_ne : (ascPochhammer ℝ k).eval (-x - y) ≠ 0 := left_ne_zero_of_mul (hsplit_xy ▸ hxy)
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [map_mul, eval_C, eval_aeval_mv, map_neg, map_sub, map_add, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  rw [hsplit_a, hsplit_xy]
  field_simp [hak_ne, hxyk_ne, hfac_ne]

/-- Benchmark disproof showing that passing `N = -(x + y)` instead of `N = x + y` in the
`${}_3F_2(1)$` representation flips `-N` to `+x + y` and disagrees with `hahnTypeTwoBivPoly`
at `(m, x, y, α, β) = (1, 2, 1, 1, 1)` both with and without the `(-1)^m` sign. -/
theorem hahnTypeTwoBivPoly_anotherHahn_neg_slot_disproof :
    let x : ℝ := 2
    let y : ℝ := 1
    let α : ℝ := 1
    let β : ℝ := 1
    let m : ℕ := 1
    eval ![x, y] (hahnTypeTwoBivPoly α β m) ≠
      (-1 : ℝ) ^ m * (ascPochhammer ℝ m).eval α * (ascPochhammer ℝ m).eval (-x - y) *
        Hypergeometric.terminatingGeneralized m ![-(m : ℝ), (m : ℝ) + α + β - 1, -x]
          ![α, -(-(x + y))] 1 ∧
    eval ![x, y] (hahnTypeTwoBivPoly α β m) ≠
      (ascPochhammer ℝ m).eval α * (ascPochhammer ℝ m).eval (-x - y) *
        Hypergeometric.terminatingGeneralized m ![-(m : ℝ), (m : ℝ) + α + β - 1, -x]
          ![α, -(-(x + y))] 1 := by
  dsimp only
  rw [hahnTypeTwoBivPoly_one, Hypergeometric.terminatingGeneralized_def, sum_range_succ,
    sum_range_one, Hypergeometric.generalizedCoeff_zero, Hypergeometric.generalizedCoeff_def]
  simp only [map_sub, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    ascPochhammer_one, Polynomial.eval_X, pow_one, Fin.prod_univ_three, Fin.prod_univ_two,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, Nat.factorial_one,
    Nat.cast_one]
  constructor <;> norm_num

/-! ### 2. 2D Reduced Hermitian Matrix and Gauge Intertwining -/

/-- The 2-variable discrete simplex `{(x₀, x₁) ∈ ℕ² | x₀ + x₁ ≤ N}`. -/
abbrev BivSimplex (N : ℕ) : Type := { p : Fin 2 → ℕ // p 0 + p 1 ≤ N }

instance instFintypeBivSimplex (N : ℕ) : Fintype (BivSimplex N) :=
  Fintype.ofEquiv { q : Fin (N + 1) × Fin (N + 1) // q.1.1 + q.2.1 ≤ N }
    { toFun := fun q ↦ ⟨![q.1.1.1, q.1.2.1], q.2⟩
      invFun := fun p ↦ ⟨(⟨p.1 0, by have := p.2; omega⟩, ⟨p.1 1, by have := p.2; omega⟩), p.2⟩
      left_inv := fun q ↦ by ext <;> simp
      right_inv := fun p ↦ by ext i; fin_cases i <;> rfl }

/-- Step up in coordinate `1` on `BivSimplex`: `(x, y) ↦ (x, y + 1)`. -/
def bivUpY {N : ℕ} (p : BivSimplex N) : BivSimplex (N + 1) :=
  ⟨![p.1 0, p.1 1 + 1], by simp; have := p.2; omega⟩

/-- Step up in coordinate `0` on `BivSimplex`: `(x, y) ↦ (x + 1, y)`. -/
def bivUpX {N : ℕ} (p : BivSimplex N) : BivSimplex (N + 1) :=
  ⟨![p.1 0 + 1, p.1 1], by simp; have := p.2; omega⟩

/-- Step down in coordinate `1` on `BivSimplex`: `(x, y) ↦ (x, y - 1)` when `0 < y`. -/
def bivDnY {N : ℕ} (q : BivSimplex (N + 1)) (h : 0 < q.1 1) : BivSimplex N :=
  ⟨![q.1 0, q.1 1 - 1], by simp; have := q.2; omega⟩

/-- Step down in coordinate `0` on `BivSimplex`: `(x, y) ↦ (x - 1, y)` when `0 < x`. -/
def bivDnX {N : ℕ} (q : BivSimplex (N + 1)) (h : 0 < q.1 0) : BivSimplex N :=
  ⟨![q.1 0 - 1, q.1 1], by simp; have := q.2; omega⟩

@[simp, grind =] lemma bivUpY_zero {N : ℕ} (p : BivSimplex N) : (bivUpY p).1 0 = p.1 0 := rfl
@[simp, grind =] lemma bivUpY_one {N : ℕ} (p : BivSimplex N) : (bivUpY p).1 1 = p.1 1 + 1 := rfl
@[simp, grind =] lemma bivUpX_zero {N : ℕ} (p : BivSimplex N) : (bivUpX p).1 0 = p.1 0 + 1 := rfl
@[simp, grind =] lemma bivUpX_one {N : ℕ} (p : BivSimplex N) : (bivUpX p).1 1 = p.1 1 := rfl
@[simp, grind =]
lemma bivDnY_zero {N : ℕ} (q : BivSimplex (N + 1)) (h : 0 < q.1 1) :
    (bivDnY q h).1 0 = q.1 0 := rfl
@[simp, grind =]
lemma bivDnY_one {N : ℕ} (q : BivSimplex (N + 1)) (h : 0 < q.1 1) :
    (bivDnY q h).1 1 = q.1 1 - 1 := rfl
@[simp, grind =]
lemma bivDnX_zero {N : ℕ} (q : BivSimplex (N + 1)) (h : 0 < q.1 0) :
    (bivDnX q h).1 0 = q.1 0 - 1 := rfl
@[simp, grind =]
lemma bivDnX_one {N : ℕ} (q : BivSimplex (N + 1)) (h : 0 < q.1 0) :
    (bivDnX q h).1 1 = q.1 1 := rfl

@[simp] lemma bivDnY_bivUpY {N : ℕ} (p : BivSimplex N) (h : 0 < (bivUpY p).1 1) :
    bivDnY (bivUpY p) h = p := by
  ext i; fin_cases i <;> simp

@[simp] lemma bivDnX_bivUpX {N : ℕ} (p : BivSimplex N) (h : 0 < (bivUpX p).1 0) :
    bivDnX (bivUpX p) h = p := by
  ext i; fin_cases i <;> simp

lemma bivUpY_bivDnY {N : ℕ} (q : BivSimplex (N + 1)) (h : 0 < q.1 1) :
    bivUpY (bivDnY q h) = q := by
  ext i; fin_cases i <;> simp; omega

lemma bivUpX_bivDnX {N : ℕ} (q : BivSimplex (N + 1)) (h : 0 < q.1 0) :
    bivUpX (bivDnX q h) = q := by
  ext i; fin_cases i <;> simp; omega

/-- The trinomial hypergeometric orthogonality weight `W^{(i)}(x; α, β, b', N)` on
`BivSimplex N`. -/
noncomputable def bivTrinomialWeight (α β b' : ℝ) (N : ℕ) (p : BivSimplex N) : ℝ :=
  ((N.factorial : ℝ) /
      ((p.1 0).factorial * (p.1 1).factorial * (N - p.1 0 - p.1 1).factorial : ℝ)) *
    (((ascPochhammer ℝ (p.1 0)).eval α * (ascPochhammer ℝ (p.1 1)).eval β *
        (ascPochhammer ℝ (N - p.1 0 - p.1 1)).eval b') /
      (ascPochhammer ℝ N).eval (α + β + b'))

/-- Definitional expansion of `bivTrinomialWeight`. -/
theorem bivTrinomialWeight_def (α β b' : ℝ) (N : ℕ) (p : BivSimplex N) :
    bivTrinomialWeight α β b' N p =
      ((N.factorial : ℝ) /
          ((p.1 0).factorial * (p.1 1).factorial * (N - p.1 0 - p.1 1).factorial : ℝ)) *
        (((ascPochhammer ℝ (p.1 0)).eval α * (ascPochhammer ℝ (p.1 1)).eval β *
            (ascPochhammer ℝ (N - p.1 0 - p.1 1)).eval b') /
          (ascPochhammer ℝ N).eval (α + β + b')) := rfl

/-- Positivity of `bivTrinomialWeight` when `0 < α`, `0 < β`, and `0 < b'`. -/
theorem bivTrinomialWeight_pos {α β b' : ℝ} (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b')
    (N : ℕ) (p : BivSimplex N) :
    0 < bivTrinomialWeight α β b' N p := by
  rw [bivTrinomialWeight_def]
  have h1 : 0 < (N.factorial : ℝ) := by positivity
  have h2 : 0 < ((p.1 0).factorial * (p.1 1).factorial *
      (N - p.1 0 - p.1 1).factorial : ℝ) := by positivity
  have h3 : 0 < (ascPochhammer ℝ (p.1 0)).eval α := ascPochhammer_pos _ _ hα
  have h4 : 0 < (ascPochhammer ℝ (p.1 1)).eval β := ascPochhammer_pos _ _ hβ
  have h5 : 0 < (ascPochhammer ℝ (N - p.1 0 - p.1 1)).eval b' := ascPochhammer_pos _ _ hb
  have h6 : 0 < (ascPochhammer ℝ N).eval (α + β + b') := ascPochhammer_pos _ _ (by linarith)
  positivity

/-- The ground-state vector `φ₀^{(i)} = √W^{(i)}` in `EuclideanSpace ℝ (BivSimplex N)`. -/
noncomputable def bivGroundState (α β b' : ℝ) (N : ℕ) : EuclideanSpace ℝ (BivSimplex N) :=
  WithLp.toLp 2 fun p ↦ Real.sqrt (bivTrinomialWeight α β b' N p)

/-- Definitional expansion of `bivGroundState`. -/
theorem bivGroundState_def (α β b' : ℝ) (N : ℕ) :
    bivGroundState α β b' N = WithLp.toLp 2 fun p ↦ Real.sqrt (bivTrinomialWeight α β b' N p) :=
  rfl

@[simp, grind =]
theorem bivGroundState_apply (α β b' : ℝ) (N : ℕ) (p : BivSimplex N) :
    bivGroundState α β b' N p = Real.sqrt (bivTrinomialWeight α β b' N p) := rfl

/-- Strict positivity of `bivGroundState` entries when `0 < α`, `0 < β`, and `0 < b'`. -/
theorem bivGroundState_pos {α β b' : ℝ} (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b')
    (N : ℕ) (p : BivSimplex N) :
    0 < bivGroundState α β b' N p :=
  Real.sqrt_pos.mpr (bivTrinomialWeight_pos hα hβ hb N p)

/-- The rectangular factor operator
`\mathcal{B}(α, β)^{(i)} : \ell^2(\mathrm{Simplex}(N + 1)) \to \ell^2(\mathrm{Simplex}(N))`. -/
noncomputable def bivExchangeFactorOp (α β : ℝ) (N : ℕ) :
    EuclideanSpace ℝ (BivSimplex (N + 1)) →ₗ[ℝ] EuclideanSpace ℝ (BivSimplex N) where
  toFun f := WithLp.toLp 2 fun p ↦
    Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) * f (bivUpY p) -
      Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) * f (bivUpX p)
  map_add' f g := by ext p; simp; ring
  map_smul' r f := by ext p; simp; ring

/-- Definitional expansion of `bivExchangeFactorOp`. -/
theorem bivExchangeFactorOp_def (α β : ℝ) (N : ℕ) (f : EuclideanSpace ℝ (BivSimplex (N + 1))) :
    bivExchangeFactorOp α β N f = WithLp.toLp 2 fun p : BivSimplex N ↦
      Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) * f (bivUpY p) -
        Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) * f (bivUpX p) := rfl

@[simp, grind =]
theorem bivExchangeFactorOp_apply (α β : ℝ) (N : ℕ) (f : EuclideanSpace ℝ (BivSimplex (N + 1)))
    (p : BivSimplex N) :
    bivExchangeFactorOp α β N f p =
      Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) * f (bivUpY p) -
        Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) * f (bivUpX p) := rfl

private lemma bivTrinomialWeight_exchange_ratio {α β b' : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hb : 0 < b') (N : ℕ) (p : BivSimplex N) :
    (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) *
        bivTrinomialWeight α β b' (N + 1) (bivUpY p) =
      (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) *
        bivTrinomialWeight α β b' (N + 1) (bivUpX p) := by
  have hsub : N + 1 - p.1 0 - (p.1 1 + 1) = N + 1 - (p.1 0 + 1) - p.1 1 := by omega
  simp only [bivTrinomialWeight_def, bivUpY_zero, bivUpY_one, bivUpX_zero, bivUpX_one, hsub]
  have hx_fac : ((p.1 0 + 1).factorial : ℝ) = ((p.1 0 : ℝ) + 1) * ((p.1 0).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hy_fac : ((p.1 1 + 1).factorial : ℝ) = ((p.1 1 : ℝ) + 1) * ((p.1 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hx_poch : (ascPochhammer ℝ (p.1 0 + 1)).eval α =
      (ascPochhammer ℝ (p.1 0)).eval α * (α + (p.1 0 : ℝ)) := by
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
  have hy_poch : (ascPochhammer ℝ (p.1 1 + 1)).eval β =
      (ascPochhammer ℝ (p.1 1)).eval β * (β + (p.1 1 : ℝ)) := by
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
  rw [hx_fac, hy_fac, hx_poch, hy_poch]
  have hx1_ne : ((p.1 0 : ℝ) + 1) ≠ 0 := by positivity
  have hy1_ne : ((p.1 1 : ℝ) + 1) ≠ 0 := by positivity
  have hfac_ne : (((p.1 0).factorial * (p.1 1).factorial *
      (N + 1 - (p.1 0 + 1) - p.1 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hden_ne : (ascPochhammer ℝ (N + 1)).eval (α + β + b') ≠ 0 :=
    (ascPochhammer_pos _ _ (by linarith)).ne'
  field_simp [hx1_ne, hy1_ne, hfac_ne, hden_ne]
  ring

/-- Ground-state annihilation `\mathcal{B}(α, β) φ₀ = 0`. -/
theorem bivExchangeFactorOp_bivGroundState {α β b' : ℝ} (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b')
    (N : ℕ) :
    bivExchangeFactorOp α β N (bivGroundState α β b' (N + 1)) = 0 := by
  ext p
  simp only [bivExchangeFactorOp_apply, bivGroundState_apply, WithLp.ofLp_zero, Pi.zero_apply,
    sub_eq_zero, ← Real.sqrt_mul (by positivity : 0 ≤ ((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)),
    ← Real.sqrt_mul (by positivity : 0 ≤ ((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β))]
  congr 1; exact bivTrinomialWeight_exchange_ratio hα hβ hb N p

private lemma sum_simplex_single_mul {N : ℕ} (w : BivSimplex N → ℝ)
    (ι : BivSimplex N → BivSimplex (N + 1)) (hι : Function.Injective ι)
    (q : BivSimplex (N + 1)) (p₀ : BivSimplex N) (hp₀ : ι p₀ = q) :
    ∑ p : BivSimplex N, w p * Pi.single (M := fun _ ↦ ℝ) q (1 : ℝ) (ι p) = w p₀ := by
  rw [sum_eq_single p₀]
  · simp [hp₀]
  · intro p _ hp; simp [Pi.single_eq_of_ne (fun heq ↦ hp (hι (heq.trans hp₀.symm)))]
  · intro h; exact (h (mem_univ p₀)).elim

private lemma sum_simplex_single_zero {N : ℕ} (w : BivSimplex N → ℝ)
    (ι : BivSimplex N → BivSimplex (N + 1)) (q : BivSimplex (N + 1))
    (hnone : ∀ p : BivSimplex N, ι p ≠ q) :
    ∑ p : BivSimplex N, w p * Pi.single (M := fun _ ↦ ℝ) q (1 : ℝ) (ι p) = 0 :=
  sum_eq_zero fun p _ ↦ by simp [Pi.single_eq_of_ne (hnone p)]

/-- Pointwise formula for the adjoint operator `LinearMap.adjoint (bivExchangeFactorOp α β N)`. -/
theorem bivExchangeFactorOp_adjoint_apply (α β : ℝ) (N : ℕ)
    (g : EuclideanSpace ℝ (BivSimplex N)) (q : BivSimplex (N + 1)) :
    LinearMap.adjoint (bivExchangeFactorOp α β N) g q =
      (if h1 : 0 < q.1 1 then
        Real.sqrt ((q.1 1 : ℝ) * ((q.1 0 : ℝ) + α)) * g (bivDnY q h1)
      else 0) -
      (if h0 : 0 < q.1 0 then
        Real.sqrt ((q.1 0 : ℝ) * ((q.1 1 : ℝ) + β)) * g (bivDnX q h0)
      else 0) := by
  let e : EuclideanSpace ℝ (BivSimplex (N + 1)) :=
    WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) q (1 : ℝ))
  have hlhs : inner ℝ e (LinearMap.adjoint (bivExchangeFactorOp α β N) g) =
      LinearMap.adjoint (bivExchangeFactorOp α β N) g q := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct, sum_eq_single q]
    · simp
    · intro x _ hx; simp [Pi.single_eq_of_ne hx]
    · intro h; exact (h (mem_univ q)).elim
  have hι₁ : Function.Injective (@bivUpY N) := fun p₁ p₂ h ↦ by
    ext i; fin_cases i
    · exact congrArg (fun z : BivSimplex (N + 1) ↦ z.1 0) h
    · have hz : (bivUpY p₁).1 1 = (bivUpY p₂).1 1 :=
        congrArg (fun z : BivSimplex (N + 1) ↦ z.1 1) h
      simp only [bivUpY_one] at hz; exact Nat.succ.inj hz
  have hι₀ : Function.Injective (@bivUpX N) := fun p₁ p₂ h ↦ by
    ext i; fin_cases i
    · have hz : (bivUpX p₁).1 0 = (bivUpX p₂).1 0 :=
        congrArg (fun z : BivSimplex (N + 1) ↦ z.1 0) h
      simp only [bivUpX_zero] at hz; exact Nat.succ.inj hz
    · exact congrArg (fun z : BivSimplex (N + 1) ↦ z.1 1) h
  have hrhs : inner ℝ (bivExchangeFactorOp α β N e) g =
      (if h1 : 0 < q.1 1 then
        Real.sqrt ((q.1 1 : ℝ) * ((q.1 0 : ℝ) + α)) * g (bivDnY q h1)
      else 0) -
      (if h0 : 0 < q.1 0 then
        Real.sqrt ((q.1 0 : ℝ) * ((q.1 1 : ℝ) + β)) * g (bivDnX q h0)
      else 0) := by
    rw [PiLp.inner_apply]
    simp only [bivExchangeFactorOp_apply, RCLike.inner_apply, conj_trivial, e]
    have hsplit : ∑ p : BivSimplex N,
        g p * (Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) *
            Pi.single (M := fun _ ↦ ℝ) q 1 (bivUpY p) -
          Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) *
            Pi.single (M := fun _ ↦ ℝ) q 1 (bivUpX p)) =
        ∑ p : BivSimplex N,
          (g p * Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α))) *
            Pi.single (M := fun _ ↦ ℝ) q 1 (bivUpY p) -
        ∑ p : BivSimplex N,
          (g p * Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β))) *
            Pi.single (M := fun _ ↦ ℝ) q 1 (bivUpX p) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun p _ ↦ by ring
    rw [hsplit]
    have hsum1 : ∑ p : BivSimplex N,
        (g p * Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α))) *
          Pi.single (M := fun _ ↦ ℝ) q 1 (bivUpY p) =
        if h1 : 0 < q.1 1 then
          Real.sqrt ((q.1 1 : ℝ) * ((q.1 0 : ℝ) + α)) * g (bivDnY q h1)
        else 0 := by
      by_cases h1 : 0 < q.1 1
      · rw [dite_eq_left h1, sum_simplex_single_mul _ bivUpY hι₁ q (bivDnY q h1)
          (bivUpY_bivDnY q h1)]
        have hcast : ((q.1 1 - 1 : ℕ) : ℝ) + 1 = (q.1 1 : ℝ) := by
          rw [Nat.cast_sub h1]; push_cast; ring
        simp [hcast]; ring
      · rw [dite_eq_right h1]
        exact sum_simplex_single_zero _ bivUpY q fun p heq ↦ by
          have hz := congrArg (fun z : BivSimplex (N + 1) ↦ z.1 1) heq
          simp only [bivUpY_one] at hz; omega
    have hsum2 : ∑ p : BivSimplex N,
        (g p * Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β))) *
          Pi.single (M := fun _ ↦ ℝ) q 1 (bivUpX p) =
        if h0 : 0 < q.1 0 then
          Real.sqrt ((q.1 0 : ℝ) * ((q.1 1 : ℝ) + β)) * g (bivDnX q h0)
        else 0 := by
      by_cases h0 : 0 < q.1 0
      · rw [dite_eq_left h0, sum_simplex_single_mul _ bivUpX hι₀ q (bivDnX q h0)
          (bivUpX_bivDnX q h0)]
        have hcast : ((q.1 0 - 1 : ℕ) : ℝ) + 1 = (q.1 0 : ℝ) := by
          rw [Nat.cast_sub h0]; push_cast; ring
        simp [hcast]; ring
      · rw [dite_eq_right h0]
        exact sum_simplex_single_zero _ bivUpX q fun p heq ↦ by
          have hz := congrArg (fun z : BivSimplex (N + 1) ↦ z.1 0) heq
          simp only [bivUpX_zero] at hz; omega
    rw [hsum1, hsum2]
  rw [← hlhs, LinearMap.adjoint_inner_right]; exact hrhs

/-- The reduced real symmetric matrix `\mathcal{H}^{(i)} = \mathcal{B}^T \mathcal{B}` on
`EuclideanSpace ℝ (BivSimplex N)`. -/
noncomputable def bivReducedSymOp (α β : ℝ) :
    (N : ℕ) → EuclideanSpace ℝ (BivSimplex N) →ₗ[ℝ] EuclideanSpace ℝ (BivSimplex N)
  | 0 => 0
  | N + 1 => LinearMap.adjoint (bivExchangeFactorOp α β N) ∘ₗ bivExchangeFactorOp α β N

/-- Base case `N = 0` of `bivReducedSymOp`. -/
@[simp]
theorem bivReducedSymOp_zero (α β : ℝ) : bivReducedSymOp α β 0 = 0 := rfl

/-- Factorization of `bivReducedSymOp α β (N + 1)` as `B† ∘ₗ B`. -/
theorem bivReducedSymOp_succ (α β : ℝ) (N : ℕ) :
    bivReducedSymOp α β (N + 1) =
      LinearMap.adjoint (bivExchangeFactorOp α β N) ∘ₗ bivExchangeFactorOp α β N := rfl

/-- `bivReducedSymOp α β N` is a symmetric linear operator on `EuclideanSpace ℝ (BivSimplex N)`. -/
theorem bivReducedSymOp_isSymmetric (α β : ℝ) (N : ℕ) :
    (bivReducedSymOp α β N).IsSymmetric := by
  cases N with
  | zero => simp [bivReducedSymOp_zero, LinearMap.IsSymmetric]
  | succ N => exact LinearMap.isSymmetric_adjoint_comp_self (bivExchangeFactorOp α β N)

/-- Gauge intertwining between `bivReducedSymOp α β (N + 1)` and `hahnReducedBivDiffOp α β`
via `bivGroundState α β b' (N + 1)`. -/
theorem bivReducedSymOp_intertwining {α β b' : ℝ} (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b')
    (N : ℕ) (p : MvPolynomial (Fin 2) ℝ) (q : BivSimplex (N + 1)) :
    bivReducedSymOp α β (N + 1)
        (WithLp.toLp 2 fun r : BivSimplex (N + 1) ↦
          eval ![(r.1 0 : ℝ), (r.1 1 : ℝ)] p * bivGroundState α β b' (N + 1) r) q =
      eval ![(q.1 0 : ℝ), (q.1 1 : ℝ)] (hahnReducedBivDiffOp α β p) *
        bivGroundState α β b' (N + 1) q := by
  rw [bivReducedSymOp_succ, LinearMap.comp_apply, bivExchangeFactorOp_adjoint_apply]
  have hratio : ∀ r₀ : BivSimplex N,
      Real.sqrt (((r₀.1 1 : ℝ) + 1) * ((r₀.1 0 : ℝ) + α)) *
        bivGroundState α β b' (N + 1) (bivUpY r₀) =
      Real.sqrt (((r₀.1 0 : ℝ) + 1) * ((r₀.1 1 : ℝ) + β)) *
        bivGroundState α β b' (N + 1) (bivUpX r₀) := fun r₀ ↦ by
    have hz := congrArg (fun f : EuclideanSpace ℝ (BivSimplex N) ↦ f r₀)
      (bivExchangeFactorOp_bivGroundState hα hβ hb N)
    simp only [bivExchangeFactorOp_apply, WithLp.ofLp_zero, Pi.zero_apply, sub_eq_zero] at hz
    exact hz
  have ht1 :
      (if h1 : 0 < q.1 1 then
        Real.sqrt ((q.1 1 : ℝ) * ((q.1 0 : ℝ) + α)) *
          bivExchangeFactorOp α β N
            (WithLp.toLp 2 fun r : BivSimplex (N + 1) ↦
              eval ![(r.1 0 : ℝ), (r.1 1 : ℝ)] p * bivGroundState α β b' (N + 1) r)
            (bivDnY q h1)
      else 0) =
        (q.1 1 : ℝ) * ((q.1 0 : ℝ) + α) *
          (eval ![(q.1 0 : ℝ), (q.1 1 : ℝ)] p -
            eval ![(q.1 0 : ℝ) + 1, (q.1 1 : ℝ) - 1] p) *
          bivGroundState α β b' (N + 1) q := by
    by_cases h1 : 0 < q.1 1
    · rw [dite_eq_left h1]
      set r₀ := bivDnY q h1
      have heq_q : bivUpY r₀ = q := bivUpY_bivDnY q h1
      have hr0_1 : (r₀.1 1 : ℝ) = (q.1 1 : ℝ) - 1 := by
        simp only [r₀, bivDnY_one]; rw [Nat.cast_sub h1]; push_cast; ring
      have hsq : Real.sqrt ((q.1 1 : ℝ) * ((q.1 0 : ℝ) + α)) *
          Real.sqrt ((q.1 1 : ℝ) * ((q.1 0 : ℝ) + α)) =
          (q.1 1 : ℝ) * ((q.1 0 : ℝ) + α) := Real.mul_self_sqrt (by positivity)
      have hratio' : Real.sqrt (((q.1 0 : ℝ) + 1) * ((q.1 1 : ℝ) - 1 + β)) *
          bivGroundState α β b' (N + 1) (bivUpX r₀) =
          Real.sqrt ((q.1 1 : ℝ) * ((q.1 0 : ℝ) + α)) * bivGroundState α β b' (N + 1) q := by
        have hz := (hratio r₀).symm
        simp only [r₀, hr0_1, bivDnY_zero, show (q.1 1 : ℝ) - 1 + 1 = (q.1 1 : ℝ) by ring] at hz
        rwa [heq_q] at hz
      rw [bivExchangeFactorOp_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, heq_q]
      simp only [r₀, bivDnY_zero, bivUpX_zero, bivUpX_one, Nat.cast_add, Nat.cast_one, hr0_1,
        show (q.1 1 : ℝ) - 1 + 1 = (q.1 1 : ℝ) by ring]
      linear_combination (eval ![(q.1 0 : ℝ), (q.1 1 : ℝ)] p -
        eval ![(q.1 0 : ℝ) + 1, (q.1 1 : ℝ) - 1] p) * bivGroundState α β b' (N + 1) q * hsq -
        Real.sqrt ((q.1 1 : ℝ) * ((q.1 0 : ℝ) + α)) *
          eval ![(q.1 0 : ℝ) + 1, (q.1 1 : ℝ) - 1] p * hratio'
    · rw [dite_eq_right h1]; simp [Nat.eq_zero_of_not_pos h1]
  have ht2 :
      (if h0 : 0 < q.1 0 then
        Real.sqrt ((q.1 0 : ℝ) * ((q.1 1 : ℝ) + β)) *
          bivExchangeFactorOp α β N
            (WithLp.toLp 2 fun r : BivSimplex (N + 1) ↦
              eval ![(r.1 0 : ℝ), (r.1 1 : ℝ)] p * bivGroundState α β b' (N + 1) r)
            (bivDnX q h0)
      else 0) =
        -(q.1 0 : ℝ) * ((q.1 1 : ℝ) + β) *
          (eval ![(q.1 0 : ℝ), (q.1 1 : ℝ)] p -
            eval ![(q.1 0 : ℝ) - 1, (q.1 1 : ℝ) + 1] p) *
          bivGroundState α β b' (N + 1) q := by
    by_cases h0 : 0 < q.1 0
    · rw [dite_eq_left h0]
      set r₀ := bivDnX q h0
      have heq_q : bivUpX r₀ = q := bivUpX_bivDnX q h0
      have hr0_0 : (r₀.1 0 : ℝ) = (q.1 0 : ℝ) - 1 := by
        simp only [r₀, bivDnX_zero]; rw [Nat.cast_sub h0]; push_cast; ring
      have hsq : Real.sqrt ((q.1 0 : ℝ) * ((q.1 1 : ℝ) + β)) *
          Real.sqrt ((q.1 0 : ℝ) * ((q.1 1 : ℝ) + β)) =
          (q.1 0 : ℝ) * ((q.1 1 : ℝ) + β) := Real.mul_self_sqrt (by positivity)
      have hratio' : Real.sqrt (((q.1 1 : ℝ) + 1) * ((q.1 0 : ℝ) - 1 + α)) *
          bivGroundState α β b' (N + 1) (bivUpY r₀) =
          Real.sqrt ((q.1 0 : ℝ) * ((q.1 1 : ℝ) + β)) * bivGroundState α β b' (N + 1) q := by
        have hz := hratio r₀
        simp only [r₀, hr0_0, bivDnX_one, show (q.1 0 : ℝ) - 1 + 1 = (q.1 0 : ℝ) by ring] at hz
        rwa [heq_q] at hz
      rw [bivExchangeFactorOp_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, heq_q]
      simp only [r₀, bivDnX_one, bivUpY_zero, bivUpY_one, Nat.cast_add, Nat.cast_one, hr0_0,
        show (q.1 0 : ℝ) - 1 + 1 = (q.1 0 : ℝ) by ring]
      linear_combination -(eval ![(q.1 0 : ℝ), (q.1 1 : ℝ)] p -
        eval ![(q.1 0 : ℝ) - 1, (q.1 1 : ℝ) + 1] p) * bivGroundState α β b' (N + 1) q * hsq +
        Real.sqrt ((q.1 0 : ℝ) * ((q.1 1 : ℝ) + β)) *
          eval ![(q.1 0 : ℝ) - 1, (q.1 1 : ℝ) + 1] p * hratio'
    · rw [dite_eq_right h0]; simp [Nat.eq_zero_of_not_pos h0]
  rw [ht1, ht2, hahnReducedBivDiffOp_apply]
  simp only [map_add, map_mul, map_sub, eval_X, eval_C, Matrix.cons_val_zero,
    Matrix.cons_val_one, eval_bivShift]
  rw [show (q.1 0 : ℝ) + -1 = (q.1 0 : ℝ) - 1 by ring,
    show (q.1 1 : ℝ) + -1 = (q.1 1 : ℝ) - 1 by ring]
  ring

end Papers.arxiv_2305_09170
