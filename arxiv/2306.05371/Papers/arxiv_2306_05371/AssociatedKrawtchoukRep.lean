module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Ahbli, "New results on the
   associated Meixner, Charlier, Laguerre, and Krawtchouk polynomials", arXiv:2306.05371 (v1),
   https://arxiv.org/abs/2306.05371. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05371.AssocMeixnerRep

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced

/-!
# Explicit `${}_4F_3(1)` Representations of Associated Krawtchouk Polynomials

This module formalizes under standard Lean axioms the pole-free bivariate expansions and explicit
terminating `${}_4F_3(1)` hypergeometric representations of the associated Krawtchouk polynomials
$\mathscr{K}_n(x; p, N, \gamma)$ over characteristic-zero fields, together with their real
orthogonality-regime specializations.

## Main declarations

* `Papers.«arxiv-2306.05371».eval_assocKrawtchoukPoly_eq_doubleSum`,
  `Papers.«arxiv-2306.05371».eval_assocKrawtchoukPoly_eq_doubleSum_tilde`: pole-free bivariate
  expansions of $\mathscr{K}_n(x; p, N, \gamma)$ via `ampTerm`.
* `Papers.«arxiv-2306.05371».eval_assocKrawtchoukPoly_eq_sum_terminating4F3One`,
  `Papers.«arxiv-2306.05371».eval_assocKrawtchoukPoly_eq_sum_generalized`,
  `Papers.«arxiv-2306.05371».eval_assocKrawtchoukPoly_eq_sum_terminating4F3One_tilde`,
  `Papers.«arxiv-2306.05371».eval_assocKrawtchoukPoly_eq_sum_generalized_tilde`: terminating
  `${}_4F_3(1)` representations over characteristic-zero fields, plus regime specializations
  (`_of_neg`, `_of_mem_Ioo`, `_of_pos_le_floor`, `_of_one_lt`).

## Source correspondence

Source file: `main.tex` (`arXiv:2306.05371v1`), Section 5:
* `\eqref{AKP_4F3_1}`–`\eqref{AKP_4F3_2}` (lines 540–571): `${}_4F_3(1)` representations and
  orthogonality regimes `(i)`–`(iii)`.

-/

public section

namespace Papers.arxiv_2306_05371

open Finset Polynomial
open scoped Nat

/-! ### 1. Explicit Pole-Free Double Sums, `${}_4F_3(1)` Representations, and Regimes -/

section ExplicitRepresentations

private lemma ascPochhammer_eval_eq_prod {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R n).eval a = ∏ j ∈ range n, (a + (j : R)) := by
  induction n with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

private lemma ascPochhammer_sub_ne_zero_of_le_floor {N γ : ℝ} {n : ℕ} (hn : n ≤ ⌊N - γ⌋₊) :
    (ascPochhammer ℝ n).eval (γ - N) ≠ 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hpos : 0 < ⌊N - γ⌋₊ :=
      Nat.pos_of_ne_zero fun h ↦ hn0 (Nat.eq_zero_of_le_zero (h ▸ hn))
    have hd_nn : 0 ≤ N - γ := le_of_not_gt fun hneg ↦ by
      rw [Nat.floor_of_nonpos hneg.le] at hpos; exact lt_irrefl 0 hpos
    have hn_le : (n : ℝ) ≤ N - γ := (Nat.cast_le.mpr hn).trans (Nat.floor_le hd_nn)
    rw [ascPochhammer_eval_eq_prod]
    exact prod_ne_zero_iff.mpr fun j hj ↦ by linarith [Nat.cast_lt (α := ℝ).mpr (mem_range.mp hj)]

private noncomputable def akpInvPoly {K : Type*} [Field K] (N γ x : K) : ℕ → Polynomial K
  | 0 => 1
  | 1 => (Polynomial.C (-x + γ) * Polynomial.X + Polynomial.C (N - 2 * γ)) *
      Polynomial.C (N - γ)⁻¹
  | m + 2 =>
      ((Polynomial.C (-x + ((m + 1 : ℕ) : K) + γ) * Polynomial.X +
            Polynomial.C (N - 2 * (((m + 1 : ℕ) : K) + γ))) * akpInvPoly N γ x (m + 1) -
          Polynomial.C (((m + 1 : ℕ) : K) + γ) * (Polynomial.X - 1) * akpInvPoly N γ x m) *
        Polynomial.C (N - ((m + 1 : ℕ) : K) - γ)⁻¹

private lemma eval_akpInvPoly_inv {K : Type*} [Field K] {p : K} (N γ x : K) (n : ℕ)
    (hp : p ≠ 0) :
    (akpInvPoly N γ x n).eval p⁻¹ = (assocKrawtchoukPoly K p N γ n).eval x := by
  have hpp : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
  rw [assocKrawtchoukPoly_def]
  induction n using Nat.twoStepInduction with
  | zero => simp [akpInvPoly]
  | one =>
    simp only [akpInvPoly, threeTermPoly_one, eval_mul, eval_add, eval_C, eval_X, Nat.cast_zero,
      sub_zero, zero_add, mul_inv, ← mul_assoc]
    congr 1; linear_combination -(N - 2 * γ) * hpp
  | more m ih0 ih1 =>
    simp only [akpInvPoly, threeTermPoly_add_two, eval_mul, eval_sub, eval_add, eval_C, eval_X,
      eval_one, ← ih0, ← ih1, mul_inv, ← mul_assoc]
    congr 1
    linear_combination -(akpInvPoly N γ x (m + 1)).eval p⁻¹ *
        (N - 2 * (((m + 1 : ℕ) : K) + γ)) * hpp -
      (akpInvPoly N γ x m).eval p⁻¹ * (((m + 1 : ℕ) : K) + γ) * hpp

private lemma poly_eval_sum {K : Type*} [CommSemiring K] (s : Finset ℕ) (g : ℕ → Polynomial K)
    (z : K) : (∑ k ∈ s, g k).eval z = ∑ k ∈ s, (g k).eval z :=
  map_sum (evalRingHom z) g s

private lemma eq_eval_inv_of_forall_ne_one {K : Type*} [Field K] [CharZero K]
    {P Q : Polynomial K} (h : ∀ q : K, q ≠ 0 → q ≠ 1 → P.eval q = Q.eval q) (z : K) :
    P.eval z = Q.eval z := by
  have hinf : (Set.range fun m : ℕ ↦ ((m + 2 : ℕ) : K)).Infinite :=
    Set.infinite_range_of_injective fun a b hab ↦ by
      have : a + 2 = b + 2 := Nat.cast_injective hab; omega
  have hPQ : P = Q := Polynomial.eq_of_infinite_eval_eq P Q (hinf.mono fun x hx ↦ by
    rcases hx with ⟨m, rfl⟩
    exact h ((m + 2 : ℕ) : K) (Nat.cast_ne_zero.mpr (by omega)) fun h1 ↦ by
      have : m + 2 = 1 := Nat.cast_injective (by simpa using h1); omega)
  rw [hPQ]

/-- Pole-free bivariate hypergeometric expansion of $\mathscr{K}_n(x; p, N, \gamma)$ in powers of
$(p - 1)^{-1}$ over any characteristic-zero field `K` when $p \ne 0$, $p \ne 1$, and
$(\gamma - N)_n \ne 0$. -/
theorem eval_assocKrawtchoukPoly_eq_doubleSum (K : Type*) [Field K] [CharZero K] {p N γ : K}
    (x : K) {n : ℕ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hN : (ascPochhammer K n).eval (γ - N) ≠ 0) :
    (assocKrawtchoukPoly K p N γ n).eval x =
      ((p - 1) / p) ^ n / (ascPochhammer K n).eval (γ - N) *
        ∑ k ∈ range (n + 1),
          (p - 1)⁻¹ ^ k * ∑ j ∈ range (n - k + 1), ampTerm K (N - x) (-N) γ n k j := by
  have hp_sub : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have hargN : -N + γ = γ - N := by ring
  rw [eval_assocKrawtchoukPoly_eq_assocMeixnerPoly K x hp0 hp1 (hargN.symm ▸ hN), hargN,
    eval_assocMeixnerPoly_eq_doubleSum K (-N) γ x n (div_ne_zero hp0 hp_sub),
    show (p / (p - 1))⁻¹ = (p - 1) / p by field_simp [hp0, hp_sub],
    show p / (p - 1) - 1 = (p - 1)⁻¹ by field_simp [hp_sub]; ring,
    show -(-N) - x = N - x by ring, mul_div_right_comm]

/-- Pole-free bivariate hypergeometric expansion of $\mathscr{K}_n(x; p, N, \gamma)$ in powers of
$-p^{-1}$ over any characteristic-zero field `K` when $p \ne 0$ and $(\gamma - N)_n \ne 0$. -/
theorem eval_assocKrawtchoukPoly_eq_doubleSum_tilde (K : Type*) [Field K] [CharZero K]
    {p N γ : K} (x : K) {n : ℕ} (hp0 : p ≠ 0) (hN : (ascPochhammer K n).eval (γ - N) ≠ 0) :
    (assocKrawtchoukPoly K p N γ n).eval x =
      ((ascPochhammer K n).eval (γ - N))⁻¹ *
        ∑ k ∈ range (n + 1),
          (-p⁻¹) ^ k * ∑ j ∈ range (n - k + 1), ampTerm K x (-N) γ n k j := by
  let R : Polynomial K := Polynomial.C ((ascPochhammer K n).eval (γ - N))⁻¹ *
    ∑ k ∈ range (n + 1),
      Polynomial.C ((-1 : K) ^ k * ∑ j ∈ range (n - k + 1), ampTerm K x (-N) γ n k j) *
        Polynomial.X ^ k
  rw [← eval_akpInvPoly_inv N γ x n hp0, eq_eval_inv_of_forall_ne_one (Q := R) (fun q hq0 hq1 ↦ by
    have hp_inv0 : q⁻¹ ≠ 0 := inv_ne_zero hq0
    have hp_inv1 : q⁻¹ ≠ 1 := fun h ↦ hq1 (inv_eq_one.mp h)
    have hsub : q⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hp_inv1
    have hargN : -N + γ = γ - N := by ring
    have heval := eval_akpInvPoly_inv N γ x n hp_inv0
    rw [inv_inv] at heval
    rw [heval, eval_assocKrawtchoukPoly_eq_assocMeixnerPoly K x hp_inv0 hp_inv1 (hargN.symm ▸ hN),
      hargN, eval_assocMeixnerPoly_eq_doubleSum_tilde K (-N) γ x n (div_ne_zero hp_inv0 hsub),
      div_eq_inv_mul]
    simp only [R, eval_mul, eval_C, eval_pow, eval_X, poly_eval_sum]
    congr 1; refine sum_congr rfl fun k _ ↦ ?_
    rw [show (1 - q⁻¹ / (q⁻¹ - 1)) / (q⁻¹ / (q⁻¹ - 1)) = -q by
        field_simp [hq0, hp_inv0, hsub]; ring,
      show (-q) ^ k = (-1 : K) ^ k * q ^ k by rw [← mul_pow]; ring]; ring) p⁻¹]
  simp only [R, eval_mul, eval_C, eval_pow, eval_X, poly_eval_sum]
  congr 1; refine sum_congr rfl fun k _ ↦ ?_
  rw [show (-p⁻¹) ^ k = (-1 : K) ^ k * (p⁻¹) ^ k by rw [← mul_pow]; ring]; ring

/-- First explicit terminating ${}_4F_3(1)$ representation of $\mathscr{K}_n(x; p, N, \gamma)$ in
powers of $(1 - p)^{-1}$. -/
theorem eval_assocKrawtchoukPoly_eq_sum_terminating4F3One (K : Type*) [Field K] [CharZero K]
    {p N γ : K} (x : K) {n : ℕ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hN : (ascPochhammer K n).eval (γ - N) ≠ 0) (hγ1 : (ascPochhammer K n).eval (γ + 1) ≠ 0)
    (hx : (ascPochhammer K n).eval (γ - N + x) ≠ 0) :
    (assocKrawtchoukPoly K p N γ n).eval x =
      ((p - 1) / p) ^ n * ((ascPochhammer K n).eval (γ + 1) / (n ! : K)) *
        ∑ k ∈ range (n + 1), (1 - p)⁻¹ ^ k *
          ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval (γ - N + x)) /
          ((ascPochhammer K k).eval (γ + 1) * (ascPochhammer K k).eval (γ - N)) *
          Hypergeometric.terminating4F3One (n - k) (γ - N + x + (k : K)) (γ - N - 1) γ
            (γ - N + x) (γ - N + (k : K)) (γ + 1 + (k : K)) := by
  have hp_sub : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  have hargN : -N + γ = γ - N := by ring
  have hargN' : γ + -N = γ - N := by ring
  rw [eval_assocKrawtchoukPoly_eq_assocMeixnerPoly K x hp0 hp1 (hargN.symm ▸ hN), hargN,
    eval_assocMeixnerPoly_eq_sum_terminating4F3One K (-N) γ x (div_ne_zero hp0 hp_sub) hγ1
      (hargN'.symm ▸ hN) (by simpa [sub_eq_add_neg] using hx)]
  simp only [hargN', show (p / (p - 1))⁻¹ = (p - 1) / p by field_simp [hp0, hp_sub],
    show 1 - p / (p - 1) = (1 - p)⁻¹ by field_simp [hp_sub, h1p]; ring]
  field_simp [hN, (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n ! : K) ≠ 0)]

/-- Topological-field `Hypergeometric.generalized` form of
`eval_assocKrawtchoukPoly_eq_sum_terminating4F3One`. -/
theorem eval_assocKrawtchoukPoly_eq_sum_generalized (K : Type*) [Field K] [CharZero K]
    [TopologicalSpace K] {p N γ : K} (x : K) {n : ℕ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hN : (ascPochhammer K n).eval (γ - N) ≠ 0) (hγ1 : (ascPochhammer K n).eval (γ + 1) ≠ 0)
    (hx : (ascPochhammer K n).eval (γ - N + x) ≠ 0) :
    (assocKrawtchoukPoly K p N γ n).eval x =
      ((p - 1) / p) ^ n * ((ascPochhammer K n).eval (γ + 1) / (n ! : K)) *
        ∑ k ∈ range (n + 1), (1 - p)⁻¹ ^ k *
          ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval (γ - N + x)) /
          ((ascPochhammer K k).eval (γ + 1) * (ascPochhammer K k).eval (γ - N)) *
          Hypergeometric.generalized ![(k : K) - (n : K), γ - N + x + (k : K), γ - N - 1, γ]
            ![γ - N + x, γ - N + (k : K), γ + 1 + (k : K)] 1 := by
  rw [eval_assocKrawtchoukPoly_eq_sum_terminating4F3One K x hp0 hp1 hN hγ1 hx]
  congr 1; refine sum_congr rfl fun k hk ↦ ?_
  rw [Hypergeometric.terminating4F3One_def,
    Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (i₀ := 0) rfl,
    show -((n - k : ℕ) : K) = (k : K) - (n : K) by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hk))]; ring]

/-- Second explicit terminating ${}_4F_3(1)$ representation of $\mathscr{K}_n(x; p, N, \gamma)$ in
powers of $p^{-1}$. -/
theorem eval_assocKrawtchoukPoly_eq_sum_terminating4F3One_tilde (K : Type*) [Field K] [CharZero K]
    {p N γ : K} (x : K) {n : ℕ} (hp0 : p ≠ 0) (hN : (ascPochhammer K n).eval (γ - N) ≠ 0)
    (hγ1 : (ascPochhammer K n).eval (γ + 1) ≠ 0) (hx : (ascPochhammer K n).eval (γ - x) ≠ 0) :
    (assocKrawtchoukPoly K p N γ n).eval x =
      ((ascPochhammer K n).eval (γ + 1) / (n ! : K)) *
        ∑ k ∈ range (n + 1), p⁻¹ ^ k *
          ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval (γ - x)) /
          ((ascPochhammer K k).eval (γ + 1) * (ascPochhammer K k).eval (γ - N)) *
          Hypergeometric.terminating4F3One (n - k) (γ - x + (k : K)) (γ - N - 1) γ
            (γ - x) (γ - N + (k : K)) (γ + 1 + (k : K)) := by
  let coeff : ℕ → K := fun k ↦
    ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval (γ - x)) /
      ((ascPochhammer K k).eval (γ + 1) * (ascPochhammer K k).eval (γ - N)) *
      Hypergeometric.terminating4F3One (n - k) (γ - x + (k : K)) (γ - N - 1) γ
        (γ - x) (γ - N + (k : K)) (γ + 1 + (k : K))
  let R : Polynomial K := Polynomial.C ((ascPochhammer K n).eval (γ + 1) / (n ! : K)) *
    ∑ k ∈ range (n + 1), Polynomial.C (coeff k) * Polynomial.X ^ k
  rw [← eval_akpInvPoly_inv N γ x n hp0, eq_eval_inv_of_forall_ne_one (Q := R) (fun q hq0 hq1 ↦ by
    have hp_inv0 : q⁻¹ ≠ 0 := inv_ne_zero hq0
    have hp_inv1 : q⁻¹ ≠ 1 := fun h ↦ hq1 (inv_eq_one.mp h)
    have hsub : q⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hp_inv1
    have hargN : -N + γ = γ - N := by ring
    have hargN' : γ + -N = γ - N := by ring
    have heval := eval_akpInvPoly_inv N γ x n hp_inv0
    rw [inv_inv] at heval
    rw [heval, eval_assocKrawtchoukPoly_eq_assocMeixnerPoly K x hp_inv0 hp_inv1 (hargN.symm ▸ hN),
      hargN, eval_assocMeixnerPoly_eq_sum_terminating4F3One_tilde K (-N) γ x
        (div_ne_zero hp_inv0 hsub) hγ1 (hargN'.symm ▸ hN) hx]
    simp only [hargN', R, coeff, eval_mul, eval_C, eval_pow, eval_X, poly_eval_sum,
      show (q⁻¹ / (q⁻¹ - 1) - 1) / (q⁻¹ / (q⁻¹ - 1)) = q by field_simp [hq0, hp_inv0, hsub]; ring]
    field_simp [hN, (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n ! : K) ≠ 0)]
    exact sum_congr rfl fun k _ ↦ by ring) p⁻¹]
  simp only [R, coeff, eval_mul, eval_C, eval_pow, eval_X, poly_eval_sum]
  congr 1; exact sum_congr rfl fun k _ ↦ by ring

/-- Topological-field `Hypergeometric.generalized` form of
`eval_assocKrawtchoukPoly_eq_sum_terminating4F3One_tilde`. -/
theorem eval_assocKrawtchoukPoly_eq_sum_generalized_tilde (K : Type*) [Field K] [CharZero K]
    [TopologicalSpace K] {p N γ : K} (x : K) {n : ℕ} (hp0 : p ≠ 0)
    (hN : (ascPochhammer K n).eval (γ - N) ≠ 0) (hγ1 : (ascPochhammer K n).eval (γ + 1) ≠ 0)
    (hx : (ascPochhammer K n).eval (γ - x) ≠ 0) :
    (assocKrawtchoukPoly K p N γ n).eval x =
      ((ascPochhammer K n).eval (γ + 1) / (n ! : K)) *
        ∑ k ∈ range (n + 1), p⁻¹ ^ k *
          ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval (γ - x)) /
          ((ascPochhammer K k).eval (γ + 1) * (ascPochhammer K k).eval (γ - N)) *
          Hypergeometric.generalized ![(k : K) - (n : K), γ - x + (k : K), γ - N - 1, γ]
            ![γ - x, γ - N + (k : K), γ + 1 + (k : K)] 1 := by
  rw [eval_assocKrawtchoukPoly_eq_sum_terminating4F3One_tilde K x hp0 hN hγ1 hx]
  congr 1; refine sum_congr rfl fun k hk ↦ ?_
  rw [Hypergeometric.terminating4F3One_def,
    Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (i₀ := 0) rfl,
    show -((n - k : ℕ) : K) = (k : K) - (n : K) by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hk))]; ring]

/-- First ${}_4F_3(1)$ representation for $p < 0$, $N - \gamma < 0$, $0 \le \gamma$. -/
theorem eval_assocKrawtchoukPoly_eq_sum_terminating4F3One_of_neg {p N γ x : ℝ} {n : ℕ}
    (hp : p < 0) (hNγ : N - γ < 0) (hγ : 0 ≤ γ)
    (hx : (ascPochhammer ℝ n).eval (γ - N + x) ≠ 0) :
    (assocKrawtchoukPoly ℝ p N γ n).eval x =
      ((p - 1) / p) ^ n * ((ascPochhammer ℝ n).eval (γ + 1) / (n ! : ℝ)) *
        ∑ k ∈ range (n + 1), (1 - p)⁻¹ ^ k *
          ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (γ - N + x)) /
          ((ascPochhammer ℝ k).eval (γ + 1) * (ascPochhammer ℝ k).eval (γ - N)) *
          Hypergeometric.terminating4F3One (n - k) (γ - N + x + (k : ℝ)) (γ - N - 1) γ
            (γ - N + x) (γ - N + (k : ℝ)) (γ + 1 + (k : ℝ)) :=
  eval_assocKrawtchoukPoly_eq_sum_terminating4F3One ℝ x hp.ne (by linarith)
    (ascPochhammer_pos n (γ - N) (by linarith)).ne'
    (ascPochhammer_pos n (γ + 1) (by linarith)).ne' hx

/-- Second ${}_4F_3(1)$ representation for $p < 0$, $N - \gamma < 0$, $0 \le \gamma$. -/
theorem eval_assocKrawtchoukPoly_eq_sum_terminating4F3One_tilde_of_neg {p N γ x : ℝ} {n : ℕ}
    (hp : p < 0) (hNγ : N - γ < 0) (hγ : 0 ≤ γ) (hx : (ascPochhammer ℝ n).eval (γ - x) ≠ 0) :
    (assocKrawtchoukPoly ℝ p N γ n).eval x =
      ((ascPochhammer ℝ n).eval (γ + 1) / (n ! : ℝ)) *
        ∑ k ∈ range (n + 1), p⁻¹ ^ k *
          ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (γ - x)) /
          ((ascPochhammer ℝ k).eval (γ + 1) * (ascPochhammer ℝ k).eval (γ - N)) *
          Hypergeometric.terminating4F3One (n - k) (γ - x + (k : ℝ)) (γ - N - 1) γ
            (γ - x) (γ - N + (k : ℝ)) (γ + 1 + (k : ℝ)) :=
  eval_assocKrawtchoukPoly_eq_sum_terminating4F3One_tilde ℝ x hp.ne
    (ascPochhammer_pos n (γ - N) (by linarith)).ne'
    (ascPochhammer_pos n (γ + 1) (by linarith)).ne' hx

/-- First ${}_4F_3(1)$ representation for $0 < p < 1$, $0 \le \gamma$,
$n \le \lfloor N - \gamma \rfloor$. -/
theorem eval_assocKrawtchoukPoly_eq_sum_terminating4F3One_of_mem_Ioo {p N γ x : ℝ} {n : ℕ}
    (hp0 : 0 < p) (hp1 : p < 1) (hγ : 0 ≤ γ) (hn : n ≤ ⌊N - γ⌋₊)
    (hx : (ascPochhammer ℝ n).eval (γ - N + x) ≠ 0) :
    (assocKrawtchoukPoly ℝ p N γ n).eval x =
      ((p - 1) / p) ^ n * ((ascPochhammer ℝ n).eval (γ + 1) / (n ! : ℝ)) *
        ∑ k ∈ range (n + 1), (1 - p)⁻¹ ^ k *
          ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (γ - N + x)) /
          ((ascPochhammer ℝ k).eval (γ + 1) * (ascPochhammer ℝ k).eval (γ - N)) *
          Hypergeometric.terminating4F3One (n - k) (γ - N + x + (k : ℝ)) (γ - N - 1) γ
            (γ - N + x) (γ - N + (k : ℝ)) (γ + 1 + (k : ℝ)) :=
  eval_assocKrawtchoukPoly_eq_sum_terminating4F3One ℝ x hp0.ne' hp1.ne
    (ascPochhammer_sub_ne_zero_of_le_floor hn) (ascPochhammer_pos n (γ + 1) (by linarith)).ne' hx

/-- Second ${}_4F_3(1)$ representation for $0 < p$, $0 \le \gamma$,
$n \le \lfloor N - \gamma \rfloor$. -/
theorem eval_assocKrawtchoukPoly_eq_sum_terminating4F3One_tilde_of_pos_le_floor {p N γ x : ℝ}
    {n : ℕ} (hp0 : 0 < p) (hγ : 0 ≤ γ) (hn : n ≤ ⌊N - γ⌋₊)
    (hx : (ascPochhammer ℝ n).eval (γ - x) ≠ 0) :
    (assocKrawtchoukPoly ℝ p N γ n).eval x =
      ((ascPochhammer ℝ n).eval (γ + 1) / (n ! : ℝ)) *
        ∑ k ∈ range (n + 1), p⁻¹ ^ k *
          ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (γ - x)) /
          ((ascPochhammer ℝ k).eval (γ + 1) * (ascPochhammer ℝ k).eval (γ - N)) *
          Hypergeometric.terminating4F3One (n - k) (γ - x + (k : ℝ)) (γ - N - 1) γ
            (γ - x) (γ - N + (k : ℝ)) (γ + 1 + (k : ℝ)) :=
  eval_assocKrawtchoukPoly_eq_sum_terminating4F3One_tilde ℝ x hp0.ne'
    (ascPochhammer_sub_ne_zero_of_le_floor hn) (ascPochhammer_pos n (γ + 1) (by linarith)).ne' hx

/-- First ${}_4F_3(1)$ representation for $1 < p$, $N - \gamma < 0$, $0 \le \gamma$. -/
theorem eval_assocKrawtchoukPoly_eq_sum_terminating4F3One_of_one_lt {p N γ x : ℝ} {n : ℕ}
    (hp : 1 < p) (hNγ : N - γ < 0) (hγ : 0 ≤ γ)
    (hx : (ascPochhammer ℝ n).eval (γ - N + x) ≠ 0) :
    (assocKrawtchoukPoly ℝ p N γ n).eval x =
      ((p - 1) / p) ^ n * ((ascPochhammer ℝ n).eval (γ + 1) / (n ! : ℝ)) *
        ∑ k ∈ range (n + 1), (1 - p)⁻¹ ^ k *
          ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (γ - N + x)) /
          ((ascPochhammer ℝ k).eval (γ + 1) * (ascPochhammer ℝ k).eval (γ - N)) *
          Hypergeometric.terminating4F3One (n - k) (γ - N + x + (k : ℝ)) (γ - N - 1) γ
            (γ - N + x) (γ - N + (k : ℝ)) (γ + 1 + (k : ℝ)) :=
  eval_assocKrawtchoukPoly_eq_sum_terminating4F3One ℝ x (by linarith) (by linarith)
    (ascPochhammer_pos n (γ - N) (by linarith)).ne'
    (ascPochhammer_pos n (γ + 1) (by linarith)).ne' hx

/-- Second ${}_4F_3(1)$ representation for $1 < p$, $N - \gamma < 0$, $0 \le \gamma$. -/
theorem eval_assocKrawtchoukPoly_eq_sum_terminating4F3One_tilde_of_one_lt {p N γ x : ℝ} {n : ℕ}
    (hp : 1 < p) (hNγ : N - γ < 0) (hγ : 0 ≤ γ) (hx : (ascPochhammer ℝ n).eval (γ - x) ≠ 0) :
    (assocKrawtchoukPoly ℝ p N γ n).eval x =
      ((ascPochhammer ℝ n).eval (γ + 1) / (n ! : ℝ)) *
        ∑ k ∈ range (n + 1), p⁻¹ ^ k *
          ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (γ - x)) /
          ((ascPochhammer ℝ k).eval (γ + 1) * (ascPochhammer ℝ k).eval (γ - N)) *
          Hypergeometric.terminating4F3One (n - k) (γ - x + (k : ℝ)) (γ - N - 1) γ
            (γ - x) (γ - N + (k : ℝ)) (γ + 1 + (k : ℝ)) :=
  eval_assocKrawtchoukPoly_eq_sum_terminating4F3One_tilde ℝ x (by linarith)
    (ascPochhammer_pos n (γ - N) (by linarith)).ne'
    (ascPochhammer_pos n (γ + 1) (by linarith)).ne' hx

end ExplicitRepresentations

end Papers.arxiv_2306_05371
