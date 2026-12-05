module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hye Kyung Kim,
   "Generalized degenerate stirling numbers arising from degenerate boson normal ordering",
   arXiv:2305.04302 (v1), https://arxiv.org/abs/2305.04302v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.RStirling
public import PaperLib.RingTheory.WeylAlgebra.Hypergeometric
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Degenerate $r$-Stirling Numbers of the Second Kind and Degenerate $r$-Bell Recurrences

Formalization of the degenerate $r$-Stirling numbers of the second kind
${n + r \brace k + r}_{r, \lambda}$, the degenerate $r$-Bell polynomials
$\phi_{n, \lambda}^{(r)}(x)$ and numbers $\phi_{n, \lambda}^{(r)}$, their Weyl-pair normal
ordering, formal and real-analytic exponential generating functions, and recurrence relations,
under standard Lean axioms.

## Main declarations

- `degRStirlingSecond`, `degRStirlingSecond_succ_succ`, `degRStirlingSecond_succ_zero`,
  `degRStirlingSecond_zero_right`, `degRStirlingSecond_zero_lam`, `tendsto_degRStirlingSecond_zero`:
  degenerate $r$-Stirling numbers, recurrences, and Broder limits.
- `degenerateDescPochhammer_comp_add_natCast_eq_sum`, `degenerateDescFactorial_add_natCast_eq_sum`,
  `eq_degRStirlingSecond_of_sum_descPochhammer`, `isWeylPair_euler_add_degDescFactorial_eq_sum`:
  falling Pochhammer expansions, uniqueness, and Weyl-pair Euler normal ordering.
- `degRBellPoly`, `degRBellEval`, `degRBellNumber`, `degRBellEval_eq_sum_degenerateBellPoly`:
  degenerate $r$-Bell polynomials, numbers, and Chu--Vandermonde convolution.
- `degRBell_powerSeries_eq`, `hasSum_degRBellEval`, `tsum_degRBellEval`,
  `hasSum_degRBellEval_norm_sq`, `tsum_degRBellEval_norm_sq`: formal and convergent real EGFs.
- `degenerateDescFactorial_neg_self`, `degRBellEval_succ_eq_sum_shift`,
  `degRBellEval_succ_eq_sum_degDescFactorial`, `degRBellEval_norm_sq_succ_eq_sum_shift`,
  `degRBellEval_norm_sq_succ_eq_sum_degDescFactorial`, `degRBellNumber_succ_eq_sum_shift`,
  `degRBellNumber_succ_eq_sum_degDescFactorial`, `exists_degRBell_witness`: recurrences, complex
  and unit-circle specializations, and separation witnesses.

## Source correspondence

Source: `main.tex` (`arXiv:2305.04302v1`), Eqs. (39)--(45) and
Thms. 9--10: Eq. (39) (`degRStirlingSecond`, `degRStirlingSecond_succ_succ`), Eq. (40)
(`degRBellPoly`, `degRBellEval`, `degRBellNumber`), Eq. (41)
(`isWeylPair_euler_add_degDescFactorial_eq_sum`), Eq. (42) and Thm. 9 (`degRBell_powerSeries_eq`,
`hasSum_degRBellEval`), Eqs. (43)--(45) and Thm. 10 (`derivative_degRBell_powerSeries`,
`derivative_degExp`, `degRBellEval_succ_eq_sum_shift`, `degRBellEval_succ_eq_sum_degDescFactorial`,
`degRBellNumber_succ_eq_sum_shift`, `degRBellNumber_succ_eq_sum_degDescFactorial`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_04302

open Finset Polynomial
open scoped Topology PowerSeries

/-! ### Degenerate r-Stirling numbers of the second kind -/

section DegRStirlingSecond

variable {A : Type*} [CommRing A]

/-- The degenerate $r$-Stirling number of the second kind
${n + r \brace k + r}_{r, \lambda} = \sum_{m=0}^{n} \binom{n}{m} (r)_{n-m, \lambda}
S_{2, \lambda}(m, k)$ over a commutative ring $A$. -/
def degRStirlingSecond (lam : A) (r n k : ℕ) : A :=
  ∑ m ∈ Finset.range (n + 1),
    (n.choose m : A) * degenerateDescFactorial lam (r : A) (n - m) *
      degenerateStirlingSecond lam m k

/-- Unfolding identity for `degRStirlingSecond`. -/
theorem degRStirlingSecond_def (lam : A) (r n k : ℕ) :
    degRStirlingSecond lam r n k =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : A) *
        degenerateDescFactorial lam (r : A) (n - m) * degenerateStirlingSecond lam m k := rfl

/-- Degenerate $r$-Stirling numbers of the second kind vanish above the diagonal ($n < k$). -/
theorem degRStirlingSecond_eq_zero_of_lt (lam : A) (r : ℕ) {n k : ℕ} (h : n < k) :
    degRStirlingSecond lam r n k = 0 := by
  rw [degRStirlingSecond_def]
  exact Finset.sum_eq_zero fun m hm ↦ by
    simp [degenerateStirlingSecond_eq_zero_of_lt lam (lt_of_lt_of_le (Finset.mem_range.mp hm) h)]

/-- Base diagonal evaluation ${r \brace r}_{r, \lambda} = 1$. -/
@[simp 1100, grind =] theorem degRStirlingSecond_zero_zero (lam : A) (r : ℕ) :
    degRStirlingSecond lam r 0 0 = 1 := by simp [degRStirlingSecond_def]

/-- Main-diagonal evaluation ${n + r \brace n + r}_{r, \lambda} = 1$. -/
@[simp, grind =] theorem degRStirlingSecond_self (lam : A) (r n : ℕ) :
    degRStirlingSecond lam r n n = 1 := by
  rw [degRStirlingSecond_def, Finset.sum_range_succ]
  have hlow : ∑ m ∈ Finset.range n, (n.choose m : A) *
      degenerateDescFactorial lam (r : A) (n - m) * degenerateStirlingSecond lam m n = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      simp [degenerateStirlingSecond_eq_zero_of_lt lam (Finset.mem_range.mp hm)]
  simp [hlow]

/-- Specialization at $r = 0$: ${n \brace k}_{0, \lambda} = S_{2, \lambda}(n, k)$. -/
@[simp, grind =] theorem degRStirlingSecond_zero_left_param (lam : A) (n k : ℕ) :
    degRStirlingSecond lam 0 n k = degenerateStirlingSecond lam n k := by
  rw [degRStirlingSecond_def, Nat.cast_zero, Finset.sum_range_succ]
  have hlow : ∑ m ∈ Finset.range n, (n.choose m : A) *
      degenerateDescFactorial lam 0 (n - m) * degenerateStirlingSecond lam m k = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.mp hm)
      have hsub : n - m = d + 1 := by omega
      simp [hsub]
  simp [hlow]

/-- Ring homomorphisms preserve `degRStirlingSecond`. -/
theorem map_degRStirlingSecond {B : Type*} [CommRing B] (f : A →+* B) (lam : A) (r n k : ℕ) :
    f (degRStirlingSecond lam r n k) = degRStirlingSecond (f lam) r n k := by
  simp [degRStirlingSecond_def, RingHom.map_degenerateDescFactorial,
    RingHom.map_degenerateStirlingSecond]

private lemma degenerateDescPochhammer_comp_add_C (lam y : A) (n : ℕ) :
    (degenerateDescPochhammer A lam n).comp (X + C y) =
      degenerateDescFactorial (C lam) (X + C y) n := by
  rw [degenerateDescPochhammer_def, degenerateDescFactorial_def, Polynomial.prod_comp]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [sub_comp, X_comp, C_comp, map_mul, map_natCast]

private lemma degenerateDescFactorial_C_X (lam : A) (m : ℕ) :
    degenerateDescFactorial (C lam) (X : A[X]) m = degenerateDescPochhammer A lam m := by
  rw [degenerateDescFactorial_def, degenerateDescPochhammer_def]
  exact Finset.prod_congr rfl fun k _ ↦ by simp only [map_mul, map_natCast]

/-- Polynomial falling Pochhammer expansion
$(X + r)_{n, \lambda} = \sum_{k=0}^{n} {n + r \brace k + r}_{r, \lambda} X^{\underline{k}}$
in $A[X]$ over any commutative ring $A$. -/
theorem degenerateDescPochhammer_comp_add_natCast_eq_sum (lam : A) (r n : ℕ) :
    (degenerateDescPochhammer A lam n).comp (X + C (r : A)) =
      ∑ k ∈ Finset.range (n + 1), C (degRStirlingSecond lam r n k) * descPochhammer A k := by
  rw [degenerateDescPochhammer_comp_add_C, degenerateDescFactorial_add]
  calc
    ∑ m ∈ Finset.range (n + 1), (n.choose m : A[X]) * degenerateDescFactorial (C lam) X m *
        degenerateDescFactorial (C lam) (C (r : A)) (n - m)
      = ∑ m ∈ Finset.range (n + 1),
          C ((n.choose m : A) * degenerateDescFactorial lam (r : A) (n - m)) *
            degenerateDescPochhammer A lam m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hC : degenerateDescFactorial (C lam) (C (r : A)) (n - m) =
            C (degenerateDescFactorial lam (r : A) (n - m)) := by
          simpa using (RingHom.map_degenerateDescFactorial (C : A →+* A[X]) lam (r : A)
            (n - m)).symm
        rw [degenerateDescFactorial_C_X, hC, map_mul, map_natCast]; ring
    _ = ∑ m ∈ Finset.range (n + 1),
          C ((n.choose m : A) * degenerateDescFactorial lam (r : A) (n - m)) *
            ∑ k ∈ Finset.range (n + 1),
              C (degenerateStirlingSecond lam m k) * descPochhammer A k := by
        refine Finset.sum_congr rfl fun m hm ↦ congrArg (C _ * ·) ?_
        rw [degenerateDescPochhammer_eq_sum_degenerateStirlingSecond]
        refine Finset.sum_subset (Finset.range_mono (by
          have := Finset.mem_range.mp hm; omega)) fun k _ hk ↦ ?_
        have hmk : m < k := by simp only [Finset.mem_range, not_lt] at hk; omega
        simp [degenerateStirlingSecond_eq_zero_of_lt lam hmk]
    _ = ∑ k ∈ Finset.range (n + 1), C (degRStirlingSecond lam r n k) * descPochhammer A k := by
        simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [degRStirlingSecond_def, map_sum, Finset.sum_mul]

/-- Evaluation falling Pochhammer expansion
$(x + r)_{n, \lambda} = \sum_{k=0}^{n} {n + r \brace k + r}_{r, \lambda} x^{\underline{k}}$
over any commutative ring $A$. -/
theorem degenerateDescFactorial_add_natCast_eq_sum (lam x : A) (r n : ℕ) :
    degenerateDescFactorial lam (x + (r : A)) n =
      ∑ k ∈ Finset.range (n + 1), degRStirlingSecond lam r n k * (descPochhammer A k).eval x := by
  simpa [eval_comp, eval_finsetSum] using
    congrArg (eval x) (degenerateDescPochhammer_comp_add_natCast_eq_sum lam r n)

private lemma eq_of_sum_C_mul_descPochhammer_eq :
    ∀ (N : ℕ) (a b : ℕ → A),
      ∑ j ∈ Finset.range N, C (a j) * descPochhammer A j =
        ∑ j ∈ Finset.range N, C (b j) * descPochhammer A j →
      ∀ k < N, a k = b k
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | N + 1, a, b, h, k, hk => by
    have hcoeff := congrArg (fun p : A[X] ↦ p.coeff N) h
    simp only [Finset.sum_range_succ, coeff_add, finsetSum_coeff, coeff_C_mul,
      coeff_descPochhammer, Nat.signedStirlingFirst_self, Int.cast_one, mul_one] at hcoeff
    have hlow : ∀ c : ℕ → A, ∑ j ∈ Finset.range N, c j * (Nat.signedStirlingFirst j N : A) = 0 :=
      fun c ↦ Finset.sum_eq_zero fun j hj ↦ by
        rw [Nat.signedStirlingFirst_eq_zero_of_lt (Finset.mem_range.mp hj), Int.cast_zero, mul_zero]
    rw [hlow a, hlow b, zero_add, zero_add] at hcoeff
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
      exact eq_of_sum_C_mul_descPochhammer_eq N a b (add_right_cancel h) k hlt
    · exact hcoeff

/-- Uniqueness of the coefficients ${n + r \brace k + r}_{r, \lambda}$ in the falling Pochhammer
basis expansion of $(X + r)_{n, \lambda}$ over any commutative ring $A$. -/
theorem eq_degRStirlingSecond_of_sum_descPochhammer (lam : A) (r n : ℕ) (c : ℕ → A)
    (h : (degenerateDescPochhammer A lam n).comp (X + C (r : A)) =
      ∑ k ∈ Finset.range (n + 1), C (c k) * descPochhammer A k)
    {k : ℕ} (hk : k ≤ n) :
    c k = degRStirlingSecond lam r n k :=
  eq_of_sum_C_mul_descPochhammer_eq (n + 1) c (degRStirlingSecond lam r n)
    (h.symm.trans (degenerateDescPochhammer_comp_add_natCast_eq_sum lam r n)) k
    (Nat.lt_succ_of_le hk)

private lemma descPochhammer_mul_X_add_sub (lam : A) (r n k : ℕ) :
    descPochhammer A k * (X + C (r : A) - C ((n : A) * lam)) =
      descPochhammer A (k + 1) + C (((k + r : ℕ) : A) - (n : A) * lam) * descPochhammer A k := by
  rw [descPochhammer_succ_right]; simp only [Nat.cast_add, map_sub, map_add, map_natCast]; ring

private lemma degRStirlingSecond_succ_expand (lam : A) (r n : ℕ) :
    (degenerateDescPochhammer A lam (n + 1)).comp (X + C (r : A)) =
      ∑ m ∈ Finset.range (n + 2), C (match m with
          | 0 => ((r : A) - (n : A) * lam) * degRStirlingSecond lam r n 0
          | j + 1 => degRStirlingSecond lam r n j +
              (((j + 1 + r : ℕ) : A) - (n : A) * lam) * degRStirlingSecond lam r n (j + 1)) *
        descPochhammer A m := by
  let c : ℕ → A := fun m ↦ match m with
    | 0 => ((r : A) - (n : A) * lam) * degRStirlingSecond lam r n 0
    | j + 1 => degRStirlingSecond lam r n j +
        (((j + 1 + r : ℕ) : A) - (n : A) * lam) * degRStirlingSecond lam r n (j + 1)
  have hstep : (degenerateDescPochhammer A lam (n + 1)).comp (X + C (r : A)) =
      (∑ k ∈ Finset.range (n + 1), C (degRStirlingSecond lam r n k) * descPochhammer A k) *
        (X + C (r : A) - C ((n : A) * lam)) := by
    rw [degenerateDescPochhammer_succ, mul_comp, sub_comp, X_comp, C_comp,
      degenerateDescPochhammer_comp_add_natCast_eq_sum]
  rw [hstep, Finset.sum_mul]
  simp_rw [mul_assoc, descPochhammer_mul_X_add_sub, mul_add, ← mul_assoc, ← map_mul,
    Finset.sum_add_distrib]
  have hshift :
      ∑ k ∈ Finset.range (n + 1),
          C (degRStirlingSecond lam r n k * (((k + r : ℕ) : A) - (n : A) * lam)) *
            descPochhammer A k =
        C (c 0) * descPochhammer A 0 + ∑ k ∈ Finset.range (n + 1),
          C ((((k + 1 + r : ℕ) : A) - (n : A) * lam) * degRStirlingSecond lam r n (k + 1)) *
            descPochhammer A (k + 1) := by
    have htop : C (degRStirlingSecond lam r n (n + 1) *
        (((n + 1 + r : ℕ) : A) - (n : A) * lam)) * descPochhammer A (n + 1) = 0 := by
      simp [degRStirlingSecond_eq_zero_of_lt lam r n.lt_succ_self]
    rw [← add_zero (∑ k ∈ Finset.range (n + 1), _), ← htop,
      ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ']
    simp only [zero_add, c, mul_comm (degRStirlingSecond lam r n 0)]; rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm (degRStirlingSecond lam r n (k + 1))]
  rw [hshift, add_comm (C (c 0) * descPochhammer A 0), ← add_assoc,
    Finset.sum_range_succ' (fun m ↦ C (c m) * descPochhammer A m) (n + 1)]
  simp only [c, ← Finset.sum_add_distrib, ← add_mul, ← map_add]

/-- Triangular recurrence for degenerate $r$-Stirling numbers of the second kind:
${n + 1 + r \brace k + 1 + r}_{r, \lambda} = {n + r \brace k + r}_{r, \lambda} +
(k + 1 + r - n\lambda)\, {n + r \brace k + 1 + r}_{r, \lambda}$ over any commutative ring $A$. -/
theorem degRStirlingSecond_succ_succ (lam : A) (r n k : ℕ) :
    degRStirlingSecond lam r (n + 1) (k + 1) =
      degRStirlingSecond lam r n k +
        (((k + 1 + r : ℕ) : A) - (n : A) * lam) * degRStirlingSecond lam r n (k + 1) := by
  by_cases hkn : k ≤ n
  · exact (eq_degRStirlingSecond_of_sum_descPochhammer lam r (n + 1) _
      (degRStirlingSecond_succ_expand lam r n) (Nat.succ_le_succ hkn)).symm
  · have hlt : n < k := by omega
    rw [degRStirlingSecond_eq_zero_of_lt lam r (Nat.succ_lt_succ hlt),
      degRStirlingSecond_eq_zero_of_lt lam r hlt,
      degRStirlingSecond_eq_zero_of_lt lam r (Nat.lt_succ_of_lt hlt), mul_zero, add_zero]

/-- Left-column recurrence ${n + 1 + r \brace r}_{r, \lambda} =
(r - n\lambda)\, {n + r \brace r}_{r, \lambda}$ over any commutative ring $A$. -/
theorem degRStirlingSecond_succ_zero (lam : A) (r n : ℕ) :
    degRStirlingSecond lam r (n + 1) 0 =
      ((r : A) - (n : A) * lam) * degRStirlingSecond lam r n 0 :=
  (eq_degRStirlingSecond_of_sum_descPochhammer lam r (n + 1) _
    (degRStirlingSecond_succ_expand lam r n) (Nat.zero_le _)).symm

/-- Left-column closed form ${n + r \brace r}_{r, \lambda} = (r)_{n, \lambda}$ over any
commutative ring $A$. -/
theorem degRStirlingSecond_zero_right (lam : A) (r n : ℕ) :
    degRStirlingSecond lam r n 0 = degenerateDescFactorial lam (r : A) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [degRStirlingSecond_succ_zero, ih, degenerateDescFactorial_succ, mul_comm]

/-- Specialization at $\lambda = 0$ recovers Broder's $r$-Stirling numbers of the second kind:
${n + r \brace k + r}_{r, 0} = \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r$. -/
@[simp, grind =] theorem degRStirlingSecond_zero_lam (r n k : ℕ) :
    degRStirlingSecond (0 : A) r n k = (Nat.rStirlingSecond r (n + r) (k + r) : A) := by
  rw [Nat.rStirlingSecond_add_add]
  induction n generalizing k with
  | zero => cases k with
    | zero => simp
    | succ k => rw [degRStirlingSecond_eq_zero_of_lt (0 : A) r (Nat.zero_lt_succ k),
        Nat.rStirlingSecondAux_zero_succ, Nat.cast_zero]
  | succ n ih => cases k with
    | zero => rw [degRStirlingSecond_succ_zero, mul_zero, sub_zero, ih 0,
        Nat.rStirlingSecondAux_succ_zero, Nat.cast_mul]
    | succ k => rw [degRStirlingSecond_succ_succ, mul_zero, sub_zero, ih k, ih (k + 1),
        Nat.rStirlingSecondAux_succ_succ]; push_cast; ring

/-- Classical limit $\lim_{\lambda \to 0} {n + r \brace k + r}_{r, \lambda} =
\genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r$ in $\mathbb{R}$. -/
theorem tendsto_degRStirlingSecond_zero (r n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degRStirlingSecond lam r n k) (𝓝 0)
      (𝓝 (Nat.rStirlingSecond r (n + r) (k + r) : ℝ)) := by
  have hc : Continuous (fun lam : ℝ ↦ degRStirlingSecond lam r n k) := by
    simp only [degRStirlingSecond_def, degenerateDescFactorial_def, degenerateStirlingSecond_def,
      degenerateStirlingFirst_def]; fun_prop
  simpa [degRStirlingSecond_zero_lam] using hc.tendsto 0

end DegRStirlingSecond

/-! ### Weyl-pair Euler normal ordering -/

section WeylNormalOrdering

private lemma isWeylPair_aeval_descPochhammer_euler {A B : Type*} [CommRing A] [Ring B]
    [Algebra A B] {x d : B} (h : IsWeylPair (fun _ : Unit ↦ x) (fun _ : Unit ↦ d)) (k : ℕ) :
    aeval (x * d) (descPochhammer A k) = x ^ k * d ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, map_mul, ih, map_sub, aeval_X, map_natCast]
    calc
      (x ^ k * d ^ k) * (x * d - (k : B))
        = x ^ k * (d ^ k * (x * d - (k : B))) := mul_assoc _ _ _
      _ = x ^ k * ((x * d) * d ^ k) := by rw [← h.euler_mul_d_pow () k]
      _ = (x ^ k * x) * (d * d ^ k) := by simp only [mul_assoc]
      _ = x ^ (k + 1) * d ^ (k + 1) := by rw [← pow_succ, ← pow_succ']

private lemma list_range_prod_eq_finset_prod {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).prod = ∏ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ih, Finset.prod_range_succ]

/-- **Weyl-pair Euler normal-ordering identity**: for any Weyl pair $(x, d)$ in an $A$-algebra $B$
over a commutative ring $A$,
$\prod_{k=0}^{n-1} (xd + r - k\lambda) = \sum_{k=0}^{n} {n + r \brace k + r}_{r, \lambda}
x^k d^k$. -/
theorem isWeylPair_euler_add_degDescFactorial_eq_sum {A B : Type*} [CommRing A] [Ring B]
    [Algebra A B] {x d : B} (h : IsWeylPair (fun _ : Unit ↦ x) (fun _ : Unit ↦ d))
    (lam : A) (r n : ℕ) :
    ((List.range n).map fun k : ℕ ↦ (x * d + (r : B)) - algebraMap A B ((k : A) * lam)).prod =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap A B (degRStirlingSecond lam r n k) * (x ^ k * d ^ k) := by
  let p : A[X] := (degenerateDescPochhammer A lam n).comp (X + C (r : A))
  have hp_prod : p = ((List.range n).map fun k : ℕ ↦
      X + C (r : A) - C ((k : A) * lam)).prod := by
    rw [list_range_prod_eq_finset_prod]; dsimp only [p]
    rw [degenerateDescPochhammer_def, Polynomial.prod_comp]
    exact Finset.prod_congr rfl fun k _ ↦ by simp [sub_comp]
  have hL : aeval (x * d) p = ((List.range n).map fun k : ℕ ↦
      (x * d + (r : B)) - algebraMap A B ((k : A) * lam)).prod := by
    rw [hp_prod, map_list_prod, List.map_map]; congr 1
    exact List.map_congr_left fun k _ ↦ by simp [Function.comp_apply]
  have hR : aeval (x * d) p = ∑ k ∈ Finset.range (n + 1),
      algebraMap A B (degRStirlingSecond lam r n k) * (x ^ k * d ^ k) := by
    dsimp only [p]; rw [degenerateDescPochhammer_comp_add_natCast_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, aeval_C, isWeylPair_aeval_descPochhammer_euler h k]
  exact hL.symm.trans hR

end WeylNormalOrdering

/-! ### Degenerate r-Bell polynomials and numbers -/

section DegRBell

variable (A : Type*) [CommRing A]

/-- The degenerate $r$-Bell polynomial
$\phi_{n, \lambda}^{(r)}(X) = \sum_{k=0}^{n} {n + r \brace k + r}_{r, \lambda} X^k \in A[X]$
over a commutative ring $A$. -/
noncomputable def degRBellPoly (lam : A) (r n : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (n + 1), C (degRStirlingSecond lam r n k) * X ^ k

/-- Unfolding identity for `degRBellPoly`. -/
theorem degRBellPoly_def (lam : A) (r n : ℕ) : degRBellPoly A lam r n =
    ∑ k ∈ Finset.range (n + 1), C (degRStirlingSecond lam r n k) * X ^ k := rfl

variable {A}

/-- Evaluation of the degenerate $r$-Bell polynomial
$\phi_{n, \lambda}^{(r)}(x) = \sum_{k=0}^{n} {n + r \brace k + r}_{r, \lambda} x^k$ in $A$. -/
def degRBellEval (lam x : A) (r n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), degRStirlingSecond lam r n k * x ^ k

/-- Unfolding identity for `degRBellEval`. -/
theorem degRBellEval_def (lam x : A) (r n : ℕ) :
    degRBellEval lam x r n = ∑ k ∈ Finset.range (n + 1), degRStirlingSecond lam r n k * x ^ k := rfl

/-- The degenerate $r$-Bell number $\phi_{n, \lambda}^{(r)} = \phi_{n, \lambda}^{(r)}(1)$
in $A$. -/
def degRBellNumber (lam : A) (r n : ℕ) : A := degRBellEval lam 1 r n

/-- Unfolding identity for `degRBellNumber`. -/
theorem degRBellNumber_def (lam : A) (r n : ℕ) :
    degRBellNumber lam r n = degRBellEval lam 1 r n := rfl

/-- Polynomial evaluation of `degRBellPoly` recovers `degRBellEval`. -/
@[simp, grind =] theorem eval_degRBellPoly (lam x : A) (r n : ℕ) :
    (degRBellPoly A lam r n).eval x = degRBellEval lam x r n := by
  simp [degRBellPoly_def, degRBellEval_def, eval_finsetSum]

/-- The $k$-th coefficient of `degRBellPoly A lam r n` is `degRStirlingSecond lam r n k`. -/
@[simp, grind =] theorem coeff_degRBellPoly (lam : A) (r n k : ℕ) :
    (degRBellPoly A lam r n).coeff k = degRStirlingSecond lam r n k := by
  rw [degRBellPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (degRStirlingSecond_eq_zero_of_lt lam r (by omega)).symm

/-- Base evaluation $\phi_{0, \lambda}^{(r)}(x) = 1$. -/
@[simp, grind =] theorem degRBellEval_zero_n (lam x : A) (r : ℕ) :
    degRBellEval lam x r 0 = 1 := by simp [degRBellEval_def]

/-- Degree-1 evaluation $\phi_{1, \lambda}^{(r)}(x) = x + r$. -/
theorem degRBellEval_one_n (lam x : A) (r : ℕ) : degRBellEval lam x r 1 = x + (r : A) := by
  rw [degRBellEval_def, Finset.sum_range_succ, Finset.sum_range_one,
    degRStirlingSecond_zero_right, degRStirlingSecond_self]; simp [add_comm]

/-- Specialization at $r = 0$: $\phi_{n, \lambda}^{(0)}(x) = \phi_{n, \lambda}(x)$. -/
@[simp, grind =] theorem degRBellEval_zero_r (lam x : A) (n : ℕ) :
    degRBellEval lam x 0 n = degenerateBellPoly lam x n := by
  simp [degRBellEval_def, degenerateBellPoly_def]

/-- Base degenerate $r$-Bell number $\phi_{0, \lambda}^{(r)} = 1$. -/
@[simp, grind =] theorem degRBellNumber_zero_n (lam : A) (r : ℕ) :
    degRBellNumber lam r 0 = 1 := by simp [degRBellNumber_def]

/-- Degree-1 degenerate $r$-Bell number $\phi_{1, \lambda}^{(r)} = 1 + r$. -/
theorem degRBellNumber_one_n (lam : A) (r : ℕ) : degRBellNumber lam r 1 = 1 + (r : A) := by
  rw [degRBellNumber_def, degRBellEval_one_n]

/-- Sum expansion $\phi_{n, \lambda}^{(r)} = \sum_{k=0}^{n} {n + r \brace k + r}_{r, \lambda}$. -/
theorem degRBellNumber_eq_sum (lam : A) (r n : ℕ) :
    degRBellNumber lam r n = ∑ k ∈ Finset.range (n + 1), degRStirlingSecond lam r n k := by
  simp [degRBellNumber_def, degRBellEval_def]

/-- Ring homomorphisms preserve `degRBellEval`. -/
theorem map_degRBellEval {B : Type*} [CommRing B] (f : A →+* B) (lam x : A) (r n : ℕ) :
    f (degRBellEval lam x r n) = degRBellEval (f lam) (f x) r n := by
  simp [degRBellEval_def, map_degRStirlingSecond]

/-- Ring homomorphisms preserve `degRBellNumber`. -/
theorem map_degRBellNumber {B : Type*} [CommRing B] (f : A →+* B) (lam : A) (r n : ℕ) :
    f (degRBellNumber lam r n) = degRBellNumber (f lam) r n := by
  simpa [degRBellNumber_def] using map_degRBellEval f lam 1 r n

/-- Chu--Vandermonde convolution identity
$\phi_{n, \lambda}^{(r)}(x) = \sum_{m=0}^{n} \binom{n}{m} (r)_{n-m, \lambda}\,
\phi_{m, \lambda}(x)$ over any commutative ring $A$. -/
theorem degRBellEval_eq_sum_degenerateBellPoly (lam x : A) (r n : ℕ) :
    degRBellEval lam x r n = ∑ m ∈ Finset.range (n + 1), (n.choose m : A) *
      degenerateDescFactorial lam (r : A) (n - m) * degenerateBellPoly lam x m := by
  calc
    degRBellEval lam x r n = ∑ k ∈ Finset.range (n + 1), (∑ m ∈ Finset.range (n + 1),
        (n.choose m : A) * degenerateDescFactorial lam (r : A) (n - m) *
          degenerateStirlingSecond lam m k) * x ^ k := by
        simp [degRBellEval_def, degRStirlingSecond_def]
    _ = ∑ m ∈ Finset.range (n + 1), (n.choose m : A) * degenerateDescFactorial lam (r : A) (n - m) *
          ∑ k ∈ Finset.range (n + 1), degenerateStirlingSecond lam m k * x ^ k := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ m ∈ Finset.range (n + 1), (n.choose m : A) * degenerateDescFactorial lam (r : A) (n - m) *
          degenerateBellPoly lam x m := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        congr 1; rw [degenerateBellPoly_def]; symm
        refine Finset.sum_subset (Finset.range_mono (by
          have := Finset.mem_range.mp hm; omega)) fun k _ hk ↦ ?_
        have hmk : m < k := by simp only [Finset.mem_range, not_lt] at hk; omega
        simp [degenerateStirlingSecond_eq_zero_of_lt lam hmk]

end DegRBell

/-! ### Formal and real-analytic exponential generating functions -/

section GeneratingFunctions

private lemma inv_factorial_mul_inv_factorial_eq_choose {n k : ℕ} (hk : k ≤ n) :
    (k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹ = (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) := by
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  linarith

/-- Formal exponential generating series for degenerate $r$-Bell polynomials:
$\sum_{n=0}^{\infty} \phi_{n, \lambda}^{(r)}(x) \frac{X^n}{n!} =
e_\lambda^r(X)\, \exp\!\bigl(x (e_\lambda(X) - 1)\bigr)$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem degRBell_powerSeries_eq {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) (r : ℕ) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * degRBellEval lam x r n) =
      PowerSeries.degExp lam (r : R) *
        (PowerSeries.exp R).subst (PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)) := by
  rw [mul_comm, PowerSeries.exp_C_mul_degExp_sub_one]; ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, degRBellEval_eq_sum_degenerateBellPoly,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_degExp, Algebra.smul_def, one_div]
  have hq : algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.choose m : R) =
      algebraMap ℚ R (m.factorial : ℚ)⁻¹ * algebraMap ℚ R ((n - m).factorial : ℚ)⁻¹ := by
    rw [← map_mul, ← map_natCast (algebraMap ℚ R) (n.choose m), ← map_mul,
      inv_factorial_mul_inv_factorial_eq_choose hmn]
  linear_combination degenerateBellPoly lam x m * degenerateDescFactorial lam (r : R) (n - m) * hq

private lemma abs_degenerateDescFactorial_le (lam x : ℝ) (k : ℕ) :
    |degenerateDescFactorial lam x k| ≤ degenerateDescFactorial (-|lam|) |x| k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ, abs_mul]
    have hfac : 0 ≤ degenerateDescFactorial (-|lam|) |x| k := by
      rw [degenerateDescFactorial_def]
      exact Finset.prod_nonneg fun j _ ↦ by
        linarith [abs_nonneg x, mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) (abs_nonneg lam)]
    have hlin : |x - (k : ℝ) * lam| ≤ |x| - (k : ℝ) * -|lam| := by
      calc |x - (k : ℝ) * lam| ≤ |x| + |(k : ℝ) * lam| := abs_sub x ((k : ℝ) * lam)
        _ = |x| + (k : ℝ) * |lam| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        _ = |x| - (k : ℝ) * -|lam| := by ring
    exact mul_le_mul ih hlin (abs_nonneg _) hfac

private lemma abs_degenerateStirlingSecond_le_neg_abs (lam : ℝ) (n k : ℕ) :
    |degenerateStirlingSecond lam n k| ≤ degenerateStirlingSecond (-|lam|) n k := by
  rw [degenerateStirlingSecond_def, degenerateStirlingSecond_def]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ ↦ ?_)
  have hm0 : (0 : ℝ) ≤ (m.stirlingSecond k : ℝ) := Nat.cast_nonneg _
  rw [abs_mul, abs_of_nonneg hm0]; refine mul_le_mul_of_nonneg_right ?_ hm0
  rw [degenerateStirlingFirst_def, degenerateStirlingFirst_def, Nat.signedStirlingFirst_def]
  push_cast
  have hsq : (-1 : ℝ) ^ (n - m) * (-1 : ℝ) ^ (n - m) = 1 := by rw [← mul_pow]; simp
  have hneg : ((-1 : ℝ) ^ (n - m) * (n.stirlingFirst m : ℝ)) * (-|lam|) ^ (n - m) =
      (n.stirlingFirst m : ℝ) * |lam| ^ (n - m) := by
    rw [neg_pow |lam|]; linear_combination (n.stirlingFirst m : ℝ) * |lam| ^ (n - m) * hsq
  rw [hneg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_pow]

private lemma abs_degenerateBellPoly_le (lam x : ℝ) (m : ℕ) :
    |degenerateBellPoly lam x m| ≤ degenerateBellPoly (-|lam|) |x| m := by
  rw [degenerateBellPoly_def, degenerateBellPoly_def]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_right
    (abs_degenerateStirlingSecond_le_neg_abs lam m k) (pow_nonneg (abs_nonneg x) k)

/-- Convergent real exponential generating series for degenerate $r$-Bell polynomials:
$\sum_{n=0}^{\infty} \phi_{n, \lambda}^{(r)}(x) \frac{t^n}{n!} =
e_\lambda^r(t) \exp\!\bigl(x (e_\lambda(t) - 1)\bigr)$ for $|\lambda t| < 1$. -/
theorem hasSum_degRBellEval {lam : ℝ} (x : ℝ) (r : ℕ) {t : ℝ} (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degRBellEval lam x r n * (t ^ n / (n.factorial : ℝ)))
      (Real.degenerateExp lam (r : ℝ) t * Real.exp (x * (Real.degenerateExp lam 1 t - 1))) := by
  let mu : ℝ := -|lam|
  let f : ℕ → ℝ := fun m ↦ degenerateBellPoly lam x m * (t ^ m / (m.factorial : ℝ))
  let g : ℕ → ℝ := fun k ↦ degenerateDescFactorial lam (r : ℝ) k * (t ^ k / (k.factorial : ℝ))
  have hmu : |mu * abs t| < 1 := by simpa [mu, abs_mul] using ht
  have hf := Real.hasSum_degenerateBellPoly x ht
  have hg := Real.hasSum_degenerateExp (x := (r : ℝ)) ht
  have hf_norm : Summable fun m ↦ ‖f m‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (Real.hasSum_degenerateBellPoly |x| hmu).summable
    have hfac : |(m.factorial : ℝ)| = (m.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hfac]
    exact mul_le_mul_of_nonneg_right (abs_degenerateBellPoly_le lam x m)
      (div_nonneg (pow_nonneg (abs_nonneg t) m) (Nat.cast_nonneg _))
  have hg_norm : Summable fun k ↦ ‖g k‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (Real.hasSum_degenerateExp (x := (r : ℝ)) hmu).summable
    have hrabs : |(r : ℝ)| = (r : ℝ) := abs_of_nonneg (Nat.cast_nonneg r)
    have hfac : |(k.factorial : ℝ)| = (k.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hfac]
    exact mul_le_mul_of_nonneg_right
      (by simpa [hrabs] using abs_degenerateDescFactorial_le lam (r : ℝ) k)
      (div_nonneg (pow_nonneg (abs_nonneg t) k) (Nat.cast_nonneg _))
  have hprod : HasSum (fun n ↦ ∑ m ∈ Finset.range (n + 1), f m * g (n - m))
      (Real.degenerateExp lam (r : ℝ) t * Real.exp (x * (Real.degenerateExp lam 1 t - 1))) := by
    have hraw := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
    rw [hf.tsum_eq, hg.tsum_eq, mul_comm] at hraw; exact hraw
  refine hprod.congr_fun fun n ↦ ?_
  rw [degRBellEval_eq_sum_degenerateBellPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hch : (n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  have hpow : t ^ m * t ^ (n - m) = t ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
  dsimp only [f, g]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]; rw [← hch, ← hpow]; ring

/-- `tsum` form of the real exponential generating series for $|\lambda t| < 1$. -/
theorem tsum_degRBellEval {lam : ℝ} (x : ℝ) (r : ℕ) {t : ℝ} (ht : |lam * t| < 1) :
    ∑' n : ℕ, degRBellEval lam x r n * (t ^ n / (n.factorial : ℝ)) =
      Real.degenerateExp lam (r : ℝ) t * Real.exp (x * (Real.degenerateExp lam 1 t - 1)) :=
  (hasSum_degRBellEval x r ht).tsum_eq

/-- Coherent-state `HasSum` specialization at $x = \lVert z \rVert^2$ for $z \in \mathbb{C}$. -/
theorem hasSum_degRBellEval_norm_sq {lam : ℝ} (z : ℂ) (r : ℕ) {t : ℝ} (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degRBellEval lam (‖z‖ ^ 2) r n * (t ^ n / (n.factorial : ℝ)))
      (Real.degenerateExp lam (r : ℝ) t * Real.exp (‖z‖ ^ 2 * (Real.degenerateExp lam 1 t - 1))) :=
  hasSum_degRBellEval (‖z‖ ^ 2) r ht

/-- Coherent-state `tsum` specialization at $x = \lVert z \rVert^2$ for $z \in \mathbb{C}$. -/
theorem tsum_degRBellEval_norm_sq {lam : ℝ} (z : ℂ) (r : ℕ) {t : ℝ} (ht : |lam * t| < 1) :
    ∑' n : ℕ, degRBellEval lam (‖z‖ ^ 2) r n * (t ^ n / (n.factorial : ℝ)) =
      Real.degenerateExp lam (r : ℝ) t * Real.exp (‖z‖ ^ 2 * (Real.degenerateExp lam 1 t - 1)) :=
  tsum_degRBellEval (‖z‖ ^ 2) r ht

end GeneratingFunctions

/-! ### Formal differentiation and recurrence relations for degenerate r-Bell polynomials -/

section Recurrences

/-- Closed evaluation $(-\lambda)_{m, \lambda} = (-\lambda)^m m!$ over any commutative ring $A$. -/
theorem degenerateDescFactorial_neg_self {A : Type*} [CommRing A] (lam : A) (m : ℕ) :
    degenerateDescFactorial lam (-lam) m = (-lam) ^ m * (m.factorial : A) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [degenerateDescFactorial_succ, ih, pow_succ, Nat.factorial_succ]; push_cast; ring

/-- Left-peel recurrence $(x)_{n + 1, \lambda} = x (x - \lambda)_{n, \lambda}$ over $A$. -/
theorem degenerateDescFactorial_succ' {A : Type*} [CommRing A] (lam x : A) (n : ℕ) :
    degenerateDescFactorial lam x (n + 1) = x * degenerateDescFactorial lam (x - lam) n := by
  rw [degenerateDescFactorial_def, Finset.prod_range_succ', Nat.cast_zero, zero_mul, sub_zero,
    mul_comm, degenerateDescFactorial_def]
  exact congrArg (x * ·) (Finset.prod_congr rfl fun k _ ↦ by push_cast; ring)

section PowerSeriesDeriv

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private noncomputable def degRBellSeries (lam x : R) (r : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * degRBellEval lam x r n

private lemma natCast_factorial_mul_choose {n k : ℕ} (hk : k ≤ n) :
    (n.factorial : R) * algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
      algebraMap ℚ R ((n - k).factorial : ℚ)⁻¹ = (n.choose k : R) := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul, mul_assoc (n.factorial : ℚ),
    inv_factorial_mul_inv_factorial_eq_choose hk, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul, map_natCast]

private lemma natCast_factorial_mul_inv_factorial (n : ℕ) :
    (n.factorial : R) * algebraMap ℚ R (1 / (n.factorial : ℚ)) = 1 := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

/-- Formal derivative of the degenerate $r$-Bell exponential generating series:
$\frac{\mathrm{d}}{\mathrm{d}X} \sum_{n=0}^{\infty} \phi_{n, \lambda}^{(r)}(x) \frac{X^n}{n!}
= \sum_{n=0}^{\infty} \phi_{n + 1, \lambda}^{(r)}(x) \frac{X^n}{n!}$. -/
theorem derivative_degRBell_powerSeries (lam x : R) (r : ℕ) :
    d⁄dX (PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degRBellEval lam x r n) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degRBellEval lam x r (n + 1) := by
  ext n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hcast : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  have hfac : (1 / ((n + 1).factorial : ℚ)) * ((n : ℚ) + 1) = 1 / (n.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  rw [hcast, mul_assoc, mul_comm (degRBellEval lam x r (n + 1)), ← mul_assoc, ← map_mul, hfac]

/-- Formal derivative of the degenerate exponential series:
$\frac{\mathrm{d}}{\mathrm{d}X} e_\lambda^y(X) = y\, e_\lambda^{y - \lambda}(X)$ over $R$. -/
theorem derivative_degExp (lam y : R) :
    d⁄dX (PowerSeries.degExp lam y) = PowerSeries.C y * PowerSeries.degExp lam (y - lam) := by
  ext n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_degExp, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_degExp, Algebra.smul_def, Algebra.smul_def]
  have hcast : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  have hfac : (((n + 1).factorial : ℚ)⁻¹ * ((n : ℚ) + 1)) = (n.factorial : ℚ)⁻¹ := by
    rw [Nat.factorial_succ]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  rw [hcast, degenerateDescFactorial_succ', mul_assoc, mul_comm (y * _), ← mul_assoc, ← map_mul,
    hfac]; ring

private lemma derivative_degRBell_split (lam x : R) (r : ℕ) :
    d⁄dX (degRBellSeries lam x r) =
      PowerSeries.degExp lam (r : R) *
          ((PowerSeries.exp R).subst (PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)) *
            (PowerSeries.C x * PowerSeries.degExp lam (1 - lam))) +
        PowerSeries.C (r : R) * PowerSeries.degExp lam ((r : R) - lam) *
          (PowerSeries.exp R).subst (PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)) := by
  let u : R⟦X⟧ := PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)
  have hu : PowerSeries.HasSubst u :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u, PowerSeries.constantCoeff_degExp])
  have hdu : d⁄dX u = PowerSeries.C x * PowerSeries.degExp lam (1 - lam) := by
    dsimp only [u]; rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
      smul_eq_mul, map_sub, PowerSeries.derivative_one, sub_zero, derivative_degExp, map_one,
      one_mul]
  have hdE : d⁄dX ((PowerSeries.exp R).subst u) =
      (PowerSeries.exp R).subst u * (PowerSeries.C x * PowerSeries.degExp lam (1 - lam)) := by
    rw [PowerSeries.derivative_subst hu, PowerSeries.derivative_exp, hdu]
  have hG : degRBellSeries lam x r = PowerSeries.degExp lam (r : R) *
      (PowerSeries.exp R).subst u := degRBell_powerSeries_eq lam x r
  rw [hG, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdE, derivative_degExp]
  dsimp only [u]; ring

/-- First formal derivative identity for degenerate $r$-Bell generating series:
$\frac{\mathrm{d}}{\mathrm{d}X} G_{r, \lambda}(x; X) =
e_\lambda^{-\lambda}(X)\bigl(x G_{r+1, \lambda}(x; X) + r G_{r, \lambda}(x; X)\bigr)$. -/
theorem derivative_degRBell_powerSeries_eq_shift (lam x : R) (r : ℕ) :
    d⁄dX (PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degRBellEval lam x r n) =
      PowerSeries.degExp lam (-lam) *
        (PowerSeries.C x * PowerSeries.mk (fun n ↦
            algebraMap ℚ R (1 / (n.factorial : ℚ)) * degRBellEval lam x (r + 1) n) +
          PowerSeries.C (r : R) * PowerSeries.mk (fun n ↦
            algebraMap ℚ R (1 / (n.factorial : ℚ)) * degRBellEval lam x r n)) := by
  change d⁄dX (degRBellSeries lam x r) = PowerSeries.degExp lam (-lam) * (PowerSeries.C x *
    degRBellSeries lam x (r + 1) + PowerSeries.C (r : R) * degRBellSeries lam x r)
  rw [derivative_degRBell_split]; dsimp only [degRBellSeries]
  rw [degRBell_powerSeries_eq lam x (r + 1), degRBell_powerSeries_eq lam x r]
  have h1 : PowerSeries.degExp lam (1 - lam) = PowerSeries.degExp lam (-lam) *
      PowerSeries.degExp lam 1 := by rw [← PowerSeries.degExp_add, sub_eq_neg_add]
  have hr : PowerSeries.degExp lam ((r : R) - lam) = PowerSeries.degExp lam (-lam) *
      PowerSeries.degExp lam (r : R) := by rw [← PowerSeries.degExp_add, sub_eq_neg_add]
  have hr1 : PowerSeries.degExp lam ((r + 1 : ℕ) : R) = PowerSeries.degExp lam (r : R) *
      PowerSeries.degExp lam 1 := by rw [Nat.cast_add, Nat.cast_one, PowerSeries.degExp_add]
  rw [h1, hr, hr1]; ring

/-- Second formal derivative identity for degenerate $r$-Bell generating series:
$\frac{\mathrm{d}}{\mathrm{d}X} G_{r, \lambda}(x; X) =
\bigl(r e_\lambda^{-\lambda}(X) + x e_\lambda^{1 - \lambda}(X)\bigr) G_{r, \lambda}(x; X)$. -/
theorem derivative_degRBell_powerSeries_eq_degExp (lam x : R) (r : ℕ) :
    d⁄dX (PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degRBellEval lam x r n) =
      (PowerSeries.C (r : R) * PowerSeries.degExp lam (-lam) +
          PowerSeries.C x * PowerSeries.degExp lam (1 - lam)) *
        PowerSeries.mk (fun n ↦
          algebraMap ℚ R (1 / (n.factorial : ℚ)) * degRBellEval lam x r n) := by
  change d⁄dX (degRBellSeries lam x r) = (PowerSeries.C (r : R) * PowerSeries.degExp lam (-lam) +
    PowerSeries.C x * PowerSeries.degExp lam (1 - lam)) * degRBellSeries lam x r
  rw [derivative_degRBell_split]; dsimp only [degRBellSeries]; rw [degRBell_powerSeries_eq lam x r]
  have hr : PowerSeries.degExp lam ((r : R) - lam) = PowerSeries.degExp lam (-lam) *
      PowerSeries.degExp lam (r : R) := by rw [← PowerSeries.degExp_add, sub_eq_neg_add]
  rw [hr]; ring

private lemma degRBellEval_succ_eq_sum_shift_qAlg (lam x : R) (r n : ℕ) :
    degRBellEval lam x r (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (-lam) ^ (n - k) * ((n - k).factorial : R) *
          (x * degRBellEval lam x (r + 1) k + (r : R) * degRBellEval lam x r k) := by
  have hd := congrArg (PowerSeries.coeff n) (derivative_degRBell_powerSeries_eq_shift lam x r)
  rw [derivative_degRBell_powerSeries, PowerSeries.coeff_mk,
    mul_comm (PowerSeries.degExp lam (-lam)), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hd
  have hs := congrArg ((n.factorial : R) * ·) hd
  rw [← mul_assoc, natCast_factorial_mul_inv_factorial, one_mul, Finset.mul_sum] at hs
  rw [hs]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_degExp,
    Algebra.smul_def, degenerateDescFactorial_neg_self, one_div]
  linear_combination (-lam) ^ (n - k) * ((n - k).factorial : R) *
    (x * degRBellEval lam x (r + 1) k + (r : R) * degRBellEval lam x r k) *
    natCast_factorial_mul_choose (R := R) hkn

private lemma degRBellEval_succ_eq_sum_degDescFactorial_qAlg (lam x : R) (r n : ℕ) :
    degRBellEval lam x r (n + 1) = ∑ k ∈ Finset.range (n + 1), (n.choose k : R) *
      ((r : R) * degenerateDescFactorial lam (-lam) k +
        x * degenerateDescFactorial lam (1 - lam) k) * degRBellEval lam x r (n - k) := by
  have hd := congrArg (PowerSeries.coeff n) (derivative_degRBell_powerSeries_eq_degExp lam x r)
  rw [derivative_degRBell_powerSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hd
  have hs := congrArg ((n.factorial : R) * ·) hd
  rw [← mul_assoc, natCast_factorial_mul_inv_factorial, one_mul, Finset.mul_sum] at hs
  rw [hs]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_degExp, PowerSeries.coeff_mk,
    Algebra.smul_def, one_div]
  linear_combination ((r : R) * degenerateDescFactorial lam (-lam) k +
      x * degenerateDescFactorial lam (1 - lam) k) *
    degRBellEval lam x r (n - k) * natCast_factorial_mul_choose (R := R) hkn

end PowerSeriesDeriv

private lemma eval_mvPoly_eq_of_map_rat {A : Type*} [CommRing A]
    (p q : MvPolynomial (Fin 2) ℤ) (lam x : A)
    (h : MvPolynomial.map (Int.castRingHom ℚ) p = MvPolynomial.map (Int.castRingHom ℚ) q) :
    MvPolynomial.eval₂Hom (Int.castRingHom A) ![lam, x] p =
      MvPolynomial.eval₂Hom (Int.castRingHom A) ![lam, x] q :=
  congrArg (MvPolynomial.eval₂Hom (Int.castRingHom A) ![lam, x])
    (MvPolynomial.map_injective (σ := Fin 2) (Int.castRingHom ℚ) Int.cast_injective h)

/-- **First recurrence relation for degenerate $r$-Bell polynomials**: over any commutative ring
$A$, $\phi_{n + 1, \lambda}^{(r)}(x) = \sum_{k=0}^{n} \binom{n}{k} (-\lambda)^{n - k} (n - k)!
\bigl(x\, \phi_{k, \lambda}^{(r + 1)}(x) + r\, \phi_{k, \lambda}^{(r)}(x)\bigr)$. -/
theorem degRBellEval_succ_eq_sum_shift {A : Type*} [CommRing A] (lam x : A) (r n : ℕ) :
    degRBellEval lam x r (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : A) * (-lam) ^ (n - k) * ((n - k).factorial : A) *
        (x * degRBellEval lam x (r + 1) k + (r : A) * degRBellEval lam x r k) := by
  let L0 : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  have h := eval_mvPoly_eq_of_map_rat (degRBellEval L0 X1 r (n + 1))
    (∑ k ∈ Finset.range (n + 1), (n.choose k : MvPolynomial (Fin 2) ℤ) * (-L0) ^ (n - k) *
      ((n - k).factorial : MvPolynomial (Fin 2) ℤ) *
      (X1 * degRBellEval L0 X1 (r + 1) k + (r : MvPolynomial (Fin 2) ℤ) * degRBellEval L0 X1 r k))
    lam x (by simp only [L0, X1, map_degRBellEval, map_sum, map_mul, map_add, map_pow, map_neg,
      map_natCast, MvPolynomial.map_X]; exact degRBellEval_succ_eq_sum_shift_qAlg _ _ r n)
  simpa only [L0, X1, map_degRBellEval, map_sum, map_mul, map_add, map_pow, map_neg, map_natCast,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using h

/-- **Second recurrence relation for degenerate $r$-Bell polynomials**: over any commutative ring
$A$, $\phi_{n + 1, \lambda}^{(r)}(x) = \sum_{k=0}^{n} \binom{n}{k} \bigl(r (-\lambda)_{k, \lambda}
+ x (1 - \lambda)_{k, \lambda}\bigr)\, \phi_{n - k, \lambda}^{(r)}(x)$. -/
theorem degRBellEval_succ_eq_sum_degDescFactorial {A : Type*} [CommRing A]
    (lam x : A) (r n : ℕ) : degRBellEval lam x r (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : A) * ((r : A) * degenerateDescFactorial lam (-lam) k +
          x * degenerateDescFactorial lam (1 - lam) k) * degRBellEval lam x r (n - k) := by
  let L0 : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  have h := eval_mvPoly_eq_of_map_rat (degRBellEval L0 X1 r (n + 1))
    (∑ k ∈ Finset.range (n + 1), (n.choose k : MvPolynomial (Fin 2) ℤ) *
      ((r : MvPolynomial (Fin 2) ℤ) * degenerateDescFactorial L0 (-L0) k +
        X1 * degenerateDescFactorial L0 (1 - L0) k) * degRBellEval L0 X1 r (n - k))
    lam x (by
      simp only [L0, X1, map_degRBellEval, RingHom.map_degenerateDescFactorial, map_sum,
        map_mul, map_add, map_sub, map_neg, map_one, map_natCast, MvPolynomial.map_X]
      exact degRBellEval_succ_eq_sum_degDescFactorial_qAlg _ _ r n)
  simpa only [L0, X1, map_degRBellEval, RingHom.map_degenerateDescFactorial, map_sum, map_mul,
    map_add, map_sub, map_neg, map_one, map_natCast, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using h

/-- First recurrence for $\phi_{n + 1, \lambda}^{(r)}(\lVert z \rVert^2)$ in $\mathbb{R}$. -/
theorem degRBellEval_norm_sq_succ_eq_sum_shift (lam : ℝ) (z : ℂ) (r n : ℕ) :
    degRBellEval lam (‖z‖ ^ 2) r (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (-lam) ^ (n - k) * ((n - k).factorial : ℝ) *
        (‖z‖ ^ 2 * degRBellEval lam (‖z‖ ^ 2) (r + 1) k +
          (r : ℝ) * degRBellEval lam (‖z‖ ^ 2) r k) :=
  degRBellEval_succ_eq_sum_shift lam (‖z‖ ^ 2) r n

/-- Second recurrence for $\phi_{n + 1, \lambda}^{(r)}(\lVert z \rVert^2)$ in $\mathbb{R}$. -/
theorem degRBellEval_norm_sq_succ_eq_sum_degDescFactorial (lam : ℝ) (z : ℂ) (r n : ℕ) :
    degRBellEval lam (‖z‖ ^ 2) r (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * ((r : ℝ) * degenerateDescFactorial lam (-lam) k +
          ‖z‖ ^ 2 * degenerateDescFactorial lam (1 - lam) k) *
        degRBellEval lam (‖z‖ ^ 2) r (n - k) :=
  degRBellEval_succ_eq_sum_degDescFactorial lam (‖z‖ ^ 2) r n

/-- First recurrence for $\phi_{n + 1, \lambda}^{(r)}(\lVert z \rVert^2)$ in $\mathbb{C}$. -/
theorem degRBellEval_complex_norm_sq_succ_eq_sum_shift (lam z : ℂ) (r n : ℕ) :
    degRBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) r (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * (-lam) ^ (n - k) * ((n - k).factorial : ℂ) *
        (((‖z‖ ^ 2 : ℝ) : ℂ) * degRBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) (r + 1) k +
          (r : ℂ) * degRBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) r k) :=
  degRBellEval_succ_eq_sum_shift lam ((‖z‖ ^ 2 : ℝ) : ℂ) r n

/-- Second recurrence for $\phi_{n + 1, \lambda}^{(r)}(\lVert z \rVert^2)$ in $\mathbb{C}$. -/
theorem degRBellEval_complex_norm_sq_succ_eq_sum_degDescFactorial (lam z : ℂ) (r n : ℕ) :
    degRBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) r (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * ((r : ℂ) * degenerateDescFactorial lam (-lam) k +
          ((‖z‖ ^ 2 : ℝ) : ℂ) * degenerateDescFactorial lam (1 - lam) k) *
        degRBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) r (n - k) :=
  degRBellEval_succ_eq_sum_degDescFactorial lam ((‖z‖ ^ 2 : ℝ) : ℂ) r n

/-- Unit-circle identity $\phi_{n + 1, \lambda}^{(r)}(\lVert z \rVert^2) =
\phi_{n + 1, \lambda}^{(r)}$ in $\mathbb{R}$ when $\lVert z \rVert = 1$. -/
theorem degRBellEval_norm_sq_succ_eq_degRBellNumber (lam : ℝ) {z : ℂ} (hz : ‖z‖ = 1) (r n : ℕ) :
    degRBellEval lam (‖z‖ ^ 2) r (n + 1) = degRBellNumber lam r (n + 1) := by
  rw [hz, one_pow, degRBellNumber_def]

/-- Unit-circle identity $\phi_{n + 1, \lambda}^{(r)}(\lVert z \rVert^2) =
\phi_{n + 1, \lambda}^{(r)}$ in $\mathbb{C}$ when $\lVert z \rVert = 1$. -/
theorem degRBellEval_complex_norm_sq_succ_eq_degRBellNumber (lam : ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    (r n : ℕ) : degRBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) r (n + 1) = degRBellNumber lam r (n + 1) := by
  rw [hz, one_pow, Complex.ofReal_one, degRBellNumber_def]

/-- **First recurrence relation for degenerate $r$-Bell numbers**: over any commutative ring $A$,
$\phi_{n + 1, \lambda}^{(r)} = \sum_{k=0}^{n} \binom{n}{k} (-\lambda)^{n - k} (n - k)!
\bigl(\phi_{k, \lambda}^{(r + 1)} + r\, \phi_{k, \lambda}^{(r)}\bigr)$. -/
theorem degRBellNumber_succ_eq_sum_shift {A : Type*} [CommRing A] (lam : A) (r n : ℕ) :
    degRBellNumber lam r (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : A) * (-lam) ^ (n - k) * ((n - k).factorial : A) *
        (degRBellNumber lam (r + 1) k + (r : A) * degRBellNumber lam r k) := by
  simpa only [degRBellNumber_def, one_mul] using degRBellEval_succ_eq_sum_shift lam 1 r n

/-- **Second recurrence relation for degenerate $r$-Bell numbers**: over any commutative ring $A$,
$\phi_{n + 1, \lambda}^{(r)} = \sum_{k=0}^{n} \binom{n}{k} \bigl(r (-\lambda)_{k, \lambda} +
(1 - \lambda)_{k, \lambda}\bigr)\, \phi_{n - k, \lambda}^{(r)}$. -/
theorem degRBellNumber_succ_eq_sum_degDescFactorial {A : Type*} [CommRing A] (lam : A) (r n : ℕ) :
    degRBellNumber lam r (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : A) * ((r : A) * degenerateDescFactorial lam (-lam) k +
          degenerateDescFactorial lam (1 - lam) k) * degRBellNumber lam r (n - k) := by
  simpa only [degRBellNumber_def, one_mul] using
    degRBellEval_succ_eq_sum_degDescFactorial lam 1 r n

/-- Unit-circle specialization ($\lVert z \rVert = 1$) of the first recurrence relation. -/
theorem degRBellEval_norm_sq_succ_eq_sum_shift_of_norm_eq_one (lam : ℝ) {z : ℂ} (hz : ‖z‖ = 1)
    (r n : ℕ) : degRBellEval lam (‖z‖ ^ 2) r (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (-lam) ^ (n - k) * ((n - k).factorial : ℝ) *
        (degRBellNumber lam (r + 1) k + (r : ℝ) * degRBellNumber lam r k) := by
  rw [degRBellEval_norm_sq_succ_eq_degRBellNumber lam hz, degRBellNumber_succ_eq_sum_shift]

/-- Unit-circle specialization ($\lVert z \rVert = 1$) of the second recurrence relation. -/
theorem degRBellEval_norm_sq_succ_eq_sum_degDescFactorial_of_norm_eq_one (lam : ℝ) {z : ℂ}
    (hz : ‖z‖ = 1) (r n : ℕ) : degRBellEval lam (‖z‖ ^ 2) r (n + 1) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((r : ℝ) * degenerateDescFactorial lam (-lam) k
        + degenerateDescFactorial lam (1 - lam) k) * degRBellNumber lam r (n - k) := by
  rw [degRBellEval_norm_sq_succ_eq_degRBellNumber lam hz,
    degRBellNumber_succ_eq_sum_degDescFactorial]

end Recurrences

/-! ### Non-vacuity and separation witnesses -/

/-- Non-vacuity and separation witness on $\mathbb{Q}$, $\mathbb{Q}[X]$, and the rank-$1$ Weyl
algebra over $\mathbb{Q}$: verifies `degRStirlingSecond`, `degRBellEval`, `degRBellNumber`,
Weyl-pair Euler normal ordering, and strict separation between $\lambda = 2$ and $\lambda = 0$. -/
theorem exists_degRBell_witness :
    Nontrivial ℚ ∧ Nontrivial ℚ[X] ∧
      degRStirlingSecond (2 : ℚ) 2 2 1 = 3 ∧ degRStirlingSecond (0 : ℚ) 2 2 1 = 5 ∧
      degRBellEval (2 : ℚ) 3 2 2 = 18 ∧ degRBellNumber (2 : ℚ) 2 2 = 4 ∧
      degRBellPoly ℚ 2 2 2 ≠ degRBellPoly ℚ 0 2 2 ∧
      ((List.range 2).map fun k : ℕ ↦
          (WeylAlgebra.X ℚ () * WeylAlgebra.D ℚ () + (2 : WeylAlgebra ℚ Unit)) -
            algebraMap ℚ (WeylAlgebra ℚ Unit) ((k : ℚ) * 2)).prod =
        ∑ k ∈ Finset.range 3, algebraMap ℚ (WeylAlgebra ℚ Unit) (degRStirlingSecond 2 2 2 k) *
          (WeylAlgebra.X ℚ () ^ k * WeylAlgebra.D ℚ () ^ k) := by
  have hs20 : degRStirlingSecond (2 : ℚ) 2 2 0 = 0 := by
    rw [degRStirlingSecond_zero_right, degenerateDescFactorial_two]; norm_num
  have hs21 : degRStirlingSecond (2 : ℚ) 2 2 1 = 3 := by
    have hr := degRStirlingSecond_succ_succ (2 : ℚ) 2 1 0
    rw [degRStirlingSecond_zero_right, degenerateDescFactorial_one, degRStirlingSecond_self] at hr
    norm_num at hr; exact hr
  have hs01 : degRStirlingSecond (0 : ℚ) 2 2 1 = 5 := by
    have hr := degRStirlingSecond_succ_succ (0 : ℚ) 2 1 0
    rw [degRStirlingSecond_zero_right, degenerateDescFactorial_one, degRStirlingSecond_self] at hr
    exact hr.trans (by norm_num)
  have heval : degRBellEval (2 : ℚ) 3 2 2 = 18 := by
    rw [degRBellEval_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hs20, hs21, degRStirlingSecond_self]; norm_num
  have hnum : degRBellNumber (2 : ℚ) 2 2 = 4 := by
    rw [degRBellNumber_def, degRBellEval_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hs20, hs21, degRStirlingSecond_self]; norm_num
  refine ⟨inferInstance, inferInstance, hs21, hs01, heval, hnum, fun heq ↦ ?_,
    isWeylPair_euler_add_degDescFactorial_eq_sum (WeylAlgebra.isWeylPair_X_D ℚ Unit) 2 2 2⟩
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 1) heq
  rw [coeff_degRBellPoly, coeff_degRBellPoly, hs21, hs01] at hc; norm_num at hc

end Papers.arxiv_2305_04302
