module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Taekyun Kim, Dae San Kim, and Hye Kyung Kim, "Multi-Stirling
numbers of the second kind", arXiv:2303.00275 (2023-03-01),
https://arxiv.org/abs/2303.00275. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2303_00275/README.md. -/

public import Papers.arxiv_2303_00275.Defs

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Fubini Polynomials of Order $r$

This module formalizes the foundational recalls (`\eqref{eq01}`–`\eqref{eq03}`) and the Fubini
polynomials $F_n^{(r)}(x) \in \mathbb{Q}[X]$ of order $r \in \mathbb{N}$
(`\eqref{eq15}`–`\eqref{eq17}` of `arXiv:2303.00275`) strictly inside
`namespace Papers.arxiv_2303_00275`, proved under standard Lean axioms.

## Main declarations

- **Section 1 recalls (`\eqref{eq01}`–`\eqref{eq03}`)**:
  `descPochhammer_zero_eq`, `descPochhammer_succ_eq`,
  `X_pow_eq_sum_stirlingSecond_descPochhammer`,
  `stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow`.
- **Order-$r$ Fubini polynomials (`\eqref{eq17}`)**:
  `fubiniOrder_def`, `fubiniOrder_eq_sum`, `coeff_fubiniOrder`, `aeval_fubiniOrder`,
  `eval_fubiniOrder`, `fubiniOrder_zero_right`, `fubiniOrder_zero_left`,
  `fubiniOrder_one_left`, `eval_fubiniOrder_one_one`.
- **Generating series of order-$r$ Fubini polynomials (`\eqref{eq15}`–`\eqref{eq16}`)**:
  `fubiniOrderSeries_def`, `coeff_fubiniOrderSeries`, `fubiniOrderSeries_eq_mk`,
  `constantCoeff_fubiniOrderSeries`, `fubiniOrderSeries_zero`, `map_fubiniOrderSeries`,
  `fubiniOrderSeries_add`, `fubiniOrderSeries_mul_one_sub_pow`,
  `two_sub_exp_pow_mul_fubiniOrderSeries_one`, and `exists_fubiniOrder_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2303_00275

open Finset

/-! ### Recalls of `\eqref{eq01}`–`\eqref{eq03}` -/

/-- Falling factorial base case $(X)_0 = 1$ in $R[X]$ (`\eqref{eq01}`). -/
theorem descPochhammer_zero_eq (R : Type*) [Ring R] :
    descPochhammer R 0 = 1 :=
  descPochhammer_zero R

/-- Falling factorial step $(X)_{n+1} = (X)_n (X - n)$ in $R[X]$ (`\eqref{eq01}`). -/
theorem descPochhammer_succ_eq (R : Type*) [Ring R] (n : ℕ) :
    descPochhammer R (n + 1) = descPochhammer R n * (Polynomial.X - (n : Polynomial R)) :=
  descPochhammer_succ_right R n

/-- Falling Pochhammer expansion $X^n = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} (X)_k$
(`\eqref{eq02}`). -/
theorem X_pow_eq_sum_stirlingSecond_descPochhammer (R : Type*) [Ring R] (n : ℕ) :
    (Polynomial.X : Polynomial R) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : R) • descPochhammer R k :=
  _root_.X_pow_eq_sum_stirlingSecond_descPochhammer R n

/-- Exponential generating series $\frac{1}{k!} (e^X - 1)^k$ of Stirling numbers of the second
kind (`\eqref{eq03}`). -/
theorem stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow
    {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    PowerSeries.stirlingSecondPow R k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) • (PowerSeries.exp R - 1) ^ k :=
  PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow k

/-! ### Order-$r$ Fubini polynomials and generating series (`\eqref{eq15}`–`\eqref{eq17}`) -/

/-- Definitional unfolding of `fubiniOrder` as `Polynomial.degenerateFubiniOrder ℚ r 0 n`. -/
theorem fubiniOrder_def (r n : ℕ) :
    fubiniOrder r n = Polynomial.degenerateFubiniOrder ℚ r 0 n :=
  rfl

/-- Explicit polynomial expansion $F_n^{(r)}(X) =
\sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} k! \binom{r + k - 1}{k} X^k$ (`\eqref{eq17}`). -/
theorem fubiniOrder_eq_sum (r n : ℕ) :
    fubiniOrder r n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C
            ((Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) * ((r + k - 1).choose k : ℚ)) *
          Polynomial.X ^ k := by
  rw [fubiniOrder_def, Polynomial.degenerateFubiniOrder_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [degenerateStirlingSecond_zero_left, add_comm k r]
  ring

/-- Coefficient of $X^k$ in `fubiniOrder r n`. -/
theorem coeff_fubiniOrder (r n k : ℕ) :
    (fubiniOrder r n).coeff k =
      (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) * ((r + k - 1).choose k : ℚ) := by
  rw [fubiniOrder_def, Polynomial.coeff_degenerateFubiniOrder,
    degenerateStirlingSecond_zero_left, add_comm k r]
  ring

/-- Evaluation of `fubiniOrder r n` at $x \in R$ in any commutative $\mathbb{Q}$-algebra $R$. -/
theorem aeval_fubiniOrder {R : Type*} [CommRing R] [Algebra ℚ R] (r n : ℕ) (x : R) :
    Polynomial.aeval x (fubiniOrder r n) =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R
            ((Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) * ((r + k - 1).choose k : ℚ)) *
          x ^ k := by
  rw [fubiniOrder_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Rational evaluation of `fubiniOrder r n` at $x \in \mathbb{Q}$. -/
theorem eval_fubiniOrder (r n : ℕ) (x : ℚ) :
    (fubiniOrder r n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) * ((r + k - 1).choose k : ℚ) *
          x ^ k := by
  simpa using aeval_fubiniOrder (R := ℚ) r n x

/-- Zeroth Fubini polynomial of order $r$: $F_0^{(r)}(X) = 1$. -/
@[simp, grind =]
theorem fubiniOrder_zero_right (r : ℕ) : fubiniOrder r 0 = 1 := by
  simp [fubiniOrder_eq_sum]

/-- Order-zero Fubini polynomials: $F_n^{(0)}(X) = \delta_{n, 0}$. -/
@[simp, grind =]
theorem fubiniOrder_zero_left (n : ℕ) : fubiniOrder 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), fubiniOrder_eq_sum,
      Finset.sum_range_succ']
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, map_zero, pow_zero, add_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [zero_add, Nat.add_sub_cancel, Nat.choose_eq_zero_of_lt k.lt_succ_self, Nat.cast_zero,
      mul_zero, map_zero, zero_mul]

/-- Order-one Fubini polynomial coincides with `Polynomial.fubini ℚ n`. -/
theorem fubiniOrder_one_left (n : ℕ) : fubiniOrder 1 n = Polynomial.fubini ℚ n := by
  rw [fubiniOrder_eq_sum, Polynomial.fubini_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_comm 1 k, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, mul_one]
  ring

/-- At order $r = 1$ and $x = 1$, `fubiniOrder 1 n` evaluates to `Nat.orderedBell n`. -/
theorem eval_fubiniOrder_one_one (n : ℕ) : (fubiniOrder 1 n).eval 1 = (Nat.orderedBell n : ℚ) := by
  rw [fubiniOrder_one_left, Polynomial.eval_fubini, fubiniPoly_one_right]

/-- Definitional unfolding of `fubiniOrderSeries`. -/
theorem fubiniOrderSeries_def {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (x : R) :
    fubiniOrderSeries R r x =
      (PowerSeries.invOneSubPow R r).val.subst (PowerSeries.C x * (PowerSeries.exp R - 1)) :=
  rfl

private lemma aeval_fubiniOrder_eq_degenerateFubiniPolyOrder
    {R : Type*} [CommRing R] [Algebra ℚ R] (r n : ℕ) (x : R) :
    Polynomial.aeval x (fubiniOrder r n) = degenerateFubiniPolyOrder r 0 x n := by
  rw [aeval_fubiniOrder, degenerateFubiniPolyOrder_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [degenerateStirlingSecond_zero_left, add_comm k r]
  simp only [map_mul, map_natCast]
  ring

private lemma fubiniOrderSeries_eq_invOneSubPow_subst_degExp
    {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (x : R) :
    fubiniOrderSeries R r x =
      (PowerSeries.invOneSubPow R r).val.subst
        (PowerSeries.C x * (PowerSeries.degExp (0 : R) 1 - 1)) := by
  rw [fubiniOrderSeries_def, PowerSeries.degExp_zero_left, PowerSeries.rescale_one,
    RingHom.id_apply]

/-- Coefficient formula for the order-$r$ Fubini generating series (`\eqref{eq16}`):
$[X^n]\bigl(1 - x (e^X - 1)\bigr)^{-r} = \frac{1}{n!} F_n^{(r)}(x)$. -/
@[simp, grind =]
theorem coeff_fubiniOrderSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : ℕ) (x : R) (n : ℕ) :
    PowerSeries.coeff n (fubiniOrderSeries R r x) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Polynomial.aeval x (fubiniOrder r n) := by
  rw [fubiniOrderSeries_eq_invOneSubPow_subst_degExp, PowerSeries.invOneSubPow_subst_degExp,
    PowerSeries.coeff_mk, aeval_fubiniOrder_eq_degenerateFubiniPolyOrder, one_div]

/-- Series expansion of `fubiniOrderSeries` in terms of `fubiniOrder` (`\eqref{eq15}`). -/
theorem fubiniOrderSeries_eq_mk {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (x : R) :
    fubiniOrderSeries R r x =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Polynomial.aeval x (fubiniOrder r n) := by
  ext n
  simp

/-- Constant coefficient of `fubiniOrderSeries R r x` is $1$. -/
@[simp, grind =]
theorem constantCoeff_fubiniOrderSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : ℕ) (x : R) :
    PowerSeries.constantCoeff (fubiniOrderSeries R r x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_fubiniOrderSeries]
  simp

/-- Order-zero Fubini generating series: $\mathcal{F}^{(0)}(x; X) = 1$. -/
@[simp, grind =]
theorem fubiniOrderSeries_zero {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    fubiniOrderSeries R 0 x = 1 := by
  rw [fubiniOrderSeries_def, PowerSeries.invOneSubPow_zero, Units.val_one, PowerSeries.subst_one]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras intertwine `fubiniOrderSeries`. -/
@[simp, grind =]
theorem map_fubiniOrderSeries {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (r : ℕ) (x : R) :
    PowerSeries.map f (fubiniOrderSeries R r x) = fubiniOrderSeries S r (f x) := by
  ext n
  have hcomp : f.comp (algebraMap ℚ R) = algebraMap ℚ S :=
    RingHom.ext (RingHom.map_rat_algebraMap f)
  rw [PowerSeries.coeff_map, coeff_fubiniOrderSeries, coeff_fubiniOrderSeries, map_mul,
    RingHom.map_rat_algebraMap, Polynomial.aeval_def, Polynomial.aeval_def,
    Polynomial.hom_eval₂, hcomp]

private lemma hasSubst_C_mul_exp_sub_one {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries.HasSubst (PowerSeries.C x * (PowerSeries.exp R - 1)) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [PowerSeries.constantCoeff_exp])

/-- Order-addition multiplicativity:
$\mathcal{F}^{(r_1 + r_2)}(x; X) = \mathcal{F}^{(r_1)}(x; X) \cdot \mathcal{F}^{(r_2)}(x; X)$. -/
theorem fubiniOrderSeries_add {R : Type*} [CommRing R] [Algebra ℚ R]
    (r₁ r₂ : ℕ) (x : R) :
    fubiniOrderSeries R (r₁ + r₂) x =
      fubiniOrderSeries R r₁ x * fubiniOrderSeries R r₂ x := by
  have hsub := hasSubst_C_mul_exp_sub_one x
  rw [fubiniOrderSeries_def, fubiniOrderSeries_def, fubiniOrderSeries_def,
    PowerSeries.invOneSubPow_add, Units.val_mul, PowerSeries.subst_mul hsub]

/-- Reciprocal identity for Fubini generating series:
$\mathcal{F}^{(r)}(x; X) \cdot \bigl(1 - x (e^X - 1)\bigr)^r = 1$ in $R\llbracket X \rrbracket$. -/
theorem fubiniOrderSeries_mul_one_sub_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : ℕ) (x : R) :
    fubiniOrderSeries R r x * (1 - PowerSeries.C x * (PowerSeries.exp R - 1)) ^ r = 1 := by
  have hsub := hasSubst_C_mul_exp_sub_one x
  have hinv : (PowerSeries.invOneSubPow R r).val * (1 - PowerSeries.X : PowerSeries R) ^ r = 1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    exact (PowerSeries.invOneSubPow R r).val_inv
  have h := congrArg (PowerSeries.subst (PowerSeries.C x * (PowerSeries.exp R - 1))) hinv
  rw [PowerSeries.subst_mul hsub, PowerSeries.subst_pow hsub, PowerSeries.subst_sub hsub,
    PowerSeries.subst_one, PowerSeries.subst_X hsub] at h
  exact h

/-- Specialization at $x = 1$ over $\mathbb{Q}$ (used in Theorem 5 of the paper):
$(2 - e^X)^r \cdot \mathcal{F}^{(r)}(1; X) = 1$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem two_sub_exp_pow_mul_fubiniOrderSeries_one (r : ℕ) :
    (2 - PowerSeries.exp ℚ) ^ r * fubiniOrderSeries ℚ r 1 = 1 := by
  have h := fubiniOrderSeries_mul_one_sub_pow r (1 : ℚ)
  have h1 : (1 - PowerSeries.C (1 : ℚ) * (PowerSeries.exp ℚ - 1) : PowerSeries ℚ) =
      2 - PowerSeries.exp ℚ := by
    rw [map_one, one_mul]
    ring
  rwa [h1, mul_comm] at h

/-- Non-vacuity and concrete value witness for `fubiniOrder`. -/
theorem exists_fubiniOrder_witness :
    (fubiniOrder 2 2).eval 1 = 8 ∧ (fubiniOrder 1 3).eval 1 = 13 ∧
      fubiniOrder 0 2 = 0 ∧ fubiniOrder 2 0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial]
    norm_num
  · rw [eval_fubiniOrder_one_one, Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond]
    simp [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial]
  · simp
  · simp

end Papers.arxiv_2303_00275
