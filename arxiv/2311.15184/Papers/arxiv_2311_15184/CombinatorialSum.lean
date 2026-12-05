module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. R. Mane, "Factorial moments of the Poisson distribution of order k", arXiv:2311.15184 (v1),
https://arxiv.org/abs/2311.15184. Original paper copyright (c) 2023 S. R. Mane, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Probability.Distributions.PoissonOrder.WeightedSum

import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Combinatorial Sum and Charalambides Equivalence for Factorial Moments of Order k

This module formalizes the explicit combinatorial sum for the falling-factorial moments of the
Poisson distribution of order `k`, its canonical polynomial representation in the rate parameter,
its equivalence with the generating-function coefficients of Charalambides (1986), and the
standard Poisson reduction at `k = 1`, following S. R. Mane (`arXiv:2311.15184v1`):

1. **Binomial weights (`Papers.arxiv_2311_15184.poissonOrderKappa`)**:
   the binomial weights `κ_j = (k + 1).choose (j + 1)`, their vanishing above `k` and positivity
   on `0 ≤ j ≤ k`, and explicit real polynomial closed forms for `j = 1, 2, 3, 4`.
2. **Explicit combinatorial sum
   (`Papers.arxiv_2311_15184.factorialMoment_poissonOrderMeasure_eq_sum`)**:
   the hockey-stick Taylor expansion of `∑_{j=1}^k ((1 + u)^j - 1)` around `u = 0` and Mane's
   weighted-partition formula expressing `factorialMoment (fun m : ℕ ↦ (m : ℝ)) n` of
   `poissonOrderMeasure k r` over `poissonOrderPartitionFinset k n`.
3. **Canonical factorial moment polynomial
   (`Papers.arxiv_2311_15184.poissonOrderFactorialPoly`)**:
   the degree-`n` real polynomial whose evaluation at `(r : ℝ)` recovers the `n`-th factorial
   moment of `poissonOrderMeasure k r`, its filtered weighted-partition coefficient formula, and
   uniqueness from evaluations on `ℝ≥0`.
4. **Charalambides's formula and equivalence
   (`Papers.arxiv_2311_15184.charalambidesG`, `Papers.arxiv_2311_15184.charalambidesQ`,
   `Papers.arxiv_2311_15184.charalambidesT`,
   `Papers.arxiv_2311_15184.factorialMoment_poissonOrderMeasure_eq_charalambides_sum`)**:
   the scaled binomial sequence `g_j`, the polynomial-power coefficients `Q(m, r, s)`, the Bell-type
   truncated partition sums `T_{n,r;k}`, their exponential generating function, and their exact
   agreement with `poissonOrderFactorialPoly` and `poissonOrderMeasure`.
5. **Standard Poisson reduction (`k = 1`)**:
   collapse of both the factorial moment and `poissonOrderFactorialPoly 1 n` to `r ^ n` and `X ^ n`.

## Main declarations

- `Papers.arxiv_2311_15184.poissonOrderKappa`, `Papers.arxiv_2311_15184.poissonOrderKappa_def`,
  `Papers.arxiv_2311_15184.poissonOrderKappa_zero_right`,
  `Papers.arxiv_2311_15184.poissonOrderKappa_eq_zero_of_lt`,
  `Papers.arxiv_2311_15184.poissonOrderKappa_pos_of_le`,
  `Papers.arxiv_2311_15184.poissonOrderKappa_one_cast`,
  `Papers.arxiv_2311_15184.poissonOrderKappa_two_cast`,
  `Papers.arxiv_2311_15184.poissonOrderKappa_three_cast`,
  `Papers.arxiv_2311_15184.poissonOrderKappa_four_cast`.
- `Papers.arxiv_2311_15184.sum_Icc_one_add_pow_sub_one`,
  `Papers.arxiv_2311_15184.factorialMoment_poissonOrderMeasure_eq_sum`,
  `Papers.arxiv_2311_15184.factorialMoment_poissonOrderMeasure_eq_sum_kappa`.
- `Papers.arxiv_2311_15184.poissonOrderFactorialPoly`,
  `Papers.arxiv_2311_15184.poissonOrderFactorialPoly_def`,
  `Papers.arxiv_2311_15184.eval_poissonOrderFactorialPoly_real`,
  `Papers.arxiv_2311_15184.eval_poissonOrderFactorialPoly`,
  `Papers.arxiv_2311_15184.coeff_poissonOrderFactorialPoly`,
  `Papers.arxiv_2311_15184.eq_poissonOrderFactorialPoly_of_forall_eval`.
- `Papers.arxiv_2311_15184.charalambidesG`, `Papers.arxiv_2311_15184.charalambidesG_def`,
  `Papers.arxiv_2311_15184.charalambidesG_eq_mul_poissonOrderKappa`,
  `Papers.arxiv_2311_15184.charalambidesQ`, `Papers.arxiv_2311_15184.charalambidesQ_def`,
  `Papers.arxiv_2311_15184.charalambidesQ_add_eq_sum`,
  `Papers.arxiv_2311_15184.charalambidesT`, `Papers.arxiv_2311_15184.charalambidesT_def`,
  `Papers.arxiv_2311_15184.charalambidesT_congr_min`,
  `Papers.arxiv_2311_15184.charalambidesT_eq_mul_charalambidesQ`,
  `Papers.arxiv_2311_15184.hasSum_charalambidesT_egf`,
  `Papers.arxiv_2311_15184.coeff_poissonOrderFactorialPoly_eq_charalambidesQ`,
  `Papers.arxiv_2311_15184.factorialMoment_poissonOrderMeasure_eq_charalambides_sum`.
- `Papers.arxiv_2311_15184.factorialMoment_poissonOrderMeasure_one_left`,
  `Papers.arxiv_2311_15184.poissonOrderFactorialPoly_one_left`.

## Source correspondence

Source file: `main.tex` (`arXiv:2311.15184v1`, lines 154–218,
233–238, 299–300)

- Unnumbered definition of `κ_j` (lines 233–238): `Papers.arxiv_2311_15184.poissonOrderKappa`,
  `Papers.arxiv_2311_15184.poissonOrderKappa_def`,
  `Papers.arxiv_2311_15184.poissonOrderKappa_zero_right`,
  `Papers.arxiv_2311_15184.poissonOrderKappa_eq_zero_of_lt`,
  `Papers.arxiv_2311_15184.poissonOrderKappa_pos_of_le`,
  `Papers.arxiv_2311_15184.poissonOrderKappa_one_cast`,
  `Papers.arxiv_2311_15184.poissonOrderKappa_two_cast`,
  `Papers.arxiv_2311_15184.poissonOrderKappa_three_cast`,
  `Papers.arxiv_2311_15184.poissonOrderKappa_four_cast`.
- `\label{eq:facmom_orderk}`: `Papers.arxiv_2311_15184.sum_Icc_one_add_pow_sub_one`,
  `Papers.arxiv_2311_15184.factorialMoment_poissonOrderMeasure_eq_sum`,
  `Papers.arxiv_2311_15184.factorialMoment_poissonOrderMeasure_eq_sum_kappa`.
- Polynomial structure and coefficient notation `[\lambda^j] M_{(n)}` (lines 216, 299–300):
  `Papers.arxiv_2311_15184.poissonOrderFactorialPoly`,
  `Papers.arxiv_2311_15184.poissonOrderFactorialPoly_def`,
  `Papers.arxiv_2311_15184.eval_poissonOrderFactorialPoly_real`,
  `Papers.arxiv_2311_15184.eval_poissonOrderFactorialPoly`,
  `Papers.arxiv_2311_15184.coeff_poissonOrderFactorialPoly`,
  `Papers.arxiv_2311_15184.eq_poissonOrderFactorialPoly_of_forall_eval`.
- `\label{eq:Charalambides_eq4_9}`, `\label{eq:gj}`, `\label{eq:Tnrk}` (lines 180–206, 238):
  `Papers.arxiv_2311_15184.charalambidesG`, `Papers.arxiv_2311_15184.charalambidesG_def`,
  `Papers.arxiv_2311_15184.charalambidesG_eq_mul_poissonOrderKappa`,
  `Papers.arxiv_2311_15184.charalambidesQ`, `Papers.arxiv_2311_15184.charalambidesQ_def`,
  `Papers.arxiv_2311_15184.charalambidesQ_add_eq_sum`,
  `Papers.arxiv_2311_15184.charalambidesT`, `Papers.arxiv_2311_15184.charalambidesT_def`,
  `Papers.arxiv_2311_15184.charalambidesT_congr_min`,
  `Papers.arxiv_2311_15184.charalambidesT_eq_mul_charalambidesQ`,
  `Papers.arxiv_2311_15184.hasSum_charalambidesT_egf`,
  `Papers.arxiv_2311_15184.coeff_poissonOrderFactorialPoly_eq_charalambidesQ`,
  `Papers.arxiv_2311_15184.factorialMoment_poissonOrderMeasure_eq_charalambides_sum`.
- `\label{eq:facmom_orderk_k1}`:
  `Papers.arxiv_2311_15184.factorialMoment_poissonOrderMeasure_one_left`,
  `Papers.arxiv_2311_15184.poissonOrderFactorialPoly_one_left`.
-/

@[expose] public section

namespace Papers.arxiv_2311_15184

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Nat

/-! ### Binomial weights `κ_j` -/

section Kappa

/-- Binomial weight `κ_j = (k + 1).choose (j + 1)` appearing in the factorial moments of the
Poisson distribution of order `k`. -/
def poissonOrderKappa (k j : ℕ) : ℕ :=
  Nat.choose (k + 1) (j + 1)

/-- Unfolding definition of `Papers.arxiv_2311_15184.poissonOrderKappa`. -/
theorem poissonOrderKappa_def (k j : ℕ) :
    poissonOrderKappa k j = Nat.choose (k + 1) (j + 1) :=
  rfl

/-- At index `j = 0`, `poissonOrderKappa k 0 = k + 1`. -/
@[simp, grind =]
theorem poissonOrderKappa_zero_right (k : ℕ) :
    poissonOrderKappa k 0 = k + 1 := by
  simp [poissonOrderKappa_def]

/-- When `k < j`, the binomial weight `poissonOrderKappa k j` vanishes. -/
theorem poissonOrderKappa_eq_zero_of_lt {k j : ℕ} (hkj : k < j) :
    poissonOrderKappa k j = 0 :=
  Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hkj)

/-- When `j ≤ k`, the binomial weight `poissonOrderKappa k j` is strictly positive. -/
theorem poissonOrderKappa_pos_of_le {k j : ℕ} (hjk : j ≤ k) :
    0 < poissonOrderKappa k j :=
  Nat.choose_pos (Nat.succ_le_succ hjk)

private lemma poissonOrderKappa_cast_eq_descPochhammer (k j : ℕ) :
    (poissonOrderKappa k j : ℝ) =
      (descPochhammer ℝ (j + 1)).eval ((k + 1 : ℕ) : ℝ) / ((j + 1)! : ℝ) := by
  have hfac : (((j + 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 1))
  rw [poissonOrderKappa_def, eq_div_iff hfac, mul_comm, ← Nat.cast_mul,
    ← Nat.descFactorial_eq_factorial_mul_choose, ← descPochhammer_eval_eq_descFactorial]

/-- Real polynomial closed form for `κ_1`: `(k + 1).choose 2 = k * (k + 1) / 2`. -/
theorem poissonOrderKappa_one_cast (k : ℕ) :
    (poissonOrderKappa k 1 : ℝ) = (k * (k + 1) : ℝ) / 2 := by
  rw [poissonOrderKappa_cast_eq_descPochhammer]
  simp only [Polynomial.descPochhammer_succ_eval_eq_sub_mul, descPochhammer_zero,
    Polynomial.eval_one, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.factorial]
  ring

/-- Real polynomial closed form for `κ_2`: `(k + 1).choose 3 = (k - 1) * k * (k + 1) / 6`. -/
theorem poissonOrderKappa_two_cast (k : ℕ) :
    (poissonOrderKappa k 2 : ℝ) = ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) / 6 := by
  rw [poissonOrderKappa_cast_eq_descPochhammer]
  simp only [Polynomial.descPochhammer_succ_eval_eq_sub_mul, descPochhammer_zero,
    Polynomial.eval_one, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, Nat.factorial]
  ring

/-- Real polynomial closed form for `κ_3`:
`(k + 1).choose 4 = (k - 2) * (k - 1) * k * (k + 1) / 24`. -/
theorem poissonOrderKappa_three_cast (k : ℕ) :
    (poissonOrderKappa k 3 : ℝ) =
      ((k : ℝ) - 2) * ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) / 24 := by
  rw [poissonOrderKappa_cast_eq_descPochhammer]
  simp only [Polynomial.descPochhammer_succ_eval_eq_sub_mul, descPochhammer_zero,
    Polynomial.eval_one, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, Nat.factorial]
  ring

/-- Real polynomial closed form for `κ_4`:
`(k + 1).choose 5 = (k - 3) * (k - 2) * (k - 1) * k * (k + 1) / 120`. -/
theorem poissonOrderKappa_four_cast (k : ℕ) :
    (poissonOrderKappa k 4 : ℝ) =
      ((k : ℝ) - 3) * ((k : ℝ) - 2) * ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) / 120 := by
  rw [poissonOrderKappa_cast_eq_descPochhammer]
  simp only [Polynomial.descPochhammer_succ_eval_eq_sub_mul, descPochhammer_zero,
    Polynomial.eval_one, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, Nat.factorial]
  ring

end Kappa

/-! ### Explicit combinatorial sum for the factorial moments -/

section CombinatorialSum

private lemma sum_fin_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (k : ℕ) (g : ℕ → M) :
    ∑ i : Fin k, g (i.1 + 1) = ∑ j ∈ Finset.Icc 1 k, g j := by
  refine Finset.sum_bij (fun (i : Fin k) _ ↦ i.1 + 1) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro i _
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos i.1, Nat.succ_le_of_lt i.2⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (Nat.succ.inj h)
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
    exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

/-- Hockey-stick binomial expansion of `∑ j ∈ Finset.Icc 1 k, ((1 + u) ^ j - 1)` in powers of `u`:
`∑_{j=1}^k ((1 + u)^j - 1) = ∑_{j=1}^k ((k + 1).choose (j + 1)) u^j`. -/
theorem sum_Icc_one_add_pow_sub_one (k : ℕ) (u : ℝ) :
    ∑ j ∈ Finset.Icc 1 k, ((1 + u) ^ j - 1) =
      ∑ j ∈ Finset.Icc 1 k, (Nat.choose (k + 1) (j + 1) : ℝ) * u ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : (1 + u) ^ (k + 1) - 1 =
        (∑ j ∈ Finset.Icc 1 k, (Nat.choose (k + 1) j : ℝ) * u ^ j) + u ^ (k + 1) := by
      have hbin := add_pow u 1 (k + 1)
      rw [add_comm 1 u, hbin, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, pow_zero, Nat.choose_zero_right]
      have hIoc : ∑ x ∈ Finset.range k, u ^ (x + 1) * (Nat.choose (k + 1) (x + 1) : ℝ) =
          ∑ j ∈ Finset.Icc 1 k, (Nat.choose (k + 1) j : ℝ) * u ^ j := by
        rw [← sum_fin_succ_eq_sum_Icc, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hIoc]
      ring
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, hpow, ← add_assoc, ← Finset.sum_add_distrib,
      Finset.sum_Icc_succ_top (Nat.succ_pos k)]
    simp only [Nat.choose_self, Nat.cast_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_mul, ← Nat.cast_add, add_comm (Nat.choose (k + 1) (j + 1)),
      ← Nat.choose_succ_succ (k + 1) j]

/-- Explicit combinatorial sum for the `n`-th falling-factorial moment of the Poisson distribution
of order `k` (`poissonOrderMeasure k r`) over `poissonOrderPartitionFinset k n`. -/
theorem factorialMoment_poissonOrderMeasure_eq_sum (k n : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure k r) =
      (n ! : ℝ) *
        ∑ v ∈ poissonOrderPartitionFinset k n,
          ∏ i : Fin k, (r : ℝ) ^ v i / ((v i)! : ℝ) * (Nat.choose (k + 1) (i.1 + 2) : ℝ) ^ v i := by
  let rAux : Fin k → ℝ≥0 := fun i ↦ r * (Nat.choose (k + 1) (i.1 + 2) : ℝ≥0)
  let c : ℝ := Real.exp (∑ i : Fin k, (rAux i : ℝ))
  have hpgf : (fun u : ℝ ↦ TauCeti.Probability.pgf id (poissonOrderMeasure k r) (1 + u)) =
      fun u : ℝ ↦ c * TauCeti.Probability.pgf id (weightedPoissonMeasure rAux) u := by
    ext u
    rw [pgf_poissonOrderMeasure, pgf_weightedPoissonMeasure, ← Real.exp_add]
    congr 1
    rw [sum_Icc_one_add_pow_sub_one, ← sum_fin_succ_eq_sum_Icc, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [rAux, NNReal.coe_mul, NNReal.coe_natCast]
    ring
  have hderiv := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv n f 0) hpgf
  rw [iteratedDeriv_comp_const_add n _ 1] at hderiv
  dsimp only at hderiv
  rw [add_zero, ← factorialMoment_poissonOrderMeasure_eq_iteratedDeriv_pgf_one,
    iteratedDeriv_const_mul_field, TauCeti.Probability.iteratedDeriv_pgf_zero,
    weightedPoissonMeasure_real_singleton] at hderiv
  have hc_cancel : c * Real.exp (-∑ i : Fin k, (rAux i : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure k r)
      = (n ! : ℝ) * ((c * Real.exp (-∑ i : Fin k, (rAux i : ℝ))) *
          ∑ v ∈ poissonOrderPartitionFinset k n,
            ∏ i : Fin k, (rAux i : ℝ) ^ v i / ((v i)! : ℝ)) := by
        rw [hderiv]
        ring
    _ = (n ! : ℝ) *
          ∑ v ∈ poissonOrderPartitionFinset k n,
            ∏ i : Fin k,
              (r : ℝ) ^ v i / ((v i)! : ℝ) * (Nat.choose (k + 1) (i.1 + 2) : ℝ) ^ v i := by
        rw [hc_cancel, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun v _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [rAux, NNReal.coe_mul, NNReal.coe_natCast, mul_pow]
        ring

/-- Combinatorial sum for the `n`-th falling-factorial moment of `poissonOrderMeasure k r` written
in terms of the binomial weights `poissonOrderKappa`. -/
theorem factorialMoment_poissonOrderMeasure_eq_sum_kappa (k n : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure k r) =
      (n ! : ℝ) *
        ∑ v ∈ poissonOrderPartitionFinset k n,
          ∏ i : Fin k,
            (r : ℝ) ^ v i / ((v i)! : ℝ) * (poissonOrderKappa k (i.1 + 1) : ℝ) ^ v i := by
  simp_rw [poissonOrderKappa_def, factorialMoment_poissonOrderMeasure_eq_sum]

end CombinatorialSum

/-! ### Canonical factorial moment polynomial -/

section FactorialPoly

/-- Canonical polynomial in `ℝ[X]` whose evaluation at `(r : ℝ)` gives the `n`-th falling-factorial
moment of the Poisson distribution of order `k` with rate `r`. -/
noncomputable def poissonOrderFactorialPoly (k n : ℕ) : Polynomial ℝ :=
  Polynomial.C (n ! : ℝ) *
    ∑ v ∈ poissonOrderPartitionFinset k n,
      Polynomial.monomial (∑ i : Fin k, v i)
        (∏ i : Fin k, (Nat.choose (k + 1) (i.1 + 2) : ℝ) ^ v i / ((v i)! : ℝ))

/-- Unfolding definition of `Papers.arxiv_2311_15184.poissonOrderFactorialPoly`. -/
theorem poissonOrderFactorialPoly_def (k n : ℕ) :
    poissonOrderFactorialPoly k n =
      Polynomial.C (n ! : ℝ) *
        ∑ v ∈ poissonOrderPartitionFinset k n,
          Polynomial.monomial (∑ i : Fin k, v i)
            (∏ i : Fin k, (Nat.choose (k + 1) (i.1 + 2) : ℝ) ^ v i / ((v i)! : ℝ)) :=
  rfl

/-- Evaluation of `poissonOrderFactorialPoly k n` at an arbitrary real scalar `lam : ℝ`. -/
theorem eval_poissonOrderFactorialPoly_real (k n : ℕ) (lam : ℝ) :
    (poissonOrderFactorialPoly k n).eval lam =
      (n ! : ℝ) *
        ∑ v ∈ poissonOrderPartitionFinset k n,
          ∏ i : Fin k, lam ^ v i / ((v i)! : ℝ) * (Nat.choose (k + 1) (i.1 + 2) : ℝ) ^ v i := by
  rw [poissonOrderFactorialPoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Polynomial.eval_monomial, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring

/-- Evaluating `poissonOrderFactorialPoly k n` at `(r : ℝ)` (`r : ℝ≥0`) recovers the `n`-th
falling-factorial moment of `poissonOrderMeasure k r`. -/
@[simp]
theorem eval_poissonOrderFactorialPoly (k n : ℕ) (r : ℝ≥0) :
    (poissonOrderFactorialPoly k n).eval (r : ℝ) =
      factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure k r) := by
  rw [eval_poissonOrderFactorialPoly_real, factorialMoment_poissonOrderMeasure_eq_sum]

/-- Coefficient of `X ^ j` in `poissonOrderFactorialPoly k n` as a sum over weighted partitions of
`n` into exactly `j` parts of sizes in `{1, ..., k}`. -/
theorem coeff_poissonOrderFactorialPoly (k n j : ℕ) :
    (poissonOrderFactorialPoly k n).coeff j =
      (n ! : ℝ) *
        ∑ v ∈ (poissonOrderPartitionFinset k n).filter (fun v ↦ ∑ i : Fin k, v i = j),
          ∏ i : Fin k, (Nat.choose (k + 1) (i.1 + 2) : ℝ) ^ v i / ((v i)! : ℝ) := by
  rw [poissonOrderFactorialPoly_def, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
    Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Polynomial.coeff_monomial, Finsupp.single_apply]

/-- Any real polynomial matching the `n`-th factorial moment of `poissonOrderMeasure k r` at every
nonnegative rate `r : ℝ≥0` equals `poissonOrderFactorialPoly k n`. -/
theorem eq_poissonOrderFactorialPoly_of_forall_eval {k n : ℕ} {p : Polynomial ℝ}
    (hp : ∀ r : ℝ≥0,
      p.eval (r : ℝ) = factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure k r)) :
    p = poissonOrderFactorialPoly k n := by
  refine Polynomial.eq_of_infinite_eval_eq p (poissonOrderFactorialPoly k n)
    (Set.infinite_of_injective_forall_mem Nat.cast_injective fun m : ℕ ↦ ?_)
  change p.eval (((m : ℝ≥0) : ℝ)) = (poissonOrderFactorialPoly k n).eval (((m : ℝ≥0) : ℝ))
  rw [hp m, eval_poissonOrderFactorialPoly]

end FactorialPoly

/-! ### Charalambides's generating-function coefficients and equivalence -/

section Charalambides

/-- Sequence `g_j = (j! / k) * ((k + 1).choose (j + 1))` appearing in Charalambides's generating
function for the factorial moments of order `k`. -/
noncomputable def charalambidesG (k j : ℕ) : ℝ :=
  (j ! : ℝ) / (k : ℝ) * (Nat.choose (k + 1) (j + 1) : ℝ)

/-- Unfolding definition of `Papers.arxiv_2311_15184.charalambidesG`. -/
theorem charalambidesG_def (k j : ℕ) :
    charalambidesG k j = (j ! : ℝ) / (k : ℝ) * (Nat.choose (k + 1) (j + 1) : ℝ) :=
  rfl

/-- Proportionality between `charalambidesG k j` and `poissonOrderKappa k j`. -/
theorem charalambidesG_eq_mul_poissonOrderKappa (k j : ℕ) :
    charalambidesG k j = ((j ! : ℝ) / (k : ℝ)) * (poissonOrderKappa k j : ℝ) := by
  rw [charalambidesG_def, poissonOrderKappa_def]

/-- Polynomial-power coefficient `Q(m, r, s) = [X^m] (∑_{j=1}^{s-1} (s.choose (j + 1)) X^{j+1})^r`
introduced by Charalambides (1986). -/
noncomputable def charalambidesQ (m r s : ℕ) : ℕ :=
  ((∑ j ∈ Finset.Icc 1 (s - 1), Polynomial.monomial (j + 1) (Nat.choose s (j + 1))) ^ r).coeff m

/-- Unfolding definition of `Papers.arxiv_2311_15184.charalambidesQ`. -/
theorem charalambidesQ_def (m r s : ℕ) :
    charalambidesQ m r s =
      ((∑ j ∈ Finset.Icc 1 (s - 1),
        Polynomial.monomial (j + 1) (Nat.choose s (j + 1))) ^ r).coeff m :=
  rfl

private lemma prod_monomial {ι R : Type*} [CommSemiring R] (s : Finset ι) (d : ι → ℕ)
    (a : ι → R) :
    ∏ i ∈ s, Polynomial.monomial (d i) (a i) =
      Polynomial.monomial (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, Polynomial.monomial_mul_monomial, Finset.sum_insert hi,
      Finset.prod_insert hi]

/-- Multinomial expansion of `charalambidesQ (n + r) r (k + 1)` over weighted partitions of `n`
into `r` parts of sizes in `{1, ..., k}`. -/
theorem charalambidesQ_add_eq_sum (k n r : ℕ) :
    (charalambidesQ (n + r) r (k + 1) : ℝ) =
      (r ! : ℝ) *
        ∑ v ∈ (poissonOrderPartitionFinset k n).filter (fun v ↦ ∑ i : Fin k, v i = r),
          ∏ i : Fin k, (Nat.choose (k + 1) (i.1 + 2) : ℝ) ^ v i / ((v i)! : ℝ) := by
  have hcast : (charalambidesQ (n + r) r (k + 1) : ℝ) =
      ((∑ i : Fin k,
          Polynomial.monomial (i.1 + 2) (Nat.choose (k + 1) (i.1 + 2) : ℝ)) ^ r).coeff (n + r) := by
    rw [charalambidesQ_def, Nat.add_sub_cancel,
      ← sum_fin_succ_eq_sum_Icc k
        (fun j ↦ Polynomial.monomial (j + 1) (Nat.choose (k + 1) (j + 1)))]
    have hmap := Polynomial.coeff_map (Nat.castRingHom ℝ) (n + r)
      (p := (∑ i : Fin k, Polynomial.monomial (i.1 + 2) (Nat.choose (k + 1) (i.1 + 2))) ^ r)
    simpa [Polynomial.map_pow, Polynomial.map_sum] using hmap.symm
  rw [hcast, Finset.sum_pow_eq_sum_piAntidiag Finset.univ, Polynomial.finsetSum_coeff,
    Finset.mul_sum]
  have hbij : (Finset.univ.piAntidiag r).filter
      (fun v : Fin k → ℕ ↦ ∑ i : Fin k, (i.1 + 2) * v i = n + r) =
      (poissonOrderPartitionFinset k n).filter (fun v : Fin k → ℕ ↦ ∑ i : Fin k, v i = r) := by
    ext v
    have hsplit : ∑ i : Fin k, (i.1 + 2) * v i =
        (∑ i : Fin k, (i.1 + 1) * v i) + ∑ i : Fin k, v i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, mem_poissonOrderPartitionFinset, hsplit]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨Nat.add_right_cancel (h1 ▸ h2), h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h2, fun _ _ ↦ Finset.mem_univ _⟩, h1 ▸ h2 ▸ rfl⟩⟩
  have hlhs :
      ∑ v ∈ Finset.univ.piAntidiag r,
          ((Nat.multinomial Finset.univ v : Polynomial ℝ) *
            ∏ i : Fin k,
              Polynomial.monomial (i.1 + 2) (Nat.choose (k + 1) (i.1 + 2) : ℝ) ^ v i).coeff
            (n + r) =
        ∑ v ∈ (Finset.univ.piAntidiag r).filter
            (fun v : Fin k → ℕ ↦ ∑ i : Fin k, (i.1 + 2) * v i = n + r),
          (Nat.multinomial Finset.univ v : ℝ) *
            ∏ i : Fin k, (Nat.choose (k + 1) (i.1 + 2) : ℝ) ^ v i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp_rw [Polynomial.monomial_pow]
    rw [prod_monomial, ← Polynomial.C_eq_natCast, Polynomial.C_mul_monomial,
      Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [hlhs, hbij]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hv_sum : ∑ i : Fin k, v i = r := (Finset.mem_filter.mp hv).2
  have hprod_ne : (∏ i : Fin k, ((v i)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (v i))
  have hmult : (Nat.multinomial Finset.univ v : ℝ) =
      (r ! : ℝ) / ∏ i : Fin k, ((v i)! : ℝ) := by
    rw [eq_div_iff hprod_ne, mul_comm]
    exact_mod_cast (Nat.multinomial_spec Finset.univ v).trans (congrArg Nat.factorial hv_sum)
  rw [hmult, div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]

/-- Truncated Bell-type partition polynomial `T_{n,r;k}(g_1, ..., g_m)` with `m = min n k`, summing
over weighted partitions of `n` into `r` parts of sizes at most `min n k`. -/
noncomputable def charalambidesT (k n r : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ v ∈ (poissonOrderPartitionFinset (min n k) n).filter
      (fun v ↦ ∑ i : Fin (min n k), v i = r),
    (n ! : ℝ) * ∏ i : Fin (min n k), g (i.1 + 1) ^ v i / (((v i)! : ℝ) * ((i.1 + 1)! : ℝ) ^ v i)

/-- Unfolding definition of `Papers.arxiv_2311_15184.charalambidesT`. -/
theorem charalambidesT_def (k n r : ℕ) (g : ℕ → ℝ) :
    charalambidesT k n r g =
      ∑ v ∈ (poissonOrderPartitionFinset (min n k) n).filter
          (fun v ↦ ∑ i : Fin (min n k), v i = r),
        (n ! : ℝ) *
          ∏ i : Fin (min n k), g (i.1 + 1) ^ v i / (((v i)! : ℝ) * ((i.1 + 1)! : ℝ) ^ v i) :=
  rfl

/-- `charalambidesT k n r g` depends on the sequence `g` only through indices `1 ≤ j ≤ min n k`. -/
theorem charalambidesT_congr_min {k n r : ℕ} {g₁ g₂ : ℕ → ℝ}
    (h : ∀ j, 1 ≤ j → j ≤ min n k → g₁ j = g₂ j) :
    charalambidesT k n r g₁ = charalambidesT k n r g₂ := by
  rw [charalambidesT_def, charalambidesT_def]
  refine Finset.sum_congr rfl fun v _ ↦ congrArg ((n ! : ℝ) * ·)
    (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [h (i.1 + 1) (Nat.succ_pos i.1) (Nat.succ_le_of_lt i.2)]

private lemma sum_extendWeightedPart {m k : ℕ} (hmk : m ≤ k) (u : Fin m → ℕ) :
    ∑ i : Fin k, extendWeightedPart (k := k) u i = ∑ j : Fin m, u j := by
  let s : Finset (Fin k) := Finset.univ.image (Fin.castLE hmk)
  have hsub : ∑ i ∈ s, extendWeightedPart (k := k) u i =
      ∑ i : Fin k, extendWeightedPart (k := k) u i := by
    refine Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ ?_
    have hge : m ≤ i.1 := by
      by_contra hlt
      push Not at hlt
      exact his (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    exact extendWeightedPart_apply_of_le u hge
  rw [← hsub, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hmk h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Fin.val_castLE, j.2]

private lemma sum_weighted_extendWeightedPart {m k : ℕ} (hmk : m ≤ k) (u : Fin m → ℕ) :
    ∑ i : Fin k, (i.1 + 1) * extendWeightedPart (k := k) u i = ∑ j : Fin m, (j.1 + 1) * u j := by
  let s : Finset (Fin k) := Finset.univ.image (Fin.castLE hmk)
  have hsub : ∑ i ∈ s, (i.1 + 1) * extendWeightedPart (k := k) u i =
      ∑ i : Fin k, (i.1 + 1) * extendWeightedPart (k := k) u i := by
    refine Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ ?_
    have hge : m ≤ i.1 := by
      by_contra hlt
      push Not at hlt
      exact his (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [extendWeightedPart_apply_of_le u hge, mul_zero]
  rw [← hsub, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hmk h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Fin.val_castLE, j.2]

private lemma prod_extendWeightedPart {m k : ℕ} (hmk : m ≤ k) (u : Fin m → ℕ)
    (F : ℕ → ℕ → ℝ) (hF0 : ∀ d, F d 0 = 1) :
    ∏ i : Fin k, F i.1 (extendWeightedPart (k := k) u i) = ∏ j : Fin m, F j.1 (u j) := by
  let s : Finset (Fin k) := Finset.univ.image (Fin.castLE hmk)
  have hsub : ∏ i ∈ s, F i.1 (extendWeightedPart (k := k) u i) =
      ∏ i : Fin k, F i.1 (extendWeightedPart (k := k) u i) := by
    refine Finset.prod_subset (Finset.subset_univ s) fun i _ his ↦ ?_
    have hge : m ≤ i.1 := by
      by_contra hlt
      push Not at hlt
      exact his (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [extendWeightedPart_apply_of_le u hge, hF0]
  rw [← hsub, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castLE_injective hmk h)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [Fin.val_castLE, j.2]

/-- Evaluation of `charalambidesT k n r` at `charalambidesG k` (`0 < k`) in terms of
`charalambidesQ (n + r) r (k + 1)`. -/
theorem charalambidesT_eq_mul_charalambidesQ {k : ℕ} (hk : 0 < k) (n r : ℕ) :
    charalambidesT k n r (charalambidesG k) =
      (n ! : ℝ) * ((k : ℝ) ^ r)⁻¹ * (charalambidesQ (n + r) r (k + 1) : ℝ) / (r ! : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hr0 : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hmk : min n k ≤ k := min_le_right n k
  let F : ℕ → ℕ → ℝ := fun d c ↦
    charalambidesG k (d + 1) ^ c / ((c ! : ℝ) * ((d + 1)! : ℝ) ^ c)
  have hF0 : ∀ d, F d 0 = 1 := fun d ↦ by simp [F]
  have hbij :
      ∑ u ∈ (poissonOrderPartitionFinset (min n k) n).filter
            (fun u ↦ ∑ j : Fin (min n k), u j = r),
          (n ! : ℝ) * ∏ j : Fin (min n k), F j.1 (u j) =
        ∑ v ∈ (poissonOrderPartitionFinset k n).filter (fun v ↦ ∑ i : Fin k, v i = r),
          (n ! : ℝ) * ∏ i : Fin k, F i.1 (v i) := by
    refine Finset.sum_bij (fun u _ ↦ extendWeightedPart (k := k) u) ?_ ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huw, hus⟩
      rw [Finset.mem_filter, mem_poissonOrderPartitionFinset, sum_weighted_extendWeightedPart hmk,
        sum_extendWeightedPart hmk]
      exact ⟨(mem_poissonOrderPartitionFinset _ _ _).mp huw, hus⟩
    · intro u₁ _ u₂ _ h
      ext j
      simpa [Fin.val_castLE, j.2] using congrFun h (Fin.castLE hmk j)
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvw, hvs⟩
      let u : Fin (min n k) → ℕ := fun j ↦ v (Fin.castLE hmk j)
      have hveq : extendWeightedPart (k := k) u = v := by
        ext i
        by_cases hi : i.1 < min n k
        · simp [u, hi, Fin.castLE]
        · push Not at hi
          have hni : n < i.1 + 1 := by
            have hi2 := i.2
            omega
          rw [extendWeightedPart_apply_of_le u hi,
            apply_eq_zero_of_mem_poissonOrderPartitionFinset hvw hni]
      refine ⟨u, ?_, hveq⟩
      rw [Finset.mem_filter, mem_poissonOrderPartitionFinset, ← sum_weighted_extendWeightedPart hmk,
        ← sum_extendWeightedPart hmk, hveq]
      exact ⟨(mem_poissonOrderPartitionFinset _ _ _).mp hvw, hvs⟩
    · intro u _
      rw [prod_extendWeightedPart hmk u F hF0]
  rw [charalambidesT_def, hbij, charalambidesQ_add_eq_sum]
  have hrhs :
      (n ! : ℝ) * ((k : ℝ) ^ r)⁻¹ *
          ((r ! : ℝ) *
            ∑ v ∈ (poissonOrderPartitionFinset k n).filter (fun v ↦ ∑ i : Fin k, v i = r),
              ∏ i : Fin k, (Nat.choose (k + 1) (i.1 + 2) : ℝ) ^ v i / ((v i)! : ℝ)) /
          (r ! : ℝ) =
        ∑ v ∈ (poissonOrderPartitionFinset k n).filter (fun v ↦ ∑ i : Fin k, v i = r),
          (n ! : ℝ) * ((k : ℝ) ^ r)⁻¹ *
            ∏ i : Fin k, (Nat.choose (k + 1) (i.1 + 2) : ℝ) ^ v i / ((v i)! : ℝ) := by
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hr0, Finset.mul_sum]
  rw [hrhs]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hvs : ∑ i : Fin k, v i = r := (Finset.mem_filter.mp hv).2
  have hprod : ∏ i : Fin k, F i.1 (v i) =
      ((k : ℝ) ^ r)⁻¹ *
        ∏ i : Fin k, (Nat.choose (k + 1) (i.1 + 2) : ℝ) ^ v i / ((v i)! : ℝ) := by
    have hterm : ∀ i : Fin k,
        F i.1 (v i) =
          ((k : ℝ)⁻¹) ^ v i *
            ((Nat.choose (k + 1) (i.1 + 2) : ℝ) ^ v i / ((v i)! : ℝ)) := fun i ↦ by
      have hifac : (((i.1 + 1)! : ℝ) ^ v i) ≠ 0 :=
        pow_ne_zero (v i) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i.1 + 1)))
      have hvfac : ((v i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (v i))
      have hkp : ((k : ℝ) ^ v i) ≠ 0 := pow_ne_zero (v i) hk0
      dsimp only [F]
      rw [charalambidesG_def]
      change (((i.1 + 1)! : ℝ) / (k : ℝ) * (Nat.choose (k + 1) (i.1 + 2) : ℝ)) ^ v i /
          (((v i)! : ℝ) * ((i.1 + 1)! : ℝ) ^ v i) =
        ((k : ℝ)⁻¹) ^ v i * ((Nat.choose (k + 1) (i.1 + 2) : ℝ) ^ v i / ((v i)! : ℝ))
      rw [mul_pow, div_pow, inv_pow]
      field_simp [hkp, hifac, hvfac]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hvs, inv_pow]
  rw [hprod, mul_assoc]

private lemma hasSum_coeff_mul_pow (p : Polynomial ℝ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ p.coeff n * t ^ n) (p.eval t) := by
  rw [Polynomial.eval_eq_sum_range]
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hn
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_mul]

/-- Exponential generating function of `charalambidesT k n r (charalambidesG k)` over `n : ℕ` for
`0 < k` and `t ≠ 0`. -/
theorem hasSum_charalambidesT_egf {k : ℕ} (hk : 0 < k) (r : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasSum (fun n : ℕ ↦ charalambidesT k n r (charalambidesG k) * t ^ n / (n ! : ℝ))
      (((k : ℝ) ^ r)⁻¹ * (t ^ r)⁻¹ *
        (∑ j ∈ Finset.Icc 1 k, (Nat.choose (k + 1) (j + 1) : ℝ) * t ^ (j + 1)) ^ r /
        (r ! : ℝ)) := by
  let q : Polynomial ℝ :=
    (∑ j ∈ Finset.Icc 1 k, Polynomial.monomial j (Nat.choose (k + 1) (j + 1) : ℝ)) ^ r
  have hQ_eq : ∀ n : ℕ, (charalambidesQ (n + r) r (k + 1) : ℝ) = q.coeff n := fun n ↦ by
    have hXmul : Polynomial.X *
        (∑ j ∈ Finset.Icc 1 k, Polynomial.monomial j (Nat.choose (k + 1) (j + 1) : ℝ)) =
        ∑ j ∈ Finset.Icc 1 k, Polynomial.monomial (j + 1) (Nat.choose (k + 1) (j + 1) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial, add_comm 1 j,
        one_mul]
    have hpow : Polynomial.X ^ r * q =
        (∑ j ∈ Finset.Icc 1 k,
          Polynomial.monomial (j + 1) (Nat.choose (k + 1) (j + 1) : ℝ)) ^ r := by
      dsimp only [q]
      rw [← mul_pow, hXmul]
    have hmap := Polynomial.coeff_map (Nat.castRingHom ℝ) (n + r)
      (p := (∑ j ∈ Finset.Icc 1 k, Polynomial.monomial (j + 1) (Nat.choose (k + 1) (j + 1))) ^ r)
    rw [charalambidesQ_def, Nat.add_sub_cancel]
    have hcast : ((((∑ j ∈ Finset.Icc 1 k,
        Polynomial.monomial (j + 1) (Nat.choose (k + 1) (j + 1))) ^ r).coeff (n + r) : ℕ) : ℝ) =
        ((∑ j ∈ Finset.Icc 1 k,
          Polynomial.monomial (j + 1) (Nat.choose (k + 1) (j + 1) : ℝ)) ^ r).coeff (n + r) := by
      simpa [Polynomial.map_pow, Polynomial.map_sum] using hmap.symm
    rw [hcast, ← hpow, Polynomial.coeff_X_pow_mul]
  have hfun : (fun n : ℕ ↦ charalambidesT k n r (charalambidesG k) * t ^ n / (n ! : ℝ)) =
      fun n : ℕ ↦ (((k : ℝ) ^ r)⁻¹ / (r ! : ℝ)) * (q.coeff n * t ^ n) := by
    ext n
    have hn0 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [charalambidesT_eq_mul_charalambidesQ hk n r, hQ_eq n]
    field_simp [hn0]
  have heval : (t ^ r)⁻¹ *
      (∑ j ∈ Finset.Icc 1 k, (Nat.choose (k + 1) (j + 1) : ℝ) * t ^ (j + 1)) ^ r = q.eval t := by
    have htr : t ^ r ≠ 0 := pow_ne_zero r ht
    have hsum : ∑ j ∈ Finset.Icc 1 k, (Nat.choose (k + 1) (j + 1) : ℝ) * t ^ (j + 1) =
        t * ∑ j ∈ Finset.Icc 1 k, (Nat.choose (k + 1) (j + 1) : ℝ) * t ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
    rw [hsum, mul_pow, inv_mul_cancel_left₀ htr]
    simp [q, Polynomial.eval_pow, Polynomial.eval_finsetSum]
  have htarget : (((k : ℝ) ^ r)⁻¹ / (r ! : ℝ)) * q.eval t =
      ((k : ℝ) ^ r)⁻¹ * (t ^ r)⁻¹ *
        (∑ j ∈ Finset.Icc 1 k, (Nat.choose (k + 1) (j + 1) : ℝ) * t ^ (j + 1)) ^ r /
        (r ! : ℝ) := by
    rw [← heval]
    ring
  rw [hfun, ← htarget]
  exact (hasSum_coeff_mul_pow q t).mul_left _

/-- Agreement between the `r`-th coefficient of `poissonOrderFactorialPoly k n` and Charalambides's
expression `n! * Q(n + r, r, k + 1) / r!`. -/
theorem coeff_poissonOrderFactorialPoly_eq_charalambidesQ (k n r : ℕ) :
    (poissonOrderFactorialPoly k n).coeff r =
      (n ! : ℝ) * (charalambidesQ (n + r) r (k + 1) : ℝ) / (r ! : ℝ) := by
  have hr0 : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [coeff_poissonOrderFactorialPoly, charalambidesQ_add_eq_sum]
  field_simp [hr0]

/-- Equivalence between Mane's factorial moment formula and Charalambides's sum over
`0 ≤ m ≤ n`:
`factorialMoment ... n (poissonOrderMeasure k r) = n! * ∑_{m=0}^n r^m * Q(n + m, m, k + 1) / m!`. -/
theorem factorialMoment_poissonOrderMeasure_eq_charalambides_sum (k n : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure k r) =
      (n ! : ℝ) *
        ∑ m ∈ Finset.range (n + 1),
          (r : ℝ) ^ m * (charalambidesQ (n + m) m (k + 1) : ℝ) / (m ! : ℝ) := by
  rw [← eval_poissonOrderFactorialPoly]
  have hdeg : (poissonOrderFactorialPoly k n).natDegree < n + 1 := by
    rw [Nat.lt_succ_iff]
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
    rw [coeff_poissonOrderFactorialPoly]
    have hempty :
        (poissonOrderPartitionFinset k n).filter (fun v ↦ ∑ i : Fin k, v i = j) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hv hsum
      have hle := sum_le_of_mem_poissonOrderPartitionFinset hv
      omega
    simp [hempty]
  rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_poissonOrderFactorialPoly_eq_charalambidesQ]
  ring

end Charalambides

/-! ### Standard Poisson reduction (`k = 1`) -/

section OrderOne

/-- At order `k = 1`, the `n`-th falling-factorial moment of `poissonOrderMeasure 1 r` simplifies
to `(r : ℝ) ^ n`. -/
theorem factorialMoment_poissonOrderMeasure_one_left (n : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure 1 r) = (r : ℝ) ^ n := by
  have hn0 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [factorialMoment_poissonOrderMeasure_eq_sum, poissonOrderPartitionFinset_one_left]
  simp only [Finset.sum_singleton, Fin.prod_univ_one, Fin.val_zero, zero_add, Nat.choose_self,
    Nat.cast_one, one_pow, mul_one]
  exact mul_div_cancel₀ _ hn0

/-- At order `k = 1`, the factorial moment polynomial `poissonOrderFactorialPoly 1 n` simplifies to
`X ^ n`. -/
@[simp]
theorem poissonOrderFactorialPoly_one_left (n : ℕ) :
    poissonOrderFactorialPoly 1 n = Polynomial.X ^ n := by
  have hn0 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [poissonOrderFactorialPoly_def, poissonOrderPartitionFinset_one_left]
  simp only [Finset.sum_singleton, Fin.sum_univ_one, Fin.prod_univ_one, Fin.val_zero, zero_add,
    Nat.choose_self, Nat.cast_one, one_pow, Polynomial.C_mul_monomial, mul_one_div_cancel hn0,
    Polynomial.monomial_one_right_eq_X_pow]

end OrderOne

end Papers.arxiv_2311_15184
