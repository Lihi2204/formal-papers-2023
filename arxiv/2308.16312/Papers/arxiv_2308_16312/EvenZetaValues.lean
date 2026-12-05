module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Aycock, "On Euler's Solution of
   the simple Difference Equation", arXiv:2308.16312 (v1), https://arxiv.org/abs/2308.16312,
   DOI: https://doi.org/10.56031/2693-9908.1058. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16312.MonomialDifference

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.NumberTheory.ZetaValues

/-!
# Euler's Formula for Even Riemann Zeta Values via the Difference Equation

Formalization of Subsection 4.2 of Alexander Aycock, *"On Euler's Solution of the simple Difference
Equation"* (`arXiv:2308.16312v1`), deriving Euler's formula for $\zeta(2j)$ by comparing the
polynomial coefficients of the series solution and Faulhaber's formula for $f(x+1) - f(x) = x^n$.

## Main declarations

- `Papers.«arxiv-2308.16312».natDegree_eq_zero_of_isPeriodicOne_eval`: any polynomial
  $P \in \mathbb{C}[X]$ satisfying $P(x + 1) = P(x)$ for all $x \in \mathbb{R}$ is constant.
- `Papers.«arxiv-2308.16312».monomialDiffCoeffA_eq_monomialDiffCoeffB`: coefficient identity
  $A(n, n + 1 - j) = B(n, j)$ for $1 \le j \le n$.
- `Papers.«arxiv-2308.16312».hasSum_two_pi_i_neg_pow_eq_bernoulli`:
  $\sum_{k \in \mathbb{Z} \setminus \{0\}} (2\pi i k)^{-j} = -\frac{B_j}{j!}$ for $j \ge 2$.
- `Papers.«arxiv-2308.16312».hasSum_int_neg_pow_eq_bernoulli`:
  $\sum_{k \in \mathbb{Z} \setminus \{0\}} k^{-j} = -(2\pi i)^j \frac{B_j}{j!}$ for $j \ge 2$.
- `Papers.«arxiv-2308.16312».odd_bernoulli_eq_zero_of_diffEq`: vanishing $B_{2m+1} = 0$ for
  $m \ge 1$ from odd-power cancellation.
- `Papers.«arxiv-2308.16312».hasSum_even_zeta_euler`: Euler's even zeta formula
  $\zeta(2j) = \sum_{k=1}^\infty \frac{1}{k^{2j}} = \frac{(-1)^{j-1} (2\pi)^{2j} B_{2j}}{2(2j)!}$
  for $j \ge 1$.

## Source correspondence

- Coefficient comparison (`main.tex:323, 338`):
  `natDegree_eq_zero_of_isPeriodicOne_eval`, `monomialDiffCoeffA_eq_monomialDiffCoeffB`.
- Reciprocal sum identities (`main.tex:348, 353`):
  `hasSum_two_pi_i_neg_pow_eq_bernoulli`, `hasSum_int_neg_pow_eq_bernoulli`.
- Odd vanishing and `eq: Formula zeta(2n)` (`main.tex:355, 358`):
  `odd_bernoulli_eq_zero_of_diffEq`, `hasSum_even_zeta_euler_complex`, `hasSum_even_zeta_euler`.
-/

namespace Papers.arxiv_2308_16312

open scoped BigOperators Topology
open Complex Filter Set

public section

/-- Any polynomial $P \in \mathbb{C}[X]$ that is $1$-periodic along $\mathbb{R}$ is constant
(`natDegree = 0`). -/
theorem natDegree_eq_zero_of_isPeriodicOne_eval {P : Polynomial ℂ}
    (hper : IsPeriodicOne (fun x : ℝ ↦ P.eval (x : ℂ))) :
    P.natDegree = 0 := by
  by_contra hne
  have hdeg : 1 ≤ P.natDegree := Nat.one_le_iff_ne_zero.mpr hne
  let Q : Polynomial ℂ := P.comp (Polynomial.X + 1) - P
  have hQnat : ∀ m : ℕ, Q.eval (m : ℂ) = 0 := by
    intro m
    dsimp [Q]
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    have hm := (isPeriodicOne_iff _).mp hper (m : ℝ)
    simp only [ofReal_add, ofReal_one, ofReal_natCast] at hm
    rw [hm, sub_self]
  have hQzero : Q = 0 := by
    by_contra hQne
    have hinf : Set.Infinite {z : ℂ | Q.eval z = 0} :=
      Set.infinite_of_injective_forall_mem Nat.cast_injective hQnat
    exact hinf (Polynomial.finite_setOfPred_isRoot hQne)
  have hPcomp : P.comp (Polynomial.X + 1) = P := sub_eq_zero.mp hQzero
  let R : Polynomial ℂ := P - Polynomial.C (P.eval 0)
  have hRcomp : R.comp (Polynomial.X + 1) = R := by
    dsimp [R]
    rw [Polynomial.sub_comp, Polynomial.C_comp, hPcomp]
  have hRnat : ∀ m : ℕ, R.eval (m : ℂ) = 0 := by
    intro m
    induction m with
    | zero =>
      dsimp [R]
      simp
    | succ m ih =>
      have hm : R.eval (((m + 1 : ℕ) : ℂ)) = (R.comp (Polynomial.X + 1)).eval (m : ℂ) := by
        simp [Polynomial.eval_comp]
      rw [hm, hRcomp, ih]
  have hRzero : R = 0 := by
    by_contra hRne
    have hinf : Set.Infinite {z : ℂ | R.eval z = 0} :=
      Set.infinite_of_injective_forall_mem Nat.cast_injective hRnat
    exact hinf (Polynomial.finite_setOfPred_isRoot hRne)
  have hRdeg : R.natDegree = P.natDegree := by
    dsimp [R]
    refine Polynomial.natDegree_sub_eq_left_of_natDegree_lt ?_
    rw [Polynomial.natDegree_C]
    omega
  rw [hRzero, Polynomial.natDegree_zero] at hRdeg
  omega

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Comparing polynomial coefficients of `orderedPolySol n` and `faulhaberSol n` gives
$A(n, n + 1 - j) = B(n, j)$ for all $1 \le j \le n$ (`main.tex:338`). -/
theorem monomialDiffCoeffA_eq_monomialDiffCoeffB {n j : ℕ} (hn : 1 ≤ n) (hj1 : 1 ≤ j)
    (hjn : j ≤ n) :
    monomialDiffCoeffA n (n + 1 - j) = (monomialDiffCoeffB n j : ℂ) := by
  let P : Polynomial ℂ :=
    (∑ r ∈ Finset.range (n + 1), Polynomial.C (monomialDiffCoeffA n r) * Polynomial.X ^ r) -
      ∑ i ∈ Finset.Icc 2 n, Polynomial.C (monomialDiffCoeffB n i : ℂ) * Polynomial.X ^ (n + 1 - i)
  have hPeval : ∀ x : ℝ, P.eval (x : ℂ) = orderedPolySol n x - faulhaberSol n x := by
    intro x
    rw [orderedPolySol_def, faulhaberSol_def]
    dsimp [P]
    change (Polynomial.evalRingHom (x : ℂ)) _ = _
    simp only [map_sub, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hper : IsPeriodicOne (fun x : ℝ ↦ P.eval (x : ℂ)) := by
    rw [isPeriodicOne_iff]
    intro x
    rw [hPeval (x + 1), hPeval x]
    have h1 := forwardDiff_orderedPolySol hn x
    have h2 := forwardDiff_faulhaberSol hn x
    rw [forwardDiff_def] at h1 h2
    linear_combination h1 - h2
  have hPdeg : P.natDegree = 0 := natDegree_eq_zero_of_isPeriodicOne_eval hper
  have hPcoeff : P.coeff (n + 1 - j) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hPdeg]; omega)
  dsimp [P] at hPcoeff
  simp only [coeff_finset_sum, Polynomial.coeff_C_mul_X_pow] at hPcoeff
  have hA : (∑ r ∈ Finset.range (n + 1),
      if n + 1 - j = r then monomialDiffCoeffA n r else 0) =
      monomialDiffCoeffA n (n + 1 - j) := by
    rw [Finset.sum_ite_eq]
    simp [show n + 1 - j < n + 1 by omega]
  have hB : (∑ i ∈ Finset.Icc 2 n,
      if n + 1 - j = n + 1 - i then (monomialDiffCoeffB n i : ℂ) else 0) =
      (monomialDiffCoeffB n j : ℂ) := by
    by_cases hj2 : 2 ≤ j
    · have heq : (∑ i ∈ Finset.Icc 2 n,
          if n + 1 - j = n + 1 - i then (monomialDiffCoeffB n i : ℂ) else 0) =
          ∑ i ∈ Finset.Icc 2 n,
            if j = i then (monomialDiffCoeffB n i : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        by_cases hji : j = i
        · subst hji; simp
        · have hne : n + 1 - j ≠ n + 1 - i := by omega
          simp [hne, hji]
      rw [heq, Finset.sum_ite_eq]
      simp [Finset.mem_Icc.mpr ⟨hj2, hjn⟩]
    · have hj_eq1 : j = 1 := by omega
      subst hj_eq1
      have hzero : (∑ i ∈ Finset.Icc 2 n,
          if n + 1 - 1 = n + 1 - i then (monomialDiffCoeffB n i : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        rw [ite_eq_right_iff.mpr (by omega)]
      rw [hzero, monomialDiffCoeffB_def]
      simp
  rw [hA, hB] at hPcoeff
  exact sub_eq_zero.mp hPcoeff

private lemma summable_two_pi_i_neg_pow {j : ℕ} (hj : 2 ≤ j) :
    Summable (fun k : ℕ+ ↦
      (2 * Real.pi * Complex.I * (k : ℂ)) ^ (-(j : ℤ)) +
        (-2 * Real.pi * Complex.I * (k : ℂ)) ^ (-(j : ℤ))) := by
  have hdom : Summable (fun k : ℕ+ ↦ 2 / ((2 * Real.pi) ^ j * (k : ℝ) ^ 2)) := by
    have h0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
    have hp : Summable (fun k : ℕ+ ↦ (1 : ℝ) / ((k : ℕ) : ℝ) ^ 2) :=
      h0.comp_injective PNat.coe_injective
    convert hp.mul_left (2 / (2 * Real.pi) ^ j) using 1
    ext k; ring
  refine Summable.of_norm_bounded hdom fun k ↦ ?_
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have hn1 : ‖(2 * Real.pi * Complex.I * (k : ℂ)) ^ j‖ =
      (2 * Real.pi) ^ j * (k : ℝ) ^ j := by
    rw [norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_natCast, mul_one, mul_pow]
  have hn2 : ‖(-2 * Real.pi * Complex.I * (k : ℂ)) ^ j‖ =
      (2 * Real.pi) ^ j * (k : ℝ) ^ j := by
    have hneg : -2 * Real.pi * Complex.I * (k : ℂ) = -(2 * Real.pi * Complex.I * (k : ℂ)) := by ring
    rw [hneg, norm_pow, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      Complex.norm_natCast, mul_one, mul_pow]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr k.pos
  have hkpow : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ j := pow_le_pow_right₀ hk1 hj
  have hden_le : (2 * Real.pi) ^ j * (k : ℝ) ^ 2 ≤ (2 * Real.pi) ^ j * (k : ℝ) ^ j :=
    mul_le_mul_of_nonneg_left hkpow (by positivity)
  calc ‖((2 * Real.pi * Complex.I * (k : ℂ)) ^ j)⁻¹ +
          ((-2 * Real.pi * Complex.I * (k : ℂ)) ^ j)⁻¹‖
      ≤ ‖((2 * Real.pi * Complex.I * (k : ℂ)) ^ j)⁻¹‖ +
          ‖((-2 * Real.pi * Complex.I * (k : ℂ)) ^ j)⁻¹‖ := norm_add_le _ _
    _ = 2 / ((2 * Real.pi) ^ j * (k : ℝ) ^ j) := by
        rw [norm_inv, norm_inv, hn1, hn2]; ring
    _ ≤ 2 / ((2 * Real.pi) ^ j * (k : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) hden_le

/-- Reciprocal power sum along $2\pi i \mathbb{Z} \setminus \{0\}$ (`main.tex:348`): for $j \ge 2$,
$\sum_{k=1}^\infty ((2\pi i k)^{-j} + (-2\pi i k)^{-j}) = -\frac{B_j}{j!}$. -/
theorem hasSum_two_pi_i_neg_pow_eq_bernoulli {j : ℕ} (hj : 2 ≤ j) :
    HasSum (fun k : ℕ+ ↦
        (2 * Real.pi * Complex.I * (k : ℂ)) ^ (-(j : ℤ)) +
          (-2 * Real.pi * Complex.I * (k : ℂ)) ^ (-(j : ℤ)))
      (-(bernoulli j : ℂ) / (j.factorial : ℂ)) := by
  have hcoeff := monomialDiffCoeffA_eq_monomialDiffCoeffB (n := j) (j := j)
    (by omega) (by omega) le_rfl
  have hj_sub : j + 1 - j = 1 := by omega
  rw [hj_sub, monomialDiffCoeffA_def, monomialDiffCoeffB_def] at hcoeff
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)] at hcoeff
  have hexp : ((1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) = -(j : ℤ) := by omega
  rw [hexp, Nat.choose_succ_self_right] at hcoeff
  simp only [Nat.factorial_one, Nat.cast_one, div_one,
    Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at hcoeff
  have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hfact : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have htsum : (∑' k : ℕ+,
      ((2 * Real.pi * Complex.I * (k : ℂ)) ^ (-(j : ℤ)) +
        (-2 * Real.pi * Complex.I * (k : ℂ)) ^ (-(j : ℤ)))) =
      -(bernoulli j : ℂ) / (j.factorial : ℂ) := by
    have hrhs : (1 / ((j + 1 : ℕ) : ℂ)) * ((j + 1 : ℕ) : ℂ) * (bernoulli j : ℂ) =
        (bernoulli j : ℂ) := by
      rw [one_div_mul_cancel hj1, one_mul]
    rw [hrhs] at hcoeff
    calc (∑' k : ℕ+,
          ((2 * Real.pi * Complex.I * (k : ℂ)) ^ (-(j : ℤ)) +
            (-2 * Real.pi * Complex.I * (k : ℂ)) ^ (-(j : ℤ))))
        = (-(j.factorial : ℂ) * ∑' k : ℕ+,
            ((2 * Real.pi * Complex.I * (k : ℂ)) ^ (-(j : ℤ)) +
              (-2 * Real.pi * Complex.I * (k : ℂ)) ^ (-(j : ℤ)))) /
            (-(j.factorial : ℂ)) := by
          field_simp [hfact]
      _ = (bernoulli j : ℂ) / (-(j.factorial : ℂ)) := by rw [hcoeff]
      _ = -(bernoulli j : ℂ) / (j.factorial : ℂ) := by ring
  rw [← htsum]
  exact (summable_two_pi_i_neg_pow hj).hasSum

/-- Reciprocal integer power sum (`main.tex:353`): for $j \ge 2$,
$\sum_{k=1}^\infty (k^{-j} + (-k)^{-j}) = -(2\pi i)^j \frac{B_j}{j!}$. -/
theorem hasSum_int_neg_pow_eq_bernoulli {j : ℕ} (hj : 2 ≤ j) :
    HasSum (fun k : ℕ+ ↦ (k : ℂ) ^ (-(j : ℤ)) + (-(k : ℂ)) ^ (-(j : ℤ)))
      (-(2 * Real.pi * Complex.I) ^ j * ((bernoulli j : ℂ) / (j.factorial : ℂ))) := by
  have hmul := (hasSum_two_pi_i_neg_pow_eq_bernoulli hj).mul_left
    ((2 * Real.pi * Complex.I) ^ j)
  have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  convert hmul using 1
  · ext k
    have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
    have hnk : -(k : ℂ) ≠ 0 := neg_ne_zero.mpr hk
    rw [zpow_neg, zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      zpow_natCast, zpow_natCast]
    have hp1 : (2 * Real.pi * Complex.I * (k : ℂ)) ^ j =
        (2 * Real.pi * Complex.I) ^ j * (k : ℂ) ^ j := mul_pow _ _ j
    have hp2 : (-2 * Real.pi * Complex.I * (k : ℂ)) ^ j =
        (2 * Real.pi * Complex.I) ^ j * (-(k : ℂ)) ^ j := by
      have hrew : -2 * Real.pi * Complex.I * (k : ℂ) =
          (2 * Real.pi * Complex.I) * (-(k : ℂ)) := by ring
      rw [hrew, mul_pow]
    rw [hp1, hp2]
    field_simp [h2pi, hk, hnk]
  · ring

/-- Odd Bernoulli numbers $B_{2m+1}$ ($m \ge 1$) vanish by cancellation between $+k$ and $-k$
(`main.tex:355`). -/
theorem odd_bernoulli_eq_zero_of_diffEq {m : ℕ} (hm : 1 ≤ m) :
    bernoulli (2 * m + 1) = 0 := by
  have hs := hasSum_int_neg_pow_eq_bernoulli (j := 2 * m + 1) (by omega)
  have hzero_fn : (fun k : ℕ+ ↦
      (k : ℂ) ^ (-((2 * m + 1 : ℕ) : ℤ)) + (-(k : ℂ)) ^ (-((2 * m + 1 : ℕ) : ℤ))) =
      fun _ ↦ 0 := by
    ext k
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, Odd.neg_pow (by exact ⟨m, rfl⟩),
      inv_neg, add_neg_cancel]
  rw [hzero_fn] at hs
  have hval : -(2 * Real.pi * Complex.I) ^ (2 * m + 1) *
      ((bernoulli (2 * m + 1) : ℂ) / ((2 * m + 1).factorial : ℂ)) = 0 :=
    hs.unique hasSum_zero
  have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hfact : ((2 * m + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m + 1))
  have hB : (bernoulli (2 * m + 1) : ℂ) = 0 := by
    have h1 := mul_eq_zero.mp hval
    rcases h1 with hpow0 | hdiv0
    · exact absurd (neg_eq_zero.mp hpow0) (pow_ne_zero _ h2pi)
    · exact (div_eq_zero_iff.mp hdiv0).resolve_right hfact
  exact Rat.cast_eq_zero.mp hB

/-- Complex form of Euler's even zeta value formula (`eq: Formula zeta(2n)`, `main.tex:358`):
for $j \ge 1$,
$\sum_{k=1}^\infty \frac{1}{k^{2j}} = \frac{(-1)^{j-1} (2\pi)^{2j} B_{2j}}{2(2j)!}$. -/
theorem hasSum_even_zeta_euler_complex {j : ℕ} (hj : 1 ≤ j) :
    HasSum (fun k : ℕ+ ↦ (1 : ℂ) / (k : ℂ) ^ (2 * j))
      ((-1 : ℂ) ^ (j - 1) * (2 * (Real.pi : ℂ)) ^ (2 * j) * (bernoulli (2 * j) : ℂ) /
        (2 * ((2 * j).factorial : ℂ))) := by
  have hs := hasSum_int_neg_pow_eq_bernoulli (j := 2 * j) (by omega)
  have heven : (fun k : ℕ+ ↦
      (k : ℂ) ^ (-((2 * j : ℕ) : ℤ)) + (-(k : ℂ)) ^ (-((2 * j : ℕ) : ℤ))) =
      fun k : ℕ+ ↦ 2 * ((1 : ℂ) / (k : ℂ) ^ (2 * j)) := by
    ext k
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, Even.neg_pow (even_two_mul j),
      one_div]
    ring
  rw [heven] at hs
  have hdiv := hs.mul_left ((1 / 2 : ℂ))
  have hIpow : (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * j) =
      (-1 : ℂ) ^ j * (2 * (Real.pi : ℂ)) ^ (2 * j) := by
    rw [mul_pow, pow_mul I 2 j, I_sq, mul_comm]
  have hsign : -((-1 : ℂ) ^ j) = (-1 : ℂ) ^ (j - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  convert hdiv using 1
  · ext k; ring
  · rw [hIpow]
    symm
    calc (1 / 2 : ℂ) * (-((-1 : ℂ) ^ j * (2 * (Real.pi : ℂ)) ^ (2 * j)) *
          ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)))
        = (-((-1 : ℂ) ^ j)) * (2 * (Real.pi : ℂ)) ^ (2 * j) * (bernoulli (2 * j) : ℂ) /
            (2 * ((2 * j).factorial : ℂ)) := by ring
      _ = (-1 : ℂ) ^ (j - 1) * (2 * (Real.pi : ℂ)) ^ (2 * j) * (bernoulli (2 * j) : ℂ) /
            (2 * ((2 * j).factorial : ℂ)) := by rw [hsign]

/-- Euler's formula for the Riemann $\zeta$-function at even positive integers
(`eq: Formula zeta(2n)`, `main.tex:358`): for all $j \ge 1$,
$\zeta(2j) = \sum_{k=1}^\infty \frac{1}{k^{2j}} = \frac{(-1)^{j-1} (2\pi)^{2j} B_{2j}}{2(2j)!}$. -/
theorem hasSum_even_zeta_euler {j : ℕ} (hj : 1 ≤ j) :
    HasSum (fun k : ℕ+ ↦ (1 : ℝ) / (k : ℝ) ^ (2 * j))
      ((-1 : ℝ) ^ (j - 1) * (2 * Real.pi) ^ (2 * j) * (bernoulli (2 * j) : ℝ) /
        (2 * ((2 * j).factorial : ℝ))) := by
  have hs := Complex.reCLM.hasSum (hasSum_even_zeta_euler_complex hj)
  have hcast_lhs : (fun k : ℕ+ ↦ Complex.reCLM ((1 : ℂ) / (k : ℂ) ^ (2 * j))) =
      fun k : ℕ+ ↦ (1 : ℝ) / (k : ℝ) ^ (2 * j) := by
    ext k
    have hc : (1 : ℂ) / (k : ℂ) ^ (2 * j) = (((1 : ℝ) / (k : ℝ) ^ (2 * j) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, Complex.reCLM_apply, Complex.ofReal_re]
  have hcast_rhs : Complex.reCLM ((-1 : ℂ) ^ (j - 1) * (2 * (Real.pi : ℂ)) ^ (2 * j) *
      (bernoulli (2 * j) : ℂ) / (2 * ((2 * j).factorial : ℂ))) =
      (-1 : ℝ) ^ (j - 1) * (2 * Real.pi) ^ (2 * j) * (bernoulli (2 * j) : ℝ) /
        (2 * ((2 * j).factorial : ℝ)) := by
    have hc : (-1 : ℂ) ^ (j - 1) * (2 * (Real.pi : ℂ)) ^ (2 * j) * (bernoulli (2 * j) : ℂ) /
        (2 * ((2 * j).factorial : ℂ)) =
        (((-1 : ℝ) ^ (j - 1) * (2 * Real.pi) ^ (2 * j) * (bernoulli (2 * j) : ℝ) /
          (2 * ((2 * j).factorial : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, Complex.reCLM_apply, Complex.ofReal_re]
  rwa [hcast_lhs, hcast_rhs] at hs

end

end Papers.arxiv_2308_16312
