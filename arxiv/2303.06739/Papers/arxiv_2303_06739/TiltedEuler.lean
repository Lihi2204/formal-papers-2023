/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, Daodao Yang, "Extreme
   values of Dirichlet polynomials with multiplicative coefficients", arXiv:2303.06739 (v1),
   https://arxiv.org/abs/2303.06739. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06739.Defs
public import Papers.arxiv_2303_06739.LaplaceQuadratic
public import Papers.arxiv_2303_06739.PrimeSums

/-!
# Tilted Euler Product and Rankin Tail Bounds

Establishes under standard Lean axioms the finite Euler product convergence, Rankin tail lower
bound, and asymptotic exponential lower bound for the tilted resonator weights
`Papers.arxiv_2303_06739.resonatorTiltedCoeff`, together with shared exponential,
multiplicative, and prime-sum helper estimates for Max Wenqiang Xu and Daodao Yang,
*Extreme values of Dirichlet polynomials with multiplicative coefficients*
(`main.tex`).

## Main declarations

- **Euler product and Rankin tail bounds for `Papers.arxiv_2303_06739.resonatorTiltedCoeff`**:
  - `Papers.arxiv_2303_06739.tendsto_prod_one_add_tilted_sq_div`
  - `Papers.arxiv_2303_06739.sum_Icc_tilted_div_sqrt_le_prod`
  - `Papers.arxiv_2303_06739.half_prod_le_sum_Icc_tilted_div_sqrt`
  - `Papers.arxiv_2303_06739.eventually_exp_half_sub_le_prod_tilted`
- **Shared analytic, multiplicative, and resonator-prime helper estimates**:
  - `Papers.arxiv_2303_06739.exp_sub_one_le_add_sq`
  - `Papers.arxiv_2303_06739.sqfreeMultR_div_rpow`
  - `Papers.arxiv_2303_06739.sqfreeMultR_sq_mul_rpow`
  - `Papers.arxiv_2303_06739.eventually_log_le_rpow`
  - `Papers.arxiv_2303_06739.tendsto_lambdaParam_atTop`
  - `Papers.arxiv_2303_06739.eventually_lambda_interval_valid`
  - `Papers.arxiv_2303_06739.eventually_exp_three_lambda_lt_X`
  - `Papers.arxiv_2303_06739.resonatorPrimes_inv_le`
  - `Papers.arxiv_2303_06739.resonatorPrimes_one_div_mul_log_abs_le`
  - `Papers.arxiv_2303_06739.resonatorPrimeCoeff_div_sqrt_eq`
  - `Papers.arxiv_2303_06739.resonatorTiltedCoeff_eq_zero_of_gt_prod`
  - `Papers.arxiv_2303_06739.prod_tilted_sq_div_pos`

## Source correspondence

- `main.tex` (Section 2, lines 224–245):
  Euler product estimates, Rankin tail truncation, and parameter asymptotics supporting
  `\label{lem: main}` and `\label{lem: ratio}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06739

open AnalyticNumberTheory Filter Finset
open scoped Topology

/-! ### Auxiliary Exponential, Multiplicative, and Asymptotic Helpers -/

section Helpers

private lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 ≤ 2 * u := by
  have h := (le_abs_self (Real.exp u - 1)).trans
    (Real.abs_exp_sub_one_le (abs_le.mpr ⟨by linarith, hu1⟩))
  rwa [abs_of_nonneg hu0] at h

/-- Quadratic upper bound $\exp(u) - 1 \le u + u^2$ for $u \in [0, 1]$. -/
theorem exp_sub_one_le_add_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 ≤ u + u ^ 2 := by
  have h := (le_abs_self (Real.exp u - 1 - u)).trans
    (Real.abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨by linarith, hu1⟩))
  linarith

private lemma prod_natCast_rpow (S : Finset ℕ) (β : ℝ) :
    ((∏ p ∈ S, p : ℕ) : ℝ) ^ β = ∏ p ∈ S, (p : ℝ) ^ β := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg _), ih]

private lemma sqfreeMultR_div_sqrt (g : ℕ → ℝ) (n : ℕ) :
    sqfreeMultR g n / Real.sqrt (n : ℝ) = sqfreeMultR (fun p ↦ g p / Real.sqrt (p : ℝ)) n := by
  by_cases hsq : Squarefree n
  · rw [sqfreeMultR_def, ite_eq_left hsq, sqfreeMultR_def, ite_eq_left hsq]
    conv_lhs => rhs; rw [← Nat.prod_primeFactors_of_squarefree hsq]
    rw [Nat.cast_prod, Real.sqrt_prod _ fun p _ ↦ Nat.cast_nonneg p, ← Finset.prod_div_distrib]
  · simp [sqfreeMultR_eq_zero_of_not_squarefree _ hsq]

/-- Dividing a squarefree multiplicative function by $n^\beta$ divides its prime weights by
$p^\beta$. -/
theorem sqfreeMultR_div_rpow (g : ℕ → ℝ) (n : ℕ) (β : ℝ) :
    sqfreeMultR g n / (n : ℝ) ^ β = sqfreeMultR (fun p ↦ g p / (p : ℝ) ^ β) n := by
  by_cases hsq : Squarefree n
  · rw [sqfreeMultR_def, ite_eq_left hsq, sqfreeMultR_def, ite_eq_left hsq]
    conv_lhs => rhs; rw [← Nat.prod_primeFactors_of_squarefree hsq]
    rw [prod_natCast_rpow, ← Finset.prod_div_distrib]
  · simp [sqfreeMultR_eq_zero_of_not_squarefree _ hsq]

/-- Squaring a squarefree multiplicative function and multiplying by $n^\beta$ corresponds to the
prime weight $g(p)^2 p^\beta$. -/
theorem sqfreeMultR_sq_mul_rpow (g : ℕ → ℝ) (n : ℕ) (β : ℝ) :
    (sqfreeMultR g n) ^ 2 * (n : ℝ) ^ β = sqfreeMultR (fun p ↦ (g p) ^ 2 * (p : ℝ) ^ β) n := by
  by_cases hsq : Squarefree n
  · rw [sqfreeMultR_def, ite_eq_left hsq, sqfreeMultR_def, ite_eq_left hsq]
    conv_lhs => rhs; rw [← Nat.prod_primeFactors_of_squarefree hsq]
    rw [prod_natCast_rpow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  · simp [sqfreeMultR_eq_zero_of_not_squarefree _ hsq]

/-- For every $r > 0$, eventually $\log u \le u^r$ as $u \to \infty$. -/
theorem eventually_log_le_rpow {r : ℝ} (hr : 0 < r) :
    ∀ᶠ u : ℝ in atTop, Real.log u ≤ u ^ r := by
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound one_pos,
    eventually_gt_atTop (1 : ℝ)] with u hu hu1
  have h1 : 0 ≤ Real.log u := Real.log_nonneg hu1.le
  have h2 : 0 ≤ u ^ r := Real.rpow_nonneg (zero_le_one.trans hu1.le) _
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2, one_mul] at hu

/-- The resonance parameter `Papers.arxiv_2303_06739.lambdaParam` tends to $+\infty$ as
$X \to \infty$. -/
theorem tendsto_lambdaParam_atTop : Tendsto lambdaParam atTop atTop :=
  tendsto_sqrt_log_mul_log_log_atTop.congr fun X ↦ (lambdaParam_def X).symm

private lemma lambdaParam_pos_of_two_le_log {X : ℝ} (hℓ : 2 ≤ Real.log (lambdaParam X)) :
    0 < lambdaParam X := by
  by_contra! hle
  linarith [Real.log_nonpos (lambdaParam_nonneg X) (hle.trans zero_le_one)]

/-- Eventually as $X \to \infty$, the prime-interval endpoints $\lambda(X)^2$ and
$\exp((\log \lambda(X))^2)$ satisfy the quantitative admissibility inequalities. -/
theorem eventually_lambda_interval_valid :
    ∀ᶠ X : ℝ in atTop,
      2 ≤ Real.log (lambdaParam X) ∧ 4 ≤ (lambdaParam X) ^ 2 ∧
      (lambdaParam X) ^ 2 ≤ Real.exp ((Real.log (lambdaParam X)) ^ 2) ∧
      31 / (2 * Real.log (lambdaParam X)) ≤ Real.log 2 := by
  have hlog_atTop : Tendsto (fun X : ℝ ↦ Real.log (lambdaParam X)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_lambdaParam_atTop
  have h_inv_log : Tendsto (fun X : ℝ ↦ 31 / (2 * Real.log (lambdaParam X))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hlog_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  filter_upwards [hlog_atTop.eventually_ge_atTop 2,
    h_inv_log.eventually_le_const (Real.log_pos one_lt_two)] with X hℓ h31
  set L := lambdaParam X
  have hL_pos : 0 < L := lambdaParam_pos_of_two_le_log hℓ
  have h_exp2 : 4 ≤ L := by
    have h2 : Real.exp 2 ≤ L := by rw [← Real.exp_log hL_pos]; exact Real.exp_le_exp.mpr hℓ
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith
    exact h4.trans h2
  have h_le_exp : L ^ 2 ≤ Real.exp ((Real.log L) ^ 2) := by
    rw [show L ^ 2 = Real.exp (2 * Real.log L) by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hL_pos]]
    exact Real.exp_le_exp.mpr (by nlinarith)
  exact ⟨hℓ, by nlinarith, h_le_exp, h31⟩

/-- Eventually as $X \to \infty$, $\exp(3 \lambda(X) \log \log \lambda(X)) < X$. -/
theorem eventually_exp_three_lambda_lt_X :
    ∀ᶠ X : ℝ in atTop, Real.exp (3 * lambdaParam X * Real.log (Real.log (lambdaParam X))) < X := by
  filter_upwards [eventually_three_mul_lambda_mul_log_log_lt_log,
    eventually_gt_atTop (0 : ℝ)] with X hlt hX_pos
  rw [← lambdaParam_def X] at hlt
  exact (Real.exp_lt_exp.mpr hlt).trans_eq (Real.exp_log hX_pos)

private lemma resonatorPrimes_inv_sq_mul_log_sq_le {X : ℝ} (h4 : 4 ≤ (lambdaParam X) ^ 2)
    (hle : (lambdaParam X) ^ 2 ≤ Real.exp ((Real.log (lambdaParam X)) ^ 2)) :
    ∑ p ∈ resonatorPrimes X, ((p : ℝ) ^ 2 * (Real.log (p : ℝ)) ^ 2)⁻¹ ≤
      10 / ((lambdaParam X) ^ 2 * (2 * Real.log (lambdaParam X)) ^ 3) := by
  rw [resonatorPrimes_def]
  have hsum := sum_primesInRealIcc_inv_sq_mul_log_sq_le h4 hle
  rwa [show Real.log ((lambdaParam X) ^ 2) = 2 * Real.log (lambdaParam X) by
    rw [Real.log_pow]; norm_num] at hsum

/-- Upper bound $\sum_{p \in \mathcal{P}(X)} p^{-1} \le \log \log \lambda(X)$ on the reciprocal
sum over `Papers.arxiv_2303_06739.resonatorPrimes`. -/
theorem resonatorPrimes_inv_le {X : ℝ} (h4 : 4 ≤ (lambdaParam X) ^ 2)
    (hle : (lambdaParam X) ^ 2 ≤ Real.exp ((Real.log (lambdaParam X)) ^ 2))
    (hℓ : 0 < Real.log (lambdaParam X)) (h31 : 31 / (2 * Real.log (lambdaParam X)) ≤ Real.log 2) :
    ∑ p ∈ resonatorPrimes X, (p : ℝ)⁻¹ ≤ Real.log (Real.log (lambdaParam X)) := by
  rw [resonatorPrimes_def]
  have hsum := abs_sum_primesInRealIcc_one_div_sub_log_div_le (by linarith) hle
  rw [show Real.log ((lambdaParam X) ^ 2) = 2 * Real.log (lambdaParam X) by
      rw [Real.log_pow]; norm_num, Real.log_exp] at hsum
  have hdiv : (Real.log (lambdaParam X)) ^ 2 / (2 * Real.log (lambdaParam X)) =
      Real.log (lambdaParam X) / 2 := by field_simp [hℓ.ne']
  rw [hdiv, Real.log_div hℓ.ne' two_ne_zero] at hsum; linarith [(abs_le.mp hsum).2]

/-- Quantitative estimate for $\sum_{p \in \mathcal{P}(X)} (p \log p)^{-1}$ over
`Papers.arxiv_2303_06739.resonatorPrimes`. -/
theorem resonatorPrimes_one_div_mul_log_abs_le {X : ℝ} (h4 : 4 ≤ (lambdaParam X) ^ 2)
    (hle : (lambdaParam X) ^ 2 ≤ Real.exp ((Real.log (lambdaParam X)) ^ 2)) :
    |∑ p ∈ resonatorPrimes X, ((p : ℝ) * Real.log (p : ℝ))⁻¹ -
        ((2 * Real.log (lambdaParam X))⁻¹ - ((Real.log (lambdaParam X)) ^ 2)⁻¹)| ≤
      22 / (2 * Real.log (lambdaParam X)) ^ 2 := by
  rw [resonatorPrimes_def]
  have hsum := abs_sum_primesInRealIcc_one_div_mul_log_sub_le (by linarith) hle
  rwa [show Real.log ((lambdaParam X) ^ 2) = 2 * Real.log (lambdaParam X) by
    rw [Real.log_pow]; norm_num, Real.log_exp] at hsum

/-- Simplification $r_X(p) / \sqrt{p} = \lambda(X) / (p \log p)$ for every prime
$p \in \mathcal{P}(X)$ in `Papers.arxiv_2303_06739.resonatorPrimes`. -/
theorem resonatorPrimeCoeff_div_sqrt_eq {X : ℝ} {p : ℕ} (hp : p ∈ resonatorPrimes X) :
    resonatorPrimeCoeff X p / Real.sqrt (p : ℝ) = lambdaParam X / ((p : ℝ) * Real.log (p : ℝ)) := by
  rw [resonatorPrimeCoeff_of_mem hp]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resonatorPrimes hp).pos
  rw [div_div, show Real.sqrt (p : ℝ) * Real.log (p : ℝ) * Real.sqrt (p : ℝ) =
    (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) * Real.log (p : ℝ) by ring,
    Real.mul_self_sqrt hp_pos.le]

/-- `Papers.arxiv_2303_06739.resonatorTiltedCoeff` vanishes on every integer strictly exceeding
the primorial $\prod_{p \in \mathcal{P}(X)} p$. -/
theorem resonatorTiltedCoeff_eq_zero_of_gt_prod {X : ℝ} {m : ℕ}
    (hm : ∏ p ∈ resonatorPrimes X, p < m) : resonatorTiltedCoeff X m = 0 := by
  refine resonatorTiltedCoeff_eq_zero_of_notMem_sqfreeNumbersOfPrimes X fun hmem ↦ ?_
  have hP : ∀ p ∈ resonatorPrimes X, p.Prime := fun _ hp ↦ prime_of_mem_resonatorPrimes hp
  obtain ⟨hsq, hsub⟩ := (mem_sqfreeNumbersOfPrimes_iff hP).mp hmem
  have hdvd : (∏ p ∈ m.primeFactors, p) ∣ ∏ p ∈ resonatorPrimes X, p :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [Nat.prod_primeFactors_of_squarefree hsq] at hdvd
  exact absurd (Nat.le_of_dvd (Finset.prod_pos fun p hp ↦ (hP p hp).pos) hdvd) (not_le_of_gt hm)

/-- Strict positivity of the finite Euler product
$\prod_{p \in \mathcal{P}(X)} (1 + t_X(p)^2 / p)$. -/
theorem prod_tilted_sq_div_pos (X : ℝ) :
    0 < ∏ p ∈ resonatorPrimes X, (1 + (resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ)) :=
  prod_one_add_sq_div_pos (fun _ hp ↦ prime_of_mem_resonatorPrimes hp) (resonatorTiltedPrimeCoeff X)

end Helpers

/-! ### Euler Product and Rankin Tail Bounds for `resonatorTiltedCoeff` -/

section TiltedEulerProduct

/-- Convergence of the finite Euler product $\prod_{p \in \mathcal{P}(X)} (1 + t_X(p)^2 / p)$
for `Papers.arxiv_2303_06739.resonatorTiltedPrimeCoeff` to $1$ as $X \to \infty$. -/
theorem tendsto_prod_one_add_tilted_sq_div :
    Tendsto
      (fun X : ℝ ↦ ∏ p ∈ resonatorPrimes X, (1 + (resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ)))
      atTop (nhds 1) := by
  have hlog_atTop : Tendsto (fun X : ℝ ↦ Real.log (lambdaParam X)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_lambdaParam_atTop
  have hpow_atTop : Tendsto (fun X : ℝ ↦ (2 * Real.log (lambdaParam X)) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
      (hlog_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h_upper_lim : Tendsto
      (fun X : ℝ ↦ Real.exp (10 / (2 * Real.log (lambdaParam X)) ^ 3)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp
      ((tendsto_const_nhds (x := (10 : ℝ))).div_atTop hpow_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_lim ?_ ?_
  · refine Eventually.of_forall fun X ↦ ?_
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀
      (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1))
      fun p _ ↦ le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (Nat.cast_nonneg p))
  · filter_upwards [eventually_lambda_interval_valid] with X ⟨hℓ, h4, hle, _⟩
    have hL_pos : 0 < lambdaParam X := lambdaParam_pos_of_two_le_log hℓ
    have hsum_bd :
        ∑ p ∈ resonatorPrimes X, (resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ) ≤
          10 / (2 * Real.log (lambdaParam X)) ^ 3 := by
      calc ∑ p ∈ resonatorPrimes X, (resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ)
          ≤ ∑ p ∈ resonatorPrimes X, (resonatorPrimeCoeff X p) ^ 2 / (p : ℝ) :=
            Finset.sum_le_sum fun p _ ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀
              (resonatorTiltedPrimeCoeff_nonneg X p)
              (resonatorTiltedPrimeCoeff_le_resonatorPrimeCoeff X p) 2) (Nat.cast_nonneg p)
        _ = (lambdaParam X) ^ 2 *
              ∑ p ∈ resonatorPrimes X, ((p : ℝ) ^ 2 * (Real.log (p : ℝ)) ^ 2)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hp_pos : (0 : ℝ) < (p : ℝ) :=
              Nat.cast_pos.mpr (prime_of_mem_resonatorPrimes hp).pos
            rw [resonatorPrimeCoeff_of_mem hp, div_pow, mul_pow, Real.sq_sqrt hp_pos.le, div_div]
            ring
        _ ≤ (lambdaParam X) ^ 2 *
              (10 / ((lambdaParam X) ^ 2 * (2 * Real.log (lambdaParam X)) ^ 3)) :=
            mul_le_mul_of_nonneg_left (resonatorPrimes_inv_sq_mul_log_sq_le h4 hle) (sq_nonneg _)
        _ = 10 / (2 * Real.log (lambdaParam X)) ^ 3 := by field_simp [hL_pos.ne']
    calc ∏ p ∈ resonatorPrimes X, (1 + (resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ))
        ≤ ∏ p ∈ resonatorPrimes X, Real.exp ((resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ)) :=
          Finset.prod_le_prod₀ (fun p _ ↦ by positivity) fun p _ ↦ by
            simpa only [add_comm (1 : ℝ)] using Real.add_one_le_exp _
      _ = Real.exp (∑ p ∈ resonatorPrimes X, (resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ)) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (10 / (2 * Real.log (lambdaParam X)) ^ 3) := Real.exp_le_exp.mpr hsum_bd

/-- Finite Euler-product upper bound for $\sum_{1 \le m \le z} t_X(m) / \sqrt{m}$ on
`Papers.arxiv_2303_06739.resonatorTiltedCoeff`, valid for all real $X$ and $z$. -/
theorem sum_Icc_tilted_div_sqrt_le_prod (X z : ℝ) :
    ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ) ≤
      ∏ p ∈ resonatorPrimes X, (1 + resonatorTiltedPrimeCoeff X p / Real.sqrt (p : ℝ)) := by
  let P := resonatorPrimes X
  let g : ℕ → ℝ := fun p ↦ resonatorTiltedPrimeCoeff X p / Real.sqrt (p : ℝ)
  have hP : ∀ p ∈ P, p.Prime := fun _ hp ↦ prime_of_mem_resonatorPrimes hp
  rw [← sum_sqfreeNumbersOfPrimes_sqfreeMultR hP g]
  have h_inter :
      ∑ m ∈ (Finset.Icc 1 ⌊z⌋₊) ∩ sqfreeNumbersOfPrimes P, sqfreeMultR g m =
        ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ) := by
    refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_left ?_ ?_
    · intro m hm
      rw [Finset.mem_sdiff, Finset.mem_inter, not_and] at hm
      rw [resonatorTiltedCoeff_eq_zero_of_notMem_sqfreeNumbersOfPrimes X (hm.2 hm.1), zero_div]
    · intro m _; rw [resonatorTiltedCoeff_def, sqfreeMultR_div_sqrt]
  rw [← h_inter]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun m _ _ ↦
    sqfreeMultR_nonneg (fun p _ ↦ div_nonneg (resonatorTiltedPrimeCoeff_nonneg X p)
      (Real.sqrt_nonneg _)) m

/-- Rankin-trick lower bound for the truncated tilted sum of
`Papers.arxiv_2303_06739.resonatorTiltedCoeff`: eventually as $X \to \infty$, for every
$z \ge \exp(3 \lambda(X) \log \log \lambda(X))$, the sum $\sum_{1 \le m \le z} t_X(m) / \sqrt{m}$ is
at least half of the full Euler product $\prod_{p \in \mathcal{P}(X)} (1 + t_X(p) / \sqrt{p})$. -/
theorem half_prod_le_sum_Icc_tilted_div_sqrt :
    ∀ᶠ X : ℝ in atTop, ∀ {z : ℝ},
      Real.exp (3 * lambdaParam X * Real.log (Real.log (lambdaParam X))) ≤ z →
      (1 / 2 : ℝ) *
          ∏ p ∈ resonatorPrimes X, (1 + resonatorTiltedPrimeCoeff X p / Real.sqrt (p : ℝ)) ≤
        ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ) := by
  have hloglog_ge : ∀ᶠ X : ℝ in atTop,
      1 ≤ Real.log (Real.log (lambdaParam X)) ∧ 1 ≤ lambdaParam X :=
    ((Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_lambdaParam_atTop)).eventually_ge_atTop 1).and
      (tendsto_lambdaParam_atTop.eventually_ge_atTop 1)
  filter_upwards [eventually_lambda_interval_valid,
    tendsto_lambdaParam_atTop.eventually (eventually_log_le_rpow (r := 1 / 3) (by norm_num)),
    hloglog_ge] with X ⟨hℓ, h4, hle, h31⟩ h_log_le ⟨hlogℓ1, hL1⟩
  intro z hz
  classical
  let P := resonatorPrimes X
  let L := lambdaParam X
  let ℓ := Real.log L
  let β := ℓ ^ (-2 : ℝ)
  let g : ℕ → ℝ := fun p ↦ resonatorTiltedPrimeCoeff X p / Real.sqrt (p : ℝ)
  let S := sqfreeNumbersOfPrimes P
  have hP : ∀ p ∈ P, p.Prime := fun _ hp ↦ prime_of_mem_resonatorPrimes hp
  have hg_nn : ∀ p ∈ P, 0 ≤ g p := fun p _ ↦
    div_nonneg (resonatorTiltedPrimeCoeff_nonneg X p) (Real.sqrt_nonneg _)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hℓ_pos : 0 < ℓ := by linarith
  have hz0 : 0 < z := lt_of_lt_of_le (Real.exp_pos _) hz
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hℓ_pos (-2)
  have hβ_eq : β = (ℓ ^ 2)⁻¹ := by
    rw [show β = ℓ ^ (-2 : ℝ) from rfl, Real.rpow_neg hℓ_pos.le]; norm_cast
  have hsum_filter : ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ) =
      ∑ m ∈ S.filter (fun m : ℕ ↦ (m : ℝ) ≤ z), sqfreeMultR g m := by
    have hsub : S.filter (fun m : ℕ ↦ (m : ℝ) ≤ z) ⊆ Finset.Icc 1 ⌊z⌋₊ := fun m hm ↦ by
      rw [Finset.mem_filter] at hm
      exact Finset.mem_Icc.mpr ⟨pos_of_mem_sqfreeNumbersOfPrimes hP hm.1,
        (Nat.le_floor_iff hz0.le).mpr hm.2⟩
    refine (Finset.sum_subset hsub ?_).symm.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
    · intro m hm_Icc hm_not
      have hm_not_S : m ∉ S := fun hm_S ↦ hm_not (Finset.mem_filter.mpr
        ⟨hm_S, (Nat.le_floor_iff hz0.le).mp (Finset.mem_Icc.mp hm_Icc).2⟩)
      rw [resonatorTiltedCoeff_eq_zero_of_notMem_sqfreeNumbersOfPrimes X hm_not_S, zero_div]
    · rw [resonatorTiltedCoeff_def, sqfreeMultR_div_sqrt]
  have hsplit :
      (∑ m ∈ S.filter (fun m : ℕ ↦ (m : ℝ) ≤ z), sqfreeMultR g m) +
        ∑ m ∈ S.filter (fun m : ℕ ↦ z < (m : ℝ)), sqfreeMultR g m = ∏ p ∈ P, (1 + g p) := by
    have hflt : S.filter (fun m : ℕ ↦ z < (m : ℝ)) = S.filter (fun m : ℕ ↦ ¬ (m : ℝ) ≤ z) :=
      Finset.filter_congr fun _ _ ↦ not_le.symm
    rw [hflt, Finset.sum_filter_add_sum_filter_not S (fun m : ℕ ↦ (m : ℝ) ≤ z),
      sum_sqfreeNumbersOfPrimes_sqfreeMultR hP g]
  have hz_pow_le : z ^ (-β) ≤ Real.exp (-3 * L * β * Real.log ℓ) := by
    have hle1 := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hz (neg_nonpos.mpr hβ_pos.le)
    rw [← Real.exp_mul] at hle1; exact hle1.trans_eq (by congr 1; ring)
  have hprod_ratio : ∏ p ∈ P, (1 + g p * (p : ℝ) ^ β) ≤
      (∏ p ∈ P, (1 + g p)) * Real.exp (∑ p ∈ P, g p * ((p : ℝ) ^ β - 1)) := by
    have hden_pos : 0 < ∏ p ∈ P, (1 + g p) := Finset.prod_pos fun p hp ↦ by linarith [hg_nn p hp]
    rw [← div_le_iff₀' hden_pos, ← Finset.prod_div_distrib]
    calc ∏ p ∈ P, ((1 + g p * (p : ℝ) ^ β) / (1 + g p))
        ≤ ∏ p ∈ P, Real.exp (g p * ((p : ℝ) ^ β - 1)) := by
          refine Finset.prod_le_prod₀ (fun p hp ↦ div_nonneg (add_nonneg zero_le_one
            (mul_nonneg (hg_nn p hp) (Real.rpow_nonneg (Nat.cast_nonneg p) _)))
            (by linarith [hg_nn p hp])) fun p hp ↦ ?_
          have hpβ : 1 ≤ (p : ℝ) ^ β :=
            Real.one_le_rpow (by exact_mod_cast (hP p hp).one_le) hβ_pos.le
          have hne : 1 + g p ≠ 0 := by linarith [hg_nn p hp]
          rw [show (1 + g p * (p : ℝ) ^ β) / (1 + g p) =
            1 + g p * ((p : ℝ) ^ β - 1) / (1 + g p) by field_simp [hne]; ring]
          have hdiv_le : 1 + g p * ((p : ℝ) ^ β - 1) / (1 + g p) ≤
              1 + g p * ((p : ℝ) ^ β - 1) := by
            gcongr; exact div_le_self (mul_nonneg (hg_nn p hp) (sub_nonneg.mpr hpβ))
              (by linarith [hg_nn p hp])
          exact hdiv_le.trans (by simpa only [add_comm (1 : ℝ)] using Real.add_one_le_exp _)
      _ = Real.exp (∑ p ∈ P, g p * ((p : ℝ) ^ β - 1)) := (Real.exp_sum _ _).symm
  have hsum_exp : ∑ p ∈ P, g p * ((p : ℝ) ^ β - 1) ≤ 2 * L * β * Real.log ℓ := by
    have hterm : ∀ p ∈ P, g p * ((p : ℝ) ^ β - 1) ≤ 2 * L * β * (p : ℝ)⁻¹ := fun p hp ↦ by
      have hp_mem := mem_resonatorPrimes_iff.mp hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_mem.2.2.pos
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_mem.2.2.one_lt)
      have hlogp_le : Real.log (p : ℝ) ≤ ℓ ^ 2 := by
        simpa [Real.log_exp] using Real.log_le_log hp_pos hp_mem.2.1
      have hu1 : β * Real.log (p : ℝ) ≤ 1 := by
        rw [hβ_eq]; exact (mul_le_mul_of_nonneg_left hlogp_le (by positivity)).trans_eq
          (inv_mul_cancel₀ (pow_pos hℓ_pos 2).ne')
      have hpβ_sub : (p : ℝ) ^ β - 1 ≤ 2 * (β * Real.log (p : ℝ)) := by
        rw [Real.rpow_def_of_pos hp_pos, mul_comm]
        exact exp_sub_one_le_two_mul (mul_nonneg hβ_pos.le hlogp_pos.le) hu1
      have hg_le : g p ≤ L / ((p : ℝ) * Real.log (p : ℝ)) := by
        dsimp [g]; rw [← resonatorPrimeCoeff_div_sqrt_eq hp]
        exact div_le_div_of_nonneg_right (resonatorTiltedPrimeCoeff_le_resonatorPrimeCoeff X p)
          (Real.sqrt_nonneg _)
      calc g p * ((p : ℝ) ^ β - 1)
          ≤ (L / ((p : ℝ) * Real.log (p : ℝ))) * (2 * (β * Real.log (p : ℝ))) :=
            mul_le_mul hg_le hpβ_sub (sub_nonneg.mpr (Real.one_le_rpow
              (by exact_mod_cast hp_mem.2.2.one_le) hβ_pos.le)) (by positivity)
        _ = 2 * L * β * (p : ℝ)⁻¹ := by field_simp [hp_pos.ne', hlogp_pos.ne']
    calc ∑ p ∈ P, g p * ((p : ℝ) ^ β - 1)
        ≤ ∑ p ∈ P, 2 * L * β * (p : ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ = 2 * L * β * ∑ p ∈ P, (p : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * L * β * Real.log ℓ :=
          mul_le_mul_of_nonneg_left (resonatorPrimes_inv_le h4 hle hℓ_pos h31) (by positivity)
  have hexp_half : Real.exp (-3 * L * β * Real.log ℓ) *
      Real.exp (∑ p ∈ P, g p * ((p : ℝ) ^ β - 1)) ≤ 1 / 2 := by
    have hlog2_le : Real.log 2 ≤ L * β * Real.log ℓ := by
      have hℓ_sq : ℓ ^ 2 ≤ L ^ (2 / 3 : ℝ) := by
        calc ℓ ^ 2 ≤ (L ^ (1 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ hℓ_pos.le h_log_le 2
          _ = L ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_natCast (L ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hL_pos.le]; norm_num
      have hβ_ge : L ^ (-(2 / 3 : ℝ)) ≤ β := by
        rw [hβ_eq, Real.rpow_neg hL_pos.le]; exact inv_anti₀ (pow_pos hℓ_pos 2) hℓ_sq
      have hL_prod : L * L ^ (-(2 / 3 : ℝ)) = L ^ (1 / 3 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hL_pos]; congr 1; norm_num
      calc Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        _ ≤ L ^ (1 / 3 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
        _ = L * L ^ (-(2 / 3 : ℝ)) := hL_prod.symm
        _ ≤ L * β := mul_le_mul_of_nonneg_left hβ_ge hL_pos.le
        _ ≤ L * β * Real.log ℓ := le_mul_of_one_le_right (mul_nonneg hL_pos.le hβ_pos.le) hlogℓ1
    calc Real.exp (-3 * L * β * Real.log ℓ) * Real.exp (∑ p ∈ P, g p * ((p : ℝ) ^ β - 1))
        ≤ Real.exp (-3 * L * β * Real.log ℓ) * Real.exp (2 * L * β * Real.log ℓ) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_exp) (Real.exp_pos _).le
      _ = Real.exp (-(L * β * Real.log ℓ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (neg_le_neg hlog2_le)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  have hprod_nn : 0 ≤ ∏ p ∈ P, (1 + g p) := Finset.prod_nonneg fun p hp ↦ by linarith [hg_nn p hp]
  have htail_le_half : ∑ m ∈ S.filter (fun m : ℕ ↦ z < (m : ℝ)), sqfreeMultR g m ≤
      (1 / 2 : ℝ) * ∏ p ∈ P, (1 + g p) :=
    calc ∑ m ∈ S.filter (fun m : ℕ ↦ z < (m : ℝ)), sqfreeMultR g m
        ≤ z ^ (-β) * ∏ p ∈ P, (1 + g p * (p : ℝ) ^ β) :=
          sum_sqfreeNumbersOfPrimes_filter_gt_le hP hg_nn hβ_pos hz0
      _ ≤ Real.exp (-3 * L * β * Real.log ℓ) *
            ((∏ p ∈ P, (1 + g p)) * Real.exp (∑ p ∈ P, g p * ((p : ℝ) ^ β - 1))) :=
          mul_le_mul hz_pow_le hprod_ratio (Finset.prod_nonneg fun p hp ↦ add_nonneg zero_le_one
            (mul_nonneg (hg_nn p hp) (Real.rpow_nonneg (Nat.cast_nonneg p) _))) (Real.exp_pos _).le
      _ = (Real.exp (-3 * L * β * Real.log ℓ) *
            Real.exp (∑ p ∈ P, g p * ((p : ℝ) ^ β - 1))) * ∏ p ∈ P, (1 + g p) := by ring
      _ ≤ (1 / 2 : ℝ) * ∏ p ∈ P, (1 + g p) := mul_le_mul_of_nonneg_right hexp_half hprod_nn
  rw [hsum_filter]; linarith

/-- Asymptotic lower bound on the tilted finite Euler product for
`Papers.arxiv_2303_06739.resonatorTiltedPrimeCoeff`: for every $\varepsilon > 0$, eventually as
$X \to \infty$,
$\exp((1/2 - \varepsilon) \lambda(X) / \log \lambda(X)) \le
\prod_{p \in \mathcal{P}(X)} (1 + t_X(p) / \sqrt{p})$. -/
theorem eventually_exp_half_sub_le_prod_tilted {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      Real.exp ((1 / 2 - ε) * (lambdaParam X / Real.log (lambdaParam X))) ≤
        ∏ p ∈ resonatorPrimes X, (1 + resonatorTiltedPrimeCoeff X p / Real.sqrt (p : ℝ)) := by
  have hℓ_atTop : Tendsto (fun X : ℝ ↦ Real.log (lambdaParam X)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_lambdaParam_atTop
  have h_bracket : Tendsto (fun X : ℝ ↦ (1 - (2 * Real.log (lambdaParam X)) ^ (-2 : ℝ)) *
      (1 / 2 - (Real.log (lambdaParam X))⁻¹ - 11 / (2 * Real.log (lambdaParam X))) -
      10 / (8 * lambdaParam X * (Real.log (lambdaParam X)) ^ 2)) atTop (nhds (1 / 2)) := by
    have h1 : Tendsto (fun X : ℝ ↦ 1 - (2 * Real.log (lambdaParam X)) ^ (-2 : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
        (hℓ_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    have h2 : Tendsto (fun X : ℝ ↦ 1 / 2 - (Real.log (lambdaParam X))⁻¹ -
        11 / (2 * Real.log (lambdaParam X))) atTop (𝓝 (1 / 2)) := by
      simpa using (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hℓ_atTop)).sub
        ((tendsto_const_nhds (x := (11 : ℝ))).div_atTop
          (hℓ_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    have h3 : Tendsto
        (fun X : ℝ ↦ 10 / (8 * lambdaParam X * (Real.log (lambdaParam X)) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_lambdaParam_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 8)).atTop_mul_atTop₀
          ((tendsto_pow_atTop two_ne_zero).comp hℓ_atTop))
    simpa using (h1.mul h2).sub h3
  filter_upwards [eventually_lambda_interval_valid,
    h_bracket.eventually_const_le (by linarith : 1 / 2 - ε < 1 / 2)] with
    X ⟨hℓ, h4, hle, _⟩ hb_ge
  let P := resonatorPrimes X; let L := lambdaParam X; let ℓ := Real.log L
  have hℓ_pos : 0 < ℓ := by linarith
  have hL_pos : 0 < L := lambdaParam_pos_of_two_le_log hℓ
  have hprod_pos : 0 < ∏ p ∈ P, (1 + resonatorTiltedPrimeCoeff X p / Real.sqrt (p : ℝ)) :=
    Finset.prod_pos fun p _ ↦ by
      linarith [div_nonneg (resonatorTiltedPrimeCoeff_nonneg X p) (Real.sqrt_nonneg (p : ℝ))]
  rw [← Real.exp_log hprod_pos, Real.exp_le_exp, Real.log_prod fun p _ ↦ by
    linarith [div_nonneg (resonatorTiltedPrimeCoeff_nonneg X p) (Real.sqrt_nonneg (p : ℝ))]]
  have hterm_log : ∀ p ∈ P, (1 - (2 * ℓ) ^ (-2 : ℝ)) * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ))
      - (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ)) ^ 2 ≤
        Real.log (1 + resonatorTiltedPrimeCoeff X p / Real.sqrt (p : ℝ)) := fun p hp ↦ by
    let u := resonatorTiltedPrimeCoeff X p / Real.sqrt (p : ℝ)
    have hu_nn : 0 ≤ u := div_nonneg (resonatorTiltedPrimeCoeff_nonneg X p) (Real.sqrt_nonneg _)
    have hsub_sq := sub_sq_le_log_one_add (by linarith : -(1 / 2 : ℝ) ≤ u)
    have hr_bd : resonatorPrimeCoeff X p ≤ (2 * ℓ)⁻¹ := by
      have hp_mem := mem_resonatorPrimes_iff.mp hp
      have hlog_sq : Real.log (L ^ 2) = 2 * ℓ := by dsimp [ℓ]; rw [Real.log_pow]; norm_num
      have h2ℓ_le_logp : 2 * ℓ ≤ Real.log (p : ℝ) :=
        hlog_sq ▸ Real.log_le_log (sq_pos_of_pos hL_pos) hp_mem.1
      rw [resonatorPrimeCoeff_of_mem hp]
      calc L / (Real.sqrt (p : ℝ) * Real.log (p : ℝ)) ≤ L / (L * (2 * ℓ)) :=
            div_le_div_of_nonneg_left hL_pos.le (mul_pos hL_pos (by linarith))
              (mul_le_mul (Real.le_sqrt_of_sq_le hp_mem.1) h2ℓ_le_logp (by linarith)
                (Real.sqrt_nonneg _))
        _ = (2 * ℓ)⁻¹ := by field_simp [hL_pos.ne', hℓ_pos.ne']
    have hr_sq_le : (resonatorPrimeCoeff X p) ^ 2 ≤ (2 * ℓ) ^ (-2 : ℝ) := by
      have hsq := pow_le_pow_left₀ (resonatorPrimeCoeff_nonneg X p) hr_bd 2
      rwa [inv_pow, ← Real.rpow_natCast (2 * ℓ) 2, ← Real.rpow_neg (by linarith)] at hsq
    have hinv_ge : 1 - (2 * ℓ) ^ (-2 : ℝ) ≤ (1 + (resonatorPrimeCoeff X p) ^ 2)⁻¹ := by
      have h2 : 1 - (resonatorPrimeCoeff X p) ^ 2 ≤ (1 + (resonatorPrimeCoeff X p) ^ 2)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg ((resonatorPrimeCoeff X p) ^ 2)]
      linarith
    have hu_ge : (1 - (2 * ℓ) ^ (-2 : ℝ)) * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ)) ≤ u := by
      have hu_eq : u = (1 + (resonatorPrimeCoeff X p) ^ 2)⁻¹ *
          (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ)) := by
        dsimp [u]; rw [resonatorTiltedPrimeCoeff_def]; ring
      rw [hu_eq]
      exact mul_le_mul_of_nonneg_right hinv_ge
        (div_nonneg (resonatorPrimeCoeff_nonneg X p) (Real.sqrt_nonneg _))
    have hu_sq_le : u ^ 2 ≤ (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hu_nn (div_le_div_of_nonneg_right
        (resonatorTiltedPrimeCoeff_le_resonatorPrimeCoeff X p) (Real.sqrt_nonneg _)) 2
    linarith
  have h_sum_r_ge : L * ((2 * ℓ)⁻¹ - (ℓ ^ 2)⁻¹ - 22 / (2 * ℓ) ^ 2) ≤
      ∑ p ∈ P, resonatorPrimeCoeff X p / Real.sqrt (p : ℝ) := by
    have h_abs := (abs_le.mp (resonatorPrimes_one_div_mul_log_abs_le h4 hle)).1
    have hsum_eq : ∑ p ∈ P, resonatorPrimeCoeff X p / Real.sqrt (p : ℝ) =
        L * ∑ p ∈ P, ((p : ℝ) * Real.log (p : ℝ))⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [resonatorPrimeCoeff_div_sqrt_eq hp, div_eq_mul_inv]
    rw [hsum_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hL_pos.le
  have h_sum_r_sq_le :
      ∑ p ∈ P, (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ)) ^ 2 ≤ 10 / (2 * ℓ) ^ 3 := by
    have hsum_eq : ∑ p ∈ P, (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ)) ^ 2 =
        L ^ 2 * ∑ p ∈ P, ((p : ℝ) ^ 2 * (Real.log (p : ℝ)) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resonatorPrimes hp).pos
      rw [resonatorPrimeCoeff_of_mem hp, div_div, mul_comm (Real.sqrt (p : ℝ) * _), ← mul_assoc,
        Real.mul_self_sqrt hp_pos.le, div_pow, mul_pow, div_eq_mul_inv]
    rw [hsum_eq]
    calc L ^ 2 * ∑ p ∈ P, ((p : ℝ) ^ 2 * (Real.log (p : ℝ)) ^ 2)⁻¹
        ≤ L ^ 2 * (10 / (L ^ 2 * (2 * ℓ) ^ 3)) :=
          mul_le_mul_of_nonneg_left (resonatorPrimes_inv_sq_mul_log_sq_le h4 hle) (sq_nonneg _)
      _ = 10 / (2 * ℓ) ^ 3 := by field_simp [hL_pos.ne']
  have h_one_sub_nn : 0 ≤ 1 - (2 * ℓ) ^ (-2 : ℝ) := by
    have h_rpow : (2 * ℓ) ^ (-2 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg (by linarith)]; exact inv_le_one_of_one_le₀ (by norm_cast; nlinarith)
    linarith
  have h_alg : (L / ℓ) * ((1 - (2 * ℓ) ^ (-2 : ℝ)) * (1 / 2 - ℓ⁻¹ - 11 / (2 * ℓ)) -
      10 / (8 * L * ℓ ^ 2)) =
      (1 - (2 * ℓ) ^ (-2 : ℝ)) * (L * ((2 * ℓ)⁻¹ - (ℓ ^ 2)⁻¹ - 22 / (2 * ℓ) ^ 2)) -
        10 / (2 * ℓ) ^ 3 := by
    field_simp [hL_pos.ne', hℓ_pos.ne']; ring
  calc (1 / 2 - ε) * (L / ℓ)
      ≤ ((1 - (2 * ℓ) ^ (-2 : ℝ)) * (1 / 2 - ℓ⁻¹ - 11 / (2 * ℓ)) -
          10 / (8 * L * ℓ ^ 2)) * (L / ℓ) :=
        mul_le_mul_of_nonneg_right hb_ge (div_nonneg hL_pos.le hℓ_pos.le)
    _ = (1 - (2 * ℓ) ^ (-2 : ℝ)) * (L * ((2 * ℓ)⁻¹ - (ℓ ^ 2)⁻¹ - 22 / (2 * ℓ) ^ 2)) -
          10 / (2 * ℓ) ^ 3 := by rw [mul_comm, h_alg]
    _ ≤ (1 - (2 * ℓ) ^ (-2 : ℝ)) * (∑ p ∈ P, resonatorPrimeCoeff X p / Real.sqrt (p : ℝ)) -
          ∑ p ∈ P, (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ)) ^ 2 :=
        sub_le_sub (mul_le_mul_of_nonneg_left h_sum_r_ge h_one_sub_nn) h_sum_r_sq_le
    _ = ∑ p ∈ P, ((1 - (2 * ℓ) ^ (-2 : ℝ)) * (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ)) -
          (resonatorPrimeCoeff X p / Real.sqrt (p : ℝ)) ^ 2) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ ≤ ∑ p ∈ P, Real.log (1 + resonatorTiltedPrimeCoeff X p / Real.sqrt (p : ℝ)) :=
        Finset.sum_le_sum hterm_log

end TiltedEulerProduct

end Papers.arxiv_2303_06739
