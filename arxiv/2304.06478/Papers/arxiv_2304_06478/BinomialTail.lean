module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iddo Ben-Ari, Rinaldo B. Schinazi, "Can a
   single migrant per generation rescue a dying population?", arXiv:2304.06478,
   https://arxiv.org/abs/2304.06478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Perturbed Poisson Domination and Upper-Tail Estimates for Binomial Laws

This module develops the two binomial approximation and tail-bounding tools used in
Ben-Ari and Schinazi (`arXiv:2304.06478v1`):

1. **Perturbed Poisson domination (`μ_{r, ε}`)** in the subcritical regime `ρ < 1`: for
   `0 < r < 1` and `ε > 0` with `(1 + ε) r < 1`, the mass function
   $$\mu_{r, \varepsilon}(0) = (1 + \varepsilon) e^{-r} - \varepsilon, \qquad
     \mu_{r, \varepsilon}(k) = \frac{1 + \varepsilon}{k!} r^k e^{-r} \quad (k \ge 1)$$
   defines a probability distribution on `ℕ` with mean `(1 + ε) r < 1` that stochastically
   dominates `Bin(j, c j)` for all sufficiently large `j` when `lim_{k → ∞} k c(k) = ρ < r < 1`.
2. **Sharp upper-tail ratio and factorial bounds** for `Z_l ∼ Bin(l, p)` (`p < 1`, `0 ≤ k ≤ l`):
   $$\mathbb{P}(Z_l \ge k) - \mathbb{P}(Z_l = k)
     \le l p \, e^{l p} (1 - p)^{-l} \mathbb{P}(Z_l = k)$$
   and consequently
   $$\mathbb{P}(Z_l \ge k) \le \frac{(l p)^k}{k!} \bigl(1 + l p \, e^{l p} (1 - p)^{-l}\bigr).$$

## Main declarations

* `Papers.«arxiv-2304.06478».perturbedPoissonPMF`,
  `Papers.«arxiv-2304.06478».perturbedPoissonMeasure`: the perturbed Poisson mass function and
  measure `μ_{r, ε}` on `ℕ`, with positivity at `0` (`eps_lt_one_add_eps_mul_exp_neg`),
  normalization (`hasSum_perturbedPoissonPMF`, `isProbabilityMeasure_perturbedPoissonMeasure`), and
  mean `(1 + ε) r` (`hasSum_mul_perturbedPoissonPMF`, `integral_perturbedPoissonMeasure`).
* `Papers.«arxiv-2304.06478».exists_binomial_le_perturbedPoissonPMF`,
  `Papers.«arxiv-2304.06478».exists_hasLaw_binomial_le_perturbedPoissonPMF`: stochastic domination
  of `Bin(j, c j)` by `μ_{r, ε}` for `j ≥ J` when `lim_{k → ∞} k c(k) = ρ < 1` and `r ∈ (ρ, 1)`.
* `Papers.«arxiv-2304.06478».binomialTailFactor`: the amplification factor
  `f(l) = e^{l p} (1 - p)^{-l}`.
* `Papers.«arxiv-2304.06478».binomial_real_Ici_sub_singleton_le`,
  `Papers.«arxiv-2304.06478».hasLaw_binomial_Ici_sub_singleton_le`: upper-tail excess bound over
  the boundary atom `{k}`.
* `Papers.«arxiv-2304.06478».binomial_real_Ici_le`,
  `Papers.«arxiv-2304.06478».hasLaw_binomial_Ici_le`: factorial upper-tail bound for `Bin(l, p)`
  on `{k, k + 1, …}`.

## Source correspondence

* `main.tex`:
  * Section 2, lines 130–144 (`\mu_{\bar\rho, \epsilon}`): `perturbedPoissonPMF`,
    `perturbedPoissonMeasure`, `eps_lt_one_add_eps_mul_exp_neg`, `hasSum_perturbedPoissonPMF`,
    `isProbabilityMeasure_perturbedPoissonMeasure`, `hasSum_mul_perturbedPoissonPMF`,
    `integral_perturbedPoissonMeasure`.
  * Section 2 (`\label{lem:binomial_bound}`): `exists_binomial_le_perturbedPoissonPMF`,
    `exists_hasLaw_binomial_le_perturbedPoissonPMF`.
  * Section 6.1 (`\label{lem:bound}`): `binomialTailFactor`,
    `binomial_real_Ici_sub_singleton_le`, `hasLaw_binomial_Ici_sub_singleton_le`.
  * Section 6.1 (`\label{cor:binomial}`): `binomial_real_Ici_le`, `hasLaw_binomial_Ici_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_06478

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat BigOperators Topology unitInterval

/-! ### 1. The perturbed Poisson distribution `μ_{r, ε}` -/

/-- Probability mass function `μ_{r, ε}` on `ℕ`:
`μ_{r, ε}(0) = (1 + ε) e^{-r} - ε` and `μ_{r, ε}(k) = ((1 + ε) / k!) r^k e^{-r}` for `k ≥ 1`. -/
noncomputable def perturbedPoissonPMF (r ε : ℝ) : ℕ → ℝ
  | 0 => (1 + ε) * exp (-r) - ε
  | k + 1 => (1 + ε) * (exp (-r) * r ^ (k + 1) / ((k + 1)! : ℝ))

theorem perturbedPoissonPMF_def (r ε : ℝ) (k : ℕ) :
    perturbedPoissonPMF r ε k =
      match k with
      | 0 => (1 + ε) * exp (-r) - ε
      | m + 1 => (1 + ε) * (exp (-r) * r ^ (m + 1) / ((m + 1)! : ℝ)) := by
  cases k <;> rfl

@[simp, grind =]
theorem perturbedPoissonPMF_zero (r ε : ℝ) :
    perturbedPoissonPMF r ε 0 = (1 + ε) * exp (-r) - ε := by rfl

@[simp, grind =]
theorem perturbedPoissonPMF_succ (r ε : ℝ) (k : ℕ) :
    perturbedPoissonPMF r ε (k + 1) =
      (1 + ε) * (exp (-r) * r ^ (k + 1) / ((k + 1)! : ℝ)) := by rfl

/-- Formula for `perturbedPoissonPMF r ε k` at any positive integer `k ≥ 1`. -/
theorem perturbedPoissonPMF_of_pos (r ε : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    perturbedPoissonPMF r ε k = (1 + ε) * (exp (-r) * r ^ k / (k ! : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- For `r ≥ 0` and `k ≥ 1`, `μ_{r, ε}(k) = (1 + ε) Po(r)({k})`. -/
theorem perturbedPoissonPMF_eq_mul_poisson_of_pos {r ε : ℝ} (hr : 0 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    perturbedPoissonPMF r ε k = (1 + ε) * Po(Real.toNNReal r).real {k} := by
  rw [perturbedPoissonPMF_of_pos r ε hk, poissonMeasure_real_singleton, Real.coe_toNNReal r hr]

/-- Strict positivity of the atom at zero: when `0 < r`, `-1 < ε`, and `(1 + ε) r < 1`, one has
`ε < (1 + ε) e^{-r}`. -/
theorem eps_lt_one_add_eps_mul_exp_neg {r ε : ℝ} (hr : 0 < r) (hε : -1 < ε)
    (hprod : (1 + ε) * r < 1) : ε < (1 + ε) * exp (-r) := by
  have hexp : 1 - r < exp (-r) := by
    have h := add_one_lt_exp (neg_ne_zero.mpr hr.ne')
    linarith
  have h1 : 0 < 1 + ε := by linarith
  have hmul : (1 + ε) * (1 - r) < (1 + ε) * exp (-r) :=
    mul_lt_mul_of_pos_left hexp h1
  linarith

/-- Nonnegativity of `perturbedPoissonPMF r ε k` when `0 ≤ r`, `-1 ≤ ε`, and `(1 + ε) r ≤ 1`. -/
theorem perturbedPoissonPMF_nonneg {r ε : ℝ} (hr : 0 ≤ r) (hε : -1 ≤ ε)
    (hprod : (1 + ε) * r ≤ 1) (k : ℕ) : 0 ≤ perturbedPoissonPMF r ε k := by
  have h1 : 0 ≤ 1 + ε := by linarith
  cases k with
  | zero =>
    rw [perturbedPoissonPMF_zero]
    have hexp : 1 - r ≤ exp (-r) := by linarith [add_one_le_exp (-r)]
    have hmul : (1 + ε) * (1 - r) ≤ (1 + ε) * exp (-r) :=
      mul_le_mul_of_nonneg_left hexp h1
    linarith
  | succ m =>
    rw [perturbedPoissonPMF_succ]
    positivity

/-- The weights `perturbedPoissonPMF r ε` sum to `1` over `ℕ`. -/
theorem hasSum_perturbedPoissonPMF (r ε : ℝ) : HasSum (perturbedPoissonPMF r ε) 1 := by
  have hexp : HasSum (fun n : ℕ ↦ exp (-r) * r ^ n / (n ! : ℝ)) 1 := by
    convert (NormedSpace.expSeries_div_hasSum_exp r).mul_left (exp (-r)) using 1
    · ext n; rw [mul_div_assoc]
    · rw [← Real.exp_eq_exp_ℝ, ← exp_add, neg_add_cancel, exp_zero]
  rw [← hasSum_nat_add_iff' 1] at hexp ⊢
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
    mul_one, div_one, perturbedPoissonPMF_zero, perturbedPoissonPMF_succ] at hexp ⊢
  convert hexp.mul_left (1 + ε) using 1
  ring

@[simp]
theorem tsum_perturbedPoissonPMF (r ε : ℝ) : ∑' k : ℕ, perturbedPoissonPMF r ε k = 1 :=
  (hasSum_perturbedPoissonPMF r ε).tsum_eq

/-- The measure on `ℕ` with point masses `ENNReal.ofReal (perturbedPoissonPMF r ε k)`. -/
noncomputable def perturbedPoissonMeasure (r ε : ℝ) : Measure ℕ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (perturbedPoissonPMF r ε k) • Measure.dirac k

theorem perturbedPoissonMeasure_def (r ε : ℝ) :
    perturbedPoissonMeasure r ε =
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal (perturbedPoissonPMF r ε k) • Measure.dirac k := by
  rfl

@[simp, grind =]
theorem perturbedPoissonMeasure_singleton (r ε : ℝ) (k : ℕ) :
    perturbedPoissonMeasure r ε {k} = ENNReal.ofReal (perturbedPoissonPMF r ε k) := by
  rw [perturbedPoissonMeasure_def, Measure.sum_smul_dirac_singleton]

/-- Under `0 ≤ r`, `-1 ≤ ε`, and `(1 + ε) r ≤ 1`, `(perturbedPoissonMeasure r ε).real {k}` equals
`perturbedPoissonPMF r ε k`. -/
theorem perturbedPoissonMeasure_real_singleton {r ε : ℝ} (hr : 0 ≤ r) (hε : -1 ≤ ε)
    (hprod : (1 + ε) * r ≤ 1) (k : ℕ) :
    (perturbedPoissonMeasure r ε).real {k} = perturbedPoissonPMF r ε k := by
  rw [Measure.real, perturbedPoissonMeasure_singleton,
    ENNReal.toReal_ofReal (perturbedPoissonPMF_nonneg hr hε hprod k)]

/-- When `0 ≤ r`, `-1 ≤ ε`, and `(1 + ε) r ≤ 1`, `perturbedPoissonMeasure r ε` is a probability
measure on `ℕ`. -/
theorem isProbabilityMeasure_perturbedPoissonMeasure {r ε : ℝ} (hr : 0 ≤ r) (hε : -1 ≤ ε)
    (hprod : (1 + ε) * r ≤ 1) : IsProbabilityMeasure (perturbedPoissonMeasure r ε) :=
  (hasSum_perturbedPoissonPMF r ε).isProbabilityMeasure_sum_dirac
    (perturbedPoissonPMF_nonneg hr hε hprod)

/-- First moment series of `perturbedPoissonPMF r ε`: `∑_{k = 0}^∞ k μ_{r, ε}(k) = (1 + ε) r`. -/
theorem hasSum_mul_perturbedPoissonPMF (r ε : ℝ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * perturbedPoissonPMF r ε k) ((1 + ε) * r) := by
  have hexp : HasSum (fun m : ℕ ↦ exp (-r) * r ^ m / (m ! : ℝ)) 1 := by
    convert (NormedSpace.expSeries_div_hasSum_exp r).mul_left (exp (-r)) using 1
    · ext m; rw [mul_div_assoc]
    · rw [← Real.exp_eq_exp_ℝ, ← exp_add, neg_add_cancel, exp_zero]
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have hterm :
      (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * perturbedPoissonPMF r ε (m + 1)) =
        fun m : ℕ ↦ ((1 + ε) * r) * (exp (-r) * r ^ m / (m ! : ℝ)) := by
    ext m
    rw [perturbedPoissonPMF_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [hm1]
  rw [hterm]
  simpa only [mul_one] using hexp.mul_left ((1 + ε) * r)

/-- Expectation under `perturbedPoissonMeasure r ε` equals `(1 + ε) r`. -/
theorem integral_perturbedPoissonMeasure {r ε : ℝ} (hr : 0 ≤ r) (hε : -1 ≤ ε)
    (hprod : (1 + ε) * r ≤ 1) :
    ∫ k : ℕ, (k : ℝ) ∂perturbedPoissonMeasure r ε = (1 + ε) * r := by
  rw [perturbedPoissonMeasure_def, MeasureTheory.integral_sum_dirac (by simp)]
  have hcongr :
      (fun n : ℕ ↦ (ENNReal.ofReal (perturbedPoissonPMF r ε n)).toReal • (n : ℝ)) =
        fun n : ℕ ↦ (n : ℝ) * perturbedPoissonPMF r ε n := by
    ext n
    rw [ENNReal.toReal_ofReal (perturbedPoissonPMF_nonneg hr hε hprod n), smul_eq_mul, mul_comm]
  rw [hcongr, (hasSum_mul_perturbedPoissonPMF r ε).tsum_eq]

/-! ### 2. Binomial upper-tail domination by `μ_{r, ε}` (`\label{lem:binomial_bound}`) -/

private lemma descFactorial_le_mul_pow_one_sub {j k : ℕ} {p : ℝ} (hk : 1 ≤ k) (hkj : k ≤ j)
    (hp0 : 0 ≤ p) (hjp : (j : ℝ) * p ≤ 1) :
    (k ! : ℝ) * (j.choose k : ℝ) ≤ (j : ℝ) ^ k * (1 - p) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    simp [Nat.choose_one_right]
  | succ m ih =>
    have hmj : m + 1 ≤ j := by omega
    have hstep_nat : (m + 2)! * j.choose (m + 2) =
        ((m + 1)! * j.choose (m + 1)) * (j - (m + 1)) := by
      have hch := Nat.choose_succ_right_eq j (m + 1)
      calc
        (m + 2)! * j.choose (m + 2)
          = (m + 1)! * (j.choose (m + 2) * (m + 2)) := by rw [Nat.factorial_succ]; ring
        _ = (m + 1)! * (j.choose (m + 1) * (j - (m + 1))) := by rw [hch]
        _ = ((m + 1)! * j.choose (m + 1)) * (j - (m + 1)) := by ring
    have hstep : ((m + 2)! : ℝ) * (j.choose (m + 2) : ℝ) =
        (((m + 1)! : ℝ) * (j.choose (m + 1) : ℝ)) * ((j : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
      have hcast : (((m + 2)! * j.choose (m + 2) : ℕ) : ℝ) =
          ((((m + 1)! * j.choose (m + 1)) * (j - (m + 1)) : ℕ) : ℝ) := by rw [hstep_nat]
      push_cast [Nat.cast_sub hmj] at hcast ⊢
      linarith
    have hfactor : (j : ℝ) - ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) * (1 - p) := by
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    have hnonneg_sub : 0 ≤ (j : ℝ) - ((m + 1 : ℕ) : ℝ) := by
      exact sub_nonneg.mpr (by exact_mod_cast hmj)
    have h1p : 0 ≤ 1 - p := by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
      nlinarith
    rw [hstep]
    calc
      (((m + 1)! : ℝ) * (j.choose (m + 1) : ℝ)) * ((j : ℝ) - ((m + 1 : ℕ) : ℝ))
        ≤ ((j : ℝ) ^ (m + 1) * (1 - p) ^ m) * ((j : ℝ) * (1 - p)) :=
          mul_le_mul (ih hmj) hfactor hnonneg_sub (by positivity)
      _ = (j : ℝ) ^ (m + 2) * (1 - p) ^ (m + 1) := by ring

private lemma pow_mul_exp_neg_mono {a b : ℝ} {k : ℕ} (hk : 1 ≤ k) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : a ^ k * exp (-a) ≤ b ^ k * exp (-b) := by
  rcases eq_or_lt_of_le ha with rfl | hapos
  · rw [zero_pow (by omega), zero_mul]
    positivity
  have hbpos : 0 < b := hapos.trans_le hab
  have hdiv_le_one : a / b ≤ 1 := (div_le_one hbpos).mpr hab
  have hdiv_nonneg : 0 ≤ a / b := div_nonneg ha hbpos.le
  have hpow : (a / b) ^ k ≤ a / b := pow_le_of_le_one hdiv_nonneg hdiv_le_one (by omega)
  have hexp1 : a / b ≤ exp (a / b - 1) := by
    simpa [sub_add_cancel] using add_one_le_exp (a / b - 1)
  have hexp2 : exp (a / b - 1) ≤ exp (a - b) := by
    refine exp_le_exp.mpr ?_
    have hsub : b - a ≤ (b - a) / b := le_div_self (sub_nonneg.mpr hab) hbpos hb
    have hdiv_eq : (b - a) / b = 1 - a / b := by
      rw [sub_div, div_self hbpos.ne']
    linarith
  have hchain : (a / b) ^ k ≤ exp (a - b) := (hpow.trans hexp1).trans hexp2
  have hmul := mul_le_mul_of_nonneg_right hchain (show 0 ≤ b ^ k * exp (-a) by positivity)
  have hb_ne : b ^ k ≠ 0 := pow_ne_zero k hbpos.ne'
  calc
    a ^ k * exp (-a) = (a / b) ^ k * (b ^ k * exp (-a)) := by
      rw [div_pow]; field_simp [hb_ne]
    _ ≤ exp (a - b) * (b ^ k * exp (-a)) := hmul
    _ = b ^ k * (exp (a - b) * exp (-a)) := by ring
    _ = b ^ k * exp (-b) := by rw [← exp_add]; ring_nf

/-- **Binomial domination by `μ_{r, ε}`.** If `lim_{k → ∞} k c(k) = ρ < 1` and `r ∈ (ρ, 1)`, there
exist `ε > 0` (with `(1 + ε) r < 1`) and `J : ℕ+` such that for all `j ≥ J`,
`Bin(j, c j).real {0} ≥ μ_{r, ε}(0)` and `Bin(j, c j).real {k} ≤ μ_{r, ε}(k)` for all `k ≥ 1`. -/
theorem exists_binomial_le_perturbedPoissonPMF {c : ℕ+ → unitInterval} {ρ : ℝ≥0∞}
    (hρ : Tendsto (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) * (c k : ℝ))) atTop (𝓝 ρ))
    {r : ℝ} (hr_gt : ρ < ENNReal.ofReal r) (hr_lt : r < 1) :
    ∃ ε > 0, (1 + ε) * r < 1 ∧ ∃ J : ℕ+, ∀ j : ℕ+, J ≤ j →
      perturbedPoissonPMF r ε 0 ≤ Bin((j : ℕ), c j).real {0} ∧
        ∀ k : ℕ, 1 ≤ k → Bin((j : ℕ), c j).real {k} ≤ perturbedPoissonPMF r ε k := by
  have hr_pos : 0 < r := by
    by_contra hle
    push Not at hle
    simp [ENNReal.ofReal_of_nonpos hle] at hr_gt
  set ε : ℝ := (1 - r) / (2 * r)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hr_lt) (by positivity)
  have hprod_lt : (1 + ε) * r < 1 := by
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have heq : (1 + ε) * r = (1 + r) / 2 := by
      dsimp only [ε]
      field_simp [hr_ne]
      ring
    linarith
  refine ⟨ε, hε_pos, hprod_lt, ?_⟩
  -- Eventually `j * c j < r`, hence `j * c j ≤ r < 1` and `c j < r / j → 0`.
  have hev_r : ∀ᶠ j : ℕ+ in atTop, (j : ℝ) * (c j : ℝ) ≤ r := by
    filter_upwards [hρ.eventually_lt_const hr_gt] with j hj
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hj |>.le
  have hc_zero : Tendsto (fun j : ℕ+ ↦ (c j : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun j : ℕ+ ↦ r / (j : ℝ)) atTop (𝓝 0) := by
      have hcast : Tendsto (fun j : ℕ+ ↦ (j : ℝ)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        obtain ⟨n, hn⟩ := exists_nat_gt (max b 1)
        have hn_pos : 0 < n := by
          have h1 : (1 : ℝ) < (n : ℝ) := (le_max_right b 1).trans_lt hn
          exact_mod_cast (zero_lt_one.trans h1)
        refine ⟨⟨n, hn_pos⟩, fun j hj ↦ ?_⟩
        have hjn : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show n ≤ (j : ℕ) from hj)
        exact ((le_max_left b 1).trans hn.le).trans hjn
      exact tendsto_const_nhds.div_atTop hcast
    refine squeeze_zero' (Eventually.of_forall fun j ↦ (c j).2.1) ?_ hinv
    filter_upwards [hev_r] with j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr j.pos
    rwa [le_div_iff₀ hj_pos, mul_comm]
  have hev_eps : ∀ᶠ j : ℕ+ in atTop, (c j : ℝ) < 1 ∧ (1 - (c j : ℝ))⁻¹ ≤ 1 + ε := by
    have hlim : Tendsto (fun j : ℕ+ ↦ (1 - (c j : ℝ))⁻¹) atTop (𝓝 1) := by
      have h1 : Tendsto (fun j : ℕ+ ↦ 1 - (c j : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hc_zero
      simpa using h1.inv₀ (by norm_num)
    filter_upwards [hc_zero.eventually_lt_const one_pos,
      hlim.eventually_lt_const (lt_add_of_pos_right 1 hε_pos)] with j hj1 hj2
    exact ⟨hj1, hj2.le⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hev_r.and hev_eps)
  refine ⟨J, fun j hj ↦ ?_⟩
  obtain ⟨hjr, hjc1, hjinv⟩ := hJ j hj
  have hupper : ∀ k : ℕ, 1 ≤ k → Bin((j : ℕ), c j).real {k} ≤ perturbedPoissonPMF r ε k := by
    intro k hk
    by_cases hkj : k ≤ (j : ℕ)
    · rw [binomial_real_singleton, perturbedPoissonPMF_of_pos r ε hk]
      set p : ℝ := (c j : ℝ)
      have hp0 : 0 ≤ p := (c j).2.1
      have h1p_pos : 0 < 1 - p := sub_pos.mpr hjc1
      have hdesc := descFactorial_le_mul_pow_one_sub hk hkj hp0 (hjr.trans hr_lt.le)
      have hk_fac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hchoose_le :
          ((j : ℕ).choose k : ℝ) * p ^ k * (1 - p) ^ ((j : ℕ) - k) ≤
            (1 - p)⁻¹ * (((j : ℝ) * p) ^ k * (1 - p) ^ (j : ℕ) / (k ! : ℝ)) := by
        have hpow_combine :
            (1 - p) ^ (k - 1) * (1 - p) ^ ((j : ℕ) - k) = (1 - p)⁻¹ * (1 - p) ^ (j : ℕ) := by
          rw [← pow_add]
          have hsum : (k - 1) + ((j : ℕ) - k) + 1 = (j : ℕ) := by omega
          conv_rhs => rw [← hsum, pow_succ', inv_mul_cancel_left₀ h1p_pos.ne']
        have hprod_le :
            ((j : ℕ).choose k : ℝ) * p ^ k * (1 - p) ^ ((j : ℕ) - k) * (k ! : ℝ) ≤
              (1 - p)⁻¹ * (((j : ℝ) * p) ^ k * (1 - p) ^ (j : ℕ)) := by
          calc
            ((j : ℕ).choose k : ℝ) * p ^ k * (1 - p) ^ ((j : ℕ) - k) * (k ! : ℝ)
              = ((k ! : ℝ) * ((j : ℕ).choose k : ℝ)) * (p ^ k * (1 - p) ^ ((j : ℕ) - k)) := by
                  ring
            _ ≤ ((j : ℝ) ^ k * (1 - p) ^ (k - 1)) * (p ^ k * (1 - p) ^ ((j : ℕ) - k)) :=
                  mul_le_mul_of_nonneg_right hdesc (by positivity)
            _ = ((j : ℝ) * p) ^ k * ((1 - p) ^ (k - 1) * (1 - p) ^ ((j : ℕ) - k)) := by
                  rw [mul_pow]; ring
            _ = ((j : ℝ) * p) ^ k * ((1 - p)⁻¹ * (1 - p) ^ (j : ℕ)) := by rw [hpow_combine]
            _ = (1 - p)⁻¹ * (((j : ℝ) * p) ^ k * (1 - p) ^ (j : ℕ)) := by ring
        have hdiv := (le_div_iff₀ hk_fac_pos).mpr hprod_le
        simpa only [mul_div_assoc] using hdiv
      have hpow_exp : (1 - p) ^ (j : ℕ) ≤ exp (-((j : ℝ) * p)) := by
        have h1 : 1 - p ≤ exp (-p) := by linarith [add_one_le_exp (-p)]
        calc
          (1 - p) ^ (j : ℕ) ≤ (exp (-p)) ^ (j : ℕ) := pow_le_pow_left₀ h1p_pos.le h1 (j : ℕ)
          _ = exp (-((j : ℝ) * p)) := by rw [← exp_nat_mul]; ring_nf
      have hmono_lam :
          ((j : ℝ) * p) ^ k * exp (-((j : ℝ) * p)) ≤ r ^ k * exp (-r) :=
        pow_mul_exp_neg_mono hk (mul_nonneg (Nat.cast_nonneg _) hp0) hjr hr_lt.le
      calc
        ((j : ℕ).choose k : ℝ) * p ^ k * (1 - p) ^ ((j : ℕ) - k)
          ≤ (1 - p)⁻¹ * (((j : ℝ) * p) ^ k * (1 - p) ^ (j : ℕ) / (k ! : ℝ)) := hchoose_le
        _ ≤ (1 + ε) * (((j : ℝ) * p) ^ k * exp (-((j : ℝ) * p)) / (k ! : ℝ)) := by
              refine mul_le_mul hjinv ?_ (by positivity) (by linarith)
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_exp (by positivity)) hk_fac_pos.le
        _ ≤ (1 + ε) * (r ^ k * exp (-r) / (k ! : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by linarith)
              exact div_le_div_of_nonneg_right hmono_lam hk_fac_pos.le
        _ = (1 + ε) * (exp (-r) * r ^ k / (k ! : ℝ)) := by ring
    · have hgt : (j : ℕ) < k := Nat.lt_of_not_ge hkj
      rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hgt]
      simp only [Nat.cast_zero, zero_mul]
      exact perturbedPoissonPMF_nonneg hr_pos.le (by linarith) hprod_lt.le k
  refine ⟨?_, hupper⟩
  -- Deduce the lower bound at `k = 0` by subtracting `k ≥ 1` from total mass `1`.
  have hsum_bin : ∑ k ∈ Finset.Iic (j : ℕ), Bin((j : ℕ), c j).real {k} = 1 := by
    have h1 : ∫ _x : ℕ, (1 : ℝ) ∂Bin((j : ℕ), c j) = 1 := by simp
    rw [integral_binomial] at h1
    simpa only [binomial_real_singleton, smul_eq_mul, mul_one] using h1
  have hsplit :
      Bin((j : ℕ), c j).real {0} + ∑ k ∈ Finset.Icc 1 (j : ℕ), Bin((j : ℕ), c j).real {k} = 1 := by
    rw [← hsum_bin, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ']
    have hrange :
        ∑ x ∈ Finset.range (j : ℕ), Bin((j : ℕ), c j).real {x + 1} =
          ∑ k ∈ Finset.Icc 1 (j : ℕ), Bin((j : ℕ), c j).real {k} := by
      refine Finset.sum_bij (fun x _ ↦ x + 1) (fun x hx ↦ ?_)
        (fun a _ b _ h ↦ Nat.add_right_cancel h)
        (fun y hy ↦ ⟨y - 1, ?_, by rw [Finset.mem_Icc] at hy; omega⟩) (fun _ _ ↦ rfl)
      · rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_Icc] at hy; rw [Finset.mem_range]; omega
    rw [hrange, add_comm]
  have hsum_le :
      ∑ k ∈ Finset.Icc 1 (j : ℕ), Bin((j : ℕ), c j).real {k} ≤
        ∑ k ∈ Finset.Icc 1 (j : ℕ), perturbedPoissonPMF r ε k :=
    Finset.sum_le_sum fun k hk ↦ hupper k (Finset.mem_Icc.mp hk).1
  have hfin_le_tsum :
      perturbedPoissonPMF r ε 0 + ∑ k ∈ Finset.Icc 1 (j : ℕ), perturbedPoissonPMF r ε k ≤
        ∑' k : ℕ, perturbedPoissonPMF r ε k := by
    have hcomb :
        perturbedPoissonPMF r ε 0 + ∑ k ∈ Finset.Icc 1 (j : ℕ), perturbedPoissonPMF r ε k =
          ∑ k ∈ insert 0 (Finset.Icc 1 (j : ℕ)), perturbedPoissonPMF r ε k := by
      rw [Finset.sum_insert (by simp)]
    rw [hcomb]
    exact (hasSum_perturbedPoissonPMF r ε).summable.sum_le_tsum _ fun k _ ↦
      perturbedPoissonPMF_nonneg hr_pos.le (by linarith) hprod_lt.le k
  rw [tsum_perturbedPoissonPMF] at hfin_le_tsum
  linarith

/-- Random-variable formulation of `exists_binomial_le_perturbedPoissonPMF`. -/
theorem exists_hasLaw_binomial_le_perturbedPoissonPMF {c : ℕ+ → unitInterval} {ρ : ℝ≥0∞}
    (hρ : Tendsto (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) * (c k : ℝ))) atTop (𝓝 ρ))
    {r : ℝ} (hr_gt : ρ < ENNReal.ofReal r) (hr_lt : r < 1) :
    ∃ ε > 0, (1 + ε) * r < 1 ∧ ∃ J : ℕ+, ∀ (j : ℕ+), J ≤ j →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℕ},
        HasLaw Z Bin((j : ℕ), c j) P →
          perturbedPoissonPMF r ε 0 ≤ P.real {ω | Z ω = 0} ∧
            ∀ k : ℕ, 1 ≤ k → P.real {ω | Z ω = k} ≤ perturbedPoissonPMF r ε k := by
  obtain ⟨ε, hε, hprod, J, hJ⟩ := exists_binomial_le_perturbedPoissonPMF hρ hr_gt hr_lt
  refine ⟨ε, hε, hprod, J, fun j hj Ω _ P Z hZ ↦ ?_⟩
  obtain ⟨h0, hk⟩ := hJ j hj
  have hprob (m : ℕ) : P.real {ω | Z ω = m} = Bin((j : ℕ), c j).real {m} := by
    simp only [Measure.real]
    exact congrArg ENNReal.toReal (hZ.measure_eq (measurableSet_singleton m))
  exact ⟨by rw [hprob 0]; exact h0, fun k hk1 ↦ by rw [hprob k]; exact hk k hk1⟩

/-! ### 3. Sharp upper-tail bounds for `Bin(l, p)` (`\label{lem:bound}`, `\label{cor:binomial}`) -/

/-- The upper-tail amplification factor `f(l) = e^{l p} (1 - p)^{-l}` for `Bin(l, p)`. -/
noncomputable def binomialTailFactor (p : unitInterval) (l : ℕ) : ℝ :=
  exp ((l : ℝ) * (p : ℝ)) * ((1 - (p : ℝ)) ^ l)⁻¹

theorem binomialTailFactor_def (p : unitInterval) (l : ℕ) :
    binomialTailFactor p l = exp ((l : ℝ) * (p : ℝ)) * ((1 - (p : ℝ)) ^ l)⁻¹ := by rfl

/-- When `(p : ℝ) < 1`, `binomialTailFactor p l` is strictly positive (in fact `≥ 1`). -/
theorem one_le_binomialTailFactor {p : unitInterval} (hp : (p : ℝ) < 1) (l : ℕ) :
    1 ≤ binomialTailFactor p l := by
  rw [binomialTailFactor_def]
  have h1 : 1 ≤ exp ((l : ℝ) * (p : ℝ)) :=
    one_le_exp (mul_nonneg (Nat.cast_nonneg l) p.2.1)
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp
  have h1p_le : (1 - (p : ℝ)) ^ l ≤ 1 :=
    pow_le_one₀ h1p_pos.le (sub_le_self 1 p.2.1)
  have hinv : 1 ≤ ((1 - (p : ℝ)) ^ l)⁻¹ :=
    one_le_inv₀ (pow_pos h1p_pos l) |>.mpr h1p_le
  nlinarith

private lemma choose_upper_split {l k j : ℕ} (hkj : k + 1 ≤ j) :
    (l.choose j : ℝ) ≤
      (l.choose (k + 1) : ℝ) * (l : ℝ) ^ (j - (k + 1)) / ((j - (k + 1))! : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkj
  clear hkj
  rw [Nat.add_sub_cancel_left]
  have hdesc_le : l.descFactorial (k + 1 + m) ≤ l.descFactorial (k + 1) * l ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ, Nat.descFactorial_succ, pow_succ]
      calc
        (l - (k + 1 + m)) * l.descFactorial (k + 1 + m)
          ≤ l * (l.descFactorial (k + 1) * l ^ m) :=
            Nat.mul_le_mul (Nat.sub_le l _) ih
        _ = l.descFactorial (k + 1) * (l ^ m * l) := by ring
  have hfac_le : (k + 1)! * m ! ≤ (k + 1 + m)! := by
    have hch_pos : 1 ≤ (k + 1 + m).choose (k + 1) :=
      Nat.choose_pos (Nat.le_add_right (k + 1) m)
    have heq := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (k + 1) m)
    rw [Nat.add_sub_cancel_left] at heq
    calc
      (k + 1)! * m ! = 1 * ((k + 1)! * m !) := (one_mul _).symm
      _ ≤ (k + 1 + m).choose (k + 1) * ((k + 1)! * m !) := Nat.mul_le_mul_right _ hch_pos
      _ = (k + 1 + m)! := by linarith
  have hnat_ineq : l.choose (k + 1 + m) * ((k + 1)! * m !) ≤
      (l.choose (k + 1) * (k + 1)!) * l ^ m := by
    calc
      l.choose (k + 1 + m) * ((k + 1)! * m !)
        ≤ l.choose (k + 1 + m) * (k + 1 + m)! := Nat.mul_le_mul_left _ hfac_le
      _ = l.descFactorial (k + 1 + m) :=
            (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose l _).symm
      _ ≤ l.descFactorial (k + 1) * l ^ m := hdesc_le
      _ = (l.choose (k + 1) * (k + 1)!) * l ^ m := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
            ring
  have hreal_ineq :
      (l.choose (k + 1 + m) : ℝ) * (((k + 1)! : ℝ) * (m ! : ℝ)) ≤
        ((l.choose (k + 1) : ℝ) * ((k + 1)! : ℝ)) * (l : ℝ) ^ m := by
    exact_mod_cast hnat_ineq
  have hk1_pos : (0 : ℝ) < ((k + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hm_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [le_div_iff₀ hm_pos]
  nlinarith

/-- **Upper-tail excess bound (`\label{lem:bound}`).** For `0 ≤ k ≤ l` and `p : unitInterval` with
`(p : ℝ) < 1`,
`Bin(l, p).real (Set.Ici k) - Bin(l, p).real {k} ≤ l * p * f(l) * Bin(l, p).real {k}`
where `f(l) = binomialTailFactor p l = e^{l p} (1 - p)^{-l}`. -/
theorem binomial_real_Ici_sub_singleton_le {p : unitInterval} (hp : (p : ℝ) < 1)
    {l k : ℕ} (hkl : k ≤ l) :
    Bin(l, p).real (Set.Ici k) - Bin(l, p).real {k} ≤
      (l : ℝ) * (p : ℝ) * binomialTailFactor p l * Bin(l, p).real {k} := by
  have htail_sum :
      Bin(l, p).real (Set.Ici k) - Bin(l, p).real {k} =
        ∑ j ∈ Finset.Icc (k + 1) l, Bin(l, p).real {j} := by
    have hIci :
        Bin(l, p).real (Set.Ici k) = ∑ j ∈ Finset.Icc k l, Bin(l, p).real {j} := by
      have hind : ∫ x : ℕ, (Set.Ici k).indicator (fun _ ↦ (1 : ℝ)) x ∂Bin(l, p) =
          Bin(l, p).real (Set.Ici k) := by
        rw [integral_indicator_const _ .of_discrete, smul_eq_mul, mul_one]
      rw [← hind, integral_binomial]
      simp_rw [← binomial_real_singleton, smul_eq_mul]
      have hfilter :
          ∑ y ∈ Finset.Iic l,
              Bin(l, p).real {y} * (Set.Ici k).indicator (fun _ ↦ (1 : ℝ)) y =
            ∑ y ∈ (Finset.Iic l).filter (fun y ↦ k ≤ y), Bin(l, p).real {y} := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : k ≤ y <;> simp [Set.indicator, hy]
      rw [hfilter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext y
      simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc, and_comm]
    rw [hIci]
    have hins : Finset.Icc k l = insert k (Finset.Icc (k + 1) l) := by
      ext y
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hins, Finset.sum_insert (by simp)]
    ring
  rw [htail_sum]
  rcases eq_or_lt_of_le hkl with rfl | hk_lt
  · have hemp : Finset.Icc (k + 1) k = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    have hf : 0 ≤ binomialTailFactor p k :=
      zero_le_one.trans (one_le_binomialTailFactor hp k)
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hb0 : 0 ≤ Bin(k, p).real {k} := ENNReal.toReal_nonneg
    positivity
  -- Main case: `k + 1 ≤ l`.
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp
  have h1p_le1 : 1 - (p : ℝ) ≤ 1 := sub_le_self 1 hp0
  have hterm_le (j : ℕ) (hj : j ∈ Finset.Icc (k + 1) l) :
      Bin(l, p).real {j} ≤
        ((l.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1)) *
          (((l : ℝ) * (p : ℝ)) ^ (j - (k + 1)) / ((j - (k + 1))! : ℝ)) := by
    obtain ⟨hkj, _⟩ := Finset.mem_Icc.mp hj
    rw [binomial_real_singleton]
    have hpow1p : (1 - (p : ℝ)) ^ (l - j) ≤ 1 := pow_le_one₀ h1p_pos.le h1p_le1
    have hp_split : (p : ℝ) ^ j = (p : ℝ) ^ (k + 1) * (p : ℝ) ^ (j - (k + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hkj]
    calc
      (l.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (l - j)
        ≤ (l.choose j : ℝ) * (p : ℝ) ^ j * 1 :=
            mul_le_mul_of_nonneg_left hpow1p (by positivity)
      _ = (l.choose j : ℝ) * ((p : ℝ) ^ (k + 1) * (p : ℝ) ^ (j - (k + 1))) := by
            rw [mul_one, hp_split]
      _ ≤ ((l.choose (k + 1) : ℝ) * (l : ℝ) ^ (j - (k + 1)) / ((j - (k + 1))! : ℝ)) *
            ((p : ℝ) ^ (k + 1) * (p : ℝ) ^ (j - (k + 1))) :=
            mul_le_mul_of_nonneg_right (choose_upper_split hkj) (by positivity)
      _ = ((l.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1)) *
            (((l : ℝ) * (p : ℝ)) ^ (j - (k + 1)) / ((j - (k + 1))! : ℝ)) := by
            rw [mul_pow]; ring
  have hsum1 :
      ∑ j ∈ Finset.Icc (k + 1) l, Bin(l, p).real {j} ≤
        ((l.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1)) *
          ∑ j ∈ Finset.Icc (k + 1) l,
            ((l : ℝ) * (p : ℝ)) ^ (j - (k + 1)) / ((j - (k + 1))! : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm_le
  have hsum_exp :
      ∑ j ∈ Finset.Icc (k + 1) l,
          ((l : ℝ) * (p : ℝ)) ^ (j - (k + 1)) / ((j - (k + 1))! : ℝ) ≤
        exp ((l : ℝ) * (p : ℝ)) := by
    have hreindex :
        ∑ j ∈ Finset.Icc (k + 1) l,
            ((l : ℝ) * (p : ℝ)) ^ (j - (k + 1)) / ((j - (k + 1))! : ℝ) =
          ∑ m ∈ Finset.range (l - k), ((l : ℝ) * (p : ℝ)) ^ m / (m ! : ℝ) := by
      refine Finset.sum_bij (fun j _ ↦ j - (k + 1)) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
        (fun m hm ↦ ⟨k + 1 + m, ?_, by omega⟩) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
    rw [hreindex]
    exact Real.sum_le_exp_of_nonneg (mul_nonneg (Nat.cast_nonneg l) hp0) (l - k)
  -- Relate `l.choose (k + 1) * p ^ (k + 1)` to `l * p * (1 - p)^{-l} * Bin(l, p).real {k}`.
  have hchoose_rel :
      (l.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) ≤
        (l : ℝ) * (p : ℝ) * ((1 - (p : ℝ)) ^ l)⁻¹ * Bin(l, p).real {k} := by
    rw [binomial_real_singleton]
    have hch_nat := Nat.choose_succ_right_eq l k
    have hch_real : (l.choose (k + 1) : ℝ) * (k + 1 : ℝ) =
        (l.choose k : ℝ) * ((l : ℝ) - (k : ℝ)) := by
      have hcast : ((l.choose (k + 1) * (k + 1) : ℕ) : ℝ) =
          ((l.choose k * (l - k) : ℕ) : ℝ) := by rw [hch_nat]
      push_cast [Nat.cast_sub hk_lt.le] at hcast
      exact hcast
    have hch_le : (l.choose (k + 1) : ℝ) ≤ (l : ℝ) * (l.choose k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hlk : (l : ℝ) - (k : ℝ) ≤ (l : ℝ) := sub_le_self _ (Nat.cast_nonneg k)
      have hprod_le : (l.choose (k + 1) : ℝ) * 1 ≤ (l.choose k : ℝ) * (l : ℝ) := by
        calc
          (l.choose (k + 1) : ℝ) * 1
            ≤ (l.choose (k + 1) : ℝ) * (k + 1 : ℝ) :=
                mul_le_mul_of_nonneg_left hk1 (Nat.cast_nonneg _)
          _ = (l.choose k : ℝ) * ((l : ℝ) - (k : ℝ)) := hch_real
          _ ≤ (l.choose k : ℝ) * (l : ℝ) :=
                mul_le_mul_of_nonneg_left hlk (Nat.cast_nonneg _)
      linarith
    have hpow_mono : (1 - (p : ℝ)) ^ l ≤ (1 - (p : ℝ)) ^ (l - k) :=
      pow_le_pow_of_le_one h1p_pos.le h1p_le1 (Nat.sub_le l k)
    have h1p_inv : 1 ≤ ((1 - (p : ℝ)) ^ l)⁻¹ * (1 - (p : ℝ)) ^ (l - k) := by
      have hpos_l : 0 < (1 - (p : ℝ)) ^ l := pow_pos h1p_pos l
      calc
        (1 : ℝ) = ((1 - (p : ℝ)) ^ l)⁻¹ * (1 - (p : ℝ)) ^ l :=
          (inv_mul_cancel₀ hpos_l.ne').symm
        _ ≤ ((1 - (p : ℝ)) ^ l)⁻¹ * (1 - (p : ℝ)) ^ (l - k) :=
          mul_le_mul_of_nonneg_left hpow_mono (inv_nonneg.mpr hpos_l.le)
    calc
      (l.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1)
        = (l.choose (k + 1) : ℝ) * ((p : ℝ) ^ (k + 1) * 1) := by ring
      _ ≤ ((l : ℝ) * (l.choose k : ℝ)) *
            ((p : ℝ) ^ (k + 1) * (((1 - (p : ℝ)) ^ l)⁻¹ * (1 - (p : ℝ)) ^ (l - k))) := by
            refine mul_le_mul hch_le ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left h1p_inv (by positivity)
      _ = (l : ℝ) * (p : ℝ) * ((1 - (p : ℝ)) ^ l)⁻¹ *
            ((l.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (l - k)) := by
            rw [pow_succ]; ring
  calc
    ∑ j ∈ Finset.Icc (k + 1) l, Bin(l, p).real {j}
      ≤ ((l.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1)) *
          ∑ j ∈ Finset.Icc (k + 1) l,
            ((l : ℝ) * (p : ℝ)) ^ (j - (k + 1)) / ((j - (k + 1))! : ℝ) := hsum1
    _ ≤ ((l : ℝ) * (p : ℝ) * ((1 - (p : ℝ)) ^ l)⁻¹ * Bin(l, p).real {k}) *
          exp ((l : ℝ) * (p : ℝ)) := by
          refine mul_le_mul hchoose_rel hsum_exp ?_ ?_
          · exact Finset.sum_nonneg fun _ _ ↦ by positivity
          · have hb0 : 0 ≤ Bin(l, p).real {k} := ENNReal.toReal_nonneg
            positivity
    _ = (l : ℝ) * (p : ℝ) * binomialTailFactor p l * Bin(l, p).real {k} := by
          rw [binomialTailFactor_def]; ring

/-- Random-variable formulation of `binomial_real_Ici_sub_singleton_le` (`\label{lem:bound}`). -/
theorem hasLaw_binomial_Ici_sub_singleton_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℕ} {p : unitInterval} (hp : (p : ℝ) < 1) {l k : ℕ} (hkl : k ≤ l)
    (hZ : HasLaw Z Bin(l, p) P) :
    P.real {ω | k ≤ Z ω} - P.real {ω | Z ω = k} ≤
      (l : ℝ) * (p : ℝ) * binomialTailFactor p l * P.real {ω | Z ω = k} := by
  have hIci : P.real {ω | k ≤ Z ω} = Bin(l, p).real (Set.Ici k) :=
    congrArg ENNReal.toReal (hZ.measure_eq (MeasurableSet.of_discrete : MeasurableSet (Set.Ici k)))
  have hsing : P.real {ω | Z ω = k} = Bin(l, p).real {k} :=
    congrArg ENNReal.toReal (hZ.measure_eq (measurableSet_singleton k))
  rw [hIci, hsing]
  exact binomial_real_Ici_sub_singleton_le hp hkl

private lemma binomial_real_singleton_le_pow_div_factorial (p : unitInterval) (l k : ℕ) :
    Bin(l, p).real {k} ≤ ((l : ℝ) * (p : ℝ)) ^ k / (k ! : ℝ) := by
  rw [binomial_real_singleton]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hpow1p : (1 - (p : ℝ)) ^ (l - k) ≤ 1 :=
    pow_le_one₀ h1p0 (sub_le_self 1 hp0)
  have hdesc : l.choose k * k ! ≤ l ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow l k
  have hch_le : (l.choose k : ℝ) ≤ (l : ℝ) ^ k / (k ! : ℝ) := by
    have hk_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast hdesc
  calc
    (l.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (l - k)
      ≤ (l.choose k : ℝ) * (p : ℝ) ^ k * 1 :=
          mul_le_mul_of_nonneg_left hpow1p (by positivity)
    _ ≤ ((l : ℝ) ^ k / (k ! : ℝ)) * (p : ℝ) ^ k := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right hch_le (by positivity)
    _ = ((l : ℝ) * (p : ℝ)) ^ k / (k ! : ℝ) := by rw [mul_pow]; ring

/-- **Factorial upper-tail bound (`\label{cor:binomial}`).** For `0 ≤ k ≤ l` and `p : unitInterval`
with `(p : ℝ) < 1`,
`Bin(l, p).real (Set.Ici k) ≤ ((l * p)^k / k!) * (1 + l * p * binomialTailFactor p l)`. -/
theorem binomial_real_Ici_le {p : unitInterval} (hp : (p : ℝ) < 1) {l k : ℕ} (hkl : k ≤ l) :
    Bin(l, p).real (Set.Ici k) ≤
      ((l : ℝ) * (p : ℝ)) ^ k / (k ! : ℝ) *
        (1 + (l : ℝ) * (p : ℝ) * binomialTailFactor p l) := by
  have hexcess := binomial_real_Ici_sub_singleton_le hp hkl
  have h1 :
      Bin(l, p).real (Set.Ici k) ≤
        Bin(l, p).real {k} * (1 + (l : ℝ) * (p : ℝ) * binomialTailFactor p l) := by
    linarith
  have hf_nn : 0 ≤ 1 + (l : ℝ) * (p : ℝ) * binomialTailFactor p l := by
    have hf : 0 ≤ binomialTailFactor p l :=
      zero_le_one.trans (one_le_binomialTailFactor hp l)
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    positivity
  exact h1.trans (mul_le_mul_of_nonneg_right
    (binomial_real_singleton_le_pow_div_factorial p l k) hf_nn)

/-- Random-variable formulation of `binomial_real_Ici_le` (`\label{cor:binomial}`). -/
theorem hasLaw_binomial_Ici_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℕ} {p : unitInterval} (hp : (p : ℝ) < 1) {l k : ℕ} (hkl : k ≤ l)
    (hZ : HasLaw Z Bin(l, p) P) :
    P.real {ω | k ≤ Z ω} ≤
      ((l : ℝ) * (p : ℝ)) ^ k / (k ! : ℝ) *
        (1 + (l : ℝ) * (p : ℝ) * binomialTailFactor p l) := by
  have hIci : P.real {ω | k ≤ Z ω} = Bin(l, p).real (Set.Ici k) :=
    congrArg ENNReal.toReal (hZ.measure_eq (MeasurableSet.of_discrete : MeasurableSet (Set.Ici k)))
  rw [hIci]
  exact binomial_real_Ici_le hp hkl

end Papers.arxiv_2304_06478
