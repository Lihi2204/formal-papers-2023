module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, Hye Kyung Kim,
   "Study on discrete degenerate Bell distributions with two parameters", arXiv:2304.05651,
   https://arxiv.org/abs/2304.05651. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.DegenerateStirlingSecond
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.GeneratingFunction

/-!
# Discrete Degenerate Bell Distributions: Definitions and Polynomial Identities

This file formalizes Section 1 and the first part of Section 2 of Taekyun Kim, Dae San Kim, and
Hye Kyung Kim, *"Study on discrete degenerate Bell distributions with two parameters"*
(`arXiv:2304.05651v1`).

We connect the paper's special-function and combinatorial objects to canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers (`degenerateDescFactorial`, `Real.degenerateExp`,
`Nat.stirlingSecond`, `Combinatorics.touchardBellPoly`, `degenerateStirlingSecond`,
`degenerateBellPoly`, `MeasureTheory.Measure`, and `ProbabilityTheory.HasLaw`) and prove:

* Equations (1)–(9) (`eq01`, `eq03`, `eq02`, `eq04`–`eq07`, `eq07-1`, `eq08`): Taylor series and
  limit identities for degenerate falling factorials $(x)_{n,\lambda}$, degenerate exponentials
  $e_\lambda^x(t)$ and $e_\lambda(t) = e_\lambda^1(t)$, Stirling numbers of the second kind
  $S_2(n, k)$, Bell polynomials $\phi_n(x)$, degenerate Stirling numbers of the second kind
  $S_{2,\lambda}(n, k)$, degenerate Bell polynomials $\phi_{n,\lambda}(x)$, and the binomial
  identity $\phi_{n,\lambda}(x + y) = \sum_{k=0}^n \binom{n}{k} \phi_{k,\lambda}(x)
  \phi_{n-k,\lambda}(y)$ (Equation (8), `eq07-1`).
* Equations (10)–(12) (`eq09`–`eq11`): the Dobiński-like formula
  $\phi_{n,\lambda}(x) = e^{-x} \sum_{k=0}^\infty \frac{(k)_{n,\lambda}}{k!} x^k$ and the
  degenerate Bell numbers $\phi_{n,\lambda} = \phi_{n,\lambda}(1) =
  \frac{1}{e} \sum_{k=0}^\infty \frac{(k)_{n,\lambda}}{k!}$.
* Equation (13) (`eq12`): the discrete degenerate Bell probability mass weights
  $p(k) = e^{-\alpha(e_\lambda(\theta)-1)} \frac{\theta^k}{k!} \phi_{k,\lambda}(\alpha)$,
  their normalization $\sum_{k=0}^\infty p(k) = 1$, the canonical measure
  `degenerateBellMeasure` on `ℕ`, the distribution predicate `HasDegenerateBellLaw`
  ($X \sim DB_\lambda(\alpha, \theta)$), nonnegativity on the canonical regimes $\lambda = 0$
  and $\lambda = 1/m$ ($m \in \mathbb{N}_{\ge 1}$), and a concrete sign-change witness at
  $\lambda = 3/4 \in (0, 1]$.

## Main declarations

* `Papers.«arxiv-2304.05651».degenerateExpOne` — the unit-exponent degenerate exponential
  $e_\lambda(t) = e_\lambda^1(t)$.
* `Papers.«arxiv-2304.05651».degenerateBellPoly_add` — Equation (8) (`eq07-1`) binomial identity for
  degenerate Bell polynomials.
* `Papers.«arxiv-2304.05651».hasSum_degenerateBellPoly_dobinski` and
  `Papers.«arxiv-2304.05651».degenerateBellPoly_eq_exp_neg_mul_tsum` — Equations (10)–(11)
  (`eq09`, `eq10`) Dobiński-like formula for $\phi_{n,\lambda}(x)$.
* `Papers.«arxiv-2304.05651».degenerateBellNumber` and
  `Papers.«arxiv-2304.05651».degenerateBellNumber_eq_inv_exp_mul_tsum` — Equation (12) (`eq11`)
  degenerate Bell numbers $\phi_{n,\lambda} = \phi_{n,\lambda}(1)$.
* `Papers.«arxiv-2304.05651».degenerateBellWeight` — Equation (13) (`eq12`) probability mass
  function $p(k) = e^{-\alpha(e_\lambda(\theta)-1)} \frac{\theta^k}{k!} \phi_{k,\lambda}(\alpha)$.
* `Papers.«arxiv-2304.05651».degenerateBellMeasure` — the discrete degenerate Bell measure
  $DB_\lambda(\alpha, \theta)$ on `ℕ`.
* `Papers.«arxiv-2304.05651».HasDegenerateBellLaw` — predicate for a random variable
  $X : \Omega \to \mathbb{N}$ following $DB_\lambda(\alpha, \theta)$ under $P$.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_05651

open Filter MeasureTheory ProbabilityTheory Real Combinatorics
open scoped ENNReal NNReal Nat Topology PowerSeries

/-! ### Section 1: Degenerate exponentials, Stirling numbers, and Bell polynomials -/

/-- The unit-exponent degenerate exponential $e_\lambda(t) = e_\lambda^1(t)$
(Equation (1), `main.tex:83`). -/
def degenerateExpOne (lam t : ℝ) : ℝ :=
  Real.degenerateExp lam 1 t

/-- Unfolding identity for `degenerateExpOne`. -/
theorem degenerateExpOne_def (lam t : ℝ) :
    degenerateExpOne lam t = Real.degenerateExp lam 1 t := (rfl)

@[simp, grind =]
theorem degenerateExpOne_zero_left (t : ℝ) :
    degenerateExpOne 0 t = Real.exp t := by
  simp [degenerateExpOne_def]

@[simp, grind =]
theorem degenerateExpOne_zero_right (lam : ℝ) :
    degenerateExpOne lam 0 = 1 := by
  simp [degenerateExpOne_def]

/-- At $\lambda = 1$, $e_1(t) = 1 + t$. -/
@[simp, grind =]
theorem degenerateExpOne_one_left (t : ℝ) :
    degenerateExpOne 1 t = 1 + t := by
  rw [degenerateExpOne_def, Real.degenerateExp_of_ne_zero one_ne_zero]
  simp

/-- Equation (1) (`main.tex:81-87`): for nonzero $\lambda \in \mathbb{R}$ and $|\lambda t| < 1$,
$e_\lambda^x(t) = (1 + \lambda t)^{x / \lambda} = \sum_{n=0}^\infty \frac{(x)_{n,\lambda}}{n!} t^n$.
-/
theorem hasSum_degenerateExp_eq01 {lam x t : ℝ} (hlam : lam ≠ 0) (ht : |lam * t| < 1) :
    Real.degenerateExp lam x t = (1 + lam * t) ^ (x / lam) ∧
      HasSum (fun n : ℕ ↦ degenerateDescFactorial lam x n * (t ^ n / (n.factorial : ℝ)))
        (Real.degenerateExp lam x t) :=
  ⟨Real.degenerateExp_of_ne_zero hlam x t, Real.hasSum_degenerateExp ht⟩

/-- Limit identity $\lim_{\lambda \to 0} (x)_{n,\lambda} = x^n$ (`main.tex:88`). -/
theorem tendsto_degenerateDescFactorial_zero (x : ℝ) (n : ℕ) :
    Tendsto (fun lam : ℝ ↦ degenerateDescFactorial lam x n) (𝓝 0) (𝓝 (x ^ n)) := by
  have hcont : Continuous (fun lam : ℝ ↦ degenerateDescFactorial lam x n) := by
    simp_rw [degenerateDescFactorial_def]
    fun_prop
  simpa [degenerateDescFactorial_zero_left] using hcont.tendsto 0

/-- Limit identity $\lim_{\lambda \to 1} (x)_{n,\lambda} = (x)_n$ (`main.tex:88-89`). -/
theorem tendsto_degenerateDescFactorial_one (x : ℝ) (n : ℕ) :
    Tendsto (fun lam : ℝ ↦ degenerateDescFactorial lam x n) (𝓝 1)
      (𝓝 ((descPochhammer ℝ n).eval x)) := by
  have hcont : Continuous (fun lam : ℝ ↦ degenerateDescFactorial lam x n) := by
    simp_rw [degenerateDescFactorial_def]
    fun_prop
  simpa [degenerateDescFactorial_one_left] using hcont.tendsto 1

/-- Equation (2) (`eq03`, `main.tex:94-98`): exponential generating series of the Stirling numbers
of the second kind $\frac{1}{k!}(e^t - 1)^k = \sum_{n=0}^\infty S_2(n, k) \frac{t^n}{n!}$. -/
theorem hasSum_stirlingSecond_eq03 (k : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (Nat.stirlingSecond n k : ℝ) * (t ^ n / (n.factorial : ℝ)))
      ((Real.exp t - 1) ^ k / (k.factorial : ℝ)) := by
  refine (Real.hasSum_stirlingSecond_div_factorial k t).congr_fun fun n ↦ ?_
  ring

/-- Equation (4) (`eq04`, `main.tex:106-110`): explicit Stirling-number expansion of the classical
Bell polynomials $\phi_n(x) = \sum_{k=0}^n S_2(n, k) x^k$. -/
theorem touchardBellPoly_eq_sum_stirlingSecond_eq04 (n : ℕ) (x : ℝ) :
    touchardBellPoly n x = ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) * x ^ k :=
  touchardBellPoly_def n x

/-- At $\lambda = 0$, the degenerate Bell polynomial $\phi_{n, 0}(x)$ reduces to the classical
Bell polynomial $\phi_n(x)$. -/
theorem degenerateBellPoly_zero_eq_touchardBellPoly (x : ℝ) (n : ℕ) :
    degenerateBellPoly (0 : ℝ) x n = touchardBellPoly n x := by
  rw [degenerateBellPoly_zero_left, touchardBellPoly_def]

/-- Equation (3) (`eq02`, `main.tex:100-104`): exponential generating series of the classical Bell
polynomials $e^{x(e^t - 1)} = \sum_{n=0}^\infty \phi_n(x) \frac{t^n}{n!}$. -/
theorem hasSum_touchardBellPoly_eq02 (x t : ℝ) :
    HasSum (fun n : ℕ ↦ touchardBellPoly n x * (t ^ n / (n.factorial : ℝ)))
      (Real.exp (x * (Real.exp t - 1))) := by
  have h := Real.hasSum_degenerateBellPoly (lam := 0) x (t := t) (by simp)
  rw [Real.degenerateExp_zero_left, one_mul] at h
  exact h.congr_fun fun n ↦ by rw [← degenerateBellPoly_zero_eq_touchardBellPoly]

/-- Equation (5) (`eq05`, `main.tex:112-116`): expansion of the degenerate falling factorial in
terms of the degenerate Stirling numbers of the second kind,
$(x)_{n,\lambda} = \sum_{k=0}^n S_{2,\lambda}(n, k) (x)_k$. -/
theorem degenerateDescFactorial_eq_sum_stirling_eq05 (lam x : ℝ) (n : ℕ) :
    degenerateDescFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k * (descPochhammer ℝ k).eval x :=
  degenerateDescFactorial_eq_sum_degenerateStirlingSecond lam x n

/-- Equation (6) (`eq06`, `main.tex:118-122`): convergent generating series of the degenerate
Stirling numbers of the second kind
$\frac{1}{k!}(e_\lambda(t) - 1)^k = \sum_{n=0}^\infty S_{2,\lambda}(n, k) \frac{t^n}{n!}$
for $|\lambda t| < 1$. -/
theorem hasSum_degenerateStirlingSecond_eq06 (lam : ℝ) (k : ℕ) {t : ℝ} (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ)))
      ((degenerateExpOne lam t - 1) ^ k / (k.factorial : ℝ)) := by
  rw [degenerateExpOne_def]
  have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp ht).1]
  have hdegpow : ∀ j : ℕ, (Real.degenerateExp lam 1 t) ^ j = Real.degenerateExp lam (j : ℝ) t := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, ← Real.degenerateExp_add _ _ _ hpos, Nat.cast_succ]
  have hbin : (Real.degenerateExp lam 1 t - 1) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) * Real.degenerateExp lam (j : ℝ) t := by
    rw [sub_eq_add_neg, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hdegpow]; ring
  have hsum : HasSum (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          (degenerateDescFactorial lam (j : ℝ) n * (t ^ n / (n.factorial : ℝ))))
      ((Real.degenerateExp lam 1 t - 1) ^ k) := by
    rw [hbin]
    exact hasSum_sum fun j _ ↦ (Real.hasSum_degenerateExp ht).mul_left _
  have hterm : (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          (degenerateDescFactorial lam (j : ℝ) n * (t ^ n / (n.factorial : ℝ)))) =
      fun n : ℕ ↦ (k.factorial : ℝ) *
        (degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ))) := by
    funext n
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← factorial_mul_degenerateStirlingSecond_eq_sum lam n k, mul_assoc]
  rw [hterm] at hsum
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simpa [mul_div_cancel_left₀ _ hk0] using hsum.div_const (k.factorial : ℝ)

/-- Limit identity $\lim_{\lambda \to 0} S_{2,\lambda}(n, k) = S_2(n, k)$ (`main.tex:123`). -/
theorem tendsto_degenerateStirlingSecond_zero_eq (n k : ℕ) :
    Tendsto (fun lam : ℝ ↦ degenerateStirlingSecond lam n k) (𝓝 0)
      (𝓝 (Nat.stirlingSecond n k : ℝ)) :=
  Real.tendsto_degenerateStirlingSecond_zero n k

/-- Equation (7) (`eq07`, `main.tex:125-129`): convergent exponential generating series of the
degenerate Bell polynomials
$e^{x(e_\lambda(t) - 1)} = \sum_{n=0}^\infty \phi_{n,\lambda}(x) \frac{t^n}{n!}$
for $|\lambda t| < 1$. -/
theorem hasSum_degenerateBellPoly_eq07 {lam : ℝ} (x : ℝ) {t : ℝ} (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateBellPoly lam x n * (t ^ n / (n.factorial : ℝ)))
      (Real.exp (x * (degenerateExpOne lam t - 1))) :=
  Real.hasSum_degenerateBellPoly x ht

/-- Equation (9) (`eq08`, `main.tex:137-141`): explicit representation of the degenerate Bell
polynomials $\phi_{n,\lambda}(x) = \sum_{k=0}^n S_{2,\lambda}(n, k) x^k$. -/
theorem degenerateBellPoly_eq_sum_stirling_eq08 (lam x : ℝ) (n : ℕ) :
    degenerateBellPoly lam x n =
      ∑ k ∈ Finset.range (n + 1), degenerateStirlingSecond lam n k * x ^ k :=
  degenerateBellPoly_def lam x n

/-! ### Equation (8) (`eq07-1`): Binomial identity for degenerate Bell polynomials -/

private lemma inv_factorial_mul_inv_factorial_mul_add (k m : ℕ) :
    (1 / (k.factorial : ℚ) * (1 / (m.factorial : ℚ))) * ((k + m).factorial : ℚ) =
      ((k + m).choose k : ℚ) := by
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hnat : (k + m).choose k * k.factorial * m.factorial = (k + m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m)
    rwa [Nat.add_sub_cancel_left] at h
  have hchoose : (((k + m).choose k : ℕ) : ℚ) * (k.factorial : ℚ) * (m.factorial : ℚ) =
      ((k + m).factorial : ℚ) := by
    exact_mod_cast hnat
  rw [← hchoose]
  field_simp [hk, hm]

/-- Binomial product identity for the formal exponential generating series of degenerate Stirling
numbers of the second kind:
$\mathrm{degStirlingSecondPow}(k) \cdot \mathrm{degStirlingSecondPow}(m) =
\binom{k+m}{k} \mathrm{degStirlingSecondPow}(k+m)$. -/
theorem degStirlingSecondPow_mul {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (k m : ℕ) :
    PowerSeries.degStirlingSecondPow R lam k * PowerSeries.degStirlingSecondPow R lam m =
      ((k + m).choose k : R) • PowerSeries.degStirlingSecondPow R lam (k + m) := by
  have h1 : PowerSeries.degStirlingSecondPow R lam k * PowerSeries.degStirlingSecondPow R lam m =
      algebraMap ℚ R (1 / (k.factorial : ℚ) * (1 / (m.factorial : ℚ))) •
        (PowerSeries.degExp lam 1 - 1) ^ (k + m) := by
    rw [PowerSeries.degStirlingSecondPow_eq_inv_factorial_smul,
      PowerSeries.degStirlingSecondPow_eq_inv_factorial_smul,
      smul_mul_smul_comm, ← pow_add, ← map_mul]
  rw [h1, PowerSeries.degExp_one_sub_one_pow lam (k + m), smul_smul,
    ← map_natCast (algebraMap ℚ R), ← map_mul, inv_factorial_mul_inv_factorial_mul_add,
    map_natCast]

/-- Vandermonde convolution identity for degenerate Stirling numbers of the second kind over any
commutative $\mathbb{Q}$-algebra $R$:
$\binom{k+m}{k} S_{2,\lambda}(n, k+m) =
\sum_{j=0}^n \binom{n}{j} S_{2,\lambda}(j, k) S_{2,\lambda}(n-j, m)$. -/
theorem choose_mul_degenerateStirlingSecond_add {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (n k m : ℕ) :
    ((k + m).choose k : R) * degenerateStirlingSecond lam n (k + m) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * degenerateStirlingSecond lam j k *
          degenerateStirlingSecond lam (n - j) m := by
  have hcoeff := congrArg (fun f : PowerSeries R ↦ (n.factorial : R) * PowerSeries.coeff n f)
    (degStirlingSecondPow_mul lam k m)
  have hfac_cancel (d : ℕ) (hd : (d.factorial : ℚ) ≠ 0) :
      (d.factorial : R) * algebraMap ℚ R (1 / (d.factorial : ℚ)) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_one_div_cancel hd, map_one]
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_degStirlingSecondPow, smul_eq_mul,
    ← mul_assoc, mul_comm (n.factorial : R) (((k + m).choose k : R)), mul_assoc,
    ← mul_assoc (n.factorial : R), hfac_cancel n hn0, one_mul] at hcoeff
  rw [← hcoeff, PowerSeries.coeff_mul, Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (n.factorial : R) * (PowerSeries.coeff i (PowerSeries.degStirlingSecondPow R lam k) *
      PowerSeries.coeff j (PowerSeries.degStirlingSecondPow R lam m)))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [PowerSeries.coeff_degStirlingSecondPow, PowerSeries.coeff_degStirlingSecondPow]
  have hchoose_rat : (n.factorial : ℚ) * (1 / (j.factorial : ℚ)) *
      (1 / ((n - j).factorial : ℚ)) = (n.choose j : ℚ) := by
    have h := inv_factorial_mul_inv_factorial_mul_add j (n - j)
    rw [Nat.add_sub_of_le hjn] at h
    linarith
  have hchoose_R : (n.factorial : R) * algebraMap ℚ R (1 / (j.factorial : ℚ)) *
      algebraMap ℚ R (1 / ((n - j).factorial : ℚ)) = (n.choose j : R) := by
    rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul, ← map_mul, hchoose_rat,
      map_natCast]
  calc
    (n.factorial : R) * ((algebraMap ℚ R (1 / (j.factorial : ℚ)) *
        degenerateStirlingSecond lam j k) *
      (algebraMap ℚ R (1 / ((n - j).factorial : ℚ)) *
        degenerateStirlingSecond lam (n - j) m))
      = ((n.factorial : R) * algebraMap ℚ R (1 / (j.factorial : ℚ)) *
          algebraMap ℚ R (1 / ((n - j).factorial : ℚ))) *
        degenerateStirlingSecond lam j k * degenerateStirlingSecond lam (n - j) m := by ring
    _ = (n.choose j : R) * degenerateStirlingSecond lam j k *
        degenerateStirlingSecond lam (n - j) m := by rw [hchoose_R]

/-- Equation (8) (`eq07-1`, `main.tex:131-135`): the binomial identity for degenerate Bell
polynomials over any commutative $\mathbb{Q}$-algebra $R$,
$\phi_{n,\lambda}(x + y) = \sum_{k=0}^n \binom{n}{k} \phi_{k,\lambda}(x) \phi_{n-k,\lambda}(y)$. -/
theorem degenerateBellPoly_add {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x y : R) (n : ℕ) :
    degenerateBellPoly lam (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateBellPoly lam x k * degenerateBellPoly lam y (n - k) := by
  have hL : degenerateBellPoly lam (x + y) n =
      ∑ r ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (r + 1),
        ((r.choose k : R) * degenerateStirlingSecond lam n r) * (x ^ k * y ^ (r - k)) := by
    rw [degenerateBellPoly_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hL, Finset.sum_sigma']
  have hbij :
      ∑ p ∈ (Finset.range (n + 1)).sigma (fun r ↦ Finset.range (r + 1)),
          ((p.1.choose p.2 : R) * degenerateStirlingSecond lam n p.1) *
            (x ^ p.2 * y ^ (p.1 - p.2)) =
        ∑ q ∈ (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)),
          if q.1 + q.2 ≤ n then
            (((q.1 + q.2).choose q.1 : R) * degenerateStirlingSecond lam n (q.1 + q.2)) *
              (x ^ q.1 * y ^ q.2)
          else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hr, hk⟩
      rw [Finset.mem_range] at hr hk
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_sigma.mp hp₁ with ⟨_, hk₁⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨_, hk₂⟩
      rw [Finset.mem_range] at hk₁ hk₂
      have h1 : p₁.2 = p₂.2 := (Prod.ext_iff.mp heq).1
      have h2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := (Prod.ext_iff.mp heq).2
      have hle₁ : p₁.2 ≤ p₁.1 := Nat.lt_succ_iff.mp hk₁
      have hle₂ : p₂.2 ≤ p₂.1 := Nat.lt_succ_iff.mp hk₂
      have hf : p₁.1 = p₂.1 := by omega
      exact Sigma.ext hf (heq_of_eq h1)
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
      refine ⟨⟨q.1 + q.2, q.1⟩, ?_, by ext <;> simp⟩
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
      dsimp only
      omega
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨_, hk⟩
      rw [Finset.mem_range] at hk
      have hadd : p.2 + (p.1 - p.2) = p.1 := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hk)
      simp [hadd]
  have hdrop :
      ∑ q ∈ (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)),
          (if q.1 + q.2 ≤ n then
            (((q.1 + q.2).choose q.1 : R) * degenerateStirlingSecond lam n (q.1 + q.2)) *
              (x ^ q.1 * y ^ q.2)
          else 0) =
        ∑ q ∈ (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)),
          (((q.1 + q.2).choose q.1 : R) * degenerateStirlingSecond lam n (q.1 + q.2)) *
            (x ^ q.1 * y ^ q.2) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with hle
    · rfl
    · rw [degenerateStirlingSecond_eq_zero_of_lt lam (by omega), mul_zero, zero_mul]
  rw [hbij, hdrop, Finset.sum_product]
  simp_rw [choose_mul_degenerateStirlingSecond_add lam n, Finset.sum_mul]
  calc
    ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * degenerateStirlingSecond lam j k *
          degenerateStirlingSecond lam (n - j) m * (x ^ k * y ^ m)
      = ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
          (n.choose j : R) * degenerateStirlingSecond lam j k *
            degenerateStirlingSecond lam (n - j) m * (x ^ k * y ^ m) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    _ = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
          (n.choose j : R) * degenerateStirlingSecond lam j k *
            degenerateStirlingSecond lam (n - j) m * (x ^ k * y ^ m) := Finset.sum_comm
    _ = ∑ j ∈ Finset.range (n + 1), (n.choose j : R) *
          (∑ k ∈ Finset.range (n + 1), degenerateStirlingSecond lam j k * x ^ k) *
          (∑ m ∈ Finset.range (n + 1), degenerateStirlingSecond lam (n - j) m * y ^ m) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ∑ j ∈ Finset.range (n + 1),
          (n.choose j : R) * degenerateBellPoly lam x j * degenerateBellPoly lam y (n - j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : ∑ k ∈ Finset.range (n + 1), degenerateStirlingSecond lam j k * x ^ k =
            degenerateBellPoly lam x j := by
          rw [degenerateBellPoly_def]
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
          rw [Finset.mem_range, not_lt] at hk
          rw [degenerateStirlingSecond_eq_zero_of_lt lam (by omega), zero_mul]
        have h2 : ∑ m ∈ Finset.range (n + 1), degenerateStirlingSecond lam (n - j) m * y ^ m =
            degenerateBellPoly lam y (n - j) := by
          rw [degenerateBellPoly_def]
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
          rw [Finset.mem_range, not_lt] at hm
          rw [degenerateStirlingSecond_eq_zero_of_lt lam (by omega), zero_mul]
        rw [h1, h2]

/-! ### Section 2: Dobiński-like formula and degenerate Bell numbers (Equations (10)–(12)) -/

private lemma eval_natCast_descPochhammer_real (j r : ℕ) :
    (descPochhammer ℝ r).eval (j : ℝ) = (r.factorial : ℝ) * (j.choose r : ℝ) := by
  have heval : (descPochhammer ℝ r).eval (j : ℝ) = (j.descFactorial r : ℝ) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_natCast, ih, Nat.descFactorial_succ]
      by_cases hrj : r ≤ j
      · rw [Nat.cast_mul, Nat.cast_sub hrj]
        ring
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : j < r), mul_zero, Nat.cast_zero,
          zero_mul]
  rw [heval, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

private lemma hasSum_descPochhammer_div_factorial_mul_pow (x : ℝ) (l : ℕ) :
    HasSum (fun k : ℕ ↦ (descPochhammer ℝ l).eval (k : ℝ) / (k.factorial : ℝ) * x ^ k)
      (Real.exp x * x ^ l) := by
  let f : ℕ → ℝ := fun k ↦ (descPochhammer ℝ l).eval (k : ℝ) / (k.factorial : ℝ) * x ^ k
  have hinit : ∑ k ∈ Finset.range l, f k = 0 := Finset.sum_eq_zero fun k hk ↦ by
    dsimp only [f]
    rw [eval_natCast_descPochhammer_real, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
    simp
  have hexp : HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hshift :
      HasSum (fun m : ℕ ↦ f (m + l)) (Real.exp x * x ^ l - ∑ k ∈ Finset.range l, f k) := by
    rw [hinit, sub_zero]
    refine (hexp.mul_right (x ^ l)).congr_fun fun m ↦ ?_
    dsimp only [f]
    have hfac : ((m + l).factorial : ℝ) =
        (l.factorial : ℝ) * ((m + l).choose l : ℝ) * (m.factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left l m)
      rw [Nat.add_sub_cancel] at h
      have hq : (((m + l).choose l * l.factorial * m.factorial : ℕ) : ℝ) =
          ((m + l).factorial : ℝ) := by exact_mod_cast h
      push_cast at hq
      linarith
    have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hch0 : ((m + l).choose l : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left l m)).ne'
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [eval_natCast_descPochhammer_real, hfac, pow_add]
    field_simp [hl0, hch0, hm0]
  exact (hasSum_nat_add_iff' l).mp hshift

/-- Equations (10)–(11) (`eq09`, `eq10`, `main.tex:181-192`): convergent Dobiński-like series
$e^{-x} \sum_{k=0}^\infty \frac{(k)_{n,\lambda}}{k!} x^k = \phi_{n,\lambda}(x)$ in `HasSum` form. -/
theorem hasSum_degenerateBellPoly_dobinski (lam x : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ Real.exp (-x) * (degenerateDescFactorial lam (k : ℝ) n /
        (k.factorial : ℝ) * x ^ k))
      (degenerateBellPoly lam x n) := by
  have hsum : HasSum (fun k : ℕ ↦ ∑ l ∈ Finset.range (n + 1), degenerateStirlingSecond lam n l *
        ((descPochhammer ℝ l).eval (k : ℝ) / (k.factorial : ℝ) * x ^ k))
      (∑ l ∈ Finset.range (n + 1), degenerateStirlingSecond lam n l * (Real.exp x * x ^ l)) :=
    hasSum_sum fun l _ ↦
      (hasSum_descPochhammer_div_factorial_mul_pow x l).mul_left (degenerateStirlingSecond lam n l)
  have hrhs : Real.exp (-x) *
      (∑ l ∈ Finset.range (n + 1), degenerateStirlingSecond lam n l * (Real.exp x * x ^ l)) =
      degenerateBellPoly lam x n := by
    rw [degenerateBellPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    calc
      Real.exp (-x) * (degenerateStirlingSecond lam n l * (Real.exp x * x ^ l))
        = (Real.exp (-x) * Real.exp x) * (degenerateStirlingSecond lam n l * x ^ l) := by ring
      _ = degenerateStirlingSecond lam n l * x ^ l := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hmul := hsum.mul_left (Real.exp (-x))
  rw [hrhs] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [degenerateDescFactorial_eq_sum_degenerateStirlingSecond, Finset.sum_div, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Equation (11) (`eq10`, `main.tex:188-192`): the Dobiński-like formula for the degenerate Bell
polynomials,
$\phi_{n,\lambda}(x) = e^{-x} \sum_{k=0}^\infty \frac{(k)_{n,\lambda}}{k!} x^k$. -/
theorem degenerateBellPoly_eq_exp_neg_mul_tsum (lam x : ℝ) (n : ℕ) :
    degenerateBellPoly lam x n =
      Real.exp (-x) *
        ∑' k : ℕ, degenerateDescFactorial lam (k : ℝ) n / (k.factorial : ℝ) * x ^ k := by
  rw [← tsum_mul_left, (hasSum_degenerateBellPoly_dobinski lam x n).tsum_eq]

/-- The degenerate Bell number $\phi_{n,\lambda} = \phi_{n,\lambda}(1)$
(Equation (12), `eq11`, `main.tex:194-199`). -/
def degenerateBellNumber (lam : ℝ) (n : ℕ) : ℝ :=
  degenerateBellPoly lam 1 n

/-- Unfolding identity for `degenerateBellNumber`. -/
theorem degenerateBellNumber_def (lam : ℝ) (n : ℕ) :
    degenerateBellNumber lam n = degenerateBellPoly lam 1 n := (rfl)

@[simp, grind =]
theorem degenerateBellNumber_zero (lam : ℝ) :
    degenerateBellNumber lam 0 = 1 := by
  simp [degenerateBellNumber_def]

@[simp, grind =]
theorem degenerateBellNumber_one (lam : ℝ) :
    degenerateBellNumber lam 1 = 1 := by
  simp [degenerateBellNumber_def]

/-- Equation (12) (`eq11`, `main.tex:194-199`) in `HasSum` form:
$\frac{1}{e} \sum_{k=0}^\infty \frac{(k)_{n,\lambda}}{k!} = \phi_{n,\lambda}$. -/
theorem hasSum_degenerateBellNumber_dobinski (lam : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (1 / Real.exp 1) *
        (degenerateDescFactorial lam (k : ℝ) n / (k.factorial : ℝ)))
      (degenerateBellNumber lam n) := by
  have h := hasSum_degenerateBellPoly_dobinski lam 1 n
  rw [← degenerateBellNumber_def, Real.exp_neg, ← one_div] at h
  simpa using h

/-- Equation (12) (`eq11`, `main.tex:194-199`): Dobiński-like formula for the degenerate Bell
numbers $\phi_{n,\lambda} = \phi_{n,\lambda}(1) =
\frac{1}{e} \sum_{k=0}^\infty \frac{(k)_{n,\lambda}}{k!}$. -/
theorem degenerateBellNumber_eq_inv_exp_mul_tsum (lam : ℝ) (n : ℕ) :
    degenerateBellNumber lam n =
      (1 / Real.exp 1) * ∑' k : ℕ, degenerateDescFactorial lam (k : ℝ) n / (k.factorial : ℝ) := by
  rw [← tsum_mul_left, (hasSum_degenerateBellNumber_dobinski lam n).tsum_eq]

/-! ### Nonnegativity on canonical parameter regimes and sign-change witness -/

/-- Whenever $(1)_{l,\lambda} \ge 0$ for all $l \ge 1$, the degenerate Stirling numbers of the
second kind $S_{2,\lambda}(n, k)$ are nonnegative for all $n, k \in \mathbb{N}$. -/
theorem degenerateStirlingSecond_nonneg_of_descFactorial_nonneg {lam : ℝ}
    (hdesc : ∀ l : ℕ, 0 ≤ degenerateDescFactorial lam 1 l) (n k : ℕ) :
    0 ≤ degenerateStirlingSecond lam n k := by
  rw [← partialBellPoly_degenerateDescFactorial_one lam n k, partialBellPoly_def]
  have hrat : (0 : ℝ) ≤ algebraMap ℚ ℝ ((n.factorial : ℚ) / (k.factorial : ℚ)) := by
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast]
    positivity
  refine mul_nonneg hrat (ordBellPoly_nonneg fun m _ _ ↦ ?_)
  have hm : (0 : ℝ) ≤ algebraMap ℚ ℝ (1 / (m.factorial : ℚ)) := by
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    positivity
  exact mul_nonneg hm (hdesc m)

/-- Whenever $(1)_{l,\lambda} \ge 0$ for all $l \in \mathbb{N}$ and $\alpha \ge 0$, the degenerate
Bell polynomials satisfy $\phi_{n,\lambda}(\alpha) \ge 0$ for all $n \in \mathbb{N}$. -/
theorem degenerateBellPoly_nonneg_of_descFactorial_nonneg {lam α : ℝ}
    (hdesc : ∀ l : ℕ, 0 ≤ degenerateDescFactorial lam 1 l) (hα : 0 ≤ α) (n : ℕ) :
    0 ≤ degenerateBellPoly lam α n := by
  rw [degenerateBellPoly_def]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (degenerateStirlingSecond_nonneg_of_descFactorial_nonneg hdesc n k)
      (pow_nonneg hα k)

/-- For $\lambda = 1 / m$ with $m \in \mathbb{N}$ ($m \ge 1$), every degenerate falling factorial
$(1)_{l, 1/m}$ is nonnegative (positive for $l \le m$ and $0$ for $l > m$). -/
theorem degenerateDescFactorial_inv_nat_nonneg (m l : ℕ) :
    0 ≤ degenerateDescFactorial (1 / (m : ℝ)) 1 l := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [degenerateDescFactorial_zero_left]
  · by_cases hlm : l ≤ m
    · rw [degenerateDescFactorial_def]
      refine Finset.prod_nonneg fun k hk ↦ ?_
      have hkm : (k : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast le_trans (Nat.le_of_lt (Finset.mem_range.mp hk)) hlm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hdiv : (k : ℝ) * (1 / (m : ℝ)) ≤ 1 := by
        rw [mul_one_div, div_le_iff₀ hm_pos, one_mul]
        exact hkm
      linarith
    · have hlt : m < l := not_le.mp hlm
      rw [degenerateDescFactorial_def]
      have hzero : 1 - (m : ℝ) * (1 / (m : ℝ)) = 0 := by
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        rw [mul_one_div_cancel hm0, sub_self]
      have hprod0 : ∏ k ∈ Finset.range l, (1 - (k : ℝ) * (1 / (m : ℝ))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hlt) hzero
      linarith

/-- For $\lambda = 1 / m$ ($m \in \mathbb{N}$) and $\alpha \ge 0$,
$\phi_{n, 1/m}(\alpha) \ge 0$ for all $n \in \mathbb{N}$. -/
theorem degenerateBellPoly_inv_nat_nonneg (m : ℕ) {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    0 ≤ degenerateBellPoly (1 / (m : ℝ)) α n :=
  degenerateBellPoly_nonneg_of_descFactorial_nonneg (degenerateDescFactorial_inv_nat_nonneg m) hα n

/-- Concrete sign-change witness in $\lambda \in (0, 1]$: at $\lambda = 3/4 \in (0, 1]$ and
$\alpha = 1/10 > 0$, $(1)_{3, 3/4} = -1/8 < 0$ and $\phi_{3, 3/4}(1/10) = -1/250 < 0$. -/
theorem degenerateBellPoly_three_quarters_neg_witness :
    (3 / 4 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∧
      degenerateDescFactorial (3 / 4 : ℝ) 1 3 = -1 / 8 ∧
      degenerateBellPoly (3 / 4 : ℝ) (1 / 10 : ℝ) 3 = -1 / 250 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · norm_num [degenerateDescFactorial_def, Finset.prod_range_succ]
  · norm_num [degenerateBellPoly_def, degenerateStirlingSecond_def, degenerateStirlingFirst_def,
      Nat.signedStirlingFirst_def, Nat.stirlingFirst, Nat.stirlingSecond, Finset.sum_range_succ]

/-! ### Equation (13) (`eq12`): Discrete degenerate Bell distribution -/

/-- The discrete degenerate Bell mass weight
$p(k) = e^{-\alpha(e_\lambda(\theta) - 1)} \frac{\theta^k}{k!} \phi_{k,\lambda}(\alpha)$
(Equation (13), `eq12`, `main.tex:203-207`). -/
def degenerateBellWeight (lam α θ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-α * (degenerateExpOne lam θ - 1)) * (θ ^ k / (k.factorial : ℝ)) *
    degenerateBellPoly lam α k

/-- Unfolding identity for `degenerateBellWeight`. -/
theorem degenerateBellWeight_def (lam α θ : ℝ) (k : ℕ) :
    degenerateBellWeight lam α θ k =
      Real.exp (-α * (degenerateExpOne lam θ - 1)) * (θ ^ k / (k.factorial : ℝ)) *
        degenerateBellPoly lam α k := (rfl)

@[simp, grind =]
theorem degenerateBellWeight_zero (lam α θ : ℝ) :
    degenerateBellWeight lam α θ 0 = Real.exp (-α * (degenerateExpOne lam θ - 1)) := by
  simp [degenerateBellWeight_def]

@[simp, grind =]
theorem degenerateBellWeight_one (lam α θ : ℝ) :
    degenerateBellWeight lam α θ 1 =
      Real.exp (-α * (degenerateExpOne lam θ - 1)) * θ * α := by
  simp [degenerateBellWeight_def]

/-- At $\lambda = 1$, the degenerate Bell weight reduces to the Poisson weight
$e^{-\alpha \theta} \frac{(\alpha \theta)^k}{k!}$. -/
theorem degenerateBellWeight_one_left (α θ : ℝ) (k : ℕ) :
    degenerateBellWeight 1 α θ k =
      Real.exp (-(α * θ)) * (α * θ) ^ k / (k.factorial : ℝ) := by
  rw [degenerateBellWeight_def, degenerateExpOne_one_left, degenerateBellPoly_one_left,
    add_sub_cancel_left, mul_pow, neg_mul]
  ring

/-- Normalization series $\sum_{k=0}^\infty p(k) = 1$ (`main.tex:210-215`)
for $|\lambda \theta| < 1$. -/
theorem hasSum_degenerateBellWeight {lam : ℝ} (α : ℝ) {θ : ℝ} (hθ : |lam * θ| < 1) :
    HasSum (degenerateBellWeight lam α θ) 1 := by
  have hbell := (hasSum_degenerateBellPoly_eq07 α hθ).mul_left
    (Real.exp (-α * (degenerateExpOne lam θ - 1)))
  have hcancel :
      Real.exp (-α * (degenerateExpOne lam θ - 1)) *
        Real.exp (α * (degenerateExpOne lam θ - 1)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [hcancel] at hbell
  refine hbell.congr_fun fun k ↦ ?_
  rw [degenerateBellWeight_def]
  ring

/-- `tsum` normalization $\sum_{k=0}^\infty p(k) = 1$ (`main.tex:210-215`)
for $|\lambda \theta| < 1$. -/
theorem tsum_degenerateBellWeight {lam : ℝ} (α : ℝ) {θ : ℝ} (hθ : |lam * θ| < 1) :
    ∑' k : ℕ, degenerateBellWeight lam α θ k = 1 :=
  (hasSum_degenerateBellWeight α hθ).tsum_eq

/-- For $\lambda = 1 / m$ ($m \in \mathbb{N}$) and $\alpha \ge 0, \theta \ge 0$, every degenerate
Bell weight $p(k)$ is nonnegative. -/
theorem degenerateBellWeight_inv_nat_nonneg (m : ℕ) {α θ : ℝ} (hα : 0 ≤ α) (hθ : 0 ≤ θ) (k : ℕ) :
    0 ≤ degenerateBellWeight (1 / (m : ℝ)) α θ k := by
  rw [degenerateBellWeight_def]
  refine mul_nonneg (mul_nonneg (Real.exp_nonneg _) ?_) (degenerateBellPoly_inv_nat_nonneg m hα k)
  exact div_nonneg (pow_nonneg hθ k) (Nat.cast_nonneg _)

/-- The discrete degenerate Bell measure $DB_\lambda(\alpha, \theta)$ on `ℕ`, defined as the
weighted sum of Dirac masses $\sum_{k=0}^\infty p(k)\, \delta_k$ (`main.tex:202-208`). -/
def degenerateBellMeasure (lam α θ : ℝ) : Measure ℕ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (degenerateBellWeight lam α θ k) • Measure.dirac k

/-- Unfolding identity for `degenerateBellMeasure`. -/
theorem degenerateBellMeasure_def (lam α θ : ℝ) :
    degenerateBellMeasure lam α θ =
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (degenerateBellWeight lam α θ k) • Measure.dirac k := (rfl)

@[simp, grind =]
theorem degenerateBellMeasure_singleton (lam α θ : ℝ) (k : ℕ) :
    degenerateBellMeasure lam α θ {k} = ENNReal.ofReal (degenerateBellWeight lam α θ k) := by
  rw [degenerateBellMeasure_def, Measure.sum_smul_dirac_singleton]

/-- Real singleton evaluation of `degenerateBellMeasure` when the weight is nonnegative. -/
theorem degenerateBellMeasure_real_singleton {lam α θ : ℝ} {k : ℕ}
    (hk : 0 ≤ degenerateBellWeight lam α θ k) :
    (degenerateBellMeasure lam α θ).real {k} = degenerateBellWeight lam α θ k := by
  rw [measureReal_def, degenerateBellMeasure_singleton, ENNReal.toReal_ofReal hk]

/-- When $|\lambda \theta| < 1$ and the mass weights $p(k)$ are nonnegative,
`degenerateBellMeasure lam α θ` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_degenerateBellMeasure {lam α θ : ℝ}
    (hθ : |lam * θ| < 1) (hnonneg : ∀ k : ℕ, 0 ≤ degenerateBellWeight lam α θ k) :
    IsProbabilityMeasure (degenerateBellMeasure lam α θ) :=
  (hasSum_degenerateBellWeight α hθ).isProbabilityMeasure_sum_dirac hnonneg

/-- At $\lambda = 1$ with $\alpha \ge 0, \theta \ge 0$, `degenerateBellMeasure 1 α θ` coincides
with the canonical Poisson measure `poissonMeasure (Real.toNNReal (α * θ))`. -/
theorem degenerateBellMeasure_one_eq_poissonMeasure {α θ : ℝ} (hα : 0 ≤ α) (hθ : 0 ≤ θ) :
    degenerateBellMeasure 1 α θ = poissonMeasure (Real.toNNReal (α * θ)) := by
  apply Measure.ext_of_singleton
  intro k
  have hαθ : 0 ≤ α * θ := mul_nonneg hα hθ
  rw [degenerateBellMeasure_singleton, poissonMeasure_singleton,
    degenerateBellWeight_one_left α θ k, Real.coe_toNNReal (α * θ) hαθ]

/-- Predicate $X \sim DB_\lambda(\alpha, \theta)$ (`main.tex:202-208`): a discrete random variable
$X : \Omega \to \mathbb{N}$ on a probability space $(\Omega, P)$ has the degenerate Bell
distribution with parameters $(\alpha, \theta)$ at parameter $\lambda$ if $|\lambda \theta| < 1$,
its probability mass weights are nonnegative, and $X$ has law `degenerateBellMeasure lam α θ`
under $P$. -/
structure HasDegenerateBellLaw {Ω : Type*} [MeasurableSpace Ω] (lam α θ : ℝ)
    (X : Ω → ℕ) (P : Measure Ω) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  hasLaw : HasLaw X (degenerateBellMeasure lam α θ) P
  abs_mul_lt_one : |lam * θ| < 1
  weight_nonneg : ∀ k : ℕ, 0 ≤ degenerateBellWeight lam α θ k

/-- Equivalence characterization for `HasDegenerateBellLaw`. -/
@[simp, grind =]
theorem hasDegenerateBellLaw_iff {Ω : Type*} [MeasurableSpace Ω] (lam α θ : ℝ)
    (X : Ω → ℕ) (P : Measure Ω) :
    HasDegenerateBellLaw lam α θ X P ↔
      IsProbabilityMeasure P ∧ HasLaw X (degenerateBellMeasure lam α θ) P ∧
        |lam * θ| < 1 ∧ ∀ k : ℕ, 0 ≤ degenerateBellWeight lam α θ k :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- If $X \sim DB_\lambda(\alpha, \theta)$, then `degenerateBellMeasure lam α θ` is a probability
measure on `ℕ`. -/
theorem HasDegenerateBellLaw.isProbabilityMeasure_law {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {X : Ω → ℕ} {P : Measure Ω} (hX : HasDegenerateBellLaw lam α θ X P) :
    IsProbabilityMeasure (degenerateBellMeasure lam α θ) :=
  isProbabilityMeasure_degenerateBellMeasure hX.abs_mul_lt_one hX.weight_nonneg

/-- Equation (13) (`eq12`, `main.tex:203-207`): if $X \sim DB_\lambda(\alpha, \theta)$, then for
every $k \in \mathbb{N}$,
$P\{X = k\} = e^{-\alpha(e_\lambda(\theta) - 1)} \frac{\theta^k}{k!} \phi_{k,\lambda}(\alpha)$. -/
theorem HasDegenerateBellLaw.measureReal_eq {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {X : Ω → ℕ} {P : Measure Ω} (hX : HasDegenerateBellLaw lam α θ X P) (k : ℕ) :
    P.real {ω | X ω = k} = degenerateBellWeight lam α θ k := by
  have hpre : {ω | X ω = k} = X ⁻¹' {k} := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hX.hasLaw.aemeasurable
    (measurableSet_singleton k), hX.hasLaw.map_eq, ← measureReal_def,
    degenerateBellMeasure_real_singleton (hX.weight_nonneg k)]

/-- The identity random variable on $(\mathbb{N}, DB_\lambda(\alpha, \theta))$ satisfies
$X \sim DB_\lambda(\alpha, \theta)$ whenever $|\lambda \theta| < 1$ and the weights are
nonnegative. -/
theorem hasDegenerateBellLaw_id {lam α θ : ℝ} (hθ : |lam * θ| < 1)
    (hnonneg : ∀ k : ℕ, 0 ≤ degenerateBellWeight lam α θ k) :
    HasDegenerateBellLaw lam α θ id (degenerateBellMeasure lam α θ) := by
  have : IsProbabilityMeasure (degenerateBellMeasure lam α θ) :=
    isProbabilityMeasure_degenerateBellMeasure hθ hnonneg
  exact ⟨this, ⟨aemeasurable_id, Measure.map_id⟩, hθ, hnonneg⟩

/-- For every $m \ge 1$, $\alpha \ge 0$, and $\theta \ge 0$ with $\theta < m$, the identity random
variable on $(\mathbb{N}, DB_{1/m}(\alpha, \theta))$ satisfies
$X \sim DB_{1/m}(\alpha, \theta)$. -/
theorem hasDegenerateBellLaw_inv_nat_id {m : ℕ} (hm : 0 < m) {α θ : ℝ}
    (hα : 0 ≤ α) (hθ0 : 0 ≤ θ) (hθm : θ < m) :
    HasDegenerateBellLaw (1 / (m : ℝ)) α θ id (degenerateBellMeasure (1 / (m : ℝ)) α θ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have habs : |(1 / (m : ℝ)) * θ| < 1 := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) hθ0), one_div_mul_eq_div, div_lt_iff₀ hm_pos,
      one_mul]
    exact hθm
  exact hasDegenerateBellLaw_id habs (degenerateBellWeight_inv_nat_nonneg m hα hθ0)

end Papers.arxiv_2304_05651
