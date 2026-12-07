module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes G. Borgqvist, Fredrik Ohlsson,
Xingjian Zhou, Ruth E. Baker, "Construction of integrable generalised travelling wave models and
analytical solutions using Lie symmetries", arXiv:2310.08296 (v2),
https://arxiv.org/abs/2310.08296. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_08296.AnalyticalSolutions

import Mathlib.Topology.Order.IntermediateValue

/-!
# Travelling-Wave Asymptotics, Monotonicity, Root Existence, and Domain Counterexamples

This module formalizes Corollary 2 (`thm:travelling_wave`, Eq. `eq:limit_TW`, lines 288–295),
Remark 2 (line 297), and the continuous parameter-root intersection claim (Section 3.2, line 299)
of Johannes G. Borgqvist, Fredrik Ohlsson, Xingjian Zhou, and Ruth E. Baker (`arXiv:2310.08296v2`),
together with sharp domain counterexamples:

1. **Travelling-wave asymptotics and monotonicity (Corollary 2)**:
   For $K, p, \omega > 0$, proves $\lim_{z \to -\infty} u(z) = (K\omega)^{-1/(Kp)}$ for every
   $\Upsilon \in \mathbb{R}$ (`tendsto_analyticalSolution_atBot`), and for $\Upsilon > 0$ proves
   global boundedness $0 < u(z) < (K\omega)^{-1/(Kp)}$ (`analyticalSolution_lt_carryingCapacity`),
   strict monotonicity (`strictAnti_analyticalSolution`), and
   $\lim_{z \to +\infty} u(z) = 0$ (`tendsto_analyticalSolution_atTop`).
2. **Sharp domain counterexamples ($\Upsilon = 0$, $\Upsilon < 0$, $K\omega < 0$)**:
   Proves that when $\Upsilon = 0$, $u \equiv (K\omega)^{-1/(Kp)}$ does not tend to $0$ as
   $z \to \infty$ (`not_tendsto_analyticalSolution_zero_upsilon_atTop`), when $\Upsilon < 0$,
   $1 + \Upsilon\exp(pz)$ vanishes at $z_0 = \frac{1}{p}\ln(-1/\Upsilon)$ with left blowup to
   $+\infty$ (`exists_singularity_of_upsilon_neg`,
   `tendsto_analyticalSolution_atTop_nhdsWithin_of_upsilon_neg`), and when $K\omega < 0$ (e.g.
   $K = 1, p = 1/2, \omega = -1$), Eq. `eq:analytical_solution` fails Theorem 1
   (`not_satisfiesAutonomousClassAt_analyticalSolution_neg_omega`).
3. **Continuous parameter-root existence (Section 3.2, line 299)**:
   Formalizes intermediate-value existence of a positive root $\omega > 0$ for continuous $F_{zG}$
   with $F_{zG}(0) > 0$ under an eventual bound $F_{zG}(\omega_0) \le (Kp + 1)\omega_0^2$ or
   uniform upper bound (`exists_pos_isParameterRoot_of_continuous_le`,
   `exists_pos_isParameterRoot_of_continuous_bddAbove`), plus the shifted quadratic counterexample
   `not_exists_isParameterRoot_shiftedQuadratic`.

## Main declarations

* `Papers.«arxiv-2310.08296».tendsto_analyticalSolution_atBot`,
  `Papers.«arxiv-2310.08296».one_lt_analyticalSolutionDenom`,
  `Papers.«arxiv-2310.08296».analyticalSolution_lt_carryingCapacity`,
  `Papers.«arxiv-2310.08296».strictAnti_analyticalSolution`,
  `Papers.«arxiv-2310.08296».tendsto_analyticalSolution_atTop`: Corollary 2 travelling-wave
  asymptotic limits, strict boundedness, and monotonicity.
* `Papers.«arxiv-2310.08296».analyticalSolution_zero_upsilon_eq_carryingCapacity`,
  `Papers.«arxiv-2310.08296».not_tendsto_analyticalSolution_zero_upsilon_atTop`,
  `Papers.«arxiv-2310.08296».exists_singularity_of_upsilon_neg`,
  `Papers.«arxiv-2310.08296».tendsto_analyticalSolution_atTop_nhdsWithin_of_upsilon_neg`,
  `Papers.«arxiv-2310.08296».not_satisfiesAutonomousClassAt_analyticalSolution_neg_omega`:
  sharp domain counterexamples for $\Upsilon = 0$, $\Upsilon < 0$, and $K\omega < 0$.
* `Papers.«arxiv-2310.08296».exists_pos_isParameterRoot_of_continuous_le`,
  `Papers.«arxiv-2310.08296».exists_pos_isParameterRoot_of_continuous_bddAbove`,
  `Papers.«arxiv-2310.08296».not_exists_isParameterRoot_shiftedQuadratic`: intermediate-value
  parameter-root existence and quadratic counterexample.

## Source correspondence

* Theorem 1 (`\label{thm:analytical_solution}`, lines 267–280, $K\omega < 0$ boundary):
  `Papers.«arxiv-2310.08296».not_satisfiesAutonomousClassAt_analyticalSolution_neg_omega`.
* Corollary 2 (`\label{thm:travelling_wave}`, Eq. `\label{eq:limit_TW}`, lines 288–295) and
  Remark 2 (line 297):
  `Papers.«arxiv-2310.08296».tendsto_analyticalSolution_atBot`,
  `Papers.«arxiv-2310.08296».one_lt_analyticalSolutionDenom`,
  `Papers.«arxiv-2310.08296».analyticalSolution_lt_carryingCapacity`,
  `Papers.«arxiv-2310.08296».strictAnti_analyticalSolution`,
  `Papers.«arxiv-2310.08296».tendsto_analyticalSolution_atTop`,
  `Papers.«arxiv-2310.08296».analyticalSolution_zero_upsilon_eq_carryingCapacity`,
  `Papers.«arxiv-2310.08296».not_tendsto_analyticalSolution_zero_upsilon_atTop`,
  `Papers.«arxiv-2310.08296».exists_singularity_of_upsilon_neg`,
  `Papers.«arxiv-2310.08296».tendsto_analyticalSolution_atTop_nhdsWithin_of_upsilon_neg`.
* Section 3.2 (line 299, continuous $F_{zG}$ with $F_{zG}(0) > 0$):
  `Papers.«arxiv-2310.08296».exists_pos_isParameterRoot_of_continuous_le`,
  `Papers.«arxiv-2310.08296».exists_pos_isParameterRoot_of_continuous_bddAbove`,
  `Papers.«arxiv-2310.08296».not_exists_isParameterRoot_shiftedQuadratic`.

## Formalization notes

* **Theorem 1 and Corollary 2 (domain conditions $K\omega > 0$ and $\Upsilon > 0$, lines 267–295)**:
  `analyticalSolution` requires $K\omega > 0$
  (`not_satisfiesAutonomousClassAt_analyticalSolution_neg_omega`) and $1 + \Upsilon\exp(pz) > 0$;
  in Corollary 2, $\lim_{z \to -\infty} u(z) = (K\omega)^{-1/(Kp)}$ holds for every
  $\Upsilon \in \mathbb{R}$, whereas $\lim_{z \to \infty} u(z) = 0$ and global non-singularity
  require $\Upsilon > 0$ (`not_tendsto_analyticalSolution_zero_upsilon_atTop`,
  `exists_singularity_of_upsilon_neg`,
  `tendsto_analyticalSolution_atTop_nhdsWithin_of_upsilon_neg`).
* **Section 3.2, line 299 (growth bound for continuous $F_{zG}$ with $F_{zG}(0) > 0$)**:
  Without an upper growth bound such as $F_{zG}(\omega_0) \le (Kp + 1)\omega_0^2$, the continuous
  function $F_{zG}(\omega) = 1 + (Kp + 1)\omega^2$ satisfies $F_{zG}(0) = 1 > 0$ yet has no real
  parameter root (`not_exists_isParameterRoot_shiftedQuadratic`).
-/

public section

namespace Papers.arxiv_2310_08296

/-! ### 1. Corollary 2: Travelling-Wave Asymptotics, Boundedness, and Monotonicity -/

/-- **Left asymptotic boundary condition ($\lim_{z \to -\infty} u(z) = (K\omega)^{-1/(Kp)}$)**:
for $p > 0$ and *every* integration constant $\Upsilon \in \mathbb{R}$,
`analyticalSolution K p omega Upsilon` converges to `carryingCapacity K p omega` as
$z \to -\infty$. -/
theorem tendsto_analyticalSolution_atBot {K p : ℝ} (omega Upsilon : ℝ) (hp : 0 < p) :
    Filter.Tendsto (analyticalSolution K p omega Upsilon) Filter.atBot
      (nhds (carryingCapacity K p omega)) := by
  have h1 : Filter.Tendsto (fun z : ℝ ↦ p * z) Filter.atBot Filter.atBot :=
    Filter.Tendsto.const_mul_atBot hp Filter.tendsto_id
  have h2 : Filter.Tendsto (fun z : ℝ ↦ Real.exp (p * z)) Filter.atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp h1
  have h3 :
      Filter.Tendsto (fun z : ℝ ↦ 1 + Upsilon * Real.exp (p * z))
        Filter.atBot (nhds 1) := by
    have h3' := (tendsto_const_nhds (x := (1 : ℝ))).add (h2.const_mul Upsilon)
    rwa [mul_zero, add_zero] at h3'
  have h4 :
      Filter.Tendsto (fun z : ℝ ↦ (1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p)))
        Filter.atBot (nhds 1) := by
    have h4' :=
      ((Real.continuousAt_rpow_const 1 (1 / (K * p)) (Or.inl one_ne_zero)).tendsto).comp h3
    rwa [Real.one_rpow] at h4'
  have h5 :
      Filter.Tendsto (fun z : ℝ ↦ 1 / (1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p)))
        Filter.atBot (nhds 1) := by
    have h5' := (tendsto_const_nhds (x := (1 : ℝ))).div h4 one_ne_zero
    rwa [div_one] at h5'
  have h6 := h5.const_mul (carryingCapacity K p omega)
  rw [mul_one] at h6
  have hfun :
      analyticalSolution K p omega Upsilon =
        fun z ↦ carryingCapacity K p omega *
          (1 / (1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p))) := by
    ext z
    exact analyticalSolution_eq_carryingCapacity_mul K p omega Upsilon z
  rw [hfun]
  exact h6

/-- For $\Upsilon > 0$, the denominator $1 + \Upsilon\exp(pz)$ is strictly greater than $1$ for all
$z \in \mathbb{R}$. -/
theorem one_lt_analyticalSolutionDenom {p Upsilon : ℝ} (hUps : 0 < Upsilon) (z : ℝ) :
    1 < 1 + Upsilon * Real.exp (p * z) := by
  have hpos : 0 < Upsilon * Real.exp (p * z) := mul_pos hUps (Real.exp_pos _)
  linarith

/-- For $K, p, \omega, \Upsilon > 0$, `analyticalSolution K p omega Upsilon z` is strictly bounded
above by `carryingCapacity K p omega` for all $z \in \mathbb{R}$. -/
theorem analyticalSolution_lt_carryingCapacity {K p omega Upsilon : ℝ}
    (hK : 0 < K) (hp : 0 < p) (homega : 0 < omega) (hUps : 0 < Upsilon) (z : ℝ) :
    analyticalSolution K p omega Upsilon z < carryingCapacity K p omega := by
  rw [analyticalSolution_eq_carryingCapacity_mul]
  have hKomega : 0 < K * omega := mul_pos hK homega
  have hKp : 0 < 1 / (K * p) := one_div_pos.mpr (mul_pos hK hp)
  have hdenom : 1 < 1 + Upsilon * Real.exp (p * z) := one_lt_analyticalSolutionDenom hUps z
  have hrpow : 1 < (1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p)) :=
    Real.one_lt_rpow hdenom hKp
  have hdiv : 1 / (1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p)) < 1 :=
    (div_lt_one (lt_trans zero_lt_one hrpow)).mpr hrpow
  exact mul_lt_of_lt_one_right (carryingCapacity_pos hKomega) hdiv

/-- For $K, p, \omega, \Upsilon > 0$, the analytical travelling-wave profile
`analyticalSolution K p omega Upsilon` is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_analyticalSolution {K p omega Upsilon : ℝ}
    (hK : 0 < K) (hp : 0 < p) (homega : 0 < omega) (hUps : 0 < Upsilon) :
    StrictAnti (analyticalSolution K p omega Upsilon) := by
  intro z₁ z₂ hz
  rw [analyticalSolution_eq_carryingCapacity_mul, analyticalSolution_eq_carryingCapacity_mul]
  have hKomega : 0 < K * omega := mul_pos hK homega
  have hKp : 0 < 1 / (K * p) := one_div_pos.mpr (mul_pos hK hp)
  have hexp : Real.exp (p * z₁) < Real.exp (p * z₂) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hz hp)
  have hdenom₁ : 0 < 1 + Upsilon * Real.exp (p * z₁) :=
    lt_trans zero_lt_one (one_lt_analyticalSolutionDenom hUps z₁)
  have hdenom : 1 + Upsilon * Real.exp (p * z₁) < 1 + Upsilon * Real.exp (p * z₂) := by
    linarith [mul_lt_mul_of_pos_left hexp hUps]
  have hrpow :
      (1 + Upsilon * Real.exp (p * z₁)) ^ (1 / (K * p)) <
        (1 + Upsilon * Real.exp (p * z₂)) ^ (1 / (K * p)) :=
    Real.rpow_lt_rpow (le_of_lt hdenom₁) hdenom hKp
  have hdiv :
      1 / (1 + Upsilon * Real.exp (p * z₂)) ^ (1 / (K * p)) <
        1 / (1 + Upsilon * Real.exp (p * z₁)) ^ (1 / (K * p)) :=
    one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hdenom₁ _) hrpow
  exact mul_lt_mul_of_pos_left hdiv (carryingCapacity_pos hKomega)

/-- **Right asymptotic boundary condition ($\lim_{z \to \infty} u(z) = 0$)**:
for $K, p, \omega > 0$ and $\Upsilon > 0$, `analyticalSolution K p omega Upsilon` converges to $0$
as $z \to \infty$. -/
theorem tendsto_analyticalSolution_atTop {K p : ℝ} (omega : ℝ) {Upsilon : ℝ}
    (hK : 0 < K) (hp : 0 < p) (hUps : 0 < Upsilon) :
    Filter.Tendsto (analyticalSolution K p omega Upsilon) Filter.atTop (nhds 0) := by
  have hKp : 0 < 1 / (K * p) := one_div_pos.mpr (mul_pos hK hp)
  have h1 : Filter.Tendsto (fun z : ℝ ↦ p * z) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hp Filter.tendsto_id
  have h2 : Filter.Tendsto (fun z : ℝ ↦ Real.exp (p * z)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp h1
  have h3 :
      Filter.Tendsto (fun z : ℝ ↦ Upsilon * Real.exp (p * z)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hUps h2
  have h4 :
      Filter.Tendsto (fun z : ℝ ↦ 1 + Upsilon * Real.exp (p * z)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop 1 h3
  have h5 :
      Filter.Tendsto (fun z : ℝ ↦ (1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p)))
        Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hKp).comp h4
  have h6 :
      Filter.Tendsto (fun z : ℝ ↦ 1 / (1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p)))
        Filter.atTop (nhds 0) := by
    have h6' :
        Filter.Tendsto (fun z : ℝ ↦ ((1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p)))⁻¹)
          Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp h5
    simpa only [one_div] using h6'
  have h7 := h6.const_mul (carryingCapacity K p omega)
  rw [mul_zero] at h7
  have hfun :
      analyticalSolution K p omega Upsilon =
        fun z ↦ carryingCapacity K p omega *
          (1 / (1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p))) := by
    ext z
    exact analyticalSolution_eq_carryingCapacity_mul K p omega Upsilon z
  rw [hfun]
  exact h7

/-! ### 2. Domain Counterexamples ($\Upsilon = 0$, $\Upsilon < 0$, $K\omega < 0$) -/

/-- When $\Upsilon = 0$, `analyticalSolution K p omega 0` is identically equal to the constant
carrying capacity $(K\omega)^{-1/(Kp)}$. -/
theorem analyticalSolution_zero_upsilon_eq_carryingCapacity (K p omega z : ℝ) :
    analyticalSolution K p omega 0 z = carryingCapacity K p omega := by
  rw [analyticalSolution_eq_carryingCapacity_mul]
  simp

/-- When $\Upsilon = 0$ and $K\omega > 0$, `analyticalSolution K p omega 0` does *not* converge to
$0$ as $z \to \infty$ (it remains constant at `carryingCapacity K p omega > 0`). -/
theorem not_tendsto_analyticalSolution_zero_upsilon_atTop {K p omega : ℝ}
    (hKomega : 0 < K * omega) :
    ¬ Filter.Tendsto (analyticalSolution K p omega 0) Filter.atTop (nhds 0) := by
  intro h0
  have hconst :
      Filter.Tendsto (analyticalSolution K p omega 0) Filter.atTop
        (nhds (carryingCapacity K p omega)) := by
    have hfun :
        analyticalSolution K p omega 0 = fun _ : ℝ ↦ carryingCapacity K p omega := by
      ext z
      exact analyticalSolution_zero_upsilon_eq_carryingCapacity K p omega z
    rw [hfun]
    exact tendsto_const_nhds
  have heq : carryingCapacity K p omega = 0 := tendsto_nhds_unique hconst h0
  exact ne_of_gt (carryingCapacity_pos hKomega) heq

/-- When $\Upsilon < 0$ and $p \neq 0$, the denominator $1 + \Upsilon\exp(pz)$ vanishes at
$z_0 = \frac{1}{p}\ln(-1/\Upsilon)$. -/
theorem exists_singularity_of_upsilon_neg {p Upsilon : ℝ} (hp : p ≠ 0) (hUps : Upsilon < 0) :
    ∃ z₀ : ℝ, 1 + Upsilon * Real.exp (p * z₀) = 0 := by
  refine ⟨(1 / p) * Real.log (-1 / Upsilon), ?_⟩
  have hUps_ne : Upsilon ≠ 0 := ne_of_lt hUps
  have harg_pos : 0 < -1 / Upsilon := div_pos_of_neg_of_neg (by norm_num) hUps
  have hpz : p * ((1 / p) * Real.log (-1 / Upsilon)) = Real.log (-1 / Upsilon) := by
    field_simp
  rw [hpz, Real.exp_log harg_pos]
  field_simp
  ring

/-- When $K, p, \omega > 0$ and $\Upsilon < 0$, `analyticalSolution K p omega Upsilon z` diverges
to $+\infty$ as $z \to \frac{1}{p}\ln(-1/\Upsilon)$ from the left. -/
theorem tendsto_analyticalSolution_atTop_nhdsWithin_of_upsilon_neg {K p omega Upsilon : ℝ}
    (hK : 0 < K) (hp : 0 < p) (homega : 0 < omega) (hUps : Upsilon < 0) :
    Filter.Tendsto (analyticalSolution K p omega Upsilon)
      (nhdsWithin ((1 / p) * Real.log (-1 / Upsilon))
        (Set.Iio ((1 / p) * Real.log (-1 / Upsilon))))
      Filter.atTop := by
  set z₀ : ℝ := (1 / p) * Real.log (-1 / Upsilon)
  have hUps_ne : Upsilon ≠ 0 := ne_of_lt hUps
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have harg_pos : 0 < -1 / Upsilon := div_pos_of_neg_of_neg (by norm_num) hUps
  have hden0 : 1 + Upsilon * Real.exp (p * z₀) = 0 := by
    have hpz : p * z₀ = Real.log (-1 / Upsilon) := by
      dsimp [z₀]
      field_simp
    rw [hpz, Real.exp_log harg_pos]
    field_simp
    ring
  have hden_pos : ∀ z ∈ Set.Iio z₀, 0 < 1 + Upsilon * Real.exp (p * z) := by
    intro z hz
    have hexp : Real.exp (p * z) < Real.exp (p * z₀) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hz hp)
    have hmul : Upsilon * Real.exp (p * z₀) < Upsilon * Real.exp (p * z) :=
      mul_lt_mul_of_neg_left hexp hUps
    linarith
  let g : ℝ → ℝ := fun z ↦ 1 + Upsilon * Real.exp (p * z)
  have hg_cont : Continuous g := by fun_prop
  have hg_nhds : Filter.Tendsto g (nhdsWithin z₀ (Set.Iio z₀)) (nhds 0) := by
    have h0 : Filter.Tendsto g (nhdsWithin z₀ (Set.Iio z₀)) (nhds (g z₀)) :=
      (hg_cont.continuousAt (x := z₀)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [g, hden0] using h0
  have hg_within :
      Filter.Tendsto g (nhdsWithin z₀ (Set.Iio z₀)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g hg_nhds
      (eventually_mem_nhdsWithin.mono fun z hz ↦ hden_pos z hz)
  set q : ℝ := 1 / (K * p)
  have hq : 0 < q := one_div_pos.mpr (mul_pos hK hp)
  have hrpow_cont : ContinuousAt (fun x : ℝ ↦ x ^ q) 0 :=
    Real.continuousAt_rpow_const 0 q (Or.inr hq.le)
  have hrpow_nhds :
      Filter.Tendsto (fun x : ℝ ↦ x ^ q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ x ^ q) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ q)) :=
      hrpow_cont.tendsto.mono_left nhdsWithin_le_nhds
    simpa [Real.zero_rpow hq.ne'] using h0
  have hrpow_within :
      Filter.Tendsto (fun x : ℝ ↦ x ^ q)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrpow_nhds
      (eventually_mem_nhdsWithin.mono fun x hx ↦ Real.rpow_pos_of_pos hx q)
  have hinv :
      Filter.Tendsto (fun z ↦ 1 / (g z) ^ q)
        (nhdsWithin z₀ (Set.Iio z₀)) Filter.atTop := by
    have h1 := tendsto_inv_nhdsGT_zero.comp (hrpow_within.comp hg_within)
    simpa only [Function.comp_def, one_div] using h1
  have hcap : 0 < carryingCapacity K p omega := carryingCapacity_pos (mul_pos hK homega)
  have hmul := hinv.const_mul_atTop hcap
  have hfun :
      (fun z ↦ carryingCapacity K p omega * (1 / (g z) ^ q)) =
        analyticalSolution K p omega Upsilon := by
    ext z
    exact (analyticalSolution_eq_carryingCapacity_mul K p omega Upsilon z).symm
  rwa [hfun] at hmul

/-- **Counterexample to Theorem 1 when $K\omega < 0$**: for $K = 1$, $p = 1 / 2$,
$F_{zG}(r) = -(3 / 2) r$, the negative root $\omega = -1$ satisfies
$F_{zG}(\omega) = (Kp + 1)\omega^2$ with $K\omega = -1 < 0$. For $\Upsilon = 2 > 0$, Eq.
`eq:analytical_solution` gives $u(z) = (1 + 2\exp(z / 2))^{-2} > 0$ globally on $\mathbb{R}$, with
$u(0) = 1 / 9 > 0$, $u'(0) = -2 / 27$, and $u''(0) = 1 / 27$, for which
$r_1(u(0), u'(0)) = 1 \neq -1$ and the autonomous ODE residual fails ($1 / 54 \neq -1 / 54$). -/
theorem not_satisfiesAutonomousClassAt_analyticalSolution_neg_omega :
    let K : ℝ := 1
    let p : ℝ := 1 / 2
    let F_zG : ℝ → ℝ := fun r ↦ -(3 / 2) * r
    let omega : ℝ := -1
    let Upsilon : ℝ := 2
    IsParameterRoot K p F_zG omega ∧
      K * omega < 0 ∧
      0 < analyticalSolution K p omega Upsilon 0 ∧
      ¬ SatisfiesAutonomousClassAt K p F_zG (analyticalSolution K p omega Upsilon) 0 := by
  intro K p F_zG omega Upsilon
  have h_rpow2 : ∀ x : ℝ, x ^ (1 / (K * p)) = x ^ 2 := by
    intro x
    have h2 : 1 / (K * p) = (2 : ℝ) := by dsimp only [K, p]; norm_num
    rw [h2, Real.rpow_ofNat]
  let g : ℝ → ℝ := fun z ↦ ((1 + 2 * Real.exp ((1 / 2 : ℝ) * z)) ^ 2)⁻¹
  have h_sol_fn : analyticalSolution K p omega Upsilon = g := by
    ext z
    dsimp only [g]
    rw [analyticalSolution_def, h_rpow2, h_rpow2]
    dsimp only [K, p, omega, Upsilon]
    norm_num
  have h_pos_all : ∀ z : ℝ, 0 < 1 + 2 * Real.exp ((1 / 2 : ℝ) * z) := by
    intro z
    have he : 0 < Real.exp ((1 / 2 : ℝ) * z) := Real.exp_pos _
    linarith
  let dg : ℝ → ℝ :=
    fun z ↦ -(2 * Real.exp ((1 / 2 : ℝ) * z) * ((1 + 2 * Real.exp ((1 / 2 : ℝ) * z)) ^ 3)⁻¹)
  have hd1_all : ∀ z : ℝ, HasDerivAt g (dg z) z := by
    intro z
    have h_lin : HasDerivAt (fun z' : ℝ ↦ (1 / 2 : ℝ) * z') (1 / 2) z := by
      simpa using (hasDerivAt_id z).const_mul (1 / 2 : ℝ)
    have h_exp : HasDerivAt (fun z' : ℝ ↦ Real.exp ((1 / 2 : ℝ) * z'))
        (Real.exp ((1 / 2 : ℝ) * z) * (1 / 2)) z := h_lin.exp
    have h_base : HasDerivAt (fun z' : ℝ ↦ 1 + 2 * Real.exp ((1 / 2 : ℝ) * z'))
        (0 + 2 * (Real.exp ((1 / 2 : ℝ) * z) * (1 / 2))) z :=
      (hasDerivAt_const z (1 : ℝ)).add (h_exp.const_mul 2)
    have h_ne : 1 + 2 * Real.exp ((1 / 2 : ℝ) * z) ≠ 0 := (h_pos_all z).ne'
    have h_pow : HasDerivAt (fun z' : ℝ ↦ (1 + 2 * Real.exp ((1 / 2 : ℝ) * z')) ^ 2)
        ((2 : ℝ) * (1 + 2 * Real.exp ((1 / 2 : ℝ) * z)) *
          (0 + 2 * (Real.exp ((1 / 2 : ℝ) * z) * (1 / 2)))) z := by
      have h2 : (fun z' : ℝ ↦ (1 + 2 * Real.exp ((1 / 2 : ℝ) * z')) ^ 2) =
          (fun z' ↦ (1 + 2 * Real.exp ((1 / 2 : ℝ) * z')) *
            (1 + 2 * Real.exp ((1 / 2 : ℝ) * z'))) := by
        ext z'; ring
      rw [h2]
      exact (h_base.mul h_base).congr_deriv (by ring)
    have h_inv := h_pow.inv (pow_ne_zero 2 h_ne)
    refine h_inv.congr_deriv ?_
    dsimp only [dg]
    set B := 1 + 2 * Real.exp ((1 / 2 : ℝ) * z)
    have hB : B ≠ 0 := h_ne
    have hpow22 : (B ^ 2) ^ 2 = B ^ 3 * B := by ring
    rw [hpow22, ← div_eq_mul_inv]
    calc
      -(2 * B * (0 + 2 * (Real.exp ((1 / 2 : ℝ) * z) * (1 / 2)))) / (B ^ 3 * B)
        = (-(2 * Real.exp ((1 / 2 : ℝ) * z)) * B) / (B ^ 3 * B) := by ring
      _ = -(2 * Real.exp ((1 / 2 : ℝ) * z)) / B ^ 3 :=
        mul_div_mul_right _ _ hB
      _ = -(2 * Real.exp ((1 / 2 : ℝ) * z) / B ^ 3) := by ring
  have hd2_zero : HasDerivAt dg (1 / 27) 0 := by
    have h_lin : HasDerivAt (fun z' : ℝ ↦ (1 / 2 : ℝ) * z') (1 / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)
    have h_exp : HasDerivAt (fun z' : ℝ ↦ Real.exp ((1 / 2 : ℝ) * z'))
        (Real.exp ((1 / 2 : ℝ) * 0) * (1 / 2)) 0 := h_lin.exp
    have h_num : HasDerivAt (fun z' : ℝ ↦ 2 * Real.exp ((1 / 2 : ℝ) * z'))
        (2 * (Real.exp ((1 / 2 : ℝ) * 0) * (1 / 2))) 0 := h_exp.const_mul 2
    have h_base : HasDerivAt (fun z' : ℝ ↦ 1 + 2 * Real.exp ((1 / 2 : ℝ) * z'))
        (0 + 2 * (Real.exp ((1 / 2 : ℝ) * 0) * (1 / 2))) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (h_exp.const_mul 2)
    have h_pow3 : HasDerivAt (fun z' : ℝ ↦ (1 + 2 * Real.exp ((1 / 2 : ℝ) * z')) ^ 3)
        ((3 : ℝ) * (1 + 2 * Real.exp ((1 / 2 : ℝ) * 0)) ^ 2 *
          (0 + 2 * (Real.exp ((1 / 2 : ℝ) * 0) * (1 / 2)))) 0 := by
      have h3 : (fun z' : ℝ ↦ (1 + 2 * Real.exp ((1 / 2 : ℝ) * z')) ^ 3) =
          (fun z' ↦ (1 + 2 * Real.exp ((1 / 2 : ℝ) * z')) *
            ((1 + 2 * Real.exp ((1 / 2 : ℝ) * z')) * (1 + 2 * Real.exp ((1 / 2 : ℝ) * z')))) := by
        ext z'; ring
      rw [h3]
      exact (h_base.mul (h_base.mul h_base)).congr_deriv (by norm_num)
    have h_inv3 := h_pow3.inv (by norm_num)
    have h_prod := (h_num.mul h_inv3).neg
    refine h_prod.congr_deriv ?_
    norm_num
  have h_u0 : analyticalSolution K p omega Upsilon 0 = 1 / 9 := by
    rw [h_sol_fn]
    dsimp only [g]
    norm_num
  have h_du0 : deriv (analyticalSolution K p omega Upsilon) 0 = -2 / 27 := by
    rw [h_sol_fn, (hd1_all 0).deriv]
    dsimp only [dg]
    norm_num
  have h_d2u0 : deriv (deriv (analyticalSolution K p omega Upsilon)) 0 = 1 / 27 := by
    have hfn : deriv (analyticalSolution K p omega Upsilon) = dg := by
      ext z
      rw [h_sol_fn]
      exact (hd1_all z).deriv
    rw [hfn, hd2_zero.deriv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isParameterRoot_iff]
    dsimp only [K, p, F_zG, omega]
    norm_num
  · dsimp only [omega]
    norm_num
  · rw [h_u0]
    norm_num
  · rw [satisfiesAutonomousClassAt_iff, autonomousClassLHS_def, autonomousClassRHS_def,
      h_u0, h_du0, h_d2u0, invariantR1_def]
    dsimp only [K, p, F_zG]
    norm_num

/-! ### 3. Intermediate-Value Root Existence for Continuous $F_{zG}$ -/

/-- **Intermediate-value existence of a positive parameter root**: if $F_{zG}$ is continuous on
$[0, \omega_0]$ with $\omega_0 > 0$, $F_{zG}(0) > 0$, and
$F_{zG}(\omega_0) \le (Kp + 1)\omega_0^2$, then there exists a strictly positive parameter root
$\omega \in (0, \omega_0]$ satisfying `IsParameterRoot K p F_zG omega`. -/
theorem exists_pos_isParameterRoot_of_continuous_le {K p omega₀ : ℝ} {F_zG : ℝ → ℝ}
    (homega₀ : 0 < omega₀) (hcont : ContinuousOn F_zG (Set.Icc 0 omega₀))
    (h0 : 0 < F_zG 0) (hle : F_zG omega₀ ≤ (K * p + 1) * omega₀ ^ 2) :
    ∃ omega ∈ Set.Ioc 0 omega₀, IsParameterRoot K p F_zG omega := by
  let g : ℝ → ℝ := fun w ↦ F_zG w - (K * p + 1) * w ^ 2
  have hg_cont : ContinuousOn g (Set.Icc 0 omega₀) :=
    hcont.sub (by fun_prop)
  have hg0 : 0 < g 0 := by
    dsimp [g]
    linarith
  have hg1 : g omega₀ ≤ 0 := by
    dsimp [g]
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (g omega₀) (g 0) := ⟨hg1, le_of_lt hg0⟩
  obtain ⟨omega, homega_mem, hroot⟩ :=
    intermediate_value_Icc' (le_of_lt homega₀) hg_cont hmem
  have homega_ne : omega ≠ 0 := by
    intro hzero
    rw [hzero] at hroot
    linarith
  have homega_pos : 0 < omega := lt_of_le_of_ne homega_mem.1 (Ne.symm homega_ne)
  exact ⟨omega, ⟨homega_pos, homega_mem.2⟩,
    (isParameterRoot_iff K p F_zG omega).mpr hroot.symm⟩

/-- **Existence of a positive parameter root for continuous $F_{zG}$ bounded above on
$[0, \infty)$**: if $Kp + 1 > 0$, $F_{zG} : \mathbb{R} \to \mathbb{R}$ is continuous on
$\mathbb{R}$ with $F_{zG}(0) > 0$, and $F_{zG}$ is bounded above on $[0, \infty)$ by some
$M \in \mathbb{R}$, then there exists $\omega > 0$ satisfying `IsParameterRoot K p F_zG omega`. -/
theorem exists_pos_isParameterRoot_of_continuous_bddAbove {K p M : ℝ} {F_zG : ℝ → ℝ}
    (hKp : 0 < K * p + 1) (hcont : Continuous F_zG) (h0 : 0 < F_zG 0)
    (hM : ∀ w ≥ 0, F_zG w ≤ M) :
    ∃ omega > 0, IsParameterRoot K p F_zG omega := by
  let omega₀ : ℝ := max 1 (Real.sqrt (max 0 M / (K * p + 1)))
  have homega₀_ge_one : 1 ≤ omega₀ := le_max_left _ _
  have homega₀_pos : 0 < omega₀ := lt_of_lt_of_le zero_lt_one homega₀_ge_one
  have homega₀_ge_sqrt : Real.sqrt (max 0 M / (K * p + 1)) ≤ omega₀ := le_max_right _ _
  have hdiv_nonneg : 0 ≤ max 0 M / (K * p + 1) :=
    div_nonneg (le_max_left 0 M) (le_of_lt hKp)
  have hsq_ge : max 0 M / (K * p + 1) ≤ omega₀ ^ 2 := by
    have h1 :
        Real.sqrt (max 0 M / (K * p + 1)) ^ 2 ≤ omega₀ ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) homega₀_ge_sqrt 2
    rwa [Real.sq_sqrt hdiv_nonneg] at h1
  have hquad_ge : M ≤ (K * p + 1) * omega₀ ^ 2 := by
    have h2 : max 0 M ≤ (K * p + 1) * omega₀ ^ 2 :=
      (div_le_iff₀' hKp).mp hsq_ge
    exact le_trans (le_max_right 0 M) h2
  have hle : F_zG omega₀ ≤ (K * p + 1) * omega₀ ^ 2 :=
    le_trans (hM omega₀ (le_of_lt homega₀_pos)) hquad_ge
  obtain ⟨omega, homega_mem, hroot⟩ :=
    exists_pos_isParameterRoot_of_continuous_le homega₀_pos hcont.continuousOn h0 hle
  exact ⟨omega, homega_mem.1, hroot⟩

/-- The shifted quadratic function $F_{zG}(\omega) = 1 + (Kp + 1)\omega^2$ is continuous on all of
$\mathbb{R}$ and satisfies $F_{zG}(0) = 1 > 0$, yet has no real parameter root
`IsParameterRoot K p F_zG omega`. -/
theorem not_exists_isParameterRoot_shiftedQuadratic (K p omega : ℝ) :
    ¬ IsParameterRoot K p (fun w ↦ 1 + (K * p + 1) * w ^ 2) omega := by
  rw [isParameterRoot_iff]
  intro h
  linarith

end Papers.arxiv_2310_08296
