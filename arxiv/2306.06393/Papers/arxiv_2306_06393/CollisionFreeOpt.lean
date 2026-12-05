module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilberto Berardinelli, Ramoni Adeogun, "On
   the required radio resources for ultra-reliable communication in highly interfered
   scenarios", arXiv:2306.06393 (v1), https://arxiv.org/abs/2306.06393, DOI:
   https://doi.org/10.1109/LCOMM.2023.3265265. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06393.CollisionFree
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Optimization and Asymptotics for Collision-Disruptive Dimensioning

This module formalizes the optimization analysis, Theorem III.1, and Equations (3)–(8) of
Section III ("Resource dimensioning with collisions as disruptive events") of Gilberto Berardinelli
and Ramoni Adeogun, *On the required radio resources for ultra-reliable communication in highly
interfered scenarios* (`arXiv:2306.06393v1`).

In addition to the paper's stationary-point derivation and large-$d$ Maclaurin expansion, this
module proves the finite-$d$ unimodality and unique global minimization of the continuous resource
objective $f(n)$ for all $P_f^{(\mathrm{T})} \in (0, 1)$ and $d \ge 1$, the convergence of the
exact finite-$d$ minimizer and minimum to the asymptotic approximation as $d \to \infty$, and a
concrete disproof of the paper's claim that $f(n)$ is convex on $[1, \infty)$. All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.06393».stationaryNumerator0`,
  `Papers.«arxiv-2306.06393».hasDerivAt_continuousRequiredRU0`,
  `Papers.«arxiv-2306.06393».deriv_continuousRequiredRU0_eq_zero_iff`:
  quotient-rule derivative and stationary-point equation of `continuousRequiredRU0`.
* `Papers.«arxiv-2306.06393».rescaledStationary0`,
  `Papers.«arxiv-2306.06393».asymptoticStationary0`,
  `Papers.«arxiv-2306.06393».tendsto_rescaledStationary0`:
  rescaled stationary equation in $h = 1/d$ and its $h \to 0$ limit
  $y \ln y - (1 - y) \ln(1 - y) = 0$.
* `Papers.«arxiv-2306.06393».optimalRepetitions0`, `Papers.«arxiv-2306.06393».continuousMinRU0`,
  `Papers.«arxiv-2306.06393».minRequiredRU0`:
  asymptotic optimal repetition count $n = -\ln P_f^{(\mathrm{T})} / \ln 2$ and approximated
  minimum required resource units.
* `Papers.«arxiv-2306.06393».exactOptimalRepetitions0`,
  `Papers.«arxiv-2306.06393».isMinOn_continuousRequiredRU0_exactOptimalRepetitions0`,
  `Papers.«arxiv-2306.06393».tendsto_exactOptimalRepetitions0`,
  `Papers.«arxiv-2306.06393».tendsto_exactMinRU0_div_continuousMinRU0`:
  exact finite-$d$ unique global minimizer of $f(n)$ on $(0, \infty)$ and its convergence as
  $d \to \infty$ to the asymptotic formulas.
* `Papers.«arxiv-2306.06393».not_convexOn_continuousRequiredRU0`:
  disproof of convexity of $f(n)$ on $[1, \infty)$ at $P_f^{(\mathrm{T})} = 1/2$, $d = 2$.
* `Papers.«arxiv-2306.06393».maclaurinMinRU0Exact`,
  `Papers.«arxiv-2306.06393».maclaurinMinRU0Decimal`,
  `Papers.«arxiv-2306.06393».tendsto_continuousMinRU0_div`,
  `Papers.«arxiv-2306.06393».inv_log_two_sq_bounds`,
  `Papers.«arxiv-2306.06393».neg_ceil_neg_eq_floor`:
  large-$d$ Maclaurin approximation, numerical constant bounds, and sign-extraction identity for
  the ceiling function.

## Source correspondence

* Theorem III.1 & Equation (3) (`\label{eq:nrumin}`, `main.tex:130-137`) -> `continuousMinRU0`,
  `minRequiredRU0`, `continuousRequiredRU0_optimalRepetitions0`, `requiredRU0_optimalRepetitions0`,
  `tendsto_exactOptimalRepetitions0`, `tendsto_exactMinRU0_div_continuousMinRU0`
* Convexity claim in proof of Theorem III.1 (`main.tex:142`) ->
  `not_convexOn_continuousRequiredRU0`, `nonconvex_witness_mem_standing_hypotheses`
* Equation (4) (`\label{eq:firstproof}`, `main.tex:144-147`) -> `stationaryNumerator0`,
  `hasDerivAt_continuousRequiredRU0`, `deriv_continuousRequiredRU0_eq_zero_iff`
* Equation (5) (`\label{eq:firstproof2}`, `main.tex:149-154`) -> `rescaledStationary0`,
  `stationaryNumerator0_eq_mul_rescaledStationary0`,
  `stationaryNumerator0_eq_zero_iff_rescaledStationary0`
* Equation (6) (`\label{eq:firstproof3}`, `main.tex:156-163`) -> `asymptoticStationary0`,
  `tendsto_rescaledStationary0`, `asymptoticStationary0_eq_zero_iff_mem_Icc`,
  `asymptoticStationary0_eq_zero_iff_mem_Ioo`
* Equation (7) (`\label{eq:firstproof4}`, `main.tex:165-171`) -> `optimalRepetitions0`,
  `optimalRepetitions0_eq_inv_logb`, `optimalRepetitions0_pos`, `rpow_inv_eq_half_iff`
* Equation (8) (`\label{eq:nrumin2}`, `main.tex:174-182`) -> `maclaurinMinRU0Exact`,
  `maclaurinMinRU0Decimal`, `maclaurin_substitution_continuousMinRU0`,
  `tendsto_continuousMinRU0_div`, `inv_log_two_sq_bounds`, `neg_ceil_neg_eq_floor`,
  `neg_ceil_neg_lt_ceil`
-/

public section

namespace Papers.arxiv_2306_06393

open Filter Set
open scoped Topology

/-! ### Derivative and Stationary Equations -/

/-- Numerator $v u' - u v'$ of the quotient-rule derivative of `continuousRequiredRU0 pf n d` with
respect to $n$. -/
noncomputable def stationaryNumerator0 (pf n d : ℝ) : ℝ :=
  1 - (1 - pf ^ (1 / n)) ^ (1 / d) +
    Real.log pf * pf ^ (1 / n) / (d * n) * (1 - pf ^ (1 / n)) ^ (1 / d - 1)

theorem stationaryNumerator0_def (pf n d : ℝ) :
    stationaryNumerator0 pf n d =
      1 - (1 - pf ^ (1 / n)) ^ (1 / d) +
        Real.log pf * pf ^ (1 / n) / (d * n) * (1 - pf ^ (1 / n)) ^ (1 / d - 1) := by
  rfl

/-- The continuous required resource function $f(n)$ is differentiable at every $n > 0$, with
derivative equal to `stationaryNumerator0 pf n d` divided by the squared denominator. -/
theorem hasDerivAt_continuousRequiredRU0 {pf n d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) (hd : 0 < d) :
    HasDerivAt (fun x ↦ continuousRequiredRU0 pf x d)
      (stationaryNumerator0 pf n d / (1 - (1 - pf ^ (1 / n)) ^ (1 / d)) ^ 2) n := by
  have hfun : (fun x ↦ continuousRequiredRU0 pf x d) =
      fun x ↦ x / (1 - (1 - pf ^ (1 / x)) ^ (1 / d)) := by
    ext x
    exact continuousRequiredRU0_def pf x d
  rw [hfun]
  have hy := rpow_inv_mem_Ioo hpf0 hpf1 hn
  have h1y : 0 < 1 - pf ^ (1 / n) := sub_pos.mpr hy.2
  have hden := denom_continuousRequiredRU0_mem_Ioo hpf0 hpf1 hn hd
  have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(1 / n ^ 2)) n := by
    simpa [one_div] using hasDerivAt_inv hn.ne'
  have hrpow1 := hinv.const_rpow hpf0
  have hsub1 := hrpow1.const_sub (1 : ℝ)
  have hrpow2 := hsub1.rpow_const (p := 1 / d) (Or.inl h1y.ne')
  have hden_deriv := hrpow2.const_sub (1 : ℝ)
  have hq := (hasDerivAt_id n).div hden_deriv hden.1.ne'
  refine hq.congr_deriv ?_
  rw [stationaryNumerator0_def]
  dsimp only [id]
  field_simp [hn.ne', hd.ne', hden.1.ne']
  ring

/-- A positive repetition count $n > 0$ is a stationary point of $f(n)$ if and only if
`stationaryNumerator0 pf n d = 0`. -/
theorem deriv_continuousRequiredRU0_eq_zero_iff {pf n d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) (hd : 0 < d) :
    deriv (fun x ↦ continuousRequiredRU0 pf x d) n = 0 ↔ stationaryNumerator0 pf n d = 0 := by
  have hden := denom_continuousRequiredRU0_mem_Ioo hpf0 hpf1 hn hd
  rw [(hasDerivAt_continuousRequiredRU0 hpf0 hpf1 hn hd).deriv,
    div_eq_zero_iff, sq_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right hden.1.ne', Or.inl⟩

/-- Rescaled stationary expression obtained by substituting $h = 1 / d$ and dividing the stationary
numerator by $h$. -/
noncomputable def rescaledStationary0 (pf n h : ℝ) : ℝ :=
  -(((1 - pf ^ (1 / n)) ^ h - 1) / h) +
    Real.log pf * pf ^ (1 / n) / n * (1 - pf ^ (1 / n)) ^ (h - 1)

theorem rescaledStationary0_def (pf n h : ℝ) :
    rescaledStationary0 pf n h =
      -(((1 - pf ^ (1 / n)) ^ h - 1) / h) +
        Real.log pf * pf ^ (1 / n) / n * (1 - pf ^ (1 / n)) ^ (h - 1) := by
  rfl

/-- Relating the stationary numerator to its rescaling by $h = 1 / d$. -/
theorem stationaryNumerator0_eq_mul_rescaledStationary0 {pf n d : ℝ} (hd : d ≠ 0) :
    stationaryNumerator0 pf n d = (1 / d) * rescaledStationary0 pf n (1 / d) := by
  rw [stationaryNumerator0_def, rescaledStationary0_def]
  field_simp [hd]
  ring

/-- For $d \ne 0$, vanishing of `stationaryNumerator0 pf n d` is equivalent to vanishing of
`rescaledStationary0 pf n (1 / d)`. -/
theorem stationaryNumerator0_eq_zero_iff_rescaledStationary0 {pf n d : ℝ} (hd : d ≠ 0) :
    stationaryNumerator0 pf n d = 0 ↔ rescaledStationary0 pf n (1 / d) = 0 := by
  rw [stationaryNumerator0_eq_mul_rescaledStationary0 hd, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (one_div_ne_zero hd), Or.inr⟩

/-- Asymptotic stationary function $g(y) = y \ln y - (1 - y) \ln(1 - y)$ obtained in the limit
$h = 1 / d \to 0$. -/
noncomputable def asymptoticStationary0 (y : ℝ) : ℝ :=
  y * Real.log y - (1 - y) * Real.log (1 - y)

theorem asymptoticStationary0_def (y : ℝ) :
    asymptoticStationary0 y = y * Real.log y - (1 - y) * Real.log (1 - y) := by
  rfl

/-- As $h \to 0$ ($h \ne 0$), `rescaledStationary0 pf n h` converges to
`asymptoticStationary0 (pf ^ (1 / n)) / (1 - pf ^ (1 / n))`. -/
theorem tendsto_rescaledStationary0 {pf n : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) :
    Tendsto (fun h : ℝ ↦ rescaledStationary0 pf n h) (𝓝[≠] 0)
      (𝓝 (asymptoticStationary0 (pf ^ (1 / n)) / (1 - pf ^ (1 / n)))) := by
  have hy := rpow_inv_mem_Ioo hpf0 hpf1 hn
  have h1y : 0 < 1 - pf ^ (1 / n) := sub_pos.mpr hy.2
  have h1 : Tendsto (fun h : ℝ ↦ -(((1 - pf ^ (1 / n)) ^ h - 1) / h)) (𝓝[≠] 0)
      (𝓝 (-Real.log (1 - pf ^ (1 / n)))) :=
    (tendsto_rpow_sub_one_div h1y).neg
  have h2 : Tendsto (fun h : ℝ ↦ (1 - pf ^ (1 / n)) ^ (h - 1)) (𝓝[≠] 0)
      (𝓝 ((1 - pf ^ (1 / n)) ^ ((0 : ℝ) - 1))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have hc : Continuous (fun h : ℝ ↦ (1 - pf ^ (1 / n)) ^ (h - 1)) :=
      continuous_const.rpow (continuous_id.sub continuous_const) (fun _ ↦ Or.inl h1y.ne')
    exact hc.tendsto 0
  have h3 := h1.add (h2.const_mul (Real.log pf * pf ^ (1 / n) / n))
  have hlim : -Real.log (1 - pf ^ (1 / n)) +
      Real.log pf * pf ^ (1 / n) / n * (1 - pf ^ (1 / n)) ^ ((0 : ℝ) - 1) =
      asymptoticStationary0 (pf ^ (1 / n)) / (1 - pf ^ (1 / n)) := by
    have hlog_y : Real.log (pf ^ (1 / n)) = Real.log pf / n := by
      rw [Real.log_rpow hpf0, one_div, div_eq_inv_mul]
    rw [asymptoticStationary0_def, zero_sub, Real.rpow_neg_one, hlog_y]
    field_simp [h1y.ne', hn.ne']
    ring
  rw [hlim] at h3
  exact h3.congr fun _ ↦ (rescaledStationary0_def _ _ _).symm

private theorem asymptoticStationary0_neg_of_Ioo {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 2) :
    asymptoticStationary0 y < 0 := by
  have hcont : ContinuousOn asymptoticStationary0 (Icc 0 (1 / 2)) := by
    have h1 : Continuous (fun t : ℝ ↦ t * Real.log t - (1 - t) * Real.log (1 - t)) :=
      Real.continuous_mul_log.sub
        (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
    exact h1.continuousOn
  have hderiv1 : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt asymptoticStationary0 (Real.log t + Real.log (1 - t) + 2) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.1.ne')
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
        ((-1) * Real.log (1 - t) + (1 - t) * ((1 - t)⁻¹ * (-1))) t :=
      hsub.mul ((Real.hasDerivAt_log h1t).comp t hsub)
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [ht.1.ne', h1t]
    ring
  have hsc : StrictConvexOn ℝ (Icc 0 (1 / 2)) asymptoticStationary0 := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc 0 (1 / 2)) hcont ?_
    intro t ht
    rw [interior_Icc] at ht
    have hev : deriv asymptoticStationary0 =ᶠ[𝓝 t]
        (fun x : ℝ ↦ Real.log x + Real.log (1 - x) + 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact (hderiv1 x hx).deriv
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log x + Real.log (1 - x) + 2)
        (t⁻¹ + (1 - t)⁻¹ * (-1) + 0) t :=
      ((Real.hasDerivAt_log ht.1.ne').add ((Real.hasDerivAt_log h1t).comp t hsub)).add
        (hasDerivAt_const t 2)
    change 0 < deriv (deriv asymptoticStationary0) t
    rw [hev.deriv_eq, hd2.deriv]
    have hpos : 0 < t⁻¹ - (1 - t)⁻¹ := by
      rw [sub_pos, inv_lt_inv₀ (by linarith [ht.2]) ht.1]
      linarith [ht.2]
    linarith
  have h0 : asymptoticStationary0 0 = 0 := by simp [asymptoticStationary0_def]
  have hhalf : asymptoticStationary0 (1 / 2) = 0 := by rw [asymptoticStationary0_def]; norm_num
  have hcomb := hsc.2 (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
    (by norm_num) (by linarith : 0 < 1 - 2 * y) (by linarith : 0 < 2 * y) (by ring)
  have hy_eq : (1 - 2 * y) • (0 : ℝ) + (2 * y) • (1 / 2 : ℝ) = y := by
    simp only [smul_eq_mul]; ring
  rw [hy_eq, h0, hhalf] at hcomb
  simpa using hcomb

private theorem asymptoticStationary0_pos_of_Ioo {y : ℝ} (hy0 : 1 / 2 < y) (hy1 : y < 1) :
    0 < asymptoticStationary0 y := by
  have hsym : asymptoticStationary0 y = -asymptoticStationary0 (1 - y) := by
    rw [asymptoticStationary0_def, asymptoticStationary0_def]; ring_nf
  rw [hsym, neg_pos]
  exact asymptoticStationary0_neg_of_Ioo (by linarith) (by linarith)

/-- On the closed unit interval $[0, 1]$, the asymptotic stationary equation
$y \ln y - (1 - y) \ln(1 - y) = 0$ has exactly the three roots $y = 0, \frac{1}{2}, 1$. -/
theorem asymptoticStationary0_eq_zero_iff_mem_Icc {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    asymptoticStationary0 y = 0 ↔ y = 0 ∨ y = 1 / 2 ∨ y = 1 := by
  constructor
  · intro h
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · exact Or.inl rfl
    rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · exact Or.inr (Or.inr rfl)
    rcases lt_trichotomy y (1 / 2) with hlt | rfl | hgt
    · exact absurd h (asymptoticStationary0_neg_of_Ioo hy0 hlt).ne
    · exact Or.inr (Or.inl rfl)
    · exact absurd h (asymptoticStationary0_pos_of_Ioo hgt hy1).ne'
  · rintro (rfl | rfl | rfl)
    · simp [asymptoticStationary0_def]
    · rw [asymptoticStationary0_def]; norm_num
    · simp [asymptoticStationary0_def]

/-- On the open unit interval $(0, 1)$, the asymptotic stationary equation has the unique root
$y = 1 / 2$. -/
theorem asymptoticStationary0_eq_zero_iff_mem_Ioo {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    asymptoticStationary0 y = 0 ↔ y = 1 / 2 := by
  rw [asymptoticStationary0_eq_zero_iff_mem_Icc ⟨hy.1.le, hy.2.le⟩]
  constructor
  · rintro (rfl | h | rfl)
    · exact absurd hy.1 (lt_irrefl 0)
    · exact h
    · exact absurd hy.2 (lt_irrefl 1)
  · intro h
    exact Or.inr (Or.inl h)

/-- Asymptotic optimal repetition count $n = -\ln P_f^{(\mathrm{T})} / \ln 2$ solving
$(P_f^{(\mathrm{T})})^{1/n} = 1 / 2$. -/
noncomputable def optimalRepetitions0 (pf : ℝ) : ℝ :=
  -Real.log pf / Real.log 2

theorem optimalRepetitions0_def (pf : ℝ) :
    optimalRepetitions0 pf = -Real.log pf / Real.log 2 := by
  rfl

/-- Equivalent reciprocal-logarithm expression $n = 1 / \log_{P_f^{(\mathrm{T})}}(1/2)$ for the
asymptotic optimal repetition count. -/
theorem optimalRepetitions0_eq_inv_logb {pf : ℝ} (hpf0 : 0 < pf) (hpf1 : pf < 1) :
    optimalRepetitions0 pf = (Real.logb pf (1 / 2))⁻¹ := by
  rw [optimalRepetitions0_def, Real.logb, inv_div, one_div, Real.log_inv]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlogpf : Real.log pf ≠ 0 := (Real.log_neg hpf0 hpf1).ne
  field_simp [hlog2, hlogpf]

/-- For $P_f^{(\mathrm{T})} \in (0, 1)$, the asymptotic optimal repetition count is strictly
positive. -/
theorem optimalRepetitions0_pos {pf : ℝ} (hpf0 : 0 < pf) (hpf1 : pf < 1) :
    0 < optimalRepetitions0 pf := by
  rw [optimalRepetitions0_def]
  exact div_pos (neg_pos.mpr (Real.log_neg hpf0 hpf1)) (Real.log_pos one_lt_two)

/-- For $P_f^{(\mathrm{T})} \in (0, 1)$ and $n > 0$, $(P_f^{(\mathrm{T})})^{1/n} = 1 / 2$ holds if
and only if $n = \mathrm{optimalRepetitions0}(P_f^{(\mathrm{T})})$. -/
theorem rpow_inv_eq_half_iff {pf n : ℝ} (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) :
    pf ^ (1 / n) = 1 / 2 ↔ n = optimalRepetitions0 pf := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  constructor
  · intro h
    have hlog := congrArg Real.log h
    rw [Real.log_rpow hpf0, one_div, one_div, Real.log_inv] at hlog
    rw [optimalRepetitions0_def]
    field_simp [hn.ne', hlog2] at hlog ⊢
    linarith
  · rintro rfl
    rw [optimalRepetitions0_def, Real.rpow_def_of_pos hpf0]
    have hlogpf : Real.log pf ≠ 0 := (Real.log_neg hpf0 hpf1).ne
    have hexp : Real.log pf * (1 / (-Real.log pf / Real.log 2)) = -Real.log 2 := by
      field_simp [hlog2, hlogpf]
    rw [hexp, Real.exp_neg, Real.exp_log zero_lt_two, one_div]

/-- Continuous large-$d$ approximation
$\frac{\ln P_f^{(\mathrm{T})}}{((1/2)^{1/d} - 1) \ln 2}$ for the minimum number of resource
units. -/
noncomputable def continuousMinRU0 (pf d : ℝ) : ℝ :=
  Real.log pf / (((1 / 2 : ℝ) ^ (1 / d) - 1) * Real.log 2)

theorem continuousMinRU0_def (pf d : ℝ) :
    continuousMinRU0 pf d = Real.log pf / (((1 / 2 : ℝ) ^ (1 / d) - 1) * Real.log 2) := by
  rfl

/-- Integer ceiling approximation
$\left\lceil \frac{\ln P_f^{(\mathrm{T})}}{((1/2)^{1/d} - 1) \ln 2} \right\rceil$ for the minimum
required number of resource units. -/
noncomputable def minRequiredRU0 (pf d : ℝ) : ℤ :=
  ⌈continuousMinRU0 pf d⌉

theorem minRequiredRU0_def (pf d : ℝ) :
    minRequiredRU0 pf d = ⌈continuousMinRU0 pf d⌉ := by
  rfl

/-- Substituting the asymptotic optimal repetition count into `continuousRequiredRU0` yields
`continuousMinRU0`. -/
theorem continuousRequiredRU0_optimalRepetitions0 {pf : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (d : ℝ) :
    continuousRequiredRU0 pf (optimalRepetitions0 pf) d = continuousMinRU0 pf d := by
  have hn : 0 < optimalRepetitions0 pf := optimalRepetitions0_pos hpf0 hpf1
  have hy : pf ^ (1 / optimalRepetitions0 pf) = 1 / 2 :=
    (rpow_inv_eq_half_iff hpf0 hpf1 hn).mpr rfl
  rw [continuousRequiredRU0_def, continuousMinRU0_def, hy, optimalRepetitions0_def]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12, div_div, neg_div, ← div_neg]
  congr 1
  ring

/-- Substituting the asymptotic optimal repetition count into `requiredRU0` yields
`minRequiredRU0`. -/
theorem requiredRU0_optimalRepetitions0 {pf : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (d : ℝ) :
    requiredRU0 pf (optimalRepetitions0 pf) d = minRequiredRU0 pf d := by
  rw [requiredRU0_def, minRequiredRU0_def, continuousRequiredRU0_optimalRepetitions0 hpf0 hpf1 d]

/-! ### Finite-$d$ Unimodality, Unique Global Minimizer, and Asymptotic Convergence -/

private noncomputable def psi0 (h y : ℝ) : ℝ :=
  ((1 - y) ^ (1 - h) - (1 - y)) / h + y * Real.log y

private theorem stationaryNumerator0_eq_mul_psi0 {pf n d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) (hd : 0 < d) :
    stationaryNumerator0 pf n d =
      (1 / d) * (1 - pf ^ (1 / n)) ^ (1 / d - 1) * psi0 (1 / d) (pf ^ (1 / n)) := by
  have hy := rpow_inv_mem_Ioo hpf0 hpf1 hn
  have h1y : 0 < 1 - pf ^ (1 / n) := sub_pos.mpr hy.2
  have hpow1 : (1 - pf ^ (1 / n)) ^ (1 / d - 1) * (1 - pf ^ (1 / n)) ^ (1 - 1 / d) = 1 := by
    rw [← Real.rpow_add h1y]
    have : 1 / d - 1 + (1 - 1 / d) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hpow2 : (1 - pf ^ (1 / n)) ^ (1 / d - 1) * (1 - pf ^ (1 / n)) =
      (1 - pf ^ (1 / n)) ^ (1 / d) := by
    calc (1 - pf ^ (1 / n)) ^ (1 / d - 1) * (1 - pf ^ (1 / n))
        = (1 - pf ^ (1 / n)) ^ (1 / d - 1) * (1 - pf ^ (1 / n)) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = (1 - pf ^ (1 / n)) ^ (1 / d - 1 + 1) := (Real.rpow_add h1y _ _).symm
      _ = (1 - pf ^ (1 / n)) ^ (1 / d) := by ring_nf
  have hlog : Real.log (pf ^ (1 / n)) = Real.log pf / n := by
    rw [Real.log_rpow hpf0, one_div, div_eq_inv_mul]
  rw [stationaryNumerator0_def, psi0, hlog]
  have hstep : (1 / d) * (1 - pf ^ (1 / n)) ^ (1 / d - 1) *
      (((1 - pf ^ (1 / n)) ^ (1 - 1 / d) - (1 - pf ^ (1 / n))) / (1 / d) +
        pf ^ (1 / n) * (Real.log pf / n)) =
      (1 - pf ^ (1 / n)) ^ (1 / d - 1) * (1 - pf ^ (1 / n)) ^ (1 - 1 / d) -
        (1 - pf ^ (1 / n)) ^ (1 / d - 1) * (1 - pf ^ (1 / n)) +
        Real.log pf * pf ^ (1 / n) / (d * n) * (1 - pf ^ (1 / n)) ^ (1 / d - 1) := by
    field_simp [hd.ne', hn.ne']
  rw [hstep, hpow1, hpow2]

private theorem asymptoticStationary0_lt_psi0 {h y : ℝ}
    (hh : 0 < h) (hy0 : 0 < y) (hy1 : y < 1) :
    asymptoticStationary0 y < psi0 h y := by
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  have hlog_neg : Real.log (1 - y) < 0 := Real.log_neg h1y (sub_lt_self 1 hy0)
  have hx_pos : 0 < -h * Real.log (1 - y) := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hh) hlog_neg
  have hexp : -h * Real.log (1 - y) + 1 < Real.exp (-h * Real.log (1 - y)) :=
    Real.add_one_lt_exp hx_pos.ne'
  have hrpow : (1 - y) ^ (1 - h) = (1 - y) * Real.exp (-h * Real.log (1 - y)) := by
    rw [Real.rpow_def_of_pos h1y]
    have hmul : Real.log (1 - y) * (1 - h) = Real.log (1 - y) + (-h * Real.log (1 - y)) := by ring
    rw [hmul, Real.exp_add, Real.exp_log h1y]
  rw [asymptoticStationary0_def, psi0, hrpow]
  have hquot : -(1 - y) * Real.log (1 - y) <
      ((1 - y) * Real.exp (-h * Real.log (1 - y)) - (1 - y)) / h := by
    rw [lt_div_iff₀ hh]
    nlinarith
  linarith

private theorem hasDerivAt_psi0 {h y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    HasDerivAt (psi0 h) ((1 - (1 - h) * (1 - y) ^ (-h)) / h + Real.log y + 1) y := by
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) y := (hasDerivAt_id y).const_sub 1
  have hr := hsub.rpow_const (p := 1 - h) (Or.inl h1y.ne')
  have hnum := (hr.sub hsub).div_const h
  have hlog := (hasDerivAt_id y).mul (Real.hasDerivAt_log hy0.ne')
  refine (hnum.add hlog).congr_deriv ?_
  have hsub_h : 1 - h - 1 = -h := by ring
  dsimp only [id]
  rw [hsub_h, mul_inv_cancel₀ hy0.ne']
  ring

private theorem psi0_exp_neg_two_lt_zero {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    psi0 h (Real.exp (-2)) < 0 := by
  have he2_pos : 0 < Real.exp (-2) := Real.exp_pos _
  have he2_lt : Real.exp (-2) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  have hcont : ContinuousOn (psi0 h) (Icc 0 (Real.exp (-2))) := by
    have h1 : Continuous (fun y : ℝ ↦ ((1 - y) ^ (1 - h) - (1 - y)) / h) :=
      ((((continuous_const.sub continuous_id).rpow_const
        (fun _ ↦ Or.inr (sub_pos.mpr hh1).le)).sub
        (continuous_const.sub continuous_id)).div_const h)
    exact (h1.add Real.continuous_mul_log).continuousOn
  have hanti : StrictAntiOn (psi0 h) (Icc 0 (Real.exp (-2))) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.exp (-2))) hcont ?_
    intro y hy
    rw [interior_Icc] at hy
    rw [(hasDerivAt_psi0 hy.1 (lt_trans hy.2 he2_lt)).deriv]
    have h1y_pos : 0 < 1 - y := sub_pos.mpr (lt_trans hy.2 he2_lt)
    have hpow : 1 < (1 - y) ^ (-h) := by
      rw [Real.rpow_neg h1y_pos.le]
      exact one_lt_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos h1y_pos h,
        Real.rpow_lt_one h1y_pos.le (sub_lt_self 1 hy.1) hh0⟩
    have hfrac : (1 - (1 - h) * (1 - y) ^ (-h)) / h < 1 := by
      rw [div_lt_one hh0]; nlinarith
    have hlog : Real.log y < -2 := by
      simpa [Real.log_exp] using Real.log_lt_log hy.1 hy.2
    linarith
  have h0 : psi0 h 0 = 0 := by simp [psi0]
  rw [← h0]
  exact hanti (left_mem_Icc.mpr he2_pos.le) (right_mem_Icc.mpr he2_pos.le) he2_pos

private theorem exists_unique_zero_psi0 {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    ∃ y ∈ Ioo (0 : ℝ) (1 / 2), psi0 h y = 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) y, psi0 h t < 0) ∧
      (∀ t ∈ Ioo y 1, 0 < psi0 h t) := by
  rcases eq_or_lt_of_le hh1 with rfl | hh1'
  · refine ⟨Real.exp (-1), ⟨Real.exp_pos (-1), ?_⟩, ?_, ?_, ?_⟩
    · rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    · simp [psi0]
    · intro t ht
      have hlog : Real.log t < -1 := by simpa [Real.log_exp] using Real.log_lt_log ht.1 ht.2
      have hpsi : psi0 1 t = t * (1 + Real.log t) := by simp [psi0]; ring
      rw [hpsi]
      exact mul_neg_of_pos_of_neg ht.1 (by linarith)
    · intro t ht
      have hlog : -1 < Real.log t := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (-1)) ht.1
      have hpsi : psi0 1 t = t * (1 + Real.log t) := by simp [psi0]; ring
      rw [hpsi]
      exact mul_pos (lt_trans (Real.exp_pos (-1)) ht.1) (by linarith)
  · have hcont : Continuous (psi0 h) := by
      have h1 : Continuous (fun y : ℝ ↦ ((1 - y) ^ (1 - h) - (1 - y)) / h) :=
        ((((continuous_const.sub continuous_id).rpow_const
          (fun _ ↦ Or.inr (sub_pos.mpr hh1').le)).sub
          (continuous_const.sub continuous_id)).div_const h)
      exact h1.add Real.continuous_mul_log
    have hpsi0 : psi0 h 0 = 0 := by simp [psi0]
    have hpsi1 : psi0 h 1 = 0 := by simp [psi0, Real.zero_rpow (sub_pos.mpr hh1').ne']
    have he2_lt_half : Real.exp (-2) < 1 / 2 := by
      have hexp2 : (2 : ℝ) < Real.exp 2 := by
        have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
        linarith
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
      simpa using hexp2
    have hpsi_half : 0 < psi0 h (1 / 2) := by
      have := asymptoticStationary0_lt_psi0 hh0 (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      have h0 : asymptoticStationary0 (1 / 2) = 0 := by rw [asymptoticStationary0_def]; norm_num
      linarith
    have hpsi_e2 : psi0 h (Real.exp (-2)) < 0 := psi0_exp_neg_two_lt_zero hh0 hh1'
    rcases intermediate_value_Icc he2_lt_half.le hcont.continuousOn ⟨hpsi_e2.le, hpsi_half.le⟩ with
      ⟨ystar, hystar_mem, hystar_zero⟩
    have hystar_pos : 0 < ystar := lt_of_lt_of_le (Real.exp_pos (-2)) hystar_mem.1
    have hystar_lt_half : ystar < 1 / 2 := lt_of_le_of_ne hystar_mem.2 (fun heq ↦ by
      rw [heq] at hystar_zero; linarith)
    let d1 : ℝ → ℝ := fun y ↦ (1 - (1 - h) * (1 - y) ^ (-h)) / h + Real.log y + 1
    let d2 : ℝ → ℝ := fun y ↦ 1 / y - (1 - h) * (1 - y) ^ (-h - 1)
    have hd2_eq : ∀ y ∈ Ioo (0 : ℝ) 1, deriv (deriv (psi0 h)) y = d2 y := by
      intro y hy
      have hev : deriv (psi0 h) =ᶠ[𝓝 y] d1 := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with x hx
        exact (hasDerivAt_psi0 hx.1 hx.2).deriv
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) y := (hasDerivAt_id y).const_sub 1
      have hr := hsub.rpow_const (p := -h) (Or.inl (sub_pos.mpr hy.2).ne')
      have h1 := ((hr.const_mul (1 - h)).const_sub 1).div_const h
      have htot : HasDerivAt d1
          (-((1 - h) * (-1 * -h * (1 - y) ^ (-h - 1))) / h + y⁻¹ + 0) y :=
        (h1.add (Real.hasDerivAt_log hy.1.ne')).add (hasDerivAt_const y 1)
      rw [hev.deriv_eq, htot.deriv]
      dsimp only [d2]
      field_simp [hh0.ne', hy.1.ne']
      ring
    have hd2_anti : StrictAntiOn d2 (Ioo 0 1) := by
      intro a ha b hb hab
      have h1 : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha.1 hab
      have h1b_pos : 0 < 1 - b := sub_pos.mpr hb.2
      have hpow_lt : (1 - b) ^ (h + 1) < (1 - a) ^ (h + 1) :=
        Real.rpow_lt_rpow h1b_pos.le (sub_lt_sub_left hab 1) (by linarith)
      have hpow_neg : (1 - a) ^ (-h - 1) < (1 - b) ^ (-h - 1) := by
        have heq1 : -h - 1 = -(h + 1) := by ring
        rw [heq1, Real.rpow_neg (sub_pos.mpr ha.2).le, Real.rpow_neg h1b_pos.le]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos h1b_pos _) hpow_lt
      have hmul := mul_lt_mul_of_pos_left hpow_neg (sub_pos.mpr hh1')
      dsimp only [d2]
      linarith
    have hd2_quarter : 0 < d2 (1 / 4) := by
      dsimp only [d2]
      have h1 : (1 - (1 / 4 : ℝ)) ^ (-h - 1) < 4 := by
        have heq : -h - 1 = -(h + 1) := by ring
        rw [heq, Real.rpow_neg (by norm_num)]
        have hp1 : (1 / 2 : ℝ) ^ (h + 1) < (1 - 1 / 4 : ℝ) ^ (h + 1) :=
          Real.rpow_lt_rpow (by norm_num) (by norm_num) (by linarith)
        have hp2 : (1 / 2 : ℝ) ^ (2 : ℝ) < (1 / 2 : ℝ) ^ (h + 1) :=
          Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by linarith)
        have hsq : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by norm_num
        rw [inv_lt_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)]
        linarith
      have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 4) (-h - 1)
      have h2 : (1 - h) * (1 - (1 / 4 : ℝ)) ^ (-h - 1) < 4 := by nlinarith
      norm_num at h2 ⊢
      linarith
    have hd2_right : d2 ((1 + h) / 2) < 0 := by
      dsimp only [d2]
      have h1y : 1 - (1 + h) / 2 = (1 - h) / 2 := by ring
      have h1y_pos : 0 < (1 - h) / 2 := by linarith
      rw [h1y]
      have hpow : 1 < ((1 - h) / 2) ^ (-h) := by
        rw [Real.rpow_neg h1y_pos.le]
        exact one_lt_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos h1y_pos h,
          Real.rpow_lt_one h1y_pos.le (by linarith) hh0⟩
      have hsplit : ((1 - h) / 2) ^ (-h - 1) = ((1 - h) / 2) ^ (-h) * ((1 - h) / 2)⁻¹ := by
        have : -h - 1 = -h + (-1) := by ring
        rw [this, Real.rpow_add h1y_pos, Real.rpow_neg_one]
      rw [hsplit]
      have hcancel : (1 - h) * ((1 - h) / 2)⁻¹ = 2 := by field_simp [(sub_pos.mpr hh1').ne']
      have hprod : 2 < (1 - h) * (((1 - h) / 2) ^ (-h) * ((1 - h) / 2)⁻¹) := by
        calc (2 : ℝ) = 1 * ((1 - h) * ((1 - h) / 2)⁻¹) := by rw [hcancel, one_mul]
          _ < ((1 - h) / 2) ^ (-h) * ((1 - h) * ((1 - h) / 2)⁻¹) := by rw [hcancel]; linarith
          _ = (1 - h) * (((1 - h) / 2) ^ (-h) * ((1 - h) / 2)⁻¹) := by ring
      have hinv : 1 / ((1 + h) / 2) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
      linarith
    have hcont_d2 : ContinuousOn d2 (Icc (1 / 4) ((1 + h) / 2)) := by
      refine ContinuousOn.sub ?_ ?_
      · exact continuousOn_const.div continuousOn_id (fun y hy ↦ by linarith [hy.1])
      · refine continuousOn_const.mul ?_
        have hsub : ContinuousOn (fun y : ℝ ↦ 1 - y) (Icc (1 / 4) ((1 + h) / 2)) :=
          continuousOn_const.sub continuousOn_id
        exact hsub.rpow_const (fun y hy ↦ Or.inl (by linarith [hy.2]))
    rcases intermediate_value_Icc' (by linarith : (1 / 4 : ℝ) ≤ (1 + h) / 2) hcont_d2
      ⟨hd2_right.le, hd2_quarter.le⟩ with ⟨yinf, hyinf_mem, hyinf_zero⟩
    have hyinf_pos : 0 < yinf := by linarith [hyinf_mem.1]
    have hyinf_lt : yinf < 1 := by linarith [hyinf_mem.2]
    have hconv : StrictConvexOn ℝ (Icc 0 yinf) (psi0 h) := by
      refine strictConvexOn_of_deriv2_pos (convex_Icc 0 yinf) hcont.continuousOn ?_
      intro y hy
      rw [interior_Icc] at hy
      change 0 < deriv (deriv (psi0 h)) y
      rw [hd2_eq y ⟨hy.1, lt_trans hy.2 hyinf_lt⟩, ← hyinf_zero]
      exact hd2_anti ⟨hy.1, lt_trans hy.2 hyinf_lt⟩ ⟨hyinf_pos, hyinf_lt⟩ hy.2
    have hconc : StrictConcaveOn ℝ (Icc yinf 1) (psi0 h) := by
      refine strictConcaveOn_of_deriv2_neg (convex_Icc yinf 1) hcont.continuousOn ?_
      intro y hy
      rw [interior_Icc] at hy
      change deriv (deriv (psi0 h)) y < 0
      rw [hd2_eq y ⟨lt_trans hyinf_pos hy.1, hy.2⟩, ← hyinf_zero]
      exact hd2_anti ⟨hyinf_pos, hyinf_lt⟩ ⟨lt_trans hyinf_pos hy.1, hy.2⟩ hy.1
    -- Helper: strict convexity on [0, yinf] between 0 and b <= yinf
    have hconv_lt : ∀ a b, 0 < a → a < b → b ≤ yinf →
        psi0 h a < (a / b) * psi0 h b := by
      intro a b ha hab hb
      have hb0 : 0 < b := lt_trans ha hab
      have hc := hconv.2 (left_mem_Icc.mpr hyinf_pos.le) ⟨hb0.le, hb⟩ hb0.ne
        (sub_pos.mpr ((div_lt_one hb0).mpr hab)) (div_pos ha hb0) (by ring)
      have heq : (1 - a / b) • (0 : ℝ) + (a / b) • b = a := by
        simp only [smul_eq_mul, mul_zero, zero_add]
        exact div_mul_cancel₀ a hb0.ne'
      rw [heq, hpsi0] at hc
      simpa [smul_eq_mul] using hc
    -- Helper: strict concavity on [yinf, 1] between a >= yinf and 1
    have hconc_gt : ∀ a b, yinf ≤ a → a < b → b < 1 →
        ((1 - b) / (1 - a)) * psi0 h a < psi0 h b := by
      intro a b ha hab hb1
      have h1a : 0 < 1 - a := by linarith
      have hc := hconc.2 ⟨ha, (lt_trans hab hb1).le⟩ (right_mem_Icc.mpr hyinf_lt.le)
        (lt_trans hab hb1).ne (div_pos (sub_pos.mpr hb1) h1a)
        (div_pos (sub_pos.mpr hab) h1a) (by field_simp [h1a.ne']; ring)
      have heq : ((1 - b) / (1 - a)) • a + ((b - a) / (1 - a)) • (1 : ℝ) = b := by
        simp only [smul_eq_mul]; field_simp [h1a.ne']; ring
      rw [heq, hpsi1] at hc
      simpa [smul_eq_mul] using hc
    refine ⟨ystar, ⟨hystar_pos, hystar_lt_half⟩, hystar_zero, ?_, ?_⟩
    · intro t ht
      by_cases hcase : ystar ≤ yinf
      · have := hconv_lt t ystar ht.1 ht.2 hcase
        rw [hystar_zero, mul_zero] at this
        exact this
      · push Not at hcase
        have hyinf_neg : psi0 h yinf < 0 := by
          by_contra! hge
          have hgt := hconc_gt yinf ystar le_rfl hcase (by linarith)
          have hnonneg : 0 ≤ ((1 - ystar) / (1 - yinf)) * psi0 h yinf :=
            mul_nonneg (div_nonneg (by linarith) (by linarith)) hge
          linarith
        rcases lt_trichotomy t yinf with hlt | rfl | hgt
        · have h1 := hconv_lt t yinf ht.1 hlt le_rfl
          have h2 : (t / yinf) * psi0 h yinf < 0 :=
            mul_neg_of_pos_of_neg (div_pos ht.1 hyinf_pos) hyinf_neg
          linarith
        · exact hyinf_neg
        · have hgt' := hconc_gt t ystar hgt.le ht.2 (by linarith)
          rw [hystar_zero] at hgt'
          have hpos : 0 < (1 - ystar) / (1 - t) :=
            div_pos (by linarith [hystar_lt_half]) (by linarith [ht.2, hystar_lt_half])
          nlinarith
    · intro t ht
      by_cases hcase : ystar ≤ yinf
      · have hyinf_nonneg : 0 ≤ psi0 h yinf := by
          rcases eq_or_lt_of_le hcase with rfl | hlt
          · exact hystar_zero.ge
          · have h1 := hconv_lt ystar yinf hystar_pos hlt le_rfl
            rw [hystar_zero] at h1
            have hpos : 0 < ystar / yinf := div_pos hystar_pos hyinf_pos
            nlinarith
        by_cases ht_le : t ≤ yinf
        · have h1 := hconv_lt ystar t hystar_pos ht.1 ht_le
          rw [hystar_zero] at h1
          have hpos : 0 < ystar / t := div_pos hystar_pos (lt_trans hystar_pos ht.1)
          nlinarith
        · push Not at ht_le
          have h1 := hconc_gt yinf t le_rfl ht_le ht.2
          have hnonneg : 0 ≤ ((1 - t) / (1 - yinf)) * psi0 h yinf :=
            mul_nonneg (div_nonneg (by linarith [ht.2]) (by linarith)) hyinf_nonneg
          linarith
      · push Not at hcase
        have h1 := hconc_gt ystar t hcase.le ht.1 ht.2
        rw [hystar_zero, mul_zero] at h1
        exact h1

private noncomputable def exactOptimalY0 (h : ℝ) : ℝ :=
  if hh : 0 < h ∧ h ≤ 1 then (exists_unique_zero_psi0 hh.1 hh.2).choose else 0

private theorem exactOptimalY0_spec {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    exactOptimalY0 h ∈ Ioo (0 : ℝ) (1 / 2) ∧ psi0 h (exactOptimalY0 h) = 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) (exactOptimalY0 h), psi0 h t < 0) ∧
      (∀ t ∈ Ioo (exactOptimalY0 h) 1, 0 < psi0 h t) := by
  have hh : 0 < h ∧ h ≤ 1 := ⟨hh0, hh1⟩
  simpa [exactOptimalY0, hh] using (exists_unique_zero_psi0 hh0 hh1).choose_spec

/-- Exact finite-$d$ optimal repetition count $n^*(P_f^{(\mathrm{T})}, d) =
\ln P_f^{(\mathrm{T})} / \ln y^*(1/d)$ minimizing `continuousRequiredRU0 pf n d` over $n > 0$
for $P_f^{(\mathrm{T})} \in (0, 1)$ and $d \ge 1$ (and $0$ outside that domain). -/
noncomputable def exactOptimalRepetitions0 (pf d : ℝ) : ℝ :=
  if pf ∈ Ioo (0 : ℝ) 1 ∧ 1 ≤ d then
    Real.log pf / Real.log (exactOptimalY0 (1 / d))
  else 0

private theorem rpow_inv_exactOptimalRepetitions0 {pf d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hd : 1 ≤ d) :
    pf ^ (1 / exactOptimalRepetitions0 pf d) = exactOptimalY0 (1 / d) := by
  have hd0 : 0 < d := by linarith
  have hh0 : 0 < 1 / d := one_div_pos.mpr hd0
  have hh1 : 1 / d ≤ 1 := (div_le_one hd0).mpr hd
  have hy := (exactOptimalY0_spec hh0 hh1).1
  have hlogy : Real.log (exactOptimalY0 (1 / d)) ≠ 0 :=
    (Real.log_neg hy.1 (by linarith [hy.2])).ne
  have hlogpf : Real.log pf ≠ 0 := (Real.log_neg hpf0 hpf1).ne
  have hdom : pf ∈ Ioo (0 : ℝ) 1 ∧ 1 ≤ d := ⟨⟨hpf0, hpf1⟩, hd⟩
  simp only [exactOptimalRepetitions0, hdom, and_self, ↓reduceIte]
  rw [Real.rpow_def_of_pos hpf0]
  have hexp : Real.log pf * (1 / (Real.log pf / Real.log (exactOptimalY0 (1 / d)))) =
      Real.log (exactOptimalY0 (1 / d)) := by
    field_simp [hlogy, hlogpf]
  rw [hexp, Real.exp_log hy.1]

/-- For $P_f^{(\mathrm{T})} \in (0, 1)$ and $d \ge 1$, the exact finite-$d$ optimal repetition
count is strictly positive. -/
theorem exactOptimalRepetitions0_pos {pf d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hd : 1 ≤ d) :
    0 < exactOptimalRepetitions0 pf d := by
  have hd0 : 0 < d := by linarith
  have hy := (exactOptimalY0_spec (one_div_pos.mpr hd0) ((div_le_one hd0).mpr hd)).1
  have hdom : pf ∈ Ioo (0 : ℝ) 1 ∧ 1 ≤ d := ⟨⟨hpf0, hpf1⟩, hd⟩
  simp only [exactOptimalRepetitions0, hdom, and_self, ↓reduceIte]
  exact div_pos_of_neg_of_neg (Real.log_neg hpf0 hpf1) (Real.log_neg hy.1 (by linarith [hy.2]))

/-- For every finite $d \ge 1$ and $P_f^{(\mathrm{T})} \in (0, 1)$, the exact optimal repetition
count is strictly smaller than the asymptotic optimal repetition count
$-\ln P_f^{(\mathrm{T})} / \ln 2$. -/
theorem exactOptimalRepetitions0_lt_optimalRepetitions0 {pf d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hd : 1 ≤ d) :
    exactOptimalRepetitions0 pf d < optimalRepetitions0 pf := by
  have hd0 : 0 < d := by linarith
  have hy := (exactOptimalY0_spec (one_div_pos.mpr hd0) ((div_le_one hd0).mpr hd)).1
  have hdom : pf ∈ Ioo (0 : ℝ) 1 ∧ 1 ≤ d := ⟨⟨hpf0, hpf1⟩, hd⟩
  simp only [exactOptimalRepetitions0, hdom, and_self, ↓reduceIte]
  rw [optimalRepetitions0_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogy : Real.log (exactOptimalY0 (1 / d)) < -Real.log 2 := by
    have := Real.log_lt_log hy.1 hy.2
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at this
    exact this
  have hneg_pf : 0 < -Real.log pf := neg_pos.mpr (Real.log_neg hpf0 hpf1)
  have hneg_y : Real.log 2 < -Real.log (exactOptimalY0 (1 / d)) := by linarith
  have hrew : Real.log pf / Real.log (exactOptimalY0 (1 / d)) =
      (-Real.log pf) / (-Real.log (exactOptimalY0 (1 / d))) := by
    rw [neg_div_neg_eq]
  rw [hrew]
  exact div_lt_div_of_pos_left hneg_pf hlog2 hneg_y

/-- The derivative of `continuousRequiredRU0 pf · d` vanishes at `exactOptimalRepetitions0 pf d`. -/
theorem deriv_continuousRequiredRU0_exactOptimalRepetitions0 {pf d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hd : 1 ≤ d) :
    deriv (fun x ↦ continuousRequiredRU0 pf x d) (exactOptimalRepetitions0 pf d) = 0 := by
  have hd0 : 0 < d := by linarith
  have hn := exactOptimalRepetitions0_pos hpf0 hpf1 hd
  rw [deriv_continuousRequiredRU0_eq_zero_iff hpf0 hpf1 hn hd0,
    stationaryNumerator0_eq_mul_psi0 hpf0 hpf1 hn hd0,
    rpow_inv_exactOptimalRepetitions0 hpf0 hpf1 hd,
    (exactOptimalY0_spec (one_div_pos.mpr hd0) ((div_le_one hd0).mpr hd)).2.1, mul_zero]

private theorem rpow_inv_strictMono {pf : ℝ} (hpf0 : 0 < pf) (hpf1 : pf < 1) :
    StrictMonoOn (fun n : ℝ ↦ pf ^ (1 / n)) (Ioi 0) := by
  intro a ha b hb hab
  exact Real.rpow_lt_rpow_of_exponent_gt hpf0 hpf1 (one_div_lt_one_div_of_lt ha hab)

private theorem continuousOn_continuousRequiredRU0 {pf d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hd : 0 < d) :
    ContinuousOn (fun x ↦ continuousRequiredRU0 pf x d) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_continuousRequiredRU0 hpf0 hpf1 hx hd).continuousAt.continuousWithinAt

/-- For $P_f^{(\mathrm{T})} \in (0, 1)$ and $d \ge 1$, the continuous required resource function
$f(n)$ is strictly decreasing on $(0, n^*(P_f^{(\mathrm{T})}, d)]$. -/
theorem strictAntiOn_continuousRequiredRU0_left {pf d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hd : 1 ≤ d) :
    StrictAntiOn (fun x ↦ continuousRequiredRU0 pf x d)
      (Ioc 0 (exactOptimalRepetitions0 pf d)) := by
  have hd0 : 0 < d := by linarith
  have hnstar := exactOptimalRepetitions0_pos hpf0 hpf1 hd
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (exactOptimalRepetitions0 pf d))
    ((continuousOn_continuousRequiredRU0 hpf0 hpf1 hd0).mono Ioc_subset_Ioi_self) ?_
  intro x hx
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_continuousRequiredRU0 hpf0 hpf1 hx.1 hd0).deriv]
  have hden := denom_continuousRequiredRU0_mem_Ioo hpf0 hpf1 hx.1 hd0
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hden.1)
  rw [stationaryNumerator0_eq_mul_psi0 hpf0 hpf1 hx.1 hd0]
  have hy := rpow_inv_mem_Ioo hpf0 hpf1 hx.1
  have hylt : pf ^ (1 / x) < exactOptimalY0 (1 / d) := by
    rw [← rpow_inv_exactOptimalRepetitions0 hpf0 hpf1 hd]
    exact rpow_inv_strictMono hpf0 hpf1 hx.1 hnstar hx.2
  have hpsi := (exactOptimalY0_spec (one_div_pos.mpr hd0) ((div_le_one hd0).mpr hd)).2.2.1
    _ ⟨hy.1, hylt⟩
  have hfac : 0 < (1 / d) * (1 - pf ^ (1 / x)) ^ (1 / d - 1) :=
    mul_pos (one_div_pos.mpr hd0) (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) _)
  exact mul_neg_of_pos_of_neg hfac hpsi

/-- For $P_f^{(\mathrm{T})} \in (0, 1)$ and $d \ge 1$, the continuous required resource function
$f(n)$ is strictly increasing on $[n^*(P_f^{(\mathrm{T})}, d), \infty)$. -/
theorem strictMonoOn_continuousRequiredRU0_right {pf d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hd : 1 ≤ d) :
    StrictMonoOn (fun x ↦ continuousRequiredRU0 pf x d)
      (Ici (exactOptimalRepetitions0 pf d)) := by
  have hd0 : 0 < d := by linarith
  have hnstar := exactOptimalRepetitions0_pos hpf0 hpf1 hd
  refine strictMonoOn_of_deriv_pos (convex_Ici (exactOptimalRepetitions0 pf d))
    ((continuousOn_continuousRequiredRU0 hpf0 hpf1 hd0).mono
      (Ici_subset_Ioi.mpr hnstar)) ?_
  intro x hx
  rw [interior_Ici] at hx
  have hx0 : 0 < x := lt_trans hnstar hx
  rw [(hasDerivAt_continuousRequiredRU0 hpf0 hpf1 hx0 hd0).deriv]
  have hden := denom_continuousRequiredRU0_mem_Ioo hpf0 hpf1 hx0 hd0
  apply div_pos _ (sq_pos_of_pos hden.1)
  rw [stationaryNumerator0_eq_mul_psi0 hpf0 hpf1 hx0 hd0]
  have hy := rpow_inv_mem_Ioo hpf0 hpf1 hx0
  have hygt : exactOptimalY0 (1 / d) < pf ^ (1 / x) := by
    rw [← rpow_inv_exactOptimalRepetitions0 hpf0 hpf1 hd]
    exact rpow_inv_strictMono hpf0 hpf1 hnstar hx0 hx
  have hpsi := (exactOptimalY0_spec (one_div_pos.mpr hd0) ((div_le_one hd0).mpr hd)).2.2.2
    _ ⟨hygt, hy.2⟩
  have hfac : 0 < (1 / d) * (1 - pf ^ (1 / x)) ^ (1 / d - 1) :=
    mul_pos (one_div_pos.mpr hd0) (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) _)
  exact mul_pos hfac hpsi

/-- Strict uniqueness of the finite-$d$ global minimizer: for every $n > 0$ distinct from
`exactOptimalRepetitions0 pf d`, `continuousRequiredRU0 pf n d` is strictly larger than the
minimum value. -/
theorem continuousRequiredRU0_exactOptimalRepetitions0_lt {pf d n : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hd : 1 ≤ d) (hn : 0 < n)
    (hne : n ≠ exactOptimalRepetitions0 pf d) :
    continuousRequiredRU0 pf (exactOptimalRepetitions0 pf d) d <
      continuousRequiredRU0 pf n d := by
  have hnstar := exactOptimalRepetitions0_pos hpf0 hpf1 hd
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictAntiOn_continuousRequiredRU0_left hpf0 hpf1 hd ⟨hn, hlt.le⟩ ⟨hnstar, le_rfl⟩ hlt
  · exact strictMonoOn_continuousRequiredRU0_right hpf0 hpf1 hd le_rfl hgt.le hgt

/-- For $P_f^{(\mathrm{T})} \in (0, 1)$ and $d \ge 1$, `exactOptimalRepetitions0 pf d` attains
the global minimum of `continuousRequiredRU0 pf · d` on $(0, \infty)$. -/
theorem isMinOn_continuousRequiredRU0_exactOptimalRepetitions0 {pf d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hd : 1 ≤ d) :
    IsMinOn (fun x ↦ continuousRequiredRU0 pf x d) (Ioi 0) (exactOptimalRepetitions0 pf d) := by
  intro n hn
  by_cases hne : n = exactOptimalRepetitions0 pf d
  · rw [hne]; exact le_rfl
  · exact (continuousRequiredRU0_exactOptimalRepetitions0_lt hpf0 hpf1 hd hn hne).le

private theorem tendsto_exactOptimalY0_inv :
    Tendsto (fun d : ℝ ↦ exactOptimalY0 (1 / d)) atTop (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let y0 : ℝ := max (1 / 4) (1 / 2 - ε / 2)
  have hy0_pos : 0 < y0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hy0_lt : y0 < 1 / 2 := max_lt (by norm_num) (by linarith)
  have hy0_gt : 1 / 2 - ε < y0 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have h1y0 : 0 < 1 - y0 := by linarith
  have hlim : Tendsto (fun h : ℝ ↦ psi0 h y0) (𝓝[≠] 0) (𝓝 (asymptoticStationary0 y0)) := by
    have h1 : Tendsto (fun h : ℝ ↦ (((1 - y0)⁻¹) ^ h - 1) / h) (𝓝[≠] 0)
        (𝓝 (Real.log (1 - y0)⁻¹)) :=
      tendsto_rpow_sub_one_div (inv_pos.mpr h1y0)
    have h2 := (h1.const_mul (1 - y0)).add (tendsto_const_nhds (x := y0 * Real.log y0))
    have heq_lim : (1 - y0) * Real.log (1 - y0)⁻¹ + y0 * Real.log y0 =
        asymptoticStationary0 y0 := by
      rw [Real.log_inv, asymptoticStationary0_def]; ring
    rw [heq_lim] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hrpow : (1 - y0) ^ (1 - h) = (1 - y0) * ((1 - y0)⁻¹) ^ h := by
      rw [Real.inv_rpow h1y0.le, ← Real.rpow_neg h1y0.le, mul_comm,
        ← Real.rpow_add_one h1y0.ne']
      congr 1; ring
    rw [psi0, hrpow]
    field_simp [hh]
  have hinv_tendsto : Tendsto (fun d : ℝ ↦ 1 / d) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    exact one_div_ne_zero hd.ne'
  have hpsi_neg : ∀ᶠ d in atTop, psi0 (1 / d) y0 < 0 :=
    (hlim.comp hinv_tendsto).eventually
      (Iio_mem_nhds (asymptoticStationary0_neg_of_Ioo hy0_pos hy0_lt))
  rcases eventually_atTop.mp (hpsi_neg.and (eventually_ge_atTop (1 : ℝ))) with ⟨N, hN⟩
  refine ⟨N, fun d hd ↦ ?_⟩
  rcases hN d hd with ⟨hneg, hd1⟩
  have hd0 : 0 < d := by linarith
  have hspec := exactOptimalY0_spec (one_div_pos.mpr hd0) ((div_le_one hd0).mpr hd1)
  have hy_gt : y0 < exactOptimalY0 (1 / d) := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hneg; linarith [hspec.2.1]
    · have := hspec.2.2.2 y0 ⟨hlt, by linarith⟩
      linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hspec.1.2]

/-- As $d \to \infty$, the exact finite-$d$ optimal repetition count converges to the asymptotic
optimal repetition count $-\ln P_f^{(\mathrm{T})} / \ln 2$. -/
theorem tendsto_exactOptimalRepetitions0 {pf : ℝ} (hpf0 : 0 < pf) (hpf1 : pf < 1) :
    Tendsto (fun d : ℝ ↦ exactOptimalRepetitions0 pf d) atTop (𝓝 (optimalRepetitions0 pf)) := by
  have hlog : Tendsto (fun d : ℝ ↦ Real.log (exactOptimalY0 (1 / d))) atTop
      (𝓝 (Real.log (1 / 2))) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp tendsto_exactOptimalY0_inv
  have hdiv : Tendsto (fun d : ℝ ↦ Real.log pf / Real.log (exactOptimalY0 (1 / d))) atTop
      (𝓝 (Real.log pf / Real.log (1 / 2))) :=
    tendsto_const_nhds.div hlog
      (by rw [one_div, Real.log_inv]; exact neg_ne_zero.mpr (Real.log_pos one_lt_two).ne')
  have hlim : Real.log pf / Real.log (1 / 2) = optimalRepetitions0 pf := by
    rw [optimalRepetitions0_def, one_div, Real.log_inv, div_neg, neg_div]
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with d hd
  have hdom : pf ∈ Ioo (0 : ℝ) 1 ∧ 1 ≤ d := ⟨⟨hpf0, hpf1⟩, hd⟩
  simp only [exactOptimalRepetitions0, hdom, and_self, ↓reduceIte]

/-- As $d \to \infty$, the ratio of the exact minimum required resource units to $d$ converges to
$-\ln P_f^{(\mathrm{T})} / (\ln 2)^2$. -/
theorem tendsto_exactMinRU0_div_d {pf : ℝ} (hpf0 : 0 < pf) (hpf1 : pf < 1) :
    Tendsto (fun d : ℝ ↦ continuousRequiredRU0 pf (exactOptimalRepetitions0 pf d) d / d)
      atTop (𝓝 (-(Real.log pf / (Real.log 2) ^ 2))) := by
  have hlog_sub : Tendsto (fun d : ℝ ↦ Real.log (1 - exactOptimalY0 (1 / d))) atTop
      (𝓝 (Real.log (1 - 1 / 2))) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp
      (tendsto_const_nhds.sub tendsto_exactOptimalY0_inv)
  have hu_tendsto : Tendsto (fun d : ℝ ↦ (1 / d) * Real.log (1 - exactOptimalY0 (1 / d)))
      atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).mul hlog_sub
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with d hd
      have hd0 : 0 < d := by linarith
      have hy := (exactOptimalY0_spec (one_div_pos.mpr hd0) ((div_le_one hd0).mpr hd)).1
      exact mul_ne_zero (one_div_ne_zero hd0.ne')
        (Real.log_neg (by linarith [hy.2]) (by linarith [hy.1])).ne
  have hexp_slope : Tendsto (fun u : ℝ ↦ (Real.exp u - 1) / u) (𝓝[≠] 0) (𝓝 1) := by
    simpa [sub_zero, Real.exp_zero, smul_eq_mul, inv_mul_eq_div] using
      (Real.hasDerivAt_exp 0).tendsto_slope_zero
  have hden_lim : Tendsto
      (fun d : ℝ ↦ (1 - (1 - exactOptimalY0 (1 / d)) ^ (1 / d)) / (1 / d))
      atTop (𝓝 (Real.log 2)) := by
    have hprod := (hlog_sub.neg).mul (hexp_slope.comp hu_tendsto)
    have hlim_eq : -Real.log (1 - 1 / 2) * 1 = Real.log 2 := by
      have : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
      rw [this, Real.log_inv]; ring
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with d hd
    have hd0 : 0 < d := by linarith
    have hy := (exactOptimalY0_spec (one_div_pos.mpr hd0) ((div_le_one hd0).mpr hd)).1
    have h1y : 0 < 1 - exactOptimalY0 (1 / d) := by linarith [hy.2]
    have hlog_ne : Real.log (1 - exactOptimalY0 (1 / d)) ≠ 0 :=
      (Real.log_neg h1y (by linarith [hy.1])).ne
    dsimp only [Function.comp_apply, Pi.mul_apply]
    rw [Real.rpow_def_of_pos h1y]
    have hcomm : Real.log (1 - exactOptimalY0 (1 / d)) * (1 / d) =
        (1 / d) * Real.log (1 - exactOptimalY0 (1 / d)) := mul_comm _ _
    rw [hcomm]
    field_simp [hd0.ne', hlog_ne]
    ring
  have hquot := (tendsto_exactOptimalRepetitions0 hpf0 hpf1).div hden_lim
    (Real.log_pos one_lt_two).ne'
  have hlim_eq : optimalRepetitions0 pf / Real.log 2 = -(Real.log pf / (Real.log 2) ^ 2) := by
    rw [optimalRepetitions0_def, div_div, neg_div, sq]
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with d hd
  have hd0 : 0 < d := by linarith
  dsimp only [Pi.div_apply]
  rw [continuousRequiredRU0_def, rpow_inv_exactOptimalRepetitions0 hpf0 hpf1 hd]
  field_simp [hd0.ne']

/-! ### Maclaurin Expansion and Ceiling-vs-Floor Identity -/

/-- Exact Maclaurin approximation $-\lceil \frac{d}{\ln^2 2} \ln P_f^{(\mathrm{T})} \rceil$
for the minimum number of resource units. -/
noncomputable def maclaurinMinRU0Exact (pf d : ℝ) : ℤ :=
  -⌈d / (Real.log 2) ^ 2 * Real.log pf⌉

theorem maclaurinMinRU0Exact_def (pf d : ℝ) :
    maclaurinMinRU0Exact pf d = -⌈d / (Real.log 2) ^ 2 * Real.log pf⌉ := by
  rfl

/-- Decimal Maclaurin approximation $-\lceil 2.0814 \cdot d \cdot \ln P_f^{(\mathrm{T})} \rceil$
for the minimum number of resource units. -/
noncomputable def maclaurinMinRU0Decimal (pf d : ℝ) : ℤ :=
  -⌈(2.0814 : ℝ) * d * Real.log pf⌉

theorem maclaurinMinRU0Decimal_def (pf d : ℝ) :
    maclaurinMinRU0Decimal pf d = -⌈(2.0814 : ℝ) * d * Real.log pf⌉ := by
  rfl

/-- Substituting the first-order Maclaurin approximation
$(1/2)^{1/d} \approx 1 + \frac{1}{d}\ln(1/2)$ into `continuousMinRU0` gives
$-\frac{d}{\ln^2 2} \ln P_f^{(\mathrm{T})}$. -/
theorem maclaurin_substitution_continuousMinRU0 (pf : ℝ) {d : ℝ} (hd : d ≠ 0) :
    Real.log pf / ((1 + (1 / d) * Real.log (1 / 2) - 1) * Real.log 2) =
      -(d / (Real.log 2) ^ 2 * Real.log pf) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  field_simp [hd, hlog2]
  ring

/-- As $d \to \infty$, `continuousMinRU0 pf d / d` converges to
$-\ln P_f^{(\mathrm{T})} / (\ln 2)^2$. -/
theorem tendsto_continuousMinRU0_div (pf : ℝ) :
    Tendsto (fun d : ℝ ↦ continuousMinRU0 pf d / d) atTop
      (𝓝 (-(Real.log pf / (Real.log 2) ^ 2))) := by
  have hinv : Tendsto (fun d : ℝ ↦ 1 / d) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    exact one_div_ne_zero hd.ne'
  have hslope : Tendsto (fun d : ℝ ↦ ((1 / 2 : ℝ) ^ (1 / d) - 1) / (1 / d)) atTop
      (𝓝 (Real.log (1 / 2))) :=
    (tendsto_rpow_sub_one_div (by norm_num : (0 : ℝ) < 1 / 2)).comp hinv
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hden := hslope.mul_const (Real.log 2)
  have hden_ne : Real.log (1 / 2) * Real.log 2 ≠ 0 := by
    rw [one_div, Real.log_inv]
    exact mul_ne_zero (neg_ne_zero.mpr hlog2) hlog2
  have hquot := tendsto_const_nhds (x := Real.log pf) |>.div hden hden_ne
  have hlim : Real.log pf / (Real.log (1 / 2) * Real.log 2) =
      -(Real.log pf / (Real.log 2) ^ 2) := by
    rw [one_div, Real.log_inv]
    field_simp [hlog2]
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
  dsimp only [Pi.div_apply]
  rw [continuousMinRU0_def]
  field_simp [hd.ne']

/-- As $d \to \infty$, the ratio of the exact minimum required resource units to the asymptotic
approximation `continuousMinRU0 pf d` converges to $1$. -/
theorem tendsto_exactMinRU0_div_continuousMinRU0 {pf : ℝ} (hpf0 : 0 < pf) (hpf1 : pf < 1) :
    Tendsto (fun d : ℝ ↦
        continuousRequiredRU0 pf (exactOptimalRepetitions0 pf d) d / continuousMinRU0 pf d)
      atTop (𝓝 1) := by
  have hne : -(Real.log pf / (Real.log 2) ^ 2) ≠ 0 := by
    refine neg_ne_zero.mpr (div_ne_zero (Real.log_neg hpf0 hpf1).ne ?_)
    exact pow_ne_zero 2 (Real.log_pos one_lt_two).ne'
  have hdiv := (tendsto_exactMinRU0_div_d hpf0 hpf1).div (tendsto_continuousMinRU0_div pf) hne
  rw [div_self hne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
  dsimp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ hd.ne' _ _

/-- Numerical bounds confirming $1 / (\ln 2)^2 \in (2.08136, 2.0814)$, matching the four-decimal
rounding $2.0814$. -/
theorem inv_log_two_sq_bounds :
    (2.08136 : ℝ) < 1 / (Real.log 2) ^ 2 ∧ 1 / (Real.log 2) ^ 2 < 2.0814 := by
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hsq_pos : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos (Real.log_pos one_lt_two)
  constructor
  · rw [lt_div_iff₀ hsq_pos]
    nlinarith
  · rw [div_lt_iff₀ hsq_pos]
    nlinarith

/-- Pulling a minus sign out of the ceiling function produces the floor: $-\lceil -x \rceil =
\lfloor x \rfloor$. -/
theorem neg_ceil_neg_eq_floor (x : ℝ) : -⌈-x⌉ = ⌊x⌋ := by
  rw [Int.ceil_neg, neg_neg]

/-- For every non-integer real number $x$, $-\lceil -x \rceil < \lceil x \rceil$. -/
theorem neg_ceil_neg_lt_ceil {x : ℝ} (hx : ¬ ∃ k : ℤ, (k : ℝ) = x) : -⌈-x⌉ < ⌈x⌉ := by
  rw [neg_ceil_neg_eq_floor]
  by_contra! hge
  have h1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have h2 : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
  have h3 : (⌈x⌉ : ℝ) ≤ (⌊x⌋ : ℝ) := Int.cast_le.mpr hge
  exact hx ⟨⌊x⌋, le_antisymm h1 (le_trans h2 h3)⟩

/-! ### Non-Convexity Disproof -/

/-- Non-vacuity witness: the parameters $P_f^{(\mathrm{T})} = 1/2$ and $d = 2$ used in
`not_convexOn_continuousRequiredRU0` satisfy all standing hypotheses $0 < P_f^{(\mathrm{T})} < 1$
and $d \ge 1$. -/
theorem nonconvex_witness_mem_standing_hypotheses :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) ≤ 2 := by
  norm_num

/-- Counterexample refuting the claim that $f(n)$ is convex on $[1, \infty)$: at
$P_f^{(\mathrm{T})} = 1/2$ and $d = 2$, $f(52) > \frac{1}{2}(f(4) + f(100))$. -/
theorem not_convexOn_continuousRequiredRU0 :
    ¬ ConvexOn ℝ (Ici (1 : ℝ)) (fun n ↦ continuousRequiredRU0 (1 / 2) n 2) := by
  intro hconv
  have hmid := hconv.2 (show (4 : ℝ) ∈ Ici 1 by norm_num)
    (show (100 : ℝ) ∈ Ici 1 by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h52 : (1 / 2 : ℝ) • (4 : ℝ) + (1 / 2 : ℝ) • (100 : ℝ) = 52 := by
    simp only [smul_eq_mul]; norm_num
  rw [h52] at hmid
  simp only [smul_eq_mul] at hmid
  have hlog2_lo : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.70 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  -- Elementary exponential bounds for 1 - (1/2)^(1/n)
  have hub_sub : ∀ n : ℝ, 0 < n → 1 - (1 / 2 : ℝ) ^ (1 / n) ≤ 0.70 / n := by
    intro n hn
    have heq : (1 / 2 : ℝ) ^ (1 / n) = Real.exp (-(Real.log 2 / n)) := by
      rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]
      congr 1; ring
    rw [heq]
    have hexp := Real.add_one_le_exp (-(Real.log 2 / n))
    have hdiv : Real.log 2 / n ≤ 0.70 / n := div_le_div_of_nonneg_right hlog2_hi.le hn.le
    linarith
  have hlb_sub : ∀ n : ℝ, 0 < n → 0.69 / (n + 0.70) ≤ 1 - (1 / 2 : ℝ) ^ (1 / n) := by
    intro n hn
    have heq : (1 / 2 : ℝ) ^ (1 / n) = (Real.exp (Real.log 2 / n))⁻¹ := by
      rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv, ← Real.exp_neg]
      congr 1; ring
    rw [heq]
    have hpos : 0 < 1 + Real.log 2 / n := by positivity
    have hinv : (Real.exp (Real.log 2 / n))⁻¹ ≤ (1 + Real.log 2 / n)⁻¹ :=
      inv_anti₀ hpos (by linarith [Real.add_one_le_exp (Real.log 2 / n)])
    have hrew : 1 - (1 + Real.log 2 / n)⁻¹ = Real.log 2 / (n + Real.log 2) := by
      have hne1 : 1 + Real.log 2 / n ≠ 0 := hpos.ne'
      have hne2 : n + Real.log 2 ≠ 0 := by linarith [Real.log_pos one_lt_two]
      field_simp [hn.ne', hne1, hne2]
      ring
    have hfrac : 0.69 / (n + 0.70) ≤ Real.log 2 / (n + Real.log 2) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith [Real.log_pos one_lt_two])]
      nlinarith
    linarith
  have hrpow_le : ∀ {x c : ℝ}, 0 ≤ x → 0 ≤ c → x ≤ c ^ 2 → x ^ (1 / 2 : ℝ) ≤ c := by
    intro x c hx hc hxc
    have h1 := Real.rpow_le_rpow hx hxc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 : (c ^ 2) ^ (1 / 2 : ℝ) = c := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc]; norm_num
    linarith
  have hle_rpow : ∀ {x c : ℝ}, 0 ≤ c → c ^ 2 ≤ x → c ≤ x ^ (1 / 2 : ℝ) := by
    intro x c hc hcx
    have h1 := Real.rpow_le_rpow (sq_nonneg c) hcx (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 : (c ^ 2) ^ (1 / 2 : ℝ) = c := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc]; norm_num
    linarith
  have hf4 : continuousRequiredRU0 (1 / 2) 4 2 ≤ 4 / 0.58 := by
    rw [continuousRequiredRU0_def]
    have hs := hub_sub 4 (by norm_num)
    have h1y : 0 ≤ 1 - (1 / 2 : ℝ) ^ (1 / 4 : ℝ) :=
      (sub_pos.mpr (rpow_inv_mem_Ioo (by norm_num) (by norm_num) (by norm_num)).2).le
    have hr := hrpow_le h1y (by norm_num : (0 : ℝ) ≤ 0.42) (by linarith)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hf100 : continuousRequiredRU0 (1 / 2) 100 2 ≤ 100 / 0.91 := by
    rw [continuousRequiredRU0_def]
    have hs := hub_sub 100 (by norm_num)
    have h1y : 0 ≤ 1 - (1 / 2 : ℝ) ^ (1 / 100 : ℝ) :=
      (sub_pos.mpr (rpow_inv_mem_Ioo (by norm_num) (by norm_num) (by norm_num)).2).le
    have hr := hrpow_le h1y (by norm_num : (0 : ℝ) ≤ 0.09) (by linarith)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hf52 : 52 / 0.89 ≤ continuousRequiredRU0 (1 / 2) 52 2 := by
    rw [continuousRequiredRU0_def]
    have hs := hlb_sub 52 (by norm_num)
    have hr := hle_rpow (x := 1 - (1 / 2 : ℝ) ^ (1 / 52 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 0.11) (by linarith)
    have hden := denom_continuousRequiredRU0_mem_Ioo (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) (by norm_num : (0 : ℝ) < 52) (by norm_num : (0 : ℝ) < 2)
    exact div_le_div_of_nonneg_left (by norm_num) hden.1 (by linarith)
  linarith

end Papers.arxiv_2306_06393
