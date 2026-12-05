module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masha Naslidnyk, Motonobu Kanagawa, Toni
   Karvonen, Maren Mahsereci, "Comparing Scale Parameter Estimators for Gaussian Process
   Interpolation with the Brownian Motion Prior: Leave-One-Out Cross Validation and Maximum
   Likelihood", arXiv:2307.07466 (v1), https://arxiv.org/abs/2307.07466, DOI:
   https://doi.org/10.1137/23M1586884. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Papers.arxiv_2307_07466.Consistency
public import Papers.arxiv_2307_07466.Random

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Credible Intervals, Expected Calibration Ratios, and Realization Witnesses

This module formalizes Section 5 (`\label{sec:discussion}`, `main.tex:838-915`) and Section 7.5
(`\label{sec:proofs-discussion}`, `main.tex:1473-1518`) of `arXiv:2307.07466v1`, together with the
boundary blow-up counterexample and $\delta$-interior repair for $l = 0, 0 < H < 1 / 2$ and
canonical probability-space realization witnesses under standard Lean axioms:

1. **Credible intervals and expected calibration ratios** (`\label{eq:CI-discus}`,
`main.tex:845, 862, 907`):
   - `credibleInterval`: $[m_N(x) - \alpha \hat{\sigma} \sqrt{k_N(x)},
     m_N(x) + \alpha \hat{\sigma} \sqrt{k_N(x)}]$.
   - `expectedPostErrorSq`, `normExpectedError`: $\mathbb{E}[(f(x) - m_N(x))^2]$ and
     $\mathbb{E}[(f(x) - m_N(x))^2] / k_N(x)$, with exact closed-form subinterval evaluations on
     $(x_{n-1}, x_n)$ for both $l = 0$ and $l = 1$.
   - `expectedRatioCV`, `expectedRatioML`, `expectedRatioICV`:
     $R_{\mathrm{CV}}^{\mathbb{E}}(x, N)$, $R_{\mathrm{ML}}^{\mathbb{E}}(x, N)$, and
     $R_{\mathrm{ICV}}^{\mathbb{E}}(x, N)$.
2. **Supremum asymptotic rates (`\label{res:uq-theorem-exp}`, `main.tex:870-891, 907-912`)**:
   - Throughout $l = 0, 1 / 2 \le H < 1$ and $l = 1, 0 < H < 1$,
     $\sup_{x \in [0, T]} R^{\mathbb{E}}$
     is finite and satisfies the exact $\Theta(\cdot)$ rates of `\label{res:uq-theorem-exp}` and
     `main.tex:907-912`:
     $\Theta(1)$ for CV on $0 < l + H \le 3 / 2$ and $\Theta(N^{1 - 2H})$ on $3 / 2 \le l + H < 2$;
     $\Theta(1)$ for ML on $l = 0, 1 / 2 \le H < 1$ and $\Theta(N^{-2H})$ on $l = 1, 0 < H < 1$;
     $\Theta(1)$ for ICV on $l = 0, 1 / 2 \le H < 1$ and $l = 1, 0 < H < 1$.
3. **Rough-regime endpoint blow-up and $\delta$-interior repair (`l = 0, 0 < H < 1 / 2`)**:
   - On $(x_{n-1}, x_n)$ with $u = x - x_{n-1}$ and $v = x_n - x$,
     $\mathbb{E}[(f(x) - m_N(x))^2] / k_N(x) =
     u^{2H - 1} + v^{2H - 1} - (u + v)^{2H - 1} \to +\infty$
     as $u \to 0^+$ when $0 < H < 1 / 2$. Consequently, the set of calibration ratios over
     $x \in [0, T]$ is not bounded above for any $N \ge 2$ (`N ≥ 3` for ICV).
   - Restricting the supremum to the $\delta$-interior
     $\bigcup_n [x_{n-1} + \delta \Delta x_{n-1}, x_n - \delta \Delta x_{n-1}]$
     ($0 < \delta \le 1 / 2$)
     restores $\Theta(1)$ calibration uniformly across the entire Hurst range $0 < H < 1$.
4. **Canonical Gaussian-process realization witnesses**: concrete non-vacuity witnesses realizing
   `IsMeanCovGaussianProcess` for `gpPriorKernel l H` ($l \in \{0, 1\}, 0 < H < 1$), locally
   Hölder continuous fractional Brownian motion, and `scaledKernel σ₀Sq bmKernel`.

## Main declarations

* `Papers.arxiv_2307_07466.credibleInterval`,
  `Papers.arxiv_2307_07466.expectedPostErrorSq`,
  `Papers.arxiv_2307_07466.normExpectedError`,
  `Papers.arxiv_2307_07466.expectedRatioCV`,
  `Papers.arxiv_2307_07466.expectedRatioML`,
  `Papers.arxiv_2307_07466.expectedRatioICV`.
* `Papers.arxiv_2307_07466.uqCVRateExp`, `Papers.arxiv_2307_07466.uqMLRateExp`,
  `Papers.arxiv_2307_07466.supExpectedRatioCV_isTheta`,
  `Papers.arxiv_2307_07466.supExpectedRatioML_isTheta`,
  `Papers.arxiv_2307_07466.supExpectedRatioICV_isTheta`:
  supremum expected calibration rates (`\label{res:uq-theorem-exp}`, `main.tex:870-891, 907-912`).
* `Papers.arxiv_2307_07466.not_bddAbove_expectedRatio_of_hurst_lt_half`,
  `Papers.arxiv_2307_07466.deltaInterior`,
  `Papers.arxiv_2307_07466.supExpectedRatio_deltaInterior_isTheta`:
  unboundedness of $\{R^{\mathbb{E}}(x, N) : x \in [0, T]\}$ for $l = 0, 0 < H < 1 / 2$ and sharp
  $\Theta(1)$ repair on `deltaInterior`.
* `Papers.arxiv_2307_07466.exists_gpPrior_and_bm_realizations`:
  canonical probability-space non-vacuity witnesses.

## Source correspondence

* `main.tex`:
  * `\label{eq:CI-discus}` (`main.tex:845`): `credibleInterval`.
  * `\label{eq:ratios-expectation}` (`main.tex:862, 907`): `expectedRatioCV`, `expectedRatioML`,
    `expectedRatioICV`.
  * `\label{res:uq-theorem-exp}` (`main.tex:870-891`, ICV `main.tex:907-912`, proof
    `main.tex:1476-1518`): `supExpectedRatioCV_isTheta`, `supExpectedRatioML_isTheta`,
    `supExpectedRatioICV_isTheta`, `not_bddAbove_expectedRatio_of_hurst_lt_half`,
    `supExpectedRatio_deltaInterior_isTheta`.
-/

@[expose] public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2307_07466

/-! ### 1. Credible intervals and expected error-to-variance ratios -/

section Definitions

/-- Plug-in Gaussian-process credible interval
$[m_N(x) - \alpha \sqrt{\hat{\sigma}^2} \sqrt{k_N(x)},
  m_N(x) + \alpha \sqrt{\hat{\sigma}^2} \sqrt{k_N(x)}]$ under the Brownian motion prior. -/
noncomputable def credibleInterval {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → ℝ)
    (σHatSq α x : ℝ) : Set ℝ :=
  let m := gpZeroPostMean bmKernel xs f x
  let r := α * √σHatSq * √(gpZeroPostVar bmKernel xs x)
  Icc (m - r) (m + r)

/-- For $\alpha \ge 0$, the posterior mean $m_N(x)$ lies inside `credibleInterval`. -/
lemma gpZeroPostMean_mem_credibleInterval {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → ℝ)
    {σHatSq α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    gpZeroPostMean bmKernel xs f x ∈ credibleInterval xs f σHatSq α x := by
  have hr : 0 ≤ α * √σHatSq * √(gpZeroPostVar bmKernel xs x) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Expected squared posterior interpolation error $\mathbb{E}[(f(x) - m_N(x))^2]$ under the
Brownian motion prior at target point $x$. -/
noncomputable def expectedPostErrorSq {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → Ω → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, (f x ω - gpZeroPostMean bmKernel xs (f · ω) x) ^ 2 ∂P

/-- Unscaled expected squared error normalized by unit-scale posterior variance:
$\mathbb{E}[(f(x) - m_N(x))^2] / k_N(x)$. -/
noncomputable def normExpectedError {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → Ω → ℝ) (x : ℝ) : ℝ :=
  expectedPostErrorSq P xs f x / gpZeroPostVar bmKernel xs x

/-- Expected error-to-posterior-variance ratio $R_{\mathrm{CV}}^{\mathbb{E}}(x, N)$ for the
leave-one-out cross-validation scale estimator. -/
noncomputable def expectedRatioCV {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → Ω → ℝ) (x : ℝ) : ℝ :=
  expectedPostErrorSq P xs f x /
    ((∫ ω, sigmaSqCV xs (f · ω) ∂P) * gpZeroPostVar bmKernel xs x)

/-- Expected error-to-posterior-variance ratio $R_{\mathrm{ML}}^{\mathbb{E}}(x, N)$ for the
maximum-likelihood scale estimator. -/
noncomputable def expectedRatioML {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → Ω → ℝ) (x : ℝ) : ℝ :=
  expectedPostErrorSq P xs f x /
    ((∫ ω, sigmaSqML xs (f · ω) ∂P) * gpZeroPostVar bmKernel xs x)

/-- Expected error-to-posterior-variance ratio $R_{\mathrm{ICV}}^{\mathbb{E}}(x, N)$ for the
interior cross-validation scale estimator. -/
noncomputable def expectedRatioICV {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → Ω → ℝ) (x : ℝ) : ℝ :=
  expectedPostErrorSq P xs f x /
    ((∫ ω, sigmaSqICV xs (f · ω) ∂P) * gpZeroPostVar bmKernel xs x)

lemma expectedRatioCV_eq_div {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → Ω → ℝ) (x : ℝ) :
    expectedRatioCV P xs f x =
      normExpectedError P xs f x / (∫ ω, sigmaSqCV xs (f · ω) ∂P) := by
  rw [expectedRatioCV, normExpectedError, div_div, mul_comm]

lemma expectedRatioML_eq_div {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → Ω → ℝ) (x : ℝ) :
    expectedRatioML P xs f x =
      normExpectedError P xs f x / (∫ ω, sigmaSqML xs (f · ω) ∂P) := by
  rw [expectedRatioML, normExpectedError, div_div, mul_comm]

lemma expectedRatioICV_eq_div {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → Ω → ℝ) (x : ℝ) :
    expectedRatioICV P xs f x =
      normExpectedError P xs f x / (∫ ω, sigmaSqICV xs (f · ω) ∂P) := by
  rw [expectedRatioICV, normExpectedError, div_div, mul_comm]

/-- Asymptotic calibration-ratio exponent for leave-one-out cross-validation: $0$ for $l = 0$ and
$\min(1 - 2H, 0)$ for $l \ge 1$. -/
noncomputable def uqCVRateExp (l : ℕ) (H : ℝ) : ℝ :=
  if l = 0 then 0 else min (1 - 2 * H) 0

/-- Asymptotic calibration-ratio exponent for maximum likelihood: $0$ for $l = 0$ and $-2H$ for
$l \ge 1$. -/
noncomputable def uqMLRateExp (l : ℕ) (H : ℝ) : ℝ :=
  if l = 0 then 0 else -2 * H

/-- Union of $\delta$-shrunk subintervals
$\bigcup_{n=0}^{N-1} [x_n + \delta \Delta x_n, x_{n+1} - \delta \Delta x_n]$ avoiding grid
endpoints by relative margin $\delta$. -/
def deltaInterior {N : ℕ} (P : Fin (N + 1) → ℝ) (δ : ℝ) : Set ℝ :=
  ⋃ n : Fin N, Icc (P n.castSucc + δ * stepSize P n) (P n.succ - δ * stepSize P n)

end Definitions

/-! ### 2. Exact subinterval evaluations of `normExpectedError` -/

section SubintervalFormulas

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Every point $x \in [0, T]$ belongs to at least one closed partition subinterval
$[P(n), P(n+1)]$. -/
lemma exists_subinterval_of_mem_Icc {T : ℝ} {N : ℕ} (hN : 1 ≤ N) {grid : Fin (N + 1) → ℝ}
    (hgrid : IsIntervalPartition T N grid) {x : ℝ} (hx : x ∈ Icc 0 T) :
    ∃ n : Fin N, x ∈ Icc (grid n.castSucc) (grid n.succ) := by
  let S : Finset (Fin (N + 1)) := Finset.univ.filter (fun k ↦ grid k ≤ x)
  have h0_mem : (0 : Fin (N + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hgrid.2.1.symm ▸ hx.1⟩
  let k : Fin (N + 1) := S.max' ⟨0, h0_mem⟩
  have hk_le : grid k ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0_mem⟩)).2
  by_cases hlast : k.1 = N
  · have hkeq : k = Fin.last N := Fin.ext hlast
    have hx_eq : x = T := le_antisymm hx.2 (hgrid.2.2 ▸ hkeq ▸ hk_le)
    refine ⟨⟨N - 1, by omega⟩, ?_⟩
    have hs : (⟨N - 1, by omega⟩ : Fin N).succ = Fin.last N := Fin.ext (by dsimp; omega)
    rw [hs, hgrid.2.2]
    exact ⟨((hgrid.1 Fin.castSucc_lt_succ).le.trans
      (hs ▸ hgrid.2.2.le)).trans hx_eq.symm.le, hx_eq.le⟩
  · have hk_lt : k.1 < N := by have := k.2; omega
    let n : Fin N := ⟨k.1, hk_lt⟩
    have hcast : n.castSucc = k := Fin.ext rfl
    refine ⟨n, hcast.symm ▸ hk_le, ?_⟩
    by_contra hgt
    push Not at hgt
    have hmem : n.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
    have hle_max : n.succ ≤ k := Finset.le_max' S n.succ hmem
    have hval : k.1 + 1 ≤ k.1 := Fin.mk_le_mk.mp hle_max
    omega

/-- At either endpoint of $[P(n), P(n+1)]$, `gpZeroPostVar` and `normExpectedError` vanish. -/
lemma normExpectedError_eq_zero_of_endpoint {T : ℝ} {N : ℕ} {grid : Fin (N + 1) → ℝ}
    (hgrid : IsIntervalPartition T N grid) {f : ℝ → Ω → ℝ} (n : Fin N) {x : ℝ}
    (hx : x = grid n.castSucc ∨ x = grid n.succ) :
    gpZeroPostVar bmKernel (obsPts grid) x = 0 ∧
      normExpectedError P (obsPts grid) f x = 0 := by
  have hv : gpZeroPostVar bmKernel (obsPts grid) x = 0 := by
    rcases hx with rfl | rfl
    · have hle : extPt (obsPts grid) n.castSucc ≤ grid n.castSucc := by
        rw [extPt_obsPts hgrid.2.1]
      have hri : grid n.castSucc ≤ extPt (obsPts grid) n.succ := by
        rw [extPt_obsPts hgrid.2.1]; exact (hgrid.1 Fin.castSucc_lt_succ).le
      rw [gpZeroPostVar_bmKernel_interval (obsPts_pos hgrid) (strictMono_obsPts hgrid) n hle hri,
        extPt_obsPts hgrid.2.1]
      simp
    · have hle : extPt (obsPts grid) n.castSucc ≤ grid n.succ := by
        rw [extPt_obsPts hgrid.2.1]; exact (hgrid.1 Fin.castSucc_lt_succ).le
      have hri : grid n.succ ≤ extPt (obsPts grid) n.succ := by
        rw [extPt_obsPts hgrid.2.1]
      rw [gpZeroPostVar_bmKernel_interval (obsPts_pos hgrid) (strictMono_obsPts hgrid) n hle hri,
        extPt_obsPts hgrid.2.1]
      simp
  exact ⟨hv, by rw [normExpectedError, hv, div_zero]⟩

/-- Exact formula for `normExpectedError` on the open subinterval $(P(n), P(n+1))$ under
`gpPriorKernel 0 H`: setting $u = x - P(n)$ and $v = P(n+1) - x$,
$\mathbb{E}[(f(x) - m_N(x))^2] / k_N(x) = u^{2H - 1} + v^{2H - 1} - (u + v)^{2H - 1}$. -/
theorem normExpectedError_subinterval_fbm {T H : ℝ} (hH0 : 0 < H) {N : ℕ}
    {grid : Fin (N + 1) → ℝ} (hgrid : IsIntervalPartition T N grid)
    {f : ℝ → Ω → ℝ} (hf : IsMeanCovGaussianProcess f 0 (gpPriorKernel 0 H) P)
    (n : Fin N) {x : ℝ} (hx : x ∈ Ioo (grid n.castSucc) (grid n.succ)) :
    let u := x - grid n.castSucc
    let v := grid n.succ - x
    gpZeroPostVar bmKernel (obsPts grid) x = u * v / (u + v) ∧
      normExpectedError P (obsPts grid) f x =
        u ^ (2 * H - 1) + v ^ (2 * H - 1) - (u + v) ^ (2 * H - 1) := by
  let a := grid n.castSucc
  let u := x - a
  let v := grid n.succ - x
  have ha : 0 ≤ a := (mem_Icc_of_isIntervalPartition hgrid n.castSucc).1
  have hu : 0 < u := sub_pos.mpr hx.1
  have hv : 0 < v := sub_pos.mpr hx.2
  have huv : 0 < u + v := add_pos hu hv
  have hstep_eq : stepSize grid n = u + v := by rw [stepSize_apply]; dsimp [a, u, v]; ring
  have hxL : extPt (obsPts grid) n.castSucc ≤ x := by rw [extPt_obsPts hgrid.2.1]; exact hx.1.le
  have hxR : x ≤ extPt (obsPts grid) n.succ := by rw [extPt_obsPts hgrid.2.1]; exact hx.2.le
  have hkN : gpZeroPostVar bmKernel (obsPts grid) x = u * v / (u + v) := by
    rw [gpZeroPostVar_bmKernel_interval (obsPts_pos hgrid) (strictMono_obsPts hgrid) n hxL hxR,
      extPt_obsPts hgrid.2.1, extStep_obsPts hgrid.2.1, hstep_eq]
    dsimp [a, u, v]; ring
  refine ⟨hkN, ?_⟩
  have hK0 : gpPriorKernel 0 H 0 0 = 0 := by
    simp [gpPriorKernel_zero le_rfl le_rfl, fbmKernel_def,
      Real.zero_rpow (by positivity : 2 * H ≠ 0)]
  have hf0 := eval_zero_ae_eq_zero_of_isMeanCovGP hf hK0
  have hae : (fun ω ↦ (f x ω - gpZeroPostMean bmKernel (obsPts grid) (f · ω) x) ^ 2) =ᵐ[P]
      fun ω ↦ (u * (f (a + u + v) ω - f (a + u) ω) - v * (f (a + u) ω - f a ω)) ^ 2 /
        (u + v) ^ 2 := by
    filter_upwards [hf0] with ω hω0
    rw [gpZeroPostMean_bmKernel_interval (obsPts_pos hgrid) (strictMono_obsPts hgrid)
      n hxL hxR hω0, extPt_obsPts hgrid.2.1, extStep_obsPts hgrid.2.1, hstep_eq]
    have hx_au : a + u = x := by dsimp [a, u]; ring
    have hsucc_auv : a + u + v = grid n.succ := by dsimp [a, u, v]; ring
    rw [hsucc_auv, hx_au]
    field_simp [huv.ne']
    dsimp [a, u, v]
    ring
  rw [normExpectedError, expectedPostErrorSq, integral_congr_ae hae, integral_div,
    integral_weighted_diff_sq_fbm hH0 hf ha hu hv, hkN]
  field_simp [hu.ne', hv.ne', huv.ne']; rfl

/-- Exact formula for `normExpectedError` on the open subinterval $(P(n), P(n+1))$ under
`gpPriorKernel 1 H`: setting $u = x - P(n)$ and $v = P(n+1) - x$,
$\mathbb{E}[(f(x) - m_N(x))^2] / k_N(x) =
\frac{(u + v)^{2H + 1} - u^{2H + 1} - v^{2H + 1}}{2(H + 1)(2H + 1)}$. -/
theorem normExpectedError_subinterval_ifbm {T H : ℝ} (hH0 : 0 < H) {N : ℕ}
    {grid : Fin (N + 1) → ℝ} (hgrid : IsIntervalPartition T N grid)
    {f : ℝ → Ω → ℝ} (hf : IsMeanCovGaussianProcess f 0 (gpPriorKernel 1 H) P)
    (n : Fin N) {x : ℝ} (hx : x ∈ Ioo (grid n.castSucc) (grid n.succ)) :
    let u := x - grid n.castSucc
    let v := grid n.succ - x
    gpZeroPostVar bmKernel (obsPts grid) x = u * v / (u + v) ∧
      normExpectedError P (obsPts grid) f x =
        ((u + v) ^ (2 * H + 1) - u ^ (2 * H + 1) - v ^ (2 * H + 1)) /
          (2 * (H + 1) * (2 * H + 1)) := by
  let a := grid n.castSucc
  let u := x - a
  let v := grid n.succ - x
  have ha : 0 ≤ a := (mem_Icc_of_isIntervalPartition hgrid n.castSucc).1
  have hu : 0 < u := sub_pos.mpr hx.1
  have hv : 0 < v := sub_pos.mpr hx.2
  have huv : 0 < u + v := add_pos hu hv
  have hstep_eq : stepSize grid n = u + v := by rw [stepSize_apply]; dsimp [a, u, v]; ring
  have hxL : extPt (obsPts grid) n.castSucc ≤ x := by rw [extPt_obsPts hgrid.2.1]; exact hx.1.le
  have hxR : x ≤ extPt (obsPts grid) n.succ := by rw [extPt_obsPts hgrid.2.1]; exact hx.2.le
  have hkN : gpZeroPostVar bmKernel (obsPts grid) x = u * v / (u + v) := by
    rw [gpZeroPostVar_bmKernel_interval (obsPts_pos hgrid) (strictMono_obsPts hgrid) n hxL hxR,
      extPt_obsPts hgrid.2.1, extStep_obsPts hgrid.2.1, hstep_eq]
    dsimp [a, u, v]; ring
  refine ⟨hkN, ?_⟩
  have hK0 : gpPriorKernel 1 H 0 0 = 0 := by
    rw [gpPriorKernel_one le_rfl le_rfl, ifbmKernel_zero]
  have hf0 := eval_zero_ae_eq_zero_of_isMeanCovGP hf hK0
  have hae : (fun ω ↦ (f x ω - gpZeroPostMean bmKernel (obsPts grid) (f · ω) x) ^ 2) =ᵐ[P]
      fun ω ↦ (u * (f (a + u + v) ω - f (a + u) ω) - v * (f (a + u) ω - f a ω)) ^ 2 /
        (u + v) ^ 2 := by
    filter_upwards [hf0] with ω hω0
    rw [gpZeroPostMean_bmKernel_interval (obsPts_pos hgrid) (strictMono_obsPts hgrid)
      n hxL hxR hω0, extPt_obsPts hgrid.2.1, extStep_obsPts hgrid.2.1, hstep_eq]
    have hx_au : a + u = x := by dsimp [a, u]; ring
    have hsucc_auv : a + u + v = grid n.succ := by dsimp [a, u, v]; ring
    rw [hsucc_auv, hx_au]
    field_simp [huv.ne']
    dsimp [a, u, v]
    ring
  rw [normExpectedError, expectedPostErrorSq, integral_congr_ae hae, integral_div,
    integral_weighted_diff_sq_ifbm hH0 hf ha hu hv, hkN]
  have hcH : (2 * (H + 1) * (2 * H + 1) : ℝ) ≠ 0 := by positivity
  field_simp [hu.ne', hv.ne', huv.ne', hcH]; rfl

end SubintervalFormulas

/-! ### 3. Supremum asymptotic calibration rates -/

section SupremumRates

/-- Extract eventual positive constant upper and lower power bounds from `d =Θ[atTop] N ^ r` when
`d N ≥ 0` eventually. -/
private lemma eventually_sandwich_of_isTheta {d : ℕ → ℝ} {r : ℝ}
    (hd_nn : ∀ᶠ N in atTop, 0 ≤ d N)
    (hth : d =Θ[atTop] (fun N : ℕ ↦ (N : ℝ) ^ r)) :
    ∃ a₁ > 0, ∃ a₂ > 0, ∃ N₀ ≥ 1, ∀ (N : ℕ), N₀ ≤ N →
      a₁ * (N : ℝ) ^ r ≤ d N ∧ d N ≤ a₂ * (N : ℝ) ^ r := by
  obtain ⟨C_hi, hC_hi_ev⟩ := hth.1.bound
  obtain ⟨C_lo, hC_lo_ev⟩ := hth.2.bound
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hd_nn.and (hC_hi_ev.and hC_lo_ev))
  let N₀ := max M 1
  have h1 : 1 ≤ N₀ := le_max_right _ _
  have hNR0 : 0 < (N₀ : ℝ) := Nat.cast_pos.mpr h1
  rcases hM N₀ (le_max_left _ _) with ⟨hd0, hhi0, hlo0⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hNR0.le r), Real.norm_of_nonneg hd0] at hlo0
  have hC_lo_pos : 0 < C_lo := by
    by_contra hle
    push Not at hle
    have hpos : 0 < (N₀ : ℝ) ^ r := Real.rpow_pos_of_pos hNR0 r
    have hnp : C_lo * d N₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hd0
    linarith
  let a₂ := max C_hi 1
  refine ⟨1 / C_lo, by positivity, a₂, by positivity, N₀, h1, fun N hN ↦ ?_⟩
  have hNM : M ≤ N := (le_max_left M 1).trans hN
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr (h1.trans hN)
  rcases hM N hNM with ⟨hdN, hhiN, hloN⟩
  rw [Real.norm_of_nonneg hdN, Real.norm_of_nonneg (Real.rpow_nonneg hNR.le r)] at hhiN
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hNR.le r), Real.norm_of_nonneg hdN] at hloN
  refine ⟨?_, ?_⟩
  · rw [one_div, inv_mul_le_iff₀ hC_lo_pos]; linarith
  · exact hhiN.trans (mul_le_mul_of_nonneg_right (le_max_left C_hi 1) (Real.rpow_nonneg hNR.le r))

/-- Quotient supremum asymptotic helper: combines uniform numerator upper/midpoint-lower bounds on
`S N` with `d =Θ[atTop] N ^ r` to conclude `sSup ((g N · / d N) '' S N) =Θ[atTop] N ^ (p - r)`. -/
private lemma sup_div_isTheta_of_bounds {S : ℕ → Set ℝ} {g : ℕ → ℝ → ℝ} {d : ℕ → ℝ}
    {p r c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hmid : ∀ N ≥ 1, ∃ x₀ ∈ S N, c₁ * (N : ℝ) ^ p ≤ g N x₀)
    (hupper : ∀ N ≥ 1, ∀ x ∈ S N, g N x ≤ c₂ * (N : ℝ) ^ p)
    (hd_nn : ∀ᶠ N in atTop, 0 ≤ d N)
    (hd_th : d =Θ[atTop] (fun N : ℕ ↦ (N : ℝ) ^ r)) :
    (fun N : ℕ ↦ sSup ((fun x ↦ g N x / d N) '' S N)) =Θ[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (p - r)) := by
  obtain ⟨a₁, ha₁, a₂, ha₂, N₀, hN₀, hd_bds⟩ := eventually_sandwich_of_isTheta hd_nn hd_th
  refine isTheta_of_eventually_bounds (c₁ := c₁ / a₂) (c₂ := c₂ / a₁)
    (div_pos hc₁ ha₂) (div_pos hc₂ ha₁) N₀ hN₀
    (fun N hN ↦ ?_) (fun N hN ↦ ?_)
  · have hN1 : 1 ≤ N := hN₀.trans hN
    have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
    rcases hd_bds N hN with ⟨hd_lo, hd_hi⟩
    have hd_pos : 0 < d N := (mul_pos ha₁ (Real.rpow_pos_of_pos hNR r)).trans_le hd_lo
    obtain ⟨x₀, hx₀, hg₀⟩ := hmid N hN1
    have hbdd : BddAbove ((fun x ↦ g N x / d N) '' S N) := by
      refine ⟨(c₂ * (N : ℝ) ^ p) / d N, ?_⟩
      rintro y ⟨x, hx, rfl⟩
      exact div_le_div_of_nonneg_right (hupper N hN1 x hx) hd_pos.le
    calc (c₁ / a₂) * (N : ℝ) ^ (p - r)
        = (c₁ * (N : ℝ) ^ p) / (a₂ * (N : ℝ) ^ r) := by
          rw [Real.rpow_sub hNR]; field_simp [ha₂.ne', (Real.rpow_pos_of_pos hNR r).ne']
      _ ≤ g N x₀ / d N :=
          div_le_div₀ ((mul_pos hc₁ (Real.rpow_pos_of_pos hNR p)).le.trans hg₀) hg₀ hd_pos hd_hi
      _ ≤ sSup ((fun x ↦ g N x / d N) '' S N) :=
          le_csSup hbdd (Set.mem_image_of_mem _ hx₀)
  · have hN1 : 1 ≤ N := hN₀.trans hN
    have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
    rcases hd_bds N hN with ⟨hd_lo, _⟩
    have hd_pos : 0 < d N := (mul_pos ha₁ (Real.rpow_pos_of_pos hNR r)).trans_le hd_lo
    obtain ⟨x₀, hx₀, _⟩ := hmid N hN1
    have hne : ((fun x ↦ g N x / d N) '' S N).Nonempty := ⟨_, Set.mem_image_of_mem _ hx₀⟩
    refine csSup_le hne ?_
    rintro y ⟨x, hx, rfl⟩
    calc g N x / d N
        ≤ (c₂ * (N : ℝ) ^ p) / (a₁ * (N : ℝ) ^ r) :=
          div_le_div₀ (by positivity) (hupper N hN1 x hx)
            (mul_pos ha₁ (Real.rpow_pos_of_pos hNR r)) hd_lo
      _ = (c₂ / a₁) * (N : ℝ) ^ (p - r) := by
          rw [Real.rpow_sub hNR]; field_simp [ha₁.ne', (Real.rpow_pos_of_pos hNR r).ne']

/-- Uniform midpoint lower bound and `Icc 0 T` upper bound on `normExpectedError` throughout the
finite-supremum parameter range ($l = 0$ with $1 / 2 \le H < 1$, or $l = 1$ with $0 < H < 1$). -/
private lemma normExpectedError_Icc_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T : ℝ} (hT : 0 < T) {grid : (N : ℕ) → Fin (N + 1) → ℝ}
    (hgrid : ∀ N ≥ 1, IsIntervalPartition T N (grid N)) (hqu : IsQuasiUniform grid)
    {l : ℕ} {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hlH : (l = 0 ∧ 1 / 2 ≤ H) ∨ l = 1)
    {f : ℝ → Ω → ℝ} (hf : IsMeanCovGaussianProcess f 0 (gpPriorKernel l H) P) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      (∀ (N : ℕ), 1 ≤ N → ∃ x₀ ∈ Icc 0 T,
        c₁ * (N : ℝ) ^ (1 - 2 * ((l : ℝ) + H)) ≤
          normExpectedError P (obsPts (grid N)) f x₀) ∧
      (∀ (N : ℕ), 1 ≤ N → ∀ x ∈ Icc 0 T,
        normExpectedError P (obsPts (grid N)) f x ≤
          c₂ * (N : ℝ) ^ (1 - 2 * ((l : ℝ) + H))) := by
  have ⟨C, hC, _⟩ := hqu
  have hC_pos : 0 < C := zero_lt_one.trans_le hC.1
  rcases hlH with ⟨rfl, hH_ge⟩ | rfl
  · -- `l = 0`, `1 / 2 ≤ H < 1` (`q = 2 * H - 1 ∈ [0, 1)`)
    let q : ℝ := 2 * H - 1
    have hq0 : 0 ≤ q := by dsimp [q]; linarith
    have hq_lt : q < 1 := by dsimp [q]; linarith
    let c₁ : ℝ := (2 ^ (1 - q) - 1) * (T / C) ^ q
    let c₂ : ℝ := 2 * (C * T) ^ q
    have hc₁ : 0 < c₁ := by
      have h2 : (1 : ℝ) < 2 ^ (1 - q) := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : 0 < 1 - q)
      dsimp [c₁]; exact mul_pos (by linarith) (by positivity)
    have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
    refine ⟨c₁, hc₁, c₂, hc₂, fun N hN1 ↦ ?_, fun N hN1 x hx ↦ ?_⟩
    · have hPN := hgrid N hN1
      have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
      let n0 : Fin N := ⟨0, hN1⟩
      let d := stepSize (grid N) n0
      have hd_pos : 0 < d := stepSize_pos hPN n0
      let x₀ := (grid N n0.castSucc + grid N n0.succ) / 2
      have h0_eq : grid N n0.castSucc = 0 := hPN.2.1
      have h1_le : grid N n0.succ ≤ T := (mem_Icc_of_isIntervalPartition hPN n0.succ).2
      have hx₀_Ioo : x₀ ∈ Ioo (grid N n0.castSucc) (grid N n0.succ) := by
        have hlt : grid N n0.castSucc < grid N n0.succ := hPN.1 Fin.castSucc_lt_succ
        dsimp [x₀]; exact ⟨by linarith, by linarith⟩
      have hx₀_Icc : x₀ ∈ Icc 0 T :=
        ⟨by linarith [h0_eq, hx₀_Ioo.1], hx₀_Ioo.2.le.trans h1_le⟩
      refine ⟨x₀, hx₀_Icc, ?_⟩
      rw [(normExpectedError_subinterval_fbm hH0 hPN hf n0 hx₀_Ioo).2]
      have hu : x₀ - grid N n0.castSucc = d / 2 := by
        dsimp [x₀, d]; rw [stepSize_apply]; ring
      have hv : grid N n0.succ - x₀ = d / 2 := by
        dsimp [x₀, d]; rw [stepSize_apply]; ring
      rw [hu, hv, show d / 2 + d / 2 = d by ring]
      have hmid_val : (d / 2) ^ q + (d / 2) ^ q - d ^ q = (2 ^ (1 - q) - 1) * d ^ q := by
        rw [div_eq_mul_inv, Real.mul_rpow hd_pos.le (by positivity),
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
        have h2 : 2 * (2 : ℝ) ^ (-q) = (2 : ℝ) ^ (1 - q) := by
          rw [← Real.rpow_one_add' zero_le_two (by linarith)]; congr 1
        calc (d ^ q * (2 : ℝ) ^ (-q)) + (d ^ q * (2 : ℝ) ^ (-q)) - d ^ q
            = (2 * (2 : ℝ) ^ (-q) - 1) * d ^ q := by ring
          _ = (2 ^ (1 - q) - 1) * d ^ q := by rw [h2]
      change c₁ * (N : ℝ) ^ (1 - 2 * ((0 : ℕ) + H)) ≤
        (d / 2) ^ q + (d / 2) ^ q - d ^ q
      rw [Nat.cast_zero, zero_add, hmid_val]
      have hd_lo := (stepSize_rpow_bounds_of_isQuasiUniformWith hT hN1 hgrid hC q n0).1
      have hlo' : (T / C) ^ q * (N : ℝ) ^ (1 - 2 * H) ≤ d ^ q := by
        rcases eq_or_lt_of_le hq0 with hq_eq | hq_pos
        · rw [← hq_eq] at hd_lo ⊢
          simp [show (1 - 2 * H : ℝ) = -q by dsimp [q]; ring, ← hq_eq]
        · rw [ite_eq_right (not_le.mpr hq_pos),
            show -q = 1 - 2 * H by dsimp [q]; ring] at hd_lo
          exact hd_lo
      have h2_pos : 0 ≤ (2 : ℝ) ^ (1 - q) - 1 := by
        have h2 : (1 : ℝ) ≤ 2 ^ (1 - q) := Real.one_le_rpow one_le_two (by linarith)
        linarith
      calc c₁ * (N : ℝ) ^ (1 - 2 * H)
          = (2 ^ (1 - q) - 1) * ((T / C) ^ q * (N : ℝ) ^ (1 - 2 * H)) := by dsimp [c₁]; ring
        _ ≤ (2 ^ (1 - q) - 1) * d ^ q := mul_le_mul_of_nonneg_left hlo' h2_pos
    · have hPN := hgrid N hN1
      have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
      obtain ⟨n, hn⟩ := exists_subinterval_of_mem_Icc hN1 hPN hx
      rw [Nat.cast_zero, zero_add]
      by_cases hend : x = grid N n.castSucc ∨ x = grid N n.succ
      · rw [(normExpectedError_eq_zero_of_endpoint hPN n hend).2]
        positivity
      · push Not at hend
        have hx_Ioo : x ∈ Ioo (grid N n.castSucc) (grid N n.succ) :=
          ⟨lt_of_le_of_ne hn.1 hend.1.symm, lt_of_le_of_ne hn.2 hend.2⟩
        rw [(normExpectedError_subinterval_fbm hH0 hPN hf n hx_Ioo).2]
        let u := x - grid N n.castSucc
        let v := grid N n.succ - x
        have hu_pos : 0 < u := sub_pos.mpr hx_Ioo.1
        have hv_pos : 0 < v := sub_pos.mpr hx_Ioo.2
        have huv_eq : u + v = stepSize (grid N) n := by
          dsimp [u, v]; rw [stepSize_apply]; ring
        have hd_hi := (stepSize_sandwich_of_isQuasiUniformWith hN1 hgrid hC n).2
        have hu_le : u ≤ C * T / (N : ℝ) := (by linarith : u ≤ u + v).trans (huv_eq ▸ hd_hi)
        have hv_le : v ≤ C * T / (N : ℝ) := (by linarith : v ≤ u + v).trans (huv_eq ▸ hd_hi)
        have h1 : u ^ q ≤ (C * T / (N : ℝ)) ^ q := Real.rpow_le_rpow hu_pos.le hu_le hq0
        have h2 : v ^ q ≤ (C * T / (N : ℝ)) ^ q := Real.rpow_le_rpow hv_pos.le hv_le hq0
        have h3 : 0 ≤ (u + v) ^ q := Real.rpow_nonneg (add_pos hu_pos hv_pos).le q
        have hpow : (C * T / (N : ℝ)) ^ q = (C * T) ^ q * (N : ℝ) ^ (1 - 2 * H) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow hNR.le, ← Real.rpow_neg hNR.le]
          congr 2; dsimp [q]; ring
        change u ^ q + v ^ q - (u + v) ^ q ≤ c₂ * (N : ℝ) ^ (1 - 2 * H)
        dsimp [c₂]; linarith [hpow]
  · -- `l = 1`, `0 < H < 1` (`p = 2 * H + 1 > 1`)
    let p : ℝ := 2 * H + 1
    let cH : ℝ := 2 * (H + 1) * (2 * H + 1)
    have hcH : 0 < cH := by positivity
    let c₁ : ℝ := ((1 - (2 : ℝ) ^ (-2 * H)) * (T / C) ^ p) / cH
    let c₂ : ℝ := ((C * T) ^ p) / cH
    have hc₁ : 0 < c₁ := by
      have h2 : (2 : ℝ) ^ (-2 * H) < 1 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -2 * H < 0)
      dsimp [c₁]; exact div_pos (mul_pos (by linarith) (by positivity)) hcH
    have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
    refine ⟨c₁, hc₁, c₂, hc₂, fun N hN1 ↦ ?_, fun N hN1 x hx ↦ ?_⟩
    · have hPN := hgrid N hN1
      have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
      let n0 : Fin N := ⟨0, hN1⟩
      let d := stepSize (grid N) n0
      have hd_pos : 0 < d := stepSize_pos hPN n0
      let x₀ := (grid N n0.castSucc + grid N n0.succ) / 2
      have h0_eq : grid N n0.castSucc = 0 := hPN.2.1
      have h1_le : grid N n0.succ ≤ T := (mem_Icc_of_isIntervalPartition hPN n0.succ).2
      have hx₀_Ioo : x₀ ∈ Ioo (grid N n0.castSucc) (grid N n0.succ) := by
        have hlt : grid N n0.castSucc < grid N n0.succ := hPN.1 Fin.castSucc_lt_succ
        dsimp [x₀]; exact ⟨by linarith, by linarith⟩
      have hx₀_Icc : x₀ ∈ Icc 0 T :=
        ⟨by linarith [h0_eq, hx₀_Ioo.1], hx₀_Ioo.2.le.trans h1_le⟩
      refine ⟨x₀, hx₀_Icc, ?_⟩
      rw [(normExpectedError_subinterval_ifbm hH0 hPN hf n0 hx₀_Ioo).2]
      have hu : x₀ - grid N n0.castSucc = d / 2 := by
        dsimp [x₀, d]; rw [stepSize_apply]; ring
      have hv : grid N n0.succ - x₀ = d / 2 := by
        dsimp [x₀, d]; rw [stepSize_apply]; ring
      rw [hu, hv, show d / 2 + d / 2 = d by ring]
      have hmid_val : (d ^ p - (d / 2) ^ p - (d / 2) ^ p) / cH =
          ((1 - (2 : ℝ) ^ (-2 * H)) / cH) * d ^ p := by
        rw [div_eq_mul_inv d 2, Real.mul_rpow hd_pos.le (by positivity),
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
        have h2 : 2 * (2 : ℝ) ^ (-p) = (2 : ℝ) ^ (-2 * H) := by
          rw [← Real.rpow_one_add' zero_le_two (by dsimp [p]; linarith)]; congr 1; dsimp [p]; ring
        calc (d ^ p - d ^ p * (2 : ℝ) ^ (-p) - d ^ p * (2 : ℝ) ^ (-p)) / cH
            = ((1 - 2 * (2 : ℝ) ^ (-p)) / cH) * d ^ p := by ring
          _ = ((1 - (2 : ℝ) ^ (-2 * H)) / cH) * d ^ p := by rw [h2]
      change c₁ * (N : ℝ) ^ (1 - 2 * ((1 : ℕ) + H)) ≤
        (d ^ p - (d / 2) ^ p - (d / 2) ^ p) / cH
      rw [Nat.cast_one, show (1 - 2 * (1 + H) : ℝ) = -1 - 2 * H by ring, hmid_val]
      have hd_lo := (stepSize_sandwich_of_isQuasiUniformWith hN1 hgrid hC n0).1
      have hd_pow : (T / C) ^ p * (N : ℝ) ^ (-1 - 2 * H) ≤ d ^ p := by
        calc (T / C) ^ p * (N : ℝ) ^ (-1 - 2 * H)
            = (T / (C * (N : ℝ))) ^ p := by
              rw [show T / (C * (N : ℝ)) = (T / C) * (N : ℝ)⁻¹ by field_simp,
                Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hNR.le,
                ← Real.rpow_neg hNR.le]
              congr 2; dsimp [p]; ring
          _ ≤ d ^ p := Real.rpow_le_rpow (by positivity) hd_lo (by dsimp [p]; positivity)
      have hcoef_nn : 0 ≤ (1 - (2 : ℝ) ^ (-2 * H)) / cH := by
        have h2 : (2 : ℝ) ^ (-2 * H) < 1 := by
          simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -2 * H < 0)
        exact div_nonneg (by linarith) hcH.le
      calc c₁ * (N : ℝ) ^ (-1 - 2 * H)
          = ((1 - (2 : ℝ) ^ (-2 * H)) / cH) * ((T / C) ^ p * (N : ℝ) ^ (-1 - 2 * H)) := by
            dsimp [c₁]; ring
        _ ≤ ((1 - (2 : ℝ) ^ (-2 * H)) / cH) * d ^ p :=
            mul_le_mul_of_nonneg_left hd_pow hcoef_nn
    · have hPN := hgrid N hN1
      have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
      obtain ⟨n, hn⟩ := exists_subinterval_of_mem_Icc hN1 hPN hx
      rw [Nat.cast_one, show (1 - 2 * (1 + H) : ℝ) = -1 - 2 * H by ring]
      by_cases hend : x = grid N n.castSucc ∨ x = grid N n.succ
      · rw [(normExpectedError_eq_zero_of_endpoint hPN n hend).2]
        positivity
      · push Not at hend
        have hx_Ioo : x ∈ Ioo (grid N n.castSucc) (grid N n.succ) :=
          ⟨lt_of_le_of_ne hn.1 hend.1.symm, lt_of_le_of_ne hn.2 hend.2⟩
        rw [(normExpectedError_subinterval_ifbm hH0 hPN hf n hx_Ioo).2]
        let u := x - grid N n.castSucc
        let v := grid N n.succ - x
        have hu_pos : 0 < u := sub_pos.mpr hx_Ioo.1
        have hv_pos : 0 < v := sub_pos.mpr hx_Ioo.2
        have huv_eq : u + v = stepSize (grid N) n := by
          dsimp [u, v]; rw [stepSize_apply]; ring
        have hd_hi := (stepSize_sandwich_of_isQuasiUniformWith hN1 hgrid hC n).2
        have h1 : (u + v) ^ p ≤ (C * T / (N : ℝ)) ^ p :=
          Real.rpow_le_rpow (add_pos hu_pos hv_pos).le (huv_eq ▸ hd_hi) (by dsimp [p]; positivity)
        have hpow : (C * T / (N : ℝ)) ^ p = (C * T) ^ p * (N : ℝ) ^ (-1 - 2 * H) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow hNR.le, ← Real.rpow_neg hNR.le]
          congr 2; dsimp [p]; ring
        have hu_nn : 0 ≤ u ^ p := Real.rpow_nonneg hu_pos.le p
        have hv_nn : 0 ≤ v ^ p := Real.rpow_nonneg hv_pos.le p
        calc ((u + v) ^ p - u ^ p - v ^ p) / cH
            ≤ ((C * T) ^ p * (N : ℝ) ^ (-1 - 2 * H)) / cH :=
              div_le_div_of_nonneg_right (by linarith) hcH.le
          _ = c₂ * (N : ℝ) ^ (-1 - 2 * H) := by dsimp [c₂]; ring

private lemma sigmaSqCV_nonneg_of_partition {T : ℝ} {N : ℕ} (hN2 : 2 ≤ N)
    {grid : Fin (N + 1) → ℝ} (hPN : IsIntervalPartition T N grid) (g : ℝ → ℝ) :
    0 ≤ sigmaSqCV (obsPts grid) g := by
  rw [sigmaSqCV_def, sigmaSqCVGeneral_def]
  refine div_nonneg (Finset.sum_nonneg fun n _ ↦ ?_) (Nat.cast_nonneg _)
  rw [looResidualTerm_bmKernel_eq hN2 (obsPts_pos hPN) (strictMono_obsPts hPN) g n]
  split_ifs with hn0 hn1
  · have hx1 := obsPts_pos hPN ⟨0, by omega⟩
    have hx2 := obsPts_pos hPN ⟨1, by omega⟩
    have hd := sub_pos.mpr (strictMono_obsPts hPN
      (show (⟨0, by omega⟩ : Fin N) < ⟨1, by omega⟩ by simp))
    exact div_nonneg (sq_nonneg _) (by positivity)
  · rw [cvInteriorTerm_def]
    have hd1 := sub_pos.mpr (strictMono_obsPts hPN
      (show (⟨n.1 - 1, by omega⟩ : Fin N) < n from Fin.lt_def.mpr (by dsimp; omega)))
    have hd2 := sub_pos.mpr (strictMono_obsPts hPN
      (show n < (⟨n.1 + 1, by omega⟩ : Fin N) from Fin.lt_def.mpr (by dsimp; omega)))
    exact div_nonneg (sq_nonneg _) (by positivity)
  · have hd := sub_pos.mpr (strictMono_obsPts hPN
      (show (⟨N - 2, by omega⟩ : Fin N) < ⟨N - 1, by omega⟩ by simp; omega))
    exact div_nonneg (sq_nonneg _) hd.le

private lemma sigmaSqML_nonneg_of_partition {T : ℝ} {N : ℕ}
    {grid : Fin (N + 1) → ℝ} (hPN : IsIntervalPartition T N grid) (g : ℝ → ℝ) :
    0 ≤ sigmaSqML (obsPts grid) g := by
  rw [sigmaSqML_eq_explicit_of_pos (obsPts_pos hPN) (strictMono_obsPts hPN)]
  refine div_nonneg (Finset.sum_nonneg fun n _ ↦ div_nonneg (sq_nonneg _) ?_) (Nat.cast_nonneg _)
  rw [extStep_obsPts hPN.2.1]; exact (stepSize_pos hPN n).le

private lemma sigmaSqICV_nonneg_of_partition {T : ℝ} {N : ℕ}
    {grid : Fin (N + 1) → ℝ} (hPN : IsIntervalPartition T N grid) (g : ℝ → ℝ) :
    0 ≤ sigmaSqICV (obsPts grid) g := by
  rw [sigmaSqICV_eq_cvInteriorSum (obsPts_pos hPN) (strictMono_obsPts hPN), cvInteriorSum_def]
  refine div_nonneg (Finset.sum_nonneg fun n _ ↦ ?_) (Nat.cast_nonneg _)
  split_ifs with hn
  · rw [cvInteriorTerm_def]
    have hd1 := sub_pos.mpr (strictMono_obsPts hPN
      (show (⟨n.1 - 1, by omega⟩ : Fin N) < n from Fin.lt_def.mpr (by dsimp; omega)))
    have hd2 := sub_pos.mpr (strictMono_obsPts hPN
      (show n < (⟨n.1 + 1, by omega⟩ : Fin N) from Fin.lt_def.mpr (by dsimp; omega)))
    exact div_nonneg (sq_nonneg _) (by positivity)
  · exact le_rfl

/-- Supremum expected calibration-ratio rate for leave-one-out cross-validation on quasi-uniform
partitions: for $l = 0, 1 / 2 \le H < 1$ and for $l = 1, 0 < H < 1$,
$\sup_{x \in [0, T]} R_{\mathrm{CV}}^{\mathbb{E}}(x, N) =
\Theta(N^{\mathrm{uqCVRateExp}(l, H)})$. -/
theorem supExpectedRatioCV_isTheta {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T : ℝ} (hT : 0 < T) {grid : (N : ℕ) → Fin (N + 1) → ℝ}
    (hgrid : ∀ N ≥ 1, IsIntervalPartition T N (grid N)) (hqu : IsQuasiUniform grid)
    {l : ℕ} {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hlH : (l = 0 ∧ 1 / 2 ≤ H) ∨ l = 1)
    {f : ℝ → Ω → ℝ} (hf : IsMeanCovGaussianProcess f 0 (gpPriorKernel l H) P) :
    (fun N : ℕ ↦ sSup (expectedRatioCV P (obsPts (grid N)) f '' Icc 0 T)) =Θ[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ uqCVRateExp l H) := by
  have hl : l = 0 ∨ l = 1 := by rcases hlH with ⟨rfl, _⟩ | rfl <;> simp
  obtain ⟨c₁, hc₁, c₂, hc₂, hmid, hup⟩ :=
    normExpectedError_Icc_bounds hT hgrid hqu hH0 hH1 hlH hf
  have hd_nn : ∀ᶠ N in atTop, 0 ≤ ∫ ω, sigmaSqCV (obsPts (grid N)) (f · ω) ∂P := by
    filter_upwards [eventually_ge_atTop 2] with N hN2
    exact integral_nonneg fun ω ↦ sigmaSqCV_nonneg_of_partition hN2 (hgrid N (by omega)) (f · ω)
  have hth := sup_div_isTheta_of_bounds (S := fun _ ↦ Icc 0 T)
    (g := fun N x ↦ normExpectedError P (obsPts (grid N)) f x)
    (d := fun N ↦ ∫ ω, sigmaSqCV (obsPts (grid N)) (f · ω) ∂P)
    hc₁ hc₂ hmid hup hd_nn (expectedSigmaSqCV_isTheta_of_gpPrior hT hgrid hqu hl hH0 hH1 hf)
  have hexp : 1 - 2 * ((l : ℝ) + H) - cvExpRateExp l H = uqCVRateExp l H := by
    rcases hlH with ⟨rfl, _⟩ | rfl
    · simp [uqCVRateExp, cvExpRateExp_zero (by linarith : H ≤ 3 / 2)]
    · rcases le_total H (1 / 2) with hle | hge
      · rw [uqCVRateExp, ite_eq_right one_ne_zero, min_eq_right (by linarith),
          cvExpRateExp_one_le hle, Nat.cast_one]
        ring
      · rw [uqCVRateExp, ite_eq_right one_ne_zero, min_eq_left (by linarith),
          cvExpRateExp_one_ge hge, Nat.cast_one]
        ring
  rw [hexp] at hth
  have hfn : (fun N : ℕ ↦ sSup (expectedRatioCV P (obsPts (grid N)) f '' Icc 0 T)) =
      fun N : ℕ ↦ sSup ((fun x ↦ normExpectedError P (obsPts (grid N)) f x /
        ∫ ω, sigmaSqCV (obsPts (grid N)) (f · ω) ∂P) '' Icc 0 T) := by
    ext N; congr 1; ext y; simp [expectedRatioCV_eq_div]
  rwa [hfn]

/-- Supremum expected calibration-ratio rate for maximum likelihood on quasi-uniform partitions:
for $l = 0, 1 / 2 \le H < 1$ and for $l = 1, 0 < H < 1$,
$\sup_{x \in [0, T]} R_{\mathrm{ML}}^{\mathbb{E}}(x, N) =
\Theta(N^{\mathrm{uqMLRateExp}(l, H)})$. -/
theorem supExpectedRatioML_isTheta {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T : ℝ} (hT : 0 < T) {grid : (N : ℕ) → Fin (N + 1) → ℝ}
    (hgrid : ∀ N ≥ 1, IsIntervalPartition T N (grid N)) (hqu : IsQuasiUniform grid)
    {l : ℕ} {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hlH : (l = 0 ∧ 1 / 2 ≤ H) ∨ l = 1)
    {f : ℝ → Ω → ℝ} (hf : IsMeanCovGaussianProcess f 0 (gpPriorKernel l H) P) :
    (fun N : ℕ ↦ sSup (expectedRatioML P (obsPts (grid N)) f '' Icc 0 T)) =Θ[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ uqMLRateExp l H) := by
  have hl : l = 0 ∨ l = 1 := by rcases hlH with ⟨rfl, _⟩ | rfl <;> simp
  obtain ⟨c₁, hc₁, c₂, hc₂, hmid, hup⟩ :=
    normExpectedError_Icc_bounds hT hgrid hqu hH0 hH1 hlH hf
  have hd_nn : ∀ᶠ N in atTop, 0 ≤ ∫ ω, sigmaSqML (obsPts (grid N)) (f · ω) ∂P := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    exact integral_nonneg fun ω ↦ sigmaSqML_nonneg_of_partition (hgrid N hN1) (f · ω)
  have hth := sup_div_isTheta_of_bounds (S := fun _ ↦ Icc 0 T)
    (g := fun N x ↦ normExpectedError P (obsPts (grid N)) f x)
    (d := fun N ↦ ∫ ω, sigmaSqML (obsPts (grid N)) (f · ω) ∂P)
    hc₁ hc₂ hmid hup hd_nn (expectedSigmaSqML_isTheta_of_gpPrior hT hgrid hqu hl hH0 hH1 hf)
  have hexp : 1 - 2 * ((l : ℝ) + H) - mlExpRateExp l H = uqMLRateExp l H := by
    rcases hlH with ⟨rfl, _⟩ | rfl
    · simp [uqMLRateExp, mlExpRateExp_zero hH1.le]
    · rw [uqMLRateExp, ite_eq_right one_ne_zero, mlExpRateExp_one hH0.le, Nat.cast_one]
      ring
  rw [hexp] at hth
  have hfn : (fun N : ℕ ↦ sSup (expectedRatioML P (obsPts (grid N)) f '' Icc 0 T)) =
      fun N : ℕ ↦ sSup ((fun x ↦ normExpectedError P (obsPts (grid N)) f x /
        ∫ ω, sigmaSqML (obsPts (grid N)) (f · ω) ∂P) '' Icc 0 T) := by
    ext N; congr 1; ext y; simp [expectedRatioML_eq_div]
  rwa [hfn]

/-- Supremum expected calibration-ratio rate for interior cross-validation on quasi-uniform
partitions: for $l = 0, 1 / 2 \le H < 1$ and for $l = 1, 0 < H < 1$,
$\sup_{x \in [0, T]} R_{\mathrm{ICV}}^{\mathbb{E}}(x, N) = \Theta(1)$. -/
theorem supExpectedRatioICV_isTheta {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T : ℝ} (hT : 0 < T) {grid : (N : ℕ) → Fin (N + 1) → ℝ}
    (hgrid : ∀ N ≥ 1, IsIntervalPartition T N (grid N)) (hqu : IsQuasiUniform grid)
    {l : ℕ} {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hlH : (l = 0 ∧ 1 / 2 ≤ H) ∨ l = 1)
    {f : ℝ → Ω → ℝ} (hf : IsMeanCovGaussianProcess f 0 (gpPriorKernel l H) P) :
    (fun N : ℕ ↦ sSup (expectedRatioICV P (obsPts (grid N)) f '' Icc 0 T)) =Θ[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hl : l = 0 ∨ l = 1 := by rcases hlH with ⟨rfl, _⟩ | rfl <;> simp
  obtain ⟨c₁, hc₁, c₂, hc₂, hmid, hup⟩ :=
    normExpectedError_Icc_bounds hT hgrid hqu hH0 hH1 hlH hf
  have hd_nn : ∀ᶠ N in atTop, 0 ≤ ∫ ω, sigmaSqICV (obsPts (grid N)) (f · ω) ∂P := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    exact integral_nonneg fun ω ↦ sigmaSqICV_nonneg_of_partition (hgrid N hN1) (f · ω)
  have hth := sup_div_isTheta_of_bounds (S := fun _ ↦ Icc 0 T)
    (g := fun N x ↦ normExpectedError P (obsPts (grid N)) f x)
    (d := fun N ↦ ∫ ω, sigmaSqICV (obsPts (grid N)) (f · ω) ∂P)
    hc₁ hc₂ hmid hup hd_nn (expectedSigmaSqICV_isTheta_of_gpPrior hT hgrid hqu hl hH0 hH1 hf)
  have hexp : 1 - 2 * ((l : ℝ) + H) - icvExpRateExp l H = 0 := by
    rcases hlH with ⟨rfl, _⟩ | rfl
    · simp [icvExpRateExp_zero (by linarith : H ≤ 2)]
    · rw [icvExpRateExp_one hH1.le, Nat.cast_one]; ring
  rw [hexp] at hth
  simp_rw [Real.rpow_zero] at hth
  have hfn : (fun N : ℕ ↦ sSup (expectedRatioICV P (obsPts (grid N)) f '' Icc 0 T)) =
      fun N : ℕ ↦ sSup ((fun x ↦ normExpectedError P (obsPts (grid N)) f x /
        ∫ ω, sigmaSqICV (obsPts (grid N)) (f · ω) ∂P) '' Icc 0 T) := by
    ext N; congr 1; ext y; simp [expectedRatioICV_eq_div]
  rwa [hfn]

end SupremumRates

/-! ### 4. Endpoint blow-up for $l = 0, 0 < H < 1 / 2$ and $\delta$-interior $\Theta(1)$ repair -/

section RoughRegimeAndRepair

/-- In the rough fractional Brownian regime $l = 0, 0 < H < 1 / 2$, `normExpectedError` is
unbounded above on $[0, T]$ for every partition of size $N \ge 1$, and consequently the image sets
of $R_{\mathrm{ML}}^{\mathbb{E}}(\cdot, N)$ ($N \ge 1$), $R_{\mathrm{CV}}^{\mathbb{E}}(\cdot, N)$
($N \ge 2$), and $R_{\mathrm{ICV}}^{\mathbb{E}}(\cdot, N)$ ($N \ge 3$) over $[0, T]$ fail to be
bounded above. -/
theorem not_bddAbove_expectedRatio_of_hurst_lt_half {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T : ℝ} {N : ℕ} {grid : Fin (N + 1) → ℝ}
    (hgrid : IsIntervalPartition T N grid) {H : ℝ} (hH0 : 0 < H) (hH_lt : H < 1 / 2)
    {f : ℝ → Ω → ℝ} (hf : IsMeanCovGaussianProcess f 0 (gpPriorKernel 0 H) P) :
    (1 ≤ N → ¬ BddAbove (normExpectedError P (obsPts grid) f '' Icc 0 T)) ∧
      (1 ≤ N → ¬ BddAbove (expectedRatioML P (obsPts grid) f '' Icc 0 T)) ∧
      (2 ≤ N → ¬ BddAbove (expectedRatioCV P (obsPts grid) f '' Icc 0 T)) ∧
      (3 ≤ N → ¬ BddAbove (expectedRatioICV P (obsPts grid) f '' Icc 0 T)) := by
  have hnorm_unbdd (hN1 : 1 ≤ N) :
      ¬ BddAbove (normExpectedError P (obsPts grid) f '' Icc 0 T) := by
    rintro ⟨B, hB⟩
    let q : ℝ := 2 * H - 1
    have hmq_pos : 0 < -q := by dsimp [q]; linarith
    let n0 : Fin N := ⟨0, hN1⟩
    let d := stepSize grid n0
    have hd_pos : 0 < d := stepSize_pos hgrid n0
    let target := (max B 0 + d ^ q + 1) / d ^ q
    obtain ⟨c, hc⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop hmq_pos) target
    let t := max c 2
    have ht2 : 2 ≤ t := le_max_right c 2
    have ht_pos : 0 < t := by linarith
    have ht_pow : target ≤ t ^ (-q) := hc t (le_max_left c 2)
    let u := d / t
    let v := d - u
    have hu_pos : 0 < u := div_pos hd_pos ht_pos
    have hu_le : u ≤ d / 2 := div_le_div_of_nonneg_left hd_pos.le two_pos ht2
    have hv_pos : 0 < v := by dsimp [v]; linarith
    let x := grid n0.castSucc + u
    have h0_eq : grid n0.castSucc = 0 := hgrid.2.1
    have h1_eq : grid n0.succ = d := by
      have hs := stepSize_apply grid n0
      dsimp [d] at hs ⊢; linarith [h0_eq, hs]
    have hx_Ioo : x ∈ Ioo (grid n0.castSucc) (grid n0.succ) := by
      dsimp [x]; rw [h0_eq, h1_eq]; exact ⟨by linarith, by linarith⟩
    have hx_Icc : x ∈ Icc 0 T :=
      ⟨by linarith [h0_eq, hx_Ioo.1],
        hx_Ioo.2.le.trans (mem_Icc_of_isIntervalPartition hgrid n0.succ).2⟩
    have hval := (normExpectedError_subinterval_fbm hH0 hgrid hf n0 hx_Ioo).2
    have hu_sub : x - grid n0.castSucc = u := by dsimp [x]; ring
    have hv_sub : grid n0.succ - x = v := by dsimp [x, v]; rw [h0_eq, h1_eq]; ring
    have huv_sub : u + v = d := by dsimp [v]; ring
    rw [hu_sub, hv_sub, huv_sub] at hval
    have hu_q : u ^ q = d ^ q * t ^ (-q) := by
      dsimp [u, q]
      rw [div_eq_mul_inv, Real.mul_rpow hd_pos.le (by positivity),
        Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le]
    have hdq_pos : 0 < d ^ q := Real.rpow_pos_of_pos hd_pos q
    have hu_gt : max B 0 + d ^ q + 1 ≤ u ^ q := by
      rw [hu_q]
      have hdsimp : d ^ q * target = max B 0 + d ^ q + 1 := by
        dsimp [target]; field_simp [hdq_pos.ne']
      have hm := mul_le_mul_of_nonneg_left ht_pow hdq_pos.le
      rwa [hdsimp] at hm
    have hv_nn : 0 ≤ v ^ q := Real.rpow_nonneg hv_pos.le q
    have hle_B : normExpectedError P (obsPts grid) f x ≤ B :=
      hB (Set.mem_image_of_mem _ hx_Icc)
    change normExpectedError P (obsPts grid) f x = u ^ q + v ^ q - d ^ q at hval
    have hB_le : B ≤ max B 0 := le_max_left B 0
    linarith
  have hdiv_unbdd {c : ℝ} (hc : 0 < c) (hN1 : 1 ≤ N)
      {R : ℝ → ℝ} (hR : ∀ x, R x = normExpectedError P (obsPts grid) f x / c) :
      ¬ BddAbove (R '' Icc 0 T) := by
    rintro ⟨B, hB⟩
    refine hnorm_unbdd hN1 ⟨B * c, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have hRx : R x ≤ B := hB (Set.mem_image_of_mem R hx)
    rw [hR x, div_le_iff₀ hc] at hRx
    exact hRx
  refine ⟨hnorm_unbdd, fun hN1 ↦ ?_, fun hN2 ↦ ?_, fun hN3 ↦ ?_⟩
  · -- `ML` denominator strictly positive for `N ≥ 1`
    have hK0 : gpPriorKernel 0 H 0 0 = 0 := by
      simp [gpPriorKernel_zero le_rfl le_rfl, fbmKernel_def,
        Real.zero_rpow (by positivity : 2 * H ≠ 0)]
    have hc_pos : 0 < ∫ ω, sigmaSqML (obsPts grid) (f · ω) ∂P := by
      rw [(integral_sigmaSqML_eq (obsPts_pos hgrid) (strictMono_obsPts hgrid) hf hK0).2]
      have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
      refine div_pos (Finset.sum_pos (fun n _ ↦ ?_) ⟨⟨0, hN1⟩, Finset.mem_univ _⟩) hNR
      rw [extPt_obsPts hgrid.2.1, extStep_obsPts hgrid.2.1,
        integral_increment_sq_fbm hH0 hf
          (mem_Icc_of_isIntervalPartition hgrid n.castSucc).1
          (hgrid.1 Fin.castSucc_lt_succ).le,
        ← stepSize_apply]
      have hs := stepSize_pos hgrid n
      positivity
    exact hdiv_unbdd hc_pos hN1 (expectedRatioML_eq_div P (obsPts grid) f)
  · -- `CV` denominator strictly positive for `N ≥ 2` (since `B_2 > 0`)
    have hN1 : 1 ≤ N := by omega
    have hc_pos : 0 < ∫ ω, sigmaSqCV (obsPts grid) (f · ω) ∂P := by
      rcases integrable_cv_components hN2 (obsPts_pos hgrid) (strictMono_obsPts hgrid) hf with
        ⟨hB1, hIS, hB2, _, _⟩
      have heq : (fun ω ↦ sigmaSqCV (obsPts grid) (f · ω)) =
          fun ω ↦ cvBoundaryLeft (obsPts grid) (f · ω) + cvInteriorSum (obsPts grid) (f · ω) +
            cvBoundaryRight (obsPts grid) (f · ω) :=
        funext fun ω ↦ sigmaSqCV_eq_explicit hN2 (obsPts_pos hgrid) (strictMono_obsPts hgrid) _
      rw [heq, integral_add (f := fun ω ↦ cvBoundaryLeft (obsPts grid) (f · ω) +
        cvInteriorSum (obsPts grid) (f · ω)) (hB1.add hIS) hB2, integral_add hB1 hIS]
      have h1 : 0 ≤ ∫ ω, cvBoundaryLeft (obsPts grid) (f · ω) ∂P :=
        integral_nonneg fun ω ↦ by
          rw [cvBoundaryLeft_of_ge hN2]
          have hx1 := obsPts_pos hgrid ⟨0, by omega⟩
          have hx2 := obsPts_pos hgrid ⟨1, by omega⟩
          have hd := sub_pos.mpr (strictMono_obsPts hgrid
            (show (⟨0, by omega⟩ : Fin N) < ⟨1, by omega⟩ by simp))
          exact div_nonneg (sq_nonneg _) (by positivity)
      have h2 : 0 ≤ ∫ ω, cvInteriorSum (obsPts grid) (f · ω) ∂P :=
        integral_nonneg fun ω ↦ by
          rw [cvInteriorSum_def]
          refine div_nonneg (Finset.sum_nonneg fun n _ ↦ ?_) (Nat.cast_nonneg _)
          split_ifs with hn
          · rw [cvInteriorTerm_def]
            have hd1 := sub_pos.mpr (strictMono_obsPts hgrid
              (show (⟨n.1 - 1, by omega⟩ : Fin N) < n from Fin.lt_def.mpr (by dsimp; omega)))
            have hd2 := sub_pos.mpr (strictMono_obsPts hgrid
              (show n < (⟨n.1 + 1, hn.2⟩ : Fin N) from Fin.lt_def.mpr (by dsimp; omega)))
            exact div_nonneg (sq_nonneg _) (by positivity)
          · exact le_rfl
      have h3 : 0 < ∫ ω, cvBoundaryRight (obsPts grid) (f · ω) ∂P := by
        let xPrev := obsPts grid ⟨N - 2, by omega⟩
        let xLast := obsPts grid ⟨N - 1, by omega⟩
        have hxPrev : 0 ≤ xPrev := (obsPts_pos hgrid ⟨N - 2, by omega⟩).le
        have hlt : xPrev < xLast := strictMono_obsPts hgrid (Fin.mk_lt_mk.mpr (by omega))
        have hd : 0 < xLast - xPrev := sub_pos.mpr hlt
        have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
        have heqR : (fun ω ↦ cvBoundaryRight (obsPts grid) (f · ω)) =
            fun ω ↦ (f xLast ω - f xPrev ω) ^ 2 / ((N : ℝ) * (xLast - xPrev)) :=
          funext fun ω ↦ cvBoundaryRight_of_ge hN2 _ _
        rw [heqR, integral_div, integral_increment_sq_fbm hH0 hf hxPrev hlt.le]
        positivity
      linarith
    exact hdiv_unbdd hc_pos hN1 (expectedRatioCV_eq_div P (obsPts grid) f)
  · -- `ICV` denominator strictly positive for `N ≥ 3` (first interior term `n = 1` has `> 0` mean)
    have hN1 : 1 ≤ N := by omega
    have hc_pos : 0 < ∫ ω, sigmaSqICV (obsPts grid) (f · ω) ∂P := by
      have heq : (fun ω ↦ sigmaSqICV (obsPts grid) (f · ω)) =
          fun ω ↦ (∑ n : Fin N, if hn : 0 < n.1 ∧ n.1 + 1 < N then
            cvInteriorTerm (obsPts grid) (f · ω) n hn.1 hn.2 else 0) / (N : ℝ) :=
        funext fun ω ↦ by
          rw [sigmaSqICV_eq_cvInteriorSum (obsPts_pos hgrid) (strictMono_obsPts hgrid),
            cvInteriorSum_def]
      rw [heq, integral_div]
      have hInt (n : Fin N) (hn0 : 0 < n.1) (hn1 : n.1 + 1 < N) :
          Integrable (fun ω ↦ cvInteriorTerm (obsPts grid) (f · ω) n hn0 hn1) P := by
        let u := obsPts grid n - obsPts grid ⟨n.1 - 1, by omega⟩
        let v := obsPts grid ⟨n.1 + 1, hn1⟩ - obsPts grid n
        have heq3 : (fun ω ↦ cvInteriorTerm (obsPts grid) (f · ω) n hn0 hn1) =
            fun ω ↦ (∑ i : Fin 3, (![v, -(u + v), u] i) *
              f (![obsPts grid ⟨n.1 - 1, by omega⟩, obsPts grid n,
                obsPts grid ⟨n.1 + 1, hn1⟩] i) ω) ^ 2 / ((v + u) * v * u) := by
          ext ω; rw [cvInteriorTerm_def, Fin.sum_univ_three]; dsimp [u, v]; ring
        rw [heq3]; exact (integrable_linear_comb_sq hf _ _).div_const _
      rw [integral_finsetSum _ fun n _ ↦ by
        split_ifs with hn
        · exact hInt n hn.1 hn.2
        · exact integrable_zero _ _ _]
      have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
      refine div_pos ?_ hNR
      let n1 : Fin N := ⟨1, by omega⟩
      have hn1_cond : 0 < n1.1 ∧ n1.1 + 1 < N := ⟨zero_lt_one, by dsimp [n1]; omega⟩
      have hnn (n : Fin N) : 0 ≤ ∫ ω, (if hn : 0 < n.1 ∧ n.1 + 1 < N then
          cvInteriorTerm (obsPts grid) (f · ω) n hn.1 hn.2 else 0) ∂P :=
        integral_nonneg fun ω ↦ by
          split_ifs with hn
          · rw [cvInteriorTerm_def]
            have hd1 := sub_pos.mpr (strictMono_obsPts hgrid
              (show (⟨n.1 - 1, by omega⟩ : Fin N) < n from Fin.lt_def.mpr (by dsimp; omega)))
            have hd2 := sub_pos.mpr (strictMono_obsPts hgrid
              (show n < (⟨n.1 + 1, hn.2⟩ : Fin N) from Fin.lt_def.mpr (by dsimp; omega)))
            exact div_nonneg (sq_nonneg _) (by positivity)
          · exact le_rfl
      have hle_sum := Finset.single_le_sum (fun n _ ↦ hnn n) (Finset.mem_univ n1)
      have hle_sum' : ∫ ω, cvInteriorTerm (obsPts grid) (f · ω) n1 zero_lt_one hn1_cond.2 ∂P ≤
          ∑ n : Fin N, ∫ ω, (if hn : 0 < n.1 ∧ n.1 + 1 < N then
            cvInteriorTerm (obsPts grid) (f · ω) n hn.1 hn.2 else 0) ∂P := by
        simpa [hn1_cond] using hle_sum
      refine lt_of_lt_of_le ?_ hle_sum'
      let a := obsPts grid ⟨0, by omega⟩
      let u := obsPts grid n1 - a
      let v := obsPts grid ⟨2, by omega⟩ - obsPts grid n1
      have ha : 0 ≤ a := (obsPts_pos hgrid ⟨0, by omega⟩).le
      have hu : 0 < u := sub_pos.mpr (strictMono_obsPts hgrid (Fin.mk_lt_mk.mpr zero_lt_one))
      have hv : 0 < v :=
        sub_pos.mpr (strictMono_obsPts hgrid (Fin.mk_lt_mk.mpr (by omega)))
      have heq_t : (fun ω ↦ cvInteriorTerm (obsPts grid) (f · ω) n1 zero_lt_one hn1_cond.2) =
          fun ω ↦ (u * (f (a + u + v) ω - f (a + u) ω) - v * (f (a + u) ω - f a ω)) ^ 2 /
            ((v + u) * v * u) := by
        ext ω; rw [cvInteriorTerm_def]; dsimp [n1, a, u, v]
        have h1 : a + (obsPts grid ⟨1, by omega⟩ - a) = obsPts grid ⟨1, by omega⟩ := by ring
        have h2 : a + (obsPts grid ⟨1, by omega⟩ - a) +
            (obsPts grid ⟨2, by omega⟩ - obsPts grid ⟨1, by omega⟩) =
            obsPts grid ⟨2, by omega⟩ := by ring
        rw [h2, h1]
      rw [heq_t, integral_div, integral_weighted_diff_sq_fbm hH0 hf ha hu hv]
      have hgap_pos : 0 < u ^ (2 * H - 1) + v ^ (2 * H - 1) - (u + v) ^ (2 * H - 1) := by
        have h1 : (u + v) ^ (2 * H - 1) ≤ u ^ (2 * H - 1) :=
          Real.rpow_le_rpow_of_nonpos hu (by linarith) (by linarith)
        have h2 : 0 < v ^ (2 * H - 1) := Real.rpow_pos_of_pos hv _
        linarith
      positivity
    exact hdiv_unbdd hc_pos hN1 (expectedRatioICV_eq_div P (obsPts grid) f)

/-- Sharp $\delta$-interior repair for $l = 0$ across ALL Hurst parameters $0 < H < 1$: for every
margin $0 < \delta \le 1 / 2$ and every quasi-uniform partition sequence,
$\sup_{x \in \mathrm{deltaInterior}(\mathcal{P}_N, \delta)} R^{\mathbb{E}}(x, N) = \Theta(1)$
simultaneously for CV, ML, and ICV. -/
theorem supExpectedRatio_deltaInterior_isTheta {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T δ : ℝ} (hT : 0 < T) (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    {grid : (N : ℕ) → Fin (N + 1) → ℝ}
    (hgrid : ∀ N ≥ 1, IsIntervalPartition T N (grid N)) (hqu : IsQuasiUniform grid)
    {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {f : ℝ → Ω → ℝ} (hf : IsMeanCovGaussianProcess f 0 (gpPriorKernel 0 H) P) :
    ((fun N : ℕ ↦
        sSup (expectedRatioCV P (obsPts (grid N)) f '' deltaInterior (grid N) δ)) =Θ[atTop]
        (fun _ : ℕ ↦ (1 : ℝ))) ∧
      ((fun N : ℕ ↦
        sSup (expectedRatioML P (obsPts (grid N)) f '' deltaInterior (grid N) δ)) =Θ[atTop]
        (fun _ : ℕ ↦ (1 : ℝ))) ∧
      ((fun N : ℕ ↦
        sSup (expectedRatioICV P (obsPts (grid N)) f '' deltaInterior (grid N) δ)) =Θ[atTop]
        (fun _ : ℕ ↦ (1 : ℝ))) := by
  have ⟨C, hC, _⟩ := hqu
  have hC_pos : 0 < C := zero_lt_one.trans_le hC.1
  let q : ℝ := 2 * H - 1
  have hq_lt : q < 1 := by dsimp [q]; linarith
  let c₁ : ℝ := if q ≤ 0 then (C * T) ^ q else (2 - 2 ^ q) * (δ * T / C) ^ q
  let c₂ : ℝ := 2 * (if q ≤ 0 then (δ * T / C) ^ q else (C * T) ^ q)
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]; split_ifs with hq0
    · positivity
    · have h2 : (2 : ℝ) ^ q < 2 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hq_lt
      exact mul_pos (by linarith) (by positivity)
  have hc₂ : 0 < c₂ := by dsimp [c₂]; split_ifs <;> positivity
  have hbounds_x (N : ℕ) (hN1 : 1 ≤ N) (x : ℝ) (hx : x ∈ deltaInterior (grid N) δ) :
      c₁ * (N : ℝ) ^ (1 - 2 * H) ≤ normExpectedError P (obsPts (grid N)) f x ∧
        normExpectedError P (obsPts (grid N)) f x ≤ c₂ * (N : ℝ) ^ (1 - 2 * H) := by
    have hPN := hgrid N hN1
    have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
    rw [deltaInterior, Set.mem_iUnion] at hx
    obtain ⟨n, hn⟩ := hx
    have hd_pos : 0 < stepSize (grid N) n := stepSize_pos hPN n
    rcases stepSize_sandwich_of_isQuasiUniformWith hN1 hgrid hC n with ⟨hd_lo, hd_hi⟩
    let u := x - grid N n.castSucc
    let v := grid N n.succ - x
    have hu_ge : δ * stepSize (grid N) n ≤ u := by dsimp [u]; linarith [hn.1]
    have hv_ge : δ * stepSize (grid N) n ≤ v := by dsimp [v]; linarith [hn.2]
    have hx_Ioo : x ∈ Ioo (grid N n.castSucc) (grid N n.succ) := by
      refine ⟨?_, ?_⟩
      · have : 0 < u := (mul_pos hδ0 hd_pos).trans_le hu_ge; dsimp [u] at this; linarith
      · have : 0 < v := (mul_pos hδ0 hd_pos).trans_le hv_ge; dsimp [v] at this; linarith
    rw [(normExpectedError_subinterval_fbm hH0 hPN hf n hx_Ioo).2]
    let s := (δ * T / C) / (N : ℝ)
    let M := C * T / (N : ℝ)
    have hs_pos : 0 < s := by positivity
    have hsu : s ≤ u := by
      calc s = δ * (T / (C * (N : ℝ))) := by dsimp [s]; field_simp [hC_pos.ne', hNR.ne']
        _ ≤ δ * stepSize (grid N) n := mul_le_mul_of_nonneg_left hd_lo hδ0.le
        _ ≤ u := hu_ge
    have hsv : s ≤ v := by
      calc s = δ * (T / (C * (N : ℝ))) := by dsimp [s]; field_simp [hC_pos.ne', hNR.ne']
        _ ≤ δ * stepSize (grid N) n := mul_le_mul_of_nonneg_left hd_lo hδ0.le
        _ ≤ v := hv_ge
    have huv_eq : u + v = stepSize (grid N) n := by dsimp [u, v]; rw [stepSize_apply]; ring
    have huM : u ≤ M := (by linarith [hv_ge, mul_pos hδ0 hd_pos] : u ≤ u + v).trans (huv_eq ▸ hd_hi)
    have hvM : v ≤ M := (by linarith [hu_ge, mul_pos hδ0 hd_pos] : v ≤ u + v).trans (huv_eq ▸ hd_hi)
    have hgap := rpow_subadd_gap_bounds hq_lt hs_pos hsu hsv huM hvM
    have hpow_s : s ^ q = (δ * T / C) ^ q * (N : ℝ) ^ (1 - 2 * H) := by
      dsimp [s, q]
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow hNR.le, ← Real.rpow_neg hNR.le]
      congr 2; ring
    have hpow_M : M ^ q = (C * T) ^ q * (N : ℝ) ^ (1 - 2 * H) := by
      dsimp [M, q]
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow hNR.le, ← Real.rpow_neg hNR.le]
      congr 2; ring
    change c₁ * (N : ℝ) ^ (1 - 2 * H) ≤ u ^ q + v ^ q - (u + v) ^ q ∧
      u ^ q + v ^ q - (u + v) ^ q ≤ c₂ * (N : ℝ) ^ (1 - 2 * H)
    dsimp [c₁, c₂]
    split_ifs with hq0 <;> split_ifs at hgap
    · rw [hpow_M, hpow_s] at hgap; exact ⟨hgap.1, by linarith [hgap.2]⟩
    · rw [hpow_M, hpow_s] at hgap; exact ⟨by linarith [hgap.1], by linarith [hgap.2]⟩
  have hmid (N : ℕ) (hN1 : 1 ≤ N) :
      ∃ x₀ ∈ deltaInterior (grid N) δ,
        c₁ * (N : ℝ) ^ (1 - 2 * H) ≤ normExpectedError P (obsPts (grid N)) f x₀ := by
    let n0 : Fin N := ⟨0, hN1⟩
    let x₀ := (grid N n0.castSucc + grid N n0.succ) / 2
    have hx₀_mem : x₀ ∈ deltaInterior (grid N) δ := by
      rw [deltaInterior, Set.mem_iUnion]
      refine ⟨n0, ?_⟩
      have hd_pos : 0 < stepSize (grid N) n0 := stepSize_pos (hgrid N hN1) n0
      have hs := stepSize_apply (grid N) n0
      dsimp [x₀]
      have hδ_le : δ * stepSize (grid N) n0 ≤ (1 / 2) * stepSize (grid N) n0 :=
        mul_le_mul_of_nonneg_right hδ_half hd_pos.le
      exact ⟨by linarith, by linarith⟩
    exact ⟨x₀, hx₀_mem, (hbounds_x N hN1 x₀ hx₀_mem).1⟩
  have hup (N : ℕ) (hN1 : 1 ≤ N) (x : ℝ) (hx : x ∈ deltaInterior (grid N) δ) :
      normExpectedError P (obsPts (grid N)) f x ≤ c₂ * (N : ℝ) ^ (1 - 2 * H) :=
    (hbounds_x N hN1 x hx).2
  have hd_cv_nn : ∀ᶠ N in atTop, 0 ≤ ∫ ω, sigmaSqCV (obsPts (grid N)) (f · ω) ∂P := by
    filter_upwards [eventually_ge_atTop 2] with N hN2
    exact integral_nonneg fun ω ↦ sigmaSqCV_nonneg_of_partition hN2 (hgrid N (by omega)) (f · ω)
  have hd_ml_nn : ∀ᶠ N in atTop, 0 ≤ ∫ ω, sigmaSqML (obsPts (grid N)) (f · ω) ∂P := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    exact integral_nonneg fun ω ↦ sigmaSqML_nonneg_of_partition (hgrid N hN1) (f · ω)
  have hd_icv_nn : ∀ᶠ N in atTop, 0 ≤ ∫ ω, sigmaSqICV (obsPts (grid N)) (f · ω) ∂P := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    exact integral_nonneg fun ω ↦ sigmaSqICV_nonneg_of_partition (hgrid N hN1) (f · ω)
  have hth_cv := sup_div_isTheta_of_bounds (S := fun N ↦ deltaInterior (grid N) δ)
    (g := fun N x ↦ normExpectedError P (obsPts (grid N)) f x)
    (d := fun N ↦ ∫ ω, sigmaSqCV (obsPts (grid N)) (f · ω) ∂P)
    hc₁ hc₂ hmid hup hd_cv_nn
    (by
      have h := expectedSigmaSqCV_isTheta_of_gpPrior hT hgrid hqu (Or.inl rfl) hH0 hH1 hf
      rwa [cvExpRateExp_zero (by linarith : H ≤ 3 / 2)] at h)
  have hth_ml := sup_div_isTheta_of_bounds (S := fun N ↦ deltaInterior (grid N) δ)
    (g := fun N x ↦ normExpectedError P (obsPts (grid N)) f x)
    (d := fun N ↦ ∫ ω, sigmaSqML (obsPts (grid N)) (f · ω) ∂P)
    hc₁ hc₂ hmid hup hd_ml_nn
    (by
      have h := expectedSigmaSqML_isTheta_of_gpPrior hT hgrid hqu (Or.inl rfl) hH0 hH1 hf
      rwa [mlExpRateExp_zero hH1.le] at h)
  have hth_icv := sup_div_isTheta_of_bounds (S := fun N ↦ deltaInterior (grid N) δ)
    (g := fun N x ↦ normExpectedError P (obsPts (grid N)) f x)
    (d := fun N ↦ ∫ ω, sigmaSqICV (obsPts (grid N)) (f · ω) ∂P)
    hc₁ hc₂ hmid hup hd_icv_nn
    (by
      have h := expectedSigmaSqICV_isTheta_of_gpPrior hT hgrid hqu (Or.inl rfl) hH0 hH1 hf
      rwa [icvExpRateExp_zero (by linarith : H ≤ 2)] at h)
  rw [sub_self] at hth_cv hth_ml hth_icv
  simp_rw [Real.rpow_zero] at hth_cv hth_ml hth_icv
  have hfn_cv : (fun N : ℕ ↦
        sSup (expectedRatioCV P (obsPts (grid N)) f '' deltaInterior (grid N) δ)) =
      fun N : ℕ ↦ sSup ((fun x ↦ normExpectedError P (obsPts (grid N)) f x /
        ∫ ω, sigmaSqCV (obsPts (grid N)) (f · ω) ∂P) '' deltaInterior (grid N) δ) := by
    ext N; congr 1; ext y; simp [expectedRatioCV_eq_div]
  have hfn_ml : (fun N : ℕ ↦
        sSup (expectedRatioML P (obsPts (grid N)) f '' deltaInterior (grid N) δ)) =
      fun N : ℕ ↦ sSup ((fun x ↦ normExpectedError P (obsPts (grid N)) f x /
        ∫ ω, sigmaSqML (obsPts (grid N)) (f · ω) ∂P) '' deltaInterior (grid N) δ) := by
    ext N; congr 1; ext y; simp [expectedRatioML_eq_div]
  have hfn_icv : (fun N : ℕ ↦
        sSup (expectedRatioICV P (obsPts (grid N)) f '' deltaInterior (grid N) δ)) =
      fun N : ℕ ↦ sSup ((fun x ↦ normExpectedError P (obsPts (grid N)) f x /
        ∫ ω, sigmaSqICV (obsPts (grid N)) (f · ω) ∂P) '' deltaInterior (grid N) δ) := by
    ext N; congr 1; ext y; simp [expectedRatioICV_eq_div]
  rw [hfn_cv, hfn_ml, hfn_icv]
  exact ⟨hth_cv, hth_ml, hth_icv⟩

end RoughRegimeAndRepair

/-! ### 5. Canonical probability-space realization witnesses -/

section RealizationWitnesses

/-- Positive semidefiniteness (`IsCovarianceKernel`) of any nonnegative scalar multiple of an
`IsCovarianceKernel`. -/
lemma isCovarianceKernel_scaledKernel {σ₀Sq : ℝ} (hσ : 0 ≤ σ₀Sq) {K : ℝ → ℝ → ℝ}
    (hK : IsCovarianceKernel K) :
    IsCovarianceKernel (scaledKernel σ₀Sq K) := by
  rw [isCovarianceKernel_iff]
  intro I
  have hM : (Matrix.of fun i j : I ↦ scaledKernel σ₀Sq K i.1 j.1) =
      σ₀Sq • (Matrix.of fun i j : I ↦ K i.1 j.1) := by
    ext i j; simp [scaledKernel_apply]
  rw [hM]
  exact ((isCovarianceKernel_iff.mp hK) I).smul hσ

/-- Canonical probability-space realization witnesses confirming joint non-vacuity of all
Gaussian-process hypotheses across the random-setting and credible-interval theorems:
1. For every $l \in \{0, 1\}$ and $0 < H \le 1$, the canonical Gaussian-process law on path space
   `ℝ → ℝ` realizes `IsMeanCovGaussianProcess · 0 (gpPriorKernel l H) P`.
2. For every $0 < H \le 1$, there exists a probability space supporting a continuous locally
   Hölder fractional Brownian motion (`IsFractionalBrownianMotion H`).
3. For every $T > 0$ and $\sigma_0^2 > 0$, the canonical Gaussian-process law for
   `scaledKernel σ₀Sq (gpPriorKernel 0 (1 / 2))` realizes a zero-mean scaled Brownian motion on
   `[0, ∞)` along which both $\hat{\sigma}_{\mathrm{ML}}^2$ and $\hat{\sigma}_{\mathrm{CV}}^2$
   converge almost surely to $\sigma_0^2$ on `equispacedPts T`. -/
theorem exists_gpPrior_and_bm_realizations {T σ₀Sq : ℝ} (hT : 0 < T) (hσ : 0 < σ₀Sq)
    {l : ℕ} (hl : l = 0 ∨ l = 1) {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    (∃ (P : Measure (ℝ → ℝ)) (_ : IsProbabilityMeasure P) (f : ℝ → (ℝ → ℝ) → ℝ),
        IsMeanCovGaussianProcess f 0 (gpPriorKernel l H) P) ∧
      (∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P) (X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
        IsFractionalBrownianMotion H X P ∧ (∀ ω, Continuous (X · ω))) ∧
      (∃ (P : Measure (ℝ → ℝ)) (_ : IsProbabilityMeasure P) (f : ℝ → (ℝ → ℝ) → ℝ),
        IsMeanCovGaussianProcess f 0 (scaledKernel σ₀Sq (gpPriorKernel 0 (1 / 2))) P ∧
          (∀ x ≥ 0, ∀ x' ≥ 0,
            scaledKernel σ₀Sq (gpPriorKernel 0 (1 / 2)) x x' =
              scaledKernel σ₀Sq bmKernel x x') ∧
          (∀ᵐ ω ∂P,
            Tendsto (fun N : ℕ ↦ sigmaSqML (obsPts (equispacedPts T N)) (f · ω))
              atTop (𝓝 σ₀Sq)) ∧
          (∀ᵐ ω ∂P,
            Tendsto (fun N : ℕ ↦ sigmaSqCV (obsPts (equispacedPts T N)) (f · ω))
              atTop (𝓝 σ₀Sq))) := by
  refine ⟨?_, ?_, ?_⟩
  · have hK := isCovarianceKernel_gpPriorKernel hl hH0 hH1
    have hf := isMeanCovGaussianProcess_gaussianProcessLaw (T := ℝ) 0 hK
    exact ⟨gaussianProcessLaw 0 (gpPriorKernel l H) hK,
      hf.isGaussianProcess.isProbabilityMeasure, fun t ω ↦ ω t, hf⟩
  · obtain ⟨P, hP, X, hX, hcont, _, _⟩ := exists_continuous_isFractionalBrownianMotion hH0 hH1
    exact ⟨P, hP, X, hX, hcont⟩
  · have hK_half := isCovarianceKernel_gpPriorKernel (l := 0) (H := 1 / 2)
      (Or.inl rfl) (by norm_num) (by norm_num)
    have hK_scaled := isCovarianceKernel_scaledKernel hσ.le hK_half
    have hf := isMeanCovGaussianProcess_gaussianProcessLaw (T := ℝ) 0 hK_scaled
    exact ⟨gaussianProcessLaw 0 (scaledKernel σ₀Sq (gpPriorKernel 0 (1 / 2))) hK_scaled,
      hf.isGaussianProcess.isProbabilityMeasure, fun t ω ↦ ω t, hf,
      fun _ hx _ hx' ↦ scaledKernel_gpPrior_half_eq_bmKernel hx hx',
      ae_tendsto_sigmaSqML_equispaced_of_bm hT hσ hf,
      ae_tendsto_sigmaSqCV_equispaced_of_bm hT hσ hf⟩

end RealizationWitnesses

end Papers.arxiv_2307_07466
