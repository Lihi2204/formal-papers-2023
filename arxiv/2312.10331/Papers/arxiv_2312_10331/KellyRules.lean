module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David J. Aldous, F. Thomas Bruss, "Gambling under unknown probabilities as a proxy for real
world decisions under uncertainty", arXiv:2312.10331, https://arxiv.org/abs/2312.10331.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Kelly Rules under Unknown Probabilities

This module formalizes Section 5 (`\label{sec:kelly}`) of Aldous and Bruss,
*Gambling under unknown probabilities as a proxy for real world decisions under uncertainty*
(`arXiv:2312.10331`).

In the near-even-odds Kelly model, an agent bets a proportion `a ∈ [0, 1)` of their fortune on an
even-odds event occurring with probability `1 / 2 + δ`. The exact one-step logarithmic growth rate
is `(1 / 2 + δ) log (1 + a) + (1 / 2 - δ) log (1 - a)`, whose second-order approximation near
`(a, δ) = (0, 0)` is `2 a δ - a² / 2`. Under the perceived-probability model
`δ_perc = δ + ξ`, choosing the perceived-optimal fraction `a = max 0 (2 (δ + ξ))` yields
realized approximate growth `2 (δ² - ξ²)` when `ξ > -δ` and `0` otherwise. When `ξ ~ N(0, σ²)`
with `σ > 0`, the expected growth rate evaluates in closed form to
`2 (δ² - σ²) Φ(δ / σ) + 2 σ δ φ(δ / σ)`.

## Main declarations

* `Papers.«arxiv-2312.10331».kellyExactGrowth` — exact Kelly growth rate
  `(1 / 2 + δ) log (1 + a) + (1 / 2 - δ) log (1 - a)`.
* `Papers.«arxiv-2312.10331».kellyApproxGrowth` — quadratic approximation
  `2 a δ - a² / 2` (Eq. `\label{eq:kelly}`).
* `Papers.«arxiv-2312.10331».kellyExactGrowth_le_optimal_of_nonneg` and
  `Papers.«arxiv-2312.10331».kellyExactGrowth_le_zero_of_nonpos` — exact optimality
  on `[0, 1)` at `a = 2 δ` (for `0 ≤ δ < 1 / 2`) and `a = 0` (for `-1 / 2 < δ ≤ 0`).
* `Papers.«arxiv-2312.10331».abs_kellyExactGrowth_sub_kellyApproxGrowth_le` and
  `Papers.«arxiv-2312.10331».kellyExactGrowth_sub_kellyApproxGrowth_isLittleO` —
  explicit cubic remainder bound and second-order Taylor approximation near `(0, 0)`.
* `Papers.«arxiv-2312.10331».kellyApproxGrowth_le_optimal`,
  `Papers.«arxiv-2312.10331».kellyApproxGrowth_optimal_of_pos`, and
  `Papers.«arxiv-2312.10331».kellyApproxGrowth_optimal_of_nonpos` — optimality of
  `kellyApproxGrowth` over `a ≥ 0` at `a = max 0 (2 δ)`.
* `Papers.«arxiv-2312.10331».kellyPerceivedGrowth` and
  `Papers.«arxiv-2312.10331».kellyPerceivedGrowth_eq_ite` — realized approximate
  growth under perceived probability `1 / 2 + δ + ξ`.
* `Papers.«arxiv-2312.10331».stdNormalTailSecondMoment` and
  `Papers.«arxiv-2312.10331».stdNormalTailSecondMoment_eq` — closed form
  `S(y) = ∫_{z > y} z² φ(z) dz = y φ(y) + Φ(-y)`.
* `Papers.«arxiv-2312.10331».integral_kellyPerceivedGrowth_gaussianReal` — main
  expected growth formula (Eq. `\label{Kgrowth}`).
* `Papers.«arxiv-2312.10331».integral_kellyPerceivedGrowth_gaussianReal_zero` and
  `Papers.«arxiv-2312.10331».tendsto_kellyGaussianExpectedGrowth_right` —
  value `-σ²` at `δ = 0` and limit `2 δ²` as `σ → 0⁺` for `0 < δ`.

## Source correspondence

* Section 5 (`\label{sec:kelly}`), Eq. `\label{eq:kelly}`, lines 555–565:
  `kellyExactGrowth`, `kellyApproxGrowth`, `kellyExactGrowth_le_optimal_of_nonneg`,
  `kellyExactGrowth_le_zero_of_nonpos`, `abs_kellyExactGrowth_sub_kellyApproxGrowth_le`,
  `kellyExactGrowth_sub_kellyApproxGrowth_isLittleO`, `kellyApproxGrowth_le_optimal`,
  `kellyApproxGrowth_optimal_of_pos`, `kellyApproxGrowth_optimal_of_nonpos`.
* Section 5, lines 576–586: `kellyPerceivedGrowth`, `kellyPerceivedGrowth_eq_ite`.
* Section 5, line 595: `stdNormalTailSecondMoment`, `stdNormalTailSecondMoment_eq`.
* Section 5, Eq. `\label{Kgrowth}` (lines 587–600):
  `integral_kellyPerceivedGrowth_gaussianReal`,
  `integral_kellyPerceivedGrowth_gaussianReal_zero`,
  `tendsto_kellyGaussianExpectedGrowth_right`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real Asymptotics
open scoped NNReal Topology

namespace Papers.arxiv_2312_10331

/-! ### Exact and approximate Kelly growth rates -/

/-- The exact one-step Kelly logarithmic growth rate `(1 / 2 + δ) log (1 + a) +
(1 / 2 - δ) log (1 - a)` for betting a fraction `a` at even odds when the win probability is
`1 / 2 + δ`. -/
noncomputable def kellyExactGrowth (a δ : ℝ) : ℝ :=
  (1 / 2 + δ) * Real.log (1 + a) + (1 / 2 - δ) * Real.log (1 - a)

lemma kellyExactGrowth_def (a δ : ℝ) :
    kellyExactGrowth a δ =
      (1 / 2 + δ) * Real.log (1 + a) + (1 / 2 - δ) * Real.log (1 - a) := rfl

@[simp]
lemma kellyExactGrowth_zero_left (δ : ℝ) : kellyExactGrowth 0 δ = 0 := by
  simp [kellyExactGrowth]

/-- The quadratic approximation `2 a δ - a² / 2` to the even-odds Kelly growth rate near
`(a, δ) = (0, 0)`. -/
noncomputable def kellyApproxGrowth (a δ : ℝ) : ℝ :=
  2 * a * δ - a ^ 2 / 2

lemma kellyApproxGrowth_def (a δ : ℝ) :
    kellyApproxGrowth a δ = 2 * a * δ - a ^ 2 / 2 := rfl

@[simp]
lemma kellyApproxGrowth_zero_left (δ : ℝ) : kellyApproxGrowth 0 δ = 0 := by
  simp [kellyApproxGrowth]

@[simp]
lemma kellyApproxGrowth_zero_right (a : ℝ) : kellyApproxGrowth a 0 = -(a ^ 2 / 2) := by
  simp [kellyApproxGrowth]

/-- Exact Kelly optimality for a favorable edge `0 ≤ δ < 1 / 2`: among all betting fractions
`a ∈ [0, 1)`, the exact growth rate is maximized at `a = 2 δ`. -/
theorem kellyExactGrowth_le_optimal_of_nonneg {a δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (ha0 : 0 ≤ a) (ha1 : a < 1) :
    kellyExactGrowth a δ ≤ kellyExactGrowth (2 * δ) δ := by
  have hp : 0 < 1 / 2 + δ := by linarith
  have hq : 0 < 1 / 2 - δ := by linarith
  have h1a : 0 < 1 + a := by linarith
  have h1ma : 0 < 1 - a := by linarith
  have h1d : 0 < 1 + 2 * δ := by linarith
  have h1md : 0 < 1 - 2 * δ := by linarith
  have hlog1 : Real.log ((1 + a) / (1 + 2 * δ)) ≤ (1 + a) / (1 + 2 * δ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1a h1d)
  have hlog2 : Real.log ((1 - a) / (1 - 2 * δ)) ≤ (1 - a) / (1 - 2 * δ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1ma h1md)
  have hdiff : kellyExactGrowth a δ - kellyExactGrowth (2 * δ) δ =
      (1 / 2 + δ) * Real.log ((1 + a) / (1 + 2 * δ)) +
        (1 / 2 - δ) * Real.log ((1 - a) / (1 - 2 * δ)) := by
    rw [kellyExactGrowth, kellyExactGrowth, Real.log_div h1a.ne' h1d.ne',
      Real.log_div h1ma.ne' h1md.ne']
    ring
  have hcomb :
      (1 / 2 + δ) * ((1 + a) / (1 + 2 * δ) - 1) +
        (1 / 2 - δ) * ((1 - a) / (1 - 2 * δ) - 1) = 0 := by
    field_simp [h1d.ne', h1md.ne']
    ring
  have hle : kellyExactGrowth a δ - kellyExactGrowth (2 * δ) δ ≤ 0 := by
    rw [hdiff]
    calc (1 / 2 + δ) * Real.log ((1 + a) / (1 + 2 * δ)) +
          (1 / 2 - δ) * Real.log ((1 - a) / (1 - 2 * δ))
        ≤ (1 / 2 + δ) * ((1 + a) / (1 + 2 * δ) - 1) +
            (1 / 2 - δ) * ((1 - a) / (1 - 2 * δ) - 1) := by
          gcongr
      _ = 0 := hcomb
  linarith

/-- Exact Kelly optimality for a non-favorable edge `-1 / 2 < δ ≤ 0`: among all betting fractions
`a ∈ [0, 1)`, the exact growth rate is nonpositive and maximized at `a = 0`. -/
theorem kellyExactGrowth_le_zero_of_nonpos {a δ : ℝ} (hδ0 : -(1 / 2) < δ) (hδ1 : δ ≤ 0)
    (ha0 : 0 ≤ a) (ha1 : a < 1) :
    kellyExactGrowth a δ ≤ kellyExactGrowth 0 δ := by
  have hp : 0 < 1 / 2 + δ := by linarith
  have hq : 0 < 1 / 2 - δ := by linarith
  have h1a : 0 < 1 + a := by linarith
  have h1ma : 0 < 1 - a := by linarith
  have hlog1 : Real.log (1 + a) ≤ a := by
    linarith [Real.log_le_sub_one_of_pos h1a]
  have hlog2 : Real.log (1 - a) ≤ -a := by
    linarith [Real.log_le_sub_one_of_pos h1ma]
  rw [kellyExactGrowth_zero_left, kellyExactGrowth]
  calc (1 / 2 + δ) * Real.log (1 + a) + (1 / 2 - δ) * Real.log (1 - a)
      ≤ (1 / 2 + δ) * a + (1 / 2 - δ) * (-a) := by gcongr
    _ = 2 * a * δ := by ring
    _ ≤ 0 := by nlinarith

/-- Elementary cubic bound for the second-order Taylor remainder of `log (1 + x)` on
`|x| ≤ 1 / 2`. -/
private lemma abs_log_one_add_sub_quadratic_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 2 * |x| ^ 3 := by
  set g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt g (t ^ 2 / (1 + t)) t := by
    intro t ht
    have ht_abs : |t| ≤ 1 / 2 := by
      rw [abs_le] at hx ⊢
      rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    have ht_pos : 0 < 1 + t := by linarith [(abs_le.mp ht_abs).1]
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log ht_pos.ne'
    have h2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      exact (hasDerivAt_id t).sub hsq
    convert h1.sub h2 using 1
    field_simp [ht_pos.ne']
    ring
  have hbound : ∀ t ∈ Set.uIcc (0 : ℝ) x, ‖t ^ 2 / (1 + t)‖ ≤ 2 * x ^ 2 := by
    intro t ht
    have ht_abs : |t| ≤ |x| := by
      rw [abs_le]
      rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [abs_nonneg x], h2.trans (le_abs_self x)⟩
      · exact ⟨(neg_abs_le x).trans h1, by linarith [abs_nonneg x]⟩
    have ht_half : 1 / 2 ≤ 1 + t := by
      linarith [(abs_le.mp (ht_abs.trans hx)).1]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t),
      abs_of_pos (by linarith : 0 < 1 + t), div_le_iff₀ (by linarith : 0 < 1 + t)]
    have htsq : t ^ 2 ≤ x ^ 2 := by nlinarith [sq_abs t, sq_abs x, abs_nonneg t, abs_nonneg x]
    nlinarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (𝕜 := ℝ) (s := Set.uIcc (0 : ℝ) x) (f := g) (f' := fun t ↦ t ^ 2 / (1 + t))
    (C := 2 * x ^ 2)
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt)
    hbound (convex_uIcc 0 x) Set.left_mem_uIcc Set.right_mem_uIcc
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
  have hx3 : 2 * x ^ 2 * |x| = 2 * |x| ^ 3 := by
    rw [← sq_abs]
    ring
  linarith

/-- Explicit remainder bound between `kellyExactGrowth a δ` and `kellyApproxGrowth a δ` on
`|a| ≤ 1 / 2`, showing the error is `O(|a|³ + |δ| |a|³)`. -/
theorem abs_kellyExactGrowth_sub_kellyApproxGrowth_le {a δ : ℝ} (ha : |a| ≤ 1 / 2) :
    |kellyExactGrowth a δ - kellyApproxGrowth a δ| ≤ 2 * (1 + 2 * |δ|) * |a| ^ 3 := by
  have hneg : |-a| ≤ 1 / 2 := by simpa [abs_neg] using ha
  have hp := abs_log_one_add_sub_quadratic_le ha
  have hm := abs_log_one_add_sub_quadratic_le hneg
  simp only [abs_neg, neg_sq] at hm
  set rp : ℝ := Real.log (1 + a) - (a - a ^ 2 / 2)
  set rm : ℝ := Real.log (1 - a) - (-a - a ^ 2 / 2)
  have hrm_eq : rm = Real.log (1 + -a) - (-a - a ^ 2 / 2) := by
    simp only [rm, sub_eq_add_neg]
  have hdiff : kellyExactGrowth a δ - kellyApproxGrowth a δ =
      (1 / 2 + δ) * rp + (1 / 2 - δ) * rm := by
    simp only [kellyExactGrowth, kellyApproxGrowth, rp, rm]
    ring
  rw [hdiff]
  calc |(1 / 2 + δ) * rp + (1 / 2 - δ) * rm|
      ≤ |(1 / 2 + δ) * rp| + |(1 / 2 - δ) * rm| := abs_add_le _ _
    _ = |1 / 2 + δ| * |rp| + |1 / 2 - δ| * |rm| := by rw [abs_mul, abs_mul]
    _ ≤ |1 / 2 + δ| * (2 * |a| ^ 3) + |1 / 2 - δ| * (2 * |a| ^ 3) := by
        gcongr
        rwa [hrm_eq]
    _ = (|1 / 2 + δ| + |1 / 2 - δ|) * (2 * |a| ^ 3) := by ring
    _ ≤ (1 + 2 * |δ|) * (2 * |a| ^ 3) := by
        have h1 : |1 / 2 + δ| ≤ 1 / 2 + |δ| := by
          calc |1 / 2 + δ| ≤ |1 / 2| + |δ| := abs_add_le _ _
            _ = 1 / 2 + |δ| := by norm_num
        have h2 : |1 / 2 - δ| ≤ 1 / 2 + |δ| := by
          calc |1 / 2 - δ| = |1 / 2 + -δ| := by ring_nf
            _ ≤ |1 / 2| + |-δ| := abs_add_le _ _
            _ = 1 / 2 + |δ| := by simp [abs_neg]
        have ha3 : 0 ≤ 2 * |a| ^ 3 := by positivity
        nlinarith
    _ = 2 * (1 + 2 * |δ|) * |a| ^ 3 := by ring

/-- Quadratic Taylor approximation near `(a, δ) = (0, 0)`:
`kellyExactGrowth a δ - kellyApproxGrowth a δ = o(‖(a, δ)‖²)` as `(a, δ) → (0, 0)`. -/
theorem kellyExactGrowth_sub_kellyApproxGrowth_isLittleO :
    (fun p : ℝ × ℝ ↦ kellyExactGrowth p.1 p.2 - kellyApproxGrowth p.1 p.2) =o[𝓝 (0, 0)]
      (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set r : ℝ := min (1 / 2) (c / 4)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hr] with p hp
  rw [Metric.mem_ball, dist_zero_right] at hp
  have hp1 : |p.1| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le p
  have hp2 : |p.2| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le p
  have hr1 : r ≤ 1 / 2 := min_le_left _ _
  have hr2 : r ≤ c / 4 := min_le_right _ _
  have ha_half : |p.1| ≤ 1 / 2 := hp1.trans (hp.le.trans hr1)
  have hd_half : |p.2| ≤ 1 / 2 := hp2.trans (hp.le.trans hr1)
  have hrem := abs_kellyExactGrowth_sub_kellyApproxGrowth_le (δ := p.2) ha_half
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
  have hcoeff : 2 * (1 + 2 * |p.2|) ≤ 4 := by linarith
  have hpow : |p.1| ^ 3 ≤ ‖p‖ ^ 3 := by gcongr
  have hnorm_le : ‖p‖ ≤ c / 4 := hp.le.trans hr2
  calc |kellyExactGrowth p.1 p.2 - kellyApproxGrowth p.1 p.2|
      ≤ 2 * (1 + 2 * |p.2|) * |p.1| ^ 3 := hrem
    _ ≤ 4 * ‖p‖ ^ 3 := by nlinarith [pow_nonneg (abs_nonneg p.1) 3]
    _ = (4 * ‖p‖) * ‖p‖ ^ 2 := by ring
    _ ≤ c * ‖p‖ ^ 2 := by nlinarith [sq_nonneg ‖p‖]

/-- Optimality of the approximate Kelly growth rate over `a ≥ 0`: `2 a δ - a² / 2` is maximized
at `a = max 0 (2 δ)`. -/
theorem kellyApproxGrowth_le_optimal {a δ : ℝ} (ha : 0 ≤ a) :
    kellyApproxGrowth a δ ≤ kellyApproxGrowth (max 0 (2 * δ)) δ := by
  simp only [kellyApproxGrowth]
  rcases le_or_gt δ 0 with hδ | hδ
  · rw [max_eq_left (by linarith)]
    nlinarith [sq_nonneg a]
  · rw [max_eq_right (by linarith)]
    nlinarith [sq_nonneg (a - 2 * δ)]

/-- For a positive edge `δ > 0`, the optimal approximate Kelly growth rate at `a = 2 δ` is
`2 δ²`. -/
theorem kellyApproxGrowth_optimal_of_pos {δ : ℝ} (hδ : 0 < δ) :
    kellyApproxGrowth (max 0 (2 * δ)) δ = 2 * δ ^ 2 := by
  rw [kellyApproxGrowth, max_eq_right (by linarith)]
  ring

/-- For a nonpositive edge `δ ≤ 0`, the optimal approximate Kelly fraction is `a = 0` and the
resulting growth rate is `0`. -/
theorem kellyApproxGrowth_optimal_of_nonpos {δ : ℝ} (hδ : δ ≤ 0) :
    kellyApproxGrowth (max 0 (2 * δ)) δ = 0 := by
  rw [kellyApproxGrowth, max_eq_left (by linarith)]
  ring

/-! ### Perceived-probability Kelly growth rate -/

/-- The realized approximate Kelly growth rate when the true probability is `1 / 2 + δ` and the
agent bets the perceived-optimal fraction `max 0 (2 (δ + ξ))` based on perceived edge `δ + ξ`. -/
noncomputable def kellyPerceivedGrowth (δ ξ : ℝ) : ℝ :=
  kellyApproxGrowth (max 0 (2 * (δ + ξ))) δ

lemma kellyPerceivedGrowth_def (δ ξ : ℝ) :
    kellyPerceivedGrowth δ ξ = kellyApproxGrowth (max 0 (2 * (δ + ξ))) δ := rfl

/-- Piecewise closed form for `kellyPerceivedGrowth`: it equals `2 (δ² - ξ²)` when `ξ > -δ`
and `0` otherwise. -/
theorem kellyPerceivedGrowth_eq_ite (δ ξ : ℝ) :
    kellyPerceivedGrowth δ ξ = if -δ < ξ then 2 * (δ ^ 2 - ξ ^ 2) else 0 := by
  rw [kellyPerceivedGrowth, kellyApproxGrowth]
  split_ifs with h
  · rw [max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith)]
    ring

@[fun_prop]
lemma continuous_kellyPerceivedGrowth (δ : ℝ) : Continuous (kellyPerceivedGrowth δ) := by
  unfold kellyPerceivedGrowth kellyApproxGrowth
  fun_prop

/-! ### Standard normal tail second moment and expected Kelly growth -/

/-- The upper-tail second moment `S(y) = ∫_{z > y} z² φ(z) dz` of the standard normal
distribution. -/
noncomputable def stdNormalTailSecondMoment (y : ℝ) : ℝ :=
  ∫ z in Set.Ioi y, z ^ 2 * gaussianPDFReal 0 1 z

lemma stdNormalTailSecondMoment_def (y : ℝ) :
    stdNormalTailSecondMoment y = ∫ z in Set.Ioi y, z ^ 2 * gaussianPDFReal 0 1 z := rfl

/-- Integrability of `z ↦ z² * gaussianPDFReal 0 1 z` on `ℝ`. -/
private lemma integrable_sq_mul_gaussianPDFReal :
    Integrable (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 1 z) volume := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq
  have h' : Integrable (fun z : ℝ ↦ gaussianPDFReal 0 1 z * z ^ 2) volume :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero).1 h
  refine h'.congr (ae_of_all _ fun z ↦ ?_)
  ring

/-- Closed form for the standard normal tail second moment:
`S(y) = ∫_{z > y} z² φ(z) dz = y φ(y) + Φ(-y)`. -/
theorem stdNormalTailSecondMoment_eq (y : ℝ) :
    stdNormalTailSecondMoment y = y * gaussianPDFReal 0 1 y + cdf (gaussianReal 0 1) (-y) := by
  rw [stdNormalTailSecondMoment]
  have hderiv : ∀ z : ℝ,
      HasDerivAt (fun t : ℝ ↦ -(t * gaussianPDFReal 0 1 t))
        ((z ^ 2 - 1) * gaussianPDFReal 0 1 z) z := by
    intro z
    have hφ : HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
      simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z
    have hmul : HasDerivAt (fun t : ℝ ↦ t * gaussianPDFReal 0 1 t)
        (1 * gaussianPDFReal 0 1 z + z * (-z * gaussianPDFReal 0 1 z)) z :=
      (hasDerivAt_id z).mul hφ
    have hneg := hmul.neg
    convert hneg using 1
    ring
  have htend : Tendsto (fun t : ℝ ↦ -(t * gaussianPDFReal 0 1 t)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ t * gaussianPDFReal 0 1 t) atTop (𝓝 0) :=
      TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
        atTop_le_cocompact
    simpa using h0.neg
  have hint_sub : IntegrableOn (fun z : ℝ ↦ (z ^ 2 - 1) * gaussianPDFReal 0 1 z) (Set.Ioi y) := by
    have h1 : IntegrableOn (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 1 z) (Set.Ioi y) :=
      integrable_sq_mul_gaussianPDFReal.integrableOn
    have h2 : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioi y) :=
      (integrable_gaussianPDFReal 0 1).integrableOn
    refine (h1.sub h2).congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
    change z ^ 2 * gaussianPDFReal 0 1 z - gaussianPDFReal 0 1 z = _
    ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun t : ℝ ↦ -(t * gaussianPDFReal 0 1 t))
    (f' := fun z : ℝ ↦ (z ^ 2 - 1) * gaussianPDFReal 0 1 z)
    (a := y) (m := 0) (fun z _ ↦ hderiv z) hint_sub htend
  have hsplit : ∫ z in Set.Ioi y, (z ^ 2 - 1) * gaussianPDFReal 0 1 z =
      (∫ z in Set.Ioi y, z ^ 2 * gaussianPDFReal 0 1 z) -
        ∫ z in Set.Ioi y, gaussianPDFReal 0 1 z := by
    rw [← integral_sub integrable_sq_mul_gaussianPDFReal.integrableOn
      (integrable_gaussianPDFReal 0 1).integrableOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
  have htail : ∫ z in Set.Ioi y, gaussianPDFReal 0 1 z = cdf (gaussianReal 0 1) (-y) := by
    simpa using TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero y
  linarith

/-- Main expected Kelly growth formula under Gaussian estimation error `ξ ~ N(0, σ²)` with
`σ > 0` (Eq. `\label{Kgrowth}`):
`E[kellyPerceivedGrowth δ ξ] = 2 (δ² - σ²) Φ(δ / σ) + 2 σ δ φ(δ / σ)`. -/
theorem integral_kellyPerceivedGrowth_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) (δ : ℝ) :
    P[fun ω ↦ kellyPerceivedGrowth δ (ξ ω)] =
      2 * (δ ^ 2 - σ ^ 2) * cdf (gaussianReal 0 1) (δ / σ) +
        2 * σ * δ * gaussianPDFReal 0 1 (δ / σ) := by
  have hlaw_int : P[fun ω ↦ kellyPerceivedGrowth δ (ξ ω)] =
      ∫ x, kellyPerceivedGrowth δ x ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ :=
    hξ.integral_comp (continuous_kellyPerceivedGrowth δ).aestronglyMeasurable
  have hscale : (gaussianReal 0 1).map (σ * ·) = gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
    have h := gaussianReal_map_const_mul (μ := 0) (v := 1) σ
    rw [mul_zero, mul_one] at h
    exact h
  have hstd : ∫ x, kellyPerceivedGrowth δ x ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ =
      ∫ z, kellyPerceivedGrowth δ (σ * z) ∂gaussianReal 0 1 := by
    rw [← hscale, integral_map (by fun_prop)
      (continuous_kellyPerceivedGrowth δ).aestronglyMeasurable]
  rw [hlaw_int, hstd, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hset : ∀ z : ℝ,
      gaussianPDFReal 0 1 z * kellyPerceivedGrowth δ (σ * z) =
        (Set.Ioi (-(δ / σ))).indicator
          (fun z ↦ 2 * (δ ^ 2 * gaussianPDFReal 0 1 z -
            σ ^ 2 * (z ^ 2 * gaussianPDFReal 0 1 z))) z := by
    intro z
    rw [kellyPerceivedGrowth_eq_ite]
    have hiff : -δ < σ * z ↔ -(δ / σ) < z := by
      rw [← neg_div, div_lt_iff₀' hσ]
    by_cases hz : -(δ / σ) < z
    · rw [Set.indicator_of_mem hz, ite_eq_left (hiff.mpr hz)]
      ring
    · rw [Set.indicator_of_notMem hz, ite_eq_right (mt hiff.mp hz)]
      ring
  simp_rw [smul_eq_mul, hset]
  rw [integral_indicator measurableSet_Ioi]
  have hint1 : IntegrableOn (fun z : ℝ ↦ δ ^ 2 * gaussianPDFReal 0 1 z) (Set.Ioi (-(δ / σ))) :=
    ((integrable_gaussianPDFReal 0 1).const_mul (δ ^ 2)).integrableOn
  have hint2 : IntegrableOn (fun z : ℝ ↦ σ ^ 2 * (z ^ 2 * gaussianPDFReal 0 1 z))
      (Set.Ioi (-(δ / σ))) :=
    (integrable_sq_mul_gaussianPDFReal.const_mul (σ ^ 2)).integrableOn
  rw [integral_const_mul, integral_sub hint1 hint2, integral_const_mul, integral_const_mul]
  have htail0 : ∫ z in Set.Ioi (-(δ / σ)), gaussianPDFReal 0 1 z =
      cdf (gaussianReal 0 1) (δ / σ) := by
    simpa using TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero (-(δ / σ))
  have htail2 : ∫ z in Set.Ioi (-(δ / σ)), z ^ 2 * gaussianPDFReal 0 1 z =
      -(δ / σ) * gaussianPDFReal 0 1 (δ / σ) + cdf (gaussianReal 0 1) (δ / σ) := by
    have hS := stdNormalTailSecondMoment_eq (-(δ / σ))
    rw [stdNormalTailSecondMoment_def, neg_neg,
      TauCeti.Probability.gaussianPDFReal_zero_neg 1 (δ / σ)] at hS
    exact hS
  rw [htail0, htail2]
  field_simp [hσ.ne']
  ring

/-- At `δ = 0` (fair bet with no true edge), Gaussian perception noise `ξ ~ N(0, σ²)` produces
expected Kelly growth rate `-σ²`. -/
theorem integral_kellyPerceivedGrowth_gaussianReal_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    P[fun ω ↦ kellyPerceivedGrowth 0 (ξ ω)] = -(σ ^ 2) := by
  rw [integral_kellyPerceivedGrowth_gaussianReal hσ hξ 0, zero_div,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  ring

/-- Small-noise limit for a favorable edge `δ > 0`: as `σ → 0⁺`, the expected Kelly growth rate
`2 (δ² - σ²) Φ(δ / σ) + 2 σ δ φ(δ / σ)` converges to the known-probability optimum `2 δ²`. -/
theorem tendsto_kellyGaussianExpectedGrowth_right {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun σ : ℝ ↦ 2 * (δ ^ 2 - σ ^ 2) * cdf (gaussianReal 0 1) (δ / σ) +
        2 * σ * δ * gaussianPDFReal 0 1 (δ / σ))
      (𝓝[>] 0) (𝓝 (2 * δ ^ 2)) := by
  have hdiv : Tendsto (fun σ : ℝ ↦ δ / σ) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun σ : ℝ ↦ σ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hδ hinv
  have hcdf : Tendsto (fun σ : ℝ ↦ cdf (gaussianReal 0 1) (δ / σ)) (𝓝[>] 0) (𝓝 1) :=
    (tendsto_cdf_atTop (gaussianReal 0 1)).comp hdiv
  have hpdf_zero : Tendsto (fun σ : ℝ ↦ (δ / σ) * gaussianPDFReal 0 1 (δ / σ))
      (𝓝[>] 0) (𝓝 0) :=
    (TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
      atTop_le_cocompact).comp hdiv
  have hpdf_bdd : Tendsto (fun σ : ℝ ↦ gaussianPDFReal 0 1 (δ / σ)) (𝓝[>] 0) (𝓝 0) := by
    have hinv0 : Tendsto (fun σ : ℝ ↦ σ / δ) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun σ : ℝ ↦ σ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
        continuous_id.continuousAt
      simpa using h0.div_const δ
    have hprod := hinv0.mul hpdf_zero
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    field_simp [hδ.ne', hσ.ne']
  have hσ0 : Tendsto (fun σ : ℝ ↦ σ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt
  have hterm1 : Tendsto (fun σ : ℝ ↦ 2 * (δ ^ 2 - σ ^ 2) * cdf (gaussianReal 0 1) (δ / σ))
      (𝓝[>] 0) (𝓝 (2 * δ ^ 2)) := by
    have h1 : Tendsto (fun σ : ℝ ↦ 2 * (δ ^ 2 - σ ^ 2)) (𝓝[>] 0) (𝓝 (2 * δ ^ 2)) := by
      simpa using ((tendsto_const_nhds.sub (hσ0.pow 2)).const_mul 2)
    simpa using h1.mul hcdf
  have hterm2 : Tendsto (fun σ : ℝ ↦ 2 * σ * δ * gaussianPDFReal 0 1 (δ / σ))
      (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun σ : ℝ ↦ 2 * σ * δ) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hσ0.const_mul 2).mul_const δ)
    simpa using h2.mul hpdf_bdd
  simpa using hterm1.add hterm2

/-- Concrete intended-domain witness with `ξ = id` on `(ℝ, gaussianReal 0 1)` at `δ = 1 / 4`,
confirming non-vacuity of the main Gaussian Kelly growth identity. -/
theorem integral_kellyPerceivedGrowth_stdGaussian_witness :
    (gaussianReal 0 1)[fun x ↦ kellyPerceivedGrowth (1 / 4) x] =
      -(15 / 8) * cdf (gaussianReal 0 1) (1 / 4) +
        (1 / 2) * gaussianPDFReal 0 1 (1 / 4) := by
  have hv : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by
    ext
    norm_num
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩)
      (gaussianReal 0 1) := by
    rw [hv]
    exact HasLaw.id
  have h := integral_kellyPerceivedGrowth_gaussianReal (P := gaussianReal 0 1)
    (ξ := id) (σ := 1) one_pos hlaw (1 / 4)
  rw [div_one] at h
  calc (gaussianReal 0 1)[fun x ↦ kellyPerceivedGrowth (1 / 4) x]
      = 2 * ((1 / 4 : ℝ) ^ 2 - 1 ^ 2) * cdf (gaussianReal 0 1) (1 / 4) +
          2 * 1 * (1 / 4) * gaussianPDFReal 0 1 (1 / 4) := h
    _ = -(15 / 8) * cdf (gaussianReal 0 1) (1 / 4) +
          (1 / 2) * gaussianPDFReal 0 1 (1 / 4) := by ring

end Papers.arxiv_2312_10331
