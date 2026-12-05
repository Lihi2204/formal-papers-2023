module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander K. Hartmann, Alexandre
   Krajenbrink, Pierre Le Doussal, "Probing the large deviations for the Beta random walk in
   random medium", arXiv:2307.15041 (v1), https://arxiv.org/abs/2307.15041. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.Analysis.SpecialFunctions.StirlingBinet

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Real.Pointwise
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Fredholm-Kernel Weight Functions, Small-`α` Limit, and Large-Time Saddle-Point Asymptotics

This module formalizes Section III.C and Section III.D of `arXiv:2307.15041v1` under standard Lean
axioms:
- the continuum sticky-Brownian Fredholm-kernel weight `continuumWeight` (`g_c(v)`) and the
  discrete Beta random walk weight `discreteBetaWeight` (`g_RW(v)`), together with the time
  correspondence `T = 2 T̃ / α²`;
- the small-`α` digamma and trigamma difference-quotient limits at `v > 0` and the resulting
  continuum limit `lim_{α → 0⁺} g_RW(v) = g_c(v)`;
- quantitative large-`v` asymptotic bounds for `log Γ(v)`, `ψ₀(v)`, `ψ₁(v)`, and
  `log (Γ(a + v) / Γ(b + v))` up to `O(1 / v³)`;
- the large-`T̃` saddle-point scaling `v = w √T̃` showing that `log g_c(w √T̃)` and
  `log g_RW(w √T̃)` share the identical leading `√T̃` action `ϕ(w) = 1/w - w + (w + ξ) log w` and
  differ only in the subleading `O(1)` prefactor terms `χ(w)` and `χ_RW(w)`;
- the universality rescaling operators relating the discrete and continuum large-deviation rate
  functions and cumulant generating functions via Legendre duality.

## Main declarations

* `Papers.«arxiv-2307.15041».continuumWeight`, `Papers.«arxiv-2307.15041».discreteBetaWeight`,
  `Papers.«arxiv-2307.15041».discreteTimeFromContinuum`,
  `Papers.«arxiv-2307.15041».continuumTimeFromDiscrete`: Fredholm-kernel weight functions and
  discrete/continuum time rescaling.
* `Papers.«arxiv-2307.15041».tendsto_log_Gamma_first_diff_div`,
  `Papers.«arxiv-2307.15041».tendsto_log_Gamma_second_diff_div_sq`,
  `Papers.«arxiv-2307.15041».tendsto_discreteBetaWeight_small_alpha`: small-`α` Taylor-difference
  identities and continuum limit of `g_RW(v)`.
* `Papers.«arxiv-2307.15041».abs_log_Gamma_sub_stirling_one_le`,
  `Papers.«arxiv-2307.15041».abs_polygamma_zero_sub_log_add_inv_two_mul_le`,
  `Papers.«arxiv-2307.15041».abs_polygamma_one_sub_inv_add_inv_two_sq_le`,
  `Papers.«arxiv-2307.15041».gammaRatioLogApprox`,
  `Papers.«arxiv-2307.15041».abs_log_Gamma_sub_log_Gamma_sub_approx_le`: quantitative large-`v`
  asymptotic bounds.
* `Papers.«arxiv-2307.15041».saddlePhi`, `Papers.«arxiv-2307.15041».continuumChi`,
  `Papers.«arxiv-2307.15041».discreteChi`,
  `Papers.«arxiv-2307.15041».tendsto_log_continuumWeight_saddle`,
  `Papers.«arxiv-2307.15041».tendsto_log_discreteBetaWeight_saddle`: large-`T̃` saddle-point
  asymptotics under `v = w √T̃`.
* `Papers.«arxiv-2307.15041».rwRateZOfContinuum`, `Papers.«arxiv-2307.15041».rwRateHOfContinuum`,
  `Papers.«arxiv-2307.15041».rwCumulantOfContinuum`,
  `Papers.«arxiv-2307.15041».sInf_legendre_rwRateZOfContinuum`: universality rescaling operators
  and Legendre transform compatibility.

## Source correspondence

* Section III.B, L267–274 (Eqs. (14)–(15)) and Section III.D, L489–500 (Eqs. (32)–(34)):
  `rwRateZOfContinuum`, `rwRateHOfContinuum`, `rwCumulantOfContinuum`,
  `sInf_legendre_rwRateZOfContinuum`.
* Section III.C, L301–304 (Eq. (18)) and L319–335 (Eqs. (19)–(21)):
  `continuumWeight`, `saddlePhi`, `continuumChi`, `tendsto_log_continuumWeight_saddle`.
* Section III.D, L377–382 (Eq. (25)), L408–415 (Eqs. (26)–(27)), L465–487 (Eqs. (29)–(31)):
  `discreteBetaWeight`, `discreteTimeFromContinuum`, `continuumTimeFromDiscrete`,
  `tendsto_log_Gamma_first_diff_div`, `tendsto_log_Gamma_second_diff_div_sq`,
  `tendsto_discreteBetaWeight_small_alpha`, `gammaRatioLogApprox`,
  `abs_log_Gamma_sub_log_Gamma_sub_approx_le`, `discreteChi`,
  `tendsto_log_discreteBetaWeight_saddle`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2307_15041

/-! ### Continuum and discrete Fredholm-kernel weight functions -/

/-- Continuum sticky-Brownian Fredholm-kernel weight function
`g_c(v) = exp (ξ √T̃ ψ₀(v) + T̃ ψ₁(v)) Γ(v)`. -/
def continuumWeight (ξ Ttilde v : ℝ) : ℝ :=
  Real.exp (ξ * Real.sqrt Ttilde * Real.polygamma 0 v + Ttilde * Real.polygamma 1 v) *
    Real.Gamma v

/-- Definitional unfolding of `continuumWeight`. -/
theorem continuumWeight_def (ξ Ttilde v : ℝ) :
    continuumWeight ξ Ttilde v =
      Real.exp (ξ * Real.sqrt Ttilde * Real.polygamma 0 v + Ttilde * Real.polygamma 1 v) *
        Real.Gamma v := by
  unfold continuumWeight; rfl

/-- Positivity of `continuumWeight ξ Ttilde v` for `v > 0`. -/
theorem continuumWeight_pos (ξ Ttilde : ℝ) {v : ℝ} (hv : 0 < v) :
    0 < continuumWeight ξ Ttilde v :=
  mul_pos (Real.exp_pos _) (Real.Gamma_pos_of_pos hv)

/-- Logarithm of `continuumWeight ξ Ttilde v` for `v > 0`. -/
theorem log_continuumWeight (ξ Ttilde : ℝ) {v : ℝ} (hv : 0 < v) :
    Real.log (continuumWeight ξ Ttilde v) =
      ξ * Real.sqrt Ttilde * Real.polygamma 0 v + Ttilde * Real.polygamma 1 v +
        Real.log (Real.Gamma v) := by
  rw [continuumWeight_def, Real.log_mul (Real.exp_ne_zero _) (Real.Gamma_pos_of_pos hv).ne',
    Real.log_exp]

/-- Discrete Beta random walk Fredholm-kernel weight function `g_RW(v)`. -/
def discreteBetaWeight (α β ξ T v : ℝ) : ℝ :=
  (Real.Gamma v / Real.Gamma (α + v)) ^ ((T - ξ * Real.sqrt (T / 2)) / 2) *
    (Real.Gamma (α + β + v) / Real.Gamma (α + v)) ^ ((T + ξ * Real.sqrt (T / 2)) / 2) *
    Real.Gamma v

/-- Definitional unfolding of `discreteBetaWeight`. -/
theorem discreteBetaWeight_def (α β ξ T v : ℝ) :
    discreteBetaWeight α β ξ T v =
      (Real.Gamma v / Real.Gamma (α + v)) ^ ((T - ξ * Real.sqrt (T / 2)) / 2) *
        (Real.Gamma (α + β + v) / Real.Gamma (α + v)) ^ ((T + ξ * Real.sqrt (T / 2)) / 2) *
        Real.Gamma v := by
  unfold discreteBetaWeight; rfl

/-- Positivity of `discreteBetaWeight α β ξ T v` for `α > 0`, `β > 0`, and `v > 0`. -/
theorem discreteBetaWeight_pos {α β v : ℝ} (ξ T : ℝ) (hα : 0 < α) (hβ : 0 < β) (hv : 0 < v) :
    0 < discreteBetaWeight α β ξ T v := by
  rw [discreteBetaWeight_def]
  have h1 : 0 < Real.Gamma v / Real.Gamma (α + v) :=
    div_pos (Real.Gamma_pos_of_pos hv) (Real.Gamma_pos_of_pos (by linarith))
  have h2 : 0 < Real.Gamma (α + β + v) / Real.Gamma (α + v) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _))
    (Real.Gamma_pos_of_pos hv)

/-- Logarithm of `discreteBetaWeight α β ξ T v` for `α > 0`, `β > 0`, and `v > 0`. -/
theorem log_discreteBetaWeight {α β v : ℝ} (ξ T : ℝ) (hα : 0 < α) (hβ : 0 < β) (hv : 0 < v) :
    Real.log (discreteBetaWeight α β ξ T v) =
      ((T - ξ * Real.sqrt (T / 2)) / 2) *
          (Real.log (Real.Gamma v) - Real.log (Real.Gamma (α + v))) +
        ((T + ξ * Real.sqrt (T / 2)) / 2) *
          (Real.log (Real.Gamma (α + β + v)) - Real.log (Real.Gamma (α + v))) +
        Real.log (Real.Gamma v) := by
  have hg0 := (Real.Gamma_pos_of_pos hv).ne'
  have hg1 := (Real.Gamma_pos_of_pos (by linarith : 0 < α + v)).ne'
  have hg2 := (Real.Gamma_pos_of_pos (by linarith : 0 < α + β + v)).ne'
  have h1 : 0 < Real.Gamma v / Real.Gamma (α + v) :=
    div_pos (Real.Gamma_pos_of_pos hv) (Real.Gamma_pos_of_pos (by linarith))
  have h2 : 0 < Real.Gamma (α + β + v) / Real.Gamma (α + v) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  rw [discreteBetaWeight_def,
    Real.log_mul (mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)).ne' hg0,
    Real.log_mul (Real.rpow_pos_of_pos h1 _).ne' (Real.rpow_pos_of_pos h2 _).ne',
    Real.log_rpow h1, Real.log_rpow h2, Real.log_div hg0 hg1, Real.log_div hg2 hg1]

/-- Symmetric (`β = α`) logarithm decomposition of `discreteBetaWeight α α ξ T v` into second-order
and first-order log-Gamma differences (`α > 0`, `v > 0`). -/
theorem log_discreteBetaWeight_diag {α v : ℝ} (ξ T : ℝ) (hα : 0 < α) (hv : 0 < v) :
    Real.log (discreteBetaWeight α α ξ T v) =
      (T / 2) *
          (Real.log (Real.Gamma (2 * α + v)) - 2 * Real.log (Real.Gamma (α + v)) +
            Real.log (Real.Gamma v)) +
        (ξ * Real.sqrt (T / 2) / 2) *
          (Real.log (Real.Gamma (2 * α + v)) - Real.log (Real.Gamma v)) +
        Real.log (Real.Gamma v) := by
  have h2α : α + α + v = 2 * α + v := by ring
  rw [log_discreteBetaWeight ξ T hα hα hv, h2α]
  ring

/-- Discrete Beta random walk time `T = 2 T̃ / α²` corresponding to continuum time `T̃`. -/
def discreteTimeFromContinuum (α Ttilde : ℝ) : ℝ :=
  2 * Ttilde / α ^ 2

/-- Definitional unfolding of `discreteTimeFromContinuum`. -/
theorem discreteTimeFromContinuum_def (α Ttilde : ℝ) :
    discreteTimeFromContinuum α Ttilde = 2 * Ttilde / α ^ 2 := by
  unfold discreteTimeFromContinuum; rfl

/-- Continuum time `T̃ = α² T / 2` corresponding to discrete Beta random walk time `T`. -/
def continuumTimeFromDiscrete (α T : ℝ) : ℝ :=
  α ^ 2 * T / 2

/-- Definitional unfolding of `continuumTimeFromDiscrete`. -/
theorem continuumTimeFromDiscrete_def (α T : ℝ) :
    continuumTimeFromDiscrete α T = α ^ 2 * T / 2 := by
  unfold continuumTimeFromDiscrete; rfl

/-- Left-inverse identity
`continuumTimeFromDiscrete α (discreteTimeFromContinuum α Ttilde) = Ttilde` for `α ≠ 0`. -/
theorem continuumTimeFromDiscrete_discreteTimeFromContinuum {α : ℝ} (hα : α ≠ 0)
    (Ttilde : ℝ) :
    continuumTimeFromDiscrete α (discreteTimeFromContinuum α Ttilde) = Ttilde := by
  rw [continuumTimeFromDiscrete_def, discreteTimeFromContinuum_def]
  field_simp [hα]

/-- Right-inverse identity `discreteTimeFromContinuum α (continuumTimeFromDiscrete α T) = T` for
`α ≠ 0`. -/
theorem discreteTimeFromContinuum_continuumTimeFromDiscrete {α : ℝ} (hα : α ≠ 0) (T : ℝ) :
    discreteTimeFromContinuum α (continuumTimeFromDiscrete α T) = T := by
  rw [discreteTimeFromContinuum_def, continuumTimeFromDiscrete_def]
  field_simp [hα]

/-! ### Small-`α` digamma and trigamma difference limits and continuum limit -/

private theorem hasDerivAt_log_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.log (Real.Gamma t)) (Real.polygamma 0 x) x := by
  have hne : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  simpa [Function.comp_def, Real.polygamma_zero] using Real.hasDerivAt_log_Gamma hne

private theorem hasDerivAt_polygamma_zero_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.polygamma 0) (Real.polygamma 1 x) x := by
  have hne : ∀ k : ℕ, x + k ≠ 0 := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Real.polygamma_succ 0 x]
  exact (Real.differentiableAt_polygamma 0 hne).hasDerivAt

private theorem tendsto_second_diff_div_sq {f f' : ℝ → ℝ} {v d₂ : ℝ} (hv : 0 < v)
    (hf : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' x) x) (hf' : HasDerivAt f' d₂ v) :
    Tendsto (fun h ↦ (f (v + 2 * h) - 2 * f (v + h) + f v) / h ^ 2)
      (𝓝[≠] 0) (𝓝 d₂) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hf') (ε / 4) hε4
  let δ := min (δ₀ / 2) (v / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by linarith)
  refine ⟨δ, hδ_pos, fun h hh_ne hh_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hh_dist
  rw [Set.mem_compl_singleton_iff] at hh_ne
  have hh_v4 : |h| < v / 4 := hh_dist.trans_le (min_le_right _ _)
  have hh_δ0 : 2 * |h| < δ₀ := by linarith [hh_dist.trans_le (min_le_left _ _)]
  have hh_neg_bound : -(v / 4) < h := (abs_lt.mp hh_v4).1
  let g : ℝ → ℝ := fun t ↦ f (v + h + t) - f (v + t)
  have hg_deriv : ∀ t, |t| ≤ |h| → HasDerivAt g (f' (v + h + t) - f' (v + t)) t := by
    intro t ht
    have hv4 : 4 * (v / 4) = v := by ring
    have hh_gt : -h < v / 4 := neg_lt.mp hh_neg_bound
    have ht_gt : -t < v / 4 := neg_lt.mp (abs_lt.mp (ht.trans_lt hh_v4)).1
    have h1 : HasDerivAt (fun u ↦ f (v + h + u)) (f' (v + h + t)) t := by
      convert (hf (v + h + t) (Set.mem_Ioi.mpr (by linarith))).comp t
        ((hasDerivAt_id t).const_add (v + h)) using 1
      · rfl
      · ring
    have h2 : HasDerivAt (fun u ↦ f (v + u)) (f' (v + t)) t := by
      convert (hf (v + t) (Set.mem_Ioi.mpr (by linarith))).comp t
        ((hasDerivAt_id t).const_add v) using 1
      · rfl
      · ring
    exact h1.sub h2
  have hmvt : ∃ c, |c| ≤ |h| ∧ g h - g 0 = (f' (v + h + c) - f' (v + c)) * h := by
    rcases lt_trichotomy h 0 with hh_neg | rfl | hh_pos
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
        (fun t ↦ f' (v + h + t) - f' (v + t)) hh_neg
        (fun t ht ↦ (hg_deriv t (abs_le.mpr ⟨by linarith [ht.1, abs_of_neg hh_neg],
          by linarith [ht.2, abs_of_neg hh_neg]⟩)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hg_deriv t (abs_le.mpr ⟨by linarith [ht.1, abs_of_neg hh_neg],
          by linarith [ht.2, abs_of_neg hh_neg]⟩))
      refine ⟨c, abs_le.mpr ⟨by linarith [hc_mem.1, abs_of_neg hh_neg],
        by linarith [hc_mem.2, abs_of_neg hh_neg]⟩, ?_⟩
      rw [hc_eq]
      field_simp [hh_ne]
      ring
    · exact absurd rfl hh_ne
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
        (fun t ↦ f' (v + h + t) - f' (v + t)) hh_pos
        (fun t ht ↦ (hg_deriv t (abs_le.mpr ⟨by linarith [ht.1, abs_of_pos hh_pos],
          by linarith [ht.2, abs_of_pos hh_pos]⟩)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hg_deriv t (abs_le.mpr ⟨by linarith [ht.1, abs_of_pos hh_pos],
          by linarith [ht.2, abs_of_pos hh_pos]⟩))
      refine ⟨c, abs_le.mpr ⟨by linarith [hc_mem.1, abs_of_pos hh_pos],
        by linarith [hc_mem.2, abs_of_pos hh_pos]⟩, ?_⟩
      rw [hc_eq]
      field_simp [hh_ne]
      ring
  obtain ⟨c, hc_le, hgh⟩ := hmvt
  have hlin_pt : ∀ y, |y - v| < δ₀ → |f' y - f' v - d₂ * (y - v)| ≤ (ε / 4) * |y - v| := by
    intro y hy
    rcases eq_or_ne y v with rfl | hyv
    · simp
    · have hyv_ne : y ∈ ({v} : Set ℝ)ᶜ := Set.mem_compl_singleton_iff.mpr hyv
      have hyv_dist : dist y v < δ₀ := by simpa [Real.dist_eq] using hy
      have hsl := hδ₀ hyv_ne hyv_dist
      rw [Real.dist_eq, slope_def_field] at hsl
      have hdiv : |(f' y - f' v - d₂ * (y - v)) / (y - v)| ≤ ε / 4 := by
        have hrew : (f' y - f' v - d₂ * (y - v)) / (y - v) = (f' y - f' v) / (y - v) - d₂ := by
          field_simp [sub_ne_zero.mpr hyv]
        rw [hrew]
        exact hsl.le
      rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hyv))] at hdiv
      exact hdiv
  have hy1 : |(v + h + c) - v| < δ₀ := by
    rw [show v + h + c - v = h + c by ring]
    exact (abs_add_le h c).trans_lt (by linarith)
  have hy2 : |(v + c) - v| < δ₀ := by
    rw [add_sub_cancel_left]
    exact hc_le.trans_lt (by linarith)
  have hb1 := hlin_pt (v + h + c) hy1
  have hb2 := hlin_pt (v + c) hy2
  rw [show v + h + c - v = h + c by ring] at hb1
  rw [add_sub_cancel_left] at hb2
  have hdiff_bound : |f' (v + h + c) - f' (v + c) - d₂ * h| ≤ (3 * ε / 4) * |h| := by
    have hiden : f' (v + h + c) - f' (v + c) - d₂ * h =
        (f' (v + h + c) - f' v - d₂ * (h + c)) - (f' (v + c) - f' v - d₂ * c) := by
      ring
    rw [hiden]
    calc
      |(f' (v + h + c) - f' v - d₂ * (h + c)) - (f' (v + c) - f' v - d₂ * c)|
        ≤ |f' (v + h + c) - f' v - d₂ * (h + c)| + |f' (v + c) - f' v - d₂ * c| := abs_sub _ _
      _ ≤ (ε / 4) * |h + c| + (ε / 4) * |c| := add_le_add hb1 hb2
      _ ≤ (ε / 4) * (|h| + |c|) + (ε / 4) * |c| := by gcongr; exact abs_add_le h c
      _ ≤ (ε / 4) * (|h| + |h|) + (ε / 4) * |h| := by gcongr
      _ = (3 * ε / 4) * |h| := by ring
  have hnum_eq : f (v + 2 * h) - 2 * f (v + h) + f v = g h - g 0 := by
    dsimp only [g]
    rw [show v + h + h = v + 2 * h by ring, add_zero]
    ring_nf
  rw [Real.dist_eq, hnum_eq, hgh]
  have hquot : (f' (v + h + c) - f' (v + c)) * h / h ^ 2 - d₂ =
      (f' (v + h + c) - f' (v + c) - d₂ * h) / h := by
    field_simp [hh_ne]
  rw [hquot, abs_div, div_lt_iff₀ (abs_pos.mpr hh_ne)]
  have hh_abs_pos : 0 < |h| := abs_pos.mpr hh_ne
  nlinarith

/-- First-order difference quotient `(log Γ(α + v) - log Γ(v)) / α → ψ₀(v)` as `α → 0` (`α ≠ 0`)
for `v > 0`. -/
theorem tendsto_log_Gamma_first_diff_div {v : ℝ} (hv : 0 < v) :
    Tendsto (fun α ↦ (Real.log (Real.Gamma (α + v)) - Real.log (Real.Gamma v)) / α)
      (𝓝[≠] 0) (𝓝 (Real.polygamma 0 v)) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_log_Gamma_of_pos hv)
  have hshift : Tendsto (fun α : ℝ ↦ α + v) (𝓝[≠] 0) (𝓝[≠] v) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Tendsto (fun α : ℝ ↦ α + v) (𝓝 0) (𝓝 v) := by
        simpa using ((by fun_prop : Continuous fun α : ℝ ↦ α + v).tendsto (0 : ℝ))
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 0)
      exact Set.mem_compl_singleton_iff.mpr (by simpa using hα)
  refine (hslope.comp hshift).congr fun α ↦ ?_
  simp only [Function.comp_apply, slope_def_field, add_sub_cancel_right]

/-- Second-order difference quotient `(log Γ(2α + v) - 2 log Γ(α + v) + log Γ(v)) / α² → ψ₁(v)` as
`α → 0` (`α ≠ 0`) for `v > 0`. -/
theorem tendsto_log_Gamma_second_diff_div_sq {v : ℝ} (hv : 0 < v) :
    Tendsto (fun α ↦
        (Real.log (Real.Gamma (2 * α + v)) - 2 * Real.log (Real.Gamma (α + v)) +
          Real.log (Real.Gamma v)) / α ^ 2)
      (𝓝[≠] 0) (𝓝 (Real.polygamma 1 v)) := by
  have h2 := tendsto_second_diff_div_sq hv
    (fun x hx ↦ hasDerivAt_log_Gamma_of_pos hx) (hasDerivAt_polygamma_zero_of_pos hv)
  refine h2.congr fun α ↦ ?_
  rw [add_comm v (2 * α), add_comm v α]

/-- **Small-`α` continuum limit of the Fredholm-kernel weight** (`β = α > 0`, `T = 2 T̃ / α²`,
`T̃ > 0`, `v > 0`): `lim_{α → 0⁺} g_RW(v) = g_c(v)`. -/
theorem tendsto_discreteBetaWeight_small_alpha (ξ : ℝ) {Ttilde v : ℝ} (hT : 0 < Ttilde)
    (hv : 0 < v) :
    Tendsto (fun α ↦ discreteBetaWeight α α ξ (2 * Ttilde / α ^ 2) v)
      (𝓝[>] 0) (𝓝 (continuumWeight ξ Ttilde v)) := by
  have h1 : Tendsto (fun α ↦
      (Real.log (Real.Gamma (2 * α + v)) - Real.log (Real.Gamma v)) / (2 * α))
      (𝓝[>] 0) (𝓝 (Real.polygamma 0 v)) := by
    have hmul : Tendsto (fun α : ℝ ↦ 2 * α) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Tendsto (fun α : ℝ ↦ 2 * α) (𝓝 0) (𝓝 0) := by
          simpa using ((by fun_prop : Continuous fun α : ℝ ↦ 2 * α).tendsto (0 : ℝ))
        exact hcont.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        exact Set.mem_compl_singleton_iff.mpr (mul_ne_zero two_ne_zero hα.ne')
    exact (tendsto_log_Gamma_first_diff_div hv).comp hmul
  have h2 := (tendsto_log_Gamma_second_diff_div_sq hv).mono_left
    (nhdsWithin_mono 0 (s := Set.Ioi (0 : ℝ)) fun x hx ↦ Set.mem_compl_singleton_iff.mpr hx.ne')
  have hlog_lim : Tendsto (fun α ↦
      Ttilde *
          ((Real.log (Real.Gamma (2 * α + v)) - 2 * Real.log (Real.Gamma (α + v)) +
            Real.log (Real.Gamma v)) / α ^ 2) +
        ξ * Real.sqrt Ttilde *
          ((Real.log (Real.Gamma (2 * α + v)) - Real.log (Real.Gamma v)) / (2 * α)) +
        Real.log (Real.Gamma v))
      (𝓝[>] 0)
      (𝓝 (ξ * Real.sqrt Ttilde * Real.polygamma 0 v + Ttilde * Real.polygamma 1 v +
        Real.log (Real.Gamma v))) := by
    have hcomb := ((h2.const_mul Ttilde).add (h1.const_mul (ξ * Real.sqrt Ttilde))).add_const
      (Real.log (Real.Gamma v))
    convert hcomb using 2
    ring
  have hexp_lim : Tendsto (fun α ↦ Real.exp (
      Ttilde *
          ((Real.log (Real.Gamma (2 * α + v)) - 2 * Real.log (Real.Gamma (α + v)) +
            Real.log (Real.Gamma v)) / α ^ 2) +
        ξ * Real.sqrt Ttilde *
          ((Real.log (Real.Gamma (2 * α + v)) - Real.log (Real.Gamma v)) / (2 * α)) +
        Real.log (Real.Gamma v)))
      (𝓝[>] 0) (𝓝 (continuumWeight ξ Ttilde v)) := by
    rw [← Real.exp_log (continuumWeight_pos ξ Ttilde hv), log_continuumWeight ξ Ttilde hv]
    exact Real.continuous_exp.continuousAt.tendsto.comp hlog_lim
  refine hexp_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  rw [← Real.exp_log (discreteBetaWeight_pos ξ (2 * Ttilde / α ^ 2) hα hα hv),
    log_discreteBetaWeight_diag ξ (2 * Ttilde / α ^ 2) hα hv]
  congr 1
  have hdiv2 : (2 * Ttilde / α ^ 2) / 2 = Ttilde / α ^ 2 := by ring
  have hsqrt : Real.sqrt (Ttilde / α ^ 2) = Real.sqrt Ttilde / α := by
    rw [Real.sqrt_div hT.le, Real.sqrt_sq hα.le]
  rw [hdiv2, hsqrt]
  field_simp [hα.ne']

/-! ### Quantitative large-`v` bounds on `log Γ`, `ψ₀`, `ψ₁`, and `log (Γ(a + v) / Γ(b + v))` -/

private theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  have hb3 : bernoulli 3 = 0 := by
    have h4 := sum_bernoulli 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h4
    simp only [zero_add, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, one_mul, bernoulli_zero, bernoulli_one, bernoulli_two] at h4
    norm_num [show Nat.choose 4 2 = 6 by decide, show Nat.choose 4 3 = 4 by decide] at h4
    linarith
  have hsum := sum_bernoulli 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  simp only [zero_add, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, one_mul, bernoulli_zero, bernoulli_one, bernoulli_two, hb3] at hsum
  norm_num [show Nat.choose 5 2 = 10 by decide, show Nat.choose 5 3 = 10 by decide,
    show Nat.choose 5 4 = 5 by decide] at hsum
  linarith

/-- Quantitative one-term Stirling expansion bound for `Real.log (Real.Gamma v)` (`v > 0`):
`|log Γ(v) - ((v - 1/2) log v - v + log(2π)/2 + 1/(12v))| ≤ 1 / (360 v³)`. -/
theorem abs_log_Gamma_sub_stirling_one_le {v : ℝ} (hv : 0 < v) :
    |Real.log (Real.Gamma v) -
        ((v - 1 / 2) * Real.log v - v + Real.log (2 * Real.pi) / 2 + 1 / (12 * v))| ≤
      1 / (360 * v ^ 3) := by
  have hb := Real.abs_binetMu_sub_sum_le hv 1
  rw [Finset.sum_range_one] at hb
  have hb2 : (bernoulli 2 : ℝ) = 1 / 6 := by
    rw [bernoulli_two]
    norm_num
  have hb4 : (bernoulli 4 : ℝ) = -1 / 30 := by
    exact_mod_cast bernoulli_four_eq
  simp only [zero_add, Nat.cast_zero, mul_zero, pow_one, Nat.cast_one, mul_one,
    Nat.reduceAdd, hb2, hb4] at hb
  norm_num at hb
  have hrew : Real.log (Real.Gamma v) -
      ((v - 1 / 2) * Real.log v - v + Real.log (2 * Real.pi) / 2 + 1 / (12 * v)) =
      Real.binetMu v - 1 / (12 * v) := by
    rw [Real.log_Gamma_eq_binetMu hv]
    ring
  rw [hrew]
  calc
    |Real.binetMu v - 1 / (12 * v)|
      = |Real.binetMu v - 1 / 6 / (2 * v)| := by ring_nf
    _ ≤ 1 / 30 / (12 * v ^ 3) := hb
    _ = 1 / (360 * v ^ 3) := by ring

/-- Quantitative large-`v` asymptotic bound for the digamma function `ψ₀(v)` (`v > 0`):
`|ψ₀(v) - (log v - 1 / (2v))| ≤ 2 / v²`. -/
theorem abs_polygamma_zero_sub_log_add_inv_two_mul_le {v : ℝ} (hv : 0 < v) :
    |Real.polygamma 0 v - (Real.log v - 1 / (2 * v))| ≤ 2 / v ^ 2 := by
  have harg : |((v : ℂ)).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hv.le, abs_zero]
    linarith [Real.pi_pos]
  have h := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
    Real.pi_div_two_pos (by linarith [Real.pi_pos]) harg
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hv.le] at h
  have hcast : Complex.digamma (v : ℂ) - Complex.log (v : ℂ) + (2 * (v : ℂ))⁻¹ =
      (((Real.polygamma 0 v - (Real.log v - 1 / (2 * v)) : ℝ)) : ℂ) := by
    rw [Complex.digamma_ofReal, ← Complex.ofReal_log hv.le, Real.polygamma_zero]
    push_cast
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- Quantitative large-`v` asymptotic bound for the trigamma function `ψ₁(v)` (`v > 0`):
`|ψ₁(v) - (1 / v + 1 / (2v²))| ≤ 1 / (6 v³)`. -/
theorem abs_polygamma_one_sub_inv_add_inv_two_sq_le {v : ℝ} (hv : 0 < v) :
    |Real.polygamma 1 v - (1 / v + 1 / (2 * v ^ 2))| ≤ 1 / (6 * v ^ 3) := by
  have hpg := Real.neg_one_pow_mul_polygamma_eq_integral (m := 1) le_rfl hv
  simp only [pow_one, one_add_one_eq_two, neg_one_sq, one_mul] at hpg
  have hint1 : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-v * t) / (1 - Real.exp (-t))) (Set.Ioi 0) :=
    by simpa using Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (m := 1) le_rfl hv
  have hint_exp0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-v * t)) (Set.Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hv).congr_fun
      (fun _ _ ↦ by simp [neg_mul]) measurableSet_Ioi
  have hint_exp1 : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-v * t)) (Set.Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 2) (by positivity) hv).congr_fun
      (fun t _ ↦ by norm_num [neg_mul]) measurableSet_Ioi
  have hint_exp2 : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-v * t)) (Set.Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 3) (by positivity) hv).congr_fun
      (fun t _ ↦ by norm_num [neg_mul, Real.rpow_two]) measurableSet_Ioi
  have hint2 : IntegrableOn (fun t : ℝ ↦ (1 + t / 2) * Real.exp (-v * t)) (Set.Ioi 0) :=
    (hint_exp0.add (hint_exp1.const_mul (1 / 2))).congr_fun (fun _ _ ↦ by dsimp; ring)
      measurableSet_Ioi
  have hint3 : IntegrableOn (fun t : ℝ ↦ (1 / 12 : ℝ) * (t ^ 2 * Real.exp (-v * t))) (Set.Ioi 0) :=
    hint_exp2.const_mul (1 / 12)
  have hval_exp0 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-v * t) = 1 / v := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hv
    simpa [Real.Gamma_one, neg_mul] using h
  have hval_exp1 : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-v * t) = 1 / v ^ 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by positivity) hv
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-v * t) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) * Real.exp (-(v * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by norm_num [neg_mul]
    rw [hcongr, h, show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hval_exp2 : ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-v * t) = 2 / v ^ 3 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (by positivity) hv
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-v * t) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ ((3 : ℝ) - 1) * Real.exp (-(v * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by norm_num [neg_mul, Real.rpow_two]
    rw [hcongr, h, show (3 : ℝ) = (2 : ℕ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]
    norm_num
    ring
  have hval2 : ∫ t in Set.Ioi (0 : ℝ), (1 + t / 2) * Real.exp (-v * t) =
      1 / v + 1 / (2 * v ^ 2) := by
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), (1 + t / 2) * Real.exp (-v * t) =
        ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-v * t) + (1 / 2 : ℝ) * (t * Real.exp (-v * t))) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [hcongr, integral_add hint_exp0 (hint_exp1.const_mul (1 / 2)), integral_const_mul,
      hval_exp0, hval_exp1]
    ring
  have hval3 : ∫ t in Set.Ioi (0 : ℝ), (1 / 12 : ℝ) * (t ^ 2 * Real.exp (-v * t)) =
      1 / (6 * v ^ 3) := by
    rw [integral_const_mul, hval_exp2]
    ring
  have hdiff_eq : Real.polygamma 1 v - (1 / v + 1 / (2 * v ^ 2)) =
      ∫ t in Set.Ioi (0 : ℝ),
        (t * Real.exp (-v * t) / (1 - Real.exp (-t)) - (1 + t / 2) * Real.exp (-v * t)) := by
    rw [hpg, ← hval2, ← integral_sub hint1 hint2]
  have hker (t : ℝ) (ht : 0 < t) :
      t * Real.exp (-v * t) / (1 - Real.exp (-t)) - (1 + t / 2) * Real.exp (-v * t) =
        t ^ 2 * Real.binetKernel t * Real.exp (-v * t) := by
    have het : Real.exp t - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
    have h1et : 1 - Real.exp (-t) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
    have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    rw [Real.binetKernel_def, Real.exp_neg]
    field_simp [ht.ne', het, h1et, hexp]
    ring
  have hnonneg : 0 ≤ Real.polygamma 1 v - (1 / v + 1 / (2 * v ^ 2)) := by
    rw [hdiff_eq]
    refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    rw [hker t ht]
    exact mul_nonneg (mul_nonneg (sq_nonneg t) (Real.binetKernel_pos ht).le) (Real.exp_nonneg _)
  have hupper : Real.polygamma 1 v - (1 / v + 1 / (2 * v ^ 2)) ≤ 1 / (6 * v ^ 3) := by
    rw [hdiff_eq, ← hval3]
    refine setIntegral_mono_on (hint1.sub hint2) hint3 measurableSet_Ioi fun t ht ↦ ?_
    rw [hker t ht]
    have hle := (Real.binetKernel_lt ht).le
    have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg t)
    nlinarith [Real.exp_nonneg (-v * t)]
  rw [abs_of_nonneg hnonneg]
  exact hupper

/-- Two-term `1 / v` and `1 / v²` asymptotic expansion of `log (Γ(a + v) / Γ(b + v))`. -/
def gammaRatioLogApprox (a b v : ℝ) : ℝ :=
  (a - b) * Real.log v +
    (a - b) * (a + b - 1) / (2 * v) -
    (a * (a - 1) * (2 * a - 1) - b * (b - 1) * (2 * b - 1)) / (12 * v ^ 2)

/-- Definitional unfolding of `gammaRatioLogApprox`. -/
theorem gammaRatioLogApprox_def (a b v : ℝ) :
    gammaRatioLogApprox a b v =
      (a - b) * Real.log v +
        (a - b) * (a + b - 1) / (2 * v) -
        (a * (a - 1) * (2 * a - 1) - b * (b - 1) * (2 * b - 1)) / (12 * v ^ 2) := by
  unfold gammaRatioLogApprox; rfl

private theorem abs_log_one_add_sub_cubic_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)| ≤ 2 * |x| ^ 4 := by
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3)
  have ht_abs_le : ∀ t ∈ uIcc (0 : ℝ) x, |t| ≤ |x| := by
    intro t ht
    rw [uIcc_eq_union] at ht
    rcases ht with ht | ht <;> rw [abs_le] at *
    · exact ⟨by linarith [ht.1, abs_nonneg x], ht.2.trans (le_abs_self x)⟩
    · exact ⟨(neg_abs_le x).trans ht.1, ht.2.trans (abs_nonneg x)⟩
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt φ (-t ^ 3 / (1 + t)) t := by
    intro t ht
    have ht_half : |t| ≤ 1 / 2 := (ht_abs_le t ht).trans hx
    have ht_lo : -(1 / 2 : ℝ) ≤ t ∧ t ≤ 1 / 2 := abs_le.mp ht_half
    have h1t : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) ((1 + t)⁻¹) t := by
      simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log h1t.ne'
    have hd2 : HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2 + u ^ 3 / 3) (1 - t + t ^ 2) t := by
      have hp1 := hasDerivAt_id t
      have hp2 := ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
      have hp3 := ((hasDerivAt_pow 3 t).div_const (3 : ℝ))
      exact ((hp1.sub hp2).add hp3).congr_deriv (by ring)
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [h1t.ne']
    ring
  have hbound : ∀ t ∈ uIcc (0 : ℝ) x, ‖-t ^ 3 / (1 + t)‖ ≤ 2 * |x| ^ 3 := by
    intro t ht
    have ht_lo : -(1 / 2 : ℝ) ≤ t ∧ t ≤ 1 / 2 := abs_le.mp ((ht_abs_le t ht).trans hx)
    have h1t : 1 / 2 ≤ 1 + t := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_pow, abs_of_pos (by linarith : 0 < 1 + t),
      div_le_iff₀ (by linarith : 0 < 1 + t)]
    have hpow : |t| ^ 3 ≤ |x| ^ 3 := by
      have := ht_abs_le t ht
      gcongr
    nlinarith [pow_nonneg (abs_nonneg x) 3]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbound (convex_uIcc 0 x)
    left_mem_uIcc right_mem_uIcc
  have hφ0 : φ 0 = 0 := by norm_num [φ]
  rw [hφ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc
    |φ x| ≤ 2 * |x| ^ 3 * |x| := hmvt
    _ = 2 * |x| ^ 4 := by ring

private theorem abs_log_Gamma_add_sub_approx_le {c v : ℝ} (hv : 2 * (|c| + 1) ≤ v) :
    |Real.log (Real.Gamma (c + v)) -
        ((v + c - 1 / 2) * Real.log v - v + Real.log (2 * Real.pi) / 2 +
          (c * (c - 1) / 2 + 1 / 12) / v - c * (c - 1) * (2 * c - 1) / (12 * v ^ 2))| ≤
      (6 * (|c| + 1) ^ 4 + 1) / v ^ 3 := by
  let R := |c| + 1
  have hR_eq : R = |c| + 1 := rfl
  have hR_ge : 1 ≤ R := by linarith [abs_nonneg c]
  have hv_pos : 0 < v := by linarith [abs_nonneg c]
  have hc_lo : -|c| ≤ c ∧ c ≤ |c| := abs_le.mp le_rfl
  have hcv_lo : v / 2 ≤ c + v := by linarith
  have hcv_pos : 0 < c + v := by linarith
  have hx_abs : |c / v| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hv_pos, div_le_iff₀ hv_pos]
    linarith
  have h1cv : 0 < 1 + c / v := by
    have := (abs_le.mp hx_abs).1
    linarith
  have hlog_add : Real.log (c + v) = Real.log v + Real.log (1 + c / v) := by
    have hprod : c + v = v * (1 + c / v) := by field_simp [hv_pos.ne']; ring
    rw [hprod, Real.log_mul hv_pos.ne' h1cv.ne']
  have h1 : |Real.log (1 + c / v) - (c / v - (c / v) ^ 2 / 2 + (c / v) ^ 3 / 3)| ≤
      2 * (|c| / v) ^ 4 := by
    simpa [abs_div, abs_of_pos hv_pos] using abs_log_one_add_sub_cubic_le hx_abs
  have hv_half_nonneg : 0 ≤ v + c - 1 / 2 := by linarith
  have hv_half_le : v + c - 1 / 2 ≤ 2 * v := by linarith
  have hp1 : |(v + c - 1 / 2) * (Real.log (1 + c / v) -
      (c / v - (c / v) ^ 2 / 2 + (c / v) ^ 3 / 3))| ≤ 4 * R ^ 4 / v ^ 3 := by
    rw [abs_mul, abs_of_nonneg hv_half_nonneg]
    have h4 : 4 * |c| ^ 4 ≤ 4 * R ^ 4 := by
      have : |c| ≤ R := by linarith
      gcongr
    calc
      (v + c - 1 / 2) * |Real.log (1 + c / v) - (c / v - (c / v) ^ 2 / 2 + (c / v) ^ 3 / 3)|
        ≤ (2 * v) * (2 * (|c| / v) ^ 4) := by gcongr
      _ = 4 * |c| ^ 4 / v ^ 3 := by field_simp [hv_pos.ne']; ring
      _ ≤ 4 * R ^ 4 / v ^ 3 := by gcongr
  have hp2 : |(c - 1 / 2) * c ^ 3 / (3 * v ^ 3)| ≤ R ^ 4 / v ^ 3 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < 3 * v ^ 3),
      div_le_iff₀ (by positivity : 0 < 3 * v ^ 3)]
    have hc1 : |c - 1 / 2| ≤ R := by
      calc
        |c - 1 / 2| ≤ |c| + |1 / 2| := abs_sub _ _
        _ ≤ R := by rw [hR_eq]; norm_num
    have hc3 : |c| ^ 3 ≤ R ^ 3 := by
      have : |c| ≤ R := by linarith
      gcongr
    have hmul : |c - 1 / 2| * |c| ^ 3 ≤ R * R ^ 3 :=
      mul_le_mul hc1 hc3 (by positivity) (by positivity)
    calc
      |c - 1 / 2| * |c| ^ 3 ≤ R ^ 4 := by linarith [show R * R ^ 3 = R ^ 4 by ring]
      _ ≤ 3 * R ^ 4 := by nlinarith [pow_pos (by positivity : 0 < R) 4]
      _ = R ^ 4 / v ^ 3 * (3 * v ^ 3) := by field_simp [hv_pos.ne']
  have hst := abs_log_Gamma_sub_stirling_one_le hcv_pos
  have hp3 : |Real.log (Real.Gamma (c + v)) -
      ((c + v - 1 / 2) * Real.log (c + v) - (c + v) + Real.log (2 * Real.pi) / 2 +
        1 / (12 * (c + v)))| ≤ 1 / (45 * v ^ 3) := by
    refine hst.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (v / 2) ^ 3 ≤ (c + v) ^ 3 := pow_le_pow_left₀ (by positivity) hcv_lo 3
    nlinarith
  have hp4 : |1 / (12 * (c + v)) - 1 / (12 * v) + c / (12 * v ^ 2)| ≤ R ^ 2 / (6 * v ^ 3) := by
    have hiden : 1 / (12 * (c + v)) - 1 / (12 * v) + c / (12 * v ^ 2) =
        c ^ 2 / (12 * v ^ 2 * (c + v)) := by
      field_simp [hcv_pos.ne', hv_pos.ne']
      ring
    rw [hiden, abs_div, abs_pow, abs_of_pos (by positivity : 0 < 12 * v ^ 2 * (c + v)),
      div_le_iff₀ (by positivity : 0 < 12 * v ^ 2 * (c + v))]
    have hc2 : |c| ^ 2 ≤ R ^ 2 := by
      have : |c| ≤ R := by linarith
      gcongr
    have hvol : 6 * v ^ 3 ≤ 12 * v ^ 2 * (c + v) := by nlinarith [sq_nonneg v]
    calc
      |c| ^ 2 ≤ R ^ 2 := hc2
      _ = R ^ 2 / (6 * v ^ 3) * (6 * v ^ 3) := by field_simp [hv_pos.ne']
      _ ≤ R ^ 2 / (6 * v ^ 3) * (12 * v ^ 2 * (c + v)) :=
          mul_le_mul_of_nonneg_left hvol (by positivity)
  have hdecomp : Real.log (Real.Gamma (c + v)) -
      ((v + c - 1 / 2) * Real.log v - v + Real.log (2 * Real.pi) / 2 +
        (c * (c - 1) / 2 + 1 / 12) / v - c * (c - 1) * (2 * c - 1) / (12 * v ^ 2)) =
      (Real.log (Real.Gamma (c + v)) -
        ((c + v - 1 / 2) * Real.log (c + v) - (c + v) + Real.log (2 * Real.pi) / 2 +
          1 / (12 * (c + v)))) +
      (v + c - 1 / 2) * (Real.log (1 + c / v) - (c / v - (c / v) ^ 2 / 2 + (c / v) ^ 3 / 3)) +
      (c - 1 / 2) * c ^ 3 / (3 * v ^ 3) +
      (1 / (12 * (c + v)) - 1 / (12 * v) + c / (12 * v ^ 2)) := by
    rw [hlog_add]
    field_simp [hv_pos.ne']
    ring
  rw [hdecomp]
  have htri : ∀ x1 x2 x3 x4 : ℝ, |x1 + x2 + x3 + x4| ≤ |x1| + |x2| + |x3| + |x4| := by
    intro x1 x2 x3 x4
    linarith [abs_add_le (x1 + x2 + x3) x4, abs_add_le (x1 + x2) x3, abs_add_le x1 x2]
  have hR2_le : R ^ 2 ≤ R ^ 4 := by
    have hR2_ge : 1 ≤ R ^ 2 := by nlinarith
    nlinarith [sq_nonneg R]
  have hR4_nn : 0 ≤ R ^ 4 := pow_nonneg (by positivity : 0 ≤ R) 4
  have hnum_le : 1 / 45 + 5 * R ^ 4 + R ^ 2 / 6 ≤ 6 * R ^ 4 + 1 := by
    linarith [show 45 * (1 / 45 : ℝ) = 1 by norm_num, show 6 * (R ^ 2 / 6) = R ^ 2 by ring]
  calc
    |Real.log (Real.Gamma (c + v)) -
        ((c + v - 1 / 2) * Real.log (c + v) - (c + v) + Real.log (2 * Real.pi) / 2 +
          1 / (12 * (c + v))) +
        (v + c - 1 / 2) * (Real.log (1 + c / v) - (c / v - (c / v) ^ 2 / 2 + (c / v) ^ 3 / 3)) +
        (c - 1 / 2) * c ^ 3 / (3 * v ^ 3) +
        (1 / (12 * (c + v)) - 1 / (12 * v) + c / (12 * v ^ 2))|
      ≤ |Real.log (Real.Gamma (c + v)) -
          ((c + v - 1 / 2) * Real.log (c + v) - (c + v) + Real.log (2 * Real.pi) / 2 +
            1 / (12 * (c + v)))| +
        |(v + c - 1 / 2) * (Real.log (1 + c / v) - (c / v - (c / v) ^ 2 / 2 + (c / v) ^ 3 / 3))| +
        |(c - 1 / 2) * c ^ 3 / (3 * v ^ 3)| +
        |1 / (12 * (c + v)) - 1 / (12 * v) + c / (12 * v ^ 2)| := htri _ _ _ _
    _ ≤ 1 / (45 * v ^ 3) + 4 * R ^ 4 / v ^ 3 + R ^ 4 / v ^ 3 + R ^ 2 / (6 * v ^ 3) := by
        linarith
    _ = (1 / 45 + 5 * R ^ 4 + R ^ 2 / 6) / v ^ 3 := by ring
    _ ≤ (6 * R ^ 4 + 1) / v ^ 3 :=
        div_le_div_of_nonneg_right hnum_le (by positivity)

/-- Quantitative large-`v` asymptotic bound for `log (Γ(a + v) / Γ(b + v))` up to `O(1 / v³)`:
for `v ≥ 2 (|a| + |b| + 1)`,
`|log Γ(a + v) - log Γ(b + v) - gammaRatioLogApprox a b v| ≤ (12 (|a| + |b| + 1)⁴ + 2) / v³`. -/
theorem abs_log_Gamma_sub_log_Gamma_sub_approx_le {a b v : ℝ} (hv : 2 * (|a| + |b| + 1) ≤ v) :
    |Real.log (Real.Gamma (a + v)) - Real.log (Real.Gamma (b + v)) - gammaRatioLogApprox a b v| ≤
      (12 * (|a| + |b| + 1) ^ 4 + 2) / v ^ 3 := by
  have hv_pos : 0 < v := by linarith [abs_nonneg a, abs_nonneg b]
  have hv_a : 2 * (|a| + 1) ≤ v := by linarith [abs_nonneg b]
  have hv_b : 2 * (|b| + 1) ≤ v := by linarith [abs_nonneg a]
  have ha := abs_log_Gamma_add_sub_approx_le hv_a
  have hb := abs_log_Gamma_add_sub_approx_le hv_b
  have hiden : Real.log (Real.Gamma (a + v)) - Real.log (Real.Gamma (b + v)) -
      gammaRatioLogApprox a b v =
      (Real.log (Real.Gamma (a + v)) -
        ((v + a - 1 / 2) * Real.log v - v + Real.log (2 * Real.pi) / 2 +
          (a * (a - 1) / 2 + 1 / 12) / v - a * (a - 1) * (2 * a - 1) / (12 * v ^ 2))) -
      (Real.log (Real.Gamma (b + v)) -
        ((v + b - 1 / 2) * Real.log v - v + Real.log (2 * Real.pi) / 2 +
          (b * (b - 1) / 2 + 1 / 12) / v - b * (b - 1) * (2 * b - 1) / (12 * v ^ 2))) := by
    rw [gammaRatioLogApprox_def]
    field_simp [hv_pos.ne']
    ring
  have ha4 : (|a| + 1) ^ 4 ≤ (|a| + |b| + 1) ^ 4 := by
    have : |a| + 1 ≤ |a| + |b| + 1 := by linarith [abs_nonneg b]
    gcongr
  have hb4 : (|b| + 1) ^ 4 ≤ (|a| + |b| + 1) ^ 4 := by
    have : |b| + 1 ≤ |a| + |b| + 1 := by linarith [abs_nonneg a]
    gcongr
  rw [hiden]
  calc
    |(Real.log (Real.Gamma (a + v)) -
        ((v + a - 1 / 2) * Real.log v - v + Real.log (2 * Real.pi) / 2 +
          (a * (a - 1) / 2 + 1 / 12) / v - a * (a - 1) * (2 * a - 1) / (12 * v ^ 2))) -
      (Real.log (Real.Gamma (b + v)) -
        ((v + b - 1 / 2) * Real.log v - v + Real.log (2 * Real.pi) / 2 +
          (b * (b - 1) / 2 + 1 / 12) / v - b * (b - 1) * (2 * b - 1) / (12 * v ^ 2)))|
      ≤ |Real.log (Real.Gamma (a + v)) -
          ((v + a - 1 / 2) * Real.log v - v + Real.log (2 * Real.pi) / 2 +
            (a * (a - 1) / 2 + 1 / 12) / v - a * (a - 1) * (2 * a - 1) / (12 * v ^ 2))| +
        |Real.log (Real.Gamma (b + v)) -
          ((v + b - 1 / 2) * Real.log v - v + Real.log (2 * Real.pi) / 2 +
            (b * (b - 1) / 2 + 1 / 12) / v - b * (b - 1) * (2 * b - 1) / (12 * v ^ 2))| :=
        abs_sub _ _
    _ ≤ (6 * (|a| + 1) ^ 4 + 1) / v ^ 3 + (6 * (|b| + 1) ^ 4 + 1) / v ^ 3 := add_le_add ha hb
    _ = ((6 * (|a| + 1) ^ 4 + 1) + (6 * (|b| + 1) ^ 4 + 1)) / v ^ 3 := by ring
    _ ≤ (12 * (|a| + |b| + 1) ^ 4 + 2) / v ^ 3 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)

/-! ### Large-`T̃` saddle-point scaling `v = w √T̃` -/

/-- Universal leading saddle-point action `ϕ(w) = 1 / w - w + (w + ξ) log w` shared by the
continuum and discrete Beta Fredholm-kernel weights. -/
def saddlePhi (ξ w : ℝ) : ℝ :=
  1 / w - w + (w + ξ) * Real.log w

/-- Definitional unfolding of `saddlePhi`. -/
theorem saddlePhi_def (ξ w : ℝ) :
    saddlePhi ξ w = 1 / w - w + (w + ξ) * Real.log w := by
  unfold saddlePhi; rfl

/-- Subleading `O(1)` prefactor exponent `χ(w) = 1 / (2w²) - ξ / (2w) + log(2π / w) / 2` for the
continuum Fredholm-kernel weight. -/
def continuumChi (ξ w : ℝ) : ℝ :=
  1 / (2 * w ^ 2) - ξ / (2 * w) + Real.log (2 * Real.pi / w) / 2

/-- Definitional unfolding of `continuumChi`. -/
theorem continuumChi_def (ξ w : ℝ) :
    continuumChi ξ w = 1 / (2 * w ^ 2) - ξ / (2 * w) + Real.log (2 * Real.pi / w) / 2 := by
  unfold continuumChi; rfl

/-- Subleading `O(1)` prefactor exponent
`χ_RW(w) = (1 - 2α)(1 / (2w²) - ξ / (2w)) + log(2π / w) / 2` for the discrete Beta Fredholm-kernel
weight. -/
def discreteChi (α ξ w : ℝ) : ℝ :=
  (1 - 2 * α) * (1 / (2 * w ^ 2) - ξ / (2 * w)) + Real.log (2 * Real.pi / w) / 2

/-- Definitional unfolding of `discreteChi`. -/
theorem discreteChi_def (α ξ w : ℝ) :
    discreteChi α ξ w =
      (1 - 2 * α) * (1 / (2 * w ^ 2) - ξ / (2 * w)) + Real.log (2 * Real.pi / w) / 2 := by
  unfold discreteChi; rfl

/-- At `α = 0`, `discreteChi 0 ξ w` reduces to `continuumChi ξ w`. -/
@[simp]
theorem discreteChi_zero (ξ w : ℝ) :
    discreteChi 0 ξ w = continuumChi ξ w := by
  simp [discreteChi_def, continuumChi_def]

/-- **Large-`T̃` saddle-point expansion of `log g_c(w √T̃)`**: for `w > 0`, as `T̃ → +∞`,
`log g_c(w √T̃) - (√T̃ (ϕ(w) + (w + ξ) log √T̃) + χ(w) - log(√T̃) / 2) → 0`. -/
theorem tendsto_log_continuumWeight_saddle (ξ : ℝ) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun Ttilde ↦
        Real.log (continuumWeight ξ Ttilde (w * Real.sqrt Ttilde)) -
          (Real.sqrt Ttilde * (saddlePhi ξ w + (w + ξ) * Real.log (Real.sqrt Ttilde)) +
            continuumChi ξ w - Real.log (Real.sqrt Ttilde) / 2))
      atTop (𝓝 0) := by
  let C : ℝ := |ξ| * 2 / w ^ 2 + 1 / (6 * w ^ 3) + 1 / (12 * w) + 1 / (360 * w ^ 3)
  have hlim : Tendsto (fun Ttilde : ℝ ↦ C / Real.sqrt Ttilde) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Ttilde hT1
  have hT_pos : 0 < Ttilde := zero_lt_one.trans_le hT1
  let s := Real.sqrt Ttilde
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hT1
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  have hs_sq : s ^ 2 = Ttilde := Real.sq_sqrt hT_pos.le
  let v := w * s
  have hv_pos : 0 < v := mul_pos hw hs_pos
  have hlog_v : Real.log v = Real.log w + Real.log s := Real.log_mul hw.ne' hs_pos.ne'
  have hlog_chi : Real.log (2 * Real.pi / w) = Real.log (2 * Real.pi) - Real.log w :=
    Real.log_div (by positivity) hw.ne'
  let e₀ := Real.polygamma 0 v - (Real.log v - 1 / (2 * v))
  let e₁ := Real.polygamma 1 v - (1 / v + 1 / (2 * v ^ 2))
  let e₂ := Real.log (Real.Gamma v) -
    ((v - 1 / 2) * Real.log v - v + Real.log (2 * Real.pi) / 2 + 1 / (12 * v))
  have he₀ : |e₀| ≤ 2 / v ^ 2 := abs_polygamma_zero_sub_log_add_inv_two_mul_le hv_pos
  have he₁ : |e₁| ≤ 1 / (6 * v ^ 3) := abs_polygamma_one_sub_inv_add_inv_two_sq_le hv_pos
  have he₂ : |e₂| ≤ 1 / (360 * v ^ 3) := abs_log_Gamma_sub_stirling_one_le hv_pos
  have hpg0 : Real.polygamma 0 v = Real.log v - 1 / (2 * v) + e₀ := by dsimp [e₀]; ring
  have hpg1 : Real.polygamma 1 v = 1 / v + 1 / (2 * v ^ 2) + e₁ := by dsimp [e₁]; ring
  have hlg : Real.log (Real.Gamma v) =
      (v - 1 / 2) * Real.log v - v + Real.log (2 * Real.pi) / 2 + 1 / (12 * v) + e₂ := by
    dsimp [e₂]; ring
  have hrem : Real.log (continuumWeight ξ Ttilde v) -
      (s * (saddlePhi ξ w + (w + ξ) * Real.log s) + continuumChi ξ w - Real.log s / 2) =
      ξ * s * e₀ + s ^ 2 * e₁ + 1 / (12 * v) + e₂ := by
    rw [log_continuumWeight ξ Ttilde hv_pos, hpg0, hpg1, hlg, saddlePhi_def, continuumChi_def,
      ← hs_sq, Real.sqrt_sq hs_pos.le, hlog_v, hlog_chi]
    dsimp only [v]
    field_simp [hw.ne', hs_pos.ne']
    ring
  rw [Real.norm_eq_abs, hrem]
  have hs_le_s3 : s ≤ s ^ 3 := by nlinarith [sq_nonneg s]
  calc
    |ξ * s * e₀ + s ^ 2 * e₁ + 1 / (12 * v) + e₂|
      ≤ |ξ * s * e₀| + |s ^ 2 * e₁| + |1 / (12 * v)| + |e₂| := by
        linarith [abs_add_le (ξ * s * e₀ + s ^ 2 * e₁ + 1 / (12 * v)) e₂,
          abs_add_le (ξ * s * e₀ + s ^ 2 * e₁) (1 / (12 * v)),
          abs_add_le (ξ * s * e₀) (s ^ 2 * e₁)]
    _ = |ξ| * s * |e₀| + s ^ 2 * |e₁| + 1 / (12 * (w * s)) + |e₂| := by
        rw [abs_mul, abs_mul, abs_of_pos hs_pos, abs_mul, abs_of_pos (sq_pos_of_pos hs_pos),
          abs_of_pos (by positivity : 0 < 1 / (12 * v))]
    _ ≤ |ξ| * s * (2 / (w * s) ^ 2) + s ^ 2 * (1 / (6 * (w * s) ^ 3)) +
          1 / (12 * (w * s)) + 1 / (360 * (w * s) ^ 3) := by
        gcongr
    _ = (|ξ| * 2 / w ^ 2 + 1 / (6 * w ^ 3) + 1 / (12 * w)) / s + (1 / (360 * w ^ 3)) / s ^ 3 := by
        field_simp [hw.ne', hs_pos.ne']
    _ ≤ C / s := by
        dsimp only [C]
        simp only [add_div]
        gcongr

/-- **Large-`T̃` saddle-point expansion of `log g_RW(w √T̃)`**: for `α > 0` and `w > 0`,
with `T = 2 T̃ / α²`, as `T̃ → +∞`,
`log g_RW(w √T̃) - (√T̃ (ϕ(w) + (w + ξ) log √T̃) + χ_RW(w) - log(√T̃) / 2) → 0`. -/
theorem tendsto_log_discreteBetaWeight_saddle {α : ℝ} (hα : 0 < α) (ξ : ℝ) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun Ttilde ↦
        Real.log (discreteBetaWeight α α ξ (2 * Ttilde / α ^ 2) (w * Real.sqrt Ttilde)) -
          (Real.sqrt Ttilde * (saddlePhi ξ w + (w + ξ) * Real.log (Real.sqrt Ttilde)) +
            discreteChi α ξ w - Real.log (Real.sqrt Ttilde) / 2))
      atTop (𝓝 0) := by
  let R := |2 * α| + |0| + 1
  let K : ℝ := 12 * R ^ 4 + 2
  let C : ℝ := (3 * K) / (α ^ 2 * w ^ 3) + (|ξ| * K) / (2 * α * w ^ 3) +
    (|ξ| * |2 * α - 1| * |4 * α - 1|) / (12 * w ^ 2) +
    1 / (12 * w) + 1 / (360 * w ^ 3)
  have hlim : Tendsto (fun Ttilde : ℝ ↦ C / Real.sqrt Ttilde) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
  refine squeeze_zero_norm' ?_ hlim
  let T₀ := max 1 ((2 * R / w) ^ 2)
  filter_upwards [eventually_ge_atTop T₀] with Ttilde hT
  have hT1 : 1 ≤ Ttilde := (le_max_left _ _).trans hT
  have hT_pos : 0 < Ttilde := zero_lt_one.trans_le hT1
  let s := Real.sqrt Ttilde
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hT1
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  have hs_sq : s ^ 2 = Ttilde := Real.sq_sqrt hT_pos.le
  let v := w * s
  have hv_pos : 0 < v := mul_pos hw hs_pos
  have hv_ge_2R : 2 * R ≤ v := by
    have hT_ge : (2 * R / w) ^ 2 ≤ Ttilde := (le_max_right _ _).trans hT
    have hs_ge : 2 * R / w ≤ s := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * R / w)]
      exact Real.sqrt_le_sqrt hT_ge
    dsimp only [v]
    rw [div_le_iff₀ hw] at hs_ge
    linarith
  have hv_ge_1R : 2 * (|α| + |0| + 1) ≤ v := by
    refine le_trans ?_ hv_ge_2R
    dsimp only [R]
    have : |α| ≤ |2 * α| := by
      rw [abs_of_pos hα, abs_of_pos (by linarith)]
      linarith
    linarith
  have hlog_v : Real.log v = Real.log w + Real.log s := Real.log_mul hw.ne' hs_pos.ne'
  have hlog_chi : Real.log (2 * Real.pi / w) = Real.log (2 * Real.pi) - Real.log w :=
    Real.log_div (by positivity) hw.ne'
  let d₂ := Real.log (Real.Gamma (2 * α + v)) - Real.log (Real.Gamma v) -
    gammaRatioLogApprox (2 * α) 0 v
  let d₁ := Real.log (Real.Gamma (α + v)) - Real.log (Real.Gamma v) -
    gammaRatioLogApprox α 0 v
  let e₂ := Real.log (Real.Gamma v) -
    ((v - 1 / 2) * Real.log v - v + Real.log (2 * Real.pi) / 2 + 1 / (12 * v))
  have hd₂ : |d₂| ≤ K / v ^ 3 := by
    simpa [d₂, K, R] using abs_log_Gamma_sub_log_Gamma_sub_approx_le (a := 2 * α) (b := 0) hv_ge_2R
  have hd₁ : |d₁| ≤ K / v ^ 3 := by
    have hK1 : 12 * (|α| + |0| + 1) ^ 4 + 2 ≤ K := by
      dsimp only [K, R]
      have : |α| ≤ |2 * α| := by rw [abs_of_pos hα, abs_of_pos (by linarith)]; linarith
      gcongr
    have hb1 := (abs_log_Gamma_sub_log_Gamma_sub_approx_le (a := α) (b := 0) hv_ge_1R).trans
      (div_le_div_of_nonneg_right hK1 (by positivity))
    simpa [d₁] using hb1
  have he₂ : |e₂| ≤ 1 / (360 * v ^ 3) := abs_log_Gamma_sub_stirling_one_le hv_pos
  have hL2 : Real.log (Real.Gamma (2 * α + v)) - Real.log (Real.Gamma v) =
      gammaRatioLogApprox (2 * α) 0 v + d₂ := by dsimp [d₂]; ring
  have hL1 : Real.log (Real.Gamma (α + v)) - Real.log (Real.Gamma v) =
      gammaRatioLogApprox α 0 v + d₁ := by dsimp [d₁]; ring
  have hL210 : Real.log (Real.Gamma (2 * α + v)) - 2 * Real.log (Real.Gamma (α + v)) +
      Real.log (Real.Gamma v) =
      (Real.log (Real.Gamma (2 * α + v)) - Real.log (Real.Gamma v)) -
        2 * (Real.log (Real.Gamma (α + v)) - Real.log (Real.Gamma v)) := by ring
  have hlg : Real.log (Real.Gamma v) =
      (v - 1 / 2) * Real.log v - v + Real.log (2 * Real.pi) / 2 + 1 / (12 * v) + e₂ := by
    dsimp [e₂]; ring
  have hdiv2 : (2 * Ttilde / α ^ 2) / 2 = s ^ 2 / α ^ 2 := by rw [← hs_sq]; ring
  have hsqrt : Real.sqrt (s ^ 2 / α ^ 2) = s / α := by
    rw [Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs_pos.le, Real.sqrt_sq hα.le]
  have hrem : Real.log (discreteBetaWeight α α ξ (2 * Ttilde / α ^ 2) v) -
      (s * (saddlePhi ξ w + (w + ξ) * Real.log s) + discreteChi α ξ w - Real.log s / 2) =
      (s ^ 2 / α ^ 2) * (d₂ - 2 * d₁) + (ξ * s / (2 * α)) * d₂ +
        (-ξ * (2 * α - 1) * (4 * α - 1) / (12 * w ^ 2 * s)) + 1 / (12 * v) + e₂ := by
    rw [log_discreteBetaWeight_diag ξ (2 * Ttilde / α ^ 2) hα hv_pos, hdiv2, hsqrt, hL210,
      hL2, hL1, hlg, gammaRatioLogApprox_def, gammaRatioLogApprox_def, saddlePhi_def,
      discreteChi_def, hlog_v, hlog_chi]
    dsimp only [v]
    field_simp [hα.ne', hw.ne', hs_pos.ne']
    ring
  rw [Real.norm_eq_abs, hrem]
  have hs_le_s2 : s ≤ s ^ 2 := by nlinarith
  have hs_le_s3 : s ≤ s ^ 3 := by nlinarith [sq_nonneg s]
  have hK_nonneg : 0 ≤ K := by dsimp [K, R]; positivity
  have htri5 : ∀ x1 x2 x3 x4 x5 : ℝ,
      |x1 + x2 + x3 + x4 + x5| ≤ |x1| + |x2| + |x3| + |x4| + |x5| := by
    intro x1 x2 x3 x4 x5
    linarith [abs_add_le (x1 + x2 + x3 + x4) x5, abs_add_le (x1 + x2 + x3) x4,
      abs_add_le (x1 + x2) x3, abs_add_le x1 x2]
  calc
    |(s ^ 2 / α ^ 2) * (d₂ - 2 * d₁) + (ξ * s / (2 * α)) * d₂ +
        (-ξ * (2 * α - 1) * (4 * α - 1) / (12 * w ^ 2 * s)) + 1 / (12 * v) + e₂|
      ≤ |(s ^ 2 / α ^ 2) * (d₂ - 2 * d₁)| + |(ξ * s / (2 * α)) * d₂| +
          |-ξ * (2 * α - 1) * (4 * α - 1) / (12 * w ^ 2 * s)| + |1 / (12 * v)| + |e₂| :=
        htri5 _ _ _ _ _
    _ ≤ (s ^ 2 / α ^ 2) * (|d₂| + 2 * |d₁|) + (|ξ| * s / (2 * α)) * |d₂| +
          (|ξ| * |2 * α - 1| * |4 * α - 1|) / (12 * w ^ 2 * s) +
          1 / (12 * (w * s)) + |e₂| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < s ^ 2 / α ^ 2), abs_mul, abs_div, abs_mul,
          abs_of_pos hs_pos, abs_of_pos (by positivity : 0 < 2 * α), abs_div, abs_mul, abs_mul,
          abs_neg, abs_of_pos (by positivity : 0 < 12 * w ^ 2 * s),
          abs_of_pos (by positivity : 0 < 1 / (12 * v))]
        gcongr
        calc
          |d₂ - 2 * d₁| ≤ |d₂| + |2 * d₁| := abs_sub _ _
          _ = |d₂| + 2 * |d₁| := by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    _ ≤ (s ^ 2 / α ^ 2) * (K / (w * s) ^ 3 + 2 * (K / (w * s) ^ 3)) +
          (|ξ| * s / (2 * α)) * (K / (w * s) ^ 3) +
          (|ξ| * |2 * α - 1| * |4 * α - 1|) / (12 * w ^ 2 * s) +
          1 / (12 * (w * s)) + 1 / (360 * (w * s) ^ 3) := by
        gcongr
    _ = ((3 * K) / (α ^ 2 * w ^ 3)) / s + ((|ξ| * K) / (2 * α * w ^ 3)) / s ^ 2 +
          ((|ξ| * |2 * α - 1| * |4 * α - 1|) / (12 * w ^ 2)) / s +
          (1 / (12 * w)) / s + (1 / (360 * w ^ 3)) / s ^ 3 := by
        field_simp [hα.ne', hw.ne', hs_pos.ne']
        ring
    _ ≤ C / s := by
        dsimp only [C]
        simp only [add_div]
        gcongr

/-! ### Universality rescaling operators and Legendre transform compatibility -/

/-- Discrete Beta random walk large-deviation rate function `Φ̂_ξ^RW(Z) = (α / √2) Φ̂_ξ(Z)` induced
from the continuum rate function `Φ̂_ξ`. -/
def rwRateZOfContinuum (α : ℝ) (hatPhi : ℝ → ℝ) (Z : ℝ) : ℝ :=
  (α / Real.sqrt 2) * hatPhi Z

/-- Definitional unfolding of `rwRateZOfContinuum`. -/
theorem rwRateZOfContinuum_def (α : ℝ) (hatPhi : ℝ → ℝ) (Z : ℝ) :
    rwRateZOfContinuum α hatPhi Z = (α / Real.sqrt 2) * hatPhi Z := by
  unfold rwRateZOfContinuum; rfl

/-- Discrete Beta random walk logarithmic rate function `Φ_ξ^RW(H) = (α / √2) Φ_ξ(H)` induced
from the continuum logarithmic rate function `Φ_ξ`. -/
def rwRateHOfContinuum (α : ℝ) (phi : ℝ → ℝ) (H : ℝ) : ℝ :=
  (α / Real.sqrt 2) * phi H

/-- Definitional unfolding of `rwRateHOfContinuum`. -/
theorem rwRateHOfContinuum_def (α : ℝ) (phi : ℝ → ℝ) (H : ℝ) :
    rwRateHOfContinuum α phi H = (α / Real.sqrt 2) * phi H := by
  unfold rwRateHOfContinuum; rfl

/-- Discrete Beta random walk scaled cumulant generating function
`Ψ_ξ^RW(z) = (α / √2) Ψ_ξ(z √2 / α)` induced from the continuum cumulant `Ψ_ξ`. -/
def rwCumulantOfContinuum (α : ℝ) (psi : ℝ → ℝ) (z : ℝ) : ℝ :=
  (α / Real.sqrt 2) * psi (z * Real.sqrt 2 / α)

/-- Definitional unfolding of `rwCumulantOfContinuum`. -/
theorem rwCumulantOfContinuum_def (α : ℝ) (psi : ℝ → ℝ) (z : ℝ) :
    rwCumulantOfContinuum α psi z = (α / Real.sqrt 2) * psi (z * Real.sqrt 2 / α) := by
  unfold rwCumulantOfContinuum; rfl

/-- **Exact Legendre transform compatibility of the discrete-to-continuum universality rescaling**
(`α > 0`):
`inf_{Z ∈ [0, 1]} (z Z + Φ̂_ξ^RW(Z)) = (α / √2) inf_{Z ∈ [0, 1]} ((z √2 / α) Z + Φ̂_ξ(Z))`
whenever `hatPhi` is bounded below on `[0, 1]`. -/
theorem sInf_legendre_rwRateZOfContinuum {α : ℝ} (hα : 0 < α) (z : ℝ) (hatPhi : ℝ → ℝ)
    (hbdd : BddBelow (hatPhi '' Set.Icc (0 : ℝ) 1)) :
    sInf ((fun Z : ℝ ↦ z * Z + rwRateZOfContinuum α hatPhi Z) '' Set.Icc (0 : ℝ) 1) =
      (α / Real.sqrt 2) *
        sInf ((fun Z : ℝ ↦ (z * Real.sqrt 2 / α) * Z + hatPhi Z) '' Set.Icc (0 : ℝ) 1) := by
  let c : ℝ := α / Real.sqrt 2
  have hc : 0 ≤ c := div_nonneg hα.le (Real.sqrt_nonneg 2)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpt : ∀ Z : ℝ, z * Z + rwRateZOfContinuum α hatPhi Z =
      c * ((z * Real.sqrt 2 / α) * Z + hatPhi Z) := fun Z ↦ by
    rw [rwRateZOfContinuum_def]
    dsimp only [c]
    field_simp [hα.ne', hsq2_ne]
  have himg :
      (fun Z : ℝ ↦ z * Z + rwRateZOfContinuum α hatPhi Z) '' Set.Icc (0 : ℝ) 1 =
        (fun y : ℝ ↦ c * y) ''
          ((fun Z : ℝ ↦ (z * Real.sqrt 2 / α) * Z + hatPhi Z) '' Set.Icc (0 : ℝ) 1) := by
    ext y
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      exact ⟨(z * Real.sqrt 2 / α) * Z + hatPhi Z, ⟨Z, hZ, rfl⟩, (hpt Z).symm⟩
    · rintro ⟨w, ⟨Z, hZ, rfl⟩, rfl⟩
      exact ⟨Z, hZ, hpt Z⟩
  have hne : ((fun Z : ℝ ↦ (z * Real.sqrt 2 / α) * Z + hatPhi Z) '' Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨m, hm⟩ := hbdd
  have hbdd_sum :
      BddBelow ((fun Z : ℝ ↦ (z * Real.sqrt 2 / α) * Z + hatPhi Z) '' Set.Icc (0 : ℝ) 1) := by
    refine ⟨m - |z * Real.sqrt 2 / α|, ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩
    have hmZ : m ≤ hatPhi Z := hm ⟨Z, hZ, rfl⟩
    have hlin : -|z * Real.sqrt 2 / α| ≤ (z * Real.sqrt 2 / α) * Z := by
      have habs : |(z * Real.sqrt 2 / α) * Z| ≤ |z * Real.sqrt 2 / α| := by
        rw [abs_mul, abs_of_nonneg hZ.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hZ.2
      linarith [(abs_le.mp habs).1]
    linarith
  rw [himg]
  exact (Monotone.map_csInf_of_continuousAt
    (f := fun y : ℝ ↦ c * y) (continuous_const.mul continuous_id).continuousAt
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc) hne hbdd_sum).symm

end Papers.arxiv_2307_15041
end
