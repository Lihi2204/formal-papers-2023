module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paavo Salminen, Christophe Vignat,
   "Probabilistic aspects of Jacobi theta functions", arXiv:2303.05942,
   https://arxiv.org/abs/2303.05942, DOI: https://doi.org/10.7146/math.scand.a-148416. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05942.MittagLeffler
public import Papers.arxiv_2303_05942.ModularIdentities

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Modular Identity and First Exit Density of Killed Brownian Motion

First half of Section 6 (`main.tex:707-780`) of Salminen and Vignat (`arXiv:2303.05942v1`),
deriving the modular identity associated with the first exit time $H$ of one-dimensional Brownian
motion from $(-1, 1)$ (Theorem `prop51` / `(mod4)`, equations `(exit2)` and `(exit3)`, and Remark
`conn` / `(new111)`), together with the 1D heat equation for `pY`, strict positivity $f_H(t) > 0$
for all $t > 0$, sharpness at $t = 0$, and the exact tail-integral survival formula for
`killedExitTime` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.05942».killedExitDensitySpectral`,
  `Papers.«arxiv-2303.05942».killedExitDensityImage`,
  `Papers.«arxiv-2303.05942».killedExitDensitySpectral_eq_tsum_int`,
  `Papers.«arxiv-2303.05942».killedExitDensityImage_eq_tsum_nat`: spectral and image-charge series
  for the density $f_H(t)$ of $H$ (`(mod4)`, `(exit3)`).
* `Papers.«arxiv-2303.05942».probReal_killedExitTime_gt_zero_eq_tsum`,
  `Papers.«arxiv-2303.05942».neg_deriv_killedSurvival_zero_eq`,
  `Papers.«arxiv-2303.05942».deriv_pY_time_eq_half_iteratedDeriv_two_space`,
  `Papers.«arxiv-2303.05942».killedExitDensitySpectral_eq_boundary_flux`: spectral survival
  probability, time-derivative identity `(exit3)`, 1D heat equation for `pY`, and boundary-flux
  identity `(exit2)`.
* `Papers.«arxiv-2303.05942».killedExitDensitySpectral_eq_image`,
  `Papers.«arxiv-2303.05942».theorem_prop51_mod4`,
  `Papers.«arxiv-2303.05942».theta1DerivTau_zero_I_mul`,
  `Papers.«arxiv-2303.05942».killedExitDensitySpectral_pos`,
  `Papers.«arxiv-2303.05942».not_summable_mod4_lhs_zero`,
  `Papers.«arxiv-2303.05942».probReal_killedExitTime_gt_zero_eq_setIntegral_density`: Theorem
  `prop51` (`(mod4)`), Remark `conn` (`(new111)`), strict positivity $f_H(t) > 0$, sharpness at
  $t = 0$, and tail-density survival probability.

## Source correspondence and domain guard

* Corresponds to `main.tex` (`arXiv:2303.05942v1`, Section 6,
  lines 707–780).
* **Domain guard (`main.tex:716-721`)**: Theorem `prop51` (`(mod4)`) states an identity between
  expressions for the positive-time exit density $f_H(t)$ without printing $t > 0$ inside the
  theorem environment. The identity requires $0 < t$: at $t = 0$ the spectral series fails to
  converge (`not_summable_mod4_lhs_zero`) while the Gaussian prefactor divides by zero.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2303_05942

/-! ### Killed Brownian Exit Density `f_H`, Heat PDE, Boundary Flux, and Theorem `prop51` -/

/-- One-sided spectral series for the first-exit density $f_H(t)$ of Brownian motion started at
$0$ from $(-1, 1)$:
$f_H(t) = \frac{\pi}{2}\sum_{n=0}^\infty (-1)^n (2n+1) e^{-(2n+1)^2 \pi^2 t / 8}$. -/
def killedExitDensitySpectral (t : ℝ) : ℝ :=
  (Real.pi / 2) * ∑' n : ℕ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
    Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t)

/-- Definitional unfolding of `killedExitDensitySpectral`. -/
theorem killedExitDensitySpectral_def (t : ℝ) :
    killedExitDensitySpectral t =
      (Real.pi / 2) * ∑' n : ℕ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
        Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t) := by rfl

/-- Pointwise evaluation of `killedExitDensitySpectral`. -/
@[simp] theorem killedExitDensitySpectral_apply (t : ℝ) :
    killedExitDensitySpectral t =
      (Real.pi / 2) * ∑' n : ℕ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
        Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t) := by rfl

/-- Bilateral image-charge Gaussian series for the first-exit density $f_H(t)$:
$\frac{1}{\sqrt{2\pi t^3}} \sum_{n \in \mathbb{Z}} (-1)^n (2n+1) e^{-(2n+1)^2 / (2t)}$. -/
def killedExitDensityImage (t : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * t ^ 3)) * ∑' n : ℤ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
    Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t))

/-- Definitional unfolding of `killedExitDensityImage`. -/
theorem killedExitDensityImage_def (t : ℝ) :
    killedExitDensityImage t =
      (1 / Real.sqrt (2 * Real.pi * t ^ 3)) * ∑' n : ℤ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
        Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) := by rfl

/-- Pointwise evaluation of `killedExitDensityImage`. -/
@[simp] theorem killedExitDensityImage_apply (t : ℝ) :
    killedExitDensityImage t =
      (1 / Real.sqrt (2 * Real.pi * t ^ 3)) * ∑' n : ℤ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
        Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) := by rfl

private lemma summable_odd_mul_exp_quad {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ ↦ (2 * (n : ℝ) + 1) * Real.exp (-c * (2 * (n : ℝ) + 1) ^ 2) := by
  have hr : Real.exp (-c / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left (1 / c)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  let u : ℝ := 2 * (n : ℝ) + 1
  have hu : 1 ≤ u := by dsimp [u]; linarith
  have hexp_u : c * u ≤ Real.exp (c * u / 2) := by
    have h1 := Real.add_one_le_exp (c * u / 2)
    have h2 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ c * u / 2)
    nlinarith
  have hle1 : u ≤ (1 / c) * Real.exp (c * u / 2) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hc, mul_comm]; exact hexp_u
  calc u * Real.exp (-c * u ^ 2)
      ≤ ((1 / c) * Real.exp (c * u / 2)) * Real.exp (-c * u ^ 2) :=
        mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
    _ = (1 / c) * Real.exp (c * u / 2 - c * u ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (1 / c) * Real.exp (-c / 2) ^ n := by
        rw [← Real.exp_nat_mul]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hsq : (n : ℝ) ≤ 2 * u ^ 2 - u := by dsimp [u]; nlinarith
        nlinarith

private lemma neg_one_zpow_neg_succ_odd (n : ℕ) :
    (-1 : ℝ) ^ (-(n + 1 : ℤ)) * (2 * ((-(n + 1 : ℤ) : ℤ) : ℝ) + 1) =
      (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) := by
  rw [show (-(n + 1 : ℤ)) = -(((n + 1 : ℕ) : ℤ)) by push_cast; ring,
    zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one, pow_succ (-1 : ℝ) n]
  push_cast
  ring

/-- Summability of the one-sided spectral exit-density series for `t > 0`. -/
theorem summable_killedExitDensitySpectral_term {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
      Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t) := by
  refine (summable_odd_mul_exp_quad (c := Real.pi ^ 2 * t / 8) (by positivity)).of_norm_bounded
    fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
  exact le_of_eq (by congr 2; ring)

/-- Bilateral (`ℤ`) representation of `killedExitDensitySpectral` for `t > 0`. -/
theorem killedExitDensitySpectral_eq_tsum_int {t : ℝ} (ht : 0 < t) :
    killedExitDensitySpectral t =
      (Real.pi / 4) * ∑' n : ℤ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
        Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t) := by
  let f : ℤ → ℝ := fun n ↦ (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
    Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t)
  have hf_nat : Summable fun n : ℕ ↦ f (n : ℤ) :=
    (summable_killedExitDensitySpectral_term ht).congr fun n ↦ by simp [f]
  have hf_eq : ∀ n : ℕ, f (-(n + 1 : ℤ)) = f (n : ℤ) := fun n ↦ by
    dsimp only [f]
    have h1 := neg_one_zpow_neg_succ_odd n
    have h2 : (2 * ((-(n + 1 : ℤ) : ℤ) : ℝ) + 1) ^ 2 = (2 * (n : ℝ) + 1) ^ 2 := by
      push_cast; ring
    rw [h1, h2, zpow_natCast, Int.cast_natCast]
  have hf_neg : Summable fun n : ℕ ↦ f (-(n + 1 : ℤ)) := hf_nat.congr fun n ↦ (hf_eq n).symm
  change killedExitDensitySpectral t = (Real.pi / 4) * ∑' n : ℤ, f n
  rw [tsum_of_nat_of_neg_add_one hf_nat hf_neg, tsum_congr hf_eq, killedExitDensitySpectral_apply]
  have hcast : (∑' n : ℕ, f (n : ℤ)) = ∑' n : ℕ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
      Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t) :=
    tsum_congr fun n ↦ by simp [f]
  rw [hcast]; ring

/-- One-sided (`ℕ`) representation of `killedExitDensityImage` for `t > 0`. -/
theorem killedExitDensityImage_eq_tsum_nat {t : ℝ} (ht : 0 < t) :
    killedExitDensityImage t =
      (2 / Real.sqrt (2 * Real.pi * t ^ 3)) * ∑' n : ℕ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
        Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) := by
  let f : ℤ → ℝ := fun n ↦ (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
    Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t))
  have hf0 : Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
      Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) := by
    refine (summable_odd_mul_exp_quad (c := 1 / (2 * t)) (by positivity)).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
    exact le_of_eq (by congr 2; ring)
  have hf_nat : Summable fun n : ℕ ↦ f (n : ℤ) := hf0.congr fun n ↦ by simp [f]
  have hf_eq : ∀ n : ℕ, f (-(n + 1 : ℤ)) = f (n : ℤ) := fun n ↦ by
    dsimp only [f]
    have h1 := neg_one_zpow_neg_succ_odd n
    have h2 : (2 * ((-(n + 1 : ℤ) : ℤ) : ℝ) + 1) ^ 2 = (2 * (n : ℝ) + 1) ^ 2 := by
      push_cast; ring
    rw [h1, h2, zpow_natCast, Int.cast_natCast]
  have hf_neg : Summable fun n : ℕ ↦ f (-(n + 1 : ℤ)) := hf_nat.congr fun n ↦ (hf_eq n).symm
  change (1 / Real.sqrt (2 * Real.pi * t ^ 3)) * (∑' n : ℤ, f n) = _
  rw [tsum_of_nat_of_neg_add_one hf_nat hf_neg, tsum_congr hf_eq]
  have hcast : (∑' n : ℕ, f (n : ℤ)) = ∑' n : ℕ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
      Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) :=
    tsum_congr fun n ↦ by simp [f]
  rw [hcast]; ring

/-- Spectral survival probability of `killedExitTime W 0` for `t > 0`:
$\mathbb{P}(H > t \mid Y_0 = 0) = \sum_{n=0}^\infty (-1)^n \frac{4}{(2n+1)\pi}
e^{-(2n+1)^2 \pi^2 t / 8}$. -/
theorem probReal_killedExitTime_gt_zero_eq_tsum
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | (t : WithTop ℝ≥0) < killedExitTime W 0 ω} =
      ∑' n : ℕ, (-1 : ℝ) ^ n * (4 / ((2 * (n : ℝ) + 1) * Real.pi)) *
        Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * (t : ℝ)) := by
  rw [probReal_killedExitTime_gt_eq_setIntegral hW hcont (by norm_num : (0 : ℝ) ∈ Icc (-1) 1) ht,
    setIntegral_two_mul_pY_zero_eq_tsum (NNReal.coe_pos.mpr ht)]

/-- Time derivative of the survival integral $\int_{-1}^1 2 p_Y(s; 0, y)\,dy$ at $t > 0$ equals
$-f_H(t)$. -/
theorem hasDerivAt_killedSurvival_zero {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ∫ y in Ioo (-1 : ℝ) 1, 2 * pY s 0 y)
      (-killedExitDensitySpectral t) t := by
  let g : ℕ → ℝ → ℝ := fun n s ↦ (-1 : ℝ) ^ n * (4 / ((2 * (n : ℝ) + 1) * Real.pi)) *
    Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * s)
  let g' : ℕ → ℝ → ℝ := fun n s ↦ -((-1 : ℝ) ^ n * ((2 * (n : ℝ) + 1) * Real.pi / 2) *
    Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * s))
  let u : ℕ → ℝ := fun n ↦ (Real.pi / 2) * ((2 * (n : ℝ) + 1) *
    Real.exp (-(Real.pi ^ 2 * (t / 2) / 8) * (2 * (n : ℝ) + 1) ^ 2))
  have hu : Summable u :=
    (summable_odd_mul_exp_quad (c := Real.pi ^ 2 * (t / 2) / 8) (by positivity)).mul_left _
  have hg_deriv : ∀ n : ℕ, ∀ s ∈ Ioi (t / 2), HasDerivAt (g n) (g' n s) s := fun n s _ ↦ by
    dsimp only [g, g']
    have hlin : HasDerivAt (fun r : ℝ ↦ -((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * r)
        (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8)) s := by
      simpa using (hasDerivAt_id s).const_mul (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8))
    refine (hlin.exp.const_mul ((-1 : ℝ) ^ n * (4 / ((2 * (n : ℝ) + 1) * Real.pi)))).congr_deriv ?_
    have hden : (2 * (n : ℝ) + 1) * Real.pi ≠ 0 := by positivity
    field_simp [hden]; ring
  have hg'_bd : ∀ n : ℕ, ∀ s ∈ Ioi (t / 2), ‖g' n s‖ ≤ u n := fun n s hs ↦ by
    have hs_le : t / 2 ≤ s := le_of_lt hs
    dsimp only [g', u]
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * s) ≤
        Real.exp (-(Real.pi ^ 2 * (t / 2) / 8) * (2 * (n : ℝ) + 1) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hc : 0 ≤ (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8 := by positivity
      nlinarith
    calc ((2 * (n : ℝ) + 1) * Real.pi / 2) *
          Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * s)
        ≤ ((2 * (n : ℝ) + 1) * Real.pi / 2) *
          Real.exp (-(Real.pi ^ 2 * (t / 2) / 8) * (2 * (n : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (Real.pi / 2) * ((2 * (n : ℝ) + 1) *
          Real.exp (-(Real.pi ^ 2 * (t / 2) / 8) * (2 * (n : ℝ) + 1) ^ 2)) := by ring
  have ht_mem : t ∈ Ioi (t / 2) := by simp; linarith
  have hg0 : Summable fun n : ℕ ↦ g n t := by
    refine ((summable_odd_mul_exp_quad (c := Real.pi ^ 2 * t / 8) (by positivity)).mul_left
      (4 / Real.pi)).of_norm_bounded fun n ↦ ?_
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
    have hge : 1 ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 4 / ((2 * (n : ℝ) + 1) * Real.pi) ≤ (4 / Real.pi) * (2 * (n : ℝ) + 1) := by
      have hsq : 1 ≤ (2 * (n : ℝ) + 1) ^ 2 := by nlinarith
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) Real.pi_pos]
      nlinarith [Real.pi_pos]
    calc (4 / ((2 * (n : ℝ) + 1) * Real.pi)) *
          Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t)
        ≤ ((4 / Real.pi) * (2 * (n : ℝ) + 1)) *
          Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (4 / Real.pi) * ((2 * (n : ℝ) + 1) *
          Real.exp (-(Real.pi ^ 2 * t / 8) * (2 * (n : ℝ) + 1) ^ 2)) := by
          rw [mul_assoc]; congr 2; congr 1; ring
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg_deriv hg'_bd
    ht_mem hg0 ht_mem
  have hsum_eq : (∑' n : ℕ, g' n t) = -killedExitDensitySpectral t := by
    dsimp only [g']
    rw [tsum_neg, killedExitDensitySpectral_apply, ← tsum_mul_left]
    congr 1
    exact tsum_congr fun n ↦ by ring
  rw [hsum_eq] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (by linarith : 0 < t)] with s hs
  exact setIntegral_two_mul_pY_zero_eq_tsum hs

/-- Negative derivative of the survival integral equals `killedExitDensitySpectral t` for `t > 0`.
-/
theorem neg_deriv_killedSurvival_zero_eq {t : ℝ} (ht : 0 < t) :
    -deriv (fun s : ℝ ↦ ∫ y in Ioo (-1 : ℝ) 1, 2 * pY s 0 y) t = killedExitDensitySpectral t := by
  rw [(hasDerivAt_killedSurvival_zero ht).deriv, neg_neg]

private lemma summable_pow_mul_exp_neg_lambda {t : ℝ} (ht : 0 < t) (p : ℕ) :
    Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ p) *
      Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) := by
  let c : ℝ := Real.pi ^ 2 * t / 16
  have hc : 0 < c := by dsimp [c]; positivity
  have hpoly : Tendsto (fun x : ℝ ↦ x ^ p * Real.exp (-c * x)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p
    have hcomp : Tendsto (fun x : ℝ ↦ c * x) atTop atTop := Tendsto.const_mul_atTop hc tendsto_id
    have h2 : Tendsto (fun x : ℝ ↦ (c ^ p)⁻¹ * ((c * x) ^ p * Real.exp (-(c * x))))
        atTop (𝓝 0) := by
      simpa using (h1.comp hcomp).const_mul (c ^ p)⁻¹
    refine h2.congr fun x ↦ ?_
    rw [mul_pow, mul_assoc (c ^ p), inv_mul_cancel_left₀ (pow_ne_zero p hc.ne'), ← neg_mul]
  rcases Filter.eventually_atTop.mp (hpoly.eventually (gt_mem_nhds one_pos)) with ⟨B, hB⟩
  have hr : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have htail : ∀ k : ℕ, ⌈B⌉₊ ≤ k →
      ((k + 1 : ℝ) ^ p) * Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) ≤
        Real.exp (-c) ^ k := fun k hk ↦ by
    have hkB : B ≤ (k + 1 : ℝ) :=
      (Nat.le_ceil B).trans ((Nat.cast_le.mpr hk).trans (by linarith))
    have hlt1 : (k + 1 : ℝ) ^ p * Real.exp (-c * (k + 1 : ℝ)) < 1 := hB (k + 1 : ℝ) hkB
    have hsq : c * (k + 1 : ℝ) + c * (k : ℝ) ≤ ((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t := by
      have hk2 : (k + 1 : ℝ) + (k : ℝ) ≤ 2 * (k + 1 : ℝ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hid : ((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t = c * (2 * (k + 1 : ℝ) ^ 2) := by
        dsimp [c]; ring
      rw [hid, ← mul_add]
      exact mul_le_mul_of_nonneg_left hk2 hc.le
    calc (k + 1 : ℝ) ^ p * Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)
        ≤ (k + 1 : ℝ) ^ p * Real.exp (-(c * (k + 1 : ℝ) + c * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = ((k + 1 : ℝ) ^ p * Real.exp (-c * (k + 1 : ℝ))) * Real.exp (-c * (k : ℝ)) := by
          rw [show -(c * (k + 1 : ℝ) + c * (k : ℝ)) = -c * (k + 1 : ℝ) + -c * (k : ℝ) by ring,
            Real.exp_add, mul_assoc]
      _ ≤ 1 * Real.exp (-c * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hlt1.le (Real.exp_pos _).le
      _ = Real.exp (-c) ^ k := by rw [one_mul, ← Real.exp_nat_mul]; congr 1; ring
  rw [← summable_nat_add_iff ⌈B⌉₊]
  exact ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).comp_injective
    (add_left_injective ⌈B⌉₊)).of_nonneg_of_le (fun _ ↦ by positivity)
    fun k ↦ htail (k + ⌈B⌉₊) (Nat.le_add_left _ _)

private lemma hasDerivAt_pY_space {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun u : ℝ ↦ pY t x u)
      ((1 / 2) * ∑' k : ℕ, ((k + 1 : ℝ) * Real.pi / 2) *
        Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
        Real.cos ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)) y := by
  let g : ℕ → ℝ → ℝ := fun k u ↦
    Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
      Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
      Real.sin ((k + 1 : ℝ) * Real.pi * (u + 1) / 2)
  let g' : ℕ → ℝ → ℝ := fun k u ↦
    ((k + 1 : ℝ) * Real.pi / 2) *
      Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
      Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
      Real.cos ((k + 1 : ℝ) * Real.pi * (u + 1) / 2)
  let b : ℕ → ℝ := fun k ↦ (Real.pi / 2) * (((k + 1 : ℝ) ^ 1) *
    Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t))
  have hb : Summable b := (summable_pow_mul_exp_neg_lambda ht 1).mul_left (Real.pi / 2)
  have hg : ∀ k : ℕ, ∀ u : ℝ, HasDerivAt (g k) (g' k u) u := fun k u ↦ by
    have hlin : HasDerivAt (fun v : ℝ ↦ (k + 1 : ℝ) * Real.pi * (v + 1) / 2)
        ((k + 1 : ℝ) * Real.pi / 2) u := by
      have h1 := ((hasDerivAt_id u).add_const (1 : ℝ)).const_mul ((k + 1 : ℝ) * Real.pi)
      simpa [mul_div_assoc] using h1.div_const 2
    refine (hlin.sin.const_mul (Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
      Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2))).congr_deriv ?_
    dsimp only [g']; ring
  have hg' : ∀ k : ℕ, ∀ u : ℝ, ‖g' k u‖ ≤ b k := fun k u ↦ by
    dsimp only [g', b]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity),
      abs_of_pos (Real.exp_pos _), pow_one]
    calc ((k + 1 : ℝ) * Real.pi / 2) * Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
          |Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2)| *
          |Real.cos ((k + 1 : ℝ) * Real.pi * (u + 1) / 2)|
        ≤ ((k + 1 : ℝ) * Real.pi / 2) * Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
          1 * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
      _ = (Real.pi / 2) * ((k + 1 : ℝ) *
          Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)) := by ring
  have hd := (hasDerivAt_tsum hb hg hg' (summable_spectral_KBM_term x y ht) y).const_mul (1 / 2 : ℝ)
  have hfun : (fun u : ℝ ↦ pY t x u) = fun u : ℝ ↦ (1 / 2 : ℝ) * ∑' k : ℕ, g k u :=
    funext fun u ↦ spectral_rep_KBM x u ht
  rwa [hfun]

/-- Heat partial differential equation for the killed Brownian transition density `pY`: for all
$t > 0$ and $x, y \in \mathbb{R}$,
$\frac{\partial}{\partial t} p_Y(t; x, y) = \frac{1}{2} \frac{\partial^2}{\partial y^2}
p_Y(t; x, y)$. -/
theorem deriv_pY_time_eq_half_iteratedDeriv_two_space {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    deriv (fun s : ℝ ↦ pY s x y) t = (1 / 2) * deriv (deriv (fun u : ℝ ↦ pY t x u)) y := by
  let h : ℕ → ℝ → ℝ := fun k s ↦
    Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * s) *
      Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
      Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)
  let h' : ℕ → ℝ → ℝ := fun k s ↦
    -((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) *
      Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * s) *
      Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
      Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)
  let bt : ℕ → ℝ := fun k ↦ (Real.pi ^ 2 / 8) * (((k + 1 : ℝ) ^ 2) *
    Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * (t / 2)))
  have hbt : Summable bt :=
    (summable_pow_mul_exp_neg_lambda (half_pos ht) 2).mul_left (Real.pi ^ 2 / 8)
  have hh_deriv : ∀ k : ℕ, ∀ s ∈ Ioi (t / 2), HasDerivAt (h k) (h' k s) s := fun k s _ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * r)
        (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) s := by
      simpa using (hasDerivAt_id s).const_mul (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8))
    refine ((hlin.exp.mul_const (Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2))).mul_const
      (Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2))).congr_deriv ?_
    dsimp only [h']; ring
  have hh'_bd : ∀ k : ℕ, ∀ s ∈ Ioi (t / 2), ‖h' k s‖ ≤ bt k := fun k s hs ↦ by
    have hs_le : t / 2 ≤ s := le_of_lt hs
    dsimp only [h', bt]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity),
      abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * s) ≤
        Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * (t / 2)) :=
      Real.exp_le_exp.mpr (by
        have hc : 0 ≤ (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8 := by positivity
        nlinarith)
    calc ((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) *
          Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * s) *
          |Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2)| *
          |Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)|
        ≤ ((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) *
          Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * (t / 2)) * 1 * 1 := by
          gcongr <;> exact Real.abs_sin_le_one _
      _ = (Real.pi ^ 2 / 8) * ((k + 1 : ℝ) ^ 2 *
          Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * (t / 2))) := by ring
  have ht_mem : t ∈ Ioi (t / 2) := by simp; linarith
  have hdt0 := (hasDerivAt_tsum_of_isPreconnected hbt isOpen_Ioi isPreconnected_Ioi
    hh_deriv hh'_bd ht_mem (summable_spectral_KBM_term x y ht) ht_mem).const_mul (1 / 2 : ℝ)
  have hdt : HasDerivAt (fun s : ℝ ↦ pY s x y) ((1 / 2 : ℝ) * ∑' k : ℕ, h' k t) t := by
    refine hdt0.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact spectral_rep_KBM x y hs
  let q : ℕ → ℝ → ℝ := fun k u ↦
    ((k + 1 : ℝ) * Real.pi / 2) *
      Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
      Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
      Real.cos ((k + 1 : ℝ) * Real.pi * (u + 1) / 2)
  let q' : ℕ → ℝ → ℝ := fun k u ↦
    -((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 4) *
      Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
      Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
      Real.sin ((k + 1 : ℝ) * Real.pi * (u + 1) / 2)
  let by2 : ℕ → ℝ := fun k ↦ (Real.pi ^ 2 / 4) * (((k + 1 : ℝ) ^ 2) *
    Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t))
  have hby2 : Summable by2 :=
    (summable_pow_mul_exp_neg_lambda ht 2).mul_left (Real.pi ^ 2 / 4)
  have hq : ∀ k : ℕ, ∀ u : ℝ, HasDerivAt (q k) (q' k u) u := fun k u ↦ by
    have hlin : HasDerivAt (fun v : ℝ ↦ (k + 1 : ℝ) * Real.pi * (v + 1) / 2)
        ((k + 1 : ℝ) * Real.pi / 2) u := by
      have h1 := ((hasDerivAt_id u).add_const (1 : ℝ)).const_mul ((k + 1 : ℝ) * Real.pi)
      simpa [mul_div_assoc] using h1.div_const 2
    refine (hlin.cos.const_mul (((k + 1 : ℝ) * Real.pi / 2) *
      Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
      Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2))).congr_deriv ?_
    dsimp only [q']; ring
  have hq' : ∀ k : ℕ, ∀ u : ℝ, ‖q' k u‖ ≤ by2 k := fun k u ↦ by
    dsimp only [q', by2]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity),
      abs_of_pos (Real.exp_pos _)]
    calc ((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 4) *
          Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
          |Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2)| *
          |Real.sin ((k + 1 : ℝ) * Real.pi * (u + 1) / 2)|
        ≤ ((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 4) *
          Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) * 1 * 1 := by
          gcongr <;> exact Real.abs_sin_le_one _
      _ = (Real.pi ^ 2 / 4) * ((k + 1 : ℝ) ^ 2 *
          Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)) := by ring
  have hq0 : Summable fun k : ℕ ↦ q k y := by
    refine ((summable_pow_mul_exp_neg_lambda ht 1).mul_left (Real.pi / 2)).of_norm_bounded
      fun k ↦ ?_
    dsimp only [q]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity),
      abs_of_pos (Real.exp_pos _), pow_one]
    calc ((k + 1 : ℝ) * Real.pi / 2) * Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
          |Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2)| *
          |Real.cos ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)|
        ≤ ((k + 1 : ℝ) * Real.pi / 2) * Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
          1 * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
      _ = (Real.pi / 2) * ((k + 1 : ℝ) *
          Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)) := by ring
  have hd2_raw := (hasDerivAt_tsum hby2 hq hq' hq0 y).const_mul (1 / 2 : ℝ)
  have hderiv1_eq : deriv (fun u : ℝ ↦ pY t x u) = fun u : ℝ ↦ (1 / 2 : ℝ) * ∑' k : ℕ, q k u :=
    funext fun u ↦ (hasDerivAt_pY_space ht x u).deriv
  rw [hdt.deriv, hderiv1_eq, hd2_raw.deriv]
  have hrel : (∑' k : ℕ, q' k y) = 2 * ∑' k : ℕ, h' k t := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by dsimp only [q', h']; ring
  rw [hrel]; ring

private lemma tsum_even_odd_nat {f : ℕ → ℝ} (hf : Summable f) :
    ∑' k : ℕ, f k = (∑' n : ℕ, f (2 * n)) + ∑' n : ℕ, f (2 * n + 1) := by
  have he : Summable fun n : ℕ ↦ f (2 * n) :=
    hf.comp_injective (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))
  have ho : Summable fun n : ℕ ↦ f (2 * n + 1) :=
    hf.comp_injective ((add_left_injective 1).comp
      (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0)))
  exact (he.hasSum.even_add_odd ho.hasSum).tsum_eq

/-- Boundary-flux formula for the first-exit density $f_H(t)$ at $t > 0$:
$f_H(t) = -\frac{\partial}{\partial y} p_Y(t; 0, 1) + \frac{\partial}{\partial y} p_Y(t; 0, -1)$. -/
theorem killedExitDensitySpectral_eq_boundary_flux {t : ℝ} (ht : 0 < t) :
    killedExitDensitySpectral t =
      -deriv (fun y : ℝ ↦ pY t 0 y) 1 + deriv (fun y : ℝ ↦ pY t 0 y) (-1) := by
  rw [(hasDerivAt_pY_space ht 0 1).deriv, (hasDerivAt_pY_space ht 0 (-1)).deriv]
  let c : ℕ → ℝ := fun k ↦
    ((k + 1 : ℝ) * Real.pi / 2) * Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
      Real.sin ((k + 1 : ℝ) * Real.pi * (0 + 1) / 2)
  have hc_sum : Summable c := by
    refine ((summable_pow_mul_exp_neg_lambda ht 1).mul_left (Real.pi / 2)).of_norm_bounded
      fun k ↦ ?_
    dsimp only [c]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity),
      abs_of_pos (Real.exp_pos _), pow_one]
    calc ((k + 1 : ℝ) * Real.pi / 2) * Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
          |Real.sin ((k + 1 : ℝ) * Real.pi * (0 + 1) / 2)|
        ≤ ((k + 1 : ℝ) * Real.pi / 2) *
          Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) * 1 := by
          gcongr; exact Real.abs_sin_le_one _
      _ = (Real.pi / 2) * ((k + 1 : ℝ) *
          Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)) := by ring
  have hs1 : Summable fun k : ℕ ↦ c k * Real.cos ((k + 1 : ℝ) * Real.pi * (1 + 1) / 2) :=
    hc_sum.norm.of_norm_bounded fun k ↦ by
      rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
      exact mul_le_of_le_one_right (norm_nonneg (c k)) (Real.abs_cos_le_one _)
  have hs2 : Summable fun k : ℕ ↦ c k * Real.cos ((k + 1 : ℝ) * Real.pi * (-1 + 1) / 2) :=
    hc_sum.norm.of_norm_bounded fun k ↦ by
      rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
      exact mul_le_of_le_one_right (norm_nonneg (c k)) (Real.abs_cos_le_one _)
  change killedExitDensitySpectral t =
    -(1 / 2 * ∑' k : ℕ, c k * Real.cos ((k + 1 : ℝ) * Real.pi * (1 + 1) / 2)) +
      1 / 2 * ∑' k : ℕ, c k * Real.cos ((k + 1 : ℝ) * Real.pi * (-1 + 1) / 2)
  have hcomb : -(1 / 2 * ∑' k : ℕ, c k * Real.cos ((k + 1 : ℝ) * Real.pi * (1 + 1) / 2)) +
      1 / 2 * ∑' k : ℕ, c k * Real.cos ((k + 1 : ℝ) * Real.pi * (-1 + 1) / 2) =
      (1 / 2) * ∑' k : ℕ, (c k * Real.cos ((k + 1 : ℝ) * Real.pi * (-1 + 1) / 2) -
        c k * Real.cos ((k + 1 : ℝ) * Real.pi * (1 + 1) / 2)) := by
    rw [hs2.tsum_sub hs1]; ring
  rw [hcomb, tsum_even_odd_nat (hs2.sub hs1)]
  have hodd0 : (∑' n : ℕ, (c (2 * n + 1) *
        Real.cos (((2 * n + 1 : ℕ) + 1 : ℝ) * Real.pi * (-1 + 1) / 2) -
      c (2 * n + 1) * Real.cos (((2 * n + 1 : ℕ) + 1 : ℝ) * Real.pi * (1 + 1) / 2))) = 0 := by
    refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    have hc0 : c (2 * n + 1) = 0 := by
      dsimp only [c]
      have hsin : Real.sin (((2 * n + 1 : ℕ) + 1 : ℝ) * Real.pi * (0 + 1) / 2) = 0 := by
        rw [show ((2 * n + 1 : ℕ) + 1 : ℝ) * Real.pi * (0 + 1) / 2 =
            ((n + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
          Real.sin_nat_mul_pi]
      rw [hsin, mul_zero]
    simp [hc0]
  rw [hodd0, add_zero, killedExitDensitySpectral_apply]
  have heven : (∑' n : ℕ, (c (2 * n) *
        Real.cos (((2 * n : ℕ) + 1 : ℝ) * Real.pi * (-1 + 1) / 2) -
      c (2 * n) * Real.cos (((2 * n : ℕ) + 1 : ℝ) * Real.pi * (1 + 1) / 2))) =
      Real.pi * ∑' n : ℕ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
        Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [c]
    have hcos_m1 : Real.cos (((2 * n : ℕ) + 1 : ℝ) * Real.pi * (-1 + 1) / 2) = 1 := by simp
    have hcos_p1 : Real.cos (((2 * n : ℕ) + 1 : ℝ) * Real.pi * (1 + 1) / 2) = -1 := by
      rw [show ((2 * n : ℕ) + 1 : ℝ) * Real.pi * (1 + 1) / 2 =
          ((2 * n + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.cos_nat_mul_pi, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    have hsin0 : Real.sin (((2 * n : ℕ) + 1 : ℝ) * Real.pi * (0 + 1) / 2) = (-1 : ℝ) ^ n := by
      rw [show ((2 * n : ℕ) + 1 : ℝ) * Real.pi * (0 + 1) / 2 =
          (n : ℝ) * Real.pi + Real.pi / 2 by push_cast; ring,
        Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero, zero_add,
        Real.cos_nat_mul_pi]
    rw [hcos_m1, hcos_p1, hsin0]
    push_cast; ring
  rw [heven]; ring

private lemma hasDerivAt_first_modular_lhs {s : ℝ} (hs : 0 < s) :
    HasDerivAt
      (fun z : ℝ ↦ Real.sqrt s *
        ∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * s * ((n : ℝ) + 1 / 2) ^ 2) *
          Real.sin ((2 * (n : ℝ) + 1) * z))
      (Real.sqrt s *
        ∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * s * ((n : ℝ) + 1 / 2) ^ 2) *
          (2 * (n : ℝ) + 1)) 0 := by
  let A : ℕ → ℝ → ℝ := fun n z ↦
    (-1 : ℝ) ^ n * Real.exp (-Real.pi * s * ((n : ℝ) + 1 / 2) ^ 2) *
      Real.sin ((2 * (n : ℝ) + 1) * z)
  let A' : ℕ → ℝ → ℝ := fun n z ↦
    (-1 : ℝ) ^ n * Real.exp (-Real.pi * s * ((n : ℝ) + 1 / 2) ^ 2) *
      ((2 * (n : ℝ) + 1) * Real.cos ((2 * (n : ℝ) + 1) * z))
  let uA : ℕ → ℝ := fun n ↦
    (2 * (n : ℝ) + 1) * Real.exp (-(Real.pi * s / 4) * (2 * (n : ℝ) + 1) ^ 2)
  have huA : Summable uA := summable_odd_mul_exp_quad (by positivity)
  have hA_d : ∀ n : ℕ, ∀ z : ℝ, HasDerivAt (A n) (A' n z) z := fun n z ↦ by
    have hlin : HasDerivAt (fun w : ℝ ↦ (2 * (n : ℝ) + 1) * w) (2 * (n : ℝ) + 1) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * (n : ℝ) + 1)
    refine (hlin.sin.const_mul
      ((-1 : ℝ) ^ n * Real.exp (-Real.pi * s * ((n : ℝ) + 1 / 2) ^ 2))).congr_deriv ?_
    dsimp only [A']; ring
  have hA_bd : ∀ n : ℕ, ∀ z : ℝ, ‖A' n z‖ ≤ uA n := fun n z ↦ by
    dsimp only [A', uA]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity)]
    have hexp_eq : -Real.pi * s * ((n : ℝ) + 1 / 2) ^ 2 =
        -(Real.pi * s / 4) * (2 * (n : ℝ) + 1) ^ 2 := by ring
    rw [hexp_eq]
    calc Real.exp (-(Real.pi * s / 4) * (2 * (n : ℝ) + 1) ^ 2) *
          ((2 * (n : ℝ) + 1) * |Real.cos ((2 * (n : ℝ) + 1) * z)|)
        ≤ Real.exp (-(Real.pi * s / 4) * (2 * (n : ℝ) + 1) ^ 2) *
          ((2 * (n : ℝ) + 1) * 1) := by gcongr; exact Real.abs_cos_le_one _
      _ = (2 * (n : ℝ) + 1) * Real.exp (-(Real.pi * s / 4) * (2 * (n : ℝ) + 1) ^ 2) := by ring
  have hA0 : Summable fun n : ℕ ↦ A n 0 :=
    summable_zero.congr fun n ↦ by dsimp only [A]; rw [mul_zero, Real.sin_zero, mul_zero]
  refine ((hasDerivAt_tsum huA hA_d hA_bd hA0 0).const_mul (Real.sqrt s)).congr_deriv ?_
  congr 1
  exact tsum_congr fun n ↦ by dsimp only [A']; rw [mul_zero, Real.cos_zero, mul_one]

private lemma first_modular_rhs_bound {s : ℝ} (hs : 0 < s) (n : ℕ) {z : ℝ}
    (hz : z ∈ Ioo (-(Real.pi / 8)) (Real.pi / 8)) :
    ‖(-1 : ℝ) ^ n * Real.exp (-Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2) *
      (((2 * (n : ℝ) + 1) / s) * Real.cosh ((2 * (n : ℝ) + 1) * z / s))‖ ≤
    (1 / s) * ((2 * (n : ℝ) + 1) *
      Real.exp (-(Real.pi / (8 * s)) * (2 * (n : ℝ) + 1) ^ 2)) := by
  have hzr : |z| ≤ Real.pi / 8 := (abs_lt.mpr hz).le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity), abs_of_pos (Real.cosh_pos _)]
  have hcosh_le : Real.cosh ((2 * (n : ℝ) + 1) * z / s) ≤
      Real.exp ((2 * (n : ℝ) + 1) * (Real.pi / 8) / s) := by
    have h1 : |(2 * (n : ℝ) + 1) * z / s| ≤ (2 * (n : ℝ) + 1) * (Real.pi / 8) / s := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity), abs_of_pos hs]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hzr (by positivity)) hs.le
    rw [Real.cosh_eq]
    have he1 : Real.exp ((2 * (n : ℝ) + 1) * z / s) ≤
        Real.exp ((2 * (n : ℝ) + 1) * (Real.pi / 8) / s) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans h1)
    have he2 : Real.exp (-((2 * (n : ℝ) + 1) * z / s)) ≤
        Real.exp ((2 * (n : ℝ) + 1) * (Real.pi / 8) / s) :=
      Real.exp_le_exp.mpr ((neg_le_abs _).trans h1)
    linarith
  have hstep1 : Real.exp (-Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2) *
        (((2 * (n : ℝ) + 1) / s) * Real.cosh ((2 * (n : ℝ) + 1) * z / s)) ≤
      Real.exp (-Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2) *
        (((2 * (n : ℝ) + 1) / s) * Real.exp ((2 * (n : ℝ) + 1) * (Real.pi / 8) / s)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hcosh_le (by positivity)) (Real.exp_pos _).le
  have hexp_le : -Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2 +
        (2 * (n : ℝ) + 1) * (Real.pi / 8) / s ≤
      -(Real.pi / (8 * s)) * (2 * (n : ℝ) + 1) ^ 2 := by
    have hsq : (2 * (n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 1) ^ 2 ≤ -(2 * (n : ℝ) + 1) ^ 2 := by
      have h0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 : 1 ≤ 2 * (n : ℝ) + 1 := by linarith
      have h2 : 2 * (n : ℝ) + 1 ≤ (2 * (n : ℝ) + 1) ^ 2 := by
        simpa only [sq, one_mul] using mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith
    have hid : -Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2 +
        (2 * (n : ℝ) + 1) * (Real.pi / 8) / s =
        (Real.pi / (8 * s)) * ((2 * (n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 1) ^ 2) := by
      field_simp [hs.ne']; ring
    rw [hid, show -(Real.pi / (8 * s)) * (2 * (n : ℝ) + 1) ^ 2 =
      (Real.pi / (8 * s)) * (-(2 * (n : ℝ) + 1) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  refine hstep1.trans ?_
  calc Real.exp (-Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2) *
        (((2 * (n : ℝ) + 1) / s) * Real.exp ((2 * (n : ℝ) + 1) * (Real.pi / 8) / s))
      = (1 / s) * ((2 * (n : ℝ) + 1) *
          Real.exp (-Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2 +
            (2 * (n : ℝ) + 1) * (Real.pi / 8) / s)) := by
          rw [mul_left_comm, ← Real.exp_add]; ring
    _ ≤ (1 / s) * ((2 * (n : ℝ) + 1) *
          Real.exp (-(Real.pi / (8 * s)) * (2 * (n : ℝ) + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))
          (by positivity)

private lemma hasDerivAt_first_modular_rhs_tsum {s : ℝ} (hs : 0 < s) :
    HasDerivAt
      (fun z : ℝ ↦
        ∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2) *
          Real.sinh ((2 * (n : ℝ) + 1) * z / s))
      ((1 / s) *
        ∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2) *
          (2 * (n : ℝ) + 1)) 0 := by
  have hr_pos : 0 < Real.pi / 8 := by positivity
  have h0_mem : (0 : ℝ) ∈ Ioo (-(Real.pi / 8)) (Real.pi / 8) := ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
  have huB : Summable fun n : ℕ ↦ (1 / s) * ((2 * (n : ℝ) + 1) *
      Real.exp (-(Real.pi / (8 * s)) * (2 * (n : ℝ) + 1) ^ 2)) :=
    (summable_odd_mul_exp_quad (by positivity)).mul_left (1 / s)
  have hB_d : ∀ n : ℕ, ∀ z ∈ Ioo (-(Real.pi / 8)) (Real.pi / 8),
      HasDerivAt
        (fun w : ℝ ↦ (-1 : ℝ) ^ n * Real.exp (-Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2) *
          Real.sinh ((2 * (n : ℝ) + 1) * w / s))
        ((-1 : ℝ) ^ n * Real.exp (-Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2) *
          (((2 * (n : ℝ) + 1) / s) * Real.cosh ((2 * (n : ℝ) + 1) * z / s))) z := fun n z _ ↦ by
    have hlin : HasDerivAt (fun w : ℝ ↦ (2 * (n : ℝ) + 1) * w / s) ((2 * (n : ℝ) + 1) / s) z := by
      refine (((hasDerivAt_id z).const_mul (2 * (n : ℝ) + 1)).div_const s).congr_deriv ?_
      ring
    exact (hlin.sinh.const_mul
      ((-1 : ℝ) ^ n * Real.exp (-Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2))).congr_deriv (by ring)
  have hB0 : Summable fun n : ℕ ↦
      (-1 : ℝ) ^ n * Real.exp (-Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2) *
        Real.sinh ((2 * (n : ℝ) + 1) * (0 : ℝ) / s) :=
    summable_zero.congr fun n ↦ by rw [mul_zero, zero_div, Real.sinh_zero, mul_zero]
  refine (hasDerivAt_tsum_of_isPreconnected huB isOpen_Ioo isPreconnected_Ioo hB_d
    (fun n _ hz ↦ first_modular_rhs_bound hs n hz) h0_mem hB0 h0_mem).congr_deriv ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [mul_zero, zero_div, Real.cosh_zero, mul_one]; ring

private lemma hasDerivAt_first_modular_rhs {s : ℝ} (hs : 0 < s) :
    HasDerivAt
      (fun z : ℝ ↦ Real.exp (-z ^ 2 / (Real.pi * s)) *
        ∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2) *
          Real.sinh ((2 * (n : ℝ) + 1) * z / s))
      ((1 / s) *
        ∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2) *
          (2 * (n : ℝ) + 1)) 0 := by
  have hd_gauss : HasDerivAt (fun z : ℝ ↦ Real.exp (-z ^ 2 / (Real.pi * s))) 0 0 := by
    have hsq : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / (Real.pi * s)) 0 0 :=
      (((hasDerivAt_pow 2 (0 : ℝ)).neg).div_const (Real.pi * s)).congr_deriv (by norm_num)
    exact (HasDerivAt.exp hsq).congr_deriv (by norm_num)
  have hB_at_0 :
      (∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2) *
        Real.sinh ((2 * (n : ℝ) + 1) * (0 : ℝ) / s)) = 0 :=
    (tsum_congr fun n ↦ by rw [mul_zero, zero_div, Real.sinh_zero, mul_zero]).trans tsum_zero
  exact ((hd_gauss.mul (hasDerivAt_first_modular_rhs_tsum hs)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by rw [hB_at_0, mul_zero, zero_add, show -0 ^ 2 / (Real.pi * s) = 0 by ring, Real.exp_zero,
      one_mul])

/-- Equality of the spectral and image-charge series for $f_H(t)$ for all $t > 0$. -/
theorem killedExitDensitySpectral_eq_image {t : ℝ} (ht : 0 < t) :
    killedExitDensitySpectral t = killedExitDensityImage t := by
  set s : ℝ := Real.pi * t / 2
  have hs : 0 < s := by positivity
  have heq0 := ((hasDerivAt_first_modular_lhs hs).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (first_modular_identity z hs).symm)).unique
    (hasDerivAt_first_modular_rhs hs)
  have hlhs_simp :
      Real.sqrt s *
          (∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * s * ((n : ℝ) + 1 / 2) ^ 2) *
            (2 * (n : ℝ) + 1)) =
        (2 * Real.sqrt s / Real.pi) * killedExitDensitySpectral t := by
    rw [killedExitDensitySpectral_apply, ← mul_assoc,
      show (2 * Real.sqrt s / Real.pi) * (Real.pi / 2) = Real.sqrt s by
        field_simp [Real.pi_ne_zero]]
    congr 1
    refine tsum_congr fun n ↦ ?_
    have hexp : -Real.pi * s * ((n : ℝ) + 1 / 2) ^ 2 =
        -((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t := by dsimp only [s]; ring
    rw [hexp]; ring
  have hrhs_simp :
      (1 / s) *
          (∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2) *
            (2 * (n : ℝ) + 1)) =
        (2 * Real.sqrt s / Real.pi) * killedExitDensityImage t := by
    rw [killedExitDensityImage_eq_tsum_nat ht, ← mul_assoc]
    have hpref : (2 * Real.sqrt s / Real.pi) * (2 / Real.sqrt (2 * Real.pi * t ^ 3)) = 1 / s := by
      dsimp only [s]
      have hsq1 : Real.sqrt (Real.pi * t / 2) = Real.sqrt (2 * Real.pi * t) / 2 := by
        rw [show Real.pi * t / 2 = (2 * Real.pi * t) / 2 ^ 2 by ring,
          Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
      have hsq2 : Real.sqrt (2 * Real.pi * t ^ 3) = t * Real.sqrt (2 * Real.pi * t) := by
        rw [show 2 * Real.pi * t ^ 3 = t ^ 2 * (2 * Real.pi * t) by ring,
          Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
      rw [hsq1, hsq2]
      have hrt : Real.sqrt (2 * Real.pi * t) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      field_simp [Real.pi_ne_zero, ht.ne', hrt]
    rw [hpref]
    congr 1
    refine tsum_congr fun n ↦ ?_
    have hexp : -Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2 =
        -(2 * (n : ℝ) + 1) ^ 2 / (2 * t) := by
      dsimp only [s]; field_simp [Real.pi_ne_zero, ht.ne']
    rw [hexp]; ring
  rw [hlhs_simp, hrhs_simp] at heq0
  exact mul_left_cancel₀ (by positivity) heq0

/-- Bilateral modular identity for the killed Brownian exit-time density for all $t > 0$:
$\frac{\pi}{4}\sum_{n \in \mathbb{Z}} (-1)^n (2n+1) e^{-(2n+1)^2 \pi^2 t / 8} =
\frac{1}{\sqrt{2\pi t^3}} \sum_{n \in \mathbb{Z}} (-1)^n (2n+1) e^{-(2n+1)^2 / (2t)}$. -/
theorem theorem_prop51_mod4 {t : ℝ} (ht : 0 < t) :
    (Real.pi / 4) * (∑' n : ℤ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
        Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t)) =
      (1 / Real.sqrt (2 * Real.pi * t ^ 3)) *
        ∑' n : ℤ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
          Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) := by
  rw [← killedExitDensitySpectral_eq_tsum_int ht, ← killedExitDensityImage_apply]
  exact killedExitDensitySpectral_eq_image ht

/-- Explicit series evaluation of $\theta_1'(0 \mid i s)$ for $s > 0$:
$\theta_1'(0 \mid i s) = 2 \sum_{n=0}^\infty (-1)^n (2n+1) e^{-\pi s (n + 1/2)^2}$. -/
theorem theta1DerivTau_zero_I_mul {s : ℝ} (hs : 0 < s) :
    theta1DerivTau 0 (Complex.I * (s : ℂ)) =
      2 * ∑' n : ℕ, (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) *
        Complex.exp (-(Real.pi : ℂ) * s * ((n : ℂ) + 1 / 2) ^ 2) := by
  have hexp_q : Complex.exp (Real.pi * Complex.I * (Complex.I * (s : ℂ))) =
      (Real.exp (-Real.pi * s) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast
    rw [show (Real.pi : ℂ) * Complex.I * (Complex.I * (s : ℂ)) =
        (Real.pi : ℂ) * (Complex.I * Complex.I) * (s : ℂ) by ring, Complex.I_mul_I]
    ring
  have hq : ‖(Real.exp (-Real.pi * s) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  let g : ℕ → ℂ → ℂ := fun n w ↦
    (-1 : ℂ) ^ n * Complex.exp (-(Real.pi : ℂ) * s * ((n : ℂ) + 1 / 2) ^ 2) *
      Complex.sin ((2 * (n : ℂ) + 1) * w)
  let g' : ℕ → ℂ → ℂ := fun n w ↦
    (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) *
      Complex.exp (-(Real.pi : ℂ) * s * ((n : ℂ) + 1 / 2) ^ 2) *
      Complex.cos ((2 * (n : ℂ) + 1) * w)
  have htheta : ∀ w : ℂ, theta1Tau w (Complex.I * (s : ℂ)) = 2 * ∑' n : ℕ, g n w := fun w ↦ by
    rw [theta1Tau_eq_theta1 w (by simp) (by simp), hexp_q, theta1_eq_two_tsum_sin w hq]
    congr 1
    refine tsum_congr fun n ↦ ?_
    dsimp only [g]
    have hpow : ((Real.exp (-Real.pi * s) : ℂ)) ^ (((n : ℂ) + 1 / 2) ^ 2) =
        Complex.exp (-(Real.pi : ℂ) * s * ((n : ℂ) + 1 / 2) ^ 2) := by
      have hp : 0 < Real.exp (-Real.pi * s) := Real.exp_pos _
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
        ← Complex.ofReal_log hp.le, Real.log_exp]
      congr 1; push_cast; ring
    rw [hpow]; push_cast; ring_nf
  let r : ℝ := min 1 (Real.pi * s / 8)
  have hr : 0 < r := lt_min one_pos (by positivity)
  let u : ℕ → ℝ := fun n ↦ (2 * (n : ℝ) + 1) *
    Real.exp (-(Real.pi * s / 8) * (2 * (n : ℝ) + 1) ^ 2)
  have hu : Summable u := summable_odd_mul_exp_quad (by positivity)
  have hg_d : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r, HasDerivAt (g n) (g' n w) w := fun n w _ ↦ by
    have hlin : HasDerivAt (fun z : ℂ ↦ (2 * (n : ℂ) + 1) * z) (2 * (n : ℂ) + 1) w := by
      simpa using (hasDerivAt_id w).const_mul (2 * (n : ℂ) + 1)
    refine (hlin.csin.const_mul
      ((-1 : ℂ) ^ n * Complex.exp (-(Real.pi : ℂ) * s * ((n : ℂ) + 1 / 2) ^ 2))).congr_deriv ?_
    dsimp only [g']; ring
  have hg_bd : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r, ‖g' n w‖ ≤ u n := fun n w hw ↦ by
    have hwr : ‖w‖ ≤ Real.pi * s / 8 := by
      have h1 : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
      exact h1.le.trans (min_le_right _ _)
    dsimp only [g', u]
    have hnorm_odd : ‖(2 * (n : ℂ) + 1)‖ = 2 * (n : ℝ) + 1 := by
      have : (2 * (n : ℂ) + 1) = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnorm_exp : ‖Complex.exp (-(Real.pi : ℂ) * s * ((n : ℂ) + 1 / 2) ^ 2)‖ =
        Real.exp (-Real.pi * s * ((n : ℝ) + 1 / 2) ^ 2) := by
      have : -(Real.pi : ℂ) * s * ((n : ℂ) + 1 / 2) ^ 2 =
          ((-Real.pi * s * ((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal]
    have hcos_bd : ‖Complex.cos ((2 * (n : ℂ) + 1) * w)‖ ≤
        Real.exp ((2 * (n : ℝ) + 1) * (Real.pi * s / 8)) := by
      rw [Complex.cos, norm_div, Complex.norm_ofNat]
      refine (div_le_iff₀ two_pos).mpr ((norm_add_le _ _).trans ?_)
      have hn1 : ‖Complex.exp (((2 * (n : ℂ) + 1) * w) * Complex.I)‖ ≤
          Real.exp ((2 * (n : ℝ) + 1) * (Real.pi * s / 8)) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
        rw [norm_mul, Complex.norm_I, mul_one, norm_mul, hnorm_odd]
        exact mul_le_mul_of_nonneg_left hwr (by positivity)
      have hn2 : ‖Complex.exp (-((2 * (n : ℂ) + 1) * w) * Complex.I)‖ ≤
          Real.exp ((2 * (n : ℝ) + 1) * (Real.pi * s / 8)) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
        rw [norm_mul, Complex.norm_I, mul_one, norm_neg, norm_mul, hnorm_odd]
        exact mul_le_mul_of_nonneg_left hwr (by positivity)
      linarith
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      hnorm_odd, hnorm_exp]
    calc (2 * (n : ℝ) + 1) * Real.exp (-Real.pi * s * ((n : ℝ) + 1 / 2) ^ 2) *
          ‖Complex.cos ((2 * (n : ℂ) + 1) * w)‖
        ≤ (2 * (n : ℝ) + 1) * Real.exp (-Real.pi * s * ((n : ℝ) + 1 / 2) ^ 2) *
          Real.exp ((2 * (n : ℝ) + 1) * (Real.pi * s / 8)) := by gcongr
      _ = (2 * (n : ℝ) + 1) * (Real.exp (-Real.pi * s * ((n : ℝ) + 1 / 2) ^ 2 +
          (2 * (n : ℝ) + 1) * (Real.pi * s / 8))) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ (2 * (n : ℝ) + 1) * Real.exp (-(Real.pi * s / 8) * (2 * (n : ℝ) + 1) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hsq : 2 * (n : ℝ) + 1 ≤ (2 * (n : ℝ) + 1) ^ 2 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have hps : 0 < Real.pi * s / 8 := by positivity
          have hid : -Real.pi * s * ((n : ℝ) + 1 / 2) ^ 2 +
              (2 * (n : ℝ) + 1) * (Real.pi * s / 8) =
              (Real.pi * s / 8) * ((2 * (n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 1) ^ 2) := by ring
          rw [hid]
          nlinarith
  have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have hg0 : Summable fun n : ℕ ↦ g n 0 := by
    have : (fun n : ℕ ↦ g n 0) = fun _ ↦ 0 := by ext n; simp [g]
    rw [this]; exact summable_zero
  have hd := (hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hg_d hg_bd h0_ball hg0 h0_ball).const_mul (2 : ℂ)
  rw [theta1DerivTau_apply, funext htheta, hd.deriv]
  congr 1
  refine tsum_congr fun n ↦ ?_
  dsimp only [g']
  rw [mul_zero, Complex.cos_zero, mul_one]

/-- Non-summability of the spectral exit-density series at $t = 0$, witnessing sharpness of the
domain guard $0 < t$ in `theorem_prop51_mod4`. -/
theorem not_summable_mod4_lhs_zero :
    ¬ Summable fun n : ℤ ↦ (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
      Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * 0) := by
  intro hs
  have hnat : Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) := by
    refine (hs.comp_injective Nat.cast_injective).congr fun n ↦ ?_
    simp
  have hlim := hnat.tendsto_atTop_zero
  rcases Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num) with ⟨N, hN⟩
  have h1 := hN N le_rfl
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity)] at h1
  linarith

private lemma alternating_tsum_pos_of_strictAnti {a : ℕ → ℝ}
    (ha_sum : Summable fun n ↦ (-1 : ℝ) ^ n * a n)
    (ha_anti : StrictAnti a) :
    0 < ∑' n : ℕ, (-1 : ℝ) ^ n * a n := by
  rw [tsum_even_odd_nat ha_sum]
  have he : Summable fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k) * a (2 * k) :=
    ha_sum.comp_injective (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))
  have ho : Summable fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1) * a (2 * k + 1) :=
    ha_sum.comp_injective ((add_left_injective 1).comp
      (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0)))
  rw [← he.tsum_add ho]
  refine (he.add ho).tsum_pos (fun k ↦ ?_) 0 ?_
  · have hlt : a (2 * k + 1) < a (2 * k) := ha_anti (by omega)
    rw [pow_mul, neg_one_sq, one_pow, one_mul, pow_add, pow_mul, neg_one_sq, one_pow, pow_one,
      one_mul, neg_one_mul]
    linarith
  · have hlt : a 1 < a 0 := ha_anti zero_lt_one
    simp; linarith

private lemma odd_mul_exp_strictAnti {c : ℝ} (hc : 1 / 2 ≤ c) :
    StrictAnti fun n : ℕ ↦ (2 * (n : ℝ) + 1) * Real.exp (-c * (2 * (n : ℝ) + 1) ^ 2) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  let u : ℝ := 2 * (n : ℝ) + 1
  have hu : 1 ≤ u := by dsimp [u]; linarith
  have hcast : 2 * ((n + 1 : ℕ) : ℝ) + 1 = u + 2 := by dsimp [u]; push_cast; ring
  rw [hcast]
  have hexp_gt : 1 + 4 * c * (u + 1) ≤ Real.exp (4 * c * (u + 1)) := by
    have := Real.add_one_le_exp (4 * c * (u + 1)); linarith
  have hratio : u + 2 < u * Real.exp (4 * c * (u + 1)) := by
    have h4 : 4 ≤ 4 * c * (u + 1) := by nlinarith
    nlinarith
  have hexp_pos : 0 < Real.exp (-c * (u + 2) ^ 2) := Real.exp_pos _
  calc (u + 2) * Real.exp (-c * (u + 2) ^ 2)
      < (u * Real.exp (4 * c * (u + 1))) * Real.exp (-c * (u + 2) ^ 2) :=
        mul_lt_mul_of_pos_right hratio hexp_pos
    _ = u * Real.exp (-c * u ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Strict positivity $f_H(t) > 0$ for every $t > 0$. -/
theorem killedExitDensitySpectral_pos {t : ℝ} (ht : 0 < t) :
    0 < killedExitDensitySpectral t := by
  rcases le_total t 1 with ht1 | ht1
  · rw [killedExitDensitySpectral_eq_image ht, killedExitDensityImage_eq_tsum_nat ht]
    refine mul_pos (by positivity) ?_
    have hs : Summable fun n : ℕ ↦ (-1 : ℝ) ^ n *
        ((2 * (n : ℝ) + 1) * Real.exp (-(1 / (2 * t)) * (2 * (n : ℝ) + 1) ^ 2)) := by
      refine (summable_odd_mul_exp_quad (c := 1 / (2 * t)) (by positivity)).of_norm_bounded
        fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity)]
    have hpos := alternating_tsum_pos_of_strictAnti hs
      (odd_mul_exp_strictAnti (by rw [le_div_iff₀ (by positivity)]; linarith))
    refine hpos.trans_eq (tsum_congr fun n ↦ ?_)
    rw [← mul_assoc]; congr 2; ring
  · rw [killedExitDensitySpectral_apply]
    refine mul_pos (by positivity) ?_
    have hc : 1 / 2 ≤ Real.pi ^ 2 * t / 8 := by
      have hpi : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith
    have hs : Summable fun n : ℕ ↦ (-1 : ℝ) ^ n *
        ((2 * (n : ℝ) + 1) * Real.exp (-(Real.pi ^ 2 * t / 8) * (2 * (n : ℝ) + 1) ^ 2)) := by
      refine (summable_killedExitDensitySpectral_term ht).congr fun n ↦ ?_
      rw [← mul_assoc]; congr 2; ring
    have hpos := alternating_tsum_pos_of_strictAnti hs (odd_mul_exp_strictAnti hc)
    refine hpos.trans_eq (tsum_congr fun n ↦ ?_)
    rw [← mul_assoc]; congr 2; ring

/-- Integrating the exit density $f_H$ over $(t, \infty)$ recovers the survival probability
integral $\int_{-1}^1 2 p_Y(t; 0, y)\,dy$ for every $t > 0$. -/
theorem setIntegral_Ioi_killedExitDensitySpectral {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi t, killedExitDensitySpectral s = ∫ y in Ioo (-1 : ℝ) 1, 2 * pY t 0 y := by
  let g : ℝ → ℝ := fun s ↦ -(∫ y in Ioo (-1 : ℝ) 1, 2 * pY s 0 y)
  have hcont : ContinuousWithinAt g (Ici t) t :=
    (hasDerivAt_killedSurvival_zero ht).neg.continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ Ioi t, HasDerivAt g (killedExitDensitySpectral s) s := fun s hs ↦ by
    have h1 := (hasDerivAt_killedSurvival_zero (ht.trans hs)).neg
    rw [neg_neg] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hnonneg : ∀ s ∈ Ioi t, 0 ≤ killedExitDensitySpectral s :=
    fun s hs ↦ (killedExitDensitySpectral_pos (ht.trans hs)).le
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ ↦ ∫ y in Ioo (-1 : ℝ) 1, 2 * pY s 0 y) atTop (𝓝 0) := by
      let C : ℝ := ∑' n : ℕ, (4 / ((2 * (n : ℝ) + 1) * Real.pi)) *
        Real.exp (-(((2 * (n : ℝ) + 1) ^ 2 - 1) * Real.pi ^ 2 / 8))
      have hC_sum : Summable fun n : ℕ ↦ (4 / ((2 * (n : ℝ) + 1) * Real.pi)) *
          Real.exp (-(((2 * (n : ℝ) + 1) ^ 2 - 1) * Real.pi ^ 2 / 8)) := by
        have hr : Real.exp (-(Real.pi ^ 2 / 2)) < 1 :=
          Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
        refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
          (4 / Real.pi)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
        have h1 : 4 / ((2 * (n : ℝ) + 1) * Real.pi) ≤ 4 / Real.pi := by
          refine div_le_div_of_nonneg_left (by norm_num) Real.pi_pos ?_
          nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
        have h2 : Real.exp (-(((2 * (n : ℝ) + 1) ^ 2 - 1) * Real.pi ^ 2 / 8)) ≤
            Real.exp (-(Real.pi ^ 2 / 2)) ^ n := by
          rw [← Real.exp_nat_mul]
          refine Real.exp_le_exp.mpr ?_
          have hsq : 4 * (n : ℝ) ≤ (2 * (n : ℝ) + 1) ^ 2 - 1 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have hp2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
          nlinarith
        exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      have hexp_lim : Tendsto (fun s : ℝ ↦ C * Real.exp (-(Real.pi ^ 2 / 8) * s)) atTop (𝓝 0) := by
        have h1 := Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity) :
            -(Real.pi ^ 2 / 8) < 0) tendsto_id)
        simpa using h1.const_mul C
      refine squeeze_zero_norm' ?_ hexp_lim
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs1
      have hs_pos : 0 < s := by linarith
      rw [setIntegral_two_mul_pY_zero_eq_tsum hs_pos]
      have hexp_bound : ∀ n : ℕ,
          -((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * s ≤
            -(((2 * (n : ℝ) + 1) ^ 2 - 1) * Real.pi ^ 2 / 8) + -(Real.pi ^ 2 / 8) * s := fun n ↦ by
        have hsq : 0 ≤ (2 * (n : ℝ) + 1) ^ 2 - 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have hms : (2 * (n : ℝ) + 1) ^ 2 - 1 ≤ ((2 * (n : ℝ) + 1) ^ 2 - 1) * s :=
          le_mul_of_one_le_right hsq hs1
        have hp8 : 0 < Real.pi ^ 2 / 8 := by positivity
        have hm := mul_le_mul_of_nonneg_right hms hp8.le
        linarith
      have hterm_sum : Summable fun n : ℕ ↦ (-1 : ℝ) ^ n *
          (4 / ((2 * (n : ℝ) + 1) * Real.pi)) *
          Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * s) := by
        refine (hC_sum.mul_right (Real.exp (-(Real.pi ^ 2 / 8) * s))).of_norm_bounded fun n ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _), mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hexp_bound n)) (by positivity)
      refine (norm_tsum_le_tsum_norm hterm_sum.norm).trans ?_
      rw [show C * Real.exp (-(Real.pi ^ 2 / 8) * s) =
          ∑' n : ℕ, ((4 / ((2 * (n : ℝ) + 1) * Real.pi)) *
            Real.exp (-(((2 * (n : ℝ) + 1) ^ 2 - 1) * Real.pi ^ 2 / 8))) *
            Real.exp (-(Real.pi ^ 2 / 8) * s) from (tsum_mul_right).symm]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hterm_sum.norm (hC_sum.mul_right _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _), mul_assoc,
        ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hexp_bound n)) (by positivity)
    simpa [g] using h0.neg
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim
  dsimp only [g] at hint
  linarith


/-- Tail-density survival formula for `killedExitTime W 0`: for any filtered continuous Brownian
motion `W` and any `t > 0`, $\mathbb{P}(H > t \mid Y_0 = 0) = \int_t^\infty f_H(s)\,ds$. -/
theorem probReal_killedExitTime_gt_zero_eq_setIntegral_density
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | (t : WithTop ℝ≥0) < killedExitTime W 0 ω} =
      ∫ s in Ioi (t : ℝ), killedExitDensitySpectral s := by
  rw [probReal_killedExitTime_gt_eq_setIntegral hW hcont (by norm_num : (0 : ℝ) ∈ Icc (-1) 1) ht,
    setIntegral_Ioi_killedExitDensitySpectral (NNReal.coe_pos.mpr ht)]

end Papers.arxiv_2303_05942

end
end
