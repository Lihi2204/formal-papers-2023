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

public import Papers.arxiv_2303_05942.BesselExitLaplace
public import Papers.arxiv_2303_05942.MittagLeffler
public import Papers.arxiv_2303_05942.ModularIdentities
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Modular Identities and First Exit Law of the 3-Dimensional Bessel Process

Second half of Section 6 (`main.tex:781-883`) of Salminen and Vignat (`arXiv:2303.05942v1`),
deriving the modular identities associated with the first exit time $H_1$ of a three-dimensional
Bessel process started at $0$ from $[0, 1)$ (Theorem `prop52` / `(CDF)` and Remark `RMK`: `(eq:B)`,
`(eq:C)`, `(eq:D)`, `(CDF2)`, `(CDF3)`), strict positivity $f_{H_1}(t) > 0$, Laplace-transform
evaluations via Mittag-Leffler `(ml2)` and geometric series, and the exact cumulative distribution
and survival probabilities of `bessel3DExitTime` via Laplace-transform uniqueness on `ℝ≥0` under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.05942».besselExitDensitySpectral`,
  `Papers.«arxiv-2303.05942».besselExitDensityImage`,
  `Papers.«arxiv-2303.05942».besselExitCDFSpectral`,
  `Papers.«arxiv-2303.05942».besselExitCDFImage`: spectral and image-charge series for the exit
  density $f_{H_1}(t)$ and cumulative distribution function $F_{H_1}(t)$.
* `Papers.«arxiv-2303.05942».remark_RMK_CDF3`,
  `Papers.«arxiv-2303.05942».besselExitDensityImage_eq_four_tsum_deriv`,
  `Papers.«arxiv-2303.05942».theorem_prop52_CDF`,
  `Papers.«arxiv-2303.05942».not_summable_bessel_CDF_lhs_zero`,
  `Papers.«arxiv-2303.05942».besselExitDensitySpectral_pos`: Remark `RMK` (`(CDF3)`, `(eq:D)`),
  Theorem `prop52` (`(CDF)`), sharpness at $t = 0$, and strict positivity $f_{H_1}(t) > 0$.
* `Papers.«arxiv-2303.05942».bessel_laplace_eq_mittagLeffler`,
  `Papers.«arxiv-2303.05942».bessel_laplace_eq_geometric_tsum`,
  `Papers.«arxiv-2303.05942».setIntegral_Ioi_exp_mul_besselExitDensitySpectral`,
  `Papers.«arxiv-2303.05942».probReal_bessel3DExitTime_le_eq`,
  `Papers.«arxiv-2303.05942».probReal_bessel3DExitTime_gt_eq`: Laplace-transform expansions
  (`(eq:B)`, `(eq:C)`), direct Laplace integral of $f_{H_1}$, and exact probabilistic CDF and
  survival law (`(CDF2)`) for `bessel3DExitTime`.

## Source correspondence and domain guard

* Corresponds to `main.tex` (`arXiv:2303.05942v1`, Section 6,
  lines 781–883).
* **Domain guard (`main.tex:796-798`)**: Theorem `prop52` (`(CDF)`) states an identity between
  expressions for the positive-time exit density $f_{H_1}(t)$ without printing $t > 0$ inside the
  theorem environment (though $t > 0$ is stated in the proofs at lines 815 and 834). The identity
  requires $0 < t$: at $t = 0$ the spectral series fails to converge
  (`not_summable_bessel_CDF_lhs_zero`) while the Gaussian prefactor divides by zero.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2303_05942

/-! ### 1. Auxiliary Exponential Series Helpers -/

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


private lemma tsum_even_odd_nat {f : ℕ → ℝ} (hf : Summable f) :
    ∑' k : ℕ, f k = (∑' n : ℕ, f (2 * n)) + ∑' n : ℕ, f (2 * n + 1) := by
  have he : Summable fun n : ℕ ↦ f (2 * n) :=
    hf.comp_injective (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))
  have ho : Summable fun n : ℕ ↦ f (2 * n + 1) :=
    hf.comp_injective ((add_left_injective 1).comp
      (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0)))
  exact (he.hasSum.even_add_odd ho.hasSum).tsum_eq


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


/-! ### 2. 3D Bessel First Exit Density and CDF, Theorem `prop52`, and Remark `RMK` -/

/-- Spectral series for the first-exit density $f_{H_1}(t)$ of a 3-dimensional Bessel process
started at $0$ from $[0, 1)$:
$f_{H_1}(t) = 2 \sum_{n=1}^\infty (-1)^{n+1} \frac{n^2 \pi^2}{2} e^{-n^2 \pi^2 t / 2}$. -/
def besselExitDensitySpectral (t : ℝ) : ℝ :=
  2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2 * Real.pi ^ 2 / 2) *
    Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 / 2) * t)

/-- Definitional unfolding of `besselExitDensitySpectral`. -/
theorem besselExitDensitySpectral_def (t : ℝ) :
    besselExitDensitySpectral t =
      2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2 * Real.pi ^ 2 / 2) *
        Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 / 2) * t) := by rfl

/-- Pointwise evaluation of `besselExitDensitySpectral`. -/
@[simp] theorem besselExitDensitySpectral_apply (t : ℝ) :
    besselExitDensitySpectral t =
      2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2 * Real.pi ^ 2 / 2) *
        Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 / 2) * t) := by rfl

/-- Image-charge Gaussian series for the 3-dimensional Bessel exit density $f_{H_1}(t)$:
$\frac{2}{t^2 \sqrt{2\pi t}} \sum_{n=0}^\infty ((2n+1)^2 - t) e^{-(2n+1)^2 / (2t)}$. -/
def besselExitDensityImage (t : ℝ) : ℝ :=
  (2 / (t ^ 2 * Real.sqrt (2 * Real.pi * t))) *
    ∑' n : ℕ, ((2 * (n : ℝ) + 1) ^ 2 - t) * Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t))

/-- Definitional unfolding of `besselExitDensityImage`. -/
theorem besselExitDensityImage_def (t : ℝ) :
    besselExitDensityImage t =
      (2 / (t ^ 2 * Real.sqrt (2 * Real.pi * t))) *
        ∑' n : ℕ, ((2 * (n : ℝ) + 1) ^ 2 - t) * Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) := by
  rfl

/-- Pointwise evaluation of `besselExitDensityImage`. -/
@[simp] theorem besselExitDensityImage_apply (t : ℝ) :
    besselExitDensityImage t =
      (2 / (t ^ 2 * Real.sqrt (2 * Real.pi * t))) *
        ∑' n : ℕ, ((2 * (n : ℝ) + 1) ^ 2 - t) * Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) := by
  rfl

/-- Spectral cumulative distribution function of $H_1$:
$F_{H_1}(t) = 1 + 2 \sum_{n=1}^\infty (-1)^n e^{-n^2 \pi^2 t / 2}$. -/
def besselExitCDFSpectral (t : ℝ) : ℝ :=
  1 + 2 * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) *
    Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * t)

/-- Definitional unfolding of `besselExitCDFSpectral`. -/
theorem besselExitCDFSpectral_def (t : ℝ) :
    besselExitCDFSpectral t =
      1 + 2 * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) *
        Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * t) := by rfl

/-- Pointwise evaluation of `besselExitCDFSpectral`. -/
@[simp] theorem besselExitCDFSpectral_apply (t : ℝ) :
    besselExitCDFSpectral t =
      1 + 2 * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) *
        Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * t) := by rfl

/-- Image-charge cumulative distribution function of $H_1$:
$F_{H_1}(t) = 4 \sum_{n=0}^\infty \frac{1}{\sqrt{2\pi t}} e^{-(2n+1)^2 / (2t)}$. -/
def besselExitCDFImage (t : ℝ) : ℝ :=
  4 * ∑' n : ℕ, (1 / Real.sqrt (2 * Real.pi * t)) *
    Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t))

/-- Definitional unfolding of `besselExitCDFImage`. -/
theorem besselExitCDFImage_def (t : ℝ) :
    besselExitCDFImage t =
      4 * ∑' n : ℕ, (1 / Real.sqrt (2 * Real.pi * t)) *
        Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) := by rfl

/-- Pointwise evaluation of `besselExitCDFImage`. -/
@[simp] theorem besselExitCDFImage_apply (t : ℝ) :
    besselExitCDFImage t =
      4 * ∑' n : ℕ, (1 / Real.sqrt (2 * Real.pi * t)) *
        Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) := by rfl

private lemma summable_bessel_spectral_pow {t : ℝ} (ht : 0 < t) (p : ℕ) :
    Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ p) *
      Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * t) := by
  refine (summable_pow_mul_exp_neg_lambda (by positivity : 0 < 4 * t) p).congr fun k ↦ ?_
  push_cast; congr 2; ring

/-- Index-shifted representation of `besselExitDensitySpectral` starting at `k = 0` (`n = k + 1`)
for `t > 0`. -/
theorem besselExitDensitySpectral_eq_tsum_succ {t : ℝ} (ht : 0 < t) :
    besselExitDensitySpectral t =
      2 * ∑' k : ℕ, (-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) *
        Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * t) := by
  let f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2 * Real.pi ^ 2 / 2) *
    Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 / 2) * t)
  have hf_succ : Summable fun k : ℕ ↦ f (k + 1) := by
    refine ((summable_bessel_spectral_pow ht 2).mul_left (Real.pi ^ 2 / 2)).of_norm_bounded
      fun k ↦ ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
    exact le_of_eq (by ring)
  have hf : Summable f := (summable_nat_add_iff 1).mp hf_succ
  rw [besselExitDensitySpectral_apply, show (∑' n : ℕ, f n) = f 0 + ∑' k : ℕ, f (k + 1) from
    hf.tsum_eq_zero_add]
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, zero_add]
  congr 1
  refine tsum_congr fun k ↦ ?_
  dsimp only [f]
  have hp : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := by
    rw [pow_add (-1 : ℝ) k 2, neg_one_sq, mul_one]
  rw [hp]

/-- Bilateral (`ℤ`) representation of `besselExitDensitySpectral` for `t > 0`. -/
theorem besselExitDensitySpectral_eq_tsum_int {t : ℝ} (ht : 0 < t) :
    besselExitDensitySpectral t =
      ∑' n : ℤ, (-1 : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2 * Real.pi ^ 2 / 2) *
        Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 / 2) * t) := by
  let g : ℤ → ℝ := fun n ↦ (-1 : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2 * Real.pi ^ 2 / 2) *
    Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 / 2) * t)
  have hg_succ : Summable fun k : ℕ ↦ g ((k + 1 : ℕ) : ℤ) := by
    refine ((summable_bessel_spectral_pow ht 2).mul_left (Real.pi ^ 2 / 2)).of_norm_bounded
      fun k ↦ ?_
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      Int.cast_natCast, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
    exact le_of_eq (by ring)
  have hg_nat : Summable fun n : ℕ ↦ g (n : ℤ) := (summable_nat_add_iff 1).mp hg_succ
  have hg_symm : ∀ k : ℕ, g (-(k + 1 : ℤ)) = g ((k + 1 : ℕ) : ℤ) := fun k ↦ by
    dsimp only [g]
    have hp : (-1 : ℝ) ^ (-(k + 1 : ℤ) + 1) = (-1 : ℝ) ^ (((k + 1 : ℕ) : ℤ) + 1) := by
      have h1 : -(k + 1 : ℤ) + 1 = -(k : ℤ) := by omega
      have h2 : ((k + 1 : ℕ) : ℤ) + 1 = (k : ℤ) + 2 := by omega
      rw [h1, h2, zpow_neg, ← inv_zpow, inv_neg, inv_one, zpow_add₀ (by norm_num), zpow_two,
        mul_neg_one, neg_neg, mul_one]
    rw [hp]
    congr 2 <;> (push_cast; ring)
  have hg_neg : Summable fun k : ℕ ↦ g (-(k + 1 : ℤ)) := hg_succ.congr fun k ↦ (hg_symm k).symm
  change besselExitDensitySpectral t = ∑' n : ℤ, g n
  rw [tsum_of_nat_of_neg_add_one hg_nat hg_neg, hg_nat.tsum_eq_zero_add, tsum_congr hg_symm]
  have hg0 : g 0 = 0 := by simp [g]
  rw [Int.ofNat_zero, hg0, zero_add, besselExitDensitySpectral_eq_tsum_succ ht]
  have hcast : ∀ k : ℕ, g ((k + 1 : ℕ) : ℤ) =
      (-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) *
        Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * t) := fun k ↦ by
    dsimp only [g]
    have hp : (-1 : ℝ) ^ (((k + 1 : ℕ) : ℤ) + 1) = (-1 : ℝ) ^ k := by
      rw [show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by omega, zpow_natCast,
        pow_add (-1 : ℝ) k 2, neg_one_sq, mul_one]
    rw [hp, Int.cast_natCast]
  rw [tsum_congr hcast]; ring

/-- Bilateral (`ℤ`) representation of `besselExitCDFImage` for `t > 0`. -/
theorem besselExitCDFImage_eq_tsum_int {t : ℝ} (ht : 0 < t) :
    besselExitCDFImage t =
      2 * ∑' n : ℤ, (1 / Real.sqrt (2 * Real.pi * t)) *
        Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) := by
  let f : ℤ → ℝ := fun n ↦ (1 / Real.sqrt (2 * Real.pi * t)) *
    Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t))
  have hf_nat : Summable fun n : ℕ ↦ f (n : ℤ) := by
    refine ((summable_odd_mul_exp_quad (c := 1 / (2 * t)) (by positivity)).mul_left
      (1 / Real.sqrt (2 * Real.pi * t))).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    dsimp only [f]
    rw [Int.cast_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : 1 ≤ 2 * (n : ℝ) + 1 := by linarith
    have hexp : Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) =
        Real.exp (-(1 / (2 * t)) * (2 * (n : ℝ) + 1) ^ 2) := by congr 1; ring
    rw [hexp]
    exact le_mul_of_one_le_left (Real.exp_pos _).le h1
  have hf_eq : ∀ n : ℕ, f (-(n + 1 : ℤ)) = f (n : ℤ) := fun n ↦ by
    dsimp only [f]; congr 2; push_cast; ring
  have hf_neg : Summable fun n : ℕ ↦ f (-(n + 1 : ℤ)) := hf_nat.congr fun n ↦ (hf_eq n).symm
  change besselExitCDFImage t = 2 * ∑' n : ℤ, f n
  rw [tsum_of_nat_of_neg_add_one hf_nat hf_neg, tsum_congr hf_eq, besselExitCDFImage_apply]
  have hcast : (∑' n : ℕ, f (n : ℤ)) = ∑' n : ℕ, (1 / Real.sqrt (2 * Real.pi * t)) *
      Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) :=
    tsum_congr fun n ↦ by simp [f]
  rw [hcast]; ring

/-- Modular identity equating the spectral and image-charge cumulative distribution expressions
`besselExitCDFSpectral` and `besselExitCDFImage` for all $t > 0$:
$1 + 2 \sum_{n=1}^\infty (-1)^n e^{-n^2 \pi^2 t / 2} =
2 \sum_{n \in \mathbb{Z}} \frac{1}{\sqrt{2\pi t}} e^{-(2n+1)^2 / (2t)}$. -/
theorem remark_RMK_CDF3 {t : ℝ} (ht : 0 < t) :
    besselExitCDFSpectral t = besselExitCDFImage t := by
  have hs : 0 < Real.pi * t / 2 := by positivity
  have hmod := theta4_zero_modular_tsum hs
  let f : ℤ → ℝ := fun n ↦ (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * (Real.pi * t / 2))
  have hf_succ : Summable fun k : ℕ ↦ f ((k + 1 : ℕ) : ℤ) := by
    refine (summable_bessel_spectral_pow ht 0).of_norm_bounded fun k ↦ ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_of_pos (Real.exp_pos _), pow_zero, one_mul, Int.cast_natCast]
    exact le_of_eq (by congr 1; ring)
  have hf_nat : Summable fun n : ℕ ↦ f (n : ℤ) := (summable_nat_add_iff 1).mp hf_succ
  have hf_symm : ∀ k : ℕ, f (-(k + 1 : ℤ)) = f ((k + 1 : ℕ) : ℤ) := fun k ↦ by
    dsimp only [f]
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    congr 2; push_cast; ring
  have hf_neg : Summable fun k : ℕ ↦ f (-(k + 1 : ℤ)) := hf_succ.congr fun k ↦ (hf_symm k).symm
  have hlhs : (∑' n : ℤ, f n) = besselExitCDFSpectral t := by
    rw [tsum_of_nat_of_neg_add_one hf_nat hf_neg, hf_nat.tsum_eq_zero_add, tsum_congr hf_symm]
    have hf0 : f 0 = 1 := by simp [f]
    rw [Int.ofNat_zero, hf0, besselExitCDFSpectral_apply]
    have hcast : (∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) =
        ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) *
          Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * t) :=
      tsum_congr fun k ↦ by dsimp only [f]; rw [zpow_natCast, Int.cast_natCast]; congr 2; ring
    rw [hcast]; ring
  have hmod' : Real.sqrt (Real.pi * t / 2) * besselExitCDFSpectral t =
      ∑' n : ℤ, Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) := by
    rw [← hlhs]
    refine hmod.trans (tsum_congr fun n ↦ ?_)
    congr 1; field_simp [Real.pi_ne_zero, ht.ne']
  rw [besselExitCDFImage_eq_tsum_int ht, tsum_mul_left]
  have hsq : 2 * (1 / Real.sqrt (2 * Real.pi * t)) = 1 / Real.sqrt (Real.pi * t / 2) := by
    rw [show Real.pi * t / 2 = (2 * Real.pi * t) / 2 ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
    have hrt : Real.sqrt (2 * Real.pi * t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    field_simp [hrt]
  rw [← mul_assoc, hsq, ← hmod', ← mul_assoc,
    one_div_mul_cancel (ne_of_gt (Real.sqrt_pos.mpr hs)), one_mul]

/-- Time derivative of `besselExitCDFSpectral` at $t > 0$ equals `besselExitDensitySpectral t`. -/
theorem hasDerivAt_besselExitCDFSpectral {t : ℝ} (ht : 0 < t) :
    HasDerivAt besselExitCDFSpectral (besselExitDensitySpectral t) t := by
  let g : ℕ → ℝ → ℝ := fun k s ↦
    (-1 : ℝ) ^ (k + 1) * Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * s)
  let g' : ℕ → ℝ → ℝ := fun k s ↦
    (-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) *
      Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * s)
  let u : ℕ → ℝ := fun k ↦ (Real.pi ^ 2 / 2) * ((((k + 1 : ℕ) : ℝ) ^ 2) *
    Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * (t / 2)))
  have hu : Summable u := (summable_bessel_spectral_pow (half_pos ht) 2).mul_left _
  have hg : ∀ k : ℕ, ∀ s ∈ Ioi (t / 2), HasDerivAt (g k) (g' k s) s := fun k s _ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * r)
        (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2)) s := by
      simpa using (hasDerivAt_id s).const_mul (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2))
    refine (hlin.exp.const_mul ((-1 : ℝ) ^ (k + 1))).congr_deriv ?_
    dsimp only [g']
    rw [pow_succ, mul_neg_one]; ring
  have hg' : ∀ k : ℕ, ∀ s ∈ Ioi (t / 2), ‖g' k s‖ ≤ u k := fun k s hs ↦ by
    have hs_le : t / 2 ≤ s := le_of_lt hs
    dsimp only [g', u]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * s) ≤
        Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * (t / 2)) :=
      Real.exp_le_exp.mpr (by
        have hc : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2 := by positivity
        nlinarith)
    calc (((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) *
          Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * s)
        ≤ (((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) *
          Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * (t / 2)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = u k := by dsimp [u]; ring
  have ht_mem : t ∈ Ioi (t / 2) := by simp; linarith
  have hg0 : Summable fun k : ℕ ↦ g k t := by
    refine (summable_bessel_spectral_pow ht 0).of_norm_bounded fun k ↦ ?_
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.exp_pos _), pow_zero, one_mul]
  rw [show besselExitCDFSpectral = fun s : ℝ ↦ 1 + 2 * ∑' k : ℕ, g k s from
    funext besselExitCDFSpectral_def]
  refine ((hasDerivAt_const t (1 : ℝ)).add
    ((hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hg' ht_mem hg0
      ht_mem).const_mul 2)).congr_deriv ?_
  rw [zero_add, besselExitDensitySpectral_eq_tsum_succ ht]

private lemma hasDerivAt_gaussian_mode (a : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun v : ℝ ↦ (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-a ^ 2 / (2 * v)))
      (((a ^ 2 - s) / (2 * s ^ 2 * Real.sqrt (2 * Real.pi * s))) *
        Real.exp (-a ^ 2 / (2 * s))) s := by
  have h2pis : 0 < 2 * Real.pi * s := by positivity
  have hd_sqrt : HasDerivAt (fun v : ℝ ↦ Real.sqrt (2 * Real.pi * v))
      (2 * Real.pi / (2 * Real.sqrt (2 * Real.pi * s))) s := by
    have hid_mul : HasDerivAt (fun v : ℝ ↦ 2 * Real.pi * v) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    exact hid_mul.sqrt h2pis.ne'
  have hd_inv : HasDerivAt (fun v : ℝ ↦ 1 / Real.sqrt (2 * Real.pi * v))
      (-(1 / (2 * s * Real.sqrt (2 * Real.pi * s)))) s := by
    have hrt : Real.sqrt (2 * Real.pi * s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2pis)
    have h1 := hd_sqrt.inv hrt
    simp only [one_div]
    refine h1.congr_deriv ?_
    have hsq : Real.sqrt (2 * Real.pi * s) ^ 2 = 2 * Real.pi * s := Real.sq_sqrt h2pis.le
    field_simp [hrt, Real.pi_ne_zero, hs.ne']
    nlinarith [hsq]
  have hd_exp : HasDerivAt (fun v : ℝ ↦ Real.exp (-a ^ 2 / (2 * v)))
      ((a ^ 2 / (2 * s ^ 2)) * Real.exp (-a ^ 2 / (2 * s))) s := by
    have hlin : HasDerivAt (fun v : ℝ ↦ -(a ^ 2 / 2) * v⁻¹) (a ^ 2 / (2 * s ^ 2)) s := by
      refine ((hasDerivAt_inv hs.ne').const_mul (-(a ^ 2 / 2))).congr_deriv ?_
      field_simp [hs.ne']
    exact (hlin.exp.congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ congrArg Real.exp (by ring))).congr_deriv
      (by rw [show -(a ^ 2 / 2) * s⁻¹ = -a ^ 2 / (2 * s) by ring]; ring)
  refine (hd_inv.mul hd_exp).congr_deriv ?_
  have hrt : Real.sqrt (2 * Real.pi * s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2pis)
  field_simp [hs.ne', hrt]; ring

/-- Term-by-term derivative representation of `besselExitDensityImage` for $t > 0$:
$f_{H_1}(t) = 4 \sum_{n=0}^\infty \frac{\partial}{\partial t}\left(\frac{1}{\sqrt{2\pi t}}
e^{-(2n+1)^2 / (2t)}\right)$. -/
theorem besselExitDensityImage_eq_four_tsum_deriv {t : ℝ} (ht : 0 < t) :
    besselExitDensityImage t =
      4 * ∑' n : ℕ, deriv
        (fun s : ℝ ↦ (1 / Real.sqrt (2 * Real.pi * s)) *
          Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * s))) t := by
  rw [besselExitDensityImage_apply]
  have hterm : ∀ n : ℕ, deriv
      (fun s : ℝ ↦ (1 / Real.sqrt (2 * Real.pi * s)) *
        Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * s))) t =
      (1 / (2 * t ^ 2 * Real.sqrt (2 * Real.pi * t))) *
        (((2 * (n : ℝ) + 1) ^ 2 - t) * Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t))) := fun n ↦ by
    rw [(hasDerivAt_gaussian_mode (2 * (n : ℝ) + 1) ht).deriv]
    ring
  simp_rw [hterm, tsum_mul_left, ← mul_assoc]
  congr 1; field_simp [ht.ne']; ring

/-- Time derivative of `besselExitCDFImage` at $t > 0$ equals `besselExitDensityImage t`. -/
theorem hasDerivAt_besselExitCDFImage {t : ℝ} (ht : 0 < t) :
    HasDerivAt besselExitCDFImage (besselExitDensityImage t) t := by
  let g : ℕ → ℝ → ℝ := fun n s ↦
    (1 / Real.sqrt (2 * Real.pi * s)) * Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * s))
  let g' : ℕ → ℝ → ℝ := fun n s ↦
    (((2 * (n : ℝ) + 1) ^ 2 - s) / (2 * s ^ 2 * Real.sqrt (2 * Real.pi * s))) *
      Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * s))
  let D : ℝ := 2 * (t / 2) ^ 2 * Real.sqrt (2 * Real.pi * (t / 2))
  have hD : 0 < D := by dsimp [D]; positivity
  let u : ℕ → ℝ := fun n ↦ ((1 + 2 * t) / D) *
    (((2 * (n : ℝ) + 1) ^ 2) * Real.exp (-(1 / (4 * t)) * (2 * (n : ℝ) + 1) ^ 2))
  have hu : Summable u := by
    have hq := summable_odd_mul_exp_quad (c := 1 / (8 * t)) (by positivity)
    have hbd_sq : ∀ n : ℕ, (2 * (n : ℝ) + 1) ^ 2 *
        Real.exp (-(1 / (4 * t)) * (2 * (n : ℝ) + 1) ^ 2) ≤
        (8 * t) * ((2 * (n : ℝ) + 1) * Real.exp (-(1 / (8 * t)) * (2 * (n : ℝ) + 1) ^ 2)) :=
      fun n ↦ by
        let w : ℝ := 2 * (n : ℝ) + 1
        have hw_pos : 0 < w := by dsimp [w]; positivity
        have hexp_w : w / (8 * t) ≤ Real.exp (w ^ 2 / (8 * t)) := by
          have h1 := Real.add_one_le_exp (w ^ 2 / (8 * t))
          have hw1 : 1 ≤ w := by dsimp [w]; linarith
          have h2 : w ≤ w ^ 2 := by nlinarith
          have h3 : w / (8 * t) ≤ w ^ 2 / (8 * t) :=
            div_le_div_of_nonneg_right h2 (by positivity)
          linarith
        have hmul : w ^ 2 ≤ (8 * t) * w * Real.exp (w ^ 2 / (8 * t)) := by
          have := mul_le_mul_of_nonneg_left hexp_w (by positivity : 0 ≤ 8 * t * w)
          calc w ^ 2 = (8 * t * w) * (w / (8 * t)) := by field_simp [ht.ne']
            _ ≤ (8 * t * w) * Real.exp (w ^ 2 / (8 * t)) := this
        calc w ^ 2 * Real.exp (-(1 / (4 * t)) * w ^ 2)
            ≤ ((8 * t) * w * Real.exp (w ^ 2 / (8 * t))) *
              Real.exp (-(1 / (4 * t)) * w ^ 2) :=
              mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
          _ = (8 * t) * (w * Real.exp (-(1 / (8 * t)) * w ^ 2)) := by
              rw [mul_assoc, mul_assoc, ← Real.exp_add]; congr 3; ring
    exact ((hq.mul_left (8 * t)).of_nonneg_of_le (fun _ ↦ by positivity) hbd_sq).mul_left _
  have hg : ∀ n : ℕ, ∀ s ∈ Ioo (t / 2) (2 * t), HasDerivAt (g n) (g' n s) s :=
    fun n _ hs ↦ hasDerivAt_gaussian_mode (2 * (n : ℝ) + 1) ((half_pos ht).trans hs.1)
  have hg' : ∀ n : ℕ, ∀ s ∈ Ioo (t / 2) (2 * t), ‖g' n s‖ ≤ u n := fun n s hs ↦ by
    have hs1 : t / 2 < s := hs.1
    have hs2 : s < 2 * t := hs.2
    have hs_pos : 0 < s := (half_pos ht).trans hs1
    dsimp only [g', u]
    rw [Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < 2 * s ^ 2 * Real.sqrt (2 * Real.pi * s)),
      abs_of_pos (Real.exp_pos _)]
    have hnum : |(2 * (n : ℝ) + 1) ^ 2 - s| ≤ (1 + 2 * t) * (2 * (n : ℝ) + 1) ^ 2 := by
      have hge1 : 1 ≤ (2 * (n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 := abs_sub ((2 * (n : ℝ) + 1) ^ 2) s
      rw [abs_of_pos (by linarith : 0 < (2 * (n : ℝ) + 1) ^ 2), abs_of_pos hs_pos] at h1
      nlinarith
    have hden : D ≤ 2 * s ^ 2 * Real.sqrt (2 * Real.pi * s) := by
      dsimp only [D]
      have hsq : (t / 2) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hs1.le 2
      have hrt : Real.sqrt (2 * Real.pi * (t / 2)) ≤ Real.sqrt (2 * Real.pi * s) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
      nlinarith [Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * (t / 2))]
    have hexp : Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * s)) ≤
        Real.exp (-(1 / (4 * t)) * (2 * (n : ℝ) + 1) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : (2 * (n : ℝ) + 1) ^ 2 / (4 * t) ≤ (2 * (n : ℝ) + 1) ^ 2 / (2 * s) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      rw [neg_div, neg_mul, one_div_mul_eq_div]
      linarith
    have hfrac : |(2 * (n : ℝ) + 1) ^ 2 - s| / (2 * s ^ 2 * Real.sqrt (2 * Real.pi * s)) ≤
        ((1 + 2 * t) * (2 * (n : ℝ) + 1) ^ 2) / D :=
      div_le_div₀ (by positivity) hnum hD hden
    calc (|(2 * (n : ℝ) + 1) ^ 2 - s| / (2 * s ^ 2 * Real.sqrt (2 * Real.pi * s))) *
          Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * s))
        ≤ (((1 + 2 * t) * (2 * (n : ℝ) + 1) ^ 2) / D) *
          Real.exp (-(1 / (4 * t)) * (2 * (n : ℝ) + 1) ^ 2) :=
          mul_le_mul hfrac hexp (Real.exp_pos _).le (by positivity)
      _ = ((1 + 2 * t) / D) *
          ((2 * (n : ℝ) + 1) ^ 2 * Real.exp (-(1 / (4 * t)) * (2 * (n : ℝ) + 1) ^ 2)) := by ring
  have ht_mem : t ∈ Ioo (t / 2) (2 * t) := ⟨by linarith, by linarith⟩
  have hg0 : Summable fun n : ℕ ↦ g n t := by
    refine ((summable_odd_mul_exp_quad (c := 1 / (2 * t)) (by positivity)).mul_left
      (1 / Real.sqrt (2 * Real.pi * t))).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    dsimp only [g]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : 1 ≤ 2 * (n : ℝ) + 1 := by linarith
    have hexp : Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) =
        Real.exp (-(1 / (2 * t)) * (2 * (n : ℝ) + 1) ^ 2) := by congr 1; ring
    rw [hexp]; exact le_mul_of_one_le_left (Real.exp_pos _).le h1
  have hd := (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' ht_mem hg0
    ht_mem).const_mul 4
  refine (hd.congr_deriv ?_)
  rw [besselExitDensityImage_apply]
  have hpull : 4 * (∑' n : ℕ, g' n t) =
      (2 / (t ^ 2 * Real.sqrt (2 * Real.pi * t))) *
        ∑' n : ℕ, ((2 * (n : ℝ) + 1) ^ 2 - t) * Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) := by
    have hcongr : (∑' n : ℕ, g' n t) =
        (1 / (2 * t ^ 2 * Real.sqrt (2 * Real.pi * t))) *
          ∑' n : ℕ, ((2 * (n : ℝ) + 1) ^ 2 - t) * Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by dsimp only [g']; ring
    rw [hcongr, ← mul_assoc]
    congr 1; field_simp [ht.ne']; ring
  exact hpull

/-- Modular identity for the first-exit density $f_{H_1}(t)$ of the 3-dimensional Bessel process
for all $t > 0$:
$2 \sum_{n=1}^\infty (-1)^{n+1} \frac{n^2 \pi^2}{2} e^{-n^2 \pi^2 t / 2} =
\frac{2}{t^2 \sqrt{2\pi t}} \sum_{n=0}^\infty ((2n+1)^2 - t) e^{-(2n+1)^2 / (2t)}$. -/
theorem theorem_prop52_CDF {t : ℝ} (ht : 0 < t) :
    besselExitDensitySpectral t = besselExitDensityImage t := by
  have heq : besselExitCDFSpectral =ᶠ[𝓝 t] besselExitCDFImage := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact remark_RMK_CDF3 hs
  exact ((hasDerivAt_besselExitCDFSpectral ht).congr_of_eventuallyEq heq.symm).unique
    (hasDerivAt_besselExitCDFImage ht)

/-- Non-summability of the spectral series in `theorem_prop52_CDF` at $t = 0$, witnessing sharpness
of the domain guard $0 < t$. -/
theorem not_summable_bessel_CDF_lhs_zero :
    ¬ Summable fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2 * Real.pi ^ 2 / 2) *
      Real.exp (-((n : ℝ) ^ 2 * Real.pi ^ 2 / 2) * 0) := by
  intro hs
  have hlim := hs.tendsto_atTop_zero
  rcases Metric.tendsto_atTop.mp hlim 1 one_pos with ⟨N, hN⟩
  have h1 := hN (N + 1) (Nat.le_succ N)
  rw [dist_zero_right, mul_zero, Real.exp_zero, mul_one, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity)] at h1
  have hge : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    nlinarith
  have hpi : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith

/-- Strict positivity $f_{H_1}(t) > 0$ for every $t > 0$. -/
theorem besselExitDensitySpectral_pos {t : ℝ} (ht : 0 < t) :
    0 < besselExitDensitySpectral t := by
  rcases lt_or_ge t 1 with ht1 | ht1
  · rw [theorem_prop52_CDF ht, besselExitDensityImage_apply]
    refine mul_pos (by positivity) ?_
    have hs : Summable fun n : ℕ ↦
        ((2 * (n : ℝ) + 1) ^ 2 - t) * Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) := by
      have hq := summable_odd_mul_exp_quad (c := 1 / (4 * t)) (by positivity)
      refine ((hq.mul_left (4 * t)).of_nonneg_of_le (fun n ↦ ?_) fun n ↦ ?_)
      · have h1 : 1 ≤ (2 * (n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        exact mul_nonneg (by linarith) (Real.exp_pos _).le
      · let w : ℝ := 2 * (n : ℝ) + 1
        have hw1 : 1 ≤ w := by dsimp [w]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have hexp_w : w / (4 * t) ≤ Real.exp (w ^ 2 / (4 * t)) := by
          have h1 := Real.add_one_le_exp (w ^ 2 / (4 * t))
          have h2 : w / (4 * t) ≤ w ^ 2 / (4 * t) :=
            div_le_div_of_nonneg_right (by nlinarith) (by positivity)
          linarith
        have hmul : w ^ 2 - t ≤ (4 * t) * w * Real.exp (w ^ 2 / (4 * t)) := by
          have h0 := mul_le_mul_of_nonneg_left hexp_w (by positivity : 0 ≤ 4 * t * w)
          have hid : (4 * t * w) * (w / (4 * t)) = w ^ 2 := by field_simp [ht.ne']
          linarith
        calc (w ^ 2 - t) * Real.exp (-w ^ 2 / (2 * t))
            ≤ ((4 * t) * w * Real.exp (w ^ 2 / (4 * t))) * Real.exp (-w ^ 2 / (2 * t)) :=
              mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
          _ = (4 * t) * (w * Real.exp (-(1 / (4 * t)) * w ^ 2)) := by
              rw [mul_assoc, mul_assoc, ← Real.exp_add]; congr 3; ring
    refine hs.tsum_pos (fun n ↦ ?_) 0 ?_
    · have h1 : 1 ≤ (2 * (n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
    · simp only [Nat.cast_zero, mul_zero, zero_add, one_pow]
      exact mul_pos (by linarith) (Real.exp_pos _)
  · rw [besselExitDensitySpectral_eq_tsum_succ ht]
    refine mul_pos two_pos ?_
    let a : ℕ → ℝ := fun k ↦ (((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) *
      Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * t)
    have ha_sum : Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * a k := by
      refine ((summable_bessel_spectral_pow ht 2).mul_left (Real.pi ^ 2 / 2)).of_norm_bounded
        fun k ↦ ?_
      dsimp only [a]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
      exact le_of_eq (by ring)
    have ha_anti : StrictAnti a := by
      refine strictAnti_nat_of_succ_lt fun k ↦ ?_
      dsimp only [a]
      let u1 : ℝ := ((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2
      let u2 : ℝ := ((k + 2 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2
      have hu1_pos : 0 < u1 := by dsimp [u1]; positivity
      have hdiff : 3 * Real.pi ^ 2 / 2 ≤ u2 - u1 := by
        dsimp [u1, u2]; push_cast
        have hk : 3 ≤ ((k : ℝ) + 2) ^ 2 - ((k : ℝ) + 1) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have hp2 : 0 < Real.pi ^ 2 / 2 := by positivity
        have hm := mul_le_mul_of_nonneg_right hk hp2.le
        linarith
      have hu2_le : u2 ≤ 4 * u1 := by
        dsimp [u1, u2]
        have hk : (((k + 2 : ℕ) : ℝ) ^ 2) ≤ 4 * (((k + 1 : ℕ) : ℝ) ^ 2) := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have hp2 : 0 < Real.pi ^ 2 / 2 := by positivity
        have hm := mul_le_mul_of_nonneg_right hk hp2.le
        linarith
      have hexp_gt : 4 < Real.exp ((u2 - u1) * t) := by
        have hpi : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        have harg : 4 < (u2 - u1) * t := by nlinarith
        have h1 := Real.add_one_le_exp ((u2 - u1) * t)
        linarith
      have hlt : u2 < u1 * Real.exp ((u2 - u1) * t) := by nlinarith
      calc u2 * Real.exp (-u2 * t)
          < (u1 * Real.exp ((u2 - u1) * t)) * Real.exp (-u2 * t) :=
            mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
        _ = u1 * Real.exp (-u1 * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hpos := alternating_tsum_pos_of_strictAnti ha_sum ha_anti
    exact hpos.trans_eq (tsum_congr fun k ↦ by dsimp only [a]; ring)

/-- Bounds $0 < F_{H_1}(t) < 1$ on `besselExitCDFSpectral t` for all $t > 0$. -/
theorem besselExitCDFSpectral_mem_Ioo {t : ℝ} (ht : 0 < t) :
    0 < besselExitCDFSpectral t ∧ besselExitCDFSpectral t < 1 := by
  refine ⟨?_, ?_⟩
  · rw [remark_RMK_CDF3 ht, besselExitCDFImage_apply]
    refine mul_pos (by norm_num) ?_
    have hs : Summable fun n : ℕ ↦
        (1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) := by
      refine ((summable_odd_mul_exp_quad (c := 1 / (2 * t)) (by positivity)).mul_left
        (1 / Real.sqrt (2 * Real.pi * t))).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : 1 ≤ 2 * (n : ℝ) + 1 := by linarith
      have hexp : Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) =
          Real.exp (-(1 / (2 * t)) * (2 * (n : ℝ) + 1) ^ 2) := by congr 1; ring
      rw [hexp]; exact le_mul_of_one_le_left (Real.exp_pos _).le h1
    exact hs.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)
  · rw [besselExitCDFSpectral_apply]
    let a : ℕ → ℝ := fun k ↦ Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * t)
    have ha_sum : Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * a k := by
      refine (summable_bessel_spectral_pow ht 0).of_norm_bounded fun k ↦ ?_
      dsimp only [a]
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (Real.exp_pos _), pow_zero, one_mul]
    have ha_anti : StrictAnti a := by
      refine strictAnti_nat_of_succ_lt fun k ↦ ?_
      dsimp only [a]
      refine Real.exp_lt_exp.mpr ?_
      have hk : ((k + 1 : ℕ) : ℝ) ^ 2 < ((k + 1 + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hmul := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right hk (by positivity : 0 < Real.pi ^ 2 / 2)) ht
      linarith
    have hpos := alternating_tsum_pos_of_strictAnti ha_sum ha_anti
    have hneg : (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * a k) = -∑' k : ℕ, (-1 : ℝ) ^ k * a k := by
      rw [← tsum_neg]
      exact tsum_congr fun k ↦ by rw [pow_succ, mul_neg_one, neg_mul]
    change 1 + 2 * (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * a k) < 1
    rw [hneg]; linarith

/-- Mittag-Leffler partial-fraction expansion of the 3D Bessel exit-time Laplace transform for
$\alpha > 0$:
$\frac{\sqrt{2\alpha}}{\sinh(\sqrt{2\alpha})} = 1 + 2\alpha \sum_{n=1}^\infty
\frac{(-1)^n}{\alpha + n^2 \pi^2 / 2}$. -/
theorem bessel_laplace_eq_mittagLeffler {α : ℝ} (hα : 0 < α) :
    Real.sqrt (2 * α) / Real.sinh (Real.sqrt (2 * α)) =
      1 + 2 * α * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) /
        (α + ((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) := by
  set z : ℝ := Real.sqrt (2 * α)
  have hz : z ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hml := (mittagLeffler_csch_via_RBM hz).1
  have hzsq : z ^ 2 = 2 * α := Real.sq_sqrt (by positivity)
  have hcongr : (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) / (z ^ 2 + ((k : ℝ) + 1) ^ 2 * Real.pi ^ 2)) =
      (1 / 2) * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) /
        (α + ((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [hzsq]; push_cast
    have hd1 : 2 * α + ((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 ≠ 0 := by positivity
    have hd2 : α + ((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 2 ≠ 0 := by positivity
    field_simp [hd1, hd2]
  rw [hcongr] at hml
  have hmul : z * (1 / Real.sinh z) = 1 + z ^ 2 * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) /
      (α + ((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) := by
    have h1 : z * (1 / z) = 1 := mul_one_div_cancel hz
    set S : ℝ := ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) / (α + ((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2)
    linear_combination z * hml + h1
  rwa [mul_one_div, hzsq] at hmul

/-- Geometric-series expansion of the 3D Bessel exit-time Laplace transform for $\alpha > 0$:
$\frac{\sqrt{2\alpha}}{\sinh(\sqrt{2\alpha})} =
2 \sqrt{2\alpha} \sum_{n=0}^\infty e^{-(2n+1)\sqrt{2\alpha}}$. -/
theorem bessel_laplace_eq_geometric_tsum {α : ℝ} (hα : 0 < α) :
    Real.sqrt (2 * α) / Real.sinh (Real.sqrt (2 * α)) =
      2 * Real.sqrt (2 * α) * ∑' n : ℕ, Real.exp (-(2 * (n : ℝ) + 1) * Real.sqrt (2 * α)) := by
  set z : ℝ := Real.sqrt (2 * α)
  have hz : 0 < z := Real.sqrt_pos.mpr (by positivity)
  have hr : Real.exp (-2 * z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have htsum : (∑' n : ℕ, Real.exp (-(2 * (n : ℝ) + 1) * z)) =
      Real.exp (-z) / (1 - Real.exp (-2 * z)) := by
    have heq : (fun n : ℕ ↦ Real.exp (-(2 * (n : ℝ) + 1) * z)) =
        fun n : ℕ ↦ Real.exp (-z) * Real.exp (-2 * z) ^ n := by
      ext n; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr, div_eq_mul_inv]
  rw [htsum, Real.sinh_eq]
  have hden1 : 1 - Real.exp (-2 * z) ≠ 0 := sub_ne_zero.mpr hr.ne'
  have hsinh : Real.exp z - Real.exp (-z) ≠ 0 := by
    have : Real.exp (-z) < Real.exp z := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hexp : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp2 : Real.exp (-z) * Real.exp (-z) = Real.exp (-2 * z) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [div_div_eq_mul_div, mul_div_assoc', div_eq_div_iff hsinh hden1]
  linear_combination -2 * z * hexp + 2 * z * hexp2

private lemma tendsto_besselExitCDFSpectral_atTop :
    Tendsto besselExitCDFSpectral atTop (𝓝 1) := by
  let c : ℕ → ℝ := fun k ↦ Real.exp (-((((k + 1 : ℕ) : ℝ) ^ 2 - 1) * Real.pi ^ 2 / 2))
  have hc_sum : Summable c := by
    have hr : Real.exp (-Real.pi ^ 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_gt_three])
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le hr).of_nonneg_of_le
      (fun _ ↦ (Real.exp_pos _).le) fun k ↦ ?_
    dsimp only [c]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 2 * (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 - 1 := by push_cast; nlinarith
    nlinarith [sq_pos_of_pos Real.pi_pos]
  have hexp_lim : Tendsto (fun t : ℝ ↦ 2 * (∑' k : ℕ, c k) * Real.exp (-(Real.pi ^ 2 / 2) * t))
      atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity) :
        -(Real.pi ^ 2 / 2) < 0) tendsto_id)
    simpa using h1.const_mul (2 * ∑' k : ℕ, c k)
  have hsub : Tendsto (fun t : ℝ ↦ besselExitCDFSpectral t - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp_lim
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht1
    rw [besselExitCDFSpectral_apply, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
      abs_of_pos two_pos, ← Real.norm_eq_abs]
    have hexp_bd : ∀ k : ℕ,
        -(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * t ≤
          -((((k + 1 : ℕ) : ℝ) ^ 2 - 1) * Real.pi ^ 2 / 2) + -(Real.pi ^ 2 / 2) * t := fun k ↦ by
      have hsq : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 - 1 := by
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
      have hms : ((k + 1 : ℕ) : ℝ) ^ 2 - 1 ≤ (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * t :=
        le_mul_of_one_le_right hsq ht1
      have hp2 : 0 < Real.pi ^ 2 / 2 := by positivity
      have hm := mul_le_mul_of_nonneg_right hms hp2.le
      linarith
    have hterm_sum : Summable fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) *
        Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * t) := by
      refine (hc_sum.mul_right (Real.exp (-(Real.pi ^ 2 / 2) * t))).of_norm_bounded fun k ↦ ?_
      dsimp only [c]
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (hexp_bd k)
    rw [mul_assoc, ← tsum_mul_right]
    refine mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hterm_sum.norm).trans ?_) zero_le_two
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hterm_sum.norm (hc_sum.mul_right _)
    dsimp only [c]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (hexp_bd k)
  have hadd := hsub.add_const (1 : ℝ)
  rw [zero_add] at hadd
  exact hadd.congr fun t ↦ sub_add_cancel (besselExitCDFSpectral t) 1

private lemma tendsto_besselExitCDFSpectral_zero_right :
    Tendsto besselExitCDFSpectral (𝓝[>] 0) (𝓝 0) := by
  let c : ℕ → ℝ := fun n ↦ Real.exp (-(((2 * (n : ℝ) + 1) ^ 2 - 1) / 2))
  have hc_sum : Summable c := by
    have hr : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le hr).of_nonneg_of_le
      (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
    dsimp only [c]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hker_lim : Tendsto (fun t : ℝ ↦
      (4 * ∑' n : ℕ, c n) * ((1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-1 / (2 * t))))
      (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ ↦ (2 * t)⁻¹) (𝓝[>] 0) atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(by
        simpa using ((continuous_id.const_mul (2 : ℝ)).continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      exact mul_pos two_pos ht0
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hinv
    have hzero : Tendsto (fun t : ℝ ↦
        (1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-1 / (2 * t))) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      dsimp only [Function.comp_def]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _),
        pow_one, show -1 / (2 * t) = -(2 * t)⁻¹ by ring]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [inv_eq_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hsq : (2 * t) ^ 2 ≤ 2 * Real.pi * t := by nlinarith [Real.pi_gt_three]
      exact (Real.le_sqrt_of_sq_le hsq)
    simpa using hzero.const_mul (4 * ∑' n : ℕ, c n)
  refine squeeze_zero_norm' ?_ hker_lim
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  rw [Real.norm_eq_abs, abs_of_pos (besselExitCDFSpectral_mem_Ioo ht0).1,
    remark_RMK_CDF3 ht0, besselExitCDFImage_apply]
  have hs1 : Summable fun n : ℕ ↦
      (1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t)) := by
    refine (hc_sum.mul_right
      ((1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-1 / (2 * t)))).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    dsimp only [c]
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : 0 ≤ (2 * (n : ℝ) + 1) ^ 2 - 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : ((2 * (n : ℝ) + 1) ^ 2 - 1) / 2 ≤ ((2 * (n : ℝ) + 1) ^ 2 - 1) / (2 * t) :=
      div_le_div_of_nonneg_left hsq (by positivity) (by linarith)
    have hid : -(((2 * (n : ℝ) + 1) ^ 2 - 1) / (2 * t)) + -1 / (2 * t) =
        -(2 * (n : ℝ) + 1) ^ 2 / (2 * t) := by ring
    linarith
  calc 4 * ∑' n : ℕ, (1 / Real.sqrt (2 * Real.pi * t)) *
        Real.exp (-(2 * (n : ℝ) + 1) ^ 2 / (2 * t))
      ≤ 4 * ∑' n : ℕ, c n *
        ((1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-1 / (2 * t))) := by
        refine mul_le_mul_of_nonneg_left
          (Summable.tsum_le_tsum (fun n ↦ ?_) hs1 (hc_sum.mul_right _)) (by norm_num)
        dsimp only [c]
        rw [mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hsq : 0 ≤ (2 * (n : ℝ) + 1) ^ 2 - 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have hdiv : ((2 * (n : ℝ) + 1) ^ 2 - 1) / 2 ≤ ((2 * (n : ℝ) + 1) ^ 2 - 1) / (2 * t) :=
          div_le_div_of_nonneg_left hsq (by positivity) (by linarith)
        have hid : -(((2 * (n : ℝ) + 1) ^ 2 - 1) / (2 * t)) + -1 / (2 * t) =
            -(2 * (n : ℝ) + 1) ^ 2 / (2 * t) := by ring
        linarith
    _ = (4 * ∑' n : ℕ, c n) *
        ((1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-1 / (2 * t))) := by
        rw [tsum_mul_right, ← mul_assoc]

/-- Tail integral of `besselExitDensitySpectral` over $(t, \infty)$ equals $1 - F_{H_1}(t)$ for
every $t > 0$. -/
theorem setIntegral_Ioi_besselExitDensitySpectral {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi t, besselExitDensitySpectral s = 1 - besselExitCDFSpectral t := by
  exact integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_besselExitCDFSpectral ht).continuousAt.continuousWithinAt
    (fun s hs ↦ hasDerivAt_besselExitCDFSpectral (ht.trans hs))
    (fun s hs ↦ (besselExitDensitySpectral_pos (ht.trans hs)).le)
    tendsto_besselExitCDFSpectral_atTop

/-- Total integral $\int_0^\infty f_{H_1}(s)\,ds = 1$, confirming that `besselExitDensitySpectral`
is a normalized probability density on $(0, \infty)$. -/
theorem setIntegral_Ioi_zero_besselExitDensitySpectral :
    ∫ s in Ioi (0 : ℝ), besselExitDensitySpectral s = 1 := by
  let g : ℝ → ℝ := fun s ↦ if 0 < s then besselExitCDFSpectral s else 0
  have hg0 : g 0 = 0 := by simp only [g, lt_irrefl, ↓reduceIte]
  have hcont : ContinuousWithinAt g (Ici 0) 0 := by
    change Tendsto g (𝓝[Ici 0] 0) (𝓝 (g 0))
    rw [show Ici (0 : ℝ) = {0} ∪ Ioi 0 by ext u; simp [le_iff_eq_or_lt, eq_comm],
      nhdsWithin_union, Filter.tendsto_sup]
    refine ⟨by rw [nhdsWithin_singleton]; exact tendsto_pure_nhds g 0, ?_⟩
    rw [hg0]
    exact tendsto_besselExitCDFSpectral_zero_right.congr'
      (by filter_upwards [self_mem_nhdsWithin] with s hs
          have hs0 : 0 < s := hs
          simp only [g, hs0, ↓reduceIte])
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt g (besselExitDensitySpectral s) s := fun s hs ↦ by
    refine (hasDerivAt_besselExitCDFSpectral hs).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with u hu
    have hu0 : 0 < u := hu
    simp only [g, hu0, ↓reduceIte]
  have hlim : Tendsto g atTop (𝓝 1) := by
    refine tendsto_besselExitCDFSpectral_atTop.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
    simp only [g, hs, ↓reduceIte]
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv
    (fun s hs ↦ (besselExitDensitySpectral_pos hs).le) hlim
  rwa [hg0, sub_zero] at hint


private lemma continuousOn_besselExitDensitySpectral :
    ContinuousOn besselExitDensitySpectral (Ioi 0) := by
  intro s hs
  have ht2 : 0 < s / 2 := half_pos hs
  have hcont_u : ContinuousOn (fun u : ℝ ↦ 2 * ∑' k : ℕ, (-1 : ℝ) ^ k *
      (((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) *
      Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * u)) (Ioi (s / 2)) := by
    refine ContinuousOn.const_mul ?_ 2
    refine continuousOn_tsum (fun k ↦ by fun_prop)
      ((summable_bessel_spectral_pow ht2 2).mul_left (Real.pi ^ 2 / 2)) fun k u hu ↦ ?_
    have hu_le : s / 2 ≤ u := le_of_lt hu
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * u) ≤
        Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * (s / 2)) :=
      Real.exp_le_exp.mpr (by
        have hc : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2 := by positivity
        nlinarith)
    calc (((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) *
          Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * u)
        ≤ (((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) *
          Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * (s / 2)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (Real.pi ^ 2 / 2) * (((k + 1 : ℕ) : ℝ) ^ 2 *
          Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * (s / 2))) := by ring
  exact (((hcont_u s (by simp; linarith)).congr_of_eventuallyEq
    (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs)] with u hu
        exact besselExitDensitySpectral_eq_tsum_succ hu)
    (besselExitDensitySpectral_eq_tsum_succ hs)).continuousAt
    (Ioi_mem_nhds (half_lt_self hs))).continuousWithinAt

/-- Integrability of `besselExitDensitySpectral` on $(0, \infty)$. -/
theorem integrableOn_besselExitDensitySpectral_Ioi_zero :
    IntegrableOn besselExitDensitySpectral (Ioi 0) := by
  let G : ℝ → ℝ := fun s ↦ if 0 < s then besselExitCDFSpectral s else 0
  have hG0 : G 0 = 0 := by simp only [G, lt_irrefl, ↓reduceIte]
  have hG_cont : ContinuousWithinAt G (Ici 0) 0 := by
    change Tendsto G (𝓝[Ici 0] 0) (𝓝 (G 0))
    rw [show Ici (0 : ℝ) = {0} ∪ Ioi 0 by ext u; simp [le_iff_eq_or_lt, eq_comm],
      nhdsWithin_union, Filter.tendsto_sup]
    refine ⟨by rw [nhdsWithin_singleton]; exact tendsto_pure_nhds G 0, ?_⟩
    rw [hG0]
    exact tendsto_besselExitCDFSpectral_zero_right.congr'
      (by filter_upwards [self_mem_nhdsWithin] with s hs
          have hs0 : 0 < s := hs
          simp only [G, hs0, ↓reduceIte])
  have hG_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt G (besselExitDensitySpectral s) s :=
    fun s hs ↦ (hasDerivAt_besselExitCDFSpectral hs).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hs] with u hu
          have hu0 : 0 < u := hu
          simp only [G, hu0, ↓reduceIte])
  have hG_lim : Tendsto G atTop (𝓝 1) :=
    tendsto_besselExitCDFSpectral_atTop.congr'
      (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
          simp only [G, hs, ↓reduceIte])
  exact integrableOn_Ioi_deriv_of_nonneg hG_cont hG_deriv
    (fun s hs ↦ (besselExitDensitySpectral_pos hs).le) hG_lim

/-- Cumulative integral $\int_0^t f_{H_1}(s)\,ds = F_{H_1}(t)$ for all $t > 0$. -/
theorem setIntegral_Ioc_zero_besselExitDensitySpectral {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioc 0 t, besselExitDensitySpectral s = besselExitCDFSpectral t := by
  have hint := integrableOn_besselExitDensitySpectral_Ioi_zero
  have hsplit : Ioi (0 : ℝ) = Ioc 0 t ∪ Ioi t := (Ioc_union_Ioi_eq_Ioi ht.le).symm
  have hdisj : Disjoint (Ioc 0 t) (Ioi t) := Ioc_disjoint_Ioi le_rfl
  have hall := setIntegral_Ioi_zero_besselExitDensitySpectral
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
    (hint.mono_set (Ioi_subset_Ioi ht.le)), setIntegral_Ioi_besselExitDensitySpectral ht] at hall
  linarith

/-- Direct Laplace transform of `besselExitDensitySpectral` on $(0, \infty)$ for all $\alpha > 0$:
$\int_0^\infty e^{-\alpha s} f_{H_1}(s)\,ds = \frac{\sqrt{2\alpha}}{\sinh(\sqrt{2\alpha})}$. -/
theorem setIntegral_Ioi_exp_mul_besselExitDensitySpectral {α : ℝ} (hα : 0 < α) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-α * s) * besselExitDensitySpectral s =
      Real.sqrt (2 * α) / Real.sinh (Real.sqrt (2 * α)) := by
  let g : ℝ → ℝ := fun s ↦ if 0 < s then Real.exp (-α * s) * besselExitCDFSpectral s else 0
  have hg0 : g 0 = 0 := by simp only [g, lt_irrefl, ↓reduceIte]
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 := by
    change Tendsto g (𝓝[Ici 0] 0) (𝓝 (g 0))
    rw [show Ici (0 : ℝ) = {0} ∪ Ioi 0 by ext u; simp [le_iff_eq_or_lt, eq_comm],
      nhdsWithin_union, Filter.tendsto_sup]
    refine ⟨by rw [nhdsWithin_singleton]; exact tendsto_pure_nhds g 0, ?_⟩
    rw [hg0]
    have hexp_cont : Continuous fun s : ℝ ↦ Real.exp (-α * s) := by fun_prop
    have hexp0 : Tendsto (fun s : ℝ ↦ Real.exp (-α * s)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (hexp_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using (hexp0.mul tendsto_besselExitCDFSpectral_zero_right).congr'
      (by filter_upwards [self_mem_nhdsWithin] with s hs
          have hs0 : 0 < s := hs
          simp only [g, hs0, ↓reduceIte])
  have hg_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt g
      ((-α * Real.exp (-α * s) * besselExitCDFSpectral s) +
        Real.exp (-α * s) * besselExitDensitySpectral s) s := fun s hs ↦ by
    have hexp_d : HasDerivAt (fun u : ℝ ↦ Real.exp (-α * u)) (-α * Real.exp (-α * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-α)).exp
    exact (hexp_d.mul (hasDerivAt_besselExitCDFSpectral hs)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hs] with u hu
          have hu0 : 0 < u := hu
          simp only [g, Pi.mul_apply, hu0, ↓reduceIte])
  have hf_int := integrableOn_besselExitDensitySpectral_Ioi_zero
  have h1_int : IntegrableOn
      (fun s : ℝ ↦ -α * Real.exp (-α * s) * besselExitCDFSpectral s) (Ioi 0) := by
    have hexp_int : IntegrableOn (fun s : ℝ ↦ α * Real.exp (-α * s)) (Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi hα).const_mul α
    refine hexp_int.mono' ?_ ?_
    · have hcont_cdf : ContinuousOn besselExitCDFSpectral (Ioi 0) :=
        fun s hs ↦ (hasDerivAt_besselExitCDFSpectral hs).continuousAt.continuousWithinAt
      have hexp_cont : ContinuousOn (fun s : ℝ ↦ -α * Real.exp (-α * s)) (Ioi 0) :=
        (by fun_prop : Continuous fun s : ℝ ↦ -α * Real.exp (-α * s)).continuousOn
      exact (hexp_cont.mul hcont_cdf).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hb := besselExitCDFSpectral_mem_Ioo hs
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hα,
        abs_of_pos (Real.exp_pos _), abs_of_pos hb.1]
      exact mul_le_of_le_one_right (by positivity) hb.2.le
  have h2_int : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-α * s) * besselExitDensitySpectral s) (Ioi 0) := by
    have hexp_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-α * s)) (Ioi 0) :=
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-α * s)).continuousOn
    refine hf_int.mono'
      ((hexp_cont.mul continuousOn_besselExitDensitySpectral).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hf_pos := besselExitDensitySpectral_pos hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hf_pos]
    have hexp1 : Real.exp (-α * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.le])
    exact mul_le_of_le_one_left hf_pos.le hexp1
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun s : ℝ ↦ Real.exp (-α * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id)
    simpa using (hexp_lim.mul tendsto_besselExitCDFSpectral_atTop).congr'
      (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
          simp only [g, hs, ↓reduceIte])
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv (h1_int.add h2_int) hg_lim
  rw [hg0, sub_zero, integral_add h1_int h2_int] at hibp
  have heq_int : ∫ s in Ioi (0 : ℝ), Real.exp (-α * s) * besselExitDensitySpectral s =
      ∫ s in Ioi (0 : ℝ), α * Real.exp (-α * s) * besselExitCDFSpectral s := by
    have hneg : ∫ s in Ioi (0 : ℝ), -α * Real.exp (-α * s) * besselExitCDFSpectral s =
        -(∫ s in Ioi (0 : ℝ), α * Real.exp (-α * s) * besselExitCDFSpectral s) := by
      rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
    linarith
  rw [heq_int, bessel_laplace_eq_mittagLeffler hα]
  let F : ℕ → ℝ → ℝ := fun k s ↦
    (2 * α * (-1 : ℝ) ^ (k + 1)) *
      Real.exp (-(α + ((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * s)
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioi (0 : ℝ))) := fun k ↦
    (integrableOn_exp_neg_mul_Ioi (by positivity)).const_mul _
  have hF_sum : Summable fun k : ℕ ↦ ∫ s in Ioi (0 : ℝ), ‖F k s‖ := by
    have hp : Summable fun k : ℕ ↦ (4 * α / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
      refine Summable.mul_left _ ?_
      have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      rw [← summable_nat_add_iff 1] at h
      simpa [one_div] using h
    refine hp.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    let lam : ℝ := α + ((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2
    have hlam : 0 < lam := by dsimp [lam]; positivity
    have hnorm : ∀ s : ℝ, ‖F k s‖ = 2 * α * Real.exp (-lam * s) := fun s ↦ by
      dsimp only [F, lam]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity), abs_pow, abs_neg,
        abs_one, one_pow, mul_one, abs_of_pos (Real.exp_pos _)]
    simp_rw [hnorm]
    rw [integral_const_mul, integral_Ioi_exp_neg_mul hlam, one_div]
    have hinv : lam⁻¹ ≤ 2 / (((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2) := by
      rw [inv_eq_one_div]
      exact (div_le_div_iff₀ hlam (by positivity)).mpr (by dsimp [lam]; linarith)
    calc (2 * α) * lam⁻¹
        ≤ (2 * α) * (2 / (((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (4 * α / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
          push_cast; field_simp [Real.pi_ne_zero]; ring
  have hexp_one : ∫ s in Ioi (0 : ℝ), α * Real.exp (-α * s) = 1 := by
    rw [integral_const_mul, integral_Ioi_exp_neg_mul hα, one_div, mul_inv_cancel₀ hα.ne']
  have hcdf_eq : EqOn (fun s : ℝ ↦ α * Real.exp (-α * s) * besselExitCDFSpectral s)
      (fun s : ℝ ↦ α * Real.exp (-α * s) + ∑' k : ℕ, F k s) (Ioi 0) := fun s _ ↦ by
    dsimp only
    rw [besselExitCDFSpectral_apply, mul_add, mul_one]
    congr 1
    rw [← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [F]
    have hexp : Real.exp (-α * s) *
          Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * s) =
        Real.exp (-(α + ((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination 2 * α * (-1 : ℝ) ^ (k + 1) * hexp
  have hexp_int : IntegrableOn (fun s : ℝ ↦ α * Real.exp (-α * s)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi hα).const_mul α
  have htsum_int : IntegrableOn (fun s : ℝ ↦ ∑' k : ℕ, F k s) (Ioi 0) := by
    have htot : IntegrableOn (fun s : ℝ ↦ α * Real.exp (-α * s) * besselExitCDFSpectral s)
        (Ioi 0) :=
      h1_int.neg.congr_fun (fun s _ ↦ by simp) measurableSet_Ioi
    exact (htot.sub hexp_int).congr_fun (fun s hs ↦ by
      simp only [Pi.sub_apply]
      linarith [hcdf_eq hs]) measurableSet_Ioi
  rw [setIntegral_congr_fun measurableSet_Ioi hcdf_eq, integral_add hexp_int htsum_int,
    hexp_one, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  dsimp only [F]
  rw [integral_const_mul, integral_Ioi_exp_neg_mul (by positivity)]
  ring

/-- Probabilistic cumulative distribution formulas for `bessel3DExitTime W`: for any filtered
independent 3D Brownian motion `W` started at `0` with continuous paths and any `t > 0`, the
probability $\mathbb{P}(H_1 \le t)$ equals both `besselExitCDFSpectral t` and
`besselExitCDFImage t`. -/
theorem probReal_bessel3DExitTime_le_eq {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ i : Fin 3, ∀ ω : Ω, Continuous (W i · ω))
    (h0 : ∀ i : Fin 3, ∀ ω : Ω, W i 0 ω = 0)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | (((bessel3DExitTime W ω).untopD 0 : ℝ≥0) : ℝ) ≤ t} = besselExitCDFSpectral t ∧
      P.real {ω | (((bessel3DExitTime W ω).untopD 0 : ℝ≥0) : ℝ) ≤ t} = besselExitCDFImage t := by
  have := hW.isProbabilityMeasure
  let H : Ω → ℝ≥0 := fun ω ↦ (bessel3DExitTime W ω).untopD 0
  have hH_meas : Measurable H :=
    (WithTop.measurable_untopD 0).comp
      (isStoppingTime_bessel3DExitTime ℱ hW.2.2.1 hcont).measurable'
  let μ : Measure ℝ≥0 := P.map H
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hH_meas.aemeasurable).mpr inferInstance
  let νℝ : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun s ↦ ENNReal.ofReal (besselExitDensitySpectral s))
  have hf_aemeas : AEMeasurable (fun s ↦ ENNReal.ofReal (besselExitDensitySpectral s))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (continuousOn_besselExitDensitySpectral.aestronglyMeasurable measurableSet_Ioi).aemeasurable
  have hf_nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] besselExitDensitySpectral := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (besselExitDensitySpectral_pos hs).le
  have : IsProbabilityMeasure νℝ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrableOn_besselExitDensitySpectral_Ioi_zero
        hf_nonneg,
      setIntegral_Ioi_zero_besselExitDensitySpectral, ENNReal.ofReal_one]⟩
  let ν : Measure ℝ≥0 := νℝ.map Real.toNNReal
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr inferInstance
  have hμ_eq_ν : μ = ν := by
    refine TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [TauCeti.laplaceTransform_zero]
    · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hμ_lt : TauCeti.laplaceTransform μ (n : ℝ) =
          Real.sqrt (2 * (n : ℝ)) / Real.sinh (Real.sqrt (2 * (n : ℝ))) := by
        rw [TauCeti.laplaceTransform_apply, integral_map hH_meas.aemeasurable (by fun_prop)]
        simpa only [H, neg_mul] using bessel3D_exitTime_laplace hW hcont h0 hn_pos
      have hν_lt : TauCeti.laplaceTransform ν (n : ℝ) =
          Real.sqrt (2 * (n : ℝ)) / Real.sinh (Real.sqrt (2 * (n : ℝ))) := by
        rw [TauCeti.laplaceTransform_apply,
          integral_map measurable_real_toNNReal.aemeasurable (by fun_prop),
          integral_withDensity_eq_integral_toReal_smul₀ hf_aemeas
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        rw [← setIntegral_Ioi_exp_mul_besselExitDensitySpectral hn_pos]
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        have hs0 : 0 < s := hs
        rw [ENNReal.toReal_ofReal (besselExitDensitySpectral_pos hs0).le, smul_eq_mul,
          Real.coe_toNNReal s hs0.le]
        ring_nf
      exact hμ_lt.trans hν_lt.symm
  let t₀ : ℝ≥0 := ⟨t, ht.le⟩
  have hpre_H : {ω | ((H ω : ℝ≥0) : ℝ) ≤ t} = H ⁻¹' Iic t₀ := by
    ext ω
    change ((H ω : ℝ≥0) : ℝ) ≤ (t₀ : ℝ) ↔ H ω ≤ t₀
    exact NNReal.coe_le_coe
  have hpre_nn : Real.toNNReal ⁻¹' Iic t₀ ∩ Ioi (0 : ℝ) = Ioc 0 t := by
    ext s
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨hle, hs0⟩
      refine ⟨hs0, ?_⟩
      have h1 : (Real.toNNReal s : ℝ) ≤ (t₀ : ℝ) := NNReal.coe_le_coe.mpr hle
      rwa [Real.coe_toNNReal s hs0.le] at h1
    · rintro ⟨hs0, hst⟩
      refine ⟨?_, hs0⟩
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs0.le]
      exact hst
  have hcdf : P.real {ω | ((H ω : ℝ≥0) : ℝ) ≤ t} = besselExitCDFSpectral t := by
    rw [hpre_H, measureReal_def, ← Measure.map_apply hH_meas measurableSet_Iic]
    change (μ (Iic t₀)).toReal = besselExitCDFSpectral t
    rw [hμ_eq_ν, Measure.map_apply measurable_real_toNNReal measurableSet_Iic,
      withDensity_apply _ (measurable_real_toNNReal measurableSet_Iic),
      Measure.restrict_restrict (measurable_real_toNNReal measurableSet_Iic), hpre_nn,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_besselExitDensitySpectral_Ioi_zero.mono_set Ioc_subset_Ioi_self)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            exact (besselExitDensitySpectral_pos hs.1).le),
      ENNReal.toReal_ofReal (by
        rw [setIntegral_Ioc_zero_besselExitDensitySpectral ht]
        exact (besselExitCDFSpectral_mem_Ioo ht).1.le),
      setIntegral_Ioc_zero_besselExitDensitySpectral ht]
  exact ⟨hcdf, hcdf.trans (remark_RMK_CDF3 ht)⟩

/-- Survival probability series for `bessel3DExitTime W`: for any filtered independent 3D Brownian
motion `W` started at `0` with continuous paths and any `t > 0`,
$\mathbb{P}(H_1 > t) = 2 \sum_{n=1}^\infty (-1)^{n+1} e^{-n^2 \pi^2 t / 2}$. -/
theorem probReal_bessel3DExitTime_gt_eq {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ i : Fin 3, ∀ ω : Ω, Continuous (W i · ω))
    (h0 : ∀ i : Fin 3, ∀ ω : Ω, W i 0 ω = 0)
    {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | (t : WithTop ℝ≥0) < bessel3DExitTime W ω} =
      2 * ∑' k : ℕ, (-1 : ℝ) ^ k *
        Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * (t : ℝ)) := by
  have := hW.isProbabilityMeasure
  let H : Ω → ℝ≥0 := fun ω ↦ (bessel3DExitTime W ω).untopD 0
  have hH_meas : Measurable H :=
    (WithTop.measurable_untopD 0).comp
      (isStoppingTime_bessel3DExitTime ℱ hW.2.2.1 hcont).measurable'
  have hae : ({ω | (t : WithTop ℝ≥0) < bessel3DExitTime W ω} : Set Ω) =ᵐ[P]
      ({ω | ((H ω : ℝ≥0) : ℝ) ≤ (t : ℝ)} : Set Ω)ᶜ := by
    filter_upwards [ae_bessel3DExitTime_lt_top_of_filtered hW] with ω hfin
    cases hval : bessel3DExitTime W ω with
    | top => exact absurd hval hfin.ne
    | coe u =>
      have huntop : H ω = u := by dsimp [H]; rw [hval]; rfl
      simp only [mem_ofPred_eq, mem_compl_iff, huntop, WithTop.coe_lt_coe,
        NNReal.coe_le_coe, not_le]
  have hmeas_le : MeasurableSet ({ω | ((H ω : ℝ≥0) : ℝ) ≤ (t : ℝ)} : Set Ω) := by
    have : {ω | ((H ω : ℝ≥0) : ℝ) ≤ (t : ℝ)} = H ⁻¹' Iic t := by
      ext ω
      change ((H ω : ℝ≥0) : ℝ) ≤ (t : ℝ) ↔ H ω ≤ t
      exact NNReal.coe_le_coe
    rw [this]
    exact hH_meas measurableSet_Iic
  rw [measureReal_congr hae, probReal_compl_eq_one_sub hmeas_le,
    (probReal_bessel3DExitTime_le_eq hW hcont h0 (NNReal.coe_pos.mpr ht)).1,
    besselExitCDFSpectral_apply]
  have hneg : (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) *
        Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * (t : ℝ))) =
      -∑' k : ℕ, (-1 : ℝ) ^ k *
        Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * (t : ℝ)) := by
    rw [← tsum_neg]
    exact tsum_congr fun k ↦ by rw [pow_succ, mul_neg_one]; ring
  rw [hneg]; ring

end Papers.arxiv_2303_05942

end
end
