module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anani Kwassi, "Analytical approximations in
   short times of exact operational solutions to reaction diffusion problems on bounded
   intervals", arXiv:2305.12911, https://arxiv.org/abs/2305.12911. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2305_12911.Problem
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Example 6.1: Tent-Initial-Datum Dirichlet Problem and Fourier Series Solution

Formalization under standard Lean axioms of the tent-initial-datum Dirichlet heat problem
from Section 6.1 (Example 6.1, eqs. 44--47, 49) of Anani Kwassi (2023), covering:

1. **Tent initial datum and admissibility** (eqs. 44--46): piecewise-linear tent initial datum
   `tentPhi l u₀` and its `l = 10`, `u₀ = 5` specialization `tentPhi10`, endpoint/midpoint
   evaluations, global continuity `continuous_tentPhi`, and `IsAdmissibleParams` verification.
2. **Fourier sine series solution and full time-domain IBVP** (eqs. 47, 49): series definitions
   `tentSeries` and `tentSeries10`, uniform summability `summable_tentSeries`, term-by-term
   time and second-order spatial differentiation (`tentSeries_satisfies_PDE`), Dirichlet boundary
   conditions (`tentSeries_left_eq_zero`, `tentSeries_right_eq_zero`), symmetric Dini Fourier
   convergence to `tentPhi` at `t = 0` (`tentSeries_initial_eq`), and full `IsReactionDiffusionBVP`
   verification (`isReactionDiffusionBVP_tentSeries`, `isReactionDiffusionBVP_tentSeries10`).

The Laplace-domain operational solution (eqs. 48, 50--51), operational matching, and short-time
`erf` / boundary-derivative limits (eqs. 52--55) are formalized in the companion module
`Papers/arxiv_2305_12911/ExampleTentShortTime.lean`.

## Main declarations

* `Papers.arxiv_2305_12911.tentPhi`, `Papers.arxiv_2305_12911.tentPhi10`,
  `Papers.arxiv_2305_12911.continuous_tentPhi`: tent initial datum, specialization, and global
  continuity.
* `Papers.arxiv_2305_12911.tentSeries`, `Papers.arxiv_2305_12911.tentSeries10`,
  `Papers.arxiv_2305_12911.summable_tentSeries`: Fourier sine series solution and summability.
* `Papers.arxiv_2305_12911.tentSeries_satisfies_PDE`,
  `Papers.arxiv_2305_12911.tentSeries_initial_eq`,
  `Papers.arxiv_2305_12911.isReactionDiffusionBVP_tentSeries`,
  `Papers.arxiv_2305_12911.isReactionDiffusionBVP_tentSeries10`: PDE, initial condition, and
  full time-domain Dirichlet IBVP verification.

## Source correspondence

* Compiled `template.tex`, Section 6 (`\label{sec:6}`,
  Example 6.1, eqs. 44--47, 49), `arXiv:2305.12911`.

## Formalization Notes

None in eqs. 44--47, 49 (see `Papers/arxiv_2305_12911/ExampleTentShortTime.lean` for eq. 55).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_12911

open Filter MeasureTheory Real Set
open scoped Topology

/-! ### Section 1: Tent Initial Datum and Admissibility -/

/-- Tent initial datum `\varphi(x)` on `[0, l]` with peak height `u₀ / 2` at `x = l / 2`. -/
def tentPhi (l u₀ x : ℝ) : ℝ :=
  if x ≤ l / 2 then (x / l) * u₀ else ((l - x) / l) * u₀

/-- Unfolding lemma for `tentPhi`. -/
theorem tentPhi_def (l u₀ x : ℝ) :
    tentPhi l u₀ x = if x ≤ l / 2 then (x / l) * u₀ else ((l - x) / l) * u₀ :=
  rfl

/-- Evaluation of `tentPhi` at the left endpoint `x = 0` for `0 ≤ l`. -/
@[simp]
theorem tentPhi_zero (l u₀ : ℝ) (hl : 0 ≤ l) : tentPhi l u₀ 0 = 0 := by
  have hle : (0 : ℝ) ≤ l / 2 := div_nonneg hl zero_le_two
  simp [tentPhi_def, hle]

/-- Evaluation of `tentPhi` at the midpoint `x = l / 2` for `l ≠ 0`. -/
@[simp]
theorem tentPhi_half (l u₀ : ℝ) (hl : l ≠ 0) : tentPhi l u₀ (l / 2) = u₀ / 2 := by
  rw [tentPhi_def]
  split_ifs with h
  · field_simp [hl]
  · exact (h le_rfl).elim

/-- Evaluation of `tentPhi` at the right endpoint `x = l` for `0 < l`. -/
@[simp]
theorem tentPhi_right (l u₀ : ℝ) (hl : 0 < l) : tentPhi l u₀ l = 0 := by
  have hgt : ¬ (l ≤ l / 2) := by linarith
  simp [tentPhi_def, hgt]

/-- Continuous tent initial datum `tentPhi l u₀` on `ℝ`. -/
theorem continuous_tentPhi (l u₀ : ℝ) : Continuous (tentPhi l u₀) := by
  have heq : tentPhi l u₀ = fun x : ℝ ↦ ((l / 2 - |x - l / 2|) / l) * u₀ := by
    ext x
    rw [tentPhi_def]
    split_ifs with hx
    · rw [abs_of_nonpos (sub_nonpos.mpr hx)]
      ring_nf
    · have hx' : l / 2 < x := lt_of_not_ge hx
      rw [abs_of_pos (sub_pos.mpr hx')]
      ring_nf
  rw [heq]
  fun_prop

/-- Specialized tent initial datum `\varphi(x)` for Example 6.1 (`l = 10`, `u₀ = 5`). -/
def tentPhi10 (x : ℝ) : ℝ := tentPhi 10 5 x

/-- Unfolding lemma for `tentPhi10`. -/
theorem tentPhi10_def (x : ℝ) : tentPhi10 x = tentPhi 10 5 x :=
  rfl

/-- Evaluation of `tentPhi10` on the left half `x ≤ 5`. -/
@[simp]
theorem tentPhi10_le {x : ℝ} (hx : x ≤ 5) : tentPhi10 x = (1 / 2 : ℝ) * x := by
  rw [tentPhi10_def, tentPhi_def]
  split_ifs with h
  · ring
  · linarith

/-- Evaluation of `tentPhi10` on the right half `5 < x`. -/
@[simp]
theorem tentPhi10_gt {x : ℝ} (hx : 5 < x) : tentPhi10 x = 5 - (1 / 2 : ℝ) * x := by
  rw [tentPhi10_def, tentPhi_def]
  split_ifs with h
  · linarith
  · ring

/-- Evaluation of `tentPhi10` at `x = 0`. -/
theorem tentPhi10_zero : tentPhi10 0 = 0 := by
  simp [tentPhi10_le]

/-- Evaluation of `tentPhi10` at `x = 5`. -/
theorem tentPhi10_five : tentPhi10 5 = 5 / 2 := by
  rw [tentPhi10_le le_rfl]
  norm_num

/-- Evaluation of `tentPhi10` at `x = 10`. -/
@[simp]
theorem tentPhi10_ten : tentPhi10 10 = 0 := by
  rw [tentPhi10_gt (by norm_num)]
  norm_num

/-- Continuity of `tentPhi10` on `ℝ`. -/
theorem continuous_tentPhi10 : Continuous tentPhi10 :=
  continuous_tentPhi 10 5

/-- Parameter admissibility for the homogeneous Dirichlet heat problem on `[0, l]`. -/
theorem isAdmissibleParams_tent {a l : ℝ} (ha : 0 < a) (hl : 0 < l) :
    IsAdmissibleParams (ReactionDiffusionParams.dirichlet a 0 0 l) :=
  isAdmissibleParams_dirichlet ha le_rfl hl

/-- Parameter admissibility for Example 6.1 (`a = 1 / 2`, `b = 0`, `l₁ = 0`, `l₂ = 10`). -/
theorem isAdmissibleParams_tent10 :
    IsAdmissibleParams (ReactionDiffusionParams.dirichlet (1 / 2) 0 0 10) :=
  isAdmissibleParams_dirichlet (by norm_num) le_rfl (by norm_num)

/-! ### Section 2: Fourier Sine Series Solution (Eqs. 47 and 49) -/

/-- Fourier sine series solution `u(x, t)` for the tent-initial-datum Dirichlet problem on
`[0, l]`. -/
def tentSeries (a l u₀ x t : ℝ) : ℝ :=
  (4 * u₀ / Real.pi ^ 2) * ∑' k : ℕ,
    ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) *
      Real.exp (-(a ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2) * t) *
      Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / l)

/-- Unfolding lemma for `tentSeries`. -/
theorem tentSeries_def (a l u₀ x t : ℝ) :
    tentSeries a l u₀ x t =
      (4 * u₀ / Real.pi ^ 2) * ∑' k : ℕ,
        ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) *
          Real.exp (-(a ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2) * t) *
          Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / l) :=
  rfl

/-- Specialized Fourier sine series solution `u(x, t)` for Example 6.1 (`a = 1 / 2`, `l = 10`,
`u₀ = 5`). -/
def tentSeries10 (x t : ℝ) : ℝ := tentSeries (1 / 2) 10 5 x t

/-- Unfolding lemma for `tentSeries10`. -/
theorem tentSeries10_def (x t : ℝ) : tentSeries10 x t = tentSeries (1 / 2) 10 5 x t :=
  rfl

/-- Closed-form series expansion of `tentSeries10` matching eq. (49). -/
theorem tentSeries10_eq (x t : ℝ) :
    tentSeries10 x t =
      (20 / Real.pi ^ 2) * ∑' k : ℕ,
        ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) *
          Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 400) * t) *
          Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / 10) := by
  rw [tentSeries10_def, tentSeries_def]
  congr 1
  · ring
  · refine tsum_congr fun k ↦ ?_
    ring_nf

/-- Summability of `1 / (2 k + 1)^2` over `k : ℕ`. -/
theorem summable_inv_two_mul_add_one_sq :
    Summable (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ 2) := by
  have hshift : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
    have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr one_lt_two
    have hp1 : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mpr hp
    refine hp1.congr fun k ↦ ?_
    push_cast
    rw [one_div]
    norm_cast
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hshift
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 1 := by linarith
  exact one_div_le_one_div_of_le (sq_pos_of_pos hk1) (sq_le_sq' (by linarith) hk2)

/-- Absolute and ordinary summability of the Fourier sine series `tentSeries` for all `t ≥ 0`. -/
theorem summable_tentSeries (a l x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun k : ℕ ↦
      ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) *
        Real.exp (-(a ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2) * t) *
        Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / l)) := by
  refine Summable.of_norm_bounded summable_inv_two_mul_add_one_sq fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ 2),
    abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(a ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht)
  have hsin : |Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / l)| ≤ 1 := Real.abs_sin_le_one _
  calc (1 / (2 * (k : ℝ) + 1) ^ 2) *
        Real.exp (-(a ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2) * t) *
        |Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / l)|
      ≤ (1 / (2 * (k : ℝ) + 1) ^ 2) * 1 * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hsin
          (abs_nonneg _) (by positivity)
    _ = 1 / (2 * (k : ℝ) + 1) ^ 2 := by ring

/-- Left Dirichlet boundary condition `tentSeries a l u₀ 0 t = 0`. -/
@[simp]
theorem tentSeries_left_eq_zero (a l u₀ t : ℝ) : tentSeries a l u₀ 0 t = 0 := by
  simp [tentSeries_def]

/-- Right Dirichlet boundary condition `tentSeries a l u₀ l t = 0` for `l ≠ 0`. -/
@[simp]
theorem tentSeries_right_eq_zero (a : ℝ) {l : ℝ} (hl : l ≠ 0) (u₀ t : ℝ) :
    tentSeries a l u₀ l t = 0 := by
  rw [tentSeries_def]
  have hzero : ∀ k : ℕ,
      ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) *
        Real.exp (-(a ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2) * t) *
        Real.sin ((2 * (k : ℝ) + 1) * Real.pi * l / l) = 0 := fun k ↦ by
    have harg : (2 * (k : ℝ) + 1) * Real.pi * l / l = ((2 * k + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast
      field_simp [hl]
    rw [harg, Real.sin_nat_mul_pi, mul_zero]
  simp_rw [hzero]
  simp

/-- Left Dirichlet boundary condition `tentSeries10 0 t = 0`. -/
@[simp]
theorem tentSeries10_zero (t : ℝ) : tentSeries10 0 t = 0 :=
  tentSeries_left_eq_zero (1 / 2) 10 5 t

/-- Right Dirichlet boundary condition `tentSeries10 10 t = 0`. -/
@[simp]
theorem tentSeries10_ten (t : ℝ) : tentSeries10 10 t = 0 :=
  tentSeries_right_eq_zero (1 / 2) (by norm_num) 5 t

private lemma exp_neg_le_inv {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 1 / y := by
  have h1 : y ≤ Real.exp y := le_trans (by linarith) (Real.add_one_le_exp y)
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hy h1

private lemma mul_exp_neg_mul_le_inv {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) :
    c * Real.exp (-c * y) ≤ 1 / y := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [hy.le]
  · have hcy : 0 < c * y := mul_pos hc_pos hy
    calc c * Real.exp (-c * y)
        = c * Real.exp (-(c * y)) := by rw [neg_mul]
      _ ≤ c * (1 / (c * y)) := mul_le_mul_of_nonneg_left (exp_neg_le_inv hcy) hc
      _ = 1 / y := by field_simp [hc_pos.ne']

private lemma hasDerivAt_tentSeries_t (a l u₀ x : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun τ : ℝ ↦ tentSeries a l u₀ x τ)
      ((4 * u₀ / Real.pi ^ 2) * ∑' k : ℕ,
        ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) *
          (-(a ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2) *
            Real.exp (-(a ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2) * t₀)) *
          Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / l)) t₀ := by
  let lam : ℕ → ℝ := fun k ↦ a ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2
  let s : ℕ → ℝ := fun k ↦ Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / l)
  let g : ℕ → ℝ → ℝ := fun k τ ↦
    ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) * Real.exp (-lam k * τ) * s k
  let g' : ℕ → ℝ → ℝ := fun k τ ↦
    ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) * (-lam k * Real.exp (-lam k * τ)) * s k
  have h_deriv : ∀ (k : ℕ) (τ : ℝ), τ ∈ Ioi (t₀ / 2) → HasDerivAt (g k) (g' k τ) τ := by
    intro k τ _
    have hlin : HasDerivAt (fun z : ℝ ↦ -lam k * z) (-lam k) τ := by
      simpa only [mul_one] using (hasDerivAt_id' τ).const_mul (-lam k)
    have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-lam k * z)) (-lam k * Real.exp (-lam k * τ)) τ :=
      by simpa only [mul_comm (Real.exp _)] using hlin.exp
    exact (hexp.const_mul ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2)).mul_const (s k)
  have h_bound : ∀ (k : ℕ) (τ : ℝ), τ ∈ Ioi (t₀ / 2) →
      ‖g' k τ‖ ≤ (2 / t₀) * (1 / (2 * (k : ℝ) + 1) ^ 2) := by
    intro k τ hτ
    have hτ_pos : 0 < τ := lt_trans (half_pos ht₀) (mem_Ioi.mp hτ)
    have hlam_nn : 0 ≤ lam k := by dsimp [lam]; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ 2),
      abs_neg, abs_of_nonneg hlam_nn, abs_of_pos (Real.exp_pos _)]
    have h1 : lam k * Real.exp (-lam k * τ) ≤ 2 / t₀ := by
      calc lam k * Real.exp (-lam k * τ)
          ≤ 1 / τ := mul_exp_neg_mul_le_inv hlam_nn hτ_pos
        _ ≤ 1 / (t₀ / 2) := one_div_le_one_div_of_le (half_pos ht₀) (le_of_lt (mem_Ioi.mp hτ))
        _ = 2 / t₀ := by ring
    calc (1 / (2 * (k : ℝ) + 1) ^ 2) * (lam k * Real.exp (-lam k * τ)) * |s k|
        ≤ (1 / (2 * (k : ℝ) + 1) ^ 2) * (2 / t₀) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
            (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = (2 / t₀) * (1 / (2 * (k : ℝ) + 1) ^ 2) := by ring
  have h_tsum := hasDerivAt_tsum_of_isPreconnected
    (summable_inv_two_mul_add_one_sq.mul_left (2 / t₀)) isOpen_Ioi isPreconnected_Ioi
    h_deriv h_bound (mem_Ioi.mpr (half_lt_self ht₀))
    (summable_tentSeries a l x ht₀.le) (mem_Ioi.mpr (half_lt_self ht₀))
  exact h_tsum.const_mul (4 * u₀ / Real.pi ^ 2)

private lemma hasDerivAt_tentSeries_x {a l : ℝ} (ha : a ≠ 0) (hl : l ≠ 0)
    (u₀ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun ζ : ℝ ↦ tentSeries a l u₀ ζ t)
      ((4 * u₀ / Real.pi ^ 2) * ∑' k : ℕ,
        ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) *
          Real.exp (-(a ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2) * t) *
          (((2 * (k : ℝ) + 1) * Real.pi / l) *
            Real.cos ((2 * (k : ℝ) + 1) * Real.pi * x / l))) x := by
  let lam : ℕ → ℝ := fun k ↦ a ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2
  let mu : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) * Real.pi / l
  let g : ℕ → ℝ → ℝ := fun k ζ ↦
    ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) * Real.exp (-lam k * t) * Real.sin (mu k * ζ)
  let g' : ℕ → ℝ → ℝ := fun k ζ ↦
    ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) * Real.exp (-lam k * t) * (mu k * Real.cos (mu k * ζ))
  have h_deriv : ∀ (k : ℕ) (ζ : ℝ), HasDerivAt (g k) (g' k ζ) ζ := fun k ζ ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ mu k * z) (mu k) ζ := by
      simpa only [mul_one] using (hasDerivAt_id' ζ).const_mul (mu k)
    have hsin : HasDerivAt (fun z : ℝ ↦ Real.sin (mu k * z)) (mu k * Real.cos (mu k * ζ)) ζ := by
      simpa only [mul_comm (Real.cos _)] using hlin.sin
    exact hsin.const_mul _
  have h_bound : ∀ (k : ℕ) (ζ : ℝ),
      ‖g' k ζ‖ ≤ (|l| / (a ^ 2 * Real.pi * t)) * (1 / (2 * (k : ℝ) + 1) ^ 2) := fun k ζ ↦ by
    have ha2 : 0 < a ^ 2 := sq_pos_iff.mpr ha
    have hl_pos : 0 < |l| := abs_pos.mpr hl
    have hk_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hlam_pos : 0 < lam k * t := by dsimp [lam]; positivity
    have hexp : Real.exp (-lam k * t) ≤ 1 / (lam k * t) := by
      rw [neg_mul]; exact exp_neg_le_inv hlam_pos
    have hmu : |mu k| = (2 * (k : ℝ) + 1) * Real.pi / |l| := by
      dsimp [mu]
      rw [abs_div, abs_mul, abs_of_pos hk_pos, abs_of_pos Real.pi_pos]
    have hprod : Real.exp (-lam k * t) * |mu k| ≤ |l| / (a ^ 2 * Real.pi * t) := by
      calc Real.exp (-lam k * t) * |mu k|
          ≤ (1 / (lam k * t)) * ((2 * (k : ℝ) + 1) * Real.pi / |l|) := by
            rw [hmu]
            exact mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = |l| / (a ^ 2 * Real.pi * t * (2 * (k : ℝ) + 1)) := by
            dsimp [lam]
            rw [← sq_abs l]
            field_simp [ha2.ne', hl_pos.ne', Real.pi_ne_zero, ht.ne', hk_pos.ne']
        _ ≤ |l| / (a ^ 2 * Real.pi * t) := by
            refine div_le_div_of_nonneg_left hl_pos.le (by positivity) ?_
            exact le_mul_of_one_le_right (by positivity) (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ 2),
      abs_of_pos (Real.exp_pos _)]
    have hcos1 : |mu k| * |Real.cos (mu k * ζ)| ≤ |mu k| :=
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
    calc (1 / (2 * (k : ℝ) + 1) ^ 2) * Real.exp (-lam k * t) *
          (|mu k| * |Real.cos (mu k * ζ)|)
        ≤ (1 / (2 * (k : ℝ) + 1) ^ 2) * (Real.exp (-lam k * t) * |mu k|) := by
          rw [mul_assoc (1 / (2 * (k : ℝ) + 1) ^ 2)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcos1 (Real.exp_pos _).le) (by positivity)
      _ ≤ (1 / (2 * (k : ℝ) + 1) ^ 2) * (|l| / (a ^ 2 * Real.pi * t)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (|l| / (a ^ 2 * Real.pi * t)) * (1 / (2 * (k : ℝ) + 1) ^ 2) := by ring
  have h0 : Summable (fun k : ℕ ↦ g k 0) := by
    simp only [g, mu, mul_zero, Real.sin_zero, mul_zero]
    exact summable_zero
  have h_tsum := hasDerivAt_tsum
    (summable_inv_two_mul_add_one_sq.mul_left (|l| / (a ^ 2 * Real.pi * t)))
    h_deriv h_bound h0 x
  have hfun : (fun ζ : ℝ ↦ (4 * u₀ / Real.pi ^ 2) * ∑' k : ℕ, g k ζ) =
      fun ζ : ℝ ↦ tentSeries a l u₀ ζ t := by
    ext ζ
    simp only [tentSeries_def, g, lam, mu, div_mul_eq_mul_div, neg_mul]
  have hsum : (∑' k : ℕ, g' k x) = ∑' k : ℕ,
      ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) *
        Real.exp (-(a ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2) * t) *
        (((2 * (k : ℝ) + 1) * Real.pi / l) *
          Real.cos ((2 * (k : ℝ) + 1) * Real.pi * x / l)) :=
    tsum_congr fun k ↦ by simp only [g', lam, mu, div_mul_eq_mul_div, neg_mul]
  have hres := h_tsum.const_mul (4 * u₀ / Real.pi ^ 2)
  rw [hfun] at hres
  exact hres.congr_deriv (by rw [hsum])

private lemma hasDerivAt_tentSeries_xx {a l : ℝ} (ha : a ≠ 0) (hl : l ≠ 0)
    (u₀ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ deriv (fun ζ : ℝ ↦ tentSeries a l u₀ ζ t) ξ)
      ((4 * u₀ / Real.pi ^ 2) * ∑' k : ℕ,
        ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) *
          Real.exp (-(a ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2) * t) *
          (-(((2 * (k : ℝ) + 1) * Real.pi / l) ^ 2) *
            Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / l))) x := by
  let lam : ℕ → ℝ := fun k ↦ a ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2
  let mu : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) * Real.pi / l
  let g : ℕ → ℝ → ℝ := fun k ξ ↦
    ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) * Real.exp (-lam k * t) * (mu k * Real.cos (mu k * ξ))
  let g' : ℕ → ℝ → ℝ := fun k ξ ↦
    ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) * Real.exp (-lam k * t) *
      (-(mu k ^ 2) * Real.sin (mu k * ξ))
  have h_deriv : ∀ (k : ℕ) (ξ : ℝ), HasDerivAt (g k) (g' k ξ) ξ := fun k ξ ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ mu k * z) (mu k) ξ := by
      simpa only [mul_one] using (hasDerivAt_id' ξ).const_mul (mu k)
    have hcos : HasDerivAt (fun z : ℝ ↦ Real.cos (mu k * z))
        (-Real.sin (mu k * ξ) * mu k) ξ := hlin.cos
    have hmul : HasDerivAt (fun z : ℝ ↦ mu k * Real.cos (mu k * z))
        (-(mu k ^ 2) * Real.sin (mu k * ξ)) ξ := by
      convert hcos.const_mul (mu k) using 1
      ring
    exact hmul.const_mul _
  have h_bound : ∀ (k : ℕ) (ξ : ℝ),
      ‖g' k ξ‖ ≤ (1 / (a ^ 2 * t)) * (1 / (2 * (k : ℝ) + 1) ^ 2) := fun k ξ ↦ by
    have ha2 : 0 < a ^ 2 := sq_pos_iff.mpr ha
    have hl2 : 0 < l ^ 2 := sq_pos_iff.mpr hl
    have hk_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hlam_pos : 0 < lam k * t := by dsimp [lam]; positivity
    have hexp : Real.exp (-lam k * t) ≤ 1 / (lam k * t) := by
      rw [neg_mul]; exact exp_neg_le_inv hlam_pos
    have hmu2 : |-(mu k ^ 2)| = (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2 := by
      rw [abs_neg, abs_sq]
      dsimp [mu]
      ring
    have hprod : Real.exp (-lam k * t) * |-(mu k ^ 2)| ≤ 1 / (a ^ 2 * t) := by
      calc Real.exp (-lam k * t) * |-(mu k ^ 2)|
          ≤ (1 / (lam k * t)) * ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2) := by
            rw [hmu2]
            exact mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = 1 / (a ^ 2 * t) := by
            dsimp [lam]
            field_simp [ha2.ne', hl2.ne', Real.pi_ne_zero, ht.ne', hk_pos.ne']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ 2),
      abs_of_pos (Real.exp_pos _)]
    have hsin1 : |-(mu k ^ 2)| * |Real.sin (mu k * ξ)| ≤ |-(mu k ^ 2)| :=
      (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
    calc (1 / (2 * (k : ℝ) + 1) ^ 2) * Real.exp (-lam k * t) *
          (|-(mu k ^ 2)| * |Real.sin (mu k * ξ)|)
        ≤ (1 / (2 * (k : ℝ) + 1) ^ 2) * (Real.exp (-lam k * t) * |-(mu k ^ 2)|) := by
          rw [mul_assoc (1 / (2 * (k : ℝ) + 1) ^ 2)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsin1 (Real.exp_pos _).le) (by positivity)
      _ ≤ (1 / (2 * (k : ℝ) + 1) ^ 2) * (1 / (a ^ 2 * t)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (1 / (a ^ 2 * t)) * (1 / (2 * (k : ℝ) + 1) ^ 2) := by ring
  have h0 : Summable (fun k : ℕ ↦ g k 0) := by
    refine Summable.of_norm_bounded
      (summable_inv_two_mul_add_one_sq.mul_left (|l| / (a ^ 2 * Real.pi * t))) fun k ↦ ?_
    have ha2 : 0 < a ^ 2 := sq_pos_iff.mpr ha
    have hl_pos : 0 < |l| := abs_pos.mpr hl
    have hk_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hlam_pos : 0 < lam k * t := by dsimp [lam]; positivity
    have hexp : Real.exp (-lam k * t) ≤ 1 / (lam k * t) := by
      rw [neg_mul]; exact exp_neg_le_inv hlam_pos
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ 2),
      abs_of_pos (Real.exp_pos _), mul_zero, Real.cos_zero, abs_one, mul_one]
    have hmu : |mu k| = (2 * (k : ℝ) + 1) * Real.pi / |l| := by
      dsimp [mu]; rw [abs_div, abs_mul, abs_of_pos hk_pos, abs_of_pos Real.pi_pos]
    calc (1 / (2 * (k : ℝ) + 1) ^ 2) * Real.exp (-lam k * t) * |mu k|
        ≤ (1 / (2 * (k : ℝ) + 1) ^ 2) * (1 / (lam k * t)) *
            ((2 * (k : ℝ) + 1) * Real.pi / |l|) := by
          rw [hmu]
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
      _ = (|l| / (a ^ 2 * Real.pi * t * (2 * (k : ℝ) + 1))) * (1 / (2 * (k : ℝ) + 1) ^ 2) := by
          dsimp [lam]; rw [← sq_abs l]
          field_simp [ha2.ne', hl_pos.ne', Real.pi_ne_zero, ht.ne', hk_pos.ne']
      _ ≤ (|l| / (a ^ 2 * Real.pi * t)) * (1 / (2 * (k : ℝ) + 1) ^ 2) := by
          refine mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hl_pos.le (by positivity)
              (le_mul_of_one_le_right (by positivity) (by linarith))) (by positivity)
  have h_tsum := hasDerivAt_tsum
    (summable_inv_two_mul_add_one_sq.mul_left (1 / (a ^ 2 * t)))
    h_deriv h_bound h0 x
  have hderiv_eq : (fun ξ : ℝ ↦ (4 * u₀ / Real.pi ^ 2) * ∑' k : ℕ, g k ξ) =
      fun ξ : ℝ ↦ deriv (fun ζ : ℝ ↦ tentSeries a l u₀ ζ t) ξ := by
    ext ξ
    rw [(hasDerivAt_tentSeries_x ha hl u₀ ht ξ).deriv]
    congr 1
    refine tsum_congr fun k ↦ ?_
    simp only [g, lam, mu, div_mul_eq_mul_div, neg_mul]
  have hsum : (∑' k : ℕ, g' k x) = ∑' k : ℕ,
      ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) *
        Real.exp (-(a ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2) * t) *
        (-(((2 * (k : ℝ) + 1) * Real.pi / l) ^ 2) *
          Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / l)) :=
    tsum_congr fun k ↦ by simp only [g', lam, mu, div_mul_eq_mul_div, neg_mul]
  have hres := h_tsum.const_mul (4 * u₀ / Real.pi ^ 2)
  rw [hderiv_eq] at hres
  exact hres.congr_deriv (by rw [hsum])

/-- `tentSeries a l u₀` satisfies the homogeneous 1D heat equation
`\partial_t u - a^2 \partial_x^2 u = 0` on `(0, l) × (0, T)` whenever `a ≠ 0` and `l ≠ 0`. -/
theorem tentSeries_satisfies_PDE {a l : ℝ} (ha : a ≠ 0) (hl : l ≠ 0) (u₀ T : ℝ) :
    IsReactionDiffusionPDE a 0 (fun _ _ ↦ 0) 0 l T (tentSeries a l u₀) := by
  rw [isReactionDiffusionPDE_def]
  intro x _ t ht
  have ht_pos : 0 < t := ht.1
  rw [(hasDerivAt_tentSeries_t a l u₀ x ht_pos).deriv,
    (hasDerivAt_tentSeries_xx ha hl u₀ ht_pos x).deriv, zero_mul, add_zero]
  have hmul : a ^ 2 * ((4 * u₀ / Real.pi ^ 2) * ∑' k : ℕ,
      ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) *
        Real.exp (-(a ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2) * t) *
        (-(((2 * (k : ℝ) + 1) * Real.pi / l) ^ 2) *
          Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / l))) =
      (4 * u₀ / Real.pi ^ 2) * ∑' k : ℕ,
        ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) *
          (-(a ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2) *
            Real.exp (-(a ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / l ^ 2) * t)) *
          Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / l) := by
    rw [mul_left_comm, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun k ↦ ?_
    ring
  rw [hmul, sub_self]

private def periodicTent (y : ℝ) : ℝ :=
  1 - 4 * |(y - 1 / 4) - round (y - 1 / 4)|

private lemma periodicTent_add_one (y : ℝ) : periodicTent (y + 1) = periodicTent y := by
  simp only [periodicTent, show y + 1 - 1 / 4 = (y - 1 / 4) + 1 by ring, round_add_one]
  push_cast
  ring_nf

private lemma periodicTent_sub_one (y : ℝ) : periodicTent (y - 1) = periodicTent y :=
  (periodicTent_add_one (y - 1)).symm.trans (by rw [sub_add_cancel])

private lemma periodicTent_add_nat (y : ℝ) (n : ℕ) : periodicTent (y + n) = periodicTent y := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, periodicTent_add_one, ih]

private lemma periodicTent_add_int (y : ℝ) (k : ℤ) : periodicTent (y + k) = periodicTent y := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact periodicTent_add_nat y n
  · induction n with
    | zero => simp
    | succ m ih =>
      have h1 : y + (((-(m + 1 : ℕ) : ℤ)) : ℝ) = y + (((-(m : ℕ) : ℤ)) : ℝ) - 1 := by
        push_cast; ring
      change periodicTent (y + (((-(m + 1 : ℕ) : ℤ)) : ℝ)) = periodicTent y
      rw [h1, periodicTent_sub_one]
      exact ih

private lemma abs_sub_round_eq_of_le_half {z : ℝ} {n : ℤ} (h : |z - n| ≤ 1 / 2) :
    |z - round z| = |z - n| := by
  by_cases hm : n = round z
  · rw [hm]
  · have h1 : (1 : ℝ) ≤ |(n : ℝ) - (round z : ℝ)| :=
      by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hm)
    have h2 : |z - round z| ≤ 1 / 2 := abs_sub_round z
    have h3 : |(n : ℝ) - (round z : ℝ)| ≤ |(n : ℝ) - z| + |z - (round z : ℝ)| :=
      abs_sub_le (n : ℝ) z (round z : ℝ)
    rw [abs_sub_comm (n : ℝ) z] at h3
    have hz1 : |z - round z| = 1 / 2 := by linarith
    have hz2 : |z - n| = 1 / 2 := by linarith
    rw [hz1, hz2]

private lemma abs_sub_round_le_int (z : ℝ) (m : ℤ) : |z - round z| ≤ |z - m| := by
  by_cases hm : m = round z
  · rw [hm]
  · have h1 : (1 : ℝ) ≤ |(m : ℝ) - (round z : ℝ)| :=
      by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hm)
    have h2 := abs_sub_round z
    have h3 := abs_sub_le (m : ℝ) z (round z : ℝ)
    rw [abs_sub_comm (m : ℝ) z] at h3
    linarith

private lemma periodicTent_piece1 {y : ℝ} (_hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 4) :
    periodicTent y = 4 * y := by
  have hr : |(y - 1 / 4) - ((0 : ℤ) : ℝ)| = 1 / 4 - y := by
    rw [Int.cast_zero, sub_zero, abs_of_nonpos (by linarith)]
    ring
  rw [periodicTent, abs_sub_round_eq_of_le_half (n := 0) (by linarith), hr]
  ring

private lemma periodicTent_piece2 {y : ℝ} (hy1 : 1 / 4 ≤ y) (hy2 : y ≤ 3 / 4) :
    periodicTent y = 2 - 4 * y := by
  have hr : |(y - 1 / 4) - ((0 : ℤ) : ℝ)| = y - 1 / 4 := by
    rw [Int.cast_zero, sub_zero, abs_of_nonneg (by linarith)]
  rw [periodicTent, abs_sub_round_eq_of_le_half (n := 0) (by linarith), hr]
  ring

private lemma periodicTent_piece3 {y : ℝ} (hy2 : 3 / 4 ≤ y) (hy3 : y ≤ 1) :
    periodicTent y = 4 * y - 4 := by
  have hr : |(y - 1 / 4) - ((1 : ℤ) : ℝ)| = 5 / 4 - y := by
    rw [Int.cast_one, abs_of_nonpos (by linarith)]
    ring
  rw [periodicTent, abs_sub_round_eq_of_le_half (n := 1) (by linarith), hr]
  ring

private lemma periodicTent_lipschitz :
    ∀ y₁ y₂ : ℝ, |periodicTent y₁ - periodicTent y₂| ≤ 4 * |y₁ - y₂| := by
  intro y₁ y₂
  set z₁ : ℝ := y₁ - 1 / 4
  set z₂ : ℝ := y₂ - 1 / 4
  set d₁ : ℝ := |z₁ - round z₁|
  set d₂ : ℝ := |z₂ - round z₂|
  have h12 : |d₁ - d₂| ≤ |z₁ - z₂| := by
    rw [abs_sub_le_iff]
    constructor
    · linarith [abs_sub_round_le_int z₁ (round z₂), abs_sub_le z₁ z₂ (round z₂ : ℝ)]
    · linarith [abs_sub_round_le_int z₂ (round z₁), abs_sub_le z₂ z₁ (round z₁ : ℝ),
        abs_sub_comm z₂ z₁]
  calc |periodicTent y₁ - periodicTent y₂|
      = 4 * |d₁ - d₂| := by
        rw [periodicTent, periodicTent]
        change |(1 - 4 * d₁) - (1 - 4 * d₂)| = 4 * |d₁ - d₂|
        rw [show (1 - 4 * d₁) - (1 - 4 * d₂) = 4 * (d₂ - d₁) by ring,
          abs_mul, abs_of_pos (by norm_num), abs_sub_comm]
    _ ≤ 4 * |z₁ - z₂| := mul_le_mul_of_nonneg_left h12 (by norm_num)
    _ = 4 * |y₁ - y₂| := by simp [z₁, z₂]

private lemma continuous_periodicTent : Continuous periodicTent :=
  Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / 4, div_pos hε (by norm_num), fun y hy ↦ by
    rw [Real.dist_eq] at hy ⊢
    exact (periodicTent_lipschitz y x).trans_lt (by linarith)⟩

private lemma integral_affine_mul_cos {A B ω a b : ℝ} (hω : ω ≠ 0) :
    (∫ y in a..b, (A * y + B) * Real.cos (ω * y)) =
      (((A * b + B) * Real.sin (ω * b)) / ω + (A * Real.cos (ω * b)) / ω ^ 2) -
        (((A * a + B) * Real.sin (ω * a)) / ω + (A * Real.cos (ω * a)) / ω ^ 2) := by
  have hint : IntervalIntegrable (fun y : ℝ ↦ (A * y + B) * Real.cos (ω * y)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z : ℝ ↦ ((A * z + B) * Real.sin (ω * z)) / ω + (A * Real.cos (ω * z)) / ω ^ 2)
    (fun y _ ↦ ?_) hint
  have hlin : HasDerivAt (fun z : ℝ ↦ ω * z) ω y := by
    simpa only [mul_one] using (hasDerivAt_id' y).const_mul ω
  have haff : HasDerivAt (fun z : ℝ ↦ A * z + B) A y := by
    simpa only [mul_one] using ((hasDerivAt_id' y).const_mul A).add_const B
  have h1 : HasDerivAt (fun z : ℝ ↦ ((A * z + B) * Real.sin (ω * z)) / ω)
      (A * Real.sin (ω * y) / ω + (A * y + B) * Real.cos (ω * y)) y := by
    have hmul := haff.mul (by simpa only [mul_comm (Real.cos _)] using hlin.sin)
    convert hmul.div_const ω using 1
    field_simp [hω]
  have h2 : HasDerivAt (fun z : ℝ ↦ (A * Real.cos (ω * z)) / ω ^ 2)
      (-A * Real.sin (ω * y) / ω) y := by
    have hcos : HasDerivAt (fun z : ℝ ↦ A * Real.cos (ω * z))
        (A * (-Real.sin (ω * y) * ω)) y := hlin.cos.const_mul A
    convert hcos.div_const (ω ^ 2) using 1
    field_simp [hω]
  convert h1.add h2 using 1
  ring

private lemma integral_affine_mul_sin {A B ω a b : ℝ} (hω : ω ≠ 0) :
    (∫ y in a..b, (A * y + B) * Real.sin (ω * y)) =
      (-((A * b + B) * Real.cos (ω * b)) / ω + (A * Real.sin (ω * b)) / ω ^ 2) -
        (-((A * a + B) * Real.cos (ω * a)) / ω + (A * Real.sin (ω * a)) / ω ^ 2) := by
  have hint : IntervalIntegrable (fun y : ℝ ↦ (A * y + B) * Real.sin (ω * y)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z : ℝ ↦ -((A * z + B) * Real.cos (ω * z)) / ω + (A * Real.sin (ω * z)) / ω ^ 2)
    (fun y _ ↦ ?_) hint
  have hlin : HasDerivAt (fun z : ℝ ↦ ω * z) ω y := by
    simpa only [mul_one] using (hasDerivAt_id' y).const_mul ω
  have haff : HasDerivAt (fun z : ℝ ↦ A * z + B) A y := by
    simpa only [mul_one] using ((hasDerivAt_id' y).const_mul A).add_const B
  have h1 : HasDerivAt (fun z : ℝ ↦ -((A * z + B) * Real.cos (ω * z)) / ω)
      (-A * Real.cos (ω * y) / ω + (A * y + B) * Real.sin (ω * y)) y := by
    have hmul := (haff.mul (by simpa only [mul_comm (-Real.sin _)] using hlin.cos)).neg
    convert hmul.div_const ω using 1
    field_simp [hω]
    ring
  have h2 : HasDerivAt (fun z : ℝ ↦ (A * Real.sin (ω * z)) / ω ^ 2)
      (A * Real.cos (ω * y) / ω) y := by
    have hsin : HasDerivAt (fun z : ℝ ↦ A * Real.sin (ω * z))
        (A * (Real.cos (ω * y) * ω)) y := hlin.sin.const_mul A
    convert hsin.div_const (ω ^ 2) using 1
    field_simp [hω]
  convert h1.add h2 using 1
  ring

private lemma integral_periodicTent_mul (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ y in (0 : ℝ)..1, periodicTent y * g y) =
      (∫ y in (0 : ℝ)..(1 / 4), (4 * y + 0) * g y) +
      (∫ y in (1 / 4 : ℝ)..(3 / 4), (-4 * y + 2) * g y) +
      (∫ y in (3 / 4 : ℝ)..1, (4 * y + -4) * g y) := by
  have hfg : Continuous (fun y : ℝ ↦ periodicTent y * g y) := continuous_periodicTent.mul hg
  have hi1 : IntervalIntegrable (fun y : ℝ ↦ periodicTent y * g y) volume 0 (1 / 4) :=
    hfg.intervalIntegrable 0 (1 / 4)
  have hi2 : IntervalIntegrable (fun y : ℝ ↦ periodicTent y * g y) volume (1 / 4) (3 / 4) :=
    hfg.intervalIntegrable (1 / 4) (3 / 4)
  have hi3 : IntervalIntegrable (fun y : ℝ ↦ periodicTent y * g y) volume 0 (3 / 4) :=
    hfg.intervalIntegrable 0 (3 / 4)
  have hi4 : IntervalIntegrable (fun y : ℝ ↦ periodicTent y * g y) volume (3 / 4) 1 :=
    hfg.intervalIntegrable (3 / 4) 1
  have h1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have h2 := intervalIntegral.integral_add_adjacent_intervals hi3 hi4
  have p1 : (∫ y in (0 : ℝ)..(1 / 4), periodicTent y * g y) =
      ∫ y in (0 : ℝ)..(1 / 4), (4 * y + 0) * g y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le (by norm_num)] at hy
      rw [periodicTent_piece1 hy.1 hy.2, add_zero]
  have p2 : (∫ y in (1 / 4 : ℝ)..(3 / 4), periodicTent y * g y) =
      ∫ y in (1 / 4 : ℝ)..(3 / 4), (-4 * y + 2) * g y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le (by norm_num)] at hy
      rw [periodicTent_piece2 hy.1 hy.2]
      ring
  have p3 : (∫ y in (3 / 4 : ℝ)..1, periodicTent y * g y) =
      ∫ y in (3 / 4 : ℝ)..1, (4 * y + -4) * g y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le (by norm_num)] at hy
      rw [periodicTent_piece3 hy.1 hy.2]
      ring
  linarith

private lemma periodicTent_fourier_coeff (k : ℤ) :
    (∫ y in (0 : ℝ)..1, (periodicTent y : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ))) =
      -Complex.I *
        ((4 * Real.sin (Real.pi * (k : ℝ) / 2) / (Real.pi ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
  let fRe : ℝ → ℂ := fun y ↦ ((periodicTent y * Real.cos (2 * Real.pi * (k : ℝ) * y) : ℝ) : ℂ)
  let fIm : ℝ → ℂ := fun y ↦
    Complex.I * ((periodicTent y * Real.sin (2 * Real.pi * (k : ℝ) * y) : ℝ) : ℂ)
  have hsplit_c : (fun y : ℝ ↦ (periodicTent y : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ))) =
      fun y ↦ (fRe - fIm) y := by
    ext y
    change (periodicTent y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) =
      fRe y - fIm y
    dsimp [fRe, fIm]
    have harg : -2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ) =
        ((-(2 * Real.pi * (k : ℝ) * y) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Complex.ofReal_neg]
    push_cast
    ring
  have hint_re : IntervalIntegrable fRe volume 0 1 :=
    (Complex.continuous_ofReal.comp
      (continuous_periodicTent.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  have hint_im : IntervalIntegrable fIm volume 0 1 :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_periodicTent.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable 0 1
  rw [hsplit_c]
  have hsub_int : (∫ y in (0 : ℝ)..1, (fRe - fIm) y) =
      (∫ y in (0 : ℝ)..1, fRe y) - (∫ y in (0 : ℝ)..1, fIm y) := by
    convert intervalIntegral.integral_sub hint_re hint_im
  rw [hsub_int]
  dsimp [fRe, fIm]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, Real.sin_zero, mul_one,
      intervalIntegral.integral_zero, Complex.ofReal_zero, sub_zero, zero_div]
    have h0 : (∫ y in (0 : ℝ)..1, periodicTent y) = 0 := by
      have hmul1 : (∫ y in (0 : ℝ)..1, periodicTent y) =
          ∫ y in (0 : ℝ)..1, periodicTent y * (1 : ℝ) := by simp
      rw [hmul1, integral_periodicTent_mul (fun _ ↦ 1) continuous_const]
      simp only [mul_one, add_zero]
      have p1 : (∫ y in (0 : ℝ)..(1 / 4), 4 * y) = 1 / 8 := by
        rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
      have hi2 : IntervalIntegrable (fun y : ℝ ↦ (-4 : ℝ) * y) volume (1 / 4) (3 / 4) :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have p2 : (∫ y in (1 / 4 : ℝ)..(3 / 4), -4 * y + 2) = 0 := by
        rw [intervalIntegral.integral_add hi2 intervalIntegrable_const,
          intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
        norm_num
      have hi3 : IntervalIntegrable (fun y : ℝ ↦ (4 : ℝ) * y) volume (3 / 4) 1 :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have p3 : (∫ y in (3 / 4 : ℝ)..1, 4 * y + -4) = -1 / 8 := by
        rw [intervalIntegral.integral_add hi3 intervalIntegrable_const,
          intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
        norm_num
      linarith
    rw [h0, Complex.ofReal_zero]
  · set ω : ℝ := 2 * Real.pi * (k : ℝ)
    have hω : ω ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
    have hc0 : Real.cos (ω * 0) = 1 := by simp
    have hs0 : Real.sin (ω * 0) = 0 := by simp
    have hc1 : Real.cos (ω * 1) = 1 := by
      dsimp [ω]; rw [mul_one, mul_comm (2 * Real.pi), Real.cos_int_mul_two_pi]
    have hs1 : Real.sin (ω * 1) = 0 := by
      dsimp [ω]; rw [mul_one, mul_comm (2 * Real.pi)]; simpa using Real.sin_add_int_mul_two_pi 0 k
    have hcos_zero : (∫ y in (0 : ℝ)..1, periodicTent y * Real.cos (ω * y)) = 0 := by
      rw [integral_periodicTent_mul (fun y ↦ Real.cos (ω * y)) (by fun_prop),
        integral_affine_mul_cos hω, integral_affine_mul_cos hω, integral_affine_mul_cos hω]
      have hc3 : Real.cos (ω * (3 / 4)) = Real.cos (ω * (1 / 4)) := by
        have harg : ω * (3 / 4) = ((k : ℝ) * (2 * Real.pi)) - ω * (1 / 4) := by dsimp [ω]; ring
        rw [harg, Real.cos_int_mul_two_pi_sub]
      rw [hc0, hs0, hc1, hs1, hc3]
      ring
    have hsin_val : (∫ y in (0 : ℝ)..1, periodicTent y * Real.sin (ω * y)) =
        4 * Real.sin (Real.pi * (k : ℝ) / 2) / (Real.pi ^ 2 * (k : ℝ) ^ 2) := by
      rw [integral_periodicTent_mul (fun y ↦ Real.sin (ω * y)) (by fun_prop),
        integral_affine_mul_sin hω, integral_affine_mul_sin hω, integral_affine_mul_sin hω]
      have hs3 : Real.sin (ω * (3 / 4)) = -Real.sin (ω * (1 / 4)) := by
        have harg : ω * (3 / 4) = ((k : ℝ) * (2 * Real.pi)) - ω * (1 / 4) := by dsimp [ω]; ring
        rw [harg, Real.sin_int_mul_two_pi_sub]
      rw [hc0, hs0, hc1, hs1, hs3, show ω * (1 / 4) = Real.pi * (k : ℝ) / 2 by dsimp [ω]; ring]
      dsimp [ω]
      field_simp [Real.pi_ne_zero, Int.cast_ne_zero.mpr hk]
      ring
    rw [hcos_zero, hsin_val]
    simp only [Complex.ofReal_zero, zero_sub]
    ring

private lemma periodicTent_fourierPartialSum_odd (N : ℕ) (y : ℝ) :
    FourierSeries.fourierPartialSum (fun z : Fin 1 → ℝ ↦ (periodicTent (z 0) : ℂ))
      (FourierSeries.symmFreqBox (2 * N + 1)) (fun _ ↦ y) =
      ((∑ j ∈ Finset.range (N + 1),
        (8 * (-1 : ℝ) ^ j / (Real.pi ^ 2 * (2 * (j : ℝ) + 1) ^ 2)) *
          Real.sin (2 * Real.pi * (2 * (j : ℝ) + 1) * y) : ℝ) : ℂ) := by
  rw [FourierSeries.fourierPartialSum_def, FourierSeries.symmFreqBox_def]
  have hinj : Function.Injective (fun k : ℤ ↦ (fun _ : Fin 1 ↦ k)) :=
    fun a b h ↦ congr_fun h 0
  rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  dsimp only
  have hterm : ∀ k : ℤ,
      (∫ z in (0 : ℝ)..1, (periodicTent z : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (z : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) =
      -Complex.I *
        ((4 * Real.sin (Real.pi * (k : ℝ) / 2) / (Real.pi ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) := fun k ↦ by
    rw [periodicTent_fourier_coeff k]
  simp_rw [hterm]
  have hsplit : ∀ M : ℕ, (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      -Complex.I *
        ((4 * Real.sin (Real.pi * (k : ℝ) / 2) / (Real.pi ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ))) =
      ∑ m ∈ Finset.Icc 1 M,
        ((8 * Real.sin (Real.pi * (m : ℝ) / 2) / (Real.pi ^ 2 * (m : ℝ) ^ 2) *
          Real.sin (2 * Real.pi * (m : ℝ) * y) : ℝ) : ℂ) := by
    intro M
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have h0_val : (-Complex.I *
        ((4 * Real.sin (Real.pi * ((0 : ℤ) : ℝ) / 2) /
          (Real.pi ^ 2 * ((0 : ℤ) : ℝ) ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) * (y : ℂ))) = 0 := by
      simp
    rw [h0_val, zero_add]
    have herase : (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0 =
        Finset.Ico (-(M : ℤ)) 0 ∪ Finset.Ioc 0 (M : ℤ) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Ico (-(M : ℤ)) 0) (Finset.Ioc 0 (M : ℤ)) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        simp only [Finset.mem_Ico] at hk1
        simp only [Finset.mem_Ioc] at hk2
        omega
    rw [herase, Finset.sum_union hdisj]
    have hneg_map : Finset.Ico (-(M : ℤ)) 0 = (Finset.Ioc 0 (M : ℤ)).image Neg.neg := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_Ioc]
      exact ⟨fun hk ↦ ⟨-k, ⟨by omega, by omega⟩, neg_neg k⟩,
        fun ⟨m, hm, hmk⟩ ↦ by subst hmk; omega⟩
    rw [hneg_map, Finset.sum_image (fun a _ b _ h ↦ neg_inj.mp h), ← Finset.sum_add_distrib]
    have hnat_map : Finset.Ioc 0 (M : ℤ) = (Finset.Icc 1 M).image Nat.cast := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_Icc]
      exact ⟨fun hk ↦ ⟨k.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩,
        fun ⟨m, hm, hmk⟩ ↦ by subst hmk; omega⟩
    rw [hnat_map, Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    set c : ℝ := 4 * Real.sin (Real.pi * (m : ℝ) / 2) / (Real.pi ^ 2 * (m : ℝ) ^ 2)
    set θ : ℝ := 2 * Real.pi * (m : ℝ) * y
    have harg1 : 2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (y : ℂ) = (θ : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; ring
    have harg2 : 2 * Real.pi * Complex.I * ((-((m : ℤ)) : ℤ) : ℂ) * (y : ℂ) =
        ((-θ : ℝ) : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; ring
    have hneg_c : (4 * Real.sin (Real.pi * ((-((m : ℤ)) : ℤ) : ℝ) / 2) /
        (Real.pi ^ 2 * ((-((m : ℤ)) : ℤ) : ℝ) ^ 2) : ℝ) = -c := by
      dsimp [c]
      rw [Int.cast_neg, Int.cast_natCast,
        show Real.pi * -(m : ℝ) / 2 = -(Real.pi * (m : ℝ) / 2) by ring, Real.sin_neg]
      ring
    rw [harg1, harg2, hneg_c, Complex.exp_mul_I, Complex.exp_mul_I]
    simp_rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    have hcal :
        (-Complex.I * ((-c : ℝ) : ℂ) *
            ((Real.cos θ : ℂ) + ((-Real.sin θ : ℝ) : ℂ) * Complex.I) +
          -Complex.I * (c : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) =
        ((2 * c * Real.sin θ : ℝ) : ℂ) := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    change
      (-Complex.I * ((-c : ℝ) : ℂ) *
          ((Real.cos θ : ℂ) + ((-Real.sin θ : ℝ) : ℂ) * Complex.I) +
        -Complex.I * (c : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) = _
    rw [hcal]
    congr 1
    dsimp [c, θ]
    ring
  rw [hsplit (2 * N + 1), ← Complex.ofReal_sum]
  congr 1
  induction N with
  | zero =>
    rw [show 2 * 0 + 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton, Finset.range_one,
      Finset.sum_singleton]
    norm_num
  | succ k ih =>
    have hsplit2 : Finset.Icc 1 (2 * (k + 1) + 1) =
        insert (2 * (k + 1) + 1) (insert (2 * k + 2) (Finset.Icc 1 (2 * k + 1))) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit2, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ _ (k + 1)]
    have heven : Real.sin (Real.pi * ((2 * k + 2 : ℕ) : ℝ) / 2) = 0 := by
      have harg : Real.pi * ((2 * k + 2 : ℕ) : ℝ) / 2 = ((k + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [harg, Real.sin_nat_mul_pi]
    have hodd : Real.sin (Real.pi * ((2 * (k + 1) + 1 : ℕ) : ℝ) / 2) = (-1 : ℝ) ^ (k + 1) := by
      have harg : Real.pi * ((2 * (k + 1) + 1 : ℕ) : ℝ) / 2 =
          ((k + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
        push_cast; ring
      rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    rw [heven, hodd]
    push_cast
    ring

/-- At `t = 0`, the Fourier sine series `tentSeries a l u₀ x 0` converges pointwise to
`tentPhi l u₀ x` for all `x ∈ [0, l]` whenever `0 < l`. -/
theorem tentSeries_initial_eq (a : ℝ) {l : ℝ} (hl : 0 < l) (u₀ : ℝ) :
    ∀ x ∈ Set.Icc 0 l, tentSeries a l u₀ x 0 = tentPhi l u₀ x := by
  intro x hx
  let y : ℝ := x / (2 * l)
  have hy0 : 0 ≤ y := div_nonneg hx.1 (by positivity)
  have hy2 : y ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith [hx.2]
  let F : (Fin 1 → ℝ) → ℂ := fun z ↦ (periodicTent (z 0) : ℂ)
  have hper : FourierSeries.IsZPeriodic F := fun z k ↦ by
    dsimp [F]
    rw [periodicTent_add_int]
  have hF_int : IntervalIntegrable (fun z : ℝ ↦ F (fun _ ↦ z)) volume 0 1 :=
    (Complex.continuous_ofReal.comp continuous_periodicTent).intervalIntegrable 0 1
  have hdini : FourierSeries.SatisfiesSymmetricDini F (fun _ ↦ y) (F (fun _ ↦ y)) := by
    refine ⟨1, one_pos, ?_⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ (F (fun _ ↦ y + t) + F (fun _ ↦ y - t) - 2 * F (fun _ ↦ y)) / (t : ℂ))
        (volume.restrict (Ioc 0 1)) := by
      have hcont : ContinuousOn
          (fun t : ℝ ↦ (F (fun _ ↦ y + t) + F (fun _ ↦ y - t) - 2 * F (fun _ ↦ y)) / (t : ℂ))
          (Ioc 0 1) := by
        intro t ht
        refine ContinuousAt.continuousWithinAt ?_
        have hnum_cont : Continuous (fun t : ℝ ↦
            F (fun _ ↦ y + t) + F (fun _ ↦ y - t) - 2 * F (fun _ ↦ y)) :=
          ((Complex.continuous_ofReal.comp
              (continuous_periodicTent.comp (continuous_const.add continuous_id))).add
            (Complex.continuous_ofReal.comp
              (continuous_periodicTent.comp (continuous_const.sub continuous_id)))).sub
            continuous_const
        exact hnum_cont.continuousAt.div Complex.continuous_ofReal.continuousAt
          (Complex.ofReal_ne_zero.mpr (mem_Ioc.mp ht).1.ne')
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    refine (integrableOn_const (C := (8 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := ht.1
    have hnum : F (fun _ ↦ y + t) + F (fun _ ↦ y - t) - 2 * F (fun _ ↦ y) =
        (((periodicTent (y + t) - periodicTent y) +
          (periodicTent (y - t) - periodicTent y) : ℝ) : ℂ) := by
      dsimp [F]
      push_cast
      ring
    rw [hnum, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ht_pos]
    have h1 : |periodicTent (y + t) - periodicTent y| ≤ 4 * t := by
      simpa only [add_sub_cancel_left, abs_of_pos ht_pos] using periodicTent_lipschitz (y + t) y
    have h2 : |periodicTent (y - t) - periodicTent y| ≤ 4 * t := by
      have habs : |(y - t) - y| = t := by
        rw [show (y - t) - y = -t by ring, abs_neg, abs_of_pos ht_pos]
      simpa only [habs] using periodicTent_lipschitz (y - t) y
    have hsum : |(periodicTent (y + t) - periodicTent y) +
        (periodicTent (y - t) - periodicTent y)| ≤ 8 * t := by
      calc |(periodicTent (y + t) - periodicTent y) + (periodicTent (y - t) - periodicTent y)|
          ≤ |periodicTent (y + t) - periodicTent y| +
              |periodicTent (y - t) - periodicTent y| := abs_add_le _ _
        _ ≤ 4 * t + 4 * t := add_le_add h1 h2
        _ = 8 * t := by ring
    change |(periodicTent (y + t) - periodicTent y) +
        (periodicTent (y - t) - periodicTent y)| / t ≤ 8
    exact (div_le_iff₀ ht_pos).mpr hsum
  have htend_c := FourierSeries.tendsto_fourierPartialSum_symmFreqBox_of_satisfiesSymmetricDini
    hper hF_int hdini
  have hsub : Tendsto (fun N : ℕ ↦ 2 * N + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have htend_re : Tendsto (fun N : ℕ ↦
      ∑ j ∈ Finset.range (N + 1),
        (8 * (-1 : ℝ) ^ j / (Real.pi ^ 2 * (2 * (j : ℝ) + 1) ^ 2)) *
          Real.sin (2 * Real.pi * (2 * (j : ℝ) + 1) * y))
      atTop (𝓝 (periodicTent y)) := by
    have hcomp := (Complex.continuous_re.continuousAt.tendsto.comp (htend_c.comp hsub))
    refine hcomp.congr fun N ↦ ?_
    dsimp [Function.comp]
    rw [periodicTent_fourierPartialSum_odd N y, Complex.ofReal_re]
  have hsum_term : Summable (fun j : ℕ ↦
      (8 * (-1 : ℝ) ^ j / (Real.pi ^ 2 * (2 * (j : ℝ) + 1) ^ 2)) *
        Real.sin (2 * Real.pi * (2 * (j : ℝ) + 1) * y)) := by
    have hs := (summable_tentSeries a l x le_rfl).mul_left (8 / Real.pi ^ 2)
    refine hs.congr fun j ↦ ?_
    simp only [mul_zero, Real.exp_zero, mul_one]
    have harg : 2 * Real.pi * (2 * (j : ℝ) + 1) * y = (2 * (j : ℝ) + 1) * Real.pi * x / l := by
      dsimp [y]; field_simp [hl.ne']
    rw [harg]
    field_simp [Real.pi_ne_zero]
  have htend_tsum : Tendsto (fun N : ℕ ↦
      ∑ j ∈ Finset.range (N + 1),
        (8 * (-1 : ℝ) ^ j / (Real.pi ^ 2 * (2 * (j : ℝ) + 1) ^ 2)) *
          Real.sin (2 * Real.pi * (2 * (j : ℝ) + 1) * y))
      atTop (𝓝 (∑' j : ℕ,
        (8 * (-1 : ℝ) ^ j / (Real.pi ^ 2 * (2 * (j : ℝ) + 1) ^ 2)) *
          Real.sin (2 * Real.pi * (2 * (j : ℝ) + 1) * y))) :=
    (tendsto_add_atTop_iff_nat 1).mpr hsum_term.hasSum.tendsto_sum_nat
  have htsum_eq : (∑' j : ℕ,
      (8 * (-1 : ℝ) ^ j / (Real.pi ^ 2 * (2 * (j : ℝ) + 1) ^ 2)) *
        Real.sin (2 * Real.pi * (2 * (j : ℝ) + 1) * y)) = periodicTent y :=
    tendsto_nhds_unique htend_tsum htend_re
  have htent_rel : (u₀ / 2) * periodicTent y = tentPhi l u₀ x := by
    rw [tentPhi_def]
    split_ifs with hx_le
    · have hy_le : y ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      rw [periodicTent_piece1 hy0 hy_le]
      dsimp [y]
      field_simp [hl.ne']
      ring
    · have hy_ge : 1 / 4 ≤ y := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      rw [periodicTent_piece2 hy_ge (hy2.trans (by norm_num))]
      dsimp [y]
      field_simp [hl.ne']
      ring
  rw [tentSeries_def, ← htent_rel, ← htsum_eq, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  simp only [mul_zero, Real.exp_zero, mul_one]
  have harg : 2 * Real.pi * (2 * (j : ℝ) + 1) * y = (2 * (j : ℝ) + 1) * Real.pi * x / l := by
    dsimp [y]; field_simp [hl.ne']
  rw [harg]
  field_simp [Real.pi_ne_zero]
  ring

/-- `tentSeries a l u₀` solves the full homogeneous Dirichlet heat initial-boundary value problem
on `[0, l] × [0, T]` for `a > 0` and `l > 0`. -/
theorem isReactionDiffusionBVP_tentSeries {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (u₀ T : ℝ) :
    IsReactionDiffusionBVP (ReactionDiffusionParams.dirichlet a 0 0 l)
      (fun _ _ ↦ 0) (tentPhi l u₀) (fun _ ↦ 0) (fun _ ↦ 0) T (tentSeries a l u₀) := by
  rw [isReactionDiffusionBVP_dirichlet_iff]
  refine ⟨tentSeries_satisfies_PDE ha.ne' hl.ne' u₀ T,
    tentSeries_initial_eq a hl u₀, ?_, ?_⟩
  · intro t _
    exact tentSeries_left_eq_zero a l u₀ t
  · intro t _
    exact tentSeries_right_eq_zero a hl.ne' u₀ t

/-- `tentSeries10` solves the Example 6.1 homogeneous Dirichlet heat initial-boundary value problem
on `[0, 10] × [0, T]`. -/
theorem isReactionDiffusionBVP_tentSeries10 (T : ℝ) :
    IsReactionDiffusionBVP (ReactionDiffusionParams.dirichlet (1 / 2) 0 0 10)
      (fun _ _ ↦ 0) tentPhi10 (fun _ ↦ 0) (fun _ ↦ 0) T tentSeries10 :=
  isReactionDiffusionBVP_tentSeries (by norm_num) (by norm_num) 5 T

end Papers.arxiv_2305_12911
