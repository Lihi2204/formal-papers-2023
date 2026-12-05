module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Halic, "A Study of the
   One-Dimensional Heat-Conduction Equation with Radiation", arXiv:2311.04065,
   https://arxiv.org/abs/2311.04065. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_04065.Comparison
public import Papers.arxiv_2311_04065.ExactSolutions
public import Papers.arxiv_2311_04065.GlobalUpper
public import Papers.arxiv_2311_04065.UpperEnvelope
public import Papers.arxiv_2311_04065.EnvelopesMinorant
public import Papers.arxiv_2311_04065.EnvelopesMajorantIterates
public import Papers.arxiv_2311_04065.Envelopes

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2311_04065.DeformedODE
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Back to the Heat Conduction Equation and the Zero-Ambient (`t = 0`) Limit

Formalization of Section 6 of Halic (`arXiv:2311.04065`):

1. **Physical-temperature envelope transfers
   (`uHeat b t x = t * yHeat (scaledParam b t) t⁻¹ (1 - x)`)**:
   global upper and lower envelopes `uHeat_le_t_mul_yTildePlus`, `t_mul_yTildeMinus_le_uHeat`,
   Runge–Kutta shooting enclosure `t_mul_yRKMinus_le_uHeat_le_t_mul_yRKPlus`, and partial
   boundary-layer enclosures `t_mul_yPartialMinus_le_uHeat`, `uHeat_le_t_mul_yPartialPlus`,
   `uHeat_partial_enclosure`.
2. **Zero-ambient (`t = 0`) upper envelope (Proposition 6.1)**:
   `uZeroPlus b x = (1 + (3 √2 / (2 √5)) b x)^{-2/3}`, its ODE `u'' = b² u⁴`, its limit
   `lim_{t→0+} t * yTildePlus (scaledParam b t) t (1 - x) = uZeroPlus b x`, strict comparison
   `uZero_lt_uZeroPlus`, strict monotonicity `uZeroPlus_sub_uZero_strictMonoOn`, maximum error at
   `x = 1` (`uZeroPlus_sub_uZero_max_at_one`), and refutation of Proposition 6.1's `"x = 0"` prose
   typo (`uZeroPlus_sub_uZero_at_zero_erratum`).
3. **Asymptotic shooting constant `Γ` and shooting profile `w_{0,Γ}`**:
   `zeroGammaApprox`, the limit `tendsto_zeroGammaApprox`, the strict parameter ordering
   `zeroGammaApprox_lt_uZeroGamma`, and the two-sided enclosure `uZero_lt_wZeroGamma_lt_uZeroPlus`.

## Source correspondence

* `heat-arxiv.tex`, Section 6 (`\label{sct:back-heat}`, lines
  1286–1413), equations `\label{eq:Gamma}` and `\label{eq:w0}`.

## Formalization Notes

* In Proposition 6.1 (`heat-arxiv.tex`, line 1300), the prose states that the maximal error
  `uZeroPlus b x - uZero b x` is attained at `x = 0`; in fact `uZeroPlus b - uZero b` is strictly
  increasing on `[0, 1]` (`uZeroPlus_sub_uZero_strictMonoOn`), vanishes at `x = 0`, and attains
  its strict maximum at `x = 1` (`uZeroPlus_sub_uZero_max_at_one`,
  `uZeroPlus_sub_uZero_at_zero_erratum`), matching the printed formula `(1 + (3√2/(2√5)) b)^{-2/3}`.
-/

public section

namespace Papers.arxiv_2311_04065

open Filter MeasureTheory Set Topology

/-! ### 1. Envelope Transfers to Physical Temperature `uHeat` -/

/-- Global upper envelope for `uHeat`: `uHeat b t x ≤ t * yTildePlus (scaledParam b t) t (1 - x)`
on `[0, 1]`. -/
theorem uHeat_le_t_mul_yTildePlus {b t x : ℝ} (hb : 0 < b) (ht0 : 0 < t) (ht1 : t < 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    uHeat b t x ≤ t * yTildePlus (scaledParam b t) t (1 - x) := by
  rw [uHeat_def]
  exact mul_le_mul_of_nonneg_left
    (yHeat_le_yTildePlus (scaledParam_pos hb ht0) ht0 ht1 (1 - x)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩) ht0.le

/-- Global lower envelope for `uHeat` when `1 < (3 / 2) * √2 * bTildeMinus (scaledParam b t) t`. -/
theorem t_mul_yTildeMinus_le_uHeat {b t x : ℝ} (hb : 0 < b) (ht0 : 0 < t) (ht1 : t < 1)
    (hlam : 1 < (3 / 2) * Real.sqrt 2 * bTildeMinus (scaledParam b t) t)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    t * yTildeMinus (scaledParam b t) t (1 - x) ≤ uHeat b t x := by
  rw [uHeat_def]
  exact mul_le_mul_of_nonneg_left
    (yTildeMinus_le_yHeat (scaledParam_pos hb ht0) ht0 ht1 hlam (1 - x)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩) ht0.le

/-- Global lower envelope for `uHeat` when `1 ≤ scaledParam b t` and `0 < t < 1`. -/
theorem t_mul_yTildeMinus_le_uHeat_of_one_le_B {b t x : ℝ} (hb : 0 < b) (ht0 : 0 < t)
    (ht1 : t < 1) (hB : 1 ≤ scaledParam b t) (hx : x ∈ Icc (0 : ℝ) 1) :
    t * yTildeMinus (scaledParam b t) t (1 - x) ≤ uHeat b t x :=
  t_mul_yTildeMinus_le_uHeat hb ht0 ht1 (one_lt_lambdaMinus_of_one_le_B hB ht0 ht1) hx

/-- Two-sided Runge–Kutta shooting enclosure and error bound for `uHeat b t x` on `[0, 1]`. -/
theorem t_mul_yRKMinus_le_uHeat_le_t_mul_yRKPlus {b t : ℝ} (hb : 0 < b) (ht0 : 0 < t)
    (ht1 : t < 1)
    (hI : 1 ≤ ∫ z in (-1 : ℝ)..t⁻¹,
      (Real.sqrt 2 * scaledParam b t *
        Real.sqrt (heatPoly z + deltaUpperBound (scaledParam b t) t))⁻¹)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    t * yRKMinus (scaledParam b t) t (1 - x) ≤ uHeat b t x ∧
      uHeat b t x ≤ t * yRKPlus (scaledParam b t) t (1 - x) ∧
      t * yRKMinus (scaledParam b t) t (1 - x) ≤ t * yRK (scaledParam b t) t (1 - x) ∧
      t * yRK (scaledParam b t) t (1 - x) ≤ t * yRKPlus (scaledParam b t) t (1 - x) ∧
      |uHeat b t x - t * yRK (scaledParam b t) t (1 - x)| ≤
        t * (yRKPlus (scaledParam b t) t (1 - x) - yRKMinus (scaledParam b t) t (1 - x)) := by
  have hx' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := yRKMinus_le_yHeat_le_yRKPlus (scaledParam_pos hb ht0) ht0 ht1 hI
    (1 - x) hx'
  rw [uHeat_def]
  refine ⟨mul_le_mul_of_nonneg_left h1 ht0.le, mul_le_mul_of_nonneg_left h2 ht0.le,
    mul_le_mul_of_nonneg_left h3 ht0.le, mul_le_mul_of_nonneg_left h4 ht0.le, ?_⟩
  rw [← mul_sub, abs_mul, abs_of_pos ht0]
  exact mul_le_mul_of_nonneg_left h5 ht0.le

/-- Equivalence between the physical boundary-layer interval `[√t, 1]` for `uHeat` and
`[√(t⁻¹), t⁻¹]` for `yHeat`. -/
theorem uHeat_mem_sqrt_iff_yHeat_mem {b t x : ℝ} (ht0 : 0 < t) :
    uHeat b t x ∈ Icc (Real.sqrt t) 1 ↔
      yHeat (scaledParam b t) t⁻¹ (1 - x) ∈ Icc (Real.sqrt t⁻¹) t⁻¹ := by
  have hts : t * Real.sqrt t⁻¹ = Real.sqrt t := by
    have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    rw [Real.sqrt_inv, ← div_eq_mul_inv, div_eq_iff hrt.ne', Real.mul_self_sqrt ht0.le]
  have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
  rw [uHeat_def, mem_Icc, mem_Icc, ← hts, mul_le_mul_iff_right₀ ht0]
  refine and_congr Iff.rfl ?_
  rw [← hti, mul_le_mul_iff_right₀ ht0]

/-- Partial boundary-layer lower envelope for `uHeat` when `1 < (3 / 2) * √2 * bPartialMinus`
on the boundary layer `uHeat b t x ∈ [√t, 1]`. -/
theorem t_mul_yPartialMinus_le_uHeat {b t x : ℝ} (hb : 0 < b) (ht : t ∈ Ioo (0 : ℝ) (2 / 3))
    (hlam : 1 < (3 / 2) * Real.sqrt 2 * bPartialMinus (scaledParam b t) t)
    (hx : x ∈ Icc (0 : ℝ) 1) (hu : uHeat b t x ∈ Icc (Real.sqrt t) 1) :
    t * yPartialMinus (scaledParam b t) t (1 - x) ≤ uHeat b t x := by
  rw [uHeat_mem_sqrt_iff_yHeat_mem ht.1] at hu
  rw [uHeat_def]
  exact mul_le_mul_of_nonneg_left
    ((yPartialMinus_le_yHeat (scaledParam_pos hb ht.1) ht hlam).2 (1 - x)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ hu) ht.1.le

/-- Partial boundary-layer lower envelope for `uHeat` when `1 ≤ scaledParam b t` and
`t ∈ (0, 2 / 3)` on `uHeat b t x ∈ [√t, 1]`. -/
theorem t_mul_yPartialMinus_le_uHeat_of_one_le_B {b t x : ℝ} (hb : 0 < b)
    (ht : t ∈ Ioo (0 : ℝ) (2 / 3)) (hB : 1 ≤ scaledParam b t) (hx : x ∈ Icc (0 : ℝ) 1)
    (hu : uHeat b t x ∈ Icc (Real.sqrt t) 1) :
    t * yPartialMinus (scaledParam b t) t (1 - x) ≤ uHeat b t x :=
  t_mul_yPartialMinus_le_uHeat hb ht (one_lt_lambdaPartialMinus_of_one_le_B hB ht) hx hu

/-- Partial boundary-layer upper envelope for `uHeat` when `1 ≤ scaledParam b t` and
`t ∈ (0, 1 / 2)` on `uHeat b t x ∈ [√t, 1]`. -/
theorem uHeat_le_t_mul_yPartialPlus {b t x : ℝ} (hB : 1 ≤ scaledParam b t)
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) (hx : x ∈ Icc (0 : ℝ) 1)
    (hu : uHeat b t x ∈ Icc (Real.sqrt t) 1) :
    uHeat b t x ≤ t * yPartialPlus (scaledParam b t) t (1 - x) := by
  rw [uHeat_mem_sqrt_iff_yHeat_mem ht.1] at hu
  rw [uHeat_def]
  exact mul_le_mul_of_nonneg_left
    ((yHeat_le_yPartialPlus hB ht).2 (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ hu) ht.1.le

/-- Combined two-sided partial boundary-layer enclosure for `uHeat` with error bound
scaled by `t`, for `1 ≤ scaledParam b t` and `t ∈ (0, 1 / 2)` on `uHeat b t x ∈ [√t, 1]`. -/
theorem uHeat_partial_enclosure {b t x : ℝ} (hb : 0 < b) (hB : 1 ≤ scaledParam b t)
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) (hx : x ∈ Icc (0 : ℝ) 1)
    (hu : uHeat b t x ∈ Icc (Real.sqrt t) 1) :
    t * yPartialMinus (scaledParam b t) t (1 - x) ≤ uHeat b t x ∧
      uHeat b t x ≤ t * yPartialPlus (scaledParam b t) t (1 - x) ∧
      uHeat b t x - t * yPartialMinus (scaledParam b t) t (1 - x) ≤
        t * (yPartialPlus (scaledParam b t) t (1 - x) -
          yPartialMinus (scaledParam b t) t (1 - x)) := by
  have ht_23 : t ∈ Ioo (0 : ℝ) (2 / 3) := ⟨ht.1, by linarith [ht.2]⟩
  have hlo := t_mul_yPartialMinus_le_uHeat_of_one_le_B hb ht_23 hB hx hu
  have hhi := uHeat_le_t_mul_yPartialPlus hB ht hx hu
  exact ⟨hlo, hhi, by linarith⟩

/-! ### 2. Zero-Ambient (`t = 0`) Upper Envelope `uZeroPlus` (Proposition 6.1) -/

/-- Explicit zero-ambient (`t = 0`) upper envelope `ũ_{0+}(b, x) = (1 + (3 √2 / (2 √5)) b x)^{-2/3}`
in Proposition 6.1. -/
noncomputable def uZeroPlus (b x : ℝ) : ℝ :=
  (1 + (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b * x) ^ (-(2 : ℝ) / 3)

/-- Unfolding identity for `uZeroPlus`. -/
theorem uZeroPlus_def (b x : ℝ) :
    uZeroPlus b x = (1 + (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b * x) ^ (-(2 : ℝ) / 3) := by
  unfold uZeroPlus; rfl

/-- Left boundary value `uZeroPlus b 0 = 1`. -/
@[simp]
theorem uZeroPlus_at_zero (b : ℝ) : uZeroPlus b 0 = 1 := by
  rw [uZeroPlus_def, mul_zero, add_zero, Real.one_rpow]

private lemma uZeroPlus_base_pos {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) :
    0 < 1 + (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b * x := by
  have h1 : 0 ≤ (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b * x := by positivity
  linarith

/-- Positivity of `uZeroPlus b x` for `0 ≤ b` and `0 ≤ x`. -/
theorem uZeroPlus_pos {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) : 0 < uZeroPlus b x := by
  rw [uZeroPlus_def]; exact Real.rpow_pos_of_pos (uZeroPlus_base_pos hb hx) _

/-- Upper bound `uZeroPlus b x ≤ 1` for `0 ≤ b` and `0 ≤ x`. -/
theorem uZeroPlus_le_one {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) : uZeroPlus b x ≤ 1 := by
  rw [uZeroPlus_def, show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring,
    Real.rpow_neg (uZeroPlus_base_pos hb hx).le, inv_le_one_iff₀]
  right
  have h1 : 0 ≤ (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b * x := by positivity
  exact Real.one_le_rpow (by linarith) (by norm_num)

/-- `b ↦ uZeroPlus b x` is strictly decreasing on `[0, ∞)` for `0 < x` (in particular the
maximal error `uZeroPlus b 1` decreases with `b`). -/
theorem uZeroPlus_strictAntiOn_b {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (fun b ↦ uZeroPlus b x) (Ici 0) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  dsimp only
  have hpos₁ := uZeroPlus_base_pos (mem_Ici.mp hb₁) hx.le
  have hpos₂ := uZeroPlus_base_pos (mem_Ici.mp hb₂) hx.le
  have hcoef : 0 < (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * x := by positivity
  have hbase : 1 + (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b₁ * x <
      1 + (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b₂ * x := by nlinarith
  rw [uZeroPlus_def, uZeroPlus_def, show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring,
    Real.rpow_neg hpos₁.le, Real.rpow_neg hpos₂.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hpos₁ _)
    (Real.rpow_lt_rpow hpos₁.le hbase (by norm_num))

/-- First-order ODE `uZeroPlus' = -(√2 b / √5) uZeroPlus^{5/2}` for `0 ≤ b` and `0 ≤ x`. -/
theorem uZeroPlus_hasDerivAt {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) :
    HasDerivAt (uZeroPlus b)
      (-(Real.sqrt 2 * b / Real.sqrt 5 * uZeroPlus b x ^ ((5 : ℝ) / 2))) x := by
  let k : ℝ := (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b
  have hbase_pos : 0 < 1 + k * x := uZeroPlus_base_pos hb hx
  have hlin : HasDerivAt (fun w : ℝ ↦ 1 + k * w) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).const_add 1
  have hrpow := hlin.rpow_const (p := -(2 : ℝ) / 3) (Or.inl hbase_pos.ne')
  have heq : (fun w : ℝ ↦ (1 + k * w) ^ (-(2 : ℝ) / 3)) = uZeroPlus b := by
    ext w; rw [uZeroPlus_def]
  rw [heq] at hrpow
  refine hrpow.congr_deriv ?_
  have hbase_eq : 1 + k * x = 1 + (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b * x := by
    dsimp [k]
  have hpow : (1 + k * x) ^ (-(2 : ℝ) / 3 - 1) = uZeroPlus b x ^ ((5 : ℝ) / 2) := by
    rw [uZeroPlus_def, ← hbase_eq, ← Real.rpow_mul hbase_pos.le]
    congr 1; norm_num
  rw [hpow]; dsimp [k]; ring

/-- Second-order ODE `uZeroPlus'' = b² uZeroPlus⁴` for `0 ≤ b` and `0 < x`. -/
theorem uZeroPlus_hasDerivAt_second {b x : ℝ} (hb : 0 ≤ b) (hx : 0 < x) :
    HasDerivAt (deriv (uZeroPlus b)) (b ^ 2 * uZeroPlus b x ^ 4) x := by
  let c : ℝ := -(Real.sqrt 2 * b / Real.sqrt 5)
  have h52 : HasDerivAt (fun w : ℝ ↦ uZeroPlus b w ^ ((5 : ℝ) / 2))
      (c * uZeroPlus b x ^ ((5 : ℝ) / 2) * ((5 : ℝ) / 2) *
        uZeroPlus b x ^ ((5 : ℝ) / 2 - 1)) x := by
    have hu := uZeroPlus_hasDerivAt hb hx.le
    have hp := hu.rpow_const (p := (5 : ℝ) / 2) (Or.inl (uZeroPlus_pos hb hx.le).ne')
    refine hp.congr_deriv ?_
    dsimp [c]; ring
  have hderiv_nhds : ∀ᶠ w in 𝓝 x,
      deriv (uZeroPlus b) w = c * uZeroPlus b w ^ ((5 : ℝ) / 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with w hw
    rw [(uZeroPlus_hasDerivAt hb hw.le).deriv]
    dsimp [c]; ring
  refine ((h52.const_mul c).congr_of_eventuallyEq hderiv_nhds).congr_deriv ?_
  have hu_pos : 0 < uZeroPlus b x := uZeroPlus_pos hb hx.le
  have hpow4 : uZeroPlus b x ^ ((5 : ℝ) / 2 - 1) * uZeroPlus b x ^ ((5 : ℝ) / 2) =
      uZeroPlus b x ^ 4 := by
    rw [← Real.rpow_add hu_pos, ← Real.rpow_natCast]; congr 1; norm_num
  have hcsq : c * (5 / 2 * c) = b ^ 2 := by
    dsimp [c]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc -(Real.sqrt 2 * b / Real.sqrt 5) * (5 / 2 * -(Real.sqrt 2 * b / Real.sqrt 5))
        = (Real.sqrt 2 ^ 2 * b ^ 2 / Real.sqrt 5 ^ 2) * (5 / 2) := by ring
      _ = b ^ 2 := by rw [hs2, hs5]; ring
  calc c * (c * uZeroPlus b x ^ ((5 : ℝ) / 2) * ((5 : ℝ) / 2) *
          uZeroPlus b x ^ ((5 : ℝ) / 2 - 1))
      = (c * (5 / 2 * c)) *
          (uZeroPlus b x ^ ((5 : ℝ) / 2 - 1) * uZeroPlus b x ^ ((5 : ℝ) / 2)) := by ring
    _ = b ^ 2 * uZeroPlus b x ^ 4 := by rw [hcsq, hpow4]

private lemma tendsto_tildeQPlus_zero : Tendsto tildeQPlus (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hcont : ContinuousAt
      (fun t : ℝ ↦ Real.sqrt ((1 - t ^ 3) * (5 + t ^ 3) / (5 * (1 - t ^ 4)))) 0 := by
    refine ContinuousAt.sqrt ?_
    refine (((continuousAt_const.sub (continuousAt_id.pow 3)).mul
      (continuousAt_const.add (continuousAt_id.pow 3))).div
      (continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 4)))
      (by norm_num))
  have hval : tildeQPlus 0 = 1 := by rw [tildeQPlus_def]; norm_num
  have heq : (fun t : ℝ ↦ Real.sqrt ((1 - t ^ 3) * (5 + t ^ 3) / (5 * (1 - t ^ 4)))) =
      tildeQPlus := by
    ext t; rw [tildeQPlus_def]
  rw [heq] at hcont
  have htend : Tendsto tildeQPlus (𝓝 0) (𝓝 (tildeQPlus 0)) := hcont
  rw [hval] at htend
  exact htend.mono_left nhdsWithin_le_nhds

private lemma tendsto_rpow_three_halves_nhdsGT :
    Tendsto (fun t : ℝ ↦ t ^ ((3 : ℝ) / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : ContinuousAt (fun t : ℝ ↦ t ^ ((3 : ℝ) / 2)) 0 :=
      Real.continuousAt_rpow_const 0 ((3 : ℝ) / 2) (Or.inr (by norm_num))
    simpa [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.rpow_pos_of_pos ht _

private lemma tendsto_tanh_div_nhdsNE_zero :
    Tendsto (fun w : ℝ ↦ Real.tanh w / w) (𝓝[≠] 0) (𝓝 1) := by
  have hd := (Real.hasDerivAt_tanh 0).tendsto_slope_zero
  simp only [Real.tanh_zero, Real.cosh_zero, one_pow, div_one, sub_zero, smul_eq_mul] at hd
  simpa [div_eq_inv_mul] using hd

private lemma tendsto_uArg_div_rpow {b x : ℝ} :
    Tendsto
      (fun t : ℝ ↦ (Real.artanh (t ^ ((3 : ℝ) / 2)) +
        (3 / 2) * Real.sqrt 2 * tildeBPlus (scaledParam b t) t * x) / t ^ ((3 : ℝ) / 2))
      (𝓝[>] 0) (𝓝 (1 + (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b * x)) := by
  have h_art : Tendsto (fun t : ℝ ↦ Real.artanh (t ^ ((3 : ℝ) / 2)) / t ^ ((3 : ℝ) / 2))
      (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_artanh_div_nhdsNE_zero.comp
      (tendsto_rpow_three_halves_nhdsGT.mono_right (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h))
  have h_q : Tendsto (fun t : ℝ ↦ (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b * x / tildeQPlus t)
      (𝓝[>] 0) (𝓝 ((3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b * x / 1)) :=
    tendsto_const_nhds.div tendsto_tildeQPlus_zero one_ne_zero
  rw [div_one] at h_q
  have hev : (fun t : ℝ ↦ (Real.artanh (t ^ ((3 : ℝ) / 2)) +
      (3 / 2) * Real.sqrt 2 * tildeBPlus (scaledParam b t) t * x) / t ^ ((3 : ℝ) / 2)) =ᶠ[𝓝[>] 0]
      (fun t : ℝ ↦ Real.artanh (t ^ ((3 : ℝ) / 2)) / t ^ ((3 : ℝ) / 2) +
        (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b * x / tildeQPlus t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hs_ne : t ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    rw [tildeBPlus_def, scaledParam_def]
    field_simp [hs_ne]
  exact (h_art.add h_q).congr' hev.symm

/-- **Proposition 6.1 limit**:
`lim_{t → 0+} t * yTildePlus (scaledParam b t) t (1 - x) = uZeroPlus b x`
for `0 ≤ b` and `0 ≤ x`. -/
theorem tendsto_t_mul_yTildePlus_zero {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) :
    Tendsto (fun t : ℝ ↦ t * yTildePlus (scaledParam b t) t (1 - x))
      (𝓝[>] 0) (𝓝 (uZeroPlus b x)) := by
  let L : ℝ := 1 + (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b * x
  have hL_pos : 0 < L := uZeroPlus_base_pos hb hx
  let s : ℝ → ℝ := fun t ↦ t ^ ((3 : ℝ) / 2)
  let u : ℝ → ℝ := fun t ↦
    Real.artanh (s t) + (3 / 2) * Real.sqrt 2 * tildeBPlus (scaledParam b t) t * x
  have hu_div : Tendsto (fun t ↦ u t / s t) (𝓝[>] 0) (𝓝 L) := tendsto_uArg_div_rpow
  have hs_tend : Tendsto s (𝓝[>] 0) (𝓝 0) :=
    tendsto_rpow_three_halves_nhdsGT.mono_right nhdsWithin_le_nhds
  have hu_tend : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have heq : (fun t ↦ u t / s t * s t) =ᶠ[𝓝[>] 0] u := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne'
    have hmul := (hu_div.mul hs_tend).congr' heq
    simpa only [L, mul_zero] using hmul
  have hu_pos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < u t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hs0 : 0 < s t := Real.rpow_pos_of_pos ht.1 _
    have hs1 : s t < 1 := Real.rpow_lt_one ht.1.le ht.2 (by norm_num)
    have hart : 0 < Real.artanh (s t) := lt_of_lt_of_le hs0 (Real.self_le_artanh hs0.le hs1)
    have hq_pos : 0 < tildeQPlus t :=
      lt_trans (Real.sqrt_pos.mpr (by norm_num)) (tildeQPlus_mem_Ioo ht.1 ht.2).1
    have htB : 0 ≤ tildeBPlus (scaledParam b t) t := by
      rw [tildeBPlus_def]; exact div_nonneg (scaledParam_nonneg hb ht.1.le) hq_pos.le
    dsimp [u]; positivity
  have hu_ne : Tendsto u (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
      (hu_pos_ev.mono fun _ h ↦ h.ne')
  have htanh_div : Tendsto (fun t ↦ Real.tanh (u t) / u t) (𝓝[>] 0) (𝓝 1) :=
    tendsto_tanh_div_nhdsNE_zero.comp hu_ne
  have hquot : Tendsto (fun t ↦ Real.tanh (u t) / s t) (𝓝[>] 0) (𝓝 L) := by
    have heq : (fun t ↦ (Real.tanh (u t) / u t) * (u t / s t)) =ᶠ[𝓝[>] 0]
        (fun t ↦ Real.tanh (u t) / s t) := by
      filter_upwards [hu_pos_ev] with t hu
      field_simp [hu.ne']
    have hmul := (htanh_div.mul hu_div).congr' heq
    simpa only [one_mul] using hmul
  have hrpow : Tendsto (fun t ↦ (Real.tanh (u t) / s t) ^ (-(2 : ℝ) / 3))
      (𝓝[>] 0) (𝓝 (L ^ (-(2 : ℝ) / 3))) :=
    (Real.continuousAt_rpow_const L (-(2 : ℝ) / 3) (Or.inl hL_pos.ne')).tendsto.comp hquot
  have hev_eq : (fun t ↦ (Real.tanh (u t) / s t) ^ (-(2 : ℝ) / 3)) =ᶠ[𝓝[>] 0]
      (fun t ↦ t * yTildePlus (scaledParam b t) t (1 - x)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hu_pos_ev] with t ht hu
    have hs0 : 0 < s t := Real.rpow_pos_of_pos ht.1 _
    have hth0 : 0 < Real.tanh (u t) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos _)
    have ht_eq : t = s t ^ ((2 : ℝ) / 3) := by
      dsimp [s]; rw [← Real.rpow_mul ht.1.le]; norm_num
    rw [yTildePlus_def, sub_sub_cancel]
    change (Real.tanh (u t) / s t) ^ (-(2 : ℝ) / 3) = t * Real.tanh (u t) ^ (-(2 : ℝ) / 3)
    rw [div_eq_mul_inv, Real.mul_rpow hth0.le (inv_nonneg.mpr hs0.le),
      show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg (inv_nonneg.mpr hs0.le),
      Real.inv_rpow hs0.le, inv_inv, ← ht_eq, mul_comm]
  rw [uZeroPlus_def]; exact hrpow.congr' hev_eq

/-- Global upper bound `uZero b x ≤ uZeroPlus b x` on `[0, 1]` for `0 < b`. -/
theorem uZero_le_uZeroPlus {b : ℝ} (hb : 0 < b) :
    ∀ x ∈ Icc (0 : ℝ) 1, uZero b x ≤ uZeroPlus b x := by
  have hu0 := uZero_isZeroAmbientHeatBVP hb
  have hstrict : StrictMonoOn (fun z : ℝ ↦ b ^ 2 * z ^ 4) (Icc 0 1) := fun z₁ hz₁ z₂ _ hlt ↦
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hz₁.1 (by decide)) (sq_pos_of_pos hb)
  have hcont : ContinuousOn (uZeroPlus b) (Icc 0 1) := fun x hx ↦
    (uZeroPlus_hasDerivAt hb.le hx.1).continuousAt.continuousWithinAt
  refine secondOrderBVP_comparison_le zero_lt_one zero_le_one hcont hu0.1
    (fun x hx ↦ ⟨(uZeroPlus_pos hb.le hx.1).le, uZeroPlus_le_one hb.le hx.1⟩) hu0.2.1
    (fun x hx ↦ ?_) hu0.2.2.1 (Or.inl hstrict) (fun _ _ ↦ le_rfl)
    (by rw [hu0.2.2.2.1, uZeroPlus_at_zero])
    (by rw [hu0.2.2.2.2]; exact (uZeroPlus_pos hb.le zero_le_one).le)
  exact ⟨(uZeroPlus_hasDerivAt hb.le hx.1.le).deriv ▸ uZeroPlus_hasDerivAt hb.le hx.1.le,
    uZeroPlus_hasDerivAt_second hb.le hx.1⟩

/-- Strict monotonicity of the approximation error `uZeroPlus b x - uZero b x` on `[0, 1]`. -/
theorem uZeroPlus_sub_uZero_strictMonoOn {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (fun x ↦ uZeroPlus b x - uZero b x) (Icc 0 1) := by
  let d : ℝ → ℝ := fun x ↦ uZeroPlus b x - uZero b x
  have hu0 := uZero_isZeroAmbientHeatBVP hb
  have hcont_p : ContinuousOn (uZeroPlus b) (Icc 0 1) := fun x hx ↦
    (uZeroPlus_hasDerivAt hb.le hx.1).continuousAt.continuousWithinAt
  have hconv : ConvexOn ℝ (Icc 0 1) d := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (f' := fun x ↦ deriv (uZeroPlus b) x - deriv (uZero b) x)
      (f'' := fun x ↦ b ^ 2 * uZeroPlus b x ^ 4 - b ^ 2 * uZero b x ^ 4)
      (hcont_p.sub hu0.1) ?_ ?_ ?_
    · rw [interior_Icc]; intro x hx
      exact ((uZeroPlus_hasDerivAt hb.le hx.1.le).deriv ▸
        uZeroPlus_hasDerivAt hb.le hx.1.le |>.sub (hu0.2.2.1 x hx).1).hasDerivWithinAt
    · rw [interior_Icc]; intro x hx
      exact ((uZeroPlus_hasDerivAt_second hb.le hx.1).sub
        (hu0.2.2.1 x hx).2).hasDerivWithinAt
    · rw [interior_Icc]; intro x hx
      have hx_c := Ioo_subset_Icc_self hx
      have h0 : 0 ≤ uZero b x := (hu0.2.1 x hx_c).1
      have hle : uZero b x ≤ uZeroPlus b x := uZero_le_uZeroPlus hb x hx_c
      have hp : uZero b x ^ 4 ≤ uZeroPlus b x ^ 4 := pow_le_pow_left₀ h0 hle 4
      nlinarith [sq_nonneg b]
  let c₀ : ℝ := Real.sqrt 2 * b / Real.sqrt 5 * (Real.sqrt (1 + uZeroGamma b) - 1)
  have hγ : 0 < uZeroGamma b := uZeroGamma_pos hb
  have hc₀_pos : 0 < c₀ := by
    have h1 : 1 < Real.sqrt (1 + uZeroGamma b) := by
      rw [Real.lt_sqrt zero_le_one]; linarith
    dsimp [c₀]; positivity
  have hd0 : HasDerivWithinAt d c₀ (Icc 0 1) 0 := by
    have hp0 := (uZeroPlus_hasDerivAt hb.le le_rfl).hasDerivWithinAt (s := Icc 0 1)
    have hu_0 := uZero_hasDerivWithinAt hb ⟨le_rfl, zero_le_one⟩
    rw [uZeroPlus_at_zero] at hp0
    rw [hu0.2.2.2.1] at hu_0
    refine (hp0.sub hu_0).congr_deriv ?_
    rw [Real.one_rpow, one_pow, mul_one]; dsimp [c₀]; ring
  have hd0_val : d 0 = 0 := by dsimp [d]; rw [uZeroPlus_at_zero, hu0.2.2.2.1, sub_self]
  have hsec_pos : ∀ {x}, x ∈ Ioc (0 : ℝ) 1 → c₀ ≤ d x / x := by
    intro x hx
    have hx_Icc : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
    have htend : Tendsto (fun s : ℝ ↦ s⁻¹ • (d s - d 0)) (𝓝[>] 0) (𝓝 c₀) := by
      have h0 := hasDerivWithinAt_iff_tendsto_slope.mp hd0
      have hslope_eq : slope d 0 = fun s : ℝ ↦ s⁻¹ • (d s - d 0) := by
        ext s; simp [slope, vsub_eq_sub]
      rw [hslope_eq] at h0
      have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1 \ {0}] 0 := by
        refine nhdsWithin_le_iff.mpr ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
        exact ⟨⟨hz.1.le, hz.2.le⟩, hz.1.ne'⟩
      exact h0.mono_left hnhds
    have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (d s - d 0) ≤ d x / x := by
      filter_upwards [Ioo_mem_nhdsGT hx.1] with s hs
      have hs0 : 0 < s := hs.1
      have hsx : s < x := hs.2
      have ha_nn : 0 ≤ 1 - s / x := by rw [sub_nonneg]; exact (div_le_one hx.1).mpr hsx.le
      have hb_nn : 0 ≤ s / x := div_nonneg hs0.le hx.1.le
      have hab_eq : (1 - s / x) + s / x = 1 := by ring
      have hcomb := hconv.2 ⟨le_rfl, zero_le_one⟩ hx_Icc ha_nn hb_nn hab_eq
      simp only [smul_eq_mul, mul_zero, zero_add] at hcomb
      have heq : (s / x) * x = s := div_mul_cancel₀ s hx.1.ne'
      rw [heq, hd0_val, mul_zero, zero_add] at hcomb
      rw [hd0_val, sub_zero, smul_eq_mul, inv_mul_eq_div, div_le_div_iff₀ hs0 hx.1]
      nlinarith [mul_le_mul_of_nonneg_right hcomb hx.1.le,
        show (s / x) * d x * x = s * d x by field_simp [hx.1.ne']]
    exact le_of_tendsto htend hbound
  intro x₁ hx₁ x₂ hx₂ hlt
  rcases eq_or_lt_of_le hx₁.1 with rfl | hx₁0
  · have hpos := lt_of_lt_of_le hc₀_pos (hsec_pos ⟨hlt, hx₂.2⟩)
    rw [div_pos_iff] at hpos
    rcases hpos with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  · have h1 := lt_of_lt_of_le hc₀_pos (hsec_pos ⟨hx₁0, hx₁.2⟩)
    have ha_nn : 0 ≤ 1 - x₁ / x₂ := by
      rw [sub_nonneg]; exact (div_le_one (lt_trans hx₁0 hlt)).mpr hlt.le
    have hb_nn : 0 ≤ x₁ / x₂ := div_nonneg hx₁.1 (lt_trans hx₁0 hlt).le
    have hab_eq : (1 - x₁ / x₂) + x₁ / x₂ = 1 := by ring
    have hcomb := hconv.2 ⟨le_rfl, zero_le_one⟩ hx₂ ha_nn hb_nn hab_eq
    simp only [smul_eq_mul, mul_zero, zero_add] at hcomb
    have heq : x₁ / x₂ * x₂ = x₁ := div_mul_cancel₀ x₁ (lt_trans hx₁0 hlt).ne'
    rw [heq, hd0_val, mul_zero, zero_add] at hcomb
    have hx₂_pos : 0 < x₂ := lt_trans hx₁0 hlt
    have hprod : d x₁ * x₂ ≤ x₁ * d x₂ := by
      have hm := mul_le_mul_of_nonneg_right hcomb hx₂_pos.le
      rwa [show (x₁ / x₂) * d x₂ * x₂ = x₁ * d x₂ by field_simp [hx₂_pos.ne']] at hm
    have hx₁d : 0 < d x₁ := by
      rw [lt_div_iff₀ hx₁0] at h1; linarith
    have hstep : 0 < (d x₂ - d x₁) * x₁ := by nlinarith
    exact sub_pos.mp ((mul_pos_iff_of_pos_right hx₁0).mp hstep)

/-- Strict upper bound `uZero b x < uZeroPlus b x` on `(0, 1]` for `0 < b`. -/
theorem uZero_lt_uZeroPlus {b x : ℝ} (hb : 0 < b) (hx : x ∈ Ioc (0 : ℝ) 1) :
    uZero b x < uZeroPlus b x := by
  have hu0 := (uZero_isZeroAmbientHeatBVP hb).2.2.2.1
  have hmono := uZeroPlus_sub_uZero_strictMonoOn hb ⟨le_rfl, zero_le_one⟩
    (Ioc_subset_Icc_self hx) hx.1
  simp only [uZeroPlus_at_zero, hu0, sub_self] at hmono
  linarith

/-- **Proposition 6.1 maximum error at `x = 1`**: on `[0, 1]`, `uZeroPlus b x - uZero b x`
attains its maximum at `x = 1` (with strict inequality for `x < 1`), equal to
`(1 + (3 √2 / (2 √5)) b)^{-2/3}`. -/
theorem uZeroPlus_sub_uZero_max_at_one {b : ℝ} (hb : 0 < b) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      uZeroPlus b x - uZero b x ≤ uZeroPlus b 1 - uZero b 1 ∧
        uZeroPlus b 1 - uZero b 1 = uZeroPlus b 1 ∧
        (x < 1 → uZeroPlus b x - uZero b x < uZeroPlus b 1) := by
  have hu1 := (uZero_isZeroAmbientHeatBVP hb).2.2.2.2
  have hmono := uZeroPlus_sub_uZero_strictMonoOn hb
  intro x hx
  have hle : uZeroPlus b x - uZero b x ≤ uZeroPlus b 1 - uZero b 1 :=
    hmono.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2
  refine ⟨hle, by rw [hu1, sub_zero], fun hx1 ↦ ?_⟩
  rw [← sub_zero (uZeroPlus b 1), ← hu1]
  exact hmono hx ⟨zero_le_one, le_rfl⟩ hx1

/-- **Proposition 6.1 erratum (`heat-arxiv.tex`, line 1300)**: the maximal deviation
`uZeroPlus b x - uZero b x` is NOT attained at `x = 0`, where the error vanishes while the error
at `x = 1` is strictly positive. -/
theorem uZeroPlus_sub_uZero_at_zero_erratum {b : ℝ} (hb : 0 < b) :
    uZeroPlus b 0 - uZero b 0 = 0 ∧
      0 < uZeroPlus b 1 - uZero b 1 ∧
      uZeroPlus b 0 - uZero b 0 < uZeroPlus b 1 - uZero b 1 := by
  have hu0 := (uZero_isZeroAmbientHeatBVP hb).2.2.2.1
  have hu1 := (uZero_isZeroAmbientHeatBVP hb).2.2.2.2
  have hpos : 0 < uZeroPlus b 1 := uZeroPlus_pos hb.le zero_le_one
  refine ⟨by rw [uZeroPlus_at_zero, hu0, sub_self], by rw [hu1, sub_zero]; exact hpos, ?_⟩
  rw [uZeroPlus_at_zero, hu0, hu1, sub_self, sub_zero]; exact hpos

/-- Maximal error `uZeroPlus b 1 - uZero b 1` strictly decreases with `b` on `(0, ∞)`
(Proposition 6.1). -/
theorem uZeroPlus_sub_uZero_max_strictAntiOn_b :
    StrictAntiOn (fun b ↦ uZeroPlus b 1 - uZero b 1) (Ioi 0) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  dsimp only
  rw [(uZero_isZeroAmbientHeatBVP hb₁).2.2.2.2,
    (uZero_isZeroAmbientHeatBVP hb₂).2.2.2.2, sub_zero, sub_zero]
  exact uZeroPlus_strictAntiOn_b zero_lt_one hb₁.le hb₂.le hlt

/-! ### 3. Asymptotic Shooting Constant `Γ` and Profile `w_{0,Γ}` -/

/-- Asymptotic zero-ambient shooting constant `Γ(b) = (1 + (3 √2 / (2 √5)) b)^{-10/3}` in
`\label{eq:Gamma}`. -/
noncomputable def zeroGammaApprox (b : ℝ) : ℝ :=
  (1 + (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b) ^ (-(10 : ℝ) / 3)

/-- Unfolding identity for `zeroGammaApprox`. -/
theorem zeroGammaApprox_def (b : ℝ) :
    zeroGammaApprox b = (1 + (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b) ^ (-(10 : ℝ) / 3) := by
  unfold zeroGammaApprox; rfl

/-- Exact identity `zeroGammaApprox b = uZeroPlus b 1 ^ 5` for `0 ≤ b`. -/
theorem zeroGammaApprox_eq_uZeroPlus_pow {b : ℝ} (hb : 0 ≤ b) :
    zeroGammaApprox b = uZeroPlus b 1 ^ 5 := by
  have hbase : 0 ≤ 1 + (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b := by
    simpa only [mul_one] using (uZeroPlus_base_pos hb zero_le_one).le
  rw [zeroGammaApprox_def, uZeroPlus_def, mul_one, ← Real.rpow_natCast _ 5,
    ← Real.rpow_mul hbase]
  congr 1; norm_num

/-- Positivity of `zeroGammaApprox b` for `0 ≤ b`. -/
theorem zeroGammaApprox_pos {b : ℝ} (hb : 0 ≤ b) : 0 < zeroGammaApprox b := by
  rw [zeroGammaApprox_eq_uZeroPlus_pow hb]
  exact pow_pos (uZeroPlus_pos hb zero_le_one) 5

/-- **Equation (6.1)**: both the `t → 0+` limit of
`(t * (√5 / (√2 * b)) * ỹ_+'(0))²` and `(√5 / (√2 * b) * (-ũ_{0+}'(1)))²` equal
`zeroGammaApprox b`. -/
theorem tendsto_zeroGammaApprox {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦
        (t * (Real.sqrt 5 / (Real.sqrt 2 * b)) * deriv (yTildePlus (scaledParam b t) t) 0) ^ 2)
      (𝓝[>] 0) (𝓝 (zeroGammaApprox b)) ∧
    zeroGammaApprox b = (Real.sqrt 5 / (Real.sqrt 2 * b) * (-deriv (uZeroPlus b) 1)) ^ 2 := by
  have hu1_pos : 0 < uZeroPlus b 1 := uZeroPlus_pos hb.le zero_le_one
  refine ⟨?_, ?_⟩
  · have hy1 : Tendsto (fun t : ℝ ↦ t * yTildePlus (scaledParam b t) t 0)
        (𝓝[>] 0) (𝓝 (uZeroPlus b 1)) := by
      simpa only [sub_self] using tendsto_t_mul_yTildePlus_zero hb.le zero_le_one
    have ht3 : Tendsto (fun t : ℝ ↦ t ^ 3) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ t ^ 3) := continuous_pow 3
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hpow52 : Tendsto (fun t : ℝ ↦ (t * yTildePlus (scaledParam b t) t 0) ^ ((5 : ℝ) / 2))
        (𝓝[>] 0) (𝓝 (uZeroPlus b 1 ^ ((5 : ℝ) / 2))) :=
      (Real.continuousAt_rpow_const (uZeroPlus b 1) ((5 : ℝ) / 2)
        (Or.inl hu1_pos.ne')).tendsto.comp hy1
    have hpowm12 : Tendsto
        (fun t : ℝ ↦ t ^ 3 * (t * yTildePlus (scaledParam b t) t 0) ^ (-(1 : ℝ) / 2))
        (𝓝[>] 0) (𝓝 0) := by
      have hm : Tendsto
          (fun t : ℝ ↦ (t * yTildePlus (scaledParam b t) t 0) ^ (-(1 : ℝ) / 2))
          (𝓝[>] 0) (𝓝 (uZeroPlus b 1 ^ (-(1 : ℝ) / 2))) :=
        (Real.continuousAt_rpow_const (uZeroPlus b 1) (-(1 : ℝ) / 2)
          (Or.inl hu1_pos.ne')).tendsto.comp hy1
      have hmul := ht3.mul hm
      rw [zero_mul] at hmul
      exact hmul
    have hnum : Tendsto (fun t : ℝ ↦
        ((t * yTildePlus (scaledParam b t) t 0) ^ ((5 : ℝ) / 2) -
          t ^ 3 * (t * yTildePlus (scaledParam b t) t 0) ^ (-(1 : ℝ) / 2)) / tildeQPlus t)
        (𝓝[>] 0) (𝓝 (uZeroPlus b 1 ^ ((5 : ℝ) / 2))) := by
      have hq := (hpow52.sub hpowm12).div tendsto_tildeQPlus_zero one_ne_zero
      rw [sub_zero, div_one] at hq
      exact hq
    have hsq : Tendsto (fun t : ℝ ↦
        (((t * yTildePlus (scaledParam b t) t 0) ^ ((5 : ℝ) / 2) -
          t ^ 3 * (t * yTildePlus (scaledParam b t) t 0) ^ (-(1 : ℝ) / 2)) / tildeQPlus t) ^ 2)
        (𝓝[>] 0) (𝓝 ((uZeroPlus b 1 ^ ((5 : ℝ) / 2)) ^ 2)) :=
      (continuous_pow 2 : Continuous (fun a : ℝ ↦ a ^ 2)).continuousAt.tendsto.comp hnum
    have heq_rhs : (uZeroPlus b 1 ^ ((5 : ℝ) / 2)) ^ 2 = zeroGammaApprox b := by
      rw [zeroGammaApprox_eq_uZeroPlus_pow hb.le, ← Real.rpow_natCast _ 2,
        ← Real.rpow_natCast _ 5, ← Real.rpow_mul hu1_pos.le]
      congr 1; norm_num
    rw [heq_rhs] at hsq
    have hev : (fun t : ℝ ↦
        (((t * yTildePlus (scaledParam b t) t 0) ^ ((5 : ℝ) / 2) -
          t ^ 3 * (t * yTildePlus (scaledParam b t) t 0) ^ (-(1 : ℝ) / 2)) / tildeQPlus t) ^ 2)
        =ᶠ[𝓝[>] 0]
        (fun t : ℝ ↦
          (t * (Real.sqrt 5 / (Real.sqrt 2 * b)) *
            deriv (yTildePlus (scaledParam b t) t) 0) ^ 2) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hB : 0 < scaledParam b t := scaledParam_pos hb ht.1
      have hq_pos : 0 < tildeQPlus t :=
        lt_trans (Real.sqrt_pos.mpr (by norm_num)) (tildeQPlus_mem_Ioo ht.1 ht.2).1
      have htB : 0 < tildeBPlus (scaledParam b t) t := by rw [tildeBPlus_def]; positivity
      have hT : 1 < t⁻¹ := (one_lt_inv₀ ht.1).mpr ht.2
      have hεC : (1 : ℝ) * 1 < (t⁻¹) ^ ((3 : ℝ) / 2) := by
        simpa using Real.one_lt_rpow hT (by norm_num : (0 : ℝ) < 3 / 2)
      have hev_nhds : yTildePlus (scaledParam b t) t =ᶠ[𝓝 0]
          yDeformed (tildeBPlus (scaledParam b t) t) 1 1 t⁻¹ := by
        filter_upwards [Iio_mem_nhds zero_lt_one] with w hw
        exact yTildePlus_eq_yDeformed hB ht.1 ht.2 hw.le
      have hd0 : HasDerivAt (yTildePlus (scaledParam b t) t)
          (Real.sqrt 2 * deformedSlope (tildeBPlus (scaledParam b t) t) 1 1
            (yTildePlus (scaledParam b t) t 0)) 0 := by
        have hd :=
          (hasDerivAt_yDeformed htB zero_lt_one zero_lt_one hεC zero_le_one).congr_of_eventuallyEq
            hev_nhds
        rwa [← yTildePlus_eq_yDeformed hB ht.1 ht.2 zero_le_one] at hd
      rw [hd0.deriv, deformedSlope_def]
      set y0 := yTildePlus (scaledParam b t) t 0
      have hy0_pos : 0 < y0 := by
        dsimp [y0]; rw [yTildePlus_eq_yDeformed hB ht.1 ht.2 zero_le_one]
        exact yDeformed_pos htB zero_lt_one zero_lt_one hεC zero_le_one
      have hcoeff : t * (Real.sqrt 5 / (Real.sqrt 2 * b)) *
          (Real.sqrt 2 * (2 * tildeBPlus (scaledParam b t) t / (1 + 1))) =
          t ^ ((5 : ℝ) / 2) / tildeQPlus t := by
        rw [tildeBPlus_def, scaledParam_def,
          show t * (Real.sqrt 5 / (Real.sqrt 2 * b)) *
            (Real.sqrt 2 * (2 * (b * t ^ ((3 : ℝ) / 2) / Real.sqrt 5 / tildeQPlus t) / (1 + 1))) =
            (t * t ^ ((3 : ℝ) / 2)) / tildeQPlus t by
              field_simp [hb.ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
                (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne', hq_pos.ne']
              ring]
        congr 1; rw [← Real.rpow_one_add' ht.1.le (by norm_num : (1 : ℝ) + 3 / 2 ≠ 0)]; norm_num
      have hterm1 : t ^ ((5 : ℝ) / 2) * y0 ^ ((5 : ℝ) / 2) = (t * y0) ^ ((5 : ℝ) / 2) :=
        (Real.mul_rpow ht.1.le hy0_pos.le).symm
      have hterm2 :
          t ^ ((5 : ℝ) / 2) * y0 ^ (-(1 : ℝ) / 2) = t ^ 3 * (t * y0) ^ (-(1 : ℝ) / 2) := by
        rw [Real.mul_rpow ht.1.le hy0_pos.le, ← mul_assoc, ← Real.rpow_natCast t 3,
          ← Real.rpow_add ht.1]
        congr 2; norm_num
      have hprod : t * (Real.sqrt 5 / (Real.sqrt 2 * b)) *
          (Real.sqrt 2 * (2 * tildeBPlus (scaledParam b t) t / (1 + 1) *
            (y0 ^ ((5 : ℝ) / 2) + (1 - 1) * 1 * y0 - 1 * 1 ^ 2 * y0 ^ (-(1 : ℝ) / 2)))) =
          ((t * y0) ^ ((5 : ℝ) / 2) - t ^ 3 * (t * y0) ^ (-(1 : ℝ) / 2)) / tildeQPlus t := by
        calc _ = (t * (Real.sqrt 5 / (Real.sqrt 2 * b)) *
              (Real.sqrt 2 * (2 * tildeBPlus (scaledParam b t) t / (1 + 1)))) *
              (y0 ^ ((5 : ℝ) / 2) - y0 ^ (-(1 : ℝ) / 2)) := by ring
          _ = (t ^ ((5 : ℝ) / 2) / tildeQPlus t) * (y0 ^ ((5 : ℝ) / 2) - y0 ^ (-(1 : ℝ) / 2)) := by
              rw [hcoeff]
          _ = (t ^ ((5 : ℝ) / 2) * y0 ^ ((5 : ℝ) / 2) -
              t ^ ((5 : ℝ) / 2) * y0 ^ (-(1 : ℝ) / 2)) / tildeQPlus t := by ring
          _ = _ := by rw [hterm1, hterm2]
      rw [hprod]
    exact hsq.congr' hev
  · rw [(uZeroPlus_hasDerivAt hb.le zero_le_one).deriv, neg_neg,
      show Real.sqrt 5 / (Real.sqrt 2 * b) * (Real.sqrt 2 * b / Real.sqrt 5 *
        uZeroPlus b 1 ^ ((5 : ℝ) / 2)) = uZeroPlus b 1 ^ ((5 : ℝ) / 2) by
          field_simp [hb.ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
            (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'],
      zeroGammaApprox_eq_uZeroPlus_pow hb.le, ← Real.rpow_natCast _ 2,
      ← Real.rpow_natCast _ 5, ← Real.rpow_mul hu1_pos.le]
    congr 1; norm_num

/-- Transit time at `Γ = zeroGammaApprox b` strictly exceeds `1`: `1 < zeroTimeIntegral b Γ` for all
`0 < b`. -/
theorem one_lt_zeroTimeIntegral_zeroGammaApprox {b : ℝ} (hb : 0 < b) :
    1 < zeroTimeIntegral b (zeroGammaApprox b) := by
  let α : ℝ := Real.sqrt 2 * b / Real.sqrt 5
  have hα : 0 < α := by positivity
  let m : ℝ := uZeroPlus b 1
  have hm0 : 0 < m := uZeroPlus_pos hb.le zero_le_one
  have hm1 : m < 1 := by
    have hbase : 0 < 1 + (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b := by
      simpa only [mul_one] using uZeroPlus_base_pos hb.le zero_le_one
    have hterm : 0 < (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b := by positivity
    dsimp [m]; rw [uZeroPlus_def, mul_one, show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring,
      Real.rpow_neg hbase.le, inv_lt_one_iff₀]
    right; exact Real.one_lt_rpow (by linarith) (by norm_num)
  let Γ : ℝ := zeroGammaApprox b
  have hΓ_eq : Γ = m ^ 5 := zeroGammaApprox_eq_uZeroPlus_pow hb.le
  have hΓ_pos : 0 < Γ := zeroGammaApprox_pos hb.le
  have hcont : ContinuousOn (fun u : ℝ ↦ (α * Real.sqrt (u ^ 5 + Γ))⁻¹) (Icc 0 1) :=
    (continuousOn_const.mul ((continuousOn_id.pow 5).add continuousOn_const).sqrt).inv₀ fun u hu ↦
      (mul_pos hα (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (pow_nonneg hu.1 5) hΓ_pos))).ne'
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hcont.mono (Icc_subset_Icc le_rfl hm1.le)).intervalIntegrable_of_Icc (μ := volume) hm0.le)
    ((hcont.mono (Icc_subset_Icc hm0.le le_rfl)).intervalIntegrable_of_Icc (μ := volume) hm1.le)
  have hnonneg_r : 0 ≤ ∫ u in m..1, (α * Real.sqrt (u ^ 5 + Γ))⁻¹ :=
    intervalIntegral.integral_nonneg hm1.le fun u _ ↦ inv_nonneg.mpr (by positivity)
  have hmono_l : ∫ _ in (0 : ℝ)..m, (α * Real.sqrt (2 * Γ))⁻¹ ≤
      ∫ u in (0 : ℝ)..m, (α * Real.sqrt (u ^ 5 + Γ))⁻¹ := by
    refine intervalIntegral.integral_mono_on hm0.le intervalIntegrable_const
      ((hcont.mono (Icc_subset_Icc le_rfl hm1.le)).intervalIntegrable_of_Icc hm0.le) fun u hu ↦ ?_
    have hp : 0 < u ^ 5 + Γ := add_pos_of_nonneg_of_pos (pow_nonneg hu.1 5) hΓ_pos
    exact inv_anti₀ (mul_pos hα (Real.sqrt_pos.mpr hp))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
        have : u ^ 5 ≤ m ^ 5 := pow_le_pow_left₀ hu.1 hu.2 5
        linarith [hΓ_eq])) hα.le)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono_l
  have hrt_eq : Real.sqrt (2 * Γ) = Real.sqrt 2 * (m ^ 2 * Real.sqrt m) := by
    rw [hΓ_eq, show m ^ 5 = (m ^ 2) ^ 2 * m by ring, Real.sqrt_mul zero_le_two,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  have hm32 : m * (Real.sqrt 2 * (m ^ 2 * Real.sqrt m))⁻¹ =
      (Real.sqrt 2 * m ^ ((3 : ℝ) / 2))⁻¹ := by
    have hm_ne : m ≠ 0 := hm0.ne'
    have hrt_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have h1 : m ^ ((3 : ℝ) / 2) = m * Real.sqrt m := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hm0.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
      norm_num
    rw [h1]; field_simp
  have hm_inv : m ^ (-(3 : ℝ) / 2) = 1 + (3 / 2) * α := by
    have hbase : 0 < 1 + (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b := by
      simpa only [mul_one] using uZeroPlus_base_pos hb.le zero_le_one
    dsimp [m, α]; rw [uZeroPlus_def, mul_one, ← Real.rpow_mul hbase.le]
    norm_num [Real.rpow_one]
    ring
  have hval : 1 < m * (α * Real.sqrt (2 * Γ))⁻¹ := by
    rw [hrt_eq, mul_inv_rev, ← mul_assoc, hm32]
    have heq : (Real.sqrt 2 * m ^ ((3 : ℝ) / 2))⁻¹ * α⁻¹ =
        m ^ (-(3 : ℝ) / 2) / (Real.sqrt 2 * α) := by
      rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hm0.le]
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', hα.ne',
        (Real.rpow_pos_of_pos hm0 _).ne']
    rw [heq, hm_inv, lt_div_iff₀ (by positivity)]
    have hrt2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  rw [zeroTimeIntegral_def]
  change 1 < ∫ u in (0 : ℝ)..1, (α * Real.sqrt (u ^ 5 + Γ))⁻¹
  linarith

private lemma zeroTimeIntegral_strictAntiOn_Ioi {b : ℝ} (hb : 0 < b) :
    StrictAntiOn (zeroTimeIntegral b) (Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  let α : ℝ := Real.sqrt 2 * b / Real.sqrt 5
  have hα : 0 < α := by positivity
  have hint_pos : ∀ {u γ}, 0 ≤ u → 0 < γ → 0 < (α * Real.sqrt (u ^ 5 + γ))⁻¹ :=
    fun hu hγ ↦ inv_pos.mpr (mul_pos hα
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (pow_nonneg hu 5) hγ)))
  have hcont : ∀ {γ}, 0 < γ →
      ContinuousOn (fun u : ℝ ↦ (α * Real.sqrt (u ^ 5 + γ))⁻¹) (Icc 0 1) :=
    fun hγ ↦
      (continuousOn_const.mul ((continuousOn_id.pow 5).add continuousOn_const).sqrt).inv₀
        fun u hu ↦ (inv_pos.mp (hint_pos hu.1 hγ)).ne'
  rw [zeroTimeIntegral_def, zeroTimeIntegral_def]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (hcont hγ₂) (hcont hγ₁) (fun u hu ↦ ?_) ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  · have hp : 0 < u ^ 5 + γ₁ :=
      add_pos_of_nonneg_of_pos (pow_nonneg (Ioc_subset_Icc_self hu).1 5) hγ₁
    exact inv_anti₀ (mul_pos hα (Real.sqrt_pos.mpr hp))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hα.le)
  · have hp : 0 < (0 : ℝ) ^ 5 + γ₁ := by simpa using hγ₁
    exact inv_strictAnti₀ (mul_pos hα (Real.sqrt_pos.mpr hp))
      (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hp.le (by linarith)) hα)

/-- Strict parameter comparison `zeroGammaApprox b < uZeroGamma b` for all `0 < b`. -/
theorem zeroGammaApprox_lt_uZeroGamma {b : ℝ} (hb : 0 < b) :
    zeroGammaApprox b < uZeroGamma b := by
  have hΓ := zeroGammaApprox_pos hb.le
  have hγ := uZeroGamma_pos hb
  have hI_Γ := one_lt_zeroTimeIntegral_zeroGammaApprox hb
  rw [← zeroTimeIntegral_uZeroGamma hb] at hI_Γ
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hI_Γ; exact lt_irrefl _ hI_Γ
  · exact absurd (zeroTimeIntegral_strictAntiOn_Ioi hb hγ hΓ hlt) (not_lt.mpr hI_Γ.le)

private lemma zeroIVP_integral_eq {b γ x₀ : ℝ} {w : ℝ → ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hw_cont : ContinuousOn w (Icc 0 x₀))
    (hw_mem : ∀ t ∈ Icc 0 x₀, w t ∈ Icc 0 1) (hw0 : w 0 = 1)
    (hw_deriv : ∀ t ∈ Ioo 0 x₀,
      HasDerivAt w (-(Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (w t ^ 5 + γ))) t)
    {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    ∫ z in w x..1, (Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (z ^ 5 + γ))⁻¹ = x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [hw0, intervalIntegral.integral_same]
  let α : ℝ := Real.sqrt 2 * b / Real.sqrt 5
  have hα : 0 < α := by positivity
  let g : ℝ → ℝ := fun z ↦ (α * Real.sqrt ((max 0 z) ^ 5 + γ))⁻¹
  have hg_pos : ∀ z, 0 < g z := fun z ↦ inv_pos.mpr (mul_pos hα (Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (pow_nonneg (le_max_left 0 z) 5) hγ)))
  have hg_cont : Continuous g :=
    (continuous_const.mul
      (((continuous_const.max continuous_id).pow 5).add continuous_const).sqrt).inv₀
        fun z ↦ mul_ne_zero hα.ne' (Real.sqrt_pos.mpr
          (add_pos_of_nonneg_of_pos (pow_nonneg (le_max_left 0 z) 5) hγ)).ne'
  let H : ℝ → ℝ := fun u ↦ ∫ z in u..1, g z
  have hH_deriv : ∀ u, HasDerivAt H (-g u) u := fun u ↦
    ((hg_cont.integral_hasStrictDerivAt 1 u).hasDerivAt.fun_neg).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ intervalIntegral.integral_symm 1 v)
  have hH_cont : Continuous H :=
    continuous_iff_continuousAt.mpr fun u ↦ (hH_deriv u).continuousAt
  have hcomp_deriv : ∀ t ∈ Ioo 0 x, HasDerivAt (fun s ↦ H (w s)) 1 t := by
    intro t ht
    have ht_mem : w t ∈ Icc 0 1 := hw_mem t ⟨ht.1.le, ht.2.le.trans hx.2⟩
    have hgt : g (w t) = (α * Real.sqrt (w t ^ 5 + γ))⁻¹ := by
      dsimp [g]; rw [max_eq_right ht_mem.1]
    have hd := (hH_deriv (w t)).comp t (hw_deriv t ⟨ht.1, lt_of_lt_of_le ht.2 hx.2⟩)
    refine hd.congr_deriv ?_
    rw [hgt, neg_mul, mul_neg, neg_neg, inv_mul_cancel₀]
    exact (mul_pos hα (Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (pow_nonneg ht_mem.1 5) hγ))).ne'
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx_pos.le
    (hH_cont.comp_continuousOn (hw_cont.mono (Icc_subset_Icc le_rfl hx.2)))
    hcomp_deriv (intervalIntegrable_const (c := (1 : ℝ)))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hint
  have hH0 : H (w 0) = 0 := by simp [H, hw0]
  have hHx : H (w x) = x := by dsimp at hint; linarith
  conv_rhs => rw [← hHx]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le (hw_mem x hx).2]; intro z hz
  dsimp [g]; rw [max_eq_right (le_trans (hw_mem x hx).1 hz.1)]

/-- Transit-time integral identity for `zeroShootPos b γ` on `[0, 1]` when
`0 < γ ≤ uZeroGamma b`. -/
theorem zeroShootPos_integral_eq {b γ x : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hγ_le : γ ≤ uZeroGamma b) (hx : x ∈ Icc 0 1) :
    ∫ z in zeroShootPos b γ x..1,
      (Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (z ^ 5 + γ))⁻¹ = x := by
  have hI : 1 ≤ zeroTimeIntegral b γ := by
    rw [← zeroTimeIntegral_uZeroGamma hb]
    exact (zeroTimeIntegral_strictAntiOn_Ioi hb).antitoneOn hγ (uZeroGamma_pos hb) hγ_le
  exact zeroIVP_integral_eq hb hγ
    (fun t ht ↦ (zeroShootPos_hasDerivWithinAt hb hγ hγ_le ht).continuousWithinAt)
    (fun _ ht ↦ zeroShootPos_mem_Icc hb hγ hγ_le ht)
    (zeroShootPos_at_zero hb hγ hI)
    (fun _ ht ↦ zeroShootPos_hasDerivAt hb hγ hγ_le ht) hx

/-- Transit-time integral identity for `uZeroPlus b` on `[0, ∞)`:
`∫ z in uZeroPlus b x..1, (√2 b / √5 * z ^ (5 / 2))⁻¹ = x`. -/
theorem uZeroPlus_integral_eq {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    ∫ z in uZeroPlus b x..1,
      (Real.sqrt 2 * b / Real.sqrt 5 * z ^ ((5 : ℝ) / 2))⁻¹ = x := by
  let α : ℝ := Real.sqrt 2 * b / Real.sqrt 5
  have hα : 0 < α := by positivity
  let u : ℝ := uZeroPlus b x
  have hu_pos : 0 < u := uZeroPlus_pos hb.le hx
  have hu_le : u ≤ 1 := uZeroPlus_le_one hb.le hx
  let Φ : ℝ → ℝ := fun z ↦ -(2 / (3 * α)) * z ^ (-(3 : ℝ) / 2)
  have hΦ_deriv : ∀ z ∈ Icc u 1, HasDerivAt Φ ((α * z ^ ((5 : ℝ) / 2))⁻¹) z := by
    intro z hz
    have hz_pos : 0 < z := lt_of_lt_of_le hu_pos hz.1
    have hr := (Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 2)
      (Or.inl hz_pos.ne')).const_mul (-(2 / (3 * α)))
    refine hr.congr_deriv ?_
    have hp_eq : z ^ (-(3 : ℝ) / 2 - 1) = (z ^ ((5 : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_neg hz_pos.le]; congr 1; norm_num
    rw [hp_eq, mul_inv]
    have hzp : z ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hz_pos _).ne'
    field_simp [hα.ne', hzp]
  have hcont : ContinuousOn (fun z : ℝ ↦ (α * z ^ ((5 : ℝ) / 2))⁻¹) (Icc u 1) := fun z hz ↦ by
    have hz_pos : 0 < z := lt_of_lt_of_le hu_pos hz.1
    exact ((continuousAt_const.mul
      (Real.continuousAt_rpow_const z ((5 : ℝ) / 2) (Or.inl hz_pos.ne'))).inv₀
        (mul_pos hα (Real.rpow_pos_of_pos hz_pos _)).ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu_le
    (fun z hz ↦ (hΦ_deriv z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ hΦ_deriv z (Ioo_subset_Icc_self hz)) (hcont.intervalIntegrable_of_Icc hu_le)]
  have hu_m32 : u ^ (-(3 : ℝ) / 2) = 1 + (3 / 2) * α * x := by
    dsimp [u, α]; rw [uZeroPlus_def, ← Real.rpow_mul (uZeroPlus_base_pos hb.le hx).le,
      show -(2 : ℝ) / 3 * (-(3 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
    ring
  dsimp [Φ]; rw [Real.one_rpow, mul_one, hu_m32]
  field_simp [hα.ne']; ring

private lemma lt_of_tail_integral_eq {f g : ℝ → ℝ} {a b x : ℝ}
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hx : 0 < x)
    (hf_cont : ContinuousOn f (Icc a 1)) (hg_cont : ContinuousOn g (Icc a 1))
    (hf_nonneg : ∀ z ∈ Icc a 1, 0 ≤ f z) (hfg : ∀ z ∈ Icc a 1, g z < f z)
    (hfa : ∫ z in a..1, f z = x) (hgb : ∫ z in b..1, g z = x) :
    b < a := by
  by_contra hle; push Not at hle
  have hb_lt1 : b < 1 := lt_of_le_of_ne hb1 fun h ↦ by
    rw [h, intervalIntegral.integral_same] at hgb; linarith
  have hlt_int : ∫ z in b..1, g z < ∫ z in b..1, f z :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hb_lt1
      (hg_cont.mono (Icc_subset_Icc hle le_rfl))
      (hf_cont.mono (Icc_subset_Icc hle le_rfl))
      (fun z hz ↦ (hfg z ⟨le_trans hle (Ioc_subset_Icc_self hz).1, hz.2⟩).le)
      ⟨1, ⟨hb_lt1.le, le_rfl⟩, hfg 1 ⟨ha1, le_rfl⟩⟩
  have hsplit : (∫ z in a..b, f z) + ∫ z in b..1, f z = ∫ z in a..1, f z :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hf_cont.mono (Icc_subset_Icc le_rfl hb1)).intervalIntegrable_of_Icc hle)
      ((hf_cont.mono (Icc_subset_Icc hle le_rfl)).intervalIntegrable_of_Icc hb1)
  have hf_nn : 0 ≤ ∫ z in a..b, f z :=
    intervalIntegral.integral_nonneg hle fun z hz ↦ hf_nonneg z ⟨hz.1, le_trans hz.2 hb1⟩
  linarith

/-- Improved zero-ambient approximation `w_{0,Γ}(x) = zeroShootPos b (zeroGammaApprox b) x`
defined in `\label{eq:w0}`. -/
noncomputable def wZeroGamma (b x : ℝ) : ℝ := zeroShootPos b (zeroGammaApprox b) x

/-- Unfolding identity for `wZeroGamma`. -/
theorem wZeroGamma_def (b x : ℝ) :
    wZeroGamma b x = zeroShootPos b (zeroGammaApprox b) x := by
  unfold wZeroGamma; rfl

/-- Range bound `wZeroGamma b x ∈ [0, 1]` on `[0, 1]` for `0 < b`. -/
theorem wZeroGamma_mem_Icc {b x : ℝ} (hb : 0 < b) (hx : x ∈ Icc 0 1) :
    wZeroGamma b x ∈ Icc 0 1 := by
  rw [wZeroGamma_def]
  exact zeroShootPos_mem_Icc hb (zeroGammaApprox_pos hb.le)
    (zeroGammaApprox_lt_uZeroGamma hb).le hx

/-- Initial condition `wZeroGamma b 0 = 1` for `0 < b`. -/
theorem wZeroGamma_at_zero {b : ℝ} (hb : 0 < b) : wZeroGamma b 0 = 1 := by
  rw [wZeroGamma_def]
  exact zeroShootPos_at_zero hb (zeroGammaApprox_pos hb.le)
    (one_lt_zeroTimeIntegral_zeroGammaApprox hb).le

/-- First-order ODE `w_{0,Γ}' = -(√2 b / √5) √(w_{0,Γ}⁵ + Γ)` on `(0, 1)` for `0 < b`. -/
theorem wZeroGamma_hasDerivAt {b x : ℝ} (hb : 0 < b) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (wZeroGamma b)
      (-(Real.sqrt 2 * b / Real.sqrt 5 *
        Real.sqrt (wZeroGamma b x ^ 5 + zeroGammaApprox b))) x :=
  zeroShootPos_hasDerivAt hb (zeroGammaApprox_pos hb.le)
    (zeroGammaApprox_lt_uZeroGamma hb).le hx

/-- First-order derivative of `wZeroGamma b` within `[0, 1]` for `0 < b`. -/
theorem wZeroGamma_hasDerivWithinAt {b x : ℝ} (hb : 0 < b) (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (wZeroGamma b)
      (-(Real.sqrt 2 * b / Real.sqrt 5 *
        Real.sqrt (wZeroGamma b x ^ 5 + zeroGammaApprox b))) (Icc 0 1) x :=
  zeroShootPos_hasDerivWithinAt hb (zeroGammaApprox_pos hb.le)
    (zeroGammaApprox_lt_uZeroGamma hb).le hx

/-- Second-order ODE `w_{0,Γ}'' = b² w_{0,Γ}⁴` on `(0, 1)` for `0 < b`. -/
theorem wZeroGamma_hasDerivAt_second {b x : ℝ} (hb : 0 < b) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (deriv (wZeroGamma b)) (b ^ 2 * wZeroGamma b x ^ 4) x :=
  zeroShootPos_hasDerivAt_second hb (zeroGammaApprox_pos hb.le)
    (zeroGammaApprox_lt_uZeroGamma hb).le hx

/-- Strict antitonicity of `γ ↦ zeroShootPos b γ x` for `x ∈ (0, 1]` and
`0 < γ₁ < γ₂ ≤ uZeroGamma b`. -/
theorem zeroShootPos_strictAnti_gamma {b γ₁ γ₂ x : ℝ} (hb : 0 < b) (hγ₁ : 0 < γ₁)
    (hγ₁₂ : γ₁ < γ₂) (hγ₂ : γ₂ ≤ uZeroGamma b) (hx : x ∈ Ioc (0 : ℝ) 1) :
    zeroShootPos b γ₂ x < zeroShootPos b γ₁ x := by
  let α : ℝ := Real.sqrt 2 * b / Real.sqrt 5
  have hα : 0 < α := by positivity
  have hx_c : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
  have hm₁ := zeroShootPos_mem_Icc hb hγ₁ (hγ₁₂.le.trans hγ₂) hx_c
  have hm₂ := zeroShootPos_mem_Icc hb (hγ₁.trans hγ₁₂) hγ₂ hx_c
  have hcont : ∀ {γ}, 0 < γ →
      ContinuousOn (fun z : ℝ ↦ (α * Real.sqrt (z ^ 5 + γ))⁻¹)
        (Icc (zeroShootPos b γ₁ x) 1) := fun hγ ↦
    (continuousOn_const.mul ((continuousOn_id.pow 5).add continuousOn_const).sqrt).inv₀
      fun z hz ↦ (mul_pos hα (Real.sqrt_pos.mpr
        (add_pos_of_nonneg_of_pos (pow_nonneg (le_trans hm₁.1 hz.1) 5) hγ))).ne'
  refine lt_of_tail_integral_eq hm₁.2 hm₂.2 hx.1 (hcont hγ₁) (hcont (hγ₁.trans hγ₁₂))
    (fun _ _ ↦ inv_nonneg.mpr (by positivity)) (fun z hz ↦ ?_)
    (zeroShootPos_integral_eq hb hγ₁ (hγ₁₂.le.trans hγ₂) hx_c)
    (zeroShootPos_integral_eq hb (hγ₁.trans hγ₁₂) hγ₂ hx_c)
  have hp₁ : 0 < z ^ 5 + γ₁ :=
    add_pos_of_nonneg_of_pos (pow_nonneg (le_trans hm₁.1 hz.1) 5) hγ₁
  exact inv_strictAnti₀ (mul_pos hα (Real.sqrt_pos.mpr hp₁))
    (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hp₁.le (by linarith)) hα)

/-- Strict lower comparison `uZero b x < wZeroGamma b x` on `(0, 1]` for `0 < b`. -/
theorem uZero_lt_wZeroGamma {b x : ℝ} (hb : 0 < b) (hx : x ∈ Ioc (0 : ℝ) 1) :
    uZero b x < wZeroGamma b x := by
  rw [uZero_def, wZeroGamma_def]
  exact zeroShootPos_strictAnti_gamma hb (zeroGammaApprox_pos hb.le)
    (zeroGammaApprox_lt_uZeroGamma hb) le_rfl hx

/-- Strict positivity `0 < wZeroGamma b 1` at `x = 1` for `0 < b`. -/
theorem wZeroGamma_pos_at_one {b : ℝ} (hb : 0 < b) : 0 < wZeroGamma b 1 := by
  have hu1 := (uZero_isZeroAmbientHeatBVP hb).2.2.2.2
  linarith [uZero_lt_wZeroGamma hb ⟨zero_lt_one, le_rfl⟩]

/-- Strict upper comparison `wZeroGamma b x < uZeroPlus b x` on `(0, 1]` for `0 < b`. -/
theorem wZeroGamma_lt_uZeroPlus {b x : ℝ} (hb : 0 < b) (hx : x ∈ Ioc (0 : ℝ) 1) :
    wZeroGamma b x < uZeroPlus b x := by
  let α : ℝ := Real.sqrt 2 * b / Real.sqrt 5
  have hα : 0 < α := by positivity
  have hx_c : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
  have hu_pos : 0 < uZeroPlus b x := uZeroPlus_pos hb.le hx.1.le
  have hu_le : uZeroPlus b x ≤ 1 := uZeroPlus_le_one hb.le hx.1.le
  have hw_le : wZeroGamma b x ≤ 1 := (wZeroGamma_mem_Icc hb hx_c).2
  have hΓ : 0 < zeroGammaApprox b := zeroGammaApprox_pos hb.le
  have hf_cont : ContinuousOn (fun z : ℝ ↦ (α * z ^ ((5 : ℝ) / 2))⁻¹)
      (Icc (uZeroPlus b x) 1) := fun z hz ↦ by
    have hz_pos : 0 < z := lt_of_lt_of_le hu_pos hz.1
    exact ((continuousAt_const.mul
      (Real.continuousAt_rpow_const z ((5 : ℝ) / 2) (Or.inl hz_pos.ne'))).inv₀
        (mul_pos hα (Real.rpow_pos_of_pos hz_pos _)).ne').continuousWithinAt
  have hg_cont : ContinuousOn (fun z : ℝ ↦ (α * Real.sqrt (z ^ 5 + zeroGammaApprox b))⁻¹)
      (Icc (uZeroPlus b x) 1) :=
    (continuousOn_const.mul ((continuousOn_id.pow 5).add continuousOn_const).sqrt).inv₀
      fun z hz ↦ (mul_pos hα (Real.sqrt_pos.mpr
        (add_pos_of_nonneg_of_pos (pow_nonneg (le_trans hu_pos.le hz.1) 5) hΓ))).ne'
  refine lt_of_tail_integral_eq hu_le hw_le hx.1 hf_cont hg_cont
    (fun z hz ↦ inv_nonneg.mpr (mul_pos hα
      (Real.rpow_pos_of_pos (lt_of_lt_of_le hu_pos hz.1) _)).le)
    (fun z hz ↦ ?_)
    (uZeroPlus_integral_eq hb hx.1.le)
    (zeroShootPos_integral_eq hb hΓ (zeroGammaApprox_lt_uZeroGamma hb).le hx_c)
  have hz_pos : 0 < z := lt_of_lt_of_le hu_pos hz.1
  have hz52 : z ^ ((5 : ℝ) / 2) = Real.sqrt (z ^ 5) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast z 5, ← Real.rpow_mul hz_pos.le]
    congr 1; norm_num
  have hp_pos : 0 < z ^ 5 := pow_pos hz_pos 5
  rw [hz52]
  exact inv_strictAnti₀ (mul_pos hα (Real.sqrt_pos.mpr hp_pos))
    (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hp_pos.le (by linarith)) hα)

/-- Two-sided strict enclosure `uZero b x < wZeroGamma b x < uZeroPlus b x` on `(0, 1]` for
`0 < b`. -/
theorem uZero_lt_wZeroGamma_lt_uZeroPlus {b x : ℝ} (hb : 0 < b) (hx : x ∈ Ioc (0 : ℝ) 1) :
    uZero b x < wZeroGamma b x ∧ wZeroGamma b x < uZeroPlus b x :=
  ⟨uZero_lt_wZeroGamma hb hx, wZeroGamma_lt_uZeroPlus hb hx⟩

/-- Error improvement `0 ≤ wZeroGamma b x - uZero b x ≤ uZeroPlus b x - uZero b x` on `[0, 1]`
for `0 < b`. -/
theorem wZeroGamma_sub_uZero_le {b x : ℝ} (hb : 0 < b) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ wZeroGamma b x - uZero b x ∧
      wZeroGamma b x - uZero b x ≤ uZeroPlus b x - uZero b x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [wZeroGamma_at_zero hb, uZeroPlus_at_zero, (uZero_isZeroAmbientHeatBVP hb).2.2.2.1]
    norm_num
  · obtain ⟨h1, h2⟩ := uZero_lt_wZeroGamma_lt_uZeroPlus hb ⟨hx_pos, hx.2⟩
    exact ⟨by linarith, by linarith⟩

/-! ### 4. Exponent Shooting Procedure (`Procedure 6.2`) -/

/-- Exponent-parameterized zero-ambient shooting shift
`zeroGammaExp b r = (1 + (3 √2 / (2 √5)) b) ^ r` used in Procedure 6.2. -/
noncomputable def zeroGammaExp (b r : ℝ) : ℝ :=
  (1 + (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b) ^ r

/-- Unfolding identity for `zeroGammaExp`. -/
theorem zeroGammaExp_def (b r : ℝ) :
    zeroGammaExp b r = (1 + (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b) ^ r := by
  unfold zeroGammaExp; rfl

/-- Recovery `zeroGammaExp b (-10 / 3) = zeroGammaApprox b`. -/
theorem zeroGammaExp_neg_ten_thirds (b : ℝ) :
    zeroGammaExp b (-(10 : ℝ) / 3) = zeroGammaApprox b := by
  rw [zeroGammaExp_def, zeroGammaApprox_def]

/-- Positivity of `zeroGammaExp b r` for `0 ≤ b`. -/
theorem zeroGammaExp_pos {b : ℝ} (hb : 0 ≤ b) (r : ℝ) : 0 < zeroGammaExp b r := by
  rw [zeroGammaExp_def]
  have hbase : 0 < 1 + (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b := by
    simpa only [mul_one] using uZeroPlus_base_pos hb zero_le_one
  exact Real.rpow_pos_of_pos hbase _

/-- Strict monotonicity of `r ↦ zeroGammaExp b r` for `0 < b`. -/
theorem zeroGammaExp_strictMono_r {b : ℝ} (hb : 0 < b) : StrictMono (zeroGammaExp b) := by
  intro r₁ r₂ hlt
  have hbase : 1 < 1 + (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b := by
    have : 0 < (3 * Real.sqrt 2 / (2 * Real.sqrt 5)) * b := by positivity
    linarith
  rw [zeroGammaExp_def, zeroGammaExp_def]
  exact Real.rpow_lt_rpow_of_exponent_lt hbase hlt

/-- **Procedure 6.2 upper-envelope criterion**: for `0 < γ < uZeroGamma b`,
`zeroShootPos b γ` strictly bounds `uZero b` from above on `(0, 1]`. -/
theorem uZero_lt_zeroShootPos_of_lt {b γ x : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hγ_lt : γ < uZeroGamma b) (hx : x ∈ Ioc (0 : ℝ) 1) :
    uZero b x < zeroShootPos b γ x := by
  rw [uZero_def]
  exact zeroShootPos_strictAnti_gamma hb hγ hγ_lt le_rfl hx

/-- Exact sign criterion at `x = 1` for `0 < γ ≤ uZeroGamma b`:
`0 < zeroShootPos b γ 1 ↔ γ < uZeroGamma b`. -/
theorem zeroShootPos_pos_at_one_iff {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hγ_le : γ ≤ uZeroGamma b) :
    0 < zeroShootPos b γ 1 ↔ γ < uZeroGamma b := by
  constructor
  · intro hpos
    by_contra hge; push Not at hge
    have heq : γ = uZeroGamma b := le_antisymm hγ_le hge
    rw [heq, ← uZero_def, (uZero_isZeroAmbientHeatBVP hb).2.2.2.2] at hpos
    exact lt_irrefl 0 hpos
  · intro hlt
    have hu1 := (uZero_isZeroAmbientHeatBVP hb).2.2.2.2
    linarith [uZero_lt_zeroShootPos_of_lt hb hγ hlt ⟨zero_lt_one, le_rfl⟩]

/-- **Procedure 6.2 lower-envelope criterion**: if `uZeroGamma b < γ`, any `[0, 1]`-valued
solution `w` on `[0, x₀]` (`x₀ ∈ (0, 1]`) of `w' = -(√2 b / √5) √(w⁵ + γ)` with `w(0) = 1`
satisfies `w(x) < uZero b x` strictly on `(0, x₀]`. -/
theorem zeroShootIVP_lt_uZero_of_gt {b γ x₀ : ℝ} {w : ℝ → ℝ} (hb : 0 < b)
    (hγ_gt : uZeroGamma b < γ) (hx₀ : x₀ ∈ Ioc (0 : ℝ) 1) (hw_cont : ContinuousOn w (Icc 0 x₀))
    (hw_mem : ∀ t ∈ Icc 0 x₀, w t ∈ Icc 0 1) (hw0 : w 0 = 1)
    (hw_deriv : ∀ t ∈ Ioo 0 x₀,
      HasDerivAt w (-(Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (w t ^ 5 + γ))) t)
    {x : ℝ} (hx : x ∈ Ioc 0 x₀) :
    w x < uZero b x := by
  let α : ℝ := Real.sqrt 2 * b / Real.sqrt 5
  have hα : 0 < α := by positivity
  have hγ₀ : 0 < uZeroGamma b := uZeroGamma_pos hb
  have hγ : 0 < γ := hγ₀.trans hγ_gt
  have hx_c1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans hx₀.2⟩
  have hx_c0 : x ∈ Icc (0 : ℝ) x₀ := Ioc_subset_Icc_self hx
  have hm₀ : uZero b x ∈ Icc 0 1 := (uZero_isZeroAmbientHeatBVP hb).2.1 x hx_c1
  have hm₁ : w x ∈ Icc 0 1 := hw_mem x hx_c0
  have hcont : ∀ {c}, 0 < c →
      ContinuousOn (fun z : ℝ ↦ (α * Real.sqrt (z ^ 5 + c))⁻¹) (Icc (uZero b x) 1) := fun hc ↦
    (continuousOn_const.mul ((continuousOn_id.pow 5).add continuousOn_const).sqrt).inv₀
      fun z hz ↦ (mul_pos hα (Real.sqrt_pos.mpr
        (add_pos_of_nonneg_of_pos (pow_nonneg (le_trans hm₀.1 hz.1) 5) hc))).ne'
  refine lt_of_tail_integral_eq hm₀.2 hm₁.2 hx.1 (hcont hγ₀) (hcont hγ)
    (fun _ _ ↦ inv_nonneg.mpr (by positivity)) (fun z hz ↦ ?_)
    (by rw [uZero_def]; exact zeroShootPos_integral_eq hb hγ₀ le_rfl hx_c1)
    (zeroIVP_integral_eq hb hγ hw_cont hw_mem hw0 hw_deriv hx_c0)
  have hp : 0 < z ^ 5 + uZeroGamma b :=
    add_pos_of_nonneg_of_pos (pow_nonneg (le_trans hm₀.1 hz.1) 5) hγ₀
  exact inv_strictAnti₀ (mul_pos hα (Real.sqrt_pos.mpr hp))
    (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hp.le (by linarith)) hα)

/-- **Procedure 6.2 endpoint erratum (`heat-arxiv.tex`, line 1373)**: any extended solution `w`
on `[0, 1]` of `w' = -(√2 b / √5) √(|w|⁵ + γ)` with `w(0) = 1` and `uZeroGamma b < γ`
has `w(0) > 0` (refuting `"at x=0 should be negative"`) and crosses below `0` at `x = 1`
(`w(1) < 0`). -/
theorem procedure_6_2_at_zero_erratum {b γ : ℝ} {w : ℝ → ℝ} (hb : 0 < b)
    (hγ_gt : uZeroGamma b < γ) (hw_cont : ContinuousOn w (Icc 0 1)) (hw0 : w 0 = 1)
    (hw_deriv : ∀ t ∈ Ioo 0 1,
      HasDerivAt w (-(Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (|w t| ^ 5 + γ))) t) :
    ¬ w 0 < 0 ∧ w 1 < 0 := by
  refine ⟨by rw [hw0]; norm_num, ?_⟩
  have hγ₀ : 0 < uZeroGamma b := uZeroGamma_pos hb
  have hγ : 0 < γ := hγ₀.trans hγ_gt
  have hanti : StrictAntiOn w (Icc 0 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 1) hw_cont
      (f' := fun t ↦ -(Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (|w t| ^ 5 + γ))) ?_ ?_
    · rw [interior_Icc]
      exact fun t ht ↦ (hw_deriv t ht).hasDerivWithinAt
    · rw [interior_Icc]; intro t ht
      have hpos : 0 < |w t| ^ 5 + γ :=
        add_pos_of_nonneg_of_pos (pow_nonneg (abs_nonneg _) 5) hγ
      exact neg_lt_zero.mpr (by positivity)
  by_contra hge; push Not at hge
  have hw_mem : ∀ t ∈ Icc 0 1, w t ∈ Icc 0 1 := fun t ht ↦
    ⟨hge.trans (hanti.antitoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2),
      hw0 ▸ hanti.antitoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1⟩
  have hw_d' : ∀ t ∈ Ioo 0 1,
      HasDerivAt w (-(Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (w t ^ 5 + γ))) t := by
    intro t ht
    have hm := (hw_mem t (Ioo_subset_Icc_self ht)).1
    have hd := hw_deriv t ht
    rwa [abs_of_nonneg hm] at hd
  have hlt := zeroShootIVP_lt_uZero_of_gt hb hγ_gt ⟨zero_lt_one, le_rfl⟩
    hw_cont hw_mem hw0 hw_d' ⟨zero_lt_one, le_rfl⟩
  rw [(uZero_isZeroAmbientHeatBVP hb).2.2.2.2] at hlt
  linarith

end Papers.arxiv_2311_04065
