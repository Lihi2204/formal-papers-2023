module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashif Ishaq, Khwaja Ahmad Hassan, Yahya
   Tauqeer Bhatti, "Dynamic S-BOX using Chaotic Map for VPN Data Security", arXiv:2310.05940,
   https://arxiv.org/abs/2310.05940. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chaotic Maps and Lyapunov Exponents for `arXiv:2310.05940`

Formalizes Section III.A (Equations 1–5) of Ishaq, Hassan, and Bhatti,
*Dynamic S-BOX using Chaotic Map for VPN Data Security* (`arXiv:2310.05940`):

- Equation (1): the piecewise AHYB chaotic map `ahybMap A x` for control parameter `0 < A < 2`.
- Equation (2): the classical logistic map `logisticMap b x = b * x * (1 - x)`.
- Equation (3): the sine map `sineMap β x = β * Real.sin (Real.pi * x)`.
- Equation (4): finite-time and asymptotic Lyapunov exponents (`lyapunovPartialSum`,
  `HasLyapunovExponent`), together with the chain-rule characterization along differentiable orbits.
- Equation (5): the branchwise derivative `ahybDeriv A x`, proved as `HasDerivAt` on the three open
  subintervals `(0, 3/2)`, `(3/2, 3)`, `(3, 4)` and as right-hand derivatives (`HasDerivWithinAt`)
  at `3/2` and `3`, alongside disproofs of continuity and two-sided differentiability at the branch
  jumps `x = 3/2` and `x = 3` for all `0 < A < 2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_05940

open Filter Set

/-! ### Equations (1) and (5): The AHYB Chaotic Map and Its Derivative -/

/-- The AHYB piecewise chaotic map from Equation (1) (`paper.md:134-145`) for control parameter
`A` (`0 < A < 2`): `(2 + A) * x` for `x < 3/2`, `A + x ^ (9/10)` for `3/2 ≤ x < 3`, and
`x * (A - x)` for `3 ≤ x`. -/
noncomputable def ahybMap (A x : ℝ) : ℝ :=
  if x < 3 / 2 then (2 + A) * x
  else if x < 3 then A + x ^ (9 / 10 : ℝ)
  else x * (A - x)

/-- The branchwise derivative formula `F'(x)` from Equation (5) (`paper.md:182-184`):
`2 + A` on `(0, 3/2)`, `0.9 * x ^ (-0.1)` on `[3/2, 3)`, and `A - 2 * x` on `[3, 4)`. -/
noncomputable def ahybDeriv (A x : ℝ) : ℝ :=
  if x < 3 / 2 then 2 + A
  else if x < 3 then (9 / 10 : ℝ) * x ^ (-(1 / 10 : ℝ))
  else A - 2 * x

/-- Modularly wrapped AHYB step `4 * fract |ahybMap A x|` mapping any real input into `[0, 4)`,
corresponding to the range normalization in Algorithm 1 (`paper.md:209`). -/
noncomputable def ahybWrappedMap (A x : ℝ) : ℝ :=
  4 * Int.fract |ahybMap A x|

/-- On the lower branch `x < 3/2`, `ahybMap A x = (2 + A) * x`. -/
theorem ahybMap_of_lt_three_halves {A x : ℝ} (hx : x < 3 / 2) :
    ahybMap A x = (2 + A) * x := by
  simp [ahybMap, hx]

/-- On the middle branch `3/2 ≤ x < 3`, `ahybMap A x = A + x ^ (9/10)`. -/
theorem ahybMap_of_mem_Ico_mid {A x : ℝ} (hlo : 3 / 2 ≤ x) (hhi : x < 3) :
    ahybMap A x = A + x ^ (9 / 10 : ℝ) := by
  have hnot : ¬ x < 3 / 2 := not_lt.mpr hlo
  simp [ahybMap, hnot, hhi]

/-- On the upper branch `3 ≤ x`, `ahybMap A x = x * (A - x)`. -/
theorem ahybMap_of_three_le {A x : ℝ} (hx : 3 ≤ x) :
    ahybMap A x = x * (A - x) := by
  have h1 : ¬ x < 3 / 2 := by linarith
  have h2 : ¬ x < 3 := not_lt.mpr hx
  simp [ahybMap, h1, h2]

/-- On `x < 3/2`, `ahybDeriv A x = 2 + A`. -/
theorem ahybDeriv_of_lt_three_halves {A x : ℝ} (hx : x < 3 / 2) :
    ahybDeriv A x = 2 + A := by
  simp [ahybDeriv, hx]

/-- On `3/2 ≤ x < 3`, `ahybDeriv A x = (9/10) * x ^ (-1/10)`. -/
theorem ahybDeriv_of_mem_Ico_mid {A x : ℝ} (hlo : 3 / 2 ≤ x) (hhi : x < 3) :
    ahybDeriv A x = (9 / 10 : ℝ) * x ^ (-(1 / 10 : ℝ)) := by
  have hnot : ¬ x < 3 / 2 := not_lt.mpr hlo
  simp [ahybDeriv, hnot, hhi]

/-- On `3 ≤ x`, `ahybDeriv A x = A - 2 * x`. -/
theorem ahybDeriv_of_three_le {A x : ℝ} (hx : 3 ≤ x) :
    ahybDeriv A x = A - 2 * x := by
  have h1 : ¬ x < 3 / 2 := by linarith
  have h2 : ¬ x < 3 := not_lt.mpr hx
  simp [ahybDeriv, h1, h2]

/-- On the upper branch `3 ≤ x < 4` with `A < 2`, raw Equation (1) outputs strictly negative values
and therefore leaves the interval `(0, 4)` without modular wrapping. -/
theorem ahybMap_neg_of_three_le {A x : ℝ} (hA : A < 2) (hx : 3 ≤ x) :
    ahybMap A x < 0 := by
  rw [ahybMap_of_three_le hx]
  have hpos : 0 < x := by linarith
  have hneg : A - x < 0 := by linarith
  exact mul_neg_of_pos_of_neg hpos hneg

/-- Modular wrapping always keeps `ahybWrappedMap A x` inside `[0, 4)`. -/
theorem ahybWrappedMap_mem_Ico (A x : ℝ) : ahybWrappedMap A x ∈ Ico (0 : ℝ) 4 := by
  constructor
  · unfold ahybWrappedMap
    linarith [Int.fract_nonneg |ahybMap A x|]
  · unfold ahybWrappedMap
    linarith [Int.fract_lt_one |ahybMap A x|]

/-- Equation (5), Branch 1: `ahybMap A` has derivative `2 + A = ahybDeriv A x` at every
`x < 3/2`. -/
theorem hasDerivAt_ahybMap_low (A : ℝ) {x : ℝ} (hx : x < 3 / 2) :
    HasDerivAt (ahybMap A) (ahybDeriv A x) x := by
  have hEq : ahybMap A =ᶠ[nhds x] fun y ↦ (2 + A) * y := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact ahybMap_of_lt_three_halves hy
  have hd : HasDerivAt (fun y : ℝ ↦ (2 + A) * y) (2 + A) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 + A)
  rw [ahybDeriv_of_lt_three_halves hx]
  exact hd.congr_of_eventuallyEq hEq

/-- Equation (5), Branch 2: `ahybMap A` has derivative `0.9 * x ^ (-0.1) = ahybDeriv A x` at every
`x ∈ (3/2, 3)`. -/
theorem hasDerivAt_ahybMap_mid (A : ℝ) {x : ℝ} (hlo : 3 / 2 < x) (hhi : x < 3) :
    HasDerivAt (ahybMap A) (ahybDeriv A x) x := by
  have hEq : ahybMap A =ᶠ[nhds x] fun y ↦ A + y ^ (9 / 10 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with y hy
    exact ahybMap_of_mem_Ico_mid (le_of_lt hy.1) hy.2
  have hxne : x ≠ 0 := by linarith
  have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ (9 / 10 : ℝ))
      ((9 / 10 : ℝ) * x ^ ((9 / 10 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hxne)
  have hd : HasDerivAt (fun y : ℝ ↦ A + y ^ (9 / 10 : ℝ))
      ((9 / 10 : ℝ) * x ^ (-(1 / 10 : ℝ))) x := by
    convert hrpow.const_add A using 1
    norm_num
  rw [ahybDeriv_of_mem_Ico_mid (le_of_lt hlo) hhi]
  exact hd.congr_of_eventuallyEq hEq

/-- Equation (5), Branch 3: `ahybMap A` has derivative `A - 2 * x = ahybDeriv A x` at every
`3 < x`. -/
theorem hasDerivAt_ahybMap_high (A : ℝ) {x : ℝ} (hx : 3 < x) :
    HasDerivAt (ahybMap A) (ahybDeriv A x) x := by
  have hEq : ahybMap A =ᶠ[nhds x] fun y ↦ y * (A - y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact ahybMap_of_three_le (le_of_lt hy)
  have h1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id' x
  have h2 : HasDerivAt (fun y : ℝ ↦ A - y) (-1) x := (hasDerivAt_id' x).const_sub A
  have hd : HasDerivAt (fun y : ℝ ↦ y * (A - y)) (A - 2 * x) x := by
    convert h1.mul h2 using 1
    ring
  rw [ahybDeriv_of_three_le (le_of_lt hx)]
  exact hd.congr_of_eventuallyEq hEq

/-- Right-hand derivative of `ahybMap A` at `x = 3/2` within `[3/2, 3)` matches `ahybDeriv`. -/
theorem hasDerivWithinAt_ahybMap_three_halves (A : ℝ) :
    HasDerivWithinAt (ahybMap A) (ahybDeriv A (3 / 2)) (Ico (3 / 2 : ℝ) 3) (3 / 2) := by
  have hxne : (3 / 2 : ℝ) ≠ 0 := by norm_num
  have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ (9 / 10 : ℝ))
      ((9 / 10 : ℝ) * (3 / 2 : ℝ) ^ ((9 / 10 : ℝ) - 1)) (3 / 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hxne)
  have hd : HasDerivAt (fun y : ℝ ↦ A + y ^ (9 / 10 : ℝ))
      ((9 / 10 : ℝ) * (3 / 2 : ℝ) ^ (-(1 / 10 : ℝ))) (3 / 2) := by
    convert hrpow.const_add A using 1
    norm_num
  rw [ahybDeriv_of_mem_Ico_mid le_rfl (by norm_num)]
  refine hd.hasDerivWithinAt.congr (fun y hy ↦ ahybMap_of_mem_Ico_mid hy.1 hy.2) ?_
  exact ahybMap_of_mem_Ico_mid le_rfl (by norm_num)

/-- Right-hand derivative of `ahybMap A` at `x = 3` within `[3, ∞)` matches `ahybDeriv`. -/
theorem hasDerivWithinAt_ahybMap_three (A : ℝ) :
    HasDerivWithinAt (ahybMap A) (ahybDeriv A 3) (Ici (3 : ℝ)) 3 := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y) 1 (3 : ℝ) := hasDerivAt_id' 3
  have h2 : HasDerivAt (fun y : ℝ ↦ A - y) (-1) (3 : ℝ) := (hasDerivAt_id' 3).const_sub A
  have hd : HasDerivAt (fun y : ℝ ↦ y * (A - y)) (A - 2 * 3) (3 : ℝ) := by
    convert h1.mul h2 using 1
    ring
  rw [ahybDeriv_of_three_le le_rfl]
  refine hd.hasDerivWithinAt.congr (fun y hy ↦ ahybMap_of_three_le hy) ?_
  exact ahybMap_of_three_le le_rfl

/-- At `x = 3/2`, the left limit `(2 + A) * (3/2)` strictly exceeds the right value
`A + (3/2)^(9/10)` whenever `0 < A`, so `ahybMap A` is discontinuous and non-differentiable at
`3/2` (clarifying the closed left endpoint in Equation (5), `paper.md:183`). -/
theorem not_continuousAt_ahybMap_three_halves {A : ℝ} (hA : 0 < A) :
    ¬ ContinuousAt (ahybMap A) (3 / 2) := by
  intro hcont
  have hleft : Tendsto (ahybMap A) (nhdsWithin (3 / 2) (Iio (3 / 2)))
      (nhds ((2 + A) * (3 / 2))) := by
    have hcontLin : Tendsto (fun y : ℝ ↦ (2 + A) * y) (nhdsWithin (3 / 2) (Iio (3 / 2)))
        (nhds ((2 + A) * (3 / 2))) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hcontLin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (ahybMap_of_lt_three_halves hy).symm
  have hright : Tendsto (ahybMap A) (nhdsWithin (3 / 2) (Iio (3 / 2)))
      (nhds (ahybMap A (3 / 2))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have : NeBot (nhdsWithin (3 / 2 : ℝ) (Iio (3 / 2))) := nhdsLT_neBot (3 / 2)
  have heq : (2 + A) * (3 / 2) = ahybMap A (3 / 2) := tendsto_nhds_unique hleft hright
  rw [ahybMap_of_mem_Ico_mid le_rfl (by norm_num)] at heq
  have hrpow : (3 / 2 : ℝ) ^ (9 / 10 : ℝ) ≤ (3 / 2 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.rpow_one] at hrpow
  linarith

/-- `ahybMap A` is not two-sided differentiable at `x = 3/2` for any `0 < A`. -/
theorem not_differentiableAt_ahybMap_three_halves {A : ℝ} (hA : 0 < A) :
    ¬ DifferentiableAt ℝ (ahybMap A) (3 / 2) :=
  fun hd ↦ not_continuousAt_ahybMap_three_halves hA hd.continuousAt

/-- At `x = 3`, the left limit `A + 3^(9/10)` strictly exceeds `ahybMap A 3 = 3 * (A - 3)`
whenever `A < 2`, so `ahybMap A` is discontinuous at `3`
(clarifying the closed left endpoint in Equation (5), `paper.md:183`). -/
theorem not_continuousAt_ahybMap_three {A : ℝ} (hA2 : A < 2) :
    ¬ ContinuousAt (ahybMap A) 3 := by
  intro hcont
  have hleft : Tendsto (ahybMap A) (nhdsWithin 3 (Ioo (3 / 2) 3))
      (nhds (A + (3 : ℝ) ^ (9 / 10 : ℝ))) := by
    have hcontMid : ContinuousAt (fun y : ℝ ↦ A + y ^ (9 / 10 : ℝ)) 3 :=
      continuousAt_const.add (Real.continuousAt_rpow_const 3 (9 / 10) (Or.inl (by norm_num)))
    refine (hcontMid.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (ahybMap_of_mem_Ico_mid (le_of_lt hy.1) hy.2).symm
  have hright : Tendsto (ahybMap A) (nhdsWithin 3 (Ioo (3 / 2) 3)) (nhds (ahybMap A 3)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hne : (nhdsWithin (3 : ℝ) (Ioo (3 / 2) 3)).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (3 / 2 : ℝ) < 3)]
    exact nhdsLT_neBot 3
  have heq : A + (3 : ℝ) ^ (9 / 10 : ℝ) = ahybMap A 3 := tendsto_nhds_unique hleft hright
  rw [ahybMap_of_three_le le_rfl] at heq
  have hrpos : 0 < (3 : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

/-- `ahybMap A` is not two-sided differentiable at `x = 3` for any `A < 2`. -/
theorem not_differentiableAt_ahybMap_three {A : ℝ} (hA2 : A < 2) :
    ¬ DifferentiableAt ℝ (ahybMap A) 3 :=
  fun hd ↦ not_continuousAt_ahybMap_three hA2 hd.continuousAt

/-- Expansion rate on Branch 1: for `0 < A` and `x < 3/2`, `|ahybDeriv A x| > 2`. -/
theorem two_lt_abs_ahybDeriv_low {A x : ℝ} (hA : 0 < A) (hx : x < 3 / 2) :
    2 < |ahybDeriv A x| := by
  rw [ahybDeriv_of_lt_three_halves hx, abs_of_pos (by linarith)]
  linarith

/-- Expansion rate on Branch 3: for `A < 2` and `3 ≤ x`, `|ahybDeriv A x| > 4`. -/
theorem four_lt_abs_ahybDeriv_high {A x : ℝ} (hA : A < 2) (hx : 3 ≤ x) :
    4 < |ahybDeriv A x| := by
  rw [ahybDeriv_of_three_le hx, abs_of_neg (by linarith)]
  linarith

/-- Contraction rate on Branch 2: for `3/2 ≤ x < 3`, `0 < ahybDeriv A x < 9/10 < 1`. -/
theorem ahybDeriv_mid_bounds {A x : ℝ} (hlo : 3 / 2 ≤ x) (hhi : x < 3) :
    0 < ahybDeriv A x ∧ ahybDeriv A x < 9 / 10 := by
  rw [ahybDeriv_of_mem_Ico_mid hlo hhi]
  have hx1 : (1 : ℝ) < x := by linarith
  have hrpos : 0 < x ^ (-(1 / 10 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hrlt : x ^ (-(1 / 10 : ℝ)) < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt hx1 (by norm_num : -(1 / 10 : ℝ) < 0)
  constructor <;> linarith

/-! ### Equations (2) and (3): Logistic Map and Sine Map -/

/-- The one-dimensional logistic map from Equation (2) (`paper.md:154-160`):
`logisticMap b x = b * x * (1 - x)`. -/
def logisticMap (b x : ℝ) : ℝ :=
  b * x * (1 - x)

/-- Exact derivative of the logistic map: `L_b'(x) = b * (1 - 2 * x)`. -/
theorem hasDerivAt_logisticMap (b x : ℝ) :
    HasDerivAt (logisticMap b) (b * (1 - 2 * x)) x := by
  unfold logisticMap
  have h1 : HasDerivAt (fun y : ℝ ↦ b * y) b x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul b
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id' x).const_sub 1
  convert h1.mul h2 using 1
  ring

/-- `deriv (logisticMap b) x = b * (1 - 2 * x)`. -/
theorem deriv_logisticMap (b x : ℝ) :
    deriv (logisticMap b) x = b * (1 - 2 * x) :=
  (hasDerivAt_logisticMap b x).deriv

/-- For `b ∈ [0, 4]`, the logistic map preserves the unit interval `[0, 1]`. -/
theorem logisticMap_mapsTo_Icc {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) :
    MapsTo (logisticMap b) (Icc 0 1) (Icc 0 1) := by
  intro x hx
  unfold logisticMap
  constructor
  · exact mul_nonneg (mul_nonneg hb0 hx.1) (sub_nonneg.mpr hx.2)
  · have hquad : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have hmul : b * (x * (1 - x)) ≤ 4 * (1 / 4) := by
      have hxnn : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
      nlinarith
    linarith

/-- `0` is always a fixed point of the logistic map. -/
@[simp] theorem logisticMap_zero (b : ℝ) : logisticMap b 0 = 0 := by
  simp [logisticMap]

/-- For `b ≠ 0`, `1 - 1 / b` is the nonzero fixed point of the logistic map. -/
theorem logisticMap_fixedPoint {b : ℝ} (hb : b ≠ 0) :
    logisticMap b (1 - 1 / b) = 1 - 1 / b := by
  unfold logisticMap
  field_simp [hb]
  ring

/-- Classical period-doubling bifurcation threshold of the logistic map (Section III.A.1):
for `b > 0`, the fixed point `1 - 1 / b` is linearly stable (`|L_b'(1 - 1/b)| < 1`) if and only if
`1 < b < 3`. -/
theorem abs_deriv_logisticMap_fixedPoint_lt_one_iff {b : ℝ} (hb : 0 < b) :
    |deriv (logisticMap b) (1 - 1 / b)| < 1 ↔ 1 < b ∧ b < 3 := by
  rw [deriv_logisticMap]
  have hval : b * (1 - 2 * (1 - 1 / b)) = 2 - b := by
    have hbne : b ≠ 0 := ne_of_gt hb
    field_simp [hbne]
    ring
  rw [hval, abs_lt]
  constructor <;> intro h <;> constructor <;> linarith

/-- Exact trigonometric semi-conjugacy of the fully chaotic logistic map `b = 4`:
`logisticMap 4 (sin θ ^ 2) = sin (2 * θ) ^ 2`. -/
theorem logisticMap_four_sin_sq (θ : ℝ) :
    logisticMap 4 (Real.sin θ ^ 2) = Real.sin (2 * θ) ^ 2 := by
  unfold logisticMap
  rw [Real.sin_two_mul]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- The one-dimensional sine map from Equation (3) (`paper.md:161-167`):
`sineMap β x = β * sin (π * x)`. -/
noncomputable def sineMap (β x : ℝ) : ℝ :=
  β * Real.sin (Real.pi * x)

/-- Exact derivative of the sine map: `S_β'(x) = β * π * cos (π * x)`. -/
theorem hasDerivAt_sineMap (β x : ℝ) :
    HasDerivAt (sineMap β) (β * Real.pi * Real.cos (Real.pi * x)) x := by
  unfold sineMap
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul Real.pi
  have hcomp : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y))
      (Real.cos (Real.pi * x) * Real.pi) x :=
    (Real.hasDerivAt_sin (Real.pi * x)).comp x hlin
  convert hcomp.const_mul β using 1
  ring

/-- `deriv (sineMap β) x = β * π * cos (π * x)`. -/
theorem deriv_sineMap (β x : ℝ) :
    deriv (sineMap β) x = β * Real.pi * Real.cos (Real.pi * x) :=
  (hasDerivAt_sineMap β x).deriv

/-- Boundedness of the sine map: `|sineMap β x| ≤ |β|`. -/
theorem abs_sineMap_le (β x : ℝ) : |sineMap β x| ≤ |β| := by
  unfold sineMap
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg β) (Real.abs_sin_le_one _)

/-- For `β ∈ [0, 1]`, the sine map preserves `[0, 1]`. -/
theorem sineMap_mapsTo_Icc {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    MapsTo (sineMap β) (Icc 0 1) (Icc 0 1) := by
  intro x hx
  unfold sineMap
  have hsin_nn : 0 ≤ Real.sin (Real.pi * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
      (mul_le_of_le_one_right Real.pi_pos.le hx.2)
  have hsin_le : Real.sin (Real.pi * x) ≤ 1 := Real.sin_le_one _
  constructor
  · exact mul_nonneg hβ0 hsin_nn
  · nlinarith

/-- For `β > 1`, `sineMap β (1 / 2) = β > 1`, showing that the parameter range `[0, 4]` stated
below Equation (3) (`paper.md:167`) leaves `[0, 1]` once `β > 1`. -/
theorem sineMap_half (β : ℝ) : sineMap β (1 / 2) = β := by
  unfold sineMap
  have h : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  rw [h, Real.sin_pi_div_two, mul_one]

/-! ### Equation (4): Finite-Time and Asymptotic Lyapunov Exponents -/

/-- The `n`-step finite-time Lyapunov exponent average from Equation (4) (`paper.md:176-179`):
`(1 / n) * ∑_{i=0}^{n-1} log |f'(f^[i] x₀)|`. -/
noncomputable def lyapunovPartialSum (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, Real.log |deriv f (f^[i] x₀)|

/-- `f` has asymptotic Lyapunov exponent `L` at initial point `x₀` when `lyapunovPartialSum f x₀ n`
converges to `L` as `n → ∞`. -/
def HasLyapunovExponent (f : ℝ → ℝ) (x₀ L : ℝ) : Prop :=
  Tendsto (lyapunovPartialSum f x₀) atTop (nhds L)

/-- Chain rule for iterates along an orbit: if `f` is differentiable at `f^[i] x₀` for all `i < n`,
then `f^[n]` has derivative `∏_{i=0}^{n-1} f'(f^[i] x₀)` at `x₀`. -/
theorem hasDerivAt_iterate_of_orbit {f : ℝ → ℝ} {x₀ : ℝ} {n : ℕ}
    (hdiff : ∀ i < n, DifferentiableAt ℝ f (f^[i] x₀)) :
    HasDerivAt (f^[n]) (∏ i ∈ Finset.range n, deriv f (f^[i] x₀)) x₀ := by
  induction n with
  | zero =>
    simpa only [Function.iterate_zero, Finset.range_zero, Finset.prod_empty] using hasDerivAt_id x₀
  | succ k ih =>
    have hdiff_k : ∀ i < k, DifferentiableAt ℝ f (f^[i] x₀) :=
      fun i hi ↦ hdiff i (Nat.lt_succ_of_lt hi)
    have hfk : HasDerivAt (f^[k]) (∏ i ∈ Finset.range k, deriv f (f^[i] x₀)) x₀ := ih hdiff_k
    have hstep : HasDerivAt f (deriv f (f^[k] x₀)) (f^[k] x₀) :=
      (hdiff k (Nat.lt_succ_self k)).hasDerivAt
    have hcomp : HasDerivAt (f ∘ f^[k])
        (deriv f (f^[k] x₀) * ∏ i ∈ Finset.range k, deriv f (f^[i] x₀)) x₀ :=
      hstep.comp x₀ hfk
    rw [Finset.prod_range_succ, mul_comm]
    simpa only [Function.iterate_succ'] using hcomp

/-- The derivative of `f^[n]` at `x₀` equals the product of derivatives along the orbit. -/
theorem deriv_iterate_eq_prod {f : ℝ → ℝ} {x₀ : ℝ} {n : ℕ}
    (hdiff : ∀ i < n, DifferentiableAt ℝ f (f^[i] x₀)) :
    deriv (f^[n]) x₀ = ∏ i ∈ Finset.range n, deriv f (f^[i] x₀) :=
  (hasDerivAt_iterate_of_orbit hdiff).deriv

/-- Chain-rule identity for Equation (4): along any differentiable orbit with nonvanishing
derivatives, the finite-time Lyapunov sum equals `(1 / n) * log |(f^[n])'(x₀)|`. -/
theorem lyapunovPartialSum_eq_log_abs_deriv_iterate {f : ℝ → ℝ} {x₀ : ℝ} {n : ℕ}
    (hdiff : ∀ i < n, DifferentiableAt ℝ f (f^[i] x₀))
    (hne : ∀ i < n, deriv f (f^[i] x₀) ≠ 0) :
    lyapunovPartialSum f x₀ n = (1 / (n : ℝ)) * Real.log |deriv (f^[n]) x₀| := by
  unfold lyapunovPartialSum
  rw [deriv_iterate_eq_prod hdiff, Finset.abs_prod]
  congr 1
  rw [Real.log_prod]
  intro i hi
  exact abs_ne_zero.mpr (hne i (Finset.mem_range.mp hi))

/-- Uniform expansion lower bound: if `0 < c` and `c ≤ |deriv f (f^[i] x₀)|` for every `i < n`
(`n ≥ 1`), then `Real.log c ≤ lyapunovPartialSum f x₀ n`. -/
theorem log_le_lyapunovPartialSum_of_le_abs_deriv {f : ℝ → ℝ} {x₀ c : ℝ} {n : ℕ}
    (hc : 0 < c) (hn : 0 < n) (hbound : ∀ i < n, c ≤ |deriv f (f^[i] x₀)|) :
    Real.log c ≤ lyapunovPartialSum f x₀ n := by
  unfold lyapunovPartialSum
  have hsum : (n : ℝ) * Real.log c ≤ ∑ i ∈ Finset.range n, Real.log |deriv f (f^[i] x₀)| := by
    calc (n : ℝ) * Real.log c
        = ∑ _i ∈ Finset.range n, Real.log c := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range n, Real.log |deriv f (f^[i] x₀)| := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          exact Real.log_le_log hc (hbound i (Finset.mem_range.mp hi))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc Real.log c = (1 / (n : ℝ)) * ((n : ℝ) * Real.log c) := by field_simp [hn_pos.ne']
    _ ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, Real.log |deriv f (f^[i] x₀)| :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

/-- If `x₀` is a fixed point of `f`, its Lyapunov exponent exists and equals `log |deriv f x₀|`. -/
theorem hasLyapunovExponent_of_fixedPoint {f : ℝ → ℝ} {x₀ : ℝ} (hfix : f x₀ = x₀) :
    HasLyapunovExponent f x₀ (Real.log |deriv f x₀|) := by
  have hiter : ∀ i : ℕ, f^[i] x₀ = x₀ := fun i ↦ Function.iterate_fixed hfix i
  have hev : ∀ᶠ n : ℕ in atTop, lyapunovPartialSum f x₀ n = Real.log |deriv f x₀| := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    unfold lyapunovPartialSum
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    simp only [hiter, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_ne]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Expanding-branch AHYB Lyapunov lower bound: any orbit of `ahybMap A` (`0 < A < 2`) staying in
the open expanding branches `(0, 3/2) ∪ (3, 4)` has positive finite-time Lyapunov exponent
strictly above `log 2` for every `n ≥ 1`. -/
theorem log_two_lt_lyapunovPartialSum_ahyb {A x₀ : ℝ} {n : ℕ}
    (hA0 : 0 < A) (hA2 : A < 2) (hn : 0 < n)
    (horb : ∀ i < n,
      (ahybMap A)^[i] x₀ ∈ Ioo (0 : ℝ) (3 / 2) ∨ (ahybMap A)^[i] x₀ ∈ Ioo (3 : ℝ) 4) :
    Real.log 2 < lyapunovPartialSum (ahybMap A) x₀ n := by
  have hmin : ∃ c, 2 < c ∧ ∀ i < n, c ≤ |deriv (ahybMap A) ((ahybMap A)^[i] x₀)| := by
    refine ⟨2 + A, by linarith, fun i hi ↦ ?_⟩
    rcases horb i hi with hlow | hhigh
    · rw [(hasDerivAt_ahybMap_low A hlow.2).deriv, ahybDeriv_of_lt_three_halves hlow.2,
        abs_of_pos (by linarith)]
    · have hgt3 : 3 < (ahybMap A)^[i] x₀ := hhigh.1
      rw [(hasDerivAt_ahybMap_high A hgt3).deriv,
        ahybDeriv_of_three_le (le_of_lt hgt3), abs_of_neg (by linarith)]
      linarith
  obtain ⟨c, hc2, hcb⟩ := hmin
  have hle := log_le_lyapunovPartialSum_of_le_abs_deriv (by linarith : (0 : ℝ) < c) hn hcb
  exact lt_of_lt_of_le (Real.log_lt_log (by norm_num) hc2) hle

/-- Unconditional non-vacuity witness for the expanding-branch Lyapunov lower bound:
for `A = 1`, `x₀ = 1/4`, `n = 2`, the orbit points `x₀ = 1/4` and `x₁ = 3/4` both lie in
`(0, 3/2)`, giving `log 2 < lyapunovPartialSum (ahybMap 1) (1/4) 2`. -/
theorem ahyb_expanding_orbit_witness :
    Real.log 2 < lyapunovPartialSum (ahybMap 1) (1 / 4) 2 := by
  refine log_two_lt_lyapunovPartialSum_ahyb (by norm_num) (by norm_num) (by norm_num) ?_
  intro i hi
  match i, hi with
  | 0, _ =>
    left
    norm_num
  | 1, _ =>
    left
    simp only [Function.iterate_one]
    rw [ahybMap_of_lt_three_halves (by norm_num)]
    norm_num

/-- Concrete chaotic Lyapunov exponent witness for the logistic map `b = 4`:
at the unstable fixed point `x₀ = 3/4`, `HasLyapunovExponent (logisticMap 4) (3/4) (Real.log 2)`. -/
theorem hasLyapunovExponent_logisticMap_four_fixedPoint :
    HasLyapunovExponent (logisticMap 4) (3 / 4) (Real.log 2) := by
  have hfix : logisticMap 4 (3 / 4) = 3 / 4 := by
    simpa only [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using
      logisticMap_fixedPoint (b := 4) (by norm_num)
  have hd : |deriv (logisticMap 4) (3 / 4)| = 2 := by
    rw [deriv_logisticMap]
    norm_num
  simpa only [hd] using hasLyapunovExponent_of_fixedPoint hfix

/-- Concrete Lyapunov exponent witness for the sine map at its fixed point `0`:
for `β > 0`, `HasLyapunovExponent (sineMap β) 0 (Real.log (β * Real.pi))`. -/
theorem hasLyapunovExponent_sineMap_zero {β : ℝ} (hβ : 0 < β) :
    HasLyapunovExponent (sineMap β) 0 (Real.log (β * Real.pi)) := by
  have hfix : sineMap β 0 = 0 := by simp [sineMap]
  have hd : |deriv (sineMap β) 0| = β * Real.pi := by
    rw [deriv_sineMap, mul_zero, Real.cos_zero, mul_one,
      abs_of_pos (mul_pos hβ Real.pi_pos)]
  simpa only [hd] using hasLyapunovExponent_of_fixedPoint hfix

end Papers.arxiv_2310_05940
