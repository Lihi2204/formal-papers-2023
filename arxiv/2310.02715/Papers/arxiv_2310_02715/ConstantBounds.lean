module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Davydov, Stefano Marcugini,
   Fernanda Pambianco, "Further results on covering codes with radius R and codimension tR + 1",
   arXiv:2310.02715 (v1), https://arxiv.org/abs/2310.02715. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Asymptotic Constant Bounds and Comparison with Known Covering Bounds

This module formalizes under standard Lean axioms the analytic properties of the asymptotic
leading constant `cNew R = (R! / R^(R - 2))^(1 / R)` and its comparison with previously known
constants `cKnw R t` for covering codes of radius `R` and codimension `r = t * R + 1` in
`arXiv:2310.02715v1`.

Using Robbins' strict two-sided Stirling bounds `Real.stirling_robbins_lt_factorial` and
`Real.factorial_lt_stirling_robbins` from `PaperLib.Analysis.SpecialFunctions.StirlingBinet`,
we deduce the strict two-sided envelope bounds and asymptotic equivalence for `cNew R`, establish
its limit `e⁻¹` as `R → ∞`, and prove all monotonicity and asymptotic comparison results for
single-block (`r = R + 1`) and lifted multi-block (`r = t * R + 1`, `t ≥ 2`) codimensions,
together with the corresponding comparison limits for the repaired Construction B constant
`R * cNew R`.

## Main declarations

- `Papers.arxiv_2310_02715.cNew`: the asymptotic constant `((R! : ℝ) / R^(R - 2))^(1 / R)`.
- `Papers.arxiv_2310_02715.cKnwSingle`: the known constant for codimension `r = R + 1`.
- `Papers.arxiv_2310_02715.cKnw`: the piecewise known constant across `R ≥ 3` and `r = t * R + 1`.
- `Papers.arxiv_2310_02715.cNewLowerEnv`, `Papers.arxiv_2310_02715.cNewUpperEnv`: lower and
  upper Robbins-Stirling smooth envelopes for `cNew`.
- `Papers.arxiv_2310_02715.cNewLowerEnv_mul_exp_lt_cNew`,
  `Papers.arxiv_2310_02715.cNew_robbins_bounds`: strict two-sided Robbins-Stirling bounds for
  `cNew R` (`3 ≤ R`), deduced via `Real.stirling_robbins_lt_factorial` and
  `Real.factorial_lt_stirling_robbins` (`PaperLib.Analysis.SpecialFunctions.StirlingBinet`).
- `Papers.arxiv_2310_02715.cNew_isEquivalent_cNewLowerEnv`,
  `Papers.arxiv_2310_02715.cNew_div_isEquivalent_cNewLowerEnv_div`: asymptotic equivalences of
  `cNew R` and `cNew R / R` with their lower envelope counterparts.
- `Papers.arxiv_2310_02715.tendsto_cNew`, `Papers.arxiv_2310_02715.tendsto_cNew_one_div_exp`,
  `Papers.arxiv_2310_02715.tendsto_mul_cNew_div`: convergence of `cNew R` and `(R * cNew R) / R`
  to `e⁻¹`.
- `Papers.arxiv_2310_02715.strictAntiOn_cNewLowerEnv`,
  `Papers.arxiv_2310_02715.strictAntiOn_cNewLowerEnv_div`,
  `Papers.arxiv_2310_02715.strictAntiOn_cNewUpperEnv`,
  `Papers.arxiv_2310_02715.strictAntiOn_cNewUpperEnv_div`,
  `Papers.arxiv_2310_02715.cNew_enclosed_by_decreasing`,
  `Papers.arxiv_2310_02715.cNew_div_enclosed_by_decreasing`: strict decrease of all four
  envelopes on `[3, ∞)` and enclosure of `cNew R` and `cNew R / R`.
- `Papers.arxiv_2310_02715.singleCodimRatio`,
  `Papers.arxiv_2310_02715.hasDerivAt_singleCodimRatio`,
  `Papers.arxiv_2310_02715.strictMonoOn_singleCodimRatio`,
  `Papers.arxiv_2310_02715.tendsto_cKnwSingle_div_cNew_sub`,
  `Papers.arxiv_2310_02715.cKnwSingle_div_cNew_isEquivalent`,
  `Papers.arxiv_2310_02715.one_lt_cKnwSingle_div_mul_cNew`,
  `Papers.arxiv_2310_02715.tendsto_cKnwSingle_div_mul_cNew`: derivative, strict monotonicity,
  and asymptotic behavior of the single-block ratio `cKnwSingle R / cNew R` and its repaired
  counterpart `cKnwSingle R / (R * cNew R)`.
- `Papers.arxiv_2310_02715.strictMonoOn_multiCodimLowerEnv`,
  `Papers.arxiv_2310_02715.strictMonoOn_multiCodimUpperEnv`,
  `Papers.arxiv_2310_02715.multiCodimRatio_robbins_bounds`,
  `Papers.arxiv_2310_02715.multiCodimRatio_isEquivalent`,
  `Papers.arxiv_2310_02715.tendsto_multiCodim_div_mul_cNew`: strict monotonicity of the
  envelopes and asymptotic growth of `(343 / 100) * R / cNew R` and its repaired counterpart.

## Source correspondence

- `\label{eq1:c knw}` (`arXiv:2310.02715v1`, Section 1): `cKnwSingle`, `cKnw`.
- `\label{eq1:c new}` (`arXiv:2310.02715v1`, Section 1): `cNew`.
- `\label{eq1:knw/new}` (`arXiv:2310.02715v1`, Section 1): `cKnw_div_cNew_three`,
  `cKnw_div_cNew_three_eq_rpow`, `two_lt_cKnw_div_cNew_three`, `cKnwSingle_div_cNew`,
  `cKnw_div_cNew_single`, `cKnw_div_cNew_multi`.
- Robbins-Stirling display and `\label{eq5:le cnew le}`, `\label{eq5:approximRbig}`
  (`arXiv:2310.02715v1`, Section 3): `cNewLowerEnv_mul_exp_lt_cNew`, `cNew_robbins_bounds` (via
  `Real.stirling_robbins_lt_factorial` and `Real.factorial_lt_stirling_robbins` in
  `PaperLib.Analysis.SpecialFunctions.StirlingBinet`), `cNew_isEquivalent_cNewLowerEnv`,
  `cNew_div_isEquivalent_cNewLowerEnv_div`.
- `\label{lem_lim_cnew}`, `\label{eq1:lim cnew}` (`arXiv:2310.02715v1`, Section 3):
  `tendsto_cNew`, `tendsto_cNew_one_div_exp`, `tendsto_mul_cNew_div`.
- `\label{sec:propCnew}`, `\label{lem5:r=R+1}` (`arXiv:2310.02715v1`, Section 5):
  `strictAntiOn_cNewLowerEnv`, `strictAntiOn_cNewLowerEnv_div`, `strictAntiOn_cNewUpperEnv`,
  `strictAntiOn_cNewUpperEnv_div`, `cNew_enclosed_by_decreasing`,
  `cNew_div_enclosed_by_decreasing`.
- `\label{eq5:r=R+1}`, `\label{limit2}` (`arXiv:2310.02715v1`, Section 5): `singleCodimRatio`,
  `hasDerivAt_singleCodimRatio`, `strictMonoOn_singleCodimRatio`,
  `tendsto_cKnwSingle_div_cNew_sub`, `cKnwSingle_div_cNew_isEquivalent`,
  `cKnw_div_cNew_single_isEquivalent`.
- Multi-block ratio comparison (`arXiv:2310.02715v1`, Section 5):
  `strictMonoOn_multiCodimLowerEnv`, `strictMonoOn_multiCodimUpperEnv`,
  `multiCodimRatio_robbins_bounds`, `cKnw_div_cNew_multi_robbins_bounds`,
  `multiCodimRatio_isEquivalent`, `cKnw_div_cNew_multi_isEquivalent`.

## Formalization notes

- In Section 3 of `arXiv:2310.02715v1`, an omitted factor of `R` in the algebraic derivation for
  Construction B replaces `(R : ℝ) * cNew R` by `cNew R`. Alongside the properties of `cNew R` as
  written in Section 5, we prove `tendsto_mul_cNew_div`, `one_lt_cKnwSingle_div_mul_cNew`,
  `tendsto_cKnwSingle_div_mul_cNew`, and `tendsto_multiCodim_div_mul_cNew` for `(R : ℝ) * cNew R`.
- At the end of Section 5 of `arXiv:2310.02715v1`, the display `c^{knw}_R / c^{new}_R =
  3.43 R / c^{new}_R` is stated under `R ≥ 3, t ≥ 2`, whereas `\eqref{eq1:c knw}` assigns
  `c^{knw}_3 = 18^{1/3}` for `R = 3` and `3.43 R` for `R ≥ 4, t ≥ 2`. We prove the envelope bounds
  directly for `(343 / 100 : ℝ) * R / cNew R` for all `3 ≤ R` and specialize to `cKnw R t / cNew R`
  for `4 ≤ R` and `2 ≤ t`.
-/

public section

open scoped Topology Asymptotics

namespace Papers.arxiv_2310_02715

/-! ### Constants, envelopes, positivity, and algebraic ratio identities -/

/-- The asymptotic constant `((R! : ℝ) / R^(R - 2))^(1 / R)` for covering radius `R`. -/
noncomputable def cNew (R : ℕ) : ℝ :=
  ((R.factorial : ℝ) / (R : ℝ) ^ (R - 2)) ^ (1 / (R : ℝ))

/-- Definitional unfolding of `cNew`. -/
theorem cNew_def (R : ℕ) :
    cNew R = ((R.factorial : ℝ) / (R : ℝ) ^ (R - 2)) ^ (1 / (R : ℝ)) := by
  rfl

/-- Previously known asymptotic constant `(R / (R - 1)) * (R * (R - 1) * R!)^(1 / R)` for
covering codes of radius `R` and codimension `r = R + 1`. -/
noncomputable def cKnwSingle (R : ℕ) : ℝ :=
  ((R : ℝ) / ((R : ℝ) - 1)) * ((R : ℝ) * ((R : ℝ) - 1) * (R.factorial : ℝ)) ^ (1 / (R : ℝ))

/-- Definitional unfolding of `cKnwSingle`. -/
theorem cKnwSingle_def (R : ℕ) :
    cKnwSingle R =
      ((R : ℝ) / ((R : ℝ) - 1)) *
        ((R : ℝ) * ((R : ℝ) - 1) * (R.factorial : ℝ)) ^ (1 / (R : ℝ)) := by
  rfl

/-- Piecewise previously known asymptotic constant for covering codes of radius `R` and
codimension `r = t * R + 1`: `18^(1 / 3)` when `R = 3`, `cKnwSingle R` when `R ≠ 3` and `t = 1`,
and `(343 / 100) * R` otherwise. -/
noncomputable def cKnw (R t : ℕ) : ℝ :=
  if R = 3 then (18 : ℝ) ^ (1 / (3 : ℝ))
  else if t = 1 then cKnwSingle R
  else (343 / 100 : ℝ) * (R : ℝ)

/-- Definitional unfolding of `cKnw`. -/
theorem cKnw_def (R t : ℕ) :
    cKnw R t =
      if R = 3 then (18 : ℝ) ^ (1 / (3 : ℝ))
      else if t = 1 then cKnwSingle R
      else (343 / 100 : ℝ) * (R : ℝ) := by
  rfl

/-- At `R = 3`, `cKnw 3 t` equals `18^(1 / 3)` for every `t`. -/
@[simp, grind =]
theorem cKnw_three (t : ℕ) : cKnw 3 t = (18 : ℝ) ^ (1 / (3 : ℝ)) := by
  simp [cKnw]

/-- For `R ≠ 3` and `t = 1`, `cKnw R 1` equals `cKnwSingle R`. -/
theorem cKnw_one_of_ne_three {R : ℕ} (hR : R ≠ 3) : cKnw R 1 = cKnwSingle R := by
  simp [cKnw, hR]

/-- For `R ≠ 3` and `t ≠ 1`, `cKnw R t` equals `(343 / 100) * R`. -/
theorem cKnw_of_ne_three_of_ne_one {R t : ℕ} (hR : R ≠ 3) (ht : t ≠ 1) :
    cKnw R t = (343 / 100 : ℝ) * (R : ℝ) := by
  simp [cKnw, hR, ht]

/-- Smooth lower Stirling envelope `e⁻¹ * (2 * π * x^5)^(1 / (2 * x))` for `cNew`. -/
noncomputable def cNewLowerEnv (x : ℝ) : ℝ :=
  Real.exp (-1) * (2 * Real.pi * x ^ 5) ^ (1 / (2 * x))

/-- Definitional unfolding of `cNewLowerEnv`. -/
theorem cNewLowerEnv_def (x : ℝ) :
    cNewLowerEnv x = Real.exp (-1) * (2 * Real.pi * x ^ 5) ^ (1 / (2 * x)) := by
  rfl

/-- Smooth upper Robbins-Stirling envelope `cNewLowerEnv x * exp (1 / (12 * x^2))` for `cNew`. -/
noncomputable def cNewUpperEnv (x : ℝ) : ℝ :=
  cNewLowerEnv x * Real.exp (1 / (12 * x ^ 2))

/-- Definitional unfolding of `cNewUpperEnv`. -/
theorem cNewUpperEnv_def (x : ℝ) :
    cNewUpperEnv x = cNewLowerEnv x * Real.exp (1 / (12 * x ^ 2)) := by
  rfl

/-- For every positive radius `R ≥ 1`, `cNew R` is strictly positive. -/
theorem cNew_pos {R : ℕ} (hR : 1 ≤ R) : 0 < cNew R := by
  rw [cNew]
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : (0 : ℝ) < (R.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos R)
  positivity

/-- For every radius `R ≥ 2`, `cKnwSingle R` is strictly positive. -/
theorem cKnwSingle_pos {R : ℕ} (hR : 2 ≤ R) : 0 < cKnwSingle R := by
  rw [cKnwSingle]
  have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have hR1_pos : (0 : ℝ) < (R : ℝ) - 1 := by linarith
  have hfac : (0 : ℝ) < (R.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos R)
  positivity

/-- For every radius `R ≥ 3` and every `t : ℕ`, `cKnw R t` is strictly positive. -/
theorem cKnw_pos {R t : ℕ} (hR : 3 ≤ R) : 0 < cKnw R t := by
  rw [cKnw]
  split_ifs with h3 ht
  · positivity
  · exact cKnwSingle_pos (by omega)
  · have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity

/-- For every `x > 0`, the lower Stirling envelope `cNewLowerEnv x` is strictly positive. -/
theorem cNewLowerEnv_pos {x : ℝ} (hx : 0 < x) : 0 < cNewLowerEnv x := by
  rw [cNewLowerEnv]
  positivity

/-- For every `x > 0`, the upper Robbins-Stirling envelope `cNewUpperEnv x` is strictly positive. -/
theorem cNewUpperEnv_pos {x : ℝ} (hx : 0 < x) : 0 < cNewUpperEnv x := by
  rw [cNewUpperEnv]
  exact mul_pos (cNewLowerEnv_pos hx) (Real.exp_pos _)

/-- At `R = 3`, `cNew 3 = 2^(1 / 3)`. -/
theorem cNew_three : cNew 3 = (2 : ℝ) ^ (1 / (3 : ℝ)) := by
  rw [cNew]
  norm_num [Nat.factorial]

/-- At `R = 3`, the ratio `cKnw 3 t / cNew 3` equals `18^(1 / 3) / 2^(1 / 3)`. -/
theorem cKnw_div_cNew_three (t : ℕ) :
    cKnw 3 t / cNew 3 = (18 : ℝ) ^ (1 / (3 : ℝ)) / (2 : ℝ) ^ (1 / (3 : ℝ)) := by
  rw [cKnw_three, cNew_three]

/-- At `R = 3`, the ratio `cKnw 3 t / cNew 3` simplifies to `3^(2 / 3)`. -/
theorem cKnw_div_cNew_three_eq_rpow (t : ℕ) :
    cKnw 3 t / cNew 3 = (3 : ℝ) ^ (2 / (3 : ℝ)) := by
  rw [cKnw_div_cNew_three, ← Real.div_rpow (by norm_num) (by norm_num)]
  have h9 : (18 : ℝ) / 2 = (3 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h9, ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- At `R = 3`, the improvement ratio `cKnw 3 t / cNew 3` strictly exceeds `2`. -/
theorem two_lt_cKnw_div_cNew_three (t : ℕ) : 2 < cKnw 3 t / cNew 3 := by
  rw [cKnw_div_cNew_three, ← Real.div_rpow (by norm_num) (by norm_num)]
  have h2 : (2 : ℝ) = (8 : ℝ) ^ (1 / (3 : ℝ)) := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h8, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h2]
  exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)

/-- Exact algebraic simplification of `cKnwSingle R / cNew R` for all `R ≥ 2`. -/
theorem cKnwSingle_div_cNew {R : ℕ} (hR : 2 ≤ R) :
    cKnwSingle R / cNew R =
      ((R : ℝ) ^ 2 / ((R : ℝ) - 1)) * (((R : ℝ) - 1) / (R : ℝ)) ^ (1 / (R : ℝ)) := by
  rw [cKnwSingle, cNew]
  have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  set x : ℝ := (R : ℝ)
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have hfac_pos : (0 : ℝ) < (R.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos R)
  have hpow_eq : x ^ (R - 2) * x ^ 2 = x ^ R := by
    rw [← pow_add]
    congr 1
    omega
  rw [mul_div_assoc, ← Real.div_rpow (by positivity) (by positivity)]
  have hbase :
      x * (x - 1) * (R.factorial : ℝ) / ((R.factorial : ℝ) / x ^ (R - 2)) =
        ((x - 1) / x) * x ^ R := by
    rw [← hpow_eq]
    field_simp [hfac_pos.ne', hx_pos.ne']
  rw [hbase, Real.mul_rpow (by positivity) (by positivity)]
  have hxr : (x ^ R) ^ (1 / x) = x := by
    rw [← Real.rpow_natCast x R, ← Real.rpow_mul hx_pos.le]
    have hx_inv : (R : ℝ) * (1 / x) = 1 := by
      change x * (1 / x) = 1
      field_simp [hx_pos.ne']
    rw [hx_inv, Real.rpow_one]
  rw [hxr]
  ring

/-- For `R ≥ 4` and single-block codimension (`t = 1`), `cKnw R 1 / cNew R` equals
`(R^2 / (R - 1)) * ((R - 1) / R)^(1 / R)`. -/
theorem cKnw_div_cNew_single {R : ℕ} (hR : 4 ≤ R) :
    cKnw R 1 / cNew R =
      ((R : ℝ) ^ 2 / ((R : ℝ) - 1)) * (((R : ℝ) - 1) / (R : ℝ)) ^ (1 / (R : ℝ)) := by
  rw [cKnw_one_of_ne_three (by omega)]
  exact cKnwSingle_div_cNew (by omega)

/-- For `R ≥ 4` and `t ≥ 2`, `cKnw R t / cNew R` equals `(343 / 100) * R / cNew R`. -/
theorem cKnw_div_cNew_multi {R t : ℕ} (hR : 4 ≤ R) (ht : 2 ≤ t) :
    cKnw R t / cNew R = (343 / 100 : ℝ) * (R : ℝ) / cNew R := by
  rw [cKnw_of_ne_three_of_ne_one (by omega) (by omega)]

/-! ### Robbins' strict two-sided Stirling inequality and consequences for `cNew` -/

private lemma stirling_term_rpow_eq_cNewLowerEnv {R : ℕ} (hR : 2 ≤ R) :
    ((Real.sqrt (2 * Real.pi * R) * ((R : ℝ) / Real.exp 1) ^ R) / (R : ℝ) ^ (R - 2)) ^
        (1 / (R : ℝ)) =
      cNewLowerEnv R := by
  have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  set x : ℝ := (R : ℝ) with hx
  have hx_pos : 0 < x := by linarith
  have hpow : x ^ (R - 2) * x ^ 2 = x ^ R := by
    rw [← pow_add]
    congr 1
    omega
  have hquot :
      (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ R) / x ^ (R - 2) =
        Real.sqrt (2 * Real.pi * x ^ 5) / Real.exp x := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, ← hx, ← hpow]
    have hsqrt5 : Real.sqrt (2 * Real.pi * x ^ 5) = Real.sqrt (2 * Real.pi * x) * x ^ 2 := by
      have h5 : 2 * Real.pi * x ^ 5 = (2 * Real.pi * x) * (x ^ 2) ^ 2 := by ring
      rw [h5, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hsqrt5]
    field_simp [hx_pos.ne', (Real.exp_pos x).ne']
  change ((Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ R) / x ^ (R - 2)) ^ (1 / x) =
    cNewLowerEnv x
  rw [hquot, Real.div_rpow (by positivity) (by positivity)]
  have hexp : (Real.exp x) ^ (1 / x) = Real.exp 1 := by
    rw [← Real.exp_mul, mul_one_div, div_self hx_pos.ne']
  have hsqrt_rpow :
      (Real.sqrt (2 * Real.pi * x ^ 5)) ^ (1 / x) = (2 * Real.pi * x ^ 5) ^ (1 / (2 * x)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [hexp, hsqrt_rpow, cNewLowerEnv, Real.exp_neg, div_eq_inv_mul]

/-- Sharp Robbins lower bound on `cNew R` for `R ≥ 2`. -/
theorem cNewLowerEnv_mul_exp_lt_cNew {R : ℕ} (hR : 2 ≤ R) :
    cNewLowerEnv R * Real.exp (1 / ((12 * (R : ℝ) + 1) * (R : ℝ))) < cNew R := by
  have hR1 : 1 ≤ R := by omega
  have hx_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  have hfac := Real.stirling_robbins_lt_factorial hR1
  have hdiv :
      (Real.sqrt (2 * Real.pi * R) * ((R : ℝ) / Real.exp 1) ^ R *
          Real.exp (1 / (12 * (R : ℝ) + 1))) / (R : ℝ) ^ (R - 2) <
        (R.factorial : ℝ) / (R : ℝ) ^ (R - 2) :=
    div_lt_div_of_pos_right hfac (by positivity)
  have hrpow := Real.rpow_lt_rpow (by positivity) hdiv (one_div_pos.mpr hx_pos)
  rw [← cNew, mul_div_right_comm, Real.mul_rpow (by positivity) (by positivity),
    stirling_term_rpow_eq_cNewLowerEnv hR, ← Real.exp_mul] at hrpow
  convert hrpow using 3
  have hd : 0 < 12 * (R : ℝ) + 1 := by positivity
  field_simp [hx_pos.ne', hd.ne']

/-- Strict two-sided Robbins-Stirling bounds for `cNew R` for all `R ≥ 3`:
`exp (-1) < cNewLowerEnv R < cNew R < cNewUpperEnv R`. -/
theorem cNew_robbins_bounds {R : ℕ} (hR : 3 ≤ R) :
    Real.exp (-1) < cNewLowerEnv R ∧ cNewLowerEnv R < cNew R ∧ cNew R < cNewUpperEnv R := by
  have hR1 : 1 ≤ R := by omega
  have hR2 : 2 ≤ R := by omega
  have hx3 : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hx_pos : (0 : ℝ) < (R : ℝ) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [cNewLowerEnv]
    have hbase : 1 < 2 * Real.pi * (R : ℝ) ^ 5 := by
      have hpi := Real.pi_gt_three
      have hpow : (1 : ℝ) ≤ (R : ℝ) ^ 5 := one_le_pow₀ (by linarith)
      nlinarith
    have hrpow : 1 < (2 * Real.pi * (R : ℝ) ^ 5) ^ (1 / (2 * (R : ℝ))) :=
      Real.one_lt_rpow hbase (by positivity)
    nlinarith [Real.exp_pos (-1)]
  · have hsharp := cNewLowerEnv_mul_exp_lt_cNew hR2
    have hexp_gt : 1 < Real.exp (1 / ((12 * (R : ℝ) + 1) * (R : ℝ))) :=
      Real.one_lt_exp_iff.mpr (by positivity)
    nlinarith [cNewLowerEnv_pos hx_pos]
  · have hfac := Real.factorial_lt_stirling_robbins hR1
    have hdiv :
        (R.factorial : ℝ) / (R : ℝ) ^ (R - 2) <
          (Real.sqrt (2 * Real.pi * R) * ((R : ℝ) / Real.exp 1) ^ R *
            Real.exp (1 / (12 * (R : ℝ)))) / (R : ℝ) ^ (R - 2) :=
      div_lt_div_of_pos_right hfac (by positivity)
    have hrpow := Real.rpow_lt_rpow (by positivity) hdiv (one_div_pos.mpr hx_pos)
    rw [← cNew, mul_div_right_comm, Real.mul_rpow (by positivity) (by positivity),
      stirling_term_rpow_eq_cNewLowerEnv hR2, ← Real.exp_mul] at hrpow
    convert hrpow using 1
    rw [cNewUpperEnv]
    congr 2
    field_simp [hx_pos.ne']

private lemma tendsto_cNew_div_cNewLowerEnv :
    Filter.Tendsto (fun R : ℕ ↦ cNew R / cNewLowerEnv R) Filter.atTop (nhds 1) := by
  have hupper :
      Filter.Tendsto (fun R : ℕ ↦ Real.exp (1 / (12 * (R : ℝ) ^ 2))) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun R : ℕ ↦ 1 / (12 * (R : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun R : ℕ ↦ (12 : ℝ) * (R : ℝ) ^ 2) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num)
          ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsq
    have hexp := (Real.continuous_exp.tendsto 0).comp hinv
    simpa only [Real.exp_zero, Function.comp_def] using hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with R hR
    have hb := cNew_robbins_bounds hR
    have hpos := cNewLowerEnv_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hR))
    exact (one_lt_div hpos).mpr hb.2.1 |>.le
  · filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with R hR
    have hb := cNew_robbins_bounds hR
    have hpos := cNewLowerEnv_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hR))
    rw [div_le_iff₀ hpos, mul_comm]
    exact hb.2.2.le

/-- Asymptotic equivalence `cNew R ~ cNewLowerEnv R` as `R → ∞`. -/
theorem cNew_isEquivalent_cNewLowerEnv :
    Asymptotics.IsEquivalent Filter.atTop cNew (fun R : ℕ ↦ cNewLowerEnv R) :=
  Asymptotics.isEquivalent_of_tendsto_one tendsto_cNew_div_cNewLowerEnv

/-- Asymptotic equivalence `cNew R / R ~ cNewLowerEnv R / R` as `R → ∞`. -/
theorem cNew_div_isEquivalent_cNewLowerEnv_div :
    Asymptotics.IsEquivalent Filter.atTop
      (fun R : ℕ ↦ cNew R / (R : ℝ))
      (fun R : ℕ ↦ cNewLowerEnv R / (R : ℝ)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  refine tendsto_cNew_div_cNewLowerEnv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with R hR
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (div_div_div_cancel_right₀ hR_ne (cNew R) (cNewLowerEnv R)).symm

/-! ### Asymptotic limit of `cNew` -/

private lemma tendsto_cNewLowerEnv_real :
    Filter.Tendsto cNewLowerEnv Filter.atTop (nhds (Real.exp (-1))) := by
  have hexp_arg :
      Filter.Tendsto
        (fun x : ℝ ↦ Real.log (2 * Real.pi) / (2 * x) + (5 / 2 : ℝ) * (Real.log x / x))
        Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.log (2 * Real.pi) / (2 * x))
        Filter.atTop (nhds 0) := by
      have h2x : Filter.Tendsto (fun x : ℝ ↦ (2 : ℝ) * x) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
      simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h2x)
    have h2 : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using h1.add (h2.const_mul (5 / 2 : ℝ))
  have hrpow :
      Filter.Tendsto (fun x : ℝ ↦ (2 * Real.pi * x ^ 5) ^ (1 / (2 * x)))
        Filter.atTop (nhds 1) := by
    have hexp :
        Filter.Tendsto
          (fun x : ℝ ↦
            Real.exp (Real.log (2 * Real.pi) / (2 * x) + (5 / 2 : ℝ) * (Real.log x / x)))
          Filter.atTop (nhds 1) := by
      simpa only [Real.exp_zero, Function.comp_def] using
        (Real.continuous_exp.tendsto 0).comp hexp_arg
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_def_of_pos (by positivity)]
    congr 1
    rw [Real.log_mul (x := 2 * Real.pi) (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have hmul := hrpow.const_mul (Real.exp (-1))
  rw [mul_one] at hmul
  exact hmul.congr fun x ↦ (cNewLowerEnv_def x).symm

/-- As `R → ∞`, `cNew R` converges to `exp (-1)`. -/
theorem tendsto_cNew : Filter.Tendsto cNew Filter.atTop (nhds (Real.exp (-1))) := by
  have hlow : Filter.Tendsto (fun R : ℕ ↦ cNewLowerEnv R) Filter.atTop (nhds (Real.exp (-1))) :=
    tendsto_cNewLowerEnv_real.comp tendsto_natCast_atTop_atTop
  have hprod := tendsto_cNew_div_cNewLowerEnv.mul hlow
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with R hR
  have hpos := cNewLowerEnv_pos (Nat.cast_pos.mpr hR)
  exact div_mul_cancel₀ (cNew R) hpos.ne'

/-- As `R → ∞`, `cNew R` converges to `1 / e`. -/
theorem tendsto_cNew_one_div_exp : Filter.Tendsto cNew Filter.atTop (nhds (1 / Real.exp 1)) := by
  have h : Real.exp (-1) = 1 / Real.exp 1 := by
    rw [Real.exp_neg, inv_eq_one_div]
  rw [← h]
  exact tendsto_cNew

/-- Dividing the repaired Construction B constant `(R : ℝ) * cNew R` by `R` converges to
`exp (-1)` as `R → ∞`. -/
theorem tendsto_mul_cNew_div :
    Filter.Tendsto (fun R : ℕ ↦ ((R : ℝ) * cNew R) / (R : ℝ))
      Filter.atTop (nhds (Real.exp (-1))) := by
  refine tendsto_cNew.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with R hR
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_div_cancel_left₀ (cNew R) hR_ne).symm

/-! ### Monotonicity of Robbins envelopes and comparison with known bounds -/

private lemma strictAntiOn_mul_of_pos {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : StrictAntiOn f s) (hg : StrictAntiOn g s)
    (hf0 : ∀ x ∈ s, 0 < f x) (hg0 : ∀ x ∈ s, 0 < g x) :
    StrictAntiOn (fun x ↦ f x * g x) s := by
  intro x hx y hy hxy
  exact lt_trans (mul_lt_mul_of_pos_right (hf hx hy hxy) (hg0 y hy))
    (mul_lt_mul_of_pos_left (hg hx hy hxy) (hf0 x hx))

private lemma strictAntiOn_log_div_self :
    StrictAntiOn (fun x : ℝ ↦ Real.log x / x) (Set.Ici (3 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 3) ?_ ?_
  · refine ContinuousOn.div ?_ continuousOn_id (fun x hx ↦ ?_)
    · refine Real.continuousOn_log.mono (fun x hx ↦ ?_)
      simp only [Set.mem_Ici] at hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    · simp only [Set.mem_Ici] at hx
      linarith
  · intro x hx
    rw [interior_Ici] at hx
    have hx3 : 3 < x := hx
    have hx_pos : 0 < x := by linarith
    have hd : HasDerivAt (fun y : ℝ ↦ Real.log y / y) ((1 - Real.log x) / x ^ 2) x := by
      have h := (Real.hasDerivAt_log hx_pos.ne').div (hasDerivAt_id' x) hx_pos.ne'
      refine h.congr_deriv ?_
      field_simp [hx_pos.ne']
    rw [hd.deriv]
    have hlog_gt_one : 1 < Real.log x := by
      have hexp3 : Real.exp 1 < x := lt_trans Real.exp_one_lt_three hx3
      simpa using Real.log_lt_log (Real.exp_pos 1) hexp3
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hx_pos)

private lemma strictAntiOn_inv_Ici_three :
    StrictAntiOn (fun x : ℝ ↦ 1 / x) (Set.Ici (3 : ℝ)) := by
  intro x hx y _ hxy
  have hx3 : (3 : ℝ) ≤ x := hx
  exact one_div_lt_one_div_of_lt (by linarith) hxy

/-- The lower Stirling envelope `cNewLowerEnv` is strictly decreasing on `[3, ∞)`. -/
theorem strictAntiOn_cNewLowerEnv : StrictAntiOn cNewLowerEnv (Set.Ici (3 : ℝ)) := by
  intro x hx y hy hxy
  have hx3 : (3 : ℝ) ≤ x := hx
  have hy3 : (3 : ℝ) ≤ y := hy
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hpi_gt : 1 < 2 * Real.pi := by
    have := Real.pi_gt_three
    linarith
  have hlog_pi_pos : 0 < Real.log (2 * Real.pi) := Real.log_pos hpi_gt
  have heq : ∀ z : ℝ, 0 < z →
      cNewLowerEnv z =
        Real.exp (-1) *
          Real.exp (Real.log (2 * Real.pi) * (1 / (2 * z)) + (5 / 2 : ℝ) * (Real.log z / z)) := by
    intro z hz
    rw [cNewLowerEnv, Real.rpow_def_of_pos (by positivity)]
    congr 2
    rw [Real.log_mul (x := 2 * Real.pi) (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [heq x hx_pos, heq y hy_pos]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (Real.exp_pos (-1))
  have h1 : Real.log (2 * Real.pi) * (1 / (2 * y)) < Real.log (2 * Real.pi) * (1 / (2 * x)) :=
    mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt (by positivity) (by linarith)) hlog_pi_pos
  have h2 : (5 / 2 : ℝ) * (Real.log y / y) < (5 / 2 : ℝ) * (Real.log x / x) :=
    mul_lt_mul_of_pos_left (strictAntiOn_log_div_self hx hy hxy) (by norm_num)
  linarith

/-- The normalized lower envelope `x ↦ cNewLowerEnv x / x` is strictly decreasing on `[3, ∞)`. -/
theorem strictAntiOn_cNewLowerEnv_div :
    StrictAntiOn (fun x : ℝ ↦ cNewLowerEnv x / x) (Set.Ici (3 : ℝ)) := by
  have h := strictAntiOn_mul_of_pos strictAntiOn_cNewLowerEnv strictAntiOn_inv_Ici_three
    (fun x hx ↦ cNewLowerEnv_pos (by simp only [Set.mem_Ici] at hx; linarith))
    (fun x hx ↦ by simp only [Set.mem_Ici] at hx; positivity)
  refine h.congr fun x _ ↦ ?_
  dsimp only
  ring

/-- The upper Robbins-Stirling envelope `cNewUpperEnv` is strictly decreasing on `[3, ∞)`. -/
theorem strictAntiOn_cNewUpperEnv : StrictAntiOn cNewUpperEnv (Set.Ici (3 : ℝ)) := by
  have hexp_anti :
      StrictAntiOn (fun x : ℝ ↦ Real.exp (1 / (12 * x ^ 2))) (Set.Ici (3 : ℝ)) := by
    intro x hx y _ hxy
    have hx3 : (3 : ℝ) ≤ x := hx
    have hx_pos : 0 < x := by linarith
    refine Real.exp_lt_exp.mpr (one_div_lt_one_div_of_lt (by positivity) ?_)
    have hsq : x ^ 2 < y ^ 2 := by
      rw [sq_lt_sq, abs_of_pos hx_pos, abs_of_pos (by linarith)]
      exact hxy
    linarith
  exact strictAntiOn_mul_of_pos strictAntiOn_cNewLowerEnv hexp_anti
    (fun x hx ↦ cNewLowerEnv_pos (by simp only [Set.mem_Ici] at hx; linarith))
    (fun x _ ↦ Real.exp_pos _)

/-- The normalized upper envelope `x ↦ cNewUpperEnv x / x` is strictly decreasing on `[3, ∞)`. -/
theorem strictAntiOn_cNewUpperEnv_div :
    StrictAntiOn (fun x : ℝ ↦ cNewUpperEnv x / x) (Set.Ici (3 : ℝ)) := by
  have h := strictAntiOn_mul_of_pos strictAntiOn_cNewUpperEnv strictAntiOn_inv_Ici_three
    (fun x hx ↦ cNewUpperEnv_pos (by simp only [Set.mem_Ici] at hx; linarith))
    (fun x hx ↦ by simp only [Set.mem_Ici] at hx; positivity)
  refine h.congr fun x _ ↦ ?_
  dsimp only
  ring

/-- Strict decrease of `cNewLowerEnv` on natural numbers `3 ≤ R₁ < R₂`. -/
theorem cNewLowerEnv_strictAnti_nat {R₁ R₂ : ℕ} (hR : 3 ≤ R₁) (hlt : R₁ < R₂) :
    cNewLowerEnv R₂ < cNewLowerEnv R₁ := by
  have h1 : (3 : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR
  have h2 : (3 : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast (by omega : 3 ≤ R₂)
  exact strictAntiOn_cNewLowerEnv h1 h2 (Nat.cast_lt.mpr hlt)

/-- Strict decrease of `R ↦ cNewLowerEnv R / R` on natural numbers `3 ≤ R₁ < R₂`. -/
theorem cNewLowerEnv_div_strictAnti_nat {R₁ R₂ : ℕ} (hR : 3 ≤ R₁) (hlt : R₁ < R₂) :
    cNewLowerEnv R₂ / (R₂ : ℝ) < cNewLowerEnv R₁ / (R₁ : ℝ) := by
  have h1 : (3 : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR
  have h2 : (3 : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast (by omega : 3 ≤ R₂)
  exact strictAntiOn_cNewLowerEnv_div h1 h2 (Nat.cast_lt.mpr hlt)

/-- Strict decrease of `cNewUpperEnv` on natural numbers `3 ≤ R₁ < R₂`. -/
theorem cNewUpperEnv_strictAnti_nat {R₁ R₂ : ℕ} (hR : 3 ≤ R₁) (hlt : R₁ < R₂) :
    cNewUpperEnv R₂ < cNewUpperEnv R₁ := by
  have h1 : (3 : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR
  have h2 : (3 : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast (by omega : 3 ≤ R₂)
  exact strictAntiOn_cNewUpperEnv h1 h2 (Nat.cast_lt.mpr hlt)

/-- Strict decrease of `R ↦ cNewUpperEnv R / R` on natural numbers `3 ≤ R₁ < R₂`. -/
theorem cNewUpperEnv_div_strictAnti_nat {R₁ R₂ : ℕ} (hR : 3 ≤ R₁) (hlt : R₁ < R₂) :
    cNewUpperEnv R₂ / (R₂ : ℝ) < cNewUpperEnv R₁ / (R₁ : ℝ) := by
  have h1 : (3 : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR
  have h2 : (3 : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast (by omega : 3 ≤ R₂)
  exact strictAntiOn_cNewUpperEnv_div h1 h2 (Nat.cast_lt.mpr hlt)

/-- For `R ≥ 3`, `cNew R` is strictly enclosed between the strictly decreasing functions
`cNewLowerEnv` and `cNewUpperEnv`. -/
theorem cNew_enclosed_by_decreasing :
    StrictAntiOn cNewLowerEnv (Set.Ici (3 : ℝ)) ∧
      StrictAntiOn cNewUpperEnv (Set.Ici (3 : ℝ)) ∧
      ∀ R : ℕ, 3 ≤ R → cNewLowerEnv R < cNew R ∧ cNew R < cNewUpperEnv R :=
  ⟨strictAntiOn_cNewLowerEnv, strictAntiOn_cNewUpperEnv,
    fun _ hR ↦ (cNew_robbins_bounds hR).2⟩

/-- For `R ≥ 3`, `cNew R / R` is strictly enclosed between the strictly decreasing functions
`x ↦ cNewLowerEnv x / x` and `x ↦ cNewUpperEnv x / x`. -/
theorem cNew_div_enclosed_by_decreasing :
    StrictAntiOn (fun x : ℝ ↦ cNewLowerEnv x / x) (Set.Ici (3 : ℝ)) ∧
      StrictAntiOn (fun x : ℝ ↦ cNewUpperEnv x / x) (Set.Ici (3 : ℝ)) ∧
      ∀ R : ℕ, 3 ≤ R →
        cNewLowerEnv R / (R : ℝ) < cNew R / (R : ℝ) ∧
          cNew R / (R : ℝ) < cNewUpperEnv R / (R : ℝ) := by
  refine ⟨strictAntiOn_cNewLowerEnv_div, strictAntiOn_cNewUpperEnv_div, fun R hR ↦ ?_⟩
  have hb := (cNew_robbins_bounds hR).2
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨div_lt_div_of_pos_right hb.1 hR_pos, div_lt_div_of_pos_right hb.2 hR_pos⟩

/-! ### Single-block codimension comparison (`r = R + 1`) -/

/-- Smooth interpolation `(x^2 / (x - 1)) * ((x - 1) / x)^(1 / x)` of the single-block ratio
`cKnwSingle R / cNew R`. -/
noncomputable def singleCodimRatio (x : ℝ) : ℝ :=
  (x ^ 2 / (x - 1)) * ((x - 1) / x) ^ (1 / x)

/-- Definitional unfolding of `singleCodimRatio`. -/
theorem singleCodimRatio_def (x : ℝ) :
    singleCodimRatio x = (x ^ 2 / (x - 1)) * ((x - 1) / x) ^ (1 / x) := by
  rfl

/-- For every `R ≥ 2`, `cKnwSingle R / cNew R = singleCodimRatio R`. -/
theorem cKnwSingle_div_cNew_eq_singleCodimRatio {R : ℕ} (hR : 2 ≤ R) :
    cKnwSingle R / cNew R = singleCodimRatio R :=
  cKnwSingle_div_cNew hR

/-- Derivative formula for `singleCodimRatio` on `(1, ∞)`:
`d/dx ((x^2 / (x - 1)) * ((x - 1) / x)^(1 / x)) =
  (1 / (x - 1)) * ((x - 1) / x)^(1 / x) * (x - log ((x - 1) / x) - 1)`. -/
theorem hasDerivAt_singleCodimRatio {x : ℝ} (hx : 1 < x) :
    HasDerivAt singleCodimRatio
      ((1 / (x - 1)) * ((x - 1) / x) ^ (1 / x) * (x - Real.log ((x - 1) / x) - 1)) x := by
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  let L : ℝ → ℝ := fun y ↦
    2 * Real.log y - Real.log (y - 1) + (Real.log (y - 1) - Real.log y) / y
  have heq : (fun y ↦ Real.exp (L y)) =ᶠ[nhds x] singleCodimRatio := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    have hy1 : 1 < y := hy
    have hy_pos : 0 < y := by linarith
    have hy1_pos : 0 < y - 1 := by linarith
    dsimp only [L, singleCodimRatio]
    rw [Real.rpow_def_of_pos (by positivity), Real.log_div hy1_pos.ne' hy_pos.ne']
    have hfront : y ^ 2 / (y - 1) = Real.exp (2 * Real.log y - Real.log (y - 1)) := by
      rw [Real.exp_sub, Real.exp_log hy1_pos, mul_comm (2 : ℝ), Real.exp_mul,
        Real.exp_log hy_pos, Real.rpow_two]
    rw [hfront, ← Real.exp_add]
    congr 1
    ring
  have hL : HasDerivAt L ((x - Real.log ((x - 1) / x) - 1) / x ^ 2) x := by
    have hd1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.log y) (2 * x⁻¹) x :=
      (Real.hasDerivAt_log hx_pos.ne').const_mul 2
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.log (y - 1)) ((x - 1)⁻¹) x := by
      have hsub : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id' x).sub_const 1
      have h := HasDerivAt.comp x (Real.hasDerivAt_log hx1_pos.ne') hsub
      simpa only [Function.comp_def, mul_one] using h
    have hd3 :
        HasDerivAt (fun y : ℝ ↦ (Real.log (y - 1) - Real.log y) / y)
          ((((x - 1)⁻¹ - x⁻¹) * x - (Real.log (x - 1) - Real.log x) * 1) / x ^ 2) x :=
      (hd2.sub (Real.hasDerivAt_log hx_pos.ne')).div (hasDerivAt_id' x) hx_pos.ne'
    have hsum := (hd1.sub hd2).add hd3
    refine hsum.congr_deriv ?_
    rw [Real.log_div hx1_pos.ne' hx_pos.ne']
    field_simp [hx_pos.ne', hx1_pos.ne']
    ring
  have hexp :
      HasDerivAt (fun y ↦ Real.exp (L y))
        (Real.exp (L x) * ((x - Real.log ((x - 1) / x) - 1) / x ^ 2)) x :=
    hL.exp
  have hval : Real.exp (L x) = singleCodimRatio x := heq.self_of_nhds
  refine (hexp.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [hval, singleCodimRatio]
  field_simp [hx_pos.ne', hx1_pos.ne']

/-- For every `x > 1`, `deriv singleCodimRatio x > 0`. -/
theorem deriv_singleCodimRatio_pos {x : ℝ} (hx : 1 < x) :
    0 < deriv singleCodimRatio x := by
  rw [(hasDerivAt_singleCodimRatio hx).deriv]
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have hlog_neg : Real.log ((x - 1) / x) < 0 := by
    refine Real.log_neg (by positivity) ?_
    rw [div_lt_one hx_pos]
    linarith
  have hfactor3 : 0 < x - Real.log ((x - 1) / x) - 1 := by linarith
  positivity

/-- The single-block improvement ratio `singleCodimRatio` is strictly increasing on `[3, ∞)`. -/
theorem strictMonoOn_singleCodimRatio :
    StrictMonoOn singleCodimRatio (Set.Ici (3 : ℝ)) := by
  have hIoi : StrictMonoOn singleCodimRatio (Set.Ioi (1 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 1) ?_ ?_
    · intro x hx
      exact (hasDerivAt_singleCodimRatio hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact deriv_singleCodimRatio_pos hx
  refine hIoi.mono (fun x hx ↦ ?_)
  simp only [Set.mem_Ici] at hx
  simp only [Set.mem_Ioi]
  linarith

/-- Strict increase of `cKnwSingle R / cNew R` for natural numbers `3 ≤ R₁ < R₂`. -/
theorem cKnwSingle_div_cNew_strictMono_nat {R₁ R₂ : ℕ} (hR : 3 ≤ R₁) (hlt : R₁ < R₂) :
    cKnwSingle R₁ / cNew R₁ < cKnwSingle R₂ / cNew R₂ := by
  rw [cKnwSingle_div_cNew (by omega), cKnwSingle_div_cNew (by omega)]
  have h1 : (3 : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR
  have h2 : (3 : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast (by omega : 3 ≤ R₂)
  exact strictMonoOn_singleCodimRatio h1 h2 (Nat.cast_lt.mpr hlt)

/-- Strict increase of `cKnw R 1 / cNew R` for natural numbers `4 ≤ R₁ < R₂`. -/
theorem cKnw_div_cNew_single_strictMono_nat {R₁ R₂ : ℕ} (hR : 4 ≤ R₁) (hlt : R₁ < R₂) :
    cKnw R₁ 1 / cNew R₁ < cKnw R₂ 1 / cNew R₂ := by
  rw [cKnw_one_of_ne_three (by omega), cKnw_one_of_ne_three (by omega)]
  exact cKnwSingle_div_cNew_strictMono_nat (by omega) hlt

private lemma singleCodimRatio_eq_mul_exp {x : ℝ} (hx : 1 < x) :
    singleCodimRatio x = x * Real.exp (((x - 1) / x) * Real.log (1 + 1 / (x - 1))) := by
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have h1p : 1 + 1 / (x - 1) = x / (x - 1) := by
    field_simp [hx1_pos.ne']
    ring
  rw [h1p, singleCodimRatio, Real.rpow_def_of_pos (by positivity)]
  have hfront : x ^ 2 / (x - 1) = x * Real.exp (Real.log (x / (x - 1))) := by
    rw [Real.exp_log (by positivity)]
    field_simp [hx1_pos.ne']
  rw [hfront, mul_assoc, ← Real.exp_add]
  congr 2
  rw [Real.log_div hx1_pos.ne' hx_pos.ne', Real.log_div hx_pos.ne' hx1_pos.ne']
  field_simp [hx_pos.ne']
  ring

private lemma tendsto_singleCodimRatio_sub_real :
    Filter.Tendsto (fun x : ℝ ↦ singleCodimRatio x - x) Filter.atTop (nhds 1) := by
  let u : ℝ → ℝ := fun x ↦ ((x - 1) / x) * Real.log (1 + 1 / (x - 1))
  let t : ℝ → ℝ := fun x ↦ 1 / (x - 1)
  have ht_zero : Filter.Tendsto t Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun x : ℝ ↦ x - 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ (-1) Filter.tendsto_id
    simpa only [t, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsub
  have ht_nhdsWithin : Filter.Tendsto t Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_zero ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, t]
    have hx1 : 0 < x - 1 := by linarith
    positivity
  have hlog_slope :
      Filter.Tendsto (fun x : ℝ ↦ Real.log (1 + t x) / t x) Filter.atTop (nhds 1) := by
    have hd := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_log one_ne_zero)
    simp only [Real.log_one, sub_zero, inv_one, smul_eq_mul] at hd
    refine (hd.comp ht_nhdsWithin).congr fun x ↦ ?_
    dsimp only [Function.comp_def]
    ring
  have hu_zero : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ (x - 1) / x) Filter.atTop (nhds 1) := by
      have hinv0 : Filter.Tendsto (fun x : ℝ ↦ 1 / x) Filter.atTop (nhds 0) := by
        simpa only [one_div] using
          (tendsto_inv_atTop_zero : Filter.Tendsto (fun r : ℝ ↦ r⁻¹) Filter.atTop (nhds 0))
      have hinv : Filter.Tendsto (fun x : ℝ ↦ 1 - 1 / x) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hinv0
      rw [sub_zero] at hinv
      refine hinv.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']
    have h2 : Filter.Tendsto (fun x : ℝ ↦ Real.log (1 + t x)) Filter.atTop (nhds 0) := by
      have hc : ContinuousAt (fun z : ℝ ↦ Real.log (1 + z)) 0 :=
        (Real.continuousAt_log (by norm_num)).comp (continuous_const.add continuous_id).continuousAt
      have hcomp := hc.tendsto.comp ht_zero
      simpa only [Function.comp_def, add_zero, Real.log_one] using hcomp
    simpa [u, t] using h1.mul h2
  have hu_nhdsWithin : Filter.Tendsto u Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_zero ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, u]
    have hx_pos : 0 < x := by linarith
    have hx1_pos : 0 < x - 1 := by linarith
    have hlog_pos : 0 < Real.log (1 + 1 / (x - 1)) :=
      Real.log_pos (by linarith [one_div_pos.mpr hx1_pos])
    positivity
  have hexp_slope :
      Filter.Tendsto (fun x : ℝ ↦ (Real.exp (u x) - 1) / u x) Filter.atTop (nhds 1) := by
    have hd := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)
    simp only [Real.exp_zero, zero_add, smul_eq_mul] at hd
    refine (hd.comp hu_nhdsWithin).congr fun x ↦ ?_
    dsimp only [Function.comp_def]
    ring
  have hprod := hexp_slope.mul hlog_slope
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have hlog_pos : 0 < Real.log (1 + 1 / (x - 1)) :=
    Real.log_pos (by linarith [one_div_pos.mpr hx1_pos])
  have hu_pos : 0 < u x := by
    dsimp only [u]
    positivity
  rw [singleCodimRatio_eq_mul_exp hx]
  change ((Real.exp (u x) - 1) / u x) * (Real.log (1 + t x) / t x) = x * Real.exp (u x) - x
  have hxu : Real.log (1 + t x) / t x = x * u x := by
    dsimp only [u, t]
    field_simp [hx_pos.ne', hx1_pos.ne']
  rw [hxu]
  field_simp [hu_pos.ne']

/-- As `R → ∞`, `cKnwSingle R / cNew R - R` converges to `1`. -/
theorem tendsto_cKnwSingle_div_cNew_sub :
    Filter.Tendsto (fun R : ℕ ↦ cKnwSingle R / cNew R - (R : ℝ)) Filter.atTop (nhds 1) := by
  refine (tendsto_singleCodimRatio_sub_real.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with R hR
  dsimp only [Function.comp_def]
  rw [cKnwSingle_div_cNew_eq_singleCodimRatio hR]

/-- Asymptotic equivalence `cKnwSingle R / cNew R ~ R + 1` as `R → ∞`. -/
theorem cKnwSingle_div_cNew_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun R : ℕ ↦ cKnwSingle R / cNew R)
      (fun R : ℕ ↦ (R : ℝ) + 1) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hdiff :
      Filter.Tendsto (fun R : ℕ ↦ (cKnwSingle R / cNew R - (R : ℝ)) - 1)
        Filter.atTop (nhds 0) := by
    simpa using tendsto_cKnwSingle_div_cNew_sub.sub_const (1 : ℝ)
  have hinv : Filter.Tendsto (fun R : ℕ ↦ 1 / ((R : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have h := Filter.tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h
  have hsum :
      Filter.Tendsto
        (fun R : ℕ ↦ 1 + ((cKnwSingle R / cNew R - (R : ℝ)) - 1) * (1 / ((R : ℝ) + 1)))
        Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (hdiff.mul hinv)
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with R _
  change 1 + ((cKnwSingle R / cNew R - (R : ℝ)) - 1) * (1 / ((R : ℝ) + 1)) =
    (cKnwSingle R / cNew R) / ((R : ℝ) + 1)
  have hR1_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  field_simp [hR1_pos.ne']
  ring

/-- Asymptotic equivalence `cKnw R 1 / cNew R ~ R + 1` as `R → ∞`. -/
theorem cKnw_div_cNew_single_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun R : ℕ ↦ cKnw R 1 / cNew R)
      (fun R : ℕ ↦ (R : ℝ) + 1) := by
  refine cKnwSingle_div_cNew_isEquivalent.congr_left ?_
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with R (hR : 4 ≤ R)
  rw [cKnw_one_of_ne_three (by omega)]

/-- For every `R ≥ 3`, the known single-block constant `cKnwSingle R` strictly exceeds the
repaired Construction B constant `(R : ℝ) * cNew R`. -/
theorem one_lt_cKnwSingle_div_mul_cNew {R : ℕ} (hR : 3 ≤ R) :
    1 < cKnwSingle R / ((R : ℝ) * cNew R) := by
  have hx1 : (1 : ℝ) < (R : ℝ) := by
    have : 2 ≤ R := by omega
    have h2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast this
    linarith
  have hx_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have hx1_pos : (0 : ℝ) < (R : ℝ) - 1 := by linarith
  have hdiv :
      cKnwSingle R / ((R : ℝ) * cNew R) = (cKnwSingle R / cNew R) / (R : ℝ) := by
    rw [div_div, mul_comm]
  rw [hdiv, cKnwSingle_div_cNew_eq_singleCodimRatio (by omega), singleCodimRatio_eq_mul_exp hx1,
    mul_div_cancel_left₀ _ hx_pos.ne', Real.one_lt_exp_iff]
  have hlog_pos : 0 < Real.log (1 + 1 / ((R : ℝ) - 1)) :=
    Real.log_pos (by linarith [one_div_pos.mpr hx1_pos])
  positivity

/-- As `R → ∞`, the ratio `cKnwSingle R / ((R : ℝ) * cNew R)` converges to `1`. -/
theorem tendsto_cKnwSingle_div_mul_cNew :
    Filter.Tendsto (fun R : ℕ ↦ cKnwSingle R / ((R : ℝ) * cNew R)) Filter.atTop (nhds 1) := by
  have hdiff := tendsto_cKnwSingle_div_cNew_sub
  have hinv : Filter.Tendsto (fun R : ℕ ↦ 1 / (R : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim :
      Filter.Tendsto
        (fun R : ℕ ↦ 1 + (cKnwSingle R / cNew R - (R : ℝ)) * (1 / (R : ℝ)))
        Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (hdiff.mul hinv)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with R (hR : 1 ≤ R)
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hR_ne]
  ring

/-! ### Multi-block codimension comparison (`r = t * R + 1`, `t ≥ 2`) -/

private lemma strictMonoOn_const_mul_div_of_strictAntiOn_div {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : StrictAntiOn (fun x : ℝ ↦ f x / x) (Set.Ici (3 : ℝ)))
    (hf_pos : ∀ x : ℝ, 0 < x → 0 < f x) :
    StrictMonoOn (fun x : ℝ ↦ c * x / f x) (Set.Ici (3 : ℝ)) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hx
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hy
  have hanti := hf hx hy hxy
  have hgy_pos : 0 < f y / y := div_pos (hf_pos y hy_pos) hy_pos
  have hmul := mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt hgy_pos hanti) hc
  have heq : ∀ z : ℝ, 0 < z → c * (1 / (f z / z)) = c * z / f z := by
    intro z hz
    have hpos := hf_pos z hz
    field_simp [hz.ne', hpos.ne']
  rwa [heq x hx_pos, heq y hy_pos] at hmul

/-- Strict increase of the lower envelope `x ↦ (343 / 100) * x / cNewUpperEnv x` on `[3, ∞)`. -/
theorem strictMonoOn_multiCodimLowerEnv :
    StrictMonoOn (fun x : ℝ ↦ (343 / 100 : ℝ) * x / cNewUpperEnv x) (Set.Ici (3 : ℝ)) :=
  strictMonoOn_const_mul_div_of_strictAntiOn_div (by norm_num) strictAntiOn_cNewUpperEnv_div
    (fun _ hx ↦ cNewUpperEnv_pos hx)

/-- Strict increase of the upper envelope `x ↦ (343 / 100) * x / cNewLowerEnv x` on `[3, ∞)`. -/
theorem strictMonoOn_multiCodimUpperEnv :
    StrictMonoOn (fun x : ℝ ↦ (343 / 100 : ℝ) * x / cNewLowerEnv x) (Set.Ici (3 : ℝ)) :=
  strictMonoOn_const_mul_div_of_strictAntiOn_div (by norm_num) strictAntiOn_cNewLowerEnv_div
    (fun _ hx ↦ cNewLowerEnv_pos hx)

/-- Strict increase of `R ↦ (343 / 100) * R / cNewUpperEnv R` for natural numbers `3 ≤ R₁ < R₂`. -/
theorem multiCodimLowerEnv_strictMono_nat {R₁ R₂ : ℕ} (hR : 3 ≤ R₁) (hlt : R₁ < R₂) :
    (343 / 100 : ℝ) * (R₁ : ℝ) / cNewUpperEnv R₁ <
      (343 / 100 : ℝ) * (R₂ : ℝ) / cNewUpperEnv R₂ := by
  have h1 : (3 : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR
  have h2 : (3 : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast (by omega : 3 ≤ R₂)
  exact strictMonoOn_multiCodimLowerEnv h1 h2 (Nat.cast_lt.mpr hlt)

/-- Strict increase of `R ↦ (343 / 100) * R / cNewLowerEnv R` for natural numbers `3 ≤ R₁ < R₂`. -/
theorem multiCodimUpperEnv_strictMono_nat {R₁ R₂ : ℕ} (hR : 3 ≤ R₁) (hlt : R₁ < R₂) :
    (343 / 100 : ℝ) * (R₁ : ℝ) / cNewLowerEnv R₁ <
      (343 / 100 : ℝ) * (R₂ : ℝ) / cNewLowerEnv R₂ := by
  have h1 : (3 : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR
  have h2 : (3 : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast (by omega : 3 ≤ R₂)
  exact strictMonoOn_multiCodimUpperEnv h1 h2 (Nat.cast_lt.mpr hlt)

/-- For every `R ≥ 3`, `(343 / 100) * R / cNew R` is strictly enclosed between the strictly
increasing envelopes `(343 / 100) * R / cNewUpperEnv R` and `(343 / 100) * R / cNewLowerEnv R`. -/
theorem multiCodimRatio_robbins_bounds {R : ℕ} (hR : 3 ≤ R) :
    (343 / 100 : ℝ) * (R : ℝ) / cNewUpperEnv R < (343 / 100 : ℝ) * (R : ℝ) / cNew R ∧
      (343 / 100 : ℝ) * (R : ℝ) / cNew R < (343 / 100 : ℝ) * (R : ℝ) / cNewLowerEnv R := by
  have hb := (cNew_robbins_bounds hR).2
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum_pos : (0 : ℝ) < (343 / 100 : ℝ) * (R : ℝ) := by positivity
  exact ⟨div_lt_div_of_pos_left hnum_pos (cNew_pos (by omega)) hb.2,
    div_lt_div_of_pos_left hnum_pos (cNewLowerEnv_pos hR_pos) hb.1⟩

/-- For `R ≥ 4` and `t ≥ 2`, `cKnw R t / cNew R` is strictly enclosed between
`(343 / 100) * R / cNewUpperEnv R` and `(343 / 100) * R / cNewLowerEnv R`. -/
theorem cKnw_div_cNew_multi_robbins_bounds {R t : ℕ} (hR : 4 ≤ R) (ht : 2 ≤ t) :
    (343 / 100 : ℝ) * (R : ℝ) / cNewUpperEnv R < cKnw R t / cNew R ∧
      cKnw R t / cNew R < (343 / 100 : ℝ) * (R : ℝ) / cNewLowerEnv R := by
  rw [cKnw_div_cNew_multi hR ht]
  exact multiCodimRatio_robbins_bounds (by omega)

/-- Asymptotic equivalence `(343 / 100) * R / cNew R ~ (343 / 100) * e * R` as `R → ∞`. -/
theorem multiCodimRatio_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun R : ℕ ↦ (343 / 100 : ℝ) * (R : ℝ) / cNew R)
      (fun R : ℕ ↦ (343 / 100 : ℝ) * Real.exp 1 * (R : ℝ)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hprod :
      Filter.Tendsto (fun R : ℕ ↦ Real.exp 1 * cNew R) Filter.atTop (nhds 1) := by
    have hmul := tendsto_cNew.const_mul (Real.exp 1)
    have h1 : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add]
      norm_num
    rwa [h1] at hmul
  have hinv : Filter.Tendsto (fun R : ℕ ↦ 1 / (Real.exp 1 * cNew R)) Filter.atTop (nhds 1) := by
    simpa only [one_div, inv_one] using hprod.inv₀ one_ne_zero
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with R hR
  change 1 / (Real.exp 1 * cNew R) =
    ((343 / 100 : ℝ) * (R : ℝ) / cNew R) / ((343 / 100 : ℝ) * Real.exp 1 * (R : ℝ))
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_ne : cNew R ≠ 0 := (cNew_pos hR).ne'
  have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  field_simp [hR_ne, hc_ne, he_ne]

/-- For `t ≥ 2`, `cKnw R t / cNew R ~ (343 / 100) * e * R` as `R → ∞`. -/
theorem cKnw_div_cNew_multi_isEquivalent {t : ℕ} (ht : 2 ≤ t) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun R : ℕ ↦ cKnw R t / cNew R)
      (fun R : ℕ ↦ (343 / 100 : ℝ) * Real.exp 1 * (R : ℝ)) := by
  refine multiCodimRatio_isEquivalent.congr_left ?_
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with R hR
  exact (cKnw_div_cNew_multi hR ht).symm

/-- For the repaired Construction B constant `(R : ℝ) * cNew R`, the multi-block ratio
`((343 / 100) * R) / (R * cNew R)` converges to `(343 / 100) * e` as `R → ∞`. -/
theorem tendsto_multiCodim_div_mul_cNew :
    Filter.Tendsto
      (fun R : ℕ ↦ ((343 / 100 : ℝ) * (R : ℝ)) / ((R : ℝ) * cNew R))
      Filter.atTop
      (nhds ((343 / 100 : ℝ) * Real.exp 1)) := by
  have hlim :
      Filter.Tendsto (fun R : ℕ ↦ (343 / 100 : ℝ) / cNew R) Filter.atTop
        (nhds ((343 / 100 : ℝ) / Real.exp (-1))) :=
    tendsto_const_nhds.div tendsto_cNew (Real.exp_pos (-1)).ne'
  have hval : (343 / 100 : ℝ) / Real.exp (-1) = (343 / 100 : ℝ) * Real.exp 1 := by
    rw [Real.exp_neg, div_inv_eq_mul]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with R hR
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_ne : cNew R ≠ 0 := (cNew_pos hR).ne'
  field_simp [hR_ne, hc_ne]

end Papers.arxiv_2310_02715
