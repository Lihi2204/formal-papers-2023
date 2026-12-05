module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Zargar, "The union-closed sets
   conjecture for non-uniform distributions", arXiv:2305.19338,
   https://arxiv.org/abs/2305.19338v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2305_19338.Functionals
public import Papers.arxiv_2305_19338.TypeI

import Papers.arxiv_2305_19338.TypeIIIKernel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Sharp Repairs for Source Discrepancies

This module formalizes explicit counterexamples and repaired bounds for two errata in
`arXiv:2305.19338v1` under standard Lean axioms:

1. Section 4: the claimed closed form for `2 ∫_0^1 (2 - x) log(2 φ - (2 - x) φ^2) dx` and the
   resulting second-derivative upper bound on `φ ↦ F_{k,m}(δ_φ)` both fail at `(5, 1, 1/4)`. We
   prove the false integral identity fails, establish the exact integral identity on `(0, 1/2)`,
   and verify `sec4ClaimedSecondDerivUB 5 (1 / 4) < deriv (deriv (typeIDiracSlice 5 1)) (1 / 4)`.
2. Section 6: the claimed `k`-derivative lower bound `sec6ClaimedLowerBound k x φ` is negative
   at `(k, x, φ) = (6, 4/9, 11/24)` despite the paper's claim for `k ≥ 6`, and becomes
   nonnegative on `0 < x ≤ φ < 1/2` once `k ≥ 9`.

## Main declarations

* `Papers.arxiv_2305_19338.sec4ClaimedIntegralRHS`,
  `Papers.arxiv_2305_19338.sec4ClaimedSecondDerivUB`,
  `Papers.arxiv_2305_19338.typeIDiracSlice`,
  `Papers.arxiv_2305_19338.sec6ClaimedLowerBound`.
* `Papers.arxiv_2305_19338.erratum_sec4_integral_false`,
  `Papers.arxiv_2305_19338.repair_sec4_integral_eq`,
  `Papers.arxiv_2305_19338.erratum_sec4_secondDeriv_ub_false`.
* `Papers.arxiv_2305_19338.erratum_sec6_lowerBound_false`,
  `Papers.arxiv_2305_19338.repair_sec6_lowerBound_nonneg`.

## Source correspondence

* Section 4 (`arXiv:2305.19338v1`, lines 668–670): integral evaluation and second-derivative bound.
* Section 6 (`arXiv:2305.19338v1`, lines 862–865): `k`-derivative lower bound on Type III slices.

## Formalization Notes

* Section 4 (`arXiv:2305.19338v1`, lines 668–670) mis-evaluates
  `2 ∫_0^1 (2 - x) log(2 φ - (2 - x) φ^2) dx`
  and produces an invalid upper bound on `d^2/dφ^2 F_{k,m}(δ_φ)` at `(5, 1, 1/4)`.
* Section 6 (`arXiv:2305.19338v1`, lines 862–865) claims `0 ≤ sec6ClaimedLowerBound k x φ` for
  `k ≥ 6`, which fails at `(6, 4/9, 11/24)` and holds for `k ≥ 9`.
-/

public section

namespace Papers.arxiv_2305_19338

section Definitions

/-- Claimed closed form for `2 ∫_0^1 (2 - x) log(2 φ - (2 - x) φ^2) dx` in Section 4 of
`arXiv:2305.19338v1`. -/
@[expose] noncomputable def sec4ClaimedIntegralRHS (φ : ℝ) : ℝ :=
  -((8 * (1 - φ ^ 2) * Real.log (2 * (1 - φ)) + 2 * (4 - φ ^ 2) * Real.log (2 - φ) +
      φ * (3 * φ - 6 * φ * Real.log φ + 4)) / (4 * φ ^ 2))

theorem sec4ClaimedIntegralRHS_def :
    sec4ClaimedIntegralRHS = fun φ ↦
      -((8 * (1 - φ ^ 2) * Real.log (2 * (1 - φ)) + 2 * (4 - φ ^ 2) * Real.log (2 - φ) +
          φ * (3 * φ - 6 * φ * Real.log φ + 4)) / (4 * φ ^ 2)) := rfl

theorem sec4ClaimedIntegralRHS_apply (φ : ℝ) :
    sec4ClaimedIntegralRHS φ =
      -((8 * (1 - φ ^ 2) * Real.log (2 * (1 - φ)) + 2 * (4 - φ ^ 2) * Real.log (2 - φ) +
          φ * (3 * φ - 6 * φ * Real.log φ + 4)) / (4 * φ ^ 2)) := rfl

/-- Claimed upper bound on `d^2/dφ^2 F_{k,m}(δ_φ)` in Section 4 of `arXiv:2305.19338v1`. -/
@[expose] noncomputable def sec4ClaimedSecondDerivUB (k : ℕ) (φ : ℝ) : ℝ :=
  1 / (1 - φ) + 1 / φ - 4 * Real.log (1 - φ) - 6 -
    2 / (k : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) -
    2 / (k : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) *
      Real.log (2 * φ / k + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * φ ^ 2 / (k : ℝ) ^ 2) -
    (2 / (k : ℝ) + 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * φ / (k : ℝ) ^ 2) ^ 2 /
      (2 * φ / k + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * φ ^ 2 / (k : ℝ) ^ 2) +
    (1 - Real.log k) * (3 * (k : ℝ) ^ 2 - k - 2) / (k : ℝ) ^ 2 +
    sec4ClaimedIntegralRHS φ -
    2 / (k : ℝ) * (1 + 1 / (k : ℝ)) * Real.log (2 * φ - φ ^ 2 - φ ^ 2 / k) +
    Real.log k

theorem sec4ClaimedSecondDerivUB_def :
    sec4ClaimedSecondDerivUB = fun (k : ℕ) (φ : ℝ) ↦
      1 / (1 - φ) + 1 / φ - 4 * Real.log (1 - φ) - 6 -
        2 / (k : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) -
        2 / (k : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) *
          Real.log (2 * φ / k + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * φ ^ 2 / (k : ℝ) ^ 2) -
        (2 / (k : ℝ) + 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * φ / (k : ℝ) ^ 2) ^ 2 /
          (2 * φ / k + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * φ ^ 2 / (k : ℝ) ^ 2) +
        (1 - Real.log k) * (3 * (k : ℝ) ^ 2 - k - 2) / (k : ℝ) ^ 2 +
        sec4ClaimedIntegralRHS φ -
        2 / (k : ℝ) * (1 + 1 / (k : ℝ)) * Real.log (2 * φ - φ ^ 2 - φ ^ 2 / k) +
        Real.log k := rfl

theorem sec4ClaimedSecondDerivUB_apply (k : ℕ) (φ : ℝ) :
    sec4ClaimedSecondDerivUB k φ =
      1 / (1 - φ) + 1 / φ - 4 * Real.log (1 - φ) - 6 -
        2 / (k : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) -
        2 / (k : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) *
          Real.log (2 * φ / k + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * φ ^ 2 / (k : ℝ) ^ 2) -
        (2 / (k : ℝ) + 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * φ / (k : ℝ) ^ 2) ^ 2 /
          (2 * φ / k + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * φ ^ 2 / (k : ℝ) ^ 2) +
        (1 - Real.log k) * (3 * (k : ℝ) ^ 2 - k - 2) / (k : ℝ) ^ 2 +
        sec4ClaimedIntegralRHS φ -
        2 / (k : ℝ) * (1 + 1 / (k : ℝ)) * Real.log (2 * φ - φ ^ 2 - φ ^ 2 / k) +
        Real.log k := rfl

/-- Totalized Dirac slice `φ ↦ F_{k,m}(δ_φ)` on `[0, 1]` (zero outside `[0, 1]`). -/
@[expose] noncomputable def typeIDiracSlice (k m : ℕ) (φ : ℝ) : ℝ :=
  if hφ : φ ∈ Set.Icc (0 : ℝ) 1 then F_km k m (diracProb φ hφ) else 0

theorem typeIDiracSlice_def :
    typeIDiracSlice = fun k m φ ↦
      if hφ : φ ∈ Set.Icc (0 : ℝ) 1 then F_km k m (diracProb φ hφ) else 0 := rfl

theorem typeIDiracSlice_apply (k m : ℕ) (φ : ℝ) :
    typeIDiracSlice k m φ =
      if hφ : φ ∈ Set.Icc (0 : ℝ) 1 then F_km k m (diracProb φ hφ) else 0 := rfl

/-- Claimed lower bound on `∂_k (k^3 ∂_k B(k; x, φ))` in Section 6 of `arXiv:2305.19338v1`. -/
@[expose] noncomputable def sec6ClaimedLowerBound (k : ℕ) (x φ : ℝ) : ℝ :=
  -((1 - φ) / (1 - x)) ^ 2 *
    ((x / 2) * (x - (4 - x) * Real.log (x * (4 - x) / 2)) + 3 * x ^ 2 / k +
      x ^ 2 * Real.log x / 2 - x * ((x - 2) * Real.log (x * ((2 - x) * k - x) / k)))

theorem sec6ClaimedLowerBound_def :
    sec6ClaimedLowerBound = fun (k : ℕ) (x φ : ℝ) ↦
      -((1 - φ) / (1 - x)) ^ 2 *
        ((x / 2) * (x - (4 - x) * Real.log (x * (4 - x) / 2)) + 3 * x ^ 2 / k +
          x ^ 2 * Real.log x / 2 - x * ((x - 2) * Real.log (x * ((2 - x) * k - x) / k))) := rfl

theorem sec6ClaimedLowerBound_apply (k : ℕ) (x φ : ℝ) :
    sec6ClaimedLowerBound k x φ =
      -((1 - φ) / (1 - x)) ^ 2 *
        ((x / 2) * (x - (4 - x) * Real.log (x * (4 - x) / 2)) + 3 * x ^ 2 / k +
          x ^ 2 * Real.log x / 2 - x * ((x - 2) * Real.log (x * ((2 - x) * k - x) / k))) := rfl

end Definitions

section Section4Errata

private lemma sec4ClaimedIntegralRHS_quarter_lt :
    sec4ClaimedIntegralRHS (1 / 4) < -25 := by
  rw [sec4ClaimedIntegralRHS_apply]
  have hlog32 : Real.log (2 * (1 - (1 / 4 : ℝ))) = Real.log 3 - Real.log 2 := by
    rw [show 2 * (1 - (1 / 4 : ℝ)) = 3 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  have hlog74 : 3 * Real.log 2 - Real.log 5 ≤ Real.log (2 - (1 / 4 : ℝ)) := by
    have h85 : Real.log (8 / 5 : ℝ) = 3 * Real.log 2 - Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    rw [← h85]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlog14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_four_eq]; ring
  rw [hlog32, hlog14]
  norm_num
  linarith [hlog74, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9,
    Real.log_five_lt_d9]

/-- Section 4 of `arXiv:2305.19338v1` (line 669) mis-evaluates the Riemann-integral upper bound
at `φ = 1/4`. -/
theorem erratum_sec4_integral_false :
    2 * (∫ x in (0 : ℝ)..1, (2 - x) * Real.log (2 * (1 / 4 : ℝ) - (2 - x) * (1 / 4 : ℝ) ^ 2)) ≠
      sec4ClaimedIntegralRHS (1 / 4) := by
  have hlow_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (2 - x) * Real.log (3 / 8 : ℝ) ≤
        (2 - x) * Real.log (2 * (1 / 4 : ℝ) - (2 - x) * (1 / 4 : ℝ) ^ 2) := by
    intro x hx
    have h2x : 0 ≤ 2 - x := by linarith [hx.2]
    have harg : (3 / 8 : ℝ) ≤ 2 * (1 / 4 : ℝ) - (2 - x) * (1 / 4 : ℝ) ^ 2 := by linarith [hx.1]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) harg) h2x
  have hf_int : IntervalIntegrable (fun x : ℝ ↦ (2 - x) * Real.log (3 / 8 : ℝ))
      MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hg_cont : ContinuousOn
      (fun x : ℝ ↦ (2 - x) * Real.log (2 * (1 / 4 : ℝ) - (2 - x) * (1 / 4 : ℝ) ^ 2))
      (Set.Icc (0 : ℝ) 1) := by
    refine (continuous_const.sub continuous_id).continuousOn.mul ?_
    refine (continuous_const.sub ((continuous_const.sub continuous_id).mul
      continuous_const)).continuousOn.log fun x hx ↦ ?_
    dsimp; linarith [hx.1]
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    hf_int (hg_cont.intervalIntegrable_of_Icc zero_le_one) hlow_pt
  have hlin : ∫ x in (0 : ℝ)..1, (2 - x) = (3 / 2 : ℝ) := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ 2 * t - t ^ 2 / 2) (2 - x) x := by
      intro x _
      have h1 := (hasDerivAt_id' x).const_mul (2 : ℝ)
      have h2 := ((hasDerivAt_pow 2 x).div_const 2)
      refine (h1.sub h2).congr_deriv ?_; ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ 2 - t) MeasureTheory.volume 0 1 :=
      (continuous_const.sub continuous_id).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  have hleft : 3 * Real.log (3 / 8 : ℝ) ≤ 2 * (∫ x in (0 : ℝ)..1,
      (2 - x) * Real.log (2 * (1 / 4 : ℝ) - (2 - x) * (1 / 4 : ℝ) ^ 2)) := by
    have hmul : ∫ x in (0 : ℝ)..1,
        (2 - x) * Real.log (3 / 8 : ℝ) = (3 / 2) * Real.log (3 / 8 : ℝ) := by
      rw [intervalIntegral.integral_mul_const, hlin]
    linarith
  have hlog38 : Real.log (3 / 8 : ℝ) = Real.log 3 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hgt : -25 < 2 * (∫ x in (0 : ℝ)..1,
      (2 - x) * Real.log (2 * (1 / 4 : ℝ) - (2 - x) * (1 / 4 : ℝ) ^ 2)) := by
    rw [hlog38] at hleft
    linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]
  exact ne_of_gt (lt_trans sec4ClaimedIntegralRHS_quarter_lt hgt)

/-- Sharp repair for the Section 4 integral on `0 < φ < 1/2`. -/
theorem repair_sec4_integral_eq {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) :
    2 * (∫ x in (0 : ℝ)..1, (2 - x) * Real.log (2 * φ - (2 - x) * φ ^ 2)) =
      (2 * (4 - φ ^ 2) * Real.log (φ * (2 - φ)) -
        8 * (1 - φ ^ 2) * Real.log (2 * φ * (1 - φ)) - φ * (3 * φ + 4)) / (2 * φ ^ 2) := by
  let u : ℝ → ℝ := fun x ↦ 2 * φ - (2 - x) * φ ^ 2
  let G : ℝ → ℝ := fun x ↦
    (2 / φ ^ 4) *
      (2 * φ * (u x * Real.log (u x) - u x) - (u x) ^ 2 * Real.log (u x) / 2 + (u x) ^ 2 / 4)
  have hu_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < u x := by
    intro x hx
    have h1φ : 0 < 1 - φ := by linarith
    have hle : (2 - x) * φ ^ 2 ≤ 2 * φ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hx.1]) (sq_nonneg φ)
    have hlb : 0 < 2 * φ * (1 - φ) := by positivity
    dsimp [u]; linarith
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G (2 * (2 - x) * Real.log (u x)) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hux := hu_pos x hx
    have hu : HasDerivAt u (φ ^ 2) x := by
      refine ((((hasDerivAt_id' x).const_sub (2 : ℝ)).mul_const (φ ^ 2)).const_sub
        (2 * φ)).congr_deriv ?_
      ring
    have hlog : HasDerivAt (fun t ↦ Real.log (u t)) (φ ^ 2 / u x) x := hu.log hux.ne'
    have h1 : HasDerivAt (fun t ↦ u t * Real.log (u t) - u t) (φ ^ 2 * Real.log (u x)) x := by
      refine ((hu.mul hlog).sub hu).congr_deriv ?_
      field_simp [hux.ne']; ring
    have hu2 : HasDerivAt (fun t ↦ (u t) ^ 2) (2 * u x * φ ^ 2) x := by
      refine ((hasDerivAt_pow 2 (u x)).comp x hu).congr_deriv ?_; ring
    have h2 : HasDerivAt (fun t ↦ (u t) ^ 2 * Real.log (u t) / 2)
        ((2 * u x * φ ^ 2 * Real.log (u x) + (u x) ^ 2 * (φ ^ 2 / u x)) / 2) x :=
      (hu2.mul hlog).div_const 2
    have h3 : HasDerivAt (fun t ↦ (u t) ^ 2 / 4) (2 * u x * φ ^ 2 / 4) x := hu2.div_const 4
    have htot := (((h1.const_mul (2 * φ)).sub h2).add h3).const_mul (2 / φ ^ 4)
    refine htot.congr_deriv ?_
    field_simp [hux.ne', hφ0.ne']
    dsimp [u]
    ring
  have hcont : ContinuousOn (fun x ↦ 2 * (2 - x) * Real.log (u x)) (Set.Icc (0 : ℝ) 1) := by
    refine ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn).mul ?_
    refine (continuous_const.sub ((continuous_const.sub continuous_id).mul
      continuous_const)).continuousOn.log fun x hx ↦ (hu_pos x hx).ne'
  rw [← intervalIntegral.integral_const_mul]
  have heq_mul : (∫ x in (0 : ℝ)..1, 2 * ((2 - x) * Real.log (u x))) =
      ∫ x in (0 : ℝ)..1, 2 * (2 - x) * Real.log (u x) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_; ring
  rw [heq_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc zero_le_one)]
  have hu1 : u 1 = φ * (2 - φ) := by dsimp [u]; ring
  have hu0 : u 0 = 2 * φ * (1 - φ) := by dsimp [u]; ring
  dsimp [G]
  rw [hu1, hu0]
  field_simp [hφ0.ne']
  ring

private noncomputable def typeIA5 (φ : ℝ) : ℝ :=
  2 * φ / 5 + ((5 : ℝ) * ((5 : ℝ) - 1) / 2 - 1) * φ ^ 2 / (5 : ℝ) ^ 2

private noncomputable def typeIA5' (φ : ℝ) : ℝ :=
  2 / 5 + 2 * ((5 : ℝ) * ((5 : ℝ) - 1) / 2 - 1) * φ / (5 : ℝ) ^ 2

private noncomputable def typeIB5 (j : ℕ) (φ : ℝ) : ℝ :=
  2 * φ / 5 - (2 * (5 : ℝ) - (j : ℝ) + 1) * φ ^ 2 / (5 : ℝ) ^ 2

private noncomputable def typeIB5' (j : ℕ) (φ : ℝ) : ℝ :=
  2 / 5 - 2 * (2 * (5 : ℝ) - (j : ℝ) + 1) * φ / (5 : ℝ) ^ 2

private noncomputable def typeIVal51 (φ : ℝ) : ℝ :=
  Real.negMulLog ((1 - φ) ^ 2) + Real.negMulLog (typeIA5 φ) +
    (∑ j ∈ Finset.Ico 1 5, Real.negMulLog (typeIB5 j φ)) -
    Real.negMulLog φ - Real.negMulLog (1 - φ) - φ * Real.log 5 - φ * (1 - φ) * Real.log 1

private noncomputable def typeIVal51Deriv (φ : ℝ) : ℝ :=
  (-Real.log ((1 - φ) ^ 2) - 1) * (-2 * (1 - φ)) +
    (-Real.log (typeIA5 φ) - 1) * typeIA5' φ +
    (∑ j ∈ Finset.Ico 1 5, (-Real.log (typeIB5 j φ) - 1) * typeIB5' j φ) -
    (-Real.log φ - 1) - (-Real.log (1 - φ) - 1) * (-1) - Real.log 5

private noncomputable def typeIVal51Deriv2 (φ : ℝ) : ℝ :=
  (-(-2 * (1 - φ)) ^ 2 / (1 - φ) ^ 2 + (-Real.log ((1 - φ) ^ 2) - 1) * 2) +
    (-(typeIA5' φ) ^ 2 / typeIA5 φ +
      (-Real.log (typeIA5 φ) - 1) * (2 * ((5 : ℝ) * ((5 : ℝ) - 1) / 2 - 1) / (5 : ℝ) ^ 2)) +
    (∑ j ∈ Finset.Ico 1 5,
      (-(typeIB5' j φ) ^ 2 / typeIB5 j φ +
        (-Real.log (typeIB5 j φ) - 1) * (-2 * (2 * (5 : ℝ) - (j : ℝ) + 1) / (5 : ℝ) ^ 2))) +
    1 / φ + 1 / (1 - φ)

private lemma typeIA5_pos {φ : ℝ} (hφ0 : 0 < φ) : 0 < typeIA5 φ := by
  rw [typeIA5]; positivity

private lemma typeIB5_pos {j : ℕ} (hj1 : 1 ≤ j) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) : 0 < typeIB5 j φ := by
  have hj_real : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hcoeff : 2 * (5 : ℝ) - (j : ℝ) + 1 ≤ 10 := by linarith
  have hfac : typeIB5 j φ = (φ / 5) * (2 - (2 * (5 : ℝ) - (j : ℝ) + 1) * φ / 5) := by
    rw [typeIB5]; field_simp
  have hsub : 1 < 2 - (2 * (5 : ℝ) - (j : ℝ) + 1) * φ / 5 := by
    have : (2 * (5 : ℝ) - (j : ℝ) + 1) * φ / 5 ≤ 10 * φ / 5 := by gcongr
    linarith
  rw [hfac]; positivity

private lemma hasDerivAt_typeIVal51 {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) :
    HasDerivAt typeIVal51 (typeIVal51Deriv φ) φ := by
  have h1φ : 0 < 1 - φ := by linarith
  have hu1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2 * (1 - φ)) φ := by
    refine ((hasDerivAt_pow 2 (1 - φ)).comp φ ((hasDerivAt_id' φ).const_sub 1)).congr_deriv ?_
    ring
  have hd1 := (Real.hasDerivAt_negMulLog (pow_ne_zero 2 h1φ.ne')).comp φ hu1
  have huA : HasDerivAt typeIA5 (typeIA5' φ) φ := by
    unfold typeIA5 typeIA5'
    have h1 := ((hasDerivAt_id' φ).const_mul 2).div_const (5 : ℝ)
    have h2 := ((hasDerivAt_pow 2 φ).const_mul ((5 : ℝ) * ((5 : ℝ) - 1) / 2 - 1)).div_const
      ((5 : ℝ) ^ 2)
    refine (h1.add h2).congr_deriv ?_; ring
  have hd2 := (Real.hasDerivAt_negMulLog (typeIA5_pos hφ0).ne').comp φ huA
  have hd3 : HasDerivAt (fun t ↦ ∑ j ∈ Finset.Ico 1 5, Real.negMulLog (typeIB5 j t))
      (∑ j ∈ Finset.Ico 1 5, (-Real.log (typeIB5 j φ) - 1) * typeIB5' j φ) φ := by
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have huB : HasDerivAt (typeIB5 j) (typeIB5' j φ) φ := by
      unfold typeIB5 typeIB5'
      have h1 := ((hasDerivAt_id' φ).const_mul 2).div_const (5 : ℝ)
      have h2 := ((hasDerivAt_pow 2 φ).const_mul (2 * (5 : ℝ) - (j : ℝ) + 1)).div_const
        ((5 : ℝ) ^ 2)
      refine (h1.sub h2).congr_deriv ?_; ring
    exact (Real.hasDerivAt_negMulLog (typeIB5_pos hj.1 hφ0 hφ1).ne').comp φ huB
  have hd4 := Real.hasDerivAt_negMulLog hφ0.ne'
  have hd5 := (Real.hasDerivAt_negMulLog h1φ.ne').comp φ ((hasDerivAt_id' φ).const_sub 1)
  have hd6 : HasDerivAt (fun t : ℝ ↦ t * Real.log 5) (Real.log 5) φ := by
    simpa using (hasDerivAt_id' φ).mul_const (Real.log 5)
  have hd7 : HasDerivAt (fun t : ℝ ↦ t * (1 - t) * Real.log 1) 0 φ := by
    simpa [Real.log_one] using hasDerivAt_const φ (0 : ℝ)
  have htot := (((((hd1.add hd2).add hd3).sub hd4).sub hd5).sub hd6).sub hd7
  refine htot.congr_deriv ?_
  simp [typeIVal51Deriv]

private lemma hasDerivAt_typeIVal51Deriv {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) :
    HasDerivAt typeIVal51Deriv (typeIVal51Deriv2 φ) φ := by
  have h1φ : 0 < 1 - φ := by linarith
  have nml_d : ∀ {u u' : ℝ → ℝ} {u'' : ℝ},
      HasDerivAt u (u' φ) φ → HasDerivAt u' u'' φ → u φ ≠ 0 →
      HasDerivAt (fun t ↦ (-Real.log (u t) - 1) * u' t)
        (-(u' φ) ^ 2 / u φ + (-Real.log (u φ) - 1) * u'') φ := by
    intro u u' u'' hu hu' hne
    have hlog : HasDerivAt (fun t ↦ -Real.log (u t) - 1) (-(u' φ / u φ)) φ := by
      simpa using ((hu.log hne).neg).sub_const 1
    refine (hlog.mul hu').congr_deriv ?_; ring
  have hu1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2 * (1 - φ)) φ := by
    refine ((hasDerivAt_pow 2 (1 - φ)).comp φ ((hasDerivAt_id' φ).const_sub 1)).congr_deriv ?_
    ring
  have hu1' : HasDerivAt (fun t : ℝ ↦ -2 * (1 - t)) 2 φ := by
    refine (((hasDerivAt_id' φ).const_sub 1).const_mul (-2 : ℝ)).congr_deriv ?_; ring
  have hd1 := nml_d (u := fun t : ℝ ↦ (1 - t) ^ 2) (u' := fun t : ℝ ↦ -2 * (1 - t))
    hu1 hu1' (pow_ne_zero 2 h1φ.ne')
  have huA : HasDerivAt typeIA5 (typeIA5' φ) φ := by
    unfold typeIA5 typeIA5'
    have h1 := ((hasDerivAt_id' φ).const_mul 2).div_const (5 : ℝ)
    have h2 := ((hasDerivAt_pow 2 φ).const_mul ((5 : ℝ) * ((5 : ℝ) - 1) / 2 - 1)).div_const
      ((5 : ℝ) ^ 2)
    refine (h1.add h2).congr_deriv ?_; ring
  have huA' : HasDerivAt typeIA5' (2 * ((5 : ℝ) * ((5 : ℝ) - 1) / 2 - 1) / (5 : ℝ) ^ 2) φ := by
    unfold typeIA5'
    refine (((((hasDerivAt_id' φ).const_mul
      (2 * ((5 : ℝ) * ((5 : ℝ) - 1) / 2 - 1))).div_const ((5 : ℝ) ^ 2)).const_add
      (2 / (5 : ℝ)))).congr_deriv ?_
    ring
  have hd2 := nml_d huA huA' (typeIA5_pos hφ0).ne'
  have hd3 :
      HasDerivAt
        (fun t ↦ ∑ j ∈ Finset.Ico 1 5, (-Real.log (typeIB5 j t) - 1) * typeIB5' j t)
        (∑ j ∈ Finset.Ico 1 5,
          (-(typeIB5' j φ) ^ 2 / typeIB5 j φ +
            (-Real.log (typeIB5 j φ) - 1) * (-2 * (2 * (5 : ℝ) - (j : ℝ) + 1) / (5 : ℝ) ^ 2)))
        φ := by
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have huB : HasDerivAt (typeIB5 j) (typeIB5' j φ) φ := by
      unfold typeIB5 typeIB5'
      have h1 := ((hasDerivAt_id' φ).const_mul 2).div_const (5 : ℝ)
      have h2 := ((hasDerivAt_pow 2 φ).const_mul (2 * (5 : ℝ) - (j : ℝ) + 1)).div_const
        ((5 : ℝ) ^ 2)
      refine (h1.sub h2).congr_deriv ?_; ring
    have huB' : HasDerivAt (typeIB5' j) (-2 * (2 * (5 : ℝ) - (j : ℝ) + 1) / (5 : ℝ) ^ 2) φ := by
      unfold typeIB5'
      refine (((((hasDerivAt_id' φ).const_mul
        (2 * (2 * (5 : ℝ) - (j : ℝ) + 1))).div_const ((5 : ℝ) ^ 2)).const_sub
        (2 / (5 : ℝ)))).congr_deriv ?_
      ring
    exact nml_d huB huB' (typeIB5_pos hj.1 hφ0 hφ1).ne'
  have hd4 : HasDerivAt (fun t : ℝ ↦ -Real.log t - 1) (-(1 / φ)) φ := by
    simpa [one_div] using ((Real.hasDerivAt_log hφ0.ne').neg).sub_const 1
  have hd5 : HasDerivAt (fun t : ℝ ↦ (-Real.log (1 - t) - 1) * (-1 : ℝ)) (-(1 / (1 - φ))) φ := by
    have h := (((((hasDerivAt_id' φ).const_sub 1).log h1φ.ne').neg).sub_const 1).mul_const
      (-1 : ℝ)
    refine h.congr_deriv ?_; field_simp
  have htot := ((((hd1.add hd2).add hd3).sub hd4).sub hd5).sub_const (Real.log 5)
  refine htot.congr_deriv ?_
  simp only [typeIVal51Deriv2]; ring

/-- Section 4 of `arXiv:2305.19338v1` (lines 669–670) claims an upper bound on
`d^2/dφ^2 F_{k,m}(δ_φ)` that fails strictly at `(k, m, φ) = (5, 1, 1/4)`. -/
theorem erratum_sec4_secondDeriv_ub_false :
    sec4ClaimedSecondDerivUB 5 (1 / 4) < deriv (deriv (typeIDiracSlice 5 1)) (1 / 4) := by
  have heq_on : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), typeIDiracSlice 5 1 t = typeIVal51 t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩
    simp only [typeIDiracSlice_apply, ht_icc, ↓reduceDIte]
    rw [F_km_diracProb_eq (k := 5) (m := 1) (by omega) ht_icc]
    simp [typeIVal51, typeIA5, typeIB5]
  have hderiv_on : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      deriv (typeIDiracSlice 5 1) t = typeIVal51Deriv t := by
    intro t ht
    have hev : typeIDiracSlice 5 1 =ᶠ[nhds t] typeIVal51 :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) heq_on
    exact ((hasDerivAt_typeIVal51 ht.1 ht.2).congr_of_eventuallyEq hev).deriv
  have hquarter_mem : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hev_deriv : deriv (typeIDiracSlice 5 1) =ᶠ[nhds (1 / 4)] typeIVal51Deriv :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hquarter_mem) hderiv_on
  have hderiv2_eq : deriv (deriv (typeIDiracSlice 5 1)) (1 / 4) = typeIVal51Deriv2 (1 / 4) :=
    ((hasDerivAt_typeIVal51Deriv (φ := 1 / 4) (by norm_num) (by norm_num)).congr_of_eventuallyEq
      hev_deriv).deriv
  have hIco : Finset.Ico 1 5 = {1, 2, 3, 4} := by decide
  have hsum_rat : (∑ j ∈ Finset.Ico 1 5, -(typeIB5' j (1 / 4)) ^ 2 / typeIB5 j (1 / 4)) =
      -(8 / 15 + 484 / 775 + 18 / 25 + 676 / 825 : ℝ) := by
    rw [hIco]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, typeIB5, typeIB5']
    norm_num
  have hlog340 : Real.log (3 / 40 : ℝ) = Real.log 3 - 3 * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (40 : ℝ) = 2 ^ 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num; ring
  have hsum_log :
      (68 / 25 : ℝ) * (1 + Real.log (3 / 40 : ℝ)) ≤
        ∑ j ∈ Finset.Ico 1 5, (-Real.log (typeIB5 j (1 / 4)) - 1) *
          (-2 * (2 * (5 : ℝ) - (j : ℝ) + 1) / (5 : ℝ) ^ 2) := by
    have hcoeff_sum :
        (∑ j ∈ Finset.Ico (1 : ℕ) 5, 2 * (2 * (5 : ℝ) - (j : ℝ) + 1) / (5 : ℝ) ^ 2) = 68 / 25 := by
      rw [hIco]; norm_num
    have hterm : ∀ j ∈ Finset.Ico (1 : ℕ) 5,
        (2 * (2 * (5 : ℝ) - (j : ℝ) + 1) / (5 : ℝ) ^ 2) * (1 + Real.log (3 / 40 : ℝ)) ≤
          (-Real.log (typeIB5 j (1 / 4)) - 1) *
            (-2 * (2 * (5 : ℝ) - (j : ℝ) + 1) / (5 : ℝ) ^ 2) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
      have harg_lb : (3 / 40 : ℝ) ≤ typeIB5 j (1 / 4) := by
        rw [typeIB5]; nlinarith
      have hlog_lb := Real.log_le_log (by norm_num) harg_lb
      have hc : 0 ≤ 2 * (2 * (5 : ℝ) - (j : ℝ) + 1) / (5 : ℝ) ^ 2 := by
        have : (j : ℝ) ≤ 5 := by exact_mod_cast hj.2.le
        linarith
      have hrewrite :
          (-Real.log (typeIB5 j (1 / 4)) - 1) *
              (-2 * (2 * (5 : ℝ) - (j : ℝ) + 1) / (5 : ℝ) ^ 2) =
            (2 * (2 * (5 : ℝ) - (j : ℝ) + 1) / (5 : ℝ) ^ 2) *
              (1 + Real.log (typeIB5 j (1 / 4))) := by
        ring
      rw [hrewrite]
      exact mul_le_mul_of_nonneg_left (by linarith) hc
    calc
      (68 / 25 : ℝ) * (1 + Real.log (3 / 40 : ℝ)) =
          ∑ j ∈ Finset.Ico (1 : ℕ) 5,
            (2 * (2 * (5 : ℝ) - (j : ℝ) + 1) / (5 : ℝ) ^ 2) * (1 + Real.log (3 / 40 : ℝ)) := by
        rw [← Finset.sum_mul, hcoeff_sum]
      _ ≤ ∑ j ∈ Finset.Ico (1 : ℕ) 5,
            (-Real.log (typeIB5 j (1 / 4)) - 1) *
              (-2 * (2 * (5 : ℝ) - (j : ℝ) + 1) / (5 : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
  have hlog916 : Real.log ((1 - (1 / 4 : ℝ)) ^ 2) = 2 * Real.log 3 - 4 * Real.log 2 := by
    rw [show (1 - (1 / 4 : ℝ)) ^ 2 = 3 ^ 2 / 2 ^ 4 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have hlogA_ub : Real.log (typeIA5 (1 / 4)) ≤ -3 * Real.log 2 := by
    have h18 : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
      rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ 3)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; norm_num
    rw [← h18]
    exact Real.log_le_log (by rw [typeIA5]; norm_num) (by rw [typeIA5]; norm_num)
  have hvalA : -(typeIA5' (1 / 4)) ^ 2 / typeIA5 (1 / 4) = -(3364 / 1225 : ℝ) := by
    rw [typeIA5, typeIA5']; norm_num
  have hderiv2_gt : -10 < typeIVal51Deriv2 (1 / 4) := by
    rw [typeIVal51Deriv2, Finset.sum_add_distrib, hsum_rat, hvalA, hlog916]
    have hcoeffA : 2 * ((5 : ℝ) * ((5 : ℝ) - 1) / 2 - 1) / (5 : ℝ) ^ 2 = 18 / 25 := by norm_num
    rw [hcoeffA]
    rw [hlog340] at hsum_log
    have h1sq : -(-2 * (1 - (1 / 4 : ℝ))) ^ 2 / (1 - (1 / 4 : ℝ)) ^ 2 = -4 := by norm_num
    rw [h1sq]
    linarith [hlogA_ub, hsum_log, Real.log_two_gt_d9, Real.log_two_lt_d9,
      Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  have hub_lt : sec4ClaimedSecondDerivUB 5 (1 / 4) < -25 := by
    rw [sec4ClaimedSecondDerivUB_apply]
    have hlog34 : Real.log (1 - (1 / 4 : ℝ)) = Real.log 3 - 2 * Real.log 2 := by
      rw [show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num, Real.log_div (by norm_num) (by norm_num),
        Real.log_four_eq]
    have hlog49_lb : Real.log 3 - 2 * Real.log 5 ≤
        Real.log (2 * (1 / 4 : ℝ) / 5 + ((5 : ℝ) * ((5 : ℝ) - 1) / 2 - 1) * (1 / 4 : ℝ) ^ 2 /
          (5 : ℝ) ^ 2) := by
      have h325 : Real.log (3 / 25 : ℝ) = Real.log 3 - 2 * Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
          Real.log_pow]
        norm_num
      rw [← h325]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have hlog17_lb : Real.log 2 - Real.log 5 ≤
        Real.log (2 * (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2 / 5) := by
      have h25 : Real.log (2 / 5 : ℝ) = Real.log 2 - Real.log 5 :=
        Real.log_div (by norm_num) (by norm_num)
      rw [← h25]
      exact Real.log_le_log (by norm_num) (by norm_num)
    rw [hlog34]
    norm_num at hlog49_lb hlog17_lb ⊢
    linarith [sec4ClaimedIntegralRHS_quarter_lt, hlog49_lb, hlog17_lb, Real.log_two_lt_d9,
      Real.log_three_gt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
  linarith [hderiv2_eq, hderiv2_gt, hub_lt]

end Section4Errata

section Section6Errata

private lemma sec6ClaimedLowerBound_eq {k : ℕ} (hk : 1 ≤ k) {x φ : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    sec6ClaimedLowerBound k x φ =
      ((1 - φ) / (1 - x)) ^ 2 * x *
        (((4 - x) / 2) * Real.log ((4 - x) / 2) -
          (2 - x) * Real.log ((2 - x) - x / k) - (x / 2 + 3 * x / k)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h4x_pos : 0 < (4 - x) / 2 := by linarith
  have hkx_pos : 0 < (2 - x) - x / k := by
    have hxk : x / k ≤ x := div_le_self hx0.le hk_ge
    linarith
  have hlog1 : Real.log (x * (4 - x) / 2) = Real.log x + Real.log ((4 - x) / 2) := by
    rw [mul_div_assoc, Real.log_mul hx0.ne' h4x_pos.ne']
  have hlog2 : Real.log (x * ((2 - x) * k - x) / k) = Real.log x + Real.log ((2 - x) - x / k) := by
    have harg : x * ((2 - x) * k - x) / k = x * ((2 - x) - x / k) := by
      field_simp [hk_pos.ne']
    rw [harg, Real.log_mul hx0.ne' hkx_pos.ne']
  rw [sec6ClaimedLowerBound_apply, hlog1, hlog2]
  ring

/-- Section 6 of `arXiv:2305.19338v1` (line 865) claims `0 ≤ sec6ClaimedLowerBound k x φ` for
`k ≥ 6`, which fails at `(k, x, φ) = (6, 4/9, 11/24)`. -/
theorem erratum_sec6_lowerBound_false :
    sec6ClaimedLowerBound 6 (4 / 9) (11 / 24) < 0 := by
  rw [sec6ClaimedLowerBound_eq (by omega) (by norm_num) (by norm_num)]
  have hlog169 : Real.log ((4 - (4 / 9 : ℝ)) / 2) = 4 * Real.log 2 - 2 * Real.log 3 := by
    rw [show (4 - (4 / 9 : ℝ)) / 2 = (2 : ℝ) ^ 4 / (3 : ℝ) ^ 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have hlog4027 :
      Real.log ((2 - (4 / 9 : ℝ)) - (4 / 9 : ℝ) / (6 : ℕ)) =
        3 * Real.log 2 + Real.log 5 - 3 * Real.log 3 := by
    rw [show (2 - (4 / 9 : ℝ)) - (4 / 9 : ℝ) / (6 : ℕ) =
          ((2 : ℝ) ^ 3 * 5) / (3 : ℝ) ^ 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  rw [hlog169, hlog4027]
  norm_num
  have hinner :
      (16 / 9 : ℝ) * (4 * Real.log 2 - 2 * Real.log 3) -
          (14 / 9 : ℝ) * (3 * Real.log 2 + Real.log 5 - 3 * Real.log 3) - 4 / 9 < 0 := by
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]
  exact mul_neg_of_pos_of_neg (by norm_num) hinner

private lemma two_mul_div_le_log_one_add {t : ℝ} (ht : 0 ≤ t) :
    2 * t / (2 + t) ≤ Real.log (1 + t) := by
  let f : ℝ → ℝ := fun s ↦ Real.log (1 + s) - 2 * s / (2 + s)
  let f' : ℝ → ℝ := fun s ↦ s ^ 2 / ((1 + s) * (2 + s) ^ 2)
  have hcont : ContinuousOn f (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ ?_
    · exact (continuous_const.add continuous_id).continuousOn.log fun s hs ↦ by
        dsimp; linarith [Set.mem_Ici.mp hs]
    · exact (continuous_const.mul continuous_id).continuousOn.div
        (continuous_const.add continuous_id).continuousOn fun s hs ↦ by
        dsimp; linarith [Set.mem_Ici.mp hs]
  have hderiv : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt f (f' s) (interior (Set.Ici 0)) s := by
    intro s hs
    rw [interior_Ici] at hs
    have hs1 : 0 < 1 + s := by linarith [Set.mem_Ioi.mp hs]
    have hs2 : 0 < 2 + s := by linarith [Set.mem_Ioi.mp hs]
    have hlog : HasDerivAt (fun u ↦ Real.log (1 + u)) (1 / (1 + s)) s := by
      simpa using ((hasDerivAt_id' s).const_add (1 : ℝ)).log hs1.ne'
    have hrat := ((hasDerivAt_id' s).const_mul (2 : ℝ)).fun_div
      ((hasDerivAt_id' s).const_add (2 : ℝ)) hs2.ne'
    have htot : HasDerivAt f (f' s) s := (hlog.fun_sub hrat).congr_deriv (by
      dsimp [f']; field_simp [hs1.ne', hs2.ne']; ring)
    exact htot.hasDerivWithinAt
  have hnn : ∀ s ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ f' s := by
    intro s hs
    rw [interior_Ici] at hs
    have hs0 : 0 < s := Set.mem_Ioi.mp hs
    dsimp [f']; positivity
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ)) hcont hderiv hnn
  have h0t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hf0 : f 0 = 0 := by simp [f]
  dsimp [f] at h0t
  simp only [add_zero, Real.log_one, mul_zero, zero_div, sub_self] at h0t
  linarith

/-- Sharp repair for the Section 6 lower bound: nonnegativity holds for `k ≥ 9` and
`0 < x ≤ φ < 1/2`. -/
theorem repair_sec6_lowerBound_nonneg {k : ℕ} (hk : 9 ≤ k) {x φ : ℝ}
    (hx0 : 0 < x) (hxφ : x ≤ φ) (hφ1 : φ < 1 / 2) :
    0 ≤ sec6ClaimedLowerBound k x φ := by
  have hx1 : x < 1 := by linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk9 : (9 : ℝ) ≤ k := by exact_mod_cast hk
  have h2x_pos : 0 < 2 - x := by linarith
  have h4x_pos : 0 < (4 - x) / 2 := by linarith
  have hkx_pos : 0 < (2 - x) - x / k := by
    have hxk : x / k ≤ x / 9 := div_le_div_of_nonneg_left hx0.le (by norm_num) hk9
    linarith
  have hlog_k : Real.log ((2 - x) - x / k) ≤ Real.log (2 - x) - x / (k * (2 - x)) := by
    have h := log_le_approx hkx_pos h2x_pos
    have hid : ((2 - x) - x / k) / (2 - x) - 1 = -(x / (k * (2 - x))) := by
      field_simp [hk_pos.ne', h2x_pos.ne']; ring
    linarith
  have hmul_k : (2 - x) * Real.log ((2 - x) - x / k) ≤ (2 - x) * Real.log (2 - x) - x / k := by
    have hm := mul_le_mul_of_nonneg_left hlog_k h2x_pos.le
    have hid : (2 - x) * (Real.log (2 - x) - x / (k * (2 - x))) =
        (2 - x) * Real.log (2 - x) - x / k := by
      field_simp [hk_pos.ne', h2x_pos.ne']
    linarith
  have hxk_le : 2 * x / k ≤ 2 * x / 9 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hk9
  have h42_ne : (4 - 2 * x : ℝ) ≠ 0 := by linarith
  have h83_ne : (8 - 3 * x : ℝ) ≠ 0 := by linarith
  have hlog_ratio : 2 * x / (8 - 3 * x) ≤ Real.log ((4 - x) / 2) - Real.log (2 - x) := by
    have ht0 : 0 ≤ x / (4 - 2 * x) := div_nonneg hx0.le (by linarith)
    have hmono := two_mul_div_le_log_one_add ht0
    have h1t : 1 + x / (4 - 2 * x) = ((4 - x) / 2) / (2 - x) := by
      rw [one_add_div h42_ne, div_div,
        div_eq_div_iff h42_ne (mul_ne_zero (by norm_num) h2x_pos.ne')]
      ring
    have h2t : 2 * (x / (4 - 2 * x)) / (2 + x / (4 - 2 * x)) = 2 * x / (8 - 3 * x) := by
      have h2plus : 2 + x / (4 - 2 * x) = (8 - 3 * x) / (4 - 2 * x) := by
        calc 2 + x / (4 - 2 * x)
            = 2 * (4 - 2 * x) / (4 - 2 * x) + x / (4 - 2 * x) := by
              rw [mul_div_cancel_right₀ 2 h42_ne]
          _ = (8 - 3 * x) / (4 - 2 * x) := by rw [← add_div]; congr 1; ring
      rw [mul_div_assoc', h2plus, div_div_div_cancel_right₀ h42_ne]
    rw [h1t, h2t, Real.log_div h4x_pos.ne' h2x_pos.ne'] at hmono
    exact hmono
  have hmul_ratio : x * (2 * (2 - x) / (8 - 3 * x)) ≤
      (2 - x) * (Real.log ((4 - x) / 2) - Real.log (2 - x)) := by
    have hm := mul_le_mul_of_nonneg_left hlog_ratio h2x_pos.le
    have hid : (2 - x) * (2 * x / (8 - 3 * x)) = x * (2 * (2 - x) / (8 - 3 * x)) := by ring
    linarith
  have hD_lb : x * (2 * (2 - x) / (8 - 3 * x) + Real.log ((4 - x) / 2) / 2 - 13 / 18) ≤
      ((4 - x) / 2) * Real.log ((4 - x) / 2) -
        (2 - x) * Real.log ((2 - x) - x / k) - (x / 2 + 3 * x / k) := by
    have hL : x * (2 * (2 - x) / (8 - 3 * x) + Real.log ((4 - x) / 2) / 2 - 13 / 18) =
        x * (2 * (2 - x) / (8 - 3 * x)) + (x / 2) * Real.log ((4 - x) / 2) - 13 / 18 * x := by
      ring
    have hid_split : ((4 - x) / 2) * Real.log ((4 - x) / 2) - (2 - x) * Real.log (2 - x) =
        (2 - x) * (Real.log ((4 - x) / 2) - Real.log (2 - x)) +
          (x / 2) * Real.log ((4 - x) / 2) := by ring
    have htail : -(13 / 18 * x) ≤ x / k - (x / 2 + 3 * x / k) := by
      have hid1 : x / k - (x / 2 + 3 * x / k) = -(x / 2) - (2 * x / k) := by ring
      have hid2 : -(13 / 18 * x) = -(x / 2) - (2 * x / 9) := by ring
      linarith
    linarith [hL, hmul_k, hmul_ratio, hid_split, htail]
  have hinner_pos : 0 ≤ 2 * (2 - x) / (8 - 3 * x) + Real.log ((4 - x) / 2) / 2 - 13 / 18 := by
    have h83_pos : 0 < 8 - 3 * x := by linarith
    rcases le_total x (1 / 4) with hx_le | hx_ge
    · have hrat : 14 / 29 ≤ 2 * (2 - x) / (8 - 3 * x) := by
        rw [le_div_iff₀ h83_pos]; nlinarith
      have harg : (15 / 8 : ℝ) ≤ (4 - x) / 2 := by linarith
      have hlog15 : Real.log 3 + Real.log 5 - 3 * Real.log 2 ≤ Real.log ((4 - x) / 2) := by
        have hid : Real.log (15 / 8 : ℝ) = Real.log 3 + Real.log 5 - 3 * Real.log 2 := by
          rw [Real.log_div (by norm_num) (by norm_num),
            show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
            show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
          norm_num
        rw [← hid]
        exact Real.log_le_log (by norm_num) harg
      linarith [hrat, hlog15, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
    · have hrat : 6 / 13 ≤ 2 * (2 - x) / (8 - 3 * x) := by
        rw [le_div_iff₀ h83_pos]; nlinarith
      have harg : (7 / 4 : ℝ) ≤ (4 - x) / 2 := by linarith
      have hlog74 : 3 * Real.log 3 - 4 * Real.log 2 + 1 / 28 ≤ Real.log ((4 - x) / 2) := by
        have hga := log_ge_approx (u := 7 / 4) (r := 27 / 16) (by norm_num) (by norm_num)
        have hid : Real.log (27 / 16 : ℝ) = 3 * Real.log 3 - 4 * Real.log 2 := by
          rw [Real.log_div (by norm_num) (by norm_num),
            show (27 : ℝ) = 3 ^ 3 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num,
            Real.log_pow, Real.log_pow]
          norm_num
        have hmon : Real.log (7 / 4 : ℝ) ≤ Real.log ((4 - x) / 2) :=
          Real.log_le_log (by norm_num) harg
        rw [hid] at hga
        linarith
      linarith [hrat, hlog74, Real.log_two_lt_d9, Real.log_three_gt_d9]
  rw [sec6ClaimedLowerBound_eq (by omega) hx0 hx1]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) hx0.le)
    (le_trans (mul_nonneg hx0.le hinner_pos) hD_lb)

end Section6Errata

end Papers.arxiv_2305_19338
