module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Tiansheng Huang, Liang
   Ding, Dacheng Tao, "FedSpeed: Larger Local Interval, Less Communication Round, and Higher
   Generalization Accuracy", arXiv:2302.10429 (v1), https://arxiv.org/abs/2302.10429v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2302_10429.Algorithm
public import Papers.arxiv_2302_10429.StochasticTrajectory

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count

/-!
# Canonical Counterexample Carriers and Global-Update Witnesses for `arXiv:2302.10429v1`

Canonical `EuclideanSpace ℝ (Fin 1)` objective families, finite Rademacher probability spaces, and
concrete counterexample witnesses for Discrepancies 1 and 2 of `arXiv:2302.10429v1`:

1. **Prox-decay weight positivity and global-update inequality under `λ < η_l ≤ 2λ`**:
   - At `η_l = 2, λ = 1, K = 2`, `proxWeightSum 2 1 2 = 0` despite `η_l ≤ 2λ` and `K ≥ λ / η_l`.
   - At `η_l = 2, λ = 1, K = 1`, `proxWeightSum 2 1 1 = 2 > 1` so `γ⁻¹ = 1 / 2 < 1`.
   - At `η_l = 3 / 2, λ = 1, K = 1` (`γ = 3 / 2 > 0`) on `F_0(x) = ‖x‖^2 / 2` with exact
     deterministic gradients, `\label{true_global_update}` fails at `t = 1` (`9 / 4` vs. `-31 / 8`)
     in both conditional-expectation and integral forms.
2. **Local-update variance constant in `\label{global_update}`**:
   - On `F_0(x) = ‖x‖^2 / 2` at `x^0 = 0`, `η_l = λ = 1 / 100`, `K = 1`, `α = 1`, `ρ = 1 / √6`,
     both independent two-coin Rademacher noise (`Bool × Bool`) and shared single-coin noise
     (`Bool`) yield `0` on the left-hand side and a strictly negative right-hand side (`-P / 6 < 0`
     on `Bool × Bool`), showing `P(12 σ_g^2 + σ_l^2)` omits perturbation-amplified variance in both
     conditional-expectation (`twoCoinFiltration`) and integral forms.

## Main declarations

* Carriers & probability spaces: `unitBasisVec`, `quadClient`, `isSmoothClientFamily_quadClient`,
  `hasBoundedHeterogeneity_quadClient`, `rademacherSign`, `oneCoinMeasure`, `twoCoinMeasure`,
  `coinTapeMeasure`, `twoCoinFiltration`.
* Weight & global-update counterexamples: `proxWeightSum_eq_zero_at_two_lambda`,
  `proxWeightSum_gt_one_at_two_lambda_step_one`, `detQuadGrad1`, `detQuadGrad2`,
  `counterexample_global_update_two_lambda`, `counterexample_true_global_update_condExp`.
* Local-update variance counterexamples: `twoCoinGrad1`, `twoCoinGrad2`, `oneCoinGrad1`,
  `oneCoinGrad2`, `hasBoundedStochasticGrad_twoCoin`,
  `counterexample_local_update_variance_two_coin`, `counterexample_local_update_variance_filtered`,
  `counterexample_local_update_variance_one_coin`.

## Source correspondence

* `text/appendix.tex:419-424, 655`:
  `proxWeightSum_eq_zero_at_two_lambda`, `proxWeightSum_gt_one_at_two_lambda_step_one`,
  `counterexample_global_update_two_lambda`, `counterexample_true_global_update_condExp`.
* `text/appendix.tex:443-450`:
  `hasBoundedStochasticGrad_twoCoin`, `counterexample_local_update_variance_two_coin`,
  `counterexample_local_update_variance_filtered`, `counterexample_local_update_variance_one_coin`.

## Formalization notes

Verifies concrete counterexamples on `EuclideanSpace ℝ (Fin 1)` for Discrepancies 1 and 2 in
`arXiv:2302.10429v1`: (1) `η_l ≤ 2λ` vs. `η_l ≤ λ` in weight-positivity and
`\label{true_global_update}`, and (2) variance constant `P(12 σ_g^2 + σ_l^2)` in
`\label{global_update}`.
-/

public section

namespace Papers.arxiv_2302_10429

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

/-! ### Canonical one-dimensional Euclidean and finite Rademacher carriers -/

/-- Standard unit basis vector `e_0` in `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def unitBasisVec : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (1 : ℝ)
theorem unitBasisVec_def : unitBasisVec = EuclideanSpace.single 0 (1 : ℝ) := rfl
@[simp, grind =] theorem unitBasisVec_apply (j : Fin 1) : unitBasisVec j = 1 := by
  fin_cases j; simp [unitBasisVec_def]
/-- Unit Euclidean norm of `unitBasisVec`. -/
@[simp, grind =] theorem norm_unitBasisVec : ‖unitBasisVec‖ = 1 := by
  rw [unitBasisVec_def, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_one]
/-- Unit self-inner product of `unitBasisVec`. -/
@[grind =] theorem inner_unitBasisVec_self : ⟪unitBasisVec, unitBasisVec⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitBasisVec, one_pow]

private lemma norm_smul_unitBasisVec_sq (c : ℝ) : ‖c • unitBasisVec‖ ^ 2 = c ^ 2 := by
  rw [norm_smul, norm_unitBasisVec, mul_one, Real.norm_eq_abs, sq_abs]

/-- Single-client quadratic objective `F_0(x) = ‖x‖^2 / 2` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def quadClient : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ x ↦ ‖x‖ ^ 2 / 2
theorem quadClient_def : quadClient = fun _ x ↦ ‖x‖ ^ 2 / 2 := rfl
@[simp, grind =] theorem quadClient_apply (i : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    quadClient i x = ‖x‖ ^ 2 / 2 := rfl
/-- Global finite-sum objective for `quadClient` equals `‖x‖^2 / 2`. -/
@[simp, grind =] theorem finiteSumObj_quadClient (x : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.finiteSumObj quadClient x = ‖x‖ ^ 2 / 2 := by rw [TauCeti.finiteSumObj_def]; simp
/-- Nonnegativity `0 ≤ F(x)` (`F^* = 0`) for `quadClient`. -/
theorem finiteSumObj_quadClient_nonneg (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ TauCeti.finiteSumObj quadClient x := by rw [finiteSumObj_quadClient]; positivity
/-- Exact client gradient `∇F_0(x) = x` of `quadClient`. -/
@[simp, grind =] theorem gradient_quadClient (i : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (quadClient i) x = x := PaperLib.Optimization.gradient_half_norm_sq x
/-- Exact global gradient `∇F(x) = x` of `TauCeti.finiteSumObj quadClient`. -/
@[simp, grind =] theorem gradient_finiteSumObj_quadClient (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (TauCeti.finiteSumObj quadClient) x = x := by
  rw [show TauCeti.finiteSumObj quadClient = fun y ↦ ‖y‖ ^ 2 / 2 from
    funext finiteSumObj_quadClient]
  exact PaperLib.Optimization.gradient_half_norm_sq x

/-- `1`-smoothness of `quadClient` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem isSmoothClientFamily_quadClient : IsSmoothClientFamily 1 quadClient := by
  rw [isSmoothClientFamily_iff]; refine ⟨zero_le_one, fun i ↦ ?_⟩
  rw [show gradient (quadClient i) = id from funext (gradient_quadClient i)]
  exact TauCeti.hasLipschitzGrad_half_norm_sq

/-- Zero inter-client gradient heterogeneity (`σ_g = 0`) for `quadClient`. -/
theorem hasBoundedHeterogeneity_quadClient : HasBoundedHeterogeneity 0 quadClient :=
  hasBoundedHeterogeneity_of_pointwise le_rfl fun _ _ ↦ by simp

/-- Rademacher sign map sending `true ↦ 1` and `false ↦ -1`. -/
@[expose] def rademacherSign (b : Bool) : ℝ := if b then 1 else -1
theorem rademacherSign_def : rademacherSign = fun b ↦ if b then (1 : ℝ) else -1 := rfl
@[simp, grind =] theorem rademacherSign_true : rademacherSign true = 1 := rfl
@[simp, grind =] theorem rademacherSign_false : rademacherSign false = -1 := rfl
/-- Unit square `(rademacherSign b)^2 = 1` for every `b : Bool`. -/
@[simp, grind =] theorem sq_rademacherSign (b : Bool) : rademacherSign b ^ 2 = 1 := by
  cases b <;> norm_num
/-- Bit negation flips `rademacherSign`. -/
@[simp, grind =] theorem rademacherSign_not (b : Bool) :
    rademacherSign (!b) = -rademacherSign b := by cases b <;> norm_num

private lemma isProb_inv_smul_count {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω] [Nonempty Ω]
    {c : ℝ≥0∞} (hc : c = Fintype.card Ω) :
    IsProbabilityMeasure (c⁻¹ • Measure.count : Measure Ω) := by
  refine ⟨?_⟩
  rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
    smul_eq_mul, ← hc]
  exact ENNReal.inv_mul_cancel (hc ▸ Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (hc ▸ ENNReal.natCast_ne_top _)

/-- Uniform fair-coin probability measure `(1 / 2) • Measure.count` on `Bool`. -/
@[expose] noncomputable def oneCoinMeasure : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
theorem oneCoinMeasure_def : oneCoinMeasure = (2 : ℝ≥0∞)⁻¹ • Measure.count := rfl
@[simp, grind =] theorem oneCoinMeasure_singleton (b : Bool) :
    oneCoinMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [oneCoinMeasure_def, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
/-- `oneCoinMeasure` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_oneCoinMeasure : IsProbabilityMeasure oneCoinMeasure :=
  isProb_inv_smul_count (by simp)
/-- Bochner integral against `oneCoinMeasure` equals the two-point average. -/
theorem integral_oneCoinMeasure_eq_avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : Bool → E) :
    ∫ b, φ b ∂oneCoinMeasure = (2 : ℝ)⁻¹ • (φ false + φ true) := by
  rw [oneCoinMeasure_def, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  simp [add_comm]

/-- Uniform two-coin probability measure `(1 / 4) • Measure.count` on `Bool × Bool`. -/
@[expose] noncomputable def twoCoinMeasure : Measure (Bool × Bool) :=
  (4 : ℝ≥0∞)⁻¹ • Measure.count
theorem twoCoinMeasure_def : twoCoinMeasure = (4 : ℝ≥0∞)⁻¹ • Measure.count := rfl
@[simp, grind =] theorem twoCoinMeasure_singleton (ω : Bool × Bool) :
    twoCoinMeasure {ω} = (4 : ℝ≥0∞)⁻¹ := by
  rw [twoCoinMeasure_def, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
/-- `twoCoinMeasure` is a probability measure on `Bool × Bool`. -/
theorem isProbabilityMeasure_twoCoinMeasure : IsProbabilityMeasure twoCoinMeasure :=
  isProb_inv_smul_count (by norm_num)
/-- Bochner integral against `twoCoinMeasure` equals the four-point average. -/
theorem integral_twoCoinMeasure_eq_avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : Bool × Bool → E) :
    ∫ ω, φ ω ∂twoCoinMeasure = (4 : ℝ)⁻¹ • ∑ ω : Bool × Bool, φ ω := by
  rw [twoCoinMeasure_def, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]

/-- Uniform `T`-coin probability measure `(2 ^ T)⁻¹ • Measure.count` on `Fin T → Bool`. -/
@[expose] noncomputable def coinTapeMeasure (T : ℕ) : Measure (Fin T → Bool) :=
  ((2 ^ T : ℝ≥0∞)⁻¹) • Measure.count
theorem coinTapeMeasure_def (T : ℕ) :
    coinTapeMeasure T = ((2 ^ T : ℝ≥0∞)⁻¹) • Measure.count := rfl
@[simp, grind =] theorem coinTapeMeasure_singleton (T : ℕ) (ω : Fin T → Bool) :
    coinTapeMeasure T {ω} = (2 ^ T : ℝ≥0∞)⁻¹ := by
  rw [coinTapeMeasure_def, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
/-- `coinTapeMeasure T` is a probability measure for every horizon `T : ℕ`. -/
theorem isProbabilityMeasure_coinTapeMeasure (T : ℕ) :
    IsProbabilityMeasure (coinTapeMeasure T) :=
  isProb_inv_smul_count (by simp)
/-- Bochner integral against `coinTapeMeasure T` equals the `2 ^ T`-tape uniform average. -/
theorem integral_coinTapeMeasure_eq_avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : ℕ) (φ : (Fin T → Bool) → E) :
    ∫ ω, φ ω ∂coinTapeMeasure T = ((2 ^ T : ℝ)⁻¹) • ∑ ω : Fin T → Bool, φ ω := by
  rw [coinTapeMeasure_def, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-! ### Discrepancy 1: `proxWeightSum` and global-update recursion under `λ < η_l ≤ 2λ` -/

/-- At `η_l = 2, lam = 1, K = 2`, both `η_l ≤ 2 * lam` and `lam / η_l ≤ K` hold while
`proxWeightSum 2 1 2 = 0`, refuting `1 - exp(-1) < γ`. -/
theorem proxWeightSum_eq_zero_at_two_lambda :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (2 : ℝ) ≤ 2 * 1 ∧ (1 : ℝ) / 2 ≤ (2 : ℕ) ∧
      proxWeightSum 2 1 2 = 0 ∧ ¬ (1 - Real.exp (-1) < proxWeightSum 2 1 2) := by
  have hγ : proxWeightSum 2 1 2 = 0 := by rw [proxWeightSum_eq]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hγ, ?_⟩
  rw [hγ]; linarith [Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)]

/-- At `η_l = 2, lam = 1, K = 1`, both `η_l ≤ 2 * lam` and `lam / η_l ≤ K` hold while
`proxWeightSum 2 1 1 = 2 > 1`, refuting `γ < 1` and `1 < γ⁻¹`. -/
theorem proxWeightSum_gt_one_at_two_lambda_step_one :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (2 : ℝ) ≤ 2 * 1 ∧ (1 : ℝ) / 2 ≤ (1 : ℕ) ∧
      proxWeightSum 2 1 1 = 2 ∧ ¬ (1 < (proxWeightSum 2 1 1)⁻¹) := by
  have hγ : proxWeightSum 2 1 1 = 2 := by rw [proxWeightSum_eq]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hγ, ?_⟩; rw [hγ]; norm_num

/-- Closed-loop deterministic base gradient sequence on `quadClient` at
`η_l = 3 / 2, lam = 1, α = 0, ρ = 0, K = 1, x0 = unitBasisVec`. -/
@[expose] noncomputable def detQuadGrad1 : ℕ → Fin 1 → ℕ → EuclideanSpace ℝ (Fin 1) :=
  oracleGrad1 (3 / 2) 1 0 0 1 unitBasisVec
    (fun _ i _ x ↦ gradient (quadClient i) x) (fun _ i _ x ↦ gradient (quadClient i) x)
theorem detQuadGrad1_def : detQuadGrad1 = oracleGrad1 (3 / 2) 1 0 0 1 unitBasisVec
    (fun _ i _ x ↦ gradient (quadClient i) x) (fun _ i _ x ↦ gradient (quadClient i) x) := rfl

/-- Closed-loop deterministic perturbation gradient sequence on `quadClient` at
`η_l = 3 / 2, lam = 1, α = 0, ρ = 0, K = 1, x0 = unitBasisVec`. -/
@[expose] noncomputable def detQuadGrad2 : ℕ → Fin 1 → ℕ → EuclideanSpace ℝ (Fin 1) :=
  oracleGrad2 (3 / 2) 1 0 0 1 unitBasisVec
    (fun _ i _ x ↦ gradient (quadClient i) x) (fun _ i _ x ↦ gradient (quadClient i) x)
theorem detQuadGrad2_def : detQuadGrad2 = oracleGrad2 (3 / 2) 1 0 0 1 unitBasisVec
    (fun _ i _ x ↦ gradient (quadClient i) x) (fun _ i _ x ↦ gradient (quadClient i) x) := rfl

@[simp, grind =] theorem detQuadGrad1_apply (t : ℕ) (i : Fin 1) (k : ℕ) :
    detQuadGrad1 t i k = gradient (quadClient i)
      (fedSpeedLocal (3 / 2) 1 0 1 unitBasisVec detQuadGrad1 detQuadGrad2 t i k) :=
  oracleGrad1_def (3 / 2) 1 0 0 1 unitBasisVec _ _ t i k
@[simp, grind =] theorem detQuadGrad2_apply (t : ℕ) (i : Fin 1) (k : ℕ) :
    detQuadGrad2 t i k = gradient (quadClient i)
      (fedSpeedExtraPoint (3 / 2) 1 0 0 1 unitBasisVec detQuadGrad1 detQuadGrad2 t i k) :=
  oracleGrad2_def (3 / 2) 1 0 0 1 unitBasisVec _ _ t i k

/-- Counterexample witness under `λ < η_l ≤ 2λ`: at `η_l = 3 / 2, lam = 1, K = 1` (`γ = 3 / 2`)
on `quadClient` with exact deterministic gradients (`σ_l = 0, σ_g = 0, L = 1`), the round-`1`
global-update recursion fails (`9 / 4` on the left-hand side vs. `-31 / 8` on the right-hand side)
because `1 - γ = -1 / 2 < 0` invalidates convexity of `‖·‖^2`. -/
theorem counterexample_global_update_two_lambda :
    let η_l : ℝ := 3 / 2
    let lam : ℝ := 1
    let γ := proxWeightSum η_l lam 1
    let gHat0 := (1 : ℝ)⁻¹ • ∑ i : Fin 1,
      fedSpeedProxControl η_l lam 0 1 unitBasisVec detQuadGrad1 detQuadGrad2 1 i
    let gHat1 := (1 : ℝ)⁻¹ • ∑ i : Fin 1,
      fedSpeedProxControl η_l lam 0 1 unitBasisVec detQuadGrad1 detQuadGrad2 2 i
    let qAvg1 := (1 : ℝ)⁻¹ • ∑ i : Fin 1, ∑ k ∈ Finset.range 1,
      (proxWeight η_l lam 1 k / γ) • quasiGrad 0 detQuadGrad1 detQuadGrad2 1 i k
    0 < η_l ∧ 0 < lam ∧ η_l ≤ 2 * lam ∧ lam / η_l ≤ (1 : ℕ) ∧ γ = 3 / 2 ∧
      IsSmoothClientFamily 1 quadClient ∧ HasBoundedHeterogeneity 0 quadClient ∧
      ‖gHat0‖ ^ 2 = 9 / 4 ∧
      (1 / γ) * (‖gHat0‖ ^ 2 - ‖gHat1‖ ^ 2) + ‖qAvg1‖ ^ 2 = -31 / 8 ∧
      ¬ (‖gHat0‖ ^ 2 ≤ (1 / γ) * (‖gHat0‖ ^ 2 - ‖gHat1‖ ^ 2) + ‖qAvg1‖ ^ 2) := by
  have hγ : proxWeightSum (3 / 2) 1 1 = 3 / 2 := by rw [proxWeightSum_eq]; norm_num
  have hq0 : quasiGrad 0 detQuadGrad1 detQuadGrad2 0 0 0 = unitBasisVec := by
    simp [quasiGrad_apply, detQuadGrad1_apply]
  have hp1 : fedSpeedProxControl (3 / 2) 1 0 1 unitBasisVec detQuadGrad1 detQuadGrad2 1 0 =
      (3 / 2 : ℝ) • unitBasisVec := by
    rw [fedSpeedProxControl_succ_eq, Finset.sum_range_one, fedSpeedProxControl_zero, smul_zero,
      zero_add, proxWeight_succ_self, hq0]; norm_num
  have hx0_1 : fedSpeedLocal (3 / 2) 1 0 1 unitBasisVec detQuadGrad1 detQuadGrad2 0 0 1 =
      (-1 / 2 : ℝ) • unitBasisVec := by
    rw [fedSpeedLocal_succ, fedSpeedLocal_zero, fedSpeedGlobal_zero, fedSpeedProxControl_zero,
      hq0, sub_zero, sub_self, smul_zero, add_zero]; module
  have hx1 : fedSpeedGlobal (3 / 2) 1 0 1 unitBasisVec detQuadGrad1 detQuadGrad2 1 =
      (-2 : ℝ) • unitBasisVec := by
    rw [fedSpeedGlobal_succ, Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul,
      fedSpeedAmended_apply, hx0_1, hp1]; module
  have hq1 : quasiGrad 0 detQuadGrad1 detQuadGrad2 1 0 0 = (-2 : ℝ) • unitBasisVec := by
    rw [quasiGrad_apply, sub_zero, one_smul, zero_smul, add_zero, detQuadGrad1_apply,
      gradient_quadClient, fedSpeedLocal_zero, hx1]
  have hp2 : fedSpeedProxControl (3 / 2) 1 0 1 unitBasisVec detQuadGrad1 detQuadGrad2 2 0 =
      (-15 / 4 : ℝ) • unitBasisVec := by
    rw [fedSpeedProxControl_succ_eq, Finset.sum_range_one, hγ, hp1, proxWeight_succ_self, hq1]
    module
  have hg0 : ‖(1 : ℝ)⁻¹ • ∑ i : Fin 1,
      fedSpeedProxControl (3 / 2) 1 0 1 unitBasisVec detQuadGrad1 detQuadGrad2 1 i‖ ^ 2 =
      9 / 4 := by
    rw [Fin.sum_univ_one, inv_one, one_smul, hp1, norm_smul_unitBasisVec_sq]; norm_num
  have hg1 : ‖(1 : ℝ)⁻¹ • ∑ i : Fin 1,
      fedSpeedProxControl (3 / 2) 1 0 1 unitBasisVec detQuadGrad1 detQuadGrad2 2 i‖ ^ 2 =
      225 / 16 := by
    rw [Fin.sum_univ_one, inv_one, one_smul, hp2, norm_smul_unitBasisVec_sq]; norm_num
  have hqa : ‖(1 : ℝ)⁻¹ • ∑ i : Fin 1, ∑ k ∈ Finset.range 1,
      (proxWeight (3 / 2) 1 1 k / proxWeightSum (3 / 2) 1 1) •
        quasiGrad 0 detQuadGrad1 detQuadGrad2 1 i k‖ ^ 2 = 4 := by
    rw [Fin.sum_univ_one, Finset.sum_range_one, inv_one, one_smul, proxWeight_succ_self, hγ, hq1,
      smul_smul, norm_smul_unitBasisVec_sq]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hγ, isSmoothClientFamily_quadClient,
    hasBoundedHeterogeneity_quadClient, hg0, ?_, ?_⟩ <;>
    · rw [show proxWeightSum (3 / 2) 1 1 = 3 / 2 from hγ] at hqa ⊢
      rw [hg0, hg1, hqa]; norm_num

/-- Filtered conditional-expectation and integral counterexample to `\label{true_global_update}`
under `λ < η_l ≤ 2λ`: on `(PUnit, Measure.dirac PUnit.unit)` with constant `⊤` filtration,
`quadClient` (`L = 1`, `σ_g = 0`), `σ_l = 0`, `η_l = 3 / 2`, `lam = 1`, `K = 1`, `α = 0`, `ρ = 0`,
`x0 = unitBasisVec`, all `HasBoundedStochasticGrad` and step-size hypotheses (`η_l ≤ 2 * lam`,
`lam / η_l ≤ K`) hold, while both the `condExp` (`≤ᵐ[μ]`) and integral inequalities fail at
round `t = 1` (`9 / 4` vs. `-31 / 8`). -/
theorem counterexample_true_global_update_condExp :
    let η_l : ℝ := 3 / 2
    let lam : ℝ := 1
    let α : ℝ := 0
    let ρ : ℝ := 0
    let K : ℕ := 1
    let μ : Measure PUnit := Measure.dirac PUnit.unit
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace PUnit) :=
      { seq := fun _ ↦ ⊤
        mono' := fun _ _ _ ↦ le_rfl
        le' := fun _ _ _ ↦ MeasurableSet.of_discrete }
    let g1 : ℕ → Fin 1 → ℕ → PUnit → EuclideanSpace ℝ (Fin 1) := fun t i k _ ↦ detQuadGrad1 t i k
    let g2 : ℕ → Fin 1 → ℕ → PUnit → EuclideanSpace ℝ (Fin 1) := fun t i k _ ↦ detQuadGrad2 t i k
    let γ := proxWeightSum η_l lam K
    let gHat := stochProxControl η_l lam α K unitBasisVec g1 g2
    let qAvg := stochRoundQuasiAvg η_l lam α K g1 g2
    0 < η_l ∧ 0 < lam ∧ η_l ≤ 2 * lam ∧ lam / η_l ≤ (K : ℝ) ∧ 0 < K ∧ γ = 3 / 2 ∧
      IsProbabilityMeasure μ ∧
      IsSmoothClientFamily 1 quadClient ∧ HasBoundedHeterogeneity 0 quadClient ∧
      HasBoundedStochasticGrad ℱ μ quadClient η_l lam α ρ K unitBasisVec 0 g1 g2 ∧
      ¬ ((fun ω ↦ ‖(1 : ℝ)⁻¹ • ∑ i : Fin 1, gHat 1 i ω‖ ^ 2) ≤ᵐ[μ] fun ω ↦
        γ⁻¹ * (‖(1 : ℝ)⁻¹ • ∑ i : Fin 1, gHat 1 i ω‖ ^ 2 -
            μ[fun ω' ↦ ‖(1 : ℝ)⁻¹ • ∑ i : Fin 1, gHat 2 i ω'‖ ^ 2 | ℱ (1 * K)] ω) +
          μ[fun ω' ↦ ‖qAvg 1 ω'‖ ^ 2 | ℱ (1 * K)] ω) ∧
      ¬ (∫ ω, ‖(1 : ℝ)⁻¹ • ∑ i : Fin 1, gHat 1 i ω‖ ^ 2 ∂μ ≤
        γ⁻¹ * (∫ ω, ‖(1 : ℝ)⁻¹ • ∑ i : Fin 1, gHat 1 i ω‖ ^ 2 ∂μ -
            ∫ ω, ‖(1 : ℝ)⁻¹ • ∑ i : Fin 1, gHat 2 i ω‖ ^ 2 ∂μ) +
          ∫ ω, ‖qAvg 1 ω‖ ^ 2 ∂μ) := by
  let μ : Measure PUnit := Measure.dirac PUnit.unit
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace PUnit) :=
    { seq := fun _ ↦ ⊤
      mono' := fun _ _ _ ↦ le_rfl
      le' := fun _ _ _ ↦ MeasurableSet.of_discrete }
  have hprob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have : IsProbabilityMeasure μ := hprob
  have hscalar := counterexample_global_update_two_lambda
  dsimp only at hscalar
  rcases hscalar with ⟨hη, hlam, h2lam, hK_ge, hγ, hsm, hhet, _, h_eq, h_not⟩
  have hbdd : HasBoundedStochasticGrad ℱ μ quadClient (3 / 2) 1 0 0 1 unitBasisVec 0
      (fun t i k _ ↦ detQuadGrad1 t i k) (fun t i k _ ↦ detQuadGrad2 t i k) := by
    refine ⟨le_rfl, fun t i k _ ↦ ?_⟩
    refine ⟨stronglyMeasurable_const, stronglyMeasurable_const, memLp_const _, memLp_const _,
      ?_, ?_, ?_, ?_⟩
    · rw [condExp_const (ℱ.le _) (detQuadGrad1 t i k)]
      exact Filter.Eventually.of_forall fun _ ↦ detQuadGrad1_apply t i k
    · simp_rw [stochLocal_apply, ← detQuadGrad1_apply, sub_self, norm_zero, zero_pow two_ne_zero]
      rw [condExp_const (ℱ.le _) (0 : ℝ)]
    · simp_rw [stochExtraPoint_apply, ← detQuadGrad2_apply, sub_self]
      rw [condExp_const (ℱ.le _) (0 : EuclideanSpace ℝ (Fin 1))]
      rfl
    · simp_rw [stochExtraPoint_apply, ← detQuadGrad2_apply, sub_self, norm_zero,
        zero_pow two_ne_zero]
      rw [condExp_const (ℱ.le _) (0 : ℝ)]
  refine ⟨hη, hlam, h2lam, hK_ge, Nat.one_pos, hγ, hprob, hsm, hhet, hbdd, ?_, ?_⟩
  · intro h_ae
    have h_ce1 : μ[fun ω' ↦ ‖(1 : ℝ)⁻¹ • ∑ i : Fin 1,
        stochProxControl (3 / 2) 1 0 1 unitBasisVec (fun t i k _ ↦ detQuadGrad1 t i k)
          (fun t i k _ ↦ detQuadGrad2 t i k) 2 i ω'‖ ^ 2 | ℱ (1 * 1)] =
        fun _ ↦ ‖(1 : ℝ)⁻¹ • ∑ i : Fin 1,
          fedSpeedProxControl (3 / 2) 1 0 1 unitBasisVec detQuadGrad1 detQuadGrad2 2 i‖ ^ 2 := by
      simp only [stochProxControl_apply]
      exact condExp_const (μ := μ) (E := ℝ) (ℱ.le _) _
    have h_ce2 : μ[fun ω' ↦ ‖stochRoundQuasiAvg (3 / 2) 1 0 1
        (fun t i k _ ↦ detQuadGrad1 t i k) (fun t i k _ ↦ detQuadGrad2 t i k) 1 ω'‖ ^ 2 |
        ℱ (1 * 1)] =
        fun _ ↦ ‖(1 : ℝ)⁻¹ • ∑ i : Fin 1, ∑ k ∈ Finset.range 1,
          (proxWeight (3 / 2) 1 1 k / proxWeightSum (3 / 2) 1 1) •
            quasiGrad 0 detQuadGrad1 detQuadGrad2 1 i k‖ ^ 2 := by
      simp only [stochRoundQuasiAvg_apply, stochQuasiGrad_apply, Nat.cast_one]
      exact condExp_const (μ := μ) (E := ℝ) (ℱ.le _) _
    dsimp only at h_ae
    rw [h_ce1, h_ce2] at h_ae
    obtain ⟨_, hpt⟩ := h_ae.exists
    exact h_not (by simpa [one_div] using hpt)
  · intro h_int
    simp only [stochProxControl_apply, stochRoundQuasiAvg_apply, stochQuasiGrad_apply,
      integral_const, probReal_univ, one_smul] at h_int
    exact h_not (by simpa [one_div] using h_int)

/-! ### Discrepancy 2: Local-update variance constant in `\label{global_update}` -/

/-- Closed-loop two-coin base stochastic gradient sequence on `quadClient` at
`η_l = 1 / 100, lam = 1 / 100, α = 1, K = 1, x0 = 0`, adding Rademacher noise from `ω.1`. -/
@[expose] noncomputable def twoCoinGrad1 (ρ : ℝ) (ω : Bool × Bool) :
    ℕ → Fin 1 → ℕ → EuclideanSpace ℝ (Fin 1) :=
  oracleGrad1 (1 / 100) (1 / 100) 1 ρ 1 0
    (fun s i _ x ↦ gradient (quadClient i) x +
      if s = 0 then rademacherSign ω.1 • unitBasisVec else 0)
    (fun s i _ x ↦ gradient (quadClient i) x +
      if s = 0 then rademacherSign ω.2 • unitBasisVec else 0)
theorem twoCoinGrad1_def (ρ : ℝ) (ω : Bool × Bool) : twoCoinGrad1 ρ ω =
    oracleGrad1 (1 / 100) (1 / 100) 1 ρ 1 0
      (fun s i _ x ↦ gradient (quadClient i) x +
        if s = 0 then rademacherSign ω.1 • unitBasisVec else 0)
      (fun s i _ x ↦ gradient (quadClient i) x +
        if s = 0 then rademacherSign ω.2 • unitBasisVec else 0) := rfl

/-- Closed-loop two-coin perturbation stochastic gradient sequence on `quadClient` at
`η_l = 1 / 100, lam = 1 / 100, α = 1, K = 1, x0 = 0`, adding independent Rademacher noise `ω.2`. -/
@[expose] noncomputable def twoCoinGrad2 (ρ : ℝ) (ω : Bool × Bool) :
    ℕ → Fin 1 → ℕ → EuclideanSpace ℝ (Fin 1) :=
  oracleGrad2 (1 / 100) (1 / 100) 1 ρ 1 0
    (fun s i _ x ↦ gradient (quadClient i) x +
      if s = 0 then rademacherSign ω.1 • unitBasisVec else 0)
    (fun s i _ x ↦ gradient (quadClient i) x +
      if s = 0 then rademacherSign ω.2 • unitBasisVec else 0)
theorem twoCoinGrad2_def (ρ : ℝ) (ω : Bool × Bool) : twoCoinGrad2 ρ ω =
    oracleGrad2 (1 / 100) (1 / 100) 1 ρ 1 0
      (fun s i _ x ↦ gradient (quadClient i) x +
        if s = 0 then rademacherSign ω.1 • unitBasisVec else 0)
      (fun s i _ x ↦ gradient (quadClient i) x +
        if s = 0 then rademacherSign ω.2 • unitBasisVec else 0) := rfl

@[simp, grind =] theorem twoCoinGrad1_apply (ρ : ℝ) (ω : Bool × Bool) (s : ℕ) (i : Fin 1) (k : ℕ) :
    twoCoinGrad1 ρ ω s i k = gradient (quadClient i)
      (fedSpeedLocal (1 / 100) (1 / 100) 1 1 0 (twoCoinGrad1 ρ ω) (twoCoinGrad2 ρ ω) s i k) +
      if s = 0 then rademacherSign ω.1 • unitBasisVec else 0 :=
  oracleGrad1_def (1 / 100) (1 / 100) 1 ρ 1 0 _ _ s i k
@[simp, grind =] theorem twoCoinGrad2_apply (ρ : ℝ) (ω : Bool × Bool) (s : ℕ) (i : Fin 1) (k : ℕ) :
    twoCoinGrad2 ρ ω s i k = gradient (quadClient i)
      (fedSpeedExtraPoint (1 / 100) (1 / 100) 1 ρ 1 0 (twoCoinGrad1 ρ ω) (twoCoinGrad2 ρ ω) s i k) +
      if s = 0 then rademacherSign ω.2 • unitBasisVec else 0 :=
  oracleGrad2_def (1 / 100) (1 / 100) 1 ρ 1 0 _ _ s i k

/-- Closed-loop single-coin base stochastic gradient sequence sharing mini-batch coin `b`. -/
@[expose] noncomputable def oneCoinGrad1 (ρ : ℝ) (b : Bool) :
    ℕ → Fin 1 → ℕ → EuclideanSpace ℝ (Fin 1) := twoCoinGrad1 ρ (b, b)
theorem oneCoinGrad1_def (ρ : ℝ) (b : Bool) : oneCoinGrad1 ρ b = twoCoinGrad1 ρ (b, b) := rfl
@[simp, grind =] theorem oneCoinGrad1_apply (ρ : ℝ) (b : Bool) (s : ℕ) (i : Fin 1) (k : ℕ) :
    oneCoinGrad1 ρ b s i k = twoCoinGrad1 ρ (b, b) s i k := rfl

/-- Closed-loop single-coin perturbation stochastic gradient sequence sharing mini-batch `b`. -/
@[expose] noncomputable def oneCoinGrad2 (ρ : ℝ) (b : Bool) :
    ℕ → Fin 1 → ℕ → EuclideanSpace ℝ (Fin 1) := twoCoinGrad2 ρ (b, b)
theorem oneCoinGrad2_def (ρ : ℝ) (b : Bool) : oneCoinGrad2 ρ b = twoCoinGrad2 ρ (b, b) := rfl
@[simp, grind =] theorem oneCoinGrad2_apply (ρ : ℝ) (b : Bool) (s : ℕ) (i : Fin 1) (k : ℕ) :
    oneCoinGrad2 ρ b s i k = twoCoinGrad2 ρ (b, b) s i k := rfl

private lemma proxControl_twoCoin_round_zero (ρ : ℝ) (ω : Bool × Bool) :
    fedSpeedProxControl (1 / 100) (1 / 100) 1 1 0 (twoCoinGrad1 ρ ω) (twoCoinGrad2 ρ ω) 1 0 =
      (ρ * rademacherSign ω.1 + rademacherSign ω.2) • unitBasisVec := by
  have hγ : proxWeightSum (1 / 100) (1 / 100) 1 = 1 := by rw [proxWeightSum_eq]; norm_num
  rw [fedSpeedProxControl_succ_eq, Finset.sum_range_one, hγ, fedSpeedProxControl_zero, smul_zero,
    zero_add, proxWeight_succ_self]
  simp [quasiGrad_apply, twoCoinGrad2_apply, fedSpeedExtraPoint_apply, twoCoinGrad1_apply,
    smul_smul, add_smul]

/-- Counterexample witness on `twoCoinMeasure` (`Bool × Bool`, independent base and ascent
mini-batches): at `x0 = 0`, `η_l = lam = 1 / 100`, `K = 1`, `α = 1`, `ρ = 1 / √6`, `L = 1`,
`σ_g = 0`, `σ_l = 1`, both gradient queries are conditionally unbiased with unit variance, yet
`E‖ĝ_0^0‖^2 = 7 / 6 > 1` makes the claimed local-update bound evaluate to `-P / 6 < 0 = LHS`. -/
theorem counterexample_local_update_variance_two_coin :
    let η_l : ℝ := 1 / 100
    let lam : ℝ := 1 / 100
    let ρ : ℝ := 1 / Real.sqrt 6
    let γ := proxWeightSum η_l lam 1
    let P := (1 - 24 * lam ^ 2 * (1 : ℝ) ^ 2 * (1 - 2 * γ) ^ 2 / γ ^ 2)⁻¹
    let xLoc := fun ω ↦ fedSpeedLocal η_l lam 1 1 0 (twoCoinGrad1 ρ ω) (twoCoinGrad2 ρ ω) 0 0 0
    let xExt := fun ω ↦
      fedSpeedExtraPoint η_l lam 1 ρ 1 0 (twoCoinGrad1 ρ ω) (twoCoinGrad2 ρ ω) 0 0 0
    let gHatPrev := fun ω ↦
      fedSpeedProxControl η_l lam 1 1 0 (twoCoinGrad1 ρ ω) (twoCoinGrad2 ρ ω) 0 0
    let gHatCurr := fun ω ↦
      fedSpeedProxControl η_l lam 1 1 0 (twoCoinGrad1 ρ ω) (twoCoinGrad2 ρ ω) 1 0
    let z0 := fun ω ↦ zSeq η_l lam 1 1 0 (twoCoinGrad1 ρ ω) (twoCoinGrad2 ρ ω) 0
    let lhs := ∫ ω, ‖gHatPrev ω‖ ^ 2 ∂twoCoinMeasure
    let rhs := (P / γ) * (lhs - ∫ ω, ‖gHatCurr ω‖ ^ 2 ∂twoCoinMeasure) +
      24 * P * (1 : ℝ) ^ 2 * ((proxWeight η_l lam 1 0 / γ) *
        ∫ ω, ‖xLoc ω - fedSpeedGlobal η_l lam 1 1 0 (twoCoinGrad1 ρ ω) (twoCoinGrad2 ρ ω) 0‖ ^ 2
          ∂twoCoinMeasure) +
      12 * P * (∫ ω, ‖gradient (TauCeti.finiteSumObj quadClient) (z0 ω)‖ ^ 2 ∂twoCoinMeasure) +
      P * (12 * (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2)
    0 < η_l ∧ η_l ≤ lam ∧ ρ ≤ 1 / (Real.sqrt 6 * 1 * 1) ∧ 0 < P ∧
      IsProbabilityMeasure twoCoinMeasure ∧
      IsSmoothClientFamily 1 quadClient ∧ HasBoundedHeterogeneity 0 quadClient ∧
      (∫ ω, (twoCoinGrad1 ρ ω 0 0 0 - gradient (quadClient 0) (xLoc ω)) ∂twoCoinMeasure = 0) ∧
      (∀ b1 : Bool, (2 : ℝ)⁻¹ • ∑ b2 : Bool,
        (twoCoinGrad2 ρ (b1, b2) 0 0 0 - gradient (quadClient 0) (xExt (b1, b2))) = 0) ∧
      (∫ ω, ‖twoCoinGrad1 ρ ω 0 0 0 - gradient (quadClient 0) (xLoc ω)‖ ^ 2 ∂twoCoinMeasure = 1) ∧
      (∫ ω, ‖twoCoinGrad2 ρ ω 0 0 0 - gradient (quadClient 0) (xExt ω)‖ ^ 2 ∂twoCoinMeasure = 1) ∧
      (∫ ω, ‖gHatCurr ω‖ ^ 2 ∂twoCoinMeasure = 7 / 6) ∧
      lhs = 0 ∧ rhs = -P / 6 ∧ ¬ (lhs ≤ rhs) := by
  set ρ : ℝ := 1 / Real.sqrt 6
  have hγ : proxWeightSum (1 / 100) (1 / 100) 1 = 1 := by rw [proxWeightSum_eq]; norm_num
  have hρ_sq : ρ ^ 2 = 1 / 6 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hP_pos : 0 < (1 - 24 * (1 / 100 : ℝ) ^ 2 * (1 : ℝ) ^ 2 *
      (1 - 2 * proxWeightSum (1 / 100) (1 / 100) 1) ^ 2 /
        proxWeightSum (1 / 100) (1 / 100) 1 ^ 2)⁻¹ := by rw [hγ]; norm_num
  have hcurr : ∫ ω, ‖fedSpeedProxControl (1 / 100) (1 / 100) 1 1 0
      (twoCoinGrad1 ρ ω) (twoCoinGrad2 ρ ω) 1 0‖ ^ 2 ∂twoCoinMeasure = 7 / 6 := by
    rw [integral_twoCoinMeasure_eq_avg]
    simp only [proxControl_twoCoin_round_zero, norm_smul_unitBasisVec_sq, Fintype.sum_prod_type,
      Fintype.sum_bool, rademacherSign_true, rademacherSign_false, smul_eq_mul]
    nlinarith [hρ_sq]
  have hlhs : ∫ ω, ‖fedSpeedProxControl (1 / 100) (1 / 100) 1 1 0
      (twoCoinGrad1 ρ ω) (twoCoinGrad2 ρ ω) 0 0‖ ^ 2 ∂twoCoinMeasure = 0 := by simp
  have hxloc : ∫ ω, ‖fedSpeedLocal (1 / 100) (1 / 100) 1 1 0
      (twoCoinGrad1 ρ ω) (twoCoinGrad2 ρ ω) 0 0 0 - fedSpeedGlobal (1 / 100) (1 / 100) 1 1 0
        (twoCoinGrad1 ρ ω) (twoCoinGrad2 ρ ω) 0‖ ^ 2 ∂twoCoinMeasure = 0 := by simp
  have hz0 : ∫ ω, ‖gradient (TauCeti.finiteSumObj quadClient)
      (zSeq (1 / 100) (1 / 100) 1 1 0 (twoCoinGrad1 ρ ω) (twoCoinGrad2 ρ ω) 0)‖ ^ 2
      ∂twoCoinMeasure = 0 := by simp
  refine ⟨by norm_num, le_rfl, by simp [ρ], hP_pos, isProbabilityMeasure_twoCoinMeasure,
    isSmoothClientFamily_quadClient, hasBoundedHeterogeneity_quadClient, ?_, ?_, ?_, ?_,
    hcurr, hlhs, ?_, ?_⟩
  · rw [integral_twoCoinMeasure_eq_avg]
    simp [twoCoinGrad1_apply, Fintype.sum_prod_type]
  · intro b1; simp [twoCoinGrad2_apply]
  · rw [integral_twoCoinMeasure_eq_avg]
    simp only [twoCoinGrad1_apply, ↓reduceIte, add_sub_cancel_left, norm_smul_unitBasisVec_sq,
      sq_rademacherSign, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    norm_num
  · rw [integral_twoCoinMeasure_eq_avg]
    simp only [twoCoinGrad2_apply, ↓reduceIte, add_sub_cancel_left, norm_smul_unitBasisVec_sq,
      sq_rademacherSign, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    norm_num
  · dsimp only; rw [hlhs, hcurr, hxloc, hz0, hγ]; ring
  · dsimp only; rw [hlhs, hcurr, hxloc, hz0, hγ]; linarith [hP_pos]

/-- Two-stage filtration on `Bool × Bool`: trivial `⊥` before round `0` (`n = 0`) and full
discrete `⊤` from step `1` onward (`n ≥ 1`). -/
@[expose] def twoCoinFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)) where
  seq
    | 0 => ⊥
    | _ + 1 => ⊤
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ i =>
      cases j with
      | zero => exact (Nat.not_succ_le_zero i hij).elim
      | succ _ => exact le_rfl
  le' i := by
    cases i with
    | zero => exact bot_le
    | succ _ => exact fun _ _ ↦ MeasurableSet.of_discrete

@[simp, grind =] theorem twoCoinFiltration_zero : twoCoinFiltration 0 = ⊥ := rfl
@[simp, grind =] theorem twoCoinFiltration_succ (n : ℕ) : twoCoinFiltration (n + 1) = ⊤ := rfl

/-- For every `ρ : ℝ`, `(twoCoinGrad1 ρ, twoCoinGrad2 ρ)` satisfies `HasBoundedStochasticGrad` on
`(Bool × Bool, twoCoinMeasure)` with `twoCoinFiltration`, `quadClient`, `η_l = lam = 1 / 100`,
`α = 1`, `K = 1`, `x0 = 0`, and `σ_l = 1`. -/
theorem hasBoundedStochasticGrad_twoCoin (ρ : ℝ) :
    HasBoundedStochasticGrad twoCoinFiltration twoCoinMeasure quadClient
      (1 / 100) (1 / 100) 1 ρ 1 0 1
      (fun s i k ω ↦ twoCoinGrad1 ρ ω s i k) (fun s i k ω ↦ twoCoinGrad2 ρ ω s i k) := by
  have : IsProbabilityMeasure twoCoinMeasure := isProbabilityMeasure_twoCoinMeasure
  refine ⟨zero_le_one, fun t i k hk ↦ ?_⟩
  obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have hm_top : ∀ f : Bool × Bool → EuclideanSpace ℝ (Fin 1),
      StronglyMeasurable[(⊤ : MeasurableSpace (Bool × Bool))] f := fun f ↦
    let sf : @SimpleFunc (Bool × Bool) ⊤ (EuclideanSpace ℝ (Fin 1)) :=
      @SimpleFunc.mk (Bool × Bool) ⊤ (EuclideanSpace ℝ (Fin 1)) f (fun _ ↦ trivial)
        (Set.toFinite _)
    ⟨fun _ ↦ sf, fun _ ↦ tendsto_const_nhds⟩
  have hm1 : ∀ f : Bool × Bool → EuclideanSpace ℝ (Fin 1),
      StronglyMeasurable[twoCoinFiltration (t * 1 + 0 + 1)] f := fun f ↦ by
    rw [twoCoinFiltration_succ]
    exact hm_top f
  have h1_0 : ∀ ω, twoCoinGrad1 ρ ω 0 0 0 = rademacherSign ω.1 • unitBasisVec := fun ω ↦ by
    simp [twoCoinGrad1_apply]
  have h2_0 : ∀ ω, twoCoinGrad2 ρ ω 0 0 0 - gradient (quadClient 0)
      (stochExtraPoint (1 / 100) (1 / 100) 1 ρ 1 0
        (fun s i k ω' ↦ twoCoinGrad1 ρ ω' s i k)
        (fun s i k ω' ↦ twoCoinGrad2 ρ ω' s i k) 0 0 0 ω) =
      rademacherSign ω.2 • unitBasisVec := fun ω ↦ by
    rw [stochExtraPoint_apply, twoCoinGrad2_apply,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), add_sub_cancel_left]
  refine ⟨hm1 _, hm1 _, MemLp.of_discrete, MemLp.of_discrete, ?_, ?_, ?_, ?_⟩
  · cases t with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero, twoCoinFiltration_zero, condExp_bot]
      simp_rw [h1_0, stochLocal_apply, fedSpeedLocal_zero, fedSpeedGlobal_zero,
        gradient_quadClient, integral_twoCoinMeasure_eq_avg, Fintype.sum_prod_type,
        Fintype.sum_bool, rademacherSign_true, rademacherSign_false]
      exact Filter.Eventually.of_forall fun _ ↦ by module
    | succ s =>
      have h1_succ : ∀ ω, twoCoinGrad1 ρ ω (s + 1) 0 0 = gradient (quadClient 0)
          (stochLocal (1 / 100) (1 / 100) 1 1 0
            (fun s i k ω' ↦ twoCoinGrad1 ρ ω' s i k)
            (fun s i k ω' ↦ twoCoinGrad2 ρ ω' s i k) (s + 1) 0 0 ω) := fun ω ↦ by
        rw [stochLocal_apply, twoCoinGrad1_apply,
          ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero s h).elim), add_zero]
      rw [mul_one, add_zero, twoCoinFiltration_succ,
        condExp_of_stronglyMeasurable (fun _ _ ↦ MeasurableSet.of_discrete) (hm_top _)
          ((MemLp.of_discrete : MemLp _ 2 twoCoinMeasure).integrable one_le_two)]
      exact Filter.Eventually.of_forall h1_succ
  · cases t with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero, twoCoinFiltration_zero, condExp_bot]
      simp_rw [h1_0, stochLocal_apply, fedSpeedLocal_zero, fedSpeedGlobal_zero,
        gradient_quadClient, sub_zero, norm_smul_unitBasisVec_sq, sq_rademacherSign,
        integral_const, probReal_univ, one_smul]
      exact Filter.Eventually.of_forall fun _ ↦ by norm_num
    | succ s =>
      have h1_s : ∀ ω, twoCoinGrad1 ρ ω (s + 1) 0 0 - gradient (quadClient 0)
          (stochLocal (1 / 100) (1 / 100) 1 1 0
            (fun s i k ω' ↦ twoCoinGrad1 ρ ω' s i k)
            (fun s i k ω' ↦ twoCoinGrad2 ρ ω' s i k) (s + 1) 0 0 ω) = 0 := fun ω ↦ by
        rw [stochLocal_apply, twoCoinGrad1_apply,
          ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero s h).elim), add_zero, sub_self]
      rw [mul_one, add_zero, twoCoinFiltration_succ]
      simp_rw [h1_s, norm_zero, zero_pow two_ne_zero]
      rw [condExp_const (fun _ _ ↦ MeasurableSet.of_discrete) (0 : ℝ)]
      exact Filter.Eventually.of_forall fun _ ↦ by norm_num
  · cases t with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero, twoCoinFiltration_zero, condExp_bot]
      simp_rw [h2_0, integral_twoCoinMeasure_eq_avg, Fintype.sum_prod_type, Fintype.sum_bool,
        rademacherSign_true, rademacherSign_false]
      simp only [one_smul, neg_smul, add_neg_cancel, add_zero, smul_zero]
      rfl
    | succ s =>
      have h2_s : ∀ ω, twoCoinGrad2 ρ ω (s + 1) 0 0 - gradient (quadClient 0)
          (stochExtraPoint (1 / 100) (1 / 100) 1 ρ 1 0
            (fun s i k ω' ↦ twoCoinGrad1 ρ ω' s i k)
            (fun s i k ω' ↦ twoCoinGrad2 ρ ω' s i k) (s + 1) 0 0 ω) = 0 := fun ω ↦ by
        rw [stochExtraPoint_apply, twoCoinGrad2_apply,
          ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero s h).elim), add_zero, sub_self]
      rw [mul_one, add_zero, twoCoinFiltration_succ]
      simp_rw [h2_s]
      rw [condExp_const (fun _ _ ↦ MeasurableSet.of_discrete) (0 : EuclideanSpace ℝ (Fin 1))]
      rfl
  · cases t with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero, twoCoinFiltration_zero, condExp_bot]
      simp_rw [h2_0, norm_smul_unitBasisVec_sq, sq_rademacherSign, integral_const,
        probReal_univ, one_smul]
      exact Filter.Eventually.of_forall fun _ ↦ by norm_num
    | succ s =>
      have h2_s : ∀ ω, twoCoinGrad2 ρ ω (s + 1) 0 0 - gradient (quadClient 0)
          (stochExtraPoint (1 / 100) (1 / 100) 1 ρ 1 0
            (fun s i k ω' ↦ twoCoinGrad1 ρ ω' s i k)
            (fun s i k ω' ↦ twoCoinGrad2 ρ ω' s i k) (s + 1) 0 0 ω) = 0 := fun ω ↦ by
        rw [stochExtraPoint_apply, twoCoinGrad2_apply,
          ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero s h).elim), add_zero, sub_self]
      rw [mul_one, add_zero, twoCoinFiltration_succ]
      simp_rw [h2_s, norm_zero, zero_pow two_ne_zero]
      rw [condExp_const (fun _ _ ↦ MeasurableSet.of_discrete) (0 : ℝ)]
      exact Filter.Eventually.of_forall fun _ ↦ by norm_num

/-- Filtered conditional-expectation and integral counterexample to `\label{global_update}`'s
`P * (12 * σ_g ^ 2 + σ_l ^ 2)` bound: on `(Bool × Bool, twoCoinMeasure)` with
`twoCoinFiltration`, `quadClient` (`L = 1`, `σ_g = 0`), `σ_l = 1`, `η_l = lam = 1 / 100`, `K = 1`,
`α = 1`, `ρ = 1 / √6`, all smoothness, heterogeneity, `HasBoundedStochasticGrad`, and step-size
hypotheses hold, while both the `condExp` (`≤ᵐ[twoCoinMeasure]`) and integral inequalities fail
at `t = 0` (`0` vs. `-P / 6`). -/
theorem counterexample_local_update_variance_filtered :
    let η_l : ℝ := 1 / 100
    let lam : ℝ := 1 / 100
    let α : ℝ := 1
    let ρ : ℝ := 1 / Real.sqrt 6
    let K : ℕ := 1
    let L : ℝ := 1
    let σ_g : ℝ := 0
    let σ_l : ℝ := 1
    let γ := proxWeightSum η_l lam K
    let P := (1 - 24 * lam ^ 2 * L ^ 2 * (1 - 2 * γ) ^ 2 / γ ^ 2)⁻¹
    let g1 := fun s i k ω ↦ twoCoinGrad1 ρ ω s i k
    let g2 := fun s i k ω ↦ twoCoinGrad2 ρ ω s i k
    let xLoc := stochLocal η_l lam α K 0 g1 g2
    let xGlob := stochGlobal η_l lam α K 0 g1 g2
    let gHat := stochProxControl η_l lam α K 0 g1 g2
    let zIt := stochZSeq η_l lam α K 0 g1 g2
    0 < η_l ∧ η_l ≤ lam ∧ 0 < K ∧ 0 ≤ α ∧ α ≤ 1 ∧ α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 6 ∧
      ρ ≤ 1 / (Real.sqrt 6 * α * L) ∧ 24 * lam ^ 2 * L ^ 2 * (1 - 2 * γ) ^ 2 / γ ^ 2 < 1 ∧
      0 < P ∧ IsProbabilityMeasure twoCoinMeasure ∧
      IsSmoothClientFamily L quadClient ∧ HasBoundedHeterogeneity σ_g quadClient ∧
      HasBoundedStochasticGrad twoCoinFiltration twoCoinMeasure quadClient
        η_l lam α ρ K 0 σ_l g1 g2 ∧
      ¬ ((fun ω ↦ (1 : ℝ)⁻¹ * ∑ i : Fin 1, ‖gHat 0 i ω‖ ^ 2) ≤ᵐ[twoCoinMeasure] fun ω ↦
        (P / γ) * ((1 : ℝ)⁻¹ * ∑ i : Fin 1, (‖gHat 0 i ω‖ ^ 2 -
            twoCoinMeasure[fun ω' ↦ ‖gHat 1 i ω'‖ ^ 2 | twoCoinFiltration (0 * K)] ω)) +
        24 * P * L ^ 2 * ((1 : ℝ)⁻¹ * ∑ i : Fin 1, ∑ k ∈ Finset.range K,
            (proxWeight η_l lam K k / γ) *
              twoCoinMeasure[fun ω' ↦ ‖xLoc 0 i k ω' - xGlob 0 ω'‖ ^ 2 |
                twoCoinFiltration (0 * K)] ω) +
        12 * P * ‖gradient (TauCeti.finiteSumObj quadClient) (zIt 0 ω)‖ ^ 2 +
        P * (12 * σ_g ^ 2 + σ_l ^ 2)) ∧
      ¬ ((1 : ℝ)⁻¹ * ∑ i : Fin 1, ∫ ω, ‖gHat 0 i ω‖ ^ 2 ∂twoCoinMeasure ≤
        (P / γ) * ((1 : ℝ)⁻¹ * ∑ i : Fin 1,
          (∫ ω, ‖gHat 0 i ω‖ ^ 2 ∂twoCoinMeasure - ∫ ω, ‖gHat 1 i ω‖ ^ 2 ∂twoCoinMeasure)) +
        24 * P * L ^ 2 * ((1 : ℝ)⁻¹ * ∑ i : Fin 1, ∑ k ∈ Finset.range K,
          (proxWeight η_l lam K k / γ) * ∫ ω, ‖xLoc 0 i k ω - xGlob 0 ω‖ ^ 2 ∂twoCoinMeasure) +
        12 * P * ∫ ω, ‖gradient (TauCeti.finiteSumObj quadClient) (zIt 0 ω)‖ ^ 2
          ∂twoCoinMeasure +
        P * (12 * σ_g ^ 2 + σ_l ^ 2)) := by
  have : IsProbabilityMeasure twoCoinMeasure := isProbabilityMeasure_twoCoinMeasure
  have h2 := counterexample_local_update_variance_two_coin
  dsimp only at h2
  rcases h2 with ⟨hη, hle, hρ_le, hP_pos, hprob, hsm, hhet, _, _, _, _, hcurr, hlhs, _, h_not⟩
  have hγ : proxWeightSum (1 / 100) (1 / 100) 1 = 1 := by rw [proxWeightSum_eq]; norm_num
  have hρ_sq : (1 / Real.sqrt 6) ^ 2 = 1 / 6 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hD : 24 * (1 / 100 : ℝ) ^ 2 * (1 : ℝ) ^ 2 *
      (1 - 2 * proxWeightSum (1 / 100) (1 / 100) 1) ^ 2 /
        proxWeightSum (1 / 100) (1 / 100) 1 ^ 2 < 1 := by rw [hγ]; norm_num
  refine ⟨hη, hle, Nat.one_pos, zero_le_one, le_rfl, by nlinarith [hρ_sq], hρ_le, hD, hP_pos,
    hprob, hsm, hhet, hasBoundedStochasticGrad_twoCoin (1 / Real.sqrt 6), ?_, ?_⟩
  · intro h_ae
    simp only [Nat.zero_mul, twoCoinFiltration_zero, condExp_bot, Fin.sum_univ_one,
      Finset.sum_range_one, inv_one, one_mul, stochProxControl_apply, stochLocal_apply,
      stochGlobal_apply, stochZSeq_apply, fedSpeedProxControl_zero, fedSpeedLocal_zero,
      fedSpeedGlobal_zero, zSeq_zero, gradient_finiteSumObj_quadClient, norm_zero,
      zero_pow two_ne_zero, sub_self, integral_zero] at h_ae
    obtain ⟨_, hpt⟩ := h_ae.exists
    rw [hcurr, hγ] at hpt
    linarith [hP_pos]
  · intro h_int
    simp only [Fin.sum_univ_one, Finset.sum_range_one, inv_one, one_mul,
      stochProxControl_apply, stochLocal_apply, stochGlobal_apply, stochZSeq_apply,
      fedSpeedProxControl_zero, fedSpeedLocal_zero, fedSpeedGlobal_zero, zSeq_zero,
      gradient_finiteSumObj_quadClient, norm_zero, zero_pow two_ne_zero, sub_self,
      integral_zero] at h_int
    rw [hcurr, hγ] at h_int
    linarith [hP_pos]

/-- Counterexample witness on `oneCoinMeasure` (`Bool`, shared mini-batch between base and
perturbed evaluations): at `x0 = 0`, `η_l = lam = 1 / 100`, `K = 1`, `α = 1`, `ρ = 1 / √6`,
both point-wise stochastic gradients are unbiased with unit variance, yet
`E‖ĝ_0^0‖^2 = (1 + 1 / √6)^2 > 1` makes the claimed right-hand side strictly negative. -/
theorem counterexample_local_update_variance_one_coin :
    let η_l : ℝ := 1 / 100
    let lam : ℝ := 1 / 100
    let ρ : ℝ := 1 / Real.sqrt 6
    let γ := proxWeightSum η_l lam 1
    let P := (1 - 24 * lam ^ 2 * (1 : ℝ) ^ 2 * (1 - 2 * γ) ^ 2 / γ ^ 2)⁻¹
    let xLoc := fun b ↦ fedSpeedLocal η_l lam 1 1 0 (oneCoinGrad1 ρ b) (oneCoinGrad2 ρ b) 0 0 0
    let xExt := fun b ↦
      fedSpeedExtraPoint η_l lam 1 ρ 1 0 (oneCoinGrad1 ρ b) (oneCoinGrad2 ρ b) 0 0 0
    let gHatPrev := fun b ↦
      fedSpeedProxControl η_l lam 1 1 0 (oneCoinGrad1 ρ b) (oneCoinGrad2 ρ b) 0 0
    let gHatCurr := fun b ↦
      fedSpeedProxControl η_l lam 1 1 0 (oneCoinGrad1 ρ b) (oneCoinGrad2 ρ b) 1 0
    let z0 := fun b ↦ zSeq η_l lam 1 1 0 (oneCoinGrad1 ρ b) (oneCoinGrad2 ρ b) 0
    let lhs := ∫ b, ‖gHatPrev b‖ ^ 2 ∂oneCoinMeasure
    let rhs := (P / γ) * (lhs - ∫ b, ‖gHatCurr b‖ ^ 2 ∂oneCoinMeasure) +
      24 * P * (1 : ℝ) ^ 2 * ((proxWeight η_l lam 1 0 / γ) *
        ∫ b, ‖xLoc b - fedSpeedGlobal η_l lam 1 1 0 (oneCoinGrad1 ρ b) (oneCoinGrad2 ρ b) 0‖ ^ 2
          ∂oneCoinMeasure) +
      12 * P * (∫ b, ‖gradient (TauCeti.finiteSumObj quadClient) (z0 b)‖ ^ 2 ∂oneCoinMeasure) +
      P * (12 * (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2)
    IsProbabilityMeasure oneCoinMeasure ∧
      (∫ b, (oneCoinGrad1 ρ b 0 0 0 - gradient (quadClient 0) (xLoc b)) ∂oneCoinMeasure = 0) ∧
      (∫ b, (oneCoinGrad2 ρ b 0 0 0 - gradient (quadClient 0) (xExt b)) ∂oneCoinMeasure = 0) ∧
      (∫ b, ‖oneCoinGrad1 ρ b 0 0 0 - gradient (quadClient 0) (xLoc b)‖ ^ 2 ∂oneCoinMeasure = 1) ∧
      (∫ b, ‖oneCoinGrad2 ρ b 0 0 0 - gradient (quadClient 0) (xExt b)‖ ^ 2 ∂oneCoinMeasure = 1) ∧
      (∫ b, ‖gHatCurr b‖ ^ 2 ∂oneCoinMeasure = (1 + ρ) ^ 2) ∧
      lhs = 0 ∧ rhs < 0 ∧ ¬ (lhs ≤ rhs) := by
  set ρ : ℝ := 1 / Real.sqrt 6
  have hγ : proxWeightSum (1 / 100) (1 / 100) 1 = 1 := by rw [proxWeightSum_eq]; norm_num
  have hρ_pos : 0 < ρ := by positivity
  have hP_pos : 0 < (1 - 24 * (1 / 100 : ℝ) ^ 2 * (1 : ℝ) ^ 2 *
      (1 - 2 * proxWeightSum (1 / 100) (1 / 100) 1) ^ 2 /
        proxWeightSum (1 / 100) (1 / 100) 1 ^ 2)⁻¹ := by rw [hγ]; norm_num
  have hcurr : ∫ b, ‖fedSpeedProxControl (1 / 100) (1 / 100) 1 1 0
      (oneCoinGrad1 ρ b) (oneCoinGrad2 ρ b) 1 0‖ ^ 2 ∂oneCoinMeasure = (1 + ρ) ^ 2 := by
    rw [integral_oneCoinMeasure_eq_avg]
    simp only [oneCoinGrad1_def, oneCoinGrad2_def, proxControl_twoCoin_round_zero,
      norm_smul_unitBasisVec_sq, rademacherSign_true, rademacherSign_false, smul_eq_mul]; ring
  have hlhs : ∫ b, ‖fedSpeedProxControl (1 / 100) (1 / 100) 1 1 0
      (oneCoinGrad1 ρ b) (oneCoinGrad2 ρ b) 0 0‖ ^ 2 ∂oneCoinMeasure = 0 := by simp
  have hxloc : ∫ b, ‖fedSpeedLocal (1 / 100) (1 / 100) 1 1 0
      (oneCoinGrad1 ρ b) (oneCoinGrad2 ρ b) 0 0 0 - fedSpeedGlobal (1 / 100) (1 / 100) 1 1 0
        (oneCoinGrad1 ρ b) (oneCoinGrad2 ρ b) 0‖ ^ 2 ∂oneCoinMeasure = 0 := by simp
  have hz0 : ∫ b, ‖gradient (TauCeti.finiteSumObj quadClient)
      (zSeq (1 / 100) (1 / 100) 1 1 0 (oneCoinGrad1 ρ b) (oneCoinGrad2 ρ b) 0)‖ ^ 2
      ∂oneCoinMeasure = 0 := by simp
  refine ⟨isProbabilityMeasure_oneCoinMeasure, ?_, ?_, ?_, ?_, hcurr, hlhs, ?_, ?_⟩
  · rw [integral_oneCoinMeasure_eq_avg]; simp [oneCoinGrad1_def, twoCoinGrad1_apply]
  · rw [integral_oneCoinMeasure_eq_avg]; simp [oneCoinGrad2_def, twoCoinGrad2_apply]
  · rw [integral_oneCoinMeasure_eq_avg]; simp [oneCoinGrad1_def, twoCoinGrad1_apply]; norm_num
  · rw [integral_oneCoinMeasure_eq_avg]; simp [oneCoinGrad2_def, twoCoinGrad2_apply]; norm_num
  · dsimp only; rw [hlhs, hcurr, hxloc, hz0, hγ]; nlinarith
  · dsimp only; rw [hlhs, hcurr, hxloc, hz0, hγ]; nlinarith

end Papers.arxiv_2302_10429
