module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parikshit Hegde, Gustavo de Veciana, Aryan
   Mokhtari, "Network Adaptive Federated Learning: Congestion and Lossy Compression",
   arXiv:2301.04430 (v1), https://arxiv.org/abs/2301.04430. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
public import Papers.arxiv_2301_04430.FedCOMVLemmas

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi

/-!
# FedCOM-V Nonconvex Convergence Analysis and Stationary Round Complexity

Single-round expected objective descent, multi-round product-space FedCOM-V trajectory dynamics,
general step-size nonconvex descent, explicit adaptive learning-rate and integer local-step
schedules, ergodic and Markov-chain stationary round-complexity bounds, and `ErrorSuffStatAssump` /
`AsymptoticConvAssump` instantiation for `arXiv:2301.04430v1` under standard Lean axioms.

## Main declarations

- **Single-round descent and multi-round general nonconvex convergence**: `fedcomTrajMeasure`,
  `fedcomFinalModel`, `fedcomTrajectory`, `stronglyMeasurable_and_memLp_fedcomFinalModel`,
  `stronglyMeasurable_and_memLp_fedcomTrajectory`, `fedcom_single_round_descent`,
  `fedcom_nonconvex_general_bound`.
- **Explicit adaptive schedule and nonconvex rate**: `fedcomDeltaF`, `fedcomCEta`, `fedcomCGamma`,
  `fedcomTauSched`, `fedcomEtaSched`, `fedcomGammaSched`, `fedcomEtaSched_eq_of_exact_nat`,
  `fedcom_nonconvex_formal_bound`, `fedcom_nonconvex_formal_bound_exact_nat`.
- **Stationary round complexity, `ErrorSuffStatAssump` bridge, and non-vacuity**:
  `fedcomSuffStatMap`, `rmsClientNorm_vecMap_fedcomSuffStatMap`, `errorSuffStatAssump_fedcom`,
  `asymptoticConvAssump_fedcom`, `fedcomRoundCount`, `fedcom_ergodic_round_complexity`,
  `fedcom_stationary_round_complexity`, `exists_fedcom_nonvacuous_instance`.

## Source correspondence

- `th:fedcom_nonconvex_2`, `eq:fedcom_4_2` (`main.tex` L2445–2512): `fedcom_single_round_descent`,
  `fedcom_nonconvex_general_bound`.
- `th:fedcom_nonconvex_formal`, `eq:fedcom_round_bound`, `eq:th_fedcom_result`
  (`main.tex` L2514–2586): `fedcomDeltaF`, `fedcomCEta`, `fedcomCGamma`, `fedcomTauSched`,
  `fedcomEtaSched`, `fedcomGammaSched`, `fedcom_nonconvex_formal_bound`,
  `fedcom_nonconvex_formal_bound_exact_nat`.
- `sec:flaq`, `th:fedcom_informal` (`main.tex` L1063–1097, L2588): `fedcomSuffStatMap`,
  `errorSuffStatAssump_fedcom`, `asymptoticConvAssump_fedcom`, `fedcom_ergodic_round_complexity`,
  `fedcom_stationary_round_complexity`.

## Formalization notes

In `th:fedcom_nonconvex_formal` (`arXiv:2301.04430v1`), the local computation count is rounded to a
positive integer via `τ_n = max 1 ⌈(n + 1) / (2 c_η)⌉₊` with `η_n = 1 / (2 L τ_n)` (specializing to
`η_n = c_η / (L (n + 1))` with equality when `(n + 1) / (2 c_η)` is a positive integer), and the
stray factor `σ` in the second branch of Eq. (23) is omitted to match Eq. (25) in the paper's
proof; see `README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2301_04430

open Finset Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Single-Round Expected Objective Descent -/

section SingleRoundDescent
variable {d m τ : ℕ} {Z Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ]
  {μ_Z : Measure Z} {μ_Ξ : Measure Ξ} [IsProbabilityMeasure μ_Z] [IsProbabilityMeasure μ_Ξ]
  {L f_star σ q_max : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Single-round expected objective descent of FedCOM-V under the step-size bound
`2 * τ^2 * L^2 * η^2 + 2 * (q_max / m + 1) * η * γ * L * τ ≤ 1`. -/
theorem fedcom_single_round_descent
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg)
    (hquant : AdaptiveCompressorFamily μ_Ξ q_max quant)
    (hm : 0 < m) {η γ : ℝ} (hη : 0 ≤ η) (hγ : 0 ≤ γ)
    {q : Fin m → ℝ} (hq : q ∈ CompVecSet m q_max)
    (hstep : 2 * (τ : ℝ) ^ 2 * L ^ 2 * η ^ 2 +
      2 * (q_max / (m : ℝ) + 1) * η * γ * L * (τ : ℝ) ≤ 1)
    (w : EuclideanSpace ℝ (Fin d)) :
    let P := fedcomRoundMeasure μ_Z μ_Ξ m τ
    ∫ ω, f (fedcomNextModel sg quant η γ q w ω) ∂P - f w ≤
      -(η * γ * (τ : ℝ) / 2) * ‖grad_f w‖ ^ 2 +
        (L * (τ : ℝ) * η ^ 2 * γ / (m : ℝ)) *
          ((m : ℝ) * L * (τ : ℝ) * η + γ * (avgNormVariance q + 1)) * σ ^ 2 := by
  intro P
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnext_lp := (stronglyMeasurable_and_memLp_fedcomNextModel (τ := τ) hs hsg hquant η γ hq w).2
  have hsrv_lp := (stronglyMeasurable_and_memLp_fedcomServerComp (τ := τ) hs hsg hquant η hq w).2
  have hf_int := hs.integrable_comp hnext_lp
  have hin_int := integrable_inner_of_memLp (memLp_const (grad_f w)) hsrv_lp
  have hsq_int := integrable_sq_of_memLp hsrv_lp
  have h1 : Integrable (fun ω ↦ f w - (η * γ) * ⟪grad_f w, fedcomServerComp sg quant η q w ω⟫) P :=
    (integrable_const (f w)).sub (hin_int.const_mul (η * γ))
  have h2 : Integrable (fun ω ↦ f w - (η * γ) * ⟪grad_f w, fedcomServerComp sg quant η q w ω⟫ +
      ((η * γ) ^ 2 * L / 2) * ‖fedcomServerComp sg quant η q w ω‖ ^ 2) P :=
    h1.add (hsq_int.const_mul ((η * γ) ^ 2 * L / 2))
  have hdesc : ∫ ω, f (fedcomNextModel sg quant η γ q w ω) ∂P - f w ≤
      (η * γ) * (-(∫ ω, ⟪grad_f w, fedcomServerComp sg quant η q w ω⟫ ∂P)) +
        ((η * γ) ^ 2 * L / 2) * ∫ ω, ‖fedcomServerComp sg quant η q w ω‖ ^ 2 ∂P := by
    have hm_int := integral_mono hf_int h2 fun ω ↦ by
      have hsm := hs.smooth.apply_le_add_inner_add_div_norm_sq w
        (fedcomNextModel sg quant η γ q w ω)
      rw [show fedcomNextModel sg quant η γ q w ω - w =
          -((η * γ) • fedcomServerComp sg quant η q w ω) by simp [fedcomNextModel_apply]] at hsm
      rw [inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs] at hsm
      linarith
    rw [integral_add h1 (hsq_int.const_mul _), integral_sub (integrable_const _)
      (hin_int.const_mul _), integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_const_mul] at hm_int
    linarith
  let G (j : Fin m) : ℝ := ∑ b : Fin τ, ∫ ω, ‖fedcomTrueStepGrad grad_f sg η w ω j b‖ ^ 2 ∂P
  let S_G : ℝ := ∑ j : Fin m, G j
  have hL2 : ∫ ω, ‖fedcomServerComp sg quant η q w ω‖ ^ 2 ∂P ≤
      (2 * (τ : ℝ) / (m : ℝ)) * (q_max / (m : ℝ) + 1) * S_G +
        (avgNormVariance q + 1) * (2 * (τ : ℝ) * σ ^ 2 / (m : ℝ)) :=
    fedcom_serverComp_norm_sq_le (τ := τ) hs hsg hquant η hq w
  have hL3 : -(∫ ω, ⟪grad_f w, fedcomServerComp sg quant η q w ω⟫ ∂P) ≤
      (1 / (2 * (m : ℝ))) * ∑ j : Fin m, ∑ b : Fin τ,
        (-‖grad_f w‖ ^ 2 - (∫ ω, ‖fedcomTrueStepGrad grad_f sg η w ω j b‖ ^ 2 ∂P) +
          L ^ 2 * ∫ ω, ‖w - fedcomLocalModel sg η w ω j b.castSucc‖ ^ 2 ∂P) :=
    fedcom_neg_inner_grad_serverComp_le (τ := τ) hs hsg hquant η hq w
  have hSG_nn : 0 ≤ S_G :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hdrift_sum : ∑ j : Fin m, ∑ b : Fin τ,
      ∫ ω, ‖w - fedcomLocalModel sg η w ω j b.castSucc‖ ^ 2 ∂P ≤
      2 * η ^ 2 * (τ : ℝ) ^ 2 * S_G + 2 * (m : ℝ) * η ^ 2 * (τ : ℝ) ^ 2 * σ ^ 2 := by
    calc ∑ j : Fin m, ∑ b : Fin τ, ∫ ω, ‖w - fedcomLocalModel sg η w ω j b.castSucc‖ ^ 2 ∂P
        ≤ ∑ j : Fin m, ∑ _b : Fin τ, (2 * η ^ 2 * (τ : ℝ) * G j + 2 * η ^ 2 * (τ : ℝ) * σ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun b _ ↦
            fedcom_local_drift_sq_le hs hsg η w j b
      _ = 2 * η ^ 2 * (τ : ℝ) ^ 2 * S_G + 2 * (m : ℝ) * η ^ 2 * (τ : ℝ) ^ 2 * σ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [S_G]; ring
  have hL3' : -(∫ ω, ⟪grad_f w, fedcomServerComp sg quant η q w ω⟫ ∂P) ≤
      -((τ : ℝ) / 2) * ‖grad_f w‖ ^ 2 - (1 / (2 * (m : ℝ))) * S_G +
        (L ^ 2 / (2 * (m : ℝ))) * (2 * η ^ 2 * (τ : ℝ) ^ 2 * S_G +
          2 * (m : ℝ) * η ^ 2 * (τ : ℝ) ^ 2 * σ ^ 2) := by
    have hrew : (1 / (2 * (m : ℝ))) * ∑ j : Fin m, ∑ b : Fin τ,
        (-‖grad_f w‖ ^ 2 - (∫ ω, ‖fedcomTrueStepGrad grad_f sg η w ω j b‖ ^ 2 ∂P) +
          L ^ 2 * ∫ ω, ‖w - fedcomLocalModel sg η w ω j b.castSucc‖ ^ 2 ∂P) =
        -((τ : ℝ) / 2) * ‖grad_f w‖ ^ 2 - (1 / (2 * (m : ℝ))) * S_G +
          (L ^ 2 / (2 * (m : ℝ))) * ∑ j : Fin m, ∑ b : Fin τ,
            ∫ ω, ‖w - fedcomLocalModel sg η w ω j b.castSucc‖ ^ 2 ∂P := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      dsimp only [S_G, G]; field_simp [hm_pos.ne']
    rw [hrew] at hL3
    have hmul_d : (L ^ 2 / (2 * (m : ℝ))) * ∑ j : Fin m, ∑ b : Fin τ,
          ∫ ω, ‖w - fedcomLocalModel sg η w ω j b.castSucc‖ ^ 2 ∂P ≤
        (L ^ 2 / (2 * (m : ℝ))) * (2 * η ^ 2 * (τ : ℝ) ^ 2 * S_G +
          2 * (m : ℝ) * η ^ 2 * (τ : ℝ) ^ 2 * σ ^ 2) :=
      mul_le_mul_of_nonneg_left hdrift_sum (by positivity)
    linarith [hL3, hmul_d]
  have hcomb1 := mul_le_mul_of_nonneg_left hL3' (mul_nonneg hη hγ)
  have hcomb2 := mul_le_mul_of_nonneg_left hL2
    (div_nonneg (mul_nonneg (sq_nonneg (η * γ)) hs.hL_pos.le) zero_le_two)
  have hSG_drop : (-(η * γ / (2 * (m : ℝ))) *
      (1 - 2 * (τ : ℝ) ^ 2 * L ^ 2 * η ^ 2 -
        2 * (q_max / (m : ℝ) + 1) * η * γ * L * (τ : ℝ))) * S_G ≤ 0 := by
    refine mul_nonpos_of_nonpos_of_nonneg ?_ hSG_nn
    have h1_nn : 0 ≤ 1 - 2 * (τ : ℝ) ^ 2 * L ^ 2 * η ^ 2 -
        2 * (q_max / (m : ℝ) + 1) * η * γ * L * (τ : ℝ) := by linarith
    have h2_nn : 0 ≤ η * γ / (2 * (m : ℝ)) := div_nonneg (mul_nonneg hη hγ) (by positivity)
    nlinarith
  have halg : (η * γ) * (-((τ : ℝ) / 2) * ‖grad_f w‖ ^ 2 - (1 / (2 * (m : ℝ))) * S_G +
        (L ^ 2 / (2 * (m : ℝ))) * (2 * η ^ 2 * (τ : ℝ) ^ 2 * S_G +
          2 * (m : ℝ) * η ^ 2 * (τ : ℝ) ^ 2 * σ ^ 2)) +
      ((η * γ) ^ 2 * L / 2) * ((2 * (τ : ℝ) / (m : ℝ)) * (q_max / (m : ℝ) + 1) * S_G +
        (avgNormVariance q + 1) * (2 * (τ : ℝ) * σ ^ 2 / (m : ℝ))) =
      -(η * γ * (τ : ℝ) / 2) * ‖grad_f w‖ ^ 2 +
        (L * (τ : ℝ) * η ^ 2 * γ / (m : ℝ)) *
          ((m : ℝ) * L * (τ : ℝ) * η + γ * (avgNormVariance q + 1)) * σ ^ 2 +
        (-(η * γ / (2 * (m : ℝ))) *
          (1 - 2 * (τ : ℝ) ^ 2 * L ^ 2 * η ^ 2 -
            2 * (q_max / (m : ℝ) + 1) * η * γ * L * (τ : ℝ))) * S_G := by
    field_simp [hm_pos.ne']; ring
  linarith [hdesc, hcomb1, hcomb2, halg, hSG_drop]
end SingleRoundDescent

/-! ### 2. Multi-Round Trajectory and General Nonconvex Bound -/

/-- Product probability measure over `r` communication rounds of FedCOM-V with variable local-step
schedule `τ_seq`. -/
def fedcomTrajMeasure {Z Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ]
    (μ_Z : Measure Z) (μ_Ξ : Measure Ξ) (m : ℕ) (τ_seq : ℕ → ℕ) (r : ℕ) :
    Measure (∀ n : Fin r, (Fin m → Fin (τ_seq n.1) → Z) × (Fin m → Ξ)) :=
  Measure.pi fun n : Fin r ↦ fedcomRoundMeasure μ_Z μ_Ξ m (τ_seq n.1)

/-- Definitional unfolding of `fedcomTrajMeasure`. -/
theorem fedcomTrajMeasure_def {Z Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ]
    (μ_Z : Measure Z) (μ_Ξ : Measure Ξ) (m : ℕ) (τ_seq : ℕ → ℕ) (r : ℕ) :
    fedcomTrajMeasure μ_Z μ_Ξ m τ_seq r =
      Measure.pi fun n : Fin r ↦ fedcomRoundMeasure μ_Z μ_Ξ m (τ_seq n.1) := rfl

/-- `fedcomTrajMeasure` is a probability measure whenever `μ_Z` and `μ_Ξ` are probability
measures. -/
instance instIsProbabilityMeasureFedcomTrajMeasure {Z Ξ : Type*}
    [MeasurableSpace Z] [MeasurableSpace Ξ] (μ_Z : Measure Z) (μ_Ξ : Measure Ξ)
    [IsProbabilityMeasure μ_Z] [IsProbabilityMeasure μ_Ξ] (m : ℕ) (τ_seq : ℕ → ℕ) (r : ℕ) :
    IsProbabilityMeasure (fedcomTrajMeasure μ_Z μ_Ξ m τ_seq r) := by
  rw [fedcomTrajMeasure_def]; infer_instance

/-- Global FedCOM-V model after `r` communication rounds starting from `w₀`. -/
def fedcomFinalModel {d m : ℕ} {Z Ξ : Type*}
    (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η_seq γ_seq : ℕ → ℝ) (τ_seq : ℕ → ℕ) (q_seq : ℕ → Fin m → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ r : ℕ, (∀ n : Fin r, (Fin m → Fin (τ_seq n.1) → Z) × (Fin m → Ξ)) → EuclideanSpace ℝ (Fin d)
  | 0, _ => w₀
  | k + 1, ω =>
    fedcomNextModel sg quant (η_seq k) (γ_seq k) (q_seq k)
      (fedcomFinalModel sg quant η_seq γ_seq τ_seq q_seq w₀ k (fun i : Fin k ↦ ω i.castSucc))
      (ω (Fin.last k))

/-- Multi-round FedCOM-V trajectory `w^0, w^1, ..., w^r` indexed by `t : Fin (r + 1)`. -/
def fedcomTrajectory {d m : ℕ} {Z Ξ : Type*}
    (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η_seq γ_seq : ℕ → ℝ) (τ_seq : ℕ → ℕ) (q_seq : ℕ → Fin m → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) {r : ℕ}
    (ω : ∀ n : Fin r, (Fin m → Fin (τ_seq n.1) → Z) × (Fin m → Ξ))
    (t : Fin (r + 1)) : EuclideanSpace ℝ (Fin d) :=
  fedcomFinalModel sg quant η_seq γ_seq τ_seq q_seq w₀ t.1
    (fun i : Fin t.1 ↦ ω (Fin.castLE (Nat.le_of_lt_succ t.2) i))

/-- Initial global iterate `fedcomTrajectory ... 0` equals `w₀`. -/
@[simp, grind =] theorem fedcomTrajectory_zero {d m r : ℕ} {Z Ξ : Type*}
    (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η_seq γ_seq : ℕ → ℝ) (τ_seq : ℕ → ℕ) (q_seq : ℕ → Fin m → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d))
    (ω : ∀ n : Fin r, (Fin m → Fin (τ_seq n.1) → Z) × (Fin m → Ξ)) :
    fedcomTrajectory sg quant η_seq γ_seq τ_seq q_seq w₀ ω 0 = w₀ := rfl

/-- One-round evolution identity `w^{t+1} = fedcomNextModel ... w^t (ω t)` along
`fedcomTrajectory`. -/
@[simp, grind =] theorem fedcomTrajectory_succ {d m r : ℕ} {Z Ξ : Type*}
    (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η_seq γ_seq : ℕ → ℝ) (τ_seq : ℕ → ℕ) (q_seq : ℕ → Fin m → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d))
    (ω : ∀ n : Fin r, (Fin m → Fin (τ_seq n.1) → Z) × (Fin m → Ξ)) (t : Fin r) :
    fedcomTrajectory sg quant η_seq γ_seq τ_seq q_seq w₀ ω t.succ =
      fedcomNextModel sg quant (η_seq t.1) (γ_seq t.1) (q_seq t.1)
        (fedcomTrajectory sg quant η_seq γ_seq τ_seq q_seq w₀ ω t.castSucc) (ω t) := rfl

private lemma sum_fin_castSucc_sub_succ {r : ℕ} (g : Fin (r + 1) → ℝ) :
    ∑ n : Fin r, (g n.castSucc - g n.succ) = g 0 - g (Fin.last r) := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hstep (i : Fin k) : i.castSucc.succ = i.succ.castSucc := rfl
    rw [Fin.sum_univ_castSucc]
    simp_rw [hstep]
    rw [ih (fun i ↦ g i.castSucc), Fin.succ_last]
    change (g 0 - g (Fin.last k).castSucc) + (g (Fin.last k).castSucc - g (Fin.last (k + 1))) = _
    ring

section MultiRoundConvergence
variable {d m : ℕ} {Z Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ]
  {μ_Z : Measure Z} {μ_Ξ : Measure Ξ} [IsProbabilityMeasure μ_Z] [IsProbabilityMeasure μ_Ξ]
  {L f_star σ q_max : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Strong measurability and `L^2` membership of `fedcomFinalModel` after `r` rounds. -/
theorem stronglyMeasurable_and_memLp_fedcomFinalModel
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg)
    (hquant : AdaptiveCompressorFamily μ_Ξ q_max quant)
    (η_seq γ_seq : ℕ → ℝ) (τ_seq : ℕ → ℕ) {q_seq : ℕ → Fin m → ℝ}
    (w₀ : EuclideanSpace ℝ (Fin d)) {r : ℕ} (hq : ∀ n < r, q_seq n ∈ CompVecSet m q_max) :
    StronglyMeasurable (fedcomFinalModel sg quant η_seq γ_seq τ_seq q_seq w₀ r) ∧
      MemLp (fedcomFinalModel sg quant η_seq γ_seq τ_seq q_seq w₀ r)
        2 (fedcomTrajMeasure μ_Z μ_Ξ m τ_seq r) := by
  induction r with
  | zero => exact ⟨stronglyMeasurable_const, memLp_const w₀⟩
  | succ k ih =>
    obtain ⟨hsm_k, hlp_k⟩ := ih fun n hn ↦ hq n (Nat.lt_succ_of_lt hn)
    obtain ⟨hsm_p, hlp_p⟩ := stronglyMeasurable_and_memLp_fedcomNextModel_prod
      (τ := τ_seq k) hs hsg hquant (η_seq k) (γ_seq k) (hq k (Nat.lt_succ_self k)) hsm_k hlp_k
    have hmp := measurePreserving_finInitLastEquiv
      (fun n : Fin (k + 1) ↦ fedcomRoundMeasure μ_Z μ_Ξ m (τ_seq n.1))
    have heq : fedcomFinalModel sg quant η_seq γ_seq τ_seq q_seq w₀ (k + 1) =
        (fun p ↦ fedcomNextModel sg quant (η_seq k) (γ_seq k) (q_seq k)
          (fedcomFinalModel sg quant η_seq γ_seq τ_seq q_seq w₀ k p.1) p.2) ∘
          finInitLastEquiv _ := rfl
    rw [fedcomTrajMeasure_def, heq]
    exact ⟨hsm_p.comp_measurable hmp.measurable, hlp_p.comp_measurePreserving hmp⟩

/-- Strong measurability and `L^2` membership of `fedcomTrajectory` at step `t : Fin (r + 1)`. -/
theorem stronglyMeasurable_and_memLp_fedcomTrajectory
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg)
    (hquant : AdaptiveCompressorFamily μ_Ξ q_max quant)
    (η_seq γ_seq : ℕ → ℝ) (τ_seq : ℕ → ℕ) {q_seq : ℕ → Fin m → ℝ}
    (w₀ : EuclideanSpace ℝ (Fin d)) {r : ℕ} (hq : ∀ n < r, q_seq n ∈ CompVecSet m q_max)
    (t : Fin (r + 1)) :
    StronglyMeasurable (fun ω ↦ fedcomTrajectory sg quant η_seq γ_seq τ_seq q_seq w₀ ω t) ∧
      MemLp (fun ω ↦ fedcomTrajectory sg quant η_seq γ_seq τ_seq q_seq w₀ ω t)
        2 (fedcomTrajMeasure μ_Z μ_Ξ m τ_seq r) := by
  have hk : t.1 ≤ r := Nat.le_of_lt_succ t.2
  obtain ⟨hsm_t, hlp_t⟩ := stronglyMeasurable_and_memLp_fedcomFinalModel hs hsg hquant
    η_seq γ_seq τ_seq w₀ (r := t.1) fun n hn ↦ hq n (hn.trans_le hk)
  have hmp := measurePreserving_finPrefix
    (fun n : Fin r ↦ fedcomRoundMeasure μ_Z μ_Ξ m (τ_seq n.1)) hk
  have heq : (fun ω ↦ fedcomTrajectory sg quant η_seq γ_seq τ_seq q_seq w₀ ω t) =
      fedcomFinalModel sg quant η_seq γ_seq τ_seq q_seq w₀ t.1 ∘
        (fun ω (i : Fin t.1) ↦ ω (Fin.castLE hk i)) := rfl
  rw [fedcomTrajMeasure_def, heq]
  exact ⟨hsm_t.comp_measurable hmp.measurable, hlp_t.comp_measurePreserving hmp⟩

/-- General nonconvex expected squared-gradient bound for FedCOM-V over `r ≥ 1` communication
rounds under arbitrary adaptive compression parameters `q_seq n ∈ CompVecSet m q_max` and learning
rates satisfying `2 τ_n^2 L^2 η_n^2 + 2 (q_max / m + 1) η_n γ_n L τ_n ≤ 1`. -/
theorem fedcom_nonconvex_general_bound
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg)
    (hquant : AdaptiveCompressorFamily μ_Ξ q_max quant)
    (hm : 0 < m) {r : ℕ} (hr : 1 ≤ r)
    {η_seq γ_seq : ℕ → ℝ} {τ_seq : ℕ → ℕ} {q_seq : ℕ → Fin m → ℝ}
    (hq : ∀ n < r, q_seq n ∈ CompVecSet m q_max)
    (hsched_pos : ∀ n < r, 0 < η_seq n ∧ 0 < γ_seq n ∧ 1 ≤ τ_seq n)
    (hstep : ∀ n < r, 2 * (τ_seq n : ℝ) ^ 2 * L ^ 2 * (η_seq n) ^ 2 +
      2 * (q_max / (m : ℝ) + 1) * (η_seq n) * (γ_seq n) * L * (τ_seq n : ℝ) ≤ 1)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    let P_traj := fedcomTrajMeasure μ_Z μ_Ξ m τ_seq r
    let W := ∑ n : Fin r, η_seq n.1 * (τ_seq n.1 : ℝ) * γ_seq n.1
    (∑ n : Fin r, η_seq n.1 * (τ_seq n.1 : ℝ) * γ_seq n.1 *
        ∫ ω, ‖grad_f (fedcomTrajectory sg quant η_seq γ_seq τ_seq q_seq w₀ ω n.castSucc)‖ ^ 2
          ∂P_traj) / W ≤
      2 * (f w₀ - f_star) / W +
        (2 * L * σ ^ 2 / (m : ℝ)) *
          ((∑ n : Fin r, (η_seq n.1) ^ 2 * (τ_seq n.1 : ℝ) * (γ_seq n.1) ^ 2 *
            (avgNormVariance (q_seq n.1) + 1)) / W) +
        2 * L ^ 2 * σ ^ 2 *
          ((∑ n : Fin r, (η_seq n.1) ^ 3 * (τ_seq n.1 : ℝ) ^ 2 * γ_seq n.1) / W) := by
  intro P_traj W
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hw_pos (n : Fin r) : 0 < η_seq n.1 * (τ_seq n.1 : ℝ) * γ_seq n.1 := by
    obtain ⟨hη, hγ, hτ⟩ := hsched_pos n.1 n.2
    have hτ_pos : (0 : ℝ) < τ_seq n.1 := Nat.cast_pos.mpr hτ
    positivity
  have hW_pos : 0 < W := Finset.sum_pos (fun n _ ↦ hw_pos n) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  let E_f (t : Fin (r + 1)) : ℝ :=
    ∫ ω, f (fedcomTrajectory sg quant η_seq γ_seq τ_seq q_seq w₀ ω t) ∂P_traj
  have hround_le (n : Fin r) :
      η_seq n.1 * (τ_seq n.1 : ℝ) * γ_seq n.1 *
          (∫ ω, ‖grad_f (fedcomTrajectory sg quant η_seq γ_seq τ_seq q_seq w₀ ω n.castSucc)‖ ^ 2
            ∂P_traj) ≤
        2 * (E_f n.castSucc - E_f n.succ) +
          (2 * L * σ ^ 2 / (m : ℝ)) * ((η_seq n.1) ^ 2 * (τ_seq n.1 : ℝ) * (γ_seq n.1) ^ 2 *
            (avgNormVariance (q_seq n.1) + 1)) +
          2 * L ^ 2 * σ ^ 2 * ((η_seq n.1) ^ 3 * (τ_seq n.1 : ℝ) ^ 2 * γ_seq n.1) := by
    let k := n.1
    have hk1 : k + 1 ≤ r := n.2; have hk : k ≤ r := Nat.le_of_succ_le hk1
    obtain ⟨hη, hγ, _⟩ := hsched_pos k n.2
    let P_prev := fedcomTrajMeasure μ_Z μ_Ξ m τ_seq k
    let P_curr := fedcomRoundMeasure μ_Z μ_Ξ m (τ_seq k)
    let W_k := fedcomFinalModel sg quant η_seq γ_seq τ_seq q_seq w₀ k
    obtain ⟨hWk_sm, hWk_lp⟩ := stronglyMeasurable_and_memLp_fedcomFinalModel hs hsg hquant
      η_seq γ_seq τ_seq w₀ (r := k) fun i hi ↦ hq i (hi.trans_le hk)
    obtain ⟨_, hnext_prod_lp⟩ := stronglyMeasurable_and_memLp_fedcomNextModel_prod
      (τ := τ_seq k) hs hsg hquant (η_seq k) (γ_seq k) (hq k n.2) hWk_sm hWk_lp
    have hmp_k1 : MeasurePreserving
        (fun ω : ∀ i : Fin r, (Fin m → Fin (τ_seq i.1) → Z) × (Fin m → Ξ) ↦
          ((fun i : Fin k ↦ ω (Fin.castLE hk i)), ω n))
        P_traj (P_prev.prod P_curr) := by
      have h1 := measurePreserving_finPrefix
        (fun i : Fin r ↦ fedcomRoundMeasure μ_Z μ_Ξ m (τ_seq i.1)) hk1
      have h2 := measurePreserving_finInitLastEquiv
        (fun i : Fin (k + 1) ↦ fedcomRoundMeasure μ_Z μ_Ξ m (τ_seq i.1))
      exact h2.comp h1
    have hmp_k : MeasurePreserving
        (fun ω : ∀ i : Fin r, (Fin m → Fin (τ_seq i.1) → Z) × (Fin m → Ξ) ↦
          fun i : Fin k ↦ ω (Fin.castLE hk i)) P_traj P_prev :=
      (measurePreserving_fst_prod P_prev P_curr).comp hmp_k1
    have hf_next_int := hs.integrable_comp hnext_prod_lp
    have hf_prev_int := hs.integrable_comp hWk_lp
    have hg_prev_sq := integrable_sq_of_memLp (hs.memLp_grad_comp hWk_lp)
    have hEf_succ : E_f n.succ =
        ∫ p : _ × _, f (fedcomNextModel sg quant (η_seq k) (γ_seq k) (q_seq k) (W_k p.1) p.2)
          ∂(P_prev.prod P_curr) :=
      integral_comp_measurePreserving hmp_k1
        (u := fun p ↦ f (fedcomNextModel sg quant (η_seq k) (γ_seq k) (q_seq k) (W_k p.1) p.2))
        hf_next_int.aestronglyMeasurable
    have hEf_cast : E_f n.castSucc = ∫ x, f (W_k x) ∂P_prev :=
      integral_comp_measurePreserving hmp_k (u := fun x ↦ f (W_k x))
        hf_prev_int.aestronglyMeasurable
    have hEg_cast :
        ∫ ω, ‖grad_f (fedcomTrajectory sg quant η_seq γ_seq τ_seq q_seq w₀ ω n.castSucc)‖ ^ 2
          ∂P_traj = ∫ x, ‖grad_f (W_k x)‖ ^ 2 ∂P_prev :=
      integral_comp_measurePreserving hmp_k (u := fun x ↦ ‖grad_f (W_k x)‖ ^ 2)
        hg_prev_sq.aestronglyMeasurable
    set C_noise : ℝ := (L * (τ_seq k : ℝ) * (η_seq k) ^ 2 * γ_seq k / (m : ℝ)) *
      ((m : ℝ) * L * (τ_seq k : ℝ) * η_seq k + γ_seq k * (avgNormVariance (q_seq k) + 1)) * σ ^ 2
    have hdiff_le : E_f n.succ - E_f n.castSucc ≤
        -(η_seq k * γ_seq k * (τ_seq k : ℝ) / 2) * (∫ x, ‖grad_f (W_k x)‖ ^ 2 ∂P_prev) +
          C_noise := by
      rw [hEf_succ, hEf_cast, integral_prod _ hf_next_int,
        ← integral_sub hf_next_int.integral_prod_left hf_prev_int]
      have hi_rhs : Integrable
          (fun x ↦ -(η_seq k * γ_seq k * (τ_seq k : ℝ) / 2) * ‖grad_f (W_k x)‖ ^ 2 + C_noise)
          P_prev := (hg_prev_sq.const_mul _).add (integrable_const C_noise)
      refine (integral_mono (hf_next_int.integral_prod_left.sub hf_prev_int) hi_rhs
        fun x ↦ ?_).trans_eq ?_
      · exact fedcom_single_round_descent hs hsg hquant hm hη.le hγ.le (hq k n.2)
          (hstep k n.2) (W_k x)
      · rw [integral_add (hg_prev_sq.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hEg_cast]
    have hC_eq : 2 * C_noise =
        (2 * L * σ ^ 2 / (m : ℝ)) * ((η_seq k) ^ 2 * (τ_seq k : ℝ) * (γ_seq k) ^ 2 *
          (avgNormVariance (q_seq k) + 1)) +
        2 * L ^ 2 * σ ^ 2 * ((η_seq k) ^ 3 * (τ_seq k : ℝ) ^ 2 * γ_seq k) := by
      dsimp only [C_noise]; field_simp [hm_pos.ne']; ring
    linarith [hdiff_le, hC_eq]
  have htel := sum_fin_castSucc_sub_succ E_f
  have hEf0 : E_f 0 = f w₀ := by simp [E_f, probReal_univ]
  have hEf_last : f_star ≤ E_f (Fin.last r) := by
    have hf_int := hs.integrable_comp
      (stronglyMeasurable_and_memLp_fedcomTrajectory hs hsg hquant η_seq γ_seq τ_seq w₀ hq
        (Fin.last r)).2
    have hm_int := integral_mono (integrable_const f_star) hf_int
      fun ω ↦ hs.lower_bound _
    simpa [E_f, probReal_univ] using hm_int
  have hsum_le := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hround_le n
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
  rw [htel, hEf0] at hsum_le
  have hnum_le : ∑ n : Fin r, η_seq n.1 * (τ_seq n.1 : ℝ) * γ_seq n.1 *
        (∫ ω, ‖grad_f (fedcomTrajectory sg quant η_seq γ_seq τ_seq q_seq w₀ ω n.castSucc)‖ ^ 2
          ∂P_traj) ≤
      2 * (f w₀ - f_star) +
        (2 * L * σ ^ 2 / (m : ℝ)) * ∑ n : Fin r, (η_seq n.1) ^ 2 * (τ_seq n.1 : ℝ) *
          (γ_seq n.1) ^ 2 * (avgNormVariance (q_seq n.1) + 1) +
        2 * L ^ 2 * σ ^ 2 * ∑ n : Fin r, (η_seq n.1) ^ 3 * (τ_seq n.1 : ℝ) ^ 2 * γ_seq n.1 := by
    linarith
  exact (div_le_div_of_nonneg_right hnum_le hW_pos.le).trans_eq (by field_simp [hW_pos.ne'])
end MultiRoundConvergence

/-! ### 3. Explicit Adaptive Schedule and Nonconvex Convergence Rate -/

/-- Normalized initial objective suboptimality scale `√(2 (f(w₀) - f_star) / L)`. -/
def fedcomDeltaF (L f_w0 f_star : ℝ) : ℝ := Real.sqrt (2 * (f_w0 - f_star) / L)

theorem fedcomDeltaF_def (L f_w0 f_star : ℝ) :
    fedcomDeltaF L f_w0 f_star = Real.sqrt (2 * (f_w0 - f_star) / L) := rfl

/-- Local step-size scaling constant `2 (L Δ_f √m / σ * (q_max / m + 1))^2`. -/
def fedcomCEta (L Δ_f : ℝ) (m : ℕ) (σ q_max : ℝ) : ℝ :=
  2 * (L * Δ_f * Real.sqrt (m : ℝ) / σ * (q_max / (m : ℝ) + 1)) ^ 2

theorem fedcomCEta_def (L Δ_f : ℝ) (m : ℕ) (σ q_max : ℝ) :
    fedcomCEta L Δ_f m σ q_max =
      2 * (L * Δ_f * Real.sqrt (m : ℝ) / σ * (q_max / (m : ℝ) + 1)) ^ 2 := rfl

/-- Server learning-rate constant `1 / (2 (q_max / m + 1))`. -/
def fedcomCGamma (m : ℕ) (q_max : ℝ) : ℝ := 1 / (2 * (q_max / (m : ℝ) + 1))

theorem fedcomCGamma_def (m : ℕ) (q_max : ℝ) :
    fedcomCGamma m q_max = 1 / (2 * (q_max / (m : ℝ) + 1)) := rfl

/-- Positive-integer local-computation schedule `max 1 ⌈(n + 1) / (2 c_η)⌉₊` at 0-based round
`n`. -/
def fedcomTauSched (c_η : ℝ) (n : ℕ) : ℕ := max 1 ⌈((n + 1 : ℕ) : ℝ) / (2 * c_η)⌉₊

/-- Local learning-rate schedule `1 / (2 L τ_n)` paired with `fedcomTauSched`. -/
def fedcomEtaSched (L c_η : ℝ) (n : ℕ) : ℝ := 1 / (2 * L * (fedcomTauSched c_η n : ℝ))

/-- Adaptive server learning-rate schedule `c_γ / √(avgNormVariance (q_seq n) + 1)`. -/
def fedcomGammaSched {m : ℕ} (q_max : ℝ) (q_seq : ℕ → Fin m → ℝ) (n : ℕ) : ℝ :=
  fedcomCGamma m q_max / Real.sqrt (avgNormVariance (q_seq n) + 1)

theorem fedcomGammaSched_def {m : ℕ} (q_max : ℝ) (q_seq : ℕ → Fin m → ℝ) (n : ℕ) :
    fedcomGammaSched q_max q_seq n =
      fedcomCGamma m q_max / Real.sqrt (avgNormVariance (q_seq n) + 1) := rfl

/-- When `(n + 1) / (2 c_η)` is a positive integer `k ≥ 1`, `fedcomTauSched c_η n = k` and
`fedcomEtaSched L c_η n = c_η / (L (n + 1))` holds with exact equality. -/
theorem fedcomEtaSched_eq_of_exact_nat {L c_η : ℝ} (hc_η : 0 < c_η) {n k : ℕ} (hk : 1 ≤ k)
    (hexact : ((n + 1 : ℕ) : ℝ) / (2 * c_η) = (k : ℝ)) :
    fedcomTauSched c_η n = k ∧ fedcomEtaSched L c_η n = c_η / (L * ((n + 1 : ℕ) : ℝ)) := by
  have hτ : fedcomTauSched c_η n = k := by
    rw [fedcomTauSched, hexact, Nat.ceil_natCast, max_eq_right hk]
  refine ⟨hτ, ?_⟩
  rw [fedcomEtaSched, hτ, ← hexact]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hc_η.ne', hn]

private lemma sum_fin_inv_succ_le_one_add_log {r : ℕ} (hr : 1 ≤ r) :
    ∑ n : Fin r, (1 : ℝ) / ((n.1 : ℝ) + 1) ≤ 1 + Real.log (r : ℝ) := by
  obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) (T + 1),
    Finset.sum_range_succ']
  have hsh : ∑ t ∈ Finset.range T, (1 : ℝ) / (((t + 1 : ℕ) : ℝ) + 1) =
      ∑ t ∈ Finset.range T, ((t : ℝ) + 2)⁻¹ :=
    Finset.sum_congr rfl fun t _ ↦ by push_cast; rw [one_div]; congr 1; ring
  rw [hsh]; push_cast
  have hlog := Optimization.sum_range_inv_add_two_le_log T
  norm_num at *; linarith

private lemma r_sq_le_sum_inv_mul_sum {r : ℕ} {s : Fin r → ℝ} (hs : ∀ n, 0 < s n) :
    (r : ℝ) ^ 2 ≤ (∑ n : Fin r, 1 / s n) * (∑ n : Fin r, s n) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
    (fun n ↦ 1 / Real.sqrt (s n)) (fun n ↦ Real.sqrt (s n))
  have hl : (∑ n : Fin r, (1 / Real.sqrt (s n)) * Real.sqrt (s n)) ^ 2 = (r : ℝ) ^ 2 := by
    have h1 : ∀ n : Fin r, (1 / Real.sqrt (s n)) * Real.sqrt (s n) = 1 := fun n ↦
      one_div_mul_cancel (Real.sqrt_pos.mpr (hs n)).ne'
    simp_rw [h1]; simp
  have hr1 : ∑ n : Fin r, (1 / Real.sqrt (s n)) ^ 2 = ∑ n : Fin r, 1 / s n :=
    Finset.sum_congr rfl fun n _ ↦ by rw [div_pow, one_pow, Real.sq_sqrt (hs n).le]
  have hr2 : ∑ n : Fin r, Real.sqrt (s n) ^ 2 = ∑ n : Fin r, s n :=
    Finset.sum_congr rfl fun n _ ↦ Real.sq_sqrt (hs n).le
  rwa [hl, hr1, hr2] at hcs

private lemma fedcom_sched_constants_pos {d m : ℕ} {L f_star σ q_max : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : SmoothLowerBoundedAssump L f_star f grad_f) (hm : 0 < m) (hq_max : 0 ≤ q_max)
    (hσ : 0 < σ) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : f_star < f w₀) :
    0 < L ∧ (0 : ℝ) < m ∧ 0 < q_max / (m : ℝ) + 1 ∧
      0 < fedcomDeltaF L (f w₀) f_star ∧
      0 < fedcomCEta L (fedcomDeltaF L (f w₀) f_star) m σ q_max := by
  have hL : 0 < L := hs.hL_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hqm1_pos : 0 < q_max / (m : ℝ) + 1 := by linarith [div_nonneg hq_max hm_pos.le]
  have hΔ_pos : 0 < fedcomDeltaF L (f w₀) f_star := Real.sqrt_pos.mpr (div_pos (by linarith) hL)
  refine ⟨hL, hm_pos, hqm1_pos, hΔ_pos, ?_⟩
  dsimp only [fedcomCEta]; have := Real.sqrt_pos.mpr hm_pos; positivity

section FormalScheduleBound
variable {d m : ℕ} {Z Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ]
  {μ_Z : Measure Z} {μ_Ξ : Measure Ξ} [IsProbabilityMeasure μ_Z] [IsProbabilityMeasure μ_Ξ]
  {L f_star σ q_max : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Under the adaptive server step-size `fedcomGammaSched`, positive-integer local schedule
`fedcomTauSched`, and local step-size `fedcomEtaSched`, running FedCOM-V for `r ≥ 1` rounds
satisfying the logarithmic-to-linear round condition achieves weighted expected squared gradient
norm at most `ε`. -/
theorem fedcom_nonconvex_formal_bound
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg)
    (hquant : AdaptiveCompressorFamily μ_Ξ q_max quant)
    (hm : 0 < m) (hq_max : 0 ≤ q_max) (hσ : 0 < σ)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : f_star < f w₀)
    {r : ℕ} (hr : 1 ≤ r) {q_seq : ℕ → Fin m → ℝ}
    (hq : ∀ n < r, q_seq n ∈ CompVecSet m q_max)
    {ε : ℝ} (hε : 0 < ε)
    (hround :
      let Δ_f := fedcomDeltaF L (f w₀) f_star
      max ((q_max / (m : ℝ) + 1) ^ 2 *
          (4 * L ^ 2 * Δ_f ^ 2 * (m : ℝ) * Real.sqrt (q_max + 1) / ε))
        ((q_max / (m : ℝ) + 1) * (12 * L ^ 2 * Δ_f ^ 2 / ε) *
          ((∑ n : Fin r, Real.sqrt (avgNormVariance (q_seq n.1) + 1)) / (r : ℝ))) ≤
        (r : ℝ) / (1 + Real.log (r : ℝ))) :
    let Δ_f := fedcomDeltaF L (f w₀) f_star; let c_η := fedcomCEta L Δ_f m σ q_max
    let τ_seq := fedcomTauSched c_η; let η_seq := fedcomEtaSched L c_η
    let γ_seq := fedcomGammaSched q_max q_seq
    let P_traj := fedcomTrajMeasure μ_Z μ_Ξ m τ_seq r
    let W := ∑ n : Fin r, η_seq n.1 * (τ_seq n.1 : ℝ) * γ_seq n.1
    (∑ n : Fin r, η_seq n.1 * (τ_seq n.1 : ℝ) * γ_seq n.1 *
        ∫ ω, ‖grad_f (fedcomTrajectory sg quant η_seq γ_seq τ_seq q_seq w₀ ω n.castSucc)‖ ^ 2
          ∂P_traj) / W ≤ ε := by
  intro Δ_f c_η τ_seq η_seq γ_seq P_traj W
  obtain ⟨hL, hm_pos, hqm1_pos, _, hc_η_pos⟩ :=
    fedcom_sched_constants_pos hs hm hq_max hσ hw₀
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_one : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have hlog_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hr_one
  have h1log_pos : 0 < 1 + Real.log (r : ℝ) := by linarith
  have hΔ_sq : Δ_f ^ 2 = 2 * (f w₀ - f_star) / L :=
    Real.sq_sqrt (div_pos (by linarith) hL).le
  set c_γ : ℝ := fedcomCGamma m q_max
  have hc_γ_pos : 0 < c_γ := div_pos one_pos (by positivity)
  have hc_γ_mul : (q_max / (m : ℝ) + 1) * c_γ = 1 / 2 := by
    dsimp only [c_γ, fedcomCGamma]; field_simp [hqm1_pos.ne']
  let s (n : ℕ) : ℝ := Real.sqrt (avgNormVariance (q_seq n) + 1)
  have hs_bounds : ∀ n < r, 1 ≤ s n ∧ s n ≤ Real.sqrt (q_max + 1) ∧
      s n ^ 2 = avgNormVariance (q_seq n) + 1 := fun n hn ↦ by
    obtain ⟨hq0, hqm⟩ := avgNormVariance_mem_compInterval hm (hq n hn)
    exact ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith),
      Real.sqrt_le_sqrt (by linarith), Real.sq_sqrt (by linarith)⟩
  have hτ_ge (n : ℕ) : 1 ≤ τ_seq n := le_max_left 1 _
  have hτ_pos (n : ℕ) : (0 : ℝ) < τ_seq n := Nat.cast_pos.mpr (hτ_ge n)
  have hη_pos (n : ℕ) : 0 < η_seq n := div_pos one_pos (mul_pos (mul_pos two_pos hL) (hτ_pos n))
  have hητ (n : ℕ) : η_seq n * (τ_seq n : ℝ) = 1 / (2 * L) := by
    have hne : (fedcomTauSched c_η n : ℝ) ≠ 0 := (hτ_pos n).ne'
    dsimp only [η_seq, fedcomEtaSched, τ_seq]; field_simp [hL.ne', hne]
  have hη_le (n : ℕ) : η_seq n ≤ c_η / (L * ((n + 1 : ℕ) : ℝ)) := by
    have h1 : ((n + 1 : ℕ) : ℝ) / (2 * c_η) ≤ (τ_seq n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have h2 : L * ((n + 1 : ℕ) : ℝ) / c_η ≤ 2 * L * (τ_seq n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hL.le)
      calc L * ((n + 1 : ℕ) : ℝ) / c_η
          = (2 * L) * (((n + 1 : ℕ) : ℝ) / (2 * c_η)) := by field_simp [hc_η_pos.ne']
        _ ≤ 2 * L * (τ_seq n : ℝ) := by linarith
    dsimp only [η_seq, fedcomEtaSched]
    rw [← one_div_div (L * ((n + 1 : ℕ) : ℝ)) c_η]
    exact one_div_le_one_div_of_le (div_pos (mul_pos hL hn_pos) hc_η_pos) h2
  have hsched_pos : ∀ n < r, 0 < η_seq n ∧ 0 < γ_seq n ∧ 1 ≤ τ_seq n := fun n hn ↦
    ⟨hη_pos n, div_pos hc_γ_pos (lt_of_lt_of_le one_pos (hs_bounds n hn).1), hτ_ge n⟩
  have hstep : ∀ n < r, 2 * (τ_seq n : ℝ) ^ 2 * L ^ 2 * (η_seq n) ^ 2 +
      2 * (q_max / (m : ℝ) + 1) * (η_seq n) * (γ_seq n) * L * (τ_seq n : ℝ) ≤ 1 := fun n hn ↦ by
    have hsn := (hs_bounds n hn).1
    have h1 : 2 * (τ_seq n : ℝ) ^ 2 * L ^ 2 * (η_seq n) ^ 2 = 1 / 2 := by
      calc 2 * (τ_seq n : ℝ) ^ 2 * L ^ 2 * (η_seq n) ^ 2
          = 2 * L ^ 2 * (η_seq n * (τ_seq n : ℝ)) ^ 2 := by ring
        _ = 1 / 2 := by rw [hητ n]; field_simp [hL.ne']
    have h2 : 2 * (q_max / (m : ℝ) + 1) * (η_seq n) * (γ_seq n) * L * (τ_seq n : ℝ) ≤ 1 / 2 := by
      have heq : 2 * (q_max / (m : ℝ) + 1) * (η_seq n) * (γ_seq n) * L * (τ_seq n : ℝ) =
          (1 / 2) / s n := by
        calc 2 * (q_max / (m : ℝ) + 1) * (η_seq n) * (γ_seq n) * L * (τ_seq n : ℝ)
            = 2 * L * (η_seq n * (τ_seq n : ℝ)) * ((q_max / (m : ℝ) + 1) * c_γ) / s n := by
              dsimp only [γ_seq, fedcomGammaSched, c_γ, s]; ring
          _ = (1 / 2) / s n := by rw [hητ n, hc_γ_mul]; field_simp [hL.ne']
      rw [heq]; exact div_le_self (by norm_num) hsn
    linarith
  have hgen := fedcom_nonconvex_general_bound hs hsg hquant hm hr hq hsched_pos hstep w₀
  dsimp only at hgen hround
  set S_inv : ℝ := ∑ n : Fin r, 1 / s n.1
  set S_dir : ℝ := ∑ n : Fin r, s n.1
  have hU_pos : 0 < Real.sqrt (q_max + 1) := Real.sqrt_pos.mpr (by linarith)
  have hS_inv_lo : (r : ℝ) / Real.sqrt (q_max + 1) ≤ S_inv := by
    calc (r : ℝ) / Real.sqrt (q_max + 1)
        = ∑ _n : Fin r, 1 / Real.sqrt (q_max + 1) := by simp [div_eq_mul_inv]
      _ ≤ ∑ n : Fin r, 1 / s n.1 := Finset.sum_le_sum fun n _ ↦
          one_div_le_one_div_of_le (lt_of_lt_of_le one_pos (hs_bounds n.1 n.2).1)
            (hs_bounds n.1 n.2).2.1
  have hS_inv_pos : 0 < S_inv := (div_pos hr_pos hU_pos).trans_le hS_inv_lo
  have hW_eq : W = (c_γ / (2 * L)) * S_inv := by
    dsimp only [W, S_inv]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    calc η_seq n.1 * (τ_seq n.1 : ℝ) * γ_seq n.1
        = (η_seq n.1 * (τ_seq n.1 : ℝ)) * (c_γ / s n.1) := rfl
      _ = (c_γ / (2 * L)) * (1 / s n.1) := by rw [hητ n.1]; ring
  have hW_pos : 0 < W := by rw [hW_eq]; positivity
  have hH_le : ∑ n : Fin r, (1 : ℝ) / ((n.1 : ℝ) + 1) ≤ 1 + Real.log (r : ℝ) :=
    sum_fin_inv_succ_le_one_add_log hr
  have hc_η_eq : σ ^ 2 * c_η =
      2 * L ^ 2 * Δ_f ^ 2 * (m : ℝ) * (q_max / (m : ℝ) + 1) ^ 2 := by
    dsimp only [c_η, fedcomCEta]
    have hsm : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
    field_simp [hσ.ne']; rw [show Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) from hsm]
  have hterm1 : 2 * (f w₀ - f_star) / W +
        (2 * L * σ ^ 2 / (m : ℝ)) *
          ((∑ n : Fin r, (η_seq n.1) ^ 2 * (τ_seq n.1 : ℝ) * (γ_seq n.1) ^ 2 *
            (avgNormVariance (q_seq n.1) + 1)) / W) ≤ ε / 2 := by
    have hnum1 : ∑ n : Fin r, (η_seq n.1) ^ 2 * (τ_seq n.1 : ℝ) * (γ_seq n.1) ^ 2 *
          (avgNormVariance (q_seq n.1) + 1) ≤
        (c_η * c_γ ^ 2 / (2 * L ^ 2)) * (1 + Real.log (r : ℝ)) := by
      calc ∑ n : Fin r, (η_seq n.1) ^ 2 * (τ_seq n.1 : ℝ) * (γ_seq n.1) ^ 2 *
              (avgNormVariance (q_seq n.1) + 1)
          ≤ ∑ n : Fin r, (c_η * c_γ ^ 2 / (2 * L ^ 2)) * (1 / ((n.1 : ℝ) + 1)) :=
            Finset.sum_le_sum fun n _ ↦ by
              obtain ⟨hsn1, _, hsn_sq⟩ := hs_bounds n.1 n.2
              have hsn_ne : s n.1 ≠ 0 := (lt_of_lt_of_le one_pos hsn1).ne'
              have heq : (η_seq n.1) ^ 2 * (τ_seq n.1 : ℝ) * (γ_seq n.1) ^ 2 *
                  (avgNormVariance (q_seq n.1) + 1) =
                  (1 / (2 * L)) * c_γ ^ 2 * η_seq n.1 := by
                rw [← hsn_sq]
                calc (η_seq n.1) ^ 2 * (τ_seq n.1 : ℝ) * (c_γ / s n.1) ^ 2 * s n.1 ^ 2
                    = (η_seq n.1 * (τ_seq n.1 : ℝ)) * ((c_γ / s n.1) ^ 2 * s n.1 ^ 2) *
                        η_seq n.1 := by ring
                  _ = (1 / (2 * L)) * c_γ ^ 2 * η_seq n.1 := by
                      rw [hητ n.1]; field_simp [hsn_ne]
              rw [heq]
              have hle := mul_le_mul_of_nonneg_left (hη_le n.1)
                (by positivity : 0 ≤ (1 / (2 * L)) * c_γ ^ 2)
              refine hle.trans_eq ?_
              have hn1_ne : ((n.1 : ℝ) + 1) ≠ 0 := by positivity
              push_cast; field_simp [hL.ne', hn1_ne]
        _ = (c_η * c_γ ^ 2 / (2 * L ^ 2)) * ∑ n : Fin r, (1 : ℝ) / ((n.1 : ℝ) + 1) := by
            rw [← Finset.mul_sum]
        _ ≤ (c_η * c_γ ^ 2 / (2 * L ^ 2)) * (1 + Real.log (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hH_le (by positivity)
    have hf_sub : 2 * (f w₀ - f_star) = L * Δ_f ^ 2 := by rw [hΔ_sq]; field_simp [hL.ne']
    have hI_mid : 2 * (f w₀ - f_star) / W +
          (2 * L * σ ^ 2 / (m : ℝ)) *
            ((∑ n : Fin r, (η_seq n.1) ^ 2 * (τ_seq n.1 : ℝ) * (γ_seq n.1) ^ 2 *
              (avgNormVariance (q_seq n.1) + 1)) / W) ≤
        6 * L ^ 2 * Δ_f ^ 2 * (q_max / (m : ℝ) + 1) * ((1 + Real.log (r : ℝ)) / S_inv) := by
      have hpart2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum1 hW_pos.le)
        (by positivity : 0 ≤ 2 * L * σ ^ 2 / (m : ℝ))
      have hpart1 : L * Δ_f ^ 2 / W ≤ (L * Δ_f ^ 2 * (1 + Real.log (r : ℝ))) / W :=
        div_le_div_of_nonneg_right (by nlinarith) hW_pos.le
      rw [hf_sub]
      refine (add_le_add hpart1 hpart2).trans_eq ?_
      rw [hW_eq]
      have hcoeff : (L * Δ_f ^ 2) / (c_γ / (2 * L)) +
          (2 * L * σ ^ 2 / (m : ℝ)) * ((c_η * c_γ ^ 2 / (2 * L ^ 2)) / (c_γ / (2 * L))) =
          6 * L ^ 2 * Δ_f ^ 2 * (q_max / (m : ℝ) + 1) := by
        have h1 : (L * Δ_f ^ 2) / (c_γ / (2 * L)) =
            4 * L ^ 2 * Δ_f ^ 2 * (q_max / (m : ℝ) + 1) := by
          dsimp only [c_γ, fedcomCGamma]; field_simp [hL.ne', hqm1_pos.ne']; ring
        have h2 : (2 * L * σ ^ 2 / (m : ℝ)) * ((c_η * c_γ ^ 2 / (2 * L ^ 2)) / (c_γ / (2 * L))) =
            2 * L ^ 2 * Δ_f ^ 2 * (q_max / (m : ℝ) + 1) := by
          calc (2 * L * σ ^ 2 / (m : ℝ)) * ((c_η * c_γ ^ 2 / (2 * L ^ 2)) / (c_γ / (2 * L)))
              = (2 * (σ ^ 2 * c_η) * c_γ) / (m : ℝ) := by
                field_simp [hL.ne', hc_γ_pos.ne', hm_pos.ne']
            _ = 2 * L ^ 2 * Δ_f ^ 2 * (q_max / (m : ℝ) + 1) := by
                rw [hc_η_eq]; dsimp only [c_γ, fedcomCGamma]
                field_simp [hm_pos.ne', hqm1_pos.ne']
        rw [h1, h2]; ring
      calc (L * Δ_f ^ 2 * (1 + Real.log (r : ℝ))) / (c_γ / (2 * L) * S_inv) +
              (2 * L * σ ^ 2 / (m : ℝ)) *
                ((c_η * c_γ ^ 2 / (2 * L ^ 2) * (1 + Real.log (r : ℝ))) /
                  (c_γ / (2 * L) * S_inv))
          = ((L * Δ_f ^ 2) / (c_γ / (2 * L)) +
              (2 * L * σ ^ 2 / (m : ℝ)) * ((c_η * c_γ ^ 2 / (2 * L ^ 2)) / (c_γ / (2 * L)))) *
              ((1 + Real.log (r : ℝ)) / S_inv) := by
            field_simp [hc_γ_pos.ne', hL.ne', hS_inv_pos.ne', hm_pos.ne']
        _ = 6 * L ^ 2 * Δ_f ^ 2 * (q_max / (m : ℝ) + 1) * ((1 + Real.log (r : ℝ)) / S_inv) := by
            rw [hcoeff]
    have hcs_inv : 1 / S_inv ≤ S_dir / (r : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hS_inv_pos (sq_pos_of_pos hr_pos), one_mul, mul_comm S_dir S_inv]
      exact r_sq_le_sum_inv_mul_sum fun n ↦ lt_of_lt_of_le one_pos (hs_bounds n.1 n.2).1
    have hI_top : 6 * L ^ 2 * Δ_f ^ 2 * (q_max / (m : ℝ) + 1) * ((1 + Real.log (r : ℝ)) / S_inv) ≤
        6 * L ^ 2 * Δ_f ^ 2 * (q_max / (m : ℝ) + 1) *
          ((1 + Real.log (r : ℝ)) / (r : ℝ)) * (S_dir / (r : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hcs_inv
        (by positivity : 0 ≤ 6 * L ^ 2 * Δ_f ^ 2 * (q_max / (m : ℝ) + 1) * (1 + Real.log (r : ℝ)))
      calc 6 * L ^ 2 * Δ_f ^ 2 * (q_max / (m : ℝ) + 1) * ((1 + Real.log (r : ℝ)) / S_inv)
          = 6 * L ^ 2 * Δ_f ^ 2 * (q_max / (m : ℝ) + 1) * (1 + Real.log (r : ℝ)) * (1 / S_inv) := by
            ring
        _ ≤ 6 * L ^ 2 * Δ_f ^ 2 * (q_max / (m : ℝ) + 1) * (1 + Real.log (r : ℝ)) *
              (S_dir / (r : ℝ) ^ 2) := hmul
        _ = 6 * L ^ 2 * Δ_f ^ 2 * (q_max / (m : ℝ) + 1) *
              ((1 + Real.log (r : ℝ)) / (r : ℝ)) * (S_dir / (r : ℝ)) := by ring
    have hr2 := (le_max_right _ _).trans hround
    rw [le_div_iff₀ h1log_pos] at hr2
    have hr2' : 12 * L ^ 2 * Δ_f ^ 2 * (q_max / (m : ℝ) + 1) * (1 + Real.log (r : ℝ)) *
        (S_dir / (r : ℝ)) ≤ ε * (r : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hr2 hε.le
      calc 12 * L ^ 2 * Δ_f ^ 2 * (q_max / (m : ℝ) + 1) * (1 + Real.log (r : ℝ)) *
              (S_dir / (r : ℝ))
          = ε * (((q_max / (m : ℝ) + 1) * (12 * L ^ 2 * Δ_f ^ 2 / ε) * (S_dir / (r : ℝ))) *
              (1 + Real.log (r : ℝ))) := by field_simp [hε.ne']
        _ ≤ ε * (r : ℝ) := hm
    have hfin : 6 * L ^ 2 * Δ_f ^ 2 * (q_max / (m : ℝ) + 1) *
          ((1 + Real.log (r : ℝ)) / (r : ℝ)) * (S_dir / (r : ℝ)) ≤ ε / 2 := by
      rw [show 6 * L ^ 2 * Δ_f ^ 2 * (q_max / (m : ℝ) + 1) *
            ((1 + Real.log (r : ℝ)) / (r : ℝ)) * (S_dir / (r : ℝ)) =
          (12 * L ^ 2 * Δ_f ^ 2 * (q_max / (m : ℝ) + 1) * (1 + Real.log (r : ℝ)) *
            (S_dir / (r : ℝ))) / (2 * (r : ℝ)) by field_simp [hr_pos.ne']; ring]
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    exact (hI_mid.trans hI_top).trans hfin
  have hterm2 : 2 * L ^ 2 * σ ^ 2 *
        ((∑ n : Fin r, (η_seq n.1) ^ 3 * (τ_seq n.1 : ℝ) ^ 2 * γ_seq n.1) / W) ≤ ε / 2 := by
    have hnum2 : ∑ n : Fin r, (η_seq n.1) ^ 3 * (τ_seq n.1 : ℝ) ^ 2 * γ_seq n.1 ≤
        (c_η * c_γ / (4 * L ^ 3)) * (1 + Real.log (r : ℝ)) := by
      calc ∑ n : Fin r, (η_seq n.1) ^ 3 * (τ_seq n.1 : ℝ) ^ 2 * γ_seq n.1
          ≤ ∑ n : Fin r, (c_η * c_γ / (4 * L ^ 3)) * (1 / ((n.1 : ℝ) + 1)) :=
            Finset.sum_le_sum fun n _ ↦ by
              have hsn1 := (hs_bounds n.1 n.2).1
              have hγ_le : γ_seq n.1 ≤ c_γ := div_le_self hc_γ_pos.le hsn1
              have heq : (η_seq n.1) ^ 3 * (τ_seq n.1 : ℝ) ^ 2 * γ_seq n.1 =
                  (1 / (4 * L ^ 2)) * (η_seq n.1 * γ_seq n.1) := by
                calc (η_seq n.1) ^ 3 * (τ_seq n.1 : ℝ) ^ 2 * γ_seq n.1
                    = (η_seq n.1 * (τ_seq n.1 : ℝ)) ^ 2 * (η_seq n.1 * γ_seq n.1) := by ring
                  _ = (1 / (4 * L ^ 2)) * (η_seq n.1 * γ_seq n.1) := by
                      rw [hητ n.1]; field_simp [hL.ne']; ring
              rw [heq]
              have h1 := mul_le_mul (hη_le n.1) hγ_le
                (div_nonneg hc_γ_pos.le (lt_of_lt_of_le one_pos hsn1).le)
                (div_nonneg hc_η_pos.le (by positivity))
              refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
              have hn1_ne : ((n.1 : ℝ) + 1) ≠ 0 := by positivity
              push_cast; field_simp [hL.ne', hn1_ne]
        _ = (c_η * c_γ / (4 * L ^ 3)) * ∑ n : Fin r, (1 : ℝ) / ((n.1 : ℝ) + 1) := by
            rw [← Finset.mul_sum]
        _ ≤ (c_η * c_γ / (4 * L ^ 3)) * (1 + Real.log (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hH_le (by positivity)
    have hW_lo : (c_γ / (2 * L)) * ((r : ℝ) / Real.sqrt (q_max + 1)) ≤ W := by
      rw [hW_eq]; exact mul_le_mul_of_nonneg_left hS_inv_lo (by positivity)
    have hdiv_le : (∑ n : Fin r, (η_seq n.1) ^ 3 * (τ_seq n.1 : ℝ) ^ 2 * γ_seq n.1) / W ≤
        ((c_η * c_γ / (4 * L ^ 3)) * (1 + Real.log (r : ℝ))) /
          ((c_γ / (2 * L)) * ((r : ℝ) / Real.sqrt (q_max + 1))) :=
      (div_le_div_of_nonneg_right hnum2 hW_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hW_lo)
    have hII_mid : 2 * L ^ 2 * σ ^ 2 *
          ((∑ n : Fin r, (η_seq n.1) ^ 3 * (τ_seq n.1 : ℝ) ^ 2 * γ_seq n.1) / W) ≤
        2 * (q_max / (m : ℝ) + 1) ^ 2 * L ^ 2 * Δ_f ^ 2 * (m : ℝ) * Real.sqrt (q_max + 1) *
          ((1 + Real.log (r : ℝ)) / (r : ℝ)) := by
      refine (mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans_eq ?_
      calc 2 * L ^ 2 * σ ^ 2 * (((c_η * c_γ / (4 * L ^ 3)) * (1 + Real.log (r : ℝ))) /
              ((c_γ / (2 * L)) * ((r : ℝ) / Real.sqrt (q_max + 1))))
          = (σ ^ 2 * c_η) * Real.sqrt (q_max + 1) * ((1 + Real.log (r : ℝ)) / (r : ℝ)) := by
            field_simp [hL.ne', hc_γ_pos.ne', hr_pos.ne', hU_pos.ne']; ring
        _ = 2 * (q_max / (m : ℝ) + 1) ^ 2 * L ^ 2 * Δ_f ^ 2 * (m : ℝ) * Real.sqrt (q_max + 1) *
              ((1 + Real.log (r : ℝ)) / (r : ℝ)) := by rw [hc_η_eq]; ring
    have hr1 := (le_max_left _ _).trans hround
    rw [le_div_iff₀ h1log_pos] at hr1
    have hr1' : 4 * (q_max / (m : ℝ) + 1) ^ 2 * L ^ 2 * Δ_f ^ 2 * (m : ℝ) * Real.sqrt (q_max + 1) *
        (1 + Real.log (r : ℝ)) ≤ ε * (r : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hr1 hε.le
      calc 4 * (q_max / (m : ℝ) + 1) ^ 2 * L ^ 2 * Δ_f ^ 2 * (m : ℝ) * Real.sqrt (q_max + 1) *
              (1 + Real.log (r : ℝ))
          = ε * (((q_max / (m : ℝ) + 1) ^ 2 *
              (4 * L ^ 2 * Δ_f ^ 2 * (m : ℝ) * Real.sqrt (q_max + 1) / ε)) *
              (1 + Real.log (r : ℝ))) := by field_simp [hε.ne']
        _ ≤ ε * (r : ℝ) := hm
    refine hII_mid.trans ?_
    rw [show 2 * (q_max / (m : ℝ) + 1) ^ 2 * L ^ 2 * Δ_f ^ 2 * (m : ℝ) * Real.sqrt (q_max + 1) *
          ((1 + Real.log (r : ℝ)) / (r : ℝ)) =
        (4 * (q_max / (m : ℝ) + 1) ^ 2 * L ^ 2 * Δ_f ^ 2 * (m : ℝ) * Real.sqrt (q_max + 1) *
          (1 + Real.log (r : ℝ))) / (2 * (r : ℝ)) by field_simp [hr_pos.ne']; ring]
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  linarith [hgen, hterm1, hterm2]

/-- Exact-integer specialization of `fedcom_nonconvex_formal_bound`: when `(n + 1) / (2 c_η)` is a
positive integer for each round `n < r`, `fedcomEtaSched L c_η n = c_η / (L (n + 1))` holds with
equality and the `≤ ε` nonconvex convergence bound holds. -/
theorem fedcom_nonconvex_formal_bound_exact_nat
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg)
    (hquant : AdaptiveCompressorFamily μ_Ξ q_max quant)
    (hm : 0 < m) (hq_max : 0 ≤ q_max) (hσ : 0 < σ)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : f_star < f w₀)
    {r : ℕ} (hr : 1 ≤ r) {q_seq : ℕ → Fin m → ℝ}
    (hq : ∀ n < r, q_seq n ∈ CompVecSet m q_max)
    (hexact :
      let c_η := fedcomCEta L (fedcomDeltaF L (f w₀) f_star) m σ q_max
      ∀ n < r, ∃ k : ℕ, 1 ≤ k ∧ ((n + 1 : ℕ) : ℝ) / (2 * c_η) = (k : ℝ))
    {ε : ℝ} (hε : 0 < ε)
    (hround :
      let Δ_f := fedcomDeltaF L (f w₀) f_star
      max ((q_max / (m : ℝ) + 1) ^ 2 *
          (4 * L ^ 2 * Δ_f ^ 2 * (m : ℝ) * Real.sqrt (q_max + 1) / ε))
        ((q_max / (m : ℝ) + 1) * (12 * L ^ 2 * Δ_f ^ 2 / ε) *
          ((∑ n : Fin r, Real.sqrt (avgNormVariance (q_seq n.1) + 1)) / (r : ℝ))) ≤
        (r : ℝ) / (1 + Real.log (r : ℝ))) :
    let Δ_f := fedcomDeltaF L (f w₀) f_star; let c_η := fedcomCEta L Δ_f m σ q_max
    let τ_seq := fedcomTauSched c_η; let η_seq := fedcomEtaSched L c_η
    let γ_seq := fedcomGammaSched q_max q_seq
    let P_traj := fedcomTrajMeasure μ_Z μ_Ξ m τ_seq r
    let W := ∑ n : Fin r, η_seq n.1 * (τ_seq n.1 : ℝ) * γ_seq n.1
    (∀ n < r, η_seq n = c_η / (L * ((n + 1 : ℕ) : ℝ))) ∧
      (∑ n : Fin r, η_seq n.1 * (τ_seq n.1 : ℝ) * γ_seq n.1 *
          ∫ ω, ‖grad_f (fedcomTrajectory sg quant η_seq γ_seq τ_seq q_seq w₀ ω n.castSucc)‖ ^ 2
            ∂P_traj) / W ≤ ε := by
  intro Δ_f c_η τ_seq η_seq γ_seq P_traj W
  obtain ⟨_, _, _, _, hc_η_pos⟩ := fedcom_sched_constants_pos hs hm hq_max hσ hw₀
  refine ⟨fun n hn ↦ ?_,
    fedcom_nonconvex_formal_bound hs hsg hquant hm hq_max hσ hw₀ hr hq hε hround⟩
  obtain ⟨k, hk, hkn⟩ := hexact n hn
  exact (fedcomEtaSched_eq_of_exact_nat hc_η_pos hk hkn).2
end FormalScheduleBound

/-! ### 4. Sufficient-Statistic Bridge and Stationary / Ergodic Round Complexity -/

/-- Square-root sufficient-statistic map `h(q) = κ * √(q + 1)` induced by FedCOM-V's adaptive
server step-size. -/
def fedcomSuffStatMap (κ q : ℝ) : ℝ := κ * Real.sqrt (q + 1)

/-- Evaluating `rmsClientNorm m` on `vecMap (fedcomSuffStatMap κ) q` recovers
`κ * √(avgNormVariance q + 1)` whenever `κ ≥ 0` and `q j + 1 ≥ 0`. -/
theorem rmsClientNorm_vecMap_fedcomSuffStatMap {m : ℕ} (hm : 0 < m) {κ : ℝ} (hκ : 0 ≤ κ)
    {q : Fin m → ℝ} (hq : ∀ j, 0 ≤ q j + 1) :
    rmsClientNorm m (vecMap (fedcomSuffStatMap κ) q) = κ * Real.sqrt (avgNormVariance q + 1) := by
  have heq : vecMap (fedcomSuffStatMap κ) q = κ • fun j ↦ Real.sqrt (q j + 1) := by
    ext j; simp [vecMap_apply, fedcomSuffStatMap]
  rw [heq, (monotoneNorm_rmsClientNorm m).smul, abs_of_nonneg hκ, rmsClientNorm_sqrt_add_one hm hq]

/-- FedCOM-V's client norm `rmsClientNorm m` and map `fedcomSuffStatMap κ` (`κ > 0`) satisfy
`ErrorSuffStatAssump`. -/
theorem errorSuffStatAssump_fedcom {m : ℕ} (hm : 0 < m) {q_max : ℝ} (hq_max : 0 < q_max)
    {κ : ℝ} (hκ : 0 < κ) :
    ErrorSuffStatAssump m q_max (rmsClientNorm m) (fedcomSuffStatMap κ) where
  hm := hm
  hq_max := hq_max
  hN := monotoneNorm_rmsClientNorm m
  h_pos := by simp [fedcomSuffStatMap, hκ]
  h_cont := continuousOn_const.mul (continuousOn_id.add continuousOn_const).sqrt
  h_mono x hx _ _ hxy :=
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by linarith [hx.1]) (by linarith)) hκ

/-- FedCOM-V's `O(log(1 / ε) / ε)` sufficient-statistic family
`ε ↦ fedcomSuffStatMap (A * log(1 / ε) / ε)` (`A > 0`) satisfies `AsymptoticConvAssump` with
polynomial exponents `p₁ = 1` and `p₂ = 2`. -/
theorem asymptoticConvAssump_fedcom {m : ℕ} (hm : 0 < m) {q_max : ℝ} (hq_max : 0 < q_max)
    {A : ℝ} (hA : 0 < A) :
    AsymptoticConvAssump m q_max (rmsClientNorm m)
      (fun ε ↦ fedcomSuffStatMap (A * Real.log (1 / ε) / ε)) := by
  have hU_pos : 0 < Real.sqrt (q_max + 1) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨1, 2, A, A * Real.sqrt (q_max + 1), Real.exp (-1), one_pos, two_pos, hA, by positivity,
    Real.exp_pos (-1), fun ε hε ↦ ?_⟩
  have hu_pos : 0 < 1 / ε := one_div_pos.mpr hε.1
  have he_le : Real.exp 1 ≤ 1 / ε := by
    rw [le_div_iff₀ hε.1]
    calc Real.exp 1 * ε ≤ Real.exp 1 * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left hε.2 (Real.exp_pos 1).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hlog1 : 1 ≤ Real.log (1 / ε) := by
    have h := Real.log_le_log (Real.exp_pos 1) he_le
    rwa [Real.log_exp] at h
  have hlog_u : Real.log (1 / ε) ≤ 1 / ε := by linarith [Real.log_le_sub_one_of_pos hu_pos]
  set κ : ℝ := A * Real.log (1 / ε) / ε
  have hκ_pos : 0 < κ := div_pos (mul_pos hA (lt_of_lt_of_le one_pos hlog1)) hε.1
  refine ⟨errorSuffStatAssump_fedcom hm hq_max hκ_pos, ?_, ?_⟩
  · rw [Real.rpow_one, rMin_def]
    have hrmin : rmsClientNorm m (fun _ ↦ fedcomSuffStatMap κ 0) = κ := by
      simp [fedcomSuffStatMap, rmsClientNorm_const hm, abs_of_pos hκ_pos]
    rw [hrmin]; exact div_le_div_of_nonneg_right (by nlinarith) hε.1.le
  · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, rMax_def]
    have hrmax : rmsClientNorm m (fun _ ↦ fedcomSuffStatMap κ q_max) =
        κ * Real.sqrt (q_max + 1) := by
      rw [rmsClientNorm_const hm, abs_of_pos (by dsimp only [fedcomSuffStatMap]; positivity)]
      rfl
    rw [hrmax]
    have h1 : A * Real.log (1 / ε) ≤ A * (1 / ε) := mul_le_mul_of_nonneg_left hlog_u hA.le
    calc (A * Real.log (1 / ε) / ε) * Real.sqrt (q_max + 1)
        ≤ (A * (1 / ε) / ε) * Real.sqrt (q_max + 1) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hε.1.le) hU_pos.le
      _ = A * Real.sqrt (q_max + 1) / ε ^ 2 := by field_simp [hε.1.ne']

private lemma r_div_one_add_log_ge {B μ_Q U ε : ℝ} (hB : 1 ≤ B) (hμ1 : 1 ≤ μ_Q)
    (hμU : μ_Q ≤ U) (hε0 : 0 < ε) (hε_e : ε ≤ Real.exp (-1)) (hε_U : ε ≤ 1 / (8 * B * U)) :
    let r := ⌈4 * B * Real.log (1 / ε) * (μ_Q / ε)⌉₊
    1 ≤ r ∧ 4 * B * (1 / ε) ≤ (r : ℝ) ∧
      B * (μ_Q / ε) ≤ (r : ℝ) / (1 + Real.log (r : ℝ)) := by
  intro r
  have hU1 : 1 ≤ U := hμ1.trans hμU
  set u : ℝ := 1 / ε
  have hu_pos : 0 < u := one_div_pos.mpr hε0
  have he_le : Real.exp 1 ≤ u := by
    rw [le_div_iff₀ hε0]
    calc Real.exp 1 * ε ≤ Real.exp 1 * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left hε_e (Real.exp_pos 1).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hu1 : 1 ≤ u := (Real.one_le_exp zero_le_one).trans he_le
  have hlog1 : 1 ≤ Real.log u := by
    have h := Real.log_le_log (Real.exp_pos 1) he_le
    rwa [Real.log_exp] at h
  have hlog_u : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
  have h8BU_pos : 0 < 8 * B * U := by positivity
  have h8BU_le : 8 * B * U ≤ u := by
    rw [le_div_iff₀ hε0]; linarith [(le_div_iff₀ h8BU_pos).mp hε_U]
  set x : ℝ := 4 * B * Real.log u * (μ_Q / ε)
  have hx_eq : x = 4 * B * (Real.log u * μ_Q) * u := by dsimp only [x, u]; ring
  have hprod1 : 1 ≤ Real.log u * μ_Q := one_le_mul_of_one_le_of_one_le hlog1 hμ1
  have hx_ge_4Bu : 4 * B * u ≤ x := by
    rw [hx_eq]
    calc 4 * B * u = (4 * B * u) * 1 := (mul_one _).symm
      _ ≤ (4 * B * u) * (Real.log u * μ_Q) :=
          mul_le_mul_of_nonneg_left hprod1 (by positivity)
      _ = 4 * B * (Real.log u * μ_Q) * u := by ring
  have hx_ge_4 : 4 ≤ x := by nlinarith
  have hr1 : 1 ≤ r := Nat.ceil_pos.mpr (by linarith)
  have hr_ge_x : x ≤ (r : ℝ) := Nat.le_ceil x
  have hr_le_2x : (r : ℝ) ≤ 2 * x := by
    linarith [(Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le]
  have h2x_u3 : 2 * x ≤ u ^ 3 := by
    have h1 : 8 * B * μ_Q ≤ u := by
      linarith [mul_le_mul_of_nonneg_left hμU (by positivity : 0 ≤ 8 * B)]
    have h2 : (8 * B * μ_Q) * Real.log u ≤ u * u :=
      mul_le_mul h1 hlog_u (by linarith) hu_pos.le
    calc 2 * x = ((8 * B * μ_Q) * Real.log u) * u := by rw [hx_eq]; ring
      _ ≤ (u * u) * u := mul_le_mul_of_nonneg_right h2 hu_pos.le
      _ = u ^ 3 := by ring
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hlog_r : Real.log (r : ℝ) ≤ 3 * Real.log u := by
    refine (Real.log_le_log hr_pos (hr_le_2x.trans h2x_u3)).trans_eq ?_
    rw [Real.log_pow]; norm_num
  have h1log_pos : 0 < 1 + Real.log (r : ℝ) := by
    linarith [Real.log_nonneg (Nat.one_le_cast.mpr hr1)]
  have h1log_le : 1 + Real.log (r : ℝ) ≤ 4 * Real.log u := by linarith
  refine ⟨hr1, hx_ge_4Bu.trans hr_ge_x, ?_⟩
  calc B * (μ_Q / ε)
      = x / (4 * Real.log u) := by
        dsimp only [x]; field_simp [(lt_of_lt_of_le one_pos hlog1).ne']
    _ ≤ x / (1 + Real.log (r : ℝ)) :=
        div_le_div_of_nonneg_left (by linarith) h1log_pos h1log_le
    _ ≤ (r : ℝ) / (1 + Real.log (r : ℝ)) :=
        div_le_div_of_nonneg_right hr_ge_x h1log_pos.le

private lemma fedcomTauSched_le_linear {c_η : ℝ} (hc_η : 0 < c_η) (n : ℕ) :
    (fedcomTauSched c_η n : ℝ) ≤ (1 / (2 * c_η) + 1) * ((n + 1 : ℕ) : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  have hceil : (⌈((n + 1 : ℕ) : ℝ) / (2 * c_η)⌉₊ : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) / (2 * c_η) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  rw [fedcomTauSched, Nat.cast_max, Nat.cast_one]
  refine max_le ?_ ?_
  · calc (1 : ℝ) ≤ 1 * ((n + 1 : ℕ) : ℝ) := by linarith
      _ ≤ (1 / (2 * c_η) + 1) * ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith [div_pos one_pos (mul_pos two_pos hc_η)])
            (by positivity)
  · calc (⌈((n + 1 : ℕ) : ℝ) / (2 * c_η)⌉₊ : ℝ)
        ≤ ((n + 1 : ℕ) : ℝ) / (2 * c_η) + ((n + 1 : ℕ) : ℝ) := by linarith
      _ = (1 / (2 * c_η) + 1) * ((n + 1 : ℕ) : ℝ) := by ring

private lemma fedcom_round_max_le {m : ℕ} {q_max L Δ_f U μ_Q ε avg : ℝ}
    (hqm1_nn : 0 ≤ q_max / (m : ℝ) + 1) (hμ1 : 1 ≤ μ_Q) (hε : 0 < ε)
    (havg : avg ≤ (3 / 2) * μ_Q) :
    let B := max 1 (max
      ((q_max / (m : ℝ) + 1) ^ 2 * (4 * L ^ 2 * Δ_f ^ 2 * (m : ℝ) * U))
      ((q_max / (m : ℝ) + 1) * (18 * L ^ 2 * Δ_f ^ 2)))
    max ((q_max / (m : ℝ) + 1) ^ 2 * (4 * L ^ 2 * Δ_f ^ 2 * (m : ℝ) * U / ε))
      ((q_max / (m : ℝ) + 1) * (12 * L ^ 2 * Δ_f ^ 2 / ε) * avg) ≤ B * (μ_Q / ε) := by
  intro B
  have hB1 : 1 ≤ B := le_max_left 1 _
  refine max_le ?_ ?_
  · have hb1 : (q_max / (m : ℝ) + 1) ^ 2 * (4 * L ^ 2 * Δ_f ^ 2 * (m : ℝ) * U) ≤ B :=
      (le_max_left _ _).trans (le_max_right 1 _)
    calc (q_max / (m : ℝ) + 1) ^ 2 * (4 * L ^ 2 * Δ_f ^ 2 * (m : ℝ) * U / ε)
        = ((q_max / (m : ℝ) + 1) ^ 2 * (4 * L ^ 2 * Δ_f ^ 2 * (m : ℝ) * U)) * (1 / ε) := by ring
      _ ≤ (B * μ_Q) * (1 / ε) :=
          mul_le_mul_of_nonneg_right (hb1.trans (by nlinarith)) (one_div_nonneg.mpr hε.le)
      _ = B * (μ_Q / ε) := by ring
  · have hb2 : (q_max / (m : ℝ) + 1) * (18 * L ^ 2 * Δ_f ^ 2) ≤ B :=
      (le_max_right _ _).trans (le_max_right 1 _)
    have hm1 := mul_le_mul_of_nonneg_left havg
      (by positivity : 0 ≤ (q_max / (m : ℝ) + 1) * (12 * L ^ 2 * Δ_f ^ 2 / ε))
    refine hm1.trans ?_
    calc (q_max / (m : ℝ) + 1) * (12 * L ^ 2 * Δ_f ^ 2 / ε) * ((3 / 2) * μ_Q)
        = ((q_max / (m : ℝ) + 1) * (18 * L ^ 2 * Δ_f ^ 2)) * (μ_Q / ε) := by ring
      _ ≤ B * (μ_Q / ε) :=
          mul_le_mul_of_nonneg_right hb2 (div_nonneg (by linarith) hε.le)

/-- Target communication-round count `⌈C₁ log(1 / ε) (μ_Q / ε)⌉₊` for accuracy `ε`. -/
def fedcomRoundCount (C₁ ε μ_Q : ℝ) : ℕ := ⌈C₁ * Real.log (1 / ε) * (μ_Q / ε)⌉₊

/-- Ergodic round-complexity theorem for FedCOM-V: if the Cesàro average of
`√(avgNormVariance (q_seq n) + 1)` converges to `μ_Q`, there exist explicit positive constants
`C₁, C₂, ε_th > 0` such that `fedcomTauSched c_η n ≤ C₂ (n + 1)` for all `n` and choosing
`fedcomRoundCount C₁ ε μ_Q = ⌈C₁ log(1 / ε) (μ_Q / ε)⌉₊` for `ε ∈ (0, ε_th]` achieves weighted
expected squared gradient norm at most `ε`. -/
theorem fedcom_ergodic_round_complexity
    {d m : ℕ} {Z Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ]
    {μ_Z : Measure Z} {μ_Ξ : Measure Ξ} [IsProbabilityMeasure μ_Z] [IsProbabilityMeasure μ_Ξ]
    {L f_star σ q_max : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg)
    (hquant : AdaptiveCompressorFamily μ_Ξ q_max quant)
    (hm : 0 < m) (hq_max : 0 ≤ q_max) (hσ : 0 < σ)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : f_star < f w₀)
    {q_seq : ℕ → Fin m → ℝ} (hq : ∀ n, q_seq n ∈ CompVecSet m q_max)
    {μ_Q : ℝ}
    (htend : Tendsto
      (fun r : ℕ ↦ (∑ n : Fin r, Real.sqrt (avgNormVariance (q_seq n.1) + 1)) / (r : ℝ))
      atTop (𝓝 μ_Q)) :
    let Δ_f := fedcomDeltaF L (f w₀) f_star; let c_η := fedcomCEta L Δ_f m σ q_max
    let τ_seq := fedcomTauSched c_η; let η_seq := fedcomEtaSched L c_η
    let γ_seq := fedcomGammaSched q_max q_seq
    ∃ C₁ C₂ ε_th : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < ε_th ∧
      (∀ n : ℕ, (τ_seq n : ℝ) ≤ C₂ * ((n + 1 : ℕ) : ℝ)) ∧
      ∀ ε ∈ Set.Ioc 0 ε_th,
        1 ≤ fedcomRoundCount C₁ ε μ_Q ∧
          (∑ n : Fin (fedcomRoundCount C₁ ε μ_Q), η_seq n.1 * (τ_seq n.1 : ℝ) * γ_seq n.1 *
              ∫ ω, ‖grad_f (fedcomTrajectory sg quant η_seq γ_seq τ_seq q_seq w₀ ω n.castSucc)‖ ^ 2
                ∂(fedcomTrajMeasure μ_Z μ_Ξ m τ_seq (fedcomRoundCount C₁ ε μ_Q))) /
            (∑ n : Fin (fedcomRoundCount C₁ ε μ_Q), η_seq n.1 * (τ_seq n.1 : ℝ) * γ_seq n.1) ≤
              ε := by
  intro Δ_f c_η τ_seq η_seq γ_seq
  obtain ⟨_, _, hqm1_pos, _, hc_η_pos⟩ := fedcom_sched_constants_pos hs hm hq_max hσ hw₀
  let U : ℝ := Real.sqrt (q_max + 1)
  have hU_pos : 0 < U := Real.sqrt_pos.mpr (by linarith)
  have hs_mem (n : ℕ) : 1 ≤ Real.sqrt (avgNormVariance (q_seq n) + 1) ∧
      Real.sqrt (avgNormVariance (q_seq n) + 1) ≤ U := by
    obtain ⟨hq0, hqm⟩ := avgNormVariance_mem_compInterval hm (hq n)
    exact ⟨Real.one_le_sqrt.mpr (by linarith), Real.sqrt_le_sqrt (by linarith)⟩
  have hμ1 : 1 ≤ μ_Q := ge_of_tendsto htend <| (eventually_ge_atTop 1).mono fun r hr ↦ by
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    rw [one_le_div hr_pos]
    calc (r : ℝ) = ∑ _n : Fin r, (1 : ℝ) := by simp
      _ ≤ ∑ n : Fin r, Real.sqrt (avgNormVariance (q_seq n.1) + 1) :=
          Finset.sum_le_sum fun n _ ↦ (hs_mem n.1).1
  have hμU : μ_Q ≤ U := le_of_tendsto htend <| (eventually_ge_atTop 1).mono fun r hr ↦ by
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    rw [div_le_iff₀ hr_pos]
    calc ∑ n : Fin r, Real.sqrt (avgNormVariance (q_seq n.1) + 1)
        ≤ ∑ _n : Fin r, U := Finset.sum_le_sum fun n _ ↦ (hs_mem n.1).2
      _ = U * (r : ℝ) := by simp [mul_comm]
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp <|
    htend.eventually (Iio_mem_nhds (by linarith : μ_Q < (3 / 2) * μ_Q))
  let B : ℝ := max 1 (max
    ((q_max / (m : ℝ) + 1) ^ 2 * (4 * L ^ 2 * Δ_f ^ 2 * (m : ℝ) * U))
    ((q_max / (m : ℝ) + 1) * (18 * L ^ 2 * Δ_f ^ 2)))
  have hB1 : 1 ≤ B := le_max_left 1 _
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos hB1
  let C₁ : ℝ := 4 * B
  let C₂ : ℝ := 1 / (2 * c_η) + 1
  let ε_th : ℝ := min (min (Real.exp (-1)) (1 / (8 * B * U))) (1 / ((R₀ + 1 : ℕ) : ℝ))
  have hC₁_pos : 0 < C₁ := mul_pos (by norm_num) hB_pos
  have hC₂_pos : 0 < C₂ := add_pos (div_pos one_pos (mul_pos two_pos hc_η_pos)) one_pos
  have hε_th_pos : 0 < ε_th := lt_min
    (lt_min (Real.exp_pos (-1)) (div_pos one_pos (mul_pos (mul_pos (by norm_num) hB_pos) hU_pos)))
    (div_pos one_pos (Nat.cast_pos.mpr (Nat.succ_pos R₀)))
  refine ⟨C₁, C₂, ε_th, hC₁_pos, hC₂_pos, hε_th_pos,
    fedcomTauSched_le_linear hc_η_pos, fun ε hε ↦ ?_⟩
  have hε_e : ε ≤ Real.exp (-1) := hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_U : ε ≤ 1 / (8 * B * U) := hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_R : ε ≤ 1 / ((R₀ + 1 : ℕ) : ℝ) := hε.2.trans (min_le_right _ _)
  obtain ⟨hr1, hr_ge_u, hr_log⟩ := r_div_one_add_log_ge hB1 hμ1 hμU hε.1 hε_e hε_U
  let r_ε : ℕ := fedcomRoundCount C₁ ε μ_Q
  have hR₀_le : R₀ ≤ r_ε := by
    have hR1_pos : (0 : ℝ) < (R₀ + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos R₀)
    have h1 : ((R₀ + 1 : ℕ) : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε.1]; linarith [(le_div_iff₀ hR1_pos).mp hε_R]
    have h2 : ((R₀ : ℕ) : ℝ) ≤ (r_ε : ℝ) := by
      have : (R₀ : ℝ) ≤ ((R₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
      dsimp only [r_ε, fedcomRoundCount, C₁]
      nlinarith [hB1, h1, hr_ge_u]
    exact Nat.cast_le.mp h2
  have havg_le : (∑ n : Fin r_ε, Real.sqrt (avgNormVariance (q_seq n.1) + 1)) / (r_ε : ℝ) ≤
      (3 / 2) * μ_Q := le_of_lt (hR₀ r_ε hR₀_le)
  refine ⟨hr1, fedcom_nonconvex_formal_bound hs hsg hquant hm hq_max hσ hw₀ hr1
    (fun n _ ↦ hq n) hε.1 ?_⟩
  exact (fedcom_round_max_le hqm1_pos.le hμ1 hε.1 havg_le).trans hr_log

/-- Stationary Markov-network round-complexity theorem for FedCOM-V: under
`MarkovNetworkAssump C M μ` and any stationary policy `π`, the stationary expected compression
factor `μ_Q = ∑ c, μ c * √(avgNormVariance (π c) + 1)` equals
`tildeR (rmsClientNorm m) (fedcomSuffStatMap 1) μ π`, and there exist explicit positive constants
`C₁, C₂, ε_th > 0` such that for every `ε ∈ (0, ε_th]`, choosing
`r_ε = fedcomRoundCount C₁ ε μ_Q` achieves expected squared gradient norm at most `ε` with
`networkChainLaw`-probability at least
`1 - 2 e exp(-μ_Q r_ε / (288 √(q_max + 1) max(1, ProbabilityTheory.mixingTime M μ (1 / 8))))`. -/
theorem fedcom_stationary_round_complexity
    {d m : ℕ} {Z Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ]
    {μ_Z : Measure Z} {μ_Ξ : Measure Ξ} [IsProbabilityMeasure μ_Z] [IsProbabilityMeasure μ_Ξ]
    {L f_star σ q_max : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
    {M : Matrix C C ℝ} {μ : C → ℝ} (hM : MarkovNetworkAssump C M μ)
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg)
    (hquant : AdaptiveCompressorFamily μ_Ξ q_max quant)
    (hm : 0 < m) (hq_max : 0 ≤ q_max) (hσ : 0 < σ)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : f_star < f w₀)
    {π : C → Fin m → ℝ} (hπ : IsStationaryPolicy q_max π) :
    let μ_Q := ∑ c : C, μ c * Real.sqrt (avgNormVariance (π c) + 1)
    let Δ_f := fedcomDeltaF L (f w₀) f_star; let c_η := fedcomCEta L Δ_f m σ q_max
    let τ_seq := fedcomTauSched c_η; let η_seq := fedcomEtaSched L c_η
    let T_mix := max 1 (ProbabilityTheory.mixingTime M μ (1 / 8))
    μ_Q = tildeR (rmsClientNorm m) (fedcomSuffStatMap 1) μ π ∧
      ∃ C₁ C₂ ε_th : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < ε_th ∧
        (∀ n : ℕ, (τ_seq n : ℝ) ≤ C₂ * ((n + 1 : ℕ) : ℝ)) ∧
        ∀ ε ∈ Set.Ioc 0 ε_th,
          1 ≤ fedcomRoundCount C₁ ε μ_Q ∧
            1 - 2 * Real.exp 1 * Real.exp (-μ_Q * (fedcomRoundCount C₁ ε μ_Q : ℝ) /
                (288 * Real.sqrt (q_max + 1) * (T_mix : ℝ))) ≤
              hM.networkChainLaw.real {ω_net |
                (∑ n : Fin (fedcomRoundCount C₁ ε μ_Q), η_seq n.1 * (τ_seq n.1 : ℝ) *
                    fedcomGammaSched q_max (fun k ↦ π (ω_net k)) n.1 *
                    ∫ ω, ‖grad_f (fedcomTrajectory sg quant η_seq
                      (fedcomGammaSched q_max (fun k ↦ π (ω_net k))) τ_seq
                      (fun k ↦ π (ω_net k)) w₀ ω n.castSucc)‖ ^ 2
                      ∂(fedcomTrajMeasure μ_Z μ_Ξ m τ_seq (fedcomRoundCount C₁ ε μ_Q))) /
                  (∑ n : Fin (fedcomRoundCount C₁ ε μ_Q), η_seq n.1 * (τ_seq n.1 : ℝ) *
                    fedcomGammaSched q_max (fun k ↦ π (ω_net k)) n.1) ≤ ε} := by
  intro μ_Q Δ_f c_η τ_seq η_seq T_mix
  obtain ⟨_, _, hqm1_pos, _, hc_η_pos⟩ := fedcom_sched_constants_pos hs hm hq_max hσ hw₀
  let U : ℝ := Real.sqrt (q_max + 1)
  have hU_pos : 0 < U := Real.sqrt_pos.mpr (by linarith)
  have hs_c (c : C) : 1 ≤ Real.sqrt (avgNormVariance (π c) + 1) ∧
      Real.sqrt (avgNormVariance (π c) + 1) ≤ U := by
    obtain ⟨hq0, hqm⟩ := avgNormVariance_mem_compInterval hm (hπ c)
    exact ⟨Real.one_le_sqrt.mpr (by linarith), Real.sqrt_le_sqrt (by linarith)⟩
  have hμ_tilde : μ_Q = tildeR (rmsClientNorm m) (fedcomSuffStatMap 1) μ π := by
    dsimp only [μ_Q]; rw [tildeR_def]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [rmsClientNorm_vecMap_fedcomSuffStatMap hm zero_le_one
      (fun j ↦ by linarith [(hπ c j).1]), one_mul]
  have hμ1 : 1 ≤ μ_Q := by
    calc (1 : ℝ) = ∑ c : C, μ c * 1 := by simp [hM.sum_mu]
      _ ≤ ∑ c : C, μ c * Real.sqrt (avgNormVariance (π c) + 1) :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hs_c c).1 (hM.mu_nonneg c)
  have hμU : μ_Q ≤ U := by
    calc ∑ c : C, μ c * Real.sqrt (avgNormVariance (π c) + 1)
        ≤ ∑ c : C, μ c * U :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hs_c c).2 (hM.mu_nonneg c)
      _ = U := by rw [← Finset.sum_mul, hM.sum_mu, one_mul]
  let B : ℝ := max 1 (max
    ((q_max / (m : ℝ) + 1) ^ 2 * (4 * L ^ 2 * Δ_f ^ 2 * (m : ℝ) * U))
    ((q_max / (m : ℝ) + 1) * (18 * L ^ 2 * Δ_f ^ 2)))
  have hB1 : 1 ≤ B := le_max_left 1 _
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos hB1
  let C₁ : ℝ := 4 * B
  let C₂ : ℝ := 1 / (2 * c_η) + 1
  let ε_th : ℝ := min (Real.exp (-1)) (1 / (8 * B * U))
  have hC₁_pos : 0 < C₁ := mul_pos (by norm_num) hB_pos
  have hC₂_pos : 0 < C₂ := add_pos (div_pos one_pos (mul_pos two_pos hc_η_pos)) one_pos
  have hε_th_pos : 0 < ε_th := lt_min (Real.exp_pos (-1))
    (div_pos one_pos (mul_pos (mul_pos (by norm_num) hB_pos) hU_pos))
  refine ⟨hμ_tilde, C₁, C₂, ε_th, hC₁_pos, hC₂_pos, hε_th_pos,
    fedcomTauSched_le_linear hc_η_pos, fun ε hε ↦ ?_⟩
  obtain ⟨hr1, _, hr_log⟩ := r_div_one_add_log_ge hB1 hμ1 hμU hε.1
    (hε.2.trans (min_le_left _ _)) (hε.2.trans (min_le_right _ _))
  let r_ε : ℕ := fedcomRoundCount C₁ ε μ_Q
  let Good : Set (ℕ → C) := {ω_net |
    (∑ n : Fin r_ε, η_seq n.1 * (τ_seq n.1 : ℝ) *
        fedcomGammaSched q_max (fun k ↦ π (ω_net k)) n.1 *
        ∫ ω, ‖grad_f (fedcomTrajectory sg quant η_seq
          (fedcomGammaSched q_max (fun k ↦ π (ω_net k))) τ_seq
          (fun k ↦ π (ω_net k)) w₀ ω n.castSucc)‖ ^ 2
          ∂(fedcomTrajMeasure μ_Z μ_Ξ m τ_seq r_ε)) /
      (∑ n : Fin r_ε, η_seq n.1 * (τ_seq n.1 : ℝ) *
        fedcomGammaSched q_max (fun k ↦ π (ω_net k)) n.1) ≤ ε}
  refine ⟨hr1, ?_⟩
  change 1 - 2 * Real.exp 1 * Real.exp (-μ_Q * (r_ε : ℝ) /
      (288 * Real.sqrt (q_max + 1) * (T_mix : ℝ))) ≤ hM.networkChainLaw.real Good
  let g_obs (c : C) : ℝ := Real.sqrt (avgNormVariance (π c) + 1) / U
  have hg_Icc (c : C) : g_obs c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [(hs_c c).1]) hU_pos.le, (div_le_one hU_pos).mpr (hs_c c).2⟩
  let μ_meas := probVecMeasure μ hM.prob.nonneg hM.prob.sum_eq_one
  let κ_kern := stochasticMatrixKernel M hM.stoch.nonneg hM.stoch.row_sum
  have hκ_eq (u v : C) : (κ_kern u {v}).toReal = M u v := by
    rw [stochasticMatrixKernel_apply_singleton, ENNReal.toReal_ofReal (hM.stoch.nonneg u v)]
  have hμ_meas (v : C) : (μ_meas {v}).toReal = μ v := by
    simpa only [Measure.real] using
      probVecMeasure_real_singleton μ hM.prob.nonneg hM.prob.sum_eq_one v
  have hstat_sum (v : C) : ∑ u : C, μ u * M u v = μ v := by
    have hs_eq := (isStationaryMeasure_iff M μ).mp hM.stat
    simpa [Matrix.vecMul, dotProduct] using congrFun hs_eq v
  have hmix_ex : ∃ t : ℕ, ProbabilityTheory.mixingDist M μ t ≤ 1 / 8 :=
    ⟨M.mixingTime μ (1 / 8), by
      rw [ProbabilityTheory.mixingDist_eq_maxTvDist]
      exact hM.isPrimitive.maxTvDist_mixingTime_le hM.stoch hM.stat
        ⟨hM.prob.nonneg, hM.prob.sum_eq_one⟩ (by norm_num)⟩
  have hchern := ProbabilityTheory.stationary_markovChain_chernoff_le μ_meas κ_kern hκ_eq hμ_meas
    hstat_sum hmix_ex hg_Icc (ν := 1 / 2) (by norm_num) (by norm_num) r_ε
  dsimp only at hchern
  have hμ_f : ∑ c : C, μ c * g_obs c = μ_Q / U := by
    dsimp only [g_obs, μ_Q]; simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]
  let Bad : Set (ℕ → C) :=
    {ω_net | (1 / 2) * (∑ c : C, μ c * g_obs c) ≤
      |(∑ k ∈ Finset.range r_ε, g_obs (ω_net k)) / (r_ε : ℝ) - ∑ c : C, μ c * g_obs c|}
  have hBad_meas : MeasurableSet Bad := by
    have hg_meas : Measurable g_obs := fun s _ ↦ (Set.toFinite (g_obs ⁻¹' s)).measurableSet
    have hsum_m : Measurable (fun ω_net : ℕ → C ↦
        |(∑ k ∈ Finset.range r_ε, g_obs (ω_net k)) / (r_ε : ℝ) - ∑ c : C, μ c * g_obs c|) :=
      continuous_abs.measurable.comp (((Finset.measurable_sum _ fun k _ ↦
        hg_meas.comp (measurable_pi_apply k)).div_const _).sub measurable_const)
    exact measurableSet_le measurable_const hsum_m
  have hsub_good : Badᶜ ⊆ Good := fun ω_net hnot ↦ by
    simp only [Bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hnot
    have hdiff_lt : (∑ k ∈ Finset.range r_ε, g_obs (ω_net k)) / (r_ε : ℝ) - (μ_Q / U) ≤
        (1 / 2) * (μ_Q / U) := by
      rw [hμ_f] at hnot
      exact (le_abs_self _).trans hnot.le
    have hsum_eq : (∑ k ∈ Finset.range r_ε, g_obs (ω_net k)) / (r_ε : ℝ) =
        ((∑ n : Fin r_ε, Real.sqrt (avgNormVariance (π (ω_net n.1)) + 1)) / (r_ε : ℝ)) / U := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g_obs (ω_net k)) r_ε]
      dsimp only [g_obs]; rw [← Finset.sum_div, div_right_comm]
    rw [hsum_eq] at hdiff_lt
    have havg_le : (∑ n : Fin r_ε, Real.sqrt (avgNormVariance (π (ω_net n.1)) + 1)) / (r_ε : ℝ) ≤
        (3 / 2) * μ_Q := by
      have hm := mul_le_mul_of_nonneg_right
        (by linarith : ((∑ n : Fin r_ε, Real.sqrt (avgNormVariance (π (ω_net n.1)) + 1)) /
          (r_ε : ℝ)) / U ≤ (3 / 2) * (μ_Q / U)) hU_pos.le
      rwa [div_mul_cancel₀ _ hU_pos.ne',
        show (3 / 2) * (μ_Q / U) * U = (3 / 2) * μ_Q by field_simp [hU_pos.ne']] at hm
    refine fedcom_nonconvex_formal_bound hs hsg hquant hm hq_max hσ hw₀ hr1
      (fun n _ ↦ hπ (ω_net n)) hε.1 ?_
    exact (fedcom_round_max_le hqm1_pos.le hμ1 hε.1 havg_le).trans hr_log
  have hT_pos : (0 : ℝ) < (T_mix : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le one_pos (le_max_left 1 _))
  have hexp_eq : -(1 / 2 : ℝ) ^ 2 * (∑ c : C, μ c * g_obs c) * (r_ε : ℝ) / (72 * (T_mix : ℝ)) =
      -μ_Q * (r_ε : ℝ) / (288 * U * (T_mix : ℝ)) := by
    rw [hμ_f]; field_simp [hU_pos.ne', hT_pos.ne']; ring
  rw [hexp_eq] at hchern
  have hP_compl : hM.networkChainLaw.real Badᶜ = 1 - hM.networkChainLaw.real Bad := by
    rw [Measure.real, Measure.real, measure_compl hBad_meas (measure_ne_top _ _),
      measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hmono : hM.networkChainLaw.real Badᶜ ≤ hM.networkChainLaw.real Good :=
    measureReal_mono hsub_good
  rw [MarkovNetworkAssump.networkChainLaw_def] at hP_compl hmono ⊢
  linarith [hchern, hP_compl, hmono]

/-! ### 5. Joint Non-Vacuity Witness -/

/-- Joint non-vacuous FedCOM-V instance on `d = 2` dimensions, `m = 2` clients, maximum variance
`q_max = 4`, smooth quadratic objective `f(w) = ‖w‖^2 / 2` starting at `w₀ = (2, 0)`, genuine
noisy Rademacher stochastic gradients (`σ = 1`) on `fairCoinMeasure`, adaptive Alistarh-style QSGD
quantization `adaptiveQsgdQuantizer 2` on `qsgdMeasure 2`, and a 2-state primitive Markov network
chain with non-constant state-dependent stationary policy `π`. -/
theorem exists_fedcom_nonvacuous_instance :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (grad_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (w₀ : EuclideanSpace ℝ (Fin 2))
      (sg : Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (M : Matrix (Fin 2) (Fin 2) ℝ) (μ : Fin 2 → ℝ) (π : Fin 2 → Fin 2 → ℝ),
      SmoothLowerBoundedAssump 1 0 f grad_f ∧
      0 < f w₀ ∧
      UnbiasedBoundedVarSGOracle Optimization.fairCoinMeasure grad_f 1 sg ∧
      (∀ w, ∫ z, ‖sg z w - grad_f w‖ ^ 2 ∂Optimization.fairCoinMeasure = 1) ∧
      AdaptiveCompressorFamily (qsgdMeasure 2) 4 (adaptiveQsgdQuantizer 2) ∧
      MarkovNetworkAssump (Fin 2) M μ ∧
      IsStationaryPolicy 4 π ∧
      π 0 ≠ π 1 ∧
      ErrorSuffStatAssump 2 4 (rmsClientNorm 2) (fedcomSuffStatMap 1) ∧
      AsymptoticConvAssump 2 4 (rmsClientNorm 2)
        (fun ε ↦ fedcomSuffStatMap (Real.log (1 / ε) / ε)) := by
  let f (w : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖w‖ ^ 2 / 2
  let grad_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hw₀_pos : 0 < f w₀ := by
    have hw_n : ‖w₀‖ = 2 := by simp [w₀]
    dsimp only [f]; rw [hw_n]; norm_num
  have hs : SmoothLowerBoundedAssump 1 0 f grad_f :=
    ⟨one_pos, TauCeti.hasLipschitzGrad_half_norm_sq, fun w ↦ by dsimp only [f]; positivity⟩
  let sg (z : Bool) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
    w + (Optimization.rademacherCompressor z e₀ - e₀)
  have hC := Optimization.isUnbiasedCompressor_rademacherCompressor (H := EuclideanSpace ℝ (Fin 2))
  have hsg_meas : StronglyMeasurable (Function.uncurry sg) := by
    have hm1 : StronglyMeasurable
        (fun p : Bool × EuclideanSpace ℝ (Fin 2) ↦ p.2) :=
      stronglyMeasurable_id.comp_measurable measurable_snd
    have hm2 : StronglyMeasurable
        (fun p : Bool × EuclideanSpace ℝ (Fin 2) ↦
          Optimization.rademacherCompressor p.1 e₀ - e₀) :=
      ((Optimization.stronglyMeasurable_uncurry_rademacherCompressor.comp_measurable
        (measurable_fst.prodMk measurable_const)).sub stronglyMeasurable_const)
    exact hm1.add hm2
  have hsg_var_eq (w : EuclideanSpace ℝ (Fin 2)) :
      ∫ z, ‖sg z w - grad_f w‖ ^ 2 ∂Optimization.fairCoinMeasure = 1 := by
    have hsub : ∀ z, sg z w - grad_f w = Optimization.rademacherCompressor z e₀ - e₀ :=
      fun z ↦ by simp [sg, grad_f]
    simp_rw [hsub]
    rw [Optimization.integral_norm_rademacherCompressor_sub_sq e₀, he₀_norm, one_pow]
  have hsg : UnbiasedBoundedVarSGOracle Optimization.fairCoinMeasure grad_f 1 sg :=
    ⟨zero_le_one, hsg_meas,
      fun w ↦ (memLp_const w).add (hC.memLp_sub e₀),
      fun w ↦ by
        dsimp only [sg, grad_f]
        rw [integral_add (integrable_const w) (hC.integrable_sub e₀),
          integral_const, probReal_univ, one_smul, hC.integral_sub_eq_zero e₀, add_zero]; rfl,
      fun w ↦ by rw [hsg_var_eq w, one_pow]⟩
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.flipChainFinTwo
  let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hM_sto := Matrix.isStochasticMatrix_flipChainFinTwo
  have hM_prim : M.IsPrimitive := ⟨hM_sto.nonneg, 1, Nat.zero_lt_one, fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.flipChainFinTwo_apply]⟩
  obtain ⟨hM_irred, hM_aper⟩ := (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic M).mp hM_prim
  have hM : MarkovNetworkAssump (Fin 2) M μ :=
    ⟨inferInstance, hM_sto, hM_irred, hM_aper,
      ⟨fun _ ↦ by norm_num [μ], by norm_num [Fin.sum_univ_two, μ]⟩,
      by rw [isStationaryMeasure_iff]; ext v
         fin_cases v <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, M, μ,
           Matrix.flipChainFinTwo_apply]⟩
  let π : Fin 2 → Fin 2 → ℝ := fun c j ↦ if c = 0 then (if j = 0 then 1 else 2) else 3
  have hπ : IsStationaryPolicy 4 π := fun c j ↦ by
    fin_cases c <;> fin_cases j <;> norm_num [π]
  have hπ_ne : π 0 ≠ π 1 := fun h ↦ by
    have h0 := congrFun h 0; norm_num [π] at h0
  have hass := errorSuffStatAssump_fedcom (by decide : 0 < 2) (by norm_num : (0 : ℝ) < 4) one_pos
  have hasymp : AsymptoticConvAssump 2 4 (rmsClientNorm 2)
      (fun ε ↦ fedcomSuffStatMap (Real.log (1 / ε) / ε)) := by
    simpa [one_mul] using asymptoticConvAssump_fedcom (by decide : 0 < 2)
      (by norm_num : (0 : ℝ) < 4) one_pos
  exact ⟨f, grad_f, w₀, sg, M, μ, π, hs, hw₀_pos, hsg, hsg_var_eq,
    adaptiveCompressorFamily_adaptiveQsgdQuantizer 2 4,
    hM, hπ, hπ_ne, hass, hasymp⟩

end Papers.arxiv_2301_04430
