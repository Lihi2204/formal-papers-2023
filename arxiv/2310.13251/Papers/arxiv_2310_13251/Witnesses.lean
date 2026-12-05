module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiangshan Wang, Zheng Peng, "Stochastic Conjugate Frameworks for Nonconvex and Nonsmooth
Optimization", arXiv:2310.13251, https://arxiv.org/abs/2310.13251. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2310_13251.OuterConvergence

import Papers.arxiv_2310_13251.SwitchingVariant
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Non-Vacuity Witnesses and Discrepancy Counterexamples

Concrete domain witnesses verifying that the joint hypothesis bundles of the main convergence
theorems in `Papers.arxiv_2310_13251` are inhabited on non-degenerate, non-stationary,
genuinely stochastic multi-component trajectories, together with compiling counterexamples for the
ascent-sign restart discrepancy (`SCG.tex` lines 491, 538, 584, 606, 675) and the composite
gradient-mapping substitution (`SCG.tex` Section 4.4, line 630).

## Main declarations

* `Papers.arxiv_2310_13251.twoComponentQuadObj`,
  `Papers.arxiv_2310_13251.twoComponentQuadGrad`: two-component quadratic objective
  `f₀(w) = 2 w²`, `f₁(w) = (5 / 2) w²` (`f₀ ≠ f₁`) on `H = ℝ` with `5`-average smooth
  gradients and `(2 / 9)`-gradient dominance around `wStar = 0`.
* `Papers.arxiv_2310_13251.twoComponentQuad_stochastic_trajectory_witness`: genuinely stochastic
  (`b = 1 < n = 2`, `v₁(0) ≠ v₁(1)`), non-stationary (`w₀(ω) = 1 ≠ 0 = wStar`) trajectory on
  `Ω = Fin 2` with non-zero Fletcher–Reeves updates `β₁(ω) = betaFR (v₀ ω) (v₁ ω) > 0` and
  momentum `γ = 1 / 5 ∈ (0, 1)`, jointly inhabiting and instantiating `theorem1_alg2`.
* `Papers.arxiv_2310_13251.twoComponentQuad_nonstationary_trajectory_witness`: 2-step trajectory
  jointly inhabiting `Thm1ParamCond`, `Thm3ParamCond`, and `theorem1_alg2`.
* `Papers.arxiv_2310_13251.contraction_regime_joint_witness`: parameter witness (`0 < c₂ < 1`,
  `1 < α`) jointly inhabiting `Thm1ParamCond`, `Thm3ParamCond`, `scgXi < 1`, `scgXiSt < 1`, and
  `scgXiPrime < 1` for `Theorem 2`, `Theorem 4`, and `Corollary 2`.
* `Papers.arxiv_2310_13251.not_wolfe_curvature_of_pos_init_dir`,
  `Papers.arxiv_2310_13251.twoComponentQuad_pos_init_dir_not_wolfe`: counterexamples showing
  that the unnegated initial direction `d₀ = v₀` (`v₀ ≠ 0`) violates the strong Wolfe curvature
  condition `\label{Wolfe2}` for every `c₂ > 0`.
* `Papers.arxiv_2310_13251.composite_grad_norm_gt_gradMapping_norm_witness`,
  `Papers.arxiv_2310_13251.composite_outer_epoch_grad_norm_gt_gradMapping_witness`: composite
  objective `f(w) = w + w² / 2`, `φ(w) = |w|` at `w = 0`, `η = 1` where
  `‖∇f(0)‖² = 1 > 0 = ‖G₁(0)‖²` and `ξ * ‖G₁(0)‖² < ξ * ‖∇f(0)‖²` for `0 < ξ`.
* `Papers.arxiv_2310_13251.nonzero_composite_stochastic_theorem1_witness`: genuinely stochastic
  (`b = 1 < n = 2`) nonzero nonsmooth composite (`φ w = |w| ≠ 0`) trajectory witness with
  `w₀ = 2 ≠ 0` and `γ = 1 / 3`, instantiating `theorem1_alg2`.
* See [`ExtendedWitnesses.lean`](ExtendedWitnesses.lean) for multi-epoch non-degenerate witnesses
  jointly inhabiting `Algorithm 1`, `Algorithm 2`, `Algorithm 4`, `Corollary 1`, `Corollary 2`, and
  nonzero composite `Theorem 2` / `Theorem 4`, as well as deterministic `w_m^{(s)}`
  counterexamples.

## Source correspondence

Read against `SCG.tex`:
* Section 2 & Section 4: joint non-vacuity of the parameter, average-smoothness,
  gradient-dominance, composite, switching, and outer-contraction hypotheses.
* Section 3 & Section 4 (lines 439, 491, 538, 584, 606, 675 vs. line 362 & line 1238):
  counterexamples for `d_0^{(s)} = v_0^{(s)}`.
* Section 4.4 (line 630) & Section 5.1 (line 833): composite counterexamples to
  `‖∇f(w)‖² ≤ ‖G_η(w)‖²` and outer-epoch substitution.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2310_13251

/-! ### Non-degenerate two-component quadratic witness -/

section QuadraticWitness

/-- Two-component quadratic objective on `ℝ`: `f₀(w) = 2 w²`, `f₁(w) = (5 / 2) w²`. -/
def twoComponentQuadObj : Fin 2 → ℝ → ℝ
  | 0, w => 2 * w ^ 2
  | 1, w => (5 / 2) * w ^ 2

/-- Component gradients of `twoComponentQuadObj`: `g₀(w) = 4 w`, `g₁(w) = 5 w`. -/
def twoComponentQuadGrad : Fin 2 → ℝ → ℝ
  | 0, w => 4 * w
  | 1, w => 5 * w

/-- `twoComponentQuadObj 0 ≠ twoComponentQuadObj 1` (genuine multi-component heterogeneity). -/
theorem twoComponentQuadObj_zero_ne_one : twoComponentQuadObj 0 ≠ twoComponentQuadObj 1 := by
  intro h
  have h1 := congrFun h 1
  simp only [twoComponentQuadObj, one_pow, mul_one] at h1
  norm_num at h1

/-- Finite-sum objective `TauCeti.finiteSumObj twoComponentQuadObj w = (9 / 4) * w ^ 2`. -/
theorem finiteSumObj_twoComponentQuad (w : ℝ) :
    TauCeti.finiteSumObj twoComponentQuadObj w = (9 / 4) * w ^ 2 := by
  simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two, twoComponentQuadObj]
  norm_num; ring

/-- Finite-sum gradient `TauCeti.finiteSumGrad twoComponentQuadGrad w = (9 / 2) * w`. -/
theorem finiteSumGrad_twoComponentQuad (w : ℝ) :
    TauCeti.finiteSumGrad twoComponentQuadGrad w = (9 / 2) * w := by
  simp only [TauCeti.finiteSumGrad_def, Fin.sum_univ_two, twoComponentQuadGrad]
  norm_num; ring

lemma hasFDerivAt_const_mul_sq_witness (c w : ℝ) :
    HasFDerivAt (fun t : ℝ ↦ c * t ^ 2) (innerSL ℝ (2 * c * w)) w := by
  have hd : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * w) w := by
    simpa [pow_one, mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 w).const_mul c
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext
  simp [innerSL_apply_apply]

/-- `twoComponentQuadObj` has `5`-average Lipschitz gradients. -/
theorem hasAvgSmoothGrad_twoComponentQuad :
    HasAvgSmoothGrad 5 twoComponentQuadObj twoComponentQuadGrad := by
  refine ⟨by norm_num, fun i w ↦ ?_, fun x y ↦ ?_⟩
  · fin_cases i
    · have h0 : twoComponentQuadObj 0 = fun t : ℝ ↦ 2 * t ^ 2 := rfl
      have hg0 : twoComponentQuadGrad 0 w = 2 * 2 * w := by
        simp only [twoComponentQuadGrad]; ring
      change HasFDerivAt (twoComponentQuadObj 0) (innerSL ℝ (twoComponentQuadGrad 0 w)) w
      rw [h0, hg0]
      exact hasFDerivAt_const_mul_sq_witness 2 w
    · have h1 : twoComponentQuadObj 1 = fun t : ℝ ↦ (5 / 2) * t ^ 2 := rfl
      have hg1 : twoComponentQuadGrad 1 w = 2 * (5 / 2) * w := by
        simp only [twoComponentQuadGrad]; ring
      change HasFDerivAt (twoComponentQuadObj 1) (innerSL ℝ (twoComponentQuadGrad 1 w)) w
      rw [h1, hg1]
      exact hasFDerivAt_const_mul_sq_witness (5 / 2) w
  · simp only [Fin.sum_univ_two, twoComponentQuadGrad, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x - y)]

/-- `TauCeti.finiteSumObj twoComponentQuadObj` is `(2 / 9)`-gradient dominant around `0`. -/
theorem isGradientDominant_twoComponentQuad :
    IsGradientDominant (TauCeti.finiteSumObj twoComponentQuadObj)
      (TauCeti.finiteSumGrad twoComponentQuadGrad) (0 : ℝ → EReal) (2 / 9) (0 : ℝ) := by
  refine ⟨by norm_num, by simp, fun w _ η hη ↦ ?_⟩
  simp only [TauCeti.compositeObj_zero_right (TauCeti.finiteSumObj twoComponentQuadObj),
    TauCeti.gradMapping_zero_regularizer (TauCeti.finiteSumGrad twoComponentQuadGrad) hη,
    finiteSumObj_twoComponentQuad, finiteSumGrad_twoComponentQuad, Real.norm_eq_abs, sq_abs]
  exact le_of_eq (by ring)

private lemma memLp_fin2 (f0 : Fin 2 → ℝ) :
    MemLp f0 2 (ProbabilityTheory.uniformFinMeasure 2 (by omega)) :=
  MemLp.of_discrete

private lemma integrable_fin2 (f0 : Fin 2 → ℝ) :
    Integrable f0 (ProbabilityTheory.uniformFinMeasure 2 (by omega)) :=
  Integrable.of_finite

private lemma convex_epigraph_zero :
    Convex ℝ {p : ℝ × ℝ | ((0 : ℝ → EReal) p.1) ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb _
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at hp hq ⊢
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

private lemma isProper_zero : TauCeti.IsProper (0 : ℝ → EReal) := by
  have h0 : (fun x : ℝ ↦ ((0 : ℝ → ℝ) x : EReal)) = (0 : ℝ → EReal) := by ext x; rfl
  exact h0 ▸ TauCeti.isProper_coe (0 : ℝ → ℝ)

/-- Parameter admissibility `Thm1ParamCond 2 1 1 5 (1 / 5) (1 / 4)` for mini-batch `b = 1 < n = 2`.
-/
theorem thm1ParamCond_twoComponentQuad_stochastic :
    Thm1ParamCond 2 1 1 5 (1 / 5) (1 / 4) := by
  rw [thm1ParamCond_iff]; norm_num

/-- Parameter admissibility `Thm1ParamCond 2 2 2 5 1 (1 / 4)`. -/
theorem thm1ParamCond_twoComponentQuad :
    Thm1ParamCond 2 2 2 5 1 (1 / 4) := by
  rw [thm1ParamCond_iff]; norm_num

/-- Parameter admissibility `Thm3ParamCond 2 2 2 1 5 1 (1 / 4)`. -/
theorem thm3ParamCond_twoComponentQuad :
    Thm3ParamCond 2 2 2 1 5 1 (1 / 4) := by
  rw [thm3ParamCond_one_right]; exact thm1ParamCond_twoComponentQuad

/-! #### Genuinely stochastic (`b = 1 < n = 2`) Fletcher–Reeves trajectory witness -/

private def stochBatch : ℕ → Fin 2 → Finset (Fin 2)
  | _, 0 => {0}
  | _, 1 => {1}

/-- Step size `2 / 9` for the stochastic 1-epoch witness. -/
def stochStep : ℕ → Fin 2 → ℝ≥0
  | _, _ => ⟨2 / 9, by norm_num⟩

/-- SARAH gradient estimator trajectory for the stochastic 1-epoch witness. -/
def stochV : ℕ → Fin 2 → ℝ
  | 0, _ => 9 / 2
  | 1, 0 => 37 / 10
  | 1, 1 => 7 / 2
  | _ + 2, _ => 0

/-- Fletcher–Reeves conjugate parameter sequence for the stochastic 1-epoch witness. -/
def stochBeta (k : ℕ) (ω : Fin 2) : ℝ :=
  betaFR (stochV (k - 1) ω) (stochV k ω)

private def stochD : ℕ → Fin 2 → ℝ
  | 0, _ => -9 / 2
  | 1, ω => -stochV 1 ω + stochBeta 1 ω * (-9 / 2)
  | _ + 2, _ => 0

private def stochY : ℕ → Fin 2 → ℝ
  | 0, _ => 0
  | 1, ω => 4 / 5 + (2 / 9 : ℝ) * stochD 1 ω
  | _ + 2, _ => 0

/-- Stochastic 1-epoch iterate sequence on `Ω = Fin 2` with `w₀(ω) = 1`, `w₁(ω) = 4 / 5`, and
genuinely random `w₂(0) ≠ w₂(1)`. -/
def stochIterate : ℕ → Fin 2 → ℝ
  | 0, _ => 1
  | 1, _ => 4 / 5
  | 2, ω => scgMomentumStep (1 / 5) (4 / 5) (stochY 1 ω)
  | _ + 3, _ => 0

private lemma stoch_unif_batch (j : ℕ) :
    IsUniformMiniBatchGiven (ProbabilityTheory.uniformFinMeasure 2 (by omega))
      (⊥ : MeasurableSpace (Fin 2)) 1 (stochBatch (j + 1)) := by
  refine isUniformMiniBatchGiven_of_indep bot_le
    (measurable_of_finite (stochBatch (j + 1)))
    (fun ω ↦ by fin_cases ω <;> simp [stochBatch, Finset.mem_powersetCard])
    (ProbabilityTheory.indep_bot_right _)
    (fun S hS ↦ ?_)
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_powersetCard.1 hS).2
  fin_cases i
  · have hset : {ω : Fin 2 | stochBatch (j + 1) ω = {(0 : Fin 2)}} = {(0 : Fin 2)} := by
      ext ω; fin_cases ω <;> simp [stochBatch]
    change (ProbabilityTheory.uniformFinMeasure 2 (by omega)).real
      {ω : Fin 2 | stochBatch (j + 1) ω = {(0 : Fin 2)}} = ((Nat.choose 2 1 : ℕ) : ℝ)⁻¹
    rw [hset, ProbabilityTheory.uniformFinMeasure_real_singleton]
    norm_num
  · have hset : {ω : Fin 2 | stochBatch (j + 1) ω = {(1 : Fin 2)}} = {(1 : Fin 2)} := by
      ext ω; fin_cases ω <;> simp [stochBatch]
    change (ProbabilityTheory.uniformFinMeasure 2 (by omega)).real
      {ω : Fin 2 | stochBatch (j + 1) ω = {(1 : Fin 2)}} = ((Nat.choose 2 1 : ℕ) : ℝ)⁻¹
    rw [hset, ProbabilityTheory.uniformFinMeasure_real_singleton]
    norm_num

/-- Genuinely stochastic (`b = 1 < n = 2`, `v₁(0) ≠ v₁(1)`), non-stationary
(`w₀(ω) = 1 ≠ 0 = wStar`) trajectory witness on `Ω = Fin 2` with non-zero Fletcher–Reeves
conjugate parameters `stochBeta 1 ω = betaFR (v₀ ω) (v₁ ω) > 0` and momentum
`γ = 1 / 5 ∈ (0, 1)`, instantiating `theorem1_alg2` directly. -/
theorem twoComponentQuad_stochastic_trajectory_witness :
    stochV 1 0 ≠ stochV 1 1 ∧ (∀ ω, 0 < stochBeta 1 ω) ∧ (∀ ω, stochIterate 0 ω ≠ 0) ∧
      ((1 : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range 2,
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad twoComponentQuadGrad) (0 : ℝ → EReal)
            (stochStep k ω) (stochIterate k ω)‖ ^ 2
            ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) ≤
        (scgXi 1 19 (3 / 4) (2 / 9) (1 / 4) * (1 - 3 / 4) ^ 2 * (1 + 3 / 4)) /
            ((1 / 5) * 19 * (1 + 2 * (1 / 4 : ℝ) ^ 2) * (3 / 4) ^ 2) *
          ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj twoComponentQuadObj) (0 : ℝ → EReal)
              (stochIterate 0 ω) -
            TauCeti.compositeObj (TauCeti.finiteSumObj twoComponentQuadObj) (0 : ℝ → EReal)
              (0 : ℝ)) ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) +
          scgXi 1 19 (3 / 4) (2 / 9) (1 / 4) *
            ∫ ω, ‖TauCeti.finiteSumGrad twoComponentQuadGrad (stochIterate 0 ω)‖ ^ 2
              ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) := by
  refine ⟨by simp [stochV]; norm_num, fun ω ↦ ?_, fun _ ↦ by simp [stochIterate], ?_⟩
  · fin_cases ω <;> simp [stochBeta, stochV, betaFR_def] <;> norm_num
  let ℱ₀ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)) :=
    Filtration.const ℕ (⊥ : MeasurableSpace (Fin 2)) bot_le
  simpa only [Nat.cast_one] using theorem1_alg2 (φ := (0 : ℝ → EReal)) (ℱ := ℱ₀) (w := stochIterate)
    (y := stochY) (d := stochD) (v := stochV) (η := stochStep) (B := stochBatch) (β := stochBeta)
    (η₂ := 1 / 4) (c₂ := 9 / 10) (α := 19) (βHat := 3 / 4) (γ := 1 / 5) (η₁ := 2 / 9) (wStar := 0)
    le_rfl (by omega) le_rfl hasAvgSmoothGrad_twoComponentQuad
    isProper_zero continuous_const.lowerSemicontinuous convex_epigraph_zero
    (by norm_num) (by norm_num) (fun _ ↦ by simp)
    (fun k _ ω ↦ by
      change (2 / 9 : ℝ) ≤ (2 / 9 : ℝ)
      exact le_rfl)
    (fun k hk ω ↦ by
      simp only [Finset.mem_range] at hk
      rw [scgProxStep_zero_regularizer]
      interval_cases k
      · rw [show (stochStep 0 ω : ℝ) = 2 / 9 from rfl]
        simp [stochY, stochIterate, stochD]
      · rw [show (stochStep 1 ω : ℝ) = 2 / 9 from rfl]
        simp [stochY, stochIterate, stochD])
    (fun k hk ω ↦ by
      simp only [Finset.mem_range] at hk
      interval_cases k
      · simp [stochIterate, stochY, scgMomentumStep_def]; norm_num
      · rfl)
    (fun k hk ω ↦ by
      simp only [Finset.mem_Icc] at hk
      have hk1 : k = 1 := by omega
      subst hk1; simp [stochD])
    (fun ω ↦ by simp [stochV, stochIterate, finiteSumGrad_twoComponentQuad])
    (fun j hj ω ↦ by
      have hj0 : j = 0 := by omega
      subst hj0
      fin_cases ω <;>
        simp [stochBatch, stochIterate, stochV, sarahGradUpdate_def,
          ProbabilityTheory.miniBatchAvg_singleton, twoComponentQuadGrad] <;> norm_num)
    (fun j _ ↦ stoch_unif_batch j)
    (fun k hk ω ↦ by
      simp only [Finset.mem_Icc] at hk
      have hk1 : k = 1 := by omega
      subst hk1; simp [stochBeta, abs_of_nonneg (betaFR_nonneg _ _)])
    (fun k hk ω ↦ by
      simp only [Finset.mem_Icc] at hk
      have hk1 : k = 1 := by omega
      subst hk1; fin_cases ω <;> simp [stochV] <;> norm_num)
    (fun j hj ↦ by
      have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hj01 with rfl | rfl
      · rw [show stochIterate 0 = fun _ ↦ (1 : ℝ) from funext fun ω ↦ by fin_cases ω <;> rfl]
        exact stronglyMeasurable_const
      · rw [show stochIterate 1 = fun _ ↦ (4 / 5 : ℝ) from funext fun ω ↦ by fin_cases ω <;> rfl]
        exact stronglyMeasurable_const)
    (fun j hj ↦ by
      have hj0 : j = 0 := by omega
      subst hj0
      rw [show stochV 0 = fun _ ↦ (9 / 2 : ℝ) from funext fun ω ↦ by fin_cases ω <;> rfl]
      exact stronglyMeasurable_const)
    (memLp_fin2 _) (fun _ _ ↦ memLp_fin2 _) (integrable_fin2 _) (integrable_fin2 _)
    (fun _ _ ↦ integrable_fin2 _)
    (by norm_num) (by norm_num) (by rw [phiAux_def]; norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ thm1ParamCond_twoComponentQuad_stochastic
    (fun k _ ω ↦ by
      change (2 / 9 : ℝ) ≤ 1 / 4
      norm_num)
    (fun ω ↦ by simp [stochD, stochIterate, finiteSumGrad_twoComponentQuad]; norm_num)
    (fun k hk ω ↦ by
      have hk0 : k = 0 := by omega
      subst hk0; fin_cases ω <;> simp [stochV, stochD] <;> norm_num)
    (fun _ _ ↦ integrable_fin2 _)
    ⟨by simp, fun x _ ↦ by
      change TauCeti.compositeObj (TauCeti.finiteSumObj twoComponentQuadObj) 0 0 ≤
        TauCeti.compositeObj (TauCeti.finiteSumObj twoComponentQuadObj) 0 x
      simp only [TauCeti.compositeObj_zero_right, finiteSumObj_twoComponentQuad,
        zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4) (sq_nonneg x)⟩

/-! #### 2-step trajectory and contraction-regime parameter witnesses -/

/-- Initial iterate sequence `w₀ = 1 ≠ 0`, `w₁ = w₂ = 0` on `Fin 2`. -/
def witnessIterate : ℕ → Fin 2 → ℝ
  | 0, _ => 1
  | _, _ => 0

/-- Step-size sequence `η_k = 2 / 9` on `Fin 2`. -/
def witnessStep : ℕ → Fin 2 → ℝ≥0
  | _, _ => ⟨2 / 9, by norm_num⟩

private def witnessBatch : ℕ → Fin 2 → Finset (Fin 2)
  | _, _ => Finset.univ

private def witnessV : ℕ → Fin 2 → ℝ
  | 0, _ => 9 / 2
  | _, _ => 0

private def witnessD : ℕ → Fin 2 → ℝ
  | 0, _ => -9 / 2
  | _, _ => 0

private def witnessY : ℕ → Fin 2 → ℝ
  | _, _ => 0

private lemma witness_unif_batch (j : ℕ) :
    IsUniformMiniBatchGiven (ProbabilityTheory.uniformFinMeasure 2 (by omega))
      (⊥ : MeasurableSpace (Fin 2)) 2 (witnessBatch (j + 1)) := by
  refine isUniformMiniBatchGiven_of_indep bot_le
    (measurable_const : Measurable[⊤] (witnessBatch (j + 1)))
    (fun _ ↦ by simp [witnessBatch, Finset.mem_powersetCard])
    (ProbabilityTheory.indep_bot_right _)
    (fun S hS ↦ ?_)
  have hSu : S = Finset.univ := Finset.eq_univ_of_card S (Finset.mem_powersetCard.1 hS).2
  subst hSu
  have hset : {ω : Fin 2 | witnessBatch (j + 1) ω = Finset.univ} = Set.univ := by
    ext ω; simp [witnessBatch]
  rw [hset]; simp

/-- Non-degenerate, non-stationary (`w₀(ω) = 1 ≠ 0 = wStar`) 2-step trajectory witness on `Fin 2`
jointly inhabiting `Thm1ParamCond`, `Thm3ParamCond`, and `theorem1_alg2`. -/
theorem twoComponentQuad_nonstationary_trajectory_witness :
    ∃ (η₁ c₂ α βHat : ℝ) (η₂ : ℝ≥0) (wStar : ℝ),
      1 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 2 ∧ 2 ≤ (2 : ℕ) ∧
      HasAvgSmoothGrad 5 twoComponentQuadObj twoComponentQuadGrad ∧
      ((1 : ℝ) ∈ Set.Ioc 0 1) ∧ 0 < η₁ ∧
      Thm1ParamCond 2 2 2 5 1 (η₂ : ℝ) ∧
      Thm3ParamCond 2 2 2 1 5 1 (η₂ : ℝ) ∧
      0 ≤ c₂ ∧ c₂ < 1 ∧ phiAux c₂ ≤ α ∧ 0 < βHat ∧ βHat < 1 ∧
      (∀ ω, witnessIterate 0 ω ≠ wStar) ∧
      (∀ x, TauCeti.finiteSumObj twoComponentQuadObj wStar ≤
        TauCeti.finiteSumObj twoComponentQuadObj x) ∧
      ((2 : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range 3,
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad twoComponentQuadGrad) (0 : ℝ → EReal)
            (witnessStep k ω) (witnessIterate k ω)‖ ^ 2
            ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) ≤
        (scgXi 2 α βHat η₁ (η₂ : ℝ) * (1 - βHat) ^ 2 * (1 + βHat)) /
            ((1 : ℝ) * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2) *
          ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj twoComponentQuadObj) (0 : ℝ → EReal)
              (witnessIterate 0 ω) -
            TauCeti.compositeObj (TauCeti.finiteSumObj twoComponentQuadObj) (0 : ℝ → EReal)
              wStar) ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) +
          scgXi 2 α βHat η₁ (η₂ : ℝ) *
            ∫ ω, ‖TauCeti.finiteSumGrad twoComponentQuadGrad (witnessIterate 0 ω)‖ ^ 2
              ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) := by
  refine ⟨2 / 9, 0, 1, 1 / 2, ⟨1 / 4, by norm_num⟩, 0,
    by omega, le_rfl, le_rfl, hasAvgSmoothGrad_twoComponentQuad,
    ⟨zero_lt_one, le_rfl⟩, by norm_num, thm1ParamCond_twoComponentQuad,
    thm3ParamCond_twoComponentQuad, le_rfl, zero_lt_one, by simp, by norm_num, by norm_num,
    fun _ ↦ by simp [witnessIterate],
    fun x ↦ by
      simp only [finiteSumObj_twoComponentQuad, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4) (sq_nonneg x), ?_⟩
  let ℱ₀ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)) :=
    Filtration.const ℕ (⊥ : MeasurableSpace (Fin 2)) bot_le
  exact theorem1_alg2 (φ := (0 : ℝ → EReal)) (ℱ := ℱ₀) (w := witnessIterate) (y := witnessY)
    (d := witnessD) (v := witnessV) (η := witnessStep) (B := witnessBatch) (β := fun _ _ ↦ 0)
    (by omega) le_rfl le_rfl hasAvgSmoothGrad_twoComponentQuad
    isProper_zero continuous_const.lowerSemicontinuous convex_epigraph_zero
    (by norm_num) (by norm_num) (fun _ ↦ by simp)
    (fun k _ ω ↦ by
      change (2 / 9 : ℝ) ≤ (2 / 9 : ℝ)
      exact le_rfl)
    (fun k hk ω ↦ by
      simp only [Finset.mem_range] at hk
      rw [scgProxStep_zero_regularizer]
      interval_cases k
      · rw [show (witnessStep 0 ω : ℝ) = 2 / 9 from rfl]
        simp [witnessY, witnessIterate, witnessD]
      · simp [witnessY, witnessIterate, witnessD, witnessStep]
      · simp [witnessY, witnessIterate, witnessD, witnessStep])
    (fun k hk ω ↦ by
      simp only [Finset.mem_range] at hk
      interval_cases k <;> simp [witnessIterate, witnessY, scgMomentumStep_def])
    (fun k hk ω ↦ by
      simp only [Finset.mem_Icc] at hk
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with rfl | rfl <;> simp [witnessD, witnessV])
    (fun ω ↦ by simp [witnessV, witnessIterate, finiteSumGrad_twoComponentQuad])
    (fun j hj ω ↦ by
      interval_cases j
      · simp [witnessBatch, witnessIterate, witnessV, sarahGradUpdate_def,
          ProbabilityTheory.miniBatchAvg_def, twoComponentQuadGrad]
        norm_num
      · simp [witnessBatch, witnessIterate, witnessV])
    (fun j _ ↦ witness_unif_batch j)
    (fun k _ ω ↦ by simp [betaFR_nonneg])
    (fun k hk ω ↦ by
      simp only [Finset.mem_Icc] at hk
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with rfl | rfl
      · simp [witnessV]; norm_num
      · simp [witnessV])
    (fun j hj ↦ by
      interval_cases j
      · rw [show witnessIterate 0 = fun _ ↦ (1 : ℝ) from funext fun ω ↦ by fin_cases ω <;> rfl]
        exact stronglyMeasurable_const
      · rw [show witnessIterate 1 = fun _ ↦ (0 : ℝ) from funext fun ω ↦ by fin_cases ω <;> rfl]
        exact stronglyMeasurable_const
      · rw [show witnessIterate 2 = fun _ ↦ (0 : ℝ) from funext fun ω ↦ by fin_cases ω <;> rfl]
        exact stronglyMeasurable_const)
    (fun j hj ↦ by
      interval_cases j
      · rw [show witnessV 0 = fun _ ↦ (9 / 2 : ℝ) from funext fun ω ↦ by fin_cases ω <;> rfl]
        exact stronglyMeasurable_const
      · rw [show witnessV 1 = fun _ ↦ (0 : ℝ) from funext fun ω ↦ by fin_cases ω <;> rfl]
        exact stronglyMeasurable_const)
    (memLp_fin2 _) (fun _ _ ↦ memLp_fin2 _) (integrable_fin2 _) (integrable_fin2 _)
    (fun _ _ ↦ integrable_fin2 _)
    le_rfl zero_lt_one (by simp) (by norm_num) ⟨zero_lt_one, le_rfl⟩
    thm1ParamCond_twoComponentQuad
    (fun k _ ω ↦ by
      change (2 / 9 : ℝ) ≤ (1 / 4 : ℝ)
      norm_num)
    (fun ω ↦ by simp [witnessD, witnessIterate, finiteSumGrad_twoComponentQuad]; norm_num)
    (fun k hk ω ↦ by
      interval_cases k <;> simp [witnessV, witnessD])
    (fun _ _ ↦ integrable_fin2 _)
    ⟨by simp, fun x _ ↦ by
      change TauCeti.compositeObj (TauCeti.finiteSumObj twoComponentQuadObj) 0 0 ≤
        TauCeti.compositeObj (TauCeti.finiteSumObj twoComponentQuadObj) 0 x
      simp only [TauCeti.compositeObj_zero_right, finiteSumObj_twoComponentQuad,
        zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4) (sq_nonneg x)⟩

/-- Contraction-regime parameter witness (`c₂ = 1 / 5 ∈ (0, 1)`, `α = 2 > 1`) jointly satisfying
`phiAux c₂ ≤ α`, `Thm1ParamCond`, `Thm3ParamCond`, `scgXi < 1`, `scgXiSt < 1`, and `scgXiPrime < 1`
(`Theorem 2`, `Theorem 4`, and `Corollary 2`). -/
theorem contraction_regime_joint_witness :
    phiAux (1 / 5) ≤ 2 ∧
      Thm1ParamCond 2 1 9000 (1 / 1000) 1 (1 / 2) ∧
      Thm3ParamCond 2 1 9000 ((9000 - 1) / 3) (1 / 1000) 1 (1 / 2) ∧
      scgXi 9000 2 (1 / 10) (1 / 2) (1 / 2) < 1 ∧
      scgXiSt 9000 ((9000 - 1) / 3) 2 (1 / 10) (1 / 2) (1 / 2) < 1 ∧
      scgXiPrime 9000 2000 (1 / 2) 1 < 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [phiAux_def]; norm_num
  · rw [thm1ParamCond_iff]; norm_num
  · rw [thm3ParamCond_iff]; norm_num
  · rw [scgXi_def]; norm_num
  · refine (scgXiSt_le_scgXi 9000 ((9000 - 1) / 3) (by norm_num) (by norm_num)
      (by norm_num) (1 / 2) (1 / 2)).trans_lt ?_
    rw [scgXi_def]; norm_num
  · rw [scgXiPrime_def]; norm_num

end QuadraticWitness

/-! ### Counterexamples for Formalization Notes Items 1 and 3 -/

section DiscrepancyCounterexamples

/-- If an epoch initializes with the unnegated gradient `d₀ = v₀` (`v₀ ≠ 0`) rather than
`d₀ = -v₀`, then for every `0 < c₂` and every next-step estimator `v₁ : H`, the strong Wolfe
curvature condition `|⟪v₁, d₀⟫_ℝ| ≤ -c₂ * ⟪v₀, d₀⟫_ℝ` fails (`SCG.tex` lines 491, 538, 584, 606,
675 vs. Algorithm 2 line 362 and Appendix A line 1238). -/
theorem not_wolfe_curvature_of_pos_init_dir {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v₀ d₀ : H} {c₂ : ℝ} (hv₀ : v₀ ≠ 0) (hd₀ : d₀ = v₀)
    (hc₂ : 0 < c₂) (v₁ : H) :
    ¬ (|⟪v₁, d₀⟫_ℝ| ≤ -c₂ * ⟪v₀, d₀⟫_ℝ) := by
  rw [hd₀, real_inner_self_eq_norm_sq]
  have hpos : 0 < c₂ * ‖v₀‖ ^ 2 := mul_pos hc₂ (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hv₀))
  have habs : 0 ≤ |⟪v₁, v₀⟫_ℝ| := abs_nonneg _
  linarith

/-- Concrete instance on `twoComponentQuadObj` at `w₀ = 1`: setting `d₀ = ∇f(1)` (without the
minus sign) makes the strong Wolfe curvature condition impossible for every `0 < c₂` and `v₁ : ℝ`.
-/
theorem twoComponentQuad_pos_init_dir_not_wolfe {c₂ : ℝ} (hc₂ : 0 < c₂) (v₁ : ℝ) :
    let v₀ : ℝ := TauCeti.finiteSumGrad twoComponentQuadGrad 1;
    ¬ (|⟪v₁, v₀⟫_ℝ| ≤ -c₂ * ⟪v₀, v₀⟫_ℝ) := by
  dsimp only
  refine not_wolfe_curvature_of_pos_init_dir ?_ rfl hc₂ v₁
  rw [finiteSumGrad_twoComponentQuad]; norm_num

private lemma convex_epigraph_abs :
    Convex ℝ {p : ℝ × ℝ | ((|p.1| : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb _
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hp hq ⊢
  calc |a * p.1 + b * q.1| ≤ |a * p.1| + |b * q.1| := abs_add_le _ _
    _ = a * |p.1| + b * |q.1| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * p.2 + b * q.2 := add_le_add (mul_le_mul_of_nonneg_left hp ha)
      (mul_le_mul_of_nonneg_left hq hb)

/-- Composite objective `f(w) = w + w² / 2`, `g(w) = w + 1`, `φ(w) = |w|` on `ℝ` at `w = 0` and
`η = 1`: `0` is the exact composite minimizer (`G₁(0) = 0`), while `‖g(0)‖² = 1 > 0`
(`SCG.tex` Section 4.4, line 630). -/
theorem composite_grad_norm_gt_gradMapping_norm_witness :
    let g : ℝ → ℝ := fun w ↦ w + 1;
    let φ : ℝ → EReal := fun w ↦ ((|w| : ℝ) : EReal);
    TauCeti.gradMapping g φ 1 0 = 0 ∧
      ‖TauCeti.gradMapping g φ 1 0‖ ^ 2 < ‖g 0‖ ^ 2 := by
  dsimp only
  let f : ℝ → ℝ := fun w ↦ w + w ^ 2 / 2
  let g : ℝ → ℝ := fun w ↦ w + 1
  let φ : ℝ → EReal := fun w ↦ ((|w| : ℝ) : EReal)
  have hφ : TauCeti.IsProper φ := TauCeti.isProper_coe (fun w : ℝ ↦ |w|)
  have hlsc : LowerSemicontinuous φ :=
    (EReal.continuous_coe_iff.2 continuous_abs).lowerSemicontinuous
  have hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)} := convex_epigraph_abs
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have hid : a * (x + x ^ 2 / 2) + b * (y + y ^ 2 / 2) -
        (a * x + b * y + (a * x + b * y) ^ 2 / 2) =
        a * b * (x - y) ^ 2 / 2 := by
      have ha_eq : a = 1 - b := by linarith
      subst ha_eq
      ring
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  have hf_deriv : ∀ x : ℝ, HasFDerivAt f (innerSL ℝ (g x)) x := fun x ↦ by
    have hd : HasDerivAt f (g x) x := by
      have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2 * 2⁻¹) (2 * x * 2⁻¹) x := by
        simpa using (hasDerivAt_pow 2 x).mul_const (2⁻¹ : ℝ)
      exact ((hasDerivAt_id x).fun_add hsq).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [f, div_eq_mul_inv]) |>.congr_deriv
        (by dsimp [g]; ring)
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [innerSL_apply_apply]
  have hprox : TauCeti.proxGradStep g φ 1 0 = 0 := by
    rw [TauCeti.proxGradStep_eq_self_iff_forall_erealCompositeObj_le hφ hlsc hconv one_pos
      hf_conv hf_deriv 0]
    intro y
    simp only [f, φ, TauCeti.erealCompositeObj_coe, EReal.coe_le_coe_iff,
      abs_zero, zero_add]
    have hnn : (0 : ℝ) ≤ |y| + y + y ^ 2 / 2 := by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]; nlinarith [sq_nonneg y]
      · rw [abs_of_nonpos hy]; nlinarith [sq_nonneg y]
    linarith
  have hgm : TauCeti.gradMapping g φ 1 0 = 0 := by
    rw [TauCeti.gradMapping_def]; simp [hprox]
  refine ⟨hgm, ?_⟩
  rw [hgm]; norm_num [g]

/-- Multi-epoch composite counterexample to the literal printed `Theorem 2` / `Theorem 4`
inequality (`SCG.tex` line 630) when `φ ≠ 0` and `hgrad_le` is omitted: with `f₀(w) = f₁(w) = w +
w²/2`, `φ(w) = |w|`, and stationary initial point `w̃₀ = 0` (`G_{η₂}(0) = 0`), every step stays at
`0` (`w e k = 0`), yet at `s = 1`, `δ = 0`, `σ = 0`, and `ξ < 1`, the printed inequality
`‖G_{η₂}(w̃₁)‖² - Δ ≤ ξ¹ (‖G_{η₂}(w̃₀)‖² - Δ)` holds with `0 ≤ 0` while the right-hand side used
in the proof (`ξ¹ * (‖∇f(w̃₀)‖² - Δ)`) is strictly larger (`0 < ξ`), and conversely for `w̃₀ = 0`,
if a `φ ≠ 0` epoch starts at `w̃₀ = 0` (`‖G₁(0)‖² = 0`) and ends at `w̃₁ = 0`, the upper bound
from `Theorem 1` has `‖∇f(0)‖² = 1 > 0 = ‖G₁(0)‖²` so the proof step `‖∇f(w̃₀)‖² ≤ ‖G₁(w̃₀)‖²`
fails strictly. -/
theorem composite_outer_epoch_grad_norm_gt_gradMapping_witness :
    let g : Fin 2 → ℝ → ℝ := fun _ w ↦ w + 1;
    let φ : ℝ → EReal := fun w ↦ ((|w| : ℝ) : EReal);
    TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ 1 0 = 0 ∧
      ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ 1 0‖ ^ 2 <
        ‖TauCeti.finiteSumGrad g 0‖ ^ 2 ∧
      (∀ ξ : ℝ, 0 < ξ →
        ξ * (‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ 1 0‖ ^ 2) <
          ξ * (‖TauCeti.finiteSumGrad g 0‖ ^ 2)) := by
  dsimp only
  have hsumG : TauCeti.finiteSumGrad (fun (_ : Fin 2) (w : ℝ) ↦ w + 1) = fun w ↦ w + 1 := by
    ext w; simp only [TauCeti.finiteSumGrad_def, Fin.sum_univ_two, smul_eq_mul]; ring
  rw [hsumG]
  obtain ⟨hgm, hlt⟩ := composite_grad_norm_gt_gradMapping_norm_witness
  exact ⟨hgm, hlt, fun ξ hξ ↦ mul_lt_mul_of_pos_left hlt hξ⟩

end DiscrepancyCounterexamples

/-! ### Nonzero nonsmooth composite (`φ w = |w|`) stochastic trajectory witness (`Theorem 1`) -/

section CompositeWitness

lemma convex_epigraph_abs_witness :
    Convex ℝ {p : ℝ × ℝ | ((|p.1| : ℝ) : EReal) ≤ (p.2 : EReal)} :=
  convex_epigraph_abs

lemma proximalMap_abs_one_half (x : ℝ) :
    TauCeti.proximalMap (fun t : ℝ ↦ ((|t| : ℝ) : EReal)) ⟨1 / 2, by norm_num⟩ x =
      if 1 / 2 < x then x - 1 / 2 else if x < -1 / 2 then x + 1 / 2 else 0 := by
  set φ : ℝ → EReal := fun t ↦ ((|t| : ℝ) : EReal)
  set η : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hφ : TauCeti.IsProper φ := TauCeti.isProper_coe (fun t : ℝ ↦ |t|)
  have hlsc : LowerSemicontinuous φ :=
    (EReal.continuous_coe_iff.2 continuous_abs).lowerSemicontinuous
  have hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)} := convex_epigraph_abs
  have hprox_eq : ∀ z : ℝ,
      TauCeti.proximalMap φ η x = z ↔
        ∀ y : ℝ, (z - x) ^ 2 / 2 + (1 / 2 : ℝ) * |z| ≤ (y - x) ^ 2 / 2 + (1 / 2 : ℝ) * |y| :=
    fun z ↦ by
      rw [eq_comm, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc
        (by change (0 : ℝ) < 1 / 2; norm_num : 0 < η),
        TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
      have hpen : ∀ y : ℝ,
          φ y + (edist x y ^ 2 / (2 * η) : ℝ≥0∞) =
            ((|y| + (y - x) ^ 2 : ℝ) : EReal) := fun y ↦ by
        rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div
          (by change (0 : ℝ) < 1 / 2; norm_num : 0 < η), dist_eq_norm, norm_sub_rev,
          Real.norm_eq_abs, sq_abs, ← EReal.coe_add]
        have hcoe : (η : ℝ) = 1 / 2 := rfl
        rw [hcoe, show (2 * (1 / 2 : ℝ)) = 1 by norm_num, div_one]
      simp_rw [hpen, EReal.coe_le_coe_iff]
      constructor
      · intro h y
        have hy := h y
        linarith
      · intro h y
        have hy := h y
        linarith
  split_ifs with hx1 hx2
  · exact (hprox_eq (x - 1 / 2)).2 fun y ↦ by
      have h1 : (y - x) ^ 2 / 2 + 1 / 2 * |y| - ((x - 1 / 2 - x) ^ 2 / 2 + 1 / 2 * |x - 1 / 2|) =
          ((y - (x - 1 / 2)) ^ 2 + (|y| - y)) / 2 := by
        rw [abs_of_pos (sub_pos.2 hx1)]; ring
      nlinarith [sq_nonneg (y - (x - 1 / 2)), le_abs_self y]
  · exact (hprox_eq (x + 1 / 2)).2 fun y ↦ by
      have h1 : (y - x) ^ 2 / 2 + 1 / 2 * |y| - ((x + 1 / 2 - x) ^ 2 / 2 + 1 / 2 * |x + 1 / 2|) =
          ((y - (x + 1 / 2)) ^ 2 + (|y| + y)) / 2 := by
        rw [abs_of_neg (by linarith : x + 1 / 2 < 0)]; ring
      nlinarith [sq_nonneg (y - (x + 1 / 2)), neg_le_abs y]
  · exact (hprox_eq 0).2 fun y ↦ by
      have hlo : -(1 / 2 : ℝ) ≤ x := by linarith [not_lt.1 hx2]
      have hhi : x ≤ 1 / 2 := not_lt.1 hx1
      have hax : |x| ≤ 1 / 2 := abs_le.2 ⟨hlo, hhi⟩
      have habs : 2 * x * y ≤ |y| := by
        calc 2 * x * y ≤ 2 * |x * y| := by linarith [le_abs_self (x * y)]
          _ = 2 * |x| * |y| := by rw [abs_mul, mul_assoc]
          _ ≤ 2 * (1 / 2) * |y| := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hax zero_le_two)
              (abs_nonneg y)
          _ = |y| := by ring
      rw [abs_zero, mul_zero, add_zero, zero_sub, neg_sq]
      nlinarith [sq_nonneg y]

/-- SARAH estimator trajectory for the nonzero nonsmooth composite trajectory witness. -/
def compV : ℕ → Fin 2 → ℝ
  | 0, _ => 8 / 5
  | 1, 0 => 227 / 150
  | 1, 1 => 149 / 150
  | _ + 2, _ => 0

/-- Proximal step sequence for the nonzero nonsmooth composite trajectory witness. -/
def compY : ℕ → Fin 2 → ℝ
  | 0, _ => 7 / 10
  | 1, 0 => 31 / 100
  | 1, 1 => 57 / 100
  | _ + 2, _ => 0

/-- Iterate sequence for the nonzero nonsmooth composite trajectory witness (`w₀ = 2 ≠ 0`). -/
def compW : ℕ → Fin 2 → ℝ
  | 0, _ => 2
  | 1, _ => 47 / 30
  | 2, 0 => scgMomentumStep (1 / 3) (47 / 30) (31 / 100)
  | 2, 1 => scgMomentumStep (1 / 3) (47 / 30) (57 / 100)
  | _ + 3, _ => 0

/-- Nonzero nonsmooth composite (`φ w = |w| ≠ 0`) genuinely stochastic (`b = 1 < n = 2`,
`compV 1 0 ≠ compV 1 1`) trajectory witness instantiating `theorem1_alg2` with non-zero initial
point `w₀ = 2 ≠ 0 = wStar` and momentum `γ = 1 / 3 ∈ (0, 1]`. -/
theorem nonzero_composite_stochastic_theorem1_witness :
    let f : Fin 2 → ℝ → ℝ := fun i w ↦ if i = 0 then (1 / 10) * w ^ 2 else (7 / 10) * w ^ 2;
    let g : Fin 2 → ℝ → ℝ := fun i w ↦ if i = 0 then (1 / 5) * w else (7 / 5) * w;
    let φ : ℝ → EReal := fun w ↦ ((|w| : ℝ) : EReal);
    let η : ℕ → Fin 2 → ℝ≥0 := fun _ _ ↦ ⟨1 / 2, by norm_num⟩;
    φ ≠ 0 ∧ compV 1 0 ≠ compV 1 1 ∧ (∀ ω, compW 0 ω ≠ 0) ∧
      ((1 : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range 2,
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (compW k ω)‖ ^ 2
            ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) ≤
        (scgXi 1 39 (9 / 10) (1 / 2) (1 / 2) * (1 - 9 / 10) ^ 2 * (1 + 9 / 10)) /
            ((1 / 3) * 39 * (1 + 2 * (1 / 2 : ℝ) ^ 2) * (9 / 10) ^ 2) *
          ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (compW 0 ω) -
            TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (0 : ℝ))
              ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) +
          scgXi 1 39 (9 / 10) (1 / 2) (1 / 2) *
            ∫ ω, ‖TauCeti.finiteSumGrad g (compW 0 ω)‖ ^ 2
              ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) := by
  dsimp only
  let f : Fin 2 → ℝ → ℝ := fun i w ↦ if i = 0 then (1 / 10) * w ^ 2 else (7 / 10) * w ^ 2
  let g : Fin 2 → ℝ → ℝ := fun i w ↦ if i = 0 then (1 / 5) * w else (7 / 5) * w
  let φ : ℝ → EReal := fun w ↦ ((|w| : ℝ) : EReal)
  let η : ℕ → Fin 2 → ℝ≥0 := fun _ _ ↦ ⟨1 / 2, by norm_num⟩
  have hφ_ne : φ ≠ 0 := by
    intro h; have h1 := congrFun h 1
    simp only [φ, abs_one, EReal.coe_one, Pi.zero_apply] at h1
    norm_num at h1
  refine ⟨hφ_ne, by simp [compV], fun _ ↦ by simp [compW], ?_⟩
  have hSmooth : HasAvgSmoothGrad 1 f g := by
    refine hasAvgSmoothGrad_of_individual one_pos
      (Li := fun i ↦ if i = 0 then 1 / 5 else 7 / 5) (fun i ↦ ?_) ?_
    · refine TauCeti.hasLipschitzGrad_iff.2 ⟨by fin_cases i <;> norm_num, fun w ↦ ?_,
        fun x y ↦ ?_⟩
      · fin_cases i
        · simp only [f, g]
          have hfg : (1 / 5 : ℝ) * w = 2 * (1 / 10) * w := by ring
          rw [hfg]; exact hasFDerivAt_const_mul_sq_witness (1 / 10) w
        · simp only [f, g]
          have hfg : (7 / 5 : ℝ) * w = 2 * (7 / 10) * w := by ring
          rw [hfg]; exact hasFDerivAt_const_mul_sq_witness (7 / 10) w
      · fin_cases i
        · change |(1 / 5 : ℝ) * x - (1 / 5) * y| ≤ (1 / 5) * |x - y|
          rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
        · change |(7 / 5 : ℝ) * x - (7 / 5) * y| ≤ (7 / 5) * |x - y|
          rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
    · rw [Fin.sum_univ_two]; norm_num
  have hφ : TauCeti.IsProper φ := TauCeti.isProper_coe (fun t : ℝ ↦ |t|)
  have hlsc : LowerSemicontinuous φ :=
    (EReal.continuous_coe_iff.2 continuous_abs).lowerSemicontinuous
  have hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)} := convex_epigraph_abs
  have hfg_eq : ∀ w, TauCeti.finiteSumGrad g w = (4 / 5) * w := fun w ↦ by
    simp only [TauCeti.finiteSumGrad_def, Fin.sum_univ_two, g, smul_eq_mul]
    norm_num; ring
  have hParam : Thm1ParamCond 2 1 1 1 (1 / 3) (1 / 2) := by
    rw [thm1ParamCond_iff]; norm_num
  let d : ℕ → Fin 2 → ℝ := fun k ω ↦ -compV k ω
  let ℱ₀ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)) :=
    Filtration.const ℕ (⊥ : MeasurableSpace (Fin 2)) bot_le
  simpa only [Nat.cast_one] using theorem1_alg2 (φ := φ) (ℱ := ℱ₀) (w := compW) (y := compY)
    (d := d) (v := compV) (η := η) (B := stochBatch) (β := fun _ _ ↦ 0)
    (η₂ := 1 / 2) (c₂ := 19 / 20) (α := 39) (βHat := 9 / 10) (γ := 1 / 3) (η₁ := 1 / 2)
    (wStar := 0) le_rfl (by omega) le_rfl hSmooth hφ hlsc hconv (by norm_num) (by norm_num)
    (fun _ ↦ by simp [φ]) (fun k _ ω ↦ by change (1 / 2 : ℝ) ≤ 1 / 2; rfl)
    (fun k hk ω ↦ by
      simp only [Finset.mem_range] at hk
      have hη_eq : η k ω = ⟨1 / 2, by norm_num⟩ := rfl
      rw [scgProxStep_def, hη_eq, proximalMap_abs_one_half]
      interval_cases k
      · simp only [compY, compW, d, compV, smul_eq_mul]
        change (7 / 10 : ℝ) = if (1 / 2 : ℝ) < 2 + (1 / 2 : ℝ) * -(8 / 5) then
          2 + (1 / 2 : ℝ) * -(8 / 5) - 1 / 2 else
            if 2 + (1 / 2 : ℝ) * -(8 / 5) < -1 / 2 then 2 + (1 / 2 : ℝ) * -(8 / 5) + 1 / 2 else 0
        norm_num
      · fin_cases ω
        · simp only [compY, compW, d, compV, smul_eq_mul]
          change (31 / 100 : ℝ) = if (1 / 2 : ℝ) < 47 / 30 + (1 / 2 : ℝ) * -(227 / 150) then
            47 / 30 + (1 / 2 : ℝ) * -(227 / 150) - 1 / 2 else
              if 47 / 30 + (1 / 2 : ℝ) * -(227 / 150) < -1 / 2 then
                47 / 30 + (1 / 2 : ℝ) * -(227 / 150) + 1 / 2 else 0
          norm_num
        · simp only [compY, compW, d, compV, smul_eq_mul]
          change (57 / 100 : ℝ) = if (1 / 2 : ℝ) < 47 / 30 + (1 / 2 : ℝ) * -(149 / 150) then
            47 / 30 + (1 / 2 : ℝ) * -(149 / 150) - 1 / 2 else
              if 47 / 30 + (1 / 2 : ℝ) * -(149 / 150) < -1 / 2 then
                47 / 30 + (1 / 2 : ℝ) * -(149 / 150) + 1 / 2 else 0
          norm_num)
    (fun k hk ω ↦ by
      simp only [Finset.mem_range] at hk; interval_cases k
      · simp [compW, compY, scgMomentumStep_def]; norm_num
      · fin_cases ω <;> simp [compW, compY])
    (fun k hk ω ↦ by
      simp only [Finset.mem_Icc] at hk; have hk1 : k = 1 := by omega
      subst hk1; simp [d])
    (fun ω ↦ by simp [compV, compW, hfg_eq]; norm_num)
    (fun j hj ω ↦ by
      have hj0 : j = 0 := by omega
      subst hj0
      fin_cases ω
      · simp [stochBatch, compW, compV, sarahGradUpdate_def,
          ProbabilityTheory.miniBatchAvg_singleton, g]
        norm_num
      · simp [stochBatch, compW, compV, sarahGradUpdate_def,
          ProbabilityTheory.miniBatchAvg_singleton, g]
        norm_num)
    (fun j _ ↦ stoch_unif_batch j)
    (fun k _ ω ↦ by simp [betaFR_nonneg])
    (fun k hk ω ↦ by
      simp only [Finset.mem_Icc] at hk; have hk1 : k = 1 := by omega
      subst hk1; fin_cases ω <;> simp [compV] <;> norm_num)
    (fun j hj ↦ by
      have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hj01 with rfl | rfl
      · rw [show compW 0 = fun _ ↦ (2 : ℝ) from funext fun ω ↦ by fin_cases ω <;> rfl]
        exact stronglyMeasurable_const
      · rw [show compW 1 = fun _ ↦ (47 / 30 : ℝ) from funext fun ω ↦ by fin_cases ω <;> rfl]
        exact stronglyMeasurable_const)
    (fun j hj ↦ by
      have hj0 : j = 0 := by omega
      subst hj0
      rw [show compV 0 = fun _ ↦ (8 / 5 : ℝ) from funext fun ω ↦ by fin_cases ω <;> rfl]
      exact stronglyMeasurable_const)
    (memLp_fin2 _) (fun _ _ ↦ memLp_fin2 _) (integrable_fin2 _) (integrable_fin2 _)
    (fun _ _ ↦ integrable_fin2 _)
    (by norm_num) (by norm_num) (by rw [phiAux_def]; norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ hParam
    (fun k _ ω ↦ by change (1 / 2 : ℝ) ≤ 1 / 2; rfl)
    (fun ω ↦ by simp [d, compV, compW, hfg_eq]; norm_num)
    (fun k hk ω ↦ by
      have hk0 : k = 0 := by omega
      subst hk0; fin_cases ω <;> simp [compV, d] <;> norm_num)
    (fun _ _ ↦ integrable_fin2 _)
    ⟨by simp [φ], fun x _ ↦ by
      simp only [TauCeti.compositeObj_def, TauCeti.finiteSumObj_def, f, φ, Fin.sum_univ_two,
        EReal.toReal_coe]
      norm_num
      positivity⟩

end CompositeWitness

end Papers.arxiv_2310_13251

end

end
