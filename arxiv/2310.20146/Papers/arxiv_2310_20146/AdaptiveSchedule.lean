module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "A Note on the Convergence of
   the OGAProx", arXiv:2310.20146 (v1), https://arxiv.org/abs/2310.20146v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20146.CouplingAndIteration

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Adaptive OGAProx Step-Size Schedule and Fact 3.2 Preliminary Bounds

Formalizes the adaptive step-size recurrence `(θ_k, τ_k, σ_k)`, auxiliary parameter sequence
`α_k`, margin constant `δ`, and all six preliminary bounds of Fact 3.2 in `arXiv:2310.20146v1`
in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_20146.ogaProxStepTriple`, `Papers.arxiv_2310_20146.ogaProxTheta`,
  `Papers.arxiv_2310_20146.ogaProxTau`, `Papers.arxiv_2310_20146.ogaProxSigma`,
  `Papers.arxiv_2310_20146.ogaProxAlpha`, `Papers.arxiv_2310_20146.ogaProxDelta`,
  `Papers.arxiv_2310_20146.IsOGAProxScheduleParams`: adaptive OGAProx step-size schedule and
  admissibility condition.
* `Papers.arxiv_2310_20146.ogaProx_preliminaries_sigma`,
  `Papers.arxiv_2310_20146.ogaProx_preliminaries_tk`,
  `Papers.arxiv_2310_20146.ogaProx_preliminaries_qk`,
  `Papers.arxiv_2310_20146.ogaProx_preliminaries_f_ereal`,
  `Papers.arxiv_2310_20146.ogaProx_preliminaries_f_toReal`,
  `Papers.arxiv_2310_20146.ogaProx_preliminaries_fhatxy_ereal`,
  `Papers.arxiv_2310_20146.ogaProx_preliminaries_fhatxy_toReal`,
  `Papers.arxiv_2310_20146.ogaProx_preliminaries_bc`: the six items of Fact 3.2.

## Source correspondence

Read against `fconvergence.tex`:

* Section 3.1, Fact 3.2 (lines 733–819).

## Formalization notes

* In Fact 3.2(vi) (line 814), `arXiv:2310.20146v1` prints
  `\sigma` in place of the positive margin constant `\delta` defined on line 757 (`ogaProxDelta`).
  `ogaProx_preliminaries_bc` uses `ogaProxDelta`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace Papers.arxiv_2310_20146

/-! ### 1. Adaptive step-size schedule definitions and basic properties -/

/-- Auxiliary triple state `(θ_k, τ_k, σ_k)` for the adaptive OGAProx schedule
(lines 741–746): `θ_0 = 1`, `θ_{k+1} = 1 / √(1 + ν σ_k)`, `τ_{k+1} = τ_k / θ_{k+1}`,
`σ_{k+1} = θ_{k+1} σ_k`. -/
@[expose, nolint defsWithUnderscore]
def ogaProxStepTriple (ν τ0 σ0 : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, τ0, σ0)
  | k + 1 =>
    let s := ogaProxStepTriple ν τ0 σ0 k
    let θ1 := (Real.sqrt (1 + ν * s.2.2))⁻¹
    (θ1, s.2.1 / θ1, θ1 * s.2.2)

/-- Step ratio sequence `θ_k` of the adaptive OGAProx schedule. -/
@[expose, nolint defsWithUnderscore]
def ogaProxTheta (ν τ0 σ0 : ℝ) (k : ℕ) : ℝ := (ogaProxStepTriple ν τ0 σ0 k).1

/-- Primal step size sequence `τ_k` of the adaptive OGAProx schedule. -/
@[expose, nolint defsWithUnderscore]
def ogaProxTau (ν τ0 σ0 : ℝ) (k : ℕ) : ℝ := (ogaProxStepTriple ν τ0 σ0 k).2.1

/-- Dual step size sequence `σ_k` of the adaptive OGAProx schedule. -/
@[expose, nolint defsWithUnderscore]
def ogaProxSigma (ν τ0 σ0 : ℝ) (k : ℕ) : ℝ := (ogaProxStepTriple ν τ0 σ0 k).2.2

/-- Auxiliary sequence `α_k` (lines 748–754): `α_0 = c_α τ_0` and `α_{k+1} = c_α τ_k`. -/
@[expose, nolint defsWithUnderscore]
def ogaProxAlpha (ν cAlpha τ0 σ0 : ℝ) : ℕ → ℝ
  | 0 => cAlpha * τ0
  | k + 1 => cAlpha * ogaProxTau ν τ0 σ0 k

/-- Margin constant `δ := min (1 - L_yx / c_α) (1 - (c_α L_yx τ_0 + 2 L_yy) σ_0)` (line 757). -/
@[expose, nolint defsWithUnderscore]
def ogaProxDelta (L_yx L_yy cAlpha τ0 σ0 : ℝ) : ℝ :=
  min (1 - L_yx / cAlpha) (1 - (cAlpha * L_yx * τ0 + 2 * L_yy) * σ0)

/-- Definitional unfolding of `ogaProxDelta`. -/
theorem ogaProxDelta_def (L_yx L_yy cAlpha τ0 σ0 : ℝ) :
    ogaProxDelta L_yx L_yy cAlpha τ0 σ0 =
      min (1 - L_yx / cAlpha) (1 - (cAlpha * L_yx * τ0 + 2 * L_yy) * σ0) := rfl

/-- Base value `ogaProxTheta ν τ0 σ0 0 = 1`. -/
@[simp, grind =]
theorem ogaProxTheta_zero (ν τ0 σ0 : ℝ) : ogaProxTheta ν τ0 σ0 0 = 1 := rfl

/-- Base value `ogaProxTau ν τ0 σ0 0 = τ0`. -/
@[simp, grind =]
theorem ogaProxTau_zero (ν τ0 σ0 : ℝ) : ogaProxTau ν τ0 σ0 0 = τ0 := rfl

/-- Base value `ogaProxSigma ν τ0 σ0 0 = σ0`. -/
@[simp, grind =]
theorem ogaProxSigma_zero (ν τ0 σ0 : ℝ) : ogaProxSigma ν τ0 σ0 0 = σ0 := rfl

/-- Base value `ogaProxAlpha ν cAlpha τ0 σ0 0 = cAlpha * τ0`. -/
@[simp, grind =]
theorem ogaProxAlpha_zero (ν cAlpha τ0 σ0 : ℝ) :
    ogaProxAlpha ν cAlpha τ0 σ0 0 = cAlpha * τ0 := rfl

/-- Recurrence `ogaProxTheta ν τ0 σ0 (k + 1) = (√(1 + ν * σ_k))⁻¹`. -/
@[simp]
theorem ogaProxTheta_succ (ν τ0 σ0 : ℝ) (k : ℕ) :
    ogaProxTheta ν τ0 σ0 (k + 1) = (Real.sqrt (1 + ν * ogaProxSigma ν τ0 σ0 k))⁻¹ := rfl

/-- Recurrence `ogaProxTau ν τ0 σ0 (k + 1) = τ_k / θ_{k+1}`. -/
@[simp]
theorem ogaProxTau_succ (ν τ0 σ0 : ℝ) (k : ℕ) :
    ogaProxTau ν τ0 σ0 (k + 1) = ogaProxTau ν τ0 σ0 k / ogaProxTheta ν τ0 σ0 (k + 1) := rfl

/-- Recurrence `ogaProxSigma ν τ0 σ0 (k + 1) = θ_{k+1} * σ_k`. -/
@[simp]
theorem ogaProxSigma_succ (ν τ0 σ0 : ℝ) (k : ℕ) :
    ogaProxSigma ν τ0 σ0 (k + 1) = ogaProxTheta ν τ0 σ0 (k + 1) * ogaProxSigma ν τ0 σ0 k := rfl

/-- Recurrence `ogaProxAlpha ν cAlpha τ0 σ0 (k + 1) = cAlpha * τ_k`. -/
@[simp]
theorem ogaProxAlpha_succ (ν cAlpha τ0 σ0 : ℝ) (k : ℕ) :
    ogaProxAlpha ν cAlpha τ0 σ0 (k + 1) = cAlpha * ogaProxTau ν τ0 σ0 k := rfl

/-- Standing admissibility predicate for the OGAProx schedule parameters
`(ν, L_yx, L_yy, c_α, τ_0, σ_0)` (lines 735–740). -/
@[expose, nolint defsWithUnderscore]
def IsOGAProxScheduleParams (ν L_yx L_yy cAlpha τ0 σ0 : ℝ) : Prop :=
  0 ≤ ν ∧ 0 ≤ L_yx ∧ L_yx < cAlpha ∧ 0 ≤ L_yy ∧ 0 < τ0 ∧ 0 < σ0 ∧
    (cAlpha * L_yx * τ0 + 2 * L_yy) * σ0 < 1

/-- Definitional unfolding of `IsOGAProxScheduleParams`. -/
theorem isOGAProxScheduleParams_def (ν L_yx L_yy cAlpha τ0 σ0 : ℝ) :
    IsOGAProxScheduleParams ν L_yx L_yy cAlpha τ0 σ0 ↔
      0 ≤ ν ∧ 0 ≤ L_yx ∧ L_yx < cAlpha ∧ 0 ≤ L_yy ∧ 0 < τ0 ∧ 0 < σ0 ∧
        (cAlpha * L_yx * τ0 + 2 * L_yy) * σ0 < 1 := Iff.rfl

/-- Positivity and monotonicity bounds for the adaptive OGAProx schedule sequences:
`0 < θ_k ≤ 1`, `0 < τ_k`, `0 < σ_k`, and `τ_k σ_k = τ_0 σ_0`. -/
theorem ogaProx_schedule_pos_and_inv {ν τ0 σ0 : ℝ} (hν : 0 ≤ ν) (hτ0 : 0 < τ0) (hσ0 : 0 < σ0) :
    (∀ k, 0 < ogaProxTheta ν τ0 σ0 k ∧ ogaProxTheta ν τ0 σ0 k ≤ 1) ∧
    (∀ k, 0 < ogaProxTau ν τ0 σ0 k) ∧
    (∀ k, 0 < ogaProxSigma ν τ0 σ0 k) ∧
    (∀ k, ogaProxTau ν τ0 σ0 k * ogaProxSigma ν τ0 σ0 k = τ0 * σ0) := by
  have hmain : ∀ k, (0 < ogaProxTheta ν τ0 σ0 k ∧ ogaProxTheta ν τ0 σ0 k ≤ 1) ∧
      0 < ogaProxTau ν τ0 σ0 k ∧ 0 < ogaProxSigma ν τ0 σ0 k ∧
      ogaProxTau ν τ0 σ0 k * ogaProxSigma ν τ0 σ0 k = τ0 * σ0 := by
    intro k
    induction k with
    | zero => simp [hτ0, hσ0]
    | succ k ih =>
      obtain ⟨-, hτk, hσk, hprod⟩ := ih
      have h1 : 1 ≤ 1 + ν * ogaProxSigma ν τ0 σ0 k :=
        le_add_of_nonneg_right (mul_nonneg hν hσk.le)
      have hsq_pos : 0 < Real.sqrt (1 + ν * ogaProxSigma ν τ0 σ0 k) :=
        Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one h1)
      have hsq_ge : 1 ≤ Real.sqrt (1 + ν * ogaProxSigma ν τ0 σ0 k) :=
        Real.one_le_sqrt.2 h1
      have hθ1_pos : 0 < ogaProxTheta ν τ0 σ0 (k + 1) := by
        rw [ogaProxTheta_succ]; exact inv_pos.2 hsq_pos
      have hθ1_le : ogaProxTheta ν τ0 σ0 (k + 1) ≤ 1 := by
        rw [ogaProxTheta_succ]; exact inv_le_one_of_one_le₀ hsq_ge
      refine ⟨⟨hθ1_pos, hθ1_le⟩, ?_, ?_, ?_⟩
      · rw [ogaProxTau_succ]; exact div_pos hτk hθ1_pos
      · rw [ogaProxSigma_succ]; exact mul_pos hθ1_pos hσk
      · rw [ogaProxTau_succ, ogaProxSigma_succ]
        calc (ogaProxTau ν τ0 σ0 k / ogaProxTheta ν τ0 σ0 (k + 1)) *
              (ogaProxTheta ν τ0 σ0 (k + 1) * ogaProxSigma ν τ0 σ0 k)
            = ogaProxTau ν τ0 σ0 k * ogaProxSigma ν τ0 σ0 k := by field_simp [hθ1_pos.ne']
          _ = τ0 * σ0 := hprod
  exact ⟨fun k ↦ (hmain k).1, fun k ↦ (hmain k).2.1, fun k ↦ (hmain k).2.2.1,
    fun k ↦ (hmain k).2.2.2⟩

/-- Positivity of `ogaProxAlpha` and `ogaProxDelta` under `IsOGAProxScheduleParams`. -/
theorem ogaProx_alpha_delta_pos {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hp : IsOGAProxScheduleParams ν L_yx L_yy cAlpha τ0 σ0) :
    (∀ k, 0 < ogaProxAlpha ν cAlpha τ0 σ0 k) ∧ 0 < ogaProxDelta L_yx L_yy cAlpha τ0 σ0 := by
  obtain ⟨hν, hLyx, hca, -, hτ0, hσ0, hcond⟩ := hp
  have hc_pos : 0 < cAlpha := lt_of_le_of_lt hLyx hca
  have hτ_pos := (ogaProx_schedule_pos_and_inv hν hτ0 hσ0).2.1
  refine ⟨fun k ↦ ?_, ?_⟩
  · cases k with
    | zero => exact mul_pos hc_pos hτ0
    | succ k => exact mul_pos hc_pos (hτ_pos k)
  · refine lt_min ?_ ?_
    · rw [sub_pos, div_lt_one hc_pos]; exact hca
    · linarith

/-- Monotonicity: `τ_k ≥ τ_0` and `σ_k ≤ σ_0` for all `k`. -/
theorem ogaProxTau_ge_zero_ogaProxSigma_le_zero {ν τ0 σ0 : ℝ}
    (hν : 0 ≤ ν) (hτ0 : 0 < τ0) (hσ0 : 0 < σ0) (k : ℕ) :
    τ0 ≤ ogaProxTau ν τ0 σ0 k ∧ ogaProxSigma ν τ0 σ0 k ≤ σ0 := by
  have hsch := ogaProx_schedule_pos_and_inv hν hτ0 hσ0
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hθ_pos, hθ_le⟩ := hsch.1 (k + 1)
    have hτk_pos := hsch.2.1 k
    have hσk_pos := hsch.2.2.1 k
    refine ⟨?_, ?_⟩
    · rw [ogaProxTau_succ]
      exact ih.1.trans ((le_div_iff₀ hθ_pos).2 (mul_le_of_le_one_right hτk_pos.le hθ_le))
    · rw [ogaProxSigma_succ]
      exact (mul_le_of_le_one_left hσk_pos.le hθ_le).trans ih.2

/-! ### 2. Fact 3.2(i)–(vi) -/

/-- **Fact 3.2(ii)**: `t_k = τ_k / τ_0` for all `k : ℕ`. -/
theorem ogaProx_preliminaries_tk (ν τ0 σ0 : ℝ) (hτ0 : 0 < τ0) (k : ℕ) :
    ogaProxWeight (ogaProxTheta ν τ0 σ0) k = ogaProxTau ν τ0 σ0 k / τ0 := by
  induction k with
  | zero => simp [ogaProxWeight_zero (by simp : ogaProxTheta ν τ0 σ0 0 ≠ 0), div_self hτ0.ne']
  | succ k ih =>
    rw [ogaProxWeight_succ, ih, ogaProxTau_succ, div_div, mul_comm τ0, ← div_div]

/-- **Fact 3.2(i)**: step-size recurrence and `1 - δ`
domination inequalities. -/
theorem ogaProx_preliminaries_sigma {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hp : IsOGAProxScheduleParams ν L_yx L_yy cAlpha τ0 σ0) (k : ℕ) :
    let θ := ogaProxTheta ν τ0 σ0
    let τ := ogaProxTau ν τ0 σ0
    let σ := ogaProxSigma ν τ0 σ0
    let α := ogaProxAlpha ν cAlpha τ0 σ0
    let δ := ogaProxDelta L_yx L_yy cAlpha τ0 σ0
    τ (k + 1) ≥ τ k / θ (k + 1) ∧
    σ (k + 1) ≥ σ k / (θ (k + 1) * (1 + ν * σ k)) ∧
    (1 - δ) / τ k ≥ L_yx / α (k + 1) ∧
    (1 - δ) / σ k ≥ L_yx * α k * θ k + L_yy * (1 + θ k) := by
  obtain ⟨hν, hLyx, hca, hLyy, hτ0, hσ0, _⟩ := hp
  have hsch := ogaProx_schedule_pos_and_inv hν hτ0 hσ0
  have hc_pos : 0 < cAlpha := lt_of_le_of_lt hLyx hca
  have hθ1_pos := (hsch.1 (k + 1)).1
  have hτk_pos := hsch.2.1 k
  have hσk_pos := hsch.2.2.1 k
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · rw [ogaProxSigma_succ]
    have h1 : 0 < 1 + ν * ogaProxSigma ν τ0 σ0 k := by nlinarith [hσk_pos]
    have hsq : Real.sqrt (1 + ν * ogaProxSigma ν τ0 σ0 k) ^ 2 =
        1 + ν * ogaProxSigma ν τ0 σ0 k := Real.sq_sqrt h1.le
    have hs_ne : Real.sqrt (1 + ν * ogaProxSigma ν τ0 σ0 k) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
    have hθ1_sq : ogaProxTheta ν τ0 σ0 (k + 1) * (1 + ν * ogaProxSigma ν τ0 σ0 k) =
        (ogaProxTheta ν τ0 σ0 (k + 1))⁻¹ := by
      rw [ogaProxTheta_succ, inv_inv]
      calc (Real.sqrt (1 + ν * ogaProxSigma ν τ0 σ0 k))⁻¹ * (1 + ν * ogaProxSigma ν τ0 σ0 k)
          = (Real.sqrt (1 + ν * ogaProxSigma ν τ0 σ0 k))⁻¹ *
              (Real.sqrt (1 + ν * ogaProxSigma ν τ0 σ0 k) *
                Real.sqrt (1 + ν * ogaProxSigma ν τ0 σ0 k)) := by rw [← sq, hsq]
        _ = Real.sqrt (1 + ν * ogaProxSigma ν τ0 σ0 k) := by
              rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
    have hdiv_eq : ogaProxSigma ν τ0 σ0 k /
        (ogaProxTheta ν τ0 σ0 (k + 1) * (1 + ν * ogaProxSigma ν τ0 σ0 k)) =
        ogaProxTheta ν τ0 σ0 (k + 1) * ogaProxSigma ν τ0 σ0 k := by
      rw [hθ1_sq, div_inv_eq_mul, mul_comm]
    exact hdiv_eq.le
  · have hδ_le : ogaProxDelta L_yx L_yy cAlpha τ0 σ0 ≤ 1 - L_yx / cAlpha := min_le_left _ _
    have h1 : L_yx / cAlpha ≤ 1 - ogaProxDelta L_yx L_yy cAlpha τ0 σ0 := by linarith
    rw [ogaProxAlpha_succ]
    calc L_yx / (cAlpha * ogaProxTau ν τ0 σ0 k)
        = (L_yx / cAlpha) / ogaProxTau ν τ0 σ0 k := (div_div _ _ _).symm
      _ ≤ (1 - ogaProxDelta L_yx L_yy cAlpha τ0 σ0) / ogaProxTau ν τ0 σ0 k :=
          div_le_div_of_nonneg_right h1 hτk_pos.le
  · have hδ_le : ogaProxDelta L_yx L_yy cAlpha τ0 σ0 ≤
        1 - (cAlpha * L_yx * τ0 + 2 * L_yy) * σ0 := min_le_right _ _
    have h0 : (cAlpha * L_yx * τ0 + 2 * L_yy) * σ0 ≤
        1 - ogaProxDelta L_yx L_yy cAlpha τ0 σ0 := by linarith
    have h_mul : (L_yx * ogaProxAlpha ν cAlpha τ0 σ0 k * ogaProxTheta ν τ0 σ0 k +
        L_yy * (1 + ogaProxTheta ν τ0 σ0 k)) * ogaProxSigma ν τ0 σ0 k ≤
        (cAlpha * L_yx * τ0 + 2 * L_yy) * σ0 := by
      have hαθσ : ogaProxAlpha ν cAlpha τ0 σ0 k * ogaProxTheta ν τ0 σ0 k *
          ogaProxSigma ν τ0 σ0 k ≤ cAlpha * τ0 * σ0 := by
        cases k with
        | zero => simp
        | succ m =>
          have hpm := hsch.2.2.2 m
          have hθm1_pos := (hsch.1 (m + 1)).1
          have hθm1_le := (hsch.1 (m + 1)).2
          have hsq_le : (ogaProxTheta ν τ0 σ0 (m + 1)) ^ 2 ≤ 1 := by nlinarith [hθm1_pos]
          rw [ogaProxAlpha_succ, ogaProxSigma_succ]
          calc cAlpha * ogaProxTau ν τ0 σ0 m * ogaProxTheta ν τ0 σ0 (m + 1) *
                (ogaProxTheta ν τ0 σ0 (m + 1) * ogaProxSigma ν τ0 σ0 m)
              = cAlpha * (ogaProxTau ν τ0 σ0 m * ogaProxSigma ν τ0 σ0 m) *
                  (ogaProxTheta ν τ0 σ0 (m + 1)) ^ 2 := by ring
            _ = cAlpha * (τ0 * σ0) * (ogaProxTheta ν τ0 σ0 (m + 1)) ^ 2 := by rw [hpm]
            _ ≤ cAlpha * (τ0 * σ0) * 1 :=
                mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hc_pos.le (mul_pos hτ0 hσ0).le)
            _ = cAlpha * τ0 * σ0 := by ring
      have hσ_le : ogaProxSigma ν τ0 σ0 k ≤ σ0 :=
        (ogaProxTau_ge_zero_ogaProxSigma_le_zero hν hτ0 hσ0 k).2
      have h1θσ : (1 + ogaProxTheta ν τ0 σ0 k) * ogaProxSigma ν τ0 σ0 k ≤ 2 * σ0 := by
        have := (hsch.1 k).2
        nlinarith [hσk_pos]
      nlinarith [mul_le_mul_of_nonneg_left hαθσ hLyx, mul_le_mul_of_nonneg_left h1θσ hLyy]
    exact (le_div_iff₀ hσk_pos).2 (h_mul.trans h0)

/-- **Fact 3.2(iii)**: gradient-difference inner-product bound
under `IsOGAProxCoupling` and `IsOGAProxScheduleParams`. -/
theorem ogaProx_preliminaries_qk {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hp : IsOGAProxScheduleParams ν L_yx L_yy cAlpha τ0 σ0)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤) (y : H₂) (k : ℕ) :
    let θ := ogaProxTheta ν τ0 σ0
    let τ := ogaProxTau ν τ0 σ0
    let σ := ogaProxSigma ν τ0 σ0
    let α := ogaProxAlpha ν cAlpha τ0 σ0
    |⟪ogaProxGradDiff Φ g σ τ θ x0 y0 k, ogaProxY Φ g σ τ θ x0 y0 k - y⟫_ℝ| ≤
      (L_yx / 2) * (α k * ‖y - ogaProxY Φ g σ τ θ x0 y0 k‖ ^ 2 +
          (1 / α k) * ‖ogaProxX Φ g σ τ θ x0 y0 k - prevIdx (ogaProxX Φ g σ τ θ x0 y0) k‖ ^ 2) +
        (L_yy / 2) * (‖y - ogaProxY Φ g σ τ θ x0 y0 k‖ ^ 2 +
          ‖ogaProxY Φ g σ τ θ x0 y0 k - prevIdx (ogaProxY Φ g σ τ θ x0 y0) k‖ ^ 2) := by
  have hsch := ogaProx_schedule_pos_and_inv hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
  have hα := (ogaProx_alpha_delta_pos hp).1
  exact abs_inner_ogaProxGradDiff_le hc _ hsch.2.2.1 hsch.2.1 hα hx0 hy0 y k

private lemma phi_isStronglyConvexWith_zero {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy) (y : H₂) (hy : g y ≠ ⊤) :
    VariationalAnalysis.IsStronglyConvexWith (0 : ℝ) (fun x ↦ Φ x y) :=
  VariationalAnalysis.isStronglyConvexWith_zero_iff.2 (hc.phi_x_convex hy)

/-- **Fact 3.2(iv)** (`EReal` form): one-step OGAProx descent
inequality for convex-concave `Φ` (`μ = 0`). -/
theorem ogaProx_preliminaries_f_ereal {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hp : IsOGAProxScheduleParams ν L_yx L_yy cAlpha τ0 σ0)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    (x : H₁) (y : H₂) (k : ℕ) :
    let θ := ogaProxTheta ν τ0 σ0
    let τ := ogaProxTau ν τ0 σ0
    let σ := ogaProxSigma ν τ0 σ0
    let α := ogaProxAlpha ν cAlpha τ0 σ0
    saddleObj Φ g (ogaProxX Φ g σ τ θ x0 y0 (k + 1)) y -
        saddleObj Φ g x (ogaProxY Φ g σ τ θ x0 y0 (k + 1)) ≤
      ((ogaProxA Φ g L_yx L_yy σ τ θ α x0 y0 k x y -
        ogaProxB Φ g ν L_yx L_yy σ τ θ α x0 y0 k x y -
        ogaProxC Φ g L_yx L_yy σ τ θ α x0 y0 k : ℝ) : EReal) := by
  have hsch := ogaProx_schedule_pos_and_inv hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
  have hα := (ogaProx_alpha_delta_pos hp).1
  simpa using ogaProx_oneStep_ereal_le hc (phi_isStronglyConvexWith_zero hc)
    hsch.2.2.1 hsch.2.1 (fun j ↦ (hsch.1 j).1.le) hα hx0 hy0 x y k

/-- **Fact 3.2(iv)** (`.toReal` form) on
`domPhiProj Φ × {y | g y ≠ ⊤}`. -/
theorem ogaProx_preliminaries_f_toReal {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hp : IsOGAProxScheduleParams ν L_yx L_yy cAlpha τ0 σ0)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    {x : H₁} (hx : x ∈ domPhiProj Φ) {y : H₂} (hy : g y ≠ ⊤) (k : ℕ) :
    let θ := ogaProxTheta ν τ0 σ0
    let τ := ogaProxTau ν τ0 σ0
    let σ := ogaProxSigma ν τ0 σ0
    let α := ogaProxAlpha ν cAlpha τ0 σ0
    (saddleObj Φ g (ogaProxX Φ g σ τ θ x0 y0 (k + 1)) y).toReal -
        (saddleObj Φ g x (ogaProxY Φ g σ τ θ x0 y0 (k + 1))).toReal ≤
      ogaProxA Φ g L_yx L_yy σ τ θ α x0 y0 k x y -
        ogaProxB Φ g ν L_yx L_yy σ τ θ α x0 y0 k x y -
        ogaProxC Φ g L_yx L_yy σ τ θ α x0 y0 k := by
  have hsch := ogaProx_schedule_pos_and_inv hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
  have hα := (ogaProx_alpha_delta_pos hp).1
  simpa using ogaProx_oneStep_toReal_le hc (phi_isStronglyConvexWith_zero hc)
    hsch.2.2.1 hsch.2.1 (fun j ↦ (hsch.1 j).1.le) hα hx0 hy0 hx hy k

/-- **Fact 3.2(vi)**: weight transfer
`t_k b_{k+1} ≥ t_{k+1} a_{k+1}` and coercivity
`c_k ≥ δ (‖x^{k+1}-x^k‖^2 / (2 τ_k) + ‖y^{k+1}-y^k‖^2 / (2 σ_k)) ≥ 0`. -/
theorem ogaProx_preliminaries_bc {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] (Φ : H₁ → H₂ → EReal) (g : H₂ → EReal) {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hp : IsOGAProxScheduleParams ν L_yx L_yy cAlpha τ0 σ0)
    (x0 : H₁) (y0 : H₂) (x : H₁) (y : H₂) (k : ℕ) :
    ogaProxWeight (ogaProxTheta ν τ0 σ0) (k + 1) *
        ogaProxA Φ g L_yx L_yy (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) (ogaProxAlpha ν cAlpha τ0 σ0) x0 y0 (k + 1) x y ≤
      ogaProxWeight (ogaProxTheta ν τ0 σ0) k *
        ogaProxB Φ g ν L_yx L_yy (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) (ogaProxAlpha ν cAlpha τ0 σ0) x0 y0 k x y ∧
    ogaProxDelta L_yx L_yy cAlpha τ0 σ0 *
      ((1 / (2 * ogaProxTau ν τ0 σ0 k)) *
        ‖ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) x0 y0 (k + 1) -
        ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) x0 y0 k‖ ^ 2 +
       (1 / (2 * ogaProxSigma ν τ0 σ0 k)) *
        ‖ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) x0 y0 (k + 1) -
        ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) x0 y0 k‖ ^ 2) ≤
      ogaProxC Φ g L_yx L_yy (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) (ogaProxAlpha ν cAlpha τ0 σ0) x0 y0 k ∧
    0 ≤ ogaProxDelta L_yx L_yy cAlpha τ0 σ0 *
      ((1 / (2 * ogaProxTau ν τ0 σ0 k)) *
        ‖ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) x0 y0 (k + 1) -
        ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) x0 y0 k‖ ^ 2 +
       (1 / (2 * ogaProxSigma ν τ0 σ0 k)) *
        ‖ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) x0 y0 (k + 1) -
        ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) x0 y0 k‖ ^ 2) := by
  have hp' := hp
  obtain ⟨hν, hLyx, hca, hLyy, hτ0, hσ0, _⟩ := hp
  have hsch := ogaProx_schedule_pos_and_inv hν hτ0 hσ0
  have hδ_pos := (ogaProx_alpha_delta_pos hp').2
  have hσ_rec := ogaProx_preliminaries_sigma hp' k
  have hτk_pos := hsch.2.1 k
  have hσk_pos := hsch.2.2.1 k
  have hθ1_pos := (hsch.1 (k + 1)).1
  have hθ_sq : (ogaProxTheta ν τ0 σ0 (k + 1)) ^ 2 =
      (1 + ν * ogaProxSigma ν τ0 σ0 k)⁻¹ := by
    have h1 : 0 ≤ 1 + ν * ogaProxSigma ν τ0 σ0 k := by nlinarith [hσk_pos]
    rw [ogaProxTheta_succ, inv_pow, Real.sq_sqrt h1]
  have h_eq_σ : 1 / (2 * ogaProxSigma ν τ0 σ0 (k + 1)) / ogaProxTheta ν τ0 σ0 (k + 1) =
      (1 / 2) * (1 / ogaProxSigma ν τ0 σ0 k + ν) := by
    rw [ogaProxSigma_succ]
    calc 1 / (2 * (ogaProxTheta ν τ0 σ0 (k + 1) * ogaProxSigma ν τ0 σ0 k)) /
          ogaProxTheta ν τ0 σ0 (k + 1)
        = (2 * ogaProxSigma ν τ0 σ0 k * (ogaProxTheta ν τ0 σ0 (k + 1)) ^ 2)⁻¹ := by
          field_simp [hθ1_pos.ne', hσk_pos.ne']
      _ = (1 / 2) * (1 / ogaProxSigma ν τ0 σ0 k + ν) := by
          rw [hθ_sq]; field_simp [hσk_pos.ne']
  have h_eq_τ : 1 / (2 * ogaProxTau ν τ0 σ0 (k + 1)) / ogaProxTheta ν τ0 σ0 (k + 1) =
      1 / (2 * ogaProxTau ν τ0 σ0 k) := by
    rw [ogaProxTau_succ]; field_simp [hθ1_pos.ne', hτk_pos.ne']
  have htk_succ : ogaProxWeight (ogaProxTheta ν τ0 σ0) (k + 1) =
      ogaProxWeight (ogaProxTheta ν τ0 σ0) k / ogaProxTheta ν τ0 σ0 (k + 1) :=
    ogaProxWeight_succ _ k
  refine ⟨?_, ?_, ?_⟩
  · rw [ogaProxA_def, ogaProxB_def, htk_succ]
    have hpx : prevIdx (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0) (k + 1) =
        ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) x0 y0 k := rfl
    have hpy : prevIdx (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0) (k + 1) =
        ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) x0 y0 k := rfl
    rw [hpx, hpy]
    apply le_of_eq
    set tx := ogaProxWeight (ogaProxTheta ν τ0 σ0) k
    set θ1 := ogaProxTheta ν τ0 σ0 (k + 1)
    set n1 := ‖x - ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
      (ogaProxTheta ν τ0 σ0) x0 y0 (k + 1)‖ ^ 2
    set n2 := ‖y - ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
      (ogaProxTheta ν τ0 σ0) x0 y0 (k + 1)‖ ^ 2
    set n3 := ⟪ogaProxGradDiff Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
      (ogaProxTheta ν τ0 σ0) x0 y0 (k + 1),
      ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0 (k + 1) - y⟫_ℝ
    set n4 := ‖ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
      (ogaProxTheta ν τ0 σ0) x0 y0 (k + 1) -
      ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0 k‖ ^ 2
    set n5 := ‖ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
      (ogaProxTheta ν τ0 σ0) x0 y0 (k + 1) -
      ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0 k‖ ^ 2
    have hA : (1 / (2 * ogaProxTau ν τ0 σ0 (k + 1))) =
        θ1 * (1 / (2 * ogaProxTau ν τ0 σ0 k)) := by
      rw [← h_eq_τ]; field_simp [hθ1_pos.ne']
    have hB : (1 / (2 * ogaProxSigma ν τ0 σ0 (k + 1))) =
        θ1 * ((1 / 2) * (1 / ogaProxSigma ν τ0 σ0 k + ν)) := by
      rw [← h_eq_σ]; field_simp [hθ1_pos.ne']
    change (tx / θ1) * ((1 / (2 * ogaProxTau ν τ0 σ0 (k + 1))) * n1 +
        (1 / (2 * ogaProxSigma ν τ0 σ0 (k + 1))) * n2 + θ1 * n3 +
        θ1 * (L_yx / (2 * ogaProxAlpha ν cAlpha τ0 σ0 (k + 1))) * n4 +
        θ1 * (L_yy / 2) * n5) =
      tx * ((1 / (2 * ogaProxTau ν τ0 σ0 k)) * n1 +
        (1 / 2) * (1 / ogaProxSigma ν τ0 σ0 k + ν) * n2 + n3 +
        (L_yx / (2 * ogaProxAlpha ν cAlpha τ0 σ0 (k + 1))) * n4 + (L_yy / 2) * n5)
    rw [hA, hB]
    field_simp [hθ1_pos.ne']
  · rw [ogaProxC_def]
    have hcx : ogaProxDelta L_yx L_yy cAlpha τ0 σ0 / ogaProxTau ν τ0 σ0 k ≤
        1 / ogaProxTau ν τ0 σ0 k - L_yx / ogaProxAlpha ν cAlpha τ0 σ0 (k + 1) := by
      have h1 := hσ_rec.2.2.1; rw [sub_div] at h1; linarith
    have hcy : ogaProxDelta L_yx L_yy cAlpha τ0 σ0 / ogaProxSigma ν τ0 σ0 k ≤
        1 / ogaProxSigma ν τ0 σ0 k - L_yy -
          ogaProxTheta ν τ0 σ0 k * (L_yx * ogaProxAlpha ν cAlpha τ0 σ0 k + L_yy) := by
      have h2 := hσ_rec.2.2.2; rw [sub_div] at h2; linarith
    set dx := ‖ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0 (k + 1) -
        ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) x0 y0 k‖ ^ 2
    set dy := ‖ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
        (ogaProxTheta ν τ0 σ0) x0 y0 (k + 1) -
        ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) x0 y0 k‖ ^ 2
    have hx_nn : 0 ≤ dx := sq_nonneg _
    have hy_nn : 0 ≤ dy := sq_nonneg _
    change ogaProxDelta L_yx L_yy cAlpha τ0 σ0 *
        ((1 / (2 * ogaProxTau ν τ0 σ0 k)) * dx + (1 / (2 * ogaProxSigma ν τ0 σ0 k)) * dy) ≤
      (1 / 2) * (1 / ogaProxTau ν τ0 σ0 k - L_yx / ogaProxAlpha ν cAlpha τ0 σ0 (k + 1)) * dx +
        (1 / 2) * (1 / ogaProxSigma ν τ0 σ0 k - L_yy -
          ogaProxTheta ν τ0 σ0 k * (L_yx * ogaProxAlpha ν cAlpha τ0 σ0 k + L_yy)) * dy
    have hid : ogaProxDelta L_yx L_yy cAlpha τ0 σ0 *
        ((1 / (2 * ogaProxTau ν τ0 σ0 k)) * dx + (1 / (2 * ogaProxSigma ν τ0 σ0 k)) * dy) =
        (1 / 2) * (ogaProxDelta L_yx L_yy cAlpha τ0 σ0 / ogaProxTau ν τ0 σ0 k) * dx +
          (1 / 2) * (ogaProxDelta L_yx L_yy cAlpha τ0 σ0 / ogaProxSigma ν τ0 σ0 k) * dy := by ring
    rw [hid]
    nlinarith
  · exact mul_nonneg hδ_pos.le (add_nonneg
      (mul_nonneg (div_nonneg zero_le_one (by linarith)) (sq_nonneg _))
      (mul_nonneg (div_nonneg zero_le_one (by linarith)) (sq_nonneg _)))

/-- Lower bound on `ogaProxA` in terms of the two distance terms and the `L_yx`/`L_yy` tail. -/
theorem ogaProxA_lower_bound {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    {σ τ θ α : ℕ → ℝ} (hσ : ∀ k, 0 < σ k) (hτ : ∀ k, 0 < τ k) (hθ : ∀ k, 0 ≤ θ k)
    (hα : ∀ k, 0 < α k) {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    (x : H₁) (y : H₂) (k : ℕ) :
    (1 / (2 * τ k)) * ‖x - ogaProxX Φ g σ τ θ x0 y0 k‖ ^ 2 +
      (1 / 2) * (1 / σ k - θ k * (L_yx * α k + L_yy)) *
        ‖y - ogaProxY Φ g σ τ θ x0 y0 k‖ ^ 2 ≤
      ogaProxA Φ g L_yx L_yy σ τ θ α x0 y0 k x y := by
  have hqk := abs_inner_ogaProxGradDiff_le hc θ hσ hτ hα hx0 hy0 y k
  have hθk_nn : 0 ≤ θ k := hθ k
  rw [ogaProxA_def]
  set dx := ‖ogaProxX Φ g σ τ θ x0 y0 k - prevIdx (ogaProxX Φ g σ τ θ x0 y0) k‖ ^ 2
  set dy := ‖ogaProxY Φ g σ τ θ x0 y0 k - prevIdx (ogaProxY Φ g σ τ θ x0 y0) k‖ ^ 2
  set yk := ogaProxY Φ g σ τ θ x0 y0 k
  set qk := ogaProxGradDiff Φ g σ τ θ x0 y0 k
  have hneg : -((L_yx / 2) * (α k * ‖y - yk‖ ^ 2 + (1 / α k) * dx) +
      (L_yy / 2) * (‖y - yk‖ ^ 2 + dy)) ≤ ⟪qk, yk - y⟫_ℝ := neg_le_of_abs_le hqk
  have hmul : -(θ k * ((L_yx / 2) * (α k * ‖y - yk‖ ^ 2 + (1 / α k) * dx) +
      (L_yy / 2) * (‖y - yk‖ ^ 2 + dy))) ≤ θ k * ⟪qk, yk - y⟫_ℝ := by
    have := mul_le_mul_of_nonneg_left hneg hθk_nn
    linarith
  have hid : θ k * ((L_yx / 2) * (α k * ‖y - yk‖ ^ 2 + (1 / α k) * dx) +
      (L_yy / 2) * (‖y - yk‖ ^ 2 + dy)) =
      (1 / 2) * (θ k * (L_yx * α k + L_yy)) * ‖y - yk‖ ^ 2 +
        θ k * (L_yx / (2 * α k)) * dx + θ k * (L_yy / 2) * dy := by
    have hαk_ne : α k ≠ 0 := (hα k).ne'
    calc θ k * ((L_yx / 2) * (α k * ‖y - yk‖ ^ 2 + (1 / α k) * dx) +
          (L_yy / 2) * (‖y - yk‖ ^ 2 + dy))
        = (1 / 2) * (θ k * (L_yx * α k + L_yy)) * ‖y - yk‖ ^ 2 +
            θ k * (L_yx / 2 * (1 / α k)) * dx + θ k * (L_yy / 2) * dy := by ring
      _ = (1 / 2) * (θ k * (L_yx * α k + L_yy)) * ‖y - yk‖ ^ 2 +
            θ k * (L_yx / (2 * α k)) * dx + θ k * (L_yy / 2) * dy := by
            rw [show L_yx / 2 * (1 / α k) = L_yx / (2 * α k) by ring]
  have hσ_eq : 1 / (2 * σ k) = (1 / 2) * (1 / σ k) := by ring
  have hsub_eq : (1 / 2) * (1 / σ k - θ k * (L_yx * α k + L_yy)) * ‖y - yk‖ ^ 2 =
      (1 / (2 * σ k)) * ‖y - yk‖ ^ 2 -
        (1 / 2) * (θ k * (L_yx * α k + L_yy)) * ‖y - yk‖ ^ 2 := by ring
  linarith

/-- Telescoping sum bound for `∑_{j < k} t_j ((f(x^{j+1}, y)).toReal - (f(x, y^{j+1})).toReal)`
under `IsOGAProxScheduleParams`. -/
theorem ogaProx_sum_t_sub_toReal_le {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hp : IsOGAProxScheduleParams ν L_yx L_yy cAlpha τ0 σ0)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    {x : H₁} (hx : x ∈ domPhiProj Φ) {y : H₂} (hy : g y ≠ ⊤) (k : ℕ) :
    ∑ j ∈ Finset.range k,
        ogaProxWeight (ogaProxTheta ν τ0 σ0) j *
          ((saddleObj Φ g (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
              (ogaProxTheta ν τ0 σ0) x0 y0 (j + 1)) y).toReal -
            (saddleObj Φ g x (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
              (ogaProxTheta ν τ0 σ0) x0 y0 (j + 1))).toReal) ≤
      (ogaProxWeight (ogaProxTheta ν τ0 σ0) 0 / (2 * ogaProxTau ν τ0 σ0 0)) * ‖x - x0‖ ^ 2 +
        (ogaProxWeight (ogaProxTheta ν τ0 σ0) 0 / (2 * ogaProxSigma ν τ0 σ0 0)) * ‖y - y0‖ ^ 2 -
        (ogaProxWeight (ogaProxTheta ν τ0 σ0) k / (2 * ogaProxTau ν τ0 σ0 k)) *
          ‖x - ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
            (ogaProxTheta ν τ0 σ0) x0 y0 k‖ ^ 2 -
        (ogaProxWeight (ogaProxTheta ν τ0 σ0) k / 2) *
          (1 / ogaProxSigma ν τ0 σ0 k -
            ogaProxTheta ν τ0 σ0 k * (L_yx * ogaProxAlpha ν cAlpha τ0 σ0 k + L_yy)) *
          ‖y - ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
            (ogaProxTheta ν τ0 σ0) x0 y0 k‖ ^ 2 := by
  have hsch := ogaProx_schedule_pos_and_inv hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
  have hα := (ogaProx_alpha_delta_pos hp).1
  set θ := ogaProxTheta ν τ0 σ0
  set τ := ogaProxTau ν τ0 σ0
  set σ := ogaProxSigma ν τ0 σ0
  set α := ogaProxAlpha ν cAlpha τ0 σ0
  set t := ogaProxWeight θ
  have ht_nn : ∀ i, 0 ≤ t i := fun i ↦ (ogaProxWeight_pos (fun j ↦ (hsch.1 j).1) i).le
  have hstep_sum : ∑ j ∈ Finset.range k,
        t j * ((saddleObj Φ g (ogaProxX Φ g σ τ θ x0 y0 (j + 1)) y).toReal -
          (saddleObj Φ g x (ogaProxY Φ g σ τ θ x0 y0 (j + 1))).toReal) ≤
      ∑ j ∈ Finset.range k,
        (t j * ogaProxA Φ g L_yx L_yy σ τ θ α x0 y0 j x y -
          t (j + 1) * ogaProxA Φ g L_yx L_yy σ τ θ α x0 y0 (j + 1) x y) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hf := ogaProx_preliminaries_f_toReal hc hp hx0 hy0 hx hy j
    have hbc := ogaProx_preliminaries_bc Φ g hp x0 y0 x y j
    have hmul := mul_le_mul_of_nonneg_left hf (ht_nn j)
    have hC_nn := mul_nonneg (ht_nn j) (hbc.2.2.trans hbc.2.1)
    dsimp only [t, σ, τ, θ, α] at hmul hbc hC_nn ⊢
    have hsub_eq : ogaProxWeight (ogaProxTheta ν τ0 σ0) j *
        (ogaProxA Φ g L_yx L_yy (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) (ogaProxAlpha ν cAlpha τ0 σ0) x0 y0 j x y -
         ogaProxB Φ g ν L_yx L_yy (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) (ogaProxAlpha ν cAlpha τ0 σ0) x0 y0 j x y -
         ogaProxC Φ g L_yx L_yy (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) (ogaProxAlpha ν cAlpha τ0 σ0) x0 y0 j) =
      ogaProxWeight (ogaProxTheta ν τ0 σ0) j *
        ogaProxA Φ g L_yx L_yy (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) (ogaProxAlpha ν cAlpha τ0 σ0) x0 y0 j x y -
      ogaProxWeight (ogaProxTheta ν τ0 σ0) j *
        ogaProxB Φ g ν L_yx L_yy (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) (ogaProxAlpha ν cAlpha τ0 σ0) x0 y0 j x y -
      ogaProxWeight (ogaProxTheta ν τ0 σ0) j *
        ogaProxC Φ g L_yx L_yy (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
          (ogaProxTheta ν τ0 σ0) (ogaProxAlpha ν cAlpha τ0 σ0) x0 y0 j := by ring
    rw [hsub_eq] at hmul
    linarith [hbc.1, hC_nn]
  have htel : ∀ n : ℕ, ∑ j ∈ Finset.range n,
        (t j * ogaProxA Φ g L_yx L_yy σ τ θ α x0 y0 j x y -
          t (j + 1) * ogaProxA Φ g L_yx L_yy σ τ θ α x0 y0 (j + 1) x y) =
      t 0 * ogaProxA Φ g L_yx L_yy σ τ θ α x0 y0 0 x y -
        t n * ogaProxA Φ g L_yx L_yy σ τ θ α x0 y0 n x y := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hA0 : t 0 * ogaProxA Φ g L_yx L_yy σ τ θ α x0 y0 0 x y =
      (t 0 / (2 * τ 0)) * ‖x - x0‖ ^ 2 + (t 0 / (2 * σ 0)) * ‖y - y0‖ ^ 2 := by
    rw [ogaProxA_zero]; ring
  have hAk := mul_le_mul_of_nonneg_left
    (ogaProxA_lower_bound hc hsch.2.2.1 hsch.2.1 (fun j ↦ (hsch.1 j).1.le) hα hx0 hy0 x y k)
    (ht_nn k)
  have hAk_rw : t k * ((1 / (2 * τ k)) * ‖x - ogaProxX Φ g σ τ θ x0 y0 k‖ ^ 2 +
      (1 / 2) * (1 / σ k - θ k * (L_yx * α k + L_yy)) *
        ‖y - ogaProxY Φ g σ τ θ x0 y0 k‖ ^ 2) =
      (t k / (2 * τ k)) * ‖x - ogaProxX Φ g σ τ θ x0 y0 k‖ ^ 2 +
        (t k / 2) * (1 / σ k - θ k * (L_yx * α k + L_yy)) *
          ‖y - ogaProxY Φ g σ τ θ x0 y0 k‖ ^ 2 := by ring
  linarith [htel k]

/-- **Fact 3.2(v)** (`.toReal` form) on
`domPhiProj Φ × {y | g y ≠ ⊤}`. -/
theorem ogaProx_preliminaries_fhatxy_toReal {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hp : IsOGAProxScheduleParams ν L_yx L_yy cAlpha τ0 σ0)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    {x : H₁} (hx : x ∈ domPhiProj Φ) {y : H₂} (hy : g y ≠ ⊤) {k : ℕ} (hk : 0 < k) :
    let θ := ogaProxTheta ν τ0 σ0
    let τ := ogaProxTau ν τ0 σ0
    let σ := ogaProxSigma ν τ0 σ0
    let α := ogaProxAlpha ν cAlpha τ0 σ0
    let t := ogaProxWeight θ
    let xHat := ergodicAvg t (ogaProxX Φ g σ τ θ x0 y0) k
    let yHat := ergodicAvg t (ogaProxY Φ g σ τ θ x0 y0) k
    (∑ i ∈ Finset.range k, t i) * ((saddleObj Φ g xHat y).toReal - (saddleObj Φ g x yHat).toReal) ≤
      (t 0 / (2 * τ 0)) * ‖x - x0‖ ^ 2 + (t 0 / (2 * σ 0)) * ‖y - y0‖ ^ 2 -
        (t k / (2 * τ k)) * ‖x - ogaProxX Φ g σ τ θ x0 y0 k‖ ^ 2 -
        (t k / 2) * (1 / σ k - θ k * (L_yx * α k + L_yy)) *
          ‖y - ogaProxY Φ g σ τ θ x0 y0 k‖ ^ 2 := by
  have hsch := ogaProx_schedule_pos_and_inv hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
  set θ := ogaProxTheta ν τ0 σ0
  set τ := ogaProxTau ν τ0 σ0
  set σ := ogaProxSigma ν τ0 σ0
  set α := ogaProxAlpha ν cAlpha τ0 σ0
  set t := ogaProxWeight θ
  set xSeq := ogaProxX Φ g σ τ θ x0 y0
  set ySeq := ogaProxY Φ g σ τ θ x0 y0
  have ht_nn : ∀ i, 0 ≤ t i := fun i ↦ (ogaProxWeight_pos (fun j ↦ (hsch.1 j).1) i).le
  have ht0 : 0 < t 0 := ogaProxWeight_pos (fun j ↦ (hsch.1 j).1) 0
  have hxy : ∀ j, xSeq (j + 1) ∈ domPhiProj Φ ∧ g (ySeq (j + 1)) ≠ ⊤ := fun j ↦
    ogaProx_mem_domains hc θ hsch.2.2.1 hsch.2.1 hx0 hy0 (j + 1)
  have hxHat := ergodicAvg_mem_of_convex hc.domPhiProj_convex ht_nn ht0 (fun j ↦ (hxy j).1) hk
  have hyHat := ergodicAvg_mem_of_convex hc.dom_g_convex ht_nn ht0 (fun j ↦ (hxy j).2) hk
  have hf_hat_x : (saddleObj Φ g (ergodicAvg t xSeq k) y).toReal ≤
      (∑ i ∈ Finset.range k, t i)⁻¹ *
        ∑ j ∈ Finset.range k, t j * (saddleObj Φ g (xSeq (j + 1)) y).toReal := by
    have hjen := ((hc.saddleObj_x_regularity hy).2.1)
    obtain ⟨hnn, hsum1⟩ := sum_normWeights_eq_one ht_nn ht0 hk
    have hmem : ∀ j ∈ Finset.range k, (xSeq (j + 1), (saddleObj Φ g (xSeq (j + 1)) y).toReal) ∈
        {p : H₁ × ℝ | saddleObj Φ g p.1 y ≤ p.2} := fun j _ ↦
      EReal.le_coe_toReal (hc.saddleObj_ne_top (hxy j).1 hy)
    have hcomb := hjen.sum_mem hnn hsum1 hmem
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_sum, Prod.smul_snd, Prod.snd_sum,
      smul_eq_mul] at hcomb
    rw [← ergodicAvg_eq_sum_normWeights] at hcomb
    rw [← EReal.coe_toReal (hc.saddleObj_ne_top hxHat hy) (hc.saddleObj_ne_bot hxHat hy),
      EReal.coe_le_coe_iff] at hcomb
    rw [Finset.mul_sum]
    exact hcomb.trans_eq (Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _)
  have hf_hat_y : -(saddleObj Φ g x (ergodicAvg t ySeq k)).toReal ≤
      (∑ i ∈ Finset.range k, t i)⁻¹ *
        ∑ j ∈ Finset.range k, t j * (-(saddleObj Φ g x (ySeq (j + 1))).toReal) := by
    have hjen := (hc.neg_saddleObj_y_regularity hx).2
    obtain ⟨hnn, hsum1⟩ := sum_normWeights_eq_one ht_nn ht0 hk
    have hmem : ∀ j ∈ Finset.range k, (ySeq (j + 1), -(saddleObj Φ g x (ySeq (j + 1))).toReal) ∈
        {p : H₂ × ℝ | -saddleObj Φ g x p.1 ≤ p.2} := fun j _ ↦ by
      simp only [Set.mem_ofPred_eq]
      rw [← EReal.coe_toReal (hc.saddleObj_ne_top hx (hxy j).2)
        (hc.saddleObj_ne_bot hx (hxy j).2), EReal.coe_neg]
      simp
    have hcomb := hjen.sum_mem hnn hsum1 hmem
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_sum, Prod.smul_snd, Prod.snd_sum,
      smul_eq_mul] at hcomb
    rw [← ergodicAvg_eq_sum_normWeights] at hcomb
    rw [← EReal.coe_toReal (hc.saddleObj_ne_top hx hyHat) (hc.saddleObj_ne_bot hx hyHat),
      ← EReal.coe_neg, EReal.coe_le_coe_iff] at hcomb
    rw [Finset.mul_sum]
    exact hcomb.trans_eq (Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _)
  have hSpos := sum_weights_pos ht_nn ht0 hk
  have hjensen_sum : (∑ i ∈ Finset.range k, t i) *
      ((saddleObj Φ g (ergodicAvg t xSeq k) y).toReal -
        (saddleObj Φ g x (ergodicAvg t ySeq k)).toReal) ≤
      ∑ j ∈ Finset.range k,
        t j * ((saddleObj Φ g (xSeq (j + 1)) y).toReal -
          (saddleObj Φ g x (ySeq (j + 1))).toReal) := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hf_hat_x hf_hat_y) hSpos.le
    rw [mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hSpos.ne', one_mul,
      ← mul_assoc ((∑ i ∈ Finset.range k, t i)), mul_inv_cancel₀ hSpos.ne', one_mul] at h1
    calc (∑ i ∈ Finset.range k, t i) *
          ((saddleObj Φ g (ergodicAvg t xSeq k) y).toReal -
            (saddleObj Φ g x (ergodicAvg t ySeq k)).toReal)
        = (∑ i ∈ Finset.range k, t i) *
            (saddleObj Φ g (ergodicAvg t xSeq k) y).toReal +
          (∑ i ∈ Finset.range k, t i) *
            (-(saddleObj Φ g x (ergodicAvg t ySeq k)).toReal) := by ring
      _ ≤ ∑ j ∈ Finset.range k, t j * (saddleObj Φ g (xSeq (j + 1)) y).toReal +
            ∑ j ∈ Finset.range k, t j * -(saddleObj Φ g x (ySeq (j + 1))).toReal := h1
      _ = ∑ j ∈ Finset.range k,
            t j * ((saddleObj Φ g (xSeq (j + 1)) y).toReal -
              (saddleObj Φ g x (ySeq (j + 1))).toReal) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact hjensen_sum.trans (ogaProx_sum_t_sub_toReal_le hc hp hx0 hy0 hx hy k)

/-- **Fact 3.2(v)** (`EReal` form) for ALL `(x, y) ∈ H₁ × H₂`.
-/
theorem ogaProx_preliminaries_fhatxy_ereal {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {Φ : H₁ → H₂ → EReal} {g : H₂ → EReal} {ν L_yx L_yy cAlpha τ0 σ0 : ℝ}
    (hc : IsOGAProxCoupling Φ g ν L_yx L_yy)
    (hp : IsOGAProxScheduleParams ν L_yx L_yy cAlpha τ0 σ0)
    {x0 : H₁} {y0 : H₂} (hx0 : x0 ∈ domPhiProj Φ) (hy0 : g y0 ≠ ⊤)
    (x : H₁) (y : H₂) {k : ℕ} (hk : 0 < k) :
    (((∑ i ∈ Finset.range k, ogaProxWeight (ogaProxTheta ν τ0 σ0) i : ℝ) : EReal)) *
        (saddleObj Φ g
          (ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
            (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
              (ogaProxTheta ν τ0 σ0) x0 y0) k) y -
         saddleObj Φ g x
          (ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
            (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
              (ogaProxTheta ν τ0 σ0) x0 y0) k)) ≤
      (((ogaProxWeight (ogaProxTheta ν τ0 σ0) 0 / (2 * ogaProxTau ν τ0 σ0 0)) * ‖x - x0‖ ^ 2 +
        (ogaProxWeight (ogaProxTheta ν τ0 σ0) 0 / (2 * ogaProxSigma ν τ0 σ0 0)) * ‖y - y0‖ ^ 2 -
        (ogaProxWeight (ogaProxTheta ν τ0 σ0) k / (2 * ogaProxTau ν τ0 σ0 k)) *
          ‖x - ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
            (ogaProxTheta ν τ0 σ0) x0 y0 k‖ ^ 2 -
        (ogaProxWeight (ogaProxTheta ν τ0 σ0) k / 2) *
          (1 / ogaProxSigma ν τ0 σ0 k -
            ogaProxTheta ν τ0 σ0 k * (L_yx * ogaProxAlpha ν cAlpha τ0 σ0 k + L_yy)) *
          ‖y - ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
            (ogaProxTheta ν τ0 σ0) x0 y0 k‖ ^ 2 : ℝ) : EReal) := by
  have hsch := ogaProx_schedule_pos_and_inv hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
  have ht_nn : ∀ i, 0 ≤ ogaProxWeight (ogaProxTheta ν τ0 σ0) i := fun i ↦
    (ogaProxWeight_pos (fun j ↦ (hsch.1 j).1) i).le
  have ht0 : 0 < ogaProxWeight (ogaProxTheta ν τ0 σ0) 0 :=
    ogaProxWeight_pos (fun j ↦ (hsch.1 j).1) 0
  have hSpos := sum_weights_pos ht_nn ht0 hk
  obtain ⟨hxHat, hyHat⟩ := ogaProx_ergodicAvg_mem_domains hc (ogaProxTheta ν τ0 σ0)
    hsch.2.2.1 hsch.2.1 hx0 hy0 ht_nn ht0 hk
  by_cases hx : x ∈ domPhiProj Φ
  · by_cases hy : g y ≠ ⊤
    · have hreal := ogaProx_preliminaries_fhatxy_toReal hc hp hx0 hy0 hx hy hk
      dsimp only at hreal
      rw [← EReal.coe_toReal (hc.saddleObj_ne_top hxHat hy) (hc.saddleObj_ne_bot hxHat hy),
        ← EReal.coe_toReal (hc.saddleObj_ne_top hx hyHat) (hc.saddleObj_ne_bot hx hyHat),
        ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact hreal
    · push Not at hy
      have hbot1 : saddleObj Φ g
          (ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
            (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
              (ogaProxTheta ν τ0 σ0) x0 y0) k) y = ⊥ := by
        rw [saddleObj_def, hy, ← EReal.coe_toReal (hc.phi_y_ne_top hxHat y) (hc.phi_ne_bot _ y)]
        rfl
      rw [hbot1, sub_eq_add_neg, EReal.bot_add, EReal.coe_mul_bot_of_pos hSpos]
      exact bot_le
  · have htop2 : saddleObj Φ g x
        (ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
          (ogaProxY Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
            (ogaProxTheta ν τ0 σ0) x0 y0) k) = ⊤ := by
      rw [saddleObj_def, IsOGAProxCoupling.phi_eq_top_of_not_mem x hx,
        ← EReal.coe_toReal hyHat (hc.g_proper.ne_bot _), EReal.top_sub_coe]
    have hntop1 : saddleObj Φ g
        (ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
          (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
            (ogaProxTheta ν τ0 σ0) x0 y0) k) y ≠ ⊤ := by
      rw [saddleObj_def, ← EReal.coe_toReal (hc.phi_y_ne_top hxHat y) (hc.phi_ne_bot _ y)]
      induction hgy : g y with
      | bot => exact absurd hgy (hc.g_proper.ne_bot y)
      | top => simp
      | coe r => rw [← EReal.coe_sub]; exact EReal.coe_ne_top _
    rw [htop2, sub_eq_add_neg, EReal.neg_top]
    have hprod_bot :
        (((∑ i ∈ Finset.range k, ogaProxWeight (ogaProxTheta ν τ0 σ0) i : ℝ) : EReal)) *
          (saddleObj Φ g
            (ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
              (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
                (ogaProxTheta ν τ0 σ0) x0 y0) k) y + ⊥) = ⊥ := by
      induction hs1 : saddleObj Φ g
          (ergodicAvg (ogaProxWeight (ogaProxTheta ν τ0 σ0))
            (ogaProxX Φ g (ogaProxSigma ν τ0 σ0) (ogaProxTau ν τ0 σ0)
              (ogaProxTheta ν τ0 σ0) x0 y0) k) y with
      | bot => simp [EReal.coe_mul_bot_of_pos hSpos]
      | top => exact absurd hs1 hntop1
      | coe r => simp [EReal.coe_mul_bot_of_pos hSpos]
    rw [hprod_bot]
    exact bot_le

end Papers.arxiv_2310_20146
