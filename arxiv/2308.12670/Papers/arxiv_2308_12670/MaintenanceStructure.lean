module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Drent, Melvin Drent, Geert-Jan van
   Houtum, "Optimal data pooling for shared learning in maintenance operations",
   arXiv:2308.12670 (v1), https://arxiv.org/abs/2308.12670v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2308_12670.MaintenanceMDP

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Structural Properties, Asymptotic Control Limits, and Pooling Savings (`arXiv:2308.12670v1`)

Formalizes Section 4, Propositions 1–3, Appendix A.2–A.4, Figure 1,
and Section 5's relative-savings definition of Collin Drent, Melvin Drent,
and Geert-Jan van Houtum, *Optimal data pooling for shared learning in maintenance operations*
(`arXiv:2308.12670v1`, `paper.tex`) under standard Lean axioms.

## Main declarations

* `cbmAltValue_mono_x`, `cbmAltValue_mono_k`, `cbmValue_mono_x`, `cbmValue_mono_k`:
  Proposition 1 monotonicity of decomposed and joint value functions.
* `cbmPreventiveCost`, `cbmContinueCost`, `CbmReplacementOptimal`, `cbmControlLimit`,
  `cbmControlLimit_pos`, `cbmControlLimit_le`, `cbmReplacementOptimal_iff_ge_cbmControlLimit`,
  `exists_cbmControlLimit`: Proposition 2 control-limit policy
  `0 < δ ≤ ξ`. Note that `0 < δ` requires both `0 < ξ` (`\xi_i ∈ \mathbb{N}_+` at
  `paper.tex:231`) and `0 < c_p` (since when `c_p = 0`, preventive replacement is optimal at
  `x = 0`, forcing `δ = 0`, witnessed by `cbmControlLimit_eq_zero_of_cp_eq_zero`; the regime
  `c_u < c_p` gives `δ = ξ` via `cbmControlLimit_eq_threshold_of_lt`).
* `cbmAltValue_pred_horizon_eq`, `tendsto_cbmContinue_sub_preventive_atTop`,
  `eventually_not_cbmPreventiveOptimal_of_lt`, `cbmControlLimit_eventually_eq`,
  `tendsto_cbmControlLimit_atTop`: one-period-to-horizon,
  Proposition 3 limit `δ^{(k,t)} → ξ`, and Figure 1 non-monotonicity witness.
* `poolingRelativeSavings`, `cbmValue_zero_zero_const_eq`, `cbmAltValue_pos`,
  `poolingRelativeSavings_one`, `poolingRelativeSavings_lt_100`: Section 5
  relative savings `% Δ = 100 * (1 - Ṽ^N_0(0, 0) / Ṽ^1_0(0, 0))`.

## Formalization Notes

In `paper.tex` (`\label{eq:decomposedAltAsymtpote}` and
`\label{eq:decomposedAltAsymtpoteEqn}`), the `t = T - 1` formulas add `(1 - P[Z ≥ ξ_i]) c^i_p` and
`(1 - P[Z ≥ ξ_i - x]) c^i_p`, whereas `\tilde{V}^{N,i}_T(x, k) = \mathbb{I}_i(x) c^i_u` assigns
zero cost when `x < ξ_i`. The exact `t = T - 1` identity is `cbmAltValue_pred_horizon_eq` and the
discrepancy is witnessed in `exists_eq_decomposedAltAsymtpote_discrepancy`; Proposition 3
remains unaffected.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace Papers.arxiv_2308_12670

/-! ### Proposition 1: Monotonicity in Deterioration and Pooled Increments -/

private lemma cbmContinue_le_add_of_ih (prior : GammaPrior) (N T ξ : ℕ)
    {c_p c_u : ℝ} (hc_p : 0 ≤ c_p) (hc_u : 0 ≤ c_u) (hξ : 0 < ξ) {t : ℕ} (ht : t < T)
    (ih : ∀ x₁ x₂ k, x₁ ≤ x₂ →
      cbmAltValue prior N T ξ c_p c_u (t + 1) x₁ k ≤
        cbmAltValue prior N T ξ c_p c_u (t + 1) x₂ k) (x k : ℕ) :
    (∫ zk : ℕ × ℕ, cbmAltValue prior N T ξ c_p c_u (t + 1) (x + zk.1) (k + zk.1 + zk.2)
      ∂((posteriorPredictiveMeasure prior N t k).prod
        (complementPosteriorPredictiveMeasure prior N t k))) ≤
    c_u + ∫ zk : ℕ × ℕ, cbmAltValue prior N T ξ c_p c_u (t + 1) zk.1 (k + zk.1 + zk.2)
      ∂((posteriorPredictiveMeasure prior N t k).prod
        (complementPosteriorPredictiveMeasure prior N t k)) := by
  let P := (posteriorPredictiveMeasure prior N t k).prod
    (complementPosteriorPredictiveMeasure prior N t k)
  have hint0 : Integrable (fun zk : ℕ × ℕ ↦
      cbmAltValue prior N T ξ c_p c_u (t + 1) zk.1 (k + zk.1 + zk.2)) P := by
    simpa only [zero_add] using integrable_cbmAltValue prior N T ξ c_p c_u (t + 1) t 0 k k
  have hconst : (∫ zk : ℕ × ℕ,
      (c_u + cbmAltValue prior N T ξ c_p c_u (t + 1) zk.1 (k + zk.1 + zk.2)) ∂P) =
      c_u + ∫ zk : ℕ × ℕ, cbmAltValue prior N T ξ c_p c_u (t + 1) zk.1 (k + zk.1 + zk.2) ∂P := by
    rw [integral_add (integrable_const c_u) hint0, integral_const, probReal_univ, one_smul]
  rw [← hconst]
  refine integral_mono (integrable_cbmAltValue prior N T ξ c_p c_u (t + 1) t x k k)
    ((integrable_const c_u).add hint0) fun zk ↦ ?_
  set k' := k + zk.1 + zk.2
  refine ((ih (x + zk.1) (max ξ (x + zk.1)) k' (le_max_right _ _)).trans_eq
    (cbmAltValue_eq_of_le prior N T ξ c_p c_u ht (le_max_left ξ (x + zk.1)) le_rfl k')).trans ?_
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht) with hT | ht1
  · rw [cbmAltValue_of_le prior N T ξ c_p c_u hT.symm.le, cbmUnitTerminalCost_of_le c_u le_rfl]
    exact le_add_of_nonneg_right (cbmAltValue_nonneg prior N T ξ hc_p hc_u (t + 1) zk.1 k')
  · have hξ_eq : cbmAltValue prior N T ξ c_p c_u (t + 1) ξ k' = c_u + ∫ w : ℕ × ℕ,
        cbmAltValue prior N T ξ c_p c_u (t + 2) w.1 (k' + w.1 + w.2)
          ∂((posteriorPredictiveMeasure prior N (t + 1) k').prod
            (complementPosteriorPredictiveMeasure prior N (t + 1) k')) := by
      rw [cbmAltValue_eq_piecewise prior N T ξ c_p c_u ht1 ξ k']; simp
    have h0_eq : cbmAltValue prior N T ξ c_p c_u (t + 1) 0 k' = ∫ w : ℕ × ℕ,
        cbmAltValue prior N T ξ c_p c_u (t + 2) w.1 (k' + w.1 + w.2)
          ∂((posteriorPredictiveMeasure prior N (t + 1) k').prod
            (complementPosteriorPredictiveMeasure prior N (t + 1) k')) := by
      rw [cbmAltValue_eq_piecewise prior N T ξ c_p c_u ht1 0 k',
        ite_eq_left_iff.mpr fun h ↦ absurd hξ h]
      simpa only [zero_add] using min_eq_right (le_add_of_nonneg_left hc_p)
    rw [hξ_eq, ← h0_eq]
    exact add_le_add_right (ih 0 zk.1 k' (Nat.zero_le _)) c_u

/-- **Proposition 1(i)**: `\tilde{V}^{N, i}_t(x, k)` is non-decreasing
in `x` for nonnegative costs `0 ≤ c_p, c_u`. -/
theorem cbmAltValue_mono_x (prior : GammaPrior) (N T ξ : ℕ) {c_p c_u : ℝ}
    (hc_p : 0 ≤ c_p) (hc_u : 0 ≤ c_u) (t : ℕ) {x₁ x₂ : ℕ} (hx : x₁ ≤ x₂) (k : ℕ) :
    cbmAltValue prior N T ξ c_p c_u t x₁ k ≤ cbmAltValue prior N T ξ c_p c_u t x₂ k := by
  obtain ⟨rem, hrem⟩ : ∃ rem : ℕ, T - t = rem := ⟨T - t, rfl⟩
  induction rem generalizing t x₁ x₂ k with
  | zero =>
    have ht : T ≤ t := by omega
    rw [cbmAltValue_of_le prior N T ξ c_p c_u ht, cbmAltValue_of_le prior N T ξ c_p c_u ht]
    by_cases h1 : x₁ < ξ <;> by_cases h2 : x₂ < ξ
    · simp [h1, h2]
    · simp [h1, Nat.le_of_not_lt h2, hc_u]
    · exact absurd (lt_of_le_of_lt hx h2) h1
    · simp [Nat.le_of_not_lt h1, Nat.le_of_not_lt h2]
  | succ r ih =>
    have ht : t < T := by omega
    have hr : T - (t + 1) = r := by omega
    by_cases hξ : ξ = 0
    · subst hξ
      exact le_of_eq (cbmAltValue_eq_of_le prior N T 0 c_p c_u ht.le
        (Nat.zero_le x₁) (Nat.zero_le x₂) k)
    · by_cases h1 : x₁ < ξ
      · by_cases h2 : x₂ < ξ
        · rw [cbmAltValue_eq_piecewise prior N T ξ c_p c_u ht x₁ k,
            cbmAltValue_eq_piecewise prior N T ξ c_p c_u ht x₂ k,
            ite_eq_left_iff.mpr fun hp ↦ absurd hp (not_not.mpr h1),
            ite_eq_left_iff.mpr fun hp ↦ absurd hp (not_not.mpr h2)]
          exact min_le_min_left _ (integral_mono
            (integrable_cbmAltValue prior N T ξ c_p c_u (t + 1) t x₁ k k)
            (integrable_cbmAltValue prior N T ξ c_p c_u (t + 1) t x₂ k k) fun zk ↦
            ih (t + 1) (Nat.add_le_add_right hx zk.1) _ hr)
        · rw [cbmAltValue_eq_piecewise prior N T ξ c_p c_u ht x₁ k,
            cbmAltValue_eq_piecewise prior N T ξ c_p c_u ht x₂ k,
            ite_eq_left_iff.mpr fun hp ↦ absurd hp (not_not.mpr h1),
            ite_eq_right_iff.mpr fun hp ↦ absurd hp h2]
          exact (min_le_right _ _).trans (cbmContinue_le_add_of_ih prior N T ξ hc_p hc_u
            (Nat.pos_of_ne_zero hξ) ht (fun a₁ a₂ m ha ↦ ih (t + 1) ha m hr) x₁ k)
      · exact le_of_eq (cbmAltValue_eq_of_le prior N T ξ c_p c_u ht.le
          (Nat.le_of_not_lt h1) ((Nat.le_of_not_lt h1).trans hx) k)

/-- **Proposition 1(ii)**: `\tilde{V}^{N, i}_t(x, k)` is non-decreasing
in `k` for nonnegative costs `0 ≤ c_p, c_u`. -/
theorem cbmAltValue_mono_k (prior : GammaPrior) (N T ξ : ℕ) {c_p c_u : ℝ}
    (hc_p : 0 ≤ c_p) (hc_u : 0 ≤ c_u) (t x : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    cbmAltValue prior N T ξ c_p c_u t x k₁ ≤ cbmAltValue prior N T ξ c_p c_u t x k₂ := by
  obtain ⟨rem, hrem⟩ : ∃ rem : ℕ, T - t = rem := ⟨T - t, rfl⟩
  induction rem generalizing t x k₁ k₂ with
  | zero =>
    have ht : T ≤ t := by omega
    rw [cbmAltValue_of_le prior N T ξ c_p c_u ht, cbmAltValue_of_le prior N T ξ c_p c_u ht]
  | succ r ih =>
    have ht : t < T := by omega
    have hr : T - (t + 1) = r := by omega
    have hstep : ∀ x₀ : ℕ,
        (∫ zk : ℕ × ℕ, cbmAltValue prior N T ξ c_p c_u (t + 1) (x₀ + zk.1) (k₁ + zk.1 + zk.2)
          ∂((posteriorPredictiveMeasure prior N t k₁).prod
            (complementPosteriorPredictiveMeasure prior N t k₁))) ≤
        ∫ zk : ℕ × ℕ, cbmAltValue prior N T ξ c_p c_u (t + 1) (x₀ + zk.1) (k₂ + zk.1 + zk.2)
          ∂((posteriorPredictiveMeasure prior N t k₂).prod
            (complementPosteriorPredictiveMeasure prior N t k₂)) := fun x₀ ↦ by
      refine (integral_mono (integrable_cbmAltValue prior N T ξ c_p c_u (t + 1) t x₀ k₁ k₁)
        (integrable_cbmAltValue prior N T ξ c_p c_u (t + 1) t x₀ k₂ k₁)
        fun zk ↦ ih (t + 1) (x₀ + zk.1) (by omega) hr).trans ?_
      have hmono : Monotone fun zk : ℕ × ℕ ↦
          cbmAltValue prior N T ξ c_p c_u (t + 1) (x₀ + zk.1) (k₂ + zk.1 + zk.2) := fun a b hab ↦
        (cbmAltValue_mono_x prior N T ξ hc_p hc_u (t + 1) (Nat.add_le_add_left hab.1 x₀) _).trans
          (ih (t + 1) (x₀ + b.1) (Nat.add_le_add (Nat.add_le_add_left hab.1 k₂) hab.2) hr)
      exact integral_prod_posteriorPredictiveMeasure_mono prior N t hk hmono
        (integrable_cbmAltValue prior N T ξ c_p c_u (t + 1) t x₀ k₂ k₁)
        (integrable_cbmAltValue prior N T ξ c_p c_u (t + 1) t x₀ k₂ k₂)
    rw [cbmAltValue_eq_piecewise prior N T ξ c_p c_u ht x k₁,
      cbmAltValue_eq_piecewise prior N T ξ c_p c_u ht x k₂]
    have h0 := hstep 0; simp only [zero_add] at h0
    split_ifs with hx
    · exact min_le_min (add_le_add_right h0 c_p) (hstep x)
    · exact add_le_add_right h0 c_u

/-- Joint value monotonicity in deterioration levels. -/
theorem cbmValue_mono_x (prior : GammaPrior) (N T : ℕ) (ξ : Fin N → ℕ) {c_p c_u : Fin N → ℝ}
    (hc_p : ∀ i : Fin N, 0 ≤ c_p i) (hc_u : ∀ i : Fin N, 0 ≤ c_u i)
    (t : ℕ) {x₁ x₂ : Fin N → ℕ} (hx : ∀ i : Fin N, x₁ i ≤ x₂ i) (k : ℕ) :
    cbmValue prior N T ξ c_p c_u t x₁ k ≤ cbmValue prior N T ξ c_p c_u t x₂ k := by
  by_cases ht : t ≤ T
  · rw [cbmValue_eq_sum_cbmAltValue prior N T ξ c_p c_u ht x₁ k,
      cbmValue_eq_sum_cbmAltValue prior N T ξ c_p c_u ht x₂ k]
    exact Finset.sum_le_sum fun i _ ↦
      cbmAltValue_mono_x prior N T (ξ i) (hc_p i) (hc_u i) t (hx i) k
  · have hle : T ≤ t := Nat.le_of_not_ge ht
    rw [cbmValue_of_le prior N T ξ c_p c_u hle x₁ k,
      cbmValue_of_le prior N T ξ c_p c_u hle x₂ k, cbmTerminalCost_def, cbmTerminalCost_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [cbmAltValue_self] using
      cbmAltValue_mono_x prior N T (ξ i) (hc_p i) (hc_u i) T (hx i) k

/-- Joint value monotonicity in cumulative pooled increments. -/
theorem cbmValue_mono_k (prior : GammaPrior) (N T : ℕ) (ξ : Fin N → ℕ) {c_p c_u : Fin N → ℝ}
    (hc_p : ∀ i : Fin N, 0 ≤ c_p i) (hc_u : ∀ i : Fin N, 0 ≤ c_u i)
    (t : ℕ) (x : Fin N → ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    cbmValue prior N T ξ c_p c_u t x k₁ ≤ cbmValue prior N T ξ c_p c_u t x k₂ := by
  by_cases ht : t ≤ T
  · rw [cbmValue_eq_sum_cbmAltValue prior N T ξ c_p c_u ht x k₁,
      cbmValue_eq_sum_cbmAltValue prior N T ξ c_p c_u ht x k₂]
    exact Finset.sum_le_sum fun i _ ↦
      cbmAltValue_mono_k prior N T (ξ i) (hc_p i) (hc_u i) t (x i) hk
  · have hle : T ≤ t := Nat.le_of_not_ge ht
    rw [cbmValue_of_le prior N T ξ c_p c_u hle x k₁, cbmValue_of_le prior N T ξ c_p c_u hle x k₂]

/-! ### Proposition 2: Optimality of a Control-Limit Policy -/

/-- Expected cost of preventive replacement (`a = 1`, operating) in `\label{eq:decomposedAlt}`. -/
def cbmPreventiveCost (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ) (t k : ℕ) : ℝ :=
  c_p + ∫ zk : ℕ × ℕ, cbmAltValue prior N T ξ c_p c_u (t + 1) zk.1 (k + zk.1 + zk.2)
    ∂((posteriorPredictiveMeasure prior N t k).prod
      (complementPosteriorPredictiveMeasure prior N t k))

/-- Definitional equation for `cbmPreventiveCost`. -/
theorem cbmPreventiveCost_def (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ) (t k : ℕ) :
    cbmPreventiveCost prior N T ξ c_p c_u t k = c_p + ∫ zk : ℕ × ℕ,
      cbmAltValue prior N T ξ c_p c_u (t + 1) zk.1 (k + zk.1 + zk.2)
        ∂((posteriorPredictiveMeasure prior N t k).prod
          (complementPosteriorPredictiveMeasure prior N t k)) := rfl

/-- Expected cost of leaving a component in operation (`a = 0`) in `\label{eq:decomposedAlt}`. -/
def cbmContinueCost (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ) (t x k : ℕ) : ℝ :=
  ∫ zk : ℕ × ℕ, cbmAltValue prior N T ξ c_p c_u (t + 1) (x + zk.1) (k + zk.1 + zk.2)
    ∂((posteriorPredictiveMeasure prior N t k).prod
      (complementPosteriorPredictiveMeasure prior N t k))

/-- Definitional equation for `cbmContinueCost`. -/
theorem cbmContinueCost_def (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ) (t x k : ℕ) :
    cbmContinueCost prior N T ξ c_p c_u t x k = ∫ zk : ℕ × ℕ,
      cbmAltValue prior N T ξ c_p c_u (t + 1) (x + zk.1) (k + zk.1 + zk.2)
        ∂((posteriorPredictiveMeasure prior N t k).prod
          (complementPosteriorPredictiveMeasure prior N t k)) := rfl

/-- At `x = 0`, `cbmContinueCost` equals `cbmPreventiveCost - c_p`. -/
@[simp] theorem cbmContinueCost_zero (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ) (t k : ℕ) :
    cbmContinueCost prior N T ξ c_p c_u t 0 k =
      cbmPreventiveCost prior N T ξ c_p c_u t k - c_p := by
  rw [cbmContinueCost_def, cbmPreventiveCost_def]; simp

/-- Piecewise Bellman decomposition in terms of `cbmPreventiveCost` and `cbmContinueCost`. -/
theorem cbmAltValue_eq_min_preventive_continue (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ)
    {t x : ℕ} (ht : t < T) (hx : x < ξ) (k : ℕ) :
    cbmAltValue prior N T ξ c_p c_u t x k =
      min (cbmPreventiveCost prior N T ξ c_p c_u t k)
        (cbmContinueCost prior N T ξ c_p c_u t x k) := by
  rw [cbmAltValue_eq_piecewise prior N T ξ c_p c_u ht x k,
    ite_eq_left_iff.mpr fun hp ↦ absurd hp (not_not.mpr hx),
    cbmPreventiveCost_def, cbmContinueCost_def]

/-- Monotonicity of `cbmContinueCost` in the deterioration level `x`. -/
theorem cbmContinueCost_mono_x (prior : GammaPrior) (N T ξ : ℕ) {c_p c_u : ℝ}
    (hc_p : 0 ≤ c_p) (hc_u : 0 ≤ c_u) (t : ℕ) {x₁ x₂ : ℕ} (hx : x₁ ≤ x₂) (k : ℕ) :
    cbmContinueCost prior N T ξ c_p c_u t x₁ k ≤ cbmContinueCost prior N T ξ c_p c_u t x₂ k := by
  rw [cbmContinueCost_def, cbmContinueCost_def]
  exact integral_mono (integrable_cbmAltValue prior N T ξ c_p c_u (t + 1) t x₁ k k)
    (integrable_cbmAltValue prior N T ξ c_p c_u (t + 1) t x₂ k k)
    fun zk ↦ cbmAltValue_mono_x prior N T ξ hc_p hc_u (t + 1) (Nat.add_le_add_right hx zk.1) _

/-- Predicate asserting that replacement (`a = 1`) achieves the Bellman infimum at `(t, x, k)`. -/
def CbmReplacementOptimal (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ)
    (t x k : ℕ) : Prop :=
  cbmUnitDirectCost ξ c_p c_u x 1 +
      ∫ zk : ℕ × ℕ, cbmAltValue prior N T ξ c_p c_u (t + 1) zk.1 (k + zk.1 + zk.2)
        ∂((posteriorPredictiveMeasure prior N t k).prod
          (complementPosteriorPredictiveMeasure prior N t k)) =
    cbmAltValue prior N T ξ c_p c_u t x k

/-- Definitional characterization of `CbmReplacementOptimal`. -/
theorem cbmReplacementOptimal_def (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ)
    (t x k : ℕ) :
    CbmReplacementOptimal prior N T ξ c_p c_u t x k ↔
      cbmUnitDirectCost ξ c_p c_u x 1 + ∫ zk : ℕ × ℕ,
          cbmAltValue prior N T ξ c_p c_u (t + 1) zk.1 (k + zk.1 + zk.2)
          ∂((posteriorPredictiveMeasure prior N t k).prod
            (complementPosteriorPredictiveMeasure prior N t k)) =
        cbmAltValue prior N T ξ c_p c_u t x k := Iff.rfl

/-- Below `ξ`, replacement is optimal at `t < T` iff preventive cost ≤ continuation cost. -/
theorem cbmReplacementOptimal_iff_of_lt (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ)
    {t x : ℕ} (ht : t < T) (hx : x < ξ) (k : ℕ) :
    CbmReplacementOptimal prior N T ξ c_p c_u t x k ↔
      cbmPreventiveCost prior N T ξ c_p c_u t k ≤
        cbmContinueCost prior N T ξ c_p c_u t x k := by
  rw [cbmReplacementOptimal_def, cbmUnitDirectCost_one_of_lt c_p c_u hx, ← cbmPreventiveCost_def,
    cbmAltValue_eq_min_preventive_continue prior N T ξ c_p c_u ht hx k, eq_comm, min_eq_left_iff]

/-- Above `ξ`, corrective replacement is always optimal at `t < T`. -/
theorem cbmReplacementOptimal_of_le (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ)
    {t x : ℕ} (ht : t < T) (hx : ξ ≤ x) (k : ℕ) :
    CbmReplacementOptimal prior N T ξ c_p c_u t x k := by
  rw [cbmReplacementOptimal_def, cbmUnitDirectCost_of_le c_p c_u hx 1,
    cbmAltValue_eq_piecewise prior N T ξ c_p c_u ht x k,
    ite_eq_right_iff.mpr fun hp ↦ absurd hp (Nat.not_lt.mpr hx)]

/-- Optimal control limit `\delta^{(k,t)}`: least `x ≤ ξ` where
preventive replacement beats or matches waiting, or `ξ` if none below `ξ` does. -/
def cbmControlLimit (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ) (t k : ℕ) : ℕ :=
  sInf {x : ℕ | x = ξ ∨
    cbmPreventiveCost prior N T ξ c_p c_u t k ≤ cbmContinueCost prior N T ξ c_p c_u t x k}

/-- Definitional equation for `cbmControlLimit`. -/
theorem cbmControlLimit_def (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ) (t k : ℕ) :
    cbmControlLimit prior N T ξ c_p c_u t k = sInf {x : ℕ | x = ξ ∨
      cbmPreventiveCost prior N T ξ c_p c_u t k ≤
        cbmContinueCost prior N T ξ c_p c_u t x k} := rfl

private lemma cbmControlLimit_mem (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ) (t k : ℕ) :
    cbmControlLimit prior N T ξ c_p c_u t k = ξ ∨ cbmPreventiveCost prior N T ξ c_p c_u t k ≤
      cbmContinueCost prior N T ξ c_p c_u t (cbmControlLimit prior N T ξ c_p c_u t k) k :=
  Nat.sInf_mem (⟨ξ, Or.inl rfl⟩ : {x : ℕ | x = ξ ∨ cbmPreventiveCost prior N T ξ c_p c_u t k ≤
    cbmContinueCost prior N T ξ c_p c_u t x k}.Nonempty)

/-- The control limit never exceeds the failure threshold: `cbmControlLimit ≤ ξ`. -/
theorem cbmControlLimit_le (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ) (t k : ℕ) :
    cbmControlLimit prior N T ξ c_p c_u t k ≤ ξ := Nat.sInf_le (Or.inl rfl)

/-- When `0 < ξ` and `0 < c_p`, the control limit is strictly positive (`0 < \delta^{(k,t)}`). -/
theorem cbmControlLimit_pos (prior : GammaPrior) (N T : ℕ) {ξ : ℕ} (hξ : 0 < ξ)
    {c_p : ℝ} (hc_p : 0 < c_p) (c_u : ℝ) (t k : ℕ) :
    0 < cbmControlLimit prior N T ξ c_p c_u t k := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hmem := cbmControlLimit_mem prior N T ξ c_p c_u t k
  rw [h0, cbmContinueCost_zero] at hmem
  rcases hmem with rfl | hle
  · exact hξ.false
  · linarith

/-- **Control-limit equivalence**: At `t < T` with `0 ≤ c_p, c_u`, replacement is optimal at
`(x, k)` if and only if `cbmControlLimit prior N T ξ c_p c_u t k ≤ x`. -/
theorem cbmReplacementOptimal_iff_ge_cbmControlLimit (prior : GammaPrior) (N T ξ : ℕ)
    {c_p c_u : ℝ} (hc_p : 0 ≤ c_p) (hc_u : 0 ≤ c_u) {t : ℕ} (ht : t < T) (x k : ℕ) :
    CbmReplacementOptimal prior N T ξ c_p c_u t x k ↔
      cbmControlLimit prior N T ξ c_p c_u t k ≤ x := by
  by_cases hx : x < ξ
  · rw [cbmReplacementOptimal_iff_of_lt prior N T ξ c_p c_u ht hx k]
    refine ⟨fun hle ↦ Nat.sInf_le (Or.inr hle), fun hδ ↦ ?_⟩
    rcases cbmControlLimit_mem prior N T ξ c_p c_u t k with heq | hprev
    · exact absurd (heq ▸ hδ) hx.not_ge
    · exact hprev.trans (cbmContinueCost_mono_x prior N T ξ hc_p hc_u t hδ k)
  · have hxge : ξ ≤ x := Nat.le_of_not_lt hx
    exact iff_of_true (cbmReplacementOptimal_of_le prior N T ξ c_p c_u ht hxge k)
      ((cbmControlLimit_le prior N T ξ c_p c_u t k).trans hxge)

/-- **Proposition 2**: For `t < T`, `0 < ξ`, `0 < c_p`, and `0 ≤ c_u`,
there exists `0 < δ ≤ ξ` such that replacement is optimal at `(x, k)` iff `δ ≤ x`. -/
theorem exists_cbmControlLimit (prior : GammaPrior) (N T : ℕ) {ξ : ℕ} (hξ : 0 < ξ)
    {c_p c_u : ℝ} (hc_p : 0 < c_p) (hc_u : 0 ≤ c_u) {t : ℕ} (ht : t < T) (k : ℕ) :
    ∃ δ : ℕ, 0 < δ ∧ δ ≤ ξ ∧
      ∀ x : ℕ, CbmReplacementOptimal prior N T ξ c_p c_u t x k ↔ δ ≤ x :=
  ⟨cbmControlLimit prior N T ξ c_p c_u t k, cbmControlLimit_pos prior N T hξ hc_p c_u t k,
    cbmControlLimit_le prior N T ξ c_p c_u t k,
    fun x ↦ cbmReplacementOptimal_iff_ge_cbmControlLimit prior N T ξ hc_p.le hc_u ht x k⟩

/-- At `x = 0`, preventive replacement is never optimal when `0 < ξ`, `0 < c_p`, and `t < T`. -/
theorem not_cbmReplacementOptimal_zero (prior : GammaPrior) (N T : ℕ) {ξ : ℕ} (hξ : 0 < ξ)
    {c_p : ℝ} (hc_p : 0 < c_p) (c_u : ℝ) {t : ℕ} (ht : t < T) (k : ℕ) :
    ¬ CbmReplacementOptimal prior N T ξ c_p c_u t 0 k := by
  rw [cbmReplacementOptimal_iff_of_lt prior N T ξ c_p c_u ht hξ k, cbmContinueCost_zero]
  linarith

/-- Sharpness of `0 < c_p` for `0 < δ` in Proposition 2. -/
theorem cbmControlLimit_eq_zero_of_cp_eq_zero (prior : GammaPrior) (N T ξ : ℕ)
    (c_u : ℝ) (t k : ℕ) : cbmControlLimit prior N T ξ 0 c_u t k = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (Or.inr (by rw [cbmContinueCost_zero, sub_zero])))

/-- When `c_u < c_p` (`0 ≤ c_u`), preventive replacement never pays before failure: `δ = ξ`. -/
theorem cbmControlLimit_eq_threshold_of_lt (prior : GammaPrior) (N T ξ : ℕ)
    {c_p c_u : ℝ} (hc_u : 0 ≤ c_u) (hup : c_u < c_p) {t : ℕ} (ht : t < T) (k : ℕ) :
    cbmControlLimit prior N T ξ c_p c_u t k = ξ := by
  refine le_antisymm (cbmControlLimit_le prior N T ξ c_p c_u t k) ?_
  have hc_p : 0 ≤ c_p := hc_u.trans hup.le
  rcases cbmControlLimit_mem prior N T ξ c_p c_u t k with heq | hprev
  · exact heq.ge
  · by_contra hlt
    have hcont_le := cbmContinue_le_add_of_ih prior N T ξ hc_p hc_u (by omega) ht
      (fun a₁ a₂ m ha ↦ cbmAltValue_mono_x prior N T ξ hc_p hc_u (t + 1) ha m)
      (cbmControlLimit prior N T ξ c_p c_u t k) k
    rw [← cbmContinueCost_def] at hcont_le; rw [cbmPreventiveCost_def] at hprev; linarith

/-! ### One-Period-to-Horizon Formula and Proposition 3 Asymptotics -/

private lemma cbmContinueCost_pred_horizon_eq (prior : GammaPrior) (N : ℕ) {T : ℕ} (hT : 0 < T)
    (ξ : ℕ) (c_p c_u : ℝ) (y k : ℕ) :
    cbmContinueCost prior N T ξ c_p c_u (T - 1) y k =
      c_u * (posteriorPredictiveMeasure prior N (T - 1) k).real (Set.Ici (ξ - y)) := by
  let μ := posteriorPredictiveMeasure prior N (T - 1) k
  let ν := complementPosteriorPredictiveMeasure prior N (T - 1) k
  have hfun : (fun zk : ℕ × ℕ ↦
      cbmAltValue prior N T ξ c_p c_u (T - 1 + 1) (y + zk.1) (k + zk.1 + zk.2)) =
      (Set.Ici (ξ - y) ×ˢ Set.univ : Set (ℕ × ℕ)).indicator (fun _ ↦ c_u) := by
    ext zk; rw [Nat.sub_add_cancel hT, cbmAltValue_self]
    by_cases hzk : ξ - y ≤ zk.1
    · simp [cbmUnitTerminalCost_of_le c_u (by omega : ξ ≤ y + zk.1), Set.indicator_of_mem, hzk]
    · simp [cbmUnitTerminalCost_of_lt c_u (by omega : y + zk.1 < ξ), Set.indicator_of_notMem, hzk]
  rw [cbmContinueCost_def]
  change (∫ zk : ℕ × ℕ,
      cbmAltValue prior N T ξ c_p c_u (T - 1 + 1) (y + zk.1) (k + zk.1 + zk.2) ∂(μ.prod ν)) =
    c_u * μ.real (Set.Ici (ξ - y))
  rw [hfun, integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul,
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    probReal_univ, mul_one, mul_comm]

/-- One-period-to-horizon (`t = T - 1`) Bellman identity matching the corrected form of
`\label{eq:decomposedAltAsymtpote}` for `0 < T` and `x < ξ`. -/
theorem cbmAltValue_pred_horizon_eq (prior : GammaPrior) (N : ℕ) {T : ℕ} (hT : 0 < T)
    {ξ x : ℕ} (hx : x < ξ) (c_p c_u : ℝ) (k : ℕ) :
    cbmAltValue prior N T ξ c_p c_u (T - 1) x k =
      min (c_p + c_u * (posteriorPredictiveMeasure prior N (T - 1) k).real (Set.Ici ξ))
        (c_u * (posteriorPredictiveMeasure prior N (T - 1) k).real (Set.Ici (ξ - x))) := by
  rw [cbmAltValue_eq_min_preventive_continue prior N T ξ c_p c_u
    (Nat.sub_lt hT Nat.zero_lt_one) hx k]
  have h0 := cbmContinueCost_pred_horizon_eq prior N hT ξ c_p c_u 0 k
  rw [cbmContinueCost_zero, Nat.sub_zero] at h0
  rw [show cbmPreventiveCost prior N T ξ c_p c_u (T - 1) k =
      c_p + c_u * (posteriorPredictiveMeasure prior N (T - 1) k).real (Set.Ici ξ) by linarith,
    cbmContinueCost_pred_horizon_eq prior N hT ξ c_p c_u x k]

private lemma pred_horizon_one_half_probs :
    let prior : GammaPrior := ⟨1, 1, one_pos, one_pos⟩
    (posteriorPredictiveMeasure prior 1 (1 - 1) 0).real (Set.Ici 1) = 1 / 2 ∧
      (posteriorPredictiveMeasure prior 1 (1 - 1) 0).real (Set.Ici 2) = 1 / 4 := by
  intro prior
  let μ := TauCeti.Probability.negativeBinomialMeasure 1 (1 / 2)
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure zero_le_one
      (by norm_num) (by norm_num)
  have hμ : posteriorPredictiveMeasure prior 1 (1 - 1) 0 = μ := by
    rw [Nat.sub_self, posteriorPredictiveMeasure_def, posteriorAlpha_zero,
      posteriorSuccessProb_def, posteriorBeta_zero]
    exact congrArg (TauCeti.Probability.negativeBinomialMeasure 1) (by norm_num [prior])
  have hsing : ∀ m : ℕ, μ.real {m} = (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
    rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton
        zero_le_one (by norm_num) (by norm_num) m,
      TauCeti.Probability.negativeBinomialWeightReal_eq_coeff zero_le_one m]
    simp only [Ring.multichoose_one]; norm_num [pow_succ]; ring
  have h1 : μ.real (Set.Ici 1) = 1 / 2 := by
    rw [show Set.Ici (1 : ℕ) = ({0} : Set ℕ)ᶜ by ext z; simp; omega,
      measureReal_compl MeasurableSet.of_discrete, probReal_univ, hsing 0]; norm_num
  have hadd : μ.real (Set.Ici 1) = μ.real {1} + μ.real (Set.Ici 2) :=
    (show Set.Ici 1 = {1} ∪ Set.Ici 2 by ext z; simp; omega) ▸
      measureReal_union (Set.disjoint_singleton_left.mpr (by simp)) MeasurableSet.of_discrete
  rw [hμ, h1]; rw [h1, hsing 1] at hadd; exact ⟨rfl, by linarith⟩

/-- Non-vacuity witness for strict interior control limit (`0 < δ < ξ`). -/
theorem exists_strict_interior_cbmControlLimit :
    ∃ (prior : GammaPrior) (N T ξ t k : ℕ) (c_p c_u : ℝ),
      0 < ξ ∧ 0 < c_p ∧ c_p < c_u ∧ t < T ∧
        0 < cbmControlLimit prior N T ξ c_p c_u t k ∧
        cbmControlLimit prior N T ξ c_p c_u t k < ξ := by
  let prior : GammaPrior := ⟨1, 1, one_pos, one_pos⟩
  refine ⟨prior, 1, 1, 2, 0, 0, 1, 10, by norm_num, by norm_num, by norm_num, Nat.zero_lt_one,
    cbmControlLimit_pos prior 1 1 (by norm_num) one_pos 10 0 0, ?_⟩
  have h0 := cbmContinueCost_pred_horizon_eq prior 1 Nat.zero_lt_one 2 1 10 0 0
  have h1 := cbmContinueCost_pred_horizon_eq prior 1 Nat.zero_lt_one 2 1 10 1 0
  rw [cbmContinueCost_zero, Nat.sub_zero, pred_horizon_one_half_probs.2] at h0
  rw [pred_horizon_one_half_probs.1] at h1; simp only [Nat.sub_self] at h0 h1
  exact lt_of_le_of_lt (Nat.sInf_le (Or.inr (by linarith))) Nat.one_lt_two

/-- Witness for the discrepancy in `\label{eq:decomposedAltAsymtpote}` and
`\label{eq:decomposedAltAsymtpoteEqn}` (`paper.tex:395,399`). -/
theorem exists_eq_decomposedAltAsymtpote_discrepancy :
    ∃ (prior : GammaPrior) (N T ξ x k : ℕ) (c_p c_u : ℝ),
      0 < T ∧ x < ξ ∧ 0 < c_p ∧ c_p < c_u ∧
        let pZ := (posteriorPredictiveMeasure prior N (T - 1) k).real (Set.Ici ξ)
        let pZx := (posteriorPredictiveMeasure prior N (T - 1) k).real (Set.Ici (ξ - x))
        CbmReplacementOptimal prior N T ξ c_p c_u (T - 1) x k ∧
          c_p + pZ * c_u < pZx * c_u ∧
          pZx * c_u + (1 - pZx) * c_p < c_p + pZ * c_u + (1 - pZ) * c_p := by
  let prior : GammaPrior := ⟨1, 1, one_pos, one_pos⟩
  refine ⟨prior, 1, 1, 2, 1, 0, 1, 9 / 2,
    Nat.zero_lt_one, by norm_num, by norm_num, by norm_num, ?_⟩
  dsimp only; rw [pred_horizon_one_half_probs.2, show (2 - 1 : ℕ) = 1 from rfl,
    pred_horizon_one_half_probs.1]
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [cbmReplacementOptimal_iff_of_lt prior 1 1 2 1 (9 / 2) Nat.zero_lt_one (by norm_num) 0]
  have h0 := cbmContinueCost_pred_horizon_eq prior 1 Nat.zero_lt_one 2 1 (9 / 2) 0 0
  have h1 := cbmContinueCost_pred_horizon_eq prior 1 Nat.zero_lt_one 2 1 (9 / 2) 1 0
  rw [cbmContinueCost_zero, Nat.sub_zero, pred_horizon_one_half_probs.2] at h0
  rw [pred_horizon_one_half_probs.1] at h1; simp only [Nat.sub_self] at h0 h1; linarith

/-- Lower-tail vanishing of the posterior predictive distribution as `k → ∞`:
`P(Z(k) < ξ) → 0`. -/
theorem tendsto_posteriorPredictive_Iio_atTop (prior : GammaPrior) (N t ξ : ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦ (posteriorPredictiveMeasure prior N t k).real (Set.Iio ξ))
      Filter.atTop (nhds 0) := by
  have hnb := ProbabilityTheory.tendsto_measureReal_Iio_negativeBinomialMeasure_atTop
    (posteriorSuccessProb_pos prior N t) (posteriorSuccessProb_lt_one prior N t) ξ
  have hα : Filter.Tendsto (fun k : ℕ ↦ posteriorAlpha prior k) Filter.atTop Filter.atTop := by
    simpa [posteriorAlpha_def] using
      Filter.tendsto_atTop_add_const_left Filter.atTop prior.alpha₀ tendsto_natCast_atTop_atTop
  simp_rw [posteriorPredictiveMeasure_def]; exact hnb.comp hα

/-- Vanishing difference between continuation and post-replacement expected future costs as
`k → ∞`: for `t < T` and `0 ≤ c_p, c_u`,
`cbmContinueCost t x k - (cbmPreventiveCost t k - c_p) → 0`. -/
theorem tendsto_cbmContinue_sub_preventive_atTop (prior : GammaPrior) (N T ξ : ℕ)
    {c_p c_u : ℝ} (hc_p : 0 ≤ c_p) (hc_u : 0 ≤ c_u) {t : ℕ} (ht : t < T) (x : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ cbmContinueCost prior N T ξ c_p c_u t x k -
        (cbmPreventiveCost prior N T ξ c_p c_u t k - c_p)) Filter.atTop (nhds 0) := by
  set B : ℝ := ((T - t : ℕ) : ℝ) * max c_p c_u
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (le_max_of_le_left hc_p)
  have hB_eq : ((T - (t + 1) + 1 : ℕ) : ℝ) * max c_p c_u = B := by
    rw [show T - (t + 1) + 1 = T - t by omega]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun k ↦ ?_)
    (by simpa using (tendsto_posteriorPredictive_Iio_atTop prior N t ξ).mul_const B))
  let μ := posteriorPredictiveMeasure prior N t k
  let ν := complementPosteriorPredictiveMeasure prior N t k
  have h0_int : Integrable (fun zk : ℕ × ℕ ↦
      cbmAltValue prior N T ξ c_p c_u (t + 1) zk.1 (k + zk.1 + zk.2)) (μ.prod ν) := by
    simpa only [zero_add] using integrable_cbmAltValue prior N T ξ c_p c_u (t + 1) t 0 k k
  have hind_eq : (∫ zk : ℕ × ℕ,
        (Set.Iio ξ ×ˢ Set.univ : Set (ℕ × ℕ)).indicator (fun _ ↦ B) zk ∂(μ.prod ν)) =
      μ.real (Set.Iio ξ) * B := by
    rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul,
      measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, probReal_univ, mul_one]
  rw [cbmContinueCost_def, cbmPreventiveCost_def, add_sub_cancel_left]
  change ‖(∫ zk : ℕ × ℕ, cbmAltValue prior N T ξ c_p c_u (t + 1) (x + zk.1) (k + zk.1 + zk.2)
      ∂(μ.prod ν)) - (∫ zk : ℕ × ℕ, cbmAltValue prior N T ξ c_p c_u (t + 1) zk.1
      (k + zk.1 + zk.2) ∂(μ.prod ν))‖ ≤ μ.real (Set.Iio ξ) * B
  rw [← integral_sub (integrable_cbmAltValue prior N T ξ c_p c_u (t + 1) t x k k) h0_int]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((integrable_cbmAltValue prior N T ξ c_p c_u (t + 1) t x k k).sub h0_int).norm
    ((integrable_const B).indicator MeasurableSet.of_discrete) fun zk ↦ ?_).trans_eq hind_eq)
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  by_cases hzk : zk.1 < ξ
  · rw [Set.indicator_of_mem (Set.mk_mem_prod hzk (Set.mem_univ _))]
    have h1_nn := cbmAltValue_nonneg prior N T ξ hc_p hc_u (t + 1) (x + zk.1) (k + zk.1 + zk.2)
    have h2_nn := cbmAltValue_nonneg prior N T ξ hc_p hc_u (t + 1) zk.1 (k + zk.1 + zk.2)
    have h1_le := (cbmAltValue_le prior N T ξ hc_p hc_u (t + 1) (x + zk.1)
      (k + zk.1 + zk.2)).trans_eq hB_eq
    have h2_le := (cbmAltValue_le prior N T ξ hc_p hc_u (t + 1) zk.1
      (k + zk.1 + zk.2)).trans_eq hB_eq
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · have hξle : ξ ≤ zk.1 := Nat.le_of_not_lt hzk
    rw [cbmAltValue_eq_of_le prior N T ξ c_p c_u ht hξle (hξle.trans (Nat.le_add_left _ _)) _,
      sub_self, abs_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ hB) _

/-- For `x < ξ`, `t < T`, `0 < c_p`, and `0 ≤ c_u`, waiting eventually strictly beats preventive
replacement as `k → ∞`. -/
theorem eventually_not_cbmPreventiveOptimal_of_lt (prior : GammaPrior) (N T ξ : ℕ)
    {c_p c_u : ℝ} (hc_p : 0 < c_p) (hc_u : 0 ≤ c_u) {t x : ℕ} (ht : t < T) (hx : x < ξ) :
    ∀ᶠ k : ℕ in Filter.atTop,
      cbmContinueCost prior N T ξ c_p c_u t x k < cbmPreventiveCost prior N T ξ c_p c_u t k ∧
      ¬ CbmReplacementOptimal prior N T ξ c_p c_u t x k := by
  filter_upwards [(tendsto_order.1
    (tendsto_cbmContinue_sub_preventive_atTop prior N T ξ hc_p.le hc_u ht x)).2 c_p hc_p]
    with k hk
  have hlt : cbmContinueCost prior N T ξ c_p c_u t x k <
      cbmPreventiveCost prior N T ξ c_p c_u t k := by linarith
  refine ⟨hlt, fun hopt ↦ hlt.not_ge ?_⟩
  rwa [cbmReplacementOptimal_iff_of_lt prior N T ξ c_p c_u ht hx k] at hopt

/-- Eventual equality `cbmControlLimit = ξ` for all sufficiently large `k`. -/
theorem cbmControlLimit_eventually_eq (prior : GammaPrior) (N T ξ : ℕ)
    {c_p c_u : ℝ} (hc_p : 0 < c_p) (hc_u : 0 ≤ c_u) {t : ℕ} (ht : t < T) :
    ∀ᶠ k : ℕ in Filter.atTop, cbmControlLimit prior N T ξ c_p c_u t k = ξ := by
  have hall : ∀ᶠ k : ℕ in Filter.atTop, ∀ x ∈ Finset.range ξ,
      cbmContinueCost prior N T ξ c_p c_u t x k < cbmPreventiveCost prior N T ξ c_p c_u t k :=
    (Finset.eventually_all (Finset.range ξ)).mpr fun x hx ↦
      (eventually_not_cbmPreventiveOptimal_of_lt prior N T ξ hc_p hc_u ht
        (Finset.mem_range.1 hx)).mono fun _ h ↦ h.1
  filter_upwards [hall] with k hk
  refine le_antisymm (cbmControlLimit_le prior N T ξ c_p c_u t k) ?_
  rcases cbmControlLimit_mem prior N T ξ c_p c_u t k with heq | hprev
  · exact heq.ge
  · by_contra hlt
    exact (hk _ (Finset.mem_range.2 (not_le.mp hlt))).not_ge hprev

/-- **Proposition 3**: For every `t < T`, `0 < c_p`, and
`0 ≤ c_u`, the optimal control limit converges to `ξ` as `k → ∞`. -/
theorem tendsto_cbmControlLimit_atTop (prior : GammaPrior) (N T ξ : ℕ)
    {c_p c_u : ℝ} (hc_p : 0 < c_p) (hc_u : 0 ≤ c_u) {t : ℕ} (ht : t < T) :
    Filter.Tendsto (fun k : ℕ ↦ cbmControlLimit prior N T ξ c_p c_u t k)
      Filter.atTop (nhds ξ) :=
  tendsto_const_nhds.congr'
    ((cbmControlLimit_eventually_eq prior N T ξ hc_p hc_u ht).mono fun _ h ↦ h.symm)

/-- Non-monotonicity witness matching Figure 1: at `(1, 1, 2, 1/4, 1, 1, 2, 0)`,
the control limit drops from `2` at `k = 0` to `1` at `k = 1`, then returns to `2` for large
`k`. -/
theorem exists_nonmonotone_cbmControlLimit :
    ∃ (prior : GammaPrior) (N T ξ t k₀ k₁ k₂ : ℕ) (c_p c_u : ℝ),
      0 < ξ ∧ 0 < c_p ∧ c_p < c_u ∧ t < T ∧ k₀ < k₁ ∧ k₁ < k₂ ∧
        cbmControlLimit prior N T ξ c_p c_u t k₁ <
          cbmControlLimit prior N T ξ c_p c_u t k₀ ∧
        cbmControlLimit prior N T ξ c_p c_u t k₁ <
          cbmControlLimit prior N T ξ c_p c_u t k₂ := by
  let prior : GammaPrior := ⟨1, 2, one_pos, by norm_num⟩
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (cbmControlLimit_eventually_eq prior 1 1 2
    (c_p := 1 / 4) (c_u := 1) (by norm_num) zero_le_one Nat.zero_lt_one)
  let k₂ := max K 2
  have hk₂ : cbmControlLimit prior 1 1 2 (1 / 4) 1 0 k₂ = 2 := hK k₂ (le_max_left _ _)
  have hp : posteriorSuccessProb prior 1 0 = 2 / 3 := by
    rw [posteriorSuccessProb_def, posteriorBeta_zero]; norm_num [prior]
  have hdiff : ∀ k : ℕ, cbmContinueCost prior 1 1 2 (1 / 4) 1 0 1 k -
      (cbmPreventiveCost prior 1 1 2 (1 / 4) 1 0 k - (1 / 4 : ℝ)) =
      ((1 + (k : ℝ)) / 3) * (2 / 3 : ℝ) ^ (1 + k) := fun k ↦ by
    have h0 := cbmContinueCost_pred_horizon_eq prior 1 Nat.zero_lt_one 2 (1 / 4) 1 0 k
    have h1 := cbmContinueCost_pred_horizon_eq prior 1 Nat.zero_lt_one 2 (1 / 4) 1 1 k
    rw [cbmContinueCost_zero, Nat.sub_zero] at h0
    simp only [Nat.sub_self, show (2 - 1 : ℕ) = 1 from rfl, one_mul] at h0 h1
    let μ := posteriorPredictiveMeasure prior 1 0 k
    have hadd : μ.real (Set.Ici 1) = μ.real {1} + μ.real (Set.Ici 2) :=
      (show Set.Ici 1 = {1} ∪ Set.Ici 2 by ext z; simp; omega) ▸
        measureReal_union (Set.disjoint_singleton_left.mpr (by simp)) MeasurableSet.of_discrete
    rw [h0, h1]; change μ.real (Set.Ici 1) - μ.real (Set.Ici 2) = _
    rw [hadd, add_sub_cancel_right, show μ = posteriorPredictiveMeasure prior 1 0 k from rfl,
      posteriorPredictiveMeasure_def, hp,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton
        (posteriorAlpha_pos prior k).le (by norm_num) (by norm_num) 1,
      TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (posteriorAlpha_pos prior k).le 1,
      Ring.multichoose_one_right]
    simp only [pow_one, posteriorAlpha_def, prior]
    rw [show (2 / 3 : ℝ).rpow (1 + (k : ℝ)) = (2 / 3 : ℝ) ^ (1 + k) by
      rw [← Real.rpow_natCast (2 / 3 : ℝ) (1 + k)]; push_cast; rfl]
    ring
  have hk₀ : cbmControlLimit prior 1 1 2 (1 / 4) 1 0 0 = 2 := by
    refine le_antisymm (cbmControlLimit_le prior 1 1 2 (1 / 4) 1 0 0) ?_
    have hd0 := hdiff 0; norm_num at hd0
    rcases cbmControlLimit_mem prior 1 1 2 (1 / 4) 1 0 0 with heq | hle
    · exact heq.ge
    · by_contra hlt
      have hpos := cbmControlLimit_pos prior 1 1 (by norm_num : 0 < 2)
        (by norm_num : (0 : ℝ) < 1 / 4) 1 0 0
      rw [show cbmControlLimit prior 1 1 2 (1 / 4) 1 0 0 = 1 by omega] at hle; linarith
  have hk₁ : cbmControlLimit prior 1 1 2 (1 / 4) 1 0 1 = 1 := by
    have hpos := cbmControlLimit_pos prior 1 1 (by norm_num : 0 < 2)
      (by norm_num : (0 : ℝ) < 1 / 4) 1 0 1
    have hd1 := hdiff 1; norm_num at hd1
    have hle : cbmControlLimit prior 1 1 2 (1 / 4) 1 0 1 ≤ 1 := Nat.sInf_le (Or.inr (by linarith))
    omega
  refine ⟨prior, 1, 1, 2, 0, 0, 1, k₂, 1 / 4, 1, by norm_num, by norm_num, by norm_num,
    Nat.zero_lt_one, Nat.zero_lt_one, by omega, ?_, ?_⟩
  · rw [hk₀, hk₁]; exact Nat.one_lt_two
  · rw [hk₁, hk₂]; exact Nat.one_lt_two

/-! ### Section 5: Relative Cost Savings from Pooled Learning -/

/-- Percentage relative cost savings `% Δ = 100 * (1 - Ṽ^N_0(0, 0) / Ṽ^1_0(0, 0))` from
pooling across `N` symmetric systems versus `1` system alone. -/
def poolingRelativeSavings (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ) : ℝ :=
  100 * (1 - cbmAltValue prior N T ξ c_p c_u 0 0 0 / cbmAltValue prior 1 T ξ c_p c_u 0 0 0)

/-- Definitional equation for `poolingRelativeSavings`. -/
theorem poolingRelativeSavings_def (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ) :
    poolingRelativeSavings prior N T ξ c_p c_u =
      100 * (1 - cbmAltValue prior N T ξ c_p c_u 0 0 0 /
        cbmAltValue prior 1 T ξ c_p c_u 0 0 0) := rfl

/-- For `N` symmetric systems, `V^N_0(0, 0) = N * Ṽ^N_0(0, 0)`. -/
theorem cbmValue_zero_zero_const_eq (prior : GammaPrior) (N T ξ : ℕ) (c_p c_u : ℝ) :
    cbmValue prior N T (fun _ ↦ ξ) (fun _ ↦ c_p) (fun _ ↦ c_u) 0 0 0 =
      (N : ℝ) * cbmAltValue prior N T ξ c_p c_u 0 0 0 := by
  rw [cbmValue_eq_sum_cbmAltValue prior N T _ _ _ (Nat.zero_le T) 0 0]; simp

private lemma prod_posteriorPredictive_real_singleton_pos
    (prior : GammaPrior) (N t k m : ℕ) :
    0 < ((posteriorPredictiveMeasure prior N t k).prod
      (complementPosteriorPredictiveMeasure prior N t k)).real {(m, 0)} := by
  rw [show ({(m, 0)} : Set (ℕ × ℕ)) = {m} ×ˢ {0} by ext ⟨a, b⟩; simp, measureReal_def,
    Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  refine mul_pos ?_ ?_
  · rw [posteriorPredictiveMeasure_def,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton (posteriorAlpha_pos prior k).le
        (posteriorSuccessProb_pos prior N t) (posteriorSuccessProb_le_one prior N t) m,
      TauCeti.Probability.negativeBinomialWeightReal_pos_iff (posteriorAlpha_pos prior k).le
        (posteriorSuccessProb_pos prior N t) (posteriorSuccessProb_le_one prior N t) m]
    exact Or.inr ⟨posteriorAlpha_pos prior k, posteriorSuccessProb_lt_one prior N t⟩
  · rw [complementPosteriorPredictiveMeasure_def,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton_zero
        (mul_nonneg (Nat.cast_nonneg _) (posteriorAlpha_pos prior k).le)
        (posteriorSuccessProb_pos prior N t) (posteriorSuccessProb_le_one prior N t)]
    exact Real.rpow_pos_of_pos (posteriorSuccessProb_pos prior N t) _

private lemma integral_pos_of_nonneg_of_singleton_pos
    (μ : Measure (ℕ × ℕ)) {f : ℕ × ℕ → ℝ}
    (hf_int : Integrable f μ) (hf_nn : ∀ p, 0 ≤ f p)
    {p₀ : ℕ × ℕ} (hμ₀ : 0 < μ.real {p₀}) (hf₀ : 0 < f p₀) : 0 < ∫ p, f p ∂μ := by
  have hind : μ.real {p₀} * f p₀ = ∫ p, ({p₀} : Set (ℕ × ℕ)).indicator f p ∂μ := by
    rw [integral_indicator MeasurableSet.of_discrete, Measure.restrict_singleton,
      integral_smul_measure, integral_dirac, smul_eq_mul, ← measureReal_def]
  refine lt_of_lt_of_le (mul_pos hμ₀ hf₀) (hind ▸ integral_mono
    (hf_int.indicator MeasurableSet.of_discrete) hf_int fun p ↦ ?_)
  by_cases hp : p = p₀ <;> simp [Set.indicator_of_notMem, hp, hf_nn p]

/-- Strict positivity of `\tilde{V}^{N, i}_t(x, k) > 0` for `t < T` when `0 < c_p, c_u`. -/
theorem cbmAltValue_pos (prior : GammaPrior) (N T ξ : ℕ) {c_p c_u : ℝ}
    (hc_p : 0 < c_p) (hc_u : 0 < c_u) {t : ℕ} (ht : t < T) (x k : ℕ) :
    0 < cbmAltValue prior N T ξ c_p c_u t x k := by
  have hpos_of_cont : ∀ {t' : ℕ} (ht' : t' < T) (x' k' : ℕ),
      0 < cbmContinueCost prior N T ξ c_p c_u t' x' k' →
        0 < cbmAltValue prior N T ξ c_p c_u t' x' k' := fun {t'} ht' x' k' hcont ↦ by
    rw [cbmAltValue_eq_piecewise prior N T ξ c_p c_u ht' x' k']
    split_ifs with hx
    · exact lt_min (add_pos_of_pos_of_nonneg hc_p (integral_nonneg fun zk ↦
        cbmAltValue_nonneg prior N T ξ hc_p.le hc_u.le (t' + 1) _ _))
        (by simpa [cbmContinueCost_def] using hcont)
    · exact add_pos_of_pos_of_nonneg hc_u (integral_nonneg fun zk ↦
        cbmAltValue_nonneg prior N T ξ hc_p.le hc_u.le (t' + 1) _ _)
  obtain ⟨rem, hrem⟩ : ∃ rem : ℕ, T - (t + 1) = rem := ⟨T - (t + 1), rfl⟩
  induction rem generalizing t x k with
  | zero =>
    have ht1 : t + 1 = T := by omega
    refine hpos_of_cont ht x k (integral_pos_of_nonneg_of_singleton_pos _
      (integrable_cbmAltValue prior N T ξ c_p c_u (t + 1) t x k k)
      (fun zk ↦ cbmAltValue_nonneg prior N T ξ hc_p.le hc_u.le (t + 1) _ _)
      (prod_posteriorPredictive_real_singleton_pos prior N t k ξ) ?_)
    rw [ht1, cbmAltValue_self, cbmUnitTerminalCost_of_le c_u (Nat.le_add_left ξ x)]; exact hc_u
  | succ r ih =>
    exact hpos_of_cont ht x k (integral_pos_of_nonneg_of_singleton_pos _
      (integrable_cbmAltValue prior N T ξ c_p c_u (t + 1) t x k k)
      (fun zk ↦ cbmAltValue_nonneg prior N T ξ hc_p.le hc_u.le (t + 1) _ _)
      (prod_posteriorPredictive_real_singleton_pos prior N t k 0)
      (ih (by omega) (x + 0) (k + 0 + 0) (by omega)))

/-- With `N = 1` system (no pooling), `% Δ = 0` whenever `0 < T` and `0 < c_p, c_u`. -/
theorem poolingRelativeSavings_one (prior : GammaPrior) {T : ℕ} (hT : 0 < T) (ξ : ℕ)
    {c_p c_u : ℝ} (hc_p : 0 < c_p) (hc_u : 0 < c_u) :
    poolingRelativeSavings prior 1 T ξ c_p c_u = 0 := by
  have hpos := cbmAltValue_pos prior 1 T ξ hc_p hc_u hT 0 0
  rw [poolingRelativeSavings_def, div_self hpos.ne', sub_self, mul_zero]

/-- Under `0 < T` and `0 < c_p, c_u`, the relative percentage savings is strictly below `100`. -/
theorem poolingRelativeSavings_lt_100 (prior : GammaPrior) (N : ℕ) {T : ℕ} (hT : 0 < T) (ξ : ℕ)
    {c_p c_u : ℝ} (hc_p : 0 < c_p) (hc_u : 0 < c_u) :
    poolingRelativeSavings prior N T ξ c_p c_u < 100 := by
  have hN := cbmAltValue_pos prior N T ξ hc_p hc_u hT 0 0
  have h1 := cbmAltValue_pos prior 1 T ξ hc_p hc_u hT 0 0
  have hratio : 0 < cbmAltValue prior N T ξ c_p c_u 0 0 0 /
      cbmAltValue prior 1 T ξ c_p c_u 0 0 0 := div_pos hN h1
  rw [poolingRelativeSavings_def]; linarith

end Papers.arxiv_2308_12670

end
