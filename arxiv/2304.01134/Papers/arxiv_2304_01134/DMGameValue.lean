module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shutian Liu, Quanyan Zhu, "On the Impact of
   Gaslighting on Partially Observed Stochastic Control", arXiv:2304.01134,
   https://arxiv.org/abs/2304.01134. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01134.PolicyRollouts

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# DM Dynamic Programming Value Functions for the Gaslighting Game

This module formalizes the backward dynamic programming value recursions `V` for the decision
maker in the gaslighted control game under open-loop stage sequences (`dmContinuationV`),
information-state feedback policies (`dmFeedbackV`), and causal observation-feedback policies
(`dmCausalV`), together with $L^1$-Lipschitz regularity, continuity in the stage control `u_k`,
and exact recovery of `gaslightDMCost` at `k = 0`.

## Main declarations

* `Papers.arxiv_2304_01134.dmContinuationV`,
  `Papers.arxiv_2304_01134.dmFeedbackV`,
  `Papers.arxiv_2304_01134.dmCausalV`:
  DM dynamic programming value functions (`\eqref{eq:DP eq DM}`).
* `Papers.arxiv_2304_01134.dmCausalV_lipschitz_sigma`,
  `Papers.arxiv_2304_01134.dmContinuationV_lipschitz_sigma`,
  `Papers.arxiv_2304_01134.dmContinuationV_abs_le`:
  global $L^1(\mathbb{R}^n)$-Lipschitz bounds and growth bounds for `dmCausalV` and
  `dmContinuationV`.
* `Papers.arxiv_2304_01134.dmContinuationV_continuous_u`:
  continuity of $u \mapsto V(\sigma_k, \phi^\circ_k, u, k)$ with respect to the stage-`k` control.
* `Papers.arxiv_2304_01134.dmCausalV_zero_eq_gaslightDMCost`,
  `Papers.arxiv_2304_01134.dmContinuationV_zero_eq_gaslightDMCost`,
  `Papers.arxiv_2304_01134.dmFeedbackV_zero_eq_gaslightDMCost`:
  exact recovery of `gaslightDMCost` at `k = 0`.

## Source correspondence

* Section IV-B in `gaslighting.tex`, equation
  `\eqref{eq:DP eq DM}`.

## Formalization Notes

None for this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace Papers.arxiv_2304_01134

noncomputable section

/-! ### Value functions `dmContinuationV`, `dmFeedbackV`, and `dmCausalV` -/

/-- Backward dynamic programming value function `V(\sigma_k, \phi^\circ_k, u^\circ_k, k)` for
the gaslighted DM problem under stage-action sequence `uo`. -/
def dmContinuationV {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (uo : Fin K → EuclideanSpace ℝ (Fin m)) (k : ℕ)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  if hk : k < K then
    ∫ y, sys.φ y * dmContinuationV sys φo uo (k + 1)
      (gaslightUpdate sys (φo ⟨k, hk⟩) (uo ⟨k, hk⟩) y σ)
  else
    ∫ z, σ z * Real.exp (sys.μ * sys.Φ z)
termination_by K - k

lemma dmContinuationV_of_ge {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (uo : Fin K → EuclideanSpace ℝ (Fin m)) {k : ℕ} (hk : K ≤ k)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    dmContinuationV sys φo uo k σ = ∫ z, σ z * Real.exp (sys.μ * sys.Φ z) := by
  rw [dmContinuationV]; split_ifs with h
  · exact absurd h (not_lt.mpr hk)
  · rfl

@[simp]
lemma dmContinuationV_K {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (uo : Fin K → EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    dmContinuationV sys φo uo K σ = ∫ z, σ z * Real.exp (sys.μ * sys.Φ z) :=
  dmContinuationV_of_ge sys φo uo le_rfl σ

lemma dmContinuationV_step {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (uo : Fin K → EuclideanSpace ℝ (Fin m)) {k : ℕ} (hk : k < K)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    dmContinuationV sys φo uo k σ =
      ∫ y, sys.φ y * dmContinuationV sys φo uo (k + 1)
        (gaslightUpdate sys (φo ⟨k, hk⟩) (uo ⟨k, hk⟩) y σ) := by
  rw [dmContinuationV]; split_ifs; rfl

lemma dmContinuationV_congr_ge {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    {uo₁ uo₂ : Fin K → EuclideanSpace ℝ (Fin m)} :
    ∀ (d k : ℕ), K - k ≤ d → (∀ j : Fin K, k ≤ j.1 → uo₁ j = uo₂ j) →
      ∀ σ, dmContinuationV sys φo uo₁ k σ = dmContinuationV sys φo uo₂ k σ
  | 0, k, hd, _, σ => by
    have hk : K ≤ k := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hd)
    rw [dmContinuationV_of_ge sys φo uo₁ hk, dmContinuationV_of_ge sys φo uo₂ hk]
  | d + 1, k, hd, h, σ => by
    by_cases hk : k < K
    · rw [dmContinuationV_step sys φo uo₁ hk, dmContinuationV_step sys φo uo₂ hk]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
      rw [h ⟨k, hk⟩ le_rfl, dmContinuationV_congr_ge sys φo d (k + 1) (by omega)
        (fun j hj ↦ h j (Nat.le_of_succ_le hj))]
    · rw [dmContinuationV_of_ge sys φo uo₁ (not_lt.mp hk),
        dmContinuationV_of_ge sys φo uo₂ (not_lt.mp hk)]

lemma dmContinuationV_update_step {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (uo : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K)
    (u : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    dmContinuationV sys φo (Function.update uo k u) k.1 σ =
      ∫ y, sys.φ y * dmContinuationV sys φo uo (k.1 + 1)
        (gaslightUpdate sys (φo k) u y σ) := by
  rw [dmContinuationV_step sys φo (Function.update uo k u) k.2]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  have hup : Function.update uo k u ⟨k.1, k.2⟩ = u := by simp
  rw [hup, dmContinuationV_congr_ge sys φo (K - (k.1 + 1)) (k.1 + 1) le_rfl fun j hj ↦
    Function.update_of_ne (fun heq : j = k ↦ by subst heq; omega) u uo]

/-- Backward dynamic programming value function for the gaslighted DM problem under an
information-state feedback policy `π`. -/
def dmFeedbackV {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (π : InfoStatePolicy n m K) (k : ℕ) (σ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  if hk : k < K then
    ∫ y, sys.φ y * dmFeedbackV sys φo π (k + 1)
      (gaslightUpdate sys (φo ⟨k, hk⟩) (π ⟨k, hk⟩ σ) y σ)
  else
    ∫ z, σ z * Real.exp (sys.μ * sys.Φ z)
termination_by K - k

lemma dmFeedbackV_of_ge {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (π : InfoStatePolicy n m K) {k : ℕ} (hk : K ≤ k) (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    dmFeedbackV sys φo π k σ = ∫ z, σ z * Real.exp (sys.μ * sys.Φ z) := by
  rw [dmFeedbackV]; split_ifs with h
  · exact absurd h (not_lt.mpr hk)
  · rfl

@[simp]
lemma dmFeedbackV_K {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (π : InfoStatePolicy n m K) (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    dmFeedbackV sys φo π K σ = ∫ z, σ z * Real.exp (sys.μ * sys.Φ z) :=
  dmFeedbackV_of_ge sys φo π le_rfl σ

lemma dmFeedbackV_step {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (π : InfoStatePolicy n m K) {k : ℕ} (hk : k < K) (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    dmFeedbackV sys φo π k σ =
      ∫ y, sys.φ y * dmFeedbackV sys φo π (k + 1)
        (gaslightUpdate sys (φo ⟨k, hk⟩) (π ⟨k, hk⟩ σ) y σ) := by
  rw [dmFeedbackV]; split_ifs; rfl

lemma dmFeedbackV_openLoop {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (uo : Fin K → EuclideanSpace ℝ (Fin m)) :
    ∀ (d k : ℕ), K - k ≤ d → ∀ σ,
      dmFeedbackV sys φo (openLoopInfoPolicy uo) k σ = dmContinuationV sys φo uo k σ
  | 0, k, hd, σ => by
    have hk : K ≤ k := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hd)
    rw [dmFeedbackV_of_ge sys φo _ hk, dmContinuationV_of_ge sys φo _ hk]
  | d + 1, k, hd, σ => by
    by_cases hk : k < K
    · rw [dmFeedbackV_step sys φo _ hk, dmContinuationV_step sys φo _ hk]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
      rw [openLoopInfoPolicy_apply, dmFeedbackV_openLoop sys φo uo d (k + 1) (by omega)]
    · rw [dmFeedbackV_of_ge sys φo _ (not_lt.mp hk), dmContinuationV_of_ge sys φo _ (not_lt.mp hk)]

/-- Backward dynamic programming value function for the gaslighted DM problem under an
arbitrary causal control `u : CausalControl m K`. -/
def dmCausalV {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) (k : ℕ) (hist : Fin k → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  if hk : k < K then
    ∫ y, sys.φ y * dmCausalV sys φo u (k + 1) (Fin.snoc hist y)
      (gaslightUpdate sys (φo ⟨k, hk⟩) (u ⟨k, hk⟩ hist) y σ)
  else
    ∫ z, σ z * Real.exp (sys.μ * sys.Φ z)
termination_by K - k

lemma dmCausalV_of_ge {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) {k : ℕ} (hk : K ≤ k) (hist : Fin k → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    dmCausalV sys φo u k hist σ = ∫ z, σ z * Real.exp (sys.μ * sys.Φ z) := by
  rw [dmCausalV]; split_ifs with h
  · exact absurd h (not_lt.mpr hk)
  · rfl

@[simp]
lemma dmCausalV_K {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) (hist : Fin K → ℝ) (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    dmCausalV sys φo u K hist σ = ∫ z, σ z * Real.exp (sys.μ * sys.Φ z) :=
  dmCausalV_of_ge sys φo u le_rfl hist σ

lemma dmCausalV_step {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) {k : ℕ} (hk : k < K) (hist : Fin k → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    dmCausalV sys φo u k hist σ =
      ∫ y, sys.φ y * dmCausalV sys φo u (k + 1) (Fin.snoc hist y)
        (gaslightUpdate sys (φo ⟨k, hk⟩) (u ⟨k, hk⟩ hist) y σ) := by
  rw [dmCausalV]; split_ifs; rfl

lemma dmCausalV_openLoop {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (uo : Fin K → EuclideanSpace ℝ (Fin m)) :
    ∀ (d k : ℕ), K - k ≤ d → ∀ hist σ,
      dmCausalV sys φo (openLoopControl uo) k hist σ = dmContinuationV sys φo uo k σ
  | 0, k, hd, hist, σ => by
    have hk : K ≤ k := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hd)
    rw [dmCausalV_of_ge sys φo _ hk, dmContinuationV_of_ge sys φo _ hk]
  | d + 1, k, hd, hist, σ => by
    by_cases hk : k < K
    · rw [dmCausalV_step sys φo _ hk, dmContinuationV_step sys φo _ hk]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
      rw [openLoopControl_apply, dmCausalV_openLoop sys φo uo d (k + 1) (by omega)]
    · rw [dmCausalV_of_ge sys φo _ (not_lt.mp hk), dmContinuationV_of_ge sys φo _ (not_lt.mp hk)]

private lemma dmCausalV_zero {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) :
    ∀ (d k : ℕ), K - k ≤ d → ∀ hist, dmCausalV sys φo u k hist (fun _ ↦ 0) = 0
  | 0, k, hd, hist => by
    rw [dmCausalV_of_ge sys φo u (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hd))]; simp
  | d + 1, k, hd, hist => by
    by_cases hk : k < K
    · rw [dmCausalV_step sys φo u hk]
      have hz : ∀ y, gaslightUpdate sys (φo ⟨k, hk⟩) (u ⟨k, hk⟩ hist) y (fun _ ↦ 0) =
          fun _ ↦ 0 := fun y ↦ by ext z; simp [gaslightUpdate_def]
      simp [hz, dmCausalV_zero sys φo u d (k + 1) (by omega)]
    · exact dmCausalV_zero sys φo u 0 k (by simp [not_lt.mp hk]) hist

private lemma measurable_dmCausalV_comp {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (u : CausalControl m K) (hsys : IsControlSystem sys)
    (hφo_nn : ∀ j v, 0 ≤ φo j v) (hφo_meas : ∀ j, Measurable (φo j))
    (hu : ∀ k, Measurable (u k)) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) :
    ∀ (d k : ℕ), K - k ≤ d →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (hω : Ω → Fin k → ℝ)
        (σ : Ω → EuclideanSpace ℝ (Fin n) → ℝ),
        Measurable hω → Measurable (fun p : Ω × EuclideanSpace ℝ (Fin n) ↦ σ p.1 p.2) →
        (∀ ω, Integrable (σ ω) volume) →
        Measurable (fun ω ↦ dmCausalV sys φo u k (hω ω) (σ ω))
  | 0, k, hd, Ω, _, hω, σ, _, hσ_m, _ => by
    simp_rw [dmCausalV_of_ge sys φo u (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hd))]
    exact (hσ_m.mul ((measurable_const.mul hsys.2.2.2.2.2.2.2.2).exp.comp measurable_snd))
      |>.stronglyMeasurable.integral_prod_right'.measurable
  | d + 1, k, hd, Ω, _, hω, σ, hh_m, hσ_m, hσ_i => by
    by_cases hk : k < K
    · simp_rw [dmCausalV_step sys φo u hk]
      have h_ih := measurable_dmCausalV_comp sys φo u hsys hφo_nn hφo_meas hu hφHat hl d (k + 1)
        (by omega) (fun p : Ω × ℝ ↦ (Fin.snoc (α := fun _ ↦ ℝ) (hω p.1) p.2 : Fin (k + 1) → ℝ))
        (fun p : Ω × ℝ ↦ gaslightUpdate sys (φo ⟨k, hk⟩) (u ⟨k, hk⟩ (hω p.1)) p.2 (σ p.1))
        (measurable_snoc_comp (hh_m.comp measurable_fst) measurable_snd)
        (measurable_gaslightUpdate_comp sys hsys (hφo_meas ⟨k, hk⟩)
          ((hu ⟨k, hk⟩).comp (hh_m.comp measurable_fst)) measurable_snd
          (σ := fun p : Ω × ℝ ↦ σ p.1) (hσ_m.comp (measurable_fst.prodMap measurable_id)))
        fun p ↦ (gaslightUpdate_integrable sys hsys (hφo_nn ⟨k, hk⟩) hφHat hl _ _
          (hσ_m.comp (measurable_const.prodMk measurable_id)) (hσ_i p.1)).1
      exact ((hsys.2.2.2.1.measurable.comp measurable_snd).mul
        h_ih).stronglyMeasurable.integral_prod_right'.measurable
    · exact measurable_dmCausalV_comp sys φo u hsys hφo_nn hφo_meas hu hφHat hl 0 k
        (le_of_eq (Nat.sub_eq_zero_of_le (not_lt.mp hk))) hω σ hh_m hσ_m hσ_i

/-! ### Regularity: $L^1$ Lipschitz continuity and stage-control continuity of `V` -/

private lemma integrable_fun_zero {n : ℕ} :
    Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) volume :=
  integrable_zero _ _ _

private lemma dmCausalV_lipschitz_aux {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (u : CausalControl m K) (hsys : IsControlSystem sys)
    (hφo_nn : ∀ j v, 0 ≤ φo j v) (hφo_meas : ∀ j, Measurable (φo j))
    (hu : ∀ k, Measurable (u k)) {φHat l eΦ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    {g : Fin K → ℝ → ℝ} {C : Fin K → ℝ} (hg_nn : ∀ j y, 0 ≤ g j y)
    (hg_int : ∀ j, Integrable (g j) volume) (hC_nn : ∀ j, 0 ≤ C j)
    (h_maj : ∀ j y, sys.φ y * (φo j y)⁻¹ ≤ g j y + C j) :
    let B : ℝ := 1 + ∑ j : Fin K, (φHat * (∫ y, g j y) + C j) * l
    ∀ (d k : ℕ), K - k ≤ d →
      ∀ (hist : Fin k → ℝ) {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ},
        Measurable σ₁ → Integrable σ₁ volume → Measurable σ₂ → Integrable σ₂ volume →
        |dmCausalV sys φo u k hist σ₁ - dmCausalV sys φo u k hist σ₂| ≤
          B ^ (K - k) * eΦ * infoStateDist σ₁ σ₂ := by
  intro B d
  induction d with
  | zero =>
    intro k hd hist σ₁ σ₂ _ h₁ _ h₂
    have hk : K ≤ k := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hd)
    have hint_Φ : ∀ {σ}, Integrable σ volume →
        Integrable (fun z ↦ σ z * Real.exp (sys.μ * sys.Φ z)) volume := fun hσ_i ↦ by
      simpa [mul_comm] using hσ_i.bdd_mul
        (hsys.2.2.2.2.2.2.2.2.const_mul sys.μ |>.exp.aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using heΦ z)
    rw [dmCausalV_of_ge sys φo u hk, dmCausalV_of_ge sys φo u hk,
      Nat.sub_eq_zero_of_le hk, pow_zero, one_mul, ← integral_sub (hint_Φ h₁) (hint_Φ h₂)]
    calc
      |∫ z, (σ₁ z * Real.exp (sys.μ * sys.Φ z) - σ₂ z * Real.exp (sys.μ * sys.Φ z))|
        ≤ ∫ z, |σ₁ z * Real.exp (sys.μ * sys.Φ z) - σ₂ z * Real.exp (sys.μ * sys.Φ z)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, eΦ * |σ₁ z - σ₂ z| := integral_mono ((hint_Φ h₁).sub (hint_Φ h₂)).abs
          ((h₁.sub h₂).abs.const_mul eΦ) fun z ↦ by
            rw [← sub_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le, mul_comm]
            exact mul_le_mul_of_nonneg_right (heΦ z) (abs_nonneg _)
      _ = eΦ * infoStateDist σ₁ σ₂ := by rw [integral_const_mul, infoStateDist_def]
  | succ d ih_d =>
    intro k hd hist σ₁ σ₂ h₁m h₁i h₂m h₂i
    by_cases hk : k < K
    · have ih := ih_d (k + 1) (by omega)
      have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
      have heΦ_nn : 0 ≤ eΦ := le_trans (Real.exp_pos _).le (heΦ 0)
      have hφHat_nn : 0 ≤ φHat := le_trans (hsys.2.2.2.1.nonneg 0) (hφHat 0)
      have hterm_nn : ∀ j : Fin K, 0 ≤ (φHat * (∫ y, g j y) + C j) * l := fun j ↦
        mul_nonneg (add_nonneg (mul_nonneg hφHat_nn (integral_nonneg (hg_nn j))) (hC_nn j)) hl_nn
      have hB_ge : (φHat * (∫ y, g ⟨k, hk⟩ y) + C ⟨k, hk⟩) * l ≤ B := by
        have := Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ (⟨k, hk⟩ : Fin K))
        linarith
      have hB_nn : 0 ≤ B := le_trans (hterm_nn ⟨k, hk⟩) hB_ge
      have hpow_le : B ^ (K - (k + 1)) * eΦ * (φHat * (∫ y, g ⟨k, hk⟩ y) + C ⟨k, hk⟩) * l ≤
          B ^ (K - k) * eΦ := by
        rw [show K - k = K - (k + 1) + 1 by omega, pow_succ']
        nlinarith [mul_le_mul_of_nonneg_left hB_ge
          (mul_nonneg (pow_nonneg hB_nn (K - (k + 1))) heΦ_nn)]
      have hm_eval : ∀ {σ : EuclideanSpace ℝ (Fin n) → ℝ},
          Measurable σ → Integrable σ volume →
          Measurable (fun y : ℝ ↦ dmCausalV sys φo u (k + 1) (Fin.snoc hist y)
            (gaslightUpdate sys (φo ⟨k, hk⟩) (u ⟨k, hk⟩ hist) y σ)) := fun {σ} hσ_m hσ_i ↦
        measurable_dmCausalV_comp sys φo u hsys hφo_nn hφo_meas hu hφHat hl
          (K - (k + 1)) (k + 1) le_rfl (fun y ↦ Fin.snoc hist y)
          (fun y ↦ gaslightUpdate sys (φo ⟨k, hk⟩) (u ⟨k, hk⟩ hist) y σ)
          (measurable_snoc_comp (measurable_const : Measurable fun _ : ℝ ↦ hist) measurable_id)
          (measurable_gaslightUpdate_comp sys hsys (hφo_meas ⟨k, hk⟩)
            (measurable_const : Measurable fun _ : ℝ ↦ u ⟨k, hk⟩ hist) measurable_id
            (σ := fun _ ↦ σ) (hσ_m.comp measurable_snd))
          fun y ↦ (gaslightUpdate_integrable sys hsys (hφo_nn ⟨k, hk⟩) hφHat hl _ y hσ_m hσ_i).1
      have hstep_i : ∀ {σ : EuclideanSpace ℝ (Fin n) → ℝ},
          Measurable σ → Integrable σ volume →
          Integrable (fun y ↦ sys.φ y * dmCausalV sys φo u (k + 1) (Fin.snoc hist y)
            (gaslightUpdate sys (φo ⟨k, hk⟩) (u ⟨k, hk⟩ hist) y σ)) volume :=
        fun {σ} hσ_m hσ_i ↦
        (integrable_phi_mul_of_bound sys hsys (hφo_nn ⟨k, hk⟩) (hg_nn ⟨k, hk⟩) (hg_int ⟨k, hk⟩)
          (hC_nn ⟨k, hk⟩) (mul_nonneg (pow_nonneg hB_nn (K - (k + 1))) heΦ_nn)
          (h_maj ⟨k, hk⟩) hφHat hl (u ⟨k, hk⟩ hist) hσ_m hσ_i (σ₂ := fun _ ↦ (0 : ℝ))
          measurable_const integrable_fun_zero (hm_eval hσ_m hσ_i) fun y ↦ by
            have hu_i := gaslightUpdate_integrable sys hsys (hφo_nn ⟨k, hk⟩) hφHat hl
              (u ⟨k, hk⟩ hist) y hσ_m hσ_i
            have hz : gaslightUpdate sys (φo ⟨k, hk⟩) (u ⟨k, hk⟩ hist) y (fun _ ↦ 0) =
                fun _ ↦ 0 := by ext z; simp [gaslightUpdate_def]
            have h0 := ih (Fin.snoc hist y) hu_i.2 hu_i.1
              (σ₂ := fun _ ↦ 0) measurable_const integrable_fun_zero
            rw [hz]
            rw [dmCausalV_zero sys φo u (K - (k + 1)) (k + 1) le_rfl, sub_zero] at h0
            exact h0).1
      rw [dmCausalV_step sys φo u hk, dmCausalV_step sys φo u hk,
        ← integral_sub (hstep_i h₁m h₁i) (hstep_i h₂m h₂i)]
      simp_rw [← mul_sub]
      have h := (integrable_phi_mul_of_bound sys hsys (hφo_nn ⟨k, hk⟩) (hg_nn ⟨k, hk⟩)
        (hg_int ⟨k, hk⟩) (hC_nn ⟨k, hk⟩) (mul_nonneg (pow_nonneg hB_nn (K - (k + 1))) heΦ_nn)
        (h_maj ⟨k, hk⟩) hφHat hl (u ⟨k, hk⟩ hist) h₁m h₁i h₂m h₂i
        ((hm_eval h₁m h₁i).sub (hm_eval h₂m h₂i)) fun y ↦ by
          have hu1 := gaslightUpdate_integrable sys hsys (hφo_nn ⟨k, hk⟩) hφHat hl
            (u ⟨k, hk⟩ hist) y h₁m h₁i
          have hu2 := gaslightUpdate_integrable sys hsys (hφo_nn ⟨k, hk⟩) hφHat hl
            (u ⟨k, hk⟩ hist) y h₂m h₂i
          exact ih (Fin.snoc hist y) hu1.2 hu1.1 hu2.2 hu2.1).2
      exact h.trans (mul_le_mul_of_nonneg_right hpow_le (infoStateDist_nonneg σ₁ σ₂))
    · exact ih_d k (le_trans (by simp [not_lt.mp hk]) (Nat.zero_le d)) hist h₁m h₁i h₂m h₂i

/-- Global $L^1(\mathbb{R}^n)$ Lipschitz bound for `dmCausalV sys φo u k hist` under an
integrable majorant of `φ * (φo j)⁻¹`. -/
theorem dmCausalV_lipschitz_sigma {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (u : CausalControl m K) (hsys : IsControlSystem sys)
    (hφo_nn : ∀ j v, 0 ≤ φo j v) (hφo_meas : ∀ j, Measurable (φo j))
    (hu : ∀ k, Measurable (u k)) {φHat l eΦ : ℝ}
    (hφHat : ∀ v, sys.φ v ≤ φHat) (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    {g : Fin K → ℝ → ℝ} {C : Fin K → ℝ} (hg_nn : ∀ j y, 0 ≤ g j y)
    (hg_int : ∀ j, Integrable (g j) volume) (hC_nn : ∀ j, 0 ≤ C j)
    (h_maj : ∀ j y, sys.φ y * (φo j y)⁻¹ ≤ g j y + C j)
    (k : ℕ) (hist : Fin k → ℝ) {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ₁_meas : Measurable σ₁) (hσ₁_int : Integrable σ₁ volume)
    (hσ₂_meas : Measurable σ₂) (hσ₂_int : Integrable σ₂ volume) :
    |dmCausalV sys φo u k hist σ₁ - dmCausalV sys φo u k hist σ₂| ≤
      (1 + ∑ j : Fin K, (φHat * (∫ y, g j y) + C j) * l) ^ (K - k) * eΦ *
        infoStateDist σ₁ σ₂ :=
  dmCausalV_lipschitz_aux sys φo u hsys hφo_nn hφo_meas hu hφHat hl heΦ
    hg_nn hg_int hC_nn h_maj (K - k) k le_rfl hist hσ₁_meas hσ₁_int hσ₂_meas hσ₂_int

/-- Global $L^1(\mathbb{R}^n)$ Lipschitz bound for `dmContinuationV sys φo uo k` under an
integrable majorant of `φ * (φo j)⁻¹`. -/
theorem dmContinuationV_lipschitz_sigma {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (uo : Fin K → EuclideanSpace ℝ (Fin m))
    (hsys : IsControlSystem sys) (hφo_nn : ∀ j v, 0 ≤ φo j v)
    (hφo_meas : ∀ j, Measurable (φo j)) {φHat l eΦ : ℝ}
    (hφHat : ∀ v, sys.φ v ≤ φHat) (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    {g : Fin K → ℝ → ℝ} {C : Fin K → ℝ} (hg_nn : ∀ j y, 0 ≤ g j y)
    (hg_int : ∀ j, Integrable (g j) volume) (hC_nn : ∀ j, 0 ≤ C j)
    (h_maj : ∀ j y, sys.φ y * (φo j y)⁻¹ ≤ g j y + C j)
    (k : ℕ) {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ₁_meas : Measurable σ₁) (hσ₁_int : Integrable σ₁ volume)
    (hσ₂_meas : Measurable σ₂) (hσ₂_int : Integrable σ₂ volume) :
    |dmContinuationV sys φo uo k σ₁ - dmContinuationV sys φo uo k σ₂| ≤
      (1 + ∑ j : Fin K, (φHat * (∫ y, g j y) + C j) * l) ^ (K - k) * eΦ *
        infoStateDist σ₁ σ₂ := by
  have h := dmCausalV_lipschitz_sigma sys φo (openLoopControl uo) hsys hφo_nn hφo_meas
    (fun _ ↦ measurable_const) hφHat hl heΦ hg_nn hg_int hC_nn h_maj
    k (fun _ ↦ 0) hσ₁_meas hσ₁_int hσ₂_meas hσ₂_int
  rwa [dmCausalV_openLoop sys φo uo (K - k) k le_rfl,
    dmCausalV_openLoop sys φo uo (K - k) k le_rfl] at h

/-- Global $L^1(\mathbb{R}^n)$ growth bound for `dmContinuationV sys φo uo k` for integrable `σ`. -/
theorem dmContinuationV_abs_le {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (uo : Fin K → EuclideanSpace ℝ (Fin m))
    (hsys : IsControlSystem sys) (hφo_nn : ∀ j v, 0 ≤ φo j v)
    (hφo_meas : ∀ j, Measurable (φo j)) {φHat l eΦ : ℝ}
    (hφHat : ∀ v, sys.φ v ≤ φHat) (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    {g : Fin K → ℝ → ℝ} {C : Fin K → ℝ} (hg_nn : ∀ j y, 0 ≤ g j y)
    (hg_int : ∀ j, Integrable (g j) volume) (hC_nn : ∀ j, 0 ≤ C j)
    (h_maj : ∀ j y, sys.φ y * (φo j y)⁻¹ ≤ g j y + C j)
    (k : ℕ) {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ_meas : Measurable σ)
    (hσ_int : Integrable σ volume) :
    |dmContinuationV sys φo uo k σ| ≤
      (1 + ∑ j : Fin K, (φHat * (∫ y, g j y) + C j) * l) ^ (K - k) * eΦ * ∫ z, |σ z| := by
  have h := dmContinuationV_lipschitz_sigma sys φo uo hsys hφo_nn hφo_meas hφHat hl heΦ
    hg_nn hg_int hC_nn h_maj k hσ_meas hσ_int measurable_const integrable_fun_zero
  have hz : dmContinuationV sys φo uo k (fun _ ↦ 0) = 0 := by
    rw [← dmCausalV_openLoop sys φo uo (K - k) k le_rfl (fun _ ↦ 0)]
    exact dmCausalV_zero sys φo (openLoopControl uo) (K - k) k le_rfl _
  rw [hz, sub_zero, infoStateDist_def] at h
  simpa [sub_zero] using h

/-- Continuity of `u ↦ V(\sigma_k, \phi^\circ_k, u, k)` in the stage-`k` control `u` when
`b(\xi, \cdot)` and `L(\xi, \cdot)` are continuous. -/
theorem dmContinuationV_continuous_u {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (uo : Fin K → EuclideanSpace ℝ (Fin m))
    (hsys : IsControlSystem sys) (hφo_nn : ∀ j v, 0 ≤ φo j v)
    (hφo_meas : ∀ j, Measurable (φo j)) {φHat l eΦ : ℝ}
    (hφHat : ∀ v, sys.φ v ≤ φHat) (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    (h_maj : ∀ j : Fin K, ∃ g : ℝ → ℝ, ∃ C : ℝ,
      (∀ y, 0 ≤ g y) ∧ Integrable g volume ∧ 0 ≤ C ∧ ∀ y, sys.φ y * (φo j y)⁻¹ ≤ g y + C)
    (hb_cont : ∀ ξ, Continuous (sys.b ξ)) (hL_cont : ∀ ξ, Continuous (sys.L ξ))
    (k : Fin K) {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ_meas : Measurable σ)
    (hσ_int : Integrable σ volume) :
    Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦
      dmContinuationV sys φo (Function.update uo k u) k.1 σ) := by
  classical
  let g : Fin K → ℝ → ℝ := fun j ↦ (h_maj j).choose
  let C : Fin K → ℝ := fun j ↦ (h_maj j).choose_spec.choose
  have hg_nn : ∀ j y, 0 ≤ g j y := fun j ↦ (h_maj j).choose_spec.choose_spec.1
  have hg_int : ∀ j, Integrable (g j) volume := fun j ↦ (h_maj j).choose_spec.choose_spec.2.1
  have hC_nn : ∀ j, 0 ≤ C j := fun j ↦ (h_maj j).choose_spec.choose_spec.2.2.1
  have hmaj : ∀ j y, sys.φ y * (φo j y)⁻¹ ≤ g j y + C j :=
    fun j ↦ (h_maj j).choose_spec.choose_spec.2.2.2
  let M₁ : ℝ := (1 + ∑ j : Fin K, (φHat * (∫ y, g j y) + C j) * l) ^ (K - (k.1 + 1)) * eΦ
  have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
  have heΦ_nn : 0 ≤ eΦ := le_trans (Real.exp_pos _).le (heΦ 0)
  have hφHat_nn : 0 ≤ φHat := le_trans (hsys.2.2.2.1.nonneg 0) (hφHat 0)
  have hM₁_nn : 0 ≤ M₁ := mul_nonneg (pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg
    fun j _ ↦ mul_nonneg (add_nonneg (mul_nonneg hφHat_nn (integral_nonneg (hg_nn j))) (hC_nn j))
      hl_nn)) _) heΦ_nn
  have hL1_cont : Continuous (fun τ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ ↦
      dmContinuationV sys φo uo (k.1 + 1) τ) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨M₁, hM₁_nn⟩) fun τ₁ τ₂ ↦ ?_).continuous
    have h := dmContinuationV_lipschitz_sigma sys φo uo hsys hφo_nn hφo_meas hφHat hl heΦ
      hg_nn hg_int hC_nn hmaj (k.1 + 1) (L1.measurable_coeFn τ₁) (L1.integrable_coeFn τ₁)
      (L1.measurable_coeFn τ₂) (L1.integrable_coeFn τ₂)
    rwa [infoStateDist_def, ← l1Dist_eq_integral, l1Dist_eq_dist, ← Real.dist_eq] at h
  have hV_eq_toL1 : ∀ {τ : EuclideanSpace ℝ (Fin n) → ℝ}, Measurable τ →
      (hτ : Integrable τ volume) →
      dmContinuationV sys φo uo (k.1 + 1) τ = dmContinuationV sys φo uo (k.1 + 1) (hτ.toL1 τ) := by
    intro τ hτ_m hτ_i
    have hdist0 : infoStateDist τ (hτ_i.toL1 τ) = 0 := by
      rw [infoStateDist_def]; refine integral_eq_zero_of_ae ?_
      filter_upwards [hτ_i.coeFn_toL1] with z hz; simp [hz.symm]
    have hdiff := dmContinuationV_lipschitz_sigma sys φo uo hsys hφo_nn hφo_meas hφHat hl heΦ
      hg_nn hg_int hC_nn hmaj (k.1 + 1) hτ_m hτ_i (L1.measurable_coeFn (hτ_i.toL1 τ))
      (L1.integrable_coeFn (hτ_i.toL1 τ))
    rw [hdist0, mul_zero] at hdiff; exact sub_eq_zero.mp (abs_nonpos_iff.mp hdiff)
  have hprod_sh := integrable_prod_shift_phi_mul sys hsys hσ_meas hσ_int
  let bound : ℝ → ℝ := fun y ↦ M₁ * l * (g k y * (φHat * ∫ ξ, |σ ξ|) +
    C k * ∫ ξ, sys.φ (y - sys.h ξ) * |σ ξ|)
  have hbound_int : Integrable bound volume :=
    (((hg_int k).mul_const _).add (hprod_sh.1.integral_prod_left.const_mul (C k))).const_mul _
  simp_rw [dmContinuationV_update_step sys φo uo k]; rw [continuous_iff_continuousAt]; intro u₀
  refine tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun u ↦ Eventually.of_forall fun y ↦ ?_)
    hbound_int (Eventually.of_forall fun y ↦ ?_)
  · have hm_c := measurable_dmCausalV_comp sys φo (openLoopControl uo) hsys hφo_nn hφo_meas
      (fun _ ↦ measurable_const) hφHat hl (K - (k.1 + 1)) (k.1 + 1) le_rfl
      (fun y ↦ Fin.snoc (fun _ : Fin k ↦ (0 : ℝ)) y) (fun y ↦ gaslightUpdate sys (φo k) u y σ)
      (measurable_snoc_comp
        (measurable_const : Measurable fun _ : ℝ ↦ (fun _ : Fin k ↦ (0 : ℝ))) measurable_id)
      (measurable_gaslightUpdate_comp sys hsys (hφo_meas k) measurable_const measurable_id
        (σ := fun _ ↦ σ) (hσ_meas.comp measurable_snd))
      fun y ↦ (gaslightUpdate_integrable sys hsys (hφo_nn k) hφHat hl u y hσ_meas hσ_int).1
    simp_rw [dmCausalV_openLoop sys φo uo (K - (k.1 + 1)) (k.1 + 1) le_rfl] at hm_c
    exact (hsys.2.2.2.1.measurable.mul hm_c).aestronglyMeasurable
  · have hu_i := gaslightUpdate_integrable sys hsys (hφo_nn k) hφHat hl u y hσ_meas hσ_int
    have h1 := dmContinuationV_abs_le sys φo uo hsys hφo_nn hφo_meas hφHat hl heΦ
      hg_nn hg_int hC_nn hmaj (k.1 + 1) hu_i.2 hu_i.1
    have h2 := phi_mul_infoStateDist_le_bound sys hsys (hφo_nn k) (hg_nn k) (hC_nn k)
      (hmaj k) hφHat hl u y hσ_meas hσ_int (σ₂ := fun _ ↦ (0 : ℝ))
      measurable_const integrable_fun_zero
    have hzero : gaslightUpdate sys (φo k) u y (fun _ ↦ 0) = fun _ ↦ 0 := by
      ext z; simp [gaslightUpdate_def]
    rw [hzero, infoStateDist_def, infoStateDist_def] at h2
    simp only [sub_zero] at h2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hsys.2.2.2.1.nonneg y)]
    calc
      sys.φ y * |dmContinuationV sys φo uo (k.1 + 1) (gaslightUpdate sys (φo k) u y σ)|
        ≤ sys.φ y * (M₁ * ∫ z, |gaslightUpdate sys (φo k) u y σ z|) :=
          mul_le_mul_of_nonneg_left h1 (hsys.2.2.2.1.nonneg y)
      _ = M₁ * (sys.φ y * ∫ z, |gaslightUpdate sys (φo k) u y σ z|) := by ring
      _ ≤ bound y := (mul_le_mul_of_nonneg_left h2 hM₁_nn).trans_eq (by ring)
  · have ht := l1Dist_gaslightUpdate_tendsto sys hsys (hφo_nn k) hφHat hl hb_cont hL_cont y
      hσ_meas hσ_int u₀
    have heq_u : ∀ u, dmContinuationV sys φo uo (k.1 + 1) (gaslightUpdate sys (φo k) u y σ) =
        dmContinuationV sys φo uo (k.1 + 1)
          ((gaslightUpdate_integrable sys hsys (hφo_nn k) hφHat hl u y
            hσ_meas hσ_int).1.toL1 (gaslightUpdate sys (φo k) u y σ)) := fun u ↦ by
      have hu_i := gaslightUpdate_integrable sys hsys (hφo_nn k) hφHat hl u y hσ_meas hσ_int
      exact hV_eq_toL1 hu_i.2 hu_i.1
    simp_rw [heq_u]; exact tendsto_const_nhds.mul ((hL1_cont.tendsto _).comp ht)

/-! ### Recovery of `gaslightDMCost` at `k = 0` -/

private lemma dmCausalV_tail {n m K : ℕ} (sys : ControlSystem n m (K + 1))
    (φo : GaslightingEffort (K + 1)) (u : CausalControl m (K + 1)) (y₀ : ℝ) :
    ∀ (d k : ℕ), K - k ≤ d → ∀ (hist : Fin k → ℝ) (σ : EuclideanSpace ℝ (Fin n) → ℝ),
      dmCausalV sys φo u (k + 1) (Fin.cons y₀ hist) σ =
        dmCausalV (tailSystem sys) (Fin.tail φo) (tailControl u y₀) k hist σ
  | 0, k, hd, hist, σ => by
    have hk : K ≤ k := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hd)
    rw [dmCausalV_of_ge sys φo u (Nat.succ_le_succ hk),
      dmCausalV_of_ge (tailSystem sys) _ _ hk, tailSystem_μ, tailSystem_Φ]
  | d + 1, k, hd, hist, σ => by
    by_cases hk : k < K
    · rw [dmCausalV_step sys φo u (Nat.succ_lt_succ hk),
        dmCausalV_step (tailSystem sys) _ _ hk, tailSystem_φ]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have h_dm := dmCausalV_tail sys φo u y₀ d (k + 1) (by omega)
        (Fin.snoc (α := fun _ ↦ ℝ) hist y)
        (gaslightUpdate sys (φo ⟨k + 1, Nat.succ_lt_succ hk⟩)
          (u ⟨k + 1, Nat.succ_lt_succ hk⟩ (Fin.cons y₀ hist)) y σ)
      rw [← snoc_cons_eq] at h_dm
      dsimp only
      have h_dm' : dmCausalV sys φo u (k.succ + 1) (Fin.snoc (Fin.cons y₀ hist) y)
          (gaslightUpdate sys (φo ⟨k.succ, Nat.succ_lt_succ hk⟩)
            (u ⟨k.succ, Nat.succ_lt_succ hk⟩ (Fin.cons y₀ hist)) y σ) =
          dmCausalV (tailSystem sys) (Fin.tail φo) (tailControl u y₀) (k + 1)
            (Fin.snoc (α := fun _ ↦ ℝ) hist y)
            (gaslightUpdate sys (φo ⟨k + 1, Nat.succ_lt_succ hk⟩)
              (u ⟨k + 1, Nat.succ_lt_succ hk⟩ (Fin.cons y₀ hist)) y σ) := h_dm
      rw [h_dm', tailControl_apply]
      simp only [Fin.tail, Fin.succ_mk]; rfl
    · exact dmCausalV_tail sys φo u y₀ 0 k (le_of_eq (Nat.sub_eq_zero_of_le (not_lt.mp hk)))
        hist σ

private lemma dmCausalV_eq_pi_integral_aux :
    ∀ {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K) (u : CausalControl m K),
      IsControlSystem sys → (∀ j v, 0 ≤ φo j v) → (∀ j, Measurable (φo j)) →
      (∀ k, Measurable (u k)) → ∀ {φHat l eΦ : ℝ}, (∀ v, sys.φ v ≤ φHat) →
      (∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) →
      (∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ) →
      ∀ {g : Fin K → ℝ → ℝ} {C : Fin K → ℝ}, (∀ j y, 0 ≤ g j y) →
      (∀ j, Integrable (g j) volume) → (∀ j, 0 ≤ C j) →
      (∀ j y, sys.φ y * (φo j y)⁻¹ ≤ g j y + C j) →
      ∀ {σ₀ : EuclideanSpace ℝ (Fin n) → ℝ}, Measurable σ₀ → Integrable σ₀ volume →
      let φM := volume.withDensity fun v ↦ ENNReal.ofReal (sys.φ v)
      (∫⁻ y : Fin K → ℝ, ENNReal.ofReal (∫ z, |gaslightSeqFrom sys φo u σ₀ y K z|)
          ∂(Measure.pi fun _ : Fin K ↦ φM) ≤
        ENNReal.ofReal ((∏ j : Fin K, (φHat * (∫ y, g j y) + C j) * l) * ∫ ξ, |σ₀ ξ|)) ∧
      Integrable (fun y : Fin K → ℝ ↦
          ∫ z, gaslightSeqFrom sys φo u σ₀ y K z * Real.exp (sys.μ * sys.Φ z))
          (Measure.pi fun _ : Fin K ↦ φM) ∧
      (∫ y : Fin K → ℝ, (∫ z, gaslightSeqFrom sys φo u σ₀ y K z * Real.exp (sys.μ * sys.Φ z))
          ∂(Measure.pi fun _ : Fin K ↦ φM) = dmCausalV sys φo u 0 Fin.elim0 σ₀)
  | n, m, 0, sys, φo, u, hsys, _, _, _, _, _, _, _, _, _, g, C, _, _, _, _, σ₀, _, _ => by
    have := hsys.2.2.2.1.isProbabilityMeasure_withDensity
    refine ⟨?_, integrable_const (∫ z, σ₀ z * Real.exp (sys.μ * sys.Φ z)), ?_⟩
    · simp [gaslightSeqFrom_zero, measure_univ]
    · simp [gaslightSeqFrom_zero, dmCausalV_K, measureReal_def]
  | n, m, K + 1, sys, φo, u, hsys, hφo_nn, hφo_meas, hu, φHat, l, eΦ, hφHat, hl, heΦ,
      g, C, hg_nn, hg_int, hC_nn, h_maj, σ₀, hσ₀_m, hσ₀_i => by
    have := hsys.2.2.2.1.isProbabilityMeasure_withDensity
    let φM := volume.withDensity fun v ↦ ENNReal.ofReal (sys.φ v)
    let πφ := Measure.pi (fun _ : Fin (K + 1) ↦ φM)
    let πφ' := Measure.pi (fun _ : Fin K ↦ φM)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ ℝ) 0).symm
    have hmp : MeasurePreserving e (φM.prod πφ') πφ :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ φM) 0).symm
    have he_cons : ∀ p : ℝ × (Fin K → ℝ), e p = Fin.cons p.1 p.2 := fun p ↦ by
      ext i; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_zero']
    let u₀ := u ⟨0, Nat.zero_lt_succ K⟩ Fin.elim0
    let σ₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y₀ ↦ gaslightUpdate sys (φo ⟨0, Nat.zero_lt_succ K⟩) u₀ y₀ σ₀
    have hσ₁_int : ∀ y₀, Integrable (σ₁ y₀) volume ∧ Measurable (σ₁ y₀) := fun y₀ ↦
      gaslightUpdate_integrable sys hsys (hφo_nn _) hφHat hl u₀ y₀ hσ₀_m hσ₀_i
    have h_ih : ∀ y₀ : ℝ, _ := fun y₀ ↦
      dmCausalV_eq_pi_integral_aux (tailSystem sys) (Fin.tail φo) (tailControl u y₀)
        (isControlSystem_tail hsys) (fun j ↦ hφo_nn j.succ) (fun j ↦ hφo_meas j.succ)
        (fun j ↦ by
          change Measurable (fun hist : Fin j → ℝ ↦ u j.succ (Fin.cons y₀ hist))
          exact (hu j.succ).comp (measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_const
            (fun a ↦ measurable_pi_apply a) i))
        hφHat hl heΦ (fun j ↦ hg_nn j.succ) (fun j ↦ hg_int j.succ) (fun j ↦ hC_nn j.succ)
        (fun j ↦ h_maj j.succ) (hσ₁_int y₀).2 (hσ₁_int y₀).1
    have hseq_eq : ∀ p : ℝ × (Fin K → ℝ),
        gaslightSeqFrom sys φo u σ₀ (e p) (K + 1) =
          gaslightSeqFrom (tailSystem sys) (Fin.tail φo) (tailControl u p.1) (σ₁ p.1) p.2 K :=
      fun p ↦ by rw [he_cons p]; exact gaslightSeqFrom_tail sys φo u σ₀ p.1 p.2 K le_rfl
    have hm_abs : Measurable (fun y : Fin (K + 1) → ℝ ↦
        ∫ z, |gaslightSeqFrom sys φo u σ₀ y (K + 1) z|) :=
      ((continuous_abs.measurable.comp (measurable_uncurry_gaslightSeqFrom sys φo u hsys hφo_meas hu
        hσ₀_m (K + 1) le_rfl)).stronglyMeasurable.integral_prod_right').measurable
    have hm_val : Measurable (fun y : Fin (K + 1) → ℝ ↦
        ∫ z, gaslightSeqFrom sys φo u σ₀ y (K + 1) z * Real.exp (sys.μ * sys.Φ z)) :=
      (((measurable_uncurry_gaslightSeqFrom sys φo u hsys hφo_meas hu hσ₀_m (K + 1) le_rfl).mul
        ((measurable_const.mul hsys.2.2.2.2.2.2.2.2).exp.comp
          measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
    let M_tail : ℝ := ∏ j : Fin K, (φHat * (∫ y, g j.succ y) + C j.succ) * l
    have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
    have hφHat_nn : 0 ≤ φHat := le_trans (hsys.2.2.2.1.nonneg 0) (hφHat 0)
    have hM_tail_nn : 0 ≤ M_tail := Finset.prod_nonneg fun j _ ↦ mul_nonneg
      (add_nonneg (mul_nonneg hφHat_nn (integral_nonneg (hg_nn j.succ))) (hC_nn j.succ)) hl_nn
    have hm_σ₁ : Measurable (fun y₀ : ℝ ↦ ∫ z, |σ₁ y₀ z|) :=
      ((continuous_abs.measurable.comp (measurable_gaslightUpdate_comp sys hsys (hφo_meas _)
        (measurable_const : Measurable fun _ : ℝ ↦ u₀) measurable_id
        (σ := fun _ ↦ σ₀) (hσ₀_m.comp measurable_snd))).stronglyMeasurable
        |>.integral_prod_right').measurable
    have hstep0 := integrable_phi_mul_of_bound sys hsys (hφo_nn 0) (hg_nn 0) (hg_int 0)
      (hC_nn 0) zero_le_one (h_maj 0) hφHat hl u₀ hσ₀_m hσ₀_i
      (σ₂ := fun _ ↦ (0 : ℝ)) measurable_const integrable_fun_zero hm_σ₁ fun y₀ ↦ by
      have hz : gaslightUpdate sys (φo 0) u₀ y₀ (fun _ ↦ 0) = fun _ ↦ 0 := by
        ext z; simp [gaslightUpdate_def]
      rw [hz, infoStateDist_def]; simp only [sub_zero, one_mul]
      exact le_of_eq (abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _))
    have hstep0_nn : Integrable (fun y₀ ↦ ∫ z, |σ₁ y₀ z|) φM := by
      rw [hsys.2.2.2.1.integrable_withDensity_iff]; simpa only [smul_eq_mul] using hstep0.1
    have h_abs_bd : ∫⁻ y : Fin (K + 1) → ℝ, ENNReal.ofReal
          (∫ z, |gaslightSeqFrom sys φo u σ₀ y (K + 1) z|) ∂πφ ≤
        ENNReal.ofReal ((∏ j : Fin (K + 1), (φHat * (∫ y, g j y) + C j) * l) * ∫ ξ, |σ₀ ξ|) := by
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
      simp only [hseq_eq]
      have hm_prod : Measurable (fun p : ℝ × (Fin K → ℝ) ↦ ENNReal.ofReal
          (∫ z, |gaslightSeqFrom (tailSystem sys) (Fin.tail φo) (tailControl u p.1)
            (σ₁ p.1) p.2 K z|)) := by
        simpa only [Function.comp_def, hseq_eq] using (hm_abs.comp e.measurable).ennreal_ofReal
      rw [lintegral_prod _ hm_prod.aemeasurable]
      calc
        ∫⁻ y₀ : ℝ, ∫⁻ y' : Fin K → ℝ, ENNReal.ofReal (∫ z, |gaslightSeqFrom (tailSystem sys)
              (Fin.tail φo) (tailControl u y₀) (σ₁ y₀) y' K z|) ∂πφ' ∂φM
          ≤ ∫⁻ y₀ : ℝ, ENNReal.ofReal (M_tail * ∫ z, |σ₁ y₀ z|) ∂φM :=
            lintegral_mono fun y₀ ↦ by simpa only [tailSystem_φ] using (h_ih y₀).1
        _ = ENNReal.ofReal (M_tail * ∫ y₀, sys.φ y₀ * ∫ z, |σ₁ y₀ z|) := by
            simp_rw [ENNReal.ofReal_mul hM_tail_nn]
            rw [lintegral_const_mul _ hm_σ₁.ennreal_ofReal,
              ← ofReal_integral_eq_lintegral_ofReal hstep0_nn (ae_of_all _ fun _ ↦
                integral_nonneg fun _ ↦ abs_nonneg _),
              hsys.2.2.2.1.integral_withDensity]
            simp only [smul_eq_mul]
        _ ≤ ENNReal.ofReal
              ((∏ j : Fin (K + 1), (φHat * (∫ y, g j y) + C j) * l) * ∫ ξ, |σ₀ ξ|) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h2 := hstep0.2
            rw [infoStateDist_def] at h2
            simp only [sub_zero, one_mul] at h2
            rw [Fin.prod_univ_succ]
            calc
              M_tail * ∫ y₀, sys.φ y₀ * ∫ z, |σ₁ y₀ z|
                ≤ M_tail * ((φHat * (∫ y, g 0 y) + C 0) * l * ∫ ξ, |σ₀ ξ|) :=
                  mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) hM_tail_nn
              _ = ((φHat * (∫ y, g 0 y) + C 0) * l * M_tail) * ∫ ξ, |σ₀ ξ| := by ring
    have heΦ_nn : 0 ≤ eΦ := le_trans (Real.exp_pos _).le (heΦ 0)
    have hint_val : Integrable (fun y : Fin (K + 1) → ℝ ↦
        ∫ z, gaslightSeqFrom sys φo u σ₀ y (K + 1) z * Real.exp (sys.μ * sys.Φ z)) πφ := by
      refine ⟨hm_val.aestronglyMeasurable, ?_⟩; rw [hasFiniteIntegral_iff_eNorm]
      have hle_y : ∀ y, ‖∫ z, gaslightSeqFrom sys φo u σ₀ y (K + 1) z *
          Real.exp (sys.μ * sys.Φ z)‖ₑ ≤
          ENNReal.ofReal eΦ * ENNReal.ofReal (∫ z, |gaslightSeqFrom sys φo u σ₀ y (K + 1) z|) := by
        intro y
        have hy_i := (gaslightSeqFrom_integrable sys φo u hsys hφo_nn hφHat hl hσ₀_m hσ₀_i
          y (K + 1)).1
        have hy_Φ : Integrable (fun z ↦ gaslightSeqFrom sys φo u σ₀ y (K + 1) z *
            Real.exp (sys.μ * sys.Φ z)) volume := by
          simpa [mul_comm] using hy_i.bdd_mul
            (hsys.2.2.2.2.2.2.2.2.const_mul sys.μ |>.exp.aestronglyMeasurable)
            (ae_of_all _ fun z ↦ by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using heΦ z)
        have hbd : |∫ z, gaslightSeqFrom sys φo u σ₀ y (K + 1) z *
            Real.exp (sys.μ * sys.Φ z)| ≤ eΦ * ∫ z, |gaslightSeqFrom sys φo u σ₀ y (K + 1) z| :=
          calc
            |∫ z, gaslightSeqFrom sys φo u σ₀ y (K + 1) z * Real.exp (sys.μ * sys.Φ z)|
              ≤ ∫ z, |gaslightSeqFrom sys φo u σ₀ y (K + 1) z * Real.exp (sys.μ * sys.Φ z)| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ z, eΦ * |gaslightSeqFrom sys φo u σ₀ y (K + 1) z| :=
                integral_mono hy_Φ.abs (hy_i.abs.const_mul eΦ) fun z ↦ by
                  rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le, mul_comm]
                  exact mul_le_mul_of_nonneg_right (heΦ z) (abs_nonneg _)
            _ = eΦ * ∫ z, |gaslightSeqFrom sys φo u σ₀ y (K + 1) z| := integral_const_mul _ _
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul heΦ_nn]
        exact ENNReal.ofReal_le_ofReal hbd
      calc
        ∫⁻ y, ‖∫ z, gaslightSeqFrom sys φo u σ₀ y (K + 1) z * Real.exp (sys.μ * sys.Φ z)‖ₑ ∂πφ
          ≤ ∫⁻ y, ENNReal.ofReal eΦ * ENNReal.ofReal
              (∫ z, |gaslightSeqFrom sys φo u σ₀ y (K + 1) z|) ∂πφ := lintegral_mono hle_y
        _ = ENNReal.ofReal eΦ * ∫⁻ y, ENNReal.ofReal
              (∫ z, |gaslightSeqFrom sys φo u σ₀ y (K + 1) z|) ∂πφ :=
            lintegral_const_mul _ hm_abs.ennreal_ofReal
        _ ≤ ENNReal.ofReal eΦ * ENNReal.ofReal
              ((∏ j : Fin (K + 1), (φHat * (∫ y, g j y) + C j) * l) * ∫ ξ, |σ₀ ξ|) :=
            mul_le_mul' le_rfl h_abs_bd
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    refine ⟨h_abs_bd, hint_val, ?_⟩
    change (∫ y : Fin (K + 1) → ℝ, (∫ z, gaslightSeqFrom sys φo u σ₀ y (K + 1) z *
      Real.exp (sys.μ * sys.Φ z)) ∂πφ) = dmCausalV sys φo u 0 Fin.elim0 σ₀
    rw [← hmp.map_eq, e.measurableEmbedding.integral_map]
    have hint_prod : Integrable (fun p : ℝ × (Fin K → ℝ) ↦
        ∫ z, gaslightSeqFrom (tailSystem sys) (Fin.tail φo) (tailControl u p.1) (σ₁ p.1) p.2 K z *
          Real.exp (sys.μ * sys.Φ z)) (φM.prod πφ') := by
      have hi := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint_val
      simpa only [Function.comp_def, hseq_eq] using hi
    simp only [hseq_eq]
    rw [integral_prod _ hint_prod, hsys.2.2.2.1.integral_withDensity,
      dmCausalV_step sys φo u (Nat.zero_lt_succ K)]
    refine integral_congr_ae (ae_of_all _ fun y₀ ↦ ?_)
    dsimp only [smul_eq_mul]
    have hih_eq := (h_ih y₀).2.2
    simp only [tailSystem_φ, tailSystem_μ, tailSystem_Φ] at hih_eq
    rw [hih_eq]
    have hsnoc : Fin.snoc (α := fun _ ↦ ℝ) (Fin.elim0 : Fin 0 → ℝ) y₀ =
        Fin.cons (α := fun _ ↦ ℝ) y₀ (Fin.elim0 : Fin 0 → ℝ) := by ext i; fin_cases i; rfl
    have hdm := dmCausalV_tail sys φo u y₀ K 0 (by omega) Fin.elim0 (σ₁ y₀)
    rw [hsnoc, ← hdm]

/-- Recovery of `gaslightDMCost` by the causal DP value function `dmCausalV` at `k = 0`. -/
theorem dmCausalV_zero_eq_gaslightDMCost {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (u : CausalControl m K) (hsys : IsControlSystem sys)
    (hφo_nn : ∀ j v, 0 ≤ φo j v) (hφo_meas : ∀ j, Measurable (φo j))
    (hu : ∀ k, Measurable (u k)) {φHat l eΦ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    (h_maj : ∀ j : Fin K, ∃ g : ℝ → ℝ, ∃ C : ℝ,
      (∀ y, 0 ≤ g y) ∧ Integrable g volume ∧ 0 ≤ C ∧ ∀ y, sys.φ y * (φo j y)⁻¹ ≤ g y + C) :
    dmCausalV sys φo u 0 Fin.elim0 sys.ρ = gaslightDMCost sys φo u := by
  classical
  have haux := dmCausalV_eq_pi_integral_aux sys φo u hsys hφo_nn hφo_meas hu hφHat hl heΦ
    (fun j ↦ (h_maj j).choose_spec.choose_spec.1)
    (fun j ↦ (h_maj j).choose_spec.choose_spec.2.1)
    (fun j ↦ (h_maj j).choose_spec.choose_spec.2.2.1)
    (fun j ↦ (h_maj j).choose_spec.choose_spec.2.2.2)
    hsys.2.1.measurable hsys.2.1.integrable
  rw [gaslightDMCost_def, refMeasure_def]
  have := hsys.2.1.isProbabilityMeasure_withDensity
  have := hsys.2.2.1.isProbabilityMeasure_withDensity
  have := hsys.2.2.2.1.isProbabilityMeasure_withDensity
  have h_gs : ∀ y : Fin K → ℝ, gaslightSeqFrom sys φo u sys.ρ y K = gaslightSeq sys φo u y K :=
    fun _ ↦ rfl
  simp_rw [← h_gs]
  let ρM := volume.withDensity fun x ↦ ENNReal.ofReal (sys.ρ x)
  let ψM := Measure.pi fun _ : Fin K ↦ volume.withDensity fun w ↦ ENNReal.ofReal (sys.ψ w)
  let φM := Measure.pi fun _ : Fin K ↦ volume.withDensity fun v ↦ ENNReal.ofReal (sys.φ v)
  have hint2 : Integrable (fun q : (Fin K → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ) ↦
      ∫ z, gaslightSeqFrom sys φo u sys.ρ q.2 K z * Real.exp (sys.μ * sys.Φ z)) (ψM.prod φM) :=
    haux.2.1.comp_snd ψM
  have hint3 : Integrable (fun ω : ControlSpace n K ↦
      ∫ z, gaslightSeqFrom sys φo u sys.ρ ω.2.2 K z * Real.exp (sys.μ * sys.Φ z))
      (ρM.prod (ψM.prod φM)) :=
    hint2.comp_snd ρM
  rw [integral_prod_symm _ hint3]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [integral_prod_symm _ hint2]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  exact haux.2.2.symm

/-- Recovery of `gaslightDMCost` by `dmContinuationV` at `k = 0` for an open-loop control `uo`. -/
theorem dmContinuationV_zero_eq_gaslightDMCost {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (uo : Fin K → EuclideanSpace ℝ (Fin m))
    (hsys : IsControlSystem sys) (hφo_nn : ∀ j v, 0 ≤ φo j v)
    (hφo_meas : ∀ j, Measurable (φo j)) {φHat l eΦ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    (h_maj : ∀ j : Fin K, ∃ g : ℝ → ℝ, ∃ C : ℝ,
      (∀ y, 0 ≤ g y) ∧ Integrable g volume ∧ 0 ≤ C ∧ ∀ y, sys.φ y * (φo j y)⁻¹ ≤ g y + C) :
    dmContinuationV sys φo uo 0 sys.ρ = gaslightDMCost sys φo (openLoopControl uo) := by
  rw [← dmCausalV_openLoop sys φo uo K 0 le_rfl Fin.elim0 sys.ρ]
  exact dmCausalV_zero_eq_gaslightDMCost sys φo (openLoopControl uo) hsys hφo_nn hφo_meas
    (fun _ ↦ measurable_const) hφHat hl heΦ h_maj

private lemma dmFeedbackV_eq_dmCausalV_infoPolicy {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (π : InfoStatePolicy n m K) :
    ∀ (d k : ℕ), K - k ≤ d → ∀ (hist : Fin k → ℝ),
      dmFeedbackV sys φo π k (infoPolicySeq sys φo π (extendObsNat k hist) k) =
        dmCausalV sys φo (infoPolicyToCausal sys φo π) k hist
          (infoPolicySeq sys φo π (extendObsNat k hist) k)
  | 0, k, hd, hist => by
    have hk : K ≤ k := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hd)
    rw [dmFeedbackV_of_ge sys φo π hk, dmCausalV_of_ge sys φo _ hk]
  | d + 1, k, hd, hist => by
    by_cases hk : k < K
    · rw [dmFeedbackV_step sys φo π hk, dmCausalV_step sys φo _ hk]
      have hu_eq : infoPolicyToCausal sys φo π ⟨k, hk⟩ hist =
          π ⟨k, hk⟩ (infoPolicySeq sys φo π (extendObsNat k hist) k) := by
        rw [infoPolicyToCausal_apply]; rfl
      rw [hu_eq]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
      have hseq_eq : gaslightUpdate sys (φo ⟨k, hk⟩)
          (π ⟨k, hk⟩ (infoPolicySeq sys φo π (extendObsNat k hist) k)) y
          (infoPolicySeq sys φo π (extendObsNat k hist) k) =
          infoPolicySeq sys φo π (extendObsNat (k + 1) (Fin.snoc hist y)) (k + 1) := by
        rw [infoPolicySeq_succ_of_lt sys φo π _ hk]
        have hlt : infoPolicySeq sys φo π (extendObsNat k hist) k =
            infoPolicySeq sys φo π (extendObsNat (k + 1) (Fin.snoc hist y)) k := by
          refine infoPolicySeq_congr_lt sys φo π k (Nat.le_of_lt hk) fun i hi ↦ ?_
          rw [extendObsNat_lt hist hi, extendObsNat_lt _ (Nat.lt_succ_of_lt hi)]
          change hist ⟨i.1, hi⟩ = Fin.snoc (α := fun _ ↦ ℝ) hist y (⟨i.1, hi⟩ : Fin k).castSucc
          rw [Fin.snoc_castSucc]
        rw [hlt, extendObsNat_snoc_self hk hist y]
      rw [hseq_eq, dmFeedbackV_eq_dmCausalV_infoPolicy sys φo π d (k + 1) (by omega)
        (Fin.snoc hist y)]
    · exact dmFeedbackV_eq_dmCausalV_infoPolicy sys φo π 0 k
        (le_of_eq (Nat.sub_eq_zero_of_le (not_lt.mp hk))) hist

/-- Recovery of `gaslightDMCost` by `dmFeedbackV` at `k = 0` for an admissible information-state
feedback policy `π`. -/
theorem dmFeedbackV_zero_eq_gaslightDMCost {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (π : InfoStatePolicy n m K) (hsys : IsControlSystem sys)
    (hπ : IsAdmissibleInfoPolicy sys π) (hφo_nn : ∀ j v, 0 ≤ φo j v)
    (hφo_meas : ∀ j, Measurable (φo j)) {φHat l eΦ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    (h_maj : ∀ j : Fin K, ∃ g : ℝ → ℝ, ∃ C : ℝ,
      (∀ y, 0 ≤ g y) ∧ Integrable g volume ∧ 0 ≤ C ∧ ∀ y, sys.φ y * (φo j y)⁻¹ ≤ g y + C) :
    dmFeedbackV sys φo π 0 sys.ρ = gaslightDMCost sys φo (infoPolicyToCausal sys φo π) := by
  have h1 := dmFeedbackV_eq_dmCausalV_infoPolicy sys φo π K 0 (by omega) Fin.elim0
  simp only [infoPolicySeq_zero] at h1; rw [h1]
  have hu := (isAdmissibleControl_iff _ _).mp
    (isAdmissibleControl_infoPolicyToCausal sys φo π hsys hπ hφo_nn hφo_meas hφHat hl)
  exact dmCausalV_zero_eq_gaslightDMCost sys φo (infoPolicyToCausal sys φo π) hsys hφo_nn hφo_meas
    (fun k ↦ (hu k).1) hφHat hl heΦ h_maj

end

end Papers.arxiv_2304_01134
