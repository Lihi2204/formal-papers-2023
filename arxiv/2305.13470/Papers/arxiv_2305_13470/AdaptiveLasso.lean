module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Coeurjolly, Ismaïla Ba, and
   Achmad Choiruddin, "Regularization techniques for inhomogeneous (spatial) point processes
   intensity and conditional intensity estimation", arXiv:2305.13470 (v1, 2023-05-22),
   https://arxiv.org/abs/2305.13470v1. Original paper copyright (c) 2023 Jean-François Coeurjolly,
   Ismaïla Ba, and Achmad Choiruddin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Basic
public import Papers.arxiv_2305_13470.PenalizedObjectives
public import Papers.arxiv_2305_13470.RegularizedCalculus

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Adaptive Lasso Weight Scaling and Condition `(\mathcal{C}.7)`

This module formalizes the adaptive-lasso tuning-weight scaling analysis in Section 4.2
(lines 423–431) of Coeurjolly, Ba, and Choiruddin (2023):

* `adaptiveLassoWeight`: `\tau_{n,j} = \tau_n / |(\check{\beta})_j|^\gamma`.
* `adaptiveLasso_maxActiveWeight_isBigOInProb`: `a_n = O_P(\tau_n)`.
* `adaptiveLasso_invMinInactiveWeight_isBigOInProb`:
  `b_n^{-1} = O_P(\tau_n^{-1} (p_n / \mu_n)^{\gamma / 2})`.
* `adaptiveLasso_satisfies_C7`: verification of Condition `(\mathcal{C}.7)` when
  `\tau_n \sqrt{\mu_n} \to 0` and `\tau_n \mu_n^{1/4 + 3\gamma/8} \to \infty`.
* `adaptiveLasso_power_law_satisfies_C7` and `one_half_lt_quarter_add_three_eighths_iff`:
  power-law tuning `\tau_n = \mu_n^{-\alpha}` with `1/2 < \alpha < 1/4 + 3\gamma/8`
  (nonempty iff `\gamma > 2/3`).

## Main declarations

* `Papers.arxiv_2305_13470.adaptiveLassoWeight`,
  `Papers.arxiv_2305_13470.adaptiveLassoWeight_def`,
  `Papers.arxiv_2305_13470.adaptiveLassoWeight_apply`
* `Papers.arxiv_2305_13470.adaptiveLasso_maxActiveWeight_isBigOInProb`
* `Papers.arxiv_2305_13470.adaptiveLasso_invMinInactiveWeight_isBigOInProb`
* `Papers.arxiv_2305_13470.adaptiveLasso_satisfies_C7`
* `Papers.arxiv_2305_13470.adaptiveLasso_power_law_satisfies_C7`
* `Papers.arxiv_2305_13470.one_half_lt_quarter_add_three_eighths_iff`

## Source correspondence

Formalizes Section 4.2 (lines 423–431) of `main.tex`
(`arXiv:2305.13470v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2305_13470

open ProbabilityTheory

/-- Adaptive lasso coordinate penalty weight `\tau_{n,j} = \tau_n / |(\check{\beta})_j|^\gamma`
(line 423). -/
@[expose]
def adaptiveLassoWeight {p : ℕ} (τ₀ γ : ℝ) (β_tilde : EuclideanSpace ℝ (Fin p))
    (j : Fin p) : ℝ :=
  τ₀ / |β_tilde j| ^ γ

theorem adaptiveLassoWeight_def {p : ℕ} (τ₀ γ : ℝ) (β_tilde : EuclideanSpace ℝ (Fin p))
    (j : Fin p) :
    adaptiveLassoWeight τ₀ γ β_tilde j = τ₀ / |β_tilde j| ^ γ :=
  rfl

@[simp, grind =]
theorem adaptiveLassoWeight_apply {p : ℕ} (τ₀ γ : ℝ) (β_tilde : EuclideanSpace ℝ (Fin p))
    (j : Fin p) :
    adaptiveLassoWeight τ₀ γ β_tilde j = τ₀ / |β_tilde j| ^ γ :=
  rfl

private lemma tendsto_p_div_mu_zero {p : ℕ → ℕ} {μ : ℕ → ℝ} (hμ : Tendsto μ atTop atTop)
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (p n : ℝ) / μ n) atTop (𝓝 0) := by
  have hμ1 : ∀ᶠ n in atTop, 1 ≤ μ n := hμ.eventually_ge_atTop 1
  have h_le : ∀ᶠ n in atTop, |(p n : ℝ) / μ n| ≤ ((p n : ℝ) ^ 4 / μ n) ^ ((1 : ℝ) / 4) := by
    filter_upwards [hμ1] with n hn
    have hμ_pos : 0 < μ n := by linarith
    have hp_nonneg : 0 ≤ (p n : ℝ) := Nat.cast_nonneg _
    rw [abs_of_nonneg (div_nonneg hp_nonneg hμ_pos.le)]
    have hpow : (p n : ℝ) ^ 4 / μ n ^ 4 ≤ (p n : ℝ) ^ 4 / μ n := by
      have h1 : μ n ≤ μ n ^ 4 := by
        have : μ n * 1 ≤ μ n * μ n ^ 3 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hn) hμ_pos.le
        linarith [show μ n ^ 4 = μ n * μ n ^ 3 by ring]
      exact div_le_div_of_nonneg_left (pow_nonneg hp_nonneg 4) hμ_pos h1
    have h4 : ((p n : ℝ) / μ n) ^ (4 : ℝ) ≤ (p n : ℝ) ^ 4 / μ n := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
      exact hpow
    calc
      (p n : ℝ) / μ n = (((p n : ℝ) / μ n) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_mul (div_nonneg hp_nonneg hμ_pos.le),
          show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]
      _ ≤ ((p n : ℝ) ^ 4 / μ n) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) h4 (by norm_num)
  have hlim : Tendsto (fun n ↦ ((p n : ℝ) ^ 4 / μ n) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
    have ht := (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 4) (Or.inr (by norm_num))).tendsto.comp
      hC5
    rw [Real.zero_rpow (by norm_num)] at ht
    exact ht
  exact squeeze_zero_norm' h_le hlim

/-- Active-coordinate maximum penalty bound `a_n = O_P(\tau_n)` for adaptive lasso weights when
the initial estimator is `\sqrt{p_n / \mu_n}`-consistent and active true coefficients are bounded
away from `0` (line 424). -/
theorem adaptiveLasso_maxActiveWeight_isBigOInProb
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {p s : ℕ → ℕ} {μ τ₀ : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n))}
    (hτ₀ : ∀ᶠ n in atTop, 0 ≤ τ₀ n)
    (hμ : Tendsto μ atTop atTop)
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (h_est : IsBigOInProb P (fun n ω ↦ β_tilde n ω - β₀ n) (fun n ↦ Real.sqrt (p n / μ n)))
    (h_active : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in atTop, ∀ j : Fin (p n),
      p n - s n ≤ j.1 → c₀ ≤ |β₀ n j|) :
    IsBigOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n) (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω)))
      τ₀ := by
  rw [isBigOInProb_iff]
  intro ε hε
  obtain ⟨c₀, hc₀, hact_ev⟩ := h_active
  obtain ⟨K, hK, hest_ev⟩ := (isBigOInProb_iff.mp h_est) ε hε
  have hrate : Tendsto (fun n ↦ K * Real.sqrt ((p n : ℝ) / μ n)) atTop (𝓝 0) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_p_div_mu_zero hμ hC5)
    simpa using hs.const_mul K
  have hsmall := hrate.eventually (Iic_mem_nhds (half_pos hc₀))
  refine ⟨(c₀ / 2) ^ (-γ), Real.rpow_pos_of_pos (half_pos hc₀) (-γ), ?_⟩
  filter_upwards [hτ₀, hact_ev, hest_ev, hsmall] with n hτ₀n hactn hestn hsmn
  have hsub : {ω | (c₀ / 2) ^ (-γ) * τ₀ n <
      ‖maxActiveWeight (p n) (s n) (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω))‖} ⊆
      {ω | K * Real.sqrt ((p n : ℝ) / μ n) < ‖β_tilde n ω - β₀ n‖} := by
    intro ω hω
    by_contra hle
    have hnorm : ‖β_tilde n ω - β₀ n‖ ≤ K * Real.sqrt ((p n : ℝ) / μ n) := not_lt.mp hle
    have hτ_nonneg : ∀ j, 0 ≤ adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω) j := fun j ↦ by
      rw [adaptiveLassoWeight_apply]
      exact div_nonneg hτ₀n (Real.rpow_nonneg (abs_nonneg _) _)
    have ha_le : maxActiveWeight (p n) (s n) (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω)) ≤
        (c₀ / 2) ^ (-γ) * τ₀ n := by
      refine maxActiveWeight_le_of_forall (mul_nonneg (Real.rpow_nonneg (half_pos hc₀).le _) hτ₀n)
        fun j hj ↦ ?_
      have hj_diff : |β_tilde n ω j - β₀ n j| ≤ c₀ / 2 := by
        have := (show |β_tilde n ω j - β₀ n j| ≤ ‖β_tilde n ω - β₀ n‖ by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (β_tilde n ω - β₀ n) j)
        exact this.trans (hnorm.trans hsmn)
      have hj_lo : c₀ / 2 ≤ |β_tilde n ω j| := by
        have htri := abs_sub_abs_le_abs_sub (β₀ n j) (β_tilde n ω j)
        rw [abs_sub_comm] at htri
        linarith [hactn j hj]
      have hrpow_le : (c₀ / 2) ^ γ ≤ |β_tilde n ω j| ^ γ :=
        Real.rpow_le_rpow (half_pos hc₀).le hj_lo hγ.le
      have hrpow_pos : 0 < (c₀ / 2) ^ γ := Real.rpow_pos_of_pos (half_pos hc₀) γ
      rw [adaptiveLassoWeight_apply, Real.rpow_neg (half_pos hc₀).le, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left hτ₀n hrpow_pos hrpow_le
    dsimp only [mem_ofPred_eq] at hω
    rw [Real.norm_of_nonneg (maxActiveWeight_nonneg hτ_nonneg)] at hω
    exact not_lt_of_ge ha_le hω
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans hestn

/-- Inactive-coordinate inverse minimum penalty bound
`b_n^{-1} = O_P(\tau_n^{-1} (p_n / \mu_n)^{\gamma / 2})` for adaptive lasso weights (line 424).
Guarded on `0 < \tau_n` and nonvanishing `\check{\beta}` on inactive coordinates to exclude
division-by-zero artifacts. -/
theorem adaptiveLasso_invMinInactiveWeight_isBigOInProb
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {p s : ℕ → ℕ} {μ τ₀ : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n))}
    (hτ₀ : ∀ᶠ n in atTop, 0 < τ₀ n)
    (hμ : ∀ᶠ n in atTop, 0 < μ n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (h_nz : ∀ᶠ n in atTop, ∀ ω, ∀ j : Fin (p n), j.1 < p n - s n → β_tilde n ω j ≠ 0)
    (h_est : IsBigOInProb P (fun n ω ↦ β_tilde n ω - β₀ n) (fun n ↦ Real.sqrt (p n / μ n))) :
    IsBigOInProb P
      (fun n ω ↦ (minInactiveWeight (p n) (s n)
        (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω)))⁻¹)
      (fun n ↦ (τ₀ n)⁻¹ * ((p n : ℝ) / μ n) ^ (γ / 2)) := by
  rw [isBigOInProb_iff]
  intro ε hε
  obtain ⟨K, hK, hest_ev⟩ := (isBigOInProb_iff.mp h_est) ε hε
  refine ⟨K ^ γ, Real.rpow_pos_of_pos hK γ, ?_⟩
  filter_upwards [hτ₀, hμ, hzero, h_nz, hest_ev] with n hτ₀n hμn hzn _ hestn
  have hsub : {ω | K ^ γ * ((τ₀ n)⁻¹ * ((p n : ℝ) / μ n) ^ (γ / 2)) <
      ‖(minInactiveWeight (p n) (s n) (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω)))⁻¹‖} ⊆
      {ω | K * Real.sqrt ((p n : ℝ) / μ n) < ‖β_tilde n ω - β₀ n‖} := by
    intro ω hω
    by_contra hle
    have hnorm : ‖β_tilde n ω - β₀ n‖ ≤ K * Real.sqrt ((p n : ℝ) / μ n) := not_lt.mp hle
    have hinv_le : (minInactiveWeight (p n) (s n)
          (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω)))⁻¹ ≤
        K ^ γ * ((τ₀ n)⁻¹ * ((p n : ℝ) / μ n) ^ (γ / 2)) := by
      by_cases hsp : s n < p n
      · obtain ⟨j, hj, hmin_eq⟩ :=
          exists_eq_minInactiveWeight (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω)) hsp
        rw [hmin_eq, adaptiveLassoWeight_apply, inv_div]
        have hj_abs : |β_tilde n ω j| ≤ K * Real.sqrt ((p n : ℝ) / μ n) := by
          have h1 : |β_tilde n ω j| = |(β_tilde n ω - β₀ n) j| := by simp [hzn j hj]
          rw [h1]
          exact (show |(β_tilde n ω - β₀ n) j| ≤ ‖β_tilde n ω - β₀ n‖ by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (β_tilde n ω - β₀ n) j).trans hnorm
        have hrpow_le : |β_tilde n ω j| ^ γ ≤ (K * Real.sqrt ((p n : ℝ) / μ n)) ^ γ :=
          Real.rpow_le_rpow (abs_nonneg _) hj_abs hγ.le
        have hrpow_eq : (K * Real.sqrt ((p n : ℝ) / μ n)) ^ γ =
            K ^ γ * ((p n : ℝ) / μ n) ^ (γ / 2) := by
          rw [Real.mul_rpow hK.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
            ← Real.rpow_mul (div_nonneg (Nat.cast_nonneg _) hμn.le)]
          congr 2
          ring
        calc
          |β_tilde n ω j| ^ γ / τ₀ n ≤ (K * Real.sqrt ((p n : ℝ) / μ n)) ^ γ / τ₀ n :=
            div_le_div_of_nonneg_right hrpow_le hτ₀n.le
          _ = K ^ γ * ((τ₀ n)⁻¹ * ((p n : ℝ) / μ n) ^ (γ / 2)) := by
            rw [hrpow_eq, div_eq_mul_inv]; ring
      · have hzero_min : minInactiveWeight (p n) (s n)
            (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω)) = 0 :=
          minInactiveWeight_eq_zero_of_le _ (not_lt.mp hsp)
        rw [hzero_min, inv_zero]
        exact mul_nonneg (Real.rpow_nonneg hK.le _)
          (mul_nonneg (inv_nonneg.mpr hτ₀n.le)
            (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hμn.le) _))
    have hτ_nonneg : ∀ j, 0 ≤ adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω) j := fun j ↦ by
      rw [adaptiveLassoWeight_apply]
      exact div_nonneg hτ₀n.le (Real.rpow_nonneg (abs_nonneg _) _)
    dsimp only [mem_ofPred_eq] at hω
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (minInactiveWeight_nonneg hτ_nonneg))] at hω
    exact not_lt_of_ge hinv_le hω
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans hestn

/-- Adaptive lasso weights verify Condition `(\mathcal{C}.7)` when `\tau_n \sqrt{\mu_n} \to 0`
and `\tau_n \mu_n^{1/4 + 3\gamma/8} \to \infty` (lines 426–430). -/
theorem adaptiveLasso_satisfies_C7
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {p s : ℕ → ℕ} {μ τ₀ : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n))}
    (hs_le : ∀ᶠ n in atTop, s n ≤ p n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (h_nz : ∀ᶠ n in atTop, ∀ ω, ∀ j : Fin (p n), j.1 < p n - s n → β_tilde n ω j ≠ 0)
    (hτ₀ : ∀ᶠ n in atTop, 0 < τ₀ n)
    (hμ : Tendsto μ atTop atTop)
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (h_est : IsBigOInProb P (fun n ω ↦ β_tilde n ω - β₀ n) (fun n ↦ Real.sqrt (p n / μ n)))
    (h_active : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in atTop, ∀ j : Fin (p n),
      p n - s n ≤ j.1 → c₀ ≤ |β₀ n j|)
    (hτ_hi : Tendsto (fun n ↦ τ₀ n * Real.sqrt (μ n)) atTop (𝓝 0))
    (hτ_lo : Tendsto (fun n ↦ τ₀ n * μ n ^ ((1 : ℝ) / 4 + 3 * γ / 8)) atTop atTop) :
    IsLittleOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n)
        (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω)) * Real.sqrt (s n * μ n / p n))
      (fun _ ↦ 1) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | s n < p n ∧ Real.sqrt ((p n : ℝ) ^ 2 / μ n) ≥
        ε * minInactiveWeight (p n) (s n)
          (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω))}) atTop (𝓝 0)) := by
  have hμ_pos : ∀ᶠ n in atTop, 0 < μ n := hμ.eventually_gt_atTop 0
  constructor
  · have ha := adaptiveLasso_maxActiveWeight_isBigOInProb hγ (hτ₀.mono fun _ h ↦ h.le)
      hμ hC5 h_est h_active
    rw [isLittleOInProb_iff]
    intro ε hε
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K, hK, ha_ev⟩ := (isBigOInProb_iff.mp ha) (δ / 2) (half_pos hδ)
    have hτ_small : ∀ᶠ n in atTop, K * (τ₀ n * Real.sqrt (μ n)) < ε :=
      (hτ_hi.const_mul K).eventually (gt_mem_nhds (by simpa using hε))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hs_le.and (hτ₀.and (hμ_pos.and (ha_ev.and hτ_small))))
    refine ⟨N, fun n hn ↦ ?_⟩
    rcases hN n hn with ⟨hsn, hτ₀n, hμn, han, hsm⟩
    have hsub : {ω | ε * (1 : ℝ) ≤
        ‖maxActiveWeight (p n) (s n) (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω)) *
          Real.sqrt (s n * μ n / p n)‖} ⊆
        {ω | K * τ₀ n <
          ‖maxActiveWeight (p n) (s n) (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω))‖} := by
      intro ω hω
      by_contra hle_K
      have h1 : ‖maxActiveWeight (p n) (s n) (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω))‖ ≤
          K * τ₀ n := not_lt.mp hle_K
      have hsqrt_le : Real.sqrt ((s n : ℝ) * μ n / p n) ≤ Real.sqrt (μ n) := by
        refine Real.sqrt_le_sqrt ?_
        by_cases hp0 : p n = 0
        · have hs0 : s n = 0 := by omega
          simp [hp0, hs0, hμn.le]
        · have hp_pos : (0 : ℝ) < p n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
          have hsp : (s n : ℝ) ≤ p n := Nat.cast_le.mpr hsn
          calc
            (s n : ℝ) * μ n / p n ≤ (p n : ℝ) * μ n / p n := by gcongr
            _ = μ n := by field_simp [hp_pos.ne']
      have hprod : ‖maxActiveWeight (p n) (s n) (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω)) *
          Real.sqrt ((s n : ℝ) * μ n / p n)‖ < ε * 1 := by
        rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        calc
          ‖maxActiveWeight (p n) (s n) (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω))‖ *
              Real.sqrt ((s n : ℝ) * μ n / p n) ≤
              (K * τ₀ n) * Real.sqrt (μ n) :=
            mul_le_mul h1 hsqrt_le (Real.sqrt_nonneg _) (mul_nonneg hK.le hτ₀n.le)
          _ = K * (τ₀ n * Real.sqrt (μ n)) := by ring
          _ < ε * 1 := by linarith
      exact not_le_of_gt hprod hω
    have hle : (P n).real {ω | ε * (1 : ℝ) ≤
        ‖maxActiveWeight (p n) (s n) (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω)) *
          Real.sqrt (s n * μ n / p n)‖} ≤ δ / 2 :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans han
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hle.trans_lt (half_lt_self hδ)
  · have hb := adaptiveLasso_invMinInactiveWeight_isBigOInProb hγ hτ₀ hμ_pos hzero h_nz h_est
    intro ε hε
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K, hK, hb_ev⟩ := (isBigOInProb_iff.mp hb) (δ / 2) (half_pos hδ)
    have hC5_le1 : ∀ᶠ n in atTop, (p n : ℝ) ^ 4 / μ n ≤ 1 :=
      hC5.eventually (Iic_mem_nhds zero_lt_one)
    have hμ_ge1 : ∀ᶠ n in atTop, 1 ≤ μ n := hμ.eventually_ge_atTop 1
    have hlo_inv : Tendsto (fun n ↦ (τ₀ n * μ n ^ ((1 : ℝ) / 4 + 3 * γ / 8))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hτ_lo
    have hτ_small : ∀ᶠ n in atTop,
        K * (τ₀ n * μ n ^ ((1 : ℝ) / 4 + 3 * γ / 8))⁻¹ < ε := by
      simpa using (hlo_inv.const_mul K).eventually (gt_mem_nhds (by simpa using hε : K * 0 < ε))
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (h_nz.and (hτ₀.and (hμ_ge1.and (hC5_le1.and (hb_ev.and hτ_small)))))
    refine ⟨N, fun n hn ↦ ?_⟩
    rcases hN n hn with ⟨hnzn, hτ₀n, hμn1, hC5n, hbn, hsm⟩
    have hμn : 0 < μ n := by linarith
    have hp_le_mu : (p n : ℝ) ≤ μ n ^ ((1 : ℝ) / 4) := by
      have hp4 : (p n : ℝ) ^ (4 : ℝ) ≤ μ n := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (div_le_one hμn).mp hC5n
      calc
        (p n : ℝ) = ((p n : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
            Real.rpow_one]
        _ ≤ μ n ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hp4 (by norm_num)
    have hp_pow_le : ((p n : ℝ) / μ n) ^ (γ / 2) * Real.sqrt ((p n : ℝ) ^ 2 / μ n) ≤
        (μ n ^ ((1 : ℝ) / 4 + 3 * γ / 8))⁻¹ := by
      have hp_nonneg : 0 ≤ (p n : ℝ) := Nat.cast_nonneg _
      have hp_rpow : (p n : ℝ) ^ (γ / 2) ≤ μ n ^ (γ / 8) := by
        calc
          (p n : ℝ) ^ (γ / 2) ≤ (μ n ^ ((1 : ℝ) / 4)) ^ (γ / 2) :=
            Real.rpow_le_rpow hp_nonneg hp_le_mu (by positivity)
          _ = μ n ^ (γ / 8) := by
            rw [← Real.rpow_mul hμn.le]
            congr 1
            ring
      have hdiv_rpow : ((p n : ℝ) / μ n) ^ (γ / 2) =
          (p n : ℝ) ^ (γ / 2) * μ n ^ (-(γ / 2)) := by
        rw [Real.div_rpow hp_nonneg hμn.le, div_eq_mul_inv, ← Real.rpow_neg hμn.le]
      have hsqrt_rpow : Real.sqrt ((p n : ℝ) ^ 2 / μ n) = (p n : ℝ) * μ n ^ (-(1 : ℝ) / 2) := by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp_nonneg, div_eq_mul_inv, Real.sqrt_eq_rpow,
          ← Real.rpow_neg hμn.le]
        ring_nf
      rw [hdiv_rpow, hsqrt_rpow, ← Real.rpow_neg hμn.le]
      calc
        (p n : ℝ) ^ (γ / 2) * μ n ^ (-(γ / 2)) * ((p n : ℝ) * μ n ^ (-(1 : ℝ) / 2))
            ≤ μ n ^ (γ / 8) * μ n ^ (-(γ / 2)) * (μ n ^ ((1 : ℝ) / 4) * μ n ^ (-(1 : ℝ) / 2)) := by
              gcongr
        _ = (μ n ^ (γ / 8) * μ n ^ (-(γ / 2))) * (μ n ^ ((1 : ℝ) / 4) * μ n ^ (-(1 : ℝ) / 2)) :=
            by ring
        _ = μ n ^ (γ / 8 + -(γ / 2)) * μ n ^ ((1 : ℝ) / 4 + -(1 : ℝ) / 2) := by
            rw [← Real.rpow_add hμn, ← Real.rpow_add hμn]
        _ = μ n ^ ((γ / 8 + -(γ / 2)) + ((1 : ℝ) / 4 + -(1 : ℝ) / 2)) := by
            rw [← Real.rpow_add hμn]
        _ = μ n ^ (-((1 : ℝ) / 4 + 3 * γ / 8)) := by congr 1; ring
    have hsub : {ω | s n < p n ∧ Real.sqrt ((p n : ℝ) ^ 2 / μ n) ≥
        ε * minInactiveWeight (p n) (s n) (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω))} ⊆
        {ω | K * ((τ₀ n)⁻¹ * ((p n : ℝ) / μ n) ^ (γ / 2)) <
          ‖(minInactiveWeight (p n) (s n)
            (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω)))⁻¹‖} := by
      intro ω ⟨hsp, hge⟩
      by_contra hle_K
      have h1 : ‖(minInactiveWeight (p n) (s n)
            (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω)))⁻¹‖ ≤
          K * ((τ₀ n)⁻¹ * ((p n : ℝ) / μ n) ^ (γ / 2)) := not_lt.mp hle_K
      have hτ_pos : ∀ j : Fin (p n), j.1 < p n - s n →
          0 < adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω) j := fun j hj ↦ by
        rw [adaptiveLassoWeight_apply]
        exact div_pos hτ₀n (Real.rpow_pos_of_pos (abs_pos.mpr (hnzn ω j hj)) _)
      have hb_pos : 0 < minInactiveWeight (p n) (s n)
          (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω)) :=
        minInactiveWeight_pos_of_forall hsp hτ_pos
      have h1' : (minInactiveWeight (p n) (s n)
            (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω)))⁻¹ ≤
          K * ((τ₀ n)⁻¹ * ((p n : ℝ) / μ n) ^ (γ / 2)) := by
        simpa [Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le)] using h1
      have hε_le : ε ≤ Real.sqrt ((p n : ℝ) ^ 2 / μ n) *
          (minInactiveWeight (p n) (s n) (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω)))⁻¹ := by
        have hmul := mul_le_mul_of_nonneg_right hge (inv_nonneg.mpr hb_pos.le)
        rwa [mul_assoc, mul_inv_cancel₀ hb_pos.ne', mul_one] at hmul
      have hcontra : ε < ε :=
        calc
          ε ≤ Real.sqrt ((p n : ℝ) ^ 2 / μ n) *
                (minInactiveWeight (p n) (s n) (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω)))⁻¹ :=
              hε_le
          _ ≤ Real.sqrt ((p n : ℝ) ^ 2 / μ n) *
                (K * ((τ₀ n)⁻¹ * ((p n : ℝ) / μ n) ^ (γ / 2))) :=
              mul_le_mul_of_nonneg_left h1' (Real.sqrt_nonneg _)
          _ = K * (τ₀ n)⁻¹ * (((p n : ℝ) / μ n) ^ (γ / 2) *
                Real.sqrt ((p n : ℝ) ^ 2 / μ n)) := by ring
          _ ≤ K * (τ₀ n)⁻¹ * (μ n ^ ((1 : ℝ) / 4 + 3 * γ / 8))⁻¹ :=
              mul_le_mul_of_nonneg_left hp_pow_le (by positivity)
          _ = K * (τ₀ n * μ n ^ ((1 : ℝ) / 4 + 3 * γ / 8))⁻¹ := by
              rw [mul_inv]; ring
          _ < ε := hsm
      exact lt_irrefl ε hcontra
    have hle : (P n).real {ω | s n < p n ∧ Real.sqrt ((p n : ℝ) ^ 2 / μ n) ≥
        ε * minInactiveWeight (p n) (s n) (adaptiveLassoWeight (τ₀ n) γ (β_tilde n ω))} ≤
        δ / 2 :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans hbn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hle.trans_lt (half_lt_self hδ)

/-- Power-law tuning equivalence `1/2 < 1/4 + 3\gamma/8 ↔ 2/3 < \gamma` (line 430). -/
theorem one_half_lt_quarter_add_three_eighths_iff {γ : ℝ} :
    (1 : ℝ) / 2 < 1 / 4 + 3 * γ / 8 ↔ 2 / 3 < γ := by
  constructor <;> intro h <;> linarith

/-- Power-law adaptive lasso scaling `\tau_n = \mu_n^{-\alpha}` satisfies Condition
`(\mathcal{C}.7)` whenever `1/2 < \alpha < 1/4 + 3\gamma/8` (lines 430–431). -/
theorem adaptiveLasso_power_law_satisfies_C7
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {p s : ℕ → ℕ} {μ : ℕ → ℝ} {γ α : ℝ} (hγ : 0 < γ)
    (hα_lo : (1 : ℝ) / 2 < α) (hα_hi : α < 1 / 4 + 3 * γ / 8)
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n))}
    (hs_le : ∀ᶠ n in atTop, s n ≤ p n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (h_nz : ∀ᶠ n in atTop, ∀ ω, ∀ j : Fin (p n), j.1 < p n - s n → β_tilde n ω j ≠ 0)
    (hμ : Tendsto μ atTop atTop)
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (h_est : IsBigOInProb P (fun n ω ↦ β_tilde n ω - β₀ n) (fun n ↦ Real.sqrt (p n / μ n)))
    (h_active : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in atTop, ∀ j : Fin (p n),
      p n - s n ≤ j.1 → c₀ ≤ |β₀ n j|) :
    IsLittleOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n)
        (adaptiveLassoWeight (μ n ^ (-α)) γ (β_tilde n ω)) * Real.sqrt (s n * μ n / p n))
      (fun _ ↦ 1) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | s n < p n ∧ Real.sqrt ((p n : ℝ) ^ 2 / μ n) ≥
        ε * minInactiveWeight (p n) (s n)
          (adaptiveLassoWeight (μ n ^ (-α)) γ (β_tilde n ω))}) atTop (𝓝 0)) := by
  have hμ_pos : ∀ᶠ n in atTop, 0 < μ n := hμ.eventually_gt_atTop 0
  have hτ₀ : ∀ᶠ n in atTop, 0 < μ n ^ (-α) :=
    hμ_pos.mono fun _ hn ↦ Real.rpow_pos_of_pos hn (-α)
  have hτ_hi : Tendsto (fun n ↦ μ n ^ (-α) * Real.sqrt (μ n)) atTop (𝓝 0) := by
    have heq : (fun n ↦ μ n ^ (-α) * Real.sqrt (μ n)) =ᶠ[atTop]
        fun n ↦ μ n ^ ((1 : ℝ) / 2 - α) := by
      filter_upwards [hμ_pos] with n hn
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn]
      congr 1
      ring
    refine Tendsto.congr' heq.symm ?_
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 / 2 - α))).comp hμ |>.congr'
      (Eventually.of_forall fun _ ↦ by simp [neg_sub])
  have hτ_lo : Tendsto (fun n ↦ μ n ^ (-α) * μ n ^ ((1 : ℝ) / 4 + 3 * γ / 8)) atTop atTop := by
    have heq : (fun n ↦ μ n ^ (-α) * μ n ^ ((1 : ℝ) / 4 + 3 * γ / 8)) =ᶠ[atTop]
        fun n ↦ μ n ^ ((1 : ℝ) / 4 + 3 * γ / 8 - α) := by
      filter_upwards [hμ_pos] with n hn
      rw [← Real.rpow_add hn]
      congr 1
      ring
    refine Tendsto.congr' heq.symm ?_
    exact (tendsto_rpow_atTop (by linarith : 0 < 1 / 4 + 3 * γ / 8 - α)).comp hμ
  exact adaptiveLasso_satisfies_C7 hγ hs_le hzero h_nz hτ₀ hμ hC5 h_est h_active hτ_hi hτ_lo

end Papers.arxiv_2305_13470

end
