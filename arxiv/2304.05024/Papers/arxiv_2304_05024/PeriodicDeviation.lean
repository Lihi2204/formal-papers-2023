module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Kehagias, "On the Nash
   Equilibria of a Simple Discounted Duel", arXiv:2304.05024 (v1),
   https://arxiv.org/abs/2304.05024. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2304_05024.EarlyAndLateEquilibria

/-!
# Section 4.5 (Part 1): Deviation Payoffs and Sign Analysis for Periodic Shooting

This module formalizes the deviation payoff calculations and auxiliary polynomial/exponential sign
analysis in the proof of Proposition 4.5 of Athanasios Kehagias, *On the Nash Equilibria of a Simple
Discounted Duel* (`arXiv:2304.05024v1`):

- Center parameters $\gamma_M = \frac{9}{10}$ (`periodicCenterGamma`),
  $p_M = \frac{1 - e^{-M}}{10}$ (`periodicCenterProb`), and cube neighborhood $I_M$
  (`periodicParamNeighborhood`).
- Deviation payoff $\overline{Q}_1((1,1), \sigma^{CD(K+1)}, \widetilde{\sigma}^{P(M)})$ when
  player $P_1$ first shoots at round $t' = K + 1 \in \{1, \dots, M\}$ during the non-shooting phase
  of period $M + 1$.
- Normalized payoff difference $\delta v_1(\gamma, p_1, p_2)$ (`periodicDeviationDiffP1`) and its
  symmetric counterpart $\delta v_2(\gamma, p_1, p_2)$ (`periodicDeviationDiffP2`).
- Auxiliary functions $f_{M,K,1}(\gamma, p)$ (`periodicAuxF1`), $f_{M,K,2}(\gamma, p)$
  (`periodicAuxF2`), $f_{M,K}(\gamma, p)$ (`periodicAuxF`), $\overline{f}_M(\gamma, p)$
  (`periodicBarF`), $h_1(M)$ (`periodicH1`), and $h_2(M)$ (`periodicH2`), together with the sign
  analysis in Case I ($K \le M - 2$) and Case II ($K = M - 1$).
- Countdown continuation values `periodicCountdownValueP1` and the one-step non-deviation condition
  `oneStep_deviation_le_periodicCountdownValueP1`.
-/

@[expose] public section

namespace Papers.arxiv_2304_05024

open Finset

/-! ## Section 4.5: Deviation Payoffs and Auxiliary Functions for Proposition 4.5 -/

/-- Center discount factor $\gamma_M = \frac{9}{10}$ in Proposition 4.5. -/
noncomputable def periodicCenterGamma : ℝ := 9 / 10

theorem periodicCenterGamma_def : periodicCenterGamma = 9 / 10 := rfl

/-- Center shooting accuracy $p_M = \frac{1 - e^{-M}}{10}$ in Proposition 4.5. -/
noncomputable def periodicCenterProb (M : ℕ) : ℝ :=
  (1 - Real.exp (-(M : ℝ))) / 10

theorem periodicCenterProb_def (M : ℕ) :
    periodicCenterProb M = (1 - Real.exp (-(M : ℝ))) / 10 := rfl

/-- Open cube neighborhood
$I_M = (\gamma_M - \delta_M, \gamma_M + \delta_M) \times (p_M - \delta_M, p_M + \delta_M) \times
(p_M - \delta_M, p_M + \delta_M)$ in Proposition 4.5. -/
def periodicParamNeighborhood (M : ℕ) (δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ∈ Set.Ioo (periodicCenterGamma - δ) (periodicCenterGamma + δ) ∧
       q.2.1 ∈ Set.Ioo (periodicCenterProb M - δ) (periodicCenterProb M + δ) ∧
       q.2.2 ∈ Set.Ioo (periodicCenterProb M - δ) (periodicCenterProb M + δ)}

/-- Expected total payoff $\overline{Q}_1((1,1), \sigma^{CD(K+1)}, \widetilde{\sigma}^{P(M)})$ when
$P_1$ abstains for $K$ rounds and first shoots at round $t' = K + 1 \le M$ against
$\widetilde{\sigma}^{P(M)}$ (Section 4, Proof of Proposition 4.5). -/
theorem expectedPayoff_lateShooting_grimPeriodic_P1 {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    {M K : ℕ} (hK : K < M) :
    expectedPayoff γ p₁ p₂ .P1 .s11
        (lateShootingStrategy (K + 1)) (grimPeriodicShootingStrategy .P2 M) =
      (∑ k ∈ range (K + 1), γ ^ k) +
        γ ^ (K + 1) * (p₁ * (1 / (1 - γ)) + (1 - p₁) * defectingExpectedPayoffP1 γ p₁ p₂) := by
  have hstep :
      ∀ (m : ℕ) (j : ℕ), m + j < M →
        expectedPayoff γ p₁ p₂ .P1 .s11
            (lateShootingStrategy (m + 1))
            (grimScheduleStrategy .P2 (periodicOffsetSchedule M j)) =
          (∑ k ∈ range (m + 1), γ ^ k) +
            γ ^ (m + 1) * (p₁ * (1 / (1 - γ)) + (1 - p₁) * defectingExpectedPayoffP1 γ p₁ p₂) := by
    intro m
    induction m with
    | zero =>
      intro j hj
      rw [zero_add, lateShootingStrategy_one, sum_range_one, pow_zero, pow_one]
      have hfalse : periodicOffsetSchedule M j 1 = false := by
        simp only [periodicOffsetSchedule_def, decide_eq_false_iff_not]
        intro hdvd
        have hpos : 0 < 1 + j := by omega
        have hle := Nat.le_of_dvd hpos hdvd
        omega
      exact expectedPayoff_defecting_grimSchedule_of_false_P1 hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ _ hfalse
    | succ m ih =>
      intro j hj
      have hfalse1 : lateShootingSchedule (m + 1 + 1) 1 = false := by
        simp [lateShootingSchedule_def]
      have hfalse2 : periodicOffsetSchedule M j 1 = false := by
        simp only [periodicOffsetSchedule_def, decide_eq_false_iff_not]
        intro hdvd
        have hpos : 0 < 1 + j := by omega
        have hle := Nat.le_of_dvd hpos hdvd
        omega
      have h := expectedPayoff_schedule_grimSchedule_of_false hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (lateShootingSchedule (m + 1 + 1)) (periodicOffsetSchedule M j) hfalse1 hfalse2
      have hsh1 : (fun t ↦ lateShootingSchedule (m + 1 + 1) (t + 1)) =
          lateShootingSchedule (m + 1) := by
        ext t; simp [lateShootingSchedule_def]
      have hsh2 : (fun t ↦ periodicOffsetSchedule M j (t + 1)) =
          periodicOffsetSchedule M (j + 1) := by
        ext t
        simp only [periodicOffsetSchedule_def]
        have hrew : t + 1 + j = t + (j + 1) := by omega
        rw [hrew]
      rw [lateShootingStrategy_def] at ih ⊢
      rw [hsh1, hsh2] at h
      rw [h, ih (j + 1) (by omega), sum_range_succ' _ (m + 1), pow_zero]
      have hsum : γ * ∑ k ∈ range (m + 1), γ ^ k = ∑ k ∈ range (m + 1), γ ^ (k + 1) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ by rw [pow_succ']
      have hpow :
          γ * (γ ^ (m + 1) * (p₁ * (1 / (1 - γ)) +
            (1 - p₁) * defectingExpectedPayoffP1 γ p₁ p₂)) =
          γ ^ (m + 1 + 1) * (p₁ * (1 / (1 - γ)) +
            (1 - p₁) * defectingExpectedPayoffP1 γ p₁ p₂) := by
        rw [pow_succ' γ (m + 1)]
        ring
      linarith
  exact hstep K 0 (by omega)

/-- Normalized payoff difference $\delta v_1(\gamma, p_1, p_2)$ when $P_1$ deviates by first
shooting at round $K + 1 \in \{1, \dots, M\}$ against $\widetilde{\sigma}^{P(M)}$ (Section 4, Proof
of Proposition 4.5):
$$\delta v_1(\gamma, p_1, p_2) =
\frac{p_2 \gamma^{K+2}\left(-(1-p_1)^2(1-p_2)\gamma^{M+1} + (1-p_1)(1-p_2)\gamma^{M-K} -
\gamma^{M-K-1} + 1 - p_1\right)}{(1 - \gamma^{M+1}(1-p_1)(1-p_2))(1 - \gamma(1-p_1)(1-p_2))}.$$ -/
noncomputable def periodicDeviationDiffP1 (γ p₁ p₂ : ℝ) (M K : ℕ) : ℝ :=
  (p₂ * γ ^ (K + 2) *
    (-(1 - p₁) ^ 2 * (1 - p₂) * γ ^ (M + 1) +
      (1 - p₁) * (1 - p₂) * γ ^ (M - K) -
      γ ^ (M - K - 1) + 1 - p₁)) /
  ((1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂)) * (1 - γ * (1 - p₁) * (1 - p₂)))

theorem periodicDeviationDiffP1_def (γ p₁ p₂ : ℝ) (M K : ℕ) :
    periodicDeviationDiffP1 γ p₁ p₂ M K =
      (p₂ * γ ^ (K + 2) *
        (-(1 - p₁) ^ 2 * (1 - p₂) * γ ^ (M + 1) +
          (1 - p₁) * (1 - p₂) * γ ^ (M - K) -
          γ ^ (M - K - 1) + 1 - p₁)) /
      ((1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂)) * (1 - γ * (1 - p₁) * (1 - p₂))) := rfl

/-- Symmetric normalized payoff difference $\delta v_2(\gamma, p_1, p_2) =
\delta v_1(\gamma, p_2, p_1)$ for player $P_2$ (Section 4, Proof of Proposition 4.5). -/
noncomputable def periodicDeviationDiffP2 (γ p₁ p₂ : ℝ) (M K : ℕ) : ℝ :=
  periodicDeviationDiffP1 γ p₂ p₁ M K

theorem periodicDeviationDiffP2_def (γ p₁ p₂ : ℝ) (M K : ℕ) :
    periodicDeviationDiffP2 γ p₁ p₂ M K =
      periodicDeviationDiffP1 γ p₂ p₁ M K := rfl

/-- Algebraic identity relating $V_1^{P(M)} - V_{1,\mathrm{dev}}(K)$ to
`periodicDeviationDiffP1 γ p₁ p₂ M K`. -/
theorem periodicShootingExpectedPayoffP1_sub_deviation_eq {γ p₁ p₂ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    {M K : ℕ} (hK : K < M) :
    (1 - γ) *
      (periodicShootingExpectedPayoffP1 γ p₁ p₂ M -
        ((∑ k ∈ range (K + 1), γ ^ k) +
          γ ^ (K + 1) * (p₁ * (1 / (1 - γ)) + (1 - p₁) * defectingExpectedPayoffP1 γ p₁ p₂))) =
      periodicDeviationDiffP1 γ p₁ p₂ M K := by
  have hγM₀ : 0 ≤ γ ^ (M + 1) := pow_nonneg hγ₀ (M + 1)
  have hγM₁ : γ ^ (M + 1) < 1 := pow_lt_one₀ hγ₀ hγ₁ (Nat.succ_ne_zero M)
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hden2 : 1 - γ * (1 - p₁) * (1 - p₂) ≠ 0 := by
    simpa using (one_sub_gamma_mul_surv_pos hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      zero_le_one le_rfl zero_le_one le_rfl).ne'
  have hdenM : 1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂) ≠ 0 := by
    simpa using (one_sub_gamma_mul_surv_pos hγM₀ hγM₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      zero_le_one le_rfl zero_le_one le_rfl).ne'
  have hgeom : (1 - γ) * ∑ k ∈ range (K + 1), γ ^ k = 1 - γ ^ (K + 1) := by
    simpa [mul_comm] using geom_sum_mul_neg γ (K + 1)
  have hP :
      (1 - γ) * periodicShootingExpectedPayoffP1 γ p₁ p₂ M =
        (1 - γ ^ (M + 1) * (1 - p₁ * (1 - p₂))) /
          (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂)) := by
    rw [periodicShootingExpectedPayoffP1_def, ← mul_div_assoc, mul_div_mul_left _ _ hden1]
  have hD :
      (1 - γ) * defectingExpectedPayoffP1 γ p₁ p₂ =
        (1 - γ * (1 - p₁ * (1 - p₂))) / (1 - γ * (1 - p₁) * (1 - p₂)) := by
    rw [defectingExpectedPayoffP1_def, ← mul_div_assoc, mul_div_mul_left _ _ hden1]
  have hexpand :
      (1 - γ) *
        (periodicShootingExpectedPayoffP1 γ p₁ p₂ M -
          ((∑ k ∈ range (K + 1), γ ^ k) +
            γ ^ (K + 1) * (p₁ * (1 / (1 - γ)) + (1 - p₁) * defectingExpectedPayoffP1 γ p₁ p₂))) =
      (1 - γ) * periodicShootingExpectedPayoffP1 γ p₁ p₂ M -
        ((1 - γ) * ∑ k ∈ range (K + 1), γ ^ k +
          γ ^ (K + 1) * (p₁ * ((1 - γ) * (1 / (1 - γ))) +
            (1 - p₁) * ((1 - γ) * defectingExpectedPayoffP1 γ p₁ p₂))) := by ring
  rw [hexpand, hP, hgeom, mul_one_div_cancel hden1, mul_one, hD]
  unfold periodicDeviationDiffP1
  rw [eq_div_iff (mul_ne_zero hdenM hden2)]
  have hmul :
      ((1 - γ ^ (M + 1) * (1 - p₁ * (1 - p₂))) / (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂)) -
        (1 - γ ^ (K + 1) +
          γ ^ (K + 1) * (p₁ + (1 - p₁) *
            ((1 - γ * (1 - p₁ * (1 - p₂))) / (1 - γ * (1 - p₁) * (1 - p₂)))))) *
        ((1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂)) * (1 - γ * (1 - p₁) * (1 - p₂))) =
      ((1 - γ ^ (M + 1) * (1 - p₁ * (1 - p₂))) / (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂))) *
        (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂)) * (1 - γ * (1 - p₁) * (1 - p₂)) -
      (1 - γ ^ (K + 1) + γ ^ (K + 1) * p₁) *
        (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂)) * (1 - γ * (1 - p₁) * (1 - p₂)) -
      γ ^ (K + 1) * (1 - p₁) * (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂)) *
        (((1 - γ * (1 - p₁ * (1 - p₂))) / (1 - γ * (1 - p₁) * (1 - p₂))) *
          (1 - γ * (1 - p₁) * (1 - p₂))) := by ring
  rw [hmul, div_mul_cancel₀ _ hdenM, div_mul_cancel₀ _ hden2]
  have hpow1 : γ ^ (K + 2) * γ ^ (M - K) = γ ^ (M + 1) * γ := by
    rw [← pow_add, ← pow_succ]
    congr 1
    omega
  have hpow2 : γ ^ (K + 2) * γ ^ (M - K - 1) = γ ^ (M + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow3 : γ ^ (K + 2) = γ ^ (K + 1) * γ := by rw [pow_succ]
  calc (1 - γ ^ (M + 1) * (1 - p₁ * (1 - p₂))) * (1 - γ * (1 - p₁) * (1 - p₂)) -
        (1 - γ ^ (K + 1) + γ ^ (K + 1) * p₁) *
          (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂)) * (1 - γ * (1 - p₁) * (1 - p₂)) -
        γ ^ (K + 1) * (1 - p₁) * (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂)) *
          (1 - γ * (1 - p₁ * (1 - p₂)))
      = p₂ * (-(1 - p₁) ^ 2 * (1 - p₂) * (γ ^ (K + 1) * γ) * γ ^ (M + 1) +
          (1 - p₁) * (1 - p₂) * (γ ^ (M + 1) * γ) -
          γ ^ (M + 1) +
          (1 - p₁) * (γ ^ (K + 1) * γ)) := by ring
    _ = p₂ * (-(1 - p₁) ^ 2 * (1 - p₂) * γ ^ (K + 2) * γ ^ (M + 1) +
          (1 - p₁) * (1 - p₂) * (γ ^ (K + 2) * γ ^ (M - K)) -
          (γ ^ (K + 2) * γ ^ (M - K - 1)) +
          (1 - p₁) * γ ^ (K + 2)) := by rw [← hpow1, ← hpow2, ← hpow3]
    _ = p₂ * γ ^ (K + 2) *
          (-(1 - p₁) ^ 2 * (1 - p₂) * γ ^ (M + 1) +
            (1 - p₁) * (1 - p₂) * γ ^ (M - K) -
            γ ^ (M - K - 1) + 1 - p₁) := by ring

/-- Normalized payoff difference $(1 - \gamma)(\overline{Q}_1((1,1), \widetilde{\sigma}^{P(M)},
\widetilde{\sigma}^{P(M)}) - \overline{Q}_1((1,1), \sigma^{CD(K+1)}, \widetilde{\sigma}^{P(M)})) =
\delta v_1(\gamma, p_1, p_2)$ (Section 4, Proof of Proposition 4.5). -/
theorem normalizedExpectedPayoff_grimPeriodic_sub_deviation_P1 {γ p₁ p₂ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    {M K : ℕ} (hK : K < M) :
    normalizedExpectedPayoff γ p₁ p₂ .P1 .s11
        (grimPeriodicShootingStrategy .P1 M) (grimPeriodicShootingStrategy .P2 M) -
      normalizedExpectedPayoff γ p₁ p₂ .P1 .s11
        (lateShootingStrategy (K + 1)) (grimPeriodicShootingStrategy .P2 M) =
      periodicDeviationDiffP1 γ p₁ p₂ M K := by
  rw [normalizedExpectedPayoff_def, normalizedExpectedPayoff_def, ← mul_sub]
  have hself :
      expectedPayoff γ p₁ p₂ .P1 .s11
        (grimPeriodicShootingStrategy .P1 M) (grimPeriodicShootingStrategy .P2 M) =
      periodicShootingExpectedPayoffP1 γ p₁ p₂ M := by
    rw [grimPeriodicShootingStrategy_def, grimPeriodicShootingStrategy_def,
      expectedPayoff_grimScheduleStrategy_self]
    exact expectedPayoff_periodicShooting_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ M
  rw [hself, expectedPayoff_lateShooting_grimPeriodic_P1 hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hK]
  exact periodicShootingExpectedPayoffP1_sub_deviation_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hK

/-- First component $f_{M,K,1}(\gamma, p) = (1 - p)^2 \gamma^{M+2} - (1 - p)^3 \gamma^{M+K+3}$ in
the proof of Proposition 4.5. -/
def periodicAuxF1 (M K : ℕ) (γ p : ℝ) : ℝ :=
  (1 - p) ^ 2 * γ ^ (M + 2) - (1 - p) ^ 3 * γ ^ (M + K + 3)

/-- Second component $f_{M,K,2}(\gamma, p) = -\gamma^{M+1} + (1 - p)\gamma^{K+2}$ in the proof of
Proposition 4.5. -/
def periodicAuxF2 (M K : ℕ) (γ p : ℝ) : ℝ :=
  -γ ^ (M + 1) + (1 - p) * γ ^ (K + 2)

/-- Combined sign-determining polynomial
$f_{M,K}(\gamma, p) = -(1 - p)^3 \gamma^{M+K+3} + (1 - p)^2 \gamma^{M+2} - \gamma^{M+1} +
(1 - p)\gamma^{K+2}$ in the proof of Proposition 4.5. -/
def periodicAuxF (M K : ℕ) (γ p : ℝ) : ℝ :=
  -(1 - p) ^ 3 * γ ^ (M + K + 3) + (1 - p) ^ 2 * γ ^ (M + 2) - γ ^ (M + 1) + (1 - p) * γ ^ (K + 2)

/-- Decomposition $f_{M,K}(\gamma, p) = f_{M,K,1}(\gamma, p) + f_{M,K,2}(\gamma, p)$ (Section 4,
Proof of Proposition 4.5). -/
theorem periodicAuxF_eq_add (M K : ℕ) (γ p : ℝ) :
    periodicAuxF M K γ p = periodicAuxF1 M K γ p + periodicAuxF2 M K γ p := by
  unfold periodicAuxF periodicAuxF1 periodicAuxF2
  ring

/-- When $p_1 = p_2 = p$ and $K < M$,
$\delta v_1(\gamma, p, p) = \frac{p \cdot f_{M,K}(\gamma, p)}{(1 - \gamma^{M+1}(1 - p)^2)(1 -
\gamma(1 - p)^2)}$ (Section 4, Proof of Proposition 4.5). -/
theorem periodicDeviationDiffP1_same_prob (γ p : ℝ) {M K : ℕ} (hK : K < M) :
    periodicDeviationDiffP1 γ p p M K =
      (p * periodicAuxF M K γ p) /
        ((1 - γ ^ (M + 1) * (1 - p) ^ 2) * (1 - γ * (1 - p) ^ 2)) := by
  unfold periodicDeviationDiffP1 periodicAuxF
  congr 1
  · have h1 : γ ^ (K + 2) * γ ^ (M + 1) = γ ^ (M + K + 3) := by
      rw [← pow_add]
      congr 1
      omega
    have h2 : γ ^ (K + 2) * γ ^ (M - K) = γ ^ (M + 2) := by
      rw [← pow_add]
      congr 1
      omega
    have h3 : γ ^ (K + 2) * γ ^ (M - K - 1) = γ ^ (M + 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc p * γ ^ (K + 2) *
          (-(1 - p) ^ 2 * (1 - p) * γ ^ (M + 1) +
            (1 - p) * (1 - p) * γ ^ (M - K) -
            γ ^ (M - K - 1) + 1 - p)
        = p * (-(1 - p) ^ 3 * (γ ^ (K + 2) * γ ^ (M + 1)) +
            (1 - p) ^ 2 * (γ ^ (K + 2) * γ ^ (M - K)) -
            (γ ^ (K + 2) * γ ^ (M - K - 1)) +
            (1 - p) * γ ^ (K + 2)) := by ring
      _ = p * (-(1 - p) ^ 3 * γ ^ (M + K + 3) + (1 - p) ^ 2 * γ ^ (M + 2) -
            γ ^ (M + 1) + (1 - p) * γ ^ (K + 2)) := by rw [h1, h2, h3]
  · ring

/-- Positivity of $f_{M,K,1}(\gamma, p)$ for $\gamma \in (0, 1)$ and $p \in (0, 1)$ (Section 4,
Proof of Proposition 4.5, Case I). -/
theorem periodicAuxF1_pos {γ p : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₀ : 0 < p) (hp₁ : p < 1) (M K : ℕ) :
    0 < periodicAuxF1 M K γ p := by
  have hpow : γ ^ (M + K + 3) = γ ^ (M + 2) * γ ^ (K + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hfac :
      periodicAuxF1 M K γ p =
        (1 - p) ^ 2 * γ ^ (M + 2) * (1 - (1 - p) * γ ^ (K + 1)) := by
    unfold periodicAuxF1
    rw [hpow]
    ring
  rw [hfac]
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp₁
  have h1mp_lt : 1 - p < 1 := by linarith
  have hγK_pos : 0 < γ ^ (K + 1) := pow_pos hγ₀ (K + 1)
  have hγK_lt : γ ^ (K + 1) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (Nat.succ_ne_zero K)
  have hprod_lt : (1 - p) * γ ^ (K + 1) < 1 := by nlinarith
  have hsub_pos : 0 < 1 - (1 - p) * γ ^ (K + 1) := sub_pos.mpr hprod_lt
  positivity

/-- Positivity of $f_{M,K,2}(\gamma, p)$ when $\gamma^{M - K - 1} < 1 - p$ and $K < M$ (Section 4,
Proof of Proposition 4.5, Case I). -/
theorem periodicAuxF2_pos {γ p : ℝ} (hγ₀ : 0 < γ) {M K : ℕ} (hK : K < M)
    (hlt : γ ^ (M - K - 1) < 1 - p) :
    0 < periodicAuxF2 M K γ p := by
  have hpow : γ ^ (M + 1) = γ ^ (K + 2) * γ ^ (M - K - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hfac :
      periodicAuxF2 M K γ p = γ ^ (K + 2) * ((1 - p) - γ ^ (M - K - 1)) := by
    unfold periodicAuxF2
    rw [hpow]
    ring
  rw [hfac]
  exact mul_pos (pow_pos hγ₀ (K + 2)) (sub_pos.mpr hlt)

/-- Reduced boundary polynomial
$\overline{f}_M(\gamma, p) = -(1 - p)^3 \gamma^{M+1} + \gamma p^2 - (2\gamma + 1)p + \gamma$ for
Case II ($K = M - 1$) in the proof of Proposition 4.5. -/
def periodicBarF (M : ℕ) (γ p : ℝ) : ℝ :=
  -(1 - p) ^ 3 * γ ^ (M + 1) + γ * p ^ 2 - (2 * γ + 1) * p + γ

/-- Factorization $f_{M, M - 1}(\gamma, p) = \gamma^{M+1} \overline{f}_M(\gamma, p)$ for $M \ge 1$
(Section 4, Proof of Proposition 4.5, Case II). -/
theorem periodicAuxF_pred_eq {M : ℕ} (hM : 1 ≤ M) (γ p : ℝ) :
    periodicAuxF M (M - 1) γ p = γ ^ (M + 1) * periodicBarF M γ p := by
  unfold periodicAuxF periodicBarF
  have h1 : γ ^ (M + (M - 1) + 3) = γ ^ (M + 1) * γ ^ (M + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have h2 : γ ^ (M + 2) = γ ^ (M + 1) * γ := by rw [pow_succ]
  have h3 : M - 1 + 2 = M + 1 := by omega
  rw [h1, h2, h3]
  ring

/-- Function $h_1(M) = \overline{f}_M(\gamma_M, p_M)$ in the proof of Proposition 4.5:
$$h_1(M) = -\frac{(9 + e^{-M})^3 (9/10)^{M+1}}{1000} + \frac{9(1 - e^{-M})^2}{1000} +
\frac{31}{50} + \frac{7 e^{-M}}{25}.$$ -/
noncomputable def periodicH1 (M : ℕ) : ℝ :=
  -((9 + Real.exp (-(M : ℝ))) ^ 3 * (9 / 10 : ℝ) ^ (M + 1)) / 1000 +
    9 * (1 - Real.exp (-(M : ℝ))) ^ 2 / 1000 + 31 / 50 +
    7 * Real.exp (-(M : ℝ)) / 25

/-- Lower bounding sequence $h_2(M) = -\frac{(9 + e^{-M})^3 (9/10)^{M+1}}{1000} + \frac{31}{50}$ in
the proof of Proposition 4.5. -/
noncomputable def periodicH2 (M : ℕ) : ℝ :=
  -((9 + Real.exp (-(M : ℝ))) ^ 3 * (9 / 10 : ℝ) ^ (M + 1)) / 1000 + 31 / 50

/-- Evaluation identity $\overline{f}_M(\gamma_M, p_M) = h_1(M)$ (Section 4, Proof of Proposition
4.5, Case II). -/
theorem periodicBarF_center_eq_periodicH1 (M : ℕ) :
    periodicBarF M periodicCenterGamma (periodicCenterProb M) = periodicH1 M := by
  unfold periodicBarF periodicCenterGamma periodicCenterProb periodicH1
  ring

/-- Strict inequality $h_2(M) < h_1(M)$ for all $M \in \mathbb{N}$ (Section 4, Proof of Proposition
4.5, Case II). -/
theorem periodicH2_lt_periodicH1 (M : ℕ) :
    periodicH2 M < periodicH1 M := by
  unfold periodicH1 periodicH2
  have hexp : 0 < Real.exp (-(M : ℝ)) := Real.exp_pos _
  have hsq : 0 ≤ 9 * (1 - Real.exp (-(M : ℝ))) ^ 2 / 1000 := by positivity
  linarith

/-- Strict monotonicity of $h_2(M)$: for $M_1 < M_2$, $h_2(M_1) < h_2(M_2)$ (Section 4, Proof of
Proposition 4.5, Case II). -/
theorem periodicH2_strictMono : StrictMono periodicH2 := by
  refine strictMono_nat_of_lt_succ fun M ↦ ?_
  unfold periodicH2
  have hexp_lt : Real.exp (-((M + 1 : ℕ) : ℝ)) < Real.exp (-(M : ℝ)) := by
    refine Real.exp_lt_exp.mpr ?_
    push_cast
    linarith
  have hexp_pos : 0 < Real.exp (-((M + 1 : ℕ) : ℝ)) := Real.exp_pos _
  have hbase_lt :
      (9 + Real.exp (-((M + 1 : ℕ) : ℝ))) ^ 3 < (9 + Real.exp (-(M : ℝ))) ^ 3 := by
    exact pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  have hpow_lt : (9 / 10 : ℝ) ^ (M + 1 + 1) < (9 / 10 : ℝ) ^ (M + 1) := by
    rw [pow_succ]
    have hpos : 0 < (9 / 10 : ℝ) ^ (M + 1) := by positivity
    linarith
  have hbase_pos : 0 < (9 + Real.exp (-((M + 1 : ℕ) : ℝ))) ^ 3 := by positivity
  have hpow_pos : 0 < (9 / 10 : ℝ) ^ (M + 1 + 1) := by positivity
  have hprod_lt :
      (9 + Real.exp (-((M + 1 : ℕ) : ℝ))) ^ 3 * (9 / 10 : ℝ) ^ (M + 1 + 1) <
        (9 + Real.exp (-(M : ℝ))) ^ 3 * (9 / 10 : ℝ) ^ (M + 1) :=
    mul_lt_mul'' hbase_lt hpow_lt hbase_pos.le hpow_pos.le
  linarith

/-- Rational bounds $\frac{1}{4} < e^{-1} < \frac{1}{2}$ from $1 + x < e^x$. -/
private theorem exp_neg_one_bounds :
    (1 / 4 : ℝ) < Real.exp (-1) ∧ Real.exp (-1) < 1 / 2 := by
  constructor
  · have hhalf : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
    have hsq : (1 / 2 : ℝ) * (1 / 2) < Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) :=
      mul_lt_mul'' hhalf hhalf (by norm_num) (by norm_num)
    rw [← Real.exp_add] at hsq
    norm_num at hsq
    exact hsq
  · have htwo : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) htwo

/-- Positivity $h_1(1) > 0$ (Section 4, Proof of Proposition 4.5, Case II). -/
theorem periodicH1_one_pos : 0 < periodicH1 1 := by
  rw [← periodicBarF_center_eq_periodicH1 1]
  unfold periodicBarF periodicCenterGamma periodicCenterProb
  push_cast
  set E := Real.exp (-1)
  have hE : (1 / 4 : ℝ) < E ∧ E < 1 / 2 := exp_neg_one_bounds
  have hfac :
      -(1 - (1 - E) / 10) ^ 3 * (9 / 10 : ℝ) ^ (1 + 1) +
        9 / 10 * ((1 - E) / 10) ^ 2 - (2 * (9 / 10) + 1) * ((1 - E) / 10) + 9 / 10 =
      (9 * (9 + E) ^ 2 * (19 - 9 * E) - 10000 * (1 - E)) / 100000 := by
    ring
  rw [hfac]
  refine div_pos ?_ (by norm_num)
  have h1 : (9 : ℝ) ^ 2 < (9 + E) ^ 2 := by nlinarith
  have h2 : (29 / 2 : ℝ) < 19 - 9 * E := by linarith
  have h3 : 10000 * (1 - E) < 7500 := by linarith
  nlinarith

/-- Positivity $h_2(2) > 0$ (Section 4, Proof of Proposition 4.5, Case II). -/
theorem periodicH2_two_pos : 0 < periodicH2 2 := by
  unfold periodicH2
  have hE1 : Real.exp (-1) < 1 / 2 := exp_neg_one_bounds.2
  have hE1_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hE2_eq : Real.exp (-((2 : ℕ) : ℝ)) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  have hE2 : Real.exp (-((2 : ℕ) : ℝ)) < 1 / 4 := by
    rw [hE2_eq]
    nlinarith
  have hE2_pos : 0 < Real.exp (-((2 : ℕ) : ℝ)) := Real.exp_pos _
  have hcube : (9 + Real.exp (-((2 : ℕ) : ℝ))) ^ 3 < (37 / 4 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  linarith

/-- Positivity $\overline{f}_M(\gamma_M, p_M) = h_1(M) > 0$ for all $M \ge 1$ (Section 4, Proof of
Proposition 4.5, Case II). -/
theorem periodicH1_pos {M : ℕ} (hM : 1 ≤ M) : 0 < periodicH1 M := by
  rcases eq_or_lt_of_le hM with rfl | hM2
  · exact periodicH1_one_pos
  · have h2le : 2 ≤ M := hM2
    have h2 : periodicH2 2 ≤ periodicH2 M := periodicH2_strictMono.monotone h2le
    exact (periodicH2_two_pos.trans_le h2).trans (periodicH2_lt_periodicH1 M)

/-- For every $M \ge 1$ and every $K < M$, $f_{M,K}(\gamma_M, p_M) > 0$ (Section 4, Proof of
Proposition 4.5). -/
theorem periodicAuxF_center_pos {M K : ℕ} (hK : K < M) :
    0 < periodicAuxF M K periodicCenterGamma (periodicCenterProb M) := by
  have hM : 1 ≤ M := by omega
  have hγ₀ : 0 < periodicCenterGamma := by unfold periodicCenterGamma; norm_num
  have hγ₁ : periodicCenterGamma < 1 := by unfold periodicCenterGamma; norm_num
  have hexp_pos : 0 < Real.exp (-(M : ℝ)) := Real.exp_pos _
  have hexp_lt : Real.exp (-(M : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    linarith
  have hp₀ : 0 < periodicCenterProb M := by
    unfold periodicCenterProb
    linarith
  have hp₁ : periodicCenterProb M < 1 := by
    unfold periodicCenterProb
    linarith
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hK) with rfl | hK_lt
  · rw [periodicAuxF_pred_eq hM, periodicBarF_center_eq_periodicH1]
    exact mul_pos (pow_pos hγ₀ (M + 1)) (periodicH1_pos hM)
  · rw [periodicAuxF_eq_add]
    refine add_pos (periodicAuxF1_pos hγ₀ hγ₁ hp₀ hp₁ M K)
      (periodicAuxF2_pos hγ₀ hK ?_)
    have hm_pos : 1 ≤ M - K - 1 := by omega
    have hpow_le : periodicCenterGamma ^ (M - K - 1) ≤ periodicCenterGamma ^ 1 :=
      pow_le_pow_of_le_one hγ₀.le hγ₁.le hm_pos
    rw [pow_one] at hpow_le
    have hlt : periodicCenterGamma < 1 - periodicCenterProb M := by
      unfold periodicCenterGamma periodicCenterProb
      linarith
    exact hpow_le.trans_lt hlt

/-- For every $M \ge 1$ and every $K < M$, $\delta v_1(\gamma_M, p_M, p_M) > 0$ (Section 4, Proof of
Proposition 4.5). -/
theorem periodicDeviationDiffP1_center_pos {M K : ℕ} (hK : K < M) :
    0 < periodicDeviationDiffP1 periodicCenterGamma
      (periodicCenterProb M) (periodicCenterProb M) M K := by
  have hM : 1 ≤ M := by omega
  rw [periodicDeviationDiffP1_same_prob _ _ hK]
  have hγ₀ : 0 < periodicCenterGamma := by unfold periodicCenterGamma; norm_num
  have hγ₁ : periodicCenterGamma < 1 := by unfold periodicCenterGamma; norm_num
  have hexp_pos : 0 < Real.exp (-(M : ℝ)) := Real.exp_pos _
  have hexp_lt : Real.exp (-(M : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    linarith
  have hp₀ : 0 < periodicCenterProb M := by unfold periodicCenterProb; linarith
  have hp₁ : periodicCenterProb M < 1 := by unfold periodicCenterProb; linarith
  have hγM₀ : 0 ≤ periodicCenterGamma ^ (M + 1) := pow_nonneg hγ₀.le (M + 1)
  have hγM₁ : periodicCenterGamma ^ (M + 1) < 1 :=
    pow_lt_one₀ hγ₀.le hγ₁ (Nat.succ_ne_zero M)
  have hden1 : 0 < 1 - periodicCenterGamma ^ (M + 1) * (1 - periodicCenterProb M) ^ 2 := by
    have h := one_sub_gamma_mul_surv_pos hγM₀ hγM₁ hp₀.le hp₁.le hp₀.le hp₁.le
      zero_le_one le_rfl zero_le_one le_rfl
    linarith [show 1 - periodicCenterGamma ^ (M + 1) * (1 - periodicCenterProb M) ^ 2 =
      1 - periodicCenterGamma ^ (M + 1) * (1 - periodicCenterProb M * 1) *
        (1 - periodicCenterProb M * 1) by ring]
  have hden2 : 0 < 1 - periodicCenterGamma * (1 - periodicCenterProb M) ^ 2 := by
    have h := one_sub_gamma_mul_surv_pos hγ₀.le hγ₁ hp₀.le hp₁.le hp₀.le hp₁.le
      zero_le_one le_rfl zero_le_one le_rfl
    linarith [show 1 - periodicCenterGamma * (1 - periodicCenterProb M) ^ 2 =
      1 - periodicCenterGamma * (1 - periodicCenterProb M * 1) *
        (1 - periodicCenterProb M * 1) by ring]
  exact div_pos (mul_pos hp₀ (periodicAuxF_center_pos hK)) (mul_pos hden1 hden2)

/-! ## Countdown Continuation Values for $(\widetilde{\sigma}^{P(M)},
\widetilde{\sigma}^{P(M)})$ -/

/-- Continuation value $W_m$ for player $P_1$ under $(\widetilde{\sigma}^{P(M)},
\widetilde{\sigma}^{P(M)})$ when $m \in \{0, \dots, M\}$ non-shooting turns remain before the next
scheduled shooting turn. -/
noncomputable def periodicCountdownValueP1 (γ p₁ p₂ : ℝ) (M m : ℕ) : ℝ :=
  (∑ k ∈ range m, γ ^ k) +
    γ ^ m * (1 + γ * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
      (1 - p₁) * (1 - p₂) * periodicShootingExpectedPayoffP1 γ p₁ p₂ M))

theorem periodicCountdownValueP1_zero (γ p₁ p₂ : ℝ) (M : ℕ) :
    periodicCountdownValueP1 γ p₁ p₂ M 0 =
      1 + γ * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
        (1 - p₁) * (1 - p₂) * periodicShootingExpectedPayoffP1 γ p₁ p₂ M) := by
  simp [periodicCountdownValueP1]

theorem periodicCountdownValueP1_succ (γ p₁ p₂ : ℝ) (M m : ℕ) :
    periodicCountdownValueP1 γ p₁ p₂ M (m + 1) =
      1 + γ * periodicCountdownValueP1 γ p₁ p₂ M m := by
  unfold periodicCountdownValueP1
  rw [sum_range_succ' _ m, pow_zero]
  have hsum : γ * ∑ k ∈ range m, γ ^ k = ∑ k ∈ range m, γ ^ (k + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ by rw [pow_succ']
  have hpow :
      γ * (γ ^ m * (1 + γ * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
        (1 - p₁) * (1 - p₂) * periodicShootingExpectedPayoffP1 γ p₁ p₂ M))) =
      γ ^ (m + 1) * (1 + γ * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
        (1 - p₁) * (1 - p₂) * periodicShootingExpectedPayoffP1 γ p₁ p₂ M)) := by
    rw [pow_succ' γ m]
    ring
  linarith

theorem periodicCountdownValueP1_self {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (M : ℕ) :
    periodicCountdownValueP1 γ p₁ p₂ M M = periodicShootingExpectedPayoffP1 γ p₁ p₂ M := by
  unfold periodicCountdownValueP1
  have hbell := expectedPayoff_periodicShooting_bellman hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ M
  rw [expectedPayoff_periodicShooting_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ M] at hbell
  nth_rw 2 [hbell]
  rw [sum_range_succ, pow_succ]
  ring

/-- Inequality $V_1^D \le V_1^{P(M)}$ for $\gamma \in [0, 1)$ and $p_1, p_2 \in [0, 1]$. -/
theorem defectingExpectedPayoffP1_le_periodicShootingExpectedPayoffP1 {γ p₁ p₂ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (M : ℕ) :
    defectingExpectedPayoffP1 γ p₁ p₂ ≤ periodicShootingExpectedPayoffP1 γ p₁ p₂ M := by
  have hγM₀ : 0 ≤ γ ^ (M + 1) := pow_nonneg hγ₀ (M + 1)
  have hγM₁ : γ ^ (M + 1) < 1 := pow_lt_one₀ hγ₀ hγ₁ (Nat.succ_ne_zero M)
  have hden1 : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hden2 : 0 < 1 - γ * (1 - p₁) * (1 - p₂) := by
    simpa using one_sub_gamma_mul_surv_pos hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      zero_le_one le_rfl zero_le_one le_rfl
  have hdenM : 0 < 1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂) := by
    simpa using one_sub_gamma_mul_surv_pos hγM₀ hγM₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      zero_le_one le_rfl zero_le_one le_rfl
  have hdiff :
      periodicShootingExpectedPayoffP1 γ p₁ p₂ M - defectingExpectedPayoffP1 γ p₁ p₂ =
        (γ - γ ^ (M + 1)) * p₂ /
          ((1 - γ) * (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂)) *
            (1 - γ * (1 - p₁) * (1 - p₂))) := by
    rw [periodicShootingExpectedPayoffP1_def, defectingExpectedPayoffP1_def]
    have hd1 : 1 - γ ≠ 0 := hden1.ne'
    have hd2 : 1 - γ * (1 - p₁) * (1 - p₂) ≠ 0 := hden2.ne'
    have hdM : 1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂) ≠ 0 := hdenM.ne'
    rw [div_sub_div _ _ (mul_ne_zero hd1 hdM) (mul_ne_zero hd1 hd2)]
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero hd1 hdM) (mul_ne_zero hd1 hd2))]
    have hmul :
        ((γ - γ ^ (M + 1)) * p₂ /
          ((1 - γ) * (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂)) *
            (1 - γ * (1 - p₁) * (1 - p₂)))) *
          ((1 - γ) * (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂)) *
            ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))) =
        (((γ - γ ^ (M + 1)) * p₂ /
          ((1 - γ) * (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂)) *
            (1 - γ * (1 - p₁) * (1 - p₂)))) *
          ((1 - γ) * (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂)) *
            (1 - γ * (1 - p₁) * (1 - p₂)))) * (1 - γ) := by ring
    rw [hmul, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hd1 hdM) hd2)]
    ring
  have hpow_le : γ ^ (M + 1) ≤ γ ^ 1 :=
    pow_le_pow_of_le_one hγ₀ hγ₁.le (Nat.le_add_left 1 M)
  rw [pow_one] at hpow_le
  have hnonneg :
      0 ≤ (γ - γ ^ (M + 1)) * p₂ /
        ((1 - γ) * (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂)) *
          (1 - γ * (1 - p₁) * (1 - p₂))) := by
    refine div_nonneg (mul_nonneg (sub_nonneg.mpr hpow_le) hp₂₀) ?_
    positivity
  linarith

/-- Whenever $\delta v_1(\gamma, p_1, p_2, M, K) \ge 0$ for $K = M - (m + 1)$ with $m < M$,
abstaining at countdown $m + 1$ dominates shooting against $\widetilde{\sigma}^{P(M)}$. -/
theorem oneStep_deviation_le_periodicCountdownValueP1 {γ p₁ p₂ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    {M m : ℕ} (hm : m < M)
    (hδ : 0 ≤ periodicDeviationDiffP1 γ p₁ p₂ M (M - (m + 1))) :
    p₁ * (1 / (1 - γ)) + (1 - p₁) * defectingExpectedPayoffP1 γ p₁ p₂ ≤
      periodicCountdownValueP1 γ p₁ p₂ M m := by
  set K := M - (m + 1)
  have hK : K < M := by omega
  have hrel :
      periodicShootingExpectedPayoffP1 γ p₁ p₂ M -
        ((∑ k ∈ range (K + 1), γ ^ k) +
          γ ^ (K + 1) * (p₁ * (1 / (1 - γ)) + (1 - p₁) * defectingExpectedPayoffP1 γ p₁ p₂)) =
      γ ^ (K + 1) *
        (periodicCountdownValueP1 γ p₁ p₂ M m -
          (p₁ * (1 / (1 - γ)) + (1 - p₁) * defectingExpectedPayoffP1 γ p₁ p₂)) := by
    rw [← periodicCountdownValueP1_self hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ M]
    have hsplit :
        ∀ (j : ℕ),
          periodicCountdownValueP1 γ p₁ p₂ M (j + m) =
            (∑ k ∈ range j, γ ^ k) +
              γ ^ j * periodicCountdownValueP1 γ p₁ p₂ M m := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.succ_add, periodicCountdownValueP1_succ, ih, sum_range_succ' _ j, pow_zero]
        have hsum : γ * ∑ k ∈ range j, γ ^ k = ∑ k ∈ range j, γ ^ (k + 1) := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ ↦ by rw [pow_succ']
        have hpow :
            γ * (γ ^ j * periodicCountdownValueP1 γ p₁ p₂ M m) =
              γ ^ (j + 1) * periodicCountdownValueP1 γ p₁ p₂ M m := by
          rw [pow_succ' γ j]
          ring
        linarith
    have hKm : K + 1 + m = M := by omega
    nth_rw 2 [← hKm]
    rw [hsplit (K + 1)]
    ring
  have hident := periodicShootingExpectedPayoffP1_sub_deviation_eq
    hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hK
  rw [hrel] at hident
  have hpos : 0 < (1 - γ) * γ ^ (K + 1) := mul_pos (sub_pos.mpr hγ₁) (pow_pos hγ₀ (K + 1))
  have hprod :
      0 ≤ ((1 - γ) * γ ^ (K + 1)) *
        (periodicCountdownValueP1 γ p₁ p₂ M m -
          (p₁ * (1 / (1 - γ)) + (1 - p₁) * defectingExpectedPayoffP1 γ p₁ p₂)) := by
    linarith
  have hsub :
      0 ≤ periodicCountdownValueP1 γ p₁ p₂ M m -
        (p₁ * (1 / (1 - γ)) + (1 - p₁) * defectingExpectedPayoffP1 γ p₁ p₂) :=
    nonneg_of_mul_nonneg_right hprod hpos
  linarith

end Papers.arxiv_2304_05024
