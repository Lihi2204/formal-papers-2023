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

public import Papers.arxiv_2304_05024.PeriodicDeviation

/-!
# Section 4.5 (Part 2): Proposition 4.5 — The Grim-Periodic-Shooting Nash Equilibrium

This module completes the proof of Proposition 4.5 of Athanasios Kehagias, *On the Nash Equilibria
of a Simple Discounted Duel* (`arXiv:2304.05024v1`):

- `expectedPayoff_P1_le_grimPeriodicShooting` and `expectedPayoff_P2_le_grimPeriodicShooting`:
  dynamic-programming verification that no admissible history-dependent strategy $\sigma \in \Sigma$
  can improve upon $\widetilde{\sigma}^{P(M)}$ when the one-shot deviation differences
  $\delta v_1(\gamma, p_1, p_2, M, K)$ and $\delta v_2(\gamma, p_1, p_2, M, K)$ are nonnegative for
  all $K \in \{0, \dots, M - 1\}$.
- `isDuelNashEquilibrium_grimPeriodicShooting`: sufficient condition for
  $(\widetilde{\sigma}^{P(M)}, \widetilde{\sigma}^{P(M)})$ to be a Nash equilibrium in
  $\Sigma \times \Sigma$.
- **Proposition 4.5** (`exists_delta_isDuelNashEquilibrium_grimPeriodicShooting`): for every
  $M \ge 1$, there exists $\delta_M > 0$ such that for every $(\gamma, p_1, p_2) \in I_M$,
  $(\widetilde{\sigma}^{P(M)}, \widetilde{\sigma}^{P(M)})$ is a Nash equilibrium of
  $\Gamma((1,1), \gamma, \mathbf{p})$.
-/

@[expose] public section

namespace Papers.arxiv_2304_05024

open Finset

/-! ## Dynamic Programming Verification of Proposition 4.5 -/

@[simp]
theorem jointActionFF_app (n : Player) : jointActionFF n = false := rfl

@[simp]
theorem jointActionTT_app (n : Player) : jointActionTT n = true := rfl

@[simp]
theorem jointActionTF_P1 : jointActionTF .P1 = true := rfl

@[simp]
theorem jointActionTF_P2 : jointActionTF .P2 = false := rfl

@[simp]
theorem jointActionFT_P1 : jointActionFT .P1 = false := rfl

@[simp]
theorem jointActionFT_P2 : jointActionFT .P2 = true := rfl

private theorem periodicOffsetSchedule_shift_M (M : ℕ) :
    (fun t ↦ periodicOffsetSchedule M M (t + 1)) = periodicOffsetSchedule M 0 := by
  ext t
  simp only [periodicOffsetSchedule_def, Nat.add_zero, decide_eq_decide]
  have hrew : t + 1 + M = t + (M + 1) := by omega
  rw [hrew, Nat.dvd_add_self_right]

private theorem periodicOffsetSchedule_countdown_one_false {M m : ℕ} (hm : m + 1 ≤ M) :
    periodicOffsetSchedule M (M - (m + 1)) 1 = false := by
  simp only [periodicOffsetSchedule_def, decide_eq_false_iff_not]
  intro hdvd
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

private theorem periodicOffsetSchedule_shift_countdown {M m : ℕ} (hm : m + 1 ≤ M) :
    (fun t ↦ periodicOffsetSchedule M (M - (m + 1)) (t + 1)) =
      periodicOffsetSchedule M (M - m) := by
  ext t
  simp only [periodicOffsetSchedule_def]
  have hrew : t + 1 + (M - (m + 1)) = t + (M - m) := by omega
  rw [hrew]

private theorem periodicShooting_step0_bound {γ p₁ p₂ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (M : ℕ) :
    (1 - p₂) * defectingExpectedPayoffP1 γ p₁ p₂ ≤
      p₁ * (1 - p₂) * (1 / (1 - γ)) +
        (1 - p₁) * (1 - p₂) * periodicShootingExpectedPayoffP1 γ p₁ p₂ M := by
  have h1 := defectingExpectedPayoffP1_le_periodicShootingExpectedPayoffP1
    hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ M
  have h2 : periodicShootingExpectedPayoffP1 γ p₁ p₂ M ≤ 1 / (1 - γ) := by
    rw [← expectedPayoff_periodicShooting_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ M]
    exact expectedPayoff_s11_le_inv_one_sub hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1
      (isAdmissibleStrategy_periodicShooting M) (isAdmissibleStrategy_periodicShooting M)
  have : 0 ≤ (1 - p₂) * (p₁ * (1 / (1 - γ) - periodicShootingExpectedPayoffP1 γ p₁ p₂ M) +
      (periodicShootingExpectedPayoffP1 γ p₁ p₂ M - defectingExpectedPayoffP1 γ p₁ p₂)) :=
    mul_nonneg (sub_nonneg.mpr hp₂₁)
      (add_nonneg (mul_nonneg hp₁₀ (sub_nonneg.mpr h2)) (sub_nonneg.mpr h1))
  linarith

/-- Against $\widetilde{\sigma}^{P(M)}$, no admissible strategy $\sigma_1 \in \Sigma$ yields more
than $V_1^{P(M)}$ whenever $\delta v_1(\gamma, p_1, p_2, M, K) \ge 0$ for all $K < M$. -/
theorem expectedPayoff_P1_le_grimPeriodicShooting {γ p₁ p₂ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (M : ℕ) (hδ : ∀ K < M, 0 ≤ periodicDeviationDiffP1 γ p₁ p₂ M K)
    {σ₁ : Strategy} (hσ₁ : IsAdmissibleStrategy σ₁) :
    expectedPayoff γ p₁ p₂ .P1 .s11 σ₁ (grimPeriodicShootingStrategy .P2 M) ≤
      periodicShootingExpectedPayoffP1 γ p₁ p₂ M := by
  let C : ℝ := (1 - γ)⁻¹ * (1 / (1 - γ))
  have hC : 0 ≤ C :=
    mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le))
      (div_nonneg zero_le_one (sub_nonneg.mpr hγ₁.le))
  -- Step A: one-step contraction at the shooting turn m = 0
  have hshoot_step :
      ∀ {B : ℝ}, 0 ≤ B →
        (∀ {τ₁ : Strategy}, IsAdmissibleStrategy τ₁ →
          expectedPayoff γ p₁ p₂ .P1 .s11 τ₁ (grimPeriodicShootingStrategy .P2 M) ≤
            periodicShootingExpectedPayoffP1 γ p₁ p₂ M + B) →
        ∀ {τ₁ : Strategy}, IsAdmissibleStrategy τ₁ →
          expectedPayoff γ p₁ p₂ .P1 .s11 τ₁
            (grimScheduleStrategy .P2 (periodicOffsetSchedule M M)) ≤
            periodicCountdownValueP1 γ p₁ p₂ M 0 + γ * B := by
    intro B hB hIH τ₁ hτ₁
    have h₂ := isAdmissibleStrategy_grimScheduleStrategy .P2 (periodicOffsetSchedule M M)
    rw [expectedPayoff_s11_eq hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1 hτ₁ h₂]
    set x := τ₁ (FiniteHistory.initial .s11)
    have hx : 0 ≤ x ∧ x ≤ 1 := hτ₁.1 (FiniteHistory.initial .s11)
    have htrue : periodicOffsetSchedule M M 1 = true := by
      simp [periodicOffsetSchedule_def, Nat.add_comm]
    have hinit2 :
        grimScheduleStrategy .P2 (periodicOffsetSchedule M M) (FiniteHistory.initial .s11) = 1 := by
      rw [grimScheduleStrategy_initial_s11, htrue]; rfl
    simp only [hinit2, stagePayoff_s10_P1, stagePayoff_s01_P1, mul_zero, add_zero]
    have hle_tt :
        expectedPayoff γ p₁ p₂ .P1 .s11
          (shiftStrategy τ₁ .s11 jointActionTT)
          (shiftStrategy (grimScheduleStrategy .P2 (periodicOffsetSchedule M M))
            .s11 jointActionTT) ≤
        periodicShootingExpectedPayoffP1 γ p₁ p₂ M + B := by
      have hsh :
          shiftStrategy (grimScheduleStrategy .P2 (periodicOffsetSchedule M M))
            .s11 jointActionTT =
          grimPeriodicShootingStrategy .P2 M := by
        rw [grimPeriodicShootingStrategy_def]
        rw [shift_grimScheduleStrategy_of_eq .P2 (periodicOffsetSchedule M M) .s11 jointActionTT
          (by simp [htrue]), periodicOffsetSchedule_shift_M]
      rw [hsh]
      exact hIH (hτ₁.shift .s11 jointActionTT)
    have hle_ft :
        expectedPayoff γ p₁ p₂ .P1 .s11
          (shiftStrategy τ₁ .s11 jointActionFT)
          (shiftStrategy (grimScheduleStrategy .P2 (periodicOffsetSchedule M M))
            .s11 jointActionFT) ≤
        defectingExpectedPayoffP1 γ p₁ p₂ := by
      rw [shift_grimScheduleStrategy_of_ne .P2 (periodicOffsetSchedule M M) .s11 jointActionFT
        (by simp [htrue])]
      exact expectedPayoff_P1_le_defecting hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (hτ₁.shift .s11 jointActionFT)
    have hsum_le :
        ∑ f : Player → Bool,
          jointActionProb x 1 f *
            (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
              transitionProb p₁ p₂ .s11 f .s11 *
                expectedPayoff γ p₁ p₂ .P1 .s11
                  (shiftStrategy τ₁ .s11 f)
                  (shiftStrategy (grimScheduleStrategy .P2 (periodicOffsetSchedule M M)) .s11 f)) ≤
        x * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
          (1 - p₁) * (1 - p₂) * (periodicShootingExpectedPayoffP1 γ p₁ p₂ M + B)) +
        (1 - x) * ((1 - p₂) * defectingExpectedPayoffP1 γ p₁ p₂) := by
      rw [sum_jointAction]
      simp only [jointActionProb_def, actionProb_def, transitionProb_def,
        jointActionFF_app, jointActionTT_app, jointActionTF_P1, jointActionTF_P2,
        jointActionFT_P1, jointActionFT_P2, Bool.false_eq_true, ↓reduceIte]
      have hp1' : 0 ≤ 1 - p₁ := sub_nonneg.mpr hp₁₁
      have hp2' : 0 ≤ 1 - p₂ := sub_nonneg.mpr hp₂₁
      have hx' : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
      have h1' := mul_nonneg (mul_nonneg hx.1 (mul_nonneg hp1' hp2')) (sub_nonneg.mpr hle_tt)
      have h2' := mul_nonneg (mul_nonneg hx' hp2') (sub_nonneg.mpr hle_ft)
      linarith
    have h3 := periodicShooting_step0_bound hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ M
    have hB_coeff : x * (1 - p₁) * (1 - p₂) ≤ 1 := by
      have : 0 ≤ 1 - p₁ := sub_nonneg.mpr hp₁₁
      have : x * (1 - p₁) ≤ 1 := by nlinarith
      nlinarith
    have h3' := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr h3)
    have hB' := mul_le_mul_of_nonneg_right hB_coeff hB
    have hsum_le2 :
        ∑ f : Player → Bool,
          jointActionProb x 1 f *
            (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
              transitionProb p₁ p₂ .s11 f .s11 *
                expectedPayoff γ p₁ p₂ .P1 .s11
                  (shiftStrategy τ₁ .s11 f)
                  (shiftStrategy (grimScheduleStrategy .P2 (periodicOffsetSchedule M M)) .s11 f)) ≤
        (p₁ * (1 - p₂) * (1 / (1 - γ)) +
          (1 - p₁) * (1 - p₂) * periodicShootingExpectedPayoffP1 γ p₁ p₂ M) + B := by
      linarith
    rw [periodicCountdownValueP1_zero]
    linarith [mul_le_mul_of_nonneg_left hsum_le2 hγ₀.le]
  -- Step B: induction across the m ≤ M non-shooting countdown turns
  have hcountdown :
      ∀ {B' : ℝ}, 0 ≤ B' →
        (∀ {τ₁ : Strategy}, IsAdmissibleStrategy τ₁ →
          expectedPayoff γ p₁ p₂ .P1 .s11 τ₁
            (grimScheduleStrategy .P2 (periodicOffsetSchedule M M)) ≤
            periodicCountdownValueP1 γ p₁ p₂ M 0 + B') →
        ∀ (m : ℕ), m ≤ M →
          ∀ {τ₁ : Strategy}, IsAdmissibleStrategy τ₁ →
            expectedPayoff γ p₁ p₂ .P1 .s11 τ₁
              (grimScheduleStrategy .P2 (periodicOffsetSchedule M (M - m))) ≤
              periodicCountdownValueP1 γ p₁ p₂ M m + B' := by
    intro B' hB' h0 m
    induction m with
    | zero =>
      intro _ τ₁ hτ₁
      simpa using h0 hτ₁
    | succ m ih =>
      intro hm τ₁ hτ₁
      have h₂ := isAdmissibleStrategy_grimScheduleStrategy .P2
        (periodicOffsetSchedule M (M - (m + 1)))
      rw [expectedPayoff_s11_eq hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1 hτ₁ h₂]
      set x := τ₁ (FiniteHistory.initial .s11)
      have hx : 0 ≤ x ∧ x ≤ 1 := hτ₁.1 (FiniteHistory.initial .s11)
      have hfalse := periodicOffsetSchedule_countdown_one_false hm
      have hinit2 :
          grimScheduleStrategy .P2 (periodicOffsetSchedule M (M - (m + 1)))
            (FiniteHistory.initial .s11) = 0 := by
        rw [grimScheduleStrategy_initial_s11, hfalse]; rfl
      simp only [hinit2, stagePayoff_s10_P1, stagePayoff_s01_P1, mul_zero, add_zero]
      have hle_ff :
          expectedPayoff γ p₁ p₂ .P1 .s11
            (shiftStrategy τ₁ .s11 jointActionFF)
            (shiftStrategy (grimScheduleStrategy .P2 (periodicOffsetSchedule M (M - (m + 1))))
              .s11 jointActionFF) ≤
          periodicCountdownValueP1 γ p₁ p₂ M m + B' := by
        rw [shift_grimScheduleStrategy_of_eq .P2
          (periodicOffsetSchedule M (M - (m + 1))) .s11 jointActionFF (by simp [hfalse]),
          periodicOffsetSchedule_shift_countdown hm]
        exact ih (by omega) (hτ₁.shift .s11 jointActionFF)
      have hle_tf :
          expectedPayoff γ p₁ p₂ .P1 .s11
            (shiftStrategy τ₁ .s11 jointActionTF)
            (shiftStrategy (grimScheduleStrategy .P2 (periodicOffsetSchedule M (M - (m + 1))))
              .s11 jointActionTF) ≤
          defectingExpectedPayoffP1 γ p₁ p₂ := by
        rw [shift_grimScheduleStrategy_of_ne .P2
          (periodicOffsetSchedule M (M - (m + 1))) .s11 jointActionTF (by simp [hfalse])]
        exact expectedPayoff_P1_le_defecting hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          (hτ₁.shift .s11 jointActionTF)
      have hsum_le :
          ∑ f : Player → Bool,
            jointActionProb x 0 f *
              (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
                transitionProb p₁ p₂ .s11 f .s11 *
                  expectedPayoff γ p₁ p₂ .P1 .s11
                    (shiftStrategy τ₁ .s11 f)
                    (shiftStrategy
                      (grimScheduleStrategy .P2 (periodicOffsetSchedule M (M - (m + 1))))
                      .s11 f)) ≤
          (1 - x) * (periodicCountdownValueP1 γ p₁ p₂ M m + B') +
            x * (p₁ * (1 / (1 - γ)) + (1 - p₁) * defectingExpectedPayoffP1 γ p₁ p₂) := by
        rw [sum_jointAction]
        simp only [jointActionProb_def, actionProb_def, transitionProb_def,
          jointActionFF_app, jointActionTT_app, jointActionTF_P1, jointActionTF_P2,
          jointActionFT_P1, jointActionFT_P2, Bool.false_eq_true, ↓reduceIte]
        have hp1' : 0 ≤ 1 - p₁ := sub_nonneg.mpr hp₁₁
        have hx' : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
        have h1' := mul_nonneg hx' (sub_nonneg.mpr hle_ff)
        have h2' := mul_nonneg (mul_nonneg hx.1 hp1') (sub_nonneg.mpr hle_tf)
        linarith
      have hdev_le := oneStep_deviation_le_periodicCountdownValueP1
        hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hm (hδ (M - (m + 1)) (by omega))
      have hdev' := mul_nonneg hx.1 (sub_nonneg.mpr hdev_le)
      have hxB' : (1 - x) * B' ≤ B' := by nlinarith
      have hsum_le2 :
          ∑ f : Player → Bool,
            jointActionProb x 0 f *
              (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
                transitionProb p₁ p₂ .s11 f .s11 *
                  expectedPayoff γ p₁ p₂ .P1 .s11
                    (shiftStrategy τ₁ .s11 f)
                    (shiftStrategy
                      (grimScheduleStrategy .P2 (periodicOffsetSchedule M (M - (m + 1))))
                      .s11 f)) ≤
          periodicCountdownValueP1 γ p₁ p₂ M m + B' := by
        linarith
      rw [periodicCountdownValueP1_succ]
      have hγB' : γ * B' ≤ B' := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hsum_le2 hγ₀.le]
  -- Step C: iterate across T periods and take T → ∞
  have hiter :
      ∀ (T : ℕ) {τ₁ : Strategy}, IsAdmissibleStrategy τ₁ →
        expectedPayoff γ p₁ p₂ .P1 .s11 τ₁ (grimPeriodicShootingStrategy .P2 M) ≤
          periodicShootingExpectedPayoffP1 γ p₁ p₂ M + γ ^ T * C := by
    intro T
    induction T with
    | zero =>
      intro τ₁ hτ₁
      have hle := expectedPayoff_s11_le_inv_sq hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1
        hτ₁ (isAdmissibleStrategy_grimPeriodicShooting .P2 M)
      have hV_nonneg : 0 ≤ periodicShootingExpectedPayoffP1 γ p₁ p₂ M := by
        rw [← expectedPayoff_periodicShooting_P1_eq hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ M]
        exact expectedPayoff_nonneg hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1 .s11
          (isAdmissibleStrategy_periodicShooting M) (isAdmissibleStrategy_periodicShooting M)
      linarith [hle, hV_nonneg, pow_zero γ]
    | succ T ih =>
      intro τ₁ hτ₁
      have hB : 0 ≤ γ ^ T * C := mul_nonneg (pow_nonneg hγ₀.le T) hC
      have hM := hcountdown (mul_nonneg hγ₀.le hB) (fun hτ ↦ hshoot_step hB ih hτ) M le_rfl hτ₁
      rw [Nat.sub_self, periodicCountdownValueP1_self hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ M] at hM
      have hpow : γ * (γ ^ T * C) = γ ^ (T + 1) * C := by rw [pow_succ']; ring
      rw [grimPeriodicShootingStrategy_def]
      linarith
  have htend :
      Filter.Tendsto (fun T : ℕ ↦ periodicShootingExpectedPayoffP1 γ p₁ p₂ M + γ ^ T * C)
        Filter.atTop (nhds (periodicShootingExpectedPayoffP1 γ p₁ p₂ M + 0)) :=
    tendsto_const_nhds.add
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀.le hγ₁).mul_const C)
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Filter.Eventually.of_forall fun T ↦ hiter T hσ₁)

/-- Expected total payoff $\overline{Q}_2((1,1), \sigma^{P(M)}, \sigma^{P(M)}) = V_2^{P(M)}$ for
player $P_2$. -/
theorem expectedPayoff_periodicShooting_P2_eq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (M : ℕ) :
    expectedPayoff γ p₁ p₂ .P2 .s11
        (periodicShootingStrategy M) (periodicShootingStrategy M) =
      periodicShootingExpectedPayoffP2 γ p₁ p₂ M := by
  have hcount :
      ∀ m ≤ M,
        expectedPayoff γ p₁ p₂ .P2 .s11
            (scheduleStrategy (periodicOffsetSchedule M (M - m)))
            (scheduleStrategy (periodicOffsetSchedule M (M - m))) =
          (∑ k ∈ range m, γ ^ k) +
            γ ^ m * expectedPayoff γ p₁ p₂ .P2 .s11
              (scheduleStrategy (periodicOffsetSchedule M M))
              (scheduleStrategy (periodicOffsetSchedule M M)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hfalse := periodicOffsetSchedule_countdown_one_false hm
      have hadm := isAdmissibleStrategy_scheduleStrategy (periodicOffsetSchedule M (M - (m + 1)))
      have hstep :
          expectedPayoff γ p₁ p₂ .P2 .s11
            (scheduleStrategy (periodicOffsetSchedule M (M - (m + 1))))
            (scheduleStrategy (periodicOffsetSchedule M (M - (m + 1)))) =
          1 + γ * expectedPayoff γ p₁ p₂ .P2 .s11
            (scheduleStrategy (periodicOffsetSchedule M (M - m)))
            (scheduleStrategy (periodicOffsetSchedule M (M - m))) := by
        nth_rw 1 [expectedPayoff_s11_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2 hadm hadm]
        simp only [scheduleStrategy_initial_s11, hfalse, Bool.false_eq_true, ↓reduceIte,
          stagePayoff_s10_P2, stagePayoff_s01_P2, mul_zero, zero_add, shift_scheduleStrategy]
        rw [periodicOffsetSchedule_shift_countdown hm, sum_jointAction]
        simp only [jointActionProb_def, actionProb_def, transitionProb_def,
          jointActionFF_app, jointActionTT_app, jointActionTF_P1, jointActionTF_P2,
          jointActionFT_P1, jointActionFT_P2, Bool.false_eq_true, ↓reduceIte]
        ring
      rw [hstep, ih (by omega), sum_range_succ' _ m, pow_zero]
      have hsum : γ * ∑ k ∈ range m, γ ^ k = ∑ k ∈ range m, γ ^ (k + 1) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ by rw [pow_succ']
      have hpow :
          γ * (γ ^ m * expectedPayoff γ p₁ p₂ .P2 .s11
            (scheduleStrategy (periodicOffsetSchedule M M))
            (scheduleStrategy (periodicOffsetSchedule M M))) =
          γ ^ (m + 1) * expectedPayoff γ p₁ p₂ .P2 .s11
            (scheduleStrategy (periodicOffsetSchedule M M))
            (scheduleStrategy (periodicOffsetSchedule M M)) := by
        rw [pow_succ' γ m]
        ring
      linarith
  have hcountM := hcount M le_rfl
  rw [Nat.sub_self] at hcountM
  have htrue : periodicOffsetSchedule M M 1 = true := by
    simp [periodicOffsetSchedule_def, Nat.add_comm]
  have hshoot := expectedPayoff_scheduleStrategy_P2_of_true hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    (periodicOffsetSchedule M M) htrue
  rw [periodicOffsetSchedule_shift_M] at hshoot
  have hbell :
      expectedPayoff γ p₁ p₂ .P2 .s11
        (periodicShootingStrategy M) (periodicShootingStrategy M) =
      (∑ k ∈ range (M + 1), γ ^ k) +
        γ ^ (M + 1) * (p₂ * (1 - p₁) * (1 / (1 - γ)) +
          (1 - p₁) * (1 - p₂) *
            expectedPayoff γ p₁ p₂ .P2 .s11
              (periodicShootingStrategy M) (periodicShootingStrategy M)) := by
    simp only [periodicShootingStrategy_def]
    nth_rw 1 [hcountM]
    rw [hshoot, sum_range_succ, pow_succ]
    ring
  have hγM₀ : 0 ≤ γ ^ (M + 1) := pow_nonneg hγ₀ (M + 1)
  have hγM₁ : γ ^ (M + 1) < 1 := pow_lt_one₀ hγ₀ hγ₁ (Nat.succ_ne_zero M)
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hden2 : 1 - γ ^ (M + 1) * (1 - p₂) * (1 - p₁) ≠ 0 := by
    simpa using (one_sub_gamma_mul_surv_pos hγM₀ hγM₁ hp₂₀ hp₂₁ hp₁₀ hp₁₁
      zero_le_one le_rfl zero_le_one le_rfl).ne'
  set V := expectedPayoff γ p₁ p₂ .P2 .s11
    (periodicShootingStrategy M) (periodicShootingStrategy M)
  have hgeom : (1 - γ) * ∑ k ∈ range (M + 1), γ ^ k = 1 - γ ^ (M + 1) := by
    simpa [mul_comm] using geom_sum_mul_neg γ (M + 1)
  have hlin : V * (1 - γ ^ (M + 1) * (1 - p₂) * (1 - p₁)) =
      (∑ k ∈ range (M + 1), γ ^ k) + γ ^ (M + 1) * p₂ * (1 - p₁) * (1 / (1 - γ)) := by
    linarith [hbell]
  rw [periodicShootingExpectedPayoffP2_def, periodicShootingExpectedPayoffP1_def]
  rw [eq_div_iff (mul_ne_zero hden1 hden2)]
  calc V * ((1 - γ) * (1 - γ ^ (M + 1) * (1 - p₂) * (1 - p₁)))
      = (1 - γ) * (V * (1 - γ ^ (M + 1) * (1 - p₂) * (1 - p₁))) := by ring
    _ = (1 - γ) * ∑ k ∈ range (M + 1), γ ^ k +
          γ ^ (M + 1) * p₂ * (1 - p₁) * ((1 - γ) * (1 / (1 - γ))) := by
        rw [hlin]
        ring
    _ = 1 - γ ^ (M + 1) * (1 - p₂ * (1 - p₁)) := by
        rw [hgeom, mul_one_div_cancel hden1]
        ring

/-- Against $\widetilde{\sigma}^{P(M)}$, no admissible strategy $\sigma_2 \in \Sigma$ yields more
than $V_2^{P(M)}$ whenever $\delta v_2(\gamma, p_1, p_2, M, K) \ge 0$ for all $K < M$. -/
theorem expectedPayoff_P2_le_grimPeriodicShooting {γ p₁ p₂ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (M : ℕ) (hδ : ∀ K < M, 0 ≤ periodicDeviationDiffP2 γ p₁ p₂ M K)
    {σ₂ : Strategy} (hσ₂ : IsAdmissibleStrategy σ₂) :
    expectedPayoff γ p₁ p₂ .P2 .s11 (grimPeriodicShootingStrategy .P1 M) σ₂ ≤
      periodicShootingExpectedPayoffP2 γ p₁ p₂ M := by
  let C : ℝ := (1 - γ)⁻¹ * (1 / (1 - γ))
  have hC : 0 ≤ C :=
    mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le))
      (div_nonneg zero_le_one (sub_nonneg.mpr hγ₁.le))
  -- Step A: one-step contraction at the shooting turn m = 0
  have hshoot_step :
      ∀ {B : ℝ}, 0 ≤ B →
        (∀ {τ₂ : Strategy}, IsAdmissibleStrategy τ₂ →
          expectedPayoff γ p₁ p₂ .P2 .s11 (grimPeriodicShootingStrategy .P1 M) τ₂ ≤
            periodicShootingExpectedPayoffP2 γ p₁ p₂ M + B) →
        ∀ {τ₂ : Strategy}, IsAdmissibleStrategy τ₂ →
          expectedPayoff γ p₁ p₂ .P2 .s11
            (grimScheduleStrategy .P1 (periodicOffsetSchedule M M)) τ₂ ≤
            periodicCountdownValueP1 γ p₂ p₁ M 0 + γ * B := by
    intro B hB hIH τ₂ hτ₂
    have h₁ := isAdmissibleStrategy_grimScheduleStrategy .P1 (periodicOffsetSchedule M M)
    rw [expectedPayoff_s11_eq hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2 h₁ hτ₂]
    set y := τ₂ (FiniteHistory.initial .s11)
    have hy : 0 ≤ y ∧ y ≤ 1 := hτ₂.1 (FiniteHistory.initial .s11)
    have htrue : periodicOffsetSchedule M M 1 = true := by
      simp [periodicOffsetSchedule_def, Nat.add_comm]
    have hinit1 :
        grimScheduleStrategy .P1 (periodicOffsetSchedule M M) (FiniteHistory.initial .s11) = 1 := by
      rw [grimScheduleStrategy_initial_s11, htrue]; rfl
    simp only [hinit1, stagePayoff_s10_P2, stagePayoff_s01_P2, mul_zero, zero_add]
    have hle_tt :
        expectedPayoff γ p₁ p₂ .P2 .s11
          (shiftStrategy (grimScheduleStrategy .P1 (periodicOffsetSchedule M M))
            .s11 jointActionTT)
          (shiftStrategy τ₂ .s11 jointActionTT) ≤
        periodicShootingExpectedPayoffP2 γ p₁ p₂ M + B := by
      have hsh :
          shiftStrategy (grimScheduleStrategy .P1 (periodicOffsetSchedule M M))
            .s11 jointActionTT =
          grimPeriodicShootingStrategy .P1 M := by
        rw [grimPeriodicShootingStrategy_def]
        rw [shift_grimScheduleStrategy_of_eq .P1 (periodicOffsetSchedule M M) .s11 jointActionTT
          (by simp [htrue]), periodicOffsetSchedule_shift_M]
      rw [hsh]
      exact hIH (hτ₂.shift .s11 jointActionTT)
    have hle_tf :
        expectedPayoff γ p₁ p₂ .P2 .s11
          (shiftStrategy (grimScheduleStrategy .P1 (periodicOffsetSchedule M M))
            .s11 jointActionTF)
          (shiftStrategy τ₂ .s11 jointActionTF) ≤
        defectingExpectedPayoffP2 γ p₁ p₂ := by
      rw [shift_grimScheduleStrategy_of_ne .P1 (periodicOffsetSchedule M M) .s11 jointActionTF
        (by simp [htrue])]
      exact expectedPayoff_P2_le_defecting hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (hτ₂.shift .s11 jointActionTF)
    have hsum_le :
        ∑ f : Player → Bool,
          jointActionProb 1 y f *
            (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
              transitionProb p₁ p₂ .s11 f .s11 *
                expectedPayoff γ p₁ p₂ .P2 .s11
                  (shiftStrategy (grimScheduleStrategy .P1 (periodicOffsetSchedule M M)) .s11 f)
                  (shiftStrategy τ₂ .s11 f)) ≤
        y * (p₂ * (1 - p₁) * (1 / (1 - γ)) +
          (1 - p₁) * (1 - p₂) * (periodicShootingExpectedPayoffP2 γ p₁ p₂ M + B)) +
        (1 - y) * ((1 - p₁) * defectingExpectedPayoffP2 γ p₁ p₂) := by
      rw [sum_jointAction]
      simp only [jointActionProb_def, actionProb_def, transitionProb_def,
        jointActionFF_app, jointActionTT_app, jointActionTF_P1, jointActionTF_P2,
        jointActionFT_P1, jointActionFT_P2, Bool.false_eq_true, ↓reduceIte]
      have hp1' : 0 ≤ 1 - p₁ := sub_nonneg.mpr hp₁₁
      have hp2' : 0 ≤ 1 - p₂ := sub_nonneg.mpr hp₂₁
      have hy' : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
      have h1' := mul_nonneg (mul_nonneg hy.1 (mul_nonneg hp1' hp2')) (sub_nonneg.mpr hle_tt)
      have h2' := mul_nonneg (mul_nonneg hy' hp1') (sub_nonneg.mpr hle_tf)
      linarith
    have h3 := periodicShooting_step0_bound hγ₀.le hγ₁ hp₂₀ hp₂₁ hp₁₀ hp₁₁ M
    have hB_coeff : y * (1 - p₁) * (1 - p₂) ≤ 1 := by
      have : 0 ≤ 1 - p₁ := sub_nonneg.mpr hp₁₁
      have : y * (1 - p₁) ≤ 1 := by nlinarith
      nlinarith
    rw [periodicShootingExpectedPayoffP2_def, defectingExpectedPayoffP2_def] at hsum_le
    have h3' := mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr h3)
    have hB' := mul_le_mul_of_nonneg_right hB_coeff hB
    have hsum_le2 :
        ∑ f : Player → Bool,
          jointActionProb 1 y f *
            (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
              transitionProb p₁ p₂ .s11 f .s11 *
                expectedPayoff γ p₁ p₂ .P2 .s11
                  (shiftStrategy (grimScheduleStrategy .P1 (periodicOffsetSchedule M M)) .s11 f)
                  (shiftStrategy τ₂ .s11 f)) ≤
        (p₂ * (1 - p₁) * (1 / (1 - γ)) +
          (1 - p₂) * (1 - p₁) * periodicShootingExpectedPayoffP1 γ p₂ p₁ M) + B := by
      linarith
    rw [periodicCountdownValueP1_zero]
    linarith [mul_le_mul_of_nonneg_left hsum_le2 hγ₀.le]
  -- Step B: induction across the m ≤ M non-shooting countdown turns
  have hcountdown :
      ∀ {B' : ℝ}, 0 ≤ B' →
        (∀ {τ₂ : Strategy}, IsAdmissibleStrategy τ₂ →
          expectedPayoff γ p₁ p₂ .P2 .s11
            (grimScheduleStrategy .P1 (periodicOffsetSchedule M M)) τ₂ ≤
            periodicCountdownValueP1 γ p₂ p₁ M 0 + B') →
        ∀ (m : ℕ), m ≤ M →
          ∀ {τ₂ : Strategy}, IsAdmissibleStrategy τ₂ →
            expectedPayoff γ p₁ p₂ .P2 .s11
              (grimScheduleStrategy .P1 (periodicOffsetSchedule M (M - m))) τ₂ ≤
              periodicCountdownValueP1 γ p₂ p₁ M m + B' := by
    intro B' hB' h0 m
    induction m with
    | zero =>
      intro _ τ₂ hτ₂
      simpa using h0 hτ₂
    | succ m ih =>
      intro hm τ₂ hτ₂
      have h₁ := isAdmissibleStrategy_grimScheduleStrategy .P1
        (periodicOffsetSchedule M (M - (m + 1)))
      rw [expectedPayoff_s11_eq hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2 h₁ hτ₂]
      set y := τ₂ (FiniteHistory.initial .s11)
      have hy : 0 ≤ y ∧ y ≤ 1 := hτ₂.1 (FiniteHistory.initial .s11)
      have hfalse := periodicOffsetSchedule_countdown_one_false hm
      have hinit1 :
          grimScheduleStrategy .P1 (periodicOffsetSchedule M (M - (m + 1)))
            (FiniteHistory.initial .s11) = 0 := by
        rw [grimScheduleStrategy_initial_s11, hfalse]; rfl
      simp only [hinit1, stagePayoff_s10_P2, stagePayoff_s01_P2, mul_zero, zero_add]
      have hle_ff :
          expectedPayoff γ p₁ p₂ .P2 .s11
            (shiftStrategy (grimScheduleStrategy .P1 (periodicOffsetSchedule M (M - (m + 1))))
              .s11 jointActionFF)
            (shiftStrategy τ₂ .s11 jointActionFF) ≤
          periodicCountdownValueP1 γ p₂ p₁ M m + B' := by
        rw [shift_grimScheduleStrategy_of_eq .P1
          (periodicOffsetSchedule M (M - (m + 1))) .s11 jointActionFF (by simp [hfalse]),
          periodicOffsetSchedule_shift_countdown hm]
        exact ih (by omega) (hτ₂.shift .s11 jointActionFF)
      have hle_ft :
          expectedPayoff γ p₁ p₂ .P2 .s11
            (shiftStrategy (grimScheduleStrategy .P1 (periodicOffsetSchedule M (M - (m + 1))))
              .s11 jointActionFT)
            (shiftStrategy τ₂ .s11 jointActionFT) ≤
          defectingExpectedPayoffP2 γ p₁ p₂ := by
        rw [shift_grimScheduleStrategy_of_ne .P1
          (periodicOffsetSchedule M (M - (m + 1))) .s11 jointActionFT (by simp [hfalse])]
        exact expectedPayoff_P2_le_defecting hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          (hτ₂.shift .s11 jointActionFT)
      have hsum_le :
          ∑ f : Player → Bool,
            jointActionProb 0 y f *
              (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
                transitionProb p₁ p₂ .s11 f .s11 *
                  expectedPayoff γ p₁ p₂ .P2 .s11
                    (shiftStrategy
                      (grimScheduleStrategy .P1 (periodicOffsetSchedule M (M - (m + 1))))
                      .s11 f)
                    (shiftStrategy τ₂ .s11 f)) ≤
          (1 - y) * (periodicCountdownValueP1 γ p₂ p₁ M m + B') +
            y * (p₂ * (1 / (1 - γ)) + (1 - p₂) * defectingExpectedPayoffP2 γ p₁ p₂) := by
        rw [sum_jointAction]
        simp only [jointActionProb_def, actionProb_def, transitionProb_def,
          jointActionFF_app, jointActionTT_app, jointActionTF_P1, jointActionTF_P2,
          jointActionFT_P1, jointActionFT_P2, Bool.false_eq_true, ↓reduceIte]
        have hp2' : 0 ≤ 1 - p₂ := sub_nonneg.mpr hp₂₁
        have hy' : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
        have h1' := mul_nonneg hy' (sub_nonneg.mpr hle_ff)
        have h2' := mul_nonneg (mul_nonneg hy.1 hp2') (sub_nonneg.mpr hle_ft)
        linarith
      have hdev_le := oneStep_deviation_le_periodicCountdownValueP1
        hγ₀ hγ₁ hp₂₀ hp₂₁ hp₁₀ hp₁₁ hm (hδ (M - (m + 1)) (by omega))
      rw [defectingExpectedPayoffP2_def] at hsum_le
      have hdev' := mul_nonneg hy.1 (sub_nonneg.mpr hdev_le)
      have hyB' : (1 - y) * B' ≤ B' := by nlinarith
      have hsum_le2 :
          ∑ f : Player → Bool,
            jointActionProb 0 y f *
              (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
                transitionProb p₁ p₂ .s11 f .s11 *
                  expectedPayoff γ p₁ p₂ .P2 .s11
                    (shiftStrategy
                      (grimScheduleStrategy .P1 (periodicOffsetSchedule M (M - (m + 1))))
                      .s11 f)
                    (shiftStrategy τ₂ .s11 f)) ≤
          periodicCountdownValueP1 γ p₂ p₁ M m + B' := by
        linarith
      rw [periodicCountdownValueP1_succ]
      have hγB' : γ * B' ≤ B' := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hsum_le2 hγ₀.le]
  -- Step C: iterate across T periods and take T → ∞
  have hiter :
      ∀ (T : ℕ) {τ₂ : Strategy}, IsAdmissibleStrategy τ₂ →
        expectedPayoff γ p₁ p₂ .P2 .s11 (grimPeriodicShootingStrategy .P1 M) τ₂ ≤
          periodicShootingExpectedPayoffP2 γ p₁ p₂ M + γ ^ T * C := by
    intro T
    induction T with
    | zero =>
      intro τ₂ hτ₂
      have hle := expectedPayoff_s11_le_inv_sq hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2
        (isAdmissibleStrategy_grimPeriodicShooting .P1 M) hτ₂
      have hV_nonneg : 0 ≤ periodicShootingExpectedPayoffP2 γ p₁ p₂ M := by
        rw [← expectedPayoff_periodicShooting_P2_eq hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ M]
        exact expectedPayoff_nonneg hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2 .s11
          (isAdmissibleStrategy_periodicShooting M) (isAdmissibleStrategy_periodicShooting M)
      linarith [hle, hV_nonneg, pow_zero γ]
    | succ T ih =>
      intro τ₂ hτ₂
      have hB : 0 ≤ γ ^ T * C := mul_nonneg (pow_nonneg hγ₀.le T) hC
      have hM := hcountdown (mul_nonneg hγ₀.le hB) (fun hτ ↦ hshoot_step hB ih hτ) M le_rfl hτ₂
      rw [Nat.sub_self, periodicCountdownValueP1_self hγ₀.le hγ₁ hp₂₀ hp₂₁ hp₁₀ hp₁₁ M] at hM
      have hpow : γ * (γ ^ T * C) = γ ^ (T + 1) * C := by rw [pow_succ']; ring
      rw [grimPeriodicShootingStrategy_def, periodicShootingExpectedPayoffP2_def]
      linarith
  have htend :
      Filter.Tendsto (fun T : ℕ ↦ periodicShootingExpectedPayoffP2 γ p₁ p₂ M + γ ^ T * C)
        Filter.atTop (nhds (periodicShootingExpectedPayoffP2 γ p₁ p₂ M + 0)) :=
    tendsto_const_nhds.add
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀.le hγ₁).mul_const C)
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Filter.Eventually.of_forall fun T ↦ hiter T hσ₂)

/-- Sufficient condition for $(\widetilde{\sigma}^{P(M)}, \widetilde{\sigma}^{P(M)})$ to be a Nash
equilibrium: $\delta v_1(\gamma, p_1, p_2, M, K) \ge 0$ and
$\delta v_2(\gamma, p_1, p_2, M, K) \ge 0$ for all $K < M$. -/
theorem isDuelNashEquilibrium_grimPeriodicShooting {γ p₁ p₂ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (M : ℕ)
    (hδ₁ : ∀ K < M, 0 ≤ periodicDeviationDiffP1 γ p₁ p₂ M K)
    (hδ₂ : ∀ K < M, 0 ≤ periodicDeviationDiffP2 γ p₁ p₂ M K) :
    IsDuelNashEquilibrium γ p₁ p₂
      (grimPeriodicShootingStrategy .P1 M) (grimPeriodicShootingStrategy .P2 M) := by
  rw [isDuelNashEquilibrium_iff]
  refine ⟨isAdmissibleStrategy_grimPeriodicShooting .P1 M,
    isAdmissibleStrategy_grimPeriodicShooting .P2 M,
    fun σ₁' hσ₁' ↦ ?_, fun σ₂' hσ₂' ↦ ?_⟩
  · have hself :
        expectedPayoff γ p₁ p₂ .P1 .s11
          (grimPeriodicShootingStrategy .P1 M) (grimPeriodicShootingStrategy .P2 M) =
        periodicShootingExpectedPayoffP1 γ p₁ p₂ M := by
      rw [grimPeriodicShootingStrategy_def, grimPeriodicShootingStrategy_def,
        expectedPayoff_grimScheduleStrategy_self]
      exact expectedPayoff_periodicShooting_P1_eq hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ M
    rw [hself]
    exact expectedPayoff_P1_le_grimPeriodicShooting hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ M hδ₁ hσ₁'
  · have hself :
        expectedPayoff γ p₁ p₂ .P2 .s11
          (grimPeriodicShootingStrategy .P1 M) (grimPeriodicShootingStrategy .P2 M) =
        periodicShootingExpectedPayoffP2 γ p₁ p₂ M := by
      rw [grimPeriodicShootingStrategy_def, grimPeriodicShootingStrategy_def,
        expectedPayoff_grimScheduleStrategy_self]
      exact expectedPayoff_periodicShooting_P2_eq hγ₀.le hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ M
    rw [hself]
    exact expectedPayoff_P2_le_grimPeriodicShooting hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ M hδ₂ hσ₂'

/-- **Proposition 4.5**: For every $M \ge 1$, there exists $\delta_M > 0$ such that for every
$(\gamma, p_1, p_2) \in I_M = (\gamma_M - \delta_M, \gamma_M + \delta_M) \times
(p_M - \delta_M, p_M + \delta_M) \times (p_M - \delta_M, p_M + \delta_M)$, the
grim-periodic-shooting pair $(\widetilde{\sigma}^{P(M)}, \widetilde{\sigma}^{P(M)})$ is a Nash
equilibrium of $\Gamma((1,1), \gamma, \mathbf{p})$. -/
theorem exists_delta_isDuelNashEquilibrium_grimPeriodicShooting {M : ℕ} (hM : 1 ≤ M) :
    ∃ δ > 0, ∀ γ p₁ p₂ : ℝ,
      (γ, p₁, p₂) ∈ periodicParamNeighborhood M δ →
      0 < γ ∧ γ < 1 ∧ 0 < p₁ ∧ p₁ < 1 ∧ 0 < p₂ ∧ p₂ < 1 ∧
      IsDuelNashEquilibrium γ p₁ p₂
        (grimPeriodicShootingStrategy .P1 M) (grimPeriodicShootingStrategy .P2 M) := by
  let q₀ : ℝ × ℝ × ℝ := (periodicCenterGamma, periodicCenterProb M, periodicCenterProb M)
  have hγ₀ : 0 < periodicCenterGamma := by rw [periodicCenterGamma_def]; norm_num
  have hγ₁ : periodicCenterGamma < 1 := by rw [periodicCenterGamma_def]; norm_num
  have hexp_pos : 0 < Real.exp (-(M : ℝ)) := Real.exp_pos _
  have hexp_lt : Real.exp (-(M : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    linarith
  have hp₀ : 0 < periodicCenterProb M := by rw [periodicCenterProb_def]; linarith
  have hp₁ : periodicCenterProb M < 1 := by rw [periodicCenterProb_def]; linarith
  have hγM₀ : 0 ≤ periodicCenterGamma ^ (M + 1) := pow_nonneg hγ₀.le (M + 1)
  have hγM₁ : periodicCenterGamma ^ (M + 1) < 1 :=
    pow_lt_one₀ hγ₀.le hγ₁ (Nat.succ_ne_zero M)
  have hden_center :
      (1 - periodicCenterGamma ^ (M + 1) *
          (1 - periodicCenterProb M) * (1 - periodicCenterProb M)) *
        (1 - periodicCenterGamma *
          (1 - periodicCenterProb M) * (1 - periodicCenterProb M)) ≠ 0 := by
    have h1 := one_sub_gamma_mul_surv_pos hγM₀ hγM₁ hp₀.le hp₁.le hp₀.le hp₁.le
      zero_le_one le_rfl zero_le_one le_rfl
    have h2 := one_sub_gamma_mul_surv_pos hγ₀.le hγ₁ hp₀.le hp₁.le hp₀.le hp₁.le
      zero_le_one le_rfl zero_le_one le_rfl
    simp only [mul_one] at h1 h2
    exact (mul_pos h1 h2).ne'
  have hcont₁ :
      ∀ K : ℕ,
        ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ periodicDeviationDiffP1 q.1 q.2.1 q.2.2 M K) q₀ := by
    intro K
    simp only [periodicDeviationDiffP1_def]
    refine ContinuousAt.div ?_ ?_ hden_center
    · fun_prop
    · fun_prop
  have hcont₂ :
      ∀ K : ℕ,
        ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ periodicDeviationDiffP2 q.1 q.2.1 q.2.2 M K) q₀ := by
    intro K
    simp only [periodicDeviationDiffP2_def, periodicDeviationDiffP1_def]
    refine ContinuousAt.div ?_ ?_ hden_center
    · fun_prop
    · fun_prop
  have hev₁ :
      ∀ᶠ q : ℝ × ℝ × ℝ in nhds q₀,
        ∀ K ∈ range M, 0 < periodicDeviationDiffP1 q.1 q.2.1 q.2.2 M K := by
    rw [Filter.eventually_all_finset]
    intro K hK
    exact (hcont₁ K).eventually (lt_mem_nhds (periodicDeviationDiffP1_center_pos (mem_range.mp hK)))
  have hev₂ :
      ∀ᶠ q : ℝ × ℝ × ℝ in nhds q₀,
        ∀ K ∈ range M, 0 < periodicDeviationDiffP2 q.1 q.2.1 q.2.2 M K := by
    rw [Filter.eventually_all_finset]
    intro K hK
    exact (hcont₂ K).eventually (lt_mem_nhds (periodicDeviationDiffP1_center_pos (mem_range.mp hK)))
  have hev_box :
      ∀ᶠ q : ℝ × ℝ × ℝ in nhds q₀,
        0 < q.1 ∧ q.1 < 1 ∧ 0 < q.2.1 ∧ q.2.1 < 1 ∧ 0 < q.2.2 ∧ q.2.2 < 1 := by
    refine (((continuous_fst.continuousAt.eventually (lt_mem_nhds hγ₀)).and
      (continuous_fst.continuousAt.eventually (gt_mem_nhds hγ₁))).and
      (((continuous_fst.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hp₀)).and
      ((continuous_fst.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hp₁)))).and
      (((continuous_snd.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hp₀)).and
      ((continuous_snd.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hp₁)))
      |>.mono ?_
    rintro q ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨h5, h6⟩⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  rcases Metric.eventually_nhds_iff.mp ((hev_box.and hev₁).and hev₂) with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun γ p₁ p₂ hmem ↦ ?_⟩
  rcases hmem with ⟨⟨hγ_lo, hγ_hi⟩, ⟨hp₁_lo, hp₁_hi⟩, ⟨hp₂_lo, hp₂_hi⟩⟩
  have hdist : dist (γ, p₁, p₂) q₀ < δ := by
    simp only [q₀, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rcases hδ hdist with ⟨⟨⟨hγ₀', hγ₁', hp₁₀', hp₁₁', hp₂₀', hp₂₁'⟩, hK₁⟩, hK₂⟩
  refine ⟨hγ₀', hγ₁', hp₁₀', hp₁₁', hp₂₀', hp₂₁',
    isDuelNashEquilibrium_grimPeriodicShooting hγ₀' hγ₁' hp₁₀'.le hp₁₁'.le hp₂₀'.le hp₂₁'.le M
      (fun K hK ↦ (hK₁ K (mem_range.mpr hK)).le)
      (fun K hK ↦ (hK₂ K (mem_range.mpr hK)).le)⟩

end Papers.arxiv_2304_05024
