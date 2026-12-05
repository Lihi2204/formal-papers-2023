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

public import Papers.arxiv_2304_05024.Strategies

/-!
# Late-Shooting, Periodic-Shooting, and Grim Strategies (Sections 3.5–3.6)

This module formalizes Subsections 3.5–3.6 of Section 3 ("Some Basic Strategies and Their Payoffs")
of Athanasios Kehagias, *On the Nash Equilibria of a Simple Discounted Duel* (`arXiv:2304.05024v1`):

- **Section 3.5**: The late-shooting strategy $\sigma^{CD(K)}$ (shooting at rounds $K, K+1, \dots$),
  the expansion (Equation (5)), and the closed-form payoffs $V_n^{CD(K)}$, $v_n^{CD(K)}$.
- **Section 3.6 (Periodic)**: The periodic-shooting strategy $\sigma^{P(M)}$ (shooting at rounds
  $M+1, 2M+2, \dots$), the periodic Bellman equation (Equation (6)), and the closed-form payoffs
  $V_n^{P(M)}$, $v_n^{P(M)}$.
- **Section 3.6 (Grim)**: General grim strategies $\widetilde{\sigma}_n$ and the concrete grim
  strategies $\widetilde{\sigma}^C$, $\widetilde{\sigma}^D = \sigma^D$,
  $\widetilde{\sigma}^{DC(K)}$, $\widetilde{\sigma}^{CD(K)}$, and $\widetilde{\sigma}^{P(M)}$.
-/

@[expose] public section

namespace Papers.arxiv_2304_05024

open Finset

/-! ## Section 3.5: The Late-Shooting Strategy $\sigma^{CD(K)}$ -/

/-- Baseline schedule for $\sigma^{CD(K)}$: shoot at turns $t \in \{K, K+1, \dots\}$ (Section
3.5). -/
def lateShootingSchedule (K : ℕ) (t : ℕ) : Bool :=
  decide (K ≤ t)

theorem lateShootingSchedule_def (K : ℕ) (t : ℕ) :
    lateShootingSchedule K t = decide (K ≤ t) := rfl

/-- The nonstationary late-shooting strategy $\sigma^{CD(K)}$, which shoots with probability one
only at times $K, K+1, \dots$ (Section 3.5). -/
def lateShootingStrategy (K : ℕ) : Strategy :=
  scheduleStrategy (lateShootingSchedule K)

theorem lateShootingStrategy_def (K : ℕ) :
    lateShootingStrategy K = scheduleStrategy (lateShootingSchedule K) := rfl

theorem isAdmissibleStrategy_lateShooting (K : ℕ) :
    IsAdmissibleStrategy (lateShootingStrategy K) :=
  isAdmissibleStrategy_scheduleStrategy (lateShootingSchedule K)

theorem lateShootingStrategy_one :
    lateShootingStrategy 1 = defectingStrategy := by
  rw [lateShootingStrategy, ← scheduleStrategy_const_true]
  ext h
  simp [scheduleStrategy_def, lateShootingSchedule]

@[simp]
theorem shift_lateShootingStrategy (K : ℕ) (s₀ : DuelState) (f : Player → Bool) :
    shiftStrategy (lateShootingStrategy (K + 1)) s₀ f = lateShootingStrategy K := by
  unfold lateShootingStrategy
  rw [shift_scheduleStrategy]
  congr 1

/-- Closed-form expected total payoff $V_1^{CD(K)} =
\frac{1 - \gamma^K p_2 - \gamma(1 - p_1)(1 - p_2)}{(1 - \gamma)(1 - \gamma(1 - p_1)(1 - p_2))}$
for player $P_1$ (Section 3.5). -/
noncomputable def lateShootingExpectedPayoffP1 (γ p₁ p₂ : ℝ) (K : ℕ) : ℝ :=
  (1 - γ ^ K * p₂ - γ * (1 - p₁) * (1 - p₂)) /
    ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))

theorem lateShootingExpectedPayoffP1_def (γ p₁ p₂ : ℝ) (K : ℕ) :
    lateShootingExpectedPayoffP1 γ p₁ p₂ K =
      (1 - γ ^ K * p₂ - γ * (1 - p₁) * (1 - p₂)) /
        ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) := rfl

/-- Closed-form normalized expected total payoff $v_1^{CD(K)} = (1 - \gamma) V_1^{CD(K)}$ for
player $P_1$ (Section 3.5). -/
noncomputable def lateShootingNormalizedPayoffP1 (γ p₁ p₂ : ℝ) (K : ℕ) : ℝ :=
  (1 - γ ^ K * p₂ - γ * (1 - p₁) * (1 - p₂)) /
    (1 - γ * (1 - p₁) * (1 - p₂))

/-- Closed-form expected total payoff $V_2^{CD(K)}$ for player $P_2$ (Section 3.5). -/
noncomputable def lateShootingExpectedPayoffP2 (γ p₁ p₂ : ℝ) (K : ℕ) : ℝ :=
  lateShootingExpectedPayoffP1 γ p₂ p₁ K

/-- Closed-form normalized expected total payoff $v_2^{CD(K)}$ for player $P_2$ (Section 3.5). -/
noncomputable def lateShootingNormalizedPayoffP2 (γ p₁ p₂ : ℝ) (K : ℕ) : ℝ :=
  lateShootingNormalizedPayoffP1 γ p₂ p₁ K

/-- One-step recursion for $\overline{Q}_1((1,1), \sigma^{CD(K+1)}, \sigma^{CD(K+1)})$ when
$K \ge 1$. -/
theorem expectedPayoff_lateShooting_succ {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) :
    expectedPayoff γ p₁ p₂ .P1 .s11
        (lateShootingStrategy (K + 1)) (lateShootingStrategy (K + 1)) =
      1 + γ * expectedPayoff γ p₁ p₂ .P1 .s11
        (lateShootingStrategy K) (lateShootingStrategy K) := by
  have h := expectedPayoff_scheduleStrategy_of_false hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    (lateShootingSchedule (K + 1)) (by simp [lateShootingSchedule]; omega)
  have hshift : (fun t ↦ lateShootingSchedule (K + 1) (t + 1)) = lateShootingSchedule K := by
    ext t; simp [lateShootingSchedule]
  simpa [lateShootingStrategy, hshift] using h

/-- Equation (5) expansion for $V_1^{CD(K)}$ for $K \ge 1$ (Section 3.5, Equation (5)). -/
theorem expectedPayoff_lateShooting_expansion {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) :
    expectedPayoff γ p₁ p₂ .P1 .s11 (lateShootingStrategy K) (lateShootingStrategy K) =
      (∑ k ∈ range K, γ ^ k) +
        γ ^ K * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
          (1 - p₁) * (1 - p₂) * defectingExpectedPayoffP1 γ p₁ p₂) := by
  rcases Nat.exists_eq_add_of_le' hK with ⟨m, rfl⟩
  induction m with
  | zero =>
    rw [zero_add, lateShootingStrategy_one, sum_range_one, pow_zero, pow_one]
    have hbell := expectedPayoff_stationary_bellman_P1 hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      zero_le_one le_rfl zero_le_one le_rfl
    have hdef := expectedPayoff_defecting_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    rw [defectingStrategy_def] at hdef ⊢
    rw [hdef] at hbell ⊢
    linarith [hbell]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    rw [expectedPayoff_lateShooting_succ hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hm1, ih hm1]
    rw [sum_range_succ' _ (m + 1), pow_zero]
    have hsum : γ * ∑ k ∈ range (m + 1), γ ^ k = ∑ k ∈ range (m + 1), γ ^ (k + 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ ↦ by rw [pow_succ']
    have hpow :
        γ * (γ ^ (m + 1) * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
          (1 - p₁) * (1 - p₂) * defectingExpectedPayoffP1 γ p₁ p₂)) =
        γ ^ (m + 1 + 1) * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
          (1 - p₁) * (1 - p₂) * defectingExpectedPayoffP1 γ p₁ p₂) := by
      rw [pow_succ' γ (m + 1)]
      ring
    linarith

/-- Closed-form formula for $V_1^{CD(K)} =
\overline{Q}_1((1,1), \sigma^{CD(K)}, \sigma^{CD(K)})$ for $K \ge 1$ (Section 3.5). -/
theorem expectedPayoff_lateShooting_P1_eq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) :
    expectedPayoff γ p₁ p₂ .P1 .s11 (lateShootingStrategy K) (lateShootingStrategy K) =
      lateShootingExpectedPayoffP1 γ p₁ p₂ K := by
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hden2 : 1 - γ * (1 - p₁) * (1 - p₂) ≠ 0 := by
    simpa using (one_sub_gamma_mul_surv_pos hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      zero_le_one le_rfl zero_le_one le_rfl).ne'
  rw [expectedPayoff_lateShooting_expansion hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hK,
    geom_sum_eq hγ₁.ne, defectingExpectedPayoffP1_def, lateShootingExpectedPayoffP1_def]
  have hden1' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ₁.ne
  rw [eq_div_iff (mul_ne_zero hden1 hden2)]
  have hmul :
      ((γ ^ K - 1) / (γ - 1) +
        γ ^ K * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
          (1 - p₁) * (1 - p₂) *
            ((1 - γ * (1 - p₁ * (1 - p₂))) /
              ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))))) *
        ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) =
      ((γ ^ K - 1) / (γ - 1)) * (1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)) +
        γ ^ K * p₁ * (1 - p₂) * ((1 / (1 - γ)) * (1 - γ)) * (1 - γ * (1 - p₁) * (1 - p₂)) +
        γ ^ K * (1 - p₁) * (1 - p₂) *
          (((1 - γ * (1 - p₁ * (1 - p₂))) /
            ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))) *
            ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))) := by ring
  rw [hmul, one_div_mul_cancel hden1, div_mul_cancel₀ _ (mul_ne_zero hden1 hden2)]
  field_simp [hden1']
  ring

/-- Closed-form formula for the normalized payoff $v_1^{CD(K)} = (1 - \gamma) V_1^{CD(K)}$ for
$K \ge 1$ (Section 3.5). -/
theorem normalizedExpectedPayoff_lateShooting_P1_eq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) :
    normalizedExpectedPayoff γ p₁ p₂ .P1 .s11
        (lateShootingStrategy K) (lateShootingStrategy K) =
      lateShootingNormalizedPayoffP1 γ p₁ p₂ K := by
  rw [normalizedExpectedPayoff_def]
  unfold lateShootingNormalizedPayoffP1
  rw [expectedPayoff_lateShooting_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hK]
  unfold lateShootingExpectedPayoffP1
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  rw [← mul_div_assoc, mul_div_mul_left _ _ hden1]

/-! ## Section 3.6 (Part 1): The Periodic-Shooting Strategy $\sigma^{P(M)}$ -/

/-- Shifted periodic schedule with offset $j$: shoots at turns $t \ge 1$ where $M + 1 \mid t + j$.
When $j = 0$, this shoots at times $M+1, 2M+2, \dots$. -/
def periodicOffsetSchedule (M j : ℕ) (t : ℕ) : Bool :=
  decide ((M + 1) ∣ (t + j))

theorem periodicOffsetSchedule_def (M j : ℕ) (t : ℕ) :
    periodicOffsetSchedule M j t = decide ((M + 1) ∣ (t + j)) := rfl

/-- The nonstationary periodic-shooting strategy $\sigma^{P(M)}$, which shoots only at times
$M+1, 2M+2, \dots$ (Section 3.5/3.6). -/
def periodicShootingStrategy (M : ℕ) : Strategy :=
  scheduleStrategy (periodicOffsetSchedule M 0)

theorem periodicShootingStrategy_def (M : ℕ) :
    periodicShootingStrategy M = scheduleStrategy (periodicOffsetSchedule M 0) := rfl

theorem isAdmissibleStrategy_periodicShooting (M : ℕ) :
    IsAdmissibleStrategy (periodicShootingStrategy M) :=
  isAdmissibleStrategy_scheduleStrategy (periodicOffsetSchedule M 0)

/-- Closed-form expected total payoff $V_1^{P(M)} =
\frac{1 - \gamma^{M+1}(1 - p_1(1 - p_2))}{(1 - \gamma)(1 - \gamma^{M+1}(1 - p_1)(1 - p_2))}$ for
player $P_1$ (Section 3.5/3.6). -/
noncomputable def periodicShootingExpectedPayoffP1 (γ p₁ p₂ : ℝ) (M : ℕ) : ℝ :=
  (1 - γ ^ (M + 1) * (1 - p₁ * (1 - p₂))) /
    ((1 - γ) * (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂)))

theorem periodicShootingExpectedPayoffP1_def (γ p₁ p₂ : ℝ) (M : ℕ) :
    periodicShootingExpectedPayoffP1 γ p₁ p₂ M =
      (1 - γ ^ (M + 1) * (1 - p₁ * (1 - p₂))) /
        ((1 - γ) * (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂))) := rfl

/-- Closed-form normalized expected total payoff $v_1^{P(M)} = (1 - \gamma) V_1^{P(M)}$ for
player $P_1$ (Section 3.5/3.6). -/
noncomputable def periodicShootingNormalizedPayoffP1 (γ p₁ p₂ : ℝ) (M : ℕ) : ℝ :=
  (1 - γ ^ (M + 1) * (1 - p₁ * (1 - p₂))) /
    (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂))

/-- Closed-form expected total payoff $V_2^{P(M)}$ for player $P_2$ (Section 3.5/3.6). -/
noncomputable def periodicShootingExpectedPayoffP2 (γ p₁ p₂ : ℝ) (M : ℕ) : ℝ :=
  periodicShootingExpectedPayoffP1 γ p₂ p₁ M

theorem periodicShootingExpectedPayoffP2_def (γ p₁ p₂ : ℝ) (M : ℕ) :
    periodicShootingExpectedPayoffP2 γ p₁ p₂ M =
      periodicShootingExpectedPayoffP1 γ p₂ p₁ M := rfl

/-- Closed-form normalized expected total payoff $v_2^{P(M)}$ for player $P_2$ (Section 3.5/3.6). -/
noncomputable def periodicShootingNormalizedPayoffP2 (γ p₁ p₂ : ℝ) (M : ℕ) : ℝ :=
  periodicShootingNormalizedPayoffP1 γ p₂ p₁ M

/-- Unfolding $m \le M$ non-shooting turns of `periodicOffsetSchedule M (M - m)` reduces to
`periodicOffsetSchedule M M`. -/
theorem expectedPayoff_periodicOffsetSchedule_countdown {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (M : ℕ) :
    ∀ m ≤ M,
      expectedPayoff γ p₁ p₂ .P1 .s11
          (scheduleStrategy (periodicOffsetSchedule M (M - m)))
          (scheduleStrategy (periodicOffsetSchedule M (M - m))) =
        (∑ k ∈ range m, γ ^ k) +
          γ ^ m * expectedPayoff γ p₁ p₂ .P1 .s11
            (scheduleStrategy (periodicOffsetSchedule M M))
            (scheduleStrategy (periodicOffsetSchedule M M))
  | 0, _ => by simp
  | m + 1, hm => by
    have hfalse : periodicOffsetSchedule M (M - (m + 1)) 1 = false := by
      simp only [periodicOffsetSchedule, decide_eq_false_iff_not]
      intro hdvd
      have hpos : 0 < 1 + (M - (m + 1)) := by omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    have hstep := expectedPayoff_scheduleStrategy_of_false hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      (periodicOffsetSchedule M (M - (m + 1))) hfalse
    have hshift :
        (fun t ↦ periodicOffsetSchedule M (M - (m + 1)) (t + 1)) =
          periodicOffsetSchedule M (M - m) := by
      ext t
      simp only [periodicOffsetSchedule]
      congr 1
      have : t + 1 + (M - (m + 1)) = t + (M - m) := by omega
      rw [this]
    rw [hshift] at hstep
    rw [hstep, expectedPayoff_periodicOffsetSchedule_countdown hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ M m
      (by omega)]
    rw [sum_range_succ' _ m, pow_zero]
    have hsum : γ * ∑ k ∈ range m, γ ^ k = ∑ k ∈ range m, γ ^ (k + 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ ↦ by rw [pow_succ']
    have hpow :
        γ * (γ ^ m * expectedPayoff γ p₁ p₂ .P1 .s11
          (scheduleStrategy (periodicOffsetSchedule M M))
          (scheduleStrategy (periodicOffsetSchedule M M))) =
        γ ^ (m + 1) * expectedPayoff γ p₁ p₂ .P1 .s11
          (scheduleStrategy (periodicOffsetSchedule M M))
          (scheduleStrategy (periodicOffsetSchedule M M)) := by
      rw [pow_succ' γ m]
      ring
    linarith

/-- Periodic functional equation for $V_1^{P(M)} =
\overline{Q}_1((1,1), \sigma^{P(M)}, \sigma^{P(M)})$ (Section 3.5/3.6, Equation (6)). -/
theorem expectedPayoff_periodicShooting_bellman {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (M : ℕ) :
    expectedPayoff γ p₁ p₂ .P1 .s11
        (periodicShootingStrategy M) (periodicShootingStrategy M) =
      (∑ k ∈ range (M + 1), γ ^ k) +
        γ ^ (M + 1) * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
          (1 - p₁) * (1 - p₂) *
            expectedPayoff γ p₁ p₂ .P1 .s11
              (periodicShootingStrategy M) (periodicShootingStrategy M)) := by
  have hcount := expectedPayoff_periodicOffsetSchedule_countdown hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ M M
    le_rfl
  rw [Nat.sub_self] at hcount
  have htrue : periodicOffsetSchedule M M 1 = true := by
    simp [periodicOffsetSchedule, Nat.add_comm]
  have hshoot := expectedPayoff_scheduleStrategy_of_true hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    (periodicOffsetSchedule M M) htrue
  have hshift :
      (fun t ↦ periodicOffsetSchedule M M (t + 1)) = periodicOffsetSchedule M 0 := by
    ext t
    simp only [periodicOffsetSchedule, Nat.add_zero, decide_eq_decide]
    have hrew : t + 1 + M = t + (M + 1) := by omega
    rw [hrew, Nat.dvd_add_self_right]
  rw [hshift] at hshoot
  have hcomb :
      expectedPayoff γ p₁ p₂ .P1 .s11
        (scheduleStrategy (periodicOffsetSchedule M 0))
        (scheduleStrategy (periodicOffsetSchedule M 0)) =
      (∑ k ∈ range (M + 1), γ ^ k) +
        γ ^ (M + 1) * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
          (1 - p₁) * (1 - p₂) *
            expectedPayoff γ p₁ p₂ .P1 .s11
              (scheduleStrategy (periodicOffsetSchedule M 0))
              (scheduleStrategy (periodicOffsetSchedule M 0))) := by
    calc expectedPayoff γ p₁ p₂ .P1 .s11
          (scheduleStrategy (periodicOffsetSchedule M 0))
          (scheduleStrategy (periodicOffsetSchedule M 0))
        = (∑ k ∈ range M, γ ^ k) +
            γ ^ M * expectedPayoff γ p₁ p₂ .P1 .s11
              (scheduleStrategy (periodicOffsetSchedule M M))
              (scheduleStrategy (periodicOffsetSchedule M M)) := hcount
      _ = (∑ k ∈ range (M + 1), γ ^ k) +
            γ ^ (M + 1) * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
              (1 - p₁) * (1 - p₂) *
                expectedPayoff γ p₁ p₂ .P1 .s11
                  (scheduleStrategy (periodicOffsetSchedule M 0))
                  (scheduleStrategy (periodicOffsetSchedule M 0))) := by
          rw [hshoot, sum_range_succ, pow_succ]
          ring
  exact hcomb

/-- Solution of Equation (6): closed-form formula for $V_1^{P(M)} =
\overline{Q}_1((1,1), \sigma^{P(M)}, \sigma^{P(M)})$ (Section 3.5/3.6). -/
theorem expectedPayoff_periodicShooting_P1_eq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (M : ℕ) :
    expectedPayoff γ p₁ p₂ .P1 .s11
        (periodicShootingStrategy M) (periodicShootingStrategy M) =
      periodicShootingExpectedPayoffP1 γ p₁ p₂ M := by
  have hbell := expectedPayoff_periodicShooting_bellman hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ M
  rw [geom_sum_eq hγ₁.ne] at hbell
  have hγM₀ : 0 ≤ γ ^ (M + 1) := pow_nonneg hγ₀ (M + 1)
  have hγM₁ : γ ^ (M + 1) < 1 := pow_lt_one₀ hγ₀ hγ₁ (Nat.succ_ne_zero M)
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hden1' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ₁.ne
  have hden2 : 1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂) ≠ 0 := by
    simpa using (one_sub_gamma_mul_surv_pos hγM₀ hγM₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      zero_le_one le_rfl zero_le_one le_rfl).ne'
  set V := expectedPayoff γ p₁ p₂ .P1 .s11
    (periodicShootingStrategy M) (periodicShootingStrategy M)
  have hlin : V * (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂)) =
      (γ ^ (M + 1) - 1) / (γ - 1) + γ ^ (M + 1) * p₁ * (1 - p₂) * (1 / (1 - γ)) := by
    linarith [hbell]
  unfold periodicShootingExpectedPayoffP1
  rw [eq_div_iff (mul_ne_zero hden1 hden2)]
  have hmul : V * ((1 - γ) * (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂))) =
      (1 - γ) * (V * (1 - γ ^ (M + 1) * (1 - p₁) * (1 - p₂))) := by ring
  rw [hmul, hlin]
  field_simp [hden1, hden1']
  ring

/-- Closed-form formula for the normalized expected payoff $v_1^{P(M)} = (1 - \gamma) V_1^{P(M)}$
(Section 3.5/3.6). -/
theorem normalizedExpectedPayoff_periodicShooting_P1_eq {γ p₁ p₂ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (M : ℕ) :
    normalizedExpectedPayoff γ p₁ p₂ .P1 .s11
        (periodicShootingStrategy M) (periodicShootingStrategy M) =
      periodicShootingNormalizedPayoffP1 γ p₁ p₂ M := by
  rw [normalizedExpectedPayoff_def]
  unfold periodicShootingNormalizedPayoffP1
  rw [expectedPayoff_periodicShooting_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ M]
  unfold periodicShootingExpectedPayoffP1
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  rw [← mul_div_assoc, mul_div_mul_left _ _ hden1]

/-! ## Section 3.6 (Part 2): Grim Strategies $\widetilde{\sigma}_n$ -/

/-- Checks whether opponent $P_{-n}$ has followed schedule `sched` at all elapsed turns in a
transition list. -/
def opponentAligned (n : Player) (sched : ℕ → Bool) :
    List ((Player → Bool) × DuelState) → Bool
  | [] => true
  | (f, _) :: rest =>
    (f n.other == sched 1) && opponentAligned n (fun t ↦ sched (t + 1)) rest

@[simp]
theorem opponentAligned_nil (n : Player) (sched : ℕ → Bool) :
    opponentAligned n sched [] = true := rfl

@[simp]
theorem opponentAligned_cons (n : Player) (sched : ℕ → Bool)
    (f : Player → Bool) (s : DuelState) (rest : List ((Player → Bool) × DuelState)) :
    opponentAligned n sched ((f, s) :: rest) =
      ((f n.other == sched 1) && opponentAligned n (fun t ↦ sched (t + 1)) rest) := rfl

theorem opponentAligned_congr (n : Player) :
    ∀ (steps : List ((Player → Bool) × DuelState)) {sched₁ sched₂ : ℕ → Bool},
      (∀ t ≥ 1, sched₁ t = sched₂ t) →
      opponentAligned n sched₁ steps = opponentAligned n sched₂ steps
  | [], _, _, _ => rfl
  | (f, s) :: rest, _, _, h => by
    simp only [opponentAligned_cons, h 1 le_rfl,
      opponentAligned_congr n rest (fun t _ ↦ h (t + 1) (by omega))]

/-- The grim strategy $\widetilde{\sigma}_n$ associated to a baseline schedule `sched`:
as long as $P_{-n}$ follows `sched`, $P_n$ follows `sched`; if at any turn $P_{-n}$ deviates
from `sched`, $P_n$ uses $\sigma^D$ (shoots with probability $1$) in all subsequent turns
(Section 3.6). -/
def grimScheduleStrategy (n : Player) (sched : ℕ → Bool) : Strategy :=
  fun h ↦
    if h.currentState = .s11 then
      if opponentAligned n sched h.steps then
        if sched (h.round + 1) then 1 else 0
      else 1
    else 0

theorem grimScheduleStrategy_congr (n : Player) {sched₁ sched₂ : ℕ → Bool}
    (h : ∀ t ≥ 1, sched₁ t = sched₂ t) :
    grimScheduleStrategy n sched₁ = grimScheduleStrategy n sched₂ := by
  ext hist
  dsimp [grimScheduleStrategy]
  rw [opponentAligned_congr n hist.steps h, h (hist.round + 1) (by omega)]

theorem isAdmissibleStrategy_grimScheduleStrategy (n : Player) (sched : ℕ → Bool) :
    IsAdmissibleStrategy (grimScheduleStrategy n sched) := by
  refine ⟨fun h ↦ ?_, fun h hh ↦ by simp [grimScheduleStrategy, hh]⟩
  dsimp [grimScheduleStrategy]
  split_ifs <;> constructor <;> norm_num

@[simp]
theorem grimScheduleStrategy_initial_s11 (n : Player) (sched : ℕ → Bool) :
    grimScheduleStrategy n sched (FiniteHistory.initial .s11) =
      if sched 1 then 1 else 0 := rfl

/-- If opponent $P_{-n}$ follows `sched 1` at the first turn ($f_1(-n) = \mathrm{sched}(1)$), the
shifted grim strategy is the grim strategy for the shifted schedule $t \mapsto
\mathrm{sched}(t+1)$. -/
theorem shift_grimScheduleStrategy_of_eq (n : Player) (sched : ℕ → Bool)
    (s₀ : DuelState) (f₁ : Player → Bool) (h : f₁ n.other = sched 1) :
    shiftStrategy (grimScheduleStrategy n sched) s₀ f₁ =
      grimScheduleStrategy n (fun t ↦ sched (t + 1)) := by
  ext h'
  have hsteps : (h'.prependStep s₀ f₁).steps = (f₁, h'.s₀) :: h'.steps := rfl
  simp [shiftStrategy_def, grimScheduleStrategy, hsteps, h]
  rfl

/-- If opponent $P_{-n}$ deviates from `sched 1` at the first turn ($f_1(-n) \neq
\mathrm{sched}(1)$), the shifted grim strategy reverts permanently to $\sigma^D$
(`defectingStrategy`). -/
theorem shift_grimScheduleStrategy_of_ne (n : Player) (sched : ℕ → Bool)
    (s₀ : DuelState) (f₁ : Player → Bool) (h : f₁ n.other ≠ sched 1) :
    shiftStrategy (grimScheduleStrategy n sched) s₀ f₁ = defectingStrategy := by
  ext h'
  have hsteps : (h'.prependStep s₀ f₁).steps = (f₁, h'.s₀) :: h'.steps := rfl
  have hbeq : (f₁ n.other == sched 1) = false := beq_false_of_ne h
  simp [shiftStrategy_def, grimScheduleStrategy, hsteps, hbeq,
    defectingStrategy_def, stationaryHistStrategy_def, stationaryStrategy_def,
    StationaryStrategy.toStrategy_def]

/-- At each round $t$, mutual grim strategies $(\widetilde{\sigma}_1, \widetilde{\sigma}_2)$ induce
the exact same expected stage payoff as the underlying baseline schedule strategies
$(\sigma_1, \sigma_2)$. -/
theorem stepExpectedStagePayoff_grimScheduleStrategy_self (γ p₁ p₂ : ℝ) (n : Player) :
    ∀ t : ℕ, ∀ s₀ : DuelState, ∀ sched : ℕ → Bool,
      stepExpectedStagePayoff γ p₁ p₂ n t s₀
        (grimScheduleStrategy .P1 sched) (grimScheduleStrategy .P2 sched) =
      stepExpectedStagePayoff γ p₁ p₂ n t s₀
        (scheduleStrategy sched) (scheduleStrategy sched)
  | 0, s₀, _ => rfl
  | t + 1, s₀, sched => by
    by_cases hs₀ : s₀ = .s11
    · subst hs₀
      dsimp [stepExpectedStagePayoff]
      refine sum_congr rfl fun f _ ↦ sum_congr rfl fun s₁ _ ↦ ?_
      by_cases hf1 : f .P1 = sched 1
      · by_cases hf2 : f .P2 = sched 1
        · have hsh1 := shift_grimScheduleStrategy_of_eq .P1 sched .s11 f hf2
          have hsh2 := shift_grimScheduleStrategy_of_eq .P2 sched .s11 f hf1
          rw [hsh1, hsh2, shift_scheduleStrategy,
            stepExpectedStagePayoff_grimScheduleStrategy_self γ p₁ p₂ n t s₁
              (fun k ↦ sched (k + 1))]
        · have hja : jointActionProb (if sched 1 then 1 else 0)
              (if sched 1 then 1 else 0) f = 0 := by
            simp only [jointActionProb_def, actionProb_def]
            rcases hsc : sched 1 <;> rcases hfp2 : f .P2 <;> simp_all
          simp [hja]
      · have hja : jointActionProb (if sched 1 then 1 else 0)
            (if sched 1 then 1 else 0) f = 0 := by
          simp only [jointActionProb_def, actionProb_def]
          rcases hsc : sched 1 <;> rcases hfp1 : f .P1 <;> simp_all
        simp [hja]
    · rw [stepExpectedStagePayoff_of_ne_s11 γ p₁ p₂ n t hs₀,
        stepExpectedStagePayoff_of_ne_s11 γ p₁ p₂ n t hs₀]

/-- When both players use the grim strategy $\widetilde{\sigma}$ for the same schedule `sched`, no
deviation ever occurs on path, so the total expected payoff equals that of
`scheduleStrategy sched`. -/
theorem expectedPayoff_grimScheduleStrategy_self (γ p₁ p₂ : ℝ) (n : Player)
    (s₀ : DuelState) (sched : ℕ → Bool) :
    expectedPayoff γ p₁ p₂ n s₀
      (grimScheduleStrategy .P1 sched) (grimScheduleStrategy .P2 sched) =
    expectedPayoff γ p₁ p₂ n s₀ (scheduleStrategy sched) (scheduleStrategy sched) := by
  rw [expectedPayoff_def, expectedPayoff_def]
  congr 1
  ext t
  rw [stepExpectedStagePayoff_grimScheduleStrategy_self]

/-- The grim-cooperating strategy $\widetilde{\sigma}^C$ for player $P_n$ (Section 3.6). -/
def grimCooperatingStrategy (n : Player) : Strategy :=
  grimScheduleStrategy n (fun _ ↦ false)

theorem grimCooperatingStrategy_def (n : Player) :
    grimCooperatingStrategy n = grimScheduleStrategy n (fun _ ↦ false) := rfl

/-- The grim-defecting strategy $\widetilde{\sigma}^D$ for player $P_n$ (Section 3.6, item 1). -/
def grimDefectingStrategy (n : Player) : Strategy :=
  grimScheduleStrategy n (fun _ ↦ true)

/-- The grim-defecting strategy $\widetilde{\sigma}^D$ is identical to $\sigma^D$ (Section 3.6,
item 1). -/
@[simp]
theorem grimDefectingStrategy_eq_defectingStrategy (n : Player) :
    grimDefectingStrategy n = defectingStrategy := by
  ext h
  simp only [grimDefectingStrategy, grimScheduleStrategy, defectingStrategy_def,
    stationaryHistStrategy_def, stationaryStrategy_def, StationaryStrategy.toStrategy_def]
  split_ifs <;> rfl

/-- The grim-early-shooting strategy $\widetilde{\sigma}^{DC(K)}$ for player $P_n$ (Section 3.6,
item 2). -/
def grimEarlyShootingStrategy (n : Player) (K : ℕ) : Strategy :=
  grimScheduleStrategy n (earlyShootingSchedule K)

theorem grimEarlyShootingStrategy_def (n : Player) (K : ℕ) :
    grimEarlyShootingStrategy n K = grimScheduleStrategy n (earlyShootingSchedule K) := rfl

@[simp]
theorem grimEarlyShootingStrategy_zero (n : Player) :
    grimEarlyShootingStrategy n 0 = grimCooperatingStrategy n := by
  refine grimScheduleStrategy_congr n fun t ht ↦ ?_
  simp [earlyShootingSchedule_def]
  omega

/-- The grim-late-shooting strategy $\widetilde{\sigma}^{CD(K)}$ for player $P_n$ (Section 3.6,
item 3). -/
def grimLateShootingStrategy (n : Player) (K : ℕ) : Strategy :=
  grimScheduleStrategy n (lateShootingSchedule K)

theorem grimLateShootingStrategy_def (n : Player) (K : ℕ) :
    grimLateShootingStrategy n K = grimScheduleStrategy n (lateShootingSchedule K) := rfl

/-- The grim-periodic-shooting strategy $\widetilde{\sigma}^{P(M)}$ for player $P_n$ (Section 3.6,
item 4). -/
def grimPeriodicShootingStrategy (n : Player) (M : ℕ) : Strategy :=
  grimScheduleStrategy n (periodicOffsetSchedule M 0)

theorem grimPeriodicShootingStrategy_def (n : Player) (M : ℕ) :
    grimPeriodicShootingStrategy n M = grimScheduleStrategy n (periodicOffsetSchedule M 0) := rfl

theorem isAdmissibleStrategy_grimCooperating (n : Player) :
    IsAdmissibleStrategy (grimCooperatingStrategy n) :=
  isAdmissibleStrategy_grimScheduleStrategy n _

theorem isAdmissibleStrategy_grimEarlyShooting (n : Player) (K : ℕ) :
    IsAdmissibleStrategy (grimEarlyShootingStrategy n K) :=
  isAdmissibleStrategy_grimScheduleStrategy n _

theorem isAdmissibleStrategy_grimLateShooting (n : Player) (K : ℕ) :
    IsAdmissibleStrategy (grimLateShootingStrategy n K) :=
  isAdmissibleStrategy_grimScheduleStrategy n _

theorem isAdmissibleStrategy_grimPeriodicShooting (n : Player) (M : ℕ) :
    IsAdmissibleStrategy (grimPeriodicShootingStrategy n M) :=
  isAdmissibleStrategy_grimScheduleStrategy n _

end Papers.arxiv_2304_05024
