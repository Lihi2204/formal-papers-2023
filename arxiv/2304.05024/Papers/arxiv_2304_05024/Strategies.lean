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

public import Papers.arxiv_2304_05024.Game

/-!
# Stationary, Cooperating, Defecting, and Early-Shooting Strategies (Sections 3.1–3.4)

This module formalizes Subsections 3.1–3.4 of Section 3 ("Some Basic Strategies and Their Payoffs")
of Athanasios Kehagias, *On the Nash Equilibria of a Simple Discounted Duel* (`arXiv:2304.05024v1`):

- **Section 3.1**: The stationary strategy $\sigma^S(x)$, the Bellman equation (1), the closed-form
  expected payoff $V_n^S(x_1, x_2)$ (Equation (2)), and the normalized expected payoff
  $v_n^S(x_1, x_2)$ (Equation (3)).
- **Section 3.2**: The cooperating strategy $\sigma^C = \sigma^S(0)$ and its expected payoffs
  $V_n^C = \frac{1}{1-\gamma}$, $v_n^C = 1$.
- **Section 3.3**: The defecting strategy $\sigma^D = \sigma^S(1)$ and its expected payoffs
  $V_n^D$, $v_n^D$.
- **Section 3.4**: Deterministic round-schedule strategies, the early-shooting strategy
  $\sigma^{DC(K)}$ (shooting at rounds $1, \dots, K$), the finite-horizon expansion (Equation (4)),
  and the closed-form payoffs $V_n^{DC(K)}$, $v_n^{DC(K)}$.
-/

@[expose] public section

namespace Papers.arxiv_2304_05024

open Finset

/-! ## Section 3.1: The Stationary Strategy $\sigma^S$ -/

/-- Stationary strategy $\sigma^S(x)$ with shooting probability $\sigma_n(1,1) = x$ and
$\sigma_n(s) = 0$ for all $s \neq (1,1)$ (Section 3.1). -/
def stationaryStrategy (x : ℝ) : StationaryStrategy :=
  fun s ↦ if s = .s11 then x else 0

theorem stationaryStrategy_def (x : ℝ) (s : DuelState) :
    stationaryStrategy x s = if s = .s11 then x else 0 := rfl

/-- History-strategy embedding of the stationary strategy $\sigma^S(x)$. -/
def stationaryHistStrategy (x : ℝ) : Strategy :=
  (stationaryStrategy x).toStrategy

theorem stationaryHistStrategy_def (x : ℝ) :
    stationaryHistStrategy x = (stationaryStrategy x).toStrategy := rfl

@[simp]
theorem stationaryStrategy_s11 (x : ℝ) : stationaryStrategy x .s11 = x := rfl

@[simp]
theorem stationaryHistStrategy_initial_s11 (x : ℝ) :
    stationaryHistStrategy x (FiniteHistory.initial .s11) = x := rfl

@[simp]
theorem shift_stationaryHistStrategy (x : ℝ) (s₀ : DuelState) (f : Player → Bool) :
    shiftStrategy (stationaryHistStrategy x) s₀ f = stationaryHistStrategy x :=
  StationaryStrategy.shift_toStrategy (stationaryStrategy x) s₀ f

theorem isAdmissibleStationaryStrategy_stationaryStrategy {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    IsAdmissibleStationaryStrategy (stationaryStrategy x) :=
  ⟨⟨hx₀, hx₁⟩, fun s hs ↦ by simp [stationaryStrategy, hs]⟩

theorem isAdmissibleStrategy_stationaryHistStrategy {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    IsAdmissibleStrategy (stationaryHistStrategy x) :=
  (isAdmissibleStationaryStrategy_stationaryStrategy hx₀ hx₁).toStrategy

/-- Closed-form total expected payoff $V_1^S(x_1, x_2)$ for player $P_1$ under stationary strategies
$(x_1, x_2)$ (Section 3.1, Equation (2)). -/
noncomputable def stationaryExpectedPayoffP1 (γ p₁ p₂ x₁ x₂ : ℝ) : ℝ :=
  (1 - γ * (1 - p₁ * x₁ * (1 - p₂ * x₂))) /
    ((1 - γ) * (1 - γ * (1 - p₁ * x₁) * (1 - p₂ * x₂)))

/-- Closed-form normalized total expected payoff $v_1^S(x_1, x_2) = (1 - \gamma) V_1^S(x_1, x_2)$
for player $P_1$ (Section 3.1, Equation (3)). -/
noncomputable def stationaryNormalizedPayoffP1 (γ p₁ p₂ x₁ x₂ : ℝ) : ℝ :=
  (1 - γ * (1 - p₁ * x₁ * (1 - p₂ * x₂))) /
    (1 - γ * (1 - p₁ * x₁) * (1 - p₂ * x₂))

theorem stationaryNormalizedPayoffP1_def (γ p₁ p₂ x₁ x₂ : ℝ) :
    stationaryNormalizedPayoffP1 γ p₁ p₂ x₁ x₂ =
      (1 - γ * (1 - p₁ * x₁ * (1 - p₂ * x₂))) /
        (1 - γ * (1 - p₁ * x₁) * (1 - p₂ * x₂)) := rfl

/-- Closed-form total expected payoff $V_2^S(x_1, x_2)$ for player $P_2$, obtained by interchanging
indices $1$ and $2$ in Equation (2) (Section 3.1). -/
noncomputable def stationaryExpectedPayoffP2 (γ p₁ p₂ x₁ x₂ : ℝ) : ℝ :=
  stationaryExpectedPayoffP1 γ p₂ p₁ x₂ x₁

/-- Closed-form normalized total expected payoff $v_2^S(x_1, x_2)$ for player $P_2$
(Section 3.1). -/
noncomputable def stationaryNormalizedPayoffP2 (γ p₁ p₂ x₁ x₂ : ℝ) : ℝ :=
  stationaryNormalizedPayoffP1 γ p₂ p₁ x₂ x₁

theorem stationaryNormalizedPayoffP2_def (γ p₁ p₂ x₁ x₂ : ℝ) :
    stationaryNormalizedPayoffP2 γ p₁ p₂ x₁ x₂ =
      stationaryNormalizedPayoffP1 γ p₂ p₁ x₂ x₁ := rfl

/-- Strict positivity of the stationary denominator factor
$1 - \gamma(1 - p_1 x_1)(1 - p_2 x_2) > 0$ for $\gamma \in [0, 1)$, $p_1, p_2 \in [0, 1]$, and
$x_1, x_2 \in [0, 1]$. -/
theorem one_sub_gamma_mul_surv_pos {γ p₁ p₂ x₁ x₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hx₁₀ : 0 ≤ x₁) (hx₁₁ : x₁ ≤ 1) (hx₂₀ : 0 ≤ x₂) (hx₂₁ : x₂ ≤ 1) :
    0 < 1 - γ * (1 - p₁ * x₁) * (1 - p₂ * x₂) := by
  have h1 : 0 ≤ 1 - p₁ * x₁ := by nlinarith
  have h2 : 1 - p₁ * x₁ ≤ 1 := by nlinarith
  have h3 : 0 ≤ 1 - p₂ * x₂ := by nlinarith
  have h4 : 1 - p₂ * x₂ ≤ 1 := by nlinarith
  have h5 : (1 - p₁ * x₁) * (1 - p₂ * x₂) ≤ 1 := by nlinarith
  have h6 : γ * ((1 - p₁ * x₁) * (1 - p₂ * x₂)) ≤ γ * 1 :=
    mul_le_mul_of_nonneg_left h5 hγ₀
  linarith

/-- One-step Bellman equation for $V_1^S = \overline{Q}_1((1,1), x_1, x_2)$ (Section 3.1,
Equation (1)). -/
theorem expectedPayoff_stationary_bellman_P1 {γ p₁ p₂ x₁ x₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hx₁₀ : 0 ≤ x₁) (hx₁₁ : x₁ ≤ 1) (hx₂₀ : 0 ≤ x₂) (hx₂₁ : x₂ ≤ 1) :
    expectedPayoff γ p₁ p₂ .P1 .s11 (stationaryHistStrategy x₁) (stationaryHistStrategy x₂) =
      1 + γ * p₁ * x₁ * (x₂ * (1 - p₂) + (1 - x₂)) * (1 / (1 - γ)) +
        γ * (x₁ * (1 - p₁) + (1 - x₁)) * (x₂ * (1 - p₂) + (1 - x₂)) *
          expectedPayoff γ p₁ p₂ .P1 .s11
            (stationaryHistStrategy x₁) (stationaryHistStrategy x₂) := by
  have h₁ := isAdmissibleStrategy_stationaryHistStrategy hx₁₀ hx₁₁
  have h₂ := isAdmissibleStrategy_stationaryHistStrategy hx₂₀ hx₂₁
  nth_rw 1 [expectedPayoff_s11_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1 h₁ h₂]
  simp only [stationaryHistStrategy_initial_s11, stagePayoff_s10_P1, stagePayoff_s01_P1, mul_zero,
    add_zero, shift_stationaryHistStrategy]
  have hrew :
      ∑ f : Player → Bool,
        jointActionProb x₁ x₂ f *
          (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
            transitionProb p₁ p₂ .s11 f .s11 *
              expectedPayoff γ p₁ p₂ .P1 .s11
                (stationaryHistStrategy x₁) (stationaryHistStrategy x₂)) =
      (∑ f : Player → Bool, jointActionProb x₁ x₂ f * transitionProb p₁ p₂ .s11 f .s10) *
        (1 / (1 - γ)) +
      (∑ f : Player → Bool, jointActionProb x₁ x₂ f * transitionProb p₁ p₂ .s11 f .s11) *
        expectedPayoff γ p₁ p₂ .P1 .s11
          (stationaryHistStrategy x₁) (stationaryHistStrategy x₂) := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun f _ ↦ by ring
  rw [hrew, sum_jointActionProb_mul_transitionProb_s11,
    sum_jointActionProb_mul_transitionProb_s11]
  ring

/-- One-step Bellman equation for $V_2^S = \overline{Q}_2((1,1), x_1, x_2)$ (Section 3.1). -/
theorem expectedPayoff_stationary_bellman_P2 {γ p₁ p₂ x₁ x₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hx₁₀ : 0 ≤ x₁) (hx₁₁ : x₁ ≤ 1) (hx₂₀ : 0 ≤ x₂) (hx₂₁ : x₂ ≤ 1) :
    expectedPayoff γ p₁ p₂ .P2 .s11 (stationaryHistStrategy x₁) (stationaryHistStrategy x₂) =
      1 + γ * p₂ * x₂ * (x₁ * (1 - p₁) + (1 - x₁)) * (1 / (1 - γ)) +
        γ * (x₁ * (1 - p₁) + (1 - x₁)) * (x₂ * (1 - p₂) + (1 - x₂)) *
          expectedPayoff γ p₁ p₂ .P2 .s11
            (stationaryHistStrategy x₁) (stationaryHistStrategy x₂) := by
  have h₁ := isAdmissibleStrategy_stationaryHistStrategy hx₁₀ hx₁₁
  have h₂ := isAdmissibleStrategy_stationaryHistStrategy hx₂₀ hx₂₁
  nth_rw 1 [expectedPayoff_s11_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2 h₁ h₂]
  simp only [stationaryHistStrategy_initial_s11, stagePayoff_s10_P2, stagePayoff_s01_P2, mul_zero,
    zero_add, shift_stationaryHistStrategy]
  have hrew :
      ∑ f : Player → Bool,
        jointActionProb x₁ x₂ f *
          (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
            transitionProb p₁ p₂ .s11 f .s11 *
              expectedPayoff γ p₁ p₂ .P2 .s11
                (stationaryHistStrategy x₁) (stationaryHistStrategy x₂)) =
      (∑ f : Player → Bool, jointActionProb x₁ x₂ f * transitionProb p₁ p₂ .s11 f .s01) *
        (1 / (1 - γ)) +
      (∑ f : Player → Bool, jointActionProb x₁ x₂ f * transitionProb p₁ p₂ .s11 f .s11) *
        expectedPayoff γ p₁ p₂ .P2 .s11
          (stationaryHistStrategy x₁) (stationaryHistStrategy x₂) := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun f _ ↦ by ring
  rw [hrew, sum_jointActionProb_mul_transitionProb_s11,
    sum_jointActionProb_mul_transitionProb_s11]
  ring

/-- Solution of Equation (1): closed-form formula for $V_1^S(x_1, x_2) =
\overline{Q}_1((1,1), x_1, x_2)$ (Section 3.1, Equation (2)). -/
theorem expectedPayoff_stationary_P1_eq {γ p₁ p₂ x₁ x₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hx₁₀ : 0 ≤ x₁) (hx₁₁ : x₁ ≤ 1) (hx₂₀ : 0 ≤ x₂) (hx₂₁ : x₂ ≤ 1) :
    expectedPayoff γ p₁ p₂ .P1 .s11 (stationaryHistStrategy x₁) (stationaryHistStrategy x₂) =
      stationaryExpectedPayoffP1 γ p₁ p₂ x₁ x₂ := by
  have hbell := expectedPayoff_stationary_bellman_P1 hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    hx₁₀ hx₁₁ hx₂₀ hx₂₁
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hden2 : 1 - γ * (1 - p₁ * x₁) * (1 - p₂ * x₂) ≠ 0 :=
    (one_sub_gamma_mul_surv_pos hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hx₁₀ hx₁₁ hx₂₀ hx₂₁).ne'
  set V := expectedPayoff γ p₁ p₂ .P1 .s11 (stationaryHistStrategy x₁) (stationaryHistStrategy x₂)
  have hlin : V * (1 - γ * (1 - p₁ * x₁) * (1 - p₂ * x₂)) =
      1 + γ * p₁ * x₁ * (1 - p₂ * x₂) * (1 / (1 - γ)) := by
    linarith [hbell]
  unfold stationaryExpectedPayoffP1
  rw [eq_div_iff (mul_ne_zero hden1 hden2)]
  have hmul : V * ((1 - γ) * (1 - γ * (1 - p₁ * x₁) * (1 - p₂ * x₂))) =
      (1 - γ) * (V * (1 - γ * (1 - p₁ * x₁) * (1 - p₂ * x₂))) := by ring
  rw [hmul, hlin]
  field_simp [hden1]
  ring

/-- Closed-form formula for $V_2^S(x_1, x_2) = \overline{Q}_2((1,1), x_1, x_2)$ (Section 3.1). -/
theorem expectedPayoff_stationary_P2_eq {γ p₁ p₂ x₁ x₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hx₁₀ : 0 ≤ x₁) (hx₁₁ : x₁ ≤ 1) (hx₂₀ : 0 ≤ x₂) (hx₂₁ : x₂ ≤ 1) :
    expectedPayoff γ p₁ p₂ .P2 .s11 (stationaryHistStrategy x₁) (stationaryHistStrategy x₂) =
      stationaryExpectedPayoffP2 γ p₁ p₂ x₁ x₂ := by
  have hbell := expectedPayoff_stationary_bellman_P2 hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    hx₁₀ hx₁₁ hx₂₀ hx₂₁
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hden2 : 1 - γ * (1 - p₂ * x₂) * (1 - p₁ * x₁) ≠ 0 :=
    (one_sub_gamma_mul_surv_pos hγ₀ hγ₁ hp₂₀ hp₂₁ hp₁₀ hp₁₁ hx₂₀ hx₂₁ hx₁₀ hx₁₁).ne'
  set V := expectedPayoff γ p₁ p₂ .P2 .s11 (stationaryHistStrategy x₁) (stationaryHistStrategy x₂)
  have hlin : V * (1 - γ * (1 - p₂ * x₂) * (1 - p₁ * x₁)) =
      1 + γ * p₂ * x₂ * (1 - p₁ * x₁) * (1 / (1 - γ)) := by
    linarith [hbell]
  unfold stationaryExpectedPayoffP2 stationaryExpectedPayoffP1
  rw [eq_div_iff (mul_ne_zero hden1 hden2)]
  have hmul : V * ((1 - γ) * (1 - γ * (1 - p₂ * x₂) * (1 - p₁ * x₁))) =
      (1 - γ) * (V * (1 - γ * (1 - p₂ * x₂) * (1 - p₁ * x₁))) := by ring
  rw [hmul, hlin]
  field_simp [hden1]
  ring

/-- Closed-form formula for the normalized expected payoff $v_1^S(x_1, x_2) =
(1 - \gamma)\overline{Q}_1((1,1), x_1, x_2)$ (Section 3.1, Equation (3)). -/
theorem normalizedExpectedPayoff_stationary_P1_eq {γ p₁ p₂ x₁ x₂ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hx₁₀ : 0 ≤ x₁) (hx₁₁ : x₁ ≤ 1) (hx₂₀ : 0 ≤ x₂) (hx₂₁ : x₂ ≤ 1) :
    normalizedExpectedPayoff γ p₁ p₂ .P1 .s11
        (stationaryHistStrategy x₁) (stationaryHistStrategy x₂) =
      stationaryNormalizedPayoffP1 γ p₁ p₂ x₁ x₂ := by
  rw [normalizedExpectedPayoff_def]
  unfold stationaryNormalizedPayoffP1
  rw [expectedPayoff_stationary_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hx₁₀ hx₁₁ hx₂₀ hx₂₁]
  unfold stationaryExpectedPayoffP1
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  rw [← mul_div_assoc, mul_div_mul_left _ _ hden1]

/-- Closed-form formula for the normalized expected payoff $v_2^S(x_1, x_2) =
(1 - \gamma)\overline{Q}_2((1,1), x_1, x_2)$ (Section 3.1). -/
theorem normalizedExpectedPayoff_stationary_P2_eq {γ p₁ p₂ x₁ x₂ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hx₁₀ : 0 ≤ x₁) (hx₁₁ : x₁ ≤ 1) (hx₂₀ : 0 ≤ x₂) (hx₂₁ : x₂ ≤ 1) :
    normalizedExpectedPayoff γ p₁ p₂ .P2 .s11
        (stationaryHistStrategy x₁) (stationaryHistStrategy x₂) =
      stationaryNormalizedPayoffP2 γ p₁ p₂ x₁ x₂ := by
  rw [normalizedExpectedPayoff_def]
  unfold stationaryNormalizedPayoffP2 stationaryNormalizedPayoffP1
  rw [expectedPayoff_stationary_P2_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hx₁₀ hx₁₁ hx₂₀ hx₂₁]
  unfold stationaryExpectedPayoffP2 stationaryExpectedPayoffP1
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  rw [← mul_div_assoc, mul_div_mul_left _ _ hden1]

/-! ## Section 3.2: The Cooperating Strategy $\sigma^C$ -/

/-- The stationary cooperating strategy $\sigma^C$ defined by $\sigma^C(1,1) = 0$ (never shoots,
Section 3.2). -/
def cooperatingStationaryStrategy : StationaryStrategy :=
  stationaryStrategy 0

/-- The cooperating strategy $\sigma^C$ as a history strategy (Section 3.2). -/
def cooperatingStrategy : Strategy :=
  stationaryHistStrategy 0

theorem isAdmissibleStationaryStrategy_cooperating :
    IsAdmissibleStationaryStrategy cooperatingStationaryStrategy :=
  isAdmissibleStationaryStrategy_stationaryStrategy le_rfl zero_le_one

theorem isAdmissibleStrategy_cooperating : IsAdmissibleStrategy cooperatingStrategy :=
  isAdmissibleStrategy_stationaryHistStrategy le_rfl zero_le_one

@[simp]
theorem shift_cooperatingStrategy (s₀ : DuelState) (f : Player → Bool) :
    shiftStrategy cooperatingStrategy s₀ f = cooperatingStrategy :=
  shift_stationaryHistStrategy 0 s₀ f

/-- Expected total payoff $V_n^C = \frac{1}{1-\gamma}$ under mutual cooperation $(\sigma^C,
\sigma^C)$ (Section 3.2). -/
noncomputable def cooperatingExpectedPayoff (γ : ℝ) : ℝ :=
  1 / (1 - γ)

theorem cooperatingExpectedPayoff_def (γ : ℝ) :
    cooperatingExpectedPayoff γ = 1 / (1 - γ) := rfl

/-- Normalized expected total payoff $v_n^C = 1$ under mutual cooperation $(\sigma^C, \sigma^C)$
(Section 3.2). -/
def cooperatingNormalizedPayoff : ℝ := 1

/-- Under $(\sigma^C, \sigma^C)$, each player receives expected total payoff
$V_n^C = \frac{1}{1-\gamma}$ (Section 3.2). -/
theorem expectedPayoff_cooperating_eq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (n : Player) :
    expectedPayoff γ p₁ p₂ n .s11 cooperatingStrategy cooperatingStrategy =
      cooperatingExpectedPayoff γ := by
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  cases n with
  | P1 =>
    unfold cooperatingStrategy cooperatingExpectedPayoff
    rw [expectedPayoff_stationary_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      le_rfl zero_le_one le_rfl zero_le_one]
    unfold stationaryExpectedPayoffP1
    field_simp [hden1]
    ring
  | P2 =>
    unfold cooperatingStrategy cooperatingExpectedPayoff
    rw [expectedPayoff_stationary_P2_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      le_rfl zero_le_one le_rfl zero_le_one]
    unfold stationaryExpectedPayoffP2 stationaryExpectedPayoffP1
    field_simp [hden1]
    ring

/-- Under $(\sigma^C, \sigma^C)$, each player receives normalized expected payoff $v_n^C = 1$
(Section 3.2). -/
theorem normalizedExpectedPayoff_cooperating_eq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (n : Player) :
    normalizedExpectedPayoff γ p₁ p₂ n .s11 cooperatingStrategy cooperatingStrategy =
      cooperatingNormalizedPayoff := by
  rw [normalizedExpectedPayoff_def]
  unfold cooperatingNormalizedPayoff
  rw [expectedPayoff_cooperating_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ n]
  unfold cooperatingExpectedPayoff
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  exact mul_one_div_cancel hden1

/-! ## Section 3.3: The Defecting Strategy $\sigma^D$ -/

/-- The stationary defecting strategy $\sigma^D$ defined by $\sigma^D(1,1) = 1$ (always shoots
with probability one, Section 3.3). -/
def defectingStationaryStrategy : StationaryStrategy :=
  stationaryStrategy 1

/-- The defecting strategy $\sigma^D$ as a history strategy (Section 3.3). -/
def defectingStrategy : Strategy :=
  stationaryHistStrategy 1

theorem defectingStrategy_def :
    defectingStrategy = stationaryHistStrategy 1 := rfl

theorem isAdmissibleStationaryStrategy_defecting :
    IsAdmissibleStationaryStrategy defectingStationaryStrategy :=
  isAdmissibleStationaryStrategy_stationaryStrategy zero_le_one le_rfl

theorem isAdmissibleStrategy_defecting : IsAdmissibleStrategy defectingStrategy :=
  isAdmissibleStrategy_stationaryHistStrategy zero_le_one le_rfl

@[simp]
theorem shift_defectingStrategy (s₀ : DuelState) (f : Player → Bool) :
    shiftStrategy defectingStrategy s₀ f = defectingStrategy :=
  shift_stationaryHistStrategy 1 s₀ f

/-- Expected total payoff $V_1^D = \frac{1 - \gamma(1 - p_1(1 - p_2))}{(1 - \gamma)(1 -
\gamma(1 - p_1)(1 - p_2))}$ for player $P_1$ under $(\sigma^D, \sigma^D)$ (Section 3.3). -/
noncomputable def defectingExpectedPayoffP1 (γ p₁ p₂ : ℝ) : ℝ :=
  (1 - γ * (1 - p₁ * (1 - p₂))) / ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))

theorem defectingExpectedPayoffP1_def (γ p₁ p₂ : ℝ) :
    defectingExpectedPayoffP1 γ p₁ p₂ =
      (1 - γ * (1 - p₁ * (1 - p₂))) / ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) := rfl

/-- Normalized expected total payoff $v_1^D = \frac{1 - \gamma(1 - p_1(1 - p_2))}{1 -
\gamma(1 - p_1)(1 - p_2)}$ for player $P_1$ under $(\sigma^D, \sigma^D)$ (Section 3.3). -/
noncomputable def defectingNormalizedPayoffP1 (γ p₁ p₂ : ℝ) : ℝ :=
  (1 - γ * (1 - p₁ * (1 - p₂))) / (1 - γ * (1 - p₁) * (1 - p₂))

/-- Expected total payoff $V_2^D$ for player $P_2$ under $(\sigma^D, \sigma^D)$ (Section 3.3). -/
noncomputable def defectingExpectedPayoffP2 (γ p₁ p₂ : ℝ) : ℝ :=
  defectingExpectedPayoffP1 γ p₂ p₁

theorem defectingExpectedPayoffP2_def (γ p₁ p₂ : ℝ) :
    defectingExpectedPayoffP2 γ p₁ p₂ = defectingExpectedPayoffP1 γ p₂ p₁ := rfl

/-- Normalized expected total payoff $v_2^D$ for player $P_2$ under $(\sigma^D, \sigma^D)$
(Section 3.3). -/
noncomputable def defectingNormalizedPayoffP2 (γ p₁ p₂ : ℝ) : ℝ :=
  defectingNormalizedPayoffP1 γ p₂ p₁

/-- Under $(\sigma^D, \sigma^D)$, player $P_1$'s expected total payoff is $V_1^D$ (Section 3.3). -/
theorem expectedPayoff_defecting_P1_eq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    expectedPayoff γ p₁ p₂ .P1 .s11 defectingStrategy defectingStrategy =
      defectingExpectedPayoffP1 γ p₁ p₂ := by
  unfold defectingStrategy defectingExpectedPayoffP1
  rw [expectedPayoff_stationary_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    zero_le_one le_rfl zero_le_one le_rfl]
  unfold stationaryExpectedPayoffP1
  ring

/-- Under $(\sigma^D, \sigma^D)$, player $P_2$'s expected total payoff is $V_2^D$ (Section 3.3). -/
theorem expectedPayoff_defecting_P2_eq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    expectedPayoff γ p₁ p₂ .P2 .s11 defectingStrategy defectingStrategy =
      defectingExpectedPayoffP2 γ p₁ p₂ := by
  unfold defectingStrategy defectingExpectedPayoffP2 defectingExpectedPayoffP1
  rw [expectedPayoff_stationary_P2_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    zero_le_one le_rfl zero_le_one le_rfl]
  unfold stationaryExpectedPayoffP2 stationaryExpectedPayoffP1
  ring

/-- Under $(\sigma^D, \sigma^D)$, player $P_1$'s normalized expected payoff is $v_1^D$
(Section 3.3). -/
theorem normalizedExpectedPayoff_defecting_P1_eq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    normalizedExpectedPayoff γ p₁ p₂ .P1 .s11 defectingStrategy defectingStrategy =
      defectingNormalizedPayoffP1 γ p₁ p₂ := by
  rw [normalizedExpectedPayoff_def]
  unfold defectingNormalizedPayoffP1
  rw [expectedPayoff_defecting_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁]
  unfold defectingExpectedPayoffP1
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  rw [← mul_div_assoc, mul_div_mul_left _ _ hden1]

/-- Under $(\sigma^D, \sigma^D)$, player $P_2$'s normalized expected payoff is $v_2^D$
(Section 3.3). -/
theorem normalizedExpectedPayoff_defecting_P2_eq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    normalizedExpectedPayoff γ p₁ p₂ .P2 .s11 defectingStrategy defectingStrategy =
      defectingNormalizedPayoffP2 γ p₁ p₂ := by
  rw [normalizedExpectedPayoff_def]
  unfold defectingNormalizedPayoffP2 defectingNormalizedPayoffP1
  rw [expectedPayoff_defecting_P2_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁]
  unfold defectingExpectedPayoffP2 defectingExpectedPayoffP1
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  rw [← mul_div_assoc, mul_div_mul_left _ _ hden1]

/-! ## Deterministic Round-Schedule Strategies -/

/-- Deterministic nonstationary strategy defined by a round shooting schedule `sched : ℕ → Bool` on
turns $t = h.\mathrm{round} + 1 \in \{1, 2, \dots\}$. -/
def scheduleStrategy (sched : ℕ → Bool) : Strategy :=
  fun h ↦ if h.currentState = .s11 then (if sched (h.round + 1) then 1 else 0) else 0

theorem scheduleStrategy_def (sched : ℕ → Bool) (h : FiniteHistory) :
    scheduleStrategy sched h =
      if h.currentState = .s11 then (if sched (h.round + 1) then 1 else 0) else 0 := rfl

theorem isAdmissibleStrategy_scheduleStrategy (sched : ℕ → Bool) :
    IsAdmissibleStrategy (scheduleStrategy sched) := by
  refine ⟨fun h ↦ ?_, fun h hh ↦ by simp [scheduleStrategy, hh]⟩
  dsimp [scheduleStrategy]
  split_ifs <;> constructor <;> norm_num

@[simp]
theorem scheduleStrategy_initial_s11 (sched : ℕ → Bool) :
    scheduleStrategy sched (FiniteHistory.initial .s11) = if sched 1 then 1 else 0 := rfl

@[simp]
theorem shift_scheduleStrategy (sched : ℕ → Bool) (s₀ : DuelState) (f : Player → Bool) :
    shiftStrategy (scheduleStrategy sched) s₀ f =
      scheduleStrategy (fun t ↦ sched (t + 1)) := by
  ext h'
  simp [shiftStrategy_def, scheduleStrategy]
  rfl

theorem scheduleStrategy_const_false :
    scheduleStrategy (fun _ ↦ false) = cooperatingStrategy := by
  ext h
  simp [scheduleStrategy, cooperatingStrategy, stationaryHistStrategy, stationaryStrategy,
    StationaryStrategy.toStrategy_def]

theorem scheduleStrategy_const_true :
    scheduleStrategy (fun _ ↦ true) = defectingStrategy := by
  ext h
  simp [scheduleStrategy, defectingStrategy, stationaryHistStrategy, stationaryStrategy,
    StationaryStrategy.toStrategy_def]

/-- One-step Bellman reduction when both players use `scheduleStrategy sched` and `sched 1 = true`
(both shoot at turn $1$). -/
theorem expectedPayoff_scheduleStrategy_of_true {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (sched : ℕ → Bool) (h1 : sched 1 = true) :
    expectedPayoff γ p₁ p₂ .P1 .s11 (scheduleStrategy sched) (scheduleStrategy sched) =
      1 + γ * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
        (1 - p₁) * (1 - p₂) *
          expectedPayoff γ p₁ p₂ .P1 .s11
            (scheduleStrategy (fun t ↦ sched (t + 1)))
            (scheduleStrategy (fun t ↦ sched (t + 1)))) := by
  have hadm := isAdmissibleStrategy_scheduleStrategy sched
  nth_rw 1 [expectedPayoff_s11_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1 hadm hadm]
  simp only [scheduleStrategy_initial_s11, h1, ↓reduceIte, stagePayoff_s10_P1, stagePayoff_s01_P1,
    mul_zero, add_zero, shift_scheduleStrategy]
  have hrew :
      ∑ f : Player → Bool,
        jointActionProb 1 1 f *
          (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
            transitionProb p₁ p₂ .s11 f .s11 *
              expectedPayoff γ p₁ p₂ .P1 .s11
                (scheduleStrategy (fun t ↦ sched (t + 1)))
                (scheduleStrategy (fun t ↦ sched (t + 1)))) =
      (∑ f : Player → Bool, jointActionProb 1 1 f * transitionProb p₁ p₂ .s11 f .s10) *
        (1 / (1 - γ)) +
      (∑ f : Player → Bool, jointActionProb 1 1 f * transitionProb p₁ p₂ .s11 f .s11) *
        expectedPayoff γ p₁ p₂ .P1 .s11
          (scheduleStrategy (fun t ↦ sched (t + 1)))
          (scheduleStrategy (fun t ↦ sched (t + 1))) := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun f _ ↦ by ring
  rw [hrew, sum_jointActionProb_mul_transitionProb_s11,
    sum_jointActionProb_mul_transitionProb_s11]
  ring

/-- One-step Bellman reduction when both players use `scheduleStrategy sched` and
`sched 1 = false` (neither shoots at turn $1$). -/
theorem expectedPayoff_scheduleStrategy_of_false {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (sched : ℕ → Bool) (h1 : sched 1 = false) :
    expectedPayoff γ p₁ p₂ .P1 .s11 (scheduleStrategy sched) (scheduleStrategy sched) =
      1 + γ * expectedPayoff γ p₁ p₂ .P1 .s11
        (scheduleStrategy (fun t ↦ sched (t + 1)))
        (scheduleStrategy (fun t ↦ sched (t + 1))) := by
  have hadm := isAdmissibleStrategy_scheduleStrategy sched
  nth_rw 1 [expectedPayoff_s11_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1 hadm hadm]
  simp only [scheduleStrategy_initial_s11, h1, Bool.false_eq_true, ↓reduceIte, stagePayoff_s10_P1,
    stagePayoff_s01_P1, mul_zero, add_zero, shift_scheduleStrategy]
  have hrew :
      ∑ f : Player → Bool,
        jointActionProb 0 0 f *
          (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
            transitionProb p₁ p₂ .s11 f .s11 *
              expectedPayoff γ p₁ p₂ .P1 .s11
                (scheduleStrategy (fun t ↦ sched (t + 1)))
                (scheduleStrategy (fun t ↦ sched (t + 1)))) =
      (∑ f : Player → Bool, jointActionProb 0 0 f * transitionProb p₁ p₂ .s11 f .s10) *
        (1 / (1 - γ)) +
      (∑ f : Player → Bool, jointActionProb 0 0 f * transitionProb p₁ p₂ .s11 f .s11) *
        expectedPayoff γ p₁ p₂ .P1 .s11
          (scheduleStrategy (fun t ↦ sched (t + 1)))
          (scheduleStrategy (fun t ↦ sched (t + 1))) := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun f _ ↦ by ring
  rw [hrew, sum_jointActionProb_mul_transitionProb_s11,
    sum_jointActionProb_mul_transitionProb_s11]
  ring

/-! ## Section 3.4: The Early-Shooting Strategy $\sigma^{DC(K)}$ -/

/-- Baseline schedule for $\sigma^{DC(K)}$: shoot at turns $t \in \{1, 2, \dots, K\}$ (Section
3.4). -/
def earlyShootingSchedule (K : ℕ) (t : ℕ) : Bool :=
  decide (t ≤ K)

theorem earlyShootingSchedule_def (K : ℕ) (t : ℕ) :
    earlyShootingSchedule K t = decide (t ≤ K) := rfl

/-- The nonstationary early-shooting strategy $\sigma^{DC(K)}$, which shoots with probability one
only at times $1, 2, \dots, K$ (Section 3.4). -/
def earlyShootingStrategy (K : ℕ) : Strategy :=
  scheduleStrategy (earlyShootingSchedule K)

theorem earlyShootingStrategy_def (K : ℕ) :
    earlyShootingStrategy K = scheduleStrategy (earlyShootingSchedule K) := rfl

theorem isAdmissibleStrategy_earlyShooting (K : ℕ) :
    IsAdmissibleStrategy (earlyShootingStrategy K) :=
  isAdmissibleStrategy_scheduleStrategy (earlyShootingSchedule K)

theorem earlyShootingStrategy_zero :
    earlyShootingStrategy 0 = cooperatingStrategy := by
  rw [earlyShootingStrategy, ← scheduleStrategy_const_false]
  ext h
  simp [scheduleStrategy, earlyShootingSchedule]

@[simp]
theorem shift_earlyShootingStrategy (K : ℕ) (s₀ : DuelState) (f : Player → Bool) :
    shiftStrategy (earlyShootingStrategy (K + 1)) s₀ f = earlyShootingStrategy K := by
  unfold earlyShootingStrategy
  rw [shift_scheduleStrategy]
  congr 1

/-- Closed-form expected total payoff $V_1^{DC(K)} =
\frac{1 + \gamma^{K+1}(1 - p_1)^K(1 - p_2)^K p_2 - \gamma(1 - p_1 + p_1 p_2)}{(1 - \gamma)(1 -
\gamma(1 - p_1)(1 - p_2))}$ for player $P_1$ (Section 3.4). -/
noncomputable def earlyShootingExpectedPayoffP1 (γ p₁ p₂ : ℝ) (K : ℕ) : ℝ :=
  (1 + γ ^ (K + 1) * (1 - p₁) ^ K * (1 - p₂) ^ K * p₂ - γ * (1 - p₁ + p₁ * p₂)) /
    ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))

theorem earlyShootingExpectedPayoffP1_def (γ p₁ p₂ : ℝ) (K : ℕ) :
    earlyShootingExpectedPayoffP1 γ p₁ p₂ K =
      (1 + γ ^ (K + 1) * (1 - p₁) ^ K * (1 - p₂) ^ K * p₂ - γ * (1 - p₁ + p₁ * p₂)) /
        ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) := rfl

/-- Closed-form normalized expected total payoff $v_1^{DC(K)} = (1 - \gamma) V_1^{DC(K)}$ for
player $P_1$ (Section 3.4). -/
noncomputable def earlyShootingNormalizedPayoffP1 (γ p₁ p₂ : ℝ) (K : ℕ) : ℝ :=
  (1 + γ ^ (K + 1) * (1 - p₁) ^ K * (1 - p₂) ^ K * p₂ - γ * (1 - p₁ + p₁ * p₂)) /
    (1 - γ * (1 - p₁) * (1 - p₂))

/-- Closed-form expected total payoff $V_2^{DC(K)}$ for player $P_2$ (Section 3.4). -/
noncomputable def earlyShootingExpectedPayoffP2 (γ p₁ p₂ : ℝ) (K : ℕ) : ℝ :=
  earlyShootingExpectedPayoffP1 γ p₂ p₁ K

theorem earlyShootingExpectedPayoffP2_def (γ p₁ p₂ : ℝ) (K : ℕ) :
    earlyShootingExpectedPayoffP2 γ p₁ p₂ K =
      earlyShootingExpectedPayoffP1 γ p₂ p₁ K := rfl

/-- Closed-form normalized expected total payoff $v_2^{DC(K)}$ for player $P_2$ (Section 3.4). -/
noncomputable def earlyShootingNormalizedPayoffP2 (γ p₁ p₂ : ℝ) (K : ℕ) : ℝ :=
  earlyShootingNormalizedPayoffP1 γ p₂ p₁ K

/-- One-step recursion for $\overline{Q}_1((1,1), \sigma^{DC(K+1)}, \sigma^{DC(K+1)})$. -/
theorem expectedPayoff_earlyShooting_succ {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (K : ℕ) :
    expectedPayoff γ p₁ p₂ .P1 .s11
        (earlyShootingStrategy (K + 1)) (earlyShootingStrategy (K + 1)) =
      1 + γ * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
        (1 - p₁) * (1 - p₂) *
          expectedPayoff γ p₁ p₂ .P1 .s11
            (earlyShootingStrategy K) (earlyShootingStrategy K)) := by
  have h := expectedPayoff_scheduleStrategy_of_true hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    (earlyShootingSchedule (K + 1)) (by simp [earlyShootingSchedule])
  have hshift : (fun t ↦ earlyShootingSchedule (K + 1) (t + 1)) = earlyShootingSchedule K := by
    ext t; simp [earlyShootingSchedule]
  simpa [earlyShootingStrategy, hshift] using h

/-- Equation (4) expansion for $V_1^{DC(K)}$ (Section 3.4, Equation (4)). -/
theorem expectedPayoff_earlyShooting_expansion {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (K : ℕ) :
    expectedPayoff γ p₁ p₂ .P1 .s11 (earlyShootingStrategy K) (earlyShootingStrategy K) =
      (∑ k ∈ range K,
        γ ^ k * ((1 - p₁) ^ k * (1 - p₂) ^ k +
          γ * (1 - p₁) ^ k * p₁ * (1 - p₂) ^ (k + 1) * (1 / (1 - γ)))) +
      γ ^ K * (1 - p₁) ^ K * (1 - p₂) ^ K * cooperatingExpectedPayoff γ := by
  induction K with
  | zero =>
    simp [earlyShootingStrategy_zero,
      expectedPayoff_cooperating_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1]
  | succ K ih =>
    rw [expectedPayoff_earlyShooting_succ hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ K, ih]
    rw [sum_range_succ']
    have hsum :
        (1 - p₁) * (1 - p₂) *
          ∑ k ∈ range K,
            γ ^ k * ((1 - p₁) ^ k * (1 - p₂) ^ k +
              γ * (1 - p₁) ^ k * p₁ * (1 - p₂) ^ (k + 1) * (1 / (1 - γ))) =
        ∑ k ∈ range K,
          (1 - p₁) * (1 - p₂) *
            (γ ^ k * ((1 - p₁) ^ k * (1 - p₂) ^ k +
              γ * (1 - p₁) ^ k * p₁ * (1 - p₂) ^ (k + 1) * (1 / (1 - γ)))) := by
      rw [mul_sum]
    have hsum2 :
        γ * ∑ k ∈ range K,
          (1 - p₁) * (1 - p₂) *
            (γ ^ k * ((1 - p₁) ^ k * (1 - p₂) ^ k +
              γ * (1 - p₁) ^ k * p₁ * (1 - p₂) ^ (k + 1) * (1 / (1 - γ)))) =
        ∑ k ∈ range K,
          γ ^ (k + 1) * ((1 - p₁) ^ (k + 1) * (1 - p₂) ^ (k + 1) +
            γ * (1 - p₁) ^ (k + 1) * p₁ * (1 - p₂) ^ (k + 1 + 1) * (1 / (1 - γ))) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [pow_succ']
      ring
    simp only [pow_zero, one_mul, zero_add, pow_one]
    rw [← hsum2, ← hsum]
    simp only [pow_succ']
    ring

/-- Closed-form formula for $V_1^{DC(K)} =
\overline{Q}_1((1,1), \sigma^{DC(K)}, \sigma^{DC(K)})$ (Section 3.4). -/
theorem expectedPayoff_earlyShooting_P1_eq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (K : ℕ) :
    expectedPayoff γ p₁ p₂ .P1 .s11 (earlyShootingStrategy K) (earlyShootingStrategy K) =
      earlyShootingExpectedPayoffP1 γ p₁ p₂ K := by
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hden2 : 1 - γ * (1 - p₁) * (1 - p₂) ≠ 0 := by
    simpa using (one_sub_gamma_mul_surv_pos hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      zero_le_one le_rfl zero_le_one le_rfl).ne'
  induction K with
  | zero =>
    rw [earlyShootingStrategy_zero,
      expectedPayoff_cooperating_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1]
    unfold cooperatingExpectedPayoff earlyShootingExpectedPayoffP1
    rw [eq_div_iff (mul_ne_zero hden1 hden2)]
    field_simp [hden1]
    ring
  | succ K ih =>
    rw [expectedPayoff_earlyShooting_succ hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ K, ih]
    unfold earlyShootingExpectedPayoffP1
    rw [eq_div_iff (mul_ne_zero hden1 hden2)]
    have hmul :
        (1 + γ * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
          (1 - p₁) * (1 - p₂) *
            ((1 + γ ^ (K + 1) * (1 - p₁) ^ K * (1 - p₂) ^ K * p₂ -
              γ * (1 - p₁ + p₁ * p₂)) /
              ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))))) *
          ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) =
        (1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)) +
          γ * p₁ * (1 - p₂) * ((1 / (1 - γ)) * (1 - γ)) * (1 - γ * (1 - p₁) * (1 - p₂)) +
          γ * (1 - p₁) * (1 - p₂) *
            (((1 + γ ^ (K + 1) * (1 - p₁) ^ K * (1 - p₂) ^ K * p₂ -
              γ * (1 - p₁ + p₁ * p₂)) /
              ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))) *
              ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))) := by ring
    rw [hmul, one_div_mul_cancel hden1, div_mul_cancel₀ _ (mul_ne_zero hden1 hden2)]
    simp only [pow_succ']
    ring

/-- Closed-form formula for the normalized payoff $v_1^{DC(K)} = (1 - \gamma) V_1^{DC(K)}$
(Section 3.4). -/
theorem normalizedExpectedPayoff_earlyShooting_P1_eq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (K : ℕ) :
    normalizedExpectedPayoff γ p₁ p₂ .P1 .s11
        (earlyShootingStrategy K) (earlyShootingStrategy K) =
      earlyShootingNormalizedPayoffP1 γ p₁ p₂ K := by
  rw [normalizedExpectedPayoff_def]
  unfold earlyShootingNormalizedPayoffP1
  rw [expectedPayoff_earlyShooting_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ K]
  unfold earlyShootingExpectedPayoffP1
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  rw [← mul_div_assoc, mul_div_mul_left _ _ hden1]

/-- Exact term-by-term Equation (4) expansion for $V_1^{DC(K)}$ ($K \ge 1$, Section 3.4,
`KehagiasDuel2A.tex:408–420`). -/
theorem expectedPayoff_earlyShooting_eq0204 {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) :
    expectedPayoff γ p₁ p₂ .P1 .s11 (earlyShootingStrategy K) (earlyShootingStrategy K) =
      1 +
      (∑ t ∈ Finset.Ico 1 K,
        γ ^ t * ((1 - p₁) ^ (t - 1) * p₁ * (1 - p₂) ^ t * (1 / (1 - γ)) +
          (1 - p₁) ^ t * (1 - p₂) ^ t)) +
      γ ^ K * ((1 - p₁) ^ (K - 1) * p₁ * (1 - p₂) ^ K * (1 / (1 - γ)) +
        (1 - p₁) ^ K * (1 - p₂) ^ K * cooperatingExpectedPayoff γ) := by
  induction K, hK using Nat.le_induction with
  | base =>
    rw [expectedPayoff_earlyShooting_succ hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ 0,
      earlyShootingStrategy_zero,
      expectedPayoff_cooperating_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1]
    simp only [Finset.Ico_self, sum_empty, Nat.sub_self, pow_zero, pow_one, one_mul, add_zero]
  | succ K hK ih =>
    rw [expectedPayoff_earlyShooting_succ hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ K, ih]
    set f : ℕ → ℝ := fun t ↦
      γ ^ t * ((1 - p₁) ^ (t - 1) * p₁ * (1 - p₂) ^ t * (1 / (1 - γ)) +
        (1 - p₁) ^ t * (1 - p₂) ^ t)
    have hsum :
        γ * ((1 - p₁) * (1 - p₂)) * ∑ t ∈ Finset.Ico 1 K, f t =
          ∑ t ∈ Finset.Ico 1 K, f (t + 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht ↦ ?_
      have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
      have hpow : (1 - p₁) ^ t = (1 - p₁) ^ (t - 1) * (1 - p₁) := by
        rw [← pow_succ, Nat.sub_add_cancel ht1]
      dsimp only [f]
      rw [Nat.add_sub_cancel]
      simp only [pow_succ', hpow]
      ring
    have hsum2 :
        f 1 + ∑ t ∈ Finset.Ico 1 K, f (t + 1) = ∑ t ∈ Finset.Ico 1 (K + 1), f t := by
      rw [Finset.sum_Ico_add' f 1 K 1,
        ← Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hK) f]
    have hhead :
        γ * (p₁ * (1 - p₂) * (1 / (1 - γ)) + (1 - p₁) * (1 - p₂) * 1) = f 1 := by
      dsimp only [f]
      simp only [Nat.sub_self, pow_zero, pow_one, one_mul, mul_one]
    have hpowK : (1 - p₁) ^ K = (1 - p₁) ^ (K - 1) * (1 - p₁) := by
      rw [← pow_succ, Nat.sub_add_cancel hK]
    have htail :
        γ * ((1 - p₁) * (1 - p₂)) *
            (γ ^ K * ((1 - p₁) ^ (K - 1) * p₁ * (1 - p₂) ^ K * (1 / (1 - γ)) +
              (1 - p₁) ^ K * (1 - p₂) ^ K * cooperatingExpectedPayoff γ)) =
          γ ^ (K + 1) *
            ((1 - p₁) ^ (K + 1 - 1) * p₁ * (1 - p₂) ^ (K + 1) * (1 / (1 - γ)) +
              (1 - p₁) ^ (K + 1) * (1 - p₂) ^ (K + 1) * cooperatingExpectedPayoff γ) := by
      rw [Nat.add_sub_cancel]
      simp only [pow_succ', hpowK]
      ring
    calc
      1 + γ * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
            (1 - p₁) * (1 - p₂) *
              (1 + (∑ t ∈ Finset.Ico 1 K, f t) +
                γ ^ K * ((1 - p₁) ^ (K - 1) * p₁ * (1 - p₂) ^ K * (1 / (1 - γ)) +
                  (1 - p₁) ^ K * (1 - p₂) ^ K * cooperatingExpectedPayoff γ)))
        = 1 + (γ * (p₁ * (1 - p₂) * (1 / (1 - γ)) + (1 - p₁) * (1 - p₂) * 1) +
            γ * ((1 - p₁) * (1 - p₂)) * ∑ t ∈ Finset.Ico 1 K, f t) +
            γ * ((1 - p₁) * (1 - p₂)) *
              (γ ^ K * ((1 - p₁) ^ (K - 1) * p₁ * (1 - p₂) ^ K * (1 / (1 - γ)) +
                (1 - p₁) ^ K * (1 - p₂) ^ K * cooperatingExpectedPayoff γ)) := by ring
      _ = 1 + (∑ t ∈ Finset.Ico 1 (K + 1), f t) +
            γ ^ (K + 1) *
              ((1 - p₁) ^ (K + 1 - 1) * p₁ * (1 - p₂) ^ (K + 1) * (1 / (1 - γ)) +
                (1 - p₁) ^ (K + 1) * (1 - p₂) ^ (K + 1) * cooperatingExpectedPayoff γ) := by
          rw [hhead, hsum, hsum2, htail]

end Papers.arxiv_2304_05024
