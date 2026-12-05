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

public import Papers.arxiv_2304_05024.PeriodicAndGrimStrategies

/-!
# Stationary and Grim-Cooperating Nash Equilibria (Propositions 4.1–4.2 and Section 5)

This module formalizes Propositions 4.1 and 4.2 of Section 4 ("Nash Equilibria") and the Section 5
Pareto payoff comparison of Athanasios Kehagias, *On the Nash Equilibria of a Simple Discounted
Duel* (`arXiv:2304.05024v1`):

- **Proposition 4.1**: For every $\gamma \in (0, 1)$ and $p_1, p_2 \in (0, 1)$, the only stationary
  Nash equilibria of $\Gamma((1,1), \gamma)$ are $(\sigma^C, \sigma^C)$ and $(\sigma^D, \sigma^D)$.
  Moreover, both $(\sigma^C, \sigma^C)$ and $(\sigma^D, \sigma^D)$ are Nash equilibria in the full
  history-dependent strategy set $\Sigma \times \Sigma$.
- **Proposition 4.2**: For every $\gamma \in (0, 1)$, the grim-cooperating pair
  $(\widetilde{\sigma}^C, \widetilde{\sigma}^C)$ is a Nash equilibrium of $\Gamma((1,1), \gamma)$,
  and unilateral deviation to $\sigma^D$ incurs normalized payoff loss
  $\frac{\gamma^2 p_{-n}(1 - p_n)}{1 - \gamma(1 - p_1)(1 - p_2)} > 0$.
- **Section 5**: For every $\gamma \in (0, 1)$, $p_1, p_2 \in (0, 1)$, and $n \in \{1, 2\}$,
  $\overline{Q}_n((1,1), \sigma^C, \sigma^C) - \overline{Q}_n((1,1), \sigma^D, \sigma^D) =
  \frac{\gamma p_{-n}}{(1 - \gamma)(1 - \gamma(1 - p_1)(1 - p_2))} > 0$, so $(\sigma^C, \sigma^C)$
  strictly Pareto-dominates $(\sigma^D, \sigma^D)$.
-/

@[expose] public section

namespace Papers.arxiv_2304_05024

open Finset

/-! ## Section 4.1: Proposition 4.1 — Classification of Stationary Nash Equilibria -/

/-- Any admissible stationary strategy $\sigma \in \overline{\Sigma}$ coincides with
`stationaryStrategy (σ .s11)`. -/
theorem StationaryStrategy.eq_stationaryStrategy {σ : StationaryStrategy}
    (hσ : IsAdmissibleStationaryStrategy σ) :
    σ = stationaryStrategy (σ .s11) := by
  ext s
  by_cases hs : s = .s11
  · subst hs; rfl
  · simp [stationaryStrategy_def, hs, hσ.2 s hs]

/-- Normalized payoff difference $\delta v_1 = v_1^S(x_1, x_2) - v_1^S(y_1, x_2)$ when $P_1$
switches unilaterally from stationary shooting probability $x_1$ to $y_1$ (Section 4, Proof of
Proposition 4.1). -/
theorem stationaryNormalizedPayoffP1_sub {γ p₁ p₂ x₁ x₂ y₁ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hx₁₀ : 0 ≤ x₁) (hx₁₁ : x₁ ≤ 1) (hx₂₀ : 0 ≤ x₂) (hx₂₁ : x₂ ≤ 1)
    (hy₁₀ : 0 ≤ y₁) (hy₁₁ : y₁ ≤ 1) :
    stationaryNormalizedPayoffP1 γ p₁ p₂ x₁ x₂ -
        stationaryNormalizedPayoffP1 γ p₁ p₂ y₁ x₂ =
      (γ ^ 2 * p₁ * p₂ * x₂ * (x₁ - y₁) * (1 - p₂ * x₂)) /
        ((1 - γ * (1 - p₂ * x₂) * (1 - p₁ * y₁)) *
          (1 - γ * (1 - p₂ * x₂) * (1 - p₁ * x₁))) := by
  have hdenx : 1 - γ * (1 - p₁ * x₁) * (1 - p₂ * x₂) ≠ 0 :=
    (one_sub_gamma_mul_surv_pos hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hx₁₀ hx₁₁ hx₂₀ hx₂₁).ne'
  have hdeny : 1 - γ * (1 - p₁ * y₁) * (1 - p₂ * x₂) ≠ 0 :=
    (one_sub_gamma_mul_surv_pos hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hy₁₀ hy₁₁ hx₂₀ hx₂₁).ne'
  simp only [stationaryNormalizedPayoffP1_def]
  rw [div_sub_div _ _ hdenx hdeny]
  congr 1 <;> ring

/-- Normalized payoff difference $\delta v_2 = v_2^S(x_1, x_2) - v_2^S(x_1, y_2)$ when $P_2$
switches unilaterally from stationary shooting probability $x_2$ to $y_2$ (Section 4, Proof of
Proposition 4.1). -/
theorem stationaryNormalizedPayoffP2_sub {γ p₁ p₂ x₁ x₂ y₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hx₁₀ : 0 ≤ x₁) (hx₁₁ : x₁ ≤ 1) (hx₂₀ : 0 ≤ x₂) (hx₂₁ : x₂ ≤ 1)
    (hy₂₀ : 0 ≤ y₂) (hy₂₁ : y₂ ≤ 1) :
    stationaryNormalizedPayoffP2 γ p₁ p₂ x₁ x₂ -
        stationaryNormalizedPayoffP2 γ p₁ p₂ x₁ y₂ =
      (γ ^ 2 * p₁ * p₂ * x₁ * (x₂ - y₂) * (1 - p₁ * x₁)) /
        ((1 - γ * (1 - p₁ * x₁) * (1 - p₂ * y₂)) *
          (1 - γ * (1 - p₁ * x₁) * (1 - p₂ * x₂))) := by
  simp only [stationaryNormalizedPayoffP2_def]
  rw [stationaryNormalizedPayoffP1_sub hγ₀ hγ₁ hp₂₀ hp₂₁ hp₁₀ hp₁₁ hx₂₀ hx₂₁ hx₁₀ hx₁₁ hy₂₀ hy₂₁]
  congr 1
  ring

/-- Nonnegativity of $V_1^D$ for $\gamma \in [0, 1)$ and $p_1, p_2 \in [0, 1]$. -/
theorem defectingExpectedPayoffP1_nonneg {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    0 ≤ defectingExpectedPayoffP1 γ p₁ p₂ := by
  rw [← expectedPayoff_defecting_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁]
  exact expectedPayoff_nonneg hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1 .s11
    isAdmissibleStrategy_defecting isAdmissibleStrategy_defecting

/-- Against $\sigma^D$, one-step deviation by $P_1$ with shooting probability $x \le 1$ yields
at most $V_1^D$. -/
theorem oneStep_P1_defecting_le {γ p₁ p₂ x : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hx₁ : x ≤ 1) :
    1 + γ * ∑ f : Player → Bool,
        jointActionProb x 1 f *
          (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
            transitionProb p₁ p₂ .s11 f .s11 * defectingExpectedPayoffP1 γ p₁ p₂) ≤
      defectingExpectedPayoffP1 γ p₁ p₂ := by
  have hrew :
      ∑ f : Player → Bool,
        jointActionProb x 1 f *
          (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
            transitionProb p₁ p₂ .s11 f .s11 * defectingExpectedPayoffP1 γ p₁ p₂) =
      (∑ f : Player → Bool, jointActionProb x 1 f * transitionProb p₁ p₂ .s11 f .s10) *
        (1 / (1 - γ)) +
      (∑ f : Player → Bool, jointActionProb x 1 f * transitionProb p₁ p₂ .s11 f .s11) *
        defectingExpectedPayoffP1 γ p₁ p₂ := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun f _ ↦ by ring
  rw [hrew, sum_jointActionProb_mul_transitionProb_s11,
    sum_jointActionProb_mul_transitionProb_s11]
  have hden1 : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hden2 : 0 < 1 - γ * (1 - p₁) * (1 - p₂) := by
    simpa using one_sub_gamma_mul_surv_pos hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      zero_le_one le_rfl zero_le_one le_rfl
  have hdiff :
      defectingExpectedPayoffP1 γ p₁ p₂ -
        (1 + γ * (p₁ * x * (1 - p₂ * 1) * (1 / (1 - γ)) +
          (1 - p₁ * x) * (1 - p₂ * 1) * defectingExpectedPayoffP1 γ p₁ p₂)) =
      (1 - x) * γ ^ 2 * p₁ * p₂ * (1 - p₂) /
        ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) := by
    simp only [defectingExpectedPayoffP1_def]
    have hd1 : 1 - γ ≠ 0 := hden1.ne'
    have hd2 : 1 - γ * (1 - p₁) * (1 - p₂) ≠ 0 := hden2.ne'
    rw [eq_div_iff (mul_ne_zero hd1 hd2)]
    have hmul :
        ((1 - γ * (1 - p₁ * (1 - p₂))) / ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) -
          (1 + γ * (p₁ * x * (1 - p₂ * 1) * (1 / (1 - γ)) +
            (1 - p₁ * x) * (1 - p₂ * 1) *
              ((1 - γ * (1 - p₁ * (1 - p₂))) /
                ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))))))) *
          ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) =
        ((1 - γ * (1 - p₁ * (1 - p₂))) / ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))) *
          ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) -
        (1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)) -
        γ * (p₁ * x * (1 - p₂)) * ((1 / (1 - γ)) * (1 - γ)) * (1 - γ * (1 - p₁) * (1 - p₂)) -
        γ * ((1 - p₁ * x) * (1 - p₂)) *
          (((1 - γ * (1 - p₁ * (1 - p₂))) /
            ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))) *
            ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))) := by ring
    rw [hmul, div_mul_cancel₀ _ (mul_ne_zero hd1 hd2), one_div_mul_cancel hd1]
    ring
  have hnonneg :
      0 ≤ (1 - x) * γ ^ 2 * p₁ * p₂ * (1 - p₂) /
        ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) := by
    refine div_nonneg ?_ (mul_pos hden1 hden2).le
    have : 0 ≤ 1 - x := sub_nonneg.mpr hx₁
    have : 0 ≤ 1 - p₂ := sub_nonneg.mpr hp₂₁
    positivity
  linarith

/-- Against $\sigma^D$, no admissible history strategy $\sigma_1 \in \Sigma$ can give player $P_1$
strictly more than $V_1^D$. -/
theorem expectedPayoff_P1_le_defecting {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    {σ₁ : Strategy} (hσ₁ : IsAdmissibleStrategy σ₁) :
    expectedPayoff γ p₁ p₂ .P1 .s11 σ₁ defectingStrategy ≤
      defectingExpectedPayoffP1 γ p₁ p₂ := by
  refine expectedPayoff_P1_s11_le_of_oneStep hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    (fun τ₁ τ₂ ↦ IsAdmissibleStrategy τ₁ ∧ τ₂ = defectingStrategy)
    (fun _ _ ↦ defectingExpectedPayoffP1 γ p₁ p₂)
    (fun h ↦ ⟨h.1, h.2 ▸ isAdmissibleStrategy_defecting⟩)
    (fun h f ↦ ⟨h.1.shift .s11 f, by rw [h.2, shift_defectingStrategy]⟩)
    (fun _ ↦ defectingExpectedPayoffP1_nonneg hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁)
    (fun {τ₁ τ₂} h ↦ ?_)
    ⟨hσ₁, rfl⟩
  rcases h with ⟨hτ₁, rfl⟩
  have hx := hτ₁.1 (FiniteHistory.initial .s11)
  have hinit2 : defectingStrategy (FiniteHistory.initial .s11) = 1 := rfl
  rw [hinit2]
  exact oneStep_P1_defecting_le hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hx.2

/-- Against $\sigma^D$, one-step deviation by $P_2$ with shooting probability $y \le 1$ yields
at most $V_2^D$. -/
theorem oneStep_P2_defecting_le {γ p₁ p₂ y : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hy₁ : y ≤ 1) :
    1 + γ * ∑ f : Player → Bool,
        jointActionProb 1 y f *
          (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
            transitionProb p₁ p₂ .s11 f .s11 * defectingExpectedPayoffP2 γ p₁ p₂) ≤
      defectingExpectedPayoffP2 γ p₁ p₂ := by
  have hrew :
      ∑ f : Player → Bool,
        jointActionProb 1 y f *
          (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
            transitionProb p₁ p₂ .s11 f .s11 * defectingExpectedPayoffP2 γ p₁ p₂) =
      (∑ f : Player → Bool, jointActionProb 1 y f * transitionProb p₁ p₂ .s11 f .s01) *
        (1 / (1 - γ)) +
      (∑ f : Player → Bool, jointActionProb 1 y f * transitionProb p₁ p₂ .s11 f .s11) *
        defectingExpectedPayoffP2 γ p₁ p₂ := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun f _ ↦ by ring
  rw [hrew, sum_jointActionProb_mul_transitionProb_s11,
    sum_jointActionProb_mul_transitionProb_s11]
  have hden1 : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hden2 : 0 < 1 - γ * (1 - p₂) * (1 - p₁) := by
    simpa using one_sub_gamma_mul_surv_pos hγ₀ hγ₁ hp₂₀ hp₂₁ hp₁₀ hp₁₁
      zero_le_one le_rfl zero_le_one le_rfl
  have hdiff :
      defectingExpectedPayoffP2 γ p₁ p₂ -
        (1 + γ * ((1 - p₁ * 1) * (p₂ * y) * (1 / (1 - γ)) +
          (1 - p₁ * 1) * (1 - p₂ * y) * defectingExpectedPayoffP2 γ p₁ p₂)) =
      (1 - y) * γ ^ 2 * p₂ * p₁ * (1 - p₁) /
        ((1 - γ) * (1 - γ * (1 - p₂) * (1 - p₁))) := by
    simp only [defectingExpectedPayoffP2_def, defectingExpectedPayoffP1_def]
    have hd1 : 1 - γ ≠ 0 := hden1.ne'
    have hd2 : 1 - γ * (1 - p₂) * (1 - p₁) ≠ 0 := hden2.ne'
    rw [eq_div_iff (mul_ne_zero hd1 hd2)]
    have hmul :
        ((1 - γ * (1 - p₂ * (1 - p₁))) / ((1 - γ) * (1 - γ * (1 - p₂) * (1 - p₁))) -
          (1 + γ * ((1 - p₁ * 1) * (p₂ * y) * (1 / (1 - γ)) +
            (1 - p₁ * 1) * (1 - p₂ * y) *
              ((1 - γ * (1 - p₂ * (1 - p₁))) /
                ((1 - γ) * (1 - γ * (1 - p₂) * (1 - p₁))))))) *
          ((1 - γ) * (1 - γ * (1 - p₂) * (1 - p₁))) =
        ((1 - γ * (1 - p₂ * (1 - p₁))) / ((1 - γ) * (1 - γ * (1 - p₂) * (1 - p₁)))) *
          ((1 - γ) * (1 - γ * (1 - p₂) * (1 - p₁))) -
        (1 - γ) * (1 - γ * (1 - p₂) * (1 - p₁)) -
        γ * ((1 - p₁) * (p₂ * y)) * ((1 / (1 - γ)) * (1 - γ)) * (1 - γ * (1 - p₂) * (1 - p₁)) -
        γ * ((1 - p₁) * (1 - p₂ * y)) *
          (((1 - γ * (1 - p₂ * (1 - p₁))) /
            ((1 - γ) * (1 - γ * (1 - p₂) * (1 - p₁)))) *
            ((1 - γ) * (1 - γ * (1 - p₂) * (1 - p₁)))) := by ring
    rw [hmul, div_mul_cancel₀ _ (mul_ne_zero hd1 hd2), one_div_mul_cancel hd1]
    ring
  have hnonneg :
      0 ≤ (1 - y) * γ ^ 2 * p₂ * p₁ * (1 - p₁) /
        ((1 - γ) * (1 - γ * (1 - p₂) * (1 - p₁))) := by
    refine div_nonneg ?_ (mul_pos hden1 hden2).le
    have : 0 ≤ 1 - y := sub_nonneg.mpr hy₁
    have : 0 ≤ 1 - p₁ := sub_nonneg.mpr hp₁₁
    positivity
  linarith

/-- Against $\sigma^D$, no admissible history strategy $\sigma_2 \in \Sigma$ can give player $P_2$
strictly more than $V_2^D$. -/
theorem expectedPayoff_P2_le_defecting {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    {σ₂ : Strategy} (hσ₂ : IsAdmissibleStrategy σ₂) :
    expectedPayoff γ p₁ p₂ .P2 .s11 defectingStrategy σ₂ ≤
      defectingExpectedPayoffP2 γ p₁ p₂ := by
  refine expectedPayoff_P2_s11_le_of_oneStep hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    (fun τ₁ τ₂ ↦ τ₁ = defectingStrategy ∧ IsAdmissibleStrategy τ₂)
    (fun _ _ ↦ defectingExpectedPayoffP2 γ p₁ p₂)
    (fun h ↦ ⟨h.1 ▸ isAdmissibleStrategy_defecting, h.2⟩)
    (fun h f ↦ ⟨by rw [h.1, shift_defectingStrategy], h.2.shift .s11 f⟩)
    (fun _ ↦ defectingExpectedPayoffP1_nonneg hγ₀ hγ₁ hp₂₀ hp₂₁ hp₁₀ hp₁₁)
    (fun {τ₁ τ₂} h ↦ ?_)
    ⟨rfl, hσ₂⟩
  rcases h with ⟨rfl, hτ₂⟩
  have hy := hτ₂.1 (FiniteHistory.initial .s11)
  have hinit1 : defectingStrategy (FiniteHistory.initial .s11) = 1 := rfl
  rw [hinit1]
  exact oneStep_P2_defecting_le hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hy.2

/-- Mutual cooperation $(\sigma^C, \sigma^C)$ is a Nash equilibrium in the full strategy set
$\Sigma \times \Sigma$ (Proposition 4.1, item 1). -/
theorem isDuelNashEquilibrium_cooperating {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    IsDuelNashEquilibrium γ p₁ p₂ cooperatingStrategy cooperatingStrategy := by
  rw [isDuelNashEquilibrium_iff]
  refine ⟨isAdmissibleStrategy_cooperating, isAdmissibleStrategy_cooperating,
    fun σ₁' hσ₁' ↦ ?_, fun σ₂' hσ₂' ↦ ?_⟩
  · rw [expectedPayoff_cooperating_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1]
    exact expectedPayoff_s11_le_inv_one_sub hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1
      hσ₁' isAdmissibleStrategy_cooperating
  · rw [expectedPayoff_cooperating_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2]
    exact expectedPayoff_s11_le_inv_one_sub hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2
      isAdmissibleStrategy_cooperating hσ₂'

/-- Mutual cooperation $(\sigma^C, \sigma^C)$ is a stationary Nash equilibrium in
$\overline{\Sigma} \times \overline{\Sigma}$ (Proposition 4.1, item 1). -/
theorem isStationaryDuelNashEquilibrium_cooperating {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    IsStationaryDuelNashEquilibrium γ p₁ p₂
      cooperatingStationaryStrategy cooperatingStationaryStrategy :=
  (isDuelNashEquilibrium_cooperating hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁).toStationary
    isAdmissibleStationaryStrategy_cooperating isAdmissibleStationaryStrategy_cooperating

/-- Mutual defection $(\sigma^D, \sigma^D)$ is a Nash equilibrium in the full strategy set
$\Sigma \times \Sigma$ (Proposition 4.1, item 2). -/
theorem isDuelNashEquilibrium_defecting {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    IsDuelNashEquilibrium γ p₁ p₂ defectingStrategy defectingStrategy := by
  rw [isDuelNashEquilibrium_iff]
  refine ⟨isAdmissibleStrategy_defecting, isAdmissibleStrategy_defecting,
    fun σ₁' hσ₁' ↦ ?_, fun σ₂' hσ₂' ↦ ?_⟩
  · rw [expectedPayoff_defecting_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁]
    exact expectedPayoff_P1_le_defecting hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hσ₁'
  · rw [expectedPayoff_defecting_P2_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁]
    exact expectedPayoff_P2_le_defecting hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hσ₂'

/-- Mutual defection $(\sigma^D, \sigma^D)$ is a stationary Nash equilibrium in
$\overline{\Sigma} \times \overline{\Sigma}$ (Proposition 4.1, item 2). -/
theorem isStationaryDuelNashEquilibrium_defecting {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    IsStationaryDuelNashEquilibrium γ p₁ p₂
      defectingStationaryStrategy defectingStationaryStrategy :=
  (isDuelNashEquilibrium_defecting hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁).toStationary
    isAdmissibleStationaryStrategy_defecting isAdmissibleStationaryStrategy_defecting

/-- **Proposition 4.1**: For every $\gamma \in (0, 1)$ and $p_1, p_2 \in (0, 1)$, the only
stationary Nash equilibria of $\Gamma((1,1), \gamma)$ are $(\sigma^C, \sigma^C)$ and
$(\sigma^D, \sigma^D)$. -/
theorem isStationaryDuelNashEquilibrium_eq_cooperating_or_defecting_iff
    {γ p₁ p₂ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 < p₁) (hp₁₁ : p₁ < 1) (hp₂₀ : 0 < p₂) (hp₂₁ : p₂ < 1)
    (σ₁ σ₂ : StationaryStrategy) :
    IsStationaryDuelNashEquilibrium γ p₁ p₂ σ₁ σ₂ ↔
      (σ₁ = cooperatingStationaryStrategy ∧ σ₂ = cooperatingStationaryStrategy) ∨
        (σ₁ = defectingStationaryStrategy ∧ σ₂ = defectingStationaryStrategy) := by
  constructor
  · intro hne
    rw [isStationaryDuelNashEquilibrium_iff] at hne
    rcases hne with ⟨hσ₁, hσ₂, hbr₁, hbr₂⟩
    set x₁ := σ₁ .s11
    set x₂ := σ₂ .s11
    have hx₁ : 0 ≤ x₁ ∧ x₁ ≤ 1 := hσ₁.1
    have hx₂ : 0 ≤ x₂ ∧ x₂ ≤ 1 := hσ₂.1
    have hσ₁_eq : σ₁ = stationaryStrategy x₁ := StationaryStrategy.eq_stationaryStrategy hσ₁
    have hσ₂_eq : σ₂ = stationaryStrategy x₂ := StationaryStrategy.eq_stationaryStrategy hσ₂
    have hdev₁ := hbr₁ defectingStationaryStrategy isAdmissibleStationaryStrategy_defecting
    have hdev₂ := hbr₂ defectingStationaryStrategy isAdmissibleStationaryStrategy_defecting
    rw [hσ₁_eq, hσ₂_eq] at hdev₁ hdev₂
    change expectedPayoff γ p₁ p₂ .P1 .s11
        (stationaryHistStrategy 1) (stationaryHistStrategy x₂) ≤
      expectedPayoff γ p₁ p₂ .P1 .s11
        (stationaryHistStrategy x₁) (stationaryHistStrategy x₂) at hdev₁
    change expectedPayoff γ p₁ p₂ .P2 .s11
        (stationaryHistStrategy x₁) (stationaryHistStrategy 1) ≤
      expectedPayoff γ p₁ p₂ .P2 .s11
        (stationaryHistStrategy x₁) (stationaryHistStrategy x₂) at hdev₂
    have hnorm₁ :
        0 ≤ stationaryNormalizedPayoffP1 γ p₁ p₂ x₁ x₂ -
          stationaryNormalizedPayoffP1 γ p₁ p₂ 1 x₂ := by
      rw [← normalizedExpectedPayoff_stationary_P1_eq hγ₀.le hγ₁ hp₁₀.le hp₁₁.le hp₂₀.le hp₂₁.le
        hx₁.1 hx₁.2 hx₂.1 hx₂.2,
        ← normalizedExpectedPayoff_stationary_P1_eq hγ₀.le hγ₁ hp₁₀.le hp₁₁.le hp₂₀.le hp₂₁.le
        zero_le_one le_rfl hx₂.1 hx₂.2]
      simp only [normalizedExpectedPayoff_def]
      have : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁.le
      nlinarith
    have hnorm₂ :
        0 ≤ stationaryNormalizedPayoffP2 γ p₁ p₂ x₁ x₂ -
          stationaryNormalizedPayoffP2 γ p₁ p₂ x₁ 1 := by
      rw [← normalizedExpectedPayoff_stationary_P2_eq hγ₀.le hγ₁ hp₁₀.le hp₁₁.le hp₂₀.le hp₂₁.le
        hx₁.1 hx₁.2 hx₂.1 hx₂.2,
        ← normalizedExpectedPayoff_stationary_P2_eq hγ₀.le hγ₁ hp₁₀.le hp₁₁.le hp₂₀.le hp₂₁.le
        hx₁.1 hx₁.2 zero_le_one le_rfl]
      simp only [normalizedExpectedPayoff_def]
      have : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁.le
      nlinarith
    rw [stationaryNormalizedPayoffP1_sub hγ₀.le hγ₁ hp₁₀.le hp₁₁.le hp₂₀.le hp₂₁.le
      hx₁.1 hx₁.2 hx₂.1 hx₂.2 zero_le_one le_rfl] at hnorm₁
    rw [stationaryNormalizedPayoffP2_sub hγ₀.le hγ₁ hp₁₀.le hp₁₁.le hp₂₀.le hp₂₁.le
      hx₁.1 hx₁.2 hx₂.1 hx₂.2 zero_le_one le_rfl] at hnorm₂
    have hden₁_pos :
        0 < (1 - γ * (1 - p₂ * x₂) * (1 - p₁ * 1)) *
          (1 - γ * (1 - p₂ * x₂) * (1 - p₁ * x₁)) :=
      mul_pos
        (one_sub_gamma_mul_surv_pos hγ₀.le hγ₁ hp₂₀.le hp₂₁.le hp₁₀.le hp₁₁.le
          hx₂.1 hx₂.2 zero_le_one le_rfl)
        (one_sub_gamma_mul_surv_pos hγ₀.le hγ₁ hp₂₀.le hp₂₁.le hp₁₀.le hp₁₁.le
          hx₂.1 hx₂.2 hx₁.1 hx₁.2)
    have hden₂_pos :
        0 < (1 - γ * (1 - p₁ * x₁) * (1 - p₂ * 1)) *
          (1 - γ * (1 - p₁ * x₁) * (1 - p₂ * x₂)) :=
      mul_pos
        (one_sub_gamma_mul_surv_pos hγ₀.le hγ₁ hp₁₀.le hp₁₁.le hp₂₀.le hp₂₁.le
          hx₁.1 hx₁.2 zero_le_one le_rfl)
        (one_sub_gamma_mul_surv_pos hγ₀.le hγ₁ hp₁₀.le hp₁₁.le hp₂₀.le hp₂₁.le
          hx₁.1 hx₁.2 hx₂.1 hx₂.2)
    have hnum₁ : 0 ≤ γ ^ 2 * p₁ * p₂ * x₂ * (x₁ - 1) * (1 - p₂ * x₂) := by
      have hmul := mul_nonneg hnorm₁ hden₁_pos.le
      rwa [div_mul_cancel₀ _ hden₁_pos.ne'] at hmul
    have hnum₂ : 0 ≤ γ ^ 2 * p₁ * p₂ * x₁ * (x₂ - 1) * (1 - p₁ * x₁) := by
      have hmul := mul_nonneg hnorm₂ hden₂_pos.le
      rwa [div_mul_cancel₀ _ hden₂_pos.ne'] at hmul
    have h1mp2 : 0 < 1 - p₂ * x₂ := by nlinarith
    have h1mp1 : 0 < 1 - p₁ * x₁ := by nlinarith
    have hc : γ ^ 2 * p₁ * p₂ > 0 := by positivity
    by_cases hx₁_zero : x₁ = 0
    · by_cases hx₂_zero : x₂ = 0
      · left
        rw [hσ₁_eq, hσ₂_eq, hx₁_zero, hx₂_zero]
        exact ⟨rfl, rfl⟩
      · have hx₂_pos : 0 < x₂ := lt_of_le_of_ne hx₂.1 (Ne.symm hx₂_zero)
        have : 0 < γ ^ 2 * p₁ * p₂ * x₂ * (1 - p₂ * x₂) := by positivity
        have hx₁_ge : 0 ≤ x₁ - 1 := by nlinarith
        linarith
    · have hx₁_pos : 0 < x₁ := lt_of_le_of_ne hx₁.1 (Ne.symm hx₁_zero)
      have : 0 < γ ^ 2 * p₁ * p₂ * x₁ * (1 - p₁ * x₁) := by positivity
      have hx₂_ge : 0 ≤ x₂ - 1 := by nlinarith
      have hx₂_one : x₂ = 1 := by linarith
      have hx₂_pos : 0 < x₂ := by linarith
      have : 0 < γ ^ 2 * p₁ * p₂ * x₂ * (1 - p₂ * x₂) := by positivity
      have hx₁_ge : 0 ≤ x₁ - 1 := by nlinarith
      have hx₁_one : x₁ = 1 := by linarith
      right
      rw [hσ₁_eq, hσ₂_eq, hx₁_one, hx₂_one]
      exact ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isStationaryDuelNashEquilibrium_cooperating hγ₀.le hγ₁ hp₁₀.le hp₁₁.le hp₂₀.le hp₂₁.le
    · exact isStationaryDuelNashEquilibrium_defecting hγ₀.le hγ₁ hp₁₀.le hp₁₁.le hp₂₀.le hp₂₁.le

/-! ## Section 4.2: Proposition 4.2 — The Grim-Cooperating Nash Equilibrium -/

/-- When $P_1$ deviates to $\sigma^D$ against a schedule strategy $\widetilde{\sigma}_2$ with
`sched 1 = false` (opponent does not shoot at turn $1$ and triggers grim $\sigma^D$ at turn $2$),
$P_1$'s expected payoff is $1 + \gamma(p_1 \frac{1}{1-\gamma} + (1 - p_1) V_1^D)$. -/
theorem expectedPayoff_defecting_grimSchedule_of_false_P1 {γ p₁ p₂ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (sched : ℕ → Bool) (h1 : sched 1 = false) :
    expectedPayoff γ p₁ p₂ .P1 .s11 defectingStrategy (grimScheduleStrategy .P2 sched) =
      1 + γ * (p₁ * (1 / (1 - γ)) + (1 - p₁) * defectingExpectedPayoffP1 γ p₁ p₂) := by
  have h₂ := isAdmissibleStrategy_grimScheduleStrategy .P2 sched
  rw [expectedPayoff_s11_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1 isAdmissibleStrategy_defecting h₂]
  have hinit : defectingStrategy (FiniteHistory.initial .s11) = 1 := rfl
  simp only [hinit, grimScheduleStrategy_initial_s11, h1, Bool.false_eq_true, ↓reduceIte,
    stagePayoff_s10_P1, stagePayoff_s01_P1, mul_zero, add_zero, shift_defectingStrategy]
  have hsum :
      ∑ f : Player → Bool,
        jointActionProb 1 0 f *
          (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
            transitionProb p₁ p₂ .s11 f .s11 *
              expectedPayoff γ p₁ p₂ .P1 .s11 defectingStrategy
                (shiftStrategy (grimScheduleStrategy .P2 sched) .s11 f)) =
      ∑ f : Player → Bool,
        jointActionProb 1 0 f *
          (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
            transitionProb p₁ p₂ .s11 f .s11 *
              defectingExpectedPayoffP1 γ p₁ p₂) := by
    refine sum_congr rfl fun f _ ↦ ?_
    by_cases hf1 : f .P1 = true
    · have hne : f .P1 ≠ sched 1 := by rw [hf1, h1]; decide
      rw [shift_grimScheduleStrategy_of_ne .P2 sched .s11 f hne,
        expectedPayoff_defecting_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁]
    · have hja : jointActionProb 1 0 f = 0 := by
        simp only [jointActionProb_def, actionProb_def]
        rcases hfp1 : f .P1 <;> simp_all
      simp [hja]
  rw [hsum]
  have hrew :
      ∑ f : Player → Bool,
        jointActionProb 1 0 f *
          (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
            transitionProb p₁ p₂ .s11 f .s11 * defectingExpectedPayoffP1 γ p₁ p₂) =
      (∑ f : Player → Bool, jointActionProb 1 0 f * transitionProb p₁ p₂ .s11 f .s10) *
        (1 / (1 - γ)) +
      (∑ f : Player → Bool, jointActionProb 1 0 f * transitionProb p₁ p₂ .s11 f .s11) *
        defectingExpectedPayoffP1 γ p₁ p₂ := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun f _ ↦ by ring
  rw [hrew, sum_jointActionProb_mul_transitionProb_s11,
    sum_jointActionProb_mul_transitionProb_s11]
  ring

/-- Closed-form payoff $\overline{Q}_1((1,1), \sigma^D, \widetilde{\sigma}^C)$ when $P_1$ deviates
to $\sigma^D$ against $\widetilde{\sigma}^C$ (Section 4, Proof of Proposition 4.2 and Proof of
Proposition 4.3 Case I). -/
theorem expectedPayoff_defecting_grimCooperating_P1 {γ p₁ p₂ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    expectedPayoff γ p₁ p₂ .P1 .s11 defectingStrategy (grimCooperatingStrategy .P2) =
      (1 - p₂ * (1 - p₁) * γ ^ 2 - (1 - p₂) * (1 - p₁) * γ) /
        ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) := by
  rw [grimCooperatingStrategy_def,
    expectedPayoff_defecting_grimSchedule_of_false_P1 hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ _ rfl,
    defectingExpectedPayoffP1_def]
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hden2 : 1 - γ * (1 - p₁) * (1 - p₂) ≠ 0 := by
    simpa using (one_sub_gamma_mul_surv_pos hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      zero_le_one le_rfl zero_le_one le_rfl).ne'
  rw [eq_div_iff (mul_ne_zero hden1 hden2)]
  have hmul :
      (1 + γ * (p₁ * (1 / (1 - γ)) +
        (1 - p₁) * ((1 - γ * (1 - p₁ * (1 - p₂))) /
          ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))))) *
        ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) =
      (1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)) +
        γ * p₁ * ((1 / (1 - γ)) * (1 - γ)) * (1 - γ * (1 - p₁) * (1 - p₂)) +
        γ * (1 - p₁) * (((1 - γ * (1 - p₁ * (1 - p₂))) /
          ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))) *
          ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))) := by ring
  rw [hmul, one_div_mul_cancel hden1, div_mul_cancel₀ _ (mul_ne_zero hden1 hden2)]
  ring

/-- Normalized payoff loss $(1 - \gamma)(\overline{Q}_1((1,1), \widetilde{\sigma}^C,
\widetilde{\sigma}^C) - \overline{Q}_1((1,1), \sigma^D, \widetilde{\sigma}^C)) =
\frac{\gamma^2 p_2 (1 - p_1)}{1 - \gamma(1 - p_1)(1 - p_2)} > 0$ (Section 4, Proof of Proposition
4.2 / Proposition 4.3 Case I). -/
theorem normalizedExpectedPayoff_grimCooperating_sub_defecting_P1 {γ p₁ p₂ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    (1 - γ) * (expectedPayoff γ p₁ p₂ .P1 .s11
        (grimCooperatingStrategy .P1) (grimCooperatingStrategy .P2) -
      expectedPayoff γ p₁ p₂ .P1 .s11 defectingStrategy (grimCooperatingStrategy .P2)) =
    (γ ^ 2 * p₂ * (1 - p₁)) / (1 - γ * (1 - p₁) * (1 - p₂)) := by
  have hself :
      expectedPayoff γ p₁ p₂ .P1 .s11
        (grimCooperatingStrategy .P1) (grimCooperatingStrategy .P2) =
      1 / (1 - γ) := by
    rw [grimCooperatingStrategy_def, grimCooperatingStrategy_def,
      expectedPayoff_grimScheduleStrategy_self, scheduleStrategy_const_false,
      expectedPayoff_cooperating_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1]
    rfl
  rw [hself, expectedPayoff_defecting_grimCooperating_P1 hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁]
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hden2 : 1 - γ * (1 - p₁) * (1 - p₂) ≠ 0 := by
    simpa using (one_sub_gamma_mul_surv_pos hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      zero_le_one le_rfl zero_le_one le_rfl).ne'
  rw [mul_sub, mul_one_div_cancel hden1, ← mul_div_assoc, mul_div_mul_left _ _ hden1,
    one_sub_div hden2]
  congr 1
  ring

/-- **Proposition 4.2**: For every $\gamma \in (0, 1)$, $(\widetilde{\sigma}^C,
\widetilde{\sigma}^C)$ is a Nash equilibrium of $\Gamma((1,1), \gamma)$. -/
theorem isDuelNashEquilibrium_grimCooperating {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    IsDuelNashEquilibrium γ p₁ p₂
      (grimCooperatingStrategy .P1) (grimCooperatingStrategy .P2) := by
  rw [isDuelNashEquilibrium_iff]
  refine ⟨isAdmissibleStrategy_grimCooperating .P1, isAdmissibleStrategy_grimCooperating .P2,
    fun σ₁' hσ₁' ↦ ?_, fun σ₂' hσ₂' ↦ ?_⟩
  · rw [grimCooperatingStrategy_def, grimCooperatingStrategy_def,
      expectedPayoff_grimScheduleStrategy_self, scheduleStrategy_const_false,
      expectedPayoff_cooperating_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1]
    exact expectedPayoff_s11_le_inv_one_sub hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1
      hσ₁' (isAdmissibleStrategy_grimCooperating .P2)
  · rw [grimCooperatingStrategy_def, grimCooperatingStrategy_def,
      expectedPayoff_grimScheduleStrategy_self, scheduleStrategy_const_false,
      expectedPayoff_cooperating_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2]
    exact expectedPayoff_s11_le_inv_one_sub hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2
      (isAdmissibleStrategy_grimCooperating .P1) hσ₂'

/-! ## Section 5: Payoff Comparison of Cooperating vs. Defecting Equilibria -/

/-- Exact payoff difference between mutual cooperation and mutual defection for player $P_1$
(Section 5):
$\overline{Q}_1((1,1), \sigma^C, \sigma^C) - \overline{Q}_1((1,1), \sigma^D, \sigma^D) =
\frac{\gamma p_2}{(1 - \gamma)(1 - \gamma(1 - p_1)(1 - p_2))}$. -/
theorem expectedPayoff_cooperating_sub_defecting_P1 {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    expectedPayoff γ p₁ p₂ .P1 .s11 cooperatingStrategy cooperatingStrategy -
        expectedPayoff γ p₁ p₂ .P1 .s11 defectingStrategy defectingStrategy =
      (γ * p₂) / ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) := by
  rw [expectedPayoff_cooperating_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1,
    expectedPayoff_defecting_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁,
    cooperatingExpectedPayoff_def, defectingExpectedPayoffP1_def]
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hden2 : 1 - γ * (1 - p₁) * (1 - p₂) ≠ 0 := by
    simpa using (one_sub_gamma_mul_surv_pos hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      zero_le_one le_rfl zero_le_one le_rfl).ne'
  rw [div_sub_div _ _ hden1 (mul_ne_zero hden1 hden2),
    eq_div_iff (mul_ne_zero hden1 hden2)]
  field_simp [hden1, hden2]
  ring

/-- Exact payoff difference between mutual cooperation and mutual defection for player $P_2$
(Section 5):
$\overline{Q}_2((1,1), \sigma^C, \sigma^C) - \overline{Q}_2((1,1), \sigma^D, \sigma^D) =
\frac{\gamma p_1}{(1 - \gamma)(1 - \gamma(1 - p_1)(1 - p_2))}$. -/
theorem expectedPayoff_cooperating_sub_defecting_P2 {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    expectedPayoff γ p₁ p₂ .P2 .s11 cooperatingStrategy cooperatingStrategy -
        expectedPayoff γ p₁ p₂ .P2 .s11 defectingStrategy defectingStrategy =
      (γ * p₁) / ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) := by
  rw [expectedPayoff_cooperating_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2,
    expectedPayoff_defecting_P2_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁,
    cooperatingExpectedPayoff_def, defectingExpectedPayoffP2_def, defectingExpectedPayoffP1_def]
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hden2 : 1 - γ * (1 - p₂) * (1 - p₁) ≠ 0 := by
    simpa using (one_sub_gamma_mul_surv_pos hγ₀ hγ₁ hp₂₀ hp₂₁ hp₁₀ hp₁₁
      zero_le_one le_rfl zero_le_one le_rfl).ne'
  have hden2' : 1 - γ * (1 - p₁) * (1 - p₂) ≠ 0 := by
    simpa using (one_sub_gamma_mul_surv_pos hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      zero_le_one le_rfl zero_le_one le_rfl).ne'
  rw [div_sub_div _ _ hden1 (mul_ne_zero hden1 hden2),
    eq_div_iff (mul_ne_zero hden1 hden2')]
  field_simp [hden1, hden2]
  ring

/-- For both players $n \in \{P_1, P_2\}$, mutual cooperation $(\sigma^C, \sigma^C)$ strictly
Pareto-dominates mutual defection $(\sigma^D, \sigma^D)$ whenever $\gamma \in (0, 1)$ and
$p_1, p_2 \in (0, 1]$ (Section 5). -/
theorem expectedPayoff_defecting_lt_cooperating {γ p₁ p₂ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 < p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 < p₂) (hp₂₁ : p₂ ≤ 1) (n : Player) :
    expectedPayoff γ p₁ p₂ n .s11 defectingStrategy defectingStrategy <
      expectedPayoff γ p₁ p₂ n .s11 cooperatingStrategy cooperatingStrategy := by
  have hden1 : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hden2 : 0 < 1 - γ * (1 - p₁) * (1 - p₂) := by
    simpa using one_sub_gamma_mul_surv_pos hγ₀.le hγ₁ hp₁₀.le hp₁₁ hp₂₀.le hp₂₁
      zero_le_one le_rfl zero_le_one le_rfl
  cases n with
  | P1 =>
    rw [← sub_pos, expectedPayoff_cooperating_sub_defecting_P1 hγ₀.le hγ₁ hp₁₀.le hp₁₁ hp₂₀.le hp₂₁]
    exact div_pos (mul_pos hγ₀ hp₂₀) (mul_pos hden1 hden2)
  | P2 =>
    rw [← sub_pos, expectedPayoff_cooperating_sub_defecting_P2 hγ₀.le hγ₁ hp₁₀.le hp₁₁ hp₂₀.le hp₂₁]
    exact div_pos (mul_pos hγ₀ hp₁₀) (mul_pos hden1 hden2)

end Papers.arxiv_2304_05024
