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

public import Papers.arxiv_2304_05024.StationaryAndGrimEquilibria

/-!
# Grim Early-Shooting and Late-Shooting Equilibrium Analysis (Section 4, Propositions 4.3–4.4)

This module formalizes Propositions 4.3 and 4.4 of Section 4 ("Nash Equilibria") of Athanasios
Kehagias, *On the Nash Equilibria of a Simple Discounted Duel* (`arXiv:2304.05024v1`):

- **Proposition 4.3**: The grim-early-shooting pair
  $(\widetilde{\sigma}^{DC(K)}, \widetilde{\sigma}^{DC(K)})$ is a Nash equilibrium of
  $\Gamma((1,1), \gamma)$ for all $K \in \mathbb{N}$ (and thus in particular for all
  $\gamma \in (\gamma_0, 1)$ for some $\gamma_0 \in (0, 1)$).
- **Proposition 4.4**: For every $\gamma \in (0, 1)$, $p_1, p_2 \in (0, 1)$, and $K \ge 2$, the
  grim-late-shooting pair $(\widetilde{\sigma}^{CD(K)}, \widetilde{\sigma}^{CD(K)})$ is not a Nash
  equilibrium of $\Gamma((1,1), \gamma)$, because deviating to $\sigma^{CD(K-1)}$ (shooting one turn
  early) strictly increases $P_1$'s normalized payoff by
  $\frac{p_1 p_2 \gamma^K}{1 - \gamma(1 - p_1)(1 - p_2)} > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2304_05024

open Finset

/-! ## Section 4.3: Proposition 4.3 — The Grim-Early-Shooting Nash Equilibrium -/

/-- The joint action $(0, 0)$ where neither player shoots. -/
def jointActionFF : Player → Bool := fun _ ↦ false

/-- The joint action $(1, 0)$ where only $P_1$ shoots. -/
def jointActionTF : Player → Bool
  | .P1 => true
  | .P2 => false

/-- The joint action $(0, 1)$ where only $P_2$ shoots. -/
def jointActionFT : Player → Bool
  | .P1 => false
  | .P2 => true

/-- The joint action $(1, 1)$ where both players shoot. -/
def jointActionTT : Player → Bool := fun _ ↦ true

/-- Explicit expansion of a sum over the four joint actions
$f : \mathrm{Player} \to \mathrm{Bool}$. -/
theorem sum_jointAction (g : (Player → Bool) → ℝ) :
    ∑ f : Player → Bool, g f =
      g jointActionFF + g jointActionTF + g jointActionFT + g jointActionTT := by
  have huniv : (univ : Finset (Player → Bool)) =
      {jointActionFF, jointActionTF, jointActionFT, jointActionTT} := by
    ext f
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    rcases hf1 : f .P1 <;> rcases hf2 : f .P2
    · left; ext p; cases p <;> simp [jointActionFF, hf1, hf2]
    · right; right; left; ext p; cases p <;> simp [jointActionFT, hf1, hf2]
    · right; left; ext p; cases p <;> simp [jointActionTF, hf1, hf2]
    · right; right; right; ext p; cases p <;> simp [jointActionTT, hf1, hf2]
  rw [huniv, sum_insert, sum_insert, sum_insert, sum_singleton]
  · ring
  · simp only [mem_singleton, funext_iff, Player.forall]; decide
  · simp only [mem_insert, mem_singleton, funext_iff, Player.forall]; decide
  · simp only [mem_insert, mem_singleton, funext_iff, Player.forall]; decide

/-- One-step Bellman reduction for player $P_2$ when both players use `scheduleStrategy sched` and
`sched 1 = true`. -/
theorem expectedPayoff_scheduleStrategy_P2_of_true {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (sched : ℕ → Bool) (h1 : sched 1 = true) :
    expectedPayoff γ p₁ p₂ .P2 .s11 (scheduleStrategy sched) (scheduleStrategy sched) =
      1 + γ * (p₂ * (1 - p₁) * (1 / (1 - γ)) +
        (1 - p₁) * (1 - p₂) *
          expectedPayoff γ p₁ p₂ .P2 .s11
            (scheduleStrategy (fun t ↦ sched (t + 1)))
            (scheduleStrategy (fun t ↦ sched (t + 1)))) := by
  have hadm := isAdmissibleStrategy_scheduleStrategy sched
  nth_rw 1 [expectedPayoff_s11_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2 hadm hadm]
  simp only [scheduleStrategy_initial_s11, h1, ↓reduceIte, stagePayoff_s10_P2, stagePayoff_s01_P2,
    mul_zero, zero_add, shift_scheduleStrategy]
  have hrew :
      ∑ f : Player → Bool,
        jointActionProb 1 1 f *
          (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
            transitionProb p₁ p₂ .s11 f .s11 *
              expectedPayoff γ p₁ p₂ .P2 .s11
                (scheduleStrategy (fun t ↦ sched (t + 1)))
                (scheduleStrategy (fun t ↦ sched (t + 1)))) =
      (∑ f : Player → Bool, jointActionProb 1 1 f * transitionProb p₁ p₂ .s11 f .s01) *
        (1 / (1 - γ)) +
      (∑ f : Player → Bool, jointActionProb 1 1 f * transitionProb p₁ p₂ .s11 f .s11) *
        expectedPayoff γ p₁ p₂ .P2 .s11
          (scheduleStrategy (fun t ↦ sched (t + 1)))
          (scheduleStrategy (fun t ↦ sched (t + 1))) := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun f _ ↦ by ring
  rw [hrew, sum_jointActionProb_mul_transitionProb_s11,
    sum_jointActionProb_mul_transitionProb_s11]
  ring

/-- Closed-form formula for $V_2^{DC(K)} =
\overline{Q}_2((1,1), \sigma^{DC(K)}, \sigma^{DC(K)})$ (Section 3.4). -/
theorem expectedPayoff_earlyShooting_P2_eq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (K : ℕ) :
    expectedPayoff γ p₁ p₂ .P2 .s11 (earlyShootingStrategy K) (earlyShootingStrategy K) =
      earlyShootingExpectedPayoffP2 γ p₁ p₂ K := by
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hden2 : 1 - γ * (1 - p₂) * (1 - p₁) ≠ 0 := by
    simpa using (one_sub_gamma_mul_surv_pos hγ₀ hγ₁ hp₂₀ hp₂₁ hp₁₀ hp₁₁
      zero_le_one le_rfl zero_le_one le_rfl).ne'
  induction K with
  | zero =>
    rw [earlyShootingStrategy_zero,
      expectedPayoff_cooperating_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2,
      cooperatingExpectedPayoff_def, earlyShootingExpectedPayoffP2_def,
      earlyShootingExpectedPayoffP1_def]
    rw [eq_div_iff (mul_ne_zero hden1 hden2)]
    field_simp [hden1]
    ring
  | succ K ih =>
    have hsucc :
        expectedPayoff γ p₁ p₂ .P2 .s11
          (earlyShootingStrategy (K + 1)) (earlyShootingStrategy (K + 1)) =
        1 + γ * (p₂ * (1 - p₁) * (1 / (1 - γ)) +
          (1 - p₁) * (1 - p₂) *
            expectedPayoff γ p₁ p₂ .P2 .s11
              (earlyShootingStrategy K) (earlyShootingStrategy K)) := by
      have h := expectedPayoff_scheduleStrategy_P2_of_true hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (earlyShootingSchedule (K + 1)) (by simp [earlyShootingSchedule_def])
      have hshift :
          (fun t ↦ earlyShootingSchedule (K + 1) (t + 1)) = earlyShootingSchedule K := by
        ext t; simp [earlyShootingSchedule_def]
      simpa [earlyShootingStrategy_def, hshift] using h
    rw [hsucc, ih]
    simp only [earlyShootingExpectedPayoffP2_def, earlyShootingExpectedPayoffP1_def]
    rw [eq_div_iff (mul_ne_zero hden1 hden2)]
    have hmul :
        (1 + γ * (p₂ * (1 - p₁) * (1 / (1 - γ)) +
          (1 - p₁) * (1 - p₂) *
            ((1 + γ ^ (K + 1) * (1 - p₂) ^ K * (1 - p₁) ^ K * p₁ -
              γ * (1 - p₂ + p₂ * p₁)) /
              ((1 - γ) * (1 - γ * (1 - p₂) * (1 - p₁)))))) *
          ((1 - γ) * (1 - γ * (1 - p₂) * (1 - p₁))) =
        (1 - γ) * (1 - γ * (1 - p₂) * (1 - p₁)) +
          γ * p₂ * (1 - p₁) * ((1 / (1 - γ)) * (1 - γ)) * (1 - γ * (1 - p₂) * (1 - p₁)) +
          γ * (1 - p₁) * (1 - p₂) *
            (((1 + γ ^ (K + 1) * (1 - p₂) ^ K * (1 - p₁) ^ K * p₁ -
              γ * (1 - p₂ + p₂ * p₁)) /
              ((1 - γ) * (1 - γ * (1 - p₂) * (1 - p₁)))) *
              ((1 - γ) * (1 - γ * (1 - p₂) * (1 - p₁)))) := by ring
    rw [hmul, one_div_mul_cancel hden1, div_mul_cancel₀ _ (mul_ne_zero hden1 hden2)]
    simp only [pow_succ']
    ring

/-- For every $K \in \mathbb{N}$, the early-shooting expected payoff $V_1^{DC(K)}$ is at least the
defecting expected payoff $V_1^D$, with difference
$\frac{\gamma^{K+1}(1 - p_1)^K(1 - p_2)^K p_2}{(1 - \gamma)(1 -
\gamma(1 - p_1)(1 - p_2))} \ge 0$. -/
theorem defectingExpectedPayoffP1_le_earlyShootingExpectedPayoffP1 {γ p₁ p₂ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (K : ℕ) :
    defectingExpectedPayoffP1 γ p₁ p₂ ≤ earlyShootingExpectedPayoffP1 γ p₁ p₂ K := by
  have hden1 : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hden2 : 0 < 1 - γ * (1 - p₁) * (1 - p₂) := by
    simpa using one_sub_gamma_mul_surv_pos hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      zero_le_one le_rfl zero_le_one le_rfl
  have hdiff :
      earlyShootingExpectedPayoffP1 γ p₁ p₂ K - defectingExpectedPayoffP1 γ p₁ p₂ =
        (γ ^ (K + 1) * (1 - p₁) ^ K * (1 - p₂) ^ K * p₂) /
          ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) := by
    rw [earlyShootingExpectedPayoffP1_def, defectingExpectedPayoffP1_def, ← sub_div]
    congr 1
    ring
  have hnonneg :
      0 ≤ (γ ^ (K + 1) * (1 - p₁) ^ K * (1 - p₂) ^ K * p₂) /
        ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) := by
    refine div_nonneg ?_ (mul_pos hden1 hden2).le
    have : 0 ≤ 1 - p₁ := sub_nonneg.mpr hp₁₁
    have : 0 ≤ 1 - p₂ := sub_nonneg.mpr hp₂₁
    positivity
  linarith

/-- Against $\widetilde{\sigma}^{DC(K)}$, no admissible strategy $\sigma_1 \in \Sigma$ gives $P_1$
more than $V_1^{DC(K)}$. -/
theorem expectedPayoff_P1_le_grimEarlyShooting {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    ∀ (K : ℕ) {σ₁ : Strategy}, IsAdmissibleStrategy σ₁ →
      expectedPayoff γ p₁ p₂ .P1 .s11 σ₁ (grimEarlyShootingStrategy .P2 K) ≤
        earlyShootingExpectedPayoffP1 γ p₁ p₂ K
  | 0, σ₁, hσ₁ => by
    rw [grimEarlyShootingStrategy_zero]
    have h0 : earlyShootingExpectedPayoffP1 γ p₁ p₂ 0 = 1 / (1 - γ) := by
      rw [← expectedPayoff_earlyShooting_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ 0,
        earlyShootingStrategy_zero,
        expectedPayoff_cooperating_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1]
      rfl
    rw [h0]
    exact expectedPayoff_s11_le_inv_one_sub hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1
      hσ₁ (isAdmissibleStrategy_grimCooperating .P2)
  | K + 1, σ₁, hσ₁ => by
    have h₂ := isAdmissibleStrategy_grimEarlyShooting .P2 (K + 1)
    rw [expectedPayoff_s11_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1 hσ₁ h₂]
    set x := σ₁ (FiniteHistory.initial .s11)
    have hx : 0 ≤ x ∧ x ≤ 1 := hσ₁.1 (FiniteHistory.initial .s11)
    have hinit2 : grimEarlyShootingStrategy .P2 (K + 1) (FiniteHistory.initial .s11) = 1 := by
      simp [grimEarlyShootingStrategy_def, earlyShootingSchedule_def]
    simp only [hinit2, stagePayoff_s10_P1, stagePayoff_s01_P1, mul_zero, add_zero]
    have hsum_le :
        ∑ f : Player → Bool,
          jointActionProb x 1 f *
            (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
              transitionProb p₁ p₂ .s11 f .s11 *
                expectedPayoff γ p₁ p₂ .P1 .s11
                  (shiftStrategy σ₁ .s11 f)
                  (shiftStrategy (grimEarlyShootingStrategy .P2 (K + 1)) .s11 f)) ≤
        x * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
          (1 - p₁) * (1 - p₂) * earlyShootingExpectedPayoffP1 γ p₁ p₂ K) +
        (1 - x) * ((1 - p₂) * defectingExpectedPayoffP1 γ p₁ p₂) := by
      rw [sum_jointAction]
      have hle_tt :
          ∀ f : Player → Bool, f .P1 = true →
            expectedPayoff γ p₁ p₂ .P1 .s11
              (shiftStrategy σ₁ .s11 f)
              (shiftStrategy (grimEarlyShootingStrategy .P2 (K + 1)) .s11 f) ≤
            earlyShootingExpectedPayoffP1 γ p₁ p₂ K := by
        intro f hf
        have hsh :
            shiftStrategy (grimEarlyShootingStrategy .P2 (K + 1)) .s11 f =
              grimEarlyShootingStrategy .P2 K := by
          rw [grimEarlyShootingStrategy_def, grimEarlyShootingStrategy_def]
          rw [shift_grimScheduleStrategy_of_eq .P2 (earlyShootingSchedule (K + 1)) .s11 f
            (by simp [hf, earlyShootingSchedule_def])]
          congr 1
        rw [hsh]
        exact expectedPayoff_P1_le_grimEarlyShooting hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ K
          (hσ₁.shift .s11 f)
      have hle_ft :
          ∀ f : Player → Bool, f .P1 = false →
            expectedPayoff γ p₁ p₂ .P1 .s11
              (shiftStrategy σ₁ .s11 f)
              (shiftStrategy (grimEarlyShootingStrategy .P2 (K + 1)) .s11 f) ≤
            defectingExpectedPayoffP1 γ p₁ p₂ := by
        intro f hf
        have hsh :
            shiftStrategy (grimEarlyShootingStrategy .P2 (K + 1)) .s11 f =
              defectingStrategy := by
          rw [grimEarlyShootingStrategy_def]
          exact shift_grimScheduleStrategy_of_ne .P2 (earlyShootingSchedule (K + 1)) .s11 f
            (by simp [hf, earlyShootingSchedule_def])
        rw [hsh]
        exact expectedPayoff_P1_le_defecting hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          (hσ₁.shift .s11 f)
      have h1 := hle_tt jointActionTT rfl
      have h2 := hle_ft jointActionFT rfl
      have hja_ff : jointActionProb x 1 jointActionFF = 0 := by
        simp [jointActionProb_def, actionProb_def, jointActionFF]
      have hja_tf : jointActionProb x 1 jointActionTF = 0 := by
        simp [jointActionProb_def, actionProb_def, jointActionTF]
      have hja_ft : jointActionProb x 1 jointActionFT = 1 - x := by
        simp [jointActionProb_def, actionProb_def, jointActionFT]
      have hja_tt : jointActionProb x 1 jointActionTT = x := by
        simp [jointActionProb_def, actionProb_def, jointActionTT]
      have htr_ft_10 : transitionProb p₁ p₂ .s11 jointActionFT .s10 = 0 := by
        simp [transitionProb_def, jointActionFT]
      have htr_ft_11 : transitionProb p₁ p₂ .s11 jointActionFT .s11 = 1 - p₂ := by
        simp [transitionProb_def, jointActionFT]
      have htr_tt_10 : transitionProb p₁ p₂ .s11 jointActionTT .s10 = p₁ * (1 - p₂) := by
        simp [transitionProb_def, jointActionTT]
      have htr_tt_11 : transitionProb p₁ p₂ .s11 jointActionTT .s11 = (1 - p₁) * (1 - p₂) := by
        simp [transitionProb_def, jointActionTT]
      rw [hja_ff, hja_tf, hja_ft, hja_tt, htr_ft_10, htr_ft_11, htr_tt_10, htr_tt_11]
      have hp1' : 0 ≤ 1 - p₁ := sub_nonneg.mpr hp₁₁
      have hp2' : 0 ≤ 1 - p₂ := sub_nonneg.mpr hp₂₁
      have hx' : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
      have h1' := mul_nonneg (mul_nonneg hx.1 (mul_nonneg hp1' hp2')) (sub_nonneg.mpr h1)
      have h2' := mul_nonneg (mul_nonneg hx' hp2') (sub_nonneg.mpr h2)
      linarith
    have hrec :
        earlyShootingExpectedPayoffP1 γ p₁ p₂ (K + 1) =
          1 + γ * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
            (1 - p₁) * (1 - p₂) * earlyShootingExpectedPayoffP1 γ p₁ p₂ K) := by
      rw [← expectedPayoff_earlyShooting_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (K + 1),
        ← expectedPayoff_earlyShooting_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ K,
        expectedPayoff_earlyShooting_succ hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ K]
    have hV_le :
        1 + γ * ((1 - p₂) * defectingExpectedPayoffP1 γ p₁ p₂) ≤
          earlyShootingExpectedPayoffP1 γ p₁ p₂ (K + 1) := by
      have h1 :
          1 + γ * ((1 - p₂) * defectingExpectedPayoffP1 γ p₁ p₂) ≤
            defectingExpectedPayoffP1 γ p₁ p₂ := by
        have hstep := oneStep_P1_defecting_le hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          (x := 0) zero_le_one
        have hrew0 :
            ∑ f : Player → Bool,
              jointActionProb 0 1 f *
                (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
                  transitionProb p₁ p₂ .s11 f .s11 * defectingExpectedPayoffP1 γ p₁ p₂) =
            (1 - p₂) * defectingExpectedPayoffP1 γ p₁ p₂ := by
          rw [sum_jointAction]
          simp only [jointActionProb_def, actionProb_def, transitionProb_def,
            jointActionFF, jointActionTF, jointActionFT, jointActionTT, Bool.false_eq_true,
            ↓reduceIte]
          ring
        rwa [hrew0] at hstep
      exact h1.trans
        (defectingExpectedPayoffP1_le_earlyShootingExpectedPayoffP1
          hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (K + 1))
    have hcomb :
        1 + γ * (x * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
          (1 - p₁) * (1 - p₂) * earlyShootingExpectedPayoffP1 γ p₁ p₂ K) +
          (1 - x) * ((1 - p₂) * defectingExpectedPayoffP1 γ p₁ p₂)) =
        x * earlyShootingExpectedPayoffP1 γ p₁ p₂ (K + 1) +
          (1 - x) * (1 + γ * ((1 - p₂) * defectingExpectedPayoffP1 γ p₁ p₂)) := by
      rw [hrec]
      ring
    have : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    nlinarith [mul_le_mul_of_nonneg_left hsum_le hγ₀]

/-- Against $\widetilde{\sigma}^{DC(K)}$, no admissible strategy $\sigma_2 \in \Sigma$ gives $P_2$
more than $V_2^{DC(K)}$. -/
theorem expectedPayoff_P2_le_grimEarlyShooting {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    ∀ (K : ℕ) {σ₂ : Strategy}, IsAdmissibleStrategy σ₂ →
      expectedPayoff γ p₁ p₂ .P2 .s11 (grimEarlyShootingStrategy .P1 K) σ₂ ≤
        earlyShootingExpectedPayoffP2 γ p₁ p₂ K
  | 0, σ₂, hσ₂ => by
    rw [grimEarlyShootingStrategy_zero]
    have h0 : earlyShootingExpectedPayoffP2 γ p₁ p₂ 0 = 1 / (1 - γ) := by
      rw [← expectedPayoff_earlyShooting_P2_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ 0,
        earlyShootingStrategy_zero,
        expectedPayoff_cooperating_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2]
      rfl
    rw [h0]
    exact expectedPayoff_s11_le_inv_one_sub hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2
      (isAdmissibleStrategy_grimCooperating .P1) hσ₂
  | K + 1, σ₂, hσ₂ => by
    have h₁ := isAdmissibleStrategy_grimEarlyShooting .P1 (K + 1)
    rw [expectedPayoff_s11_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2 h₁ hσ₂]
    set y := σ₂ (FiniteHistory.initial .s11)
    have hy : 0 ≤ y ∧ y ≤ 1 := hσ₂.1 (FiniteHistory.initial .s11)
    have hinit1 : grimEarlyShootingStrategy .P1 (K + 1) (FiniteHistory.initial .s11) = 1 := by
      simp [grimEarlyShootingStrategy_def, earlyShootingSchedule_def]
    simp only [hinit1, stagePayoff_s10_P2, stagePayoff_s01_P2, mul_zero, zero_add]
    have hsum_le :
        ∑ f : Player → Bool,
          jointActionProb 1 y f *
            (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
              transitionProb p₁ p₂ .s11 f .s11 *
                expectedPayoff γ p₁ p₂ .P2 .s11
                  (shiftStrategy (grimEarlyShootingStrategy .P1 (K + 1)) .s11 f)
                  (shiftStrategy σ₂ .s11 f)) ≤
        y * (p₂ * (1 - p₁) * (1 / (1 - γ)) +
          (1 - p₁) * (1 - p₂) * earlyShootingExpectedPayoffP2 γ p₁ p₂ K) +
        (1 - y) * ((1 - p₁) * defectingExpectedPayoffP2 γ p₁ p₂) := by
      rw [sum_jointAction]
      have hle_tt :
          ∀ f : Player → Bool, f .P2 = true →
            expectedPayoff γ p₁ p₂ .P2 .s11
              (shiftStrategy (grimEarlyShootingStrategy .P1 (K + 1)) .s11 f)
              (shiftStrategy σ₂ .s11 f) ≤
            earlyShootingExpectedPayoffP2 γ p₁ p₂ K := by
        intro f hf
        have hsh :
            shiftStrategy (grimEarlyShootingStrategy .P1 (K + 1)) .s11 f =
              grimEarlyShootingStrategy .P1 K := by
          rw [grimEarlyShootingStrategy_def, grimEarlyShootingStrategy_def]
          rw [shift_grimScheduleStrategy_of_eq .P1 (earlyShootingSchedule (K + 1)) .s11 f
            (by simp [hf, earlyShootingSchedule_def])]
          congr 1
        rw [hsh]
        exact expectedPayoff_P2_le_grimEarlyShooting hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ K
          (hσ₂.shift .s11 f)
      have hle_tf :
          ∀ f : Player → Bool, f .P2 = false →
            expectedPayoff γ p₁ p₂ .P2 .s11
              (shiftStrategy (grimEarlyShootingStrategy .P1 (K + 1)) .s11 f)
              (shiftStrategy σ₂ .s11 f) ≤
            defectingExpectedPayoffP2 γ p₁ p₂ := by
        intro f hf
        have hsh :
            shiftStrategy (grimEarlyShootingStrategy .P1 (K + 1)) .s11 f =
              defectingStrategy := by
          rw [grimEarlyShootingStrategy_def]
          exact shift_grimScheduleStrategy_of_ne .P1 (earlyShootingSchedule (K + 1)) .s11 f
            (by simp [hf, earlyShootingSchedule_def])
        rw [hsh]
        exact expectedPayoff_P2_le_defecting hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          (hσ₂.shift .s11 f)
      have h1 := hle_tt jointActionTT rfl
      have h2 := hle_tf jointActionTF rfl
      have hja_ff : jointActionProb 1 y jointActionFF = 0 := by
        simp [jointActionProb_def, actionProb_def, jointActionFF]
      have hja_tf : jointActionProb 1 y jointActionTF = 1 - y := by
        simp [jointActionProb_def, actionProb_def, jointActionTF]
      have hja_ft : jointActionProb 1 y jointActionFT = 0 := by
        simp [jointActionProb_def, actionProb_def, jointActionFT]
      have hja_tt : jointActionProb 1 y jointActionTT = y := by
        simp [jointActionProb_def, actionProb_def, jointActionTT]
      have htr_tf_01 : transitionProb p₁ p₂ .s11 jointActionTF .s01 = 0 := by
        simp [transitionProb_def, jointActionTF]
      have htr_tf_11 : transitionProb p₁ p₂ .s11 jointActionTF .s11 = 1 - p₁ := by
        simp [transitionProb_def, jointActionTF]
      have htr_tt_01 : transitionProb p₁ p₂ .s11 jointActionTT .s01 = (1 - p₁) * p₂ := by
        simp [transitionProb_def, jointActionTT]
      have htr_tt_11 : transitionProb p₁ p₂ .s11 jointActionTT .s11 = (1 - p₁) * (1 - p₂) := by
        simp [transitionProb_def, jointActionTT]
      rw [hja_ff, hja_tf, hja_ft, hja_tt, htr_tf_01, htr_tf_11, htr_tt_01, htr_tt_11]
      have hp1' : 0 ≤ 1 - p₁ := sub_nonneg.mpr hp₁₁
      have hp2' : 0 ≤ 1 - p₂ := sub_nonneg.mpr hp₂₁
      have hy' : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
      have h1' := mul_nonneg (mul_nonneg hy.1 (mul_nonneg hp1' hp2')) (sub_nonneg.mpr h1)
      have h2' := mul_nonneg (mul_nonneg hy' hp1') (sub_nonneg.mpr h2)
      linarith
    have hrec :
        earlyShootingExpectedPayoffP2 γ p₁ p₂ (K + 1) =
          1 + γ * (p₂ * (1 - p₁) * (1 / (1 - γ)) +
            (1 - p₁) * (1 - p₂) * earlyShootingExpectedPayoffP2 γ p₁ p₂ K) := by
      have h := expectedPayoff_scheduleStrategy_P2_of_true hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (earlyShootingSchedule (K + 1)) (by simp [earlyShootingSchedule_def])
      have hshift :
          (fun t ↦ earlyShootingSchedule (K + 1) (t + 1)) = earlyShootingSchedule K := by
        ext t; simp [earlyShootingSchedule_def]
      have hsucc :
          expectedPayoff γ p₁ p₂ .P2 .s11
            (earlyShootingStrategy (K + 1)) (earlyShootingStrategy (K + 1)) =
          1 + γ * (p₂ * (1 - p₁) * (1 / (1 - γ)) +
            (1 - p₁) * (1 - p₂) *
              expectedPayoff γ p₁ p₂ .P2 .s11
                (earlyShootingStrategy K) (earlyShootingStrategy K)) := by
        simpa [earlyShootingStrategy_def, hshift] using h
      rwa [expectedPayoff_earlyShooting_P2_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (K + 1),
        expectedPayoff_earlyShooting_P2_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ K] at hsucc
    have hV_le :
        1 + γ * ((1 - p₁) * defectingExpectedPayoffP2 γ p₁ p₂) ≤
          earlyShootingExpectedPayoffP2 γ p₁ p₂ (K + 1) := by
      have h1 :
          1 + γ * ((1 - p₁) * defectingExpectedPayoffP2 γ p₁ p₂) ≤
            defectingExpectedPayoffP2 γ p₁ p₂ := by
        have hstep := oneStep_P2_defecting_le hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          (y := 0) zero_le_one
        have hrew0 :
            ∑ f : Player → Bool,
              jointActionProb 1 0 f *
                (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
                  transitionProb p₁ p₂ .s11 f .s11 * defectingExpectedPayoffP2 γ p₁ p₂) =
            (1 - p₁) * defectingExpectedPayoffP2 γ p₁ p₂ := by
          rw [sum_jointAction]
          simp only [jointActionProb_def, actionProb_def, transitionProb_def,
            jointActionFF, jointActionTF, jointActionFT, jointActionTT, Bool.false_eq_true,
            ↓reduceIte]
          ring
        rwa [hrew0] at hstep
      exact h1.trans
        (defectingExpectedPayoffP1_le_earlyShootingExpectedPayoffP1
          hγ₀ hγ₁ hp₂₀ hp₂₁ hp₁₀ hp₁₁ (K + 1))
    have hcomb :
        1 + γ * (y * (p₂ * (1 - p₁) * (1 / (1 - γ)) +
          (1 - p₁) * (1 - p₂) * earlyShootingExpectedPayoffP2 γ p₁ p₂ K) +
          (1 - y) * ((1 - p₁) * defectingExpectedPayoffP2 γ p₁ p₂)) =
        y * earlyShootingExpectedPayoffP2 γ p₁ p₂ (K + 1) +
          (1 - y) * (1 + γ * ((1 - p₁) * defectingExpectedPayoffP2 γ p₁ p₂)) := by
      rw [hrec]
      ring
    have : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
    nlinarith [mul_le_mul_of_nonneg_left hsum_le hγ₀]

/-- For every $\gamma \in [0, 1)$, $p_1, p_2 \in [0, 1]$, and $K \in \mathbb{N}$, the grim
early-shooting profile $(\widetilde{\sigma}^{DC(K)}, \widetilde{\sigma}^{DC(K)})$ is a Nash
equilibrium of $\Gamma((1,1), \gamma)$ (strengthening Proposition 4.3). -/
theorem isDuelNashEquilibrium_grimEarlyShooting {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (K : ℕ) :
    IsDuelNashEquilibrium γ p₁ p₂
      (grimEarlyShootingStrategy .P1 K) (grimEarlyShootingStrategy .P2 K) := by
  rw [isDuelNashEquilibrium_iff]
  refine ⟨isAdmissibleStrategy_grimEarlyShooting .P1 K,
    isAdmissibleStrategy_grimEarlyShooting .P2 K,
    fun σ₁' hσ₁' ↦ ?_, fun σ₂' hσ₂' ↦ ?_⟩
  · rw [grimEarlyShootingStrategy_def, grimEarlyShootingStrategy_def,
      expectedPayoff_grimScheduleStrategy_self]
    change expectedPayoff γ p₁ p₂ .P1 .s11 σ₁' (grimEarlyShootingStrategy .P2 K) ≤
      expectedPayoff γ p₁ p₂ .P1 .s11 (earlyShootingStrategy K) (earlyShootingStrategy K)
    rw [expectedPayoff_earlyShooting_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ K]
    exact expectedPayoff_P1_le_grimEarlyShooting hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ K hσ₁'
  · rw [grimEarlyShootingStrategy_def, grimEarlyShootingStrategy_def,
      expectedPayoff_grimScheduleStrategy_self]
    change expectedPayoff γ p₁ p₂ .P2 .s11 (grimEarlyShootingStrategy .P1 K) σ₂' ≤
      expectedPayoff γ p₁ p₂ .P2 .s11 (earlyShootingStrategy K) (earlyShootingStrategy K)
    rw [expectedPayoff_earlyShooting_P2_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ K]
    exact expectedPayoff_P2_le_grimEarlyShooting hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ K hσ₂'

/-- **Proposition 4.3**: There exists $\gamma_0 \in (0, 1)$ such that for all
$\gamma \in (\gamma_0, 1)$ and all $K \in \mathbb{N}$,
$(\widetilde{\sigma}^{DC(K)}, \widetilde{\sigma}^{DC(K)})$ is a Nash equilibrium of
$\Gamma((1,1), \gamma)$. -/
theorem exists_gamma0_isDuelNashEquilibrium_grimEarlyShooting
    {p₁ p₂ : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    ∃ γ₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ γ ∈ Set.Ioo γ₀ 1, ∀ K : ℕ,
      IsDuelNashEquilibrium γ p₁ p₂
        (grimEarlyShootingStrategy .P1 K) (grimEarlyShootingStrategy .P2 K) := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun γ hγ K ↦ ?_⟩
  exact isDuelNashEquilibrium_grimEarlyShooting (by linarith [hγ.1]) hγ.2
    hp₁₀ hp₁₁ hp₂₀ hp₂₁ K

/-! ## Section 4.4: Proposition 4.4 — Mutual Late Shooting Is Not a Nash Equilibrium -/

/-- One-step reduction when $P_1$ uses a schedule strategy with `sched₁ 1 = false` and $P_2$ uses a
grim schedule strategy with `sched₂ 1 = false` (neither shoots at turn $1$, and no deviation occurs
at turn $1$). -/
theorem expectedPayoff_schedule_grimSchedule_of_false {γ p₁ p₂ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (sched₁ sched₂ : ℕ → Bool) (h1 : sched₁ 1 = false) (h2 : sched₂ 1 = false) :
    expectedPayoff γ p₁ p₂ .P1 .s11
        (scheduleStrategy sched₁) (grimScheduleStrategy .P2 sched₂) =
      1 + γ * expectedPayoff γ p₁ p₂ .P1 .s11
        (scheduleStrategy (fun t ↦ sched₁ (t + 1)))
        (grimScheduleStrategy .P2 (fun t ↦ sched₂ (t + 1))) := by
  have hadm₁ := isAdmissibleStrategy_scheduleStrategy sched₁
  have hadm₂ := isAdmissibleStrategy_grimScheduleStrategy .P2 sched₂
  rw [expectedPayoff_s11_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1 hadm₁ hadm₂]
  simp only [scheduleStrategy_initial_s11, grimScheduleStrategy_initial_s11, h1, h2,
    Bool.false_eq_true, ↓reduceIte, stagePayoff_s10_P1, stagePayoff_s01_P1, mul_zero, add_zero,
    shift_scheduleStrategy]
  have hsum :
      ∑ f : Player → Bool,
        jointActionProb 0 0 f *
          (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
            transitionProb p₁ p₂ .s11 f .s11 *
              expectedPayoff γ p₁ p₂ .P1 .s11
                (scheduleStrategy (fun t ↦ sched₁ (t + 1)))
                (shiftStrategy (grimScheduleStrategy .P2 sched₂) .s11 f)) =
      ∑ f : Player → Bool,
        jointActionProb 0 0 f *
          (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
            transitionProb p₁ p₂ .s11 f .s11 *
              expectedPayoff γ p₁ p₂ .P1 .s11
                (scheduleStrategy (fun t ↦ sched₁ (t + 1)))
                (grimScheduleStrategy .P2 (fun t ↦ sched₂ (t + 1)))) := by
    refine sum_congr rfl fun f _ ↦ ?_
    by_cases hf1 : f .P1 = false
    · have heq : f .P1 = sched₂ 1 := by rw [hf1, h2]
      rw [shift_grimScheduleStrategy_of_eq .P2 sched₂ .s11 f heq]
    · have hja : jointActionProb 0 0 f = 0 := by
        simp only [jointActionProb_def, actionProb_def]
        rcases hfp1 : f .P1 <;> simp_all
      simp [hja]
  rw [hsum]
  have hrew :
      ∑ f : Player → Bool,
        jointActionProb 0 0 f *
          (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
            transitionProb p₁ p₂ .s11 f .s11 *
              expectedPayoff γ p₁ p₂ .P1 .s11
                (scheduleStrategy (fun t ↦ sched₁ (t + 1)))
                (grimScheduleStrategy .P2 (fun t ↦ sched₂ (t + 1)))) =
      (∑ f : Player → Bool, jointActionProb 0 0 f * transitionProb p₁ p₂ .s11 f .s10) *
        (1 / (1 - γ)) +
      (∑ f : Player → Bool, jointActionProb 0 0 f * transitionProb p₁ p₂ .s11 f .s11) *
        expectedPayoff γ p₁ p₂ .P1 .s11
          (scheduleStrategy (fun t ↦ sched₁ (t + 1)))
          (grimScheduleStrategy .P2 (fun t ↦ sched₂ (t + 1))) := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun f _ ↦ by ring
  rw [hrew, sum_jointActionProb_mul_transitionProb_s11,
    sum_jointActionProb_mul_transitionProb_s11]
  ring

/-- Expansion of $P_1$'s expected payoff when deviating to $\sigma^{CD(m+1)}$ (shooting one turn
early) against $\widetilde{\sigma}^{CD(m+2)}$ (Section 4, Proof of Proposition 4.4). -/
theorem expectedPayoff_lateShooting_grimLateShooting_expansion {γ p₁ p₂ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (m : ℕ) :
    expectedPayoff γ p₁ p₂ .P1 .s11
        (lateShootingStrategy (m + 1)) (grimLateShootingStrategy .P2 (m + 2)) =
      (∑ k ∈ range (m + 1), γ ^ k) +
        γ ^ (m + 1) * (p₁ * (1 / (1 - γ)) + (1 - p₁) * defectingExpectedPayoffP1 γ p₁ p₂) := by
  induction m with
  | zero =>
    rw [zero_add, lateShootingStrategy_one, sum_range_one, pow_zero, pow_one,
      grimLateShootingStrategy_def]
    exact expectedPayoff_defecting_grimSchedule_of_false_P1 hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      (lateShootingSchedule 2) (by decide)
  | succ m ih =>
    rw [lateShootingStrategy_def, grimLateShootingStrategy_def]
    rw [expectedPayoff_schedule_grimSchedule_of_false hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      (lateShootingSchedule (m + 1 + 1)) (lateShootingSchedule (m + 1 + 2))
      (by simp [lateShootingSchedule_def]) (by simp [lateShootingSchedule_def])]
    have hsh1 :
        (fun t ↦ lateShootingSchedule (m + 1 + 1) (t + 1)) = lateShootingSchedule (m + 1) :=
      rfl
    have hsh2 :
        (fun t ↦ lateShootingSchedule (m + 1 + 2) (t + 1)) = lateShootingSchedule (m + 2) :=
      rfl
    rw [hsh1, hsh2]
    change 1 + γ * expectedPayoff γ p₁ p₂ .P1 .s11
        (lateShootingStrategy (m + 1)) (grimLateShootingStrategy .P2 (m + 2)) = _
    rw [ih, sum_range_succ' _ (m + 1), pow_zero]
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

/-- Closed-form formula for $P_1$'s expected payoff when deviating to $\sigma^{CD(K-1)}$ against
$\widetilde{\sigma}^{CD(K)}$ for $K \ge 2$ (Section 4, Proof of Proposition 4.4):
$\overline{Q}_1((1,1), \sigma^{CD(K-1)}, \widetilde{\sigma}^{CD(K)}) =
\frac{1 - \gamma(1 - p_1)(1 - p_2) - \gamma^K p_2 (1 - p_1)}{(1 - \gamma)(1 -
\gamma(1 - p_1)(1 - p_2))}$. -/
theorem expectedPayoff_lateShooting_pred_grimLateShooting_P1 {γ p₁ p₂ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    {K : ℕ} (hK : 2 ≤ K) :
    expectedPayoff γ p₁ p₂ .P1 .s11
        (lateShootingStrategy (K - 1)) (grimLateShootingStrategy .P2 K) =
      (1 - γ * (1 - p₁) * (1 - p₂) - γ ^ K * p₂ * (1 - p₁)) /
        ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) := by
  rcases Nat.exists_eq_add_of_le' hK with ⟨m, rfl⟩
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub, expectedPayoff_lateShooting_grimLateShooting_expansion
    hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ m, geom_sum_eq hγ₁.ne, defectingExpectedPayoffP1_def]
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hden1' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ₁.ne
  have hden2 : 1 - γ * (1 - p₁) * (1 - p₂) ≠ 0 := by
    simpa using (one_sub_gamma_mul_surv_pos hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      zero_le_one le_rfl zero_le_one le_rfl).ne'
  rw [eq_div_iff (mul_ne_zero hden1 hden2)]
  have hmul :
      ((γ ^ (m + 1) - 1) / (γ - 1) +
        γ ^ (m + 1) * (p₁ * (1 / (1 - γ)) +
          (1 - p₁) * ((1 - γ * (1 - p₁ * (1 - p₂))) /
            ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))))) *
        ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) =
      ((γ ^ (m + 1) - 1) / (γ - 1)) * (1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)) +
        γ ^ (m + 1) * p₁ * ((1 / (1 - γ)) * (1 - γ)) * (1 - γ * (1 - p₁) * (1 - p₂)) +
        γ ^ (m + 1) * (1 - p₁) *
          (((1 - γ * (1 - p₁ * (1 - p₂))) /
            ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))) *
            ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂)))) := by ring
  rw [hmul, one_div_mul_cancel hden1, div_mul_cancel₀ _ (mul_ne_zero hden1 hden2)]
  field_simp [hden1']
  simp only [pow_succ']
  ring

/-- Normalized payoff difference $\delta v_1 = (1 - \gamma)(\overline{Q}_1((1,1),
\widetilde{\sigma}^{CD(K)}, \widetilde{\sigma}^{CD(K)}) - \overline{Q}_1((1,1),
\sigma^{CD(K-1)}, \widetilde{\sigma}^{CD(K)})) = -\frac{p_1 p_2 \gamma^K}{1 -
\gamma(1 - p_1)(1 - p_2)}$ when $P_1$ deviates to $\sigma^{CD(K-1)}$ (Section 4, Proof of
Proposition 4.4). -/
theorem normalizedExpectedPayoff_grimLateShooting_sub_deviation_P1 {γ p₁ p₂ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    {K : ℕ} (hK : 2 ≤ K) :
    (1 - γ) * (expectedPayoff γ p₁ p₂ .P1 .s11
        (grimLateShootingStrategy .P1 K) (grimLateShootingStrategy .P2 K) -
      expectedPayoff γ p₁ p₂ .P1 .s11
        (lateShootingStrategy (K - 1)) (grimLateShootingStrategy .P2 K)) =
    -(p₁ * p₂ * γ ^ K) / (1 - γ * (1 - p₁) * (1 - p₂)) := by
  have hK1 : 1 ≤ K := by omega
  have hself :
      expectedPayoff γ p₁ p₂ .P1 .s11
        (grimLateShootingStrategy .P1 K) (grimLateShootingStrategy .P2 K) =
      lateShootingExpectedPayoffP1 γ p₁ p₂ K := by
    rw [grimLateShootingStrategy_def, grimLateShootingStrategy_def,
      expectedPayoff_grimScheduleStrategy_self]
    exact expectedPayoff_lateShooting_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hK1
  rw [hself, expectedPayoff_lateShooting_pred_grimLateShooting_P1
    hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hK, lateShootingExpectedPayoffP1_def]
  have hden1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  rw [mul_sub, ← mul_div_assoc, mul_div_mul_left _ _ hden1,
    ← mul_div_assoc, mul_div_mul_left _ _ hden1, ← sub_div]
  congr 1
  ring

/-- **Proposition 4.4**: For every $\gamma \in (0, 1)$, $p_1, p_2 \in (0, 1)$, and $K \ge 2$, the
grim-late-shooting pair $(\widetilde{\sigma}^{CD(K)}, \widetilde{\sigma}^{CD(K)})$ is not a Nash
equilibrium of $\Gamma((1,1), \gamma)$. -/
theorem not_isDuelNashEquilibrium_grimLateShooting {γ p₁ p₂ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 < p₁) (hp₁₁ : p₁ < 1) (hp₂₀ : 0 < p₂) (hp₂₁ : p₂ < 1)
    {K : ℕ} (hK : 2 ≤ K) :
    ¬ IsDuelNashEquilibrium γ p₁ p₂
      (grimLateShootingStrategy .P1 K) (grimLateShootingStrategy .P2 K) := by
  intro hne
  rw [isDuelNashEquilibrium_iff] at hne
  have hbr := hne.2.2.1 (lateShootingStrategy (K - 1)) (isAdmissibleStrategy_lateShooting (K - 1))
  have hdiff := normalizedExpectedPayoff_grimLateShooting_sub_deviation_P1
    hγ₀.le hγ₁ hp₁₀.le hp₁₁.le hp₂₀.le hp₂₁.le hK
  have hden1 : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hden2 : 0 < 1 - γ * (1 - p₁) * (1 - p₂) := by
    simpa using one_sub_gamma_mul_surv_pos hγ₀.le hγ₁ hp₁₀.le hp₁₁.le hp₂₀.le hp₂₁.le
      zero_le_one le_rfl zero_le_one le_rfl
  have hneg :
      -(p₁ * p₂ * γ ^ K) / (1 - γ * (1 - p₁) * (1 - p₂)) < 0 := by
    rw [neg_div, neg_lt_zero]
    exact div_pos (by positivity) hden2
  have hnonneg :
      0 ≤ (1 - γ) * (expectedPayoff γ p₁ p₂ .P1 .s11
        (grimLateShootingStrategy .P1 K) (grimLateShootingStrategy .P2 K) -
      expectedPayoff γ p₁ p₂ .P1 .s11
        (lateShootingStrategy (K - 1)) (grimLateShootingStrategy .P2 K)) :=
    mul_nonneg hden1.le (sub_nonneg.mpr hbr)
  linarith

end Papers.arxiv_2304_05024
