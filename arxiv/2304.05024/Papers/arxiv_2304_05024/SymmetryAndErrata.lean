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

public import Papers.arxiv_2304_05024.PeriodicEquilibrium

/-!
# Player-Swap Symmetry, Section 2/5 Lemmas, Section 3.5/4 Notes, and Non-Vacuity

This module complements the core formalization of Athanasios Kehagias, *On the Nash Equilibria of
a Simple Discounted Duel* (`arXiv:2304.05024v1`):

- **Complementary Section 2 and Section 5 lemmas**: `stagePayoff_eq_zero_of_playerState_ne_alive`
  (zero stage payoff whenever a player is not in state `alive`) and
  `expectedPayoff_cooperating_sub_defecting` (the player-indexed Section 5 Pareto payoff difference
  in terms of `hitProb p₁ p₂ n.other`).
- **Player-swap symmetry**: `FiniteHistory.swap`, `Strategy.swap`, `StationaryStrategy.swap`,
  `stepExpectedStagePayoff_swap`, `expectedPayoff_swap`, `normalizedExpectedPayoff_swap`, and
  `isDuelNashEquilibrium_swap`, plus symmetric $P_2$ closed-form payoffs
  (`normalizedExpectedPayoff_earlyShooting_P2_eq`, `expectedPayoff_lateShooting_P2_eq`,
  `normalizedExpectedPayoff_lateShooting_P2_eq`, `normalizedExpectedPayoff_periodicShooting_P2_eq`).
- **Proposition 4.1 on full $\Sigma$**: `isDuelNashEquilibrium_stationary_iff` characterizing which
  stationary pairs $(\sigma_1, \sigma_2)$ form Nash equilibria in the full history-dependent
  strategy set $\Sigma$ (deducing $\sigma_1, \sigma_2 \in \overline{\Sigma}$ from admissibility
  in $\Sigma$).
- **Section 3.5 and Section 4 formalization notes, boundary refinements, and calculation checks**:
  - **Section 3.5 / Equation (5)**: Boundary witness at $K = 0$ showing why the closed-form
    formula `lateShootingExpectedPayoffP1` requires `1 ≤ K` (`lateShootingStrategy_zero`,
    `lateShootingExpectedPayoffP1_zero_ne_actual`).
  - **Proposition 4.4**: Boundary disproofs of the literal `K : ℕ` (and `1 ≤ K`) statements, both
    universally and for any fixed $\gamma \in [0, 1)$, $p_1, p_2 \in [0, 1]$, via the cases
    $K \le 1$ where $\sigma^{CD(0)} = \sigma^D$ (`lateShootingStrategy_zero`) and
    $\widetilde{\sigma}^{CD(K)} = \sigma^D$ IS a Nash equilibrium
    (`isDuelNashEquilibrium_grimLateShooting_of_le_one`,
    `not_forall_not_isDuelNashEquilibrium_grimLateShooting`,
    `not_forall_not_isDuelNashEquilibrium_grimLateShooting_of_fixed`,
    `not_forall_pos_not_isDuelNashEquilibrium_grimLateShooting_of_fixed`), plus the intermediate
    calculation divergence for $K \ge 2$ (`prop4_4_claimedDiff_ne_actual`,
    `prop4_4_claimedDiff_ne_actual_forall`).
  - **Proposition 4.2**: Explicit calculation divergence between the proof's intermediate $\gamma^3$
    formulas and the actual $\gamma^2$ expressions (`prop4_2_claimedDiff_ne_actual`).
  - **Proposition 4.3**: Calculation divergences in Case I (`prop4_3_caseI_claimed_ne_actual`) and
    Case II (`expectedPayoff_lateShooting_two_grimEarlyShooting_one`,
    `prop4_3_caseII_claimed_ne_actual`, `prop4_3_caseII_limit_ne_actual`).
  - **Proposition 4.5**: Clarification of the $M = 0$ parameter neighborhood $I_0 \not\subseteq
    (0,1)^3$ alongside equilibrium of $(\widetilde{\sigma}^{P(0)}, \widetilde{\sigma}^{P(0)}) =
    (\sigma^D, \sigma^D)$ on $[0, 1) \times [0, 1]^2$
    (`isDuelNashEquilibrium_grimPeriodicShooting_zero`) and the unified theorem for all
    $M \in \mathbb{N}$ on $I_M \cap (0, 1)^3$
    (`exists_delta_isDuelNashEquilibrium_grimPeriodicShooting_valid`).
- **Intended-domain non-vacuity**: Joint-hypothesis witnesses on asymmetric parameters
  $(1/2, 1/3, 2/3)$ (`nonvacuity_asymmetric_equilibria_and_separation`,
  `nonvacuity_prop4_4_boundary_separation`) and the $M = 1$ center `(9/10, (1 - exp(-1))/10)`
  (`nonvacuity_periodic_equilibrium_M1`).

## Main declarations

- `Papers.arxiv_2304_05024.stagePayoff_eq_zero_of_playerState_ne_alive`
- `Papers.arxiv_2304_05024.expectedPayoff_cooperating_sub_defecting`
- `Papers.arxiv_2304_05024.FiniteHistory.swap`
- `Papers.arxiv_2304_05024.Strategy.swap`
- `Papers.arxiv_2304_05024.expectedPayoff_swap`
- `Papers.arxiv_2304_05024.isDuelNashEquilibrium_swap`
- `Papers.arxiv_2304_05024.expectedPayoff_lateShooting_P2_eq`
- `Papers.arxiv_2304_05024.isDuelNashEquilibrium_stationary_iff`
- `Papers.arxiv_2304_05024.lateShootingStrategy_zero`
- `Papers.arxiv_2304_05024.lateShootingExpectedPayoffP1_zero_ne_actual`
- `Papers.arxiv_2304_05024.not_forall_not_isDuelNashEquilibrium_grimLateShooting`
- `Papers.arxiv_2304_05024.not_forall_not_isDuelNashEquilibrium_grimLateShooting_of_fixed`
- `Papers.arxiv_2304_05024.not_forall_pos_not_isDuelNashEquilibrium_grimLateShooting_of_fixed`
- `Papers.arxiv_2304_05024.prop4_4_claimedDiff_ne_actual`
- `Papers.arxiv_2304_05024.prop4_4_claimedDiff_ne_actual_forall`
- `Papers.arxiv_2304_05024.prop4_2_claimedDiff_ne_actual`
- `Papers.arxiv_2304_05024.prop4_3_caseI_claimed_ne_actual`
- `Papers.arxiv_2304_05024.prop4_3_caseII_claimed_ne_actual`
- `Papers.arxiv_2304_05024.isDuelNashEquilibrium_grimPeriodicShooting_zero`
- `Papers.arxiv_2304_05024.exists_delta_isDuelNashEquilibrium_grimPeriodicShooting_valid`
- `Papers.arxiv_2304_05024.nonvacuity_asymmetric_equilibria_and_separation`
- `Papers.arxiv_2304_05024.nonvacuity_prop4_4_boundary_separation`
- `Papers.arxiv_2304_05024.nonvacuity_periodic_equilibrium_M1`
-/

public section

namespace Papers.arxiv_2304_05024

open Finset

/-! ## Complementary Section 2 and Section 5 Results -/

/-- A player who is no longer in individual state `PlayerState.alive` receives zero stage
payoff in that round (Section 2). -/
theorem stagePayoff_eq_zero_of_playerState_ne_alive (γ : ℝ) {n : Player} {s : DuelState}
    (hs : s.playerState n ≠ .alive) : stagePayoff γ n s = 0 := by
  cases s <;> cases n <;> first | exact False.elim (hs rfl) | rfl

/-- Exact payoff difference between mutual cooperation and mutual defection for arbitrary player
$n \in \{P_1, P_2\}$ (Section 5):
$\overline{Q}_n((1,1), \sigma^C, \sigma^C) - \overline{Q}_n((1,1), \sigma^D, \sigma^D) =
\frac{\gamma p_{-n}}{(1 - \gamma)(1 - \gamma(1 - p_1)(1 - p_2))}$. -/
theorem expectedPayoff_cooperating_sub_defecting {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (n : Player) :
    expectedPayoff γ p₁ p₂ n .s11 cooperatingStrategy cooperatingStrategy -
        expectedPayoff γ p₁ p₂ n .s11 defectingStrategy defectingStrategy =
      (γ * hitProb p₁ p₂ n.other) / ((1 - γ) * (1 - γ * (1 - p₁) * (1 - p₂))) := by
  cases n with
  | P1 =>
    rw [Player.other_P1, hitProb_P2]
    exact expectedPayoff_cooperating_sub_defecting_P1 hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
  | P2 =>
    rw [Player.other_P2, hitProb_P1]
    exact expectedPayoff_cooperating_sub_defecting_P2 hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁

/-! ## Player-Swap Symmetry and $P_2$ Closed Forms -/

private theorem duelState_swap_eq_s11_iff (s : DuelState) : s.swap = .s11 ↔ s = .s11 := by
  cases s <;> exact ⟨by decide, by decide⟩

private theorem duelState_swap_s11 : DuelState.s11.swap = .s11 := rfl

private def playerActionSwapEquiv : (Player → Bool) ≃ (Player → Bool) where
  toFun f n := f n.other
  invFun f n := f n.other
  left_inv f := by ext n; simp
  right_inv f := by ext n; simp

private def duelStateSwapEquiv : DuelState ≃ DuelState where
  toFun := DuelState.swap
  invFun := DuelState.swap
  left_inv := DuelState.swap_swap
  right_inv := DuelState.swap_swap

/-- Swap players $P_1 \leftrightarrow P_2$ along a finite history `h : FiniteHistory`. -/
def FiniteHistory.swap (h : FiniteHistory) : FiniteHistory where
  s₀ := h.s₀.swap
  steps := h.steps.map fun p ↦ (fun n ↦ p.1 n.other, p.2.swap)

@[simp]
theorem FiniteHistory.swap_s0 (h : FiniteHistory) : h.swap.s₀ = h.s₀.swap := by
  unfold FiniteHistory.swap
  rfl

@[simp]
theorem FiniteHistory.swap_steps (h : FiniteHistory) :
    h.swap.steps = h.steps.map fun p ↦ (fun n ↦ p.1 n.other, p.2.swap) := by
  unfold FiniteHistory.swap
  rfl

@[simp]
theorem FiniteHistory.swap_swap (h : FiniteHistory) : h.swap.swap = h := by
  cases h with
  | mk s₀ steps =>
    rw [FiniteHistory.swap, FiniteHistory.swap]
    simp only [DuelState.swap_swap, List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id steps]
    refine List.map_congr_left fun p _ ↦ ?_
    ext n
    · simp
    · simp

@[simp]
theorem FiniteHistory.initial_swap (s₀ : DuelState) :
    (FiniteHistory.initial s₀).swap = FiniteHistory.initial s₀.swap := by
  unfold FiniteHistory.swap
  rfl

@[simp]
theorem FiniteHistory.prependStep_swap (s₀ : DuelState) (f : Player → Bool) (h : FiniteHistory) :
    (h.prependStep s₀ f).swap = h.swap.prependStep s₀.swap (fun n ↦ f n.other) := by
  unfold FiniteHistory.swap
  rfl

@[simp]
theorem FiniteHistory.round_swap (h : FiniteHistory) : h.swap.round = h.round := by
  rcases h with ⟨s₀, steps⟩
  induction steps generalizing s₀ with
  | nil => rfl
  | cons p rest ih =>
    have hL :
        (FiniteHistory.mk s₀ (p :: rest)).swap =
          (FiniteHistory.mk p.2 rest).swap.prependStep s₀.swap (fun n ↦ p.1 n.other) := rfl
    have hR :
        FiniteHistory.mk s₀ (p :: rest) =
          (FiniteHistory.mk p.2 rest).prependStep s₀ p.1 := rfl
    rw [hL, FiniteHistory.round_prependStep, hR, FiniteHistory.round_prependStep, ih p.2]

@[simp]
theorem FiniteHistory.currentState_swap (h : FiniteHistory) :
    h.swap.currentState = h.currentState.swap := by
  rcases h with ⟨s₀, steps⟩
  induction steps generalizing s₀ with
  | nil => rfl
  | cons p rest ih =>
    have hL :
        (FiniteHistory.mk s₀ (p :: rest)).swap =
          (FiniteHistory.mk p.2 rest).swap.prependStep s₀.swap (fun n ↦ p.1 n.other) := rfl
    have hR :
        FiniteHistory.mk s₀ (p :: rest) =
          (FiniteHistory.mk p.2 rest).prependStep s₀ p.1 := rfl
    rw [hL, FiniteHistory.currentState_prependStep, hR,
      FiniteHistory.currentState_prependStep, ih p.2]

/-- Player-swapped strategy $\sigma^{\mathrm{swap}}(h) = \sigma(h^{\mathrm{swap}})$. -/
def Strategy.swap (σ : Strategy) : Strategy :=
  fun h ↦ σ h.swap

@[simp]
theorem Strategy.swap_apply (σ : Strategy) (h : FiniteHistory) : σ.swap h = σ h.swap := by
  unfold Strategy.swap
  rfl

@[simp]
theorem Strategy.swap_swap (σ : Strategy) : σ.swap.swap = σ := by
  ext h
  simp

theorem isAdmissibleStrategy_swap (σ : Strategy) :
    IsAdmissibleStrategy σ.swap ↔ IsAdmissibleStrategy σ := by
  change ((∀ h : FiniteHistory, 0 ≤ σ h.swap ∧ σ h.swap ≤ 1) ∧
      ∀ h : FiniteHistory, h.currentState ≠ .s11 → σ h.swap = 0) ↔
    (∀ h : FiniteHistory, 0 ≤ σ h ∧ σ h ≤ 1) ∧
      ∀ h : FiniteHistory, h.currentState ≠ .s11 → σ h = 0
  constructor
  · rintro ⟨h01, h0⟩
    refine ⟨fun h ↦ ?_, fun h hh ↦ ?_⟩
    · simpa using h01 h.swap
    · have hh' : h.swap.currentState ≠ .s11 := by
        rw [FiniteHistory.currentState_swap, ne_eq, duelState_swap_eq_s11_iff]
        exact hh
      simpa using h0 h.swap hh'
  · rintro ⟨h01, h0⟩
    refine ⟨fun h ↦ h01 h.swap, fun h hh ↦ ?_⟩
    apply h0 h.swap
    rw [FiniteHistory.currentState_swap, ne_eq, duelState_swap_eq_s11_iff]
    exact hh

@[simp]
theorem shiftStrategy_swap (σ : Strategy) (s₀ : DuelState) (f : Player → Bool) :
    shiftStrategy σ.swap s₀ f = (shiftStrategy σ s₀.swap (fun n ↦ f n.other)).swap := by
  ext h
  rw [shiftStrategy_def, Strategy.swap_apply, shiftStrategy_def]
  dsimp only
  rw [Strategy.swap_apply, FiniteHistory.prependStep_swap]

/-- Player-swapped stationary strategy $\sigma^{\mathrm{swap}}(s) = \sigma(s^{\mathrm{swap}})$. -/
def StationaryStrategy.swap (σ : StationaryStrategy) : StationaryStrategy :=
  fun s ↦ σ s.swap

@[simp]
theorem StationaryStrategy.swap_apply (σ : StationaryStrategy) (s : DuelState) :
    σ.swap s = σ s.swap := by
  unfold StationaryStrategy.swap
  rfl

@[simp]
theorem StationaryStrategy.swap_swap (σ : StationaryStrategy) : σ.swap.swap = σ := by
  ext s
  simp

@[simp]
theorem StationaryStrategy.toStrategy_swap (σ : StationaryStrategy) :
    σ.swap.toStrategy = σ.toStrategy.swap := by
  ext h
  rw [StationaryStrategy.toStrategy_def, Strategy.swap_apply, StationaryStrategy.toStrategy_def]
  simp

theorem isAdmissibleStationaryStrategy_swap (σ : StationaryStrategy) :
    IsAdmissibleStationaryStrategy σ.swap ↔ IsAdmissibleStationaryStrategy σ := by
  change ((0 ≤ σ DuelState.s11.swap ∧ σ DuelState.s11.swap ≤ 1) ∧
      ∀ s : DuelState, s ≠ .s11 → σ s.swap = 0) ↔
    (0 ≤ σ .s11 ∧ σ .s11 ≤ 1) ∧ ∀ s : DuelState, s ≠ .s11 → σ s = 0
  rw [duelState_swap_s11]
  refine and_congr_right fun _ ↦ ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · have hsw := h s.swap (by rw [ne_eq, duelState_swap_eq_s11_iff]; exact hs)
    simpa using hsw
  · exact h s.swap (by rw [ne_eq, duelState_swap_eq_s11_iff]; exact hs)

/-- Any deterministic schedule strategy is invariant under player-swap symmetry. -/
@[simp]
theorem scheduleStrategy_swap (sched : ℕ → Bool) :
    (scheduleStrategy sched).swap = scheduleStrategy sched := by
  ext h
  rw [Strategy.swap_apply, scheduleStrategy_def, scheduleStrategy_def,
    FiniteHistory.currentState_swap, FiniteHistory.round_swap]
  simp only [duelState_swap_eq_s11_iff]

@[simp]
theorem earlyShootingStrategy_swap (K : ℕ) :
    (earlyShootingStrategy K).swap = earlyShootingStrategy K :=
  scheduleStrategy_swap _

@[simp]
theorem lateShootingStrategy_swap (K : ℕ) :
    (lateShootingStrategy K).swap = lateShootingStrategy K :=
  scheduleStrategy_swap _

@[simp]
theorem periodicShootingStrategy_swap (M : ℕ) :
    (periodicShootingStrategy M).swap = periodicShootingStrategy M :=
  scheduleStrategy_swap _

/-- Round-`t` expected stage payoff is invariant under swapping players $P_1 \leftrightarrow P_2$,
accuracies $p_1 \leftrightarrow p_2$, strategies $(\sigma_1, \sigma_2) \leftrightarrow
(\sigma_2^{\mathrm{swap}}, \sigma_1^{\mathrm{swap}})$, and state $s_0 \leftrightarrow
s_0^{\mathrm{swap}}$. -/
theorem stepExpectedStagePayoff_swap (γ p₁ p₂ : ℝ) (n : Player) :
    ∀ (t : ℕ) (s₀ : DuelState) (σ₁ σ₂ : Strategy),
      stepExpectedStagePayoff γ p₂ p₁ n.other t s₀.swap σ₂.swap σ₁.swap =
        stepExpectedStagePayoff γ p₁ p₂ n t s₀ σ₁ σ₂
  | 0, s₀, _, _ => by
    rw [stepExpectedStagePayoff_zero, stepExpectedStagePayoff_zero, stagePayoff_swap]
  | t + 1, s₀, σ₁, σ₂ => by
    change (∑ f : Player → Bool, ∑ s₁ : DuelState,
      jointActionProb (σ₂.swap (FiniteHistory.initial s₀.swap))
        (σ₁.swap (FiniteHistory.initial s₀.swap)) f *
        transitionProb p₂ p₁ s₀.swap f s₁ *
        stepExpectedStagePayoff γ p₂ p₁ n.other t s₁
          (shiftStrategy σ₂.swap s₀.swap f) (shiftStrategy σ₁.swap s₀.swap f)) =
      ∑ f : Player → Bool, ∑ s₁ : DuelState,
        jointActionProb (σ₁ (FiniteHistory.initial s₀)) (σ₂ (FiniteHistory.initial s₀)) f *
          transitionProb p₁ p₂ s₀ f s₁ *
          stepExpectedStagePayoff γ p₁ p₂ n t s₁
            (shiftStrategy σ₁ s₀ f) (shiftStrategy σ₂ s₀ f)
    refine (Fintype.sum_equiv playerActionSwapEquiv _ _ fun f ↦ ?_).symm
    refine Fintype.sum_equiv duelStateSwapEquiv _ _ fun s₁ ↦ ?_
    have hx₂ : σ₂.swap (FiniteHistory.initial s₀.swap) = σ₂ (FiniteHistory.initial s₀) := by
      rw [Strategy.swap_apply, ← FiniteHistory.initial_swap, FiniteHistory.swap_swap]
    have hx₁ : σ₁.swap (FiniteHistory.initial s₀.swap) = σ₁ (FiniteHistory.initial s₀) := by
      rw [Strategy.swap_apply, ← FiniteHistory.initial_swap, FiniteHistory.swap_swap]
    have hsh₂ : shiftStrategy σ₂.swap s₀.swap (playerActionSwapEquiv f) =
        (shiftStrategy σ₂ s₀ f).swap := by
      rw [shiftStrategy_swap, DuelState.swap_swap]
      congr 1
      ext m
      simp [playerActionSwapEquiv]
    have hsh₁ : shiftStrategy σ₁.swap s₀.swap (playerActionSwapEquiv f) =
        (shiftStrategy σ₁ s₀ f).swap := by
      rw [shiftStrategy_swap, DuelState.swap_swap]
      congr 1
      ext m
      simp [playerActionSwapEquiv]
    have hja :
        jointActionProb (σ₂ (FiniteHistory.initial s₀)) (σ₁ (FiniteHistory.initial s₀))
          (playerActionSwapEquiv f) =
        jointActionProb (σ₁ (FiniteHistory.initial s₀)) (σ₂ (FiniteHistory.initial s₀)) f :=
      jointActionProb_swap _ _ f
    have htr :
        transitionProb p₂ p₁ s₀.swap (playerActionSwapEquiv f) (duelStateSwapEquiv s₁) =
          transitionProb p₁ p₂ s₀ f s₁ :=
      transitionProb_swap p₁ p₂ s₀ f s₁
    have hih := stepExpectedStagePayoff_swap γ p₁ p₂ n t s₁
      (shiftStrategy σ₁ s₀ f) (shiftStrategy σ₂ s₀ f)
    have hduel : duelStateSwapEquiv s₁ = s₁.swap := rfl
    rw [hduel] at htr ⊢
    rw [hx₂, hx₁, hja, htr, hsh₂, hsh₁, hih]

/-- Total expected payoff $\overline{Q}_n$ is invariant under simultaneous player-swap symmetry
(Section 3.1). -/
theorem expectedPayoff_swap (γ p₁ p₂ : ℝ) (n : Player) (s₀ : DuelState) (σ₁ σ₂ : Strategy) :
    expectedPayoff γ p₂ p₁ n.other s₀.swap σ₂.swap σ₁.swap =
      expectedPayoff γ p₁ p₂ n s₀ σ₁ σ₂ := by
  rw [expectedPayoff_def, expectedPayoff_def]
  congr 1
  ext t
  rw [stepExpectedStagePayoff_swap γ p₁ p₂ n t s₀ σ₁ σ₂]

/-- Normalized expected payoff $(1 - \gamma)\overline{Q}_n$ is invariant under player-swap
symmetry (Section 3.1). -/
theorem normalizedExpectedPayoff_swap (γ p₁ p₂ : ℝ) (n : Player) (s₀ : DuelState)
    (σ₁ σ₂ : Strategy) :
    normalizedExpectedPayoff γ p₂ p₁ n.other s₀.swap σ₂.swap σ₁.swap =
      normalizedExpectedPayoff γ p₁ p₂ n s₀ σ₁ σ₂ := by
  rw [normalizedExpectedPayoff_def, normalizedExpectedPayoff_def, expectedPayoff_swap]

/-- Nash equilibrium in $\Gamma((1,1), \gamma, (p_1, p_2))$ is preserved under simultaneous player
swap $(\sigma_1, \sigma_2) \mapsto (\sigma_2^{\mathrm{swap}}, \sigma_1^{\mathrm{swap}})$ and
$(p_1, p_2) \mapsto (p_2, p_1)$. -/
theorem isDuelNashEquilibrium_swap (γ p₁ p₂ : ℝ) (σ₁ σ₂ : Strategy) :
    IsDuelNashEquilibrium γ p₂ p₁ σ₂.swap σ₁.swap ↔
      IsDuelNashEquilibrium γ p₁ p₂ σ₁ σ₂ := by
  rw [isDuelNashEquilibrium_iff, isDuelNashEquilibrium_iff,
    isAdmissibleStrategy_swap, isAdmissibleStrategy_swap]
  constructor
  · rintro ⟨h₂, h₁, hbr₂, hbr₁⟩
    refine ⟨h₁, h₂, fun σ₁' hσ₁' ↦ ?_, fun σ₂' hσ₂' ↦ ?_⟩
    · have h := hbr₁ σ₁'.swap ((isAdmissibleStrategy_swap σ₁').mpr hσ₁')
      rw [← expectedPayoff_swap γ p₁ p₂ .P1 .s11 σ₁' σ₂,
        ← expectedPayoff_swap γ p₁ p₂ .P1 .s11 σ₁ σ₂,
        Player.other_P1, duelState_swap_s11]
      exact h
    · have h := hbr₂ σ₂'.swap ((isAdmissibleStrategy_swap σ₂').mpr hσ₂')
      rw [← expectedPayoff_swap γ p₁ p₂ .P2 .s11 σ₁ σ₂',
        ← expectedPayoff_swap γ p₁ p₂ .P2 .s11 σ₁ σ₂,
        Player.other_P2, duelState_swap_s11]
      exact h
  · rintro ⟨h₁, h₂, hbr₁, hbr₂⟩
    refine ⟨h₂, h₁, fun σ₂' hσ₂' ↦ ?_, fun σ₁' hσ₁' ↦ ?_⟩
    · have h := hbr₂ σ₂'.swap ((isAdmissibleStrategy_swap σ₂').mpr hσ₂')
      have hs :
          expectedPayoff γ p₁ p₂ .P2 .s11 σ₁ σ₂'.swap =
            expectedPayoff γ p₂ p₁ .P1 .s11 σ₂' σ₁.swap := by
        have he := (expectedPayoff_swap γ p₁ p₂ .P2 .s11 σ₁ σ₂'.swap).symm
        rw [Player.other_P2, duelState_swap_s11, Strategy.swap_swap] at he
        exact he
      have hs0 :
          expectedPayoff γ p₁ p₂ .P2 .s11 σ₁ σ₂ =
            expectedPayoff γ p₂ p₁ .P1 .s11 σ₂.swap σ₁.swap := by
        have he := (expectedPayoff_swap γ p₁ p₂ .P2 .s11 σ₁ σ₂).symm
        rw [Player.other_P2, duelState_swap_s11] at he
        exact he
      linarith
    · have h := hbr₁ σ₁'.swap ((isAdmissibleStrategy_swap σ₁').mpr hσ₁')
      have hs :
          expectedPayoff γ p₁ p₂ .P1 .s11 σ₁'.swap σ₂ =
            expectedPayoff γ p₂ p₁ .P2 .s11 σ₂.swap σ₁' := by
        have he := (expectedPayoff_swap γ p₁ p₂ .P1 .s11 σ₁'.swap σ₂).symm
        rw [Player.other_P1, duelState_swap_s11, Strategy.swap_swap] at he
        exact he
      have hs0 :
          expectedPayoff γ p₁ p₂ .P1 .s11 σ₁ σ₂ =
            expectedPayoff γ p₂ p₁ .P2 .s11 σ₂.swap σ₁.swap := by
        have he := (expectedPayoff_swap γ p₁ p₂ .P1 .s11 σ₁ σ₂).symm
        rw [Player.other_P1, duelState_swap_s11] at he
        exact he
      linarith

/-- Closed-form normalized payoff $v_2^{DC(K)} = (1 - \gamma) V_2^{DC(K)}$ for player $P_2$
(Section 3.4). -/
theorem normalizedExpectedPayoff_earlyShooting_P2_eq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (K : ℕ) :
    normalizedExpectedPayoff γ p₁ p₂ .P2 .s11
        (earlyShootingStrategy K) (earlyShootingStrategy K) =
      earlyShootingNormalizedPayoffP2 γ p₁ p₂ K := by
  rw [← normalizedExpectedPayoff_swap, duelState_swap_s11, Player.other_P2,
    earlyShootingStrategy_swap]
  exact normalizedExpectedPayoff_earlyShooting_P1_eq hγ₀ hγ₁ hp₂₀ hp₂₁ hp₁₀ hp₁₁ K

/-- Closed-form expected total payoff $V_2^{CD(K)} =
\overline{Q}_2((1,1), \sigma^{CD(K)}, \sigma^{CD(K)})$ for $K \ge 1$ (Section 3.5). -/
theorem expectedPayoff_lateShooting_P2_eq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) :
    expectedPayoff γ p₁ p₂ .P2 .s11 (lateShootingStrategy K) (lateShootingStrategy K) =
      lateShootingExpectedPayoffP2 γ p₁ p₂ K := by
  rw [← expectedPayoff_swap, duelState_swap_s11, Player.other_P2, lateShootingStrategy_swap]
  exact expectedPayoff_lateShooting_P1_eq hγ₀ hγ₁ hp₂₀ hp₂₁ hp₁₀ hp₁₁ hK

/-- Closed-form normalized payoff $v_2^{CD(K)} = (1 - \gamma) V_2^{CD(K)}$ for $K \ge 1$
(Section 3.5). -/
theorem normalizedExpectedPayoff_lateShooting_P2_eq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) :
    normalizedExpectedPayoff γ p₁ p₂ .P2 .s11
        (lateShootingStrategy K) (lateShootingStrategy K) =
      lateShootingNormalizedPayoffP2 γ p₁ p₂ K := by
  rw [← normalizedExpectedPayoff_swap, duelState_swap_s11, Player.other_P2,
    lateShootingStrategy_swap]
  exact normalizedExpectedPayoff_lateShooting_P1_eq hγ₀ hγ₁ hp₂₀ hp₂₁ hp₁₀ hp₁₁ hK

/-- Closed-form normalized payoff $v_2^{P(M)} = (1 - \gamma) V_2^{P(M)}$ for player $P_2$
(Section 3.5/3.6). -/
theorem normalizedExpectedPayoff_periodicShooting_P2_eq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (M : ℕ) :
    normalizedExpectedPayoff γ p₁ p₂ .P2 .s11
        (periodicShootingStrategy M) (periodicShootingStrategy M) =
      periodicShootingNormalizedPayoffP2 γ p₁ p₂ M := by
  rw [← normalizedExpectedPayoff_swap, duelState_swap_s11, Player.other_P2,
    periodicShootingStrategy_swap]
  exact normalizedExpectedPayoff_periodicShooting_P1_eq hγ₀ hγ₁ hp₂₀ hp₂₁ hp₁₀ hp₁₁ M

/-! ## Proposition 4.1 on Full $\Sigma$ Among Stationary Profiles -/

/-- **Proposition 4.1 (Full $\Sigma$ Characterization for Stationary Profiles)**: For every
$\gamma \in (0, 1)$ and $p_1, p_2 \in (0, 1)$, a stationary pair $(\sigma_1, \sigma_2)$ is a Nash
equilibrium of $\Gamma((1,1), \gamma)$ in the full history-dependent strategy set $\Sigma$ (which
in particular requires $\sigma_1, \sigma_2 \in \overline{\Sigma}$) if and only if
$(\sigma_1, \sigma_2) = (\sigma^C, \sigma^C)$ or
$(\sigma_1, \sigma_2) = (\sigma^D, \sigma^D)$. -/
theorem isDuelNashEquilibrium_stationary_iff
    {γ p₁ p₂ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 < p₁) (hp₁₁ : p₁ < 1) (hp₂₀ : 0 < p₂) (hp₂₁ : p₂ < 1)
    {σ₁ σ₂ : StationaryStrategy} :
    IsDuelNashEquilibrium γ p₁ p₂ σ₁.toStrategy σ₂.toStrategy ↔
      (σ₁ = cooperatingStationaryStrategy ∧ σ₂ = cooperatingStationaryStrategy) ∨
        (σ₁ = defectingStationaryStrategy ∧ σ₂ = defectingStationaryStrategy) := by
  constructor
  · intro hne
    have hadm := (isDuelNashEquilibrium_iff γ p₁ p₂ σ₁.toStrategy σ₂.toStrategy).mp hne
    have hσ₁ : IsAdmissibleStationaryStrategy σ₁ :=
      (isAdmissibleStrategy_toStrategy_iff _).mp hadm.1
    have hσ₂ : IsAdmissibleStationaryStrategy σ₂ :=
      (isAdmissibleStrategy_toStrategy_iff _).mp hadm.2.1
    exact (isStationaryDuelNashEquilibrium_eq_cooperating_or_defecting_iff
      hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ σ₁ σ₂).mp (hne.toStationary hσ₁ hσ₂)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isDuelNashEquilibrium_cooperating hγ₀.le hγ₁ hp₁₀.le hp₁₁.le hp₂₀.le hp₂₁.le
    · exact isDuelNashEquilibrium_defecting hγ₀.le hγ₁ hp₁₀.le hp₁₁.le hp₂₀.le hp₂₁.le

/-! ## Section 3.5 and Section 4 Notes: Boundary Clarifications and Formula Checks -/

/-- For $K = 0$, the late-shooting strategy $\sigma^{CD(0)}$ shoots at all rounds $t \ge 1$ and
therefore coincides identically with $\sigma^D$ (`defectingStrategy`). -/
theorem lateShootingStrategy_zero : lateShootingStrategy 0 = defectingStrategy := by
  rw [lateShootingStrategy_def, ← scheduleStrategy_const_true]
  ext h
  simp [scheduleStrategy_def, lateShootingSchedule_def]

/-- Boundary witness showing why the closed-form Equation (5) formula
`lateShootingExpectedPayoffP1` in Section 3.5 (`KehagiasDuel2A.tex:518–524`) requires $1 \le K$
and disagrees at $K = 0$, $\gamma = p_1 = p_2 = 1/2$: the closed-form formula gives $6/7$ whereas
the actual payoff under $\sigma^{CD(0)} = \sigma^D$ is $10/7$. -/
theorem lateShootingExpectedPayoffP1_zero_ne_actual :
    lateShootingExpectedPayoffP1 (1 / 2) (1 / 2) (1 / 2) 0 = 6 / 7 ∧
    expectedPayoff (1 / 2) (1 / 2) (1 / 2) .P1 .s11
        (lateShootingStrategy 0) (lateShootingStrategy 0) = 10 / 7 ∧
    lateShootingExpectedPayoffP1 (1 / 2) (1 / 2) (1 / 2) 0 ≠
      expectedPayoff (1 / 2) (1 / 2) (1 / 2) .P1 .s11
        (lateShootingStrategy 0) (lateShootingStrategy 0) := by
  have hform : lateShootingExpectedPayoffP1 (1 / 2) (1 / 2) (1 / 2) 0 = 6 / 7 := by
    rw [lateShootingExpectedPayoffP1_def]
    norm_num
  have hact :
      expectedPayoff (1 / 2) (1 / 2) (1 / 2) .P1 .s11
          (lateShootingStrategy 0) (lateShootingStrategy 0) = 10 / 7 := by
    have hdef := expectedPayoff_defecting_P1_eq
      (γ := (1 / 2 : ℝ)) (p₁ := 1 / 2) (p₂ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [lateShootingStrategy_zero, hdef, defectingExpectedPayoffP1_def]
    norm_num
  exact ⟨hform, hact, by linarith⟩

/-- For $K \le 1$, the grim-late-shooting strategy $\widetilde{\sigma}^{CD(K)}$ shoots at all
rounds $t \ge 1$ and therefore coincides identically with $\sigma^D$ (`defectingStrategy`). -/
theorem grimLateShootingStrategy_of_le_one {K : ℕ} (hK : K ≤ 1) (n : Player) :
    grimLateShootingStrategy n K = defectingStrategy := by
  rw [grimLateShootingStrategy_def, ← grimDefectingStrategy_eq_defectingStrategy n]
  exact grimScheduleStrategy_congr n fun t ht ↦ by
    rw [lateShootingSchedule_def]
    simp [show K ≤ t by omega]

/-- When $K \le 1$ (both $K = 0$ and $K = 1$), $(\widetilde{\sigma}^{CD(K)},
\widetilde{\sigma}^{CD(K)}) = (\sigma^D, \sigma^D)$ **is** a Nash equilibrium for every
$\gamma \in [0, 1)$ and $p_1, p_2 \in [0, 1]$, contradicting the unguarded `K : ℕ` statement of
Proposition 4.4 (`KehagiasDuel2A.tex:868–873`). -/
theorem isDuelNashEquilibrium_grimLateShooting_of_le_one {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    {K : ℕ} (hK : K ≤ 1) :
    IsDuelNashEquilibrium γ p₁ p₂
      (grimLateShootingStrategy .P1 K) (grimLateShootingStrategy .P2 K) := by
  rw [grimLateShootingStrategy_of_le_one hK .P1, grimLateShootingStrategy_of_le_one hK .P2]
  exact isDuelNashEquilibrium_defecting hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁

/-- Explicit boundary disproof of Proposition 4.4 (`KehagiasDuel2A.tex:868–873`) as stated over
`K : ℕ`: at $K = 0$ and $K = 1$, $(\widetilde{\sigma}^{CD(K)}, \widetilde{\sigma}^{CD(K)})$ is a
Nash equilibrium (witnessed explicitly at $(\gamma, p_1, p_2) = (1/2, 1/2, 1/2)$). -/
theorem not_forall_not_isDuelNashEquilibrium_grimLateShooting :
    ¬ (∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ p₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ p₂ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ K : ℕ, ¬ IsDuelNashEquilibrium γ p₁ p₂
          (grimLateShootingStrategy .P1 K) (grimLateShootingStrategy .P2 K)) := by
  intro h
  exact h (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    (1 / 2) ⟨by norm_num, by norm_num⟩ 1
    (isDuelNashEquilibrium_grimLateShooting_of_le_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl)

/-- Even under $K \ge 1$ (`ℕ` excluding $0$), Proposition 4.4 fails at $K = 1$, where
$\widetilde{\sigma}^{CD(1)} = \sigma^D$ is a Nash equilibrium (`KehagiasDuel2A.tex:868–873`). -/
theorem not_forall_pos_not_isDuelNashEquilibrium_grimLateShooting :
    ¬ (∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ p₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ p₂ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ K ≥ 1, ¬ IsDuelNashEquilibrium γ p₁ p₂
          (grimLateShootingStrategy .P1 K) (grimLateShootingStrategy .P2 K)) := by
  intro h
  exact h (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    (1 / 2) ⟨by norm_num, by norm_num⟩ 1 le_rfl
    (isDuelNashEquilibrium_grimLateShooting_of_le_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl)

/-- Even for any fixed $\gamma \in [0, 1)$ and $p_1, p_2 \in [0, 1]$, Proposition 4.4 fails over
`K : ℕ` at $K = 1$ (`KehagiasDuel2A.tex:868–873`). -/
theorem not_forall_not_isDuelNashEquilibrium_grimLateShooting_of_fixed
    {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    ¬ (∀ K : ℕ, ¬ IsDuelNashEquilibrium γ p₁ p₂
      (grimLateShootingStrategy .P1 K) (grimLateShootingStrategy .P2 K)) :=
  fun h ↦ h 1
    (isDuelNashEquilibrium_grimLateShooting_of_le_one hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ le_rfl)

/-- Even for any fixed $\gamma \in [0, 1)$ and $p_1, p_2 \in [0, 1]$, Proposition 4.4 fails over
`K ≥ 1` at $K = 1$ (`KehagiasDuel2A.tex:868–873`). -/
theorem not_forall_pos_not_isDuelNashEquilibrium_grimLateShooting_of_fixed
    {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    ¬ (∀ K ≥ 1, ¬ IsDuelNashEquilibrium γ p₁ p₂
      (grimLateShootingStrategy .P1 K) (grimLateShootingStrategy .P2 K)) :=
  fun h ↦ h 1 le_rfl
    (isDuelNashEquilibrium_grimLateShooting_of_le_one hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ le_rfl)

/-- Formula written for $\delta v_1$ in the proof of Proposition 4.4
(`KehagiasDuel2A.tex:899–905`) using $1 + \gamma V_1^D$ instead of $V_1^D$:
$-\frac{p_2 \gamma^K (1 - \gamma(1 - p_1))}{1 - \gamma(1 - p_2)(1 - p_1)}$. -/
noncomputable def prop4_4_claimedDiff (γ p₁ p₂ : ℝ) (K : ℕ) : ℝ :=
  -(p₂ * γ ^ K * (1 - γ * (1 - p₁))) / (1 - γ * (1 - p₂) * (1 - p₁))

/-- Explicit counterexample showing the claimed $\delta v_1$ formula in the proof of Proposition
4.4 (`KehagiasDuel2A.tex:903–904`) disagrees with the actual normalized payoff difference at
$K = 2$, $\gamma = p_1 = p_2 = 1/2$: claimed $-3/28$ vs. actual $-1/14$. -/
theorem prop4_4_claimedDiff_ne_actual :
    prop4_4_claimedDiff (1 / 2) (1 / 2) (1 / 2) 2 = -(3 / 28) ∧
    (1 - (1 / 2 : ℝ)) * (expectedPayoff (1 / 2) (1 / 2) (1 / 2) .P1 .s11
        (grimLateShootingStrategy .P1 2) (grimLateShootingStrategy .P2 2) -
      expectedPayoff (1 / 2) (1 / 2) (1 / 2) .P1 .s11
        (lateShootingStrategy 1) (grimLateShootingStrategy .P2 2)) = -(1 / 14) ∧
    prop4_4_claimedDiff (1 / 2) (1 / 2) (1 / 2) 2 ≠
      (1 - (1 / 2 : ℝ)) * (expectedPayoff (1 / 2) (1 / 2) (1 / 2) .P1 .s11
          (grimLateShootingStrategy .P1 2) (grimLateShootingStrategy .P2 2) -
        expectedPayoff (1 / 2) (1 / 2) (1 / 2) .P1 .s11
          (lateShootingStrategy 1) (grimLateShootingStrategy .P2 2)) := by
  have hact := normalizedExpectedPayoff_grimLateShooting_sub_deviation_P1
    (γ := (1 / 2 : ℝ)) (p₁ := 1 / 2) (p₂ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (K := 2) (by decide)
  have hval :
      (1 - (1 / 2 : ℝ)) * (expectedPayoff (1 / 2) (1 / 2) (1 / 2) .P1 .s11
          (grimLateShootingStrategy .P1 2) (grimLateShootingStrategy .P2 2) -
        expectedPayoff (1 / 2) (1 / 2) (1 / 2) .P1 .s11
          (lateShootingStrategy 1) (grimLateShootingStrategy .P2 2)) = -(1 / 14) := by
    norm_num at hact ⊢
    exact hact
  have hcl : prop4_4_claimedDiff (1 / 2) (1 / 2) (1 / 2) 2 = -(3 / 28) := by
    norm_num [prop4_4_claimedDiff]
  exact ⟨hcl, hval, by linarith⟩

/-- For every $\gamma, p_1, p_2 \in (0, 1)$ and $K \ge 2$, the proof formula `prop4_4_claimedDiff`
strictly underestimates the actual normalized payoff difference in Proposition 4.4. -/
theorem prop4_4_claimedDiff_ne_actual_forall {γ p₁ p₂ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 < p₁) (hp₁₁ : p₁ < 1) (hp₂₀ : 0 < p₂) (hp₂₁ : p₂ < 1)
    {K : ℕ} (hK : 2 ≤ K) :
    prop4_4_claimedDiff γ p₁ p₂ K ≠
      (1 - γ) * (expectedPayoff γ p₁ p₂ .P1 .s11
          (grimLateShootingStrategy .P1 K) (grimLateShootingStrategy .P2 K) -
        expectedPayoff γ p₁ p₂ .P1 .s11
          (lateShootingStrategy (K - 1)) (grimLateShootingStrategy .P2 K)) := by
  intro heq
  rw [normalizedExpectedPayoff_grimLateShooting_sub_deviation_P1
    hγ₀.le hγ₁ hp₁₀.le hp₁₁.le hp₂₀.le hp₂₁.le hK, prop4_4_claimedDiff] at heq
  have hden : 1 - γ * (1 - p₁) * (1 - p₂) ≠ 0 := by
    simpa using (one_sub_gamma_mul_surv_pos hγ₀.le hγ₁ hp₁₀.le hp₁₁.le hp₂₀.le hp₂₁.le
      zero_le_one le_rfl zero_le_one le_rfl).ne'
  have hden_eq : 1 - γ * (1 - p₂) * (1 - p₁) = 1 - γ * (1 - p₁) * (1 - p₂) := by ring
  rw [hden_eq] at heq
  have hnum : -(p₂ * γ ^ K * (1 - γ * (1 - p₁))) = -(p₁ * p₂ * γ ^ K) :=
    (div_left_inj₀ hden).mp heq
  have hdiff : p₂ * (1 - p₁) * (1 - γ) * γ ^ K = 0 := by linarith
  have hpos : 0 < p₂ * (1 - p₁) * (1 - γ) * γ ^ K := by
    have h1mp₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁₁
    have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ₁
    positivity
  linarith

/-- Formula written for $\overline{Q}_1((1,1), \sigma^D, \widetilde{\sigma}^C)$ and $\delta v_1$
in the proof of Proposition 4.2 (`KehagiasDuel2A.tex:694–707`), containing $\gamma^3$ instead of
$\gamma^2$ due to inserting `1 + γ Q₁(σᴰ, σᴰ)` inside `(1 - p₁)(...)`. -/
noncomputable def prop4_2_claimedDiff (γ p₁ p₂ : ℝ) : ℝ :=
  (γ ^ 3 * p₂ * (1 - p₁)) / (1 - γ * (1 - p₁) * (1 - p₂))

/-- Explicit counterexample showing the claimed $\delta v_1$ formula in the proof of Proposition 4.2
(`KehagiasDuel2A.tex:706–707`) disagrees with the actual normalized payoff difference at
$\gamma = p_1 = p_2 = 1/2$ (claimed $1/28$ vs. actual $1/14$), and for all
$\gamma, p_1, p_2 \in (0, 1)$. -/
theorem prop4_2_claimedDiff_ne_actual :
    prop4_2_claimedDiff (1 / 2) (1 / 2) (1 / 2) = 1 / 28 ∧
    (1 - (1 / 2 : ℝ)) * (expectedPayoff (1 / 2) (1 / 2) (1 / 2) .P1 .s11
        (grimCooperatingStrategy .P1) (grimCooperatingStrategy .P2) -
      expectedPayoff (1 / 2) (1 / 2) (1 / 2) .P1 .s11
        defectingStrategy (grimCooperatingStrategy .P2)) = 1 / 14 ∧
    ∀ {γ p₁ p₂ : ℝ}, 0 < γ → γ < 1 → 0 < p₁ → p₁ < 1 → 0 < p₂ → p₂ < 1 →
      prop4_2_claimedDiff γ p₁ p₂ ≠
        (1 - γ) * (expectedPayoff γ p₁ p₂ .P1 .s11
            (grimCooperatingStrategy .P1) (grimCooperatingStrategy .P2) -
          expectedPayoff γ p₁ p₂ .P1 .s11
            defectingStrategy (grimCooperatingStrategy .P2)) := by
  have h12 := normalizedExpectedPayoff_grimCooperating_sub_defecting_P1
    (γ := (1 / 2 : ℝ)) (p₁ := 1 / 2) (p₂ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12_eq :
      (1 - (1 / 2 : ℝ)) * (expectedPayoff (1 / 2) (1 / 2) (1 / 2) .P1 .s11
          (grimCooperatingStrategy .P1) (grimCooperatingStrategy .P2) -
        expectedPayoff (1 / 2) (1 / 2) (1 / 2) .P1 .s11
          defectingStrategy (grimCooperatingStrategy .P2)) = 1 / 14 := by
    norm_num at h12 ⊢
    exact h12
  refine ⟨by norm_num [prop4_2_claimedDiff], h12_eq, ?_⟩
  intro γ p₁ p₂ hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ heq
  rw [normalizedExpectedPayoff_grimCooperating_sub_defecting_P1
    hγ₀.le hγ₁ hp₁₀.le hp₁₁.le hp₂₀.le hp₂₁.le, prop4_2_claimedDiff] at heq
  have hden : 1 - γ * (1 - p₁) * (1 - p₂) ≠ 0 := by
    simpa using (one_sub_gamma_mul_surv_pos hγ₀.le hγ₁ hp₁₀.le hp₁₁.le hp₂₀.le hp₂₁.le
      zero_le_one le_rfl zero_le_one le_rfl).ne'
  have hnum : γ ^ 3 * p₂ * (1 - p₁) = γ ^ 2 * p₂ * (1 - p₁) :=
    (div_left_inj₀ hden).mp heq
  have hlt : γ ^ 3 * p₂ * (1 - p₁) < γ ^ 2 * p₂ * (1 - p₁) := by
    have h1mp : 0 < 1 - p₁ := sub_pos.mpr hp₁₁
    have hg : γ ^ 3 < γ ^ 2 := by
      have hpos : 0 < γ ^ 2 := sq_pos_of_pos hγ₀
      nlinarith
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hg hp₂₀) h1mp
  linarith

/-- Actual expected payoff when $P_1$ deviates at $K+1 = 2$ (using $\sigma^D$) against
$\widetilde{\sigma}^{DC(1)}$ (`KehagiasDuel2A.tex:748–788`), showing the omitted survival factor
$(1 - p_1)(1 - p_2)$ and extra $\gamma$ factor in the Case I formula of Proposition 4.3. -/
theorem expectedPayoff_defecting_grimEarlyShooting_one_P1 {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    expectedPayoff γ p₁ p₂ .P1 .s11 defectingStrategy (grimEarlyShootingStrategy .P2 1) =
      1 + γ * (p₁ * (1 - p₂) * (1 / (1 - γ)) +
        (1 - p₁) * (1 - p₂) *
          expectedPayoff γ p₁ p₂ .P1 .s11 defectingStrategy (grimCooperatingStrategy .P2)) := by
  have h₂ := isAdmissibleStrategy_grimEarlyShooting .P2 1
  rw [expectedPayoff_s11_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1 isAdmissibleStrategy_defecting h₂]
  have hinit1 : defectingStrategy (FiniteHistory.initial .s11) = 1 := rfl
  have hinit2 : grimEarlyShootingStrategy .P2 1 (FiniteHistory.initial .s11) = 1 := by
    simp [grimEarlyShootingStrategy_def, earlyShootingSchedule_def]
  simp only [hinit1, hinit2, stagePayoff_s10_P1, stagePayoff_s01_P1, mul_zero, add_zero,
    shift_defectingStrategy]
  have hsh :
      shiftStrategy (grimEarlyShootingStrategy .P2 1) .s11 jointActionTT =
        grimCooperatingStrategy .P2 := by
    rw [grimEarlyShootingStrategy_def,
      shift_grimScheduleStrategy_of_eq .P2 (earlyShootingSchedule 1) .s11 jointActionTT
        (by simp [earlyShootingSchedule_def])]
    rw [grimCooperatingStrategy_def]
    exact grimScheduleStrategy_congr .P2 fun t ht ↦ by
      simp only [earlyShootingSchedule_def, decide_eq_false_iff_not, not_le]
      omega
  rw [sum_jointAction]
  simp only [jointActionProb_def, actionProb_def, transitionProb_def,
    jointActionFF_app, jointActionTT_app, jointActionTF_P1, jointActionTF_P2,
    jointActionFT_P1, jointActionFT_P2, Bool.false_eq_true, ↓reduceIte, hsh]
  ring

/-- Counterexample to the Case I difference formula in the proof of Proposition 4.3
(`KehagiasDuel2A.tex:786–787`) at $K = 1$, $\gamma = p_1 = p_2 = 1/2$: actual normalized
difference is $1/112$, whereas the proof's line-786 formula evaluates to $1/14$ (omitting the
round-$1$ survival factor $\gamma(1-p_1)(1-p_2) = 1/8$). -/
theorem prop4_3_caseI_claimed_ne_actual :
    (1 - (1 / 2 : ℝ)) * (expectedPayoff (1 / 2) (1 / 2) (1 / 2) .P1 .s11
        (grimEarlyShootingStrategy .P1 1) (grimEarlyShootingStrategy .P2 1) -
      expectedPayoff (1 / 2) (1 / 2) (1 / 2) .P1 .s11
        defectingStrategy (grimEarlyShootingStrategy .P2 1)) = 1 / 112 ∧
    ((1 / 2 : ℝ) * (1 - 1 / 2) * (1 / 2) ^ 2) /
      (1 - (1 / 2 : ℝ) * (1 - 1 / 2) * (1 - 1 / 2)) = 1 / 14 := by
  have hself :
      expectedPayoff (1 / 2 : ℝ) (1 / 2) (1 / 2) .P1 .s11
        (grimEarlyShootingStrategy .P1 1) (grimEarlyShootingStrategy .P2 1) =
      earlyShootingExpectedPayoffP1 (1 / 2) (1 / 2) (1 / 2) 1 := by
    rw [grimEarlyShootingStrategy_def, grimEarlyShootingStrategy_def,
      expectedPayoff_grimScheduleStrategy_self]
    exact expectedPayoff_earlyShooting_P1_eq (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1
  have hdev := expectedPayoff_defecting_grimEarlyShooting_one_P1
    (γ := (1 / 2 : ℝ)) (p₁ := 1 / 2) (p₂ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcoop := expectedPayoff_defecting_grimCooperating_P1
    (γ := (1 / 2 : ℝ)) (p₁ := 1 / 2) (p₂ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hcoop] at hdev
  rw [hself, hdev, earlyShootingExpectedPayoffP1_def]
  constructor <;> norm_num

/-- Actual expected payoff when $P_1$ deviates at $K = 1, L = 1$ (using `lateShootingStrategy 2`)
against $\widetilde{\sigma}^{DC(1)}$ (`KehagiasDuel2A.tex:798–823`):
$\overline{Q}_1((1,1), \sigma^{CD(2)}, \widetilde{\sigma}^{DC(1)}) = 1 + \gamma(1 - p_2)V_1^D$,
showing that the Case II proof wrongly assigns a $p_1$ hit probability when $P_1$ does not shoot
and wrongly writes $1 + \gamma V_1^D$ instead of $V_1^D$. -/
theorem expectedPayoff_lateShooting_two_grimEarlyShooting_one {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    expectedPayoff γ p₁ p₂ .P1 .s11
        (lateShootingStrategy 2) (grimEarlyShootingStrategy .P2 1) =
      1 + γ * (1 - p₂) * defectingExpectedPayoffP1 γ p₁ p₂ := by
  have h₁ := isAdmissibleStrategy_lateShooting 2
  have h₂ := isAdmissibleStrategy_grimEarlyShooting .P2 1
  rw [expectedPayoff_s11_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1 h₁ h₂]
  have hinit1 : lateShootingStrategy 2 (FiniteHistory.initial .s11) = 0 := by
    simp [lateShootingStrategy_def, lateShootingSchedule_def]
  have hinit2 : grimEarlyShootingStrategy .P2 1 (FiniteHistory.initial .s11) = 1 := by
    simp [grimEarlyShootingStrategy_def, earlyShootingSchedule_def]
  simp only [hinit1, hinit2, stagePayoff_s10_P1, stagePayoff_s01_P1, mul_zero, add_zero]
  have hsh1 :
      shiftStrategy (lateShootingStrategy 2) .s11 jointActionFT = defectingStrategy := by
    rw [shift_lateShootingStrategy, lateShootingStrategy_one]
  have hsh2 :
      shiftStrategy (grimEarlyShootingStrategy .P2 1) .s11 jointActionFT = defectingStrategy := by
    rw [grimEarlyShootingStrategy_def]
    exact shift_grimScheduleStrategy_of_ne .P2 (earlyShootingSchedule 1) .s11 jointActionFT
      (by simp [earlyShootingSchedule_def])
  rw [sum_jointAction]
  simp only [jointActionProb_def, actionProb_def, transitionProb_def,
    jointActionFF_app, jointActionTT_app, jointActionTF_P1, jointActionTF_P2,
    jointActionFT_P1, jointActionFT_P2, Bool.false_eq_true, ↓reduceIte, hsh1, hsh2,
    expectedPayoff_defecting_P1_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁]
  ring

/-- Counterexample to the Case II payoff formula and $\delta v_1(1)$ limit in the proof of
Proposition 4.3 (`KehagiasDuel2A.tex:811–847`) at $K = 1, L = 1, \gamma = p_1 = p_2 = 1/2$:
- Actual deviation payoff is $19/14$, whereas the proof's line-819–822 formula gives $41/28$.
- Actual limit $\lim_{\gamma \to 1^-} \delta v_1(\gamma)$ is $1/3$, whereas the proof's line-845
  formula $\frac{(1-p_1)(1-p_2)p_2}{p_1 + (1-p_1)p_2}$ gives $1/6$ (an extra factor $1 - p_1$). -/
theorem prop4_3_caseII_claimed_ne_actual :
    expectedPayoff (1 / 2) (1 / 2) (1 / 2) .P1 .s11
        (lateShootingStrategy 2) (grimEarlyShootingStrategy .P2 1) = 19 / 14 ∧
    (1 + (1 / 2 : ℝ) * (1 / 2) * (1 - 1 / 2) * (1 / (1 - 1 / 2)) +
      (1 / 2) * (1 - 1 / 2) * (1 - 1 / 2) *
        (1 + (1 / 2) * defectingExpectedPayoffP1 (1 / 2) (1 / 2) (1 / 2))) = 41 / 28 ∧
    ((1 - (1 / 2 : ℝ)) * (1 - 1 / 2) * (1 / 2)) / ((1 / 2) + (1 - 1 / 2) * (1 / 2)) = 1 / 6 := by
  have hact := expectedPayoff_lateShooting_two_grimEarlyShooting_one
    (γ := (1 / 2 : ℝ)) (p₁ := 1 / 2) (p₂ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hact, defectingExpectedPayoffP1_def]
  refine ⟨by norm_num, by norm_num [defectingExpectedPayoffP1_def], by norm_num⟩

/-- Exact $\gamma \to 1^-$ limit of the actual normalized payoff difference $\delta v_1(\gamma)$ at
$K = 1, L = 1, p_1 = p_2 = 1/2$: $\frac{1}{3}$ (disagreeing with $\frac{1}{6}$ at
`KehagiasDuel2A.tex:845`). -/
theorem prop4_3_caseII_limit_ne_actual :
    Filter.Tendsto
      (fun γ : ℝ ↦ (1 - γ) * (earlyShootingExpectedPayoffP1 γ (1 / 2) (1 / 2) 1 -
        (1 + γ * (1 - 1 / 2) * defectingExpectedPayoffP1 γ (1 / 2) (1 / 2))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / 3)) := by
  have heq :
      ∀ᶠ γ : ℝ in nhdsWithin 1 (Set.Iio 1),
        (1 - γ) * (earlyShootingExpectedPayoffP1 γ (1 / 2) (1 / 2) 1 -
          (1 + γ * (1 - 1 / 2) * defectingExpectedPayoffP1 γ (1 / 2) (1 / 2))) =
        γ ^ 2 / (4 - γ) := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hγ1 : γ < 1 := hγ
    have hd1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.ne'
    have hd3 : 4 - γ ≠ 0 := by linarith
    have hdenom : 1 - γ * (1 - (1 / 2 : ℝ)) * (1 - 1 / 2) = (4 - γ) / 4 := by ring
    rw [earlyShootingExpectedPayoffP1_def, defectingExpectedPayoffP1_def, hdenom]
    field_simp [hd1, hd3]
    ring
  refine Filter.Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hcont : ContinuousAt (fun γ : ℝ ↦ γ ^ 2 / (4 - γ)) 1 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hlim : Filter.Tendsto (fun γ : ℝ ↦ γ ^ 2 / (4 - γ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / 3)) := by
    convert hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)) using 2
    norm_num
  exact hlim

/-- At $M = 0$, the center accuracy parameter in Proposition 4.5 is $p_0 = 0$
(`KehagiasDuel2A.tex:916`). -/
theorem periodicCenterProb_zero : periodicCenterProb 0 = 0 := by
  simp [periodicCenterProb_def]

/-- Consequently, for every $\delta > 0$, the open cube $I_0$ around $(\gamma_0, p_0, p_0) =
(9/10, 0, 0)$ contains points with negative $p_1, p_2$ outside $(0, 1)^3$; Proposition 4.5's
inequality $\frac{9}{10} + \frac{e^{-M}}{10} < 1$ (`KehagiasDuel2A.tex:1111`) requires $M \ge 1$.
-/
theorem not_subset_unitCube_periodicParamNeighborhood_zero {δ : ℝ} (hδ : 0 < δ) :
    ¬ (periodicParamNeighborhood 0 δ ⊆ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
  intro hsub
  have hmem :
      (periodicCenterGamma, -(min (δ / 2) (1 / 2)), -(min (δ / 2) (1 / 2))) ∈
        periodicParamNeighborhood 0 δ := by
    have hm_pos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
    have hm_lt : min (δ / 2) (1 / 2) < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [periodicCenterProb_zero]
      exact ⟨by linarith, by linarith⟩
    · rw [periodicCenterProb_zero]
      exact ⟨by linarith, by linarith⟩
  have hbad := hsub hmem
  have hm_pos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
  linarith [hbad.2.1.1]

/-- At $M = 0$, the grim-periodic-shooting strategy $\widetilde{\sigma}^{P(0)}$ coincides
identically with $\sigma^D$ (`defectingStrategy`) and is a Nash equilibrium for all
$\gamma \in [0, 1)$ and $p_1, p_2 \in [0, 1]$. -/
theorem grimPeriodicShootingStrategy_zero (n : Player) :
    grimPeriodicShootingStrategy n 0 = defectingStrategy := by
  rw [grimPeriodicShootingStrategy_def, ← grimDefectingStrategy_eq_defectingStrategy n]
  exact grimScheduleStrategy_congr n fun t _ ↦ by
    simp [periodicOffsetSchedule_def]

/-- Nash equilibrium at $M = 0$: $(\widetilde{\sigma}^{P(0)}, \widetilde{\sigma}^{P(0)}) =
(\sigma^D, \sigma^D)$ is a Nash equilibrium of $\Gamma((1,1), \gamma, \mathbf{p})$ on all of
$[0, 1) \times [0, 1]^2$ (and in particular on $I_0 \cap (0, 1)^3$). -/
theorem isDuelNashEquilibrium_grimPeriodicShooting_zero {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    IsDuelNashEquilibrium γ p₁ p₂
      (grimPeriodicShootingStrategy .P1 0) (grimPeriodicShootingStrategy .P2 0) := by
  rw [grimPeriodicShootingStrategy_zero .P1, grimPeriodicShootingStrategy_zero .P2]
  exact isDuelNashEquilibrium_defecting hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁

/-- Unified **Proposition 4.5** for all $M \in \mathbb{N}$ on valid game parameters
$I_M \cap (0, 1)^3$: for every $M \in \mathbb{N}$, there exists $\delta_M > 0$ such that
$I_M \cap (0, 1)^3$ is nonempty and $(\widetilde{\sigma}^{P(M)}, \widetilde{\sigma}^{P(M)})$ is
a Nash equilibrium of $\Gamma((1,1), \gamma, \mathbf{p})$ for every
$(\gamma, p_1, p_2) \in I_M \cap (0, 1)^3$. -/
theorem exists_delta_isDuelNashEquilibrium_grimPeriodicShooting_valid (M : ℕ) :
    ∃ δ > 0,
      (periodicParamNeighborhood M δ ∩
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)).Nonempty ∧
      ∀ γ p₁ p₂ : ℝ,
        (γ, p₁, p₂) ∈ periodicParamNeighborhood M δ ∩
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) →
        IsDuelNashEquilibrium γ p₁ p₂
          (grimPeriodicShootingStrategy .P1 M) (grimPeriodicShootingStrategy .P2 M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨1 / 20, by norm_num, ⟨(periodicCenterGamma, 1 / 40, 1 / 40), ?_, ?_⟩, ?_⟩
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        simp [periodicCenterGamma_def, periodicCenterProb_zero] <;> norm_num
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        simp [periodicCenterGamma_def] <;> norm_num
    · rintro γ p₁ p₂ ⟨_, hγ, hp₁, hp₂⟩
      exact isDuelNashEquilibrium_grimPeriodicShooting_zero
        hγ.1.le hγ.2 hp₁.1.le hp₁.2.le hp₂.1.le hp₂.2.le
  · obtain ⟨δ, hδ, hprop⟩ := exists_delta_isDuelNashEquilibrium_grimPeriodicShooting hM
    have hmem :
        (periodicCenterGamma, periodicCenterProb M, periodicCenterProb M) ∈
          periodicParamNeighborhood M δ :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hres := hprop periodicCenterGamma (periodicCenterProb M) (periodicCenterProb M) hmem
    refine ⟨δ, hδ,
      ⟨(periodicCenterGamma, periodicCenterProb M, periodicCenterProb M), hmem,
        ⟨⟨hres.1, hres.2.1⟩, ⟨hres.2.2.1, hres.2.2.2.1⟩, ⟨hres.2.2.2.2.1, hres.2.2.2.2.2.1⟩⟩⟩, ?_⟩
    rintro γ p₁ p₂ ⟨hm, _⟩
    exact (hprop γ p₁ p₂ hm).2.2.2.2.2.2

/-! ## Intended-Domain Joint Non-Vacuity and Separation Witnesses -/

/-- Joint-hypothesis non-vacuity and separation witness on asymmetric interior parameters
$(\gamma, p_1, p_2) = (1/2, 1/3, 2/3) \in (0, 1)^3$. -/
theorem nonvacuity_asymmetric_equilibria_and_separation :
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧
      0 < (1 / 3 : ℝ) ∧ (1 / 3 : ℝ) < 1 ∧ 0 < (2 / 3 : ℝ) ∧ (2 / 3 : ℝ) < 1) ∧
    IsDuelNashEquilibrium (1 / 2) (1 / 3) (2 / 3) cooperatingStrategy cooperatingStrategy ∧
    IsDuelNashEquilibrium (1 / 2) (1 / 3) (2 / 3) defectingStrategy defectingStrategy ∧
    IsDuelNashEquilibrium (1 / 2) (1 / 3) (2 / 3)
      (grimCooperatingStrategy .P1) (grimCooperatingStrategy .P2) ∧
    IsDuelNashEquilibrium (1 / 2) (1 / 3) (2 / 3)
      (grimEarlyShootingStrategy .P1 2) (grimEarlyShootingStrategy .P2 2) ∧
    ¬ IsDuelNashEquilibrium (1 / 2) (1 / 3) (2 / 3)
      (grimLateShootingStrategy .P1 2) (grimLateShootingStrategy .P2 2) ∧
    expectedPayoff (1 / 2) (1 / 3) (2 / 3) .P1 .s11 defectingStrategy defectingStrategy <
      expectedPayoff (1 / 2) (1 / 3) (2 / 3) .P1 .s11 cooperatingStrategy cooperatingStrategy ∧
    expectedPayoff (1 / 2) (1 / 3) (2 / 3) .P2 .s11 defectingStrategy defectingStrategy <
      expectedPayoff (1 / 2) (1 / 3) (2 / 3) .P2 .s11 cooperatingStrategy cooperatingStrategy ∧
    cooperatingStrategy ≠ defectingStrategy ∧
    earlyShootingStrategy 2 ≠ cooperatingStrategy ∧
    earlyShootingStrategy 2 ≠ defectingStrategy := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    isDuelNashEquilibrium_cooperating (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    isDuelNashEquilibrium_defecting (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    isDuelNashEquilibrium_grimCooperating (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    isDuelNashEquilibrium_grimEarlyShooting (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2,
    not_isDuelNashEquilibrium_grimLateShooting (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (K := 2) le_rfl,
    expectedPayoff_defecting_lt_cooperating (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) .P1,
    expectedPayoff_defecting_lt_cooperating (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) .P2,
    ?_, ?_, ?_⟩
  · intro h
    have hval := congrFun h (FiniteHistory.initial .s11)
    have hc : cooperatingStrategy (FiniteHistory.initial .s11) = 0 := rfl
    have hd : defectingStrategy (FiniteHistory.initial .s11) = 1 := rfl
    linarith
  · intro h
    have hval := congrFun h (FiniteHistory.initial .s11)
    have hc : cooperatingStrategy (FiniteHistory.initial .s11) = 0 := rfl
    have he : earlyShootingStrategy 2 (FiniteHistory.initial .s11) = 1 := by
      simp [earlyShootingStrategy_def, earlyShootingSchedule_def]
    linarith
  · intro h
    let h2 : FiniteHistory :=
      { s₀ := .s11
        steps := [(fun _ ↦ true, .s11), (fun _ ↦ true, .s11)] }
    have hval := congrFun h h2
    have hcur : h2.currentState = .s11 := rfl
    have hround : h2.round = 2 := rfl
    have hd : defectingStrategy h2 = 1 := by
      rw [defectingStrategy_def, stationaryHistStrategy_def, StationaryStrategy.toStrategy_def]
      dsimp only
      rw [hcur, stationaryStrategy_def]
      simp
    have he : earlyShootingStrategy 2 h2 = 0 := by
      rw [earlyShootingStrategy_def, scheduleStrategy_def, earlyShootingSchedule_def,
        hcur, hround]
      simp
    linarith

/-- Joint boundary non-vacuity and separation witness for Proposition 4.4 at
$(\gamma, p_1, p_2) = (1/2, 1/3, 2/3) \in (0, 1)^3$: $K = 0$ and $K = 1$ yield Nash equilibria
while $K = 2$ does not, and $\widetilde{\sigma}^{CD(1)} \neq \widetilde{\sigma}^{CD(2)}$. -/
theorem nonvacuity_prop4_4_boundary_separation :
    IsDuelNashEquilibrium (1 / 2) (1 / 3) (2 / 3)
      (grimLateShootingStrategy .P1 0) (grimLateShootingStrategy .P2 0) ∧
    IsDuelNashEquilibrium (1 / 2) (1 / 3) (2 / 3)
      (grimLateShootingStrategy .P1 1) (grimLateShootingStrategy .P2 1) ∧
    ¬ IsDuelNashEquilibrium (1 / 2) (1 / 3) (2 / 3)
      (grimLateShootingStrategy .P1 2) (grimLateShootingStrategy .P2 2) ∧
    grimLateShootingStrategy .P1 1 ≠ grimLateShootingStrategy .P1 2 := by
  refine ⟨isDuelNashEquilibrium_grimLateShooting_of_le_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (K := 0) (by decide),
    isDuelNashEquilibrium_grimLateShooting_of_le_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (K := 1) le_rfl,
    not_isDuelNashEquilibrium_grimLateShooting (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (K := 2) le_rfl,
    ?_⟩
  intro h
  have hval := congrFun h (FiniteHistory.initial .s11)
  have h1 : grimLateShootingStrategy .P1 1 (FiniteHistory.initial .s11) = 1 := by
    simp [grimLateShootingStrategy_def, lateShootingSchedule_def]
  have h2 : grimLateShootingStrategy .P1 2 (FiniteHistory.initial .s11) = 0 := by
    simp [grimLateShootingStrategy_def, lateShootingSchedule_def]
  linarith

/-- Joint-hypothesis non-vacuity for Proposition 4.5 at $M = 1$: the open cube neighborhood $I_1$
is nonempty, contains $(\gamma_1, p_1, p_1) = (9/10, (1 - e^{-1})/10, (1 - e^{-1})/10) \in
(0, 1)^3$, and every point in $I_1$ yields a genuine Nash equilibrium for
$(\widetilde{\sigma}^{P(1)}, \widetilde{\sigma}^{P(1)})$. -/
theorem nonvacuity_periodic_equilibrium_M1 :
    ∃ δ > 0,
      (periodicCenterGamma, periodicCenterProb 1, periodicCenterProb 1) ∈
        periodicParamNeighborhood 1 δ ∧
      0 < periodicCenterGamma ∧ periodicCenterGamma < 1 ∧
      0 < periodicCenterProb 1 ∧ periodicCenterProb 1 < 1 ∧
      IsDuelNashEquilibrium periodicCenterGamma (periodicCenterProb 1) (periodicCenterProb 1)
        (grimPeriodicShootingStrategy .P1 1) (grimPeriodicShootingStrategy .P2 1) := by
  obtain ⟨δ, hδ, hprop⟩ := exists_delta_isDuelNashEquilibrium_grimPeriodicShooting (M := 1) le_rfl
  have hmem :
      (periodicCenterGamma, periodicCenterProb 1, periodicCenterProb 1) ∈
        periodicParamNeighborhood 1 δ :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hres := hprop periodicCenterGamma (periodicCenterProb 1) (periodicCenterProb 1) hmem
  exact ⟨δ, hδ, hmem, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.2.2⟩

end Papers.arxiv_2304_05024
