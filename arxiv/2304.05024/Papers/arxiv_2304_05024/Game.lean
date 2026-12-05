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

public import Papers.arxiv_2304_05024.Defs

/-!
# Expected Payoffs, Bellman Unfolding, and Nash Equilibrium of the Static Duel (Section 2)

This module formalizes the expected total payoff $\overline{Q}_n(s(0), \sigma_1, \sigma_2)$,
normalized expected payoff $(1 - \gamma)\overline{Q}_n(s(0), \sigma_1, \sigma_2)$, one-step Bellman
unfolding, dynamic programming superharmonic upper-bound principles, and the Nash equilibrium
predicates of Section 2 ("The Game") of Athanasios Kehagias, *On the Nash Equilibria of a Simple
Discounted Duel* (`arXiv:2304.05024v1`), specialized from `GameTheory.IsNashEquilibriumOn`.
-/

@[expose] public section

namespace Papers.arxiv_2304_05024

open Finset GameTheory

/-- Expected stage payoff $\mathbb{E}[q_n(s(t)) \mid s(0) = s_0, \sigma_1, \sigma_2]$ at round $t$
defined recursively over finite-history transitions. -/
noncomputable def stepExpectedStagePayoff (γ p₁ p₂ : ℝ) (n : Player) :
    ℕ → DuelState → Strategy → Strategy → ℝ
  | 0, s₀, _, _ => stagePayoff γ n s₀
  | t + 1, s₀, σ₁, σ₂ =>
    let x₁ := σ₁ (FiniteHistory.initial s₀)
    let x₂ := σ₂ (FiniteHistory.initial s₀)
    ∑ f : Player → Bool, ∑ s₁ : DuelState,
      jointActionProb x₁ x₂ f * transitionProb p₁ p₂ s₀ f s₁ *
        stepExpectedStagePayoff γ p₁ p₂ n t s₁ (shiftStrategy σ₁ s₀ f) (shiftStrategy σ₂ s₀ f)

@[simp]
theorem stepExpectedStagePayoff_zero (γ p₁ p₂ : ℝ) (n : Player) (s₀ : DuelState)
    (σ₁ σ₂ : Strategy) :
    stepExpectedStagePayoff γ p₁ p₂ n 0 s₀ σ₁ σ₂ = stagePayoff γ n s₀ := rfl

/-- Once the game is in any state $s_0 \neq (1,1)$, it moves deterministically to $(\tau,\tau)$ at
the next round and stays at $(\tau,\tau)$ with zero stage payoff for all subsequent rounds. -/
theorem stepExpectedStagePayoff_of_ne_s11 (γ p₁ p₂ : ℝ) (n : Player) :
    ∀ t : ℕ, ∀ {s₀ : DuelState}, s₀ ≠ .s11 → ∀ σ₁ σ₂ : Strategy,
      stepExpectedStagePayoff γ p₁ p₂ n (t + 1) s₀ σ₁ σ₂ = 0
  | 0, s₀, hs₀, σ₁, σ₂ => by
    dsimp [stepExpectedStagePayoff]
    have hinner : ∀ f : Player → Bool,
        ∑ s₁ : DuelState,
          jointActionProb (σ₁ (FiniteHistory.initial s₀)) (σ₂ (FiniteHistory.initial s₀)) f *
            transitionProb p₁ p₂ s₀ f s₁ * stagePayoff γ n s₁ = 0 := by
      intro f
      refine sum_eq_zero fun s₁ _ ↦ ?_
      rw [transitionProb_of_ne_s11 hs₀]
      split_ifs with htau
      · subst htau; simp
      · ring
    exact sum_eq_zero fun f _ ↦ hinner f
  | t + 1, s₀, hs₀, σ₁, σ₂ => by
    change (∑ f : Player → Bool, ∑ s₁ : DuelState,
      jointActionProb (σ₁ (FiniteHistory.initial s₀)) (σ₂ (FiniteHistory.initial s₀)) f *
        transitionProb p₁ p₂ s₀ f s₁ *
          stepExpectedStagePayoff γ p₁ p₂ n (t + 1) s₁
            (shiftStrategy σ₁ s₀ f) (shiftStrategy σ₂ s₀ f)) = 0
    refine sum_eq_zero fun f _ ↦ sum_eq_zero fun s₁ _ ↦ ?_
    rw [transitionProb_of_ne_s11 hs₀]
    split_ifs with htau
    · subst htau
      have hrec := stepExpectedStagePayoff_of_ne_s11 γ p₁ p₂ n t (s₀ := .sTau) (by decide)
        (shiftStrategy σ₁ s₀ f) (shiftStrategy σ₂ s₀ f)
      rw [hrec, mul_zero]
    · ring

/-- At state $(1,1)$, the one-step recursion for `stepExpectedStagePayoff` reduces at $t = 0$ to
the immediate transition rewards at $(1,0)$, $(0,1)$, and $(1,1)$, and for $t \ge 1$ to the
continuation along $s_1 = (1,1)$. -/
theorem stepExpectedStagePayoff_succ_s11 (γ p₁ p₂ : ℝ) (n : Player) (t : ℕ)
    (σ₁ σ₂ : Strategy) :
    stepExpectedStagePayoff γ p₁ p₂ n (t + 1) .s11 σ₁ σ₂ =
      let x₁ := σ₁ (FiniteHistory.initial .s11)
      let x₂ := σ₂ (FiniteHistory.initial .s11)
      ∑ f : Player → Bool,
        jointActionProb x₁ x₂ f *
          ((if t = 0 then
              transitionProb p₁ p₂ .s11 f .s10 * stagePayoff γ n .s10 +
                transitionProb p₁ p₂ .s11 f .s01 * stagePayoff γ n .s01
            else 0) +
            transitionProb p₁ p₂ .s11 f .s11 *
              stepExpectedStagePayoff γ p₁ p₂ n t .s11
                (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f)) := by
  have huniv : (univ : Finset DuelState) = {.s11, .s10, .s01, .s00, .sTau} := rfl
  rcases t with _ | t
  · change (∑ f : Player → Bool, ∑ s₁ : DuelState,
        jointActionProb (σ₁ (FiniteHistory.initial .s11)) (σ₂ (FiniteHistory.initial .s11)) f *
          transitionProb p₁ p₂ .s11 f s₁ * stagePayoff γ n s₁) = _
    refine sum_congr rfl fun f _ ↦ ?_
    rw [huniv]
    simp only [mem_insert, mem_singleton, reduceCtorEq, or_self, not_false_eq_true, sum_insert,
      sum_singleton, stagePayoff_s00, stagePayoff_sTau, mul_zero, add_zero, ↓reduceIte,
      stepExpectedStagePayoff_zero]
    ring
  · change (∑ f : Player → Bool, ∑ s₁ : DuelState,
        jointActionProb (σ₁ (FiniteHistory.initial .s11)) (σ₂ (FiniteHistory.initial .s11)) f *
          transitionProb p₁ p₂ .s11 f s₁ *
            stepExpectedStagePayoff γ p₁ p₂ n (t + 1) s₁
              (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f)) = _
    refine sum_congr rfl fun f _ ↦ ?_
    rw [huniv]
    simp only [mem_insert, mem_singleton, reduceCtorEq, or_self, not_false_eq_true, sum_insert,
      sum_singleton, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
    have h10 := stepExpectedStagePayoff_of_ne_s11 γ p₁ p₂ n t (s₀ := .s10) (by decide)
      (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f)
    have h01 := stepExpectedStagePayoff_of_ne_s11 γ p₁ p₂ n t (s₀ := .s01) (by decide)
      (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f)
    have h00 := stepExpectedStagePayoff_of_ne_s11 γ p₁ p₂ n t (s₀ := .s00) (by decide)
      (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f)
    have hTau := stepExpectedStagePayoff_of_ne_s11 γ p₁ p₂ n t (s₀ := .sTau) (by decide)
      (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f)
    rw [h10, h01, h00, hTau]
    ring

/-- Nonnegativity of the round-$t$ expected stage payoff under admissible strategies. -/
theorem stepExpectedStagePayoff_nonneg {γ p₁ p₂ : ℝ} (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (n : Player) :
    ∀ t : ℕ, ∀ s₀ : DuelState, ∀ {σ₁ σ₂ : Strategy},
      IsAdmissibleStrategy σ₁ → IsAdmissibleStrategy σ₂ →
      0 ≤ stepExpectedStagePayoff γ p₁ p₂ n t s₀ σ₁ σ₂
  | 0, s₀, _, _, _, _ => stagePayoff_nonneg hγ₁ n s₀
  | t + 1, s₀, σ₁, σ₂, hσ₁, hσ₂ => by
    dsimp [stepExpectedStagePayoff]
    refine sum_nonneg fun f _ ↦ sum_nonneg fun s₁ _ ↦ ?_
    have hx₁ := hσ₁.1 (FiniteHistory.initial s₀)
    have hx₂ := hσ₂.1 (FiniteHistory.initial s₀)
    refine mul_nonneg (mul_nonneg (jointActionProb_nonneg hx₁.1 hx₁.2 hx₂.1 hx₂.2 f)
      (transitionProb_nonneg hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ f s₁)) ?_
    exact stepExpectedStagePayoff_nonneg hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ n t s₁
      (hσ₁.shift s₀ f) (hσ₂.shift s₀ f)

/-- Uniform upper bound $\mathbb{E}[q_n(s(t))] \le \frac{1}{1-\gamma}$ on the round-$t$ expected
stage payoff under admissible strategies. -/
theorem stepExpectedStagePayoff_le_inv_one_sub {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (n : Player) :
    ∀ t : ℕ, ∀ s₀ : DuelState, ∀ {σ₁ σ₂ : Strategy},
      IsAdmissibleStrategy σ₁ → IsAdmissibleStrategy σ₂ →
      stepExpectedStagePayoff γ p₁ p₂ n t s₀ σ₁ σ₂ ≤ 1 / (1 - γ)
  | 0, s₀, _, _, _, _ => stagePayoff_le_inv_one_sub hγ₀ hγ₁ n s₀
  | t + 1, s₀, σ₁, σ₂, hσ₁, hσ₂ => by
    dsimp [stepExpectedStagePayoff]
    have hx₁ := hσ₁.1 (FiniteHistory.initial s₀)
    have hx₂ := hσ₂.1 (FiniteHistory.initial s₀)
    calc
      ∑ f : Player → Bool, ∑ s₁ : DuelState,
          jointActionProb (σ₁ (FiniteHistory.initial s₀)) (σ₂ (FiniteHistory.initial s₀)) f *
            transitionProb p₁ p₂ s₀ f s₁ *
              stepExpectedStagePayoff γ p₁ p₂ n t s₁
                (shiftStrategy σ₁ s₀ f) (shiftStrategy σ₂ s₀ f)
        ≤ ∑ f : Player → Bool, ∑ s₁ : DuelState,
            jointActionProb (σ₁ (FiniteHistory.initial s₀)) (σ₂ (FiniteHistory.initial s₀)) f *
              transitionProb p₁ p₂ s₀ f s₁ * (1 / (1 - γ)) := by
        refine sum_le_sum fun f _ ↦ sum_le_sum fun s₁ _ ↦ ?_
        refine mul_le_mul_of_nonneg_left
          (stepExpectedStagePayoff_le_inv_one_sub hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ n t s₁
            (hσ₁.shift s₀ f) (hσ₂.shift s₀ f))
          (mul_nonneg (jointActionProb_nonneg hx₁.1 hx₁.2 hx₂.1 hx₂.2 f)
            (transitionProb_nonneg hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ f s₁))
      _ = 1 / (1 - γ) := by
        have h1 : ∀ f : Player → Bool,
            ∑ s₁ : DuelState,
              jointActionProb (σ₁ (FiniteHistory.initial s₀)) (σ₂ (FiniteHistory.initial s₀)) f *
                transitionProb p₁ p₂ s₀ f s₁ * (1 / (1 - γ)) =
              jointActionProb (σ₁ (FiniteHistory.initial s₀)) (σ₂ (FiniteHistory.initial s₀)) f *
                (1 / (1 - γ)) := by
          intro f
          rw [← sum_mul, ← mul_sum, sum_transitionProb_eq_one, mul_one]
        simp_rw [h1, ← sum_mul, sum_jointActionProb_eq_one, one_mul]

/-- Summability of the discounted expected payoff series
$\sum_{t=0}^\infty \gamma^t \mathbb{E}[q_n(s(t)) \mid s_0, \sigma_1, \sigma_2]$ for admissible
strategies when $\gamma \in [0, 1)$. -/
theorem summable_stepExpectedStagePayoff {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (n : Player) (s₀ : DuelState) {σ₁ σ₂ : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂) :
    Summable (fun t : ℕ ↦ γ ^ t * stepExpectedStagePayoff γ p₁ p₂ n t s₀ σ₁ σ₂) := by
  refine Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (pow_nonneg hγ₀ t)
      (stepExpectedStagePayoff_nonneg hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ n t s₀ hσ₁ hσ₂))
    (fun t ↦ mul_le_mul_of_nonneg_left
      (stepExpectedStagePayoff_le_inv_one_sub hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ n t s₀ hσ₁ hσ₂)
      (pow_nonneg hγ₀ t))
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right (1 / (1 - γ)))

/-- Total expected payoff $\overline{Q}_n(s(0), \sigma_1, \sigma_2) =
\mathbb{E}(Q_n(h) \mid s(0), \sigma_1, \sigma_2)$ for player $P_n$ (Section 2). -/
noncomputable def expectedPayoff (γ p₁ p₂ : ℝ) (n : Player) (s₀ : DuelState)
    (σ₁ σ₂ : Strategy) : ℝ :=
  ∑' t : ℕ, γ ^ t * stepExpectedStagePayoff γ p₁ p₂ n t s₀ σ₁ σ₂

theorem expectedPayoff_def (γ p₁ p₂ : ℝ) (n : Player) (s₀ : DuelState)
    (σ₁ σ₂ : Strategy) :
    expectedPayoff γ p₁ p₂ n s₀ σ₁ σ₂ =
      ∑' t : ℕ, γ ^ t * stepExpectedStagePayoff γ p₁ p₂ n t s₀ σ₁ σ₂ := rfl

/-- Normalized total expected payoff $(1 - \gamma)\overline{Q}_n(s(0), \sigma_1, \sigma_2)$
(Section 3.1, Equation (3)). -/
noncomputable def normalizedExpectedPayoff (γ p₁ p₂ : ℝ) (n : Player) (s₀ : DuelState)
    (σ₁ σ₂ : Strategy) : ℝ :=
  (1 - γ) * expectedPayoff γ p₁ p₂ n s₀ σ₁ σ₂

theorem normalizedExpectedPayoff_def (γ p₁ p₂ : ℝ) (n : Player) (s₀ : DuelState)
    (σ₁ σ₂ : Strategy) :
    normalizedExpectedPayoff γ p₁ p₂ n s₀ σ₁ σ₂ =
      (1 - γ) * expectedPayoff γ p₁ p₂ n s₀ σ₁ σ₂ := rfl

/-- For any initial state $s_0 \neq (1,1)$, the total expected payoff equals the immediate stage
payoff $q_n(s_0)$. -/
@[simp]
theorem expectedPayoff_of_ne_s11 (γ p₁ p₂ : ℝ) (n : Player) {s₀ : DuelState} (hs₀ : s₀ ≠ .s11)
    (σ₁ σ₂ : Strategy) :
    expectedPayoff γ p₁ p₂ n s₀ σ₁ σ₂ = stagePayoff γ n s₀ := by
  unfold expectedPayoff
  rw [tsum_eq_single 0]
  · simp
  · intro t ht
    rcases Nat.exists_eq_succ_of_ne_zero ht with ⟨k, rfl⟩
    rw [stepExpectedStagePayoff_of_ne_s11 γ p₁ p₂ n k hs₀ σ₁ σ₂, mul_zero]

/-- One-step Bellman unfolding of $\overline{Q}_n((1,1), \sigma_1, \sigma_2)$ for arbitrary
admissible (possibly nonstationary) strategies $\sigma_1, \sigma_2 \in \Sigma$. -/
theorem expectedPayoff_s11_eq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (n : Player) {σ₁ σ₂ : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂) :
    expectedPayoff γ p₁ p₂ n .s11 σ₁ σ₂ =
      1 + γ * ∑ f : Player → Bool,
        jointActionProb (σ₁ (FiniteHistory.initial .s11)) (σ₂ (FiniteHistory.initial .s11)) f *
          (transitionProb p₁ p₂ .s11 f .s10 * stagePayoff γ n .s10 +
            transitionProb p₁ p₂ .s11 f .s01 * stagePayoff γ n .s01 +
            transitionProb p₁ p₂ .s11 f .s11 *
              expectedPayoff γ p₁ p₂ n .s11
                (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f)) := by
  have hsum := summable_stepExpectedStagePayoff hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ n .s11 hσ₁ hσ₂
  unfold expectedPayoff
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, stepExpectedStagePayoff_zero, stagePayoff_s11, mul_one]
  congr 1
  simp_rw [pow_succ', mul_assoc, tsum_mul_left]
  congr 1
  have hterm : ∀ f : Player → Bool,
      Summable (fun t : ℕ ↦
        jointActionProb (σ₁ (FiniteHistory.initial .s11)) (σ₂ (FiniteHistory.initial .s11)) f *
          ((if t = 0 then
              transitionProb p₁ p₂ .s11 f .s10 * stagePayoff γ n .s10 +
                transitionProb p₁ p₂ .s11 f .s01 * stagePayoff γ n .s01
            else 0) +
            transitionProb p₁ p₂ .s11 f .s11 *
              (γ ^ t * stepExpectedStagePayoff γ p₁ p₂ n t .s11
                (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f)))) := by
    intro f
    refine Summable.mul_left _ (Summable.add (summable_of_ne_finset_zero (s := {0}) fun t ht ↦ ?_)
      (Summable.mul_left _ (summable_stepExpectedStagePayoff hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ n .s11
        (hσ₁.shift .s11 f) (hσ₂.shift .s11 f))))
    simp only [mem_singleton] at ht
    simp [ht]
  have hrewrite : (fun t : ℕ ↦ γ ^ t * stepExpectedStagePayoff γ p₁ p₂ n (t + 1) .s11 σ₁ σ₂) =
      fun t : ℕ ↦ ∑ f : Player → Bool,
        jointActionProb (σ₁ (FiniteHistory.initial .s11)) (σ₂ (FiniteHistory.initial .s11)) f *
          ((if t = 0 then
              transitionProb p₁ p₂ .s11 f .s10 * stagePayoff γ n .s10 +
                transitionProb p₁ p₂ .s11 f .s01 * stagePayoff γ n .s01
            else 0) +
            transitionProb p₁ p₂ .s11 f .s11 *
              (γ ^ t * stepExpectedStagePayoff γ p₁ p₂ n t .s11
                (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f))) := by
    ext t
    rw [stepExpectedStagePayoff_succ_s11, mul_sum]
    refine sum_congr rfl fun f _ ↦ ?_
    by_cases ht0 : t = 0
    · subst ht0; simp
    · simp [ht0]; ring
  rw [hrewrite, Summable.tsum_finsetSum (fun f _ ↦ hterm f)]
  refine sum_congr rfl fun f _ ↦ ?_
  rw [tsum_mul_left]
  congr 1
  have h1 : Summable (fun t : ℕ ↦
      if t = 0 then
        transitionProb p₁ p₂ .s11 f .s10 * stagePayoff γ n .s10 +
          transitionProb p₁ p₂ .s11 f .s01 * stagePayoff γ n .s01
      else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun t ht ↦ by
      simp only [mem_singleton] at ht; simp [ht]
  have h2 : Summable (fun t : ℕ ↦
      transitionProb p₁ p₂ .s11 f .s11 *
        (γ ^ t * stepExpectedStagePayoff γ p₁ p₂ n t .s11
          (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f))) :=
    Summable.mul_left _ (summable_stepExpectedStagePayoff hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ n .s11
      (hσ₁.shift .s11 f) (hσ₂.shift .s11 f))
  rw [h1.tsum_add h2, tsum_eq_single 0 (fun t ht ↦ by simp [ht]), tsum_mul_left]
  simp

/-- Nonnegativity of the total expected payoff $\overline{Q}_n(s_0, \sigma_1, \sigma_2)$ under
admissible strategies. -/
theorem expectedPayoff_nonneg {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (n : Player) (s₀ : DuelState) {σ₁ σ₂ : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂) :
    0 ≤ expectedPayoff γ p₁ p₂ n s₀ σ₁ σ₂ :=
  tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hγ₀ t)
    (stepExpectedStagePayoff_nonneg hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ n t s₀ hσ₁ hσ₂)

/-- Crude uniform upper bound $\overline{Q}_n((1,1), \sigma_1, \sigma_2) \le
\frac{1}{(1-\gamma)^2}$ obtained directly by termwise comparison with $\frac{1}{1-\gamma}$. -/
theorem expectedPayoff_s11_le_inv_sq {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (n : Player) {σ₁ σ₂ : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂) :
    expectedPayoff γ p₁ p₂ n .s11 σ₁ σ₂ ≤ (1 - γ)⁻¹ * (1 / (1 - γ)) := by
  have hsum := summable_stepExpectedStagePayoff hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ n .s11 hσ₁ hσ₂
  have hgeom := (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right (1 / (1 - γ))
  rw [← tsum_geometric_of_lt_one hγ₀ hγ₁, ← tsum_mul_right]
  refine hsum.tsum_le_tsum (fun t ↦ ?_) hgeom
  exact mul_le_mul_of_nonneg_left
    (stepExpectedStagePayoff_le_inv_one_sub hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ n t .s11 hσ₁ hσ₂)
    (pow_nonneg hγ₀ t)

/-- Dynamic programming / superharmonic upper-bound principle for player $P_1$: if an invariant
family of strategy pairs $I(\sigma_1, \sigma_2)$ carries a non-negative continuation bound
$U(\sigma_1, \sigma_2)$ satisfying the one-step Bellman inequality at $(1,1)$, then
$\overline{Q}_1((1,1), \sigma_1, \sigma_2) \le U(\sigma_1, \sigma_2)$. -/
theorem expectedPayoff_P1_s11_le_of_oneStep {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (I : Strategy → Strategy → Prop) (U : Strategy → Strategy → ℝ)
    (hI_adm : ∀ {σ₁ σ₂}, I σ₁ σ₂ → IsAdmissibleStrategy σ₁ ∧ IsAdmissibleStrategy σ₂)
    (hI_shift : ∀ {σ₁ σ₂}, I σ₁ σ₂ → ∀ f : Player → Bool,
      I (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f))
    (hU_nonneg : ∀ {σ₁ σ₂}, I σ₁ σ₂ → 0 ≤ U σ₁ σ₂)
    (hstep : ∀ {σ₁ σ₂}, I σ₁ σ₂ →
      1 + γ * ∑ f : Player → Bool,
        jointActionProb (σ₁ (FiniteHistory.initial .s11)) (σ₂ (FiniteHistory.initial .s11)) f *
          (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
            transitionProb p₁ p₂ .s11 f .s11 *
              U (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f)) ≤ U σ₁ σ₂)
    {σ₁ σ₂ : Strategy} (hI : I σ₁ σ₂) :
    expectedPayoff γ p₁ p₂ .P1 .s11 σ₁ σ₂ ≤ U σ₁ σ₂ := by
  let C : ℝ := (1 - γ)⁻¹ * (1 / (1 - γ))
  have hC : 0 ≤ C :=
    mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le))
      (div_nonneg zero_le_one (sub_nonneg.mpr hγ₁.le))
  have hiter : ∀ T : ℕ, ∀ {σ₁ σ₂ : Strategy}, I σ₁ σ₂ →
      expectedPayoff γ p₁ p₂ .P1 .s11 σ₁ σ₂ ≤ U σ₁ σ₂ + γ ^ T * C := by
    intro T
    induction T with
    | zero =>
      intro σ₁ σ₂ hI₀
      have hadm := hI_adm hI₀
      have hle := expectedPayoff_s11_le_inv_sq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1 hadm.1 hadm.2
      have hU := hU_nonneg hI₀
      linarith [hle, hU, pow_zero γ]
    | succ T ih =>
      intro σ₁ σ₂ hI₀
      have hadm := hI_adm hI₀
      rw [expectedPayoff_s11_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1 hadm.1 hadm.2]
      simp only [stagePayoff_s10_P1, stagePayoff_s01_P1, mul_zero, add_zero]
      have hx₁ := hadm.1.1 (FiniteHistory.initial .s11)
      have hx₂ := hadm.2.1 (FiniteHistory.initial .s11)
      have hsum_le :
          ∑ f : Player → Bool,
            jointActionProb (σ₁ (FiniteHistory.initial .s11)) (σ₂ (FiniteHistory.initial .s11)) f *
              (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
                transitionProb p₁ p₂ .s11 f .s11 *
                  expectedPayoff γ p₁ p₂ .P1 .s11
                    (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f)) ≤
          (∑ f : Player → Bool,
            jointActionProb (σ₁ (FiniteHistory.initial .s11)) (σ₂ (FiniteHistory.initial .s11)) f *
              (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
                transitionProb p₁ p₂ .s11 f .s11 *
                  U (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f))) +
            γ ^ T * C := by
        have hle1 :
            ∑ f : Player → Bool,
              jointActionProb (σ₁ (FiniteHistory.initial .s11))
                (σ₂ (FiniteHistory.initial .s11)) f *
                (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
                  transitionProb p₁ p₂ .s11 f .s11 *
                    expectedPayoff γ p₁ p₂ .P1 .s11
                      (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f)) ≤
            ∑ f : Player → Bool,
              jointActionProb (σ₁ (FiniteHistory.initial .s11))
                (σ₂ (FiniteHistory.initial .s11)) f *
                (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
                  transitionProb p₁ p₂ .s11 f .s11 *
                    (U (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f) + γ ^ T * C)) := by
          refine sum_le_sum fun f _ ↦ ?_
          have hih := ih (hI_shift hI₀ f)
          have htr := transitionProb_nonneg hp₁₀ hp₁₁ hp₂₀ hp₂₁ .s11 f .s11
          have hja := jointActionProb_nonneg hx₁.1 hx₁.2 hx₂.1 hx₂.2 f
          have hmul1 := mul_le_mul_of_nonneg_left hih htr
          exact mul_le_mul_of_nonneg_left (by linarith) hja
        have hrew :
            ∑ f : Player → Bool,
              jointActionProb (σ₁ (FiniteHistory.initial .s11))
                (σ₂ (FiniteHistory.initial .s11)) f *
                (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
                  transitionProb p₁ p₂ .s11 f .s11 *
                    (U (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f) + γ ^ T * C)) =
            (∑ f : Player → Bool,
              jointActionProb (σ₁ (FiniteHistory.initial .s11))
                (σ₂ (FiniteHistory.initial .s11)) f *
                (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
                  transitionProb p₁ p₂ .s11 f .s11 *
                    U (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f))) +
              (∑ f : Player → Bool,
                jointActionProb (σ₁ (FiniteHistory.initial .s11))
                  (σ₂ (FiniteHistory.initial .s11)) f *
                  transitionProb p₁ p₂ .s11 f .s11) * (γ ^ T * C) := by
          rw [sum_mul, ← sum_add_distrib]
          refine sum_congr rfl fun f _ ↦ by ring
        have hprob_le :
            ∑ f : Player → Bool,
              jointActionProb (σ₁ (FiniteHistory.initial .s11))
                (σ₂ (FiniteHistory.initial .s11)) f *
                transitionProb p₁ p₂ .s11 f .s11 ≤ 1 := by
          rw [sum_jointActionProb_mul_transitionProb_s11]
          have h1 : 1 - p₁ * σ₁ (FiniteHistory.initial .s11) ≤ 1 := by nlinarith [hx₁.1, hp₁₀]
          have h2 : 1 - p₂ * σ₂ (FiniteHistory.initial .s11) ≤ 1 := by nlinarith [hx₂.1, hp₂₀]
          have h3 : 0 ≤ 1 - p₁ * σ₁ (FiniteHistory.initial .s11) := by
            nlinarith [hx₁.2, hp₁₁, hp₁₀]
          nlinarith
        have hγC : 0 ≤ γ ^ T * C := mul_nonneg (pow_nonneg hγ₀ T) hC
        nlinarith
      have hstep0 := hstep hI₀
      have hpow : γ * (γ ^ T * C) = γ ^ (T + 1) * C := by rw [pow_succ']; ring
      nlinarith
  have htend : Filter.Tendsto (fun T : ℕ ↦ U σ₁ σ₂ + γ ^ T * C)
      Filter.atTop (nhds (U σ₁ σ₂ + 0)) :=
    tendsto_const_nhds.add
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const C)
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Filter.Eventually.of_forall fun T ↦ hiter T hI)

/-- Symmetric dynamic programming / superharmonic upper-bound principle for player $P_2$. -/
theorem expectedPayoff_P2_s11_le_of_oneStep {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (I : Strategy → Strategy → Prop) (U : Strategy → Strategy → ℝ)
    (hI_adm : ∀ {σ₁ σ₂}, I σ₁ σ₂ → IsAdmissibleStrategy σ₁ ∧ IsAdmissibleStrategy σ₂)
    (hI_shift : ∀ {σ₁ σ₂}, I σ₁ σ₂ → ∀ f : Player → Bool,
      I (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f))
    (hU_nonneg : ∀ {σ₁ σ₂}, I σ₁ σ₂ → 0 ≤ U σ₁ σ₂)
    (hstep : ∀ {σ₁ σ₂}, I σ₁ σ₂ →
      1 + γ * ∑ f : Player → Bool,
        jointActionProb (σ₁ (FiniteHistory.initial .s11)) (σ₂ (FiniteHistory.initial .s11)) f *
          (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
            transitionProb p₁ p₂ .s11 f .s11 *
              U (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f)) ≤ U σ₁ σ₂)
    {σ₁ σ₂ : Strategy} (hI : I σ₁ σ₂) :
    expectedPayoff γ p₁ p₂ .P2 .s11 σ₁ σ₂ ≤ U σ₁ σ₂ := by
  let C : ℝ := (1 - γ)⁻¹ * (1 / (1 - γ))
  have hC : 0 ≤ C :=
    mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le))
      (div_nonneg zero_le_one (sub_nonneg.mpr hγ₁.le))
  have hiter : ∀ T : ℕ, ∀ {σ₁ σ₂ : Strategy}, I σ₁ σ₂ →
      expectedPayoff γ p₁ p₂ .P2 .s11 σ₁ σ₂ ≤ U σ₁ σ₂ + γ ^ T * C := by
    intro T
    induction T with
    | zero =>
      intro σ₁ σ₂ hI₀
      have hadm := hI_adm hI₀
      have hle := expectedPayoff_s11_le_inv_sq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2 hadm.1 hadm.2
      have hU := hU_nonneg hI₀
      linarith [hle, hU, pow_zero γ]
    | succ T ih =>
      intro σ₁ σ₂ hI₀
      have hadm := hI_adm hI₀
      rw [expectedPayoff_s11_eq hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2 hadm.1 hadm.2]
      simp only [stagePayoff_s10_P2, stagePayoff_s01_P2, mul_zero, zero_add]
      have hx₁ := hadm.1.1 (FiniteHistory.initial .s11)
      have hx₂ := hadm.2.1 (FiniteHistory.initial .s11)
      have hsum_le :
          ∑ f : Player → Bool,
            jointActionProb (σ₁ (FiniteHistory.initial .s11)) (σ₂ (FiniteHistory.initial .s11)) f *
              (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
                transitionProb p₁ p₂ .s11 f .s11 *
                  expectedPayoff γ p₁ p₂ .P2 .s11
                    (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f)) ≤
          (∑ f : Player → Bool,
            jointActionProb (σ₁ (FiniteHistory.initial .s11)) (σ₂ (FiniteHistory.initial .s11)) f *
              (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
                transitionProb p₁ p₂ .s11 f .s11 *
                  U (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f))) +
            γ ^ T * C := by
        have hle1 :
            ∑ f : Player → Bool,
              jointActionProb (σ₁ (FiniteHistory.initial .s11))
                (σ₂ (FiniteHistory.initial .s11)) f *
                (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
                  transitionProb p₁ p₂ .s11 f .s11 *
                    expectedPayoff γ p₁ p₂ .P2 .s11
                      (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f)) ≤
            ∑ f : Player → Bool,
              jointActionProb (σ₁ (FiniteHistory.initial .s11))
                (σ₂ (FiniteHistory.initial .s11)) f *
                (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
                  transitionProb p₁ p₂ .s11 f .s11 *
                    (U (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f) + γ ^ T * C)) := by
          refine sum_le_sum fun f _ ↦ ?_
          have hih := ih (hI_shift hI₀ f)
          have htr := transitionProb_nonneg hp₁₀ hp₁₁ hp₂₀ hp₂₁ .s11 f .s11
          have hja := jointActionProb_nonneg hx₁.1 hx₁.2 hx₂.1 hx₂.2 f
          have hmul1 := mul_le_mul_of_nonneg_left hih htr
          exact mul_le_mul_of_nonneg_left (by linarith) hja
        have hrew :
            ∑ f : Player → Bool,
              jointActionProb (σ₁ (FiniteHistory.initial .s11))
                (σ₂ (FiniteHistory.initial .s11)) f *
                (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
                  transitionProb p₁ p₂ .s11 f .s11 *
                    (U (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f) + γ ^ T * C)) =
            (∑ f : Player → Bool,
              jointActionProb (σ₁ (FiniteHistory.initial .s11))
                (σ₂ (FiniteHistory.initial .s11)) f *
                (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
                  transitionProb p₁ p₂ .s11 f .s11 *
                    U (shiftStrategy σ₁ .s11 f) (shiftStrategy σ₂ .s11 f))) +
              (∑ f : Player → Bool,
                jointActionProb (σ₁ (FiniteHistory.initial .s11))
                  (σ₂ (FiniteHistory.initial .s11)) f *
                  transitionProb p₁ p₂ .s11 f .s11) * (γ ^ T * C) := by
          rw [sum_mul, ← sum_add_distrib]
          refine sum_congr rfl fun f _ ↦ by ring
        have hprob_le :
            ∑ f : Player → Bool,
              jointActionProb (σ₁ (FiniteHistory.initial .s11))
                (σ₂ (FiniteHistory.initial .s11)) f *
                transitionProb p₁ p₂ .s11 f .s11 ≤ 1 := by
          rw [sum_jointActionProb_mul_transitionProb_s11]
          have h1 : 1 - p₁ * σ₁ (FiniteHistory.initial .s11) ≤ 1 := by nlinarith [hx₁.1, hp₁₀]
          have h2 : 1 - p₂ * σ₂ (FiniteHistory.initial .s11) ≤ 1 := by nlinarith [hx₂.1, hp₂₀]
          have h3 : 0 ≤ 1 - p₁ * σ₁ (FiniteHistory.initial .s11) := by
            nlinarith [hx₁.2, hp₁₁, hp₁₀]
          nlinarith
        have hγC : 0 ≤ γ ^ T * C := mul_nonneg (pow_nonneg hγ₀ T) hC
        nlinarith
      have hstep0 := hstep hI₀
      have hpow : γ * (γ ^ T * C) = γ ^ (T + 1) * C := by rw [pow_succ']; ring
      nlinarith
  have htend : Filter.Tendsto (fun T : ℕ ↦ U σ₁ σ₂ + γ ^ T * C)
      Filter.atTop (nhds (U σ₁ σ₂ + 0)) :=
    tendsto_const_nhds.add
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const C)
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Filter.Eventually.of_forall fun T ↦ hiter T hI)

/-- Sharp universal upper bound $\overline{Q}_n((1,1), \sigma_1, \sigma_2) \le \frac{1}{1-\gamma}$
for all admissible strategies $\sigma_1, \sigma_2 \in \Sigma$. -/
theorem expectedPayoff_s11_le_inv_one_sub {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (n : Player) {σ₁ σ₂ : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂) :
    expectedPayoff γ p₁ p₂ n .s11 σ₁ σ₂ ≤ 1 / (1 - γ) := by
  have hsub : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hne : 1 - γ ≠ 0 := hsub.ne'
  cases n with
  | P1 =>
    refine expectedPayoff_P1_s11_le_of_oneStep hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      (fun τ₁ τ₂ ↦ IsAdmissibleStrategy τ₁ ∧ IsAdmissibleStrategy τ₂)
      (fun _ _ ↦ 1 / (1 - γ))
      (fun h ↦ h)
      (fun h f ↦ ⟨h.1.shift .s11 f, h.2.shift .s11 f⟩)
      (fun _ ↦ div_nonneg zero_le_one hsub.le)
      (fun {τ₁ τ₂} h ↦ ?_)
      ⟨hσ₁, hσ₂⟩
    have hx₁ := h.1.1 (FiniteHistory.initial .s11)
    have hx₂ := h.2.1 (FiniteHistory.initial .s11)
    have hsum :
        ∑ f : Player → Bool,
          jointActionProb (τ₁ (FiniteHistory.initial .s11)) (τ₂ (FiniteHistory.initial .s11)) f *
            (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
              transitionProb p₁ p₂ .s11 f .s11 * (1 / (1 - γ))) ≤ 1 / (1 - γ) := by
      have hrew :
          ∑ f : Player → Bool,
            jointActionProb (τ₁ (FiniteHistory.initial .s11)) (τ₂ (FiniteHistory.initial .s11)) f *
              (transitionProb p₁ p₂ .s11 f .s10 * (1 / (1 - γ)) +
                transitionProb p₁ p₂ .s11 f .s11 * (1 / (1 - γ))) =
          ((∑ f : Player → Bool,
              jointActionProb (τ₁ (FiniteHistory.initial .s11))
                (τ₂ (FiniteHistory.initial .s11)) f * transitionProb p₁ p₂ .s11 f .s10) +
            (∑ f : Player → Bool,
              jointActionProb (τ₁ (FiniteHistory.initial .s11))
                (τ₂ (FiniteHistory.initial .s11)) f * transitionProb p₁ p₂ .s11 f .s11)) *
            (1 / (1 - γ)) := by
        rw [← sum_add_distrib, sum_mul]
        refine sum_congr rfl fun f _ ↦ by ring
      rw [hrew, sum_jointActionProb_mul_transitionProb_s11,
        sum_jointActionProb_mul_transitionProb_s11]
      have hprob :
          p₁ * τ₁ (FiniteHistory.initial .s11) * (1 - p₂ * τ₂ (FiniteHistory.initial .s11)) +
            (1 - p₁ * τ₁ (FiniteHistory.initial .s11)) *
              (1 - p₂ * τ₂ (FiniteHistory.initial .s11)) ≤ 1 := by
        nlinarith [hx₂.1, hp₂₀]
      have hpos : 0 ≤ 1 / (1 - γ) := div_nonneg zero_le_one hsub.le
      nlinarith
    have h1 : 1 + γ * (1 / (1 - γ)) = 1 / (1 - γ) := by field_simp [hne]; ring
    nlinarith
  | P2 =>
    refine expectedPayoff_P2_s11_le_of_oneStep hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      (fun τ₁ τ₂ ↦ IsAdmissibleStrategy τ₁ ∧ IsAdmissibleStrategy τ₂)
      (fun _ _ ↦ 1 / (1 - γ))
      (fun h ↦ h)
      (fun h f ↦ ⟨h.1.shift .s11 f, h.2.shift .s11 f⟩)
      (fun _ ↦ div_nonneg zero_le_one hsub.le)
      (fun {τ₁ τ₂} h ↦ ?_)
      ⟨hσ₁, hσ₂⟩
    have hx₁ := h.1.1 (FiniteHistory.initial .s11)
    have hx₂ := h.2.1 (FiniteHistory.initial .s11)
    have hsum :
        ∑ f : Player → Bool,
          jointActionProb (τ₁ (FiniteHistory.initial .s11)) (τ₂ (FiniteHistory.initial .s11)) f *
            (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
              transitionProb p₁ p₂ .s11 f .s11 * (1 / (1 - γ))) ≤ 1 / (1 - γ) := by
      have hrew :
          ∑ f : Player → Bool,
            jointActionProb (τ₁ (FiniteHistory.initial .s11)) (τ₂ (FiniteHistory.initial .s11)) f *
              (transitionProb p₁ p₂ .s11 f .s01 * (1 / (1 - γ)) +
                transitionProb p₁ p₂ .s11 f .s11 * (1 / (1 - γ))) =
          ((∑ f : Player → Bool,
              jointActionProb (τ₁ (FiniteHistory.initial .s11))
                (τ₂ (FiniteHistory.initial .s11)) f * transitionProb p₁ p₂ .s11 f .s01) +
            (∑ f : Player → Bool,
              jointActionProb (τ₁ (FiniteHistory.initial .s11))
                (τ₂ (FiniteHistory.initial .s11)) f * transitionProb p₁ p₂ .s11 f .s11)) *
            (1 / (1 - γ)) := by
        rw [← sum_add_distrib, sum_mul]
        refine sum_congr rfl fun f _ ↦ by ring
      rw [hrew, sum_jointActionProb_mul_transitionProb_s11,
        sum_jointActionProb_mul_transitionProb_s11]
      have hprob :
          (1 - p₁ * τ₁ (FiniteHistory.initial .s11)) * (p₂ * τ₂ (FiniteHistory.initial .s11)) +
            (1 - p₁ * τ₁ (FiniteHistory.initial .s11)) *
              (1 - p₂ * τ₂ (FiniteHistory.initial .s11)) ≤ 1 := by
        nlinarith [hx₁.1, hp₁₀]
      have hpos : 0 ≤ 1 / (1 - γ) := div_nonneg zero_le_one hsub.le
      nlinarith
    have h1 : 1 + γ * (1 / (1 - γ)) = 1 / (1 - γ) := by field_simp [hne]; ring
    nlinarith

/-- Strategic-form utility function $u_n(\sigma_1, \sigma_2) =
\overline{Q}_n((1,1), \sigma_1, \sigma_2)$ of the discounted static duel game
$\Gamma((1,1), \gamma, \mathbf{p})$. -/
noncomputable def duelUtility (γ p₁ p₂ : ℝ) (n : Player) (σ : Player → Strategy) : ℝ :=
  expectedPayoff γ p₁ p₂ n .s11 (σ .P1) (σ .P2)

/-- Strategic-form utility function on stationary strategies
$(\sigma_1, \sigma_2) \in \overline{\Sigma}^2$. -/
noncomputable def stationaryDuelUtility (γ p₁ p₂ : ℝ) (n : Player)
    (σ : Player → StationaryStrategy) : ℝ :=
  expectedPayoff γ p₁ p₂ n .s11 (σ .P1).toStrategy (σ .P2).toStrategy

/-- Pair profile constructor $(\sigma_1, \sigma_2)$ indexed by `Player`. -/
def strategyProfile (σ₁ σ₂ : Strategy) : Player → Strategy
  | .P1 => σ₁
  | .P2 => σ₂

@[simp]
theorem strategyProfile_P1 (σ₁ σ₂ : Strategy) : strategyProfile σ₁ σ₂ .P1 = σ₁ := rfl

@[simp]
theorem strategyProfile_P2 (σ₁ σ₂ : Strategy) : strategyProfile σ₁ σ₂ .P2 = σ₂ := rfl

@[simp]
theorem update_strategyProfile_P1 (σ₁ σ₂ σ₁' : Strategy) :
    Function.update (strategyProfile σ₁ σ₂) .P1 σ₁' = strategyProfile σ₁' σ₂ := by
  ext p; cases p <;> rfl

@[simp]
theorem update_strategyProfile_P2 (σ₁ σ₂ σ₂' : Strategy) :
    Function.update (strategyProfile σ₁ σ₂) .P2 σ₂' = strategyProfile σ₁ σ₂' := by
  ext p; cases p <;> rfl

/-- Pair profile constructor $(\sigma_1, \sigma_2)$ for stationary strategies indexed by
`Player`. -/
def stationaryProfile (σ₁ σ₂ : StationaryStrategy) : Player → StationaryStrategy
  | .P1 => σ₁
  | .P2 => σ₂

@[simp]
theorem stationaryProfile_P1 (σ₁ σ₂ : StationaryStrategy) :
    stationaryProfile σ₁ σ₂ .P1 = σ₁ := rfl

@[simp]
theorem stationaryProfile_P2 (σ₁ σ₂ : StationaryStrategy) :
    stationaryProfile σ₁ σ₂ .P2 = σ₂ := rfl

@[simp]
theorem update_stationaryProfile_P1 (σ₁ σ₂ σ₁' : StationaryStrategy) :
    Function.update (stationaryProfile σ₁ σ₂) .P1 σ₁' = stationaryProfile σ₁' σ₂ := by
  ext p; cases p <;> rfl

@[simp]
theorem update_stationaryProfile_P2 (σ₁ σ₂ σ₂' : StationaryStrategy) :
    Function.update (stationaryProfile σ₁ σ₂) .P2 σ₂' = stationaryProfile σ₁ σ₂' := by
  ext p; cases p <;> rfl

/-- A strategy pair $(\widehat{\sigma}_1, \widehat{\sigma}_2)$ is a Nash equilibrium of
$\Gamma((1,1), \gamma, \mathbf{p})$ if $\widehat{\sigma}_1, \widehat{\sigma}_2 \in \Sigma$ and no
unilateral deviation $\sigma_n \in \Sigma$ strictly increases $\overline{Q}_n((1,1), \cdot)$
(Section 2, defined via `GameTheory.IsNashEquilibriumOn`). -/
def IsDuelNashEquilibrium (γ p₁ p₂ : ℝ) (σ₁ σ₂ : Strategy) : Prop :=
  GameTheory.IsNashEquilibriumOn (fun _ : Player ↦ AdmissibleStrategies)
    (duelUtility γ p₁ p₂) (strategyProfile σ₁ σ₂)

/-- Explicit bilateral characterization of `IsDuelNashEquilibrium` matching Section 2 of the
paper. -/
theorem isDuelNashEquilibrium_iff (γ p₁ p₂ : ℝ) (σ₁ σ₂ : Strategy) :
    IsDuelNashEquilibrium γ p₁ p₂ σ₁ σ₂ ↔
      IsAdmissibleStrategy σ₁ ∧ IsAdmissibleStrategy σ₂ ∧
        (∀ σ₁', IsAdmissibleStrategy σ₁' →
          expectedPayoff γ p₁ p₂ .P1 .s11 σ₁' σ₂ ≤ expectedPayoff γ p₁ p₂ .P1 .s11 σ₁ σ₂) ∧
        (∀ σ₂', IsAdmissibleStrategy σ₂' →
          expectedPayoff γ p₁ p₂ .P2 .s11 σ₁ σ₂' ≤ expectedPayoff γ p₁ p₂ .P2 .s11 σ₁ σ₂) := by
  change ((∀ i, strategyProfile σ₁ σ₂ i ∈ AdmissibleStrategies) ∧
    ∀ i, ∀ y ∈ AdmissibleStrategies,
      duelUtility γ p₁ p₂ i (Function.update (strategyProfile σ₁ σ₂) i y) ≤
        duelUtility γ p₁ p₂ i (strategyProfile σ₁ σ₂)) ↔ _
  simp only [Player.forall, strategyProfile_P1, strategyProfile_P2, update_strategyProfile_P1,
    update_strategyProfile_P2, duelUtility, AdmissibleStrategies_def, and_assoc]
  rfl

/-- A stationary strategy pair $(\widehat{\sigma}_1, \widehat{\sigma}_2)$ is a stationary Nash
equilibrium of $\Gamma((1,1), \gamma, \mathbf{p})$ if
$\widehat{\sigma}_1, \widehat{\sigma}_2 \in \overline{\Sigma}$ and no unilateral stationary
deviation $\sigma_n \in \overline{\Sigma}$ strictly increases $\overline{Q}_n((1,1), \cdot)$
(Section 4, Proposition 4.1, defined via `GameTheory.IsNashEquilibriumOn`). -/
def IsStationaryDuelNashEquilibrium (γ p₁ p₂ : ℝ) (σ₁ σ₂ : StationaryStrategy) : Prop :=
  GameTheory.IsNashEquilibriumOn (fun _ : Player ↦ AdmissibleStationaryStrategies)
    (stationaryDuelUtility γ p₁ p₂) (stationaryProfile σ₁ σ₂)

/-- Explicit bilateral characterization of `IsStationaryDuelNashEquilibrium`. -/
theorem isStationaryDuelNashEquilibrium_iff (γ p₁ p₂ : ℝ) (σ₁ σ₂ : StationaryStrategy) :
    IsStationaryDuelNashEquilibrium γ p₁ p₂ σ₁ σ₂ ↔
      IsAdmissibleStationaryStrategy σ₁ ∧ IsAdmissibleStationaryStrategy σ₂ ∧
        (∀ σ₁', IsAdmissibleStationaryStrategy σ₁' →
          expectedPayoff γ p₁ p₂ .P1 .s11 σ₁'.toStrategy σ₂.toStrategy ≤
            expectedPayoff γ p₁ p₂ .P1 .s11 σ₁.toStrategy σ₂.toStrategy) ∧
        (∀ σ₂', IsAdmissibleStationaryStrategy σ₂' →
          expectedPayoff γ p₁ p₂ .P2 .s11 σ₁.toStrategy σ₂'.toStrategy ≤
            expectedPayoff γ p₁ p₂ .P2 .s11 σ₁.toStrategy σ₂.toStrategy) := by
  change ((∀ i, stationaryProfile σ₁ σ₂ i ∈ AdmissibleStationaryStrategies) ∧
    ∀ i, ∀ y ∈ AdmissibleStationaryStrategies,
      stationaryDuelUtility γ p₁ p₂ i (Function.update (stationaryProfile σ₁ σ₂) i y) ≤
        stationaryDuelUtility γ p₁ p₂ i (stationaryProfile σ₁ σ₂)) ↔ _
  simp only [Player.forall, stationaryProfile_P1, stationaryProfile_P2,
    update_stationaryProfile_P1, update_stationaryProfile_P2, stationaryDuelUtility,
    AdmissibleStationaryStrategies_def, and_assoc]
  rfl

/-- Every full Nash equilibrium in $\Sigma$ formed by stationary strategies is also a stationary
Nash equilibrium in $\overline{\Sigma}$. -/
theorem IsDuelNashEquilibrium.toStationary {γ p₁ p₂ : ℝ} {σ₁ σ₂ : StationaryStrategy}
    (hσ₁ : IsAdmissibleStationaryStrategy σ₁) (hσ₂ : IsAdmissibleStationaryStrategy σ₂)
    (h : IsDuelNashEquilibrium γ p₁ p₂ σ₁.toStrategy σ₂.toStrategy) :
    IsStationaryDuelNashEquilibrium γ p₁ p₂ σ₁ σ₂ := by
  rw [isDuelNashEquilibrium_iff] at h
  rw [isStationaryDuelNashEquilibrium_iff]
  exact ⟨hσ₁, hσ₂, fun σ₁' h₁' ↦ h.2.2.1 σ₁'.toStrategy h₁'.toStrategy,
    fun σ₂' h₂' ↦ h.2.2.2 σ₂'.toStrategy h₂'.toStrategy⟩

end Papers.arxiv_2304_05024
