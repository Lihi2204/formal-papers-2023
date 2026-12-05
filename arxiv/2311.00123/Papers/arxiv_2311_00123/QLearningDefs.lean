module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ali Devran Kara and Serdar Yuksel, "Q-Learning for Stochastic Control under General Information
Structures and Non-Markovian Environments", arXiv:2311.00123 (2023),
https://arxiv.org/abs/2311.00123v2. Original paper copyright (c) 2023 Ali Devran Kara and Serdar
Yuksel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Asynchronous Q-Learning Iteration and Discounted Bellman Fixed Point

This module defines the asynchronous Q-learning recursion with harmonic visitation step sizes
and establishes contraction, existence, uniqueness, and greedy-policy optimality for the
discounted Q-Bellman fixed-point equation.

## Main declarations

- `Papers.arxiv_2311_00123.visitCount`,
  `Papers.arxiv_2311_00123.qLearningRate`,
  `Papers.arxiv_2311_00123.qValueMin`,
  `Papers.arxiv_2311_00123.qLearningIter`:
  the asynchronous Q-learning recursion with harmonic visitation step sizes.
- `Papers.arxiv_2311_00123.qBellmanOp`,
  `Papers.arxiv_2311_00123.IsQFixedPoint`,
  `Papers.arxiv_2311_00123.qStar`,
  `Papers.arxiv_2311_00123.qStarValue`,
  `Papers.arxiv_2311_00123.qGreedyPolicy`:
  the discounted Q-Bellman operator, its unique fixed point `Q^*` for `0 ≤ β < 1`, the associated
  optimal value function `V^*`, and greedy policy optimality in `(S, U, C^*, P^*, β)`.

## Source correspondence

Formalizes the Q-learning iteration and Bellman fixed-point equation in Section 2 of Ali Devran
Kara and Serdar Yüksel, *Q-Learning for Stochastic
Control under General Information Structures and Non-Markovian Environments*, `arXiv:2311.00123`
(`NonMarkov_arxiv2.tex`).

## Formalization Notes

None.
-/

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2311_00123

@[expose] public section

/-! ### Section 1: Q-Learning Iteration -/

section Iteration

variable {S U : Type*}

/-- Cumulative visit count to state-action pair `(s, u)` up to and including time `t`. -/
noncomputable def visitCount (Sseq : ℕ → S) (Useq : ℕ → U) (s : S) (u : U) (t : ℕ) : ℕ := by
  classical exact ∑ k ∈ Finset.range (t + 1), if Sseq k = s ∧ Useq k = u then 1 else 0

/-- Definitional unfolding of `visitCount`. -/
theorem visitCount_def (Sseq : ℕ → S) (Useq : ℕ → U) (s : S) (u : U) (t : ℕ) :
    visitCount Sseq Useq s u t =
      by classical exact ∑ k ∈ Finset.range (t + 1), if Sseq k = s ∧ Useq k = u then 1 else 0 :=
  rfl

@[simp, grind =]
theorem visitCount_zero (Sseq : ℕ → S) (Useq : ℕ → U) (s : S) (u : U) :
    visitCount Sseq Useq s u 0 =
      by classical exact if Sseq 0 = s ∧ Useq 0 = u then 1 else 0 := by
  classical
  rw [visitCount_def, Finset.sum_range_one]

@[simp, grind =]
theorem visitCount_succ (Sseq : ℕ → S) (Useq : ℕ → U) (s : S) (u : U) (t : ℕ) :
    visitCount Sseq Useq s u (t + 1) = visitCount Sseq Useq s u t +
      (by classical exact if Sseq (t + 1) = s ∧ Useq (t + 1) = u then 1 else 0) := by
  classical
  rw [visitCount_def, visitCount_def, Finset.sum_range_succ]

/-- `visitCount` is monotone in time. -/
theorem visitCount_mono (Sseq : ℕ → S) (Useq : ℕ → U) (s : S) (u : U) :
    Monotone (visitCount Sseq Useq s u) :=
  monotone_nat_of_le_succ fun t ↦ by rw [visitCount_succ]; exact Nat.le_add_right _ _

/-- Asynchronous harmonic learning rate `(1 + N_t(s, u))⁻¹` at visited pairs and `0` otherwise. -/
noncomputable def qLearningRate (Sseq : ℕ → S) (Useq : ℕ → U) (s : S) (u : U) (t : ℕ) : ℝ := by
  classical
  exact if Sseq t = s ∧ Useq t = u then (1 + (visitCount Sseq Useq s u t : ℝ))⁻¹ else 0

/-- Definitional unfolding of `qLearningRate`. -/
theorem qLearningRate_def (Sseq : ℕ → S) (Useq : ℕ → U) (s : S) (u : U) (t : ℕ) :
    qLearningRate Sseq Useq s u t =
      by classical
        exact if Sseq t = s ∧ Useq t = u then (1 + (visitCount Sseq Useq s u t : ℝ))⁻¹ else 0 :=
  rfl

@[simp, grind =]
theorem qLearningRate_of_eq (Sseq : ℕ → S) (Useq : ℕ → U) {s : S} {u : U} {t : ℕ}
    (hs : Sseq t = s) (hu : Useq t = u) :
    qLearningRate Sseq Useq s u t = (1 + (visitCount Sseq Useq s u t : ℝ))⁻¹ := by
  classical simp [qLearningRate, hs, hu]

@[simp, grind =]
theorem qLearningRate_of_ne (Sseq : ℕ → S) (Useq : ℕ → U) {s : S} {u : U} {t : ℕ}
    (h : ¬(Sseq t = s ∧ Useq t = u)) :
    qLearningRate Sseq Useq s u t = 0 := by classical simp [qLearningRate, h]

/-- `qLearningRate` is always nonnegative. -/
theorem qLearningRate_nonneg (Sseq : ℕ → S) (Useq : ℕ → U) (s : S) (u : U) (t : ℕ) :
    0 ≤ qLearningRate Sseq Useq s u t := by
  classical rw [qLearningRate_def]; split_ifs <;> [positivity; exact le_rfl]

/-- `qLearningRate` is always at most `1`. -/
theorem qLearningRate_le_one (Sseq : ℕ → S) (Useq : ℕ → U) (s : S) (u : U) (t : ℕ) :
    qLearningRate Sseq Useq s u t ≤ 1 := by
  classical
  rw [qLearningRate_def]; split_ifs
  · exact inv_le_one_of_one_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) (visitCount Sseq Useq s u t)])
  · exact zero_le_one

/-- Minimum of a Q-function over the finite nonempty action space `U`. -/
def qValueMin [Fintype U] [Nonempty U] (Q : S → U → ℝ) (s : S) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun u ↦ Q s u)

/-- Definitional unfolding of `qValueMin`. -/
theorem qValueMin_def [Fintype U] [Nonempty U] (Q : S → U → ℝ) (s : S) :
    qValueMin Q s = Finset.univ.inf' Finset.univ_nonempty (fun u ↦ Q s u) :=
  rfl

/-- `qValueMin Q s` is a lower bound for `Q s u` at every action `u`. -/
theorem qValueMin_le [Fintype U] [Nonempty U] (Q : S → U → ℝ) (s : S) (u : U) :
    qValueMin Q s ≤ Q s u :=
  Finset.inf'_le (fun v ↦ Q s v) (Finset.mem_univ u)

/-- Every lower bound on `Q s u` across all actions `u` bounds `qValueMin Q s`. -/
theorem le_qValueMin [Fintype U] [Nonempty U] {Q : S → U → ℝ} {s : S} {c : ℝ}
    (h : ∀ u, c ≤ Q s u) : c ≤ qValueMin Q s :=
  Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ h u

/-- `qValueMin` is attained at some action `u : U`. -/
theorem exists_qValueMin_eq [Fintype U] [Nonempty U] (Q : S → U → ℝ) (s : S) :
    ∃ u : U, qValueMin Q s = Q s u :=
  let ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun u ↦ Q s u)
  ⟨u, hu⟩

/-- Non-expansiveness of `qValueMin` in the supremum distance over actions. -/
theorem abs_qValueMin_sub_le [Fintype U] [Nonempty U] (Q₁ Q₂ : S → U → ℝ) (s : S) {M : ℝ}
    (hM : ∀ u, |Q₁ s u - Q₂ s u| ≤ M) :
    |qValueMin Q₁ s - qValueMin Q₂ s| ≤ M := by
  rw [abs_sub_le_iff]; constructor
  · obtain ⟨u, hu⟩ := exists_qValueMin_eq Q₂ s
    linarith [hu, qValueMin_le Q₁ s u, (abs_sub_le_iff.mp (hM u)).1]
  · obtain ⟨u, hu⟩ := exists_qValueMin_eq Q₁ s
    linarith [hu, qValueMin_le Q₂ s u, (abs_sub_le_iff.mp (hM u)).2]

/-- Asynchronous Q-learning iteration `Q_t(s, u)`. -/
def qLearningIter [Fintype U] [Nonempty U] (Sseq : ℕ → S) (Useq : ℕ → U) (Cseq : ℕ → ℝ) (β : ℝ)
    (α : ℕ → S → U → ℝ) (Q₀ : S → U → ℝ) : ℕ → S → U → ℝ
  | 0 => Q₀
  | t + 1 => fun s u ↦
      let Q := qLearningIter Sseq Useq Cseq β α Q₀ t
      (1 - α t s u) * Q s u + α t s u * (Cseq t + β * qValueMin Q (Sseq (t + 1)))

/-- Definitional unfolding of `qLearningIter`. -/
theorem qLearningIter_def [Fintype U] [Nonempty U] (Sseq : ℕ → S) (Useq : ℕ → U) (Cseq : ℕ → ℝ)
    (β : ℝ) (α : ℕ → S → U → ℝ) (Q₀ : S → U → ℝ) (t : ℕ) :
    qLearningIter Sseq Useq Cseq β α Q₀ t =
      match t with
      | 0 => Q₀
      | k + 1 => fun s u ↦
          let Q := qLearningIter Sseq Useq Cseq β α Q₀ k
          (1 - α k s u) * Q s u + α k s u * (Cseq k + β * qValueMin Q (Sseq (k + 1))) := by
  cases t <;> rfl

@[simp, grind =]
theorem qLearningIter_zero [Fintype U] [Nonempty U] (Sseq : ℕ → S) (Useq : ℕ → U) (Cseq : ℕ → ℝ)
    (β : ℝ) (α : ℕ → S → U → ℝ) (Q₀ : S → U → ℝ) :
    qLearningIter Sseq Useq Cseq β α Q₀ 0 = Q₀ := rfl

@[simp, grind =]
theorem qLearningIter_succ [Fintype U] [Nonempty U] (Sseq : ℕ → S) (Useq : ℕ → U) (Cseq : ℕ → ℝ)
    (β : ℝ) (α : ℕ → S → U → ℝ) (Q₀ : S → U → ℝ) (t : ℕ) (s : S) (u : U) :
    qLearningIter Sseq Useq Cseq β α Q₀ (t + 1) s u =
      (1 - α t s u) * qLearningIter Sseq Useq Cseq β α Q₀ t s u +
        α t s u *
          (Cseq t + β * qValueMin (qLearningIter Sseq Useq Cseq β α Q₀ t) (Sseq (t + 1))) := rfl

end Iteration

/-! ### Section 2: Bellman Fixed-Point Operator and Finite MDP Optimality -/

section Bellman

variable {S U : Type*}

private lemma pmf_sum_toReal_eq_one [Fintype S] (p : PMF S) : ∑ s : S, (p s).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun s _ ↦ p.apply_ne_top s), ← tsum_fintype (L := .unconditional S),
    p.tsum_coe, ENNReal.toReal_one]

/-- The discounted Q-Bellman operator associated with cost `Cstar` and transition kernel `Pstar`. -/
noncomputable def qBellmanOp [Fintype S] [Fintype U] [Nonempty U] (Cstar : S → U → ℝ)
    (Pstar : S → U → PMF S) (β : ℝ) (Q : S → U → ℝ) (s : S) (u : U) : ℝ :=
  Cstar s u + β * ∑ s₁ : S, qValueMin Q s₁ * (Pstar s u s₁).toReal

/-- Definitional unfolding of `qBellmanOp`. -/
theorem qBellmanOp_def [Fintype S] [Fintype U] [Nonempty U] (Cstar : S → U → ℝ)
    (Pstar : S → U → PMF S) (β : ℝ) (Q : S → U → ℝ) (s : S) (u : U) :
    qBellmanOp Cstar Pstar β Q s u =
      Cstar s u + β * ∑ s₁ : S, qValueMin Q s₁ * (Pstar s u s₁).toReal :=
  rfl

/-- Predicate stating that `Q` is a fixed point of the discounted Q-Bellman operator. -/
def IsQFixedPoint [Fintype S] [Fintype U] [Nonempty U] (Cstar : S → U → ℝ)
    (Pstar : S → U → PMF S) (β : ℝ) (Q : S → U → ℝ) : Prop :=
  ∀ s u, Q s u = qBellmanOp Cstar Pstar β Q s u

@[simp, grind =]
theorem isQFixedPoint_iff [Fintype S] [Fintype U] [Nonempty U] (Cstar : S → U → ℝ)
    (Pstar : S → U → PMF S) (β : ℝ) (Q : S → U → ℝ) :
    IsQFixedPoint Cstar Pstar β Q ↔ ∀ s u, Q s u = qBellmanOp Cstar Pstar β Q s u :=
  Iff.rfl

/-- Pointwise `β`-contraction bound for `qBellmanOp` in the supremum distance on `S × U`. -/
theorem abs_qBellmanOp_sub_le [Fintype S] [Fintype U] [Nonempty U] (Cstar : S → U → ℝ)
    (Pstar : S → U → PMF S) {β : ℝ} (hβ₀ : 0 ≤ β) (Q₁ Q₂ : S → U → ℝ) {M : ℝ}
    (hM : ∀ s u, |Q₁ s u - Q₂ s u| ≤ M) (s : S) (u : U) :
    |qBellmanOp Cstar Pstar β Q₁ s u - qBellmanOp Cstar Pstar β Q₂ s u| ≤ β * M := by
  have hdiff :
      qBellmanOp Cstar Pstar β Q₁ s u - qBellmanOp Cstar Pstar β Q₂ s u =
        β * ∑ s₁ : S, (qValueMin Q₁ s₁ - qValueMin Q₂ s₁) * (Pstar s u s₁).toReal := by
    simp only [qBellmanOp, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← sub_mul]
  rw [hdiff, abs_mul, abs_of_nonneg hβ₀]
  refine mul_le_mul_of_nonneg_left ?_ hβ₀
  calc
    |∑ s₁ : S, (qValueMin Q₁ s₁ - qValueMin Q₂ s₁) * (Pstar s u s₁).toReal|
        ≤ ∑ s₁ : S, |(qValueMin Q₁ s₁ - qValueMin Q₂ s₁) * (Pstar s u s₁).toReal| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s₁ : S, |qValueMin Q₁ s₁ - qValueMin Q₂ s₁| * (Pstar s u s₁).toReal :=
          Finset.sum_congr rfl fun s₁ _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ s₁ : S, M * (Pstar s u s₁).toReal :=
          Finset.sum_le_sum fun s₁ _ ↦ mul_le_mul_of_nonneg_right
            (abs_qValueMin_sub_le Q₁ Q₂ s₁ (hM s₁)) ENNReal.toReal_nonneg
    _ = M * ∑ s₁ : S, (Pstar s u s₁).toReal := (Finset.mul_sum _ _ _).symm
    _ = M := by rw [pmf_sum_toReal_eq_one, mul_one]

/-- The uncurried Q-Bellman operator on `S × U → ℝ` is a `β`-contraction in the sup metric. -/
theorem contractingWith_qBellmanOp [Fintype S] [Fintype U] [Nonempty U] (Cstar : S → U → ℝ)
    (Pstar : S → U → PMF S) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ContractingWith (⟨β, hβ₀⟩ : ℝ≥0) (fun Q : S × U → ℝ ↦
      Function.uncurry (qBellmanOp Cstar Pstar β (Function.curry Q))) := by
  refine ⟨by exact_mod_cast hβ₁, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩
  change dist (Function.uncurry (qBellmanOp Cstar Pstar β (Function.curry Q₁)))
      (Function.uncurry (qBellmanOp Cstar Pstar β (Function.curry Q₂))) ≤ β * dist Q₁ Q₂
  rw [dist_pi_le_iff (mul_nonneg hβ₀ dist_nonneg)]; intro ⟨s, u⟩; rw [Real.dist_eq]
  refine abs_qBellmanOp_sub_le Cstar Pstar hβ₀ (Function.curry Q₁) (Function.curry Q₂)
    (fun s' u' ↦ ?_) s u
  simpa [Real.dist_eq] using dist_le_pi_dist Q₁ Q₂ (s', u')

/-- The unique fixed point `Q^*` of `qBellmanOp` for `0 ≤ β < 1`. -/
noncomputable def qStar [Fintype S] [Fintype U] [Nonempty U] (Cstar : S → U → ℝ)
    (Pstar : S → U → PMF S) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) : S → U → ℝ :=
  Function.curry ((contractingWith_qBellmanOp Cstar Pstar hβ₀ hβ₁).fixedPoint _)

/-- `qStar` satisfies the discounted Q-Bellman fixed-point equation. -/
theorem isQFixedPoint_qStar [Fintype S] [Fintype U] [Nonempty U] (Cstar : S → U → ℝ)
    (Pstar : S → U → PMF S) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    IsQFixedPoint Cstar Pstar β (qStar Cstar Pstar hβ₀ hβ₁) := fun s u ↦ by
  have hsu := congr_fun (contractingWith_qBellmanOp Cstar Pstar hβ₀ hβ₁).fixedPoint_isFixedPt (s, u)
  change qBellmanOp Cstar Pstar β (qStar Cstar Pstar hβ₀ hβ₁) s u =
    qStar Cstar Pstar hβ₀ hβ₁ s u at hsu
  exact hsu.symm

/-- Functional fixed-point identity `qBellmanOp Cstar Pstar β (qStar ...) = qStar ...`. -/
theorem qBellmanOp_qStar [Fintype S] [Fintype U] [Nonempty U] (Cstar : S → U → ℝ)
    (Pstar : S → U → PMF S) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    qBellmanOp Cstar Pstar β (qStar Cstar Pstar hβ₀ hβ₁) = qStar Cstar Pstar hβ₀ hβ₁ :=
  funext fun s ↦ funext fun u ↦ (isQFixedPoint_qStar Cstar Pstar hβ₀ hβ₁ s u).symm

/-- Uniqueness of the fixed point of `qBellmanOp` for `0 ≤ β < 1`. -/
theorem eq_qStar_of_isQFixedPoint [Fintype S] [Fintype U] [Nonempty U] (Cstar : S → U → ℝ)
    (Pstar : S → U → PMF S) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {Q : S → U → ℝ}
    (hQ : IsQFixedPoint Cstar Pstar β Q) : Q = qStar Cstar Pstar hβ₀ hβ₁ := by
  have hfix : Function.IsFixedPt
      (fun R : S × U → ℝ ↦ Function.uncurry (qBellmanOp Cstar Pstar β (Function.curry R)))
      (Function.uncurry Q) := funext fun ⟨s, u⟩ ↦ (hQ s u).symm
  have heq := (contractingWith_qBellmanOp Cstar Pstar hβ₀ hβ₁).fixedPoint_unique hfix
  funext s u; exact congr_fun heq (s, u)

/-- Optimal discounted value function `V^*(s) = min_u Q^*(s, u)`. -/
noncomputable def qStarValue [Fintype S] [Fintype U] [Nonempty U] (Cstar : S → U → ℝ)
    (Pstar : S → U → PMF S) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (s : S) : ℝ :=
  qValueMin (qStar Cstar Pstar hβ₀ hβ₁) s

/-- Definitional unfolding of `qStarValue`. -/
theorem qStarValue_def [Fintype S] [Fintype U] [Nonempty U] (Cstar : S → U → ℝ)
    (Pstar : S → U → PMF S) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (s : S) :
    qStarValue Cstar Pstar hβ₀ hβ₁ s = qValueMin (qStar Cstar Pstar hβ₀ hβ₁) s := rfl

/-- Greedy stationary policy selecting an action attaining `qValueMin Q s`. -/
noncomputable def qGreedyPolicy [Fintype U] [Nonempty U] (Q : S → U → ℝ) (s : S) : U :=
  (exists_qValueMin_eq Q s).choose

/-- `qGreedyPolicy Q` attains the action minimum of `Q` at every state `s`. -/
theorem qGreedyPolicy_spec [Fintype U] [Nonempty U] (Q : S → U → ℝ) (s : S) :
    Q s (qGreedyPolicy Q s) = qValueMin Q s :=
  (exists_qValueMin_eq Q s).choose_spec.symm

/-- Policy evaluation Bellman operator `T_π V(s) = C(s, π(s)) + β ∑_{s₁} V(s₁) P(s₁ | s, π(s))`. -/
noncomputable def finiteMdpPolicyOp [Fintype S] (Cstar : S → U → ℝ) (Pstar : S → U → PMF S) (β : ℝ)
    (π : S → U) (V : S → ℝ) (s : S) : ℝ :=
  Cstar s (π s) + β * ∑ s₁ : S, V s₁ * (Pstar s (π s) s₁).toReal

/-- Definitional unfolding of `finiteMdpPolicyOp`. -/
theorem finiteMdpPolicyOp_def [Fintype S] (Cstar : S → U → ℝ) (Pstar : S → U → PMF S) (β : ℝ)
    (π : S → U) (V : S → ℝ) (s : S) :
    finiteMdpPolicyOp Cstar Pstar β π V s =
      Cstar s (π s) + β * ∑ s₁ : S, V s₁ * (Pstar s (π s) s₁).toReal := rfl

/-- `finiteMdpPolicyOp` is a `β`-contraction in the supremum metric on `S → ℝ`. -/
theorem contractingWith_finiteMdpPolicyOp [Fintype S] (Cstar : S → U → ℝ) (Pstar : S → U → PMF S)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (π : S → U) :
    ContractingWith (⟨β, hβ₀⟩ : ℝ≥0) (finiteMdpPolicyOp Cstar Pstar β π) := by
  refine ⟨by exact_mod_cast hβ₁, LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ ?_⟩
  change dist (finiteMdpPolicyOp Cstar Pstar β π V₁) (finiteMdpPolicyOp Cstar Pstar β π V₂) ≤
    β * dist V₁ V₂
  rw [dist_pi_le_iff (mul_nonneg hβ₀ dist_nonneg)]; intro s; rw [Real.dist_eq]
  have hdiff : finiteMdpPolicyOp Cstar Pstar β π V₁ s - finiteMdpPolicyOp Cstar Pstar β π V₂ s =
      β * ∑ s₁ : S, (V₁ s₁ - V₂ s₁) * (Pstar s (π s) s₁).toReal := by
    simp only [finiteMdpPolicyOp, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib,
      ← sub_mul]
  rw [hdiff, abs_mul, abs_of_nonneg hβ₀]
  refine mul_le_mul_of_nonneg_left ?_ hβ₀
  calc
    |∑ s₁ : S, (V₁ s₁ - V₂ s₁) * (Pstar s (π s) s₁).toReal|
        ≤ ∑ s₁ : S, |(V₁ s₁ - V₂ s₁) * (Pstar s (π s) s₁).toReal| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s₁ : S, |V₁ s₁ - V₂ s₁| * (Pstar s (π s) s₁).toReal :=
          Finset.sum_congr rfl fun s₁ _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ s₁ : S, dist V₁ V₂ * (Pstar s (π s) s₁).toReal :=
          Finset.sum_le_sum fun s₁ _ ↦ mul_le_mul_of_nonneg_right
            (by simpa [Real.dist_eq] using dist_le_pi_dist V₁ V₂ s₁) ENNReal.toReal_nonneg
    _ = dist V₁ V₂ * ∑ s₁ : S, (Pstar s (π s) s₁).toReal := (Finset.mul_sum _ _ _).symm
    _ = dist V₁ V₂ := by rw [pmf_sum_toReal_eq_one, mul_one]

/-- Infinite-horizon discounted cost value `J_π(s)` of a stationary policy `π : S → U`
in the finite MDP `(S, U, Cstar, Pstar, β)`. -/
noncomputable def finiteMdpPolicyValue [Fintype S] (Cstar : S → U → ℝ) (Pstar : S → U → PMF S)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (π : S → U) : S → ℝ :=
  (contractingWith_finiteMdpPolicyOp Cstar Pstar hβ₀ hβ₁ π).fixedPoint _

/-- `finiteMdpPolicyValue` satisfies the policy evaluation Bellman equation. -/
theorem finiteMdpPolicyOp_policyValue [Fintype S] (Cstar : S → U → ℝ) (Pstar : S → U → PMF S)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (π : S → U) :
    finiteMdpPolicyOp Cstar Pstar β π (finiteMdpPolicyValue Cstar Pstar hβ₀ hβ₁ π) =
      finiteMdpPolicyValue Cstar Pstar hβ₀ hβ₁ π :=
  (contractingWith_finiteMdpPolicyOp Cstar Pstar hβ₀ hβ₁ π).fixedPoint_isFixedPt

/-- Uniqueness of the solution to the policy evaluation Bellman equation. -/
theorem eq_finiteMdpPolicyValue [Fintype S] (Cstar : S → U → ℝ) (Pstar : S → U → PMF S) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (π : S → U) {V : S → ℝ}
    (hV : finiteMdpPolicyOp Cstar Pstar β π V = V) :
    V = finiteMdpPolicyValue Cstar Pstar hβ₀ hβ₁ π :=
  (contractingWith_finiteMdpPolicyOp Cstar Pstar hβ₀ hβ₁ π).fixedPoint_unique hV

/-- `qStarValue` lower bounds the discounted cost of every stationary policy `π`. -/
theorem qStarValue_le_finiteMdpPolicyValue [Fintype S] [Nonempty S] [Fintype U] [Nonempty U]
    (Cstar : S → U → ℝ) (Pstar : S → U → PMF S) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (π : S → U) (s : S) :
    qStarValue Cstar Pstar hβ₀ hβ₁ s ≤ finiteMdpPolicyValue Cstar Pstar hβ₀ hβ₁ π s := by
  let Vstar := qStarValue Cstar Pstar hβ₀ hβ₁
  let Vpi := finiteMdpPolicyValue Cstar Pstar hβ₀ hβ₁ π
  let D := Finset.univ.sup' Finset.univ_nonempty (fun x : S ↦ Vstar x - Vpi x)
  have hD_le : ∀ x, Vstar x - Vpi x ≤ D := fun x ↦
    Finset.le_sup' (fun y : S ↦ Vstar y - Vpi y) (Finset.mem_univ x)
  have hstep : ∀ x, Vstar x - Vpi x ≤ β * D := fun x ↦ by
    have hVstar_le : Vstar x ≤ finiteMdpPolicyOp Cstar Pstar β π Vstar x := by
      have h1 : Vstar x ≤ qStar Cstar Pstar hβ₀ hβ₁ x (π x) := qValueMin_le _ x (π x)
      rw [isQFixedPoint_qStar Cstar Pstar hβ₀ hβ₁ x (π x), qBellmanOp_def] at h1; exact h1
    have hVpi_eq : Vpi x = finiteMdpPolicyOp Cstar Pstar β π Vpi x :=
      (congr_fun (finiteMdpPolicyOp_policyValue Cstar Pstar hβ₀ hβ₁ π) x).symm
    calc
      Vstar x - Vpi x ≤ finiteMdpPolicyOp Cstar Pstar β π Vstar x -
          finiteMdpPolicyOp Cstar Pstar β π Vpi x := by linarith
      _ = β * ∑ s₁ : S, (Vstar s₁ - Vpi s₁) * (Pstar x (π x) s₁).toReal := by
          simp only [finiteMdpPolicyOp, add_sub_add_left_eq_sub, ← mul_sub,
            ← Finset.sum_sub_distrib, ← sub_mul]
      _ ≤ β * ∑ s₁ : S, D * (Pstar x (π x) s₁).toReal :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s₁ _ ↦
            mul_le_mul_of_nonneg_right (hD_le s₁) ENNReal.toReal_nonneg) hβ₀
      _ = β * D := by rw [← Finset.mul_sum, pmf_sum_toReal_eq_one, mul_one]
  have hD_le_βD : D ≤ β * D := Finset.sup'_le _ _ fun x _ ↦ hstep x
  have hD_nonpos : D ≤ 0 := by nlinarith
  linarith [hD_le s]

/-- The greedy policy for `qStar` attains the optimal discounted cost `qStarValue`. -/
theorem finiteMdpPolicyValue_qGreedyPolicy [Fintype S] [Fintype U] [Nonempty U]
    (Cstar : S → U → ℝ) (Pstar : S → U → PMF S) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    finiteMdpPolicyValue Cstar Pstar hβ₀ hβ₁ (qGreedyPolicy (qStar Cstar Pstar hβ₀ hβ₁)) =
      qStarValue Cstar Pstar hβ₀ hβ₁ := by
  symm; refine eq_finiteMdpPolicyValue Cstar Pstar hβ₀ hβ₁ _ (funext fun s ↦ ?_)
  have hfix := isQFixedPoint_qStar Cstar Pstar hβ₀ hβ₁ s
    (qGreedyPolicy (qStar Cstar Pstar hβ₀ hβ₁) s)
  rw [qGreedyPolicy_spec (qStar Cstar Pstar hβ₀ hβ₁) s] at hfix; exact hfix.symm

/-- `qStarValue` is the exact minimum discounted cost over all stationary policies `π : S → U`. -/
theorem isLeast_qStarValue_finiteMdpPolicyValue [Fintype S] [Nonempty S] [Fintype U] [Nonempty U]
    (Cstar : S → U → ℝ) (Pstar : S → U → PMF S) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (s : S) :
    IsLeast {v : ℝ | ∃ π : S → U, v = finiteMdpPolicyValue Cstar Pstar hβ₀ hβ₁ π s}
      (qStarValue Cstar Pstar hβ₀ hβ₁ s) :=
  ⟨⟨qGreedyPolicy (qStar Cstar Pstar hβ₀ hβ₁),
    (congr_fun (finiteMdpPolicyValue_qGreedyPolicy Cstar Pstar hβ₀ hβ₁) s).symm⟩,
    fun _ ⟨π, hπ⟩ ↦ hπ ▸ qStarValue_le_finiteMdpPolicyValue Cstar Pstar hβ₀ hβ₁ π s⟩

end Bellman

end

end Papers.arxiv_2311_00123
