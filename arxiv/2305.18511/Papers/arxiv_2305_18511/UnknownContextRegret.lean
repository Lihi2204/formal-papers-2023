module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyra Gan, Esmaeil Keyvanshokooh, Xueqing
   Liu, Susan Murphy, "Contextual Bandits with Budgeted Information Reveal", arXiv:2305.18511
   (v1), https://arxiv.org/abs/2305.18511. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18511.UnknownContextBandit
import Mathlib.Algebra.BigOperators.Fin

/-!
# Contextual Bandits with Budgeted Information Reveal: Unknown-Context Regret Analysis

This module formalizes the bandit learning loss decomposition and repaired expectation regret
bound for Algorithm E.2 (`alg:learning-reward-context`, `proof_with_learing_context.tex`;
Proposition 3, `thm:bandit_context_learning`, `UCB.tex`) from `arXiv:2305.18511v1` when both
the reward parameter `θ_*` and the latent context distribution `p^*` are unknown, under standard
Lean axioms.

## Main declarations
- `alg4OptPart`, `alg4LearnPrincipalPart`, `alg4LearnContextBias`, `alg4BanditLoss`:
  bandit learning loss and its exact three-way decomposition (`alg4BanditLoss_eq_decomp`,
  `alg4BanditLoss_eq_argmax`).
- `alg4CovariateMismatch`, `alg4ZetaSum`: unrevealed covariate-mismatch potential and total
  empirical-Bernstein context radius sum.
- `alg4_learn_principal_integral_le`: conditional-expectation bound on the principal learning
  constraint part via Algorithm E.2's primal-dual feasibility invariant.
- `alg4_pathwise_on_good_event`: pathwise bound on the joint `1 - 3δ` concentration event
  (combining Proposition D.2, `prop:concentration`, and Lemma E.2, `lemma:Cont-distr`).
- `alg4_bandit_context_learning_loss_le`: unconditional expected bandit learning loss bound for
  Algorithm E.2 (Proposition 3, `thm:bandit_context_learning`).

## Source correspondence
- Compiled source `arXiv:2305.18511v1`:
  - Section 5 (`UCB.tex`), Proposition 3 (`thm:bandit_context_learning`).
  - Appendix D (`proofs.tex`), Proposition D.2 (`prop:concentration`).
  - Appendix E (`proof_with_learing_context.tex`), Algorithm E.2 (`alg:learning-reward-context`)
    and Lemma E.2 (`lemma:Cont-distr`).

## Formalization Notes
- In Proposition 3 (`thm:bandit_context_learning`, `UCB.tex`, `arXiv:2305.18511v1`), the bound on
  `alg4OptPart + alg4LearnContextBias` tracks `2 * alg3Gamma * alg4CovariateMismatch` when
  replacing `barPhi (tildeA_t)` by realized covariates `phi (S_t, A_t)` in `alg4TildeV`, merges
  `O_t + (1 - O_t) = 1` in the elliptical potential bound, retains `(6 + 4 * γ) * W * L` on
  `alg4ZetaSum` from `|p̃^t_k - p^*_k| ≤ 2 ζ_{t,k}` and `‖θ̃_t‖ ≤ (1 + 2 γ) W`, and adds
  `3 * (1 + 2 * W * L) * T * δ` from the failure event `(alg4GoodEvent)ᶜ` in expectation.
-/

public section

namespace Papers.arxiv_2305_18511

open Filter MeasureTheory Set
open scoped BigOperators Matrix ProbabilityTheory RealInnerProductSpace

/-! ### 1. Loss Decomposition and Auxiliary Quantities -/

section LossDefinitions

variable {Ω : Type*} {K A d : ℕ} [NeZero K] [NeZero A] (M : LinearContextualBandit K A d)
  (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ) (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ)

/-- Optimistic-estimation loss part of Algorithm E.2's bandit learning loss. -/
noncomputable def alg4OptPart (ω : Ω) : ℝ :=
  ∑ t : Fin T, (M.uStar (S t.1 ω) -
      inner ℝ M.thetaStar (M.phi (S t.1 ω) (alg4TildePrimePair M T B W δ beta0 S O η t.1 ω).1)) *
      O t.1 ω +
    ∑ t : Fin T, (M.vStar -
      inner ℝ M.thetaStar (M.barPhi (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1)) *
      (1 - O t.1 ω)

theorem alg4OptPart_def (ω : Ω) :
    alg4OptPart M T B W δ beta0 S O η ω =
      ∑ t : Fin T, (M.uStar (S t.1 ω) - inner ℝ M.thetaStar
          (M.phi (S t.1 ω) (alg4TildePrimePair M T B W δ beta0 S O η t.1 ω).1)) *
          O t.1 ω +
        ∑ t : Fin T, (M.vStar -
          inner ℝ M.thetaStar (M.barPhi (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1)) *
          (1 - O t.1 ω) := by rfl

/-- Empirical-distribution principal learning-constraint part of Algorithm E.2's bandit loss. -/
noncomputable def alg4LearnPrincipalPart (ω : Ω) : ℝ :=
  ∑ t : Fin T, inner ℝ M.thetaStar (∑ k, (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2 k •
      (M.phi k (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 -
        M.phi k (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1)) *
    (1 - O t.1 ω)

theorem alg4LearnPrincipalPart_def (ω : Ω) :
    alg4LearnPrincipalPart M T B W δ beta0 S O η ω =
      ∑ t : Fin T, inner ℝ M.thetaStar (∑ k, (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2 k •
          (M.phi k (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 -
            M.phi k (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1)) *
        (1 - O t.1 ω) := by rfl

/-- Context-estimation bias part of Algorithm E.2's action-disagreement loss. -/
noncomputable def alg4LearnContextBias (ω : Ω) : ℝ :=
  ∑ t : Fin T, inner ℝ M.thetaStar (∑ k,
      (M.pStar k - (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2 k) •
        (M.phi k (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 -
          M.phi k (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1)) *
    (1 - O t.1 ω)

theorem alg4LearnContextBias_def (ω : Ω) :
    alg4LearnContextBias M T B W δ beta0 S O η ω =
      ∑ t : Fin T, inner ℝ M.thetaStar (∑ k,
          (M.pStar k - (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2 k) •
            (M.phi k (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 -
              M.phi k (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1)) *
        (1 - O t.1 ω) := by rfl

/-- Pathwise bandit learning loss `BLL_T` of Algorithm E.2 against `u^*` and `v^*`. -/
noncomputable def alg4BanditLoss (ω : Ω) : ℝ :=
  ∑ t : Fin T, (M.uStar (S t.1 ω) -
      inner ℝ M.thetaStar (M.phi (S t.1 ω) (alg4TildePrimePair M T B W δ beta0 S O η t.1 ω).1)) *
      O t.1 ω +
    ∑ t : Fin T, (M.vStar -
      inner ℝ M.thetaStar (M.barPhi (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1)) *
      (1 - O t.1 ω)

theorem alg4BanditLoss_def (ω : Ω) :
    alg4BanditLoss M T B W δ beta0 S O η ω =
      ∑ t : Fin T, (M.uStar (S t.1 ω) - inner ℝ M.thetaStar
          (M.phi (S t.1 ω) (alg4TildePrimePair M T B W δ beta0 S O η t.1 ω).1)) *
          O t.1 ω +
        ∑ t : Fin T, (M.vStar -
          inner ℝ M.thetaStar (M.barPhi (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1)) *
          (1 - O t.1 ω) := by rfl

/-- Exact three-way decomposition of `alg4BanditLoss` into optimistic, principal learning, and
context-estimation bias components. -/
theorem alg4BanditLoss_eq_decomp (ω : Ω) :
    alg4BanditLoss M T B W δ beta0 S O η ω =
      alg4OptPart M T B W δ beta0 S O η ω + alg4LearnPrincipalPart M T B W δ beta0 S O η ω +
        alg4LearnContextBias M T B W δ beta0 S O η ω := by
  rw [alg4BanditLoss_def, alg4OptPart_def, alg4LearnPrincipalPart_def, alg4LearnContextBias_def]
  have hsum : ∀ t : Fin T,
      (M.vStar - inner ℝ M.thetaStar (M.barPhi (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1)) *
          (1 - O t.1 ω) =
        (M.vStar - inner ℝ M.thetaStar
            (M.barPhi (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω) +
          inner ℝ M.thetaStar (∑ k, (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2 k •
            (M.phi k (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 -
              M.phi k (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω) +
          inner ℝ M.thetaStar (∑ k,
            (M.pStar k - (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2 k) •
              (M.phi k (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 -
                M.phi k (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1)) *
            (1 - O t.1 ω) := by
    intro t
    set a₁ := (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1
    set a₂ := (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1
    set pTilde := (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2
    have hsplit : (∑ k, pTilde k • (M.phi k a₁ - M.phi k a₂)) +
        ∑ k, (M.pStar k - pTilde k) • (M.phi k a₁ - M.phi k a₂) =
        M.barPhi a₁ - M.barPhi a₂ := by
      rw [← Finset.sum_add_distrib]
      simp_rw [← add_smul, add_sub_cancel, LinearContextualBandit.barPhi_def, smul_sub,
        Finset.sum_sub_distrib]
    have hinn : inner ℝ M.thetaStar (M.barPhi a₁) - inner ℝ M.thetaStar (M.barPhi a₂) =
        inner ℝ M.thetaStar (∑ k, pTilde k • (M.phi k a₁ - M.phi k a₂)) +
          inner ℝ M.thetaStar (∑ k, (M.pStar k - pTilde k) • (M.phi k a₁ - M.phi k a₂)) := by
      rw [← inner_add_right, hsplit, inner_sub_right]
    have hterm : M.vStar - inner ℝ M.thetaStar (M.barPhi a₂) =
        (M.vStar - inner ℝ M.thetaStar (M.barPhi a₁)) +
          inner ℝ M.thetaStar (∑ k, pTilde k • (M.phi k a₁ - M.phi k a₂)) +
          inner ℝ M.thetaStar (∑ k, (M.pStar k - pTilde k) • (M.phi k a₁ - M.phi k a₂)) := by
      linarith
    rw [show M.vStar - inner ℝ M.thetaStar (M.barPhi a₂) =
        (M.vStar - inner ℝ M.thetaStar (M.barPhi a₁)) +
          inner ℝ M.thetaStar (∑ k, pTilde k • (M.phi k a₁ - M.phi k a₂)) +
          inner ℝ M.thetaStar (∑ k, (M.pStar k - pTilde k) • (M.phi k a₁ - M.phi k a₂))
        from hterm]
    ring
  rw [Finset.sum_congr rfl fun t _ ↦ hsum t]
  simp_rw [Finset.sum_add_distrib]
  ring

/-- Equivalence of `alg4BanditLoss` with any realization of optimal clairvoyant actions
`A^*_t` and `A^*`. -/
theorem alg4BanditLoss_eq_argmax (ω : Ω) (AStar_t : Fin T → Fin A) (AStar : Fin A)
    (hAt : ∀ t, inner ℝ M.thetaStar (M.phi (S t.1 ω) (AStar_t t)) = M.uStar (S t.1 ω))
    (hA : inner ℝ M.thetaStar (M.barPhi AStar) = M.vStar) :
    alg4BanditLoss M T B W δ beta0 S O η ω =
      ∑ t : Fin T, inner ℝ (M.phi (S t.1 ω) (AStar_t t) -
          M.phi (S t.1 ω) (alg4TildePrimePair M T B W δ beta0 S O η t.1 ω).1) M.thetaStar *
          O t.1 ω +
        ∑ t : Fin T, inner ℝ (M.barPhi AStar -
          M.barPhi (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1) M.thetaStar *
          (1 - O t.1 ω) := by
  rw [alg4BanditLoss_def]
  congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← hAt t, ← inner_sub_right, real_inner_comm]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← hA, ← inner_sub_right, real_inner_comm]

/-- Unrevealed covariate mismatch potential `∑ (1 - O_t) min(1, ‖φ̄(Ã_t) - φ(S_t, A_t)‖_{Ṽ_t⁻¹})`
for Algorithm E.2. -/
noncomputable def alg4CovariateMismatch (ω : Ω) : ℝ :=
  ∑ t : Fin T, (1 - O t.1 ω) * min 1 (Matrix.quadNorm (alg4TildeV M T B W δ beta0 S O η t.1 ω)⁻¹
    (M.barPhi (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 -
      M.phi (S t.1 ω) (alg4Action M T B W δ beta0 S O η t.1 ω)))

theorem alg4CovariateMismatch_def (ω : Ω) :
    alg4CovariateMismatch M T B W δ beta0 S O η ω =
      ∑ t : Fin T, (1 - O t.1 ω) * min 1
        (Matrix.quadNorm (alg4TildeV M T B W δ beta0 S O η t.1 ω)⁻¹
          (M.barPhi (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 -
            M.phi (S t.1 ω) (alg4Action M T B W δ beta0 S O η t.1 ω))) := by rfl

end LossDefinitions

/-- Total empirical-Bernstein context confidence radius sum `∑_{t < T} ∑_k ζ_{t,k}`. -/
noncomputable def alg4ZetaSum {Ω : Type*} {K A d : ℕ} [NeZero K]
    (M : LinearContextualBandit K A d) (T : ℕ) (δ : ℝ) (S : ℕ → Ω → Fin K) (ω : Ω) : ℝ :=
  ∑ t : Fin T, ∑ k : Fin K, alg4Zeta M T δ S t.1 ω k

theorem alg4ZetaSum_def {Ω : Type*} {K A d : ℕ} [NeZero K]
    (M : LinearContextualBandit K A d) (T : ℕ) (δ : ℝ) (S : ℕ → Ω → Fin K) (ω : Ω) :
    alg4ZetaSum M T δ S ω = ∑ t : Fin T, ∑ k : Fin K, alg4Zeta M T δ S t.1 ω k := by rfl

/-! ### 2. Conditional-Expectation Learning Constraint Bound -/

section PrincipalLearningBound

private theorem alg4_tilde_dist_mem {Ω : Type*} {K A d : ℕ} [NeZero K] [NeZero A]
    (M : LinearContextualBandit K A d) {T : ℕ} (hT : 0 < T) (B : ℝ) {W δ : ℝ} (hW : 0 < W)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (beta0 : ℕ → ℝ) (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) :
    (alg4TildeTuple M T B W δ beta0 S O η t ω).2.2 ∈
      contextConfSet (alg4PHat M S t ω) (alg4Zeta M T δ S t ω) := by
  have hK : 1 ≤ K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hzeta : ∀ k, 0 ≤ alg4Zeta M T δ S t ω k := fun k ↦ by
    rw [alg4Zeta_def]; exact contextConfRadius_nonneg hK hT hδ0 hδ1 _ _
  have hne : (contextConfSet (alg4PHat M S t ω) (alg4Zeta M T δ S t ω)).Nonempty :=
    ⟨empContextDist (fun i ↦ S i ω) t, by
      rw [show alg4PHat M S t ω = empContextDist (fun i ↦ S i ω) t from
        alg4PHat_def M S t ω]
      exact empContextDist_mem_contextConfSet _ _ hzeta⟩
  have hV : (alg4TildeV M T B W δ beta0 S O η t ω).PosDef :=
    posDef_alg4TildeV M T hW beta0 S O η t ω
  have hr : 0 ≤ alg4TildeRadius M T B W δ beta0 S O η t ω := by
    rw [alg4TildeRadius_def]
    exact zero_le_one.trans (one_le_alg3Radius _ _ _ _)
  rw [alg4TildeTuple_def]
  exact (ucbContextBestTuple_mem M.phi hV _ hr hne).2

private theorem norm_weighted_phi_sub_le {K A d : ℕ} {M : LinearContextualBandit K A d}
    {p pHat zeta : Fin K → ℝ} (hp : p ∈ contextConfSet pHat zeta) {L : ℝ}
    (hφ : ∀ k a, ‖M.phi k a‖ ≤ L) (a₁ a₂ : Fin A) :
    ‖∑ k, p k • (M.phi k a₁ - M.phi k a₂)‖ ≤ 2 * L := by
  obtain ⟨hp01, hp_sum, _⟩ := mem_contextConfSet_iff.mp hp
  calc ‖∑ k, p k • (M.phi k a₁ - M.phi k a₂)‖
      ≤ ∑ k, ‖p k • (M.phi k a₁ - M.phi k a₂)‖ := norm_sum_le _ _
    _ = ∑ k, p k * ‖M.phi k a₁ - M.phi k a₂‖ := Finset.sum_congr rfl fun k _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hp01 k).1]
    _ ≤ ∑ k, p k * (2 * L) := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (by linarith [hφ k a₁, hφ k a₂])) (hp01 k).1
    _ = 2 * L := by rw [← Finset.sum_mul, hp_sum, one_mul]

/-- Conditional-expectation bound on the empirical-distribution principal learning-constraint term
`alg4LearnPrincipalPart`. -/
theorem alg4_learn_principal_integral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero K] [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B) {W δ : ℝ}
    (hW : 0 < W) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {beta0 : ℕ → ℝ} (hβ : ∀ t, 0 ≤ beta0 t)
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ}
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t))
    (hO_bin : ∀ t ω, O t ω = 0 ∨ O t ω = 1)
    (hO_cond : ∀ t, P[O t | ℱ_ctx t] =ᵐ[P] alg4RevealProb M T B W δ beta0 S O η t)
    (hθ : ‖M.thetaStar‖ ≤ W) :
    ∫ ω, alg4LearnPrincipalPart M T B W δ beta0 S O η ω ∂P ≤
      W * ∑ t : Fin T, ∫ ω, alg4BetaFinal M T B W δ beta0 S O η t.1 ω ∂P := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [alg4LearnPrincipalPart_def]
  let L₀ : ℝ := ∑ k : Fin K, ∑ a : Fin A, ‖M.phi k a‖
  have hφ₀ : ∀ k a, ‖M.phi k a‖ ≤ L₀ := fun k a ↦
    (Finset.single_le_sum (fun b _ ↦ norm_nonneg (M.phi k b)) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun b _ ↦ norm_nonneg (M.phi j b))
        (Finset.mem_univ k))
  have hL₀ : 0 ≤ L₀ := (norm_nonneg (M.phi 0 0)).trans (hφ₀ 0 0)
  let Z : Fin T → Ω → ℝ := fun t ω ↦ inner ℝ M.thetaStar
    (∑ k, (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2 k •
      (M.phi k (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 -
        M.phi k (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1))
  have hZ_meas : ∀ t : Fin T, Measurable[ℱ_ctx t.1] (Z t) := fun t ↦ by
    have hm := alg4_measurable h_pre_ctx h_ctx_act h_act_pre M T B W δ beta0 hS hO hη_meas t.1
    have hp := hm.2.2.2.2.2.2.2.1.mono (h_pre_ctx t.1) le_rfl
    have ha₁ := hm.2.2.2.2.2.1.mono (h_pre_ctx t.1) le_rfl
    have ha₂ := hm.2.2.2.2.2.2.2.2.1.mono (h_pre_ctx t.1) le_rfl
    have hZ_eq : Z t = fun ω ↦ ∑ k : Fin K,
        (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2 k *
          ((∑ a₁ : Fin A, if (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 = a₁
              then inner ℝ M.thetaStar (M.phi k a₁) else 0) -
            (∑ a₂ : Fin A, if (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1 = a₂
              then inner ℝ M.thetaStar (M.phi k a₂) else 0)) := by
      ext ω
      dsimp only [Z]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, inner_sub_right]
      simp
    rw [hZ_eq]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ((measurable_pi_apply k).comp hp).mul
      ((Finset.measurable_sum Finset.univ fun a₁ _ ↦
        Measurable.ite (ha₁ (measurableSet_singleton a₁)) measurable_const measurable_const).sub
        (Finset.measurable_sum Finset.univ fun a₂ _ ↦
          Measurable.ite (ha₂ (measurableSet_singleton a₂)) measurable_const measurable_const))
  have hZ_bd : ∀ t : Fin T, ∀ ω, |Z t ω| ≤ W * (2 * L₀) := fun t ω ↦ by
    have hmem := alg4_tilde_dist_mem M hT B hW hδ0 hδ1 beta0 S O η t.1 ω
    have hnorm := norm_weighted_phi_sub_le hmem hφ₀
      (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1
      (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hθ hnorm (norm_nonneg _) hW.le)
  have hO_bd : ∀ t : Fin T, ∀ ω, |1 - O t.1 ω| ≤ 1 := fun t ω ↦ by
    rcases hO_bin t.1 ω with h | h <;> simp [h]
  have hZO_int : ∀ t : Fin T, Integrable (fun ω ↦ Z t ω * (1 - O t.1 ω)) P := fun t ↦ by
    have hm := ((hZ_meas t).mono ((h_ctx_act t.1).trans (ℱ_act.le t.1)) le_rfl).mul
      ((measurable_const (a := (1 : ℝ))).sub ((hO t.1).mono (ℱ_act.le t.1) le_rfl))
    refine Integrable.of_bound hm.aestronglyMeasurable (W * (2 * L₀)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hZ_bd t ω) (hO_bd t ω) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hstep : ∀ t : Fin T,
      ∫ ω, Z t ω * (1 - O t.1 ω) ∂P ≤
        W * ∫ ω, alg4BetaFinal M T B W δ beta0 S O η t.1 ω ∂P := by
    intro t
    have hm_le : ℱ_ctx t.1 ≤ mΩ := (h_ctx_act t.1).trans (ℱ_act.le t.1)
    have hO_int : Integrable (O t.1) P := Integrable.of_bound
      ((hO t.1).mono (ℱ_act.le t.1) le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rcases hO_bin t.1 ω with h | h <;> simp [h])
    have h1O_int : Integrable (fun ω ↦ 1 - O t.1 ω) P := (integrable_const (1 : ℝ)).sub hO_int
    have hpull : P[fun ω ↦ Z t ω * (1 - O t.1 ω) | ℱ_ctx t.1] =ᵐ[P]
        fun ω ↦ Z t ω * P[fun ω' ↦ 1 - O t.1 ω' | ℱ_ctx t.1] ω :=
      condExp_mul_of_stronglyMeasurable_left (hZ_meas t).stronglyMeasurable (hZO_int t) h1O_int
    have hsub : P[fun ω' ↦ 1 - O t.1 ω' | ℱ_ctx t.1] =ᵐ[P]
        fun ω ↦ 1 - alg4RevealProb M T B W δ beta0 S O η t.1 ω := by
      have hc := condExp_const hm_le (1 : ℝ) (μ := P)
      filter_upwards [condExp_sub (integrable_const (1 : ℝ)) hO_int (ℱ_ctx t.1),
        hO_cond t.1] with ω h1 h2
      have h1' : P[fun x ↦ (1 : ℝ) - O t.1 x | ℱ_ctx t.1] ω =
          P[fun _ ↦ (1 : ℝ) | ℱ_ctx t.1] ω - P[O t.1 | ℱ_ctx t.1] ω := h1
      rw [h1', hc, h2]
    have hm_beta := (alg4_measurable h_pre_ctx h_ctx_act h_act_pre M T B W δ beta0
      hS hO hη_meas t.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hbeta_bd : ∀ ω, ‖alg4BetaFinal M T B W δ beta0 S O η t.1 ω‖ ≤ 2 * L₀ := fun ω ↦ by
      have hinv := alg4Prefix_pd_invariants M T hB W δ hβ S O η t.1 ω
      rw [Real.norm_of_nonneg hinv.2.2.2.2.2.2.1]
      refine hinv.2.2.2.2.2.2.2.trans ?_
      rw [empLearnDiff_eq_norm]
      have hmem := alg4_tilde_dist_mem M hT B hW hδ0 hδ1 beta0 S O η t.1 ω
      simpa only [smul_sub, Finset.sum_sub_distrib] using norm_weighted_phi_sub_le hmem hφ₀
        (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1
        (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1
    have hbeta_int : Integrable (fun ω ↦ alg4BetaFinal M T B W δ beta0 S O η t.1 ω) P :=
      Integrable.of_bound (hm_beta.mono hm_le le_rfl).aestronglyMeasurable (2 * L₀)
        (ae_of_all _ hbeta_bd)
    have hpt : P[fun ω ↦ Z t ω * (1 - O t.1 ω) | ℱ_ctx t.1] ≤ᵐ[P]
        fun ω ↦ W * alg4BetaFinal M T B W δ beta0 S O η t.1 ω := by
      filter_upwards [hpull, hsub] with ω h1 h2
      rw [h1, show P[fun ω' ↦ 1 - O t.1 ω' | ℱ_ctx t.1] ω =
        1 - alg4RevealProb M T B W δ beta0 S O η t.1 ω from h2]
      have hinv := alg4Prefix_pd_invariants M T hB W δ hβ S O η t.1 ω
      have h1mo : 0 ≤ 1 - alg4RevealProb M T B W δ beta0 S O η t.1 ω :=
        sub_nonneg.mpr hinv.2.2.2.2.1
      have hZ_emp : |Z t ω| ≤ W * empLearnDiff M
          (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2
          (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1
          (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1 := by
        by_cases hsame : (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1 =
            (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1
        · have hz0 : Z t ω = 0 := by simp [Z, hsame]
          rw [hz0, abs_zero]
          exact mul_nonneg hW.le (empLearnDiff_nonneg _ _ _ _)
        · rw [empLearnDiff_def, ite_eq_left_iff.mpr (fun h ↦ absurd hsame h)]
          dsimp only [Z]
          have hsub_eq : (∑ k, (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2 k •
              M.phi k (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1) -
            (∑ k, (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2 k •
              M.phi k (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1) =
            ∑ k, (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2 k •
              (M.phi k (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 -
                M.phi k (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
          rw [hsub_eq]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hθ (norm_nonneg _))
      calc Z t ω * (1 - alg4RevealProb M T B W δ beta0 S O η t.1 ω)
          ≤ |Z t ω| * (1 - alg4RevealProb M T B W δ beta0 S O η t.1 ω) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h1mo
        _ ≤ (W * empLearnDiff M (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2
              (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1
              (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1) *
              (1 - alg4RevealProb M T B W δ beta0 S O η t.1 ω) :=
            mul_le_mul_of_nonneg_right hZ_emp h1mo
        _ = W * (empLearnDiff M (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2
              (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1
              (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1 *
              (1 - alg4RevealProb M T B W δ beta0 S O η t.1 ω)) := by ring
        _ ≤ W * alg4BetaFinal M T B W δ beta0 S O η t.1 ω :=
            mul_le_mul_of_nonneg_left hinv.2.2.2.2.2.1 hW.le
    calc ∫ ω, Z t ω * (1 - O t.1 ω) ∂P
        = ∫ ω, P[fun ω' ↦ Z t ω' * (1 - O t.1 ω') | ℱ_ctx t.1] ω ∂P :=
          (integral_condExp hm_le).symm
      _ ≤ ∫ ω, W * alg4BetaFinal M T B W δ beta0 S O η t.1 ω ∂P :=
          integral_mono_ae integrable_condExp (hbeta_int.const_mul W) hpt
      _ = W * ∫ ω, alg4BetaFinal M T B W δ beta0 S O η t.1 ω ∂P := integral_const_mul _ _
  rw [show alg4LearnPrincipalPart M T B W δ beta0 S O η = fun ω ↦
      ∑ t : Fin T, Z t ω * (1 - O t.1 ω) from
    funext fun ω ↦ alg4LearnPrincipalPart_def M T B W δ beta0 S O η ω]
  rw [integral_finsetSum _ fun t _ ↦ hZO_int t, Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦ hstep t

end PrincipalLearningBound

/-! ### 3. Pathwise High-Probability Bound and Expectation Bound -/

section RepairedProp3

private lemma min_one_add_le {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    min 1 (b + c) ≤ min 1 b + min 1 c := by
  rcases le_total b 1 with hb1 | hb1 <;> rcases le_total c 1 with hc1 | hc1
  · rw [min_eq_right hb1, min_eq_right hc1]
    exact min_le_right 1 (b + c)
  · rw [min_eq_left hc1]
    exact (min_le_left _ _).trans (by linarith [le_min zero_le_one hb])
  · rw [min_eq_left hb1]
    exact (min_le_left _ _).trans (by linarith [le_min zero_le_one hc])
  · rw [min_eq_left hb1, min_eq_left hc1]
    exact (min_le_left _ _).trans (by linarith)

private lemma min_two_mul_gamma {γ a b c : ℝ} (hγ : 1 ≤ γ) (hc : 0 ≤ c)
    (ha1 : a ≤ 1) (ha2 : a ≤ 2 * γ * b + c) :
    a ≤ 2 * γ * min 1 b + c := by
  have h2g : a ≤ 2 * γ * 1 + c := by linarith
  rcases le_total 1 b with hb | hb
  · rwa [min_eq_left hb]
  · rwa [min_eq_right hb]

/-- Pathwise bound on `alg4OptPart + alg4LearnContextBias` on `alg4GoodEvent`. -/
theorem alg4_pathwise_on_good_event {Ω : Type*} {K A d : ℕ} [NeZero K] [NeZero A] [NeZero d]
    (M : LinearContextualBandit K A d) (T : ℕ) (B : ℝ) {W L δ : ℝ} (hW : 0 < W)
    (beta0 : ℕ → ℝ) (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ)
    (hφ : ∀ k a, ‖M.phi k a‖ ≤ L)
    (hReward : ∀ k a, inner ℝ M.thetaStar (M.phi k a) ∈ Set.Icc (0 : ℝ) 1)
    (hO_bin : ∀ t ω, O t ω = 0 ∨ O t ω = 1) (hθ : ‖M.thetaStar‖ ≤ W)
    {ω : Ω} (hgood : ω ∈ alg4GoodEvent M T B W δ beta0 S O η) :
    alg4OptPart M T B W δ beta0 S O η ω + alg4LearnContextBias M T B W δ beta0 S O η ω ≤
      Real.sqrt (8 * T * d * alg3Gamma d T W L δ ^ 2 *
        Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) +
      2 * alg3Gamma d T W L δ * alg4CovariateMismatch M T B W δ beta0 S O η ω +
      (6 + 4 * alg3Gamma d T W L δ) * W * L * alg4ZetaSum M T δ S ω := by
  have hL : 0 ≤ L := (norm_nonneg (M.phi 0 0)).trans (hφ 0 0)
  set γ := alg3Gamma d T W L δ
  have hγ : 1 ≤ γ := one_le_alg3Gamma d T W L δ
  have hγ_nn : 0 ≤ γ := zero_le_one.trans hγ
  obtain ⟨hθ_good, hp_good⟩ := (mem_alg4GoodEvent_iff M T B W δ beta0 S O η ω).mp hgood
  let x : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ alg4FullCovariates M T B W δ beta0 S O η k ω
  have hstep : ∀ t : Fin T,
      (M.uStar (S t.1 ω) - inner ℝ M.thetaStar
          (M.phi (S t.1 ω) (alg4TildePrimePair M T B W δ beta0 S O η t.1 ω).1)) * O t.1 ω +
        (M.vStar - inner ℝ M.thetaStar
          (M.barPhi (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω) +
        inner ℝ M.thetaStar (∑ k,
          (M.pStar k - (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2 k) •
            (M.phi k (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 -
              M.phi k (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω) ≤
      2 * γ * min 1 (Matrix.quadNorm (alg4TildeV M T B W δ beta0 S O η t.1 ω)⁻¹ (x t.1)) +
        2 * γ * ((1 - O t.1 ω) * min 1
          (Matrix.quadNorm (alg4TildeV M T B W δ beta0 S O η t.1 ω)⁻¹
            (M.barPhi (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 -
              M.phi (S t.1 ω) (alg4Action M T B W δ beta0 S O η t.1 ω)))) +
        (6 + 4 * γ) * W * L * ∑ k : Fin K, alg4Zeta M T δ S t.1 ω k := by
    intro t
    set Vt := alg4TildeV M T B W δ beta0 S O η t.1 ω
    set θBar := alg4TildeThetaBar M T B W δ beta0 S O η t.1 ω
    set rt := alg4TildeRadius M T B W δ beta0 S O η t.1 ω
    set pHat := alg4PHat M S t.1 ω
    set ζ := alg4Zeta M T δ S t.1 ω
    have hV : Vt.PosDef := posDef_alg4TildeV M T hW beta0 S O η t.1 ω
    have hr_nn : 0 ≤ rt := zero_le_one.trans (by
      dsimp only [rt]; rw [alg4TildeRadius_def]; exact one_le_alg3Radius _ _ _ _)
    have hr_le : rt ≤ γ := alg4TildeRadius_le_alg4Gamma M t.isLt.le B hW hφ beta0 S O η ω
    have hθ_ell : M.thetaStar ∈ ellipsoid Vt θBar rt := by
      rw [mem_ellipsoid_iff]; exact hθ_good t.1 t.isLt.le
    have hp_star_mem : M.pStar ∈ contextConfSet pHat ζ := mem_contextConfSet_iff.mpr
      ⟨fun k ↦ ⟨M.pStar_nonneg k,
          (Finset.single_le_sum (fun j _ ↦ M.pStar_nonneg j) (Finset.mem_univ k)).trans_eq
            M.pStar_sum_one⟩,
        M.pStar_sum_one, fun k ↦ hp_good t k⟩
    have hζ_nn : ∀ k, 0 ≤ ζ k := fun k ↦ (abs_nonneg _).trans (hp_good t k)
    have hζ_sum_nn : 0 ≤ ∑ k : Fin K, ζ k := Finset.sum_nonneg fun k _ ↦ hζ_nn k
    rcases hO_bin t.1 ω with hO0 | hO1
    · rw [hO0, mul_zero, zero_add, sub_zero, mul_one, mul_one, one_mul]
      obtain ⟨AStar, hAStar⟩ := M.exists_action_eq_vStar
      have htilde_mem := ucbContextBestTuple_mem M.phi hV θBar hr_nn ⟨M.pStar, hp_star_mem⟩
      rw [← alg4TildeTuple_def] at htilde_mem
      set aTilde := (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1
      set thetaTilde := (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.1
      set pTilde := (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2
      set aHat := (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1
      have hopt := ucbContextBestTuple_isMax M.phi hV θBar rt pHat ζ AStar M.thetaStar M.pStar
        (mem_ellipsoid_iff.mp hθ_ell) hp_star_mem
      rw [← alg4TildeTuple_def] at hopt
      have hv_eq : M.vStar = inner ℝ (∑ k, M.pStar k • M.phi k AStar) M.thetaStar := by
        rw [← hAStar, real_inner_comm]; rfl
      rw [← hv_eq] at hopt
      have hp_diff_le : ∀ k, |pTilde k - M.pStar k| ≤ 2 * ζ k := fun k ↦ by
        have h1 := (mem_contextConfSet_iff.mp htilde_mem.2).2.2 k
        have h2 := hp_good t k
        have heq : pTilde k - M.pStar k =
            (pTilde k - pHat k) + (M.pStar k - pHat k) * (-1) := by ring
        rw [heq]
        calc |(pTilde k - pHat k) + (M.pStar k - pHat k) * (-1)|
            ≤ |pTilde k - pHat k| + |(M.pStar k - pHat k) * (-1)| := abs_add_le _ _
          _ = |pTilde k - pHat k| + |M.pStar k - pHat k| := by
              rw [abs_mul, abs_neg, abs_one, mul_one]
          _ ≤ ζ k + ζ k := add_le_add h1 h2
          _ = 2 * ζ k := by ring
      have hthetaTilde_ell : thetaTilde ∈
          ellipsoid (Matrix.ridgeDesign (1 / W ^ 2) x t.1) θBar rt := by
        rw [mem_ellipsoid_iff, ← alg4TildeV_eq_full]; exact htilde_mem.1
      have hθ_ell' : M.thetaStar ∈ ellipsoid (Matrix.ridgeDesign (1 / W ^ 2) x t.1) θBar rt := by
        rw [mem_ellipsoid_iff, ← alg4TildeV_eq_full]; exact mem_ellipsoid_iff.mp hθ_ell
      have hthetaTilde_norm : ‖thetaTilde‖ ≤ (1 + 2 * γ) * W :=
        (norm_le_one_add_two_mul_r_mul_W hW x t.1 hθ hθ_ell' hthetaTilde_ell).trans
          (mul_le_mul_of_nonneg_right (by linarith) hW.le)
      have hthetaTilde_q : Matrix.quadNorm Vt (thetaTilde - M.thetaStar) ≤ 2 * γ := by
        calc Matrix.quadNorm Vt (thetaTilde - M.thetaStar)
            = Matrix.quadNorm Vt ((thetaTilde - θBar) - (M.thetaStar - θBar)) := by
              congr 1; abel
          _ ≤ Matrix.quadNorm Vt (thetaTilde - θBar) +
                Matrix.quadNorm Vt (M.thetaStar - θBar) :=
              Matrix.quadNorm_sub_le_of_posDef hV _ _
          _ ≤ rt + rt := add_le_add htilde_mem.1 (mem_ellipsoid_iff.mp hθ_ell)
          _ ≤ 2 * γ := by linarith
      have hbias_le :
          inner ℝ M.thetaStar (∑ k, (M.pStar k - pTilde k) • (M.phi k aTilde - M.phi k aHat)) ≤
          4 * W * L * ∑ k : Fin K, ζ k := by
        have hvec : ‖∑ k, (M.pStar k - pTilde k) • (M.phi k aTilde - M.phi k aHat)‖ ≤
            4 * L * ∑ k : Fin K, ζ k := by
          calc ‖∑ k, (M.pStar k - pTilde k) • (M.phi k aTilde - M.phi k aHat)‖
              ≤ ∑ k, ‖(M.pStar k - pTilde k) • (M.phi k aTilde - M.phi k aHat)‖ :=
                norm_sum_le _ _
            _ = ∑ k, |pTilde k - M.pStar k| * ‖M.phi k aTilde - M.phi k aHat‖ :=
                Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
            _ ≤ ∑ k, (2 * ζ k) * (2 * L) := Finset.sum_le_sum fun k _ ↦
                mul_le_mul (hp_diff_le k)
                  ((norm_sub_le _ _).trans (by linarith [hφ k aTilde, hφ k aHat]))
                  (norm_nonneg _) (mul_nonneg zero_le_two (hζ_nn k))
            _ = 4 * L * ∑ k : Fin K, ζ k := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        calc inner ℝ M.thetaStar
              (∑ k, (M.pStar k - pTilde k) • (M.phi k aTilde - M.phi k aHat))
            ≤ |inner ℝ M.thetaStar
                (∑ k, (M.pStar k - pTilde k) • (M.phi k aTilde - M.phi k aHat))| :=
              le_abs_self _
          _ ≤ ‖M.thetaStar‖ *
                ‖∑ k, (M.pStar k - pTilde k) • (M.phi k aTilde - M.phi k aHat)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ W * (4 * L * ∑ k : Fin K, ζ k) :=
              mul_le_mul hθ hvec (norm_nonneg _) hW.le
          _ = 4 * W * L * ∑ k : Fin K, ζ k := by ring
      have hopt_p_le : inner ℝ (∑ k, (pTilde k - M.pStar k) • M.phi k aTilde) thetaTilde ≤
          (2 + 4 * γ) * W * L * ∑ k : Fin K, ζ k := by
        have hvec : ‖∑ k, (pTilde k - M.pStar k) • M.phi k aTilde‖ ≤
            2 * L * ∑ k : Fin K, ζ k := by
          calc ‖∑ k, (pTilde k - M.pStar k) • M.phi k aTilde‖
              ≤ ∑ k, ‖(pTilde k - M.pStar k) • M.phi k aTilde‖ := norm_sum_le _ _
            _ = ∑ k, |pTilde k - M.pStar k| * ‖M.phi k aTilde‖ :=
                Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ∑ k, (2 * ζ k) * L := Finset.sum_le_sum fun k _ ↦
                mul_le_mul (hp_diff_le k) (hφ k aTilde) (norm_nonneg _)
                  (mul_nonneg zero_le_two (hζ_nn k))
            _ = 2 * L * ∑ k : Fin K, ζ k := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        calc inner ℝ (∑ k, (pTilde k - M.pStar k) • M.phi k aTilde) thetaTilde
            ≤ |inner ℝ (∑ k, (pTilde k - M.pStar k) • M.phi k aTilde) thetaTilde| := le_abs_self _
          _ ≤ ‖∑ k, (pTilde k - M.pStar k) • M.phi k aTilde‖ * ‖thetaTilde‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (2 * L * ∑ k : Fin K, ζ k) * ((1 + 2 * γ) * W) :=
              mul_le_mul hvec hthetaTilde_norm (norm_nonneg _) (by positivity)
          _ = (2 + 4 * γ) * W * L * ∑ k : Fin K, ζ k := by ring
      have hopt_diff : M.vStar - inner ℝ M.thetaStar (M.barPhi aTilde) ≤
          2 * γ * Matrix.quadNorm Vt⁻¹ (M.barPhi aTilde) +
            (2 + 4 * γ) * W * L * ∑ k : Fin K, ζ k := by
        have hdecomp : inner ℝ (∑ k, pTilde k • M.phi k aTilde) thetaTilde -
              inner ℝ M.thetaStar (M.barPhi aTilde) =
            inner ℝ (M.barPhi aTilde) (thetaTilde - M.thetaStar) +
              inner ℝ (∑ k, (pTilde k - M.pStar k) • M.phi k aTilde) thetaTilde := by
          have hbar_split : (∑ k, pTilde k • M.phi k aTilde) =
              M.barPhi aTilde + ∑ k, (pTilde k - M.pStar k) • M.phi k aTilde := by
            rw [LinearContextualBandit.barPhi_def, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [← add_smul, add_sub_cancel]
          rw [hbar_split, inner_add_left, inner_sub_right,
            real_inner_comm M.thetaStar (M.barPhi aTilde)]
          ring
        have hcs : inner ℝ (M.barPhi aTilde) (thetaTilde - M.thetaStar) ≤
            2 * γ * Matrix.quadNorm Vt⁻¹ (M.barPhi aTilde) := by
          calc inner ℝ (M.barPhi aTilde) (thetaTilde - M.thetaStar)
              ≤ |inner ℝ (M.barPhi aTilde) (thetaTilde - M.thetaStar)| := le_abs_self _
            _ = |inner ℝ (thetaTilde - M.thetaStar) (M.barPhi aTilde)| := by rw [real_inner_comm]
            _ ≤ Matrix.quadNorm Vt (thetaTilde - M.thetaStar) *
                  Matrix.quadNorm Vt⁻¹ (M.barPhi aTilde) :=
                Matrix.inner_le_quadNorm_mul_quadNorm_inv hV _ _
            _ ≤ (2 * γ) * Matrix.quadNorm Vt⁻¹ (M.barPhi aTilde) :=
                mul_le_mul_of_nonneg_right hthetaTilde_q (Matrix.quadNorm_nonneg _ _)
        linarith
      have hcap1 : M.vStar - inner ℝ M.thetaStar (M.barPhi aTilde) ≤ 1 := by
        have hv1 := (M.vStar_mem_Icc_of_unit_rewards hReward).2
        have hb0 := (M.inner_thetaStar_barPhi_mem_Icc hReward aTilde).1
        linarith
      have hopt_min : M.vStar - inner ℝ M.thetaStar (M.barPhi aTilde) ≤
          2 * γ * min 1 (Matrix.quadNorm Vt⁻¹ (M.barPhi aTilde)) +
            (2 + 4 * γ) * W * L * ∑ k : Fin K, ζ k :=
        min_two_mul_gamma hγ (by positivity) hcap1 hopt_diff
      have hact0 : x t.1 = M.phi (S t.1 ω) (alg4Action M T B W δ beta0 S O η t.1 ω) := by
        dsimp only [x]; rw [alg4FullCovariates_def]
      have htri : Matrix.quadNorm Vt⁻¹ (M.barPhi aTilde) ≤
          Matrix.quadNorm Vt⁻¹ (x t.1) +
            Matrix.quadNorm Vt⁻¹ (M.barPhi aTilde - M.phi (S t.1 ω)
              (alg4Action M T B W δ beta0 S O η t.1 ω)) := by
        rw [← hact0]
        calc Matrix.quadNorm Vt⁻¹ (M.barPhi aTilde)
            = Matrix.quadNorm Vt⁻¹ (x t.1 + (M.barPhi aTilde - x t.1)) := by congr 1; abel
          _ ≤ Matrix.quadNorm Vt⁻¹ (x t.1) + Matrix.quadNorm Vt⁻¹ (M.barPhi aTilde - x t.1) :=
              Matrix.quadNorm_add_le_of_posDef hV.inv _ _
      have hmin_tri : min 1 (Matrix.quadNorm Vt⁻¹ (M.barPhi aTilde)) ≤
          min 1 (Matrix.quadNorm Vt⁻¹ (x t.1)) +
            min 1 (Matrix.quadNorm Vt⁻¹ (M.barPhi aTilde - M.phi (S t.1 ω)
              (alg4Action M T B W δ beta0 S O η t.1 ω))) :=
        (min_le_min_left 1 htri).trans
          (min_one_add_le (Matrix.quadNorm_nonneg _ _) (Matrix.quadNorm_nonneg _ _))
      linarith [mul_le_mul_of_nonneg_left hmin_tri (by linarith : 0 ≤ 2 * γ)]
    · simp only [hO1, mul_one, sub_self, mul_zero, zero_mul, add_zero]
      obtain ⟨AStar_t, hAStar_t⟩ := M.exists_action_eq_uStar (S t.1 ω)
      set a' := (alg4TildePrimePair M T B W δ beta0 S O η t.1 ω).1
      set θ' := (alg4TildePrimePair M T B W δ beta0 S O η t.1 ω).2
      have hpair_mem : θ' ∈ ellipsoid Vt θBar rt := by
        dsimp only [θ']; rw [alg4TildePrimePair_def]
        exact ucbBestPair_mem hV θBar hr_nn (M.phi (S t.1 ω))
      have hopt := ucbBestPair_isMax hV θBar rt (M.phi (S t.1 ω)) AStar_t hθ_ell
      rw [← alg4TildePrimePair_def] at hopt
      have hθ'_q : Matrix.quadNorm Vt (θ' - M.thetaStar) ≤ 2 * γ := by
        calc Matrix.quadNorm Vt (θ' - M.thetaStar)
            = Matrix.quadNorm Vt ((θ' - θBar) - (M.thetaStar - θBar)) := by congr 1; abel
          _ ≤ Matrix.quadNorm Vt (θ' - θBar) + Matrix.quadNorm Vt (M.thetaStar - θBar) :=
              Matrix.quadNorm_sub_le_of_posDef hV _ _
          _ ≤ rt + rt := add_le_add (mem_ellipsoid_iff.mp hpair_mem) (mem_ellipsoid_iff.mp hθ_ell)
          _ ≤ 2 * γ := by linarith
      have hact1 : x t.1 = M.phi (S t.1 ω) a' := by
        dsimp only [x, a']
        rw [alg4FullCovariates_def, alg4Action_def, ite_eq_left_iff.mpr fun h ↦ absurd hO1 h]
      have hdiff_le : M.uStar (S t.1 ω) - inner ℝ M.thetaStar (M.phi (S t.1 ω) a') ≤
          2 * γ * Matrix.quadNorm Vt⁻¹ (x t.1) := by
        have hle1 : M.uStar (S t.1 ω) - inner ℝ M.thetaStar (M.phi (S t.1 ω) a') ≤
            inner ℝ (θ' - M.thetaStar) (M.phi (S t.1 ω) a') := by
          have h1 : inner ℝ M.thetaStar (M.phi (S t.1 ω) AStar_t) =
              inner ℝ (M.phi (S t.1 ω) AStar_t) M.thetaStar := real_inner_comm _ _
          have h2 : inner ℝ M.thetaStar (M.phi (S t.1 ω) a') =
              inner ℝ (M.phi (S t.1 ω) a') M.thetaStar := real_inner_comm _ _
          have h3 : inner ℝ (M.phi (S t.1 ω) a') θ' =
              inner ℝ θ' (M.phi (S t.1 ω) a') := real_inner_comm _ _
          rw [← hAStar_t, inner_sub_left]; linarith
        calc M.uStar (S t.1 ω) - inner ℝ M.thetaStar (M.phi (S t.1 ω) a')
            ≤ |inner ℝ (θ' - M.thetaStar) (M.phi (S t.1 ω) a')| := hle1.trans (le_abs_self _)
          _ ≤ Matrix.quadNorm Vt (θ' - M.thetaStar) *
                Matrix.quadNorm Vt⁻¹ (M.phi (S t.1 ω) a') :=
              Matrix.inner_le_quadNorm_mul_quadNorm_inv hV _ _
          _ ≤ (2 * γ) * Matrix.quadNorm Vt⁻¹ (x t.1) := by
              rw [hact1]; exact mul_le_mul_of_nonneg_right hθ'_q (Matrix.quadNorm_nonneg _ _)
      have hcap1 : M.uStar (S t.1 ω) - inner ℝ M.thetaStar (M.phi (S t.1 ω) a') ≤ 1 := by
        have hu1 := (M.uStar_mem_Icc_of_unit_rewards hReward (S t.1 ω)).2
        have ha0 := (hReward (S t.1 ω) a').1
        linarith
      have hmin := min_two_mul_gamma hγ (le_refl 0) hcap1 (by linarith)
      rw [add_zero] at hmin
      have hzeta_nn : 0 ≤ (6 + 4 * γ) * W * L * ∑ k : Fin K, ζ k := by positivity
      linarith
  have hsum_terms : alg4OptPart M T B W δ beta0 S O η ω +
      alg4LearnContextBias M T B W δ beta0 S O η ω ≤
      2 * γ * ∑ t : Fin T,
          min 1 (Matrix.quadNorm (alg4TildeV M T B W δ beta0 S O η t.1 ω)⁻¹ (x t.1)) +
        2 * γ * alg4CovariateMismatch M T B W δ beta0 S O η ω +
        (6 + 4 * γ) * W * L * alg4ZetaSum M T δ S ω := by
    rw [alg4OptPart_def, alg4LearnContextBias_def, alg4CovariateMismatch_def, alg4ZetaSum_def]
    have hlhs : (∑ t : Fin T, (M.uStar (S t.1 ω) - inner ℝ M.thetaStar
            (M.phi (S t.1 ω) (alg4TildePrimePair M T B W δ beta0 S O η t.1 ω).1)) * O t.1 ω +
          ∑ t : Fin T, (M.vStar - inner ℝ M.thetaStar
            (M.barPhi (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω)) +
        ∑ t : Fin T, inner ℝ M.thetaStar (∑ k,
            (M.pStar k - (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2 k) •
              (M.phi k (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 -
                M.phi k (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω) =
        ∑ t : Fin T, ((M.uStar (S t.1 ω) - inner ℝ M.thetaStar
            (M.phi (S t.1 ω) (alg4TildePrimePair M T B W δ beta0 S O η t.1 ω).1)) * O t.1 ω +
          (M.vStar - inner ℝ M.thetaStar
            (M.barPhi (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω) +
          inner ℝ M.thetaStar (∑ k,
            (M.pStar k - (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2 k) •
              (M.phi k (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 -
                M.phi k (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω)) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hlhs]
    refine (Finset.sum_le_sum fun t _ ↦ hstep t).trans_eq ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hellip : 2 * γ * ∑ t : Fin T,
      min 1 (Matrix.quadNorm (alg4TildeV M T B W δ beta0 S O η t.1 ω)⁻¹ (x t.1)) ≤
      Real.sqrt (8 * T * d * γ ^ 2 * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) := by
    have hlam : 0 < 1 / W ^ 2 := by positivity
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hV_eq : ∀ k : ℕ, alg4TildeV M T B W δ beta0 S O η k ω =
        Matrix.ridgeDesign (1 / W ^ 2) x k := fun k ↦ alg4TildeV_eq_full M T B W δ beta0 S O η k ω
    have hsum_range : ∑ t : Fin T, min 1
          (Matrix.quadNorm (alg4TildeV M T B W δ beta0 S O η t.1 ω)⁻¹ (x t.1)) =
        ∑ k ∈ Finset.range T,
          min 1 (Matrix.quadNorm (Matrix.ridgeDesign (1 / W ^ 2) x k)⁻¹ (x k)) := by
      simp_rw [hV_eq]
      exact Fin.sum_univ_eq_sum_range
        (fun k ↦ min 1 (Matrix.quadNorm (Matrix.ridgeDesign (1 / W ^ 2) x k)⁻¹ (x k))) T
    rw [hsum_range]
    have h1 := Matrix.sum_min_one_quadNorm_inv_le hlam x T
    have h2 := Matrix.log_det_ridgeDesign_div_pow_le_of_norm_le hlam x T
      fun k _ ↦ by dsimp only [x]; rw [alg4FullCovariates_def]; exact hφ _ _
    simp only [Fintype.card_fin] at h1 h2
    have hlog_eq : 1 + (T : ℝ) * L ^ 2 / (1 / W ^ 2 * (d : ℝ)) =
        ((d : ℝ) + (T : ℝ) * W ^ 2 * L ^ 2) / (d : ℝ) := by
      have hW_ne : W ≠ 0 := hW.ne'
      field_simp
    rw [hlog_eq] at h2
    have hsqrt_le : ∑ k ∈ Finset.range T,
          min 1 (Matrix.quadNorm (Matrix.ridgeDesign (1 / W ^ 2) x k)⁻¹ (x k)) ≤
        Real.sqrt (2 * T * d * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) := by
      refine h1.trans (Real.sqrt_le_sqrt ?_)
      have hTn : (0 : ℝ) ≤ 2 * T := by positivity
      calc 2 * (T : ℝ) * Real.log ((Matrix.ridgeDesign (1 / W ^ 2) x T).det / (1 / W ^ 2) ^ d)
          ≤ 2 * (T : ℝ) * (d * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) :=
            mul_le_mul_of_nonneg_left h2 hTn
        _ = 2 * T * d * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d) := by ring
    have hlog_nn : 0 ≤ Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d) := by
      refine Real.log_nonneg ((one_le_div (by positivity : (0 : ℝ) < d)).mpr ?_)
      have : 0 ≤ (T : ℝ) * W ^ 2 * L ^ 2 := by positivity
      linarith
    have hmul_eq : 2 * γ * Real.sqrt (2 * T * d * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) =
        Real.sqrt (8 * T * d * γ ^ 2 * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * γ),
        ← Real.sqrt_mul (sq_nonneg (2 * γ))]
      congr 1; ring
    exact (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans_eq hmul_eq
  linarith

private theorem measurable_det_of_entries {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i j, Measurable[m] (fun ω ↦ A ω i j)) :
    Measurable[m] (fun ω ↦ (A ω).det) := by
  rw [show (fun ω ↦ (A ω).det) = fun ω ↦ ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, A ω (σ i) i from
    funext fun ω ↦ Matrix.det_apply' (A ω)]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦ hA (σ i) i)

private theorem measurable_matrix_inv_entry {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {V : Ω → Matrix (Fin d) (Fin d) ℝ} (hV : Measurable[m] V) (i j : Fin d) :
    Measurable[m] (fun ω ↦ (V ω)⁻¹ i j) := by
  have hVe : ∀ r c : Fin d, Measurable[m] (fun ω ↦ V ω r c) := fun r c ↦
    (@Matrix.measurable_apply (Fin d) (Fin d) ℝ _ r c).comp hV
  have hadj : Measurable[m] (fun ω ↦ (V ω).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]
    refine measurable_det_of_entries fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp [measurable_const]
    · simpa [Matrix.updateRow_ne hr] using hVe r c
  rw [show (fun ω ↦ (V ω)⁻¹ i j) = fun ω ↦ (V ω).det⁻¹ * (V ω).adjugate i j from by
    ext ω; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]]
  exact (measurable_det_of_entries hVe).inv.mul hadj

private theorem measurable_quadNorm_of {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} {w : Ω → EuclideanSpace ℝ (Fin d)}
    (hA : Measurable[m] A) (hw : Measurable[m] w) :
    Measurable[m] (fun ω ↦ Matrix.quadNorm (A ω) (w ω)) := by
  have hw_i : ∀ i : Fin d, Measurable[m] (fun ω ↦ w ω i) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp hw
  have hAe : ∀ i j : Fin d, Measurable[m] (fun ω ↦ A ω i j) := fun i j ↦
    (@Matrix.measurable_apply (Fin d) (Fin d) ℝ _ i j).comp hA
  simp only [Matrix.quadNorm_def, Matrix.quadNormSq_def, dotProduct, Matrix.mulVec]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ (hw_i i).mul ?_).sqrt
  exact Finset.measurable_sum Finset.univ fun j _ ↦ (hAe i j).mul (hw_i j)

private theorem measurable_quadNorm_inv_of {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {V : Ω → Matrix (Fin d) (Fin d) ℝ} {w : Ω → EuclideanSpace ℝ (Fin d)}
    (hV : Measurable[m] V) (hw : Measurable[m] w) :
    Measurable[m] (fun ω ↦ Matrix.quadNorm (V ω)⁻¹ (w ω)) :=
  measurable_quadNorm_of
    (Matrix.measurable_iff.mpr fun i j ↦ measurable_matrix_inv_entry hV i j) hw

private theorem measurableSet_alg4GoodEvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero K] [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ} (hS : ∀ t, Measurable[ℱ_ctx t] (S t))
    (hO : ∀ t, Measurable[ℱ_act t] (O t)) (hη : ∀ t, Measurable[ℱ_pre (t + 1)] (η t)) :
    MeasurableSet (alg4GoodEvent M T B W δ beta0 S O η) := by
  have hpre_le : ∀ n, ℱ_pre n ≤ mΩ := fun n ↦
    (h_pre_ctx n).trans ((h_ctx_act n).trans (ℱ_act.le n))
  rw [alg4GoodEvent_def, show {ω | (∀ n ≤ T, Matrix.quadNorm
      (alg4TildeV M T B W δ beta0 S O η n ω)
      (M.thetaStar - alg4TildeThetaBar M T B W δ beta0 S O η n ω) ≤
      alg4TildeRadius M T B W δ beta0 S O η n ω) ∧
      (∀ t : Fin T, ∀ k : Fin K,
        |M.pStar k - alg4PHat M S t.1 ω k| ≤ alg4Zeta M T δ S t.1 ω k)} =
      (⋂ n : Fin (T + 1), {ω | Matrix.quadNorm
        (alg4TildeV M T B W δ beta0 S O η n.1 ω)
        (M.thetaStar - alg4TildeThetaBar M T B W δ beta0 S O η n.1 ω) ≤
        alg4TildeRadius M T B W δ beta0 S O η n.1 ω}) ∩
      (⋂ t : Fin T, ⋂ k : Fin K, {ω | |M.pStar k - alg4PHat M S t.1 ω k| ≤
        alg4Zeta M T δ S t.1 ω k}) by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun n ↦ h1 n.1 (Nat.lt_succ_iff.mp n.isLt), h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun n hn ↦ h1 ⟨n, Nat.lt_succ_of_le hn⟩, h2⟩]
  refine (MeasurableSet.iInter fun n ↦ ?_).inter
    (MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun k ↦ ?_)
  · have hm := alg4_measurable h_pre_ctx h_ctx_act h_act_pre M T B W δ beta0 hS hO hη n.1
    exact measurableSet_le
      (measurable_quadNorm_of (hm.1.mono (hpre_le n.1) le_rfl)
        (measurable_const.sub (hm.2.1.mono (hpre_le n.1) le_rfl)))
      (hm.2.2.1.mono (hpre_le n.1) le_rfl)
  · have hm := alg4_measurable h_pre_ctx h_ctx_act h_act_pre M T B W δ beta0 hS hO hη t.1
    have hp := (measurable_pi_apply k).comp (hm.2.2.2.1.mono (hpre_le t.1) le_rfl)
    have hz := (measurable_pi_apply k).comp (hm.2.2.2.2.1.mono (hpre_le t.1) le_rfl)
    exact measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub hp)) hz

/-- Unconditional repaired Proposition 4 bound on the expected bandit learning loss `E[BLL_T]`
of Algorithm 4 under `[0, 1]`-bounded rewards. -/
theorem alg4_bandit_context_learning_loss_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d T : ℕ} [NeZero K] [NeZero A] [NeZero d]
    [NeZero T] (M : LinearContextualBandit K A d) {B : ℝ} (hB : 0 < B) {W L δ : ℝ}
    (hW : 0 < W) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {beta0 : ℕ → ℝ} (hβ : ∀ t, 0 ≤ beta0 t)
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ}
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t))
    (hη : ProbabilityTheory.IsCondSubgaussian ℱ_act P η 1)
    (hS_indep : ProbabilityTheory.iIndepFun S P)
    (hS_dist : ∀ t k, P.real {ω | S t ω = k} = M.pStar k)
    (hO_bin : ∀ t ω, O t ω = 0 ∨ O t ω = 1)
    (hO_cond : ∀ t, P[O t | ℱ_ctx t] =ᵐ[P] alg4RevealProb M T B W δ beta0 S O η t)
    (hθ : ‖M.thetaStar‖ ≤ W) (hφ : ∀ k a, ‖M.phi k a‖ ≤ L)
    (hReward : ∀ k a, inner ℝ M.thetaStar (M.phi k a) ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, alg4BanditLoss M T B W δ beta0 S O η ω ∂P ≤
      Real.sqrt (8 * T * d * alg3Gamma d T W L δ ^ 2 *
        Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) +
      W * ∑ t : Fin T, ∫ ω, alg4BetaFinal M T B W δ beta0 S O η t.1 ω ∂P +
      2 * alg3Gamma d T W L δ * ∫ ω, alg4CovariateMismatch M T B W δ beta0 S O η ω ∂P +
      (6 + 4 * alg3Gamma d T W L δ) * W * L * ∫ ω, alg4ZetaSum M T δ S ω ∂P +
      3 * (1 + 2 * W * L) * T * δ := by
  have hT : 0 < T := NeZero.pos T
  have hL : 0 ≤ L := (norm_nonneg (M.phi 0 0)).trans (hφ 0 0)
  have hm_bandit : Measurable (alg4BanditLoss M T B W δ beta0 S O η) := by
    have heq : alg4BanditLoss M T B W δ beta0 S O η = fun ω ↦
        ∑ t : Fin T, (M.uStar (S t.1 ω) - inner ℝ M.thetaStar
            (M.phi (S t.1 ω) (alg4TildePrimePair M T B W δ beta0 S O η t.1 ω).1)) *
            O t.1 ω +
          ∑ t : Fin T, (M.vStar - inner ℝ M.thetaStar
            (M.barPhi (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω) :=
      funext fun ω ↦ alg4BanditLoss_def M T B W δ beta0 S O η ω
    rw [heq]
    refine (Finset.measurable_sum Finset.univ fun t _ ↦ ?_).add
      (Finset.measurable_sum Finset.univ fun t _ ↦ ?_)
    · have hm := alg4_measurable h_pre_ctx h_ctx_act h_act_pre M T B W δ beta0 hS hO hη_meas t.1
      have hSt := (hS t.1).mono ((h_ctx_act t.1).trans (ℱ_act.le t.1)) le_rfl
      have htp := hm.2.2.2.2.2.2.2.2.2.2.2.1.mono ((h_ctx_act t.1).trans (ℱ_act.le t.1)) le_rfl
      have hOt := (hO t.1).mono (ℱ_act.le t.1) le_rfl
      exact (((Measurable.of_discrete (f := M.uStar)).comp hSt).sub
        ((Measurable.of_discrete (f := fun p : Fin K × Fin A ↦
          inner ℝ M.thetaStar (M.phi p.1 p.2))).comp (hSt.prodMk htp))).mul hOt
    · have hm := alg4_measurable h_pre_ctx h_ctx_act h_act_pre M T B W δ beta0 hS hO hη_meas t.1
      have hht := hm.2.2.2.2.2.2.2.2.1.mono
        ((h_pre_ctx t.1).trans ((h_ctx_act t.1).trans (ℱ_act.le t.1))) le_rfl
      have hOt := (hO t.1).mono (ℱ_act.le t.1) le_rfl
      exact (measurable_const.sub ((Measurable.of_discrete (f := fun a : Fin A ↦
        inner ℝ M.thetaStar (M.barPhi a))).comp hht)).mul (measurable_const.sub hOt)
  have hm_prin : Measurable (alg4LearnPrincipalPart M T B W δ beta0 S O η) := by
    have heq : alg4LearnPrincipalPart M T B W δ beta0 S O η = fun ω ↦
        ∑ t : Fin T, (∑ k : Fin K,
            (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2 k *
              ((∑ a₁ : Fin A, if (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 = a₁
                  then inner ℝ M.thetaStar (M.phi k a₁) else 0) -
                (∑ a₂ : Fin A, if (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1 = a₂
                  then inner ℝ M.thetaStar (M.phi k a₂) else 0))) *
          (1 - O t.1 ω) := by
      ext ω
      rw [alg4LearnPrincipalPart_def]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      congr 1
      rw [inner_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right, inner_sub_right]; simp
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
    have hm := alg4_measurable h_pre_ctx h_ctx_act h_act_pre M T B W δ beta0 hS hO hη_meas t.1
    have hle : ℱ_pre t.1 ≤ mΩ := (h_pre_ctx t.1).trans ((h_ctx_act t.1).trans (ℱ_act.le t.1))
    have hp := hm.2.2.2.2.2.2.2.1.mono hle le_rfl
    have ha₁ := hm.2.2.2.2.2.1.mono hle le_rfl
    have ha₂ := hm.2.2.2.2.2.2.2.2.1.mono hle le_rfl
    have hOt := (hO t.1).mono (ℱ_act.le t.1) le_rfl
    refine (Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply k).comp hp).mul ((Finset.measurable_sum Finset.univ fun a₁ _ ↦
        Measurable.ite (ha₁ (measurableSet_singleton a₁)) measurable_const measurable_const).sub
        (Finset.measurable_sum Finset.univ fun a₂ _ ↦
          Measurable.ite (ha₂ (measurableSet_singleton a₂)) measurable_const
            measurable_const))).mul (measurable_const.sub hOt)
  have hm_mis : Measurable (alg4CovariateMismatch M T B W δ beta0 S O η) := by
    have heq : alg4CovariateMismatch M T B W δ beta0 S O η = fun ω ↦
        ∑ t : Fin T, (1 - O t.1 ω) * min 1
          (Matrix.quadNorm (alg4TildeV M T B W δ beta0 S O η t.1 ω)⁻¹
            (M.barPhi (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 -
              M.phi (S t.1 ω) (alg4Action M T B W δ beta0 S O η t.1 ω))) :=
      funext fun ω ↦ alg4CovariateMismatch_def M T B W δ beta0 S O η ω
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
    have hm := alg4_measurable h_pre_ctx h_ctx_act h_act_pre M T B W δ beta0 hS hO hη_meas t.1
    have hV := hm.1.mono ((h_pre_ctx t.1).trans ((h_ctx_act t.1).trans (ℱ_act.le t.1))) le_rfl
    have ha := hm.2.2.2.2.2.1.mono
      ((h_pre_ctx t.1).trans ((h_ctx_act t.1).trans (ℱ_act.le t.1))) le_rfl
    have hSt := (hS t.1).mono ((h_ctx_act t.1).trans (ℱ_act.le t.1)) le_rfl
    have hact := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono (ℱ_act.le t.1) le_rfl
    have hOt := (hO t.1).mono (ℱ_act.le t.1) le_rfl
    have hw : Measurable (fun ω ↦ M.barPhi (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 -
        M.phi (S t.1 ω) (alg4Action M T B W δ beta0 S O η t.1 ω)) :=
      ((Measurable.of_discrete (f := M.barPhi)).comp ha).sub
        ((Measurable.of_discrete (f := fun p : Fin K × Fin A ↦ M.phi p.1 p.2)).comp
          (hSt.prodMk hact))
    exact (measurable_const.sub hOt).mul
      (measurable_const.min (measurable_quadNorm_inv_of hV hw))
  have hm_zeta : Measurable (alg4ZetaSum M T δ S) := by
    have heq : alg4ZetaSum M T δ S = fun ω ↦ ∑ t : Fin T, ∑ k : Fin K, alg4Zeta M T δ S t.1 ω k :=
      funext fun ω ↦ alg4ZetaSum_def M T δ S ω
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun t _ ↦
      Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    have hm := alg4_measurable h_pre_ctx h_ctx_act h_act_pre M T B W δ beta0 hS hO hη_meas t.1
    exact (measurable_pi_apply k).comp
      (hm.2.2.2.2.1.mono ((h_pre_ctx t.1).trans ((h_ctx_act t.1).trans (ℱ_act.le t.1))) le_rfl)
  have hbd_bandit : ∀ ω, 0 ≤ alg4BanditLoss M T B W δ beta0 S O η ω ∧
      alg4BanditLoss M T B W δ beta0 S O η ω ≤ (T : ℝ) := fun ω ↦ by
    rw [alg4BanditLoss_def]
    have hsum1 : 0 ≤ ∑ t : Fin T, (M.uStar (S t.1 ω) - inner ℝ M.thetaStar
          (M.phi (S t.1 ω) (alg4TildePrimePair M T B W δ beta0 S O η t.1 ω).1)) * O t.1 ω +
        ∑ t : Fin T, (M.vStar - inner ℝ M.thetaStar
          (M.barPhi (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω) := by
      refine add_nonneg (Finset.sum_nonneg fun t _ ↦ mul_nonneg (sub_nonneg.mpr
        (M.inner_phi_le_uStar _ _)) (by rcases hO_bin t.1 ω with h | h <;> simp [h]))
        (Finset.sum_nonneg fun t _ ↦ mul_nonneg (sub_nonneg.mpr (M.inner_barPhi_le_vStar _))
          (by rcases hO_bin t.1 ω with h | h <;> simp [h]))
    have hsum2 : ∑ t : Fin T, (M.uStar (S t.1 ω) - inner ℝ M.thetaStar
          (M.phi (S t.1 ω) (alg4TildePrimePair M T B W δ beta0 S O η t.1 ω).1)) * O t.1 ω +
        ∑ t : Fin T, (M.vStar - inner ℝ M.thetaStar
          (M.barPhi (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω) ≤
        (T : ℝ) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ t : Fin T, ((M.uStar (S t.1 ω) - inner ℝ M.thetaStar
              (M.phi (S t.1 ω) (alg4TildePrimePair M T B W δ beta0 S O η t.1 ω).1)) * O t.1 ω +
            (M.vStar - inner ℝ M.thetaStar
              (M.barPhi (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω))
          ≤ ∑ _t : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
            have h1 : M.uStar (S t.1 ω) - inner ℝ M.thetaStar
                (M.phi (S t.1 ω) (alg4TildePrimePair M T B W δ beta0 S O η t.1 ω).1) ≤ 1 := by
              linarith [(M.uStar_mem_Icc_of_unit_rewards hReward (S t.1 ω)).2,
                (hReward (S t.1 ω) (alg4TildePrimePair M T B W δ beta0 S O η t.1 ω).1).1]
            have h2 : M.vStar - inner ℝ M.thetaStar
                (M.barPhi (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1) ≤ 1 := by
              linarith [(M.vStar_mem_Icc_of_unit_rewards hReward).2,
                (M.inner_thetaStar_barPhi_mem_Icc hReward
                  (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1).1]
            rcases hO_bin t.1 ω with h | h <;> simp [h, h1, h2]
        _ = (T : ℝ) := by simp
    exact ⟨hsum1, hsum2⟩
  have hbd_prin : ∀ ω, |alg4LearnPrincipalPart M T B W δ beta0 S O η ω| ≤ 2 * W * L * T := by
    intro ω
    rw [alg4LearnPrincipalPart_def]
    calc |∑ t : Fin T, inner ℝ M.thetaStar (∑ k,
            (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2 k •
              (M.phi k (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 -
                M.phi k (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω)|
        ≤ ∑ t : Fin T, |inner ℝ M.thetaStar (∑ k,
            (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).2.2 k •
              (M.phi k (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1 -
                M.phi k (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin T, 2 * W * L := Finset.sum_le_sum fun t _ ↦ by
          have hmem := alg4_tilde_dist_mem M hT B hW hδ0 hδ1 beta0 S O η t.1 ω
          have hnorm := norm_weighted_phi_sub_le hmem hφ
            (alg4TildeTuple M T B W δ beta0 S O η t.1 ω).1
            (alg4HatTuple M T B W δ beta0 S O η t.1 ω).1
          have h1O : |1 - O t.1 ω| ≤ 1 := by rcases hO_bin t.1 ω with h | h <;> simp [h]
          rw [abs_mul]
          calc |inner ℝ M.thetaStar _| * |1 - O t.1 ω|
              ≤ (W * (2 * L)) * 1 := mul_le_mul
                ((abs_real_inner_le_norm _ _).trans
                  (mul_le_mul hθ hnorm (norm_nonneg _) hW.le)) h1O (abs_nonneg _) (by positivity)
            _ = 2 * W * L := by ring
      _ = 2 * W * L * T := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hint_bandit : Integrable (alg4BanditLoss M T B W δ beta0 S O η) P :=
    Integrable.of_bound hm_bandit.aestronglyMeasurable T (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hbd_bandit ω).1]; exact (hbd_bandit ω).2)
  have hint_prin : Integrable (alg4LearnPrincipalPart M T B W δ beta0 S O η) P :=
    Integrable.of_bound hm_prin.aestronglyMeasurable (2 * W * L * T)
      (ae_of_all _ fun ω ↦ hbd_prin ω)
  let rem : Ω → ℝ := fun ω ↦
    alg4OptPart M T B W δ beta0 S O η ω + alg4LearnContextBias M T B W δ beta0 S O η ω
  have hrem_eq : rem = fun ω ↦ alg4BanditLoss M T B W δ beta0 S O η ω -
      alg4LearnPrincipalPart M T B W δ beta0 S O η ω := funext fun ω ↦ by
    dsimp only [rem]; linarith [alg4BanditLoss_eq_decomp M T B W δ beta0 S O η ω]
  have hint_rem : Integrable rem P := by rw [hrem_eq]; exact hint_bandit.sub hint_prin
  have hrem_bd : ∀ ω, rem ω ≤ (1 + 2 * W * L) * T := fun ω ↦ by
    rw [hrem_eq]
    have h1 := (hbd_bandit ω).2
    have h2 := (abs_le.mp (hbd_prin ω)).1
    linarith
  have hm_mis_bd : ∀ ω, ‖alg4CovariateMismatch M T B W δ beta0 S O η ω‖ ≤ T := fun ω ↦ by
    rw [alg4CovariateMismatch_def, Real.norm_of_nonneg (Finset.sum_nonneg fun t _ ↦
      mul_nonneg (by rcases hO_bin t.1 ω with h | h <;> simp [h])
        (le_min zero_le_one (Matrix.quadNorm_nonneg _ _)))]
    calc ∑ t : Fin T, (1 - O t.1 ω) * min 1 _
        ≤ ∑ _t : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
          have h1O : 0 ≤ 1 - O t.1 ω ∧ 1 - O t.1 ω ≤ 1 := by
            rcases hO_bin t.1 ω with h | h <;> simp [h]
          exact (mul_le_mul h1O.2 (min_le_left _ _)
            (le_min zero_le_one (Matrix.quadNorm_nonneg _ _)) zero_le_one).trans_eq (one_mul 1)
      _ = T := by simp
  have hint_mis : Integrable (alg4CovariateMismatch M T B W δ beta0 S O η) P :=
    Integrable.of_bound hm_mis.aestronglyMeasurable T (ae_of_all _ hm_mis_bd)
  let Zb : ℝ := Real.sqrt (2 * Real.log (2 * K * T / δ)) + 7 * Real.log (2 * K * T / δ) / 3
  have hlog_KT : 0 ≤ Real.log (2 * K * T / δ) := by
    have hK : (1 : ℝ) ≤ K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
    have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
    exact Real.log_nonneg ((one_le_div hδ0).mpr (by nlinarith))
  have hm_zeta_bd : ∀ ω, ‖alg4ZetaSum M T δ S ω‖ ≤ (T : ℝ) * K * Zb := fun ω ↦ by
    have hnn : 0 ≤ alg4ZetaSum M T δ S ω := by
      rw [alg4ZetaSum_def]
      exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k _ ↦ by
        rw [alg4Zeta_def]; exact contextConfRadius_nonneg (Nat.pos_of_ne_zero (NeZero.ne K))
          hT hδ0 hδ1 _ _
    rw [Real.norm_of_nonneg hnn, alg4ZetaSum_def]
    calc ∑ t : Fin T, ∑ k : Fin K, alg4Zeta M T δ S t.1 ω k
        ≤ ∑ _t : Fin T, ∑ _k : Fin K, Zb := Finset.sum_le_sum fun t _ ↦
          Finset.sum_le_sum fun k _ ↦ by
            rw [alg4Zeta_def]; dsimp only; rw [contextConfRadius_def]
            have hp_icc : alg4PHat M S t.1 ω k ∈ Set.Icc (0 : ℝ) 1 := by
              rw [alg4PHat_def]; exact empContextDist_mem_Icc (fun i ↦ S i ω) t.1 k
            have hp_prod : 2 * alg4PHat M S t.1 ω k * (1 - alg4PHat M S t.1 ω k) ≤ 2 := by
              have h1 : alg4PHat M S t.1 ω k * (1 - alg4PHat M S t.1 ω k) ≤ 1 :=
                (mul_le_mul hp_icc.2 (by linarith [hp_icc.1])
                  (sub_nonneg.mpr hp_icc.2) zero_le_one).trans_eq (one_mul 1)
              linarith
            have hs1 : Real.sqrt (2 * alg4PHat M S t.1 ω k * (1 - alg4PHat M S t.1 ω k) *
                  Real.log (2 * K * T / δ) / max (contextCount (fun i ↦ S i ω) k t.1 : ℝ) 1) ≤
                Real.sqrt (2 * Real.log (2 * K * T / δ)) := by
              have hnum_nn : 0 ≤ 2 * alg4PHat M S t.1 ω k * (1 - alg4PHat M S t.1 ω k) *
                  Real.log (2 * K * T / δ) :=
                mul_nonneg (by nlinarith [hp_icc.1, hp_icc.2]) hlog_KT
              refine Real.sqrt_le_sqrt
                ((div_le_self hnum_nn (le_max_right _ _)).trans ?_)
              exact mul_le_mul_of_nonneg_right hp_prod hlog_KT
            have hs2 : 7 * Real.log (2 * K * T / δ) /
                  (3 * max ((contextCount (fun i ↦ S i ω) k t.1 : ℝ) - 1) 1) ≤
                7 * Real.log (2 * K * T / δ) / 3 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num)
                (by linarith [le_max_right ((contextCount (fun i ↦ S i ω) k t.1 : ℝ) - 1) 1])
            exact add_le_add hs1 hs2
      _ = (T : ℝ) * K * Zb := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hint_zeta : Integrable (alg4ZetaSum M T δ S) P :=
    Integrable.of_bound hm_zeta.aestronglyMeasurable ((T : ℝ) * K * Zb) (ae_of_all _ hm_zeta_bd)
  set γ := alg3Gamma d T W L δ
  have hγ_nn : 0 ≤ γ := zero_le_one.trans (one_le_alg3Gamma d T W L δ)
  let G := alg4GoodEvent M T B W δ beta0 S O η
  have hG_meas : MeasurableSet G :=
    measurableSet_alg4GoodEvent h_pre_ctx h_ctx_act h_act_pre M T B W δ beta0 hS hO hη_meas
  let rhs : Ω → ℝ := fun ω ↦
    Real.sqrt (8 * T * d * γ ^ 2 * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) +
      2 * γ * alg4CovariateMismatch M T B W δ beta0 S O η ω +
      (6 + 4 * γ) * W * L * alg4ZetaSum M T δ S ω
  have hrhs_nn : ∀ ω, 0 ≤ rhs ω := fun ω ↦ by
    have h1 : 0 ≤ alg4CovariateMismatch M T B W δ beta0 S O η ω := by
      rw [alg4CovariateMismatch_def]
      exact Finset.sum_nonneg fun t _ ↦
        mul_nonneg (by rcases hO_bin t.1 ω with h | h <;> simp [h])
          (le_min zero_le_one (Matrix.quadNorm_nonneg _ _))
    have h2 : 0 ≤ alg4ZetaSum M T δ S ω := by
      rw [alg4ZetaSum_def]
      exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k _ ↦ by
        rw [alg4Zeta_def]; exact contextConfRadius_nonneg (Nat.pos_of_ne_zero (NeZero.ne K))
          hT hδ0 hδ1 _ _
    dsimp only [rhs]; positivity
  have hint_rhs : Integrable rhs P :=
    ((integrable_const _).add (hint_mis.const_mul (2 * γ))).add
      (hint_zeta.const_mul ((6 + 4 * γ) * W * L))
  have hint_ind : Integrable (Gᶜ.indicator fun _ ↦ (1 + 2 * W * L) * (T : ℝ)) P :=
    (integrable_const _).indicator hG_meas.compl
  have hpw : ∀ ω, rem ω ≤ rhs ω + Gᶜ.indicator (fun _ ↦ (1 + 2 * W * L) * (T : ℝ)) ω := fun ω ↦ by
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), add_zero]
      exact alg4_pathwise_on_good_event M T B hW beta0 S O η hφ hReward hO_bin hθ hω
    · rw [Set.indicator_of_mem (Set.mem_compl hω)]
      linarith [hrem_bd ω, hrhs_nn ω]
  have hrhs_int_eq : ∫ ω, rhs ω ∂P =
      Real.sqrt (8 * T * d * γ ^ 2 * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) +
        2 * γ * ∫ ω, alg4CovariateMismatch M T B W δ beta0 S O η ω ∂P +
        (6 + 4 * γ) * W * L * ∫ ω, alg4ZetaSum M T δ S ω ∂P := by
    let c0 : ℝ := Real.sqrt (8 * T * d * γ ^ 2 * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d))
    have hsum1 : ∫ ω, (c0 + 2 * γ * alg4CovariateMismatch M T B W δ beta0 S O η ω) ∂P =
        c0 + 2 * γ * ∫ ω, alg4CovariateMismatch M T B W δ beta0 S O η ω ∂P := by
      rw [integral_add (integrable_const c0) (hint_mis.const_mul (2 * γ)),
        integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
    have hf1 : Integrable (fun ω ↦ c0 + 2 * γ * alg4CovariateMismatch M T B W δ beta0 S O η ω)
        P := (integrable_const c0).add (hint_mis.const_mul (2 * γ))
    change ∫ ω, (c0 + 2 * γ * alg4CovariateMismatch M T B W δ beta0 S O η ω) +
        (6 + 4 * γ) * W * L * alg4ZetaSum M T δ S ω ∂P = _
    rw [integral_add hf1 (hint_zeta.const_mul ((6 + 4 * γ) * W * L)), hsum1, integral_const_mul]
  have hrem_int : ∫ ω, rem ω ∂P ≤
      Real.sqrt (8 * T * d * γ ^ 2 * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) +
      2 * γ * ∫ ω, alg4CovariateMismatch M T B W δ beta0 S O η ω ∂P +
      (6 + 4 * γ) * W * L * ∫ ω, alg4ZetaSum M T δ S ω ∂P +
      3 * (1 + 2 * W * L) * T * δ := by
    calc ∫ ω, rem ω ∂P
        ≤ ∫ ω, (rhs ω + Gᶜ.indicator (fun _ ↦ (1 + 2 * W * L) * (T : ℝ)) ω) ∂P :=
          integral_mono hint_rem (hint_rhs.add hint_ind) hpw
      _ = ∫ ω, rhs ω ∂P + ∫ ω, Gᶜ.indicator (fun _ ↦ (1 + 2 * W * L) * (T : ℝ)) ω ∂P :=
          integral_add hint_rhs hint_ind
      _ = (Real.sqrt (8 * T * d * γ ^ 2 * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) +
            2 * γ * ∫ ω, alg4CovariateMismatch M T B W δ beta0 S O η ω ∂P +
            (6 + 4 * γ) * W * L * ∫ ω, alg4ZetaSum M T δ S ω ∂P) +
            P.real Gᶜ * ((1 + 2 * W * L) * (T : ℝ)) := by
          rw [hrhs_int_eq, integral_indicator hG_meas.compl, setIntegral_const, smul_eq_mul,
            measureReal_def]
      _ ≤ (Real.sqrt (8 * T * d * γ ^ 2 * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) +
            2 * γ * ∫ ω, alg4CovariateMismatch M T B W δ beta0 S O η ω ∂P +
            (6 + 4 * γ) * W * L * ∫ ω, alg4ZetaSum M T δ S ω ∂P) +
            (3 * δ) * ((1 + 2 * W * L) * (T : ℝ)) := by
          gcongr
          exact alg4_good_event_compl_le h_pre_ctx h_ctx_act h_act_pre M B W δ beta0 hS hO
            hη_meas hη hS_indep hS_dist hW hδ0 hδ1 hθ
      _ = Real.sqrt (8 * T * d * γ ^ 2 * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) +
            2 * γ * ∫ ω, alg4CovariateMismatch M T B W δ beta0 S O η ω ∂P +
            (6 + 4 * γ) * W * L * ∫ ω, alg4ZetaSum M T δ S ω ∂P +
            3 * (1 + 2 * W * L) * T * δ := by ring
  have hprin_int := alg4_learn_principal_integral_le h_pre_ctx h_ctx_act h_act_pre M T hB hW hδ0
    hδ1 hβ hS hO hη_meas hO_bin hO_cond hθ
  have hsplit_int : ∫ ω, alg4BanditLoss M T B W δ beta0 S O η ω ∂P =
      ∫ ω, alg4LearnPrincipalPart M T B W δ beta0 S O η ω ∂P + ∫ ω, rem ω ∂P := by
    rw [← integral_add hint_prin hint_rem]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [rem]; linarith [alg4BanditLoss_eq_decomp M T B W δ beta0 S O η ω]
  linarith

end RepairedProp3

end Papers.arxiv_2305_18511

end
