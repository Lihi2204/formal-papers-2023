module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Ernest K. Ryu, "Accelerating
   Value Iteration with Anchoring", arXiv:2305.16569 (v2), https://arxiv.org/abs/2305.16569v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Measurable
public import Papers.arxiv_2305_16569.Defs

/-!
# Bellman Consistency Operator: Monotonicity, Chains, and `thm::Anc-VIE`

Formalization of the Bellman operator monotonicity and kernel nonexpansiveness preliminaries,
general monotone iteration chains under `ancVI`, the abstract affine residual identity, one-sided
residual bounds, and `thm::Anc-VIE` with Taylor expansions, rate comparisons against
standard Value Iteration, and distance-to-solution bounds for both `V`- and `Q`-value iterations
in Lee and Ryu (`arXiv:2305.16569v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_16569.bellman_monotonicity_V`,
  `Papers.arxiv_2305_16569.bellman_monotonicity_Q`,
  `Papers.arxiv_2305_16569.optBellman_monotonicity_V`,
  `Papers.arxiv_2305_16569.optBellman_monotonicity_Q`,
  `Papers.arxiv_2305_16569.policyVTransition_nonexp_mono`,
  `Papers.arxiv_2305_16569.policyQTransition_nonexp_mono`: monotonicity of Bellman consistency
  and optimality operators and linearity, nonexpansiveness, and monotonicity of policy transition
  operators.
- `Papers.arxiv_2305_16569.ancVI_monotone_chain_up`,
  `Papers.arxiv_2305_16569.ancVI_monotone_chain_down`,
  `Papers.arxiv_2305_16569.ancVI_le_fixedPoint_of_le`,
  `Papers.arxiv_2305_16569.fixedPoint_le_ancVI_of_ge`,
  `Papers.arxiv_2305_16569.le_fixedPoint_of_le_op`,
  `Papers.arxiv_2305_16569.fixedPoint_le_of_op_le`,
  `Papers.arxiv_2305_16569.bellmanConsistency_V_init_le`,
  `Papers.arxiv_2305_16569.bellmanConsistency_V_init_ge`,
  `Papers.arxiv_2305_16569.bellmanConsistency_Q_init_le`,
  `Papers.arxiv_2305_16569.bellmanConsistency_Q_init_ge`: general monotone chains (valid for
  `0 < γ ≤ 1`), contraction-limit helpers on `BoundedBorelMap X ℝ`, and specializations to
  policy Bellman consistency operators.
- `Papers.arxiv_2305_16569.ancVIE_identity_abstract`,
  `Papers.arxiv_2305_16569.lem_Anc_VIE_1_V`, `Papers.arxiv_2305_16569.lem_Anc_VIE_1_Q`,
  `Papers.arxiv_2305_16569.lem_Anc_VIE_2_1_V`, `Papers.arxiv_2305_16569.lem_Anc_VIE_2_1_Q`,
  `Papers.arxiv_2305_16569.lem_Anc_VIE_2_2_V`, `Papers.arxiv_2305_16569.lem_Anc_VIE_2_2_Q`:
  exact affine residual expansion and one-sided monotone-initialization sandwich bounds.
- `Papers.arxiv_2305_16569.thm_Anc_VIE_rate1_V`, `Papers.arxiv_2305_16569.thm_Anc_VIE_rate1_Q`,
  `Papers.arxiv_2305_16569.thm_Anc_VIE_rate1_taylor`,
  `Papers.arxiv_2305_16569.thm_Anc_VIE_rate1_taylor_V`,
  `Papers.arxiv_2305_16569.thm_Anc_VIE_rate1_taylor_Q`,
  `Papers.arxiv_2305_16569.thm_Anc_VIE_rate2_V`, `Papers.arxiv_2305_16569.thm_Anc_VIE_rate2_Q`,
  `Papers.arxiv_2305_16569.thm_Anc_VIE_rate2_taylor_V`,
  `Papers.arxiv_2305_16569.thm_Anc_VIE_rate2_taylor_Q`,
  `Papers.arxiv_2305_16569.thm_Anc_VIE_dist_le_V`,
  `Papers.arxiv_2305_16569.thm_Anc_VIE_dist_le_Q`,
  `Papers.arxiv_2305_16569.thm_Anc_VIE_lt_vi_V`,
  `Papers.arxiv_2305_16569.thm_Anc_VIE_lt_vi_Q`: `thm::Anc-VIE` convergence bounds, Taylor
  $O(\epsilon^2)$ asymptotics, distance-to-solution bounds, and strict VI rate comparisons.

## Source correspondence

- `AnchoredVI.tex` (`arXiv:2305.16569v2`):
  - `lem::monotonicity` (`L769–L771`): `bellman_monotonicity_V`, `bellman_monotonicity_Q`,
    `optBellman_monotonicity_V`, `optBellman_monotonicity_Q`.
  - `lem::nonexp_prob_kernel` (`L772–L789`): `policyVTransition_nonexp_mono`,
    `policyQTransition_nonexp_mono`.
  - `lem::Anc-VIE-1` (`L800–L833`): `ancVIE_identity_abstract`, `lem_Anc_VIE_1_V`,
    `lem_Anc_VIE_1_Q`.
  - `lem::Inital_cond` (`L862–L889`): `ancVI_monotone_chain_up`, `ancVI_monotone_chain_down`,
    `ancVI_le_fixedPoint_of_le`, `fixedPoint_le_ancVI_of_ge`, `bellmanConsistency_V_init_le`,
    `bellmanConsistency_V_init_ge`, `bellmanConsistency_Q_init_le`,
    `bellmanConsistency_Q_init_ge`.
  - `lem::Anc-VIE-2-1`, `lem::Anc-VIE-2-2` (`L892–L925`): `lem_Anc_VIE_2_1_V`,
    `lem_Anc_VIE_2_1_Q`, `lem_Anc_VIE_2_2_V`, `lem_Anc_VIE_2_2_Q`.
  - `thm::Anc-VIE` (`L270–L289`, `L848–L858`, `L929–L947`), VI rate comparison (`L291–L298`), and
    distance-to-solution bound (`L427–L431`): `thm_Anc_VIE_rate1_V`, `thm_Anc_VIE_rate1_Q`,
    `thm_Anc_VIE_rate1_taylor`, `thm_Anc_VIE_rate2_V`, `thm_Anc_VIE_rate2_Q`,
    `thm_Anc_VIE_dist_le_V`, `thm_Anc_VIE_dist_le_Q`, `thm_Anc_VIE_lt_vi_V`,
    `thm_Anc_VIE_lt_vi_Q`.

## Formalization notes

- Inline strict VI rate comparison (`AnchoredVI.tex:293`): for rate 1 with $\gamma \ge 1/2$, strict
  inequality `rateCoeff₁ γ k < γ^k * (1 + γ)` holds for all $k \ge 1$ (`rateCoeff₁_lt_vi`),
  whereas equality holds at $k = 0$ (`rateCoeff₁_zero_eq_vi`, disproved for strictness at
  `k = 0, γ = 1/2` by `not_rateCoeff₁_lt_vi_at_zero` in `Defs.lean`). Thus `thm_Anc_VIE_lt_vi_V`
  and `thm_Anc_VIE_lt_vi_Q` require `1 ≤ k` in the rate-1 branch and `V₀ ≠ V_pi` (resp.
  `Q₀ ≠ Q_pi`) for strictness of the Bellman residual inequality.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2305_16569

/-! ### Section 1: Monotonicity and Nonexpansiveness Preliminaries -/

/-- Monotonicity of the policy state-value Bellman consistency operator (`lem::monotonicity`,
`AnchoredVI.tex:769–771`). -/
theorem bellman_monotonicity_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (_hγ₁ : γ ≤ 1)
    (π : Kernel S A) [IsMarkovKernel π] {V₁ V₂ : BoundedBorelMap S ℝ}
    (hV : ∀ s, V₁ s ≤ V₂ s) (s : S) :
    M.policyVBellmanOp γ π V₁ s ≤ M.policyVBellmanOp γ π V₂ s :=
  M.policyVBellmanOp_mono hγ₀.le π hV s

/-- Monotonicity of the policy action-value Bellman consistency operator (`lem::monotonicity`,
`AnchoredVI.tex:769–771`). -/
theorem bellman_monotonicity_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (_hγ₁ : γ ≤ 1)
    (π : Kernel S A) [IsMarkovKernel π] {Q₁ Q₂ : BoundedBorelMap (S × A) ℝ}
    (hQ : ∀ sa, Q₁ sa ≤ Q₂ sa) (sa : S × A) :
    M.policyQBellmanOp γ π Q₁ sa ≤ M.policyQBellmanOp γ π Q₂ sa :=
  M.policyQBellmanOp_mono hγ₀.le π hQ sa

/-- Monotonicity of the state-value Bellman optimality function (`lem::monotonicity`,
`AnchoredVI.tex:769–771`). -/
theorem optBellman_monotonicity_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (_hγ₁ : γ ≤ 1)
    {V₁ V₂ : BoundedBorelMap S ℝ} (hV : ∀ s, V₁ s ≤ V₂ s) (s : S) :
    M.optBellmanVFun γ V₁ s ≤ M.optBellmanVFun γ V₂ s :=
  M.optBellmanVFun_mono hγ₀.le hV s

/-- Monotonicity of the action-value Bellman optimality function under measurability of the
actionwise suprema (`lem::monotonicity`, `AnchoredVI.tex:769–771`). -/
theorem optBellman_monotonicity_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (_hγ₁ : γ ≤ 1)
    {Q₁ Q₂ : BoundedBorelMap (S × A) ℝ}
    (hm₁ : Measurable (fun s' ↦ ⨆ a' : A, Q₁ (s', a')))
    (hm₂ : Measurable (fun s' ↦ ⨆ a' : A, Q₂ (s', a')))
    (hQ : ∀ sa, Q₁ sa ≤ Q₂ sa) (sa : S × A) :
    M.optBellmanQFun γ Q₁ sa ≤ M.optBellmanQFun γ Q₂ sa :=
  M.optBellmanQFun_mono hγ₀.le hm₁ hm₂ hQ sa

/-- Linearity, nonexpansiveness, and pointwise monotonicity of the policy state transition
operator (`lem::nonexp_prob_kernel`, `AnchoredVI.tex:772–789`). -/
theorem policyVTransition_nonexp_mono {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π] :
    IsLinearMap ℝ (M.policyVTransition π) ∧
      ‖M.policyVTransition π‖ ≤ 1 ∧
      (∀ V : BoundedBorelMap S ℝ, ‖M.policyVTransition π V‖ ≤ ‖V‖) ∧
      (∀ V₁ V₂ : BoundedBorelMap S ℝ, (∀ s', V₁ s' ≤ V₂ s') →
        ∀ s, M.policyVTransition π V₁ s ≤ M.policyVTransition π V₂ s) :=
  ⟨(M.policyVTransition π).isLinear, M.norm_policyVTransition_le π,
    M.norm_policyVTransition_apply_le π, fun _ _ hV s ↦ M.policyVTransition_mono π hV s⟩

/-- Linearity, nonexpansiveness, and pointwise monotonicity of the policy state-action transition
operator (`lem::nonexp_prob_kernel`, `AnchoredVI.tex:772–789`). -/
theorem policyQTransition_nonexp_mono {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π] :
    IsLinearMap ℝ (M.policyQTransition π) ∧
      ‖M.policyQTransition π‖ ≤ 1 ∧
      (∀ Q : BoundedBorelMap (S × A) ℝ, ‖M.policyQTransition π Q‖ ≤ ‖Q‖) ∧
      (∀ Q₁ Q₂ : BoundedBorelMap (S × A) ℝ, (∀ sa, Q₁ sa ≤ Q₂ sa) →
        ∀ sa, M.policyQTransition π Q₁ sa ≤ M.policyQTransition π Q₂ sa) :=
  ⟨(M.policyQTransition π).isLinear, M.norm_policyQTransition_le π,
    M.norm_policyQTransition_apply_le π, fun _ _ hQ sa ↦ M.policyQTransition_mono π hQ sa⟩

/-! ### Section 2: General Monotone Chain and Contraction-Limit Helpers -/

private lemma ancVI_eval_succ {E X : Type*} [AddCommMonoid E] [Module ℝ E]
    (eval : E → X → ℝ)
    (heval_add : ∀ a b x, eval (a + b) x = eval a x + eval b x)
    (heval_smul : ∀ c a x, eval (c • a) x = c * eval a x)
    (T : E → E) (γ : ℝ) (U₀ : E) (k : ℕ) (x : X) :
    eval (ancVI T γ U₀ (k + 1)) x =
      ancBeta γ (k + 1) * eval U₀ x + (1 - ancBeta γ (k + 1)) * eval (T (ancVI T γ U₀ k)) x := by
  rw [ancVI_succ, heval_add, heval_smul, heval_smul]

/-- Monotone increasing `ancVI` chain (`lem::Inital_cond` upward case, `AnchoredVI.tex:862–889`),
valid for all `γ : ℝ` (including `0 < γ ≤ 1`), any real vector space `E` with a linear evaluation
map `eval : E → X → ℝ`, and any `eval`-monotone operator `T : E → E`. -/
theorem ancVI_monotone_chain_up {E X : Type*} [AddCommMonoid E] [Module ℝ E]
    (eval : E → X → ℝ)
    (heval_add : ∀ a b x, eval (a + b) x = eval a x + eval b x)
    (heval_smul : ∀ c a x, eval (c • a) x = c * eval a x)
    (T : E → E) (hT : ∀ u v, (∀ x, eval u x ≤ eval v x) → ∀ x, eval (T u) x ≤ eval (T v) x)
    (γ : ℝ) {U₀ : E} (hinit : ∀ x, eval U₀ x ≤ eval (T U₀) x) :
    (∀ k, 1 ≤ k → ∀ x,
      eval (ancVI T γ U₀ (k - 1)) x ≤ eval (ancVI T γ U₀ k) x ∧
      eval (ancVI T γ U₀ k) x ≤ eval (T (ancVI T γ U₀ (k - 1))) x ∧
      eval (T (ancVI T γ U₀ (k - 1))) x ≤ eval (T (ancVI T γ U₀ k)) x) ∧
    (∀ k x, eval U₀ x ≤ eval (ancVI T γ U₀ k) x) ∧
    (∀ k x, eval (ancVI T γ U₀ k) x ≤ eval (T (ancVI T γ U₀ k)) x) := by
  let U := ancVI T γ U₀
  have hstep : ∀ k : ℕ,
      (∀ x, eval U₀ x ≤ eval (U k) x) ∧
      (∀ x, eval (U k) x ≤ eval (T (U k)) x) ∧
      (∀ x, eval (U k) x ≤ eval (U (k + 1)) x) ∧
      (∀ x, eval (U (k + 1)) x ≤ eval (T (U k)) x) := by
    intro k
    induction k with
    | zero =>
      have hU0 : ∀ x, eval U₀ x ≤ eval (U 0) x := fun x ↦ by
        dsimp only [U]; rw [ancVI_zero]
      have h0x_0 : ∀ x, eval U₀ x ≤ eval (T (U 0)) x := fun x ↦ by
        dsimp only [U]; rw [ancVI_zero]; exact hinit x
      have h01 : ∀ x, eval (U 0) x ≤ eval (U 1) x := fun x ↦ by
        rw [ancVI_eval_succ eval heval_add heval_smul]
        have h1b : 0 ≤ 1 - ancBeta γ 1 := one_sub_ancBeta_nonneg γ 1
        have h0x := h0x_0 x
        have hU0x := hU0 x
        dsimp only [U] at *
        rw [ancVI_zero] at h0x hU0x ⊢
        nlinarith [ancBeta_pos γ 1]
      have h1T0 : ∀ x, eval (U 1) x ≤ eval (T (U 0)) x := fun x ↦ by
        rw [ancVI_eval_succ eval heval_add heval_smul]
        have hb : 0 ≤ ancBeta γ 1 := (ancBeta_pos γ 1).le
        have h0x := h0x_0 x
        nlinarith
      exact ⟨hU0, fun x ↦ by dsimp only [U]; rw [ancVI_zero]; exact hinit x, h01, h1T0⟩
    | succ m ih =>
      rcases ih with ⟨ih_0m, ih_mTm, ih_mm1, _⟩
      have hTm1 : ∀ x, eval (T (U m)) x ≤ eval (T (U (m + 1))) x :=
        hT (U m) (U (m + 1)) ih_mm1
      have h0m1 : ∀ x, eval U₀ x ≤ eval (U (m + 1)) x := fun x ↦ (ih_0m x).trans (ih_mm1 x)
      have h0Tm1 : ∀ x, eval U₀ x ≤ eval (T (U (m + 1))) x := fun x ↦
        (ih_0m x).trans ((ih_mTm x).trans (hTm1 x))
      have hm1Tm1 : ∀ x, eval (U (m + 1)) x ≤ eval (T (U (m + 1))) x := fun x ↦ by
        have hb : 0 ≤ ancBeta γ (m + 1) := (ancBeta_pos γ (m + 1)).le
        have h1b : 0 ≤ 1 - ancBeta γ (m + 1) := one_sub_ancBeta_nonneg γ (m + 1)
        have h1 : eval (U (m + 1)) x ≤ eval (T (U m)) x := by
          rw [ancVI_eval_succ eval heval_add heval_smul]
          have h0Tm : eval U₀ x ≤ eval (T (U m)) x := (ih_0m x).trans (ih_mTm x)
          nlinarith
        exact h1.trans (hTm1 x)
      have hm1m2 : ∀ x, eval (U (m + 1)) x ≤ eval (U (m + 2)) x := fun x ↦ by
        rw [ancVI_eval_succ eval heval_add heval_smul T γ U₀ m x,
          ancVI_eval_succ eval heval_add heval_smul T γ U₀ (m + 1) x]
        have h1b : 0 ≤ 1 - ancBeta γ (m + 1) := one_sub_ancBeta_nonneg γ (m + 1)
        have hstepT :
            ancBeta γ (m + 1) * eval U₀ x + (1 - ancBeta γ (m + 1)) * eval (T (U m)) x ≤
              ancBeta γ (m + 1) * eval U₀ x + (1 - ancBeta γ (m + 1)) * eval (T (U (m + 1))) x :=
          by nlinarith [hTm1 x]
        have hbeta : ancBeta γ (m + 2) ≤ ancBeta γ (m + 1) := ancBeta_succ_le γ (m + 1)
        have hdiff : 0 ≤ (ancBeta γ (m + 1) - ancBeta γ (m + 2)) *
            (eval (T (U (m + 1))) x - eval U₀ x) :=
          mul_nonneg (sub_nonneg.mpr hbeta) (sub_nonneg.mpr (h0Tm1 x))
        linarith
      have hm2Tm1 : ∀ x, eval (U (m + 2)) x ≤ eval (T (U (m + 1))) x := fun x ↦ by
        rw [ancVI_eval_succ eval heval_add heval_smul T γ U₀ (m + 1) x]
        have hb : 0 ≤ ancBeta γ (m + 2) := (ancBeta_pos γ (m + 2)).le
        have h0x : eval U₀ x ≤ eval (T (U (m + 1))) x := h0Tm1 x
        nlinarith
      exact ⟨h0m1, hm1Tm1, hm1m2, hm2Tm1⟩
  refine ⟨fun k hk x ↦ ?_, fun k x ↦ (hstep k).1 x, fun k x ↦ (hstep k).2.1 x⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  have hm := hstep m
  exact ⟨hm.2.2.1 x, hm.2.2.2 x, hT (U m) (U (m + 1)) hm.2.2.1 x⟩

/-- Monotone decreasing `ancVI` chain (`lem::Inital_cond` downward case, `AnchoredVI.tex:862–889`),
valid for all `γ : ℝ` (including `0 < γ ≤ 1`), any real vector space `E` with a linear evaluation
map `eval : E → X → ℝ`, and any `eval`-monotone operator `T : E → E`. -/
theorem ancVI_monotone_chain_down {E X : Type*} [AddCommMonoid E] [Module ℝ E]
    (eval : E → X → ℝ)
    (heval_add : ∀ a b x, eval (a + b) x = eval a x + eval b x)
    (heval_smul : ∀ c a x, eval (c • a) x = c * eval a x)
    (T : E → E) (hT : ∀ u v, (∀ x, eval u x ≤ eval v x) → ∀ x, eval (T u) x ≤ eval (T v) x)
    (γ : ℝ) {U₀ : E} (hinit : ∀ x, eval (T U₀) x ≤ eval U₀ x) :
    (∀ k, 1 ≤ k → ∀ x,
      eval (ancVI T γ U₀ k) x ≤ eval (ancVI T γ U₀ (k - 1)) x ∧
      eval (T (ancVI T γ U₀ (k - 1))) x ≤ eval (ancVI T γ U₀ k) x ∧
      eval (T (ancVI T γ U₀ k)) x ≤ eval (T (ancVI T γ U₀ (k - 1))) x) ∧
    (∀ k x, eval (ancVI T γ U₀ k) x ≤ eval U₀ x) ∧
    (∀ k x, eval (T (ancVI T γ U₀ k)) x ≤ eval (ancVI T γ U₀ k) x) := by
  let eval' : E → X → ℝ := fun u x ↦ -eval u x
  have hup := ancVI_monotone_chain_up eval'
    (fun a b x ↦ by simp only [eval', heval_add]; ring)
    (fun c a x ↦ by simp only [eval', heval_smul]; ring)
    T (fun u v huv x ↦ neg_le_neg (hT v u (fun y ↦ neg_le_neg_iff.mp (huv y)) x))
    γ (fun x ↦ neg_le_neg (hinit x))
  refine ⟨fun k hk x ↦ ?_, fun k x ↦ neg_le_neg_iff.mp (hup.2.1 k x),
    fun k x ↦ neg_le_neg_iff.mp (hup.2.2 k x)⟩
  rcases hup.1 k hk x with ⟨h1, h2, h3⟩
  exact ⟨neg_le_neg_iff.mp h1, neg_le_neg_iff.mp h2, neg_le_neg_iff.mp h3⟩

/-- Fixed-point upper invariant for `ancVI`: if `T U_star = U_star` and `eval U₀ ≤ eval U_star`,
then `eval (T (U k)) ≤ eval U_star` and `eval (U k) ≤ eval U_star` for all `k` (valid for all
`γ : ℝ`, including `γ = 1` and `0 < γ < 1`). -/
theorem ancVI_le_fixedPoint_of_le {E X : Type*} [AddCommMonoid E] [Module ℝ E]
    (eval : E → X → ℝ)
    (heval_add : ∀ a b x, eval (a + b) x = eval a x + eval b x)
    (heval_smul : ∀ c a x, eval (c • a) x = c * eval a x)
    (T : E → E) (hT : ∀ u v, (∀ x, eval u x ≤ eval v x) → ∀ x, eval (T u) x ≤ eval (T v) x)
    (γ : ℝ) {U₀ U_star : E} (hfix : T U_star = U_star)
    (hinit : ∀ x, eval U₀ x ≤ eval U_star x) :
    (∀ k x, eval (T (ancVI T γ U₀ k)) x ≤ eval U_star x) ∧
    (∀ k x, eval (ancVI T γ U₀ k) x ≤ eval U_star x) := by
  have hle : ∀ k : ℕ, ∀ x, eval (ancVI T γ U₀ k) x ≤ eval U_star x := by
    intro k
    induction k with
    | zero => intro x; rw [ancVI_zero]; exact hinit x
    | succ m ih =>
      intro x
      rw [ancVI_eval_succ eval heval_add heval_smul]
      have hTm : eval (T (ancVI T γ U₀ m)) x ≤ eval U_star x :=
        (hT (ancVI T γ U₀ m) U_star ih x).trans_eq (congrArg (fun u ↦ eval u x) hfix)
      have hb : 0 ≤ ancBeta γ (m + 1) := (ancBeta_pos γ (m + 1)).le
      have h1b : 0 ≤ 1 - ancBeta γ (m + 1) := one_sub_ancBeta_nonneg γ (m + 1)
      have h0x : eval U₀ x ≤ eval U_star x := hinit x
      nlinarith
  exact ⟨fun k x ↦ (hT (ancVI T γ U₀ k) U_star (hle k) x).trans_eq
    (congrArg (fun u ↦ eval u x) hfix), hle⟩

/-- Fixed-point lower invariant for `ancVI`: if `T U_star = U_star` and `eval U_star ≤ eval U₀`,
then `eval U_star ≤ eval (T (U k))` and `eval U_star ≤ eval (U k)` for all `k` (valid for all
`γ : ℝ`, including `γ = 1` and `0 < γ < 1`). -/
theorem fixedPoint_le_ancVI_of_ge {E X : Type*} [AddCommMonoid E] [Module ℝ E]
    (eval : E → X → ℝ)
    (heval_add : ∀ a b x, eval (a + b) x = eval a x + eval b x)
    (heval_smul : ∀ c a x, eval (c • a) x = c * eval a x)
    (T : E → E) (hT : ∀ u v, (∀ x, eval u x ≤ eval v x) → ∀ x, eval (T u) x ≤ eval (T v) x)
    (γ : ℝ) {U₀ U_star : E} (hfix : T U_star = U_star)
    (hinit : ∀ x, eval U_star x ≤ eval U₀ x) :
    (∀ k x, eval U_star x ≤ eval (T (ancVI T γ U₀ k)) x) ∧
    (∀ k x, eval U_star x ≤ eval (ancVI T γ U₀ k) x) := by
  let eval' : E → X → ℝ := fun u x ↦ -eval u x
  have h := ancVI_le_fixedPoint_of_le eval'
    (fun a b x ↦ by simp only [eval', heval_add]; ring)
    (fun c a x ↦ by simp only [eval', heval_smul]; ring)
    T (fun u v huv x ↦ neg_le_neg (hT v u (fun y ↦ neg_le_neg_iff.mp (huv y)) x))
    γ hfix (fun x ↦ neg_le_neg (hinit x))
  exact ⟨fun k x ↦ neg_le_neg_iff.mp (h.1 k x), fun k x ↦ neg_le_neg_iff.mp (h.2 k x)⟩

private lemma contractingWith_bb_of_lip {X : Type*} [MeasurableSpace X]
    {T : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hT_lip : ∀ f g, ‖T f - T g‖ ≤ γ * ‖f - g‖) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  change dist (T f) (T g) ≤ γ * dist f g
  rw [dist_eq_norm, dist_eq_norm]
  exact hT_lip f g

private lemma tendsto_iterate_eval_bb {X : Type*} [MeasurableSpace X]
    {T : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hT_lip : ∀ f g, ‖T f - T g‖ ≤ γ * ‖f - g‖)
    {U_star : BoundedBorelMap X ℝ} (hfix : T U_star = U_star)
    (U : BoundedBorelMap X ℝ) (x : X) :
    Tendsto (fun n ↦ (T^[n] U) x) atTop (𝓝 (U_star x)) := by
  have hc := contractingWith_bb_of_lip hγ₀ hγ₁ hT_lip
  have hfp : hc.fixedPoint T = U_star := (hc.fixedPoint_unique hfix).symm
  have hlim : Tendsto (fun n ↦ T^[n] U) atTop (𝓝 U_star) :=
    hfp ▸ hc.tendsto_iterate_fixedPoint U
  simpa only [Function.comp_def, BoundedBorelMap.evalCLM_apply] using
    ((BoundedBorelMap.evalCLM (X := X) (E := ℝ) x).continuous.tendsto U_star).comp hlim

/-- Contraction-limit order helper on `BoundedBorelMap X ℝ`: if `0 ≤ γ < 1`, `T` is
`γ`-contractive and pointwise monotone with fixed point `U_star`, and `∀ x, U x ≤ T U x`, then
`∀ x, U x ≤ U_star x`. -/
theorem le_fixedPoint_of_le_op {X : Type*} [MeasurableSpace X]
    {T : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hT_lip : ∀ f g, ‖T f - T g‖ ≤ γ * ‖f - g‖)
    (hT_mono : ∀ f g, (∀ x, f x ≤ g x) → ∀ x, T f x ≤ T g x)
    {U U_star : BoundedBorelMap X ℝ} (hfix : T U_star = U_star)
    (hU : ∀ x, U x ≤ T U x) (x : X) : U x ≤ U_star x := by
  have hmono : ∀ n : ℕ, ∀ y, U y ≤ (T^[n] U) y := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n ih =>
      exact fun y ↦ (hU y).trans (Function.iterate_succ_apply' T n U ▸ hT_mono _ _ ih y)
  exact ge_of_tendsto' (tendsto_iterate_eval_bb hγ₀ hγ₁ hT_lip hfix U x) fun n ↦ hmono n x

/-- Contraction-limit order helper on `BoundedBorelMap X ℝ`: if `0 ≤ γ < 1`, `T` is
`γ`-contractive and pointwise monotone with fixed point `U_star`, and `∀ x, T U x ≤ U x`, then
`∀ x, U_star x ≤ U x`. -/
theorem fixedPoint_le_of_op_le {X : Type*} [MeasurableSpace X]
    {T : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hT_lip : ∀ f g, ‖T f - T g‖ ≤ γ * ‖f - g‖)
    (hT_mono : ∀ f g, (∀ x, f x ≤ g x) → ∀ x, T f x ≤ T g x)
    {U U_star : BoundedBorelMap X ℝ} (hfix : T U_star = U_star)
    (hU : ∀ x, T U x ≤ U x) (x : X) : U_star x ≤ U x := by
  have hmono : ∀ n : ℕ, ∀ y, (T^[n] U) y ≤ U y := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n ih =>
      exact fun y ↦ (Function.iterate_succ_apply' T n U ▸ hT_mono _ _ ih y).trans (hU y)
  exact le_of_tendsto' (tendsto_iterate_eval_bb hγ₀ hγ₁ hT_lip hfix U x) fun n ↦ hmono n x

/-- Specialization of `lem::Inital_cond` (`AnchoredVI.tex:862–889`) to the $V$-space Bellman
consistency operator when `V₀ ≤ T^π V₀` and `0 < γ < 1`. -/
theorem bellmanConsistency_V_init_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] {V₀ : BoundedBorelMap S ℝ}
    (hinit : ∀ s, V₀ s ≤ M.policyVBellmanOp γ π V₀ s) :
    let T := M.policyVBellmanOp γ π
    let V := ancVI T γ V₀
    let V_pi := M.policyVValue hγ₀.le hγ₁ π
    (∀ k, 1 ≤ k → ∀ s,
      V (k - 1) s ≤ V k s ∧
      V k s ≤ T (V (k - 1)) s ∧
      T (V (k - 1)) s ≤ T (V k) s ∧
      T (V k) s ≤ V_pi s) ∧
    (∀ k s, V₀ s ≤ V k s ∧ V k s ≤ T (V k) s ∧ T (V k) s ≤ V_pi s ∧ V k s ≤ V_pi s) := by
  intro T V V_pi
  have hchain := ancVI_monotone_chain_up (fun (f : BoundedBorelMap S ℝ) s ↦ f s)
    BoundedBorelMap.add_apply (fun c f s ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T (fun _ _ hf s ↦ M.policyVBellmanOp_mono hγ₀.le π hf s) γ hinit
  have hlip : ∀ f g, ‖T f - T g‖ ≤ γ * ‖f - g‖ := fun f g ↦
    (M.norm_policyVBellmanOp_sub_le γ π f g).trans_eq (by rw [abs_of_pos hγ₀])
  have hV0_le : ∀ s, V₀ s ≤ V_pi s := fun s ↦
    le_fixedPoint_of_le_op hγ₀.le hγ₁ hlip (fun _ _ hf s' ↦ M.policyVBellmanOp_mono hγ₀.le π hf s')
      (M.policyVBellmanOp_policyVValue hγ₀.le hγ₁ π) hinit s
  have hfp := ancVI_le_fixedPoint_of_le (fun (f : BoundedBorelMap S ℝ) s ↦ f s)
    BoundedBorelMap.add_apply (fun c f s ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T (fun _ _ hf s ↦ M.policyVBellmanOp_mono hγ₀.le π hf s) γ
    (M.policyVBellmanOp_policyVValue hγ₀.le hγ₁ π) hV0_le
  refine ⟨fun k hk s ↦ ?_, fun k s ↦ ⟨hchain.2.1 k s, hchain.2.2 k s, hfp.1 k s, hfp.2 k s⟩⟩
  rcases hchain.1 k hk s with ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3, hfp.1 k s⟩

/-- Specialization of `lem::Inital_cond` (`AnchoredVI.tex:862–889`) to the $V$-space Bellman
consistency operator when `T^π V₀ ≤ V₀` and `0 < γ < 1`. -/
theorem bellmanConsistency_V_init_ge {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] {V₀ : BoundedBorelMap S ℝ}
    (hinit : ∀ s, M.policyVBellmanOp γ π V₀ s ≤ V₀ s) :
    let T := M.policyVBellmanOp γ π
    let V := ancVI T γ V₀
    let V_pi := M.policyVValue hγ₀.le hγ₁ π
    (∀ k, 1 ≤ k → ∀ s,
      V k s ≤ V (k - 1) s ∧
      T (V (k - 1)) s ≤ V k s ∧
      T (V k) s ≤ T (V (k - 1)) s ∧
      V_pi s ≤ T (V k) s) ∧
    (∀ k s, V k s ≤ V₀ s ∧ T (V k) s ≤ V k s ∧ V_pi s ≤ T (V k) s ∧ V_pi s ≤ V k s) := by
  intro T V V_pi
  have hchain := ancVI_monotone_chain_down (fun (f : BoundedBorelMap S ℝ) s ↦ f s)
    BoundedBorelMap.add_apply (fun c f s ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T (fun _ _ hf s ↦ M.policyVBellmanOp_mono hγ₀.le π hf s) γ hinit
  have hlip : ∀ f g, ‖T f - T g‖ ≤ γ * ‖f - g‖ := fun f g ↦
    (M.norm_policyVBellmanOp_sub_le γ π f g).trans_eq (by rw [abs_of_pos hγ₀])
  have hle_V0 : ∀ s, V_pi s ≤ V₀ s := fun s ↦
    fixedPoint_le_of_op_le hγ₀.le hγ₁ hlip (fun _ _ hf s' ↦ M.policyVBellmanOp_mono hγ₀.le π hf s')
      (M.policyVBellmanOp_policyVValue hγ₀.le hγ₁ π) hinit s
  have hfp := fixedPoint_le_ancVI_of_ge (fun (f : BoundedBorelMap S ℝ) s ↦ f s)
    BoundedBorelMap.add_apply (fun c f s ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T (fun _ _ hf s ↦ M.policyVBellmanOp_mono hγ₀.le π hf s) γ
    (M.policyVBellmanOp_policyVValue hγ₀.le hγ₁ π) hle_V0
  refine ⟨fun k hk s ↦ ?_, fun k s ↦ ⟨hchain.2.1 k s, hchain.2.2 k s, hfp.1 k s, hfp.2 k s⟩⟩
  rcases hchain.1 k hk s with ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3, hfp.1 k s⟩

/-- Specialization of `lem::Inital_cond` (`AnchoredVI.tex:862–889`) to the $Q$-space Bellman
consistency operator when `Q₀ ≤ T^π Q₀` and `0 < γ < 1`. -/
theorem bellmanConsistency_Q_init_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] {Q₀ : BoundedBorelMap (S × A) ℝ}
    (hinit : ∀ sa, Q₀ sa ≤ M.policyQBellmanOp γ π Q₀ sa) :
    let T := M.policyQBellmanOp γ π
    let Q := ancVI T γ Q₀
    let Q_pi := M.policyQValue hγ₀.le hγ₁ π
    (∀ k, 1 ≤ k → ∀ sa,
      Q (k - 1) sa ≤ Q k sa ∧
      Q k sa ≤ T (Q (k - 1)) sa ∧
      T (Q (k - 1)) sa ≤ T (Q k) sa ∧
      T (Q k) sa ≤ Q_pi sa) ∧
    (∀ k sa, Q₀ sa ≤ Q k sa ∧ Q k sa ≤ T (Q k) sa ∧ T (Q k) sa ≤ Q_pi sa ∧ Q k sa ≤ Q_pi sa) := by
  intro T Q Q_pi
  have hchain := ancVI_monotone_chain_up (fun (f : BoundedBorelMap (S × A) ℝ) sa ↦ f sa)
    BoundedBorelMap.add_apply (fun c f sa ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T (fun _ _ hf sa ↦ M.policyQBellmanOp_mono hγ₀.le π hf sa) γ hinit
  have hlip : ∀ f g, ‖T f - T g‖ ≤ γ * ‖f - g‖ := fun f g ↦
    (M.norm_policyQBellmanOp_sub_le γ π f g).trans_eq (by rw [abs_of_pos hγ₀])
  have hQ0_le : ∀ sa, Q₀ sa ≤ Q_pi sa := fun sa ↦
    le_fixedPoint_of_le_op hγ₀.le hγ₁ hlip
      (fun _ _ hf sa' ↦ M.policyQBellmanOp_mono hγ₀.le π hf sa')
      (M.policyQBellmanOp_policyQValue hγ₀.le hγ₁ π) hinit sa
  have hfp := ancVI_le_fixedPoint_of_le (fun (f : BoundedBorelMap (S × A) ℝ) sa ↦ f sa)
    BoundedBorelMap.add_apply (fun c f sa ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T (fun _ _ hf sa ↦ M.policyQBellmanOp_mono hγ₀.le π hf sa) γ
    (M.policyQBellmanOp_policyQValue hγ₀.le hγ₁ π) hQ0_le
  refine ⟨fun k hk sa ↦ ?_, fun k sa ↦ ⟨hchain.2.1 k sa, hchain.2.2 k sa, hfp.1 k sa, hfp.2 k sa⟩⟩
  rcases hchain.1 k hk sa with ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3, hfp.1 k sa⟩

/-- Specialization of `lem::Inital_cond` (`AnchoredVI.tex:862–889`) to the $Q$-space Bellman
consistency operator when `T^π Q₀ ≤ Q₀` and `0 < γ < 1`. -/
theorem bellmanConsistency_Q_init_ge {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] {Q₀ : BoundedBorelMap (S × A) ℝ}
    (hinit : ∀ sa, M.policyQBellmanOp γ π Q₀ sa ≤ Q₀ sa) :
    let T := M.policyQBellmanOp γ π
    let Q := ancVI T γ Q₀
    let Q_pi := M.policyQValue hγ₀.le hγ₁ π
    (∀ k, 1 ≤ k → ∀ sa,
      Q k sa ≤ Q (k - 1) sa ∧
      T (Q (k - 1)) sa ≤ Q k sa ∧
      T (Q k) sa ≤ T (Q (k - 1)) sa ∧
      Q_pi sa ≤ T (Q k) sa) ∧
    (∀ k sa, Q k sa ≤ Q₀ sa ∧ T (Q k) sa ≤ Q k sa ∧ Q_pi sa ≤ T (Q k) sa ∧ Q_pi sa ≤ Q k sa) := by
  intro T Q Q_pi
  have hchain := ancVI_monotone_chain_down (fun (f : BoundedBorelMap (S × A) ℝ) sa ↦ f sa)
    BoundedBorelMap.add_apply (fun c f sa ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T (fun _ _ hf sa ↦ M.policyQBellmanOp_mono hγ₀.le π hf sa) γ hinit
  have hlip : ∀ f g, ‖T f - T g‖ ≤ γ * ‖f - g‖ := fun f g ↦
    (M.norm_policyQBellmanOp_sub_le γ π f g).trans_eq (by rw [abs_of_pos hγ₀])
  have hle_Q0 : ∀ sa, Q_pi sa ≤ Q₀ sa := fun sa ↦
    fixedPoint_le_of_op_le hγ₀.le hγ₁ hlip
      (fun _ _ hf sa' ↦ M.policyQBellmanOp_mono hγ₀.le π hf sa')
      (M.policyQBellmanOp_policyQValue hγ₀.le hγ₁ π) hinit sa
  have hfp := fixedPoint_le_ancVI_of_ge (fun (f : BoundedBorelMap (S × A) ℝ) sa ↦ f sa)
    BoundedBorelMap.add_apply (fun c f sa ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T (fun _ _ hf sa ↦ M.policyQBellmanOp_mono hγ₀.le π hf sa) γ
    (M.policyQBellmanOp_policyQValue hγ₀.le hγ₁ π) hle_Q0
  refine ⟨fun k hk sa ↦ ?_, fun k sa ↦ ⟨hchain.2.1 k sa, hchain.2.2 k sa, hfp.1 k sa, hfp.2 k sa⟩⟩
  rcases hchain.1 k hk sa with ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3, hfp.1 k sa⟩

/-! ### Section 3: Abstract Affine Residual Identity and One-Sided Sandwich Lemmas -/

/-- Abstract residual expansion for `ancVI` on any affine operator `T u - T v = γ • P (u - v)`
with fixed point `T U_star = U_star` (`lem::Anc-VIE-1`, `AnchoredVI.tex:800–833`), valid for all
`γ : ℝ` (including `0 < γ ≤ 1`). -/
theorem ancVIE_identity_abstract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (T : E → E) (γ : ℝ)
    (hT_aff : ∀ u v, T u - T v = γ • P (u - v))
    {U₀ U_star : E} (hfix : T U_star = U_star) (k : ℕ) :
    T (ancVI T γ U₀ k) - ancVI T γ U₀ k =
      (∑ i ∈ Finset.Icc 1 k,
        (ancCoeff γ i * ancProd γ (i + 1) k) • ((γ • P) ^ (k - i + 1)) (U₀ - U_star)) -
        ancBeta γ k • (U₀ - U_star) +
        ancProd γ 1 k • ((γ • P) ^ (k + 1)) (U₀ - U_star) := by
  let Q : E →L[ℝ] E := γ • P
  let d : E := U₀ - U_star
  let U := ancVI T γ U₀
  have hQ_apply : ∀ v, Q v = γ • P v := fun v ↦ rfl
  induction k with
  | zero =>
    have hIcc : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty, ancBeta_zero, ancProd_of_lt (by omega), pow_one, one_smul,
      one_smul, zero_sub, hQ_apply]
    rw [ancVI_zero]
    calc T U₀ - U₀ = (T U₀ - T U_star) - (U₀ - U_star) := by rw [hfix]; abel
      _ = γ • P (U₀ - U_star) - (U₀ - U_star) := by rw [hT_aff U₀ U_star]
      _ = -(U₀ - U_star) + γ • P (U₀ - U_star) := by abel
  | succ m ih =>
    let β := ancBeta γ (m + 1)
    have hrec : T (U (m + 1)) - U (m + 1) =
        (1 - β) • Q (T (U m) - U m) + β • Q d - β • d := by
      have haff1 : T (U (m + 1)) - T (U m) = Q (U (m + 1) - U m) := hT_aff (U (m + 1)) (U m)
      have haff2 : T (U (m + 1)) - T U_star = Q (U (m + 1) - U_star) := hT_aff (U (m + 1)) U_star
      have hTlin : T (U (m + 1)) - (1 - β) • T (U m) - β • U_star =
          Q (U (m + 1) - (1 - β) • U m - β • U_star) := by
        have h1 : (1 - β) • T (U (m + 1)) + β • T (U (m + 1)) = T (U (m + 1)) := by
          rw [← add_smul, sub_add_cancel, one_smul]
        calc T (U (m + 1)) - (1 - β) • T (U m) - β • U_star
            = ((1 - β) • T (U (m + 1)) + β • T (U (m + 1))) -
                (1 - β) • T (U m) - β • T U_star := by rw [h1, hfix]
          _ = (1 - β) • (T (U (m + 1)) - T (U m)) + β • (T (U (m + 1)) - T U_star) := by
                rw [smul_sub, smul_sub]; abel
          _ = (1 - β) • Q (U (m + 1) - U m) + β • Q (U (m + 1) - U_star) := by
                rw [haff1, haff2]
          _ = Q ((1 - β) • (U (m + 1) - U m) + β • (U (m + 1) - U_star)) := by
                rw [map_add, map_smul, map_smul]
          _ = Q (U (m + 1) - (1 - β) • U m - β • U_star) := by
                congr 1
                rw [smul_sub, smul_sub]
                have h2 : (1 - β) • U (m + 1) + β • U (m + 1) = U (m + 1) := by
                  rw [← add_smul, sub_add_cancel, one_smul]
                calc (1 - β) • U (m + 1) - (1 - β) • U m + (β • U (m + 1) - β • U_star)
                    = ((1 - β) • U (m + 1) + β • U (m + 1)) - (1 - β) • U m - β • U_star := by
                        abel
                  _ = U (m + 1) - (1 - β) • U m - β • U_star := by rw [h2]
      have harg : U (m + 1) - (1 - β) • U m - β • U_star =
          β • d + (1 - β) • (T (U m) - U m) := by
        change ancVI T γ U₀ (m + 1) - (1 - β) • U m - β • U_star = _
        rw [ancVI_succ]
        dsimp only [β, U, d]
        simp only [smul_sub]
        abel
      have htail : (1 - β) • T (U m) + β • U_star - U (m + 1) = -(β • d) := by
        change (1 - β) • T (U m) + β • U_star - ancVI T γ U₀ (m + 1) = -(β • d)
        rw [ancVI_succ]
        dsimp only [β, U, d]
        simp only [smul_sub]
        abel
      calc T (U (m + 1)) - U (m + 1)
          = (T (U (m + 1)) - (1 - β) • T (U m) - β • U_star) +
              ((1 - β) • T (U m) + β • U_star - U (m + 1)) := by abel
        _ = Q (β • d + (1 - β) • (T (U m) - U m)) + -(β • d) := by rw [hTlin, harg, htail]
        _ = (1 - β) • Q (T (U m) - U m) + β • Q d - β • d := by
              rw [map_add, map_smul, map_smul]; abel
    have hsmul_tri : ∀ a b c : E, (1 - β) • (a - b + c) =
        (1 - β) • a - (1 - β) • b + (1 - β) • c := fun a b c ↦ by simp only [smul_add, smul_sub]
    rw [hrec, ih, map_add, map_sub, map_sum, map_smul, map_smul, hsmul_tri, Finset.smul_sum]
    have hsum_congr :
        (∑ i ∈ Finset.Icc 1 m,
          (1 - β) • Q ((ancCoeff γ i * ancProd γ (i + 1) m) • (Q ^ (m - i + 1)) d)) =
          ∑ i ∈ Finset.Icc 1 m,
            (ancCoeff γ i * ancProd γ (i + 1) (m + 1)) • (Q ^ (m + 1 - i + 1)) d := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [map_smul, smul_smul]
      have hcoeff : (1 - β) * (ancCoeff γ i * ancProd γ (i + 1) m) =
          ancCoeff γ i * ancProd γ (i + 1) (m + 1) := by
        rw [ancProd_succ γ (by omega)]
        change (1 - β) * (ancCoeff γ i * ancProd γ (i + 1) m) =
          ancCoeff γ i * ((1 - β) * ancProd γ (i + 1) m)
        ring
      have hpow : Q ((Q ^ (m - i + 1)) d) = (Q ^ (m + 1 - i + 1)) d := by
        rw [show m + 1 - i + 1 = (m - i + 1) + 1 by omega, pow_succ' Q (m - i + 1),
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rw [hcoeff, hpow]
    have hsplit :
        ∑ i ∈ Finset.Icc 1 (m + 1),
          (ancCoeff γ i * ancProd γ (i + 1) (m + 1)) • (Q ^ (m + 1 - i + 1)) d =
          (∑ i ∈ Finset.Icc 1 m,
            (ancCoeff γ i * ancProd γ (i + 1) (m + 1)) • (Q ^ (m + 1 - i + 1)) d) +
            (ancCoeff γ (m + 1) * ancProd γ (m + 2) (m + 1)) • (Q ^ 1) d := by
      rw [Finset.sum_Icc_succ_top (by omega), show m + 1 - (m + 1) + 1 = 1 by omega]
    have htop : (ancCoeff γ (m + 1) * ancProd γ (m + 2) (m + 1)) • (Q ^ 1) d =
        β • Q d - ((1 - β) * ancBeta γ m) • Q d := by
      rw [ancProd_of_lt (by omega), mul_one, ancCoeff_def, Nat.add_sub_cancel, pow_one,
        sub_smul, mul_comm (ancBeta γ m) (1 - ancBeta γ (m + 1))]
    have htail_pow :
        (1 - β) • (ancProd γ 1 m • Q ((Q ^ (m + 1)) d)) =
          ancProd γ 1 (m + 1) • (Q ^ (m + 1 + 1)) d := by
      rw [smul_smul, ← ancProd_succ γ (by omega), pow_succ' Q (m + 1),
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hmid : (1 - β) • (ancBeta γ m • Q d) = ((1 - β) * ancBeta γ m) • Q d := smul_smul _ _ _
    rw [hsum_congr, hsplit, htop, htail_pow, hmid]
    dsimp only [β, Q, d]
    abel

/-- Specialization of `lem::Anc-VIE-1` (`AnchoredVI.tex:800–833`) to the $V$-space Bellman
consistency operator, valid for all `γ : ℝ` (including `0 < γ ≤ 1` and `γ = 1`). -/
theorem lem_Anc_VIE_1_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A) [IsMarkovKernel π]
    {V₀ V_pi : BoundedBorelMap S ℝ} (hfix : M.policyVBellmanOp γ π V_pi = V_pi) (k : ℕ) :
    M.policyVBellmanOp γ π (ancVI (M.policyVBellmanOp γ π) γ V₀ k) -
        ancVI (M.policyVBellmanOp γ π) γ V₀ k =
      (∑ i ∈ Finset.Icc 1 k,
        (ancCoeff γ i * ancProd γ (i + 1) k) •
          ((γ • M.policyVTransition π) ^ (k - i + 1)) (V₀ - V_pi)) -
        ancBeta γ k • (V₀ - V_pi) +
        ancProd γ 1 k • ((γ • M.policyVTransition π) ^ (k + 1)) (V₀ - V_pi) :=
  ancVIE_identity_abstract (M.policyVTransition π) (M.policyVBellmanOp γ π) γ
    (M.policyVBellmanOp_sub γ π) hfix k

/-- Specialization of `lem::Anc-VIE-1` (`AnchoredVI.tex:800–833`) to the $Q$-space Bellman
consistency operator, valid for all `γ : ℝ` (including `0 < γ ≤ 1` and `γ = 1`). -/
theorem lem_Anc_VIE_1_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A) [IsMarkovKernel π]
    {Q₀ Q_pi : BoundedBorelMap (S × A) ℝ} (hfix : M.policyQBellmanOp γ π Q_pi = Q_pi) (k : ℕ) :
    M.policyQBellmanOp γ π (ancVI (M.policyQBellmanOp γ π) γ Q₀ k) -
        ancVI (M.policyQBellmanOp γ π) γ Q₀ k =
      (∑ i ∈ Finset.Icc 1 k,
        (ancCoeff γ i * ancProd γ (i + 1) k) •
          ((γ • M.policyQTransition π) ^ (k - i + 1)) (Q₀ - Q_pi)) -
        ancBeta γ k • (Q₀ - Q_pi) +
        ancProd γ 1 k • ((γ • M.policyQTransition π) ^ (k + 1)) (Q₀ - Q_pi) :=
  ancVIE_identity_abstract (M.policyQTransition π) (M.policyQBellmanOp γ π) γ
    (M.policyQBellmanOp_sub γ π) hfix k

private lemma pow_smul_op_nonneg {X : Type*} [MeasurableSpace X]
    (P : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ)
    (hP : ∀ f g : BoundedBorelMap X ℝ, (∀ x, f x ≤ g x) → ∀ x, P f x ≤ P g x)
    {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) {f : BoundedBorelMap X ℝ} (hf : ∀ x, 0 ≤ f x) (x : X) :
    0 ≤ (((γ • P) ^ n) f) x := by
  induction n generalizing x with
  | zero => simpa using hf x
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      smul_apply, BoundedBorelMap.smul_apply, smul_eq_mul]
    have hP0 : ∀ y, 0 ≤ P (((γ • P) ^ n) f) y := fun y ↦ by
      have hz : P 0 = 0 := map_zero P
      have hle := hP 0 (((γ • P) ^ n) f) ih y
      simpa [hz] using hle
    exact mul_nonneg hγ (hP0 x)

private lemma pow_smul_op_nonpos {X : Type*} [MeasurableSpace X]
    (P : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ)
    (hP : ∀ f g : BoundedBorelMap X ℝ, (∀ x, f x ≤ g x) → ∀ x, P f x ≤ P g x)
    {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) {f : BoundedBorelMap X ℝ} (hf : ∀ x, f x ≤ 0) (x : X) :
    (((γ • P) ^ n) f) x ≤ 0 := by
  have hneg : ∀ y, 0 ≤ (-f) y := fun y ↦ by rw [BoundedBorelMap.neg_apply]; linarith [hf y]
  have h0 := pow_smul_op_nonneg P hP hγ n hneg x
  rw [map_neg, BoundedBorelMap.neg_apply] at h0
  linarith

/-- One-sided residual upper bound (`lem::Anc-VIE-2-1`, `AnchoredVI.tex:892–918`) for the
$V$-space Bellman consistency operator when `V₀ ≤ V_pi`, valid for all `0 < γ ≤ 1` (including
`γ = 1`). -/
theorem lem_Anc_VIE_2_1_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (π : Kernel S A) [IsMarkovKernel π]
    {V₀ V_pi : BoundedBorelMap S ℝ} (hfix : M.policyVBellmanOp γ π V_pi = V_pi)
    (hle : ∀ s, V₀ s ≤ V_pi s) (k : ℕ) (s : S) :
    (M.policyVBellmanOp γ π (ancVI (M.policyVBellmanOp γ π) γ V₀ k) -
        ancVI (M.policyVBellmanOp γ π) γ V₀ k) s ≤
      ((∑ i ∈ Finset.Icc 1 k,
        (ancCoeff γ i * ancProd γ (i + 1) k) •
          ((γ • M.policyVTransition π) ^ (k - i + 1)) (V₀ - V_pi)) -
        ancBeta γ k • (V₀ - V_pi)) s := by
  rw [DFunLike.congr_fun (lem_Anc_VIE_1_V M γ π hfix k) s, BoundedBorelMap.add_apply,
    BoundedBorelMap.smul_apply, smul_eq_mul]
  have hdiff : ∀ s', (V₀ - V_pi) s' ≤ 0 := fun s' ↦ by
    rw [BoundedBorelMap.sub_apply]; linarith [hle s']
  have hpow := pow_smul_op_nonpos (M.policyVTransition π)
    (fun _ _ hf s' ↦ M.policyVTransition_mono π hf s') hγ₀.le (k + 1) hdiff s
  have htail : ancProd γ 1 k * (((γ • M.policyVTransition π) ^ (k + 1)) (V₀ - V_pi)) s ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (ancProd_nonneg γ 1 k) hpow
  linarith

/-- One-sided residual upper bound (`lem::Anc-VIE-2-1`, `AnchoredVI.tex:892–918`) for the
$Q$-space Bellman consistency operator when `Q₀ ≤ Q_pi`, valid for all `0 < γ ≤ 1` (including
`γ = 1`). -/
theorem lem_Anc_VIE_2_1_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (π : Kernel S A) [IsMarkovKernel π]
    {Q₀ Q_pi : BoundedBorelMap (S × A) ℝ} (hfix : M.policyQBellmanOp γ π Q_pi = Q_pi)
    (hle : ∀ sa, Q₀ sa ≤ Q_pi sa) (k : ℕ) (sa : S × A) :
    (M.policyQBellmanOp γ π (ancVI (M.policyQBellmanOp γ π) γ Q₀ k) -
        ancVI (M.policyQBellmanOp γ π) γ Q₀ k) sa ≤
      ((∑ i ∈ Finset.Icc 1 k,
        (ancCoeff γ i * ancProd γ (i + 1) k) •
          ((γ • M.policyQTransition π) ^ (k - i + 1)) (Q₀ - Q_pi)) -
        ancBeta γ k • (Q₀ - Q_pi)) sa := by
  rw [DFunLike.congr_fun (lem_Anc_VIE_1_Q M γ π hfix k) sa, BoundedBorelMap.add_apply,
    BoundedBorelMap.smul_apply, smul_eq_mul]
  have hdiff : ∀ sa', (Q₀ - Q_pi) sa' ≤ 0 := fun sa' ↦ by
    rw [BoundedBorelMap.sub_apply]; linarith [hle sa']
  have hpow := pow_smul_op_nonpos (M.policyQTransition π)
    (fun _ _ hf sa' ↦ M.policyQTransition_mono π hf sa') hγ₀.le (k + 1) hdiff sa
  have htail : ancProd γ 1 k * (((γ • M.policyQTransition π) ^ (k + 1)) (Q₀ - Q_pi)) sa ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (ancProd_nonneg γ 1 k) hpow
  linarith

/-- One-sided residual lower bound (`lem::Anc-VIE-2-2`, `AnchoredVI.tex:901–925`) for the
$V$-space Bellman consistency operator when `T^π V₀ ≤ V₀` and `0 < γ < 1`. -/
theorem lem_Anc_VIE_2_2_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] {V₀ : BoundedBorelMap S ℝ}
    (hinit : ∀ s, M.policyVBellmanOp γ π V₀ s ≤ V₀ s) (k : ℕ) (s : S) :
    let V_pi := M.policyVValue hγ₀.le hγ₁ π
    ((∑ i ∈ Finset.Icc 1 k,
        (ancCoeff γ i * ancProd γ (i + 1) k) •
          ((γ • M.policyVTransition π) ^ (k - i + 1)) (V₀ - V_pi)) -
        ancBeta γ k • (V₀ - V_pi)) s ≤
      (M.policyVBellmanOp γ π (ancVI (M.policyVBellmanOp γ π) γ V₀ k) -
        ancVI (M.policyVBellmanOp γ π) γ V₀ k) s := by
  intro V_pi
  have hfix : M.policyVBellmanOp γ π V_pi = V_pi := M.policyVBellmanOp_policyVValue hγ₀.le hγ₁ π
  have hge := (bellmanConsistency_V_init_ge M hγ₀ hγ₁ π hinit).2 0
  rw [DFunLike.congr_fun (lem_Anc_VIE_1_V M γ π hfix k) s, BoundedBorelMap.add_apply,
    BoundedBorelMap.smul_apply, smul_eq_mul]
  have hdiff : ∀ s', 0 ≤ (V₀ - V_pi) s' := fun s' ↦ by
    have h0 := (hge s').2.2.2
    rw [ancVI_zero] at h0
    rw [BoundedBorelMap.sub_apply]; linarith
  have hpow := pow_smul_op_nonneg (M.policyVTransition π)
    (fun _ _ hf s' ↦ M.policyVTransition_mono π hf s') hγ₀.le (k + 1) hdiff s
  have htail : 0 ≤ ancProd γ 1 k * (((γ • M.policyVTransition π) ^ (k + 1)) (V₀ - V_pi)) s :=
    mul_nonneg (ancProd_nonneg γ 1 k) hpow
  linarith

/-- One-sided residual lower bound (`lem::Anc-VIE-2-2`, `AnchoredVI.tex:901–925`) for the
$Q$-space Bellman consistency operator when `T^π Q₀ ≤ Q₀` and `0 < γ < 1`. -/
theorem lem_Anc_VIE_2_2_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] {Q₀ : BoundedBorelMap (S × A) ℝ}
    (hinit : ∀ sa, M.policyQBellmanOp γ π Q₀ sa ≤ Q₀ sa) (k : ℕ) (sa : S × A) :
    let Q_pi := M.policyQValue hγ₀.le hγ₁ π
    ((∑ i ∈ Finset.Icc 1 k,
        (ancCoeff γ i * ancProd γ (i + 1) k) •
          ((γ • M.policyQTransition π) ^ (k - i + 1)) (Q₀ - Q_pi)) -
        ancBeta γ k • (Q₀ - Q_pi)) sa ≤
      (M.policyQBellmanOp γ π (ancVI (M.policyQBellmanOp γ π) γ Q₀ k) -
        ancVI (M.policyQBellmanOp γ π) γ Q₀ k) sa := by
  intro Q_pi
  have hfix : M.policyQBellmanOp γ π Q_pi = Q_pi := M.policyQBellmanOp_policyQValue hγ₀.le hγ₁ π
  have hge := (bellmanConsistency_Q_init_ge M hγ₀ hγ₁ π hinit).2 0
  rw [DFunLike.congr_fun (lem_Anc_VIE_1_Q M γ π hfix k) sa, BoundedBorelMap.add_apply,
    BoundedBorelMap.smul_apply, smul_eq_mul]
  have hdiff : ∀ sa', 0 ≤ (Q₀ - Q_pi) sa' := fun sa' ↦ by
    have h0 := (hge sa').2.2.2
    rw [ancVI_zero] at h0
    rw [BoundedBorelMap.sub_apply]; linarith
  have hpow := pow_smul_op_nonneg (M.policyQTransition π)
    (fun _ _ hf sa' ↦ M.policyQTransition_mono π hf sa') hγ₀.le (k + 1) hdiff sa
  have htail : 0 ≤ ancProd γ 1 k * (((γ • M.policyQTransition π) ^ (k + 1)) (Q₀ - Q_pi)) sa :=
    mul_nonneg (ancProd_nonneg γ 1 k) hpow
  linarith

/-! ### Section 4: `thm::Anc-VIE`, Taylor Expansions, and Rate Comparisons -/

private lemma norm_pow_smul_op_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ v, ‖P v‖ ≤ ‖v‖) {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) (v : E) :
    ‖((γ • P) ^ n) v‖ ≤ γ ^ n * ‖v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      smul_apply, norm_smul, Real.norm_of_nonneg hγ]
    calc γ * ‖P (((γ • P) ^ n) v)‖
        ≤ γ * ‖((γ • P) ^ n) v‖ := mul_le_mul_of_nonneg_left (hP _) hγ
      _ ≤ γ * (γ ^ n * ‖v‖) := mul_le_mul_of_nonneg_left ih hγ
      _ = γ ^ (n + 1) * ‖v‖ := by rw [pow_succ', mul_assoc]

private lemma norm_ancVIE_prefix_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ v, ‖P v‖ ≤ ‖v‖) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (d : E) (k : ℕ) :
    ‖(∑ i ∈ Finset.Icc 1 k,
        (ancCoeff γ i * ancProd γ (i + 1) k) • ((γ • P) ^ (k - i + 1)) d) -
        ancBeta γ k • d‖ ≤ rateCoeff₂ γ k * ‖d‖ := by
  have hsum :
      ‖∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) • ((γ • P) ^ (k - i + 1)) d‖ ≤
        (∑ i ∈ Finset.Icc 1 k, |ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) * ‖d‖ := by
    calc ‖∑ i ∈ Finset.Icc 1 k,
            (ancCoeff γ i * ancProd γ (i + 1) k) • ((γ • P) ^ (k - i + 1)) d‖
        ≤ ∑ i ∈ Finset.Icc 1 k,
            ‖(ancCoeff γ i * ancProd γ (i + 1) k) • ((γ • P) ^ (k - i + 1)) d‖ :=
              norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Icc 1 k,
            (|ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) * ‖d‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (ancProd_nonneg γ (i + 1) k)]
              calc (|ancCoeff γ i| * ancProd γ (i + 1) k) * ‖((γ • P) ^ (k - i + 1)) d‖
                  ≤ (|ancCoeff γ i| * ancProd γ (i + 1) k) * (γ ^ (k - i + 1) * ‖d‖) :=
                    mul_le_mul_of_nonneg_left
                      (norm_pow_smul_op_le P hP hγ₀.le (k - i + 1) d)
                      (mul_nonneg (abs_nonneg _) (ancProd_nonneg γ (i + 1) k))
                _ = (|ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) * ‖d‖ := by ring
      _ = (∑ i ∈ Finset.Icc 1 k, |ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) *
            ‖d‖ := (Finset.sum_mul _ _ _).symm
  have hbeta : ‖ancBeta γ k • d‖ = ancBeta γ k * ‖d‖ := by
    rw [norm_smul, Real.norm_of_nonneg (ancBeta_pos γ k).le]
  calc ‖(∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) • ((γ • P) ^ (k - i + 1)) d) -
          ancBeta γ k • d‖
      ≤ ‖∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) • ((γ • P) ^ (k - i + 1)) d‖ +
          ‖ancBeta γ k • d‖ := norm_sub_le _ _
    _ ≤ (∑ i ∈ Finset.Icc 1 k, |ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) * ‖d‖ +
          ancBeta γ k * ‖d‖ := add_le_add hsum hbeta.le
    _ = rateCoeff₂ γ k * ‖d‖ := by
          rw [← add_mul, rateCoeff₂_eq_sum hγ₀ hγ₁ k]

private lemma ancVIE_rate1_abstract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ v, ‖P v‖ ≤ ‖v‖) (T : E → E) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hT_aff : ∀ u v, T u - T v = γ • P (u - v))
    {U₀ U_star : E} (hfix : T U_star = U_star) (k : ℕ) :
    ‖T (ancVI T γ U₀ k) - ancVI T γ U₀ k‖ ≤ rateCoeff₁ γ k * ‖U₀ - U_star‖ := by
  rw [ancVIE_identity_abstract P T γ hT_aff hfix k]
  have hpre := norm_ancVIE_prefix_le P hP hγ₀ hγ₁ (U₀ - U_star) k
  have htail :
      ‖ancProd γ 1 k • ((γ • P) ^ (k + 1)) (U₀ - U_star)‖ ≤
        (γ ^ (k + 1) * ancProd γ 1 k) * ‖U₀ - U_star‖ := by
    rw [norm_smul, Real.norm_of_nonneg (ancProd_nonneg γ 1 k)]
    calc ancProd γ 1 k * ‖((γ • P) ^ (k + 1)) (U₀ - U_star)‖
        ≤ ancProd γ 1 k * (γ ^ (k + 1) * ‖U₀ - U_star‖) :=
          mul_le_mul_of_nonneg_left (norm_pow_smul_op_le P hP hγ₀.le (k + 1) (U₀ - U_star))
            (ancProd_nonneg γ 1 k)
      _ = (γ ^ (k + 1) * ancProd γ 1 k) * ‖U₀ - U_star‖ := by ring
  calc ‖(∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) • ((γ • P) ^ (k - i + 1)) (U₀ - U_star)) -
          ancBeta γ k • (U₀ - U_star) +
          ancProd γ 1 k • ((γ • P) ^ (k + 1)) (U₀ - U_star)‖
      ≤ ‖(∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) • ((γ • P) ^ (k - i + 1)) (U₀ - U_star)) -
          ancBeta γ k • (U₀ - U_star)‖ +
          ‖ancProd γ 1 k • ((γ • P) ^ (k + 1)) (U₀ - U_star)‖ := norm_add_le _ _
    _ ≤ rateCoeff₂ γ k * ‖U₀ - U_star‖ +
          (γ ^ (k + 1) * ancProd γ 1 k) * ‖U₀ - U_star‖ := add_le_add hpre htail
    _ = rateCoeff₁ γ k * ‖U₀ - U_star‖ := by
          rw [← add_mul, ← rateCoeff₂_eq_sum hγ₀ hγ₁ k, rateCoeff₁_eq_sum hγ₀ hγ₁ k]

private lemma norm_le_of_nonneg_le {X : Type*} [MeasurableSpace X]
    {f g : BoundedBorelMap X ℝ} (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) : ‖f‖ ≤ ‖g‖ := by
  refine (BoundedBorelMap.norm_le (norm_nonneg g)).2 fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hf x)]
  have hg := g.norm_coe_le_norm x
  rw [Real.norm_eq_abs] at hg
  exact (hfg x).trans ((le_abs_self (g x)).trans hg)

private lemma norm_le_of_le_nonpos {X : Type*} [MeasurableSpace X]
    {f g : BoundedBorelMap X ℝ} (hf : ∀ x, f x ≤ 0) (hgf : ∀ x, g x ≤ f x) : ‖f‖ ≤ ‖g‖ := by
  refine (BoundedBorelMap.norm_le (norm_nonneg g)).2 fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonpos (hf x)]
  have hg := g.norm_coe_le_norm x
  rw [Real.norm_eq_abs] at hg
  exact (neg_le_neg (hgf x)).trans ((neg_le_abs (g x)).trans hg)

/-- First convergence rate (`thm::Anc-VIE`, `AnchoredVI.tex:270–279`) for the $V$-space Bellman
consistency operator: for $0 < \gamma < 1$,
`‖T^π (U k) - U k‖ ≤ rateCoeff₁ γ k * ‖V₀ - V^π‖` for all `k : ℕ`. -/
theorem thm_Anc_VIE_rate1_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] (V₀ : BoundedBorelMap S ℝ) (k : ℕ) :
    ‖M.policyVBellmanOp γ π (ancVI (M.policyVBellmanOp γ π) γ V₀ k) -
        ancVI (M.policyVBellmanOp γ π) γ V₀ k‖ ≤
      rateCoeff₁ γ k * ‖V₀ - M.policyVValue hγ₀.le hγ₁ π‖ :=
  ancVIE_rate1_abstract (M.policyVTransition π) (M.norm_policyVTransition_apply_le π)
    (M.policyVBellmanOp γ π) hγ₀ hγ₁ (M.policyVBellmanOp_sub γ π)
    (M.policyVBellmanOp_policyVValue hγ₀.le hγ₁ π) k

/-- First convergence rate (`thm::Anc-VIE`, `AnchoredVI.tex:270–279`) for the $Q$-space Bellman
consistency operator: for $0 < \gamma < 1$,
`‖T^π (U k) - U k‖ ≤ rateCoeff₁ γ k * ‖Q₀ - Q^π‖` for all `k : ℕ`. -/
theorem thm_Anc_VIE_rate1_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] (Q₀ : BoundedBorelMap (S × A) ℝ) (k : ℕ) :
    ‖M.policyQBellmanOp γ π (ancVI (M.policyQBellmanOp γ π) γ Q₀ k) -
        ancVI (M.policyQBellmanOp γ π) γ Q₀ k‖ ≤
      rateCoeff₁ γ k * ‖Q₀ - M.policyQValue hγ₀.le hγ₁ π‖ :=
  ancVIE_rate1_abstract (M.policyQTransition π) (M.norm_policyQTransition_apply_le π)
    (M.policyQBellmanOp γ π) hγ₀ hγ₁ (M.policyQBellmanOp_sub γ π)
    (M.policyQBellmanOp_policyQValue hγ₀.le hγ₁ π) k

/-- Taylor $O(\epsilon^2)$ form of the first convergence rate (`thm::Anc-VIE`,
`AnchoredVI.tex:275, 945`) for any `V₀` and `V`-space policy Bellman consistency operator,
linking `thm_Anc_VIE_rate1_V` and `rateCoeff₁_taylor`. -/
theorem thm_Anc_VIE_rate1_taylor {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    (V₀ : BoundedBorelMap S ℝ) (k : ℕ) :
    ∃ rem : ℝ → ℝ, rem =O[𝓝[≠] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      ∀ {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1),
        let γ := 1 - ε
        let U := ancVI (M.policyVBellmanOp γ π) γ V₀
        let V_pi := M.policyVValue (sub_pos.mpr hε₁).le (sub_lt_self 1 hε₀) π
        ‖M.policyVBellmanOp γ π (U k) - U k‖ ≤
          (2 / ((k : ℝ) + 1) + ((k : ℝ) - 1) / ((k : ℝ) + 1) * ε + rem ε) * ‖V₀ - V_pi‖ := by
  refine ⟨fun ε ↦ rateCoeff₁ (1 - ε) k - (2 / ((k : ℝ) + 1) + ((k : ℝ) - 1) / ((k : ℝ) + 1) * ε),
    rateCoeff₁_taylor k, fun {ε} hε₀ hε₁ ↦ ?_⟩
  have h := thm_Anc_VIE_rate1_V M (sub_pos.mpr hε₁) (sub_lt_self 1 hε₀) π V₀ k
  simpa only [add_sub_cancel] using h

/-- Taylor $O(\epsilon^2)$ form of the first convergence rate (`thm::Anc-VIE`,
`AnchoredVI.tex:275, 945`) for the $V$-space Bellman consistency operator. -/
theorem thm_Anc_VIE_rate1_taylor_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    (V₀ : BoundedBorelMap S ℝ) (k : ℕ) :
    ∃ rem : ℝ → ℝ, rem =O[𝓝[≠] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      ∀ {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1),
        let γ := 1 - ε
        let U := ancVI (M.policyVBellmanOp γ π) γ V₀
        let V_pi := M.policyVValue (sub_pos.mpr hε₁).le (sub_lt_self 1 hε₀) π
        ‖M.policyVBellmanOp γ π (U k) - U k‖ ≤
          (2 / ((k : ℝ) + 1) + ((k : ℝ) - 1) / ((k : ℝ) + 1) * ε + rem ε) * ‖V₀ - V_pi‖ :=
  thm_Anc_VIE_rate1_taylor M π V₀ k

/-- Taylor $O(\epsilon^2)$ form of the first convergence rate (`thm::Anc-VIE`,
`AnchoredVI.tex:275, 945`) for the $Q$-space Bellman consistency operator. -/
theorem thm_Anc_VIE_rate1_taylor_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    (Q₀ : BoundedBorelMap (S × A) ℝ) (k : ℕ) :
    ∃ rem : ℝ → ℝ, rem =O[𝓝[≠] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      ∀ {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1),
        let γ := 1 - ε
        let U := ancVI (M.policyQBellmanOp γ π) γ Q₀
        let Q_pi := M.policyQValue (sub_pos.mpr hε₁).le (sub_lt_self 1 hε₀) π
        ‖M.policyQBellmanOp γ π (U k) - U k‖ ≤
          (2 / ((k : ℝ) + 1) + ((k : ℝ) - 1) / ((k : ℝ) + 1) * ε + rem ε) * ‖Q₀ - Q_pi‖ := by
  refine ⟨fun ε ↦ rateCoeff₁ (1 - ε) k - (2 / ((k : ℝ) + 1) + ((k : ℝ) - 1) / ((k : ℝ) + 1) * ε),
    rateCoeff₁_taylor k, fun {ε} hε₀ hε₁ ↦ ?_⟩
  have h := thm_Anc_VIE_rate1_Q M (sub_pos.mpr hε₁) (sub_lt_self 1 hε₀) π Q₀ k
  simpa only [add_sub_cancel] using h

/-- Second convergence rate under monotone initialization (`thm::Anc-VIE`,
`AnchoredVI.tex:281–289`) for the $V$-space Bellman consistency operator: for $0 < \gamma < 1$,
if $V_0 \le T^\pi V_0$ or $T^\pi V_0 \le V_0$, then
`‖T^π (U k) - U k‖ ≤ rateCoeff₂ γ k * ‖V₀ - V^π‖` for all `k : ℕ`. -/
theorem thm_Anc_VIE_rate2_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] {V₀ : BoundedBorelMap S ℝ}
    (hinit : (∀ s, V₀ s ≤ M.policyVBellmanOp γ π V₀ s) ∨
      (∀ s, M.policyVBellmanOp γ π V₀ s ≤ V₀ s)) (k : ℕ) :
    ‖M.policyVBellmanOp γ π (ancVI (M.policyVBellmanOp γ π) γ V₀ k) -
        ancVI (M.policyVBellmanOp γ π) γ V₀ k‖ ≤
      rateCoeff₂ γ k * ‖V₀ - M.policyVValue hγ₀.le hγ₁ π‖ := by
  let V_pi := M.policyVValue hγ₀.le hγ₁ π
  let R :=
    (∑ i ∈ Finset.Icc 1 k,
      (ancCoeff γ i * ancProd γ (i + 1) k) •
        ((γ • M.policyVTransition π) ^ (k - i + 1)) (V₀ - V_pi)) -
      ancBeta γ k • (V₀ - V_pi)
  have hR : ‖R‖ ≤ rateCoeff₂ γ k * ‖V₀ - V_pi‖ :=
    norm_ancVIE_prefix_le (M.policyVTransition π) (M.norm_policyVTransition_apply_le π) hγ₀ hγ₁
      (V₀ - V_pi) k
  rcases hinit with hup | hdown
  · have hchain := bellmanConsistency_V_init_le M hγ₀ hγ₁ π hup
    have hnn : ∀ s, 0 ≤ (M.policyVBellmanOp γ π (ancVI (M.policyVBellmanOp γ π) γ V₀ k) -
        ancVI (M.policyVBellmanOp γ π) γ V₀ k) s := fun s ↦ by
      rw [BoundedBorelMap.sub_apply]; linarith [(hchain.2 k s).2.1]
    have hle : ∀ s, (M.policyVBellmanOp γ π (ancVI (M.policyVBellmanOp γ π) γ V₀ k) -
        ancVI (M.policyVBellmanOp γ π) γ V₀ k) s ≤ R s := fun s ↦
      lem_Anc_VIE_2_1_V M hγ₀ π (M.policyVBellmanOp_policyVValue hγ₀.le hγ₁ π)
        (fun s' ↦ by have h := (hchain.2 0 s').2.2.2; rwa [ancVI_zero] at h) k s
    exact (norm_le_of_nonneg_le hnn hle).trans hR
  · have hchain := bellmanConsistency_V_init_ge M hγ₀ hγ₁ π hdown
    have hnp : ∀ s, (M.policyVBellmanOp γ π (ancVI (M.policyVBellmanOp γ π) γ V₀ k) -
        ancVI (M.policyVBellmanOp γ π) γ V₀ k) s ≤ 0 := fun s ↦ by
      rw [BoundedBorelMap.sub_apply]; linarith [(hchain.2 k s).2.1]
    have hge : ∀ s, R s ≤ (M.policyVBellmanOp γ π (ancVI (M.policyVBellmanOp γ π) γ V₀ k) -
        ancVI (M.policyVBellmanOp γ π) γ V₀ k) s := fun s ↦
      lem_Anc_VIE_2_2_V M hγ₀ hγ₁ π hdown k s
    exact (norm_le_of_le_nonpos hnp hge).trans hR

/-- Second convergence rate under monotone initialization (`thm::Anc-VIE`,
`AnchoredVI.tex:281–289`) for the $Q$-space Bellman consistency operator: for $0 < \gamma < 1$,
if $Q_0 \le T^\pi Q_0$ or $T^\pi Q_0 \le Q_0$, then
`‖T^π (U k) - U k‖ ≤ rateCoeff₂ γ k * ‖Q₀ - Q^π‖` for all `k : ℕ`. -/
theorem thm_Anc_VIE_rate2_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] {Q₀ : BoundedBorelMap (S × A) ℝ}
    (hinit : (∀ sa, Q₀ sa ≤ M.policyQBellmanOp γ π Q₀ sa) ∨
      (∀ sa, M.policyQBellmanOp γ π Q₀ sa ≤ Q₀ sa)) (k : ℕ) :
    ‖M.policyQBellmanOp γ π (ancVI (M.policyQBellmanOp γ π) γ Q₀ k) -
        ancVI (M.policyQBellmanOp γ π) γ Q₀ k‖ ≤
      rateCoeff₂ γ k * ‖Q₀ - M.policyQValue hγ₀.le hγ₁ π‖ := by
  let Q_pi := M.policyQValue hγ₀.le hγ₁ π
  let R :=
    (∑ i ∈ Finset.Icc 1 k,
      (ancCoeff γ i * ancProd γ (i + 1) k) •
        ((γ • M.policyQTransition π) ^ (k - i + 1)) (Q₀ - Q_pi)) -
      ancBeta γ k • (Q₀ - Q_pi)
  have hR : ‖R‖ ≤ rateCoeff₂ γ k * ‖Q₀ - Q_pi‖ :=
    norm_ancVIE_prefix_le (M.policyQTransition π) (M.norm_policyQTransition_apply_le π) hγ₀ hγ₁
      (Q₀ - Q_pi) k
  rcases hinit with hup | hdown
  · have hchain := bellmanConsistency_Q_init_le M hγ₀ hγ₁ π hup
    have hnn : ∀ sa, 0 ≤ (M.policyQBellmanOp γ π (ancVI (M.policyQBellmanOp γ π) γ Q₀ k) -
        ancVI (M.policyQBellmanOp γ π) γ Q₀ k) sa := fun sa ↦ by
      rw [BoundedBorelMap.sub_apply]; linarith [(hchain.2 k sa).2.1]
    have hle : ∀ sa, (M.policyQBellmanOp γ π (ancVI (M.policyQBellmanOp γ π) γ Q₀ k) -
        ancVI (M.policyQBellmanOp γ π) γ Q₀ k) sa ≤ R sa := fun sa ↦
      lem_Anc_VIE_2_1_Q M hγ₀ π (M.policyQBellmanOp_policyQValue hγ₀.le hγ₁ π)
        (fun sa' ↦ by have h := (hchain.2 0 sa').2.2.2; rwa [ancVI_zero] at h) k sa
    exact (norm_le_of_nonneg_le hnn hle).trans hR
  · have hchain := bellmanConsistency_Q_init_ge M hγ₀ hγ₁ π hdown
    have hnp : ∀ sa, (M.policyQBellmanOp γ π (ancVI (M.policyQBellmanOp γ π) γ Q₀ k) -
        ancVI (M.policyQBellmanOp γ π) γ Q₀ k) sa ≤ 0 := fun sa ↦ by
      rw [BoundedBorelMap.sub_apply]; linarith [(hchain.2 k sa).2.1]
    have hge : ∀ sa, R sa ≤ (M.policyQBellmanOp γ π (ancVI (M.policyQBellmanOp γ π) γ Q₀ k) -
        ancVI (M.policyQBellmanOp γ π) γ Q₀ k) sa := fun sa ↦
      lem_Anc_VIE_2_2_Q M hγ₀ hγ₁ π hdown k sa
    exact (norm_le_of_le_nonpos hnp hge).trans hR

/-- Taylor $O(\epsilon^2)$ form of the second convergence rate (`thm::Anc-VIE`,
`AnchoredVI.tex:283, 946`) for the $V$-space Bellman consistency operator, linking
`thm_Anc_VIE_rate2_V` and `rateCoeff₂_taylor`. -/
theorem thm_Anc_VIE_rate2_taylor_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    (V₀ : BoundedBorelMap S ℝ) (k : ℕ) :
    ∃ rem : ℝ → ℝ, rem =O[𝓝[≠] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      ∀ {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1),
        let γ := 1 - ε
        ((∀ s, V₀ s ≤ M.policyVBellmanOp γ π V₀ s) ∨
          (∀ s, M.policyVBellmanOp γ π V₀ s ≤ V₀ s)) →
        let U := ancVI (M.policyVBellmanOp γ π) γ V₀
        let V_pi := M.policyVValue (sub_pos.mpr hε₁).le (sub_lt_self 1 hε₀) π
        ‖M.policyVBellmanOp γ π (U k) - U k‖ ≤
          (1 / ((k : ℝ) + 1) + (k : ℝ) / ((k : ℝ) + 1) * ε + rem ε) * ‖V₀ - V_pi‖ := by
  refine ⟨fun ε ↦ rateCoeff₂ (1 - ε) k - (1 / ((k : ℝ) + 1) + (k : ℝ) / ((k : ℝ) + 1) * ε),
    rateCoeff₂_taylor k, fun {ε} hε₀ hε₁ hinit ↦ ?_⟩
  have h := thm_Anc_VIE_rate2_V M (sub_pos.mpr hε₁) (sub_lt_self 1 hε₀) π hinit k
  simpa only [add_sub_cancel] using h

/-- Taylor $O(\epsilon^2)$ form of the second convergence rate (`thm::Anc-VIE`,
`AnchoredVI.tex:283, 946`) for the $Q$-space Bellman consistency operator, linking
`thm_Anc_VIE_rate2_Q` and `rateCoeff₂_taylor`. -/
theorem thm_Anc_VIE_rate2_taylor_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    (Q₀ : BoundedBorelMap (S × A) ℝ) (k : ℕ) :
    ∃ rem : ℝ → ℝ, rem =O[𝓝[≠] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      ∀ {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1),
        let γ := 1 - ε
        ((∀ sa, Q₀ sa ≤ M.policyQBellmanOp γ π Q₀ sa) ∨
          (∀ sa, M.policyQBellmanOp γ π Q₀ sa ≤ Q₀ sa)) →
        let U := ancVI (M.policyQBellmanOp γ π) γ Q₀
        let Q_pi := M.policyQValue (sub_pos.mpr hε₁).le (sub_lt_self 1 hε₀) π
        ‖M.policyQBellmanOp γ π (U k) - U k‖ ≤
          (1 / ((k : ℝ) + 1) + (k : ℝ) / ((k : ℝ) + 1) * ε + rem ε) * ‖Q₀ - Q_pi‖ := by
  refine ⟨fun ε ↦ rateCoeff₂ (1 - ε) k - (1 / ((k : ℝ) + 1) + (k : ℝ) / ((k : ℝ) + 1) * ε),
    rateCoeff₂_taylor k, fun {ε} hε₀ hε₁ hinit ↦ ?_⟩
  have h := thm_Anc_VIE_rate2_Q M (sub_pos.mpr hε₁) (sub_lt_self 1 hε₀) π hinit k
  simpa only [add_sub_cancel] using h

/-- Distance-to-solution bound (`AnchoredVI.tex:429`) for the $V$-space Bellman consistency
operator when `0 < γ < 1`. -/
theorem thm_Anc_VIE_dist_le_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] (V₀ : BoundedBorelMap S ℝ) (k : ℕ) :
    ‖ancVI (M.policyVBellmanOp γ π) γ V₀ k - M.policyVValue hγ₀.le hγ₁ π‖ ≤
      distCoeff γ k * ‖V₀ - M.policyVValue hγ₀.le hγ₁ π‖ :=
  norm_ancVI_sub_fixedPoint_le hγ₀ hγ₁ (M.policyVBellmanOp_policyVValue hγ₀.le hγ₁ π)
    (fun f g ↦ (M.norm_policyVBellmanOp_sub_le γ π f g).trans_eq (by rw [abs_of_pos hγ₀])) k

/-- Distance-to-solution bound (`AnchoredVI.tex:429`) for the $Q$-space Bellman consistency
operator when `0 < γ < 1`. -/
theorem thm_Anc_VIE_dist_le_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] (Q₀ : BoundedBorelMap (S × A) ℝ) (k : ℕ) :
    ‖ancVI (M.policyQBellmanOp γ π) γ Q₀ k - M.policyQValue hγ₀.le hγ₁ π‖ ≤
      distCoeff γ k * ‖Q₀ - M.policyQValue hγ₀.le hγ₁ π‖ :=
  norm_ancVI_sub_fixedPoint_le hγ₀ hγ₁ (M.policyQBellmanOp_policyQValue hγ₀.le hγ₁ π)
    (fun f g ↦ (M.norm_policyQBellmanOp_sub_le γ π f g).trans_eq (by rw [abs_of_pos hγ₀])) k

/-- Comparison of the $V$-space Bellman consistency rates in `thm::Anc-VIE` against the standard
VI rate $\gamma^k (1 + \gamma)$ (`AnchoredVI.tex:291–298`): rate 1 is strictly faster whenever
`1 / 2 ≤ γ < 1` and `1 ≤ k`, and rate 2 is strictly faster for all `0 < γ < 1` and `k : ℕ`
under monotone initialization. -/
theorem thm_Anc_VIE_lt_vi_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] (V₀ : BoundedBorelMap S ℝ) (k : ℕ) :
    (1 / 2 ≤ γ → 1 ≤ k →
      ‖M.policyVBellmanOp γ π (ancVI (M.policyVBellmanOp γ π) γ V₀ k) -
          ancVI (M.policyVBellmanOp γ π) γ V₀ k‖ ≤
        rateCoeff₁ γ k * ‖V₀ - M.policyVValue hγ₀.le hγ₁ π‖ ∧
      rateCoeff₁ γ k < γ ^ k * (1 + γ) ∧
      (V₀ ≠ M.policyVValue hγ₀.le hγ₁ π →
        ‖M.policyVBellmanOp γ π (ancVI (M.policyVBellmanOp γ π) γ V₀ k) -
            ancVI (M.policyVBellmanOp γ π) γ V₀ k‖ <
          γ ^ k * (1 + γ) * ‖V₀ - M.policyVValue hγ₀.le hγ₁ π‖)) ∧
    (((∀ s, V₀ s ≤ M.policyVBellmanOp γ π V₀ s) ∨
        (∀ s, M.policyVBellmanOp γ π V₀ s ≤ V₀ s)) →
      ‖M.policyVBellmanOp γ π (ancVI (M.policyVBellmanOp γ π) γ V₀ k) -
          ancVI (M.policyVBellmanOp γ π) γ V₀ k‖ ≤
        rateCoeff₂ γ k * ‖V₀ - M.policyVValue hγ₀.le hγ₁ π‖ ∧
      rateCoeff₂ γ k < γ ^ k * (1 + γ) ∧
      (V₀ ≠ M.policyVValue hγ₀.le hγ₁ π →
        ‖M.policyVBellmanOp γ π (ancVI (M.policyVBellmanOp γ π) γ V₀ k) -
            ancVI (M.policyVBellmanOp γ π) γ V₀ k‖ <
          γ ^ k * (1 + γ) * ‖V₀ - M.policyVValue hγ₀.le hγ₁ π‖)) := by
  refine ⟨fun hhalf hk ↦ ?_, fun hinit ↦ ?_⟩
  · have hle := thm_Anc_VIE_rate1_V M hγ₀ hγ₁ π V₀ k
    have hlt := rateCoeff₁_lt_vi hhalf hγ₁ hk
    refine ⟨hle, hlt, fun hne ↦ ?_⟩
    have hpos : 0 < ‖V₀ - M.policyVValue hγ₀.le hγ₁ π‖ := norm_sub_pos_iff.mpr hne
    exact hle.trans_lt (mul_lt_mul_of_pos_right hlt hpos)
  · have hle := thm_Anc_VIE_rate2_V M hγ₀ hγ₁ π hinit k
    have hlt := rateCoeff₂_lt_vi hγ₀ hγ₁ k
    refine ⟨hle, hlt, fun hne ↦ ?_⟩
    have hpos : 0 < ‖V₀ - M.policyVValue hγ₀.le hγ₁ π‖ := norm_sub_pos_iff.mpr hne
    exact hle.trans_lt (mul_lt_mul_of_pos_right hlt hpos)

/-- Comparison of the $Q$-space Bellman consistency rates in `thm::Anc-VIE` against the standard
VI rate $\gamma^k (1 + \gamma)$ (`AnchoredVI.tex:291–298`): rate 1 is strictly faster whenever
`1 / 2 ≤ γ < 1` and `1 ≤ k`, and rate 2 is strictly faster for all `0 < γ < 1` and `k : ℕ`
under monotone initialization. -/
theorem thm_Anc_VIE_lt_vi_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] (Q₀ : BoundedBorelMap (S × A) ℝ) (k : ℕ) :
    (1 / 2 ≤ γ → 1 ≤ k →
      ‖M.policyQBellmanOp γ π (ancVI (M.policyQBellmanOp γ π) γ Q₀ k) -
          ancVI (M.policyQBellmanOp γ π) γ Q₀ k‖ ≤
        rateCoeff₁ γ k * ‖Q₀ - M.policyQValue hγ₀.le hγ₁ π‖ ∧
      rateCoeff₁ γ k < γ ^ k * (1 + γ) ∧
      (Q₀ ≠ M.policyQValue hγ₀.le hγ₁ π →
        ‖M.policyQBellmanOp γ π (ancVI (M.policyQBellmanOp γ π) γ Q₀ k) -
            ancVI (M.policyQBellmanOp γ π) γ Q₀ k‖ <
          γ ^ k * (1 + γ) * ‖Q₀ - M.policyQValue hγ₀.le hγ₁ π‖)) ∧
    (((∀ sa, Q₀ sa ≤ M.policyQBellmanOp γ π Q₀ sa) ∨
        (∀ sa, M.policyQBellmanOp γ π Q₀ sa ≤ Q₀ sa)) →
      ‖M.policyQBellmanOp γ π (ancVI (M.policyQBellmanOp γ π) γ Q₀ k) -
          ancVI (M.policyQBellmanOp γ π) γ Q₀ k‖ ≤
        rateCoeff₂ γ k * ‖Q₀ - M.policyQValue hγ₀.le hγ₁ π‖ ∧
      rateCoeff₂ γ k < γ ^ k * (1 + γ) ∧
      (Q₀ ≠ M.policyQValue hγ₀.le hγ₁ π →
        ‖M.policyQBellmanOp γ π (ancVI (M.policyQBellmanOp γ π) γ Q₀ k) -
            ancVI (M.policyQBellmanOp γ π) γ Q₀ k‖ <
          γ ^ k * (1 + γ) * ‖Q₀ - M.policyQValue hγ₀.le hγ₁ π‖)) := by
  refine ⟨fun hhalf hk ↦ ?_, fun hinit ↦ ?_⟩
  · have hle := thm_Anc_VIE_rate1_Q M hγ₀ hγ₁ π Q₀ k
    have hlt := rateCoeff₁_lt_vi hhalf hγ₁ hk
    refine ⟨hle, hlt, fun hne ↦ ?_⟩
    have hpos : 0 < ‖Q₀ - M.policyQValue hγ₀.le hγ₁ π‖ := norm_sub_pos_iff.mpr hne
    exact hle.trans_lt (mul_lt_mul_of_pos_right hlt hpos)
  · have hle := thm_Anc_VIE_rate2_Q M hγ₀ hγ₁ π hinit k
    have hlt := rateCoeff₂_lt_vi hγ₀ hγ₁ k
    refine ⟨hle, hlt, fun hne ↦ ?_⟩
    have hpos : 0 < ‖Q₀ - M.policyQValue hγ₀.le hγ₁ π‖ := norm_sub_pos_iff.mpr hne
    exact hle.trans_lt (mul_lt_mul_of_pos_right hlt hpos)

end Papers.arxiv_2305_16569
