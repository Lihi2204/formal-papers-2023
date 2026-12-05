module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Ernest K. Ryu, "Accelerating
   Value Iteration with Anchoring", arXiv:2305.16569 (v1), https://arxiv.org/abs/2305.16569v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.BoundedBorelKernel
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Measurable

/-!
# Bellman Optimality Operator: Anti-Optimality and Convex Hahn--Banach Bounds

Formalization of `lem::anti-fixed-point`, the pointwise sandwich norm bound, the convex
Hahn--Banach operator bounds (`lem::Anc-VIC-1-1-H1` and the sharp repaired `lem::Anc-VIC-1-1-H2`),
the finite-action greedy-policy witnesses, and the literal disproof of the swapped-$\alpha$
statement in `lem::Anc-VIC-1-1-H2` from Lee and Ryu (`arXiv:2305.16569v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2305_16569.antiOptVValue_le_optVValue`,
  `Papers.arxiv_2305_16569.antiOptQValue_le_optQValue`,
  `Papers.arxiv_2305_16569.norm_le_max_of_le_of_le`.
- `Papers.arxiv_2305_16569.lem_Anc_VIC_1_1_H1_V`,
  `Papers.arxiv_2305_16569.lem_Anc_VIC_1_1_H1_Q`,
  `Papers.arxiv_2305_16569.lem_Anc_VIC_1_1_H2_V`,
  `Papers.arxiv_2305_16569.lem_Anc_VIC_1_1_H2_Q`,
  `Papers.arxiv_2305_16569.refutation_lem_Anc_VIC_1_1_H2_swapped_alpha`,
  `Papers.arxiv_2305_16569.exists_lem_Anc_VIC_1_1_H2_witness_bool`.
- `Papers.arxiv_2305_16569.exists_policyTransition_le_opt_H1_V`,
  `Papers.arxiv_2305_16569.exists_policyTransition_le_opt_H1_Q`,
  `Papers.arxiv_2305_16569.exists_policyTransition_ge_opt_H2_V`,
  `Papers.arxiv_2305_16569.exists_policyTransition_ge_opt_H2_Q`.

## Source correspondence

- `AnchoredVI.tex` (`arXiv:2305.16569v1`):
  - `lem::anti-fixed-point` (`L790–L796`): `antiOptVValue_le_optVValue`,
    `antiOptQValue_le_optQValue`.
  - `lem::Anc-VIC-1-1-H1` (`L997–L1001`, `L1007–L1062`): `lem_Anc_VIC_1_1_H1_V`,
    `lem_Anc_VIC_1_1_H1_Q`, `exists_policyTransition_le_opt_H1_V`,
    `exists_policyTransition_le_opt_H1_Q`.
  - `lem::Anc-VIC-1-1-H2` (`L1002–L1006`, `L1063–L1123`): `lem_Anc_VIC_1_1_H2_V`,
    `lem_Anc_VIC_1_1_H2_Q`, `exists_policyTransition_ge_opt_H2_V`,
    `exists_policyTransition_ge_opt_H2_Q`, `refutation_lem_Anc_VIC_1_1_H2_swapped_alpha`,
    `exists_lem_Anc_VIC_1_1_H2_witness_bool`.
  - Sandwich norm (`L1213`): `norm_le_max_of_le_of_le`.

## Formalization notes

- Swapped $\alpha$ and $1-\alpha$ weights in `lem::Anc-VIC-1-1-H2` (`AnchoredVI.tex:1004`, and
  lines `1098, 1111` in its $Q$-space proof): the lemma assumes
  $\bar{U} \le U - (1 - \alpha)\tilde{U} - \alpha \hat{U}^\star$ for $0 \le \alpha \le 1$, but
  writes $\gamma \hat{\mathcal{P}}_H \bar{U} \le T^\star U - \alpha T^\star \tilde{U} -
  (1 - \alpha)\hat{T}^\star \hat{U}^\star$ in the conclusion. This swapped inequality fails on
  the non-degenerate `Bool` MDP with deterministic transition $(s, a) \mapsto a$, non-constant
  rewards $r(\mathrm{true}, \mathrm{true}) = 2$, $r(\mathrm{true}, \mathrm{false}) = 0$,
  $r(\mathrm{false}, \mathrm{true}) = 4$, $r(\mathrm{false}, \mathrm{false}) = 1$, $\gamma = 1/2$,
  $\alpha = 1/4$ (where $\hat{V}^\star(\mathrm{false}) = 2$, $\hat{V}^\star(\mathrm{true}) = 1$,
  $V^\star(\mathrm{false}) = 6$, $V^\star(\mathrm{true}) = 4$), $\tilde{U} \equiv -40$,
  $\bar{U}(\mathrm{true}) = 1$, $\bar{U}(\mathrm{false}) = 2$, and
  $U = (1 - \alpha)\tilde{U} + \alpha \hat{V}^\star + \bar{U}$, where the right-hand side at
  $\mathrm{true}$ is $-69/8$ while any contraction $\hat{\mathcal{P}}_H$ with
  $\|\hat{\mathcal{P}}_H\| \le 1$ satisfies
  $(\gamma \hat{\mathcal{P}}_H \bar{U})(\mathrm{true}) \ge -1$
  (`refutation_lem_Anc_VIC_1_1_H2_swapped_alpha`). With the intended coefficients
  $(1 - \alpha) T^\star \tilde{U}$ and $\alpha \hat{T}^\star \hat{U}^\star$ (as used at
  `AnchoredVI.tex:1066, 1087, 1115`), both $V$- and $Q$-space forms hold sharply
  (`lem_Anc_VIC_1_1_H2_V`, `lem_Anc_VIC_1_1_H2_Q`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2305_16569

/-! ### Section 1: Fixed-Point Ordering (`lem::anti-fixed-point`) and Sandwich Norm -/

/-- Anti-optimal fixed point lies below the optimal fixed point in state-value space
(`lem::anti-fixed-point`, `AnchoredVI.tex:790–796`). -/
theorem antiOptVValue_le_optVValue {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hT_inf : ∀ V : BoundedBorelMap S ℝ, Measurable (M.antiOptBellmanVFun γ V))
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V)) (s : S) :
    M.antiOptVValue hγ₀.le hγ₁ hT_inf s ≤ M.optVValue hγ₀.le hγ₁ hT_sup s :=
  M.antiOptVValue_le_optVValue hγ₀.le hγ₁ hT_inf hT_sup s

/-- Anti-optimal fixed point lies below the optimal fixed point in action-value space
(`lem::anti-fixed-point`, `AnchoredVI.tex:790–796`). -/
theorem antiOptQValue_le_optQValue {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hQ_inf : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨅ a' : A, Q (s', a')))
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    (sa : S × A) :
    M.antiOptQValue hγ₀.le hγ₁ hQ_inf sa ≤ M.optQValue hγ₀.le hγ₁ hQ_sup sa :=
  M.antiOptQValue_le_optQValue hγ₀.le hγ₁ hQ_inf hQ_sup sa

/-- Pointwise sandwich norm bound (`AnchoredVI.tex:1213`): if `B₁ ≤ A ≤ B₂` pointwise, then
`‖A‖ ≤ max ‖B₁‖ ‖B₂‖`. -/
theorem norm_le_max_of_le_of_le {X : Type*} [MeasurableSpace X]
    {B₁ A B₂ : BoundedBorelMap X ℝ} (h₁ : ∀ x, B₁ x ≤ A x) (h₂ : ∀ x, A x ≤ B₂ x) :
    ‖A‖ ≤ max ‖B₁‖ ‖B₂‖ := by
  refine (BoundedBorelMap.norm_le (le_max_of_le_left (norm_nonneg B₁))).2 fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  have hb1 : |B₁ x| ≤ ‖B₁‖ := by simpa only [Real.norm_eq_abs] using B₁.norm_coe_le_norm x
  have hb2 : |B₂ x| ≤ ‖B₂‖ := by simpa only [Real.norm_eq_abs] using B₂.norm_coe_le_norm x
  refine ⟨?_, ?_⟩
  · have hneg1 : -‖B₁‖ ≤ B₁ x := neg_le_of_abs_le hb1
    linarith [h₁ x, le_max_left ‖B₁‖ ‖B₂‖]
  · have hpos2 : B₂ x ≤ ‖B₂‖ := (le_abs_self (B₂ x)).trans hb2
    linarith [h₂ x, le_max_right ‖B₁‖ ‖B₂‖]

/-! ### Section 2: Convex Hahn--Banach Bounds (`H1` and Repaired `H2`) and Disproof -/

private lemma bddAbove_optActionVal {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ) (s : S) :
    BddAbove (Set.range fun a : A ↦ M.optActionVal γ V (s, a)) :=
  ⟨‖M.reward‖ + |γ| * ‖V‖, fun _ ⟨a, ha⟩ ↦
    ha ▸ (le_abs_self _).trans (M.abs_optActionVal_le γ V (s, a))⟩

private lemma bddBelow_optActionVal {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ) (s : S) :
    BddBelow (Set.range fun a : A ↦ M.optActionVal γ V (s, a)) :=
  ⟨-(‖M.reward‖ + |γ| * ‖V‖), fun _ ⟨a, ha⟩ ↦
    ha ▸ neg_le_of_abs_le (M.abs_optActionVal_le γ V (s, a))⟩

private lemma bddAbove_bb_apply {X : Type*} [MeasurableSpace X] (f : BoundedBorelMap X ℝ) :
    BddAbove (Set.range fun x ↦ f x) :=
  ⟨‖f‖, fun _ ⟨x, hx⟩ ↦ hx ▸ (le_abs_self (f x)).trans
    (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)⟩

private lemma bddBelow_bb_apply {X : Type*} [MeasurableSpace X] (f : BoundedBorelMap X ℝ) :
    BddBelow (Set.range fun x ↦ f x) :=
  ⟨-‖f‖, fun _ ⟨x, hx⟩ ↦ hx ▸ neg_le_of_abs_le
    (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)⟩

private lemma bddAbove_prodMk_bb {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (Q : BoundedBorelMap (S × A) ℝ) (s : S) : BddAbove (Set.range fun a : A ↦ Q (s, a)) :=
  ⟨‖Q‖, fun _ ⟨a, ha⟩ ↦ ha ▸ (le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs] using Q.norm_coe_le_norm (s, a))⟩

private lemma bddBelow_prodMk_bb {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (Q : BoundedBorelMap (S × A) ℝ) (s : S) : BddBelow (Set.range fun a : A ↦ Q (s, a)) :=
  ⟨-‖Q‖, fun _ ⟨a, ha⟩ ↦ ha ▸ neg_le_of_abs_le
    (by simpa only [Real.norm_eq_abs] using Q.norm_coe_le_norm (s, a))⟩

private lemma abs_iSup_action_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (Q : BoundedBorelMap (S × A) ℝ) (s : S) : |⨆ a' : A, Q (s, a')| ≤ ‖Q‖ := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hq : ∀ a', |Q (s, a')| ≤ ‖Q‖ := fun a' ↦ by
    simpa only [Real.norm_eq_abs] using Q.norm_coe_le_norm (s, a')
  exact abs_le.2 ⟨(neg_le_of_abs_le (hq a₀)).trans (le_ciSup (bddAbove_prodMk_bb Q s) a₀),
    ciSup_le fun a' ↦ (le_abs_self _).trans (hq a')⟩

private lemma abs_iInf_action_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (Q : BoundedBorelMap (S × A) ℝ) (s : S) : |⨅ a' : A, Q (s, a')| ≤ ‖Q‖ := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hq : ∀ a', |Q (s, a')| ≤ ‖Q‖ := fun a' ↦ by
    simpa only [Real.norm_eq_abs] using Q.norm_coe_le_norm (s, a')
  exact abs_le.2 ⟨le_ciInf fun a' ↦ neg_le_of_abs_le (hq a'),
    (ciInf_le (bddBelow_prodMk_bb Q s) a₀).trans ((le_abs_self _).trans (hq a₀))⟩

private lemma integrable_sup_action {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (Q : BoundedBorelMap (S × A) ℝ) (hm : Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    (μ : Measure S) [IsFiniteMeasure μ] : Integrable (fun s' ↦ ⨆ a' : A, Q (s', a')) μ :=
  .of_bound hm.aestronglyMeasurable ‖Q‖ (Eventually.of_forall fun s' ↦ by
    rw [Real.norm_eq_abs]; exact abs_iSup_action_le Q s')

private lemma integrable_inf_action {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (Q : BoundedBorelMap (S × A) ℝ) (hm : Measurable (fun s' ↦ ⨅ a' : A, Q (s', a')))
    (μ : Measure S) [IsFiniteMeasure μ] : Integrable (fun s' ↦ ⨅ a' : A, Q (s', a')) μ :=
  .of_bound hm.aestronglyMeasurable ‖Q‖ (Eventually.of_forall fun s' ↦ by
    rw [Real.norm_eq_abs]; exact abs_iInf_action_le Q s')

private lemma integral_convex_const_bound {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {f g h : S → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (c₁ c₂ d : ℝ)
    (hle : ∀ s', f s' ≤ c₁ * g s' + c₂ * h s' + d) :
    ∫ s', f s' ∂μ ≤ c₁ * (∫ s', g s' ∂μ) + c₂ * (∫ s', h s' ∂μ) + d := by
  have hint1 : Integrable (fun s' ↦ c₁ * g s' + c₂ * h s') μ :=
    (hg.const_mul c₁).add (hh.const_mul c₂)
  have hint2 : Integrable (fun s' ↦ (c₁ * g s' + c₂ * h s') + d) μ :=
    hint1.add (integrable_const d)
  have hmono := integral_mono hf hint2 fun s' ↦ by simpa only [add_assoc] using hle s'
  rw [integral_add hint1 (integrable_const d), integral_add (hg.const_mul c₁) (hh.const_mul c₂),
    integral_const_mul, integral_const_mul] at hmono
  simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
    one_mul] at hmono
  exact hmono

private lemma const_integral_convex_bound {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {f g h : S → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (c₁ c₂ d : ℝ)
    (hle : ∀ s', c₁ * g s' + c₂ * h s' + d ≤ f s') :
    c₁ * (∫ s', g s' ∂μ) + c₂ * (∫ s', h s' ∂μ) + d ≤ ∫ s', f s' ∂μ := by
  have hint1 : Integrable (fun s' ↦ c₁ * g s' + c₂ * h s') μ :=
    (hg.const_mul c₁).add (hh.const_mul c₂)
  have hint2 : Integrable (fun s' ↦ (c₁ * g s' + c₂ * h s') + d) μ :=
    hint1.add (integrable_const d)
  have hmono := integral_mono hint2 hf fun s' ↦ by simpa only [add_assoc] using hle s'
  rw [integral_add hint1 (integrable_const d), integral_add (hg.const_mul c₁) (hh.const_mul c₂),
    integral_const_mul, integral_const_mul] at hmono
  simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
    one_mul] at hmono
  exact hmono

/-- First convex Hahn--Banach bound for the $V$-space Bellman optimality operator
(`lem::Anc-VIC-1-1-H1`, `AnchoredVI.tex:997–1001`), valid for all $0 < \gamma \le 1$ and arbitrary
`Vstar : BoundedBorelMap S ℝ` (taking `P_H` both contractive and pointwise positive). -/
theorem lem_Anc_VIC_1_1_H1_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (_hγ₁ : γ ≤ 1)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (U tildeU Vstar barU : BoundedBorelMap S ℝ)
    (h : ∀ s, U s - (1 - α) * tildeU s - α * Vstar s ≤ barU s) :
    ∃ P_H : BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ,
      ‖P_H‖ ≤ 1 ∧
      (∀ f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P_H f s) ∧
      ∀ s, M.optBellmanVFun γ U s - (1 - α) * M.optBellmanVFun γ tildeU s -
          α * M.optBellmanVFun γ Vstar s ≤ (γ • P_H barU) s := by
  classical
  by_cases hS : Nonempty S
  · obtain ⟨P_H, hnorm, hpos, _, hsup⟩ := BoundedBorelMap.exists_pos_norm_le_one_op_const_iSup
      (Y := S) barU
    refine ⟨P_H, hnorm, hpos, fun s ↦ ?_⟩
    rw [BoundedBorelMap.smul_apply, smul_eq_mul, hsup s]
    have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
    have hmain : M.optBellmanVFun γ U s ≤
        (1 - α) * M.optBellmanVFun γ tildeU s + α * M.optBellmanVFun γ Vstar s +
          γ * ⨆ s', barU s' := by
      rw [M.optBellmanVFun_def]
      refine ciSup_le fun a ↦ ?_
      have : IsMarkovKernel M.transition := M.transition_markov
      let μ : Measure S := M.transition (s, a)
      have hint := integral_convex_const_bound μ (U.integrable μ) (tildeU.integrable μ)
        (Vstar.integrable μ) (1 - α) α (⨆ x, barU x) fun s' ↦ by
        have hbar : barU s' ≤ ⨆ x, barU x := le_ciSup (bddAbove_bb_apply barU) s'
        linarith [h s']
      have h_act : M.optActionVal γ U (s, a) ≤ (1 - α) * M.optActionVal γ tildeU (s, a) +
          α * M.optActionVal γ Vstar (s, a) + γ * ⨆ x, barU x := by
        simp only [MeasurableMDP.optActionVal_apply]
        have hmul := mul_le_mul_of_nonneg_left hint hγ₀.le
        linarith
      have h_tu : (1 - α) * M.optActionVal γ tildeU (s, a) ≤
          (1 - α) * M.optBellmanVFun γ tildeU s := by
        refine mul_le_mul_of_nonneg_left ?_ h1a
        rw [M.optBellmanVFun_def]
        exact le_ciSup (bddAbove_optActionVal M γ tildeU s) a
      have h_vs : α * M.optActionVal γ Vstar (s, a) ≤ α * M.optBellmanVFun γ Vstar s := by
        refine mul_le_mul_of_nonneg_left ?_ hα₀
        rw [M.optBellmanVFun_def]
        exact le_ciSup (bddAbove_optActionVal M γ Vstar s) a
      linarith
    linarith
  · exact ⟨0, by simp, fun _ _ s ↦ (not_nonempty_iff.mp hS).elim s,
      fun s ↦ (not_nonempty_iff.mp hS).elim s⟩

/-- First convex Hahn--Banach bound for the $Q$-space Bellman optimality operator
(`lem::Anc-VIC-1-1-H1`, `AnchoredVI.tex:997–1001`), valid for all $0 < \gamma \le 1$ and arbitrary
`Qstar : BoundedBorelMap (S × A) ℝ` without extra measurability assumptions. -/
theorem lem_Anc_VIC_1_1_H1_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (_hγ₁ : γ ≤ 1)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (Q tildeQ Qstar barQ : BoundedBorelMap (S × A) ℝ)
    (hmQ : Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    (hmTilde : Measurable (fun s' ↦ ⨆ a' : A, tildeQ (s', a')))
    (hmStar : Measurable (fun s' ↦ ⨆ a' : A, Qstar (s', a')))
    (h : ∀ sa, Q sa - (1 - α) * tildeQ sa - α * Qstar sa ≤ barQ sa) :
    ∃ P_H : BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ,
      ‖P_H‖ ≤ 1 ∧
      (∀ f, (∀ sa, 0 ≤ f sa) → ∀ sa, 0 ≤ P_H f sa) ∧
      ∀ sa, M.optBellmanQFun γ Q sa - (1 - α) * M.optBellmanQFun γ tildeQ sa -
          α * M.optBellmanQFun γ Qstar sa ≤ (γ • P_H barQ) sa := by
  classical
  by_cases hS : Nonempty S
  · have : Nonempty (S × A) := inferInstance
    obtain ⟨P_H, hnorm, hpos, _, hsup⟩ := BoundedBorelMap.exists_pos_norm_le_one_op_const_iSup
      (Y := S × A) barQ
    refine ⟨P_H, hnorm, hpos, fun sa ↦ ?_⟩
    rw [BoundedBorelMap.smul_apply, smul_eq_mul, hsup sa]
    have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
    have hpt : ∀ s' : S, (⨆ a' : A, Q (s', a')) ≤
        (1 - α) * (⨆ a' : A, tildeQ (s', a')) + α * (⨆ a' : A, Qstar (s', a')) +
          ⨆ p, barQ p := fun s' ↦ by
      refine ciSup_le fun a' ↦ ?_
      have ht := mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_prodMk_bb tildeQ s') a') h1a
      have hst := mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_prodMk_bb Qstar s') a') hα₀
      have hb := le_ciSup (bddAbove_bb_apply barQ) (s', a')
      linarith [h (s', a')]
    have : IsMarkovKernel M.transition := M.transition_markov
    let μ : Measure S := M.transition sa
    have hint := integral_convex_const_bound μ (integrable_sup_action Q hmQ μ)
      (integrable_sup_action tildeQ hmTilde μ) (integrable_sup_action Qstar hmStar μ)
      (1 - α) α (⨆ p, barQ p) hpt
    simp only [MeasurableMDP.optBellmanQFun_def]
    have hmul := mul_le_mul_of_nonneg_left hint hγ₀.le
    linarith
  · exact ⟨0, by simp, fun _ _ sa ↦ (not_nonempty_iff.mp hS).elim sa.1,
      fun sa ↦ (not_nonempty_iff.mp hS).elim sa.1⟩

private def boolDemoRew (p : Bool × Bool) : ℝ :=
  if p.1 then (if p.2 then 2 else 0) else (if p.2 then 4 else 1)

private def boolDemoMDP : MeasurableMDP Bool Bool :=
  { transition := Kernel.deterministic (fun p : Bool × Bool ↦ p.2) measurable_snd
    transition_markov := inferInstance
    reward := BoundedBorelMap.ofPointwiseBdd boolDemoRew Measurable.of_discrete
      ⟨4, fun ⟨s, a⟩ ↦ by cases s <;> cases a <;> norm_num [boolDemoRew]⟩ }

private lemma boolDemoMDP_optActionVal (V : BoundedBorelMap Bool ℝ) (s a : Bool) :
    boolDemoMDP.optActionVal (1 / 2) V (s, a) = boolDemoRew (s, a) + (1 / 2) * V a := by
  rw [MeasurableMDP.optActionVal_apply]
  simp only [boolDemoMDP, BoundedBorelMap.ofPointwiseBdd_apply, Kernel.deterministic_apply]
  rw [integral_dirac' V a V.measurable.stronglyMeasurable]

private lemma boolDemoMDP_antiOptVValue
    (hT_inf : ∀ V : BoundedBorelMap Bool ℝ,
      Measurable (boolDemoMDP.antiOptBellmanVFun (1 / 2) V)) :
    boolDemoMDP.antiOptVValue (γ := 1 / 2) (by norm_num) (by norm_num) hT_inf =
      BoundedBorelMap.ofPointwiseBdd (fun s ↦ if s then 1 else 2) Measurable.of_discrete
        ⟨2, fun s ↦ by cases s <;> norm_num⟩ := by
  refine (boolDemoMDP.antiOptVValue_unique (by norm_num) (by norm_num) hT_inf ?_).symm
  ext s
  rw [boolDemoMDP.antiOptBellmanVOp_apply, boolDemoMDP.antiOptBellmanVFun_def]
  refine le_antisymm ?_ (le_ciInf fun a ↦ ?_)
  · cases s
    · refine (ciInf_le (bddBelow_optActionVal boolDemoMDP (1 / 2) _ false) false).trans ?_
      rw [boolDemoMDP_optActionVal, BoundedBorelMap.ofPointwiseBdd_apply]
      norm_num [boolDemoRew]
    · refine (ciInf_le (bddBelow_optActionVal boolDemoMDP (1 / 2) _ true) false).trans ?_
      rw [boolDemoMDP_optActionVal, BoundedBorelMap.ofPointwiseBdd_apply]
      norm_num [boolDemoRew]
  · cases s <;> cases a <;>
      rw [boolDemoMDP_optActionVal, BoundedBorelMap.ofPointwiseBdd_apply] <;>
      norm_num [boolDemoRew]

private lemma boolDemoMDP_optVValue
    (hT_sup : ∀ V : BoundedBorelMap Bool ℝ,
      Measurable (boolDemoMDP.optBellmanVFun (1 / 2) V)) :
    boolDemoMDP.optVValue (γ := 1 / 2) (by norm_num) (by norm_num) hT_sup =
      BoundedBorelMap.ofPointwiseBdd (fun s ↦ if s then 4 else 6) Measurable.of_discrete
        ⟨6, fun s ↦ by cases s <;> norm_num⟩ := by
  refine (boolDemoMDP.optVValue_unique (by norm_num) (by norm_num) hT_sup ?_).symm
  ext s
  rw [boolDemoMDP.optBellmanVOp_apply, boolDemoMDP.optBellmanVFun_def]
  refine le_antisymm (ciSup_le fun a ↦ ?_) ?_
  · cases s <;> cases a <;>
      rw [boolDemoMDP_optActionVal, BoundedBorelMap.ofPointwiseBdd_apply] <;>
      norm_num [boolDemoRew]
  · cases s
    · refine le_trans ?_ (le_ciSup (bddAbove_optActionVal boolDemoMDP (1 / 2) _ false) true)
      rw [boolDemoMDP_optActionVal, BoundedBorelMap.ofPointwiseBdd_apply]
      norm_num [boolDemoRew]
    · refine le_trans ?_ (le_ciSup (bddAbove_optActionVal boolDemoMDP (1 / 2) _ true) true)
      rw [boolDemoMDP_optActionVal, BoundedBorelMap.ofPointwiseBdd_apply]
      norm_num [boolDemoRew]

/-- Literal disproof of the swapped-$\alpha$ statement in `lem::Anc-VIC-1-1-H2`
(`AnchoredVI.tex:1002–1006`) on a non-degenerate `Bool` MDP with deterministic action-controlled
transition `(s, a) ↦ a`, non-constant rewards, `γ = 1 / 2`, `α = 1 / 4`, distinct optimal value
functions `hatV_star = (2, 1)` and `V_star = (6, 4)`, `tildeU ≡ -40`, `barU = (2, 1)`, and
`U = (1 - α) • tildeU + α • hatV_star + barU`: the hypothesis holds everywhere, yet at `true` the
swapped right-hand side is `-69 / 8` whereas any contractive linear operator `P_hat` satisfies
`(γ • P_hat barU) true ≥ -1`. Proved under standard Lean axioms. -/
theorem refutation_lem_Anc_VIC_1_1_H2_swapped_alpha :
    ∃ (M : MeasurableMDP Bool Bool)
      (hT_inf : ∀ V : BoundedBorelMap Bool ℝ, Measurable (M.antiOptBellmanVFun (1 / 2) V))
      (hT_sup : ∀ V : BoundedBorelMap Bool ℝ, Measurable (M.optBellmanVFun (1 / 2) V))
      (α : ℝ) (U tildeU barU : BoundedBorelMap Bool ℝ),
      0 < α ∧ α < 1 ∧
      let γ : ℝ := 1 / 2
      let hatV_star := M.antiOptVValue (γ := γ) (by norm_num) (by norm_num) hT_inf
      let V_star := M.optVValue (γ := γ) (by norm_num) (by norm_num) hT_sup
      hatV_star false = 2 ∧ hatV_star true = 1 ∧
      V_star false = 6 ∧ V_star true = 4 ∧
      (∀ s, barU s ≤ U s - (1 - α) * tildeU s - α * hatV_star s) ∧
      ¬ ∃ P_hat : BoundedBorelMap Bool ℝ →L[ℝ] BoundedBorelMap Bool ℝ,
        ‖P_hat‖ ≤ 1 ∧
        ∀ s, (γ • P_hat barU) s ≤
          M.optBellmanVFun γ U s - α * M.optBellmanVFun γ tildeU s -
            (1 - α) * M.antiOptBellmanVFun γ hatV_star s := by
  let hT_inf : ∀ V : BoundedBorelMap Bool ℝ,
      Measurable (boolDemoMDP.antiOptBellmanVFun (1 / 2) V) :=
    fun _ ↦ Measurable.of_discrete
  let hT_sup : ∀ V : BoundedBorelMap Bool ℝ,
      Measurable (boolDemoMDP.optBellmanVFun (1 / 2) V) :=
    fun _ ↦ Measurable.of_discrete
  let γ : ℝ := 1 / 2
  let hatV_star := boolDemoMDP.antiOptVValue (γ := γ) (by norm_num) (by norm_num) hT_inf
  have hhat_eq : hatV_star =
      BoundedBorelMap.ofPointwiseBdd (fun s ↦ if s then 1 else 2) Measurable.of_discrete
        ⟨2, fun s ↦ by cases s <;> norm_num⟩ :=
    boolDemoMDP_antiOptVValue hT_inf
  have hopt_eq : boolDemoMDP.optVValue (γ := γ) (by norm_num) (by norm_num) hT_sup =
      BoundedBorelMap.ofPointwiseBdd (fun s ↦ if s then 4 else 6) Measurable.of_discrete
        ⟨6, fun s ↦ by cases s <;> norm_num⟩ :=
    boolDemoMDP_optVValue hT_sup
  let tildeU : BoundedBorelMap Bool ℝ := BoundedBorelMap.const (-40)
  let barU : BoundedBorelMap Bool ℝ :=
    BoundedBorelMap.ofPointwiseBdd (fun s ↦ if s then 1 else 2) Measurable.of_discrete
      ⟨2, fun s ↦ by cases s <;> norm_num⟩
  let U : BoundedBorelMap Bool ℝ :=
    BoundedBorelMap.ofPointwiseBdd (fun s ↦ if s then -115 / 4 else -55 / 2)
      Measurable.of_discrete ⟨30, fun s ↦ by cases s <;> norm_num⟩
  have hTU : boolDemoMDP.optBellmanVFun (1 / 2) U true = -99 / 8 := by
    rw [boolDemoMDP.optBellmanVFun_def]
    refine le_antisymm (ciSup_le fun a ↦ ?_) ?_
    · cases a <;> rw [boolDemoMDP_optActionVal, BoundedBorelMap.ofPointwiseBdd_apply] <;>
        norm_num [boolDemoRew, U]
    · refine le_trans ?_ (le_ciSup (bddAbove_optActionVal boolDemoMDP (1 / 2) U true) true)
      rw [boolDemoMDP_optActionVal, BoundedBorelMap.ofPointwiseBdd_apply]
      norm_num [boolDemoRew, U]
  have hTtildeU : boolDemoMDP.optBellmanVFun (1 / 2) tildeU true = -18 := by
    rw [boolDemoMDP.optBellmanVFun_def]
    refine le_antisymm (ciSup_le fun a ↦ ?_) ?_
    · cases a <;> rw [boolDemoMDP_optActionVal, BoundedBorelMap.const_apply] <;>
        norm_num [boolDemoRew, tildeU]
    · refine le_trans ?_ (le_ciSup (bddAbove_optActionVal boolDemoMDP (1 / 2) tildeU true) true)
      rw [boolDemoMDP_optActionVal, BoundedBorelMap.const_apply]
      norm_num [boolDemoRew, tildeU]
  have hThatV : boolDemoMDP.antiOptBellmanVFun (1 / 2) hatV_star true = 1 := by
    rw [boolDemoMDP.antiOptBellmanVFun_def, hhat_eq]
    refine le_antisymm ?_ (le_ciInf fun a ↦ ?_)
    · refine (ciInf_le (bddBelow_optActionVal boolDemoMDP (1 / 2) _ true) false).trans ?_
      rw [boolDemoMDP_optActionVal, BoundedBorelMap.ofPointwiseBdd_apply]
      norm_num [boolDemoRew]
    · cases a <;> rw [boolDemoMDP_optActionVal, BoundedBorelMap.ofPointwiseBdd_apply] <;>
        norm_num [boolDemoRew]
  refine ⟨boolDemoMDP, hT_inf, hT_sup, 1 / 4, U, tildeU, barU, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [boolDemoMDP_antiOptVValue hT_inf, BoundedBorelMap.ofPointwiseBdd_apply]; norm_num
  · rw [boolDemoMDP_antiOptVValue hT_inf, BoundedBorelMap.ofPointwiseBdd_apply]; norm_num
  · rw [hopt_eq, BoundedBorelMap.ofPointwiseBdd_apply]; norm_num
  · rw [hopt_eq, BoundedBorelMap.ofPointwiseBdd_apply]; norm_num
  · intro s
    rw [boolDemoMDP_antiOptVValue hT_inf]
    cases s <;> simp only [U, tildeU, barU, BoundedBorelMap.ofPointwiseBdd_apply,
      BoundedBorelMap.const_apply] <;> norm_num
  · rintro ⟨P_hat, hnorm, hle⟩
    have htrue := hle true
    have hbar_norm : ‖barU‖ ≤ 2 :=
      (BoundedBorelMap.norm_le (by norm_num)).2 fun s ↦ by
        rw [Real.norm_eq_abs]
        cases s <;> rw [BoundedBorelMap.ofPointwiseBdd_apply] <;> norm_num
    have hPbar_pt : |(P_hat barU) true| ≤ 2 := by
      have h1 : |(P_hat barU) true| ≤ ‖P_hat barU‖ := by
        simpa only [Real.norm_eq_abs] using (P_hat barU).norm_coe_le_norm true
      have h2 : ‖P_hat barU‖ ≤ ‖P_hat‖ * ‖barU‖ := ContinuousLinearMap.le_opNorm P_hat barU
      have h3 : ‖P_hat‖ * ‖barU‖ ≤ 1 * 2 :=
        mul_le_mul hnorm hbar_norm (norm_nonneg barU) zero_le_one
      linarith
    have hPbar_lb : -2 ≤ (P_hat barU) true := neg_le_of_abs_le hPbar_pt
    rw [BoundedBorelMap.smul_apply, smul_eq_mul, hTU, hTtildeU] at htrue
    change (1 / 2 : ℝ) * (P_hat barU) true ≤
        -99 / 8 - (1 / 4 : ℝ) * -18 -
          (1 - 1 / 4 : ℝ) * boolDemoMDP.antiOptBellmanVFun (1 / 2) hatV_star true at htrue
    rw [hThatV] at htrue
    linarith

/-- Sharp repaired second convex Hahn--Banach bound for the $V$-space Bellman optimality operator
(`lem::Anc-VIC-1-1-H2`, `AnchoredVI.tex:1002–1006` with `(1 - α)` on `T* tildeU` and `α` on
`hatT* W`), valid for all $0 \le \gamma \le 1$ and arbitrary `W : BoundedBorelMap S ℝ`. -/
theorem lem_Anc_VIC_1_1_H2_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (_hγ₁ : γ ≤ 1)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (U tildeU W barU : BoundedBorelMap S ℝ)
    (h : ∀ s, barU s ≤ U s - (1 - α) * tildeU s - α * W s) :
    ∃ P_hat : BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ,
      ‖P_hat‖ ≤ 1 ∧
      (∀ f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P_hat f s) ∧
      ∀ s, (γ • P_hat barU) s ≤
        M.optBellmanVFun γ U s - (1 - α) * M.optBellmanVFun γ tildeU s -
          α * M.antiOptBellmanVFun γ W s := by
  classical
  by_cases hS : Nonempty S
  · obtain ⟨P_hat, hnorm, hpos, _, hinf⟩ := BoundedBorelMap.exists_pos_norm_le_one_op_const_iInf
      (Y := S) barU
    refine ⟨P_hat, hnorm, hpos, fun s ↦ ?_⟩
    rw [BoundedBorelMap.smul_apply, smul_eq_mul, hinf s]
    have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
    have hmain : (1 - α) * M.optBellmanVFun γ tildeU s + α * M.antiOptBellmanVFun γ W s +
        γ * ⨅ s', barU s' ≤ M.optBellmanVFun γ U s := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hsup_lt : (⨆ a : A, M.optActionVal γ tildeU (s, a)) - ε <
          ⨆ a : A, M.optActionVal γ tildeU (s, a) := by linarith
      obtain ⟨a₀, ha₀⟩ := exists_lt_of_lt_ciSup hsup_lt
      have hW_le : α * M.antiOptBellmanVFun γ W s ≤ α * M.optActionVal γ W (s, a₀) := by
        refine mul_le_mul_of_nonneg_left ?_ hα₀
        rw [M.antiOptBellmanVFun_def]
        exact ciInf_le (bddBelow_optActionVal M γ W s) a₀
      have hU_le : M.optActionVal γ U (s, a₀) ≤ M.optBellmanVFun γ U s := by
        rw [M.optBellmanVFun_def]
        exact le_ciSup (bddAbove_optActionVal M γ U s) a₀
      have : IsMarkovKernel M.transition := M.transition_markov
      let μ : Measure S := M.transition (s, a₀)
      have hint := const_integral_convex_bound μ (U.integrable μ) (tildeU.integrable μ)
        (W.integrable μ) (1 - α) α (⨅ x, barU x) fun s' ↦ by
        have hbar : (⨅ x, barU x) ≤ barU s' := ciInf_le (bddBelow_bb_apply barU) s'
        linarith [h s']
      have h_act : (1 - α) * M.optActionVal γ tildeU (s, a₀) + α * M.optActionVal γ W (s, a₀) +
          γ * ⨅ x, barU x ≤ M.optActionVal γ U (s, a₀) := by
        simp only [MeasurableMDP.optActionVal_apply]
        have hmul := mul_le_mul_of_nonneg_left hint hγ₀
        linarith
      have ht_sup : (1 - α) * (M.optBellmanVFun γ tildeU s - ε) ≤
          (1 - α) * M.optActionVal γ tildeU (s, a₀) := by
        rw [M.optBellmanVFun_def]
        exact mul_le_mul_of_nonneg_left ha₀.le h1a
      have h_eps : (1 - α) * ε ≤ ε := mul_le_of_le_one_left hε.le (by linarith)
      linarith
    linarith
  · exact ⟨0, by simp, fun _ _ s ↦ (not_nonempty_iff.mp hS).elim s,
      fun s ↦ (not_nonempty_iff.mp hS).elim s⟩

/-- Sharp repaired second convex Hahn--Banach bound for the $Q$-space Bellman optimality operator
(`lem::Anc-VIC-1-1-H2`, `AnchoredVI.tex:1002–1006`), valid for all $0 \le \gamma \le 1$ and
arbitrary `What : BoundedBorelMap (S × A) ℝ` without extra measurability assumptions. -/
theorem lem_Anc_VIC_1_1_H2_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (_hγ₁ : γ ≤ 1)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (Q tildeQ What barQ : BoundedBorelMap (S × A) ℝ)
    (hmQ : Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    (hmTilde : Measurable (fun s' ↦ ⨆ a' : A, tildeQ (s', a')))
    (hmWhat : Measurable (fun s' ↦ ⨅ a' : A, What (s', a')))
    (h : ∀ sa, barQ sa ≤ Q sa - (1 - α) * tildeQ sa - α * What sa) :
    ∃ P_hat : BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ,
      ‖P_hat‖ ≤ 1 ∧
      (∀ f, (∀ sa, 0 ≤ f sa) → ∀ sa, 0 ≤ P_hat f sa) ∧
      ∀ sa, (γ • P_hat barQ) sa ≤
        M.optBellmanQFun γ Q sa - (1 - α) * M.optBellmanQFun γ tildeQ sa -
          α * M.antiOptBellmanQFun γ What sa := by
  classical
  by_cases hS : Nonempty S
  · have : Nonempty (S × A) := inferInstance
    obtain ⟨P_hat, hnorm, hpos, _, hinf⟩ := BoundedBorelMap.exists_pos_norm_le_one_op_const_iInf
      (Y := S × A) barQ
    refine ⟨P_hat, hnorm, hpos, fun sa ↦ ?_⟩
    rw [BoundedBorelMap.smul_apply, smul_eq_mul, hinf sa]
    have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
    have hpt : ∀ s' : S, (1 - α) * (⨆ a' : A, tildeQ (s', a')) +
        α * (⨅ a' : A, What (s', a')) + (⨅ p, barQ p) ≤ ⨆ a' : A, Q (s', a') := fun s' ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hsup_lt : (⨆ a' : A, tildeQ (s', a')) - ε < ⨆ a' : A, tildeQ (s', a') := by linarith
      obtain ⟨a₀, ha₀⟩ := exists_lt_of_lt_ciSup hsup_lt
      have ht := mul_le_mul_of_nonneg_left ha₀.le h1a
      have hw := mul_le_mul_of_nonneg_left (ciInf_le (bddBelow_prodMk_bb What s') a₀) hα₀
      have hb := ciInf_le (bddBelow_bb_apply barQ) (s', a₀)
      have hq := le_ciSup (bddAbove_prodMk_bb Q s') a₀
      have h_eps : (1 - α) * ε ≤ ε := mul_le_of_le_one_left hε.le (by linarith)
      linarith [h (s', a₀)]
    have : IsMarkovKernel M.transition := M.transition_markov
    let μ : Measure S := M.transition sa
    have hint := const_integral_convex_bound μ (integrable_sup_action Q hmQ μ)
      (integrable_sup_action tildeQ hmTilde μ) (integrable_inf_action What hmWhat μ)
      (1 - α) α (⨅ p, barQ p) hpt
    simp only [MeasurableMDP.optBellmanQFun_def, MeasurableMDP.antiOptBellmanQFun_def]
    have hmul := mul_le_mul_of_nonneg_left hint hγ₀
    linarith
  · exact ⟨0, by simp, fun _ _ sa ↦ (not_nonempty_iff.mp hS).elim sa.1,
      fun sa ↦ (not_nonempty_iff.mp hS).elim sa.1⟩

/-- Non-vacuity witness on a non-degenerate `Bool` MDP showing that the hypotheses of
`lem::Anc-VIC-1-1-H2` (with $0 < \gamma < 1$, $0 < \alpha < 1$, non-constant reward, nontrivial
action-dependent transitions, and distinct $\hat{V}^\star \ne V^\star$) are jointly inhabited and
satisfy the repaired conclusion `lem_Anc_VIC_1_1_H2_V`. -/
theorem exists_lem_Anc_VIC_1_1_H2_witness_bool :
    ∃ (M : MeasurableMDP Bool Bool)
      (hT_inf : ∀ V : BoundedBorelMap Bool ℝ, Measurable (M.antiOptBellmanVFun (1 / 2) V))
      (hT_sup : ∀ V : BoundedBorelMap Bool ℝ, Measurable (M.optBellmanVFun (1 / 2) V))
      (α : ℝ) (U tildeU barU : BoundedBorelMap Bool ℝ),
      0 < α ∧ α < 1 ∧
      let γ : ℝ := 1 / 2
      let hatV_star := M.antiOptVValue (γ := γ) (by norm_num) (by norm_num) hT_inf
      let V_star := M.optVValue (γ := γ) (by norm_num) (by norm_num) hT_sup
      hatV_star false = 2 ∧ hatV_star true = 1 ∧
      V_star false = 6 ∧ V_star true = 4 ∧
      (∀ s, barU s ≤ U s - (1 - α) * tildeU s - α * hatV_star s) ∧
      ∃ P_hat : BoundedBorelMap Bool ℝ →L[ℝ] BoundedBorelMap Bool ℝ,
        ‖P_hat‖ ≤ 1 ∧ (∀ f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P_hat f s) ∧
        ∀ s, (γ • P_hat barU) s ≤
          M.optBellmanVFun γ U s - (1 - α) * M.optBellmanVFun γ tildeU s -
            α * M.antiOptBellmanVFun γ hatV_star s := by
  let rewFun : Bool × Bool → ℝ := fun p ↦
    if p.1 then (if p.2 then 2 else 0) else (if p.2 then 4 else 1)
  let M : MeasurableMDP Bool Bool :=
    { transition := Kernel.deterministic (fun p : Bool × Bool ↦ p.2) measurable_snd
      transition_markov := inferInstance
      reward := BoundedBorelMap.ofPointwiseBdd rewFun Measurable.of_discrete
        ⟨4, fun ⟨s, a⟩ ↦ by cases s <;> cases a <;> norm_num [rewFun]⟩ }
  let hT_inf : ∀ V : BoundedBorelMap Bool ℝ, Measurable (M.antiOptBellmanVFun (1 / 2) V) :=
    fun _ ↦ Measurable.of_discrete
  let hT_sup : ∀ V : BoundedBorelMap Bool ℝ, Measurable (M.optBellmanVFun (1 / 2) V) :=
    fun _ ↦ Measurable.of_discrete
  let γ : ℝ := 1 / 2
  have hact : ∀ (V : BoundedBorelMap Bool ℝ) (s a : Bool),
      M.optActionVal γ V (s, a) = rewFun (s, a) + (1 / 2) * V a := fun V s a ↦ by
    rw [MeasurableMDP.optActionVal_apply]
    simp only [M, BoundedBorelMap.ofPointwiseBdd_apply, Kernel.deterministic_apply]
    rw [integral_dirac' V a V.measurable.stronglyMeasurable]
  let hatV_fun : BoundedBorelMap Bool ℝ :=
    BoundedBorelMap.ofPointwiseBdd (fun s ↦ if s then 1 else 2) Measurable.of_discrete
      ⟨2, fun s ↦ by cases s <;> norm_num⟩
  let optV_fun : BoundedBorelMap Bool ℝ :=
    BoundedBorelMap.ofPointwiseBdd (fun s ↦ if s then 4 else 6) Measurable.of_discrete
      ⟨6, fun s ↦ by cases s <;> norm_num⟩
  have hhat_eq : M.antiOptVValue (γ := γ) (by norm_num) (by norm_num) hT_inf = hatV_fun := by
    refine (M.antiOptVValue_unique (by norm_num) (by norm_num) hT_inf ?_).symm
    ext s
    rw [M.antiOptBellmanVOp_apply, M.antiOptBellmanVFun_def]
    refine le_antisymm ?_ (le_ciInf fun a ↦ ?_)
    · cases s
      · refine (ciInf_le (bddBelow_optActionVal M γ hatV_fun false) false).trans ?_
        rw [hact, BoundedBorelMap.ofPointwiseBdd_apply]; norm_num [rewFun, hatV_fun]
      · refine (ciInf_le (bddBelow_optActionVal M γ hatV_fun true) false).trans ?_
        rw [hact, BoundedBorelMap.ofPointwiseBdd_apply]; norm_num [rewFun, hatV_fun]
    · cases s <;> cases a <;>
        rw [hact, BoundedBorelMap.ofPointwiseBdd_apply] <;> norm_num [rewFun, hatV_fun]
  have hopt_eq : M.optVValue (γ := γ) (by norm_num) (by norm_num) hT_sup = optV_fun := by
    refine (M.optVValue_unique (by norm_num) (by norm_num) hT_sup ?_).symm
    ext s
    rw [M.optBellmanVOp_apply, M.optBellmanVFun_def]
    refine le_antisymm (ciSup_le fun a ↦ ?_) ?_
    · cases s <;> cases a <;>
        rw [hact, BoundedBorelMap.ofPointwiseBdd_apply] <;> norm_num [rewFun, optV_fun]
    · cases s
      · refine le_trans ?_ (le_ciSup (bddAbove_optActionVal M γ optV_fun false) true)
        rw [hact, BoundedBorelMap.ofPointwiseBdd_apply]; norm_num [rewFun, optV_fun]
      · refine le_trans ?_ (le_ciSup (bddAbove_optActionVal M γ optV_fun true) true)
        rw [hact, BoundedBorelMap.ofPointwiseBdd_apply]; norm_num [rewFun, optV_fun]
  let U : BoundedBorelMap Bool ℝ :=
    BoundedBorelMap.ofPointwiseBdd (fun s ↦ if s then 2 else 1) Measurable.of_discrete
      ⟨2, fun s ↦ by cases s <;> norm_num⟩
  let tildeU : BoundedBorelMap Bool ℝ :=
    BoundedBorelMap.ofPointwiseBdd (fun s ↦ if s then 1 else 0) Measurable.of_discrete
      ⟨1, fun s ↦ by cases s <;> norm_num⟩
  let barU : BoundedBorelMap Bool ℝ :=
    BoundedBorelMap.ofPointwiseBdd (fun s ↦ if s then 1 else 0) Measurable.of_discrete
      ⟨1, fun s ↦ by cases s <;> norm_num⟩
  have hle : ∀ s, barU s ≤
      U s - (1 - 1 / 2) * tildeU s -
        1 / 2 * M.antiOptVValue (γ := γ) (by norm_num) (by norm_num) hT_inf s := fun s ↦ by
    rw [hhat_eq]
    cases s <;> simp only [U, tildeU, barU, hatV_fun, BoundedBorelMap.ofPointwiseBdd_apply] <;>
      norm_num
  refine ⟨M, hT_inf, hT_sup, 1 / 2, U, tildeU, barU, by norm_num, by norm_num, ?_, ?_, ?_, ?_,
    hle, lem_Anc_VIC_1_1_H2_V M (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      U tildeU (M.antiOptVValue (γ := γ) (by norm_num) (by norm_num) hT_inf) barU hle⟩
  · rw [hhat_eq, BoundedBorelMap.ofPointwiseBdd_apply]; norm_num
  · rw [hhat_eq, BoundedBorelMap.ofPointwiseBdd_apply]; norm_num
  · rw [hopt_eq, BoundedBorelMap.ofPointwiseBdd_apply]; norm_num
  · rw [hopt_eq, BoundedBorelMap.ofPointwiseBdd_apply]; norm_num

section FinitePolicyWitnesses

private def finiteArgmaxList {S A : Type*} (f : S → A → ℝ) (cur : A) : List A → S → A
  | [] => fun _ ↦ cur
  | a :: as => fun s ↦
      let rest := finiteArgmaxList f cur as s
      if f s rest < f s a then a else rest

private lemma measurable_eval_finite {S A : Type*} [Finite A] [MeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (f : S → A → ℝ)
    (hf : ∀ a, Measurable (fun s ↦ f s a)) {g : S → A} (hg : Measurable g) :
    Measurable (fun s ↦ f s (g s)) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have heq : (fun s ↦ f s (g s)) = fun s ↦ ∑ b : A, if g s = b then f s b else 0 := by
    ext s; simp
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun b _ ↦
    Measurable.ite (hg (measurableSet_singleton b)) (hf b) measurable_const

private lemma measurable_finiteArgmaxList {S A : Type*} [Finite A] [MeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (f : S → A → ℝ)
    (hf : ∀ a, Measurable (fun s ↦ f s a)) (cur : A) (as : List A) :
    Measurable (finiteArgmaxList f cur as) := by
  induction as with
  | nil => exact measurable_const
  | cons a as ih =>
    have hlt : MeasurableSet {s | f s (finiteArgmaxList f cur as s) < f s a} :=
      measurableSet_lt (measurable_eval_finite f hf ih) (hf a)
    exact Measurable.ite hlt measurable_const ih

private lemma le_finiteArgmaxList {S A : Type*} (f : S → A → ℝ) (cur : A) (as : List A) (s : S) :
    f s cur ≤ f s (finiteArgmaxList f cur as s) ∧
      ∀ b ∈ as, f s b ≤ f s (finiteArgmaxList f cur as s) := by
  induction as with
  | nil => exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
  | cons a as ih =>
    rcases ih with ⟨ih_cur, ih_as⟩
    dsimp only [finiteArgmaxList]
    split_ifs with h
    · exact ⟨ih_cur.trans h.le, fun b hb ↦ by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact le_rfl
        · exact (ih_as b hb).trans h.le⟩
    · refine ⟨ih_cur, fun b hb ↦ ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact not_lt.mp h
      · exact ih_as b hb

private lemma exists_measurable_argmax {S A : Type*} [Finite A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : S → A → ℝ) (hf : ∀ a, Measurable (fun s ↦ f s a)) :
    ∃ g : S → A, Measurable g ∧ ∀ s a, f s a ≤ f s (g s) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let a₀ : A := Classical.arbitrary A
  refine ⟨finiteArgmaxList f a₀ Finset.univ.toList,
    measurable_finiteArgmaxList f hf a₀ Finset.univ.toList, fun s a ↦ ?_⟩
  exact (le_finiteArgmaxList f a₀ Finset.univ.toList s).2 a
    (Finset.mem_toList.mpr (Finset.mem_univ a))

private lemma exists_measurable_argmin {S A : Type*} [Finite A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : S → A → ℝ) (hf : ∀ a, Measurable (fun s ↦ f s a)) :
    ∃ g : S → A, Measurable g ∧ ∀ s a, f s (g s) ≤ f s a := by
  obtain ⟨g, hg, hmax⟩ := exists_measurable_argmax (fun s a ↦ -f s a) fun a ↦ (hf a).neg
  exact ⟨g, hg, fun s a ↦ neg_le_neg_iff.mp (hmax s a)⟩

/-- Finite-action greedy policy witness for `lem::Anc-VIC-1-1-H1` in $V$-space
(`AnchoredVI.tex:1010–1016`). -/
theorem exists_policyTransition_le_opt_H1_V {S A : Type*} [Finite A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (U tildeU Vstar barU : BoundedBorelMap S ℝ)
    (h : ∀ s, U s - (1 - α) * tildeU s - α * Vstar s ≤ barU s) :
    ∃ (π : Kernel S A) (hπ : IsMarkovKernel π),
      have : IsMarkovKernel π := hπ
      ∀ s, M.optBellmanVFun γ U s - (1 - α) * M.optBellmanVFun γ tildeU s -
        α * M.optBellmanVFun γ Vstar s ≤ (γ • M.policyVTransition π barU) s := by
  obtain ⟨g, hg, hmax⟩ := exists_measurable_argmax (fun s a ↦ M.optActionVal γ U (s, a))
    fun a ↦ (M.optActionVal γ U).measurable.comp measurable_prodMk_right
  let π : Kernel S A := Kernel.deterministic g hg
  have hπ : IsMarkovKernel π := inferInstance
  refine ⟨π, hπ, fun s ↦ ?_⟩
  have hU_eq : M.optBellmanVFun γ U s = M.policyVBellmanOp γ π U s := by
    refine le_antisymm ?_ (M.policyVBellmanOp_le_optBellmanVFun γ π U s)
    rw [M.optBellmanVFun_def]
    refine ciSup_le fun a ↦ ?_
    rw [M.policyVBellmanOp_apply]
    have hdir : ∫ a', M.reward (s, a') + γ * ∫ s', U s' ∂(M.transition (s, a')) ∂(π s) =
        M.optActionVal γ U (s, g s) := by
      have hm : StronglyMeasurable (fun a' ↦ M.optActionVal γ U (s, a')) :=
        ((M.optActionVal γ U).measurable.comp measurable_prodMk_left).stronglyMeasurable
      have hfun : (fun a' ↦ M.reward (s, a') + γ * ∫ s', U s' ∂(M.transition (s, a'))) =
          fun a' ↦ M.optActionVal γ U (s, a') :=
        funext fun a' ↦ (M.optActionVal_apply γ U (s, a')).symm
      change ∫ a', _ ∂(Measure.dirac (g s)) = _
      rw [hfun, integral_dirac' _ (g s) hm]
    rw [hdir]
    exact hmax s a
  have h_tu : M.policyVBellmanOp γ π tildeU s ≤ M.optBellmanVFun γ tildeU s :=
    M.policyVBellmanOp_le_optBellmanVFun γ π tildeU s
  have h_vs : M.policyVBellmanOp γ π Vstar s ≤ M.optBellmanVFun γ Vstar s :=
    M.policyVBellmanOp_le_optBellmanVFun γ π Vstar s
  have h_lin : M.policyVBellmanOp γ π U s - (1 - α) * M.policyVBellmanOp γ π tildeU s -
      α * M.policyVBellmanOp γ π Vstar s =
      (γ • M.policyVTransition π (U - (1 - α) • tildeU - α • Vstar)) s := by
    rw [M.policyVBellmanOp_def, M.policyVBellmanOp_def, M.policyVBellmanOp_def]
    simp only [map_sub, map_smul, BoundedBorelMap.add_apply, BoundedBorelMap.sub_apply,
      BoundedBorelMap.smul_apply, smul_eq_mul]
    ring
  have hmono : (γ • M.policyVTransition π (U - (1 - α) • tildeU - α • Vstar)) s ≤
      (γ • M.policyVTransition π barU) s := by
    rw [BoundedBorelMap.smul_apply, BoundedBorelMap.smul_apply, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (M.policyVTransition_mono π (fun s' ↦ ?_) s) hγ₀
    simpa only [BoundedBorelMap.sub_apply, BoundedBorelMap.smul_apply, smul_eq_mul] using h s'
  have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  have h1 := mul_le_mul_of_nonneg_left h_tu h1a
  have h2 := mul_le_mul_of_nonneg_left h_vs hα₀
  linarith

/-- Finite-action greedy policy witness for `lem::Anc-VIC-1-1-H1` in $Q$-space
(`AnchoredVI.tex:1040–1046`). -/
theorem exists_policyTransition_le_opt_H1_Q {S A : Type*} [Finite A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (Q tildeQ Qstar barQ : BoundedBorelMap (S × A) ℝ)
    (h : ∀ sa, Q sa - (1 - α) * tildeQ sa - α * Qstar sa ≤ barQ sa) :
    ∃ (π : Kernel S A) (hπ : IsMarkovKernel π),
      have : IsMarkovKernel π := hπ
      ∀ sa, M.optBellmanQFun γ Q sa - (1 - α) * M.optBellmanQFun γ tildeQ sa -
        α * M.optBellmanQFun γ Qstar sa ≤ (γ • M.policyQTransition π barQ) sa := by
  have : Countable A := Finite.to_countable
  obtain ⟨g, hg, hmax⟩ := exists_measurable_argmax (fun s' a' ↦ Q (s', a'))
    fun a' ↦ Q.measurable.comp measurable_prodMk_right
  let π : Kernel S A := Kernel.deterministic g hg
  have hπ : IsMarkovKernel π := inferInstance
  refine ⟨π, hπ, fun ⟨s, a⟩ ↦ ?_⟩
  have hQ_eq : M.optBellmanQFun γ Q (s, a) = M.policyQBellmanOp γ π Q (s, a) := by
    rw [M.optBellmanQFun_def, M.policyQBellmanOp_apply]
    congr 2
    refine integral_congr_ae (Eventually.of_forall fun s' ↦ ?_)
    have hm : StronglyMeasurable (fun a' ↦ Q (s', a')) :=
      (Q.measurable.comp measurable_prodMk_left).stronglyMeasurable
    change ⨆ a', Q (s', a') = ∫ a', Q (s', a') ∂(Measure.dirac (g s'))
    rw [integral_dirac' _ (g s') hm]
    exact le_antisymm (ciSup_le (hmax s')) (le_ciSup (bddAbove_prodMk_bb Q s') (g s'))
  have h_tq : M.policyQBellmanOp γ π tildeQ (s, a) ≤ M.optBellmanQFun γ tildeQ (s, a) :=
    M.policyQBellmanOp_le_optBellmanQFun hγ₀ π tildeQ
      (MeasurableMDP.measurable_iSup_action_of_countable tildeQ) s a
  have h_qs : M.policyQBellmanOp γ π Qstar (s, a) ≤ M.optBellmanQFun γ Qstar (s, a) :=
    M.policyQBellmanOp_le_optBellmanQFun hγ₀ π Qstar
      (MeasurableMDP.measurable_iSup_action_of_countable Qstar) s a
  have h_lin : M.policyQBellmanOp γ π Q (s, a) - (1 - α) * M.policyQBellmanOp γ π tildeQ (s, a) -
      α * M.policyQBellmanOp γ π Qstar (s, a) =
      (γ • M.policyQTransition π (Q - (1 - α) • tildeQ - α • Qstar)) (s, a) := by
    rw [M.policyQBellmanOp_def, M.policyQBellmanOp_def, M.policyQBellmanOp_def]
    simp only [map_sub, map_smul, BoundedBorelMap.add_apply, BoundedBorelMap.sub_apply,
      BoundedBorelMap.smul_apply, smul_eq_mul]
    ring
  have hmono : (γ • M.policyQTransition π (Q - (1 - α) • tildeQ - α • Qstar)) (s, a) ≤
      (γ • M.policyQTransition π barQ) (s, a) := by
    rw [BoundedBorelMap.smul_apply, BoundedBorelMap.smul_apply, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (M.policyQTransition_mono π (fun sa' ↦ ?_) (s, a)) hγ₀
    simpa only [BoundedBorelMap.sub_apply, BoundedBorelMap.smul_apply, smul_eq_mul] using h sa'
  have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  have h1 := mul_le_mul_of_nonneg_left h_tq h1a
  have h2 := mul_le_mul_of_nonneg_left h_qs hα₀
  linarith

/-- Finite-action greedy policy witness for the repaired `lem::Anc-VIC-1-1-H2` in $V$-space
(`AnchoredVI.tex:1072–1077`). -/
theorem exists_policyTransition_ge_opt_H2_V {S A : Type*} [Finite A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) {α : ℝ} (hα₀ : 0 ≤ α) (_hα₁ : α ≤ 1)
    (U tildeU W barU : BoundedBorelMap S ℝ)
    (h : ∀ s, barU s ≤ U s - (1 - α) * tildeU s - α * W s) :
    ∃ (π : Kernel S A) (hπ : IsMarkovKernel π),
      have : IsMarkovKernel π := hπ
      ∀ s, (γ • M.policyVTransition π barU) s ≤
        M.optBellmanVFun γ U s - (1 - α) * M.optBellmanVFun γ tildeU s -
          α * M.antiOptBellmanVFun γ W s := by
  have : IsMarkovKernel M.transition := M.transition_markov
  let diffV : BoundedBorelMap S ℝ := U - (1 - α) • tildeU - α • W
  let Kdiff := BoundedBorelMap.kernelCLM M.transition diffV
  obtain ⟨g, hg, hmin⟩ := exists_measurable_argmin (fun s a ↦ Kdiff (s, a))
    fun a ↦ Kdiff.measurable.comp measurable_prodMk_right
  obtain ⟨g_max, _, hmax⟩ := exists_measurable_argmax (fun s a ↦ M.optActionVal γ tildeU (s, a))
    fun a ↦ (M.optActionVal γ tildeU).measurable.comp measurable_prodMk_right
  let π : Kernel S A := Kernel.deterministic g hg
  have hπ : IsMarkovKernel π := inferInstance
  refine ⟨π, hπ, fun s ↦ ?_⟩
  let a₀ : A := g_max s
  have hbar_le : (γ • M.policyVTransition π barU) s ≤ (γ • M.policyVTransition π diffV) s := by
    rw [BoundedBorelMap.smul_apply, BoundedBorelMap.smul_apply, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (M.policyVTransition_mono π (fun s' ↦ ?_) s) hγ₀
    simpa only [diffV, BoundedBorelMap.sub_apply, BoundedBorelMap.smul_apply, smul_eq_mul]
      using h s'
  have hpi_eq : M.policyVTransition π diffV s = Kdiff (s, g s) := by
    rw [M.policyVTransition_apply]
    have hrew : (fun a ↦ ∫ s', diffV s' ∂(M.transition (s, a))) = fun a ↦ Kdiff (s, a) :=
      funext fun a ↦ (BoundedBorelMap.kernelCLM_apply M.transition diffV (s, a)).symm
    rw [hrew]
    change ∫ a, Kdiff (s, a) ∂(Measure.dirac (g s)) = Kdiff (s, g s)
    exact integral_dirac' (fun a ↦ Kdiff (s, a)) (g s)
      (Kdiff.measurable.comp measurable_prodMk_left).stronglyMeasurable
  have hmin_a0 : Kdiff (s, g s) ≤ Kdiff (s, a₀) := hmin s a₀
  have hKdiff_a0 : γ * Kdiff (s, a₀) = M.optActionVal γ U (s, a₀) -
      (1 - α) * M.optActionVal γ tildeU (s, a₀) - α * M.optActionVal γ W (s, a₀) := by
    rw [BoundedBorelMap.kernelCLM_apply]
    let μ : Measure S := M.transition (s, a₀)
    have h_int : ∫ s', diffV s' ∂μ = (∫ s', U s' ∂μ) - (1 - α) * (∫ s', tildeU s' ∂μ) -
        α * (∫ s', W s' ∂μ) := by
      have h1 : Integrable (fun s' ↦ (1 - α) * tildeU s') μ :=
        (tildeU.integrable μ).const_mul (1 - α)
      have h2 : Integrable (fun s' ↦ α * W s') μ := (W.integrable μ).const_mul α
      have hsub1 : (fun s' ↦ diffV s') = fun s' ↦ (U s' - (1 - α) * tildeU s') - α * W s' :=
        funext fun s' ↦ by simp [diffV]
      have hU1 : Integrable (fun s' ↦ U s' - (1 - α) * tildeU s') μ :=
        (U.integrable μ).sub h1
      rw [integral_congr_ae (Eventually.of_forall fun s' ↦ congrFun hsub1 s'),
        integral_sub hU1 h2, integral_sub (U.integrable μ) h1,
        integral_const_mul, integral_const_mul]
    rw [h_int, M.optActionVal_apply, M.optActionVal_apply, M.optActionVal_apply]
    ring
  have h_tu : M.optBellmanVFun γ tildeU s = M.optActionVal γ tildeU (s, a₀) := by
    rw [M.optBellmanVFun_def]
    exact le_antisymm (ciSup_le (hmax s)) (le_ciSup (bddAbove_optActionVal M γ tildeU s) a₀)
  have h_w : M.antiOptBellmanVFun γ W s ≤ M.optActionVal γ W (s, a₀) := by
    rw [M.antiOptBellmanVFun_def]
    exact ciInf_le (bddBelow_optActionVal M γ W s) a₀
  have h_u : M.optActionVal γ U (s, a₀) ≤ M.optBellmanVFun γ U s := by
    rw [M.optBellmanVFun_def]
    exact le_ciSup (bddAbove_optActionVal M γ U s) a₀
  have h_mul : γ * M.policyVTransition π diffV s ≤ γ * Kdiff (s, a₀) :=
    mul_le_mul_of_nonneg_left (hpi_eq.symm ▸ hmin_a0) hγ₀
  have h_tu_mul : (1 - α) * M.optBellmanVFun γ tildeU s =
      (1 - α) * M.optActionVal γ tildeU (s, a₀) :=
    congrArg ((1 - α) * ·) h_tu
  have h_w_mul := mul_le_mul_of_nonneg_left h_w hα₀
  rw [BoundedBorelMap.smul_apply, smul_eq_mul]
  simp only [BoundedBorelMap.smul_apply, smul_eq_mul] at hbar_le
  linarith

/-- Finite-action greedy policy witness for the repaired `lem::Anc-VIC-1-1-H2` in $Q$-space
(`AnchoredVI.tex:1103–1107`). -/
theorem exists_policyTransition_ge_opt_H2_Q {S A : Type*} [Finite A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) {α : ℝ} (hα₀ : 0 ≤ α) (_hα₁ : α ≤ 1)
    (Q tildeQ What barQ : BoundedBorelMap (S × A) ℝ)
    (h : ∀ sa, barQ sa ≤ Q sa - (1 - α) * tildeQ sa - α * What sa) :
    ∃ (π : Kernel S A) (hπ : IsMarkovKernel π),
      have : IsMarkovKernel π := hπ
      ∀ sa, (γ • M.policyQTransition π barQ) sa ≤
        M.optBellmanQFun γ Q sa - (1 - α) * M.optBellmanQFun γ tildeQ sa -
          α * M.antiOptBellmanQFun γ What sa := by
  have : Countable A := Finite.to_countable
  let diffQ : BoundedBorelMap (S × A) ℝ := Q - (1 - α) • tildeQ - α • What
  obtain ⟨g, hg, hmin⟩ := exists_measurable_argmin (fun s' a' ↦ diffQ (s', a'))
    fun a' ↦ diffQ.measurable.comp measurable_prodMk_right
  obtain ⟨g_max, _, hmax⟩ := exists_measurable_argmax (fun s' a' ↦ tildeQ (s', a'))
    fun a' ↦ tildeQ.measurable.comp measurable_prodMk_right
  let π : Kernel S A := Kernel.deterministic g hg
  have hπ : IsMarkovKernel π := inferInstance
  refine ⟨π, hπ, fun sa ↦ ?_⟩
  have hbar_le : (γ • M.policyQTransition π barQ) sa ≤ (γ • M.policyQTransition π diffQ) sa := by
    rw [BoundedBorelMap.smul_apply, BoundedBorelMap.smul_apply, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (M.policyQTransition_mono π (fun sa' ↦ ?_) sa) hγ₀
    simpa only [diffQ, BoundedBorelMap.sub_apply, BoundedBorelMap.smul_apply, smul_eq_mul]
      using h sa'
  have hpi_eq : M.policyQTransition π diffQ sa =
      ∫ s', diffQ (s', g s') ∂(M.transition sa) := by
    rcases sa with ⟨s, a⟩
    rw [M.policyQTransition_apply]
    refine integral_congr_ae (Eventually.of_forall fun s' ↦ ?_)
    change ∫ a', diffQ (s', a') ∂(Measure.dirac (g s')) = diffQ (s', g s')
    exact integral_dirac' (fun a' ↦ diffQ (s', a')) (g s')
      (diffQ.measurable.comp measurable_prodMk_left).stronglyMeasurable
  have hpt : ∀ s' : S, diffQ (s', g s') ≤ (⨆ a', Q (s', a')) -
      (1 - α) * (⨆ a', tildeQ (s', a')) - α * (⨅ a', What (s', a')) := fun s' ↦ by
    let a₀' := g_max s'
    have h1 := hmin s' a₀'
    have ht : (⨆ a', tildeQ (s', a')) = tildeQ (s', a₀') :=
      le_antisymm (ciSup_le (hmax s')) (le_ciSup (bddAbove_prodMk_bb tildeQ s') a₀')
    have hq : Q (s', a₀') ≤ ⨆ a', Q (s', a') := le_ciSup (bddAbove_prodMk_bb Q s') a₀'
    have hw := mul_le_mul_of_nonneg_left (ciInf_le (bddBelow_prodMk_bb What s') a₀') hα₀
    have hd : diffQ (s', a₀') = Q (s', a₀') - (1 - α) * tildeQ (s', a₀') - α * What (s', a₀') :=
      by simp [diffQ]
    have hht : (1 - α) * ⨆ a', tildeQ (s', a') = (1 - α) * tildeQ (s', a₀') :=
      congrArg ((1 - α) * ·) ht
    linarith
  have : IsMarkovKernel M.transition := M.transition_markov
  let μ : Measure S := M.transition sa
  have hm_dg : Integrable (fun s' ↦ diffQ (s', g s')) μ :=
    .of_bound (measurable_eval_finite (fun s' a' ↦ diffQ (s', a'))
      (fun a' ↦ diffQ.measurable.comp measurable_prodMk_right) hg).aestronglyMeasurable
      ‖diffQ‖ (Eventually.of_forall fun s' ↦ diffQ.norm_coe_le_norm (s', g s'))
  have hQ_int : Integrable (fun s' ↦ ⨆ a', Q (s', a')) μ :=
    integrable_sup_action Q (MeasurableMDP.measurable_iSup_action_of_countable Q) μ
  have htQ_int : Integrable (fun s' ↦ ⨆ a', tildeQ (s', a')) μ :=
    integrable_sup_action tildeQ (MeasurableMDP.measurable_iSup_action_of_countable tildeQ) μ
  have hW_int : Integrable (fun s' ↦ ⨅ a', What (s', a')) μ :=
    integrable_inf_action What (MeasurableMDP.measurable_iInf_action_of_countable What) μ
  have h1 : Integrable (fun s' ↦ (1 - α) * ⨆ a', tildeQ (s', a')) μ := htQ_int.const_mul (1 - α)
  have h2 : Integrable (fun s' ↦ α * ⨅ a', What (s', a')) μ := hW_int.const_mul α
  have h12 : Integrable (fun s' ↦ (⨆ a', Q (s', a')) - (1 - α) * ⨆ a', tildeQ (s', a')) μ :=
    hQ_int.sub h1
  have hint : ∫ s', diffQ (s', g s') ∂μ ≤
      (∫ s', ⨆ a', Q (s', a') ∂μ) - (1 - α) * (∫ s', ⨆ a', tildeQ (s', a') ∂μ) -
        α * (∫ s', ⨅ a', What (s', a') ∂μ) := by
    have hle := integral_mono hm_dg (h12.sub h2) hpt
    dsimp only [Pi.sub_apply] at hle
    rwa [integral_sub h12 h2, integral_sub hQ_int h1,
      integral_const_mul, integral_const_mul] at hle
  simp only [MeasurableMDP.optBellmanQFun_def, MeasurableMDP.antiOptBellmanQFun_def]
  have hmul := mul_le_mul_of_nonneg_left (hpi_eq ▸ hint) hγ₀
  have hrew : (M.reward sa + γ * ∫ s', ⨆ a', Q (s', a') ∂M.transition sa) -
      (1 - α) * (M.reward sa + γ * ∫ s', ⨆ a', tildeQ (s', a') ∂M.transition sa) -
      α * (M.reward sa + γ * ∫ s', ⨅ a', What (s', a') ∂M.transition sa) =
      γ * (∫ s', ⨆ a', Q (s', a') ∂M.transition sa -
        (1 - α) * ∫ s', ⨆ a', tildeQ (s', a') ∂M.transition sa -
        α * ∫ s', ⨅ a', What (s', a') ∂M.transition sa) := by ring
  rw [BoundedBorelMap.smul_apply, smul_eq_mul]
  simp only [BoundedBorelMap.smul_apply, smul_eq_mul] at hbar_le
  linarith

end FinitePolicyWitnesses

end Papers.arxiv_2305_16569
