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
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.Decision.MarkovDecisionProcess.ActionValue
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Measurable
public import Papers.arxiv_2305_16569.Defs
public import Papers.arxiv_2305_16569.BellmanConsistency
public import Papers.arxiv_2305_16569.BellmanOptimalityBounds
public import Papers.arxiv_2305_16569.BellmanOptimality

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Undiscounted ($\gamma = 1$) Convergence of Anchored Value Iteration

Formalization of Section 3 (`thm::nonexp_finite`, nonnegative-reward initialization remark, and
`thm::nonexp_infinite`) and Appendix C (`lem::boundedness_Anc-VI` and proofs of `thm::nonexp_finite`
and `thm::nonexp_infinite`) of Lee and Ryu (`arXiv:2305.16569v1`) under standard Lean axioms:

1. **Iterate boundedness (`lem::boundedness_Anc-VI`)**: for any nonexpansive operator `T` with a
   fixed point `U_star`, the undiscounted `ancVI` iterates satisfy `‖U^k - U_star‖ ≤ ‖U₀ - U_star‖`.
2. **Undiscounted Bellman error rates**: specialization of `lem_Anc_VIE_{1,2_1}` and
   `lem_Anc_VIC_{1_1,2_1}` at `γ = 1` (where `ancCoeff 1 i = 0` for `i ≥ 1` and
   `ancBeta 1 k = ancProd 1 1 k = 1 / (k + 1)`) yields the `2 / (k + 1)` bound for arbitrary fixed
   points and the `1 / (k + 1)` bound whenever `U₀ ≤ T U₀` and `U₀ ≤ U_star`.
3. **General measurable MDPs (`thm::nonexp_infinite`)**: when `U₀ ≤ T U₀` and a fixed point exists,
   the `ancVI` iterates increase pointwise monotonically to a fixed point `U_inf ≥ U₀` for both
   Bellman consistency and Bellman optimality operators on `V` and `Q`, using monotone convergence
   of Markov kernel integrals and the monotone supremum interchange lemma.
4. **Finite MDPs (`thm::nonexp_finite`) and finite `PMF` bridges**: on finite state-action spaces,
   pointwise convergence yields uniform supremum-norm convergence `U^k → U_inf`, transported also
   directly onto the finite `PMF`-based operators `policyBellmanOp`, `randPolicyBellmanOp`,
   `optBellmanOp`, `policyQBellmanOp`, `randPolicyQBellmanOp`, and `optQBellmanOp`.

## Main declarations

- `Papers.arxiv_2305_16569.lem_boundedness_Anc_VI`: boundedness of undiscounted `ancVI` iterates.
- `Papers.arxiv_2305_16569.undiscounted_rate2_policyV`,
  `Papers.arxiv_2305_16569.undiscounted_rate2_policyQ`,
  `Papers.arxiv_2305_16569.undiscounted_rate2_optV`,
  `Papers.arxiv_2305_16569.undiscounted_rate2_optQ`,
  `Papers.arxiv_2305_16569.undiscounted_rate1_policyV`,
  `Papers.arxiv_2305_16569.undiscounted_rate1_policyQ`,
  `Papers.arxiv_2305_16569.undiscounted_rate1_optV`,
  `Papers.arxiv_2305_16569.undiscounted_rate1_optQ`: undiscounted `2 / (k + 1)` and `1 / (k + 1)`
  Bellman residual bounds.
- `Papers.arxiv_2305_16569.tendsto_iSup_of_monotone_bdd`,
  `Papers.arxiv_2305_16569.tendsto_iSup_bb_of_monotone`: monotone supremum limit interchange.
- `Papers.arxiv_2305_16569.nonneg_reward_init_le_policyV`,
  `Papers.arxiv_2305_16569.nonneg_reward_init_le_policyQ`,
  `Papers.arxiv_2305_16569.nonneg_reward_init_le_optV`,
  `Papers.arxiv_2305_16569.nonneg_reward_init_le_optQ` (and finite `PMF` counterparts):
  `0 ≤ T 0` under nonnegative rewards.
- `Papers.arxiv_2305_16569.thm_nonexp_infinite_policyV`,
  `Papers.arxiv_2305_16569.thm_nonexp_infinite_policyQ`,
  `Papers.arxiv_2305_16569.thm_nonexp_infinite_optV`,
  `Papers.arxiv_2305_16569.thm_nonexp_infinite_optQ`: undiscounted monotone pointwise
  convergence and `O(1 / k)` rate on general measurable MDPs.
- `Papers.arxiv_2305_16569.thm_nonexp_finite_policyV`,
  `Papers.arxiv_2305_16569.thm_nonexp_finite_policyQ`,
  `Papers.arxiv_2305_16569.thm_nonexp_finite_optV`,
  `Papers.arxiv_2305_16569.thm_nonexp_finite_optQ`,
  `Papers.arxiv_2305_16569.thm_nonexp_finite_pmf_randPolicyV`,
  `Papers.arxiv_2305_16569.thm_nonexp_finite_pmf_policyV`,
  `Papers.arxiv_2305_16569.thm_nonexp_finite_pmf_randPolicyQ`,
  `Papers.arxiv_2305_16569.thm_nonexp_finite_pmf_policyQ`,
  `Papers.arxiv_2305_16569.thm_nonexp_finite_pmf_optV`,
  `Papers.arxiv_2305_16569.thm_nonexp_finite_pmf_optQ`: undiscounted uniform-norm convergence
  and `O(1 / k)` rate on finite measurable and finite `PMF`-based MDPs.

## Source correspondence

- `AnchoredVI.tex` (`arXiv:2305.16569v1`):
  - `lem::boundedness_Anc-VI` (`L1389–L1398`): `lem_boundedness_Anc_VI`.
  - Nonnegative-reward initialization remark (`L496`): `nonneg_reward_init_le_*`.
  - Inner monotone supremum lemma (`L1432–L1437`): `tendsto_iSup_of_monotone_bdd`,
    `tendsto_iSup_bb_of_monotone`.
  - `thm::nonexp_infinite` (`L507–L517`, `L1419–L1451`): `thm_nonexp_infinite_*`.
  - `thm::nonexp_finite` (`L464–L476`, `L1401–L1416`): `thm_nonexp_finite_*` and
    `thm_nonexp_finite_pmf_*`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2305_16569

/-! ### Section 1: Boundedness Lemma (`lem::boundedness_Anc-VI`) and Rate Helpers -/

/-- Boundedness of undiscounted ($\gamma = 1$) `ancVI` iterates relative to any fixed point
$U^\star$ of a nonexpansive operator $T$ (`lem::boundedness_Anc-VI`, `AnchoredVI.tex:1389–1398`).
-/
theorem lem_boundedness_Anc_VI {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E) (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    {U₀ U_star : E} (hfix : T U_star = U_star) (k : ℕ) :
    ‖ancVI T 1 U₀ k - U_star‖ ≤ ‖U₀ - U_star‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ancVI_succ]
    have hsplit :
        ancBeta 1 (k + 1) • U₀ + (1 - ancBeta 1 (k + 1)) • T (ancVI T 1 U₀ k) - U_star =
          (1 - ancBeta 1 (k + 1)) • (T (ancVI T 1 U₀ k) - U_star) +
            ancBeta 1 (k + 1) • (U₀ - U_star) := by
      simp only [smul_sub, sub_smul, one_smul]
      abel
    rw [hsplit]
    have hb_nn : 0 ≤ ancBeta 1 (k + 1) := (ancBeta_pos 1 (k + 1)).le
    have h1b_nn : 0 ≤ 1 - ancBeta 1 (k + 1) := one_sub_ancBeta_nonneg 1 (k + 1)
    calc
      ‖(1 - ancBeta 1 (k + 1)) • (T (ancVI T 1 U₀ k) - U_star) +
          ancBeta 1 (k + 1) • (U₀ - U_star)‖
        ≤ ‖(1 - ancBeta 1 (k + 1)) • (T (ancVI T 1 U₀ k) - U_star)‖ +
            ‖ancBeta 1 (k + 1) • (U₀ - U_star)‖ := norm_add_le _ _
      _ = (1 - ancBeta 1 (k + 1)) * ‖T (ancVI T 1 U₀ k) - U_star‖ +
            ancBeta 1 (k + 1) * ‖U₀ - U_star‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1b_nn, Real.norm_of_nonneg hb_nn]
      _ ≤ (1 - ancBeta 1 (k + 1)) * ‖ancVI T 1 U₀ k - U_star‖ +
            ancBeta 1 (k + 1) * ‖U₀ - U_star‖ := by
            gcongr
            calc ‖T (ancVI T 1 U₀ k) - U_star‖
                = ‖T (ancVI T 1 U₀ k) - T U_star‖ := by rw [hfix]
              _ ≤ ‖ancVI T 1 U₀ k - U_star‖ := hT (ancVI T 1 U₀ k) U_star
      _ ≤ (1 - ancBeta 1 (k + 1)) * ‖U₀ - U_star‖ +
            ancBeta 1 (k + 1) * ‖U₀ - U_star‖ := by gcongr
      _ = ‖U₀ - U_star‖ := by ring

private lemma ancProd_one_one_eq (k : ℕ) : ancProd 1 1 k = 1 / ((k : ℝ) + 1) := by
  cases k with
  | zero =>
    rw [ancProd_of_lt (by omega)]
    norm_num
  | succ m =>
    simpa [Nat.cast_zero, zero_add] using ancProd_one_discount (Nat.zero_le (m + 1))

private lemma norm_pow_one_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ‖P‖ ≤ 1) (n : ℕ) (x : E) :
    ‖(((1 : ℝ) • P) ^ n) x‖ ≤ ‖x‖ := by
  rw [one_smul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    calc ‖P ((P ^ n) x)‖
        ≤ ‖P‖ * ‖(P ^ n) x‖ := P.le_opNorm _
      _ ≤ 1 * ‖x‖ := mul_le_mul hP ih (norm_nonneg _) zero_le_one
      _ = ‖x‖ := one_mul _

private lemma norm_ancVIE_undiscounted_prefix_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : E →L[ℝ] E) (d : E) (k : ℕ) :
    ‖(∑ i ∈ Finset.Icc 1 k,
        (ancCoeff 1 i * ancProd 1 (i + 1) k) • (((1 : ℝ) • P) ^ (k - i + 1)) d) -
        ancBeta 1 k • d‖ ≤
      (1 / ((k : ℝ) + 1)) * ‖d‖ := by
  have hsum : ∑ i ∈ Finset.Icc 1 k,
      (ancCoeff 1 i * ancProd 1 (i + 1) k) • (((1 : ℝ) • P) ^ (k - i + 1)) d = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [ancCoeff_one_discount (Finset.mem_Icc.mp hi).1, zero_mul, zero_smul]
  rw [hsum, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (ancBeta_pos 1 k).le,
    ancBeta_one_discount]

private lemma norm_ancVIE_undiscounted_full_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ‖P‖ ≤ 1) (d : E) (k : ℕ) :
    ‖(∑ i ∈ Finset.Icc 1 k,
        (ancCoeff 1 i * ancProd 1 (i + 1) k) • (((1 : ℝ) • P) ^ (k - i + 1)) d) -
        ancBeta 1 k • d +
        ancProd 1 1 k • (((1 : ℝ) • P) ^ (k + 1)) d‖ ≤
      (2 / ((k : ℝ) + 1)) * ‖d‖ := by
  have hpre := norm_ancVIE_undiscounted_prefix_le P d k
  have htail : ‖ancProd 1 1 k • (((1 : ℝ) • P) ^ (k + 1)) d‖ ≤ (1 / ((k : ℝ) + 1)) * ‖d‖ := by
    rw [norm_smul, Real.norm_of_nonneg (ancProd_nonneg 1 1 k), ancProd_one_one_eq]
    exact mul_le_mul_of_nonneg_left (norm_pow_one_smul_le P hP (k + 1) d) (by positivity)
  calc
    ‖(∑ i ∈ Finset.Icc 1 k,
        (ancCoeff 1 i * ancProd 1 (i + 1) k) • (((1 : ℝ) • P) ^ (k - i + 1)) d) -
        ancBeta 1 k • d + ancProd 1 1 k • (((1 : ℝ) • P) ^ (k + 1)) d‖
      ≤ ‖(∑ i ∈ Finset.Icc 1 k,
          (ancCoeff 1 i * ancProd 1 (i + 1) k) • (((1 : ℝ) • P) ^ (k - i + 1)) d) -
          ancBeta 1 k • d‖ +
          ‖ancProd 1 1 k • (((1 : ℝ) • P) ^ (k + 1)) d‖ := norm_add_le _ _
    _ ≤ (1 / ((k : ℝ) + 1)) * ‖d‖ + (1 / ((k : ℝ) + 1)) * ‖d‖ := add_le_add hpre htail
    _ = (2 / ((k : ℝ) + 1)) * ‖d‖ := by ring

private lemma norm_ancVIC_undiscounted_prefix_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : ℕ → (E →L[ℝ] E)) (d : E) (k : ℕ) :
    ‖(∑ i ∈ Finset.Icc 1 k,
        (ancCoeff 1 i * ancProd 1 (i + 1) k) •
          revCompLM (fun l ↦ ((1 : ℝ) • P l).toLinearMap) i k d) -
        ancBeta 1 k • d‖ ≤
      (1 / ((k : ℝ) + 1)) * ‖d‖ := by
  have hsum : ∑ i ∈ Finset.Icc 1 k,
      (ancCoeff 1 i * ancProd 1 (i + 1) k) •
        revCompLM (fun l ↦ ((1 : ℝ) • P l).toLinearMap) i k d = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [ancCoeff_one_discount (Finset.mem_Icc.mp hi).1, zero_mul, zero_smul]
  rw [hsum, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (ancBeta_pos 1 k).le,
    ancBeta_one_discount]

private lemma norm_ancVIC_undiscounted_full_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℕ → (E →L[ℝ] E)) (hP : ∀ l, ‖P l‖ ≤ 1) (d : E) (k : ℕ) :
    ‖(∑ i ∈ Finset.Icc 1 k,
        (ancCoeff 1 i * ancProd 1 (i + 1) k) •
          revCompLM (fun l ↦ ((1 : ℝ) • P l).toLinearMap) i k d) -
        ancBeta 1 k • d +
        ancProd 1 1 k • revCompLM (fun l ↦ ((1 : ℝ) • P l).toLinearMap) 0 k d‖ ≤
      (2 / ((k : ℝ) + 1)) * ‖d‖ := by
  let L : ℕ → (E →ₗ[ℝ] E) := fun l ↦ ((1 : ℝ) • P l).toLinearMap
  have hL : ∀ l v, ‖L l v‖ ≤ 1 * ‖v‖ := fun l v ↦ by
    change ‖((1 : ℝ) • P l) v‖ ≤ 1 * ‖v‖
    rw [one_smul]
    exact ((P l).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hP l) (norm_nonneg v))
  have hpre := norm_ancVIC_undiscounted_prefix_le P d k
  have htail : ‖ancProd 1 1 k • revCompLM L 0 k d‖ ≤ (1 / ((k : ℝ) + 1)) * ‖d‖ := by
    rw [norm_smul, Real.norm_of_nonneg (ancProd_nonneg 1 1 k), ancProd_one_one_eq]
    have hrc := norm_revCompLM_apply_le L zero_le_one (i := 0) (k := k) (fun l _ v ↦ hL l v) d
    rw [one_pow, one_mul] at hrc
    exact mul_le_mul_of_nonneg_left hrc (by positivity)
  calc
    ‖(∑ i ∈ Finset.Icc 1 k,
        (ancCoeff 1 i * ancProd 1 (i + 1) k) • revCompLM L i k d) -
        ancBeta 1 k • d + ancProd 1 1 k • revCompLM L 0 k d‖
      ≤ ‖(∑ i ∈ Finset.Icc 1 k,
          (ancCoeff 1 i * ancProd 1 (i + 1) k) • revCompLM L i k d) - ancBeta 1 k • d‖ +
          ‖ancProd 1 1 k • revCompLM L 0 k d‖ := norm_add_le _ _
    _ ≤ (1 / ((k : ℝ) + 1)) * ‖d‖ + (1 / ((k : ℝ) + 1)) * ‖d‖ := add_le_add hpre htail
    _ = (2 / ((k : ℝ) + 1)) * ‖d‖ := by ring

/-- Undiscounted $2/(k+1)$ Bellman error bound for the $V$-space policy consistency operator
relative to any fixed point (`AnchoredVI.tex:1408, 1422`), without assuming $V_0 \le T^\pi V_0$. -/
theorem undiscounted_rate2_policyV {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {V₀ V_star : BoundedBorelMap S ℝ}
    (hfix : M.policyVBellmanOp 1 π V_star = V_star) (k : ℕ) :
    let T := M.policyVBellmanOp 1 π
    ‖T (ancVI T 1 V₀ k) - ancVI T 1 V₀ k‖ ≤ (2 / ((k : ℝ) + 1)) * ‖V₀ - V_star‖ := by
  intro T
  rw [lem_Anc_VIE_1_V M 1 π hfix k]
  exact norm_ancVIE_undiscounted_full_le (M.policyVTransition π)
    (M.norm_policyVTransition_le π) (V₀ - V_star) k

/-- Undiscounted $2/(k+1)$ Bellman error bound for the $Q$-space policy consistency operator
relative to any fixed point (`AnchoredVI.tex:1408, 1422`), without assuming $Q_0 \le T^\pi Q_0$. -/
theorem undiscounted_rate2_policyQ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {Q₀ Q_star : BoundedBorelMap (S × A) ℝ}
    (hfix : M.policyQBellmanOp 1 π Q_star = Q_star) (k : ℕ) :
    let T := M.policyQBellmanOp 1 π
    ‖T (ancVI T 1 Q₀ k) - ancVI T 1 Q₀ k‖ ≤ (2 / ((k : ℝ) + 1)) * ‖Q₀ - Q_star‖ := by
  intro T
  rw [lem_Anc_VIE_1_Q M 1 π hfix k]
  exact norm_ancVIE_undiscounted_full_le (M.policyQTransition π)
    (M.norm_policyQTransition_le π) (Q₀ - Q_star) k

/-- Undiscounted $1/(k+1)$ Bellman error bound for the $V$-space policy consistency operator
when $V_0 \le T^\pi V_0$ and $V_0 \le V^\star$ (`AnchoredVI.tex:1414, 1449`). -/
theorem undiscounted_rate1_policyV {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {V₀ V_star : BoundedBorelMap S ℝ}
    (hfix : M.policyVBellmanOp 1 π V_star = V_star)
    (hinit : ∀ s, V₀ s ≤ M.policyVBellmanOp 1 π V₀ s)
    (hle : ∀ s, V₀ s ≤ V_star s) (k : ℕ) :
    let T := M.policyVBellmanOp 1 π
    ‖T (ancVI T 1 V₀ k) - ancVI T 1 V₀ k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖V₀ - V_star‖ := by
  intro T
  have hchain := ancVI_monotone_chain_up (fun (f : BoundedBorelMap S ℝ) s ↦ f s)
    BoundedBorelMap.add_apply (fun c f s ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T (fun _ _ hf s ↦ M.policyVBellmanOp_mono zero_le_one π hf s) 1 hinit
  have hnn : ∀ s, (0 : BoundedBorelMap S ℝ) s ≤ (T (ancVI T 1 V₀ k) - ancVI T 1 V₀ k) s :=
    fun s ↦ by rw [BoundedBorelMap.zero_apply, BoundedBorelMap.sub_apply]; linarith [hchain.2.2 k s]
  have hup := lem_Anc_VIE_2_1_V M zero_lt_one π hfix hle k
  have h0 := norm_le_max_of_le_of_le hnn hup
  rw [norm_zero, max_eq_right (norm_nonneg _)] at h0
  exact h0.trans (norm_ancVIE_undiscounted_prefix_le (M.policyVTransition π) (V₀ - V_star) k)

/-- Undiscounted $1/(k+1)$ Bellman error bound for the $Q$-space policy consistency operator
when $Q_0 \le T^\pi Q_0$ and $Q_0 \le Q^\star$ (`AnchoredVI.tex:1414, 1449`). -/
theorem undiscounted_rate1_policyQ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {Q₀ Q_star : BoundedBorelMap (S × A) ℝ}
    (hfix : M.policyQBellmanOp 1 π Q_star = Q_star)
    (hinit : ∀ sa, Q₀ sa ≤ M.policyQBellmanOp 1 π Q₀ sa)
    (hle : ∀ sa, Q₀ sa ≤ Q_star sa) (k : ℕ) :
    let T := M.policyQBellmanOp 1 π
    ‖T (ancVI T 1 Q₀ k) - ancVI T 1 Q₀ k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖Q₀ - Q_star‖ := by
  intro T
  have hchain := ancVI_monotone_chain_up (fun (f : BoundedBorelMap (S × A) ℝ) sa ↦ f sa)
    BoundedBorelMap.add_apply (fun c f sa ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T (fun _ _ hf sa ↦ M.policyQBellmanOp_mono zero_le_one π hf sa) 1 hinit
  have hnn : ∀ sa,
      (0 : BoundedBorelMap (S × A) ℝ) sa ≤ (T (ancVI T 1 Q₀ k) - ancVI T 1 Q₀ k) sa :=
    fun sa ↦ by
      rw [BoundedBorelMap.zero_apply, BoundedBorelMap.sub_apply]
      linarith [hchain.2.2 k sa]
  have hup := lem_Anc_VIE_2_1_Q M zero_lt_one π hfix hle k
  have h0 := norm_le_max_of_le_of_le hnn hup
  rw [norm_zero, max_eq_right (norm_nonneg _)] at h0
  exact h0.trans (norm_ancVIE_undiscounted_prefix_le (M.policyQTransition π) (Q₀ - Q_star) k)

/-- Undiscounted $2/(k+1)$ Bellman error bound for the $V$-space Bellman optimality operator
when $V_0 \le T^\star V_0$ relative to any fixed point (`AnchoredVI.tex:1408, 1422`). -/
theorem undiscounted_rate2_optV {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A)
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun 1 V))
    {V₀ V_star : BoundedBorelMap S ℝ}
    (hfix : M.optBellmanVOp 1 V_star (hT_sup V_star) = V_star)
    (hinit : ∀ s, V₀ s ≤ M.optBellmanVFun 1 V₀ s) (k : ℕ) :
    let T := fun V ↦ M.optBellmanVOp 1 V (hT_sup V)
    ‖T (ancVI T 1 V₀ k) - ancVI T 1 V₀ k‖ ≤ (2 / ((k : ℝ) + 1)) * ‖V₀ - V_star‖ := by
  intro T
  have hT_mono : ∀ u v, (∀ s, u s ≤ v s) → ∀ s, T u s ≤ T v s := fun u v huv s ↦ by
    simp only [T, M.optBellmanVOp_apply]
    exact M.optBellmanVFun_mono zero_le_one huv s
  have hinit' : ∀ s, V₀ s ≤ T V₀ s := fun s ↦ by
    simpa only [T, M.optBellmanVOp_apply] using hinit s
  have hchain := ancVI_monotone_chain_up (fun (f : BoundedBorelMap S ℝ) s ↦ f s)
    BoundedBorelMap.add_apply (fun c f s ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T hT_mono 1 hinit'
  have hnn : ∀ s, (0 : BoundedBorelMap S ℝ) s ≤ (T (ancVI T 1 V₀ k) - ancVI T 1 V₀ k) s :=
    fun s ↦ by rw [BoundedBorelMap.zero_apply, BoundedBorelMap.sub_apply]; linarith [hchain.2.2 k s]
  obtain ⟨P, hPnorm, _, hup⟩ := lem_Anc_VIC_1_1_V M zero_lt_one le_rfl hT_sup V₀ V_star hfix k
  have h0 := norm_le_max_of_le_of_le hnn hup
  rw [norm_zero, max_eq_right (norm_nonneg _)] at h0
  exact h0.trans (norm_ancVIC_undiscounted_full_le P hPnorm (V₀ - V_star) k)

/-- Undiscounted $2/(k+1)$ Bellman error bound for the $Q$-space Bellman optimality operator
when $Q_0 \le T^\star Q_0$ relative to any fixed point (`AnchoredVI.tex:1408, 1422`). -/
theorem undiscounted_rate2_optQ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A)
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    {Q₀ Q_star : BoundedBorelMap (S × A) ℝ}
    (hfix : M.optBellmanQOp 1 Q_star (hQ_sup Q_star) = Q_star)
    (hinit : ∀ sa, Q₀ sa ≤ M.optBellmanQFun 1 Q₀ sa) (k : ℕ) :
    let T := fun Q ↦ M.optBellmanQOp 1 Q (hQ_sup Q)
    ‖T (ancVI T 1 Q₀ k) - ancVI T 1 Q₀ k‖ ≤ (2 / ((k : ℝ) + 1)) * ‖Q₀ - Q_star‖ := by
  intro T
  have hT_mono : ∀ u v, (∀ sa, u sa ≤ v sa) → ∀ sa, T u sa ≤ T v sa := fun u v huv sa ↦ by
    simp only [T, M.optBellmanQOp_eq_fun]
    exact M.optBellmanQFun_mono zero_le_one (hQ_sup u) (hQ_sup v) huv sa
  have hinit' : ∀ sa, Q₀ sa ≤ T Q₀ sa := fun sa ↦ by
    simpa only [T, M.optBellmanQOp_eq_fun] using hinit sa
  have hchain := ancVI_monotone_chain_up (fun (f : BoundedBorelMap (S × A) ℝ) sa ↦ f sa)
    BoundedBorelMap.add_apply (fun c f sa ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T hT_mono 1 hinit'
  have hnn : ∀ sa,
      (0 : BoundedBorelMap (S × A) ℝ) sa ≤ (T (ancVI T 1 Q₀ k) - ancVI T 1 Q₀ k) sa :=
    fun sa ↦ by
      rw [BoundedBorelMap.zero_apply, BoundedBorelMap.sub_apply]
      linarith [hchain.2.2 k sa]
  obtain ⟨P, hPnorm, _, hup⟩ := lem_Anc_VIC_1_1_Q M zero_lt_one le_rfl hQ_sup Q₀ Q_star hfix k
  have h0 := norm_le_max_of_le_of_le hnn hup
  rw [norm_zero, max_eq_right (norm_nonneg _)] at h0
  exact h0.trans (norm_ancVIC_undiscounted_full_le P hPnorm (Q₀ - Q_star) k)

/-- Undiscounted $1/(k+1)$ Bellman error bound for the $V$-space Bellman optimality operator
when $V_0 \le T^\star V_0$ and $V_0 \le V^\star$ (`AnchoredVI.tex:1414, 1449`). -/
theorem undiscounted_rate1_optV {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A)
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun 1 V))
    {V₀ V_star : BoundedBorelMap S ℝ}
    (hfix : M.optBellmanVOp 1 V_star (hT_sup V_star) = V_star)
    (hinit : ∀ s, V₀ s ≤ M.optBellmanVFun 1 V₀ s)
    (hle : ∀ s, V₀ s ≤ V_star s) (k : ℕ) :
    let T := fun V ↦ M.optBellmanVOp 1 V (hT_sup V)
    ‖T (ancVI T 1 V₀ k) - ancVI T 1 V₀ k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖V₀ - V_star‖ := by
  intro T
  have hT_mono : ∀ u v, (∀ s, u s ≤ v s) → ∀ s, T u s ≤ T v s := fun u v huv s ↦ by
    simp only [T, M.optBellmanVOp_apply]
    exact M.optBellmanVFun_mono zero_le_one huv s
  have hinit' : ∀ s, V₀ s ≤ T V₀ s := fun s ↦ by
    simpa only [T, M.optBellmanVOp_apply] using hinit s
  have hchain := ancVI_monotone_chain_up (fun (f : BoundedBorelMap S ℝ) s ↦ f s)
    BoundedBorelMap.add_apply (fun c f s ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T hT_mono 1 hinit'
  have hnn : ∀ s, (0 : BoundedBorelMap S ℝ) s ≤ (T (ancVI T 1 V₀ k) - ancVI T 1 V₀ k) s :=
    fun s ↦ by rw [BoundedBorelMap.zero_apply, BoundedBorelMap.sub_apply]; linarith [hchain.2.2 k s]
  have hTV0_le : ∀ s, M.optBellmanVFun 1 V₀ s ≤ V_star s := fun s ↦ by
    have hmono := M.optBellmanVFun_mono zero_le_one hle s
    have hf := DFunLike.congr_fun hfix s
    rw [M.optBellmanVOp_apply] at hf
    exact hmono.trans_eq hf
  obtain ⟨P, _, _, hup⟩ := lem_Anc_VIC_2_1_V M zero_lt_one le_rfl hT_sup V₀ V_star hfix hTV0_le k
  have h0 := norm_le_max_of_le_of_le hnn hup
  rw [norm_zero, max_eq_right (norm_nonneg _)] at h0
  exact h0.trans (norm_ancVIC_undiscounted_prefix_le P (V₀ - V_star) k)

/-- Undiscounted $1/(k+1)$ Bellman error bound for the $Q$-space Bellman optimality operator
when $Q_0 \le T^\star Q_0$ and $Q_0 \le Q^\star$ (`AnchoredVI.tex:1414, 1449`). -/
theorem undiscounted_rate1_optQ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A)
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    {Q₀ Q_star : BoundedBorelMap (S × A) ℝ}
    (hfix : M.optBellmanQOp 1 Q_star (hQ_sup Q_star) = Q_star)
    (hinit : ∀ sa, Q₀ sa ≤ M.optBellmanQFun 1 Q₀ sa)
    (hle : ∀ sa, Q₀ sa ≤ Q_star sa) (k : ℕ) :
    let T := fun Q ↦ M.optBellmanQOp 1 Q (hQ_sup Q)
    ‖T (ancVI T 1 Q₀ k) - ancVI T 1 Q₀ k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖Q₀ - Q_star‖ := by
  intro T
  have hT_mono : ∀ u v, (∀ sa, u sa ≤ v sa) → ∀ sa, T u sa ≤ T v sa := fun u v huv sa ↦ by
    simp only [T, M.optBellmanQOp_eq_fun]
    exact M.optBellmanQFun_mono zero_le_one (hQ_sup u) (hQ_sup v) huv sa
  have hinit' : ∀ sa, Q₀ sa ≤ T Q₀ sa := fun sa ↦ by
    simpa only [T, M.optBellmanQOp_eq_fun] using hinit sa
  have hchain := ancVI_monotone_chain_up (fun (f : BoundedBorelMap (S × A) ℝ) sa ↦ f sa)
    BoundedBorelMap.add_apply (fun c f sa ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T hT_mono 1 hinit'
  have hnn : ∀ sa,
      (0 : BoundedBorelMap (S × A) ℝ) sa ≤ (T (ancVI T 1 Q₀ k) - ancVI T 1 Q₀ k) sa :=
    fun sa ↦ by
      rw [BoundedBorelMap.zero_apply, BoundedBorelMap.sub_apply]
      linarith [hchain.2.2 k sa]
  have hTQ0_le : ∀ sa, M.optBellmanQFun 1 Q₀ sa ≤ Q_star sa := fun sa ↦ by
    have hmono := M.optBellmanQFun_mono zero_le_one (hQ_sup Q₀) (hQ_sup Q_star) hle sa
    have hf := DFunLike.congr_fun hfix sa
    rw [M.optBellmanQOp_eq_fun] at hf
    exact hmono.trans_eq hf
  obtain ⟨P, _, _, hup⟩ := lem_Anc_VIC_2_1_Q M zero_lt_one le_rfl hQ_sup Q₀ Q_star hfix hTQ0_le k
  have h0 := norm_le_max_of_le_of_le hnn hup
  rw [norm_zero, max_eq_right (norm_nonneg _)] at h0
  exact h0.trans (norm_ancVIC_undiscounted_prefix_le P (Q₀ - Q_star) k)

/-! ### Section 2: Monotone Supremum Interchange and Nonnegative-Reward Initialization -/

/-- Monotone supremum limit interchange for bounded-above pointwise convergent families
(`AnchoredVI.tex:1432–1437`). -/
theorem tendsto_iSup_of_monotone_bdd {X : Type*} [Nonempty X]
    {W : ℕ → X → ℝ} {Wlim : X → ℝ}
    (hmono : ∀ k x, W k x ≤ W (k + 1) x)
    (hlim : ∀ x, Tendsto (fun k ↦ W k x) atTop (𝓝 (Wlim x)))
    (hbdd : BddAbove (Set.range Wlim)) :
    Tendsto (fun k ↦ ⨆ x, W k x) atTop (𝓝 (⨆ x, Wlim x)) :=
  BoundedBorelMap.tendsto_iSup_of_monotone hmono hlim hbdd

/-- Monotone supremum limit interchange for bounded Borel maps (`AnchoredVI.tex:1432–1437`). -/
theorem tendsto_iSup_bb_of_monotone {X : Type*} [MeasurableSpace X] [Nonempty X]
    {W : ℕ → BoundedBorelMap X ℝ} {Wlim : BoundedBorelMap X ℝ}
    (hmono : ∀ k x, W k x ≤ W (k + 1) x)
    (hlim : ∀ x, Tendsto (fun k ↦ W k x) atTop (𝓝 (Wlim x))) :
    Tendsto (fun k ↦ ⨆ x, W k x) atTop (𝓝 (⨆ x, Wlim x)) :=
  BoundedBorelMap.tendsto_iSup_of_monotone hmono hlim
    ⟨‖Wlim‖, fun _ ⟨x, hx⟩ ↦ hx ▸ (le_abs_self (Wlim x)).trans
      (by simpa only [Real.norm_eq_abs] using Wlim.norm_coe_le_norm x)⟩

/-- Nonnegative-reward initialization remark (`AnchoredVI.tex:496`) for `policyVBellmanOp`:
if `0 ≤ M.reward`, then `0 ≤ T^π 0`. -/
theorem nonneg_reward_init_le_policyV {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    (hrew : ∀ sa, 0 ≤ M.reward sa) (s : S) :
    (0 : BoundedBorelMap S ℝ) s ≤ M.policyVBellmanOp 1 π 0 s := by
  rw [BoundedBorelMap.zero_apply, M.policyVBellmanOp_apply]
  refine integral_nonneg fun a ↦ ?_
  simp only [BoundedBorelMap.zero_apply, integral_zero, mul_zero, add_zero]
  exact hrew (s, a)

/-- Nonnegative-reward initialization remark (`AnchoredVI.tex:496`) for `policyQBellmanOp`:
if `0 ≤ M.reward`, then `0 ≤ T^π 0`. -/
theorem nonneg_reward_init_le_policyQ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    (hrew : ∀ sa, 0 ≤ M.reward sa) (sa : S × A) :
    (0 : BoundedBorelMap (S × A) ℝ) sa ≤ M.policyQBellmanOp 1 π 0 sa := by
  rw [BoundedBorelMap.zero_apply, M.policyQBellmanOp_apply]
  simp only [BoundedBorelMap.zero_apply, integral_zero, mul_zero, add_zero]
  exact hrew sa

/-- Nonnegative-reward initialization remark (`AnchoredVI.tex:496`) for `optBellmanVFun`:
if `0 ≤ M.reward`, then `0 ≤ T* 0`. -/
theorem nonneg_reward_init_le_optV {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : MeasurableMDP S A) (hrew : ∀ sa, 0 ≤ M.reward sa) (s : S) :
    (0 : BoundedBorelMap S ℝ) s ≤ M.optBellmanVFun 1 0 s := by
  rw [BoundedBorelMap.zero_apply, M.optBellmanVFun_def]
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hbdd : BddAbove (Set.range fun a : A ↦ M.optActionVal 1 0 (s, a)) :=
    ⟨‖M.reward‖, fun _ ⟨a, ha⟩ ↦ by
      dsimp only at ha
      rw [← ha, M.optActionVal_apply]
      simp only [BoundedBorelMap.zero_apply, integral_zero, mul_zero, add_zero]
      exact (le_abs_self (M.reward (s, a))).trans
        (by simpa only [Real.norm_eq_abs] using M.reward.norm_coe_le_norm (s, a))⟩
  refine (hrew (s, a₀)).trans ?_
  have ha₀ : M.reward (s, a₀) = M.optActionVal 1 0 (s, a₀) := by
    simp [M.optActionVal_apply]
  rw [ha₀]
  exact le_ciSup hbdd a₀

/-- Nonnegative-reward initialization remark (`AnchoredVI.tex:496`) for `optBellmanQFun`:
if `0 ≤ M.reward`, then `0 ≤ T* 0`. -/
theorem nonneg_reward_init_le_optQ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : MeasurableMDP S A) (hrew : ∀ sa, 0 ≤ M.reward sa) (sa : S × A) :
    (0 : BoundedBorelMap (S × A) ℝ) sa ≤ M.optBellmanQFun 1 0 sa := by
  rw [BoundedBorelMap.zero_apply, M.optBellmanQFun_def]
  simp only [BoundedBorelMap.zero_apply, ciSup_const, integral_zero, mul_zero, add_zero]
  exact hrew sa

/-- Nonnegative-reward initialization remark (`AnchoredVI.tex:496`) for finite `PMF`
`policyBellmanOp`: if `0 ≤ r`, then `0 ≤ T^d 0`. -/
theorem nonneg_reward_init_le_finite_policyV {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (r : S → A → ℝ) (d : S → A) (hrew : ∀ s a, 0 ≤ r s a) (s : S) :
    (0 : S → ℝ) s ≤ policyBellmanOp P r 1 d 0 s := by
  simpa [policyBellmanOp_apply] using hrew s (d s)

/-- Nonnegative-reward initialization remark (`AnchoredVI.tex:496`) for finite `PMF`
`randPolicyBellmanOp`: if `0 ≤ r`, then `0 ≤ T^π 0`. -/
theorem nonneg_reward_init_le_finite_randPolicyV {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) (hrew : ∀ s a, 0 ≤ r s a) (s : S) :
    (0 : S → ℝ) s ≤ randPolicyBellmanOp P r 1 π 0 s := by
  rw [Pi.zero_apply, randPolicyBellmanOp_apply]
  exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg ENNReal.toReal_nonneg (by simpa using hrew s a)

/-- Nonnegative-reward initialization remark (`AnchoredVI.tex:496`) for finite `PMF`
`policyQBellmanOp`: if `0 ≤ r`, then `0 ≤ T^d 0`. -/
theorem nonneg_reward_init_le_finite_policyQ {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (r : S → A → ℝ) (d : S → A) (hrew : ∀ s a, 0 ≤ r s a) (sa : S × A) :
    (0 : S × A → ℝ) sa ≤ policyQBellmanOp P r 1 d 0 sa := by
  rw [Pi.zero_apply, policyQBellmanOp_apply, bellmanActionVal_def]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  exact hrew sa.1 sa.2

/-- Nonnegative-reward initialization remark (`AnchoredVI.tex:496`) for finite `PMF`
`randPolicyQBellmanOp`: if `0 ≤ r`, then `0 ≤ T^π 0`. -/
theorem nonneg_reward_init_le_finite_randPolicyQ {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) (hrew : ∀ s a, 0 ≤ r s a) (sa : S × A) :
    (0 : S × A → ℝ) sa ≤ randPolicyQBellmanOp P r 1 π 0 sa := by
  rw [Pi.zero_apply, randPolicyQBellmanOp_apply, bellmanActionVal_def]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  exact hrew sa.1 sa.2

/-- Nonnegative-reward initialization remark (`AnchoredVI.tex:496`) for finite `PMF`
`optBellmanOp`: if `0 ≤ r`, then `0 ≤ T* 0`. -/
theorem nonneg_reward_init_le_finite_optV {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (hrew : ∀ s a, 0 ≤ r s a) (s : S) :
    (0 : S → ℝ) s ≤ optBellmanOp P r 1 0 s := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  rw [Pi.zero_apply]
  have ha₀ : bellmanActionVal P r 1 0 s a₀ = r s a₀ := bellmanActionVal_zero_val P r 1 s a₀
  exact (hrew s a₀).trans (ha₀ ▸ bellmanActionVal_le_optBellmanOp P r 1 0 s a₀)

/-- Nonnegative-reward initialization remark (`AnchoredVI.tex:496`) for finite `PMF`
`optQBellmanOp`: if `0 ≤ r`, then `0 ≤ T* 0`. -/
theorem nonneg_reward_init_le_finite_optQ {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (hrew : ∀ s a, 0 ≤ r s a) (sa : S × A) :
    (0 : S × A → ℝ) sa ≤ optQBellmanOp P r 1 0 sa := by
  rw [Pi.zero_apply, optQBellmanOp_apply, bellmanActionVal_def]
  simp only [Pi.zero_apply, Finset.sup'_const, mul_zero, Finset.sum_const_zero, add_zero]
  exact hrew sa.1 sa.2

/-! ### Section 3: General Measurable MDPs (`thm::nonexp_infinite`) -/

private lemma integral_kernel_id_prod {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (π : Kernel S A) [IsMarkovKernel π] (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    ∫ p, f p ∂((Kernel.id ×ₖ π) s) = ∫ a, f (s, a) ∂(π s) := by
  rw [Kernel.prod_apply, MeasureTheory.integral_prod _ (f.integrable _), Kernel.id_apply,
    MeasureTheory.integral_dirac' _ _]
  exact f.measurable.stronglyMeasurable.integral_prod_right'

private lemma fixedPoint_of_tendsto_pointwise {X : Type*} [MeasurableSpace X]
    (T : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ)
    (U : ℕ → BoundedBorelMap X ℝ) (U_inf : BoundedBorelMap X ℝ)
    (hlimU : ∀ x, Tendsto (fun k ↦ U k x) atTop (𝓝 (U_inf x)))
    (hlimTU : ∀ x, Tendsto (fun k ↦ T (U k) x) atTop (𝓝 (T U_inf x)))
    {C : ℝ} (hres : ∀ k, ‖T (U k) - U k‖ ≤ (2 / ((k : ℝ) + 1)) * C) :
    T U_inf = U_inf := by
  ext x
  have hdiff_lim : Tendsto (fun k ↦ T (U k) x - U k x) atTop (𝓝 (T U_inf x - U_inf x)) :=
    (hlimTU x).sub (hlimU x)
  have hrate : Tendsto (fun k : ℕ ↦ (2 / ((k : ℝ) + 1)) * C) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [mul_comm, div_eq_mul_inv] using (hinv.const_mul 2).mul_const C
  have hbound : ∀ k, ‖T (U k) x - U k x‖ ≤ (2 / ((k : ℝ) + 1)) * C := fun k ↦ by
    have hcoe := (T (U k) - U k).norm_coe_le_norm x
    rw [BoundedBorelMap.sub_apply] at hcoe
    exact hcoe.trans (hres k)
  have hzero : Tendsto (fun k ↦ T (U k) x - U k x) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrate)
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hzero)

private lemma bdd_of_boundedness_Anc_VI {X : Type*} [MeasurableSpace X]
    (T : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ)
    (hLip : ∀ f g, ‖T f - T g‖ ≤ ‖f - g‖)
    (U₀ : BoundedBorelMap X ℝ) {U_star₀ : BoundedBorelMap X ℝ} (hfix₀ : T U_star₀ = U_star₀) :
    ∃ B : ℝ, ∀ k x, |ancVI T 1 U₀ k x| ≤ B := by
  refine ⟨‖U₀ - U_star₀‖ + ‖U_star₀‖, fun k x ↦ ?_⟩
  have hk := lem_boundedness_Anc_VI T hLip (U₀ := U₀) hfix₀ k
  have hnorm : ‖ancVI T 1 U₀ k‖ ≤ ‖U₀ - U_star₀‖ + ‖U_star₀‖ := by
    calc ‖ancVI T 1 U₀ k‖
        = ‖(ancVI T 1 U₀ k - U_star₀) + U_star₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖ancVI T 1 U₀ k - U_star₀‖ + ‖U_star₀‖ := norm_add_le _ _
      _ ≤ ‖U₀ - U_star₀‖ + ‖U_star₀‖ := add_le_add hk le_rfl
  have hx : |ancVI T 1 U₀ k x| ≤ ‖ancVI T 1 U₀ k‖ := by
    simpa only [Real.norm_eq_abs] using (ancVI T 1 U₀ k).norm_coe_le_norm x
  exact hx.trans hnorm

private lemma thm_nonexp_infinite_core {X : Type*} [MeasurableSpace X]
    (T : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ)
    (hT_mono : ∀ u v, (∀ x, u x ≤ v x) → ∀ x, T u x ≤ T v x)
    (hLip : ∀ f g, ‖T f - T g‖ ≤ ‖f - g‖)
    (U₀ : BoundedBorelMap X ℝ)
    (hfix_exists : ∃ U_star, T U_star = U_star)
    (hinit : ∀ x, U₀ x ≤ T U₀ x)
    (hrate2 : ∀ k U_star, T U_star = U_star →
      ‖T (ancVI T 1 U₀ k) - ancVI T 1 U₀ k‖ ≤ (2 / ((k : ℝ) + 1)) * ‖U₀ - U_star‖)
    (hlimT : ∀ (U : ℕ → BoundedBorelMap X ℝ) (U_inf : BoundedBorelMap X ℝ),
      (∀ k x, U k x ≤ U (k + 1) x) →
      (∀ x, Tendsto (fun k ↦ U k x) atTop (𝓝 (U_inf x))) →
      ∀ x, Tendsto (fun k ↦ T (U k) x) atTop (𝓝 (T U_inf x))) :
    let U := ancVI T 1 U₀
    ∃ U_inf : BoundedBorelMap X ℝ,
      T U_inf = U_inf ∧
      (∀ x, U₀ x ≤ U_inf x) ∧
      (∀ k x, U k x ≤ U (k + 1) x) ∧
      (∀ x, Tendsto (fun k ↦ U k x) atTop (𝓝 (U_inf x))) := by
  intro U
  have hchain := ancVI_monotone_chain_up (fun (f : BoundedBorelMap X ℝ) x ↦ f x)
    BoundedBorelMap.add_apply (fun c f x ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T hT_mono 1 hinit
  have hmono : ∀ k x, U k x ≤ U (k + 1) x := fun k x ↦
    (hchain.1 (k + 1) (Nat.le_add_left 1 k) x).1
  obtain ⟨U_star₀, hfix₀⟩ := hfix_exists
  have hbdd := bdd_of_boundedness_Anc_VI T hLip U₀ hfix₀
  let U_inf : BoundedBorelMap X ℝ := BoundedBorelMap.iSupSeq U hmono hbdd
  have hlimU : ∀ x, Tendsto (fun k ↦ U k x) atTop (𝓝 (U_inf x)) :=
    BoundedBorelMap.tendsto_iSupSeq U hmono hbdd
  have hU0_le_inf : ∀ x, U₀ x ≤ U_inf x := fun x ↦ by
    simpa only [U, ancVI_zero] using BoundedBorelMap.le_iSupSeq U hmono hbdd 0 x
  have hlimTU : ∀ x, Tendsto (fun k ↦ T (U k) x) atTop (𝓝 (T U_inf x)) :=
    hlimT U U_inf hmono hlimU
  have hfix_inf : T U_inf = U_inf :=
    fixedPoint_of_tendsto_pointwise T U U_inf hlimU hlimTU (fun k ↦ hrate2 k U_star₀ hfix₀)
  exact ⟨U_inf, hfix_inf, hU0_le_inf, hmono, hlimU⟩

/-- Undiscounted convergence (`thm::nonexp_infinite`, `AnchoredVI.tex:507–517, 1419–1451`) for
the $V$-space policy Bellman consistency operator `M.policyVBellmanOp 1 π` on a general measurable
MDP. Assumes a fixed point exists and `V₀ ≤ T^π V₀`, without assuming `V₀ ≤ V_star`. -/
theorem thm_nonexp_infinite_policyV {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {V₀ : BoundedBorelMap S ℝ}
    (hfix_exists : ∃ V_star, M.policyVBellmanOp 1 π V_star = V_star)
    (hinit : ∀ s, V₀ s ≤ M.policyVBellmanOp 1 π V₀ s) :
    let T := M.policyVBellmanOp 1 π; let V := ancVI T 1 V₀
    (∀ k V_star, T V_star = V_star → (∀ s, V₀ s ≤ V_star s) →
      ‖T (V k) - V k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖V₀ - V_star‖) ∧
    ∃ V_inf : BoundedBorelMap S ℝ, T V_inf = V_inf ∧ (∀ s, V₀ s ≤ V_inf s) ∧
      (∀ k s, V k s ≤ V (k + 1) s) ∧ (∀ s, Tendsto (fun k ↦ V k s) atTop (𝓝 (V_inf s))) := by
  intro T V
  refine ⟨fun k _ hfix hle ↦ undiscounted_rate1_policyV M π hfix hinit hle k, ?_⟩
  refine thm_nonexp_infinite_core T (fun _ _ hf s ↦ M.policyVBellmanOp_mono zero_le_one π hf s)
    (fun f g ↦ (M.norm_policyVBellmanOp_sub_le 1 π f g).trans_eq (by simp))
    V₀ hfix_exists hinit (fun k _ hfix ↦ undiscounted_rate2_policyV M π hfix k)
    fun U U_inf hmono hlim s ↦ ?_
  have : IsMarkovKernel M.transition := M.transition_markov
  let W : ℕ → BoundedBorelMap (S × A) ℝ := fun k ↦ BoundedBorelMap.kernelCLM M.transition (U k)
  let W_inf : BoundedBorelMap (S × A) ℝ := BoundedBorelMap.kernelCLM M.transition U_inf
  have htrans_lim := BoundedBorelMap.tendsto_kernelCLM_of_monotone (Kernel.id ×ₖ π) W W_inf
    (fun k p ↦ BoundedBorelMap.kernelCLM_mono M.transition (hmono k) p)
    (fun p ↦ BoundedBorelMap.tendsto_kernelCLM_of_monotone M.transition U U_inf hmono hlim p) s
  have h_eq : ∀ f : BoundedBorelMap S ℝ,
      T f s = M.policyReward π s +
        BoundedBorelMap.kernelCLM (Kernel.id ×ₖ π) (BoundedBorelMap.kernelCLM M.transition f) s :=
    fun f ↦ by
      rw [show T f s = M.policyVBellmanOp 1 π f s from rfl,
        M.policyVBellmanOp_def, BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply,
        smul_eq_mul, one_mul, M.policyVTransition_apply, BoundedBorelMap.kernelCLM_apply,
        integral_kernel_id_prod]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
      dsimp only
      rw [BoundedBorelMap.kernelCLM_apply]
  simp_rw [h_eq]
  exact htrans_lim.const_add (M.policyReward π s)

/-- Undiscounted convergence (`thm::nonexp_infinite`, `AnchoredVI.tex:507–517, 1419–1451`) for
the $Q$-space policy Bellman consistency operator `M.policyQBellmanOp 1 π` on a general measurable
MDP. Assumes a fixed point exists and `Q₀ ≤ T^π Q₀`, without assuming `Q₀ ≤ Q_star`. -/
theorem thm_nonexp_infinite_policyQ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {Q₀ : BoundedBorelMap (S × A) ℝ}
    (hfix_exists : ∃ Q_star, M.policyQBellmanOp 1 π Q_star = Q_star)
    (hinit : ∀ sa, Q₀ sa ≤ M.policyQBellmanOp 1 π Q₀ sa) :
    let T := M.policyQBellmanOp 1 π; let Q := ancVI T 1 Q₀
    (∀ k Q_star, T Q_star = Q_star → (∀ sa, Q₀ sa ≤ Q_star sa) →
      ‖T (Q k) - Q k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖Q₀ - Q_star‖) ∧
    ∃ Q_inf : BoundedBorelMap (S × A) ℝ, T Q_inf = Q_inf ∧ (∀ sa, Q₀ sa ≤ Q_inf sa) ∧
      (∀ k sa, Q k sa ≤ Q (k + 1) sa) ∧ (∀ sa, Tendsto (fun k ↦ Q k sa) atTop (𝓝 (Q_inf sa))) := by
  intro T Q
  refine ⟨fun k _ hfix hle ↦ undiscounted_rate1_policyQ M π hfix hinit hle k, ?_⟩
  refine thm_nonexp_infinite_core T (fun _ _ hf sa ↦ M.policyQBellmanOp_mono zero_le_one π hf sa)
    (fun f g ↦ (M.norm_policyQBellmanOp_sub_le 1 π f g).trans_eq (by simp))
    Q₀ hfix_exists hinit (fun k _ hfix ↦ undiscounted_rate2_policyQ M π hfix k)
    fun U U_inf hmono hlim sa ↦ ?_
  have : IsMarkovKernel M.transition := M.transition_markov
  let W : ℕ → BoundedBorelMap S ℝ := fun k ↦ BoundedBorelMap.kernelCLM (Kernel.id ×ₖ π) (U k)
  let W_inf : BoundedBorelMap S ℝ := BoundedBorelMap.kernelCLM (Kernel.id ×ₖ π) U_inf
  have htrans_lim := BoundedBorelMap.tendsto_kernelCLM_of_monotone M.transition W W_inf
    (fun k s' ↦ BoundedBorelMap.kernelCLM_mono (Kernel.id ×ₖ π) (hmono k) s')
    (fun s' ↦ BoundedBorelMap.tendsto_kernelCLM_of_monotone (Kernel.id ×ₖ π) U U_inf hmono hlim s')
    sa
  have h_eq : ∀ f : BoundedBorelMap (S × A) ℝ,
      T f sa = M.reward sa +
        BoundedBorelMap.kernelCLM M.transition (BoundedBorelMap.kernelCLM (Kernel.id ×ₖ π) f) sa :=
    fun f ↦ by
      rw [show T f sa = M.policyQBellmanOp 1 π f (sa.1, sa.2) from rfl,
        M.policyQBellmanOp_apply, one_mul, BoundedBorelMap.kernelCLM_apply]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun s' ↦ ?_)
      rw [BoundedBorelMap.kernelCLM_apply, integral_kernel_id_prod]
  simp_rw [h_eq]
  exact htrans_lim.const_add (M.reward sa)

/-- Undiscounted convergence (`thm::nonexp_infinite`, `AnchoredVI.tex:507–517, 1419–1451`) for
the $V$-space Bellman optimality operator `M.optBellmanVOp 1` on a general measurable MDP. Assumes
a fixed point exists and `V₀ ≤ T* V₀`, without assuming `V₀ ≤ V_star`. -/
theorem thm_nonexp_infinite_optV {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A)
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun 1 V))
    {V₀ : BoundedBorelMap S ℝ}
    (hfix_exists : ∃ V_star, M.optBellmanVOp 1 V_star (hT_sup V_star) = V_star)
    (hinit : ∀ s, V₀ s ≤ M.optBellmanVFun 1 V₀ s) :
    let T := fun V ↦ M.optBellmanVOp 1 V (hT_sup V); let V := ancVI T 1 V₀
    (∀ k V_star, T V_star = V_star → (∀ s, V₀ s ≤ V_star s) →
      ‖T (V k) - V k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖V₀ - V_star‖) ∧
    ∃ V_inf : BoundedBorelMap S ℝ, T V_inf = V_inf ∧ (∀ s, V₀ s ≤ V_inf s) ∧
      (∀ k s, V k s ≤ V (k + 1) s) ∧ (∀ s, Tendsto (fun k ↦ V k s) atTop (𝓝 (V_inf s))) := by
  intro T V
  refine ⟨fun k _ hfix hle ↦ undiscounted_rate1_optV M hT_sup hfix hinit hle k, ?_⟩
  have hT_mono : ∀ u v, (∀ s, u s ≤ v s) → ∀ s, T u s ≤ T v s := fun u v huv s ↦ by
    simp only [T, M.optBellmanVOp_apply]
    exact M.optBellmanVFun_mono zero_le_one huv s
  have hLip : ∀ f g, ‖T f - T g‖ ≤ ‖f - g‖ := fun f g ↦
    (BoundedBorelMap.norm_le (norm_nonneg _)).2 fun s ↦ by
      rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, M.optBellmanVOp_apply, M.optBellmanVOp_apply]
      exact (M.abs_optBellmanVFun_sub_le 1 f g s).trans_eq (by simp)
  have hinit' : ∀ s, V₀ s ≤ T V₀ s := fun s ↦ by
    simpa only [T, M.optBellmanVOp_apply] using hinit s
  refine thm_nonexp_infinite_core T hT_mono hLip V₀ hfix_exists hinit'
    (fun k _ hfix ↦ undiscounted_rate2_optV M hT_sup hfix hinit k)
    fun U U_inf hmono hlim s ↦ ?_
  have : IsMarkovKernel M.transition := M.transition_markov
  let W : ℕ → A → ℝ := fun k a ↦ M.optActionVal 1 (U k) (s, a)
  let Wlim : A → ℝ := fun a ↦ M.optActionVal 1 U_inf (s, a)
  have hW_mono : ∀ k a, W k a ≤ W (k + 1) a := fun k a ↦
    M.optActionVal_mono zero_le_one (hmono k) (s, a)
  have hW_lim : ∀ a, Tendsto (fun k ↦ W k a) atTop (𝓝 (Wlim a)) := fun a ↦ by
    have hker := BoundedBorelMap.tendsto_kernelCLM_of_monotone M.transition U U_inf hmono
      hlim (s, a)
    have heq : ∀ f : BoundedBorelMap S ℝ,
        M.optActionVal 1 f (s, a) =
          M.reward (s, a) + BoundedBorelMap.kernelCLM M.transition f (s, a) := fun f ↦ by
      rw [M.optActionVal_apply, one_mul, BoundedBorelMap.kernelCLM_apply]
    simp only [W, Wlim, heq]
    exact hker.const_add (M.reward (s, a))
  have hW_bdd : BddAbove (Set.range Wlim) :=
    ⟨‖M.reward‖ + |1| * ‖U_inf‖, fun _ ⟨a, ha⟩ ↦
      ha ▸ (le_abs_self _).trans (M.abs_optActionVal_le 1 U_inf (s, a))⟩
  simpa only [T, M.optBellmanVOp_apply, M.optBellmanVFun_def, W, Wlim] using
    tendsto_iSup_of_monotone_bdd hW_mono hW_lim hW_bdd

/-- Undiscounted convergence (`thm::nonexp_infinite`, `AnchoredVI.tex:507–517, 1419–1451`) for
the $Q$-space Bellman optimality operator `M.optBellmanQOp 1` on a general measurable MDP. Assumes
a fixed point exists and `Q₀ ≤ T* Q₀`, without assuming `Q₀ ≤ Q_star`. -/
theorem thm_nonexp_infinite_optQ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A)
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    {Q₀ : BoundedBorelMap (S × A) ℝ}
    (hfix_exists : ∃ Q_star, M.optBellmanQOp 1 Q_star (hQ_sup Q_star) = Q_star)
    (hinit : ∀ sa, Q₀ sa ≤ M.optBellmanQFun 1 Q₀ sa) :
    let T := fun Q ↦ M.optBellmanQOp 1 Q (hQ_sup Q); let Q := ancVI T 1 Q₀
    (∀ k Q_star, T Q_star = Q_star → (∀ sa, Q₀ sa ≤ Q_star sa) →
      ‖T (Q k) - Q k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖Q₀ - Q_star‖) ∧
    ∃ Q_inf : BoundedBorelMap (S × A) ℝ, T Q_inf = Q_inf ∧ (∀ sa, Q₀ sa ≤ Q_inf sa) ∧
      (∀ k sa, Q k sa ≤ Q (k + 1) sa) ∧ (∀ sa, Tendsto (fun k ↦ Q k sa) atTop (𝓝 (Q_inf sa))) := by
  intro T Q
  refine ⟨fun k _ hfix hle ↦ undiscounted_rate1_optQ M hQ_sup hfix hinit hle k, ?_⟩
  have hT_mono : ∀ u v, (∀ sa, u sa ≤ v sa) → ∀ sa, T u sa ≤ T v sa := fun u v huv sa ↦ by
    simp only [T, M.optBellmanQOp_eq_fun]
    exact M.optBellmanQFun_mono zero_le_one (hQ_sup u) (hQ_sup v) huv sa
  have hLip : ∀ f g, ‖T f - T g‖ ≤ ‖f - g‖ := fun f g ↦
    (BoundedBorelMap.norm_le (norm_nonneg _)).2 fun sa ↦ by
      rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, M.optBellmanQOp_eq_fun,
        M.optBellmanQOp_eq_fun]
      exact (M.abs_optBellmanQFun_sub_le 1 (hQ_sup f) (hQ_sup g) sa).trans_eq (by simp)
  have hinit' : ∀ sa, Q₀ sa ≤ T Q₀ sa := fun sa ↦ by
    simpa only [T, M.optBellmanQOp_eq_fun] using hinit sa
  refine thm_nonexp_infinite_core T hT_mono hLip Q₀ hfix_exists hinit'
    (fun k _ hfix ↦ undiscounted_rate2_optQ M hQ_sup hfix hinit k)
    fun U U_inf hmono hlim sa ↦ ?_
  have : IsMarkovKernel M.transition := M.transition_markov
  have abs_iSup_action_le_norm :
      ∀ (f : BoundedBorelMap (S × A) ℝ) (s' : S), |⨆ a' : A, f (s', a')| ≤ ‖f‖ := fun f s' ↦ by
    have hb : BddAbove (Set.range fun a' : A ↦ f (s', a')) :=
      ⟨‖f‖, fun _ ⟨a', ha'⟩ ↦ ha' ▸ (le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (s', a'))⟩
    obtain ⟨a₀⟩ := ‹Nonempty A›
    refine abs_le.2 ⟨?_, ciSup_le fun a' ↦ (le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (s', a'))⟩
    exact (neg_le_of_abs_le
      (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (s', a₀))).trans
      (le_ciSup hb a₀)
  let supQ : ℕ → BoundedBorelMap S ℝ := fun k ↦
    BoundedBorelMap.ofPointwiseBdd (fun s' ↦ ⨆ a' : A, U k (s', a')) (hQ_sup (U k))
      ⟨‖U k‖, abs_iSup_action_le_norm (U k)⟩
  let supQ_inf : BoundedBorelMap S ℝ :=
    BoundedBorelMap.ofPointwiseBdd (fun s' ↦ ⨆ a' : A, U_inf (s', a')) (hQ_sup U_inf)
      ⟨‖U_inf‖, abs_iSup_action_le_norm U_inf⟩
  have hsup_mono : ∀ k s', supQ k s' ≤ supQ (k + 1) s' := fun k s' ↦ by
    simp only [supQ, BoundedBorelMap.ofPointwiseBdd_apply]
    have hb : BddAbove (Set.range fun a' : A ↦ U (k + 1) (s', a')) :=
      ⟨‖U (k + 1)‖, fun _ ⟨a', ha'⟩ ↦ ha' ▸ (le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using (U (k + 1)).norm_coe_le_norm (s', a'))⟩
    exact ciSup_le fun a' ↦ (hmono k (s', a')).trans (le_ciSup hb a')
  have hsup_lim : ∀ s', Tendsto (fun k ↦ supQ k s') atTop (𝓝 (supQ_inf s')) := fun s' ↦ by
    simp only [supQ, supQ_inf, BoundedBorelMap.ofPointwiseBdd_apply]
    have hb : BddAbove (Set.range fun a' : A ↦ U_inf (s', a')) :=
      ⟨‖U_inf‖, fun _ ⟨a', ha'⟩ ↦ ha' ▸ (le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using U_inf.norm_coe_le_norm (s', a'))⟩
    exact tendsto_iSup_of_monotone_bdd (fun k a' ↦ hmono k (s', a'))
      (fun a' ↦ hlim (s', a')) hb
  have htrans_lim := BoundedBorelMap.tendsto_kernelCLM_of_monotone M.transition supQ supQ_inf
    hsup_mono hsup_lim sa
  have hk_eq : ∀ k, T (U k) sa =
      M.reward sa + BoundedBorelMap.kernelCLM M.transition (supQ k) sa := fun k ↦ by
    rw [show T (U k) sa = M.optBellmanQOp 1 (U k) (hQ_sup (U k)) sa from rfl,
      M.optBellmanQOp_apply, one_mul, BoundedBorelMap.kernelCLM_apply]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun s' ↦ by
      dsimp only [supQ]
      rw [BoundedBorelMap.ofPointwiseBdd_apply])
  have hinf_eq : T U_inf sa =
      M.reward sa + BoundedBorelMap.kernelCLM M.transition supQ_inf sa := by
    rw [show T U_inf sa = M.optBellmanQOp 1 U_inf (hQ_sup U_inf) sa from rfl,
      M.optBellmanQOp_apply, one_mul, BoundedBorelMap.kernelCLM_apply]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun s' ↦ by
      dsimp only [supQ_inf]
      rw [BoundedBorelMap.ofPointwiseBdd_apply])
  simp_rw [hk_eq, hinf_eq]
  exact htrans_lim.const_add (M.reward sa)

/-! ### Section 4: Finite State-Action Spaces (`thm::nonexp_finite`) and Finite `PMF` Bridges -/

private lemma tendsto_of_tendsto_pointwise_finite {X : Type*} [Finite X] [MeasurableSpace X]
    (U : ℕ → BoundedBorelMap X ℝ) (U_inf : BoundedBorelMap X ℝ)
    (hlim : ∀ x, Tendsto (fun k ↦ U k x) atTop (𝓝 (U_inf x))) :
    Tendsto U atTop (𝓝 U_inf) := by
  let : Fintype X := Fintype.ofFinite X
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hN : ∀ x : X, ∃ N : ℕ, ∀ k ≥ N, |U k x - U_inf x| ≤ ε / 2 := fun x ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim x) (ε / 2) (half_pos hε)
    exact ⟨N, fun k hk ↦ (Real.dist_eq _ _ ▸ (hN k hk).le)⟩
  choose N hN using hN
  refine ⟨Finset.univ.sup N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  refine ((BoundedBorelMap.norm_le (half_pos hε).le).2 fun x ↦ ?_).trans_lt (half_lt_self hε)
  rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs]
  exact hN x k ((Finset.le_sup (Finset.mem_univ x)).trans hk)

/-- Undiscounted norm convergence (`thm::nonexp_finite`, `AnchoredVI.tex:464–476, 1401–1416`)
for the $V$-space policy Bellman consistency operator `M.policyVBellmanOp 1 π` on a finite
measurable MDP. -/
theorem thm_nonexp_finite_policyV {S A : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {V₀ : BoundedBorelMap S ℝ}
    (hfix_exists : ∃ V_star, M.policyVBellmanOp 1 π V_star = V_star)
    (hinit : ∀ s, V₀ s ≤ M.policyVBellmanOp 1 π V₀ s) :
    let T := M.policyVBellmanOp 1 π; let V := ancVI T 1 V₀
    (∀ k V_star, T V_star = V_star → (∀ s, V₀ s ≤ V_star s) →
      ‖T (V k) - V k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖V₀ - V_star‖) ∧
    ∃ V_inf : BoundedBorelMap S ℝ, T V_inf = V_inf ∧ (∀ s, V₀ s ≤ V_inf s) ∧
      (∀ k s, V k s ≤ V (k + 1) s) ∧ Tendsto V atTop (𝓝 V_inf) := by
  intro T V
  obtain ⟨hr1, V_inf, hfix, hV0, hmono, hlim⟩ :=
    thm_nonexp_infinite_policyV M π hfix_exists hinit
  exact ⟨hr1, V_inf, hfix, hV0, hmono, tendsto_of_tendsto_pointwise_finite V V_inf hlim⟩

/-- Undiscounted norm convergence (`thm::nonexp_finite`, `AnchoredVI.tex:464–476, 1401–1416`)
for the $Q$-space policy Bellman consistency operator `M.policyQBellmanOp 1 π` on a finite
measurable MDP. -/
theorem thm_nonexp_finite_policyQ {S A : Type*} [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {Q₀ : BoundedBorelMap (S × A) ℝ}
    (hfix_exists : ∃ Q_star, M.policyQBellmanOp 1 π Q_star = Q_star)
    (hinit : ∀ sa, Q₀ sa ≤ M.policyQBellmanOp 1 π Q₀ sa) :
    let T := M.policyQBellmanOp 1 π; let Q := ancVI T 1 Q₀
    (∀ k Q_star, T Q_star = Q_star → (∀ sa, Q₀ sa ≤ Q_star sa) →
      ‖T (Q k) - Q k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖Q₀ - Q_star‖) ∧
    ∃ Q_inf : BoundedBorelMap (S × A) ℝ, T Q_inf = Q_inf ∧ (∀ sa, Q₀ sa ≤ Q_inf sa) ∧
      (∀ k sa, Q k sa ≤ Q (k + 1) sa) ∧ Tendsto Q atTop (𝓝 Q_inf) := by
  intro T Q
  obtain ⟨hr1, Q_inf, hfix, hQ0, hmono, hlim⟩ :=
    thm_nonexp_infinite_policyQ M π hfix_exists hinit
  exact ⟨hr1, Q_inf, hfix, hQ0, hmono, tendsto_of_tendsto_pointwise_finite Q Q_inf hlim⟩

/-- Undiscounted norm convergence (`thm::nonexp_finite`, `AnchoredVI.tex:464–476, 1401–1416`)
for the $V$-space Bellman optimality operator `M.optBellmanVOp 1` on a finite measurable MDP. -/
theorem thm_nonexp_finite_optV {S A : Type*} [Finite S] [Finite A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] (M : MeasurableMDP S A)
    {V₀ : BoundedBorelMap S ℝ}
    (hfix_exists : ∃ V_star,
      M.optBellmanVOp 1 V_star (M.measurable_optBellmanVFun_of_countable 1 V_star) = V_star)
    (hinit : ∀ s, V₀ s ≤ M.optBellmanVFun 1 V₀ s) :
    let T := fun V ↦ M.optBellmanVOp 1 V (M.measurable_optBellmanVFun_of_countable 1 V)
    let V := ancVI T 1 V₀
    (∀ k V_star, T V_star = V_star → (∀ s, V₀ s ≤ V_star s) →
      ‖T (V k) - V k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖V₀ - V_star‖) ∧
    ∃ V_inf : BoundedBorelMap S ℝ, T V_inf = V_inf ∧ (∀ s, V₀ s ≤ V_inf s) ∧
      (∀ k s, V k s ≤ V (k + 1) s) ∧ Tendsto V atTop (𝓝 V_inf) := by
  intro T V
  obtain ⟨hr1, V_inf, hfix, hV0, hmono, hlim⟩ :=
    thm_nonexp_infinite_optV M (M.measurable_optBellmanVFun_of_countable 1) hfix_exists hinit
  exact ⟨hr1, V_inf, hfix, hV0, hmono, tendsto_of_tendsto_pointwise_finite V V_inf hlim⟩

/-- Undiscounted norm convergence (`thm::nonexp_finite`, `AnchoredVI.tex:464–476, 1401–1416`)
for the $Q$-space Bellman optimality operator `M.optBellmanQOp 1` on a finite measurable MDP. -/
theorem thm_nonexp_finite_optQ {S A : Type*} [Finite S] [Finite A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] (M : MeasurableMDP S A)
    {Q₀ : BoundedBorelMap (S × A) ℝ}
    (hfix_exists : ∃ Q_star,
      M.optBellmanQOp 1 Q_star (MeasurableMDP.measurable_iSup_action_of_countable Q_star) =
        Q_star)
    (hinit : ∀ sa, Q₀ sa ≤ M.optBellmanQFun 1 Q₀ sa) :
    let T := fun Q ↦ M.optBellmanQOp 1 Q (MeasurableMDP.measurable_iSup_action_of_countable Q)
    let Q := ancVI T 1 Q₀
    (∀ k Q_star, T Q_star = Q_star → (∀ sa, Q₀ sa ≤ Q_star sa) →
      ‖T (Q k) - Q k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖Q₀ - Q_star‖) ∧
    ∃ Q_inf : BoundedBorelMap (S × A) ℝ, T Q_inf = Q_inf ∧ (∀ sa, Q₀ sa ≤ Q_inf sa) ∧
      (∀ k sa, Q k sa ≤ Q (k + 1) sa) ∧ Tendsto Q atTop (𝓝 Q_inf) := by
  intro T Q
  obtain ⟨hr1, Q_inf, hfix, hQ0, hmono, hlim⟩ :=
    thm_nonexp_infinite_optQ M (fun f ↦ MeasurableMDP.measurable_iSup_action_of_countable f)
      hfix_exists hinit
  exact ⟨hr1, Q_inf, hfix, hQ0, hmono, tendsto_of_tendsto_pointwise_finite Q Q_inf hlim⟩

private def toFiniteBB {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (f : X → ℝ) : BoundedBorelMap X ℝ :=
  BoundedBorelMap.ofPointwiseBdd f Measurable.of_discrete
    ⟨∑ x : X, |f x|, fun x ↦
      Finset.single_le_sum (f := fun y : X ↦ |f y|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)⟩

private lemma toFiniteBB_apply {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (f : X → ℝ) (x : X) : toFiniteBB f x = f x :=
  BoundedBorelMap.ofPointwiseBdd_apply f Measurable.of_discrete _ x

private lemma norm_toFiniteBB {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (f : X → ℝ) : ‖toFiniteBB f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · refine (BoundedBorelMap.norm_le (norm_nonneg f)).2 fun x ↦ ?_
    rw [toFiniteBB_apply]
    exact norm_le_pi_norm f x
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (toFiniteBB f))).2 fun x ↦ ?_
    simpa only [toFiniteBB_apply] using (toFiniteBB f).norm_coe_le_norm x

private lemma norm_bb_eq_coe {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (f : BoundedBorelMap X ℝ) : ‖f‖ = ‖(⇑f : X → ℝ)‖ := by
  have hf : toFiniteBB (⇑f : X → ℝ) = f := by ext x; exact toFiniteBB_apply (⇑f) x
  rw [← norm_toFiniteBB (⇑f), hf]

private lemma toFiniteBB_sub {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (f g : X → ℝ) :
    toFiniteBB (f - g) = toFiniteBB f - toFiniteBB g := by
  ext x; simp [toFiniteBB_apply]

private lemma ancVI_toFiniteBB {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X]
    (T_bb : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ) (T_fn : (X → ℝ) → (X → ℝ))
    (hT : ∀ (u : BoundedBorelMap X ℝ) x, T_bb u x = T_fn u x)
    (u₀ : X → ℝ) (k : ℕ) (x : X) :
    ancVI T_bb 1 (toFiniteBB u₀) k x = ancVI T_fn 1 u₀ k x := by
  induction k generalizing x with
  | zero => simp [ancVI_zero, toFiniteBB_apply]
  | succ k ih =>
    have hcoe : (⇑(ancVI T_bb 1 (toFiniteBB u₀) k) : X → ℝ) = ancVI T_fn 1 u₀ k :=
      funext fun y ↦ ih y
    rw [ancVI_succ, ancVI_succ, BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply,
      BoundedBorelMap.smul_apply, smul_eq_mul, smul_eq_mul, toFiniteBB_apply, hT, hcoe]
    rfl

private lemma transport_finite_convergence {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X]
    (T_bb : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ) (T_fn : (X → ℝ) → (X → ℝ))
    (hT : ∀ (u : BoundedBorelMap X ℝ) x, T_bb u x = T_fn u x)
    {u₀ : X → ℝ}
    (hfix_exists : ∃ u_star, T_fn u_star = u_star)
    (hinit : ∀ x, u₀ x ≤ T_fn u₀ x)
    (hbb_thm :
      (∃ U_star, T_bb U_star = U_star) →
      (∀ x, toFiniteBB u₀ x ≤ T_bb (toFiniteBB u₀) x) →
      (∀ k U_star, T_bb U_star = U_star → (∀ x, toFiniteBB u₀ x ≤ U_star x) →
        ‖T_bb (ancVI T_bb 1 (toFiniteBB u₀) k) - ancVI T_bb 1 (toFiniteBB u₀) k‖ ≤
          (1 / ((k : ℝ) + 1)) * ‖toFiniteBB u₀ - U_star‖) ∧
      ∃ U_inf : BoundedBorelMap X ℝ,
        T_bb U_inf = U_inf ∧
        (∀ x, toFiniteBB u₀ x ≤ U_inf x) ∧
        (∀ k x, ancVI T_bb 1 (toFiniteBB u₀) k x ≤ ancVI T_bb 1 (toFiniteBB u₀) (k + 1) x) ∧
        Tendsto (ancVI T_bb 1 (toFiniteBB u₀)) atTop (𝓝 U_inf)) :
    let U := ancVI T_fn 1 u₀
    (∀ k u_star, T_fn u_star = u_star → (∀ x, u₀ x ≤ u_star x) →
      ‖T_fn (U k) - U k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖u₀ - u_star‖) ∧
    ∃ u_inf : X → ℝ, T_fn u_inf = u_inf ∧ (∀ x, u₀ x ≤ u_inf x) ∧
      (∀ k x, U k x ≤ U (k + 1) x) ∧ Tendsto U atTop (𝓝 u_inf) := by
  intro U
  have hstar_bb : ∀ u_star : X → ℝ, T_fn u_star = u_star →
      T_bb (toFiniteBB u_star) = toFiniteBB u_star := fun u_star hu ↦ by
    ext x
    have hcoe : (⇑(toFiniteBB u_star) : X → ℝ) = u_star := funext (toFiniteBB_apply u_star)
    rw [hT, hcoe]
    exact congr_fun hu x
  have hfix_bb : ∃ U_star, T_bb U_star = U_star := by
    obtain ⟨u_star, hu⟩ := hfix_exists
    exact ⟨toFiniteBB u_star, hstar_bb u_star hu⟩
  have hinit_bb : ∀ x, toFiniteBB u₀ x ≤ T_bb (toFiniteBB u₀) x := fun x ↦ by
    have hcoe : (⇑(toFiniteBB u₀) : X → ℝ) = u₀ := funext (toFiniteBB_apply u₀)
    rw [hT, hcoe]
    exact hinit x
  rcases hbb_thm hfix_bb hinit_bb with ⟨hr1, U_inf, hfix, hu0_le, hmono, hlim⟩
  have hres_eq : ∀ k : ℕ,
      ‖T_fn (U k) - U k‖ =
        ‖T_bb (ancVI T_bb 1 (toFiniteBB u₀) k) - ancVI T_bb 1 (toFiniteBB u₀) k‖ := fun k ↦ by
    rw [norm_bb_eq_coe]
    congr 1
    ext x
    have hcoe : (⇑(ancVI T_bb 1 (toFiniteBB u₀) k) : X → ℝ) = U k :=
      funext fun y ↦ ancVI_toFiniteBB T_bb T_fn hT u₀ k y
    rw [Pi.sub_apply, BoundedBorelMap.sub_apply, hT, hcoe]
  refine ⟨fun k u_star hu hle ↦ ?_, ⇑U_inf, ?_, ?_, ?_, ?_⟩
  · rw [hres_eq k, ← norm_toFiniteBB (u₀ - u_star), toFiniteBB_sub]
    refine hr1 k (toFiniteBB u_star) (hstar_bb u_star hu) fun x ↦ ?_
    simpa only [toFiniteBB_apply] using hle x
  · ext x
    rw [← hT U_inf x, hfix]
  · intro x
    simpa only [toFiniteBB_apply] using hu0_le x
  · intro k x
    simpa only [U, ancVI_toFiniteBB T_bb T_fn hT u₀] using hmono k x
  · rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk' := hN k hk
    rw [dist_eq_norm] at hk' ⊢
    have hdiff : U k - ⇑U_inf = ⇑(ancVI T_bb 1 (toFiniteBB u₀) k - U_inf) := by
      ext x
      rw [Pi.sub_apply, BoundedBorelMap.coe_sub, Pi.sub_apply,
        ancVI_toFiniteBB T_bb T_fn hT u₀ k x]
    rwa [hdiff, ← norm_bb_eq_coe]

/-- Undiscounted norm convergence (`thm::nonexp_finite`, `AnchoredVI.tex:464–476, 1401–1416`)
directly on finite `PMF`-based MDPs for randomized policies in $V$-space
(`ProbabilityTheory.randPolicyBellmanOp`). -/
theorem thm_nonexp_finite_pmf_randPolicyV {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) {V₀ : S → ℝ}
    (hfix_exists : ∃ V_star, randPolicyBellmanOp P r 1 π V_star = V_star)
    (hinit : ∀ s, V₀ s ≤ randPolicyBellmanOp P r 1 π V₀ s) :
    let T := randPolicyBellmanOp P r 1 π; let V := ancVI T 1 V₀
    (∀ k V_star, T V_star = V_star → (∀ s, V₀ s ≤ V_star s) →
      ‖T (V k) - V k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖V₀ - V_star‖) ∧
    ∃ V_inf : S → ℝ, T V_inf = V_inf ∧ (∀ s, V₀ s ≤ V_inf s) ∧
      (∀ k s, V k s ≤ V (k + 1) s) ∧ Tendsto V atTop (𝓝 V_inf) := by
  let : MeasurableSpace S := ⊤; let : MeasurableSpace A := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have : DiscreteMeasurableSpace A := ⟨fun _ ↦ trivial⟩
  have := MeasurableMDP.isMarkovKernel_ofFinitePolicy π
  exact transport_finite_convergence
    ((MeasurableMDP.ofFinite P r).policyVBellmanOp 1 (MeasurableMDP.ofFinitePolicy π))
    (randPolicyBellmanOp P r 1 π)
    (fun u s ↦ MeasurableMDP.ofFinite_policyVBellmanOp P r 1 π u s) hfix_exists hinit
    (fun hfix hinit' ↦ thm_nonexp_finite_policyV _ _ hfix hinit')

/-- Undiscounted norm convergence (`thm::nonexp_finite`, `AnchoredVI.tex:464–476, 1401–1416`)
directly on finite `PMF`-based MDPs for deterministic policies in $V$-space
(`ProbabilityTheory.policyBellmanOp`). -/
theorem thm_nonexp_finite_pmf_policyV {S A : Type*} [Fintype S] [Finite A]
    (P : S → A → PMF S) (r : S → A → ℝ) (d : S → A) {V₀ : S → ℝ}
    (hfix_exists : ∃ V_star, policyBellmanOp P r 1 d V_star = V_star)
    (hinit : ∀ s, V₀ s ≤ policyBellmanOp P r 1 d V₀ s) :
    let T := policyBellmanOp P r 1 d; let V := ancVI T 1 V₀
    (∀ k V_star, T V_star = V_star → (∀ s, V₀ s ≤ V_star s) →
      ‖T (V k) - V k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖V₀ - V_star‖) ∧
    ∃ V_inf : S → ℝ, T V_inf = V_inf ∧ (∀ s, V₀ s ≤ V_inf s) ∧
      (∀ k s, V k s ≤ V (k + 1) s) ∧ Tendsto V atTop (𝓝 V_inf) := by
  let : Fintype A := Fintype.ofFinite A
  let π : S → PMF A := fun s ↦ PMF.pure (d s)
  have hT_eq : randPolicyBellmanOp P r 1 π = policyBellmanOp P r 1 d :=
    funext fun v ↦ randPolicyBellmanOp_pure P r 1 d v
  simpa only [hT_eq] using
    thm_nonexp_finite_pmf_randPolicyV P r π (by simpa only [hT_eq] using hfix_exists)
      (by simpa only [hT_eq] using hinit)

/-- Undiscounted norm convergence (`thm::nonexp_finite`, `AnchoredVI.tex:464–476, 1401–1416`)
directly on finite `PMF`-based MDPs for randomized policies in $Q$-space
(`ProbabilityTheory.randPolicyQBellmanOp`). -/
theorem thm_nonexp_finite_pmf_randPolicyQ {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) {Q₀ : S × A → ℝ}
    (hfix_exists : ∃ Q_star, randPolicyQBellmanOp P r 1 π Q_star = Q_star)
    (hinit : ∀ sa, Q₀ sa ≤ randPolicyQBellmanOp P r 1 π Q₀ sa) :
    let T := randPolicyQBellmanOp P r 1 π; let Q := ancVI T 1 Q₀
    (∀ k Q_star, T Q_star = Q_star → (∀ sa, Q₀ sa ≤ Q_star sa) →
      ‖T (Q k) - Q k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖Q₀ - Q_star‖) ∧
    ∃ Q_inf : S × A → ℝ, T Q_inf = Q_inf ∧ (∀ sa, Q₀ sa ≤ Q_inf sa) ∧
      (∀ k sa, Q k sa ≤ Q (k + 1) sa) ∧ Tendsto Q atTop (𝓝 Q_inf) := by
  let : MeasurableSpace S := ⊤; let : MeasurableSpace A := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have : DiscreteMeasurableSpace A := ⟨fun _ ↦ trivial⟩
  have := MeasurableMDP.isMarkovKernel_ofFinitePolicy π
  exact transport_finite_convergence
    ((MeasurableMDP.ofFinite P r).policyQBellmanOp 1 (MeasurableMDP.ofFinitePolicy π))
    (randPolicyQBellmanOp P r 1 π)
    (fun u sa ↦ MeasurableMDP.ofFinite_policyQBellmanOp P r 1 π u sa.1 sa.2) hfix_exists hinit
    (fun hfix hinit' ↦ thm_nonexp_finite_policyQ _ _ hfix hinit')

/-- Undiscounted norm convergence (`thm::nonexp_finite`, `AnchoredVI.tex:464–476, 1401–1416`)
directly on finite `PMF`-based MDPs for deterministic policies in $Q$-space
(`ProbabilityTheory.policyQBellmanOp`). -/
theorem thm_nonexp_finite_pmf_policyQ {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (r : S → A → ℝ) (d : S → A) {Q₀ : S × A → ℝ}
    (hfix_exists : ∃ Q_star, policyQBellmanOp P r 1 d Q_star = Q_star)
    (hinit : ∀ sa, Q₀ sa ≤ policyQBellmanOp P r 1 d Q₀ sa) :
    let T := policyQBellmanOp P r 1 d; let Q := ancVI T 1 Q₀
    (∀ k Q_star, T Q_star = Q_star → (∀ sa, Q₀ sa ≤ Q_star sa) →
      ‖T (Q k) - Q k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖Q₀ - Q_star‖) ∧
    ∃ Q_inf : S × A → ℝ, T Q_inf = Q_inf ∧ (∀ sa, Q₀ sa ≤ Q_inf sa) ∧
      (∀ k sa, Q k sa ≤ Q (k + 1) sa) ∧ Tendsto Q atTop (𝓝 Q_inf) := by
  let π : S → PMF A := fun s ↦ PMF.pure (d s)
  have hT_eq : randPolicyQBellmanOp P r 1 π = policyQBellmanOp P r 1 d :=
    funext fun Q ↦ randPolicyQBellmanOp_pure P r 1 d Q
  simpa only [hT_eq] using
    thm_nonexp_finite_pmf_randPolicyQ P r π (by simpa only [hT_eq] using hfix_exists)
      (by simpa only [hT_eq] using hinit)

/-- Undiscounted norm convergence (`thm::nonexp_finite`, `AnchoredVI.tex:464–476, 1401–1416`)
directly on finite `PMF`-based MDPs for the $V$-space Bellman optimality operator
(`ProbabilityTheory.optBellmanOp`). -/
theorem thm_nonexp_finite_pmf_optV {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {V₀ : S → ℝ}
    (hfix_exists : ∃ V_star, optBellmanOp P r 1 V_star = V_star)
    (hinit : ∀ s, V₀ s ≤ optBellmanOp P r 1 V₀ s) :
    let T := optBellmanOp P r 1; let V := ancVI T 1 V₀
    (∀ k V_star, T V_star = V_star → (∀ s, V₀ s ≤ V_star s) →
      ‖T (V k) - V k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖V₀ - V_star‖) ∧
    ∃ V_inf : S → ℝ, T V_inf = V_inf ∧ (∀ s, V₀ s ≤ V_inf s) ∧
      (∀ k s, V k s ≤ V (k + 1) s) ∧ Tendsto V atTop (𝓝 V_inf) := by
  let : MeasurableSpace S := ⊤; let : MeasurableSpace A := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have : DiscreteMeasurableSpace A := ⟨fun _ ↦ trivial⟩
  let M : MeasurableMDP S A := MeasurableMDP.ofFinite P r
  let T_bb : BoundedBorelMap S ℝ → BoundedBorelMap S ℝ :=
    fun V ↦ M.optBellmanVOp 1 V (M.measurable_optBellmanVFun_of_countable 1 V)
  exact transport_finite_convergence T_bb (optBellmanOp P r 1)
    (fun u s ↦ by
      simp only [T_bb, M.optBellmanVOp_apply]
      exact MeasurableMDP.ofFinite_optBellmanVFun P r 1 u s)
    hfix_exists hinit
    (fun hfix hinit' ↦ thm_nonexp_finite_optV M hfix fun s ↦ by
      simpa only [T_bb, M.optBellmanVOp_apply] using hinit' s)

/-- Undiscounted norm convergence (`thm::nonexp_finite`, `AnchoredVI.tex:464–476, 1401–1416`)
directly on finite `PMF`-based MDPs for the $Q$-space Bellman optimality operator
(`ProbabilityTheory.optQBellmanOp`). -/
theorem thm_nonexp_finite_pmf_optQ {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {Q₀ : S × A → ℝ}
    (hfix_exists : ∃ Q_star, optQBellmanOp P r 1 Q_star = Q_star)
    (hinit : ∀ sa, Q₀ sa ≤ optQBellmanOp P r 1 Q₀ sa) :
    let T := optQBellmanOp P r 1; let Q := ancVI T 1 Q₀
    (∀ k Q_star, T Q_star = Q_star → (∀ sa, Q₀ sa ≤ Q_star sa) →
      ‖T (Q k) - Q k‖ ≤ (1 / ((k : ℝ) + 1)) * ‖Q₀ - Q_star‖) ∧
    ∃ Q_inf : S × A → ℝ, T Q_inf = Q_inf ∧ (∀ sa, Q₀ sa ≤ Q_inf sa) ∧
      (∀ k sa, Q k sa ≤ Q (k + 1) sa) ∧ Tendsto Q atTop (𝓝 Q_inf) := by
  let : MeasurableSpace S := ⊤; let : MeasurableSpace A := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have : DiscreteMeasurableSpace A := ⟨fun _ ↦ trivial⟩
  let M : MeasurableMDP S A := MeasurableMDP.ofFinite P r
  let T_bb : BoundedBorelMap (S × A) ℝ → BoundedBorelMap (S × A) ℝ :=
    fun Q ↦ M.optBellmanQOp 1 Q (MeasurableMDP.measurable_iSup_action_of_countable Q)
  exact transport_finite_convergence T_bb (optQBellmanOp P r 1)
    (fun u sa ↦ by
      simp only [T_bb, M.optBellmanQOp_eq_fun]
      exact MeasurableMDP.ofFinite_optBellmanQFun P r 1 u sa.1 sa.2)
    hfix_exists hinit
    (fun hfix hinit' ↦ thm_nonexp_finite_optQ M hfix fun sa ↦ by
      simpa only [T_bb, M.optBellmanQOp_eq_fun] using hinit' sa)

end Papers.arxiv_2305_16569
