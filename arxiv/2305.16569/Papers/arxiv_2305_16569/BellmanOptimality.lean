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

public import PaperLib.MeasureTheory.Function.BoundedBorelKernel
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Measurable
public import Papers.arxiv_2305_16569.Defs
public import Papers.arxiv_2305_16569.BellmanConsistency
public import Papers.arxiv_2305_16569.BellmanOptimalityBounds

/-!
# Bellman Optimality Operator: Sandwich Induction and `thm::Anc-VIC`

Formalization of Section 2.2 and Appendix B.2 of Lee and Ryu (`arXiv:2305.16569v2`) for the
Bellman optimality ($T^\star$) and anti-optimality ($\hat{T}^\star$) operators on general
measurable MDPs (`MeasurableMDP`), building on `BellmanOptimalityBounds` under standard Lean
axioms:

1. Nonlinear operator sandwich induction (`lem::Anc-VIC-1-1`, `1-2`, `2-1`, `2-2`) and monotone
   initialization chains (`lem::Inital_cond` for optimality), with `1-1` and `2-1` valid for all
   $0 < \gamma \le 1$ when a fixed point $U^\star$ exists.
2. `thm::Anc-VIC` first and second convergence rates and the distance-to-solution bound
   for both $V$- and $Q$-value iterations.

## Main declarations

- `Papers.arxiv_2305_16569.lem_Anc_VIC_1_1_V`,
  `Papers.arxiv_2305_16569.lem_Anc_VIC_1_1_Q`,
  `Papers.arxiv_2305_16569.lem_Anc_VIC_1_2_V`,
  `Papers.arxiv_2305_16569.lem_Anc_VIC_1_2_Q`,
  `Papers.arxiv_2305_16569.optBellman_V_init_le`,
  `Papers.arxiv_2305_16569.optBellman_V_init_ge`,
  `Papers.arxiv_2305_16569.optBellman_Q_init_le`,
  `Papers.arxiv_2305_16569.optBellman_Q_init_ge`,
  `Papers.arxiv_2305_16569.lem_Anc_VIC_2_1_V`,
  `Papers.arxiv_2305_16569.lem_Anc_VIC_2_1_Q`,
  `Papers.arxiv_2305_16569.lem_Anc_VIC_2_2_V`,
  `Papers.arxiv_2305_16569.lem_Anc_VIC_2_2_Q`.
- `Papers.arxiv_2305_16569.norm_ancVIC_prefix_le`,
  `Papers.arxiv_2305_16569.norm_ancVIC_full_le`,
  `Papers.arxiv_2305_16569.thm_Anc_VIC_rate1_V`,
  `Papers.arxiv_2305_16569.thm_Anc_VIC_rate1_Q`,
  `Papers.arxiv_2305_16569.thm_Anc_VIC_rate2_up_V`,
  `Papers.arxiv_2305_16569.thm_Anc_VIC_rate2_up_Q`,
  `Papers.arxiv_2305_16569.thm_Anc_VIC_rate2_down_V`,
  `Papers.arxiv_2305_16569.thm_Anc_VIC_rate2_down_Q`,
  `Papers.arxiv_2305_16569.thm_Anc_VIC_dist_le_V`,
  `Papers.arxiv_2305_16569.thm_Anc_VIC_dist_le_Q`.

## Source correspondence

- `AnchoredVI.tex` (`arXiv:2305.16569v2`):
  - `lem::Anc-VIC-1-1`, `lem::Anc-VIC-1-2` (`L1125–L1209`): `lem_Anc_VIC_1_1_V`,
    `lem_Anc_VIC_1_1_Q`, `lem_Anc_VIC_1_2_V`, `lem_Anc_VIC_1_2_Q`.
  - `lem::Inital_cond` (optimality, `L862–L889`), `lem::Anc-VIC-2-1`, `lem::Anc-VIC-2-2`
    (`L1303–L1371`): `optBellman_V_init_le`, `optBellman_V_init_ge`, `optBellman_Q_init_le`,
    `optBellman_Q_init_ge`, `lem_Anc_VIC_2_1_V`, `lem_Anc_VIC_2_1_Q`, `lem_Anc_VIC_2_2_V`,
    `lem_Anc_VIC_2_2_Q`.
  - `thm::Anc-VIC` (`L348–L370`, `L1212–L1232`, `L1374–L1385`) and distance bound (`L429`):
    `thm_Anc_VIC_rate1_V`, `thm_Anc_VIC_rate1_Q`, `thm_Anc_VIC_rate2_up_V`,
    `thm_Anc_VIC_rate2_up_Q`, `thm_Anc_VIC_rate2_down_V`, `thm_Anc_VIC_rate2_down_Q`,
    `thm_Anc_VIC_dist_le_V`, `thm_Anc_VIC_dist_le_Q`.

## Formalization notes

See `Papers/arxiv_2305_16569/BellmanOptimalityBounds.lean` for the swapped-$\alpha$ disproof and
repair in `lem::Anc-VIC-1-1-H2`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2305_16569

/-! ### Section 3: Nonlinear Operator Sandwich Induction and Monotone Initial Conditions -/

/-- Updating `L` at an index `m > k` does not change `revCompLM L i k`. -/
lemma revCompLM_update_gt {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : ℕ → (E →ₗ[ℝ] E)) (L_new : E →ₗ[ℝ] E) {i k m : ℕ} (hkm : k < m) :
    revCompLM (fun l ↦ if l = m then L_new else L l) i k = revCompLM L i k := by
  induction k with
  | zero =>
    have h0 : (0 : ℕ) ≠ m := by omega
    by_cases hi : i = 0
    · subst hi; simp [h0]
    · rw [revCompLM_of_lt _ (by omega), revCompLM_of_lt _ (by omega)]
  | succ k ih =>
    have hk : k + 1 ≠ m := by omega
    by_cases hik : i ≤ k + 1
    · rw [revCompLM_succ _ hik, revCompLM_succ _ hik]
      simp only [hk, ↓reduceIte]
      rw [ih (by omega)]
    · rw [revCompLM_of_lt _ (by omega), revCompLM_of_lt _ (by omega)]

private lemma ancVIC_upper_abstract {X : Type*} [MeasurableSpace X]
    (T : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ)
    {γ : ℝ} (U₀ W : BoundedBorelMap X ℝ) (c : ℝ)
    (hstep : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (A B C : BoundedBorelMap X ℝ),
      (∀ x, A x - (1 - α) * B x - α * W x ≤ C x) →
      ∃ P : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ,
        ‖P‖ ≤ 1 ∧ (∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P f x) ∧
        ∀ x, T A x - (1 - α) * T B x - α * W x ≤ (γ • P C) x)
    (hbase : ∃ P₀ : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ,
      ‖P₀‖ ≤ 1 ∧ (∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P₀ f x) ∧
      ∀ x, (T U₀ - U₀) x ≤ (-(U₀ - W) + c • ((γ • P₀) (U₀ - W))) x)
    (k : ℕ) :
    ∃ P : ℕ → (BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ),
      (∀ l, ‖P l‖ ≤ 1) ∧
      (∀ l f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P l f x) ∧
      ∀ x, (T (ancVI T γ U₀ k) - ancVI T γ U₀ k) x ≤
        ((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) •
            revCompLM (fun l ↦ (γ • P l).toLinearMap) i k (U₀ - W)) -
          ancBeta γ k • (U₀ - W) +
          (c * ancProd γ 1 k) •
            revCompLM (fun l ↦ (γ • P l).toLinearMap) 0 k (U₀ - W)) x := by
  let U := ancVI T γ U₀
  let d := U₀ - W
  induction k with
  | zero =>
    obtain ⟨P₀, hnorm₀, hpos₀, h0⟩ := hbase
    refine ⟨fun _ ↦ P₀, fun _ ↦ hnorm₀, fun _ ↦ hpos₀, fun x ↦ ?_⟩
    have hIcc : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty, ancBeta_zero, one_smul, ancProd_of_lt (by omega), mul_one,
      revCompLM_zero_zero, zero_sub]
    simpa only [ancVI_zero, ContinuousLinearMap.coe_coe] using h0 x
  | succ m ih =>
    obtain ⟨P, hnorm, hpos, hm⟩ := ih
    let β := ancBeta γ (m + 1)
    let L : ℕ → (BoundedBorelMap X ℝ →ₗ[ℝ] BoundedBorelMap X ℝ) := fun l ↦ (γ • P l).toLinearMap
    let rhs : BoundedBorelMap X ℝ :=
      (∑ i ∈ Finset.Icc 1 m, (ancCoeff γ i * ancProd γ (i + 1) m) • revCompLM L i m d) -
        ancBeta γ m • d + (c * ancProd γ 1 m) • revCompLM L 0 m d
    let barU : BoundedBorelMap X ℝ := β • d + (1 - β) • rhs
    have h_in : ∀ x, U (m + 1) x - (1 - β) * U m x - β * W x ≤ barU x := fun x ↦ by
      have h1b : 0 ≤ 1 - β := one_sub_ancBeta_nonneg γ (m + 1)
      have hUx : U (m + 1) x = β * U₀ x + (1 - β) * T (U m) x := by
        change ancVI T γ U₀ (m + 1) x = _
        rw [ancVI_succ, BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply,
          BoundedBorelMap.smul_apply, smul_eq_mul, smul_eq_mul]
      have hmx : (T (U m) - U m) x ≤ rhs x := hm x
      have hkx := mul_le_mul_of_nonneg_left hmx h1b
      simp only [barU, d, BoundedBorelMap.add_apply, BoundedBorelMap.sub_apply,
        BoundedBorelMap.smul_apply, smul_eq_mul] at hkx ⊢
      linarith
    obtain ⟨P_new, hnorm_new, hpos_new, hstep_new⟩ := hstep β (ancBeta_pos γ (m + 1)).le
      (ancBeta_le_one γ (m + 1)) (U (m + 1)) (U m) barU h_in
    let P' : ℕ → (BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ) :=
      fun l ↦ if l = m + 1 then P_new else P l
    let L' : ℕ → (BoundedBorelMap X ℝ →ₗ[ℝ] BoundedBorelMap X ℝ) := fun l ↦ (γ • P' l).toLinearMap
    refine ⟨P', fun l ↦ by dsimp only [P']; split_ifs <;> [exact hnorm_new; exact hnorm l],
      fun l f hf x ↦ by dsimp only [P']; split_ifs <;> [exact hpos_new f hf x; exact hpos l f hf x],
      fun x ↦ ?_⟩
    have hTU : (T (U (m + 1)) - U (m + 1)) x ≤ ((γ • P_new) barU - β • d) x := by
      have hUx : U (m + 1) x = β * U₀ x + (1 - β) * T (U m) x := by
        change ancVI T γ U₀ (m + 1) x = _
        rw [ancVI_succ, BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply,
          BoundedBorelMap.smul_apply, smul_eq_mul, smul_eq_mul]
      have h1 := hstep_new x
      simp only [d, smul_apply, BoundedBorelMap.sub_apply,
        BoundedBorelMap.smul_apply, smul_eq_mul] at h1 ⊢
      linarith
    let Q := γ • P_new
    have hQ_eq : ∀ v : BoundedBorelMap X ℝ, Q v = L' (m + 1) v := fun v ↦ by
      simp [Q, L', P']
    have hL'_lt : ∀ i, revCompLM L' i m d = revCompLM L i m d := fun i ↦ by
      change revCompLM (fun l ↦ (γ • P' l).toLinearMap) i m d = _
      have hfn : (fun l ↦ (γ • P' l).toLinearMap) =
          fun l ↦ if l = m + 1 then (γ • P_new).toLinearMap else L l := by
        ext l v
        by_cases hl : l = m + 1 <;> simp [P', L, hl]
      rw [hfn, revCompLM_update_gt L _ (Nat.lt_succ_self m)]
    have hQ_rhs : Q rhs =
        (∑ i ∈ Finset.Icc 1 m,
          Q ((ancCoeff γ i * ancProd γ (i + 1) m) • revCompLM L i m d)) -
          Q (ancBeta γ m • d) + Q ((c * ancProd γ 1 m) • revCompLM L 0 m d) := by
      dsimp only [rhs]
      rw [map_add, map_sub, map_sum]
    have hsum_congr :
        (1 - β) • (∑ i ∈ Finset.Icc 1 m,
          Q ((ancCoeff γ i * ancProd γ (i + 1) m) • revCompLM L i m d)) =
          ∑ i ∈ Finset.Icc 1 m,
            (ancCoeff γ i * ancProd γ (i + 1) (m + 1)) • revCompLM L' i (m + 1) d := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [map_smul, smul_smul, hQ_eq, ← hL'_lt i]
      have hcoeff : (1 - β) * (ancCoeff γ i * ancProd γ (i + 1) m) =
          ancCoeff γ i * ancProd γ (i + 1) (m + 1) := by
        rw [ancProd_succ γ (by omega)]
        change (1 - β) * (ancCoeff γ i * ancProd γ (i + 1) m) =
          ancCoeff γ i * ((1 - β) * ancProd γ (i + 1) m)
        ring
      have hpow : L' (m + 1) (revCompLM L' i m d) = revCompLM L' i (m + 1) d := by
        rw [revCompLM_succ L' (by omega), LinearMap.comp_apply]
      rw [hcoeff, hpow]
    have hsplit :
        ∑ i ∈ Finset.Icc 1 (m + 1),
          (ancCoeff γ i * ancProd γ (i + 1) (m + 1)) • revCompLM L' i (m + 1) d =
          (∑ i ∈ Finset.Icc 1 m,
            (ancCoeff γ i * ancProd γ (i + 1) (m + 1)) • revCompLM L' i (m + 1) d) +
            (ancCoeff γ (m + 1) * ancProd γ (m + 2) (m + 1)) •
              revCompLM L' (m + 1) (m + 1) d :=
      Finset.sum_Icc_succ_top (show 1 ≤ m + 1 by omega) _
    have htop : (ancCoeff γ (m + 1) * ancProd γ (m + 2) (m + 1)) •
        revCompLM L' (m + 1) (m + 1) d = β • Q d - ((1 - β) * ancBeta γ m) • Q d := by
      rw [ancProd_of_lt (by omega), mul_one, ancCoeff_def, Nat.add_sub_cancel, revCompLM_self,
        ← hQ_eq d]
      ext y
      simp only [β, BoundedBorelMap.sub_apply, BoundedBorelMap.smul_apply, smul_eq_mul]
      ring
    have htail_pow :
        (1 - β) • Q ((c * ancProd γ 1 m) • revCompLM L 0 m d) =
          (c * ancProd γ 1 (m + 1)) • revCompLM L' 0 (m + 1) d := by
      rw [map_smul, smul_smul, hQ_eq, ← hL'_lt 0, revCompLM_succ L' (Nat.zero_le _),
        LinearMap.comp_apply, ancProd_succ γ (by omega)]
      congr 1
      change (1 - β) * (c * ancProd γ 1 m) = c * ((1 - β) * ancProd γ 1 m)
      ring
    have hmid : (1 - β) • Q (ancBeta γ m • d) = ((1 - β) * ancBeta γ m) • Q d := by
      rw [map_smul, smul_smul]
    have heq_alg : Q barU - β • d =
        (∑ i ∈ Finset.Icc 1 (m + 1),
          (ancCoeff γ i * ancProd γ (i + 1) (m + 1)) • revCompLM L' i (m + 1) d) -
          β • d + (c * ancProd γ 1 (m + 1)) • revCompLM L' 0 (m + 1) d := by
      change Q (β • d + (1 - β) • rhs) - β • d = _
      rw [map_add, map_smul, map_smul, hQ_rhs, smul_add, smul_sub, hsum_congr, hsplit, htop,
        htail_pow, hmid]
      abel
    exact hTU.trans_eq (congrArg (fun u ↦ u x) heq_alg)

private lemma ancVI_neg {X : Type*} [MeasurableSpace X]
    (T : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ) (γ : ℝ) (U₀ : BoundedBorelMap X ℝ) (k : ℕ) :
    ancVI (fun f ↦ -T (-f)) γ (-U₀) k = -ancVI T γ U₀ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [ancVI_succ, ancVI_succ, ih, neg_neg, smul_neg, smul_neg, neg_add]

private lemma ancVIC_lower_abstract {X : Type*} [MeasurableSpace X]
    (T : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ)
    {γ : ℝ} (U₀ W : BoundedBorelMap X ℝ) (c : ℝ)
    (hstep : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (A B C : BoundedBorelMap X ℝ),
      (∀ x, C x ≤ A x - (1 - α) * B x - α * W x) →
      ∃ P_hat : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ,
        ‖P_hat‖ ≤ 1 ∧ (∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P_hat f x) ∧
        ∀ x, (γ • P_hat C) x ≤ T A x - (1 - α) * T B x - α * W x)
    (hbase : ∃ P₀ : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ,
      ‖P₀‖ ≤ 1 ∧ (∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P₀ f x) ∧
      ∀ x, (-(U₀ - W) + c • ((γ • P₀) (U₀ - W))) x ≤ (T U₀ - U₀) x)
    (k : ℕ) :
    ∃ P_hat : ℕ → (BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ),
      (∀ l, ‖P_hat l‖ ≤ 1) ∧
      (∀ l f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P_hat l f x) ∧
      ∀ x, ((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) •
            revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) i k (U₀ - W)) -
          ancBeta γ k • (U₀ - W) +
          (c * ancProd γ 1 k) •
            revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) 0 k (U₀ - W)) x ≤
        (T (ancVI T γ U₀ k) - ancVI T γ U₀ k) x := by
  let T' : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ := fun f ↦ -T (-f)
  have hstep' : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (A B C : BoundedBorelMap X ℝ),
      (∀ x, A x - (1 - α) * B x - α * (-W) x ≤ C x) →
      ∃ P_hat : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ,
        ‖P_hat‖ ≤ 1 ∧ (∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P_hat f x) ∧
        ∀ x, T' A x - (1 - α) * T' B x - α * (-W) x ≤ (γ • P_hat C) x := by
    intro α hα₀ hα₁ A B C hABC
    have hlow : ∀ x, (-C) x ≤ (-A) x - (1 - α) * (-B) x - α * W x := fun x ↦ by
      have hx := hABC x
      simp only [BoundedBorelMap.neg_apply] at hx ⊢
      linarith
    obtain ⟨P_hat, hnorm, hpos, hP⟩ := hstep α hα₀ hα₁ (-A) (-B) (-C) hlow
    refine ⟨P_hat, hnorm, hpos, fun x ↦ ?_⟩
    have hx := hP x
    have hmap : (γ • P_hat (-C)) x = -((γ • P_hat C) x) := by
      rw [map_neg, smul_neg, BoundedBorelMap.neg_apply]
    simp only [T', BoundedBorelMap.neg_apply] at hx hmap ⊢
    linarith
  have hbase' : ∃ P₀ : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ,
      ‖P₀‖ ≤ 1 ∧ (∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P₀ f x) ∧
      ∀ x, (T' (-U₀) - (-U₀)) x ≤ (-((-U₀) - (-W)) + c • ((γ • P₀) ((-U₀) - (-W)))) x := by
    obtain ⟨P₀, hnorm₀, hpos₀, h0⟩ := hbase
    refine ⟨P₀, hnorm₀, hpos₀, fun x ↦ ?_⟩
    have hneg_d : (-U₀) - (-W) = -(U₀ - W) := by abel
    rw [hneg_d, map_neg, smul_neg]
    have hx := h0 x
    simp only [T', neg_neg, BoundedBorelMap.sub_apply, BoundedBorelMap.add_apply,
      BoundedBorelMap.neg_apply, BoundedBorelMap.smul_apply, smul_eq_mul] at hx ⊢
    linarith
  obtain ⟨P_hat, hnorm, hpos, hup⟩ := ancVIC_upper_abstract T' (-U₀) (-W) c hstep' hbase' k
  refine ⟨P_hat, hnorm, hpos, fun x ↦ ?_⟩
  have hx := hup x
  have hU' : T' (ancVI T' γ (-U₀) k) - ancVI T' γ (-U₀) k =
      -(T (ancVI T γ U₀ k) - ancVI T γ U₀ k) := by
    rw [ancVI_neg]
    simp only [T', neg_neg]
    abel
  have hd' : (-U₀) - (-W) = -(U₀ - W) := by abel
  have hrhs : (∑ i ∈ Finset.Icc 1 k,
      (ancCoeff γ i * ancProd γ (i + 1) k) •
        revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) i k ((-U₀) - (-W))) -
      ancBeta γ k • ((-U₀) - (-W)) +
      (c * ancProd γ 1 k) •
        revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) 0 k ((-U₀) - (-W)) =
      -((∑ i ∈ Finset.Icc 1 k,
        (ancCoeff γ i * ancProd γ (i + 1) k) •
          revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) i k (U₀ - W)) -
        ancBeta γ k • (U₀ - W) +
        (c * ancProd γ 1 k) •
          revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) 0 k (U₀ - W)) := by
    rw [hd']
    simp_rw [LinearMap.map_neg, smul_neg, Finset.sum_neg_distrib]
    abel
  rw [hU', hrhs, BoundedBorelMap.neg_apply, BoundedBorelMap.neg_apply] at hx
  linarith

/-- Nonlinear operator upper residual representation in $V$-space (`lem::Anc-VIC-1-1`,
`AnchoredVI.tex:1125–1132`), valid for all $0 < \gamma \le 1$ assuming a fixed point
`V_star` of `T*` exists. -/
theorem lem_Anc_VIC_1_1_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V))
    (V₀ V_star : BoundedBorelMap S ℝ)
    (hfix : M.optBellmanVOp γ V_star (hT_sup V_star) = V_star) (k : ℕ) :
    let T := fun V ↦ M.optBellmanVOp γ V (hT_sup V)
    ∃ P : ℕ → (BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ),
      (∀ l, ‖P l‖ ≤ 1) ∧
      (∀ l f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P l f s) ∧
      ∀ s, (T (ancVI T γ V₀ k) - ancVI T γ V₀ k) s ≤
        ((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) •
            revCompLM (fun l ↦ (γ • P l).toLinearMap) i k (V₀ - V_star)) -
          ancBeta γ k • (V₀ - V_star) +
          ancProd γ 1 k •
            revCompLM (fun l ↦ (γ • P l).toLinearMap) 0 k (V₀ - V_star)) s := by
  intro T
  have hstep : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (A B C : BoundedBorelMap S ℝ),
      (∀ s, A s - (1 - α) * B s - α * V_star s ≤ C s) →
      ∃ P : BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ,
        ‖P‖ ≤ 1 ∧ (∀ f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P f s) ∧
        ∀ s, T A s - (1 - α) * T B s - α * V_star s ≤ (γ • P C) s := by
    intro α hα₀ hα₁ A B C hABC
    obtain ⟨P, hnorm, hpos, hle⟩ :=
      lem_Anc_VIC_1_1_H1_V M hγ₀ hγ₁ hα₀ hα₁ A B V_star C hABC
    refine ⟨P, hnorm, hpos, fun s ↦ ?_⟩
    have hVstar : M.optBellmanVFun γ V_star s = V_star s := by
      have hf := DFunLike.congr_fun hfix s
      rwa [M.optBellmanVOp_apply] at hf
    simpa only [T, M.optBellmanVOp_apply, hVstar] using hle s
  have hbase : ∃ P₀ : BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ,
      ‖P₀‖ ≤ 1 ∧ (∀ f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P₀ f s) ∧
      ∀ s, (T V₀ - V₀) s ≤ (-(V₀ - V_star) + (1 : ℝ) • ((γ • P₀) (V₀ - V_star))) s := by
    obtain ⟨P₀, hnorm₀, hpos₀, hle₀⟩ := hstep 1 zero_le_one le_rfl V₀ V₀ (V₀ - V_star) fun s ↦ by
      simp only [sub_self, zero_mul, sub_zero, one_mul, BoundedBorelMap.sub_apply]
      exact le_rfl
    refine ⟨P₀, hnorm₀, hpos₀, fun s ↦ ?_⟩
    have hs := hle₀ s
    simp only [sub_self, zero_mul, sub_zero, one_mul, one_smul, smul_apply,
      BoundedBorelMap.sub_apply, BoundedBorelMap.add_apply, BoundedBorelMap.neg_apply,
      BoundedBorelMap.smul_apply, smul_eq_mul] at hs ⊢
    linarith
  simpa only [one_mul] using ancVIC_upper_abstract T V₀ V_star 1 hstep hbase k

/-- Nonlinear operator upper residual representation in $Q$-space (`lem::Anc-VIC-1-1`,
`AnchoredVI.tex:1125–1132`), valid for all $0 < \gamma \le 1$ assuming a fixed point
`Q_star` of `T*` exists. -/
theorem lem_Anc_VIC_1_1_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    (Q₀ Q_star : BoundedBorelMap (S × A) ℝ)
    (hfix : M.optBellmanQOp γ Q_star (hQ_sup Q_star) = Q_star) (k : ℕ) :
    let T := fun Q ↦ M.optBellmanQOp γ Q (hQ_sup Q)
    ∃ P : ℕ → (BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ),
      (∀ l, ‖P l‖ ≤ 1) ∧
      (∀ l f, (∀ sa, 0 ≤ f sa) → ∀ sa, 0 ≤ P l f sa) ∧
      ∀ sa, (T (ancVI T γ Q₀ k) - ancVI T γ Q₀ k) sa ≤
        ((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) •
            revCompLM (fun l ↦ (γ • P l).toLinearMap) i k (Q₀ - Q_star)) -
          ancBeta γ k • (Q₀ - Q_star) +
          ancProd γ 1 k •
            revCompLM (fun l ↦ (γ • P l).toLinearMap) 0 k (Q₀ - Q_star)) sa := by
  intro T
  have hstep : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (Q₁ Q₂ C : BoundedBorelMap (S × A) ℝ),
      (∀ sa, Q₁ sa - (1 - α) * Q₂ sa - α * Q_star sa ≤ C sa) →
      ∃ P : BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ,
        ‖P‖ ≤ 1 ∧ (∀ f, (∀ sa, 0 ≤ f sa) → ∀ sa, 0 ≤ P f sa) ∧
        ∀ sa, T Q₁ sa - (1 - α) * T Q₂ sa - α * Q_star sa ≤ (γ • P C) sa := by
    intro α hα₀ hα₁ Q₁ Q₂ C hABC
    obtain ⟨P, hnorm, hpos, hle⟩ := lem_Anc_VIC_1_1_H1_Q M hγ₀ hγ₁ hα₀ hα₁ Q₁ Q₂ Q_star C
      (hQ_sup Q₁) (hQ_sup Q₂) (hQ_sup Q_star) hABC
    refine ⟨P, hnorm, hpos, fun sa ↦ ?_⟩
    have hQstar : M.optBellmanQFun γ Q_star sa = Q_star sa := by
      have hf := DFunLike.congr_fun hfix sa
      rwa [M.optBellmanQOp_eq_fun] at hf
    simpa only [T, M.optBellmanQOp_eq_fun, hQstar] using hle sa
  have hbase : ∃ P₀ : BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ,
      ‖P₀‖ ≤ 1 ∧ (∀ f, (∀ sa, 0 ≤ f sa) → ∀ sa, 0 ≤ P₀ f sa) ∧
      ∀ sa, (T Q₀ - Q₀) sa ≤ (-(Q₀ - Q_star) + (1 : ℝ) • ((γ • P₀) (Q₀ - Q_star))) sa := by
    obtain ⟨P₀, hnorm₀, hpos₀, hle₀⟩ := hstep 1 zero_le_one le_rfl Q₀ Q₀ (Q₀ - Q_star) fun sa ↦ by
      simp only [sub_self, zero_mul, sub_zero, one_mul, BoundedBorelMap.sub_apply]
      exact le_rfl
    refine ⟨P₀, hnorm₀, hpos₀, fun sa ↦ ?_⟩
    have hsa := hle₀ sa
    simp only [sub_self, zero_mul, sub_zero, one_mul, one_smul, smul_apply,
      BoundedBorelMap.sub_apply, BoundedBorelMap.add_apply, BoundedBorelMap.neg_apply,
      BoundedBorelMap.smul_apply, smul_eq_mul] at hsa ⊢
    linarith
  simpa only [one_mul] using ancVIC_upper_abstract T Q₀ Q_star 1 hstep hbase k

/-- Nonlinear operator lower residual representation in $V$-space (`lem::Anc-VIC-1-2`,
`AnchoredVI.tex:1133–1140, 1176–1209`, using the repaired `H2`). -/
theorem lem_Anc_VIC_1_2_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hT_inf : ∀ V : BoundedBorelMap S ℝ, Measurable (M.antiOptBellmanVFun γ V))
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V))
    (V₀ : BoundedBorelMap S ℝ) (k : ℕ) :
    let T := fun V ↦ M.optBellmanVOp γ V (hT_sup V)
    let hatV_star := M.antiOptVValue hγ₀.le hγ₁ hT_inf
    ∃ P_hat : ℕ → (BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ),
      (∀ l, ‖P_hat l‖ ≤ 1) ∧
      (∀ l f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P_hat l f s) ∧
      ∀ s, ((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) •
            revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) i k (V₀ - hatV_star)) -
          ancBeta γ k • (V₀ - hatV_star) +
          ancProd γ 1 k •
            revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) 0 k (V₀ - hatV_star)) s ≤
        (T (ancVI T γ V₀ k) - ancVI T γ V₀ k) s := by
  intro T hatV_star
  have hstep : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (A B C : BoundedBorelMap S ℝ),
      (∀ s, C s ≤ A s - (1 - α) * B s - α * hatV_star s) →
      ∃ P_hat : BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ,
        ‖P_hat‖ ≤ 1 ∧ (∀ f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P_hat f s) ∧
        ∀ s, (γ • P_hat C) s ≤ T A s - (1 - α) * T B s - α * hatV_star s := by
    intro α hα₀ hα₁ A B C hABC
    obtain ⟨P_hat, hnorm, hpos, hle⟩ :=
      lem_Anc_VIC_1_1_H2_V M hγ₀.le hγ₁.le hα₀ hα₁ A B hatV_star C hABC
    refine ⟨P_hat, hnorm, hpos, fun s ↦ ?_⟩
    have hVhat : M.antiOptBellmanVFun γ hatV_star s = hatV_star s := by
      have hf := DFunLike.congr_fun (M.antiOptBellmanVOp_antiOptVValue hγ₀.le hγ₁ hT_inf) s
      rwa [M.antiOptBellmanVOp_apply] at hf
    simpa only [T, M.optBellmanVOp_apply, hVhat] using hle s
  have hbase : ∃ P₀ : BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ,
      ‖P₀‖ ≤ 1 ∧ (∀ f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P₀ f s) ∧
      ∀ s, (-(V₀ - hatV_star) + (1 : ℝ) • ((γ • P₀) (V₀ - hatV_star))) s ≤ (T V₀ - V₀) s := by
    obtain ⟨P₀, hnorm₀, hpos₀, hle₀⟩ := hstep 1 zero_le_one le_rfl V₀ V₀ (V₀ - hatV_star)
      fun s ↦ by
        simp only [sub_self, zero_mul, sub_zero, one_mul, BoundedBorelMap.sub_apply]
        exact le_rfl
    refine ⟨P₀, hnorm₀, hpos₀, fun s ↦ ?_⟩
    have hs := hle₀ s
    simp only [sub_self, zero_mul, sub_zero, one_mul, one_smul, smul_apply,
      BoundedBorelMap.sub_apply, BoundedBorelMap.add_apply, BoundedBorelMap.neg_apply,
      BoundedBorelMap.smul_apply, smul_eq_mul] at hs ⊢
    linarith
  simpa only [one_mul] using ancVIC_lower_abstract T V₀ hatV_star 1 hstep hbase k

/-- Nonlinear operator lower residual representation in $Q$-space (`lem::Anc-VIC-1-2`,
`AnchoredVI.tex:1133–1140, 1176–1209`, using the repaired `H2`). -/
theorem lem_Anc_VIC_1_2_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hQ_inf : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨅ a' : A, Q (s', a')))
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    (Q₀ : BoundedBorelMap (S × A) ℝ) (k : ℕ) :
    let T := fun Q ↦ M.optBellmanQOp γ Q (hQ_sup Q)
    let hatQ_star := M.antiOptQValue hγ₀.le hγ₁ hQ_inf
    ∃ P_hat : ℕ → (BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ),
      (∀ l, ‖P_hat l‖ ≤ 1) ∧
      (∀ l f, (∀ sa, 0 ≤ f sa) → ∀ sa, 0 ≤ P_hat l f sa) ∧
      ∀ sa, ((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) •
            revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) i k (Q₀ - hatQ_star)) -
          ancBeta γ k • (Q₀ - hatQ_star) +
          ancProd γ 1 k •
            revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) 0 k (Q₀ - hatQ_star)) sa ≤
        (T (ancVI T γ Q₀ k) - ancVI T γ Q₀ k) sa := by
  intro T hatQ_star
  have hstep : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (Q₁ Q₂ C : BoundedBorelMap (S × A) ℝ),
      (∀ sa, C sa ≤ Q₁ sa - (1 - α) * Q₂ sa - α * hatQ_star sa) →
      ∃ P_hat : BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ,
        ‖P_hat‖ ≤ 1 ∧ (∀ f, (∀ sa, 0 ≤ f sa) → ∀ sa, 0 ≤ P_hat f sa) ∧
        ∀ sa, (γ • P_hat C) sa ≤ T Q₁ sa - (1 - α) * T Q₂ sa - α * hatQ_star sa := by
    intro α hα₀ hα₁ Q₁ Q₂ C hABC
    obtain ⟨P_hat, hnorm, hpos, hle⟩ := lem_Anc_VIC_1_1_H2_Q M hγ₀.le hγ₁.le hα₀ hα₁ Q₁ Q₂
      hatQ_star C (hQ_sup Q₁) (hQ_sup Q₂) (hQ_inf hatQ_star) hABC
    refine ⟨P_hat, hnorm, hpos, fun sa ↦ ?_⟩
    have hQhat : M.antiOptBellmanQFun γ hatQ_star sa = hatQ_star sa := by
      have hf := DFunLike.congr_fun (M.antiOptBellmanQOp_antiOptQValue hγ₀.le hγ₁ hQ_inf) sa
      rwa [M.antiOptBellmanQOp_eq_fun] at hf
    simpa only [T, M.optBellmanQOp_eq_fun, hQhat] using hle sa
  have hbase : ∃ P₀ : BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ,
      ‖P₀‖ ≤ 1 ∧ (∀ f, (∀ sa, 0 ≤ f sa) → ∀ sa, 0 ≤ P₀ f sa) ∧
      ∀ sa, (-(Q₀ - hatQ_star) + (1 : ℝ) • ((γ • P₀) (Q₀ - hatQ_star))) sa ≤ (T Q₀ - Q₀) sa := by
    obtain ⟨P₀, hnorm₀, hpos₀, hle₀⟩ := hstep 1 zero_le_one le_rfl Q₀ Q₀ (Q₀ - hatQ_star)
      fun sa ↦ by
        simp only [sub_self, zero_mul, sub_zero, one_mul, BoundedBorelMap.sub_apply]
        exact le_rfl
    refine ⟨P₀, hnorm₀, hpos₀, fun sa ↦ ?_⟩
    have hsa := hle₀ sa
    simp only [sub_self, zero_mul, sub_zero, one_mul, one_smul, smul_apply,
      BoundedBorelMap.sub_apply, BoundedBorelMap.add_apply, BoundedBorelMap.neg_apply,
      BoundedBorelMap.smul_apply, smul_eq_mul] at hsa ⊢
    linarith
  simpa only [one_mul] using ancVIC_lower_abstract T Q₀ hatQ_star 1 hstep hbase k

/-- Monotone increasing `ancVI` chain (`lem::Inital_cond` upward case, `AnchoredVI.tex:862–889`)
for the $V$-space Bellman optimality operator when `V₀ ≤ T* V₀` and `0 < γ < 1`. -/
theorem optBellman_V_init_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V))
    {V₀ : BoundedBorelMap S ℝ} (hinit : ∀ s, V₀ s ≤ M.optBellmanVFun γ V₀ s) :
    let T := fun V ↦ M.optBellmanVOp γ V (hT_sup V)
    let V := ancVI T γ V₀
    let V_star := M.optVValue hγ₀.le hγ₁ hT_sup
    (∀ k, 1 ≤ k → ∀ s,
      V (k - 1) s ≤ V k s ∧
      V k s ≤ T (V (k - 1)) s ∧
      T (V (k - 1)) s ≤ T (V k) s ∧
      T (V k) s ≤ V_star s) ∧
    (∀ k s, V₀ s ≤ V k s ∧ V k s ≤ T (V k) s ∧ T (V k) s ≤ V_star s ∧ V k s ≤ V_star s) := by
  intro T V V_star
  have hT_mono : ∀ u v, (∀ s, u s ≤ v s) → ∀ s, T u s ≤ T v s := fun u v huv s ↦ by
    simp only [T, M.optBellmanVOp_apply]
    exact M.optBellmanVFun_mono hγ₀.le huv s
  have hinit' : ∀ s, V₀ s ≤ T V₀ s := fun s ↦ by
    simpa only [T, M.optBellmanVOp_apply] using hinit s
  have hchain := ancVI_monotone_chain_up (fun (f : BoundedBorelMap S ℝ) s ↦ f s)
    BoundedBorelMap.add_apply (fun c f s ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T hT_mono γ hinit'
  have hlip : ∀ f g, ‖T f - T g‖ ≤ γ * ‖f - g‖ := fun f g ↦
    (BoundedBorelMap.norm_le (mul_nonneg hγ₀.le (norm_nonneg _))).2 fun s ↦ by
      rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, M.optBellmanVOp_apply,
        M.optBellmanVOp_apply]
      exact (M.abs_optBellmanVFun_sub_le γ f g s).trans_eq (by rw [abs_of_pos hγ₀])
  have hV0_le : ∀ s, V₀ s ≤ V_star s := fun s ↦
    le_fixedPoint_of_le_op hγ₀.le hγ₁ hlip hT_mono (M.optBellmanVOp_optVValue hγ₀.le hγ₁ hT_sup)
      hinit' s
  have hfp := ancVI_le_fixedPoint_of_le (fun (f : BoundedBorelMap S ℝ) s ↦ f s)
    BoundedBorelMap.add_apply (fun c f s ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T hT_mono γ (M.optBellmanVOp_optVValue hγ₀.le hγ₁ hT_sup) hV0_le
  refine ⟨fun k hk s ↦ ?_, fun k s ↦ ⟨hchain.2.1 k s, hchain.2.2 k s, hfp.1 k s, hfp.2 k s⟩⟩
  rcases hchain.1 k hk s with ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3, hfp.1 k s⟩

/-- Monotone decreasing `ancVI` chain (`lem::Inital_cond` downward case, `AnchoredVI.tex:862–889`)
for the $V$-space Bellman optimality operator when `T* V₀ ≤ V₀` and `0 < γ < 1`. -/
theorem optBellman_V_init_ge {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V))
    {V₀ : BoundedBorelMap S ℝ} (hinit : ∀ s, M.optBellmanVFun γ V₀ s ≤ V₀ s) :
    let T := fun V ↦ M.optBellmanVOp γ V (hT_sup V)
    let V := ancVI T γ V₀
    let V_star := M.optVValue hγ₀.le hγ₁ hT_sup
    (∀ k, 1 ≤ k → ∀ s,
      V k s ≤ V (k - 1) s ∧
      T (V (k - 1)) s ≤ V k s ∧
      T (V k) s ≤ T (V (k - 1)) s ∧
      V_star s ≤ T (V k) s) ∧
    (∀ k s, V k s ≤ V₀ s ∧ T (V k) s ≤ V k s ∧ V_star s ≤ T (V k) s ∧ V_star s ≤ V k s) := by
  intro T V V_star
  have hT_mono : ∀ u v, (∀ s, u s ≤ v s) → ∀ s, T u s ≤ T v s := fun u v huv s ↦ by
    simp only [T, M.optBellmanVOp_apply]
    exact M.optBellmanVFun_mono hγ₀.le huv s
  have hinit' : ∀ s, T V₀ s ≤ V₀ s := fun s ↦ by
    simpa only [T, M.optBellmanVOp_apply] using hinit s
  have hchain := ancVI_monotone_chain_down (fun (f : BoundedBorelMap S ℝ) s ↦ f s)
    BoundedBorelMap.add_apply (fun c f s ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T hT_mono γ hinit'
  have hlip : ∀ f g, ‖T f - T g‖ ≤ γ * ‖f - g‖ := fun f g ↦
    (BoundedBorelMap.norm_le (mul_nonneg hγ₀.le (norm_nonneg _))).2 fun s ↦ by
      rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, M.optBellmanVOp_apply,
        M.optBellmanVOp_apply]
      exact (M.abs_optBellmanVFun_sub_le γ f g s).trans_eq (by rw [abs_of_pos hγ₀])
  have hle_V0 : ∀ s, V_star s ≤ V₀ s := fun s ↦
    fixedPoint_le_of_op_le hγ₀.le hγ₁ hlip hT_mono (M.optBellmanVOp_optVValue hγ₀.le hγ₁ hT_sup)
      hinit' s
  have hfp := fixedPoint_le_ancVI_of_ge (fun (f : BoundedBorelMap S ℝ) s ↦ f s)
    BoundedBorelMap.add_apply (fun c f s ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T hT_mono γ (M.optBellmanVOp_optVValue hγ₀.le hγ₁ hT_sup) hle_V0
  refine ⟨fun k hk s ↦ ?_, fun k s ↦ ⟨hchain.2.1 k s, hchain.2.2 k s, hfp.1 k s, hfp.2 k s⟩⟩
  rcases hchain.1 k hk s with ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3, hfp.1 k s⟩

/-- Monotone increasing `ancVI` chain (`lem::Inital_cond` upward case, `AnchoredVI.tex:862–889`)
for the $Q$-space Bellman optimality operator when `Q₀ ≤ T* Q₀` and `0 < γ < 1`. -/
theorem optBellman_Q_init_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    {Q₀ : BoundedBorelMap (S × A) ℝ} (hinit : ∀ sa, Q₀ sa ≤ M.optBellmanQFun γ Q₀ sa) :
    let T := fun Q ↦ M.optBellmanQOp γ Q (hQ_sup Q)
    let Q := ancVI T γ Q₀
    let Q_star := M.optQValue hγ₀.le hγ₁ hQ_sup
    (∀ k, 1 ≤ k → ∀ sa,
      Q (k - 1) sa ≤ Q k sa ∧
      Q k sa ≤ T (Q (k - 1)) sa ∧
      T (Q (k - 1)) sa ≤ T (Q k) sa ∧
      T (Q k) sa ≤ Q_star sa) ∧
    (∀ k sa, Q₀ sa ≤ Q k sa ∧ Q k sa ≤ T (Q k) sa ∧ T (Q k) sa ≤ Q_star sa ∧
      Q k sa ≤ Q_star sa) := by
  intro T Q Q_star
  have hT_mono : ∀ u v, (∀ sa, u sa ≤ v sa) → ∀ sa, T u sa ≤ T v sa := fun u v huv sa ↦ by
    simp only [T, M.optBellmanQOp_eq_fun]
    exact M.optBellmanQFun_mono hγ₀.le (hQ_sup u) (hQ_sup v) huv sa
  have hinit' : ∀ sa, Q₀ sa ≤ T Q₀ sa := fun sa ↦ by
    simpa only [T, M.optBellmanQOp_eq_fun] using hinit sa
  have hchain := ancVI_monotone_chain_up (fun (f : BoundedBorelMap (S × A) ℝ) sa ↦ f sa)
    BoundedBorelMap.add_apply (fun c f sa ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T hT_mono γ hinit'
  have hlip : ∀ f g, ‖T f - T g‖ ≤ γ * ‖f - g‖ := fun f g ↦
    (BoundedBorelMap.norm_le (mul_nonneg hγ₀.le (norm_nonneg _))).2 fun sa ↦ by
      rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, M.optBellmanQOp_eq_fun,
        M.optBellmanQOp_eq_fun]
      exact (M.abs_optBellmanQFun_sub_le γ (hQ_sup f) (hQ_sup g) sa).trans_eq
        (by rw [abs_of_pos hγ₀])
  have hQ0_le : ∀ sa, Q₀ sa ≤ Q_star sa := fun sa ↦
    le_fixedPoint_of_le_op hγ₀.le hγ₁ hlip hT_mono (M.optBellmanQOp_optQValue hγ₀.le hγ₁ hQ_sup)
      hinit' sa
  have hfp := ancVI_le_fixedPoint_of_le (fun (f : BoundedBorelMap (S × A) ℝ) sa ↦ f sa)
    BoundedBorelMap.add_apply (fun c f sa ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T hT_mono γ (M.optBellmanQOp_optQValue hγ₀.le hγ₁ hQ_sup) hQ0_le
  refine ⟨fun k hk sa ↦ ?_, fun k sa ↦ ⟨hchain.2.1 k sa, hchain.2.2 k sa, hfp.1 k sa, hfp.2 k sa⟩⟩
  rcases hchain.1 k hk sa with ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3, hfp.1 k sa⟩

/-- Monotone decreasing `ancVI` chain (`lem::Inital_cond` downward case, `AnchoredVI.tex:862–889`)
for the $Q$-space Bellman optimality operator when `T* Q₀ ≤ Q₀` and `0 < γ < 1`. -/
theorem optBellman_Q_init_ge {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    {Q₀ : BoundedBorelMap (S × A) ℝ} (hinit : ∀ sa, M.optBellmanQFun γ Q₀ sa ≤ Q₀ sa) :
    let T := fun Q ↦ M.optBellmanQOp γ Q (hQ_sup Q)
    let Q := ancVI T γ Q₀
    let Q_star := M.optQValue hγ₀.le hγ₁ hQ_sup
    (∀ k, 1 ≤ k → ∀ sa,
      Q k sa ≤ Q (k - 1) sa ∧
      T (Q (k - 1)) sa ≤ Q k sa ∧
      T (Q k) sa ≤ T (Q (k - 1)) sa ∧
      Q_star sa ≤ T (Q k) sa) ∧
    (∀ k sa, Q k sa ≤ Q₀ sa ∧ T (Q k) sa ≤ Q k sa ∧ Q_star sa ≤ T (Q k) sa ∧
      Q_star sa ≤ Q k sa) := by
  intro T Q Q_star
  have hT_mono : ∀ u v, (∀ sa, u sa ≤ v sa) → ∀ sa, T u sa ≤ T v sa := fun u v huv sa ↦ by
    simp only [T, M.optBellmanQOp_eq_fun]
    exact M.optBellmanQFun_mono hγ₀.le (hQ_sup u) (hQ_sup v) huv sa
  have hinit' : ∀ sa, T Q₀ sa ≤ Q₀ sa := fun sa ↦ by
    simpa only [T, M.optBellmanQOp_eq_fun] using hinit sa
  have hchain := ancVI_monotone_chain_down (fun (f : BoundedBorelMap (S × A) ℝ) sa ↦ f sa)
    BoundedBorelMap.add_apply (fun c f sa ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T hT_mono γ hinit'
  have hlip : ∀ f g, ‖T f - T g‖ ≤ γ * ‖f - g‖ := fun f g ↦
    (BoundedBorelMap.norm_le (mul_nonneg hγ₀.le (norm_nonneg _))).2 fun sa ↦ by
      rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, M.optBellmanQOp_eq_fun,
        M.optBellmanQOp_eq_fun]
      exact (M.abs_optBellmanQFun_sub_le γ (hQ_sup f) (hQ_sup g) sa).trans_eq
        (by rw [abs_of_pos hγ₀])
  have hle_Q0 : ∀ sa, Q_star sa ≤ Q₀ sa := fun sa ↦
    fixedPoint_le_of_op_le hγ₀.le hγ₁ hlip hT_mono (M.optBellmanQOp_optQValue hγ₀.le hγ₁ hQ_sup)
      hinit' sa
  have hfp := fixedPoint_le_ancVI_of_ge (fun (f : BoundedBorelMap (S × A) ℝ) sa ↦ f sa)
    BoundedBorelMap.add_apply (fun c f sa ↦ by rw [BoundedBorelMap.smul_apply, smul_eq_mul])
    T hT_mono γ (M.optBellmanQOp_optQValue hγ₀.le hγ₁ hQ_sup) hle_Q0
  refine ⟨fun k hk sa ↦ ?_, fun k sa ↦ ⟨hchain.2.1 k sa, hchain.2.2 k sa, hfp.1 k sa, hfp.2 k sa⟩⟩
  rcases hchain.1 k hk sa with ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3, hfp.1 k sa⟩

/-- Nonlinear operator prefix upper residual bound in $V$-space (`lem::Anc-VIC-2-1`,
`AnchoredVI.tex:1303–1309`), valid for all $0 < \gamma \le 1$ assuming a fixed point
`V_star` of `T*` exists and `T* V₀ ≤ V_star`. -/
theorem lem_Anc_VIC_2_1_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V))
    (V₀ V_star : BoundedBorelMap S ℝ)
    (hfix : M.optBellmanVOp γ V_star (hT_sup V_star) = V_star)
    (hle : ∀ s, M.optBellmanVFun γ V₀ s ≤ V_star s) (k : ℕ) :
    let T := fun V ↦ M.optBellmanVOp γ V (hT_sup V)
    ∃ P : ℕ → (BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ),
      (∀ l, ‖P l‖ ≤ 1) ∧
      (∀ l f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P l f s) ∧
      ∀ s, (T (ancVI T γ V₀ k) - ancVI T γ V₀ k) s ≤
        ((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) •
            revCompLM (fun l ↦ (γ • P l).toLinearMap) i k (V₀ - V_star)) -
          ancBeta γ k • (V₀ - V_star)) s := by
  intro T
  have hstep : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (A B C : BoundedBorelMap S ℝ),
      (∀ s, A s - (1 - α) * B s - α * V_star s ≤ C s) →
      ∃ P : BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ,
        ‖P‖ ≤ 1 ∧ (∀ f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P f s) ∧
        ∀ s, T A s - (1 - α) * T B s - α * V_star s ≤ (γ • P C) s := by
    intro α hα₀ hα₁ A B C hABC
    obtain ⟨P, hnorm, hpos, hle'⟩ :=
      lem_Anc_VIC_1_1_H1_V M hγ₀ hγ₁ hα₀ hα₁ A B V_star C hABC
    refine ⟨P, hnorm, hpos, fun s ↦ ?_⟩
    have hVstar : M.optBellmanVFun γ V_star s = V_star s := by
      have hf := DFunLike.congr_fun hfix s
      rwa [M.optBellmanVOp_apply] at hf
    simpa only [T, M.optBellmanVOp_apply, hVstar] using hle' s
  have hbase : ∃ P₀ : BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ,
      ‖P₀‖ ≤ 1 ∧ (∀ f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P₀ f s) ∧
      ∀ s, (T V₀ - V₀) s ≤ (-(V₀ - V_star) + (0 : ℝ) • ((γ • P₀) (V₀ - V_star))) s := by
    refine ⟨ContinuousLinearMap.id ℝ _,
      (ContinuousLinearMap.id ℝ _).opNorm_le_bound zero_le_one fun f ↦ (one_mul ‖f‖).ge,
      fun f hf s ↦ hf s, fun s ↦ ?_⟩
    simp only [zero_smul, add_zero, BoundedBorelMap.sub_apply, BoundedBorelMap.neg_apply,
      T, M.optBellmanVOp_apply]
    linarith [hle s]
  simpa only [zero_mul, zero_smul, add_zero] using
    ancVIC_upper_abstract T V₀ V_star 0 hstep hbase k

/-- Nonlinear operator prefix upper residual bound in $Q$-space (`lem::Anc-VIC-2-1`,
`AnchoredVI.tex:1303–1309`), valid for all $0 < \gamma \le 1$ assuming a fixed point
`Q_star` of `T*` exists and `T* Q₀ ≤ Q_star`. -/
theorem lem_Anc_VIC_2_1_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    (Q₀ Q_star : BoundedBorelMap (S × A) ℝ)
    (hfix : M.optBellmanQOp γ Q_star (hQ_sup Q_star) = Q_star)
    (hle : ∀ sa, M.optBellmanQFun γ Q₀ sa ≤ Q_star sa) (k : ℕ) :
    let T := fun Q ↦ M.optBellmanQOp γ Q (hQ_sup Q)
    ∃ P : ℕ → (BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ),
      (∀ l, ‖P l‖ ≤ 1) ∧
      (∀ l f, (∀ sa, 0 ≤ f sa) → ∀ sa, 0 ≤ P l f sa) ∧
      ∀ sa, (T (ancVI T γ Q₀ k) - ancVI T γ Q₀ k) sa ≤
        ((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) •
            revCompLM (fun l ↦ (γ • P l).toLinearMap) i k (Q₀ - Q_star)) -
          ancBeta γ k • (Q₀ - Q_star)) sa := by
  intro T
  have hstep : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (Q₁ Q₂ C : BoundedBorelMap (S × A) ℝ),
      (∀ sa, Q₁ sa - (1 - α) * Q₂ sa - α * Q_star sa ≤ C sa) →
      ∃ P : BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ,
        ‖P‖ ≤ 1 ∧ (∀ f, (∀ sa, 0 ≤ f sa) → ∀ sa, 0 ≤ P f sa) ∧
        ∀ sa, T Q₁ sa - (1 - α) * T Q₂ sa - α * Q_star sa ≤ (γ • P C) sa := by
    intro α hα₀ hα₁ Q₁ Q₂ C hABC
    obtain ⟨P, hnorm, hpos, hle'⟩ := lem_Anc_VIC_1_1_H1_Q M hγ₀ hγ₁ hα₀ hα₁ Q₁ Q₂ Q_star C
      (hQ_sup Q₁) (hQ_sup Q₂) (hQ_sup Q_star) hABC
    refine ⟨P, hnorm, hpos, fun sa ↦ ?_⟩
    have hQstar : M.optBellmanQFun γ Q_star sa = Q_star sa := by
      have hf := DFunLike.congr_fun hfix sa
      rwa [M.optBellmanQOp_eq_fun] at hf
    simpa only [T, M.optBellmanQOp_eq_fun, hQstar] using hle' sa
  have hbase : ∃ P₀ : BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ,
      ‖P₀‖ ≤ 1 ∧ (∀ f, (∀ sa, 0 ≤ f sa) → ∀ sa, 0 ≤ P₀ f sa) ∧
      ∀ sa, (T Q₀ - Q₀) sa ≤ (-(Q₀ - Q_star) + (0 : ℝ) • ((γ • P₀) (Q₀ - Q_star))) sa := by
    refine ⟨ContinuousLinearMap.id ℝ _,
      (ContinuousLinearMap.id ℝ _).opNorm_le_bound zero_le_one fun f ↦ (one_mul ‖f‖).ge,
      fun f hf sa ↦ hf sa, fun sa ↦ ?_⟩
    simp only [zero_smul, add_zero, BoundedBorelMap.sub_apply, BoundedBorelMap.neg_apply,
      T, M.optBellmanQOp_eq_fun]
    linarith [hle sa]
  simpa only [zero_mul, zero_smul, add_zero] using
    ancVIC_upper_abstract T Q₀ Q_star 0 hstep hbase k

/-- Nonlinear operator prefix lower residual bound in $V$-space (`lem::Anc-VIC-2-2`,
`AnchoredVI.tex:1310–1316, 1345–1371`, using `lem::anti-fixed-point` and the repaired `H2`). -/
theorem lem_Anc_VIC_2_2_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hT_inf : ∀ V : BoundedBorelMap S ℝ, Measurable (M.antiOptBellmanVFun γ V))
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V))
    {V₀ : BoundedBorelMap S ℝ} (hinit : ∀ s, M.optBellmanVFun γ V₀ s ≤ V₀ s) (k : ℕ) :
    let T := fun V ↦ M.optBellmanVOp γ V (hT_sup V)
    let hatV_star := M.antiOptVValue hγ₀.le hγ₁ hT_inf
    ∃ P_hat : ℕ → (BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ),
      (∀ l, ‖P_hat l‖ ≤ 1) ∧
      (∀ l f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P_hat l f s) ∧
      ∀ s, ((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) •
            revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) i k (V₀ - hatV_star)) -
          ancBeta γ k • (V₀ - hatV_star)) s ≤
        (T (ancVI T γ V₀ k) - ancVI T γ V₀ k) s := by
  intro T hatV_star
  have hstep : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (A B C : BoundedBorelMap S ℝ),
      (∀ s, C s ≤ A s - (1 - α) * B s - α * hatV_star s) →
      ∃ P_hat : BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ,
        ‖P_hat‖ ≤ 1 ∧ (∀ f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P_hat f s) ∧
        ∀ s, (γ • P_hat C) s ≤ T A s - (1 - α) * T B s - α * hatV_star s := by
    intro α hα₀ hα₁ A B C hABC
    obtain ⟨P_hat, hnorm, hpos, hle⟩ :=
      lem_Anc_VIC_1_1_H2_V M hγ₀.le hγ₁.le hα₀ hα₁ A B hatV_star C hABC
    refine ⟨P_hat, hnorm, hpos, fun s ↦ ?_⟩
    have hVhat : M.antiOptBellmanVFun γ hatV_star s = hatV_star s := by
      have hf := DFunLike.congr_fun (M.antiOptBellmanVOp_antiOptVValue hγ₀.le hγ₁ hT_inf) s
      rwa [M.antiOptBellmanVOp_apply] at hf
    simpa only [T, M.optBellmanVOp_apply, hVhat] using hle s
  have hchain := optBellman_V_init_ge M hγ₀ hγ₁ hT_sup hinit
  have hbase : ∃ P₀ : BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ,
      ‖P₀‖ ≤ 1 ∧ (∀ f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P₀ f s) ∧
      ∀ s, (-(V₀ - hatV_star) + (0 : ℝ) • ((γ • P₀) (V₀ - hatV_star))) s ≤ (T V₀ - V₀) s := by
    refine ⟨ContinuousLinearMap.id ℝ _,
      (ContinuousLinearMap.id ℝ _).opNorm_le_bound zero_le_one fun f ↦ (one_mul ‖f‖).ge,
      fun f hf s ↦ hf s, fun s ↦ ?_⟩
    have h1 : hatV_star s ≤ M.optVValue hγ₀.le hγ₁ hT_sup s :=
      antiOptVValue_le_optVValue M hγ₀ hγ₁ hT_inf hT_sup s
    have h2 : M.optVValue hγ₀.le hγ₁ hT_sup s ≤ T V₀ s := by
      have h0 := (hchain.2 0 s).2.2.1
      simpa only [ancVI_zero] using h0
    simp only [zero_smul, add_zero, BoundedBorelMap.sub_apply, BoundedBorelMap.neg_apply]
    linarith
  simpa only [zero_mul, zero_smul, add_zero] using
    ancVIC_lower_abstract T V₀ hatV_star 0 hstep hbase k

/-- Nonlinear operator prefix lower residual bound in $Q$-space (`lem::Anc-VIC-2-2`,
`AnchoredVI.tex:1310–1316, 1345–1371`, using `lem::anti-fixed-point` and the repaired `H2`). -/
theorem lem_Anc_VIC_2_2_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hQ_inf : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨅ a' : A, Q (s', a')))
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    {Q₀ : BoundedBorelMap (S × A) ℝ} (hinit : ∀ sa, M.optBellmanQFun γ Q₀ sa ≤ Q₀ sa) (k : ℕ) :
    let T := fun Q ↦ M.optBellmanQOp γ Q (hQ_sup Q)
    let hatQ_star := M.antiOptQValue hγ₀.le hγ₁ hQ_inf
    ∃ P_hat : ℕ → (BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ),
      (∀ l, ‖P_hat l‖ ≤ 1) ∧
      (∀ l f, (∀ sa, 0 ≤ f sa) → ∀ sa, 0 ≤ P_hat l f sa) ∧
      ∀ sa, ((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) •
            revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) i k (Q₀ - hatQ_star)) -
          ancBeta γ k • (Q₀ - hatQ_star)) sa ≤
        (T (ancVI T γ Q₀ k) - ancVI T γ Q₀ k) sa := by
  intro T hatQ_star
  have hstep : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (Q₁ Q₂ C : BoundedBorelMap (S × A) ℝ),
      (∀ sa, C sa ≤ Q₁ sa - (1 - α) * Q₂ sa - α * hatQ_star sa) →
      ∃ P_hat : BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ,
        ‖P_hat‖ ≤ 1 ∧ (∀ f, (∀ sa, 0 ≤ f sa) → ∀ sa, 0 ≤ P_hat f sa) ∧
        ∀ sa, (γ • P_hat C) sa ≤ T Q₁ sa - (1 - α) * T Q₂ sa - α * hatQ_star sa := by
    intro α hα₀ hα₁ Q₁ Q₂ C hABC
    obtain ⟨P_hat, hnorm, hpos, hle⟩ := lem_Anc_VIC_1_1_H2_Q M hγ₀.le hγ₁.le hα₀ hα₁ Q₁ Q₂
      hatQ_star C (hQ_sup Q₁) (hQ_sup Q₂) (hQ_inf hatQ_star) hABC
    refine ⟨P_hat, hnorm, hpos, fun sa ↦ ?_⟩
    have hQhat : M.antiOptBellmanQFun γ hatQ_star sa = hatQ_star sa := by
      have hf := DFunLike.congr_fun (M.antiOptBellmanQOp_antiOptQValue hγ₀.le hγ₁ hQ_inf) sa
      rwa [M.antiOptBellmanQOp_eq_fun] at hf
    simpa only [T, M.optBellmanQOp_eq_fun, hQhat] using hle sa
  have hchain := optBellman_Q_init_ge M hγ₀ hγ₁ hQ_sup hinit
  have hbase : ∃ P₀ : BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ,
      ‖P₀‖ ≤ 1 ∧ (∀ f, (∀ sa, 0 ≤ f sa) → ∀ sa, 0 ≤ P₀ f sa) ∧
      ∀ sa, (-(Q₀ - hatQ_star) + (0 : ℝ) • ((γ • P₀) (Q₀ - hatQ_star))) sa ≤ (T Q₀ - Q₀) sa := by
    refine ⟨ContinuousLinearMap.id ℝ _,
      (ContinuousLinearMap.id ℝ _).opNorm_le_bound zero_le_one fun f ↦ (one_mul ‖f‖).ge,
      fun f hf sa ↦ hf sa, fun sa ↦ ?_⟩
    have h1 : hatQ_star sa ≤ M.optQValue hγ₀.le hγ₁ hQ_sup sa :=
      antiOptQValue_le_optQValue M hγ₀ hγ₁ hQ_inf hQ_sup sa
    have h2 : M.optQValue hγ₀.le hγ₁ hQ_sup sa ≤ T Q₀ sa := by
      have h0 := (hchain.2 0 sa).2.2.1
      simpa only [ancVI_zero] using h0
    simp only [zero_smul, add_zero, BoundedBorelMap.sub_apply, BoundedBorelMap.neg_apply]
    linarith
  simpa only [zero_mul, zero_smul, add_zero] using
    ancVIC_lower_abstract T Q₀ hatQ_star 0 hstep hbase k

/-! ### Section 4: `thm::Anc-VIC` and Distance-to-Solution Bound -/

/-- Norm bound for the prefix residual sum (`rateCoeff₂ γ k * ‖d‖`) of contractive linear
operator chains. -/
lemma norm_ancVIC_prefix_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℕ → (E →L[ℝ] E)) (hP : ∀ l, ‖P l‖ ≤ 1) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (d : E) (k : ℕ) :
    ‖(∑ i ∈ Finset.Icc 1 k,
        (ancCoeff γ i * ancProd γ (i + 1) k) •
          revCompLM (fun l ↦ (γ • P l).toLinearMap) i k d) -
        ancBeta γ k • d‖ ≤ rateCoeff₂ γ k * ‖d‖ := by
  let L : ℕ → (E →ₗ[ℝ] E) := fun l ↦ (γ • P l).toLinearMap
  have hL : ∀ l v, ‖L l v‖ ≤ γ * ‖v‖ := fun l v ↦ by
    change ‖γ • P l v‖ ≤ γ * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg hγ₀.le]
    calc γ * ‖P l v‖ ≤ γ * (‖P l‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((P l).le_opNorm v) hγ₀.le
      _ ≤ γ * (1 * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hP l) (norm_nonneg v)) hγ₀.le
      _ = γ * ‖v‖ := by rw [one_mul]
  have hsum :
      ‖∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM L i k d‖ ≤
        (∑ i ∈ Finset.Icc 1 k, |ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) * ‖d‖ := by
    calc ‖∑ i ∈ Finset.Icc 1 k,
            (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM L i k d‖
        ≤ ∑ i ∈ Finset.Icc 1 k,
            ‖(ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM L i k d‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Icc 1 k,
            (|ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) * ‖d‖ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ancProd_nonneg γ (i + 1) k)]
          have hrc := norm_revCompLM_apply_le L hγ₀.le (i := i) (k := k) (fun l _ v ↦ hL l v) d
          rw [show k + 1 - i = k - i + 1 by omega] at hrc
          calc (|ancCoeff γ i| * ancProd γ (i + 1) k) * ‖revCompLM L i k d‖
              ≤ (|ancCoeff γ i| * ancProd γ (i + 1) k) * (γ ^ (k - i + 1) * ‖d‖) :=
                mul_le_mul_of_nonneg_left hrc
                  (mul_nonneg (abs_nonneg _) (ancProd_nonneg γ (i + 1) k))
            _ = (|ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) * ‖d‖ := by ring
      _ = (∑ i ∈ Finset.Icc 1 k, |ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) *
            ‖d‖ := (Finset.sum_mul _ _ _).symm
  have hbeta : ‖ancBeta γ k • d‖ = ancBeta γ k * ‖d‖ := by
    rw [norm_smul, Real.norm_of_nonneg (ancBeta_pos γ k).le]
  calc ‖(∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM L i k d) - ancBeta γ k • d‖
      ≤ ‖∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM L i k d‖ + ‖ancBeta γ k • d‖ :=
        norm_sub_le _ _
    _ ≤ (∑ i ∈ Finset.Icc 1 k, |ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) * ‖d‖ +
          ancBeta γ k * ‖d‖ := add_le_add hsum hbeta.le
    _ = rateCoeff₂ γ k * ‖d‖ := by rw [← add_mul, rateCoeff₂_eq_sum hγ₀ hγ₁ k]

/-- Norm bound for the full residual sum (`rateCoeff₁ γ k * ‖d‖`) of contractive linear
operator chains. -/
lemma norm_ancVIC_full_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℕ → (E →L[ℝ] E)) (hP : ∀ l, ‖P l‖ ≤ 1) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (d : E) (k : ℕ) :
    ‖(∑ i ∈ Finset.Icc 1 k,
        (ancCoeff γ i * ancProd γ (i + 1) k) •
          revCompLM (fun l ↦ (γ • P l).toLinearMap) i k d) -
        ancBeta γ k • d +
        ancProd γ 1 k • revCompLM (fun l ↦ (γ • P l).toLinearMap) 0 k d‖ ≤
      rateCoeff₁ γ k * ‖d‖ := by
  let L : ℕ → (E →ₗ[ℝ] E) := fun l ↦ (γ • P l).toLinearMap
  have hL : ∀ l v, ‖L l v‖ ≤ γ * ‖v‖ := fun l v ↦ by
    change ‖γ • P l v‖ ≤ γ * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg hγ₀.le]
    calc γ * ‖P l v‖ ≤ γ * (‖P l‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((P l).le_opNorm v) hγ₀.le
      _ ≤ γ * (1 * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hP l) (norm_nonneg v)) hγ₀.le
      _ = γ * ‖v‖ := by rw [one_mul]
  have hpre := norm_ancVIC_prefix_le P hP hγ₀ hγ₁ d k
  have htail : ‖ancProd γ 1 k • revCompLM L 0 k d‖ ≤ (γ ^ (k + 1) * ancProd γ 1 k) * ‖d‖ := by
    rw [norm_smul, Real.norm_of_nonneg (ancProd_nonneg γ 1 k)]
    have hrc := norm_revCompLM_apply_le L hγ₀.le (i := 0) (k := k) (fun l _ v ↦ hL l v) d
    rw [show k + 1 - 0 = k + 1 by omega] at hrc
    calc ancProd γ 1 k * ‖revCompLM L 0 k d‖
        ≤ ancProd γ 1 k * (γ ^ (k + 1) * ‖d‖) :=
          mul_le_mul_of_nonneg_left hrc (ancProd_nonneg γ 1 k)
      _ = (γ ^ (k + 1) * ancProd γ 1 k) * ‖d‖ := by ring
  calc ‖(∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM L i k d) -
          ancBeta γ k • d + ancProd γ 1 k • revCompLM L 0 k d‖
      ≤ ‖(∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM L i k d) - ancBeta γ k • d‖ +
          ‖ancProd γ 1 k • revCompLM L 0 k d‖ := norm_add_le _ _
    _ ≤ rateCoeff₂ γ k * ‖d‖ + (γ ^ (k + 1) * ancProd γ 1 k) * ‖d‖ :=
        add_le_add hpre htail
    _ = rateCoeff₁ γ k * ‖d‖ := by
        rw [← add_mul, ← rateCoeff₂_eq_sum hγ₀ hγ₁ k, rateCoeff₁_eq_sum hγ₀ hγ₁ k]

/-- First Bellman-residual convergence rate (`thm::Anc-VIC`, `AnchoredVI.tex:348–355`), $V$-space
Bellman optimality operator: for $0 < \gamma < 1$,
`‖T* (U k) - U k‖ ≤ rateCoeff₁ γ k * max ‖V₀ - V*‖ ‖V₀ - hatV*‖` for all `k : ℕ`. -/
theorem thm_Anc_VIC_rate1_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hT_inf : ∀ V : BoundedBorelMap S ℝ, Measurable (M.antiOptBellmanVFun γ V))
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V))
    (V₀ : BoundedBorelMap S ℝ) (k : ℕ) :
    let T := fun V ↦ M.optBellmanVOp γ V (hT_sup V)
    let V_star := M.optVValue hγ₀.le hγ₁ hT_sup
    let V_hat_star := M.antiOptVValue hγ₀.le hγ₁ hT_inf
    ‖T (ancVI T γ V₀ k) - ancVI T γ V₀ k‖ ≤
      rateCoeff₁ γ k * max ‖V₀ - V_star‖ ‖V₀ - V_hat_star‖ := by
  intro T V_star V_hat_star
  obtain ⟨P, hPnorm, _, hup⟩ := lem_Anc_VIC_1_1_V M hγ₀ hγ₁.le hT_sup V₀ V_star
    (M.optBellmanVOp_optVValue hγ₀.le hγ₁ hT_sup) k
  obtain ⟨P_hat, hPhat_norm, _, hlow⟩ := lem_Anc_VIC_1_2_V M hγ₀ hγ₁ hT_inf hT_sup V₀ k
  have hB1 := norm_ancVIC_full_le P_hat hPhat_norm hγ₀ hγ₁ (V₀ - V_hat_star) k
  have hB2 := norm_ancVIC_full_le P hPnorm hγ₀ hγ₁ (V₀ - V_star) k
  have hs := (norm_le_max_of_le_of_le hlow hup).trans (max_le_max hB1 hB2)
  have hr : 0 ≤ rateCoeff₁ γ k := rateCoeff₁_nonneg hγ₀.le hγ₁ k
  simpa only [mul_max_of_nonneg _ _ hr, max_comm] using hs

/-- First Bellman-residual convergence rate (`thm::Anc-VIC`, `AnchoredVI.tex:348–355`), $Q$-space
Bellman optimality operator: for $0 < \gamma < 1$,
`‖T* (U k) - U k‖ ≤ rateCoeff₁ γ k * max ‖Q₀ - Q*‖ ‖Q₀ - hatQ*‖` for all `k : ℕ`. -/
theorem thm_Anc_VIC_rate1_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hQ_inf : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨅ a' : A, Q (s', a')))
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    (Q₀ : BoundedBorelMap (S × A) ℝ) (k : ℕ) :
    let T := fun Q ↦ M.optBellmanQOp γ Q (hQ_sup Q)
    let Q_star := M.optQValue hγ₀.le hγ₁ hQ_sup
    let Q_hat_star := M.antiOptQValue hγ₀.le hγ₁ hQ_inf
    ‖T (ancVI T γ Q₀ k) - ancVI T γ Q₀ k‖ ≤
      rateCoeff₁ γ k * max ‖Q₀ - Q_star‖ ‖Q₀ - Q_hat_star‖ := by
  intro T Q_star Q_hat_star
  obtain ⟨P, hPnorm, _, hup⟩ := lem_Anc_VIC_1_1_Q M hγ₀ hγ₁.le hQ_sup Q₀ Q_star
    (M.optBellmanQOp_optQValue hγ₀.le hγ₁ hQ_sup) k
  obtain ⟨P_hat, hPhat_norm, _, hlow⟩ := lem_Anc_VIC_1_2_Q M hγ₀ hγ₁ hQ_inf hQ_sup Q₀ k
  have hB1 := norm_ancVIC_full_le P_hat hPhat_norm hγ₀ hγ₁ (Q₀ - Q_hat_star) k
  have hB2 := norm_ancVIC_full_le P hPnorm hγ₀ hγ₁ (Q₀ - Q_star) k
  have hs := (norm_le_max_of_le_of_le hlow hup).trans (max_le_max hB1 hB2)
  have hr : 0 ≤ rateCoeff₁ γ k := rateCoeff₁_nonneg hγ₀.le hγ₁ k
  simpa only [mul_max_of_nonneg _ _ hr, max_comm] using hs

/-- Second Bellman-residual convergence rate under upward initialization `V₀ ≤ T* V₀`
(`thm::Anc-VIC`, `AnchoredVI.tex:360–364`), $V$-space Bellman optimality operator. -/
theorem thm_Anc_VIC_rate2_up_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V))
    {V₀ : BoundedBorelMap S ℝ} (hinit : ∀ s, V₀ s ≤ M.optBellmanVFun γ V₀ s) (k : ℕ) :
    let T := fun V ↦ M.optBellmanVOp γ V (hT_sup V)
    let V_star := M.optVValue hγ₀.le hγ₁ hT_sup
    ‖T (ancVI T γ V₀ k) - ancVI T γ V₀ k‖ ≤ rateCoeff₂ γ k * ‖V₀ - V_star‖ := by
  intro T V_star
  have hchain := optBellman_V_init_le M hγ₀ hγ₁ hT_sup hinit
  have hle_star : ∀ s, M.optBellmanVFun γ V₀ s ≤ V_star s := fun s ↦ by
    have h0 := (hchain.2 0 s).2.2.1
    rw [ancVI_zero, M.optBellmanVOp_apply] at h0
    exact h0
  obtain ⟨P, hPnorm, _, hup⟩ := lem_Anc_VIC_2_1_V M hγ₀ hγ₁.le hT_sup V₀ V_star
    (M.optBellmanVOp_optVValue hγ₀.le hγ₁ hT_sup) hle_star k
  have hnn : ∀ s, 0 ≤ (T (ancVI T γ V₀ k) - ancVI T γ V₀ k) s := fun s ↦ by
    rw [BoundedBorelMap.sub_apply]
    linarith [(hchain.2 k s).2.1]
  have hB2 := norm_ancVIC_prefix_le P hPnorm hγ₀ hγ₁ (V₀ - V_star) k
  have h0 : ‖T (ancVI T γ V₀ k) - ancVI T γ V₀ k‖ ≤ max ‖(0 : BoundedBorelMap S ℝ)‖ _ :=
    norm_le_max_of_le_of_le hnn hup
  rw [norm_zero, max_eq_right (norm_nonneg _)] at h0
  exact h0.trans hB2

/-- Second Bellman-residual convergence rate under upward initialization `Q₀ ≤ T* Q₀`
(`thm::Anc-VIC`, `AnchoredVI.tex:360–364`), $Q$-space Bellman optimality operator. -/
theorem thm_Anc_VIC_rate2_up_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    {Q₀ : BoundedBorelMap (S × A) ℝ} (hinit : ∀ sa, Q₀ sa ≤ M.optBellmanQFun γ Q₀ sa) (k : ℕ) :
    let T := fun Q ↦ M.optBellmanQOp γ Q (hQ_sup Q)
    let Q_star := M.optQValue hγ₀.le hγ₁ hQ_sup
    ‖T (ancVI T γ Q₀ k) - ancVI T γ Q₀ k‖ ≤ rateCoeff₂ γ k * ‖Q₀ - Q_star‖ := by
  intro T Q_star
  have hchain := optBellman_Q_init_le M hγ₀ hγ₁ hQ_sup hinit
  have hle_star : ∀ sa, M.optBellmanQFun γ Q₀ sa ≤ Q_star sa := fun sa ↦ by
    have h0 := (hchain.2 0 sa).2.2.1
    rw [ancVI_zero, M.optBellmanQOp_eq_fun] at h0
    exact h0
  obtain ⟨P, hPnorm, _, hup⟩ := lem_Anc_VIC_2_1_Q M hγ₀ hγ₁.le hQ_sup Q₀ Q_star
    (M.optBellmanQOp_optQValue hγ₀.le hγ₁ hQ_sup) hle_star k
  have hnn : ∀ sa, 0 ≤ (T (ancVI T γ Q₀ k) - ancVI T γ Q₀ k) sa := fun sa ↦ by
    rw [BoundedBorelMap.sub_apply]
    linarith [(hchain.2 k sa).2.1]
  have hB2 := norm_ancVIC_prefix_le P hPnorm hγ₀ hγ₁ (Q₀ - Q_star) k
  have h0 : ‖T (ancVI T γ Q₀ k) - ancVI T γ Q₀ k‖ ≤ max ‖(0 : BoundedBorelMap (S × A) ℝ)‖ _ :=
    norm_le_max_of_le_of_le hnn hup
  rw [norm_zero, max_eq_right (norm_nonneg _)] at h0
  exact h0.trans hB2

/-- Second Bellman-residual convergence rate under downward initialization `T* V₀ ≤ V₀`
(`thm::Anc-VIC`, `AnchoredVI.tex:360–364`), $V$-space Bellman optimality operator. -/
theorem thm_Anc_VIC_rate2_down_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hT_inf : ∀ V : BoundedBorelMap S ℝ, Measurable (M.antiOptBellmanVFun γ V))
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V))
    {V₀ : BoundedBorelMap S ℝ} (hinit : ∀ s, M.optBellmanVFun γ V₀ s ≤ V₀ s) (k : ℕ) :
    let T := fun V ↦ M.optBellmanVOp γ V (hT_sup V)
    let V_hat_star := M.antiOptVValue hγ₀.le hγ₁ hT_inf
    ‖T (ancVI T γ V₀ k) - ancVI T γ V₀ k‖ ≤ rateCoeff₂ γ k * ‖V₀ - V_hat_star‖ := by
  intro T V_hat_star
  have hchain := optBellman_V_init_ge M hγ₀ hγ₁ hT_sup hinit
  obtain ⟨P_hat, hPhat_norm, _, hlow⟩ := lem_Anc_VIC_2_2_V M hγ₀ hγ₁ hT_inf hT_sup hinit k
  have hnp : ∀ s, (T (ancVI T γ V₀ k) - ancVI T γ V₀ k) s ≤ 0 := fun s ↦ by
    rw [BoundedBorelMap.sub_apply]
    linarith [(hchain.2 k s).2.1]
  have hB1 := norm_ancVIC_prefix_le P_hat hPhat_norm hγ₀ hγ₁ (V₀ - V_hat_star) k
  have h0 : ‖T (ancVI T γ V₀ k) - ancVI T γ V₀ k‖ ≤
      max _ ‖(0 : BoundedBorelMap S ℝ)‖ :=
    norm_le_max_of_le_of_le hlow hnp
  rw [norm_zero, max_eq_left (norm_nonneg _)] at h0
  exact h0.trans hB1

/-- Second Bellman-residual convergence rate under downward initialization `T* Q₀ ≤ Q₀`
(`thm::Anc-VIC`, `AnchoredVI.tex:360–364`), $Q$-space Bellman optimality operator. -/
theorem thm_Anc_VIC_rate2_down_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hQ_inf : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨅ a' : A, Q (s', a')))
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    {Q₀ : BoundedBorelMap (S × A) ℝ} (hinit : ∀ sa, M.optBellmanQFun γ Q₀ sa ≤ Q₀ sa) (k : ℕ) :
    let T := fun Q ↦ M.optBellmanQOp γ Q (hQ_sup Q)
    let Q_hat_star := M.antiOptQValue hγ₀.le hγ₁ hQ_inf
    ‖T (ancVI T γ Q₀ k) - ancVI T γ Q₀ k‖ ≤ rateCoeff₂ γ k * ‖Q₀ - Q_hat_star‖ := by
  intro T Q_hat_star
  have hchain := optBellman_Q_init_ge M hγ₀ hγ₁ hQ_sup hinit
  obtain ⟨P_hat, hPhat_norm, _, hlow⟩ := lem_Anc_VIC_2_2_Q M hγ₀ hγ₁ hQ_inf hQ_sup hinit k
  have hnp : ∀ sa, (T (ancVI T γ Q₀ k) - ancVI T γ Q₀ k) sa ≤ 0 := fun sa ↦ by
    rw [BoundedBorelMap.sub_apply]
    linarith [(hchain.2 k sa).2.1]
  have hB1 := norm_ancVIC_prefix_le P_hat hPhat_norm hγ₀ hγ₁ (Q₀ - Q_hat_star) k
  have h0 : ‖T (ancVI T γ Q₀ k) - ancVI T γ Q₀ k‖ ≤
      max _ ‖(0 : BoundedBorelMap (S × A) ℝ)‖ :=
    norm_le_max_of_le_of_le hlow hnp
  rw [norm_zero, max_eq_left (norm_nonneg _)] at h0
  exact h0.trans hB1

/-- Distance-to-solution bound (`AnchoredVI.tex:429`) for the $V$-space Bellman optimality
operator when `0 < γ < 1`. -/
theorem thm_Anc_VIC_dist_le_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V))
    (V₀ : BoundedBorelMap S ℝ) (k : ℕ) :
    let T := fun V ↦ M.optBellmanVOp γ V (hT_sup V)
    let V_star := M.optVValue hγ₀.le hγ₁ hT_sup
    ‖ancVI T γ V₀ k - V_star‖ ≤ distCoeff γ k * ‖V₀ - V_star‖ := by
  intro T V_star
  have hLip : ∀ f g : BoundedBorelMap S ℝ, ‖T f - T g‖ ≤ γ * ‖f - g‖ := fun f g ↦ by
    refine (BoundedBorelMap.norm_le (mul_nonneg hγ₀.le (norm_nonneg _))).2 fun s ↦ ?_
    rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, M.optBellmanVOp_apply, M.optBellmanVOp_apply]
    exact (M.abs_optBellmanVFun_sub_le γ f g s).trans_eq (by rw [abs_of_pos hγ₀])
  exact norm_ancVI_sub_fixedPoint_le hγ₀ hγ₁ (M.optBellmanVOp_optVValue hγ₀.le hγ₁ hT_sup) hLip k

/-- Distance-to-solution bound (`AnchoredVI.tex:429`) for the $Q$-space Bellman optimality
operator when `0 < γ < 1`. -/
theorem thm_Anc_VIC_dist_le_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    (Q₀ : BoundedBorelMap (S × A) ℝ) (k : ℕ) :
    let T := fun Q ↦ M.optBellmanQOp γ Q (hQ_sup Q)
    let Q_star := M.optQValue hγ₀.le hγ₁ hQ_sup
    ‖ancVI T γ Q₀ k - Q_star‖ ≤ distCoeff γ k * ‖Q₀ - Q_star‖ := by
  intro T Q_star
  have hLip : ∀ f g : BoundedBorelMap (S × A) ℝ, ‖T f - T g‖ ≤ γ * ‖f - g‖ := fun f g ↦ by
    refine (BoundedBorelMap.norm_le (mul_nonneg hγ₀.le (norm_nonneg _))).2 fun sa ↦ ?_
    rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, M.optBellmanQOp_eq_fun,
      M.optBellmanQOp_eq_fun]
    exact (M.abs_optBellmanQFun_sub_le γ (hQ_sup f) (hQ_sup g) sa).trans_eq (by rw [abs_of_pos hγ₀])
  exact norm_ancVI_sub_fixedPoint_le hγ₀ hγ₁ (M.optBellmanQOp_optQValue hγ₀.le hγ₁ hQ_sup) hLip k

end Papers.arxiv_2305_16569
