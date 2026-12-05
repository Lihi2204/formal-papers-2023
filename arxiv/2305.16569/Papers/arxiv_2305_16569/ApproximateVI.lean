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
public import Papers.arxiv_2305_16569.Defs
public import Papers.arxiv_2305_16569.BellmanConsistency
public import Papers.arxiv_2305_16569.BellmanOptimalityBounds
public import Papers.arxiv_2305_16569.BellmanOptimality

/-!
# Approximate Anchored Value Iteration (`Apx-Anc-VI`) and `thm::Apx-Anc-VI`

Formalization of Section 5 (`fact_apxVI`, `thm::Apx-Anc-VI`, and the Bellman consistency remark)
and Appendix E (`lem::Apx-Anc-VI`, `lem::Apx-Anc-VI-2`, and both convergence-rate proofs) of
Lee and Ryu (`arXiv:2305.16569v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_16569.fact_apxVI_dist_le`,
  `Papers.arxiv_2305_16569.fact_apxVI_abstract`,
  `Papers.arxiv_2305_16569.fact_apxVI_V`,
  `Papers.arxiv_2305_16569.fact_apxVI_Q`: classical Approximate Value Iteration residual bounds.
- `Papers.arxiv_2305_16569.lem_Apx_Anc_VI_V`,
  `Papers.arxiv_2305_16569.lem_Apx_Anc_VI_Q`,
  `Papers.arxiv_2305_16569.lem_Apx_Anc_VI_2_V`,
  `Papers.arxiv_2305_16569.lem_Apx_Anc_VI_2_Q`: operator sandwich residual representations for
  Approximate Anchored Value Iteration (`apxAncVI`) in $V$- and $Q$-space, both unconditionally
  and under $T^\star U^0 \le U^0$.
- `Papers.arxiv_2305_16569.norm_apxAncVI_err_le`,
  `Papers.arxiv_2305_16569.thm_Apx_Anc_VI_rate1_V`,
  `Papers.arxiv_2305_16569.thm_Apx_Anc_VI_rate1_Q`,
  `Papers.arxiv_2305_16569.thm_Apx_Anc_VI_rate2_V`,
  `Papers.arxiv_2305_16569.thm_Apx_Anc_VI_rate2_Q`: `thm::Apx-Anc-VI` first and
  second convergence rates with approximate-evaluation error term `apxErrCoeff`.
- `Papers.arxiv_2305_16569.apxAncVIE_identity_abstract`,
  `Papers.arxiv_2305_16569.lem_Apx_Anc_VIE_V`,
  `Papers.arxiv_2305_16569.lem_Apx_Anc_VIE_Q`,
  `Papers.arxiv_2305_16569.thm_Apx_Anc_VIE_rate1_V`,
  `Papers.arxiv_2305_16569.thm_Apx_Anc_VIE_rate1_Q`,
  `Papers.arxiv_2305_16569.thm_Apx_Anc_VIE_rate2_V`,
  `Papers.arxiv_2305_16569.thm_Apx_Anc_VIE_rate2_Q`: Bellman consistency operator analog of
  `lem::Apx-Anc-VI` and `thm::Apx-Anc-VI`.

## Source correspondence

- `AnchoredVI.tex` (`arXiv:2305.16569v1`):
  - Section 5 classical Approximate VI (`fact_apxVI`, `L651–L660`): `fact_apxVI_dist_le`,
    `fact_apxVI_abstract`, `fact_apxVI_V`, `fact_apxVI_Q`.
  - Appendix E (`lem::Apx-Anc-VI`, `L1575–L1655`): `lem_Apx_Anc_VI_V`, `lem_Apx_Anc_VI_Q`.
  - Appendix E (`lem::Apx-Anc-VI-2`, `L1693–L1765`): `lem_Apx_Anc_VI_2_V`, `lem_Apx_Anc_VI_2_Q`.
  - `thm::Apx-Anc-VI` (`L661–L678`, `L1657–L1672`, `L1766–L1782`):
    `norm_apxAncVI_err_le`, `thm_Apx_Anc_VI_rate1_V`, `thm_Apx_Anc_VI_rate1_Q`,
    `thm_Apx_Anc_VI_rate2_V`, `thm_Apx_Anc_VI_rate2_Q`.
  - Bellman consistency remark (`L681`): `apxAncVIE_identity_abstract`, `lem_Apx_Anc_VIE_V`,
    `lem_Apx_Anc_VIE_Q`, `thm_Apx_Anc_VIE_rate1_V`, `thm_Apx_Anc_VIE_rate1_Q`,
    `thm_Apx_Anc_VIE_rate2_V`, `thm_Apx_Anc_VIE_rate2_Q`.

## Formalization notes

- Inline notation in `lem::Apx-Anc-VI-2` (`AnchoredVI.tex:1696, 1730`): writes `-\beta^k`
  instead of `-\beta_k` (`ancBeta γ k`) in the upper-bound formula; formalized with `ancBeta γ k`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2305_16569

/-! ### Section 1: Classical Approximate Value Iteration (`fact_apxVI`) -/

/-- Distance-to-fixed-point error propagation bound for classical Approximate Value Iteration
(`apxVI`) on a $\gamma$-Lipschitz operator `T` with fixed point `U_star`. -/
theorem fact_apxVI_dist_le {E : Type*} [NormedAddCommGroup E]
    (T : E → E) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hT_lip : ∀ f g, ‖T f - T g‖ ≤ γ * ‖f - g‖)
    {U_star : E} (hfix : T U_star = U_star) (U₀ : E) (ε : ℕ → E) (k : ℕ) :
    ‖apxVI T U₀ ε k - U_star‖ ≤
      γ ^ k * ‖U₀ - U_star‖ + ∑ i ∈ Finset.range k, γ ^ (k - 1 - i) * ‖ε i‖ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [apxVI_succ]
    have hsplit : T (apxVI T U₀ ε m) + ε m - U_star =
        (T (apxVI T U₀ ε m) - T U_star) + ε m := by rw [hfix]; abel
    have hstep : ‖T (apxVI T U₀ ε m) + ε m - U_star‖ ≤
        γ * ‖apxVI T U₀ ε m - U_star‖ + ‖ε m‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (by gcongr; exact hT_lip _ _)
    refine hstep.trans ?_
    calc γ * ‖apxVI T U₀ ε m - U_star‖ + ‖ε m‖
        ≤ γ * (γ ^ m * ‖U₀ - U_star‖ +
            ∑ i ∈ Finset.range m, γ ^ (m - 1 - i) * ‖ε i‖) + ‖ε m‖ := by gcongr
      _ = γ ^ (m + 1) * ‖U₀ - U_star‖ +
            (∑ i ∈ Finset.range m, γ ^ (m - i) * ‖ε i‖) + ‖ε m‖ := by
          rw [mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum]; congr 2
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [← mul_assoc, ← pow_succ', show m - 1 - i + 1 = m - i by omega]
      _ = γ ^ (m + 1) * ‖U₀ - U_star‖ +
            ∑ i ∈ Finset.range (m + 1), γ ^ (m + 1 - 1 - i) * ‖ε i‖ := by
          rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
            add_assoc]

/-- Classical Approximate Value Iteration residual bound (`AnchoredVI.tex:651–660`) for any
$\gamma$-contraction `T : E → E` with `0 < γ < 1`, fixed point `U_star`, and `1 ≤ k`. -/
theorem fact_apxVI_abstract {E : Type*} [NormedAddCommGroup E]
    (T : E → E) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hT_lip : ∀ f g, ‖T f - T g‖ ≤ γ * ‖f - g‖)
    {U_star : E} (hfix : T U_star = U_star) (U₀ : E) (ε : ℕ → E)
    (k : ℕ) (hk : 1 ≤ k) :
    ‖T (apxVI T U₀ ε k) - apxVI T U₀ ε k‖ ≤
      (1 + γ) * γ ^ k * ‖U₀ - U_star‖ +
        (1 + γ) * ((1 - γ ^ k) / (1 - γ)) *
          Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega))
            (fun i ↦ ‖ε i‖) := by
  let errMax := Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega))
    (fun i ↦ ‖ε i‖)
  have hres : ‖T (apxVI T U₀ ε k) - apxVI T U₀ ε k‖ ≤ (1 + γ) * ‖apxVI T U₀ ε k - U_star‖ := by
    rw [show T (apxVI T U₀ ε k) - apxVI T U₀ ε k =
        (T (apxVI T U₀ ε k) - T U_star) - (apxVI T U₀ ε k - U_star) by rw [hfix]; abel]
    have hT := hT_lip (apxVI T U₀ ε k) U_star
    linarith [norm_sub_le (T (apxVI T U₀ ε k) - T U_star) (apxVI T U₀ ε k - U_star)]
  have hsum_le : ∑ i ∈ Finset.range k, γ ^ (k - 1 - i) * ‖ε i‖ ≤
      ((1 - γ ^ k) / (1 - γ)) * errMax := by
    have h1 : ∑ i ∈ Finset.range k, γ ^ (k - 1 - i) * ‖ε i‖ ≤
        (∑ i ∈ Finset.range k, γ ^ (k - 1 - i)) * errMax := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ ‖ε j‖) hi) (pow_nonneg hγ₀.le _)
    have hrev : ∑ i ∈ Finset.range k, γ ^ (k - 1 - i) = ∑ j ∈ Finset.range k, γ ^ j :=
      Finset.sum_bij (fun i _ ↦ k - 1 - i)
        (fun i hi ↦ by rw [Finset.mem_range] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_range] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨k - 1 - j, by rw [Finset.mem_range] at hj ⊢; omega,
          by rw [Finset.mem_range] at hj; omega⟩)
        (fun _ _ ↦ rfl)
    have hgeom : ∑ j ∈ Finset.range k, γ ^ j = (1 - γ ^ k) / (1 - γ) :=
      eq_div_of_mul_eq (sub_ne_zero.mpr hγ₁.ne') (by linarith [geom_sum_mul γ k])
    rwa [hrev, hgeom] at h1
  calc ‖T (apxVI T U₀ ε k) - apxVI T U₀ ε k‖
      ≤ (1 + γ) * ‖apxVI T U₀ ε k - U_star‖ := hres
    _ ≤ (1 + γ) * (γ ^ k * ‖U₀ - U_star‖ +
          ∑ i ∈ Finset.range k, γ ^ (k - 1 - i) * ‖ε i‖) := by
        gcongr; exact fact_apxVI_dist_le T hγ₀.le hT_lip hfix U₀ ε k
    _ ≤ (1 + γ) * (γ ^ k * ‖U₀ - U_star‖ + ((1 - γ ^ k) / (1 - γ)) * errMax) := by gcongr
    _ = (1 + γ) * γ ^ k * ‖U₀ - U_star‖ + (1 + γ) * ((1 - γ ^ k) / (1 - γ)) * errMax := by
        ring

/-- Classical Approximate Value Iteration rate (`fact_apxVI`, `AnchoredVI.tex:651–660`) for the
$V$-space Bellman optimality operator. -/
theorem fact_apxVI_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V))
    (V₀ : BoundedBorelMap S ℝ) (ε : ℕ → BoundedBorelMap S ℝ) (k : ℕ) (hk : 1 ≤ k) :
    let T := fun V ↦ M.optBellmanVOp γ V (hT_sup V)
    let V_star := M.optVValue hγ₀.le hγ₁ hT_sup
    ‖T (apxVI T V₀ ε k) - apxVI T V₀ ε k‖ ≤
      (1 + γ) * γ ^ k * ‖V₀ - V_star‖ +
        (1 + γ) * ((1 - γ ^ k) / (1 - γ)) *
          Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega))
            (fun i ↦ ‖ε i‖) := by
  intro T V_star
  have hLip : ∀ f g : BoundedBorelMap S ℝ, ‖T f - T g‖ ≤ γ * ‖f - g‖ := fun f g ↦ by
    refine (BoundedBorelMap.norm_le (mul_nonneg hγ₀.le (norm_nonneg _))).2 fun s ↦ ?_
    rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, M.optBellmanVOp_apply, M.optBellmanVOp_apply]
    exact (M.abs_optBellmanVFun_sub_le γ f g s).trans_eq (by rw [abs_of_pos hγ₀])
  exact fact_apxVI_abstract T hγ₀ hγ₁ hLip (M.optBellmanVOp_optVValue hγ₀.le hγ₁ hT_sup)
    V₀ ε k hk

/-- Classical Approximate Value Iteration rate (`fact_apxVI`, `AnchoredVI.tex:651–660`) for the
$Q$-space Bellman optimality operator. -/
theorem fact_apxVI_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    (Q₀ : BoundedBorelMap (S × A) ℝ) (ε : ℕ → BoundedBorelMap (S × A) ℝ)
    (k : ℕ) (hk : 1 ≤ k) :
    let T := fun Q ↦ M.optBellmanQOp γ Q (hQ_sup Q)
    let Q_star := M.optQValue hγ₀.le hγ₁ hQ_sup
    ‖T (apxVI T Q₀ ε k) - apxVI T Q₀ ε k‖ ≤
      (1 + γ) * γ ^ k * ‖Q₀ - Q_star‖ +
        (1 + γ) * ((1 - γ ^ k) / (1 - γ)) *
          Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega))
            (fun i ↦ ‖ε i‖) := by
  intro T Q_star
  have hLip : ∀ f g : BoundedBorelMap (S × A) ℝ, ‖T f - T g‖ ≤ γ * ‖f - g‖ := fun f g ↦ by
    refine (BoundedBorelMap.norm_le (mul_nonneg hγ₀.le (norm_nonneg _))).2 fun sa ↦ ?_
    rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, M.optBellmanQOp_eq_fun,
      M.optBellmanQOp_eq_fun]
    exact (M.abs_optBellmanQFun_sub_le γ (hQ_sup f) (hQ_sup g) sa).trans_eq
      (by rw [abs_of_pos hγ₀])
  exact fact_apxVI_abstract T hγ₀ hγ₁ hLip (M.optBellmanQOp_optQValue hγ₀.le hγ₁ hQ_sup)
    Q₀ ε k hk

/-! ### Section 2: Approximate Anchored VI Operator Identities (`lem::Apx-Anc-VI`) -/

private lemma apxAncVI_upper_abstract {X : Type*} [MeasurableSpace X]
    (T : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ)
    {γ : ℝ} (U₀ W : BoundedBorelMap X ℝ) (ε : ℕ → BoundedBorelMap X ℝ)
    (hstep : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (A B C : BoundedBorelMap X ℝ),
      (∀ x, A x - (1 - α) * B x - α * W x ≤ C x) →
      ∃ P : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ,
        ‖P‖ ≤ 1 ∧ (∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P f x) ∧
        ∀ x, T A x - (1 - α) * T B x - α * W x ≤ (γ • P C) x)
    (k : ℕ) :
    ∃ P : ℕ → (BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ),
      (∀ l, ‖P l‖ ≤ 1) ∧
      (∀ l f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P l f x) ∧
      ∀ x, (T (apxAncVI T γ U₀ ε k) - apxAncVI T γ U₀ ε k) x ≤
        ((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) •
            revCompLM (fun l ↦ (γ • P l).toLinearMap) i k (U₀ - W)) -
          ancBeta γ k • (U₀ - W) +
          ancProd γ 1 k •
            revCompLM (fun l ↦ (γ • P l).toLinearMap) 0 k (U₀ - W) -
          ∑ i ∈ Finset.Icc 1 k,
            ancProd γ i k •
              revCompLM (fun l ↦ (γ • P l).toLinearMap) (i + 1) k
                (ε (i - 1) - (γ • P i) (ε (i - 1)))) x := by
  let U := apxAncVI T γ U₀ ε
  let d := U₀ - W
  induction k with
  | zero =>
    obtain ⟨P₀, hnorm₀, hpos₀, h0⟩ := hstep 1 zero_le_one le_rfl U₀ U₀ d fun x ↦ by
      simp only [d, sub_self, zero_mul, sub_zero, one_mul, BoundedBorelMap.sub_apply, le_rfl]
    refine ⟨fun _ ↦ P₀, fun _ ↦ hnorm₀, fun _ ↦ hpos₀, fun x ↦ ?_⟩
    have hIcc : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    have hprod0 : ancProd γ 1 0 = 1 := ancProd_of_lt (by omega)
    simp only [hIcc, Finset.sum_empty, ancBeta_zero, one_smul, hprod0,
      revCompLM_zero_zero, zero_sub, sub_zero, apxAncVI_zero, ContinuousLinearMap.coe_coe]
    have hx := h0 x
    simp only [d, sub_self, zero_mul, sub_zero, one_mul, BoundedBorelMap.sub_apply,
      BoundedBorelMap.add_apply, BoundedBorelMap.neg_apply, smul_apply,
      BoundedBorelMap.smul_apply, smul_eq_mul] at hx ⊢
    linarith
  | succ m ih =>
    obtain ⟨P, hnorm, hpos, hm⟩ := ih
    let β := ancBeta γ (m + 1)
    let L : ℕ → (BoundedBorelMap X ℝ →ₗ[ℝ] BoundedBorelMap X ℝ) := fun l ↦ (γ • P l).toLinearMap
    let rhs_clean : BoundedBorelMap X ℝ :=
      (∑ i ∈ Finset.Icc 1 m, (ancCoeff γ i * ancProd γ (i + 1) m) • revCompLM L i m d) -
        ancBeta γ m • d + ancProd γ 1 m • revCompLM L 0 m d
    let rhs_err : BoundedBorelMap X ℝ :=
      ∑ i ∈ Finset.Icc 1 m,
        ancProd γ i m • revCompLM L (i + 1) m (ε (i - 1) - (γ • P i) (ε (i - 1)))
    let rhs : BoundedBorelMap X ℝ := rhs_clean - rhs_err
    let barU : BoundedBorelMap X ℝ := β • d + (1 - β) • rhs + (1 - β) • ε m
    have hUx : ∀ x, U (m + 1) x = β * U₀ x + (1 - β) * (T (U m) x + ε m x) := fun x ↦ by
      change apxAncVI T γ U₀ ε (m + 1) x = _
      rw [apxAncVI_succ, BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply,
        BoundedBorelMap.smul_apply, BoundedBorelMap.add_apply, smul_eq_mul, smul_eq_mul]
    have h_in : ∀ x, U (m + 1) x - (1 - β) * U m x - β * W x ≤ barU x := fun x ↦ by
      have hmx : (T (U m) - U m) x ≤ rhs x := hm x
      have hkx := mul_le_mul_of_nonneg_left hmx (one_sub_ancBeta_nonneg γ (m + 1))
      have hu := hUx x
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
    have hTU : (T (U (m + 1)) - U (m + 1)) x ≤ ((γ • P_new) barU - β • d - (1 - β) • ε m) x := by
      have h1 := hstep_new x; have hu := hUx x
      simp only [d, smul_apply, BoundedBorelMap.sub_apply,
        BoundedBorelMap.smul_apply, smul_eq_mul] at h1 ⊢
      linarith
    let Q := γ • P_new
    have hQ_eq : ∀ v : BoundedBorelMap X ℝ, Q v = L' (m + 1) v := fun v ↦ by simp [Q, L', P']
    have hP'_lt {i} (hi : i ≤ m) : P' i = P i := by simp [P', show i ≠ m + 1 by omega]
    have hL'_lt (i) : revCompLM L' i m = revCompLM L i m := by
      have hfn : (fun l ↦ (γ • P' l).toLinearMap) =
          fun l ↦ if l = m + 1 then (γ • P_new).toLinearMap else L l := by
        ext l v; by_cases hl : l = m + 1 <;> simp [P', L, hl]
      change revCompLM (fun l ↦ (γ • P' l).toLinearMap) i m = _
      rw [hfn, revCompLM_update_gt L _ (Nat.lt_succ_self m)]
    have hsum_clean :
        (1 - β) • (∑ i ∈ Finset.Icc 1 m,
          Q ((ancCoeff γ i * ancProd γ (i + 1) m) • revCompLM L i m d)) =
          ∑ i ∈ Finset.Icc 1 m,
            (ancCoeff γ i * ancProd γ (i + 1) (m + 1)) • revCompLM L' i (m + 1) d := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [map_smul, smul_smul, hQ_eq, ← hL'_lt i, revCompLM_succ L' (by omega),
        LinearMap.comp_apply, ancProd_succ γ (by omega)]
      congr 1; change (1 - β) * (ancCoeff γ i * ancProd γ (i + 1) m) = _; ring
    have htop_clean : (ancCoeff γ (m + 1) * ancProd γ (m + 2) (m + 1)) •
        revCompLM L' (m + 1) (m + 1) d = β • Q d - ((1 - β) * ancBeta γ m) • Q d := by
      rw [ancProd_of_lt (by omega), mul_one, ancCoeff_def, Nat.add_sub_cancel, revCompLM_self,
        ← hQ_eq d]
      ext y; simp only [β, BoundedBorelMap.sub_apply, BoundedBorelMap.smul_apply, smul_eq_mul]; ring
    have htail_clean : (1 - β) • Q (ancProd γ 1 m • revCompLM L 0 m d) =
        ancProd γ 1 (m + 1) • revCompLM L' 0 (m + 1) d := by
      rw [map_smul, smul_smul, hQ_eq, ← hL'_lt 0, revCompLM_succ L' (Nat.zero_le _),
        LinearMap.comp_apply, ancProd_succ γ (by omega)]
    have hQ_clean : Q rhs_clean =
        (∑ i ∈ Finset.Icc 1 m, Q ((ancCoeff γ i * ancProd γ (i + 1) m) • revCompLM L i m d)) -
          Q (ancBeta γ m • d) + Q (ancProd γ 1 m • revCompLM L 0 m d) := by
      dsimp only [rhs_clean]; rw [map_add, map_sub, map_sum]
    have heq_clean : Q (β • d + (1 - β) • rhs_clean) - β • d =
        (∑ i ∈ Finset.Icc 1 (m + 1),
          (ancCoeff γ i * ancProd γ (i + 1) (m + 1)) • revCompLM L' i (m + 1) d) -
          β • d + ancProd γ 1 (m + 1) • revCompLM L' 0 (m + 1) d := by
      rw [map_add, map_smul, map_smul, hQ_clean, smul_add, smul_sub, hsum_clean,
        Finset.sum_Icc_succ_top (show 1 ≤ m + 1 by omega), htop_clean, htail_clean, map_smul,
        smul_smul]
      abel
    have hsum_err : (1 - β) • Q rhs_err = ∑ i ∈ Finset.Icc 1 m, ancProd γ i (m + 1) •
        revCompLM L' (i + 1) (m + 1) (ε (i - 1) - (γ • P' i) (ε (i - 1))) := by
      dsimp only [rhs_err]; rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
      rw [map_smul, smul_smul, hQ_eq, ← hL'_lt (i + 1), ← hP'_lt hi.2,
        ← ancProd_succ γ (by omega), revCompLM_succ L' (by omega), LinearMap.comp_apply]
    have htop_err : (1 - β) • ε m - (1 - β) • Q (ε m) = ancProd γ (m + 1) (m + 1) •
        revCompLM L' (m + 2) (m + 1) (ε (m + 1 - 1) - (γ • P' (m + 1)) (ε (m + 1 - 1))) := by
      rw [ancProd_self, revCompLM_of_lt L' (by omega), LinearMap.id_apply, Nat.add_sub_cancel,
        show P' (m + 1) = P_new by simp [P'], smul_sub]
    have heq_alg : Q barU - β • d - (1 - β) • ε m =
        (∑ i ∈ Finset.Icc 1 (m + 1),
          (ancCoeff γ i * ancProd γ (i + 1) (m + 1)) • revCompLM L' i (m + 1) d) -
          β • d + ancProd γ 1 (m + 1) • revCompLM L' 0 (m + 1) d -
          ∑ i ∈ Finset.Icc 1 (m + 1), ancProd γ i (m + 1) •
            revCompLM L' (i + 1) (m + 1) (ε (i - 1) - (γ • P' i) (ε (i - 1))) := by
      have hsplit_bar :
          barU = (β • d + (1 - β) • rhs_clean) - (1 - β) • rhs_err + (1 - β) • ε m := by
        dsimp only [barU, rhs]; simp only [smul_sub]; abel
      rw [hsplit_bar, map_add, map_sub, map_smul, map_smul, ← heq_clean,
        Finset.sum_Icc_succ_top (show 1 ≤ m + 1 by omega), ← hsum_err, ← htop_err]
      abel
    exact hTU.trans_eq (congrArg (fun u ↦ u x) heq_alg)

private lemma apxAncVI_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → E) (γ : ℝ) (U₀ : E) (ε : ℕ → E) (k : ℕ) :
    apxAncVI (fun f ↦ -T (-f)) γ (-U₀) (-ε) k = -apxAncVI T γ U₀ ε k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [apxAncVI_succ, apxAncVI_succ, ih, neg_neg, Pi.neg_apply, ← neg_add, smul_neg, smul_neg,
      neg_add]

private lemma apxAncVI_lower_abstract {X : Type*} [MeasurableSpace X]
    (T : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ)
    {γ : ℝ} (U₀ W : BoundedBorelMap X ℝ) (ε : ℕ → BoundedBorelMap X ℝ)
    (hstep : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (A B C : BoundedBorelMap X ℝ),
      (∀ x, C x ≤ A x - (1 - α) * B x - α * W x) →
      ∃ P_hat : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ,
        ‖P_hat‖ ≤ 1 ∧ (∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P_hat f x) ∧
        ∀ x, (γ • P_hat C) x ≤ T A x - (1 - α) * T B x - α * W x)
    (k : ℕ) :
    ∃ P_hat : ℕ → (BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ),
      (∀ l, ‖P_hat l‖ ≤ 1) ∧
      (∀ l f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P_hat l f x) ∧
      ∀ x, ((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) •
            revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) i k (U₀ - W)) -
          ancBeta γ k • (U₀ - W) +
          ancProd γ 1 k •
            revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) 0 k (U₀ - W) -
          ∑ i ∈ Finset.Icc 1 k,
            ancProd γ i k •
              revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) (i + 1) k
                (ε (i - 1) - (γ • P_hat i) (ε (i - 1)))) x ≤
        (T (apxAncVI T γ U₀ ε k) - apxAncVI T γ U₀ ε k) x := by
  let T' : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ := fun f ↦ -T (-f)
  have hstep' : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (A B C : BoundedBorelMap X ℝ),
      (∀ x, A x - (1 - α) * B x - α * (-W) x ≤ C x) →
      ∃ P_hat : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ,
        ‖P_hat‖ ≤ 1 ∧ (∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P_hat f x) ∧
        ∀ x, T' A x - (1 - α) * T' B x - α * (-W) x ≤ (γ • P_hat C) x := by
    intro α hα₀ hα₁ A B C hABC
    obtain ⟨P_hat, hnorm, hpos, hP⟩ := hstep α hα₀ hα₁ (-A) (-B) (-C) fun x ↦ by
      have hx := hABC x; simp only [BoundedBorelMap.neg_apply] at hx ⊢; linarith
    refine ⟨P_hat, hnorm, hpos, fun x ↦ ?_⟩
    have hx := hP x
    have hmap : (γ • P_hat (-C)) x = -((γ • P_hat C) x) := by
      rw [map_neg, smul_neg, BoundedBorelMap.neg_apply]
    simp only [T', BoundedBorelMap.neg_apply] at hx hmap ⊢; linarith
  obtain ⟨P_hat, hnorm, hpos, hup⟩ := apxAncVI_upper_abstract T' (-U₀) (-W) (-ε) hstep' k
  refine ⟨P_hat, hnorm, hpos, fun x ↦ ?_⟩
  let L := fun l ↦ (γ • P_hat l).toLinearMap
  have hU' : T' (apxAncVI T' γ (-U₀) (-ε) k) - apxAncVI T' γ (-U₀) (-ε) k =
      -(T (apxAncVI T γ U₀ ε k) - apxAncVI T γ U₀ ε k) := by
    rw [apxAncVI_neg]; simp only [T', neg_neg]; abel
  have herr' : ∑ i ∈ Finset.Icc 1 k, ancProd γ i k • revCompLM L (i + 1) k
        ((-ε) (i - 1) - (γ • P_hat i) ((-ε) (i - 1))) =
      -∑ i ∈ Finset.Icc 1 k, ancProd γ i k •
        revCompLM L (i + 1) k (ε (i - 1) - (γ • P_hat i) (ε (i - 1))) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.neg_apply, map_neg, show -(ε (i - 1)) - -(γ • P_hat i) (ε (i - 1)) =
      -(ε (i - 1) - (γ • P_hat i) (ε (i - 1))) by abel, LinearMap.map_neg, smul_neg]
  have hrhs : (∑ i ∈ Finset.Icc 1 k,
        (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM L i k ((-U₀) - (-W))) -
      ancBeta γ k • ((-U₀) - (-W)) + ancProd γ 1 k • revCompLM L 0 k ((-U₀) - (-W)) -
      ∑ i ∈ Finset.Icc 1 k, ancProd γ i k • revCompLM L (i + 1) k
        ((-ε) (i - 1) - (γ • P_hat i) ((-ε) (i - 1))) =
      -((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM L i k (U₀ - W)) -
        ancBeta γ k • (U₀ - W) + ancProd γ 1 k • revCompLM L 0 k (U₀ - W) -
        ∑ i ∈ Finset.Icc 1 k, ancProd γ i k •
          revCompLM L (i + 1) k (ε (i - 1) - (γ • P_hat i) (ε (i - 1)))) := by
    rw [show (-U₀) - (-W) = -(U₀ - W) by abel, herr']
    simp_rw [LinearMap.map_neg, smul_neg, Finset.sum_neg_distrib]; abel
  have hx := hup x
  rw [hU', hrhs, BoundedBorelMap.neg_apply, BoundedBorelMap.neg_apply] at hx; linarith

/-- Approximate Anchored VI operator residual representations (`lem::Apx-Anc-VI`,
`AnchoredVI.tex:1575–1655`) in $V$-space. -/
theorem lem_Apx_Anc_VI_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hT_inf : ∀ V : BoundedBorelMap S ℝ, Measurable (M.antiOptBellmanVFun γ V))
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V))
    (V₀ : BoundedBorelMap S ℝ) (ε : ℕ → BoundedBorelMap S ℝ) (k : ℕ) :
    let T := fun V ↦ M.optBellmanVOp γ V (hT_sup V)
    let V := apxAncVI T γ V₀ ε
    let V_star := M.optVValue hγ₀.le hγ₁ hT_sup
    let hatV_star := M.antiOptVValue hγ₀.le hγ₁ hT_inf
    (∃ P : ℕ → (BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ),
      (∀ l, ‖P l‖ ≤ 1) ∧
      (∀ l f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P l f s) ∧
      ∀ s, (T (V k) - V k) s ≤
        ((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) •
            revCompLM (fun l ↦ (γ • P l).toLinearMap) i k (V₀ - V_star)) -
          ancBeta γ k • (V₀ - V_star) +
          ancProd γ 1 k •
            revCompLM (fun l ↦ (γ • P l).toLinearMap) 0 k (V₀ - V_star) -
          ∑ i ∈ Finset.Icc 1 k,
            ancProd γ i k •
              revCompLM (fun l ↦ (γ • P l).toLinearMap) (i + 1) k
                (ε (i - 1) - (γ • P i) (ε (i - 1)))) s) ∧
    (∃ P_hat : ℕ → (BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ),
      (∀ l, ‖P_hat l‖ ≤ 1) ∧
      (∀ l f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P_hat l f s) ∧
      ∀ s, ((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) •
            revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) i k (V₀ - hatV_star)) -
          ancBeta γ k • (V₀ - hatV_star) +
          ancProd γ 1 k •
            revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) 0 k (V₀ - hatV_star) -
          ∑ i ∈ Finset.Icc 1 k,
            ancProd γ i k •
              revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) (i + 1) k
                (ε (i - 1) - (γ • P_hat i) (ε (i - 1)))) s ≤
        (T (V k) - V k) s) := by
  intro T V V_star hatV_star
  refine ⟨?_, ?_⟩
  · refine apxAncVI_upper_abstract T V₀ V_star ε (fun α hα₀ hα₁ A B C hABC ↦ ?_) k
    obtain ⟨P, hnorm, hpos, hle⟩ :=
      lem_Anc_VIC_1_1_H1_V M hγ₀ hγ₁.le hα₀ hα₁ A B V_star C hABC
    refine ⟨P, hnorm, hpos, fun s ↦ ?_⟩
    have hVstar : M.optBellmanVFun γ V_star s = V_star s := by
      have hf := DFunLike.congr_fun (M.optBellmanVOp_optVValue hγ₀.le hγ₁ hT_sup) s
      rwa [M.optBellmanVOp_apply] at hf
    simpa only [T, M.optBellmanVOp_apply, hVstar] using hle s
  · refine apxAncVI_lower_abstract T V₀ hatV_star ε (fun α hα₀ hα₁ A B C hABC ↦ ?_) k
    obtain ⟨P_hat, hnorm, hpos, hle⟩ :=
      lem_Anc_VIC_1_1_H2_V M hγ₀.le hγ₁.le hα₀ hα₁ A B hatV_star C hABC
    refine ⟨P_hat, hnorm, hpos, fun s ↦ ?_⟩
    have hVhat : M.antiOptBellmanVFun γ hatV_star s = hatV_star s := by
      have hf := DFunLike.congr_fun (M.antiOptBellmanVOp_antiOptVValue hγ₀.le hγ₁ hT_inf) s
      rwa [M.antiOptBellmanVOp_apply] at hf
    simpa only [T, M.optBellmanVOp_apply, hVhat] using hle s

/-- Approximate Anchored VI operator residual representations (`lem::Apx-Anc-VI`,
`AnchoredVI.tex:1575–1655`) in $Q$-space. -/
theorem lem_Apx_Anc_VI_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hQ_inf : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨅ a' : A, Q (s', a')))
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    (Q₀ : BoundedBorelMap (S × A) ℝ) (ε : ℕ → BoundedBorelMap (S × A) ℝ) (k : ℕ) :
    let T := fun Q ↦ M.optBellmanQOp γ Q (hQ_sup Q)
    let Q := apxAncVI T γ Q₀ ε
    let Q_star := M.optQValue hγ₀.le hγ₁ hQ_sup
    let hatQ_star := M.antiOptQValue hγ₀.le hγ₁ hQ_inf
    (∃ P : ℕ → (BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ),
      (∀ l, ‖P l‖ ≤ 1) ∧
      (∀ l f, (∀ sa, 0 ≤ f sa) → ∀ sa, 0 ≤ P l f sa) ∧
      ∀ sa, (T (Q k) - Q k) sa ≤
        ((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) •
            revCompLM (fun l ↦ (γ • P l).toLinearMap) i k (Q₀ - Q_star)) -
          ancBeta γ k • (Q₀ - Q_star) +
          ancProd γ 1 k •
            revCompLM (fun l ↦ (γ • P l).toLinearMap) 0 k (Q₀ - Q_star) -
          ∑ i ∈ Finset.Icc 1 k,
            ancProd γ i k •
              revCompLM (fun l ↦ (γ • P l).toLinearMap) (i + 1) k
                (ε (i - 1) - (γ • P i) (ε (i - 1)))) sa) ∧
    (∃ P_hat : ℕ → (BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ),
      (∀ l, ‖P_hat l‖ ≤ 1) ∧
      (∀ l f, (∀ sa, 0 ≤ f sa) → ∀ sa, 0 ≤ P_hat l f sa) ∧
      ∀ sa, ((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) •
            revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) i k (Q₀ - hatQ_star)) -
          ancBeta γ k • (Q₀ - hatQ_star) +
          ancProd γ 1 k •
            revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) 0 k (Q₀ - hatQ_star) -
          ∑ i ∈ Finset.Icc 1 k,
            ancProd γ i k •
              revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) (i + 1) k
                (ε (i - 1) - (γ • P_hat i) (ε (i - 1)))) sa ≤
        (T (Q k) - Q k) sa) := by
  intro T Q Q_star hatQ_star
  refine ⟨?_, ?_⟩
  · refine apxAncVI_upper_abstract T Q₀ Q_star ε (fun α hα₀ hα₁ Q₁ Q₂ C hABC ↦ ?_) k
    obtain ⟨P, hnorm, hpos, hle⟩ := lem_Anc_VIC_1_1_H1_Q M hγ₀ hγ₁.le hα₀ hα₁ Q₁ Q₂ Q_star C
      (hQ_sup Q₁) (hQ_sup Q₂) (hQ_sup Q_star) hABC
    refine ⟨P, hnorm, hpos, fun sa ↦ ?_⟩
    have hQstar : M.optBellmanQFun γ Q_star sa = Q_star sa := by
      have hf := DFunLike.congr_fun (M.optBellmanQOp_optQValue hγ₀.le hγ₁ hQ_sup) sa
      rwa [M.optBellmanQOp_eq_fun] at hf
    simpa only [T, M.optBellmanQOp_eq_fun, hQstar] using hle sa
  · refine apxAncVI_lower_abstract T Q₀ hatQ_star ε (fun α hα₀ hα₁ Q₁ Q₂ C hABC ↦ ?_) k
    obtain ⟨P_hat, hnorm, hpos, hle⟩ := lem_Anc_VIC_1_1_H2_Q M hγ₀.le hγ₁.le hα₀ hα₁ Q₁ Q₂
      hatQ_star C (hQ_sup Q₁) (hQ_sup Q₂) (hQ_inf hatQ_star) hABC
    refine ⟨P_hat, hnorm, hpos, fun sa ↦ ?_⟩
    have hQhat : M.antiOptBellmanQFun γ hatQ_star sa = hatQ_star sa := by
      have hf := DFunLike.congr_fun (M.antiOptBellmanQOp_antiOptQValue hγ₀.le hγ₁ hQ_inf) sa
      rwa [M.antiOptBellmanQOp_eq_fun] at hf
    simpa only [T, M.optBellmanQOp_eq_fun, hQhat] using hle sa

/-! ### Section 3: Monotone-Init Bounds (`lem::Apx-Anc-VI-2`) -/

private lemma sum_bb_apply {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (f : ι → BoundedBorelMap X ℝ) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  simpa only [BoundedBorelMap.evalCLM_apply] using
    map_sum (BoundedBorelMap.evalCLM (X := X) (E := ℝ) x) f s

private lemma revCompLM_nonneg {X : Type*} [MeasurableSpace X]
    (P : ℕ → (BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ))
    (hP : ∀ l f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P l f x)
    {γ : ℝ} (hγ : 0 ≤ γ) (i k : ℕ) {d : BoundedBorelMap X ℝ} (hd : ∀ x, 0 ≤ d x) (x : X) :
    0 ≤ revCompLM (fun l ↦ (γ • P l).toLinearMap) i k d x := by
  let L : ℕ → (BoundedBorelMap X ℝ →ₗ[ℝ] BoundedBorelMap X ℝ) := fun l ↦ (γ • P l).toLinearMap
  induction k generalizing x with
  | zero =>
    by_cases hi : i = 0
    · subst hi
      rw [revCompLM_zero_zero]
      change 0 ≤ (γ • P 0 d) x
      rw [BoundedBorelMap.smul_apply, smul_eq_mul]
      exact mul_nonneg hγ (hP 0 d hd x)
    · rw [revCompLM_of_lt L (by omega), LinearMap.id_apply]; exact hd x
  | succ m ih =>
    by_cases him : i ≤ m + 1
    · rw [revCompLM_succ L him, LinearMap.comp_apply]
      change 0 ≤ (γ • P (m + 1) (revCompLM L i m d)) x
      rw [BoundedBorelMap.smul_apply, smul_eq_mul]
      exact mul_nonneg hγ (hP (m + 1) (revCompLM L i m d) ih x)
    · rw [revCompLM_of_lt L (by omega), LinearMap.id_apply]; exact hd x

private lemma apxAncVI_drop_upper_sum {X : Type*} [MeasurableSpace X]
    (P : ℕ → (BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ))
    (hP : ∀ l f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P l f x)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {d : BoundedBorelMap X ℝ}
    (hd : ∀ x, 0 ≤ d x) (k : ℕ) (x : X) :
    (∑ i ∈ Finset.Icc 1 k,
      (ancCoeff γ i * ancProd γ (i + 1) k) •
        revCompLM (fun l ↦ (γ • P l).toLinearMap) i k d) x ≤ 0 := by
  rw [sum_bb_apply]
  refine Finset.sum_nonpos fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [BoundedBorelMap.smul_apply, smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (ancCoeff_nonpos hγ₀ hγ₁ hi.1) (ancProd_nonneg γ (i + 1) k))
    (revCompLM_nonneg P hP hγ₀.le i k hd x)

private lemma apxAncVI_tail_nonneg {X : Type*} [MeasurableSpace X]
    (P : ℕ → (BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ))
    (hP : ∀ l f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P l f x)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {d : BoundedBorelMap X ℝ} (hd : ∀ x, 0 ≤ d x) (k : ℕ) (x : X) :
    0 ≤ (ancProd γ 1 k • revCompLM (fun l ↦ (γ • P l).toLinearMap) 0 k d) x := by
  rw [BoundedBorelMap.smul_apply, smul_eq_mul]
  exact mul_nonneg (ancProd_nonneg γ 1 k) (revCompLM_nonneg P hP hγ₀ 0 k hd x)

/-- Approximate Anchored VI residual bounds under monotone initialization $T^\star V_0 \le V_0$
(`lem::Apx-Anc-VI-2`, `AnchoredVI.tex:1693–1765`) in $V$-space, deduced directly from
`lem_Apx_Anc_VI_V`. -/
theorem lem_Apx_Anc_VI_2_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hT_inf : ∀ V : BoundedBorelMap S ℝ, Measurable (M.antiOptBellmanVFun γ V))
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V))
    {V₀ : BoundedBorelMap S ℝ} (hinit : ∀ s, M.optBellmanVFun γ V₀ s ≤ V₀ s)
    (ε : ℕ → BoundedBorelMap S ℝ) (k : ℕ) :
    let T := fun V ↦ M.optBellmanVOp γ V (hT_sup V)
    let V := apxAncVI T γ V₀ ε
    let V_star := M.optVValue hγ₀.le hγ₁ hT_sup
    let hatV_star := M.antiOptVValue hγ₀.le hγ₁ hT_inf
    (∃ P : ℕ → (BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ),
      (∀ l, ‖P l‖ ≤ 1) ∧
      (∀ l f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P l f s) ∧
      ∀ s, (T (V k) - V k) s ≤
        (ancProd γ 1 k • revCompLM (fun l ↦ (γ • P l).toLinearMap) 0 k (V₀ - V_star) -
          ancBeta γ k • (V₀ - V_star) -
          ∑ i ∈ Finset.Icc 1 k,
            ancProd γ i k •
              revCompLM (fun l ↦ (γ • P l).toLinearMap) (i + 1) k
                (ε (i - 1) - (γ • P i) (ε (i - 1)))) s) ∧
    (∃ P_hat : ℕ → (BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ),
      (∀ l, ‖P_hat l‖ ≤ 1) ∧
      (∀ l f, (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P_hat l f s) ∧
      ∀ s, ((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) •
            revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) i k (V₀ - hatV_star)) -
          ancBeta γ k • (V₀ - hatV_star) -
          ∑ i ∈ Finset.Icc 1 k,
            ancProd γ i k •
              revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) (i + 1) k
                (ε (i - 1) - (γ • P_hat i) (ε (i - 1)))) s ≤
        (T (V k) - V k) s) := by
  intro T V V_star hatV_star
  have hchain := optBellman_V_init_ge M hγ₀ hγ₁ hT_sup hinit
  have hdiff_star : ∀ s, 0 ≤ (V₀ - V_star) s := fun s ↦ by
    have h0 := (hchain.2 0 s).2.2.2; rw [ancVI_zero] at h0; rw [BoundedBorelMap.sub_apply]; linarith
  have hdiff_hat : ∀ s, 0 ≤ (V₀ - hatV_star) s := fun s ↦ by
    have hanti := antiOptVValue_le_optVValue M hγ₀ hγ₁ hT_inf hT_sup s
    have h0 := hdiff_star s; rw [BoundedBorelMap.sub_apply] at h0 ⊢; linarith
  obtain ⟨⟨P, hPn, hPp, hup⟩, ⟨P_hat, hPhn, hPhp, hlow⟩⟩ :=
    lem_Apx_Anc_VI_V M hγ₀ hγ₁ hT_inf hT_sup V₀ ε k
  refine ⟨⟨P, hPn, hPp, fun s ↦ ?_⟩, ⟨P_hat, hPhn, hPhp, fun s ↦ ?_⟩⟩
  · have := apxAncVI_drop_upper_sum P hPp hγ₀ hγ₁.le hdiff_star k s
    have hs := hup s
    simp only [BoundedBorelMap.add_apply, BoundedBorelMap.sub_apply] at hs ⊢; linarith
  · have := apxAncVI_tail_nonneg P_hat hPhp hγ₀.le hdiff_hat k s
    have hs := hlow s
    simp only [BoundedBorelMap.add_apply, BoundedBorelMap.sub_apply] at hs ⊢; linarith

/-- Approximate Anchored VI residual bounds under monotone initialization $T^\star Q_0 \le Q_0$
(`lem::Apx-Anc-VI-2`, `AnchoredVI.tex:1693–1765`) in $Q$-space, deduced directly from
`lem_Apx_Anc_VI_Q`. -/
theorem lem_Apx_Anc_VI_2_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hQ_inf : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨅ a' : A, Q (s', a')))
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    {Q₀ : BoundedBorelMap (S × A) ℝ} (hinit : ∀ sa, M.optBellmanQFun γ Q₀ sa ≤ Q₀ sa)
    (ε : ℕ → BoundedBorelMap (S × A) ℝ) (k : ℕ) :
    let T := fun Q ↦ M.optBellmanQOp γ Q (hQ_sup Q)
    let Q := apxAncVI T γ Q₀ ε
    let Q_star := M.optQValue hγ₀.le hγ₁ hQ_sup
    let hatQ_star := M.antiOptQValue hγ₀.le hγ₁ hQ_inf
    (∃ P : ℕ → (BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ),
      (∀ l, ‖P l‖ ≤ 1) ∧
      (∀ l f, (∀ sa, 0 ≤ f sa) → ∀ sa, 0 ≤ P l f sa) ∧
      ∀ sa, (T (Q k) - Q k) sa ≤
        (ancProd γ 1 k • revCompLM (fun l ↦ (γ • P l).toLinearMap) 0 k (Q₀ - Q_star) -
          ancBeta γ k • (Q₀ - Q_star) -
          ∑ i ∈ Finset.Icc 1 k,
            ancProd γ i k •
              revCompLM (fun l ↦ (γ • P l).toLinearMap) (i + 1) k
                (ε (i - 1) - (γ • P i) (ε (i - 1)))) sa) ∧
    (∃ P_hat : ℕ → (BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ),
      (∀ l, ‖P_hat l‖ ≤ 1) ∧
      (∀ l f, (∀ sa, 0 ≤ f sa) → ∀ sa, 0 ≤ P_hat l f sa) ∧
      ∀ sa, ((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) •
            revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) i k (Q₀ - hatQ_star)) -
          ancBeta γ k • (Q₀ - hatQ_star) -
          ∑ i ∈ Finset.Icc 1 k,
            ancProd γ i k •
              revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) (i + 1) k
                (ε (i - 1) - (γ • P_hat i) (ε (i - 1)))) sa ≤
        (T (Q k) - Q k) sa) := by
  intro T Q Q_star hatQ_star
  have hchain := optBellman_Q_init_ge M hγ₀ hγ₁ hQ_sup hinit
  have hdiff_star : ∀ sa, 0 ≤ (Q₀ - Q_star) sa := fun sa ↦ by
    have h0 := (hchain.2 0 sa).2.2.2; rw [ancVI_zero] at h0; rw [BoundedBorelMap.sub_apply]
    linarith
  have hdiff_hat : ∀ sa, 0 ≤ (Q₀ - hatQ_star) sa := fun sa ↦ by
    have hanti := antiOptQValue_le_optQValue M hγ₀ hγ₁ hQ_inf hQ_sup sa
    have h0 := hdiff_star sa; rw [BoundedBorelMap.sub_apply] at h0 ⊢; linarith
  obtain ⟨⟨P, hPn, hPp, hup⟩, ⟨P_hat, hPhn, hPhp, hlow⟩⟩ :=
    lem_Apx_Anc_VI_Q M hγ₀ hγ₁ hQ_inf hQ_sup Q₀ ε k
  refine ⟨⟨P, hPn, hPp, fun sa ↦ ?_⟩, ⟨P_hat, hPhn, hPhp, fun sa ↦ ?_⟩⟩
  · have := apxAncVI_drop_upper_sum P hPp hγ₀ hγ₁.le hdiff_star k sa
    have hsa := hup sa
    simp only [BoundedBorelMap.add_apply, BoundedBorelMap.sub_apply] at hsa ⊢; linarith
  · have := apxAncVI_tail_nonneg P_hat hPhp hγ₀.le hdiff_hat k sa
    have hsa := hlow sa
    simp only [BoundedBorelMap.add_apply, BoundedBorelMap.sub_apply] at hsa ⊢; linarith

/-! ### Section 4: Norm Bounds and `thm::Apx-Anc-VI` -/

private lemma norm_smul_clm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ‖P‖ ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ) (v : E) : ‖(γ • P) v‖ ≤ γ * ‖v‖ := by
  rw [smul_apply, norm_smul, Real.norm_of_nonneg hγ]
  exact mul_le_mul_of_nonneg_left
    ((P.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hP)) hγ

/-- Norm bound for the approximate-evaluation error sum in `lem::Apx-Anc-VI` and
`lem::Apx-Anc-VI-2` (`AnchoredVI.tex:1661–1662`), valid for `0 < γ < 1` and `1 ≤ k`. -/
lemma norm_apxAncVI_err_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℕ → (E →L[ℝ] E)) (hP : ∀ l, ‖P l‖ ≤ 1) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ε : ℕ → E) (k : ℕ) (hk : 1 ≤ k) :
    ‖∑ i ∈ Finset.Icc 1 k,
        ancProd γ i k •
          revCompLM (fun l ↦ (γ • P l).toLinearMap) (i + 1) k
            (ε (i - 1) - (γ • P i) (ε (i - 1)))‖ ≤
      apxErrCoeff γ k *
        Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega))
          (fun i ↦ ‖ε i‖) := by
  let L : ℕ → (E →ₗ[ℝ] E) := fun l ↦ (γ • P l).toLinearMap
  let errMax := Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega))
    (fun i ↦ ‖ε i‖)
  calc ‖∑ i ∈ Finset.Icc 1 k,
          ancProd γ i k • revCompLM L (i + 1) k (ε (i - 1) - (γ • P i) (ε (i - 1)))‖
      ≤ ∑ i ∈ Finset.Icc 1 k,
          ‖ancProd γ i k • revCompLM L (i + 1) k (ε (i - 1) - (γ • P i) (ε (i - 1)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.Icc 1 k, ((1 + γ) * errMax) * (ancProd γ i k * γ ^ (k - i)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        rw [norm_smul, Real.norm_of_nonneg (ancProd_nonneg γ i k)]
        have hrc := norm_revCompLM_apply_le L hγ₀.le (i := i + 1) (k := k)
          (fun l _ v ↦ norm_smul_clm_le (P l) (hP l) hγ₀.le v) (ε (i - 1) - (γ • P i) (ε (i - 1)))
        rw [show k + 1 - (i + 1) = k - i by omega] at hrc
        have herr_i : ‖ε (i - 1) - (γ • P i) (ε (i - 1))‖ ≤ (1 + γ) * errMax := by
          have hP_i := norm_smul_clm_le (P i) (hP i) hγ₀.le (ε (i - 1))
          have hle : ‖ε (i - 1)‖ ≤ errMax :=
            Finset.le_sup' (fun j ↦ ‖ε j‖) (Finset.mem_range.mpr (by omega))
          calc ‖ε (i - 1) - (γ • P i) (ε (i - 1))‖
              ≤ ‖ε (i - 1)‖ + ‖(γ • P i) (ε (i - 1))‖ := norm_sub_le _ _
            _ ≤ (1 + γ) * errMax := by nlinarith [norm_nonneg (ε (i - 1))]
        calc ancProd γ i k * ‖revCompLM L (i + 1) k (ε (i - 1) - (γ • P i) (ε (i - 1)))‖
            ≤ ancProd γ i k * (γ ^ (k - i) * ((1 + γ) * errMax)) :=
              mul_le_mul_of_nonneg_left (hrc.trans (mul_le_mul_of_nonneg_left herr_i
                (pow_nonneg hγ₀.le _))) (ancProd_nonneg γ i k)
          _ = ((1 + γ) * errMax) * (ancProd γ i k * γ ^ (k - i)) := by ring
    _ = ((1 + γ) * ∑ i ∈ Finset.Icc 1 k, ancProd γ i k * γ ^ (k - i)) * errMax := by
        rw [← Finset.mul_sum]; ring
    _ = apxErrCoeff γ k * errMax := by rw [apxErrCoeff_eq_sum hγ₀ hγ₁ k]

private lemma norm_sub_le_max_of_nonneg {X : Type*} [MeasurableSpace X]
    {A B : BoundedBorelMap X ℝ} (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x) :
    ‖A - B‖ ≤ max ‖A‖ ‖B‖ := by
  have h1 : ∀ x, (-B) x ≤ (A - B) x := fun x ↦ by
    rw [BoundedBorelMap.neg_apply, BoundedBorelMap.sub_apply]; linarith [hA x]
  have h2 : ∀ x, (A - B) x ≤ A x := fun x ↦ by
    rw [BoundedBorelMap.sub_apply]; linarith [hB x]
  exact (norm_le_max_of_le_of_le h1 h2).trans_eq (by rw [norm_neg, max_comm])

private lemma norm_le_of_nonneg_le {X : Type*} [MeasurableSpace X]
    {f g : BoundedBorelMap X ℝ} (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) : ‖f‖ ≤ ‖g‖ := by
  refine (BoundedBorelMap.norm_le (norm_nonneg g)).2 fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hf x)]
  have hg := g.norm_coe_le_norm x; rw [Real.norm_eq_abs] at hg
  exact (hfg x).trans ((le_abs_self (g x)).trans hg)

private lemma thm_Apx_Anc_VI_rate1_of_witnesses {X : Type*} [MeasurableSpace X]
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {res U₀ W hatW : BoundedBorelMap X ℝ} {ε : ℕ → BoundedBorelMap X ℝ} {k : ℕ} (hk : 1 ≤ k)
    (P P_hat : ℕ → (BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ))
    (hPn : ∀ l, ‖P l‖ ≤ 1) (hPhn : ∀ l, ‖P_hat l‖ ≤ 1)
    (hup : ∀ x, res x ≤ ((∑ i ∈ Finset.Icc 1 k, (ancCoeff γ i * ancProd γ (i + 1) k) •
        revCompLM (fun l ↦ (γ • P l).toLinearMap) i k (U₀ - W)) - ancBeta γ k • (U₀ - W) +
        ancProd γ 1 k • revCompLM (fun l ↦ (γ • P l).toLinearMap) 0 k (U₀ - W) -
        ∑ i ∈ Finset.Icc 1 k, ancProd γ i k • revCompLM (fun l ↦ (γ • P l).toLinearMap)
          (i + 1) k (ε (i - 1) - (γ • P i) (ε (i - 1)))) x)
    (hlow : ∀ x, ((∑ i ∈ Finset.Icc 1 k, (ancCoeff γ i * ancProd γ (i + 1) k) •
        revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) i k (U₀ - hatW)) -
        ancBeta γ k • (U₀ - hatW) + ancProd γ 1 k •
        revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) 0 k (U₀ - hatW) -
        ∑ i ∈ Finset.Icc 1 k, ancProd γ i k • revCompLM (fun l ↦ (γ • P_hat l).toLinearMap)
          (i + 1) k (ε (i - 1) - (γ • P_hat i) (ε (i - 1)))) x ≤ res x) :
    ‖res‖ ≤ rateCoeff₁ γ k * max ‖U₀ - W‖ ‖U₀ - hatW‖ + apxErrCoeff γ k *
      Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega)) (fun i ↦ ‖ε i‖) := by
  let errMax := Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega))
    (fun i ↦ ‖ε i‖)
  have hB2 : ‖_‖ ≤ rateCoeff₁ γ k * ‖U₀ - W‖ + apxErrCoeff γ k * errMax :=
    (norm_sub_le _ _).trans (add_le_add (norm_ancVIC_full_le P hPn hγ₀ hγ₁ (U₀ - W) k)
      (norm_apxAncVI_err_le P hPn hγ₀ hγ₁ ε k hk))
  have hB1 : ‖_‖ ≤ rateCoeff₁ γ k * ‖U₀ - hatW‖ + apxErrCoeff γ k * errMax :=
    (norm_sub_le _ _).trans (add_le_add (norm_ancVIC_full_le P_hat hPhn hγ₀ hγ₁ (U₀ - hatW) k)
      (norm_apxAncVI_err_le P_hat hPhn hγ₀ hγ₁ ε k hk))
  have hs := (norm_le_max_of_le_of_le hlow hup).trans (max_le_max hB1 hB2)
  simpa only [max_add_add_right, mul_max_of_nonneg _ _ (rateCoeff₁_nonneg hγ₀.le hγ₁ k),
    max_comm] using hs

/-- First convergence rate (`thm::Apx-Anc-VI`, `AnchoredVI.tex:661–668, 1657–1672`), $V$-space
Bellman optimality operator: for `0 < γ < 1` and `1 ≤ k`,
`‖T* (V k) - V k‖ ≤ rateCoeff₁ γ k * max ‖V₀ - V*‖ ‖V₀ - hatV*‖ + apxErrCoeff γ k * errMax`. -/
theorem thm_Apx_Anc_VI_rate1_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hT_inf : ∀ V : BoundedBorelMap S ℝ, Measurable (M.antiOptBellmanVFun γ V))
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V))
    (V₀ : BoundedBorelMap S ℝ) (ε : ℕ → BoundedBorelMap S ℝ) (k : ℕ) (hk : 1 ≤ k) :
    let T := fun V ↦ M.optBellmanVOp γ V (hT_sup V)
    let V := apxAncVI T γ V₀ ε
    let V_star := M.optVValue hγ₀.le hγ₁ hT_sup
    let hatV_star := M.antiOptVValue hγ₀.le hγ₁ hT_inf
    ‖T (V k) - V k‖ ≤
      rateCoeff₁ γ k * max ‖V₀ - V_star‖ ‖V₀ - hatV_star‖ +
        apxErrCoeff γ k *
          Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega))
            (fun i ↦ ‖ε i‖) := by
  intro T V V_star hatV_star
  obtain ⟨⟨P, hPn, _, hup⟩, ⟨P_hat, hPhn, _, hlow⟩⟩ :=
    lem_Apx_Anc_VI_V M hγ₀ hγ₁ hT_inf hT_sup V₀ ε k
  exact thm_Apx_Anc_VI_rate1_of_witnesses hγ₀ hγ₁ hk P P_hat hPn hPhn hup hlow

/-- First convergence rate (`thm::Apx-Anc-VI`, `AnchoredVI.tex:661–668, 1657–1672`), $Q$-space
Bellman optimality operator: for `0 < γ < 1` and `1 ≤ k`,
`‖T* (Q k) - Q k‖ ≤ rateCoeff₁ γ k * max ‖Q₀ - Q*‖ ‖Q₀ - hatQ*‖ + apxErrCoeff γ k * errMax`. -/
theorem thm_Apx_Anc_VI_rate1_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hQ_inf : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨅ a' : A, Q (s', a')))
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    (Q₀ : BoundedBorelMap (S × A) ℝ) (ε : ℕ → BoundedBorelMap (S × A) ℝ) (k : ℕ) (hk : 1 ≤ k) :
    let T := fun Q ↦ M.optBellmanQOp γ Q (hQ_sup Q)
    let Q := apxAncVI T γ Q₀ ε
    let Q_star := M.optQValue hγ₀.le hγ₁ hQ_sup
    let hatQ_star := M.antiOptQValue hγ₀.le hγ₁ hQ_inf
    ‖T (Q k) - Q k‖ ≤
      rateCoeff₁ γ k * max ‖Q₀ - Q_star‖ ‖Q₀ - hatQ_star‖ +
        apxErrCoeff γ k *
          Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega))
            (fun i ↦ ‖ε i‖) := by
  intro T Q Q_star hatQ_star
  obtain ⟨⟨P, hPn, _, hup⟩, ⟨P_hat, hPhn, _, hlow⟩⟩ :=
    lem_Apx_Anc_VI_Q M hγ₀ hγ₁ hQ_inf hQ_sup Q₀ ε k
  exact thm_Apx_Anc_VI_rate1_of_witnesses hγ₀ hγ₁ hk P P_hat hPn hPhn hup hlow

private lemma thm_Apx_Anc_VI_rate2_of_witnesses {X : Type*} [MeasurableSpace X]
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {res U₀ W hatW : BoundedBorelMap X ℝ} {ε : ℕ → BoundedBorelMap X ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hdiff_star : ∀ x, 0 ≤ (U₀ - W) x) (hhat_le : ∀ x, hatW x ≤ W x)
    (P P_hat : ℕ → (BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ))
    (hPn : ∀ l, ‖P l‖ ≤ 1) (hPp : ∀ l f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P l f x)
    (hPhn : ∀ l, ‖P_hat l‖ ≤ 1)
    (hup : ∀ x, res x ≤ (ancProd γ 1 k • revCompLM (fun l ↦ (γ • P l).toLinearMap) 0 k (U₀ - W) -
        ancBeta γ k • (U₀ - W) - ∑ i ∈ Finset.Icc 1 k, ancProd γ i k •
          revCompLM (fun l ↦ (γ • P l).toLinearMap) (i + 1) k
            (ε (i - 1) - (γ • P i) (ε (i - 1)))) x)
    (hlow : ∀ x, ((∑ i ∈ Finset.Icc 1 k, (ancCoeff γ i * ancProd γ (i + 1) k) •
        revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) i k (U₀ - hatW)) -
        ancBeta γ k • (U₀ - hatW) - ∑ i ∈ Finset.Icc 1 k, ancProd γ i k •
          revCompLM (fun l ↦ (γ • P_hat l).toLinearMap) (i + 1) k
            (ε (i - 1) - (γ • P_hat i) (ε (i - 1)))) x ≤ res x) :
    ‖res‖ ≤ rateCoeff₂ γ k * ‖U₀ - hatW‖ + apxErrCoeff γ k *
      Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega)) (fun i ↦ ‖ε i‖) := by
  let errMax := Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega))
    (fun i ↦ ‖ε i‖)
  have hnorm_le : ‖U₀ - W‖ ≤ ‖U₀ - hatW‖ :=
    norm_le_of_nonneg_le hdiff_star fun x ↦ by
      rw [BoundedBorelMap.sub_apply, BoundedBorelMap.sub_apply]; linarith [hhat_le x]
  let A_P := ancProd γ 1 k • revCompLM (fun l ↦ (γ • P l).toLinearMap) 0 k (U₀ - W)
  let B_P := ancBeta γ k • (U₀ - W)
  have hA_nn : ∀ x, 0 ≤ A_P x := fun x ↦ by
    rw [BoundedBorelMap.smul_apply, smul_eq_mul]
    exact mul_nonneg (ancProd_nonneg γ 1 k) (revCompLM_nonneg P hPp hγ₀.le 0 k hdiff_star x)
  have hB_nn : ∀ x, 0 ≤ B_P x := fun x ↦ by
    rw [BoundedBorelMap.smul_apply, smul_eq_mul]
    exact mul_nonneg (ancBeta_pos γ k).le (hdiff_star x)
  have hA_norm : ‖A_P‖ ≤ (γ ^ (k + 1) * ancProd γ 1 k) * ‖U₀ - W‖ := by
    rw [norm_smul, Real.norm_of_nonneg (ancProd_nonneg γ 1 k)]
    have hrc := norm_revCompLM_apply_le (fun l ↦ (γ • P l).toLinearMap) hγ₀.le (i := 0) (k := k)
      (fun l _ v ↦ norm_smul_clm_le (P l) (hPn l) hγ₀.le v) (U₀ - W)
    rw [show k + 1 - 0 = k + 1 by omega] at hrc
    exact (mul_le_mul_of_nonneg_left hrc (ancProd_nonneg γ 1 k)).trans_eq (by ring)
  have hB_norm : ‖B_P‖ = ancBeta γ k * ‖U₀ - W‖ := by
    rw [norm_smul, Real.norm_of_nonneg (ancBeta_pos γ k).le]
  have hAB_norm : ‖A_P - B_P‖ ≤ rateCoeff₂ γ k * ‖U₀ - hatW‖ := by
    calc ‖A_P - B_P‖
        ≤ max ‖A_P‖ ‖B_P‖ := norm_sub_le_max_of_nonneg hA_nn hB_nn
      _ ≤ max ((γ ^ (k + 1) * ancProd γ 1 k) * ‖U₀ - W‖) (ancBeta γ k * ‖U₀ - W‖) :=
          max_le_max hA_norm hB_norm.le
      _ = max (γ ^ (k + 1) * ancProd γ 1 k) (ancBeta γ k) * ‖U₀ - W‖ := by
          rw [← max_mul_of_nonneg _ _ (norm_nonneg _)]
      _ ≤ rateCoeff₂ γ k * ‖U₀ - hatW‖ :=
          mul_le_mul (max_tail_ancBeta_le_rateCoeff₂ hγ₀ hγ₁ hk) hnorm_le
            (norm_nonneg _) (rateCoeff₂_nonneg hγ₀.le hγ₁ k)
  have hB2 : ‖_‖ ≤ rateCoeff₂ γ k * ‖U₀ - hatW‖ + apxErrCoeff γ k * errMax :=
    (norm_sub_le (A_P - B_P) _).trans
      (add_le_add hAB_norm (norm_apxAncVI_err_le P hPn hγ₀ hγ₁ ε k hk))
  have hB1 : ‖_‖ ≤ rateCoeff₂ γ k * ‖U₀ - hatW‖ + apxErrCoeff γ k * errMax :=
    (norm_sub_le _ _).trans (add_le_add (norm_ancVIC_prefix_le P_hat hPhn hγ₀ hγ₁ (U₀ - hatW) k)
      (norm_apxAncVI_err_le P_hat hPhn hγ₀ hγ₁ ε k hk))
  exact (norm_le_max_of_le_of_le hlow hup).trans (max_le hB1 hB2)

/-- Second convergence rate (`thm::Apx-Anc-VI`, `AnchoredVI.tex:669–672, 1766–1782`) under
monotone initialization $T^\star V_0 \le V_0$, $V$-space Bellman optimality operator. -/
theorem thm_Apx_Anc_VI_rate2_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hT_inf : ∀ V : BoundedBorelMap S ℝ, Measurable (M.antiOptBellmanVFun γ V))
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V))
    {V₀ : BoundedBorelMap S ℝ} (hinit : ∀ s, M.optBellmanVFun γ V₀ s ≤ V₀ s)
    (ε : ℕ → BoundedBorelMap S ℝ) (k : ℕ) (hk : 1 ≤ k) :
    let T := fun V ↦ M.optBellmanVOp γ V (hT_sup V)
    let V := apxAncVI T γ V₀ ε
    let hatV_star := M.antiOptVValue hγ₀.le hγ₁ hT_inf
    ‖T (V k) - V k‖ ≤
      rateCoeff₂ γ k * ‖V₀ - hatV_star‖ +
        apxErrCoeff γ k *
          Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega))
            (fun i ↦ ‖ε i‖) := by
  intro T V hatV_star
  have hchain := optBellman_V_init_ge M hγ₀ hγ₁ hT_sup hinit
  have hdiff_star : ∀ s, 0 ≤ (V₀ - M.optVValue hγ₀.le hγ₁ hT_sup) s := fun s ↦ by
    have h0 := (hchain.2 0 s).2.2.2; rw [ancVI_zero] at h0; rw [BoundedBorelMap.sub_apply]; linarith
  obtain ⟨⟨P, hPn, hPp, hup⟩, ⟨P_hat, hPhn, _, hlow⟩⟩ :=
    lem_Apx_Anc_VI_2_V M hγ₀ hγ₁ hT_inf hT_sup hinit ε k
  exact thm_Apx_Anc_VI_rate2_of_witnesses hγ₀ hγ₁ hk hdiff_star
    (antiOptVValue_le_optVValue M hγ₀ hγ₁ hT_inf hT_sup) P P_hat hPn hPp hPhn hup hlow

/-- Second convergence rate (`thm::Apx-Anc-VI`, `AnchoredVI.tex:669–672, 1766–1782`) under
monotone initialization $T^\star Q_0 \le Q_0$, $Q$-space Bellman optimality operator. -/
theorem thm_Apx_Anc_VI_rate2_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hQ_inf : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨅ a' : A, Q (s', a')))
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    {Q₀ : BoundedBorelMap (S × A) ℝ} (hinit : ∀ sa, M.optBellmanQFun γ Q₀ sa ≤ Q₀ sa)
    (ε : ℕ → BoundedBorelMap (S × A) ℝ) (k : ℕ) (hk : 1 ≤ k) :
    let T := fun Q ↦ M.optBellmanQOp γ Q (hQ_sup Q)
    let Q := apxAncVI T γ Q₀ ε
    let hatQ_star := M.antiOptQValue hγ₀.le hγ₁ hQ_inf
    ‖T (Q k) - Q k‖ ≤
      rateCoeff₂ γ k * ‖Q₀ - hatQ_star‖ +
        apxErrCoeff γ k *
          Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega))
            (fun i ↦ ‖ε i‖) := by
  intro T Q hatQ_star
  have hchain := optBellman_Q_init_ge M hγ₀ hγ₁ hQ_sup hinit
  have hdiff_star : ∀ sa, 0 ≤ (Q₀ - M.optQValue hγ₀.le hγ₁ hQ_sup) sa := fun sa ↦ by
    have h0 := (hchain.2 0 sa).2.2.2; rw [ancVI_zero] at h0; rw [BoundedBorelMap.sub_apply]
    linarith
  obtain ⟨⟨P, hPn, hPp, hup⟩, ⟨P_hat, hPhn, _, hlow⟩⟩ :=
    lem_Apx_Anc_VI_2_Q M hγ₀ hγ₁ hQ_inf hQ_sup hinit ε k
  exact thm_Apx_Anc_VI_rate2_of_witnesses hγ₀ hγ₁ hk hdiff_star
    (antiOptQValue_le_optQValue M hγ₀ hγ₁ hQ_inf hQ_sup) P P_hat hPn hPp hPhn hup hlow

/-! ### Section 5: Bellman Consistency Analog (`AnchoredVI.tex:681`) -/

/-- Exact abstract affine residual identity for `apxAncVI` on any affine operator
`T u - T v = γ • P (u - v)` with fixed point `T U_star = U_star` (`AnchoredVI.tex:681`),
valid for all `γ : ℝ`. -/
theorem apxAncVIE_identity_abstract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (T : E → E) (γ : ℝ)
    (hT_aff : ∀ u v, T u - T v = γ • P (u - v))
    {U₀ U_star : E} (hfix : T U_star = U_star) (ε : ℕ → E) (k : ℕ) :
    T (apxAncVI T γ U₀ ε k) - apxAncVI T γ U₀ ε k =
      (∑ i ∈ Finset.Icc 1 k,
        (ancCoeff γ i * ancProd γ (i + 1) k) • ((γ • P) ^ (k - i + 1)) (U₀ - U_star)) -
        ancBeta γ k • (U₀ - U_star) +
        ancProd γ 1 k • ((γ • P) ^ (k + 1)) (U₀ - U_star) -
        ∑ i ∈ Finset.Icc 1 k,
          ancProd γ i k • ((γ • P) ^ (k - i)) (ε (i - 1) - (γ • P) (ε (i - 1))) := by
  let Q : E →L[ℝ] E := γ • P
  let d : E := U₀ - U_star
  let U := apxAncVI T γ U₀ ε
  induction k with
  | zero =>
    have hIcc : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    have hprod0 : ancProd γ 1 0 = 1 := ancProd_of_lt (by omega)
    simp only [hIcc, Finset.sum_empty, ancBeta_zero, hprod0, zero_add, pow_one, one_smul,
      zero_sub, sub_zero, apxAncVI_zero]
    calc T U₀ - U₀ = (T U₀ - T U_star) - (U₀ - U_star) := by rw [hfix]; abel
      _ = γ • P (U₀ - U_star) - (U₀ - U_star) := by rw [hT_aff U₀ U_star]
      _ = -(U₀ - U_star) + (γ • P) (U₀ - U_star) := by rw [smul_apply]; abel
  | succ m ih =>
    let β := ancBeta γ (m + 1)
    have hrec : T (U (m + 1)) - U (m + 1) =
        (1 - β) • Q (T (U m) - U m) + β • Q d - β • d + (1 - β) • Q (ε m) - (1 - β) • ε m := by
      have h1 : (1 - β) • T (U (m + 1)) + β • T (U (m + 1)) = T (U (m + 1)) := by
        rw [← add_smul, sub_add_cancel, one_smul]
      have h2 : (1 - β) • U (m + 1) + β • U (m + 1) = U (m + 1) := by
        rw [← add_smul, sub_add_cancel, one_smul]
      have hTlin : T (U (m + 1)) - (1 - β) • T (U m) - β • U_star =
          Q (U (m + 1) - (1 - β) • U m - β • U_star) := by
        calc T (U (m + 1)) - (1 - β) • T (U m) - β • U_star
            = ((1 - β) • T (U (m + 1)) + β • T (U (m + 1))) -
                (1 - β) • T (U m) - β • U_star := by rw [h1]
          _ = (1 - β) • (T (U (m + 1)) - T (U m)) + β • (T (U (m + 1)) - T U_star) := by
              rw [hfix, smul_sub, smul_sub]; abel
          _ = Q ((1 - β) • (U (m + 1) - U m) + β • (U (m + 1) - U_star)) := by
              rw [hT_aff (U (m + 1)) (U m), hT_aff (U (m + 1)) U_star, map_add, map_smul, map_smul]
              rfl
          _ = Q (U (m + 1) - (1 - β) • U m - β • U_star) := by
              congr 1
              calc (1 - β) • (U (m + 1) - U m) + β • (U (m + 1) - U_star)
                  = ((1 - β) • U (m + 1) + β • U (m + 1)) - (1 - β) • U m - β • U_star := by
                    rw [smul_sub, smul_sub]; abel
                _ = U (m + 1) - (1 - β) • U m - β • U_star := by rw [h2]
      have harg : U (m + 1) - (1 - β) • U m - β • U_star =
          β • d + (1 - β) • (T (U m) - U m) + (1 - β) • ε m := by
        change apxAncVI T γ U₀ ε (m + 1) - (1 - β) • U m - β • U_star = _
        rw [apxAncVI_succ]; dsimp only [β, U, d]; simp only [smul_add, smul_sub]; abel
      have htail : (1 - β) • T (U m) + β • U_star - U (m + 1) = -(β • d) - (1 - β) • ε m := by
        change (1 - β) • T (U m) + β • U_star - apxAncVI T γ U₀ ε (m + 1) = _
        rw [apxAncVI_succ]; dsimp only [β, U, d]; simp only [smul_add, smul_sub]; abel
      calc T (U (m + 1)) - U (m + 1)
          = (T (U (m + 1)) - (1 - β) • T (U m) - β • U_star) +
              ((1 - β) • T (U m) + β • U_star - U (m + 1)) := by abel
        _ = Q (β • d + (1 - β) • (T (U m) - U m) + (1 - β) • ε m) +
              (-(β • d) - (1 - β) • ε m) := by rw [hTlin, harg, htail]
        _ = (1 - β) • Q (T (U m) - U m) + β • Q d - β • d + (1 - β) • Q (ε m) -
              (1 - β) • ε m := by
              rw [map_add, map_add, map_smul, map_smul, map_smul]; abel
    rw [hrec, ih, map_sub, map_add, map_sub, map_sum, map_sum]
    simp_rw [map_smul]
    have hsum_clean :
        (1 - β) • (∑ i ∈ Finset.Icc 1 m,
          (ancCoeff γ i * ancProd γ (i + 1) m) • Q ((Q ^ (m - i + 1)) d)) =
          ∑ i ∈ Finset.Icc 1 m,
            (ancCoeff γ i * ancProd γ (i + 1) (m + 1)) • (Q ^ (m + 1 - i + 1)) d := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [smul_smul, show m + 1 - i + 1 = (m - i + 1) + 1 by omega, pow_succ' Q (m - i + 1),
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ancProd_succ γ (by omega)]
      congr 1; change (1 - β) * (ancCoeff γ i * ancProd γ (i + 1) m) = _; ring
    have htop_clean : (ancCoeff γ (m + 1) * ancProd γ (m + 2) (m + 1)) • (Q ^ 1) d =
        β • Q d - ((1 - β) * ancBeta γ m) • Q d := by
      rw [ancProd_of_lt (by omega), mul_one, ancCoeff_def, Nat.add_sub_cancel, pow_one,
        sub_smul, mul_comm (ancBeta γ m) (1 - ancBeta γ (m + 1))]
    have htail_clean : (1 - β) • (ancProd γ 1 m • Q ((Q ^ (m + 1)) d)) =
        ancProd γ 1 (m + 1) • (Q ^ (m + 1 + 1)) d := by
      rw [smul_smul, ← ancProd_succ γ (by omega), pow_succ' Q (m + 1),
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hsum_err : (1 - β) • (∑ i ∈ Finset.Icc 1 m,
          ancProd γ i m • Q ((Q ^ (m - i)) (ε (i - 1) - Q (ε (i - 1))))) =
        ∑ i ∈ Finset.Icc 1 m,
          ancProd γ i (m + 1) • (Q ^ (m + 1 - i)) (ε (i - 1) - Q (ε (i - 1))) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [smul_smul, ← ancProd_succ γ (by omega), show m + 1 - i = (m - i) + 1 by omega,
        pow_succ' Q (m - i), ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hsplit_err : ∑ i ∈ Finset.Icc 1 (m + 1),
          ancProd γ i (m + 1) • (Q ^ (m + 1 - i)) (ε (i - 1) - Q (ε (i - 1))) =
        (∑ i ∈ Finset.Icc 1 m,
          ancProd γ i (m + 1) • (Q ^ (m + 1 - i)) (ε (i - 1) - Q (ε (i - 1)))) +
          ((1 - β) • ε m - (1 - β) • Q (ε m)) := by
      rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero,
        one_apply_eq_self, ancProd_self, Nat.add_sub_cancel, smul_sub]
    rw [smul_sub, smul_add, smul_sub, hsum_clean, Finset.sum_Icc_succ_top (by omega),
      show m + 1 - (m + 1) + 1 = 1 by omega, htop_clean, htail_clean, smul_smul, hsum_err,
      hsplit_err]
    dsimp only [β, Q, d]; abel

/-- Specialization of `lem::Apx-Anc-VI` (`AnchoredVI.tex:681`) to the $V$-space Bellman
consistency operator, valid for all `γ : ℝ` and `k : ℕ`. -/
theorem lem_Apx_Anc_VIE_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A) [IsMarkovKernel π]
    {V₀ V_pi : BoundedBorelMap S ℝ} (hfix : M.policyVBellmanOp γ π V_pi = V_pi)
    (ε : ℕ → BoundedBorelMap S ℝ) (k : ℕ) :
    M.policyVBellmanOp γ π (apxAncVI (M.policyVBellmanOp γ π) γ V₀ ε k) -
        apxAncVI (M.policyVBellmanOp γ π) γ V₀ ε k =
      (∑ i ∈ Finset.Icc 1 k,
        (ancCoeff γ i * ancProd γ (i + 1) k) •
          ((γ • M.policyVTransition π) ^ (k - i + 1)) (V₀ - V_pi)) -
        ancBeta γ k • (V₀ - V_pi) +
        ancProd γ 1 k • ((γ • M.policyVTransition π) ^ (k + 1)) (V₀ - V_pi) -
        ∑ i ∈ Finset.Icc 1 k,
          ancProd γ i k •
            ((γ • M.policyVTransition π) ^ (k - i))
              (ε (i - 1) - (γ • M.policyVTransition π) (ε (i - 1))) :=
  apxAncVIE_identity_abstract (M.policyVTransition π) (M.policyVBellmanOp γ π) γ
    (M.policyVBellmanOp_sub γ π) hfix ε k

/-- Specialization of `lem::Apx-Anc-VI` (`AnchoredVI.tex:681`) to the $Q$-space Bellman
consistency operator, valid for all `γ : ℝ` and `k : ℕ`. -/
theorem lem_Apx_Anc_VIE_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A) [IsMarkovKernel π]
    {Q₀ Q_pi : BoundedBorelMap (S × A) ℝ} (hfix : M.policyQBellmanOp γ π Q_pi = Q_pi)
    (ε : ℕ → BoundedBorelMap (S × A) ℝ) (k : ℕ) :
    M.policyQBellmanOp γ π (apxAncVI (M.policyQBellmanOp γ π) γ Q₀ ε k) -
        apxAncVI (M.policyQBellmanOp γ π) γ Q₀ ε k =
      (∑ i ∈ Finset.Icc 1 k,
        (ancCoeff γ i * ancProd γ (i + 1) k) •
          ((γ • M.policyQTransition π) ^ (k - i + 1)) (Q₀ - Q_pi)) -
        ancBeta γ k • (Q₀ - Q_pi) +
        ancProd γ 1 k • ((γ • M.policyQTransition π) ^ (k + 1)) (Q₀ - Q_pi) -
        ∑ i ∈ Finset.Icc 1 k,
          ancProd γ i k •
            ((γ • M.policyQTransition π) ^ (k - i))
              (ε (i - 1) - (γ • M.policyQTransition π) (ε (i - 1))) :=
  apxAncVIE_identity_abstract (M.policyQTransition π) (M.policyQBellmanOp γ π) γ
    (M.policyQBellmanOp_sub γ π) hfix ε k

private lemma revCompLM_const_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (γ : ℝ) (i k : ℕ) (x : E) :
    revCompLM (fun _ ↦ (γ • P).toLinearMap) i k x = ((γ • P) ^ (k + 1 - i)) x := by
  induction k with
  | zero =>
    by_cases hi : i = 0
    · subst hi; simp
    · rw [revCompLM_of_lt _ (by omega), LinearMap.id_apply, show 0 + 1 - i = 0 by omega,
        pow_zero, one_apply_eq_self]
  | succ m ih =>
    by_cases him : i ≤ m + 1
    · rw [revCompLM_succ _ him, LinearMap.comp_apply, ih,
        show m + 1 + 1 - i = (m + 1 - i) + 1 by omega, pow_succ' (γ • P),
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rfl
    · rw [revCompLM_of_lt _ (by omega), LinearMap.id_apply, show m + 1 + 1 - i = 0 by omega,
        pow_zero, one_apply_eq_self]

private lemma norm_apxAncVIE_err_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ‖P‖ ≤ 1) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ε : ℕ → E) (k : ℕ) (hk : 1 ≤ k) :
    ‖∑ i ∈ Finset.Icc 1 k,
        ancProd γ i k • ((γ • P) ^ (k - i)) (ε (i - 1) - (γ • P) (ε (i - 1)))‖ ≤
      apxErrCoeff γ k * Finset.sup' (Finset.range k)
        (Finset.nonempty_range_iff.mpr (by omega)) (fun i ↦ ‖ε i‖) := by
  have hcongr : ∑ i ∈ Finset.Icc 1 k,
        ancProd γ i k • ((γ • P) ^ (k - i)) (ε (i - 1) - (γ • P) (ε (i - 1))) =
      ∑ i ∈ Finset.Icc 1 k, ancProd γ i k •
        revCompLM (fun _ ↦ (γ • P).toLinearMap) (i + 1) k (ε (i - 1) - (γ • P) (ε (i - 1))) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [revCompLM_const_apply, show k + 1 - (i + 1) = k - i by omega]
  rw [hcongr]
  exact norm_apxAncVI_err_le (fun _ ↦ P) (fun _ ↦ hP) hγ₀ hγ₁ ε k hk

private lemma pow_smul_bb_nonneg {X : Type*} [MeasurableSpace X]
    (P : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ)
    (hP : ∀ f g : BoundedBorelMap X ℝ, (∀ x, f x ≤ g x) → ∀ x, P f x ≤ P g x)
    {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) {f : BoundedBorelMap X ℝ} (hf : ∀ x, 0 ≤ f x) (x : X) :
    0 ≤ (((γ • P) ^ n) f) x := by
  induction n generalizing x with
  | zero => simpa using hf x
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      smul_apply, BoundedBorelMap.smul_apply, smul_eq_mul]
    have hP0 := hP 0 (((γ • P) ^ n) f) ih x
    rw [map_zero] at hP0
    exact mul_nonneg hγ hP0

private lemma norm_apxAncVIE_clean_le_rateCoeff₂ {X : Type*} [MeasurableSpace X]
    (P : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ) (hPn : ‖P‖ ≤ 1)
    (hP_mono : ∀ f g : BoundedBorelMap X ℝ, (∀ x, f x ≤ g x) → ∀ x, P f x ≤ P g x)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {d : BoundedBorelMap X ℝ}
    (hd : (∀ x, 0 ≤ d x) ∨ (∀ x, d x ≤ 0)) (k : ℕ) (hk : 1 ≤ k) :
    ‖(∑ i ∈ Finset.Icc 1 k,
        (ancCoeff γ i * ancProd γ (i + 1) k) • ((γ • P) ^ (k - i + 1)) d) -
        ancBeta γ k • d + ancProd γ 1 k • ((γ • P) ^ (k + 1)) d‖ ≤
      rateCoeff₂ γ k * ‖d‖ := by
  have hpos_case : ∀ d' : BoundedBorelMap X ℝ, (∀ x, 0 ≤ d' x) →
      ‖(∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) • ((γ • P) ^ (k - i + 1)) d') -
          ancBeta γ k • d' + ancProd γ 1 k • ((γ • P) ^ (k + 1)) d'‖ ≤
        rateCoeff₂ γ k * ‖d'‖ := by
    intro d' hd'
    let S := ∑ i ∈ Finset.Icc 1 k,
      (ancCoeff γ i * ancProd γ (i + 1) k) • ((γ • P) ^ (k - i + 1)) d'
    let B := ancBeta γ k • d'
    let A := ancProd γ 1 k • ((γ • P) ^ (k + 1)) d'
    have hS_np : ∀ x, S x ≤ 0 := fun x ↦ by
      dsimp only [S]; rw [sum_bb_apply]; refine Finset.sum_nonpos fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi; rw [BoundedBorelMap.smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (ancCoeff_nonpos hγ₀ hγ₁.le hi.1) (ancProd_nonneg γ (i + 1) k))
        (pow_smul_bb_nonneg P hP_mono hγ₀.le (k - i + 1) hd' x)
    have hA_nn : ∀ x, 0 ≤ A x := fun x ↦ by
      rw [BoundedBorelMap.smul_apply, smul_eq_mul]
      exact mul_nonneg (ancProd_nonneg γ 1 k) (pow_smul_bb_nonneg P hP_mono hγ₀.le (k + 1) hd' x)
    have hB_nn : ∀ x, 0 ≤ B x := fun x ↦ by
      rw [BoundedBorelMap.smul_apply, smul_eq_mul]; exact mul_nonneg (ancBeta_pos γ k).le (hd' x)
    have hlow : ∀ x, (S - B) x ≤ (S - B + A) x := fun x ↦ by
      rw [BoundedBorelMap.add_apply]; linarith [hA_nn x]
    have hup : ∀ x, (S - B + A) x ≤ (A - B) x := fun x ↦ by
      simp only [BoundedBorelMap.add_apply, BoundedBorelMap.sub_apply]; linarith [hS_np x]
    have hpre_eq : S - B = (∑ i ∈ Finset.Icc 1 k, (ancCoeff γ i * ancProd γ (i + 1) k) •
        revCompLM (fun _ ↦ (γ • P).toLinearMap) i k d') - ancBeta γ k • d' := by
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
      rw [revCompLM_const_apply, show k + 1 - i = k - i + 1 by omega]
    have hpre_norm : ‖S - B‖ ≤ rateCoeff₂ γ k * ‖d'‖ := by
      rw [hpre_eq]; exact norm_ancVIC_prefix_le (fun _ ↦ P) (fun _ ↦ hPn) hγ₀ hγ₁ d' k
    have hA_norm : ‖A‖ ≤ (γ ^ (k + 1) * ancProd γ 1 k) * ‖d'‖ := by
      rw [norm_smul, Real.norm_of_nonneg (ancProd_nonneg γ 1 k)]
      have hrc : ‖((γ • P) ^ (k + 1)) d'‖ ≤ γ ^ (k + 1) * ‖d'‖ := by
        rw [show k + 1 = k + 1 - 0 by omega, ← revCompLM_const_apply P γ 0 k d']
        exact norm_revCompLM_apply_le (fun _ ↦ (γ • P).toLinearMap) hγ₀.le (i := 0) (k := k)
          (fun _ _ v ↦ norm_smul_clm_le P hPn hγ₀.le v) d'
      exact (mul_le_mul_of_nonneg_left hrc (ancProd_nonneg γ 1 k)).trans_eq (by ring)
    have hB_norm : ‖B‖ = ancBeta γ k * ‖d'‖ := by
      rw [norm_smul, Real.norm_of_nonneg (ancBeta_pos γ k).le]
    have hAB_norm : ‖A - B‖ ≤ rateCoeff₂ γ k * ‖d'‖ := by
      calc ‖A - B‖
        ≤ max ‖A‖ ‖B‖ := norm_sub_le_max_of_nonneg hA_nn hB_nn
      _ ≤ max ((γ ^ (k + 1) * ancProd γ 1 k) * ‖d'‖) (ancBeta γ k * ‖d'‖) :=
          max_le_max hA_norm hB_norm.le
      _ = max (γ ^ (k + 1) * ancProd γ 1 k) (ancBeta γ k) * ‖d'‖ := by
          rw [← max_mul_of_nonneg _ _ (norm_nonneg _)]
      _ ≤ rateCoeff₂ γ k * ‖d'‖ :=
          mul_le_mul_of_nonneg_right (max_tail_ancBeta_le_rateCoeff₂ hγ₀ hγ₁ hk) (norm_nonneg _)
    exact (norm_le_max_of_le_of_le hlow hup).trans (max_le hpre_norm hAB_norm)
  rcases hd with hd_nn | hd_np
  · exact hpos_case d hd_nn
  · have hneg : ∀ x, 0 ≤ (-d) x := fun x ↦ by
      rw [BoundedBorelMap.neg_apply]; linarith [hd_np x]
    have heq : (∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) • ((γ • P) ^ (k - i + 1)) (-d)) -
          ancBeta γ k • (-d) + ancProd γ 1 k • ((γ • P) ^ (k + 1)) (-d) =
        -((∑ i ∈ Finset.Icc 1 k,
          (ancCoeff γ i * ancProd γ (i + 1) k) • ((γ • P) ^ (k - i + 1)) d) -
          ancBeta γ k • d + ancProd γ 1 k • ((γ • P) ^ (k + 1)) d) := by
      simp_rw [map_neg, smul_neg, Finset.sum_neg_distrib]; abel
    have h := hpos_case (-d) hneg
    rwa [heq, norm_neg, norm_neg] at h

private lemma thm_Apx_Anc_VIE_rate1_abstract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (T : E → E) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hPn : ‖P‖ ≤ 1) (hT_aff : ∀ u v, T u - T v = γ • P (u - v))
    {U₀ U_star : E} (hfix : T U_star = U_star) (ε : ℕ → E) (k : ℕ) (hk : 1 ≤ k) :
    ‖T (apxAncVI T γ U₀ ε k) - apxAncVI T γ U₀ ε k‖ ≤ rateCoeff₁ γ k * ‖U₀ - U_star‖ +
      apxErrCoeff γ k * Finset.sup' (Finset.range k)
        (Finset.nonempty_range_iff.mpr (by omega)) (fun i ↦ ‖ε i‖) := by
  rw [apxAncVIE_identity_abstract P T γ hT_aff hfix ε k]
  let clean : E := (∑ i ∈ Finset.Icc 1 k,
      (ancCoeff γ i * ancProd γ (i + 1) k) • ((γ • P) ^ (k - i + 1)) (U₀ - U_star)) -
    ancBeta γ k • (U₀ - U_star) + ancProd γ 1 k • ((γ • P) ^ (k + 1)) (U₀ - U_star)
  have hcongr : clean = (∑ i ∈ Finset.Icc 1 k, (ancCoeff γ i * ancProd γ (i + 1) k) •
        revCompLM (fun _ ↦ (γ • P).toLinearMap) i k (U₀ - U_star)) - ancBeta γ k • (U₀ - U_star) +
      ancProd γ 1 k • revCompLM (fun _ ↦ (γ • P).toLinearMap) 0 k (U₀ - U_star) := by
    dsimp only [clean]; congr 1
    · congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
      rw [revCompLM_const_apply, show k + 1 - i = k - i + 1 by omega]
    · rw [revCompLM_const_apply, show k + 1 - 0 = k + 1 by omega]
  have hclean : ‖clean‖ ≤ rateCoeff₁ γ k * ‖U₀ - U_star‖ := by
    rw [hcongr]; exact norm_ancVIC_full_le (fun _ ↦ P) (fun _ ↦ hPn) hγ₀ hγ₁ (U₀ - U_star) k
  exact (norm_sub_le clean _).trans (add_le_add hclean (norm_apxAncVIE_err_le P hPn hγ₀ hγ₁ ε k hk))

/-- First rate for Approximate Anchored VI (`thm::Apx-Anc-VI` analog, `AnchoredVI.tex:681`)
on the $V$-space Bellman consistency operator for `0 < γ < 1` and `1 ≤ k`. -/
theorem thm_Apx_Anc_VIE_rate1_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] (V₀ : BoundedBorelMap S ℝ)
    (ε : ℕ → BoundedBorelMap S ℝ) (k : ℕ) (hk : 1 ≤ k) :
    let T := M.policyVBellmanOp γ π
    let V := apxAncVI T γ V₀ ε
    let V_pi := M.policyVValue hγ₀.le hγ₁ π
    ‖T (V k) - V k‖ ≤
      rateCoeff₁ γ k * ‖V₀ - V_pi‖ +
        apxErrCoeff γ k *
          Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega))
            (fun i ↦ ‖ε i‖) :=
  thm_Apx_Anc_VIE_rate1_abstract (M.policyVTransition π) (M.policyVBellmanOp γ π) hγ₀ hγ₁
    (M.norm_policyVTransition_le π) (M.policyVBellmanOp_sub γ π)
    (M.policyVBellmanOp_policyVValue hγ₀.le hγ₁ π) ε k hk

/-- First rate for Approximate Anchored VI (`thm::Apx-Anc-VI` analog, `AnchoredVI.tex:681`)
on the $Q$-space Bellman consistency operator for `0 < γ < 1` and `1 ≤ k`. -/
theorem thm_Apx_Anc_VIE_rate1_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] (Q₀ : BoundedBorelMap (S × A) ℝ)
    (ε : ℕ → BoundedBorelMap (S × A) ℝ) (k : ℕ) (hk : 1 ≤ k) :
    let T := M.policyQBellmanOp γ π
    let Q := apxAncVI T γ Q₀ ε
    let Q_pi := M.policyQValue hγ₀.le hγ₁ π
    ‖T (Q k) - Q k‖ ≤
      rateCoeff₁ γ k * ‖Q₀ - Q_pi‖ +
        apxErrCoeff γ k *
          Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega))
            (fun i ↦ ‖ε i‖) :=
  thm_Apx_Anc_VIE_rate1_abstract (M.policyQTransition π) (M.policyQBellmanOp γ π) hγ₀ hγ₁
    (M.norm_policyQTransition_le π) (M.policyQBellmanOp_sub γ π)
    (M.policyQBellmanOp_policyQValue hγ₀.le hγ₁ π) ε k hk

private lemma thm_Apx_Anc_VIE_rate2_abstract {X : Type*} [MeasurableSpace X]
    (P : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ)
    (T : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hPn : ‖P‖ ≤ 1)
    (hP_mono : ∀ f g : BoundedBorelMap X ℝ, (∀ x, f x ≤ g x) → ∀ x, P f x ≤ P g x)
    (hT_aff : ∀ u v, T u - T v = γ • P (u - v))
    {U₀ U_star : BoundedBorelMap X ℝ} (hfix : T U_star = U_star)
    (hd : (∀ x, 0 ≤ (U₀ - U_star) x) ∨ (∀ x, (U₀ - U_star) x ≤ 0))
    (ε : ℕ → BoundedBorelMap X ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ‖T (apxAncVI T γ U₀ ε k) - apxAncVI T γ U₀ ε k‖ ≤
      rateCoeff₂ γ k * ‖U₀ - U_star‖ +
        apxErrCoeff γ k *
          Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega))
            (fun i ↦ ‖ε i‖) := by
  rw [apxAncVIE_identity_abstract P T γ hT_aff hfix ε k]
  exact (norm_sub_le _ _).trans
    (add_le_add (norm_apxAncVIE_clean_le_rateCoeff₂ P hPn hP_mono hγ₀ hγ₁ hd k hk)
      (norm_apxAncVIE_err_le P hPn hγ₀ hγ₁ ε k hk))

/-- Second rate for Approximate Anchored VI (`thm::Apx-Anc-VI` analog under monotone
initialization $V_0 \le T^\pi V_0$ or $T^\pi V_0 \le V_0$, `AnchoredVI.tex:681`) on the $V$-space
Bellman consistency operator for `0 < γ < 1` and `1 ≤ k`. -/
theorem thm_Apx_Anc_VIE_rate2_V {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] {V₀ : BoundedBorelMap S ℝ}
    (hinit : (∀ s, V₀ s ≤ M.policyVBellmanOp γ π V₀ s) ∨
      (∀ s, M.policyVBellmanOp γ π V₀ s ≤ V₀ s))
    (ε : ℕ → BoundedBorelMap S ℝ) (k : ℕ) (hk : 1 ≤ k) :
    let T := M.policyVBellmanOp γ π
    let V := apxAncVI T γ V₀ ε
    let V_pi := M.policyVValue hγ₀.le hγ₁ π
    ‖T (V k) - V k‖ ≤
      rateCoeff₂ γ k * ‖V₀ - V_pi‖ +
        apxErrCoeff γ k *
          Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega))
            (fun i ↦ ‖ε i‖) := by
  intro T V V_pi
  have hd : (∀ s, 0 ≤ (V₀ - V_pi) s) ∨ (∀ s, (V₀ - V_pi) s ≤ 0) := by
    rcases hinit with hup | hdown
    · refine Or.inr fun s ↦ ?_
      have h0 := ((bellmanConsistency_V_init_le M hγ₀ hγ₁ π hup).2 0 s).2.2.2
      rw [ancVI_zero] at h0; rw [BoundedBorelMap.sub_apply]; linarith
    · refine Or.inl fun s ↦ ?_
      have h0 := ((bellmanConsistency_V_init_ge M hγ₀ hγ₁ π hdown).2 0 s).2.2.2
      rw [ancVI_zero] at h0; rw [BoundedBorelMap.sub_apply]; linarith
  exact thm_Apx_Anc_VIE_rate2_abstract (M.policyVTransition π) T hγ₀ hγ₁
    (M.norm_policyVTransition_le π) (fun _ _ hf s ↦ M.policyVTransition_mono π hf s)
    (M.policyVBellmanOp_sub γ π) (M.policyVBellmanOp_policyVValue hγ₀.le hγ₁ π) hd ε k hk

/-- Second rate for Approximate Anchored VI (`thm::Apx-Anc-VI` analog under monotone
initialization $Q_0 \le T^\pi Q_0$ or $T^\pi Q_0 \le Q_0$, `AnchoredVI.tex:681`) on the $Q$-space
Bellman consistency operator for `0 < γ < 1` and `1 ≤ k`. -/
theorem thm_Apx_Anc_VIE_rate2_Q {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] {Q₀ : BoundedBorelMap (S × A) ℝ}
    (hinit : (∀ sa, Q₀ sa ≤ M.policyQBellmanOp γ π Q₀ sa) ∨
      (∀ sa, M.policyQBellmanOp γ π Q₀ sa ≤ Q₀ sa))
    (ε : ℕ → BoundedBorelMap (S × A) ℝ) (k : ℕ) (hk : 1 ≤ k) :
    let T := M.policyQBellmanOp γ π
    let Q := apxAncVI T γ Q₀ ε
    let Q_pi := M.policyQValue hγ₀.le hγ₁ π
    ‖T (Q k) - Q k‖ ≤
      rateCoeff₂ γ k * ‖Q₀ - Q_pi‖ +
        apxErrCoeff γ k *
          Finset.sup' (Finset.range k) (Finset.nonempty_range_iff.mpr (by omega))
            (fun i ↦ ‖ε i‖) := by
  intro T Q Q_pi
  have hd : (∀ sa, 0 ≤ (Q₀ - Q_pi) sa) ∨ (∀ sa, (Q₀ - Q_pi) sa ≤ 0) := by
    rcases hinit with hup | hdown
    · refine Or.inr fun sa ↦ ?_
      have h0 := ((bellmanConsistency_Q_init_le M hγ₀ hγ₁ π hup).2 0 sa).2.2.2
      rw [ancVI_zero] at h0; rw [BoundedBorelMap.sub_apply]; linarith
    · refine Or.inl fun sa ↦ ?_
      have h0 := ((bellmanConsistency_Q_init_ge M hγ₀ hγ₁ π hdown).2 0 sa).2.2.2
      rw [ancVI_zero] at h0; rw [BoundedBorelMap.sub_apply]; linarith
  exact thm_Apx_Anc_VIE_rate2_abstract (M.policyQTransition π) T hγ₀ hγ₁
    (M.norm_policyQTransition_le π) (fun _ _ hf sa ↦ M.policyQTransition_mono π hf sa)
    (M.policyQBellmanOp_sub γ π) (M.policyQBellmanOp_policyQValue hγ₀.le hγ₁ π) hd ε k hk

end Papers.arxiv_2305_16569
