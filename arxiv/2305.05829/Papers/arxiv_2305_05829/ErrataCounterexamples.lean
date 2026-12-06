module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, "Constant Approximation for
   Network Revenue Management with Markovian-Correlated Customer Arrivals", arXiv:2305.05829
   (v1), https://arxiv.org/abs/2305.05829v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05829.AssortmentPolicy
public import Papers.arxiv_2305_05829.BidPricePolicy
public import Papers.arxiv_2305_05829.HighVarianceLP

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Source Counterexamples for Unqualified Hypotheses and Literal Equations

Concrete counterexamples establishing necessity of the hypothesis qualifications and equation
repairs in `README.md#formalization-notes` for `arXiv:2305.05829v1` under standard Lean axioms:

1. `lem_lowerbound_false_nonint_cap` (`sec:problem` vs. `lem:lowerbound`): `C = ![3 / 2]` (`≥ 1`).
2. `thm_CR_false_nonint_cap` (`sec:problem` vs. `thm:CR`): `C = ![7 / 4, 1, 1]` (`≥ 1`, `L = 3`).
3. `claim_basis_false_without_inCapRange` (`claim:basis`): `c = ![0, 2]` violating `c ≤ C`.
4. `hvADPLiteral_not_isADPFeasible`, `hvLiteralLPGap_uf_lt_adp` (`paper.tex:785`, `eqn:043101`–
   `eqn:043102`): boundary infeasibility of literal `θ̂^T` and strict `V^{UF} < LP(ADP)`.
5. `lem_assortlowerbound_false_literal_eqn052202` (`eqn:052202`): omitting `1_{j ∈ \hat{A}_t(s)}`.
6. `lem_assortlowerbound_and_CR_false_literal_eqn050701` (`eqn:050701`): literal tie-breaking.

## Main declarations

* `Papers.arxiv_2305_05829.nonintLowerBoundInst`,
  `Papers.arxiv_2305_05829.lem_lowerbound_false_nonint_cap`,
  `Papers.arxiv_2305_05829.nonintCRInst`, `Papers.arxiv_2305_05829.nonintCRAltPolicy`,
  `Papers.arxiv_2305_05829.thm_CR_false_nonint_cap`,
  `Papers.arxiv_2305_05829.outOfRangeBasisInst`,
  `Papers.arxiv_2305_05829.claim_basis_false_without_inCapRange`.
* `Papers.arxiv_2305_05829.hvLiteralLPGapInst`,
  `Papers.arxiv_2305_05829.hvADPThetaLiteralAux`,
  `Papers.arxiv_2305_05829.hvADPThetaLiteral`,
  `Papers.arxiv_2305_05829.hvLiteralLPGap_ufLPVal_eq`,
  `Papers.arxiv_2305_05829.hvLiteralLPGap_dual_unique`,
  `Papers.arxiv_2305_05829.hvADPLiteral_not_isADPFeasible`,
  `Papers.arxiv_2305_05829.hvLiteralLPGap_uf_lt_adp`.
* `Papers.arxiv_2305_05829.assortBidThresholdOf`,
  `Papers.arxiv_2305_05829.assortBidPriceLiteral`,
  `Papers.arxiv_2305_05829.literal052202Inst`,
  `Papers.arxiv_2305_05829.lem_assortlowerbound_false_literal_eqn052202`,
  `Papers.arxiv_2305_05829.assortLiteralSetVal`,
  `Papers.arxiv_2305_05829.literalOptAssortSet`,
  `Papers.arxiv_2305_05829.assortLiteral050701Policy`,
  `Papers.arxiv_2305_05829.literal050701Inst`,
  `Papers.arxiv_2305_05829.assortOffer01Policy`,
  `Papers.arxiv_2305_05829.lem_assortlowerbound_and_CR_false_literal_eqn050701`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_05829

private lemma sum_pure_mul {α : Type*} [Fintype α] (a : α) (f : α → ℝ) :
    ∑ x : α, (PMF.pure a x).toReal * f x = f a := by
  classical
  refine (Finset.sum_eq_single a (fun x _ hx ↦ ?_) fun hm ↦
    False.elim (hm (Finset.mem_univ a))).trans ?_
  · simp [PMF.pure_apply, hx]
  · simp [PMF.pure_apply]

private lemma finset_fin3_eq_of_zero_mem {A : Finset (Fin 3)} (h0 : (0 : Fin 3) ∈ A) :
    ((1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A ∧ A = {0, 1, 2}) ∨
    ((1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∉ A ∧ A = {0, 1}) ∨
    ((1 : Fin 3) ∉ A ∧ (2 : Fin 3) ∈ A ∧ A = {0, 2}) ∨
    ((1 : Fin 3) ∉ A ∧ (2 : Fin 3) ∉ A ∧ A = {0}) := by
  by_cases h1 : (1 : Fin 3) ∈ A <;> by_cases h2 : (2 : Fin 3) ∈ A
  · exact Or.inl ⟨h1, h2, by ext x; fin_cases x <;> simp [h0, h1, h2]⟩
  · exact Or.inr (Or.inl ⟨h1, h2, by ext x; fin_cases x <;> simp [h0, h1, h2]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, by ext x; fin_cases x <;> simp [h0, h1, h2]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, by ext x; fin_cases x <;> simp [h0, h1, h2]⟩))

private lemma snoc_val0 {α : Type*} (f : Fin 0 → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) f x 0 = x := by
  rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]

private lemma snoc_val1_0 {α : Type*} (f : Fin 1 → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) f x 0 = f 0 := by
  rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc]

private lemma snoc_val1_1 {α : Type*} (f : Fin 1 → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) f x 1 = x := by
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]

private lemma snoc_val2_0 {α : Type*} (f : Fin 2 → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) f x 0 = f 0 := by
  rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, Fin.snoc_castSucc]

private lemma snoc_val2_1 {α : Type*} (f : Fin 2 → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) f x 1 = f 1 := by
  rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, Fin.snoc_castSucc]

private lemma snoc_val2_2 {α : Type*} (f : Fin 2 → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) f x 2 = x := by
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]

private lemma snoc_val3_0 {α : Type*} (f : Fin 3 → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) f x 0 = f 0 := by
  rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl, Fin.snoc_castSucc]

/-! ### 1. Non-Integer Capacity and Out-of-Range Basis Counterexamples -/

section NonIntegerAndBasisCounterexamples

/-- Concrete 2-period, 1-resource, 1-product instance with fractional capacity `C 0 = 3 / 2`. -/
@[expose, reducible] noncomputable def nonintLowerBoundInst : NRMInstance (Fin 1) where
  T := 2; m := 1; n := 1; C := ![3 / 2]; hC := fun i ↦ by fin_cases i; norm_num
  r := ![1]; a := fun _ _ ↦ true; typeOf := fun _ ↦ 0
  initDist := PMF.pure 0; trans := fun _ _ ↦ PMF.pure 0

private lemma nonintLB_trans (t : ℕ) (s : Fin 1) :
    nonintLowerBoundInst.trans t s = PMF.pure 0 := rfl

/-- **Item (1a) (`lem:lowerbound`, `paper.tex:438`)**: allowing non-integer capacities `C_i ≥ 1`
violates `expectedReward inst (bidPricePolicy inst) ≥ ∑ s, p_1(s) ∑ j, ν^1_j(s)` (`1 < 4 / 3`). -/
theorem lem_lowerbound_false_nonint_cap :
    (∀ i : Fin nonintLowerBoundInst.m, 1 ≤ nonintLowerBoundInst.C i) ∧
    bidPrice nonintLowerBoundInst 0 0 0 = 4 / 3 ∧
    expectedReward nonintLowerBoundInst (bidPricePolicy nonintLowerBoundInst) = 1 ∧
    expectedReward nonintLowerBoundInst (bidPricePolicy nonintLowerBoundInst) <
      ∑ s : Fin 1, (nonintLowerBoundInst.initDist s).toReal *
        ∑ j : Fin nonintLowerBoundInst.n, bidPrice nonintLowerBoundInst 0 j s := by
  have hC1 : ∀ i : Fin nonintLowerBoundInst.m, 1 ≤ nonintLowerBoundInst.C i :=
    fun i ↦ by fin_cases i; norm_num
  have hreq0 : reqSet nonintLowerBoundInst 0 = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun _ ↦ (mem_reqSet_iff _).mpr rfl
  have hprod0 : prodSet nonintLowerBoundInst 0 = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun _ ↦ (mem_prodSet_iff _).mpr rfl
  have hbp2 : bidPrice nonintLowerBoundInst 2 0 0 = 0 :=
    bidPrice_of_le nonintLowerBoundInst le_rfl 0 0
  have hthr1 : bidThreshold nonintLowerBoundInst 1 0 0 = 0 := by
    rw [bidThreshold_def, nonintLB_trans, sum_pure_mul, hreq0, Fin.sum_univ_one, hprod0,
      Fin.sum_univ_one, hbp2]; simp
  have hbp1 : bidPrice nonintLowerBoundInst 1 0 0 = 1 := by
    rw [bidPrice_step nonintLowerBoundInst Nat.one_lt_two, nonintLB_trans, sum_pure_mul, hbp2,
      hthr1, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), zero_add, posPart_apply]; simp
  have hthr0 : bidThreshold nonintLowerBoundInst 0 0 0 = 2 / 3 := by
    rw [bidThreshold_def, nonintLB_trans, sum_pure_mul, hreq0, Fin.sum_univ_one, hprod0,
      Fin.sum_univ_one, hbp1]; simp
  have hbp0 : bidPrice nonintLowerBoundInst 0 0 0 = 4 / 3 := by
    rw [bidPrice_step nonintLowerBoundInst Nat.zero_lt_two, nonintLB_trans, sum_pure_mul, hbp1,
      hthr0, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), posPart_apply]
    have hr0 : nonintLowerBoundInst.r 0 = 1 := by simp
    rw [hr0]; norm_num [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 2 / 3)]
  have hrew : expectedReward nonintLowerBoundInst (bidPricePolicy nonintLowerBoundInst) = 1 := by
    let π := bidPricePolicy nonintLowerBoundInst
    rw [expectedReward_eq_sum_policyValFrom_zero,
      show nonintLowerBoundInst.initDist = PMF.pure 0 from rfl, sum_pure_mul,
      policyValFrom_step nonintLowerBoundInst π Nat.zero_lt_two]; dsimp only
    have hcs0 : canServe nonintLowerBoundInst (remCap nonintLowerBoundInst
        (fun u ↦ (fun _ : Fin 1 ↦ (0 : Fin 1)) u.castSucc) Fin.elim0)
        (nonintLowerBoundInst.typeOf 0) := by
      rw [canServe_iff]; intro i; fin_cases i; rw [remCap_zero, reqVal_apply]; simp; norm_num
    have hq0 : π.prob 0 (fun _ ↦ 0) Fin.elim0 = 1 :=
      bidPricePolicy_prob_eq_one nonintLowerBoundInst Nat.zero_lt_two hcs0 (by
        change bidThreshold nonintLowerBoundInst 0 0 0 ≤ nonintLowerBoundInst.r 0
        rw [hthr0]; simp; norm_num)
    have hpv1 : ∀ (h1 : Fin 2 → Fin 1),
        policyValFrom nonintLowerBoundInst π 1 h1 (Fin.snoc Fin.elim0 true) = 0 := fun h1 ↦ by
      rw [policyValFrom_step nonintLowerBoundInst π Nat.one_lt_two]; dsimp only
      have hncs : ¬ canServe nonintLowerBoundInst
          (remCap nonintLowerBoundInst (fun u ↦ h1 u.castSucc) (Fin.snoc Fin.elim0 true))
          (nonintLowerBoundInst.typeOf (h1 (Fin.last 1))) := fun hcs ↦ by
        have hi0 := (canServe_iff nonintLowerBoundInst).mp hcs 0
        rw [remCap_def, consumedCap_def, Fin.sum_univ_one, snoc_val0] at hi0
        simp [reqVal_apply] at hi0; norm_num at hi0
      have hq1 : π.prob 1 h1 (Fin.snoc Fin.elim0 true) = 0 :=
        bidPricePolicy_prob_eq_zero_of_lt nonintLowerBoundInst Nat.one_lt_two fun hc ↦ hncs hc.1
      rw [hq1]; simp [policyValFrom_of_le nonintLowerBoundInst π le_rfl]
    rw [hq0, sum_pure_mul, hpv1]; simp
  have hsum : ∑ s : Fin 1, (nonintLowerBoundInst.initDist s).toReal *
      ∑ j : Fin nonintLowerBoundInst.n, bidPrice nonintLowerBoundInst 0 j s = 4 / 3 := by
    rw [show nonintLowerBoundInst.initDist = PMF.pure 0 from rfl, sum_pure_mul,
      Fin.sum_univ_one, hbp0]
  exact ⟨hC1, hbp0, hrew, by linarith⟩

/-- Concrete 4-period, 3-resource, 4-product deterministic-path instance with `C = ![7 / 4, 1, 1]`
and `L = 3` (`maxResources`), refuting `thm:CR` when non-integer capacities `≥ 1` are allowed. -/
@[expose, reducible] noncomputable def nonintCRInst : NRMInstance (Fin 4) where
  T := 4; m := 3; n := 4; C := ![7 / 4, 1, 1]; hC := fun i ↦ by fin_cases i <;> norm_num
  r := ![201 / 9, 3499 / 90, 3499 / 90, 350 / 9]; a := fun j i ↦ (j == 3) || (j.1 == i.1)
  typeOf := id; initDist := PMF.pure 0; trans := fun _ s ↦ PMF.pure (s + 1)

private lemma nonintCR_trans (t : ℕ) (s : Fin 4) :
    nonintCRInst.trans t s = PMF.pure (s + 1) := rfl

/-- Feasible online policy on `nonintCRInst` serving products `0, 1, 2` and skipping `3`. -/
noncomputable def nonintCRAltPolicy : RandOnlinePolicy nonintCRInst where
  prob t h d :=
    @ite ℝ (t < 3 ∧ canServe nonintCRInst (remCap nonintCRInst (fun u ↦ h u.castSucc) d)
        (nonintCRInst.typeOf (h (Fin.last t)))) (Classical.propDecidable _) 1 0
  prob_nonneg _ _ _ := by split_ifs <;> norm_num
  prob_le_one _ _ _ := by split_ifs <;> norm_num
  prob_eq_zero_of_not_canServe _ _ _ _ hcs :=
    @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hc ↦ False.elim (hcs hc.2)

private lemma nonintCRAltPolicy_prob_eq_one {t : ℕ} (ht : t < 3) (h : Fin (t + 1) → Fin 4)
    (d : Fin t → Bool) (hcs : canServe nonintCRInst
      (remCap nonintCRInst (fun u ↦ h u.castSucc) d) (nonintCRInst.typeOf (h (Fin.last t)))) :
    nonintCRAltPolicy.prob t h d = 1 :=
  @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hn ↦ False.elim (hn ⟨ht, hcs⟩)

private lemma nonintCRAltPolicy_prob_eq_zero_of_le {t : ℕ} (ht : 3 ≤ t) (h : Fin (t + 1) → Fin 4)
    (d : Fin t → Bool) : nonintCRAltPolicy.prob t h d = 0 :=
  @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hy ↦ by omega

private lemma nonintCR_thr_of (k : Fin 3)
    (hbp : ∀ j : Fin 4,
      bidPrice nonintCRInst (k.1 + 1) j ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ =
        if j = 3 then 350 / 9 else 0) :
    bidThreshold nonintCRInst k.1 ⟨k.1, Nat.lt_succ_of_lt k.2⟩ ⟨k.1, Nat.lt_succ_of_lt k.2⟩ =
      (350 / 9) / nonintCRInst.C k := by
  rw [bidThreshold_def, nonintCR_trans, sum_pure_mul]
  have hk3 : (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : Fin 4) ≠ 3 := by fin_cases k <;> decide
  have hreq : reqSet nonintCRInst ⟨k.1, Nat.lt_succ_of_lt k.2⟩ = {k} := by
    ext i; rw [mem_reqSet_iff]; fin_cases k <;> fin_cases i <;> decide
  have hprod : prodSet nonintCRInst k = {⟨k.1, Nat.lt_succ_of_lt k.2⟩, 3} := by
    ext j; rw [mem_prodSet_iff]; fin_cases k <;> fin_cases j <;> decide
  have hs1 : (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : Fin 4) + 1 =
      ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ := by
    fin_cases k <;> rfl
  rw [hreq, Finset.sum_singleton, hprod, Finset.sum_pair hk3, hs1, hbp, hbp,
    ite_eq_right_iff.mpr fun h ↦ False.elim (hk3 h),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), zero_add, one_div, inv_mul_eq_div]

private lemma nonintCR_bp3 (j : Fin 4) :
    bidPrice nonintCRInst 3 j 3 = if j = 3 then 350 / 9 else 0 := by
  rw [bidPrice_step nonintCRInst (by decide : 3 < nonintCRInst.T)]
  have hz1 : ∑ s' : Fin 4, (nonintCRInst.trans 3 3 s').toReal *
      bidPrice nonintCRInst 4 j s' = 0 :=
    Finset.sum_eq_zero fun s' _ ↦ by rw [bidPrice_of_le nonintCRInst le_rfl, mul_zero]
  have hz2 : bidThreshold nonintCRInst 3 j 3 = 0 := by
    rw [bidThreshold_def]
    exact Finset.sum_eq_zero fun s' _ ↦ by
      simp [bidPrice_of_le nonintCRInst (by decide : nonintCRInst.T ≤ 4)]
  rw [hz1, zero_add, hz2, sub_zero, show nonintCRInst.typeOf 3 = 3 from rfl]
  split_ifs with hj
  · subst hj; rw [posPart_apply]; simp; norm_num
  · rfl

private lemma nonintCR_thr2 : bidThreshold nonintCRInst 2 2 2 = 350 / 9 := by
  have h := nonintCR_thr_of 2 nonintCR_bp3
  have hC2 : nonintCRInst.C 2 = 1 := by simp
  rw [hC2, div_one] at h; exact h

private lemma nonintCR_bp2 (j : Fin 4) :
    bidPrice nonintCRInst 2 j 2 = if j = 3 then 350 / 9 else 0 := by
  rw [bidPrice_step nonintCRInst (by decide : 2 < nonintCRInst.T), nonintCR_trans, sum_pure_mul,
    show (2 + 1 : Fin 4) = 3 from rfl, show (2 + 1 : ℕ) = 3 from rfl, nonintCR_bp3,
    show nonintCRInst.typeOf 2 = 2 from rfl]
  by_cases hj2 : j = 2
  · subst hj2
    have hle : nonintCRInst.r 2 - bidThreshold nonintCRInst 2 2 2 ≤ 0 := by
      rw [nonintCR_thr2]; simp; norm_num
    have hzero : posPart (nonintCRInst.r 2 - bidThreshold nonintCRInst 2 2 2) = 0 := by
      rw [posPart_apply, max_eq_right hle]
    rw [hzero, ite_self, add_zero]
  · simp [hj2]

private lemma nonintCR_thr1 : bidThreshold nonintCRInst 1 1 1 = 350 / 9 := by
  have h := nonintCR_thr_of 1 nonintCR_bp2
  have hC1 : nonintCRInst.C 1 = 1 := by simp
  rw [hC1, div_one] at h; exact h

private lemma nonintCR_bp1 (j : Fin 4) :
    bidPrice nonintCRInst 1 j 1 = if j = 3 then 350 / 9 else 0 := by
  rw [bidPrice_step nonintCRInst (by decide : 1 < nonintCRInst.T), nonintCR_trans, sum_pure_mul,
    show (1 + 1 : Fin 4) = 2 from rfl, show (1 + 1 : ℕ) = 2 from rfl, nonintCR_bp2,
    show nonintCRInst.typeOf 1 = 1 from rfl]
  by_cases hj1 : j = 1
  · subst hj1
    have hle : nonintCRInst.r 1 - bidThreshold nonintCRInst 1 1 1 ≤ 0 := by
      rw [nonintCR_thr1]; simp; norm_num
    have hzero : posPart (nonintCRInst.r 1 - bidThreshold nonintCRInst 1 1 1) = 0 := by
      rw [posPart_apply, max_eq_right hle]
    rw [hzero, ite_self, add_zero]
  · simp [hj1]

private lemma nonintCR_thr0 : bidThreshold nonintCRInst 0 0 0 = 200 / 9 := by
  have h := nonintCR_thr_of 0 nonintCR_bp1
  have hC0 : nonintCRInst.C 0 = 7 / 4 := by simp
  rw [hC0] at h
  exact h.trans (by norm_num)

/-- **Item (1b) (`thm:CR`, `paper.tex:491`)**: allowing non-integer capacities `C_i ≥ 1` violates
`OPT ≤ (1 + L) · expectedReward inst (bidPricePolicy inst)` (`804 / 9 < 9008 / 90 ≤ OPT`). -/
theorem thm_CR_false_nonint_cap :
    (∀ i : Fin nonintCRInst.m, 1 ≤ nonintCRInst.C i) ∧
    maxResources nonintCRInst = 3 ∧
    expectedReward nonintCRInst (bidPricePolicy nonintCRInst) = 201 / 9 ∧
    9008 / 90 ≤ expectedReward nonintCRInst nonintCRAltPolicy ∧
    (1 + (maxResources nonintCRInst : ℝ)) *
        expectedReward nonintCRInst (bidPricePolicy nonintCRInst) <
      optReward nonintCRInst := by
  have hC1 : ∀ i : Fin nonintCRInst.m, 1 ≤ nonintCRInst.C i :=
    fun i ↦ by fin_cases i <;> norm_num
  have hmax : maxResources nonintCRInst = 3 := by
    refine le_antisymm ?_ ?_
    · rw [maxResources_def]
      exact Finset.sup_le fun j _ ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
    · have h3 : reqSet nonintCRInst 3 = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun i ↦ (mem_reqSet_iff _).mpr (by fin_cases i <;> decide)
      calc 3 = (Finset.univ : Finset (Fin 3)).card := (Fintype.card_fin 3).symm
        _ = (reqSet nonintCRInst 3).card := by rw [h3]
        _ ≤ maxResources nonintCRInst := card_reqSet_le_maxResources nonintCRInst 3
  let h0 : Fin 1 → Fin 4 := fun _ ↦ 0
  let h1 : Fin 2 → Fin 4 := Fin.snoc h0 1
  let h2 : Fin 3 → Fin 4 := Fin.snoc h1 2
  let h3 : Fin 4 → Fin 4 := Fin.snoc h2 3
  have hh1_0 : h1 0 = 0 := snoc_val1_0 h0 1
  have hh1_1 : h1 (Fin.last 1) = 1 := Fin.snoc_last _ _
  have hh2_0 : h2 0 = 0 := (snoc_val2_0 h1 2).trans hh1_0
  have hh2_2 : h2 (Fin.last 2) = 2 := Fin.snoc_last _ _
  have hcs0 : canServe nonintCRInst (remCap nonintCRInst (fun u ↦ h0 u.castSucc) Fin.elim0)
      (nonintCRInst.typeOf (h0 (Fin.last 0))) := by
    rw [canServe_iff]; intro i; rw [remCap_zero, reqVal_apply]
    fin_cases i <;> simp [h0]; norm_num
  have hbpp_rew : expectedReward nonintCRInst (bidPricePolicy nonintCRInst) = 201 / 9 := by
    let π := bidPricePolicy nonintCRInst
    rw [expectedReward_eq_sum_policyValFrom_zero,
      show nonintCRInst.initDist = PMF.pure 0 from rfl, sum_pure_mul,
      policyValFrom_step nonintCRInst π (by decide : 0 < nonintCRInst.T)]; dsimp only
    let d1 : Fin 1 → Bool := Fin.snoc Fin.elim0 true
    let d2 : Fin 2 → Bool := Fin.snoc d1 false
    let d3 : Fin 3 → Bool := Fin.snoc d2 false
    have hpv3 : policyValFrom nonintCRInst π 3 h3 d3 = 0 := by
      rw [policyValFrom_step nonintCRInst π (by decide : 3 < nonintCRInst.T)]
      have hncs : ¬ canServe nonintCRInst (remCap nonintCRInst (fun u ↦ h3 u.castSucc) d3)
          (nonintCRInst.typeOf (h3 (Fin.last 3))) := fun hcs ↦ by
        have hi0 := (canServe_iff nonintCRInst).mp hcs 0
        rw [remCap_def, consumedCap_def, Fin.sum_univ_three] at hi0
        have hd30 : d3 0 = true :=
          (snoc_val2_0 d2 false).trans ((snoc_val1_0 d1 false).trans (snoc_val0 Fin.elim0 true))
        have hd31 : d3 1 = false := (snoc_val2_1 d2 false).trans (snoc_val1_1 d1 false)
        have hd32 : d3 2 = false := snoc_val2_2 d2 false
        have h30 : h3 (0 : Fin 3).castSucc = 0 := (snoc_val3_0 h2 3).trans hh2_0
        have hh3_3 : h3 (Fin.last 3) = 3 := Fin.snoc_last _ _
        rw [hd30, hd31, hd32, h30, hh3_3] at hi0
        simp [reqVal_apply] at hi0; norm_num at hi0
      have hq3 : π.prob 3 h3 d3 = 0 := bidPricePolicy_prob_eq_zero_of_lt nonintCRInst
        (by decide : 3 < nonintCRInst.T) (h := h3) (d := d3) fun hc ↦ hncs hc.1
      rw [hq3]; simp [policyValFrom_of_le nonintCRInst π le_rfl]
    have hpv2 : policyValFrom nonintCRInst π 2 h2 d2 = 0 := by
      rw [policyValFrom_step nonintCRInst π (by decide : 2 < nonintCRInst.T)]; dsimp only
      have hq2 : π.prob 2 h2 d2 = 0 := bidPricePolicy_prob_eq_zero_of_lt nonintCRInst
        (by decide : 2 < nonintCRInst.T) (h := h2) (d := d2) fun hc ↦ by
          have hle := hc.2
          rw [hh2_2, show nonintCRInst.typeOf 2 = 2 from rfl, nonintCR_thr2] at hle
          simp at hle; norm_num at hle
      rw [hq2, hh2_2, show (2 + 1 : Fin 4) = 3 from rfl]; simp_rw [sum_pure_mul]
      have hpv3' : policyValFrom nonintCRInst π (2 + 1) (Fin.snoc h2 3) (Fin.snoc d2 false) = 0 :=
        hpv3
      rw [hpv3']; ring
    have hpv1 : policyValFrom nonintCRInst π 1 h1 d1 = 0 := by
      rw [policyValFrom_step nonintCRInst π (by decide : 1 < nonintCRInst.T)]; dsimp only
      have hq1 : π.prob 1 h1 d1 = 0 := bidPricePolicy_prob_eq_zero_of_lt nonintCRInst
        (by decide : 1 < nonintCRInst.T) (h := h1) (d := d1) fun hc ↦ by
          have hle := hc.2
          rw [hh1_1, show nonintCRInst.typeOf 1 = 1 from rfl, nonintCR_thr1] at hle
          simp at hle; norm_num at hle
      rw [hq1, hh1_1, show (1 + 1 : Fin 4) = 2 from rfl]; simp_rw [sum_pure_mul]
      have hpv2' : policyValFrom nonintCRInst π (1 + 1) (Fin.snoc h1 2) (Fin.snoc d1 false) = 0 :=
        hpv2
      rw [hpv2']; ring
    have hq0 : π.prob 0 h0 Fin.elim0 = 1 :=
      bidPricePolicy_prob_eq_one nonintCRInst (by decide : 0 < nonintCRInst.T) hcs0 (by
        rw [show h0 (Fin.last 0) = 0 from rfl, show nonintCRInst.typeOf 0 = 0 from rfl,
          nonintCR_thr0]; simp; norm_num)
    rw [hq0, show (0 + 1 : Fin 4) = 1 from rfl, sum_pure_mul]
    have hpv1' : policyValFrom nonintCRInst π (0 + 1)
        (Fin.snoc (fun _ ↦ 0) 1) (Fin.snoc Fin.elim0 true) = 0 := hpv1
    rw [hpv1']; simp
  have halt_rew : expectedReward nonintCRInst nonintCRAltPolicy = 9008 / 90 := by
    let π := nonintCRAltPolicy
    rw [expectedReward_eq_sum_policyValFrom_zero,
      show nonintCRInst.initDist = PMF.pure 0 from rfl, sum_pure_mul,
      policyValFrom_step nonintCRInst π (by decide : 0 < nonintCRInst.T)]; dsimp only
    let d1 : Fin 1 → Bool := Fin.snoc Fin.elim0 true
    let d2 : Fin 2 → Bool := Fin.snoc d1 true
    let d3 : Fin 3 → Bool := Fin.snoc d2 true
    have hpv3 : policyValFrom nonintCRInst π 3 h3 d3 = 0 := by
      rw [policyValFrom_step nonintCRInst π (by decide : 3 < nonintCRInst.T)]
      have hq3 : π.prob 3 h3 d3 = 0 := nonintCRAltPolicy_prob_eq_zero_of_le (le_refl 3) h3 d3
      rw [hq3]; simp [policyValFrom_of_le nonintCRInst π le_rfl]
    have hpv2 : policyValFrom nonintCRInst π 2 h2 d2 = 3499 / 90 := by
      rw [policyValFrom_step nonintCRInst π (by decide : 2 < nonintCRInst.T)]; dsimp only
      have hcs2 : canServe nonintCRInst (remCap nonintCRInst (fun u ↦ h2 u.castSucc) d2)
          (nonintCRInst.typeOf (h2 (Fin.last 2))) := by
        rw [canServe_iff]; intro i; rw [remCap_def, consumedCap_def, Fin.sum_univ_two]
        have h20 : h2 (0 : Fin 2).castSucc = 0 := hh2_0
        have h21 : h2 (1 : Fin 2).castSucc = 1 := (snoc_val2_1 h1 2).trans hh1_1
        have hd20 : d2 0 = true := (snoc_val1_0 d1 true).trans (snoc_val0 Fin.elim0 true)
        have hd21 : d2 1 = true := snoc_val1_1 d1 true
        rw [h20, h21, hd20, hd21, hh2_2]
        fin_cases i <;> simp [reqVal_apply]; norm_num
      have hq2 : π.prob 2 h2 d2 = 1 := nonintCRAltPolicy_prob_eq_one (by omega : 2 < 3) h2 d2 hcs2
      rw [hq2, hh2_2, show (2 + 1 : Fin 4) = 3 from rfl, sum_pure_mul]
      have hpv3' : policyValFrom nonintCRInst π (2 + 1) (Fin.snoc h2 3) (Fin.snoc d2 true) = 0 :=
        hpv3
      rw [hpv3']; simp
    have hpv1 : policyValFrom nonintCRInst π 1 h1 d1 = 3499 / 90 + 3499 / 90 := by
      rw [policyValFrom_step nonintCRInst π (by decide : 1 < nonintCRInst.T)]; dsimp only
      have hcs1 : canServe nonintCRInst (remCap nonintCRInst (fun u ↦ h1 u.castSucc) d1)
          (nonintCRInst.typeOf (h1 (Fin.last 1))) := by
        rw [canServe_iff]; intro i; rw [remCap_def, consumedCap_def, Fin.sum_univ_one]
        have h10 : h1 (0 : Fin 1).castSucc = 0 := hh1_0
        have hd10 : d1 0 = true := snoc_val0 Fin.elim0 true
        rw [h10, hd10, hh1_1]; fin_cases i <;> simp [reqVal_apply]; norm_num
      have hq1 : π.prob 1 h1 d1 = 1 := nonintCRAltPolicy_prob_eq_one (by omega : 1 < 3) h1 d1 hcs1
      rw [hq1, hh1_1, show (1 + 1 : Fin 4) = 2 from rfl, sum_pure_mul]
      have hpv2' : policyValFrom nonintCRInst π (1 + 1) (Fin.snoc h1 2) (Fin.snoc d1 true) =
          3499 / 90 := hpv2
      rw [hpv2']; simp
    have hq0 : π.prob 0 h0 Fin.elim0 = 1 :=
      nonintCRAltPolicy_prob_eq_one (by omega : 0 < 3) h0 Fin.elim0 hcs0
    rw [hq0, show (0 + 1 : Fin 4) = 1 from rfl, sum_pure_mul]
    have hpv1' : policyValFrom nonintCRInst π (0 + 1)
        (Fin.snoc (fun _ ↦ 0) 1) (Fin.snoc Fin.elim0 true) = 3499 / 90 + 3499 / 90 := hpv1
    rw [hpv1']; simp; norm_num
  have hopt : 9008 / 90 ≤ optReward nonintCRInst :=
    halt_rew ▸ expectedReward_le_optReward nonintCRInst nonintCRAltPolicy
  exact ⟨hC1, hmax, hbpp_rew, le_of_eq halt_rew.symm,
    by rw [hmax, hbpp_rew]; norm_num at *; linarith⟩

/-- Concrete 2-resource, 1-product instance for demonstrating that `claim:basis` fails outside
`InCapRange` (`0 ≤ c ≤ C`). -/
@[expose, reducible] noncomputable def outOfRangeBasisInst : NRMInstance (Fin 1) where
  T := 1; m := 2; n := 1; C := ![1, 1]; hC := fun i ↦ by fin_cases i <;> norm_num
  r := ![1]; a := fun _ _ ↦ true; typeOf := fun _ ↦ 0
  initDist := PMF.pure 0; trans := fun _ _ ↦ PMF.pure 0

/-- **Item (1c) (`claim:basis`, `paper.tex:983`)**: on `c = ![0, 2]` (satisfying `0 ≤ c` and
failing `c ≤ C`), `basisPsi inst 0 (Function.update c 0 (c 0 + 1)) - basisPsi inst 0 c = 2 > 1`. -/
theorem claim_basis_false_without_inCapRange :
    let c : Fin outOfRangeBasisInst.m → ℝ := ![0, 2]
    (∀ i, 0 ≤ c i) ∧ ¬ InCapRange outOfRangeBasisInst c ∧
    basisPsi outOfRangeBasisInst 0 (Function.update c 0 (c 0 + 1)) -
        basisPsi outOfRangeBasisInst 0 c = 2 ∧
    1 / outOfRangeBasisInst.C 0 = 1 ∧
    1 / outOfRangeBasisInst.C 0 <
      basisPsi outOfRangeBasisInst 0 (Function.update c 0 (c 0 + 1)) -
        basisPsi outOfRangeBasisInst 0 c := by
  dsimp only; let c : Fin outOfRangeBasisInst.m → ℝ := ![0, 2]
  have hc0 : ∀ i, 0 ≤ c i := fun i ↦ by fin_cases i <;> norm_num [c]
  have hnot : ¬ InCapRange outOfRangeBasisInst c := fun hc ↦ by
    have h1 := ((inCapRange_iff outOfRangeBasisInst).mp hc 1).2; norm_num [c] at h1
  have hreq : reqSet outOfRangeBasisInst 0 = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun _ ↦ (mem_reqSet_iff _).mpr rfl
  have hpsi_c : basisPsi outOfRangeBasisInst 0 c = 0 := by
    rw [basisPsi_apply, hreq, Fin.prod_univ_two]; norm_num [c]
  have hpsi_upd : basisPsi outOfRangeBasisInst 0 (Function.update c 0 (c 0 + 1)) = 2 := by
    rw [basisPsi_apply, hreq, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    norm_num [c]
  have hdiff : basisPsi outOfRangeBasisInst 0 (Function.update c 0 (c 0 + 1)) -
      basisPsi outOfRangeBasisInst 0 c = 2 := by rw [hpsi_upd, hpsi_c, sub_zero]
  exact ⟨hc0, hnot, hdiff, by simp, by
    have h1 : 1 / outOfRangeBasisInst.C 0 = 1 := by simp
    linarith⟩

end NonIntegerAndBasisCounterexamples

/-! ### 2. Literal Choice-Based Assortment Counterexamples (`eqn:052202`, `eqn:050701`) -/

section LiteralAssortmentCounterexamples

/-- Threshold operator `∑ s', p_t(s, s') ∑_{i ∈ 𝒜_j} (1 / C_i) ∑_{j' ∈ ℬ_i} nextν j' s'`. -/
noncomputable def assortBidThresholdOf {S : Type*} [Fintype S] (inst : AssortInstance S)
    (t : ℕ) (nextν : Fin (inst.n + 1) → S → ℝ) (j : Fin (inst.n + 1)) (s : S) : ℝ :=
  ∑ s' : S, (inst.trans t s s').toReal *
    ∑ i ∈ assortReqSet inst j, (1 / inst.C i) * ∑ j' ∈ assortProdSet inst i, nextν j' s'

lemma assortBidThresholdOf_def {S : Type*} [Fintype S] (inst : AssortInstance S)
    (t : ℕ) (nextν : Fin (inst.n + 1) → S → ℝ) (j : Fin (inst.n + 1)) (s : S) :
    assortBidThresholdOf inst t nextν j s =
      ∑ s' : S, (inst.trans t s s').toReal *
        ∑ i ∈ assortReqSet inst j, (1 / inst.C i) * ∑ j' ∈ assortProdSet inst i, nextν j' s' :=
  by rfl

private noncomputable def literalRepairedOptSet {S : Type*} (inst : AssortInstance S)
    (thresh : Fin (inst.n + 1) → S → ℝ) (s : S) : Finset (Fin (inst.n + 1)) := by
  classical
  let cands := Finset.univ.filter fun A ↦ A ∈ inst.feasible ∧ ∀ j ∈ A, 0 ≤ inst.r j - thresh j s
  exact if hne : cands.Nonempty then
    Classical.choose (Finset.exists_max_image cands
      (fun A ↦ ∑ j ∈ A, inst.phi A s j * (inst.r j - thresh j s)) hne)
  else {0}

private lemma literalRepairedOptSet_spec {S : Type*} (inst : AssortInstance S)
    {thresh : Fin (inst.n + 1) → S → ℝ} {s : S} (h0 : thresh 0 s = 0) :
    (literalRepairedOptSet inst thresh s ∈ inst.feasible ∧
      ∀ j ∈ literalRepairedOptSet inst thresh s, 0 ≤ inst.r j - thresh j s) ∧
    ∀ A, (A ∈ inst.feasible ∧ ∀ j ∈ A, 0 ≤ inst.r j - thresh j s) →
      (∑ j ∈ A, inst.phi A s j * (inst.r j - thresh j s)) ≤
        ∑ j ∈ literalRepairedOptSet inst thresh s,
          inst.phi (literalRepairedOptSet inst thresh s) s j * (inst.r j - thresh j s) := by
  classical
  let cands := Finset.univ.filter fun A ↦ A ∈ inst.feasible ∧ ∀ j ∈ A, 0 ≤ inst.r j - thresh j s
  have hne : cands.Nonempty := ⟨{0}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inst.feasible_null,
    fun j hj ↦ by rw [Finset.mem_singleton.mp hj, inst.hr0, h0, sub_zero]⟩⟩
  rw [literalRepairedOptSet]; split_ifs with h
  · have hsp := Classical.choose_spec (Finset.exists_max_image cands
      (fun A ↦ ∑ j ∈ A, inst.phi A s j * (inst.r j - thresh j s)) h)
    exact ⟨(Finset.mem_filter.mp hsp.1).2, fun A hA ↦
      hsp.2 A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)⟩
  · exact False.elim (h hne)

/-- Literal `eqn:052202` bid-price backward recursion (`paper.tex:545`), omitting `1_{j ∈ \hat{A}}`.
-/
noncomputable def assortBidPriceLiteral {S : Type*} [Fintype S] (inst : AssortInstance S)
    (k : ℕ) (j : Fin (inst.n + 1)) (s : S) : ℝ :=
  if k < inst.T then
    let nextν := fun j' s' ↦ assortBidPriceLiteral inst (k + 1) j' s'
    let thresh := assortBidThresholdOf inst k nextν
    let Ahat := literalRepairedOptSet inst thresh s
    (∑ s' : S, (inst.trans k s s').toReal * nextν j s') +
      ∑ j' ∈ Ahat, inst.phi Ahat s j' * posPart (inst.r j' - thresh j' s)
  else 0
termination_by inst.T - k

lemma assortBidPriceLiteral_of_le {S : Type*} [Fintype S] (inst : AssortInstance S)
    {k : ℕ} (hk : inst.T ≤ k) (j : Fin (inst.n + 1)) (s : S) :
    assortBidPriceLiteral inst k j s = 0 := by
  rw [assortBidPriceLiteral]
  exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_le_of_gt hlt hk)

lemma assortBidPriceLiteral_step_of_last {S : Type*} [Fintype S] (inst : AssortInstance S)
    (hT : inst.T = 1) (j : Fin (inst.n + 1)) (s : S) :
    assortBidPriceLiteral inst 0 j s =
      ∑ j' ∈ optAssortSet inst 0 s,
        inst.phi (optAssortSet inst 0 s) s j' *
          posPart (inst.r j' - assortBidThreshold inst 0 j' s) := by
  conv_lhs => rw [assortBidPriceLiteral]
  rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hT ▸ Nat.zero_lt_one))]; dsimp only
  have hnext0 : ∀ j' s', assortBidPriceLiteral inst 1 j' s' = 0 := fun j' s' ↦
    assortBidPriceLiteral_of_le inst (hT ▸ le_rfl) j' s'
  have hbp10 : ∀ j' s', assortBidPrice inst 1 j' s' = 0 := fun j' s' ↦
    assortBidPrice_of_le inst (hT ▸ le_rfl) j' s'
  have hthr_eq : assortBidThresholdOf inst 0 (fun j' s' ↦ assortBidPriceLiteral inst 1 j' s') =
      assortBidThreshold inst 0 := by
    funext j' s'; rw [assortBidThresholdOf_def, assortBidThreshold_def]; simp [hnext0, hbp10]
  have htr0 : ∑ s' : S, (inst.trans 0 s s').toReal * assortBidPriceLiteral inst 1 j s' = 0 := by
    simp [hnext0]
  rw [htr0, zero_add, hthr_eq]
  set A₁ := literalRepairedOptSet inst (assortBidThreshold inst 0) s
  set A₂ := optAssortSet inst 0 s
  have hsp1 := literalRepairedOptSet_spec inst (thresh := assortBidThreshold inst 0)
    (assortBidThreshold_zero_prod inst 0 s)
  have heq : (∑ j' ∈ A₁, inst.phi A₁ s j' * (inst.r j' - assortBidThreshold inst 0 j' s)) =
      ∑ j' ∈ A₂, inst.phi A₂ s j' * (inst.r j' - assortBidThreshold inst 0 j' s) :=
    le_antisymm (by simpa [assortSetMargin_def] using
        optAssortSet_le inst ((posMarginAssort_iff inst).mpr hsp1.1))
      (hsp1.2 A₂ ((posMarginAssort_iff inst).mp (optAssortSet_posMargin inst 0 s)))
  have hrw1 : (∑ j' ∈ A₁, inst.phi A₁ s j' * posPart (inst.r j' - assortBidThreshold inst 0 j' s)) =
      ∑ j' ∈ A₁, inst.phi A₁ s j' * (inst.r j' - assortBidThreshold inst 0 j' s) :=
    Finset.sum_congr rfl fun j' hj' ↦ by rw [posPart_apply, max_eq_left (hsp1.1.2 j' hj')]
  have hrw2 : (∑ j' ∈ A₂, inst.phi A₂ s j' * posPart (inst.r j' - assortBidThreshold inst 0 j' s)) =
      ∑ j' ∈ A₂, inst.phi A₂ s j' * (inst.r j' - assortBidThreshold inst 0 j' s) :=
    Finset.sum_congr rfl fun j' hj' ↦ by
      rw [posPart_apply, max_eq_left (optAssortSet_margin_nonneg inst 0 s hj')]
  rw [hrw1, hrw2, heq]

/-- Concrete 1-period, 1-resource, 2-non-null-product uniform MNL assortment instance (`C = ![1]`,
`r = ![0, 1, 1]`) refuting `lem:assortlowerbound` for the literal `eqn:052202` recursion. -/
@[expose, reducible] noncomputable def literal052202Inst : AssortInstance Unit where
  T := 1; m := 1; n := 2; C := ![1]; hC := fun i ↦ by fin_cases i; norm_num
  r := ![0, 1, 1]; hr0 := rfl; a := fun j _ ↦ j != 0; ha0 := fun _ ↦ rfl
  feasible := {A | (0 : Fin 3) ∈ A}; feasible_null := Finset.mem_singleton_self 0
  mem_null_of_feasible := fun _ h ↦ h; feasible_subset := fun _ h0B _ ↦ h0B
  phi := fun A _ j ↦ if j ∈ A then (1 : ℝ) / (A.card : ℝ) else 0
  phi_nonneg := fun _ _ _ ↦ by split_ifs <;> positivity
  phi_eq_zero_of_not_mem := fun _ _ _ hj ↦ by simp [hj]
  phi_sum_one := fun A _ hA ↦ by
    have hcard : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨0, hA⟩
    rw [Finset.sum_congr rfl (fun j hj ↦ ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hj)),
      Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hcard.ne']
  phi_substitutable := fun A _ j j' _ _ hj hj' ↦ by
    rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (Finset.mem_insert_of_mem hj)),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hj), Finset.card_insert_of_notMem hj']
    have hpos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨j, hj⟩
    push_cast; exact one_div_le_one_div_of_le hpos (by linarith)
  initDist := PMF.pure (); trans := fun _ _ ↦ PMF.pure ()

/-- **Item (3a) (`lem:assortlowerbound`, `paper.tex:545`, `1089`)**: on `literal052202Inst` with
positive integer capacity `C = ![1]`, the literal `eqn:052202` bid-price sum strictly exceeds
`assortExpectedReward inst (assortBidPricePolicy inst)` (`2 / 3 < 2`), even when restricting the sum
strictly to non-null products `j.succ` (`2 / 3 < 4 / 3`). -/
theorem lem_assortlowerbound_false_literal_eqn052202 :
    (∀ i : Fin literal052202Inst.m, ∃ k : ℕ, 0 < k ∧ literal052202Inst.C i = k) ∧
    assortExpectedReward literal052202Inst (assortBidPricePolicy literal052202Inst) = 2 / 3 ∧
    (∑ s : Unit, (literal052202Inst.initDist s).toReal *
      ∑ j : Fin 3, assortBidPriceLiteral literal052202Inst 0 j s) = 2 ∧
    (∑ s : Unit, (literal052202Inst.initDist s).toReal *
      ∑ j : Fin 2, assortBidPriceLiteral literal052202Inst 0 j.succ s) = 4 / 3 ∧
    assortExpectedReward literal052202Inst (assortBidPricePolicy literal052202Inst) <
      (∑ s : Unit, (literal052202Inst.initDist s).toReal *
        ∑ j : Fin 3, assortBidPriceLiteral literal052202Inst 0 j s) ∧
    assortExpectedReward literal052202Inst (assortBidPricePolicy literal052202Inst) <
      (∑ s : Unit, (literal052202Inst.initDist s).toReal *
        ∑ j : Fin 2, assortBidPriceLiteral literal052202Inst 0 j.succ s) := by
  have hCint : ∀ i : Fin literal052202Inst.m, ∃ k : ℕ, 0 < k ∧ literal052202Inst.C i = k :=
    fun i ↦ by fin_cases i; exact ⟨1, Nat.one_pos, by simp⟩
  have hthr0 : ∀ j : Fin 3, assortBidThreshold literal052202Inst 0 j () = 0 := fun j ↦ by
    rw [assortBidThreshold_def]
    exact Finset.sum_eq_zero fun s' _ ↦ by
      simp [assortBidPrice_of_le literal052202Inst le_rfl]
  have hm012 : assortSetMargin literal052202Inst 0 () ({0, 1, 2} : Finset (Fin 3)) = 2 / 3 := by
    rw [assortSetMargin_def,
      Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp_rw [hthr0]; simp; norm_num
  have hpos012 : PosMarginAssort literal052202Inst 0 () ({0, 1, 2} : Finset (Fin 3)) :=
    (posMarginAssort_iff literal052202Inst).mpr ⟨by simp,
      fun j _ ↦ by rw [hthr0 j, sub_zero]; fin_cases j <;> simp⟩
  have hopt_set : optAssortSet literal052202Inst 0 () = {0, 1, 2} := by
    have h0mem := literal052202Inst.mem_null_of_feasible _ (optAssortSet_feasible _ 0 ())
    have hle := optAssortSet_le literal052202Inst hpos012
    rw [hm012] at hle
    rcases finset_fin3_eq_of_zero_mem h0mem with
      ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩
    · exact heq
    · exfalso; rw [heq, assortSetMargin_def, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] at hle
      simp_rw [hthr0] at hle; simp at hle; norm_num at hle
    · exfalso; rw [heq, assortSetMargin_def, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)] at hle
      simp_rw [hthr0] at hle; simp at hle; norm_num at hle
    · exfalso; rw [heq, assortSetMargin_zero] at hle; linarith
  have hinit1 : (literal052202Inst.initDist ()).toReal = 1 := by simp
  have hrew : assortExpectedReward literal052202Inst (assortBidPricePolicy literal052202Inst) =
      2 / 3 := by
    rw [assortExpectedReward_eq_sum_policyValFrom_zero, Fintype.sum_unique, hinit1, one_mul,
      assortPolicyValFrom_step literal052202Inst _ Nat.zero_lt_one _ (fun i ↦ by
        rw [assortRemCap_zero]; exact literal052202Inst.hC i)]
    have hflt : (assortBidPricePolicy literal052202Inst).assort 0 (fun _ ↦ ()) Fin.elim0 =
        {0, 1, 2} := by
      rw [assortBidPricePolicy_assort, hopt_set]
      ext j; rw [mem_assortCapFilter_iff]; refine ⟨fun h ↦ h.1, fun hj ↦ ⟨hj, ?_⟩⟩
      rw [assortCanServe_iff]; intro i; rw [assortRemCap_zero, assortReqVal_apply]
      simp; split_ifs <;> norm_num
    have hpv1 : ∀ j' s', assortPolicyValFrom literal052202Inst
        (assortBidPricePolicy literal052202Inst) 1 (Fin.snoc (fun _ ↦ ()) s')
        (Fin.snoc Fin.elim0 j') = 0 := fun j' s' ↦ assortPolicyValFrom_of_le _ _ le_rfl _ _
    simp only [hflt, hpv1, mul_zero, Finset.sum_const_zero, add_zero]
    rw [← hm012, assortSetMargin_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hthr0 j, sub_zero]
  have hlit_val : ∀ j : Fin 3, assortBidPriceLiteral literal052202Inst 0 j () = 2 / 3 := fun j ↦ by
    rw [assortBidPriceLiteral_step_of_last literal052202Inst rfl,
      ← assortSetMargin_optAssortSet_eq_sum_posPart, hopt_set, hm012]
  have hsum3 : (∑ s : Unit, (literal052202Inst.initDist s).toReal *
      ∑ j : Fin 3, assortBidPriceLiteral literal052202Inst 0 j s) = 2 := by
    rw [Fintype.sum_unique, hinit1, one_mul, Fin.sum_univ_three, hlit_val 0, hlit_val 1,
      hlit_val 2]; norm_num
  have hsum2 : (∑ s : Unit, (literal052202Inst.initDist s).toReal *
      ∑ j : Fin 2, assortBidPriceLiteral literal052202Inst 0 j.succ s) = 4 / 3 := by
    rw [Fintype.sum_unique, hinit1, one_mul, Fin.sum_univ_two, hlit_val (0 : Fin 2).succ,
      hlit_val (1 : Fin 2).succ]; norm_num
  exact ⟨hCint, hrew, hsum3, hsum2, by linarith, by linarith⟩

/-- Literal `eqn:050701` objective `∑_{j ∈ A} φ_j(A, s) [r_j - τ^t_j(s)]^+`. -/
noncomputable def assortLiteralSetVal {S : Type*} [Fintype S] (inst : AssortInstance S)
    (t : ℕ) (s : S) (A : Finset (Fin (inst.n + 1))) : ℝ :=
  ∑ j ∈ A, inst.phi A s j * posPart (inst.r j - assortBidThreshold inst t j s)

lemma assortLiteralSetVal_def {S : Type*} [Fintype S] (inst : AssortInstance S)
    (t : ℕ) (s : S) (A : Finset (Fin (inst.n + 1))) :
    assortLiteralSetVal inst t s A =
      ∑ j ∈ A, inst.phi A s j * posPart (inst.r j - assortBidThreshold inst t j s) := by rfl

/-- Literal `eqn:050701` assortment maximizing `assortLiteralSetVal inst t s` over `inst.feasible`,
breaking ties in favor of maximum `Finset.card`. -/
noncomputable def literalOptAssortSet {S : Type*} [Fintype S] (inst : AssortInstance S)
    (t : ℕ) (s : S) : Finset (Fin (inst.n + 1)) := by
  classical
  let cands := Finset.univ.filter fun A ↦ A ∈ inst.feasible
  have hne : cands.Nonempty := ⟨{0}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inst.feasible_null⟩⟩
  let ties := cands.filter fun A ↦
    assortLiteralSetVal inst t s A = cands.sup' hne (assortLiteralSetVal inst t s)
  have hties : ties.Nonempty :=
    let ⟨A, hA, hmax⟩ := Finset.exists_mem_eq_sup' hne (assortLiteralSetVal inst t s)
    ⟨A, Finset.mem_filter.mpr ⟨hA, hmax.symm⟩⟩
  exact Classical.choose (Finset.exists_max_image ties Finset.card hties)

private lemma literalOptAssortSet_spec {S : Type*} [Fintype S] (inst : AssortInstance S)
    (t : ℕ) (s : S) :
    literalOptAssortSet inst t s ∈ inst.feasible ∧
    (∀ A ∈ inst.feasible,
      assortLiteralSetVal inst t s A ≤
        assortLiteralSetVal inst t s (literalOptAssortSet inst t s)) ∧
    (∀ A ∈ inst.feasible,
      assortLiteralSetVal inst t s (literalOptAssortSet inst t s) ≤ assortLiteralSetVal inst t s A →
      A.card ≤ (literalOptAssortSet inst t s).card) := by
  classical
  let cands := Finset.univ.filter fun A ↦ A ∈ inst.feasible
  have hne : cands.Nonempty := ⟨{0}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inst.feasible_null⟩⟩
  let ties := cands.filter fun A ↦
    assortLiteralSetVal inst t s A = cands.sup' hne (assortLiteralSetVal inst t s)
  have hties : ties.Nonempty :=
    let ⟨A, hA, hmax⟩ := Finset.exists_mem_eq_sup' hne (assortLiteralSetVal inst t s)
    ⟨A, Finset.mem_filter.mpr ⟨hA, hmax.symm⟩⟩
  have hsp := Classical.choose_spec (Finset.exists_max_image ties Finset.card hties)
  change literalOptAssortSet inst t s ∈ ties ∧ ∀ B ∈ ties, B.card ≤ _ at hsp
  have hval : assortLiteralSetVal inst t s (literalOptAssortSet inst t s) =
      cands.sup' hne (assortLiteralSetVal inst t s) := (Finset.mem_filter.mp hsp.1).2
  refine ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hsp.1).1).2,
    fun A hA ↦ hval ▸ Finset.le_sup' (assortLiteralSetVal inst t s)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩),
    fun A hA hmax ↦ hsp.2 A (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩, le_antisymm
        (Finset.le_sup' (assortLiteralSetVal inst t s)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)) (hval ▸ hmax)⟩)⟩

/-- Literal `eqn:050701` policy (`alg:assortBMP` without negative-margin pruning). -/
noncomputable def assortLiteral050701Policy {S : Type*} [Fintype S] (inst : AssortInstance S) :
    AssortOnlinePolicy inst where
  assort t h d :=
    assortCapFilter inst (assortRemCap inst d) (literalOptAssortSet inst t (h (Fin.last t)))
  assort_feasible t _ h _ hc := assortFeasibleCap_assortCapFilter inst
    (literalOptAssortSet_spec inst t (h (Fin.last t))).1 hc

lemma assortLiteral050701Policy_assort {S : Type*} [Fintype S] (inst : AssortInstance S)
    (t : ℕ) (h : Fin (t + 1) → S) (d : Fin t → Fin (inst.n + 1)) :
    (assortLiteral050701Policy inst).assort t h d =
      assortCapFilter inst (assortRemCap inst d) (literalOptAssortSet inst t (h (Fin.last t))) :=
  by rfl

/-- Concrete 2-period, 1-resource, 2-non-null-product substitutable assortment instance
(`C = ![1]`, `r = ![0, 101, 1]`, `φ({0, 1, 2}) = (0, 1/100, 99/100)`) refuting both
`lem:assortlowerbound` and `thm:assortCR` under the literal `eqn:050701` policy. -/
@[expose, reducible] noncomputable def literal050701Inst : AssortInstance Unit where
  T := 2; m := 1; n := 2; C := ![1]; hC := fun i ↦ by fin_cases i; norm_num
  r := ![0, 101, 1]; hr0 := rfl; a := fun j _ ↦ j != 0; ha0 := fun _ ↦ rfl
  feasible := {A | (0 : Fin 3) ∈ A}; feasible_null := Finset.mem_singleton_self 0
  mem_null_of_feasible := fun _ h ↦ h; feasible_subset := fun _ h0B _ ↦ h0B
  phi := fun A _ j ↦
    if (1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A then
      if j = 1 then 1 / 100 else if j = 2 then 99 / 100 else 0
    else if (1 : Fin 3) ∈ A then if j = 1 then 1 else 0
    else if (2 : Fin 3) ∈ A then if j = 2 then 1 else 0
    else if (0 : Fin 3) ∈ A then if j = 0 then 1 else 0 else 0
  phi_nonneg := fun _ _ _ ↦ by split_ifs <;> norm_num
  phi_eq_zero_of_not_mem := fun _ _ j hj ↦ by split_ifs <;> fin_cases j <;> simp_all
  phi_sum_one := fun A _ hA ↦ by
    rcases finset_fin3_eq_of_zero_mem hA with
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · rw [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]; norm_num
    · rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]; norm_num
    · rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]; norm_num
    · rw [Finset.sum_singleton]; norm_num
  phi_substitutable := fun A _ j j' hA _ hj hj' ↦ by
    rcases finset_fin3_eq_of_zero_mem hA with
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exfalso; fin_cases j' <;> simp at hj'
    · have hj'_eq : j' = 2 := by fin_cases j' <;> simp_all
      subst hj'_eq; fin_cases j <;> simp_all; norm_num
    · have hj'_eq : j' = 1 := by fin_cases j' <;> simp_all
      subst hj'_eq; fin_cases j <;> simp_all; norm_num
    · have hj_eq : j = 0 := by fin_cases j <;> simp_all
      subst hj_eq; fin_cases j' <;> simp_all
  initDist := PMF.pure (); trans := fun _ _ ↦ PMF.pure ()

private lemma literal050701_eq_01_of_ge {A : Finset (Fin 3)} (hA : A ∈ literal050701Inst.feasible)
    (hle : 101 ≤ ∑ j ∈ A, literal050701Inst.phi A () j * literal050701Inst.r j) :
    A = {0, 1} := by
  rcases finset_fin3_eq_of_zero_mem hA with
    ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exfalso; rw [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at hle; simp at hle; norm_num at hle
  · rfl
  · exfalso; rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)] at hle; simp at hle
  · exfalso; rw [Finset.sum_singleton] at hle; simp at hle; norm_num at hle

/-- Feasible policy on `literal050701Inst` offering `{0, 1}` at period `0` (`{0}` at `1`). -/
noncomputable def assortOffer01Policy : AssortOnlinePolicy literal050701Inst where
  assort t _ d :=
    assortCapFilter literal050701Inst (assortRemCap literal050701Inst d)
      (if t = 0 then {0, 1} else {0})
  assort_feasible t _ _ _ hc :=
    assortFeasibleCap_assortCapFilter literal050701Inst
      (show (if t = 0 then ({0, 1} : Finset (Fin 3)) else {0}) ∈ literal050701Inst.feasible by
        change (0 : Fin 3) ∈ (if t = 0 then ({0, 1} : Finset (Fin 3)) else {0})
        split_ifs <;> simp) hc

/-- **Item (3b) (`lem:assortlowerbound`, `thm:assortCR`, `paper.tex:549`, `571`, `1089`)**: on
`literal050701Inst`, `{0, 1, 2}` attains the literal `eqn:050701` supremum `0` over all `A ∈ ℱ`,
`assortLiteral050701Policy` earns `2` against `∑ j, ν^1_j = 101` and `assortOptReward ≥ 101`,
refuting both `lem:assortlowerbound` (`2 < 101`) and `thm:assortCR` (`(1 + 1) * 2 = 4 < 101`). -/
theorem lem_assortlowerbound_and_CR_false_literal_eqn050701 :
    (∀ i : Fin literal050701Inst.m, ∃ k : ℕ, 0 < k ∧ literal050701Inst.C i = k) ∧
    assortMaxResources literal050701Inst = 1 ∧
    (∀ A ∈ literal050701Inst.feasible,
      assortLiteralSetVal literal050701Inst 0 () A = 0) ∧
    assortLiteralSetVal literal050701Inst 0 () {0, 1, 2} = 0 ∧
    assortExpectedReward literal050701Inst (assortLiteral050701Policy literal050701Inst) = 2 ∧
    (∑ j : Fin 3, assortBidPrice literal050701Inst 0 j ()) = 101 ∧
    101 ≤ assortOptReward literal050701Inst ∧
    assortExpectedReward literal050701Inst (assortLiteral050701Policy literal050701Inst) <
      (∑ s : Unit, (literal050701Inst.initDist s).toReal *
        ∑ j : Fin 3, assortBidPrice literal050701Inst 0 j s) ∧
    (1 + (assortMaxResources literal050701Inst : ℝ)) *
        assortExpectedReward literal050701Inst (assortLiteral050701Policy literal050701Inst) <
      assortOptReward literal050701Inst := by
  have hCint : ∀ i : Fin literal050701Inst.m, ∃ k : ℕ, 0 < k ∧ literal050701Inst.C i = k :=
    fun i ↦ by fin_cases i; exact ⟨1, Nat.one_pos, by simp⟩
  have hmaxRes : assortMaxResources literal050701Inst = 1 := by
    refine le_antisymm ?_ ?_
    · rw [assortMaxResources_def, maxResources_def]
      exact Finset.sup_le fun j _ ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin 1)
    · have h1 : assortReqSet literal050701Inst 1 = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun i ↦ (mem_assortReqSet_iff _).mpr (by fin_cases i; rfl)
      calc 1 = (Finset.univ : Finset (Fin 1)).card := (Fintype.card_fin 1).symm
        _ = (assortReqSet literal050701Inst 1).card := by rw [h1]
        _ ≤ assortMaxResources literal050701Inst := card_assortReqSet_le_assortMaxResources _ 1
  have hbp2 : ∀ j s, assortBidPrice literal050701Inst 2 j s = 0 := fun j s ↦
    assortBidPrice_of_le literal050701Inst le_rfl j s
  have hthr1 : ∀ j : Fin 3, assortBidThreshold literal050701Inst 1 j () = 0 := fun j ↦ by
    rw [assortBidThreshold_def]
    exact Finset.sum_eq_zero fun s' _ ↦ by simp [hbp2]
  have hm1_01 : assortSetMargin literal050701Inst 1 () ({0, 1} : Finset (Fin 3)) = 101 := by
    rw [assortSetMargin_def, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp_rw [hthr1]; simp
  have hopt1 : optAssortSet literal050701Inst 1 () = {0, 1} := by
    have hpos : PosMarginAssort literal050701Inst 1 () ({0, 1} : Finset (Fin 3)) :=
      (posMarginAssort_iff literal050701Inst).mpr ⟨by simp, fun j hj ↦ by
        rw [hthr1 j, sub_zero]; fin_cases j <;> simp at hj ⊢⟩
    have hle := optAssortSet_le literal050701Inst hpos
    rw [hm1_01, assortSetMargin_def] at hle; simp_rw [hthr1, sub_zero] at hle
    exact literal050701_eq_01_of_ge (optAssortSet_feasible _ 1 ()) hle
  have hbp1_val : assortBidPrice literal050701Inst 1 0 () = 0 ∧
      assortBidPrice literal050701Inst 1 1 () = 101 ∧
      assortBidPrice literal050701Inst 1 2 () = 0 := by
    have step1 : ∀ j : Fin 3, assortBidPrice literal050701Inst 1 j () =
        if j ∈ ({0, 1} : Finset (Fin 3)) then
          literal050701Inst.phi {0, 1} () j * posPart (literal050701Inst.r j - 0) else 0 :=
      fun j ↦ by
        rw [assortBidPrice_step literal050701Inst Nat.one_lt_two, hopt1, hthr1 j]; simp [hbp2]
    exact ⟨by rw [step1 0]; simp, by rw [step1 1]; simp [posPart_apply], by rw [step1 2]; simp⟩
  have hprod0 : assortProdSet literal050701Inst 0 = {1, 2} := by
    ext j; rw [mem_assortProdSet_iff]; fin_cases j <;> decide
  have htr1 : (literal050701Inst.trans 0 () ()).toReal = 1 := by simp
  have hthr0_0 : assortBidThreshold literal050701Inst 0 0 () = 0 :=
    assortBidThreshold_zero_prod literal050701Inst 0 ()
  have hthr0_12 : ∀ j : Fin 3, j ≠ 0 → assortBidThreshold literal050701Inst 0 j () = 101 := by
    intro j hj
    have hreq : assortReqSet literal050701Inst j = {0} :=
      Finset.eq_univ_iff_forall.mpr fun i ↦ (mem_assortReqSet_iff _).mpr (by
        fin_cases i; have h : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
        rcases h with rfl | rfl <;> rfl)
    rw [assortBidThreshold_def, Fintype.sum_unique, htr1, one_mul, hreq, Finset.sum_singleton,
      hprod0, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hbp1_val.2.1, hbp1_val.2.2]; simp
  have hpp0 : ∀ j : Fin 3,
      posPart (literal050701Inst.r j - assortBidThreshold literal050701Inst 0 j ()) = 0 := by
    intro j
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [hthr0_0, posPart_apply]; simp
    · rw [hthr0_12 1 (by decide), posPart_apply]; simp
    · rw [hthr0_12 2 (by decide), posPart_apply]; simp
  have hlit0_all : ∀ A ∈ literal050701Inst.feasible,
      assortLiteralSetVal literal050701Inst 0 () A = 0 := fun A _ ↦ by
    rw [assortLiteralSetVal_def]; exact Finset.sum_eq_zero fun j _ ↦ by rw [hpp0 j, mul_zero]
  have hlit0_012 : assortLiteralSetVal literal050701Inst 0 () {0, 1, 2} = 0 :=
    hlit0_all {0, 1, 2} (by simp)
  have hlitSet0 : literalOptAssortSet literal050701Inst 0 () = {0, 1, 2} := by
    have hcard := (literalOptAssortSet_spec literal050701Inst 0 ()).2.2 {0, 1, 2} (by simp)
      (by rw [hlit0_all _ (literalOptAssortSet_spec _ 0 ()).1, hlit0_012])
    have h3 : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
    rw [h3] at hcard ⊢
    exact Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _)
      (by simpa [Fintype.card_fin] using hcard))
  have hlitSet1 : literalOptAssortSet literal050701Inst 1 () = {0, 1} := by
    have hval01 : assortLiteralSetVal literal050701Inst 1 () {0, 1} = 101 := by
      rw [assortLiteralSetVal_def, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      simp_rw [hthr1]; simp [posPart_apply]
    have hle := (literalOptAssortSet_spec literal050701Inst 1 ()).2.1 {0, 1} (by simp)
    rw [hval01, assortLiteralSetVal_def] at hle; simp_rw [hthr1, sub_zero] at hle
    have heq : (∑ j ∈ literalOptAssortSet literal050701Inst 1 (),
        literal050701Inst.phi (literalOptAssortSet literal050701Inst 1 ()) () j *
          posPart (literal050701Inst.r j)) =
        ∑ j ∈ literalOptAssortSet literal050701Inst 1 (),
          literal050701Inst.phi (literalOptAssortSet literal050701Inst 1 ()) () j *
            literal050701Inst.r j :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [posPart_apply, max_eq_left (by fin_cases j <;> simp)]
    rw [heq] at hle
    exact literal050701_eq_01_of_ge (literalOptAssortSet_spec _ 1 ()).1 hle
  have hinit1 : (literal050701Inst.initDist ()).toReal = 1 := by simp
  have hrew_lit : assortExpectedReward literal050701Inst
      (assortLiteral050701Policy literal050701Inst) = 2 := by
    let π := assortLiteral050701Policy literal050701Inst
    rw [assortExpectedReward_eq_sum_policyValFrom_zero, Fintype.sum_unique, hinit1, one_mul,
      assortPolicyValFrom_step literal050701Inst π Nat.zero_lt_two _ (fun i ↦ by
        rw [assortRemCap_zero]; exact literal050701Inst.hC i)]
    have hA0 : π.assort 0 (fun _ ↦ ()) Fin.elim0 = {0, 1, 2} := by
      rw [assortLiteral050701Policy_assort, hlitSet0]
      ext j; rw [mem_assortCapFilter_iff]; refine ⟨fun h ↦ h.1, fun hj ↦ ⟨hj, ?_⟩⟩
      rw [assortCanServe_iff]; intro i; rw [assortRemCap_zero, assortReqVal_apply]
      simp; split_ifs <;> norm_num
    have hpv1_zero : ∀ j : Fin 3, j ≠ 0 → assortPolicyValFrom literal050701Inst π 1
        (Fin.snoc (fun _ ↦ ()) ()) (Fin.snoc Fin.elim0 j) = 0 := fun j hj0 ↦ by
      have hrem_nn : ∀ i, 0 ≤ assortRemCap literal050701Inst (Fin.snoc Fin.elim0 j) i := fun i ↦ by
        rw [assortRemCap_snoc, assortRemCap_zero, assortConsumeCap_apply, assortReqVal_apply]
        simp; split_ifs <;> norm_num
      rw [assortPolicyValFrom_step literal050701Inst π Nat.one_lt_two _ hrem_nn]
      have hA1 : π.assort 1 (Fin.snoc (fun _ ↦ ()) ()) (Fin.snoc Fin.elim0 j) = {0} := by
        rw [assortLiteral050701Policy_assort, Fin.snoc_last, hlitSet1]
        ext j'; rw [mem_assortCapFilter_iff, assortCanServe_iff]
        have hj' : j' = 0 ∨ j' = 1 ∨ j' = 2 := by fin_cases j' <;> simp
        have hj12 : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
        rcases hj12 with rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
          simp [assortRemCap_snoc, assortRemCap_zero, assortConsumeCap_apply, assortReqVal_apply]
      have hpv2 : ∀ h2 d2, assortPolicyValFrom literal050701Inst π 2 h2 d2 = 0 := fun h2 d2 ↦
        assortPolicyValFrom_of_le literal050701Inst π le_rfl h2 d2
      dsimp only; rw [hA1, Finset.sum_singleton]; simp_rw [hpv2]; simp
    rw [hA0, Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp only [Fintype.sum_unique, htr1, one_mul,
      hpv1_zero 1 (by decide), hpv1_zero 2 (by decide), add_zero]; simp; norm_num
  have hbp0_sum : (∑ j : Fin 3, assortBidPrice literal050701Inst 0 j ()) = 101 := by
    have hstep0 : ∀ j : Fin 3, assortBidPrice literal050701Inst 0 j () =
        assortBidPrice literal050701Inst 1 j () := fun j ↦ by
      rw [assortBidPrice_step literal050701Inst Nat.zero_lt_two, Fintype.sum_unique, htr1, one_mul,
        hpp0 j, mul_zero, ite_self, add_zero]
    simp_rw [hstep0]; rw [Fin.sum_univ_three, hbp1_val.1, hbp1_val.2.1, hbp1_val.2.2]; norm_num
  have hopt_ge : 101 ≤ assortOptReward literal050701Inst := by
    have halt : assortExpectedReward literal050701Inst assortOffer01Policy = 101 := by
      rw [assortExpectedReward_eq_sum_policyValFrom_zero, Fintype.sum_unique, hinit1, one_mul,
        assortPolicyValFrom_step literal050701Inst assortOffer01Policy Nat.zero_lt_two _
          (fun i ↦ by rw [assortRemCap_zero]; exact literal050701Inst.hC i)]
      have hA0 : assortOffer01Policy.assort 0 (fun _ ↦ ()) Fin.elim0 = {0, 1} := by
        dsimp [assortOffer01Policy]; ext j; rw [mem_assortCapFilter_iff]
        refine ⟨fun h ↦ by simpa using h.1, fun hj ↦ ⟨by simpa using hj, ?_⟩⟩
        rw [assortCanServe_iff]; intro i; rw [assortRemCap_zero, assortReqVal_apply]
        simp; split_ifs <;> norm_num
      have hA1 : assortOffer01Policy.assort 1 (Fin.snoc (fun _ ↦ ()) ())
          (Fin.snoc Fin.elim0 1) = {0} := by
        dsimp [assortOffer01Policy]; ext j; rw [mem_assortCapFilter_iff]
        refine ⟨fun h ↦ by simpa using h.1, fun hj ↦ ⟨by simpa using hj, ?_⟩⟩
        rw [assortCanServe_iff]; intro i
        rw [assortRemCap_snoc, assortRemCap_zero, assortConsumeCap_apply]
        have hj0 : j = 0 := Finset.mem_singleton.mp hj
        subst hj0; rw [assortReqVal_zero]; simp
      have hpv1 : assortPolicyValFrom literal050701Inst assortOffer01Policy 1
          (Fin.snoc (fun _ ↦ ()) ()) (Fin.snoc Fin.elim0 1) = 0 := by
        rw [assortPolicyValFrom_step literal050701Inst assortOffer01Policy Nat.one_lt_two _
          (fun i ↦ by
            rw [assortRemCap_snoc, assortRemCap_zero, assortConsumeCap_apply, assortReqVal_apply]
            simp)]
        have hpv2 : ∀ h2 d2,
            assortPolicyValFrom literal050701Inst assortOffer01Policy 2 h2 d2 = 0 :=
          fun h2 d2 ↦ assortPolicyValFrom_of_le literal050701Inst _ le_rfl h2 d2
        rw [hA1, Finset.sum_singleton]; simp_rw [hpv2]; simp
      rw [hA0, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      simp only [Fintype.sum_unique, htr1, one_mul, hpv1, add_zero]; simp
    exact halt ▸ assortExpectedReward_le_optReward literal050701Inst assortOffer01Policy
  have hsum_init : (∑ s : Unit, (literal050701Inst.initDist s).toReal *
      ∑ j : Fin 3, assortBidPrice literal050701Inst 0 j s) = 101 := by
    rw [Fintype.sum_unique, hinit1, one_mul, hbp0_sum]
  exact ⟨hCint, hmaxRes, hlit0_all, hlit0_012, hrew_lit, hbp0_sum, hopt_ge,
    by linarith, by rw [hmaxRes, hrew_lit]; norm_num at *; linarith⟩

end LiteralAssortmentCounterexamples

/-! ### 3. Literal High-Variance ADP–Fluid LP Comparison Counterexample -/

section LiteralHVGapCounterexample

/-- Concrete 2-period, 1-resource, 1-product high-variance instance (`C = ![1]`, `r = ![1]`,
`a = true`, `D = PMF.pure 2`, `λ = 1`) refuting `paper.tex:785` (`adpLPVal ≤ ufLPVal`) and
the literal `eqn:043101`–`eqn:043102` construction at `t = T` (`paper.tex:809–830`). -/
@[expose, reducible] noncomputable def hvLiteralLPGapInst : HVModel where
  T := 2
  m := 1
  n := 1
  C := ![1]
  hC := fun i ↦ by fin_cases i; norm_num
  r := ![1]
  a := fun _ _ ↦ true
  D := PMF.pure 2
  hD0 := by
    classical
    rw [PMF.pure_apply]
    simp
  lam := fun _ _ ↦ 1
  hlam_nn := fun _ _ ↦ zero_le_one
  hlam_sum := fun _ ↦ by simp

/-- Literal `eqn:043102` backward recursion without the last-active-period `+ ∑_{i ∈ 𝒜_j} μ_i`
boundary term (`paper.tex:813`). -/
noncomputable def hvADPThetaLiteralAux (hv : HVModel) (y : Fin hv.T → Fin hv.n → ℝ)
    (t : ℕ) : Fin (hv.n + 1) → ℝ :=
  if ht : t < hv.T then Fin.cases 0 fun j ↦
    @ite ℝ (arrivalProb hv t = 0) (Classical.propDecidable _) 0
      (y ⟨t, ht⟩ j / arrivalProb hv t + survivalRate hv t *
        ∑ j' : Fin hv.n, hv.lam (t + 1) j' * hvADPThetaLiteralAux hv y (t + 1) j'.succ)
  else fun _ ↦ 0
termination_by hv.T - t

/-- Literal `eqn:043102` ADP intercept parameters `θ̂^t` (`paper.tex:811–814`). -/
noncomputable def hvADPThetaLiteral (hv : HVModel) (y : Fin hv.T → Fin hv.n → ℝ)
    (t : Fin (hvNRMInstance hv).T) : Fin (hv.n + 1) → ℝ :=
  hvADPThetaLiteralAux hv y t.1

private lemma hvADPThetaLiteralAux_succ (hv : HVModel) (y : Fin hv.T → Fin hv.n → ℝ)
    {t : ℕ} (ht : t < hv.T) (j : Fin hv.n) :
    hvADPThetaLiteralAux hv y t j.succ =
      @ite ℝ (arrivalProb hv t = 0) (Classical.propDecidable _) 0
        (y ⟨t, ht⟩ j / arrivalProb hv t + survivalRate hv t *
          ∑ j' : Fin hv.n, hv.lam (t + 1) j' * hvADPThetaLiteralAux hv y (t + 1) j'.succ) := by
  conv_lhs => rw [hvADPThetaLiteralAux]
  simp only [ht, ↓reduceDIte, Fin.cases_succ]

private lemma hvADPThetaLiteralAux_of_le (hv : HVModel) (y : Fin hv.T → Fin hv.n → ℝ)
    {t : ℕ} (ht : hv.T ≤ t) (s : Fin (hv.n + 1)) :
    hvADPThetaLiteralAux hv y t s = 0 := by
  conv_lhs => rw [hvADPThetaLiteralAux]
  simp [not_lt.mpr ht]

private lemma hvLiteralLPGap_arrivalProb_one : arrivalProb hvLiteralLPGapInst 1 = 1 := by
  classical
  rw [arrivalProb_def, Finset.sum_range_succ, Finset.sum_range_one]
  change 1 - (((PMF.pure 2 0).toReal) + ((PMF.pure 2 1).toReal)) = 1
  simp [PMF.pure_apply]

private lemma hvLiteralLPGap_survivalRate_zero : survivalRate hvLiteralLPGapInst 0 = 1 := by
  classical
  rw [survivalRate_def, arrivalProb_zero, hvLiteralLPGap_arrivalProb_one]; simp

/-- Exact fluid LP value `V^{UF} = 1` on `hvLiteralLPGapInst`. -/
theorem hvLiteralLPGap_ufLPVal_eq : ufLPVal hvLiteralLPGapInst = 1 := by
  rw [ufLPVal_def]; refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, fun _ _ ↦ 0, isUFFeasible_iff.mpr ⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩,
      fun i ↦ by fin_cases i; simp [hvLiteralLPGapInst]⟩, by simp [ufObj_def]⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hcap := (isUFFeasible_iff.mp hx).2 0
    have hcap' : x 0 0 + x 1 0 ≤ 1 := by
      simpa [hvLiteralLPGapInst, Fin.sum_univ_two, Fin.sum_univ_one] using hcap
    have hobj : ufObj hvLiteralLPGapInst x = x 0 0 + x 1 0 := by
      rw [ufObj_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
      simp [arrivalProb_zero, hvLiteralLPGap_arrivalProb_one, hvLiteralLPGapInst]
    linarith
  · let x₀ : Fin hvLiteralLPGapInst.T → Fin hvLiteralLPGapInst.n → ℝ :=
      fun t _ ↦ if t = 0 then 1 else 0
    have hx₀ : IsUFFeasible hvLiteralLPGapInst x₀ := isUFFeasible_iff.mpr ⟨fun t j ↦ by
        fin_cases t <;> fin_cases j <;> simp [x₀, hvLiteralLPGapInst],
      fun i ↦ by fin_cases i; simp [x₀, hvLiteralLPGapInst]⟩
    have hobj₀ : ufObj hvLiteralLPGapInst x₀ = 1 := by
      rw [ufObj_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
      simp [x₀, arrivalProb_zero, hvLiteralLPGap_arrivalProb_one, hvLiteralLPGapInst]
    exact hobj₀ ▸ le_csSup (ufLPVal_bddAbove hvLiteralLPGapInst) ⟨x₀, hx₀, rfl⟩

/-- Every dual-optimal solution `(y*, μ*)` of `lp:DualUF` on `hvLiteralLPGapInst` satisfies
`μ* 0 = 1` and `y* t 0 = 0` (`t ∈ Fin 2`). -/
theorem hvLiteralLPGap_dual_unique {y : Fin hvLiteralLPGapInst.T → Fin hvLiteralLPGapInst.n → ℝ}
    {μ : Fin hvLiteralLPGapInst.m → ℝ} (hdual : IsDualUFFeasible hvLiteralLPGapInst y μ)
    (hobj : dualUFObj hvLiteralLPGapInst y μ ≤ 1) :
    μ 0 = 1 ∧ ∀ t : Fin hvLiteralLPGapInst.T, y t 0 = 0 := by
  obtain ⟨hy, hμ, hcon⟩ := isDualUFFeasible_iff.mp hdual
  have hc0 : 1 - μ 0 ≤ y 0 0 := by
    simpa [hvLiteralLPGapInst, arrivalProb_zero, Fin.sum_univ_one] using hcon 0 0
  have hc1 : 1 - μ 0 ≤ y 1 0 := by
    simpa [hvLiteralLPGapInst, hvLiteralLPGap_arrivalProb_one, Fin.sum_univ_one] using hcon 1 0
  have hd : y 0 0 + y 1 0 + μ 0 ≤ 1 := by
    simpa [dualUFObj_def, hvLiteralLPGapInst, Fin.sum_univ_two, Fin.sum_univ_one] using hobj
  have hy0 := hy 0 0; have hy1 := hy 1 0; have hμ0 := hμ 0
  refine ⟨by linarith, fun t ↦ ?_⟩
  rcases t with ⟨_ | _ | k, hk⟩
  · change y 0 0 = 0; linarith
  · change y 1 0 = 0; linarith
  · exfalso; change _ < 2 at hk; omega

/-- **Item (2a) (`eqn:043101`–`eqn:043102`, `paper.tex:809–830`)**: for every optimal dual
`(y*, μ*)` of `lp:DualUF` on `hvLiteralLPGapInst`, the literal construction
`(hvADPThetaLiteral, hvADPBeta)` violates `const:ADP` at `t = T` (`t = 1`). -/
theorem hvADPLiteral_not_isADPFeasible
    {y : Fin hvLiteralLPGapInst.T → Fin hvLiteralLPGapInst.n → ℝ}
    {μ : Fin hvLiteralLPGapInst.m → ℝ} (hdual : IsDualUFFeasible hvLiteralLPGapInst y μ)
    (hobj : dualUFObj hvLiteralLPGapInst y μ ≤ ufLPVal hvLiteralLPGapInst) :
    ¬ IsADPFeasible (hvNRMInstance hvLiteralLPGapInst)
        (hvADPThetaLiteral hvLiteralLPGapInst y) (hvADPBeta hvLiteralLPGapInst μ) := by
  intro hfeas
  obtain ⟨_, hy⟩ := hvLiteralLPGap_dual_unique hdual (hobj.trans_eq hvLiteralLPGap_ufLPVal_eq)
  rw [isADPFeasible_def] at hfeas
  let t1 : Fin (hvNRMInstance hvLiteralLPGapInst).T := ⟨1, by rw [hvNRMInstance_T]; decide⟩
  have hcon := hfeas.2.2 t1 (0 : Fin 1).succ
  have hleT : (hvNRMInstance hvLiteralLPGapInst).T ≤ t1.1 + 1 := by change 2 ≤ 1 + 1; decide
  have hnt : (∑ s', ((hvNRMInstance hvLiteralLPGapInst).trans 1 (0 : Fin 1).succ s').toReal *
      nextTheta (hvNRMInstance hvLiteralLPGapInst)
        (hvADPThetaLiteral hvLiteralLPGapInst y) t1 s') = 0 :=
    Finset.sum_eq_zero fun s' _ ↦ by
      rw [nextTheta_of_le (hvNRMInstance hvLiteralLPGapInst) _ hleT, mul_zero]
  have hnb : ∀ i, (∑ s', ((hvNRMInstance hvLiteralLPGapInst).trans 1 (0 : Fin 1).succ s').toReal *
      nextBeta (hvNRMInstance hvLiteralLPGapInst)
        (hvADPBeta hvLiteralLPGapInst μ) t1 i s') = 0 := fun i ↦
    Finset.sum_eq_zero fun s' _ ↦ by
      rw [nextBeta_of_le (hvNRMInstance hvLiteralLPGapInst) _ hleT, mul_zero]
  have hfirst : (∑ s', ((hvNRMInstance hvLiteralLPGapInst).trans 1 (0 : Fin 1).succ s').toReal *
      ∑ i, reqVal (hvNRMInstance hvLiteralLPGapInst)
        ((hvNRMInstance hvLiteralLPGapInst).typeOf (0 : Fin 1).succ) i *
        nextBeta (hvNRMInstance hvLiteralLPGapInst)
          (hvADPBeta hvLiteralLPGapInst μ) t1 i s') = 0 :=
    Finset.sum_eq_zero fun s' _ ↦ by
      simp_rw [nextBeta_of_le (hvNRMInstance hvLiteralLPGapInst) _ hleT]; simp
  have hθ1 : hvADPThetaLiteral hvLiteralLPGapInst y t1 (0 : Fin 1).succ = 0 := by
    classical
    rw [hvADPThetaLiteral, hvADPThetaLiteralAux_succ hvLiteralLPGapInst y (by decide : 1 < 2) 0,
      hvLiteralLPGap_arrivalProb_one]
    simp [hy, hvADPThetaLiteralAux_of_le hvLiteralLPGapInst y
      (by decide : hvLiteralLPGapInst.T ≤ 1 + 1)]
  have hr1 : (hvNRMInstance hvLiteralLPGapInst).r ((hvNRMInstance hvLiteralLPGapInst).typeOf
      (0 : Fin 1).succ) = 1 := rfl
  have hC1 : ∀ i : Fin (hvNRMInstance hvLiteralLPGapInst).m,
      (hvNRMInstance hvLiteralLPGapInst).C i = 1 := fun i ↦ by
    have hm : (hvNRMInstance hvLiteralLPGapInst).m = 1 := hvNRMInstance_m _
    have hi : i = Fin.cast hm.symm 0 := by ext; omega
    subst hi; rfl
  rw [show (t1 : Fin (hvNRMInstance hvLiteralLPGapInst).T).1 = 1 from rfl, hnt, hθ1, sub_zero,
    hr1, hfirst, sub_zero, posPart_apply, max_eq_left zero_le_one] at hcon
  simp_rw [hnb, hC1, zero_sub] at hcon
  have hnonpos : (∑ i : Fin (hvNRMInstance hvLiteralLPGapInst).m, (1 : ℝ) *
      posPart (-(hvADPBeta hvLiteralLPGapInst μ t1 i (0 : Fin 1).succ))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hnn := hvADPBeta_nonneg hvLiteralLPGapInst (isDualUFFeasible_iff.mp hdual).2.1
        t1 i (0 : Fin 1).succ
      rw [posPart_apply, one_mul, max_eq_right (neg_nonpos.mpr hnn)]
  linarith

/-- **Item (2b) (`paper.tex:785`)**: on `hvLiteralLPGapInst`, `V^{UF} = 1` while
`LP(ADP) = 2 = (1 + 1 / min_i C_i) V^{UF}`, directly refuting `LP (7) ≤ V^{UF}` (`lp:ADP`). -/
theorem hvLiteralLPGap_uf_lt_adp :
    ufLPVal hvLiteralLPGapInst = 1 ∧
    adpLPVal (hvNRMInstance hvLiteralLPGapInst) = 2 ∧
    ufLPVal hvLiteralLPGapInst < adpLPVal (hvNRMInstance hvLiteralLPGapInst) := by
  have hmin : minCap hvLiteralLPGapInst = 1 := by
    refine le_antisymm ?_ ?_
    · simpa [hvLiteralLPGapInst] using minCap_le hvLiteralLPGapInst ⟨0, Nat.one_pos⟩
    · rw [minCap_def]; split_ifs with hm
      · exact Finset.le_inf' _ _ fun i _ ↦ by fin_cases i; rfl
      · exact absurd Nat.one_pos hm
  have hadp_le : adpLPVal (hvNRMInstance hvLiteralLPGapInst) ≤ 2 := by
    have h := adpLPVal_le_one_add_inv_mul_ufLPVal hvLiteralLPGapInst Nat.one_pos
    rw [hmin, hvLiteralLPGap_ufLPVal_eq] at h; norm_num at h; exact h
  have hadp_ge : 2 ≤ adpLPVal (hvNRMInstance hvLiteralLPGapInst) := by
    rw [adpLPVal_def]
    obtain ⟨_, y, μ, -, hdual, -, -⟩ := exists_uf_primal_and_dual_optimal hvLiteralLPGapInst
    refine le_csInf ⟨_, _, _, isADPFeasible_hvADP hvLiteralLPGapInst hdual, rfl⟩ ?_
    rintro _ ⟨θ, β, hfeas, rfl⟩
    let inst := hvNRMInstance hvLiteralLPGapInst
    have ht1_lt : 1 < inst.T := by dsimp [inst]; rw [hvNRMInstance_T]; decide
    have ht0_lt : 0 < inst.T := by dsimp [inst]; rw [hvNRMInstance_T]; decide
    let t1 : Fin inst.T := ⟨1, ht1_lt⟩
    let t0 : Fin inst.T := ⟨0, ht0_lt⟩
    have hm : inst.m = 1 := hvNRMInstance_m _
    let i0 : Fin inst.m := ⟨0, by rw [hm]; decide⟩
    have hleT : inst.T ≤ t1.1 + 1 := by change 2 ≤ 1 + 1; decide
    rw [isADPFeasible_def] at hfeas
    have hcon1 := hfeas.2.2 t1 (0 : Fin 1).succ
    have hcon0 := hfeas.2.2 t0 (0 : Fin 1).succ
    have hθ1_ge : 1 ≤ θ t1 (0 : Fin 1).succ := by
      have hnt : (∑ s', (inst.trans 1 (0 : Fin 1).succ s').toReal *
          nextTheta inst θ t1 s') = 0 :=
        Finset.sum_eq_zero fun s' _ ↦ by rw [nextTheta_of_le inst θ hleT, mul_zero]
      have hfirst : (∑ s', (inst.trans 1 (0 : Fin 1).succ s').toReal * ∑ i,
          reqVal inst (inst.typeOf (0 : Fin 1).succ) i * nextBeta inst β t1 i s') = 0 :=
        Finset.sum_eq_zero fun s' _ ↦ by simp_rw [nextBeta_of_le inst β hleT]; simp
      have hr : inst.r (inst.typeOf (0 : Fin 1).succ) = 1 := rfl
      have hsum_nn : 0 ≤ ∑ i : Fin inst.m, inst.C i *
          posPart ((∑ s', (inst.trans 1 (0 : Fin 1).succ s').toReal *
            nextBeta inst β t1 i s') - β t1 i (0 : Fin 1).succ) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (inst.hC i) (posPart_nonneg _)
      rw [show (t1 : Fin inst.T).1 = 1 from rfl, hnt, sub_zero, hr, hfirst, sub_zero,
        posPart_apply, max_eq_left zero_le_one] at hcon1
      linarith
    have htr0_0 : (inst.trans 0 (0 : Fin 1).succ 0).toReal = 0 := by
      change ((hvNRMInstance hvLiteralLPGapInst).trans 0 (0 : Fin 1).succ 0).toReal = 0
      rw [hvNRMInstance_trans_succ_zero, hvLiteralLPGap_survivalRate_zero, sub_self]
    have htr0_1 : (inst.trans 0 (0 : Fin 1).succ (0 : Fin 1).succ).toReal = 1 := by
      change ((hvNRMInstance hvLiteralLPGapInst).trans 0 (0 : Fin 1).succ (0 : Fin 1).succ).toReal
        = 1
      rw [hvNRMInstance_trans_succ_succ, hvLiteralLPGap_survivalRate_zero, one_mul]
    have hnext_θ : (∑ s', (inst.trans 0 (0 : Fin 1).succ s').toReal *
        nextTheta inst θ t0 s') = θ t1 (0 : Fin 1).succ := by
      rw [Fin.sum_univ_two, show (0 : Fin 2) = 0 from rfl,
        show (1 : Fin 2) = (0 : Fin 1).succ from rfl, htr0_0, htr0_1, zero_mul, one_mul, zero_add,
        nextTheta_of_lt inst θ ht1_lt]
    have hnext_β : (∑ s', (inst.trans 0 (0 : Fin 1).succ s').toReal *
        nextBeta inst β t0 i0 s') = β t1 i0 (0 : Fin 1).succ := by
      rw [Fin.sum_univ_two, show (0 : Fin 2) = 0 from rfl,
        show (1 : Fin 2) = (0 : Fin 1).succ from rfl, htr0_0, htr0_1, zero_mul, one_mul, zero_add,
        nextBeta_of_lt inst β ht1_lt]
    have hsum_i0 : ∀ (f : Fin inst.m → ℝ), ∑ i : Fin inst.m, f i = f i0 := fun f ↦
      Finset.sum_eq_single i0 (fun i _ hi ↦ absurd (Fin.ext (by omega)) hi)
        (fun hm' ↦ absurd (Finset.mem_univ i0) hm')
    have hCi0 : inst.C i0 = 1 := rfl
    have ha0 : inst.a (inst.typeOf (0 : Fin 1).succ) i0 = true := rfl
    have hr0 : inst.r (inst.typeOf (0 : Fin 1).succ) = 1 := rfl
    have hcomm0 : (∑ s', (inst.trans 0 (0 : Fin 1).succ s').toReal * ∑ i,
        reqVal inst (inst.typeOf (0 : Fin 1).succ) i * nextBeta inst β t0 i s') =
        ∑ i, reqVal inst (inst.typeOf (0 : Fin 1).succ) i *
          ∑ s', (inst.trans 0 (0 : Fin 1).succ s').toReal * nextBeta inst β t0 i s' := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [show (t0 : Fin inst.T).1 = 0 from rfl, hnext_θ, hr0, hcomm0, hsum_i0 (fun i ↦ reqVal inst
      (inst.typeOf (0 : Fin 1).succ) i * ∑ s', (inst.trans 0 (0 : Fin 1).succ s').toReal *
        nextBeta inst β t0 i s'), hsum_i0 (fun i ↦ inst.C i *
      posPart ((∑ s', (inst.trans 0 (0 : Fin 1).succ s').toReal *
        nextBeta inst β t0 i s') - β t0 i (0 : Fin 1).succ)),
      reqVal_apply, ha0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul, hnext_β, hCi0,
      one_mul] at hcon0
    have hpos1 : 1 - β t1 i0 (0 : Fin 1).succ ≤ posPart (1 - β t1 i0 (0 : Fin 1).succ) :=
      le_posPart _
    have hpos2 : β t1 i0 (0 : Fin 1).succ - β t0 i0 (0 : Fin 1).succ ≤
        posPart (β t1 i0 (0 : Fin 1).succ - β t0 i0 (0 : Fin 1).succ) := le_posPart _
    have hobj_eq : adpObj inst θ β = θ t0 (0 : Fin 1).succ + β t0 i0 (0 : Fin 1).succ := by
      rw [adpObj_def]; split_ifs
      rw [Fin.sum_univ_two, show (0 : Fin 2) = 0 from rfl,
        show (1 : Fin 2) = (0 : Fin 1).succ from rfl, hvNRMInstance_initDist_zero, zero_mul,
        zero_add, hvNRMInstance_initDist_succ]
      change 1 * (θ t0 (0 : Fin 1).succ + ∑ i : Fin inst.m, inst.C i * β t0 i (0 : Fin 1).succ) =
        θ t0 (0 : Fin 1).succ + β t0 i0 (0 : Fin 1).succ
      rw [one_mul, hsum_i0 (fun i ↦ inst.C i * β t0 i (0 : Fin 1).succ), hCi0, one_mul]
    linarith
  exact ⟨hvLiteralLPGap_ufLPVal_eq, le_antisymm hadp_le hadp_ge,
    by linarith [hvLiteralLPGap_ufLPVal_eq]⟩

end LiteralHVGapCounterexample

attribute [nolint defsWithUnderscore]
  nonintLowerBoundInst nonintCRInst nonintCRAltPolicy outOfRangeBasisInst assortBidThresholdOf
  assortBidPriceLiteral literal052202Inst assortLiteralSetVal literalOptAssortSet
  assortLiteral050701Policy literal050701Inst assortOffer01Policy hvLiteralLPGapInst
  hvADPThetaLiteralAux hvADPThetaLiteral

end Papers.arxiv_2305_05829
