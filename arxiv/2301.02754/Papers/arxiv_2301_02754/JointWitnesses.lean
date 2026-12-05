module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, Yi-Shan Wong, "On
   Frequency-Based Optimal Portfolio with Transaction Costs", arXiv:2301.02754 (v1),
   https://arxiv.org/abs/2301.02754, DOI: https://doi.org/10.1109/LCSYS.2023.3334951. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02754.FrontierAndOnline
public import Papers.arxiv_2301_02754.TwoAssetExamples

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

This module constructs five unconditional, non-degenerate joint-hypothesis witness theorems on
concrete infinite-product Bernoulli probability spaces `(ℕ → Bool, iidBernoulliMeasure p)` and
empirical sliding-window spaces `(Fin M, empiricalWindowMeasure M)` using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* `Papers.arxiv_2301_02754.threeAssetDuplicateReturn` and
  `Papers.arxiv_2301_02754.witness_two_fund_theorem_distinct`: distinct KKT portfolios
  `Pi.single 1 1 ≠ Pi.single 2 1` in `unitSimplex 3` and two-fund mixing via `two_fund_theorem`.
* `Papers.arxiv_2301_02754.witness_necessary_survival_condition`: almost-sure survival via
  `measure_accountValue_pos_eq_one` and `necessary_survival_condition` under positive costs.
* `Papers.arxiv_2301_02754.witness_dominance_frictionless_iid`: instantiation of
  `dominance_frictionless_iid_iff` at `n = 2` verifying both sides (`≤ 1`).
* `Papers.arxiv_2301_02754.witness_jensen_gap_bound`: double-sided Jensen gap bound via
  `exists_isMaxOn_reducedFreqELG` and `reducedFreqELG_sub_le_log_integral_of_isMaxOn`.
* `Papers.arxiv_2301_02754.witness_sliding_window_online`: online sliding-window exact/approximate
  optimality, KKT equivalence, and strict wealth positivity via
  `exists_isMaxOn_slidingWindowExactELG`, `isMaxOn_slidingWindowApproxELG_iff_kkt`, and
  `onlineSlidingWindowWealth_pos`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2301_02754

/-! ### Three-asset duplicate-return carrier and two-fund witness -/

section TwoFundWitness

/-- Three-asset per-period return process at stage `k`: asset `0` is zero-interest cash (`0`),
and assets `1` and `2` are identical risky binomial assets returning `1 / 2` on `true` and
`-(1 / 2)` on `false`. -/
@[expose] noncomputable def threeAssetDuplicateReturn (k : ℕ) (ω : ℕ → Bool) (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if ω k then 1 / 2 else -(1 / 2)

/-- Functional definitional identity for `threeAssetDuplicateReturn`. -/
theorem threeAssetDuplicateReturn_def (k : ℕ) (ω : ℕ → Bool) :
    threeAssetDuplicateReturn k ω =
      fun i ↦ if i = 0 then 0 else if ω k then 1 / 2 else -(1 / 2) :=
  rfl

/-- Coordinatewise evaluation of `threeAssetDuplicateReturn`. -/
@[simp, grind =]
theorem threeAssetDuplicateReturn_apply (k : ℕ) (ω : ℕ → Bool) (i : Fin 3) :
    threeAssetDuplicateReturn k ω i =
      if i = 0 then 0 else if ω k then 1 / 2 else -(1 / 2) :=
  rfl

private lemma measurable_threeAssetDuplicateReturn (k : ℕ) :
    Measurable (threeAssetDuplicateReturn k) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hfun : (fun ω : ℕ → Bool ↦ threeAssetDuplicateReturn k ω i) =
      (fun b : Bool ↦ if i = 0 then (0 : ℝ) else if b then 1 / 2 else -(1 / 2)) ∘
        (fun ω : ℕ → Bool ↦ ω k) := by
    ext ω
    simp [threeAssetDuplicateReturn_apply]
  rw [hfun]
  exact Measurable.of_discrete.comp (measurable_pi_apply k)

private lemma feeAdjusted_threeAsset (i : Fin 3) (ω : ℕ → Bool) :
    feeAdjustedReturn threeAssetDuplicateReturn ![0, 0, 0] 1 i ω =
      (fun b : Bool ↦ if i = 0 then (0 : ℝ) else if b then 1 / 2 else -(1 / 2)) (ω 0) := by
  rw [feeAdjustedReturn_apply, compoundReturn_apply, Finset.prod_range_one,
    threeAssetDuplicateReturn_apply]
  fin_cases i <;> simp

private lemma expectedFeeAdjusted_threeAsset (i : Fin 3) :
    expectedFeeAdjustedReturn (iidBernoulliMeasure (4 / 5))
      threeAssetDuplicateReturn ![0, 0, 0] 1 i =
      if i = 0 then 0 else 3 / 10 := by
  rw [expectedFeeAdjustedReturn_apply]
  simp_rw [feeAdjusted_threeAsset i]
  rw [integral_iidBernoulli_eval0 (by norm_num) (by norm_num)
    (fun b : Bool ↦ if i = 0 then (0 : ℝ) else if b then 1 / 2 else -(1 / 2))]
  fin_cases i <;> norm_num

private lemma secondMoment_threeAsset (i j : Fin 3) :
    secondMomentFeeAdjustedReturn (iidBernoulliMeasure (4 / 5))
      threeAssetDuplicateReturn ![0, 0, 0] 1 i j =
      if i = 0 ∨ j = 0 then 0 else 1 / 4 := by
  rw [secondMomentFeeAdjustedReturn_apply]
  simp_rw [feeAdjusted_threeAsset i, feeAdjusted_threeAsset j]
  rw [integral_iidBernoulli_eval0 (by norm_num) (by norm_num)
    (fun b ↦ (if i = 0 then (0 : ℝ) else if b then 1 / 2 else -(1 / 2)) *
      (if j = 0 then 0 else if b then 1 / 2 else -(1 / 2)))]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma kkt_threeAsset_single {j : Fin 3} (hj : j = 1 ∨ j = 2) :
    IsApproxLogOptimalKKT (iidBernoulliMeasure (4 / 5))
      threeAssetDuplicateReturn ![0, 0, 0] 1 (Pi.single j 1 : Fin 3 → ℝ) := by
  have hgrad : ∀ i : Fin 3,
      approxGrad (iidBernoulliMeasure (4 / 5)) threeAssetDuplicateReturn ![0, 0, 0] 1
        (Pi.single j 1 : Fin 3 → ℝ) i = if i = 0 then 0 else 1 / 20 := by
    intro i
    rw [approxGrad_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      expectedFeeAdjusted_threeAsset, secondMoment_threeAsset, secondMoment_threeAsset,
      secondMoment_threeAsset]
    rcases hj with rfl | rfl <;> fin_cases i <;> norm_num
  have hmult :
      approxMultiplier (iidBernoulliMeasure (4 / 5)) threeAssetDuplicateReturn ![0, 0, 0] 1
        (Pi.single j 1 : Fin 3 → ℝ) = 1 / 20 := by
    rw [approxMultiplier_apply, dotProduct, Fin.sum_univ_three, hgrad, hgrad, hgrad]
    rcases hj with rfl | rfl <;> norm_num
  rw [isApproxLogOptimalKKT_iff_forall_le _ _ _ _ (single_mem_unitSimplex j)]
  intro i
  rw [hgrad, hmult]
  fin_cases i <;> norm_num

/-- Non-degenerate joint-hypothesis witness for `two_fund_theorem`: on the three-asset market with
duplicate risky assets under `iidBernoulliMeasure (4 / 5)`, `Pi.single 1 1` and `Pi.single 2 1` are
distinct simplex KKT portfolios whose midpoint `convexCombo (1 / 2) (Pi.single 1 1) (Pi.single 2 1)`
remains in `unitSimplex 3`, satisfies `IsApproxLogOptimalKKT`, and achieves the same
`approxFreqELG`. -/
theorem witness_two_fund_theorem_distinct :
    (Pi.single 1 1 : Fin 3 → ℝ) ≠ (Pi.single 2 1 : Fin 3 → ℝ) ∧
      (Pi.single 1 1 : Fin 3 → ℝ) ∈ unitSimplex 3 ∧
      (Pi.single 2 1 : Fin 3 → ℝ) ∈ unitSimplex 3 ∧
      IsApproxLogOptimalKKT (iidBernoulliMeasure (4 / 5))
        threeAssetDuplicateReturn ![0, 0, 0] 1 (Pi.single 1 1 : Fin 3 → ℝ) ∧
      IsApproxLogOptimalKKT (iidBernoulliMeasure (4 / 5))
        threeAssetDuplicateReturn ![0, 0, 0] 1 (Pi.single 2 1 : Fin 3 → ℝ) ∧
      convexCombo (1 / 2) (Pi.single 1 1 : Fin 3 → ℝ) (Pi.single 2 1 : Fin 3 → ℝ) ∈
        unitSimplex 3 ∧
      IsApproxLogOptimalKKT (iidBernoulliMeasure (4 / 5))
        threeAssetDuplicateReturn ![0, 0, 0] 1
        (convexCombo (1 / 2) (Pi.single 1 1 : Fin 3 → ℝ) (Pi.single 2 1 : Fin 3 → ℝ)) ∧
      approxFreqELG (iidBernoulliMeasure (4 / 5)) threeAssetDuplicateReturn
        (convexCombo (1 / 2) (Pi.single 1 1 : Fin 3 → ℝ) (Pi.single 2 1 : Fin 3 → ℝ))
        ![0, 0, 0] 1 =
        approxFreqELG (iidBernoulliMeasure (4 / 5)) threeAssetDuplicateReturn
          (Pi.single 1 1 : Fin 3 → ℝ) ![0, 0, 0] 1 := by
  have hprob : IsProbabilityMeasure (iidBernoulliMeasure (4 / 5)) :=
    isProbabilityMeasure_iidBernoulliMeasure (by norm_num) (by norm_num)
  have hne : (Pi.single 1 1 : Fin 3 → ℝ) ≠ (Pi.single 2 1 : Fin 3 → ℝ) := by
    intro h
    have h1 := congrFun h 1
    simp at h1
  have hk1 : (Pi.single 1 1 : Fin 3 → ℝ) ∈ unitSimplex 3 := single_mem_unitSimplex 1
  have hk2 : (Pi.single 2 1 : Fin 3 → ℝ) ∈ unitSimplex 3 := single_mem_unitSimplex 2
  have hkkt1 := kkt_threeAsset_single (Or.inl rfl)
  have hkkt2 := kkt_threeAsset_single (Or.inr rfl)
  have htwo := two_fund_theorem (X_min := fun _ : Fin 3 ↦ -(1 / 2 : ℝ))
    (X_max := fun _ : Fin 3 ↦ (1 / 2 : ℝ)) le_rfl measurable_threeAssetDuplicateReturn
    (fun _ ↦ by norm_num)
    (fun k ↦ Eventually.of_forall fun ω i ↦ by
      rw [threeAssetDuplicateReturn_apply]; split_ifs <;> norm_num)
    hk1 hk2 hkkt1 hkkt2 (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  exact ⟨hne, hk1, hk2, hkkt1, hkkt2, htwo⟩

end TwoFundWitness

/-! ### Survival, frictionless dominance, Jensen gap, and sliding-window witnesses -/

section MarketAndOnlineWitnesses

private lemma twoAsset_ae_bounds_witness (p : ℝ) :
    ∀ k, ∀ᵐ ω ∂(iidBernoulliMeasure p), ∀ i : Fin 2,
      (![0, -(1 / 2)] : Fin 2 → ℝ) i ≤ twoAssetReturn k ω i ∧
        twoAssetReturn k ω i ≤ (![0, 1 / 2] : Fin 2 → ℝ) i := by
  intro k
  refine Eventually.of_forall fun ω i ↦ ?_
  fin_cases i <;> simp [twoAssetReturn_apply]; split_ifs <;> norm_num

/-- Non-degenerate joint-hypothesis witness for `necessary_survival_condition` with strictly
positive transaction costs `c = ![1 / 100, 1 / 100]` on all assets and equal-weighted portfolio
`K = ![1 / 2, 1 / 2]`. -/
theorem witness_necessary_survival_condition :
    (∀ i : Fin 2, 0 < (![1 / 100, 1 / 100] : Fin 2 → ℝ) i) ∧
      iidBernoulliMeasure (3 / 5)
        {ω | 0 < accountValueFromPrices 1 (priceProcess ![1, 1] twoAssetReturn)
          ![1 / 2, 1 / 2] ![1 / 100, 1 / 100] 1 ω} = 1 ∧
      0 ≤ ∑ i : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i *
        ((1 + ∫ ω, twoAssetReturn 0 ω i ∂(iidBernoulliMeasure (3 / 5))) ^ 1 -
          (![1 / 100, 1 / 100] : Fin 2 → ℝ) i) := by
  have hprob : IsProbabilityMeasure (iidBernoulliMeasure (3 / 5)) :=
    isProbabilityMeasure_iidBernoulliMeasure (by norm_num) (by norm_num)
  have hc_pos : ∀ i : Fin 2, 0 < (![1 / 100, 1 / 100] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hS₀ : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hX_min : ∀ i : Fin 2, -1 < (![0, -(1 / 2)] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hsurv : ∀ i : Fin 2,
      (![1 / 100, 1 / 100] : Fin 2 → ℝ) i ^ (1 / ((1 : ℕ) : ℝ)) - 1 <
        (![0, -(1 / 2)] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · change (1 / 100 : ℝ) ^ (1 / ((1 : ℕ) : ℝ)) - 1 < 0
      rw [Nat.cast_one, div_one, Real.rpow_one]; norm_num
    · change (1 / 100 : ℝ) ^ (1 / ((1 : ℕ) : ℝ)) - 1 < -(1 / 2)
      rw [Nat.cast_one, div_one, Real.rpow_one]; norm_num
  have hK : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ unitSimplex 2 := by
    rw [mem_unitSimplex_iff, Fin.sum_univ_two]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩
  have hsurvP := measure_accountValue_pos_eq_one le_rfl zero_lt_one hS₀ (fun i ↦ (hc_pos i).le)
    hX_min (fun k _ ↦ (twoAsset_ae_bounds_witness (3 / 5) k).mono fun _ hω i ↦ (hω i).1) hsurv hK
  have hnec := necessary_survival_condition zero_lt_one hS₀ hc_pos
    (iIndepFun_twoAssetReturn (by norm_num) (by norm_num))
    (fun k ↦ identDistrib_twoAssetReturn (by norm_num) (by norm_num) k 0)
    measurable_twoAssetReturn hX_min (twoAsset_ae_bounds_witness (3 / 5)) hK hsurvP
  exact ⟨hc_pos, hsurvP, hnec⟩

/-- Non-degenerate joint-hypothesis witness for `dominance_frictionless_iid_iff` on
`(ℕ → Bool, iidBernoulliMeasure (4 / 5))` with `twoAssetReturn`, `n = 2`, `i = 0`, `j = 1`,
verifying both sides of the equivalence (`≤ 1`). -/
theorem witness_dominance_frictionless_iid :
    ((∫ ω, feeAdjustedGrossReturn twoAssetReturn 0 2 0 ω /
        feeAdjustedGrossReturn twoAssetReturn 0 2 1 ω ∂(iidBernoulliMeasure (4 / 5)) ≤ 1) ↔
      (∫ ω, (1 + twoAssetReturn 0 ω 0) / (1 + twoAssetReturn 0 ω 1)
        ∂(iidBernoulliMeasure (4 / 5)) ≤ 1)) ∧
    (∫ ω, feeAdjustedGrossReturn twoAssetReturn 0 2 0 ω /
      feeAdjustedGrossReturn twoAssetReturn 0 2 1 ω ∂(iidBernoulliMeasure (4 / 5)) ≤ 1) ∧
    (∫ ω, (1 + twoAssetReturn 0 ω 0) / (1 + twoAssetReturn 0 ω 1)
      ∂(iidBernoulliMeasure (4 / 5)) ≤ 1) := by
  have hp0 : (0 : ℝ) ≤ 4 / 5 := by norm_num
  have hp1 : (4 / 5 : ℝ) ≤ 1 := by norm_num
  have hprob : IsProbabilityMeasure (iidBernoulliMeasure (4 / 5)) :=
    isProbabilityMeasure_iidBernoulliMeasure hp0 hp1
  have hiff := dominance_frictionless_iid_iff (X_min := ![0, -(1 / 2)]) (X_max := ![0, 1 / 2])
    (i := 0) (j := 1) (by decide : 1 ≤ 2)
    (iIndepFun_twoAssetReturn hp0 hp1) (fun k ↦ identDistrib_twoAssetReturn hp0 hp1 k 0)
    measurable_twoAssetReturn (by norm_num) (by norm_num)
    (fun k ↦ (twoAsset_ae_bounds_witness (4 / 5) k).mono fun _ hω ↦ ⟨hω 0, hω 1⟩)
  have hrhs : ∫ ω, (1 + twoAssetReturn 0 ω 0) / (1 + twoAssetReturn 0 ω 1)
      ∂(iidBernoulliMeasure (4 / 5)) ≤ 1 := by
    have hfun : (fun ω : ℕ → Bool ↦
        (1 + twoAssetReturn 0 ω 0) / (1 + twoAssetReturn 0 ω 1)) =
        fun ω ↦ (fun b : Bool ↦ 1 / (if b then (3 / 2 : ℝ) else 1 / 2)) (ω 0) := by
      ext ω
      rw [twoAssetReturn_apply, twoAssetReturn_apply]
      by_cases h0 : ω 0 <;> simp [h0] <;> norm_num
    rw [hfun, integral_iidBernoulli_eval0 hp0 hp1
      (fun b : Bool ↦ 1 / (if b then (3 / 2 : ℝ) else 1 / 2))]
    norm_num
  exact ⟨hiff, hiff.mpr hrhs, hrhs⟩

/-- Non-degenerate joint-hypothesis witness for `reducedFreqELG_sub_le_log_integral_of_isMaxOn`
on `(ℕ → Bool, iidBernoulliMeasure (4 / 5))` with `twoAssetReturn`, `c = ![0, 1 / 10]`, `n = 1`,
and `KHatStar = Pi.single 1 1`. -/
theorem witness_jensen_gap_bound :
    ∃ KStar ∈ unitSimplex 2,
      IsMaxOn (fun w ↦ reducedFreqELG (iidBernoulliMeasure (4 / 5))
        twoAssetReturn w ![0, 1 / 10] 1) (unitSimplex 2) KStar ∧
      0 ≤ reducedFreqELG (iidBernoulliMeasure (4 / 5)) twoAssetReturn KStar ![0, 1 / 10] 1 -
        reducedFreqELG (iidBernoulliMeasure (4 / 5))
          twoAssetReturn (Pi.single 1 1 : Fin 2 → ℝ) ![0, 1 / 10] 1 ∧
      reducedFreqELG (iidBernoulliMeasure (4 / 5)) twoAssetReturn KStar ![0, 1 / 10] 1 -
        reducedFreqELG (iidBernoulliMeasure (4 / 5))
          twoAssetReturn (Pi.single 1 1 : Fin 2 → ℝ) ![0, 1 / 10] 1 ≤
        Real.log (∫ ω,
          (1 + ∑ i, KStar i * feeAdjustedReturn twoAssetReturn ![0, 1 / 10] 1 i ω) /
            (1 + ∑ i, (Pi.single 1 1 : Fin 2 → ℝ) i *
              feeAdjustedReturn twoAssetReturn ![0, 1 / 10] 1 i ω)
          ∂(iidBernoulliMeasure (4 / 5))) := by
  have hprob : IsProbabilityMeasure (iidBernoulliMeasure (4 / 5)) :=
    isProbabilityMeasure_iidBernoulliMeasure (by norm_num) (by norm_num)
  have hX_min : ∀ i : Fin 2, -1 < (![0, -(1 / 2)] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hsurv : ∀ i : Fin 2,
      0 < (1 + (![0, -(1 / 2)] : Fin 2 → ℝ) i) ^ 1 - (![0, 1 / 10] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  obtain ⟨KStar, hKStar, hmax⟩ := exists_isMaxOn_reducedFreqELG (by decide : 0 < 2)
    measurable_twoAssetReturn hX_min (twoAsset_ae_bounds_witness (4 / 5)) hsurv
  have hKHatStar : (Pi.single 1 1 : Fin 2 → ℝ) ∈ unitSimplex 2 := single_mem_unitSimplex 1
  have hKStar_adm := integrableLogGrowth_feeAdjusted_of_bounded_pos (by decide : 0 < 2)
    measurable_twoAssetReturn hX_min (twoAsset_ae_bounds_witness (4 / 5)) hsurv hKStar
  have hKHatStar_adm := integrableLogGrowth_feeAdjusted_of_bounded_pos (by decide : 0 < 2)
    measurable_twoAssetReturn hX_min (twoAsset_ae_bounds_witness (4 / 5)) hsurv hKHatStar
  have hfee_meas : ∀ i : Fin 2,
      Measurable (feeAdjustedReturn twoAssetReturn ![0, 1 / 10] 1 i) := fun i ↦ by
    have hfun : feeAdjustedReturn twoAssetReturn ![0, 1 / 10] 1 i =
        fun ω ↦ twoAssetReturn 0 ω i - (![0, 1 / 10] : Fin 2 → ℝ) i := by
      ext ω; rw [feeAdjustedReturn_apply, compoundReturn_apply, Finset.prod_range_one]; ring
    exact hfun ▸ ((measurable_pi_apply i).comp (measurable_twoAssetReturn 0)).sub_const _
  have hdiv_meas : AEStronglyMeasurable (fun ω : ℕ → Bool ↦
      (1 + ∑ i, KStar i * feeAdjustedReturn twoAssetReturn ![0, 1 / 10] 1 i ω) /
        (1 + ∑ i, (Pi.single 1 1 : Fin 2 → ℝ) i *
          feeAdjustedReturn twoAssetReturn ![0, 1 / 10] 1 i ω))
      (iidBernoulliMeasure (4 / 5)) :=
    ((measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (hfee_meas i))).div
      (measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (hfee_meas i)))).aestronglyMeasurable
  have hdiv_int : Integrable (fun ω : ℕ → Bool ↦
      (1 + ∑ i, KStar i * feeAdjustedReturn twoAssetReturn ![0, 1 / 10] 1 i ω) /
        (1 + ∑ i, (Pi.single 1 1 : Fin 2 → ℝ) i *
          feeAdjustedReturn twoAssetReturn ![0, 1 / 10] 1 i ω))
      (iidBernoulliMeasure (4 / 5)) := by
    refine (integrable_const (7 / 2 : ℝ)).mono' hdiv_meas (Eventually.of_forall fun ω ↦ ?_)
    have hterm : ∀ i : Fin 2,
        2 / 5 ≤ 1 + feeAdjustedReturn twoAssetReturn ![0, 1 / 10] 1 i ω ∧
          1 + feeAdjustedReturn twoAssetReturn ![0, 1 / 10] 1 i ω ≤ 7 / 5 := fun i ↦ by
      rw [feeAdjustedReturn_apply, compoundReturn_apply, Finset.prod_range_one,
        twoAssetReturn_apply]
      fin_cases i
      · norm_num
      · dsimp; split_ifs <;> norm_num
    have hnum_eq : 1 + ∑ i, KStar i * feeAdjustedReturn twoAssetReturn ![0, 1 / 10] 1 i ω =
        ∑ i, KStar i * (1 + feeAdjustedReturn twoAssetReturn ![0, 1 / 10] 1 i ω) := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, sum_eq_one_of_mem_unitSimplex hKStar]
    have hnum_nonneg :
        0 ≤ 1 + ∑ i, KStar i * feeAdjustedReturn twoAssetReturn ![0, 1 / 10] 1 i ω :=
      hnum_eq ▸ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (nonneg_of_mem_unitSimplex hKStar i) (by linarith [(hterm i).1])
    have hnum_le :
        1 + ∑ i, KStar i * feeAdjustedReturn twoAssetReturn ![0, 1 / 10] 1 i ω ≤ 7 / 5 := by
      rw [hnum_eq]
      calc ∑ i, KStar i * (1 + feeAdjustedReturn twoAssetReturn ![0, 1 / 10] 1 i ω)
          ≤ ∑ i, KStar i * (7 / 5 : ℝ) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hterm i).2 (nonneg_of_mem_unitSimplex hKStar i)
        _ = 7 / 5 := by rw [← Finset.sum_mul, sum_eq_one_of_mem_unitSimplex hKStar, one_mul]
    have hden_ge : 2 / 5 ≤ 1 + ∑ i, (Pi.single 1 1 : Fin 2 → ℝ) i *
        feeAdjustedReturn twoAssetReturn ![0, 1 / 10] 1 i ω := by
      rw [Fin.sum_univ_two]
      simpa using (hterm 1).1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nonneg (by linarith))]
    calc (1 + ∑ i, KStar i * feeAdjustedReturn twoAssetReturn ![0, 1 / 10] 1 i ω) /
          (1 + ∑ i, (Pi.single 1 1 : Fin 2 → ℝ) i *
            feeAdjustedReturn twoAssetReturn ![0, 1 / 10] 1 i ω)
        ≤ (7 / 5) / (2 / 5) := div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge
      _ = 7 / 2 := by norm_num
  obtain ⟨h0, h1⟩ := reducedFreqELG_sub_le_log_integral_of_isMaxOn le_rfl hKStar hKHatStar
    hKStar_adm hKHatStar_adm hdiv_int hmax
  exact ⟨KStar, hKStar, hmax, h0, h1⟩

/-- Non-degenerate joint-hypothesis witness for the online sliding-window optimization and wealth
recursion (`exists_isMaxOn_slidingWindowExactELG`, `isMaxOn_slidingWindowApproxELG_iff_kkt`, and
`onlineSlidingWindowWealth_pos`). -/
theorem witness_sliding_window_online :
    (∃ KStar ∈ unitSimplex 2,
      IsMaxOn (fun K ↦ slidingWindowExactELG
        (fun t : ℕ ↦ (![0, if t % 2 = 0 then 1 / 2 else -(1 / 4)] : Fin 2 → ℝ))
        K ![0, 1 / 100] 1 2 2) (unitSimplex 2) KStar) ∧
    (∃ KHat ∈ unitSimplex 2,
      IsMaxOn (fun K ↦ slidingWindowApproxELG
        (fun t : ℕ ↦ (![0, if t % 2 = 0 then 1 / 2 else -(1 / 4)] : Fin 2 → ℝ))
        K ![0, 1 / 100] 1 2 2) (unitSimplex 2) KHat ∧
      IsApproxLogOptimalKKT (empiricalWindowMeasure 2)
        (windowReturnProcess
          (fun t : ℕ ↦ (![0, if t % 2 = 0 then 1 / 2 else -(1 / 4)] : Fin 2 → ℝ)) 1 2 2)
        ![0, 1 / 100] 1 KHat) ∧
    0 < onlineSlidingWindowWealth 1
      (fun t : ℕ ↦ (![0, if t % 2 = 0 then 1 / 2 else -(1 / 4)] : Fin 2 → ℝ))
      (fun _ ↦ ![1 / 2, 1 / 2]) ![0, 1 / 100] 1 3 := by
  let x : ℕ → Fin 2 → ℝ := fun t ↦ ![0, if t % 2 = 0 then 1 / 2 else -(1 / 4)]
  let c : Fin 2 → ℝ := ![0, 1 / 100]
  have hpos_all : ∀ s : ℕ, ∀ i : Fin 2, 0 < 1 + windowBlockReturn x c 1 s i := by
    intro s i
    rw [windowBlockReturn_apply, Nat.one_mul, Nat.one_mul, Nat.Ico_succ_singleton,
      Finset.prod_singleton]
    fin_cases i
    · simp [x, c]
    · dsimp [x, c]; split_ifs <;> norm_num
  have hexact := exists_isMaxOn_slidingWindowExactELG x c (by decide : 0 < 2)
    fun j i ↦ hpos_all (2 - 2 + j.val) i
  have hprob : IsProbabilityMeasure (empiricalWindowMeasure 2) :=
    isProbabilityMeasure_empiricalWindowMeasure (by decide : 1 ≤ 2)
  obtain ⟨KHat, hKHat, hmax_approx⟩ := exists_isMaxOn_approxFreqELG
    (empiricalWindowMeasure 2) (windowReturnProcess x 1 2 2) c 1 (by decide : 0 < 2)
  have hmax_sw : IsMaxOn (fun K ↦ slidingWindowApproxELG x K c 1 2 2) (unitSimplex 2) KHat := by
    intro K hK
    rw [Set.mem_ofPred_eq]
    dsimp only
    rw [slidingWindowApproxELG_eq_approxFreqELG x K c 1 2 (by decide : 1 ≤ 2),
      slidingWindowApproxELG_eq_approxFreqELG x KHat c 1 2 (by decide : 1 ≤ 2)]
    exact hmax_approx hK
  have hkkt :=
    (isMaxOn_slidingWindowApproxELG_iff_kkt x c (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) hKHat).mp
      hmax_sw
  have hK_const : ∀ _ : ℕ, (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ unitSimplex 2 := fun _ ↦ by
    rw [mem_unitSimplex_iff, Fin.sum_univ_two]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩
  have hwealth := onlineSlidingWindowWealth_pos zero_lt_one hK_const hpos_all 3
  exact ⟨hexact, ⟨KHat, hKHat, hmax_sw, hkkt⟩, hwealth⟩

end MarketAndOnlineWitnesses

end Papers.arxiv_2301_02754
