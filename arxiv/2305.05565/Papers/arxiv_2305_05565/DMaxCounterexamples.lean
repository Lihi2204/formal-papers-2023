module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Arpino, Daniil Dmitriev, Nicolo
   Grometto, "Greedy Heuristics and Linear Relaxations for the Random Hitting Set Problem",
   arXiv:2305.05565 (v1), https://arxiv.org/abs/2305.05565v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05565.Defs

import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Counterexamples to the Unadjusted Maximum-Degree Concentration Bound

Finite-matrix and asymptotic `IsBernoulliHSRegime` counterexamples refuting the unadjusted
`m * p / t ^ 2` upper bound on `ℙ(|d_max - 𝔼[d_max]| > t)` stated in Appendix A of
`arXiv:2305.05565v1`.

## Main declarations

- `Papers.arxiv_2305_05565.exists_finite_not_dMax_concentration_mp`
- `Papers.arxiv_2305_05565.exists_bernoulliHSRegime_not_dMax_concentration_mp`

## Source correspondence

- `arXiv:2305.05565v1`, Appendix A.

## Formalization Notes

- In `arXiv:2305.05565v1`, Appendix A, the stated upper
  bound `m * p / t ^ 2` on `ℙ(|d_max - 𝔼[d_max]| > t)` fails when `m * p` is small relative to
  `𝔼[d_max]`: both `exists_finite_not_dMax_concentration_mp` and
  `exists_bernoulliHSRegime_not_dMax_concentration_mp` construct instances where
  `m * p / t ^ 2 < ℙ(|d_max - 𝔼[d_max]| > t) = 1`. See
  `Papers/arxiv_2305_05565/VarianceConcentration.lean` for the repaired bound
  `expectedDMax m n p / t ^ 2`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace Papers.arxiv_2305_05565

/-! ### Counterexamples to the Unadjusted `m * p / t ^ 2` Bound -/

section MaxDegreeCounterexamples

/-- Concrete finite-matrix counterexample (`m = 1`, `n = 4`, `p = 1 / 9`, `t = 7 / 20`) showing
`(m : ℝ) * p / t ^ 2 < ℙ(|dMax A - expectedDMax m n p| > t) = 1`. -/
theorem exists_finite_not_dMax_concentration_mp :
    ∃ (m n : ℕ) (p : unitInterval) (t : ℝ),
      1 ≤ m ∧ 1 ≤ n ∧ 0 < (p : ℝ) ∧ (p : ℝ) ≤ 1 / 2 ∧ 0 < t ∧
        (m : ℝ) * (p : ℝ) / t ^ 2 <
          (bernoulliMatrixMeasure m n p).real
            {A | t < |(dMax A : ℝ) - expectedDMax m n p|} := by
  let p : unitInterval := ⟨1 / 9, by constructor <;> norm_num⟩
  refine ⟨1, 4, p, 7 / 20, le_rfl, by norm_num, by norm_num [p], by norm_num [p], by norm_num, ?_⟩
  let P := bernoulliMatrixMeasure 1 4 p
  have _ : IsProbabilityMeasure P :=
    inferInstanceAs (IsProbabilityMeasure (bernoulliMatrixMeasure 1 4 p))
  have hdMax_zero_iff : ∀ A : Matrix (Fin 1) (Fin 4) (Fin 2), dMax A = 0 ↔ A = 0 := fun A ↦ by
    refine ⟨fun h0 ↦ Matrix.ext fun i j ↦ ?_, fun h0 ↦ by subst h0; simp [dMax_def, colDeg_def]⟩
    fin_cases i
    have hcol : colDeg A j = 0 := Nat.eq_zero_of_le_zero (h0 ▸ colDeg_le_dMax A j)
    rw [colDeg_def, Fin.sum_univ_one] at hcol
    have hlt : (A 0 j).val < 2 := (A 0 j).isLt
    by_cases h : A 0 j = 0
    · exact h
    · exfalso
      have hv : (A 0 j).val = 1 := by
        have hne : (A 0 j).val ≠ 0 := fun hz ↦ h (Fin.ext hz)
        omega
      omega
  have hdMax_eq_ite : ∀ A : Matrix (Fin 1) (Fin 4) (Fin 2),
      (dMax A : ℝ) = if A = 0 then 0 else 1 := fun A ↦ by
    by_cases hA : A = 0
    · subst hA
      simp [(hdMax_zero_iff 0).mpr rfl]
    · have hle : dMax A ≤ 1 := dMax_le_m A
      have hne : dMax A ≠ 0 := fun h0 ↦ hA ((hdMax_zero_iff A).mp h0)
      have h1 : dMax A = 1 := by omega
      simp [hA, h1]
  have hp0 : P.real ({0} : Set (Matrix (Fin 1) (Fin 4) (Fin 2))) = (8 / 9 : ℝ) ^ 4 := by
    have hlaw := iIndepFun_colDeg 1 4 p
    have hind : ∀ j : Fin 4, P.real {A | colDeg A j = 0} = 8 / 9 := fun j ↦ by
      have h := (hasLaw_colDeg 1 4 p j).measureReal_eq (p := fun k : ℕ ↦ k = 0)
        (measurableSet_singleton 0)
      rw [h]
      change Bin(1, p).real {0} = 8 / 9
      rw [binomial_real_zero]
      norm_num [p]
    have hset : ({0} : Set (Matrix (Fin 1) (Fin 4) (Fin 2))) =
        ⋂ j ∈ (Finset.univ : Finset (Fin 4)), {A | colDeg A j = 0} := by
      ext A
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_univ, forall_true_left,
        Set.mem_ofPred_eq, ← hdMax_zero_iff]
      rw [← Nat.le_zero, dMax_le_iff]
      simp only [Nat.le_zero]
    have hmeas : ∀ j ∈ (Finset.univ : Finset (Fin 4)),
        MeasurableSet[(inferInstance : MeasurableSpace ℕ).comap
          (fun A : Matrix (Fin 1) (Fin 4) (Fin 2) ↦ colDeg A j)] {A | colDeg A j = 0} :=
      fun _ _ ↦ ⟨{0}, measurableSet_singleton 0, rfl⟩
    rw [hset, measureReal_def, hlaw.meas_biInter hmeas, ENNReal.toReal_prod]
    simp_rw [← measureReal_def]
    change (∏ j ∈ (Finset.univ : Finset (Fin 4)), P.real {A | colDeg A j = 0}) = (8 / 9 : ℝ) ^ 4
    simp only [hind, Finset.prod_const, Finset.card_fin]
  have hexp : expectedDMax 1 4 p = 2465 / 6561 := by
    rw [expectedDMax_def]
    have hfun : (fun A : Matrix (Fin 1) (Fin 4) (Fin 2) ↦ (dMax A : ℝ)) =
        fun A ↦ (1 : ℝ) - ({0} : Set (Matrix (Fin 1) (Fin 4) (Fin 2))).indicator
          (fun _ ↦ 1) A := by
      ext A; rw [hdMax_eq_ite]; by_cases hA : A = 0 <;> simp [hA]
    rw [hfun, integral_sub (integrable_const 1) ((integrable_const 1).indicator
      MeasurableSet.of_discrete), integral_const, probReal_univ, one_smul,
      integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one, hp0]
    norm_num
  have huniv : {A : Matrix (Fin 1) (Fin 4) (Fin 2) |
      (7 / 20 : ℝ) < |(dMax A : ℝ) - expectedDMax 1 4 p|} = Set.univ := by
    ext A; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hexp, hdMax_eq_ite]
    split_ifs <;> norm_num
  rw [huniv, probReal_univ]
  norm_num [p]

private lemma two_le_rpow_three_quarters {n : ℕ} (hn : 4 ≤ n) :
    (2 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
  have hbase : (2 : ℝ) ≤ (4 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    exact (Real.rpow_one 2).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  exact hbase.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num))

private noncomputable def pThreeQuarterWitness (n : ℕ) : unitInterval :=
  ⟨if n < 4 then (1 / 2 : ℝ) else 1 / (n : ℝ) ^ (3 / 4 : ℝ), by
    split_ifs with hn
    · constructor <;> norm_num
    · refine ⟨by positivity, ?_⟩
      exact (one_div_le_one_div_of_le (by norm_num)
        (two_le_rpow_three_quarters (not_lt.mp hn))).trans (by norm_num)⟩

private noncomputable def mQuarterWitness (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / 4 : ℝ)⌉₊

private lemma choose_mul_factorial_le_pow_local (M k : ℕ) : M.choose k * k.factorial ≤ M ^ k := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow M k

/-- Asymptotic counterexample in `IsBernoulliHSRegime`: there exist `m`, `p`, `δ` satisfying
`IsBernoulliHSRegime m p δ` and `t > 0` such that eventually
`(m n : ℝ) * (p n : ℝ) / t ^ 2 < ℙ(|dMax A - expectedDMax (m n) n (p n)| > t) = 1`. -/
theorem exists_bernoulliHSRegime_not_dMax_concentration_mp :
    ∃ (m : ℕ → ℕ) (p : ℕ → unitInterval) (δ : ℝ),
      IsBernoulliHSRegime m p δ ∧
        ∃ t > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
          (m n : ℝ) * (p n : ℝ) / t ^ 2 <
            (bernoulliMatrixMeasure (m n) n (p n)).real
              {A | t < |(dMax A : ℝ) - expectedDMax (m n) n (p n)|} := by
  refine ⟨mQuarterWitness, pThreeQuarterWitness, 3 / 4, ?_, 1 / 10, by norm_num, ?_⟩
  · rw [isBernoulliHSRegime_def]
    refine ⟨⟨1 / 4, by norm_num, 2, by norm_num, ?_⟩, by norm_num [Set.mem_Ioo], ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hle := Nat.le_ceil ((n : ℝ) ^ (1 / 4 : ℝ))
      have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ))).le
      have hr := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 4 : ℝ) ≤ 2)
      have h1r := Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 2)
      dsimp [mQuarterWitness]
      exact ⟨by linarith, by linarith⟩
    · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
      have heq : (pThreeQuarterWitness n : ℝ) = 1 / (n : ℝ) ^ (3 / 4 : ℝ) := by
        simp [pThreeQuarterWitness, not_lt.mpr hn]
      exact ⟨heq.symm.le,
        heq ▸ one_div_le_one_div_of_le (by norm_num) (two_le_rpow_three_quarters hn)⟩
  · have hr_neg : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ)))
        Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 256,
      hr_neg.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 400))] with n hn hsmall
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnr_lt : (n : ℝ) ^ (-(1 / 4 : ℝ)) < 1 / 400 := hsmall
    have hnr_inv : 400 < (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_neg hn_pos.le] at hnr_lt
      have hr_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
      exact (inv_lt_inv₀ hr_pos (by norm_num)).mp (by simpa [one_div] using hnr_lt)
    set M := mQuarterWitness n
    set q := pThreeQuarterWitness n
    have hq_eq : (q : ℝ) = (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have hnotlt : ¬ n < 4 := by omega
      simp [q, pThreeQuarterWitness, hnotlt, one_div, Real.rpow_neg hn_pos.le]
    have hM_ge : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
    have hM_le : (M : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hM3 : 3 ≤ M := by
      have : (200 : ℝ) ≤ (M : ℝ) := (by linarith : (200 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ)).trans hM_ge
      exact_mod_cast (by linarith : (3 : ℝ) ≤ (M : ℝ))
    have hMq_le : (M : ℝ) * (q : ℝ) ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hM2 : (M : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
      rw [hq_eq]
      refine (mul_le_mul_of_nonneg_right hM2 (by positivity)).trans_eq ?_
      rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num
    have hnr_half : (n : ℝ) ^ (-(1 / 2 : ℝ)) = ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 := by
      rw [sq, ← Real.rpow_add hn_pos]; norm_num
    have hMq_small : (M : ℝ) * (q : ℝ) < 1 / 10000 := by
      rw [hnr_half] at hMq_le
      nlinarith [(by positivity : 0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)))]
    let P := bernoulliMatrixMeasure M n q
    have _ : IsProbabilityMeasure P :=
      inferInstanceAs (IsProbabilityMeasure (bernoulliMatrixMeasure M n q))
    -- 1. Bound `P(dMax = 0) ≤ 1 / 20`
    have hd0 : P.real {A | dMax A = 0} ≤ 1 / 20 := by
      have hsub0 : {A : Matrix (Fin M) (Fin n) (Fin 2) | dMax A = 0} =
          ⋂ j ∈ (Finset.univ : Finset (Fin n)), {A | colDeg A j = 0} := by
        ext A
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, forall_true_left]
        rw [← Nat.le_zero, dMax_le_iff]
        simp only [Nat.le_zero]
      have hcol0 : ∀ j : Fin n, P.real {A | colDeg A j = 0} = (1 - (q : ℝ)) ^ M := fun j ↦ by
        rw [(hasLaw_colDeg M n q j).measureReal_eq (p := fun k : ℕ ↦ k = 0)
          (measurableSet_singleton 0)]
        exact binomial_real_zero M q
      have hmeas0 : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          MeasurableSet[(inferInstance : MeasurableSpace ℕ).comap
            (fun A : Matrix (Fin M) (Fin n) (Fin 2) ↦ colDeg A j)] {A | colDeg A j = 0} :=
        fun _ _ ↦ ⟨{0}, measurableSet_singleton 0, rfl⟩
      rw [hsub0, measureReal_def, (iIndepFun_colDeg M n q).meas_biInter hmeas0,
        ENNReal.toReal_prod]
      simp_rw [← measureReal_def]
      change (∏ j ∈ (Finset.univ : Finset (Fin n)), P.real {A | colDeg A j = 0}) ≤ 1 / 20
      simp only [hcol0, Finset.prod_const, Finset.card_fin, ← pow_mul]
      have hexp_le : (1 - (q : ℝ)) ^ (M * n) ≤ Real.exp (-(M : ℝ) * (n : ℝ) * (q : ℝ)) := by
        calc
          (1 - (q : ℝ)) ^ (M * n) ≤ (Real.exp (-(q : ℝ))) ^ (M * n) :=
            pow_le_pow_left₀ (sub_nonneg.mpr (unitInterval.le_one q))
              (by linarith [Real.add_one_le_exp (-(q : ℝ))]) _
          _ = Real.exp (-(M : ℝ) * (n : ℝ) * (q : ℝ)) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
      have hMnq : 20 ≤ (M : ℝ) * (n : ℝ) * (q : ℝ) := by
        have h1 : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ)) =
            (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [mul_assoc, show (n : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ)) = (n : ℝ) ^ (1 / 4 : ℝ) by
            nth_rw 1 [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; norm_num]
          rw [← Real.rpow_add hn_pos]; norm_num
        have h2 : (20 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
          have : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          nlinarith
        rw [hq_eq]
        calc (20 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := h2
          _ = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ)) := h1.symm
          _ ≤ (M : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by gcongr
      refine hexp_le.trans ?_
      have h20 : (20 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
      have hexp_m20 : Real.exp (-20 : ℝ) ≤ 1 / 20 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h20
      exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_m20
    -- 2. Bound `1 / 4 ≤ P(2 ≤ dMax) ≤ 3 / 5` and `M * P(3 ≤ dMax) ≤ 1 / 20`
    have hbin_ge_le : ∀ k : ℕ,
        Bin(M, q).real (Set.Ici k) ≤ ((M.choose k : ℕ) : ℝ) * (q : ℝ) ^ k := fun k ↦ by
      let C := colMeasure M q
      have _ : IsProbabilityMeasure C :=
        inferInstanceAs (IsProbabilityMeasure (colMeasure M q))
      have hlaw := hasLaw_card_filter_colMeasure M q Finset.univ
      rw [Finset.card_fin M] at hlaw
      change Bin(M, q).real {m' : ℕ | k ≤ m'} ≤ ((M.choose k : ℕ) : ℝ) * (q : ℝ) ^ k
      rw [← hlaw.measureReal_eq measurableSet_Ici]
      have hcov : {c : Fin M → Fin 2 |
          k ≤ (Finset.univ.filter fun i : Fin M ↦
            i ∈ (Finset.univ : Finset (Fin M)) ∧ c i = 1).card}
          ⊆ ⋃ S ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
              {c : Fin M → Fin 2 | ∀ i ∈ S, c i = 1} := by
        intro c hc
        simp only [Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hc
        exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩)
          fun i hi ↦ (Finset.mem_filter.mp (hSsub hi)).2
      refine (measureReal_mono hcov (measure_ne_top C _)).trans
        ((measureReal_biUnion_finset_le _ _).trans ?_)
      have hS_prob : ∀ S ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
          C.real {c : Fin M → Fin 2 | ∀ i ∈ S, c i = 1} = (q : ℝ) ^ k := fun S hS ↦ by
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
        have hlawS := hasLaw_card_filter_colMeasure M q S
        have hev : {c : Fin M → Fin 2 | ∀ i ∈ S, c i = 1} =
            {c : Fin M → Fin 2 |
              (Finset.univ.filter fun i : Fin M ↦ i ∈ S ∧ c i = 1).card = k} := by
          ext c; simp only [Set.mem_ofPred_eq, ← hScard]
          rw [show (Finset.univ.filter fun i : Fin M ↦ i ∈ S ∧ c i = 1) = S.filter (c · = 1) by
            ext i; simp, Finset.card_filter_eq_iff]
        rw [hev, hlawS.measureReal_eq (p := fun m' : ℕ ↦ m' = k) (measurableSet_singleton k),
          hScard]
        exact binomial_real_self k q
      rw [Finset.sum_congr rfl hS_prob, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_fin, nsmul_eq_mul]
    have hchoose_le_pow : ∀ k : ℕ, ((M.choose k : ℕ) : ℝ) ≤ (M : ℝ) ^ k / (k.factorial : ℝ) :=
      fun k ↦ by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
        exact_mod_cast choose_mul_factorial_le_pow_local M k
    have hd_ge2_ub : P.real {A | 2 ≤ dMax A} ≤ 3 / 5 := by
      have hcov : {A : Matrix (Fin M) (Fin n) (Fin 2) | 2 ≤ dMax A} ⊆
          ⋃ j ∈ (Finset.univ : Finset (Fin n)), {A | 2 ≤ colDeg A j} := by
        intro A hA
        obtain ⟨j, hj⟩ := exists_colDeg_eq_dMax A (by omega)
        exact Set.mem_biUnion (Finset.mem_univ j) (by simpa [hj] using hA)
      refine (measureReal_mono hcov (measure_ne_top P _)).trans
        ((measureReal_biUnion_finset_le _ _).trans ?_)
      have hcol2 : ∀ j : Fin n, P.real {A | 2 ≤ colDeg A j} ≤ (M : ℝ) ^ 2 / 2 * (q : ℝ) ^ 2 :=
        fun j ↦ by
          rw [(hasLaw_colDeg M n q j).measureReal_eq measurableSet_Ici]
          refine (hbin_ge_le 2).trans ?_
          exact mul_le_mul_of_nonneg_right
            ((hchoose_le_pow 2).trans_eq (by norm_num [Nat.factorial])) (sq_nonneg _)
      refine (Finset.sum_le_sum fun j _ ↦ hcol2 j).trans ?_
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hM2q2 : (n : ℝ) * ((M : ℝ) ^ 2 / 2 * (q : ℝ) ^ 2) ≤
          (1 + (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 / 2 := by
        have hMq_bound : (M : ℝ) * (q : ℝ) ≤
            ((n : ℝ) ^ (1 / 4 : ℝ) + 1) * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [hq_eq]
          exact mul_le_mul_of_nonneg_right hM_le (by positivity)
        have hid : ((n : ℝ) ^ (1 / 4 : ℝ) + 1) * (n : ℝ) ^ (-(3 / 4 : ℝ)) =
            (1 + (n : ℝ) ^ (-(1 / 4 : ℝ))) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [add_mul, one_mul, add_mul, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          norm_num
        rw [hid] at hMq_bound
        have hn_cancel : (n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 := by
          have hsq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
            norm_num [Real.rpow_neg_one]
          rw [hsq, mul_inv_cancel₀ hn_pos.ne']
        calc (n : ℝ) * ((M : ℝ) ^ 2 / 2 * (q : ℝ) ^ 2)
            = (n : ℝ) * ((M : ℝ) * (q : ℝ)) ^ 2 / 2 := by ring
          _ ≤ (n : ℝ) *
                ((1 + (n : ℝ) ^ (-(1 / 4 : ℝ))) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 / 2 := by
              gcongr
              exact mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg _)
          _ = (1 + (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 *
                ((n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) / 2 := by
              ring
          _ = (1 + (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 / 2 := by rw [hn_cancel, mul_one]
      refine hM2q2.trans ?_
      nlinarith [hnr_lt, (by positivity : 0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)))]
    have hd_ge3_ub : (M : ℝ) * P.real {A | 3 ≤ dMax A} ≤ 1 / 20 := by
      have hcov : {A : Matrix (Fin M) (Fin n) (Fin 2) | 3 ≤ dMax A} ⊆
          ⋃ j ∈ (Finset.univ : Finset (Fin n)), {A | 3 ≤ colDeg A j} := by
        intro A hA
        obtain ⟨j, hj⟩ := exists_colDeg_eq_dMax A (by omega)
        exact Set.mem_biUnion (Finset.mem_univ j) (by simpa [hj] using hA)
      have hP3 : P.real {A | 3 ≤ dMax A} ≤ (n : ℝ) * ((M : ℝ) ^ 3 * (q : ℝ) ^ 3) := by
        refine (measureReal_mono hcov (measure_ne_top P _)).trans
          ((measureReal_biUnion_finset_le _ _).trans ?_)
        have hcol3 : ∀ j : Fin n, P.real {A | 3 ≤ colDeg A j} ≤ (M : ℝ) ^ 3 * (q : ℝ) ^ 3 :=
          fun j ↦ by
            rw [(hasLaw_colDeg M n q j).measureReal_eq measurableSet_Ici]
            refine (hbin_ge_le 3).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (unitInterval.nonneg q) 3)
            exact (hchoose_le_pow 3).trans
              (div_le_self (by positivity) (by norm_num [Nat.factorial]))
        exact (Finset.sum_le_sum fun j _ ↦ hcol3 j).trans_eq
          (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
      refine (mul_le_mul_of_nonneg_left hP3 (Nat.cast_nonneg M)).trans ?_
      have hM2 : (M : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
      calc (M : ℝ) * ((n : ℝ) * ((M : ℝ) ^ 3 * (q : ℝ) ^ 3))
          = (n : ℝ) * (M : ℝ) ^ 4 * (q : ℝ) ^ 3 := by ring
        _ ≤ (n : ℝ) * (2 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 3 := by
            rw [hq_eq]; gcongr
        _ = 16 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 4,
              ← Real.rpow_natCast ((n : ℝ) ^ (-(3 / 4 : ℝ))) 3,
              ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le]
            conv_lhs =>
              rw [show (n : ℝ) * ((2 : ℝ) ^ 4 * (n : ℝ) ^ ((1 / 4 : ℝ) * (4 : ℕ))) *
                  (n : ℝ) ^ (-(3 / 4 : ℝ) * (3 : ℕ)) =
                16 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((1 / 4 : ℝ) * (4 : ℕ)) *
                  (n : ℝ) ^ (-(3 / 4 : ℝ) * (3 : ℕ))) by rw [Real.rpow_one]; ring]
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
            norm_num
        _ ≤ 1 / 20 := by linarith
    have hd_ge2_lb : 1 / 4 ≤ P.real {A | 2 ≤ dMax A} := by
      have hcompl : {A : Matrix (Fin M) (Fin n) (Fin 2) | 2 ≤ dMax A} =
          ({A | dMax A ≤ 1})ᶜ := by ext A; simp [Nat.succ_le_iff]
      rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete, le_sub_comm]
      have hsub1 : {A : Matrix (Fin M) (Fin n) (Fin 2) | dMax A ≤ 1} =
          ⋂ j ∈ (Finset.univ : Finset (Fin n)), {A | colDeg A j ≤ 1} := by
        ext A; simp [dMax_le_iff]
      have hcol1 : ∀ j : Fin n, P.real {A | colDeg A j ≤ 1} ≤ 1 - Bin(M, q).real {2} :=
        fun j ↦ by
          rw [(hasLaw_colDeg M n q j).measureReal_eq measurableSet_Iic]
          have hdisj : Disjoint (Set.Iic (1 : ℕ)) ({2} : Set ℕ) := by simp
          have hle1 : Bin(M, q).real (Set.Iic 1 ∪ {2}) ≤ 1 := measureReal_le_one
          rw [measureReal_union hdisj (measurableSet_singleton 2)] at hle1
          change Bin(M, q).real (Set.Iic 1) ≤ 1 - Bin(M, q).real {2}
          linarith
      have hbin2_lb : 1 / (3 * (n : ℝ)) ≤ Bin(M, q).real {2} := by
        rw [binomial_real_singleton]
        have hch2 : (M : ℝ) * ((M : ℝ) - 1) / 2 = (M.choose 2 : ℝ) := by
          rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self M).two_dvd (by norm_num)]
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one, Nat.cast_ofNat]
        have hpow_lb : (3 / 4 : ℝ) ≤ (1 - (q : ℝ)) ^ (M - 2) := by
          have h1 : 1 - ((M - 2 : ℕ) : ℝ) * (q : ℝ) ≤ (1 - (q : ℝ)) ^ (M - 2) := by
            simpa [sub_eq_add_neg, mul_neg] using
              one_add_mul_le_pow (a := -(q : ℝ)) (by linarith [unitInterval.le_one q]) (M - 2)
          have h2 : ((M - 2 : ℕ) : ℝ) * (q : ℝ) ≤ (M : ℝ) * (q : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le M 2)) (unitInterval.nonneg q)
          linarith
        have hMM1 : (9 / 10 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) * ((M : ℝ) - 1) := by
          have hr_sq : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          nlinarith [hM_ge, hnr_inv]
        have hq2 : (q : ℝ) ^ 2 = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [hq_eq, sq, ← Real.rpow_add hn_pos]; norm_num
        have hprod_n : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (n : ℝ) := by
          rw [← Real.rpow_add hn_pos, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num,
            Real.rpow_neg_one, one_div]
        rw [← hch2, hq2]
        calc 1 / (3 * (n : ℝ))
            ≤ ((9 / 10 : ℝ) / 2) * (3 / 4 : ℝ) * (1 / (n : ℝ)) := by
              rw [div_eq_mul_inv (1 : ℝ) (3 * (n : ℝ)), mul_inv, one_mul, one_div]
              nlinarith [inv_pos.mpr hn_pos]
          _ = ((9 / 10 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) / 2) *
                (n : ℝ) ^ (-(3 / 2 : ℝ)) * (3 / 4) := by
              rw [← hprod_n]; ring
          _ ≤ ((M : ℝ) * ((M : ℝ) - 1) / 2) * (n : ℝ) ^ (-(3 / 2 : ℝ)) *
                (1 - (q : ℝ)) ^ (M - 2) := by
              have hM_sub_nn : 0 ≤ (M : ℝ) - 1 := by
                have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
                linarith
              gcongr
      have hmeas1 : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          MeasurableSet[(inferInstance : MeasurableSpace ℕ).comap
            (fun A : Matrix (Fin M) (Fin n) (Fin 2) ↦ colDeg A j)] {A | colDeg A j ≤ 1} :=
        fun _ _ ↦ ⟨Set.Iic 1, measurableSet_Iic, rfl⟩
      rw [hsub1, measureReal_def, (iIndepFun_colDeg M n q).meas_biInter hmeas1,
        ENNReal.toReal_prod]
      simp_rw [← measureReal_def]
      calc
        (∏ j ∈ Finset.univ, P.real {A | colDeg A j ≤ 1})
          ≤ ∏ _j ∈ (Finset.univ : Finset (Fin n)), (1 - 1 / (3 * (n : ℝ))) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun j _ ↦
              (hcol1 j).trans (by linarith)
        _ = (1 - 1 / (3 * (n : ℝ))) ^ n := by simp
        _ ≤ (Real.exp (-(1 / (3 * (n : ℝ))))) ^ n :=
            pow_le_pow_left₀
              (sub_nonneg.mpr (by
                rw [div_le_one (by positivity)]
                linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)]))
              (by linarith [Real.add_one_le_exp (-(1 / (3 * (n : ℝ))))]) n
        _ = Real.exp (-(1 / 3 : ℝ)) := by
            rw [← Real.exp_nat_mul]
            congr 1; field_simp [hn_pos.ne']
        _ ≤ 3 / 4 := by
            have h43 : (4 / 3 : ℝ) ≤ Real.exp (1 / 3 : ℝ) := by
              linarith [Real.add_one_le_exp (1 / 3 : ℝ)]
            rw [Real.exp_neg]
            simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3) h43
        _ = 1 - 1 / 4 := by norm_num
    -- 3. Deduce `6 / 5 ≤ expectedDMax M n q ≤ 9 / 5`, hence `{t < |dMax - expectedDMax|} = univ`
    have hexp_lb : 6 / 5 ≤ expectedDMax M n q := by
      rw [expectedDMax_def]
      change 6 / 5 ≤ ∫ A, (dMax A : ℝ) ∂P
      have hpt : ∀ A : Matrix (Fin M) (Fin n) (Fin 2),
          ({B | 1 ≤ dMax B} : Set _).indicator (fun _ ↦ (1 : ℝ)) A +
            ({B | 2 ≤ dMax B} : Set _).indicator (fun _ ↦ (1 : ℝ)) A ≤ (dMax A : ℝ) := fun A ↦ by
        rcases lt_trichotomy (dMax A) 1 with h0 | h1 | h2
        · have hz : dMax A = 0 := by omega
          simp [hz]
        · simp [h1]
        · have hge2 : 2 ≤ dMax A := by omega
          have hge1 : 1 ≤ dMax A := by omega
          simp only [Set.indicator_of_mem, Set.mem_ofPred_eq, hge1, hge2]
          exact_mod_cast hge2
      have hint := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite hpt
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_indicator_const _ MeasurableSet.of_discrete,
        integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one,
        smul_eq_mul, mul_one] at hint
      have hd1 : 1 - 1 / 20 ≤ P.real {B | 1 ≤ dMax B} := by
        have hc : {B : Matrix (Fin M) (Fin n) (Fin 2) | 1 ≤ dMax B} = ({B | dMax B = 0})ᶜ := by
          ext B; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Nat.one_le_iff_ne_zero]
        rw [hc, probReal_compl_eq_one_sub MeasurableSet.of_discrete]; linarith
      linarith
    have hexp_ub : expectedDMax M n q ≤ 9 / 5 := by
      rw [expectedDMax_def]
      change ∫ A, (dMax A : ℝ) ∂P ≤ 9 / 5
      have hpt : ∀ A : Matrix (Fin M) (Fin n) (Fin 2), (dMax A : ℝ) ≤
          1 + ({B | 2 ≤ dMax B} : Set _).indicator (fun _ ↦ (1 : ℝ)) A +
            ({B | 3 ≤ dMax B} : Set _).indicator (fun _ ↦ (M : ℝ)) A := fun A ↦ by
        have hleM : dMax A ≤ M := dMax_le_m A
        by_cases h3 : 3 ≤ dMax A
        · have h2 : 2 ≤ dMax A := by omega
          simp only [Set.indicator_of_mem, Set.mem_ofPred_eq, h2, h3]
          have : (dMax A : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hleM
          linarith
        · by_cases h2 : 2 ≤ dMax A
          · have heq2 : dMax A = 2 := by omega
            simp [heq2]; norm_num
          · have hle1 : dMax A ≤ 1 := by omega
            have : (dMax A : ℝ) ≤ 1 := by exact_mod_cast hle1
            simp [h2, h3, this]
      have hint := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite hpt
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_const, probReal_univ, one_smul,
        integral_indicator_const _ MeasurableSet.of_discrete,
        integral_indicator_const _ MeasurableSet.of_discrete,
        smul_eq_mul, mul_one, smul_eq_mul, mul_comm _ (M : ℝ)] at hint
      linarith
    have huniv : {A : Matrix (Fin M) (Fin n) (Fin 2) |
        (1 / 10 : ℝ) < |(dMax A : ℝ) - expectedDMax M n q|} = Set.univ := by
      ext A; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_cases hle1 : dMax A ≤ 1
      · have h1 : (dMax A : ℝ) ≤ 1 := by exact_mod_cast hle1
        rw [abs_of_neg (by linarith)]; linarith
      · have h2 : (2 : ℝ) ≤ (dMax A : ℝ) := by exact_mod_cast (by omega : 2 ≤ dMax A)
        rw [abs_of_pos (by linarith)]; linarith
    rw [huniv, probReal_univ]
    norm_num
    linarith [hMq_small]

end MaxDegreeCounterexamples

end Papers.arxiv_2305_05565
