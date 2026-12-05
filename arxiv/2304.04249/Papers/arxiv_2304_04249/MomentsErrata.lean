module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin K Seshadri, "Convergent estimators
   of variance of a spatial mean in the presence of missing observations", arXiv:2304.04249 (v1),
   https://arxiv.org/abs/2304.04249v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04249.MomentsTable1

/-!
# Errata Counterexamples for Sections 2.2–2.3

This module constructs explicit standing-assumption-compliant counterexamples to the three
formula discrepancies in Sections 2.2–2.3 of Ashwin K Seshadri, *"Convergent estimators of
variance of a spatial mean in the presence of missing observations"* (`arXiv:2304.04249v1`).

## Main declarations

- `paperEq15Formula_counterexample`: counterexample on two sites ($\alpha = 2/3$, $r_i \equiv 1$)
  showing $\mathrm{Var}(T_2) = 0$ while the literal Section 2.2 variance expression
  `paperEq15Formula` evaluates to $9 / 32$.
- `table1_ERS2_paper_counterexample`: counterexample on three sites ($\alpha = 1/2$, $r_i \equiv 1$)
  showing $\mathbf{E}[R S^2] = 1 / 4$ ($9 / 36$) while Table 1's literal formula
  `paperTable1ERS2Formula` evaluates to $5 / 18$ ($10 / 36$).
- `eq_p55_unmerged_counterexample`: counterexample on two sites ($\alpha = 1/2$, $r_i \equiv 1$)
  showing the unmerged product factoring of Section 2.3's intermediate identity evaluates to $1 / 4$
  while $\mathbf{E}[R S] = 3 / 8$.
-/

@[expose] public section

namespace Papers.arxiv_2304_04249

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset unitInterval

section ErrataCounterexamples

private lemma bernoulliHomMeasure_fin_const_indep {N : ℕ} (p : unitInterval) :
    IndepFun (fun (_ : Fin N → Bool) (_ : Fin N) ↦ (1 : ℝ))
      (fun ω i ↦ boolIndicator i ω) (bernoulliHomMeasure (Fin N) p) :=
  indepFun_const_left (fun _ : Fin N ↦ (1 : ℝ)) (fun ω i ↦ boolIndicator i ω)

/-- Explicit standing-assumption-compliant counterexample to the literal Section 2.2 formula
`paperEq15Formula`: on two sites with reporting probability $\alpha = 2/3 > 1/2$, uniform weights
$\beta_i = 1/2$, and constant field $r_i \equiv 1$, the true variance of `secondOrderTaylor` is
$0$, whereas `paperEq15Formula` evaluates to $9 / 32 \neq 0$. -/
theorem paperEq15Formula_counterexample :
    ∃ (p : unitInterval) (μ : Measure (Fin 2 → Bool)) (β : Fin 2 → ℝ)
      (s r : Fin 2 → (Fin 2 → Bool) → ℝ),
      IsProbabilityMeasure μ ∧ (1 / 2 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ 1 ∧
      (∀ i, 0 < β i) ∧ (∑ i, β i = 1) ∧
      iIndepFun s μ ∧ IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ ∧
      (∀ i, IsBernoulliIndicator μ (p : ℝ) (s i)) ∧
      (∀ i, MemLp (r i) 2 μ) ∧
      let R := weightedNumerator β s r
      let S := weightedDenominator β s
      let mR := ∫ ω, R ω ∂μ
      let mS := ∫ ω, S ω ∂μ
      variance (fun ω ↦ secondOrderTaylor mR mS (R ω) (S ω)) μ = 0 ∧
      paperEq15Formula mR mS (∫ ω, R ω ^ 2 ∂μ) (∫ ω, S ω ^ 2 ∂μ) (∫ ω, R ω * S ω ∂μ)
        (∫ ω, R ω ^ 2 * S ω ∂μ) (∫ ω, R ω * S ω ^ 2 ∂μ) (∫ ω, S ω ^ 3 ∂μ)
        (∫ ω, R ω ^ 2 * S ω ^ 2 ∂μ) (∫ ω, S ω ^ 4 ∂μ) = (9 / 32 : ℝ) := by
  let p : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  let μ := bernoulliHomMeasure (Fin 2) p
  let β := uniformWeight (Fin 2)
  let s : Fin 2 → (Fin 2 → Bool) → ℝ := boolIndicator
  let r : Fin 2 → (Fin 2 → Bool) → ℝ := fun _ _ ↦ 1
  have hp : (p : ℝ) = 2 / 3 := rfl
  refine ⟨p, μ, β, s, r, inferInstance, by norm_num [hp], by norm_num [hp],
    fun i ↦ uniformWeight_pos (Fin 2) i, sum_uniformWeight (Fin 2),
    iIndepFun_boolIndicator (Fin 2) p, bernoulliHomMeasure_fin_const_indep p,
    fun i ↦ isBernoulliIndicator_boolIndicator (Fin 2) p i,
    fun _ ↦ memLp_const 1, ?_⟩
  dsimp only
  have hs_indep : iIndepFun s μ := iIndepFun_boolIndicator (Fin 2) p
  have hs_bern : ∀ i, IsBernoulliIndicator μ (p : ℝ) (s i) :=
    fun i ↦ isBernoulliIndicator_boolIndicator (Fin 2) p i
  have hβ_sum : ∑ i : Fin 2, β i = 1 := sum_uniformWeight (Fin 2)
  have hR_eq_S : weightedNumerator β s r = weightedDenominator β s := by
    ext ω
    simp [r]
  have hmS : ∫ ω, weightedDenominator β s ω ∂μ = (2 / 3 : ℝ) := by
    rw [integral_weightedDenominator_eq_alpha hβ_sum hs_bern, hp]
  have hmR : ∫ ω, weightedNumerator β s r ω ∂μ = (2 / 3 : ℝ) := by
    rw [hR_eq_S, hmS]
  have hT_const : (fun ω ↦ secondOrderTaylor (∫ ω, weightedNumerator β s r ω ∂μ)
      (∫ ω, weightedDenominator β s ω ∂μ)
      (weightedNumerator β s r ω) (weightedDenominator β s ω)) = fun _ ↦ (1 : ℝ) := by
    ext ω
    rw [hmR, hmS, hR_eq_S]
    exact secondOrderTaylor_self_eq_one (by norm_num)
  have hcard2 : (Finset.univ.offDiag : Finset (Fin 2 × Fin 2)).card = 2 := by decide
  have hcard3 : (distinctTriples (Fin 2)).card = 0 := by
    rw [card_distinctTriples]; simp
  have hcard4 : (distinctQuadruples (Fin 2)).card = 0 := by
    rw [card_distinctQuadruples]; simp
  refine ⟨?_, ?_⟩
  · rw [hT_const, variance_eq_sub (memLp_const 1)]
    change (∫ _ : Fin 2 → Bool, (1 : ℝ) ^ 2 ∂μ) - (∫ _ : Fin 2 → Bool, (1 : ℝ) ∂μ) ^ 2 = 0
    simp
  · have hS2 : ∫ ω, weightedDenominator β s ω ^ 2 ∂μ = (5 / 9 : ℝ) := by
      rw [integral_weightedDenominator_sq hs_indep hs_bern]
      simp only [β, uniformWeight_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        hcard2, nsmul_eq_mul, hp]
      norm_num
    have hS3 : ∫ ω, weightedDenominator β s ω ^ 3 ∂μ = (1 / 2 : ℝ) := by
      rw [integral_weightedDenominator_cube hs_indep hs_bern]
      simp only [β, uniformWeight_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        hcard2, hcard3, nsmul_eq_mul, hp]
      norm_num
    have hS4 : ∫ ω, weightedDenominator β s ω ^ 4 ∂μ = (17 / 36 : ℝ) := by
      rw [integral_weightedDenominator_pow_four hs_indep hs_bern]
      simp only [β, uniformWeight_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        hcard2, hcard3, hcard4, nsmul_eq_mul, hp]
      norm_num
    have hR2 : ∫ ω, weightedNumerator β s r ω ^ 2 ∂μ = (5 / 9 : ℝ) := by
      rw [hR_eq_S, hS2]
    have hRS : ∫ ω, weightedNumerator β s r ω * weightedDenominator β s ω ∂μ = (5 / 9 : ℝ) := by
      simp_rw [hR_eq_S, ← sq, hS2]
    have hR2S :
        ∫ ω, weightedNumerator β s r ω ^ 2 * weightedDenominator β s ω ∂μ = (1 / 2 : ℝ) := by
      have heq : (fun ω ↦ weightedNumerator β s r ω ^ 2 * weightedDenominator β s ω) =
          fun ω ↦ weightedDenominator β s ω ^ 3 := by
        ext ω; rw [hR_eq_S]; ring
      rw [heq, hS3]
    have hRS2 :
        ∫ ω, weightedNumerator β s r ω * weightedDenominator β s ω ^ 2 ∂μ = (1 / 2 : ℝ) := by
      have heq : (fun ω ↦ weightedNumerator β s r ω * weightedDenominator β s ω ^ 2) =
          fun ω ↦ weightedDenominator β s ω ^ 3 := by
        ext ω; rw [hR_eq_S]; ring
      rw [heq, hS3]
    have hR2S2 :
        ∫ ω, weightedNumerator β s r ω ^ 2 * weightedDenominator β s ω ^ 2 ∂μ = (17 / 36 : ℝ) := by
      have heq : (fun ω ↦ weightedNumerator β s r ω ^ 2 * weightedDenominator β s ω ^ 2) =
          fun ω ↦ weightedDenominator β s ω ^ 4 := by
        ext ω; rw [hR_eq_S]; ring
      rw [heq, hS4]
    rw [hmR, hmS, hR2, hS2, hRS, hR2S, hRS2, hS3, hR2S2, hS4, paperEq15Formula_def]
    norm_num

/-- Explicit counterexample to Table 1's literal $\mathbf{E}[R S^2]$ expression
(`paperTable1ERS2Formula`): on three sites with $\alpha = 1/2$, uniform weights $\beta_i = 1/3$,
and constant field $r_i \equiv 1$, the true expectation is $1 / 4 = 9 / 36$, whereas
`paperTable1ERS2Formula` evaluates to $5 / 18 = 10 / 36 \neq 1 / 4$. -/
theorem table1_ERS2_paper_counterexample :
    ∃ (p : unitInterval) (μ : Measure (Fin 3 → Bool)) (β : Fin 3 → ℝ)
      (s r : Fin 3 → (Fin 3 → Bool) → ℝ),
      IsProbabilityMeasure μ ∧ (0 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ 1 ∧
      (∀ i, 0 < β i) ∧ (∑ i, β i = 1) ∧
      iIndepFun s μ ∧ IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ ∧
      (∀ i, IsBernoulliIndicator μ (p : ℝ) (s i)) ∧
      (∀ i, Integrable (r i) μ) ∧
      ∫ ω, weightedNumerator β s r ω * weightedDenominator β s ω ^ 2 ∂μ = (1 / 4 : ℝ) ∧
      paperTable1ERS2Formula β (p : ℝ) (fun i ↦ ∫ ω, r i ω ∂μ) = (5 / 18 : ℝ) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ := bernoulliHomMeasure (Fin 3) p
  let β := uniformWeight (Fin 3)
  let s : Fin 3 → (Fin 3 → Bool) → ℝ := boolIndicator
  let r : Fin 3 → (Fin 3 → Bool) → ℝ := fun _ _ ↦ 1
  have hp : (p : ℝ) = 1 / 2 := rfl
  refine ⟨p, μ, β, s, r, inferInstance, by norm_num [hp], by norm_num [hp],
    fun i ↦ uniformWeight_pos (Fin 3) i, sum_uniformWeight (Fin 3),
    iIndepFun_boolIndicator (Fin 3) p, bernoulliHomMeasure_fin_const_indep p,
    fun i ↦ isBernoulliIndicator_boolIndicator (Fin 3) p i,
    fun _ ↦ integrable_const 1, ?_, ?_⟩
  · rw [integral_weightedNumerator_mul_weightedDenominator_sq (iIndepFun_boolIndicator (Fin 3) p)
      (bernoulliHomMeasure_fin_const_indep p)
      (fun i ↦ isBernoulliIndicator_boolIndicator (Fin 3) p i) (fun _ ↦ integrable_const 1)]
    have hcard2 : (Finset.univ.offDiag : Finset (Fin 3 × Fin 3)).card = 6 := by decide
    have hcard3 : (distinctTriples (Fin 3)).card = 6 := by
      rw [card_distinctTriples]; simp
    simp only [integral_const, probReal_univ, one_smul, β, uniformWeight_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard2, hcard3, nsmul_eq_mul, hp]
    norm_num
  · rw [paperTable1ERS2Formula_def]
    have hcard2 : (Finset.univ.offDiag : Finset (Fin 3 × Fin 3)).card = 6 := by decide
    have hcard3 : (distinctTriples (Fin 3)).card = 6 := by
      rw [card_distinctTriples]; simp
    simp only [r, integral_const, probReal_univ, one_smul, β, uniformWeight_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard2, hcard3, nsmul_eq_mul, hp]
    norm_num

/-- Counterexample showing that factoring $\mathbf{E}[s_1^{l_1} \cdots s_N^{l_N} s_i]$ outside
the product as $(\prod_j \mathbf{E}[s_j^{l_j}]) \mathbf{E}[s_i]$ in Section 2.3's intermediate
identity does not equal $\mathbf{E}[R S^l]$ when $l \ge 1$ and $0 < \alpha < 1$, because
$s_i^2 = s_i$ a.e. must be merged with $k_i$ first. -/
theorem eq_p55_unmerged_counterexample :
    ∃ (p : unitInterval) (μ : Measure (Fin 2 → Bool)) (β : Fin 2 → ℝ)
      (s r : Fin 2 → (Fin 2 → Bool) → ℝ),
      IsProbabilityMeasure μ ∧ (0 : ℝ) < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      (∀ i, 0 < β i) ∧ (∑ i, β i = 1) ∧
      iIndepFun s μ ∧ IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ ∧
      (∀ i, IsBernoulliIndicator μ (p : ℝ) (s i)) ∧
      (∀ i, Integrable (r i) μ) ∧
      (∫ ω, weightedNumerator β s r ω * weightedDenominator β s ω ∂μ) ≠
        ∑ i, β i * (∫ ω, r i ω ∂μ) *
          ∑ k ∈ Finset.univ.piAntidiag 1,
            (Nat.multinomial Finset.univ k : ℝ) * (∏ j, β j ^ k j) *
              ((∏ j, ∫ ω, s j ω ^ k j ∂μ) * ∫ ω, s i ω ∂μ) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ := bernoulliHomMeasure (Fin 2) p
  let β := uniformWeight (Fin 2)
  let s : Fin 2 → (Fin 2 → Bool) → ℝ := boolIndicator
  let r : Fin 2 → (Fin 2 → Bool) → ℝ := fun _ _ ↦ 1
  have hp : (p : ℝ) = 1 / 2 := rfl
  refine ⟨p, μ, β, s, r, inferInstance, by norm_num [hp], by norm_num [hp],
    fun i ↦ uniformWeight_pos (Fin 2) i, sum_uniformWeight (Fin 2),
    iIndepFun_boolIndicator (Fin 2) p, bernoulliHomMeasure_fin_const_indep p,
    fun i ↦ isBernoulliIndicator_boolIndicator (Fin 2) p i,
    fun _ ↦ integrable_const 1, ?_⟩
  have hlhs : ∫ ω, weightedNumerator β s r ω * weightedDenominator β s ω ∂μ = (3 / 8 : ℝ) := by
    rw [integral_weightedNumerator_mul_weightedDenominator (iIndepFun_boolIndicator (Fin 2) p)
      (bernoulliHomMeasure_fin_const_indep p)
      (fun i ↦ isBernoulliIndicator_boolIndicator (Fin 2) p i) (fun _ ↦ integrable_const 1)]
    have hcard2 : (Finset.univ.offDiag : Finset (Fin 2 × Fin 2)).card = 2 := by decide
    simp only [integral_const, probReal_univ, one_smul, β, uniformWeight_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard2, nsmul_eq_mul, hp]
    norm_num
  have hrhs : (∑ i, β i * (∫ ω, r i ω ∂μ) *
      ∑ k ∈ Finset.univ.piAntidiag 1,
        (Nat.multinomial Finset.univ k : ℝ) * (∏ j, β j ^ k j) *
          ((∏ j, ∫ ω, s j ω ^ k j ∂μ) * ∫ ω, s i ω ∂μ)) = (1 / 4 : ℝ) := by
    have hs_bern := fun i ↦ isBernoulliIndicator_boolIndicator (Fin 2) p i
    have hterm : ∀ i : Fin 2,
        (∑ k ∈ Finset.univ.piAntidiag 1,
          (Nat.multinomial Finset.univ k : ℝ) * (∏ j, β j ^ k j) *
            ((∏ j, ∫ ω, s j ω ^ k j ∂μ) * ∫ ω, s i ω ∂μ)) =
          (p : ℝ) ^ 2 := by
      intro i
      have h1 : (∑ k ∈ Finset.univ.piAntidiag 1,
          (Nat.multinomial Finset.univ k : ℝ) * (∏ j, β j ^ k j) *
            ((∏ j, ∫ ω, s j ω ^ k j ∂μ) * ∫ ω, s i ω ∂μ)) =
          (p : ℝ) * (∫ ω, weightedDenominator β s ω ^ 1 ∂μ) := by
        rw [integral_weightedDenominator_pow_eq_multinomial (iIndepFun_boolIndicator (Fin 2) p)
          hs_bern 1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [(hs_bern i).integral_eq]
        ring
      have hS1 : ∫ ω, weightedDenominator β s ω ^ 1 ∂μ = (p : ℝ) := by
        simpa only [pow_one] using integral_weightedDenominator_eq_alpha (sum_uniformWeight (Fin 2))
          hs_bern
      rw [h1, hS1, sq]
    simp_rw [hterm]
    simp only [r, integral_const, probReal_univ, one_smul, β, uniformWeight_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hp]
    norm_num
  rw [hlhs, hrhs]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2304_04249
