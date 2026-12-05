module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vered Paslev, Wasim Huleihel, "Testing
   Dependency of Unlabeled Databases", arXiv:2311.05874, https://arxiv.org/abs/2311.05874, DOI:
   https://doi.org/10.1109/tit.2024.3442977. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05874.GaussianExamples
public import Papers.arxiv_2311_05874.BernoulliExamples
public import Papers.arxiv_2311_05874.LowerBounds
public import Papers.arxiv_2311_05874.SumTest
public import Papers.arxiv_2311_05874.CountTest

/-!
# Source Discrepancy Counterexamples for Unlabeled Database Testing (arXiv:2311.05874)

Genuine-carrier counterexample theorems under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) refuting every verified mathematical discrepancy in
`main.tex` (`arXiv:2311.05874v1`) of Vered Paslev and Wasim
Huleihel, *Testing Dependency of Unlabeled Databases*, reusing the exact Gaussian and Bernoulli
database models formalized in `GaussianExamples` and `BernoulliExamples`.

## Main results

- **Section 2 prose (`main.tex` line 215)**:
  `Papers.arxiv_2311_05874.erratum_sec2_tv_limit_strong_detection` proves that along a strongly
  detectable Bernoulli database sequence, `minAvgRisk → 0` while `probTvDist → 1 ≠ 0`.
- **Section 3 full-space resolvent (`main.tex` line 268)**:
  `Papers.arxiv_2311_05874.erratum_full_space_resolvent_noninvertible` proves that
  `1 - likelihoodIntegralCLM hmem ^ 2` annihilates `constOneLp μ ≠ 0` and is not a unit.
- **Section 3, Example 2 (`main.tex` lines 326--327)**:
  `Papers.arxiv_2311_05874.erratum_bernoulli_likelihoodKernel_swapped` proves that the `(0, 0)`
  and off-diagonal branches of the Bernoulli likelihood kernel are swapped in the source display.
- **Section 3, Theorem 4 (`main.tex` lines 381, 392, 396)**:
  `Papers.arxiv_2311_05874.literalSumTest`,
  `Papers.arxiv_2311_05874.erratum_sumTest_normalization_mismatch`, and
  `Papers.arxiv_2311_05874.erratum_thm4_literal_bound_false` refute both the `1 / (d n^2)` vs.
  `d n` normalization mismatch and the missing `Var_P` term in the literal risk upper bound.
- **Section 3, Example 3 (`main.tex` lines 437, 441, 445, 450)**:
  `Papers.arxiv_2311_05874.erratum_gaussian_cgf_and_chernoff_zero` refutes the null MGF/CGF
  formulas, the claimed lower bound `-(1/4) log(1 - ρ^2)` on `E_Q(0)`, and the convergence domain
  `|λ| < 1 / ρ^2` for `\psi_P`.
- **Section 3, Example 4 (`main.tex` line 472)**:
  `Papers.arxiv_2311_05874.erratum_bernoulli_count_test_cramer_cap` and
  `Papers.arxiv_2311_05874.erratum_bernoulli_count_test_fixed_d_fails` prove that the Bernoulli
  count test fails to achieve strong detection at fixed `d` even under `\rho^2 = 1 - o(n^{-4/d})`.

## Source correspondence

Corresponds to verified errata in `main.tex` (`arXiv:2311.05874v1`):
- Section 2 (line 215): `erratum_sec2_tv_limit_strong_detection`.
- Section 3 (line 268): `erratum_full_space_resolvent_noninvertible`.
- Section 3, Example 2 (lines 326--327): `erratum_bernoulli_likelihoodKernel_swapped`.
- Section 3, Theorem 4 (lines 381, 392, 396): `literalSumTest`,
  `erratum_sumTest_normalization_mismatch`, `erratum_thm4_literal_bound_false`.
- Section 3, Example 3 (lines 437, 441, 445, 450): `erratum_gaussian_cgf_and_chernoff_zero`.
- Section 3, Example 4 (line 472): `erratum_bernoulli_count_test_cramer_cap`,
  `erratum_bernoulli_count_test_fixed_d_fails`.

## Formalization Notes

Every theorem in this module is a formal counterexample to a compiled statement in
`main.tex` (`arXiv:2311.05874v1`), paired with the corresponding
sharp repairs proved in `LowerBounds`, `SumTest`, `GaussianExamples`, and `BernoulliExamples`.
-/

public section

namespace Papers.arxiv_2311_05874

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

/-! ### 1. Section 2 prose (`main.tex` line 215): TV limit for strong detection -/

section SecTwoTVLimit

/-- Counterexample to the prose claim `\lim d_{\mathrm{TV}}(P_{H_0}, P_{H_1}) = 0` for strong
detection (`main.tex` line 215): on the strongly detectable Bernoulli sequence `n_k = 1`,
`d_k = k + 1`, `p = τ = 1/2`, the optimal average risk `minAvgRisk` tends to `0` while
`probTvDist` tends to `1` (hence does not tend to `0`). -/
theorem erratum_sec2_tv_limit_strong_detection :
    let Q := bernoulliNull (1 / 2) (1 / 2)
    let P := bernoulliJoint (1 / 2) (1 / 2)
    IsStrongDetectionAdmissible (fun _ ↦ 1) (fun k ↦ k + 1) (fun _ ↦ Q) (fun _ ↦ P) ∧
      Tendsto (fun k ↦ minAvgRisk 1 (k + 1) Q P) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ probTvDist (nullDbMeasure 1 (k + 1) Q) (avgAltDbMeasure 1 (k + 1) P))
        atTop (𝓝 1) ∧
      ¬ Tendsto (fun k ↦ probTvDist (nullDbMeasure 1 (k + 1) Q) (avgAltDbMeasure 1 (k + 1) P))
        atTop (𝓝 0) := by
  dsimp only
  let Q := bernoulliNull (1 / 2) (1 / 2)
  let P := bernoulliJoint (1 / 2) (1 / 2)
  let _ : IsProbabilityMeasure Q :=
    isProbabilityMeasure_bernoulliNull (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_bernoulliJoint (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcorr : bernoulliCorr (1 / 2) (1 / 2) = 1 / 3 := by
    rw [bernoulliCorr_def]; norm_num
  have hstrong :
      IsStrongDetectionAdmissible (fun _ ↦ 1) (fun k ↦ k + 1) (fun _ ↦ Q) (fun _ ↦ P) := by
    refine bernoulli_sum_strong_detection_of_bounded_marginals
      (fun _ ↦ 1) (fun k ↦ k + 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
      (Eventually.of_forall fun _ ↦ le_rfl)
      (Eventually.of_forall fun k ↦ Nat.succ_le_succ (Nat.zero_le k))
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      ⟨1 / 4, by norm_num, Eventually.of_forall fun _ ↦ by norm_num⟩ ?_
    simp_rw [hcorr, Nat.cast_add, Nat.cast_one]
    exact (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const
      (by norm_num : (0 : ℝ) < (1 / 3 : ℝ) ^ 2)
  have hmin : Tendsto (fun k ↦ minimaxRisk 1 (k + 1) Q P) atTop (𝓝 0) :=
    (isStrongDetectionAdmissible_iff _ _ _ _).mp hstrong
  have havg : Tendsto (fun k ↦ minAvgRisk 1 (k + 1) Q P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmin
      (Eventually.of_forall fun k ↦ minAvgRisk_nonneg 1 (k + 1) Q P)
      (Eventually.of_forall fun k ↦ minAvgRisk_le_minimaxRisk 1 (k + 1) Q P)
  have htv_eq : ∀ k,
      probTvDist (nullDbMeasure 1 (k + 1) Q) (avgAltDbMeasure 1 (k + 1) P) =
        1 - minAvgRisk 1 (k + 1) Q P := fun k ↦ by
    linarith [minAvgRisk_eq_one_sub_probTvDist 1 (k + 1) Q P]
  have htv1 : Tendsto
      (fun k ↦ probTvDist (nullDbMeasure 1 (k + 1) Q) (avgAltDbMeasure 1 (k + 1) P))
      atTop (𝓝 1) := by
    simp_rw [htv_eq]
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub havg
  refine ⟨hstrong, havg, htv1, fun htv0 ↦ ?_⟩
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique htv1 htv0
  norm_num at h10

end SecTwoTVLimit

/-! ### 2. Section 3 (`main.tex` line 268): Full-space resolvent `1 - L^2` is not invertible -/

section FullSpaceResolvent

/-- Counterexample showing that the full-space resolvent `1 - L^2` in `main.tex` line 268 is not
invertible: for the correlated Bernoulli model `p = τ = 1/2`, `1 - likelihoodIntegralCLM hmem ^ 2`
annihilates the nonzero constant-one function `constOneLp μ` and is therefore not a unit. -/
theorem erratum_full_space_resolvent_noninvertible :
    let μ := bernoulliMarginal (1 / 2) (1 / 2)
    let P := bernoulliJoint (1 / 2) (1 / 2)
    have hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ) := by
      rw [← bernoulliNull_def]; exact memLp_likelihoodKernel_bernoulliJoint (1 / 2) (1 / 2)
    ((1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - likelihoodIntegralCLM hmem ^ 2) (constOneLp μ) = 0 ∧
      constOneLp μ ≠ 0 ∧
      ¬ IsUnit ((1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - likelihoodIntegralCLM hmem ^ 2) := by
  dsimp only
  let μ := bernoulliMarginal (1 / 2) (1 / 2)
  let P := bernoulliJoint (1 / 2) (1 / 2)
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_bernoulliMarginal (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ) := by
    rw [← bernoulliNull_def]; exact memLp_likelihoodKernel_bernoulliJoint (1 / 2) (1 / 2)
  have hPQ : P ≪ μ.prod μ := by
    rw [← bernoulliNull_def]
    exact bernoulliJoint_ac_null (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hfst : P.map Prod.fst = μ :=
    bernoulliJoint_map_fst (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hfix : likelihoodIntegralCLM hmem (constOneLp μ) = constOneLp μ :=
    likelihoodIntegralCLM_constOneLp hPQ hfst hmem
  have hsq : (likelihoodIntegralCLM hmem ^ 2) (constOneLp μ) = constOneLp μ := by
    rw [sq]
    change likelihoodIntegralCLM hmem (likelihoodIntegralCLM hmem (constOneLp μ)) = constOneLp μ
    rw [hfix, hfix]
  have hker :
      ((1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - likelihoodIntegralCLM hmem ^ 2) (constOneLp μ) = 0 := by
    rw [sub_apply, hsq]
    exact sub_self _
  have hne : constOneLp μ ≠ 0 := constOneLp_ne_zero μ
  refine ⟨hker, hne, fun hu ↦ ?_⟩
  obtain ⟨u, hu⟩ := hu
  have hzero : constOneLp μ = 0 := by
    calc constOneLp μ = (u⁻¹ * u : (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)ˣ).val (constOneLp μ) := by
          simp
      _ = u⁻¹.val (u.val (constOneLp μ)) := rfl
      _ = u⁻¹.val 0 := by rw [hu, hker]
      _ = 0 := map_zero _
  exact hne hzero

end FullSpaceResolvent

/-! ### 3. Section 3, Example 2 (`main.tex` lines 326--327): Swapped Bernoulli kernel branches -/

section BernoulliKernelSwapped

/-- Counterexample to the swapped `(0, 0)` and off-diagonal branches of the Bernoulli likelihood
kernel in `main.tex` lines 326--327, evaluated at `p = τ = 1/2`. -/
theorem erratum_bernoulli_likelihoodKernel_swapped :
    likelihoodKernel (bernoulliMarginal (1 / 2) (1 / 2))
        (bernoulliJoint (1 / 2) (1 / 2)) (false, false) = 10 / 9 ∧
      likelihoodKernel (bernoulliMarginal (1 / 2) (1 / 2))
        (bernoulliJoint (1 / 2) (1 / 2)) (false, false) ≠
        (1 - (1 / 2 : ℝ)) / (1 - (1 / 2) * (1 / 2)) ∧
      likelihoodKernel (bernoulliMarginal (1 / 2) (1 / 2))
        (bernoulliJoint (1 / 2) (1 / 2)) (false, true) = 2 / 3 ∧
      likelihoodKernel (bernoulliMarginal (1 / 2) (1 / 2))
        (bernoulliJoint (1 / 2) (1 / 2)) (false, true) ≠
        (1 - 2 * (1 / 2 : ℝ) * (1 / 2) + (1 / 2) ^ 2 * (1 / 2)) /
          (1 - (1 / 2) * (1 / 2)) ^ 2 := by
  obtain ⟨_, hff, _, hft⟩ := likelihoodKernel_bernoulli
    (p := 1 / 2) (τ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hff' :
      likelihoodKernel (bernoulliMarginal (1 / 2) (1 / 2))
        (bernoulliJoint (1 / 2) (1 / 2)) (false, false) = 10 / 9 := by
    rw [hff]; norm_num
  have hft' :
      likelihoodKernel (bernoulliMarginal (1 / 2) (1 / 2))
        (bernoulliJoint (1 / 2) (1 / 2)) (false, true) = 2 / 3 := by
    rw [hft]; norm_num
  refine ⟨hff', ?_, hft', ?_⟩
  · rw [hff']; norm_num
  · rw [hft']; norm_num

end BernoulliKernelSwapped

/-! ### 4. Section 3, Theorem 4 (`main.tex` lines 381, 392, 396): Sum test discrepancies -/

section SumTestErrata

/-- Literal normalized sum test from `\eqref{eqn:testSummain}` (`main.tex` line 381), dividing
`sumStat n d P z` by `d * n^2` before comparing with `τ`. -/
noncomputable def literalSumTest {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (n d : ℕ) (P : Measure (α × β)) (τ : ℝ) (z : DbPair α β n d) : Fin 2 :=
  let _ := Classical.propDecidable
  if τ ≤ ((d : ℝ) * (n : ℝ) ^ 2)⁻¹ * sumStat n d P z then 1 else 0

/-- Definitional unfolding of `literalSumTest`. -/
theorem literalSumTest_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (n d : ℕ) (P : Measure (α × β)) (τ : ℝ) (z : DbPair α β n d) :
    literalSumTest n d P τ z =
      @ite _ (τ ≤ ((d : ℝ) * (n : ℝ) ^ 2)⁻¹ * sumStat n d P z)
        (Classical.propDecidable _) 1 0 := by rfl

/-- Acceptance characterization of `literalSumTest`. -/
@[simp, grind =] theorem literalSumTest_eq_one_iff {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (n d : ℕ) (P : Measure (α × β)) (τ : ℝ) (z : DbPair α β n d) :
    literalSumTest n d P τ z = 1 ↔ τ ≤ ((d : ℝ) * (n : ℝ) ^ 2)⁻¹ * sumStat n d P z := by
  classical
  rw [literalSumTest_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 (by decide), fun h' ↦ absurd h' h⟩

/-- Rejection characterization of `literalSumTest`. -/
@[simp, grind =] theorem literalSumTest_eq_zero_iff {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (n d : ℕ) (P : Measure (α × β)) (τ : ℝ) (z : DbPair α β n d) :
    literalSumTest n d P τ z = 0 ↔ ((d : ℝ) * (n : ℝ) ^ 2)⁻¹ * sumStat n d P z < τ := by
  classical
  rw [literalSumTest_def]
  split_ifs with h
  · exact ⟨fun h0 ↦ absurd h0 (by decide), fun hlt ↦ absurd h (not_le.mpr hlt)⟩
  · exact ⟨fun _ ↦ not_le.mp h, fun _ ↦ rfl⟩

/-- Counterexample to the normalization mismatch between `\eqref{eqn:testSummain}` (`main.tex`
line 381, dividing by `d * n^2`) and the threshold `\tau_{\mathrm{sum}} = d n d_{\mathrm{SKL}}`
(`main.tex` line 392): on the correlated Bernoulli model `p = τ = 1/2` at `n = 33`, `d = 200`,
`literalSumTest` is identically `0`, so its worst-case risk is `1`, strictly exceeding both the
literal Theorem 4 RHS (`18 / 25`) and the repaired Theorem 4 RHS (`< 1`). -/
theorem erratum_sumTest_normalization_mismatch :
    let P := bernoulliJoint (1 / 2) (1 / 2)
    let Q := bernoulliNull (1 / 2) (1 / 2)
    let τ_sum := sumThreshold 200 33 P Q
    (∀ z : DbPair Bool Bool 33 200, literalSumTest 33 200 P τ_sum z = 0) ∧
      worstCaseRisk 33 200 Q P (literalSumTest 33 200 P τ_sum) = 1 ∧
      4 * variance (fun p : Bool × Bool ↦ centeredLLR P p.1 p.2) Q /
        ((200 : ℝ) * ((1 / 2 : ℝ) * symmKLDiv P Q) ^ 2) <
        worstCaseRisk 33 200 Q P (literalSumTest 33 200 P τ_sum) ∧
      4 * variance (fun p : Bool × Bool ↦ centeredLLR P p.1 p.2) P /
          ((200 : ℝ) * (33 : ℝ) * symmKLDiv P Q ^ 2) +
        12 * variance (fun p : Bool × Bool ↦ centeredLLR P p.1 p.2) Q /
          ((200 : ℝ) * symmKLDiv P Q ^ 2) <
        worstCaseRisk 33 200 Q P (literalSumTest 33 200 P τ_sum) := by
  dsimp only
  let P := bernoulliJoint (1 / 2) (1 / 2)
  let Q := bernoulliNull (1 / 2) (1 / 2)
  let τ_sum := sumThreshold 200 33 P Q
  let _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_bernoulliJoint (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hC : 0 < bernoulliLogOddsRatio (1 / 2) (1 / 2) :=
    bernoulliLogOddsRatio_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcorr : bernoulliCorr (1 / 2) (1 / 2) = 1 / 3 := by
    rw [bernoulliCorr_def]; norm_num
  have hK_le : ∀ x y : Bool,
      centeredLLR P x y ≤ (9 / 16 : ℝ) * bernoulliLogOddsRatio (1 / 2) (1 / 2) :=
    fun x y ↦ by
      rw [centeredLLR_bernoulli (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      cases x <;> cases y <;> simp only [boolToReal_false, boolToReal_true] <;> nlinarith
  have hskl : symmKLDiv P Q = (1 / 16 : ℝ) * bernoulliLogOddsRatio (1 / 2) (1 / 2) := by
    rw [symmKLDiv_bernoulli (by norm_num) (by norm_num) (by norm_num) (by norm_num), hcorr]
    ring
  have hτ_val : τ_sum = (6600 / 32 : ℝ) * bernoulliLogOddsRatio (1 / 2) (1 / 2) := by
    dsimp only [τ_sum]
    rw [sumThreshold_def, hskl]; norm_num; ring
  have hall0 : ∀ z : DbPair Bool Bool 33 200, literalSumTest 33 200 P τ_sum z = 0 := fun z ↦ by
    rw [literalSumTest_eq_zero_iff]
    have hsum_le : sumStat 33 200 P z ≤
        ((200 : ℝ) * (33 : ℝ) ^ 2) * ((9 / 16 : ℝ) * bernoulliLogOddsRatio (1 / 2) (1 / 2)) := by
      rw [sumStat_def]
      calc ∑ i : Fin 33, ∑ j : Fin 33, ∑ l : Fin 200, centeredLLR P (z.1 i l) (z.2 j l)
          ≤ ∑ _ : Fin 33, ∑ _ : Fin 33, ∑ _ : Fin 200,
              ((9 / 16 : ℝ) * bernoulliLogOddsRatio (1 / 2) (1 / 2)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              Finset.sum_le_sum fun l _ ↦ hK_le (z.1 i l) (z.2 j l)
        _ = ((200 : ℝ) * (33 : ℝ) ^ 2) *
              ((9 / 16 : ℝ) * bernoulliLogOddsRatio (1 / 2) (1 / 2)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num; ring
    have hnorm_le : ((200 : ℝ) * (33 : ℝ) ^ 2)⁻¹ * sumStat 33 200 P z ≤
        (9 / 16 : ℝ) * bernoulliLogOddsRatio (1 / 2) (1 / 2) := by
      have hpos : (0 : ℝ) < (200 : ℝ) * (33 : ℝ) ^ 2 := by positivity
      calc ((200 : ℝ) * (33 : ℝ) ^ 2)⁻¹ * sumStat 33 200 P z
          ≤ ((200 : ℝ) * (33 : ℝ) ^ 2)⁻¹ *
              (((200 : ℝ) * (33 : ℝ) ^ 2) *
                ((9 / 16 : ℝ) * bernoulliLogOddsRatio (1 / 2) (1 / 2))) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpos.le)
        _ = (9 / 16 : ℝ) * bernoulliLogOddsRatio (1 / 2) (1 / 2) := by
            field_simp [hpos.ne']
    rw [hτ_val]
    nlinarith
  have hrisk : worstCaseRisk 33 200 Q P (literalSumTest 33 200 P τ_sum) = 1 := by
    have hfun : literalSumTest 33 200 P τ_sum = fun _ ↦ 0 := funext hall0
    rw [hfun, worstCaseRisk_const_zero]
  have hratioQ :
      variance (fun p : Bool × Bool ↦ centeredLLR P p.1 p.2) Q / symmKLDiv P Q ^ 2 = 9 := by
    rw [variance_centeredLLR_bernoulli_Q_div_symmKLDiv_sq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), hcorr]
    norm_num
  have hratioP :
      variance (fun p : Bool × Bool ↦ centeredLLR P p.1 p.2) P / symmKLDiv P Q ^ 2 = 12 := by
    rw [variance_centeredLLR_bernoulli_P (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hskl, hcorr]
    field_simp [hC.ne']
    norm_num
  refine ⟨hall0, hrisk, ?_, ?_⟩
  · rw [hrisk]
    have hlhs : 4 * variance (fun p : Bool × Bool ↦ centeredLLR P p.1 p.2) Q /
        ((200 : ℝ) * ((1 / 2 : ℝ) * symmKLDiv P Q) ^ 2) =
        (16 / 200 : ℝ) *
          (variance (fun p : Bool × Bool ↦ centeredLLR P p.1 p.2) Q / symmKLDiv P Q ^ 2) := by
      ring
    rw [hlhs, hratioQ]; norm_num
  · rw [hrisk]
    have hlhs : 4 * variance (fun p : Bool × Bool ↦ centeredLLR P p.1 p.2) P /
          ((200 : ℝ) * (33 : ℝ) * symmKLDiv P Q ^ 2) +
        12 * variance (fun p : Bool × Bool ↦ centeredLLR P p.1 p.2) Q /
          ((200 : ℝ) * symmKLDiv P Q ^ 2) =
        (4 / (200 * 33 : ℝ)) *
          (variance (fun p : Bool × Bool ↦ centeredLLR P p.1 p.2) P / symmKLDiv P Q ^ 2) +
        (12 / 200 : ℝ) *
          (variance (fun p : Bool × Bool ↦ centeredLLR P p.1 p.2) Q / symmKLDiv P Q ^ 2) := by
      ring
    rw [hlhs, hratioP, hratioQ]; norm_num

/-- Counterexample to the literal Theorem 4 upper bound (`main.tex` line 396) even on the repaired
unnormalized `sumTest` at threshold `sumThreshold d n P Q`: for correlated Bernoulli parameters
`p = 2 / 10001`, `τ = 10001 / 20000` (`τ * p = 1 / 10000`, `ρ = 1 / 2`) at `n = 1`, `d = 100`,
the literal RHS equals `16 / 25 = 0.64`, while the all-`false` database alone gives
`worstCaseRisk ≥ 49 / 50 = 0.98 > 16 / 25`. -/
theorem erratum_thm4_literal_bound_false :
    let p : ℝ := 2 / 10001
    let τ : ℝ := 10001 / 20000
    let P := bernoulliJoint p τ
    let Q := bernoulliNull p τ
    let τ_sum := sumThreshold 100 1 P Q
    (0 < p ∧ p < 1 ∧ 0 < τ ∧ τ < 1 ∧ bernoulliCorr p τ = 1 / 2) ∧
      4 * variance (fun z : Bool × Bool ↦ centeredLLR P z.1 z.2) Q /
        ((100 : ℝ) * ((1 / 2 : ℝ) * symmKLDiv P Q) ^ 2) = 16 / 25 ∧
      (49 / 50 : ℝ) ≤ worstCaseRisk 1 100 Q P (sumTest 1 100 P τ_sum) ∧
      4 * variance (fun z : Bool × Bool ↦ centeredLLR P z.1 z.2) Q /
        ((100 : ℝ) * ((1 / 2 : ℝ) * symmKLDiv P Q) ^ 2) <
        worstCaseRisk 1 100 Q P (sumTest 1 100 P τ_sum) := by
  dsimp only
  let p : ℝ := 2 / 10001
  let τ : ℝ := 10001 / 20000
  let P := bernoulliJoint p τ
  let Q := bernoulliNull p τ
  let τ_sum := sumThreshold 100 1 P Q
  have hp0 : 0 < p := by norm_num [p]
  have hp1 : p < 1 := by norm_num [p]
  have hτ0 : 0 < τ := by norm_num [τ]
  have hτ1 : τ < 1 := by norm_num [τ]
  have hcorr : bernoulliCorr p τ = 1 / 2 := by
    rw [bernoulliCorr_def]; norm_num [p, τ]
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_bernoulliJoint hp0 hp1 hτ0 hτ1
  have hC : 0 < bernoulliLogOddsRatio p τ := bernoulliLogOddsRatio_pos hp0 hp1 hτ0 hτ1
  have hrhs :
      4 * variance (fun z : Bool × Bool ↦ centeredLLR P z.1 z.2) Q /
        ((100 : ℝ) * ((1 / 2 : ℝ) * symmKLDiv P Q) ^ 2) = 16 / 25 := by
    have hrew :
        4 * variance (fun z : Bool × Bool ↦ centeredLLR P z.1 z.2) Q /
          ((100 : ℝ) * ((1 / 2 : ℝ) * symmKLDiv P Q) ^ 2) =
        (16 / 100 : ℝ) *
          (variance (fun z : Bool × Bool ↦ centeredLLR P z.1 z.2) Q / symmKLDiv P Q ^ 2) := by
      ring
    rw [hrew, variance_centeredLLR_bernoulli_Q_div_symmKLDiv_sq hp0 hp1 hτ0 hτ1, hcorr]
    norm_num
  let z0 : DbPair Bool Bool 1 100 := (fun _ _ ↦ false, fun _ _ ↦ false)
  have hz0_zero : sumTest 1 100 P τ_sum z0 = 0 := by
    rw [sumTest_eq_zero_iff, sumStat_def]
    simp only [z0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_one, one_mul, Nat.cast_ofNat]
    rw [centeredLLR_bernoulli hp0 hp1 hτ0 hτ1, boolToReal_false]
    dsimp only [τ_sum]
    rw [sumThreshold_def, symmKLDiv_bernoulli hp0 hp1 hτ0 hτ1, hcorr]
    have hq : τ * p = 1 / 10000 := by norm_num [p, τ]
    rw [hq]
    nlinarith
  have hPff : P {(false, false)} = ENNReal.ofReal (1 - 2 * τ * p + τ ^ 2 * p) := by
    dsimp only [P]
    rw [bernoulliJoint_def]
    simp [Measure.dirac_apply']
  have hmass_z0 : altDbMeasure 1 100 P 1 {z0} = (P {(false, false)}) ^ 100 := by
    rw [altDbMeasure_one, alignedDbMeasure_def,
      Measure.map_apply (rowPairToDbPair Bool Bool 1 100).measurable (measurableSet_singleton z0)]
    have hpre : (rowPairToDbPair Bool Bool 1 100) ⁻¹' {z0} =
        Set.univ.pi (fun _ : Fin 1 ↦ Set.univ.pi (fun _ : Fin 100 ↦ {(false, false)})) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi,
        rowPairToDbPair_apply, funext_iff, z0, Prod.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩ i l; exact ⟨h1 i l, h2 i l⟩
      · intro h; exact ⟨fun i l ↦ (h i l).1, fun i l ↦ (h i l).2⟩
    rw [hpre, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
    rw [Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hrisk_ge : (49 / 50 : ℝ) ≤ worstCaseRisk 1 100 Q P (sumTest 1 100 P τ_sum) := by
    have hle1 : (altDbMeasure 1 100 P 1).real {z0} ≤
        (altDbMeasure 1 100 P 1).real {z | sumTest 1 100 P τ_sum z = 0} :=
      measureReal_mono (Set.singleton_subset_iff.mpr hz0_zero)
    have hle2 : (altDbMeasure 1 100 P 1).real {z | sumTest 1 100 P τ_sum z = 0} ≤
        worstCaseRisk 1 100 Q P (sumTest 1 100 P τ_sum) := by
      rw [worstCaseRisk_def]
      have hsup : (altDbMeasure 1 100 P 1).real {z | sumTest 1 100 P τ_sum z = 0} ≤
          (Finset.univ : Finset (Equiv.Perm (Fin 1))).sup' Finset.univ_nonempty
            fun σ ↦ (altDbMeasure 1 100 P σ).real {z | sumTest 1 100 P τ_sum z = 0} :=
        Finset.le_sup'
          (fun σ ↦ (altDbMeasure 1 100 P σ).real {z | sumTest 1 100 P τ_sum z = 0})
          (Finset.mem_univ (1 : Equiv.Perm (Fin 1)))
      linarith [measureReal_nonneg (μ := nullDbMeasure 1 100 Q)
        (s := {z | sumTest 1 100 P τ_sum z = 1})]
    have hbase : (4999 / 5000 : ℝ) ≤ 1 - 2 * τ * p + τ ^ 2 * p := by norm_num [p, τ]
    have hbern : (49 / 50 : ℝ) ≤ (4999 / 5000 : ℝ) ^ 100 := by
      have h1 := one_add_mul_le_pow (a := (-1 / 5000 : ℝ)) (by norm_num) 100
      norm_num at h1 ⊢
    have hreal_z0 : (altDbMeasure 1 100 P 1).real {z0} = (1 - 2 * τ * p + τ ^ 2 * p) ^ 100 := by
      rw [measureReal_def, hmass_z0, hPff, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by norm_num [p, τ])]
    calc (49 / 50 : ℝ) ≤ (4999 / 5000 : ℝ) ^ 100 := hbern
      _ ≤ (1 - 2 * τ * p + τ ^ 2 * p) ^ 100 := pow_le_pow_left₀ (by norm_num) hbase 100
      _ = (altDbMeasure 1 100 P 1).real {z0} := hreal_z0.symm
      _ ≤ worstCaseRisk 1 100 Q P (sumTest 1 100 P τ_sum) := hle1.trans hle2
  exact ⟨⟨hp0, hp1, hτ0, hτ1, hcorr⟩, hrhs, hrisk_ge, by linarith⟩

end SumTestErrata

/-! ### 5. Section 3, Example 3 (`main.tex` lines 437, 441, 445, 450): Gaussian CGF & `E_Q(0)` -/

section GaussianCGFErrata

private lemma lintegral_stdGaussian1D_eq {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : ℝ, f x ∂stdGaussian1D =
      ∫⁻ x : ℝ, f x * ENNReal.ofReal (gaussianPDFReal 0 1 x) ∂volume := by
  rw [stdGaussian1D_def, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hf]
  congr 1; ext x; simp only [Pi.mul_apply, gaussianPDF_def]; rw [mul_comm]

private lemma lintegral_gaussianNull_eq_double_volume {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p : ℝ × ℝ, f p ∂gaussianNullMeasure =
      ∫⁻ x : ℝ, (∫⁻ y : ℝ, f (x, y) * ENNReal.ofReal (gaussianPDFReal 0 1 y) *
        ENNReal.ofReal (gaussianPDFReal 0 1 x) ∂volume) ∂volume := by
  rw [gaussianNullMeasure_def, lintegral_prod _ hf.aemeasurable,
    lintegral_stdGaussian1D_eq (Measurable.lintegral_prod_right' hf)]
  refine lintegral_congr fun x ↦ ?_
  have hfx : Measurable fun y : ℝ ↦ f (x, y) := hf.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_stdGaussian1D_eq hfx, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]

private lemma not_mem_integrableExpSet_gaussianLLR_Q_half_of_two_le {t : ℝ} (ht : 2 ≤ |1 - t|) :
    t ∉ integrableExpSet (llr (gaussianJointMeasure (1 / 2)) gaussianNullMeasure)
      gaussianNullMeasure := by
  intro hmem
  have hρ : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hint_llr : Integrable
      (fun p : ℝ × ℝ ↦
        Real.exp (t * llr (gaussianJointMeasure (1 / 2)) gaussianNullMeasure p))
      gaussianNullMeasure := hmem
  let qf : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (t * (-(p.1 ^ 2 + p.2 ^ 2) * (1 / 2 : ℝ) ^ 2 + 2 * p.1 * p.2 * (1 / 2)) /
      (2 * (1 - (1 / 2 : ℝ) ^ 2)))
  have hint_exp : Integrable qf gaussianNullMeasure := by
    have hcongr : Integrable
        (fun p : ℝ × ℝ ↦
          Real.exp ((t / 2) * Real.log (1 - (1 / 2 : ℝ) ^ 2)) *
            Real.exp (t * llr (gaussianJointMeasure (1 / 2)) gaussianNullMeasure p))
        gaussianNullMeasure := hint_llr.const_mul _
    refine hcongr.congr ?_
    filter_upwards [llr_gaussianJointMeasure_ae_eq hρ] with p hp
    dsimp only [qf]
    rw [hp, ← Real.exp_add]; congr 1; ring
  have hfin : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (qf p) ∂gaussianNullMeasure < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).mp
      hint_exp.hasFiniteIntegral
  let E : ℝ → ℝ → ℝ := fun x y ↦
    ((t - 3) / 12) * (x + y) ^ 2 - ((t + 1) / 4) * (x - y) ^ 2
  have hE_eq : ∀ x y : ℝ,
      t * (-(x ^ 2 + y ^ 2) * (1 / 2 : ℝ) ^ 2 + 2 * x * y * (1 / 2)) /
          (2 * (1 - (1 / 2 : ℝ) ^ 2)) + -(y ^ 2) / 2 + -(x ^ 2) / 2 = E x y := fun x y ↦ by
    dsimp only [E]; ring
  have hpi : 0 < 2 * Real.pi := by positivity
  have hfactor : ∀ x y : ℝ,
      ENNReal.ofReal (qf (x, y)) *
        ENNReal.ofReal (gaussianPDFReal 0 1 y) *
        ENNReal.ofReal (gaussianPDFReal 0 1 x) =
      ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (Real.exp (E x y)) := fun x y ↦ by
    have hnn1 : 0 ≤ qf (x, y) * gaussianPDFReal 0 1 y :=
      mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg 0 1 y)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hnn1,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [qf]
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    have hsqpi : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hpi.le]
    calc Real.exp (t * (-(x ^ 2 + y ^ 2) * (1 / 2 : ℝ) ^ 2 + 2 * x * y * (1 / 2)) /
            (2 * (1 - (1 / 2 : ℝ) ^ 2))) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            (Real.exp (t * (-(x ^ 2 + y ^ 2) * (1 / 2 : ℝ) ^ 2 + 2 * x * y * (1 / 2)) /
              (2 * (1 - (1 / 2 : ℝ) ^ 2))) *
              Real.exp (-(y ^ 2) / 2) * Real.exp (-(x ^ 2) / 2)) := by ring
      _ = (2 * Real.pi)⁻¹ * Real.exp (E x y) := by
          rw [hsqpi, ← Real.exp_add, ← Real.exp_add, hE_eq]
  have hqf_cont : Continuous qf := by dsimp only [qf]; fun_prop
  have hqf_meas : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (qf p) :=
    hqf_cont.measurable.ennreal_ofReal
  have hlint_eq : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (qf p) ∂gaussianNullMeasure =
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ x : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (E x y)) ∂volume) ∂volume := by
    rw [lintegral_gaussianNull_eq_double_volume hqf_meas]
    simp_rw [hfactor, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Show the inner `lintegral` is bounded below by a positive constant independent of `x`.
  have hlower : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ,
      ENNReal.ofReal c ≤ ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (E x y)) ∂volume := by
    rcases le_abs.mp ht with hle | hge
    · -- `t ≤ -1`: `(t - 3)/12 < 0` and `-(t + 1)/4 ≥ 0`; restrict to `y ∈ Icc (-x) (-x + 1)`.
      refine ⟨Real.exp ((t - 3) / 12), Real.exp_pos _, fun x ↦ ?_⟩
      have hset : ∫⁻ y in Icc (-x) (-x + 1), ENNReal.ofReal (Real.exp ((t - 3) / 12)) ∂volume ≤
          ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (E x y)) ∂volume := by
        calc ∫⁻ y in Icc (-x) (-x + 1), ENNReal.ofReal (Real.exp ((t - 3) / 12)) ∂volume
            ≤ ∫⁻ y in Icc (-x) (-x + 1), ENNReal.ofReal (Real.exp (E x y)) ∂volume := by
              refine setLIntegral_mono' measurableSet_Icc fun y hy ↦ ?_
              apply ENNReal.ofReal_le_ofReal
              apply Real.exp_le_exp.mpr
              dsimp only [E]
              have hxy : 0 ≤ x + y ∧ x + y ≤ 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
              have hsq : (x + y) ^ 2 ≤ 1 := by nlinarith
              have h1 : (t - 3) / 12 ≤ ((t - 3) / 12) * (x + y) ^ 2 := by nlinarith
              have h2 : 0 ≤ -((t + 1) / 4) * (x - y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
              linarith
          _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (E x y)) ∂volume :=
              setLIntegral_le_lintegral _ _
      rw [setLIntegral_const, Real.volume_Icc] at hset
      simpa only [show (-x + 1) - (-x) = (1 : ℝ) by ring, ENNReal.ofReal_one, mul_one] using hset
    · -- `t ≥ 3`: `(t - 3)/12 ≥ 0` and `t + 1 > 0`; restrict to `y ∈ Icc x (x + 1)`.
      refine ⟨Real.exp (-((t + 1) / 4)), Real.exp_pos _, fun x ↦ ?_⟩
      have hset : ∫⁻ y in Icc x (x + 1), ENNReal.ofReal (Real.exp (-((t + 1) / 4))) ∂volume ≤
          ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (E x y)) ∂volume := by
        calc ∫⁻ y in Icc x (x + 1), ENNReal.ofReal (Real.exp (-((t + 1) / 4))) ∂volume
            ≤ ∫⁻ y in Icc x (x + 1), ENNReal.ofReal (Real.exp (E x y)) ∂volume := by
              refine setLIntegral_mono' measurableSet_Icc fun y hy ↦ ?_
              apply ENNReal.ofReal_le_ofReal
              apply Real.exp_le_exp.mpr
              dsimp only [E]
              have hxy : -1 ≤ x - y ∧ x - y ≤ 0 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
              have hsq : (x - y) ^ 2 ≤ 1 := by nlinarith
              have h1 : 0 ≤ ((t - 3) / 12) * (x + y) ^ 2 := by nlinarith [sq_nonneg (x + y)]
              have h2 : -((t + 1) / 4) ≤ -((t + 1) / 4) * (x - y) ^ 2 := by nlinarith
              linarith
          _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (E x y)) ∂volume :=
              setLIntegral_le_lintegral _ _
      rw [setLIntegral_const, Real.volume_Icc] at hset
      simpa only [show (x + 1) - x = (1 : ℝ) by ring, ENNReal.ofReal_one, mul_one] using hset
  obtain ⟨c, hc_pos, hc_le⟩ := hlower
  have htop : (⊤ : ℝ≥0∞) ≤
      ∫⁻ x : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (E x y)) ∂volume) ∂volume := by
    calc (⊤ : ℝ≥0∞) = ENNReal.ofReal c * volume (Set.univ : Set ℝ) := by
          rw [Real.volume_univ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
      _ = ∫⁻ _ : ℝ, ENNReal.ofReal c ∂volume := (lintegral_const _).symm
      _ ≤ ∫⁻ x : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (E x y)) ∂volume) ∂volume :=
          lintegral_mono hc_le
  have hpi_ne : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hpi)).ne'
  rw [hlint_eq] at hfin
  have htop' : (⊤ : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ x : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (E x y)) ∂volume) ∂volume := by
    calc (⊤ : ℝ≥0∞) = ENNReal.ofReal (2 * Real.pi)⁻¹ * ⊤ := (ENNReal.mul_top hpi_ne).symm
      _ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ x : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (E x y)) ∂volume) ∂volume := by gcongr
  exact not_lt_of_ge htop' hfin

/-- Counterexample refuting all four Gaussian Example 3 discrepancies (`main.tex` lines 437, 441,
445, 450) at `\rho = 1/2`:
1. Line 437 at `\lambda = 1`: the quadratic MGF equals `\sqrt{1 - \rho^2}`, not
   `\sqrt{1 - \rho^2} / \sqrt{1 - (1 - 2\lambda)^2 \rho^2}`.
2. Line 441 at `\lambda = 1`: `\psi_Q(1) = 0`, not `-(1/2)\log(1 - (1 - 2)\rho^2)`.
3. Line 445 at `\tau = 0`: `E_Q(0) < -(1/4)\log(1 - \rho^2)`.
4. Line 450 at `\lambda = 2`: `|2| < 1/\rho^2 = 4`, yet `2 ∉ integrableExpSet (llr P Q) P`. -/
theorem erratum_gaussian_cgf_and_chernoff_zero :
    let ρ : ℝ := 1 / 2
    let P := gaussianJointMeasure ρ
    let Q := gaussianNullMeasure
    ((∫ p : ℝ × ℝ,
        Real.exp (1 * (-(p.1 ^ 2 + p.2 ^ 2) * ρ ^ 2 + 2 * p.1 * p.2 * ρ) /
          (2 * (1 - ρ ^ 2))) ∂Q) = Real.sqrt (1 - ρ ^ 2) ∧
      (∫ p : ℝ × ℝ,
        Real.exp (1 * (-(p.1 ^ 2 + p.2 ^ 2) * ρ ^ 2 + 2 * p.1 * p.2 * ρ) /
          (2 * (1 - ρ ^ 2))) ∂Q) ≠
        Real.sqrt (1 - ρ ^ 2) / Real.sqrt (1 - (1 - 2 * 1) ^ 2 * ρ ^ 2)) ∧
    (cgf (llr P Q) Q 1 = 0 ∧
      cgf (llr P Q) Q 1 ≠
        -((1 - 1) / 2 : ℝ) * Real.log (1 - ρ ^ 2) -
          (1 / 2 : ℝ) * Real.log (1 - (1 - 2 * (1 : ℝ) ^ 2) * ρ ^ 2)) ∧
    (cramerRate (llr P Q) Q 0).toReal < -(1 / 4 : ℝ) * Real.log (1 - ρ ^ 2) ∧
    (|(2 : ℝ)| < 1 / ρ ^ 2 ∧ (2 : ℝ) ∉ integrableExpSet (llr P Q) P) := by
  dsimp only
  let ρ : ℝ := 1 / 2
  let P := gaussianJointMeasure ρ
  let Q := gaussianNullMeasure
  have hρ : |ρ| < 1 := by norm_num [ρ]
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_gaussianJointMeasure ρ
  have hPQ : P ≪ Q := gaussianJointMeasure_ac_null hρ
  have hQP : Q ≪ P := gaussianNullMeasure_ac_joint hρ
  -- Part 1: MGF at λ = 1 via `likelihoodKernel_gaussianJointMeasure_ae_eq`.
  have hpart1_eq :
      (∫ p : ℝ × ℝ,
        Real.exp (1 * (-(p.1 ^ 2 + p.2 ^ 2) * ρ ^ 2 + 2 * p.1 * p.2 * ρ) /
          (2 * (1 - ρ ^ 2))) ∂Q) = Real.sqrt (1 - ρ ^ 2) := by
    have hkern_int : ∫ p : ℝ × ℝ, likelihoodKernel stdGaussian1D P p ∂Q = 1 := by
      have h1 : ∫ p : ℝ × ℝ, (P.rnDeriv Q p).toReal * (1 : ℝ) ∂Q = ∫ _ : ℝ × ℝ, (1 : ℝ) ∂P :=
        MeasureTheory.integral_toReal_rnDeriv_mul hPQ (f := fun _ ↦ (1 : ℝ))
      simpa [likelihoodKernel_apply, gaussianNullMeasure_def] using h1
    have hae : (fun p : ℝ × ℝ ↦
        Real.exp (1 * (-(p.1 ^ 2 + p.2 ^ 2) * ρ ^ 2 + 2 * p.1 * p.2 * ρ) /
          (2 * (1 - ρ ^ 2)))) =ᵐ[Q]
        fun p ↦ Real.sqrt (1 - ρ ^ 2) * likelihoodKernel stdGaussian1D P p := by
      filter_upwards [likelihoodKernel_gaussianJointMeasure_ae_eq hρ] with p hp
      rw [hp, gaussianLikelihoodKernel_def, one_mul]
      have hs : Real.sqrt (1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num [ρ])).ne'
      field_simp [hs]
    rw [integral_congr_ae hae, integral_const_mul, hkern_int, mul_one]
  have hpart1_ne :
      (∫ p : ℝ × ℝ,
        Real.exp (1 * (-(p.1 ^ 2 + p.2 ^ 2) * ρ ^ 2 + 2 * p.1 * p.2 * ρ) /
          (2 * (1 - ρ ^ 2))) ∂Q) ≠
        Real.sqrt (1 - ρ ^ 2) / Real.sqrt (1 - (1 - 2 * 1) ^ 2 * ρ ^ 2) := by
    rw [hpart1_eq]
    have hs_pos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr (by norm_num [ρ])
    have hs_lt : Real.sqrt (1 - ρ ^ 2) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; norm_num [ρ]
    have hrhs_eq :
        Real.sqrt (1 - ρ ^ 2) / Real.sqrt (1 - (1 - 2 * 1) ^ 2 * ρ ^ 2) = 1 := by
      have hsub : 1 - (1 - 2 * 1) ^ 2 * ρ ^ 2 = 1 - ρ ^ 2 := by ring
      rw [hsub, div_self hs_pos.ne']
    rw [hrhs_eq]
    exact hs_lt.ne
  -- Part 2: CGF at λ = 1.
  have hpart2_eq : cgf (llr P Q) Q 1 = 0 := cgf_llr_Q_one_eq_zero P Q hPQ hQP
  have hpart2_ne :
      cgf (llr P Q) Q 1 ≠
        -((1 - 1) / 2 : ℝ) * Real.log (1 - ρ ^ 2) -
          (1 / 2 : ℝ) * Real.log (1 - (1 - 2 * (1 : ℝ) ^ 2) * ρ ^ 2) := by
    rw [hpart2_eq]
    intro heq
    have harg : 1 - (1 - 2 * (1 : ℝ) ^ 2) * ρ ^ 2 = 5 / 4 := by norm_num [ρ]
    rw [harg] at heq
    have hlog_pos : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
    have hzero : -((1 - 1) / 2 : ℝ) * Real.log (1 - ρ ^ 2) = 0 := by ring
    rw [hzero] at heq
    linarith
  -- Part 3: Strict upper bound `E_Q(0) < -(1/4) log(1 - ρ^2)`.
  have hpart3 : (cramerRate (llr P Q) Q 0).toReal < -(1 / 4 : ℝ) * Real.log (1 - ρ ^ 2) := by
    set L : ℝ := Real.log (4 / 3)
    have hL_pos : 0 < L := Real.log_pos (by norm_num)
    have hL_le : L ≤ 1 / 3 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
      linarith
    have hlog34 : Real.log (1 - ρ ^ 2) = -L := by
      have h : 1 - ρ ^ 2 = (4 / 3 : ℝ)⁻¹ := by norm_num [ρ]
      rw [h, Real.log_inv]
    have hle_cramer : cramerRate (llr P Q) Q 0 ≤ ENNReal.ofReal (L ^ 2 / 2) := by
      rw [cramerRate_def]
      refine sSup_le ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      have hlt2 : |1 - t| < 2 :=
        lt_of_not_ge fun hge ↦ not_mem_integrableExpSet_gaussianLLR_Q_half_of_two_le hge ht
      have htr : |1 - t| * |ρ| < 1 := by
        have : |ρ| = 1 / 2 := by norm_num [ρ]
        rw [this]; linarith
      rw [mul_zero, zero_sub, cgf_gaussianLLR_Q hρ htr, hlog34]
      apply ENNReal.ofReal_le_ofReal
      set u : ℝ := 1 - t
      have hu_pos : 0 < 1 - u ^ 2 * ρ ^ 2 := by
        have h1 : |u * ρ| < 1 := by rwa [abs_mul]
        nlinarith [abs_nonneg (u * ρ), sq_abs (u * ρ), h1]
      have hlog_u : Real.log (1 - u ^ 2 * ρ ^ 2) ≤ -(u ^ 2 * ρ ^ 2) := by
        have h := Real.log_le_sub_one_of_pos hu_pos
        linarith
      have hsq : 0 ≤ (u - 2 * L) ^ 2 := sq_nonneg _
      have hρsq : ρ ^ 2 = 1 / 4 := by norm_num [ρ]
      rw [hρsq] at hlog_u
      have hrew : -(-((t - 1) / 2) * -L - 1 / 2 * Real.log (1 - u ^ 2 * ρ ^ 2)) =
          (u / 2) * L + (1 / 2) * Real.log (1 - u ^ 2 * ρ ^ 2) := by
        dsimp only [u]; ring
      rw [hrew]
      rw [hρsq]
      nlinarith
    have htoReal : (cramerRate (llr P Q) Q 0).toReal ≤ L ^ 2 / 2 := by
      calc (cramerRate (llr P Q) Q 0).toReal
          ≤ (ENNReal.ofReal (L ^ 2 / 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_cramer
        _ = L ^ 2 / 2 := ENNReal.toReal_ofReal (by positivity)
    rw [hlog34]
    nlinarith
  -- Part 4: `|2| < 1 / ρ^2` yet `2 ∉ integrableExpSet (llr P Q) P`.
  have hpart4_notMem : (2 : ℝ) ∉ integrableExpSet (llr P Q) P := by
    rw [integrableExpSet_llr_P_iff P Q hPQ hQP]
    exact not_mem_integrableExpSet_gaussianLLR_Q_half_of_two_le (by norm_num)
  exact ⟨⟨hpart1_eq, hpart1_ne⟩, ⟨hpart2_eq, hpart2_ne⟩, hpart3, ⟨by norm_num [ρ], hpart4_notMem⟩⟩

end GaussianCGFErrata

/-! ### 6. Section 3, Example 4 (`main.tex` line 472): Bernoulli count test at fixed `d` -/

section BernoulliCountTestErrata

/-- Refutation of the count-test Cramér condition (`\eqref{eqn:Countcond}`) for Bernoulli
databases at any fixed `d : ℕ` (`main.tex` line 472): because `E_Q(\tau_c) \le \log 2` for every
admissible threshold `\tau_c`, the normalized rate `d * E_Q(\tau_c) / \log n_k` cannot diverge
to `+\infty` as `n_k \to \infty`. -/
theorem erratum_bernoulli_count_test_cramer_cap (d : ℕ)
    (p τ : ℕ → ℝ) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (hτ0 : ∀ k, 0 < τ k) (hτ1 : ∀ k, τ k < 1)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (τ_c : ℕ → ℝ)
    (hτc : ∀ k, τ_c k ∈
      Icc (-(InformationTheory.klDiv (bernoulliNull (p k) (τ k))
            (bernoulliJoint (p k) (τ k))).toReal)
          ((InformationTheory.klDiv (bernoulliJoint (p k) (τ k))
            (bernoulliNull (p k) (τ k))).toReal)) :
    ¬ Tendsto (fun k ↦
        (d : ℝ) * (cramerRate (llr (bernoulliJoint (p k) (τ k)) (bernoulliNull (p k) (τ k)))
          (bernoulliNull (p k) (τ k)) (τ_c k)).toReal / Real.log (n k : ℝ)) atTop atTop := by
  intro htend
  have hlog : Tendsto (fun k ↦ Real.log (n k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hbound_zero : Tendsto (fun k ↦ (d : ℝ) * Real.log 2 / Real.log (n k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hlt1 : ∀ᶠ k in atTop, (d : ℝ) * Real.log 2 / Real.log (n k : ℝ) < 1 :=
    hbound_zero.eventually (gt_mem_nhds zero_lt_one)
  have hge1 : ∀ᶠ k in atTop,
      (1 : ℝ) ≤ (d : ℝ) *
        (cramerRate (llr (bernoulliJoint (p k) (τ k)) (bernoulliNull (p k) (τ k)))
          (bernoulliNull (p k) (τ k)) (τ_c k)).toReal / Real.log (n k : ℝ) :=
    htend.eventually_ge_atTop 1
  have hlog_pos : ∀ᶠ k in atTop, 0 < Real.log (n k : ℝ) := hlog.eventually_gt_atTop 0
  obtain ⟨k, hlt1k, hge1k, hposk⟩ := (hlt1.and (hge1.and hlog_pos)).exists
  have hcap := cramerRate_bernoulli_Q_le_log_two (hp0 k) (hp1 k) (hτ0 k) (hτ1 k) (hτc k)
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hle :
      (d : ℝ) * (cramerRate (llr (bernoulliJoint (p k) (τ k)) (bernoulliNull (p k) (τ k)))
        (bernoulliNull (p k) (τ k)) (τ_c k)).toReal / Real.log (n k : ℝ) ≤
      (d : ℝ) * Real.log 2 / Real.log (n k : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcap hd_nn) hposk.le
  linarith

private lemma llr_bernoulli_eq_log_kernel (p τ : ℝ) (z : Bool × Bool) :
    llr (bernoulliJoint p τ) (bernoulliNull p τ) z =
      Real.log (likelihoodKernel (bernoulliMarginal p τ) (bernoulliJoint p τ) z) := by
  rw [llr_def, bernoulliNull_def, likelihoodKernel_apply]

private lemma measurePreserving_not_fairBernoulli {p τ : ℝ} (hfair : τ * p = 1 / 2) :
    MeasurePreserving Bool.not (bernoulliMarginal p τ) (bernoulliMarginal p τ) := by
  refine ⟨measurable_of_finite _, ?_⟩
  rw [bernoulliMarginal_def, Measure.map_add _ _ (measurable_of_finite _),
    Measure.map_smul _ (measurable_of_finite _).aemeasurable,
    Measure.map_smul _ (measurable_of_finite _).aemeasurable,
    Measure.map_dirac' (measurable_of_finite _), Measure.map_dirac' (measurable_of_finite _)]
  simp only [Bool.not_false, Bool.not_true, hfair]
  rw [add_comm]
  norm_num

/-- Counterexample refuting the fixed-`d` Bernoulli count-test strong-detection claim (`main.tex`
line 472): at `d = 1`, `n_k = k + 2`, and symmetric fair-marginal Bernoulli parameters satisfying
`\rho_k^2 = 1 - n_k^{-5}` (hence `n_k^{4/d} (1 - \rho_k^2) \to 0`), the count test has
`worstCaseRisk \ge 1/4` for EVERY threshold sequence `\tau_c` and every `k`. -/
theorem erratum_bernoulli_count_test_fixed_d_fails :
    let n : ℕ → ℕ := fun k ↦ k + 2
    let ρ : ℕ → ℝ := fun k ↦ Real.sqrt (1 - (n k : ℝ) ^ (-5 : ℝ))
    let τ : ℕ → ℝ := fun k ↦ (1 + ρ k) / 2
    let p : ℕ → ℝ := fun k ↦ 1 / (1 + ρ k)
    (∀ k, 0 < p k ∧ p k < 1 ∧ 0 < τ k ∧ τ k < 1 ∧ bernoulliCorr (p k) (τ k) = ρ k) ∧
      Tendsto (fun k ↦ (n k : ℝ) ^ (4 / (1 : ℝ)) * (1 - ρ k ^ 2)) atTop (𝓝 0) ∧
      (∀ (τ_c : ℕ → ℝ) (k : ℕ),
        (1 / 4 : ℝ) ≤ worstCaseRisk (n k) 1
          (bernoulliNull (p k) (τ k)) (bernoulliJoint (p k) (τ k))
          (countTest (n k) 1 (bernoulliNull (p k) (τ k)) (bernoulliJoint (p k) (τ k)) (τ_c k))) ∧
      (∀ τ_c : ℕ → ℝ,
        ¬ Tendsto (fun k ↦ worstCaseRisk (n k) 1
            (bernoulliNull (p k) (τ k)) (bernoulliJoint (p k) (τ k))
            (countTest (n k) 1 (bernoulliNull (p k) (τ k)) (bernoulliJoint (p k) (τ k))
              (τ_c k))) atTop (𝓝 0)) := by
  dsimp only
  let n : ℕ → ℕ := fun k ↦ k + 2
  let ρ : ℕ → ℝ := fun k ↦ Real.sqrt (1 - (n k : ℝ) ^ (-5 : ℝ))
  let τ : ℕ → ℝ := fun k ↦ (1 + ρ k) / 2
  let p : ℕ → ℝ := fun k ↦ 1 / (1 + ρ k)
  have hn_ge2 : ∀ k, (2 : ℝ) ≤ (n k : ℝ) := fun k ↦ by
    dsimp only [n]; norm_cast; omega
  have hpow5_eq : ∀ k, (n k : ℝ) ^ (-5 : ℝ) = ((n k : ℝ) ^ 5)⁻¹ := fun k ↦ by
    have hpos : (0 : ℝ) < (n k : ℝ) := by linarith [hn_ge2 k]
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast]
  have hpow5_pos : ∀ k, 0 < (n k : ℝ) ^ (-5 : ℝ) := fun k ↦ by
    rw [hpow5_eq k]
    have hpos : (0 : ℝ) < (n k : ℝ) := by linarith [hn_ge2 k]
    positivity
  have hpow5_lt1 : ∀ k, (n k : ℝ) ^ (-5 : ℝ) < 1 := fun k ↦ by
    rw [hpow5_eq k]
    have h2 : (2 : ℝ) ^ 5 ≤ (n k : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) (hn_ge2 k) 5
    have hgt1 : (1 : ℝ) < (n k : ℝ) ^ 5 := by norm_num at h2; linarith
    exact inv_lt_one_of_one_lt₀ hgt1
  have hρ_sq : ∀ k, ρ k ^ 2 = 1 - (n k : ℝ) ^ (-5 : ℝ) := fun k ↦
    Real.sq_sqrt (sub_pos.mpr (hpow5_lt1 k)).le
  have hρ0 : ∀ k, 0 < ρ k := fun k ↦ Real.sqrt_pos.mpr (sub_pos.mpr (hpow5_lt1 k))
  have hρ1 : ∀ k, ρ k < 1 := fun k ↦ by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (sub_pos.mpr (hpow5_lt1 k)).le (by linarith [hpow5_pos k])
  have hfair : ∀ k, τ k * p k = 1 / 2 := fun k ↦ by
    dsimp only [τ, p]
    have hne : 1 + ρ k ≠ 0 := by linarith [hρ0 k]
    field_simp [hne]
  have hparams : ∀ k,
      0 < p k ∧ p k < 1 ∧ 0 < τ k ∧ τ k < 1 ∧ bernoulliCorr (p k) (τ k) = ρ k := fun k ↦ by
    have h1p : 1 < 1 + ρ k := by linarith [hρ0 k]
    have hne : 1 + ρ k ≠ 0 := by linarith
    refine ⟨by dsimp only [p]; positivity, ?_, by dsimp only [τ]; linarith [hρ0 k],
      by dsimp only [τ]; linarith [hρ1 k], ?_⟩
    · dsimp only [p]; rw [one_div]; exact inv_lt_one_of_one_lt₀ h1p
    · rw [bernoulliCorr_def, hfair k]; dsimp only [τ, p]; field_simp [hne]; ring
  have htend_cond : Tendsto (fun k ↦ (n k : ℝ) ^ (4 / (1 : ℝ)) * (1 - ρ k ^ 2)) atTop (𝓝 0) := by
    have heq : ∀ k, (n k : ℝ) ^ (4 / (1 : ℝ)) * (1 - ρ k ^ 2) = ((n k : ℝ))⁻¹ := fun k ↦ by
      have hpos : (0 : ℝ) < (n k : ℝ) := by linarith [hn_ge2 k]
      rw [hρ_sq k, sub_sub_cancel, hpow5_eq k,
        show (4 / (1 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hpos.ne']
    simp_rw [heq]
    have hn_top : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop := by
      dsimp only [n]
      simp_rw [Nat.cast_add, Nat.cast_ofNat]
      exact tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp hn_top
  have hrisk_ge : ∀ (τ_c : ℕ → ℝ) (k : ℕ),
      (1 / 4 : ℝ) ≤ worstCaseRisk (n k) 1
        (bernoulliNull (p k) (τ k)) (bernoulliJoint (p k) (τ k))
        (countTest (n k) 1 (bernoulliNull (p k) (τ k)) (bernoulliJoint (p k) (τ k)) (τ_c k)) := by
    intro τ_c k
    obtain ⟨hp0, hp1, hτ0, hτ1, _⟩ := hparams k
    set P := bernoulliJoint (p k) (τ k)
    set Q := bernoulliNull (p k) (τ k)
    set μ := bernoulliMarginal (p k) (τ k)
    set m := n k
    set t := τ_c k
    let _ : IsProbabilityMeasure μ := isProbabilityMeasure_bernoulliMarginal hp0 hp1 hτ0 hτ1
    let _ : IsProbabilityMeasure Q := isProbabilityMeasure_bernoulliNull hp0 hp1 hτ0 hτ1
    let _ : IsProbabilityMeasure P := isProbabilityMeasure_bernoulliJoint hp0 hp1 hτ0 hτ1
    have htypeI_le :
        (nullDbMeasure m 1 Q).real {z | countTest m 1 Q P t z = 1} ≤
          worstCaseRisk m 1 Q P (countTest m 1 Q P t) := by
      rw [worstCaseRisk_def]
      have hsup_nn : 0 ≤ (Finset.univ : Finset (Equiv.Perm (Fin m))).sup' Finset.univ_nonempty
          fun σ ↦ (altDbMeasure m 1 P σ).real {z | countTest m 1 Q P t z = 0} :=
        le_trans (measureReal_nonneg)
          (Finset.le_sup'
            (fun σ ↦ (altDbMeasure m 1 P σ).real {z | countTest m 1 Q P t z = 0})
            (Finset.mem_univ (1 : Equiv.Perm (Fin m))))
      linarith
    obtain ⟨htt, hff, htf, hft⟩ := likelihoodKernel_bernoulli hp0 hp1 hτ0 hτ1
    have hkern_ff : likelihoodKernel μ P (false, false) = 1 / p k := by
      rw [hff, hfair k]
      have hne : 1 + ρ k ≠ 0 := by linarith [hρ0 k]
      dsimp only [τ, p]; field_simp [hne]; ring
    have hoff_eq : (1 - τ k) / (1 - τ k * p k) = 1 - ρ k := by
      rw [hfair k]; dsimp only [τ]; ring
    have hkern_le : ∀ a b : Bool, likelihoodKernel μ P (a, b) ≤ 1 / p k := fun a b ↦ by
      cases a <;> cases b
      · rw [hkern_ff]
      · rw [hft, hoff_eq]; dsimp only [p]; rw [one_div_div, div_one]; linarith [hρ0 k]
      · rw [htf, hoff_eq]; dsimp only [p]; rw [one_div_div, div_one]; linarith [hρ0 k]
      · rw [htt]
    have hkern_pos : ∀ a b : Bool, 0 < likelihoodKernel μ P (a, b) := fun a b ↦ by
      cases a <;> cases b
      · rw [hkern_ff]; positivity
      · rw [hft, hoff_eq]; linarith [hρ1 k]
      · rw [htf, hoff_eq]; linarith [hρ1 k]
      · rw [htt]; positivity
    have hllr_le : ∀ a b : Bool, llr P Q (a, b) ≤ Real.log (1 / p k) := fun a b ↦ by
      rw [llr_bernoulli_eq_log_kernel]
      exact Real.log_le_log (hkern_pos a b) (hkern_le a b)
    have hllr_tt : llr P Q (true, true) = Real.log (1 / p k) := by
      rw [llr_bernoulli_eq_log_kernel, htt]
    by_cases ht : t ≤ Real.log (1 / p k)
    · -- Case 1: `t ≤ log(1 / p_k)`: `(true, true)` exceeds `t`, so by fair-coin symmetry
      -- `P_{H_0}(#{i : X_i = true} ≥ m/2 ∧ #{j : Y_j = true} ≥ m/2) ≥ 1/4`.
      let ν : Measure (Fin m → Fin 1 → Bool) :=
        Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin 1 ↦ μ
      let A : Set (Fin m → Fin 1 → Bool) :=
        {x | (m : ℝ) / 2 ≤ ((Finset.univ.filter fun i : Fin m ↦ x i 0 = true).card : ℝ)}
      have hsub : A ×ˢ A ⊆ {z | countTest m 1 Q P t z = 1} := by
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        rw [Set.mem_ofPred_eq, countTest_eq_one_iff, countStat_def]
        have hrow_ge : ∀ i j : Fin m,
            (if x i 0 = true ∧ y j 0 = true then (1 : ℝ) else 0) ≤
              @ite _ (t ≤ rowPairAvgLLR 1 Q P (x i) (y j)) (Classical.propDecidable _) (1 : ℝ) 0 :=
          fun i j ↦ by
            classical
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; apply h2
              rw [rowPairAvgLLR_def]
              simp only [Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
                Finset.sum_singleton, h1.1, h1.2, hllr_tt]
              exact ht
            · exact zero_le_one
            · exact le_rfl
        have hstat_ge :
            ((Finset.univ.filter fun i : Fin m ↦ x i 0 = true).card : ℝ) *
              ((Finset.univ.filter fun j : Fin m ↦ y j 0 = true).card : ℝ) ≤
              ∑ i : Fin m, ∑ j : Fin m,
                @ite _ (t ≤ rowPairAvgLLR 1 Q P (x i) (y j))
                  (Classical.propDecidable _) (1 : ℝ) 0 := by
          have hprod :
              ((Finset.univ.filter fun i : Fin m ↦ x i 0 = true).card : ℝ) *
                ((Finset.univ.filter fun j : Fin m ↦ y j 0 = true).card : ℝ) =
              ∑ i : Fin m, ∑ j : Fin m, (if x i 0 = true ∧ y j 0 = true then (1 : ℝ) else 0) := by
            simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
              Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            cases hx0 : x i 0 <;> cases hy0 : y j 0 <;> simp
          rw [hprod]
          exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hrow_ge i j
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := hn_ge2 k
        have hacc : countAcceptProb 1 P Q t ≤ 1 := countAcceptProb_le_one 1 P Q t
        have hquad : (1 / 2 : ℝ) * (m : ℝ) * countAcceptProb 1 P Q t ≤
            ((m : ℝ) / 2) * ((m : ℝ) / 2) := by nlinarith
        have hprod_ge : ((m : ℝ) / 2) * ((m : ℝ) / 2) ≤
            ((Finset.univ.filter fun i : Fin m ↦ x i 0 = true).card : ℝ) *
              ((Finset.univ.filter fun j : Fin m ↦ y j 0 = true).card : ℝ) :=
          mul_le_mul hx hy (by positivity) (by positivity)
        exact hquad.trans (hprod_ge.trans hstat_ge)
      -- Negation symmetry on `ν` gives `1 / 2 ≤ ν.real A`.
      let negDb : (Fin m → Fin 1 → Bool) → (Fin m → Fin 1 → Bool) := fun x i l ↦ !(x i l)
      have hmp_neg : MeasurePreserving negDb ν ν := by
        have h1 : MeasurePreserving (fun r : Fin 1 → Bool ↦ fun l ↦ !(r l))
            (Measure.pi fun _ : Fin 1 ↦ μ) (Measure.pi fun _ : Fin 1 ↦ μ) :=
          MeasureTheory.measurePreserving_pi _ _ fun _ ↦
            measurePreserving_not_fairBernoulli (hfair k)
        exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦ h1
      have huniv : A ∪ negDb ⁻¹' A = Set.univ := by
        ext x
        simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true, A, Set.mem_ofPred_eq,
          negDb]
        have hpart :
            (Finset.univ.filter fun i : Fin m ↦ x i 0 = true).card +
              (Finset.univ.filter fun i : Fin m ↦ (!x i 0) = true).card = m := by
          have hdisj : Disjoint (Finset.univ.filter fun i : Fin m ↦ x i 0 = true)
              (Finset.univ.filter fun i : Fin m ↦ (!x i 0) = true) := by
            rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [h1] at h2
          have hun : (Finset.univ.filter fun i : Fin m ↦ x i 0 = true) ∪
              (Finset.univ.filter fun i : Fin m ↦ (!x i 0) = true) = Finset.univ := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true]
            cases x i 0 <;> simp
          rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
        have hpartR :
            ((Finset.univ.filter fun i : Fin m ↦ x i 0 = true).card : ℝ) +
              ((Finset.univ.filter fun i : Fin m ↦ (!x i 0) = true).card : ℝ) = (m : ℝ) := by
          exact_mod_cast hpart
        by_contra h
        push Not at h
        linarith
      have hνA : (1 / 2 : ℝ) ≤ ν.real A := by
        have hpre_eq : ν.real (negDb ⁻¹' A) = ν.real A := by
          rw [measureReal_def, measureReal_def,
            hmp_neg.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
        have hle : (1 : ℝ) ≤ ν.real A + ν.real (negDb ⁻¹' A) := by
          calc (1 : ℝ) = ν.real Set.univ := (probReal_univ (μ := ν)).symm
            _ = ν.real (A ∪ negDb ⁻¹' A) := by rw [huniv]
            _ ≤ ν.real A + ν.real (negDb ⁻¹' A) := measureReal_union_le A (negDb ⁻¹' A)
        linarith
      have hprod_meas : (nullDbMeasure m 1 Q).real (A ×ˢ A) = ν.real A * ν.real A := by
        rw [show Q = μ.prod μ from bernoulliNull_def (p k) (τ k),
          nullDbMeasure_prod_eq, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
        rfl
      calc (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
        _ ≤ ν.real A * ν.real A := mul_le_mul hνA hνA (by norm_num) (by linarith)
        _ = (nullDbMeasure m 1 Q).real (A ×ˢ A) := hprod_meas.symm
        _ ≤ (nullDbMeasure m 1 Q).real {z | countTest m 1 Q P t z = 1} := measureReal_mono hsub
        _ ≤ worstCaseRisk m 1 Q P (countTest m 1 Q P t) := htypeI_le
    · -- Case 2: `log(1 / p_k) < t`: no single pair reaches `t`, so `countAcceptProb = 0`,
      -- `countTest ≡ 1`, and Type-I error equals `1 ≥ 1/4`.
      have hlt : Real.log (1 / p k) < t := not_le.mp ht
      have hacc0 : countAcceptProb 1 P Q t = 0 := by
        rw [countAcceptProb_def]
        have hempty : {w : Fin 1 → Bool × Bool |
            t ≤ ((1 : ℕ) : ℝ)⁻¹ * ∑ l : Fin 1, llr P Q (w l)} = ∅ := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
            Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton]
          exact lt_of_le_of_lt (hllr_le (w 0).1 (w 0).2) hlt
        rw [hempty, measureReal_empty]
      have hall1 : {z : DbPair Bool Bool m 1 | countTest m 1 Q P t z = 1} = Set.univ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, countTest_eq_one_iff, hacc0,
          mul_zero, countStat_def]
        refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
        classical
        split_ifs <;> norm_num
      have htypeI_one : (nullDbMeasure m 1 Q).real {z | countTest m 1 Q P t z = 1} = 1 := by
        rw [hall1, probReal_univ]
      linarith
  refine ⟨hparams, htend_cond, hrisk_ge, fun τ_c htend ↦ ?_⟩
  have hle : (1 / 4 : ℝ) ≤ 0 :=
    ge_of_tendsto' htend (fun k ↦ hrisk_ge τ_c k)
  norm_num at hle

end BernoulliCountTestErrata

end Papers.arxiv_2311_05874
