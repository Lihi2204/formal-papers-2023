module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyan Wang, Wanchun Liu, Xiangyun Zhou,
   "Splitting Receiver with Multiple Antennas", arXiv:2303.04321 (v1),
   https://arxiv.org/abs/2303.04321. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04321.SplittingOptimization

/-!
# Proportional Combining & Combining Gain Optimization
(`arXiv:2303.04321v1`, Section IV & Appendix B)

Proportional-weight reduction (`Remark 2`, `\eqref{equ:optcoe}`), combining-weight gain function
`g(\beta_1, \dots, \beta_K)` (`\eqref{equ:gbeta}`), Cauchy–Schwarz maximization over combining
weights (`\eqref{equ:MIendsi30}`–`\eqref{equ:MIendsi33}`), and evaluation of
`\mathcal{I}_{\max}` at the optimal design (`Proposition 2(i)`, `\eqref{equ:MIoptimsp1}`).

## Main declarations

- `Papers.arxiv_2303_04321.gCombiningGain`, `Papers.arxiv_2303_04321.maxApproxMI`:
  Combining-weight gain `g(\beta_1,\dots,\beta_K)` (`\eqref{equ:gbeta}`) and maximum high-SNR MI
  `\mathcal{I}_{\max}` (`\eqref{equ:MIoptimsp1}`).
- `Papers.arxiv_2303_04321.approxMI_neg_beta`,
  `Papers.arxiv_2303_04321.approxMI_uniform_rho_proportional`,
  `Papers.arxiv_2303_04321.optSplittingRatio_eq_upsilon`,
  `Papers.arxiv_2303_04321.remark2_proportional_combining_mi`,
  `Papers.arxiv_2303_04321.remark2_proportional_combining_opt`,
  `Papers.arxiv_2303_04321.remark2_proportional_combining_opt_iff`,
  `Papers.arxiv_2303_04321.remark2_proportional_combining_tendsto_of_le`:
  Sign invariance (`\beta \mapsto -\beta`), simplified MI, heterogeneous-splitting optimality,
  uniqueness, and boundary attainment under proportional combining weights
  (`\eqref{equ:MIendsi38}`, `Remark 2`, `\eqref{equ:optcoe}`).
- `Papers.arxiv_2303_04321.proposition2_eval_opt`,
  `Papers.arxiv_2303_04321.gCombiningGain_le`,
  `Papers.arxiv_2303_04321.gCombiningGain_eq_iff`:
  Evaluation of `\mathcal{I}_{\max}` at `\rho_k = \Upsilon`,
  `\alpha_k = c_\alpha |\tilde{h}_k|^2`, `\beta_k = c_\beta |\tilde{h}_k|^2` and exact
  global maximization of `g(\beta_1, \dots, \beta_K)` for positive `\sum_{k=1}^K \beta_k`.

## Source correspondence

- **Section IV (`journal_wanchun.tex:308–364`)**: Maximum MI `\label{equ:MIoptimsp1}` (17),
  optimal splitting ratio `\label{equ:oprhosp1-2}` (18), and `Remark 2` (`\label{equ:optcoe}`, 21).
- **Appendix B (`journal_wanchun.tex:749–845`)**: Proportional combining reduction
  `\label{equ:MIendsi38}` (B.13), combining objective `\label{equ:gbeta}` (B.14), and first-order
  optimality `\label{equ:MIendsi30}`–`\label{equ:MIendsi33}` (B.21–B.23).
-/

public section

open Filter MeasureTheory Real
open scoped Topology

namespace Papers.arxiv_2303_04321

/-- Combining-weight objective `g(\beta_1, \dots, \beta_K)` (`\eqref{equ:gbeta}`):
`g(\beta_1, \dots, \beta_K) = -\log_2(\sum_{k=1}^K \frac{\beta_k^2}{|\tilde{h}_k|^2})
+ 2\log_2(\sum_{k=1}^K \beta_k)`. -/
noncomputable def gCombiningGain {K : ℕ} (hAbs β : Fin K → ℝ) : ℝ :=
  -Real.logb 2 (∑ k : Fin K, β k ^ 2 / hAbs k ^ 2) + 2 * Real.logb 2 (∑ k : Fin K, β k)

theorem gCombiningGain_def {K : ℕ} (hAbs β : Fin K → ℝ) :
    gCombiningGain hAbs β =
      -Real.logb 2 (∑ k : Fin K, β k ^ 2 / hAbs k ^ 2) + 2 * Real.logb 2 (∑ k : Fin K, β k) := by
  unfold gCombiningGain; rfl

/-- Maximum achievable high-SNR mutual information `\mathcal{I}_{\max}` (`Proposition 2(i)`,
`\eqref{equ:MIoptimsp1}`, eq. (17)):
`\log_2(\sum_{k=1}^K P|\tilde{h}_k|^2) - \frac{1}{2}\log_2(s(\rho^*))`. -/
noncomputable def maxApproxMI {K : ℕ} (P σ_A σ_cov σ_rec : ℝ) (hAbs : Fin K → ℝ) : ℝ :=
  Real.logb 2 (∑ k : Fin K, P * hAbs k ^ 2) -
    (1 / 2 : ℝ) * Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec))

theorem maxApproxMI_def {K : ℕ} (P σ_A σ_cov σ_rec : ℝ) (hAbs : Fin K → ℝ) :
    maxApproxMI P σ_A σ_cov σ_rec hAbs =
      Real.logb 2 (∑ k : Fin K, P * hAbs k ^ 2) -
        (1 / 2 : ℝ) *
          Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec)) := by
  unfold maxApproxMI; rfl

private lemma logb_two_sq {x : ℝ} (hx : 0 < x) : Real.logb 2 (x ^ 2) = 2 * Real.logb 2 x := by
  rw [sq, Real.logb_mul hx.ne' hx.ne']
  ring

/-- Sign invariance of `approxMI` under simultaneous negation `\beta_k \mapsto -\beta_k`,
which leaves `\beta_k^2`, `A^2`, and `B'_k A` unchanged. -/
theorem approxMI_neg_beta {K : ℕ} (P σ_A σ_cov σ_rec : ℝ) (hAbs ρ α β : Fin K → ℝ) :
    approxMI P σ_A σ_cov σ_rec hAbs ρ α (fun k ↦ -β k) =
      approxMI P σ_A σ_cov σ_rec hAbs ρ α β := by
  have hed : edNoiseWeightSum P hAbs ρ (fun k ↦ -β k) = edNoiseWeightSum P hAbs ρ β := by
    simp only [edNoiseWeightSum_def, neg_sq]
  have hsum : sumBeta (fun k ↦ -β k) = -sumBeta β := by
    simp only [sumBeta_def, Finset.sum_neg_distrib]
  have hgam :
      gammaParam P σ_cov σ_rec hAbs ρ α (fun k ↦ -β k) =
        gammaParam P σ_cov σ_rec hAbs ρ α β := by
    simp only [gammaParam_def, hed]
  have hA :
      paramA P σ_cov σ_rec hAbs ρ α (fun k ↦ -β k) = -paramA P σ_cov σ_rec hAbs ρ α β := by
    simp only [paramA_def, hgam, hsum, mul_neg]
  have hB' :
      ∀ k, paramB' P σ_cov σ_rec hAbs ρ α (fun k ↦ -β k) k =
        -paramB' P σ_cov σ_rec hAbs ρ α β k := by
    intro k
    simp only [paramB'_def, hgam, mul_neg, neg_div]
  rw [approxMI_def, approxMI_def]
  simp only [hA, hB', neg_sq, neg_mul_neg]

/-- Simplified high-SNR MI formula (`\eqref{equ:MIendsi38}`) for uniform splitting ratio
`\rho \in (0, 1)` and proportional combining weights `\alpha_k = \delta \beta_k`
(`\delta \ne 0`, `\sum_{k=1}^K \beta_k > 0`). -/
theorem approxMI_uniform_rho_proportional {K : ℕ} {P σ_A σ_cov σ_rec ρ δ : ℝ}
    {hAbs β : Fin K → ℝ} (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hh : ∀ k, 0 < hAbs k) (hδ : δ ≠ 0) (hB : 0 < sumBeta β)
    (hW : 0 < ∑ k : Fin K, β k ^ 2 / hAbs k ^ 2) :
    approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun k ↦ δ * β k) β =
      Real.logb 2 P - (1 / 2 : ℝ) * Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec ρ) +
        gCombiningGain hAbs β := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  set W : ℝ := ∑ k : Fin K, β k ^ 2 / hAbs k ^ 2
  have hW_pos : 0 < W := hW
  have hA' : sumAlpha (fun k ↦ δ * β k) = δ * sumBeta β := by
    rw [sumAlpha_def, sumBeta_def, ← Finset.mul_sum]
  have hA'_ne : sumAlpha (fun k ↦ δ * β k) ≠ 0 := by
    rw [hA']
    exact mul_ne_zero hδ hB.ne'
  have hcd :
      cdNoiseWeightSum P hAbs (fun _ ↦ ρ) (fun k ↦ δ * β k) = δ ^ 2 / (ρ * P) * W := by
    rw [cdNoiseWeightSum_def]
    calc
      ∑ k : Fin K, (δ * β k) ^ 2 / (ρ * P * hAbs k ^ 2)
        = ∑ k : Fin K, (δ ^ 2 / (ρ * P)) * (β k ^ 2 / hAbs k ^ 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = δ ^ 2 / (ρ * P) * W := by rw [← Finset.mul_sum]
  have hed :
      edNoiseWeightSum P hAbs (fun _ ↦ ρ) β = 1 / ((1 - ρ) * P) * W := by
    rw [edNoiseWeightSum_def]
    calc
      ∑ k : Fin K, β k ^ 2 / ((1 - ρ) * P * hAbs k ^ 2)
        = ∑ k : Fin K, (1 / ((1 - ρ) * P)) * (β k ^ 2 / hAbs k ^ 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← div_div]
          ring
      _ = 1 / ((1 - ρ) * P) * W := by rw [← Finset.mul_sum]
  have hsumB : ∑ k : Fin K, paramB P hAbs (fun k ↦ δ * β k) k ^ 2 = W / (P * sumBeta β ^ 2) := by
    simp only [paramB_def]
    calc
      ∑ k : Fin K, (δ * β k / (sumAlpha (fun k ↦ δ * β k) * Real.sqrt P * hAbs k)) ^ 2
        = ∑ k : Fin K, (1 / (P * sumBeta β ^ 2)) * (β k ^ 2 / hAbs k ^ 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hA']
          have hsqP : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP.le
          calc
            (δ * β k / (δ * sumBeta β * Real.sqrt P * hAbs k)) ^ 2
              = (δ ^ 2 * β k ^ 2) / (δ ^ 2 * sumBeta β ^ 2 * Real.sqrt P ^ 2 * hAbs k ^ 2) := by
                ring
            _ = (δ ^ 2 * β k ^ 2) / (δ ^ 2 * sumBeta β ^ 2 * P * hAbs k ^ 2) := by rw [hsqP]
            _ = 1 / (P * sumBeta β ^ 2) * (β k ^ 2 / hAbs k ^ 2) := by
                have hsqδ : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ
                have hsqB : sumBeta β ^ 2 ≠ 0 := pow_ne_zero 2 hB.ne'
                field_simp [hsqδ, hsqB, hP.ne', (hh k).ne']
      _ = W / (P * sumBeta β ^ 2) := by
        rw [← Finset.mul_sum]
        ring
  have hC2 : paramC P hAbs (fun _ ↦ ρ) (fun k ↦ δ * β k) ^ 2 = W / (ρ * P * sumBeta β ^ 2) := by
    rw [paramC_def, hcd, hA', div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hδ, hB.ne', hρ0.ne', hP.ne']
  have hA_sq :
      paramA P σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun k ↦ δ * β k) β ^ 2 =
        σ_cov ^ 2 * (1 - ρ) / (2 * σ_rec ^ 2 * ρ) := by
    rw [paramA_def, gammaParam_def, hcd, hed, hA']
    have hsq1 : Real.sqrt (δ ^ 2 / (ρ * P) * W) ^ 2 = δ ^ 2 / (ρ * P) * W :=
      Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt (1 / ((1 - ρ) * P) * W) ^ 2 = 1 / ((1 - ρ) * P) * W :=
      Real.sq_sqrt (by positivity)
    have hsq_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne1 : Real.sqrt (1 / ((1 - ρ) * P) * W) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    calc
      (Real.sqrt (δ ^ 2 / (ρ * P) * W) * σ_cov /
          (Real.sqrt 2 * Real.sqrt (1 / ((1 - ρ) * P) * W) * (δ * sumBeta β) * σ_rec) *
          sumBeta β) ^ 2
        = Real.sqrt (δ ^ 2 / (ρ * P) * W) ^ 2 * σ_cov ^ 2 * sumBeta β ^ 2 /
            (Real.sqrt 2 ^ 2 * Real.sqrt (1 / ((1 - ρ) * P) * W) ^ 2 * δ ^ 2 *
              sumBeta β ^ 2 * σ_rec ^ 2) := by ring
      _ = (δ ^ 2 / (ρ * P) * W) * σ_cov ^ 2 * sumBeta β ^ 2 /
            (2 * (1 / ((1 - ρ) * P) * W) * δ ^ 2 * sumBeta β ^ 2 * σ_rec ^ 2) := by
          rw [hsq1, hsq2, hsq_two]
      _ = σ_cov ^ 2 * (1 - ρ) / (2 * σ_rec ^ 2 * ρ) := by
          field_simp [hδ, hB.ne', hρ0.ne', h1ρ.ne', hP.ne', hW_pos.ne', hrec.ne']
  set A := paramA P σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun k ↦ δ * β k) β
  have hB'_rel : ∀ k, paramB' P σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun k ↦ δ * β k) β k =
      A * paramB P hAbs (fun k ↦ δ * β k) k := by
    intro k
    dsimp only [A]
    rw [paramB'_def, paramB_def, paramA_def, hA']
    field_simp [hδ, hB.ne']
  have hsumIM :
      ∑ k : Fin K,
          (paramB P hAbs (fun k ↦ δ * β k) k / Real.sqrt (1 + A ^ 2) +
            paramB' P σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun k ↦ δ * β k) β k * A /
              Real.sqrt (1 + A ^ 2)) ^ 2 =
        (1 + A ^ 2) * (W / (P * sumBeta β ^ 2)) := by
    have h1A : 0 < 1 + A ^ 2 := by positivity
    have hsqA : Real.sqrt (1 + A ^ 2) ^ 2 = 1 + A ^ 2 := Real.sq_sqrt h1A.le
    calc
      ∑ k : Fin K,
          (paramB P hAbs (fun k ↦ δ * β k) k / Real.sqrt (1 + A ^ 2) +
            paramB' P σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun k ↦ δ * β k) β k * A /
              Real.sqrt (1 + A ^ 2)) ^ 2
        = ∑ k : Fin K, (1 + A ^ 2) * paramB P hAbs (fun k ↦ δ * β k) k ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hB'_rel k]
          have :
              (paramB P hAbs (fun k ↦ δ * β k) k / Real.sqrt (1 + A ^ 2) +
                  A * paramB P hAbs (fun k ↦ δ * β k) k * A / Real.sqrt (1 + A ^ 2)) ^ 2 =
                (1 + A ^ 2) ^ 2 * paramB P hAbs (fun k ↦ δ * β k) k ^ 2 /
                  Real.sqrt (1 + A ^ 2) ^ 2 := by ring
          rw [this, hsqA]
          field_simp [h1A.ne']
      _ = (1 + A ^ 2) * (W / (P * sumBeta β ^ 2)) := by
        rw [← Finset.mul_sum, hsumB]
  have hVQ :
      (∑ k : Fin K, paramB P hAbs (fun k ↦ δ * β k) k ^ 2) * σ_A ^ 2 +
          paramC P hAbs (fun _ ↦ ρ) (fun k ↦ δ * β k) ^ 2 * σ_cov ^ 2 =
        (W / (P * sumBeta β ^ 2)) * (σ_A ^ 2 + σ_cov ^ 2 / ρ) := by
    rw [hsumB, hC2]
    ring
  have hVIM :
      (∑ k : Fin K,
          (paramB P hAbs (fun k ↦ δ * β k) k / Real.sqrt (1 + A ^ 2) +
            paramB' P σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun k ↦ δ * β k) β k * A /
              Real.sqrt (1 + A ^ 2)) ^ 2) *
          σ_A ^ 2 + paramC P hAbs (fun _ ↦ ρ) (fun k ↦ δ * β k) ^ 2 * σ_cov ^ 2 =
        (1 + A ^ 2) * (W / (P * sumBeta β ^ 2)) *
          (σ_A ^ 2 + (σ_cov ^ 2 / ρ) / (1 + A ^ 2)) := by
    rw [hsumIM, hC2]
    have h1A : 1 + A ^ 2 ≠ 0 := by positivity
    field_simp [h1A, hρ0.ne', hP.ne', hB.ne']
  have hS_rel :
      (σ_A ^ 2 + σ_cov ^ 2 / ρ) * (σ_A ^ 2 + (σ_cov ^ 2 / ρ) / (1 + A ^ 2)) =
        noiseFactorS σ_A σ_cov σ_rec ρ := by
    have hA2_val : A ^ 2 = σ_cov ^ 2 * (1 - ρ) / (2 * σ_rec ^ 2 * ρ) := hA_sq
    rw [noiseFactorS_def σ_A σ_cov σ_rec ρ hρ1.ne, hA2_val]
    have h1 : 1 + σ_cov ^ 2 * (1 - ρ) / (2 * σ_rec ^ 2 * ρ) ≠ 0 := by positivity
    have h2 : σ_cov ^ 2 / ρ + 2 * (σ_rec ^ 2 / (1 - ρ)) ≠ 0 := by positivity
    field_simp [h1, h2, hρ0.ne', h1ρ.ne', hrec.ne']
    ring
  rw [approxMI_def]
  change
    (1 / 2 : ℝ) * Real.logb 2 (A ^ 2 + 1) -
      (1 / 2 : ℝ) *
        Real.logb 2
          ((∑ k : Fin K, paramB P hAbs (fun k ↦ δ * β k) k ^ 2) * σ_A ^ 2 +
            paramC P hAbs (fun _ ↦ ρ) (fun k ↦ δ * β k) ^ 2 * σ_cov ^ 2) -
      (1 / 2 : ℝ) *
        Real.logb 2
          ((∑ k : Fin K,
              (paramB P hAbs (fun k ↦ δ * β k) k / Real.sqrt (1 + A ^ 2) +
                paramB' P σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun k ↦ δ * β k) β k * A /
                  Real.sqrt (1 + A ^ 2)) ^ 2) *
              σ_A ^ 2 + paramC P hAbs (fun _ ↦ ρ) (fun k ↦ δ * β k) ^ 2 * σ_cov ^ 2) =
      Real.logb 2 P - (1 / 2 : ℝ) * Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec ρ) +
        gCombiningGain hAbs β
  rw [hVQ, hVIM]
  have h1A : 0 < 1 + A ^ 2 := by positivity
  have hWP : 0 < W / (P * sumBeta β ^ 2) := by positivity
  have ht1 : 0 < σ_A ^ 2 + σ_cov ^ 2 / ρ := by positivity
  have ht2 : 0 < σ_A ^ 2 + (σ_cov ^ 2 / ρ) / (1 + A ^ 2) := by positivity
  rw [Real.logb_mul hWP.ne' ht1.ne',
    Real.logb_mul (mul_pos h1A hWP).ne' ht2.ne',
    Real.logb_mul h1A.ne' hWP.ne']
  have hA_comm : A ^ 2 + 1 = 1 + A ^ 2 := add_comm _ _
  rw [hA_comm]
  have h_combine_logs :
      (1 / 2 : ℝ) * Real.logb 2 (1 + A ^ 2) -
        (1 / 2 : ℝ) *
          (Real.logb 2 (W / (P * sumBeta β ^ 2)) + Real.logb 2 (σ_A ^ 2 + σ_cov ^ 2 / ρ)) -
        (1 / 2 : ℝ) *
          (Real.logb 2 (1 + A ^ 2) + Real.logb 2 (W / (P * sumBeta β ^ 2)) +
            Real.logb 2 (σ_A ^ 2 + (σ_cov ^ 2 / ρ) / (1 + A ^ 2))) =
      -Real.logb 2 (W / (P * sumBeta β ^ 2)) -
        (1 / 2 : ℝ) *
          (Real.logb 2 (σ_A ^ 2 + σ_cov ^ 2 / ρ) +
            Real.logb 2 (σ_A ^ 2 + (σ_cov ^ 2 / ρ) / (1 + A ^ 2))) := by ring
  rw [h_combine_logs, ← Real.logb_mul ht1.ne' ht2.ne', hS_rel]
  rw [Real.logb_div hW_pos.ne' (mul_pos hP (sq_pos_of_pos hB)).ne',
    Real.logb_mul hP.ne' (sq_pos_of_pos hB).ne',
    logb_two_sq hB]
  unfold gCombiningGain
  rw [sumBeta_def]
  dsimp only [W]
  ring

/-- In the splitting regime `\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2`,
`\rho^* = \Upsilon`. -/
theorem optSplittingRatio_eq_upsilon {σ_A σ_cov σ_rec : ℝ}
    (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) :
    optSplittingRatio σ_A σ_cov σ_rec = upsilonRoot σ_A σ_cov σ_rec := by
  rw [optSplittingRatio_def]
  exact ite_eq_left hcond

/-- **Remark 2 (`Section IV`, `\eqref{equ:optcoe}`, `journal_wanchun.tex:355–363`)**:
under any proportional combining scheme `\alpha_k = c_\alpha w_k`, `\beta_k = c_\beta w_k`
(`c_\alpha, c_\beta \ne 0`, `\sum_{k=1}^K \beta_k > 0`, so
`\alpha_1/\beta_1 = \dots = \alpha_K/\beta_K`), the optimal identical splitting ratio is
`\rho^* = \Upsilon` when `\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2`, and the achieved
high-SNR MI is `\log_2 P - \frac{1}{2}\log_2(s(\rho^*)) + g(\beta_1,\dots,\beta_K)`. -/
theorem remark2_proportional_combining_mi {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ}
    {hAbs w : Fin K → ℝ} (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) (hh : ∀ k, 0 < hAbs k) (hcα : c_α ≠ 0) (hcβ : c_β ≠ 0)
    (hB : 0 < sumBeta (fun k ↦ c_β * w k))
    (hW : 0 < ∑ k : Fin K, (c_β * w k) ^ 2 / hAbs k ^ 2) :
    approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ optSplittingRatio σ_A σ_cov σ_rec)
        (fun k ↦ c_α * w k) (fun k ↦ c_β * w k) =
      Real.logb 2 P -
        (1 / 2 : ℝ) *
          Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec)) +
        gCombiningGain hAbs (fun k ↦ c_β * w k) := by
  have hρ_eq : optSplittingRatio σ_A σ_cov σ_rec = upsilonRoot σ_A σ_cov σ_rec :=
    optSplittingRatio_eq_upsilon hcond
  obtain ⟨⟨hu0, hu1⟩, _⟩ := upsilonRoot_mem_Ioo_and_phiRoot_gt_one hA hcov hrec hcond
  have hρ0 : 0 < optSplittingRatio σ_A σ_cov σ_rec := by rw [hρ_eq]; exact hu0
  have hρ1 : optSplittingRatio σ_A σ_cov σ_rec < 1 := by rw [hρ_eq]; exact hu1
  have hα_rel : (fun k ↦ c_α * w k) = (fun k ↦ (c_α / c_β) * (c_β * w k)) := by
    ext k
    field_simp [hcβ]
  rw [hα_rel]
  exact approxMI_uniform_rho_proportional hP hA hcov hrec hρ0 hρ1 hh (div_ne_zero hcα hcβ) hB hW

private lemma proposition2_eval_opt_pos {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ}
    {hAbs : Fin K → ℝ} (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) (hh : ∀ k, 0 < hAbs k)
    (hH : 0 < ∑ k : Fin K, hAbs k ^ 2) (hcα : c_α ≠ 0) (hcβ : 0 < c_β) :
    approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ optSplittingRatio σ_A σ_cov σ_rec)
        (fun k ↦ c_α * hAbs k ^ 2) (fun k ↦ c_β * hAbs k ^ 2) =
      maxApproxMI P σ_A σ_cov σ_rec hAbs := by
  have hB : 0 < sumBeta (fun k ↦ c_β * hAbs k ^ 2) := by
    rw [sumBeta_def, ← Finset.mul_sum]
    exact mul_pos hcβ hH
  have hnum :
      ∑ k : Fin K, (c_β * hAbs k ^ 2) ^ 2 / hAbs k ^ 2 = c_β ^ 2 * ∑ k : Fin K, hAbs k ^ 2 := by
    calc
      ∑ k : Fin K, (c_β * hAbs k ^ 2) ^ 2 / hAbs k ^ 2
        = ∑ k : Fin K, c_β ^ 2 * hAbs k ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          field_simp [(hh k).ne']
      _ = c_β ^ 2 * ∑ k : Fin K, hAbs k ^ 2 := by rw [← Finset.mul_sum]
  have hW : 0 < ∑ k : Fin K, (c_β * hAbs k ^ 2) ^ 2 / hAbs k ^ 2 := by rw [hnum]; positivity
  rw [remark2_proportional_combining_mi hP hA hcov hrec hcond hh hcα hcβ.ne' hB hW]
  have hg : gCombiningGain hAbs (fun k ↦ c_β * hAbs k ^ 2) =
      Real.logb 2 (∑ k : Fin K, hAbs k ^ 2) := by
    unfold gCombiningGain
    have hsum : ∑ k : Fin K, c_β * hAbs k ^ 2 = c_β * ∑ k : Fin K, hAbs k ^ 2 := by
      rw [← Finset.mul_sum]
    rw [hnum, hsum, Real.logb_mul (sq_pos_of_pos hcβ).ne' hH.ne',
      Real.logb_mul hcβ.ne' hH.ne', logb_two_sq hcβ]
    ring
  rw [hg]
  have hPH : ∑ k : Fin K, P * hAbs k ^ 2 = P * ∑ k : Fin K, hAbs k ^ 2 := by
    rw [← Finset.mul_sum]
  unfold maxApproxMI
  rw [hPH, Real.logb_mul hP.ne' hH.ne']
  ring

/-- **Proposition 2 (Evaluation at Optimal Parameters, (17)–(20))**:
when `\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2` and
`\alpha_k^* = c_\alpha |\tilde{h}_k|^2`, `\beta_k^* = c_\beta |\tilde{h}_k|^2` (`c_\alpha,
c_\beta \ne 0`), `\rho_k^* = \rho^* = \Upsilon`, the approximated MI equals `\mathcal{I}_{\max}`
in `\eqref{equ:MIoptimsp1}`. -/
theorem proposition2_eval_opt {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ} {hAbs : Fin K → ℝ}
    (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) (hh : ∀ k, 0 < hAbs k)
    (hH : 0 < ∑ k : Fin K, hAbs k ^ 2) (hcα : c_α ≠ 0) (hcβ : c_β ≠ 0) :
    approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ optSplittingRatio σ_A σ_cov σ_rec)
        (fun k ↦ c_α * hAbs k ^ 2) (fun k ↦ c_β * hAbs k ^ 2) =
      maxApproxMI P σ_A σ_cov σ_rec hAbs := by
  rcases lt_or_gt_of_ne hcβ with hcβ_neg | hcβ_pos
  · have hneg : (fun k ↦ c_β * hAbs k ^ 2) = fun k ↦ -((-c_β) * hAbs k ^ 2) := by
      ext k
      ring
    rw [hneg, approxMI_neg_beta]
    exact proposition2_eval_opt_pos hP hA hcov hrec hcond hh hH hcα (neg_pos.mpr hcβ_neg)
  · exact proposition2_eval_opt_pos hP hA hcov hrec hcond hh hH hcα hcβ_pos

private lemma lagrange_sum_sq_eq_iff {K : ℕ} (a b : Fin K → ℝ) :
    (∑ i : Fin K, a i ^ 2) * (∑ j : Fin K, b j ^ 2) = (∑ i : Fin K, a i * b i) ^ 2 ↔
      ∀ i j : Fin K, a i * b j = a j * b i := by
  have hid :
      ∑ i : Fin K, ∑ j : Fin K, (a i * b j - a j * b i) ^ 2 =
        2 * ((∑ i : Fin K, a i ^ 2) * (∑ j : Fin K, b j ^ 2) -
          (∑ i : Fin K, a i * b i) ^ 2) := by
    have hexp :
        ∑ i : Fin K, ∑ j : Fin K, (a i * b j - a j * b i) ^ 2 =
          ∑ i : Fin K,
            (a i ^ 2 * ∑ j : Fin K, b j ^ 2 - 2 * (a i * b i) * ∑ j : Fin K, a j * b j +
              b i ^ 2 * ∑ j : Fin K, a j ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        ∑ j : Fin K, (a i * b j - a j * b i) ^ 2
          = ∑ j : Fin K,
              (a i ^ 2 * b j ^ 2 - 2 * (a i * b i) * (a j * b j) + b i ^ 2 * a j ^ 2) := by
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = a i ^ 2 * ∑ j : Fin K, b j ^ 2 - 2 * (a i * b i) * ∑ j : Fin K, a j * b j +
              b i ^ 2 * ∑ j : Fin K, a j ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  constructor
  · intro heq
    have hzero : ∑ i : Fin K, ∑ j : Fin K, (a i * b j - a j * b i) ^ 2 = 0 := by linarith [hid]
    have h1 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg (a i * b j - a j * b i)).mp hzero
    intro i j
    have h2 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (a i * b j - a j * b i)).mp
        (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
  · intro hall
    have hzero : ∑ i : Fin K, ∑ j : Fin K, (a i * b j - a j * b i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hall i j, sub_self, sq, mul_zero]
    linarith [hid]

private lemma gCombiningGain_pos_denom {K : ℕ} {hAbs β : Fin K → ℝ}
    (hh : ∀ k, hAbs k ≠ 0) (hB : sumBeta β ≠ 0) :
    (0 < ∑ k : Fin K, β k ^ 2 / hAbs k ^ 2) ∧ (0 < ∑ k : Fin K, hAbs k ^ 2) := by
  have hS_ne : ∑ k : Fin K, β k ≠ 0 := by rwa [← sumBeta_def]
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hS_ne
    rw [hemp, Finset.sum_empty]
  have ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS_ne
  have hW : 0 < ∑ k : Fin K, β k ^ 2 / hAbs k ^ 2 := by
    have hterm : 0 < β k₀ ^ 2 / hAbs k₀ ^ 2 := div_pos (sq_pos_of_ne_zero hk₀)
      (sq_pos_of_ne_zero (hh k₀))
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun (k : Fin K) _ ↦ div_nonneg (sq_nonneg (β k)) (sq_nonneg (hAbs k)))
        (Finset.mem_univ k₀))
  have hH : 0 < ∑ k : Fin K, hAbs k ^ 2 :=
    Finset.sum_pos (fun k _ ↦ sq_pos_of_ne_zero (hh k)) hne
  exact ⟨hW, hH⟩

/-- Global upper bound on the combining-weight gain `g(\beta_1,\dots,\beta_K)`
(`\eqref{equ:gbeta}`, `\eqref{equ:MIendsi30}`–`\eqref{equ:MIendsi33}`) when
`\sum_{k=1}^K \beta_k > 0`:
`g(\beta_1,\dots,\beta_K) \le \log_2(\sum_{k=1}^K |\tilde{h}_k|^2)`. -/
theorem gCombiningGain_le {K : ℕ} {hAbs β : Fin K → ℝ}
    (hh : ∀ k, hAbs k ≠ 0) (hB : 0 < sumBeta β) :
    gCombiningGain hAbs β ≤ Real.logb 2 (∑ k : Fin K, hAbs k ^ 2) := by
  obtain ⟨hW, hH⟩ := gCombiningGain_pos_denom hh hB.ne'
  have hS_pos : 0 < ∑ k : Fin K, β k := by rwa [← sumBeta_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
    (fun k ↦ β k / hAbs k) hAbs
  have hid : ∑ k : Fin K, (β k / hAbs k) * hAbs k = ∑ k : Fin K, β k :=
    Finset.sum_congr rfl fun k _ ↦ div_mul_cancel₀ _ (hh k)
  have hsq : ∑ k : Fin K, (β k / hAbs k) ^ 2 = ∑ k : Fin K, β k ^ 2 / hAbs k ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ div_pow _ _ 2
  rw [hid, hsq] at hcs
  have hdiv : (∑ k : Fin K, β k) ^ 2 / (∑ k : Fin K, β k ^ 2 / hAbs k ^ 2) ≤
      ∑ k : Fin K, hAbs k ^ 2 :=
    (div_le_iff₀ hW).mpr (by linarith)
  have hg_eq : gCombiningGain hAbs β =
      Real.logb 2 ((∑ k : Fin K, β k) ^ 2 / (∑ k : Fin K, β k ^ 2 / hAbs k ^ 2)) := by
    unfold gCombiningGain
    rw [Real.logb_div (sq_pos_of_pos hS_pos).ne' hW.ne', logb_two_sq hS_pos]
    ring
  rw [hg_eq]
  exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (div_pos (sq_pos_of_pos hS_pos) hW) hH).mpr hdiv

/-- Exact equality characterization for the combining-weight gain
(`\eqref{equ:MIendsi30}`–`\eqref{equ:MIendsi33}`) when `\sum_{k=1}^K \beta_k > 0`:
`g(\beta_1,\dots,\beta_K) = \log_2(\sum_{k=1}^K |\tilde{h}_k|^2)` if and only if
`\beta_k = c_\beta |\tilde{h}_k|^2` for some `c_\beta > 0`. -/
theorem gCombiningGain_eq_iff {K : ℕ} {hAbs β : Fin K → ℝ}
    (hh : ∀ k, hAbs k ≠ 0) (hB : 0 < sumBeta β) :
    gCombiningGain hAbs β = Real.logb 2 (∑ k : Fin K, hAbs k ^ 2) ↔
      ∃ c_β : ℝ, 0 < c_β ∧ ∀ k, β k = c_β * hAbs k ^ 2 := by
  obtain ⟨hW, hH⟩ := gCombiningGain_pos_denom hh hB.ne'
  have hS_pos : 0 < ∑ k : Fin K, β k := by rwa [← sumBeta_def]
  constructor
  · intro heq
    have hg_eq : gCombiningGain hAbs β =
        Real.logb 2 ((∑ k : Fin K, β k) ^ 2 / (∑ k : Fin K, β k ^ 2 / hAbs k ^ 2)) := by
      unfold gCombiningGain
      rw [Real.logb_div (sq_pos_of_pos hS_pos).ne' hW.ne', logb_two_sq hS_pos]
      ring
    rw [hg_eq] at heq
    have hdiv_eq : (∑ k : Fin K, β k) ^ 2 / (∑ k : Fin K, β k ^ 2 / hAbs k ^ 2) =
        ∑ k : Fin K, hAbs k ^ 2 :=
      Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2)
        (div_pos (sq_pos_of_pos hS_pos) hW) hH heq
    have hcs_eq :
        (∑ k : Fin K, (β k / hAbs k) ^ 2) * (∑ k : Fin K, hAbs k ^ 2) =
          (∑ k : Fin K, (β k / hAbs k) * hAbs k) ^ 2 := by
      have hid : ∑ k : Fin K, (β k / hAbs k) * hAbs k = ∑ k : Fin K, β k :=
        Finset.sum_congr rfl fun k _ ↦ div_mul_cancel₀ _ (hh k)
      have hsq : ∑ k : Fin K, (β k / hAbs k) ^ 2 = ∑ k : Fin K, β k ^ 2 / hAbs k ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ div_pow _ _ 2
      rw [hid, hsq]
      linarith [(div_eq_iff hW.ne').mp hdiv_eq]
    have hprop := (lagrange_sum_sq_eq_iff (fun k ↦ β k / hAbs k) hAbs).mp hcs_eq
    refine ⟨(∑ k : Fin K, β k) / (∑ k : Fin K, hAbs k ^ 2), div_pos hS_pos hH, fun k ↦ ?_⟩
    have hratio : ∀ j : Fin K, β j / hAbs j ^ 2 = β k / hAbs k ^ 2 := by
      intro j
      have hij := hprop j k
      rw [div_eq_div_iff (pow_ne_zero 2 (hh j)) (pow_ne_zero 2 (hh k))]
      calc
        β j * hAbs k ^ 2 = ((β j / hAbs j) * hAbs k) * hAbs j * hAbs k := by
          field_simp [hh j]
        _ = ((β k / hAbs k) * hAbs j) * hAbs j * hAbs k := by rw [hij]
        _ = β k * hAbs j ^ 2 := by field_simp [hh k]
    have hsum : (∑ j : Fin K, hAbs j ^ 2) * (β k / hAbs k ^ 2) = ∑ j : Fin K, β j := by
      calc
        (∑ j : Fin K, hAbs j ^ 2) * (β k / hAbs k ^ 2)
          = ∑ j : Fin K, hAbs j ^ 2 * (β k / hAbs k ^ 2) := Finset.sum_mul _ _ _
        _ = ∑ j : Fin K, hAbs j ^ 2 * (β j / hAbs j ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hratio j]
        _ = ∑ j : Fin K, β j :=
          Finset.sum_congr rfl fun j _ ↦ mul_div_cancel₀ _ (pow_ne_zero 2 (hh j))
    rw [div_mul_eq_mul_div, eq_div_iff hH.ne', ← hsum, mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 (hh k)), mul_comm]
  · rintro ⟨c_β, hcβ, hβ⟩
    have hβ_fun : β = fun k ↦ c_β * hAbs k ^ 2 := funext hβ
    rw [hβ_fun]
    have hnum : ∑ k : Fin K, (c_β * hAbs k ^ 2) ^ 2 / hAbs k ^ 2 =
        c_β ^ 2 * ∑ k : Fin K, hAbs k ^ 2 := by
      calc
        ∑ k : Fin K, (c_β * hAbs k ^ 2) ^ 2 / hAbs k ^ 2
          = ∑ k : Fin K, c_β ^ 2 * hAbs k ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            field_simp [hh k]
        _ = c_β ^ 2 * ∑ k : Fin K, hAbs k ^ 2 := by rw [← Finset.mul_sum]
    have hsum : ∑ k : Fin K, c_β * hAbs k ^ 2 = c_β * ∑ k : Fin K, hAbs k ^ 2 := by
      rw [← Finset.mul_sum]
    unfold gCombiningGain
    rw [hnum, hsum, Real.logb_mul (sq_pos_of_pos hcβ).ne' hH.ne',
      Real.logb_mul hcβ.ne' hH.ne', logb_two_sq hcβ]
    ring

private lemma prop_comb_W_pos {K : ℕ} {hAbs β : Fin K → ℝ}
    (hh : ∀ k, 0 < hAbs k) (hB : sumBeta β ≠ 0) :
    0 < ∑ k : Fin K, β k ^ 2 / hAbs k ^ 2 := by
  have hS : ∑ k : Fin K, β k ≠ 0 := by rwa [← sumBeta_def]
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  have hterm : 0 < β k₀ ^ 2 / hAbs k₀ ^ 2 :=
    div_pos (sq_pos_of_ne_zero hk₀) (sq_pos_of_pos (hh k₀))
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun k _ ↦ div_nonneg (sq_nonneg (β k)) (sq_nonneg (hAbs k)))
      (Finset.mem_univ k₀))

private lemma prop_comb_cs_rho {K : ℕ} (x ρ : Fin K → ℝ) (hρ0 : ∀ k, 0 < ρ k)
    (hρ1 : ∀ k, ρ k < 1) (hSw_pos : 0 < ∑ k : Fin K, x k ^ 2)
    (hUw_pos : 0 < ∑ k : Fin K, x k ^ 2 / ρ k)
    (hVw_pos : 0 < ∑ k : Fin K, x k ^ 2 / (1 - ρ k)) :
    let Sw := ∑ k : Fin K, x k ^ 2
    let Uw := ∑ k : Fin K, x k ^ 2 / ρ k
    let Vw := ∑ k : Fin K, x k ^ 2 / (1 - ρ k)
    0 < Sw / Uw ∧ Sw / Uw < 1 ∧ Sw / Uw + Sw / Vw ≤ 1 ∧
      (Sw / Uw + Sw / Vw = 1 →
        ∀ i j : Fin K,
          (x i / Real.sqrt (ρ i)) * (x j * Real.sqrt (ρ j)) =
            (x j / Real.sqrt (ρ j)) * (x i * Real.sqrt (ρ i))) := by
  set Sw : ℝ := ∑ k : Fin K, x k ^ 2
  set Uw : ℝ := ∑ k : Fin K, x k ^ 2 / ρ k
  set Vw : ℝ := ∑ k : Fin K, x k ^ 2 / (1 - ρ k)
  have hcs_u := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
    (fun k ↦ x k / Real.sqrt (ρ k)) (fun k ↦ x k * Real.sqrt (ρ k))
  have hid_u : ∑ k : Fin K, (x k / Real.sqrt (ρ k)) * (x k * Real.sqrt (ρ k)) = Sw := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [(Real.sqrt_pos.mpr (hρ0 k)).ne']
  have hsq_u1 : ∑ k : Fin K, (x k / Real.sqrt (ρ k)) ^ 2 = Uw := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_pow, Real.sq_sqrt (hρ0 k).le]
  have hsq_u2 : ∑ k : Fin K, (x k * Real.sqrt (ρ k)) ^ 2 = ∑ k : Fin K, x k ^ 2 * ρ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hρ0 k).le]
  rw [hid_u, hsq_u1, hsq_u2] at hcs_u
  have hcs_v := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
    (fun k ↦ x k / Real.sqrt (1 - ρ k)) (fun k ↦ x k * Real.sqrt (1 - ρ k))
  have hid_v : ∑ k : Fin K, (x k / Real.sqrt (1 - ρ k)) * (x k * Real.sqrt (1 - ρ k)) = Sw := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [(Real.sqrt_pos.mpr (sub_pos.mpr (hρ1 k))).ne']
  have hsq_v1 : ∑ k : Fin K, (x k / Real.sqrt (1 - ρ k)) ^ 2 = Vw := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_pow, Real.sq_sqrt (sub_pos.mpr (hρ1 k)).le]
  have hsq_v2 :
      ∑ k : Fin K, (x k * Real.sqrt (1 - ρ k)) ^ 2 = ∑ k : Fin K, x k ^ 2 * (1 - ρ k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (sub_pos.mpr (hρ1 k)).le]
  rw [hid_v, hsq_v1, hsq_v2] at hcs_v
  have hsum_uv : ∑ k : Fin K, x k ^ 2 * ρ k + ∑ k : Fin K, x k ^ 2 * (1 - ρ k) = Sw := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h_u_le : Sw ^ 2 / Uw ≤ ∑ k : Fin K, x k ^ 2 * ρ k := (div_le_iff₀ hUw_pos).mpr (by linarith)
  have h_v_le : Sw ^ 2 / Vw ≤ ∑ k : Fin K, x k ^ 2 * (1 - ρ k) :=
    (div_le_iff₀ hVw_pos).mpr (by linarith)
  have h_uv_le_one : Sw / Uw + Sw / Vw ≤ 1 := by
    have h1 : Sw * (Sw / Uw + Sw / Vw) ≤ Sw * 1 := by
      calc
        Sw * (Sw / Uw + Sw / Vw) = Sw ^ 2 / Uw + Sw ^ 2 / Vw := by ring
        _ ≤ ∑ k : Fin K, x k ^ 2 * ρ k + ∑ k : Fin K, x k ^ 2 * (1 - ρ k) :=
            add_le_add h_u_le h_v_le
        _ = Sw * 1 := by rw [hsum_uv, mul_one]
    exact le_of_mul_le_mul_left h1 hSw_pos
  have hSwU_pos : 0 < Sw / Uw := div_pos hSw_pos hUw_pos
  have hSwV_pos : 0 < Sw / Vw := div_pos hSw_pos hVw_pos
  refine ⟨hSwU_pos, by linarith, h_uv_le_one, fun h_uv_eq ↦ ?_⟩
  have hsum_eq : Sw ^ 2 / Uw + Sw ^ 2 / Vw = Sw := by
    calc
      Sw ^ 2 / Uw + Sw ^ 2 / Vw = Sw * (Sw / Uw + Sw / Vw) := by ring
      _ = Sw * 1 := by rw [h_uv_eq]
      _ = Sw := mul_one _
  have hu_exact : Sw ^ 2 / Uw = ∑ k : Fin K, x k ^ 2 * ρ k := by linarith
  have hmul := congrArg (· * Uw) hu_exact
  rw [div_mul_cancel₀ _ hUw_pos.ne'] at hmul
  have hcs_u_eq :
      (∑ k : Fin K, (x k / Real.sqrt (ρ k)) ^ 2) * (∑ k : Fin K, (x k * Real.sqrt (ρ k)) ^ 2) =
        (∑ k : Fin K, (x k / Real.sqrt (ρ k)) * (x k * Real.sqrt (ρ k))) ^ 2 := by
    rw [hid_u, hsq_u1, hsq_u2]; linarith
  exact (lagrange_sum_sq_eq_iff (fun k ↦ x k / Real.sqrt (ρ k))
    (fun k ↦ x k * Real.sqrt (ρ k))).mp hcs_u_eq

private lemma prop_comb_reduction {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β ρ_bar : ℝ}
    {hAbs ρ w : Fin K → ℝ} (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k < 1) (hh : ∀ k, 0 < hAbs k) (hcα : c_α ≠ 0)
    (hcβ : c_β ≠ 0) (hB : 0 < sumBeta (fun k ↦ c_β * w k))
    (hρ_bar :
      ρ_bar =
        (∑ k : Fin K, (c_β * w k / (sumBeta (fun j ↦ c_β * w j) * hAbs k)) ^ 2) /
          (∑ k : Fin K, (c_β * w k / (sumBeta (fun j ↦ c_β * w j) * hAbs k)) ^ 2 / ρ k)) :
    0 < ρ_bar ∧ ρ_bar < 1 ∧
      approxMI P σ_A σ_cov σ_rec hAbs ρ (fun k ↦ c_α * w k) (fun k ↦ c_β * w k) ≤
        Real.logb 2 P - (1 / 2 : ℝ) * Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec ρ_bar) +
          gCombiningGain hAbs (fun k ↦ c_β * w k) ∧
      (approxMI P σ_A σ_cov σ_rec hAbs ρ (fun k ↦ c_α * w k) (fun k ↦ c_β * w k) =
          Real.logb 2 P - (1 / 2 : ℝ) * Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec ρ_bar) +
            gCombiningGain hAbs (fun k ↦ c_β * w k) →
        ∀ i j : Fin K,
          ((c_β * w i / (sumBeta (fun k ↦ c_β * w k) * hAbs i)) / Real.sqrt (ρ i)) *
              ((c_β * w j / (sumBeta (fun k ↦ c_β * w k) * hAbs j)) * Real.sqrt (ρ j)) =
            ((c_β * w j / (sumBeta (fun k ↦ c_β * w k) * hAbs j)) / Real.sqrt (ρ j)) *
              ((c_β * w i / (sumBeta (fun k ↦ c_β * w k) * hAbs i)) * Real.sqrt (ρ i))) := by
  set β : Fin K → ℝ := fun k ↦ c_β * w k
  set α : Fin K → ℝ := fun k ↦ c_α * w k
  set δ : ℝ := c_α / c_β
  set x : Fin K → ℝ := fun k ↦ β k / (sumBeta β * hAbs k)
  set Sw : ℝ := ∑ k : Fin K, x k ^ 2
  set Uw : ℝ := ∑ k : Fin K, x k ^ 2 / ρ k
  set Vw : ℝ := ∑ k : Fin K, x k ^ 2 / (1 - ρ k)
  have hρb_def : ρ_bar = Sw / Uw := hρ_bar
  have hδ : δ ≠ 0 := div_ne_zero hcα hcβ
  have hα_rel : ∀ k, α k = δ * β k := fun k ↦ by dsimp only [α, β, δ]; field_simp [hcβ]
  have hA' : sumAlpha α = δ * sumBeta β := by
    rw [sumAlpha_def, sumBeta_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hα_rel k
  have hA'_ne : sumAlpha α ≠ 0 := by rw [hA']; exact mul_ne_zero hδ hB.ne'
  have hx_eq : ∀ k, α k / (sumAlpha α * hAbs k) = x k := fun k ↦ by
    dsimp only [x]
    rw [hα_rel k, hA']
    field_simp [hδ, hB.ne', (hh k).ne']
  have hS_ne : ∑ k : Fin K, β k ≠ 0 := by
    rw [← sumBeta_def]
    exact hB.ne'
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS_ne
  have hx₀ : x k₀ ≠ 0 := div_ne_zero hk₀ (mul_ne_zero hB.ne' (hh k₀).ne')
  have hSw_pos : 0 < Sw :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hx₀)
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ k₀))
  have hUw_pos : 0 < Uw :=
    lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hx₀) (hρ0 k₀))
      (Finset.single_le_sum (fun k _ ↦ div_nonneg (sq_nonneg (x k)) (hρ0 k).le)
        (Finset.mem_univ k₀))
  have hVw_pos : 0 < Vw :=
    lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hx₀) (sub_pos.mpr (hρ1 k₀)))
      (Finset.single_le_sum (fun k _ ↦ div_nonneg (sq_nonneg (x k)) (sub_nonneg.mpr (hρ1 k).le))
        (Finset.mem_univ k₀))
  obtain ⟨hSwU0, hSwU1, h_uv_le_one, h_cs_eq⟩ :=
    prop_comb_cs_rho x ρ hρ0 hρ1 hSw_pos hUw_pos hVw_pos
  have hρb0 : 0 < ρ_bar := by rw [hρb_def]; exact hSwU0
  have hρb1 : ρ_bar < 1 := by rw [hρb_def]; exact hSwU1
  have h1ρb : 0 < 1 - ρ_bar := sub_pos.mpr hρb1
  have hcd : cdNoiseWeightSum P hAbs ρ α = sumAlpha α ^ 2 * Uw / P := by
    rw [cdNoiseWeightSum_def]
    calc
      ∑ k : Fin K, α k ^ 2 / (ρ k * P * hAbs k ^ 2)
        = ∑ k : Fin K, (sumAlpha α ^ 2 / P) * (x k ^ 2 / ρ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← hx_eq k]
          field_simp [hA'_ne, (hh k).ne', (hρ0 k).ne', hP.ne']
      _ = sumAlpha α ^ 2 * Uw / P := by rw [← Finset.mul_sum]; ring
  have hed : edNoiseWeightSum P hAbs ρ β = sumBeta β ^ 2 * Vw / P := by
    rw [edNoiseWeightSum_def]
    calc
      ∑ k : Fin K, β k ^ 2 / ((1 - ρ k) * P * hAbs k ^ 2)
        = ∑ k : Fin K, (sumBeta β ^ 2 / P) * (x k ^ 2 / (1 - ρ k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [x]
          field_simp [hB.ne', (hh k).ne', (sub_pos.mpr (hρ1 k)).ne', hP.ne']
      _ = sumBeta β ^ 2 * Vw / P := by rw [← Finset.mul_sum]; ring
  have hC2 : paramC P hAbs ρ α ^ 2 = Uw / P := by
    rw [paramC_def, hcd, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hA'_ne, hP.ne']
  have hsumB : ∑ k : Fin K, paramB P hAbs α k ^ 2 = Sw / P := by
    simp only [paramB_def]
    calc
      ∑ k : Fin K, (α k / (sumAlpha α * Real.sqrt P * hAbs k)) ^ 2
        = ∑ k : Fin K, (1 / P) * x k ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← hx_eq k]
          have hsqP : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP.le
          field_simp [hA'_ne, (hh k).ne', (Real.sqrt_pos.mpr hP).ne']
          rw [hsqP]
      _ = Sw / P := by rw [← Finset.mul_sum]; ring
  set A : ℝ := paramA P σ_cov σ_rec hAbs ρ α β
  have hA_sq : A ^ 2 = (σ_cov ^ 2 / (2 * σ_rec ^ 2)) * (Uw / Vw) := by
    dsimp only [A]
    rw [paramA_def, gammaParam_def, hcd, hed]
    have hsq1 : Real.sqrt (sumAlpha α ^ 2 * Uw / P) ^ 2 = sumAlpha α ^ 2 * Uw / P :=
      Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt (sumBeta β ^ 2 * Vw / P) ^ 2 = sumBeta β ^ 2 * Vw / P :=
      Real.sq_sqrt (by positivity)
    have hsq_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne1 : Real.sqrt (sumBeta β ^ 2 * Vw / P) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    calc
      (Real.sqrt (sumAlpha α ^ 2 * Uw / P) * σ_cov /
          (Real.sqrt 2 * Real.sqrt (sumBeta β ^ 2 * Vw / P) * sumAlpha α * σ_rec) * sumBeta β) ^ 2
        = Real.sqrt (sumAlpha α ^ 2 * Uw / P) ^ 2 * σ_cov ^ 2 * sumBeta β ^ 2 /
            (Real.sqrt 2 ^ 2 * Real.sqrt (sumBeta β ^ 2 * Vw / P) ^ 2 *
              sumAlpha α ^ 2 * σ_rec ^ 2) := by ring
      _ = (sumAlpha α ^ 2 * Uw / P) * σ_cov ^ 2 * sumBeta β ^ 2 /
            (2 * (sumBeta β ^ 2 * Vw / P) * sumAlpha α ^ 2 * σ_rec ^ 2) := by
          rw [hsq1, hsq2, hsq_two]
      _ = (σ_cov ^ 2 / (2 * σ_rec ^ 2)) * (Uw / Vw) := by
          field_simp [hA'_ne, hB.ne', hP.ne', hVw_pos.ne', hrec.ne']
  have hB'_rel : ∀ k, paramB' P σ_cov σ_rec hAbs ρ α β k = A * paramB P hAbs α k := by
    intro k
    dsimp only [A]
    rw [paramB'_def, paramB_def, paramA_def]
    have hmul : α k * sumBeta β = sumAlpha α * β k := by rw [hα_rel k, hA']; ring
    field_simp [(Real.sqrt_pos.mpr hP).ne', (hh k).ne', hA'_ne]
    rw [mul_assoc, mul_comm (β k) (sumAlpha α), ← hmul]
    ring
  have h1A : 0 < 1 + A ^ 2 := by positivity
  have hsumIM :
      ∑ k : Fin K,
          (paramB P hAbs α k / Real.sqrt (1 + A ^ 2) +
            paramB' P σ_cov σ_rec hAbs ρ α β k * A / Real.sqrt (1 + A ^ 2)) ^ 2 =
        (1 + A ^ 2) * (Sw / P) := by
    have hsqA : Real.sqrt (1 + A ^ 2) ^ 2 = 1 + A ^ 2 := Real.sq_sqrt h1A.le
    calc
      ∑ k : Fin K,
          (paramB P hAbs α k / Real.sqrt (1 + A ^ 2) +
            paramB' P σ_cov σ_rec hAbs ρ α β k * A / Real.sqrt (1 + A ^ 2)) ^ 2
        = ∑ k : Fin K, (1 + A ^ 2) * paramB P hAbs α k ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hB'_rel k]
          have :
              (paramB P hAbs α k / Real.sqrt (1 + A ^ 2) +
                  A * paramB P hAbs α k * A / Real.sqrt (1 + A ^ 2)) ^ 2 =
                (1 + A ^ 2) ^ 2 * paramB P hAbs α k ^ 2 / Real.sqrt (1 + A ^ 2) ^ 2 := by ring
          rw [this, hsqA]
          field_simp [h1A.ne']
      _ = (1 + A ^ 2) * (Sw / P) := by rw [← Finset.mul_sum, hsumB]
  have hUw_eq : Uw / P = (Sw / P) / ρ_bar := by
    rw [hρb_def]; field_simp [hP.ne', hSw_pos.ne', hUw_pos.ne']
  set VQ : ℝ := (∑ k : Fin K, paramB P hAbs α k ^ 2) * σ_A ^ 2 + paramC P hAbs ρ α ^ 2 * σ_cov ^ 2
  set VIM : ℝ :=
    (∑ k : Fin K,
        (paramB P hAbs α k / Real.sqrt (1 + A ^ 2) +
          paramB' P σ_cov σ_rec hAbs ρ α β k * A / Real.sqrt (1 + A ^ 2)) ^ 2) *
      σ_A ^ 2 + paramC P hAbs ρ α ^ 2 * σ_cov ^ 2
  have hVQ_eq : VQ = (Sw / P) * (σ_A ^ 2 + σ_cov ^ 2 / ρ_bar) := by
    dsimp only [VQ]; rw [hsumB, hC2, hUw_eq]; ring
  have hVIM_eq : VIM = (1 + A ^ 2) * (Sw / P) * (σ_A ^ 2 + (σ_cov ^ 2 / ρ_bar) / (1 + A ^ 2)) := by
    dsimp only [VIM]; rw [hsumIM, hC2, hUw_eq]
    field_simp [h1A.ne', hP.ne', hρb0.ne']
  set t_bar : ℝ := σ_cov ^ 2 * (1 - ρ_bar) / (2 * σ_rec ^ 2 * ρ_bar)
  have hUwVw : Uw / Vw = (Sw / Vw) / ρ_bar := by
    rw [hρb_def]; field_simp [hSw_pos.ne', hUw_pos.ne', hVw_pos.ne']
  have hA_le_t : A ^ 2 ≤ t_bar := by
    rw [hA_sq, hUwVw]
    have h1 : Sw / Vw ≤ 1 - ρ_bar := by rw [hρb_def]; linarith
    have hc : 0 ≤ (σ_cov ^ 2 / (2 * σ_rec ^ 2)) / ρ_bar := by positivity
    calc
      (σ_cov ^ 2 / (2 * σ_rec ^ 2)) * ((Sw / Vw) / ρ_bar)
        = ((σ_cov ^ 2 / (2 * σ_rec ^ 2)) / ρ_bar) * (Sw / Vw) := by ring
      _ ≤ ((σ_cov ^ 2 / (2 * σ_rec ^ 2)) / ρ_bar) * (1 - ρ_bar) := mul_le_mul_of_nonneg_left h1 hc
      _ = t_bar := by dsimp only [t_bar]; ring
  have h1t : 0 < 1 + t_bar := by dsimp only [t_bar]; positivity
  have hdiv_le : (σ_cov ^ 2 / ρ_bar) / (1 + t_bar) ≤ (σ_cov ^ 2 / ρ_bar) / (1 + A ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) h1A (by linarith)
  have hS_rel :
      (σ_A ^ 2 + σ_cov ^ 2 / ρ_bar) * (σ_A ^ 2 + (σ_cov ^ 2 / ρ_bar) / (1 + t_bar)) =
        noiseFactorS σ_A σ_cov σ_rec ρ_bar := by
    rw [noiseFactorS_def σ_A σ_cov σ_rec ρ_bar hρb1.ne]
    dsimp only [t_bar]
    have h1 : 1 + σ_cov ^ 2 * (1 - ρ_bar) / (2 * σ_rec ^ 2 * ρ_bar) ≠ 0 := by positivity
    have h2 : σ_cov ^ 2 / ρ_bar + 2 * (σ_rec ^ 2 / (1 - ρ_bar)) ≠ 0 := by positivity
    field_simp [h1, h2, hρb0.ne', h1ρb.ne', hrec.ne']
    ring
  have hVQ_pos : 0 < VQ := by rw [hVQ_eq]; positivity
  have hVIM_pos : 0 < VIM := by rw [hVIM_eq]; positivity
  have hS_pos : 0 < noiseFactorS σ_A σ_cov σ_rec ρ_bar := noiseFactorS_pos hA hcov hrec hρb0 hρb1
  have hSwP_pos : 0 < Sw / P := div_pos hSw_pos hP
  have hprod_pos : 0 < (1 + A ^ 2) * (Sw / P) ^ 2 * noiseFactorS σ_A σ_cov σ_rec ρ_bar := by
    positivity
  have hprod_lb : (1 + A ^ 2) * (Sw / P) ^ 2 * noiseFactorS σ_A σ_cov σ_rec ρ_bar ≤ VQ * VIM := by
    rw [hVQ_eq, hVIM_eq, ← hS_rel]
    have hmul :
        ((Sw / P) * (σ_A ^ 2 + σ_cov ^ 2 / ρ_bar)) *
            ((1 + A ^ 2) * (Sw / P) * (σ_A ^ 2 + (σ_cov ^ 2 / ρ_bar) / (1 + t_bar))) ≤
          ((Sw / P) * (σ_A ^ 2 + σ_cov ^ 2 / ρ_bar)) *
            ((1 + A ^ 2) * (Sw / P) * (σ_A ^ 2 + (σ_cov ^ 2 / ρ_bar) / (1 + A ^ 2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add_right hdiv_le _) (by positivity)) (by positivity)
    linarith [hmul, show
      ((Sw / P) * (σ_A ^ 2 + σ_cov ^ 2 / ρ_bar)) *
          ((1 + A ^ 2) * (Sw / P) * (σ_A ^ 2 + (σ_cov ^ 2 / ρ_bar) / (1 + t_bar))) =
        (1 + A ^ 2) * (Sw / P) ^ 2 *
          ((σ_A ^ 2 + σ_cov ^ 2 / ρ_bar) * (σ_A ^ 2 + (σ_cov ^ 2 / ρ_bar) / (1 + t_bar))) by ring]
  have hlog_g : -Real.logb 2 (Sw / P) = Real.logb 2 P + gCombiningGain hAbs β := by
    have hW_pos : 0 < ∑ k : Fin K, β k ^ 2 / hAbs k ^ 2 := prop_comb_W_pos hh hB.ne'
    have hSw_eq : Sw = (∑ k : Fin K, β k ^ 2 / hAbs k ^ 2) / sumBeta β ^ 2 := by
      dsimp only [Sw, x]
      calc
        ∑ k : Fin K, (β k / (sumBeta β * hAbs k)) ^ 2
          = ∑ k : Fin K, (1 / sumBeta β ^ 2) * (β k ^ 2 / hAbs k ^ 2) := by
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (∑ k : Fin K, β k ^ 2 / hAbs k ^ 2) / sumBeta β ^ 2 := by
            rw [← Finset.mul_sum]; ring
    rw [hSw_eq, div_div, Real.logb_div hW_pos.ne' (mul_pos (sq_pos_of_pos hB) hP).ne',
      Real.logb_mul (sq_pos_of_pos hB).ne' hP.ne', logb_two_sq hB]
    unfold gCombiningGain
    rw [sumBeta_def]
    ring
  have happrox :
      approxMI P σ_A σ_cov σ_rec hAbs ρ α β =
        (1 / 2 : ℝ) * Real.logb 2 (1 + A ^ 2) -
          (1 / 2 : ℝ) * (Real.logb 2 VQ + Real.logb 2 VIM) := by
    rw [approxMI_def]
    change
      (1 / 2 : ℝ) * Real.logb 2 (A ^ 2 + 1) - (1 / 2 : ℝ) * Real.logb 2 VQ -
          (1 / 2 : ℝ) * Real.logb 2 VIM =
        (1 / 2 : ℝ) * Real.logb 2 (1 + A ^ 2) -
          (1 / 2 : ℝ) * (Real.logb 2 VQ + Real.logb 2 VIM)
    rw [add_comm (A ^ 2) 1]
    ring
  have hlog_prod :
      Real.logb 2 (1 + A ^ 2) + 2 * Real.logb 2 (Sw / P) +
          Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec ρ_bar) ≤
        Real.logb 2 VQ + Real.logb 2 VIM := by
    have hm := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hprod_pos
      (mul_pos hVQ_pos hVIM_pos)).mpr hprod_lb
    rw [Real.logb_mul (mul_pos h1A (sq_pos_of_pos hSwP_pos)).ne' hS_pos.ne',
      Real.logb_mul h1A.ne' (sq_pos_of_pos hSwP_pos).ne', logb_two_sq hSwP_pos,
      Real.logb_mul hVQ_pos.ne' hVIM_pos.ne'] at hm
    linarith [hm]
  have hbound :
      approxMI P σ_A σ_cov σ_rec hAbs ρ α β ≤
        Real.logb 2 P - (1 / 2 : ℝ) * Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec ρ_bar) +
          gCombiningGain hAbs β := by
    linarith [happrox, hlog_prod, hlog_g]
  refine ⟨hρb0, hρb1, hbound, ?_⟩
  intro heq
  have hlog_eq :
      Real.logb 2 ((1 + A ^ 2) * (Sw / P) ^ 2 * noiseFactorS σ_A σ_cov σ_rec ρ_bar) =
        Real.logb 2 (VQ * VIM) := by
    rw [Real.logb_mul (mul_pos h1A (sq_pos_of_pos hSwP_pos)).ne' hS_pos.ne',
      Real.logb_mul h1A.ne' (sq_pos_of_pos hSwP_pos).ne', logb_two_sq hSwP_pos,
      Real.logb_mul hVQ_pos.ne' hVIM_pos.ne']
    linarith [heq, happrox, hlog_g]
  have hprod_eq : (1 + A ^ 2) * (Sw / P) ^ 2 * noiseFactorS σ_A σ_cov σ_rec ρ_bar = VQ * VIM :=
    Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2) hprod_pos (mul_pos hVQ_pos hVIM_pos) hlog_eq
  have hdiv_eq : (σ_cov ^ 2 / ρ_bar) / (1 + t_bar) = (σ_cov ^ 2 / ρ_bar) / (1 + A ^ 2) := by
    rw [hVQ_eq, hVIM_eq, ← hS_rel] at hprod_eq
    have hfac1 : (Sw / P) * (σ_A ^ 2 + σ_cov ^ 2 / ρ_bar) ≠ 0 := by positivity
    have hfac2 : (1 + A ^ 2) * (Sw / P) ≠ 0 := by positivity
    have hmid :
        (1 + A ^ 2) * (Sw / P) ^ 2 *
            ((σ_A ^ 2 + σ_cov ^ 2 / ρ_bar) * (σ_A ^ 2 + (σ_cov ^ 2 / ρ_bar) / (1 + t_bar))) =
          ((Sw / P) * (σ_A ^ 2 + σ_cov ^ 2 / ρ_bar)) *
            ((1 + A ^ 2) * (Sw / P) * (σ_A ^ 2 + (σ_cov ^ 2 / ρ_bar) / (1 + t_bar))) := by ring
    rw [hmid] at hprod_eq
    have hcancel1 := mul_left_cancel₀ hfac1 hprod_eq
    have hcancel2 := mul_left_cancel₀ hfac2 hcancel1
    linarith
  have hA2_eq : A ^ 2 = t_bar := by
    have hc : σ_cov ^ 2 / ρ_bar ≠ 0 := by positivity
    have hinv : 1 + t_bar = 1 + A ^ 2 := by
      rw [div_eq_div_iff h1t.ne' h1A.ne'] at hdiv_eq
      exact (mul_left_cancel₀ hc (by linarith)).symm
    linarith
  have h_uv_eq_one : Sw / Uw + Sw / Vw = 1 := by
    rw [hA_sq, hUwVw] at hA2_eq
    have hc : (σ_cov ^ 2 / (2 * σ_rec ^ 2)) / ρ_bar ≠ 0 := by positivity
    have hSwV_eq : Sw / Vw = 1 - ρ_bar := by
      apply mul_left_cancel₀ hc
      calc
        ((σ_cov ^ 2 / (2 * σ_rec ^ 2)) / ρ_bar) * (Sw / Vw)
          = (σ_cov ^ 2 / (2 * σ_rec ^ 2)) * ((Sw / Vw) / ρ_bar) := by ring
        _ = t_bar := hA2_eq
        _ = ((σ_cov ^ 2 / (2 * σ_rec ^ 2)) / ρ_bar) * (1 - ρ_bar) := by
            dsimp only [t_bar]; ring
    rw [hρb_def] at hSwV_eq
    linarith
  exact h_cs_eq h_uv_eq_one

/-- **Remark 2 (Global Splitting Optimality Under Proportional Combining, `Section IV`,
`\eqref{equ:optcoe}`, `journal_wanchun.tex:355–363`)**:
under any proportional combining scheme `\alpha_k = c_\alpha w_k`, `\beta_k = c_\beta w_k`
(`c_\alpha, c_\beta \ne 0`, `\sum \beta_k > 0`) and any heterogeneous splitting vector
`\boldsymbol{\rho} \in (0, 1)^K`, the high-SNR MI is bounded above by the uniform splitting MI at
`\rho^* = \mathrm{optSplittingRatio}` across both
`\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2` (`\rho^* = \Upsilon`) and
`\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2` (`\rho^* = 1`). -/
theorem remark2_proportional_combining_opt {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ}
    {hAbs ρ w : Fin K → ℝ} (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k < 1) (hh : ∀ k, 0 < hAbs k)
    (hcα : c_α ≠ 0) (hcβ : c_β ≠ 0) (hB : 0 < sumBeta (fun k ↦ c_β * w k)) :
    approxMI P σ_A σ_cov σ_rec hAbs ρ (fun k ↦ c_α * w k) (fun k ↦ c_β * w k) ≤
      Real.logb 2 P -
        (1 / 2 : ℝ) *
          Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec)) +
        gCombiningGain hAbs (fun k ↦ c_β * w k) := by
  set ρ_bar :=
    (∑ k : Fin K, (c_β * w k / (sumBeta (fun j ↦ c_β * w j) * hAbs k)) ^ 2) /
      (∑ k : Fin K, (c_β * w k / (sumBeta (fun j ↦ c_β * w j) * hAbs k)) ^ 2 / ρ k)
  obtain ⟨hρb0, hρb1, hbound, _⟩ :=
    prop_comb_reduction hP hA hcov hrec hρ0 hρ1 hh hcα hcβ hB rfl
  have hS_ρ_pos : 0 < noiseFactorS σ_A σ_cov σ_rec ρ_bar :=
    noiseFactorS_pos hA hcov hrec hρb0 hρb1
  have hS_opt_le :
      noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec) ≤
        noiseFactorS σ_A σ_cov σ_rec ρ_bar := by
    by_cases hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2
    · rw [optSplittingRatio_eq_upsilon hcond]
      exact noiseFactorS_upsilon_le hA hcov hrec hcond hρb0 hρb1
    · have hle : σ_cov ^ 2 ≤ 4 * σ_rec ^ 2 := not_lt.mp hcond
      have hρ_opt : optSplittingRatio σ_A σ_cov σ_rec = 1 := by
        rw [optSplittingRatio_def]
        exact ite_eq_right hcond
      rw [hρ_opt, noiseFactorS_one]
      have h_anti := noiseFactorS_strictAntiOn_Ioo_of_le hA hcov hrec hle
      refine le_of_tendsto (tendsto_noiseFactorS_nhdsLT_one (σ_A := σ_A) hcov hrec) ?_
      filter_upwards [Ioo_mem_nhdsLT hρb1] with x hx
      exact (h_anti ⟨hρb0, hρb1⟩ ⟨lt_trans hρb0 hx.1, hx.2⟩ hx.1).le
  have hS_opt_pos : 0 < noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec) := by
    by_cases hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2
    · rw [optSplittingRatio_eq_upsilon hcond]
      obtain ⟨⟨hu0, hu1⟩, _⟩ := upsilonRoot_mem_Ioo_and_phiRoot_gt_one hA hcov hrec hcond
      exact noiseFactorS_pos hA hcov hrec hu0 hu1
    · have hρ_opt : optSplittingRatio σ_A σ_cov σ_rec = 1 := by
        rw [optSplittingRatio_def]
        exact ite_eq_right hcond
      rw [hρ_opt, noiseFactorS_one]
      positivity
  have hlog_le := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hS_opt_pos hS_ρ_pos).mpr hS_opt_le
  linarith [hbound, hlog_le]

/-- **Remark 2 (Uniqueness of Identical Optimal Splitting Ratios Under Proportional Combining,
`Section IV`, `\eqref{equ:optcoe}`, `journal_wanchun.tex:355–363`)**:
when `\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2`, `\sum_{k=1}^K \beta_k > 0`, and all
weights `w_k` are nonzero, a splitting vector `\boldsymbol{\rho} \in (0, 1)^K` attains the
proportional-combining optimum if and only if `\rho_k = \rho^* = \Upsilon` for every antenna `k`. -/
theorem remark2_proportional_combining_opt_iff {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ}
    {hAbs ρ w : Fin K → ℝ} (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k < 1)
    (hh : ∀ k, 0 < hAbs k) (hcα : c_α ≠ 0) (hcβ : c_β ≠ 0) (hw : ∀ k, w k ≠ 0)
    (hB : 0 < sumBeta (fun k ↦ c_β * w k)) :
    approxMI P σ_A σ_cov σ_rec hAbs ρ (fun k ↦ c_α * w k) (fun k ↦ c_β * w k) =
        Real.logb 2 P -
          (1 / 2 : ℝ) *
            Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec)) +
          gCombiningGain hAbs (fun k ↦ c_β * w k) ↔
      ∀ k, ρ k = optSplittingRatio σ_A σ_cov σ_rec := by
  have hW : 0 < ∑ k : Fin K, (c_β * w k) ^ 2 / hAbs k ^ 2 := prop_comb_W_pos hh hB.ne'
  refine ⟨fun heq ↦ ?_, fun hρ_all ↦ ?_⟩
  · set β : Fin K → ℝ := fun k ↦ c_β * w k
    set x : Fin K → ℝ := fun k ↦ β k / (sumBeta β * hAbs k)
    set Sw : ℝ := ∑ k : Fin K, x k ^ 2
    set Uw : ℝ := ∑ k : Fin K, x k ^ 2 / ρ k
    set ρ_bar : ℝ := Sw / Uw
    obtain ⟨hρb0, hρb1, hbound, hcs_eq⟩ :=
      prop_comb_reduction hP hA hcov hrec hρ0 hρ1 hh hcα hcβ hB rfl
    obtain ⟨⟨hu0, hu1⟩, _⟩ := upsilonRoot_mem_Ioo_and_phiRoot_gt_one hA hcov hrec hcond
    have hS_opt_pos : 0 < noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec) := by
      rw [optSplittingRatio_eq_upsilon hcond]
      exact noiseFactorS_pos hA hcov hrec hu0 hu1
    have hS_ρ_pos : 0 < noiseFactorS σ_A σ_cov σ_rec ρ_bar :=
      noiseFactorS_pos hA hcov hrec hρb0 hρb1
    have hS_le :
        noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec) ≤
          noiseFactorS σ_A σ_cov σ_rec ρ_bar := by
      rw [optSplittingRatio_eq_upsilon hcond]
      exact noiseFactorS_upsilon_le hA hcov hrec hcond hρb0 hρb1
    have hlog_le := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hS_opt_pos hS_ρ_pos).mpr hS_le
    have hlog_eq :
        Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec)) =
          Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec ρ_bar) := by
      linarith [heq, hbound, hlog_le]
    have heq_bar :
        approxMI P σ_A σ_cov σ_rec hAbs ρ (fun k ↦ c_α * w k) (fun k ↦ c_β * w k) =
          Real.logb 2 P - (1 / 2 : ℝ) * Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec ρ_bar) +
            gCombiningGain hAbs (fun k ↦ c_β * w k) := by
      linarith [heq, hlog_eq]
    have hS_eq :
        noiseFactorS σ_A σ_cov σ_rec (upsilonRoot σ_A σ_cov σ_rec) =
          noiseFactorS σ_A σ_cov σ_rec ρ_bar := by
      rw [← optSplittingRatio_eq_upsilon hcond]
      exact Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2) hS_opt_pos hS_ρ_pos hlog_eq
    have hρb_eq : ρ_bar = upsilonRoot σ_A σ_cov σ_rec :=
      (noiseFactorS_upsilon_eq_iff hA hcov hrec hcond hρb0 hρb1).mp hS_eq
    have hcs := hcs_eq heq_bar
    have hx_ne : ∀ k, x k ≠ 0 := fun k ↦
      div_ne_zero (mul_ne_zero hcβ (hw k)) (mul_ne_zero hB.ne' (hh k).ne')
    have hρ_const : ∀ i j : Fin K, ρ i = ρ j := by
      intro i j
      have hij := hcs i j
      have hsi : Real.sqrt (ρ i) ≠ 0 := (Real.sqrt_pos.mpr (hρ0 i)).ne'
      have hsj : Real.sqrt (ρ j) ≠ 0 := (Real.sqrt_pos.mpr (hρ0 j)).ne'
      have hxy : x i * x j ≠ 0 := mul_ne_zero (hx_ne i) (hx_ne j)
      have hsq_eq : Real.sqrt (ρ j) ^ 2 = Real.sqrt (ρ i) ^ 2 := by
        have hsqrt_eq : Real.sqrt (ρ j) = Real.sqrt (ρ i) := by
          have h1 :
              (x i * x j) * (Real.sqrt (ρ j) / Real.sqrt (ρ i)) =
                (x i * x j) * (Real.sqrt (ρ i) / Real.sqrt (ρ j)) := by
            calc
              (x i * x j) * (Real.sqrt (ρ j) / Real.sqrt (ρ i))
                = (x i / Real.sqrt (ρ i)) * (x j * Real.sqrt (ρ j)) := by ring
              _ = (x j / Real.sqrt (ρ j)) * (x i * Real.sqrt (ρ i)) := hij
              _ = (x i * x j) * (Real.sqrt (ρ i) / Real.sqrt (ρ j)) := by ring
          have h2 := mul_left_cancel₀ hxy h1
          rw [div_eq_div_iff hsi hsj] at h2
          nlinarith [Real.sqrt_pos.mpr (hρ0 i), Real.sqrt_pos.mpr (hρ0 j)]
        rw [hsqrt_eq]
      rw [Real.sq_sqrt (hρ0 j).le, Real.sq_sqrt (hρ0 i).le] at hsq_eq
      exact hsq_eq.symm
    intro k
    have hUw_eq : Uw = Sw / ρ k := by
      calc
        Uw = ∑ j : Fin K, x j ^ 2 / ρ j := rfl
        _ = ∑ j : Fin K, x j ^ 2 / ρ k := Finset.sum_congr rfl fun j _ ↦ by rw [hρ_const j k]
        _ = Sw / ρ k := (Finset.sum_div _ _ _).symm
    have hSw_ne : Sw ≠ 0 :=
      (lt_of_lt_of_le (sq_pos_of_ne_zero (hx_ne k))
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ k))).ne'
    have hρk_eq : ρ k = ρ_bar := by
      dsimp only [ρ_bar]
      rw [hUw_eq]
      field_simp [hSw_ne, (hρ0 k).ne']
    rw [hρk_eq, optSplittingRatio_eq_upsilon hcond, hρb_eq]
  · have hρ_fun : ρ = fun _ ↦ optSplittingRatio σ_A σ_cov σ_rec := funext hρ_all
    rw [hρ_fun]
    exact remark2_proportional_combining_mi hP hA hcov hrec hcond hh hcα hcβ hB hW

/-- **Remark 2 (Boundary Attainment Under Proportional Combining, `Section IV`,
`\eqref{equ:optcoe}`, `journal_wanchun.tex:355–363`)**:
when `\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2` (`\rho^* = 1`) and
`\sum_{k=1}^K \beta_k > 0`, the uniform splitting MI under proportional combining converges as
`\rho \to 1^-` to the optimal boundary value
`\log_2 P - \frac{1}{2}\log_2(s(1)) + g(\beta_1,\dots,\beta_K)`. -/
theorem remark2_proportional_combining_tendsto_of_le {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ}
    {hAbs w : Fin K → ℝ} (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hcond : σ_cov ^ 2 ≤ 4 * σ_rec ^ 2) (hh : ∀ k, 0 < hAbs k) (hcα : c_α ≠ 0) (hcβ : c_β ≠ 0)
    (hB : 0 < sumBeta (fun k ↦ c_β * w k)) :
    Tendsto
      (fun ρ : ℝ ↦
        approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun k ↦ c_α * w k) (fun k ↦ c_β * w k))
      (𝓝[<] 1)
      (nhds
        (Real.logb 2 P -
          (1 / 2 : ℝ) *
            Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec)) +
          gCombiningGain hAbs (fun k ↦ c_β * w k))) := by
  have hW : 0 < ∑ k : Fin K, (c_β * w k) ^ 2 / hAbs k ^ 2 := prop_comb_W_pos hh hB.ne'
  have hρ_opt : optSplittingRatio σ_A σ_cov σ_rec = 1 := by
    rw [optSplittingRatio_def]
    exact ite_eq_right (not_lt.mpr hcond)
  have h_ev :
      (fun ρ : ℝ ↦
          approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun k ↦ c_α * w k) (fun k ↦ c_β * w k)) =ᶠ[
          𝓝[<] 1]
        fun ρ : ℝ ↦
          Real.logb 2 P - (1 / 2 : ℝ) * Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec ρ) +
            gCombiningGain hAbs (fun k ↦ c_β * w k) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with ρ hρ
    have hα_rel : (fun k ↦ c_α * w k) = fun k ↦ (c_α / c_β) * (c_β * w k) := by
      ext k; field_simp [hcβ]
    rw [hα_rel, approxMI_uniform_rho_proportional hP hA hcov hrec hρ.1 hρ.2 hh
      (div_ne_zero hcα hcβ) hB hW]
  rw [tendsto_congr' h_ev, hρ_opt, noiseFactorS_one]
  have hS1_pos : (0 : ℝ) < (σ_cov ^ 2 + σ_A ^ 2) ^ 2 := by positivity
  have hcont : ContinuousAt (fun x : ℝ ↦ Real.logb 2 x) ((σ_cov ^ 2 + σ_A ^ 2) ^ 2) := by
    simp only [Real.logb]
    exact (Real.continuousAt_log hS1_pos.ne').div_const _
  exact (tendsto_const_nhds.sub
    (tendsto_const_nhds.mul (hcont.tendsto.comp (tendsto_noiseFactorS_nhdsLT_one hcov hrec)))).add
    tendsto_const_nhds

end Papers.arxiv_2303_04321
