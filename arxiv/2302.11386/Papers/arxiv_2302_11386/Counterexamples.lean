module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaohe Luo, Warren B. Powell, "Entropy Minimization for Optimization of Expensive, Unimodal
Functions", arXiv:2302.11386, https://arxiv.org/abs/2302.11386. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2302_11386.TheoryBounds

import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section 4 Counterexamples on Genuine Gaussian Unimodal Families

Compiling counterexamples on genuine 3-curve strictly unimodal Gaussian quadratic families over
`[0, 1]` demonstrating two statement discrepancies in Section 4 of Xiaohe Luo and Warren B. Powell
(`arXiv:2302.11386v1`):
1. Inequality between the two displayed expressions for perfect mutual information in Definition 4.2
   (lines 460–464 of `main.tex`), `perfectMIPost` vs `perfectMICond`.
2. Failure of clamping `perfectMICond` at `0` in Corollary 4.2.1 (lines 532–539 of `main.tex`),
   where `perfectMICond` at the SBES maximizer is strictly negative even when `predictiveMI > 0`
   and all standing assumptions hold.

## Main declarations

* `exists_perfectMIPost_ne_perfectMICond`
* `exists_perfectMICond_sbes_neg`

## Source correspondence

Counterexamples for Section 4 (Theory) of `main.tex` (`arXiv:2302.11386v1`):
* Definition 4.2 (lines 460–464): `exists_perfectMIPost_ne_perfectMICond`.
* Corollary 4.2.1 (lines 532–539): `exists_perfectMICond_sbes_neg`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2302_11386

private noncomputable def unitQuadCenters (k : Fin 3) : ℝ := ((k : ℝ) + 1) / 4

private noncomputable def unitQuadCurves (k : Fin 3) (x : ℝ) : ℝ :=
  1 - (x - unitQuadCenters k) ^ 2

private lemma unitQuadCenters_mem_Icc (k : Fin 3) : unitQuadCenters k ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases k <;> simp [unitQuadCenters] <;> norm_num

private lemma injective_unitQuadCenters : Function.Injective unitQuadCenters := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp [unitQuadCenters] at hij ⊢ <;> norm_num at hij

private lemma isStrictUnimodalOn_unitQuadCurves (k : Fin 3) :
    IsStrictUnimodalOn (unitQuadCurves k) (Set.Icc 0 1) (unitQuadCenters k) := by
  rw [isStrictUnimodalOn_iff]
  refine ⟨unitQuadCenters_mem_Icc k, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩ <;>
    dsimp only [unitQuadCurves]
  · have := Set.mem_Iic.mp hy.2; have := Set.mem_Iic.mp hx.2; nlinarith
  · have := Set.mem_Ici.mp hx.2; have := Set.mem_Ici.mp hy.2; nlinarith

private lemma unitQuad_kernel_symm_sum :
    (gaussianComparisonKernel unitQuadCurves 1 (1 / 4) (3 / 4) 0 true).toReal +
      (gaussianComparisonKernel unitQuadCurves 1 (1 / 4) (3 / 4) 2 true).toReal = 1 := by
  rw [toReal_gaussianComparisonKernel_true, toReal_gaussianComparisonKernel_true,
    max_eq_right (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4),
    min_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)]
  have h0 : (unitQuadCurves 0 (3 / 4) - unitQuadCurves 0 (1 / 4)) / (√2 * 1) =
      -(1 / (4 * √2)) := by dsimp [unitQuadCurves, unitQuadCenters]; ring
  have h2 : (unitQuadCurves 2 (3 / 4) - unitQuadCurves 2 (1 / 4)) / (√2 * 1) =
      1 / (4 * √2) := by dsimp [unitQuadCurves, unitQuadCenters]; ring
  rw [h0, h2, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]; ring

private lemma unitQuad_kernel_mid :
    (gaussianComparisonKernel unitQuadCurves 1 (1 / 4) (3 / 4) 1 true).toReal = 1 / 2 := by
  rw [toReal_gaussianComparisonKernel_true, max_eq_right (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4),
    min_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)]
  have h1 : (unitQuadCurves 1 (3 / 4) - unitQuadCurves 1 (1 / 4)) / (√2 * 1) = 0 := by
    dsimp [unitQuadCurves, unitQuadCenters]; ring
  rw [h1]; exact TauCeti.Probability.cdf_gaussianReal_self 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)

private lemma unitQuad_pmi_pos {pTheta : PMF (Fin 3)} (hp0 : pTheta 0 ≠ 0) (hp2 : pTheta 2 ≠ 0) :
    0 < predictiveMI pTheta (gaussianComparisonKernel unitQuadCurves 1 (1 / 4) (3 / 4)) := by
  have hx0 : unitQuadCenters 0 = 1 / 4 := by norm_num [unitQuadCenters]
  have hx2 : unitQuadCenters 2 = 3 / 4 := by norm_num [unitQuadCenters]
  have hpos := predictiveMI_gaussianComparisonKernel_pos_of_strictUnimodal
    (pTheta := pTheta) (i := 0) (j := 2) zero_lt_one (isStrictUnimodalOn_unitQuadCurves 0)
    (isStrictUnimodalOn_unitQuadCurves 2) (by norm_num [unitQuadCenters]) hp0 hp2
  rwa [hx0, hx2] at hpos

/-- On a 3-curve strictly unimodal quadratic family on `[0, 1]` satisfying all standing assumptions
with uniform prior `PMF.uniformFintype (Fin 3)` and Gaussian noise `σ = 1`, `perfectMIPost` and
`perfectMICond` take distinct values (`perfectMICond = 0 < perfectMIPost`). -/
theorem exists_perfectMIPost_ne_perfectMICond :
    ∃ (xStar : Fin 3 → ℝ) (fFam : Fin 3 → ℝ → ℝ) (q : ℝ → Fin 3) (part : Fin 3 → Set ℝ)
      (h z : ℝ),
      (∀ k, IsStrictUnimodalOn (fFam k) (Set.Icc 0 1) (xStar k)) ∧
      IsQuantizerPartition xStar (Set.Icc 0 1) q part ∧
      h ∈ Set.Icc (0 : ℝ) 1 ∧ z ∈ Set.Icc (0 : ℝ) 1 ∧
      perfectMICond (PMF.uniformFintype (Fin 3)) 1 (gaussianComparisonKernel fFam 1 h z) = 0 ∧
      0 < perfectMIPost (PMF.uniformFintype (Fin 3)) 1 (gaussianComparisonKernel fFam 1 h z) ∧
      perfectMIPost (PMF.uniformFintype (Fin 3)) 1 (gaussianComparisonKernel fFam 1 h z) ≠
        perfectMICond (PMF.uniformFintype (Fin 3)) 1 (gaussianComparisonKernel fFam 1 h z) := by
  obtain ⟨q, part, hqp⟩ := exists_quantizerPartition_of_injective
    unitQuadCenters_mem_Icc injective_unitQuadCenters
  let pTheta : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
  let obs := gaussianComparisonKernel unitQuadCurves 1 (1 / 4) (3 / 4)
  have hp_apply : ∀ k : Fin 3, (pTheta k).toReal = 1 / 3 := fun k ↦ by simp [pTheta]
  have hq02 : (obs 0 true).toReal + (obs 2 true).toReal = 1 := unitQuad_kernel_symm_sum
  have hq1 : (obs 1 true).toReal = 1 / 2 := unitQuad_kernel_mid
  have hqbar : (∑ k : Fin 3, (pTheta k).toReal * (obs k true).toReal) = 1 / 2 := by
    rw [Fin.sum_univ_three, hp_apply 0, hp_apply 1, hp_apply 2, hq1]; linarith
  have hcond0 : perfectMICond pTheta 1 obs = 0 := by
    rw [perfectMICond_eq_binEntropy_sub, hqbar, hq1, sub_self, zero_div]
  have hpost_eq : perfectMIPost pTheta 1 obs = predictiveMI pTheta obs := by
    have h1f : (obs 1 false).toReal = 1 / 2 := by
      have hs := PMF.sum_toReal_eq_one (obs 1); rw [Fintype.sum_bool, hq1] at hs; linarith
    have h02f : (obs 0 false).toReal + (obs 2 false).toReal = 1 := by
      have hs0 := PMF.sum_toReal_eq_one (obs 0); have hs2 := PMF.sum_toReal_eq_one (obs 2)
      rw [Fintype.sum_bool] at hs0 hs2; linarith
    rw [perfectMIPost_def, predictiveMI_eq_posteriorEntropy_sub]; congr 2
    simp_rw [Fintype.sum_bool, Fin.sum_univ_three]
    rw [hp_apply 0, hp_apply 1, hp_apply 2, hq1, h1f]
    set ht := InformationTheory.pmfShannonEntropyReal (sbesBayesPosteriorPMF pTheta obs true)
    set hf := InformationTheory.pmfShannonEntropyReal (sbesBayesPosteriorPMF pTheta obs false)
    calc 1 / 2 * ht + 1 / 2 * hf
        = (1 / 3) * (((obs 0 true).toReal + (obs 2 true).toReal) * ht + (1 / 2) * ht) +
            (1 / 3) * (((obs 0 false).toReal + (obs 2 false).toReal) * hf + (1 / 2) * hf) := by
          rw [hq02, h02f]; ring
      _ = 1 / 3 * ((obs 0 true).toReal * ht + (obs 0 false).toReal * hf) +
            1 / 3 * (1 / 2 * ht + 1 / 2 * hf) +
            1 / 3 * ((obs 2 true).toReal * ht + (obs 2 false).toReal * hf) := by ring
  have hpost_pos : 0 < perfectMIPost pTheta 1 obs :=
    hpost_eq ▸ unitQuad_pmi_pos (by simp [pTheta]) (by simp [pTheta])
  exact ⟨unitQuadCenters, unitQuadCurves, q, part, 1 / 4, 3 / 4,
    isStrictUnimodalOn_unitQuadCurves, hqp, by norm_num, by norm_num, hcond0, hpost_pos,
    by linarith⟩

/-- Counterexample on genuine Gaussian unimodal carriers to clamping `perfectMICond` at `0`: there
exist a 3-curve strictly unimodal quadratic family on `[0, 1]` with quantizer partition, a
Bayesian-updated belief `pTheta` (from `uniformBelief (Fin 3)` at `z = 0`, `y = 2`, `σ = 1`), true
index `kStar = 1`, and a finite action set `S ⊆ [0, 1] × [0, 1]` such that SBES maximizes
`predictiveMI` with `0 < predictiveMI`, yet `perfectMICond` at `aSBES` is strictly negative while
`max (perfectMICond ... aOpt - 4 * √(2 * klDivBase2 ...)) 0 = 0`. -/
theorem exists_perfectMICond_sbes_neg :
    ∃ (xStar : Fin 3 → ℝ) (fFam : Fin 3 → ℝ → ℝ) (q : ℝ → Fin 3) (part : Fin 3 → Set ℝ)
      (pTheta : PMF (Fin 3)) (S : Set (ℝ × ℝ)) (aOpt aSBES : ℝ × ℝ),
      (∀ k, IsStrictUnimodalOn (fFam k) (Set.Icc 0 1) (xStar k)) ∧
      IsQuantizerPartition xStar (Set.Icc 0 1) q part ∧
      (∀ k, pTheta k ≠ 0) ∧
      (∀ a ∈ S, a.1 ∈ Set.Icc (0 : ℝ) 1 ∧ a.2 ∈ Set.Icc (0 : ℝ) 1) ∧
      aOpt ∈ S ∧ aSBES ∈ S ∧
      IsMaxOn (fun a : ℝ × ℝ ↦ perfectMICond pTheta 1
        (gaussianComparisonKernel fFam 1 a.1 a.2)) S aOpt ∧
      IsMaxOn (fun a : ℝ × ℝ ↦ predictiveMI pTheta
        (gaussianComparisonKernel fFam 1 a.1 a.2)) S aSBES ∧
      0 < predictiveMI pTheta (gaussianComparisonKernel fFam 1 aSBES.1 aSBES.2) ∧
      perfectMICond pTheta 1 (gaussianComparisonKernel fFam 1 aSBES.1 aSBES.2) <
        max (perfectMICond pTheta 1 (gaussianComparisonKernel fFam 1 aOpt.1 aOpt.2) -
          4 * Real.sqrt (2 * klDivBase2 (PMF.pure 1).toMeasure pTheta.toMeasure)) 0 := by
  obtain ⟨q, part, hqp⟩ := exists_quantizerPartition_of_injective
    unitQuadCenters_mem_Icc injective_unitQuadCenters
  let w : Fin 3 → ℝ := bayesUpdateWeights (uniformBelief (Fin 3)) unitQuadCurves 1 0 2
  have hw_pos : ∀ k : Fin 3, 0 < w k := fun k ↦
    bayesUpdateWeights_pos zero_lt_one (fun j ↦ (uniformBelief_pos (Fin 3) j).le)
      (uniformBelief_pos (Fin 3) k)
  have hw_sum : ∑ k : Fin 3, w k = 1 :=
    sum_bayesUpdateWeights zero_lt_one (fun j ↦ (uniformBelief_pos (Fin 3) j).le)
      ⟨0, uniformBelief_pos (Fin 3) 0⟩
  let pTheta : PMF (Fin 3) := PMF.ofFintype (fun k ↦ ENNReal.ofReal (w k)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ (hw_pos k).le, hw_sum, ENNReal.ofReal_one])
  have hp_ne : ∀ k : Fin 3, pTheta k ≠ 0 := fun k ↦
    (ENNReal.ofReal_pos.mpr (hw_pos k)).ne'
  have hp_real : ∀ k : Fin 3, (pTheta k).toReal = w k := fun k ↦
    ENNReal.toReal_ofReal (hw_pos k).le
  have hw2_lt_w0 : w 2 < w 0 := by
    rw [show w 2 = bayesUpdateWeights (uniformBelief (Fin 3)) unitQuadCurves 1 0 2 2 from rfl,
      show w 0 = bayesUpdateWeights (uniformBelief (Fin 3)) unitQuadCurves 1 0 2 0 from rfl,
      bayesUpdateWeights_def, bayesUpdateWeights_def]
    refine div_lt_div_of_pos_right ?_ (bayesUpdateDenom_pos zero_lt_one
      (fun j ↦ (uniformBelief_pos (Fin 3) j).le) ⟨0, uniformBelief_pos (Fin 3) 0⟩)
    rw [uniformBelief_apply, uniformBelief_apply]
    refine mul_lt_mul_of_pos_right ?_ (by positivity)
    rw [gaussianPDFReal_def (unitQuadCurves 2 0) ⟨1 ^ 2, sq_nonneg 1⟩,
      gaussianPDFReal_def (unitQuadCurves 0 0) ⟨1 ^ 2, sq_nonneg 1⟩]
    change (√(2 * Real.pi * ((1 : ℝ) ^ 2)))⁻¹ *
        Real.exp (-(2 - unitQuadCurves 2 0) ^ 2 / (2 * ((1 : ℝ) ^ 2))) <
      (√(2 * Real.pi * ((1 : ℝ) ^ 2)))⁻¹ *
        Real.exp (-(2 - unitQuadCurves 0 0) ^ 2 / (2 * ((1 : ℝ) ^ 2)))
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
    have hf0 : unitQuadCurves 0 0 = 15 / 16 := by norm_num [unitQuadCurves, unitQuadCenters]
    have hf2 : unitQuadCurves 2 0 = 7 / 16 := by norm_num [unitQuadCurves, unitQuadCenters]
    rw [hf0, hf2]; norm_num
  let a₁ : ℝ × ℝ := (1 / 4, 3 / 4)
  let a₂ : ℝ × ℝ := (1 / 2, 1 / 2)
  let S : Set (ℝ × ℝ) := {a₁, a₂}
  have hS_mem : ∀ a ∈ S, a.1 ∈ Set.Icc (0 : ℝ) 1 ∧ a.2 ∈ Set.Icc (0 : ℝ) 1 := by
    rintro a (rfl | rfl) <;> dsimp [a₁, a₂] <;> constructor <;> norm_num
  have hq_diag : ∀ k : Fin 3,
      (gaussianComparisonKernel unitQuadCurves 1 a₂.1 a₂.2 k true).toReal = 1 / 2 := fun k ↦ by
    rw [toReal_gaussianComparisonKernel_true]; dsimp [a₂]; rw [max_self, min_self, sub_self,
      zero_div]
    exact TauCeti.Probability.cdf_gaussianReal_self 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hpmi_a₂ : predictiveMI pTheta (gaussianComparisonKernel unitQuadCurves 1 a₂.1 a₂.2) = 0 := by
    have hqbar : (∑ k : Fin 3, (pTheta k).toReal *
        (gaussianComparisonKernel unitQuadCurves 1 a₂.1 a₂.2 k true).toReal) = 1 / 2 := by
      simp_rw [hq_diag, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [predictiveMI_eq_binEntropy_sub, hqbar]
    simp_rw [hq_diag, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, sub_self, zero_div]
  have hpmi_a₁ : 0 < predictiveMI pTheta
      (gaussianComparisonKernel unitQuadCurves 1 a₁.1 a₁.2) :=
    unitQuad_pmi_pos (hp_ne 0) (hp_ne 2)
  have hperf_a₂ : perfectMICond pTheta 1
      (gaussianComparisonKernel unitQuadCurves 1 a₂.1 a₂.2) = 0 := by
    rw [perfectMICond_eq_binEntropy_sub]
    simp_rw [hq_diag, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, sub_self, zero_div]
  have hperf_a₁ : perfectMICond pTheta 1
      (gaussianComparisonKernel unitQuadCurves 1 a₁.1 a₁.2) < 0 := by
    let obs := gaussianComparisonKernel unitQuadCurves 1 (1 / 4) (3 / 4)
    have hq0_lt : (obs 0 true).toReal < 1 / 2 := by
      rw [toReal_gaussianComparisonKernel_true,
        ← TauCeti.Probability.cdf_gaussianReal_self 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
      refine TauCeti.Probability.strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) ?_
      rw [max_eq_right (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4),
        min_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)]
      have hf : unitQuadCurves 0 (3 / 4) - unitQuadCurves 0 (1 / 4) = -1 / 4 := by
        norm_num [unitQuadCurves, unitQuadCenters]
      rw [hf]
      exact div_neg_of_neg_of_pos (by norm_num)
        (mul_pos (Real.sqrt_pos.mpr zero_lt_two) zero_lt_one)
    have hq02 : (obs 0 true).toReal + (obs 2 true).toReal = 1 := unitQuad_kernel_symm_sum
    have hq1 : (obs 1 true).toReal = 1 / 2 := unitQuad_kernel_mid
    have hsum_w : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hw_sum
    have hqbar_lt : (∑ k : Fin 3, (pTheta k).toReal * (obs k true).toReal) < 1 / 2 := by
      rw [Fin.sum_univ_three, hp_real 0, hp_real 1, hp_real 2, hq1]
      have hprod_neg : (w 0 - w 2) * ((obs 0 true).toReal - 1 / 2) < 0 :=
        mul_neg_of_pos_of_neg (sub_pos.mpr hw2_lt_w0) (sub_neg.mpr hq0_lt)
      have hid : w 0 * (obs 0 true).toReal + w 1 * (1 / 2) + w 2 * (obs 2 true).toReal - 1 / 2 =
          (w 0 - w 2) * ((obs 0 true).toReal - 1 / 2) := by
        have hq2 : (obs 2 true).toReal = 1 - (obs 0 true).toReal := by linarith
        have hw1 : w 1 = 1 - w 0 - w 2 := by linarith
        rw [hq2, hw1]; ring
      linarith
    rw [perfectMICond_eq_binEntropy_sub]
    change (Real.binEntropy (∑ k : Fin 3, (pTheta k).toReal * (obs k true).toReal) -
      Real.binEntropy ((obs 1 true).toReal)) / Real.log 2 < 0
    rw [hq1, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
    refine div_neg_of_neg_of_pos (sub_neg.mpr ?_) (Real.log_pos one_lt_two)
    exact Real.binEntropy_lt_log_two.mpr (by linarith)
  have hOpt : IsMaxOn (fun a : ℝ × ℝ ↦ perfectMICond pTheta 1
      (gaussianComparisonKernel unitQuadCurves 1 a.1 a.2)) S a₂ := by
    rintro a (rfl | rfl)
    · change perfectMICond pTheta 1 (gaussianComparisonKernel unitQuadCurves 1 a₁.1 a₁.2) ≤
        perfectMICond pTheta 1 (gaussianComparisonKernel unitQuadCurves 1 a₂.1 a₂.2); linarith
    · exact le_rfl
  have hSBES : IsMaxOn (fun a : ℝ × ℝ ↦ predictiveMI pTheta
      (gaussianComparisonKernel unitQuadCurves 1 a.1 a.2)) S a₁ := by
    rintro a (rfl | rfl)
    · exact le_rfl
    · change predictiveMI pTheta (gaussianComparisonKernel unitQuadCurves 1 a₂.1 a₂.2) ≤
        predictiveMI pTheta (gaussianComparisonKernel unitQuadCurves 1 a₁.1 a₁.2); linarith
  refine ⟨unitQuadCenters, unitQuadCurves, q, part, pTheta, S, a₂, a₁,
    isStrictUnimodalOn_unitQuadCurves, hqp, hp_ne, hS_mem,
    Or.inr rfl, Or.inl rfl, hOpt, hSBES, hpmi_a₁, ?_⟩
  exact lt_of_lt_of_le hperf_a₁ (le_max_right _ _)

end Papers.arxiv_2302_11386
