module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Roy, Amit Mitra, and N K Archak,
   "On Strong Consistency and Asymptotic Normality of Least Absolute Deviation Estimators for
   2-dimensional Sinusoidal Model", arXiv:2301.03229 (v2), https://arxiv.org/abs/2301.03229.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2301_03229.AsymptoticNormality
public import Papers.arxiv_2301_03229.Model
public import Papers.arxiv_2301_03229.SmoothHessian
public import Papers.arxiv_2301_03229.StrongConsistency
public import TauCeti.MeasureTheory.Function.TendstoInDistribution

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Intended-Domain Non-Vacuity Witnesses for 2-Dimensional Sinusoidal LAD Theorems

Unconditional non-degenerate instantiations verifying all standing and local regularity hypotheses
simultaneously — and deriving the conclusions of Theorems 1, 2, 3, and 4 — on concrete
Gaussian-noise 1-component (`Simulation.tex`, `\eqref{onecomp}`) and 2-component (`Simulation.tex`,
`\eqref{2comp}`) models (`arXiv:2301.03229v2`).

## Main declarations

* `nonvacuity_one_component_gaussian`: joint hypothesis satisfaction and strong consistency +
  asymptotic normality (`theorem_1_strong_consistency_one`, `theorem_2_asymptotic_normality_one`)
  on the non-degenerate 1-component model $(A^0, B^0, \lambda^0, \mu^0) = (2.4, 1.4, 0.4, 0.6)$.
* `nonvacuity_multi_component_gaussian`: joint hypothesis satisfaction and strong consistency +
  asymptotic normality (`theorem_3_strong_consistency_multi`,
  `theorem_4_asymptotic_normality_multi`) on the non-degenerate 2-component (`p = 2`) model
  $(4.2, 3.6, 1.1, 1.9)$ and $(3.3, 2.7, 0.24, 0.36)$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2301_03229

private lemma isLADNoise_infinitePi_stdGaussian_witness :
    let Ω := ℕ × ℕ → ℝ
    let P : Measure Ω := Measure.infinitePi (fun _ : ℕ × ℕ ↦ gaussianReal 0 1)
    let ε : ℕ × ℕ → Ω → ℝ := fun ts ω ↦ ω ts
    IsLADNoise P ε (gaussianPDFReal 0 1) := by
  intro Ω P ε
  have hindep : iIndepFun ε P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ × ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hmeas : ∀ t s, Measurable (ε (t, s)) := fun t s ↦ measurable_pi_apply (t, s)
  have hmap : ∀ t s, P.map (ε (t, s)) = gaussianReal 0 1 := fun t s ↦
    Measure.infinitePi_map_eval (fun _ : ℕ × ℕ ↦ gaussianReal 0 1) (t, s)
  have hid : ∀ t s, IdentDistrib (ε (t, s)) (ε (1, 1)) P P := fun t s ↦
    ⟨(hmeas t s).aemeasurable, (hmeas 1 1).aemeasurable, by rw [hmap t s, hmap 1 1]⟩
  have hcont : Continuous (gaussianPDFReal 0 1) := by
    have heq : gaussianPDFReal 0 1 =
        fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
      funext TauCeti.Probability.gaussianPDFReal_zero_one
    rw [heq]; fun_prop
  have hnonneg : ∀ x, 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1
  have hdens : P.map (ε (1, 1)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
    rw [hmap 1 1, gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl
  have hcdf0 : cdf (P.map (ε (1, 1))) 0 = 1 / 2 := by
    rw [hmap 1 1]; exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hcdflt : ∀ x < 0, cdf (P.map (ε (1, 1))) x < 1 / 2 := fun x hx ↦ by
    rw [hmap 1 1, ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hx
  have hcdfgt : ∀ x > 0, 1 / 2 < cdf (P.map (ε (1, 1))) x := fun x hx ↦ by
    rw [hmap 1 1, ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hx
  have hderiv : ∃ g' : ℝ → ℝ, (∀ x, HasDerivAt (gaussianPDFReal 0 1) (g' x) x) ∧
      BddAbove (Set.range (fun x ↦ |g' x|)) := by
    refine ⟨fun x ↦ -(x - 0) / ((1 : ℝ≥0) : ℝ) * gaussianPDFReal 0 1 x,
      fun x ↦ TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x,
      (Real.sqrt (2 * Real.pi))⁻¹, Set.forall_mem_range.mpr fun x ↦ ?_⟩
    dsimp only
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, sub_zero, NNReal.coe_one, div_one]
    have hexp_ge : 1 + x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
      simpa [add_comm] using Real.add_one_le_exp (x ^ 2 / 2)
    have hlin : |x| ≤ 1 + x ^ 2 / 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
    have hprod : |x| * Real.exp (-(x ^ 2 / 2)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).mpr (hlin.trans hexp_ge)
    have hconst_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hconst_nn, abs_of_pos (Real.exp_pos _)]
    calc |x| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-(x ^ 2 / 2))) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := mul_le_mul_of_nonneg_left hprod hconst_nn
      _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _
  have hmemLp : MemLp (ε (1, 1)) 2 P := by
    refine (memLp_map_measure_iff aestronglyMeasurable_id (hmeas 1 1).aemeasurable).mp ?_
    rw [hmap 1 1]
    exact memLp_id_gaussianReal 2
  exact ⟨hindep, hmeas, hid, hcont, hnonneg, hdens, hcdf0, hcdflt, hcdfgt, hderiv, hmemLp⟩

/-- Unconditional intended-domain non-vacuity witness for **Theorem 1**
(`theorem_1_strong_consistency_one`) and **Theorem 2** (`theorem_2_asymptotic_normality_one`) on
the 1-component Gaussian model from `Simulation.tex` (`\eqref{onecomp}`):
$A^0 = 2.4$, $B^0 = 1.4$, $\lambda^0 = 0.4$, $\mu^0 = 0.6$, $K = [-5, 5]$, and i.i.d.
$\mathcal{N}(0, 1)$ noise. -/
theorem nonvacuity_one_component_gaussian :
    let Ω := ℕ × ℕ → ℝ
    let P : Measure Ω := Measure.infinitePi (fun _ : ℕ × ℕ ↦ gaussianReal 0 1)
    let ε : ℕ × ℕ → Ω → ℝ := fun ts ω ↦ ω ts
    let K : Set ℝ := Set.Icc (-5 : ℝ) 5
    let θ₀ : ParamOne := WithLp.toLp 2 ![2.4, 1.4, 0.4, 0.6]
    let cov₀ : Matrix (Fin 4) (Fin 4) ℝ :=
      (4 * gaussianPDFReal 0 1 0 ^ 2)⁻¹ • (infoBlock (ampA₁ θ₀) (ampB₁ θ₀))⁻¹
    IsInteriorParamOne K θ₀ ∧
      (ampA₁ θ₀, ampB₁ θ₀) ≠ (0, 0) ∧
      (infoBlock (ampA₁ θ₀) (ampB₁ θ₀)).PosDef ∧
      IsLADNoise P ε (gaussianPDFReal 0 1) ∧
      0 < gaussianPDFReal 0 1 0 ∧
      ∃ θ_hat : ℕ → ℕ → Ω → ParamOne,
        (∀ T S, Measurable (θ_hat T S)) ∧
        (∀ T S ω, θ_hat T S ω ∈ paramBoxOne K ∧
          IsMinOn (ladObjectiveOne (observedSignal (oneBlockEquiv.symm θ₀) ε) T S ω)
            (paramBoxOne K) (θ_hat T S ω)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun q : ℕ × ℕ ↦ θ_hat q.1 q.2 ω) (atTop ×ˢ atTop) (𝓝 θ₀)) ∧
        TendstoInDistribution
          (fun q : ℕ × ℕ ↦ fun ω ↦
            (WithLp.toLp 2
              ![Real.sqrt ((q.1 : ℝ) * q.2) * (ampA₁ (θ_hat q.1 q.2 ω) - ampA₁ θ₀),
                Real.sqrt ((q.1 : ℝ) * q.2) * (ampB₁ (θ_hat q.1 q.2 ω) - ampB₁ θ₀),
                ((q.1 : ℝ) ^ ((3 : ℝ) / 2) * (q.2 : ℝ) ^ ((1 : ℝ) / 2)) *
                  (freqL₁ (θ_hat q.1 q.2 ω) - freqL₁ θ₀),
                ((q.2 : ℝ) ^ ((3 : ℝ) / 2) * (q.1 : ℝ) ^ ((1 : ℝ) / 2)) *
                  (freqM₁ (θ_hat q.1 q.2 ω) - freqM₁ θ₀)] : ParamOne))
          (atTop ×ˢ atTop) (id : ParamOne →
            ParamOne) (fun _ ↦ P) (multivariateGaussian 0 cov₀) := by
  intro Ω P ε K θ₀ cov₀
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hint : IsInteriorParamOne K θ₀ := by
    refine ⟨isCompact_Icc, mem_interior_paramBoxOne_iff.mpr ?_⟩
    simp only [θ₀, K, ampA₁_eq, ampB₁_eq, freqL₁_eq, freqM₁_eq, interior_Icc, Set.mem_Ioo,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by linarith⟩, ⟨by norm_num, by linarith⟩⟩
  have hAB : (ampA₁ θ₀, ampB₁ θ₀) ≠ (0, 0) := by
    intro h
    have hf := congrArg Prod.fst h
    simp only [θ₀, ampA₁_eq, Matrix.cons_val_zero] at hf
    norm_num at hf
  have hpd : (infoBlock (ampA₁ θ₀) (ampB₁ θ₀)).PosDef := posDef_infoBlock hAB
  have hnoise : IsLADNoise P ε (gaussianPDFReal 0 1) := isLADNoise_infinitePi_stdGaussian_witness
  have hg0 : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have hy_meas : ∀ t s, Measurable (observedSignal (oneBlockEquiv.symm θ₀) ε t s) := fun t s ↦
    measurable_const.add (hnoise.measurable t s)
  have hbox_ne : (paramBoxOne K).Nonempty := nonempty_paramBoxOne ⟨0, by norm_num [K]⟩
  obtain ⟨θ_hat, hmeas, hmin⟩ :=
    exists_measurable_ladMinimizerOne hy_meas hbox_ne (isCompact_paramBoxOne isCompact_Icc)
  have hsc := theorem_1_strong_consistency_one hnoise hint hAB hmin
  have han := theorem_2_asymptotic_normality_one hint hAB hnoise hg0 hmeas hmin
    (HasLaw.id : HasLaw (id : ParamOne → ParamOne) (multivariateGaussian 0 cov₀)
      (multivariateGaussian 0 cov₀))
  exact ⟨hint, hAB, hpd, hnoise, hg0, θ_hat, hmeas, hmin, hsc, han⟩

/-- Unconditional intended-domain non-vacuity witness for **Theorem 3**
(`theorem_3_strong_consistency_multi`) and **Theorem 4** (`theorem_4_asymptotic_normality_multi`)
on the non-degenerate 2-component (`p = 2`) Gaussian model from `Simulation.tex` (`\eqref{2comp}`):
$(A_1^0, B_1^0, \lambda_1^0, \mu_1^0) = (4.2, 3.6, 1.1, 1.9)$,
$(A_2^0, B_2^0, \lambda_2^0, \mu_2^0) = (3.3, 2.7, 0.24, 0.36)$, $K = [-10, 10]$, and i.i.d.
$\mathcal{N}(0, 1)$ noise. -/
theorem nonvacuity_multi_component_gaussian :
    let Ω := ℕ × ℕ → ℝ
    let P : Measure Ω := Measure.infinitePi (fun _ : ℕ × ℕ ↦ gaussianReal 0 1)
    let ε : ℕ × ℕ → Ω → ℝ := fun ts ω ↦ ω ts
    let K : Set ℝ := Set.Icc (-10 : ℝ) 10
    let θ₀ : Param 2 := WithLp.toLp 2 (fun x : Fin 2 × Fin 4 ↦ match x.1, x.2 with
      | 0, 0 => 4.2 | 0, 1 => 3.6 | 0, 2 => 1.1 | 0, 3 => 1.9
      | 1, 0 => 3.3 | 1, 1 => 2.7 | 1, 2 => 0.24 | 1, 3 => 0.36)
    let cov₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ :=
      (4 * gaussianPDFReal 0 1 0 ^ 2)⁻¹ • (infoMatrix θ₀)⁻¹
    Nontrivial (Fin 2) ∧
      IsInteriorParam K θ₀ ∧
      IsIdentifiableMultiParam θ₀ ∧
      (infoMatrix θ₀).PosDef ∧
      IsLADNoise P ε (gaussianPDFReal 0 1) ∧
      0 < gaussianPDFReal 0 1 0 ∧
      ∃ θ_hat : ℕ → ℕ → Ω → Param 2,
        (∀ T S, Measurable (θ_hat T S)) ∧
        (∀ T S ω, θ_hat T S ω ∈ paramBox K 2 ∧
          IsMinOn (ladObjective (observedSignal θ₀ ε) T S ω) (paramBox K 2) (θ_hat T S ω)) ∧
        (∀ᵐ ω ∂P, Tendsto
          (fun q : ℕ × ℕ ↦ permuteParam (alignPerm θ₀ (θ_hat q.1 q.2 ω)) (θ_hat q.1 q.2 ω))
          (atTop ×ˢ atTop) (𝓝 θ₀)) ∧
        TendstoInDistribution
          (fun q : ℕ × ℕ ↦ fun ω ↦
            rateScale q.1 q.2
              (permuteParam (alignPerm θ₀ (θ_hat q.1 q.2 ω)) (θ_hat q.1 q.2 ω) - θ₀))
          (atTop ×ˢ atTop) (id : Param 2 → Param 2) (fun _ ↦ P) (multivariateGaussian 0 cov₀) := by
  intro Ω P ε K θ₀ cov₀
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hint : IsInteriorParam K θ₀ := by
    refine isInteriorParam_iff_coords.mpr ⟨isCompact_Icc, fun k ↦ ?_⟩
    fin_cases k <;>
      simp only [θ₀, K, ampA_eq, ampB_eq, freqL_eq, freqM_eq, interior_Icc, Set.mem_Ioo] <;>
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
        ⟨by norm_num, by linarith⟩, ⟨by norm_num, by linarith⟩⟩
  have hid : IsIdentifiableMultiParam θ₀ := by
    refine isIdentifiableMultiParam_iff.mpr ⟨fun k ↦ ?_, fun m n hmn h ↦ ?_⟩
    · fin_cases k <;> intro h <;> have hf := congrArg Prod.fst h <;>
        simp only [θ₀, ampA_eq] at hf <;> norm_num at hf
    · fin_cases m <;> fin_cases n
      · exact hmn rfl
      · have hf := congrArg Prod.fst h; simp only [θ₀, freqL_eq] at hf; norm_num at hf
      · have hf := congrArg Prod.fst h; simp only [θ₀, freqL_eq] at hf; norm_num at hf
      · exact hmn rfl
  have hpd : (infoMatrix θ₀).PosDef := posDef_infoMatrix hid.1
  have hnoise : IsLADNoise P ε (gaussianPDFReal 0 1) := isLADNoise_infinitePi_stdGaussian_witness
  have hg0 : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have hy_meas : ∀ t s, Measurable (observedSignal θ₀ ε t s) := fun t s ↦
    measurable_const.add (hnoise.measurable t s)
  obtain ⟨θ_hat, hmeas, hmin⟩ :=
    exists_measurable_ladMinimizer_paramBox (K := K) hy_meas ⟨0, by norm_num [K]⟩ isCompact_Icc
  have hsc := theorem_3_strong_consistency_multi hnoise hint hid hmin
  have han := theorem_4_asymptotic_normality_multi hint hid hnoise hg0 hmeas hmin
    (HasLaw.id : HasLaw (id : Param 2 → Param 2) (multivariateGaussian 0 cov₀)
      (multivariateGaussian 0 cov₀))
  exact ⟨inferInstance, hint, hid, hpd, hnoise, hg0, θ_hat, hmeas, hmin, hsc, han⟩

end Papers.arxiv_2301_03229

end
