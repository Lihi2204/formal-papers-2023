module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kohdai Kuroiwa, Yuya O. Nakagawa,
   "Averaging gate approximation error and performance of Unitary Coupled Cluster ansatz in
   Pre-FTQC Era", arXiv:2301.04150, https://arxiv.org/abs/2301.04150, DOI:
   https://doi.org/10.22331/q-2025-07-21-1800. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04150.ErrorAveraging

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Variance Operator of Haar-Averaged Gate Approximation Error

Formalizes Appendix A (`\label{appendix:variance}`, `main.tex:931-955`) of Kuroiwa and Nakagawa
(`arXiv:2301.04150`).

## Main definitions

- `varianceOperatorLeft`: left-adjoint variance operator
  `𝔼_δ[(R_n(φ) A R_n(φ)ᴴ - μ)ᴴ (R_n(φ) A R_n(φ)ᴴ - μ)]` (`main.tex:944`).
- `varianceOperatorRight`: right-adjoint variance operator
  `𝔼_δ[(R_n(φ) A R_n(φ)ᴴ - μ) (R_n(φ) A R_n(φ)ᴴ - μ)ᴴ]` (`main.tex:936`).
- `depolVarianceOperator`: closed-form variance operator for depolarizing parameter `p`
  (`main.tex:948`).

## Main results

- `varianceOperatorLeft_eq_depolVarianceOperator` and
  `varianceOperatorRight_eq_depolVarianceOperator`: exact algebraic evaluation of both variance
  operators (`main.tex:945-948`).
- `depolVarianceOperator_posSemidef`: positive semidefiniteness for all `0 ≤ p ≤ 3/2`
  (covering `exactDepolProb δ ∈ [0, 4/3]` for every `δ > 0`).
- `traceNorm_varianceOperatorLeft` and `traceNorm_varianceOperatorRight`: exact trace norm
  `p ((2 - p) Tr(Aᴴ A) + (p/2 - 1) |Tr(A)|²)` (`main.tex:952`).
- `traceNorm_varianceOperatorLeft_isBigO_sq` and `traceNorm_varianceOperatorRight_isBigO_sq`:
  quadratic scaling `O(ε²)` as `ε → 0⁺` (`main.tex:952`).
-/

public section

namespace Papers.arxiv_2301_04150

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator Topology
open MeasureTheory Filter

/-- Left-adjoint variance operator (`main.tex:944`):
`𝔼_δ[(R_n(φ) A R_n(φ)ᴴ - μ)ᴴ (R_n(φ) A R_n(φ)ᴴ - μ)]` where `μ = averagedErrorChannel δ A`. -/
noncomputable def varianceOperatorLeft (δ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  haarExpect δ (fun n φ =>
    (rotGate n φ * A * (rotGate n φ)ᴴ - averagedErrorChannel δ A)ᴴ *
      (rotGate n φ * A * (rotGate n φ)ᴴ - averagedErrorChannel δ A))

/-- Right-adjoint variance operator (`main.tex:936`):
`𝔼_δ[(R_n(φ) A R_n(φ)ᴴ - μ) (R_n(φ) A R_n(φ)ᴴ - μ)ᴴ]` where `μ = averagedErrorChannel δ A`. -/
noncomputable def varianceOperatorRight (δ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  haarExpect δ (fun n φ =>
    (rotGate n φ * A * (rotGate n φ)ᴴ - averagedErrorChannel δ A) *
      (rotGate n φ * A * (rotGate n φ)ᴴ - averagedErrorChannel δ A)ᴴ)

/-- Closed-form variance operator for depolarizing probability `p` (`main.tex:948`):
`p ((1 - p) Aᴴ A - ((1 - p)/2) (Tr(Aᴴ) A + Tr(A) Aᴴ) + (Tr(Aᴴ A) - p |Tr(A)|²/2) (I/2))`. -/
noncomputable def depolVarianceOperator (p : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (p : ℂ) •
    (((1 - p : ℝ) : ℂ) • (Aᴴ * A) -
      (((1 - p) / 2 : ℝ) : ℂ) • (Aᴴ.trace • A + A.trace • Aᴴ) +
      ((Aᴴ * A).trace - ((p / 2 : ℝ) : ℂ) * ((‖A.trace‖ ^ 2 : ℝ) : ℂ)) •
        ((2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))

private theorem integrable_sphere_rotGate_conj (φ : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      rotGate n.1.ofLp φ * B * (rotGate n.1.ofLp φ)ᴴ) sphereMeasure := by
  have hdot : ∀ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      n.1.ofLp ⬝ᵥ n.1.ofLp = 1 := by
    intro n
    have hnorm : ‖n.1‖ = 1 := by simp
    have hsq := EuclideanSpace.norm_sq_eq n.1
    rw [hnorm, one_pow] at hsq
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq.symm
  have hcont_pauli : Continuous (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      TauCeti.pauli n.1.ofLp) := by
    have hfun : (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        TauCeti.pauli n.1.ofLp) =
        fun n => (n.1.ofLp 0 : ℂ) • pauliX + (n.1.ofLp 1 : ℂ) • pauliY +
          (n.1.ofLp 2 : ℂ) • pauliZ := by
      funext n
      exact pauli_eq_linear_comb n.1.ofLp
    rw [hfun]
    have hc : ∀ i : Fin 3, Continuous (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (n.1.ofLp i : ℂ)) := fun i =>
      Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)
    exact (((hc 0).smul continuous_const).add ((hc 1).smul continuous_const)).add
      ((hc 2).smul continuous_const)
  have hcont_R : Continuous (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      rotGate n.1.ofLp φ) := by
    have hfun : (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        rotGate n.1.ofLp φ) =
        fun n => (Real.cos (φ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (Complex.I * (Real.sin (φ / 2) : ℂ)) • TauCeti.pauli n.1.ofLp := by
      funext n
      exact rotGate_eq_cos_sub_sin (hdot n) φ
    rw [hfun]
    have hsm : Continuous (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (Complex.I * (Real.sin (φ / 2) : ℂ)) • TauCeti.pauli n.1.ofLp) :=
      Continuous.smul (f :=
        fun _ => Complex.I * (Real.sin (φ / 2) : ℂ)) continuous_const hcont_pauli
    exact continuous_const.sub hsm
  have hcont_Rh : Continuous (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (rotGate n.1.ofLp φ)ᴴ) := by
    have hfun : (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (rotGate n.1.ofLp φ)ᴴ) =
        fun n => (Real.cos (φ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (Complex.I * (Real.sin (φ / 2) : ℂ)) • TauCeti.pauli n.1.ofLp := by
      funext n
      rw [rotGate_conjTranspose, rotGate_eq_cos_sub_sin (hdot n)]
      simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul,
        sub_neg_eq_add]
    rw [hfun]
    have hsm : Continuous (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (Complex.I * (Real.sin (φ / 2) : ℂ)) • TauCeti.pauli n.1.ofLp) :=
      Continuous.smul (f :=
        fun _ => Complex.I * (Real.sin (φ / 2) : ℂ)) continuous_const hcont_pauli
    exact continuous_const.add hsm
  exact ((hcont_R.mul continuous_const).mul hcont_Rh).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem integrableOn_angleRegion_rotGate_conj (δ : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    IntegrableOn (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
      ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        rotGate n.1.ofLp p.1 * B * (rotGate n.1.ofLp p.1)ᴴ ∂sphereMeasure))
      (angleRegion δ) volume := by
  have hfun : (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
      ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        rotGate n.1.ofLp p.1 * B * (rotGate n.1.ofLp p.1)ᴴ ∂sphereMeasure)) =
      fun p => Real.sin (p.1 / 2) ^ 2 •
        (((Real.cos (p.1 / 2) ^ 2 : ℝ) : ℂ) • B +
          ((Real.sin (p.1 / 2) ^ 2 / 3 : ℝ) : ℂ) •
            (pauliX * B * pauliX + pauliY * B * pauliY + pauliZ * B * pauliZ)) := by
    funext p
    rw [integral_sphere_rotGate_conj]
    congr 1
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [hfun]
  have hsin : Continuous (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2) :=
    (Real.continuous_sin.comp (continuous_fst.div_const 2)).pow 2
  have hcos : Continuous (fun p : ℝ × ℝ => Real.cos (p.1 / 2) ^ 2) :=
    (Real.continuous_cos.comp (continuous_fst.div_const 2)).pow 2
  have hcont : Continuous (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 •
      (((Real.cos (p.1 / 2) ^ 2 : ℝ) : ℂ) • B +
        ((Real.sin (p.1 / 2) ^ 2 / 3 : ℝ) : ℂ) •
          (pauliX * B * pauliX + pauliY * B * pauliY + pauliZ * B * pauliZ))) :=
    hsin.smul (((Complex.continuous_ofReal.comp hcos).smul continuous_const).add
      ((Complex.continuous_ofReal.comp (hsin.div_const 3)).smul continuous_const))
  exact hcont.continuousOn.integrableOn_compact (isCompact_angleRegion δ)

private theorem integrableOn_angleRegion_const (δ : ℝ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    IntegrableOn (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
      ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, C ∂sphereMeasure))
      (angleRegion δ) volume := by
  have hcont : Continuous (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
      ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, C ∂sphereMeasure)) :=
    ((Real.continuous_sin.comp (continuous_fst.div_const 2)).pow 2).smul continuous_const
  exact hcont.continuousOn.integrableOn_compact (isCompact_angleRegion δ)

private theorem averagedErrorChannel_conjTranspose {δ : ℝ} (hδ : 0 < δ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (averagedErrorChannel δ A)ᴴ = averagedErrorChannel δ Aᴴ := by
  rw [averagedErrorChannel_eq_depolarizingChannel hδ,
    averagedErrorChannel_eq_depolarizingChannel hδ, depolarizingChannel_conjTranspose]

/-- Second-moment expansion of the left variance operator (`main.tex:945`):
`𝔼_δ[(X - μ)ᴴ (X - μ)] = 𝔼_δ[R Aᴴ A Rᴴ] - μᴴ μ`. -/
theorem varianceOperatorLeft_eq_sub {δ : ℝ} (hδ : 0 < δ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    varianceOperatorLeft δ A =
      averagedErrorChannel δ (Aᴴ * A) - (averagedErrorChannel δ A)ᴴ * averagedErrorChannel δ A := by
  set μ : Matrix (Fin 2) (Fin 2) ℂ := averagedErrorChannel δ A
  have hμh : μᴴ = averagedErrorChannel δ Aᴴ := averagedErrorChannel_conjTranspose hδ A
  let F1 : (Fin 3 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun n φ => rotGate n φ * (Aᴴ * A) * (rotGate n φ)ᴴ
  let F2 : (Fin 3 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun n φ => (rotGate n φ * Aᴴ * (rotGate n φ)ᴴ) * μ
  let F3 : (Fin 3 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun n φ => μᴴ * (rotGate n φ * A * (rotGate n φ)ᴴ)
  let F4 : (Fin 3 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ => μᴴ * μ
  have hcongr : varianceOperatorLeft δ A =
      haarExpect δ (fun n φ => (F1 n φ - F2 n φ) - (F3 n φ - F4 n φ)) := by
    unfold varianceOperatorLeft
    refine haarExpect_congr fun n _ φ => ?_
    have hunit : (rotGate n φ)ᴴ * rotGate n φ = 1 :=
      (rotGate_mem_unitaryGroup n φ).1
    have hRh : (rotGate n φ * A * (rotGate n φ)ᴴ)ᴴ = rotGate n φ * Aᴴ * (rotGate n φ)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hprod : (rotGate n φ * A * (rotGate n φ)ᴴ)ᴴ * (rotGate n φ * A * (rotGate n φ)ᴴ) =
        F1 n φ := by
      rw [hRh]
      dsimp only [F1]
      calc
        rotGate n φ * Aᴴ * (rotGate n φ)ᴴ * (rotGate n φ * A * (rotGate n φ)ᴴ)
            = rotGate n φ * Aᴴ * ((rotGate n φ)ᴴ * rotGate n φ) * A * (rotGate n φ)ᴴ := by
              simp [Matrix.mul_assoc]
        _ = rotGate n φ * (Aᴴ * A) * (rotGate n φ)ᴴ := by
              rw [hunit]; simp [Matrix.mul_assoc]
    dsimp only [F2, F3, F4]
    rw [Matrix.conjTranspose_sub, sub_mul, mul_sub, mul_sub, hprod, hRh]
  let LmulR : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ := LinearMap.mulRight ℝ μ
  let LmulL : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ := LinearMap.mulLeft ℝ μᴴ
  have hF1i : ∀ φ, Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      F1 n.1.ofLp φ) sphereMeasure := fun φ => integrable_sphere_rotGate_conj φ (Aᴴ * A)
  have hF1o : IntegrableOn (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
      ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, F1 n.1.ofLp p.1 ∂sphereMeasure))
      (angleRegion δ) volume := integrableOn_angleRegion_rotGate_conj δ (Aᴴ * A)
  have hF2i : ∀ φ, Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      F2 n.1.ofLp φ) sphereMeasure := fun φ =>
    LmulR.toContinuousLinearMap.integrable_comp (integrable_sphere_rotGate_conj φ Aᴴ)
  have hF2o : IntegrableOn (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
      ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, F2 n.1.ofLp p.1 ∂sphereMeasure))
      (angleRegion δ) volume := by
    have hfun : (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
        ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, F2 n.1.ofLp p.1 ∂sphereMeasure)) =
        fun p => LmulR.toContinuousLinearMap (Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
          ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            rotGate n.1.ofLp p.1 * Aᴴ * (rotGate n.1.ofLp p.1)ᴴ ∂sphereMeasure)) := by
      funext p
      have h1 := LmulR.toContinuousLinearMap.integral_comp_comm
        (integrable_sphere_rotGate_conj p.1 Aᴴ)
      change Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
        ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          LmulR.toContinuousLinearMap (rotGate n.1.ofLp p.1 * Aᴴ * (rotGate n.1.ofLp p.1)ᴴ)
          ∂sphereMeasure) = _
      rw [h1, map_smul, map_smul]
    rw [hfun]
    exact LmulR.toContinuousLinearMap.integrable_comp (integrableOn_angleRegion_rotGate_conj δ Aᴴ)
  have hF3i : ∀ φ, Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      F3 n.1.ofLp φ) sphereMeasure := fun φ =>
    LmulL.toContinuousLinearMap.integrable_comp (integrable_sphere_rotGate_conj φ A)
  have hF3o : IntegrableOn (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
      ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, F3 n.1.ofLp p.1 ∂sphereMeasure))
      (angleRegion δ) volume := by
    have hfun : (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
        ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, F3 n.1.ofLp p.1 ∂sphereMeasure)) =
        fun p => LmulL.toContinuousLinearMap (Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
          ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            rotGate n.1.ofLp p.1 * A * (rotGate n.1.ofLp p.1)ᴴ ∂sphereMeasure)) := by
      funext p
      have h1 := LmulL.toContinuousLinearMap.integral_comp_comm
        (integrable_sphere_rotGate_conj p.1 A)
      change Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
        ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          LmulL.toContinuousLinearMap (rotGate n.1.ofLp p.1 * A * (rotGate n.1.ofLp p.1)ᴴ)
          ∂sphereMeasure) = _
      rw [h1, map_smul, map_smul]
    rw [hfun]
    exact LmulL.toContinuousLinearMap.integrable_comp (integrableOn_angleRegion_rotGate_conj δ A)
  have hF4i : ∀ φ, Integrable (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      F4 n.1.ofLp φ) sphereMeasure := fun _ => integrable_const _
  have hF4o : IntegrableOn (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
      ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, F4 n.1.ofLp p.1 ∂sphereMeasure))
      (angleRegion δ) volume := integrableOn_angleRegion_const δ (μᴴ * μ)
  have h12o : IntegrableOn (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
      ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        F1 n.1.ofLp p.1 - F2 n.1.ofLp p.1 ∂sphereMeasure)) (angleRegion δ) volume := by
    have hfun : (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
        ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          F1 n.1.ofLp p.1 - F2 n.1.ofLp p.1 ∂sphereMeasure)) =
        fun p => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
          ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, F1 n.1.ofLp p.1 ∂sphereMeasure) -
        Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
          ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            F2 n.1.ofLp p.1 ∂sphereMeasure) := by
      funext p
      rw [integral_sub (hF1i p.1) (hF2i p.1), smul_sub, smul_sub]
    rw [hfun]
    exact hF1o.sub hF2o
  have h34o : IntegrableOn (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
      ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        F3 n.1.ofLp p.1 - F4 n.1.ofLp p.1 ∂sphereMeasure)) (angleRegion δ) volume := by
    have hfun : (fun p : ℝ × ℝ => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
        ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          F3 n.1.ofLp p.1 - F4 n.1.ofLp p.1 ∂sphereMeasure)) =
        fun p => Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
          ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, F3 n.1.ofLp p.1 ∂sphereMeasure) -
        Real.sin (p.1 / 2) ^ 2 • ((4 * Real.pi)⁻¹ •
          ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            F4 n.1.ofLp p.1 ∂sphereMeasure) := by
      funext p
      rw [integral_sub (hF3i p.1) (hF4i p.1), smul_sub, smul_sub]
    rw [hfun]
    exact hF3o.sub hF4o
  have hE1 : haarExpect δ F1 = averagedErrorChannel δ (Aᴴ * A) :=
    (averagedErrorChannel_eq_haarExpect δ (Aᴴ * A)).symm
  have hE2 : haarExpect δ F2 = μᴴ * μ := by
    have h := haarExpect_map_linear δ LmulR
      (F := fun n φ => rotGate n φ * Aᴴ * (rotGate n φ)ᴴ)
      (fun φ => integrable_sphere_rotGate_conj φ Aᴴ) (integrableOn_angleRegion_rotGate_conj δ Aᴴ)
    rw [← averagedErrorChannel_eq_haarExpect] at h
    change haarExpect δ F2 = averagedErrorChannel δ Aᴴ * μ at h
    rw [h, ← hμh]
  have hE3 : haarExpect δ F3 = μᴴ * μ := by
    have h := haarExpect_map_linear δ LmulL
      (F := fun n φ => rotGate n φ * A * (rotGate n φ)ᴴ)
      (fun φ => integrable_sphere_rotGate_conj φ A) (integrableOn_angleRegion_rotGate_conj δ A)
    rw [← averagedErrorChannel_eq_haarExpect] at h
    change haarExpect δ F3 = μᴴ * averagedErrorChannel δ A at h
    exact h
  have hE4 : haarExpect δ F4 = μᴴ * μ := haarExpect_const hδ (μᴴ * μ)
  rw [hcongr,
    haarExpect_sub δ (fun φ => (hF1i φ).sub (hF2i φ)) (fun φ => (hF3i φ).sub (hF4i φ)) h12o h34o,
    haarExpect_sub δ hF1i hF2i hF1o hF2o,
    haarExpect_sub δ hF3i hF4i hF3o hF4o,
    hE1, hE2, hE3, hE4]
  abel

/-- The right-adjoint variance operator (`main.tex:936`) equals the left-adjoint variance operator
evaluated at `Aᴴ`. -/
theorem varianceOperatorRight_eq_varianceOperatorLeft_conjTranspose {δ : ℝ} (hδ : 0 < δ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    varianceOperatorRight δ A = varianceOperatorLeft δ Aᴴ := by
  unfold varianceOperatorRight varianceOperatorLeft
  refine haarExpect_congr fun n _ φ => ?_
  have hμ : averagedErrorChannel δ Aᴴ = (averagedErrorChannel δ A)ᴴ :=
    (averagedErrorChannel_conjTranspose hδ A).symm
  have hRh : rotGate n φ * Aᴴ * (rotGate n φ)ᴴ = (rotGate n φ * A * (rotGate n φ)ᴴ)ᴴ := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hμ, hRh, ← Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]

/-- Exact algebraic variance identity for a depolarizing channel (`main.tex:946-948`). -/
theorem depolarizingChannel_variance_eq (p : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingChannel p (Aᴴ * A) - (depolarizingChannel p A)ᴴ * depolarizingChannel p A =
      depolVarianceOperator p A := by
  rw [depolarizingChannel_conjTranspose]
  unfold depolVarianceOperator
  have htr : Aᴴ.trace * A.trace = (‖A.trace‖ : ℂ) ^ 2 := by
    rw [Matrix.trace_conjTranspose, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    depolarizingChannel_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true, ite_false,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      mul_zero, mul_one, add_zero] <;>
    (push_cast; (try rw [← htr]); ring)

/-- Closed-form evaluation of the left variance operator (`main.tex:948`). -/
theorem varianceOperatorLeft_eq_depolVarianceOperator {δ : ℝ} (hδ : 0 < δ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    varianceOperatorLeft δ A = depolVarianceOperator (exactDepolProb δ) A := by
  rw [varianceOperatorLeft_eq_sub hδ A,
    averagedErrorChannel_eq_depolarizingChannel hδ (Aᴴ * A),
    averagedErrorChannel_eq_depolarizingChannel hδ A,
    depolarizingChannel_variance_eq]

/-- Closed-form evaluation of the right variance operator (`main.tex:936`, `948`). -/
theorem varianceOperatorRight_eq_depolVarianceOperator {δ : ℝ} (hδ : 0 < δ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    varianceOperatorRight δ A = depolVarianceOperator (exactDepolProb δ) Aᴴ := by
  rw [varianceOperatorRight_eq_varianceOperatorLeft_conjTranspose hδ A,
    varianceOperatorLeft_eq_depolVarianceOperator hδ Aᴴ]

/-- Traceless decomposition of `depolVarianceOperator`: letting `B := A - (Tr(A)/2) I`,
`depolVarianceOperator p A = p(1 - p) Bᴴ B + (p/2) Tr(Bᴴ B) I`. -/
private theorem depolVarianceOperator_eq_traceless (p : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    let B : Matrix (Fin 2) (Fin 2) ℂ := A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    depolVarianceOperator p A =
      ((p * (1 - p) : ℝ) : ℂ) • (Bᴴ * B) +
        ((p / 2 : ℝ) : ℂ) • ((Bᴴ * B).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro B
  have htr : Aᴴ.trace * A.trace = (‖A.trace‖ : ℂ) ^ 2 := by
    rw [Matrix.trace_conjTranspose, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hBhB : Bᴴ * B = Aᴴ * A - (A.trace / 2) • Aᴴ - (Aᴴ.trace / 2) • A +
      ((‖A.trace‖ : ℂ) ^ 2 / 4) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hBh : Bᴴ = Aᴴ - (Aᴴ.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp [B, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.trace_conjTranspose]
    rw [hBh]
    dsimp only [B]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, mul_one,
      smul_smul]
    have hcoeff : A.trace / 2 * (Aᴴ.trace / 2) = (‖A.trace‖ : ℂ) ^ 2 / 4 := by
      rw [← htr]; ring
    rw [hcoeff]
    abel
  have htrB : (Bᴴ * B).trace = (Aᴴ * A).trace - (‖A.trace‖ : ℂ) ^ 2 / 2 := by
    rw [hBhB]
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    rw [← htr]
    ring
  rw [htrB, hBhB]
  unfold depolVarianceOperator
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true, ite_false,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, mul_zero, mul_one] <;>
    push_cast <;> ring

/-- For any `2 × 2` complex matrix `B`, `Tr(Bᴴ B) I - Bᴴ B` is positive semidefinite. -/
private theorem posSemidef_trace_smul_one_sub_conjTranspose_mul (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ((Bᴴ * B).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Bᴴ * B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have htr_real : star (Bᴴ * B).trace = (Bᴴ * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, htr_real, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  · intro x
    have hid : star x ⬝ᵥ (((Bᴴ * B).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Bᴴ * B) *ᵥ x) =
        star (star (B 0 1) * x 0 - star (B 0 0) * x 1) *
          (star (B 0 1) * x 0 - star (B 0 0) * x 1) +
        star (star (B 1 1) * x 0 - star (B 1 0) * x 1) *
          (star (B 1 1) * x 0 - star (B 1 0) * x 1) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
        Pi.star_apply, smul_eq_mul, star_sub, star_mul, star_star, Fin.isValue, ite_true,
        ite_false, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
      ring
    rw [hid]
    exact add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)

/-- For any `2 × 2` complex matrix `B`, `Tr(Bᴴ B) I` is positive semidefinite. -/
private theorem posSemidef_trace_conjTranspose_mul_smul_one (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ((Bᴴ * B).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self B).add
    (posSemidef_trace_smul_one_sub_conjTranspose_mul B)
  simpa using h

/-- Positive semidefiniteness of `depolVarianceOperator p A` for all `0 ≤ p ≤ 3/2`
(in particular for `p = exactDepolProb δ ∈ [0, 4/3]` whenever `δ > 0`). -/
theorem depolVarianceOperator_posSemidef {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 3 / 2)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (depolVarianceOperator p A).PosSemidef := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hdecomp := depolVarianceOperator_eq_traceless p A
  dsimp only at hdecomp
  rw [hdecomp]
  have hBB : (Bᴴ * B).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  have hTrI : ((Bᴴ * B).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef :=
    posSemidef_trace_conjTranspose_mul_smul_one B
  have hDiff : ((Bᴴ * B).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Bᴴ * B).PosSemidef :=
    posSemidef_trace_smul_one_sub_conjTranspose_mul B
  have hsmul_psd : ∀ {c : ℝ} {M : Matrix (Fin 2) (Fin 2) ℂ}, 0 ≤ c → M.PosSemidef →
      ((c : ℂ) • M).PosSemidef := by
    intro c M hc hM
    have hsm : (c : ℝ) • M = (c : ℂ) • M := by ext i j; simp [Complex.real_smul]
    rw [← hsm]
    exact hM.smul hc
  rcases le_total p 1 with hle | hge
  · exact (hsmul_psd (by nlinarith) hBB).add (hsmul_psd (by linarith) hTrI)
  · have hrew : ((p * (1 - p) : ℝ) : ℂ) • (Bᴴ * B) +
        ((p / 2 : ℝ) : ℂ) • ((Bᴴ * B).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((p * (p - 1) : ℝ) : ℂ) • ((Bᴴ * B).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Bᴴ * B) +
        ((p * (3 / 2 - p) : ℝ) : ℂ) • ((Bᴴ * B).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [hrew]
    exact (hsmul_psd (by nlinarith) hDiff).add (hsmul_psd (by nlinarith) hTrI)

/-- Exact trace norm of `depolVarianceOperator p A` for `0 ≤ p ≤ 3/2` (`main.tex:952`):
`‖V_p(A)‖₁ = p ((2 - p) Tr(Aᴴ A) + (p/2 - 1) |Tr(A)|²)`. -/
theorem traceNorm_depolVarianceOperator {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 3 / 2)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.traceNorm (depolVarianceOperator p A) =
      p * ((2 - p) * (Aᴴ * A).trace.re + (p / 2 - 1) * ‖A.trace‖ ^ 2) := by
  rw [traceNorm_eq_trace_re_of_posSemidef (depolVarianceOperator_posSemidef hp0 hp1 A)]
  have htr_re : (depolVarianceOperator p A).trace =
      ((p : ℂ) * ((2 - p : ℝ) : ℂ) * (Aᴴ * A).trace +
        (p : ℂ) * ((p / 2 - 1 : ℝ) : ℂ) * ((‖A.trace‖ ^ 2 : ℝ) : ℂ)) := by
    have htr : Aᴴ.trace * A.trace = (‖A.trace‖ : ℂ) ^ 2 := by
      rw [Matrix.trace_conjTranspose, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    unfold depolVarianceOperator
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    push_cast
    rw [← htr]
    ring
  rw [htr_re]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, add_zero, sub_zero]
  ring

/-- Exact trace norm of the left variance operator (`main.tex:952`). -/
theorem traceNorm_varianceOperatorLeft {δ : ℝ} (hδ : 0 < δ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.traceNorm (varianceOperatorLeft δ A) =
      let p := exactDepolProb δ
      p * ((2 - p) * (Aᴴ * A).trace.re + (p / 2 - 1) * ‖A.trace‖ ^ 2) := by
  have hb := exactDepolProb_bounds hδ
  rw [varianceOperatorLeft_eq_depolVarianceOperator hδ A]
  exact traceNorm_depolVarianceOperator hb.1 (by linarith [hb.2]) A

/-- Exact trace norm of the right variance operator (`main.tex:936`, `952`), matching the left
variance operator identically. -/
theorem traceNorm_varianceOperatorRight {δ : ℝ} (hδ : 0 < δ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.traceNorm (varianceOperatorRight δ A) =
      Matrix.traceNorm (varianceOperatorLeft δ A) := by
  have hb := exactDepolProb_bounds hδ
  rw [varianceOperatorRight_eq_depolVarianceOperator hδ A,
    traceNorm_depolVarianceOperator hb.1 (by linarith [hb.2]) Aᴴ,
    traceNorm_varianceOperatorLeft hδ A]
  have htr1 : (Aᴴᴴ * Aᴴ).trace = (Aᴴ * A).trace := by
    rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  have htr2 : ‖Aᴴ.trace‖ = ‖A.trace‖ := by
    rw [Matrix.trace_conjTranspose, norm_star]
  rw [htr1, htr2]

/-- Quadratic scaling of the trace norm of the left variance operator as `ε → 0⁺` (`main.tex:952`):
`‖Var_left(δ(ε), A)‖₁ = O(ε²)`. -/
theorem traceNorm_varianceOperatorLeft_isBigO_sq (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (fun ε : ℝ => Matrix.traceNorm (varianceOperatorLeft (errorAngle ε) A)) =O[𝓝[>] 0]
      (fun ε : ℝ => ε ^ 2) := by
  have hpO : (fun ε : ℝ => exactDepolProb (errorAngle ε)) =O[𝓝[>] 0] (fun ε : ℝ => ε ^ 2) :=
    exactDepolProb_errorAngle_isBigO_sq.mono (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have hC : (fun ε : ℝ => Matrix.traceNorm (varianceOperatorLeft (errorAngle ε) A)) =O[𝓝[>] 0]
      (fun ε : ℝ => exactDepolProb (errorAngle ε)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * |(Aᴴ * A).trace.re| + ‖A.trace‖ ^ 2, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε ⟨hε0, hε1⟩
    have hδ_pos : 0 < errorAngle ε := by
      have hcos := one_sub_cos_errorAngle hε0.le (by linarith)
      by_contra hle
      push Not at hle
      have h0 : errorAngle ε = 0 := le_antisymm hle (errorAngle_nonneg ε)
      rw [h0, Real.cos_zero] at hcos
      nlinarith
    have hb := exactDepolProb_bounds hδ_pos
    rw [traceNorm_varianceOperatorLeft hδ_pos A]
    dsimp only
    set p : ℝ := exactDepolProb (errorAngle ε)
    have hp0 : 0 ≤ p := hb.1
    have hp43 : p ≤ 4 / 3 := hb.2
    have hinner : |(2 - p) * (Aᴴ * A).trace.re + (p / 2 - 1) * ‖A.trace‖ ^ 2| ≤
        2 * |(Aᴴ * A).trace.re| + ‖A.trace‖ ^ 2 := by
      calc
        |(2 - p) * (Aᴴ * A).trace.re + (p / 2 - 1) * ‖A.trace‖ ^ 2|
            ≤ |(2 - p) * (Aᴴ * A).trace.re| + |(p / 2 - 1) * ‖A.trace‖ ^ 2| := abs_add_le _ _
        _ = |2 - p| * |(Aᴴ * A).trace.re| + |p / 2 - 1| * ‖A.trace‖ ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖A.trace‖)]
        _ ≤ 2 * |(Aᴴ * A).trace.re| + 1 * ‖A.trace‖ ^ 2 := by
            have h1 : |2 - p| ≤ 2 := by rw [abs_le]; constructor <;> linarith
            have h2 : |p / 2 - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
            nlinarith [abs_nonneg (Aᴴ * A).trace.re, sq_nonneg ‖A.trace‖]
        _ = 2 * |(Aᴴ * A).trace.re| + ‖A.trace‖ ^ 2 := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp0]
    calc
      p * |(2 - p) * (Aᴴ * A).trace.re + (p / 2 - 1) * ‖A.trace‖ ^ 2|
          ≤ p * (2 * |(Aᴴ * A).trace.re| + ‖A.trace‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hinner hp0
      _ = (2 * |(Aᴴ * A).trace.re| + ‖A.trace‖ ^ 2) * p := mul_comm _ _
  exact hC.trans hpO

/-- Quadratic scaling of the trace norm of the right variance operator as `ε → 0⁺`
(`main.tex:936`, `952`). -/
theorem traceNorm_varianceOperatorRight_isBigO_sq (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (fun ε : ℝ => Matrix.traceNorm (varianceOperatorRight (errorAngle ε) A)) =O[𝓝[>] 0]
      (fun ε : ℝ => ε ^ 2) := by
  refine (traceNorm_varianceOperatorLeft_isBigO_sq A).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε ⟨hε0, hε1⟩
  have hδ_pos : 0 < errorAngle ε := by
    have hcos := one_sub_cos_errorAngle hε0.le (by linarith)
    by_contra hle
    push Not at hle
    have h0 : errorAngle ε = 0 := le_antisymm hle (errorAngle_nonneg ε)
    rw [h0, Real.cos_zero] at hcos
    nlinarith
  exact (traceNorm_varianceOperatorRight hδ_pos A).symm

end Papers.arxiv_2301_04150
