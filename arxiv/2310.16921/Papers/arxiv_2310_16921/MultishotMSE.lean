module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihui Zhu, Joseph M. Lukens, Brian T.
   Kirby, "On the connection between least squares, regularization, and classical shadows",
   arXiv:2310.16921 (v4), https://arxiv.org/abs/2310.16921, DOI:
   https://doi.org/10.22331/q-2024-08-29-1455. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16921.ClassicalShadows

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Multinomial.Moments

/-!
# Multishot Classical Shadows Mean Squared Error (Theorem 1)

Formalization of **Theorem 1** (`\label{lemma:MSE-multi-shots}`, `Eq. 19`,
`\label{eq:MSE-multi-shots}`) and its single-shot (`L = 1`) reduction to Lemma S1 of
Huang–Kueng–Preskill (2020) in Section 4.4 of Zhihui Zhu, Joseph M. Lukens, and Brian T. Kirby,
*On the connection between least squares, regularization, and classical shadows*
(`arXiv:2310.16921v4`, *Quantum* 8, 1455 (2024)).

## Main declarations

- `integral_empiricalFreq_sq_shotKernel`, `integral_empiricalFreq_mul_shotKernel_of_ne`:
  multinomial conditional second-moment identities
  `E[p̂_k^2 | A] = (p_k + (L - 1) p_k^2) / L` and `E[p̂_k p̂_{k'} | A] = (1 - 1 / L) p_k p_{k'}`
  (`Eqs. 21–22`).
- `integral_trace_mul_csShadow_sq_shotKernel`, `integral_trace_mul_csShadow_sq_singleRound`:
  conditional and joint single-round observable second moment (`Eq. 23`).
- `integral_trace_csEstimator_sub_sq`: **Theorem 1** (`\label{lemma:MSE-multi-shots}`, `Eq. 19`)
  for any observable `Λ : Matrix d d ℂ` (`ℂ`-valued algebraic square `(tr(Λ wh ρ) - tr(Λ ρ))^2`).
- `integral_re_trace_csEstimator_sub_sq`: real-valued MSE specialization of **Theorem 1** for
  Hermitian observables `hΛ : Λ.IsHermitian`, where `tr(Λ wh ρ)` and `tr(Λ ρ)` are real.
- `integral_trace_csEstimator_sub_sq_one_shot`,
  `integral_trace_csEstimator_sub_sq_one_shot_selfAdjoint`: single-shot (`L = 1`) specialization
  and self-adjoint shadow-norm formula
  `(1 / M) E[∑_k tr(A_k ρ) (tr(M⁻¹(Λ) A_k))^2] - (1 / M) (tr(Λ ρ))^2` (Huang–Kueng–Preskill
  Lemma S1).

## Source correspondence

- `\label{lemma:MSE-multi-shots}` / `\label{eq:MSE-multi-shots}` (`Eq. 19`, `Eqs. 20–23`):
  `integral_empiricalFreq_sq_shotKernel`, `integral_empiricalFreq_mul_shotKernel_of_ne`,
  `integral_trace_mul_csShadow_sq_shotKernel`, `integral_trace_mul_csShadow_sq_singleRound`,
  `integral_trace_csEstimator_sub_sq`, `integral_re_trace_csEstimator_sub_sq`,
  `integral_trace_csEstimator_sub_sq_one_shot`,
  `integral_trace_csEstimator_sub_sq_one_shot_selfAdjoint`.

## Formalization notes

Positivity hypotheses `0 < L` and `[Nonempty ι]` make the standing assumptions `L ≥ 1` and
`M ≥ 1` of Section 2.1 explicit so divisions by `L` and `M` never hit `0`).
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix
open scoped Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2310_16921

section MultinomialEmpiricalMoments

variable {d κ Ω : Type*}

/-- **Eq. (21)**: conditional second moment of `empiricalFreq L f k` under `shotKernel`:
`E[p̂_k^2 | A_θ] = (p_k + (L - 1) p_k^2) / L` for `0 < L`. -/
theorem integral_empiricalFreq_sq_shotKernel [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    {L : ℕ} (hL : 0 < L) (θ : Ω) (k : κ) :
    ∫ f : κ → ℕ, (empiricalFreq L f k) ^ 2 ∂(shotKernel hAm hA hρ L θ) =
      (bornProb (A θ) ρ k + ((L : ℝ) - 1) * (bornProb (A θ) ρ k) ^ 2) / (L : ℝ) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  set μ := multinomialMeasure L (bornStdSimplex (hA θ) hρ)
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_multinomialMeasure L (bornStdSimplex (hA θ) hρ)
  have hcov := covariance_cast_apply_multinomialMeasure L (bornStdSimplex (hA θ) hρ) k k
  simp only [↓reduceIte, bornStdSimplex_weights] at hcov
  have hmem : MemLp (fun f : κ → ℕ ↦ (f k : ℝ)) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm
      (measurable_from_nat.comp (measurable_pi_apply k)).aestronglyMeasurable).2 ?_
    exact integrable_multinomialMeasure _ L (bornStdSimplex (hA θ) hρ)
  have hcov_expand : cov[fun f : κ → ℕ ↦ (f k : ℝ), fun f ↦ (f k : ℝ); μ] =
      (∫ f : κ → ℕ, (f k : ℝ) * (f k : ℝ) ∂μ) -
        (∫ f : κ → ℕ, (f k : ℝ) ∂μ) * (∫ f : κ → ℕ, (f k : ℝ) ∂μ) :=
    covariance_eq_sub hmem hmem
  rw [integral_cast_apply_multinomialMeasure, bornStdSimplex_weights] at hcov_expand
  have hfk2 : ∫ f : κ → ℕ, (f k : ℝ) ^ 2 ∂μ =
      (L : ℝ) * bornProb (A θ) ρ k + (L : ℝ) * ((L : ℝ) - 1) * (bornProb (A θ) ρ k) ^ 2 := by
    have hmul : ∫ f : κ → ℕ, (f k : ℝ) * (f k : ℝ) ∂μ =
        ∫ f : κ → ℕ, (f k : ℝ) ^ 2 ∂μ := by simp_rw [sq]
    linarith [hcov, hcov_expand, hmul]
  have hscale : (fun f : κ → ℕ ↦ (empiricalFreq L f k) ^ 2) =
      fun f ↦ ((L : ℝ) ^ 2)⁻¹ * (f k : ℝ) ^ 2 := by
    funext f
    rw [empiricalFreq_apply, div_pow, div_eq_inv_mul]
  rw [shotKernel_apply, hscale, integral_const_mul, hfk2]
  field_simp [hL0]

/-- **Eq. (22)**: conditional cross-moment of `empiricalFreq L f k * empiricalFreq L f k'` for
`k ≠ k'` under `shotKernel`:
`E[p̂_k p̂_{k'} | A_θ] = (1 - 1 / L) p_k p_{k'}` for `0 < L`. -/
theorem integral_empiricalFreq_mul_shotKernel_of_ne [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype κ] {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    {L : ℕ} (hL : 0 < L) (θ : Ω) {k k' : κ} (hne : k ≠ k') :
    ∫ f : κ → ℕ, empiricalFreq L f k * empiricalFreq L f k' ∂(shotKernel hAm hA hρ L θ) =
      (1 - 1 / (L : ℝ)) * bornProb (A θ) ρ k * bornProb (A θ) ρ k' := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  set μ := multinomialMeasure L (bornStdSimplex (hA θ) hρ)
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_multinomialMeasure L (bornStdSimplex (hA θ) hρ)
  have hcov := covariance_cast_apply_multinomialMeasure L (bornStdSimplex (hA θ) hρ) k k'
  simp only [hne, ↓reduceIte, zero_sub, bornStdSimplex_weights] at hcov
  have hmem (j : κ) : MemLp (fun f : κ → ℕ ↦ (f j : ℝ)) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm
      (measurable_from_nat.comp (measurable_pi_apply j)).aestronglyMeasurable).2 ?_
    exact integrable_multinomialMeasure _ L (bornStdSimplex (hA θ) hρ)
  have hcov_expand : cov[fun f : κ → ℕ ↦ (f k : ℝ), fun f ↦ (f k' : ℝ); μ] =
      (∫ f : κ → ℕ, (f k : ℝ) * (f k' : ℝ) ∂μ) -
        (∫ f : κ → ℕ, (f k : ℝ) ∂μ) * (∫ f : κ → ℕ, (f k' : ℝ) ∂μ) :=
    covariance_eq_sub (hmem k) (hmem k')
  rw [integral_cast_apply_multinomialMeasure, integral_cast_apply_multinomialMeasure,
    bornStdSimplex_weights, bornStdSimplex_weights] at hcov_expand
  have hprod : ∫ f : κ → ℕ, (f k : ℝ) * (f k' : ℝ) ∂μ =
      (L : ℝ) * ((L : ℝ) - 1) * bornProb (A θ) ρ k * bornProb (A θ) ρ k' := by
    linarith [hcov, hcov_expand]
  have hscale : (fun f : κ → ℕ ↦ empiricalFreq L f k * empiricalFreq L f k') =
      fun f ↦ ((L : ℝ) ^ 2)⁻¹ * ((f k : ℝ) * (f k' : ℝ)) := by
    funext f
    simp only [empiricalFreq_apply]
    field_simp [hL0]
  rw [shotKernel_apply, hscale, integral_const_mul, hprod]
  field_simp [hL0]

/-- Unified conditional second-moment formula for `empiricalFreq L f k * empiricalFreq L f k'`
for all `(k, k')`. -/
theorem integral_empiricalFreq_mul_shotKernel [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] [DecidableEq κ] {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    {L : ℕ} (hL : 0 < L) (θ : Ω) (k k' : κ) :
    ∫ f : κ → ℕ, empiricalFreq L f k * empiricalFreq L f k' ∂(shotKernel hAm hA hρ L θ) =
      if k = k' then
        (bornProb (A θ) ρ k + ((L : ℝ) - 1) * (bornProb (A θ) ρ k) ^ 2) / (L : ℝ)
      else
        (1 - 1 / (L : ℝ)) * bornProb (A θ) ρ k * bornProb (A θ) ρ k' := by
  by_cases h : k = k'
  · subst h
    simp only [↓reduceIte, ← sq]
    exact integral_empiricalFreq_sq_shotKernel hAm hA hρ hL θ k
  · simp only [h, ↓reduceIte]
    exact integral_empiricalFreq_mul_shotKernel_of_ne hAm hA hρ hL θ h

end MultinomialEmpiricalMoments

section SingleRoundAndEnsembleMSE

variable {d κ ι Ω : Type*}

private def traceMulLeftCLM [Fintype d] [DecidableEq d] (Λ : Matrix d d ℂ) :
    Matrix d d ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ (Λ * X).trace
      map_add' := fun _ _ ↦ by rw [mul_add, Matrix.trace_add]
      map_smul' := fun _ _ ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
    ((Fintype.card d : ℝ) * ‖Λ‖) fun X ↦ by
      calc ‖(Λ * X).trace‖
          ≤ (Fintype.card d : ℝ) * ‖Λ * X‖ := Matrix.norm_trace_le_card_mul_l2_opNorm (Λ * X)
        _ ≤ (Fintype.card d : ℝ) * (‖Λ‖ * ‖X‖) :=
            mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul Λ X) (Nat.cast_nonneg _)
        _ = ((Fintype.card d : ℝ) * ‖Λ‖) * ‖X‖ := by ring

private lemma trace_csShadow_expand [Fintype d] [Fintype κ]
    (S : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) {A_m : κ → Matrix d d ℂ}
    (hA : ∀ k, (A_m k).IsHermitian) (Λ : Matrix d d ℂ) (p_m : κ → ℝ) :
    (Λ * csShadow S A_m p_m).trace =
      ∑ k : κ, (p_m k : ℂ) * (Λ * S (A_m k)).trace := by
  rw [csShadow_def, povmAdjoint_realVecToC hA, map_sum, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- **Eq. (23), Conditional Form**: conditional expectation of `(tr(Λ · S(A_θ†(p̂))))^2` given
`θ` under `shotKernel`. -/
theorem integral_trace_mul_csShadow_sq_shotKernel [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] [DecidableEq κ] {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (S : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (Λ : Matrix d d ℂ) {L : ℕ} (hL : 0 < L) (θ : Ω) :
    ∫ f : κ → ℕ, (Λ * csShadow S (A θ) (empiricalFreq L f)).trace ^ 2
        ∂(shotKernel hAm hA hρ L θ) =
      (∑ k : κ,
          ((((A θ k * ρ).trace + ((L : ℂ) - 1) * (A θ k * ρ).trace ^ 2) / (L : ℂ)) *
            (Λ * S (A θ k)).trace ^ 2)) +
        ∑ k : κ, ∑ k' ∈ Finset.univ.erase k,
          ((1 - 1 / (L : ℂ)) * (A θ k * ρ).trace * (A θ k' * ρ).trace *
            (Λ * S (A θ k)).trace * (Λ * S (A θ k')).trace) := by
  have hHerm : ∀ k, (A θ k).IsHermitian := fun k ↦ ((hA θ).1 k).isHermitian
  set c : κ → ℂ := fun k ↦ (Λ * S (A θ k)).trace
  have hsq : ∀ f : κ → ℕ,
      (Λ * csShadow S (A θ) (empiricalFreq L f)).trace ^ 2 =
        (∑ k : κ, ((empiricalFreq L f k ^ 2 : ℝ) : ℂ) * c k ^ 2) +
          ∑ k : κ, ∑ k' ∈ Finset.univ.erase k,
            ((empiricalFreq L f k * empiricalFreq L f k' : ℝ) : ℂ) * (c k * c k') := fun f ↦ by
    rw [trace_csShadow_expand S hHerm Λ (empiricalFreq L f), sq, Finset.sum_mul]
    have hsplit : ∀ k : κ,
        ((empiricalFreq L f k : ℂ) * c k) * (∑ k' : κ, (empiricalFreq L f k' : ℂ) * c k') =
          ((empiricalFreq L f k ^ 2 : ℝ) : ℂ) * c k ^ 2 +
            ∑ k' ∈ Finset.univ.erase k,
              ((empiricalFreq L f k * empiricalFreq L f k' : ℝ) : ℂ) * (c k * c k') := fun k ↦ by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      congr 1
      · push_cast; ring
      · refine Finset.sum_congr rfl fun k' _ ↦ ?_
        push_cast; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_add_distrib]
  simp_rw [hsq, shotKernel_apply]
  rw [integral_add
    (integrable_multinomialMeasure _ L (bornStdSimplex (hA θ) hρ))
    (integrable_multinomialMeasure _ L (bornStdSimplex (hA θ) hρ)),
    integral_finsetSum _ fun k _ ↦
      integrable_multinomialMeasure _ L (bornStdSimplex (hA θ) hρ),
    integral_finsetSum _ fun k _ ↦
      integrable_multinomialMeasure _ L (bornStdSimplex (hA θ) hρ)]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcast :
        (∫ f : κ → ℕ, ((empiricalFreq L f k ^ 2 : ℝ) : ℂ)
          ∂multinomialMeasure L (bornStdSimplex (hA θ) hρ)) =
        ((∫ f : κ → ℕ, empiricalFreq L f k ^ 2
          ∂multinomialMeasure L (bornStdSimplex (hA θ) hρ) : ℝ) : ℂ) :=
      integral_ofReal
    rw [integral_mul_const, hcast, ← shotKernel_apply hAm hA hρ L θ,
      integral_empiricalFreq_sq_shotKernel hAm hA hρ hL θ k]
    push_cast
    rw [bornProb_ofReal (hHerm k) hρ.isHermitian]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun k' _ ↦
      integrable_multinomialMeasure _ L (bornStdSimplex (hA θ) hρ)]
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hne : k ≠ k' := (Finset.mem_erase.mp hk').1.symm
    have hcast :
        (∫ f : κ → ℕ, ((empiricalFreq L f k * empiricalFreq L f k' : ℝ) : ℂ)
          ∂multinomialMeasure L (bornStdSimplex (hA θ) hρ)) =
        ((∫ f : κ → ℕ, empiricalFreq L f k * empiricalFreq L f k'
          ∂multinomialMeasure L (bornStdSimplex (hA θ) hρ) : ℝ) : ℂ) :=
      integral_ofReal
    rw [integral_mul_const, hcast, ← shotKernel_apply hAm hA hρ L θ,
      integral_empiricalFreq_mul_shotKernel_of_ne hAm hA hρ hL θ hne]
    push_cast
    rw [bornProb_ofReal (hHerm k) hρ.isHermitian, bornProb_ofReal (hHerm k') hρ.isHermitian]
    ring

private lemma measurable_diagTerm [MeasurableSpace Ω] [Fintype d] [Fintype κ]
    {A : Ω → κ → Matrix d d ℂ} (hAm : Measurable A) (ρ : Matrix d d ℂ)
    (S : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (Λ : Matrix d d ℂ) (L : ℕ) :
    Measurable (fun θ : Ω ↦ ∑ k : κ,
      (((A θ k * ρ).trace + ((L : ℂ) - 1) * (A θ k * ρ).trace ^ 2) *
        (Λ * S (A θ k)).trace ^ 2)) := by
  classical
  let S_clm : Matrix d d ℂ →L[ℂ] Matrix d d ℂ :=
    { S with cont := S.continuous_of_finiteDimensional }
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have hk : Measurable (fun θ ↦ A θ k) := (measurable_pi_apply k).comp hAm
  have htr1 : Measurable (fun θ ↦ (A θ k * ρ).trace) :=
    (Continuous.matrix_trace (continuous_id.mul continuous_const)).measurable.comp hk
  have htr2 : Measurable (fun θ ↦ (Λ * S (A θ k)).trace) :=
    ((Continuous.matrix_trace (continuous_const.mul S_clm.continuous)).measurable).comp hk
  exact (htr1.add (measurable_const.mul (htr1.pow_const 2))).mul (htr2.pow_const 2)

private lemma measurable_offDiagTerm [MeasurableSpace Ω] [Fintype d] [Fintype κ] [DecidableEq κ]
    {A : Ω → κ → Matrix d d ℂ} (hAm : Measurable A) (ρ : Matrix d d ℂ)
    (S : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (Λ : Matrix d d ℂ) :
    Measurable (fun θ : Ω ↦ ∑ k : κ, ∑ k' ∈ Finset.univ.erase k,
      (A θ k * ρ).trace * (A θ k' * ρ).trace *
        (Λ * S (A θ k)).trace * (Λ * S (A θ k')).trace) := by
  classical
  let S_clm : Matrix d d ℂ →L[ℂ] Matrix d d ℂ :=
    { S with cont := S.continuous_of_finiteDimensional }
  refine Finset.measurable_sum Finset.univ fun k _ ↦
    Finset.measurable_sum (Finset.univ.erase k) fun k' _ ↦ ?_
  have hk (j : κ) : Measurable (fun θ ↦ A θ j) := (measurable_pi_apply j).comp hAm
  have htr1 (j : κ) : Measurable (fun θ ↦ (A θ j * ρ).trace) :=
    (Continuous.matrix_trace (continuous_id.mul continuous_const)).measurable.comp (hk j)
  have htr2 (j : κ) : Measurable (fun θ ↦ (Λ * S (A θ j)).trace) :=
    ((Continuous.matrix_trace (continuous_const.mul S_clm.continuous)).measurable).comp (hk j)
  exact (((htr1 k).mul (htr1 k')).mul (htr2 k)).mul (htr2 k')

/-- Uniform bound & integrability of the diagonal sum in Eq. (19) against any finite measure `P`. -/
theorem integrable_mseDiagTerm [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype κ]
    (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (S : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (Λ : Matrix d d ℂ) (L : ℕ) :
    Integrable (fun θ : Ω ↦ ∑ k : κ,
      (((A θ k * ρ).trace + ((L : ℂ) - 1) * (A θ k * ρ).trace ^ 2) *
        (Λ * S (A θ k)).trace ^ 2)) P := by
  let S_clm : Matrix d d ℂ →L[ℂ] Matrix d d ℂ :=
    { S with cont := S.continuous_of_finiteDimensional }
  let C_S : ℝ := (Fintype.card d : ℝ) * ‖Λ‖ * (‖S_clm‖ * √(Fintype.card d : ℝ))
  let B : ℝ := (Fintype.card κ : ℝ) * ((2 + (L : ℝ)) * C_S ^ 2)
  refine Integrable.of_bound (measurable_diagTerm hAm ρ S Λ L).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  have hHerm : ∀ k, (A θ k).IsHermitian := fun k ↦ ((hA θ).1 k).isHermitian
  calc ‖∑ k : κ, (((A θ k * ρ).trace + ((L : ℂ) - 1) * (A θ k * ρ).trace ^ 2) *
          (Λ * S (A θ k)).trace ^ 2)‖
      ≤ ∑ k : κ, ‖((A θ k * ρ).trace + ((L : ℂ) - 1) * (A θ k * ρ).trace ^ 2) *
          (Λ * S (A θ k)).trace ^ 2‖ := norm_sum_le _ _
    _ ≤ ∑ _k : κ, (2 + (L : ℝ)) * C_S ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, norm_pow]
        have hp_le : ‖(A θ k * ρ).trace‖ ≤ 1 := by
          rw [← bornProb_ofReal (hHerm k) hρ.isHermitian, Complex.norm_real,
            Real.norm_of_nonneg (bornProb_nonneg (hA θ) hρ k)]
          exact bornProb_le_one (hA θ) hρ k
        have h1 : ‖(A θ k * ρ).trace + ((L : ℂ) - 1) * (A θ k * ρ).trace ^ 2‖ ≤ 2 + (L : ℝ) := by
          have hLnorm : ‖(L : ℂ) - 1‖ ≤ (L : ℝ) + 1 := by
            calc ‖(L : ℂ) - 1‖ ≤ ‖(L : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = (L : ℝ) + 1 := by simp
          have hsq1 : ‖(A θ k * ρ).trace‖ ^ 2 ≤ 1 := by
            nlinarith [norm_nonneg (A θ k * ρ).trace]
          calc ‖(A θ k * ρ).trace + ((L : ℂ) - 1) * (A θ k * ρ).trace ^ 2‖
              ≤ ‖(A θ k * ρ).trace‖ + ‖((L : ℂ) - 1) * (A θ k * ρ).trace ^ 2‖ :=
                norm_add_le _ _
            _ = ‖(A θ k * ρ).trace‖ + ‖(L : ℂ) - 1‖ * ‖(A θ k * ρ).trace‖ ^ 2 := by
                rw [norm_mul, norm_pow]
            _ ≤ 1 + ((L : ℝ) + 1) * 1 := by
                refine add_le_add hp_le ?_
                exact mul_le_mul hLnorm hsq1 (sq_nonneg _) (by positivity)
            _ = 2 + (L : ℝ) := by ring
        have h2 : ‖(Λ * S (A θ k)).trace‖ ≤ C_S := by
          have hA_op : ‖A θ k‖ ≤ √(Fintype.card d : ℝ) := by
            have hfrob : @Norm.norm (Matrix d d ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm
                (A θ k) ≤ √(Fintype.card d : ℝ) := by
              open scoped Matrix.Norms.Frobenius in
              exact norm_le_sqrt_card_of_isEffect ((hA θ).isEffect k)
            exact (Matrix.l2_opNorm_le_frobeniusNorm (A θ k)).trans hfrob
          calc ‖(Λ * S (A θ k)).trace‖
              ≤ (Fintype.card d : ℝ) * ‖Λ * S (A θ k)‖ :=
                Matrix.norm_trace_le_card_mul_l2_opNorm _
            _ ≤ (Fintype.card d : ℝ) * (‖Λ‖ * ‖S_clm (A θ k)‖) :=
                mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul Λ _) (Nat.cast_nonneg _)
            _ ≤ (Fintype.card d : ℝ) * (‖Λ‖ * (‖S_clm‖ * ‖A θ k‖)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (S_clm.le_opNorm _) (norm_nonneg Λ))
                  (Nat.cast_nonneg _)
            _ ≤ (Fintype.card d : ℝ) * (‖Λ‖ * (‖S_clm‖ * √(Fintype.card d : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hA_op (norm_nonneg S_clm))
                    (norm_nonneg Λ))
                  (Nat.cast_nonneg _)
            _ = C_S := by ring
        have hC_nn : 0 ≤ C_S := by positivity
        exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg _) (by positivity)
    _ = B := by simp [B]

/-- Uniform bound & integrability of the off-diagonal sum in Eq. (19) against any finite
measure `P`. -/
theorem integrable_mseOffDiagTerm [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] [DecidableEq κ] (P : Measure Ω) [IsFiniteMeasure P]
    {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (S : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (Λ : Matrix d d ℂ) :
    Integrable (fun θ : Ω ↦ ∑ k : κ, ∑ k' ∈ Finset.univ.erase k,
      (A θ k * ρ).trace * (A θ k' * ρ).trace *
        (Λ * S (A θ k)).trace * (Λ * S (A θ k')).trace) P := by
  let S_clm : Matrix d d ℂ →L[ℂ] Matrix d d ℂ :=
    { S with cont := S.continuous_of_finiteDimensional }
  let C_S : ℝ := (Fintype.card d : ℝ) * ‖Λ‖ * (‖S_clm‖ * √(Fintype.card d : ℝ))
  let B : ℝ := (Fintype.card κ : ℝ) ^ 2 * C_S ^ 2
  refine Integrable.of_bound (measurable_offDiagTerm hAm ρ S Λ).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  have hHerm : ∀ k, (A θ k).IsHermitian := fun k ↦ ((hA θ).1 k).isHermitian
  have hp_le (j : κ) : ‖(A θ j * ρ).trace‖ ≤ 1 := by
    rw [← bornProb_ofReal (hHerm j) hρ.isHermitian, Complex.norm_real,
      Real.norm_of_nonneg (bornProb_nonneg (hA θ) hρ j)]
    exact bornProb_le_one (hA θ) hρ j
  have hc_le (j : κ) : ‖(Λ * S (A θ j)).trace‖ ≤ C_S := by
    have hA_op : ‖A θ j‖ ≤ √(Fintype.card d : ℝ) := by
      have hfrob : @Norm.norm (Matrix d d ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm
          (A θ j) ≤ √(Fintype.card d : ℝ) := by
        open scoped Matrix.Norms.Frobenius in
        exact norm_le_sqrt_card_of_isEffect ((hA θ).isEffect j)
      exact (Matrix.l2_opNorm_le_frobeniusNorm (A θ j)).trans hfrob
    calc ‖(Λ * S (A θ j)).trace‖
        ≤ (Fintype.card d : ℝ) * ‖Λ * S (A θ j)‖ :=
          Matrix.norm_trace_le_card_mul_l2_opNorm _
      _ ≤ (Fintype.card d : ℝ) * (‖Λ‖ * ‖S_clm (A θ j)‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul Λ _) (Nat.cast_nonneg _)
      _ ≤ (Fintype.card d : ℝ) * (‖Λ‖ * (‖S_clm‖ * ‖A θ j‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (S_clm.le_opNorm _) (norm_nonneg Λ))
            (Nat.cast_nonneg _)
      _ ≤ (Fintype.card d : ℝ) * (‖Λ‖ * (‖S_clm‖ * √(Fintype.card d : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hA_op (norm_nonneg S_clm))
              (norm_nonneg Λ))
            (Nat.cast_nonneg _)
      _ = C_S := by ring
  calc ‖∑ k : κ, ∑ k' ∈ Finset.univ.erase k,
          (A θ k * ρ).trace * (A θ k' * ρ).trace *
            (Λ * S (A θ k)).trace * (Λ * S (A θ k')).trace‖
      ≤ ∑ k : κ, ‖∑ k' ∈ Finset.univ.erase k,
          (A θ k * ρ).trace * (A θ k' * ρ).trace *
            (Λ * S (A θ k)).trace * (Λ * S (A θ k')).trace‖ := norm_sum_le _ _
    _ ≤ ∑ k : κ, ∑ k' ∈ Finset.univ.erase k, C_S ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k' _ ↦ ?_)
        rw [norm_mul, norm_mul, norm_mul]
        have h12 : ‖(A θ k * ρ).trace‖ * ‖(A θ k' * ρ).trace‖ ≤ 1 := by
          nlinarith [hp_le k, hp_le k', norm_nonneg (A θ k * ρ).trace,
            norm_nonneg (A θ k' * ρ).trace]
        have h34 : ‖(Λ * S (A θ k)).trace‖ * ‖(Λ * S (A θ k')).trace‖ ≤ C_S ^ 2 := by
          have hC_nn : 0 ≤ C_S := by positivity
          calc ‖(Λ * S (A θ k)).trace‖ * ‖(Λ * S (A θ k')).trace‖
              ≤ C_S * C_S := mul_le_mul (hc_le k) (hc_le k') (norm_nonneg _) hC_nn
            _ = C_S ^ 2 := (sq C_S).symm
        calc ‖(A θ k * ρ).trace‖ * ‖(A θ k' * ρ).trace‖ *
              ‖(Λ * S (A θ k)).trace‖ * ‖(Λ * S (A θ k')).trace‖
            = (‖(A θ k * ρ).trace‖ * ‖(A θ k' * ρ).trace‖) *
                (‖(Λ * S (A θ k)).trace‖ * ‖(Λ * S (A θ k')).trace‖) := by ring
          _ ≤ 1 * C_S ^ 2 := mul_le_mul h12 h34 (by positivity) zero_le_one
          _ = C_S ^ 2 := one_mul _
    _ ≤ ∑ _k : κ, (Fintype.card κ : ℝ) * C_S ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hle : ((Finset.univ.erase k).card : ℝ) ≤ Fintype.card κ := by
          exact_mod_cast (Finset.card_le_card (Finset.erase_subset k Finset.univ))
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg C_S)
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [B]
        ring

/-- **Eq. (23), Joint Single-Round Form**: expectation of `(tr(Λ · S(A_θ†(p̂))))^2` under
`singleRoundMeasure`. -/
theorem integral_trace_mul_csShadow_sq_singleRound [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype κ] [DecidableEq κ] (P : Measure Ω) [IsFiniteMeasure P]
    {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (S : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (Λ : Matrix d d ℂ) {L : ℕ} (hL : 0 < L) :
    ∫ x : Ω × (κ → ℕ),
        (Λ * csShadow S (A x.1) (empiricalFreq L x.2)).trace ^ 2
        ∂(singleRoundMeasure P hAm hA hρ L) =
      (L : ℂ)⁻¹ * (∫ θ : Ω, ∑ k : κ,
          (((A θ k * ρ).trace + ((L : ℂ) - 1) * (A θ k * ρ).trace ^ 2) *
            (Λ * S (A θ k)).trace ^ 2) ∂P) +
        (1 - 1 / (L : ℂ)) * (∫ θ : Ω, ∑ k : κ, ∑ k' ∈ Finset.univ.erase k,
          ((A θ k * ρ).trace * (A θ k' * ρ).trace *
            (Λ * S (A θ k)).trace * (Λ * S (A θ k')).trace) ∂P) := by
  have hmemShadow := memLp_csShadow_singleRound P hAm hA hρ S hL
  have hmemTr : MemLp (fun x : Ω × (κ → ℕ) ↦
      (Λ * csShadow S (A x.1) (empiricalFreq L x.2)).trace) 2
      (singleRoundMeasure P hAm hA hρ L) :=
    (traceMulLeftCLM Λ).comp_memLp' hmemShadow
  have hintSq : Integrable (fun x : Ω × (κ → ℕ) ↦
      (Λ * csShadow S (A x.1) (empiricalFreq L x.2)).trace ^ 2)
      (singleRoundMeasure P hAm hA hρ L) := by
    have hmul : Integrable (fun x : Ω × (κ → ℕ) ↦
        (Λ * csShadow S (A x.1) (empiricalFreq L x.2)).trace *
          (Λ * csShadow S (A x.1) (empiricalFreq L x.2)).trace)
        (singleRoundMeasure P hAm hA hρ L) := hmemTr.integrable_mul hmemTr
    simpa only [sq] using hmul
  rw [singleRoundMeasure_def] at hintSq ⊢
  rw [Measure.integral_compProd hintSq]
  have hcond : (fun θ : Ω ↦
      ∫ f : κ → ℕ, (Λ * csShadow S (A θ) (empiricalFreq L f)).trace ^ 2
        ∂(shotKernel hAm hA hρ L θ)) =
      fun θ : Ω ↦
        (L : ℂ)⁻¹ * (∑ k : κ,
          (((A θ k * ρ).trace + ((L : ℂ) - 1) * (A θ k * ρ).trace ^ 2) *
            (Λ * S (A θ k)).trace ^ 2)) +
          (1 - 1 / (L : ℂ)) * (∑ k : κ, ∑ k' ∈ Finset.univ.erase k,
            ((A θ k * ρ).trace * (A θ k' * ρ).trace *
              (Λ * S (A θ k)).trace * (Λ * S (A θ k')).trace)) := by
    funext θ
    rw [integral_trace_mul_csShadow_sq_shotKernel hAm hA hρ S Λ hL θ, Finset.mul_sum,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [div_eq_inv_mul, mul_assoc]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ ↦ by ring
  have hint1 := (integrable_mseDiagTerm P hAm hA hρ S Λ L).const_mul (L : ℂ)⁻¹
  have hint2 := (integrable_mseOffDiagTerm P hAm hA hρ S Λ).const_mul (1 - 1 / (L : ℂ))
  rw [integral_congr_ae (Filter.Eventually.of_forall (congrFun hcond)),
    integral_add hint1 hint2, integral_const_mul, integral_const_mul]

private def mulComplexCLM : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun z ↦
        { toFun := fun w ↦ z * w
          map_add' := mul_add z
          map_smul' := fun r w ↦ by simp [Algebra.smul_def, mul_left_comm] }
      map_add' := fun z₁ z₂ ↦ by ext w; exact add_mul z₁ z₂ w
      map_smul' := fun r z ↦ by ext w; simp [Algebra.smul_def, mul_assoc] }
    1 fun z w ↦ by simp

/-- **Theorem 1** (`\label{lemma:MSE-multi-shots}`, `Eq. 19`, `\label{eq:MSE-multi-shots}`):
exact multishot mean squared error formula for the classical shadows observable estimator
`tr(Λ wh ρ)` across `M = Fintype.card ι ≥ 1` independent POVMs with `L ≥ 1` shots per POVM. -/
theorem integral_trace_csEstimator_sub_sq [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] [DecidableEq κ] [Fintype ι] [Nonempty ι]
    (P : Measure Ω) [IsProbabilityMeasure P] {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (hM : IsUnit (shadowChannel P hAm hA)) (Λ : Matrix d d ℂ) {L : ℕ} (hL : 0 < L) :
    let M_inv := (shadowChannelEquiv P hAm hA hM).symm
    ∫ ω : ι → Ω × (κ → ℕ),
        ((Λ * csEstimator M_inv.toLinearMap
            (fun m ↦ A (ω m).1) (fun m ↦ empiricalFreq L (ω m).2)).trace -
          (Λ * ρ).trace) ^ 2
        ∂(ensembleMeasure P hAm hA hρ L) =
      ((Fintype.card ι : ℂ) * (L : ℂ))⁻¹ *
        (∫ θ : Ω, ∑ k : κ,
          (((A θ k * ρ).trace + ((L : ℂ) - 1) * (A θ k * ρ).trace ^ 2) *
            (Λ * M_inv (A θ k)).trace ^ 2) ∂P) +
      ((1 - 1 / (L : ℂ)) / (Fintype.card ι : ℂ)) *
        (∫ θ : Ω, ∑ k : κ, ∑ k' ∈ Finset.univ.erase k,
          ((A θ k * ρ).trace * (A θ k' * ρ).trace *
            (Λ * M_inv (A θ k)).trace * (Λ * M_inv (A θ k')).trace) ∂P) -
      ((Fintype.card ι : ℂ))⁻¹ * (Λ * ρ).trace ^ 2 := by
  intro M_inv
  set S := M_inv.toLinearMap
  set μ := ensembleMeasure (ι := ι) P hAm hA hρ L
  set μ₁ := singleRoundMeasure P hAm hA hρ L
  set lam0 : ℂ := (Λ * ρ).trace
  set Z : ι → (ι → Ω × (κ → ℕ)) → ℂ := fun m ω ↦
    (Λ * csShadow S (A (ω m).1) (empiricalFreq L (ω m).2)).trace
  set Y : ι → (ι → Ω × (κ → ℕ)) → ℂ := fun m ω ↦ Z m ω - lam0
  have hMcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hZ1_meas : Measurable (fun x : Ω × (κ → ℕ) ↦
      (Λ * csShadow S (A x.1) (empiricalFreq L x.2)).trace) := by
    have hcs : (fun x : Ω × (κ → ℕ) ↦
        (Λ * csShadow S (A x.1) (empiricalFreq L x.2)).trace) =
        (traceMulLeftCLM Λ) ∘
          (({ S with cont := S.continuous_of_finiteDimensional } :
              Matrix d d ℂ →L[ℂ] Matrix d d ℂ) ∘
            fun x ↦ povmAdjoint (A x.1) (realVecToC (empiricalFreq L x.2))) := by
      funext x
      rw [csShadow_def]
      rfl
    rw [hcs]
    refine (traceMulLeftCLM Λ).continuous.measurable.comp
      ((({ S with cont := S.continuous_of_finiteDimensional } :
          Matrix d d ℂ →L[ℂ] Matrix d d ℂ).continuous.measurable).comp ?_)
    have hHerm : ∀ θ k, (A θ k).IsHermitian := fun θ k ↦ ((hA θ).1 k).isHermitian
    have hfun : (fun x : Ω × (κ → ℕ) ↦
        povmAdjoint (A x.1) (realVecToC (empiricalFreq L x.2))) =
        fun x ↦ ∑ k : κ, (empiricalFreq L x.2 k : ℂ) • A x.1 k :=
      funext fun x ↦ povmAdjoint_realVecToC (hHerm x.1) _
    rw [hfun]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    have hkA : Measurable (fun x : Ω × (κ → ℕ) ↦ A x.1 k) :=
      ((measurable_pi_apply k).comp hAm).comp measurable_fst
    have hkf : Measurable (fun x : Ω × (κ → ℕ) ↦ (empiricalFreq L x.2 k : ℂ)) := by
      simp_rw [empiricalFreq_apply]
      have hreal : Measurable (fun x : Ω × (κ → ℕ) ↦ (x.2 k : ℝ) / (L : ℝ)) :=
        ((measurable_from_nat.comp ((measurable_pi_apply k).comp measurable_snd)).div_const _)
      exact Complex.continuous_ofReal.measurable.comp hreal
    exact hkf.smul hkA
  have hZ1_mem : MemLp (fun x : Ω × (κ → ℕ) ↦
      (Λ * csShadow S (A x.1) (empiricalFreq L x.2)).trace) 2 μ₁ :=
    (traceMulLeftCLM Λ).comp_memLp' (memLp_csShadow_singleRound P hAm hA hρ S hL)
  have hZ_mem (m : ι) : MemLp (Z m) 2 μ := by
    dsimp only [μ]
    rw [ensembleMeasure_def]
    exact hZ1_mem.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ μ₁) m)
  have hY_mem (m : ι) : MemLp (Y m) 2 μ := (hZ_mem m).sub (memLp_const lam0)
  have hZ_mean (m : ι) : ∫ ω, Z m ω ∂μ = lam0 := by
    dsimp only [Z, μ]
    rw [ensembleMeasure_def,
      integral_comp_eval (μ := fun _ : ι ↦ μ₁) (i := m)
        (hZ1_meas.aestronglyMeasurable (μ := μ₁))]
    have hintShadow := integrable_csShadow_singleRound P hAm hA hρ S hL
    have hcomm := ((traceMulLeftCLM Λ).integral_comp_comm hintShadow).symm
    have heval : ∀ X : Matrix d d ℂ, traceMulLeftCLM Λ X = (Λ * X).trace := fun _ ↦ rfl
    simp_rw [← heval]
    rw [← hcomm, heval]
    dsimp only [S, M_inv, μ₁, lam0]
    rw [integral_csShadow_singleRound P hAm hA hρ hM hL]
  have hY_mean (m : ι) : ∫ ω, Y m ω ∂μ = 0 := by
    dsimp only [Y]
    rw [integral_sub ((hZ_mem m).integrable one_le_two) (integrable_const lam0), hZ_mean m,
      integral_const, probReal_univ, one_smul, sub_self]
  have hY_indep : iIndepFun Y μ := by
    have h1 : Measurable (fun x : Ω × (κ → ℕ) ↦
        (Λ * csShadow S (A x.1) (empiricalFreq L x.2)).trace - lam0) :=
      hZ1_meas.sub measurable_const
    dsimp only [Y, Z, μ]
    rw [ensembleMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi fun _ ↦ h1.aemeasurable
  have hcross : ∀ m m' : ι, m ≠ m' → ∫ ω, Y m ω * Y m' ω ∂μ = 0 := fun m m' hne ↦ by
    have hind := hY_indep.indepFun hne
    have hbilin := hind.integral_bilin ((hY_mem m).integrable one_le_two)
      ((hY_mem m').integrable one_le_two) mulComplexCLM
    have heval : ∀ z w : ℂ, mulComplexCLM z w = z * w := fun _ _ ↦ rfl
    simp_rw [heval] at hbilin
    rw [hbilin, hY_mean m, zero_mul]
  have hint_prod : ∀ m m' : ι, Integrable (fun ω ↦ Y m ω * Y m' ω) μ :=
    fun m m' ↦ (hY_mem m).integrable_mul (hY_mem m')
  have hrewrite_est : ∀ ω : ι → Ω × (κ → ℕ),
      ((Λ * csEstimator S (fun m ↦ A (ω m).1) (fun m ↦ empiricalFreq L (ω m).2)).trace - lam0) ^ 2 =
        ((Fintype.card ι : ℂ) ^ 2)⁻¹ * ∑ m : ι, ∑ m' : ι, Y m ω * Y m' ω := fun ω ↦ by
    have htr :
        (Λ * csEstimator S (fun m ↦ A (ω m).1) (fun m ↦ empiricalFreq L (ω m).2)).trace - lam0 =
          (Fintype.card ι : ℂ)⁻¹ * ∑ m : ι, Y m ω := by
      simp only [csEstimator_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_sum, Matrix.trace_sum, Y, Z, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [mul_sub, inv_mul_cancel_left₀ hMcard]
    rw [htr, mul_pow, inv_pow]
    congr 1
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [hrewrite_est]
  rw [integral_const_mul,
    integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun m' _ ↦ hint_prod m m']
  have hsum_diag : (∑ m : ι, ∫ ω, ∑ m' : ι, Y m ω * Y m' ω ∂μ) =
      ∑ m : ι, ∫ ω, (Y m ω) ^ 2 ∂μ := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_finsetSum _ fun m' _ ↦ hint_prod m m',
      Finset.sum_eq_single m (fun m' _ hm' ↦ hcross m m' hm'.symm)
        (fun hm ↦ (hm (Finset.mem_univ m)).elim)]
    simp_rw [sq]
  rw [hsum_diag]
  have hYm_sq : ∀ m : ι,
      ∫ ω, (Y m ω) ^ 2 ∂μ = (∫ x, (Λ * csShadow S (A x.1) (empiricalFreq L x.2)).trace ^ 2 ∂μ₁) -
        lam0 ^ 2 := fun m ↦ by
    have hexp_pt : (fun ω ↦ (Y m ω) ^ 2) =
        fun ω ↦ ((Z m ω) ^ 2 - 2 * lam0 * Z m ω) + lam0 ^ 2 := funext fun ω ↦ by dsimp [Y]; ring
    have hintZ2 : Integrable (fun ω ↦ (Z m ω) ^ 2) μ := by
      have hmul : Integrable (fun ω ↦ Z m ω * Z m ω) μ := (hZ_mem m).integrable_mul (hZ_mem m)
      simpa only [sq] using hmul
    have hintZ1 : Integrable (fun ω ↦ 2 * lam0 * Z m ω) μ :=
      ((hZ_mem m).integrable one_le_two).const_mul (2 * lam0)
    have hintDiff : Integrable (fun ω ↦ (Z m ω) ^ 2 - 2 * lam0 * Z m ω) μ := hintZ2.sub hintZ1
    rw [hexp_pt, integral_add hintDiff (integrable_const _),
      integral_sub hintZ2 hintZ1, integral_const_mul, hZ_mean m, integral_const, probReal_univ,
      one_smul]
    have hZ2_eval : ∫ ω, (Z m ω) ^ 2 ∂μ =
        ∫ x, (Λ * csShadow S (A x.1) (empiricalFreq L x.2)).trace ^ 2 ∂μ₁ := by
      dsimp only [Z, μ]
      rw [ensembleMeasure_def, integral_comp_eval (μ := fun _ : ι ↦ μ₁) (i := m)
        ((hZ1_meas.pow_const 2).aestronglyMeasurable (μ := μ₁))]
    rw [hZ2_eval]
    ring
  simp_rw [hYm_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [integral_trace_mul_csShadow_sq_singleRound P hAm hA hρ S Λ hL]
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  dsimp only [S, lam0]
  have hcoer : ∀ X : Matrix d d ℂ, (M_inv.toLinearMap X : Matrix d d ℂ) = M_inv X := fun _ ↦ rfl
  simp_rw [hcoer]
  set J₁ : ℂ := ∫ θ : Ω, ∑ k : κ,
    (((A θ k * ρ).trace + ((L : ℂ) - 1) * (A θ k * ρ).trace ^ 2) *
      (Λ * M_inv (A θ k)).trace ^ 2) ∂P
  set J₂ : ℂ := ∫ θ : Ω, ∑ k : κ, ∑ k' ∈ Finset.univ.erase k,
    ((A θ k * ρ).trace * (A θ k' * ρ).trace *
      (Λ * M_inv (A θ k)).trace * (Λ * M_inv (A θ k')).trace) ∂P
  set J₃ : ℂ := (Λ * ρ).trace
  field_simp [hMcard, hL0]

/-- **Theorem 1, Real-Valued MSE Specialization** (`\label{lemma:MSE-multi-shots}`, `Eq. 19`):
when the observable `Λ` is Hermitian (`hΛ : Λ.IsHermitian`), both `tr(Λ wh ρ)` and `tr(Λ ρ)` are
real and the real-valued mean squared error equals the real expression of Eq. (19). -/
theorem integral_re_trace_csEstimator_sub_sq [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] [DecidableEq κ] [Fintype ι] [Nonempty ι]
    (P : Measure Ω) [IsProbabilityMeasure P] {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (hM : IsUnit (shadowChannel P hAm hA)) {Λ : Matrix d d ℂ} (hΛ : Λ.IsHermitian)
    {L : ℕ} (hL : 0 < L) :
    let M_inv := (shadowChannelEquiv P hAm hA hM).symm
    ∫ ω : ι → Ω × (κ → ℕ),
        (((Λ * csEstimator M_inv.toLinearMap
            (fun m ↦ A (ω m).1) (fun m ↦ empiricalFreq L (ω m).2)).trace).re -
          ((Λ * ρ).trace).re) ^ 2
        ∂(ensembleMeasure P hAm hA hρ L) =
      ((Fintype.card ι : ℝ) * (L : ℝ))⁻¹ *
        (∫ θ : Ω, ∑ k : κ,
          ((bornProb (A θ) ρ k + ((L : ℝ) - 1) * (bornProb (A θ) ρ k) ^ 2) *
            (((Λ * M_inv (A θ k)).trace).re) ^ 2) ∂P) +
      ((1 - 1 / (L : ℝ)) / (Fintype.card ι : ℝ)) *
        (∫ θ : Ω, ∑ k : κ, ∑ k' ∈ Finset.univ.erase k,
          (bornProb (A θ) ρ k * bornProb (A θ) ρ k' *
            ((Λ * M_inv (A θ k)).trace).re * ((Λ * M_inv (A θ k')).trace).re) ∂P) -
      ((Fintype.card ι : ℝ))⁻¹ * (((Λ * ρ).trace).re) ^ 2 := by
  intro M_inv
  have hreal_tr : ∀ {X : Matrix d d ℂ}, X.IsHermitian → (((Λ * X).trace).re : ℂ) = (Λ * X).trace :=
    fun {X} hX ↦ by
      have hconj : star (Λ * X).trace = (Λ * X).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hΛ.eq, hX.eq,
          Matrix.trace_mul_comm]
      exact Complex.conj_eq_iff_re.mp hconj
  have hMinv_herm : ∀ {X : Matrix d d ℂ}, X.IsHermitian → (M_inv X).IsHermitian :=
    fun hX ↦ isHermitian_shadowChannelEquiv_symm P hAm hA hM hX
  have hEst_herm : ∀ ω : ι → Ω × (κ → ℕ),
      (csEstimator M_inv.toLinearMap (fun m ↦ A (ω m).1)
        (fun m ↦ empiricalFreq L (ω m).2)).IsHermitian := fun ω ↦
    isHermitian_csEstimator (fun _ hX ↦ hMinv_herm hX)
      (fun m k ↦ ((hA (ω m).1).1 k).isHermitian) _
  have hmain := congrArg Complex.re
    (integral_trace_csEstimator_sub_sq (ι := ι) P hAm hA hρ hM Λ hL)
  have hlhs :
      (∫ ω : ι → Ω × (κ → ℕ),
          ((Λ * csEstimator M_inv.toLinearMap
              (fun m ↦ A (ω m).1) (fun m ↦ empiricalFreq L (ω m).2)).trace -
            (Λ * ρ).trace) ^ 2
          ∂(ensembleMeasure P hAm hA hρ L)).re =
        ∫ ω : ι → Ω × (κ → ℕ),
          (((Λ * csEstimator M_inv.toLinearMap
              (fun m ↦ A (ω m).1) (fun m ↦ empiricalFreq L (ω m).2)).trace).re -
            ((Λ * ρ).trace).re) ^ 2
          ∂(ensembleMeasure P hAm hA hρ L) := by
    let g : (ι → Ω × (κ → ℕ)) → ℝ := fun ω ↦
      (((Λ * csEstimator M_inv.toLinearMap
          (fun m ↦ A (ω m).1) (fun m ↦ empiricalFreq L (ω m).2)).trace).re -
        ((Λ * ρ).trace).re) ^ 2
    have hfn :
        (fun ω : ι → Ω × (κ → ℕ) ↦
          ((Λ * csEstimator M_inv.toLinearMap
              (fun m ↦ A (ω m).1) (fun m ↦ empiricalFreq L (ω m).2)).trace -
            (Λ * ρ).trace) ^ 2) =
        fun ω ↦ (g ω : ℂ) := by
      funext ω
      dsimp only [g]
      push_cast
      rw [hreal_tr (hEst_herm ω), hreal_tr hρ.isHermitian]
    have hcast :
        (∫ ω : ι → Ω × (κ → ℕ), (g ω : ℂ) ∂(ensembleMeasure P hAm hA hρ L)) =
          ((∫ ω : ι → Ω × (κ → ℕ), g ω ∂(ensembleMeasure P hAm hA hρ L) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hfn, hcast, Complex.ofReal_re]
  have hdiag :
      (∫ θ : Ω, ∑ k : κ,
        (((A θ k * ρ).trace + ((L : ℂ) - 1) * (A θ k * ρ).trace ^ 2) *
          (Λ * M_inv (A θ k)).trace ^ 2) ∂P) =
      ((∫ θ : Ω, ∑ k : κ,
        ((bornProb (A θ) ρ k + ((L : ℝ) - 1) * (bornProb (A θ) ρ k) ^ 2) *
          (((Λ * M_inv (A θ k)).trace).re) ^ 2) ∂P : ℝ) : ℂ) := by
    let g : Ω → ℝ := fun θ ↦ ∑ k : κ,
      ((bornProb (A θ) ρ k + ((L : ℝ) - 1) * (bornProb (A θ) ρ k) ^ 2) *
        (((Λ * M_inv (A θ k)).trace).re) ^ 2)
    have hcast : ((∫ θ : Ω, g θ ∂P : ℝ) : ℂ) = ∫ θ : Ω, (g θ : ℂ) ∂P := integral_ofReal.symm
    change _ = ((∫ θ : Ω, g θ ∂P : ℝ) : ℂ)
    rw [hcast]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only [g]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := ((hA θ).1 k).isHermitian
    rw [bornProb_ofReal hk hρ.isHermitian, hreal_tr (hMinv_herm hk)]
  have hoff :
      (∫ θ : Ω, ∑ k : κ, ∑ k' ∈ Finset.univ.erase k,
        ((A θ k * ρ).trace * (A θ k' * ρ).trace *
          (Λ * M_inv (A θ k)).trace * (Λ * M_inv (A θ k')).trace) ∂P) =
      ((∫ θ : Ω, ∑ k : κ, ∑ k' ∈ Finset.univ.erase k,
        (bornProb (A θ) ρ k * bornProb (A θ) ρ k' *
          ((Λ * M_inv (A θ k)).trace).re * ((Λ * M_inv (A θ k')).trace).re) ∂P : ℝ) : ℂ) := by
    let g : Ω → ℝ := fun θ ↦ ∑ k : κ, ∑ k' ∈ Finset.univ.erase k,
      (bornProb (A θ) ρ k * bornProb (A θ) ρ k' *
        ((Λ * M_inv (A θ k)).trace).re * ((Λ * M_inv (A θ k')).trace).re)
    have hcast : ((∫ θ : Ω, g θ ∂P : ℝ) : ℂ) = ∫ θ : Ω, (g θ : ℂ) ∂P := integral_ofReal.symm
    change _ = ((∫ θ : Ω, g θ ∂P : ℝ) : ℂ)
    rw [hcast]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only [g]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
    have hk := ((hA θ).1 k).isHermitian
    have hk' := ((hA θ).1 k').isHermitian
    rw [bornProb_ofReal hk hρ.isHermitian, bornProb_ofReal hk' hρ.isHermitian,
      hreal_tr (hMinv_herm hk), hreal_tr (hMinv_herm hk')]
  have hconst : (Λ * ρ).trace ^ 2 = ((((Λ * ρ).trace).re ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [hreal_tr hρ.isHermitian]
  rw [hlhs, hdiag, hoff, hconst] at hmain
  have hrhs_cast :
      (((Fintype.card ι : ℂ) * (L : ℂ))⁻¹ *
        ((∫ θ : Ω, ∑ k : κ,
          ((bornProb (A θ) ρ k + ((L : ℝ) - 1) * (bornProb (A θ) ρ k) ^ 2) *
             (((Λ * M_inv (A θ k)).trace).re) ^ 2) ∂P : ℝ) : ℂ) +
      ((1 - 1 / (L : ℂ)) / (Fintype.card ι : ℂ)) *
        ((∫ θ : Ω, ∑ k : κ, ∑ k' ∈ Finset.univ.erase k,
          (bornProb (A θ) ρ k * bornProb (A θ) ρ k' *
            ((Λ * M_inv (A θ k)).trace).re * ((Λ * M_inv (A θ k')).trace).re) ∂P : ℝ) : ℂ) -
      ((Fintype.card ι : ℂ))⁻¹ * ((((Λ * ρ).trace).re ^ 2 : ℝ) : ℂ)).re =
      ((Fintype.card ι : ℝ) * (L : ℝ))⁻¹ *
        (∫ θ : Ω, ∑ k : κ,
          ((bornProb (A θ) ρ k + ((L : ℝ) - 1) * (bornProb (A θ) ρ k) ^ 2) *
            (((Λ * M_inv (A θ k)).trace).re) ^ 2) ∂P) +
      ((1 - 1 / (L : ℝ)) / (Fintype.card ι : ℝ)) *
        (∫ θ : Ω, ∑ k : κ, ∑ k' ∈ Finset.univ.erase k,
          (bornProb (A θ) ρ k * bornProb (A θ) ρ k' *
            ((Λ * M_inv (A θ k)).trace).re * ((Λ * M_inv (A θ k')).trace).re) ∂P) -
      ((Fintype.card ι : ℝ))⁻¹ * (((Λ * ρ).trace).re) ^ 2 := by
    set I₁ : ℝ := ∫ θ : Ω, ∑ k : κ,
      ((bornProb (A θ) ρ k + ((L : ℝ) - 1) * (bornProb (A θ) ρ k) ^ 2) *
        (((Λ * M_inv (A θ k)).trace).re) ^ 2) ∂P
    set I₂ : ℝ := ∫ θ : Ω, ∑ k : κ, ∑ k' ∈ Finset.univ.erase k,
      (bornProb (A θ) ρ k * bornProb (A θ) ρ k' *
        ((Λ * M_inv (A θ k)).trace).re * ((Λ * M_inv (A θ k')).trace).re) ∂P
    set I₃ : ℝ := (((Λ * ρ).trace).re) ^ 2
    have hc :
        (((Fintype.card ι : ℂ) * (L : ℂ))⁻¹ * (I₁ : ℂ) +
          ((1 - 1 / (L : ℂ)) / (Fintype.card ι : ℂ)) * (I₂ : ℂ) -
          ((Fintype.card ι : ℂ))⁻¹ * (I₃ : ℂ)) =
        ((((Fintype.card ι : ℝ) * (L : ℝ))⁻¹ * I₁ +
          ((1 - 1 / (L : ℝ)) / (Fintype.card ι : ℝ)) * I₂ -
          ((Fintype.card ι : ℝ))⁻¹ * I₃ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hc, Complex.ofReal_re]
  rwa [hrhs_cast] at hmain

/-- **Single-Shot (`L = 1`) Specialization of Theorem 1**: for `L = 1`, the `(L - 1)` quadratic
term and the `(1 - 1 / L)` off-diagonal cross-sum vanish identically. -/
theorem integral_trace_csEstimator_sub_sq_one_shot [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] [Fintype ι] [Nonempty ι]
    (P : Measure Ω) [IsProbabilityMeasure P] {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (hM : IsUnit (shadowChannel P hAm hA)) (Λ : Matrix d d ℂ) :
    let M_inv := (shadowChannelEquiv P hAm hA hM).symm
    ∫ ω : ι → Ω × (κ → ℕ),
        ((Λ * csEstimator M_inv.toLinearMap
            (fun m ↦ A (ω m).1) (fun m ↦ empiricalFreq 1 (ω m).2)).trace -
          (Λ * ρ).trace) ^ 2
        ∂(ensembleMeasure P hAm hA hρ 1) =
      (Fintype.card ι : ℂ)⁻¹ *
        (∫ θ : Ω, ∑ k : κ, (A θ k * ρ).trace * (Λ * M_inv (A θ k)).trace ^ 2 ∂P) -
      (Fintype.card ι : ℂ)⁻¹ * (Λ * ρ).trace ^ 2 := by
  classical
  intro M_inv
  have h := integral_trace_csEstimator_sub_sq (ι := ι) P hAm hA hρ hM Λ Nat.one_pos
  dsimp only at h
  simpa using h

/-- **Single-Shot (`L = 1`) Self-Adjoint Shadow-Norm Form** (Section 4.4 / Huang–Kueng–Preskill
Lemma S1): using self-adjointness of `M⁻¹` (`inner_shadowChannelEquiv_symm_comm`),
`tr(Λ M⁻¹(A_k)) = tr(M⁻¹(Λ) A_k)` when `Λ` is Hermitian, reducing the single-shot MSE to
`(1 / M) E[∑_k tr(A_k ρ) (tr(M⁻¹(Λ) A_k))^2] - (1 / M) (tr(Λ ρ))^2`. -/
theorem integral_trace_csEstimator_sub_sq_one_shot_selfAdjoint [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype κ] [Fintype ι] [Nonempty ι]
    (P : Measure Ω) [IsProbabilityMeasure P] {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (hM : IsUnit (shadowChannel P hAm hA)) {Λ : Matrix d d ℂ} (hΛ : Λ.IsHermitian) :
    let M_inv := (shadowChannelEquiv P hAm hA hM).symm
    ∫ ω : ι → Ω × (κ → ℕ),
        ((Λ * csEstimator M_inv.toLinearMap
            (fun m ↦ A (ω m).1) (fun m ↦ empiricalFreq 1 (ω m).2)).trace -
          (Λ * ρ).trace) ^ 2
        ∂(ensembleMeasure P hAm hA hρ 1) =
      (Fintype.card ι : ℂ)⁻¹ *
        (∫ θ : Ω, ∑ k : κ, (A θ k * ρ).trace * (M_inv Λ * A θ k).trace ^ 2 ∂P) -
      (Fintype.card ι : ℂ)⁻¹ * (Λ * ρ).trace ^ 2 := by
  intro M_inv
  rw [integral_trace_csEstimator_sub_sq_one_shot P hAm hA hρ hM Λ]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
  congr 2
  open scoped Matrix.Norms.Frobenius in
  have hsa := inner_shadowChannelEquiv_symm_comm P hAm hA hM Λ (A θ k)
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hΛ.eq,
    (isHermitian_shadowChannelEquiv_symm P hAm hA hM hΛ).eq] at hsa
  exact hsa

end SingleRoundAndEnsembleMSE

end Papers.arxiv_2310_16921
