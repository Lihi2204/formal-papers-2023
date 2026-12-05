module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.QuantumStates

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erratum Refutations for Corollary `\label{MainAppl}`

Standard-Lean-axioms disproofs of the two compiled errata in Corollary `\label{MainAppl}` of
`arXiv:2307.11439v1`:

1. `not_mainAppl_S3_literal_factor`: with the literal factor $2\sqrt{(2k)!\,k!\,(c + \Re c')}$
   at `tensor-hyper.tex:186, 599` (instead of $\sqrt{(2k)!\,k!\,2(c + \Re c')}$ at `605`), the
   limiting second moment at $k = 1$ for real Ginibre $(1, 1)$ is $1/2 \ne 1$, refuting weak
   convergence to `dilutedSCMeasure 1`.
2. `not_mainAppl_c_add_re_eq_zero`: Corollary `\label{MainAppl}` omits $c + \Re c' > 0$; taking
   $i M_N^{\mathrm{real}}$ with parameter $(1, -1)$ gives $c + \Re c' = 0$, vanishing literal
   normalization, and empirical spectral measure $\delta_0 \ne \text{dilutedSCMeasure}\,k$.

## Main declarations

- `not_mainAppl_S3_literal_factor`: refutation of the literal factor in $S_{3,N}$.
- `iRealGinibreTensor`, `isRandomTensorModel_iRealGinibre`, `not_mainAppl_c_add_re_eq_zero`:
  refutation of Corollary `\label{MainAppl}` item 2 when $c + \Re c' = 0$.

## Source correspondence

Disproves the literal unpositivity / prefactor versions of Corollary `\label{MainAppl}` item 2 in
`arXiv:2307.11439v1` (`tensor-hyper.tex:186, 599`).

## Formalization Notes

See module summary and `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix Topology

namespace Papers.arxiv_2307_11439

section MainApplErrataDisproofs

private noncomputable def bcfMinSq16 : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ ↦ min (x ^ 2) 16) (by fun_prop) 16
    fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (sq_nonneg x) (by norm_num))]
      exact min_le_right _ _

private lemma integral_bcfMinSq16_dilutedSC (k : ℕ) :
    ∫ x : ℝ, bcfMinSq16 x ∂(dilutedSCMeasure k : Measure ℝ) = (Nat.factorial k : ℝ)⁻¹ := by
  have hae : (fun x : ℝ ↦ bcfMinSq16 x) =ᵐ[(dilutedSCMeasure k : Measure ℝ)]
      fun x : ℝ ↦ x ^ 2 := by
    filter_upwards [ae_iff.mpr (dilutedSCMeasure_compl_Icc_eq_zero k)] with x hx
    change min (x ^ 2) 16 = x ^ 2
    rw [min_eq_left]
    nlinarith [hx.1, hx.2]
  rw [integral_congr_ae hae, show (2 : ℕ) = 2 * 1 by rfl,
    integral_pow_two_mul_dilutedSCMeasure k 1 le_rfl, catalan_one, Nat.cast_one, mul_one]

/-- Disproof of the literal `2 * √(...)` normalization in Corollary `\label{MainAppl}`
(`tensor-hyper.tex:186` and `599`): for `k = 1` and real Ginibre (`c = 1`, `c' = 1`),
`hermSymTensorMatLiteral` has limiting second moment `1 / 2 ≠ 1`, refuting weak convergence
to `dilutedSCMeasure 1`. -/
theorem not_mainAppl_S3_literal_factor :
    ¬ Tendsto
      (fun N ↦
        have := (isRandomTensorModel_realGinibre (le_refl 1)).isProb (N + 1)
        avgSpectralMeasure (realGinibreMeasure 1 (N + 1))
          (fun ω ↦ hermSymTensorMatLiteral (N + 1) 1 1 1 (realGinibreTensor 1 (N + 1) ω))
          (fun ω ↦ hermSymTensorMatLiteral_isHermitian _ _ _ _ _)
          (by
            have heq : (fun ω ↦ hermSymTensorMatLiteral (N + 1) 1 1 1
                (realGinibreTensor 1 (N + 1) ω)) =
                fun ω ↦ evalTensor (N + 1) (realGinibreTensor 1 (N + 1) ω)
                  (hermSymLiteralFreeWord 1 1 1) := by
              funext ω; rw [evalTensor_hermSymLiteralFreeWord]
            rw [heq]
            exact aemeasurable_evalTensor (isRandomTensorModel_realGinibre le_rfl) (N + 1) _))
      atTop (𝓝 (dilutedSCMeasure 1)) := by
  intro hconv
  have hM := isRandomTensorModel_realGinibre (le_refl 1)
  have hprob : ∀ N, IsProbabilityMeasure (realGinibreMeasure 1 N) := fun N ↦ hM.isProb N
  have hre : (0 : ℝ) < 1 + (1 : ℂ).re := by norm_num
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv bcfMinSq16
  rw [integral_bcfMinSq16_dilutedSC 1, Nat.factorial_one, Nat.cast_one, inv_one] at h1
  have hscale : ∀ (N : ℕ) (T : (Fin (2 * 1) → Fin N) → ℂ),
      hermSymTensorMatLiteral N 1 1 1 T =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • hermSymTensorMat N 1 1 1 T := fun N T ↦ by
    rw [hermSymTensorMatLiteral_def, hermSymTensorMat_def, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    have h4 : (2 : ℝ) * Real.sqrt (((Nat.factorial (2 * 1) * Nat.factorial 1 : ℕ) : ℝ) *
        (1 + (1 : ℂ).re)) = 4 := by
      have hsq : ((Nat.factorial (2 * 1) * Nat.factorial 1 : ℕ) : ℝ) *
          (1 + (1 : ℂ).re) = 2 ^ 2 := by norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
      norm_num
    have h8 : Real.sqrt (((Nat.factorial (2 * 1) * Nat.factorial 1 : ℕ) : ℝ) * 2 *
        (1 + (1 : ℂ).re)) = 2 * Real.sqrt 2 := by
      have : ((Nat.factorial (2 * 1) * Nat.factorial 1 : ℕ) : ℝ) * 2 * (1 + (1 : ℂ).re) =
          (2 ^ 2) * 2 := by norm_num
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [h4, h8, ← mul_inv, mul_comm (Real.sqrt 2), mul_assoc, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hmeas_rep : ∀ N, AEMeasurable (fun ω ↦ evalTensor (N + 1)
      (realGinibreTensor 1 (N + 1) ω) (hermSymFreeWord 1 1 1))
      (realGinibreMeasure 1 (N + 1)) := fun N ↦ aemeasurable_evalTensor hM (N + 1) _
  have hmeas_lit : ∀ N, AEMeasurable (fun ω ↦ evalTensor (N + 1)
      (realGinibreTensor 1 (N + 1) ω) (hermSymLiteralFreeWord 1 1 1))
      (realGinibreMeasure 1 (N + 1)) := fun N ↦ aemeasurable_evalTensor hM (N + 1) _
  have h2_rep :
      Tendsto (fun N ↦ ∫ x : ℝ, x ^ 2 ∂(avgSpectralMeasure (realGinibreMeasure 1 (N + 1))
          (fun ω ↦ hermSymTensorMat (N + 1) 1 1 1 (realGinibreTensor 1 (N + 1) ω))
          (fun ω ↦ hermSymTensorMat_isHermitian _ _ _ _ _)
          (by simpa [evalTensor_hermSymFreeWord] using hmeas_rep N) : Measure ℝ))
        atTop (𝓝 1) := by
    have heval := tendsto_condExpCoeff_limitCondExp (le_refl 1) hM
      ((hermSymFreeWord 1 1 1) ^ 2) 1
    simp_rw [condExpCoeff_coeff] at heval
    have htr : ∀ N ω,
        evalTensor N (realGinibreTensor 1 N ω) ((hermSymFreeWord 1 1 1) ^ 2) *
            (permMatrix N 1 1)ᴴ =
          evalTensor N (realGinibreTensor 1 N ω) ((hermSymFreeWord 1 1 1) ^ 2) := fun N ω ↦ by
      rw [permMatrix_one, Matrix.conjTranspose_one, Matrix.mul_one]
    simp_rw [htr] at heval
    have hshift := (Complex.continuous_re.tendsto _).comp
      (heval.comp (tendsto_add_atTop_nat 1))
    have hval :
        ((limitCondExp (le_refl 1) hM (limitMk 1 ((hermSymFreeWord 1 1 1) ^ 2))).coeff 1).re =
          (1 : ℝ) := by
      have hmk : limitMk 1 ((hermSymFreeWord 1 1 1) ^ 2) =
          limitHermSym3 1 1 1 ^ (2 * 1) := by
        simp [limitMk_hermSymFreeWord]
      rw [← unitCoeff_def, ← limitSkProbSpace_condExp (le_refl 1) hM,
        ← SkProbSpace.canonicalState_def, hmk,
        canonicalState_limitHermSym3_pow_even (le_refl 1) hM hre le_rfl]
      simp [catalan_one]
    rw [hval] at hshift
    refine hshift.congr fun N ↦ ?_
    have hAB :
        (fun ω ↦ hermSymTensorMat (N + 1) 1 1 1 (realGinibreTensor 1 (N + 1) ω)) =
          fun ω ↦ evalTensor (N + 1) (realGinibreTensor 1 (N + 1) ω)
            (hermSymFreeWord 1 1 1) := by
      funext ω; rw [evalTensor_hermSymFreeWord]
    have hcongr := integral_pow_avgSpectralMeasure_evalTensor hM N (hermSymFreeWord 1 1 1)
      (fun ω ↦ by
        have h := hermSymTensorMat_isHermitian (N + 1) 1 1 1 (realGinibreTensor 1 (N + 1) ω)
        rwa [← evalTensor_hermSymFreeWord (N + 1) 1 1 1] at h)
      (hmeas_rep N) 2
    rw [avgSpectralMeasure_congr _ hAB _ _ _ (hmeas_rep N)]
    exact hcongr.symm
  have h2_lit :
      Tendsto (fun N ↦ ∫ x : ℝ, x ^ 2 ∂(avgSpectralMeasure (realGinibreMeasure 1 (N + 1))
          (fun ω ↦ hermSymTensorMatLiteral (N + 1) 1 1 1 (realGinibreTensor 1 (N + 1) ω))
          (fun ω ↦ hermSymTensorMatLiteral_isHermitian _ _ _ _ _)
          (by simpa [evalTensor_hermSymLiteralFreeWord] using hmeas_lit N) : Measure ℝ))
        atTop (𝓝 ((2 : ℝ)⁻¹)) := by
    have heq : ∀ N,
        ∫ x : ℝ, x ^ 2 ∂(avgSpectralMeasure (realGinibreMeasure 1 (N + 1))
          (fun ω ↦ hermSymTensorMatLiteral (N + 1) 1 1 1 (realGinibreTensor 1 (N + 1) ω))
          (fun ω ↦ hermSymTensorMatLiteral_isHermitian _ _ _ _ _)
          (by simpa [evalTensor_hermSymLiteralFreeWord] using hmeas_lit N) : Measure ℝ) =
        (2 : ℝ)⁻¹ *
          ∫ x : ℝ, x ^ 2 ∂(avgSpectralMeasure (realGinibreMeasure 1 (N + 1))
            (fun ω ↦ hermSymTensorMat (N + 1) 1 1 1 (realGinibreTensor 1 (N + 1) ω))
            (fun ω ↦ hermSymTensorMat_isHermitian _ _ _ _ _)
            (by simpa [evalTensor_hermSymFreeWord] using hmeas_rep N) : Measure ℝ) := fun N ↦ by
      have hm_lit2 : Integrable (fun ω ↦
          ((hermSymTensorMatLiteral (N + 1) 1 1 1 (realGinibreTensor 1 (N + 1) ω)) ^ 2).trace)
          (realGinibreMeasure 1 (N + 1)) := by
        have : (fun ω ↦
            ((hermSymTensorMatLiteral (N + 1) 1 1 1 (realGinibreTensor 1 (N + 1) ω)) ^ 2).trace) =
            fun ω ↦ (evalTensor (N + 1) (realGinibreTensor 1 (N + 1) ω)
              ((hermSymLiteralFreeWord 1 1 1) ^ 2)).trace := by
          funext ω; rw [map_pow, evalTensor_hermSymLiteralFreeWord]
        rw [this]; exact integrable_trace_evalTensor hM (N + 1) _
      have hm_lit4 : Integrable (fun ω ↦
          ((hermSymTensorMatLiteral (N + 1) 1 1 1
            (realGinibreTensor 1 (N + 1) ω)) ^ (2 * 2)).trace)
          (realGinibreMeasure 1 (N + 1)) := by
        have : (fun ω ↦
            ((hermSymTensorMatLiteral (N + 1) 1 1 1
              (realGinibreTensor 1 (N + 1) ω)) ^ (2 * 2)).trace) =
            fun ω ↦ (evalTensor (N + 1) (realGinibreTensor 1 (N + 1) ω)
              ((hermSymLiteralFreeWord 1 1 1) ^ (2 * 2))).trace := by
          funext ω; rw [map_pow, evalTensor_hermSymLiteralFreeWord]
        rw [this]; exact integrable_trace_evalTensor hM (N + 1) _
      have hm_rep2 : Integrable (fun ω ↦
          ((hermSymTensorMat (N + 1) 1 1 1 (realGinibreTensor 1 (N + 1) ω)) ^ 2).trace)
          (realGinibreMeasure 1 (N + 1)) := by
        have : (fun ω ↦
            ((hermSymTensorMat (N + 1) 1 1 1 (realGinibreTensor 1 (N + 1) ω)) ^ 2).trace) =
            fun ω ↦ (evalTensor (N + 1) (realGinibreTensor 1 (N + 1) ω)
              ((hermSymFreeWord 1 1 1) ^ 2)).trace := by
          funext ω; rw [map_pow, evalTensor_hermSymFreeWord]
        rw [this]; exact integrable_trace_evalTensor hM (N + 1) _
      have hm_rep4 : Integrable (fun ω ↦
          ((hermSymTensorMat (N + 1) 1 1 1 (realGinibreTensor 1 (N + 1) ω)) ^ (2 * 2)).trace)
          (realGinibreMeasure 1 (N + 1)) := by
        have : (fun ω ↦
            ((hermSymTensorMat (N + 1) 1 1 1 (realGinibreTensor 1 (N + 1) ω)) ^ (2 * 2)).trace) =
            fun ω ↦ (evalTensor (N + 1) (realGinibreTensor 1 (N + 1) ω)
              ((hermSymFreeWord 1 1 1) ^ (2 * 2))).trace := by
          funext ω; rw [map_pow, evalTensor_hermSymFreeWord]
        rw [this]; exact integrable_trace_evalTensor hM (N + 1) _
      rw [integral_pow_avgSpectralMeasure _ _ _ _ 2 hm_lit2 hm_lit4,
        integral_pow_avgSpectralMeasure _ _ _ _ 2 hm_rep2 hm_rep4]
      have htr2 : (fun ω ↦
          ((hermSymTensorMatLiteral (N + 1) 1 1 1 (realGinibreTensor 1 (N + 1) ω)) ^ 2).trace) =
          fun ω ↦ (((2 : ℝ)⁻¹ : ℝ) : ℂ) *
            ((hermSymTensorMat (N + 1) 1 1 1 (realGinibreTensor 1 (N + 1) ω)) ^ 2).trace := by
        funext ω
        rw [hscale, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
          smul_eq_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num), ← sq]
      rw [htr2, integral_const_mul]
      simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    simp_rw [heq]
    simpa using (h2_rep.const_mul (2 : ℝ)⁻¹)
  have hle : ∀ N,
      ∫ x : ℝ, bcfMinSq16 x ∂(avgSpectralMeasure (realGinibreMeasure 1 (N + 1))
        (fun ω ↦ hermSymTensorMatLiteral (N + 1) 1 1 1 (realGinibreTensor 1 (N + 1) ω))
        (fun ω ↦ hermSymTensorMatLiteral_isHermitian _ _ _ _ _)
        (by simpa [evalTensor_hermSymLiteralFreeWord] using hmeas_lit N) : Measure ℝ) ≤
      ∫ x : ℝ, x ^ 2 ∂(avgSpectralMeasure (realGinibreMeasure 1 (N + 1))
        (fun ω ↦ hermSymTensorMatLiteral (N + 1) 1 1 1 (realGinibreTensor 1 (N + 1) ω))
        (fun ω ↦ hermSymTensorMatLiteral_isHermitian _ _ _ _ _)
        (by simpa [evalTensor_hermSymLiteralFreeWord] using hmeas_lit N) : Measure ℝ) := fun N ↦ by
    refine integral_mono (bcfMinSq16.integrable _) (integrable_pow_avgSpectralMeasure _ _ _ _ 2 ?_)
      fun x ↦ min_le_left _ _
    have : (fun ω ↦
        ((hermSymTensorMatLiteral (N + 1) 1 1 1
          (realGinibreTensor 1 (N + 1) ω)) ^ (2 * 2)).trace) =
        fun ω ↦ (evalTensor (N + 1) (realGinibreTensor 1 (N + 1) ω)
          ((hermSymLiteralFreeWord 1 1 1) ^ (2 * 2))).trace := by
      funext ω; rw [map_pow, evalTensor_hermSymLiteralFreeWord]
    rw [this]; exact integrable_trace_evalTensor hM (N + 1) _
  have hbad := le_of_tendsto_of_tendsto' h1 h2_lit (fun N ↦ by convert hle N)
  norm_num at hbad

/-- Purely imaginary real Ginibre tensor $i M_N^{\mathrm{real}}$ with parameter $(1, -1)$ so
that $c + \Re c' = 0$. -/
noncomputable def iRealGinibreTensor (k N : ℕ) :
    ((Fin (2 * k) → Fin N) → ℝ) → (Fin (2 * k) → Fin N) → ℂ :=
  fun ω idx ↦ Complex.I * realGinibreTensor k N ω idx

theorem iRealGinibreTensor_def (k N : ℕ) :
    iRealGinibreTensor k N = fun ω idx ↦ Complex.I * realGinibreTensor k N ω idx := by
  funext ω idx
  rw [iRealGinibreTensor]

/-- `iRealGinibreTensor k` satisfies `IsRandomTensorModel` with parameter `(1, -1)` for every
`k ≥ 1`. -/
theorem isRandomTensorModel_iRealGinibre {k : ℕ} (hk : 1 ≤ k) :
    IsRandomTensorModel (realGinibreMeasure k) k (iRealGinibreTensor k) 1 (-1) := by
  have hM := isRandomTensorModel_realGinibre hk
  refine
    { isProb := hM.isProb
      indep := fun N ↦
        (hM.indep N).comp (fun _ z ↦ Complex.I * z) (fun _ ↦ measurable_const.mul measurable_id)
      identDistrib := fun N idx₁ idx₂ ↦
        (hM.identDistrib N idx₁ idx₂).comp (measurable_const.mul measurable_id)
      aestronglyMeasurable_m := fun N idx ↦ (hM.aestronglyMeasurable_m N idx).const_mul Complex.I
      centered := fun N idx ↦ by
        simp only [iRealGinibreTensor_def]
        rw [integral_const_mul, hM.centered, mul_zero]
      integrable_norm_pow := fun N idx ℓ ↦ by
        simp only [iRealGinibreTensor_def, norm_mul, Complex.norm_I, one_mul]
        exact hM.integrable_norm_pow N idx ℓ
      hc_pos := hM.hc_pos
      tendsto_abs_sq := by
        simpa [iRealGinibreTensor_def, norm_mul, Complex.norm_I, one_mul] using hM.tendsto_abs_sq
      tendsto_sq := by
        have heq : (fun N : ℕ ↦ if hN : 0 < N then
            (N : ℂ) ^ k * ∫ ω, (iRealGinibreTensor k N ω fun _ ↦ ⟨0, hN⟩) ^ 2
              ∂realGinibreMeasure k N else 0) =
            fun N : ℕ ↦ -(if hN : 0 < N then
              (N : ℂ) ^ k * ∫ ω, (realGinibreTensor k N ω fun _ ↦ ⟨0, hN⟩) ^ 2
                ∂realGinibreMeasure k N else 0) := by
          funext N
          by_cases hN : 0 < N
          · simp only [hN, ↓reduceDIte, iRealGinibreTensor_def, mul_pow, Complex.I_sq, neg_mul,
              one_mul, integral_neg, mul_neg]
          · simp [hN]
        rw [heq]
        exact hM.tendsto_sq.neg
      tendsto_higher := fun ℓ₁ ℓ₂ hℓ ↦ by
        have hzero : 𝓝 (Complex.I ^ ℓ₁ * (-Complex.I) ^ ℓ₂ * 0) = 𝓝 (0 : ℂ) := by rw [mul_zero]
        have hlim := ((hM.tendsto_higher ℓ₁ ℓ₂ hℓ).const_mul
          (Complex.I ^ ℓ₁ * (-Complex.I) ^ ℓ₂))
        rw [hzero] at hlim
        refine hlim.congr fun N ↦ ?_
        by_cases hN : 0 < N
        · simp only [hN, ↓reduceDIte, iRealGinibreTensor_def, mul_pow, star_mul',
            Complex.star_def, Complex.conj_I]
          have hin :
              (fun ω ↦ (Complex.I ^ ℓ₁ * realGinibreTensor k N ω (fun _ ↦ ⟨0, hN⟩) ^ ℓ₁) *
                ((-Complex.I) ^ ℓ₂ *
                  (starRingEnd ℂ) (realGinibreTensor k N ω (fun _ ↦ ⟨0, hN⟩)) ^ ℓ₂)) =
              fun ω ↦ (Complex.I ^ ℓ₁ * (-Complex.I) ^ ℓ₂) *
                (realGinibreTensor k N ω (fun _ ↦ ⟨0, hN⟩) ^ ℓ₁ *
                  (starRingEnd ℂ) (realGinibreTensor k N ω (fun _ ↦ ⟨0, hN⟩)) ^ ℓ₂) := by
            funext ω; ring
          rw [hin, integral_const_mul]
          ring
        · simp [hN] }

/-- Disproof of Corollary `\label{MainAppl}` item 2 when $c + \Re c' = 0$: for every $k \ge 1$,
`iRealGinibreTensor k` satisfies `IsRandomTensorModel` with parameter `(1, -1)`, so
$c + \Re c' = 0$, the literal normalization vanishes, `hermSymTensorMatLiteral = 0`, and its
averaged empirical spectral measure is $\delta_0 \ne \text{dilutedSCMeasure}\,k$. -/
theorem not_mainAppl_c_add_re_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    ¬ Tendsto
      (fun N ↦
        have := (isRandomTensorModel_iRealGinibre hk).isProb (N + 1)
        avgSpectralMeasure (realGinibreMeasure k (N + 1))
          (fun ω ↦ hermSymTensorMatLiteral (N + 1) k 1 (-1) (iRealGinibreTensor k (N + 1) ω))
          (fun ω ↦ hermSymTensorMatLiteral_isHermitian _ _ _ _ _)
          (by
            have heq : (fun ω ↦ hermSymTensorMatLiteral (N + 1) k 1 (-1)
                (iRealGinibreTensor k (N + 1) ω)) =
                fun ω ↦ evalTensor (N + 1) (iRealGinibreTensor k (N + 1) ω)
                  (hermSymLiteralFreeWord k 1 (-1)) := by
              funext ω; rw [evalTensor_hermSymLiteralFreeWord]
            rw [heq]
            exact aemeasurable_evalTensor (isRandomTensorModel_iRealGinibre hk) (N + 1) _))
      atTop (𝓝 (dilutedSCMeasure k)) := by
  intro hconv
  have hM := isRandomTensorModel_iRealGinibre hk
  have hprob : ∀ N, IsProbabilityMeasure (realGinibreMeasure k N) := fun N ↦ hM.isProb N
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv bcfMinSq16
  rw [integral_bcfMinSq16_dilutedSC k] at h1
  have hzero_mat : ∀ (N : ℕ) (T : (Fin (2 * k) → Fin N) → ℂ),
      hermSymTensorMatLiteral N k 1 (-1) T = 0 := fun N T ↦ by
    rw [hermSymTensorMatLiteral_def]
    simp
  have heig_zero : ∀ (N : ℕ) (ω : (Fin (2 * k) → Fin (N + 1)) → ℝ),
      (hermSymTensorMatLiteral_isHermitian (N + 1) k 1 (-1)
        (iRealGinibreTensor k (N + 1) ω)).eigenvalues = 0 := fun N ω ↦ by
    have hHerm := hermSymTensorMatLiteral_isHermitian (N + 1) k 1 (-1)
      (iRealGinibreTensor k (N + 1) ω)
    have hsum : ∑ i : Fin k → Fin (N + 1), hHerm.eigenvalues i ^ 2 = 0 := by
      have htr := hHerm.trace_pow_eq_sum_eigenvalues_pow 2
      have hzero_tr :
          (hermSymTensorMatLiteral (N + 1) k 1 (-1) (iRealGinibreTensor k (N + 1) ω) ^ 2).trace =
            0 := by
        rw [hzero_mat]
        simp
      rw [hzero_tr] at htr
      have hre := congrArg Complex.re htr
      simpa [← Complex.ofReal_pow] using hre.symm
    funext i
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).1
      hsum i (Finset.mem_univ i))
  have hdirac : ∀ N,
      (avgSpectralMeasure (realGinibreMeasure k (N + 1))
        (fun ω ↦ hermSymTensorMatLiteral (N + 1) k 1 (-1) (iRealGinibreTensor k (N + 1) ω))
        (fun ω ↦ hermSymTensorMatLiteral_isHermitian _ _ _ _ _)
        (by
          have heq : (fun ω ↦ hermSymTensorMatLiteral (N + 1) k 1 (-1)
              (iRealGinibreTensor k (N + 1) ω)) =
              fun ω ↦ evalTensor (N + 1) (iRealGinibreTensor k (N + 1) ω)
                (hermSymLiteralFreeWord k 1 (-1)) := by
            funext ω; rw [evalTensor_hermSymLiteralFreeWord]
          rw [heq]; exact aemeasurable_evalTensor hM (N + 1) _) : Measure ℝ) = Measure.dirac 0 :=
    fun N ↦ by
      rw [avgSpectralMeasure_def]
      have hconst : (fun ω ↦ ((hermSymTensorMatLiteral (N + 1) k 1 (-1)
          (iRealGinibreTensor k (N + 1) ω)).spectralMeasure
          (hermSymTensorMatLiteral_isHermitian _ _ _ _ _) : Measure ℝ)) =
          fun _ ↦ Measure.dirac 0 := by
        funext ω
        rw [Matrix.spectralMeasure_def, empiricalMeasureOfFintype_toMeasure, heig_zero]
        have hcard0 : (Fintype.card (Fin k → Fin (N + 1)) : ℝ≥0∞) ≠ 0 :=
          Nat.cast_ne_zero.2 Fintype.card_ne_zero
        have hcardtop : (Fintype.card (Fin k → Fin (N + 1)) : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.natCast_ne_top _
        simp only [Pi.zero_apply, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ENNReal.inv_mul_cancel hcard0 hcardtop,
          one_smul]
      rw [hconst, Measure.bind_const]
      simp
  have h0_seq : ∀ N,
      ∫ x : ℝ, bcfMinSq16 x ∂(avgSpectralMeasure (realGinibreMeasure k (N + 1))
        (fun ω ↦ hermSymTensorMatLiteral (N + 1) k 1 (-1) (iRealGinibreTensor k (N + 1) ω))
        (fun ω ↦ hermSymTensorMatLiteral_isHermitian _ _ _ _ _)
        (by
          have heq : (fun ω ↦ hermSymTensorMatLiteral (N + 1) k 1 (-1)
              (iRealGinibreTensor k (N + 1) ω)) =
              fun ω ↦ evalTensor (N + 1) (iRealGinibreTensor k (N + 1) ω)
                (hermSymLiteralFreeWord k 1 (-1)) := by
            funext ω; rw [evalTensor_hermSymLiteralFreeWord]
          rw [heq]; exact aemeasurable_evalTensor hM (N + 1) _) : Measure ℝ) = 0 := fun N ↦ by
    rw [hdirac N, integral_dirac]
    change min ((0 : ℝ) ^ 2) 16 = 0
    norm_num
  simp_rw [h0_seq] at h1
  have heq : (0 : ℝ) = (Nat.factorial k : ℝ)⁻¹ := tendsto_nhds_unique tendsto_const_nhds h1
  exact (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))).ne' heq.symm

end MainApplErrataDisproofs

end Papers.arxiv_2307_11439
