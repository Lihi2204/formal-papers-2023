module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruge Lin, "Entanglement Trajectory and its
   Boundary", arXiv:2303.13587v5, https://arxiv.org/abs/2303.13587, DOI:
   https://doi.org/10.22331/q-2024-03-14-1282. Original paper copyright (c) 2023 Ruge Lin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.ComplexMarchenkoPastur
public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
public import Papers.arxiv_2303_13587.AsymptoticEntropy
public import Papers.arxiv_2303_13587.DecentralizedWishart
public import Papers.arxiv_2303_13587.Defs
public import Papers.arxiv_2303_13587.TightBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.RankBound
import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Entanglement Trajectory Analysis, Random-Matrix Limits, and Counterexamples

Completes the formalization of Ruge Lin's *Entanglement Trajectory and its Boundary*
(`arXiv:2303.13587v5`) under standard Lean axioms in `Papers.«arxiv-2303.13587»`:

* **Section 1 (Normalized Sec. 4.2 decentralized Wishart ensemble & `L307` scaling)**: exact
  factor-`β` scaling between `Z * Zᴴ` and `Matrix.sampleCovariance Z`, centered unit-variance
  i.i.d. complex Gaussian `L307` unnormalized-edge disproof (finite and Marchenko–Pastur
  schedule divergence), exact unit expected trace `𝔼[Tr(sampleCovariance X_k)] = 1`, convergence in
  probability `λ_max(sampleCovariance X_k) →_P λ₀`, and bulk convergence in probability of
  `(α k : ℝ) • Matrix.sampleCovariance X_k` to `scaledMarchenkoPasturMeasure lam (1 - lam₀)`.
* **Section 2 (Theorem 2 `α = 1` pure-state expectation disproof & Fig. 1 upper bound)**: proves
  that for every `1 × β` pure-state probability measure,
  `𝔼[E(ρ_A)] = 0 ≠ asymptoticEntropyMP 1 β`, and records the exact Fig. 1 (Sec. 2) upper bound
  at `α = 32`, `λ₀ = 2 / 5`.
* **Section 3 (Sec. 5.1 momentum-space expectation bound)**: integrability and expected dominant
  eigenvalue bounds `λ₀ + (1 - λ₀) / α ≤ 𝔼[λ_max(ρ_QFT)] ≤ 1`.
* **Section 4 (Sec. 5.2 non-uniqueness & boundary counterexamples)**: witnesses exceeding the
  flexible entropy and gap bounds, below the flexible gap bound, sharing `(λ₀, δξ)` with distinct
  `E`, sharing `(λ₀, E)` with distinct `δξ`, and simultaneously increasing both `E` and `δξ`.
* **Section 5 (Sec. 5.3 differentiability at `d = 1`)**: proves `HasDerivAt` at `d = 1` and full
  differentiability on `(0, ∞)` of `d ↦ matrixRenyiEntropy d ρ hρ.isHermitian` and of the 3D
  Rényi entanglement trajectory.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_13587

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder ENNReal Matrix Matrix.Norms.L2Operator Topology

/-! ### Section 1: Normalized Decentralized Wishart Ensemble (`Sec. 4.2`) & `L307` Scaling -/

section NormalizedDecentralizedWishart

/-- Exact factor-`β` relation between the unnormalized dominant eigenvalue `λ_max(M * Mᴴ)` and
`λ_max(Matrix.sampleCovariance M)`. -/
theorem dominantEigenvalue_mul_conjTranspose_eq_mul_sampleCovariance
    {α β : ℕ} [NeZero α] (hβ : 0 < β) (M : Matrix (Fin α) (Fin β) ℂ) :
    dominantEigenvalue (M * Mᴴ) (Matrix.isHermitian_mul_conjTranspose_self M) =
      (β : ℝ) * dominantEigenvalue (Matrix.sampleCovariance M)
        (Matrix.isHermitian_sampleCovariance M) := by
  have hβ_pos : (0 : ℝ) < β := Nat.cast_pos.mpr hβ
  have hsc : Matrix.sampleCovariance M =
      (((Real.sqrt β)⁻¹ : ℂ) • M) * ((((Real.sqrt β)⁻¹ : ℂ) • M))ᴴ := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← wishartNormalized_eq_sampleCovariance]
    congr 1
    rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hβ_pos.le, Complex.ofReal_natCast]
  have hnorm_sc : Real.sqrt (dominantEigenvalue (Matrix.sampleCovariance M)
      (Matrix.isHermitian_sampleCovariance M)) = (Real.sqrt β)⁻¹ * ‖M‖ := by
    rw [show dominantEigenvalue (Matrix.sampleCovariance M) _ =
        dominantEigenvalue ((((Real.sqrt β)⁻¹ : ℂ) • M) * ((((Real.sqrt β)⁻¹ : ℂ) • M))ᴴ)
          (Matrix.isHermitian_mul_conjTranspose_self _) by simp only [dominantEigenvalue_def, hsc],
      ← spectralNorm_eq_sqrt_dominantEigenvalue_mul_conjTranspose_self, norm_smul,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq_sc := congr_arg (· ^ 2) hnorm_sc
  rw [Real.sq_sqrt (dominantEigenvalue_nonneg (Matrix.posSemidef_sampleCovariance M)), mul_pow,
    inv_pow, Real.sq_sqrt hβ_pos.le,
    spectralNorm_eq_sqrt_dominantEigenvalue_mul_conjTranspose_self M,
    Real.sq_sqrt (dominantEigenvalue_nonneg (by
      simpa only [Matrix.conjTranspose_conjTranspose] using
        Matrix.posSemidef_conjTranspose_mul_self Mᴴ))] at hsq_sc
  rw [hsq_sc]; field_simp [hβ_pos.ne']

/-- Expected trace of `Z * Zᴴ` under `stdComplexGaussianMatrix α β` equals `α * β`. -/
theorem integral_trace_mul_conjTranspose_stdComplexGaussianMatrix (α β : ℕ) :
    ∫ Z : Matrix (Fin α) (Fin β) ℂ, (Z * Zᴴ).trace ∂(stdComplexGaussianMatrix α β) =
      ((α : ℝ) * (β : ℝ) : ℝ) := by
  let P := stdComplexGaussianMatrix α β
  have hst := stdComplexGaussianMatrix_isStandardizedComplexFourthMomentMatrix α β
  have hint_ij (i : Fin α) (j : Fin β) :
      Integrable (fun Z : Matrix (Fin α) (Fin β) ℂ ↦ ((‖Z i j‖ ^ 2 : ℝ) : ℂ)) P :=
    (((hst.memLp_four_entry i j).mono_exponent (by norm_num)).norm.integrable_sq).ofReal
  have htr (Z : Matrix (Fin α) (Fin β) ℂ) :
      (Z * Zᴴ).trace = ∑ i : Fin α, ∑ j : Fin β, ((‖Z i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp_rw [htr]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  have h1 (i : Fin α) (j : Fin β) :
      ∫ Z : Matrix (Fin α) (Fin β) ℂ, ((‖Z i j‖ ^ 2 : ℝ) : ℂ) ∂P = 1 := by
    rw [integral_complex_ofReal, hst.integral_norm_sq_entry i j, Complex.ofReal_one]
  have hcol (i : Fin α) :
      ∫ Z : Matrix (Fin α) (Fin β) ℂ, ∑ j : Fin β, ((‖Z i j‖ ^ 2 : ℝ) : ℂ) ∂P = (β : ℂ) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    simp_rw [h1 i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  simp_rw [hcol, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  push_cast; ring

private lemma continuous_dominantEigenvalue_mul_conjTranspose (α β : ℕ) [NeZero α] :
    Continuous (fun Z : Matrix (Fin α) (Fin β) ℂ ↦
      dominantEigenvalue (Z * Zᴴ) (Matrix.isHermitian_mul_conjTranspose_self Z)) := by
  let φ : Matrix (Fin α) (Fin β) ℂ → {A : Matrix (Fin α) (Fin α) ℂ // A.IsHermitian} :=
    fun Z ↦ ⟨Z * Zᴴ, Matrix.isHermitian_mul_conjTranspose_self Z⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
    fun_prop
  simp_rw [dominantEigenvalue_def]
  exact (continuous_apply (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin α)))).comp
    (Matrix.continuous_eigenvalues₀.comp hφ)

private lemma integrable_trace_mul_conjTranspose_stdComplexGaussianMatrix (α β : ℕ) :
    Integrable (fun Z : Matrix (Fin α) (Fin β) ℂ ↦ (Z * Zᴴ).trace)
      (stdComplexGaussianMatrix α β) := by
  have hst := stdComplexGaussianMatrix_isStandardizedComplexFourthMomentMatrix α β
  have hint_ij (i : Fin α) (j : Fin β) :
      Integrable (fun Z : Matrix (Fin α) (Fin β) ℂ ↦ ((‖Z i j‖ ^ 2 : ℝ) : ℂ))
        (stdComplexGaussianMatrix α β) :=
    (((hst.memLp_four_entry i j).mono_exponent (by norm_num)).norm.integrable_sq).ofReal
  have htr (Z : Matrix (Fin α) (Fin β) ℂ) :
      (Z * Zᴴ).trace = ∑ i : Fin α, ∑ j : Fin β, ((‖Z i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp_rw [htr]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j

private lemma posSemidef_mul_conjTranspose_self {α β : ℕ} (Z : Matrix (Fin α) (Fin β) ℂ) :
    (Z * Zᴴ).PosSemidef := by
  simpa only [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Zᴴ

private lemma trace_re_mul_conjTranspose_eq_sum_eigenvalues₀ {α β : ℕ}
    (Z : Matrix (Fin α) (Fin β) ℂ) :
    ((Z * Zᴴ).trace).re =
      ∑ i : Fin (Fintype.card (Fin α)),
        (Matrix.isHermitian_mul_conjTranspose_self Z).eigenvalues₀ i := by
  have hH := Matrix.isHermitian_mul_conjTranspose_self Z
  have hre : ((Z * Zᴴ).trace).re = ∑ i : Fin α, hH.eigenvalues i := by
    simpa [Complex.re_sum] using congr_arg Complex.re hH.trace_eq_sum_eigenvalues
  rw [hre]
  exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun i ↦ by
    rw [hH.eigenvalues_apply_equivOfCardEq]).symm

/-- Integrability of `Z ↦ λ_max(Z * Zᴴ)` under `stdComplexGaussianMatrix α β`. -/
theorem integrable_dominantEigenvalue_mul_conjTranspose_stdComplexGaussianMatrix
    (α β : ℕ) [NeZero α] :
    Integrable (fun Z : Matrix (Fin α) (Fin β) ℂ ↦
      dominantEigenvalue (Z * Zᴴ) (Matrix.isHermitian_mul_conjTranspose_self Z))
      (stdComplexGaussianMatrix α β) := by
  have haes : AEStronglyMeasurable (fun Z : Matrix (Fin α) (Fin β) ℂ ↦
      dominantEigenvalue (Z * Zᴴ) (Matrix.isHermitian_mul_conjTranspose_self Z))
      (stdComplexGaussianMatrix α β) :=
    (continuous_dominantEigenvalue_mul_conjTranspose α β).aestronglyMeasurable
  have hint_tr : Integrable (fun Z : Matrix (Fin α) (Fin β) ℂ ↦ ((Z * Zᴴ).trace).re)
      (stdComplexGaussianMatrix α β) :=
    Complex.reCLM.integrable_comp
      (integrable_trace_mul_conjTranspose_stdComplexGaussianMatrix α β)
  refine hint_tr.mono' haes (ae_of_all _ fun Z ↦ ?_)
  have hpsd := posSemidef_mul_conjTranspose_self Z
  rw [Real.norm_of_nonneg (dominantEigenvalue_nonneg hpsd),
    trace_re_mul_conjTranspose_eq_sum_eigenvalues₀, dominantEigenvalue_def]
  exact Finset.single_le_sum (fun i _ ↦ hpsd.eigenvalues₀_nonneg i) (Finset.mem_univ _)

/-- Trace dominance yields `β ≤ 𝔼[λ_max(Z * Zᴴ)]` under `stdComplexGaussianMatrix α β`. -/
theorem le_integral_dominantEigenvalue_mul_conjTranspose_stdComplexGaussianMatrix
    (α β : ℕ) [NeZero α] :
    (β : ℝ) ≤ ∫ Z : Matrix (Fin α) (Fin β) ℂ,
      dominantEigenvalue (Z * Zᴴ) (Matrix.isHermitian_mul_conjTranspose_self Z)
        ∂(stdComplexGaussianMatrix α β) := by
  let P := stdComplexGaussianMatrix α β
  have hint_trC := integrable_trace_mul_conjTranspose_stdComplexGaussianMatrix α β
  have hint_tr : Integrable (fun Z : Matrix (Fin α) (Fin β) ℂ ↦ ((Z * Zᴴ).trace).re) P :=
    Complex.reCLM.integrable_comp hint_trC
  have hint_dom := integrable_dominantEigenvalue_mul_conjTranspose_stdComplexGaussianMatrix α β
  have htr_val : ∫ Z : Matrix (Fin α) (Fin β) ℂ, ((Z * Zᴴ).trace).re ∂P =
      (α : ℝ) * (β : ℝ) := by
    have hcomm := Complex.reCLM.integral_comp_comm hint_trC
    dsimp [Complex.reCLM_apply] at hcomm
    rw [hcomm, integral_trace_mul_conjTranspose_stdComplexGaussianMatrix]
    simp
  have hmono : ∫ Z : Matrix (Fin α) (Fin β) ℂ, ((Z * Zᴴ).trace).re ∂P ≤
      ∫ Z : Matrix (Fin α) (Fin β) ℂ, (α : ℝ) *
        dominantEigenvalue (Z * Zᴴ) (Matrix.isHermitian_mul_conjTranspose_self Z) ∂P := by
    refine integral_mono hint_tr (hint_dom.const_mul (α : ℝ)) fun Z ↦ ?_
    rw [trace_re_mul_conjTranspose_eq_sum_eigenvalues₀]
    calc ∑ i : Fin (Fintype.card (Fin α)),
          (Matrix.isHermitian_mul_conjTranspose_self Z).eigenvalues₀ i
        ≤ ∑ _ : Fin (Fintype.card (Fin α)),
            dominantEigenvalue (Z * Zᴴ) (Matrix.isHermitian_mul_conjTranspose_self Z) :=
          Finset.sum_le_sum fun i _ ↦
            eigenvalues₀_le_dominantEigenvalue (Matrix.isHermitian_mul_conjTranspose_self Z) i
      _ = (α : ℝ) * dominantEigenvalue (Z * Zᴴ) (Matrix.isHermitian_mul_conjTranspose_self Z) := by
          rw [Finset.sum_const, Finset.card_fin, Fintype.card_fin, nsmul_eq_mul]
  rw [htr_val, integral_const_mul] at hmono
  have hα_pos : (0 : ℝ) < α := Nat.cast_pos.mpr (NeZero.pos α)
  nlinarith

/-- For `α = 1`, `𝔼[λ_max(Z * Zᴴ)] = β` under `stdComplexGaussianMatrix 1 β`. -/
theorem integral_dominantEigenvalue_mul_conjTranspose_stdComplexGaussianMatrix_one (β : ℕ) :
    ∫ Z : Matrix (Fin 1) (Fin β) ℂ,
      dominantEigenvalue (Z * Zᴴ) (Matrix.isHermitian_mul_conjTranspose_self Z)
        ∂(stdComplexGaussianMatrix 1 β) = (β : ℝ) := by
  have heq (Z : Matrix (Fin 1) (Fin β) ℂ) :
      dominantEigenvalue (Z * Zᴴ) (Matrix.isHermitian_mul_conjTranspose_self Z) =
        ((Z * Zᴴ).trace).re := by
    rw [trace_re_mul_conjTranspose_eq_sum_eigenvalues₀, dominantEigenvalue_def]
    exact (Finset.sum_eq_single (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 1)))
      (fun i _ hi ↦ absurd (Fin.ext (by have := Fintype.card_fin 1; omega)) hi)
      (fun h ↦ absurd (Finset.mem_univ _) h)).symm
  simp_rw [heq]
  have hint_trC := integrable_trace_mul_conjTranspose_stdComplexGaussianMatrix 1 β
  have hcomm := Complex.reCLM.integral_comp_comm hint_trC
  dsimp [Complex.reCLM_apply] at hcomm
  rw [hcomm, integral_trace_mul_conjTranspose_stdComplexGaussianMatrix]
  simp

/-- Finite Erratum #3 disproof (`Sec. 3.2`, `main.tex:259, 307`): at `α = 1, β = 4`, the centered
unit-variance i.i.d. complex Gaussian matrix `Z ~ stdComplexGaussianMatrix 1 4` satisfies
`IsStandardizedComplexFourthMomentMatrix`, yet `𝔼[λ_max(Z * Zᴴ)] = 4 ≠ 9/4 = λ_+(1/4)`. -/
theorem erratum_mul_conjTranspose_stdComplexGaussian_one_four_ne_marchenkoPasturUpperEdge :
    IsStandardizedComplexFourthMomentMatrix
        (fun Z : Matrix (Fin 1) (Fin 4) ℂ ↦ Z) (stdComplexGaussianMatrix 1 4) 2 ∧
      ∫ Z : Matrix (Fin 1) (Fin 4) ℂ,
        dominantEigenvalue (Z * Zᴴ) (Matrix.isHermitian_mul_conjTranspose_self Z)
          ∂(stdComplexGaussianMatrix 1 4) = 4 ∧
      marchenkoPasturUpperEdge (1 / 4 : ℝ) = 9 / 4 ∧
      ∫ Z : Matrix (Fin 1) (Fin 4) ℂ,
        dominantEigenvalue (Z * Zᴴ) (Matrix.isHermitian_mul_conjTranspose_self Z)
          ∂(stdComplexGaussianMatrix 1 4) ≠ marchenkoPasturUpperEdge (1 / 4 : ℝ) := by
  have hint := integral_dominantEigenvalue_mul_conjTranspose_stdComplexGaussianMatrix_one 4
  norm_num at hint
  have hmp : marchenkoPasturUpperEdge (1 / 4 : ℝ) = 9 / 4 := by
    rw [marchenkoPasturUpperEdge_def, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨stdComplexGaussianMatrix_isStandardizedComplexFourthMomentMatrix 1 4, hint, hmp, ?_⟩
  rw [hint, hmp]; norm_num

/-- Asymptotic Erratum #3 disproof (`Sec. 3.2`, `main.tex:259, 307`): under any Marchenko–Pastur
schedule `IsMarchenkoPasturSchedule α β lam`, the centered unit-variance i.i.d. complex Gaussian
matrix `Z_k ~ stdComplexGaussianMatrix (α k) (β k)` obeys
`λ_max(Z_k * Z_kᴴ) = β_k λ_max(Y_{β_k})`, so `(β_k) λ_+ ≠ λ_+` eventually,
`𝔼[λ_max(Z_k * Z_kᴴ)] → ∞`, and `ℙ(λ_max(Z_k * Z_kᴴ) ≥ M) → 1`
for every `M : ℝ` (whereas `marchenkoPasturUpperEdge lam` is finite). -/
theorem erratum_mul_conjTranspose_stdComplexGaussian_ne_marchenkoPasturUpperEdge
    {α β : ℕ → ℕ} [∀ k, Nonempty (Fin (α k))] {lam : ℝ} (hS : IsMarchenkoPasturSchedule α β lam) :
    (∀ k, IsStandardizedComplexFourthMomentMatrix
        (fun Z : Matrix (Fin (α k)) (Fin (β k)) ℂ ↦ Z)
        (stdComplexGaussianMatrix (α k) (β k)) 2) ∧
      (∀ k (Z : Matrix (Fin (α k)) (Fin (β k)) ℂ),
        dominantEigenvalue (Z * Zᴴ) (Matrix.isHermitian_mul_conjTranspose_self Z) =
          (β k : ℝ) * dominantEigenvalue (Matrix.sampleCovariance Z)
            (Matrix.isHermitian_sampleCovariance Z)) ∧
      (∀ᶠ k in atTop, (β k : ℝ) * marchenkoPasturUpperEdge lam ≠
        marchenkoPasturUpperEdge lam) ∧
      Tendsto (fun k ↦ ∫ Z : Matrix (Fin (α k)) (Fin (β k)) ℂ,
        dominantEigenvalue (Z * Zᴴ) (Matrix.isHermitian_mul_conjTranspose_self Z)
          ∂(stdComplexGaussianMatrix (α k) (β k))) atTop atTop ∧
      (∀ M : ℝ, Tendsto (fun k ↦ (stdComplexGaussianMatrix (α k) (β k)).real
        {Z : Matrix (Fin (α k)) (Fin (β k)) ℂ |
          M ≤ dominantEigenvalue (Z * Zᴴ) (Matrix.isHermitian_mul_conjTranspose_self Z)})
        atTop (𝓝 1)) := by
  have (k : ℕ) : NeZero (α k) := ⟨(hS.featureDim_pos k).ne'⟩
  have hβ_lim : Tendsto (fun k ↦ (β k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop
  refine ⟨fun k ↦ stdComplexGaussianMatrix_isStandardizedComplexFourthMomentMatrix (α k) (β k),
    fun k Z ↦ dominantEigenvalue_mul_conjTranspose_eq_mul_sampleCovariance (hS.sampleSize_pos k) Z,
    ?_, ?_, ?_⟩
  · filter_upwards [hβ_lim.eventually (eventually_gt_atTop (1 : ℝ))] with k hk
    have hmp_pos : 0 < marchenkoPasturUpperEdge lam := marchenkoPasturUpperEdge_pos lam
    exact ne_of_gt (lt_mul_of_one_lt_left hmp_pos hk)
  · refine tendsto_atTop_mono (fun k ↦ ?_) hβ_lim
    exact le_integral_dominantEigenvalue_mul_conjTranspose_stdComplexGaussianMatrix (α k) (β k)
  · intro M
    let a_lo : ℝ := marchenkoPasturLowerEdge lam
    let b_hi : ℝ := marchenkoPasturUpperEdge lam
    let a : ℝ := 1 + lam
    have hlam : 0 < lam := hS.aspectRatio_pos
    have ha_lo_lt : a_lo < b_hi :=
      marchenkoPasturLowerEdge_lt_marchenkoPasturUpperEdge_iff.mpr hlam
    have hmid : (a_lo + b_hi) / 2 = a :=
      marchenkoPasturLowerEdge_add_marchenkoPasturUpperEdge_div_two hlam.le
    have ha_pos : 0 < a := by linarith
    have ha_lo : a_lo < a := by linarith
    have ha_hi : a < b_hi := by linarith
    let m₀ : ℝ := (a + b_hi) / 2
    let c_hi : ℝ := (m₀ + b_hi) / 2
    have hm₀_gt : a < m₀ := by dsimp [m₀]; linarith
    have hc_lt : c_hi < b_hi := by dsimp [m₀, c_hi]; linarith
    have hm₀_lt_c : m₀ < c_hi := by dsimp [m₀, c_hi]; linarith
    let f_fun : ℝ → ℝ := fun x ↦ max 0 (min 1 ((x - a) / (b_hi - a)))
    have hf_cont : Continuous f_fun := by dsimp [f_fun]; fun_prop
    have hf_nn (x : ℝ) : 0 ≤ f_fun x := le_max_left _ _
    have hf_le1 (x : ℝ) : f_fun x ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have hf_norm (x : ℝ) : ‖f_fun x‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (hf_nn x)]; exact hf_le1 x
    let f : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup f_fun hf_cont 1 hf_norm
    let c₀ : ℝ := Real.sqrt ((m₀ - a_lo) * (b_hi - c_hi)) / (2 * Real.pi * lam * c_hi)
    have hc_pos : 0 < c_hi := lt_trans (lt_trans ha_pos hm₀_gt) hm₀_lt_c
    have hc₀_pos : 0 < c₀ :=
      div_pos (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr (ha_lo.trans hm₀_gt))
        (sub_pos.mpr hc_lt))) (by positivity)
    have hden_ge (x : ℝ) (hx : x ∈ Set.Ioo m₀ c_hi) :
        c₀ ≤ marchenkoPasturDensity lam x := by
      have hx_ab : x ∈ Set.Ioo a_lo b_hi :=
        ⟨(ha_lo.trans hm₀_gt).trans hx.1, hx.2.trans hc_lt⟩
      rw [marchenkoPasturDensity_of_mem_Ioo hlam hx_ab]
      have hx_pos : 0 < x := lt_trans (ha_pos.trans hm₀_gt) hx.1
      refine div_le_div₀ (Real.sqrt_nonneg _) ?_ (by positivity) ?_
      · exact Real.sqrt_le_sqrt (mul_le_mul (by linarith [hx.1]) (by linarith [hx.2])
          (sub_nonneg.mpr hc_lt.le) (sub_nonneg.mpr hx_ab.1.le))
      · exact mul_le_mul_of_nonneg_left hx.2.le (by positivity)
    have hmeas_pos : 0 < (marchenkoPasturMeasure lam).real (Set.Ioo m₀ c_hi) := by
      have hmp_ge : ENNReal.ofReal c₀ * ENNReal.ofReal (c_hi - m₀) ≤
          marchenkoPasturMeasure lam (Set.Ioo m₀ c_hi) := by
        have h1 : ENNReal.ofReal c₀ * ENNReal.ofReal (c_hi - m₀) =
            ∫⁻ _ : ℝ in Set.Ioo m₀ c_hi, ENNReal.ofReal c₀ ∂volume := by
          rw [setLIntegral_const, Real.volume_Ioo]
        have h2 : ∫⁻ _ : ℝ in Set.Ioo m₀ c_hi, ENNReal.ofReal c₀ ∂volume ≤
            (volume.withDensity fun x ↦ ENNReal.ofReal (marchenkoPasturDensity lam x))
              (Set.Ioo m₀ c_hi) := by
          rw [withDensity_apply _ measurableSet_Ioo]
          exact setLIntegral_mono' measurableSet_Ioo fun x hx ↦
            ENNReal.ofReal_le_ofReal (hden_ge x hx)
        have h3 : (volume.withDensity fun x ↦ ENNReal.ofReal (marchenkoPasturDensity lam x))
              (Set.Ioo m₀ c_hi) ≤ marchenkoPasturMeasure lam (Set.Ioo m₀ c_hi) := by
          rw [marchenkoPasturMeasure_of_pos hlam, add_apply]
          exact le_add_self
        exact h1.trans_le (h2.trans h3)
      have hne0 : marchenkoPasturMeasure lam (Set.Ioo m₀ c_hi) ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀_pos).ne'
          (ENNReal.ofReal_pos.mpr (sub_pos.mpr hm₀_lt_c)).ne') hmp_ge)
      have hprob := isProbabilityMeasure_marchenkoPasturMeasure hlam.le
      rw [measureReal_def]
      exact ENNReal.toReal_pos hne0 (measure_ne_top _ _)
    let I : ℝ := ∫ x, f x ∂(marchenkoPasturMeasure lam)
    have hI_pos : 0 < I := by
      have hprob := isProbabilityMeasure_marchenkoPasturMeasure hlam.le
      have hf_int : Integrable (⇑f) (marchenkoPasturMeasure lam) := f.integrable _
      have hle_set : (marchenkoPasturMeasure lam).real (Set.Ioo m₀ c_hi) * (1 / 2 : ℝ) ≤
          ∫ x in Set.Ioo m₀ c_hi, (f x : ℝ) ∂(marchenkoPasturMeasure lam) := by
        have hconst := setIntegral_mono_on (s := Set.Ioo m₀ c_hi)
          (integrableOn_const (C := (1 / 2 : ℝ)) (hs := (measure_lt_top _ _).ne))
          hf_int.integrableOn measurableSet_Ioo fun x hx ↦ by
            change (1 / 2 : ℝ) ≤ f_fun x
            have hx_le : (1 / 2 : ℝ) ≤ (x - a) / (b_hi - a) := by
              rw [show (1 / 2 : ℝ) = (m₀ - a) / (b_hi - a) by
                dsimp [m₀]; field_simp [(sub_pos.mpr ha_hi).ne']; ring]
              exact div_le_div_of_nonneg_right (by linarith [hx.1]) (sub_pos.mpr ha_hi).le
            exact le_trans (le_min (by norm_num) hx_le) (le_max_right _ _)
        simpa [setIntegral_const, smul_eq_mul] using hconst
      have hle_tot := setIntegral_le_integral hf_int (ae_of_all _ fun x ↦ hf_nn x)
        (s := Set.Ioo m₀ c_hi)
      exact lt_of_lt_of_le (mul_pos hmeas_pos (by norm_num)) (hle_set.trans hle_tot)
    have hmp := tendstoSpectralDistributionInProb_complexSampleCovariance hS (by norm_num)
      (fun k ↦ stdComplexGaussianMatrix_isStandardizedComplexFourthMomentMatrix (α k) (β k))
    have hconv := (tendstoSpectralDistributionInProb_def _ _ _ _).mp hmp f hI_pos
    have hsc_le : Tendsto (fun k ↦ (stdComplexGaussianMatrix (α k) (β k)).real
        {Z : Matrix (Fin (α k)) (Fin (β k)) ℂ |
          dominantEigenvalue (Matrix.sampleCovariance Z)
            (Matrix.isHermitian_sampleCovariance Z) ≤ a}) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) hconv
      refine measureReal_mono (fun Z hZ ↦ ?_) (measure_ne_top _ _)
      simp only [Set.mem_ofPred_eq] at hZ ⊢
      have hspec : ∫ x, f x ∂((Matrix.sampleCovariance Z).spectralMeasure
          (Matrix.isHermitian_sampleCovariance Z) : Measure ℝ) = 0 := by
        rw [Matrix.integral_spectralMeasure_eq_sum_eigenvalues₀]
        have hzero (i : Fin (Fintype.card (Fin (α k)))) :
            f ((Matrix.isHermitian_sampleCovariance Z).eigenvalues₀ i) = 0 := by
          change f_fun _ = 0
          have hle_a : (Matrix.isHermitian_sampleCovariance Z).eigenvalues₀ i ≤ a :=
            (eigenvalues₀_le_dominantEigenvalue _ i).trans hZ
          have hdiv : ((Matrix.isHermitian_sampleCovariance Z).eigenvalues₀ i - a) /
              (b_hi - a) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_a) (sub_pos.mpr ha_hi).le
          exact max_eq_left ((min_le_right 1 _).trans hdiv)
        simp [hzero]
      rw [hspec, zero_sub, abs_neg, abs_of_pos hI_pos]
    have hcompl_lim : Tendsto (fun k ↦ (stdComplexGaussianMatrix (α k) (β k)).real
        {Z : Matrix (Fin (α k)) (Fin (β k)) ℂ |
          M ≤ dominantEigenvalue (Z * Zᴴ) (Matrix.isHermitian_mul_conjTranspose_self Z)}ᶜ)
        atTop (𝓝 0) := by
      have hev_prod : ∀ᶠ k in atTop, M < (β k : ℝ) * a :=
        (hβ_lim.atTop_mul_const ha_pos).eventually (eventually_gt_atTop M)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsc_le
      filter_upwards [hev_prod] with k hk
      refine measureReal_mono (fun Z hZ ↦ ?_) (measure_ne_top _ _)
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hZ ⊢
      rw [dominantEigenvalue_mul_conjTranspose_eq_mul_sampleCovariance (hS.sampleSize_pos k) Z]
        at hZ
      have hβ_pos : (0 : ℝ) < β k := Nat.cast_pos.mpr (hS.sampleSize_pos k)
      exact ((mul_lt_mul_iff_right₀ hβ_pos).mp (hZ.trans hk)).le
    have hprob_one := (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl_lim
    rw [sub_zero] at hprob_one
    refine hprob_one.congr fun k ↦ ?_
    have hs_meas : MeasurableSet {Z : Matrix (Fin (α k)) (Fin (β k)) ℂ |
        M ≤ dominantEigenvalue (Z * Zᴴ) (Matrix.isHermitian_mul_conjTranspose_self Z)} :=
      measurableSet_le measurable_const (continuous_dominantEigenvalue_mul_conjTranspose
        (α k) (β k)).measurable
    rw [measureReal_compl hs_meas, probReal_univ]; ring

/-- Expected trace of a normalized decentralized Wishart matrix `sampleCovariance (H + σ • Z)`
equals `1` whenever `α * (‖γ‖² + σ²) = 1` (`eq_sum1`, `L412`). -/
theorem integral_trace_sampleCovariance_decentralized
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) {M₄ : ℝ} {Z : Ω → Matrix (Fin α) (Fin β) ℂ}
    (hZ : IsStandardizedComplexFourthMomentMatrix Z P M₄) (γ : ℂ) (σ : ℝ)
    (hsum : ‖γ‖ ^ 2 + σ ^ 2 = (α : ℝ)⁻¹) :
    ∫ ω, (Matrix.sampleCovariance (constEntryMatrix α β γ + (σ : ℂ) • Z ω)).trace ∂P = 1 := by
  have hα_ne : (α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hα.ne'
  have hβ_ne : (β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hβ.ne'
  have hmem2 (i : Fin α) (j : Fin β) : MemLp (fun ω ↦ γ + (σ : ℂ) * Z ω i j) 2 P :=
    (memLp_const γ).add (((hZ.memLp_four_entry i j).mono_exponent (by norm_num)).const_mul _)
  have hint_ij (i : Fin α) (j : Fin β) :
      Integrable (fun ω ↦ (γ + (σ : ℂ) * Z ω i j) * star (γ + (σ : ℂ) * Z ω i j)) P :=
    (hmem2 i j).integrable_mul (hmem2 i j).star
  have hint_norm (i : Fin α) (j : Fin β) :
      Integrable (fun ω ↦ ((‖Z ω i j‖ ^ 2 : ℝ) : ℂ)) P :=
    (((hZ.memLp_four_entry i j).mono_exponent (by norm_num)).norm.integrable_sq).ofReal
  have hint_entry (i : Fin α) (j : Fin β) : Integrable (fun ω ↦ Z ω i j) P :=
    (hZ.memLp_four_entry i j).integrable (by norm_num)
  have hterm (i : Fin α) (j : Fin β) :
      ∫ ω, (γ + (σ : ℂ) * Z ω i j) * star (γ + (σ : ℂ) * Z ω i j) ∂P =
        ((α : ℝ)⁻¹ : ℝ) := by
    have hsplit (ω : Ω) : (γ + (σ : ℂ) * Z ω i j) * star (γ + (σ : ℂ) * Z ω i j) =
        ((‖γ‖ ^ 2 : ℝ) : ℂ) + ((σ : ℂ) * star γ) * Z ω i j +
          ((σ : ℂ) * γ) * star (Z ω i j) +
          ((σ ^ 2 : ℝ) : ℂ) * ((‖Z ω i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_add, star_mul, RCLike.star_def, Complex.conj_ofReal]
      have hg : γ * starRingEnd ℂ γ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hz : Z ω i j * starRingEnd ℂ (Z ω i j) = ((‖Z ω i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc (γ + (σ : ℂ) * Z ω i j) * (starRingEnd ℂ γ + starRingEnd ℂ (Z ω i j) * (σ : ℂ))
          = γ * starRingEnd ℂ γ + ((σ : ℂ) * starRingEnd ℂ γ) * Z ω i j +
              ((σ : ℂ) * γ) * starRingEnd ℂ (Z ω i j) +
              ((σ : ℂ) ^ 2) * (Z ω i j * starRingEnd ℂ (Z ω i j)) := by ring
        _ = _ := by rw [hg, hz, ← Complex.ofReal_pow]
    simp_rw [hsplit]
    have h1 : Integrable (fun _ : Ω ↦ ((‖γ‖ ^ 2 : ℝ) : ℂ)) P := integrable_const _
    have h2 : Integrable (fun ω ↦ ((σ : ℂ) * star γ) * Z ω i j) P :=
      (hint_entry i j).const_mul _
    have h3 : Integrable (fun ω ↦ ((σ : ℂ) * γ) * star (Z ω i j)) P :=
      (((hZ.memLp_four_entry i j).star).integrable (by norm_num)).const_mul _
    have h4 : Integrable (fun ω ↦ ((σ ^ 2 : ℝ) : ℂ) * ((‖Z ω i j‖ ^ 2 : ℝ) : ℂ)) P :=
      (hint_norm i j).const_mul _
    have h12 : Integrable (fun ω ↦ ((‖γ‖ ^ 2 : ℝ) : ℂ) + ((σ : ℂ) * star γ) * Z ω i j) P :=
      h1.add h2
    have h123 : Integrable (fun ω ↦ ((‖γ‖ ^ 2 : ℝ) : ℂ) +
        ((σ : ℂ) * star γ) * Z ω i j + ((σ : ℂ) * γ) * star (Z ω i j)) P := h12.add h3
    rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
      integral_const, probReal_univ, one_smul, integral_const_mul, hZ.integral_entry i j,
      mul_zero, integral_const_mul, show (fun ω ↦ star (Z ω i j)) =
        fun ω ↦ starRingEnd ℂ (Z ω i j) from rfl, integral_conj, hZ.integral_entry i j,
      map_zero, mul_zero, add_zero, add_zero, integral_const_mul, integral_complex_ofReal,
      hZ.integral_norm_sq_entry i j, Complex.ofReal_one, mul_one, ← Complex.ofReal_add, hsum,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have htr (ω : Ω) :
      (Matrix.sampleCovariance (constEntryMatrix α β γ + (σ : ℂ) • Z ω)).trace =
        ((β : ℝ)⁻¹ : ℂ) * ∑ i : Fin α, ∑ j : Fin β,
          (γ + (σ : ℂ) * Z ω i j) * star (γ + (σ : ℂ) * Z ω i j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sampleCovariance_apply, Fintype.card_fin,
      one_div, Matrix.add_apply, constEntryMatrix_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul, Finset.mul_sum]; push_cast; rfl
  simp_rw [htr]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij _ j, hterm, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
  field_simp [hα_ne, hβ_ne]

/-- Specialization of `integral_trace_sampleCovariance_decentralized` to
`stdComplexGaussianMatrix (α k) (β k)` under `‖γ‖² = λ₀ / α` and `σ² = (1 - λ₀) / α`. -/
theorem integral_trace_sampleCovariance_decentralized_gaussian {α β : ℕ} (hα : 0 < α)
    (hβ : 0 < β) (γ : ℂ) {σ lam₀ : ℝ} (hγ : ‖γ‖ ^ 2 = lam₀ / (α : ℝ))
    (hσ : σ ^ 2 = (1 - lam₀) / (α : ℝ)) :
    ∫ Z : Matrix (Fin α) (Fin β) ℂ,
      (Matrix.sampleCovariance (constEntryMatrix α β γ + (σ : ℂ) • Z)).trace
      ∂(stdComplexGaussianMatrix α β) = 1 :=
  integral_trace_sampleCovariance_decentralized hα hβ
    (stdComplexGaussianMatrix_isStandardizedComplexFourthMomentMatrix α β) γ σ
    (by rw [hγ, hσ]; field_simp [Nat.cast_ne_zero.mpr hα.ne']; ring)

/-- Normalized decentralized Wishart dominant-eigenvalue convergence in probability (`Sec. 4.2`):
when `α_k ‖γ_k‖² = λ₀ ∈ [0, 1]` and `σ_k² = (1 - λ₀) / α_k`,
`dominantEigenvalue (sampleCovariance (H_k + σ_k Z_k)) →_P λ₀`. -/
theorem tendsto_dominantEigenvalue_decentralizedWishart_normalized
    {α β : ℕ → ℕ} [∀ k, Nonempty (Fin (α k))] {lam : ℝ}
    (hS : IsMarchenkoPasturSchedule α β lam) {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀) (hlam₁ : lam₀ ≤ 1)
    {γ : ℕ → ℂ} (hγ : ∀ k, ‖γ k‖ ^ 2 = lam₀ / (α k : ℝ))
    {σ : ℕ → ℝ} (hσ_nn : ∀ k, 0 ≤ σ k) (hσ_sq : ∀ k, (σ k) ^ 2 = (1 - lam₀) / (α k : ℝ)) :
    ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun k ↦ (stdComplexGaussianMatrix (α k) (β k)).real
        {Z : Matrix (Fin (α k)) (Fin (β k)) ℂ |
          ε ≤ |dominantEigenvalue
                (Matrix.sampleCovariance (constEntryMatrix (α k) (β k) (γ k) + (σ k : ℂ) • Z))
                (Matrix.isHermitian_sampleCovariance _) - lam₀|})
        atTop (𝓝 0) := by
  intro ε hε
  let L (k : ℕ) (Z : Matrix (Fin (α k)) (Fin (β k)) ℂ) : ℝ :=
    dominantEigenvalue (Matrix.sampleCovariance
      (constEntryMatrix (α k) (β k) (γ k) + (σ k : ℂ) • Z))
      (Matrix.isHermitian_sampleCovariance _)
  change Tendsto (fun k ↦ (stdComplexGaussianMatrix (α k) (β k)).real
    {Z : Matrix (Fin (α k)) (Fin (β k)) ℂ | ε ≤ |L k Z - lam₀|}) atTop (𝓝 0)
  rcases eq_or_lt_of_le hlam₁ with rfl | hlam_lt
  · have hσ0 (k : ℕ) : σ k = 0 := by
      have hsq : (σ k) ^ 2 = 0 := by rw [hσ_sq k, sub_self, zero_div]
      exact sq_eq_zero_iff.mp hsq
    have hempty (k : ℕ) : {Z : Matrix (Fin (α k)) (Fin (β k)) ℂ | ε ≤ |L k Z - 1|} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun Z hZ ↦ ?_
      have : NeZero (α k) := ⟨(hS.featureDim_pos k).ne'⟩
      have hα_pos : (0 : ℝ) < α k := Nat.cast_pos.mpr (hS.featureDim_pos k)
      have hbd := abs_sqrt_dominantEigenvalue_sampleCovariance_sub_le (hS.sampleSize_pos k)
        (constEntryMatrix (α k) (β k) (γ k) + (σ k : ℂ) • Z) (γ k)
      rw [add_sub_cancel_left, hσ0 k, Complex.ofReal_zero, zero_smul, smul_zero, norm_zero,
        abs_nonpos_iff, sub_eq_zero] at hbd
      have hL0 : L k Z = dominantEigenvalue
          (Matrix.sampleCovariance (constEntryMatrix (α k) (β k) (γ k) + (σ k : ℂ) • Z))
          (Matrix.isHermitian_sampleCovariance _) := rfl
      simp only [hσ0 k, Complex.ofReal_zero, zero_smul] at hL0
      have hsq : L k Z = ((α k : ℝ) * ‖γ k‖ ^ 2) := by
        have hL_nn : 0 ≤ L k Z :=
          dominantEigenvalue_nonneg (Matrix.posSemidef_sampleCovariance _)
        calc L k Z = (Real.sqrt (L k Z)) ^ 2 := (Real.sq_sqrt hL_nn).symm
          _ = (Real.sqrt (α k) * ‖γ k‖) ^ 2 := by rw [hL0, hbd]
          _ = (α k : ℝ) * ‖γ k‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hα_pos.le]
      rw [hγ k, mul_div_cancel₀ _ hα_pos.ne'] at hsq
      simp only [Set.mem_ofPred_eq, hsq, sub_self, abs_zero] at hZ
      linarith
    simp_rw [hempty]
    simp
  · have hsqrt1 : 0 < Real.sqrt (1 - lam₀) := Real.sqrt_pos.mpr (sub_pos.mpr hlam_lt)
    let δ : ℝ := min 1 (ε / (2 * Real.sqrt lam₀ + 2))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    have hbd (k : ℕ) : (stdComplexGaussianMatrix (α k) (β k)).real
          {Z : Matrix (Fin (α k)) (Fin (β k)) ℂ | ε ≤ |L k Z - lam₀|} ≤
        (stdComplexGaussianMatrix (α k) (β k)).real
          {Z : Matrix (Fin (α k)) (Fin (β k)) ℂ |
            δ / Real.sqrt (1 - lam₀) ≤ ‖Z‖ / Real.sqrt ((α k : ℝ) * (β k : ℝ))} := by
      refine measureReal_mono (fun Z hZ ↦ ?_) (measure_ne_top _ _)
      simp only [Set.mem_ofPred_eq] at hZ ⊢
      have : NeZero (α k) := ⟨(hS.featureDim_pos k).ne'⟩
      have hα_pos : (0 : ℝ) < α k := Nat.cast_pos.mpr (hS.featureDim_pos k)
      have hβ_pos : (0 : ℝ) < β k := Nat.cast_pos.mpr (hS.sampleSize_pos k)
      have hL_nn : 0 ≤ L k Z := dominantEigenvalue_nonneg (Matrix.posSemidef_sampleCovariance _)
      have hsqrt_γ : Real.sqrt (α k) * ‖γ k‖ = Real.sqrt lam₀ := by
        rw [← Real.sqrt_sq (norm_nonneg (γ k)), ← Real.sqrt_mul hα_pos.le, hγ k,
          mul_div_cancel₀ _ hα_pos.ne']
      have h_op : |Real.sqrt (L k Z) - Real.sqrt lam₀| ≤
          Real.sqrt (1 - lam₀) * (‖Z‖ / Real.sqrt ((α k : ℝ) * (β k : ℝ))) := by
        have hraw := abs_sqrt_dominantEigenvalue_sampleCovariance_sub_le (hS.sampleSize_pos k)
          (constEntryMatrix (α k) (β k) (γ k) + (σ k : ℂ) • Z) (γ k)
        rw [add_sub_cancel_left, hsqrt_γ, smul_smul, norm_smul, norm_mul, norm_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hσ_nn k)] at hraw
        have hσ_eq : σ k = Real.sqrt (1 - lam₀) / Real.sqrt (α k) := by
          rw [← Real.sqrt_sq (hσ_nn k), hσ_sq k, Real.sqrt_div (sub_pos.mpr hlam_lt).le]
        dsimp only [L]
        refine hraw.trans_eq ?_
        rw [hσ_eq, Real.sqrt_mul hα_pos.le]
        field_simp [(Real.sqrt_pos.mpr hα_pos).ne', (Real.sqrt_pos.mpr hβ_pos).ne']
      have hδ_le : δ ≤ |Real.sqrt (L k Z) - Real.sqrt lam₀| := by
        by_contra! hlt
        have hsum_bd : |Real.sqrt (L k Z) + Real.sqrt lam₀| < 2 * Real.sqrt lam₀ + 2 := by
          rw [abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
          have h1 : Real.sqrt (L k Z) - Real.sqrt lam₀ < 1 :=
            (le_abs_self _).trans_lt (hlt.trans_le (min_le_left _ _))
          linarith
        have hprod : |L k Z - lam₀| < ε := by
          have hid : L k Z - lam₀ =
              (Real.sqrt (L k Z) - Real.sqrt lam₀) * (Real.sqrt (L k Z) + Real.sqrt lam₀) := by
            nlinarith [Real.sq_sqrt hL_nn, Real.sq_sqrt hlam₀]
          rw [hid, abs_mul]
          calc |Real.sqrt (L k Z) - Real.sqrt lam₀| * |Real.sqrt (L k Z) + Real.sqrt lam₀|
              < δ * (2 * Real.sqrt lam₀ + 2) := by
                rcases eq_or_lt_of_le (abs_nonneg (Real.sqrt (L k Z) - Real.sqrt lam₀))
                  with h0 | hp
                · rw [← h0, zero_mul]; exact mul_pos hδ_pos (by positivity)
                · exact mul_lt_mul' hlt.le hsum_bd (abs_nonneg _) hδ_pos
            _ ≤ (ε / (2 * Real.sqrt lam₀ + 2)) * (2 * Real.sqrt lam₀ + 2) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
            _ = ε := div_mul_cancel₀ _ (by positivity)
        linarith
      exact (div_le_iff₀ hsqrt1).mpr ((hδ_le.trans h_op).trans_eq (mul_comm _ _))
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) hbd
      (tendsto_opNorm_div_sqrt_stdComplexGaussianMatrix hS (div_pos hδ_pos hsqrt1))

/-- Bulk ESD convergence in probability (`Sec. 4.2`, `L396–437`): under `σ_k² = (1 - λ₀) / α_k`
(with `λ₀ ≤ 1`) and arbitrary mean `γ_k`, the empirical spectral distribution of
`(α k : ℝ) • Matrix.sampleCovariance (H_k + σ_k Z_k)` converges in probability to
`scaledMarchenkoPasturMeasure lam (1 - lam₀)`. -/
theorem tendstoSpectralDistributionInProb_decentralizedWishart_normalized
    {α β : ℕ → ℕ} [∀ k, Nonempty (Fin (α k))] {lam : ℝ}
    (hS : IsMarchenkoPasturSchedule α β lam) {lam₀ : ℝ} (hlam₁ : lam₀ ≤ 1)
    {γ : ℕ → ℂ} {σ : ℕ → ℝ} (hσ_sq : ∀ k, (σ k) ^ 2 = (1 - lam₀) / (α k : ℝ)) :
    TendstoSpectralDistributionInProb
      (fun k ↦ stdComplexGaussianMatrix (α k) (β k))
      (fun k Z ↦ (α k : ℝ) • Matrix.sampleCovariance
        (constEntryMatrix (α k) (β k) (γ k) + (σ k : ℂ) • Z))
      (fun _ _ ↦ (Matrix.isHermitian_sampleCovariance _).smul_real _)
      (scaledMarchenkoPasturMeasure lam (1 - lam₀)) := by
  let s : ℝ := Real.sqrt (1 - lam₀)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - lam₀ := Real.sq_sqrt (sub_nonneg.mpr hlam₁)
  have hbase : TendstoSpectralDistributionInProb
      (fun k ↦ stdComplexGaussianMatrix (α k) (β k))
      (fun k Z ↦ Matrix.sampleCovariance ((s : ℂ) • Z))
      (fun _ _ ↦ Matrix.isHermitian_sampleCovariance _)
      (scaledMarchenkoPasturMeasure lam (1 - lam₀)) := by
    rw [← hs_sq]
    exact marchenkoPastur_theorem_gaussian hS hs_nn
  have hsc_eq (k : ℕ) (Z : Matrix (Fin (α k)) (Fin (β k)) ℂ) :
      (α k : ℝ) • Matrix.sampleCovariance ((σ k : ℂ) • Z) =
        Matrix.sampleCovariance ((s : ℂ) • Z) := by
    have hα_pos : (0 : ℝ) < α k := Nat.cast_pos.mpr (hS.featureDim_pos k)
    have hcoef : ((α k : ℕ) : ℂ) * ((σ k : ℂ) * (σ k : ℂ)) = (s : ℂ) * (s : ℂ) := by
      exact_mod_cast (by
        rw [← sq, ← sq, hs_sq, hσ_sq k, mul_div_cancel₀ _ hα_pos.ne'] :
        (α k : ℝ) * (σ k * σ k) = s * s)
    ext i j
    simp only [Matrix.smul_apply, Matrix.sampleCovariance_apply, Fintype.card_fin, one_div,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_natCast, RCLike.star_def, map_mul,
      Complex.conj_ofReal]
    have hsum : ∑ x : Fin (β k), (σ k : ℂ) * Z i x * ((σ k : ℂ) * starRingEnd ℂ (Z j x)) =
        ((σ k : ℂ) * (σ k : ℂ)) * ∑ x : Fin (β k), Z i x * starRingEnd ℂ (Z j x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hsum_s : ∑ x : Fin (β k), (s : ℂ) * Z i x * ((s : ℂ) * starRingEnd ℂ (Z j x)) =
        ((s : ℂ) * (s : ℂ)) * ∑ x : Fin (β k), Z i x * starRingEnd ℂ (Z j x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum, hsum_s]
    push_cast
    calc ((α k : ℕ) : ℂ) * (((β k : ℕ) : ℂ)⁻¹ * (((σ k : ℂ) * (σ k : ℂ)) *
          ∑ x : Fin (β k), Z i x * starRingEnd ℂ (Z j x)))
        = ((β k : ℕ) : ℂ)⁻¹ * ((((α k : ℕ) : ℂ) * ((σ k : ℂ) * (σ k : ℂ))) *
            ∑ x : Fin (β k), Z i x * starRingEnd ℂ (Z j x)) := by ring
      _ = _ := by rw [hcoef]
  have : IsProbabilityMeasure (scaledMarchenkoPasturMeasure lam (1 - lam₀)) :=
    isProbabilityMeasure_scaledMarchenkoPasturMeasure hS.aspectRatio_pos.le (1 - lam₀)
  refine tendstoSpectralDistributionInProb_of_tendsto_resolventTransform_inProb
    (fun _ _ ↦ (Matrix.isHermitian_sampleCovariance _).smul_real _) fun z hz {ε} hε ↦ ?_
  have hbase_res :=
    (tendstoSpectralDistributionInProb_iff_tendsto_resolventTransform_inProb _).mp
      hbase z hz (ε := ε / 2) (half_pos hε)
  have hα_lim : Tendsto (fun k ↦ (α k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hS.tendsto_featureDim_atTop
  have herr_lim : Tendsto (fun k ↦ (2 : ℝ) / ((α k : ℝ) * |z.im|)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div_atTop (hα_lim.atTop_mul_const (abs_pos.mpr hz.ne'))
  have hev_small : ∀ᶠ k in atTop, (2 : ℝ) / ((α k : ℝ) * |z.im|) ≤ ε / 2 :=
    herr_lim.eventually (ge_mem_nhds (half_pos hε))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (hbase_res.mono_left (le_refl _))
  filter_upwards [hev_small] with k hk
  refine measureReal_mono (fun Z hZ ↦ ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  let A := (α k : ℝ) • Matrix.sampleCovariance
    (constEntryMatrix (α k) (β k) (γ k) + (σ k : ℂ) • Z)
  let B := Matrix.sampleCovariance ((s : ℂ) • Z)
  have hA : A.IsHermitian := (Matrix.isHermitian_sampleCovariance _).smul_real _
  have hB : B.IsHermitian := Matrix.isHermitian_sampleCovariance _
  have hrk : (A - B).rank ≤ 2 := by
    let H := constEntryMatrix (α k) (β k) (γ k)
    let W := (σ k : ℂ) • Z
    have hB' : B = (α k : ℝ) • Matrix.sampleCovariance W := (hsc_eq k Z).symm
    have hdiff : A - B =
        (((α k : ℝ) * (β k : ℝ)⁻¹ : ℝ) : ℂ) • (H * (H + W)ᴴ + W * Hᴴ) := by
      have hmat : (H + W) * (H + W)ᴴ - W * Wᴴ = H * (H + W)ᴴ + W * Hᴴ := by
        rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        ext i j; simp; ring
      change (α k : ℝ) • Matrix.sampleCovariance (H + W) - B = _
      rw [hB', ← smul_sub, ← wishartNormalized_eq_sampleCovariance (H + W),
        ← wishartNormalized_eq_sampleCovariance W, ← smul_sub, hmat]
      ext i j
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      push_cast; ring
    have hc_ne : ((((α k : ℝ) * (β k : ℝ)⁻¹ : ℝ) : ℂ)) ≠ 0 := by
      have hα_pos : (0 : ℝ) < α k := Nat.cast_pos.mpr (hS.featureDim_pos k)
      have hβ_pos : (0 : ℝ) < β k := Nat.cast_pos.mpr (hS.sampleSize_pos k)
      exact Complex.ofReal_ne_zero.mpr (mul_pos hα_pos (inv_pos.mpr hβ_pos)).ne'
    have hH_rk : H.rank ≤ 1 := by
      have hvec : H = Matrix.vecMulVec (fun _ ↦ γ k) (fun _ ↦ 1) := by
        ext i j; simp [H, Matrix.vecMulVec_apply]
      rw [hvec]; exact Matrix.rank_vecMulVec_le _ _
    rw [hdiff, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc_ne)]
    refine (Matrix.rank_add_le _ _).trans ?_
    calc (H * (H + W)ᴴ).rank + (W * Hᴴ).rank
        ≤ H.rank + Hᴴ.rank := add_le_add (Matrix.rank_mul_le_left _ _)
            (Matrix.rank_mul_le_right _ _)
      _ = H.rank + H.rank := by rw [Matrix.rank_conjTranspose]
      _ ≤ 1 + 1 := add_le_add hH_rk hH_rk
      _ = 2 := by norm_num
  have hpert := hA.norm_resolventTransform_spectralMeasure_sub_le_rank hB hz.ne'
  have hpert' : ‖resolventTransform (A.spectralMeasure hA : Measure ℝ) z -
      resolventTransform (B.spectralMeasure hB : Measure ℝ) z‖ ≤
      (2 : ℝ) / ((α k : ℝ) * |z.im|) := by
    refine hpert.trans ?_
    simp only [Fintype.card_fin]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hrk) (by positivity)
  have htri : ‖resolventTransform (A.spectralMeasure hA : Measure ℝ) z -
      resolventTransform (scaledMarchenkoPasturMeasure lam (1 - lam₀)) z‖ ≤
      ‖resolventTransform (A.spectralMeasure hA : Measure ℝ) z -
        resolventTransform (B.spectralMeasure hB : Measure ℝ) z‖ +
      ‖resolventTransform (B.spectralMeasure hB : Measure ℝ) z -
        resolventTransform (scaledMarchenkoPasturMeasure lam (1 - lam₀)) z‖ := by
    have := norm_add_le
      (resolventTransform (A.spectralMeasure hA : Measure ℝ) z -
        resolventTransform (B.spectralMeasure hB : Measure ℝ) z)
      (resolventTransform (B.spectralMeasure hB : Measure ℝ) z -
        resolventTransform (scaledMarchenkoPasturMeasure lam (1 - lam₀)) z)
    rwa [sub_add_sub_cancel] at this
  linarith [hpert', hk]

end NormalizedDecentralizedWishart

/-! ### Section 2: `L332` `α = 1` Pure-State Expectation Disproof & `L87` Upper Bound -/

section PageOneAndBounds

/-- Every normalized pure state on `Fin 1 × Fin β → ℂ` yields a `1 × 1` reduced density matrix
with vanishing von Neumann entropy (`L332`). -/
theorem vonNeumannEntropy_reducedDensityMatrix_fin_one (β : ℕ) (ψ : Fin 1 × Fin β → ℂ)
    (hψ : ∑ p : Fin 1 × Fin β, ‖ψ p‖ ^ 2 = 1) :
    (reducedDensityMatrix ψ).vonNeumannEntropy = 0 := by
  have hdm : (reducedDensityMatrix ψ).IsDensityMatrix := isDensityMatrix_reducedDensityMatrix hψ
  have h1 : reducedDensityMatrix ψ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simpa [Matrix.trace] using hdm.trace
  rw [h1, Matrix.vonNeumannEntropy_one]

/-- Strengthened refutation of `L332` at `α = 1`: for ANY `β > 0` and ANY measure `μ`
(in particular any probability measure) supported on normalized pure states `Fin 1 × Fin β → ℂ`,
the average reduced von Neumann entropy equals `0 ≠ -(2β)⁻¹ = asymptoticEntropyMP 1 β`. -/
theorem integral_vonNeumannEntropy_fin_one_ne_asymptoticEntropyMP {β : ℕ} (hβ : 0 < β)
    (μ : Measure (Fin 1 × Fin β → ℂ))
    (hμ : ∀ᵐ ψ ∂μ, ∑ p : Fin 1 × Fin β, ‖ψ p‖ ^ 2 = 1) :
    ∫ ψ, (reducedDensityMatrix ψ).vonNeumannEntropy ∂μ = 0 ∧
      ∫ ψ, (reducedDensityMatrix ψ).vonNeumannEntropy ∂μ ≠ asymptoticEntropyMP 1 (β : ℝ) := by
  have hae : (fun ψ : Fin 1 × Fin β → ℂ ↦ (reducedDensityMatrix ψ).vonNeumannEntropy) =ᵐ[μ] 0 :=
    hμ.mono fun ψ hψ ↦ vonNeumannEntropy_reducedDensityMatrix_fin_one β ψ hψ
  have hint : ∫ ψ, (reducedDensityMatrix ψ).vonNeumannEntropy ∂μ = 0 := by
    rw [integral_congr_ae hae]; simp
  have hβ_pos : (0 : ℝ) < β := Nat.cast_pos.mpr hβ
  have hmp : asymptoticEntropyMP 1 (β : ℝ) < 0 := by
    rw [asymptoticEntropyMP_apply, Real.log_one, zero_sub, neg_lt_zero]
    positivity
  exact ⟨hint, hint ▸ hmp.ne'⟩

/-- Non-vacuity witness for `integral_vonNeumannEntropy_fin_one_ne_asymptoticEntropyMP`. -/
theorem exists_fin_one_pureState_measure_ne_asymptoticEntropyMP {β : ℕ} (hβ : 0 < β) :
    ∃ (μ : Measure (Fin 1 × Fin β → ℂ)) (_ : IsProbabilityMeasure μ),
      (∀ᵐ ψ ∂μ, ∑ p : Fin 1 × Fin β, ‖ψ p‖ ^ 2 = 1) ∧
      ∫ ψ, (reducedDensityMatrix ψ).vonNeumannEntropy ∂μ = 0 ∧
      ∫ ψ, (reducedDensityMatrix ψ).vonNeumannEntropy ∂μ ≠ asymptoticEntropyMP 1 (β : ℝ) := by
  let ψ₀ : Fin 1 × Fin β → ℂ := fun p ↦ if p.2 = ⟨0, hβ⟩ then 1 else 0
  have hterm (b : Fin β) : ‖ψ₀ (0, b)‖ ^ 2 = if b = ⟨0, hβ⟩ then 1 else 0 := by
    by_cases hb : b = ⟨0, hβ⟩ <;> simp [ψ₀, hb]
  have hψ₀ : ∑ p : Fin 1 × Fin β, ‖ψ₀ p‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_one]
    simp_rw [hterm]
    simp
  let μ : Measure (Fin 1 × Fin β → ℂ) := Measure.dirac ψ₀
  have hmeas : MeasurableSet {ψ : Fin 1 × Fin β → ℂ | ∑ p : Fin 1 × Fin β, ‖ψ p‖ ^ 2 = 1} :=
    (isClosed_eq
      (by fun_prop : Continuous fun ψ : Fin 1 × Fin β → ℂ ↦ ∑ p : Fin 1 × Fin β, ‖ψ p‖ ^ 2)
      continuous_const).measurableSet
  have hμ_ae : ∀ᵐ ψ ∂μ, ∑ p : Fin 1 × Fin β, ‖ψ p‖ ^ 2 = 1 :=
    (ae_dirac_iff hmeas).mpr hψ₀
  exact ⟨μ, inferInstance, hμ_ae, integral_vonNeumannEntropy_fin_one_ne_asymptoticEntropyMP
    hβ μ hμ_ae⟩

/-- Exact tight upper bound formula from Fig. 1 caption (Sec. 2) at `α = 32`, `λ₀ = 2 / 5`. -/
theorem tightUpperExact_thirtyTwo_twoFifths_eq :
    tightUpperExact 32 (2 / 5 : ℝ) = -(2 / 5 : ℝ) * Real.log (2 / 5) -
      31 * ((1 - 2 / 5 : ℝ) / 31) * Real.log ((1 - 2 / 5 : ℝ) / 31) := by
  rw [tightUpperExact_apply]; norm_num

end PageOneAndBounds

/-! ### Section 3: QFT Momentum-Space Dominant Eigenvalue Lower Bound (`Sec. 5.1`) -/

section QFTDominantLowerBound

/-- Integrability of the dominant eigenvalue of the QFT reduced density matrix `ρ_QFT`. -/
theorem integrable_dominantEigenvalue_reducedDensityMatrix_qft
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (α β : ℕ) [NeZero α] (γ_c : ℂ) {δ : Fin (α * β) → Ω → ℂ}
    (hδ_mem : ∀ j, MemLp (δ j) 2 P) :
    let Q := fun ω ↦ qftUnitary (α * β) *ᵥ (fun j ↦ γ_c + δ j ω)
    Integrable (fun ω ↦ dominantEigenvalue
      (reducedDensityMatrix (bipartiteMulSplit α β (Q ω)))
      (isHermitian_reducedDensityMatrix _)) P := by
  intro Q
  let φ : (Fin (α * β) → ℂ) → {A : Matrix (Fin α) (Fin α) ℂ // A.IsHermitian} :=
    fun v ↦ ⟨reducedDensityMatrix (bipartiteMulSplit α β (qftUnitary (α * β) *ᵥ v)),
      isHermitian_reducedDensityMatrix _⟩
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk (continuous_matrix fun a₁ a₂ ↦ ?_) _
    simp only [reducedDensityMatrix_apply, bipartiteMulSplit_apply, Matrix.mulVec, dotProduct]
    fun_prop
  let eig₀ : (Fin (α * β) → ℂ) → ℝ := fun v ↦ (φ v).2.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have heig_cont : Continuous eig₀ :=
    (continuous_apply (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin α)))).comp
      (Matrix.continuous_eigenvalues₀.comp hφ_cont)
  have hvec_ae : AEMeasurable (fun ω (j : Fin (α * β)) ↦ γ_c + δ j ω) P :=
    aemeasurable_pi_iff.mpr fun j ↦
      aemeasurable_const.add (hδ_mem j).aestronglyMeasurable.aemeasurable
  have haes : AEStronglyMeasurable (fun ω ↦ dominantEigenvalue
      (reducedDensityMatrix (bipartiteMulSplit α β (Q ω)))
      (isHermitian_reducedDensityMatrix _)) P := by
    simp_rw [dominantEigenvalue_def]
    exact (heig_cont.measurable.comp_aemeasurable hvec_ae).aestronglyMeasurable
  have hmemQ (k : Fin (α * β)) : MemLp (fun ω ↦ Q ω k) 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦
      ((memLp_const γ_c).add (hδ_mem j)).const_mul _
  have hint_diag (a : Fin α) : Integrable (fun ω ↦
      Complex.reCLM (reducedDensityMatrix (bipartiteMulSplit α β (Q ω)) a a)) P :=
    Complex.reCLM.integrable_comp <| by
      simp only [reducedDensityMatrix_apply, bipartiteMulSplit_apply]
      exact integrable_finsetSum Finset.univ fun b _ ↦
        (hmemQ _).integrable_mul (hmemQ _).star
  have hint_tr : Integrable (fun ω ↦
      ((reducedDensityMatrix (bipartiteMulSplit α β (Q ω))).trace).re) P := by
    simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.reCLM_apply] using
      integrable_finsetSum Finset.univ fun a _ ↦ hint_diag a
  refine hint_tr.mono' haes (ae_of_all P fun ω ↦ ?_)
  have hpsd := posSemidef_reducedDensityMatrix (bipartiteMulSplit α β (Q ω))
  have hnn : 0 ≤ dominantEigenvalue _ hpsd.isHermitian := dominantEigenvalue_nonneg hpsd
  have hle_tr : dominantEigenvalue _ hpsd.isHermitian ≤
      ((reducedDensityMatrix (bipartiteMulSplit α β (Q ω))).trace).re := by
    have htc : ((reducedDensityMatrix (bipartiteMulSplit α β (Q ω))).trace).re =
        ∑ i : Fin (Fintype.card (Fin α)), hpsd.isHermitian.eigenvalues₀ i := by
      have hre : ((reducedDensityMatrix (bipartiteMulSplit α β (Q ω))).trace).re =
          ∑ i : Fin α, hpsd.isHermitian.eigenvalues i := by
        simpa [Complex.re_sum] using congr_arg Complex.re hpsd.isHermitian.trace_eq_sum_eigenvalues
      rw [hre]
      exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun i ↦ by
        rw [hpsd.isHermitian.eigenvalues_apply_equivOfCardEq]).symm
    rw [htc, dominantEigenvalue_def]
    exact Finset.single_le_sum (fun i _ ↦ hpsd.eigenvalues₀_nonneg i) (Finset.mem_univ _)
  rw [Real.norm_of_nonneg hnn]
  exact hle_tr

/-- Expected dominant eigenvalue bounds in QFT momentum space (`Sec. 5.1`, `eq_Q`, `L613–621`):
`lam₀ + (1 - lam₀) / α ≤ 𝔼[λ_max(ρ_QFT)] ≤ 1`. -/
theorem le_integral_dominantEigenvalue_reducedDensityMatrix_qft
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (α β : ℕ) [NeZero α] [NeZero β] (γ_c : ℂ) {δ : Fin (α * β) → Ω → ℂ} {σQFT lam₀ : ℝ}
    (hγ_norm : ‖γ_c‖ ^ 2 = lam₀ / ((α : ℝ) * β))
    (hσ_var : σQFT ^ 2 = (1 - lam₀) / ((α : ℝ) * β))
    (hδ_int : ∀ j, Integrable (δ j) P) (hδ_mean : ∀ j, ∫ ω, δ j ω ∂P = 0)
    (hδ_mem : ∀ j, MemLp (δ j) 2 P)
    (hδ_ortho : Pairwise (fun j₁ j₂ ↦ ∫ ω, δ j₁ ω * star (δ j₂ ω) ∂P = 0))
    (hδ_var : ∀ j, ∫ ω, ‖δ j ω‖ ^ 2 ∂P = σQFT ^ 2) :
    let Q := fun ω ↦ qftUnitary (α * β) *ᵥ (fun j ↦ γ_c + δ j ω)
    lam₀ + (1 - lam₀) / (α : ℝ) ≤
      ∫ ω, dominantEigenvalue (reducedDensityMatrix (bipartiteMulSplit α β (Q ω)))
        (isHermitian_reducedDensityMatrix _) ∂P ∧
    ∫ ω, dominantEigenvalue (reducedDensityMatrix (bipartiteMulSplit α β (Q ω)))
        (isHermitian_reducedDensityMatrix _) ∂P ≤ 1 := by
  intro Q
  have hint_dom := integrable_dominantEigenvalue_reducedDensityMatrix_qft α β γ_c hδ_mem
  have hmemQ (k : Fin (α * β)) : MemLp (fun ω ↦ Q ω k) 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦
      ((memLp_const γ_c).add (hδ_mem j)).const_mul _
  have hint_00 : Integrable (fun ω ↦
      reducedDensityMatrix (bipartiteMulSplit α β (Q ω)) 0 0) P := by
    simp only [reducedDensityMatrix_apply, bipartiteMulSplit_apply]
    exact integrable_finsetSum Finset.univ fun b _ ↦
      (hmemQ _).integrable_mul (hmemQ _).star
  have hint_trC : Integrable (fun ω ↦
      (reducedDensityMatrix (bipartiteMulSplit α β (Q ω))).trace) P := by
    simp only [Matrix.trace, Matrix.diag_apply, reducedDensityMatrix_apply, bipartiteMulSplit_apply]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hmemQ _).integrable_mul (hmemQ _).star
  have hlo : lam₀ + (1 - lam₀) / (α : ℝ) ≤
      ∫ ω, dominantEigenvalue (reducedDensityMatrix (bipartiteMulSplit α β (Q ω)))
        (isHermitian_reducedDensityMatrix _) ∂P := by
    have h00 := congr_arg Complex.re (integral_reducedDensityMatrix_qft_eq_zero_zero α β γ_c
      hγ_norm hσ_var hδ_int hδ_mean hδ_mem hδ_ortho hδ_var)
    dsimp only at h00
    dsimp only [Q] at hint_00
    rw [Complex.ofReal_re, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint_00] at h00
    rw [← h00]
    exact integral_mono (Complex.reCLM.integrable_comp hint_00) hint_dom fun ω ↦
      re_reducedDensityMatrix_diag_le_dominantEigenvalue (bipartiteMulSplit α β (Q ω)) 0
  have hhi : ∫ ω, dominantEigenvalue (reducedDensityMatrix (bipartiteMulSplit α β (Q ω)))
        (isHermitian_reducedDensityMatrix _) ∂P ≤ 1 := by
    have htr := congr_arg Complex.re (integral_trace_reducedDensityMatrix_qft_eq_one α β γ_c
      hγ_norm hσ_var hδ_int hδ_mean hδ_mem hδ_ortho hδ_var)
    dsimp only at htr
    dsimp only [Q] at hint_trC
    rw [Complex.one_re, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint_trC] at htr
    rw [← htr]
    refine integral_mono hint_dom (Complex.reCLM.integrable_comp hint_trC) fun ω ↦ ?_
    have hpsd := posSemidef_reducedDensityMatrix (bipartiteMulSplit α β (Q ω))
    have htc : ((reducedDensityMatrix (bipartiteMulSplit α β (Q ω))).trace).re =
        ∑ i : Fin (Fintype.card (Fin α)), hpsd.isHermitian.eigenvalues₀ i := by
      have hre : ((reducedDensityMatrix (bipartiteMulSplit α β (Q ω))).trace).re =
          ∑ i : Fin α, hpsd.isHermitian.eigenvalues i := by
        simpa [Complex.re_sum] using congr_arg Complex.re hpsd.isHermitian.trace_eq_sum_eigenvalues
      rw [hre]
      exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun i ↦ by
        rw [hpsd.isHermitian.eigenvalues_apply_equivOfCardEq]).symm
    change dominantEigenvalue _ hpsd.isHermitian ≤
      ((reducedDensityMatrix (bipartiteMulSplit α β (Q ω))).trace).re
    rw [htc, dominantEigenvalue_def]
    exact Finset.single_le_sum (fun i _ ↦ hpsd.eigenvalues₀_nonneg i) (Finset.mem_univ _)
  exact ⟨hlo, hhi⟩

end QFTDominantLowerBound

/-! ### Section 4: Trajectory Non-Uniqueness & Flexible-Bound Counterexamples (`Secs. 4.3, 5.2`) -/

section TrajectoryCounterexamples

private lemma isHermitian_diag4 (a b c d : ℝ) :
    (Matrix.diagonal fun i : Fin 4 ↦
      ((if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d : ℝ) :
        ℂ)).IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ by simp [IsSelfAdjoint]

private lemma diag4_spec {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) (hsum : a + b + c + d = 1) :
    let ρ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun i : Fin 4 ↦
      ((if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d : ℝ) : ℂ)
    ∃ hρ : ρ.IsDensityMatrix,
      dominantEigenvalue ρ hρ.isHermitian = a ∧
      subdominantEigenvalue (by simp) ρ hρ.isHermitian = b ∧
      ρ.vonNeumannEntropy = Real.negMulLog a + Real.negMulLog b +
        Real.negMulLog c + Real.negMulLog d := by
  intro ρ
  let v : Fin 4 → ℝ :=
    fun i ↦ if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d
  have hρ_dm : ρ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp [ha, hb, hc, hd],
     by rw [Matrix.trace_diagonal, Fin.sum_univ_four]
        simpa [ρ, ← Complex.ofReal_add] using congr_arg Complex.ofReal hsum⟩
  have hH : ρ.IsHermitian := hρ_dm.isHermitian
  have hcp : ρ.charpoly =
      (Polynomial.X - Polynomial.C (a : ℂ)) * (Polynomial.X - Polynomial.C (b : ℂ)) *
        (Polynomial.X - Polynomial.C (c : ℂ)) * (Polynomial.X - Polynomial.C (d : ℂ)) := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_four]
    simp
  have hrts : ρ.charpoly.roots.map RCLike.re = {a, b, c, d} := by
    rw [hcp, Polynomial.roots_mul, Polynomial.roots_mul, Polynomial.roots_mul,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C]
    · simp
    all_goals simp [Polynomial.X_sub_C_ne_zero]
  have hsort : List.ofFn hH.eigenvalues₀ = [a, b, c, d] := by
    rw [← hH.sort_roots_charpoly_eq_eigenvalues₀, hrts]
    have hp : List.Pairwise (· ≥ ·) [a, b, c, d] := by
      simp [hba, hcb, hdc, hdc.trans hcb, hcb.trans hba, hdc.trans (hcb.trans hba)]
    exact List.mergeSort_of_pairwise (by simpa [decide_eq_true_eq] using hp)
  have h0 : hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = a := by
    have hs := congr_arg (fun l : List ℝ ↦ l[0]?) hsort
    rw [List.getElem?_ofFn] at hs
    simpa using hs
  have h1 : hH.eigenvalues₀ ⟨1, by simp⟩ = b := by
    have hs := congr_arg (fun l : List ℝ ↦ l[1]?) hsort
    rw [List.getElem?_ofFn] at hs
    simpa using hs
  have h2 : hH.eigenvalues₀ ⟨2, by simp⟩ = c := by
    have hs := congr_arg (fun l : List ℝ ↦ l[2]?) hsort
    rw [List.getElem?_ofFn] at hs
    simpa using hs
  have h3 : hH.eigenvalues₀ ⟨3, by simp⟩ = d := by
    have hs := congr_arg (fun l : List ℝ ↦ l[3]?) hsort
    rw [List.getElem?_ofFn] at hs
    simpa using hs
  have hent : ρ.vonNeumannEntropy =
      Real.negMulLog a + Real.negMulLog b + Real.negMulLog c + Real.negMulLog d := by
    rw [hH.vonNeumannEntropy_eq_sum_negMulLog]
    have heqv : ∑ i : Fin 4, Real.negMulLog (hH.eigenvalues i) =
        ∑ i : Fin (Fintype.card (Fin 4)), Real.negMulLog (hH.eigenvalues₀ i) :=
      (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun i ↦ by
        rw [hH.eigenvalues_apply_equivOfCardEq]).symm
    have hfin4 : ∑ i : Fin (Fintype.card (Fin 4)), Real.negMulLog (hH.eigenvalues₀ i) =
        ∑ i : Fin 4, Real.negMulLog
          (hH.eigenvalues₀ ((finCongr (Fintype.card_fin 4)).symm i)) :=
      Fintype.sum_equiv (finCongr (Fintype.card_fin 4)) _ _ fun i ↦ by simp
    rw [heqv, hfin4, Fin.sum_univ_four]
    have e0 : (finCongr (Fintype.card_fin 4)).symm 0 = ⟨0, Fintype.card_pos⟩ := by ext; simp
    have e1 : (finCongr (Fintype.card_fin 4)).symm 1 = ⟨1, by simp⟩ := by ext; simp
    have e2 : (finCongr (Fintype.card_fin 4)).symm 2 = ⟨2, by simp⟩ := by ext; simp
    have e3 : (finCongr (Fintype.card_fin 4)).symm 3 = ⟨3, by simp⟩ := by ext; simp
    rw [e0, e1, e2, e3, h0, h1, h2, h3]
  exact ⟨hρ_dm, by rw [dominantEigenvalue_def]; exact h0,
    by rw [subdominantEigenvalue_def]; exact h1, hent⟩

/-- Explicit density matrix exceeding the flexible entropy bound (`L474`): for every `α ≥ 3`,
a single-bipartition state can exceed `asymptoticEntropy α α (1 / 2)`. -/
theorem exists_densityMatrix_above_flexible_entropy_bound {α : ℕ} (hα : 3 ≤ α) :
    let _ : Nonempty (Fin α) := ⟨⟨0, by omega⟩⟩
    ∃ (ρ : Matrix (Fin α) (Fin α) ℂ) (hρ : ρ.IsDensityMatrix),
      dominantEigenvalue ρ hρ.isHermitian = 1 / 2 ∧
      asymptoticEntropy (α : ℝ) (α : ℝ) (1 / 2) < ρ.vonNeumannEntropy := by
  have _ : Nonempty (Fin α) := ⟨⟨0, by omega⟩⟩
  have hα_pos : (0 : ℝ) < α := by positivity
  have hlo : ((Fintype.card (Fin α) : ℝ))⁻¹ ≤ 1 / 2 := by
    rw [Fintype.card_fin]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast (by omega : 2 ≤ α))).trans_eq
      (by norm_num)
  obtain ⟨ρ, hρ, hdom, hent⟩ := exists_densityMatrix_vonNeumannEntropy_eq_tightUpperExact
    (α := Fin α) (by simpa using (by omega : 2 ≤ α)) hlo (by norm_num)
  refine ⟨ρ, hρ, hdom, ?_⟩
  rw [hent, Fintype.card_fin]
  have hα1 : (0 : ℝ) < (α : ℝ) - 1 := by
    have : (3 : ℝ) ≤ α := Nat.cast_le.mpr hα
    linarith
  have hexp : (α : ℝ) / ((α : ℝ) - 1) ≤ 3 / 2 := by
    rw [div_le_div_iff₀ hα1 (by norm_num)]
    have : (3 : ℝ) ≤ α := Nat.cast_le.mpr hα
    linarith
  have h32_exp : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    norm_num at hsum
    have hsq : (3 / 2 : ℝ) ^ 2 < Real.exp (1 : ℝ) := by linarith
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    nlinarith [show Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 by
      rw [← Real.exp_add]; norm_num]
  have hlog_lt : Real.log ((α : ℝ) / ((α : ℝ) - 1)) < 1 / 2 := by
    calc Real.log ((α : ℝ) / ((α : ℝ) - 1))
        ≤ Real.log (3 / 2) := Real.log_le_log (div_pos hα_pos hα1) hexp
      _ < Real.log (Real.exp (1 / 2)) := Real.log_lt_log (by norm_num) h32_exp
      _ = 1 / 2 := Real.log_exp _
  rw [Real.log_div hα_pos.ne' hα1.ne'] at hlog_lt
  rw [tightUpperExact_apply, asymptoticEntropy_apply]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12, Real.log_div (by norm_num) hα1.ne',
    show (α : ℝ) / (2 * (α : ℝ)) = 1 / 2 by field_simp [hα_pos.ne']]
  linarith

/-- Non-uniqueness counterexample (`Sec. 5.2`, `L732`): two `Fin 4` density matrices with the
same dominant eigenvalue `1 / 2` and same entanglement gap `ln 2`, yet different entropies. -/
theorem exists_same_dominant_same_gap_different_entropy :
    ∃ (ρ₁ ρ₂ : Matrix (Fin 4) (Fin 4) ℂ) (hρ₁ : ρ₁.IsDensityMatrix) (hρ₂ : ρ₂.IsDensityMatrix),
      dominantEigenvalue ρ₁ hρ₁.isHermitian = dominantEigenvalue ρ₂ hρ₂.isHermitian ∧
      entanglementGap (by simp) ρ₁ hρ₁.isHermitian =
        entanglementGap (by simp) ρ₂ hρ₂.isHermitian ∧
      ρ₁.vonNeumannEntropy < ρ₂.vonNeumannEntropy := by
  obtain ⟨hρ₁, hd₁, hg₁, he₁⟩ := diag4_spec (a := 1 / 2) (b := 1 / 4) (c := 1 / 4) (d := 0)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
    (by norm_num)
  obtain ⟨hρ₂, hd₂, hg₂, he₂⟩ := diag4_spec (a := 1 / 2) (b := 1 / 4) (c := 1 / 8) (d := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num)
  refine ⟨_, _, hρ₁, hρ₂, hd₁.trans hd₂.symm, ?_, ?_⟩
  · rw [entanglementGap_def, entanglementGap_def, hd₁, hd₂, hg₁, hg₂]
  · rw [he₁, he₂, Real.negMulLog_zero, add_zero]
    have h14 : Real.negMulLog (1 / 4 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
      rw [Real.negMulLog, one_div (4 : ℝ), Real.log_inv,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    have h18 : Real.negMulLog (1 / 8 : ℝ) = (3 / 8 : ℝ) * Real.log 2 := by
      rw [Real.negMulLog, one_div (8 : ℝ), Real.log_inv,
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      ring
    rw [h14, h18]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Non-uniqueness counterexample (`Sec. 5.2`, `L732`): two `Fin 4` density matrices with the
same dominant eigenvalue `1 / 2` and same von Neumann entropy, yet strictly different gaps. -/
theorem exists_same_dominant_same_entropy_different_gap :
    ∃ (ρ₁ ρ₂ : Matrix (Fin 4) (Fin 4) ℂ) (hρ₁ : ρ₁.IsDensityMatrix) (hρ₂ : ρ₂.IsDensityMatrix),
      dominantEigenvalue ρ₁ hρ₁.isHermitian = dominantEigenvalue ρ₂ hρ₂.isHermitian ∧
      ρ₁.vonNeumannEntropy = ρ₂.vonNeumannEntropy ∧
      entanglementGap (by simp) ρ₂ hρ₂.isHermitian <
        entanglementGap (by simp) ρ₁ hρ₁.isHermitian := by
  obtain ⟨hρ₁, hd₁, hg₁, he₁⟩ := diag4_spec (a := 1 / 2) (b := 3 / 8) (c := 1 / 8) (d := 0)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  let φ : ℝ → ℝ := fun p ↦ Real.negMulLog (1 / 2) + Real.negMulLog p +
    2 * Real.negMulLog ((1 / 2 - p) / 2)
  have hcont : ContinuousOn φ (Set.Icc (3 / 8 : ℝ) (1 / 2)) := by
    refine Continuous.continuousOn ?_
    exact ((continuous_const.add Real.continuous_negMulLog).add
      (continuous_const.mul (Real.continuous_negMulLog.comp (by fun_prop))))
  have htop : φ (3 / 8) = Real.negMulLog (1 / 2) + Real.negMulLog (3 / 8) +
      Real.negMulLog (1 / 8) + (1 / 8 : ℝ) * Real.log 2 := by
    dsimp [φ]
    rw [show (1 / 2 - (3 / 8 : ℝ)) / 2 = 1 / 16 by norm_num]
    simp_rw [Real.negMulLog]
    rw [one_div (16 : ℝ), one_div (8 : ℝ), Real.log_inv, Real.log_inv,
      show (16 : ℝ) = 2 ^ 4 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_pow, Real.log_pow]
    ring
  have hE_gt : Real.negMulLog (1 / 2) + Real.negMulLog (3 / 8) + Real.negMulLog (1 / 8) <
      φ (3 / 8) := by
    rw [htop]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hbot : φ (1 / 2) = Real.log 2 := by
    dsimp [φ]
    rw [show (1 / 2 - (1 / 2 : ℝ)) / 2 = 0 by norm_num, Real.negMulLog_zero, mul_zero, add_zero,
      Real.negMulLog, one_div (2 : ℝ), Real.log_inv]
    ring
  have hE_lt : φ (1 / 2) <
      Real.negMulLog (1 / 2) + Real.negMulLog (3 / 8) + Real.negMulLog (1 / 8) := by
    rw [hbot]
    simp_rw [Real.negMulLog]
    rw [one_div (2 : ℝ), show (3 / 8 : ℝ) = 3 / 2 ^ 3 by norm_num, one_div (8 : ℝ), Real.log_inv,
      Real.log_div (by norm_num) (by norm_num), Real.log_inv,
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    have hlog_cmp : 3 * Real.log 3 < 8 * Real.log 2 := by
      have hpow : (3 : ℝ) ^ 3 < (2 : ℝ) ^ 8 := by norm_num
      have hl := Real.log_lt_log (by norm_num) hpow
      rw [Real.log_pow, Real.log_pow] at hl
      push_cast at hl
      linarith
    push_cast at hlog_cmp ⊢
    linarith
  obtain ⟨p, hp, hp_eq⟩ := intermediate_value_Icc' (by norm_num : (3 / 8 : ℝ) ≤ 1 / 2) hcont
    ⟨hE_lt.le, hE_gt.le⟩
  have hp_gt : (3 / 8 : ℝ) < p := by
    rcases eq_or_lt_of_le hp.1 with rfl | hlt
    · exact False.elim (hE_gt.ne hp_eq.symm)
    · exact hlt
  have htail_nn : 0 ≤ (1 / 2 - p) / 2 := by linarith [hp.2]
  have htail_le : (1 / 2 - p) / 2 ≤ p := by linarith [hp.1]
  obtain ⟨hρ₂, hd₂, hg₂, he₂⟩ := diag4_spec (a := 1 / 2) (b := p)
    (c := (1 / 2 - p) / 2) (d := (1 / 2 - p) / 2)
    (by norm_num) (by linarith [hp.1]) htail_nn htail_nn hp.2 htail_le le_rfl (by ring)
  refine ⟨_, _, hρ₁, hρ₂, hd₁.trans hd₂.symm, ?_, ?_⟩
  · rw [he₁, Real.negMulLog_zero, add_zero, he₂]
    dsimp [φ] at hp_eq
    linarith [hp_eq]
  · simp only [entanglementGap_def, hd₁, hd₂, hg₁, hg₂]
    exact sub_lt_sub_left (Real.log_lt_log (by norm_num) hp_gt) _

/-- Counterexample to the naive inverse entropy-gap trend (`Sec. 5.2`, `L730`): two `Fin 4`
density matrices where `ρ₂` has BOTH strictly higher entropy and strictly larger gap than `ρ₁`. -/
theorem exists_higher_entropy_and_larger_gap :
    ∃ (ρ₁ ρ₂ : Matrix (Fin 4) (Fin 4) ℂ) (hρ₁ : ρ₁.IsDensityMatrix) (hρ₂ : ρ₂.IsDensityMatrix),
      ρ₁.vonNeumannEntropy < ρ₂.vonNeumannEntropy ∧
      entanglementGap (by simp) ρ₁ hρ₁.isHermitian <
        entanglementGap (by simp) ρ₂ hρ₂.isHermitian := by
  obtain ⟨hρ₁, hd₁, hg₁, he₁⟩ := diag4_spec (a := 1 / 2) (b := 1 / 2) (c := 0) (d := 0)
    (by norm_num) (by norm_num) le_rfl le_rfl le_rfl (by norm_num) le_rfl (by norm_num)
  obtain ⟨hρ₂, hd₂, hg₂, he₂⟩ := diag4_spec (a := 3 / 5) (b := 1 / 5) (c := 1 / 5) (d := 0)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
    (by norm_num)
  refine ⟨_, _, hρ₁, hρ₂, ?_, ?_⟩
  · rw [he₁, he₂, Real.negMulLog_zero, add_zero, add_zero]
    have hE1 : Real.negMulLog (1 / 2 : ℝ) + Real.negMulLog (1 / 2 : ℝ) = Real.log 2 := by
      rw [Real.negMulLog, one_div (2 : ℝ), Real.log_inv]; ring
    have hE2 : Real.negMulLog (3 / 5 : ℝ) + Real.negMulLog (1 / 5 : ℝ) +
        Real.negMulLog (1 / 5 : ℝ) = Real.log 5 - (3 / 5 : ℝ) * Real.log 3 := by
      simp_rw [Real.negMulLog]
      rw [Real.log_div (by norm_num) (by norm_num), one_div (5 : ℝ), Real.log_inv]
      ring
    rw [hE1, hE2]
    have hcmp : (5 : ℝ) ^ 5 > 2 ^ 5 * 3 ^ 3 := by norm_num
    have hl := Real.log_lt_log (by norm_num) hcmp
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow] at hl
    push_cast at hl
    linarith
  · simp only [entanglementGap_def, hd₁, hd₂, hg₁, hg₂, sub_self, sub_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Flexible-gap boundary counterexamples (`Sec. 5.2`, `L730`): for `α = 4`, `β = 16`, `λ₀ = 1/2`,
density matrices on `Fin 4` can lie strictly below or strictly above `asymptoticGap 4 16 (1/2)`. -/
theorem exists_densityMatrix_below_and_above_asymptoticGap :
    ∃ (ρ₁ ρ₂ : Matrix (Fin 4) (Fin 4) ℂ) (hρ₁ : ρ₁.IsDensityMatrix) (hρ₂ : ρ₂.IsDensityMatrix),
      dominantEigenvalue ρ₁ hρ₁.isHermitian = 1 / 2 ∧
      dominantEigenvalue ρ₂ hρ₂.isHermitian = 1 / 2 ∧
      entanglementGap (by simp) ρ₁ hρ₁.isHermitian < asymptoticGap 4 16 (1 / 2) ∧
      asymptoticGap 4 16 (1 / 2) < entanglementGap (by simp) ρ₂ hρ₂.isHermitian := by
  obtain ⟨hρ₁, hd₁, hg₁, _⟩ := diag4_spec (a := 1 / 2) (b := 1 / 2) (c := 0) (d := 0)
    (by norm_num) (by norm_num) le_rfl le_rfl le_rfl (by norm_num) le_rfl (by norm_num)
  obtain ⟨hρ₂, hd₂, hg₂, _⟩ := diag4_spec (a := 1 / 2) (b := 1 / 6) (c := 1 / 6) (d := 1 / 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
    (by norm_num)
  have harg : (1 - 1 / 2 : ℝ) / 4 * (1 + Real.sqrt (4 / 16)) ^ 2 = 9 / 32 := by
    rw [show (4 : ℝ) / 16 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hgap_val : asymptoticGap 4 16 (1 / 2) = Real.log (16 / 9) := by
    rw [asymptoticGap_apply, harg, one_div (2 : ℝ), Real.log_inv,
      Real.log_div (by norm_num) (by norm_num), show (32 : ℝ) = 2 * 16 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    ring
  refine ⟨_, _, hρ₁, hρ₂, hd₁, hd₂, ?_, ?_⟩
  · simp only [entanglementGap_def, hd₁, hg₁, sub_self, hgap_val]
    exact Real.log_pos (by norm_num)
  · simp only [entanglementGap_def, hd₂, hg₂, hgap_val,
      ← Real.log_div (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num : (1 / 6 : ℝ) ≠ 0),
      show (1 / 2 : ℝ) / (1 / 6) = 3 by norm_num]
    exact Real.log_lt_log (by norm_num) (by norm_num)

end TrajectoryCounterexamples

/-! ### Section 5: Full Differentiability of Rényi Entropy at `d = 1` (`Sec. 5.3`, `L810`) -/

section RenyiDerivativeAtOne

/-- Derivative `E_d'(ρ)` at `d = 1` equals `-(1 / 2) * Var_ρ(ln λ)`. -/
def renyiDerivAtOne {α : Type*} [Fintype α] [DecidableEq α] (ρ : Matrix α α ℂ)
    (hρ : ρ.IsHermitian) : ℝ :=
  -((∑ i : α, hρ.eigenvalues i * (Real.log (hρ.eigenvalues i)) ^ 2 -
      (∑ i : α, hρ.eigenvalues i * Real.log (hρ.eigenvalues i)) ^ 2) / 2)

theorem renyiDerivAtOne_def {α : Type*} [Fintype α] [DecidableEq α] (ρ : Matrix α α ℂ)
    (hρ : ρ.IsHermitian) :
    renyiDerivAtOne ρ hρ = -((∑ i : α, hρ.eigenvalues i * (Real.log (hρ.eigenvalues i)) ^ 2 -
      (∑ i : α, hρ.eigenvalues i * Real.log (hρ.eigenvalues i)) ^ 2) / 2) := by rfl

private def posEigsSet {α : Type*} [Fintype α] [DecidableEq α] {ρ : Matrix α α ℂ}
    (hρ : ρ.IsHermitian) : Finset α :=
  Finset.univ.filter fun i ↦ 0 < hρ.eigenvalues i

private lemma sum_posEigs_rpow_eq {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) {d : ℝ} (hd0 : d ≠ 0) :
    ∑ i : α, (hρ.isHermitian.eigenvalues i) ^ d =
      ∑ i ∈ posEigsSet hρ.isHermitian, (hρ.isHermitian.eigenvalues i) ^ d :=
  (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
    rw [le_antisymm (by simpa [posEigsSet] using hi) (hρ.eigenvalues_nonneg i),
      Real.zero_rpow hd0]).symm

/-- Exact differentiability of `d ↦ matrixRenyiEntropy d ρ hρ.isHermitian` at `d = 1` via
Cauchy's mean value theorem (`L749`, `L810`). -/
theorem hasDerivAt_matrixRenyiEntropy_one {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) :
    HasDerivAt (fun d ↦ matrixRenyiEntropy d ρ hρ.isHermitian)
      (renyiDerivAtOne ρ hρ.isHermitian) 1 := by
  let S := posEigsSet hρ.isHermitian
  have hS_ne : S.Nonempty := by
    by_contra h0
    have hle : ∑ i : α, hρ.isHermitian.eigenvalues i ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
      by_contra! hp
      exact h0 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩⟩
    have htr : ∑ i : α, hρ.isHermitian.eigenvalues i = 1 := by
      simpa [hρ.trace] using (congr_arg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues).symm
    linarith
  let Z : ℝ → ℝ := fun d ↦ ∑ i ∈ S, (hρ.isHermitian.eigenvalues i) ^ d
  let Z' : ℝ → ℝ :=
    fun d ↦ ∑ i ∈ S, (hρ.isHermitian.eigenvalues i) ^ d * Real.log (hρ.isHermitian.eigenvalues i)
  let Z'' : ℝ → ℝ := fun d ↦ ∑ i ∈ S,
    (hρ.isHermitian.eigenvalues i) ^ d * (Real.log (hρ.isHermitian.eigenvalues i)) ^ 2
  have hZ_pos (d : ℝ) : 0 < Z d :=
    let ⟨i₀, hi₀⟩ := hS_ne
    (Real.rpow_pos_of_pos (Finset.mem_filter.mp hi₀).2 d).trans_le (Finset.single_le_sum
      (fun i hi ↦ Real.rpow_nonneg (Finset.mem_filter.mp hi).2.le d) hi₀)
  have hZ_d (d : ℝ) : HasDerivAt Z (Z' d) d :=
    HasDerivAt.fun_sum fun _ hi ↦
      (Real.hasStrictDerivAt_const_rpow (Finset.mem_filter.mp hi).2 d).hasDerivAt
  have hZ'_d (d : ℝ) : HasDerivAt Z' (Z'' d) d := by
    refine (HasDerivAt.fun_sum fun i hi ↦
      ((Real.hasStrictDerivAt_const_rpow (Finset.mem_filter.mp hi).2 d).hasDerivAt.mul_const
        (Real.log (hρ.isHermitian.eigenvalues i)))).congr_deriv ?_
    dsimp [Z'']
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  let L : ℝ → ℝ := fun d ↦ Real.log (Z d)
  let L' : ℝ → ℝ := fun d ↦ Z' d / Z d
  have hL_d (d : ℝ) : HasDerivAt L (L' d) d := (hZ_d d).log (hZ_pos d).ne'
  have hZ1 : Z 1 = 1 := by
    have hsum1 : ∑ i : α, hρ.isHermitian.eigenvalues i = 1 := by
      simpa [hρ.trace] using (congr_arg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues).symm
    simpa [Z, hsum1] using (sum_posEigs_rpow_eq hρ.posSemidef (d := 1) one_ne_zero).symm
  have hL1 : L 1 = 0 := by simp [L, hZ1]
  have hZ'1_eq : Z' 1 =
      ∑ i : α, hρ.isHermitian.eigenvalues i * Real.log (hρ.isHermitian.eigenvalues i) := by
    dsimp [Z', S]
    simp_rw [Real.rpow_one]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    rw [le_antisymm (by simpa [posEigsSet] using hi) (hρ.posSemidef.eigenvalues_nonneg i),
      zero_mul]
  have hZ''1_eq : Z'' 1 =
      ∑ i : α, hρ.isHermitian.eigenvalues i * (Real.log (hρ.isHermitian.eigenvalues i)) ^ 2 := by
    dsimp [Z'', S]
    simp_rw [Real.rpow_one]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    rw [le_antisymm (by simpa [posEigsSet] using hi) (hρ.posSemidef.eigenvalues_nonneg i),
      zero_mul]
  have hL'1_eq : L' 1 = Z' 1 := by simp [L', hZ1]
  have hvn_eq : -L' 1 = ρ.vonNeumannEntropy := by
    rw [hL'1_eq, hZ'1_eq, hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.negMulLog, neg_mul]
  let L'' : ℝ := Z'' 1 - (Z' 1) ^ 2
  have hL'_d1 : HasDerivAt L' L'' 1 := by
    have hdiv := (hZ'_d 1).div (hZ_d 1) (hZ_pos 1).ne'
    refine hdiv.congr_deriv ?_
    rw [hZ1]; dsimp [L'']; ring
  have hrderiv_eq : renyiDerivAtOne ρ hρ.isHermitian = -(L'' / 2) := by
    rw [renyiDerivAtOne_def]; dsimp [L'']; rw [hZ''1_eq, hZ'1_eq]
  have hslope_L' : Tendsto (slope L' 1) (𝓝[≠] 1) (𝓝 L'') :=
    hasDerivAt_iff_tendsto_slope.mp hL'_d1
  rw [hrderiv_eq, hasDerivAt_iff_tendsto_slope]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have h_ev := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hslope_L' (2 * ε) (by linarith))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp h_ev
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min r (1 / 2), lt_min hr_pos (by norm_num), fun {d} hd hne1 ↦ ?_⟩
  have hd_r : dist d 1 < r := hd.trans_le (min_le_left _ _)
  have hd_pos : 0 < d := by
    have hdist : |d - 1| < 1 / 2 := by
      simpa [Real.dist_eq] using hd.trans_le (min_le_right _ _)
    linarith [(abs_lt.mp hdist).1]
  let hfun : ℝ → ℝ := fun t ↦ L t - L' 1 * (t - 1)
  let gfun : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  have hh_1 : hfun 1 = 0 := by simp [hfun, hL1]
  have hg_1 : gfun 1 = 0 := by simp [gfun]
  have hh_d (t : ℝ) : HasDerivAt hfun (L' t - L' 1) t := by
    have hl : HasDerivAt (fun x : ℝ ↦ L' 1 * (x - 1)) (L' 1) t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul (L' 1)
    exact (hL_d t).fun_sub hl
  have hg_d (t : ℝ) : HasDerivAt gfun (2 * (t - 1)) t :=
    ((((hasDerivAt_id t).sub_const 1).pow 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by rw [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one, mul_one]; rfl)
  have hslope_F : slope (fun t ↦ matrixRenyiEntropy t ρ hρ.isHermitian) 1 d =
      -(hfun d / gfun d) := by
    rw [slope_def_field, matrixRenyiEntropy_one,
      matrixRenyiEntropy_of_ne hd_pos.ne' hne1, sum_posEigs_rpow_eq hρ.posSemidef hd_pos.ne',
      ← hvn_eq]
    have hdn1 : d - 1 ≠ 0 := sub_ne_zero.mpr hne1
    have h1d : 1 - d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
    dsimp only [S, Z, L, hfun, gfun]
    field_simp [hdn1, h1d]; ring
  have hratio_c : ∃ c : ℝ, c ≠ 1 ∧ dist c 1 < r ∧
      hfun d / gfun d = (1 / 2) * slope L' 1 c := by
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · obtain ⟨c, hc, hcmv⟩ := exists_ratio_hasDerivAt_eq_ratio_slope hfun
        (fun t ↦ L' t - L' 1) hlt (fun x _ ↦ (hh_d x).continuousAt.continuousWithinAt)
        (fun x _ ↦ hh_d x) gfun (fun t ↦ 2 * (t - 1))
        (fun x _ ↦ (hg_d x).continuousAt.continuousWithinAt) (fun x _ ↦ hg_d x)
      rw [hh_1, hg_1, zero_sub, zero_sub] at hcmv
      have hcd : dist c 1 < dist d 1 := by
        rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2),
          abs_of_neg (sub_neg.mpr hlt)]
        linarith [hc.1]
      refine ⟨c, hc.2.ne, hcd.trans hd_r, ?_⟩
      have hdn1 : d - 1 ≠ 0 := sub_ne_zero.mpr hlt.ne
      have hcn1 : c - 1 ≠ 0 := sub_ne_zero.mpr hc.2.ne
      dsimp [gfun] at hcmv ⊢
      rw [slope_def_field]
      have hcmv' : (d - 1) ^ 2 * (L' c - L' 1) = hfun d * (2 * (c - 1)) := by linarith
      field_simp [hdn1, hcn1]; linarith
    · obtain ⟨c, hc, hcmv⟩ := exists_ratio_hasDerivAt_eq_ratio_slope hfun
        (fun t ↦ L' t - L' 1) hgt (fun x _ ↦ (hh_d x).continuousAt.continuousWithinAt)
        (fun x _ ↦ hh_d x) gfun (fun t ↦ 2 * (t - 1))
        (fun x _ ↦ (hg_d x).continuousAt.continuousWithinAt) (fun x _ ↦ hg_d x)
      rw [hh_1, hg_1, sub_zero, sub_zero] at hcmv
      have hcd : dist c 1 < dist d 1 := by
        rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1),
          abs_of_pos (sub_pos.mpr hgt)]
        linarith [hc.2]
      refine ⟨c, hc.1.ne', hcd.trans hd_r, ?_⟩
      have hdn1 : d - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
      have hcn1 : c - 1 ≠ 0 := sub_ne_zero.mpr hc.1.ne'
      dsimp [gfun] at hcmv ⊢
      rw [slope_def_field]
      field_simp [hdn1, hcn1]; linarith
  obtain ⟨c, hc1, hcr, heq⟩ := hratio_c
  have hc_lt : dist (slope L' 1 c) L'' < 2 * ε := hr hcr hc1
  rw [hslope_F, heq]
  rw [Real.dist_eq] at hc_lt ⊢
  rw [show -((1 / 2 : ℝ) * slope L' 1 c) - -(L'' / 2) = -(1 / 2) * (slope L' 1 c - L'') by ring,
    abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- Full differentiability of `d ↦ matrixRenyiEntropy d ρ hρ.isHermitian` on `(0, ∞)` (`L810`). -/
theorem differentiableOn_matrixRenyiEntropy_Ioi {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) :
    DifferentiableOn ℝ (fun d ↦ matrixRenyiEntropy d ρ hρ.isHermitian) (Set.Ioi 0) := by
  intro d hd
  by_cases hd1 : d = 1
  · subst hd1
    exact (hasDerivAt_matrixRenyiEntropy_one hρ).differentiableAt.differentiableWithinAt
  · exact ((differentiableOn_matrixRenyiEntropy hρ).continuousOn.continuousAt
      ((isOpen_Ioi.sdiff isClosed_singleton).mem_nhds ⟨hd, hd1⟩) |> fun _ ↦
      (differentiableOn_matrixRenyiEntropy hρ).differentiableAt
        ((isOpen_Ioi.sdiff isClosed_singleton).mem_nhds ⟨hd, hd1⟩)).differentiableWithinAt

/-- Differentiability of the 3D Rényi entanglement trajectory `d ↦ (λ₀, E_d(ρ), d)` on `(0, ∞)`
(`Sec. 5.3`, `L806`, `L810`). -/
theorem differentiableOn_renyiTrajectory3D {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) :
    DifferentiableOn ℝ
      (fun d : ℝ ↦ (dominantEigenvalue ρ hρ.isHermitian,
        matrixRenyiEntropy d ρ hρ.isHermitian, d))
      (Set.Ioi 0) :=
  (differentiableOn_const _).prodMk
    ((differentiableOn_matrixRenyiEntropy_Ioi hρ).prodMk differentiableOn_id)

end RenyiDerivativeAtOne

end Papers.arxiv_2303_13587
