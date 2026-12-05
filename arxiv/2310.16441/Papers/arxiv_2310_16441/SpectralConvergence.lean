module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Levi, Alon Beck, Yohai Bar-Sinai,
   "Grokking in Linear Estimators -- A Solvable Model that Groks without Understanding",
   arXiv:2310.16441 (v1), https://arxiv.org/abs/2310.16441. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16441.Basic
public import Papers.arxiv_2310_16441.MarchenkoPasturLosses
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPasturProof

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Empirical Spectral Measures and Marchenko–Pastur Convergence

This module bridges the finite-dimensional linear teacher-student model in `Basic` to the
Marchenko–Pastur limit in `MarchenkoPasturLosses`:

1. **Canonical sample covariance linkage (`empiricalGram_eq_sampleCovariance`)**: identifies
   `empiricalGram x` with `Matrix.sampleCovariance` of the transposed data matrix.
2. **Empirical spectral measure representation (`avg_eigenvalues_eq_integral_spectralMeasure`)**:
   identifies `(1 / dIn) ∑ i, f (ν i)` for any orthogonal diagonalization
   `Cov = U * diagonal ν * Uᵀ` with `∫ x, f x ∂(Cov.spectralMeasure hHerm)`.
3. **Exact initialization expectation (`expected_gfLosses_eq_spectralIntegral`,
   `expected_gfLosses_eq_spectralIntegral_gaussian`)**: proves that over independent
   coordinatewise zero-mean initialization `S₀, T` of variance `(2 dIn)⁻¹`, the expected
   finite-`dIn` gradient-flow losses equal the empirical spectral integrals
   `∫ ν, ν * exp(-4 η₀ ν t) ∂L_Cov` and `∫ ν, exp(-4 η₀ ν t) ∂L_Cov`.
4. **Almost-sure Marchenko–Pastur convergence (`tendsto_ae_spectralMeasure_empiricalGram_gaussian`,
   `tendsto_ae_spectralIntegral_gfLosses_marchenkoPastur`,
   `tendsto_ae_spectralIntegral_wdKernel_marchenkoPastur`)**: proves that for i.i.d. standard
   Gaussian training samples under a Marchenko–Pastur schedule `dIn k / N k → λ`, the empirical
   spectral measure of `empiricalGram (X k ω)` converges weakly almost surely to
   `marchenkoPasturMeasure λ`, and the empirical spectral loss integrals converge almost surely
   to `mpTrainLoss η₀ λ t`, `mpGenLoss η₀ λ t`, and the weight-decay ridge kernels.

## Source correspondence

- `arXiv:2310.16441v1`, Section 3.1.1 (`\label{sec:simplified}`, Eqs. `\ref{eq:MPD}`,
  `\ref{eq:MP_loss_sums}`, `\ref{eq:train_loss_anal}`), Section 3.3 (Eq. `\ref{eq:WD_losses}`),
  and Appendix D (Eqs. `(895)`, `\ref{eq:large_random_vectors_approximation}`).

## Formalization notes

None for the results formalized in this module.
-/

public section

namespace Papers.arxiv_2310_16441

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section FiniteSpectralAverages

/-- The empirical input covariance `empiricalGram x` equals `Matrix.sampleCovariance` of the
`dIn × N` data matrix whose columns are the sample vectors `x i`. -/
theorem empiricalGram_eq_sampleCovariance {N dIn : ℕ} (x : Fin N → Fin dIn → ℝ) :
    empiricalGram x = Matrix.sampleCovariance (Matrix.of fun j i ↦ x i j) := by
  ext j k
  simp [empiricalGram_apply, Matrix.sampleCovariance_apply]

/-- For any orthogonal diagonalization `Cov = U * Matrix.diagonal ν * Uᵀ` (`Uᵀ * U = 1`,
`0 < dIn`), the uniform eigenvalue average `(1 / dIn) ∑ i, f (ν i)` equals the integral of `f`
against `Cov.spectralMeasure hHerm`. -/
theorem avg_eigenvalues_eq_integral_spectralMeasure {dIn : ℕ} (hdIn : 0 < dIn)
    {Cov U : Matrix (Fin dIn) (Fin dIn) ℝ} {ν : Fin dIn → ℝ}
    (hU : Uᵀ * U = 1) (hdiag : Cov = U * Matrix.diagonal ν * Uᵀ)
    (hHerm : Cov.IsHermitian) (f : ℝ → ℝ) :
    (dIn : ℝ)⁻¹ * ∑ i : Fin dIn, f (ν i) =
      ∫ x, f x ∂(@Matrix.spectralMeasure (Fin dIn) ℝ _ _ _
        (Fin.pos_iff_nonempty.mp hdIn) Cov hHerm) := by
  have hne : Nonempty (Fin dIn) := Fin.pos_iff_nonempty.mp hdIn
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  let uU : (Matrix (Fin dIn) (Fin dIn) ℝ)ˣ := ⟨U, Uᵀ, hUU, hU⟩
  have huU_inv : (uU.val)⁻¹ = Uᵀ := Matrix.inv_eq_left_inv hU
  have hDiagHerm : (Matrix.diagonal ν).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hconj : Cov = uU.val * Matrix.diagonal ν * (uU.val)⁻¹ := by
    rw [huU_inv]
    exact hdiag
  have hspec : Cov.spectralMeasure hHerm = (Matrix.diagonal ν).spectralMeasure hDiagHerm := by
    rw [show Cov.spectralMeasure hHerm =
        (uU.val * Matrix.diagonal ν * (uU.val)⁻¹).spectralMeasure (hconj ▸ hHerm) by
      congr 1]
    exact Matrix.spectralMeasure_units_conj hDiagHerm uU (hconj ▸ hHerm)
  rw [hspec, Matrix.integral_spectralMeasure_eq_sum_eigenvalues₀, smul_eq_mul]
  have hchar : (Matrix.diagonal ν).charpoly =
      ∏ i : Fin dIn, (Polynomial.X - Polynomial.C (ν i)) :=
    Matrix.charpoly_diagonal ν
  have hroots :
      (Matrix.diagonal ν).charpoly.roots =
        Multiset.map ν Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hsort := hDiagHerm.sort_roots_charpoly_eq_eigenvalues₀
  have hmult : (Multiset.map hDiagHerm.eigenvalues₀ Finset.univ.val) =
      Multiset.map ν Finset.univ.val := by
    have h1 : (List.ofFn hDiagHerm.eigenvalues₀ : Multiset ℝ) =
        Multiset.map hDiagHerm.eigenvalues₀ Finset.univ.val := by
      simp
    have h2 : ((Multiset.map RCLike.re (Matrix.diagonal ν).charpoly.roots).sort
        (fun x1 x2 ↦ x1 ≥ x2) : Multiset ℝ) =
        Multiset.map RCLike.re (Matrix.diagonal ν).charpoly.roots :=
      Multiset.sort_eq _ _
    rw [← h1, ← hsort, h2, hroots, Multiset.map_map]
    rfl
  have hsum_eq : (∑ i : Fin (Fintype.card (Fin dIn)), f (hDiagHerm.eigenvalues₀ i)) =
      ∑ i : Fin dIn, f (ν i) := by
    have hm := congrArg (fun m : Multiset ℝ ↦ (m.map f).sum) hmult
    simp only [Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum] at hm
    exact hm
  rw [hsum_eq, Fintype.card_fin]

/-- Exact finite-`dIn` expectation of `gfTrainLossVec` and `gfGenLossVec` over coordinatewise
independent zero-mean initialization vectors `S₀, T : Ω → Fin dIn → ℝ` with coordinate variance
`(2 dIn)⁻¹`: the expectation over `(S₀, T)` equals the integral against
`Cov.spectralMeasure hHerm`. -/
theorem expected_gfLosses_eq_spectralIntegral
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {dIn : ℕ} (hdIn : 0 < dIn)
    {Cov U : Matrix (Fin dIn) (Fin dIn) ℝ} {ν : Fin dIn → ℝ}
    (hU : Uᵀ * U = 1) (hdiag : Cov = U * Matrix.diagonal ν * Uᵀ)
    (hHerm : Cov.IsHermitian)
    {S₀ T : Ω → Fin dIn → ℝ}
    (hS_mem : ∀ j, MemLp (fun ω ↦ S₀ ω j) 2 volume)
    (hT_mem : ∀ j, MemLp (fun ω ↦ T ω j) 2 volume)
    (hS_mean : ∀ j, ∫ ω, S₀ ω j = 0)
    (hT_mean : ∀ j, ∫ ω, T ω j = 0)
    (hIndep : ∀ j k, ProbabilityTheory.IndepFun (fun ω ↦ S₀ ω j) (fun ω ↦ T ω k) volume)
    (hS_cov : ∀ j k, ∫ ω, S₀ ω j * S₀ ω k = if j = k then (2 * (dIn : ℝ))⁻¹ else 0)
    (hT_cov : ∀ j k, ∫ ω, T ω j * T ω k = if j = k then (2 * (dIn : ℝ))⁻¹ else 0)
    (η₀ t : ℝ) :
    (∫ ω, gfTrainLossVec Cov η₀ (S₀ ω - T ω) t =
        ∫ x, x * Real.exp (-4 * η₀ * x * t) ∂(@Matrix.spectralMeasure (Fin dIn) ℝ _ _ _
          (Fin.pos_iff_nonempty.mp hdIn) Cov hHerm)) ∧
      (∫ ω, gfGenLossVec Cov η₀ (S₀ ω - T ω) t =
        ∫ x, Real.exp (-4 * η₀ * x * t) ∂(@Matrix.spectralMeasure (Fin dIn) ℝ _ _ _
          (Fin.pos_iff_nonempty.mp hdIn) Cov hHerm)) := by
  have hexp_sq : ∀ i : Fin dIn,
      Integrable (fun ω ↦ (Uᵀ.mulVec (S₀ ω - T ω) i) ^ 2) ∧
        ∫ ω, (Uᵀ.mulVec (S₀ ω - T ω) i) ^ 2 = (dIn : ℝ)⁻¹ := by
    intro i
    have hcoeff : ∀ ω, (Uᵀ.mulVec (S₀ ω - T ω) i) ^ 2 =
        ∑ j : Fin dIn, ∑ k : Fin dIn, (U j i * U k i) *
          ((S₀ ω j - T ω j) * (S₀ ω k - T ω k)) := by
      intro ω
      have hm : Uᵀ.mulVec (S₀ ω - T ω) i = ∑ j : Fin dIn, U j i * (S₀ ω j - T ω j) := by
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [hm, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hint_jk : ∀ j k : Fin dIn, Integrable (fun ω ↦ (U j i * U k i) *
        ((S₀ ω j - T ω j) * (S₀ ω k - T ω k))) := fun j k ↦
      (((hS_mem j).sub (hT_mem j)).integrable_mul ((hS_mem k).sub (hT_mem k))).const_mul _
    have hint_i : Integrable (fun ω ↦ (Uᵀ.mulVec (S₀ ω - T ω) i) ^ 2) := by
      rw [funext hcoeff]
      exact MeasureTheory.integrable_finsetSum _ fun j _ ↦
        MeasureTheory.integrable_finsetSum _ fun k _ ↦ hint_jk j k
    refine ⟨hint_i, ?_⟩
    rw [funext hcoeff, MeasureTheory.integral_finsetSum _ fun j _ ↦
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ hint_jk j k]
    have hterm : ∀ j k : Fin dIn,
        ∫ ω, (U j i * U k i) * ((S₀ ω j - T ω j) * (S₀ ω k - T ω k)) =
          if j = k then U j i ^ 2 * (dIn : ℝ)⁻¹ else 0 := by
      intro j k
      have hSS : Integrable (fun ω ↦ S₀ ω j * S₀ ω k) :=
        (hS_mem j).integrable_mul (hS_mem k)
      have hST : Integrable (fun ω ↦ S₀ ω j * T ω k) :=
        (hS_mem j).integrable_mul (hT_mem k)
      have hTS : Integrable (fun ω ↦ T ω j * S₀ ω k) :=
        (hT_mem j).integrable_mul (hS_mem k)
      have hTT : Integrable (fun ω ↦ T ω j * T ω k) :=
        (hT_mem j).integrable_mul (hT_mem k)
      have h1 : Integrable (fun ω ↦ S₀ ω j * S₀ ω k - S₀ ω j * T ω k) := hSS.sub hST
      have h2 : Integrable (fun ω ↦ S₀ ω j * S₀ ω k - S₀ ω j * T ω k - T ω j * S₀ ω k) :=
        h1.sub hTS
      have hexp_prod : (fun ω ↦ (S₀ ω j - T ω j) * (S₀ ω k - T ω k)) =
          fun ω ↦ S₀ ω j * S₀ ω k - S₀ ω j * T ω k - T ω j * S₀ ω k + T ω j * T ω k := by
        ext ω
        ring
      have hST_zero : ∫ ω, S₀ ω j * T ω k = 0 := by
        rw [(hIndep j k).integral_fun_mul_eq_mul_integral
          ((hS_mem j).integrable one_le_two).aestronglyMeasurable
          ((hT_mem k).integrable one_le_two).aestronglyMeasurable, hS_mean j, zero_mul]
      have hTS_zero : ∫ ω, T ω j * S₀ ω k = 0 := by
        rw [(hIndep k j).symm.integral_fun_mul_eq_mul_integral
          ((hT_mem j).integrable one_le_two).aestronglyMeasurable
          ((hS_mem k).integrable one_le_two).aestronglyMeasurable, hT_mean j, zero_mul]
      rw [integral_const_mul, hexp_prod, integral_add h2 hTT, integral_sub h1 hTS,
        integral_sub hSS hST, hS_cov j k, hT_cov j k, hST_zero, hTS_zero]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, sub_zero]
        ring
      · simp [hjk]
    have hterm_eq : ∀ j : Fin dIn,
        (∫ ω, ∑ k : Fin dIn, (U j i * U k i) * ((S₀ ω j - T ω j) * (S₀ ω k - T ω k))) =
        ∑ k : Fin dIn, if j = k then U j i ^ 2 * (dIn : ℝ)⁻¹ else 0 := by
      intro j
      rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_jk j k]
      exact Finset.sum_congr rfl fun k _ ↦ hterm j k
    have hsum_j : (∑ j : Fin dIn,
        ∫ ω, ∑ k : Fin dIn, (U j i * U k i) * ((S₀ ω j - T ω j) * (S₀ ω k - T ω k))) =
        ∑ j : Fin dIn, ∑ k : Fin dIn, if j = k then U j i ^ 2 * (dIn : ℝ)⁻¹ else 0 :=
      Finset.sum_congr rfl fun j _ ↦ hterm_eq j
    rw [hsum_j]
    have hdiag_sum : (∑ j : Fin dIn, ∑ k : Fin dIn,
        if j = k then U j i ^ 2 * (dIn : ℝ)⁻¹ else 0) =
        (∑ j : Fin dIn, U j i ^ 2) * (dIn : ℝ)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [hkj.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hcol_norm : ∑ j : Fin dIn, U j i ^ 2 = 1 := by
      have h1 : (Uᵀ * U) i i = (1 : Matrix (Fin dIn) (Fin dIn) ℝ) i i :=
        congrFun (congrFun hU i) i
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h1
    rw [hdiag_sum, hcol_norm, one_mul]
  have htr_fn : (fun ω ↦ gfTrainLossVec Cov η₀ (S₀ ω - T ω) t) =
      fun ω ↦ ∑ i : Fin dIn, (Uᵀ.mulVec (S₀ ω - T ω) i) ^ 2 *
        (ν i * Real.exp (-4 * η₀ * ν i * t)) := by
    ext ω
    rw [(spectral_gfLosses hU hdiag η₀ (S₀ ω - T ω) t).1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hgen_fn : (fun ω ↦ gfGenLossVec Cov η₀ (S₀ ω - T ω) t) =
      fun ω ↦ ∑ i : Fin dIn, (Uᵀ.mulVec (S₀ ω - T ω) i) ^ 2 *
        Real.exp (-4 * η₀ * ν i * t) := by
    ext ω
    exact (spectral_gfLosses hU hdiag η₀ (S₀ ω - T ω) t).2
  refine ⟨?_, ?_⟩
  · rw [htr_fn, MeasureTheory.integral_finsetSum _ fun i _ ↦ (hexp_sq i).1.mul_const _]
    have hsum_eq : (∑ i : Fin dIn, ∫ ω, (Uᵀ.mulVec (S₀ ω - T ω) i) ^ 2 *
        (ν i * Real.exp (-4 * η₀ * ν i * t))) =
        (dIn : ℝ)⁻¹ * ∑ i : Fin dIn, ν i * Real.exp (-4 * η₀ * ν i * t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_mul_const, (hexp_sq i).2, mul_comm]
    rw [hsum_eq]
    exact avg_eigenvalues_eq_integral_spectralMeasure hdIn hU hdiag hHerm
      (fun x ↦ x * Real.exp (-4 * η₀ * x * t))
  · rw [hgen_fn, MeasureTheory.integral_finsetSum _ fun i _ ↦ (hexp_sq i).1.mul_const _]
    have hsum_eq : (∑ i : Fin dIn, ∫ ω, (Uᵀ.mulVec (S₀ ω - T ω) i) ^ 2 *
        Real.exp (-4 * η₀ * ν i * t)) =
        (dIn : ℝ)⁻¹ * ∑ i : Fin dIn, Real.exp (-4 * η₀ * ν i * t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_mul_const, (hexp_sq i).2, mul_comm]
    rw [hsum_eq]
    exact avg_eigenvalues_eq_integral_spectralMeasure hdIn hU hdiag hHerm
      (fun x ↦ Real.exp (-4 * η₀ * x * t))

/-- Specialization of `expected_gfLosses_eq_spectralIntegral` to independent i.i.d. Gaussian
initialization vectors `S₀, T ~ N(0, (2 dIn)⁻¹ I)`. -/
theorem expected_gfLosses_eq_spectralIntegral_gaussian
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {dIn : ℕ} (hdIn : 0 < dIn)
    {Cov U : Matrix (Fin dIn) (Fin dIn) ℝ} {ν : Fin dIn → ℝ}
    (hU : Uᵀ * U = 1) (hdiag : Cov = U * Matrix.diagonal ν * Uᵀ)
    (hHerm : Cov.IsHermitian)
    {S₀ T : Ω → Fin dIn → ℝ}
    (hS_law : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ S₀ ω j)
      (ProbabilityTheory.gaussianReal 0 ⟨(2 * (dIn : ℝ))⁻¹, by positivity⟩) volume)
    (hT_law : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ T ω j)
      (ProbabilityTheory.gaussianReal 0 ⟨(2 * (dIn : ℝ))⁻¹, by positivity⟩) volume)
    (hS_indep : ProbabilityTheory.iIndepFun (fun j ω ↦ S₀ ω j) volume)
    (hT_indep : ProbabilityTheory.iIndepFun (fun j ω ↦ T ω j) volume)
    (hST_indep : ProbabilityTheory.IndepFun S₀ T volume)
    (η₀ t : ℝ) :
    (∫ ω, gfTrainLossVec Cov η₀ (S₀ ω - T ω) t =
        ∫ x, x * Real.exp (-4 * η₀ * x * t) ∂(@Matrix.spectralMeasure (Fin dIn) ℝ _ _ _
          (Fin.pos_iff_nonempty.mp hdIn) Cov hHerm)) ∧
      (∫ ω, gfGenLossVec Cov η₀ (S₀ ω - T ω) t =
        ∫ x, Real.exp (-4 * η₀ * x * t) ∂(@Matrix.spectralMeasure (Fin dIn) ℝ _ _ _
          (Fin.pos_iff_nonempty.mp hdIn) Cov hHerm)) := by
  let v : ℝ≥0 := ⟨(2 * (dIn : ℝ))⁻¹, by positivity⟩
  have hS_law' : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ S₀ ω j)
      (ProbabilityTheory.gaussianReal 0 v) volume := hS_law
  have hT_law' : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ T ω j)
      (ProbabilityTheory.gaussianReal 0 v) volume := hT_law
  have hS_mem : ∀ j, MemLp (fun ω ↦ S₀ ω j) 2 volume := fun j ↦
    (hS_law' j).memLp (ProbabilityTheory.memLp_id_gaussianReal 2)
  have hT_mem : ∀ j, MemLp (fun ω ↦ T ω j) 2 volume := fun j ↦
    (hT_law' j).memLp (ProbabilityTheory.memLp_id_gaussianReal 2)
  have hS_mean : ∀ j, ∫ ω, S₀ ω j = 0 := fun j ↦ by
    rw [(hS_law' j).integral_eq]
    exact ProbabilityTheory.integral_id_gaussianReal
  have hT_mean : ∀ j, ∫ ω, T ω j = 0 := fun j ↦ by
    rw [(hT_law' j).integral_eq]
    exact ProbabilityTheory.integral_id_gaussianReal
  have hS_cov : ∀ j k, ∫ ω, S₀ ω j * S₀ ω k = if j = k then (2 * (dIn : ℝ))⁻¹ else 0 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      have hv := ProbabilityTheory.variance_eq_sub (hS_mem j)
      rw [(hS_law' j).variance_eq, hS_mean j] at hv
      have hvar : ProbabilityTheory.variance id (ProbabilityTheory.gaussianReal 0 v) =
          (v : ℝ) := ProbabilityTheory.variance_id_gaussianReal
      rw [hvar] at hv
      have hv' : (v : ℝ) = (2 * (dIn : ℝ))⁻¹ := rfl
      rw [hv'] at hv
      simpa [sq] using hv.symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk),
        (hS_indep.indepFun hjk).integral_fun_mul_eq_mul_integral
          ((hS_mem j).integrable one_le_two).aestronglyMeasurable
          ((hS_mem k).integrable one_le_two).aestronglyMeasurable,
        hS_mean j, zero_mul]
  have hT_cov : ∀ j k, ∫ ω, T ω j * T ω k = if j = k then (2 * (dIn : ℝ))⁻¹ else 0 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      have hv := ProbabilityTheory.variance_eq_sub (hT_mem j)
      rw [(hT_law' j).variance_eq, hT_mean j] at hv
      have hvar : ProbabilityTheory.variance id (ProbabilityTheory.gaussianReal 0 v) =
          (v : ℝ) := ProbabilityTheory.variance_id_gaussianReal
      rw [hvar] at hv
      have hv' : (v : ℝ) = (2 * (dIn : ℝ))⁻¹ := rfl
      rw [hv'] at hv
      simpa [sq] using hv.symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk),
        (hT_indep.indepFun hjk).integral_fun_mul_eq_mul_integral
          ((hT_mem j).integrable one_le_two).aestronglyMeasurable
          ((hT_mem k).integrable one_le_two).aestronglyMeasurable,
        hT_mean j, zero_mul]
  exact expected_gfLosses_eq_spectralIntegral hdIn hU hdiag hHerm
    hS_mem hT_mem hS_mean hT_mean
    (fun j k ↦ hST_indep.comp (measurable_pi_apply j) (measurable_pi_apply k))
    hS_cov hT_cov η₀ t

end FiniteSpectralAverages

section MarchenkoPasturConvergence

/-- An array `Z : Ω → Matrix (Fin p) (Fin n) ℝ` of independent standard normal entries
`N(0, 1)` satisfies `ProbabilityTheory.IsStandardizedFourthMomentMatrix Z P 3`. -/
theorem isStandardizedFourthMomentMatrix_of_iid_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} {Z : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hLaw : ∀ i j, ProbabilityTheory.HasLaw (fun ω ↦ Z ω i j)
      (ProbabilityTheory.gaussianReal 0 1) P)
    (hIndep : ProbabilityTheory.iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ Z ω ij.1 ij.2) P) :
    ProbabilityTheory.IsStandardizedFourthMomentMatrix Z P 3 := by
  rw [ProbabilityTheory.isStandardizedFourthMomentMatrix_iff]
  have hmem : ∀ (q : ℝ≥0) (i : Fin p) (j : Fin n),
      MemLp (fun ω ↦ Z ω i j) q P := fun q i j ↦
    (hLaw i j).memLp (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) q)
  have hmom : ∀ (m : ℕ) (i : Fin p) (j : Fin n),
      ∫ ω, (Z ω i j) ^ m ∂P = ∫ x, x ^ m ∂ProbabilityTheory.gaussianReal 0 1 := by
    intro m i j
    have hcomp := integral_map (f := fun x : ℝ ↦ x ^ m) (hLaw i j).aemeasurable
      (continuous_pow m).aestronglyMeasurable
    rw [(hLaw i j).map_eq] at hcomp
    exact hcomp.symm
  refine ⟨hIndep, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i j ↦ (hmem 1 i j).integrable le_rfl
  · intro i j
    rw [(hLaw i j).integral_eq, ProbabilityTheory.integral_id_gaussianReal]
  · intro i j
    rw [hmom 2 i j, TauCeti.Probability.integral_sq_gaussianReal]
    norm_num
  · intro i j
    have h4 : Integrable (fun ω ↦ ‖Z ω i j‖ ^ 4) P :=
      (hmem 4 i j).integrable_norm_pow (by norm_num)
    refine h4.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, show |Z ω i j| ^ 4 = (|Z ω i j| ^ 2) ^ 2 by ring, sq_abs]
    ring
  · intro i j
    rw [hmom 4 i j]
    have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h4
    exact h4.le

/-- Almost-sure weak convergence of the empirical spectral measure of `empiricalGram (X k ω)`
to `ProbabilityTheory.marchenkoPasturMeasure lam` for i.i.d. standard Gaussian samples
`X k ω : Fin (N k) → Fin (dIn k) → ℝ` under a Marchenko–Pastur schedule `dIn k / N k → lam`
with `∑ k, (N k)⁻² < ∞` (`Eq. \ref{eq:MPD}`). -/
theorem tendsto_ae_spectralMeasure_empiricalGram_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {dIn N : ℕ → ℕ} [∀ k, Nonempty (Fin (dIn k))] {lam : ℝ}
    (hS : ProbabilityTheory.IsMarchenkoPasturSchedule dIn N lam)
    (hsum : Summable (fun k : ℕ ↦ ((N k : ℝ) ^ 2)⁻¹))
    {X : ∀ k, Ω → Fin (N k) → Fin (dIn k) → ℝ}
    (hLaw : ∀ k i j, ProbabilityTheory.HasLaw (fun ω ↦ X k ω i j)
      (ProbabilityTheory.gaussianReal 0 1) P)
    (hIndep : ∀ k, ProbabilityTheory.iIndepFun
      (fun ij : Fin (dIn k) × Fin (N k) ↦ fun ω ↦ X k ω ij.2 ij.1) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (empiricalGram (X k ω)).spectralMeasure
        (empiricalGram_posSemidef (X k ω)).isHermitian)
      atTop
      (𝓝 ⟨ProbabilityTheory.marchenkoPasturMeasure lam,
        ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hS.aspectRatio_pos.le⟩) := by
  let Z : ∀ k, Ω → Matrix (Fin (dIn k)) (Fin (N k)) ℝ :=
    fun k ω ↦ Matrix.of fun j i ↦ X k ω i j
  have hZ : ∀ k, ProbabilityTheory.IsStandardizedFourthMomentMatrix (Z k) P 3 :=
    fun k ↦ isStandardizedFourthMomentMatrix_of_iid_gaussianReal
      (fun j i ↦ hLaw k i j) (hIndep k)
  let A : ∀ k, Matrix (Fin (dIn k)) (Fin (dIn k)) ℝ := fun _ ↦ 1
  have hpsd : ∀ k, (A k).PosSemidef := fun _ ↦ Matrix.PosSemidef.one
  have hAnorm : open scoped Matrix.Norms.L2Operator in ∀ᶠ k in atTop, ‖A k‖ ≤ (1 : ℝ) := by
    open scoped Matrix.Norms.L2Operator in
    exact Eventually.of_forall fun k ↦ by
      simp [A]
  let diracOneProb : ProbabilityMeasure ℝ :=
    ⟨Measure.dirac 1,
      (ProbabilityTheory.isCompactNonnegProbMeasure_dirac zero_le_one).isProbabilityMeasure⟩
  have hspec : Tendsto (fun k ↦ (A k).spectralMeasure (hpsd k).isHermitian)
      atTop (𝓝 diracOneProb) := by
    have hconst : ∀ k, (A k).spectralMeasure (hpsd k).isHermitian = diracOneProb := by
      intro k
      have hU : (1 : Matrix (Fin (dIn k)) (Fin (dIn k)) ℝ)ᵀ * 1 = 1 := by simp
      have hdiag : A k = (1 : Matrix (Fin (dIn k)) (Fin (dIn k)) ℝ) *
          Matrix.diagonal (fun _ ↦ (1 : ℝ)) * 1ᵀ := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [A]
        · simp [A, hij]
      refine Subtype.ext (Measure.ext fun s hs ↦ ?_)
      have hind := avg_eigenvalues_eq_integral_spectralMeasure (hS.featureDim_pos k)
        hU hdiag (hpsd k).isHermitian (s.indicator 1)
      have hint_eq : (∫ x, s.indicator 1 x ∂((A k).spectralMeasure
          (hpsd k).isHermitian : Measure ℝ)) =
          ((A k).spectralMeasure (hpsd k).isHermitian : Measure ℝ).real s :=
        integral_indicator_one hs
      have hreal : ((A k).spectralMeasure (hpsd k).isHermitian : Measure ℝ).real s =
          (diracOneProb : Measure ℝ).real s := by
        rw [← hint_eq, ← hind]
        have hd_pos : (0 : ℝ) < (dIn k : ℝ) := Nat.cast_pos.mpr (hS.featureDim_pos k)
        by_cases h1 : (1 : ℝ) ∈ s <;>
          simp [diracOneProb, Measure.real, Measure.dirac_apply' _ hs, hd_pos.ne', h1]
      have hne1 : ((A k).spectralMeasure (hpsd k).isHermitian : Measure ℝ) s ≠ ⊤ :=
        measure_ne_top _ s
      have hne2 : (diracOneProb : Measure ℝ) s ≠ ⊤ := measure_ne_top _ s
      rwa [Measure.real, Measure.real, ENNReal.toReal_eq_toReal_iff' hne1 hne2] at hreal
    simp_rw [hconst]
    exact tendsto_const_nhds
  open ProbabilityTheory in
  have hae :=
    @anisotropic_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur_of_posSemidef
      Ω _ P _ dIn N _ lam 3 hS hsum (by norm_num) A (Measure.dirac 1)
      (ProbabilityTheory.isCompactNonnegProbMeasure_dirac zero_le_one)
      1 zero_le_one hAnorm hpsd hspec Z hZ
  have hgmp : ProbabilityTheory.generalizedMarchenkoPasturMeasure lam (Measure.dirac 1) =
      ProbabilityTheory.marchenkoPasturMeasure lam := by
    rw [ProbabilityTheory.generalizedMarchenkoPasturMeasure_dirac hS.aspectRatio_pos zero_le_one]
    simp
  have hgmp_pm :
      (⟨ProbabilityTheory.generalizedMarchenkoPasturMeasure lam (Measure.dirac 1),
        (ProbabilityTheory.isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
          hS.aspectRatio_pos
          (ProbabilityTheory.isCompactNonnegProbMeasure_dirac zero_le_one)).isProbabilityMeasure⟩ :
        ProbabilityMeasure ℝ) =
      ⟨ProbabilityTheory.marchenkoPasturMeasure lam,
        ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hS.aspectRatio_pos.le⟩ :=
    Subtype.ext hgmp
  filter_upwards [hae] with ω hω
  have hgram : ∀ k, (empiricalGram (X k ω)).spectralMeasure
      (empiricalGram_posSemidef (X k ω)).isHermitian =
      (Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)) := by
    intro k
    have heq : empiricalGram (X k ω) = Matrix.anisotropicSampleCovariance (A k) (Z k ω) := by
      rw [empiricalGram_eq_sampleCovariance, Matrix.anisotropicSampleCovariance_def]
      simp [A, Z]
    congr 1
  simp_rw [hgram]
  rwa [hgmp_pm] at hω

private noncomputable def clampedBoundedFun (g : ℝ → ℝ) (hg_cont : Continuous g)
    (C : ℝ) (hC : ∀ x : ℝ, 0 ≤ x → |g x| ≤ C) : ℝ →ᵇ ℝ where
  toFun x := g (max x 0)
  continuous_toFun := hg_cont.comp (continuous_id.max continuous_const)
  map_bounded' := by
    refine ⟨2 * C, fun x y ↦ ?_⟩
    rw [Real.dist_eq]
    have hx := hC (max x 0) (le_max_right x 0)
    have hy := hC (max y 0) (le_max_right y 0)
    calc |g (max x 0) - g (max y 0)|
        ≤ |g (max x 0)| + |g (max y 0)| := abs_sub _ _
      _ ≤ C + C := add_le_add hx hy
      _ = 2 * C := by ring

private lemma tendsto_integral_of_tendsto_spectralMeasure_psd
    {dIn : ℕ → ℕ} [∀ k, Nonempty (Fin (dIn k))]
    {M : ∀ k, Matrix (Fin (dIn k)) (Fin (dIn k)) ℝ}
    (hM : ∀ k, (M k).PosSemidef)
    {μ : ProbabilityMeasure ℝ}
    (hμ_nonneg : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x)
    (htend : Tendsto (fun k ↦ (M k).spectralMeasure (hM k).isHermitian) atTop (𝓝 μ))
    {g : ℝ → ℝ} (hg_cont : Continuous g)
    (C : ℝ) (hC : ∀ x : ℝ, 0 ≤ x → |g x| ≤ C) :
    Tendsto (fun k ↦ ∫ x, g x ∂((M k).spectralMeasure (hM k).isHermitian : Measure ℝ))
      atTop (𝓝 (∫ x, g x ∂(μ : Measure ℝ))) := by
  let f := clampedBoundedFun g hg_cont C hC
  have hf_tend : Tendsto
      (fun k ↦ ∫ x, f x ∂((M k).spectralMeasure (hM k).isHermitian : Measure ℝ))
      atTop (𝓝 (∫ x, f x ∂(μ : Measure ℝ))) :=
    (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).mp htend f
  have hk_eq : ∀ k,
      (∫ x, g x ∂((M k).spectralMeasure (hM k).isHermitian : Measure ℝ)) =
        ∫ x, f x ∂((M k).spectralMeasure (hM k).isHermitian : Measure ℝ) := by
    intro k
    refine integral_congr_ae ?_
    filter_upwards [(hM k).ae_mem_Ici_spectralMeasure] with x hx
    simp [f, clampedBoundedFun, max_eq_left hx]
  have hμ_eq : (∫ x, g x ∂(μ : Measure ℝ)) = ∫ x, f x ∂(μ : Measure ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [hμ_nonneg] with x hx
    simp [f, clampedBoundedFun, max_eq_left hx]
  simp_rw [hk_eq, hμ_eq]
  exact hf_tend

private lemma mul_exp_neg_le_inv {a u : ℝ} (ha : 0 < a) :
    u * Real.exp (-a * u) ≤ a⁻¹ := by
  have h1 : a * u ≤ Real.exp (a * u) := by
    linarith [Real.add_one_le_exp (a * u)]
  have h2 : (a * u) * Real.exp (-a * u) ≤ 1 := by
    calc (a * u) * Real.exp (-a * u)
        ≤ Real.exp (a * u) * Real.exp (-a * u) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = Real.exp (a * u + -a * u) := (Real.exp_add _ _).symm
      _ = 1 := by simp
  calc u * Real.exp (-a * u)
      = a⁻¹ * ((a * u) * Real.exp (-a * u)) := by field_simp [ha.ne']
    _ ≤ a⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ha.le)
    _ = a⁻¹ := mul_one _

private lemma tendsto_ae_spectralIntegral_id_marchenkoPastur
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {dIn N : ℕ → ℕ} [∀ k, Nonempty (Fin (dIn k))] {lam : ℝ}
    (hS : ProbabilityTheory.IsMarchenkoPasturSchedule dIn N lam)
    (hsum : Summable (fun k : ℕ ↦ ((N k : ℝ) ^ 2)⁻¹))
    {X : ∀ k, Ω → Fin (N k) → Fin (dIn k) → ℝ}
    (hLaw : ∀ k i j, ProbabilityTheory.HasLaw (fun ω ↦ X k ω i j)
      (ProbabilityTheory.gaussianReal 0 1) P)
    (hIndep : ∀ k, ProbabilityTheory.iIndepFun
      (fun ij : Fin (dIn k) × Fin (N k) ↦ fun ω ↦ X k ω ij.2 ij.1) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ ∫ ν, ν ∂((empiricalGram (X k ω)).spectralMeasure
        (empiricalGram_posSemidef (X k ω)).isHermitian : Measure ℝ))
      atTop (𝓝 (∫ ν, ν ∂ProbabilityTheory.marchenkoPasturMeasure lam)) := by
  have hint_g2 : Integrable (fun x : ℝ ↦ x ^ 2) (ProbabilityTheory.gaussianReal 0 1) := by
    simpa using (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow
      (by norm_num)
  have hint_g4 : Integrable (fun x : ℝ ↦ x ^ 4) (ProbabilityTheory.gaussianReal 0 1) := by
    have h4 := (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow
      (by norm_num)
    refine h4.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [id_eq]
    rw [Real.norm_eq_abs, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]
    ring
  let Y : ∀ k, Fin (dIn k) × Fin (N k) → Ω → ℝ :=
    fun k p ω ↦ (X k ω p.2 p.1) ^ 2 - 1
  let S : ℕ → Ω → ℝ :=
    fun k ω ↦ ((dIn k : ℝ) * (N k : ℝ))⁻¹ * ∑ p : Fin (dIn k) × Fin (N k), Y k p ω
  have hS_sq : ∀ k, Integrable (fun ω ↦ (S k ω) ^ 2) P ∧
      ∫ ω, (S k ω) ^ 2 ∂P = 2 / ((dIn k : ℝ) * (N k : ℝ)) := by
    intro k
    have hX2 : ∀ p : Fin (dIn k) × Fin (N k), Integrable (fun ω ↦ (X k ω p.2 p.1) ^ 2) P := by
      intro p
      have hlaw := hLaw k p.2 p.1
      have hcomp : Integrable ((fun x : ℝ ↦ x ^ 2) ∘ fun ω ↦ X k ω p.2 p.1) P :=
        (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
          hlaw.aemeasurable).mp (hlaw.map_eq.symm ▸ hint_g2)
      simpa [Function.comp_def] using hcomp
    have hX4 : ∀ p : Fin (dIn k) × Fin (N k), Integrable (fun ω ↦ (X k ω p.2 p.1) ^ 4) P := by
      intro p
      have hlaw := hLaw k p.2 p.1
      have hcomp : Integrable ((fun x : ℝ ↦ x ^ 4) ∘ fun ω ↦ X k ω p.2 p.1) P :=
        (integrable_map_measure (continuous_pow 4).aestronglyMeasurable
          hlaw.aemeasurable).mp (hlaw.map_eq.symm ▸ hint_g4)
      simpa [Function.comp_def] using hcomp
    have hY_mem : ∀ p : Fin (dIn k) × Fin (N k), MemLp (Y k p) 2 P := by
      intro p
      have hm := (hLaw k p.2 p.1).aemeasurable
      have hc : Measurable (fun x : ℝ ↦ x ^ 2 - 1) :=
        (measurable_id.pow_const 2).sub measurable_const
      have hmeas : AEStronglyMeasurable (Y k p) P :=
        (hc.comp_aemeasurable hm).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq hmeas]
      have hsq : (fun ω ↦ (Y k p ω) ^ 2) =
          fun ω ↦ (X k ω p.2 p.1) ^ 4 - 2 * (X k ω p.2 p.1) ^ 2 + 1 := by
        ext ω
        dsimp only [Y]
        ring
      rw [hsq]
      exact ((hX4 p).sub ((hX2 p).const_mul 2)).add (integrable_const 1)
    have hY_mean : ∀ p : Fin (dIn k) × Fin (N k), ∫ ω, Y k p ω ∂P = 0 := by
      intro p
      dsimp only [Y]
      rw [integral_sub (hX2 p) (integrable_const 1)]
      have hm2 : ∫ ω, (X k ω p.2 p.1) ^ 2 ∂P = 1 := by
        have hcomp := integral_map (f := fun x : ℝ ↦ x ^ 2) (hLaw k p.2 p.1).aemeasurable
          (continuous_pow 2).aestronglyMeasurable
        rw [(hLaw k p.2 p.1).map_eq, TauCeti.Probability.integral_sq_gaussianReal] at hcomp
        simpa using hcomp.symm
      simp [hm2]
    have hY_var : ∀ p : Fin (dIn k) × Fin (N k), ∫ ω, (Y k p ω) ^ 2 ∂P = 2 := by
      intro p
      have hsq : (fun ω ↦ (Y k p ω) ^ 2) =
          fun ω ↦ (X k ω p.2 p.1) ^ 4 - 2 * (X k ω p.2 p.1) ^ 2 + 1 := by
        ext ω
        dsimp only [Y]
        ring
      have hm2 : ∫ ω, (X k ω p.2 p.1) ^ 2 ∂P = 1 := by
        have hcomp := integral_map (f := fun x : ℝ ↦ x ^ 2) (hLaw k p.2 p.1).aemeasurable
          (continuous_pow 2).aestronglyMeasurable
        rw [(hLaw k p.2 p.1).map_eq, TauCeti.Probability.integral_sq_gaussianReal] at hcomp
        simpa using hcomp.symm
      have hm4 : ∫ ω, (X k ω p.2 p.1) ^ 4 ∂P = 3 := by
        have hcomp := integral_map (f := fun x : ℝ ↦ x ^ 4) (hLaw k p.2 p.1).aemeasurable
          (continuous_pow 4).aestronglyMeasurable
        rw [(hLaw k p.2 p.1).map_eq] at hcomp
        have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
        simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h4
        simpa [h4] using hcomp.symm
      have hsub1 : Integrable (fun ω ↦ (X k ω p.2 p.1) ^ 4 - 2 * (X k ω p.2 p.1) ^ 2) P :=
        (hX4 p).sub ((hX2 p).const_mul 2)
      rw [hsq, integral_add hsub1 (integrable_const 1),
        integral_sub (hX4 p) ((hX2 p).const_mul 2), integral_const_mul, hm4, hm2]
      simp
      norm_num
    have hY_cross : ∀ p q : Fin (dIn k) × Fin (N k), p ≠ q → ∫ ω, Y k p ω * Y k q ω ∂P = 0 := by
      intro p q hpq
      have h0 : ProbabilityTheory.IndepFun (fun ω ↦ X k ω p.2 p.1) (fun ω ↦ X k ω q.2 q.1) P :=
        (hIndep k).indepFun hpq
      have hf : Measurable (fun x : ℝ ↦ x ^ 2 - 1) :=
        (measurable_id.pow_const 2).sub measurable_const
      have hind : ProbabilityTheory.IndepFun (Y k p) (Y k q) P :=
        h0.comp hf hf
      rw [hind.integral_fun_mul_eq_mul_integral
        ((hY_mem p).integrable one_le_two).aestronglyMeasurable
        ((hY_mem q).integrable one_le_two).aestronglyMeasurable, hY_mean p, zero_mul]
    have hsum_sq : (fun ω ↦ (S k ω) ^ 2) =
        fun ω ↦ ((dIn k : ℝ) * (N k : ℝ))⁻¹ ^ 2 *
          ∑ p : Fin (dIn k) × Fin (N k), ∑ q : Fin (dIn k) × Fin (N k), Y k p ω * Y k q ω := by
      ext ω
      dsimp only [S]
      rw [mul_pow]
      congr 1
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
    have hint_pq : ∀ p q : Fin (dIn k) × Fin (N k), Integrable (fun ω ↦ Y k p ω * Y k q ω) P :=
      fun p q ↦ (hY_mem p).integrable_mul (hY_mem q)
    refine ⟨?_, ?_⟩
    · rw [hsum_sq]
      exact (MeasureTheory.integrable_finsetSum _ fun p _ ↦
        MeasureTheory.integrable_finsetSum _ fun q _ ↦ hint_pq p q).const_mul _
    · rw [hsum_sq, integral_const_mul,
        MeasureTheory.integral_finsetSum _ fun p _ ↦
          MeasureTheory.integrable_finsetSum _ fun q _ ↦ hint_pq p q]
      have hrow : ∀ p : Fin (dIn k) × Fin (N k),
          (∫ ω, ∑ q : Fin (dIn k) × Fin (N k), Y k p ω * Y k q ω ∂P) = 2 := by
        intro p
        rw [MeasureTheory.integral_finsetSum _ fun q _ ↦ hint_pq p q, Finset.sum_eq_single p]
        · simpa [sq] using hY_var p
        · intro q _ hqp
          exact hY_cross p q hqp.symm
        · intro hp
          exact absurd (Finset.mem_univ p) hp
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      have hd_pos : (0 : ℝ) < (dIn k : ℝ) := Nat.cast_pos.mpr (hS.featureDim_pos k)
      have hn_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
      push_cast
      field_simp [hd_pos.ne', hn_pos.ne']
  have hae_S : ∀ᵐ ω ∂P, Tendsto (fun k ↦ S k ω) atTop (𝓝 0) := by
    have hbc : ∀ r : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k in atTop, |S k ω| < (r + 1 : ℝ)⁻¹ := by
      intro r
      let ε : ℝ := (r + 1 : ℝ)⁻¹
      have hε : 0 < ε := by positivity
      have hev_ratio : ∀ᶠ k in atTop, lam / 2 ≤ (dIn k : ℝ) / (N k : ℝ) :=
        hS.tendsto_aspectRatio.eventually (Ici_mem_nhds (half_lt_self hS.aspectRatio_pos))
      have hsum_real : Summable (fun k ↦ P.real {ω | ε ≤ |S k ω|}) := by
        refine Summable.of_norm_bounded_eventually
          (g := fun k ↦ (4 / (lam * ε ^ 2)) * ((N k : ℝ) ^ 2)⁻¹)
          (hsum.mul_left _) ?_
        rw [Nat.cofinite_eq_atTop]
        filter_upwards [hev_ratio] with k hk
        rw [Real.norm_of_nonneg measureReal_nonneg]
        have hmarkov := mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun ω ↦ sq_nonneg (S k ω)) (hS_sq k).1 (ε ^ 2)
        rw [(hS_sq k).2] at hmarkov
        have hsub : {ω | ε ≤ |S k ω|} ⊆ {ω | ε ^ 2 ≤ (S k ω) ^ 2} := by
          intro ω hω
          simpa [sq_abs] using pow_le_pow_left₀ hε.le hω 2
        have hmeas_le : P.real {ω | ε ≤ |S k ω|} ≤ P.real {ω | ε ^ 2 ≤ (S k ω) ^ 2} :=
          measureReal_mono hsub
        have hn_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
        have hd_pos : (0 : ℝ) < (dIn k : ℝ) := Nat.cast_pos.mpr (hS.featureDim_pos k)
        have hprod_ge : (lam / 2) * (N k : ℝ) ^ 2 ≤ (dIn k : ℝ) * (N k : ℝ) := by
          have h1 : (lam / 2) * (N k : ℝ) ≤ (dIn k : ℝ) := (le_div_iff₀ hn_pos).mp hk
          nlinarith
        have hlam_pos : 0 < lam := hS.aspectRatio_pos
        calc P.real {ω | ε ≤ |S k ω|}
            ≤ P.real {ω | ε ^ 2 ≤ (S k ω) ^ 2} := hmeas_le
          _ ≤ (2 / ((dIn k : ℝ) * (N k : ℝ))) / ε ^ 2 :=
              (le_div_iff₀' (sq_pos_of_pos hε)).mpr hmarkov
          _ ≤ (2 / ((lam / 2) * (N k : ℝ) ^ 2)) / ε ^ 2 := by
              gcongr
          _ = (4 / (lam * ε ^ 2)) * ((N k : ℝ) ^ 2)⁻¹ := by
              field_simp [hlam_pos.ne', hε.ne', hn_pos.ne']
              ring
      have htsum : (∑' k, P {ω | ε ≤ |S k ω|}) ≠ ∞ := by
        have heq : (fun k ↦ P {ω | ε ≤ |S k ω|}) =
            fun k ↦ ENNReal.ofReal (P.real {ω | ε ≤ |S k ω|}) :=
          funext fun k ↦ (ofReal_measureReal (s := {ω | ε ≤ |S k ω|})).symm
        rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
        exact ENNReal.ofReal_ne_top
      filter_upwards [ae_eventually_notMem htsum] with _ hω using
        hω.mono fun _ hk ↦ lt_of_not_ge hk
    filter_upwards [ae_all_iff.2 hbc] with ω hω
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr⟩ := exists_nat_gt ε⁻¹
    have hr_lt : (r + 1 : ℝ)⁻¹ < ε := by
      have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      rw [inv_lt_comm₀ hr_pos hε]
      linarith
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hω r)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)]
    exact (hK k hk).trans hr_lt
  rw [ProbabilityTheory.integral_id_marchenkoPasturMeasure hS.aspectRatio_pos.le]
  filter_upwards [hae_S] with ω hω
  have hid_k : ∀ k,
      (∫ ν, ν ∂((empiricalGram (X k ω)).spectralMeasure
        (empiricalGram_posSemidef (X k ω)).isHermitian : Measure ℝ)) = S k ω + 1 := by
    intro k
    have hpow : (∫ ν, ν ∂((empiricalGram (X k ω)).spectralMeasure
        (empiricalGram_posSemidef (X k ω)).isHermitian : Measure ℝ)) =
        (dIn k : ℝ)⁻¹ * (empiricalGram (X k ω)).trace := by
      simpa using Matrix.integral_pow_spectralMeasure
        (empiricalGram (X k ω)) (empiricalGram_posSemidef (X k ω)).isHermitian 1
    rw [hpow]
    have htr : (empiricalGram (X k ω)).trace =
        (N k : ℝ)⁻¹ * ∑ p : Fin (dIn k) × Fin (N k), (X k ω p.2 p.1) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, empiricalGram_apply, Fintype.sum_prod_type, sq]
      rw [Finset.mul_sum]
    rw [htr]
    dsimp only [S, Y]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hd_pos : (0 : ℝ) < (dIn k : ℝ) := Nat.cast_pos.mpr (hS.featureDim_pos k)
    have hn_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
    simp only [Fintype.card_fin]
    push_cast
    field_simp [hd_pos.ne', hn_pos.ne']
    ring
  simp_rw [hid_k]
  simpa using hω.add_const (1 : ℝ)

/-- Almost-sure Marchenko–Pastur convergence of the empirical spectral gradient-flow loss
integrals (`Eq. \ref{eq:train_loss_anal}`): for `0 ≤ η₀`, `0 ≤ t`, and i.i.d. standard
Gaussian samples `X k ω` under a Marchenko–Pastur schedule `dIn k / N k → lam` with
`∑ k, (N k)⁻² < ∞`, almost surely in `ω`:
- `∫ ν, ν * exp(-4 η₀ ν t) ∂L_{Σ_tr(X k ω)} → mpTrainLoss η₀ lam t`, and
- `∫ ν, exp(-4 η₀ ν t) ∂L_{Σ_tr(X k ω)} → mpGenLoss η₀ lam t`. -/
theorem tendsto_ae_spectralIntegral_gfLosses_marchenkoPastur
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {dIn N : ℕ → ℕ} [∀ k, Nonempty (Fin (dIn k))] {lam : ℝ}
    (hS : ProbabilityTheory.IsMarchenkoPasturSchedule dIn N lam)
    (hsum : Summable (fun k : ℕ ↦ ((N k : ℝ) ^ 2)⁻¹))
    {X : ∀ k, Ω → Fin (N k) → Fin (dIn k) → ℝ}
    (hLaw : ∀ k i j, ProbabilityTheory.HasLaw (fun ω ↦ X k ω i j)
      (ProbabilityTheory.gaussianReal 0 1) P)
    (hIndep : ∀ k, ProbabilityTheory.iIndepFun
      (fun ij : Fin (dIn k) × Fin (N k) ↦ fun ω ↦ X k ω ij.2 ij.1) P)
    {η₀ t : ℝ} (hη : 0 ≤ η₀) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ ∫ ν, ν * Real.exp (-4 * η₀ * ν * t)
        ∂((empiricalGram (X k ω)).spectralMeasure
          (empiricalGram_posSemidef (X k ω)).isHermitian : Measure ℝ))
        atTop (𝓝 (mpTrainLoss η₀ lam t)) ∧
      Tendsto (fun k ↦ ∫ ν, Real.exp (-4 * η₀ * ν * t)
        ∂((empiricalGram (X k ω)).spectralMeasure
          (empiricalGram_posSemidef (X k ω)).isHermitian : Measure ℝ))
        atTop (𝓝 (mpGenLoss η₀ lam t)) := by
  have hae := tendsto_ae_spectralMeasure_empiricalGram_gaussian hS hsum hLaw hIndep
  have hae_id := tendsto_ae_spectralIntegral_id_marchenkoPastur hS hsum hLaw hIndep
  let μ_mp : ProbabilityMeasure ℝ := ⟨ProbabilityTheory.marchenkoPasturMeasure lam,
    ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hS.aspectRatio_pos.le⟩
  have hmp_nn : ∀ᵐ ν ∂(μ_mp : Measure ℝ), 0 ≤ ν :=
    (ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure lam).mono fun _ hν ↦ hν.1
  filter_upwards [hae, hae_id] with ω hω hω_id
  refine ⟨?_, ?_⟩
  · rw [mpTrainLoss_def]
    by_cases h0 : η₀ * t = 0
    · have hfn : (fun ν : ℝ ↦ ν * Real.exp (-4 * η₀ * ν * t)) = fun ν : ℝ ↦ ν := by
        ext ν
        have hexp : -4 * η₀ * ν * t = 0 := by linear_combination -4 * ν * h0
        rw [hexp, Real.exp_zero, mul_one]
      simp_rw [hfn]
      exact hω_id
    · have hη_pos : 0 < η₀ := lt_of_le_of_ne hη fun h ↦ h0 (by simp [← h])
      have ht_pos : 0 < t := lt_of_le_of_ne ht fun h ↦ h0 (by simp [← h])
      have ha_pos : 0 < 4 * η₀ * t := by positivity
      have hcont : Continuous (fun ν : ℝ ↦ ν * Real.exp (-4 * η₀ * ν * t)) := by fun_prop
      have hlim := tendsto_integral_of_tendsto_spectralMeasure_psd
        (fun k ↦ empiricalGram_posSemidef (X k ω)) hmp_nn hω hcont
        (4 * η₀ * t)⁻¹ fun ν hν ↦ by
          rw [abs_of_nonneg (mul_nonneg hν (Real.exp_nonneg _)),
            show -4 * η₀ * ν * t = -(4 * η₀ * t) * ν by ring]
          exact mul_exp_neg_le_inv ha_pos
      exact hlim
  · rw [mpGenLoss_def]
    have hcont : Continuous (fun ν : ℝ ↦ Real.exp (-4 * η₀ * ν * t)) := by fun_prop
    have hlim := tendsto_integral_of_tendsto_spectralMeasure_psd
      (fun k ↦ empiricalGram_posSemidef (X k ω)) hmp_nn hω hcont 1 fun ν hν ↦ by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        have h1 : 0 ≤ 4 * η₀ * ν * t := by positivity
        linarith
    exact hlim

/-- Almost-sure Marchenko–Pastur convergence of the empirical spectral weight-decay loss
integrals (`Eq. \ref{eq:WD_losses}`): for `0 ≤ η₀`, `0 < gamma`, `0 ≤ t`, and i.i.d. standard
Gaussian samples `X k ω` under a Marchenko–Pastur schedule `dIn k / N k → lam` with
`∑ k, (N k)⁻² < ∞`, almost surely in `ω`, both the training and generalization empirical
spectral integrals converge to the corresponding `marchenkoPasturMeasure lam` integrals. -/
theorem tendsto_ae_spectralIntegral_wdKernel_marchenkoPastur
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {dIn N : ℕ → ℕ} [∀ k, Nonempty (Fin (dIn k))] {lam : ℝ}
    (hS : ProbabilityTheory.IsMarchenkoPasturSchedule dIn N lam)
    (hsum : Summable (fun k : ℕ ↦ ((N k : ℝ) ^ 2)⁻¹))
    {X : ∀ k, Ω → Fin (N k) → Fin (dIn k) → ℝ}
    (hLaw : ∀ k i j, ProbabilityTheory.HasLaw (fun ω ↦ X k ω i j)
      (ProbabilityTheory.gaussianReal 0 1) P)
    (hIndep : ∀ k, ProbabilityTheory.iIndepFun
      (fun ij : Fin (dIn k) × Fin (N k) ↦ fun ω ↦ X k ω ij.2 ij.1) P)
    {η₀ gamma t : ℝ} (hη : 0 ≤ η₀) (hgamma : 0 < gamma) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ ∫ ν,
        (1 / 2) * (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
          ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
            (ν + gamma / 2)) ^ 2) * ν
        ∂((empiricalGram (X k ω)).spectralMeasure
          (empiricalGram_posSemidef (X k ω)).isHermitian : Measure ℝ))
        atTop
        (𝓝 (∫ ν,
          (1 / 2) * (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
            ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
              (ν + gamma / 2)) ^ 2) * ν
          ∂ProbabilityTheory.marchenkoPasturMeasure lam)) ∧
      Tendsto (fun k ↦ ∫ ν,
        (1 / 2) * (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
          ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
            (ν + gamma / 2)) ^ 2)
        ∂((empiricalGram (X k ω)).spectralMeasure
          (empiricalGram_posSemidef (X k ω)).isHermitian : Measure ℝ))
        atTop
        (𝓝 (∫ ν,
          (1 / 2) * (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
            ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
              (ν + gamma / 2)) ^ 2)
          ∂ProbabilityTheory.marchenkoPasturMeasure lam)) := by
  have hae := tendsto_ae_spectralMeasure_empiricalGram_gaussian hS hsum hLaw hIndep
  have hae_id := tendsto_ae_spectralIntegral_id_marchenkoPastur hS hsum hLaw hIndep
  let μ_mp : ProbabilityMeasure ℝ := ⟨ProbabilityTheory.marchenkoPasturMeasure lam,
    ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hS.aspectRatio_pos.le⟩
  have hmp_nn : ∀ᵐ ν ∂(μ_mp : Measure ℝ), 0 ≤ ν :=
    (ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure lam).mono fun _ hν ↦ hν.1
  let wGen : ℝ → ℝ := fun ν ↦
    (1 / 2) * (Real.exp (-4 * η₀ * (max ν 0 + gamma / 2) * t) +
      ((Real.exp (-2 * η₀ * (max ν 0 + gamma / 2) * t) * max ν 0 + gamma / 2) /
        (max ν 0 + gamma / 2)) ^ 2)
  have hwGen_cont : Continuous wGen := by
    refine continuous_const.mul ((Real.continuous_exp.comp (by fun_prop)).add ?_)
    refine (Continuous.div ?_ (by fun_prop) fun ν ↦ by linarith [le_max_right ν 0]).pow 2
    exact ((Real.continuous_exp.comp (by fun_prop)).mul (by fun_prop)).add continuous_const
  have hwGen_eq : ∀ ν : ℝ, 0 ≤ ν →
      (1 / 2) * (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
        ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
          (ν + gamma / 2)) ^ 2) = wGen ν := by
    intro ν hν
    simp [wGen, max_eq_left hν]
  have hwGen_bound : ∀ ν : ℝ, 0 ≤ ν → |wGen ν| ≤ 1 := by
    intro ν hν
    rw [← hwGen_eq ν hν]
    have hden : 0 < ν + gamma / 2 := by linarith
    have he4 : Real.exp (-4 * η₀ * (ν + gamma / 2) * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ 4 * η₀ * (ν + gamma / 2) * t := by positivity
      linarith
    have he2 : Real.exp (-2 * η₀ * (ν + gamma / 2) * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ 2 * η₀ * (ν + gamma / 2) * t := by positivity
      linarith
    have hq_nn : 0 ≤ (Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
        (ν + gamma / 2) := by positivity
    have hq_le : (Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
        (ν + gamma / 2) ≤ 1 := by
      rw [div_le_one hden]
      nlinarith
    have hsq_le : ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
        (ν + gamma / 2)) ^ 2 ≤ 1 := pow_le_one₀ hq_nn hq_le
    rw [abs_of_nonneg (by positivity)]
    linarith
  filter_upwards [hae, hae_id] with ω hω hω_id
  refine ⟨?_, ?_⟩
  · by_cases h0 : η₀ * t = 0
    · have hcongr_k : ∀ k,
          (∫ ν, (1 / 2) * (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
            ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
              (ν + gamma / 2)) ^ 2) * ν
            ∂((empiricalGram (X k ω)).spectralMeasure
              (empiricalGram_posSemidef (X k ω)).isHermitian : Measure ℝ)) =
            ∫ ν, ν ∂((empiricalGram (X k ω)).spectralMeasure
              (empiricalGram_posSemidef (X k ω)).isHermitian : Measure ℝ) := by
        intro k
        refine integral_congr_ae ?_
        filter_upwards [(empiricalGram_posSemidef (X k ω)).ae_mem_Ici_spectralMeasure] with ν hν
        have hden : ν + gamma / 2 ≠ 0 := by linarith [hν.out]
        have he4 : -4 * η₀ * (ν + gamma / 2) * t = 0 := by
          linear_combination -4 * (ν + gamma / 2) * h0
        have he2 : -2 * η₀ * (ν + gamma / 2) * t = 0 := by
          linear_combination -2 * (ν + gamma / 2) * h0
        rw [he4, he2, Real.exp_zero, one_mul, div_self hden]
        ring
      have hcongr_mp :
          (∫ ν, (1 / 2) * (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
            ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
              (ν + gamma / 2)) ^ 2) * ν
            ∂ProbabilityTheory.marchenkoPasturMeasure lam) =
            ∫ ν, ν ∂ProbabilityTheory.marchenkoPasturMeasure lam := by
        refine integral_congr_ae ?_
        filter_upwards [ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure lam] with ν hν
        have hden : ν + gamma / 2 ≠ 0 := by linarith [hν.1]
        have he4 : -4 * η₀ * (ν + gamma / 2) * t = 0 := by
          linear_combination -4 * (ν + gamma / 2) * h0
        have he2 : -2 * η₀ * (ν + gamma / 2) * t = 0 := by
          linear_combination -2 * (ν + gamma / 2) * h0
        rw [he4, he2, Real.exp_zero, one_mul, div_self hden]
        ring
      simp_rw [hcongr_k, hcongr_mp]
      exact hω_id
    · have hη_pos : 0 < η₀ := lt_of_le_of_ne hη fun h ↦ h0 (by simp [← h])
      have ht_pos : 0 < t := lt_of_le_of_ne ht fun h ↦ h0 (by simp [← h])
      have ha_pos : 0 < 4 * η₀ * t := by positivity
      let wTrain : ℝ → ℝ := fun ν ↦ wGen ν * max ν 0
      have hwTrain_cont : Continuous wTrain :=
        hwGen_cont.mul (continuous_id.max continuous_const)
      have hwTrain_eq : ∀ ν : ℝ, 0 ≤ ν →
          (1 / 2) * (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
            ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
              (ν + gamma / 2)) ^ 2) * ν = wTrain ν := by
        intro ν hν
        dsimp only [wTrain]
        rw [hwGen_eq ν hν, max_eq_left hν]
      have hk_eq : ∀ k,
          (∫ ν, (1 / 2) * (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
            ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
              (ν + gamma / 2)) ^ 2) * ν
            ∂((empiricalGram (X k ω)).spectralMeasure
              (empiricalGram_posSemidef (X k ω)).isHermitian : Measure ℝ)) =
            ∫ ν, wTrain ν ∂((empiricalGram (X k ω)).spectralMeasure
              (empiricalGram_posSemidef (X k ω)).isHermitian : Measure ℝ) := by
        intro k
        refine integral_congr_ae ?_
        filter_upwards [(empiricalGram_posSemidef (X k ω)).ae_mem_Ici_spectralMeasure] with ν hν
        exact hwTrain_eq ν hν
      have hmp_eq :
          (∫ ν, (1 / 2) * (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
            ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
              (ν + gamma / 2)) ^ 2) * ν
            ∂ProbabilityTheory.marchenkoPasturMeasure lam) =
            ∫ ν, wTrain ν ∂(μ_mp : Measure ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure lam] with ν hν
        exact hwTrain_eq ν hν.1
      simp_rw [hk_eq, hmp_eq]
      refine tendsto_integral_of_tendsto_spectralMeasure_psd
        (fun k ↦ empiricalGram_posSemidef (X k ω)) hmp_nn hω hwTrain_cont
        ((3 / 2) * (4 * η₀ * t)⁻¹ + gamma / 8) fun ν hν ↦ ?_
      rw [← hwTrain_eq ν hν, abs_of_nonneg (by positivity)]
      have hden : 0 < ν + gamma / 2 := by linarith
      have hexp_le : Real.exp (-4 * η₀ * (ν + gamma / 2) * t) ≤ Real.exp (-4 * η₀ * ν * t) := by
        rw [Real.exp_le_exp]
        nlinarith
      have hnu_exp : ν * Real.exp (-4 * η₀ * ν * t) ≤ (4 * η₀ * t)⁻¹ := by
        rw [show -4 * η₀ * ν * t = -(4 * η₀ * t) * ν by ring]
        exact mul_exp_neg_le_inv ha_pos
      have ht1 : Real.exp (-4 * η₀ * (ν + gamma / 2) * t) * ν ≤ (4 * η₀ * t)⁻¹ :=
        (mul_le_mul_of_nonneg_right hexp_le hν).trans
          (by simpa [mul_comm] using hnu_exp)
      set xq := Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν / (ν + gamma / 2)
      set yq := (gamma / 2) / (ν + gamma / 2)
      have hsplit : (Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
          (ν + gamma / 2) = xq + yq := add_div _ _ _
      have hsq_le : (xq + yq) ^ 2 ≤ 2 * xq ^ 2 + 2 * yq ^ 2 := by
        nlinarith [sq_nonneg (xq - yq)]
      have hx_le : xq ^ 2 * ν ≤ (4 * η₀ * t)⁻¹ := by
        have hfrac : ν / (ν + gamma / 2) ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hxq : xq ≤ Real.exp (-2 * η₀ * (ν + gamma / 2) * t) := by
          dsimp only [xq]
          rw [mul_div_assoc]
          exact mul_le_of_le_one_right (Real.exp_nonneg _) hfrac
        have hxq_nn : 0 ≤ xq := by dsimp only [xq]; positivity
        have hxq2 : xq ^ 2 ≤ Real.exp (-4 * η₀ * (ν + gamma / 2) * t) := by
          calc xq ^ 2 ≤ Real.exp (-2 * η₀ * (ν + gamma / 2) * t) ^ 2 :=
                pow_le_pow_left₀ hxq_nn hxq 2
            _ = Real.exp (-4 * η₀ * (ν + gamma / 2) * t) := by
                rw [← Real.exp_nat_mul]
                congr 1
                ring
        exact (mul_le_mul_of_nonneg_right hxq2 hν).trans ht1
      have hy_le : yq ^ 2 * ν ≤ gamma / 8 := by
        have hquad : 2 * gamma * ν ≤ (ν + gamma / 2) ^ 2 := by
          nlinarith [sq_nonneg (ν - gamma / 2)]
        have hyq_eq : yq ^ 2 * ν = (gamma * (2 * gamma * ν)) / (8 * (ν + gamma / 2) ^ 2) := by
          dsimp only [yq]
          rw [div_pow, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
          ring
        have h1 : gamma * (2 * gamma * ν) ≤ gamma * (ν + gamma / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hquad hgamma.le
        have hdiv : (gamma * (2 * gamma * ν)) / (8 * (ν + gamma / 2) ^ 2) ≤
            (gamma * (ν + gamma / 2) ^ 2) / (8 * (ν + gamma / 2) ^ 2) :=
          div_le_div_of_nonneg_right h1 (by positivity)
        have hsimp : (gamma * (ν + gamma / 2) ^ 2) / (8 * (ν + gamma / 2) ^ 2) = gamma / 8 := by
          field_simp [hden.ne']
        rw [hyq_eq, ← hsimp]
        exact hdiv
      have ht2 : ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
          (ν + gamma / 2)) ^ 2 * ν ≤ 2 * (4 * η₀ * t)⁻¹ + 2 * (gamma / 8) := by
        rw [hsplit]
        calc (xq + yq) ^ 2 * ν ≤ (2 * xq ^ 2 + 2 * yq ^ 2) * ν :=
              mul_le_mul_of_nonneg_right hsq_le hν
          _ = 2 * (xq ^ 2 * ν) + 2 * (yq ^ 2 * ν) := by ring
          _ ≤ 2 * (4 * η₀ * t)⁻¹ + 2 * (gamma / 8) := add_le_add
              (mul_le_mul_of_nonneg_left hx_le zero_le_two)
              (mul_le_mul_of_nonneg_left hy_le zero_le_two)
      calc (1 / 2) * (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
            ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
              (ν + gamma / 2)) ^ 2) * ν
          = (1 / 2) * (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) * ν +
              ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
                (ν + gamma / 2)) ^ 2 * ν) := by ring
        _ ≤ (1 / 2) * ((4 * η₀ * t)⁻¹ + (2 * (4 * η₀ * t)⁻¹ + 2 * (gamma / 8))) :=
            mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by norm_num)
        _ = (3 / 2) * (4 * η₀ * t)⁻¹ + gamma / 8 := by ring
  · have hk_eq : ∀ k,
        (∫ ν, (1 / 2) * (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
          ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
            (ν + gamma / 2)) ^ 2)
          ∂((empiricalGram (X k ω)).spectralMeasure
            (empiricalGram_posSemidef (X k ω)).isHermitian : Measure ℝ)) =
          ∫ ν, wGen ν ∂((empiricalGram (X k ω)).spectralMeasure
            (empiricalGram_posSemidef (X k ω)).isHermitian : Measure ℝ) := by
      intro k
      refine integral_congr_ae ?_
      filter_upwards [(empiricalGram_posSemidef (X k ω)).ae_mem_Ici_spectralMeasure] with ν hν
      exact hwGen_eq ν hν
    have hmp_eq :
        (∫ ν, (1 / 2) * (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
          ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
            (ν + gamma / 2)) ^ 2)
          ∂ProbabilityTheory.marchenkoPasturMeasure lam) =
          ∫ ν, wGen ν ∂(μ_mp : Measure ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure lam] with ν hν
      exact hwGen_eq ν hν.1
    simp_rw [hk_eq, hmp_eq]
    exact tendsto_integral_of_tendsto_spectralMeasure_psd
      (fun k ↦ empiricalGram_posSemidef (X k ω)) hmp_nn hω hwGen_cont 1 hwGen_bound

end MarchenkoPasturConvergence

end Papers.arxiv_2310_16441
