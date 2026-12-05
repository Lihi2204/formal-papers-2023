module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Wendel, John Baillieul, Joseph
   Hollmann, "On the complexity of linear systems: an approach via rate distortion theory and
   emulating systems", arXiv:2306.02435 (v1), https://arxiv.org/abs/2306.02435v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.InformationTheory.RateDistortion.BasicExtra
public import PaperLib.InformationTheory.RateDistortion.CodingTheoremExtra
public import PaperLib.InformationTheory.RateDistortion.GaussianExt
public import Papers.arxiv_2306_02435.EmulatingSystems
public import Papers.arxiv_2306_02435.StochasticLinearSystem

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Benchmark Systems, Joint Non-Vacuity, and Formalized Source Discrepancy Counterexamples

Formalizes the planar LTI benchmarks from Figure 1 and Section IV-B of Wendel, Baillieul, and
Hollmann (`arXiv:2306.02435v1`), joint non-vacuity on Figure 1(a), and compiling genuine-carrier
counterexamples for `README.md#formalization-notes`. All proofs use standard Lean axioms.

## Source correspondence

Corresponds to `rate-distortion-final.tex` (`arXiv:2306.02435v1`),
Figure 1 (lines 356–363), Theorem `\ref{thm:code-rate}` (lines 229–233), eq.
`\eqref{eqn:noise-gramian}` (line 378), Proposition `\ref{prop:max-code-rate}` proof (lines 417,
423), lines 437–441, Corollary `\ref{cor:sampling-rate-capacity}` (line 443), and Section IV-B
(lines 576–577).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_02435

open Filter InformationTheory InformationTheory.RateDistortion MeasureTheory ProbabilityTheory
open Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal

/-! ### 1. Planar LTI Benchmark Systems and Joint Non-Vacuity -/

section FigureOneBenchmarks

/-- Planar Hurwitz-stable benchmark LTI matrix `[[0, 1], [-1, -1]]`. -/
def fig1MatrixA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, -1]]
/-- Definitional unfolding of `fig1MatrixA`. -/
theorem fig1MatrixA_def : fig1MatrixA = Matrix.of ![![0, 1], ![-1, -1]] := by rfl
/-- Entrywise evaluation of `fig1MatrixA`. -/
@[simp] theorem fig1MatrixA_apply (i j : Fin 2) :
    fig1MatrixA i j = ![![0, 1], ![-1, -1]] i j := by rfl
/-- Trace of `fig1MatrixA`. -/
@[simp] theorem trace_fig1MatrixA : fig1MatrixA.trace = -1 := by rw [Matrix.trace_fin_two]; norm_num
/-- Determinant of `fig1MatrixA`. -/
@[simp] theorem det_fig1MatrixA : fig1MatrixA.det = 1 := by rw [Matrix.det_fin_two]; norm_num

/-- Planar zero-trace saddle benchmark LTI matrix `[[0, 1], [3, 0]]`. -/
def fig1MatrixB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![3, 0]]
/-- Definitional unfolding of `fig1MatrixB`. -/
theorem fig1MatrixB_def : fig1MatrixB = Matrix.of ![![0, 1], ![3, 0]] := by rfl
/-- Entrywise evaluation of `fig1MatrixB`. -/
@[simp] theorem fig1MatrixB_apply (i j : Fin 2) :
    fig1MatrixB i j = ![![0, 1], ![3, 0]] i j := by rfl
/-- Trace of `fig1MatrixB`. -/
@[simp] theorem trace_fig1MatrixB : fig1MatrixB.trace = 0 := by rw [Matrix.trace_fin_two]; norm_num
/-- Determinant of `fig1MatrixB`. -/
@[simp] theorem det_fig1MatrixB : fig1MatrixB.det = -3 := by rw [Matrix.det_fin_two]; norm_num

/-- Planar unstable benchmark LTI matrix `[[0, 1], [-1, 2]]`. -/
def fig1MatrixC : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 2]]
/-- Definitional unfolding of `fig1MatrixC`. -/
theorem fig1MatrixC_def : fig1MatrixC = Matrix.of ![![0, 1], ![-1, 2]] := by rfl
/-- Entrywise evaluation of `fig1MatrixC`. -/
@[simp] theorem fig1MatrixC_apply (i j : Fin 2) :
    fig1MatrixC i j = ![![0, 1], ![-1, 2]] i j := by rfl
/-- Trace of `fig1MatrixC`. -/
@[simp] theorem trace_fig1MatrixC : fig1MatrixC.trace = 2 := by rw [Matrix.trace_fin_two]; norm_num
/-- Determinant of `fig1MatrixC`. -/
@[simp] theorem det_fig1MatrixC : fig1MatrixC.det = 1 := by rw [Matrix.det_fin_two]; norm_num

/-- Equilibrium covariance `W_∞ = [[3/2, -1/2], [-1/2, 1]]` for `fig1MatrixA` with `N = 1`. -/
def fig1EquilibriumGramianA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 : ℝ) / 2, -(1 : ℝ) / 2], ![-(1 : ℝ) / 2, 1]]
/-- Definitional unfolding of `fig1EquilibriumGramianA`. -/
theorem fig1EquilibriumGramianA_def : fig1EquilibriumGramianA =
    Matrix.of ![![(3 : ℝ) / 2, -(1 : ℝ) / 2], ![-(1 : ℝ) / 2, 1]] := by rfl
/-- Entrywise evaluation of `fig1EquilibriumGramianA`. -/
@[simp] theorem fig1EquilibriumGramianA_apply (i j : Fin 2) : fig1EquilibriumGramianA i j =
    ![![(3 : ℝ) / 2, -(1 : ℝ) / 2], ![-(1 : ℝ) / 2, 1]] i j := by rfl
/-- Trace of `fig1EquilibriumGramianA`. -/
@[simp] theorem trace_fig1EquilibriumGramianA : fig1EquilibriumGramianA.trace = 5 / 2 := by
  rw [Matrix.trace_fin_two]; norm_num
/-- Determinant of `fig1EquilibriumGramianA`, equal to `5 / 4`. -/
@[simp] theorem det_fig1EquilibriumGramianA : fig1EquilibriumGramianA.det = 5 / 4 := by
  rw [Matrix.det_fin_two]; norm_num

/-- Algebraic symmetric matrix solution `W_c = [[-3/2, -1/2], [-1/2, -1/2]]` to
`fig1MatrixC * W + W * fig1MatrixCᵀ + 1 = 0`. -/
def fig1IndefiniteLyapunovC : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(3 : ℝ) / 2, -(1 : ℝ) / 2], ![-(1 : ℝ) / 2, -(1 : ℝ) / 2]]
/-- Definitional unfolding of `fig1IndefiniteLyapunovC`. -/
theorem fig1IndefiniteLyapunovC_def : fig1IndefiniteLyapunovC =
    Matrix.of ![![-(3 : ℝ) / 2, -(1 : ℝ) / 2], ![-(1 : ℝ) / 2, -(1 : ℝ) / 2]] := by rfl
/-- Entrywise evaluation of `fig1IndefiniteLyapunovC`. -/
@[simp] theorem fig1IndefiniteLyapunovC_apply (i j : Fin 2) : fig1IndefiniteLyapunovC i j =
    ![![-(3 : ℝ) / 2, -(1 : ℝ) / 2], ![-(1 : ℝ) / 2, -(1 : ℝ) / 2]] i j := by rfl

private lemma eigenvalues_fin_two_vieta {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian) :
    hM.eigenvalues 0 + hM.eigenvalues 1 = M.trace ∧
    hM.eigenvalues 0 * hM.eigenvalues 1 = M.det :=
  ⟨by simpa [Fin.sum_univ_two] using hM.trace_eq_sum_eigenvalues.symm,
   by simpa [Fin.prod_univ_two] using hM.det_eq_prod_eigenvalues.symm⟩

/-- The benchmark matrix `fig1MatrixA` is Hurwitz stable. -/
theorem isHurwitzStable_fig1MatrixA : fig1MatrixA.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, trace_fig1MatrixA, det_fig1MatrixA]; norm_num

private lemma fig1EquilibriumGramianA_lyapunov :
    fig1MatrixA * fig1EquilibriumGramianA + fig1EquilibriumGramianA * fig1MatrixAᵀ + 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- For `N = 1`, `ltiInfiniteGramian fig1MatrixA 1` equals `fig1EquilibriumGramianA`. -/
theorem ltiInfiniteGramian_fig1MatrixA_one :
    ltiInfiniteGramian fig1MatrixA 1 = fig1EquilibriumGramianA := by
  obtain ⟨_, _, huniq⟩ := existsUnique_lyapunov_solution isHurwitzStable_fig1MatrixA 1
  exact (huniq _ (mul_ltiInfiniteGramian_add_mul_transpose_add_eq_zero
    isHurwitzStable_fig1MatrixA 1)).trans (huniq _ fig1EquilibriumGramianA_lyapunov).symm

/-- `fig1EquilibriumGramianA` is strictly positive definite. -/
theorem posDef_fig1EquilibriumGramianA : fig1EquilibriumGramianA.PosDef :=
  ltiInfiniteGramian_fig1MatrixA_one ▸
    posDef_ltiInfiniteGramian isHurwitzStable_fig1MatrixA Matrix.PosDef.one

private lemma half_lt_eigenvalues_fig1EquilibriumGramianA (i : Fin 2) :
    (1 : ℝ) / 2 < posDef_fig1EquilibriumGramianA.isHermitian.eigenvalues i := by
  obtain ⟨htr, hdet⟩ := eigenvalues_fin_two_vieta posDef_fig1EquilibriumGramianA.isHermitian
  rw [trace_fig1EquilibriumGramianA] at htr; rw [det_fig1EquilibriumGramianA] at hdet
  set ev := posDef_fig1EquilibriumGramianA.isHermitian.eigenvalues
  have hquad : ev i ^ 2 - (5 / 2 : ℝ) * ev i + 5 / 4 = 0 := by
    fin_cases i <;> dsimp <;> linear_combination ev _ * htr - hdet
  by_contra hle; push Not at hle
  linarith [mul_nonneg (show 0 ≤ (1 : ℝ) / 2 - ev i by linarith) (show 0 ≤ 2 - ev i by linarith)]

private lemma logb_two_50000_bounds :
    (78 : ℝ) / 10 < 2⁻¹ * Real.logb 2 50000 ∧ 2⁻¹ * Real.logb 2 50000 < (781 : ℝ) / 100 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow : (58 : ℝ) * Real.log 2 < 25 * Real.log 5 := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 58 < 5 ^ 25)
  have hhi : (31 : ℝ) * Real.log 5 < 72 * Real.log 2 := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) (by norm_num : (5 : ℝ) ^ 31 < 2 ^ 72)
  rw [Real.logb, show Real.log 50000 = 4 * Real.log 2 + 5 * Real.log 5 by
    rw [show (50000 : ℝ) = 2 ^ (4 : ℕ) * 5 ^ (5 : ℕ) by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; ring]
  refine ⟨?_, ?_⟩ <;> [rw [← mul_div_assoc, lt_div_iff₀ hlog2];
    rw [← mul_div_assoc, div_lt_iff₀ hlog2]] <;> linarith [hlow, hhi]

/-- Exact equilibrium bit rate for `fig1MatrixA` (`N = 1`) at `D = 0.01`, lying in
`(7.8, 7.81)`. -/
theorem rateDistortionBits_fig1MatrixA_equilibrium :
    rateDistortionBits (multivariateGaussian 0 (ltiInfiniteGramian fig1MatrixA 1))
        squaredEuclideanDistortion (1 / 100) = ENNReal.ofReal (2⁻¹ * Real.logb 2 50000) ∧
    (78 : ℝ) / 10 < 2⁻¹ * Real.logb 2 50000 ∧ 2⁻¹ * Real.logb 2 50000 < (781 : ℝ) / 100 := by
  have hrd := rateDistortion_multivariateGaussian_of_div_le (0 : EuclideanSpace ℝ (Fin 2))
    posDef_fig1EquilibriumGramianA (by norm_num : (0 : ℝ) < 1 / 100)
    fun i ↦ by rw [Fintype.card_fin]; linarith [half_lt_eigenvalues_fig1EquilibriumGramianA i]
  rw [Fintype.card_fin, det_fig1EquilibriumGramianA, ← ltiInfiniteGramian_fig1MatrixA_one,
    Nat.cast_ofNat, show Real.log ((5 : ℝ) / 4) - (2 : ℝ) * Real.log ((1 / 100 : ℝ) / 2) =
      Real.log 50000 by
      rw [show (1 / 100 : ℝ) / 2 = (200 : ℝ)⁻¹ by norm_num, Real.log_inv, mul_neg, sub_neg_eq_add,
        show (2 : ℝ) * Real.log 200 = Real.log ((200 : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num,
        ← Real.log_mul (by norm_num) (by positivity)]; norm_num] at hrd
  refine ⟨?_, logb_two_50000_bounds.1, logb_two_50000_bounds.2⟩
  rw [rateDistortionBits_def, hrd, ← ENNReal.ofReal_div_of_pos (Real.log_pos (by norm_num)),
    mul_div_assoc, Real.logb]

/-- **Joint non-vacuity**: on `fig1MatrixA` with `N = 1`, any `t : ℝ`, any `Δt > 0`,
`D = 1 / 100`, and `C = 8`, all process-noise, equilibrium-Lyapunov, and bit-rate bounds hold
jointly. -/
theorem fig1MatrixA_joint_nonvacuity (t : ℝ) {Δt : ℝ} (hΔt : 0 < Δt) :
    fig1MatrixA 0 1 ≠ 0 ∧ fig1MatrixA 1 0 ≠ 0 ∧ fig1MatrixA.IsHurwitzStable ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
    (processNoiseGramian (fun _ ↦ fig1MatrixA) 1 t Δt).PosDef ∧
    (ltiNoiseGramian fig1MatrixA 1 Δt).PosDef ∧
    ltiInfiniteGramian fig1MatrixA 1 = fig1EquilibriumGramianA ∧
    fig1EquilibriumGramianA.PosDef ∧
    fig1MatrixA * fig1EquilibriumGramianA + fig1EquilibriumGramianA * fig1MatrixAᵀ + 1 = 0 ∧
    (∀ i : Fin 2, (1 / 100 : ℝ) / (Fintype.card (Fin 2) : ℝ) ≤
      posDef_fig1EquilibriumGramianA.isHermitian.eigenvalues i) ∧
    rateDistortionBits (multivariateGaussian 0 (processNoiseGramian (fun _ ↦ fig1MatrixA) 1 t Δt))
        squaredEuclideanDistortion (1 / 100) =
      rateDistortionBits (multivariateGaussian 0 (ltiNoiseGramian fig1MatrixA 1 Δt))
        squaredEuclideanDistortion (1 / 100) ∧
    rateDistortionBits (multivariateGaussian 0 (ltiNoiseGramian fig1MatrixA 1 Δt))
        squaredEuclideanDistortion (1 / 100) ≤
      rateDistortionBits (multivariateGaussian 0 (ltiInfiniteGramian fig1MatrixA 1))
        squaredEuclideanDistortion (1 / 100) ∧
    rateDistortionBits (multivariateGaussian 0 (ltiInfiniteGramian fig1MatrixA 1))
        squaredEuclideanDistortion (1 / 100) < ENNReal.ofReal 8 := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hW := posDef_ltiNoiseGramian fig1MatrixA h1 hΔt
  obtain ⟨hbits_eq, _, hlt781⟩ := rateDistortionBits_fig1MatrixA_equilibrium
  refine ⟨by norm_num, by norm_num, isHurwitzStable_fig1MatrixA, h1,
    posDef_processNoiseGramian continuous_const h1 t hΔt, hW, ltiInfiniteGramian_fig1MatrixA_one,
    posDef_fig1EquilibriumGramianA, fig1EquilibriumGramianA_lyapunov,
    fun i ↦ by rw [Fintype.card_fin]; linarith [half_lt_eigenvalues_fig1EquilibriumGramianA i],
    by rw [processNoiseGramian_const_eq_ltiNoiseGramian], ?_,
    hbits_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)⟩
  rw [rateDistortionBits_def, rateDistortionBits_def]
  exact ENNReal.div_le_div_right (rateDistortion_multivariateGaussian_mono 0 0 hW.posSemidef
    (ltiInfiniteGramian_fig1MatrixA_one ▸ posDef_fig1EquilibriumGramianA.posSemidef)
    (posSemidef_ltiInfiniteGramian_sub isHurwitzStable_fig1MatrixA h1.posSemidef Δt) (1 / 100)) _

/-- The benchmark matrix `fig1MatrixB` is not Hurwitz stable. -/
theorem not_isHurwitzStable_fig1MatrixB : ¬ fig1MatrixB.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, trace_fig1MatrixB]; norm_num

/-- The benchmark matrix `fig1MatrixC` is not Hurwitz stable. -/
theorem not_isHurwitzStable_fig1MatrixC : ¬ fig1MatrixC.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, trace_fig1MatrixC]; norm_num

/-- `fig1MatrixB` admits no algebraic Lyapunov solution for `c ≠ 0`. -/
theorem not_exists_lyapunov_fig1MatrixB {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ W : Matrix (Fin 2) (Fin 2) ℝ,
      fig1MatrixB * W + W * fig1MatrixBᵀ + c • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  rintro ⟨W, hW⟩
  have h00 := congrFun (congrFun hW 0) 0; have h11 := congrFun (congrFun hW 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11; exact hc (by linarith)

/-- `fig1MatrixC` admits the explicit indefinite symmetric solution `fig1IndefiniteLyapunovC`
for `N = 1`, yet admits no `PosSemidef` solution for any `N.PosDef`. -/
theorem exists_indefinite_lyapunov_fig1MatrixC_and_not_posSemidef :
    (fig1IndefiniteLyapunovC.IsSymm ∧
      fig1MatrixC * fig1IndefiniteLyapunovC + fig1IndefiniteLyapunovC * fig1MatrixCᵀ + 1 = 0 ∧
      ¬ fig1IndefiniteLyapunovC.PosSemidef) ∧
    ∀ N : Matrix (Fin 2) (Fin 2) ℝ, N.PosDef →
      ¬ ∃ W : Matrix (Fin 2) (Fin 2) ℝ,
        W.PosSemidef ∧ fig1MatrixC * W + W * fig1MatrixCᵀ + N = 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, fun N hN ⟨W, hW_psd, hW_eq⟩ ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro hpsd; have h11 := hpsd.dotProduct_mulVec_nonneg ![0, 1]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h11; norm_num at h11
  · let v : Fin 2 → ℝ := ![-1, 1]
    have heig : fig1MatrixCᵀ *ᵥ v = v := by
      ext i; fin_cases i <;> simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    linarith [show 2 * (v ⬝ᵥ (W *ᵥ v)) + v ⬝ᵥ (N *ᵥ v) = 0 by
        rw [← show v ⬝ᵥ ((fig1MatrixC * W + W * fig1MatrixCᵀ + N) *ᵥ v) =
            2 * (v ⬝ᵥ (W *ᵥ v)) + v ⬝ᵥ (N *ᵥ v) by
          rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
            ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose fig1MatrixC v, heig, ← Matrix.mulVec_mulVec, heig]; ring,
          hW_eq, Matrix.zero_mulVec, dotProduct_zero],
      show 0 ≤ v ⬝ᵥ (W *ᵥ v) by simpa [star_trivial] using hW_psd.dotProduct_mulVec_nonneg v,
      show 0 < v ⬝ᵥ (N *ᵥ v) by simpa [star_trivial] using
        (Matrix.posDef_iff_dotProduct_mulVec.mp hN).2 (fun h0 ↦ by simpa [v] using congrFun h0 0)]

end FigureOneBenchmarks

/-! ### 2. Heavy-Tailed Smooth Source Counterexample for Finite Block Codes -/

section ErratumTheoremII1

/-- Dyadic geometric probability measure `∑_{k=0}^∞ 2^{-(k+1)} δ_k` on `ℕ`. -/
def geomPMF : Measure ℕ :=
  Measure.sum fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac k
/-- Definitional unfolding of `geomPMF`. -/
theorem geomPMF_def :
    geomPMF = Measure.sum fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac k := by rfl
/-- Singleton probability mass `geomPMF {k} = 2⁻¹ ^ (k + 1)`. -/
@[simp] theorem geomPMF_singleton (k : ℕ) : geomPMF {k} = (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
  rw [geomPMF_def, Measure.sum_apply _ (measurableSet_singleton k)]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton k)]
  rw [tsum_eq_single k (fun b hb ↦ by simp [hb.symm])]; simp

/-- `geomPMF` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_geomPMF : IsProbabilityMeasure geomPMF := by
  refine ⟨?_⟩; rw [geomPMF_def, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [smul_apply, smul_eq_mul, measure_univ, mul_one, ENNReal.tsum_geometric_add_one]
  rw [show (1 - (2 : ℝ≥0∞)⁻¹) = (2 : ℝ≥0∞)⁻¹ by
      rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_right (by simp)],
    ENNReal.mul_inv_cancel (by simp) (by simp)]

/-- Joint coupling `(2^k + W, 2^k)` on `ℝ × ℝ` with `k ~ geomPMF` and `W ~ N(0, 1/2)`. -/
def heavyTailCoupling : Measure (ℝ × ℝ) :=
  (geomPMF.prod (gaussianReal 0 (1 / 2))).map (fun p : ℕ × ℝ ↦ ((2 : ℝ) ^ p.1 + p.2, (2 : ℝ) ^ p.1))
/-- Definitional unfolding of `heavyTailCoupling`. -/
theorem heavyTailCoupling_def : heavyTailCoupling =
    (geomPMF.prod (gaussianReal 0 (1 / 2))).map
      (fun p : ℕ × ℝ ↦ ((2 : ℝ) ^ p.1 + p.2, (2 : ℝ) ^ p.1)) := by rfl
/-- Evaluation of `heavyTailCoupling` on a set. -/
@[simp] theorem heavyTailCoupling_apply (s : Set (ℝ × ℝ)) : heavyTailCoupling s =
    ((geomPMF.prod (gaussianReal 0 (1 / 2))).map
      (fun p : ℕ × ℝ ↦ ((2 : ℝ) ^ p.1 + p.2, (2 : ℝ) ^ p.1))) s := by rfl

/-- Heavy-tailed smooth Gaussian-mixture source `2^k + W` on `ℝ` (`heavyTailCoupling.fst`). -/
def heavyTailSmoothSource : Measure ℝ := heavyTailCoupling.fst
/-- Definitional unfolding of `heavyTailSmoothSource`. -/
theorem heavyTailSmoothSource_def : heavyTailSmoothSource = heavyTailCoupling.fst := by rfl
/-- Evaluation of `heavyTailSmoothSource` on a set. -/
@[simp] theorem heavyTailSmoothSource_apply (s : Set ℝ) :
    heavyTailSmoothSource s = heavyTailCoupling.fst s := by rfl
/-- First marginal of `heavyTailCoupling`. -/
theorem fst_heavyTailCoupling : heavyTailCoupling.fst = heavyTailSmoothSource := by rfl

private lemma measurable_heavyTailMap :
    Measurable fun p : ℕ × ℝ ↦ ((2 : ℝ) ^ p.1 + p.2, (2 : ℝ) ^ p.1) :=
  ((Measurable.of_discrete (f := fun k : ℕ ↦ (2 : ℝ) ^ k)).comp
    measurable_fst |>.add measurable_snd).prodMk (Measurable.of_discrete.comp measurable_fst)

private lemma measurable_ofReal_sqDist :
    Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (squaredEuclideanDistortion p.1 p.2) :=
  ENNReal.measurable_ofReal.comp measurable_squaredEuclideanDistortion

private lemma gaussianReal_zero_map_add (m : ℝ) :
    (gaussianReal 0 (1 / 2)).map (m + ·) = gaussianReal m (1 / 2) := by
  simpa using gaussianReal_map_const_add (μ := 0) (v := (1 / 2 : ℝ≥0)) m

/-- Exact Gaussian-mixture representation `∑_{k=0}^∞ 2^{-(k+1)} N(2^k, 1/2)`. -/
theorem heavyTailSmoothSource_eq_sum :
    heavyTailSmoothSource =
      Measure.sum fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • gaussianReal ((2 : ℝ) ^ k) (1 / 2) := by
  have := isProbabilityMeasure_geomPMF; ext s hs
  rw [heavyTailSmoothSource_def, heavyTailCoupling_def, Measure.fst_apply hs,
    Measure.map_apply measurable_heavyTailMap (measurable_fst hs),
    Measure.prod_apply (measurable_heavyTailMap (measurable_fst hs)), lintegral_countable']
  simp_rw [geomPMF_singleton]; rw [Measure.sum_apply _ hs]; refine tsum_congr fun k ↦ ?_
  rw [smul_apply, smul_eq_mul, mul_comm, ← gaussianReal_zero_map_add ((2 : ℝ) ^ k),
    Measure.map_apply (measurable_const_add _) hs]; rfl

private lemma isProbabilityMeasure_heavyTailCoupling : IsProbabilityMeasure heavyTailCoupling :=
  have := isProbabilityMeasure_geomPMF
  (Measure.isProbabilityMeasure_map_iff measurable_heavyTailMap.aemeasurable).mpr inferInstance

private lemma mutualInfo_heavyTailCoupling_lt_top : mutualInfo heavyTailCoupling < ∞ := by
  have := isProbabilityMeasure_geomPMF
  let diagGeom : Measure (ℕ × ℕ) := geomPMF.map fun k : ℕ ↦ (k, k)
  let R : Measure (ℕ × ℕ) := geomPMF.prod geomPMF
  have : IsProbabilityMeasure diagGeom :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hdiag_fst : diagGeom.fst = geomPMF := by
    rw [Measure.fst, Measure.map_map measurable_fst Measurable.of_discrete]; exact Measure.map_id
  have hdiag_snd : diagGeom.snd = geomPMF := by
    rw [Measure.snd, Measure.map_map measurable_snd Measurable.of_discrete]; exact Measure.map_id
  have hR_sing (p : ℕ × ℕ) : R {p} = (2 : ℝ≥0∞)⁻¹ ^ (p.1 + 1) * (2 : ℝ≥0∞)⁻¹ ^ (p.2 + 1) := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, geomPMF_singleton, geomPMF_singleton]
  have hR_ne (p : ℕ × ℕ) : R {p} ≠ 0 :=
    hR_sing p ▸ mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ (by simp))
  have hac : diagGeom ≪ R := Measure.AbsolutelyContinuous.mk fun s _ hRs ↦ by
    rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩; · simp
    exact absurd (measure_mono_null (Set.singleton_subset_iff.mpr hp) hRs) (hR_ne p)
  have hllr_diag (k : ℕ) : llr diagGeom R (k, k) = (k + 1 : ℝ) * Real.log 2 := by
    rw [Measure.llr_eq_log_real_div_real_singleton diagGeom R (k, k) (hR_ne (k, k))
        (measure_ne_top R _), Measure.real, Measure.real,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton (k, k)),
      show (fun j : ℕ ↦ (j, j)) ⁻¹' {(k, k)} = {k} by ext j; simp, geomPMF_singleton, hR_sing,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num, div_self_mul_self' ((2⁻¹ : ℝ) ^ (k + 1)),
      inv_pow, inv_inv, Real.log_pow, Nat.cast_add, Nat.cast_one]
  have hint_diag : Integrable (llr diagGeom R) diagGeom := by
    refine (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable).mpr ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_countable']
    simp_rw [Function.comp_apply, hllr_diag, geomPMF_singleton]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hsum_k : Summable fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ k := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    have hsum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) * Real.log 2) * (1 / 2 : ℝ) ^ (k + 1) :=
      ((hsum_k.add summable_geometric_two).mul_left (Real.log 2 / 2)).congr fun k ↦ by
        rw [pow_succ]; ring
    rw [show (fun k : ℕ ↦ ‖(k + 1 : ℝ) * Real.log 2‖ₑ * (2⁻¹ : ℝ≥0∞) ^ (k + 1)) =
        fun k : ℕ ↦ ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) * (1 / 2 : ℝ) ^ (k + 1)) from
      funext fun k ↦ by rw [Real.eNorm_eq_ofReal (by positivity),
        show (2⁻¹ : ℝ≥0∞) ^ (k + 1) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) by
          rw [ENNReal.ofReal_pow (by positivity), one_div,
            ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (by positivity)],
      ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  have hmi_diag : mutualInfo diagGeom < ∞ := by
    rw [mutualInfo_def, hdiag_fst, hdiag_snd]; exact (klDiv_ne_top hac hint_diag).lt_top
  have hq_meas : Measurable fun q : ℕ × ℝ ↦ (q, q.1) := measurable_id.prodMk measurable_fst
  let π₀ : Measure ((ℕ × ℝ) × ℕ) := (geomPMF.prod (gaussianReal 0 (1 / 2))).map fun q ↦ (q, q.1)
  have : IsProbabilityMeasure π₀ :=
    (Measure.isProbabilityMeasure_map_iff hq_meas.aemeasurable).mpr inferInstance
  let e : ((ℕ × ℝ) × ℕ) ≃ᵐ ((ℕ × ℕ) × ℝ) := MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl ℕ).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm)
  have hmi_π₀ : mutualInfo π₀ = mutualInfo diagGeom := by
    have hπ₀_fst : π₀.fst = geomPMF.prod (gaussianReal 0 (1 / 2)) :=
      (Measure.map_map measurable_fst hq_meas).trans Measure.map_id
    have hπ₀_snd : π₀.snd = geomPMF := by
      rw [Measure.snd, Measure.map_map measurable_snd hq_meas]
      exact Measure.map_fst_prod.trans (by simp)
    have hπ₀_map : π₀.map e = diagGeom.prod (gaussianReal 0 (1 / 2)) := by
      rw [Measure.map_map e.measurable hq_meas]
      change (geomPMF.prod (gaussianReal 0 (1 / 2))).map (Prod.map (fun k : ℕ ↦ (k, k)) id) = _
      rw [← Measure.map_prod_map geomPMF _ Measurable.of_discrete measurable_id, Measure.map_id]
    have hprod_map : (π₀.fst.prod π₀.snd).map e = R.prod (gaussianReal 0 (1 / 2)) := by
      rw [hπ₀_fst, hπ₀_snd]
      exact (((measurePreserving_prodAssoc geomPMF geomPMF (gaussianReal 0 (1 / 2))).symm.comp
        ((MeasurePreserving.id geomPMF).prod Measure.measurePreserving_swap)).comp
        (measurePreserving_prodAssoc geomPMF (gaussianReal 0 (1 / 2)) geomPMF)).map_eq
    rw [mutualInfo_def, ← le_antisymm (klDiv_map_le _ _ e.measurable) (by
        simpa [MeasurableEquiv.map_symm_map] using
          klDiv_map_le (π₀.map e) ((π₀.fst.prod π₀.snd).map e) e.symm.measurable),
      hπ₀_map, hprod_map, Measure.klDiv_prod_left, measure_univ, one_mul,
      mutualInfo_def, hdiag_fst, hdiag_snd]
  let f : ℕ × ℝ → ℝ := fun q ↦ (2 : ℝ) ^ q.1 + q.2
  have hf_meas : Measurable f := (Measurable.of_discrete.comp measurable_fst).add measurable_snd
  have hcoup_eq : heavyTailCoupling = π₀.map (Prod.map f fun k : ℕ ↦ (2 : ℝ) ^ k) := by
    dsimp only [π₀]; rw [heavyTailCoupling_def,
      Measure.map_map (hf_meas.prodMap Measurable.of_discrete) hq_meas]; rfl
  rw [hcoup_eq]
  exact (mutualInfo_map_prodMap_le π₀ hf_meas Measurable.of_discrete).trans_lt (hmi_π₀ ▸ hmi_diag)

private lemma heavyTailSmoothSource_blockDistortion_eq_top (K L : ℕ) (hL : 0 < L)
    (C : BlockSourceCode ℝ ℝ K L) :
    C.expectedDistortion heavyTailSmoothSource squaredEuclideanDistortion = ∞ := by
  have := isProbabilityMeasure_heavyTailCoupling
  have : IsProbabilityMeasure heavyTailSmoothSource := heavyTailSmoothSource_def ▸ inferInstance
  have hgauss_half : (2 : ℝ≥0∞)⁻¹ ≤ gaussianReal 0 (1 / 2) (Set.Ici 0) := by
    have hneg : gaussianReal 0 (1 / 2) (Set.Iic 0) = gaussianReal 0 (1 / 2) (Set.Ici 0) := by
      have hmap : (gaussianReal 0 (1 / 2)).map ((-1 : ℝ) * ·) = gaussianReal 0 (1 / 2) := by
        simpa using gaussianReal_map_const_mul (μ := 0) (v := (1 / 2 : ℝ≥0)) (-1 : ℝ)
      conv_lhs => rw [← hmap]
      rw [Measure.map_apply (measurable_const_mul (-1 : ℝ)) measurableSet_Iic]; congr 1; ext x; simp
    have huniv : (1 : ℝ≥0∞) ≤ 2 * gaussianReal 0 (1 / 2) (Set.Ici 0) := by
      rw [← measure_univ (μ := gaussianReal 0 (1 / 2)), ← Set.Iic_union_Ici]
      exact (measure_union_le _ _).trans_eq (by rw [hneg, two_mul])
    exact (mul_le_mul_of_nonneg_left huniv (zero_le (a := (2 : ℝ≥0∞)⁻¹))).trans_eq' (by simp)
      |>.trans_eq (by rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul])
  let i₀ : Fin L := ⟨0, hL⟩; let B : ℝ := ∑ c : Fin K, |C.decode c i₀|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB_le (x : Fin L → ℝ) : |C.reconstruct x i₀| ≤ B := by
    rw [BlockSourceCode.reconstruct_apply]
    exact Finset.single_le_sum (f := fun c : Fin K ↦ |C.decode c i₀|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (C.encode x))
  let μL : Measure (Fin L → ℝ) := Measure.pi fun _ : Fin L ↦ heavyTailSmoothSource
  have hmap_meas : Measurable fun x : Fin L → ℝ ↦ (x i₀, C.reconstruct x i₀) :=
    (measurable_pi_apply i₀).prodMk ((measurable_pi_apply i₀).comp C.measurable_reconstruct)
  have hterm_top : expectedDistortion squaredEuclideanDistortion
      (μL.map fun x ↦ (x i₀, C.reconstruct x i₀)) = ∞ := by
    rw [expectedDistortion_def, lintegral_map measurable_ofReal_sqDist hmap_meas]
    simp only [squaredEuclideanDistortion_real]
    by_contra hne; obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
    let k : ℕ := Nat.ceil (2 * B) + 16 * n + 17; have hk1 : 1 ≤ k := by dsimp [k]; omega
    have h2k_real : 2 * B + 16 * (n : ℝ) + 16 ≤ (2 : ℝ) ^ k := by
      have h1 : ((Nat.ceil (2 * B) + 16 * n + 16 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast
        (lt_of_lt_of_le (by dsimp [k]; omega) (Nat.lt_two_pow_self (n := k)).le).le
      push_cast at h1; linarith [Nat.le_ceil (2 * B)]
    let S : Set (Fin L → ℝ) := Set.univ.pi fun i ↦ if i = i₀ then Set.Ici ((2 : ℝ) ^ k) else univ
    have hS_meas_ge : (2 : ℝ≥0∞)⁻¹ ^ (k + 2) ≤ μL S := by
      dsimp only [S, μL]; rw [Measure.pi_pi, Finset.prod_eq_single i₀]
      · simp only [↓reduceIte, heavyTailSmoothSource_eq_sum, Measure.sum_apply _ measurableSet_Ici]
        refine le_trans ?_ (le_tsum _ k)
        rw [smul_apply, smul_eq_mul, pow_succ (2 : ℝ≥0∞)⁻¹ (k + 1)]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rwa [← gaussianReal_zero_map_add ((2 : ℝ) ^ k),
          Measure.map_apply (measurable_const_add _) measurableSet_Ici,
          show ((2 : ℝ) ^ k + ·) ⁻¹' Set.Ici ((2 : ℝ) ^ k) = Set.Ici 0 by ext w; simp]
      · intro i _ hi; simp [hi, measure_univ]
      · exact fun hi ↦ (hi (Finset.mem_univ i₀)).elim
    have hpow_split : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    let c : ℝ≥0∞ := ENNReal.ofReal (((2 : ℝ) ^ (k - 1)) ^ 2)
    have hsub : S ⊆ {x : Fin L → ℝ | c ≤ ENNReal.ofReal ((x i₀ - C.reconstruct x i₀) ^ 2)} := by
      intro x hx; have hx0 : (2 : ℝ) ^ k ≤ x i₀ := by simpa [S] using hx i₀ (Set.mem_univ i₀)
      have h2pow : (0 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by positivity
      have := abs_le.mp (hB_le x)
      exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith) (by linarith))
    have hn_lt : (n : ℝ≥0∞) < c * ((2 : ℝ≥0∞)⁻¹ ^ (k + 2)) := by
      have hk_eq : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k / 2 := by linarith
      rw [show (2 : ℝ≥0∞)⁻¹ ^ (k + 2) = ENNReal.ofReal (((2 : ℝ) ^ (k + 2))⁻¹) by
          simp [ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_pow, ENNReal.inv_pow],
        ← ENNReal.ofReal_mul (sq_nonneg _), ← div_eq_mul_inv,
        show ((2 : ℝ) ^ (k - 1)) ^ 2 / (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ k / 16 by
          rw [hk_eq]; field_simp; ring,
        show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) by simp]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    exact absurd (hn_lt.trans_le <| (mul_le_mul_of_nonneg_left hS_meas_ge zero_le).trans <|
      (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans <|
        mul_meas_ge_le_lintegral (ENNReal.measurable_ofReal.comp (((measurable_pi_apply i₀).sub
          ((measurable_pi_apply i₀).comp C.measurable_reconstruct)).pow_const 2)) c)
      (not_lt_of_ge hn.le)
  have hsum_top : (∑ i : Fin L, expectedDistortion squaredEuclideanDistortion
      (μL.map fun x ↦ (x i, C.reconstruct x i))) = ∞ :=
    top_le_iff.mp <| hterm_top ▸
      Finset.single_le_sum (f := fun i : Fin L ↦ expectedDistortion squaredEuclideanDistortion
        (μL.map fun x ↦ (x i, C.reconstruct x i))) (fun _ _ ↦ zero_le) (Finset.mem_univ i₀)
  rw [BlockSourceCode.expectedDistortion_def, hsum_top,
    ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top L))]

/-- **Heavy-tailed smooth source counterexample**: `heavyTailSmoothSource` satisfies `≪ volume`
and `rateDistortion ... 1 < ∞`, yet every finite `(K, L)` block source code (`0 < K`, `0 < L`)
suffers infinite expected squared-error distortion. -/
theorem heavyTailSmoothSource_counterexample :
    IsProbabilityMeasure heavyTailSmoothSource ∧ heavyTailSmoothSource ≪ volume ∧
    rateDistortion heavyTailSmoothSource squaredEuclideanDistortion 1 < ∞ ∧
    ∀ (K L : ℕ), 0 < K → 0 < L → ∀ (C : BlockSourceCode ℝ ℝ K L) (ε : ℝ),
      C.expectedDistortion heavyTailSmoothSource squaredEuclideanDistortion = ∞ ∧
      ¬ C.IsAdmissible heavyTailSmoothSource squaredEuclideanDistortion (1 + ε) ∧
      ¬ IsAchievableRateNats heavyTailSmoothSource squaredEuclideanDistortion 1 ε := by
  have := isProbabilityMeasure_geomPMF; have := isProbabilityMeasure_heavyTailCoupling
  have hprob : IsProbabilityMeasure heavyTailSmoothSource :=
    heavyTailSmoothSource_def ▸ inferInstance
  have hac : heavyTailSmoothSource ≪ volume := by
    rw [heavyTailSmoothSource_eq_sum]; refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
    rw [Measure.sum_apply _ hs, tsum_eq_zero_iff]; intro k
    rw [smul_apply, smul_eq_mul, gaussianReal_absolutelyContinuous ((2 : ℝ) ^ k)
      (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) hvol, mul_zero]
  have hdist_coup : expectedDistortion squaredEuclideanDistortion heavyTailCoupling ≤
      ENNReal.ofReal 1 := by
    rw [heavyTailCoupling_def, expectedDistortion_def,
      lintegral_map measurable_ofReal_sqDist measurable_heavyTailMap]
    simp only [squaredEuclideanDistortion_real, add_sub_cancel_left]
    have hsq_meas : Measurable fun p : ℕ × ℝ ↦ ENNReal.ofReal (p.2 ^ 2) :=
      ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2)
    rw [lintegral_prod_symm _ hsq_meas.aemeasurable]; simp only [lintegral_const, measure_univ,
      mul_one, ← ofReal_integral_eq_lintegral_ofReal (by simpa only [id_eq] using
        (memLp_id_gaussianReal (μ := 0) (v := (1 / 2 : ℝ≥0)) 2).integrable_sq)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      TauCeti.Probability.integral_sq_gaussianReal, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine ⟨hprob, hac, (rateDistortion_le_of_coupling heavyTailCoupling fst_heavyTailCoupling
    hdist_coup).trans_lt mutualInfo_heavyTailCoupling_lt_top, fun K L _ hL C ε ↦ ?_⟩
  have hinf := heavyTailSmoothSource_blockDistortion_eq_top K L hL C
  refine ⟨hinf, ?_, fun hach ↦ ?_⟩
  · rw [BlockSourceCode.isAdmissible_iff, hinf]; exact not_le_of_gt ENNReal.ofReal_lt_top
  · rw [isAchievableRateNats_iff] at hach
    obtain ⟨K', L', _, hL', C', _, hadm⟩ := hach 1 zero_lt_one
    rw [BlockSourceCode.isAdmissible_iff,
      heavyTailSmoothSource_blockDistortion_eq_top K' L' hL' C'] at hadm
    exact not_le_of_gt ENNReal.ofReal_lt_top hadm

end ErratumTheoremII1

/-! ### 3. Untransposed Process-Noise Gramian Counterexample -/

section ErratumUntransposedGramian

/-- Nilpotent planar shear matrix `[[0, 1], [0, 0]]` (`nilpotentA ^ 2 = 0`). -/
def nilpotentA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
/-- Definitional unfolding of `nilpotentA`. -/
theorem nilpotentA_def : nilpotentA = Matrix.of ![![0, 1], ![0, 0]] := by rfl
/-- Entrywise evaluation of `nilpotentA`. -/
@[simp] theorem nilpotentA_apply (i j : Fin 2) :
    nilpotentA i j = ![![0, 1], ![0, 0]] i j := by rfl

open scoped Matrix.Norms.Operator in
private lemma exp_smul_nilpotentA_op (v : ℝ) :
    NormedSpace.exp (v • nilpotentA) = 1 + v • nilpotentA := by
  have hsq : (v • nilpotentA) ^ 2 = 0 := by
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, show nilpotentA * nilpotentA = 0 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      smul_zero, smul_zero]
  rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
  rw [tsum_eq_sum (fun k hk ↦ by
      have hk2 : 2 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2; rw [pow_add, hsq, mul_zero, smul_zero]),
    Finset.sum_range_succ, Finset.sum_range_one]; simp

open scoped Matrix.Norms.L2Operator in
private lemma exp_smul_nilpotentA (v : ℝ) :
    NormedSpace.exp (v • nilpotentA) = 1 + v • nilpotentA := by
  have hsq : (v • nilpotentA) ^ 2 = 0 := by
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, show nilpotentA * nilpotentA = 0 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      smul_zero, smul_zero]
  rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
  rw [tsum_eq_sum (fun k hk ↦ by
      have hk2 : 2 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2; rw [pow_add, hsq, mul_zero, smul_zero]),
    Finset.sum_range_succ, Finset.sum_range_one]; simp

/-- **Untransposed Gramian counterexample**: on `nilpotentA = [[0, 1], [0, 0]]` with `t = 0`,
`Δt = 1`, `N = 1`, the untransposed integral equals `[[1, 1], [0, 1]]`, which is non-symmetric
and differs from `processNoiseGramian (fun _ ↦ nilpotentA) 1 0 1`. -/
theorem untransposed_gramian_counterexample :
    open scoped Matrix.Norms.Operator in
    let Wbad : Matrix (Fin 2) (Fin 2) ℝ :=
      ∫ τ in (0 : ℝ)..1,
        TauCeti.linearPropagator (fun _ ↦ nilpotentA) 1 τ * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
          TauCeti.linearPropagator (fun _ ↦ nilpotentA) 1 τ
    Wbad = Matrix.of ![![1, 1], ![0, 1]] ∧ ¬ Wbad.IsSymm ∧
    Wbad ≠ processNoiseGramian (fun _ ↦ nilpotentA) 1 0 1 ∧
    processNoiseGramian (fun _ ↦ nilpotentA) 1 0 1 =
      Matrix.of ![![(4 : ℝ) / 3, 1 / 2], ![1 / 2, 1]] := by
  open scoped Matrix.Norms.Operator in
  have hbad_eq : (∫ τ in (0 : ℝ)..1, TauCeti.linearPropagator (fun _ ↦ nilpotentA) 1 τ *
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * TauCeti.linearPropagator (fun _ ↦ nilpotentA) 1 τ) =
      Matrix.of ![![1, 1], ![0, 1]] := by
    have hbad_int (τ : ℝ) :
        (open scoped Matrix.Norms.Operator in
          TauCeti.linearPropagator (fun _ ↦ nilpotentA) 1 τ *
            (1 : Matrix (Fin 2) (Fin 2) ℝ) *
            TauCeti.linearPropagator (fun _ ↦ nilpotentA) 1 τ) =
        Matrix.of ![![1, 2 * (1 - τ)], ![0, 1]] := by
      open scoped Matrix.Norms.Operator in
      rw [TauCeti.linearPropagator_const nilpotentA 1 τ]
      erw [exp_smul_nilpotentA_op]
      rw [Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    simp_rw [hbad_int]; ext i j
    refine ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.intervalIntegral_comp_comm
      (μ := volume) ((continuous_pi fun a ↦ continuous_pi fun b ↦ by
        fin_cases a <;> fin_cases b <;> dsimp <;> fun_prop).intervalIntegrable 0 1)).symm.trans ?_
    change (∫ τ in (0 : ℝ)..1, Matrix.of ![![1, 2 * (1 - τ)], ![0, 1]] i j) = _
    fin_cases i <;> fin_cases j
    · simp
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_comp_sub_left (fun x ↦ x) 1]; simp
    · simp
    · simp
  have hgood_eq : processNoiseGramian (fun _ ↦ nilpotentA) 1 0 1 =
      Matrix.of ![![(4 : ℝ) / 3, 1 / 2], ![1 / 2, 1]] := by
    rw [processNoiseGramian_const_eq_ltiNoiseGramian]; ext i j; rw [ltiNoiseGramian_apply]
    open scoped Matrix.Norms.L2Operator in
    have hcongr (v : ℝ) : NormedSpace.exp (v • nilpotentA) * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
        NormedSpace.exp (v • nilpotentAᵀ) = Matrix.of ![![1 + v ^ 2, v], ![v, 1]] := by
      rw [← Matrix.transpose_smul, Matrix.exp_transpose, exp_smul_nilpotentA, Matrix.mul_one]
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    simp_rw [hcongr]; fin_cases i <;> fin_cases j <;> simp; norm_num
  refine ⟨hbad_eq, hbad_eq ▸ fun h ↦ ?_, ?_, hgood_eq⟩
  · have h01 := congrFun (congrFun h 0) 1; simp [Matrix.transpose_apply] at h01
  · rw [hbad_eq, hgood_eq]; intro h; have h00 := congrFun (congrFun h 0) 0; norm_num at h00

end ErratumUntransposedGramian

/-! ### 4. Zero-Distortion Sampling, Water-Filling Threshold, and Log-Determinant Factor -/

section ErratumPropIII2AndCorIII3

private lemma ltiNoiseGramian_diagonal_one {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (hd : ∀ i, d i ≠ 0) (Δt : ℝ) :
    ltiNoiseGramian (Matrix.diagonal d) 1 Δt =
      Matrix.diagonal fun i ↦ (Real.exp (2 * d i * Δt) - 1) / (2 * d i) := by
  ext i j; rw [ltiNoiseGramian_apply]
  open scoped Matrix.Norms.L2Operator in
  have hcongr (v : ℝ) : NormedSpace.exp (v • Matrix.diagonal d) * (1 : Matrix n n ℝ) *
      NormedSpace.exp (v • (Matrix.diagonal d)ᵀ) =
      Matrix.diagonal fun k ↦ Real.exp ((2 * d k) * v) := by
    let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
    rw [Matrix.diagonal_transpose, Matrix.mul_one, ← Matrix.diagonal_smul,
      Matrix.exp_diagonal, Pi.exp_def, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal <| funext fun k ↦ by
      rw [Pi.smul_apply, smul_eq_mul, ← Real.exp_eq_exp_ℝ, ← Real.exp_add]; congr 1; ring
  simp_rw [hcongr]; by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ Real.exp ((2 * d i) * s) / (2 * d i))
      (f' := fun v : ℝ ↦ Real.exp ((2 * d i) * v))
      (fun v _ ↦ (((Real.hasDerivAt_exp ((2 * d i) * v)).comp v
        ((hasDerivAt_id v).const_mul (2 * d i))).div_const (2 * d i)).congr_deriv (by
          simp [mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero (hd i))]))
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Δt)]
    simp [sub_div]
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- **Zero-distortion sampling counterexample**: on `fig1MatrixB` with `N = (1/100) • 1`, the
Lyapunov equation has no solution, yet at `D = 0` every finite `fs > 0` gives
`rateDistortionBits = ∞`. -/
theorem cor_sampling_rate_zero_distortion_counterexample :
    let N : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • 1
    N.PosDef ∧
    (¬ ∃ W : Matrix (Fin 2) (Fin 2) ℝ, fig1MatrixB * W + W * fig1MatrixBᵀ + N = 0) ∧
    ∀ (fs C : ℝ), 0 < fs →
      rateDistortionBits (multivariateGaussian 0 (ltiNoiseGramian fig1MatrixB N (1 / fs)))
          squaredEuclideanDistortion 0 = ∞ ∧
      ¬ (rateDistortionBits (multivariateGaussian 0 (ltiNoiseGramian fig1MatrixB N (1 / fs)))
          squaredEuclideanDistortion 0 < ENNReal.ofReal C) := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • 1
  have hN : N.PosDef := Matrix.PosDef.one.smul (by norm_num)
  refine ⟨hN, not_exists_lyapunov_fig1MatrixB (by norm_num), fun fs C hfs ↦ ?_⟩
  have hrd : rateDistortionBits (multivariateGaussian 0 (ltiNoiseGramian fig1MatrixB N (1 / fs)))
      squaredEuclideanDistortion 0 = ∞ := by
    rw [rateDistortionBits_def, rateDistortion_multivariateGaussian_zero 0
      (posDef_ltiNoiseGramian fig1MatrixB hN (div_pos one_pos hfs)),
      ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  exact ⟨hrd, hrd ▸ not_lt_of_ge (le_of_lt ENNReal.ofReal_lt_top)⟩

private lemma rateDistortion_diag_two_of_le {a b θ : ℝ} (hb : 0 < b) (hbt : b ≤ θ) (hta : θ ≤ a) :
    rateDistortion (multivariateGaussian 0 (Matrix.diagonal ![a, b]))
      squaredEuclideanDistortion (θ + b) = ENNReal.ofReal (2⁻¹ * Real.log (a / θ)) := by
  have hS : (Matrix.diagonal ![a, b]).PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> dsimp <;> linarith
  obtain ⟨htr, hdet⟩ := eigenvalues_fin_two_vieta hS.isHermitian
  simp only [Matrix.trace_diagonal, Matrix.det_diagonal, Fin.sum_univ_two, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at htr hdet
  have hev : (hS.isHermitian.eigenvalues 0 = a ∧ hS.isHermitian.eigenvalues 1 = b) ∨
      (hS.isHermitian.eigenvalues 0 = b ∧ hS.isHermitian.eigenvalues 1 = a) := by
    rcases mul_eq_zero.mp (show (hS.isHermitian.eigenvalues 0 - a) *
        (hS.isHermitian.eigenvalues 0 - b) = 0 by
        linear_combination hS.isHermitian.eigenvalues 0 * htr - hdet) with h0 | h1 <;>
      [exact Or.inl ⟨by linarith, by linarith⟩; exact Or.inr ⟨by linarith, by linarith⟩]
  have sum_two (f : ℝ → ℝ) : ∑ i : Fin 2, f (hS.isHermitian.eigenvalues i) = f a + f b := by
    rcases hev with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [Fin.sum_univ_two, h0, h1, add_comm]
  have hsum : ∑ i : Fin 2, waterFillDistortion hS.isHermitian.eigenvalues θ i = θ + b := by
    simp_rw [waterFillDistortion_apply]
    rw [sum_two (fun x ↦ min θ x), min_eq_left hta, min_eq_right hbt]
  rw [rateDistortion_multivariateGaussian_of_waterFill 0 hS.posSemidef (by linarith) hsum]
  simp_rw [waterFillDistortion_apply]
  rw [sum_two (fun x ↦ posLog (x / min θ x)), min_eq_left hta, min_eq_right hbt, div_self hb.ne',
    posLog_of_le_one (x := 1) zero_le_one le_rfl, add_zero,
    posLog_of_one_le ((one_le_div (hb.trans_le hbt)).mpr hta)]

/-- **Naive maximum-formula counterexample**: on `A = Matrix.diagonal ![-1/8, -2]`, `N = 1`,
`D = 2`, the naive truncation `max(0, R̃_{Δt}(D))` is `0` both at `Δt = 8` and at `Δt = ∞`,
whereas reverse water-filling is strictly positive at both (`= 2⁻¹ log(16/7)` at `∞`). -/
theorem prop_max_code_rate_proof_max_formula_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-(1 : ℝ) / 8, -2]
    A.IsHurwitzStable ∧ ltiInfiniteGramian A 1 = Matrix.diagonal ![4, (1 : ℝ) / 4] ∧
    ltiNoiseGramian A 1 8 =
      Matrix.diagonal ![4 * (1 - Real.exp (-2)), (1 / 4) * (1 - Real.exp (-32))] ∧
    max (0 : ℝ) (2⁻¹ * Real.log (ltiInfiniteGramian A 1).det -
      2⁻¹ * Real.log (((2 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det)) = 0 ∧
    rateDistortion (multivariateGaussian 0 (ltiInfiniteGramian A 1))
        squaredEuclideanDistortion 2 = ENNReal.ofReal (2⁻¹ * Real.log (16 / 7)) ∧
    0 < rateDistortion (multivariateGaussian 0 (ltiInfiniteGramian A 1))
        squaredEuclideanDistortion 2 ∧
    max (0 : ℝ) (2⁻¹ * Real.log (ltiNoiseGramian A 1 8).det -
      2⁻¹ * Real.log (((2 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det)) = 0 ∧
    0 < rateDistortion (multivariateGaussian 0 (ltiNoiseGramian A 1 8))
        squaredEuclideanDistortion 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-(1 : ℝ) / 8, -2]
  have hA : A.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_diagonal_iff]; intro i; fin_cases i <;> norm_num
  let Winf : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, (1 : ℝ) / 4]
  have hWinf_eq : ltiInfiniteGramian A 1 = Winf := by
    obtain ⟨_, _, huniq⟩ := existsUnique_lyapunov_solution hA 1
    exact (huniq _ (mul_ltiInfiniteGramian_add_mul_transpose_add_eq_zero hA 1)).trans
      (huniq _ (by ext i j; fin_cases i <;> fin_cases j <;> simp [A, Winf] <;> norm_num)).symm
  let a : ℝ := 4 * (1 - Real.exp (-2)); let b : ℝ := (1 / 4) * (1 - Real.exp (-32))
  have hW8_eq : ltiNoiseGramian A 1 8 = Matrix.diagonal ![a, b] := by
    rw [ltiNoiseGramian_diagonal_one _ (fun i ↦ by fin_cases i <;> norm_num)]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_); fin_cases i
    · change (Real.exp (2 * (-(1 : ℝ) / 8) * 8) - 1) / (2 * (-(1 : ℝ) / 8)) = a
      rw [show (2 : ℝ) * (-(1 : ℝ) / 8) * 8 = -2 by norm_num]; dsimp [a]; ring
    · change (Real.exp (2 * (-2) * 8) - 1) / (2 * (-2)) = b
      rw [show (2 : ℝ) * (-2) * 8 = -32 by norm_num]; dsimp [b]; ring
  have hWinf_rd : rateDistortion (multivariateGaussian 0 Winf) squaredEuclideanDistortion 2 =
      ENNReal.ofReal (2⁻¹ * Real.log (16 / 7)) := by
    have hrd := rateDistortion_diag_two_of_le (a := 4) (b := 1 / 4) (θ := 7 / 4)
      (by norm_num) (by norm_num) (by norm_num)
    rwa [show (7 / 4 : ℝ) + 1 / 4 = 2 by norm_num,
      show (4 : ℝ) / (7 / 4) = 16 / 7 by norm_num] at hrd
  have hmax_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (h0 : 0 < M.det) (h1 : M.det ≤ 1) :
      max (0 : ℝ) (2⁻¹ * Real.log M.det -
        2⁻¹ * Real.log (((2 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det)) = 0 := by
    rw [show (((2 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) = 1 by norm_num,
      Real.log_one, mul_zero, sub_zero, max_eq_left_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos h0.le h1)
  have ha3 : 3 < a := by
    have h1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hexp2 : Real.exp (-2) < 1 / 4 := by
      rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num)
        (by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith)
    dsimp [a]; linarith
  have ha4 : a < 4 := by dsimp [a]; linarith [Real.exp_pos (-2 : ℝ)]
  have hb0 : 0 < b := by
    dsimp [b]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-32 : ℝ) < 0)]
  have hb4 : b < 1 / 4 := by dsimp [b]; linarith [Real.exp_pos (-32 : ℝ)]
  have hW8_pos : 0 < rateDistortion (multivariateGaussian 0 (Matrix.diagonal ![a, b]))
      squaredEuclideanDistortion 2 := by
    have hrd := rateDistortion_diag_two_of_le hb0
      (by linarith : b ≤ 2 - b) (by linarith : 2 - b ≤ a)
    rw [show 2 - b + b = 2 by ring] at hrd; rw [hrd, ENNReal.ofReal_pos]
    exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div (by linarith : 0 < 2 - b)).mpr
      (by linarith)))
  refine ⟨hA, hWinf_eq, hW8_eq, hWinf_eq ▸ hmax_zero (by simp [Winf]) (by simp [Winf]),
    hWinf_eq ▸ hWinf_rd, hWinf_eq ▸ hWinf_rd ▸ ENNReal.ofReal_pos.mpr
      (mul_pos (by norm_num) (Real.log_pos (by norm_num))),
    hW8_eq ▸ hmax_zero
      (by simpa [Matrix.det_diagonal, Fin.prod_univ_two] using mul_pos (by linarith) hb0)
      (by simpa [Matrix.det_diagonal, Fin.prod_univ_two] using by nlinarith),
    hW8_eq ▸ hW8_pos⟩

/-- **Log-determinant derivative factor counterexample**: for `n = Fin 1`, `A = -1`, `N = 1`,
`Δt = Real.log 2`, `d/ds ((1/2) log det W(s)) = 1/3 ≠ 2/3 = tr(W⁻¹ dW/dΔt)`. -/
theorem prop_max_code_rate_logdet_deriv_factor_counterexample :
    0 < Real.log 2 ∧
    ltiNoiseGramian (-1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (Real.log 2) =
      (3 / 8 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
    HasDerivAt (fun s : ℝ ↦
        (2⁻¹ : ℝ) * Real.log (ltiNoiseGramian (-1 : Matrix (Fin 1) (Fin 1) ℝ) 1 s).det)
      (1 / 3) (Real.log 2) ∧
    ((ltiNoiseGramian (-1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (Real.log 2))⁻¹ *
      ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *
        ltiNoiseGramian (-1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (Real.log 2) +
        ltiNoiseGramian (-1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (Real.log 2) *
          (-1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ + 1)).trace = 2 / 3 ∧
    (1 / 3 : ℝ) ≠ 2 / 3 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgram (s : ℝ) : ltiNoiseGramian (-1 : Matrix (Fin 1) (Fin 1) ℝ) 1 s =
      ((1 - Real.exp (-2 * s)) / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show (-1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ (-1 : ℝ)) from by
        ext i j; fin_cases i; fin_cases j; simp,
      ltiNoiseGramian_diagonal_one _ (fun _ ↦ by norm_num)]
    ext i j; fin_cases i; fin_cases j
    simp; ring
  let W := ltiNoiseGramian (-1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (Real.log 2)
  have hW_val : W = (3 / 8 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp [W]; rw [hgram, show Real.exp (-2 * Real.log 2) = 1 / 4 from by
      rw [mul_comm (-2 : ℝ), Real.exp_mul, Real.exp_log (by norm_num)]; norm_num]; norm_num
  have htrace : (W⁻¹ * ((-1 : Matrix (Fin 1) (Fin 1) ℝ) * W +
      W * (-1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ + 1)).trace = 2 / 3 := by
    rw [hW_val, show ((3 / 8 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
        (8 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) from
      Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; norm_num)]; simp; norm_num
  have hderiv := hasDerivAt_half_log_det_ltiNoiseGramian (-1 : Matrix (Fin 1) (Fin 1) ℝ) 1
    (posDef_ltiNoiseGramian (-1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one hlog2)
  have htrace' := htrace; dsimp only [W] at htrace'; rw [htrace'] at hderiv
  exact ⟨hlog2, hW_val, hderiv.congr_deriv (by norm_num), htrace, by norm_num⟩

end ErratumPropIII2AndCorIII3

/-! ### 5. Contraction Loewner Bound and Worked High-Rate Counterexample -/

section ErratumSectionIVB

/-- **Contraction Loewner bound for `fig1MatrixA`**: `ltiNoiseGramian fig1MatrixA (c • 1) Δt` is
Loewner-bounded above by `(c * Δt) • 1` for all `c ≥ 0` and `Δt ≥ 0`. -/
theorem posSemidef_smul_one_sub_ltiNoiseGramian_fig1MatrixA {c Δt : ℝ} (hc : 0 ≤ c)
    (hΔt : 0 ≤ Δt) :
    ((c * Δt) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      ltiNoiseGramian fig1MatrixA (c • 1) Δt).PosSemidef := by
  have hsymm_N : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm := Matrix.isSymm_one.smul c
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun v ↦ ?_⟩
  · simpa [Matrix.IsHermitian] using
      ((Matrix.isSymm_one.smul (c * Δt)).sub (isSymm_ltiNoiseGramian fig1MatrixA hsymm_N Δt)).eq
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    open scoped Matrix.Norms.L2Operator in
    have hexp_norm (s : ℝ) (hs : 0 ≤ s) : (NormedSpace.exp (s • fig1MatrixAᵀ) *ᵥ v) ⬝ᵥ
        (NormedSpace.exp (s • fig1MatrixAᵀ) *ᵥ v) ≤ v ⬝ᵥ v := by
      let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
      let x : ℝ → Fin 2 → ℝ := fun r ↦ NormedSpace.exp (r • fig1MatrixAᵀ) *ᵥ v
      let φ : ℝ → ℝ := fun r ↦ x r ⬝ᵥ x r
      let mulV : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] (Fin 2 → ℝ) :=
        ⟨⟨⟨fun M ↦ M *ᵥ v, fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ v⟩,
          fun r M ↦ Matrix.smul_mulVec r M v⟩, continuous_id.matrix_mulVec continuous_const⟩
      have hx_deriv (r : ℝ) : HasDerivAt x (fig1MatrixAᵀ *ᵥ x r) r :=
        (mulV.hasFDerivAt.comp_hasDerivAt r
          (hasDerivAt_exp_smul_const' fig1MatrixAᵀ r)).congr_deriv
          (by simp [mulV, x, Matrix.mulVec_mulVec])
      have hφ_deriv (r : ℝ) : HasDerivAt φ (-2 * (x r 1) ^ 2) r := by
        have hxi := hasDerivAt_pi.mp (hx_deriv r)
        rw [show φ = fun s ↦ (x s 0) ^ 2 + (x s 1) ^ 2 from
          funext fun s ↦ by simp [φ, dotProduct, Fin.sum_univ_two, sq]]
        exact (((hxi 0).pow 2).add ((hxi 1).pow 2)).congr_deriv
          (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
      simpa [φ, x] using (antitone_of_deriv_nonpos (fun r ↦ (hφ_deriv r).differentiableAt)
        fun r ↦ by rw [(hφ_deriv r).deriv]; nlinarith [sq_nonneg (x r 1)]) hs
    open scoped Matrix.Norms.L2Operator in
    let g : ℝ → ℝ := fun s ↦ c * ((NormedSpace.exp (s • fig1MatrixAᵀ) *ᵥ v) ⬝ᵥ
      (NormedSpace.exp (s • fig1MatrixAᵀ) *ᵥ v))
    have hquad_eq : v ⬝ᵥ (ltiNoiseGramian fig1MatrixA (c • 1) Δt *ᵥ v) =
        ∫ s in (0 : ℝ)..Δt, g s := by
      rw [← processNoiseGramian_const_eq_ltiNoiseGramian fig1MatrixA (c • 1) 0 Δt,
        dotProduct_processNoiseGramian_mulVec continuous_const (c • 1) 0 Δt v]
      have hrev := intervalIntegral.integral_comp_sub_left g Δt (a := 0) (b := Δt)
      simp only [zero_add, sub_self, sub_zero] at hrev ⊢; rw [← hrev]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have hprop : (open scoped Matrix.Norms.Operator in
          TauCeti.linearPropagator (fun _ ↦ fig1MatrixA) Δt τ) =
          NormedSpace.exp ((Δt - τ) • fig1MatrixA) :=
        open scoped Matrix.Norms.Operator in TauCeti.linearPropagator_const fig1MatrixA Δt τ
      rw [hprop, ← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    open scoped Matrix.Norms.L2Operator in
    have hcont : Continuous g := by
      let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
      have hexp_c : Continuous fun s : ℝ ↦ NormedSpace.exp (s • fig1MatrixAᵀ) *ᵥ v :=
        (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).matrix_mulVec
          continuous_const
      exact continuous_const.mul (hexp_c.dotProduct hexp_c)
    rw [hquad_eq]
    refine (intervalIntegral.integral_mono_on hΔt (hcont.intervalIntegrable 0 Δt)
      intervalIntegrable_const fun s hs ↦ mul_le_mul_of_nonneg_left (hexp_norm s hs.1) hc).trans_eq
      ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; ring

/-- **Worked high-rate counterexample**: for `fig1MatrixA` sampled at `f_s = 100` Hz
(`Δt = 1 / 100`) with `D = 0.01`, `rateDistortionBits = 0 ≠ 2` for `N = 0.01 • 1` and `≤ 1 < 2`
even for `N = 1`, while `conicHullIncrements sunGridSourceFamily = Set.univ`. -/
theorem sec4b_worked_rate_counterexample :
    rateDistortionBits
        (multivariateGaussian 0 (ltiNoiseGramian fig1MatrixA ((1 / 100 : ℝ) • 1) (1 / 100)))
        squaredEuclideanDistortion (1 / 100) = 0 ∧
    rateDistortionBits
        (multivariateGaussian 0 (ltiNoiseGramian fig1MatrixA ((1 / 100 : ℝ) • 1) (1 / 100)))
        squaredEuclideanDistortion (1 / 100) ≠ ENNReal.ofReal 2 ∧
    rateDistortionBits (multivariateGaussian 0 (ltiNoiseGramian fig1MatrixA 1 (1 / 100)))
        squaredEuclideanDistortion (1 / 100) ≤ ENNReal.ofReal 1 ∧
    ENNReal.ofReal 1 < ENNReal.ofReal 2 ∧
    conicHullIncrements sunGridSourceFamily = Set.univ := by
  have htr_le : (ltiNoiseGramian fig1MatrixA ((1 / 100 : ℝ) • 1) (1 / 100)).trace ≤ 1 / 100 := by
    have hl := posSemidef_smul_one_sub_ltiNoiseGramian_fig1MatrixA
      (c := 1 / 100) (Δt := 1 / 100) (by norm_num) (by norm_num)
    have h0 := hl.dotProduct_mulVec_nonneg ![1, 0]; have h1 := hl.dotProduct_mulVec_nonneg ![0, 1]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h0 h1; rw [Matrix.trace_fin_two]; linarith
  have hrd_zero : rateDistortionBits
      (multivariateGaussian 0 (ltiNoiseGramian fig1MatrixA ((1 / 100 : ℝ) • 1) (1 / 100)))
      squaredEuclideanDistortion (1 / 100) = 0 := by
    rw [rateDistortionBits_def, rateDistortion_multivariateGaussian_eq_zero_of_trace_le 0
      (posSemidef_ltiNoiseGramian fig1MatrixA (Matrix.PosDef.one.smul
        (by norm_num : (0 : ℝ) < 1 / 100)).posSemidef (by norm_num : (0 : ℝ) ≤ 1 / 100)) htr_le,
      ENNReal.zero_div]
  have hW1_psd := posSemidef_ltiNoiseGramian fig1MatrixA Matrix.PosDef.one.posSemidef
    (by norm_num : (0 : ℝ) ≤ 1 / 100)
  have hloew_1 : ((1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      ltiNoiseGramian fig1MatrixA 1 (1 / 100)).PosSemidef := by
    simpa using posSemidef_smul_one_sub_ltiNoiseGramian_fig1MatrixA
      (c := 1) (Δt := 1 / 100) zero_le_one (by norm_num)
  have hbox_pd : ((1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hbox_ev (i : Fin 2) : hbox_pd.isHermitian.eigenvalues i = 1 / 100 := by
    obtain ⟨htr, hdet⟩ := eigenvalues_fin_two_vieta hbox_pd.isHermitian
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet; norm_num at htr hdet
    have h0 : hbox_pd.isHermitian.eigenvalues 0 = 1 / 100 := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by linear_combination hbox_pd.isHermitian.eigenvalues 0 * htr - hdet))
    fin_cases i <;> [exact h0; (dsimp; linarith)]
  have hbox_rd : rateDistortionBits
      (multivariateGaussian 0 ((1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      squaredEuclideanDistortion (1 / 100) = ENNReal.ofReal 1 := by
    have hrd := rateDistortion_multivariateGaussian_of_div_le 0 hbox_pd
      (by norm_num : (0 : ℝ) < 1 / 100) fun i ↦ by rw [Fintype.card_fin, hbox_ev i]; norm_num
    rw [Fintype.card_fin, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      Real.log_pow, Nat.cast_ofNat, show (2⁻¹ : ℝ) * (2 * Real.log (1 / 100 : ℝ) -
        2 * Real.log ((1 / 100 : ℝ) / 2)) = Real.log 2 by
        rw [← mul_sub, ← Real.log_div (by norm_num) (by norm_num),
          show (1 / 100 : ℝ) / (1 / 100 / 2) = 2 by norm_num]; ring] at hrd
    rw [rateDistortionBits_def, hrd, ENNReal.div_self
      (ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))).ne' ENNReal.ofReal_ne_top,
      ENNReal.ofReal_one]
  refine ⟨hrd_zero, hrd_zero ▸ (ENNReal.ofReal_pos.mpr (by norm_num)).ne, ?_,
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num),
    conicHullIncrements_sunGridSourceFamily.1⟩
  rw [← hbox_rd, rateDistortionBits_def, rateDistortionBits_def]
  exact ENNReal.div_le_div_right
    (rateDistortion_multivariateGaussian_mono 0 0 hW1_psd hbox_pd.posSemidef hloew_1 (1 / 100)) _

end ErratumSectionIVB

end Papers.arxiv_2306_02435

end
