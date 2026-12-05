module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hudson, Xingjie Helen Li, "Dynamical
   properties of coarse-grained linear SDEs", arXiv:2302.06535v1,
   https://arxiv.org/abs/2302.06535. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2302_06535.Basic

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mean-Squared Displacement, Two-Time Autocovariances, and Short-Time Expansions

Mean-squared displacement and covariance decompositions on `EuclideanSpace ℝ κ`, finite-time
two-time Ornstein–Uhlenbeck autocovariance integrals, variation-of-constants mean ODEs, zero-initial
MSDs, stationary lag-time limits (`t → +∞`), and short-time Taylor expansions up to `O(τ ^ 3)` and
`O(τ ^ 4)` over finite index types over `ℝ` under standard Lean axioms.

## Main declarations

- `meanSqDisplacement`, `covMatrix`, `meanSqDisplacement_eq_trace_secondMoment`, `covMatrix_sub`,
  `displacement_secondMoment_eq`, `meanSqDisplacement_eq_norm_sq_add_trace_covMatrix`,
  `meanSqDisplacement_of_integral_eq_zero`, `meanSqDisplacement_const_left`,
  `meanSqDisplacement_zero_left_of_integral_eq_zero`.
- `ouTwoTimeCov`, `ouTwoTimeCov_self_eq_ouCovariance`, `ouTwoTimeCov_full_eq`,
  `ouTwoTimeCov_full_equilibrium`, `hasDerivAt_cgFullMean`, `cgFullDeterministicCov_eq`,
  `cgFullDeterministicCov_self_eq`, `trace_cgFullDeterministicCov_self_eq_cgMSDFullZero`,
  `cgFullDeterministicMSD_eq`, `tendsto_cgFullCov_atTop`, `tendsto_cgFullDeterministicCov_atTop`.
- `cgMeanApp1`, `hasDerivAt_cgMeanApp1`, `ouTwoTimeCov_app1_eq`,
  `trace_ouTwoTimeCov_app1_self_eq_cgMSDApp1`, `tendsto_ouTwoTimeCov_app1_atTop`, `cgMeanApp2`,
  `hasDerivAt_cgMeanApp2`, `ouTwoTimeCov_app2_integral_eq`, `ouTwoTimeCov_app2_eq`,
  `trace_ouTwoTimeCov_app2_self_eq_cgMSDApp2`, `tendsto_ouTwoTimeCov_app2_atTop`.
- `exp_neg_smul_taylor_order2`, `exp_neg_smul_taylor_order3`, `cgAutocov*_shortTime*_isBigO`,
  `cgAutocovApp1_sub_cgAutocovFull_isBigO`, `cgAutocovApp2_sub_cgAutocovFull_isBigO`.

## Source correspondence

Corresponds to `LinearCG_MMS_accepted.tex`:
- Section 2.1 (`\eqref{eq:fullautocov}`), Section 4.2 (`\label{sec:MSD}`, `\eqref{MSE_def}`),
  Section 4.3 (`\eqref{covLag_full}`), Section 4.4 (`\eqref{Approx_eq1}`, `\eqref{Approx_eq3'}`,
  `\eqref{covLag_App1}`, `\eqref{covLag_App2}`, Table 1 `\label{tab:summary}`), and Section 4.6
  (`\eqref{eq:short_time}`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2302_06535
open Asymptotics Filter MeasureTheory Matrix Topology
open scoped InnerProductSpace MatrixOrder

section OperatorTaylor

private lemma norm_entry_le_linftyOp {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (i j : n) :
    |A i j| ≤ @norm (Matrix n n ℝ) Matrix.linftyOpNormedRing.toNorm A := by
  open scoped Matrix.Norms.Operator in rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A i j‖₊ ≤ ∑ k : n, ‖A i k‖₊ :=
    Finset.single_le_sum (f := fun k ↦ ‖A i k‖₊) (fun _ _ ↦ by positivity) (Finset.mem_univ j)
  have h2 : (∑ k : n, ‖A i k‖₊) ≤ Finset.univ.sup fun r ↦ ∑ k : n, ‖A r k‖₊ :=
    Finset.le_sup (f := fun r ↦ ∑ k : n, ‖A r k‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

private lemma exp_neg_smul_taylor_entry_bound {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝 0, ∀ i j : n,
      |(NormedSpace.exp ((-τ) • M) -
        ∑ j ∈ Finset.range k, (((-1 : ℝ) ^ j / (j.factorial : ℝ)) * τ ^ j) • (M ^ j)) i j| ≤
        C * ‖τ ^ k‖ := by
  let : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedAlgebra
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  have h0 := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ)
    (𝔸 := Matrix n n ℝ)).isBigO_sub_partialSum_pow k
  have htend : Tendsto (fun τ : ℝ ↦ (-τ) • M) (𝓝 0) (𝓝 (0 : Matrix n n ℝ)) :=
    (continuous_neg.smul continuous_const).tendsto' 0 0 (by simp)
  have hnorm : (fun τ : ℝ ↦ ‖(-τ) • M‖ ^ k) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ k) :=
    IsBigO.of_bound (‖M‖ ^ k) (Filter.Eventually.of_forall fun τ ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), norm_smul, norm_neg,
        Real.norm_eq_abs, mul_pow, mul_comm, Real.norm_eq_abs, abs_pow])
  have hbig : (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • M) -
      ∑ j ∈ Finset.range k, (((-1 : ℝ) ^ j / (j.factorial : ℝ)) * τ ^ j) • (M ^ j))
      =O[𝓝 0] (fun τ : ℝ ↦ τ ^ k) := by
    refine ((h0.comp_tendsto htend).congr' (Filter.Eventually.of_forall fun τ ↦ ?_)
      EventuallyEq.rfl).trans hnorm
    dsimp only [Function.comp_def, FormalMultilinearSeries.partialSum]
    rw [zero_add]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [NormedSpace.expSeries_apply_eq, smul_pow, ← neg_one_mul τ, mul_pow, smul_smul,
      div_eq_inv_mul]
    congr 1; ring
  obtain ⟨C, hCpos, hC⟩ := hbig.exists_pos
  refine ⟨C, hCpos.le, ?_⟩
  filter_upwards [hC.bound] with τ hτ i j
  exact (norm_entry_le_linftyOp _ i j).trans hτ
end OperatorTaylor

open scoped Matrix.Norms.Frobenius

/-! ### 1. Probabilistic Mean-Squared Displacement and Covariance Matrix -/

section MSDAndCovariance
/-- Mean-squared displacement `∫ ω, ‖Xₜ ω - X₀ ω‖ ^ 2 ∂P` in `EuclideanSpace ℝ κ`. -/
def meanSqDisplacement {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (P : Measure Ω) (X₀ Xₜ : Ω → EuclideanSpace ℝ κ) : ℝ := ∫ ω, ‖Xₜ ω - X₀ ω‖ ^ 2 ∂P
/-- Function-level definitional expansion of `meanSqDisplacement`. -/
theorem meanSqDisplacement_def {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] (P : Measure Ω) :
    meanSqDisplacement (κ := κ) P = fun X₀ Xₜ ↦ ∫ ω, ‖Xₜ ω - X₀ ω‖ ^ 2 ∂P := by rfl
/-- Evaluation of `meanSqDisplacement` as a Bochner integral of squared Euclidean norm. -/
@[simp] theorem meanSqDisplacement_apply {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (P : Measure Ω) (X₀ Xₜ : Ω → EuclideanSpace ℝ κ) :
    meanSqDisplacement P X₀ Xₜ = ∫ ω, ‖Xₜ ω - X₀ ω‖ ^ 2 ∂P := by rfl
/-- Cross-covariance matrix of two `EuclideanSpace ℝ κ`-valued random vectors under `P`. -/
def covMatrix {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (P : Measure Ω) (U V : Ω → EuclideanSpace ℝ κ) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ ∫ ω, (U ω i - (∫ ω', U ω' ∂P) i) * (V ω j - (∫ ω', V ω' ∂P) j) ∂P
/-- Function-level definitional expansion of `covMatrix`. -/
theorem covMatrix_def {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] (P : Measure Ω) :
    covMatrix (κ := κ) P = fun U V ↦ Matrix.of fun i j ↦
      ∫ ω, (U ω i - (∫ ω', U ω' ∂P) i) * (V ω j - (∫ ω', V ω' ∂P) j) ∂P := by rfl
/-- Entrywise evaluation of `covMatrix`. -/
@[simp] theorem covMatrix_apply {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (P : Measure Ω) (U V : Ω → EuclideanSpace ℝ κ) (i j : κ) : covMatrix P U V i j =
      ∫ ω, (U ω i - (∫ ω', U ω' ∂P) i) * (V ω j - (∫ ω', V ω' ∂P) j) ∂P := by rfl

private lemma norm_sq_sum {κ : Type*} [Fintype κ] (x : EuclideanSpace ℝ κ) :
    ‖x‖ ^ 2 = ∑ i : κ, x i * x i := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
private lemma memLp_coord {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] {P : Measure Ω}
    {U : Ω → EuclideanSpace ℝ κ} (hU : MemLp U 2 P) (i : κ) : MemLp (fun ω ↦ U ω i) 2 P := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hU
private lemma covMatrix_eq_sub_mean_mul {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → EuclideanSpace ℝ κ}
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) (i j : κ) : covMatrix P U V i j =
      (∫ ω, U ω i * V ω j ∂P) - (∫ ω, U ω ∂P) i * (∫ ω, V ω ∂P) j := by
  have hu := memLp_coord hU i; have hv := memLp_coord hV j
  have ha : ∫ ω, U ω i ∂P = (∫ ω, U ω ∂P) i := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hU.integrable one_le_two)
  have hb : ∫ ω, V ω j ∂P = (∫ ω, V ω ∂P) j := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hV.integrable one_le_two)
  have huv := hu.integrable_mul hv; have hu1 := hu.integrable one_le_two
  have hv1 := hv.integrable one_le_two
  set a := (∫ ω, U ω ∂P) i; set b := (∫ ω, V ω ∂P) j
  have hexp : (fun ω ↦ (U ω i - a) * (V ω j - b)) =
      fun ω ↦ U ω i * V ω j - a * V ω j - U ω i * b + a * b := by ext ω; ring
  have h1 := integral_add ((huv.sub (hv1.const_mul a)).sub (hu1.mul_const b))
    (integrable_const (a * b))
  have h2 := integral_sub (huv.sub (hv1.const_mul a)) (hu1.mul_const b)
  have h3 := integral_sub huv (hv1.const_mul a)
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at h1 h2 h3
  rw [covMatrix_apply, hexp, h1, h2, h3, integral_const_mul, integral_mul_const, integral_const,
    ha, hb]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]; ring

/-- Transpose symmetry `(covMatrix P U V)ᵀ = covMatrix P V U` of cross-covariance matrices. -/
theorem transpose_covMatrix {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (P : Measure Ω) (U V : Ω → EuclideanSpace ℝ κ) : (covMatrix P U V)ᵀ = covMatrix P V U := by
  ext i j; simp only [Matrix.transpose_apply, covMatrix_apply]; congr 1; ext ω; ring
/-- Cross-covariance with a deterministic constant random vector on the left vanishes. -/
theorem covMatrix_const_left {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : EuclideanSpace ℝ κ)
    (V : Ω → EuclideanSpace ℝ κ) : covMatrix P (fun _ ↦ c) V = 0 := by
  ext i j; simp [covMatrix_apply, integral_const]
/-- Cross-covariance with a deterministic constant random vector on the right vanishes. -/
theorem covMatrix_const_right {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → EuclideanSpace ℝ κ)
    (c : EuclideanSpace ℝ κ) : covMatrix P U (fun _ ↦ c) = 0 := by
  rw [← transpose_covMatrix, covMatrix_const_left, Matrix.transpose_zero]
/-- Trace-outer-product representation of `meanSqDisplacement P X₀ Xₜ`. -/
theorem meanSqDisplacement_eq_trace_secondMoment {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} {X₀ Xₜ : Ω → EuclideanSpace ℝ κ} (hX₀ : MemLp X₀ 2 P)
    (hXₜ : MemLp Xₜ 2 P) : meanSqDisplacement P X₀ Xₜ =
      (Matrix.of fun i j ↦ ∫ ω, (Xₜ ω i - X₀ ω i) * (Xₜ ω j - X₀ ω j) ∂P).trace := by
  rw [meanSqDisplacement_apply, Matrix.trace]
  have hsum := integral_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
    ((memLp_coord hXₜ i).sub (memLp_coord hX₀ i)).integrable_mul
      ((memLp_coord hXₜ i).sub (memLp_coord hX₀ i))
  dsimp only [Pi.sub_apply, Pi.mul_apply] at hsum
  rw [show (fun ω ↦ ‖Xₜ ω - X₀ ω‖ ^ 2) =
      fun ω ↦ ∑ i : κ, (Xₜ ω i - X₀ ω i) * (Xₜ ω i - X₀ ω i) from
    funext fun ω ↦ norm_sq_sum (Xₜ ω - X₀ ω), hsum]
  simp only [Matrix.diag_apply, Matrix.of_apply]

section ProbabilityIdentities
variable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
/-- Bilinear expansion of the displacement covariance matrix `covMatrix P (Xₜ - X₀) (Xₜ - X₀)`. -/
theorem covMatrix_sub {X₀ Xₜ : Ω → EuclideanSpace ℝ κ} (hX₀ : MemLp X₀ 2 P)
    (hXₜ : MemLp Xₜ 2 P) : covMatrix P (Xₜ - X₀) (Xₜ - X₀) =
      covMatrix P Xₜ Xₜ + covMatrix P X₀ X₀ - covMatrix P X₀ Xₜ - covMatrix P Xₜ X₀ := by
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]
  have hmean_sub : ∫ ω, (Xₜ - X₀) ω ∂P = (∫ ω, Xₜ ω ∂P) - ∫ ω, X₀ ω ∂P := by
    simpa only [Pi.sub_apply] using
      integral_sub (hXₜ.integrable one_le_two) (hX₀.integrable one_le_two)
  rw [covMatrix_eq_sub_mean_mul (hXₜ.sub hX₀) (hXₜ.sub hX₀) i j,
    covMatrix_eq_sub_mean_mul hXₜ hXₜ i j, covMatrix_eq_sub_mean_mul hX₀ hX₀ i j,
    covMatrix_eq_sub_mean_mul hX₀ hXₜ i j, covMatrix_eq_sub_mean_mul hXₜ hX₀ i j, hmean_sub]
  have h1 := (memLp_coord hXₜ i).integrable_mul (memLp_coord hXₜ j)
  have h2 := (memLp_coord hX₀ i).integrable_mul (memLp_coord hX₀ j)
  have h3 := (memLp_coord hX₀ i).integrable_mul (memLp_coord hXₜ j)
  have h4 := (memLp_coord hXₜ i).integrable_mul (memLp_coord hX₀ j)
  have ha := integral_sub ((h1.add h2).sub h3) h4
  have hb := integral_sub (h1.add h2) h3; have hc := integral_add h1 h2
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at ha hb hc
  rw [show (fun ω ↦ (Xₜ - X₀) ω i * (Xₜ - X₀) ω j) = fun ω ↦
      Xₜ ω i * Xₜ ω j + X₀ ω i * X₀ ω j - X₀ ω i * Xₜ ω j - Xₜ ω i * X₀ ω j from
    funext fun ω ↦ by simp only [Pi.sub_apply, PiLp.sub_apply]; ring, ha, hb, hc]
  simp only [PiLp.sub_apply]; ring
/-- Dyadic second-moment decomposition of `Xₜ - X₀` into covariances and mean outer product. -/
theorem displacement_secondMoment_eq {X₀ Xₜ : Ω → EuclideanSpace ℝ κ} (hX₀ : MemLp X₀ 2 P)
    (hXₜ : MemLp Xₜ 2 P) :
    (Matrix.of fun i j ↦ ∫ ω, (Xₜ ω i - X₀ ω i) * (Xₜ ω j - X₀ ω j) ∂P) =
      covMatrix P Xₜ Xₜ +
        Matrix.of (fun i j ↦ (∫ ω, (Xₜ ω - X₀ ω) ∂P) i * (∫ ω, (Xₜ ω - X₀ ω) ∂P) j) +
        covMatrix P X₀ X₀ - covMatrix P X₀ Xₜ - covMatrix P Xₜ X₀ := by
  ext i j
  have hsub := congrFun (congrFun (covMatrix_sub hX₀ hXₜ) i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply] at hsub ⊢
  rw [covMatrix_eq_sub_mean_mul (hXₜ.sub hX₀) (hXₜ.sub hX₀) i j] at hsub
  simp only [Pi.sub_apply, PiLp.sub_apply] at hsub; linarith
/-- Mean-variance decomposition of the mean-squared displacement. -/
theorem meanSqDisplacement_eq_norm_sq_add_trace_covMatrix {X₀ Xₜ : Ω → EuclideanSpace ℝ κ}
    (hX₀ : MemLp X₀ 2 P) (hXₜ : MemLp Xₜ 2 P) : meanSqDisplacement P X₀ Xₜ =
      ‖∫ ω, (Xₜ ω - X₀ ω) ∂P‖ ^ 2 + (covMatrix P (Xₜ - X₀) (Xₜ - X₀)).trace := by
  rw [meanSqDisplacement_eq_trace_secondMoment hX₀ hXₜ, displacement_secondMoment_eq hX₀ hXₜ,
    covMatrix_sub hX₀ hXₜ, norm_sq_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
/-- Zero-mean specialization of `meanSqDisplacement`. -/
theorem meanSqDisplacement_of_integral_eq_zero {X₀ Xₜ : Ω → EuclideanSpace ℝ κ}
    (hX₀ : MemLp X₀ 2 P) (hXₜ : MemLp Xₜ 2 P)
    (hm₀ : ∫ ω, X₀ ω ∂P = 0) (hmₜ : ∫ ω, Xₜ ω ∂P = 0) :
    meanSqDisplacement P X₀ Xₜ = (covMatrix P (Xₜ - X₀) (Xₜ - X₀)).trace := by
  rw [meanSqDisplacement_eq_norm_sq_add_trace_covMatrix hX₀ hXₜ,
    integral_sub (hXₜ.integrable one_le_two) (hX₀.integrable one_le_two), hmₜ, hm₀]; simp
/-- Deterministic initial-state decomposition of `meanSqDisplacement`. -/
theorem meanSqDisplacement_const_left (x₀ : EuclideanSpace ℝ κ) {Xₜ : Ω → EuclideanSpace ℝ κ}
    (hXₜ : MemLp Xₜ 2 P) : meanSqDisplacement P (fun _ ↦ x₀) Xₜ =
      ‖(∫ ω, Xₜ ω ∂P) - x₀‖ ^ 2 + (covMatrix P Xₜ Xₜ).trace := by
  have hc : MemLp (fun _ : Ω ↦ x₀) 2 P := memLp_const x₀
  rw [meanSqDisplacement_eq_norm_sq_add_trace_covMatrix hc hXₜ, covMatrix_sub hc hXₜ,
    covMatrix_const_left, covMatrix_const_left, covMatrix_const_right,
    integral_sub (hXₜ.integrable one_le_two) (integrable_const x₀)]; simp
/-- Deterministic zero-initial-condition and zero-mean specialization of `meanSqDisplacement`. -/
theorem meanSqDisplacement_zero_left_of_integral_eq_zero {Xₜ : Ω → EuclideanSpace ℝ κ}
    (hXₜ : MemLp Xₜ 2 P) (hmₜ : ∫ ω, Xₜ ω ∂P = 0) :
    meanSqDisplacement P (fun _ ↦ 0) Xₜ = (covMatrix P Xₜ Xₜ).trace := by
  rw [meanSqDisplacement_const_left 0 hXₜ, hmₜ]; simp
end ProbabilityIdentities
end MSDAndCovariance

/-! ### 2. Two-Time Autocovariances, Mean ODEs, MSDs, and Stationary Lag Limits -/

section TwoTimeAutocovariance
private lemma posDef_isSymm' {n : Type*} {M : Matrix n n ℝ} (hM : M.PosDef) : M.IsSymm := by
  rw [Matrix.IsSymm]
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian
private lemma posDef_isUnit_det' {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
private lemma posDef_isHurwitzStable_neg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) : (-M).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]; intro z hz; have hneg : (-M).IsHermitian := hM.isHermitian.neg
  rw [hneg.charpoly_eq, map_prod, Finset.prod_eq_zero_iff] at hz; obtain ⟨i, _, hi⟩ := hz
  rw [show z = (hneg.eigenvalues i : ℂ) by
    simpa [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] using hi,
    Complex.ofReal_re, hneg.eigenvalues_eq, RCLike.re_to_real, Matrix.neg_mulVec, dotProduct_neg,
    neg_lt_zero]
  simpa only [star_trivial] using hM.dotProduct_mulVec_pos fun h0 ↦
    hneg.eigenvectorBasis.orthonormal.ne_zero i (by ext k; exact congrFun h0 k)
private lemma isHurwitzStable_neg_mul_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {B C : Matrix n n ℝ} (hB : B.PosDef) (hC : C.PosDef) : (-(B * C)).IsHurwitzStable := by
  let R := CFC.sqrt C
  have hR : R.PosDef := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).posDef_iff_isUnit.mpr
    (hC.isStrictlyPositive.isUnit_cfcSqrt C)
  have hRs : Rᵀ = R := (posDef_isSymm' hR).eq
  have hSpd : (R * B * R).PosDef := by
    nth_rw 2 [← hRs]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hB.mul_mul_conjTranspose_same (show Function.Injective R.vecMul from
        (by ext x i; rw [← Matrix.mulVec_transpose, hRs] : R.vecMul = R.mulVec) ▸
          hR.mulVec_injective)
  have hRd := posDef_isUnit_det' hR
  have hchar : (-(C * B)).charpoly = (-(R * B * R)).charpoly := by
    rw [show -(C * B) = R * (-(R * B * R)) * R⁻¹ by
        rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv R hRd, Matrix.mul_one, ← Matrix.mul_assoc,
          CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg],
      Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul R hRd, Matrix.one_mul]
  rw [show -(B * C) = (-(C * B))ᵀ by
      rw [Matrix.transpose_neg, Matrix.transpose_mul, (posDef_isSymm' hB).eq,
        (posDef_isSymm' hC).eq],
    Matrix.isHurwitzStable_transpose_iff, Matrix.isHurwitzStable_iff, hchar]
  exact Matrix.isHurwitzStable_iff.mp (posDef_isHurwitzStable_neg hSpd)
private lemma cont_exp_smul {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • M) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
private lemma hasDerivAt_exp_smul_left {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M)) (M * NormedSpace.exp (t • M)) t := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const' M t
private lemma hasDerivAt_exp_neg_smul {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • M)) (-(M * NormedSpace.exp ((-t) • M))) t :=
  ((hasDerivAt_exp_smul_left M (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)
private lemma exp_neg_inv_mul_exp_neg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) (s t : ℝ) :
    NormedSpace.exp ((-s) • M) * M⁻¹ * NormedSpace.exp ((-t) • M) =
      M⁻¹ * NormedSpace.exp ((-(s + t)) • M) := by
  have hi : NormedSpace.exp ((-s) • M) * M⁻¹ = M⁻¹ * NormedSpace.exp ((-s) • M) := by
    simpa only [Matrix.mul_one, Matrix.one_mul] using posDef_exp_smul_mul_inv_eq hM 1 (-s)
  rw [hi, Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _
    ((Commute.refl M).smul_left (-s) |>.smul_right (-t)), ← add_smul, neg_add]
private lemma tendsto_exp_neg_linear {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : (-M).IsHurwitzStable) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-(a * t + b)) • M)) atTop (𝓝 0) := by
  have hsplit : (fun t : ℝ ↦ NormedSpace.exp ((-(a * t + b)) • M)) =
      fun t : ℝ ↦ NormedSpace.exp ((a * t) • (-M)) * NormedSpace.exp ((-b) • M) := by
    ext t i j
    rw [show (-(a * t + b)) • M = (-a * t) • M + (-b) • M by rw [← add_smul]; congr 1; ring,
      Matrix.exp_add_of_commute _ _ ((Commute.refl M).smul_left (-a * t) |>.smul_right (-b)),
      show (a * t) • (-M) = (-a * t) • M by rw [smul_neg, ← neg_smul]; ring_nf]
  rw [hsplit]; simpa using (hM.tendsto_exp_smul_atTop_zero.comp
    (Filter.tendsto_id.const_mul_atTop ha)).mul tendsto_const_nhds
private def sandwichCLM {m n : Type*} [Fintype n]
    (L : Matrix m n ℝ) (R : Matrix n m ℝ) : Matrix n n ℝ →L[ℝ] Matrix m m ℝ :=
  { toFun := fun X ↦ L * X * R
    map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
    cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const }
private lemma two_mul_min_sub (t s : ℝ) : 2 * min t s - t - s = -|t - s| := by
  rcases le_total t s with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Two-time Ornstein–Uhlenbeck covariance kernel for `dX_t = M X_t dt + G dW_t`. -/
def ouTwoTimeCov {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (M : Matrix n n ℝ) (G : Matrix n m ℝ) (S₀ : Matrix n n ℝ) (t s : ℝ) : Matrix n n ℝ :=
  NormedSpace.exp (t • M) * S₀ * NormedSpace.exp (s • Mᵀ) + ∫ u in (0 : ℝ)..min t s,
    NormedSpace.exp ((t - u) • M) * (G * Gᵀ) * NormedSpace.exp ((s - u) • Mᵀ)
/-- Function-level definitional expansion of `ouTwoTimeCov`. -/
theorem ouTwoTimeCov_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (M : Matrix n n ℝ) (G : Matrix n m ℝ) (S₀ : Matrix n n ℝ) :
    ouTwoTimeCov M G S₀ = fun t s ↦ NormedSpace.exp (t • M) * S₀ * NormedSpace.exp (s • Mᵀ) +
      ∫ u in (0 : ℝ)..min t s,
        NormedSpace.exp ((t - u) • M) * (G * Gᵀ) * NormedSpace.exp ((s - u) • Mᵀ) := by rfl
/-- Evaluation of `ouTwoTimeCov` at times `(t, s)`. -/
@[simp] theorem ouTwoTimeCov_apply {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (M : Matrix n n ℝ) (G : Matrix n m ℝ) (S₀ : Matrix n n ℝ) (t s : ℝ) :
    ouTwoTimeCov M G S₀ t s = NormedSpace.exp (t • M) * S₀ * NormedSpace.exp (s • Mᵀ) +
      ∫ u in (0 : ℝ)..min t s,
        NormedSpace.exp ((t - u) • M) * (G * Gᵀ) * NormedSpace.exp ((s - u) • Mᵀ) := by rfl
/-- At equal times `s = t`, `ouTwoTimeCov M G S₀ t t` equals `Matrix.ouCovariance M G S₀ t`. -/
theorem ouTwoTimeCov_self_eq_ouCovariance {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (M : Matrix n n ℝ) (G : Matrix n m ℝ) (S₀ : Matrix n n ℝ) (t : ℝ) :
    ouTwoTimeCov M G S₀ t t = Matrix.ouCovariance M G S₀ t := by
  rw [ouTwoTimeCov_apply, min_self, Matrix.ouCovariance_def]; congr 1; ext i j
  let L : Matrix n n ℝ →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have hc1 : Continuous fun u : ℝ ↦
      NormedSpace.exp ((t - u) • M) * (G * Gᵀ) * NormedSpace.exp ((t - u) • Mᵀ) :=
    (((cont_exp_smul M).comp (continuous_const.sub continuous_id)).matrix_mul
      continuous_const).matrix_mul ((cont_exp_smul Mᵀ).comp (continuous_const.sub continuous_id))
  have hsc := intervalIntegral.integral_comp_sub_left
    (fun v : ℝ ↦ (NormedSpace.exp (v • M) * (G * Gᵀ) * NormedSpace.exp (v • Mᵀ)) i j) t
    (a := 0) (b := t)
  simp only [sub_zero, sub_self] at hsc
  exact (L.intervalIntegral_comp_comm (hc1.intervalIntegrable 0 t)).symm.trans
    (hsc.trans (Matrix.continuousControllabilityGramian_apply M G t i j).symm)

private lemma integral_two_exp_linear_eq {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.PosDef) (C : Matrix n n ℝ) (s t b : ℝ) :
    ∫ u in (0 : ℝ)..b, (2 : ℝ) • (C * NormedSpace.exp ((2 * u - s - t) • (B * C))) =
      B⁻¹ * NormedSpace.exp ((2 * b - s - t) • (B * C)) -
        B⁻¹ * NormedSpace.exp ((-(s + t)) • (B * C)) := by
  have hBd := posDef_isUnit_det' hB
  let F : ℝ → Matrix n n ℝ := fun u ↦ B⁻¹ * NormedSpace.exp ((2 * u - s - t) • (B * C))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) b, HasDerivAt F
      ((2 : ℝ) • (C * NormedSpace.exp ((2 * u - s - t) • (B * C)))) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * r - s - t) 2 u := by
      simpa using (((hasDerivAt_id u).const_mul (2 : ℝ)).sub_const s).sub_const t
    have hmul := ((sandwichCLM B⁻¹ (1 : Matrix n n ℝ)).hasFDerivAt
      (x := NormedSpace.exp ((2 * u - s - t) • (B * C)))).comp_hasDerivAt u
      ((hasDerivAt_exp_smul_left (B * C) (2 * u - s - t)).scomp u hlin)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
      simp [F, sandwichCLM])).congr_deriv ?_
    change B⁻¹ * ((2 : ℝ) • ((B * C) * NormedSpace.exp ((2 * u - s - t) • (B * C)))) * 1 = _
    rw [Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul B hBd, Matrix.one_mul]
  have hcont : Continuous fun u : ℝ ↦
      (2 : ℝ) • (C * NormedSpace.exp ((2 * u - s - t) • (B * C))) :=
    (continuous_const.matrix_mul ((cont_exp_smul (B * C)).comp (by fun_prop))).const_smul (2 : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 b)]
  simp only [F]; congr 2; rw [show (2 * (0 : ℝ) - s - t) = -(s + t) by ring]

section FullModel
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
/-- Exact two-time second-moment formula for the full linear Langevin SDE
`dq_t = -A q_t dt + √(2 β⁻¹) dw_t` with arbitrary initial second moment `M₀`. -/
theorem ouTwoTimeCov_full_eq {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (M₀ : Matrix ι ι ℝ) (t s : ℝ) :
    ouTwoTimeCov (-A) (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) M₀ t s =
      β⁻¹ • (A⁻¹ * NormedSpace.exp ((-|t - s|) • A)) +
        NormedSpace.exp ((-t) • A) * (M₀ - β⁻¹ • A⁻¹) * NormedSpace.exp ((-s) • A) := by
  have hAs : Aᵀ = A := (posDef_isSymm' hA).eq
  have hGG : (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) *
      (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ))ᵀ = (2 * β⁻¹) • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, Real.mul_self_sqrt (by positivity)]
  have hint_eq : (fun u : ℝ ↦ NormedSpace.exp ((t - u) • (-A)) *
        ((Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) *
          (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ))ᵀ) *
        NormedSpace.exp ((s - u) • (-A)ᵀ)) = fun u : ℝ ↦
      β⁻¹ • ((2 : ℝ) • ((1 : Matrix ι ι ℝ) * NormedSpace.exp ((2 * u - t - s) • (A * 1)))) := by
    ext u i j
    rw [hGG, Matrix.transpose_neg, hAs, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one,
      show (t - u) • (-A) = (u - t) • A by rw [smul_neg, ← neg_smul, neg_sub],
      show (s - u) • (-A) = (u - s) • A by rw [smul_neg, ← neg_smul, neg_sub],
      ← Matrix.exp_add_of_commute _ _ ((Commute.refl A).smul_left (u - t) |>.smul_right (u - s)),
      ← add_smul, smul_smul, mul_comm β⁻¹ 2, show u - t + (u - s) = 2 * u - t - s by ring]
  rw [ouTwoTimeCov_apply, hint_eq, Matrix.transpose_neg, hAs, smul_neg, ← neg_smul t A,
    smul_neg, ← neg_smul s A, intervalIntegral.integral_smul,
    integral_two_exp_linear_eq hA 1 t s (min t s), Matrix.mul_one, two_mul_min_sub t s,
    ← exp_neg_inv_mul_exp_neg hA t s, smul_sub, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]; abel
/-- Stationary two-time autocovariance of the full dynamics under `M₀ = β⁻¹ • A⁻¹`. -/
theorem ouTwoTimeCov_full_equilibrium {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (t s : ℝ) : ouTwoTimeCov (-A) (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) (β⁻¹ • A⁻¹) t s =
      β⁻¹ • (A⁻¹ * NormedSpace.exp ((-|t - s|) • A)) := by
  rw [ouTwoTimeCov_full_eq hβ hA (β⁻¹ • A⁻¹) t s, sub_self, Matrix.mul_zero, Matrix.zero_mul,
    add_zero]
/-- Time derivative of the projected deterministic mean `t ↦ (Φ * exp((-t) • A)) *ᵥ q₀`. -/
theorem hasDerivAt_cgFullMean (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (q₀ : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Φ * NormedSpace.exp ((-s) • A)) *ᵥ q₀)
      (-((Φ * A * NormedSpace.exp ((-t) • A)) *ᵥ q₀)) t := by
  rw [hasDerivAt_pi]; intro i
  let L : Matrix ι ι ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ ((Φ * M) *ᵥ q₀) i
      map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mulVec]
      map_smul' := fun c M ↦ by simp [Matrix.mul_smul, Matrix.smul_mulVec]
      cont := by simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]; fun_prop }
  refine ((L.hasFDerivAt (x := NormedSpace.exp ((-t) • A))).comp_hasDerivAt t
    (hasDerivAt_exp_neg_smul A t)).congr_deriv ?_
  change ((Φ * -(A * NormedSpace.exp ((-t) • A))) *ᵥ q₀) i = _
  rw [Matrix.mul_neg, Matrix.neg_mulVec, Matrix.mul_assoc]
/-- Finite-time two-time covariance of coarse-grained variables under deterministic initial
conditions (`M₀ = 0`). -/
theorem cgFullDeterministicCov_eq {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (Φ : Matrix κ ι ℝ) (s t : ℝ) :
    Φ * ouTwoTimeCov (-A) (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) 0 s t * Φᵀ =
      β⁻¹ • (Φ * A⁻¹ *
        (NormedSpace.exp ((-|s - t|) • A) - NormedSpace.exp ((-(s + t)) • A)) * Φᵀ) := by
  rw [ouTwoTimeCov_full_eq hβ hA 0 s t, zero_sub, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
    Matrix.smul_mul, exp_neg_inv_mul_exp_neg hA s t, ← sub_eq_add_neg, ← smul_sub, Matrix.mul_smul,
    Matrix.smul_mul]
  congr 1; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
/-- Equal-time covariance of coarse-grained variables under deterministic initial conditions. -/
theorem cgFullDeterministicCov_self_eq {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (Φ : Matrix κ ι ℝ) (t : ℝ) :
    Φ * ouTwoTimeCov (-A) (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) 0 t t * Φᵀ =
      β⁻¹ • (Φ * A⁻¹ * (1 - NormedSpace.exp ((-(2 * t)) • A)) * Φᵀ) := by
  rw [cgFullDeterministicCov_eq hβ hA Φ t t, sub_self, abs_zero, neg_zero, zero_smul,
    NormedSpace.exp_zero, ← two_mul]
/-- Equal-time trace of the coarse-grained deterministic-initial covariance equals
`cgMSDFullZero β A Φ t`. -/
theorem trace_cgFullDeterministicCov_self_eq_cgMSDFullZero [Fintype κ] {β : ℝ} (hβ : 0 < β)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (Φ : Matrix κ ι ℝ) (t : ℝ) :
    (Φ * ouTwoTimeCov (-A) (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) 0 t t * Φᵀ).trace =
      cgMSDFullZero β A Φ t := by
  rw [cgFullDeterministicCov_self_eq hβ hA Φ t, Matrix.trace_smul, smul_eq_mul,
    cgMSDFullZero_apply, neg_smul]
/-- Full-model mean-squared displacement formula for a deterministic initial state `q₀`. -/
theorem cgFullDeterministicMSD_eq [Fintype κ] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (Φ : Matrix κ ι ℝ) (q₀ : EuclideanSpace ℝ ι) {ξₜ : Ω → EuclideanSpace ℝ κ} (t : ℝ)
    (hξₜ : MemLp ξₜ 2 P)
    (hmean : ∫ ω, ξₜ ω ∂P = (Φ * NormedSpace.exp ((-t) • A)).toEuclideanLin q₀)
    (hcov : covMatrix P ξₜ ξₜ =
      Φ * ouTwoTimeCov (-A) (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) 0 t t * Φᵀ) :
    meanSqDisplacement P (fun _ ↦ Φ.toEuclideanLin q₀) ξₜ = cgMSDFullZero β A Φ t +
      ‖(Φ * (NormedSpace.exp ((-t) • A) - 1)).toEuclideanLin q₀‖ ^ 2 := by
  rw [meanSqDisplacement_const_left (Φ.toEuclideanLin q₀) hξₜ, hmean, hcov,
    trace_cgFullDeterministicCov_self_eq_cgMSDFullZero hβ hA Φ t,
    show (Φ * NormedSpace.exp ((-t) • A)).toEuclideanLin q₀ - Φ.toEuclideanLin q₀ =
      (Φ * (NormedSpace.exp ((-t) • A) - 1)).toEuclideanLin q₀ by
      rw [Matrix.mul_sub, Matrix.mul_one, map_sub, LinearMap.sub_apply], add_comm]
/-- Stationary lag-time convergence of the coarse-grained two-time autocovariance as `t → +∞`
for an arbitrary initial second-moment matrix `M₀`. -/
theorem tendsto_cgFullCov_atTop {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (Φ : Matrix κ ι ℝ) (M₀ : Matrix ι ι ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun t : ℝ ↦
        Φ * ouTwoTimeCov (-A) (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) M₀ (t + τ) t * Φᵀ)
      atTop (𝓝 (cgAutocovFull β A Φ τ)) := by
  have hH := posDef_isHurwitzStable_neg hA
  have h0 : Tendsto (fun t : ℝ ↦ Φ * (NormedSpace.exp ((-(t + τ)) • A) * (M₀ - β⁻¹ • A⁻¹) *
      NormedSpace.exp ((-t) • A)) * Φᵀ) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-t) • A)) atTop (𝓝 0) := by
      simpa only [one_mul, add_zero] using tendsto_exp_neg_linear hH zero_lt_one 0
    have hexpτ : Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-(t + τ)) • A)) atTop (𝓝 0) := by
      simpa only [one_mul] using tendsto_exp_neg_linear hH zero_lt_one τ
    have hmul : Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-(t + τ)) • A) * (M₀ - β⁻¹ • A⁻¹) *
        NormedSpace.exp ((-t) • A)) atTop (𝓝 0) := by
      simpa using (hexpτ.mul (tendsto_const_nhds (x := M₀ - β⁻¹ • A⁻¹))).mul hexp0
    have hcont : Continuous (fun X : Matrix ι ι ℝ ↦ Φ * X * Φᵀ) :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    simpa only [Function.comp_def, Matrix.mul_zero, Matrix.zero_mul] using
      (hcont.tendsto 0).comp hmul
  refine (by simpa using tendsto_const_nhds.add h0 : Tendsto (fun t : ℝ ↦ cgAutocovFull β A Φ τ +
    Φ * (NormedSpace.exp ((-(t + τ)) • A) * (M₀ - β⁻¹ • A⁻¹) * NormedSpace.exp ((-t) • A)) * Φᵀ)
      atTop (𝓝 (cgAutocovFull β A Φ τ))).congr' (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [ouTwoTimeCov_full_eq hβ hA M₀ (t + τ) t, add_sub_cancel_left, abs_of_nonneg hτ,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, cgAutocovFull_apply,
    ← neg_smul]; simp only [Matrix.mul_assoc]
/-- Stationary lag-time convergence of the deterministic-initial coarse-grained covariance. -/
theorem tendsto_cgFullDeterministicCov_atTop {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (Φ : Matrix κ ι ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun t : ℝ ↦
        Φ * ouTwoTimeCov (-A) (Real.sqrt (2 * β⁻¹) • (1 : Matrix ι ι ℝ)) 0 (t + τ) t * Φᵀ)
      atTop (𝓝 (cgAutocovFull β A Φ τ)) := tendsto_cgFullCov_atTop hβ hA Φ 0 hτ
end FullModel

section ApproximateModels
variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
private lemma hasDerivAt_duhamelMean (M : Matrix κ κ ℝ) (K : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ)
    (ξ₀ : κ → ℝ) (Eζ₀ : μ → ℝ) (t : ℝ) :
    let f : ℝ → κ → ℝ := fun r ↦ NormedSpace.exp ((-r) • M) *ᵥ ξ₀ +
      ∫ s in (0 : ℝ)..r, (NormedSpace.exp ((s - r) • M) * K * NormedSpace.exp ((-s) • A₁)) *ᵥ Eζ₀
    HasDerivAt f (-(M *ᵥ f t) + (K * NormedSpace.exp ((-t) • A₁)) *ᵥ Eζ₀) t := by
  intro f
  let g : ℝ → κ → ℝ := fun s ↦ (NormedSpace.exp (s • M) * K * NormedSpace.exp ((-s) • A₁)) *ᵥ Eζ₀
  have hgc : Continuous g :=
    (((cont_exp_smul M).matrix_mul continuous_const).matrix_mul
      ((cont_exp_smul A₁).comp continuous_neg)).matrix_mulVec continuous_const
  let G : ℝ → κ → ℝ := fun r ↦ ξ₀ + ∫ s in (0 : ℝ)..r, g s
  have hGd : HasDerivAt G (g t) t := ((hasDerivAt_const t ξ₀).add
    (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable 0 t)
      hgc.aestronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt)).congr_deriv
      (zero_add _)
  have hfeq : f = fun r ↦ NormedSpace.exp ((-r) • M) *ᵥ G r := by
    ext r i
    let Lr : (κ → ℝ) →L[ℝ] (κ → ℝ) := (NormedSpace.exp ((-r) • M)).mulVecLin.toContinuousLinearMap
    have hpull : NormedSpace.exp ((-r) • M) *ᵥ ∫ s in (0 : ℝ)..r, g s = ∫ s in (0 : ℝ)..r,
        (NormedSpace.exp ((s - r) • M) * K * NormedSpace.exp ((-s) • A₁)) *ᵥ Eζ₀ := by
      change Lr (∫ s in (0 : ℝ)..r, g s) = _
      rw [← Lr.intervalIntegral_comp_comm (hgc.intervalIntegrable 0 r)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      change NormedSpace.exp ((-r) • M) *ᵥ g s = _
      simp only [g, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _
        ((Commute.refl M).smul_left (-r) |>.smul_right s), show (-r) • M + s • M = (s - r) • M by
        rw [← add_smul]; congr 1; ring]
    simp only [f, G, Matrix.mulVec_add, hpull]
  have hprod : HasDerivAt (fun r ↦ NormedSpace.exp ((-r) • M) *ᵥ G r)
      ((-(M * NormedSpace.exp ((-t) • M))) *ᵥ G t + NormedSpace.exp ((-t) • M) *ᵥ g t) t := by
    rw [hasDerivAt_pi]; intro i
    have hcomp (j : κ) : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • M) i j)
        ((-(M * NormedSpace.exp ((-t) • M))) i j) t := by
      convert ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt
        (x := NormedSpace.exp ((-t) • M))).comp_hasDerivAt t (hasDerivAt_exp_neg_smul M t) <;>
        rfl
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hcomp j).mul (hasDerivAt_pi.mp hGd j)
    simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib] using
      hsum
  rw [hfeq]; refine hprod.congr_deriv ?_
  have hcan : NormedSpace.exp ((-t) • M) * NormedSpace.exp (t • M) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl M).smul_left (-t) |>.smul_right t),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  simp only [g, Matrix.neg_mulVec, Matrix.mulVec_mulVec]; congr 2
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcan, Matrix.one_mul]
private lemma tendsto_sub_exp_decay_atTop {β : ℝ} {B M : Matrix κ κ ℝ} (hM : (-M).IsHurwitzStable)
    {τ : ℝ} (target : Matrix κ κ ℝ) :
    Tendsto (fun t : ℝ ↦ target - β⁻¹ • (B⁻¹ * NormedSpace.exp ((-(2 * t + τ)) • M)))
      atTop (𝓝 target) := by
  simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := β⁻¹)).smul
    (tendsto_const_nhds.mul (tendsto_exp_neg_linear hM (by norm_num : (0 : ℝ) < 2) τ)))

/-- Expected coarse-grained trajectory for Approach 1. -/
def cgMeanApp1 (B : Matrix κ κ ℝ) (α : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ)
    (ξ₀ : κ → ℝ) (Eζ₀ : μ → ℝ) (t : ℝ) : κ → ℝ := NormedSpace.exp ((-t) • B) *ᵥ ξ₀ +
  ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((s - t) • B) * α * NormedSpace.exp ((-s) • A₁)) *ᵥ Eζ₀
/-- Function-level definitional expansion of `cgMeanApp1`. -/
theorem cgMeanApp1_def (B : Matrix κ κ ℝ) (α : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ)
    (ξ₀ : κ → ℝ) (Eζ₀ : μ → ℝ) :
    cgMeanApp1 B α A₁ ξ₀ Eζ₀ = fun t ↦ NormedSpace.exp ((-t) • B) *ᵥ ξ₀ +
      ∫ s in (0 : ℝ)..t,
        (NormedSpace.exp ((s - t) • B) * α * NormedSpace.exp ((-s) • A₁)) *ᵥ Eζ₀ := by rfl
/-- Time-`t` evaluation of `cgMeanApp1`. -/
@[simp] theorem cgMeanApp1_apply (B : Matrix κ κ ℝ) (α : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ)
    (ξ₀ : κ → ℝ) (Eζ₀ : μ → ℝ) (t : ℝ) :
    cgMeanApp1 B α A₁ ξ₀ Eζ₀ t = NormedSpace.exp ((-t) • B) *ᵥ ξ₀ +
      ∫ s in (0 : ℝ)..t,
        (NormedSpace.exp ((s - t) • B) * α * NormedSpace.exp ((-s) • A₁)) *ᵥ Eζ₀ := by rfl
/-- When `ξ₀ = 0` and `Eζ₀ = 0`, `cgMeanApp1` vanishes identically. -/
theorem cgMeanApp1_zero (B : Matrix κ κ ℝ) (α : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ)
    (t : ℝ) : cgMeanApp1 B α A₁ 0 0 t = 0 := by simp [cgMeanApp1_apply]
/-- Variation-of-constants ODE satisfied by `cgMeanApp1`. -/
theorem hasDerivAt_cgMeanApp1 (B : Matrix κ κ ℝ) (α : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ)
    (ξ₀ : κ → ℝ) (Eζ₀ : μ → ℝ) (t : ℝ) : HasDerivAt (cgMeanApp1 B α A₁ ξ₀ Eζ₀)
      (-(B *ᵥ cgMeanApp1 B α A₁ ξ₀ Eζ₀ t) + (α * NormedSpace.exp ((-t) • A₁)) *ᵥ Eζ₀) t :=
  hasDerivAt_duhamelMean B α A₁ ξ₀ Eζ₀ t
/-- Finite-time two-time covariance of Approach 1 with zero initial covariance (`S₀ = 0`). -/
theorem ouTwoTimeCov_app1_eq {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (s t : ℝ) : let B := cgEffectiveDrift A Φ
    ouTwoTimeCov (-B) (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) 0 s t = β⁻¹ •
      (B⁻¹ * NormedSpace.exp ((-|t - s|) • B) - B⁻¹ * NormedSpace.exp ((-(s + t)) • B)) := by
  intro B; have hB := posDef_cgEffectiveDrift hA hΦ
  rw [ouTwoTimeCov_full_eq hβ hB 0 s t, abs_sub_comm s t, zero_sub, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, exp_neg_inv_mul_exp_neg hB s t,
    ← sub_eq_add_neg, ← smul_sub]
/-- Equal-time trace of the Approach 1 zero-initial covariance equals `cgMSDApp1 β A Φ t`. -/
theorem trace_ouTwoTimeCov_app1_self_eq_cgMSDApp1 {β : ℝ} (hβ : 0 < β)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (t : ℝ) :
    (ouTwoTimeCov (-cgEffectiveDrift A Φ)
      (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) 0 t t).trace = cgMSDApp1 β A Φ t := by
  rw [ouTwoTimeCov_app1_eq hβ hA hΦ t t, sub_self, abs_zero, neg_zero, zero_smul,
    NormedSpace.exp_zero, ← two_mul, ← Matrix.mul_sub, Matrix.trace_smul, smul_eq_mul,
    cgMSDApp1_apply, neg_smul]
/-- Stationary lag-time convergence of Approach 1 two-time covariance to `cgAutocovApp1`. -/
theorem tendsto_ouTwoTimeCov_app1_atTop {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun t : ℝ ↦ ouTwoTimeCov (-cgEffectiveDrift A Φ)
      (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) 0 (t + τ) t)
      atTop (𝓝 (cgAutocovApp1 β A Φ τ)) := by
  refine (tendsto_sub_exp_decay_atTop (posDef_isHurwitzStable_neg (posDef_cgEffectiveDrift hA hΦ))
    (B := cgEffectiveDrift A Φ) (β := β) (τ := τ) (cgAutocovApp1 β A Φ τ)).congr'
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [ouTwoTimeCov_app1_eq hβ hA hΦ (t + τ) t,
    show |t - (t + τ)| = τ by rw [show t - (t + τ) = -τ by ring, abs_neg, abs_of_nonneg hτ],
    show t + τ + t = 2 * t + τ by ring, smul_sub, cgAutocovApp1_apply, ← neg_smul]

/-- Expected coarse-grained trajectory for Approach 2. -/
def cgMeanApp2 (C B : Matrix κ κ ℝ) (α : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ)
    (ξ₀ : κ → ℝ) (Eζ₀ : μ → ℝ) (t : ℝ) : κ → ℝ := NormedSpace.exp ((-t) • (C * B)) *ᵥ ξ₀ +
  ∫ s in (0 : ℝ)..t,
    (NormedSpace.exp ((s - t) • (C * B)) * (C * α) * NormedSpace.exp ((-s) • A₁)) *ᵥ Eζ₀
/-- Function-level definitional expansion of `cgMeanApp2`. -/
theorem cgMeanApp2_def (C B : Matrix κ κ ℝ) (α : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ)
    (ξ₀ : κ → ℝ) (Eζ₀ : μ → ℝ) :
    cgMeanApp2 C B α A₁ ξ₀ Eζ₀ = fun t ↦ NormedSpace.exp ((-t) • (C * B)) *ᵥ ξ₀ +
      ∫ s in (0 : ℝ)..t,
        (NormedSpace.exp ((s - t) • (C * B)) * (C * α) * NormedSpace.exp ((-s) • A₁)) *ᵥ Eζ₀ := by
  rfl
/-- Time-`t` evaluation of `cgMeanApp2`. -/
@[simp] theorem cgMeanApp2_apply (C B : Matrix κ κ ℝ) (α : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ)
    (ξ₀ : κ → ℝ) (Eζ₀ : μ → ℝ) (t : ℝ) :
    cgMeanApp2 C B α A₁ ξ₀ Eζ₀ t = NormedSpace.exp ((-t) • (C * B)) *ᵥ ξ₀ +
      ∫ s in (0 : ℝ)..t,
        (NormedSpace.exp ((s - t) • (C * B)) * (C * α) * NormedSpace.exp ((-s) • A₁)) *ᵥ Eζ₀ := by
  rfl
/-- When `ξ₀ = 0` and `Eζ₀ = 0`, `cgMeanApp2` vanishes identically. -/
theorem cgMeanApp2_zero (C B : Matrix κ κ ℝ) (α : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ)
    (t : ℝ) : cgMeanApp2 C B α A₁ 0 0 t = 0 := by simp [cgMeanApp2_apply]
/-- Variation-of-constants ODE satisfied by `cgMeanApp2`. -/
theorem hasDerivAt_cgMeanApp2 (C B : Matrix κ κ ℝ) (α : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ)
    (ξ₀ : κ → ℝ) (Eζ₀ : μ → ℝ) (t : ℝ) : HasDerivAt (cgMeanApp2 C B α A₁ ξ₀ Eζ₀)
      (-(C *ᵥ (B *ᵥ cgMeanApp2 C B α A₁ ξ₀ Eζ₀ t -
        (α * NormedSpace.exp ((-t) • A₁)) *ᵥ Eζ₀))) t := by
  refine (hasDerivAt_duhamelMean (C * B) (C * α) A₁ ξ₀ Eζ₀ t).congr_deriv ?_
  rw [cgMeanApp2_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, neg_sub, sub_eq_add_neg, add_comm]
/-- Integral representation of the Approach 2 two-time covariance. -/
theorem ouTwoTimeCov_app2_integral_eq {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (s t : ℝ) :
    let B := cgEffectiveDrift A Φ; let C := cgRescaling A Φ
    ouTwoTimeCov (-(C * B)) (Real.sqrt (2 * β⁻¹) • CFC.sqrt C) 0 s t = (2 * β⁻¹) •
      ∫ u in (0 : ℝ)..min s t,
        NormedSpace.exp ((u - s) • (C * B)) * C * NormedSpace.exp ((u - t) • (B * C)) := by
  intro B C; have hAs := posDef_isSymm' hA; have hCpd := posDef_cgRescaling hA hΦ
  have hRs : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian
  have hGG : (Real.sqrt (2 * β⁻¹) • CFC.sqrt C) * (Real.sqrt (2 * β⁻¹) • CFC.sqrt C)ᵀ =
      (2 * β⁻¹) • C := by
    rw [Matrix.transpose_smul, hRs, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt (by positivity), CFC.sqrt_mul_sqrt_self C hCpd.posSemidef.nonneg]
  rw [ouTwoTimeCov_apply, Matrix.mul_zero, Matrix.zero_mul, zero_add, hGG,
    ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [show (-(C * B))ᵀ = -(B * C) by
      rw [Matrix.transpose_neg, Matrix.transpose_mul, (isSymm_cgEffectiveDrift Φ hAs).eq,
        (isSymm_cgRescaling Φ hAs).eq],
    show (s - u) • (-(C * B)) = (u - s) • (C * B) by rw [smul_neg, ← neg_smul, neg_sub],
    show (t - u) • (-(B * C)) = (u - t) • (B * C) by rw [smul_neg, ← neg_smul, neg_sub],
    Matrix.mul_smul, Matrix.smul_mul]
/-- Closed-form two-time covariance of Approach 2. -/
theorem ouTwoTimeCov_app2_eq {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (s t : ℝ) :
    let B := cgEffectiveDrift A Φ; let C := cgRescaling A Φ
    ouTwoTimeCov (-(C * B)) (Real.sqrt (2 * β⁻¹) • CFC.sqrt C) 0 s t = β⁻¹ •
      (B⁻¹ * NormedSpace.exp ((-|s - t|) • (B * C)) -
        B⁻¹ * NormedSpace.exp ((-(s + t)) • (B * C))) := by
  intro B C; rw [ouTwoTimeCov_app2_integral_eq hβ hA hΦ s t]
  have hint : (fun u : ℝ ↦
      NormedSpace.exp ((u - s) • (C * B)) * C * NormedSpace.exp ((u - t) • (B * C))) =
      fun u : ℝ ↦ C * NormedSpace.exp ((2 * u - s - t) • (B * C)) := by
    ext u i j
    rw [exp_smul_mul_comm_eq B C (u - s), Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _
      ((Commute.refl (B * C)).smul_left (u - s) |>.smul_right (u - t)),
      ← add_smul, show u - s + (u - t) = 2 * u - s - t by ring]
  rw [hint, mul_comm (2 : ℝ) β⁻¹, ← smul_smul, ← intervalIntegral.integral_smul (2 : ℝ),
    integral_two_exp_linear_eq (posDef_cgEffectiveDrift hA hΦ) C s t (min s t), two_mul_min_sub]
/-- Equal-time trace of the Approach 2 zero-initial covariance equals `cgMSDApp2 β A Φ t`. -/
theorem trace_ouTwoTimeCov_app2_self_eq_cgMSDApp2 {β : ℝ} (hβ : 0 < β)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (t : ℝ) :
    (ouTwoTimeCov (-(cgRescaling A Φ * cgEffectiveDrift A Φ))
      (Real.sqrt (2 * β⁻¹) • CFC.sqrt (cgRescaling A Φ)) 0 t t).trace = cgMSDApp2 β A Φ t := by
  rw [ouTwoTimeCov_app2_eq hβ hA hΦ t t, sub_self, abs_zero, neg_zero, zero_smul,
    NormedSpace.exp_zero, ← two_mul, ← Matrix.mul_sub, Matrix.trace_smul, smul_eq_mul,
    cgMSDApp2_apply, neg_smul]
/-- Stationary lag-time convergence of Approach 2 two-time covariance to `cgAutocovApp2`. -/
theorem tendsto_ouTwoTimeCov_app2_atTop {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun t : ℝ ↦ ouTwoTimeCov (-(cgRescaling A Φ * cgEffectiveDrift A Φ))
      (Real.sqrt (2 * β⁻¹) • CFC.sqrt (cgRescaling A Φ)) 0 (t + τ) t)
      atTop (𝓝 (cgAutocovApp2 β A Φ τ)) := by
  refine (tendsto_sub_exp_decay_atTop (isHurwitzStable_neg_mul_posDef
    (posDef_cgEffectiveDrift hA hΦ) (posDef_cgRescaling hA hΦ)) (B := cgEffectiveDrift A Φ)
    (β := β) (τ := τ) (cgAutocovApp2 β A Φ τ)).congr' (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [ouTwoTimeCov_app2_eq hβ hA hΦ (t + τ) t, add_sub_cancel_left,
    abs_of_nonneg hτ, show t + τ + t = 2 * t + τ by ring, smul_sub, cgAutocovApp2_apply,
    ← neg_smul]
end ApproximateModels
end TwoTimeAutocovariance

/-! ### 3. Short-Time Taylor Expansions of Equilibrium Autocovariances -/

section ShortTimeExpansions
private lemma exp_neg_smul_taylor_isBigO {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (k : ℕ) : (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • M) -
      ∑ j ∈ Finset.range k, (((-1 : ℝ) ^ j / (j.factorial : ℝ)) * τ ^ j) • (M ^ j))
      =O[𝓝 0] (fun τ : ℝ ↦ τ ^ k) := by
  obtain ⟨C, hC0, hC⟩ := exp_neg_smul_taylor_entry_bound M k
  refine IsBigO.of_bound ((Fintype.card n : ℝ) * C) ?_
  filter_upwards [hC] with τ hτ
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC0) (norm_nonneg _), ?_⟩
  have hterm : ∀ i j : n, ‖(NormedSpace.exp ((-τ) • M) -
      ∑ j ∈ Finset.range k, (((-1 : ℝ) ^ j / (j.factorial : ℝ)) * τ ^ j) • (M ^ j)) i j‖ ^ 2 ≤
      (C * ‖τ ^ k‖) ^ 2 := fun i j ↦ by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hτ i j) 2
  calc ∑ i : n, ∑ j : n, ‖(NormedSpace.exp ((-τ) • M) -
          ∑ j ∈ Finset.range k, (((-1 : ℝ) ^ j / (j.factorial : ℝ)) * τ ^ j) • (M ^ j)) i j‖ ^ 2
      ≤ ∑ _i : n, ∑ _j : n, (C * ‖τ ^ k‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = ((Fintype.card n : ℝ) * C * ‖τ ^ k‖) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
/-- Second-order short-time Taylor remainder `O(τ ^ 3)` of `τ ↦ NormedSpace.exp ((-τ) • M)`. -/
theorem exp_neg_smul_taylor_order2 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • M) - (1 - τ • M + (τ ^ 2 / 2) • (M ^ 2)))
      =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 3) := by
  refine (exp_neg_smul_taylor_isBigO M 3).congr' (Filter.Eventually.of_forall fun τ ↦ ?_)
    EventuallyEq.rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial, Nat.cast_one,
    pow_zero, one_mul, div_one, pow_succ]
  norm_num; module
/-- Third-order short-time Taylor remainder `O(τ ^ 4)` of `τ ↦ NormedSpace.exp ((-τ) • M)`. -/
theorem exp_neg_smul_taylor_order3 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    (fun τ : ℝ ↦
        NormedSpace.exp ((-τ) • M) - (1 - τ • M + (τ ^ 2 / 2) • (M ^ 2) - (τ ^ 3 / 6) • (M ^ 3)))
      =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 4) := by
  refine (exp_neg_smul_taylor_isBigO M 4).congr' (Filter.Eventually.of_forall fun τ ↦ ?_)
    EventuallyEq.rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial, Nat.cast_one,
    pow_zero, one_mul, div_one, pow_succ]
  norm_num; module

section ShortTimeAutocov
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
private lemma cgAutocov_shortTime_order2 {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (L : Matrix m n ℝ) (R : Matrix n m ℝ) (M : Matrix n n ℝ)
    {f : ℝ → Matrix m m ℝ} {c₀ c₁ c₂ : Matrix m m ℝ}
    (hf : ∀ τ, f τ = L * NormedSpace.exp ((-τ) • M) * R)
    (h0 : L * R = c₀) (h1 : L * M * R = c₁) (h2 : L * M ^ 2 * R = c₂) :
    (fun τ : ℝ ↦ f τ - (c₀ - τ • c₁ + (τ ^ 2 / 2) • c₂)) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 3) := by
  refine (((sandwichCLM L R).isBigO_comp _ _).trans (exp_neg_smul_taylor_order2 M)).congr'
    (Filter.Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
  change L * (NormedSpace.exp ((-τ) • M) - (1 - τ • M + (τ ^ 2 / 2) • (M ^ 2))) * R =
    f τ - (c₀ - τ • c₁ + (τ ^ 2 / 2) • c₂)
  rw [hf, ← h0, ← h1, ← h2]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
private lemma cgAutocov_shortTime_order3 {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (L : Matrix m n ℝ) (R : Matrix n m ℝ) (M : Matrix n n ℝ)
    {f : ℝ → Matrix m m ℝ} {c₀ c₁ c₂ c₃ : Matrix m m ℝ}
    (hf : ∀ τ, f τ = L * NormedSpace.exp ((-τ) • M) * R)
    (h0 : L * R = c₀) (h1 : L * M * R = c₁) (h2 : L * M ^ 2 * R = c₂)
    (h3 : L * M ^ 3 * R = c₃) :
    (fun τ : ℝ ↦ f τ - (c₀ - τ • c₁ + (τ ^ 2 / 2) • c₂ - (τ ^ 3 / 6) • c₃)) =O[𝓝 0]
      (fun τ : ℝ ↦ τ ^ 4) := by
  refine (((sandwichCLM L R).isBigO_comp _ _).trans (exp_neg_smul_taylor_order3 M)).congr'
    (Filter.Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
  change L * (NormedSpace.exp ((-τ) • M) -
      (1 - τ • M + (τ ^ 2 / 2) • (M ^ 2) - (τ ^ 3 / 6) • (M ^ 3))) * R =
    f τ - (c₀ - τ • c₁ + (τ ^ 2 / 2) • c₂ - (τ ^ 3 / 6) • c₃)
  rw [hf, ← h0, ← h1, ← h2, ← h3]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
private lemma pow_isBigO_pow_nhds_zero {j k : ℕ} (hjk : j ≤ k) :
    (fun τ : ℝ ↦ τ ^ k) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ j) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with τ hτ
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, ← Nat.add_sub_of_le hjk,
    pow_add]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg τ) j)
    (pow_le_one₀ (abs_nonneg τ) (abs_le.mpr hτ))
private lemma quad_smul_isBigO {j : ℕ} (hj : j ≤ 2) (M : Matrix κ κ ℝ) :
    (fun τ : ℝ ↦ (τ ^ 2 / 2) • M) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ j) :=
  (IsBigO.of_bound (‖M‖ / 2) (Filter.Eventually.of_forall fun τ ↦ by
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)).trans (pow_isBigO_pow_nhds_zero hj)

/-- Short-time `O(τ ^ 3)` Taylor expansion of `β • cgAutocovFull β A Φ τ` as `τ → 0`. -/
theorem cgAutocovFull_shortTime_isBigO {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {Φ : Matrix κ ι ℝ} (hΦ : Φ * Φᵀ = 1) : (fun τ : ℝ ↦ β • cgAutocovFull β A Φ τ -
      ((cgEffectiveDrift A Φ)⁻¹ - τ • (1 : Matrix κ κ ℝ) + (τ ^ 2 / 2) • cgDirectDrift A Φ))
      =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 3) := by
  have hAd := posDef_isUnit_det' hA
  refine cgAutocov_shortTime_order2 (Φ * A⁻¹) Φᵀ A (fun τ ↦ by
      rw [cgAutocovFull_apply, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul, ← neg_smul])
    (inv_cgEffectiveDrift hA hΦ).symm
    (by rw [Matrix.mul_assoc Φ A⁻¹ A, Matrix.nonsing_inv_mul A hAd, Matrix.mul_one, hΦ])
    (by rw [sq, ← Matrix.mul_assoc (Φ * A⁻¹) A A, Matrix.mul_assoc Φ A⁻¹ A,
      Matrix.nonsing_inv_mul A hAd, Matrix.mul_one, cgDirectDrift_def])
/-- Third-order short-time `O(τ ^ 4)` Taylor expansion of `β • cgAutocovFull β A Φ τ`. -/
theorem cgAutocovFull_shortTime_order3_isBigO {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {Φ : Matrix κ ι ℝ} (hΦ : Φ * Φᵀ = 1) :
    (fun τ : ℝ ↦ β • cgAutocovFull β A Φ τ - ((cgEffectiveDrift A Φ)⁻¹ - τ • (1 : Matrix κ κ ℝ) +
      (τ ^ 2 / 2) • cgDirectDrift A Φ - (τ ^ 3 / 6) • (Φ * (A ^ 2) * Φᵀ)))
      =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 4) := by
  have hAd := posDef_isUnit_det' hA
  refine cgAutocov_shortTime_order3 (Φ * A⁻¹) Φᵀ A (fun τ ↦ by
      rw [cgAutocovFull_apply, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul, ← neg_smul])
    (inv_cgEffectiveDrift hA hΦ).symm
    (by rw [Matrix.mul_assoc Φ A⁻¹ A, Matrix.nonsing_inv_mul A hAd, Matrix.mul_one, hΦ])
    (by rw [sq, ← Matrix.mul_assoc (Φ * A⁻¹) A A, Matrix.mul_assoc Φ A⁻¹ A,
      Matrix.nonsing_inv_mul A hAd, Matrix.mul_one, cgDirectDrift_def])
    (by rw [pow_succ' A 2, ← Matrix.mul_assoc (Φ * A⁻¹) A (A ^ 2), Matrix.mul_assoc Φ A⁻¹ A,
      Matrix.nonsing_inv_mul A hAd, Matrix.mul_one])
/-- Short-time `O(τ ^ 3)` Taylor expansion of `β • cgAutocovApp1 β A Φ τ` as `τ → 0`. -/
theorem cgAutocovApp1_shortTime_isBigO {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {Φ : Matrix κ ι ℝ} (hΦ : Φ * Φᵀ = 1) : (fun τ : ℝ ↦ β • cgAutocovApp1 β A Φ τ -
      ((cgEffectiveDrift A Φ)⁻¹ - τ • (1 : Matrix κ κ ℝ) + (τ ^ 2 / 2) • cgEffectiveDrift A Φ))
      =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 3) := by
  let B := cgEffectiveDrift A Φ; have hBd := posDef_isUnit_det' (posDef_cgEffectiveDrift hA hΦ)
  refine cgAutocov_shortTime_order2 B⁻¹ (1 : Matrix κ κ ℝ) B (fun τ ↦ by
      rw [Matrix.mul_one, cgAutocovApp1_apply, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul,
        ← neg_smul]) (Matrix.mul_one B⁻¹) (by rw [Matrix.mul_one, Matrix.nonsing_inv_mul B hBd])
    (by rw [Matrix.mul_one, sq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hBd, Matrix.one_mul])
/-- Third-order short-time `O(τ ^ 4)` Taylor expansion of `β • cgAutocovApp1 β A Φ τ`. -/
theorem cgAutocovApp1_shortTime_order3_isBigO {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {Φ : Matrix κ ι ℝ} (hΦ : Φ * Φᵀ = 1) :
    (fun τ : ℝ ↦ β • cgAutocovApp1 β A Φ τ -
      ((cgEffectiveDrift A Φ)⁻¹ - τ • (1 : Matrix κ κ ℝ) + (τ ^ 2 / 2) • cgEffectiveDrift A Φ -
        (τ ^ 3 / 6) • (cgEffectiveDrift A Φ ^ 2))) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 4) := by
  let B := cgEffectiveDrift A Φ; have hBd := posDef_isUnit_det' (posDef_cgEffectiveDrift hA hΦ)
  refine cgAutocov_shortTime_order3 B⁻¹ (1 : Matrix κ κ ℝ) B (fun τ ↦ by
      rw [Matrix.mul_one, cgAutocovApp1_apply, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul,
        ← neg_smul]) (Matrix.mul_one B⁻¹) (by rw [Matrix.mul_one, Matrix.nonsing_inv_mul B hBd])
    (by rw [Matrix.mul_one, sq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hBd, Matrix.one_mul])
    (by rw [Matrix.mul_one, pow_succ' B 2, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hBd,
      Matrix.one_mul])
/-- Short-time `O(τ ^ 3)` Taylor expansion of `β • cgAutocovApp2 β A Φ τ` as `τ → 0`. -/
theorem cgAutocovApp2_shortTime_isBigO {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {Φ : Matrix κ ι ℝ} (hΦ : Φ * Φᵀ = 1) : (fun τ : ℝ ↦ β • cgAutocovApp2 β A Φ τ -
      ((cgEffectiveDrift A Φ)⁻¹ - τ • cgRescaling A Φ +
        (τ ^ 2 / 2) • (cgRescaling A Φ * cgEffectiveDrift A Φ * cgRescaling A Φ)))
      =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 3) := by
  let B := cgEffectiveDrift A Φ; let C := cgRescaling A Φ
  have h1 : B⁻¹ * (B * C) = C := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul B
      (posDef_isUnit_det' (posDef_cgEffectiveDrift hA hΦ)), Matrix.one_mul]
  refine cgAutocov_shortTime_order2 B⁻¹ (1 : Matrix κ κ ℝ) (B * C) (fun τ ↦ by
      rw [Matrix.mul_one, cgAutocovApp2_apply, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul,
        ← neg_smul]) (Matrix.mul_one B⁻¹) (by rw [Matrix.mul_one, h1])
    (by rw [Matrix.mul_one, sq, ← Matrix.mul_assoc B⁻¹ (B * C), h1, ← Matrix.mul_assoc])
/-- Third-order short-time `O(τ ^ 4)` Taylor expansion of `β • cgAutocovApp2 β A Φ τ`. -/
theorem cgAutocovApp2_shortTime_order3_isBigO {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {Φ : Matrix κ ι ℝ} (hΦ : Φ * Φᵀ = 1) :
    (fun τ : ℝ ↦ β • cgAutocovApp2 β A Φ τ - ((cgEffectiveDrift A Φ)⁻¹ - τ • cgRescaling A Φ +
      (τ ^ 2 / 2) • (cgRescaling A Φ * cgEffectiveDrift A Φ * cgRescaling A Φ) - (τ ^ 3 / 6) •
        (cgRescaling A Φ * cgEffectiveDrift A Φ * cgRescaling A Φ *
          cgEffectiveDrift A Φ * cgRescaling A Φ))) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 4) := by
  let B := cgEffectiveDrift A Φ; let C := cgRescaling A Φ
  have h1 : B⁻¹ * (B * C) = C := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul B
      (posDef_isUnit_det' (posDef_cgEffectiveDrift hA hΦ)), Matrix.one_mul]
  refine cgAutocov_shortTime_order3 B⁻¹ (1 : Matrix κ κ ℝ) (B * C) (fun τ ↦ by
      rw [Matrix.mul_one, cgAutocovApp2_apply, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul,
        ← neg_smul]) (Matrix.mul_one B⁻¹) (by rw [Matrix.mul_one, h1])
    (by rw [Matrix.mul_one, sq, ← Matrix.mul_assoc B⁻¹ (B * C), h1, ← Matrix.mul_assoc])
    (by rw [Matrix.mul_one, pow_succ' (B * C) 2, ← Matrix.mul_assoc B⁻¹ (B * C), h1, sq]
        simp only [C, B, Matrix.mul_assoc])
/-- Approach 1 matches the full-model equilibrium autocovariance up to `O(τ ^ 2)` as `τ → 0`. -/
theorem cgAutocovApp1_sub_cgAutocovFull_isBigO {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {Φ : Matrix κ ι ℝ} (hΦ : Φ * Φᵀ = 1) :
    (fun τ : ℝ ↦ cgAutocovApp1 β A Φ τ - cgAutocovFull β A Φ τ) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 2) := by
  have hsum := (((cgAutocovApp1_shortTime_isBigO hβ hA hΦ).sub
    (cgAutocovFull_shortTime_isBigO hβ hA hΦ)).trans (pow_isBigO_pow_nhds_zero (by omega)) |>.add
    (quad_smul_isBigO (le_refl 2) (cgEffectiveDrift A Φ - cgDirectDrift A Φ))).const_smul_left β⁻¹
  refine hsum.congr' (Filter.Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
  dsimp only [Pi.smul_apply]
  rw [show (β • cgAutocovApp1 β A Φ τ - ((cgEffectiveDrift A Φ)⁻¹ - τ • (1 : Matrix κ κ ℝ) +
      (τ ^ 2 / 2) • cgEffectiveDrift A Φ) - (β • cgAutocovFull β A Φ τ -
      ((cgEffectiveDrift A Φ)⁻¹ - τ • (1 : Matrix κ κ ℝ) + (τ ^ 2 / 2) • cgDirectDrift A Φ))) +
      (τ ^ 2 / 2) • (cgEffectiveDrift A Φ - cgDirectDrift A Φ) =
      β • (cgAutocovApp1 β A Φ τ - cgAutocovFull β A Φ τ) by rw [smul_sub, smul_sub]; abel,
    smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
/-- Approach 2 matches the full-model equilibrium autocovariance up to `O(τ)` as `τ → 0`. -/
theorem cgAutocovApp2_sub_cgAutocovFull_isBigO {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {Φ : Matrix κ ι ℝ} (hΦ : Φ * Φᵀ = 1) :
    (fun τ : ℝ ↦ cgAutocovApp2 β A Φ τ - cgAutocovFull β A Φ τ) =O[𝓝 0] (fun τ : ℝ ↦ τ) := by
  let M₁ := (1 : Matrix κ κ ℝ) - cgRescaling A Φ
  let M₂ := cgRescaling A Φ * cgEffectiveDrift A Φ * cgRescaling A Φ - cgDirectDrift A Φ
  have hlin : (fun τ : ℝ ↦ τ • M₁) =O[𝓝 0] (fun τ : ℝ ↦ τ) :=
    IsBigO.of_bound ‖M₁‖ (Filter.Eventually.of_forall fun τ ↦ by rw [norm_smul, mul_comm])
  have hquad : (fun τ : ℝ ↦ (τ ^ 2 / 2) • M₂) =O[𝓝 0] (fun τ : ℝ ↦ τ) := by
    simpa only [pow_one] using quad_smul_isBigO (by omega : 1 ≤ 2) M₂
  have h31 : (fun τ : ℝ ↦ τ ^ 3) =O[𝓝 0] (fun τ : ℝ ↦ τ) := by
    simpa only [pow_one] using pow_isBigO_pow_nhds_zero (by omega : 1 ≤ 3)
  have hsum := (((cgAutocovApp2_shortTime_isBigO hβ hA hΦ).sub
    (cgAutocovFull_shortTime_isBigO hβ hA hΦ)).trans h31 |>.add (hlin.add hquad)).const_smul_left
    β⁻¹
  refine hsum.congr' (Filter.Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
  dsimp only [Pi.smul_apply, M₁, M₂]
  rw [show (β • cgAutocovApp2 β A Φ τ - ((cgEffectiveDrift A Φ)⁻¹ - τ • cgRescaling A Φ +
      (τ ^ 2 / 2) • (cgRescaling A Φ * cgEffectiveDrift A Φ * cgRescaling A Φ)) -
      (β • cgAutocovFull β A Φ τ - ((cgEffectiveDrift A Φ)⁻¹ - τ • (1 : Matrix κ κ ℝ) +
      (τ ^ 2 / 2) • cgDirectDrift A Φ))) + (τ • ((1 : Matrix κ κ ℝ) - cgRescaling A Φ) +
      (τ ^ 2 / 2) • (cgRescaling A Φ * cgEffectiveDrift A Φ * cgRescaling A Φ -
        cgDirectDrift A Φ)) = β • (cgAutocovApp2 β A Φ τ - cgAutocovFull β A Φ τ) by
      rw [smul_sub, smul_sub, smul_sub]; abel, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
end ShortTimeAutocov
end ShortTimeExpansions
end Papers.arxiv_2302_06535
