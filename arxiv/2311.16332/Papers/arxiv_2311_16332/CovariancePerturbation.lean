module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dolgov, Dante Kalise, Luca Saluzzi,
   "Statistical Proper Orthogonal Decomposition for model reduction in feedback control",
   arXiv:2311.16332, https://arxiv.org/abs/2311.16332. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16332.Defs
public import PaperLib.Analysis.Matrix.LpPerturbation
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Integration

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Bauer–Fike Eigenvalue Perturbation and Sample Covariance Concentration (Sect. 4)

Formalizes the `1 ≤ p ≤ ∞` Bauer–Fike theorem and all trace, spectral, measurability,
independence, and covariance concentration results feeding Proposition 1 in Section 4 of
Dolgov–Kalise–Saluzzi (`arXiv:2311.16332`) inside `namespace Papers.arxiv_2311_16332`:

1. **Bauer–Fike theorem (`BFtheorem`, L505–513)**:
   `theorem_1_bauer_fike_lp_hasEigenvalue`, `theorem_1_bauer_fike_lp_mulVec`,
   `theorem_1_bauer_fike_l2`, and `theorem_1_bauer_fike_linfty`.
2. **Covariance symmetry, PSD, measurability, and L2 operator concentration**:
   `trace_eq_sum_measurableEigenvalues`, `aemeasurable_sampleCovMatrix`,
   `integrable_l2OpNorm_sampleCov_sub`, `popCovMatrix_isHermitian`, `popCovMatrix_posSemidef`,
   `sampleCovMatrix_isHermitian`, `sampleCovMatrix_posSemidef`, `indep_expected_proj_err_eq`,
   `trace_leading_eigenvectors_eq`, `canonicalLeadingEigenvectors_transpose_mul_self`,
   `mul_canonicalLeadingEigenvectors`, `measurable_canonicalLeadingEigenvectors`,
   `abs_trace_ortho_mul_le`, `weyl_abs_measurableEigenvalues_sub_le`,
   `integral_sampleCovMatrix_eq`, `variance_sampleCovMatrix_entry_le`, and
   `expected_l2OpNorm_sampleCov_sub_le`.
-/

public section

namespace Papers.arxiv_2311_16332

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix

/-! ### Section 4.1: Bauer–Fike Eigenvalue Perturbation Theorem -/

section BauerFike

/-- **Bauer–Fike eigenvalue perturbation theorem (`HasEigenvalue` form, `1 ≤ p ≤ ∞`)**:
for diagonalizable `A = V * diagonal d * V⁻¹` (`IsUnit V`) over `[RCLike 𝕜]` (`ℝ` or `ℂ`),
every eigenvalue `μ` of `A + E` satisfies `‖μ - d i‖ ≤ lpCondNumber p V * lpOpNorm p E`
for some `i : n` (L505–513). -/
theorem theorem_1_bauer_fike_lp_hasEigenvalue {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A V E : Matrix n n 𝕜} {d : n → 𝕜} (hV : IsUnit V)
    (hA : A = V * Matrix.diagonal d * V⁻¹) {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A + E)) μ) :
    ∃ i : n, ‖μ - d i‖ ≤ Matrix.lpCondNumber p V * Matrix.lpOpNorm p E :=
  Matrix.exists_norm_sub_le_lpCondNumber_mul_of_hasEigenvalue p hV hA hμ

/-- **Bauer–Fike eigenvalue perturbation theorem (`mulVec` form, `1 ≤ p ≤ ∞`)**:
if `A = V * diagonal d * V⁻¹` (`IsUnit V`) over `[RCLike 𝕜]` (`ℝ` or `ℂ`) and
`(A + E) *ᵥ x = μ • x` (`x ≠ 0`), then `‖μ - d i‖ ≤ lpCondNumber p V * lpOpNorm p E` for some
`i : n` (L505–513). -/
theorem theorem_1_bauer_fike_lp_mulVec {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A V E : Matrix n n 𝕜} {d : n → 𝕜} (hV : IsUnit V)
    (hA : A = V * Matrix.diagonal d * V⁻¹) {x : n → 𝕜} {μ : 𝕜}
    (hEx : (A + E) *ᵥ x = μ • x) (hx : x ≠ 0) :
    ∃ i : n, ‖μ - d i‖ ≤ Matrix.lpCondNumber p V * Matrix.lpOpNorm p E :=
  Matrix.exists_norm_sub_le_lpCondNumber_mul_of_mulVec_eq_smul p hV hA hEx hx

/-- **Bauer–Fike theorem (`ℓ₂` specialization)**: over `[RCLike 𝕜]` (`ℝ` or `ℂ`),
every eigenvalue `μ` of `A + E` lies within `V.l2CondNumber * ‖E‖` (`L2Operator` norm) of some
diagonal entry `d i` (L505–513). -/
theorem theorem_1_bauer_fike_l2 {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A V E : Matrix n n 𝕜} {d : n → 𝕜} (hV : IsUnit V)
    (hA : A = V * Matrix.diagonal d * V⁻¹) {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A + E)) μ) :
    ∃ i : n, ‖μ - d i‖ ≤ V.l2CondNumber * (open scoped Matrix.Norms.L2Operator in ‖E‖) := by
  have h := theorem_1_bauer_fike_lp_hasEigenvalue (2 : ℝ≥0∞) hV hA hμ
  rwa [Matrix.lpCondNumber_two_eq_l2CondNumber, Matrix.lpOpNorm_two_eq_l2OpNorm_rclike] at h

/-- **Bauer–Fike theorem (`ℓ_∞` specialization)**: over `[RCLike 𝕜]` (`ℝ` or `ℂ`),
every eigenvalue `μ` of `A + E` lies within `V.linftyCondNumber * ‖E‖` (`Operator` norm)
of some diagonal entry `d i` (L505–513). -/
theorem theorem_1_bauer_fike_linfty {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A V E : Matrix n n 𝕜} {d : n → 𝕜} (hV : IsUnit V)
    (hA : A = V * Matrix.diagonal d * V⁻¹) {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A + E)) μ) :
    ∃ i : n, ‖μ - d i‖ ≤ V.linftyCondNumber * (open scoped Matrix.Norms.Operator in ‖E‖) := by
  have h := theorem_1_bauer_fike_lp_hasEigenvalue (⊤ : ℝ≥0∞) hV hA hμ
  rwa [Matrix.lpCondNumber_top_eq_linftyCondNumber, Matrix.lpOpNorm_top_eq_linftyOpNorm_rclike] at h

end BauerFike

/-! ### Section 4.2: Measure, Projection, and Spectral Helpers -/

section PrivateHelpers

private lemma integrable_mul_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {y : Ω → EuclideanSpace ℝ (Fin d)} (hy_meas : AEMeasurable y P)
    (hy_sq : ∀ j : Fin d, Integrable (fun ω ↦ y ω j ^ 2) P) (j k : Fin d) :
    Integrable (fun ω ↦ y ω j * y ω k) P := by
  have hcoord : ∀ r : Fin d, AEStronglyMeasurable (fun ω ↦ y ω r) P := fun r ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).measurable.comp_aemeasurable
      hy_meas).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ (y ω j ^ 2 + y ω k ^ 2) / 2) P :=
    ((hy_sq j).add (hy_sq k)).div_const 2
  refine hdom.mono' ((hcoord j).mul (hcoord k)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_abs (y ω j), sq_abs (y ω k), sq_nonneg (|y ω j| - |y ω k|)]

private lemma projMatrix_sq_eq_self {d l : ℕ} {U : Matrix (Fin d) (Fin l) ℝ}
    (hUU : Uᵀ * U = 1) : projMatrix U * projMatrix U = projMatrix U := by
  rw [projMatrix_def]
  calc (U * Uᵀ) * (U * Uᵀ)
      = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * Uᵀ := by rw [hUU, Matrix.mul_one]

private lemma projMatrix_transpose {d l : ℕ} (U : Matrix (Fin d) (Fin l) ℝ) :
    (projMatrix U)ᵀ = projMatrix U := by
  rw [projMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma norm_sq_one_sub_projMatrix_mulVec {d l : ℕ} {U : Matrix (Fin d) (Fin l) ℝ}
    (hUU : Uᵀ * U = 1) (v : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 ((1 - projMatrix U) *ᵥ v.ofLp)‖ ^ 2 =
      (∑ j : Fin d, v j ^ 2) - ∑ j : Fin d, ∑ k : Fin d, projMatrix U j k * (v j * v k) := by
  have hPT : (projMatrix U)ᵀ = projMatrix U := projMatrix_transpose U
  have hPP : projMatrix U * projMatrix U = projMatrix U := projMatrix_sq_eq_self hUU
  have h1PT : (1 - projMatrix U)ᵀ = 1 - projMatrix U := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hPT]
  have h1PP : (1 - projMatrix U) * (1 - projMatrix U) = 1 - projMatrix U := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
  have hnorm_sq : ‖WithLp.toLp 2 ((1 - projMatrix U) *ᵥ v.ofLp)‖ ^ 2 =
      ((1 - projMatrix U) *ᵥ v.ofLp) ⬝ᵥ ((1 - projMatrix U) *ᵥ v.ofLp) := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sq]
  have h1PP_mv : (1 - projMatrix U) *ᵥ ((1 - projMatrix U) *ᵥ v.ofLp) =
      (1 - projMatrix U) *ᵥ v.ofLp := by
    rw [Matrix.mulVec_mulVec, h1PP]
  have hvm : ((1 - projMatrix U) *ᵥ v.ofLp) ᵥ* (1 - projMatrix U) =
      (1 - projMatrix U) *ᵥ ((1 - projMatrix U) *ᵥ v.ofLp) := by
    calc ((1 - projMatrix U) *ᵥ v.ofLp) ᵥ* (1 - projMatrix U)
        = ((1 - projMatrix U) *ᵥ v.ofLp) ᵥ* (1 - projMatrix U)ᵀ := by rw [h1PT]
      _ = (1 - projMatrix U) *ᵥ ((1 - projMatrix U) *ᵥ v.ofLp) := Matrix.vecMul_transpose _ _
  have hsym_dot : ((1 - projMatrix U) *ᵥ v.ofLp) ⬝ᵥ ((1 - projMatrix U) *ᵥ v.ofLp) =
      v.ofLp ⬝ᵥ ((1 - projMatrix U) *ᵥ ((1 - projMatrix U) *ᵥ v.ofLp)) := by
    rw [Matrix.dotProduct_mulVec, hvm, dotProduct_comm]
  rw [hnorm_sq, hsym_dot, h1PP_mv, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  have hvv : v.ofLp ⬝ᵥ v.ofLp = ∑ j : Fin d, v j ^ 2 := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sq]
  have hvPv : v.ofLp ⬝ᵥ (projMatrix U *ᵥ v.ofLp) =
      ∑ j : Fin d, ∑ k : Fin d, projMatrix U j k * (v j * v k) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hvv, hvPv]

private lemma trace_transpose_mul_eq_sum_projMatrix {d l : ℕ}
    (U : Matrix (Fin d) (Fin l) ℝ) (G : Matrix (Fin d) (Fin d) ℝ) :
    (Uᵀ * G * U).trace = ∑ j : Fin d, ∑ k : Fin d, projMatrix U j k * G j k := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    projMatrix_def]
  calc ∑ r : Fin l, ∑ k : Fin d, (∑ j : Fin d, U j r * G j k) * U k r
      = ∑ k : Fin d, ∑ r : Fin l, (∑ j : Fin d, U j r * G j k) * U k r := Finset.sum_comm
    _ = ∑ k : Fin d, ∑ r : Fin l, ∑ j : Fin d, U j r * U k r * G j k := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ k : Fin d, ∑ j : Fin d, ∑ r : Fin l, U j r * U k r * G j k := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    _ = ∑ j : Fin d, ∑ k : Fin d, (∑ r : Fin l, U j r * U k r) * G j k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_mul]

private lemma abs_projMatrix_entry_le {d l : ℕ} {U : Matrix (Fin d) (Fin l) ℝ}
    (hUU : Uᵀ * U = 1) (j k : Fin d) : |projMatrix U j k| ≤ (l : ℝ) := by
  have hcol : ∀ (a : Fin d) (r : Fin l), |U a r| ≤ 1 := by
    intro a r
    have h1 : (Uᵀ * U) r r = 1 := by rw [hUU, Matrix.one_apply_eq]
    have hsq : U a r ^ 2 ≤ ∑ i : Fin d, U i r ^ 2 :=
      Finset.single_le_sum (f := fun i ↦ U i r ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    have hsum : ∑ i : Fin d, U i r ^ 2 = 1 := by
      simpa [Matrix.mul_apply, sq] using h1
    rw [hsum] at hsq
    exact (sq_le_one_iff_abs_le_one _).mp hsq
  rw [projMatrix_def, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ r : Fin l, |U j r * Uᵀ r k|
      = ∑ r : Fin l, |U j r| * |U k r| := by
          refine Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.transpose_apply, abs_mul]
    _ ≤ ∑ _r : Fin l, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          simpa using mul_le_mul (hcol j r) (hcol k r) (abs_nonneg _) zero_le_one
    _ = (l : ℝ) := by simp

/-- Trace of a real Hermitian matrix equals the sum of its sorted measurable eigenvalues. -/
theorem trace_eq_sum_measurableEigenvalues {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.IsHermitian) : G.trace = ∑ j : Fin d, Matrix.measurableEigenvalues G j := by
  conv_lhs => rw [Matrix.eq_measurableEigenvectorMatrix_mul_diagonal_mul_transpose hG]
  rw [Matrix.trace_mul_cycle, Matrix.measurableEigenvectorMatrix_transpose_mul_self hG,
    Matrix.one_mul, Matrix.trace_diagonal]

/-- Measurability of the empirical sample covariance matrix `sampleCovMatrix N d ySample`. -/
theorem aemeasurable_sampleCovMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N d : ℕ} {ySample : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ i : Fin N, AEMeasurable (ySample i) P) :
    AEMeasurable (sampleCovMatrix N d ySample) P := by
  refine aemeasurable_pi_iff.mpr fun j ↦ aemeasurable_pi_iff.mpr fun k ↦ ?_
  have hentry : (fun ω ↦ sampleCovMatrix N d ySample ω j k) =
      fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ySample i ω j * ySample i ω k := by
    ext ω; exact sampleCovMatrix_apply N d ySample ω j k
  rw [hentry]
  refine AEMeasurable.const_mul ?_ _
  refine Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  have hcoord : ∀ r : Fin d, AEMeasurable (fun ω ↦ ySample i ω r) P := fun r ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).measurable.comp_aemeasurable (hy i)
  exact (hcoord j).mul (hcoord k)

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖M‖ ^ 2 = ∑ j : Fin d, ∑ k : Fin d, M j k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ (sq (M j k)).symm

private lemma sq_integral_le_integral_sq_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Integrable f P) (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  set m : ℝ := ∫ ω, f ω ∂P
  have hnonneg : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ f ω ^ 2 - 2 * m * f ω + m ^ 2 := by
    ext ω; ring
  have hint1 : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) P := hf2.sub (hf.const_mul (2 * m))
  rw [hsub, integral_add hint1 (integrable_const (m ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul, integral_const] at hnonneg
  simp only [probReal_univ, one_smul] at hnonneg
  change 0 ≤ (∫ ω, f ω ^ 2 ∂P) - 2 * m * m + m ^ 2 at hnonneg
  linarith

/-- First- and second-moment integrability of `‖G^* - G(ω)‖` in `L2Operator` norm. -/
theorem integrable_l2OpNorm_sampleCov_sub {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N d : ℕ}
    (y : Ω → EuclideanSpace ℝ (Fin d)) (ySample : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (hident : ∀ i : Fin N, IdentDistrib (ySample i) y P P)
    (hy_memLp : ∀ j k : Fin d, MemLp (fun ω ↦ y ω j * y ω k) 2 P) :
    Integrable (fun ω ↦ (open scoped Matrix.Norms.L2Operator in
      ‖popCovMatrix P y - sampleCovMatrix N d ySample ω‖)) P ∧
    Integrable (fun ω ↦ (open scoped Matrix.Norms.L2Operator in
      ‖popCovMatrix P y - sampleCovMatrix N d ySample ω‖) ^ 2) P := by
  have hySample_meas : ∀ i : Fin N, AEMeasurable (ySample i) P :=
    fun i ↦ (hident i).aemeasurable_fst
  have hG_aemeas : AEMeasurable (sampleCovMatrix N d ySample) P :=
    aemeasurable_sampleCovMatrix hySample_meas
  let φ : Matrix (Fin d) (Fin d) ℝ → ℝ :=
    fun M ↦ (open scoped Matrix.Norms.L2Operator in ‖popCovMatrix P y - M‖)
  have hφ_cont : Continuous φ := by
    open scoped Matrix.Norms.L2Operator in
    exact continuous_norm.comp (continuous_const.sub continuous_id)
  have hf_meas : AEStronglyMeasurable (fun ω ↦ φ (sampleCovMatrix N d ySample ω)) P :=
    (hφ_cont.measurable.comp_aemeasurable hG_aemeas).aestronglyMeasurable
  have hentry_memLp : ∀ j k : Fin d,
      MemLp (fun ω ↦ popCovMatrix P y j k - sampleCovMatrix N d ySample ω j k) 2 P := by
    intro j k
    have hcomp_memLp : ∀ i : Fin N, MemLp (fun ω ↦ ySample i ω j * ySample i ω k) 2 P := by
      intro i
      have hcoord_meas : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v j * v k) :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.mul
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable
      exact ((hident i).comp hcoord_meas).symm.memLp_snd (hy_memLp j k)
    have hsum_memLp : MemLp (fun ω ↦ ∑ i : Fin N, ySample i ω j * ySample i ω k) 2 P :=
      memLp_finsetSum Finset.univ fun i _ ↦ hcomp_memLp i
    have hG_memLp : MemLp (fun ω ↦ sampleCovMatrix N d ySample ω j k) 2 P := by
      have heq : (fun ω ↦ sampleCovMatrix N d ySample ω j k) =
          (N : ℝ)⁻¹ • fun ω ↦ ∑ i : Fin N, ySample i ω j * ySample i ω k := by
        ext ω; exact sampleCovMatrix_apply N d ySample ω j k
      rw [heq]
      exact hsum_memLp.const_smul (N : ℝ)⁻¹
    exact (memLp_const _).sub hG_memLp
  have hbound_int : Integrable (fun ω ↦ ∑ j : Fin d, ∑ k : Fin d,
      (popCovMatrix P y j k - sampleCovMatrix N d ySample ω j k) ^ 2) P := by
    refine integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ ?_
    exact (hentry_memLp j k).integrable_sq
  have hf2_int : Integrable (fun ω ↦ φ (sampleCovMatrix N d ySample ω) ^ 2) P := by
    refine hbound_int.mono' (hf_meas.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hle : φ (sampleCovMatrix N d ySample ω) ≤
        (open scoped Matrix.Norms.Frobenius in
          ‖popCovMatrix P y - sampleCovMatrix N d ySample ω‖) := by
      dsimp only [φ]
      rw [← Matrix.spectralNorm_eq_l2OpNorm]
      exact Matrix.spectralNorm_le_frobenius_norm _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnonneg : 0 ≤ φ (sampleCovMatrix N d ySample ω) := by
      open scoped Matrix.Norms.L2Operator in exact norm_nonneg _
    calc φ (sampleCovMatrix N d ySample ω) ^ 2
        ≤ (open scoped Matrix.Norms.Frobenius in
            ‖popCovMatrix P y - sampleCovMatrix N d ySample ω‖) ^ 2 :=
          pow_le_pow_left₀ hnonneg hle 2
      _ = ∑ j : Fin d, ∑ k : Fin d,
            (popCovMatrix P y j k - sampleCovMatrix N d ySample ω j k) ^ 2 :=
          frobenius_norm_sq_eq _
  have hf_memLp : MemLp (fun ω ↦ φ (sampleCovMatrix N d ySample ω)) 2 P :=
    (memLp_two_iff_integrable_sq hf_meas).mpr hf2_int
  exact ⟨hf_memLp.integrable one_le_two, hf2_int⟩

end PrivateHelpers

/-! ### Section 4.3: Covariance Matrix and Spectral Helpers for Proposition 1 -/

section Prop1Helpers

/-- The population uncentered covariance matrix `G^* = 𝔼[y yᵀ]` is Hermitian (symmetric). -/
theorem popCovMatrix_isHermitian {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (y : Ω → EuclideanSpace ℝ (Fin d)) :
    (popCovMatrix P y).IsHermitian := by
  ext j k
  simp [Matrix.conjTranspose_apply, popCovMatrix_apply, mul_comm]

/-- The population uncentered covariance matrix `G^* = 𝔼[y yᵀ]` is positive semidefinite
whenever all pairwise products `y_j y_k` are integrable. -/
theorem popCovMatrix_posSemidef {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (y : Ω → EuclideanSpace ℝ (Fin d))
    (hy : ∀ j k : Fin d, Integrable (fun ω ↦ y ω j * y ω k) P) :
    (popCovMatrix P y).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨popCovMatrix_isHermitian P y, fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ (popCovMatrix P y *ᵥ x) =
      ∫ ω, (∑ j : Fin d, x j * y ω j) ^ 2 ∂P := by
    have hsum_int : ∀ j k : Fin d, Integrable (fun ω ↦ (x j * x k) * (y ω j * y ω k)) P :=
      fun j k ↦ (hy j k).const_mul (x j * x k)
    have hterm : ∑ j : Fin d, ∑ k : Fin d, x j * (popCovMatrix P y j k * x k) =
        ∫ ω, ∑ j : Fin d, ∑ k : Fin d, (x j * x k) * (y ω j * y ω k) ∂P := by
      rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hsum_int j k]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ hsum_int j k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, popCovMatrix_apply]
      ring
    have hsq : (fun ω ↦ (∑ j : Fin d, x j * y ω j) ^ 2) =
        fun ω ↦ ∑ j : Fin d, ∑ k : Fin d, (x j * x k) * (y ω j * y ω k) := by
      ext ω
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsq, ← hterm]
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hquad]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Every empirical sample covariance matrix `G(ω)` is Hermitian (symmetric). -/
theorem sampleCovMatrix_isHermitian {Ω : Type*} (N d : ℕ)
    (ySample : Fin N → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    (sampleCovMatrix N d ySample ω).IsHermitian := by
  ext j k
  simp [Matrix.conjTranspose_apply, sampleCovMatrix_apply, mul_comm]

/-- Every empirical sample covariance matrix `G(ω)` is positive semidefinite. -/
theorem sampleCovMatrix_posSemidef {Ω : Type*} (N d : ℕ)
    (ySample : Fin N → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    (sampleCovMatrix N d ySample ω).PosSemidef := by
  rw [sampleCovMatrix_def]
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext j k
    simp [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Finset.mul_sum]
    have hsum :
        ∑ j : Fin d, ∑ k : Fin d, x j * ((∑ i : Fin N, ySample i ω j * ySample i ω k) * x k) =
          ∑ i : Fin N, (∑ j : Fin d, x j * ySample i ω j) ^ 2 := by
      calc ∑ j : Fin d, ∑ k : Fin d, x j * ((∑ i : Fin N, ySample i ω j * ySample i ω k) * x k)
          = ∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin N,
              x j * (ySample i ω j * ySample i ω k * x k) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ j : Fin d, ∑ i : Fin N, ∑ k : Fin d,
              x j * (ySample i ω j * ySample i ω k * x k) :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ i : Fin N, ∑ j : Fin d, ∑ k : Fin d,
              x j * (ySample i ω j * ySample i ω k * x k) := Finset.sum_comm
        _ = ∑ i : Fin N, (∑ j : Fin d, x j * ySample i ω j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Independence factorization of expected projection risk** (L542–550):
when `y` and `U_l` are independent with `(U_l ω)ᵀ * U_l ω = 1` a.e. and `y_j^2` integrable,
`𝔼[‖(1 - P_l) y‖_2^2] = tr(G^*) - 𝔼[tr(U_lᵀ G^* U_l)]`. -/
theorem indep_expected_proj_err_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d l : ℕ}
    (y : Ω → EuclideanSpace ℝ (Fin d)) (U_l : Ω → Matrix (Fin d) (Fin l) ℝ)
    (hyU : IndepFun y U_l P) (hU_orth : ∀ᵐ ω ∂P, (U_l ω)ᵀ * U_l ω = 1)
    (hU_meas : AEMeasurable U_l P) (hy_meas : AEMeasurable y P)
    (hy_sq : ∀ j : Fin d, Integrable (fun ω ↦ y ω j ^ 2) P) :
    ∫ ω, ‖WithLp.toLp 2 ((1 - projMatrix (U_l ω)) *ᵥ (y ω).ofLp)‖ ^ 2 ∂P =
      (popCovMatrix P y).trace - ∫ ω, ((U_l ω)ᵀ * popCovMatrix P y * U_l ω).trace ∂P := by
  have hy_prod : ∀ j k : Fin d, Integrable (fun ω ↦ y ω j * y ω k) P :=
    integrable_mul_of_integrable_sq hy_meas hy_sq
  have hP_int : ∀ j k : Fin d, Integrable (fun ω ↦ projMatrix (U_l ω) j k) P := by
    intro j k
    have hcont : Continuous (fun M : Matrix (Fin d) (Fin l) ℝ ↦ projMatrix M j k) := by
      simp only [projMatrix_def, Matrix.mul_apply, Matrix.transpose_apply]
      fun_prop
    have hmeas : AEStronglyMeasurable (fun ω ↦ projMatrix (U_l ω) j k) P :=
      (hcont.measurable.comp_aemeasurable hU_meas).aestronglyMeasurable
    refine (integrable_const (l : ℝ)).mono' hmeas ?_
    filter_upwards [hU_orth] with ω hω
    exact (Real.norm_eq_abs _).trans_le (abs_projMatrix_entry_le hω j k)
  have hindep_jk : ∀ j k : Fin d,
      IndepFun (fun ω ↦ projMatrix (U_l ω) j k) (fun ω ↦ y ω j * y ω k) P := by
    intro j k
    have hproj_meas : Measurable (fun M : Matrix (Fin d) (Fin l) ℝ ↦ projMatrix M j k) := by
      simp only [projMatrix_def, Matrix.mul_apply, Matrix.transpose_apply]
      fun_prop
    have hy_jk_meas : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v j * v k) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.mul
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable
    exact hyU.symm.comp hproj_meas hy_jk_meas
  have hprod_int : ∀ j k : Fin d,
      Integrable (fun ω ↦ projMatrix (U_l ω) j k * (y ω j * y ω k)) P :=
    fun j k ↦ (hindep_jk j k).integrable_mul (hP_int j k) (hy_prod j k)
  have hterm_eq : ∀ j k : Fin d,
      ∫ ω, projMatrix (U_l ω) j k * (y ω j * y ω k) ∂P =
        ∫ ω, projMatrix (U_l ω) j k * popCovMatrix P y j k ∂P := by
    intro j k
    rw [(hindep_jk j k).integral_fun_mul_eq_mul_integral
      (hP_int j k).aestronglyMeasurable (hy_prod j k).aestronglyMeasurable,
      ← popCovMatrix_apply P y j k, ← integral_mul_const]
  have hae_eq :
      (fun ω ↦ ‖WithLp.toLp 2 ((1 - projMatrix (U_l ω)) *ᵥ (y ω).ofLp)‖ ^ 2) =ᵐ[P]
        fun ω ↦ (∑ j : Fin d, y ω j ^ 2) -
          ∑ j : Fin d, ∑ k : Fin d, projMatrix (U_l ω) j k * (y ω j * y ω k) := by
    filter_upwards [hU_orth] with ω hω
    exact norm_sq_one_sub_projMatrix_mulVec hω (y ω)
  have hsum_sq_int : Integrable (fun ω ↦ ∑ j : Fin d, y ω j ^ 2) P :=
    integrable_finsetSum _ fun j _ ↦ hy_sq j
  have hsum_proj_int :
      Integrable (fun ω ↦ ∑ j : Fin d, ∑ k : Fin d, projMatrix (U_l ω) j k * (y ω j * y ω k)) P :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hprod_int j k
  rw [integral_congr_ae hae_eq, integral_sub hsum_sq_int hsum_proj_int]
  have htr1 : ∫ ω, ∑ j : Fin d, y ω j ^ 2 ∂P = (popCovMatrix P y).trace := by
    rw [integral_finsetSum _ fun j _ ↦ hy_sq j]
    simp only [Matrix.trace, Matrix.diag_apply, popCovMatrix_apply, sq]
  have htr2 :
      (∫ ω, ∑ j : Fin d, ∑ k : Fin d, projMatrix (U_l ω) j k * (y ω j * y ω k) ∂P) =
        ∫ ω, ((U_l ω)ᵀ * popCovMatrix P y * U_l ω).trace ∂P := by
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hprod_int j k]
    have h1 :
        (∑ j : Fin d, ∫ ω, ∑ k : Fin d, projMatrix (U_l ω) j k * (y ω j * y ω k) ∂P) =
          ∑ j : Fin d, ∫ ω, ∑ k : Fin d, projMatrix (U_l ω) j k * popCovMatrix P y j k ∂P := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ hprod_int j k,
        integral_finsetSum _ fun k _ ↦ (hP_int j k).mul_const _]
      exact Finset.sum_congr rfl fun k _ ↦ hterm_eq j k
    have h2 :
        (∑ j : Fin d, ∫ ω, ∑ k : Fin d, projMatrix (U_l ω) j k * popCovMatrix P y j k ∂P) =
          ∫ ω, ∑ j : Fin d, ∑ k : Fin d, projMatrix (U_l ω) j k * popCovMatrix P y j k ∂P := by
      rw [integral_finsetSum Finset.univ (f := fun j ω ↦
        ∑ k : Fin d, projMatrix (U_l ω) j k * popCovMatrix P y j k)
        (fun j _ ↦ integrable_finsetSum _ fun k _ ↦ (hP_int j k).mul_const _)]
    rw [h1, h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact (trace_transpose_mul_eq_sum_projMatrix (U_l ω) (popCovMatrix P y)).symm
  rw [htr1, htr2]

/-- Trace of `Uᵀ G U` for any orthonormal column eigenmatrix `U` capturing the leading `l`
eigenvalues `Matrix.measurableEigenvalues G (Fin.castLE hl k)` (L559–561).
Note this identity holds algebraically for any `G` satisfying `G * U = U * diag(...)` without
requiring `G.IsHermitian`. -/
theorem trace_leading_eigenvectors_eq {d l : ℕ} (hl : l ≤ d)
    {G : Matrix (Fin d) (Fin d) ℝ} {U : Matrix (Fin d) (Fin l) ℝ}
    (hUU : Uᵀ * U = 1)
    (hGU : G * U = U * Matrix.diagonal
      (fun k : Fin l ↦ Matrix.measurableEigenvalues G (Fin.castLE hl k))) :
    (Uᵀ * G * U).trace = ∑ j : Fin d, if j.1 < l then Matrix.measurableEigenvalues G j else 0 := by
  rw [Matrix.mul_assoc, hGU, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun k _ ↦ Fin.castLE hl k)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
    (fun k₁ _ k₂ _ h ↦ Fin.castLE_injective hl h)
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl))

/-- `canonicalLeadingEigenvectors l hl G` has orthonormal columns `(U_l)ᵀ * U_l = 1` when
`G.IsHermitian`. -/
theorem canonicalLeadingEigenvectors_transpose_mul_self {d l : ℕ} (hl : l ≤ d)
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsHermitian) :
    (canonicalLeadingEigenvectors l hl G)ᵀ * canonicalLeadingEigenvectors l hl G = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have hmem := Matrix.measurableEigenvectorMatrix_transpose_mul_self hG
  have hij := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦
    M (Fin.castLE hl i) (Fin.castLE hl j)) hmem
  simpa [Matrix.mul_apply, Matrix.one_apply, (Fin.castLE_injective hl).eq_iff] using hij

/-- `canonicalLeadingEigenvectors l hl G` satisfies `G * U_l = U_l * diag(top l eigenvalues)`
when `G.IsHermitian`. -/
theorem mul_canonicalLeadingEigenvectors {d l : ℕ} (hl : l ≤ d)
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsHermitian) :
    G * canonicalLeadingEigenvectors l hl G =
      canonicalLeadingEigenvectors l hl G *
        Matrix.diagonal (fun k : Fin l ↦ Matrix.measurableEigenvalues G (Fin.castLE hl k)) := by
  ext i k
  have hcol := congrFun (Matrix.mulVec_measurableEigenvector hG (Fin.castLE hl k)) i
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simpa [Matrix.mulVec, dotProduct, mul_comm] using hcol

/-- `canonicalLeadingEigenvectors l hl` is Borel measurable on `Matrix (Fin d) (Fin d) ℝ`. -/
@[fun_prop]
theorem measurable_canonicalLeadingEigenvectors {d l : ℕ} (hl : l ≤ d) :
    Measurable (canonicalLeadingEigenvectors l hl :
      Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin l) ℝ) := by
  rw [Matrix.measurable_iff]
  intro j k
  simp only [canonicalLeadingEigenvectors_apply]
  exact ((measurable_pi_apply (Fin.castLE hl k)).comp (measurable_pi_apply j)).comp
    Matrix.measurable_measurableEigenvectorMatrix

/-- Trace bound `|(Uᵀ * A * U).trace| ≤ l * ‖A‖` (`L2Operator` norm) for any matrix `U`
satisfying `Uᵀ * U = 1` (L570). -/
theorem abs_trace_ortho_mul_le {d l : ℕ} {U : Matrix (Fin d) (Fin l) ℝ} (hUU : Uᵀ * U = 1)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    |(Uᵀ * A * U).trace| ≤ (l : ℝ) * (open scoped Matrix.Norms.L2Operator in ‖A‖) := by
  let q : Fin l → EuclideanSpace ℝ (Fin d) := fun r ↦ WithLp.toLp 2 (fun i ↦ U i r)
  have hq_norm : ∀ r : Fin l, ‖q r‖ = 1 := fun r ↦ by
    have hsq : ‖q r‖ ^ 2 = 1 := by
      have h1 : (Uᵀ * U) r r = 1 := by rw [hUU, Matrix.one_apply_eq]
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simpa [q, Matrix.mul_apply, sq] using h1
    nlinarith [norm_nonneg (q r)]
  have hdiag_inner : ∀ r : Fin l, (Uᵀ * A * U) r r = ⟪q r, A.toEuclideanLin (q r)⟫_ℝ := fun r ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, PiLp.inner_apply, q,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial]
    calc ∑ x : Fin d, (∑ x_1 : Fin d, U x_1 r * A x_1 x) * U x r
        = ∑ x : Fin d, ∑ x_1 : Fin d, U x_1 r * A x_1 x * U x r := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_mul _ _ _
      _ = ∑ x_1 : Fin d, ∑ x : Fin d, U x_1 r * A x_1 x * U x r := Finset.sum_comm
      _ = ∑ x : Fin d, (∑ x_1 : Fin d, A x x_1 * U x_1 r) * U x r := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x_1 _ ↦ by ring
  have hdiag_le : ∀ r : Fin l,
      |(Uᵀ * A * U) r r| ≤ (open scoped Matrix.Norms.L2Operator in ‖A‖) := fun r ↦ by
    rw [hdiag_inner r]
    have hcs := abs_real_inner_le_norm (q r) (A.toEuclideanLin (q r))
    have hop : ‖A.toEuclideanLin (q r)‖ ≤
        (open scoped Matrix.Norms.L2Operator in ‖A‖) * ‖q r‖ := by
      rw [← Matrix.lpOpNorm_two_eq_l2OpNorm_rclike]
      exact Matrix.norm_toLp_mulVec_le_lpOpNorm 2 A (q r)
    calc |⟪q r, A.toEuclideanLin (q r)⟫_ℝ|
        ≤ ‖q r‖ * ‖A.toEuclideanLin (q r)‖ := hcs
      _ ≤ ‖q r‖ * ((open scoped Matrix.Norms.L2Operator in ‖A‖) * ‖q r‖) :=
          mul_le_mul_of_nonneg_left hop (norm_nonneg _)
      _ = (open scoped Matrix.Norms.L2Operator in ‖A‖) := by rw [hq_norm r]; ring
  rw [Matrix.trace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ r : Fin l, |(Uᵀ * A * U) r r|
      ≤ ∑ _r : Fin l, (open scoped Matrix.Norms.L2Operator in ‖A‖) :=
        Finset.sum_le_sum fun r _ ↦ hdiag_le r
    _ = (l : ℝ) * (open scoped Matrix.Norms.L2Operator in ‖A‖) := by simp

/-- **Weyl's perturbation inequality for sorted eigenvalues**: for Hermitian real matrices
`A, B : Matrix (Fin d) (Fin d) ℝ` and any sorted index `j : Fin d`,
`|measurableEigenvalues A j - measurableEigenvalues B j| ≤ ‖A - B‖` (`L2Operator` norm).
Unlike Bauer–Fike, which matches each perturbed eigenvalue to *some* unperturbed eigenvalue
without preserving descending-order alignment across summed subsets, Weyl's Courant–Fischer
bound controls every index `j` individually. -/
theorem weyl_abs_measurableEigenvalues_sub_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (j : Fin d) :
    |Matrix.measurableEigenvalues A j - Matrix.measurableEigenvalues B j| ≤
      (open scoped Matrix.Norms.L2Operator in ‖A - B‖) := by
  rw [Matrix.measurableEigenvalues_eq hA j, Matrix.measurableEigenvalues_eq hB j]
  exact hA.abs_eigenvalues₀_sub_le_norm hB (Fin.cast (Fintype.card_fin d).symm j)

/-- Unbiasedness of the empirical sample covariance matrix for identically distributed samples
(`N > 0`): `𝔼[G_{j,k}] = G^*_{j,k}` (L579). -/
theorem integral_sampleCovMatrix_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N d : ℕ} (hN : 0 < N)
    (y : Ω → EuclideanSpace ℝ (Fin d)) (ySample : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (hident : ∀ i : Fin N, IdentDistrib (ySample i) y P P)
    (hy_int : ∀ j k : Fin d, Integrable (fun ω ↦ y ω j * y ω k) P) (j k : Fin d) :
    ∫ ω, sampleCovMatrix N d ySample ω j k ∂P = popCovMatrix P y j k := by
  have hcoord_meas : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v j * v k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.mul
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable
  have hcomp_ident : ∀ i : Fin N,
      IdentDistrib (fun ω ↦ ySample i ω j * ySample i ω k) (fun ω ↦ y ω j * y ω k) P P :=
    fun i ↦ (hident i).comp hcoord_meas
  have hint : ∀ i : Fin N, Integrable (fun ω ↦ ySample i ω j * ySample i ω k) P :=
    fun i ↦ (hcomp_ident i).symm.integrable_snd (hy_int j k)
  simp_rw [sampleCovMatrix_apply]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
  have heq : ∀ i : Fin N,
      ∫ ω, ySample i ω j * ySample i ω k ∂P = popCovMatrix P y j k := fun i ↦ by
    rw [(hcomp_ident i).integral_eq, popCovMatrix_apply]
  simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN_ne]

/-- Entrywise variance bound `Var[G_{j,k}] ≤ C^2 / N` for pairwise independent, identically
distributed samples with `√(Var[y_j y_k]) ≤ C` and `0 < N` (L583–584). -/
theorem variance_sampleCovMatrix_entry_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N d : ℕ} (hN : 0 < N)
    (y : Ω → EuclideanSpace ℝ (Fin d)) (ySample : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (C : ℝ) (hindep : Pairwise fun a b ↦ IndepFun (ySample a) (ySample b) P)
    (hident : ∀ i : Fin N, IdentDistrib (ySample i) y P P)
    (hy_memLp : ∀ j k : Fin d, MemLp (fun ω ↦ y ω j * y ω k) 2 P)
    (hvar : ∀ j k : Fin d, Real.sqrt (ProbabilityTheory.variance (fun ω ↦ y ω j * y ω k) P) ≤ C)
    (j k : Fin d) :
    ProbabilityTheory.variance (fun ω ↦ sampleCovMatrix N d ySample ω j k) P ≤ C ^ 2 / N := by
  have hcoord_meas : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v j * v k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.mul
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable
  have hcomp_ident : ∀ i : Fin N,
      IdentDistrib (fun ω ↦ ySample i ω j * ySample i ω k) (fun ω ↦ y ω j * y ω k) P P :=
    fun i ↦ (hident i).comp hcoord_meas
  have hcomp_memLp : ∀ i : Fin N, MemLp (fun ω ↦ ySample i ω j * ySample i ω k) 2 P :=
    fun i ↦ (hcomp_ident i).symm.memLp_snd (hy_memLp j k)
  have hcomp_indep : Set.Pairwise ↑(Finset.univ : Finset (Fin N)) fun a b ↦
      IndepFun (fun ω ↦ ySample a ω j * ySample a ω k)
        (fun ω ↦ ySample b ω j * ySample b ω k) P :=
    fun a _ b _ hab ↦ (hindep hab).comp hcoord_meas hcoord_meas
  have hfun_eq : (fun ω ↦ ∑ i : Fin N, ySample i ω j * ySample i ω k) =
      ∑ i ∈ Finset.univ, fun ω ↦ ySample i ω j * ySample i ω k := by
    ext ω; simp
  have hvar_sum :
      ProbabilityTheory.variance (fun ω ↦ ∑ i : Fin N, ySample i ω j * ySample i ω k) P =
        ∑ i : Fin N, ProbabilityTheory.variance (fun ω ↦ ySample i ω j * ySample i ω k) P := by
    rw [hfun_eq]
    exact IndepFun.variance_sum (s := Finset.univ) (fun i _ ↦ hcomp_memLp i) hcomp_indep
  have hvar_eq : ∀ i : Fin N,
      ProbabilityTheory.variance (fun ω ↦ ySample i ω j * ySample i ω k) P =
        ProbabilityTheory.variance (fun ω ↦ y ω j * y ω k) P :=
    fun i ↦ (hcomp_ident i).variance_eq
  have hvar_le : ProbabilityTheory.variance (fun ω ↦ y ω j * y ω k) P ≤ C ^ 2 := by
    have hnonneg : 0 ≤ ProbabilityTheory.variance (fun ω ↦ y ω j * y ω k) P :=
      variance_nonneg _ _
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hvar j k) 2
    rwa [Real.sq_sqrt hnonneg] at hsq
  simp_rw [sampleCovMatrix_apply]
  rw [variance_const_mul, hvar_sum]
  simp_rw [hvar_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * ProbabilityTheory.variance (fun ω ↦ y ω j * y ω k) P)
      ≤ ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * C ^ 2) := by gcongr
    _ = C ^ 2 / N := by field_simp [hN_pos.ne']

/-- **Expected operator-norm sample covariance concentration** (L575–586):
via Jensen's inequality `(𝔼[‖G^* - G‖_2])^2 ≤ 𝔼[‖G^* - G‖_2^2] ≤ 𝔼[‖G^* - G‖_F^2]` and
`Var[G_{j,k}] ≤ C^2 / N`, we have `𝔼[‖G^* - G‖_2] ≤ d C / √N`. -/
theorem expected_l2OpNorm_sampleCov_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N d : ℕ} (hN : 0 < N)
    (y : Ω → EuclideanSpace ℝ (Fin d)) (ySample : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (C : ℝ) (hindep : Pairwise fun a b ↦ IndepFun (ySample a) (ySample b) P)
    (hident : ∀ i : Fin N, IdentDistrib (ySample i) y P P)
    (hy_memLp : ∀ j k : Fin d, MemLp (fun ω ↦ y ω j * y ω k) 2 P)
    (hvar : ∀ j k : Fin d, Real.sqrt (ProbabilityTheory.variance (fun ω ↦ y ω j * y ω k) P) ≤ C) :
    ∫ ω, (open scoped Matrix.Norms.L2Operator in
      ‖popCovMatrix P y - sampleCovMatrix N d ySample ω‖) ∂P ≤ (d : ℝ) * C / Real.sqrt N := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : ∀ ω : Ω, popCovMatrix P y - sampleCovMatrix N 0 ySample ω = 0 := fun ω ↦ by
      ext j; exact Fin.elim0 j
    open scoped Matrix.Norms.L2Operator in simp [hzero]
  have hC : 0 ≤ C := (Real.sqrt_nonneg _).trans (hvar ⟨0, hd⟩ ⟨0, hd⟩)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  obtain ⟨hf_int, hf2_int⟩ := integrable_l2OpNorm_sampleCov_sub P y ySample hident hy_memLp
  have hy_int : ∀ j k : Fin d, Integrable (fun ω ↦ y ω j * y ω k) P :=
    fun j k ↦ (hy_memLp j k).integrable one_le_two
  have hySample_meas : ∀ i : Fin N, AEMeasurable (ySample i) P :=
    fun i ↦ (hident i).aemeasurable_fst
  have hG_aemeas : AEMeasurable (sampleCovMatrix N d ySample) P :=
    aemeasurable_sampleCovMatrix hySample_meas
  have hsq_le_frob : ∀ ω : Ω,
      (open scoped Matrix.Norms.L2Operator in
        ‖popCovMatrix P y - sampleCovMatrix N d ySample ω‖) ^ 2 ≤
      ∑ j : Fin d, ∑ k : Fin d,
        (sampleCovMatrix N d ySample ω j k - popCovMatrix P y j k) ^ 2 := fun ω ↦ by
    have hle : (open scoped Matrix.Norms.L2Operator in
        ‖popCovMatrix P y - sampleCovMatrix N d ySample ω‖) ≤
        (open scoped Matrix.Norms.Frobenius in
          ‖popCovMatrix P y - sampleCovMatrix N d ySample ω‖) := by
      rw [← Matrix.spectralNorm_eq_l2OpNorm]
      exact Matrix.spectralNorm_le_frobenius_norm _
    have hnonneg : 0 ≤ (open scoped Matrix.Norms.L2Operator in
        ‖popCovMatrix P y - sampleCovMatrix N d ySample ω‖) := by
      open scoped Matrix.Norms.L2Operator in exact norm_nonneg _
    have h1 := (pow_le_pow_left₀ hnonneg hle 2).trans_eq (frobenius_norm_sq_eq _)
    refine h1.trans_eq ?_
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.sub_apply]; ring
  have hG_entry_sq_int : ∀ j k : Fin d,
      Integrable (fun ω ↦ (sampleCovMatrix N d ySample ω j k - popCovMatrix P y j k) ^ 2) P := by
    intro j k
    have hG_memLp : MemLp (fun ω ↦ sampleCovMatrix N d ySample ω j k) 2 P := by
      have hcoord_meas : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v j * v k) :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.mul
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable
      have hsum_memLp : MemLp (fun ω ↦ ∑ i : Fin N, ySample i ω j * ySample i ω k) 2 P :=
        memLp_finsetSum Finset.univ fun i _ ↦
          ((hident i).comp hcoord_meas).symm.memLp_snd (hy_memLp j k)
      have heq : (fun ω ↦ sampleCovMatrix N d ySample ω j k) =
          (N : ℝ)⁻¹ • fun ω ↦ ∑ i : Fin N, ySample i ω j * ySample i ω k := by
        ext ω; exact sampleCovMatrix_apply N d ySample ω j k
      rw [heq]
      exact hsum_memLp.const_smul (N : ℝ)⁻¹
    exact (hG_memLp.sub (memLp_const _)).integrable_sq
  have hjensen := sq_integral_le_integral_sq_prob hf_int hf2_int
  have hint_mono :
      ∫ ω, (open scoped Matrix.Norms.L2Operator in
        ‖popCovMatrix P y - sampleCovMatrix N d ySample ω‖) ^ 2 ∂P ≤
      ∑ j : Fin d, ∑ k : Fin d,
        ∫ ω, (sampleCovMatrix N d ySample ω j k - popCovMatrix P y j k) ^ 2 ∂P := by
    have hsum_int : Integrable (fun ω ↦ ∑ j : Fin d, ∑ k : Fin d,
        (sampleCovMatrix N d ySample ω j k - popCovMatrix P y j k) ^ 2) P :=
      integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hG_entry_sq_int j k
    refine (integral_mono hf2_int hsum_int hsq_le_frob).trans_eq ?_
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hG_entry_sq_int j k]
    exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ hG_entry_sq_int j k
  have hvar_eq : ∀ j k : Fin d,
      ∫ ω, (sampleCovMatrix N d ySample ω j k - popCovMatrix P y j k) ^ 2 ∂P =
        ProbabilityTheory.variance (fun ω ↦ sampleCovMatrix N d ySample ω j k) P := by
    intro j k
    have hmeas : AEMeasurable (fun ω ↦ sampleCovMatrix N d ySample ω j k) P :=
      (measurable_pi_apply k).comp_aemeasurable
        ((measurable_pi_apply j).comp_aemeasurable hG_aemeas)
    rw [variance_eq_integral hmeas, integral_sampleCovMatrix_eq P hN y ySample hident hy_int j k]
  have hsq_bound :
      (∫ ω, (open scoped Matrix.Norms.L2Operator in
        ‖popCovMatrix P y - sampleCovMatrix N d ySample ω‖) ∂P) ^ 2 ≤
        ((d : ℝ) * C / Real.sqrt N) ^ 2 := by
    calc (∫ ω, (open scoped Matrix.Norms.L2Operator in
            ‖popCovMatrix P y - sampleCovMatrix N d ySample ω‖) ∂P) ^ 2
        ≤ ∫ ω, (open scoped Matrix.Norms.L2Operator in
            ‖popCovMatrix P y - sampleCovMatrix N d ySample ω‖) ^ 2 ∂P := hjensen
      _ ≤ ∑ j : Fin d, ∑ k : Fin d,
            ProbabilityTheory.variance (fun ω ↦ sampleCovMatrix N d ySample ω j k) P := by
          simpa only [hvar_eq] using hint_mono
      _ ≤ ∑ _j : Fin d, ∑ _k : Fin d, C ^ 2 / N :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
            variance_sampleCovMatrix_entry_le P hN y ySample C hindep hident hy_memLp hvar j k
      _ = ((d : ℝ) * C / Real.sqrt N) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [div_pow, mul_pow, Real.sq_sqrt hN_pos.le]
          ring
  exact le_of_sq_le_sq hsq_bound (div_nonneg (mul_nonneg (Nat.cast_nonneg d) hC) hsqrtN_pos.le)

end Prop1Helpers

end Papers.arxiv_2311_16332
