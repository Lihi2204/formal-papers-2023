module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Zhang, Yanli Wang, Zhennan Zhou,
   "A spectral method for a Fokker-Planck equation in neuroscience with applications in neural
   networks with learning rules", arXiv:2305.00275 (v1, 2023-04-29),
   https://arxiv.org/abs/2305.00275v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2305_00275.SpectralScheme

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Polynomial

/-!
# Mass Conservation, Test-Space Spectral Properties, and Linear Stability Analysis

Formalization of the mass-conservation characterization (Proposition 1), the eigenvalue stability
criterion (Proposition 2), and the spectral consequences for the Legendre-Galerkin Method (LGM),
the modified constant-replacement space `Ṽ_N`, and the Modified Petrov-Galerkin Method (MPGM) from
Section 3.2 of Pei Zhang, Yanli Wang, and Zhennan Zhou, *A spectral method for a Fokker-Planck
equation in neuroscience with applications in neural networks with learning rules*
(`arXiv:2305.00275v1`), proved under standard Lean axioms:

- **Proposition 1(1) forward** (`hasEigenvalue_zero_of_one_mem_testSpace`): if `1 ∈ span(φ)` and
  `Ŝ` is invertible, then `0` is an eigenvalue of `K̂ = Ŝ⁻¹ (Â + Ĉ)`.
- **Proposition 1(2)** (`semiDiscrete_mass_conserved_of_one_mem_testSpace`): if `1 ∈ span(φ)`, any
  differentiable solution of the linear semi-discrete system satisfies
  `∫_{V_min}^{V_F} ∂_t p_N(v, t) dv = 0` and `∂_t ∫_{V_min}^{V_F} p_N(v, t) dv = 0`.
- **Sharp repair and explicit counterexample to Proposition 1(1) converse**:
  - `hasEigenvalue_zero_iff_exists_testFun_orthogonal`: `0` is an eigenvalue of `K̂` if and only if
    there exists a nonzero `ψ ∈ span(φ)` orthogonal in `L²(V_min, V_F)` to
    `{∂_v(v w) + ∂_{vv} w : w ∈ W_N}`.
  - `exists_counterexample_hasEigenvalue_zero_not_one_mem`: explicit piecewise-polynomial test basis
    on `(-1, 1)` with `V_R = 0`, `N = 0` (`dim W_0 = 3`) for which `Ŝ` is invertible, `1 ∉ V_0`,
    and `K̂ = 0` has eigenvalue `0`.
- **Test-space consequences for `Ṽ_N` and MPGM**:
  - `hasEigenvalue_zero_tildeTestBasis`, `semiDiscrete_mass_conserved_tildeTestBasis`: `Ṽ_N` has
    eigenvalue `0` and exact discrete mass conservation.
  - `stiffness_mpgm_last_row_eq_zero`, `mpgm_overdetermined_last_row_mass_conserved`,
    `mpgm_transpose_mul_stiffness_eq_lgm`, `not_hasEigenvalue_zero_mpgmEvolutionMatrix_unit`:
    the `(2N + 4)`-th row of `Â + Ĉ` vanishes, while the normal-equation evolution matrix `K̂`
    does not in general have eigenvalue `0` (verified explicitly for `(-1, 0, 1)`, `N = 0`).
- **Proposition 2** (`unstable_mode_of_pos_eigenvalue`,
  `unstable_mode_of_complex_eigenvalue_re_pos`, `semiDiscrete_unstable_of_pos_eigenvalue`): any
  eigenvalue `λ > 0` (or complex eigenvalue `μ` with `Re(μ) > 0`) produces an exact solution of
  `∂_t P̂ = K̂ P̂` with unbounded norm as `t → ∞`, establishing that non-positive real parts of
  all eigenvalues are necessary for stability.

## Main declarations

- `Papers.arxiv_2305_00275.hasEigenvalue_zero_of_one_mem_testSpace`,
  `Papers.arxiv_2305_00275.semiDiscrete_mass_conserved_of_one_mem_testSpace`,
  `Papers.arxiv_2305_00275.hasEigenvalue_zero_iff_exists_testFun_orthogonal`,
  `Papers.arxiv_2305_00275.counterexampleTestBasis`,
  `Papers.arxiv_2305_00275.exists_counterexample_hasEigenvalue_zero_not_one_mem`.
- `Papers.arxiv_2305_00275.hasEigenvalue_zero_tildeTestBasis`,
  `Papers.arxiv_2305_00275.semiDiscrete_mass_conserved_tildeTestBasis`,
  `Papers.arxiv_2305_00275.stiffness_mpgm_last_row_eq_zero`,
  `Papers.arxiv_2305_00275.mpgm_overdetermined_last_row_mass_conserved`,
  `Papers.arxiv_2305_00275.mpgm_transpose_mul_stiffness_eq_lgm`,
  `Papers.arxiv_2305_00275.not_hasEigenvalue_zero_mpgmEvolutionMatrix_unit`.
- `Papers.arxiv_2305_00275.unstable_mode_of_pos_eigenvalue`,
  `Papers.arxiv_2305_00275.unstable_mode_of_complex_eigenvalue_re_pos`,
  `Papers.arxiv_2305_00275.semiDiscrete_unstable_of_pos_eigenvalue`.

## Source correspondence

- `scheme.tex`:
  - Proposition 1 (`\label{prop1}`, Eqs. (3.32), lines 361–403):
    `hasEigenvalue_zero_of_one_mem_testSpace`, `semiDiscrete_mass_conserved_of_one_mem_testSpace`,
    `hasEigenvalue_zero_iff_exists_testFun_orthogonal`,
    `exists_counterexample_hasEigenvalue_zero_not_one_mem`.
  - Proposition 2 (`\label{prop2}`, lines 405–408): `unstable_mode_of_pos_eigenvalue`,
    `unstable_mode_of_complex_eigenvalue_re_pos`, `semiDiscrete_unstable_of_pos_eigenvalue`.
  - Lines 421–460 (`\label{tildeV}` and MPGM): `hasEigenvalue_zero_tildeTestBasis`,
    `semiDiscrete_mass_conserved_tildeTestBasis`, `stiffness_mpgm_last_row_eq_zero`,
    `mpgm_overdetermined_last_row_mass_conserved`, `mpgm_transpose_mul_stiffness_eq_lgm`,
    `not_hasEigenvalue_zero_mpgmEvolutionMatrix_unit`.

## Formalization Notes

- In Proposition 1(1) (`scheme.tex`, line 364), the reverse implication ("if matrix `K̂` has zero
  eigenvalue, then the test function space `V_N` contains constant functions", lines 389–395)
  concludes `∂_v φ = 0` from `∫_{V_min}^{V_F} (v φ_i + ∂_v φ_i) ∂_v φ dv = 0` for all basis
  functions `φ_i ∈ W_N`. Because `W_N` has finite dimension `2N + 3`, orthogonality to
  `{∂_v(v w) + ∂_{vv} w : w ∈ W_N}` is a `(2N + 3)`-dimensional linear condition rather than
  density in `L²(V_min, V_F)` (`hasEigenvalue_zero_iff_exists_testFun_orthogonal`), and fails for
  the explicit 3-dimensional test basis `counterexampleTestBasis` on `(-1, 1)` with `V_R = 0`,
  `N = 0` (`exists_counterexample_hasEigenvalue_zero_not_one_mem`).
-/

public section
noncomputable section

namespace Papers.arxiv_2305_00275

open MeasureTheory Set Filter Topology Polynomial
open scoped Matrix

/-! ### Private Integration and Matrix-Kernel Helpers -/

private lemma finset_sum_intervalIntegral {ι : Type*} (s : Finset ι) (a b : ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∑ i ∈ s, ∫ v in a..b, f i v) = ∫ v in a..b, ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hstep : (fun v ↦ ∑ i ∈ insert x s, f i v) = fun v ↦ f x v + ∑ i ∈ s, f i v := by
      ext v; exact Finset.sum_insert hx
    have hsum_int : IntervalIntegrable (fun v ↦ ∑ i ∈ s, f i v) volume a b := by
      convert IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) using 1
      ext v; exact (Finset.sum_apply v s f).symm
    rw [Finset.sum_insert hx, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), hstep,
      intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hsum_int]

private lemma intervalIntegrable_trial_stiffness_mul {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N : ℕ) (k : Fin (2 * N + 3)) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc V_min V_F)) :
    IntervalIntegrable
        (fun v ↦ deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v * θ v) volume V_min V_F ∧
      IntervalIntegrable
        (fun v ↦ deriv (deriv (trialBasis V_min V_R V_F N k)) v * θ v) volume V_min V_F := by
  have hL_int : IntervalIntegrable
      (fun v ↦ deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v * θ v) volume V_min V_R ∧
    IntervalIntegrable
      (fun v ↦ deriv (deriv (trialBasis V_min V_R V_F N k)) v * θ v) volume V_min V_R := by
    let pL := trialCombLeftPoly V_min V_R N (Pi.single k 1)
    have h1 : ContinuousOn (fun v ↦ (X * pL).derivative.eval v * θ v) (uIcc V_min V_R) := by
      rw [uIcc_of_le hL.le]
      exact (X * pL).derivative.continuousOn.mul (hθ.mono (Icc_subset_Icc le_rfl hR.le))
    have h2 : ContinuousOn (fun v ↦ pL.derivative.derivative.eval v * θ v) (uIcc V_min V_R) := by
      rw [uIcc_of_le hL.le]
      exact pL.derivative.derivative.continuousOn.mul (hθ.mono (Icc_subset_Icc le_rfl hR.le))
    refine ⟨h1.intervalIntegrable.congr_ae ?_, h2.intervalIntegrable.congr_ae ?_⟩
    · rw [uIoc_of_le hL.le]
      filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume V_R),
        ae_restrict_mem measurableSet_Ioc] with v hvne hmem
      have hlt : v < V_R := lt_of_le_of_ne hmem.2 hvne
      have heq : (fun w ↦ w * trialBasis V_min V_R V_F N k w) =ᶠ[𝓝 v] fun w ↦ (X * pL).eval w := by
        filter_upwards [Iio_mem_nhds hlt] with z hz
        rw [← trialCombination_single_one, trialCombination_apply_eq_ite]
        split_ifs with hltz
        · simp [pL]
        · exact absurd hz hltz
      rw [heq.deriv_eq, (Polynomial.hasDerivAt (X * pL) v).deriv]
    · rw [uIoc_of_le hL.le]
      filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume V_R),
        ae_restrict_mem measurableSet_Ioc] with v hvne hmem
      have hlt : v < V_R := lt_of_le_of_ne hmem.2 hvne
      have heq : deriv (trialBasis V_min V_R V_F N k) =ᶠ[𝓝 v] fun w ↦ pL.derivative.eval w := by
        filter_upwards [Iio_mem_nhds hlt] with z hz
        have h1z : trialBasis V_min V_R V_F N k =ᶠ[𝓝 z] fun w ↦ pL.eval w := by
          filter_upwards [Iio_mem_nhds hz] with w hw
          rw [← trialCombination_single_one, trialCombination_apply_eq_ite]
          split_ifs with hltw
          · rfl
          · exact absurd hw hltw
        rw [h1z.deriv_eq, (pL.hasDerivAt z).deriv]
      rw [heq.deriv_eq, (pL.derivative.hasDerivAt v).deriv]
  have hR_int : IntervalIntegrable
      (fun v ↦ deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v * θ v) volume V_R V_F ∧
    IntervalIntegrable
      (fun v ↦ deriv (deriv (trialBasis V_min V_R V_F N k)) v * θ v) volume V_R V_F := by
    let pR := trialCombRightPoly V_R V_F N (Pi.single k 1)
    have h1 : ContinuousOn (fun v ↦ (X * pR).derivative.eval v * θ v) (uIcc V_R V_F) := by
      rw [uIcc_of_le hR.le]
      exact (X * pR).derivative.continuousOn.mul (hθ.mono (Icc_subset_Icc hL.le le_rfl))
    have h2 : ContinuousOn (fun v ↦ pR.derivative.derivative.eval v * θ v) (uIcc V_R V_F) := by
      rw [uIcc_of_le hR.le]
      exact pR.derivative.derivative.continuousOn.mul (hθ.mono (Icc_subset_Icc hL.le le_rfl))
    refine ⟨h1.intervalIntegrable.congr fun v hv ↦ ?_, h2.intervalIntegrable.congr fun v hv ↦ ?_⟩
    · rw [uIoc_of_le hR.le] at hv
      have heq : (fun w ↦ w * trialBasis V_min V_R V_F N k w) =ᶠ[𝓝 v] fun w ↦ (X * pR).eval w := by
        filter_upwards [Ioi_mem_nhds hv.1] with z hz
        rw [← trialCombination_single_one, trialCombination_apply_eq_ite]
        split_ifs with hltz
        · exact absurd hltz (not_lt.2 hz.le)
        · simp [pR]
      rw [heq.deriv_eq, (Polynomial.hasDerivAt (X * pR) v).deriv]
    · rw [uIoc_of_le hR.le] at hv
      have heq : deriv (trialBasis V_min V_R V_F N k) =ᶠ[𝓝 v] fun w ↦ pR.derivative.eval w := by
        filter_upwards [Ioi_mem_nhds hv.1] with z hz
        have h1z : trialBasis V_min V_R V_F N k =ᶠ[𝓝 z] fun w ↦ pR.eval w := by
          filter_upwards [Ioi_mem_nhds hz] with w hw
          rw [← trialCombination_single_one, trialCombination_apply_eq_ite]
          split_ifs with hltw
          · exact absurd hltw (not_lt.2 hw.le)
          · rfl
        rw [h1z.deriv_eq, (pR.hasDerivAt z).deriv]
      rw [heq.deriv_eq, (pR.derivative.hasDerivAt v).deriv]
  exact ⟨hL_int.1.trans hR_int.1, hL_int.2.trans hR_int.2⟩

private lemma transpose_stiffness_mulVec_apply {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N : ℕ) {φ : Fin (2 * N + 3) → ℝ → ℝ}
    (hφ : ∀ j, ContinuousOn (φ j) (Icc V_min V_F)) (c : Fin (2 * N + 3) → ℝ)
    (k : Fin (2 * N + 3)) :
    ((driftMatrixA V_min V_R V_F N φ + diffMatrixC V_min V_R V_F N φ)ᵀ *ᵥ c) k =
      ∫ v in V_min..V_F,
        (deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v +
          deriv (deriv (trialBasis V_min V_R V_F N k)) v) * (∑ j, c j * φ j v) := by
  have hint : ∀ j ∈ Finset.univ, IntervalIntegrable
      (fun v ↦ c j * ((deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v +
        deriv (deriv (trialBasis V_min V_R V_F N k)) v) * φ j v)) volume V_min V_F := fun j _ ↦ by
    have hAC := intervalIntegrable_trial_stiffness_mul hL hR N k (hφ j)
    have hrew : (fun v ↦ c j * ((deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v +
        deriv (deriv (trialBasis V_min V_R V_F N k)) v) * φ j v)) =
        fun v ↦ c j * (deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v * φ j v +
          deriv (deriv (trialBasis V_min V_R V_F N k)) v * φ j v) := by
      ext v; ring
    rw [hrew]; exact (hAC.1.add hAC.2).const_mul (c j)
  calc ((driftMatrixA V_min V_R V_F N φ + diffMatrixC V_min V_R V_F N φ)ᵀ *ᵥ c) k
      = ∑ j, c j * (driftMatrixA V_min V_R V_F N φ j k + diffMatrixC V_min V_R V_F N φ j k) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.add_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = ∑ j, ∫ v in V_min..V_F, c j *
          ((deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v +
            deriv (deriv (trialBasis V_min V_R V_F N k)) v) * φ j v) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hAC := intervalIntegrable_trial_stiffness_mul hL hR N k (hφ j)
        rw [driftMatrixA_apply, diffMatrixC_apply, ← intervalIntegral.integral_add hAC.1 hAC.2,
          ← intervalIntegral.integral_const_mul]
        congr 1; ext v; ring
    _ = ∫ v in V_min..V_F, ∑ j, c j *
          ((deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v +
            deriv (deriv (trialBasis V_min V_R V_F N k)) v) * φ j v) :=
        finset_sum_intervalIntegral Finset.univ V_min V_F _ hint
    _ = ∫ v in V_min..V_F,
          (deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v +
            deriv (deriv (trialBasis V_min V_R V_F N k)) v) * (∑ j, c j * φ j v) := by
        congr 1; ext v; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exists_nonzero_mulVec_eq_zero_of_transpose_ker {m : ℕ}
    {S M : Matrix (Fin m) (Fin m) ℝ} (hM : ∃ c : Fin m → ℝ, c ≠ 0 ∧ Mᵀ *ᵥ c = 0) :
    ∃ P : Fin m → ℝ, P ≠ 0 ∧ (S⁻¹ * M) *ᵥ P = 0 := by
  obtain ⟨c, hc_ne, hc_mul⟩ := hM
  have hdetT : Mᵀ.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc_ne, hc_mul⟩
  have hdet : M.det = 0 := by rwa [Matrix.det_transpose] at hdetT
  obtain ⟨P, hP_ne, hP_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine ⟨P, hP_ne, ?_⟩
  rw [← Matrix.mulVec_mulVec, hP_mul, Matrix.mulVec_zero]

/-! ### Proposition 1: Mass Conservation and Zero Eigenvalue (`scheme.tex`, Section 3.2) -/

/-- **Proposition 1(1) forward** (`scheme.tex`, lines 373–386): if the test space `span(φ)`
contains the constant function `1` and `Ŝ` is invertible, then `0` is an eigenvalue of
`K̂ = Ŝ⁻¹ (Â + Ĉ)`. -/
theorem hasEigenvalue_zero_of_one_mem_testSpace {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N : ℕ) {φ : Fin (2 * N + 3) → ℝ → ℝ}
    (hφ : ∀ j, ContinuousOn (φ j) (Icc V_min V_F))
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range φ))
    (_hS : IsUnit (massMatrixS V_min V_R V_F N φ)) :
    Module.End.HasEigenvalue (Matrix.toLin' (linearEvolutionMatrix V_min V_R V_F N φ)) 0 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
  have hc_val : ∀ v, ∑ j, c j * φ j v = 1 := fun v ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hc v
  have hc_ne : c ≠ 0 := by
    rintro rfl
    have h0 := hc_val 0
    simp at h0
  have hker : (driftMatrixA V_min V_R V_F N φ + diffMatrixC V_min V_R V_F N φ)ᵀ *ᵥ c = 0 := by
    ext k
    rw [transpose_stiffness_mulVec_apply hL hR N hφ c k]
    simp only [hc_val, mul_one, Pi.zero_apply]
    have hAC := intervalIntegrable_trial_stiffness_mul hL hR N k (θ := fun _ ↦ 1) continuousOn_const
    simp only [mul_one] at hAC
    rw [intervalIntegral.integral_add hAC.1 hAC.2,
      integral_deriv_mul_id_trialBasis_eq_zero hL hR N k,
      integral_deriv_deriv_trialBasis_eq_zero hL hR N k, add_zero]
  rw [← steadyState_exists_nonzero_iff_hasEigenvalue_zero, linearEvolutionMatrix_def]
  exact exists_nonzero_mulVec_eq_zero_of_transpose_ker ⟨c, hc_ne, hker⟩

/-- **Proposition 1(2)** (`scheme.tex`, lines 365–369 and 397–402): when `1 ∈ span(φ)`, any
differentiable solution `uHat` of the linear semi-discrete system (`a = 1, b = 0`) conserves
total mass: `∫_{V_min}^{V_F} ∂_t p_N(v, t) dv = 0` and `∂_t ∫_{V_min}^{V_F} p_N(v, t) dv = 0`. -/
theorem semiDiscrete_mass_conserved_of_one_mem_testSpace {ι : Type*}
    {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F) (N : ℕ) {φ : ι → ℝ → ℝ}
    (hφ : ∀ j : ι, ContinuousOn (φ j) (Icc V_min V_F))
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range φ)) (timeDom : Set ℝ)
    (uHat : ℝ → Fin (2 * N + 3) → ℝ) {t : ℝ}
    (huHat : DifferentiableWithinAt ℝ uHat timeDom t) (ht : UniqueDiffWithinAt ℝ timeDom t)
    (hsol : semiDiscreteVariational V_min V_R V_F 1 0 0 N φ timeDom uHat t) :
    (∫ v in V_min..V_F,
        trialCombination V_min V_R V_F N (derivWithin uHat timeDom t) v) = 0 ∧
      (∫ v in V_min..V_F,
        derivWithin (fun s ↦ trialCombination V_min V_R V_F N (uHat s) v) timeDom t) = 0 ∧
      derivWithin (fun s ↦ ∫ v in V_min..V_F, trialCombination V_min V_R V_F N (uHat s) v)
        timeDom t = 0 := by
  rw [semiDiscreteVariational_def] at hsol
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  have hc_val : ∀ v, ∑ j ∈ c.support, c j * φ j v = 1 := fun v ↦ by
    simpa [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hc v
  have hres1 : (∫ v in V_min..V_F,
      strongTrialResidual V_min V_R V_F 1 0 0 N timeDom uHat v t * 1) = 0 := by
    have hsum_int : ∀ j ∈ c.support, IntervalIntegrable
        (fun v ↦ c j * (strongTrialResidual V_min V_R V_F 1 0 0 N timeDom uHat v t * φ j v))
        volume V_min V_F := fun j _ ↦
      ((integral_strongTrialResidual_mul hL hR 1 0 0 N timeDom uHat huHat ht (hφ j)).1).const_mul _
    calc (∫ v in V_min..V_F, strongTrialResidual V_min V_R V_F 1 0 0 N timeDom uHat v t * 1)
        = ∫ v in V_min..V_F, ∑ j ∈ c.support,
            c j * (strongTrialResidual V_min V_R V_F 1 0 0 N timeDom uHat v t * φ j v) := by
          congr 1; ext v; rw [← hc_val v, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j ∈ c.support, ∫ v in V_min..V_F,
            c j * (strongTrialResidual V_min V_R V_F 1 0 0 N timeDom uHat v t * φ j v) :=
          (finset_sum_intervalIntegral c.support V_min V_F _ hsum_int).symm
      _ = ∑ j ∈ c.support, c j *
            ∫ v in V_min..V_F, strongTrialResidual V_min V_R V_F 1 0 0 N timeDom uHat v t * φ j v :=
          Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul (c j) _
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hsol j, mul_zero]
  have hlin := (integral_strongTrialResidual_mul hL hR 1 0 0 N timeDom uHat huHat ht
    (θ := fun _ ↦ 1) continuousOn_const).2
  rw [hres1] at hlin
  simp only [mul_one, zero_mul, diffusionCoeff_zero_slope,
    integral_deriv_mul_id_trialBasis_eq_zero hL hR N,
    integral_deriv_deriv_trialBasis_eq_zero hL hR N,
    mul_zero, Finset.sum_const_zero, sub_zero, add_zero] at hlin
  have hsum_zero : (∑ k, derivWithin uHat timeDom t k *
      ∫ v in V_min..V_F, trialBasis V_min V_R V_F N k v) = 0 := hlin.symm
  have hmass_dt : (∫ v in V_min..V_F,
      trialCombination V_min V_R V_F N (derivWithin uHat timeDom t) v) = 0 := by
    have h1_int : ∀ k,
        IntervalIntegrable (fun v ↦ trialBasis V_min V_R V_F N k v) volume V_min V_F :=
      fun k ↦ (continuous_trialBasis hL hR N k).intervalIntegrable V_min V_F
    have hrew : (fun v ↦ trialCombination V_min V_R V_F N (derivWithin uHat timeDom t) v) =
        fun v ↦ ∑ k, derivWithin uHat timeDom t k * trialBasis V_min V_R V_F N k v :=
      funext (trialCombination_def V_min V_R V_F N _)
    rw [hrew, ← finset_sum_intervalIntegral Finset.univ V_min V_F _
      fun k _ ↦ (h1_int k).const_mul _]
    calc ∑ k, ∫ v in V_min..V_F, derivWithin uHat timeDom t k * trialBasis V_min V_R V_F N k v
        = ∑ k, derivWithin uHat timeDom t k * ∫ v in V_min..V_F, trialBasis V_min V_R V_F N k v :=
          Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
      _ = 0 := hsum_zero
  have hpt : ∀ v, derivWithin (fun s ↦ trialCombination V_min V_R V_F N (uHat s) v) timeDom t =
      trialCombination V_min V_R V_F N (derivWithin uHat timeDom t) v := fun v ↦ by
    simp only [trialCombination_def]
    exact (HasDerivWithinAt.fun_sum fun k _ ↦
      (((ContinuousLinearMap.proj k).hasFDerivAt.comp_hasDerivWithinAt t
        huHat.hasDerivWithinAt).mul_const _).congr_deriv
        (by rw [← huHat.hasDerivWithinAt.derivWithin ht]; rfl)).derivWithin ht
  have hmass_fn : (fun s ↦ ∫ v in V_min..V_F, trialCombination V_min V_R V_F N (uHat s) v) =
      fun s ↦ ∑ k, uHat s k * ∫ v in V_min..V_F, trialBasis V_min V_R V_F N k v := by
    ext s
    have h1_int : ∀ k,
        IntervalIntegrable (fun v ↦ trialBasis V_min V_R V_F N k v) volume V_min V_F :=
      fun k ↦ (continuous_trialBasis hL hR N k).intervalIntegrable V_min V_F
    have hrew : (fun v ↦ trialCombination V_min V_R V_F N (uHat s) v) =
        fun v ↦ ∑ k, uHat s k * trialBasis V_min V_R V_F N k v :=
      funext (trialCombination_def V_min V_R V_F N _)
    rw [hrew, ← finset_sum_intervalIntegral Finset.univ V_min V_F _
      fun k _ ↦ (h1_int k).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
  have hderiv_mass : derivWithin
      (fun s ↦ ∫ v in V_min..V_F, trialCombination V_min V_R V_F N (uHat s) v) timeDom t = 0 := by
    rw [hmass_fn]
    have hd : HasDerivWithinAt
        (fun s ↦ ∑ k : Fin (2 * N + 3),
          uHat s k * ∫ v in V_min..V_F, trialBasis V_min V_R V_F N k v)
        (∑ k : Fin (2 * N + 3),
          derivWithin uHat timeDom t k * ∫ v in V_min..V_F, trialBasis V_min V_R V_F N k v)
        timeDom t :=
      HasDerivWithinAt.fun_sum fun k _ ↦
        (((ContinuousLinearMap.proj k).hasFDerivAt.comp_hasDerivWithinAt t
          huHat.hasDerivWithinAt).mul_const _).congr_deriv
          (by rw [← huHat.hasDerivWithinAt.derivWithin ht]; rfl)
    exact (hd.derivWithin ht).trans hsum_zero
  exact ⟨hmass_dt, by simp only [hpt]; exact hmass_dt, hderiv_mass⟩

/-! ### Sharp Repair and Counterexample to Proposition 1(1) Converse -/

/-- **Sharp characterization of zero eigenvalues of `K̂`** (`scheme.tex`, lines 389–395): when
`Ŝ` is invertible and `φ` is linearly independent, `0` is an eigenvalue of `K̂` if and only if
there exists a nonzero test function `ψ ∈ span(φ)` orthogonal in `L²(V_min, V_F)` to
`∂_v(v w) + ∂_{vv} w` for every `w ∈ W_N`. -/
theorem hasEigenvalue_zero_iff_exists_testFun_orthogonal {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N : ℕ) {φ : Fin (2 * N + 3) → ℝ → ℝ}
    (hφ : ∀ j, ContinuousOn (φ j) (Icc V_min V_F)) (hlin : LinearIndependent ℝ φ)
    (hS : IsUnit (massMatrixS V_min V_R V_F N φ)) :
    Module.End.HasEigenvalue (Matrix.toLin' (linearEvolutionMatrix V_min V_R V_F N φ)) 0 ↔
      ∃ ψ ∈ Submodule.span ℝ (Set.range φ), ψ ≠ 0 ∧
        ∀ w ∈ trialSpace V_min V_R V_F N,
          (∫ v in V_min..V_F,
            (deriv (fun x ↦ x * w x) v + deriv (deriv w) v) * ψ v) = 0 := by
  let A := driftMatrixA V_min V_R V_F N φ
  let C := diffMatrixC V_min V_R V_F N φ
  constructor
  · intro heig
    obtain ⟨P, hP_ne, hP_mul⟩ :=
      (steadyState_exists_nonzero_iff_hasEigenvalue_zero V_min V_R V_F N φ).2 heig
    have hAC_P : (A + C) *ᵥ P = 0 := by
      have hdetS : IsUnit (massMatrixS V_min V_R V_F N φ).det :=
        (Matrix.isUnit_iff_isUnit_det _).1 hS
      calc (A + C) *ᵥ P
          = ((massMatrixS V_min V_R V_F N φ) * (massMatrixS V_min V_R V_F N φ)⁻¹) *ᵥ
              ((A + C) *ᵥ P) := by rw [Matrix.mul_nonsing_inv _ hdetS, Matrix.one_mulVec]
        _ = massMatrixS V_min V_R V_F N φ *ᵥ
              ((massMatrixS V_min V_R V_F N φ)⁻¹ *ᵥ ((A + C) *ᵥ P)) := by
            rw [← Matrix.mulVec_mulVec]
        _ = massMatrixS V_min V_R V_F N φ *ᵥ
              (((massMatrixS V_min V_R V_F N φ)⁻¹ * (A + C)) *ᵥ P) := by
            congr 1; rw [Matrix.mulVec_mulVec]
        _ = massMatrixS V_min V_R V_F N φ *ᵥ (linearEvolutionMatrix V_min V_R V_F N φ *ᵥ P) := by
            rw [linearEvolutionMatrix_def]
        _ = 0 := by rw [hP_mul, Matrix.mulVec_zero]
    have hdet : (A + C).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨P, hP_ne, hAC_P⟩
    have hdetT : (A + C)ᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetT
    let ψ : ℝ → ℝ := ∑ j, c j • φ j
    have hψ_mem : ψ ∈ Submodule.span ℝ (Set.range φ) :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hψ_ne : ψ ≠ 0 := fun h0 ↦ hc_ne (funext (Fintype.linearIndependent_iff.1 hlin c h0))
    have hψ_cont : ContinuousOn ψ (Icc V_min V_F) := by
      have hsum_c : ∀ s : Finset (Fin (2 * N + 3)),
          ContinuousOn (fun v ↦ ∑ j ∈ s, c j * φ j v) (Icc V_min V_F) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [continuousOn_const]
        | @insert a s ha ih =>
          have hstep : (fun v ↦ ∑ j ∈ insert a s, c j * φ j v) =
              fun v ↦ c a * φ a v + ∑ j ∈ s, c j * φ j v := by
            ext v; exact Finset.sum_insert ha
          rw [hstep]; exact (continuousOn_const.mul (hφ a)).add ih
      have heq : ψ = fun v ↦ ∑ j, c j * φ j v := by
        ext v; simp [ψ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq]; exact hsum_c Finset.univ
    refine ⟨ψ, hψ_mem, hψ_ne, fun w hw ↦ ?_⟩
    obtain ⟨u, rfl⟩ := (mem_trialSpace_iff_exists_trialCombination V_min V_R V_F N w).1 hw
    have hbasis : ∀ k : Fin (2 * N + 3),
        (∫ v in V_min..V_F,
          (deriv (fun x ↦ x * trialBasis V_min V_R V_F N k x) v +
            deriv (deriv (trialBasis V_min V_R V_F N k)) v) * ψ v) = 0 := fun k ↦ by
      have hval : ψ = fun v ↦ ∑ j, c j * φ j v := by
        ext v; simp [ψ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hval, ← transpose_stiffness_mulVec_apply hL hR N hφ c k]
      exact congr_fun hc_mul k
    have hsum_k : ∀ s : Finset (Fin (2 * N + 3)),
        IntervalIntegrable (fun v ↦ ∑ k ∈ s, u k *
          ((deriv (fun x ↦ x * trialBasis V_min V_R V_F N k x) v +
            deriv (deriv (trialBasis V_min V_R V_F N k)) v) * ψ v)) volume V_min V_F ∧
        (∫ v in V_min..V_F, ∑ k ∈ s, u k *
          ((deriv (fun x ↦ x * trialBasis V_min V_R V_F N k x) v +
            deriv (deriv (trialBasis V_min V_R V_F N k)) v) * ψ v)) = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hAC := intervalIntegrable_trial_stiffness_mul hL hR N a hψ_cont
        have ha_int : IntervalIntegrable (fun v ↦ u a *
            ((deriv (fun x ↦ x * trialBasis V_min V_R V_F N a x) v +
              deriv (deriv (trialBasis V_min V_R V_F N a)) v) * ψ v)) volume V_min V_F := by
          have hrew : (fun v ↦ u a * ((deriv (fun x ↦ x * trialBasis V_min V_R V_F N a x) v +
              deriv (deriv (trialBasis V_min V_R V_F N a)) v) * ψ v)) =
              fun v ↦ u a * (deriv (fun x ↦ x * trialBasis V_min V_R V_F N a x) v * ψ v +
                deriv (deriv (trialBasis V_min V_R V_F N a)) v * ψ v) := by
            ext v; ring
          rw [hrew]; exact (hAC.1.add hAC.2).const_mul (u a)
        have hstep : (fun v ↦ ∑ k ∈ insert a s, u k *
            ((deriv (fun x ↦ x * trialBasis V_min V_R V_F N k x) v +
              deriv (deriv (trialBasis V_min V_R V_F N k)) v) * ψ v)) =
            fun v ↦ u a * ((deriv (fun x ↦ x * trialBasis V_min V_R V_F N a x) v +
              deriv (deriv (trialBasis V_min V_R V_F N a)) v) * ψ v) +
              ∑ k ∈ s, u k * ((deriv (fun x ↦ x * trialBasis V_min V_R V_F N k x) v +
                deriv (deriv (trialBasis V_min V_R V_F N k)) v) * ψ v) := by
          ext v; exact Finset.sum_insert ha
        refine ⟨?_, ?_⟩
        · rw [hstep]; exact ha_int.add ih.1
        · rw [hstep, intervalIntegral.integral_add ha_int ih.1,
            intervalIntegral.integral_const_mul, hbasis a, ih.2, mul_zero, add_zero]
    refine (intervalIntegral.integral_congr_ae ?_).trans (hsum_k Finset.univ).2
    filter_upwards [Measure.ae_ne volume V_R] with v hv _
    have hhd : deriv (trialCombination V_min V_R V_F N u) =ᶠ[𝓝 v]
        fun z ↦ ∑ k, u k * deriv (trialBasis V_min V_R V_F N k) z := by
      filter_upwards [isOpen_ne.mem_nhds hv] with z hz
      have hsum_d : HasDerivAt (fun w ↦ ∑ k, u k * trialBasis V_min V_R V_F N k w)
          (∑ k, u k * deriv (trialBasis V_min V_R V_F N k) z) z := by
        refine HasDerivAt.fun_sum fun k _ ↦ ?_
        have hk : DifferentiableAt ℝ (trialBasis V_min V_R V_F N k) z := by
          rcases lt_trichotomy z V_R with hlt | rfl | hgt
          · exact (((trialCombLeftPoly V_min V_R N (Pi.single k 1)).hasDerivAt z
              ).congr_of_eventuallyEq (by
                filter_upwards [Iio_mem_nhds hlt] with w hw
                rw [← trialCombination_single_one, trialCombination_apply_eq_ite]
                split_ifs with hltw
                · rfl
                · exact absurd hw hltw)).differentiableAt
          · exact (hz rfl).elim
          · exact (((trialCombRightPoly V_R V_F N (Pi.single k 1)).hasDerivAt z
              ).congr_of_eventuallyEq (by
                filter_upwards [Ioi_mem_nhds hgt] with w hw
                rw [← trialCombination_single_one, trialCombination_apply_eq_ite]
                split_ifs with hltw
                · exact absurd hltw (not_lt.2 hw.le)
                · rfl)).differentiableAt
        exact hk.hasDerivAt.const_mul (u k)
      have hrew_tc : trialCombination V_min V_R V_F N u =
          fun w ↦ ∑ k, u k * trialBasis V_min V_R V_F N k w :=
        funext (trialCombination_def V_min V_R V_F N u)
      rw [hrew_tc]; exact hsum_d.deriv
    have hxd : deriv (fun x ↦ x * trialCombination V_min V_R V_F N u x) v =
        ∑ k, u k * deriv (fun x ↦ x * trialBasis V_min V_R V_F N k x) v := by
      have hrew_x : (fun x ↦ x * trialCombination V_min V_R V_F N u x) =
          fun x ↦ ∑ k, u k * (x * trialBasis V_min V_R V_F N k x) := by
        ext x; rw [trialCombination_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew_x]
      refine (HasDerivAt.fun_sum fun k _ ↦ ?_).deriv
      have hk : DifferentiableAt ℝ (fun x ↦ x * trialBasis V_min V_R V_F N k x) v := by
        rcases lt_trichotomy v V_R with hlt | rfl | hgt
        · exact (((X * trialCombLeftPoly V_min V_R N (Pi.single k 1)).hasDerivAt v
            ).congr_of_eventuallyEq (by
              filter_upwards [Iio_mem_nhds hlt] with w hw
              rw [← trialCombination_single_one, trialCombination_apply_eq_ite]
              split_ifs with hltw
              · simp
              · exact absurd hw hltw)).differentiableAt
        · exact (hv rfl).elim
        · exact (((X * trialCombRightPoly V_R V_F N (Pi.single k 1)).hasDerivAt v
            ).congr_of_eventuallyEq (by
              filter_upwards [Ioi_mem_nhds hgt] with w hw
              rw [← trialCombination_single_one, trialCombination_apply_eq_ite]
              split_ifs with hltw
              · exact absurd hltw (not_lt.2 hw.le)
              · simp)).differentiableAt
      exact hk.hasDerivAt.const_mul (u k)
    have hdd : deriv (deriv (trialCombination V_min V_R V_F N u)) v =
        ∑ k, u k * deriv (deriv (trialBasis V_min V_R V_F N k)) v := by
      rw [hhd.deriv_eq]
      refine (HasDerivAt.fun_sum fun k _ ↦ ?_).deriv
      have hk : DifferentiableAt ℝ (deriv (trialBasis V_min V_R V_F N k)) v := by
        rcases lt_trichotomy v V_R with hlt | rfl | hgt
        · exact (((trialCombLeftPoly V_min V_R N (Pi.single k 1)).derivative.hasDerivAt v
            ).congr_of_eventuallyEq (by
              filter_upwards [Iio_mem_nhds hlt] with w hw
              have h1w : trialBasis V_min V_R V_F N k =ᶠ[𝓝 w]
                  fun z ↦ (trialCombLeftPoly V_min V_R N (Pi.single k 1)).eval z := by
                filter_upwards [Iio_mem_nhds hw] with z hz
                rw [← trialCombination_single_one, trialCombination_apply_eq_ite]
                split_ifs with hltz
                · rfl
                · exact absurd hz hltz
              rw [h1w.deriv_eq,
                ((trialCombLeftPoly V_min V_R N (Pi.single k 1)).hasDerivAt w).deriv]
            )).differentiableAt
        · exact (hv rfl).elim
        · exact (((trialCombRightPoly V_R V_F N (Pi.single k 1)).derivative.hasDerivAt v
            ).congr_of_eventuallyEq (by
              filter_upwards [Ioi_mem_nhds hgt] with w hw
              have h1w : trialBasis V_min V_R V_F N k =ᶠ[𝓝 w]
                  fun z ↦ (trialCombRightPoly V_R V_F N (Pi.single k 1)).eval z := by
                filter_upwards [Ioi_mem_nhds hw] with z hz
                rw [← trialCombination_single_one, trialCombination_apply_eq_ite]
                split_ifs with hltz
                · exact absurd hltz (not_lt.2 hz.le)
                · rfl
              rw [h1w.deriv_eq,
                ((trialCombRightPoly V_R V_F N (Pi.single k 1)).hasDerivAt w).deriv]
            )).differentiableAt
      exact hk.hasDerivAt.const_mul (u k)
    rw [hxd, hdd, ← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rintro ⟨ψ, hψ_mem, hψ_ne, horth⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hψ_mem
    have hc_ne : c ≠ 0 := fun h0 ↦ hψ_ne (by simp [h0])
    have hc_mul : (A + C)ᵀ *ᵥ c = 0 := by
      ext k
      rw [transpose_stiffness_mulVec_apply hL hR N hφ c k]
      have hval : ∀ v, ∑ j, c j * φ j v = (∑ j, c j • φ j) v := fun v ↦ by
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [hval]
      exact horth (trialBasis V_min V_R V_F N k)
        ((mem_trialSpace_iff_exists_trialCombination V_min V_R V_F N _).2
          ⟨Pi.single k 1, (trialCombination_single_one V_min V_R V_F N k).symm⟩)
    rw [← steadyState_exists_nonzero_iff_hasEigenvalue_zero, linearEvolutionMatrix_def]
    exact exists_nonzero_mulVec_eq_zero_of_transpose_ker ⟨c, hc_ne, hc_mul⟩

/-- Explicit 3-element piecewise-polynomial test basis on `(-1, 1)` with `V_R = 0`, `N = 0`
(`dim W_0 = 3`) serving as a counterexample to the converse of Proposition 1(1). Every basis
function vanishes at `0` (so `1 ∉ span(φ)`) and is `L²(-1, 1)`-orthogonal to
`{∂_v(v w) + ∂_{vv} w : w ∈ W_0}`, while `massMatrixS (-1) 0 1 0 φ` is invertible. -/
def counterexampleTestBasis : Fin 3 → ℝ → ℝ :=
  ![fun v ↦ if v < 0 then 26880 * v ^ 3 + 32535 * v ^ 2 + 8100 * v else 0,
    fun v ↦ if v < 0 then 26880 * v ^ 4 - 32805 * v ^ 2 - 10860 * v else 0,
    fun v ↦ if v < 0 then 0 else 3780 * v ^ 4 - 6860 * v ^ 3 + 3690 * v ^ 2 - 540 * v]

private lemma counterexampleTestBasis_apply_zero (j : Fin 3) :
    counterexampleTestBasis j 0 = 0 := by
  fin_cases j <;> simp [counterexampleTestBasis]

private lemma continuous_counterexampleTestBasis (j : Fin 3) :
    Continuous (counterexampleTestBasis j) := by
  have hpiece : ∀ (pL pR : ℝ → ℝ), Continuous pL → Continuous pR → pL 0 = pR 0 →
      Continuous (fun v : ℝ ↦ if v < 0 then pL v else pR v) := by
    intro pL pR hpL hpR h0
    have heq : (fun v : ℝ ↦ if v < 0 then pL v else pR v) =
        fun v ↦ if (0 : ℝ) ≤ v then pR v else pL v := by
      ext v; by_cases hv : v < 0 <;> simp [hv, le_of_not_gt, not_le_of_gt]
    rw [heq]
    refine continuous_if_le continuous_const continuous_id hpR.continuousOn hpL.continuousOn ?_
    intro x (hx : 0 = x); rw [← hx, h0]
  fin_cases j <;> dsimp [counterexampleTestBasis]
  · exact hpiece _ _ (by fun_prop) (by fun_prop) (by norm_num)
  · exact hpiece _ _ (by fun_prop) (by fun_prop) (by norm_num)
  · exact hpiece _ _ (by fun_prop) (by fun_prop) (by norm_num)

private lemma counterexample_trialBasis_left_eval (k : Fin 3) {v : ℝ} (hv : v < 0) :
    trialBasis (-1) 0 1 0 k v =
      if k = 0 then -2 * v ^ 3 - 3 * v ^ 2 + 1
      else if k = 1 then v ^ 3 + 2 * v ^ 2 + v
      else 0 := by
  fin_cases k <;> rw [trialBasis_def] <;>
    simp [basisG1_def, basisG2_def, basisG3_def, hv]; ring

private lemma counterexample_trialBasis_right_eval (k : Fin 3) {v : ℝ} (hv : 0 ≤ v) :
    trialBasis (-1) 0 1 0 k v =
      if k = 0 then 2 * v ^ 3 - 3 * v ^ 2 + 1
      else if k = 1 then v ^ 3 - 2 * v ^ 2 + v
      else 2 * v ^ 3 - 3 * v ^ 2 + v := by
  fin_cases k <;> rw [trialBasis_def] <;>
    simp [basisG1_def, basisG2_def, basisG3_def, not_lt.2 hv]

private lemma integral_pow_eq (n : ℕ) (a b : ℝ) :
    (∫ v in a..b, v ^ n) = (b ^ (n + 1) - a ^ (n + 1)) / ((n : ℝ) + 1) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) / ((n : ℝ) + 1)) (x ^ n) x := fun x ↦ by
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    convert (hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((continuous_pow n).intervalIntegrable a b)]
  ring

private lemma integral_poly7_eq (a b c0 c1 c2 c3 c4 c5 c6 c7 : ℝ) :
    (∫ v in a..b, c0 + c1 * v + c2 * v ^ 2 + c3 * v ^ 3 +
      c4 * v ^ 4 + c5 * v ^ 5 + c6 * v ^ 6 + c7 * v ^ 7) =
    c0 * (b - a) + c1 * (b ^ 2 - a ^ 2) / 2 + c2 * (b ^ 3 - a ^ 3) / 3 +
      c3 * (b ^ 4 - a ^ 4) / 4 + c4 * (b ^ 5 - a ^ 5) / 5 +
      c5 * (b ^ 6 - a ^ 6) / 6 + c6 * (b ^ 7 - a ^ 7) / 7 +
      c7 * (b ^ 8 - a ^ 8) / 8 := by
  have hi : ∀ k : ℕ, IntervalIntegrable (fun v : ℝ ↦ v ^ k) volume a b :=
    fun k ↦ (continuous_pow k).intervalIntegrable a b
  have hc : IntervalIntegrable (fun _ : ℝ ↦ c0) volume a b := intervalIntegrable_const
  have hc1 : IntervalIntegrable (fun v : ℝ ↦ c1 * v) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have hid : (∫ x in a..b, x) = (b ^ 2 - a ^ 2) / 2 := by
    have h := integral_pow_eq 1 a b
    norm_num at h
    exact h
  have h1 := (hc.add hc1).add ((hi 2).const_mul c2)
  have h2 := ((h1.add ((hi 3).const_mul c3)).add ((hi 4).const_mul c4)).add ((hi 5).const_mul c5)
  rw [intervalIntegral.integral_add (h2.add ((hi 6).const_mul c6)) ((hi 7).const_mul c7),
    intervalIntegral.integral_add h2 ((hi 6).const_mul c6),
    intervalIntegral.integral_add ((h1.add ((hi 3).const_mul c3)).add ((hi 4).const_mul c4))
      ((hi 5).const_mul c5),
    intervalIntegral.integral_add (h1.add ((hi 3).const_mul c3)) ((hi 4).const_mul c4),
    intervalIntegral.integral_add h1 ((hi 3).const_mul c3),
    intervalIntegral.integral_add (hc.add hc1) ((hi 2).const_mul c2),
    intervalIntegral.integral_add hc hc1,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    hid, integral_pow_eq 2, integral_pow_eq 3, integral_pow_eq 4,
    integral_pow_eq 5, integral_pow_eq 6, integral_pow_eq 7]
  ring

private lemma integral_piecewise_unit_poly7 (l0 l1 l2 l3 l4 l5 l6 l7 r0 r1 r2 r3 r4 r5 r6 r7 : ℝ)
    {f : ℝ → ℝ}
    (hfL : ∀ v < 0, f v = l0 + l1 * v + l2 * v ^ 2 + l3 * v ^ 3 +
      l4 * v ^ 4 + l5 * v ^ 5 + l6 * v ^ 6 + l7 * v ^ 7)
    (hfR : ∀ v ≥ 0, f v = r0 + r1 * v + r2 * v ^ 2 + r3 * v ^ 3 +
      r4 * v ^ 4 + r5 * v ^ 5 + r6 * v ^ 6 + r7 * v ^ 7) :
    (∫ v in (-1 : ℝ)..1, f v) =
      (l0 - l1 / 2 + l2 / 3 - l3 / 4 + l4 / 5 - l5 / 6 + l6 / 7 - l7 / 8) +
      (r0 + r1 / 2 + r2 / 3 + r3 / 4 + r4 / 5 + r5 / 6 + r6 / 7 + r7 / 8) := by
  have h1 : (-1 : ℝ) ≤ 0 := by norm_num
  have h2 : (0 : ℝ) ≤ 1 := by norm_num
  have hintL : IntervalIntegrable f volume (-1) 0 := by
    refine ((by fun_prop : Continuous fun v : ℝ ↦ l0 + l1 * v + l2 * v ^ 2 + l3 * v ^ 3 +
      l4 * v ^ 4 + l5 * v ^ 5 + l6 * v ^ 6 + l7 * v ^ 7).intervalIntegrable (-1) 0).congr_ae ?_
    rw [uIoc_of_le h1]
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ)),
      ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv0 hmem
    exact (hfL v (lt_of_le_of_ne hmem.2 hv0)).symm
  have hintR : IntervalIntegrable f volume 0 1 := by
    refine ((by fun_prop : Continuous fun v : ℝ ↦ r0 + r1 * v + r2 * v ^ 2 + r3 * v ^ 3 +
      r4 * v ^ 4 + r5 * v ^ 5 + r6 * v ^ 6 + r7 * v ^ 7).intervalIntegrable 0 1).congr fun v hv ↦ ?_
    rw [uIoc_of_le h2] at hv
    exact (hfR v hv.1.le).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR]
  have hL_eq : (∫ v in (-1 : ℝ)..0, f v) =
      ∫ v in (-1 : ℝ)..0, l0 + l1 * v + l2 * v ^ 2 + l3 * v ^ 3 +
        l4 * v ^ 4 + l5 * v ^ 5 + l6 * v ^ 6 + l7 * v ^ 7 := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le h1]
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with v hv0 hmem
    exact hfL v (lt_of_le_of_ne hmem.2 hv0)
  have hR_eq : (∫ v in (0 : ℝ)..1, f v) =
      ∫ v in (0 : ℝ)..1, r0 + r1 * v + r2 * v ^ 2 + r3 * v ^ 3 +
        r4 * v ^ 4 + r5 * v ^ 5 + r6 * v ^ 6 + r7 * v ^ 7 := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le h2]
    filter_upwards with v hmem
    exact hfR v hmem.1.le
  rw [hL_eq, hR_eq, integral_poly7_eq, integral_poly7_eq]
  norm_num; ring

private lemma integral_piecewise_unit_mul34
    (a0 a1 a2 a3 b0 b1 b2 b3 b4 c0 c1 c2 c3 d0 d1 d2 d3 d4 : ℝ) {f : ℝ → ℝ}
    (hfL : ∀ v < 0, f v = (a0 + a1 * v + a2 * v ^ 2 + a3 * v ^ 3) *
      (b0 + b1 * v + b2 * v ^ 2 + b3 * v ^ 3 + b4 * v ^ 4))
    (hfR : ∀ v ≥ 0, f v = (c0 + c1 * v + c2 * v ^ 2 + c3 * v ^ 3) *
      (d0 + d1 * v + d2 * v ^ 2 + d3 * v ^ 3 + d4 * v ^ 4)) :
    (∫ v in (-1 : ℝ)..1, f v) =
      ((a0 * b0) - (a0 * b1 + a1 * b0) / 2 + (a0 * b2 + a1 * b1 + a2 * b0) / 3 -
        (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) / 4 +
        (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1) / 5 -
        (a1 * b4 + a2 * b3 + a3 * b2) / 6 + (a2 * b4 + a3 * b3) / 7 - (a3 * b4) / 8) +
      ((c0 * d0) + (c0 * d1 + c1 * d0) / 2 + (c0 * d2 + c1 * d1 + c2 * d0) / 3 +
        (c0 * d3 + c1 * d2 + c2 * d1 + c3 * d0) / 4 +
        (c0 * d4 + c1 * d3 + c2 * d2 + c3 * d1) / 5 +
        (c1 * d4 + c2 * d3 + c3 * d2) / 6 + (c2 * d4 + c3 * d3) / 7 + (c3 * d4) / 8) := by
  refine (integral_piecewise_unit_poly7
    (a0 * b0) (a0 * b1 + a1 * b0) (a0 * b2 + a1 * b1 + a2 * b0)
    (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1)
    (a1 * b4 + a2 * b3 + a3 * b2) (a2 * b4 + a3 * b3) (a3 * b4)
    (c0 * d0) (c0 * d1 + c1 * d0) (c0 * d2 + c1 * d1 + c2 * d0)
    (c0 * d3 + c1 * d2 + c2 * d1 + c3 * d0) (c0 * d4 + c1 * d3 + c2 * d2 + c3 * d1)
    (c1 * d4 + c2 * d3 + c3 * d2) (c2 * d4 + c3 * d3) (c3 * d4)
    (fun v hv ↦ by rw [hfL v hv]; ring) (fun v hv ↦ by rw [hfR v hv]; ring)).trans (by ring)

private lemma trial_stiffness_off_zero (k : Fin 3) {v : ℝ} (hv : v ≠ 0) :
    deriv (fun w ↦ w * trialBasis (-1) 0 1 0 k w) v +
      deriv (deriv (trialBasis (-1) 0 1 0 k)) v =
    if v < 0 then
      if k = 0 then -8 * v ^ 3 - 9 * v ^ 2 - 12 * v - 5
      else if k = 1 then 4 * v ^ 3 + 6 * v ^ 2 + 8 * v + 4
      else 0
    else
      if k = 0 then 8 * v ^ 3 - 9 * v ^ 2 + 12 * v - 5
      else if k = 1 then 4 * v ^ 3 - 6 * v ^ 2 + 8 * v - 4
      else 8 * v ^ 3 - 9 * v ^ 2 + 14 * v - 6 := by
  have hpoly : ∀ (j : Fin 3) (p : ℝ[X]) {U : Set ℝ} (hU : IsOpen U) (hvU : v ∈ U),
      (∀ w ∈ U, trialBasis (-1) 0 1 0 j w = p.eval w) →
      deriv (fun w ↦ w * trialBasis (-1) 0 1 0 j w) v +
        deriv (deriv (trialBasis (-1) 0 1 0 j)) v =
      (X * p).derivative.eval v + p.derivative.derivative.eval v := by
    intro j p U hU hvU heq
    have hp : trialBasis (-1) 0 1 0 j =ᶠ[𝓝 v] fun w ↦ p.eval w := by
      filter_upwards [hU.mem_nhds hvU] with w hw using heq w hw
    have hx : (fun w ↦ w * trialBasis (-1) 0 1 0 j w) =ᶠ[𝓝 v] fun w ↦ (X * p).eval w := by
      filter_upwards [hp] with w hw; simp [hw]
    have hd : deriv (trialBasis (-1) 0 1 0 j) =ᶠ[𝓝 v] fun w ↦ p.derivative.eval w := by
      filter_upwards [hU.mem_nhds hvU] with w hw
      have hw' : trialBasis (-1) 0 1 0 j =ᶠ[𝓝 w] fun z ↦ p.eval z := by
        filter_upwards [hU.mem_nhds hw] with z hz using heq z hz
      rw [hw'.deriv_eq, (Polynomial.hasDerivAt p w).deriv]
    rw [hx.deriv_eq, (Polynomial.hasDerivAt (X * p) v).deriv,
      hd.deriv_eq, (Polynomial.hasDerivAt p.derivative v).deriv]
  rcases lt_trichotomy v 0 with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin 3) = 0 := rfl
      rw [hk0, hpoly 0 (C (-2) * X ^ 3 + C (-3) * X ^ 2 + 1) isOpen_Iio hlt
        (fun w hw ↦ by rw [counterexample_trialBasis_left_eval 0 hw]; simp; ring)]
      simp [derivative_add, derivative_mul, derivative_C]; ring
    · have hk1 : (⟨1, hk⟩ : Fin 3) = 1 := rfl
      rw [hk1, hpoly 1 (X ^ 3 + C 2 * X ^ 2 + X) isOpen_Iio hlt
        (fun w hw ↦ by rw [counterexample_trialBasis_left_eval 1 hw]; simp)]
      simp [derivative_add, derivative_mul, derivative_C]; ring
    · have hk2 : (⟨2, hk⟩ : Fin 3) = 2 := rfl
      rw [hk2, hpoly 2 0 isOpen_Iio hlt
        (fun w hw ↦ by rw [counterexample_trialBasis_left_eval 2 hw]; simp)]
      simp
    · omega
  · exact (hv rfl).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hgt.le)]
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin 3) = 0 := rfl
      rw [hk0, hpoly 0 (C 2 * X ^ 3 + C (-3) * X ^ 2 + 1) isOpen_Ioi hgt
        (fun w hw ↦ by rw [counterexample_trialBasis_right_eval 0 hw.le]; simp; ring)]
      simp [derivative_add, derivative_mul, derivative_C]; ring
    · have hk1 : (⟨1, hk⟩ : Fin 3) = 1 := rfl
      rw [hk1, hpoly 1 (X ^ 3 + C (-2) * X ^ 2 + X) isOpen_Ioi hgt
        (fun w hw ↦ by rw [counterexample_trialBasis_right_eval 1 hw.le]; simp; ring)]
      simp [derivative_add, derivative_mul, derivative_C]; ring
    · have hk2 : (⟨2, hk⟩ : Fin 3) = 2 := rfl
      rw [hk2, hpoly 2 (C 2 * X ^ 3 + C (-3) * X ^ 2 + X) isOpen_Ioi hgt
        (fun w hw ↦ by rw [counterexample_trialBasis_right_eval 2 hw.le]; simp; ring)]
      simp [derivative_add, derivative_mul, derivative_C]; ring
    · omega

private lemma counterexample_stiffness_eq_zero (j k : Fin 3) :
    driftMatrixA (-1) 0 1 0 counterexampleTestBasis j k +
      diffMatrixC (-1) 0 1 0 counterexampleTestBasis j k = 0 := by
  have hAC := intervalIntegrable_trial_stiffness_mul (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1) 0 k (continuous_counterexampleTestBasis j).continuousOn
  rw [driftMatrixA_apply, diffMatrixC_apply, ← intervalIntegral.integral_add hAC.1 hAC.2]
  let g : ℝ → ℝ := fun v ↦
    (if v < 0 then
      if k = 0 then -8 * v ^ 3 - 9 * v ^ 2 - 12 * v - 5
      else if k = 1 then 4 * v ^ 3 + 6 * v ^ 2 + 8 * v + 4
      else 0
    else
      if k = 0 then 8 * v ^ 3 - 9 * v ^ 2 + 12 * v - 5
      else if k = 1 then 4 * v ^ 3 - 6 * v ^ 2 + 8 * v - 4
      else 8 * v ^ 3 - 9 * v ^ 2 + 14 * v - 6) * counterexampleTestBasis j v
  have hae : (fun v ↦
      deriv (fun w ↦ w * trialBasis (-1) 0 1 0 k w) v * counterexampleTestBasis j v +
        deriv (deriv (trialBasis (-1) 0 1 0 k)) v * counterexampleTestBasis j v) =ᵐ[
      volume.restrict (uIoc (-1 : ℝ) 1)] g := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with v hv0
    rw [← add_mul, trial_stiffness_off_zero k hv0]
  rw [intervalIntegral.integral_congr_ae_restrict hae]
  fin_cases j <;> fin_cases k
  · rw [integral_piecewise_unit_mul34 (-5) (-12) (-9) (-8) 0 8100 32535 26880 0
      (-5) 12 (-9) 8 0 0 0 0 0
      (fun v hv ↦ by simp [g, counterexampleTestBasis, hv]; ring)
      (fun v hv ↦ by simp [g, counterexampleTestBasis, not_lt.2 hv])]; norm_num
  · rw [integral_piecewise_unit_mul34 4 8 6 4 0 8100 32535 26880 0
      (-4) 8 (-6) 4 0 0 0 0 0
      (fun v hv ↦ by simp [g, counterexampleTestBasis, hv]; ring)
      (fun v hv ↦ by simp [g, counterexampleTestBasis, not_lt.2 hv])]; norm_num
  · rw [integral_piecewise_unit_mul34 0 0 0 0 0 8100 32535 26880 0
      (-6) 14 (-9) 8 0 0 0 0 0
      (fun v hv ↦ by simp [g, counterexampleTestBasis, hv])
      (fun v hv ↦ by simp [g, counterexampleTestBasis, not_lt.2 hv])]; norm_num
  · rw [integral_piecewise_unit_mul34 (-5) (-12) (-9) (-8) 0 (-10860) (-32805) 0 26880
      (-5) 12 (-9) 8 0 0 0 0 0
      (fun v hv ↦ by simp [g, counterexampleTestBasis, hv]; ring)
      (fun v hv ↦ by simp [g, counterexampleTestBasis, not_lt.2 hv])]; norm_num
  · rw [integral_piecewise_unit_mul34 4 8 6 4 0 (-10860) (-32805) 0 26880
      (-4) 8 (-6) 4 0 0 0 0 0
      (fun v hv ↦ by simp [g, counterexampleTestBasis, hv]; ring)
      (fun v hv ↦ by simp [g, counterexampleTestBasis, not_lt.2 hv])]; norm_num
  · rw [integral_piecewise_unit_mul34 0 0 0 0 0 (-10860) (-32805) 0 26880
      (-6) 14 (-9) 8 0 0 0 0 0
      (fun v hv ↦ by simp [g, counterexampleTestBasis, hv])
      (fun v hv ↦ by simp [g, counterexampleTestBasis, not_lt.2 hv])]; norm_num
  · rw [integral_piecewise_unit_mul34 (-5) (-12) (-9) (-8) 0 0 0 0 0
      (-5) 12 (-9) 8 0 (-540) 3690 (-6860) 3780
      (fun v hv ↦ by simp [g, counterexampleTestBasis, hv])
      (fun v hv ↦ by simp [g, counterexampleTestBasis, not_lt.2 hv]; ring)]; norm_num
  · rw [integral_piecewise_unit_mul34 4 8 6 4 0 0 0 0 0
      (-4) 8 (-6) 4 0 (-540) 3690 (-6860) 3780
      (fun v hv ↦ by simp [g, counterexampleTestBasis, hv])
      (fun v hv ↦ by simp [g, counterexampleTestBasis, not_lt.2 hv]; ring)]; norm_num
  · rw [integral_piecewise_unit_mul34 0 0 0 0 0 0 0 0 0
      (-6) 14 (-9) 8 0 (-540) 3690 (-6860) 3780
      (fun v hv ↦ by simp [g, counterexampleTestBasis, hv])
      (fun v hv ↦ by simp [g, counterexampleTestBasis, not_lt.2 hv]; ring)]; norm_num

private lemma counterexample_mass_entries :
    massMatrixS (-1) 0 1 0 counterexampleTestBasis 0 0 = -6 ∧
      massMatrixS (-1) 0 1 0 counterexampleTestBasis 0 1 = -65 / 4 ∧
      massMatrixS (-1) 0 1 0 counterexampleTestBasis 0 2 = 0 ∧
      massMatrixS (-1) 0 1 0 counterexampleTestBasis 1 0 = 18 ∧
      massMatrixS (-1) 0 1 0 counterexampleTestBasis 1 1 = 99 / 4 ∧
      massMatrixS (-1) 0 1 0 counterexampleTestBasis 1 2 = 0 ∧
      massMatrixS (-1) 0 1 0 counterexampleTestBasis 2 2 = 1 / 2 := by
  simp only [massMatrixS_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_piecewise_unit_mul34 1 0 (-3) (-2) 0 8100 32535 26880 0
      1 0 (-3) 2 0 0 0 0 0
      (fun v hv ↦ by
        simp [counterexample_trialBasis_left_eval 0 hv, counterexampleTestBasis, hv]; ring)
      (fun v hv ↦ by simp [counterexampleTestBasis, not_lt.2 hv])]; norm_num
  · rw [integral_piecewise_unit_mul34 0 1 2 1 0 8100 32535 26880 0
      0 1 (-2) 1 0 0 0 0 0
      (fun v hv ↦ by
        simp [counterexample_trialBasis_left_eval 1 hv, counterexampleTestBasis, hv]; ring)
      (fun v hv ↦ by simp [counterexampleTestBasis, not_lt.2 hv])]; norm_num
  · rw [integral_piecewise_unit_mul34 0 0 0 0 0 8100 32535 26880 0
      0 1 (-3) 2 0 0 0 0 0
      (fun v hv ↦ by simp [counterexample_trialBasis_left_eval 2 hv])
      (fun v hv ↦ by simp [counterexampleTestBasis, not_lt.2 hv])]; norm_num
  · rw [integral_piecewise_unit_mul34 1 0 (-3) (-2) 0 (-10860) (-32805) 0 26880
      1 0 (-3) 2 0 0 0 0 0
      (fun v hv ↦ by
        simp [counterexample_trialBasis_left_eval 0 hv, counterexampleTestBasis, hv]; ring)
      (fun v hv ↦ by simp [counterexampleTestBasis, not_lt.2 hv])]; norm_num
  · rw [integral_piecewise_unit_mul34 0 1 2 1 0 (-10860) (-32805) 0 26880
      0 1 (-2) 1 0 0 0 0 0
      (fun v hv ↦ by
        simp [counterexample_trialBasis_left_eval 1 hv, counterexampleTestBasis, hv]; ring)
      (fun v hv ↦ by simp [counterexampleTestBasis, not_lt.2 hv])]; norm_num
  · rw [integral_piecewise_unit_mul34 0 0 0 0 0 (-10860) (-32805) 0 26880
      0 1 (-3) 2 0 0 0 0 0
      (fun v hv ↦ by simp [counterexample_trialBasis_left_eval 2 hv])
      (fun v hv ↦ by simp [counterexampleTestBasis, not_lt.2 hv])]; norm_num
  · rw [integral_piecewise_unit_mul34 0 0 0 0 0 0 0 0 0
      0 1 (-3) 2 0 (-540) 3690 (-6860) 3780
      (fun v hv ↦ by simp [counterexample_trialBasis_left_eval 2 hv])
      (fun v hv ↦ by simp [counterexample_trialBasis_right_eval 2 hv, counterexampleTestBasis,
        not_lt.2 hv]; ring)]; norm_num

/-- **Counterexample to the converse of Proposition 1(1)** (`scheme.tex`, lines 364, 389–395):
for `V_min = -1`, `V_R = 0`, `V_F = 1`, `N = 0` (`dim W_0 = 3`), the test basis
`counterexampleTestBasis` is continuous and linearly independent with invertible mass matrix
`Ŝ` (`det Ŝ = 72`), does not contain the constant function `1` in its span, yet satisfies
`K̂ = 0` and therefore has eigenvalue `0`. -/
theorem exists_counterexample_hasEigenvalue_zero_not_one_mem :
    ∃ φ : Fin 3 → ℝ → ℝ,
      (∀ j, Continuous (φ j)) ∧
      LinearIndependent ℝ φ ∧
      IsUnit (massMatrixS (-1) 0 1 0 φ) ∧
      (fun _ : ℝ ↦ (1 : ℝ)) ∉ Submodule.span ℝ (Set.range φ) ∧
      linearEvolutionMatrix (-1) 0 1 0 φ = 0 ∧
      Module.End.HasEigenvalue (Matrix.toLin' (linearEvolutionMatrix (-1) 0 1 0 φ)) 0 := by
  have hK : linearEvolutionMatrix (-1) 0 1 0 counterexampleTestBasis = 0 := by
    have hAC : driftMatrixA (-1) 0 1 0 counterexampleTestBasis +
        diffMatrixC (-1) 0 1 0 counterexampleTestBasis = 0 := by
      ext j k; exact counterexample_stiffness_eq_zero j k
    rw [linearEvolutionMatrix_def, hAC, Matrix.mul_zero]
  refine ⟨counterexampleTestBasis, continuous_counterexampleTestBasis, ?_, ?_, ?_, hK, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congr_fun hc (-1 / 2 : ℝ)
    have h1 := congr_fun hc (-1 / 4 : ℝ)
    have h2 := congr_fun hc (1 / 2 : ℝ)
    simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      counterexampleTestBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at h0 h1 h2
    norm_num at h0 h1 h2
    intro j; fin_cases j <;> simp <;> linarith
  · obtain ⟨h00, h01, h02, h10, h11, h12, h22⟩ := counterexample_mass_entries
    refine (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit ?_)
    rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h22]
    norm_num
  · intro h1
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
    have h0 := congr_fun hc 0
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, counterexampleTestBasis_apply_zero] at h0
  · rw [← steadyState_exists_nonzero_iff_hasEigenvalue_zero, hK]
    exact ⟨fun _ ↦ 1, by intro h; simpa using congr_fun h 0, by simp⟩

/-! ### Spectral Consequences for `Ṽ_N` and MPGM (`scheme.tex`, Section 3.2) -/

/-- Continuity of every basis function in `tildeTestBasis V_min V_R V_F N k₀`. -/
theorem continuous_tildeTestBasis {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) (k₀ : Fin (2 * N + 3)) (j : Fin (2 * N + 3)) :
    Continuous (tildeTestBasis V_min V_R V_F N k₀ j) := by
  rw [tildeTestBasis_def]
  by_cases hjk : j = k₀
  · subst hjk; simp [continuous_const]
  · rw [Function.update_of_ne hjk]; exact continuous_trialBasis hL hR N j

/-- For the modified constant-replacement space `Ṽ_N`, `0` is an eigenvalue of `K̂` whenever `Ŝ`
is invertible (`scheme.tex`, lines 421–428). -/
theorem hasEigenvalue_zero_tildeTestBasis {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N : ℕ) (k₀ : Fin (2 * N + 3))
    (hS : IsUnit (massMatrixS V_min V_R V_F N (tildeTestBasis V_min V_R V_F N k₀))) :
    Module.End.HasEigenvalue
      (Matrix.toLin' (linearEvolutionMatrix V_min V_R V_F N (tildeTestBasis V_min V_R V_F N k₀)))
      0 :=
  hasEigenvalue_zero_of_one_mem_testSpace hL hR N
    (fun j ↦ (continuous_tildeTestBasis hL hR N k₀ j).continuousOn)
    (by rw [← tildeTestSpace_def]; exact one_mem_tildeTestSpace V_min V_R V_F N k₀) hS

/-- Exact discrete mass conservation for the semi-discrete scheme using `tildeTestBasis`
(`scheme.tex`, line 427). -/
theorem semiDiscrete_mass_conserved_tildeTestBasis {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N : ℕ) (k₀ : Fin (2 * N + 3)) (timeDom : Set ℝ)
    (uHat : ℝ → Fin (2 * N + 3) → ℝ) {t : ℝ}
    (huHat : DifferentiableWithinAt ℝ uHat timeDom t) (ht : UniqueDiffWithinAt ℝ timeDom t)
    (hsol : semiDiscreteVariational V_min V_R V_F 1 0 0 N
      (tildeTestBasis V_min V_R V_F N k₀) timeDom uHat t) :
    (∫ v in V_min..V_F,
        trialCombination V_min V_R V_F N (derivWithin uHat timeDom t) v) = 0 ∧
      derivWithin (fun s ↦ ∫ v in V_min..V_F, trialCombination V_min V_R V_F N (uHat s) v)
        timeDom t = 0 :=
  let h := semiDiscrete_mass_conserved_of_one_mem_testSpace hL hR N
    (fun j ↦ (continuous_tildeTestBasis hL hR N k₀ j).continuousOn)
    (by rw [← tildeTestSpace_def]; exact one_mem_tildeTestSpace V_min V_R V_F N k₀)
    timeDom uHat huHat ht hsol
  ⟨h.1, h.2.2⟩

/-- In MPGM (`V_N = W_N + {1}`), the `(2N + 4)`-th row of `Â`, `Ĉ`, and `Â + Ĉ` vanishes
identically (`scheme.tex`, Eq. (3.32) and lines 448–455). -/
theorem stiffness_mpgm_last_row_eq_zero {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) (k : Fin (2 * N + 3)) :
    driftMatrixA V_min V_R V_F N (mpgmTestBasis V_min V_R V_F N) (Fin.last (2 * N + 3)) k = 0 ∧
      diffMatrixC V_min V_R V_F N (mpgmTestBasis V_min V_R V_F N) (Fin.last (2 * N + 3)) k = 0 ∧
      (driftMatrixA V_min V_R V_F N (mpgmTestBasis V_min V_R V_F N) +
        diffMatrixC V_min V_R V_F N (mpgmTestBasis V_min V_R V_F N))
        (Fin.last (2 * N + 3)) k = 0 := by
  have hA : driftMatrixA V_min V_R V_F N (mpgmTestBasis V_min V_R V_F N)
      (Fin.last (2 * N + 3)) k = 0 := by
    simp [driftMatrixA_apply, mpgmTestBasis_last,
      integral_deriv_mul_id_trialBasis_eq_zero hL hR N k]
  have hC : diffMatrixC V_min V_R V_F N (mpgmTestBasis V_min V_R V_F N)
      (Fin.last (2 * N + 3)) k = 0 := by
    simp [diffMatrixC_apply, mpgmTestBasis_last,
      integral_deriv_deriv_trialBasis_eq_zero hL hR N k]
  refine ⟨hA, hC, ?_⟩
  rw [Matrix.add_apply, hA, hC, add_zero]

/-- The `(2N + 4)`-th equation of the overdetermined MPGM system `Ŝ dP = (Â + Ĉ) P` enforces
exact mass conservation `∫_{V_min}^{V_F} trialCombination ... dP v dv = 0`. -/
theorem mpgm_overdetermined_last_row_mass_conserved {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N : ℕ) (P dP : Fin (2 * N + 3) → ℝ)
    (h : massMatrixS V_min V_R V_F N (mpgmTestBasis V_min V_R V_F N) *ᵥ dP =
      (driftMatrixA V_min V_R V_F N (mpgmTestBasis V_min V_R V_F N) +
        diffMatrixC V_min V_R V_F N (mpgmTestBasis V_min V_R V_F N)) *ᵥ P) :
    (∫ v in V_min..V_F, trialCombination V_min V_R V_F N dP v) = 0 := by
  have hlast := congr_fun h (Fin.last (2 * N + 3))
  simp only [Matrix.mulVec, dotProduct, massMatrixS_apply, mpgmTestBasis_last, mul_one,
    (stiffness_mpgm_last_row_eq_zero hL hR N _).2.2, zero_mul, Finset.sum_const_zero] at hlast
  have h1_int : ∀ k,
      IntervalIntegrable (fun v ↦ trialBasis V_min V_R V_F N k v) volume V_min V_F :=
    fun k ↦ (continuous_trialBasis hL hR N k).intervalIntegrable V_min V_F
  have hrew : (fun v ↦ trialCombination V_min V_R V_F N dP v) =
      fun v ↦ ∑ k, dP k * trialBasis V_min V_R V_F N k v :=
    funext (trialCombination_def V_min V_R V_F N dP)
  rw [hrew, ← finset_sum_intervalIntegral Finset.univ V_min V_F _
    fun k _ ↦ (h1_int k).const_mul _]
  calc ∑ k, ∫ v in V_min..V_F, dP k * trialBasis V_min V_R V_F N k v
      = ∑ k, dP k * ∫ v in V_min..V_F, trialBasis V_min V_R V_F N k v :=
        Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
    _ = ∑ x, (∫ v in V_min..V_F, trialBasis V_min V_R V_F N x v) * dP x :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = 0 := hlast

/-- Because the `(2N + 4)`-th row of `Â + Ĉ` vanishes in MPGM, the normal-equation right-hand
side matrix `Ŝᵀ (Â + Ĉ)` equals the LGM product `(Ŝ_lgm)ᵀ (Â_lgm + Ĉ_lgm)`
(`scheme.tex`, Eqs. (3.34)–(3.35), lines 452–460). -/
theorem mpgm_transpose_mul_stiffness_eq_lgm {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N : ℕ) :
    let φM := mpgmTestBasis V_min V_R V_F N
    let φL := lgmTestBasis V_min V_R V_F N
    (massMatrixS V_min V_R V_F N φM)ᵀ *
        (driftMatrixA V_min V_R V_F N φM + diffMatrixC V_min V_R V_F N φM) =
      (massMatrixS V_min V_R V_F N φL)ᵀ *
        (driftMatrixA V_min V_R V_F N φL + diffMatrixC V_min V_R V_F N φL) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fin.sum_univ_castSucc, (stiffness_mpgm_last_row_eq_zero hL hR N k).2.2, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [massMatrixS_apply, driftMatrixA_apply, diffMatrixC_apply, lgmTestBasis_def,
    mpgmTestBasis_castSucc]

/-- Explicit verification for `V_min = -1`, `V_R = 0`, `V_F = 1`, `N = 0` that
`mpgmEvolutionMatrix` does not have eigenvalue `0` (`det(Ŝᵀ (Â + Ĉ)) = -787 / 450187500 ≠ 0`),
confirming `scheme.tex` line 460 that the least-squares MPGM update is not identically
mass-conserving. -/
theorem not_hasEigenvalue_zero_mpgmEvolutionMatrix_unit :
    ¬ Module.End.HasEigenvalue (Matrix.toLin' (mpgmEvolutionMatrix (-1) 0 1 0)) 0 := by
  intro heig
  obtain ⟨P, hv⟩ := heig.exists_hasEigenvector
  obtain ⟨hmem, hne⟩ := Module.End.hasEigenvector_iff.1 hv
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, zero_smul,
    mpgmEvolutionMatrix_def] at hmem
  have hdet_norm : IsUnit
      ((massMatrixS (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0))ᵀ *
        massMatrixS (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1
      (isUnit_mpgm_normalMatrix (by norm_num) (by norm_num) 0)
  have hRHS : ((massMatrixS (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0))ᵀ *
      (driftMatrixA (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0) +
        diffMatrixC (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0))) *ᵥ P = 0 := by
    calc ((massMatrixS (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0))ᵀ *
          (driftMatrixA (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0) +
            diffMatrixC (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0))) *ᵥ P
        = (((massMatrixS (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0))ᵀ *
            massMatrixS (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0)) *
            ((massMatrixS (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0))ᵀ *
              massMatrixS (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0))⁻¹ *
            ((massMatrixS (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0))ᵀ *
              (driftMatrixA (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0) +
                diffMatrixC (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0)))) *ᵥ P := by
          rw [Matrix.mul_nonsing_inv _ hdet_norm, Matrix.one_mul]
      _ = ((massMatrixS (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0))ᵀ *
            massMatrixS (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0)) *ᵥ
            ((((massMatrixS (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0))ᵀ *
              massMatrixS (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0))⁻¹ *
              ((massMatrixS (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0))ᵀ *
                (driftMatrixA (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0) +
                  diffMatrixC (-1) 0 1 0 (mpgmTestBasis (-1) 0 1 0)))) *ᵥ P) := by
          rw [Matrix.mul_assoc]; exact (Matrix.mulVec_mulVec P _ _).symm
      _ = 0 := by rw [hmem, Matrix.mulVec_zero]
  rw [mpgm_transpose_mul_stiffness_eq_lgm (by norm_num) (by norm_num) 0] at hRHS
  let M := (massMatrixS (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0))ᵀ *
    (driftMatrixA (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) +
      diffMatrixC (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0))
  have hS_entries :
      massMatrixS (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) 0 0 = 26 / 35 ∧
      massMatrixS (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) 0 1 = 0 ∧
      massMatrixS (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) 0 2 = 3 / 140 ∧
      massMatrixS (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) 1 0 = 0 ∧
      massMatrixS (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) 1 1 = 2 / 105 ∧
      massMatrixS (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) 1 2 = 1 / 420 ∧
      massMatrixS (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) 2 0 = 3 / 140 ∧
      massMatrixS (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) 2 1 = 1 / 420 ∧
      massMatrixS (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) 2 2 = 1 / 210 := by
    simp only [massMatrixS_apply, lgmTestBasis_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [integral_piecewise_unit_mul34 1 0 (-3) (-2) 1 0 (-3) (-2) 0
        1 0 (-3) 2 1 0 (-3) 2 0
        (fun v hv ↦ by simp [counterexample_trialBasis_left_eval 0 hv]; ring)
        (fun v hv ↦ by simp [counterexample_trialBasis_right_eval 0 hv]; ring)]; norm_num
    · rw [integral_piecewise_unit_mul34 0 1 2 1 1 0 (-3) (-2) 0
        0 1 (-2) 1 1 0 (-3) 2 0
        (fun v hv ↦ by simp [counterexample_trialBasis_left_eval _ hv]; ring)
        (fun v hv ↦ by simp [counterexample_trialBasis_right_eval _ hv]; ring)]; norm_num
    · rw [integral_piecewise_unit_mul34 0 0 0 0 1 0 (-3) (-2) 0
        0 1 (-3) 2 1 0 (-3) 2 0
        (fun v hv ↦ by simp [counterexample_trialBasis_left_eval _ hv])
        (fun v hv ↦ by simp [counterexample_trialBasis_right_eval _ hv]; ring)]; norm_num
    · rw [integral_piecewise_unit_mul34 1 0 (-3) (-2) 0 1 2 1 0
        1 0 (-3) 2 0 1 (-2) 1 0
        (fun v hv ↦ by simp [counterexample_trialBasis_left_eval _ hv]; ring)
        (fun v hv ↦ by simp [counterexample_trialBasis_right_eval _ hv]; ring)]; norm_num
    · rw [integral_piecewise_unit_mul34 0 1 2 1 0 1 2 1 0
        0 1 (-2) 1 0 1 (-2) 1 0
        (fun v hv ↦ by simp [counterexample_trialBasis_left_eval 1 hv]; ring)
        (fun v hv ↦ by simp [counterexample_trialBasis_right_eval 1 hv]; ring)]; norm_num
    · rw [integral_piecewise_unit_mul34 0 0 0 0 0 1 2 1 0
        0 1 (-3) 2 0 1 (-2) 1 0
        (fun v hv ↦ by simp [counterexample_trialBasis_left_eval _ hv])
        (fun v hv ↦ by simp [counterexample_trialBasis_right_eval _ hv]; ring)]; norm_num
    · rw [integral_piecewise_unit_mul34 0 0 0 0 1 0 (-3) (-2) 0
        1 0 (-3) 2 0 1 (-3) 2 0
        (fun v hv ↦ by simp [counterexample_trialBasis_left_eval _ hv])
        (fun v hv ↦ by simp [counterexample_trialBasis_right_eval _ hv]; ring)]; norm_num
    · rw [integral_piecewise_unit_mul34 0 0 0 0 0 1 2 1 0
        0 1 (-2) 1 0 1 (-3) 2 0
        (fun v hv ↦ by simp [counterexample_trialBasis_left_eval _ hv])
        (fun v hv ↦ by simp [counterexample_trialBasis_right_eval _ hv]; ring)]; norm_num
    · rw [integral_piecewise_unit_mul34 0 0 0 0 0 0 0 0 0
        0 1 (-3) 2 0 1 (-3) 2 0
        (fun v hv ↦ by simp [counterexample_trialBasis_left_eval _ hv])
        (fun v hv ↦ by simp [counterexample_trialBasis_right_eval _ hv]; ring)]; norm_num
  have hAC_eval : ∀ (j k : Fin 3),
      (driftMatrixA (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) +
        diffMatrixC (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0)) j k =
      ∫ v in (-1 : ℝ)..1,
        (if v < 0 then
          if k = 0 then -8 * v ^ 3 - 9 * v ^ 2 - 12 * v - 5
          else if k = 1 then 4 * v ^ 3 + 6 * v ^ 2 + 8 * v + 4
          else 0
        else
          if k = 0 then 8 * v ^ 3 - 9 * v ^ 2 + 12 * v - 5
          else if k = 1 then 4 * v ^ 3 - 6 * v ^ 2 + 8 * v - 4
          else 8 * v ^ 3 - 9 * v ^ 2 + 14 * v - 6) * trialBasis (-1) 0 1 0 j v := by
    intro j k
    have hAC := intervalIntegrable_trial_stiffness_mul (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1) 0 k
      ((continuous_trialBasis (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)
        0 j).continuousOn)
    simp only [Matrix.add_apply, driftMatrixA_apply, diffMatrixC_apply, lgmTestBasis_def,
      ← intervalIntegral.integral_add hAC.1 hAC.2]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with v hv0 _
    rw [← add_mul, trial_stiffness_off_zero k hv0]
  have hAC_entries :
      (driftMatrixA (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) +
        diffMatrixC (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0)) 0 0 = -71 / 35 ∧
      (driftMatrixA (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) +
        diffMatrixC (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0)) 0 1 = 0 ∧
      (driftMatrixA (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) +
        diffMatrixC (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0)) 0 2 = -17 / 14 ∧
      (driftMatrixA (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) +
        diffMatrixC (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0)) 1 0 = 0 ∧
      (driftMatrixA (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) +
        diffMatrixC (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0)) 1 1 = -9 / 35 ∧
      (driftMatrixA (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) +
        diffMatrixC (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0)) 1 2 = -3 / 28 ∧
      (driftMatrixA (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) +
        diffMatrixC (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0)) 2 0 = -23 / 140 ∧
      (driftMatrixA (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) +
        diffMatrixC (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0)) 2 1 = -19 / 210 ∧
      (driftMatrixA (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) +
        diffMatrixC (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0)) 2 2 = -83 / 420 := by
    simp only [hAC_eval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [integral_piecewise_unit_mul34 (-5) (-12) (-9) (-8) 1 0 (-3) (-2) 0
        (-5) 12 (-9) 8 1 0 (-3) 2 0
        (fun v hv ↦ by simp [counterexample_trialBasis_left_eval 0 hv, hv]; ring)
        (fun v hv ↦ by
          simp [counterexample_trialBasis_right_eval 0 hv, not_lt.2 hv]; ring)]; norm_num
    · rw [integral_piecewise_unit_mul34 4 8 6 4 1 0 (-3) (-2) 0
        (-4) 8 (-6) 4 1 0 (-3) 2 0
        (fun v hv ↦ by simp [counterexample_trialBasis_left_eval 0 hv, hv]; ring)
        (fun v hv ↦ by
          simp [counterexample_trialBasis_right_eval 0 hv, not_lt.2 hv]; ring)]; norm_num
    · rw [integral_piecewise_unit_mul34 0 0 0 0 1 0 (-3) (-2) 0
        (-6) 14 (-9) 8 1 0 (-3) 2 0
        (fun v hv ↦ by simp [counterexample_trialBasis_left_eval 0 hv, hv])
        (fun v hv ↦ by
          simp [counterexample_trialBasis_right_eval 0 hv, not_lt.2 hv]; ring)]; norm_num
    · rw [integral_piecewise_unit_mul34 (-5) (-12) (-9) (-8) 0 1 2 1 0
        (-5) 12 (-9) 8 0 1 (-2) 1 0
        (fun v hv ↦ by simp [counterexample_trialBasis_left_eval 1 hv, hv]; ring)
        (fun v hv ↦ by
          simp [counterexample_trialBasis_right_eval 1 hv, not_lt.2 hv]; ring)]; norm_num
    · rw [integral_piecewise_unit_mul34 4 8 6 4 0 1 2 1 0
        (-4) 8 (-6) 4 0 1 (-2) 1 0
        (fun v hv ↦ by simp [counterexample_trialBasis_left_eval 1 hv, hv]; ring)
        (fun v hv ↦ by
          simp [counterexample_trialBasis_right_eval 1 hv, not_lt.2 hv]; ring)]; norm_num
    · rw [integral_piecewise_unit_mul34 0 0 0 0 0 1 2 1 0
        (-6) 14 (-9) 8 0 1 (-2) 1 0
        (fun v hv ↦ by simp [counterexample_trialBasis_left_eval 1 hv, hv])
        (fun v hv ↦ by
          simp [counterexample_trialBasis_right_eval 1 hv, not_lt.2 hv]; ring)]; norm_num
    · rw [integral_piecewise_unit_mul34 (-5) (-12) (-9) (-8) 0 0 0 0 0
        (-5) 12 (-9) 8 0 1 (-3) 2 0
        (fun v hv ↦ by simp [counterexample_trialBasis_left_eval 2 hv, hv])
        (fun v hv ↦ by
          simp [counterexample_trialBasis_right_eval 2 hv, not_lt.2 hv]; ring)]; norm_num
    · rw [integral_piecewise_unit_mul34 4 8 6 4 0 0 0 0 0
        (-4) 8 (-6) 4 0 1 (-3) 2 0
        (fun v hv ↦ by simp [counterexample_trialBasis_left_eval 2 hv, hv])
        (fun v hv ↦ by
          simp [counterexample_trialBasis_right_eval 2 hv, not_lt.2 hv]; ring)]; norm_num
    · rw [integral_piecewise_unit_mul34 0 0 0 0 0 0 0 0 0
        (-6) 14 (-9) 8 0 1 (-3) 2 0
        (fun v hv ↦ by simp [counterexample_trialBasis_left_eval 2 hv, hv])
        (fun v hv ↦ by
          simp [counterexample_trialBasis_right_eval 2 hv, not_lt.2 hv]; ring)]; norm_num
  have hM_det : M.det ≠ 0 := by
    obtain ⟨s00, s01, s02, s10, s11, s12, s20, s21, s22⟩ := hS_entries
    obtain ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩ := hAC_entries
    have hM : ∀ i j : Fin 3, M i j =
        massMatrixS (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) 0 i *
          (driftMatrixA (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) +
            diffMatrixC (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0)) 0 j +
        massMatrixS (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) 1 i *
          (driftMatrixA (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) +
            diffMatrixC (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0)) 1 j +
        massMatrixS (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) 2 i *
          (driftMatrixA (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0) +
            diffMatrixC (-1) 0 1 0 (lgmTestBasis (-1) 0 1 0)) 2 j := fun i j ↦ by
      dsimp only [M]
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.transpose_apply]
    rw [Matrix.det_fin_three]
    simp only [hM, s00, s01, s02, s10, s11, s12, s20, s21, s22,
      a00, a01, a02, a10, a11, a12, a20, a21, a22]
    norm_num
  exact hM_det (Matrix.exists_mulVec_eq_zero_iff.1 ⟨P, hne, hRHS⟩)

/-! ### Proposition 2: Eigenvalue Stability Criterion (`scheme.tex`, Section 3.2) -/

/-- **Proposition 2 (real positive eigenvalue mode)** (`scheme.tex`, lines 405–408): if `K` has a
real eigenvalue `lam > 0` with eigenvector `v ≠ 0`, then `P(t) = exp(lam * t) • v` solves
`∂_t P = K P` and satisfies `‖P(t)‖ → ∞` as `t → ∞`, so `K` cannot be stable. -/
theorem unstable_mode_of_pos_eigenvalue {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (heig : Module.End.HasEigenvalue (Matrix.toLin' K) lam) :
    ∃ P : ℝ → Fin m → ℝ,
      (∀ t : ℝ, HasDerivAt P (K *ᵥ P t) t) ∧
      Tendsto (fun t ↦ ‖P t‖) atTop atTop ∧
      (∀ M : ℝ, ∃ t ≥ 0, M < ‖P t‖) := by
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  obtain ⟨hmem, hne⟩ := Module.End.hasEigenvector_iff.1 hv
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hmem
  let P : ℝ → Fin m → ℝ := fun t ↦ Real.exp (lam * t) • v
  have hderiv : ∀ t : ℝ, HasDerivAt P (K *ᵥ P t) t := fun t ↦ by
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := by
      simpa [mul_comm] using (((hasDerivAt_id t).const_mul lam).exp)
    have hd_smul : HasDerivAt P ((lam * Real.exp (lam * t)) • v) t := hd_exp.smul_const v
    have heq : (lam * Real.exp (lam * t)) • v = K *ᵥ P t := by
      dsimp only [P]
      rw [mul_comm, mul_smul, ← hmem, Matrix.mulVec_smul]
    rwa [heq] at hd_smul
  have htend : Tendsto (fun t ↦ ‖P t‖) atTop atTop := by
    have hnorm_eq : (fun t ↦ ‖P t‖) = fun t ↦ Real.exp (lam * t) * ‖v‖ := by
      ext t; simp [P, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [hnorm_eq]
    exact (Real.tendsto_exp_atTop.comp
      (Filter.Tendsto.const_mul_atTop hlam tendsto_id)).atTop_mul_const (norm_pos_iff.2 hne)
  refine ⟨P, hderiv, htend, fun M ↦ ?_⟩
  obtain ⟨t, ht0, hMt⟩ :=
    ((tendsto_atTop.1 htend (max M 0 + 1)).and (eventually_ge_atTop (0 : ℝ))).exists
  exact ⟨t, hMt, lt_of_lt_of_le (lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)) ht0⟩

/-- **Proposition 2 (complex eigenvalue with positive real part)** (`scheme.tex`, lines 405–408):
if `K.map (algebraMap ℝ ℂ)` has a complex eigenvalue `μ` with `0 < μ.re`, there exists an exact
real solution `P : ℝ → Fin m → ℝ` of `∂_t P = K P` whose norm grows beyond every bound `M` on
`[0, ∞)`. -/
theorem unstable_mode_of_complex_eigenvalue_re_pos {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    {μ : ℂ} (hμ : 0 < μ.re)
    (heig : Module.End.HasEigenvalue (Matrix.toLin' (K.map (algebraMap ℝ ℂ))) μ) :
    ∃ P : ℝ → Fin m → ℝ,
      (∀ t : ℝ, HasDerivAt P (K *ᵥ P t) t) ∧
      (∀ M : ℝ, ∃ t ≥ 0, M < ‖P t‖) := by
  obtain ⟨w₀, hw₀⟩ := heig.exists_hasEigenvector
  obtain ⟨hmem₀, hne₀⟩ := Module.End.hasEigenvector_iff.1 hw₀
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hmem₀
  have hex_w : ∃ w : Fin m → ℂ, (K.map (algebraMap ℝ ℂ)) *ᵥ w = μ • w ∧
      ∃ i₀ : Fin m, (w i₀).re ≠ 0 := by
    by_cases hre : ∃ i₀ : Fin m, (w₀ i₀).re ≠ 0
    · exact ⟨w₀, hmem₀, hre⟩
    · push Not at hre
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne₀
      have him : (w₀ i₀).im ≠ 0 := fun him0 ↦ hi₀ (Complex.ext (hre i₀) him0)
      refine ⟨Complex.I • w₀, ?_, i₀, by simp [him]⟩
      rw [Matrix.mulVec_smul, hmem₀, smul_comm]
  obtain ⟨w, hmem, i₀, hi₀⟩ := hex_w
  let P : ℝ → Fin m → ℝ := fun t i ↦ (Complex.exp (μ * (t : ℂ)) * w i).re
  have hderiv : ∀ t : ℝ, HasDerivAt P (K *ᵥ P t) t := fun t ↦ by
    have hpi : HasFDerivAt (fun s i ↦ P s i) _ t := hasFDerivAt_pi.2 fun i ↦ by
      have hd_arg : HasDerivAt (fun s : ℝ ↦ μ * (s : ℂ)) μ t := by
        simpa using (Complex.ofRealCLM.hasDerivAt.const_mul μ)
      have hd_prod : HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * (s : ℂ)) * w i)
          ((Complex.exp (μ * (t : ℂ)) * μ) * w i) t :=
        hd_arg.cexp.mul_const (w i)
      have hd_re : HasDerivAt (fun s : ℝ ↦ P s i)
          (Complex.reCLM ((Complex.exp (μ * (t : ℂ)) * μ) * w i)) t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_prod
      have hval : Complex.reCLM ((Complex.exp (μ * (t : ℂ)) * μ) * w i) = (K *ᵥ P t) i := by
        have hmul : (Complex.exp (μ * (t : ℂ)) * μ) * w i =
            Complex.exp (μ * (t : ℂ)) * (μ * w i) := by ring
        have hrow : μ * w i = ∑ j, (K i j : ℂ) * w j := by
          simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
            (congr_fun hmem i).symm
        rw [Complex.reCLM_apply, hmul, hrow, Finset.mul_sum, Complex.re_sum]
        simp only [Matrix.mulVec, dotProduct, P]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hassoc : Complex.exp (μ * (t : ℂ)) * ((K i j : ℂ) * w j) =
            (K i j : ℂ) * (Complex.exp (μ * (t : ℂ)) * w j) := by ring
        rw [hassoc, Complex.re_ofReal_mul]
      rw [hval] at hd_re
      exact hd_re.hasFDerivAt
    convert hpi.hasDerivAt using 1
    ext i; simp
  refine ⟨P, hderiv, fun M ↦ ?_⟩
  by_cases him0 : μ.im = 0
  · have hnorm_i₀ : ∀ t : ℝ, Real.exp (μ.re * t) * |(w i₀).re| ≤ ‖P t‖ := fun t ↦ by
      have hexp : μ * (t : ℂ) = ((μ.re * t : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him0]
      have hPi₀ : P t i₀ = Real.exp (μ.re * t) * (w i₀).re := by
        dsimp only [P]
        rw [hexp, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
      calc Real.exp (μ.re * t) * |(w i₀).re|
          = |P t i₀| := by rw [hPi₀, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ = ‖P t i₀‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖P t‖ := norm_le_pi_norm (P t) i₀
    have htend : Tendsto (fun t : ℝ ↦ Real.exp (μ.re * t) * |(w i₀).re|) atTop atTop :=
      (Real.tendsto_exp_atTop.comp
        (Filter.Tendsto.const_mul_atTop hμ tendsto_id)).atTop_mul_const (abs_pos.2 hi₀)
    obtain ⟨t, ht0, hMt⟩ :=
      ((tendsto_atTop.1 htend (max M 0 + 1)).and (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨t, hMt, lt_of_lt_of_le (lt_of_le_of_lt (le_max_left M 0) (lt_add_one _))
      (ht0.trans (hnorm_i₀ t))⟩
  · let δ : ℝ := |Real.pi / (2 * μ.im)|
    have hδ_pos : 0 < δ := abs_pos.2 (div_ne_zero Real.pi_ne_zero (mul_ne_zero two_ne_zero him0))
    let c : ℝ := min 1 (Real.exp (μ.re * δ)) * (‖w i₀‖ / 2)
    have hc_pos : 0 < c := by
      refine mul_pos (lt_min zero_lt_one (Real.exp_pos _)) (half_pos (norm_pos_iff.2 ?_))
      intro hw0; exact hi₀ (by simp [hw0])
    have hbound : ∀ t : ℝ, c * Real.exp (μ.re * t) ≤ max ‖P t‖ ‖P (t + δ)‖ := fun t ↦ by
      let z : ℂ := Complex.exp (μ * (t : ℂ)) * w i₀
      have hre_z : |z.re| ≤ ‖P t‖ := by
        simpa [P, z, Real.norm_eq_abs] using norm_le_pi_norm (P t) i₀
      have him_z : Real.exp (μ.re * δ) * |z.im| ≤ ‖P (t + δ)‖ := by
        have harg : μ * ((t + δ : ℝ) : ℂ) = μ * (t : ℂ) + μ * (δ : ℂ) := by
          push_cast; ring
        have hstep : μ * (δ : ℂ) =
            ((μ.re * δ : ℝ) : ℂ) + ((μ.im * δ : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        have him_δ : μ.im * δ = Real.pi / 2 ∨ μ.im * δ = -(Real.pi / 2) := by
          dsimp only [δ]
          rcases lt_or_gt_of_ne him0 with hneg | hpos
          · have hdiv_neg : Real.pi / (2 * μ.im) < 0 :=
              div_neg_of_pos_of_neg Real.pi_pos (mul_neg_of_pos_of_neg zero_lt_two hneg)
            rw [abs_of_neg hdiv_neg]; right; field_simp
          · have hdiv_pos : 0 < Real.pi / (2 * μ.im) :=
              div_pos Real.pi_pos (mul_pos zero_lt_two hpos)
            rw [abs_of_pos hdiv_pos]; left; field_simp
        have hexp_δ : Complex.exp (μ * (δ : ℂ)) = ((Real.exp (μ.re * δ) : ℝ) : ℂ) * Complex.I ∨
            Complex.exp (μ * (δ : ℂ)) = ((Real.exp (μ.re * δ) : ℝ) : ℂ) * (-Complex.I) := by
          rw [hstep, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
          rcases him_δ with hpi | hpi <;> rw [hpi]
          · left; simp
          · right; simp
        have hPi₀ : |P (t + δ) i₀| = Real.exp (μ.re * δ) * |z.im| := by
          have hprod : Complex.exp (μ * ((t + δ : ℝ) : ℂ)) * w i₀ =
              Complex.exp (μ * (δ : ℂ)) * z := by
            rw [harg, Complex.exp_add]; dsimp only [z]; ring
          dsimp only [P]; rw [hprod]
          rcases hexp_δ with he | he <;> rw [he]
          · have hre : (((Real.exp (μ.re * δ) : ℝ) : ℂ) * Complex.I * z).re =
                -(Real.exp (μ.re * δ) * z.im) := by
              rw [mul_assoc, Complex.re_ofReal_mul]; simp
            rw [hre, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
          · have hre : (((Real.exp (μ.re * δ) : ℝ) : ℂ) * (-Complex.I) * z).re =
                Real.exp (μ.re * δ) * z.im := by
              rw [mul_assoc, Complex.re_ofReal_mul]; simp
            rw [hre, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (μ.re * δ) * |z.im|
            = |P (t + δ) i₀| := hPi₀.symm
          _ = ‖P (t + δ) i₀‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖P (t + δ)‖ := norm_le_pi_norm (P (t + δ)) i₀
      have hnorm_z : ‖z‖ = Real.exp (μ.re * t) * ‖w i₀‖ := by
        dsimp only [z]
        rw [norm_mul, Complex.norm_exp]
        simp [mul_comm]
      have hsum_le : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      have hhalf : Real.exp (μ.re * t) * (‖w i₀‖ / 2) ≤ max |z.re| |z.im| := by
        have h2 : Real.exp (μ.re * t) * ‖w i₀‖ ≤ |z.re| + |z.im| := hnorm_z ▸ hsum_le
        rcases le_total |z.re| |z.im| with hle | hle
        · rw [max_eq_right hle]; linarith
        · rw [max_eq_left hle]; linarith
      calc c * Real.exp (μ.re * t)
          = min 1 (Real.exp (μ.re * δ)) * (Real.exp (μ.re * t) * (‖w i₀‖ / 2)) := by
            dsimp only [c]; ring
        _ ≤ min 1 (Real.exp (μ.re * δ)) * max |z.re| |z.im| :=
            mul_le_mul_of_nonneg_left hhalf (le_min zero_le_one (Real.exp_nonneg _))
        _ ≤ max ‖P t‖ ‖P (t + δ)‖ := by
            rcases le_total |z.re| |z.im| with hle | hle
            · rw [max_eq_right hle]
              exact le_max_of_le_right
                ((mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans him_z)
            · rw [max_eq_left hle]
              exact le_max_of_le_left
                ((mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans
                  (by simpa using hre_z))
    have htend : Tendsto (fun t : ℝ ↦ c * Real.exp (μ.re * t)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp
        (Filter.Tendsto.const_mul_atTop hμ tendsto_id)).const_mul_atTop hc_pos
    obtain ⟨t, ht0, hMt⟩ :=
      ((tendsto_atTop.1 htend (max M 0 + 1)).and (eventually_ge_atTop (0 : ℝ))).exists
    have hM_lt : M < max ‖P t‖ ‖P (t + δ)‖ :=
      lt_of_lt_of_le (lt_of_lt_of_le (lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)) ht0)
        (hbound t)
    rcases lt_max_iff.1 hM_lt with h1 | h2
    · exact ⟨t, hMt, h1⟩
    · exact ⟨t + δ, add_nonneg hMt hδ_pos.le, h2⟩

/-- **Proposition 2 applied to the semi-discrete spectral system** (`scheme.tex`, lines 405–408):
when `Ŝ` is invertible and `K̂ = Ŝ⁻¹ (Â + Ĉ)` has an eigenvalue `lam > 0`, there exists a global
solution `P` of `semiDiscreteVariational` (`a = 1, b = 0`) whose coefficient norm diverges to `∞`
as `t → ∞`. -/
theorem semiDiscrete_unstable_of_pos_eigenvalue {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N : ℕ) {φ : Fin (2 * N + 3) → ℝ → ℝ}
    (hφ : ∀ j, ContinuousOn (φ j) (Icc V_min V_F))
    (hS : IsUnit (massMatrixS V_min V_R V_F N φ)) {lam : ℝ} (hlam : 0 < lam)
    (heig : Module.End.HasEigenvalue (Matrix.toLin' (linearEvolutionMatrix V_min V_R V_F N φ))
      lam) :
    ∃ P : ℝ → Fin (2 * N + 3) → ℝ,
      (∀ t : ℝ, semiDiscreteVariational V_min V_R V_F 1 0 0 N φ Set.univ P t) ∧
      Tendsto (fun t ↦ ‖P t‖) atTop atTop := by
  obtain ⟨P, hderiv, htend, _⟩ :=
    unstable_mode_of_pos_eigenvalue (linearEvolutionMatrix V_min V_R V_F N φ) hlam heig
  refine ⟨P, fun t ↦ ?_, htend⟩
  have hdiff : DifferentiableWithinAt ℝ P Set.univ t :=
    (hderiv t).differentiableAt.differentiableWithinAt
  rw [semiDiscreteVariational_linear_iff_matrix_ode hL hR N hφ Set.univ P hdiff
      uniqueDiffWithinAt_univ,
    linear_matrix_ode_iff_eq_linearEvolutionMatrix hS, derivWithin_univ, (hderiv t).deriv]

end Papers.arxiv_2305_00275

end
