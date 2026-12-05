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

public import PaperLib.NumericalAnalysis.Approximation.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2305_00275.TrialVariational

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Semi-Discrete, Fully Discrete, and Petrov-Galerkin Spectral Schemes

Formalization of the semi-discrete and semi-implicit fully discrete spectral schemes (Section
3.1.2) and the three test-function spaces — the Legendre-Galerkin Method (LGM), the modified
constant-replacement space `Ṽ_N`, and the Modified Petrov-Galerkin Method (MPGM) (Section 3.2) —
from Pei Zhang, Yanli Wang, and Zhennan Zhou, *A spectral method for a Fokker-Planck equation in
neuroscience with applications in neural networks with learning rules* (`arXiv:2305.00275v1`),
proved under standard Lean axioms:

- Self-consistent trial firing rate `trialFiringRate` (Eq. (3.16)), semi-discrete variational
  system `semiDiscreteVariational`, and equivalence `semiDiscreteVariational_iff_matrix_ode` with
  the nonlinear matrix ODE Eq. (3.29), its linear specialization Eq. (3.30), the linear evolution
  matrix `linearEvolutionMatrix` (`K̂ = Ŝ⁻¹ (Â + Ĉ)`, Eq. (3.31)), and the steady-state
  zero-eigenvalue characterization Eq. (3.32).
- Uniform time grid `timeStep`, `timeGridPoint`, semi-implicit operator `semiImplicitResidual`
  (Eq. (3.27)), and equivalence `fullyDiscreteVariational_iff_linear_system` with the linear
  algebraic update Eq. (3.28).
- LGM (`lgmTestBasis`, `lgmTestSpace`): Gram-matrix identity `massMatrixS_lgm_eq_gramMatrix`,
  positive definiteness `posDef_massMatrixS_lgm`, invertibility `isUnit_massMatrixS_lgm`,
  `L²` least-squares initial projection equivalence
  `initialProjection_lgm_iff_isL2LeastSquaresCoeff` (Eq. (3.26)), and absence of nonzero constants
  (`one_notMem_lgmTestSpace`).
- Modified test space `tildeTestBasis`, `tildeTestSpace` (`Ṽ_N = W_N - {ψ_{k₀}} + {1}`) of
  dimension `2N + 3` containing `1` (`one_mem_tildeTestSpace`, `finrank_tildeTestSpace`).
- MPGM (`mpgmTestBasis`, `mpgmTestSpace`, `V_N = W_N + {1}`): dimension `finrank_mpgmTestSpace =
  2N + 4`, positive definiteness and invertibility of `Ŝᵀ Ŝ` (`posDef_mpgm_normalMatrix`,
  `isUnit_mpgm_normalMatrix`), and Euclidean least-squares normal-equation and evolution-matrix
  characterizations `mpgm_isLeastSquaresSol_iff_normal_eq` and
  `mpgm_isLeastSquaresSol_iff_eq_mpgmEvolutionMatrix` (Eqs. (3.34)–(3.35)).

## Main declarations

- `Papers.arxiv_2305_00275.trialFiringRate`,
  `Papers.arxiv_2305_00275.initialProjectionEq`,
  `Papers.arxiv_2305_00275.semiDiscreteVariational`,
  `Papers.arxiv_2305_00275.semiDiscreteVariational_iff_matrix_ode`,
  `Papers.arxiv_2305_00275.linearEvolutionMatrix`,
  `Papers.arxiv_2305_00275.steadyState_exists_nonzero_iff_hasEigenvalue_zero`.
- `Papers.arxiv_2305_00275.timeStep`, `Papers.arxiv_2305_00275.timeGridPoint`,
  `Papers.arxiv_2305_00275.semiImplicitResidual`,
  `Papers.arxiv_2305_00275.fullyDiscreteVariational`,
  `Papers.arxiv_2305_00275.fullyDiscreteVariational_iff_linear_system`.
- `Papers.arxiv_2305_00275.lgmTestBasis`, `Papers.arxiv_2305_00275.lgmTestSpace`,
  `Papers.arxiv_2305_00275.massMatrixS_lgm_eq_gramMatrix`,
  `Papers.arxiv_2305_00275.posDef_massMatrixS_lgm`,
  `Papers.arxiv_2305_00275.isUnit_massMatrixS_lgm`,
  `Papers.arxiv_2305_00275.initialProjection_lgm_iff_isL2LeastSquaresCoeff`,
  `Papers.arxiv_2305_00275.one_notMem_lgmTestSpace`.
- `Papers.arxiv_2305_00275.tildeTestBasis`, `Papers.arxiv_2305_00275.tildeTestSpace`,
  `Papers.arxiv_2305_00275.one_mem_tildeTestSpace`,
  `Papers.arxiv_2305_00275.mpgmTestBasis`, `Papers.arxiv_2305_00275.mpgmTestSpace`,
  `Papers.arxiv_2305_00275.finrank_mpgmTestSpace`,
  `Papers.arxiv_2305_00275.posDef_mpgm_normalMatrix`,
  `Papers.arxiv_2305_00275.isUnit_mpgm_normalMatrix`,
  `Papers.arxiv_2305_00275.mpgmEvolutionMatrix`,
  `Papers.arxiv_2305_00275.mpgm_isLeastSquaresSol_iff_normal_eq`,
  `Papers.arxiv_2305_00275.mpgm_isLeastSquaresSol_iff_eq_mpgmEvolutionMatrix`.

## Source correspondence

- `scheme.tex`:
  - Eqs. (3.16)–(3.21) (`\label{Nt1}`,
    lines 186–237), Eqs. (3.26)–(3.27) (`\label{eq:initial_vector2}`, lines 260–272), and Eqs.
    (3.29)–(3.32)
    (`\label{eq:SDE_system2}`, lines 339–359): `trialFiringRate`, `initialProjectionEq`,
    `semiDiscreteVariational`, `semiDiscreteVariational_iff_matrix_ode`, `linearEvolutionMatrix`,
    `steadyState_exists_nonzero_iff_hasEigenvalue_zero`.
  - Lines 275–317: `timeStep`, `timeGridPoint`, `semiImplicitResidual`,
    `fullyDiscreteVariational`, `fullyDiscreteVariational_iff_linear_system`.
  - Lines 411–426 and lines 444–460 (LGM, `Ṽ_N`, and MPGM): `lgmTestBasis`,
    `lgmTestSpace`, `tildeTestBasis`, `tildeTestSpace`, `mpgmTestBasis`, `mpgmTestSpace`,
    `mpgmEvolutionMatrix`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_00275

open MeasureTheory Set Filter Topology Polynomial
open scoped Matrix

/-! ### Private Piecewise-Polynomial Off-Reset Integrability and Linearity Helpers -/

private lemma intervalIntegrable_of_piecewise_poly {V_min V_R V_F : ℝ}
    (hL : V_min < V_R) (hR : V_R < V_F) {F θ : ℝ → ℝ} (qL qR : ℝ[X])
    (hqL : ∀ v < V_R, F v = qL.eval v) (hqR : ∀ v > V_R, F v = qR.eval v)
    (hθ : ContinuousOn θ (Icc V_min V_F)) :
    IntervalIntegrable (fun v ↦ F v * θ v) volume V_min V_F := by
  have hV := hL.trans hR
  have hIL : IntervalIntegrable (fun v ↦ F v * θ v) volume V_min V_R := by
    have hcont : ContinuousOn (fun v ↦ qL.eval v * θ v) (uIcc V_min V_R) := by
      rw [uIcc_of_le hL.le]
      exact qL.continuousOn.mul (hθ.mono (Icc_subset_Icc le_rfl hR.le))
    refine hcont.intervalIntegrable.congr_ae ?_
    rw [uIoc_of_le hL.le]
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume V_R),
      ae_restrict_mem measurableSet_Ioc] with v hvne hmem
    rw [hqL v (lt_of_le_of_ne hmem.2 hvne)]
  have hIR : IntervalIntegrable (fun v ↦ F v * θ v) volume V_R V_F := by
    have hcont : ContinuousOn (fun v ↦ qR.eval v * θ v) (uIcc V_R V_F) := by
      rw [uIcc_of_le hR.le]
      exact qR.continuousOn.mul (hθ.mono (Icc_subset_Icc hL.le le_rfl))
    refine hcont.intervalIntegrable.congr fun v hv ↦ ?_
    rw [uIoc_of_le hR.le] at hv
    rw [hqR v hv.1]
  exact hIL.trans hIR

private lemma trialComb_piecewise_derivs (V_min V_R V_F : ℝ) (N : ℕ)
    (u : Fin (2 * N + 3) → ℝ) :
    let p := trialCombination V_min V_R V_F N u
    let pL := trialCombLeftPoly V_min V_R N u
    let pR := trialCombRightPoly V_R V_F N u
    (∀ v < V_R, p v = pL.eval v ∧ deriv p v = pL.derivative.eval v ∧
      deriv (fun w ↦ w * p w) v = (X * pL).derivative.eval v ∧
      deriv (deriv p) v = pL.derivative.derivative.eval v) ∧
    (∀ v > V_R, p v = pR.eval v ∧ deriv p v = pR.derivative.eval v ∧
      deriv (fun w ↦ w * p w) v = (X * pR).derivative.eval v ∧
      deriv (deriv p) v = pR.derivative.derivative.eval v) := by
  intro p pL pR
  have hpL : ∀ w < V_R, p w = pL.eval w := fun w hw ↦ by
    dsimp only [p]
    rw [trialCombination_apply_eq_ite]
    split_ifs
    rfl
  have hpR : ∀ w ≥ V_R, p w = pR.eval w := fun w hw ↦ by
    dsimp only [p]
    rw [trialCombination_apply_eq_ite]
    split_ifs with hlt
    · exact absurd hlt (not_lt.2 hw)
    · rfl
  have hdL : ∀ w < V_R, deriv p w = pL.derivative.eval w := fun w hw ↦
    ((pL.hasDerivAt w).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hw] with z hz using hpL z hz)).deriv
  have hdR : ∀ w > V_R, deriv p w = pR.derivative.eval w := fun w hw ↦
    ((pR.hasDerivAt w).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hw] with z hz using hpR z hz.le)).deriv
  refine ⟨fun v hv ↦ ⟨hpL v hv, hdL v hv, ?_, ?_⟩,
    fun v hv ↦ ⟨hpR v hv.le, hdR v hv, ?_, ?_⟩⟩
  · exact (((X * pL).hasDerivAt v).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hv] with z hz; simp [hpL z hz])).deriv
  · exact ((pL.derivative.hasDerivAt v).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hv] with z hz using hdL z hz)).deriv
  · exact (((X * pR).hasDerivAt v).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hv] with z hz; simp [hpR z hz.le])).deriv
  · exact ((pR.derivative.hasDerivAt v).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hv] with z hz using hdR z hz)).deriv

private lemma hasDerivAt_trialBasis_of_ne (V_min V_R V_F : ℝ) (N : ℕ)
    (k : Fin (2 * N + 3)) {v : ℝ} (hv : v ≠ V_R) :
    DifferentiableAt ℝ (trialBasis V_min V_R V_F N k) v ∧
      DifferentiableAt ℝ (fun w ↦ w * trialBasis V_min V_R V_F N k w) v ∧
      DifferentiableAt ℝ (deriv (trialBasis V_min V_R V_F N k)) v := by
  rw [← trialCombination_single_one]
  let pL := trialCombLeftPoly V_min V_R N (Pi.single k 1)
  let pR := trialCombRightPoly V_R V_F N (Pi.single k 1)
  have h := trialComb_piecewise_derivs V_min V_R V_F N (Pi.single k 1)
  rcases lt_trichotomy v V_R with hlt | rfl | hgt
  · have heq1 : trialCombination V_min V_R V_F N (Pi.single k 1) =ᶠ[𝓝 v] fun z ↦ pL.eval z := by
      filter_upwards [Iio_mem_nhds hlt] with z hz using (h.1 z hz).1
    have heq2 : (fun w ↦ w * trialCombination V_min V_R V_F N (Pi.single k 1) w) =ᶠ[𝓝 v]
        fun z ↦ (X * pL).eval z := by
      filter_upwards [Iio_mem_nhds hlt] with z hz
      have h1z : trialCombination V_min V_R V_F N (Pi.single k 1) z = pL.eval z := (h.1 z hz).1
      rw [h1z, eval_mul, eval_X]
    have heq3 : deriv (trialCombination V_min V_R V_F N (Pi.single k 1)) =ᶠ[𝓝 v]
        fun z ↦ pL.derivative.eval z := by
      filter_upwards [Iio_mem_nhds hlt] with z hz using (h.1 z hz).2.1
    exact ⟨((pL.hasDerivAt v).congr_of_eventuallyEq heq1).differentiableAt,
      (((X * pL).hasDerivAt v).congr_of_eventuallyEq heq2).differentiableAt,
      ((pL.derivative.hasDerivAt v).congr_of_eventuallyEq heq3).differentiableAt⟩
  · exact (hv rfl).elim
  · have heq1 : trialCombination V_min V_R V_F N (Pi.single k 1) =ᶠ[𝓝 v] fun z ↦ pR.eval z := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz using (h.2 z hz).1
    have heq2 : (fun w ↦ w * trialCombination V_min V_R V_F N (Pi.single k 1) w) =ᶠ[𝓝 v]
        fun z ↦ (X * pR).eval z := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      have h1z : trialCombination V_min V_R V_F N (Pi.single k 1) z = pR.eval z := (h.2 z hz).1
      rw [h1z, eval_mul, eval_X]
    have heq3 : deriv (trialCombination V_min V_R V_F N (Pi.single k 1)) =ᶠ[𝓝 v]
        fun z ↦ pR.derivative.eval z := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz using (h.2 z hz).2.1
    exact ⟨((pR.hasDerivAt v).congr_of_eventuallyEq heq1).differentiableAt,
      (((X * pR).hasDerivAt v).congr_of_eventuallyEq heq2).differentiableAt,
      ((pR.derivative.hasDerivAt v).congr_of_eventuallyEq heq3).differentiableAt⟩

private lemma deriv_trialCombination_of_ne (V_min V_R V_F : ℝ) (N : ℕ)
    (u : Fin (2 * N + 3) → ℝ) {v : ℝ} (hv : v ≠ V_R) :
    deriv (trialCombination V_min V_R V_F N u) v =
        ∑ k, u k * deriv (trialBasis V_min V_R V_F N k) v ∧
      deriv (fun w ↦ w * trialCombination V_min V_R V_F N u w) v =
        ∑ k, u k * deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v ∧
      deriv (deriv (trialCombination V_min V_R V_F N u)) v =
        ∑ k, u k * deriv (deriv (trialBasis V_min V_R V_F N k)) v := by
  have hd : ∀ z ≠ V_R, HasDerivAt (trialCombination V_min V_R V_F N u)
      (∑ k, u k * deriv (trialBasis V_min V_R V_F N k) z) z := fun z hz ↦ by
    have heq' : trialCombination V_min V_R V_F N u =
        fun w ↦ ∑ k, u k * trialBasis V_min V_R V_F N k w :=
      funext (trialCombination_def V_min V_R V_F N u)
    rw [heq']
    exact HasDerivAt.fun_sum fun k _ ↦
      ((hasDerivAt_trialBasis_of_ne V_min V_R V_F N k hz).1.hasDerivAt).const_mul (u k)
  have hdx : HasDerivAt (fun w ↦ w * trialCombination V_min V_R V_F N u w)
      (∑ k, u k * deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v) v := by
    have heq : (fun w ↦ w * trialCombination V_min V_R V_F N u w) =
        fun w ↦ ∑ k, u k * (w * trialBasis V_min V_R V_F N k w) := by
      ext w
      rw [trialCombination_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]
    exact HasDerivAt.fun_sum fun k _ ↦
      ((hasDerivAt_trialBasis_of_ne V_min V_R V_F N k hv).2.1.hasDerivAt).const_mul (u k)
  have hdd : HasDerivAt (deriv (trialCombination V_min V_R V_F N u))
      (∑ k, u k * deriv (deriv (trialBasis V_min V_R V_F N k)) v) v := by
    refine (HasDerivAt.fun_sum fun k _ ↦
      ((hasDerivAt_trialBasis_of_ne V_min V_R V_F N k hv).2.2.hasDerivAt).const_mul (u k)
      ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hv] with z hz using (hd z hz).deriv
  exact ⟨(hd v hv).deriv, hdx.deriv, hdd.deriv⟩

private lemma spectral_bilinear_integrals {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N : ℕ) (u : Fin (2 * N + 3) → ℝ) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc V_min V_F)) :
    let p := trialCombination V_min V_R V_F N u
    ((∫ v in V_min..V_F, p v * θ v) =
      ∑ k, u k * ∫ v in V_min..V_F, trialBasis V_min V_R V_F N k v * θ v) ∧
    ((∫ v in V_min..V_F, deriv (fun w ↦ w * p w) v * θ v) =
      ∑ k, u k *
        ∫ v in V_min..V_F, deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v * θ v) ∧
    ((∫ v in V_min..V_F, deriv p v * θ v) =
      ∑ k, u k * ∫ v in V_min..V_F, deriv (trialBasis V_min V_R V_F N k) v * θ v) ∧
    ((∫ v in V_min..V_F, deriv (deriv p) v * θ v) =
      ∑ k, u k * ∫ v in V_min..V_F, deriv (deriv (trialBasis V_min V_R V_F N k)) v * θ v) := by
  intro p
  dsimp only [p]
  have hbasis_int : ∀ k : Fin (2 * N + 3),
      IntervalIntegrable (fun v ↦ trialBasis V_min V_R V_F N k v * θ v) volume V_min V_F ∧
      IntervalIntegrable (fun v ↦ deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v * θ v)
        volume V_min V_F ∧
      IntervalIntegrable (fun v ↦ deriv (trialBasis V_min V_R V_F N k) v * θ v)
        volume V_min V_F ∧
      IntervalIntegrable (fun v ↦ deriv (deriv (trialBasis V_min V_R V_F N k)) v * θ v)
        volume V_min V_F := fun k ↦ by
    simp only [← trialCombination_single_one]
    have hpw := trialComb_piecewise_derivs V_min V_R V_F N (Pi.single k 1)
    exact ⟨intervalIntegrable_of_piecewise_poly hL hR _ _
        (fun v hv ↦ (hpw.1 v hv).1) (fun v hv ↦ (hpw.2 v hv).1) hθ,
      intervalIntegrable_of_piecewise_poly hL hR _ _
        (fun v hv ↦ (hpw.1 v hv).2.2.1) (fun v hv ↦ (hpw.2 v hv).2.2.1) hθ,
      intervalIntegrable_of_piecewise_poly hL hR _ _
        (fun v hv ↦ (hpw.1 v hv).2.1) (fun v hv ↦ (hpw.2 v hv).2.1) hθ,
      intervalIntegrable_of_piecewise_poly hL hR _ _
        (fun v hv ↦ (hpw.1 v hv).2.2.2) (fun v hv ↦ (hpw.2 v hv).2.2.2) hθ⟩
  have hsum : ∀ (g : Fin (2 * N + 3) → ℝ → ℝ),
      (∀ k, IntervalIntegrable (fun v ↦ g k v * θ v) volume V_min V_F) →
      (∫ v in V_min..V_F, (∑ k, u k * g k v) * θ v) =
        ∑ k, u k * ∫ v in V_min..V_F, g k v * θ v := fun g hg ↦ by
    have heq : (fun v ↦ (∑ k, u k * g k v) * θ v) =
        fun v ↦ ∑ k, u k * (g k v * θ v) := by
      ext v; simp [Finset.sum_mul, mul_assoc]
    have hsum_int : ∀ s : Finset (Fin (2 * N + 3)),
        IntervalIntegrable (fun v ↦ ∑ k ∈ s, u k * (g k v * θ v)) volume V_min V_F ∧
          (∫ v in V_min..V_F, ∑ k ∈ s, u k * (g k v * θ v)) =
            ∑ k ∈ s, u k * ∫ v in V_min..V_F, g k v * θ v := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hstep : (fun v ↦ ∑ k ∈ insert a s, u k * (g k v * θ v)) =
            fun v ↦ u a * (g a v * θ v) + ∑ k ∈ s, u k * (g k v * θ v) := by
          ext v; exact Finset.sum_insert ha
        refine ⟨?_, ?_⟩
        · rw [hstep]; exact ((hg a).const_mul (u a)).add ih.1
        · rw [hstep, Finset.sum_insert ha,
            intervalIntegral.integral_add ((hg a).const_mul (u a)) ih.1,
            intervalIntegral.integral_const_mul, ih.2]
    rw [heq]; exact (hsum_int Finset.univ).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [trialCombination_def]
    exact hsum _ (fun k ↦ (hbasis_int k).1)
  · rw [← hsum _ (fun k ↦ (hbasis_int k).2.1)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume V_R] with v hv _
    rw [(deriv_trialCombination_of_ne V_min V_R V_F N u hv).2.1]
  · rw [← hsum _ (fun k ↦ (hbasis_int k).2.2.1)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume V_R] with v hv _
    rw [(deriv_trialCombination_of_ne V_min V_R V_F N u hv).1]
  · rw [← hsum _ (fun k ↦ (hbasis_int k).2.2.2)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume V_R] with v hv _
    rw [(deriv_trialCombination_of_ne V_min V_R V_F N u hv).2.2]

/-! ### Self-Consistent Trial Firing Rate and Semi-Discrete Spectral System -/

/-- Self-consistent mean firing rate `N(t) = -(a₀ λ₃) / (1 + a₁ λ₃)` of a spectral trial vector
`uHat`, where `λ₃ = uHat_{2N+2}` (`scheme.tex`, Eq. (3.16) `\label{Nt1}`, line 193). -/
def trialFiringRate (a₀ a₁ : ℝ) (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) : ℝ :=
  firingRateFromSlope a₀ a₁ (uHat ⟨2 * N + 2, by omega⟩)

lemma trialFiringRate_def (a₀ a₁ : ℝ) (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) :
    trialFiringRate a₀ a₁ N uHat = firingRateFromSlope a₀ a₁ (uHat ⟨2 * N + 2, by omega⟩) := by
  rfl

/-- Agreement between `trialFiringRate` and `firingRate` of the space-time trial expansion
`p_N(v, t) = trialCombination V_min V_R V_F N (uHat t) v` (`scheme.tex`, Eqs. (3.15)–(3.16)). -/
theorem trialFiringRate_eq_firingRate {V_min V_R V_F : ℝ} (hR : V_R < V_F) (a₀ a₁ : ℝ)
    (N : ℕ) (uHat : ℝ → Fin (2 * N + 3) → ℝ) (t : ℝ) :
    trialFiringRate a₀ a₁ N (uHat t) =
      firingRate V_F a₀ a₁ (fun v s ↦ trialCombination V_min V_R V_F N (uHat s) v) t := by
  rw [firingRate_def, boundarySlopeVF_def, derivWithin_trialCombination_V_F hR,
    trialFiringRate_def]

/-- Initial-condition Petrov-Galerkin projection equation `(p_N(·, 0), φ_j) = (p⁰, φ_j)`
(`scheme.tex`, Eq. (3.26) `\label{eq:initial_vector2}`, lines 260–263). -/
def initialProjectionEq {ι : Type*} (V_min V_R V_F : ℝ) (N : ℕ) (φ : ι → ℝ → ℝ)
    (p₀ : ℝ → ℝ) (uHat₀ : Fin (2 * N + 3) → ℝ) : Prop :=
  ∀ j : ι,
    (∫ v in V_min..V_F, trialCombination V_min V_R V_F N uHat₀ v * φ j v) =
      ∫ v in V_min..V_F, p₀ v * φ j v

lemma initialProjectionEq_def {ι : Type*} (V_min V_R V_F : ℝ) (N : ℕ) (φ : ι → ℝ → ℝ)
    (p₀ : ℝ → ℝ) (uHat₀ : Fin (2 * N + 3) → ℝ) :
    initialProjectionEq V_min V_R V_F N φ p₀ uHat₀ ↔
      ∀ j : ι,
        (∫ v in V_min..V_F, trialCombination V_min V_R V_F N uHat₀ v * φ j v) =
          ∫ v in V_min..V_F, p₀ v * φ j v := Iff.rfl

/-- Matrix form `Ŝ uHat₀ = ((p⁰, φ_j))_j` of the initial projection equation Eq. (3.26). -/
theorem initialProjectionEq_iff_mulVec {ι : Type*} {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N : ℕ) {φ : ι → ℝ → ℝ} (hφ : ∀ j, ContinuousOn (φ j) (Icc V_min V_F))
    (p₀ : ℝ → ℝ) (uHat₀ : Fin (2 * N + 3) → ℝ) :
    initialProjectionEq V_min V_R V_F N φ p₀ uHat₀ ↔
      massMatrixS V_min V_R V_F N φ *ᵥ uHat₀ = fun j ↦ ∫ v in V_min..V_F, p₀ v * φ j v := by
  rw [initialProjectionEq_def, funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [(spectral_bilinear_integrals hL hR N uHat₀ (hφ j)).1]
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Integrability and bilinear expansion of `(𝓛 p_N(·, t), θ)` against any continuous test
function `θ` on `[V_min, V_F]` (`scheme.tex`, Eqs. (3.17)–(3.21)). -/
theorem integral_strongTrialResidual_mul {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (a₀ a₁ b : ℝ) (N : ℕ) (timeDom : Set ℝ)
    (uHat : ℝ → Fin (2 * N + 3) → ℝ) {t : ℝ}
    (huHat : DifferentiableWithinAt ℝ uHat timeDom t) (ht : UniqueDiffWithinAt ℝ timeDom t)
    {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc V_min V_F)) :
    let N_t := trialFiringRate a₀ a₁ N (uHat t)
    IntervalIntegrable
        (fun v ↦ strongTrialResidual V_min V_R V_F a₀ a₁ b N timeDom uHat v t * θ v)
        volume V_min V_F ∧
      (∫ v in V_min..V_F,
          strongTrialResidual V_min V_R V_F a₀ a₁ b N timeDom uHat v t * θ v) =
        (∑ k, derivWithin uHat timeDom t k *
            ∫ v in V_min..V_F, trialBasis V_min V_R V_F N k v * θ v) -
          (∑ k, uHat t k *
            ∫ v in V_min..V_F, deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v * θ v) +
          (b * N_t) * (∑ k, uHat t k *
            ∫ v in V_min..V_F, deriv (trialBasis V_min V_R V_F N k) v * θ v) -
          diffusionCoeff a₀ a₁ N_t * (∑ k, uHat t k *
            ∫ v in V_min..V_F, deriv (deriv (trialBasis V_min V_R V_F N k)) v * θ v) := by
  intro N_t
  let u' := derivWithin uHat timeDom t
  let p := trialCombination V_min V_R V_F N (uHat t)
  let pt := trialCombination V_min V_R V_F N u'
  have hpt : ∀ v, derivWithin (fun s ↦ trialCombination V_min V_R V_F N (uHat s) v)
      timeDom t = pt v := fun v ↦ by
    simp only [pt, u', trialCombination_def]
    exact (HasDerivWithinAt.fun_sum fun k _ ↦
      (((ContinuousLinearMap.proj k).hasFDerivAt.comp_hasDerivWithinAt t
        huHat.hasDerivWithinAt).mul_const _).congr_deriv
        (by rw [← huHat.hasDerivWithinAt.derivWithin ht]; rfl)).derivWithin ht
  have hNt : firingRate V_F a₀ a₁ (fun w s ↦ trialCombination V_min V_R V_F N (uHat s) w) t =
      N_t := (trialFiringRate_eq_firingRate hR a₀ a₁ N uHat t).symm
  have hpw_u := trialComb_piecewise_derivs V_min V_R V_F N (uHat t)
  have hpw_u' := trialComb_piecewise_derivs V_min V_R V_F N u'
  have hI1 : IntervalIntegrable (fun v ↦ pt v * θ v) volume V_min V_F :=
    intervalIntegrable_of_piecewise_poly hL hR _ _
      (fun v hv ↦ (hpw_u'.1 v hv).1) (fun v hv ↦ (hpw_u'.2 v hv).1) hθ
  have hI2 : IntervalIntegrable (fun v ↦ deriv (fun w ↦ w * p w) v * θ v) volume V_min V_F :=
    intervalIntegrable_of_piecewise_poly hL hR _ _
      (fun v hv ↦ (hpw_u.1 v hv).2.2.1) (fun v hv ↦ (hpw_u.2 v hv).2.2.1) hθ
  have hI3 : IntervalIntegrable (fun v ↦ deriv p v * θ v) volume V_min V_F :=
    intervalIntegrable_of_piecewise_poly hL hR _ _
      (fun v hv ↦ (hpw_u.1 v hv).2.1) (fun v hv ↦ (hpw_u.2 v hv).2.1) hθ
  have hI4 : IntervalIntegrable (fun v ↦ deriv (deriv p) v * θ v) volume V_min V_F :=
    intervalIntegrable_of_piecewise_poly hL hR _ _
      (fun v hv ↦ (hpw_u.1 v hv).2.2.2) (fun v hv ↦ (hpw_u.2 v hv).2.2.2) hθ
  let G : ℝ → ℝ := fun v ↦
    pt v * θ v - deriv (fun w ↦ w * p w) v * θ v +
      (b * N_t) * (deriv p v * θ v) - diffusionCoeff a₀ a₁ N_t * (deriv (deriv p) v * θ v)
  have hIG : IntervalIntegrable G volume V_min V_F :=
    ((hI1.sub hI2).add (hI3.const_mul _)).sub (hI4.const_mul _)
  have hae : (fun v ↦ strongTrialResidual V_min V_R V_F a₀ a₁ b N timeDom uHat v t * θ v) =ᵐ[
      volume] G := by
    filter_upwards [Measure.ae_ne volume V_R] with v hv
    have hdiff : DifferentiableAt ℝ p v ∧ DifferentiableAt ℝ (fun w ↦ w * p w) v := by
      rcases lt_trichotomy v V_R with hlt | rfl | hgt
      · exact ⟨(((trialCombLeftPoly V_min V_R N (uHat t)).hasDerivAt v).congr_of_eventuallyEq
            (by filter_upwards [Iio_mem_nhds hlt] with z hz using (hpw_u.1 z hz).1)
            ).differentiableAt,
          (((X * trialCombLeftPoly V_min V_R N (uHat t)).hasDerivAt v).congr_of_eventuallyEq
            (by filter_upwards [Iio_mem_nhds hlt] with z hz
                have h1z : p z = (trialCombLeftPoly V_min V_R N (uHat t)).eval z := (hpw_u.1 z hz).1
                rw [h1z, eval_mul, eval_X])
            ).differentiableAt⟩
      · exact (hv rfl).elim
      · exact ⟨(((trialCombRightPoly V_R V_F N (uHat t)).hasDerivAt v).congr_of_eventuallyEq
            (by filter_upwards [Ioi_mem_nhds hgt] with z hz using (hpw_u.2 z hz).1)
            ).differentiableAt,
          (((X * trialCombRightPoly V_R V_F N (uHat t)).hasDerivAt v).congr_of_eventuallyEq
            (by filter_upwards [Ioi_mem_nhds hgt] with z hz
                have h1z : p z = (trialCombRightPoly V_R V_F N (uHat t)).eval z := (hpw_u.2 z hz).1
                rw [h1z, eval_mul, eval_X])
            ).differentiableAt⟩
    have hdr : deriv (fun w ↦ driftCoeff b N_t w * p w) v =
        -deriv (fun w ↦ w * p w) v + (b * N_t) * deriv p v := by
      have heq : (fun w ↦ driftCoeff b N_t w * p w) =
          fun w ↦ -(w * p w) + (b * N_t) * p w := by
        ext w; rw [driftCoeff_def]; ring
      rw [heq]
      exact (hdiff.2.hasDerivAt.neg.add (hdiff.1.hasDerivAt.const_mul (b * N_t))).deriv
    rw [strongTrialResidual_def]; dsimp only
    rw [hNt, hpt v]; change (pt v + deriv (fun w ↦ driftCoeff b N_t w * p w) v -
      diffusionCoeff a₀ a₁ N_t * deriv (deriv p) v) * θ v = G v
    rw [hdr]; dsimp only [G]; ring
  have h411 : (∫ v in V_min..V_F,
      strongTrialResidual V_min V_R V_F a₀ a₁ b N timeDom uHat v t * θ v) =
      ∫ v in V_min..V_F, G v := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with v hv _
    exact hv
  refine ⟨hIG.congr_ae (ae_restrict_of_ae hae.symm), ?_⟩
  rw [h411]
  dsimp only [G]
  rw [intervalIntegral.integral_sub ((hI1.sub hI2).add (hI3.const_mul _)) (hI4.const_mul _),
    intervalIntegral.integral_add (hI1.sub hI2) (hI3.const_mul _),
    intervalIntegral.integral_sub hI1 hI2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    (spectral_bilinear_integrals hL hR N u' hθ).1,
    (spectral_bilinear_integrals hL hR N (uHat t) hθ).2.1,
    (spectral_bilinear_integrals hL hR N (uHat t) hθ).2.2.1,
    (spectral_bilinear_integrals hL hR N (uHat t) hθ).2.2.2]

/-- Semi-discrete Petrov-Galerkin variational condition `(𝓛 p_N(·, t), φ_j) = 0` for all `j`
(`scheme.tex`, Eqs. (3.17)–(3.18) and Eq. (3.27) `\label{eq:variational_form2}`, line 270). -/
def semiDiscreteVariational {ι : Type*} (V_min V_R V_F a₀ a₁ b : ℝ) (N : ℕ)
    (φ : ι → ℝ → ℝ) (timeDom : Set ℝ) (uHat : ℝ → Fin (2 * N + 3) → ℝ) (t : ℝ) : Prop :=
  ∀ j : ι,
    (∫ v in V_min..V_F,
      strongTrialResidual V_min V_R V_F a₀ a₁ b N timeDom uHat v t * φ j v) = 0

lemma semiDiscreteVariational_def {ι : Type*} (V_min V_R V_F a₀ a₁ b : ℝ) (N : ℕ)
    (φ : ι → ℝ → ℝ) (timeDom : Set ℝ) (uHat : ℝ → Fin (2 * N + 3) → ℝ) (t : ℝ) :
    semiDiscreteVariational V_min V_R V_F a₀ a₁ b N φ timeDom uHat t ↔
      ∀ j : ι,
        (∫ v in V_min..V_F,
          strongTrialResidual V_min V_R V_F a₀ a₁ b N timeDom uHat v t * φ j v) = 0 := Iff.rfl

/-- Agreement between `semiDiscreteVariational` and `variationalForm` on `H¹(V_min, V_F)` test
functions (`scheme.tex`, lines 27, 200–206, 266–272). -/
theorem semiDiscreteVariational_h1_iff_variationalForm {ι : Type*} {V_min V_R V_F : ℝ}
    (hL : V_min < V_R) (hR : V_R < V_F) (a₀ a₁ b : ℝ) (N : ℕ) (Φ : ι → H1Space V_min V_F)
    (timeDom : Set ℝ) (uHat : ℝ → Fin (2 * N + 3) → ℝ) {t : ℝ}
    (huHat : DifferentiableWithinAt ℝ uHat timeDom t) (ht : UniqueDiffWithinAt ℝ timeDom t) :
    semiDiscreteVariational V_min V_R V_F a₀ a₁ b N
        (fun j ↦ h1Eval (hL.trans hR) (Φ j)) timeDom uHat t ↔
      ∀ j : ι, variationalForm (hL.trans hR) V_R a₀ a₁ b timeDom
        (fun s ↦ trialToH1ZeroCLM hL hR N (uHat s)) t (Φ j) = 0 := by
  have hV := hL.trans hR
  refine forall_congr' fun j ↦ ?_
  have hI := (integral_strongTrialResidual_mul hL hR a₀ a₁ b N timeDom uHat huHat ht
    (continuous_h1Eval hV (Φ j)).continuousOn).1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hI.mono_set (by rw [uIcc_of_le hL.le, uIcc_of_le hV.le]; exact Icc_subset_Icc le_rfl hR.le))
    (hI.mono_set (by rw [uIcc_of_le hR.le, uIcc_of_le hV.le]; exact Icc_subset_Icc hL.le le_rfl)),
    trialResidual_piecewise_integral_eq_variationalForm hL hR a₀ a₁ b N timeDom uHat huHat ht
      (Φ j)]

/-- Exact equivalence between the semi-discrete variational problem `(𝓛 p_N, φ_j) = 0` and the
nonlinear matrix ODE `Ŝ ∂_t P̂ = (Â - b N(t) B̂ + a(N(t)) Ĉ) P̂` (`scheme.tex`, Eq. (3.21)
`\label{eq:nonlinear_sde}` and Eq. (3.29) `\label{eq:SDE_system2}`, line 342). -/
theorem semiDiscreteVariational_iff_matrix_ode {ι : Type*} {V_min V_R V_F : ℝ}
    (hL : V_min < V_R) (hR : V_R < V_F) (a₀ a₁ b : ℝ) (N : ℕ) {φ : ι → ℝ → ℝ}
    (hφ : ∀ j : ι, ContinuousOn (φ j) (Icc V_min V_F)) (timeDom : Set ℝ)
    (uHat : ℝ → Fin (2 * N + 3) → ℝ) {t : ℝ}
    (huHat : DifferentiableWithinAt ℝ uHat timeDom t) (ht : UniqueDiffWithinAt ℝ timeDom t) :
    semiDiscreteVariational V_min V_R V_F a₀ a₁ b N φ timeDom uHat t ↔
      let N_t := trialFiringRate a₀ a₁ N (uHat t)
      massMatrixS V_min V_R V_F N φ *ᵥ derivWithin uHat timeDom t =
        (driftMatrixA V_min V_R V_F N φ - (b * N_t) • convMatrixB V_min V_R V_F N φ +
          diffusionCoeff a₀ a₁ N_t • diffMatrixC V_min V_R V_F N φ) *ᵥ uHat t := by
  rw [semiDiscreteVariational_def, funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [(integral_strongTrialResidual_mul hL hR a₀ a₁ b N timeDom uHat huHat ht (hφ j)).2]
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, massMatrixS_apply, driftMatrixA_apply, convMatrixB_apply, diffMatrixC_apply]
  constructor <;> intro h
  · have h' : (∑ k, derivWithin uHat timeDom t k *
        ∫ v in V_min..V_F, trialBasis V_min V_R V_F N k v * φ j v) =
      (∑ k, uHat t k *
        ∫ v in V_min..V_F, deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v * φ j v) -
      (b * trialFiringRate a₀ a₁ N (uHat t)) * (∑ k, uHat t k *
        ∫ v in V_min..V_F, deriv (trialBasis V_min V_R V_F N k) v * φ j v) +
      diffusionCoeff a₀ a₁ (trialFiringRate a₀ a₁ N (uHat t)) * (∑ k, uHat t k *
        ∫ v in V_min..V_F, deriv (deriv (trialBasis V_min V_R V_F N k)) v * φ j v) := by linarith
    calc ∑ x, (∫ v in V_min..V_F, trialBasis V_min V_R V_F N x v * φ j v) *
            derivWithin uHat timeDom t x
        = ∑ k, derivWithin uHat timeDom t k *
            ∫ v in V_min..V_F, trialBasis V_min V_R V_F N k v * φ j v :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = _ := by
          rw [h', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · have h' : (∑ k, derivWithin uHat timeDom t k *
        ∫ v in V_min..V_F, trialBasis V_min V_R V_F N k v * φ j v) =
      (∑ k, uHat t k *
        ∫ v in V_min..V_F, deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v * φ j v) -
      (b * trialFiringRate a₀ a₁ N (uHat t)) * (∑ k, uHat t k *
        ∫ v in V_min..V_F, deriv (trialBasis V_min V_R V_F N k) v * φ j v) +
      diffusionCoeff a₀ a₁ (trialFiringRate a₀ a₁ N (uHat t)) * (∑ k, uHat t k *
        ∫ v in V_min..V_F, deriv (deriv (trialBasis V_min V_R V_F N k)) v * φ j v) := by
      calc ∑ k, derivWithin uHat timeDom t k *
              ∫ v in V_min..V_F, trialBasis V_min V_R V_F N k v * φ j v
          = ∑ x, (∫ v in V_min..V_F, trialBasis V_min V_R V_F N x v * φ j v) *
              derivWithin uHat timeDom t x :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = _ := by
            rw [h, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith

/-- Linear specialization (`a₀ = 1, a₁ = 0, b = 0`, so `a(N) = 1`) reducing Eq. (3.29) to
`Ŝ ∂_t P̂ = (Â + Ĉ) P̂` (`scheme.tex`, Eq. (3.30) `\label{eq:linear_system2}`, line 347). -/
theorem semiDiscreteVariational_linear_iff_matrix_ode {ι : Type*} {V_min V_R V_F : ℝ}
    (hL : V_min < V_R) (hR : V_R < V_F) (N : ℕ) {φ : ι → ℝ → ℝ}
    (hφ : ∀ j : ι, ContinuousOn (φ j) (Icc V_min V_F)) (timeDom : Set ℝ)
    (uHat : ℝ → Fin (2 * N + 3) → ℝ) {t : ℝ}
    (huHat : DifferentiableWithinAt ℝ uHat timeDom t) (ht : UniqueDiffWithinAt ℝ timeDom t) :
    semiDiscreteVariational V_min V_R V_F 1 0 0 N φ timeDom uHat t ↔
      massMatrixS V_min V_R V_F N φ *ᵥ derivWithin uHat timeDom t =
        (driftMatrixA V_min V_R V_F N φ + diffMatrixC V_min V_R V_F N φ) *ᵥ uHat t := by
  simpa using semiDiscreteVariational_iff_matrix_ode hL hR 1 0 0 N hφ timeDom uHat huHat ht

/-- Linear semi-discrete evolution matrix `K̂ = Ŝ⁻¹ (Â + Ĉ)` of order `2N + 3`
(`scheme.tex`, Eq. (3.31) `\label{eq:linear_system3}`, lines 349–353). -/
def linearEvolutionMatrix (V_min V_R V_F : ℝ) (N : ℕ) (φ : Fin (2 * N + 3) → ℝ → ℝ) :
    Matrix (Fin (2 * N + 3)) (Fin (2 * N + 3)) ℝ :=
  (massMatrixS V_min V_R V_F N φ)⁻¹ *
    (driftMatrixA V_min V_R V_F N φ + diffMatrixC V_min V_R V_F N φ)

lemma linearEvolutionMatrix_def (V_min V_R V_F : ℝ) (N : ℕ) (φ : Fin (2 * N + 3) → ℝ → ℝ) :
    linearEvolutionMatrix V_min V_R V_F N φ =
      (massMatrixS V_min V_R V_F N φ)⁻¹ *
        (driftMatrixA V_min V_R V_F N φ + diffMatrixC V_min V_R V_F N φ) := by rfl

/-- When `Ŝ` is invertible (`IsUnit Ŝ`), `Ŝ dP = (Â + Ĉ) P` is equivalent to `dP = K̂ P`
(`scheme.tex`, Eqs. (3.30)–(3.31), lines 347–353). -/
theorem linear_matrix_ode_iff_eq_linearEvolutionMatrix {V_min V_R V_F : ℝ} {N : ℕ}
    {φ : Fin (2 * N + 3) → ℝ → ℝ} (hS : IsUnit (massMatrixS V_min V_R V_F N φ))
    (P dP : Fin (2 * N + 3) → ℝ) :
    massMatrixS V_min V_R V_F N φ *ᵥ dP =
        (driftMatrixA V_min V_R V_F N φ + diffMatrixC V_min V_R V_F N φ) *ᵥ P ↔
      dP = linearEvolutionMatrix V_min V_R V_F N φ *ᵥ P := by
  have hdet : IsUnit (massMatrixS V_min V_R V_F N φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hS
  rw [linearEvolutionMatrix_def, ← Matrix.mulVec_mulVec]
  constructor <;> intro h
  · rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Steady-state zero-eigenvalue characterization (`scheme.tex`, Eq. (3.32) `\label{eq:steady}`,
lines 356–359): `K̂ P_∞ = 0` has a nonzero steady-state solution `P_∞ ≠ 0` if and only if `K̂`
has eigenvalue `0`. -/
theorem steadyState_exists_nonzero_iff_hasEigenvalue_zero (V_min V_R V_F : ℝ) (N : ℕ)
    (φ : Fin (2 * N + 3) → ℝ → ℝ) :
    (∃ P_inf : Fin (2 * N + 3) → ℝ, P_inf ≠ 0 ∧
        linearEvolutionMatrix V_min V_R V_F N φ *ᵥ P_inf = 0) ↔
      Module.End.HasEigenvalue
        (Matrix.toLin' (linearEvolutionMatrix V_min V_R V_F N φ)) 0 := by
  constructor
  · rintro ⟨P_inf, hne, hmul⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨?_, hne⟩)
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hmul, zero_smul]
  · intro h
    obtain ⟨P_inf, hv⟩ := h.exists_hasEigenvector
    obtain ⟨hmem, hne⟩ := Module.End.hasEigenvector_iff.1 hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, zero_smul] at hmem
    exact ⟨P_inf, hne, hmem⟩

/-! ### Fully Discrete Semi-Implicit Spectral Scheme (Section 3.1.2) -/

/-- Uniform time-discretization step size `Δt = T_max / n_t` (`scheme.tex`, line 277). -/
def timeStep (T_max : ℝ) (n_t : ℕ) : ℝ :=
  T_max / (n_t : ℝ)

lemma timeStep_def (T_max : ℝ) (n_t : ℕ) : timeStep T_max n_t = T_max / (n_t : ℝ) := by rfl

/-- Positivity of `timeStep T_max n_t` when `T_max > 0` and `n_t > 0`. -/
lemma timeStep_pos {T_max : ℝ} {n_t : ℕ} (hT : 0 < T_max) (hn : 0 < n_t) :
    0 < timeStep T_max n_t :=
  div_pos hT (Nat.cast_pos.2 hn)

/-- Uniform time grid point `t^n = n Δt` for `n = 0, 1, ..., n_t` (`scheme.tex`, line 281). -/
def timeGridPoint (T_max : ℝ) (n_t n : ℕ) : ℝ :=
  (n : ℝ) * timeStep T_max n_t

lemma timeGridPoint_def (T_max : ℝ) (n_t n : ℕ) :
    timeGridPoint T_max n_t n = (n : ℝ) * timeStep T_max n_t := by rfl

@[simp] lemma timeGridPoint_zero (T_max : ℝ) (n_t : ℕ) : timeGridPoint T_max n_t 0 = 0 := by
  simp [timeGridPoint]

lemma timeGridPoint_last (T_max : ℝ) {n_t : ℕ} (hn : n_t ≠ 0) :
    timeGridPoint T_max n_t n_t = T_max := by
  rw [timeGridPoint_def, timeStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]

/-- Semi-implicit time-discretized Fokker-Planck residual `L̃ p_N^{n+1}(v)` with explicit firing
rate `N(t^n) = trialFiringRate a₀ a₁ N P_curr` (`scheme.tex`, Eq. (3.27)
`\label{eq:semi_implicit}`, lines 289–290). -/
def semiImplicitResidual (V_min V_R V_F a₀ a₁ b dt : ℝ) (N : ℕ)
    (P_curr P_next : Fin (2 * N + 3) → ℝ) (v : ℝ) : ℝ :=
  let p_curr := trialCombination V_min V_R V_F N P_curr
  let p_next := trialCombination V_min V_R V_F N P_next
  let N_n := trialFiringRate a₀ a₁ N P_curr
  (p_next v - p_curr v) / dt -
    deriv (fun w ↦ w * p_next w) v +
    b * N_n * deriv p_next v -
    diffusionCoeff a₀ a₁ N_n * deriv (deriv p_next) v

lemma semiImplicitResidual_def (V_min V_R V_F a₀ a₁ b dt : ℝ) (N : ℕ)
    (P_curr P_next : Fin (2 * N + 3) → ℝ) (v : ℝ) :
    semiImplicitResidual V_min V_R V_F a₀ a₁ b dt N P_curr P_next v =
      let p_curr := trialCombination V_min V_R V_F N P_curr
      let p_next := trialCombination V_min V_R V_F N P_next
      let N_n := trialFiringRate a₀ a₁ N P_curr
      (p_next v - p_curr v) / dt -
        deriv (fun w ↦ w * p_next w) v +
        b * N_n * deriv p_next v -
        diffusionCoeff a₀ a₁ N_n * deriv (deriv p_next) v := by rfl

/-- Fully discrete semi-implicit variational step `(L̃ p_N^{n+1}, φ_j) = 0` for all `j`
(`scheme.tex`, Eq. (3.28) `\label{eq:variational_form3}`, lines 295–300). -/
def fullyDiscreteVariational {ι : Type*} (V_min V_R V_F a₀ a₁ b dt : ℝ) (N : ℕ)
    (φ : ι → ℝ → ℝ) (P_curr P_next : Fin (2 * N + 3) → ℝ) : Prop :=
  ∀ j : ι,
    (∫ v in V_min..V_F,
      semiImplicitResidual V_min V_R V_F a₀ a₁ b dt N P_curr P_next v * φ j v) = 0

lemma fullyDiscreteVariational_def {ι : Type*} (V_min V_R V_F a₀ a₁ b dt : ℝ) (N : ℕ)
    (φ : ι → ℝ → ℝ) (P_curr P_next : Fin (2 * N + 3) → ℝ) :
    fullyDiscreteVariational V_min V_R V_F a₀ a₁ b dt N φ P_curr P_next ↔
      ∀ j : ι,
        (∫ v in V_min..V_F,
          semiImplicitResidual V_min V_R V_F a₀ a₁ b dt N P_curr P_next v * φ j v) = 0 :=
  Iff.rfl

/-- Exact equivalence between the fully discrete variational formulation `(L̃ p_N^{n+1}, φ_j) = 0`
and the linear system `((1 / Δt) Ŝ - Â + b N(t^n) B̂ - a(N(t^n)) Ĉ) P̂^{n+1} = (1 / Δt) Ŝ P̂^n`
(`scheme.tex`, Eq. (3.28) `\label{eq:system2}`, line 316). -/
theorem fullyDiscreteVariational_iff_linear_system {ι : Type*} {V_min V_R V_F : ℝ}
    (hL : V_min < V_R) (hR : V_R < V_F) (a₀ a₁ b dt : ℝ) (N : ℕ) {φ : ι → ℝ → ℝ}
    (hφ : ∀ j : ι, ContinuousOn (φ j) (Icc V_min V_F))
    (P_curr P_next : Fin (2 * N + 3) → ℝ) :
    fullyDiscreteVariational V_min V_R V_F a₀ a₁ b dt N φ P_curr P_next ↔
      let N_n := trialFiringRate a₀ a₁ N P_curr
      let S := massMatrixS V_min V_R V_F N φ
      ((1 / dt) • S - driftMatrixA V_min V_R V_F N φ +
          (b * N_n) • convMatrixB V_min V_R V_F N φ -
          diffusionCoeff a₀ a₁ N_n • diffMatrixC V_min V_R V_F N φ) *ᵥ P_next =
        ((1 / dt) • S) *ᵥ P_curr := by
  rw [fullyDiscreteVariational_def, funext_iff]
  refine forall_congr' fun j ↦ ?_
  let p_curr := trialCombination V_min V_R V_F N P_curr
  let p_next := trialCombination V_min V_R V_F N P_next
  let N_n := trialFiringRate a₀ a₁ N P_curr
  have hpw_c := trialComb_piecewise_derivs V_min V_R V_F N P_curr
  have hpw_n := trialComb_piecewise_derivs V_min V_R V_F N P_next
  have hIc : IntervalIntegrable (fun v ↦ p_curr v * φ j v) volume V_min V_F :=
    intervalIntegrable_of_piecewise_poly hL hR _ _
      (fun v hv ↦ (hpw_c.1 v hv).1) (fun v hv ↦ (hpw_c.2 v hv).1) (hφ j)
  have hIn : IntervalIntegrable (fun v ↦ p_next v * φ j v) volume V_min V_F :=
    intervalIntegrable_of_piecewise_poly hL hR _ _
      (fun v hv ↦ (hpw_n.1 v hv).1) (fun v hv ↦ (hpw_n.2 v hv).1) (hφ j)
  have hIx : IntervalIntegrable (fun v ↦ deriv (fun w ↦ w * p_next w) v * φ j v)
      volume V_min V_F :=
    intervalIntegrable_of_piecewise_poly hL hR _ _
      (fun v hv ↦ (hpw_n.1 v hv).2.2.1) (fun v hv ↦ (hpw_n.2 v hv).2.2.1) (hφ j)
  have hId : IntervalIntegrable (fun v ↦ deriv p_next v * φ j v) volume V_min V_F :=
    intervalIntegrable_of_piecewise_poly hL hR _ _
      (fun v hv ↦ (hpw_n.1 v hv).2.1) (fun v hv ↦ (hpw_n.2 v hv).2.1) (hφ j)
  have hIdd : IntervalIntegrable (fun v ↦ deriv (deriv p_next) v * φ j v) volume V_min V_F :=
    intervalIntegrable_of_piecewise_poly hL hR _ _
      (fun v hv ↦ (hpw_n.1 v hv).2.2.2) (fun v hv ↦ (hpw_n.2 v hv).2.2.2) (hφ j)
  have heq : (fun v ↦ semiImplicitResidual V_min V_R V_F a₀ a₁ b dt N P_curr P_next v * φ j v) =
      fun v ↦ ((1 / dt) * (p_next v * φ j v) - (1 / dt) * (p_curr v * φ j v)) -
        deriv (fun w ↦ w * p_next w) v * φ j v +
        (b * N_n) * (deriv p_next v * φ j v) -
        diffusionCoeff a₀ a₁ N_n * (deriv (deriv p_next) v * φ j v) := by
    ext v; rw [semiImplicitResidual_def]; dsimp only; ring
  rw [heq,
    intervalIntegral.integral_sub
      ((((hIn.const_mul _).sub (hIc.const_mul _)).sub hIx).add (hId.const_mul _))
      (hIdd.const_mul _),
    intervalIntegral.integral_add
      (((hIn.const_mul _).sub (hIc.const_mul _)).sub hIx) (hId.const_mul _),
    intervalIntegral.integral_sub ((hIn.const_mul _).sub (hIc.const_mul _)) hIx,
    intervalIntegral.integral_sub (hIn.const_mul _) (hIc.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    (spectral_bilinear_integrals hL hR N P_next (hφ j)).1,
    (spectral_bilinear_integrals hL hR N P_curr (hφ j)).1,
    (spectral_bilinear_integrals hL hR N P_next (hφ j)).2.1,
    (spectral_bilinear_integrals hL hR N P_next (hφ j)).2.2.1,
    (spectral_bilinear_integrals hL hR N P_next (hφ j)).2.2.2]
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, massMatrixS_apply, driftMatrixA_apply, convMatrixB_apply, diffMatrixC_apply,
    Finset.mul_sum]
  have hLHS : ∑ x, ((1 / dt * ∫ v in V_min..V_F, trialBasis V_min V_R V_F N x v * φ j v) -
        (∫ v in V_min..V_F, deriv (fun w ↦ w * trialBasis V_min V_R V_F N x w) v * φ j v) +
        b * N_n * (∫ v in V_min..V_F, deriv (trialBasis V_min V_R V_F N x) v * φ j v) -
        diffusionCoeff a₀ a₁ N_n *
          ∫ v in V_min..V_F, deriv (deriv (trialBasis V_min V_R V_F N x)) v * φ j v) * P_next x =
      (∑ k, 1 / dt * (P_next k * ∫ v in V_min..V_F, trialBasis V_min V_R V_F N k v * φ j v)) -
      (∑ k, P_next k *
        ∫ v in V_min..V_F, deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v * φ j v) +
      (∑ k, b * N_n * (P_next k *
        ∫ v in V_min..V_F, deriv (trialBasis V_min V_R V_F N k) v * φ j v)) -
      (∑ k, diffusionCoeff a₀ a₁ N_n * (P_next k *
        ∫ v in V_min..V_F, deriv (deriv (trialBasis V_min V_R V_F N k)) v * φ j v)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hRHS : (∑ x, 1 / dt * (∫ v in V_min..V_F, trialBasis V_min V_R V_F N x v * φ j v) *
        P_curr x) =
      ∑ k, 1 / dt * (P_curr k * ∫ v in V_min..V_F, trialBasis V_min V_R V_F N k v * φ j v) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  change _ = 0 ↔ _ = _
  rw [hLHS, hRHS]
  constructor <;> intro h <;> linarith

/-! ### Legendre-Galerkin Method (`V_N = W_N`, Section 3.2) -/

/-- Test basis `{φ_j} = {ψ_j}` of the Legendre-Galerkin Method (`scheme.tex`, line 414). -/
def lgmTestBasis (V_min V_R V_F : ℝ) (N : ℕ) : Fin (2 * N + 3) → ℝ → ℝ :=
  trialBasis V_min V_R V_F N

lemma lgmTestBasis_def (V_min V_R V_F : ℝ) (N : ℕ) :
    lgmTestBasis V_min V_R V_F N = trialBasis V_min V_R V_F N := by rfl

/-- Test function space `V_N = W_N` of the Legendre-Galerkin Method (`scheme.tex`, line 414). -/
def lgmTestSpace (V_min V_R V_F : ℝ) (N : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  trialSpace V_min V_R V_F N

lemma lgmTestSpace_def (V_min V_R V_F : ℝ) (N : ℕ) :
    lgmTestSpace V_min V_R V_F N = trialSpace V_min V_R V_F N := by rfl

/-- The LGM mass matrix `Ŝ` equals the `L²(V_min, V_F)` Gram matrix of `trialBasis`. -/
theorem massMatrixS_lgm_eq_gramMatrix (V_min V_R V_F : ℝ) (N : ℕ) :
    massMatrixS V_min V_R V_F N (lgmTestBasis V_min V_R V_F N) =
      MeasureTheory.gramMatrix V_min V_F (trialBasis V_min V_R V_F N) := by
  ext j k
  simp [massMatrixS_apply, lgmTestBasis_def, MeasureTheory.gramMatrix_apply, mul_comm]

/-- Positive definiteness of the LGM mass matrix `Ŝ` when `V_min < V_R < V_F` (`scheme.tex`,
lines 180, 349). -/
theorem posDef_massMatrixS_lgm {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) : (massMatrixS V_min V_R V_F N (lgmTestBasis V_min V_R V_F N)).PosDef := by
  rw [massMatrixS_lgm_eq_gramMatrix]
  exact (MeasureTheory.posDef_gramMatrix_iff_linearIndependent (hL.trans hR)
    fun i ↦ (continuous_trialBasis hL hR N i).continuousOn).2
    (linearIndependent_trialBasis_restrict_Icc hL hR N)

/-- Invertibility (`IsUnit`) of the LGM mass matrix `Ŝ` when `V_min < V_R < V_F`. -/
theorem isUnit_massMatrixS_lgm {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) : IsUnit (massMatrixS V_min V_R V_F N (lgmTestBasis V_min V_R V_F N)) :=
  (posDef_massMatrixS_lgm hL hR N).isUnit

/-- Exact equivalence between the LGM initial projection equation Eq. (3.26)
(`eq:initial_vector2`) and `MeasureTheory.IsL2LeastSquaresCoeff` (`scheme.tex`, lines 260–263). -/
theorem initialProjection_lgm_iff_isL2LeastSquaresCoeff {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N : ℕ) {p₀ : ℝ → ℝ} (hp₀ : ContinuousOn p₀ (Icc V_min V_F))
    (uHat₀ : Fin (2 * N + 3) → ℝ) :
    initialProjectionEq V_min V_R V_F N (lgmTestBasis V_min V_R V_F N) p₀ uHat₀ ↔
      MeasureTheory.IsL2LeastSquaresCoeff V_min V_F p₀
        (trialBasis V_min V_R V_F N) uHat₀ := by
  have hφ : ∀ j, ContinuousOn (trialBasis V_min V_R V_F N j) (Icc V_min V_F) :=
    fun j ↦ (continuous_trialBasis hL hR N j).continuousOn
  have hφ_lgm : ∀ j, ContinuousOn (lgmTestBasis V_min V_R V_F N j) (Icc V_min V_F) := hφ
  rw [initialProjectionEq_iff_mulVec hL hR N hφ_lgm, massMatrixS_lgm_eq_gramMatrix,
    lgmTestBasis_def, ← MeasureTheory.momentVec_def,
    MeasureTheory.isL2LeastSquaresCoeff_iff_normalEq (hL.trans hR).le hp₀ hφ]

/-- Unique solvability of the LGM `L²` initial projection Eq. (3.26) (`scheme.tex`, line 180). -/
theorem existsUnique_initialProjection_lgm {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N : ℕ) {p₀ : ℝ → ℝ} (hp₀ : ContinuousOn p₀ (Icc V_min V_F)) :
    ∃! uHat₀ : Fin (2 * N + 3) → ℝ,
      initialProjectionEq V_min V_R V_F N (lgmTestBasis V_min V_R V_F N) p₀ uHat₀ := by
  simp_rw [initialProjection_lgm_iff_isL2LeastSquaresCoeff hL hR N hp₀]
  exact MeasureTheory.existsUnique_isL2LeastSquaresCoeff (hL.trans hR) hp₀
    (fun i ↦ (continuous_trialBasis hL hR N i).continuousOn)
    (linearIndependent_trialBasis_restrict_Icc hL hR N)

/-- The LGM test space `V_N = W_N` does not contain the constant function `1` (`scheme.tex`,
line 418). -/
theorem one_notMem_lgmTestSpace {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) : (fun _ : ℝ ↦ (1 : ℝ)) ∉ lgmTestSpace V_min V_R V_F N := by
  rw [lgmTestSpace_def, const_mem_trialSpace_iff hL hR]
  exact one_ne_zero

/-! ### Modified Constant-Replacement Test Space `Ṽ_N = W_N - {ψ_{k₀}} + {1}` (Section 3.2) -/

/-- Test basis of `Ṽ_N = W_N - {ψ_{k₀}} + {1}` obtained by replacing `ψ_{k₀}` with `1`
(`scheme.tex`, Eq. (3.33) `\label{tildeV}`, lines 421–426). -/
def tildeTestBasis (V_min V_R V_F : ℝ) (N : ℕ) (k₀ : Fin (2 * N + 3)) :
    Fin (2 * N + 3) → ℝ → ℝ :=
  Function.update (trialBasis V_min V_R V_F N) k₀ (fun _ ↦ 1)

lemma tildeTestBasis_def (V_min V_R V_F : ℝ) (N : ℕ) (k₀ : Fin (2 * N + 3)) :
    tildeTestBasis V_min V_R V_F N k₀ =
      Function.update (trialBasis V_min V_R V_F N) k₀ (fun _ ↦ 1) := by rfl

/-- Modified test space `Ṽ_N = span(tildeTestBasis)` (`scheme.tex`, Eq. (3.33)). -/
def tildeTestSpace (V_min V_R V_F : ℝ) (N : ℕ) (k₀ : Fin (2 * N + 3)) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range (tildeTestBasis V_min V_R V_F N k₀))

lemma tildeTestSpace_def (V_min V_R V_F : ℝ) (N : ℕ) (k₀ : Fin (2 * N + 3)) :
    tildeTestSpace V_min V_R V_F N k₀ =
      Submodule.span ℝ (Set.range (tildeTestBasis V_min V_R V_F N k₀)) := by rfl

/-- The constant function `1` belongs to `tildeTestSpace V_min V_R V_F N k₀`. -/
theorem one_mem_tildeTestSpace (V_min V_R V_F : ℝ) (N : ℕ) (k₀ : Fin (2 * N + 3)) :
    (fun _ : ℝ ↦ (1 : ℝ)) ∈ tildeTestSpace V_min V_R V_F N k₀ :=
  Submodule.subset_span ⟨k₀, by simp [tildeTestBasis]⟩

/-- Linear independence of `tildeTestBasis V_min V_R V_F N k₀` when `V_min < V_R < V_F`. -/
theorem linearIndependent_tildeTestBasis {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N : ℕ) (k₀ : Fin (2 * N + 3)) :
    LinearIndependent ℝ (tildeTestBasis V_min V_R V_F N k₀) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hval := congr_fun hc V_min
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  have hk₀ : c k₀ = 0 := by
    have hsum : ∑ i, c i * tildeTestBasis V_min V_R V_F N k₀ i V_min = c k₀ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      simp only [tildeTestBasis_def, Function.update_self, mul_one]
      suffices ∑ x ∈ Finset.univ.erase k₀,
          c x * Function.update (trialBasis V_min V_R V_F N) k₀ (fun _ ↦ 1) x V_min = 0 by
        linarith
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), ← trialCombination_single_one,
        trialCombination_apply_V_min hL hR, mul_zero]
    linarith
  have hc' : ∑ i, c i • trialBasis V_min V_R V_F N i = 0 := by
    rw [← hc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j = k₀
    · subst hjk; simp [hk₀]
    · simp [tildeTestBasis_def, Function.update_of_ne hjk]
  exact Fintype.linearIndependent_iff.1 (linearIndependent_trialBasis hL hR N) c hc'

/-- Dimension `dim Ṽ_N = 2N + 3` (`scheme.tex`, line 423). -/
theorem finrank_tildeTestSpace {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) (k₀ : Fin (2 * N + 3)) :
    Module.finrank ℝ (tildeTestSpace V_min V_R V_F N k₀) = 2 * N + 3 := by
  rw [tildeTestSpace_def, finrank_span_eq_card (linearIndependent_tildeTestBasis hL hR N k₀),
    Fintype.card_fin]

/-! ### Modified Petrov-Galerkin Method (`V_N = W_N + {1}`, Section 3.2) -/

/-- Augmented `(2N + 4)`-element test basis `{ψ_0, ..., ψ_{2N+2}, 1}` of the Modified
Petrov-Galerkin Method (`scheme.tex`, Eq. (3.34), line 448). -/
def mpgmTestBasis (V_min V_R V_F : ℝ) (N : ℕ) : Fin (2 * N + 4) → ℝ → ℝ :=
  Fin.snoc (trialBasis V_min V_R V_F N) (fun _ ↦ 1)

lemma mpgmTestBasis_def (V_min V_R V_F : ℝ) (N : ℕ) :
    mpgmTestBasis V_min V_R V_F N = Fin.snoc (trialBasis V_min V_R V_F N) (fun _ ↦ 1) := by rfl

@[simp] lemma mpgmTestBasis_castSucc (V_min V_R V_F : ℝ) (N : ℕ) (k : Fin (2 * N + 3)) :
    mpgmTestBasis V_min V_R V_F N k.castSucc = trialBasis V_min V_R V_F N k := by
  simp [mpgmTestBasis]

@[simp] lemma mpgmTestBasis_last (V_min V_R V_F : ℝ) (N : ℕ) :
    mpgmTestBasis V_min V_R V_F N (Fin.last (2 * N + 3)) = fun _ ↦ 1 := by
  simp [mpgmTestBasis]

/-- Augmented MPGM test function space `V_N = W_N + {1}` (`scheme.tex`, line 448). -/
def mpgmTestSpace (V_min V_R V_F : ℝ) (N : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range (mpgmTestBasis V_min V_R V_F N))

lemma mpgmTestSpace_def (V_min V_R V_F : ℝ) (N : ℕ) :
    mpgmTestSpace V_min V_R V_F N =
      Submodule.span ℝ (Set.range (mpgmTestBasis V_min V_R V_F N)) := by rfl

/-- Constant membership `1 ∈ mpgmTestSpace V_min V_R V_F N`. -/
theorem one_mem_mpgmTestSpace (V_min V_R V_F : ℝ) (N : ℕ) :
    (fun _ : ℝ ↦ (1 : ℝ)) ∈ mpgmTestSpace V_min V_R V_F N :=
  Submodule.subset_span ⟨Fin.last (2 * N + 3), mpgmTestBasis_last V_min V_R V_F N⟩

/-- Decomposition `mpgmTestSpace = trialSpace ⊔ span{1}` matching `V_N = W_N + {1}`
(`scheme.tex`, line 448). -/
theorem mpgmTestSpace_eq_sup (V_min V_R V_F : ℝ) (N : ℕ) :
    mpgmTestSpace V_min V_R V_F N =
      trialSpace V_min V_R V_F N ⊔ Submodule.span ℝ {(fun _ : ℝ ↦ (1 : ℝ))} := by
  have hrange : Set.range (mpgmTestBasis V_min V_R V_F N) =
      Set.range (trialBasis V_min V_R V_F N) ∪ {(fun _ : ℝ ↦ (1 : ℝ))} := by
    ext f; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      refine Fin.lastCases (Or.inr (mpgmTestBasis_last V_min V_R V_F N))
        (fun k ↦ Or.inl ⟨k, (mpgmTestBasis_castSucc V_min V_R V_F N k).symm⟩) j
    · rintro (⟨k, rfl⟩ | rfl)
      · exact ⟨k.castSucc, mpgmTestBasis_castSucc V_min V_R V_F N k⟩
      · exact ⟨Fin.last (2 * N + 3), mpgmTestBasis_last V_min V_R V_F N⟩
  rw [mpgmTestSpace_def, hrange, Submodule.span_union, trialSpace_def]

/-- Linear independence of `mpgmTestBasis V_min V_R V_F N` when `V_min < V_R < V_F`. -/
theorem linearIndependent_mpgmTestBasis {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N : ℕ) :
    LinearIndependent ℝ (mpgmTestBasis V_min V_R V_F N) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsplit : (∑ k : Fin (2 * N + 3), c k.castSucc • trialBasis V_min V_R V_F N k) +
      c (Fin.last (2 * N + 3)) • (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by
    simpa [Fin.sum_univ_castSucc] using hc
  have hlast : c (Fin.last (2 * N + 3)) = 0 := by
    have hval := congr_fun hsplit V_min
    have h0 : (∑ k : Fin (2 * N + 3), c k.castSucc * trialBasis V_min V_R V_F N k V_min) = 0 := by
      rw [← trialCombination_def, trialCombination_apply_V_min hL hR]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one,
      Pi.zero_apply, h0, zero_add] at hval
    exact hval
  have hinit : ∀ k : Fin (2 * N + 3), c k.castSucc = 0 :=
    Fintype.linearIndependent_iff.1 (linearIndependent_trialBasis hL hR N)
      (fun k ↦ c k.castSucc) (by simpa [hlast] using hsplit)
  exact Fin.lastCases hlast hinit

/-- Dimension `dim V_N = 2N + 4 = dim W_N + 1` for the MPGM test space (`scheme.tex`, line 452). -/
theorem finrank_mpgmTestSpace {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F) (N : ℕ) :
    Module.finrank ℝ (mpgmTestSpace V_min V_R V_F N) = 2 * N + 4 := by
  rw [mpgmTestSpace_def, finrank_span_eq_card (linearIndependent_mpgmTestBasis hL hR N),
    Fintype.card_fin]

/-- Positive definiteness of the MPGM normal matrix `Ŝᵀ Ŝ` (`scheme.tex`, lines 452–458). -/
theorem posDef_mpgm_normalMatrix {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) :
    let S := massMatrixS V_min V_R V_F N (mpgmTestBasis V_min V_R V_F N)
    (Sᵀ * S).PosDef := by
  intro S
  have hinj : Function.Injective S.mulVec := by
    intro u v huv
    have hsub : S *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    have hlgm : massMatrixS V_min V_R V_F N (lgmTestBasis V_min V_R V_F N) *ᵥ (u - v) = 0 := by
      ext k
      simpa [S, Matrix.mulVec, dotProduct, lgmTestBasis_def] using
        congr_fun hsub k.castSucc
    exact sub_eq_zero.1 ((posDef_massMatrixS_lgm hL hR N).mulVec_injective
      (by simpa [Matrix.mulVec_zero] using hlgm))
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; simp [Matrix.mul_apply, mul_comm]
  · have hSx : S *ᵥ x ≠ 0 := fun h0 ↦ hx (hinj (by simpa using h0))
    have hdot : dotProduct x ((Sᵀ * S) *ᵥ x) = dotProduct (S *ᵥ x) (S *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [star_trivial]
    rw [hdot]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hSx
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.2 hi₀⟩

/-- Invertibility (`IsUnit`) of the MPGM normal matrix `Ŝᵀ Ŝ` when `V_min < V_R < V_F`. -/
theorem isUnit_mpgm_normalMatrix {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) :
    let S := massMatrixS V_min V_R V_F N (mpgmTestBasis V_min V_R V_F N)
    IsUnit (Sᵀ * S) :=
  (posDef_mpgm_normalMatrix hL hR N).isUnit

/-- MPGM least-squares linear evolution matrix `K̂ = (Ŝᵀ Ŝ)⁻¹ (Ŝᵀ (Â + Ĉ))` (`scheme.tex`,
Eq. (3.35), line 458). -/
def mpgmEvolutionMatrix (V_min V_R V_F : ℝ) (N : ℕ) :
    Matrix (Fin (2 * N + 3)) (Fin (2 * N + 3)) ℝ :=
  let φ := mpgmTestBasis V_min V_R V_F N
  let S := massMatrixS V_min V_R V_F N φ
  let A := driftMatrixA V_min V_R V_F N φ
  let C := diffMatrixC V_min V_R V_F N φ
  (Sᵀ * S)⁻¹ * (Sᵀ * (A + C))

lemma mpgmEvolutionMatrix_def (V_min V_R V_F : ℝ) (N : ℕ) :
    mpgmEvolutionMatrix V_min V_R V_F N =
      let φ := mpgmTestBasis V_min V_R V_F N
      let S := massMatrixS V_min V_R V_F N φ
      let A := driftMatrixA V_min V_R V_F N φ
      let C := diffMatrixC V_min V_R V_F N φ
      (Sᵀ * S)⁻¹ * (Sᵀ * (A + C)) := by rfl

/-- Least-squares characterization of the MPGM normal equations `Ŝᵀ Ŝ dP = Ŝᵀ (Â + Ĉ) P`
via `Matrix.IsLeastSquaresSol` (`scheme.tex`, Eq. (3.34), line 454). -/
theorem mpgm_isLeastSquaresSol_iff_normal_eq (V_min V_R V_F : ℝ) (N : ℕ)
    (P dP : Fin (2 * N + 3) → ℝ) :
    let φ := mpgmTestBasis V_min V_R V_F N
    let S := massMatrixS V_min V_R V_F N φ
    let A := driftMatrixA V_min V_R V_F N φ
    let C := diffMatrixC V_min V_R V_F N φ
    S.IsLeastSquaresSol (WithLp.toLp 2 ((A + C) *ᵥ P)) (WithLp.toLp 2 dP) ↔
      (Sᵀ * S) *ᵥ dP = Sᵀ *ᵥ ((A + C) *ᵥ P) := by
  intro φ S A C
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isLeastSquaresSol_iff_normal_mulVec (A := S)
      (b := WithLp.toLp 2 ((A + C) *ᵥ P)) (x := WithLp.toLp 2 dP))

/-- Unique evolution-matrix characterization `dP = mpgmEvolutionMatrix *ᵥ P` of the MPGM
least-squares ODE Eq. (3.35) (`scheme.tex`, lines 452–459). -/
theorem mpgm_isLeastSquaresSol_iff_eq_mpgmEvolutionMatrix {V_min V_R V_F : ℝ}
    (hL : V_min < V_R) (hR : V_R < V_F) (N : ℕ) (P dP : Fin (2 * N + 3) → ℝ) :
    let φ := mpgmTestBasis V_min V_R V_F N
    let S := massMatrixS V_min V_R V_F N φ
    let A := driftMatrixA V_min V_R V_F N φ
    let C := diffMatrixC V_min V_R V_F N φ
    S.IsLeastSquaresSol (WithLp.toLp 2 ((A + C) *ᵥ P)) (WithLp.toLp 2 dP) ↔
      dP = mpgmEvolutionMatrix V_min V_R V_F N *ᵥ P := by
  intro φ S A C
  have hdet : IsUnit (Sᵀ * S).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_mpgm_normalMatrix hL hR N)
  have hnorm := mpgm_isLeastSquaresSol_iff_normal_eq V_min V_R V_F N P dP
  dsimp only at hnorm ⊢
  rw [hnorm, mpgmEvolutionMatrix_def]
  change (Sᵀ * S) *ᵥ dP = Sᵀ *ᵥ ((A + C) *ᵥ P) ↔ dP = ((Sᵀ * S)⁻¹ * (Sᵀ * (A + C))) *ᵥ P
  constructor <;> intro h
  · calc dP = (1 : Matrix (Fin (2 * N + 3)) (Fin (2 * N + 3)) ℝ) *ᵥ dP :=
          (Matrix.one_mulVec dP).symm
      _ = ((Sᵀ * S)⁻¹ * (Sᵀ * S)) *ᵥ dP := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (Sᵀ * S)⁻¹ *ᵥ ((Sᵀ * S) *ᵥ dP) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (Sᵀ * S)⁻¹ *ᵥ (Sᵀ *ᵥ ((A + C) *ᵥ P)) := by rw [h]
      _ = (Sᵀ * S)⁻¹ *ᵥ ((Sᵀ * (A + C)) *ᵥ P) := by
          congr 1; exact Matrix.mulVec_mulVec P Sᵀ (A + C)
      _ = ((Sᵀ * S)⁻¹ * (Sᵀ * (A + C))) *ᵥ P := Matrix.mulVec_mulVec _ _ _
  · calc (Sᵀ * S) *ᵥ dP
        = (Sᵀ * S) *ᵥ (((Sᵀ * S)⁻¹ * (Sᵀ * (A + C))) *ᵥ P) := by rw [h]
      _ = ((Sᵀ * S) * ((Sᵀ * S)⁻¹ * (Sᵀ * (A + C)))) *ᵥ P := Matrix.mulVec_mulVec _ _ _
      _ = (((Sᵀ * S) * (Sᵀ * S)⁻¹) * (Sᵀ * (A + C))) *ᵥ P := by rw [← Matrix.mul_assoc]
      _ = (Sᵀ * (A + C)) *ᵥ P := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
      _ = Sᵀ *ᵥ ((A + C) *ᵥ P) := (Matrix.mulVec_mulVec _ _ _).symm

end Papers.arxiv_2305_00275

end
