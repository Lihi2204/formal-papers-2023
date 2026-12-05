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

public import Papers.arxiv_2305_00275.LearningRules
public import Papers.arxiv_2305_00275.SpectralScheme

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Polynomial

/-!
# Spectral-Godunov Fully Discrete Scheme for the NNLIF Model with Learning Rules

Formalization of Section 4.2 (`NNLIF_lr.tex` lines 65–144, Eqs. (4.8)–(4.20)) of Pei Zhang,
Yanli Wang, and Zhennan Zhou, *A spectral method for a Fokker-Planck equation in neuroscience with
applications in neural networks with learning rules* (`arXiv:2305.00275v1`), proved under
standard Lean axioms:

- Uniform synaptic-weight discretization `weightStep` and `weightGridPoint` on `[W_min, W_max]`
  (Eqs. (4.8)–(4.9)).
- Voltage-wise trial expansion `structuredTrialExpansion` (Eq. (4.10)) and initial `L²`
  least-squares projection `structuredInitialProjectionEq` characterized via
  `MeasureTheory.IsL2LeastSquaresCoeff` (Eq. (4.11)).
- Discrete subnetwork firing rate `discreteSubnetworkFiringRate` (Eq. (4.12)) and rectangular-rule
  total network activity `discreteTotalFiringRate` (Eq. (4.13)).
- Explicit Godunov numerical flux `godunovScalarFlux`, `godunovFluxCoeff`, `godunovFluxVector`, and
  `godunovFluxExpansion` in the `w`-direction with zero boundary fluxes at `j = -1` and `j = n_w`
  (Eqs. (4.14)–(4.17)).
- Semi-implicit spectral-Godunov variational step `learningSchemeVariational` (Eq. (4.18)) and
  exact equivalence `learningSchemeVariational_iff_linearSystem` with the matrix-vector update
  `learningSchemeLinearSystem` (Eqs. (4.19)–(4.20)).
- Discrete conservation and asymptotic-preserving (`ε → 0⁺`) theorems (`NNLIF_lr.tex` line 143):
  telescoping cancellation `sum_godunovFluxVector_sub_eq_zero` and
  `sum_learningSchemeLinearSystem_elim_flux` of the `w`-direction Godunov fluxes, joint discrete
  `(v, w)` mass conservation `learningScheme_mass_conservation` whenever `1 ∈ span(range φ)`
  (including `tildeTestBasis` and `mpgmTestBasis`), and the `ε → 0⁺` quasi-stationary limit
  `tendsto_learningScheme_quasiStationary_zero` / `learningScheme_quasiStationary_limit_eq_zero`.

## Main declarations

- `Papers.arxiv_2305_00275.weightStep`, `Papers.arxiv_2305_00275.weightGridPoint`,
  `Papers.arxiv_2305_00275.structuredTrialExpansion`,
  `Papers.arxiv_2305_00275.structuredInitialProjectionEq`,
  `Papers.arxiv_2305_00275.structuredInitialProjectionEq_lgm_iff_isL2LeastSquaresCoeff`.
- `Papers.arxiv_2305_00275.discreteSubnetworkFiringRate`,
  `Papers.arxiv_2305_00275.discreteTotalFiringRate`,
  `Papers.arxiv_2305_00275.pointHebbianFluxCoeff`,
  `Papers.arxiv_2305_00275.godunovScalarFlux`, `Papers.arxiv_2305_00275.godunovFluxCoeff`,
  `Papers.arxiv_2305_00275.godunovFluxVector`, `Papers.arxiv_2305_00275.godunovFluxExpansion`.
- `Papers.arxiv_2305_00275.learningSchemeStrongResidual`,
  `Papers.arxiv_2305_00275.learningSchemeVariational`,
  `Papers.arxiv_2305_00275.learningSchemeLinearSystem`,
  `Papers.arxiv_2305_00275.learningSchemeVariational_iff_linearSystem`.
- `Papers.arxiv_2305_00275.sum_godunovFluxVector_sub_eq_zero`,
  `Papers.arxiv_2305_00275.sum_learningSchemeLinearSystem_elim_flux`,
  `Papers.arxiv_2305_00275.learningScheme_mass_conservation`,
  `Papers.arxiv_2305_00275.learningScheme_mass_conservation_mpgm`,
  `Papers.arxiv_2305_00275.tendsto_learningScheme_quasiStationary_zero`,
  `Papers.arxiv_2305_00275.learningScheme_quasiStationary_limit_eq_zero`.

## Source correspondence

- `NNLIF_lr.tex`:
  - Eqs. (4.8)–(4.11) (`\label{eq:approximate_solution4}`,
    lines 68–87): `weightStep`, `weightGridPoint`, `structuredTrialExpansion`,
    `structuredInitialProjectionEq`,
    `structuredInitialProjectionEq_lgm_iff_isL2LeastSquaresCoeff`,
    `existsUnique_structuredInitialProjection_lgm`.
  - Eqs. (4.12)–(4.17) (lines 89–121): `discreteSubnetworkFiringRate`, `discreteTotalFiringRate`,
    `pointHebbianFluxCoeff`, `gridPointFluxCoeff`, `godunovScalarFlux`, `godunovFluxCoeff`,
    `godunovFluxVector`, `godunovFluxExpansion`.
  - Eqs. (4.18)–(4.20) (lines 124–140): `learningSchemeStrongResidual`,
    `learningSchemeVariational`, `learningSchemeLinearSystem`,
    `learningSchemeVariational_iff_linearSystem`.
  - Line 143: `sum_godunovFluxVector_sub_eq_zero`, `sum_learningSchemeLinearSystem_elim_flux`,
    `learningScheme_mass_conservation`, `learningScheme_mass_conservation_tilde`,
    `learningScheme_mass_conservation_mpgm`, `learningSchemeLinearSystem_mul_eps`,
    `tendsto_learningScheme_quasiStationary_zero`, `learningScheme_quasiStationary_limit_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_00275

open MeasureTheory Set Filter Topology Polynomial
open scoped Matrix

/-! ### Private Piecewise-Polynomial Bilinear and Summation Helpers -/

private lemma intervalIntegrable_piecewise_mul {V_min V_R V_F : ℝ}
    (hL : V_min < V_R) (hR : V_R < V_F) {F θ : ℝ → ℝ} (qL qR : ℝ[X])
    (hqL : ∀ v < V_R, F v = qL.eval v) (hqR : ∀ v > V_R, F v = qR.eval v)
    (hθ : ContinuousOn θ (Icc V_min V_F)) :
    IntervalIntegrable (fun v ↦ F v * θ v) volume V_min V_F := by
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

private lemma trialComb_off_reset_props (V_min V_R V_F : ℝ) (N : ℕ)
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
      filter_upwards [Iio_mem_nhds hv] with z hz
      rw [eval_mul, eval_X, hpL z hz])).deriv
  · exact ((pL.derivative.hasDerivAt v).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hv] with z hz using hdL z hz)).deriv
  · exact (((X * pR).hasDerivAt v).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hv] with z hz
      rw [eval_mul, eval_X, hpR z hz.le])).deriv
  · exact ((pR.derivative.hasDerivAt v).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hv] with z hz using hdR z hz)).deriv

private lemma trialBasis_diff_off_reset (V_min V_R V_F : ℝ) (N : ℕ)
    (k : Fin (2 * N + 3)) {v : ℝ} (hv : v ≠ V_R) :
    DifferentiableAt ℝ (trialBasis V_min V_R V_F N k) v ∧
      DifferentiableAt ℝ (fun w ↦ w * trialBasis V_min V_R V_F N k w) v ∧
      DifferentiableAt ℝ (deriv (trialBasis V_min V_R V_F N k)) v := by
  rw [← trialCombination_single_one]
  let pL := trialCombLeftPoly V_min V_R N (Pi.single k 1)
  let pR := trialCombRightPoly V_R V_F N (Pi.single k 1)
  have h := trialComb_off_reset_props V_min V_R V_F N (Pi.single k 1)
  rcases lt_trichotomy v V_R with hlt | rfl | hgt
  · have h1 : (fun w ↦ trialCombination V_min V_R V_F N (Pi.single k 1) w) =ᶠ[𝓝 v]
        fun w ↦ pL.eval w := by
      filter_upwards [Iio_mem_nhds hlt] with z hz using (h.1 z hz).1
    have h2 : (fun w ↦ w * trialCombination V_min V_R V_F N (Pi.single k 1) w) =ᶠ[𝓝 v]
        fun w ↦ (X * pL).eval w := by
      filter_upwards [Iio_mem_nhds hlt] with z hz
      rw [eval_mul, eval_X, (h.1 z hz).1]
    have h3 : deriv (trialCombination V_min V_R V_F N (Pi.single k 1)) =ᶠ[𝓝 v]
        fun w ↦ pL.derivative.eval w := by
      filter_upwards [Iio_mem_nhds hlt] with z hz using (h.1 z hz).2.1
    exact ⟨((pL.hasDerivAt v).congr_of_eventuallyEq h1).differentiableAt,
      (((X * pL).hasDerivAt v).congr_of_eventuallyEq h2).differentiableAt,
      ((pL.derivative.hasDerivAt v).congr_of_eventuallyEq h3).differentiableAt⟩
  · exact (hv rfl).elim
  · have h1 : (fun w ↦ trialCombination V_min V_R V_F N (Pi.single k 1) w) =ᶠ[𝓝 v]
        fun w ↦ pR.eval w := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz using (h.2 z hz).1
    have h2 : (fun w ↦ w * trialCombination V_min V_R V_F N (Pi.single k 1) w) =ᶠ[𝓝 v]
        fun w ↦ (X * pR).eval w := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      rw [eval_mul, eval_X, (h.2 z hz).1]
    have h3 : deriv (trialCombination V_min V_R V_F N (Pi.single k 1)) =ᶠ[𝓝 v]
        fun w ↦ pR.derivative.eval w := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz using (h.2 z hz).2.1
    exact ⟨((pR.hasDerivAt v).congr_of_eventuallyEq h1).differentiableAt,
      (((X * pR).hasDerivAt v).congr_of_eventuallyEq h2).differentiableAt,
      ((pR.derivative.hasDerivAt v).congr_of_eventuallyEq h3).differentiableAt⟩

private lemma trialComb_deriv_sums_off_reset (V_min V_R V_F : ℝ) (N : ℕ)
    (u : Fin (2 * N + 3) → ℝ) {v : ℝ} (hv : v ≠ V_R) :
    deriv (trialCombination V_min V_R V_F N u) v =
        ∑ k, u k * deriv (trialBasis V_min V_R V_F N k) v ∧
      deriv (fun w ↦ w * trialCombination V_min V_R V_F N u w) v =
        ∑ k, u k * deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v ∧
      deriv (deriv (trialCombination V_min V_R V_F N u)) v =
        ∑ k, u k * deriv (deriv (trialBasis V_min V_R V_F N k)) v := by
  have hd : ∀ z ≠ V_R, HasDerivAt (trialCombination V_min V_R V_F N u)
      (∑ k, u k * deriv (trialBasis V_min V_R V_F N k) z) z := fun z hz ↦ by
    rw [funext (trialCombination_def V_min V_R V_F N u)]
    exact HasDerivAt.fun_sum fun k _ ↦
      ((trialBasis_diff_off_reset V_min V_R V_F N k hz).1.hasDerivAt).const_mul (u k)
  have hdx : HasDerivAt (fun w ↦ w * trialCombination V_min V_R V_F N u w)
      (∑ k, u k * deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v) v := by
    have heq : (fun w ↦ w * trialCombination V_min V_R V_F N u w) =
        fun w ↦ ∑ k, u k * (w * trialBasis V_min V_R V_F N k w) := by
      ext w; simp [trialCombination_def, Finset.mul_sum, mul_left_comm]
    rw [heq]
    exact HasDerivAt.fun_sum fun k _ ↦
      ((trialBasis_diff_off_reset V_min V_R V_F N k hv).2.1.hasDerivAt).const_mul (u k)
  have hdd : HasDerivAt (deriv (trialCombination V_min V_R V_F N u))
      (∑ k, u k * deriv (deriv (trialBasis V_min V_R V_F N k)) v) v := by
    refine (HasDerivAt.fun_sum fun k _ ↦
      ((trialBasis_diff_off_reset V_min V_R V_F N k hv).2.2.hasDerivAt).const_mul (u k)
      ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hv] with z hz using (hd z hz).deriv
  exact ⟨(hd v hv).deriv, hdx.deriv, hdd.deriv⟩

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ v in a..b, ∑ i ∈ s, f i v) = ∑ i ∈ s, ∫ v in a..b, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun v ↦ ∑ j ∈ s, f j v) volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) using 1
      ext v; simp
    rw [intervalIntegral.integral_add hfi hfs, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma trialComb_bilinear_integrals {V_min V_R V_F : ℝ} (hL : V_min < V_R)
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
  have hbasis_int : ∀ k : Fin (2 * N + 3),
      IntervalIntegrable (fun v ↦ trialBasis V_min V_R V_F N k v * θ v) volume V_min V_F ∧
      IntervalIntegrable (fun v ↦ deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v * θ v)
        volume V_min V_F ∧
      IntervalIntegrable (fun v ↦ deriv (trialBasis V_min V_R V_F N k) v * θ v)
        volume V_min V_F ∧
      IntervalIntegrable (fun v ↦ deriv (deriv (trialBasis V_min V_R V_F N k)) v * θ v)
        volume V_min V_F := fun k ↦ by
    simp only [← trialCombination_single_one]
    have hpw := trialComb_off_reset_props V_min V_R V_F N (Pi.single k 1)
    exact ⟨intervalIntegrable_piecewise_mul hL hR _ _
        (fun v hv ↦ (hpw.1 v hv).1) (fun v hv ↦ (hpw.2 v hv).1) hθ,
      intervalIntegrable_piecewise_mul hL hR _ _
        (fun v hv ↦ (hpw.1 v hv).2.2.1) (fun v hv ↦ (hpw.2 v hv).2.2.1) hθ,
      intervalIntegrable_piecewise_mul hL hR _ _
        (fun v hv ↦ (hpw.1 v hv).2.1) (fun v hv ↦ (hpw.2 v hv).2.1) hθ,
      intervalIntegrable_piecewise_mul hL hR _ _
        (fun v hv ↦ (hpw.1 v hv).2.2.2) (fun v hv ↦ (hpw.2 v hv).2.2.2) hθ⟩
  have hsum : ∀ (g : Fin (2 * N + 3) → ℝ → ℝ),
      (∀ k, IntervalIntegrable (fun v ↦ g k v * θ v) volume V_min V_F) →
      (∫ v in V_min..V_F, (∑ k, u k * g k v) * θ v) =
        ∑ k, u k * ∫ v in V_min..V_F, g k v * θ v := fun g hg ↦ by
    have heq : (fun v ↦ (∑ k, u k * g k v) * θ v) =
        fun v ↦ ∑ k, u k * (g k v * θ v) := by
      ext v; simp [Finset.sum_mul, mul_assoc]
    rw [heq, intervalIntegral_finset_sum Finset.univ _ _ _ fun k _ ↦ (hg k).const_mul (u k)]
    exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul (u k) _
  refine ⟨by simpa only [p, trialCombination_def] using hsum _ (fun k ↦ (hbasis_int k).1),
    ?_, ?_, ?_⟩
  · rw [← hsum _ (fun k ↦ (hbasis_int k).2.1)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume V_R] with v hv _
    rw [(trialComb_deriv_sums_off_reset V_min V_R V_F N u hv).2.1]
  · rw [← hsum _ (fun k ↦ (hbasis_int k).2.2.1)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume V_R] with v hv _
    rw [(trialComb_deriv_sums_off_reset V_min V_R V_F N u hv).1]
  · rw [← hsum _ (fun k ↦ (hbasis_int k).2.2.2)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume V_R] with v hv _
    rw [(trialComb_deriv_sums_off_reset V_min V_R V_F N u hv).2.2]

private lemma fin_sum_succ_sub_castSucc {α : Type*} [AddCommGroup α] (m : ℕ)
    (f : Fin (m + 2) → α) :
    ∑ j : Fin (m + 1), (f j.succ - f j.castSucc) = f (Fin.last (m + 1)) - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep : ∀ j : Fin (m + 1),
        f j.castSucc.succ - f j.castSucc.castSucc =
          (fun k : Fin (m + 2) ↦ f k.castSucc) j.succ -
            (fun k : Fin (m + 2) ↦ f k.castSucc) j.castSucc := fun j ↦ by
      have h1 : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      rw [h1]
    simp_rw [hstep]
    rw [ih (fun k : Fin (m + 2) ↦ f k.castSucc)]
    have hlast : (Fin.last (m + 1)).succ = Fin.last (m + 1 + 1) := Fin.ext rfl
    have hzero : ((0 : Fin (m + 2))).castSucc = (0 : Fin (m + 1 + 2)) := Fin.ext rfl
    rw [hlast, hzero]
    abel

private lemma sum_finsupp_mul_integral_eq {ι : Type*} {V_min V_F : ℝ} {G : ℝ → ℝ}
    {φ : ι → ℝ → ℝ} (c : ι →₀ ℝ) (hc : ∀ v : ℝ, ∑ i ∈ c.support, c i * φ i v = 1)
    (hG : ∀ i : ι, IntervalIntegrable (fun v ↦ G v * φ i v) volume V_min V_F) :
    ∑ i ∈ c.support, c i * (∫ v in V_min..V_F, G v * φ i v) = ∫ v in V_min..V_F, G v := by
  calc ∑ i ∈ c.support, c i * (∫ v in V_min..V_F, G v * φ i v)
      = ∑ i ∈ c.support, ∫ v in V_min..V_F, c i * (G v * φ i v) :=
        Finset.sum_congr rfl fun i _ ↦ (intervalIntegral.integral_const_mul (c i) _).symm
    _ = ∫ v in V_min..V_F, ∑ i ∈ c.support, c i * (G v * φ i v) :=
        (intervalIntegral_finset_sum c.support _ _ _ fun i _ ↦ (hG i).const_mul (c i)).symm
    _ = ∫ v in V_min..V_F, G v := by
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        have hfac : (∑ i ∈ c.support, c i * (G v * φ i v)) =
            G v * ∑ i ∈ c.support, c i * φ i v := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hfac, hc v, mul_one]

private lemma tendsto_mulVec {m : ℕ} {ι : Type*} (M : Matrix ι (Fin m) ℝ)
    {α : Type*} {l : Filter α} {g : α → Fin m → ℝ} {v : Fin m → ℝ}
    (hg : Tendsto g l (𝓝 v)) :
    Tendsto (fun x ↦ M *ᵥ g x) l (𝓝 (M *ᵥ v)) := by
  rw [tendsto_pi_nhds]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  have hsum : ∀ s : Finset (Fin m),
      Tendsto (fun x ↦ ∑ k ∈ s, M i k * g x k) l (𝓝 (∑ k ∈ s, M i k * v k)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (tendsto_const_nhds.mul ((tendsto_pi_nhds.1 hg) k)).add ih
  exact hsum Finset.univ

/-! ### Uniform Weight Discretization and Initial `L²` Projection (Eqs. (4.8)–(4.11)) -/

/-- Uniform synaptic-weight step size `Δw = (W_max - W_min) / n_w` (Eq. (4.8),
`NNLIF_lr.tex` line 69). -/
def weightStep (W_min W_max : ℝ) (n_w : ℕ) : ℝ :=
  (W_max - W_min) / (n_w : ℝ)

lemma weightStep_def (W_min W_max : ℝ) (n_w : ℕ) :
    weightStep W_min W_max n_w = (W_max - W_min) / (n_w : ℝ) := by
  rfl

/-- Strict positivity of `weightStep W_min W_max n_w` when `W_min < W_max` and `0 < n_w`. -/
lemma weightStep_pos {W_min W_max : ℝ} {n_w : ℕ} (hW : W_min < W_max) (hn : 0 < n_w) :
    0 < weightStep W_min W_max n_w :=
  div_pos (sub_pos.2 hW) (Nat.cast_pos.2 hn)

/-- Uniform synaptic-weight grid point `w_j = W_min + j Δw` for `j = 0, 1, ..., n_w` (Eq. (4.9),
`NNLIF_lr.tex` line 74). -/
def weightGridPoint (W_min W_max : ℝ) (n_w j : ℕ) : ℝ :=
  W_min + (j : ℝ) * weightStep W_min W_max n_w

lemma weightGridPoint_def (W_min W_max : ℝ) (n_w j : ℕ) :
    weightGridPoint W_min W_max n_w j = W_min + (j : ℝ) * weightStep W_min W_max n_w := by
  rfl

@[simp]
lemma weightGridPoint_zero (W_min W_max : ℝ) (n_w : ℕ) :
    weightGridPoint W_min W_max n_w 0 = W_min := by
  simp [weightGridPoint_def]

lemma weightGridPoint_last (W_min W_max : ℝ) {n_w : ℕ} (hn : n_w ≠ 0) :
    weightGridPoint W_min W_max n_w n_w = W_max := by
  rw [weightGridPoint_def, weightStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]
  ring

lemma weightGridPoint_mem_Icc {W_min W_max : ℝ} (hW : W_min ≤ W_max) (n_w : ℕ) {j : ℕ}
    (hj : j ≤ n_w) : weightGridPoint W_min W_max n_w j ∈ Icc W_min W_max := by
  rw [weightGridPoint_def, weightStep_def]
  constructor
  · have : 0 ≤ (j : ℝ) * ((W_max - W_min) / (n_w : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg j) (div_nonneg (sub_nonneg.2 hW) (Nat.cast_nonneg n_w))
    linarith
  · by_cases hn : n_w = 0
    · subst hn; simp only [Nat.le_zero] at hj; subst hj; simp [hW]
    · have hj_le : (j : ℝ) ≤ (n_w : ℝ) := Nat.cast_le.2 hj
      have hstep_nonneg : 0 ≤ (W_max - W_min) / (n_w : ℝ) :=
        div_nonneg (sub_nonneg.2 hW) (Nat.cast_nonneg n_w)
      calc W_min + (j : ℝ) * ((W_max - W_min) / (n_w : ℝ))
          ≤ W_min + (n_w : ℝ) * ((W_max - W_min) / (n_w : ℝ)) := by gcongr
        _ = W_max := by rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]; ring

/-- Voltage-wise spectral trial expansion `p_N(v, w, t) = ∑_{k=1}^{2N+3} û_k(w, t) ψ_k(v)`
(Eq. (4.10), `NNLIF_lr.tex` line 81). -/
def structuredTrialExpansion (V_min V_R V_F : ℝ) (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ)
    (v : ℝ) : ℝ :=
  trialCombination V_min V_R V_F N uHat v

lemma structuredTrialExpansion_def (V_min V_R V_F : ℝ) (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ)
    (v : ℝ) :
    structuredTrialExpansion V_min V_R V_F N uHat v =
      trialCombination V_min V_R V_F N uHat v := by
  rfl

lemma structuredTrialExpansion_eq_l2Approx (V_min V_R V_F : ℝ) (N : ℕ)
    (uHat : Fin (2 * N + 3) → ℝ) (v : ℝ) :
    structuredTrialExpansion V_min V_R V_F N uHat v =
      MeasureTheory.l2Approx (trialBasis V_min V_R V_F N) uHat v := by
  rw [structuredTrialExpansion_def, trialCombination_def, MeasureTheory.l2Approx_def]

/-- Initial Petrov-Galerkin projection across synaptic-weight grid nodes `w_j`
(`j = 0, ..., n_w`):
`∫_{V_min}^{V_F} ∑_k û_k(w_j, 0) ψ_k(v) φ_i(v) dv = ∫_{V_min}^{V_F} p⁰(v, w_j) φ_i(v) dv`
(Eq. (4.11), `NNLIF_lr.tex` line 86). -/
def structuredInitialProjectionEq {ι : Type*} (V_min V_R V_F : ℝ) (N n_w : ℕ)
    (φ : ι → ℝ → ℝ) (p₀ : ℝ → ℝ → ℝ) (wGrid : Fin (n_w + 1) → ℝ)
    (P₀ : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) : Prop :=
  ∀ j : Fin (n_w + 1), initialProjectionEq V_min V_R V_F N φ (fun v ↦ p₀ v (wGrid j)) (P₀ j)

lemma structuredInitialProjectionEq_def {ι : Type*} (V_min V_R V_F : ℝ) (N n_w : ℕ)
    (φ : ι → ℝ → ℝ) (p₀ : ℝ → ℝ → ℝ) (wGrid : Fin (n_w + 1) → ℝ)
    (P₀ : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) :
    structuredInitialProjectionEq V_min V_R V_F N n_w φ p₀ wGrid P₀ ↔
      ∀ j : Fin (n_w + 1),
        initialProjectionEq V_min V_R V_F N φ (fun v ↦ p₀ v (wGrid j)) (P₀ j) :=
  Iff.rfl

/-- Exact equivalence between the LGM slice-by-slice initial projection Eq. (4.11) and
`MeasureTheory.IsL2LeastSquaresCoeff` at every synaptic-weight grid node `w_j`. -/
theorem structuredInitialProjectionEq_lgm_iff_isL2LeastSquaresCoeff {V_min V_R V_F : ℝ}
    (hL : V_min < V_R) (hR : V_R < V_F) (N n_w : ℕ) {p₀ : ℝ → ℝ → ℝ}
    (wGrid : Fin (n_w + 1) → ℝ)
    (hp₀ : ∀ j : Fin (n_w + 1), ContinuousOn (fun v ↦ p₀ v (wGrid j)) (Icc V_min V_F))
    (P₀ : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) :
    structuredInitialProjectionEq V_min V_R V_F N n_w (lgmTestBasis V_min V_R V_F N)
        p₀ wGrid P₀ ↔
      ∀ j : Fin (n_w + 1),
        MeasureTheory.IsL2LeastSquaresCoeff V_min V_F (fun v ↦ p₀ v (wGrid j))
          (trialBasis V_min V_R V_F N) (P₀ j) := by
  rw [structuredInitialProjectionEq_def]
  exact forall_congr' fun j ↦
    initialProjection_lgm_iff_isL2LeastSquaresCoeff hL hR N (hp₀ j) (P₀ j)

/-- Unique solvability of the LGM initial `L²` projection Eq. (4.11) across all weight grid
nodes `w_j` (`j = 0, ..., n_w`). -/
theorem existsUnique_structuredInitialProjection_lgm {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N n_w : ℕ) {p₀ : ℝ → ℝ → ℝ} (wGrid : Fin (n_w + 1) → ℝ)
    (hp₀ : ∀ j : Fin (n_w + 1), ContinuousOn (fun v ↦ p₀ v (wGrid j)) (Icc V_min V_F)) :
    ∃! P₀ : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ,
      structuredInitialProjectionEq V_min V_R V_F N n_w (lgmTestBasis V_min V_R V_F N)
        p₀ wGrid P₀ := by
  simp_rw [structuredInitialProjectionEq_lgm_iff_isL2LeastSquaresCoeff hL hR N n_w wGrid hp₀]
  have hu := fun j ↦ MeasureTheory.existsUnique_isL2LeastSquaresCoeff
    (hL.trans hR) (hp₀ j) (fun i ↦ (continuous_trialBasis hL hR N i).continuousOn)
    (linearIndependent_trialBasis_restrict_Icc hL hR N)
  exact ⟨fun j ↦ Classical.choose (hu j), fun j ↦ (Classical.choose_spec (hu j)).1,
    fun P₀ hP₀ ↦ funext fun j ↦ (Classical.choose_spec (hu j)).2 (P₀ j) (hP₀ j)⟩

/-! ### Discrete Firing Rates and Godunov Numerical Flux in `w` (Eqs. (4.12)–(4.17)) -/

/-- Discrete subnetwork firing rate `N_j^n = -a û_{2N+3}(w_j, t^n)` (0-indexed last coefficient
`P_j ⟨2 * N + 2, _⟩`, Eq. (4.12), `NNLIF_lr.tex` line 90). -/
def discreteSubnetworkFiringRate (a : ℝ) (N : ℕ) (P_j : Fin (2 * N + 3) → ℝ) : ℝ :=
  -a * P_j ⟨2 * N + 2, by omega⟩

lemma discreteSubnetworkFiringRate_def (a : ℝ) (N : ℕ) (P_j : Fin (2 * N + 3) → ℝ) :
    discreteSubnetworkFiringRate a N P_j = -a * P_j ⟨2 * N + 2, by omega⟩ := by
  rfl

/-- Agreement between `discreteSubnetworkFiringRate a N P_j` and `trialFiringRate a 0 N P_j`. -/
lemma discreteSubnetworkFiringRate_eq_trialFiringRate (a : ℝ) (N : ℕ)
    (P_j : Fin (2 * N + 3) → ℝ) :
    discreteSubnetworkFiringRate a N P_j = trialFiringRate a 0 N P_j := by
  rw [discreteSubnetworkFiringRate_def, trialFiringRate_def, firingRateFromSlope_zero_a₁]
  ring

/-- Exact agreement between `discreteSubnetworkFiringRate a N P_j` and `subnetworkFiringRate` of
the `v`-wise trial expansion `structuredTrialExpansion V_min V_R V_F N P_j`
(`NNLIF_lr.tex` line 90). -/
theorem discreteSubnetworkFiringRate_eq_subnetworkFiringRate {V_min V_R V_F : ℝ}
    (hR : V_R < V_F) (a : ℝ) (N : ℕ) (P_j : Fin (2 * N + 3) → ℝ) (w t : ℝ) :
    discreteSubnetworkFiringRate a N P_j =
      subnetworkFiringRate V_F a
        (fun v _ _ ↦ structuredTrialExpansion V_min V_R V_F N P_j v) w t := by
  rw [discreteSubnetworkFiringRate_def, subnetworkFiringRate_def]
  have heq : (fun v ↦ structuredTrialExpansion V_min V_R V_F N P_j v) =
      trialCombination V_min V_R V_F N P_j :=
    funext (structuredTrialExpansion_def V_min V_R V_F N P_j)
  rw [heq, derivWithin_trialCombination_V_F hR]

/-- Rectangular-rule discrete total network activity `N̄^n = Δw ∑_{j=0}^{n_w} N_j^n` (Eq. (4.13),
`NNLIF_lr.tex` line 94). -/
def discreteTotalFiringRate (a dw : ℝ) (N n_w : ℕ)
    (P_grid : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) : ℝ :=
  dw * ∑ j : Fin (n_w + 1), discreteSubnetworkFiringRate a N (P_grid j)

lemma discreteTotalFiringRate_def (a dw : ℝ) (N n_w : ℕ)
    (P_grid : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) :
    discreteTotalFiringRate a dw N n_w P_grid =
      dw * ∑ j : Fin (n_w + 1), discreteSubnetworkFiringRate a N (P_grid j) := by
  rfl

/-- Pointwise Hebbian convection flux `(N̄ N_j K(w_j) - w_j) P_{i, j}` at synaptic-weight node `w_j`
(Eq. (4.15), `NNLIF_lr.tex` line 109). -/
def pointHebbianFluxCoeff (N_bar N_j K_j w_j P_ij : ℝ) : ℝ :=
  (hebbianRule N_bar N_j K_j - w_j) * P_ij

lemma pointHebbianFluxCoeff_def (N_bar N_j K_j w_j P_ij : ℝ) :
    pointHebbianFluxCoeff N_bar N_j K_j w_j P_ij =
      (hebbianRule N_bar N_j K_j - w_j) * P_ij := by
  rfl

/-- Nodal Hebbian convection flux `Φ_{i, j}^n = (N̄^n N_j^n K(w_j) - w_j) P̂_{i, j}^n` on the
computational grid `j = 0, ..., n_w` (Eq. (4.15)). -/
def gridPointFluxCoeff (a dw : ℝ) (K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ)
    (P_grid : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) (j : Fin (n_w + 1))
    (i : Fin (2 * N + 3)) : ℝ :=
  let w_j := weightGridPoint W_min W_max n_w j
  let N_j := discreteSubnetworkFiringRate a N (P_grid j)
  let N_bar := discreteTotalFiringRate a dw N n_w P_grid
  pointHebbianFluxCoeff N_bar N_j (K w_j) w_j (P_grid j i)

lemma gridPointFluxCoeff_def (a dw : ℝ) (K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ)
    (P_grid : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) (j : Fin (n_w + 1))
    (i : Fin (2 * N + 3)) :
    gridPointFluxCoeff a dw K W_min W_max N n_w P_grid j i =
      let w_j := weightGridPoint W_min W_max n_w j
      let N_j := discreteSubnetworkFiringRate a N (P_grid j)
      let N_bar := discreteTotalFiringRate a dw N n_w P_grid
      pointHebbianFluxCoeff N_bar N_j (K w_j) w_j (P_grid j i) := by
  rfl

/-- Scalar Godunov numerical flux between left state `(P_L, Φ_L)` and right state `(P_R, Φ_R)`
(Eq. (4.14), `NNLIF_lr.tex` lines 101–102). -/
def godunovScalarFlux (P_L P_R Φ_L Φ_R : ℝ) : ℝ :=
  if P_L ≤ P_R then min Φ_L Φ_R else max Φ_L Φ_R

lemma godunovScalarFlux_def (P_L P_R Φ_L Φ_R : ℝ) :
    godunovScalarFlux P_L P_R Φ_L Φ_R =
      if P_L ≤ P_R then min Φ_L Φ_R else max Φ_L Φ_R := by
  rfl

/-- Godunov numerical flux coefficient `Φ_{i, j+1/2}^n` at half-integer interface
`m : Fin (n_w + 2)` (corresponding to `j = m - 1 ∈ {-1, 0, ..., n_w}`) and spectral mode
`i : Fin (2 * N + 3)` (Eq. (4.14), `NNLIF_lr.tex` lines 98–106), vanishing at the boundary
interfaces `m = 0` (`j = -1`) and `m = Fin.last (n_w + 1)` (`j = n_w`). -/
def godunovFluxCoeff (a dw : ℝ) (K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ)
    (P_grid : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) (m : Fin (n_w + 2))
    (i : Fin (2 * N + 3)) : ℝ :=
  if h0 : m = 0 then 0
  else if hlast : m = Fin.last (n_w + 1) then 0
  else
    let jL : Fin (n_w + 1) := ⟨m.1 - 1, by omega⟩
    let jR : Fin (n_w + 1) := ⟨m.1, by
      have hm : m.1 ≠ n_w + 1 := fun hv ↦ hlast (Fin.ext hv)
      omega⟩
    godunovScalarFlux (P_grid jL i) (P_grid jR i)
      (gridPointFluxCoeff a dw K W_min W_max N n_w P_grid jL i)
      (gridPointFluxCoeff a dw K W_min W_max N n_w P_grid jR i)

@[simp]
lemma godunovFluxCoeff_zero (a dw : ℝ) (K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ)
    (P_grid : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) (i : Fin (2 * N + 3)) :
    godunovFluxCoeff a dw K W_min W_max N n_w P_grid 0 i = 0 := by
  rw [godunovFluxCoeff, dite_eq_left_iff.mpr fun h ↦ absurd rfl h]

@[simp]
lemma godunovFluxCoeff_last (a dw : ℝ) (K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ)
    (P_grid : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) (i : Fin (2 * N + 3)) :
    godunovFluxCoeff a dw K W_min W_max N n_w P_grid (Fin.last (n_w + 1)) i = 0 := by
  have hne : Fin.last (n_w + 1) ≠ 0 := Fin.ne_of_val_ne (by simp)
  rw [godunovFluxCoeff, dite_eq_right_iff.mpr fun h ↦ absurd h hne,
    dite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Interior Godunov flux formula at interface `j + 1/2` (`j : Fin n_w`, represented by
`j.castSucc.succ : Fin (n_w + 2)`). -/
lemma godunovFluxCoeff_interior (a dw : ℝ) (K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ)
    (P_grid : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) (j : Fin n_w)
    (i : Fin (2 * N + 3)) :
    godunovFluxCoeff a dw K W_min W_max N n_w P_grid j.castSucc.succ i =
      godunovScalarFlux (P_grid j.castSucc i) (P_grid j.succ i)
        (gridPointFluxCoeff a dw K W_min W_max N n_w P_grid j.castSucc i)
        (gridPointFluxCoeff a dw K W_min W_max N n_w P_grid j.succ i) := by
  have h0 : j.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
  have hlast : j.castSucc.succ ≠ Fin.last (n_w + 1) := by
    intro h
    have hval := congr_arg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hval
    omega
  rw [godunovFluxCoeff]
  split_ifs with h1
  · exact (h0 h1).elim
  · rfl

/-- Vector of Godunov interface flux coefficients `Φ_{j+1/2}^n ∈ ℝ^{2N+3}` (Eq. (4.20),
`NNLIF_lr.tex` line 137). -/
def godunovFluxVector (a dw : ℝ) (K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ)
    (P_grid : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) (m : Fin (n_w + 2)) :
    Fin (2 * N + 3) → ℝ :=
  fun i ↦ godunovFluxCoeff a dw K W_min W_max N n_w P_grid m i

lemma godunovFluxVector_def (a dw : ℝ) (K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ)
    (P_grid : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) (m : Fin (n_w + 2)) :
    godunovFluxVector a dw K W_min W_max N n_w P_grid m =
      fun i ↦ godunovFluxCoeff a dw K W_min W_max N n_w P_grid m i := by
  rfl

@[simp]
lemma godunovFluxVector_zero (a dw : ℝ) (K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ)
    (P_grid : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) :
    godunovFluxVector a dw K W_min W_max N n_w P_grid 0 = 0 := by
  ext i; simp [godunovFluxVector_def]

@[simp]
lemma godunovFluxVector_last (a dw : ℝ) (K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ)
    (P_grid : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) :
    godunovFluxVector a dw K W_min W_max N n_w P_grid (Fin.last (n_w + 1)) = 0 := by
  ext i; simp [godunovFluxVector_def]

/-- Voltage-space trial expansion `q_{N, j+1/2}^n(v) = ∑_{k=1}^{2N+3} Φ_{k, j+1/2}^n ψ_k(v)` of the
Godunov interface flux (Eq. (4.17), `NNLIF_lr.tex` line 119). -/
def godunovFluxExpansion (V_min V_R V_F a dw : ℝ) (K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ)
    (P_grid : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) (m : Fin (n_w + 2)) (v : ℝ) : ℝ :=
  trialCombination V_min V_R V_F N (godunovFluxVector a dw K W_min W_max N n_w P_grid m) v

lemma godunovFluxExpansion_def (V_min V_R V_F a dw : ℝ) (K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ)
    (P_grid : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) (m : Fin (n_w + 2)) (v : ℝ) :
    godunovFluxExpansion V_min V_R V_F a dw K W_min W_max N n_w P_grid m v =
      trialCombination V_min V_R V_F N (godunovFluxVector a dw K W_min W_max N n_w P_grid m) v := by
  rfl

/-! ### Fully Discrete Spectral-Godunov Step and Linear System Equivalence (Eqs. (4.18)–(4.20)) -/

/-- Strong residual of the semi-implicit spectral-Godunov time step at synaptic-weight node `w_j`
and voltage `v` (Eq. (4.18), `NNLIF_lr.tex` line 124). -/
def learningSchemeStrongResidual (V_min V_R V_F a ε dt dw : ℝ) (I_n sigma_fn K : ℝ → ℝ)
    (W_min W_max : ℝ) (N n_w : ℕ)
    (P_curr P_next : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ)
    (j : Fin (n_w + 1)) (v : ℝ) : ℝ :=
  let w_j := weightGridPoint W_min W_max n_w j
  let N_bar := discreteTotalFiringRate a dw N n_w P_curr
  let p_curr := trialCombination V_min V_R V_F N (P_curr j)
  let p_next := trialCombination V_min V_R V_F N (P_next j)
  let q_plus := godunovFluxExpansion V_min V_R V_F a dw K W_min W_max N n_w P_curr j.succ
  let q_minus := godunovFluxExpansion V_min V_R V_F a dw K W_min W_max N n_w P_curr j.castSucc
  (p_next v - p_curr v) / dt + (q_plus v - q_minus v) / dw +
    (1 / ε) * (deriv (fun u ↦ structuredDrift (I_n w_j) w_j (sigma_fn N_bar) u * p_next u) v -
      a * deriv (deriv p_next) v)

lemma learningSchemeStrongResidual_def (V_min V_R V_F a ε dt dw : ℝ) (I_n sigma_fn K : ℝ → ℝ)
    (W_min W_max : ℝ) (N n_w : ℕ)
    (P_curr P_next : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ)
    (j : Fin (n_w + 1)) (v : ℝ) :
    learningSchemeStrongResidual V_min V_R V_F a ε dt dw I_n sigma_fn K
        W_min W_max N n_w P_curr P_next j v =
      let w_j := weightGridPoint W_min W_max n_w j
      let N_bar := discreteTotalFiringRate a dw N n_w P_curr
      let p_curr := trialCombination V_min V_R V_F N (P_curr j)
      let p_next := trialCombination V_min V_R V_F N (P_next j)
      let q_plus := godunovFluxExpansion V_min V_R V_F a dw K W_min W_max N n_w P_curr j.succ
      let q_minus := godunovFluxExpansion V_min V_R V_F a dw K W_min W_max N n_w P_curr j.castSucc
      (p_next v - p_curr v) / dt + (q_plus v - q_minus v) / dw +
        (1 / ε) * (deriv (fun u ↦ structuredDrift (I_n w_j) w_j (sigma_fn N_bar) u * p_next u) v -
          a * deriv (deriv p_next) v) := by
  rfl

/-- Petrov-Galerkin variational step testing Eq. (4.18) against every test function `φ i`
(`NNLIF_lr.tex` lines 124–126). -/
def learningSchemeVariational {ι : Type*} (V_min V_R V_F a ε dt dw : ℝ)
    (I_n sigma_fn K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ) (φ : ι → ℝ → ℝ)
    (P_curr P_next : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) : Prop :=
  ∀ (j : Fin (n_w + 1)) (i : ι),
    (∫ v in V_min..V_F,
      learningSchemeStrongResidual V_min V_R V_F a ε dt dw I_n sigma_fn K
        W_min W_max N n_w P_curr P_next j v * φ i v) = 0

lemma learningSchemeVariational_def {ι : Type*} (V_min V_R V_F a ε dt dw : ℝ)
    (I_n sigma_fn K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ) (φ : ι → ℝ → ℝ)
    (P_curr P_next : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) :
    learningSchemeVariational V_min V_R V_F a ε dt dw I_n sigma_fn K
        W_min W_max N n_w φ P_curr P_next ↔
      ∀ (j : Fin (n_w + 1)) (i : ι),
        (∫ v in V_min..V_F,
          learningSchemeStrongResidual V_min V_R V_F a ε dt dw I_n sigma_fn K
            W_min W_max N n_w P_curr P_next j v * φ i v) = 0 :=
  Iff.rfl

/-- Fully discrete spectral-Godunov linear system Eq. (4.19) (`NNLIF_lr.tex` lines 128–132):
`(1 / Δt) Ŝ (P̂^{n+1}_j - P̂^n_j) + (1 / Δw) Ŝ (Φ^n_{j+1/2} - Φ^n_{j-1/2}) +`
`(1 / ε) (-Â + (I(w_j, t^n) + w_j σ(N̄^n)) B̂ - a Ĉ) P̂^{n+1}_j = 0`. -/
def learningSchemeLinearSystem {ι : Type*} (V_min V_R V_F a ε dt dw : ℝ)
    (I_n sigma_fn K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ) (φ : ι → ℝ → ℝ)
    (P_curr P_next : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) : Prop :=
  ∀ j : Fin (n_w + 1),
    let w_j := weightGridPoint W_min W_max n_w j
    let N_bar := discreteTotalFiringRate a dw N n_w P_curr
    let S := massMatrixS V_min V_R V_F N φ
    let Phi_plus := godunovFluxVector a dw K W_min W_max N n_w P_curr j.succ
    let Phi_minus := godunovFluxVector a dw K W_min W_max N n_w P_curr j.castSucc
    ((1 / dt) • S) *ᵥ (P_next j - P_curr j) +
      ((1 / dw) • S) *ᵥ (Phi_plus - Phi_minus) +
      (1 / ε) • ((-driftMatrixA V_min V_R V_F N φ +
        (I_n w_j + w_j * sigma_fn N_bar) • convMatrixB V_min V_R V_F N φ -
        a • diffMatrixC V_min V_R V_F N φ) *ᵥ P_next j) = 0

lemma learningSchemeLinearSystem_def {ι : Type*} (V_min V_R V_F a ε dt dw : ℝ)
    (I_n sigma_fn K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ) (φ : ι → ℝ → ℝ)
    (P_curr P_next : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) :
    learningSchemeLinearSystem V_min V_R V_F a ε dt dw I_n sigma_fn K
        W_min W_max N n_w φ P_curr P_next ↔
      ∀ j : Fin (n_w + 1),
        let w_j := weightGridPoint W_min W_max n_w j
        let N_bar := discreteTotalFiringRate a dw N n_w P_curr
        let S := massMatrixS V_min V_R V_F N φ
        let Phi_plus := godunovFluxVector a dw K W_min W_max N n_w P_curr j.succ
        let Phi_minus := godunovFluxVector a dw K W_min W_max N n_w P_curr j.castSucc
        ((1 / dt) • S) *ᵥ (P_next j - P_curr j) +
          ((1 / dw) • S) *ᵥ (Phi_plus - Phi_minus) +
          (1 / ε) • ((-driftMatrixA V_min V_R V_F N φ +
            (I_n w_j + w_j * sigma_fn N_bar) • convMatrixB V_min V_R V_F N φ -
            a • diffMatrixC V_min V_R V_F N φ) *ᵥ P_next j) = 0 :=
  Iff.rfl

/-- Exact equivalence between the Petrov-Galerkin variational formulation Eq. (4.18) and the
fully discrete matrix-vector system Eq. (4.19) for any continuous test basis `φ` on
`[V_min, V_F]`. -/
theorem learningSchemeVariational_iff_linearSystem {ι : Type*} {V_min V_R V_F : ℝ}
    (hL : V_min < V_R) (hR : V_R < V_F) (a ε dt dw : ℝ) (I_n sigma_fn K : ℝ → ℝ)
    (W_min W_max : ℝ) (N n_w : ℕ) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i : ι, ContinuousOn (φ i) (Icc V_min V_F))
    (P_curr P_next : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) :
    learningSchemeVariational V_min V_R V_F a ε dt dw I_n sigma_fn K
        W_min W_max N n_w φ P_curr P_next ↔
      learningSchemeLinearSystem V_min V_R V_F a ε dt dw I_n sigma_fn K
        W_min W_max N n_w φ P_curr P_next := by
  rw [learningSchemeVariational_def, learningSchemeLinearSystem_def]
  refine forall_congr' fun j ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  let w_j := weightGridPoint W_min W_max n_w j
  let N_bar := discreteTotalFiringRate a dw N n_w P_curr
  let c_j := I_n w_j + w_j * sigma_fn N_bar
  let p_curr := trialCombination V_min V_R V_F N (P_curr j)
  let p_next := trialCombination V_min V_R V_F N (P_next j)
  let Phi_plus := godunovFluxVector a dw K W_min W_max N n_w P_curr j.succ
  let Phi_minus := godunovFluxVector a dw K W_min W_max N n_w P_curr j.castSucc
  let q_plus := trialCombination V_min V_R V_F N Phi_plus
  let q_minus := trialCombination V_min V_R V_F N Phi_minus
  have hpw_c := trialComb_off_reset_props V_min V_R V_F N (P_curr j)
  have hpw_n := trialComb_off_reset_props V_min V_R V_F N (P_next j)
  have hpw_qp := trialComb_off_reset_props V_min V_R V_F N Phi_plus
  have hpw_qm := trialComb_off_reset_props V_min V_R V_F N Phi_minus
  have hIc : IntervalIntegrable (fun v ↦ p_curr v * φ i v) volume V_min V_F :=
    intervalIntegrable_piecewise_mul hL hR _ _
      (fun v hv ↦ (hpw_c.1 v hv).1) (fun v hv ↦ (hpw_c.2 v hv).1) (hφ i)
  have hIn : IntervalIntegrable (fun v ↦ p_next v * φ i v) volume V_min V_F :=
    intervalIntegrable_piecewise_mul hL hR _ _
      (fun v hv ↦ (hpw_n.1 v hv).1) (fun v hv ↦ (hpw_n.2 v hv).1) (hφ i)
  have hIqp : IntervalIntegrable (fun v ↦ q_plus v * φ i v) volume V_min V_F :=
    intervalIntegrable_piecewise_mul hL hR _ _
      (fun v hv ↦ (hpw_qp.1 v hv).1) (fun v hv ↦ (hpw_qp.2 v hv).1) (hφ i)
  have hIqm : IntervalIntegrable (fun v ↦ q_minus v * φ i v) volume V_min V_F :=
    intervalIntegrable_piecewise_mul hL hR _ _
      (fun v hv ↦ (hpw_qm.1 v hv).1) (fun v hv ↦ (hpw_qm.2 v hv).1) (hφ i)
  have hIx : IntervalIntegrable (fun v ↦ deriv (fun u ↦ u * p_next u) v * φ i v)
      volume V_min V_F :=
    intervalIntegrable_piecewise_mul hL hR _ _
      (fun v hv ↦ (hpw_n.1 v hv).2.2.1) (fun v hv ↦ (hpw_n.2 v hv).2.2.1) (hφ i)
  have hId : IntervalIntegrable (fun v ↦ deriv p_next v * φ i v) volume V_min V_F :=
    intervalIntegrable_piecewise_mul hL hR _ _
      (fun v hv ↦ (hpw_n.1 v hv).2.1) (fun v hv ↦ (hpw_n.2 v hv).2.1) (hφ i)
  have hIdd : IntervalIntegrable (fun v ↦ deriv (deriv p_next) v * φ i v) volume V_min V_F :=
    intervalIntegrable_piecewise_mul hL hR _ _
      (fun v hv ↦ (hpw_n.1 v hv).2.2.2) (fun v hv ↦ (hpw_n.2 v hv).2.2.2) (hφ i)
  let G : ℝ → ℝ := fun v ↦
    ((1 / dt) * (p_next v * φ i v) - (1 / dt) * (p_curr v * φ i v)) +
      ((1 / dw) * (q_plus v * φ i v) - (1 / dw) * (q_minus v * φ i v)) +
      (1 / ε) * (-deriv (fun u ↦ u * p_next u) v * φ i v +
        c_j * (deriv p_next v * φ i v) - a * (deriv (deriv p_next) v * φ i v))
  have hae : ∀ᵐ v ∂volume, v ∈ uIoc V_min V_F →
      learningSchemeStrongResidual V_min V_R V_F a ε dt dw I_n sigma_fn K
        W_min W_max N n_w P_curr P_next j v * φ i v = G v := by
    filter_upwards [Measure.ae_ne volume V_R] with v hv _
    have hdiff : DifferentiableAt ℝ p_next v ∧ DifferentiableAt ℝ (fun u ↦ u * p_next u) v := by
      rcases lt_trichotomy v V_R with hlt | rfl | hgt
      · exact ⟨(((trialCombLeftPoly V_min V_R N (P_next j)).hasDerivAt v).congr_of_eventuallyEq
            (by filter_upwards [Iio_mem_nhds hlt] with z hz using (hpw_n.1 z hz).1)
            ).differentiableAt,
          (((X * trialCombLeftPoly V_min V_R N (P_next j)).hasDerivAt v).congr_of_eventuallyEq
            (by
              filter_upwards [Iio_mem_nhds hlt] with z hz
              dsimp only [p_next]
              rw [eval_mul, eval_X, (hpw_n.1 z hz).1])
            ).differentiableAt⟩
      · exact (hv rfl).elim
      · exact ⟨(((trialCombRightPoly V_R V_F N (P_next j)).hasDerivAt v).congr_of_eventuallyEq
            (by filter_upwards [Ioi_mem_nhds hgt] with z hz using (hpw_n.2 z hz).1)
            ).differentiableAt,
          (((X * trialCombRightPoly V_R V_F N (P_next j)).hasDerivAt v).congr_of_eventuallyEq
            (by
              filter_upwards [Ioi_mem_nhds hgt] with z hz
              dsimp only [p_next]
              rw [eval_mul, eval_X, (hpw_n.2 z hz).1])
            ).differentiableAt⟩
    have hdr : deriv (fun u ↦ structuredDrift (I_n w_j) w_j (sigma_fn N_bar) u * p_next u) v =
        -deriv (fun u ↦ u * p_next u) v + c_j * deriv p_next v := by
      have heq : (fun u ↦ structuredDrift (I_n w_j) w_j (sigma_fn N_bar) u * p_next u) =
          fun u ↦ -(u * p_next u) + c_j * p_next u := by
        ext u; rw [structuredDrift_def]; dsimp only [c_j]; ring
      rw [heq]
      exact (hdiff.2.hasDerivAt.neg.add (hdiff.1.hasDerivAt.const_mul c_j)).deriv
    rw [learningSchemeStrongResidual_def]
    dsimp only [w_j, N_bar, p_curr, p_next, q_plus, q_minus]
    rw [godunovFluxExpansion_def, godunovFluxExpansion_def, hdr]
    dsimp only [G, c_j]
    ring
  rw [intervalIntegral.integral_congr_ae hae]
  dsimp only [G]
  have hterm1 : (∫ v in V_min..V_F,
        ((1 / dt) * (p_next v * φ i v) - (1 / dt) * (p_curr v * φ i v))) =
      (((1 / dt) • massMatrixS V_min V_R V_F N φ) *ᵥ (P_next j - P_curr j)) i := by
    rw [intervalIntegral.integral_sub (hIn.const_mul _) (hIc.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      (trialComb_bilinear_integrals hL hR N (P_next j) (hφ i)).1,
      (trialComb_bilinear_integrals hL hR N (P_curr j) (hφ i)).1]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, massMatrixS_apply,
      Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm2 : (∫ v in V_min..V_F,
        ((1 / dw) * (q_plus v * φ i v) - (1 / dw) * (q_minus v * φ i v))) =
      (((1 / dw) • massMatrixS V_min V_R V_F N φ) *ᵥ (Phi_plus - Phi_minus)) i := by
    rw [intervalIntegral.integral_sub (hIqp.const_mul _) (hIqm.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      (trialComb_bilinear_integrals hL hR N Phi_plus (hφ i)).1,
      (trialComb_bilinear_integrals hL hR N Phi_minus (hφ i)).1]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, massMatrixS_apply,
      Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm3 : (∫ v in V_min..V_F,
        (1 / ε) * (-deriv (fun u ↦ u * p_next u) v * φ i v +
          c_j * (deriv p_next v * φ i v) - a * (deriv (deriv p_next) v * φ i v))) =
      ((1 / ε) • ((-driftMatrixA V_min V_R V_F N φ +
        c_j • convMatrixB V_min V_R V_F N φ -
        a • diffMatrixC V_min V_R V_F N φ) *ᵥ P_next j)) i := by
    have hIx_neg : IntervalIntegrable
        (fun v ↦ -deriv (fun u ↦ u * p_next u) v * φ i v) volume V_min V_F := by
      convert hIx.neg using 1
      ext v; simp only [Pi.neg_apply, neg_mul]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hIx_neg.add (hId.const_mul _)) (hIdd.const_mul _),
      intervalIntegral.integral_add hIx_neg (hId.const_mul _),
      show (∫ v in V_min..V_F, -deriv (fun u ↦ u * p_next u) v * φ i v) =
        -(∫ v in V_min..V_F, deriv (fun u ↦ u * p_next u) v * φ i v) by
        simp only [neg_mul, intervalIntegral.integral_neg],
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      (trialComb_bilinear_integrals hL hR N (P_next j) (hφ i)).2.1,
      (trialComb_bilinear_integrals hL hR N (P_next j) (hφ i)).2.2.1,
      (trialComb_bilinear_integrals hL hR N (P_next j) (hφ i)).2.2.2]
    simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.add_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, driftMatrixA_apply, convMatrixB_apply,
      diffMatrixC_apply, mul_add, mul_sub, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hIx_neg' : IntervalIntegrable
      (fun v ↦ -deriv (fun u ↦ u * p_next u) v * φ i v) volume V_min V_F := by
    convert hIx.neg using 1
    ext v; simp only [Pi.neg_apply, neg_mul]
  have hRhs_int : IntervalIntegrable (fun v ↦ (1 / ε) *
      (-deriv (fun u ↦ u * p_next u) v * φ i v +
        c_j * (deriv p_next v * φ i v) - a * (deriv (deriv p_next) v * φ i v)))
      volume V_min V_F :=
    ((hIx_neg'.add (hId.const_mul _)).sub (hIdd.const_mul _)).const_mul _
  rw [intervalIntegral.integral_add
      (((hIn.const_mul _).sub (hIc.const_mul _)).add
        ((hIqp.const_mul _).sub (hIqm.const_mul _)))
      hRhs_int,
    intervalIntegral.integral_add
      ((hIn.const_mul _).sub (hIc.const_mul _))
      ((hIqp.const_mul _).sub (hIqm.const_mul _)),
    hterm1, hterm2, hterm3]
  simp only [Pi.add_apply, Pi.zero_apply, c_j, Phi_plus, Phi_minus]
  rfl

/-! ### Discrete Conservation and Asymptotic-Preserving Properties (`NNLIF_lr.tex` line 143) -/

/-- Exact telescoping cancellation of the Godunov `w`-convection fluxes across all cells
`j = 0, ..., n_w` due to the zero boundary fluxes `Φ_{-1/2}^n = Φ_{n_w + 1/2}^n = 0`
(`NNLIF_lr.tex` line 143). -/
theorem sum_godunovFluxVector_sub_eq_zero (a dw : ℝ) (K : ℝ → ℝ) (W_min W_max : ℝ)
    (N n_w : ℕ) (P_grid : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ) :
    ∑ j : Fin (n_w + 1),
      (godunovFluxVector a dw K W_min W_max N n_w P_grid j.succ -
        godunovFluxVector a dw K W_min W_max N n_w P_grid j.castSucc) = 0 := by
  rw [fin_sum_succ_sub_castSucc n_w (godunovFluxVector a dw K W_min W_max N n_w P_grid),
    godunovFluxVector_last, godunovFluxVector_zero, sub_self]

/-- Summing the fully discrete spectral-Godunov system Eq. (4.19) over `j = 0, ..., n_w`
eliminates the `w`-direction Godunov fluxes identically (`NNLIF_lr.tex` line 143). -/
theorem sum_learningSchemeLinearSystem_elim_flux {ι : Type*} (V_min V_R V_F a ε dt dw : ℝ)
    (I_n sigma_fn K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ) (φ : ι → ℝ → ℝ)
    {P_curr P_next : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ}
    (hsys : learningSchemeLinearSystem V_min V_R V_F a ε dt dw I_n sigma_fn K
      W_min W_max N n_w φ P_curr P_next) :
    let S := massMatrixS V_min V_R V_F N φ
    ∑ j : Fin (n_w + 1),
      (((1 / dt) • S) *ᵥ (P_next j - P_curr j) +
        (1 / ε) • ((-driftMatrixA V_min V_R V_F N φ +
          (I_n (weightGridPoint W_min W_max n_w j) +
            weightGridPoint W_min W_max n_w j *
              sigma_fn (discreteTotalFiringRate a dw N n_w P_curr)) •
            convMatrixB V_min V_R V_F N φ -
          a • diffMatrixC V_min V_R V_F N φ) *ᵥ P_next j)) = 0 := by
  intro S
  have hsum_eq := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ hsys j
  have hflux_sum : (∑ j : Fin (n_w + 1),
      ((1 / dw) • S) *ᵥ
        (godunovFluxVector a dw K W_min W_max N n_w P_curr j.succ -
          godunovFluxVector a dw K W_min W_max N n_w P_curr j.castSucc)) = 0 := by
    simp only [← Matrix.mulVecLin_apply, ← map_sum]
    rw [sum_godunovFluxVector_sub_eq_zero a dw K W_min W_max N n_w P_curr, map_zero]
  simp only [Finset.sum_add_distrib, add_assoc] at hsum_eq ⊢
  rw [hflux_sum, zero_add] at hsum_eq
  exact hsum_eq

/-- Joint discrete `(v, w)` mass conservation (`NNLIF_lr.tex` line 143): whenever the constant
function `1` lies in the test space `span(range φ)` and `Δt ≠ 0`, every solution of the
spectral-Godunov linear system Eq. (4.19) preserves the total discrete `(v, w)` integral
`Δw ∑_{j=0}^{n_w} ∫_{V_min}^{V_F} p_{N, j}(v) dv` between consecutive time steps. -/
theorem learningScheme_mass_conservation {ι : Type*} {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) {a ε dt dw : ℝ} (hdt : dt ≠ 0) (I_n sigma_fn K : ℝ → ℝ)
    (W_min W_max : ℝ) (N n_w : ℕ) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i : ι, ContinuousOn (φ i) (Icc V_min V_F))
    (hone : (fun _ : ℝ ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range φ))
    {P_curr P_next : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ}
    (hsys : learningSchemeLinearSystem V_min V_R V_F a ε dt dw I_n sigma_fn K
      W_min W_max N n_w φ P_curr P_next) :
    dw * ∑ j : Fin (n_w + 1),
        ∫ v in V_min..V_F, trialCombination V_min V_R V_F N (P_next j) v =
      dw * ∑ j : Fin (n_w + 1),
        ∫ v in V_min..V_F, trialCombination V_min V_R V_F N (P_curr j) v := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hone
  have hc_one : ∀ v : ℝ, ∑ i ∈ c.support, c i * φ i v = 1 := fun v ↦ by
    simpa [Finsupp.sum, smul_eq_mul] using congr_fun hc v
  have hS_pair : ∀ u : Fin (2 * N + 3) → ℝ,
      ∑ i ∈ c.support, c i * (massMatrixS V_min V_R V_F N φ *ᵥ u) i =
        ∫ v in V_min..V_F, trialCombination V_min V_R V_F N u v := fun u ↦ by
    have hpw := trialComb_off_reset_props V_min V_R V_F N u
    have hrew : ∀ i : ι, (massMatrixS V_min V_R V_F N φ *ᵥ u) i =
        ∫ v in V_min..V_F, trialCombination V_min V_R V_F N u v * φ i v := fun i ↦ by
      rw [(trialComb_bilinear_integrals hL hR N u (hφ i)).1]
      simp [Matrix.mulVec, dotProduct, massMatrixS_apply, mul_comm]
    simp_rw [hrew]
    exact sum_finsupp_mul_integral_eq c hc_one fun i ↦ intervalIntegrable_piecewise_mul hL hR _ _
      (fun v hv ↦ (hpw.1 v hv).1) (fun v hv ↦ (hpw.2 v hv).1) (hφ i)
  have hABC_zero : ∀ (c_conv : ℝ) (u : Fin (2 * N + 3) → ℝ),
      ∑ i ∈ c.support, c i * ((-driftMatrixA V_min V_R V_F N φ +
        c_conv • convMatrixB V_min V_R V_F N φ -
        a • diffMatrixC V_min V_R V_F N φ) *ᵥ u) i = 0 := fun c_conv u ↦ by
    have hpw := trialComb_off_reset_props V_min V_R V_F N u
    have hA : ∑ i ∈ c.support, c i * (driftMatrixA V_min V_R V_F N φ *ᵥ u) i = 0 := by
      have hrew : ∀ i : ι, (driftMatrixA V_min V_R V_F N φ *ᵥ u) i =
          ∫ v in V_min..V_F, deriv (fun w ↦ w * trialCombination V_min V_R V_F N u w) v * φ i v :=
        fun i ↦ by
          rw [(trialComb_bilinear_integrals hL hR N u (hφ i)).2.1]
          simp [Matrix.mulVec, dotProduct, driftMatrixA_apply, mul_comm]
      simp_rw [hrew]
      rw [sum_finsupp_mul_integral_eq c hc_one fun i ↦ intervalIntegrable_piecewise_mul hL hR _ _
        (fun v hv ↦ (hpw.1 v hv).2.2.1) (fun v hv ↦ (hpw.2 v hv).2.2.1) (hφ i)]
      have h1 := (trialComb_bilinear_integrals hL hR N u (θ := fun _ ↦ 1) continuousOn_const).2.1
      simpa [integral_deriv_mul_id_trialBasis_eq_zero hL hR N] using h1
    have hB : ∑ i ∈ c.support, c i * (convMatrixB V_min V_R V_F N φ *ᵥ u) i = 0 := by
      have hrew : ∀ i : ι, (convMatrixB V_min V_R V_F N φ *ᵥ u) i =
          ∫ v in V_min..V_F, deriv (trialCombination V_min V_R V_F N u) v * φ i v := fun i ↦ by
        rw [(trialComb_bilinear_integrals hL hR N u (hφ i)).2.2.1]
        simp [Matrix.mulVec, dotProduct, convMatrixB_apply, mul_comm]
      simp_rw [hrew]
      rw [sum_finsupp_mul_integral_eq c hc_one fun i ↦ intervalIntegrable_piecewise_mul hL hR _ _
        (fun v hv ↦ (hpw.1 v hv).2.1) (fun v hv ↦ (hpw.2 v hv).2.1) (hφ i)]
      have h1 :=
        (trialComb_bilinear_integrals hL hR N u (θ := fun _ ↦ 1) continuousOn_const).2.2.1
      simpa [integral_deriv_trialBasis_eq_zero hL hR N] using h1
    have hC : ∑ i ∈ c.support, c i * (diffMatrixC V_min V_R V_F N φ *ᵥ u) i = 0 := by
      have hrew : ∀ i : ι, (diffMatrixC V_min V_R V_F N φ *ᵥ u) i =
          ∫ v in V_min..V_F, deriv (deriv (trialCombination V_min V_R V_F N u)) v * φ i v :=
        fun i ↦ by
          rw [(trialComb_bilinear_integrals hL hR N u (hφ i)).2.2.2]
          simp [Matrix.mulVec, dotProduct, diffMatrixC_apply, mul_comm]
      simp_rw [hrew]
      rw [sum_finsupp_mul_integral_eq c hc_one fun i ↦ intervalIntegrable_piecewise_mul hL hR _ _
        (fun v hv ↦ (hpw.1 v hv).2.2.2) (fun v hv ↦ (hpw.2 v hv).2.2.2) (hφ i)]
      have h1 :=
        (trialComb_bilinear_integrals hL hR N u (θ := fun _ ↦ 1) continuousOn_const).2.2.2
      simpa [integral_deriv_deriv_trialBasis_eq_zero hL hR N] using h1
    have hlin : (∑ i ∈ c.support, c i * ((-driftMatrixA V_min V_R V_F N φ +
          c_conv • convMatrixB V_min V_R V_F N φ -
          a • diffMatrixC V_min V_R V_F N φ) *ᵥ u) i) =
        -(∑ i ∈ c.support, c i * (driftMatrixA V_min V_R V_F N φ *ᵥ u) i) +
          c_conv * (∑ i ∈ c.support, c i * (convMatrixB V_min V_R V_F N φ *ᵥ u) i) -
          a * (∑ i ∈ c.support, c i * (diffMatrixC V_min V_R V_F N φ *ᵥ u) i) := by
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
        Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sub,
        mul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        Finset.mul_sum]
      refine congr_arg₂ (· - ·) (congr_arg₂ (· + ·) rfl ?_) ?_ <;>
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin, hA, hB, hC]; ring
  have hsum_elim := sum_learningSchemeLinearSystem_elim_flux V_min V_R V_F a ε dt dw
    I_n sigma_fn K W_min W_max N n_w φ hsys
  have hpair : ∑ i ∈ c.support, c i *
      (∑ j : Fin (n_w + 1),
        (((1 / dt) • massMatrixS V_min V_R V_F N φ) *ᵥ (P_next j - P_curr j) +
          (1 / ε) • ((-driftMatrixA V_min V_R V_F N φ +
            (I_n (weightGridPoint W_min W_max n_w j) +
              weightGridPoint W_min W_max n_w j *
                sigma_fn (discreteTotalFiringRate a dw N n_w P_curr)) •
              convMatrixB V_min V_R V_F N φ -
            a • diffMatrixC V_min V_R V_F N φ) *ᵥ P_next j))) i = 0 := by
    rw [hsum_elim]; simp
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Matrix.smul_mulVec,
    smul_eq_mul, Finset.mul_sum] at hpair
  rw [Finset.sum_comm] at hpair
  have hterm_j : ∀ j ∈ (Finset.univ : Finset (Fin (n_w + 1))),
      (∑ i ∈ c.support,
        c i * ((1 / dt) * (massMatrixS V_min V_R V_F N φ *ᵥ (P_next j - P_curr j)) i +
          (1 / ε) * ((-driftMatrixA V_min V_R V_F N φ +
            (I_n (weightGridPoint W_min W_max n_w j) +
              weightGridPoint W_min W_max n_w j *
                sigma_fn (discreteTotalFiringRate a dw N n_w P_curr)) •
              convMatrixB V_min V_R V_F N φ -
            a • diffMatrixC V_min V_R V_F N φ) *ᵥ P_next j) i)) =
      (1 / dt) * ∫ v in V_min..V_F,
        trialCombination V_min V_R V_F N (P_next j - P_curr j) v := fun j _ ↦ by
    have hsplit : (∑ i ∈ c.support,
          c i * ((1 / dt) * (massMatrixS V_min V_R V_F N φ *ᵥ (P_next j - P_curr j)) i +
            (1 / ε) * ((-driftMatrixA V_min V_R V_F N φ +
              (I_n (weightGridPoint W_min W_max n_w j) +
                weightGridPoint W_min W_max n_w j *
                  sigma_fn (discreteTotalFiringRate a dw N n_w P_curr)) •
                convMatrixB V_min V_R V_F N φ -
              a • diffMatrixC V_min V_R V_F N φ) *ᵥ P_next j) i)) =
        (1 / dt) * (∑ i ∈ c.support,
            c i * (massMatrixS V_min V_R V_F N φ *ᵥ (P_next j - P_curr j)) i) +
          (1 / ε) * (∑ i ∈ c.support,
            c i * ((-driftMatrixA V_min V_R V_F N φ +
              (I_n (weightGridPoint W_min W_max n_w j) +
                weightGridPoint W_min W_max n_w j *
                  sigma_fn (discreteTotalFiringRate a dw N n_w P_curr)) •
                convMatrixB V_min V_R V_F N φ -
              a • diffMatrixC V_min V_R V_F N φ) *ᵥ P_next j) i) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congr_arg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, hS_pair, hABC_zero, mul_zero, add_zero]
  rw [Finset.sum_congr rfl hterm_j, ← Finset.mul_sum] at hpair
  have hsum_int_zero : ∑ j : Fin (n_w + 1),
      (∫ v in V_min..V_F, trialCombination V_min V_R V_F N (P_next j - P_curr j) v) = 0 :=
    (mul_eq_zero.1 hpair).resolve_left (one_div_ne_zero hdt)
  have hsub_int : ∀ j : Fin (n_w + 1),
      (∫ v in V_min..V_F, trialCombination V_min V_R V_F N (P_next j - P_curr j) v) =
        (∫ v in V_min..V_F, trialCombination V_min V_R V_F N (P_next j) v) -
          ∫ v in V_min..V_F, trialCombination V_min V_R V_F N (P_curr j) v := fun j ↦ by
    have hpw_n := trialComb_off_reset_props V_min V_R V_F N (P_next j)
    have hpw_c := trialComb_off_reset_props V_min V_R V_F N (P_curr j)
    have hIn : IntervalIntegrable (trialCombination V_min V_R V_F N (P_next j))
        volume V_min V_F := by
      simpa using intervalIntegrable_piecewise_mul hL hR _ _
        (fun v hv ↦ (hpw_n.1 v hv).1) (fun v hv ↦ (hpw_n.2 v hv).1)
        (θ := fun _ ↦ 1) continuousOn_const
    have hIc : IntervalIntegrable (trialCombination V_min V_R V_F N (P_curr j))
        volume V_min V_F := by
      simpa using intervalIntegrable_piecewise_mul hL hR _ _
        (fun v hv ↦ (hpw_c.1 v hv).1) (fun v hv ↦ (hpw_c.2 v hv).1)
        (θ := fun _ ↦ 1) continuousOn_const
    have heq : trialCombination V_min V_R V_F N (P_next j - P_curr j) =
        fun v ↦ trialCombination V_min V_R V_F N (P_next j) v -
          trialCombination V_min V_R V_F N (P_curr j) v := by
      ext v; simp [trialCombination_def, sub_mul, Finset.sum_sub_distrib]
    rw [heq, intervalIntegral.integral_sub hIn hIc]
  simp_rw [hsub_int, Finset.sum_sub_distrib, sub_eq_zero] at hsum_int_zero
  exact congr_arg (dw * ·) hsum_int_zero

/-- Joint discrete `(v, w)` mass conservation for the modified constant-replacement test basis
`tildeTestBasis` (`Ṽ_N = W_N - {ψ_{k₀}} + {1}`, `NNLIF_lr.tex` line 143). -/
theorem learningScheme_mass_conservation_tilde {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) {a ε dt dw : ℝ} (hdt : dt ≠ 0) (I_n sigma_fn K : ℝ → ℝ)
    (W_min W_max : ℝ) (N n_w : ℕ) (k₀ : Fin (2 * N + 3))
    {P_curr P_next : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ}
    (hsys : learningSchemeLinearSystem V_min V_R V_F a ε dt dw I_n sigma_fn K
      W_min W_max N n_w (tildeTestBasis V_min V_R V_F N k₀) P_curr P_next) :
    dw * ∑ j : Fin (n_w + 1),
        ∫ v in V_min..V_F, trialCombination V_min V_R V_F N (P_next j) v =
      dw * ∑ j : Fin (n_w + 1),
        ∫ v in V_min..V_F, trialCombination V_min V_R V_F N (P_curr j) v :=
  learningScheme_mass_conservation hL hR hdt I_n sigma_fn K W_min W_max N n_w
    (fun i ↦ by
      by_cases hik : i = k₀
      · subst hik; simp [tildeTestBasis_def, continuousOn_const]
      · simp [tildeTestBasis_def, hik, (continuous_trialBasis hL hR N i).continuousOn])
    (tildeTestSpace_def V_min V_R V_F N k₀ ▸ one_mem_tildeTestSpace V_min V_R V_F N k₀) hsys

/-- Joint discrete `(v, w)` mass conservation for the Modified Petrov-Galerkin Method test basis
`mpgmTestBasis` (`V_N = W_N + {1}`, `NNLIF_lr.tex` line 143). -/
theorem learningScheme_mass_conservation_mpgm {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) {a ε dt dw : ℝ} (hdt : dt ≠ 0) (I_n sigma_fn K : ℝ → ℝ)
    (W_min W_max : ℝ) (N n_w : ℕ)
    {P_curr P_next : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ}
    (hsys : learningSchemeLinearSystem V_min V_R V_F a ε dt dw I_n sigma_fn K
      W_min W_max N n_w (mpgmTestBasis V_min V_R V_F N) P_curr P_next) :
    dw * ∑ j : Fin (n_w + 1),
        ∫ v in V_min..V_F, trialCombination V_min V_R V_F N (P_next j) v =
      dw * ∑ j : Fin (n_w + 1),
        ∫ v in V_min..V_F, trialCombination V_min V_R V_F N (P_curr j) v :=
  learningScheme_mass_conservation hL hR hdt I_n sigma_fn K W_min W_max N n_w
    (Fin.lastCases (by simp [continuousOn_const])
      (fun k ↦ by simp [(continuous_trialBasis hL hR N k).continuousOn]))
    (mpgmTestSpace_def V_min V_R V_F N ▸ one_mem_mpgmTestSpace V_min V_R V_F N) hsys

/-- Algebraic scaling of Eq. (4.19) by `ε ≠ 0` isolating the stiff quasi-stationary operator
`(-Â + (I(w_j, t^n) + w_j σ(N̄^n)) B̂ - a Ĉ) P̂^{n+1}_j` (`NNLIF_lr.tex` line 143). -/
theorem learningSchemeLinearSystem_mul_eps {ι : Type*} (V_min V_R V_F a : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (dt dw : ℝ) (I_n sigma_fn K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ)
    (φ : ι → ℝ → ℝ) {P_curr P_next : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ}
    (hsys : learningSchemeLinearSystem V_min V_R V_F a ε dt dw I_n sigma_fn K
      W_min W_max N n_w φ P_curr P_next) (j : Fin (n_w + 1)) :
    let w_j := weightGridPoint W_min W_max n_w j
    let N_bar := discreteTotalFiringRate a dw N n_w P_curr
    let S := massMatrixS V_min V_R V_F N φ
    let Phi_plus := godunovFluxVector a dw K W_min W_max N n_w P_curr j.succ
    let Phi_minus := godunovFluxVector a dw K W_min W_max N n_w P_curr j.castSucc
    (-driftMatrixA V_min V_R V_F N φ +
        (I_n w_j + w_j * sigma_fn N_bar) • convMatrixB V_min V_R V_F N φ -
        a • diffMatrixC V_min V_R V_F N φ) *ᵥ P_next j =
      -(ε • (((1 / dt) • S) *ᵥ (P_next j - P_curr j) +
        ((1 / dw) • S) *ᵥ (Phi_plus - Phi_minus))) := by
  intro w_j N_bar S Phi_plus Phi_minus
  have hj := hsys j
  dsimp only at hj
  have hmul : ε • ((((1 / dt) • S) *ᵥ (P_next j - P_curr j) +
      ((1 / dw) • S) *ᵥ (Phi_plus - Phi_minus)) +
      (1 / ε) • ((-driftMatrixA V_min V_R V_F N φ +
        (I_n w_j + w_j * sigma_fn N_bar) • convMatrixB V_min V_R V_F N φ -
        a • diffMatrixC V_min V_R V_F N φ) *ᵥ P_next j)) = 0 := by
    rw [hj, smul_zero]
  rw [smul_add, smul_smul, mul_one_div_cancel hε, one_smul] at hmul
  exact eq_neg_of_add_eq_zero_right hmul

/-- Asymptotic-preserving (`ε → 0⁺`) convergence to the quasi-stationary Fokker-Planck balance
(`NNLIF_lr.tex` line 143): whenever `P_next_ε ε j` solves Eq. (4.19) for `ε > 0` and converges to
`P_lim j` as `ε → 0⁺`, the fast-scale stiff operator
`(-Â + (I(w_j, t^n) + w_j σ(N̄^n)) B̂ - a Ĉ) P̂^{n+1}_j(ε)` tends to `0` along `𝓝[>] 0`. -/
theorem tendsto_learningScheme_quasiStationary_zero {ι : Type*} (V_min V_R V_F a dt dw : ℝ)
    (I_n sigma_fn K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ) (φ : ι → ℝ → ℝ)
    (P_curr : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ)
    (P_next_ε : ℝ → Fin (n_w + 1) → Fin (2 * N + 3) → ℝ)
    (hsys : ∀ ε > 0, learningSchemeLinearSystem V_min V_R V_F a ε dt dw I_n sigma_fn K
      W_min W_max N n_w φ P_curr (P_next_ε ε))
    (j : Fin (n_w + 1)) (P_lim_j : Fin (2 * N + 3) → ℝ)
    (hlim : Tendsto (fun ε ↦ P_next_ε ε j) (𝓝[>] 0) (𝓝 P_lim_j)) :
    let w_j := weightGridPoint W_min W_max n_w j
    let N_bar := discreteTotalFiringRate a dw N n_w P_curr
    Tendsto (fun ε ↦
        (-driftMatrixA V_min V_R V_F N φ +
          (I_n w_j + w_j * sigma_fn N_bar) • convMatrixB V_min V_R V_F N φ -
          a • diffMatrixC V_min V_R V_F N φ) *ᵥ P_next_ε ε j)
      (𝓝[>] 0) (𝓝 0) := by
  intro w_j N_bar
  let S := massMatrixS V_min V_R V_F N φ
  let Phi_plus := godunovFluxVector a dw K W_min W_max N n_w P_curr j.succ
  let Phi_minus := godunovFluxVector a dw K W_min W_max N n_w P_curr j.castSucc
  let B_lim : ι → ℝ :=
    ((1 / dt) • S) *ᵥ (P_lim_j - P_curr j) + ((1 / dw) • S) *ᵥ (Phi_plus - Phi_minus)
  have h_bracket : Tendsto (fun ε ↦
      ((1 / dt) • S) *ᵥ (P_next_ε ε j - P_curr j) +
        ((1 / dw) • S) *ᵥ (Phi_plus - Phi_minus))
      (𝓝[>] 0) (𝓝 B_lim) := by
    have hsub : Tendsto (fun ε ↦ P_next_ε ε j - P_curr j) (𝓝[>] 0) (𝓝 (P_lim_j - P_curr j)) :=
      hlim.sub tendsto_const_nhds
    exact (tendsto_mulVec ((1 / dt) • S) hsub).add tendsto_const_nhds
  have h_eps : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h_rhs : Tendsto (fun ε ↦
      -(ε • (((1 / dt) • S) *ᵥ (P_next_ε ε j - P_curr j) +
        ((1 / dw) • S) *ᵥ (Phi_plus - Phi_minus))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (h_eps.smul h_bracket).neg
  refine h_rhs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (learningSchemeLinearSystem_mul_eps V_min V_R V_F a hε.ne' dt dw I_n sigma_fn K
    W_min W_max N n_w φ (hsys ε hε) j).symm

/-- Limiting quasi-stationary balance `(-Â + (I(w_j, t^n) + w_j σ(N̄^n)) B̂ - a Ĉ) P_lim_j = 0`
satisfied by any `ε → 0⁺` limit `P_lim_j` of the spectral-Godunov scheme
(`NNLIF_lr.tex` line 143). -/
theorem learningScheme_quasiStationary_limit_eq_zero {ι : Type*} (V_min V_R V_F a dt dw : ℝ)
    (I_n sigma_fn K : ℝ → ℝ) (W_min W_max : ℝ) (N n_w : ℕ) (φ : ι → ℝ → ℝ)
    (P_curr : Fin (n_w + 1) → Fin (2 * N + 3) → ℝ)
    (P_next_ε : ℝ → Fin (n_w + 1) → Fin (2 * N + 3) → ℝ)
    (hsys : ∀ ε > 0, learningSchemeLinearSystem V_min V_R V_F a ε dt dw I_n sigma_fn K
      W_min W_max N n_w φ P_curr (P_next_ε ε))
    (j : Fin (n_w + 1)) (P_lim_j : Fin (2 * N + 3) → ℝ)
    (hlim : Tendsto (fun ε ↦ P_next_ε ε j) (𝓝[>] 0) (𝓝 P_lim_j)) :
    let w_j := weightGridPoint W_min W_max n_w j
    let N_bar := discreteTotalFiringRate a dw N n_w P_curr
    (-driftMatrixA V_min V_R V_F N φ +
      (I_n w_j + w_j * sigma_fn N_bar) • convMatrixB V_min V_R V_F N φ -
      a • diffMatrixC V_min V_R V_F N φ) *ᵥ P_lim_j = 0 := by
  intro w_j N_bar
  let M := -driftMatrixA V_min V_R V_F N φ +
    (I_n w_j + w_j * sigma_fn N_bar) • convMatrixB V_min V_R V_F N φ -
    a • diffMatrixC V_min V_R V_F N φ
  have h1 := tendsto_learningScheme_quasiStationary_zero V_min V_R V_F a dt dw
    I_n sigma_fn K W_min W_max N n_w φ P_curr P_next_ε hsys j P_lim_j hlim
  exact tendsto_nhds_unique (tendsto_mulVec M hlim) h1

end Papers.arxiv_2305_00275

end
