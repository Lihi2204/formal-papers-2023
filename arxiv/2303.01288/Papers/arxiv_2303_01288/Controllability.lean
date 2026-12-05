module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Leparoux, Riccardo Bonalli, Bruno
   Hérissé, Frédéric Jean, "Statistical Linearization for Robust Motion Planning",
   arXiv:2303.01288 (v1), https://arxiv.org/abs/2303.01288. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.EuclideanChowRashevskii
public import Papers.arxiv_2303_01288.BoundedEstimates

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Approximation-Constrained Controllability for Control-Linear Systems

This module formalizes under standard Lean axioms Section 3.2 (`\label{sec:contr}`,
`Justification.tex`, lines 182–269) of `arXiv:2303.01288v1`:

1. **Control-linear drift & Assumption 2 (`\label{assu:controlAffine}`, `\label{eq:Lie}`)**:
   `controlLinearDrift`, its bridge `isDetTrajectory_controlLinearDrift_iff` with
   `VectorField.IsControlLinearTrajectory`, spatial Jacobian expansion and Cauchy–Schwarz bound
   `‖spatialJacobian (controlLinearDrift F) x u‖ ≤ √k * L * ‖u‖`,
   `IsControlLinearBracketGenerating`, its sharp implication
   `IsControlLinearBracketGenerating.isUniformDerivativeBounded` to Assumption 1 with modulus
   `φ(r) = √k * L * r`, and the `k = 2` counterexample
   `not_literal_controlLinear_modulus_without_sqrt_k` refuting `φ(r) = L * r` without `√k`.
2. **Fundamental matrix $\Phi_u(t, s)$ & Lyapunov propagator (`Justification.tex:239–258`)**:
   `IsLinearMatrixPropagator`, global Carathéodory existence, uniqueness, and Grönwall bound
   `‖Φ t‖ ≤ exp(∫_s^t ‖A τ‖ dτ)`, plus global Carathéodory existence, positive-semidefinite
   preservation, and variation-of-parameters formula `IsStatLinTrajectory.cov_eq_propagator`.
3. **Time-rescaled steering $u_\eta$, Proposition 4 (`\label{prop:controll}`), Remark 3,
   stochastic $\varepsilon$-steering, and Heisenberg witness**:
   `timeRescaledControl`, Proposition 5 (`exists_approxAdmissible_steering` and
   `exists_approxAdmissible_steering_literal_modulus`), Remark 3
   (`exists_approxAdmissible_steering_zero_cov`), `exists_stochastic_eps_steering`, and the
   non-abelian Heisenberg benchmark `heisenberg_satisfies_controlLinearBracketGenerating`.

## Main declarations

* `Papers.«arxiv-2303.01288».controlLinearDrift`,
  `Papers.«arxiv-2303.01288».isDetTrajectory_controlLinearDrift_iff`,
  `Papers.«arxiv-2303.01288».spatialJacobian_controlLinearDrift`,
  `Papers.«arxiv-2303.01288».norm_spatialJacobian_controlLinearDrift_le`
* `Papers.«arxiv-2303.01288».IsControlLinearBracketGenerating`,
  `Papers.«arxiv-2303.01288».IsControlLinearBracketGenerating.isUniformDerivativeBounded`,
  `Papers.«arxiv-2303.01288».not_literal_controlLinear_modulus_without_sqrt_k`
* `Papers.«arxiv-2303.01288».IsLinearMatrixPropagator`,
  `Papers.«arxiv-2303.01288».exists_isLinearMatrixPropagator`,
  `Papers.«arxiv-2303.01288».exists_cov_isStatLinTrajectory`,
  `Papers.«arxiv-2303.01288».IsStatLinTrajectory.cov_eq_propagator`
* `Papers.«arxiv-2303.01288».timeRescaledControl`,
  `Papers.«arxiv-2303.01288».exists_approxAdmissible_steering`,
  `Papers.«arxiv-2303.01288».exists_approxAdmissible_steering_literal_modulus`,
  `Papers.«arxiv-2303.01288».exists_approxAdmissible_steering_zero_cov`,
  `Papers.«arxiv-2303.01288».exists_stochastic_eps_steering`
* `Papers.«arxiv-2303.01288».heisenberg_satisfies_controlLinearBracketGenerating`,
  `Papers.«arxiv-2303.01288».exists_heisenberg_approxAdmissible_steering`

## Source correspondence

`arXiv:2303.01288v1`, Section 3.2 (`Justification.tex`,
`\label{sec:contr}`):
* Assumption 2 (`\label{assu:controlAffine}`, `\label{eq:Lie}`) & line 204:
  `controlLinearDrift`, `IsControlLinearBracketGenerating`,
  `IsControlLinearBracketGenerating.isUniformDerivativeBounded`.
* Equations (226)–(258) & Proposition 4 (`\label{prop:controll}`, `\label{eq:appConstr}`):
  `IsLinearMatrixPropagator`, `IsStatLinTrajectory.cov_eq_propagator`, `timeRescaledControl`,
  `exists_approxAdmissible_steering`, `exists_approxAdmissible_steering_literal_modulus`.
* Remark 3 (`Justification.tex:215–217`): `exists_approxAdmissible_steering_zero_cov`.

## Formalization notes

* `arXiv:2303.01288v1`, `Justification.tex` line 204: under `‖D_x f_i(x)‖ ≤ L` (`i = 1, ..., k`),
  the Euclidean operator norm of `D_x f(x, u) = ∑_i u_i D_x f_i(x)` satisfies the sharp bound
  `‖D_x f(x, u)‖ ≤ L ∑_i |u_i| ≤ √k L ‖u‖` rather than `L ‖u‖` when `k ≥ 2` (witnessed by
  `not_literal_controlLinear_modulus_without_sqrt_k`); Proposition 4 holds under both `√k L r` and
  `L r`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped ContDiff NNReal ENNReal Topology Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2303_01288

/-! ### 1. Control-Linear Drift, Assumption 2, Sharp `√k` Modulus, and `k = 2` Counterexample -/

/-- Control-linear drift $f(x, u) = \sum_{i=1}^k u_i F_i(x)$ (`\label{assu:controlAffine}`-2). -/
def controlLinearDrift {n k : ℕ}
    (F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin k, u.ofLp i • F i x

/-- Definitional unfolding of `controlLinearDrift`. -/
theorem controlLinearDrift_def {n k : ℕ}
    (F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin k)) :
    controlLinearDrift F x u = ∑ i : Fin k, u.ofLp i • F i x := by rfl

/-- Pointwise evaluation of `controlLinearDrift`. -/
@[simp, grind =]
theorem controlLinearDrift_apply {n k : ℕ}
    (F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin k)) :
    controlLinearDrift F x u = ∑ i : Fin k, u.ofLp i • F i x := by rfl

/-- At zero control input, `controlLinearDrift F x 0 = 0`. -/
theorem controlLinearDrift_zero_right {n k : ℕ}
    (F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : controlLinearDrift F x 0 = 0 := by
  simp [controlLinearDrift_apply]

private lemma sum_abs_ofLp_le_sqrt_mul_norm {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) :
    ∑ i : Fin k, |u.ofLp i| ≤ Real.sqrt (k : ℝ) * ‖u‖ := by
  have hsum_nn : 0 ≤ ∑ i : Fin k, |u.ofLp i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hrhs_nn : 0 ≤ Real.sqrt (k : ℝ) * ‖u‖ := by positivity
  have h1 : (∑ i : Fin k, |u.ofLp i|) ^ 2 =
      ∑ i : Fin k, ∑ j : Fin k, |u.ofLp i| * |u.ofLp j| := by
    rw [sq, Finset.sum_mul_sum]
  have h2 : 2 * ∑ i : Fin k, ∑ j : Fin k, |u.ofLp i| * |u.ofLp j| ≤
      ∑ i : Fin k, ∑ j : Fin k, ((u.ofLp i) ^ 2 + (u.ofLp j) ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    nlinarith [sq_nonneg (|u.ofLp i| - |u.ofLp j|), sq_abs (u.ofLp i), sq_abs (u.ofLp j)]
  have hnorm : ∑ i : Fin k, (u.ofLp i) ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm
  have h3 : ∑ i : Fin k, ∑ j : Fin k, ((u.ofLp i) ^ 2 + (u.ofLp j) ^ 2) =
      2 * ((k : ℝ) * ‖u‖ ^ 2) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hnorm, ← Finset.mul_sum, hnorm]; ring
  have hsq : (∑ i : Fin k, |u.ofLp i|) ^ 2 ≤ (Real.sqrt (k : ℝ) * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]; linarith
  simpa only [Real.sqrt_sq hsum_nn, Real.sqrt_sq hrhs_nn] using Real.sqrt_le_sqrt hsq

private lemma integrableOn_controlLinearDrift {n k : ℕ}
    {F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ∀ i, Continuous (F i)) {u : ℝ → EuclideanSpace ℝ (Fin k)} {a b : ℝ}
    (hu : IntegrableOn u (Set.Icc a b) volume)
    {m : ℝ → EuclideanSpace ℝ (Fin n)} (hm : ContinuousOn m (Set.Icc a b)) :
    IntegrableOn (fun s ↦ controlLinearDrift F (m s) (u s)) (Set.Icc a b) volume := by
  simp_rw [controlLinearDrift_apply]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hui := (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).comp_aestronglyMeasurable
    hu.aestronglyMeasurable
  have hfi : AEStronglyMeasurable (fun s ↦ F i (m s)) (volume.restrict (Set.Icc a b)) :=
    ((hF i).comp_continuousOn hm).aestronglyMeasurable measurableSet_Icc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hF i).comp_continuousOn hm)
  refine (hu.norm.const_mul (max B 0)).mono' (hui.smul hfi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul ((hB s hs).trans (le_max_left _ _)) (by simpa using PiLp.norm_apply_le (u s) i)
    (abs_nonneg _) (le_max_right _ _)

/-- Bridge between `IsDetTrajectory (controlLinearDrift F)` and
`VectorField.IsControlLinearTrajectory F` for continuous vector fields and integrable controls. -/
theorem isDetTrajectory_controlLinearDrift_iff {n k : ℕ}
    {F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ∀ i, Continuous (F i)) {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    (hu : IntegrableOn u (Set.Icc 0 tf) volume)
    {x₀ : EuclideanSpace ℝ (Fin n)} {m : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsDetTrajectory (controlLinearDrift F) u tf x₀ m ↔
      VectorField.IsControlLinearTrajectory F u tf x₀ m := by
  rw [isDetTrajectory_iff, VectorField.isControlLinearTrajectory_iff]
  exact ⟨fun ⟨hc, _, he⟩ ↦ ⟨hc, fun t ht ↦ by simpa [controlLinearDrift_apply] using he t ht⟩,
    fun ⟨hc, he⟩ ↦ ⟨hc, integrableOn_controlLinearDrift hF hu hc,
      fun t ht ↦ by simpa [controlLinearDrift_apply] using he t ht⟩⟩

/-- Spatial Fréchet derivative of `controlLinearDrift F` at `(x, u)`. -/
theorem fderiv_controlLinearDrift {n k : ℕ}
    {F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ∀ i, DifferentiableAt ℝ (F i) x)
    (u : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (fun y ↦ controlLinearDrift F y u) x = ∑ i : Fin k, u.ofLp i • fderiv ℝ (F i) x := by
  have hd : HasFDerivAt (fun y ↦ controlLinearDrift F y u)
      (∑ i : Fin k, u.ofLp i • fderiv ℝ (F i) x) x :=
    (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (hF i).hasFDerivAt.const_smul (u.ofLp i)).congr_of_eventuallyEq
        (.of_forall fun y ↦ by simp [controlLinearDrift_apply])
  exact hd.fderiv

/-- `Matrix.toEuclideanCLM` representation of `spatialJacobian (controlLinearDrift F) x u`. -/
theorem toEuclideanCLM_spatialJacobian_controlLinearDrift {n k : ℕ}
    {F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ∀ i, DifferentiableAt ℝ (F i) x)
    (u : EuclideanSpace ℝ (Fin k)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (spatialJacobian (controlLinearDrift F) x u) =
      ∑ i : Fin k, u.ofLp i • fderiv ℝ (F i) x := by
  rw [toEuclideanCLM_spatialJacobian, fderiv_controlLinearDrift hF]

/-- Matrix expansion of `spatialJacobian (controlLinearDrift F) x u` as the control-weighted sum
of individual vector-field Jacobians. -/
theorem spatialJacobian_controlLinearDrift {n k : ℕ}
    {F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ∀ i, DifferentiableAt ℝ (F i) x)
    (u : EuclideanSpace ℝ (Fin k)) :
    spatialJacobian (controlLinearDrift F) x u = ∑ i : Fin k, u.ofLp i •
      spatialJacobian (fun y (_ : EuclideanSpace ℝ (Fin 1)) ↦ F i y) x 0 := by
  apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) _ =
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) _
  rw [toEuclideanCLM_spatialJacobian_controlLinearDrift hF, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, toEuclideanCLM_spatialJacobian]

/-- $\ell^1$-control bound `‖spatialJacobian (controlLinearDrift F) x u‖ ≤ L * ∑ i, |u_i|`. -/
theorem norm_spatialJacobian_controlLinearDrift_le_sum {n k : ℕ}
    {F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {L : ℝ} (hF_diff : ∀ i, DifferentiableAt ℝ (F i) x)
    (hF_bound : ∀ i, ‖fderiv ℝ (F i) x‖ ≤ L) (u : EuclideanSpace ℝ (Fin k)) :
    ‖spatialJacobian (controlLinearDrift F) x u‖ ≤ L * ∑ i : Fin k, |u.ofLp i| := by
  rw [norm_spatialJacobian, fderiv_controlLinearDrift hF_diff, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm L]
  exact mul_le_mul_of_nonneg_left (hF_bound i) (abs_nonneg _)

/-- Sharp Euclidean norm bound
`‖spatialJacobian (controlLinearDrift F) x u‖ ≤ √k * L * ‖u‖` via Cauchy–Schwarz on `Fin k`. -/
theorem norm_spatialJacobian_controlLinearDrift_le {n k : ℕ}
    {F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {L : ℝ} (hL : 0 ≤ L)
    (hF_diff : ∀ i, DifferentiableAt ℝ (F i) x)
    (hF_bound : ∀ i, ‖fderiv ℝ (F i) x‖ ≤ L) (u : EuclideanSpace ℝ (Fin k)) :
    ‖spatialJacobian (controlLinearDrift F) x u‖ ≤ Real.sqrt (k : ℝ) * L * ‖u‖ :=
  (norm_spatialJacobian_controlLinearDrift_le_sum hF_diff hF_bound u).trans <|
    (mul_le_mul_of_nonneg_left (sum_abs_ofLp_le_sqrt_mul_norm u) hL).trans_eq (by ring)

/-- **Assumption 2 (`\label{assu:controlAffine}`, `\label{eq:Lie}`)**: unconstrained control
domain `U = Set.univ`, smooth control-linear drift `f = controlLinearDrift F` with uniform
spatial derivative bound `‖fderiv ℝ (F i) x‖ ≤ L` (`0 < L`), Lie-bracket-generating vector
fields `F`, and constant dispersion `g x u = G₀`. -/
def IsControlLinearBracketGenerating {n k d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L : ℝ) (G₀ : Matrix (Fin n) (Fin d) ℝ) : Prop :=
  U = Set.univ ∧ f = controlLinearDrift F ∧ 0 < L ∧
    (∀ i, ContDiff ℝ ∞ (F i)) ∧ (∀ i x, ‖fderiv ℝ (F i) x‖ ≤ L) ∧
    VectorField.IsLieBracketGenerating F ∧ ∀ x u, g x u = G₀

/-- Definitional unfolding of `IsControlLinearBracketGenerating`. -/
theorem isControlLinearBracketGenerating_def {n k d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L : ℝ) (G₀ : Matrix (Fin n) (Fin d) ℝ) :
    IsControlLinearBracketGenerating f g U F L G₀ =
      (U = Set.univ ∧ f = controlLinearDrift F ∧ 0 < L ∧ (∀ i, ContDiff ℝ ∞ (F i)) ∧
        (∀ i x, ‖fderiv ℝ (F i) x‖ ≤ L) ∧ VectorField.IsLieBracketGenerating F ∧
        ∀ x u, g x u = G₀) := by rfl

/-- Characterization of `IsControlLinearBracketGenerating`. -/
@[simp, grind =]
theorem isControlLinearBracketGenerating_iff {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} {G₀ : Matrix (Fin n) (Fin d) ℝ} :
    IsControlLinearBracketGenerating f g U F L G₀ ↔
      U = Set.univ ∧ f = controlLinearDrift F ∧ 0 < L ∧ (∀ i, ContDiff ℝ ∞ (F i)) ∧
        (∀ i x, ‖fderiv ℝ (F i) x‖ ≤ L) ∧ VectorField.IsLieBracketGenerating F ∧
        ∀ x u, g x u = G₀ := by rfl

/-- **Sharp implication from Assumption 2 to Assumption 1 (`Justification.tex:204`)**:
`IsControlLinearBracketGenerating` implies `IsUniformDerivativeBounded` with modulus
`φ r = √k * L * r` and constant dispersion `G = fun _ ↦ G₀`. -/
theorem IsControlLinearBracketGenerating.isUniformDerivativeBounded {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} {G₀ : Matrix (Fin n) (Fin d) ℝ}
    (h : IsControlLinearBracketGenerating f g U F L G₀) :
    IsUniformDerivativeBounded f g U (fun r ↦ Real.sqrt (k : ℝ) * L * r) (fun _ ↦ G₀) := by
  rcases isControlLinearBracketGenerating_iff.mp h with ⟨rfl, rfl, hL, hFs, hFb, _, hg⟩
  have hFd : ∀ i x, DifferentiableAt ℝ (F i) x := fun i x ↦
    ((hFs i).contDiffAt (x := x)).differentiableAt (by simp)
  rw [isUniformDerivativeBounded_iff]
  refine ⟨continuous_const.mul continuous_id, fun r hr ↦ by positivity, ?_, ?_,
    fun x u _ ↦ hg x u⟩
  · intro x u _
    exact ((HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (hFd i x).hasFDerivAt.const_smul (u.ofLp i)).congr_of_eventuallyEq
        (.of_forall fun y ↦ by simp [controlLinearDrift_apply])).differentiableAt
  · exact fun x u _ ↦ norm_spatialJacobian_controlLinearDrift_le hL.le (fun i ↦ hFd i x)
      (fun i ↦ hFb i x) u

/-- Single-input (`k = 1`) specialization where `φ r = L * r` holds literally. -/
theorem IsControlLinearBracketGenerating.isUniformDerivativeBounded_fin_one {n d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin n) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 1))}
    {F : Fin 1 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} {G₀ : Matrix (Fin n) (Fin d) ℝ}
    (h : IsControlLinearBracketGenerating f g U F L G₀) :
    IsUniformDerivativeBounded f g U (fun r ↦ L * r) (fun _ ↦ G₀) := by
  simpa using h.isUniformDerivativeBounded

/-- **Statement discrepancy witness (`Justification.tex:204`, `n = 1, k = 2, d = 1`)**:
for `F i x = (2 + sin x₀)`, `L = 1`, and `G₀ = 0`, all conditions of
`IsControlLinearBracketGenerating` hold, yet at `x = 0` and `u = (1, 1)` we have
`‖spatialJacobian (controlLinearDrift F) 0 u‖ = 2 > √2 = 1 * ‖u‖`, refuting
`IsUniformDerivativeBounded` with the unscaled modulus `φ r = 1 * r`. -/
theorem not_literal_controlLinear_modulus_without_sqrt_k :
    ∃ F : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      IsControlLinearBracketGenerating (controlLinearDrift F)
        (fun _ _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) Set.univ F 1 0 ∧
      ∀ G : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ,
        ¬ IsUniformDerivativeBounded (controlLinearDrift F)
          (fun _ _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) Set.univ (fun r ↦ 1 * r) G := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := (ContinuousLinearMap.proj (0 : Fin 1)).comp
    (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let emb0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  let F : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ x ↦ emb0 (2 + Real.sin (proj0 x))
  have hF_fd : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)), HasFDerivAt (F i)
      (Real.cos (proj0 x) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
    intro i x
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 + Real.sin r) (Real.cos (proj0 x)) (proj0 x) := by
      simpa using (Real.hasDerivAt_sin (proj0 x)).const_add 2
    refine (emb0.hasFDerivAt.comp x (h1.comp_hasFDerivAt x proj0.hasFDerivAt)).congr_fderiv ?_
    ext v j; fin_cases j; simp [proj0, emb0]
  refine ⟨F, ?_, ?_⟩
  · rw [isControlLinearBracketGenerating_iff]
    refine ⟨rfl, rfl, zero_lt_one,
      fun _ ↦ emb0.contDiff.comp (contDiff_const.add (Real.contDiff_sin.comp proj0.contDiff)),
      fun i x ↦ ?_,
      VectorField.isLieBracketGenerating_iff.mpr fun x ↦ eq_top_iff.mpr fun v _ ↦ ?_,
      fun _ _ ↦ rfl⟩
    · rw [(hF_fd i x).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg v) (Real.abs_cos_le_one _)
    · set c : ℝ := 2 + Real.sin (proj0 x)
      have hc : c ≠ 0 := by linarith [Real.neg_one_le_sin (proj0 x)]
      have hv : v = (v.ofLp 0 / c) • F 0 x := by
        ext j; fin_cases j
        change v.ofLp 0 = v.ofLp 0 / c * c
        exact (div_mul_cancel₀ _ hc).symm
      rw [hv]; exact Submodule.smul_mem _ _ (VectorField.apply_mem_lieAlgebraSpanAt F 0 x)
  · intro G h_unif
    rcases isUniformDerivativeBounded_iff.mp h_unif with ⟨_, _, _, hjac, _⟩
    let u : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by rw [PiLp.norm_single]; norm_num
    have hu_sq : ‖u‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u]; norm_num
    have hbound := hjac 0 u (Set.mem_univ u)
    rw [norm_spatialJacobian, fderiv_controlLinearDrift (fun i ↦ (hF_fd i 0).differentiableAt)]
      at hbound
    have happ : (∑ i : Fin 2, u.ofLp i • fderiv ℝ (F i) 0) e₀ = (2 : ℝ) • e₀ := by
      rw [Fin.sum_univ_two, (hF_fd 0 0).fderiv]
      ext j; fin_cases j; simp [u, proj0, e₀]; norm_num
    have hle :=
      (ContinuousLinearMap.le_opNorm (∑ i : Fin 2, u.ofLp i • fderiv ℝ (F i) 0) e₀).trans
        (mul_le_mul_of_nonneg_right hbound (norm_nonneg e₀))
    rw [happ, norm_smul, Real.norm_eq_abs, he₀] at hle
    have h2_le : (2 : ℝ) ≤ ‖u‖ := by linarith [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [norm_nonneg u]

/-! ### 2. Fundamental Matrix $\Phi_u(t, s)$ & Lyapunov Propagator Formula -/

/-- Fundamental matrix propagator $\Phi(t)$ on $[s, t_f]$ solving
$\Phi(t) = I + \int_s^t A(\tau)\,\Phi(\tau)\,d\tau$ (`Justification.tex:245–248`). -/
def IsLinearMatrixPropagator {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (s tf : ℝ) (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ContinuousOn Φ (Set.Icc s tf) ∧ IntegrableOn (fun τ ↦ A τ * Φ τ) (Set.Icc s tf) volume ∧
    ∀ t ∈ Set.Icc s tf, Φ t = 1 + ∫ τ in s..t, A τ * Φ τ

/-- Definitional unfolding of `IsLinearMatrixPropagator`. -/
theorem isLinearMatrixPropagator_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (s tf : ℝ) (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsLinearMatrixPropagator A s tf Φ =
      (ContinuousOn Φ (Set.Icc s tf) ∧ IntegrableOn (fun τ ↦ A τ * Φ τ) (Set.Icc s tf) volume ∧
        ∀ t ∈ Set.Icc s tf, Φ t = 1 + ∫ τ in s..t, A τ * Φ τ) := by rfl

/-- Characterization of `IsLinearMatrixPropagator`. -/
@[simp, grind =]
theorem isLinearMatrixPropagator_iff {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s tf : ℝ} {Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsLinearMatrixPropagator A s tf Φ ↔
      ContinuousOn Φ (Set.Icc s tf) ∧ IntegrableOn (fun τ ↦ A τ * Φ τ) (Set.Icc s tf) volume ∧
        ∀ t ∈ Set.Icc s tf, Φ t = 1 + ∫ τ in s..t, A τ * Φ τ := by rfl

/-- Initial condition `Φ s = 1` when `s ≤ tf`. -/
theorem IsLinearMatrixPropagator.init {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s tf : ℝ} {Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hΦ : IsLinearMatrixPropagator A s tf Φ) (hst : s ≤ tf) : Φ s = 1 := by
  simpa using hΦ.2.2 s ⟨le_rfl, hst⟩

private lemma norm_matrix_one_le {n : ℕ} : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]; exact ContinuousLinearMap.norm_id_le

private lemma weighted_gronwall_Icc_le {e k : ℝ → ℝ} {s tf B : ℝ} (hst : s ≤ tf)
    (he_cont : ContinuousOn e (Set.Icc s tf)) (hk_nn : ∀ τ ∈ Set.Icc s tf, 0 ≤ k τ)
    (hk_int : IntegrableOn k (Set.Icc s tf) volume)
    (hbound : ∀ t ∈ Set.Icc s tf, e t ≤ B + ∫ τ in s..t, k τ * e τ) :
    ∀ t ∈ Set.Icc s tf, e t ≤ B * Real.exp (∫ τ in s..t, k τ) := by
  have he' : ContinuousOn (fun r ↦ e (s + r)) (Set.Icc 0 (tf - s)) :=
    he_cont.comp (continuous_const.add continuous_id).continuousOn fun r hr ↦
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hk'_int : IntegrableOn (fun r ↦ k (s + r)) (Set.Icc 0 (tf - s)) volume := by
    have hc := ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hk_int).comp_add_left s
    rw [sub_self] at hc
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (sub_nonneg.mpr hst)).mp hc
  have hb' : ∀ r ∈ Set.Icc 0 (tf - s),
      e (s + r) ≤ B + ∫ u in (0 : ℝ)..r, k (s + u) * e (s + u) := fun r hr ↦ by
    rw [intervalIntegral.integral_comp_add_left (fun τ ↦ k τ * e τ) s, add_zero]
    exact hbound (s + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hgron := weighted_gronwall_le he'
    (fun r hr ↦ hk_nn (s + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩) hk'_int hb'
  intro t ht
  have h1 := hgron (t - s) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 s⟩
  rwa [intervalIntegral.integral_comp_add_left k s, add_zero, add_sub_cancel] at h1

/-- **Carathéodory uniqueness for `IsLinearMatrixPropagator`**: any two fundamental matrices on
`[s, tf]` (`s ≤ tf`) with `IntegrableOn A (Set.Icc s tf) volume` coincide on `Set.Icc s tf`. -/
theorem IsLinearMatrixPropagator.eqOn {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s tf : ℝ} (hst : s ≤ tf) (hA : IntegrableOn A (Set.Icc s tf) volume)
    {Φ₁ Φ₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsLinearMatrixPropagator A s tf Φ₁) (h₂ : IsLinearMatrixPropagator A s tf Φ₂) :
    Set.EqOn Φ₁ Φ₂ (Set.Icc s tf) := by
  let e (t : ℝ) : ℝ := ‖Φ₁ t - Φ₂ t‖
  have he_cont : ContinuousOn e (Set.Icc s tf) := (h₁.1.sub h₂.1).norm
  have hAn : IntegrableOn (fun τ ↦ ‖A τ‖) (Set.Icc s tf) volume := hA.norm
  have hbound : ∀ t ∈ Set.Icc s tf, e t ≤ 0 + ∫ τ in s..t, ‖A τ‖ * e τ := fun t ht ↦ by
    have hsub : Set.Icc s t ⊆ Set.Icc s tf := Set.Icc_subset_Icc_right ht.2
    have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (h₁.2.1.mono_set hsub)
    have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (h₂.2.1.mono_set hsub)
    have hrhs := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((hAn.mono_set hsub).mul_continuousOn (he_cont.mono hsub) isCompact_Icc)
    have hdiff : Φ₁ t - Φ₂ t = ∫ τ in s..t, A τ * (Φ₁ τ - Φ₂ τ) := by
      rw [h₁.2.2 t ht, h₂.2.2 t ht, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hi₁ hi₂]
      exact intervalIntegral.integral_congr fun τ _ ↦ (Matrix.mul_sub _ _ _).symm
    rw [zero_add]; dsimp [e]; rw [hdiff]
    exact intervalIntegral.norm_integral_le_of_norm_le ht.1
      (.of_forall fun τ _ ↦ Matrix.l2_opNorm_mul _ _) hrhs
  have hgron := weighted_gronwall_Icc_le hst he_cont (fun _ _ ↦ norm_nonneg _) hAn hbound
  exact fun t ht ↦ sub_eq_zero.mp <| norm_eq_zero.mp <|
    le_antisymm (by simpa only [zero_mul] using hgron t ht) (norm_nonneg _)

/-- **Grönwall exponential bound (`Justification.tex:252`)**:
`‖Φ t‖ ≤ Real.exp (∫ τ in s..t, ‖A τ‖)` for all `t ∈ Set.Icc s tf`. -/
theorem IsLinearMatrixPropagator.norm_le_exp {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s tf : ℝ} (hst : s ≤ tf) (hA : IntegrableOn A (Set.Icc s tf) volume)
    {Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hΦ : IsLinearMatrixPropagator A s tf Φ)
    {t : ℝ} (ht : t ∈ Set.Icc s tf) : ‖Φ t‖ ≤ Real.exp (∫ τ in s..t, ‖A τ‖) := by
  let e (r : ℝ) : ℝ := ‖Φ r‖
  have he_cont : ContinuousOn e (Set.Icc s tf) := hΦ.1.norm
  have hAn : IntegrableOn (fun τ ↦ ‖A τ‖) (Set.Icc s tf) volume := hA.norm
  have hbound : ∀ r ∈ Set.Icc s tf, e r ≤ 1 + ∫ τ in s..r, ‖A τ‖ * e τ := fun r hr ↦ by
    have hsub : Set.Icc s r ⊆ Set.Icc s tf := Set.Icc_subset_Icc_right hr.2
    have hrhs := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      ((hAn.mono_set hsub).mul_continuousOn (he_cont.mono hsub) isCompact_Icc)
    dsimp [e]; rw [hΦ.2.2 r hr]
    exact (norm_add_le _ _).trans <| add_le_add norm_matrix_one_le <|
      intervalIntegral.norm_integral_le_of_norm_le hr.1
        (.of_forall fun τ _ ↦ Matrix.l2_opNorm_mul _ _) hrhs
  simpa only [one_mul] using
    weighted_gronwall_Icc_le hst he_cont (fun _ _ ↦ norm_nonneg _) hAn hbound t ht

private noncomputable def shortMatrixPicardOp {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : IntegrableOn A (Set.Icc a b) volume) (Y_a : Matrix (Fin n) (Fin n) ℝ)
    (Y : C(Set.Icc a b, Matrix (Fin n) (Fin n) ℝ)) :
    C(Set.Icc a b, Matrix (Fin n) (Fin n) ℝ) where
  toFun t := Y_a + ∫ τ in a..t.1, A τ * IccExtend hab Y τ
  continuous_toFun := by
    have hI : IntegrableOn (fun τ ↦ A τ * IccExtend hab Y τ) (Set.uIcc a b) volume := by
      rw [Set.uIcc_of_le hab]
      exact hA.mul_continuousOn Y.continuous.Icc_extend'.continuousOn isCompact_Icc
    have hp := intervalIntegral.continuousOn_primitive_interval hI
    rw [Set.uIcc_of_le hab] at hp
    exact (continuousOn_const.add hp).comp_continuous continuous_subtype_val Subtype.prop

private theorem exists_short_matrixPropagator {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : IntegrableOn A (Set.Icc a b) volume)
    (hsmall : ∫ τ in a..b, ‖A τ‖ ≤ 1 / 2) (Y_a : Matrix (Fin n) (Fin n) ℝ) :
    ∃ G : ℝ → Matrix (Fin n) (Fin n) ℝ, ContinuousOn G (Set.Icc a b) ∧ G a = Y_a ∧
      ∀ t ∈ Set.Icc a b, G t = Y_a + ∫ τ in a..t, A τ * G τ := by
  have hc : ContractingWith (1 / 2 : ℝ≥0) (shortMatrixPicardOp hab hA Y_a) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun Y₁ Y₂ ↦ ?_⟩
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, ContinuousMap.dist_le (by positivity)]
    intro t
    have hint : ∀ Y : C(Set.Icc a b, Matrix (Fin n) (Fin n) ℝ),
        IntervalIntegrable (fun τ ↦ A τ * IccExtend hab Y τ) volume a t.1 := fun Y ↦
      (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
        ((hA.mul_continuousOn Y.continuous.Icc_extend'.continuousOn isCompact_Icc).mono_set
          (Set.Icc_subset_Icc_right t.2.2))
    have hAn_at : IntervalIntegrable (fun τ ↦ ‖A τ‖) volume a t.1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
        ((hA.mono_set (Set.Icc_subset_Icc_right t.2.2)).norm)
    have hAn_ab : IntervalIntegrable (fun τ ↦ ‖A τ‖) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hA.norm
    rw [dist_eq_norm]
    change ‖(Y_a + ∫ τ in a..t.1, A τ * IccExtend hab Y₁ τ) -
        (Y_a + ∫ τ in a..t.1, A τ * IccExtend hab Y₂ τ)‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hint Y₁) (hint Y₂)]
    calc ‖∫ τ in a..t.1, (A τ * IccExtend hab Y₁ τ - A τ * IccExtend hab Y₂ τ)‖
        ≤ ∫ τ in a..t.1, ‖A τ‖ * dist Y₁ Y₂ := by
          refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 ?_ (hAn_at.mul_const _)
          refine .of_forall fun τ hτ ↦ ?_
          have hτ' : τ ∈ Set.Icc a b := ⟨hτ.1.le, hτ.2.trans t.2.2⟩
          rw [← Matrix.mul_sub, IccExtend_of_mem hab _ hτ', IccExtend_of_mem hab _ hτ']
          refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist (f := Y₁) (g := Y₂) ⟨τ, hτ'⟩
      _ = (∫ τ in a..t.1, ‖A τ‖) * dist Y₁ Y₂ := intervalIntegral.integral_mul_const _ _
      _ ≤ (∫ τ in a..b, ‖A τ‖) * dist Y₁ Y₂ := mul_le_mul_of_nonneg_right
          (intervalIntegral.integral_mono_interval le_rfl t.2.1 t.2.2
            (.of_forall fun _ ↦ norm_nonneg _) hAn_ab) dist_nonneg
      _ ≤ 1 / 2 * dist Y₁ Y₂ := mul_le_mul_of_nonneg_right hsmall dist_nonneg
  let Y := ContractingWith.fixedPoint _ hc
  have hfix : shortMatrixPicardOp hab hA Y_a Y = Y := ContractingWith.fixedPoint_isFixedPt _
  have hsol : ∀ t ∈ Set.Icc a b, IccExtend hab Y t = Y_a + ∫ τ in a..t, A τ * IccExtend hab Y τ :=
    fun t ht ↦ by
      rw [IccExtend_of_mem hab _ ht]
      exact (congrArg (fun W : C(Set.Icc a b, Matrix (Fin n) (Fin n) ℝ) ↦ W ⟨t, ht⟩) hfix).symm
  exact ⟨IccExtend hab Y, Y.continuous.Icc_extend'.continuousOn,
    by simpa using hsol a ⟨le_rfl, hab⟩, hsol⟩

private theorem continuousOn_Icc_if_le_mat {E : Type*} [TopologicalSpace E] {s a b : ℝ}
    {g₁ g₂ : ℝ → E} (hg₁ : ContinuousOn g₁ (Set.Icc s a))
    (hg₂ : ContinuousOn g₂ (Set.Icc a b)) (heq : g₁ a = g₂ a) :
    ContinuousOn (fun t ↦ if t ≤ a then g₁ t else g₂ t) (Set.Icc s b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_if_le continuous_subtype_val continuous_const
    (hg₁.comp continuous_subtype_val.continuousOn fun x hx ↦ ⟨x.2.1, hx⟩)
    (hg₂.comp continuous_subtype_val.continuousOn fun x hx ↦ ⟨hx, x.2.2⟩)
    fun x hx ↦ by rw [hx, heq]

/-- **Global Carathéodory existence of `IsLinearMatrixPropagator`** for `s ≤ tf` and
`IntegrableOn A (Set.Icc s tf) volume`. -/
theorem exists_isLinearMatrixPropagator {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s tf : ℝ} (hst : s ≤ tf) (hA : IntegrableOn A (Set.Icc s tf) volume) :
    ∃ Φ : ℝ → Matrix (Fin n) (Fin n) ℝ, IsLinearMatrixPropagator A s tf Φ := by
  let IA (t : ℝ) : ℝ := ∫ τ in s..t, ‖A τ‖
  have hIA_cont : ContinuousOn IA (Set.Icc s tf) := by
    have hp := intervalIntegral.continuousOn_primitive_interval
      (by rw [Set.uIcc_of_le hst]; exact hA.norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Set.uIcc s tf) _)
    rwa [Set.uIcc_of_le hst] at hp
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hIA_cont) (1 / 2) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((tf - s) / δ)
  let N := N₀ + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos N₀)
  let grid (j : ℕ) : ℝ := s + (j : ℝ) / N * (tf - s)
  have hgrid_mem {j : ℕ} (hj : j ≤ N) : grid j ∈ Set.Icc s tf := by
    have hnn := mul_nonneg (div_nonneg (Nat.cast_nonneg j) hN_pos.le) (sub_nonneg.mpr hst)
    have hle := mul_le_of_le_one_left (sub_nonneg.mpr hst)
      ((div_le_one hN_pos).mpr (Nat.cast_le.mpr hj))
    exact ⟨by dsimp [grid]; linarith, by dsimp [grid]; linarith⟩
  have hgrid_mono {j : ℕ} : grid j ≤ grid (j + 1) := by
    dsimp [grid]
    have h1 : (j : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.le_succ j
    linarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hN_pos.le)
      (sub_nonneg.mpr hst)]
  have hsmall : ∀ j < N, ∫ τ in (grid j)..(grid (j + 1)), ‖A τ‖ ≤ 1 / 2 := fun j hj ↦ by
    have ha := hgrid_mem hj.le; have hb := hgrid_mem hj; have hab := hgrid_mono (j := j)
    have hdist : dist (grid (j + 1)) (grid j) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)]
      rw [show grid (j + 1) - grid j = (tf - s) / N by dsimp [grid]; push_cast; ring,
        div_lt_iff₀ hN_pos]
      have hN_gt : (tf - s) / δ < (N : ℝ) := hN₀.trans (Nat.cast_lt.mpr (Nat.lt_succ_self N₀))
      linarith [(div_lt_iff₀ hδ).mp hN_gt]
    have h0a := (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
      ((hA.mono_set (Set.Icc_subset_Icc_right ha.2)).norm)
    have hab_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((hA.mono_set (Set.Icc_subset_Icc ha.1 hb.2)).norm)
    have hlt := hmod (grid (j + 1)) hb (grid j) ha hdist
    have hIA_sub : IA (grid (j + 1)) - IA (grid j) = ∫ τ in (grid j)..(grid (j + 1)), ‖A τ‖ := by
      dsimp only [IA]; linarith [intervalIntegral.integral_add_adjacent_intervals h0a hab_i]
    rw [Real.dist_eq, hIA_sub] at hlt
    exact (le_abs_self _).trans hlt.le
  have hstep : ∀ j ≤ N, ∃ Φ, IsLinearMatrixPropagator A s (grid j) Φ := by
    intro j hj; induction j with
    | zero =>
      refine ⟨fun _ ↦ 1, continuousOn_const, ?_, fun t ht ↦ ?_⟩
      · rw [show grid 0 = s by simp [grid], Set.Icc_self]
        exact IntegrableOn.of_measure_zero (by simp)
      · rw [le_antisymm (ht.2.trans_eq (by simp [grid])) ht.1]; simp
    | succ j ih =>
      obtain ⟨Φ₁, hΦ₁⟩ := ih (Nat.le_of_succ_le hj)
      set a := grid j; set b := grid (j + 1)
      have ha := hgrid_mem (Nat.le_of_succ_le hj); have hb := hgrid_mem hj
      have hab : a ≤ b := hgrid_mono
      obtain ⟨G, hG_cont, hGa, hG_eq⟩ := exists_short_matrixPropagator hab
        (hA.mono_set (Set.Icc_subset_Icc ha.1 hb.2)) (hsmall j (Nat.lt_of_succ_le hj)) (Φ₁ a)
      let Φ (t : ℝ) := if t ≤ a then Φ₁ t else G t
      have hΦ_cont : ContinuousOn Φ (Set.Icc s b) :=
        continuousOn_Icc_if_le_mat hΦ₁.1 hG_cont hGa.symm
      have hΦ_int : IntegrableOn (fun τ ↦ A τ * Φ τ) (Set.Icc s b) volume :=
        (hA.mono_set (Set.Icc_subset_Icc_right hb.2)).mul_continuousOn hΦ_cont isCompact_Icc
      refine ⟨Φ, hΦ_cont, hΦ_int, fun t ht ↦ ?_⟩
      by_cases hta : t ≤ a
      · have hcongr : (∫ τ in s..t, A τ * Φ τ) = ∫ τ in s..t, A τ * Φ₁ τ :=
          intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [Set.uIcc_of_le ht.1] at hτ
            have hτa : τ ≤ a := hτ.2.trans hta
            simp only [Φ, hτa, ↓reduceIte]
        simp only [Φ, hta, ↓reduceIte, hcongr]; exact hΦ₁.2.2 t ⟨ht.1, hta⟩
      · have hat : a < t := lt_of_not_ge hta
        have hsa_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
          (hΦ_int.mono_set (Set.Icc_subset_Icc_right hab))
        have hat_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hat.le).mpr
          (hΦ_int.mono_set (Set.Icc_subset_Icc ha.1 ht.2))
        have hp1 : (∫ τ in s..a, A τ * Φ τ) = ∫ τ in s..a, A τ * Φ₁ τ :=
          intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [Set.uIcc_of_le ha.1] at hτ
            have hτa : τ ≤ a := hτ.2
            simp only [Φ, hτa, ↓reduceIte]
        have hp2 : (∫ τ in a..t, A τ * Φ τ) = ∫ τ in a..t, A τ * G τ := by
          rw [intervalIntegral.integral_of_le hat.le, intervalIntegral.integral_of_le hat.le]
          refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
          simp only [Φ, not_le.mpr hτ.1, ↓reduceIte]
        simp only [Φ, hta, ↓reduceIte]
        rw [← intervalIntegral.integral_add_adjacent_intervals hsa_i hat_i, hp1, hp2,
          ← add_assoc, ← hΦ₁.2.2 a ⟨ha.1, le_rfl⟩]
        exact hG_eq t ⟨hat.le, ht.2⟩
  obtain ⟨Φ, hΦ⟩ := hstep N le_rfl
  exact ⟨Φ, (show grid N = tf by dsimp [grid]; field_simp; ring) ▸ hΦ⟩

private def matrixTransposeCLM {n : ℕ} :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.mkContinuous ⟨⟨Matrix.transpose, Matrix.transpose_add⟩, Matrix.transpose_smul⟩ 1
    fun M ↦ by rw [one_mul]; exact (Matrix.l2_opNorm_conjTranspose M).le

private def matrixSandwichCLM {n : ℕ} (L R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.mkContinuous
    ⟨⟨fun X ↦ L * X * R, fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]⟩,
      fun c X ↦ by simp⟩
    (‖L‖ * ‖R‖) fun X ↦ ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg R))).trans_eq (by ring)

private lemma ae_hasDerivAt_integral_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {tf t : ℝ} (ht : t ∈ Set.Icc 0 tf) {Y₀ : E} {Y F : ℝ → E}
    (hF : IntervalIntegrable F volume 0 t)
    (hY : ∀ x ∈ Set.Icc 0 tf, Y x = Y₀ + ∫ τ in (0 : ℝ)..x, F τ) :
    ∀ᵐ r, r ∈ Set.uIoc 0 t → HasDerivAt Y (F r) r := by
  filter_upwards [hF.ae_hasDerivAt_integral, volume.ae_ne t] with r hr hrt hmem
  rw [Set.uIoc_of_le ht.1] at hmem
  have hr_lt : r < t := lt_of_le_of_ne hmem.2 hrt
  have hd1 := (hr (by rw [Set.uIcc_of_le ht.1]; exact ⟨hmem.1.le, hmem.2⟩) 0 left_mem_uIcc
    ).const_add Y₀
  exact hd1.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Set.Ioo 0 tf, Ioo_mem_nhds hmem.1 (hr_lt.trans_le ht.2),
      fun x hx ↦ hY x ⟨hx.1.le, hx.2.le⟩⟩)

private lemma exists_factored_propagator_and_lyapunov {n : ℕ}
    {A Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {tf : ℝ} (htf : 0 ≤ tf)
    (hA : IntegrableOn A (Set.Icc 0 tf) volume) (hQ : IntegrableOn Q (Set.Icc 0 tf) volume)
    (P₀ : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (Φ₀ Ψ₀ P_prop : ℝ → Matrix (Fin n) (Fin n) ℝ),
      IsLinearMatrixPropagator A 0 tf Φ₀ ∧ ContinuousOn Ψ₀ (Set.Icc 0 tf) ∧ Ψ₀ 0 = 1 ∧
      (∀ t ∈ Set.Icc 0 tf, Φ₀ t * Ψ₀ t = 1 ∧ Ψ₀ t * Φ₀ t = 1) ∧
      (∀ s ∈ Set.Icc 0 tf, IsLinearMatrixPropagator A s tf (fun t ↦ Φ₀ t * Ψ₀ s)) ∧
      (∀ t ∈ Set.Icc 0 tf, P_prop t = Φ₀ t * P₀ * (Φ₀ t)ᵀ +
        ∫ s in (0 : ℝ)..t, (Φ₀ t * Ψ₀ s) * Q s * (Φ₀ t * Ψ₀ s)ᵀ) ∧
      ContinuousOn P_prop (Set.Icc 0 tf) ∧
      IntegrableOn (fun τ ↦ A τ * P_prop τ + P_prop τ * (A τ)ᵀ + Q τ) (Set.Icc 0 tf) volume ∧
      ∀ t ∈ Set.Icc 0 tf, P_prop t = P₀ +
        ∫ τ in (0 : ℝ)..t, (A τ * P_prop τ + P_prop τ * (A τ)ᵀ + Q τ) := by
  obtain ⟨Φ₀, hΦ₀⟩ := exists_isLinearMatrixPropagator htf hA
  have hAT : IntegrableOn (fun τ ↦ (A τ)ᵀ) (Set.Icc 0 tf) volume :=
    matrixTransposeCLM.integrable_comp hA
  obtain ⟨X₀, hX₀⟩ := exists_isLinearMatrixPropagator htf hAT.neg
  let Ψ₀ (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := (X₀ t)ᵀ
  have hΨ₀_cont : ContinuousOn Ψ₀ (Set.Icc 0 tf) :=
    matrixTransposeCLM.continuous.comp_continuousOn hX₀.1
  have hΨ₀_int : IntegrableOn (fun τ ↦ -(Ψ₀ τ * A τ)) (Set.Icc 0 tf) volume :=
    (hA.continuousOn_mul hΨ₀_cont isCompact_Icc).neg
  have hΨ₀_eq : ∀ t ∈ Set.Icc 0 tf, Ψ₀ t = 1 + ∫ τ in (0 : ℝ)..t, -(Ψ₀ τ * A τ) := fun t ht ↦ by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hX₀.2.1.mono_set (Set.Icc_subset_Icc_right ht.2))
    change matrixTransposeCLM (X₀ t) = _
    rw [hX₀.2.2 t ht, map_add, ← matrixTransposeCLM.intervalIntegral_comp_comm hi]
    congr 1; · exact Matrix.transpose_one
    · exact intervalIntegral.integral_congr fun τ _ ↦ by
        change (-(A τ)ᵀ * X₀ τ)ᵀ = -((X₀ τ)ᵀ * A τ)
        rw [Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul,
          Matrix.transpose_transpose]
  have hΨ0 : Ψ₀ 0 = 1 := by simpa using hΨ₀_eq 0 ⟨le_rfl, htf⟩
  have hinv : ∀ t ∈ Set.Icc 0 tf, Φ₀ t * Ψ₀ t = 1 ∧ Ψ₀ t * Φ₀ t = 1 := fun t ht ↦ by
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 tf := Set.Icc_subset_Icc_right ht.2
    have hiΦ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hΦ₀.2.1.mono_set hsub)
    have hiΨ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hΨ₀_int.mono_set hsub)
    have hΦ_ac : AbsolutelyContinuousOnInterval Φ₀ 0 t :=
      (((contDiff_const (c := (1 : Matrix (Fin n) (Fin n) ℝ))).contDiffOn
        ).absolutelyContinuousOnInterval.add
          (hiΦ.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr
        fun r hr ↦ by rw [Set.uIcc_of_le ht.1] at hr; exact (hΦ₀.2.2 r (hsub hr)).symm
    have hΨ_ac : AbsolutelyContinuousOnInterval Ψ₀ 0 t :=
      (((contDiff_const (c := (1 : Matrix (Fin n) (Fin n) ℝ))).contDiffOn
        ).absolutelyContinuousOnInterval.add
          (hiΨ.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr
        fun r hr ↦ by rw [Set.uIcc_of_le ht.1] at hr; exact (hΨ₀_eq r (hsub hr)).symm
    have hdΦ := ae_hasDerivAt_integral_on_Icc ht hiΦ hΦ₀.2.2
    have hdΨ := ae_hasDerivAt_integral_on_Icc ht hiΨ hΨ₀_eq
    have hibp := hΨ_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hΦ_ac hdΨ hdΦ
    rw [hΦ₀.init htf, hΨ0, one_mul] at hibp
    have hi1 :=
      (hΨ_ac.intervalIntegrable_of_ae_hasDerivAt hdΨ).mul_continuousOn hΦ_ac.continuousOn
    have hi2 :=
      (hΦ_ac.intervalIntegrable_of_ae_hasDerivAt hdΦ).continuousOn_mul hΨ_ac.continuousOn
    have hcancel : (∫ r in (0 : ℝ)..t, Ψ₀ r * (A r * Φ₀ r)) +
        ∫ r in (0 : ℝ)..t, -(Ψ₀ r * A r) * Φ₀ r = 0 := by
      rw [← intervalIntegral.integral_add hi2 hi1]
      exact intervalIntegral.integral_zero_ae (.of_forall fun r _ ↦ by
        rw [Matrix.neg_mul, Matrix.mul_assoc, add_neg_cancel])
    have hΨΦ : Ψ₀ t * Φ₀ t = 1 :=
      sub_eq_zero.mp ((by rw [hibp]; abel : Ψ₀ t * Φ₀ t - 1 = _).trans hcancel)
    exact ⟨mul_eq_one_comm.mp hΨΦ, hΨΦ⟩
  have hprop_s : ∀ s ∈ Set.Icc 0 tf, IsLinearMatrixPropagator A s tf (fun t ↦ Φ₀ t * Ψ₀ s) :=
    fun s hs ↦ by
      have hsub_s : Set.Icc s tf ⊆ Set.Icc 0 tf := Set.Icc_subset_Icc_left hs.1
      have hint_s : IntegrableOn (fun τ ↦ (A τ * Φ₀ τ) * Ψ₀ s) (Set.Icc s tf) volume :=
        (hΦ₀.2.1.mono_set hsub_s).mul_const (Ψ₀ s)
      refine ⟨(hΦ₀.1.mono hsub_s).mul continuousOn_const,
        hint_s.congr_fun (fun τ _ ↦ Matrix.mul_assoc _ _ _) measurableSet_Icc,
        fun t ht ↦ ?_⟩
      have h0s := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (hΦ₀.2.1.mono_set (Set.Icc_subset_Icc_right hs.2))
      have hst_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hΦ₀.2.1.mono_set (Set.Icc_subset_Icc hs.1 ht.2))
      have hdiff : Φ₀ t - Φ₀ s = ∫ τ in s..t, A τ * Φ₀ τ := by
        rw [hΦ₀.2.2 t (hsub_s ht), hΦ₀.2.2 s hs, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_add_adjacent_intervals h0s hst_i, add_sub_cancel_left]
      have hmul : (Φ₀ t - Φ₀ s) * Ψ₀ s =
          matrixSandwichCLM 1 (Ψ₀ s) (∫ τ in s..t, A τ * Φ₀ τ) := by
        change (Φ₀ t - Φ₀ s) * Ψ₀ s = 1 * (∫ τ in s..t, A τ * Φ₀ τ) * Ψ₀ s
        rw [one_mul, hdiff]
      rw [Matrix.sub_mul, (hinv s hs).1,
        ← (matrixSandwichCLM 1 (Ψ₀ s)).intervalIntegral_comp_comm hst_i] at hmul
      refine sub_eq_iff_eq_add'.mp (hmul.trans (intervalIntegral.integral_congr fun τ _ ↦ ?_))
      change 1 * (A τ * Φ₀ τ) * Ψ₀ s = A τ * (Φ₀ τ * Ψ₀ s)
      rw [one_mul, Matrix.mul_assoc]
  let ΨQΨ (s : ℝ) : Matrix (Fin n) (Fin n) ℝ := Ψ₀ s * Q s * (Ψ₀ s)ᵀ
  have hΨQΨ_int : IntegrableOn ΨQΨ (Set.Icc 0 tf) volume :=
    (hQ.continuousOn_mul hΨ₀_cont isCompact_Icc).mul_continuousOn
      (matrixTransposeCLM.continuous.comp_continuousOn hΨ₀_cont) isCompact_Icc
  let M (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := P₀ + ∫ s in (0 : ℝ)..t, ΨQΨ s
  have hM_cont : ContinuousOn M (Set.Icc 0 tf) := by
    have hp := intervalIntegral.continuousOn_primitive_interval
      (by rwa [Set.uIcc_of_le htf] : IntegrableOn ΨQΨ (Set.uIcc 0 tf) volume)
    rw [Set.uIcc_of_le htf] at hp; exact continuousOn_const.add hp
  let P_prop (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    Φ₀ t * P₀ * (Φ₀ t)ᵀ + ∫ s in (0 : ℝ)..t, (Φ₀ t * Ψ₀ s) * Q s * (Φ₀ t * Ψ₀ s)ᵀ
  have hP_eq_M : ∀ t ∈ Set.Icc 0 tf, P_prop t = Φ₀ t * M t * (Φ₀ t)ᵀ := fun t ht ↦ by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hΨQΨ_int.mono_set (Set.Icc_subset_Icc_right ht.2))
    dsimp only [P_prop, M]
    rw [Matrix.mul_add, Matrix.add_mul]
    congr 1
    change _ = matrixSandwichCLM (Φ₀ t) (Φ₀ t)ᵀ (∫ s in (0 : ℝ)..t, ΨQΨ s)
    rw [← (matrixSandwichCLM (Φ₀ t) (Φ₀ t)ᵀ).intervalIntegral_comp_comm hi]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change (Φ₀ t * Ψ₀ s) * Q s * (Φ₀ t * Ψ₀ s)ᵀ = Φ₀ t * (Ψ₀ s * Q s * (Ψ₀ s)ᵀ) * (Φ₀ t)ᵀ
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hP_cont : ContinuousOn P_prop (Set.Icc 0 tf) :=
    ((hΦ₀.1.mul hM_cont).mul (matrixTransposeCLM.continuous.comp_continuousOn hΦ₀.1)).congr
      fun t ht ↦ hP_eq_M t ht
  have hP_drift_int : IntegrableOn (fun τ ↦ A τ * P_prop τ + P_prop τ * (A τ)ᵀ + Q τ)
      (Set.Icc 0 tf) volume :=
    ((hA.mul_continuousOn hP_cont isCompact_Icc).add
      (hAT.continuousOn_mul hP_cont isCompact_Icc)).add hQ
  refine ⟨Φ₀, Ψ₀, P_prop, hΦ₀, hΨ₀_cont, hΨ0, hinv, hprop_s, fun _ _ ↦ rfl, hP_cont, hP_drift_int,
    fun t ht ↦ ?_⟩
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 tf := Set.Icc_subset_Icc_right ht.2
  have hiΦ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hΦ₀.2.1.mono_set hsub)
  have hiM := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hΨQΨ_int.mono_set hsub)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ₀ 0 t :=
    (((contDiff_const (c := (1 : Matrix (Fin n) (Fin n) ℝ))).contDiffOn
      ).absolutelyContinuousOnInterval.add
        (hiΦ.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr
      fun r hr ↦ by rw [Set.uIcc_of_le ht.1] at hr; exact (hΦ₀.2.2 r (hsub hr)).symm
  have hM_ac : AbsolutelyContinuousOnInterval M 0 t :=
    ((contDiff_const (c := P₀)).contDiffOn.absolutelyContinuousOnInterval).add
      (hiM.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  have hΦT_ac := matrixTransposeCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hΦ_ac
  have hmul : ContDiff ℝ 1
      (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 * p.2) := contDiff_mul
  have hN_ac : AbsolutelyContinuousOnInterval (fun r ↦ Φ₀ r * M r * (Φ₀ r)ᵀ) 0 t :=
    (((hΦ_ac.prodMk hM_ac).comp_of_contDiffAt (fun _ _ ↦ hmul.contDiffAt)).prodMk hΦT_ac
      ).comp_of_contDiffAt (fun _ _ ↦ hmul.contDiffAt)
  have hd_N : ∀ᵐ r, r ∈ Set.uIoc 0 t → HasDerivAt (fun x ↦ Φ₀ x * M x * (Φ₀ x)ᵀ)
      (A r * P_prop r + P_prop r * (A r)ᵀ + Q r) r := by
    filter_upwards [ae_hasDerivAt_integral_on_Icc ht hiΦ hΦ₀.2.2,
      hiM.ae_hasDerivAt_integral, volume.ae_ne t] with r hdΦ hrM hrt hmem
    have hdΦ_r : HasDerivAt Φ₀ (A r * Φ₀ r) r := hdΦ hmem
    rw [Set.uIoc_of_le ht.1] at hmem
    have hr_Icc : r ∈ Set.Icc 0 tf := ⟨hmem.1.le, (lt_of_le_of_ne hmem.2 hrt).le.trans ht.2⟩
    have hdM : HasDerivAt M (ΨQΨ r) r :=
      (hrM (by rw [Set.uIcc_of_le ht.1]; exact ⟨hmem.1.le, hmem.2⟩) 0 left_mem_uIcc).const_add P₀
    have hdΦT : HasDerivAt (fun x ↦ (Φ₀ x)ᵀ) ((Φ₀ r)ᵀ * (A r)ᵀ) r :=
      (matrixTransposeCLM.hasFDerivAt.comp_hasDerivAt r hdΦ_r).congr_deriv
        (Matrix.transpose_mul (A r) (Φ₀ r))
    refine ((hdΦ_r.mul hdM).mul hdΦT).congr_deriv ?_
    rw [hP_eq_M r hr_Icc]; dsimp only [ΨQΨ]
    calc (A r * Φ₀ r * M r + Φ₀ r * (Ψ₀ r * Q r * (Ψ₀ r)ᵀ)) * (Φ₀ r)ᵀ +
            Φ₀ r * M r * ((Φ₀ r)ᵀ * (A r)ᵀ)
        = A r * (Φ₀ r * M r * (Φ₀ r)ᵀ) + (Φ₀ r * M r * (Φ₀ r)ᵀ) * (A r)ᵀ +
            (Φ₀ r * Ψ₀ r) * Q r * (Φ₀ r * Ψ₀ r)ᵀ := by
          simp only [Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]; abel
      _ = A r * (Φ₀ r * M r * (Φ₀ r)ᵀ) + (Φ₀ r * M r * (Φ₀ r)ᵀ) * (A r)ᵀ + Q r := by
          rw [(hinv r hr_Icc).1, Matrix.transpose_one, one_mul, mul_one]
  have hftc := hN_ac.integral_eq_sub_of_ae_hasDerivAt hd_N
  have h0 : Φ₀ 0 * M 0 * (Φ₀ 0)ᵀ = P₀ := by simp [M, hΦ₀.init htf]
  rw [hP_eq_M t ht, hftc, h0]; abel

/-- **Global Carathéodory existence of `Plin`** solving `IsStatLinTrajectory` whenever `m` solves
`IsDetTrajectory f u tf m₀ m` (`0 ≤ tf`) with integrable Jacobian and dispersion Gramian. -/
theorem exists_cov_isStatLinTrajectory {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ} (htf : 0 ≤ tf)
    {m₀ : EuclideanSpace ℝ (Fin n)} (P₀ : Matrix (Fin n) (Fin n) ℝ)
    {m : ℝ → EuclideanSpace ℝ (Fin n)} (hm : IsDetTrajectory f u tf m₀ m)
    (hJ : IntegrableOn (fun s ↦ spatialJacobian f (m s) (u s)) (Set.Icc 0 tf) volume)
    (hG : IntegrableOn (fun s ↦ g (m s) (u s) * (g (m s) (u s))ᵀ) (Set.Icc 0 tf) volume) :
    ∃ Plin : ℝ → Matrix (Fin n) (Fin n) ℝ, IsStatLinTrajectory f g u tf m₀ P₀ m Plin := by
  obtain ⟨_, _, P_prop, _, _, _, _, _, _, hP_cont, hP_int, hP_eq⟩ :=
    exists_factored_propagator_and_lyapunov htf hJ hG P₀
  exact ⟨P_prop, isStatLinTrajectory_iff.mpr ⟨hm, hP_cont,
    by simpa only [statLinCovDrift_apply] using hP_int,
    fun t ht ↦ by simpa only [statLinCovDrift_apply] using hP_eq t ht⟩⟩

/-- **Lyapunov variation-of-parameters formula (`Justification.tex:241`)**:
for any statistical linearization `(m, Plin)` on `[0, tf]` (`0 ≤ tf`) with integrable Jacobian
and dispersion Gramian, and any fundamental matrix family `Φ(t, s)` solving
`IsLinearMatrixPropagator (fun τ ↦ spatialJacobian f (m τ) (u τ)) s tf (fun t ↦ Φ t s)`,
$$P(t) = \Phi(t, 0)\,P_0\,\Phi(t, 0)^\top
  + \int_0^t \Phi(t, s)\,g(m(s), u(s))\,g(m(s), u(s))^\top\,\Phi(t, s)^\top\,ds.$$ -/
theorem IsStatLinTrajectory.cov_eq_propagator {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ} (htf : 0 ≤ tf)
    {m₀ : EuclideanSpace ℝ (Fin n)} {P₀ : Matrix (Fin n) (Fin n) ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin n)} {Plin : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hmP : IsStatLinTrajectory f g u tf m₀ P₀ m Plin)
    (hJ : IntegrableOn (fun s ↦ spatialJacobian f (m s) (u s)) (Set.Icc 0 tf) volume)
    (hG : IntegrableOn (fun s ↦ g (m s) (u s) * (g (m s) (u s))ᵀ) (Set.Icc 0 tf) volume)
    {Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hΦ : ∀ s ∈ Set.Icc 0 tf,
      IsLinearMatrixPropagator (fun τ ↦ spatialJacobian f (m τ) (u τ)) s tf (fun t ↦ Φ t s))
    {t : ℝ} (ht : t ∈ Set.Icc 0 tf) :
    Plin t = Φ t 0 * P₀ * (Φ t 0)ᵀ +
      ∫ s in (0 : ℝ)..t, Φ t s * (g (m s) (u s) * (g (m s) (u s))ᵀ) * (Φ t s)ᵀ := by
  let A (s : ℝ) := spatialJacobian f (m s) (u s)
  let Q (s : ℝ) := g (m s) (u s) * (g (m s) (u s))ᵀ
  obtain ⟨Φ₀, Ψ₀, P_prop, _, _, hΨ0, _, hprop_s, hP_def, hP_cont, hP_int, hP_eq⟩ :=
    exists_factored_propagator_and_lyapunov htf hJ hG P₀
  have hΦ_eq : ∀ s ∈ Set.Icc 0 tf, ∀ r ∈ Set.Icc s tf, Φ r s = Φ₀ r * Ψ₀ s := fun s hs r hr ↦
    (hΦ s hs).eqOn hs.2 (hJ.mono_set (Set.Icc_subset_Icc_left hs.1)) (hprop_s s hs) hr
  have hPlin_eq : Plin t = P_prop t := by
    let e (r : ℝ) : ℝ := ‖Plin r - P_prop r‖
    have he_cont : ContinuousOn e (Set.Icc 0 tf) := (hmP.continuousOn_cov.sub hP_cont).norm
    have hk_int : IntegrableOn (fun s ↦ 2 * ‖A s‖) (Set.Icc 0 tf) volume := hJ.norm.const_mul 2
    have hbound : ∀ r ∈ Set.Icc 0 tf, e r ≤ 0 + ∫ s in (0 : ℝ)..r, (2 * ‖A s‖) * e s :=
      fun r hr ↦ by
        have hsub : Set.Icc 0 r ⊆ Set.Icc 0 tf := Set.Icc_subset_Icc_right hr.2
        have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((isStatLinTrajectory_iff.mp hmP).2.2.1.mono_set hsub)
        have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hP_int.mono_set hsub)
        have hrhs := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((hk_int.mono_set hsub).mul_continuousOn (he_cont.mono hsub) isCompact_Icc)
        have hdiff : Plin r - P_prop r =
            ∫ s in (0 : ℝ)..r, (A s * (Plin s - P_prop s) + (Plin s - P_prop s) * (A s)ᵀ) := by
          rw [hmP.cov_eq hr, hP_eq r hr, add_sub_add_left_eq_sub,
            ← intervalIntegral.integral_sub hi1 hi2]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [statLinCovDrift_apply]; dsimp only [A, Q]
          simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
        rw [zero_add]; dsimp [e]; rw [hdiff]
        refine intervalIntegral.norm_integral_le_of_norm_le hr.1 (.of_forall fun s _ ↦ ?_) hrhs
        have hAT : ‖(A s)ᵀ‖ = ‖A s‖ := Matrix.l2_opNorm_conjTranspose (A s)
        exact (norm_add_le _ _).trans <|
          (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)).trans_eq
            (by rw [hAT]; ring)
    have hgron := weighted_gronwall_le he_cont
      (fun _ _ ↦ mul_nonneg (by norm_num) (norm_nonneg _)) hk_int hbound t ht
    exact sub_eq_zero.mp <| norm_eq_zero.mp <|
      le_antisymm (by simpa only [zero_mul] using hgron) (norm_nonneg _)
  rw [hPlin_eq, hP_def t ht, hΦ_eq 0 ⟨le_rfl, htf⟩ t ht, hΨ0, mul_one]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  rw [hΦ_eq s ⟨hs.1, hs.2.trans ht.2⟩ t ⟨hs.2, ht.2⟩]

private def matrixQuadFormCLM {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  let hv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  LinearMap.mkContinuous
    ⟨⟨fun M ↦ star x ⬝ᵥ (M *ᵥ x), fun M N ↦ by simp [Matrix.add_mulVec, dotProduct_add]⟩,
      fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]⟩
    (‖hv‖ * ‖hv‖) fun M ↦ by
      change |star x ⬝ᵥ (M *ᵥ x)| ≤ ‖hv‖ * ‖hv‖ * ‖M‖
      have hin : star x ⬝ᵥ (M *ᵥ x) =
          @inner ℝ (EuclideanSpace ℝ (Fin n)) _ hv
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M hv) := by
        rw [Matrix.inner_toEuclideanCLM]; simp [hv]
      rw [hin]
      exact ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (M.l2_opNorm_mulVec hv) (norm_nonneg hv))).trans_eq (by ring)

/-- Positive-semidefinite preservation for `Plin` along `IsStatLinTrajectory` when
`P₀.PosSemidef`. -/
theorem IsStatLinTrajectory.posSemidef_cov {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ} (htf : 0 ≤ tf)
    {m₀ : EuclideanSpace ℝ (Fin n)} {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosSemidef)
    {m : ℝ → EuclideanSpace ℝ (Fin n)} {Plin : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hmP : IsStatLinTrajectory f g u tf m₀ P₀ m Plin)
    (hJ : IntegrableOn (fun s ↦ spatialJacobian f (m s) (u s)) (Set.Icc 0 tf) volume)
    (hG : IntegrableOn (fun s ↦ g (m s) (u s) * (g (m s) (u s))ᵀ) (Set.Icc 0 tf) volume)
    {t : ℝ} (ht : t ∈ Set.Icc 0 tf) : (Plin t).PosSemidef := by
  obtain ⟨Φ₀, Ψ₀, _, _, hΨ₀_cont, _, _, hprop_s, _, _, _, _⟩ :=
    exists_factored_propagator_and_lyapunov htf hJ hG P₀
  rw [hmP.cov_eq_propagator htf hJ hG hprop_s ht]
  refine (hP₀.mul_mul_conjTranspose_same (Φ₀ t * Ψ₀ 0)).add ?_
  let S (s : ℝ) := (Φ₀ t * Ψ₀ s) * (g (m s) (u s) * (g (m s) (u s))ᵀ) * (Φ₀ t * Ψ₀ s)ᵀ
  have hS_psd : ∀ s, (S s).PosSemidef := fun s ↦
    (Matrix.posSemidef_self_mul_conjTranspose (g (m s) (u s))).mul_mul_conjTranspose_same
      (Φ₀ t * Ψ₀ s)
  have hΦΨ_cont : ContinuousOn (fun s ↦ Φ₀ t * Ψ₀ s) (Set.Icc 0 tf) :=
    continuousOn_const.mul hΨ₀_cont
  have hS_int : IntervalIntegrable S volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (((hG.continuousOn_mul hΦΨ_cont isCompact_Icc).mul_continuousOn
        (matrixTransposeCLM.continuous.comp_continuousOn hΦΨ_cont) isCompact_Icc).mono_set
        (Set.Icc_subset_Icc_right ht.2))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · change (∫ s in (0 : ℝ)..t, S s)ᴴ = ∫ s in (0 : ℝ)..t, S s
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    change matrixTransposeCLM (∫ s in (0 : ℝ)..t, S s) = ∫ s in (0 : ℝ)..t, S s
    rw [← matrixTransposeCLM.intervalIntegral_comp_comm hS_int]
    exact intervalIntegral.integral_congr fun s _ ↦ (hS_psd s).isHermitian.eq
  · change 0 ≤ matrixQuadFormCLM x (∫ s in (0 : ℝ)..t, S s)
    rw [← (matrixQuadFormCLM x).intervalIntegral_comp_comm hS_int]
    exact intervalIntegral.integral_nonneg ht.1 fun s _ ↦ (hS_psd s).dotProduct_mulVec_nonneg x

/-- Symmetry of `Plin t` when `P₀.PosSemidef`. -/
theorem IsStatLinTrajectory.isSymm_cov {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ} (htf : 0 ≤ tf)
    {m₀ : EuclideanSpace ℝ (Fin n)} {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosSemidef)
    {m : ℝ → EuclideanSpace ℝ (Fin n)} {Plin : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hmP : IsStatLinTrajectory f g u tf m₀ P₀ m Plin)
    (hJ : IntegrableOn (fun s ↦ spatialJacobian f (m s) (u s)) (Set.Icc 0 tf) volume)
    (hG : IntegrableOn (fun s ↦ g (m s) (u s) * (g (m s) (u s))ᵀ) (Set.Icc 0 tf) volume)
    {t : ℝ} (ht : t ∈ Set.Icc 0 tf) : (Plin t).IsSymm :=
  (hmP.posSemidef_cov htf hP₀ hJ hG ht).isHermitian

/-! ### 3. Time-Rescaled Steering, Proposition 4, Remark 3, and Heisenberg Witness -/

/-- Time-rescaled open-loop control
$u_\eta(t) = \frac{1}{\eta}\,\bar{u}(t / \eta)\,\mathbf{1}_{[0, \eta]}(t)$
(`Justification.tex:226`). -/
def timeRescaledControl {k : ℕ} (ubar : ℝ → EuclideanSpace ℝ (Fin k)) (η t : ℝ) :
    EuclideanSpace ℝ (Fin k) :=
  if t ∈ Set.Icc 0 η then (1 / η) • ubar (t / η) else 0

/-- Definitional unfolding of `timeRescaledControl`. -/
theorem timeRescaledControl_def {k : ℕ} (ubar : ℝ → EuclideanSpace ℝ (Fin k)) (η t : ℝ) :
    timeRescaledControl ubar η t = if t ∈ Set.Icc 0 η then (1 / η) • ubar (t / η) else 0 := by rfl

/-- Pointwise characterization of `timeRescaledControl`. -/
@[simp, grind =]
theorem timeRescaledControl_apply {k : ℕ} (ubar : ℝ → EuclideanSpace ℝ (Fin k)) (η t : ℝ) :
    timeRescaledControl ubar η t = if t ∈ Set.Icc 0 η then (1 / η) • ubar (t / η) else 0 := by rfl

/-- `L²([0, tf], ℝ^k)` admissibility of `timeRescaledControl ubar η` when `0 < η ≤ tf` and
`ubar` is strongly measurable and bounded on `[0, 1]`. -/
theorem isAdmissibleControl_timeRescaledControl {k : ℕ}
    {ubar : ℝ → EuclideanSpace ℝ (Fin k)} (hu_meas : StronglyMeasurable ubar)
    {C : ℝ} (hC : 0 ≤ C) (hu_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖ubar s‖ ≤ C)
    {η tf : ℝ} (hη : 0 < η) (hη_tf : η ≤ tf) :
    IsAdmissibleControl Set.univ tf (timeRescaledControl ubar η) := by
  have hm : StronglyMeasurable (timeRescaledControl ubar η) := by
    rw [show timeRescaledControl ubar η =
        (Set.Icc 0 η).indicator (fun t ↦ (1 / η) • ubar (t / η)) from
      funext fun t ↦ (timeRescaledControl_apply ubar η t).trans
        (Set.indicator_apply (Set.Icc 0 η) (fun r ↦ (1 / η) • ubar (r / η)) t).symm]
    exact ((hu_meas.comp_measurable (measurable_id.div_const η)).const_smul (1 / η)).indicator
      measurableSet_Icc
  rw [isAdmissibleControl_iff]
  refine ⟨hη.le.trans hη_tf,
    MemLp.of_bound hm.aestronglyMeasurable (C / η) (.of_forall fun t ↦ ?_),
    .of_forall fun _ ↦ Set.mem_univ _⟩
  rw [timeRescaledControl_apply]; split_ifs with ht
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hη), one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hu_norm _ ⟨div_nonneg ht.1 hη.le, (div_le_one hη).mpr ht.2⟩)
      hη.le
  · rw [norm_zero]; exact div_nonneg hC hη.le

/-- `L¹` norm preservation (`Justification.tex:230`):
`∫ t in 0..tf, ‖timeRescaledControl ubar η t‖ = ∫ s in 0..1, ‖ubar s‖` for `0 < η ≤ tf`. -/
theorem integral_norm_timeRescaledControl {k : ℕ} {ubar : ℝ → EuclideanSpace ℝ (Fin k)}
    (hubar : IntegrableOn ubar (Set.Icc 0 1) volume) {η tf : ℝ} (hη : 0 < η) (hη_tf : η ≤ tf) :
    ∫ t in (0 : ℝ)..tf, ‖timeRescaledControl ubar η t‖ = ∫ s in (0 : ℝ)..1, ‖ubar s‖ := by
  have hi_bar := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hubar.norm
  have hi_comp : IntervalIntegrable (fun t ↦ η⁻¹ * ‖ubar (t / η)‖) volume 0 η := by
    have hc := hi_bar.comp_mul_right (c := η⁻¹)
    simp only [div_inv_eq_mul, zero_mul, one_mul, ← div_eq_mul_inv] at hc
    exact hc.const_mul η⁻¹
  have h1 : IntervalIntegrable (fun t ↦ ‖timeRescaledControl ubar η t‖) volume 0 η :=
    hi_comp.congr fun t ht ↦ by
      rw [Set.uIoc_of_le hη.le] at ht
      rw [timeRescaledControl_apply, ite_eq_left ⟨ht.1.le, ht.2⟩, one_div, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη)]
  have h2 : IntervalIntegrable (fun t ↦ ‖timeRescaledControl ubar η t‖) volume η tf :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht ↦ by
      rw [Set.uIoc_of_le hη_tf] at ht
      rw [timeRescaledControl_apply, ite_eq_right (fun hm ↦ not_lt_of_ge hm.2 ht.1), norm_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hp2 : ∫ t in η..tf, ‖timeRescaledControl ubar η t‖ = 0 :=
    intervalIntegral.integral_zero_ae (.of_forall fun t ht ↦ by
      rw [Set.uIoc_of_le hη_tf] at ht
      rw [timeRescaledControl_apply, ite_eq_right (fun hm ↦ not_lt_of_ge hm.2 ht.1), norm_zero])
  have hp1 : ∫ t in (0 : ℝ)..η, ‖timeRescaledControl ubar η t‖ =
      η⁻¹ • ∫ t in (0 : ℝ)..η, ‖ubar (t / η)‖ := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hη.le] at ht
    rw [timeRescaledControl_apply, ite_eq_left ht, one_div, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hη), smul_eq_mul]
  rw [hp2, add_zero, hp1, intervalIntegral.inv_smul_integral_comp_div (fun s ↦ ‖ubar s‖) η,
    zero_div, div_self hη.ne']

/-- Time-rescaled trajectory identity (`Justification.tex:234–237`): if `mbar` solves
`VectorField.IsControlLinearTrajectory F ubar 1 m₀ mbar` with `mbar 1 = mf`, then
`t ↦ if t ≤ η then mbar (t / η) else mf` solves `IsDetTrajectory (controlLinearDrift F)` on
`[0, tf]` under `timeRescaledControl ubar η` (`0 < η ≤ tf`) and reaches `mf` at `tf`. -/
theorem isDetTrajectory_timeRescaledControl {n k : ℕ}
    {F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ∀ i, Continuous (F i))
    {ubar : ℝ → EuclideanSpace ℝ (Fin k)} (hu_meas : StronglyMeasurable ubar)
    {C : ℝ} (hC : 0 ≤ C) (hu_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖ubar s‖ ≤ C)
    {m₀ mf : EuclideanSpace ℝ (Fin n)} {mbar : ℝ → EuclideanSpace ℝ (Fin n)}
    (hmbar : VectorField.IsControlLinearTrajectory F ubar 1 m₀ mbar) (hmbar_end : mbar 1 = mf)
    {η tf : ℝ} (hη : 0 < η) (hη_tf : η ≤ tf) :
    IsDetTrajectory (controlLinearDrift F) (timeRescaledControl ubar η) tf m₀
        (fun t ↦ if t ≤ η then mbar (t / η) else mf) ∧
      (if tf ≤ η then mbar (tf / η) else mf) = mf := by
  let u_η := timeRescaledControl ubar η
  let m_η (t : ℝ) := if t ≤ η then mbar (t / η) else mf
  rcases VectorField.isControlLinearTrajectory_iff.mp hmbar with ⟨hmbar_cont, hmbar_eq⟩
  have hu_adm := isAdmissibleControl_timeRescaledControl hu_meas hC hu_norm hη hη_tf
  have hm_cont : ContinuousOn m_η (Set.Icc 0 tf) :=
    continuousOn_Icc_if_le_mat
      (hmbar_cont.comp (continuous_id.div_const η).continuousOn fun t ht ↦
        ⟨div_nonneg ht.1 hη.le, (div_le_one hη).mpr ht.2⟩)
      continuousOn_const (by rw [div_self hη.ne', hmbar_end])
  have hm_int := integrableOn_controlLinearDrift hF hu_adm.integrableOn hm_cont
  have h0η_eq : ∀ t ∈ Set.Icc 0 η,
      ∫ s in (0 : ℝ)..t, controlLinearDrift F (m_η s) (u_η s) = mbar (t / η) - m₀ := fun t ht ↦ by
    have hcongr : (∫ s in (0 : ℝ)..t, controlLinearDrift F (m_η s) (u_η s)) =
        η⁻¹ • ∫ s in (0 : ℝ)..t, ∑ i : Fin k, ubar (s / η) i • F i (mbar (s / η)) := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs
      have hs_η : s ≤ η := hs.2.trans ht.2
      have hs_mem : s ∈ Set.Icc 0 η := ⟨hs.1, hs_η⟩
      simp only [controlLinearDrift_apply, m_η, u_η, timeRescaledControl_apply, hs_η, hs_mem,
        ↓reduceIte, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [one_div, smul_smul]
    rw [hcongr, intervalIntegral.inv_smul_integral_comp_div
      (fun r ↦ ∑ i : Fin k, ubar r i • F i (mbar r)) η, zero_div,
      hmbar_eq (t / η) ⟨div_nonneg ht.1 hη.le, (div_le_one hη).mpr ht.2⟩, add_sub_cancel_left]
  refine ⟨isDetTrajectory_iff.mpr ⟨hm_cont, hm_int, fun t ht ↦ ?_⟩, ?_⟩
  · by_cases ht_η : t ≤ η
    · change m_η t = m₀ + ∫ s in (0 : ℝ)..t, controlLinearDrift F (m_η s) (u_η s)
      dsimp only [m_η]; rw [ite_eq_left ht_η, h0η_eq t ⟨ht.1, ht_η⟩, add_sub_cancel]
    · have hη_lt : η < t := lt_of_not_ge ht_η
      have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hη.le).mpr
        (hm_int.mono_set (Set.Icc_subset_Icc_right hη_tf))
      have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hη_lt.le).mpr
        (hm_int.mono_set (Set.Icc_subset_Icc hη.le ht.2))
      have hp2 : ∫ s in η..t, controlLinearDrift F (m_η s) (u_η s) = 0 :=
        intervalIntegral.integral_zero_ae (.of_forall fun s hs ↦ by
          rw [Set.uIoc_of_le hη_lt.le] at hs
          dsimp only [u_η]
          rw [timeRescaledControl_apply, ite_eq_right (fun hm ↦ not_lt_of_ge hm.2 hs.1),
            controlLinearDrift_zero_right])
      change m_η t = m₀ + ∫ s in (0 : ℝ)..t, controlLinearDrift F (m_η s) (u_η s)
      dsimp only [m_η]
      rw [ite_eq_right ht_η, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        h0η_eq η ⟨hη.le, le_rfl⟩, div_self hη.ne', hmbar_end, hp2, add_zero, add_sub_cancel]
  · split_ifs with hle; · rw [le_antisymm hle hη_tf, div_self hη.ne', hmbar_end]
    · rfl

/-- **Master Linear-Modulus Steering Theorem**: under `IsControlLinearBracketGenerating` and
`0 < tf`, for any linear modulus `φ r = M * r` (`0 ≤ M`), any multiplier `α : ℝ → ℝ` nonnegative
on `[0, ∞)`, any endpoints `m₀, mf`, and any `0 < ε`, there exists `c > 0` such that whenever
`P₀` is positive semidefinite with `‖P₀‖ ≤ c`, there exists
`u ∈ approxAdmissibleSet f g U (fun r ↦ M * r) tf m₀ P₀ α ε` steering `m_u(tf) = mf`. -/
theorem exists_approxAdmissible_steering_of_linear_modulus {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} {G₀ : Matrix (Fin n) (Fin d) ℝ}
    (h_assu : IsControlLinearBracketGenerating f g U F L G₀)
    {tf : ℝ} (htf : 0 < tf) {M : ℝ} (hM : 0 ≤ M)
    {α : ℝ → ℝ} (hα_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ α r)
    (m₀ mf : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ P₀ : Matrix (Fin n) (Fin n) ℝ, P₀.PosSemidef → ‖P₀‖ ≤ c →
      ∃ u ∈ approxAdmissibleSet f g U (fun r ↦ M * r) tf m₀ P₀ α ε,
        ∃ m Plin, IsStatLinTrajectory f g u tf m₀ P₀ m Plin ∧ m tf = mf := by
  rcases isControlLinearBracketGenerating_iff.mp h_assu with ⟨rfl, rfl, hL, hFs, hFb, hLie, hg⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨1, zero_lt_one, fun P₀ _ _ ↦ ?_⟩
    let u₀ : ℝ → EuclideanSpace ℝ (Fin k) := fun _ ↦ 0
    let m_z : ℝ → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
    let P_z : ℝ → Matrix (Fin 0) (Fin 0) ℝ := fun _ ↦ 0
    have hdet : IsDetTrajectory (controlLinearDrift F) u₀ tf m₀ m_z :=
      isDetTrajectory_iff.mpr ⟨continuousOn_const,
        by simp_rw [show ∀ s, controlLinearDrift F (m_z s) (u₀ s) = 0 from fun _ ↦
            Subsingleton.elim _ _]; exact integrableOn_zero,
        fun _ _ ↦ Subsingleton.elim _ _⟩
    have hstat : IsStatLinTrajectory (controlLinearDrift F) g u₀ tf m₀ P₀ m_z P_z :=
      isStatLinTrajectory_iff.mpr ⟨hdet, continuousOn_const,
        by simp_rw [show ∀ s, statLinCovDrift (controlLinearDrift F) g (m_z s) (P_z s) (u₀ s) = 0
            from fun _ ↦ Subsingleton.elim _ _]; exact integrableOn_zero,
        fun _ _ ↦ Subsingleton.elim _ _⟩
    refine ⟨u₀, mem_approxAdmissibleSet_iff.mpr
      ⟨isAdmissibleControl_const htf.le (Set.mem_univ _), by simp [u₀], m_z, P_z, hstat, ?_⟩,
      m_z, P_z, hstat, Subsingleton.elim _ _⟩
    simp only [u₀, P_z, norm_zero, mul_zero, intervalIntegral.integral_zero]; exact hε.le
  · have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      simpa [finrank_euclideanSpace_fin] using hn_pos
    have hF_lip : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (F i) := fun i ↦
      ⟨Real.toNNReal L, VectorField.lipschitzWith_of_fderiv_norm_le
        ((hFs i).differentiable (by simp)) hL.le (hFb i)⟩
    obtain ⟨ubar, mbar, C, hC_pos, hu_meas, hu_lp, hu_norm_eq, hmbar, _, hmbar_end⟩ :=
      VectorField.exists_const_norm_control_steering_of_finrank_pos hdim hFs hF_lip hLie m₀ mf
    let K_J : ℝ := Real.sqrt (k : ℝ) * L
    let E_C : ℝ := Real.exp (2 * K_J * C)
    have hE_C_pos : 0 < E_C := Real.exp_pos _
    have hα_MC_nn : 0 ≤ α (M * C) := hα_nn (M * C) (mul_nonneg hM hC_pos.le)
    let K_tot : ℝ := α (M * C) * (M * C * E_C) + 1
    have hK_tot_pos : 0 < K_tot := by positivity
    let D_G : ℝ := ‖G₀‖ ^ 2 + 1
    have hD_G_pos : 0 < D_G := by positivity
    let η : ℝ := min tf (ε / (2 * K_tot * D_G))
    have hη_pos : 0 < η := lt_min htf (by positivity)
    have hη_tf : η ≤ tf := min_le_left _ _
    refine ⟨ε / (2 * K_tot), by positivity, fun P₀ _ hP₀_le ↦ ?_⟩
    let u_η := timeRescaledControl ubar η
    let m_η (t : ℝ) := if t ≤ η then mbar (t / η) else mf
    have hFd : ∀ i x, DifferentiableAt ℝ (F i) x := fun i x ↦
      ((hFs i).contDiffAt (x := x)).differentiableAt (by simp)
    have hu_adm := isAdmissibleControl_timeRescaledControl hu_meas hC_pos.le
      (fun s hs ↦ (hu_norm_eq s hs).le) hη_pos hη_tf
    obtain ⟨hm_det, hm_tf⟩ := isDetTrajectory_timeRescaledControl (fun i ↦ (hFs i).continuous)
      hu_meas hC_pos.le (fun s hs ↦ (hu_norm_eq s hs).le) hmbar hmbar_end hη_pos hη_tf
    have hJ_int : IntegrableOn (fun s ↦ spatialJacobian (controlLinearDrift F) (m_η s) (u_η s))
        (Set.Icc 0 tf) volume := by
      rw [show (fun s ↦ spatialJacobian (controlLinearDrift F) (m_η s) (u_η s)) =
          fun s ↦ ∑ i : Fin k, (u_η s).ofLp i •
            spatialJacobian (fun y (_ : EuclideanSpace ℝ (Fin 1)) ↦ F i y) (m_η s) 0 from
        funext fun s ↦ spatialJacobian_controlLinearDrift (fun i ↦ hFd i (m_η s)) (u_η s)]
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have hui : IntegrableOn (fun s ↦ (u_η s).ofLp i) (Set.Icc 0 tf) volume :=
        ((ContinuousLinearMap.proj i).comp
          (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
          ).integrable_comp hu_adm.integrableOn
      have hJi_cont : Continuous
          (fun y ↦ spatialJacobian (fun z (_ : EuclideanSpace ℝ (Fin 1)) ↦ F i z) y 0) :=
        continuous_pi fun r ↦ continuous_pi fun _ ↦ (PiLp.continuous_apply 2 _ r).comp
          (((hFs i).continuous_fderiv (by simp)).clm_apply continuous_const)
      exact hui.smul_continuousOn (hJi_cont.comp_continuousOn hm_det.continuousOn) isCompact_Icc
    have hG_int : IntegrableOn (fun s ↦ g (m_η s) (u_η s) * (g (m_η s) (u_η s))ᵀ)
        (Set.Icc 0 tf) volume := by simp_rw [hg]; exact continuousOn_const.integrableOn_Icc
    obtain ⟨Plin, hmP⟩ := exists_cov_isStatLinTrajectory htf.le P₀ hm_det hJ_int hG_int
    obtain ⟨Φ₀, Ψ₀, _, _, _, _, _, hprop_s, _, _, _, _⟩ :=
      exists_factored_propagator_and_lyapunov htf.le hJ_int hG_int P₀
    have hL1_u : ∫ s in (0 : ℝ)..tf, ‖u_η s‖ = C := by
      rw [integral_norm_timeRescaledControl (hu_lp.integrable one_le_two) hη_pos hη_tf]
      have hc_eq : ∫ s in (0 : ℝ)..1, ‖ubar s‖ = ∫ _ in (0 : ℝ)..1, C :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hs; exact hu_norm_eq s hs
      simpa using hc_eq
    have hΦ_bound : ∀ s ∈ Set.Icc 0 tf, ∀ t ∈ Set.Icc s tf,
        ‖Φ₀ t * Ψ₀ s‖ ≤ Real.exp (K_J * C) := fun s hs t ht ↦ by
      refine ((hprop_s s hs).norm_le_exp hs.2
        (hJ_int.mono_set (Set.Icc_subset_Icc_left hs.1)) ht).trans (Real.exp_le_exp.mpr ?_)
      have hi_0tf := (intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr hJ_int.norm
      have hi_u := ((intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr
        hu_adm.integrableOn.norm).const_mul K_J
      calc ∫ τ in s..t, ‖spatialJacobian (controlLinearDrift F) (m_η τ) (u_η τ)‖
          ≤ ∫ τ in (0 : ℝ)..tf, ‖spatialJacobian (controlLinearDrift F) (m_η τ) (u_η τ)‖ :=
            intervalIntegral.integral_mono_interval hs.1 ht.1 ht.2
              (.of_forall fun _ ↦ norm_nonneg _) hi_0tf
        _ ≤ ∫ τ in (0 : ℝ)..tf, K_J * ‖u_η τ‖ :=
            intervalIntegral.integral_mono_on htf.le hi_0tf hi_u fun τ _ ↦
              norm_spatialJacobian_controlLinearDrift_le hL.le (fun i ↦ hFd i (m_η τ))
                (fun i ↦ hFb i (m_η τ)) (u_η τ)
        _ = K_J * C := by rw [intervalIntegral.integral_const_mul, hL1_u]
    have hPlin_le : ∀ t ∈ Set.Icc 0 η, ‖Plin t‖ ≤ E_C * (‖P₀‖ + ‖G₀‖ ^ 2 * η) := fun t ht ↦ by
      have ht_tf : t ∈ Set.Icc 0 tf := ⟨ht.1, ht.2.trans hη_tf⟩
      rw [hmP.cov_eq_propagator htf.le hJ_int hG_int hprop_s ht_tf]
      have hsq_exp : Real.exp (K_J * C) * Real.exp (K_J * C) = E_C := by
        dsimp [E_C]; rw [← Real.exp_add]; ring_nf
      have hquad_le : ∀ (X B : Matrix (Fin n) (Fin n) ℝ),
          ‖X‖ ≤ Real.exp (K_J * C) → ‖X * B * Xᵀ‖ ≤ E_C * ‖B‖ := fun X B hX ↦ by
        have hXT : ‖Xᵀ‖ ≤ Real.exp (K_J * C) := by
          rwa [show ‖Xᵀ‖ = ‖X‖ from Matrix.l2_opNorm_conjTranspose X]
        exact ((Matrix.l2_opNorm_mul _ _).trans <|
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans <|
            mul_le_mul (mul_le_mul_of_nonneg_right hX (norm_nonneg _)) hXT (norm_nonneg _)
              (by positivity)).trans_eq (by rw [← hsq_exp]; ring)
      have hGG : ‖G₀ * G₀ᵀ‖ ≤ ‖G₀‖ ^ 2 := by
        rw [sq]; exact (Matrix.l2_opNorm_mul _ _).trans_eq
          (by rw [show ‖G₀ᵀ‖ = ‖G₀‖ from Matrix.l2_opNorm_conjTranspose G₀])
      have hb_int := intervalIntegral.norm_integral_le_of_norm_le_const (C := E_C * ‖G₀‖ ^ 2)
        (f := fun s ↦ (Φ₀ t * Ψ₀ s) * (g (m_η s) (u_η s) * (g (m_η s) (u_η s))ᵀ) *
          (Φ₀ t * Ψ₀ s)ᵀ) fun s hs ↦ by
          rw [Set.uIoc_of_le ht.1] at hs; rw [hg]
          exact (hquad_le _ _ (hΦ_bound s ⟨hs.1.le, hs.2.trans ht_tf.2⟩ t ⟨hs.2, ht_tf.2⟩)).trans
            (mul_le_mul_of_nonneg_left hGG hE_C_pos.le)
      rw [sub_zero, abs_of_nonneg ht.1] at hb_int
      have hterm1 : ‖(Φ₀ t * Ψ₀ 0) * P₀ * (Φ₀ t * Ψ₀ 0)ᵀ‖ ≤ E_C * ‖P₀‖ :=
        hquad_le (Φ₀ t * Ψ₀ 0) P₀ (hΦ_bound 0 ⟨le_rfl, htf.le⟩ t ht_tf)
      have hterm2 :
          ‖∫ s in (0 : ℝ)..t, (Φ₀ t * Ψ₀ s) * (g (m_η s) (u_η s) * (g (m_η s) (u_η s))ᵀ) *
            (Φ₀ t * Ψ₀ s)ᵀ‖ ≤ E_C * ‖G₀‖ ^ 2 * η :=
        hb_int.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
      exact ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by ring)
    have hφ_int : IntegrableOn (fun s ↦ M * ‖u_η s‖) (Set.Icc 0 tf) volume :=
      hu_adm.integrableOn.norm.const_mul M
    have hIP_le : ∫ s in (0 : ℝ)..tf, (M * ‖u_η s‖) * ‖Plin s‖ ≤
        (M * C * E_C) * (‖P₀‖ + ‖G₀‖ ^ 2 * η) := by
      have hfull := hφ_int.mul_continuousOn hmP.continuousOn_cov.norm isCompact_Icc
      have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hη_pos.le).mpr
        (hfull.mono_set (Set.Icc_subset_Icc_right hη_tf))
      have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hη_tf).mpr
        (hfull.mono_set (Set.Icc_subset_Icc_left hη_pos.le))
      have hp2 : ∫ s in η..tf, (M * ‖u_η s‖) * ‖Plin s‖ = 0 :=
        intervalIntegral.integral_zero_ae (.of_forall fun s hs ↦ by
          rw [Set.uIoc_of_le hη_tf] at hs
          dsimp only [u_η]
          rw [timeRescaledControl_apply, ite_eq_right (fun hm ↦ not_lt_of_ge hm.2 hs.1),
            norm_zero, mul_zero, zero_mul])
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hp2, add_zero]
      let B_η : ℝ := (M * (C / η)) * (E_C * (‖P₀‖ + ‖G₀‖ ^ 2 * η))
      have hp1 : ∫ s in (0 : ℝ)..η, (M * ‖u_η s‖) * ‖Plin s‖ ≤ ∫ _ in (0 : ℝ)..η, B_η :=
        intervalIntegral.integral_mono_on hη_pos.le hi1 intervalIntegrable_const fun s hs ↦ by
          have hu_s : ‖u_η s‖ = C / η := by
            dsimp only [u_η]
            rw [timeRescaledControl_apply, ite_eq_left hs, one_div, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hη_pos),
              hu_norm_eq (s / η) ⟨div_nonneg hs.1 hη_pos.le, (div_le_one hη_pos).mpr hs.2⟩,
              inv_mul_eq_div]
          rw [hu_s]; exact mul_le_mul_of_nonneg_left (hPlin_le s hs) (by positivity)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hp1
      exact hp1.trans_eq (by dsimp [B_η]; field_simp)
    have herr_le : α (∫ s in (0 : ℝ)..tf, M * ‖u_η s‖) *
        ∫ s in (0 : ℝ)..tf, (M * ‖u_η s‖) * ‖Plin s‖ ≤ ε := by
      rw [intervalIntegral.integral_const_mul, hL1_u]
      have hη_G : ‖G₀‖ ^ 2 * η ≤ ε / (2 * K_tot) :=
        (mul_le_mul (by dsimp [D_G]; linarith) (min_le_right _ _) hη_pos.le hD_G_pos.le).trans_eq
          (by field_simp)
      have hsum_le : ‖P₀‖ + ‖G₀‖ ^ 2 * η ≤ ε / K_tot := by
        have hhalf : ε / (2 * K_tot) + ε / (2 * K_tot) = ε / K_tot := by field_simp; ring
        linarith [hP₀_le, hη_G, hhalf]
      calc α (M * C) * ∫ s in (0 : ℝ)..tf, (M * ‖u_η s‖) * ‖Plin s‖
          ≤ α (M * C) * ((M * C * E_C) * (‖P₀‖ + ‖G₀‖ ^ 2 * η)) :=
            mul_le_mul_of_nonneg_left hIP_le hα_MC_nn
        _ ≤ K_tot * (‖P₀‖ + ‖G₀‖ ^ 2 * η) := by
            have hk_le : α (M * C) * (M * C * E_C) ≤ K_tot := by dsimp [K_tot]; linarith
            nlinarith [norm_nonneg P₀, hη_pos.le]
        _ ≤ K_tot * (ε / K_tot) := mul_le_mul_of_nonneg_left hsum_le hK_tot_pos.le
        _ = ε := mul_div_cancel₀ ε hK_tot_pos.ne'
    exact ⟨u_η, mem_approxAdmissibleSet_iff.mpr ⟨hu_adm, hφ_int, m_η, Plin, hmP, herr_le⟩,
      m_η, Plin, hmP, hm_tf⟩

/-- **Proposition 4 (`\label{prop:controll}`, `\label{eq:appConstr}`, sharp `√k L r` modulus)**:
under Assumption 2 (`IsControlLinearBracketGenerating`) and `0 < tf`, for every `m₀, mf` and
`0 < ε`, there exists `c > 0` such that for every positive-semidefinite `P₀` with `‖P₀‖ ≤ c`,
there exists
`u ∈ approxAdmissibleSet f g U (fun r ↦ √k * L * r) tf m₀ P₀ (statLinErrorMultiplier n) ε`
whose statistical linearization mean satisfies `m tf = mf`. -/
theorem exists_approxAdmissible_steering {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} {G₀ : Matrix (Fin n) (Fin d) ℝ}
    (h_assu : IsControlLinearBracketGenerating f g U F L G₀)
    {tf : ℝ} (htf : 0 < tf) (m₀ mf : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ P₀ : Matrix (Fin n) (Fin n) ℝ, P₀.PosSemidef → ‖P₀‖ ≤ c →
      ∃ u ∈ approxAdmissibleSet f g U (fun r ↦ Real.sqrt (k : ℝ) * L * r) tf m₀ P₀
          (statLinErrorMultiplier n) ε,
        ∃ m Plin, IsStatLinTrajectory f g u tf m₀ P₀ m Plin ∧ m tf = mf := by
  have hL := (isControlLinearBracketGenerating_iff.mp h_assu).2.2.1
  exact exists_approxAdmissible_steering_of_linear_modulus h_assu htf (by positivity)
    (fun r _ ↦ (statLinErrorMultiplier_pos n r).le) m₀ mf hε

/-- **Proposition 4 (`\label{prop:controll}`, literal `φ r = L * r` modulus,
`Justification.tex:204,259`)**: same controllability result in `approxAdmissibleSet` with the
unscaled modulus `fun r ↦ L * r`. -/
theorem exists_approxAdmissible_steering_literal_modulus {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} {G₀ : Matrix (Fin n) (Fin d) ℝ}
    (h_assu : IsControlLinearBracketGenerating f g U F L G₀)
    {tf : ℝ} (htf : 0 < tf) (m₀ mf : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ P₀ : Matrix (Fin n) (Fin n) ℝ, P₀.PosSemidef → ‖P₀‖ ≤ c →
      ∃ u ∈ approxAdmissibleSet f g U (fun r ↦ L * r) tf m₀ P₀
          (statLinErrorMultiplier n) ε,
        ∃ m Plin, IsStatLinTrajectory f g u tf m₀ P₀ m Plin ∧ m tf = mf :=
  exists_approxAdmissible_steering_of_linear_modulus h_assu htf
    (isControlLinearBracketGenerating_iff.mp h_assu).2.2.1.le
    (fun r _ ↦ (statLinErrorMultiplier_pos n r).le) m₀ mf hε

/-- **Remark 3 (`Justification.tex:215–217`, deterministic initial state `P₀ = 0`)**:
for every `m₀, mf` and `0 < ε`, `approxAdmissibleSet ... m₀ 0 ...` contains a control steering
`m₀` to `mf`. -/
theorem exists_approxAdmissible_steering_zero_cov {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} {G₀ : Matrix (Fin n) (Fin d) ℝ}
    (h_assu : IsControlLinearBracketGenerating f g U F L G₀)
    {tf : ℝ} (htf : 0 < tf) (m₀ mf : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ approxAdmissibleSet f g U (fun r ↦ Real.sqrt (k : ℝ) * L * r) tf m₀ 0
        (statLinErrorMultiplier n) ε,
      ∃ m Plin, IsStatLinTrajectory f g u tf m₀ 0 m Plin ∧ m tf = mf := by
  obtain ⟨c, hc, hsteer⟩ := exists_approxAdmissible_steering h_assu htf m₀ mf hε
  exact hsteer 0 Matrix.PosSemidef.zero (by simpa using hc.le)

/-- **End-to-end stochastic $\varepsilon$-controllability**: combining Proposition 4 with
Corollary 3 (`statLin_error_le_of_mem_approxAdmissibleSet`), whenever `x₀ ∈ L²(P)` has mean `m₀`
and covariance norm `‖covMat P x₀‖ ≤ c`, there exists an admissible open-loop control `u` steering
`m_u(tf) = mf` whose true Itô SDE moments `(trueMean P X, trueCov P X)` stay within `ε` of
`(m_u, P_u)` across `[0, tf]`. -/
theorem exists_stochastic_eps_steering {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {F : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} {G₀ : Matrix (Fin n) (Fin d) ℝ}
    (h_assu : IsControlLinearBracketGenerating f g U F L G₀)
    {tf : ℝ} (htf : 0 < tf) (m₀ mf : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0,
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
        {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
        (_ : ∀ j, ∀ᵐ w ∂P, Continuous (fun t ↦ W j t w))
        (_ : IsCrossOrthogonalBrownian ℱ W P hW)
        {x₀ : Ω → EuclideanSpace ℝ (Fin n)} (_ : MemLp x₀ 2 P)
        (_ : meanVec P x₀ = m₀) (_ : ‖covMat P x₀‖ ≤ c),
        ∃ u ∈ approxAdmissibleSet f g U (fun r ↦ Real.sqrt (k : ℝ) * L * r) tf
            (meanVec P x₀) (covMat P x₀) (statLinErrorMultiplier n) ε,
          ∃ m Plin, IsStatLinTrajectory f g u tf (meanVec P x₀) (covMat P x₀) m Plin ∧
            m tf = mf ∧
            ∀ {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)},
              IsControlledSDESolution ℱ W P hW f g u tf x₀ X →
              sSup ((fun t ↦ ‖trueMean P X t - m t‖ ^ 2) '' Set.Icc 0 tf) +
                sSup ((fun t ↦ ‖trueCov P X t - Plin t‖) '' Set.Icc 0 tf) ≤ ε := by
  obtain ⟨c, hc, hsteer⟩ := exists_approxAdmissible_steering h_assu htf m₀ mf hε
  refine ⟨c, hc, fun {Ω} {mΩ} {ℱ} {W} {P} _ {hW} hW_cont hW_orth {x₀} hx₀ hmean hcov ↦ ?_⟩
  obtain ⟨u, hu_mem, m, Plin, hmP, hmf⟩ := hsteer (covMat P x₀) (posSemidef_covMat hx₀) hcov
  rw [← hmean] at hu_mem hmP
  exact ⟨u, hu_mem, m, Plin, hmP, hmf, fun hX ↦
    statLin_error_le_of_mem_approxAdmissibleSet hW_cont hW_orth h_assu.isUniformDerivativeBounded
      hu_mem hX hmP⟩

/-- Non-zero constant dispersion matrix `(1, 0, 1)ᵀ : Matrix (Fin 3) (Fin 1) ℝ` for the
three-dimensional Heisenberg benchmark. -/
def heisenbergDispersion : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 0, 1] i

/-- Definitional unfolding of `heisenbergDispersion`. -/
theorem heisenbergDispersion_def :
    heisenbergDispersion = Matrix.of fun i _ ↦ ![1, 0, 1] i := by rfl

/-- **Intended-domain non-abelian Heisenberg witness (`n = 3, k = 2, d = 1`)**:
`VectorField.heisenbergControlField` with non-zero dispersion `heisenbergDispersion` satisfies
`IsControlLinearBracketGenerating` with `L = 1`, while its horizontal span at `0` has rank
strictly below `3` (step-two sub-Riemannian bracket generation). -/
theorem heisenberg_satisfies_controlLinearBracketGenerating :
    IsControlLinearBracketGenerating
        (controlLinearDrift VectorField.heisenbergControlField)
        (fun _ _ ↦ heisenbergDispersion) Set.univ
        VectorField.heisenbergControlField 1 heisenbergDispersion ∧
      Submodule.span ℝ (Set.range fun i : Fin 2 ↦ VectorField.heisenbergControlField i 0) ≠ ⊤ ∧
      heisenbergDispersion ≠ 0 := by
  refine ⟨isControlLinearBracketGenerating_iff.mpr
    ⟨rfl, rfl, zero_lt_one, VectorField.contDiff_heisenbergControlField,
      VectorField.norm_fderiv_heisenbergControlField_le,
      VectorField.isLieBracketGenerating_heisenbergControlField, fun _ _ ↦ rfl⟩,
    VectorField.span_heisenbergControlField_zero_ne_top, fun h ↦ ?_⟩
  have h00 : heisenbergDispersion 0 0 = 0 := by rw [h]; rfl
  rw [heisenbergDispersion_def] at h00; norm_num at h00

/-- End-to-end non-vacuity of Proposition 4 on the non-abelian Heisenberg system steering `0` to
the vertical Lie-bracket direction `(0, 0, 1)` in unit horizon `tf = 1`. -/
theorem exists_heisenberg_approxAdmissible_steering {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ P₀ : Matrix (Fin 3) (Fin 3) ℝ, P₀.PosSemidef → ‖P₀‖ ≤ c →
      ∃ u ∈ approxAdmissibleSet
          (controlLinearDrift VectorField.heisenbergControlField)
          (fun _ _ ↦ heisenbergDispersion) Set.univ
          (fun r ↦ Real.sqrt (2 : ℝ) * 1 * r) 1 0 P₀ (statLinErrorMultiplier 3) ε,
        ∃ m Plin, IsStatLinTrajectory
            (controlLinearDrift VectorField.heisenbergControlField)
            (fun _ _ ↦ heisenbergDispersion) u 1 0 P₀ m Plin ∧
          m 1 = !₂[(0 : ℝ), 0, 1] :=
  exists_approxAdmissible_steering heisenberg_satisfies_controlLinearBracketGenerating.1
    zero_lt_one 0 !₂[(0 : ℝ), 0, 1] hε

end Papers.arxiv_2303_01288
