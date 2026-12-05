module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, Ergys Çokaj, Andrea Leone,
   Sigrid Leyendecker, Davide Murari, Brynjulf Owren, Rodrigo T. Sato Martín de Almagro, and
   Martina Stavole, "Neural networks for the approximation of Euler's elastica", arXiv:2312.00644
   (v2), https://arxiv.org/abs/2312.00644. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Papers.arxiv_2312_00644.ContinuousModel
public import Papers.arxiv_2312_00644.DiscreteNetwork

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Euler's Elastica Networks, Exact Inextensibility, and Gauss–Legendre Reconstruction

Formalizes the continuous-time neural network formulations, normality-penalized jet loss,
angular tangent parameterization with exact arc-length inextensibility, composite 3-point
Gauss–Legendre curve reconstruction, Gaussian boundary-enforcement ansatz, and synthesis with
the continuous variational model from Celledoni et al., *"Neural networks for the approximation
of Euler's elastica"* (`arXiv:2312.00644v2`, Sections 5 and 6).

## Main declarations

* **Direct continuous network and normality-penalized loss**:
  `EulerElastica.spatialDerivOp`, `EulerElastica.jetPrediction`, `EulerElastica.tangentProj`,
  `EulerElastica.multNetCurve`, `EulerElastica.continuousJetLoss`,
  `EulerElastica.continuousNetLoss`, with smoothness (`ContDiff ℝ ⊤`) for `Real.tanh`-activated
  `MultNet` realizations, nonnegativity, monotonicity in `γ`, and exact zero-loss characterizations.
* **Angular continuous network, exact inextensibility, and Gauss–Legendre reconstruction**:
  `EulerElastica.vecAngle`, `EulerElastica.extractBoundaryAngles`, `EulerElastica.tauReconstruct`,
  `EulerElastica.exactCurveReconstruct`, `EulerElastica.compositeGauss3Op`,
  `EulerElastica.quadCurveReconstruct`, `EulerElastica.thetaJetPrediction`, proving exact unit
  tangent norm (`‖τ(s)‖ = 1`), penalty independence (`γ`-invariance), exact curvature identity
  `κ(s) = |θ'(s)|`, fundamental-theorem curve recovery, left-endpoint boundary imposition (and a
  counterexample for the right endpoint), degree-`5` polynomial exactness, and sixth-order
  `O((L / K)^6)` uniform reconstruction error bounds.
* **Angular boundary-condition parameterizations**:
  `EulerElastica.thetaNoBC`, `EulerElastica.thetaWithBC`, `EulerElastica.multNetAngleEval`,
  `EulerElastica.multNetThetaNoBC`, `EulerElastica.multNetThetaWithBC`, proving smoothness,
  expressivity invariance, explicit `O(e^{-100 L²})` endpoint residuals and tangent errors, and
  sub-machine-precision decay `e^{-100 (3.3)²} < 2^{-1000}` at the paper's beam length `L = 3.3`.
* **End-to-end physical synthesis**:
  `EulerElastica.norm_iteratedDeriv_unitDir` and
  `EulerElastica.circularElastica_paper_thetaWithBC_quad_synthesis`, linking the curved circular
  elastica equilibrium (`EI = 10`, `L = 3.3`, `ω = 1`), positive bending energy, exact
  boundary-enforced angular parameterization, integral curve recovery, and sixth-order quadrature
  convergence.

## Source correspondence

From `mainV2.tex` (`arXiv:2312.00644v2`):

* `\label{sec:nncont}` and `\label{subsec:num_exp_r_rho_c}`: `spatialDerivOp`, `jetPrediction`,
  `tangentProj`, `multNetCurve`, `contDiff_multNetCurve`, `contDiff_multNetCurve_tanh`,
  `contDiff_spatialDerivOp_multNetCurve_tanh`.
* `\label{eq:lossContinuos}` (Eq. 12): `continuousJetLoss`, `continuousNetLoss`,
  `continuousJetLoss_nonneg`, `continuousJetLoss_mono`, `continuousJetLoss_zero_eq_zero_iff`,
  `continuousJetLoss_eq_zero_iff`, `continuousNetLoss_nonneg`, `continuousNetLoss_mono`,
  `continuousNetLoss_zero_eq_zero_iff`, `continuousNetLoss_eq_zero_iff`.
* `\label{eq:thetaHat}` (Eq. 13): `vecAngle`, `extractBoundaryAngles`, `unitDir_vecAngle`,
  `unitDir_extractBoundaryAngles`.
* `\label{eq:tau_rec}` (Eq. 14): `tauReconstruct`, `norm_tauReconstruct`,
  `tauReconstruct_norm_sq_sub_one_sq`, `contDiff_tauReconstruct`,
  `continuousJetLoss_tauReconstruct_eq_zero_gamma`.
* `\label{eq:globalGauss}`: `exactCurveReconstruct`, `exactCurveReconstruct_zero`,
  `hasDerivAt_exactCurveReconstruct`, `deriv_exactCurveReconstruct`,
  `isInextensibleOn_exactCurveReconstruct`, `contDiff_exactCurveReconstruct`,
  `planarCurvature_exactCurveReconstruct`, `exactCurveReconstruct_eq_of_deriv`.
* `\label{eq:q_rec}` (Eq. 15) and `\label{eq:yTheta}` (Eq. 16): `compositeGauss3Op`,
  `contDiff_compositeGauss3Op`, `compositeGauss3Op_zero`,
  `compositeGauss3Op_eq_integral_of_poly`, `norm_integral_sub_compositeGauss3Op_le`,
  `quadCurveReconstruct`, `contDiff_quadCurveReconstruct`, `quadCurveReconstruct_zero`,
  `norm_exactCurveReconstruct_sub_quadCurveReconstruct_le`, `thetaJetPrediction`,
  `continuousJetLoss_thetaJetPrediction_eq_zero_gamma`.
* `\label{subsec:theta_c}`, `\label{eq:noBCs}` (Eq. 17), `\label{eq:withBCs}` (Eq. 18), and
  `\label{conclusion}`: `thetaNoBC`, `thetaWithBC`, `multNetAngleEval`, `multNetThetaNoBC`,
  `multNetThetaWithBC`, `contDiff_thetaWithBC`, `thetaWithBC_eq_thetaNoBC_of_eq`,
  `thetaWithBC_zero_sub`, `thetaWithBC_length_sub`, `norm_tauReconstruct_thetaWithBC_zero_sub_le`,
  `norm_tauReconstruct_thetaWithBC_length_sub_le`,
  `exp_neg_100_sq_paper_lt_two_zpow_neg`, `exp_neg_100_sq_paper_lt_two_pow_neg_53`,
  `exists_quadCurveReconstruct_right_ne`.

-/

public section

open Filter MeasureTheory Set
open scoped EuclideanSpace ENNReal Interval Polynomial Real Topology

namespace Papers.arxiv_2312_00644

/-! ### Section 1: Direct Continuous Network, Spatial Derivative Operator, and Jet Loss -/

section DirectContinuousNetwork

/-- Spatial arc-length differential operator `D(f)(s) = f'(s)` mapping curves
`ℝ → EuclideanSpace ℝ (Fin 2)` to their tangent vector fields. -/
noncomputable def spatialDerivOp (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ℝ → EuclideanSpace ℝ (Fin 2) :=
  deriv f

/-- Definitional unfolding of `EulerElastica.spatialDerivOp`. -/
theorem spatialDerivOp_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    spatialDerivOp f = deriv f := by rfl

@[simp, grind =]
theorem spatialDerivOp_apply (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    spatialDerivOp f s = deriv f s := by rfl

/-- If `f` is `C^(n + 1)`, then `spatialDerivOp f` is `C^n`. -/
theorem contDiff_spatialDerivOp_of_succ {n : WithTop ℕ∞}
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (spatialDerivOp f) := by
  rw [spatialDerivOp_def]
  exact hf.deriv'

/-- If `f` is `C^⊤`, then `spatialDerivOp f` is `C^⊤`. -/
theorem contDiff_spatialDerivOp {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (spatialDerivOp f) :=
  contDiff_spatialDerivOp_of_succ hf

/-- Position-tangent jet prediction `y_ρ(x)(s) = (qNet x s, D(qNet x)(s))` associated with a
continuous curve network `qNet`. -/
noncomputable def jetPrediction
    (qNet : BoundaryCondition → ℝ → EuclideanSpace ℝ (Fin 2))
    (bc : BoundaryCondition) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (qNet bc s, spatialDerivOp (qNet bc) s)

/-- Definitional unfolding of `EulerElastica.jetPrediction`. -/
theorem jetPrediction_def
    (qNet : BoundaryCondition → ℝ → EuclideanSpace ℝ (Fin 2))
    (bc : BoundaryCondition) (s : ℝ) :
    jetPrediction qNet bc s = (qNet bc s, spatialDerivOp (qNet bc) s) := by rfl

@[simp, grind =]
theorem jetPrediction_apply
    (qNet : BoundaryCondition → ℝ → EuclideanSpace ℝ (Fin 2))
    (bc : BoundaryCondition) (s : ℝ) :
    jetPrediction qNet bc s = (qNet bc s, spatialDerivOp (qNet bc) s) := by rfl

/-- Projection `π_D : ℝ² × ℝ² → ℝ²` extracting the tangent component of a position-tangent
jet pair. -/
def tangentProj (y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  y.2

/-- Definitional unfolding of `EulerElastica.tangentProj`. -/
theorem tangentProj_def (y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    tangentProj y = y.2 := by rfl

@[simp, grind =]
theorem tangentProj_apply (y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    tangentProj y = y.2 := by rfl

/-- The domain `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` of `tangentProj` is
`ℝ`-linearly equivalent to `Fin 4 → ℝ` (and not `Fin 8 → ℝ`), and its codomain
`EuclideanSpace ℝ (Fin 2)` is `ℝ`-linearly equivalent to `Fin 2 → ℝ` (and not `Fin 4 → ℝ`). -/
theorem tangentProj_domain_codomain_dims :
    Nonempty ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] (Fin 4 → ℝ)) ∧
      ¬ Nonempty ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] (Fin 8 → ℝ)) ∧
      Nonempty (EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (Fin 2 → ℝ)) ∧
      ¬ Nonempty (EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (Fin 4 → ℝ)) := by
  refine ⟨⟨nodeComponentEquiv⟩, ?_, ⟨WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)⟩, ?_⟩
  · rintro ⟨e⟩
    have hcard := Fintype.card_congr ((Pi.basisFun ℝ (Fin 4)).indexEquiv
      ((Pi.basisFun ℝ (Fin 8)).map (nodeComponentEquiv.symm.trans e).symm))
    simp at hcard
  · rintro ⟨e⟩
    have hcard := Fintype.card_congr ((Pi.basisFun ℝ (Fin 2)).indexEquiv
      ((Pi.basisFun ℝ (Fin 4)).map ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.trans e).symm))
    simp at hcard

/-- Continuous curve realization `q_ρ^c` built from a `MultNet` taking arc-length coordinate `s`
and the 8 flattened boundary coordinates `BoundaryCondition.equivFin8 bc` in `ℝ⁹`, returning a
planar position in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def multNetCurve {dHidden ℓ : ℕ} (σ : ℝ → ℝ)
    (net : MultNet 9 dHidden 2 ℓ) (bc : BoundaryCondition) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    (net.eval σ (Fin.cons s (BoundaryCondition.equivFin8 bc)))

/-- Definitional unfolding of `EulerElastica.multNetCurve`. -/
theorem multNetCurve_def {dHidden ℓ : ℕ} (σ : ℝ → ℝ) (net : MultNet 9 dHidden 2 ℓ)
    (bc : BoundaryCondition) (s : ℝ) :
    multNetCurve σ net bc s =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        (net.eval σ (Fin.cons s (BoundaryCondition.equivFin8 bc))) := by rfl

/-- Explicit 9-coordinate input vector `(s, q₀₀, q₀₁, q'₀₀, q'₀₁, q_N0, q_N1, q'_N0, q'_N1)` fed
to `multNetCurve`. -/
theorem multNetCurve_input_eq (bc : BoundaryCondition) (s : ℝ) :
    Fin.cons s (BoundaryCondition.equivFin8 bc) =
      ![s, bc.q0 0, bc.q0 1, bc.dq0 0, bc.dq0 1, bc.qN 0, bc.qN 1, bc.dqN 0, bc.dqN 1] := by
  ext i
  fin_cases i <;> simp

/-- If the activation `σ` is `C^k`, then `multNetCurve σ net bc` is `C^k`. -/
theorem contDiff_multNetCurve {dHidden ℓ : ℕ} {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) (net : MultNet 9 dHidden 2 ℓ) (bc : BoundaryCondition) :
    ContDiff ℝ k (multNetCurve σ net bc) := by
  have hin : ContDiff ℝ k (fun s : ℝ ↦
      Fin.cons (α := fun _ ↦ ℝ) s (BoundaryCondition.equivFin8 bc)) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    cases i using Fin.cases with
    | zero => exact contDiff_id
    | succ j => exact contDiff_const
  have hev : ContDiff ℝ k (fun s : ℝ ↦
      net.eval σ (Fin.cons s (BoundaryCondition.equivFin8 bc))) :=
    (net.contDiff_eval hσ).comp hin
  rw [show multNetCurve σ net bc = fun s ↦
      WithLp.toLp 2 (net.eval σ (Fin.cons s (BoundaryCondition.equivFin8 bc))) from
    funext fun s ↦ multNetCurve_def σ net bc s]
  exact (PiLp.contDiff_toLp (p := 2)).comp hev

/-- Every `Real.tanh`-activated `MultNet` curve realization is `C^⊤`. -/
theorem contDiff_multNetCurve_tanh {dHidden ℓ : ℕ} (net : MultNet 9 dHidden 2 ℓ)
    (bc : BoundaryCondition) : ContDiff ℝ ⊤ (multNetCurve Real.tanh net bc) :=
  contDiff_multNetCurve NeuralNetwork.contDiff_tanh net bc

/-- The spatial derivative `spatialDerivOp (multNetCurve Real.tanh net bc)` of every
`Real.tanh`-activated `MultNet` curve realization is `C^⊤`. -/
theorem contDiff_spatialDerivOp_multNetCurve_tanh {dHidden ℓ : ℕ}
    (net : MultNet 9 dHidden 2 ℓ) (bc : BoundaryCondition) :
    ContDiff ℝ ⊤ (spatialDerivOp (multNetCurve Real.tanh net bc)) :=
  contDiff_spatialDerivOp (contDiff_multNetCurve_tanh net bc)

/-- Normality-penalized continuous jet loss over `M` boundary conditions and `N + 1` spatial nodes
`sNodes`. In `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`, Mathlib equips the product
with the `ℓ^∞` sup norm, so the Euclidean `ℝ⁴` squared residual `‖y_ρ(x^i)(s_k) - y_k^i‖₂²` is
written explicitly as `‖·.1 - ·.1‖² + ‖·.2 - ·.2‖²`. When `M = 0`, real division `1 / 0`
totalizes to `0`; zero-loss characterizations require `0 < M`. -/
noncomputable def continuousJetLoss {M N : ℕ} (γ : ℝ) (sNodes : Fin (N + 1) → ℝ)
    (bc : Fin M → BoundaryCondition)
    (target : Fin M → Fin (N + 1) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (predJet : BoundaryCondition → ℝ →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (4 * (M : ℝ) * (N + 1 : ℝ))) *
    ∑ i : Fin M, ∑ k : Fin (N + 1),
      (‖(predJet (bc i) (sNodes k)).1 - (target i k).1‖ ^ 2 +
        ‖(predJet (bc i) (sNodes k)).2 - (target i k).2‖ ^ 2 +
        γ * (‖tangentProj (predJet (bc i) (sNodes k))‖ ^ 2 - 1) ^ 2)

/-- Definitional unfolding of `EulerElastica.continuousJetLoss`. -/
theorem continuousJetLoss_def {M N : ℕ} (γ : ℝ) (sNodes : Fin (N + 1) → ℝ)
    (bc : Fin M → BoundaryCondition)
    (target : Fin M → Fin (N + 1) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (predJet : BoundaryCondition → ℝ →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    continuousJetLoss γ sNodes bc target predJet =
      (1 / (4 * (M : ℝ) * (N + 1 : ℝ))) *
        ∑ i : Fin M, ∑ k : Fin (N + 1),
          (‖(predJet (bc i) (sNodes k)).1 - (target i k).1‖ ^ 2 +
            ‖(predJet (bc i) (sNodes k)).2 - (target i k).2‖ ^ 2 +
            γ * (‖tangentProj (predJet (bc i) (sNodes k))‖ ^ 2 - 1) ^ 2) := by rfl

/-- Specialization of `continuousJetLoss` to the direct continuous curve network prediction
`jetPrediction qNet`. -/
noncomputable def continuousNetLoss {M N : ℕ} (γ : ℝ) (sNodes : Fin (N + 1) → ℝ)
    (bc : Fin M → BoundaryCondition)
    (target : Fin M → Fin (N + 1) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (qNet : BoundaryCondition → ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  continuousJetLoss γ sNodes bc target (jetPrediction qNet)

/-- Definitional unfolding of `EulerElastica.continuousNetLoss`. -/
theorem continuousNetLoss_def {M N : ℕ} (γ : ℝ) (sNodes : Fin (N + 1) → ℝ)
    (bc : Fin M → BoundaryCondition)
    (target : Fin M → Fin (N + 1) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (qNet : BoundaryCondition → ℝ → EuclideanSpace ℝ (Fin 2)) :
    continuousNetLoss γ sNodes bc target qNet =
      continuousJetLoss γ sNodes bc target (jetPrediction qNet) := by rfl

/-- Nonnegativity of `continuousJetLoss` when `0 ≤ γ`. -/
theorem continuousJetLoss_nonneg {M N : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (sNodes : Fin (N + 1) → ℝ) (bc : Fin M → BoundaryCondition)
    (target : Fin M → Fin (N + 1) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (predJet : BoundaryCondition → ℝ →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    0 ≤ continuousJetLoss γ sNodes bc target predJet := by
  rw [continuousJetLoss_def]
  have hfac : 0 ≤ 1 / (4 * (M : ℝ) * (N + 1 : ℝ)) := by positivity
  refine mul_nonneg hfac (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ ?_)
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hγ (sq_nonneg _))

/-- Nonnegativity of `continuousNetLoss` when `0 ≤ γ`. -/
theorem continuousNetLoss_nonneg {M N : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (sNodes : Fin (N + 1) → ℝ) (bc : Fin M → BoundaryCondition)
    (target : Fin M → Fin (N + 1) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (qNet : BoundaryCondition → ℝ → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ continuousNetLoss γ sNodes bc target qNet :=
  continuousJetLoss_nonneg hγ sNodes bc target (jetPrediction qNet)

/-- Monotonicity of `continuousJetLoss` with respect to the penalty weight `γ`. -/
theorem continuousJetLoss_mono {M N : ℕ} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂)
    (sNodes : Fin (N + 1) → ℝ) (bc : Fin M → BoundaryCondition)
    (target : Fin M → Fin (N + 1) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (predJet : BoundaryCondition → ℝ →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    continuousJetLoss γ₁ sNodes bc target predJet ≤
      continuousJetLoss γ₂ sNodes bc target predJet := by
  rw [continuousJetLoss_def, continuousJetLoss_def]
  have hfac : 0 ≤ 1 / (4 * (M : ℝ) * (N + 1 : ℝ)) := by positivity
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun k _ ↦ ?_) hfac
  exact add_le_add_right (mul_le_mul_of_nonneg_right hγ (sq_nonneg _)) _

/-- Monotonicity of `continuousNetLoss` with respect to the penalty weight `γ`. -/
theorem continuousNetLoss_mono {M N : ℕ} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂)
    (sNodes : Fin (N + 1) → ℝ) (bc : Fin M → BoundaryCondition)
    (target : Fin M → Fin (N + 1) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (qNet : BoundaryCondition → ℝ → EuclideanSpace ℝ (Fin 2)) :
    continuousNetLoss γ₁ sNodes bc target qNet ≤
      continuousNetLoss γ₂ sNodes bc target qNet :=
  continuousJetLoss_mono hγ sNodes bc target (jetPrediction qNet)

private lemma norm_sq_sub_one_sq_eq_zero_iff {E : Type*} [SeminormedAddCommGroup E] (v : E) :
    (‖v‖ ^ 2 - 1) ^ 2 = 0 ↔ ‖v‖ = 1 := by
  rw [sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg v], fun h ↦ by rw [h, one_pow]⟩

/-- Zero-loss characterization of `continuousJetLoss` at `γ = 0` for `0 < M`. -/
theorem continuousJetLoss_zero_eq_zero_iff {M N : ℕ} (hM : 0 < M)
    (sNodes : Fin (N + 1) → ℝ) (bc : Fin M → BoundaryCondition)
    (target : Fin M → Fin (N + 1) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (predJet : BoundaryCondition → ℝ →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    continuousJetLoss 0 sNodes bc target predJet = 0 ↔
      ∀ i k, predJet (bc i) (sNodes k) = target i k := by
  have hfac : 1 / (4 * (M : ℝ) * (N + 1 : ℝ)) ≠ 0 := by positivity
  rw [continuousJetLoss_def, mul_eq_zero, or_iff_right hfac,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ by
      simp only [zero_mul, add_zero]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp only [Finset.mem_univ, forall_const, zero_mul, add_zero]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)]
  refine forall_congr' fun k ↦ ?_
  simp only [Finset.mem_univ, forall_const]
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
    norm_eq_zero, norm_eq_zero, sub_eq_zero, sub_eq_zero, Prod.ext_iff]

/-- Zero-loss characterization of `continuousNetLoss` at `γ = 0` for `0 < M`. -/
theorem continuousNetLoss_zero_eq_zero_iff {M N : ℕ} (hM : 0 < M)
    (sNodes : Fin (N + 1) → ℝ) (bc : Fin M → BoundaryCondition)
    (target : Fin M → Fin (N + 1) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (qNet : BoundaryCondition → ℝ → EuclideanSpace ℝ (Fin 2)) :
    continuousNetLoss 0 sNodes bc target qNet = 0 ↔
      ∀ i k, jetPrediction qNet (bc i) (sNodes k) = target i k :=
  continuousJetLoss_zero_eq_zero_iff hM sNodes bc target (jetPrediction qNet)

/-- Zero-loss characterization of `continuousJetLoss` for `0 < M` and `0 < γ`: vanishing of the
loss is equivalent to exact jet matching together with unit tangent norm at every sample and
node. -/
theorem continuousJetLoss_eq_zero_iff {M N : ℕ} {γ : ℝ} (hM : 0 < M) (hγ : 0 < γ)
    (sNodes : Fin (N + 1) → ℝ) (bc : Fin M → BoundaryCondition)
    (target : Fin M → Fin (N + 1) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (predJet : BoundaryCondition → ℝ →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    continuousJetLoss γ sNodes bc target predJet = 0 ↔
      ∀ i k, predJet (bc i) (sNodes k) = target i k ∧
        ‖tangentProj (predJet (bc i) (sNodes k))‖ = 1 := by
  have hfac : 1 / (4 * (M : ℝ) * (N + 1 : ℝ)) ≠ 0 := by positivity
  rw [continuousJetLoss_def, mul_eq_zero, or_iff_right hfac,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
      add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hγ.le (sq_nonneg _))]
  simp only [Finset.mem_univ, forall_const]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hγ.le (sq_nonneg _))]
  refine forall_congr' fun k ↦ ?_
  simp only [Finset.mem_univ, forall_const]
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg hγ.le (sq_nonneg _)),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero, sub_eq_zero,
    Prod.ext_iff, mul_eq_zero, or_iff_right hγ.ne', norm_sq_sub_one_sq_eq_zero_iff]

/-- Zero-loss characterization of `continuousNetLoss` for `0 < M` and `0 < γ`. -/
theorem continuousNetLoss_eq_zero_iff {M N : ℕ} {γ : ℝ} (hM : 0 < M) (hγ : 0 < γ)
    (sNodes : Fin (N + 1) → ℝ) (bc : Fin M → BoundaryCondition)
    (target : Fin M → Fin (N + 1) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (qNet : BoundaryCondition → ℝ → EuclideanSpace ℝ (Fin 2)) :
    continuousNetLoss γ sNodes bc target qNet = 0 ↔
      ∀ i k, jetPrediction qNet (bc i) (sNodes k) = target i k ∧
        ‖spatialDerivOp (qNet (bc i)) (sNodes k)‖ = 1 := by
  simpa only [continuousNetLoss_def, tangentProj_apply, jetPrediction_apply] using
    continuousJetLoss_eq_zero_iff hM hγ sNodes bc target (jetPrediction qNet)

end DirectContinuousNetwork

/-! ### Section 2: Angular Network, Exact Inextensibility, and Gauss–Legendre Reconstruction -/

section AngularNetworkAndQuadrature

/-- Polar angle `θ ∈ (-π, π]` of a planar vector `v ∈ EuclideanSpace ℝ (Fin 2)` measured from
the positive `x`-axis via `Complex.arg ⟨v 0, v 1⟩` (defaulting to `0` at `v = 0`). -/
noncomputable def vecAngle (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg ⟨v 0, v 1⟩

/-- Definitional unfolding of `EulerElastica.vecAngle`. -/
theorem vecAngle_def (v : EuclideanSpace ℝ (Fin 2)) :
    vecAngle v = Complex.arg ⟨v 0, v 1⟩ := by rfl

/-- Every unit planar vector `v` (`‖v‖ = 1`) is recovered exactly by `unitDir (vecAngle v)`. -/
theorem unitDir_vecAngle {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    unitDir (vecAngle v) = v := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hz_sq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith
  have hz_norm : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact one_ne_zero)
  have hcos : Real.cos (vecAngle v) = v 0 := by
    rw [vecAngle_def]; change Real.cos (Complex.arg z) = z.re
    rw [Complex.cos_arg hz_ne, hz_norm, div_one]
  have hsin : Real.sin (vecAngle v) = v 1 := by
    rw [vecAngle_def]; change Real.sin (Complex.arg z) = z.im
    rw [Complex.sin_arg, hz_norm, div_one]
  ext i
  fin_cases i
  · simpa [unitDir_apply_zero] using hcos
  · simpa [unitDir_apply_one] using hsin

/-- On `(-π, π]`, `vecAngle` is a left inverse to `unitDir`. -/
theorem vecAngle_unitDir_of_mem_Ioc {θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    vecAngle (unitDir θ) = θ := by
  rw [vecAngle_def, unitDir_apply_zero, unitDir_apply_one]
  have hz : (⟨Real.cos θ, Real.sin θ⟩ : ℂ) =
      (1 : ℝ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [hz]
  exact Complex.arg_mul_cos_add_sin_mul_I zero_lt_one hθ

/-- Boundary angle extraction `π(bc) = (θ₀, θ_N)` mapping clamped boundary conditions to their
initial and terminal tangent angles. -/
noncomputable def extractBoundaryAngles (bc : BoundaryCondition) : ℝ × ℝ :=
  (vecAngle bc.dq0, vecAngle bc.dqN)

/-- Definitional unfolding of `EulerElastica.extractBoundaryAngles`. -/
theorem extractBoundaryAngles_def (bc : BoundaryCondition) :
    extractBoundaryAngles bc = (vecAngle bc.dq0, vecAngle bc.dqN) := by rfl

@[simp, grind =]
theorem extractBoundaryAngles_apply (bc : BoundaryCondition) :
    extractBoundaryAngles bc = (vecAngle bc.dq0, vecAngle bc.dqN) := by rfl

/-- When `bc.HasUnitTangents`, `extractBoundaryAngles bc` recovers both boundary tangents
`bc.dq0` and `bc.dqN` via `unitDir`. -/
theorem unitDir_extractBoundaryAngles {bc : BoundaryCondition} (hbc : bc.HasUnitTangents) :
    unitDir (extractBoundaryAngles bc).1 = bc.dq0 ∧
      unitDir (extractBoundaryAngles bc).2 = bc.dqN := by
  rw [BoundaryCondition.hasUnitTangents_iff] at hbc
  exact ⟨unitDir_vecAngle hbc.1, unitDir_vecAngle hbc.2⟩

/-- Reconstructed unit tangent field `τ_ρ^c(s) = (cos (θ(s)), sin (θ(s)))`. -/
noncomputable def tauReconstruct (θ : ℝ → ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  unitDir (θ s)

/-- Definitional unfolding of `EulerElastica.tauReconstruct`. -/
theorem tauReconstruct_def (θ : ℝ → ℝ) (s : ℝ) :
    tauReconstruct θ s = unitDir (θ s) := by rfl

@[simp, grind =]
theorem tauReconstruct_apply_zero (θ : ℝ → ℝ) (s : ℝ) :
    tauReconstruct θ s 0 = Real.cos (θ s) := by
  rw [tauReconstruct_def, unitDir_apply_zero]

@[simp, grind =]
theorem tauReconstruct_apply_one (θ : ℝ → ℝ) (s : ℝ) :
    tauReconstruct θ s 1 = Real.sin (θ s) := by
  rw [tauReconstruct_def, unitDir_apply_one]

/-- Exact unit Euclidean norm `‖tauReconstruct θ s‖ = 1` for all `θ` and `s`. -/
@[simp]
theorem norm_tauReconstruct (θ : ℝ → ℝ) (s : ℝ) : ‖tauReconstruct θ s‖ = 1 := by
  rw [tauReconstruct_def, norm_unitDir]

/-- Pointwise vanishing of the squared unit-tangent residual `(‖τ_ρ^c(s)‖² - 1)² = 0`. -/
theorem tauReconstruct_norm_sq_sub_one_sq (θ : ℝ → ℝ) (s : ℝ) :
    (‖tauReconstruct θ s‖ ^ 2 - 1) ^ 2 = 0 := by
  simp

/-- If `θ` is `C^k`, then `tauReconstruct θ` is `C^k`. -/
theorem contDiff_tauReconstruct {k : WithTop ℕ∞} {θ : ℝ → ℝ} (hθ : ContDiff ℝ k θ) :
    ContDiff ℝ k (tauReconstruct θ) := by
  rw [show tauReconstruct θ = fun s ↦ unitDir (θ s) from funext (tauReconstruct_def θ)]
  exact contDiff_unitDir.comp hθ

/-- Exact penalty independence for any angular jet predictor whose second component is
`tauReconstruct (thetaNet bc)`: the loss coincides with its `γ = 0` evaluation for all `γ : ℝ`. -/
theorem continuousJetLoss_tauReconstruct_eq_zero_gamma {M N : ℕ} (γ : ℝ)
    (sNodes : Fin (N + 1) → ℝ) (bc : Fin M → BoundaryCondition)
    (target : Fin M → Fin (N + 1) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (qRec : BoundaryCondition → ℝ → EuclideanSpace ℝ (Fin 2))
    (thetaNet : BoundaryCondition → ℝ → ℝ) :
    continuousJetLoss γ sNodes bc target
        (fun b s ↦ (qRec b s, tauReconstruct (thetaNet b) s)) =
      continuousJetLoss 0 sNodes bc target
        (fun b s ↦ (qRec b s, tauReconstruct (thetaNet b) s)) := by
  rw [continuousJetLoss_def, continuousJetLoss_def]
  simp only [tangentProj_apply, norm_tauReconstruct, one_pow, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]

/-- Exact integral curve reconstruction `q(s) = q₀ + ∫₀ˢ τ(t) dt` from initial position `q₀`
and angle function `θ`. -/
noncomputable def exactCurveReconstruct (q0 : EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ)
    (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  q0 + ∫ t in (0 : ℝ)..s, tauReconstruct θ t

/-- Definitional unfolding of `EulerElastica.exactCurveReconstruct`. -/
theorem exactCurveReconstruct_def (q0 : EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (s : ℝ) :
    exactCurveReconstruct q0 θ s = q0 + ∫ t in (0 : ℝ)..s, tauReconstruct θ t := by rfl

/-- At `s = 0`, `exactCurveReconstruct q0 θ` evaluates to `q0`. -/
@[simp]
theorem exactCurveReconstruct_zero (q0 : EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) :
    exactCurveReconstruct q0 θ 0 = q0 := by
  simp [exactCurveReconstruct_def]

/-- For a continuous angle function `θ`, `exactCurveReconstruct q0 θ` has derivative
`tauReconstruct θ s` everywhere. -/
theorem hasDerivAt_exactCurveReconstruct (q0 : EuclideanSpace ℝ (Fin 2)) {θ : ℝ → ℝ}
    (hθ : Continuous θ) (s : ℝ) :
    HasDerivAt (exactCurveReconstruct q0 θ) (tauReconstruct θ s) s := by
  have htau : Continuous (tauReconstruct θ) := by
    rw [show tauReconstruct θ = fun t ↦ unitDir (θ t) from funext (tauReconstruct_def θ)]
    exact (contDiff_unitDir (n := 0)).continuous.comp hθ
  have hint := intervalIntegral.integral_hasDerivAt_right (htau.intervalIntegrable 0 s)
    (htau.stronglyMeasurableAtFilter volume (𝓝 s)) htau.continuousAt
  rw [show exactCurveReconstruct q0 θ = fun t ↦ q0 + ∫ u in (0 : ℝ)..t, tauReconstruct θ u from
    funext (exactCurveReconstruct_def q0 θ)]
  convert (hasDerivAt_const s q0).add hint using 1
  rw [zero_add]

/-- Pointwise derivative `deriv (exactCurveReconstruct q0 θ) s = tauReconstruct θ s` for
continuous `θ`. -/
theorem deriv_exactCurveReconstruct (q0 : EuclideanSpace ℝ (Fin 2)) {θ : ℝ → ℝ}
    (hθ : Continuous θ) (s : ℝ) :
    deriv (exactCurveReconstruct q0 θ) s = tauReconstruct θ s :=
  (hasDerivAt_exactCurveReconstruct q0 hθ s).deriv

/-- Every `exactCurveReconstruct q0 θ` with continuous `θ` is arc-length inextensible on
`[0, L]`. -/
theorem isInextensibleOn_exactCurveReconstruct (q0 : EuclideanSpace ℝ (Fin 2)) {θ : ℝ → ℝ}
    (hθ : Continuous θ) (L : ℝ) :
    IsInextensibleOn (exactCurveReconstruct q0 θ) L := by
  rw [isInextensibleOn_iff]
  intro s _
  rw [deriv_exactCurveReconstruct q0 hθ s, norm_tauReconstruct]

private noncomputable def antiderivSeries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : FormalMultilinearSeries ℝ ℝ E) : FormalMultilinearSeries ℝ ℝ E
  | 0 => ContinuousMultilinearMap.mkPiRing ℝ (Fin 0) 0
  | m + 1 => ContinuousMultilinearMap.mkPiRing ℝ (Fin (m + 1)) (((m + 1 : ℝ)⁻¹) • p.coeff m)

private lemma antiderivSeries_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : FormalMultilinearSeries ℝ ℝ E) : antiderivSeries p 0 = 0 := by
  ext; simp [antiderivSeries]

private lemma antiderivSeries_coeff_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : FormalMultilinearSeries ℝ ℝ E) (m : ℕ) :
    (antiderivSeries p).coeff (m + 1) = ((m + 1 : ℝ)⁻¹) • p.coeff m := by
  change antiderivSeries p (m + 1) (fun _ ↦ 1) = ((m + 1 : ℝ)⁻¹) • p.coeff m
  simp [antiderivSeries]

private lemma antiderivSeries_derivSeries_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : FormalMultilinearSeries ℝ ℝ E) (m : ℕ) (x : ℝ) :
    (antiderivSeries p).derivSeries m (fun _ ↦ x) 1 = p m (fun _ ↦ x) := by
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_apply,
    FormalMultilinearSeries.derivSeries_coeff_one, antiderivSeries_coeff_succ,
    ← Nat.cast_smul_eq_nsmul ℝ (m + 1), smul_smul, smul_smul, mul_assoc,
    show (((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 1)⁻¹) = 1 by
      push_cast; exact mul_inv_cancel₀ (by positivity), mul_one]

private lemma analyticAt_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G g : ℝ → E} {s₀ : ℝ} (hG : ∀ s, HasDerivAt G (g s) s)
    (hg : AnalyticAt ℝ g s₀) : AnalyticAt ℝ G s₀ := by
  obtain ⟨p, r, hp⟩ := hg
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr₀_pos_real : (0 : ℝ) < (r₀ : ℝ) := ENNReal.coe_pos.mp hr₀_pos
  obtain ⟨C, hC_pos, hC⟩ := p.norm_mul_pow_le_of_lt_radius (hr₀_lt.trans_le hp.r_le)
  have hq_rad : (r₀ : ℝ≥0∞) ≤ (antiderivSeries p).radius := by
    refine (antiderivSeries p).le_radius_of_bound ((r₀ : ℝ) * C) fun n ↦ ?_
    cases n with
    | zero =>
      rw [antiderivSeries_zero p, norm_zero, zero_mul]
      exact mul_nonneg hr₀_pos_real.le hC_pos.le
    | succ m =>
      rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, antiderivSeries_coeff_succ p m,
        norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1),
        ← FormalMultilinearSeries.norm_apply_eq_norm_coef, pow_succ']
      have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]; linarith
      calc
        ((m : ℝ) + 1)⁻¹ * ‖p m‖ * ((r₀ : ℝ) * (r₀ : ℝ) ^ m)
          ≤ 1 * ‖p m‖ * ((r₀ : ℝ) * (r₀ : ℝ) ^ m) := by gcongr
        _ = (r₀ : ℝ) * (‖p m‖ * (r₀ : ℝ) ^ m) := by ring
        _ ≤ (r₀ : ℝ) * C := mul_le_mul_of_nonneg_left (hC m) hr₀_pos_real.le
  have hq_pos : 0 < (antiderivSeries p).radius := hr₀_pos.trans_le hq_rad
  have hH_an : AnalyticAt ℝ (fun s ↦ (antiderivSeries p).sum (s - s₀)) s₀ := by
    have hq0 : AnalyticAt ℝ (antiderivSeries p).sum 0 :=
      ((antiderivSeries p).hasFPowerSeriesOnBall hq_pos).analyticAt_of_mem
        (Metric.mem_eball_self hq_pos)
    have hsub_an : AnalyticAt ℝ (fun x : ℝ ↦ x - s₀) s₀ :=
      (analyticAt_id : AnalyticAt ℝ (fun x : ℝ ↦ x) s₀).sub
        (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ s₀) s₀)
    exact hq0.fun_comp_of_eq hsub_an (sub_self s₀)
  let δ : ℝ := (r₀ : ℝ)
  have hδ : 0 < δ := hr₀_pos_real
  have hG_const : ∀ s ∈ Metric.ball s₀ δ,
      G s - (antiderivSeries p).sum (s - s₀) = G s₀ - (antiderivSeries p).sum (s₀ - s₀) := by
    have hderiv_zero : ∀ s ∈ Metric.ball s₀ δ,
        HasDerivAt (fun t ↦ G t - (antiderivSeries p).sum (t - s₀)) 0 s := by
      intro s hs
      have hs_abs : |s - s₀| < r₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      have hy_edist : ‖s - s₀‖ₑ < (r₀ : ℝ≥0∞) := by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_lt_ofReal_iff hr₀_pos_real]
        exact hs_abs
      have hy_q : ‖s - s₀‖ₑ < (antiderivSeries p).radius := hy_edist.trans_le hq_rad
      have hy_r : s - s₀ ∈ Metric.eball (0 : ℝ) r := by
        rw [Metric.mem_eball, edist_zero_right]
        exact hy_edist.trans hr₀_lt
      have hH_fderiv :
          HasFDerivAt (antiderivSeries p).sum ((antiderivSeries p).derivSeries.sum (s - s₀))
            (s - s₀) :=
        FormalMultilinearSeries.hasFDerivAt_sum hy_q
      have hH_deriv : HasDerivAt ((antiderivSeries p).sum ∘ fun t : ℝ ↦ t - s₀)
          (((antiderivSeries p).derivSeries.sum (s - s₀)) 1) s :=
        hH_fderiv.comp_hasDerivAt s ((hasDerivAt_id s).sub_const s₀)
      have hsum_q : HasSum (fun m ↦ (antiderivSeries p).derivSeries m (fun _ ↦ s - s₀) 1)
          (((antiderivSeries p).derivSeries.sum (s - s₀)) 1) := by
        have hsum0 : s - s₀ ∈ Metric.eball (0 : ℝ) (antiderivSeries p).derivSeries.radius := by
          rw [Metric.mem_eball, edist_zero_right]
          exact hy_q.trans_le (antiderivSeries p).radius_le_radius_derivSeries
        exact ((antiderivSeries p).derivSeries.hasSum hsum0).map
          (ContinuousLinearMap.apply ℝ E (1 : ℝ)).toAddMonoidHom
          (ContinuousLinearMap.apply ℝ E (1 : ℝ)).continuous
      have hsum_p : HasSum (fun m ↦ p m (fun _ ↦ s - s₀)) (g s) := by
        have h := hp.hasSum hy_r
        rwa [add_sub_cancel] at h
      simp_rw [antiderivSeries_derivSeries_apply] at hsum_q
      have hgs : ((antiderivSeries p).derivSeries.sum (s - s₀)) 1 = g s :=
        hsum_q.unique hsum_p
      rw [hgs] at hH_deriv
      have hsub := (hG s).sub hH_deriv
      rwa [sub_self] at hsub
    exact fun s hs ↦ (convex_ball s₀ δ).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hderiv_zero t ht).hasFDerivAt.hasFDerivWithinAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv_zero t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (Metric.isOpen_ball.uniqueDiffWithinAt ht)]
        ext; simp)
      hs (Metric.mem_ball_self hδ)
  have hev : G =ᶠ[𝓝 s₀] fun s ↦ (antiderivSeries p).sum (s - s₀) +
      (G s₀ - (antiderivSeries p).sum (s₀ - s₀)) := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
    show G s = (antiderivSeries p).sum (s - s₀) + (G s₀ - (antiderivSeries p).sum (s₀ - s₀))
    rw [← hG_const s hs]
    abel
  exact (hH_an.add analyticAt_const).congr hev.symm

/-- Smoothness (`C^k` for every `k : WithTop ℕ∞`, including `C^⊤`) of `exactCurveReconstruct`. -/
theorem contDiff_exactCurveReconstruct {k : WithTop ℕ∞} (q0 : EuclideanSpace ℝ (Fin 2))
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ k θ) :
    ContDiff ℝ k (exactCurveReconstruct q0 θ) := by
  have htau_cd : ContDiff ℝ k (tauReconstruct θ) := contDiff_tauReconstruct hθ
  have hd_diff : Differentiable ℝ (exactCurveReconstruct q0 θ) := fun s ↦
    (hasDerivAt_exactCurveReconstruct q0 hθ.continuous s).differentiableAt
  have hderiv_eq : deriv (exactCurveReconstruct q0 θ) = tauReconstruct θ :=
    funext (deriv_exactCurveReconstruct q0 hθ.continuous)
  induction k using WithTop.recTopCoe with
  | top =>
    have htau_an : AnalyticOnNhd ℝ (tauReconstruct θ) Set.univ := fun s _ ↦
      htau_cd.contDiffAt.analyticAt
    have hG_an : AnalyticOnNhd ℝ (exactCurveReconstruct q0 θ) Set.univ := fun s _ ↦
      analyticAt_of_hasDerivAt (hasDerivAt_exactCurveReconstruct q0 hθ.continuous)
        (htau_an s trivial)
    exact hG_an.contDiff
  | coe m =>
    induction m using ENat.recTopCoe with
    | top =>
      rw [contDiff_infty_iff_deriv]
      exact ⟨hd_diff, by rw [hderiv_eq]; exact htau_cd⟩
    | coe n =>
      cases n with
      | zero => exact contDiff_zero.mpr hd_diff.continuous
      | succ n =>
        rw [show (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((n : ℕ∞) : WithTop ℕ∞) + 1 by rfl,
          contDiff_succ_iff_deriv]
        refine ⟨hd_diff, fun h ↦ absurd h (by simp), ?_⟩
        rw [hderiv_eq]
        exact htau_cd.of_le (by exact_mod_cast Nat.le_succ n)

/-- Exact unsigned curvature identity `κ(s) = |θ'(s)|` for `exactCurveReconstruct q0 θ` when
`θ` is `C¹` (in particular when `θ` is `C^⊤`). -/
theorem planarCurvature_exactCurveReconstruct (q0 : EuclideanSpace ℝ (Fin 2)) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ 1 θ) (s : ℝ) :
    EuclideanGeometry.planarCurvature (exactCurveReconstruct q0 θ) s = |deriv θ s| := by
  have hq2 : ContDiff ℝ 2 (exactCurveReconstruct q0 θ) := by
    have hd_diff : Differentiable ℝ (exactCurveReconstruct q0 θ) := fun t ↦
      (hasDerivAt_exactCurveReconstruct q0 hθ.continuous t).differentiableAt
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨hd_diff, fun h ↦ absurd h (by simp), ?_⟩
    rw [show deriv (exactCurveReconstruct q0 θ) = tauReconstruct θ from
      funext (deriv_exactCurveReconstruct q0 hθ.continuous)]
    exact contDiff_tauReconstruct hθ
  have hunit : ∀ᶠ t in 𝓝 s, ‖deriv (exactCurveReconstruct q0 θ) t‖ = 1 :=
    Filter.Eventually.of_forall fun t ↦ by
      rw [deriv_exactCurveReconstruct q0 hθ.continuous t, norm_tauReconstruct]
  rw [planarCurvature_eq_norm_deriv_deriv_of_eventually hq2.contDiffAt hunit,
    show deriv (exactCurveReconstruct q0 θ) = tauReconstruct θ from
      funext (deriv_exactCurveReconstruct q0 hθ.continuous)]
  have htau_deriv : HasDerivAt (tauReconstruct θ)
      (deriv θ s • EuclideanGeometry.rot90 (unitDir (θ s))) s := by
    rw [show tauReconstruct θ = fun t ↦ unitDir (θ t) from funext (tauReconstruct_def θ)]
    exact (hasDerivAt_unitDir (θ s)).scomp s ((hθ.differentiable one_ne_zero) s).hasDerivAt
  rw [htau_deriv.deriv, norm_smul, Real.norm_eq_abs, EuclideanGeometry.norm_rot90, norm_unitDir,
    mul_one]

/-- Exact fundamental-theorem recovery: any `C¹` curve `q` whose derivative satisfies
`q'(s) = tauReconstruct θ s` everywhere equals `exactCurveReconstruct (q 0) θ`. -/
theorem exactCurveReconstruct_eq_of_deriv {q : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ}
    (hq : ContDiff ℝ 1 q) (hderiv : ∀ s, deriv q s = tauReconstruct θ s) :
    ∀ s, exactCurveReconstruct (q 0) θ s = q s := by
  intro s
  have hcont : Continuous (tauReconstruct θ) := by
    have hcont_d : Continuous (deriv q) := hq.continuous_deriv le_rfl
    simpa only [show deriv q = tauReconstruct θ from funext hderiv] using hcont_d
  have hftc : (∫ t in (0 : ℝ)..s, tauReconstruct θ t) = q s - q 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ by rw [← hderiv t]; exact ((hq.differentiable one_ne_zero) t).hasDerivAt)
      (hcont.intervalIntegrable 0 s)
  rw [exactCurveReconstruct_def, hftc, add_sub_cancel]

/-- Composite `3`-point Gauss–Legendre quadrature operator `I_K` partitioning `[0, s]` into `K`
uniform subintervals `[m s / K, (m + 1) s / K]` and applying `gaussLegendreUnitRule 2` on each
panel. -/
noncomputable def compositeGauss3Op (K : ℕ) (g : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ∑ m : Fin K,
    (Quadrature.gaussLegendreUnitRule 2).evalInterval ((m.1 : ℝ) * s / K) (s / K) g

/-- Definitional unfolding of `EulerElastica.compositeGauss3Op`. -/
theorem compositeGauss3Op_def (K : ℕ) (g : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    compositeGauss3Op K g s =
      ∑ m : Fin K,
        (Quadrature.gaussLegendreUnitRule 2).evalInterval ((m.1 : ℝ) * s / K) (s / K) g := by
  rfl

/-- At `s = 0`, `compositeGauss3Op K g` vanishes identically. -/
@[simp]
theorem compositeGauss3Op_zero (K : ℕ) (g : ℝ → EuclideanSpace ℝ (Fin 2)) :
    compositeGauss3Op K g 0 = 0 := by
  simp [compositeGauss3Op_def, Quadrature.UnitRule.evalInterval_apply]

/-- Smoothness (`I_K : C^k → C^k` for every `k : WithTop ℕ∞`, including `k = ⊤`) of the
composite `3`-point Gauss–Legendre operator. -/
theorem contDiff_compositeGauss3Op (K : ℕ) {k : WithTop ℕ∞}
    {g : ℝ → EuclideanSpace ℝ (Fin 2)} (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (compositeGauss3Op K g) := by
  have hcomp_eq : compositeGauss3Op K g = fun s ↦ ∑ m : Fin K, (s * (K : ℝ)⁻¹) •
      ∑ j : Fin 3, (Quadrature.gaussLegendreUnitRule 2).weights j •
        g (((m.1 : ℝ) * (K : ℝ)⁻¹ + (K : ℝ)⁻¹ *
          (Quadrature.gaussLegendreUnitRule 2).nodes j) * s) := by
    refine funext fun s ↦ ?_
    rw [compositeGauss3Op_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Quadrature.UnitRule.evalInterval_apply, div_eq_mul_inv]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    ring
  rw [hcomp_eq]
  have hterm : ∀ m : Fin K, ContDiff ℝ k fun s : ℝ ↦ (s * (K : ℝ)⁻¹) •
      ∑ j : Fin 3, (Quadrature.gaussLegendreUnitRule 2).weights j •
        g (((m.1 : ℝ) * (K : ℝ)⁻¹ + (K : ℝ)⁻¹ *
          (Quadrature.gaussLegendreUnitRule 2).nodes j) * s) := fun m ↦ by
    refine (contDiff_id.mul contDiff_const).smul (ContDiff.sum fun j _ ↦ ?_)
    have haff : ContDiff ℝ k (fun s : ℝ ↦
        ((m.1 : ℝ) * (K : ℝ)⁻¹ + (K : ℝ)⁻¹ *
          (Quadrature.gaussLegendreUnitRule 2).nodes j) * s) :=
      contDiff_const.mul contDiff_id
    exact (hg.comp haff).const_smul _
  exact ContDiff.sum fun m _ ↦ hterm m

private lemma evalInterval_poly_basis {n d : ℕ} {Q : Quadrature.UnitRule n}
    (hQ : Q.IsExactOfDegree d) (t₀ dt : ℝ) (p : ℝ[X]) (hp : p.natDegree ≤ d)
    (e : EuclideanSpace ℝ (Fin 2)) :
    Q.evalInterval t₀ dt (fun t ↦ p.eval t • e) = ∫ t in t₀..(t₀ + dt), p.eval t • e := by
  have hp_fun : (fun t : ℝ ↦ p.eval t) =
      fun t ↦ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * t ^ k := by
    ext t
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp [Polynomial.eval_finsetSum]
  have hpoly_cont : Continuous fun t : ℝ ↦ p.eval t := by
    rw [hp_fun]
    fun_prop
  have h1 : Q.evalInterval t₀ dt (fun t ↦ p.eval t • e) =
      (Q.evalInterval t₀ dt (fun t ↦ p.eval t)) • e := by
    rw [Quadrature.UnitRule.evalInterval_apply, Quadrature.UnitRule.evalInterval_apply]
    simp_rw [smul_smul]
    rw [← Finset.sum_smul, smul_smul]
    simp only [smul_eq_mul]
  have h1' : Q.evalInterval t₀ dt (fun t ↦ p.eval t • e) =
      (∫ t in t₀..(t₀ + dt), p.eval t) • e := by
    rw [h1, hQ.evalInterval_poly t₀ dt hp]
  rw [h1', ← intervalIntegral.integral_smul_const]

/-- Polynomial exactness of degree `≤ 5`: for `1 ≤ K`, `compositeGauss3Op K` integrates every
`ℝ²`-valued polynomial of component degree at most `5` exactly on `[0, s]`. -/
theorem compositeGauss3Op_eq_integral_of_poly {K : ℕ} (hK : 1 ≤ K) {p0 p1 : ℝ[X]}
    (hp0 : p0.natDegree ≤ 5) (hp1 : p1.natDegree ≤ 5) (s : ℝ) :
    compositeGauss3Op K (fun t ↦
      p0.eval t • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        p1.eval t • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) s =
      ∫ t in (0 : ℝ)..s,
        p0.eval t • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
          p1.eval t • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
  have hQ : (Quadrature.gaussLegendreUnitRule 2).IsExactOfDegree 5 :=
    Quadrature.isExactOfDegree_gaussLegendreUnitRule 2
  have hp_cont : ∀ p : ℝ[X], Continuous fun t : ℝ ↦ p.eval t := fun p ↦ by
    have hp_fun : (fun t : ℝ ↦ p.eval t) =
        fun t ↦ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * t ^ k := by
      ext t
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
      simp [Polynomial.eval_finsetSum]
    rw [hp_fun]
    fun_prop
  let g0 : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ p0.eval t • EuclideanSpace.single 0 1
  let g1 : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ p1.eval t • EuclideanSpace.single 1 1
  change compositeGauss3Op K (fun t ↦ g0 t + g1 t) s = ∫ t in (0 : ℝ)..s, (g0 t + g1 t)
  have hg0_cont : Continuous g0 := (hp_cont p0).smul continuous_const
  have hg1_cont : Continuous g1 := (hp_cont p1).smul continuous_const
  have hpanel : ∀ m : ℕ,
      (Quadrature.gaussLegendreUnitRule 2).evalInterval ((m : ℝ) * s / K) (s / K)
          (fun t ↦ g0 t + g1 t) =
        ∫ t in ((m : ℝ) * s / K)..(((m + 1 : ℕ) : ℝ) * s / K), (g0 t + g1 t) := by
    intro m
    rw [Quadrature.UnitRule.evalInterval_add, evalInterval_poly_basis hQ _ _ p0 hp0,
      evalInterval_poly_basis hQ _ _ p1 hp1,
      ← intervalIntegral.integral_add (hg0_cont.intervalIntegrable _ _)
        (hg1_cont.intervalIntegrable _ _)]
    have hadd : (m : ℝ) * s / K + s / K = (((m + 1 : ℕ) : ℝ) * s / K) := by
      push_cast; ring
    rw [hadd]
  let a : ℕ → ℝ := fun m ↦ (m : ℝ) * s / K
  rw [compositeGauss3Op_def]
  simp_rw [hpanel]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ ∫ t in a m..a (m + 1), (g0 t + g1 t)) K,
    intervalIntegral.sum_integral_adjacent_intervals (f := fun t ↦ g0 t + g1 t) fun m _ ↦
      (hg0_cont.add hg1_cont).intervalIntegrable _ _]
  have ha0 : a 0 = 0 := by simp [a]
  have haK : a K = s := by
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hK)
    exact mul_div_cancel_left₀ s hK0
  rw [ha0, haK]

/-- **Sixth-order uniform composite quadrature error bound**: for `1 ≤ K`, `0 < L`, and a `C⁶`
curve `g : ℝ → EuclideanSpace ℝ (Fin 2)` on `[0, L]` with `‖g⁽⁶⁾‖ ≤ M6` on `[0, L]`, the
composite `3`-point Gauss–Legendre error satisfies
`‖(∫ t in 0..s, g t) - compositeGauss3Op K g s‖ ≤ (1 / 360) * M6 * L * (L / K) ^ 6`
uniformly for all `s ∈ [0, L]`. -/
theorem norm_integral_sub_compositeGauss3Op_le {K : ℕ} (hK : 1 ≤ K) {L M6 : ℝ} (hL : 0 < L)
    {g : ℝ → EuclideanSpace ℝ (Fin 2)} (hg : ContDiffOn ℝ 6 g (Set.Icc 0 L))
    (hM6 : ∀ t ∈ Set.Icc 0 L, ‖iteratedDerivWithin 6 g (Set.Icc 0 L) t‖ ≤ M6)
    {s : ℝ} (hs : s ∈ Set.Icc 0 L) :
    ‖(∫ t in (0 : ℝ)..s, g t) - compositeGauss3Op K g s‖ ≤
      (1 / 360 : ℝ) * M6 * L * (L / K) ^ 6 := by
  have hM6_nonneg : 0 ≤ M6 :=
    (norm_nonneg _).trans (hM6 0 (Set.left_mem_Icc.mpr hL.le))
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [intervalIntegral.integral_same, compositeGauss3Op_zero, sub_self, norm_zero]
    positivity
  · let dt : ℝ := s / K
    have hdt : 0 < dt := div_pos hs_pos hK_pos
    have hdt_le : dt ≤ L / K := div_le_div_of_nonneg_right hs.2 hK_pos.le
    let a : ℕ → ℝ := fun m ↦ (m : ℝ) * s / K
    have ha_step : ∀ m : ℕ, a m + dt = a (m + 1) := fun m ↦ by
      simp only [a, dt]; push_cast; ring
    have hsub_panel : ∀ m : Fin K, Set.Icc (a m.1) (a m.1 + dt) ⊆ Set.Icc 0 L := by
      intro m t ht
      refine ⟨le_trans (by positivity) ht.1, ht.2.trans ?_⟩
      rw [ha_step]
      have hm1 : ((m.1 + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast m.2
      calc
        ((m.1 + 1 : ℕ) : ℝ) * s / K ≤ K * s / K := by
          gcongr
        _ = s := mul_div_cancel_left₀ s hK_pos.ne'
        _ ≤ L := hs.2
    have hpanel_bound : ∀ m : Fin K,
        ‖(∫ t in (a m.1)..(a m.1 + dt), g t) -
          (Quadrature.gaussLegendreUnitRule 2).evalInterval (a m.1) dt g‖ ≤
          (1 / 360 : ℝ) * M6 * dt ^ 7 := by
      intro m
      have hsub := hsub_panel m
      have hg_panel : ContDiffOn ℝ ((5 + 1 : ℕ) : WithTop ℕ∞) g (Set.Icc (a m.1) (a m.1 + dt)) :=
        hg.mono hsub
      have hB_panel : ∀ t ∈ Set.Icc (a m.1) (a m.1 + dt),
          ‖iteratedDerivWithin 6 g (Set.Icc (a m.1) (a m.1 + dt)) t‖ ≤ M6 := by
        intro t ht
        have heq : iteratedDerivWithin 6 g (Set.Icc (a m.1) (a m.1 + dt)) t =
            iteratedDerivWithin 6 g (Set.Icc 0 L) t := by
          exact congrArg (fun f ↦ f (fun _ ↦ 1))
            (iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc (by linarith))
              (uniqueDiffOn_Icc hL) hg ht)
        rw [heq]
        exact hM6 t (hsub ht)
      have hquad :=
        Quadrature.UnitRule.norm_integral_sub_evalInterval_le_of_contDiff
          (Quadrature.isInUnitInterval_gaussLegendreUnitRule 2)
          (Quadrature.isExactOfDegree_gaussLegendreUnitRule 2) hdt hg_panel hB_panel
      have hfac6 : ((5 + 1 : ℕ).factorial : ℝ) = 720 := by norm_num
      rw [Quadrature.weightNorm_gaussLegendreUnitRule 2, hfac6] at hquad
      simpa only [show (1 + 1 : ℝ) * M6 / 720 * dt ^ (5 + 2) =
        (1 / 360 : ℝ) * M6 * dt ^ 7 by ring] using hquad
    have hint_split : (∫ t in (0 : ℝ)..s, g t) =
        ∑ m : Fin K, ∫ t in (a m.1)..(a m.1 + dt), g t := by
      have ha0 : a 0 = 0 := by simp [a]
      have haK : a K = s := by simp [a, mul_div_cancel_left₀ s hK_pos.ne']
      rw [← ha0, ← haK, ← intervalIntegral.sum_integral_adjacent_intervals (f := g)
        (fun m hm ↦ (hg.continuousOn.mono ?_).intervalIntegrable_of_Icc (by
          dsimp only [a]; gcongr; linarith))]
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [ha_step]
      · intro t ht
        have hm1 : (m + 1 : ℕ) ≤ K := hm
        refine ⟨le_trans (by dsimp only [a]; positivity) ht.1, ht.2.trans ?_⟩
        calc
          a (m + 1) ≤ (K : ℝ) * s / K := by
            dsimp only [a]; gcongr
          _ = s := mul_div_cancel_left₀ s hK_pos.ne'
          _ ≤ L := hs.2
    rw [hint_split, compositeGauss3Op_def, ← Finset.sum_sub_distrib]
    calc
      ‖∑ m : Fin K, ((∫ t in (a m.1)..(a m.1 + dt), g t) -
          (Quadrature.gaussLegendreUnitRule 2).evalInterval (a m.1) dt g)‖
        ≤ ∑ m : Fin K, ‖(∫ t in (a m.1)..(a m.1 + dt), g t) -
            (Quadrature.gaussLegendreUnitRule 2).evalInterval (a m.1) dt g‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m : Fin K, (1 / 360 : ℝ) * M6 * dt ^ 7 :=
          Finset.sum_le_sum fun m _ ↦ hpanel_bound m
      _ = (K : ℝ) * ((1 / 360 : ℝ) * M6 * dt ^ 7) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (1 / 360 : ℝ) * M6 * s * dt ^ 6 := by
          simp only [dt]
          field_simp [hK_pos.ne']
      _ ≤ (1 / 360 : ℝ) * M6 * L * (L / K) ^ 6 := by
          gcongr
          exact hs.2

/-- Composite `3`-point Gauss–Legendre curve reconstruction `q_ρ^c(s) = q₀ + I_K(τ_ρ^c)(s)`. -/
noncomputable def quadCurveReconstruct (K : ℕ) (q0 : EuclideanSpace ℝ (Fin 2))
    (θ : ℝ → ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  q0 + compositeGauss3Op K (tauReconstruct θ) s

/-- Definitional unfolding of `EulerElastica.quadCurveReconstruct`. -/
theorem quadCurveReconstruct_def (K : ℕ) (q0 : EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (s : ℝ) :
    quadCurveReconstruct K q0 θ s = q0 + compositeGauss3Op K (tauReconstruct θ) s := by rfl

/-- Exact left-endpoint boundary imposition: `quadCurveReconstruct K q0 θ 0 = q0`. -/
@[simp]
theorem quadCurveReconstruct_zero (K : ℕ) (q0 : EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) :
    quadCurveReconstruct K q0 θ 0 = q0 := by
  simp [quadCurveReconstruct_def]

/-- If `θ` is `C^k` (`k : WithTop ℕ∞`, including `k = ⊤`), then `quadCurveReconstruct K q0 θ` is
`C^k`. -/
theorem contDiff_quadCurveReconstruct (K : ℕ) (q0 : EuclideanSpace ℝ (Fin 2))
    {k : WithTop ℕ∞} {θ : ℝ → ℝ} (hθ : ContDiff ℝ k θ) :
    ContDiff ℝ k (quadCurveReconstruct K q0 θ) := by
  rw [show quadCurveReconstruct K q0 θ =
      fun s ↦ q0 + compositeGauss3Op K (tauReconstruct θ) s from
    funext (quadCurveReconstruct_def K q0 θ)]
  exact contDiff_const.add (contDiff_compositeGauss3Op K (contDiff_tauReconstruct hθ))

/-- Witness confirming that `quadCurveReconstruct` imposes position boundary conditions only at the
left node `s = 0`: for `θ ≡ 0`, `q₀ = 0`, `q_N = 0`, `L = 1`, `K = 1`, the right endpoint
evaluates to `unitDir 0 ≠ 0`. -/
theorem exists_quadCurveReconstruct_right_ne :
    ∃ (K : ℕ) (q0 qN : EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (L : ℝ),
      1 ≤ K ∧ 0 < L ∧ quadCurveReconstruct K q0 θ 0 = q0 ∧
        quadCurveReconstruct K q0 θ L ≠ qN := by
  refine ⟨1, 0, 0, fun _ ↦ 0, 1, le_rfl, zero_lt_one, quadCurveReconstruct_zero 1 0 _, ?_⟩
  rw [quadCurveReconstruct_def, compositeGauss3Op_def, zero_add]
  have hsum : (∑ m : Fin 1, (Quadrature.gaussLegendreUnitRule 2).evalInterval
      ((m.1 : ℝ) * 1 / ((1 : ℕ) : ℝ)) (1 / ((1 : ℕ) : ℝ))
        (tauReconstruct fun _ ↦ 0)) = unitDir 0 := by
    rw [Fin.sum_univ_one, Quadrature.UnitRule.evalInterval_apply]
    simp only [Nat.cast_one, div_one, one_smul, tauReconstruct_def]
    rw [← Finset.sum_smul,
      (Quadrature.isExactOfDegree_gaussLegendreUnitRule 2).sum_weights, one_smul]
  rw [hsum]
  intro h0
  have hn := norm_unitDir 0
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

/-- Sixth-order uniform reconstruction error bound between `exactCurveReconstruct` and
`quadCurveReconstruct` on `[0, L]` when `‖(tauReconstruct θ)⁽⁶⁾‖ ≤ M6` on `[0, L]`. -/
theorem norm_exactCurveReconstruct_sub_quadCurveReconstruct_le {K : ℕ} (hK : 1 ≤ K)
    {L M6 : ℝ} (hL : 0 < L) (q0 : EuclideanSpace ℝ (Fin 2)) {θ : ℝ → ℝ}
    (hθ : ContDiffOn ℝ 6 (tauReconstruct θ) (Set.Icc 0 L))
    (hM6 : ∀ t ∈ Set.Icc 0 L,
      ‖iteratedDerivWithin 6 (tauReconstruct θ) (Set.Icc 0 L) t‖ ≤ M6)
    {s : ℝ} (hs : s ∈ Set.Icc 0 L) :
    ‖exactCurveReconstruct q0 θ s - quadCurveReconstruct K q0 θ s‖ ≤
      (1 / 360 : ℝ) * M6 * L * (L / K) ^ 6 := by
  rw [exactCurveReconstruct_def, quadCurveReconstruct_def, add_sub_add_left_eq_sub]
  exact norm_integral_sub_compositeGauss3Op_le hK hL hθ hM6 hs

/-- Global `C⁶` specialization of `norm_exactCurveReconstruct_sub_quadCurveReconstruct_le` using
unrestricted `iteratedDeriv 6 (tauReconstruct θ)`. -/
theorem norm_exactCurveReconstruct_sub_quadCurveReconstruct_le_of_contDiff {K : ℕ} (hK : 1 ≤ K)
    {L M6 : ℝ} (hL : 0 < L) (q0 : EuclideanSpace ℝ (Fin 2)) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ 6 θ)
    (hM6 : ∀ t ∈ Set.Icc 0 L, ‖iteratedDeriv 6 (tauReconstruct θ) t‖ ≤ M6)
    {s : ℝ} (hs : s ∈ Set.Icc 0 L) :
    ‖exactCurveReconstruct q0 θ s - quadCurveReconstruct K q0 θ s‖ ≤
      (1 / 360 : ℝ) * M6 * L * (L / K) ^ 6 := by
  have htau : ContDiff ℝ 6 (tauReconstruct θ) := contDiff_tauReconstruct hθ
  refine norm_exactCurveReconstruct_sub_quadCurveReconstruct_le hK hL q0 htau.contDiffOn ?_ hs
  intro t ht
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL) htau.contDiffAt ht]
  exact hM6 t ht

/-- Angular continuous network jet prediction `y_ρ(x)(s) = (q_ρ^c(x)(s), τ_ρ^c(x)(s))`. -/
noncomputable def thetaJetPrediction (K : ℕ) (thetaNet : BoundaryCondition → ℝ → ℝ)
    (bc : BoundaryCondition) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (quadCurveReconstruct K bc.q0 (thetaNet bc) s, tauReconstruct (thetaNet bc) s)

/-- Definitional unfolding of `EulerElastica.thetaJetPrediction`. -/
theorem thetaJetPrediction_def (K : ℕ) (thetaNet : BoundaryCondition → ℝ → ℝ)
    (bc : BoundaryCondition) (s : ℝ) :
    thetaJetPrediction K thetaNet bc s =
      (quadCurveReconstruct K bc.q0 (thetaNet bc) s, tauReconstruct (thetaNet bc) s) := by rfl

@[simp, grind =]
theorem thetaJetPrediction_apply (K : ℕ) (thetaNet : BoundaryCondition → ℝ → ℝ)
    (bc : BoundaryCondition) (s : ℝ) :
    thetaJetPrediction K thetaNet bc s =
      (quadCurveReconstruct K bc.q0 (thetaNet bc) s, tauReconstruct (thetaNet bc) s) := by rfl

/-- Penalty independence (`γ = 0` reduction) for `thetaJetPrediction` under `continuousJetLoss`. -/
theorem continuousJetLoss_thetaJetPrediction_eq_zero_gamma {M N : ℕ} (K : ℕ) (γ : ℝ)
    (sNodes : Fin (N + 1) → ℝ) (bc : Fin M → BoundaryCondition)
    (target : Fin M → Fin (N + 1) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (thetaNet : BoundaryCondition → ℝ → ℝ) :
    continuousJetLoss γ sNodes bc target (thetaJetPrediction K thetaNet) =
      continuousJetLoss 0 sNodes bc target (thetaJetPrediction K thetaNet) := by
  rw [show thetaJetPrediction K thetaNet = fun b s ↦
      (quadCurveReconstruct K b.q0 (thetaNet b) s, tauReconstruct (thetaNet b) s) from
    funext₂ fun b s ↦ thetaJetPrediction_def K thetaNet b s]
  exact continuousJetLoss_tauReconstruct_eq_zero_gamma γ sNodes bc target
    (fun b s ↦ quadCurveReconstruct K b.q0 (thetaNet b) s) thetaNet

end AngularNetworkAndQuadrature

/-! ### Section 3: Angular Boundary-Condition Parameterizations and Gaussian Decay -/

section AngularBoundaryParameterizations

/-- Unconstrained angular parameterization `θ̂_ρ^c(x)(s) = f_ρ(s, θ₀, θ_N)`. -/
def thetaNoBC (f : ℝ × ℝ × ℝ → ℝ) (θ0 θN s : ℝ) : ℝ :=
  f (s, θ0, θN)

/-- Definitional unfolding of `EulerElastica.thetaNoBC`. -/
theorem thetaNoBC_def (f : ℝ × ℝ × ℝ → ℝ) (θ0 θN s : ℝ) :
    thetaNoBC f θ0 θN s = f (s, θ0, θN) := by rfl

@[simp, grind =]
theorem thetaNoBC_apply (f : ℝ × ℝ × ℝ → ℝ) (θ0 θN s : ℝ) :
    thetaNoBC f θ0 θN s = f (s, θ0, θN) := by rfl

/-- Boundary-enforced angular parameterization:
`f(s, θ₀, θ_N) + (θ₀ - f(0, θ₀, θ_N)) e^{-100 s²} + (θ_N - f(L, θ₀, θ_N)) e^{-100 (s - L)²}`. -/
noncomputable def thetaWithBC (L : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (θ0 θN s : ℝ) : ℝ :=
  f (s, θ0, θN) + (θ0 - f (0, θ0, θN)) * Real.exp (-100 * s ^ 2) +
    (θN - f (L, θ0, θN)) * Real.exp (-100 * (s - L) ^ 2)

/-- Definitional unfolding of `EulerElastica.thetaWithBC`. -/
theorem thetaWithBC_def (L : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (θ0 θN s : ℝ) :
    thetaWithBC L f θ0 θN s =
      f (s, θ0, θN) + (θ0 - f (0, θ0, θN)) * Real.exp (-100 * s ^ 2) +
        (θN - f (L, θ0, θN)) * Real.exp (-100 * (s - L) ^ 2) := by rfl

@[simp, grind =]
theorem thetaWithBC_apply (L : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (θ0 θN s : ℝ) :
    thetaWithBC L f θ0 θN s =
      f (s, θ0, θN) + (θ0 - f (0, θ0, θN)) * Real.exp (-100 * s ^ 2) +
        (θN - f (L, θ0, θN)) * Real.exp (-100 * (s - L) ^ 2) := by rfl

/-- Smoothness (`C^k`) of `thetaNoBC` when `f : ℝ × ℝ × ℝ → ℝ` is `C^k`. -/
theorem contDiff_thetaNoBC {k : WithTop ℕ∞} {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ k f)
    (θ0 θN : ℝ) : ContDiff ℝ k (thetaNoBC f θ0 θN) := by
  rw [show thetaNoBC f θ0 θN = fun s ↦ f (s, θ0, θN) from funext (thetaNoBC_def f θ0 θN)]
  exact hf.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))

/-- Smoothness (`C^k`) of `thetaWithBC` when `f : ℝ × ℝ × ℝ → ℝ` is `C^k`. -/
theorem contDiff_thetaWithBC (L : ℝ) {k : WithTop ℕ∞} {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ k f) (θ0 θN : ℝ) : ContDiff ℝ k (thetaWithBC L f θ0 θN) := by
  rw [show thetaWithBC L f θ0 θN = fun s ↦
      f (s, θ0, θN) + (θ0 - f (0, θ0, θN)) * Real.exp (-100 * s ^ 2) +
        (θN - f (L, θ0, θN)) * Real.exp (-100 * (s - L) ^ 2) from
    funext (thetaWithBC_def L f θ0 θN)]
  have hf_s : ContDiff ℝ k fun s : ℝ ↦ f (s, θ0, θN) :=
    hf.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
  have hexp0 : ContDiff ℝ k fun s : ℝ ↦ Real.exp (-100 * s ^ 2) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2))
  have hexpL : ContDiff ℝ k fun s : ℝ ↦ Real.exp (-100 * (s - L) ^ 2) :=
    Real.contDiff_exp.comp (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
  exact (hf_s.add (contDiff_const.mul hexp0)).add (contDiff_const.mul hexpL)

/-- Expressivity invariance: whenever `f` already satisfies the angular boundary values
`f (0, θ₀, θ_N) = θ₀` and `f (L, θ₀, θ_N) = θ_N`, `thetaWithBC L f θ₀ θ_N` coincides identically
with `thetaNoBC f θ₀ θ_N` on all of `ℝ`. -/
theorem thetaWithBC_eq_thetaNoBC_of_eq (L : ℝ) (f : ℝ × ℝ × ℝ → ℝ) {θ0 θN : ℝ}
    (h0 : f (0, θ0, θN) = θ0) (hL : f (L, θ0, θN) = θN) :
    thetaWithBC L f θ0 θN = thetaNoBC f θ0 θN := by
  ext s
  simp [h0, hL]

/-- Exact left-endpoint angular residual of `thetaWithBC` at `s = 0`. -/
theorem thetaWithBC_zero_sub (L : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (θ0 θN : ℝ) :
    thetaWithBC L f θ0 θN 0 - θ0 = (θN - f (L, θ0, θN)) * Real.exp (-100 * L ^ 2) := by
  simp only [thetaWithBC_apply]
  norm_num

/-- Exact right-endpoint angular residual of `thetaWithBC` at `s = L`. -/
theorem thetaWithBC_length_sub (L : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (θ0 θN : ℝ) :
    thetaWithBC L f θ0 θN L - θN = (θ0 - f (0, θ0, θN)) * Real.exp (-100 * L ^ 2) := by
  simp only [thetaWithBC_apply, sub_self]
  norm_num
  ring_nf

/-- Tangent-vector boundary error bound at `s = 0` for `thetaWithBC`. -/
theorem norm_tauReconstruct_thetaWithBC_zero_sub_le (L : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (θ0 θN : ℝ) :
    ‖tauReconstruct (thetaWithBC L f θ0 θN) 0 - unitDir θ0‖ ≤
      |θN - f (L, θ0, θN)| * Real.exp (-100 * L ^ 2) := by
  rw [tauReconstruct_def]
  refine (norm_unitDir_sub_unitDir_le (thetaWithBC L f θ0 θN 0) θ0).trans ?_
  rw [thetaWithBC_zero_sub, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Tangent-vector boundary error bound at `s = L` for `thetaWithBC`. -/
theorem norm_tauReconstruct_thetaWithBC_length_sub_le (L : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (θ0 θN : ℝ) :
    ‖tauReconstruct (thetaWithBC L f θ0 θN) L - unitDir θN‖ ≤
      |θ0 - f (0, θ0, θN)| * Real.exp (-100 * L ^ 2) := by
  rw [tauReconstruct_def]
  refine (norm_unitDir_sub_unitDir_le (thetaWithBC L f θ0 θN L) θN).trans ?_
  rw [thetaWithBC_length_sub, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Scalar output realization `(s, θ₀, θ_N) ↦ net.eval σ ![s, θ₀, θ_N] 0` of a
`MultNet 3 dHidden 1 ℓ` used as the angular backbone `f_ρ : ℝ³ → ℝ`. -/
def multNetAngleEval {dHidden ℓ : ℕ} (σ : ℝ → ℝ) (net : MultNet 3 dHidden 1 ℓ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  net.eval σ ![p.1, p.2.1, p.2.2] 0

/-- Definitional unfolding of `EulerElastica.multNetAngleEval`. -/
theorem multNetAngleEval_def {dHidden ℓ : ℕ} (σ : ℝ → ℝ) (net : MultNet 3 dHidden 1 ℓ)
    (p : ℝ × ℝ × ℝ) :
    multNetAngleEval σ net p = net.eval σ ![p.1, p.2.1, p.2.2] 0 := by rfl

@[simp, grind =]
theorem multNetAngleEval_apply {dHidden ℓ : ℕ} (σ : ℝ → ℝ) (net : MultNet 3 dHidden 1 ℓ)
    (p : ℝ × ℝ × ℝ) :
    multNetAngleEval σ net p = net.eval σ ![p.1, p.2.1, p.2.2] 0 := by rfl

/-- If `σ` is `C^k`, then `multNetAngleEval σ net` is `C^k` on `ℝ × ℝ × ℝ`. -/
theorem contDiff_multNetAngleEval {dHidden ℓ : ℕ} {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) (net : MultNet 3 dHidden 1 ℓ) :
    ContDiff ℝ k (multNetAngleEval σ net) := by
  have hin : ContDiff ℝ k (fun p : ℝ × ℝ × ℝ ↦ ![p.1, p.2.1, p.2.2]) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_fst.comp contDiff_snd
    · exact contDiff_snd.comp contDiff_snd
  rw [show multNetAngleEval σ net = fun p ↦ net.eval σ ![p.1, p.2.1, p.2.2] 0 from
    funext (multNetAngleEval_def σ net)]
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp ((net.contDiff_eval hσ).comp hin)

/-- Unconstrained `MultNet` angular parameterization `θ_ρ^c = θ̂_ρ^c ∘ π` using `thetaNoBC`. -/
noncomputable def multNetThetaNoBC {dHidden ℓ : ℕ} (σ : ℝ → ℝ)
    (net : MultNet 3 dHidden 1 ℓ) (bc : BoundaryCondition) (s : ℝ) : ℝ :=
  thetaNoBC (multNetAngleEval σ net)
    (extractBoundaryAngles bc).1 (extractBoundaryAngles bc).2 s

/-- Definitional unfolding of `EulerElastica.multNetThetaNoBC`. -/
theorem multNetThetaNoBC_def {dHidden ℓ : ℕ} (σ : ℝ → ℝ) (net : MultNet 3 dHidden 1 ℓ)
    (bc : BoundaryCondition) (s : ℝ) :
    multNetThetaNoBC σ net bc s =
      thetaNoBC (multNetAngleEval σ net)
        (extractBoundaryAngles bc).1 (extractBoundaryAngles bc).2 s := by rfl

/-- Boundary-enforced `MultNet` angular parameterization `θ_ρ^c = θ̂_ρ^c ∘ π` using
`thetaWithBC`. -/
noncomputable def multNetThetaWithBC {dHidden ℓ : ℕ} (L : ℝ) (σ : ℝ → ℝ)
    (net : MultNet 3 dHidden 1 ℓ) (bc : BoundaryCondition) (s : ℝ) : ℝ :=
  thetaWithBC L (multNetAngleEval σ net)
    (extractBoundaryAngles bc).1 (extractBoundaryAngles bc).2 s

/-- Definitional unfolding of `EulerElastica.multNetThetaWithBC`. -/
theorem multNetThetaWithBC_def {dHidden ℓ : ℕ} (L : ℝ) (σ : ℝ → ℝ)
    (net : MultNet 3 dHidden 1 ℓ) (bc : BoundaryCondition) (s : ℝ) :
    multNetThetaWithBC L σ net bc s =
      thetaWithBC L (multNetAngleEval σ net)
        (extractBoundaryAngles bc).1 (extractBoundaryAngles bc).2 s := by rfl

/-- Smoothness (`C^k`) of `multNetThetaNoBC σ net bc` whenever `σ` is `C^k`. -/
theorem contDiff_multNetThetaNoBC {dHidden ℓ : ℕ} {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) (net : MultNet 3 dHidden 1 ℓ) (bc : BoundaryCondition) :
    ContDiff ℝ k (multNetThetaNoBC σ net bc) :=
  contDiff_thetaNoBC (contDiff_multNetAngleEval hσ net) _ _

/-- Smoothness (`C^⊤`) of `multNetThetaNoBC Real.tanh net bc`. -/
theorem contDiff_multNetThetaNoBC_tanh {dHidden ℓ : ℕ} (net : MultNet 3 dHidden 1 ℓ)
    (bc : BoundaryCondition) :
    ContDiff ℝ ⊤ (multNetThetaNoBC Real.tanh net bc) :=
  contDiff_multNetThetaNoBC NeuralNetwork.contDiff_tanh net bc

/-- Smoothness (`C^k`) of `multNetThetaWithBC L σ net bc` whenever `σ` is `C^k`. -/
theorem contDiff_multNetThetaWithBC (L : ℝ) {dHidden ℓ : ℕ} {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) (net : MultNet 3 dHidden 1 ℓ) (bc : BoundaryCondition) :
    ContDiff ℝ k (multNetThetaWithBC L σ net bc) :=
  contDiff_thetaWithBC L (contDiff_multNetAngleEval hσ net) _ _

/-- Smoothness (`C^⊤`) of `multNetThetaWithBC L Real.tanh net bc`. -/
theorem contDiff_multNetThetaWithBC_tanh (L : ℝ) {dHidden ℓ : ℕ} (net : MultNet 3 dHidden 1 ℓ)
    (bc : BoundaryCondition) :
    ContDiff ℝ ⊤ (multNetThetaWithBC L Real.tanh net bc) :=
  contDiff_multNetThetaWithBC L NeuralNetwork.contDiff_tanh net bc

/-- Gaussian decay below `2⁻ⁿ` for every `n ≤ 1000` at the beam length `L = 33 / 10` (`3.3`):
`exp(-100 * (33 / 10)²) = exp(-1089) < 2⁻ⁿ`. -/
theorem exp_neg_100_sq_paper_lt_two_zpow_neg {n : ℕ} (hn : n ≤ 1000) :
    Real.exp (-100 * (33 / 10 : ℝ) ^ 2) < (2 : ℝ) ^ (-(n : ℤ)) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ n ≤ Real.exp n := by
    calc
      (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2e n
      _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]
  have hn' : (n : ℝ) ≤ 1000 := by exact_mod_cast hn
  have h1089 : (1000 : ℝ) < 100 * (33 / 10 : ℝ) ^ 2 := by norm_num
  have hexp : Real.exp n < Real.exp (100 * (33 / 10 : ℝ) ^ 2) :=
    Real.exp_lt_exp.mpr (hn'.trans_lt h1089)
  rw [show (-100 : ℝ) * (33 / 10 : ℝ) ^ 2 = -(100 * (33 / 10 : ℝ) ^ 2) by ring, Real.exp_neg,
    zpow_neg, zpow_natCast]
  exact inv_strictAnti₀ (by positivity) (hpow.trans_lt hexp)

/-- Machine-precision Gaussian decay at `L = 33 / 10` (`3.3`) below IEEE-754 binary64 unit
roundoff `2⁻⁵³`. -/
theorem exp_neg_100_sq_paper_lt_two_pow_neg_53 :
    Real.exp (-100 * (33 / 10 : ℝ) ^ 2) < (2 : ℝ) ^ (-53 : ℤ) := by
  simpa using exp_neg_100_sq_paper_lt_two_zpow_neg (n := 53) (by decide)

end AngularBoundaryParameterizations

/-! ### Section 4: End-to-End Intended-Domain Synthesis -/

section Synthesis

private theorem iteratedDeriv_succ_unitDir (n : ℕ) (t : ℝ) :
    iteratedDeriv (n + 1) unitDir t = EuclideanGeometry.rot90 (iteratedDeriv n unitDir t) := by
  induction n generalizing t with
  | zero =>
    rw [iteratedDeriv_one, iteratedDeriv_zero, deriv_unitDir]
  | succ n ih =>
    have hd : DifferentiableAt ℝ (iteratedDeriv n unitDir) t :=
      ((contDiff_unitDir (n := ((n + 1 : ℕ) : WithTop ℕ∞))).differentiable_iteratedDeriv n
        (by exact_mod_cast Nat.lt_succ_self n)) t
    have hcomp := (EuclideanGeometry.rot90CLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv (n + 1) unitDir =
        ⇑EuclideanGeometry.rot90CLM ∘ iteratedDeriv n unitDir :=
      funext fun s ↦ by rw [Function.comp_apply, ih s, EuclideanGeometry.rot90CLM_apply]
    rw [hfun, hcomp]
    simp only [Function.comp_apply, EuclideanGeometry.rot90CLM_apply, ← iteratedDeriv_succ, ih t]

/-- Every `n`-th iterated derivative of `unitDir` has unit Euclidean norm `‖unitDir⁽ⁿ⁾(t)‖ = 1`
everywhere on `ℝ`. -/
theorem norm_iteratedDeriv_unitDir (n : ℕ) (t : ℝ) : ‖iteratedDeriv n unitDir t‖ = 1 := by
  induction n generalizing t with
  | zero => rw [iteratedDeriv_zero, norm_unitDir]
  | succ n ih => rw [iteratedDeriv_succ_unitDir, EuclideanGeometry.norm_rot90, ih]

/-- **End-to-end physical synthesis**: at the paper's beam parameters `stiffness = 10`,
`L = 33 / 10`, and nonzero curvature `ω = 1`, the curved equilibrium `circularElastica 0 0 1`
satisfies the constrained fourth-order Euler–Lagrange equations with strictly positive bending
energy, its exact linear angle profile `s ↦ s` is reproduced identically by `thetaWithBC`, its
exact integral curve reconstruction coincides with `circularElastica 0 0 1`, and its composite
`3`-point Gauss–Legendre reconstruction converges at rate `(1 / 360) * (33 / 10) * (3.3 / K)⁶`
uniformly on `[0, 3.3]` for all `K ≥ 1`. -/
theorem circularElastica_paper_thetaWithBC_quad_synthesis :
    IsContinuousElasticaEquilibrium 10 (33 / 10) (circularElastica 0 0 1)
        (circularMultiplier 10 1) ∧
      0 < bendingEnergy (33 / 10) (circularElastica 0 0 1) ∧
      thetaWithBC (33 / 10) (fun p ↦ p.1) 0 (33 / 10) = (fun s ↦ s) ∧
      exactCurveReconstruct 0 (fun s ↦ s) = circularElastica 0 0 1 ∧
      ∀ K ≥ 1, ∀ s ∈ Set.Icc (0 : ℝ) (33 / 10),
        ‖circularElastica 0 0 1 s - quadCurveReconstruct K 0 (fun t ↦ t) s‖ ≤
          (1 / 360 : ℝ) * (33 / 10) * ((33 / 10 : ℝ) / K) ^ 6 := by
  have hrec : exactCurveReconstruct 0 (fun s ↦ s) = circularElastica 0 0 1 := by
    refine funext ?_
    simpa only [circularElastica_zero] using
      exactCurveReconstruct_eq_of_deriv ((contDiff_circularElastica 0 0 1).of_le le_top)
        fun s ↦ by rw [deriv_circularElastica 0 0 one_ne_zero s, zero_add, one_mul,
          tauReconstruct_def]
  refine ⟨isContinuousElasticaEquilibrium_circularElastica 10 (33 / 10) 0 0 one_ne_zero,
    bendingEnergy_circularElastica_pos (by norm_num) 0 0 one_ne_zero,
    thetaWithBC_eq_thetaNoBC_of_eq (33 / 10) (fun p ↦ p.1) rfl rfl, hrec, ?_⟩
  intro K hK s hs
  rw [← hrec]
  have hM6 : ∀ t ∈ Set.Icc (0 : ℝ) (33 / 10),
      ‖iteratedDeriv 6 (tauReconstruct fun u ↦ u) t‖ ≤ 1 := fun t _ ↦ by
    rw [show tauReconstruct (fun u ↦ u) = unitDir from funext (tauReconstruct_def _),
      norm_iteratedDeriv_unitDir]
  have hcd : ContDiff ℝ 6 (fun t : ℝ ↦ t) := contDiff_id
  simpa only [mul_one] using
    norm_exactCurveReconstruct_sub_quadCurveReconstruct_le_of_contDiff
      (θ := fun t : ℝ ↦ t) hK (by norm_num) 0 hcd hM6 hs

end Synthesis

end Papers.arxiv_2312_00644
