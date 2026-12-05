module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastian Zapf, Johannes Haubner, Lukas
   Baumgärtner, Stephan Schmidt, "Medical Image Registration Using Optimal Control of a Linear
   Hyperbolic Transport Equation with a DG Discretization", arXiv:2305.03020,
   https://arxiv.org/abs/2305.03020, DOI: https://doi.org/10.1137/23m1570727. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03020.CharacteristicFlow
public import Papers.arxiv_2305_03020.EllipticPreprocessing
public import Papers.arxiv_2305_03020.Optimization
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta.ButcherOrder

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.NhdsWithin
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Coupled Optimal Control Objective, RK2 Convergence, and Mesh Transformation Pipeline

Formalizes the coupled PDE-constrained optimization objective, RK2 explicit midpoint global
convergence, multi-step registration composition, and inverse 3D mesh transformation pipeline from
Sections 2, 3, 3.3, 3.4, and 4.1 of Zapf, Haubner, Baumgärtner, and Schmidt (`arXiv:2305.03020`),
building canonically on `Optimization`, `CharacteristicFlow`, `EllipticPreprocessing`, and
`NumericalAnalysis.explicitMidpointTableau`:

1. **Coupled PDE-constrained reduced objective (`\eqref{eq::reducedfunctional}`–`\eqref{eq::pde}`,
   `\eqref{optprob::reduced}`, `\eqref{math:velocity-pre--processing}`)**:
   - `reducedControlObjective`: couples the velocity field `v` directly to the transported terminal
     state `fun x ↦ transportSol v φa x T` and control regularization `velocityL2Reg μΩ vtilde`
     inside `reducedRegistrationFunctional`.
   - `reducedControlObjective_nonneg` and `reducedControlObjective_zero_of_transport_eq`.
   - `preprocReducedControlObjective`: couples `vtilde ∈ L²(Ω)^d` via the unique weak solution
     `ellipticPreprocSolL Ω α β hα hβ hΩ vtilde` of the elliptic pre-processing equation
     `α v - β Δv = ṽ` (`\eqref{math:velocity-pre--processing}`), with representative-independence
     `preprocReducedControlObjective_congr` and concrete 1D smooth-bump witness
     `preprocReducedControlObjective_witness_1d`.
2. **Explicit midpoint RK2 stepping, `ButcherTableau` bridge, and $O((T/N)^2)$ global convergence
   (Section 3.4)**:
   - `rk2MidpointStep`, `rk2MidpointIntegrate`, `rk2MidpointStep_linear`, and
     `multistepRegistrationApply` (`multistepRegistrationApply_four`).
   - `rk2MidpointStep_eq_explicitMidpointTableau`,
     `rk2MidpointTableau_isExplicit_and_isOrderTwo`, and the $O((T/N)^2)$ global convergence bound
     `rk2MidpointIntegrate_global_error_bound` proved via
     `NumericalAnalysis.RungeKutta.explicitRK_global_error_bound`.
3. **Coordinate transport and 3D mesh transformation pipeline (Section 4.1)**:
   - `stepDomainFlowEquiv`, `compositeVelocityEquiv` (`τ = V_{N-1} ∘ ⋯ ∘ V_0`), inverse
     factorization `compositeVelocityEquiv_succ_symm`, bi-Lipschitz estimate
     `compositeVelocityEquiv_biLipschitz`, and direct bridges
     `compositeVelocityEquiv_coe_eq_sequentialAutonomousFlow` and
     `compositeVelocityEquiv_symm_coe_eq_sequentialBackwardFlow` showing transport with `-v_i`.
   - `meshVertexTransform = A_e⁻¹ ∘ A⁻¹ ∘ τ⁻¹ ∘ A_a`, explicit forward/inverse formulas
     (`meshVertexTransform_apply`, `meshVertexTransform_symm_apply`), general and automatic
     finite-dimensional bi-Lipschitz regularity (`meshVertexTransform_biLipschitz`,
     `meshVertexTransform_biLipschitz_finiteDimensional`), and a non-degenerate 3D witness
     `meshVertexTransform_witness_3d` on the cropped MRI box `(0, 147) × (0, 154) × (0, 192)`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_03020

open Filter Function Matrix MeasureTheory Metric Set Topology
open scoped Matrix NNReal RealInnerProductSpace

section CoupledReducedObjective

/-- **Coupled PDE-constrained reduced objective (`\eqref{eq::reducedfunctional}`–`\eqref{eq::pde}`,
`\eqref{optprob::reduced}`)**: evaluates `reducedRegistrationFunctional` with terminal state
`φ(·, T)` given by the characteristic transport solution `transportSol v φa · T` and control
regularization `velocityL2Reg μΩ vtilde`. -/
@[expose]
def reducedControlObjective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [NormedAddCommGroup F] (μΩ : Measure E) (δ γ : ℝ)
    (v : ℝ → E → E) (φa φe : E → ℝ) (T : ℝ) (vtilde : E → F) : ℝ :=
  reducedRegistrationFunctional μΩ δ γ (fun x ↦ transportSol v φa x T) φe vtilde

theorem reducedControlObjective_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [NormedAddCommGroup F] (μΩ : Measure E)
    {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (v : ℝ → E → E)
    (φa φe : E → ℝ) (T : ℝ) (vtilde : E → F) :
    0 ≤ reducedControlObjective μΩ δ γ v φa φe T vtilde :=
  reducedRegistrationFunctional_nonneg μΩ hδ hγ _ φe vtilde

theorem reducedControlObjective_zero_of_transport_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [NormedAddCommGroup F]
    (μΩ : Measure E) {δ : ℝ} (hδ : 0 ≤ δ) (γ : ℝ) (v : ℝ → E → E)
    (φa φe : E → ℝ) (T : ℝ) (hφ : (fun x ↦ transportSol v φa x T) = φe) :
    reducedControlObjective μΩ δ γ v φa φe T (0 : E → F) = 0 :=
  reducedRegistrationFunctional_zero_of_eq μΩ hδ γ hφ

private lemma velocityL2Reg_lpVecToFun {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (vtilde : PiLp 2 (fun _ : Fin d ↦
      MeasureTheory.Lp ℝ 2
        (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :
    velocityL2Reg (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦
          (vtilde i : EuclideanSpace ℝ (Fin d) → ℝ) x)) =
      ‖vtilde‖ ^ 2 := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖WithLp.toLp 2 (fun i : Fin d ↦ (vtilde i : EuclideanSpace ℝ (Fin d) → ℝ) x)‖ ^ 2 =
        ∑ i : Fin d, ‖(vtilde i : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := fun x ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
  rw [velocityL2Reg_def]
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (Lp.memLp (vtilde i)).norm.integrable_sq,
    PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (vtilde i)

/-- **Pre-processed reduced PDE-constrained optimal control objective
(`\eqref{optprob::reduced}`, `\eqref{math:velocity-pre--processing}`, Section 3.3)**:
given a control `ṽ ∈ L²(Ω)^d`, solves `α v - β Δv = ṽ` via
`ellipticPreprocSolL Ω α β hα hβ hΩ vtilde` to obtain `v_h1 ∈ H¹₀(Ω; ℝ^d)`, couples any
Lipschitz representative `v` matching `v_h1` a.e. on `Ω` into the transport equation
`transportSol`, and evaluates `(1 / 2) 𝒥_d(φ(·, T), φ_e) + γ ∫_Ω ‖ṽ(x)‖^2 dx`. -/
@[expose]
def preprocReducedControlObjective {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (α β δ γ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (vtilde : PiLp 2 (fun _ : Fin d ↦
      MeasureTheory.Lp ℝ 2
        (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {_L : ℝ≥0}
    (_hv_lip : LipschitzWith _L v)
    (_hv_rep : ∀ i : Fin d,
      (fun x ↦ v x i) =ᵐ[MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        (TauCeti.PDE.sobolevH1VecValueL
          (TauCeti.PDE.sobolevH10VecInclL (ellipticPreprocSolL Ω α β hα hβ hΩ vtilde)) i :
          EuclideanSpace ℝ (Fin d) → ℝ))
    (φa φe : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) : ℝ :=
  reducedControlObjective
    (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
    δ γ (fun _ ↦ v) φa φe T
    (fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ (vtilde i : EuclideanSpace ℝ (Fin d) → ℝ) x))

theorem preprocReducedControlObjective_nonneg {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) {α β δ γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (vtilde : PiLp 2 (fun _ : Fin d ↦
      MeasureTheory.Lp ℝ 2
        (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {L : ℝ≥0}
    (hv_lip : LipschitzWith L v)
    (hv_rep : ∀ i : Fin d,
      (fun x ↦ v x i) =ᵐ[MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        (TauCeti.PDE.sobolevH1VecValueL
          (TauCeti.PDE.sobolevH10VecInclL (ellipticPreprocSolL Ω α β hα hβ hΩ vtilde)) i :
          EuclideanSpace ℝ (Fin d) → ℝ))
    (φa φe : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) :
    0 ≤ preprocReducedControlObjective Ω α β δ γ hα hβ hΩ vtilde v hv_lip hv_rep φa φe T :=
  reducedControlObjective_nonneg _ hδ hγ _ φa φe T _

theorem preprocReducedControlObjective_reg_eq {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (α β δ γ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (vtilde : PiLp 2 (fun _ : Fin d ↦
      MeasureTheory.Lp ℝ 2
        (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {L : ℝ≥0}
    (hv_lip : LipschitzWith L v)
    (hv_rep : ∀ i : Fin d,
      (fun x ↦ v x i) =ᵐ[MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        (TauCeti.PDE.sobolevH1VecValueL
          (TauCeti.PDE.sobolevH10VecInclL (ellipticPreprocSolL Ω α β hα hβ hΩ vtilde)) i :
          EuclideanSpace ℝ (Fin d) → ℝ))
    (φa φe : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) :
    preprocReducedControlObjective Ω α β δ γ hα hβ hΩ vtilde v hv_lip hv_rep φa φe T =
      ((1 : ℝ) / 2) *
          dataDiscrepancy (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
            δ (fun x ↦ transportSol (fun _ ↦ v) φa x T) φe +
        γ * ‖vtilde‖ ^ 2 := by
  simp only [preprocReducedControlObjective, reducedControlObjective,
    reducedRegistrationFunctional_def, velocityL2Reg_lpVecToFun]

/-- **Representative independence of `preprocReducedControlObjective` (Section 3.3)**:
any two globally Lipschitz velocity representatives `v₁, v₂` matching the unique weak solution
`ellipticPreprocSolL Ω α β hα hβ hΩ vtilde` a.e. on `Ω` (with `v₁ = 0` on `∂Ω`) yield identical
coupled reduced objective values. -/
theorem preprocReducedControlObjective_congr {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (α β δ γ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (vtilde : PiLp 2 (fun _ : Fin d ↦
      MeasureTheory.Lp ℝ 2
        (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (v₁ v₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {L₁ L₂ : ℝ≥0}
    (hv₁_lip : LipschitzWith L₁ v₁)
    (hv₁_rep : ∀ i : Fin d,
      (fun x ↦ v₁ x i) =ᵐ[MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        (TauCeti.PDE.sobolevH1VecValueL
          (TauCeti.PDE.sobolevH10VecInclL (ellipticPreprocSolL Ω α β hα hβ hΩ vtilde)) i :
          EuclideanSpace ℝ (Fin d) → ℝ))
    (hv₂_lip : LipschitzWith L₂ v₂)
    (hv₂_rep : ∀ i : Fin d,
      (fun x ↦ v₂ x i) =ᵐ[MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        (TauCeti.PDE.sobolevH1VecValueL
          (TauCeti.PDE.sobolevH10VecInclL (ellipticPreprocSolL Ω α β hα hβ hΩ vtilde)) i :
          EuclideanSpace ℝ (Fin d) → ℝ))
    (hv₁_bdry : ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), v₁ y = 0)
    (φa φe : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) :
    preprocReducedControlObjective Ω α β δ γ hα hβ hΩ vtilde v₁ hv₁_lip hv₁_rep φa φe T =
      preprocReducedControlObjective Ω α β δ γ hα hβ hΩ vtilde v₂ hv₂_lip hv₂_rep φa φe T := by
  have hv_eq_on : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), v₁ x = v₂ x := by
    have hcoord : ∀ i : Fin d, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), v₁ x i = v₂ x i := by
      intro i
      have hae : (fun x ↦ v₁ x i) =ᵐ[
          MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          (fun x ↦ v₂ x i) := (hv₁_rep i).trans (hv₂_rep i).symm
      have hc₁ : Continuous (fun x ↦ v₁ x i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hv₁_lip.continuous
      have hc₂ : Continuous (fun x ↦ v₂ x i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hv₂_lip.continuous
      exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae Ω.isOpen hc₁.continuousOn hc₂.continuousOn
    intro x hx
    exact PiLp.ext fun i ↦ hcoord i x hx
  have htrans : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      transportSol (fun _ ↦ v₁) φa x T = transportSol (fun _ ↦ v₂) φa x T := by
    intro x hx
    let γf : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ charFlow (fun _ ↦ v₁) T t x
    have hγf_mem : ∀ t : ℝ, γf t ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun t ↦
      charFlow_mem_of_mem (fun _ ↦ v₁) (fun _ ↦ continuous_const) (fun _ ↦ hv₁_lip) Ω.isOpen
        (fun _ y hy ↦ hv₁_bdry y hy) hx T t
    have hγf_deriv : ∀ t : ℝ, HasDerivAt γf (v₂ (γf t)) t := fun t ↦ by
      rw [← hv_eq_on (γf t) (hγf_mem t)]
      exact charFlow_hasDerivAt (fun _ ↦ v₁) (fun _ ↦ continuous_const) (fun _ ↦ hv₁_lip) T t x
    have hγf_eq : γf 0 = ODE.timeDependentFlow (fun _ ↦ v₂) T 0 x :=
      ODE.eq_timeDependentFlow_of_hasDerivAt (fun _ ↦ hv₂_lip)
        (charFlow_self (fun _ ↦ v₁) T x) hγf_deriv 0
    rw [transportSol_def, transportSol_def, transportEta_def, transportEta_def,
      charFlow_def, charFlow_def]
    exact congrArg φa hγf_eq
  rw [preprocReducedControlObjective_reg_eq, preprocReducedControlObjective_reg_eq]
  congr 2
  change ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      huberLoss δ (transportSol (fun _ ↦ v₁) φa x T - φe x) ∂volume =
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      huberLoss δ (transportSol (fun _ ↦ v₂) φa x T - φe x) ∂volume
  exact MeasureTheory.setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by
    rw [htrans x hx]

private lemma preprocReducedControlObjective_pos_of_ne_zero {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (vtilde : PiLp 2 (fun _ : Fin d ↦
      MeasureTheory.Lp ℝ 2
        (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (hvtilde_ne : vtilde ≠ 0)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {L : ℝ≥0}
    (hv_lip : LipschitzWith L v)
    (hv_rep : ∀ i : Fin d,
      (fun x ↦ v x i) =ᵐ[MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        (TauCeti.PDE.sobolevH1VecValueL
          (TauCeti.PDE.sobolevH10VecInclL (ellipticPreprocSolL Ω 0 1 le_rfl zero_lt_one hΩ vtilde))
          i : EuclideanSpace ℝ (Fin d) → ℝ)) :
    0 < preprocReducedControlObjective Ω 0 1 1 1 le_rfl zero_lt_one hΩ vtilde
      v hv_lip hv_rep (fun _ ↦ 0) (fun _ ↦ 0) 1 := by
  rw [preprocReducedControlObjective_reg_eq]
  have hdisc : 0 ≤ ((1 : ℝ) / 2) *
      dataDiscrepancy (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        1 (fun x ↦ transportSol (fun _ ↦ v) (fun _ ↦ 0) x 1) (fun _ ↦ 0) :=
    mul_nonneg (by norm_num) (dataDiscrepancy_nonneg _ zero_le_one _ _)
  have hnorm_pos : 0 < ‖vtilde‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvtilde_ne)
  linarith

section
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- **Concrete non-degenerate intended-domain witness for `preprocReducedControlObjective`
(Section 3.3)**: instantiates `ellipticPreprocWeakSol_bump_witness_1d` on `Ω = (0, 1) ⊆ ℝ^1`
to obtain a nonzero forcing `ṽ ≠ 0` and a globally Lipschitz boundary-vanishing representative
`v ≠ 0` of `ellipticPreprocSolL Ω 0 1 le_rfl zero_lt_one hΩ_bd ṽ` yielding strictly positive
coupled objective `0 < preprocReducedControlObjective ...`. -/
theorem preprocReducedControlObjective_witness_1d :
    ∃ (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))
      (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
      (vtilde : PiLp 2 (fun _ : Fin 1 ↦
        MeasureTheory.Lp ℝ 2
          (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))))
      (v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (L : ℝ≥0)
      (hv_lip : LipschitzWith L v)
      (hv_rep : ∀ i : Fin 1,
        (fun x ↦ v x i) =ᵐ[MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
          (TauCeti.PDE.sobolevH1VecValueL
            (TauCeti.PDE.sobolevH10VecInclL
              (ellipticPreprocSolL Ω 0 1 le_rfl zero_lt_one hΩ_bd vtilde)) i :
            EuclideanSpace ℝ (Fin 1) → ℝ)),
      (Ω : Set (EuclideanSpace ℝ (Fin 1))) = {x | x 0 ∈ Ioo (0 : ℝ) 1} ∧
      vtilde ≠ 0 ∧ v ≠ 0 ∧ (∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 1))), v y = 0) ∧
      0 < preprocReducedControlObjective Ω 0 1 1 1 le_rfl zero_lt_one hΩ_bd vtilde
        v hv_lip hv_rep (fun _ ↦ 0) (fun _ ↦ 0) 1 := by
  refine ellipticPreprocWeakSol_bump_witness_1d.elim fun Ω h1 ↦
    h1.elim fun _ h2 ↦ h2.elim fun v h3 ↦ h3.elim fun L h4 ↦ h4.elim fun u hrest ↦ ?_
  have hΩ_eq := hrest.1
  have hΩ_bd := hrest.2.1
  have hv_lip := hrest.2.2.2.1
  have hv_bdry := hrest.2.2.2.2.2.1
  have hv_ne := hrest.2.2.2.2.2.2.1
  have hu_rep := hrest.2.2.2.2.2.2.2.2.1
  have hw : ∀ {α β : ℝ}, 0 ≤ α → 0 < β →
      ∃ vtilde : PiLp 2 (fun _ : Fin 1 ↦
        MeasureTheory.Lp ℝ 2
          (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))),
        vtilde ≠ 0 ∧ IsEllipticPreprocWeakSol Ω α β vtilde u :=
    hrest.2.2.2.2.2.2.2.2.2
  refine (hw (α := 0) (β := 1) le_rfl zero_lt_one).elim fun vtilde hvtilde_h ↦ ?_
  have hvtilde_ne := hvtilde_h.1
  have hsol := hvtilde_h.2
  let sol : TauCeti.PDE.SobolevH10Vec Ω :=
    ellipticPreprocSolL Ω 0 1 le_rfl zero_lt_one hΩ_bd vtilde
  have hsol2 : IsEllipticPreprocWeakSol Ω 0 1 vtilde sol :=
    ellipticPreprocSolL_isWeakSol Ω 0 1 le_rfl zero_lt_one hΩ_bd vtilde
  have hu_eq : u = sol :=
    @ellipticPreprocWeakSol_unique 1 Ω 0 1 le_rfl zero_lt_one hΩ_bd vtilde u sol hsol hsol2
  have hv_rep : ∀ i : Fin 1,
      (fun x ↦ v x i) =ᵐ[MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
        (TauCeti.PDE.sobolevH1VecValueL
          (TauCeti.PDE.sobolevH10VecInclL
            (ellipticPreprocSolL Ω 0 1 le_rfl zero_lt_one hΩ_bd vtilde)) i :
          EuclideanSpace ℝ (Fin 1) → ℝ) := fun i ↦ by
    have h1 := hu_rep i
    rwa [hu_eq] at h1
  refine ⟨Ω, hΩ_bd, vtilde, v, L, hv_lip, hv_rep, hΩ_eq, hvtilde_ne, hv_ne, hv_bdry, ?_⟩
  exact preprocReducedControlObjective_pos_of_ne_zero Ω hΩ_bd vtilde hvtilde_ne v hv_lip hv_rep

end

end CoupledReducedObjective

section RK2AndMultiStep

/-- Explicit midpoint Runge–Kutta (RK2) step of size `Δt` for `y' = F(y)` (Section 3.4):
`Φ_{RK2}(y, Δt) = y + Δt • F(y + (Δt / 2) • F(y))`. -/
@[expose]
def rk2MidpointStep {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V → V) (Δt : ℝ) (y : V) : V :=
  y + Δt • F (y + (Δt / 2) • F y)

/-- `N`-step explicit midpoint RK2 integration over `[0, T]` with `Δt = T / N` (Section 3.4). -/
@[expose]
def rk2MidpointIntegrate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V → V) (T : ℝ) (N : ℕ) (y₀ : V) : V :=
  (rk2MidpointStep F (T / (N : ℝ)))^[N] y₀

@[simp, grind =]
theorem rk2MidpointStep_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V → V) (y : V) : rk2MidpointStep F 0 y = y := by
  simp [rk2MidpointStep]

@[simp, grind =]
theorem rk2MidpointIntegrate_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V → V) (T : ℝ) (y₀ : V) : rk2MidpointIntegrate F T 0 y₀ = y₀ :=
  rfl

/-- Second-order Taylor consistency of `rk2MidpointStep` for any linear semi-discrete operator
`A : V →ₗ[ℝ] V`: `Φ_{RK2}(y, Δt) = y + Δt • A y + (Δt^2 / 2) • A (A y)`. -/
theorem rk2MidpointStep_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] V) (Δt : ℝ) (y : V) :
    rk2MidpointStep A Δt y = y + Δt • A y + (Δt ^ 2 / 2) • A (A y) := by
  simp only [rk2MidpointStep, map_add, map_smul, smul_add, smul_smul, ← add_assoc]
  congr 1
  have hcoeff : Δt * (Δt / 2) = Δt ^ 2 / 2 := by ring
  rw [hcoeff]

/-- Sequential multi-step registration composition `𝒮_m ∘ ⋯ ∘ 𝒮_1 (φ_0)` (Section 3.4). -/
@[expose]
def multistepRegistrationApply {S : Type*} {N : ℕ} (stepOp : Fin N → S → S) :
    (m : ℕ) → m ≤ N → S → S
  | 0, _, φ₀ => φ₀
  | m + 1, hm, φ₀ => stepOp ⟨m, by omega⟩ (multistepRegistrationApply stepOp m (by omega) φ₀)

/-- Explicit 4-step image registration composition `φ_4 = 𝒮_4(𝒮_3(𝒮_2(𝒮_1(φ_0))))`
(Section 3.4). -/
theorem multistepRegistrationApply_four {S : Type*} (stepOp : Fin 4 → S → S) (φ₀ : S) :
    multistepRegistrationApply stepOp 4 le_rfl φ₀ =
      stepOp 3 (stepOp 2 (stepOp 1 (stepOp 0 φ₀))) :=
  rfl

/-- **Canonical Butcher tableau bridge (Section 3.4)**: `rk2MidpointStep F Δt y` coincides
identically with `NumericalAnalysis.explicitMidpointTableau.explicitStep F Δt y`. -/
theorem rk2MidpointStep_eq_explicitMidpointTableau {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V → V) (Δt : ℝ) (y : V) :
    rk2MidpointStep F Δt y = NumericalAnalysis.explicitMidpointTableau.explicitStep F Δt y := by
  rw [rk2MidpointStep, NumericalAnalysis.RungeKutta.explicitMidpointTableau_explicitStep_apply]

/-- `NumericalAnalysis.explicitMidpointTableau` is explicit and satisfies the classical order-2
Butcher conditions. -/
theorem rk2MidpointTableau_isExplicit_and_isOrderTwo :
    NumericalAnalysis.explicitMidpointTableau.IsExplicit ∧
      NumericalAnalysis.explicitMidpointTableau.IsOrderTwo :=
  ⟨NumericalAnalysis.explicitMidpointTableau_isExplicit,
    NumericalAnalysis.explicitMidpointTableau_isOrderTwo⟩

private lemma norm_le_of_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G G' : ℝ → E} {B B' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hG0 : G 0 = 0) (hB0 : B 0 = 0)
    (hG : ∀ u ∈ Icc 0 b, HasDerivWithinAt G (G' u) (Icc 0 b) u)
    (hB : ∀ u, HasDerivAt B (B' u) u)
    (hbound : ∀ u ∈ Ico 0 b, ‖G' u‖ ≤ B' u) : ‖G b‖ ≤ B b :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u hu ↦ (hG u hu).continuousWithinAt)
    (fun u hu ↦ (hG u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu))
    (by simp [hG0, hB0]) hB hbound ⟨hb, le_rfl⟩

private lemma norm_taylor_Icc_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E} {h d M : ℝ} {n : ℕ} (hh : 0 < h) (hd_pos : 0 < d) (hd_le : d ≤ h)
    (hy : ContDiffOn ℝ (n + 1) y (Icc 0 h))
    (hM : ∀ t ∈ Icc 0 h, ‖iteratedDerivWithin (n + 1) y (Icc 0 h) t‖ ≤ M) :
    ‖y d - taylorWithinEval y n (Icc 0 h) 0 d‖ ≤
      M / ((n + 1).factorial : ℝ) * d ^ (n + 1) := by
  let G : ℝ → E := fun t ↦
    taylorWithinEval y n (Icc 0 h) t d - taylorWithinEval y n (Icc 0 h) 0 d
  let B : ℝ → ℝ := fun t ↦
    (M / ((n + 1).factorial : ℝ)) * (d ^ (n + 1) - (d - t) ^ (n + 1))
  let B' : ℝ → ℝ := fun t ↦ (M / (n.factorial : ℝ)) * (d - t) ^ n
  have hy_diff : DifferentiableOn ℝ (iteratedDerivWithin n y (Icc 0 h)) (Icc 0 h) :=
    hy.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self n)
      (uniqueDiffOn_Icc hh)
  have hsub : Icc (0 : ℝ) d ⊆ Icc 0 h := Icc_subset_Icc_right hd_le
  have hG_deriv : ∀ t ∈ Icc (0 : ℝ) d, HasDerivWithinAt G
      (((n.factorial : ℝ)⁻¹ * (d - t) ^ n) • iteratedDerivWithin (n + 1) y (Icc 0 h) t)
      (Icc 0 d) t := fun t ht ↦
    ((hasDerivWithinAt_taylorWithinEval_at_Icc d hh (hsub ht) hy.of_succ
      hy_diff).sub_const _).mono hsub
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have hdsub : HasDerivAt (fun r : ℝ ↦ d - r) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub d
    have hpow : HasDerivAt (fun r : ℝ ↦ (d - r) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (d - t) ^ n * (-1)) t := by
      simpa [Nat.add_sub_cancel] using hdsub.fun_pow (n + 1)
    refine ((hpow.const_sub (d ^ (n + 1))).const_mul
      (M / ((n + 1).factorial : ℝ))).congr_deriv ?_
    dsimp only [B']
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hn1, hfac]
  have hbound : ∀ t ∈ Ico (0 : ℝ) d,
      ‖((n.factorial : ℝ)⁻¹ * (d - t) ^ n) • iteratedDerivWithin (n + 1) y (Icc 0 h) t‖ ≤
        B' t := fun t ht ↦ by
    have hdt : 0 ≤ d - t := sub_nonneg.mpr ht.2.le
    have hcoeff : 0 ≤ (n.factorial : ℝ)⁻¹ * (d - t) ^ n :=
      mul_nonneg (by positivity) (pow_nonneg hdt n)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff]
    refine (mul_le_mul_of_nonneg_left (hM t (hsub (Ico_subset_Icc_self ht))) hcoeff).trans_eq ?_
    dsimp only [B']; ring
  have hres := norm_le_of_hasDerivWithinAt_Icc hd_pos.le (by simp [G]) (by simp [B])
    hG_deriv hB_deriv hbound
  simpa [G, B, sub_self, zero_pow (Nat.succ_ne_zero n), taylorWithinEval_self] using hres

private lemma norm_midpoint_taylor_cubic_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E} {h M₃ : ℝ} (hh : 0 < h) (hy : ContDiffOn ℝ 3 y (Icc 0 h))
    (hM₃ : ∀ t ∈ Icc 0 h, ‖iteratedDerivWithin 3 y (Icc 0 h) t‖ ≤ M₃) :
    ‖y 0 + h • iteratedDerivWithin 1 y (Icc 0 h) 0 +
        (h ^ 2 / 2) • iteratedDerivWithin 2 y (Icc 0 h) 0 - y h‖ ≤
      M₃ / 6 * h ^ 3 := by
  have htay := norm_taylor_Icc_le (n := 2) hh hh le_rfl hy hM₃
  rw [taylor_within_apply] at htay
  simpa [Finset.sum_range_succ, iteratedDerivWithin_zero, sub_zero, Nat.factorial_succ,
    div_eq_inv_mul, norm_sub_rev, add_assoc] using htay

private lemma norm_euler_half_quadratic_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E} {h M₂ : ℝ} (hh : 0 < h) (hy : ContDiffOn ℝ 3 y (Icc 0 h))
    (hM₂ : ∀ t ∈ Icc 0 h, ‖iteratedDerivWithin 2 y (Icc 0 h) t‖ ≤ M₂) :
    ‖(y 0 + (h / 2) • iteratedDerivWithin 1 y (Icc 0 h) 0) - y (h / 2)‖ ≤
      M₂ / 8 * h ^ 2 := by
  have hy2 : ContDiffOn ℝ 2 y (Icc 0 h) := hy.of_le (by norm_num)
  have htay := norm_taylor_Icc_le (n := 1) (d := h / 2) hh (by positivity) (by linarith) hy2 hM₂
  rw [taylor_within_apply] at htay
  refine (by
    simpa [Finset.sum_range_succ, iteratedDerivWithin_zero, sub_zero, Nat.factorial_succ,
      div_eq_inv_mul, norm_sub_rev] using htay :
      ‖y 0 + (h / 2) • iteratedDerivWithin 1 y (Icc 0 h) 0 - y (h / 2)‖ ≤
        M₂ / 2 * (h / 2) ^ 2).trans_eq (by ring)

private lemma norm_rk2MidpointStep_local_error_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {y : ℝ → E} {L h M₁ M₂ M₃ Lf' : ℝ}
    (hh : 0 < h) (hL : 0 ≤ L) (hLf'_nn : 0 ≤ Lf')
    (hF_lip : ∀ u v : E, ‖F u - F v‖ ≤ L * ‖u - v‖)
    (hF_cd : ContDiff ℝ 1 F)
    (hy : ContDiffOn ℝ 3 y (Icc 0 h))
    (hy_ode : ∀ t ∈ Icc 0 h, HasDerivWithinAt y (F (y t)) (Icc 0 h) t)
    (hM₁ : ∀ t ∈ Icc 0 h, ‖F (y t)‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Icc 0 h, ‖iteratedDerivWithin 2 y (Icc 0 h) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Icc 0 h, ‖iteratedDerivWithin 3 y (Icc 0 h) t‖ ≤ M₃)
    (hLf' : ∀ u v : E, ‖fderiv ℝ F u - fderiv ℝ F v‖ ≤ Lf' * ‖u - v‖) :
    ‖rk2MidpointStep F h (y 0) - y h‖ ≤
      (L * M₂ / 4 + Lf' * M₁ ^ 2 / 4 + M₃ / 6) * h ^ 3 := by
  have hy1_eq : ∀ t ∈ Icc 0 h, iteratedDerivWithin 1 y (Icc 0 h) t = F (y t) := fun t ht ↦ by
    rw [iteratedDerivWithin_one]
    exact (hy_ode t ht).derivWithin (uniqueDiffOn_Icc hh t ht)
  have h0_mem : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh.le⟩
  have hh2_mem : h / 2 ∈ Icc 0 h := ⟨by positivity, by linarith⟩
  have hy1_0 : iteratedDerivWithin 1 y (Icc 0 h) 0 = F (y 0) := hy1_eq 0 h0_mem
  have hy2_0 : iteratedDerivWithin 2 y (Icc 0 h) 0 =
      fderiv ℝ F (y 0) (F (y 0)) := by
    have hderiv1 : HasDerivWithinAt (fun t ↦ F (y t))
        ((fderiv ℝ F (y 0)) (F (y 0))) (Icc 0 h) 0 :=
      (hF_cd.differentiable one_ne_zero (y 0)).hasFDerivAt.comp_hasDerivWithinAt 0
        (hy_ode 0 h0_mem)
    rw [iteratedDerivWithin_succ, derivWithin_congr hy1_eq hy1_0]
    exact hderiv1.derivWithin (uniqueDiffOn_Icc hh 0 h0_mem)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 h0_mem)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 h0_mem)
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 h0_mem)
  let y_pred : E := y 0 + (h / 2) • F (y 0)
  let e_pred : ℝ := ‖F y_pred - F (y (h / 2))‖
  have he_pred : e_pred ≤ L * (M₂ / 8 * h ^ 2) := by
    refine (hF_lip _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    simpa [y_pred, hy1_0] using norm_euler_half_quadratic_le hh hy hM₂
  have hR_mvt : ‖F (y (h / 2)) - (F (y 0) + (h / 2) • fderiv ℝ F (y 0) (F (y 0)))‖ ≤
      L * (M₂ / 8 * h ^ 2) + Lf' * M₁ ^ 2 / 4 * h ^ 2 := by
    have hR1 : ‖F (y (h / 2)) - F (y 0) - fderiv ℝ F (y 0) (y (h / 2) - y 0)‖ ≤
        Lf' / 2 * ‖y (h / 2) - y 0‖ ^ 2 := by
      let H : ℝ → E := fun t ↦
        F (y 0 + t • (y (h / 2) - y 0)) - F (y 0) - t • fderiv ℝ F (y 0) (y (h / 2) - y 0)
      let B : ℝ → ℝ := fun t ↦ (Lf' * ‖y (h / 2) - y 0‖ ^ 2 / 2) * t ^ 2
      have hH_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H
          ((fderiv ℝ F (y 0 + t • (y (h / 2) - y 0)) - fderiv ℝ F (y 0)) (y (h / 2) - y 0))
          (Icc 0 1) t := fun t _ ↦ by
        have hline : HasDerivAt (fun s : ℝ ↦ y 0 + s • (y (h / 2) - y 0))
            (y (h / 2) - y 0) t := by
          simpa using ((hasDerivAt_id t).smul_const (y (h / 2) - y 0)).const_add (y 0)
        have hfcomp : HasDerivAt (fun s : ℝ ↦ F (y 0 + s • (y (h / 2) - y 0)))
            (fderiv ℝ F (y 0 + t • (y (h / 2) - y 0)) (y (h / 2) - y 0)) t :=
          (hF_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hline
        have hlin2 : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ F (y 0) (y (h / 2) - y 0))
            (fderiv ℝ F (y 0) (y (h / 2) - y 0)) t := by
          simpa using (hasDerivAt_id t).smul_const (fderiv ℝ F (y 0) (y (h / 2) - y 0))
        exact ((hfcomp.sub_const _).sub hlin2).hasDerivWithinAt.congr_deriv (by simp)
      have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
          ‖(fderiv ℝ F (y 0 + t • (y (h / 2) - y 0)) - fderiv ℝ F (y 0)) (y (h / 2) - y 0)‖ ≤
            Lf' * ‖y (h / 2) - y 0‖ ^ 2 * t := fun t ht ↦ by
        calc ‖(fderiv ℝ F (y 0 + t • (y (h / 2) - y 0)) - fderiv ℝ F (y 0))
              (y (h / 2) - y 0)‖
            ≤ ‖fderiv ℝ F (y 0 + t • (y (h / 2) - y 0)) - fderiv ℝ F (y 0)‖ *
                ‖y (h / 2) - y 0‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (Lf' * ‖(y 0 + t • (y (h / 2) - y 0)) - y 0‖) * ‖y (h / 2) - y 0‖ :=
              mul_le_mul_of_nonneg_right (hLf' _ _) (norm_nonneg _)
          _ = Lf' * ‖y (h / 2) - y 0‖ ^ 2 * t := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
              ring
      have hres := norm_le_of_hasDerivWithinAt_Icc (G := H) (B := B)
        (B' := fun t ↦ Lf' * ‖y (h / 2) - y 0‖ ^ 2 * t)
        zero_le_one (by simp [H]) (by simp [B]) hH_deriv
        (fun t ↦ ((hasDerivAt_pow 2 t).const_mul (Lf' * ‖y (h / 2) - y 0‖ ^ 2 / 2)).congr_deriv
          (by ring))
        hbound
      simpa [H, B] using hres.trans_eq (by ring)
    have hdisp : ‖y (h / 2) - y 0‖ ≤ M₁ * (h / 2) := by
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := h / 2)
        (fun t ht ↦ (hy_ode t ⟨ht.1, ht.2.trans hh2_mem.2⟩).mono
          (Icc_subset_Icc_right hh2_mem.2))
        (fun t ht ↦ hM₁ t ⟨ht.1, ht.2.le.trans hh2_mem.2⟩) (h / 2)
        (right_mem_Icc.mpr (by positivity))
      simpa [sub_zero] using hmvt
    have hR2 : ‖fderiv ℝ F (y 0) ((y (h / 2) - y 0) - (h / 2) • F (y 0))‖ ≤
        L * (M₂ / 8 * h ^ 2) := by
      have hfnorm : ‖fderiv ℝ F (y 0)‖ ≤ L := by
        refine ContinuousLinearMap.opNorm_le_bound _ hL fun w ↦ ?_
        have hderiv : HasDerivAt (fun t : ℝ ↦ F (y 0 + t • w)) (fderiv ℝ F (y 0) w) 0 := by
          have hline : HasDerivAt (fun t : ℝ ↦ y 0 + t • w) w 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (y 0)
          simpa [Function.comp_def] using
            (hF_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 hline
        have hlim := (hderiv.tendsto_slope_zero).norm
        have hbound_slope : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖t⁻¹ • (F (y 0 + t • w) - F (y 0))‖ ≤
            L * ‖w‖ := Filter.Eventually.of_forall fun t ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          by_cases ht : t = 0
          · subst ht; simp [mul_nonneg hL (norm_nonneg w)]
          · calc |t|⁻¹ * ‖F (y 0 + t • w) - F (y 0)‖
                ≤ |t|⁻¹ * (L * ‖(y 0 + t • w) - y 0‖) :=
                  mul_le_mul_of_nonneg_left (hF_lip _ _) (inv_nonneg.mpr (abs_nonneg _))
              _ = L * ‖w‖ := by
                  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
                  field_simp [abs_ne_zero.mpr ht]
        exact le_of_tendsto hlim (by simpa only [zero_add, zero_smul, add_zero] using hbound_slope)
      have hdiff_half : ‖(y (h / 2) - y 0) - (h / 2) • F (y 0)‖ ≤ M₂ / 8 * h ^ 2 := by
        have hquad := norm_euler_half_quadratic_le hh hy hM₂
        rw [hy1_0, norm_sub_rev] at hquad
        simpa only [sub_sub] using hquad
      calc ‖fderiv ℝ F (y 0) ((y (h / 2) - y 0) - (h / 2) • F (y 0))‖
          ≤ ‖fderiv ℝ F (y 0)‖ * ‖(y (h / 2) - y 0) - (h / 2) • F (y 0)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ L * (M₂ / 8 * h ^ 2) := mul_le_mul hfnorm hdiff_half (norm_nonneg _) hL
    have hsplit_f : F (y (h / 2)) - (F (y 0) + (h / 2) • fderiv ℝ F (y 0) (F (y 0))) =
        (F (y (h / 2)) - F (y 0) - fderiv ℝ F (y 0) (y (h / 2) - y 0)) +
          fderiv ℝ F (y 0) ((y (h / 2) - y 0) - (h / 2) • F (y 0)) := by
      simp only [map_sub, map_smul]; abel
    have hsq : Lf' / 2 * ‖y (h / 2) - y 0‖ ^ 2 ≤ Lf' * M₁ ^ 2 / 4 * h ^ 2 := by
      calc Lf' / 2 * ‖y (h / 2) - y 0‖ ^ 2
          ≤ Lf' / 2 * (M₁ * (h / 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdisp 2) (by positivity)
        _ ≤ Lf' * M₁ ^ 2 / 4 * h ^ 2 := by nlinarith [sq_nonneg h, sq_nonneg M₁]
    rw [hsplit_f]
    exact (norm_add_le _ _).trans (by linarith [hR1, hR2, hsq])
  have hsplit_all : rk2MidpointStep F h (y 0) - y h =
      h • (F y_pred - F (y (h / 2))) +
        h • (F (y (h / 2)) - (F (y 0) + (h / 2) • fderiv ℝ F (y 0) (F (y 0)))) +
        (y 0 + h • F (y 0) + (h ^ 2 / 2) • fderiv ℝ F (y 0) (F (y 0)) - y h) := by
    rw [rk2MidpointStep, smul_sub, smul_sub, smul_add, smul_smul,
      show h * (h / 2) = h ^ 2 / 2 by ring]
    abel
  have h1 : ‖h • (F y_pred - F (y (h / 2)))‖ ≤ L * M₂ / 8 * h ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left he_pred hh.le).trans_eq (by ring)
  have h2 : ‖h • (F (y (h / 2)) - (F (y 0) + (h / 2) • fderiv ℝ F (y 0) (F (y 0))))‖ ≤
      (L * M₂ / 8 + Lf' * M₁ ^ 2 / 4) * h ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left hR_mvt hh.le).trans_eq (by ring)
  have h3 : ‖y 0 + h • F (y 0) + (h ^ 2 / 2) • fderiv ℝ F (y 0) (F (y 0)) - y h‖ ≤
      M₃ / 6 * h ^ 3 := by
    simpa [hy1_0, hy2_0] using norm_midpoint_taylor_cubic_le hh hy hM₃
  have h4 : ‖rk2MidpointStep F h (y 0) - y h‖ ≤
      ‖h • (F y_pred - F (y (h / 2)))‖ +
        ‖h • (F (y (h / 2)) - (F (y 0) + (h / 2) • fderiv ℝ F (y 0) (F (y 0))))‖ +
        ‖y 0 + h • F (y 0) + (h ^ 2 / 2) • fderiv ℝ F (y 0) (F (y 0)) - y h‖ := by
    rw [hsplit_all]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  calc ‖rk2MidpointStep F h (y 0) - y h‖
      ≤ L * M₂ / 8 * h ^ 3 + (L * M₂ / 8 + Lf' * M₁ ^ 2 / 4) * h ^ 3 + M₃ / 6 * h ^ 3 := by
        linarith [h1, h2, h3, h4]
    _ = (L * M₂ / 4 + Lf' * M₁ ^ 2 / 4 + M₃ / 6) * h ^ 3 := by ring

/-- **Global $O((T/N)^2)$ convergence bound for `rk2MidpointIntegrate` (Section 3.4)**:
along any `C^3` solution `y` of `y' = F(y)` on `[0, T]` (`0 < T`, `0 < N`) where `F` is `C^1` and
`L`-Lipschitz with `Lf'`-Lipschitz Fréchet derivative, `‖F(y(t))‖ ≤ M₁`, `‖y''(t)‖ ≤ M₂`, and
`‖y'''(t)‖ ≤ M₃` on `[0, T]`, the `N`-step explicit midpoint iterate `rk2MidpointIntegrate F T N y₀`
converges quadratically in step size `Δt = T / N`:
`‖rk2MidpointIntegrate F T N y₀ - y T‖ ≤ exp(Λ T) ‖y₀ - y 0‖ + C_loc (T / N)^2 ψ_Λ(T)`
with `Λ = L (1 +
  (T / N) L / 2)` via `NumericalAnalysis.RungeKutta.explicitRK_global_error_bound`. -/
theorem rk2MidpointIntegrate_global_error_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {y : ℝ → E} {T L Lf' M₁ M₂ M₃ : ℝ} {N : ℕ}
    (y₀ : E) (hT : 0 < T) (hN : 0 < N) (hL : 0 ≤ L) (hLf'_nn : 0 ≤ Lf')
    (hF_lip : ∀ u v : E, ‖F u - F v‖ ≤ L * ‖u - v‖)
    (hF_cd : ContDiff ℝ 1 F)
    (hLf' : ∀ u v : E, ‖fderiv ℝ F u - fderiv ℝ F v‖ ≤ Lf' * ‖u - v‖)
    (hy : ContDiffOn ℝ 3 y (Icc 0 T))
    (hy_ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t)
    (hM₁ : ∀ t ∈ Icc 0 T, ‖F (y t)‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Icc 0 T, ‖iteratedDerivWithin 2 y (Icc 0 T) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Icc 0 T, ‖iteratedDerivWithin 3 y (Icc 0 T) t‖ ≤ M₃) :
    let h : ℝ := T / (N : ℝ)
    let Λ : ℝ := L * (1 + h * (1 / 2 : ℝ) * L)
    let C_loc : ℝ := L * M₂ / 4 + Lf' * M₁ ^ 2 / 4 + M₃ / 6
    ‖rk2MidpointIntegrate F T N y₀ - y T‖ ≤
      Real.exp (Λ * T) * ‖y₀ - y 0‖ +
        C_loc * h ^ 2 * gronwallEnvelope Λ T := by
  intro h Λ C_loc
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hh_pos : 0 < h := div_pos hT (Nat.cast_pos.mpr hN)
  have hNh : (N : ℝ) * h = T := mul_div_cancel₀ T hN_ne
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 h0T)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 h0T)
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 h0T)
  have hC_nn : 0 ≤ C_loc := by dsimp only [C_loc]; positivity
  have hloc : ∀ m < N,
      ‖NumericalAnalysis.explicitMidpointTableau.explicitStep F h (y (m * h)) -
          y (((m : ℝ) + 1) * h)‖ ≤ C_loc * h ^ (2 + 1) := by
    intro m hm
    let y_shift : ℝ → E := fun τ ↦ y ((m : ℝ) * h + τ)
    have hm1 : (m : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hm
    have hsub : MapsTo (fun τ : ℝ ↦ (m : ℝ) * h + τ) (Icc 0 h) (Icc 0 T) := fun τ hτ ↦
      ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) m, hτ.1],
       by nlinarith [mul_le_mul_of_nonneg_right hm1 hh_pos.le, hNh, hτ.2]⟩
    have hy_shift_cd : ContDiffOn ℝ 3 y_shift (Icc 0 h) :=
      hy.comp (contDiffOn_const.add contDiffOn_id) hsub
    have hy_shift_ode : ∀ τ ∈ Icc 0 h,
        HasDerivWithinAt y_shift (F (y_shift τ)) (Icc 0 h) τ := fun τ hτ ↦ by
      have hd := (hy_ode ((m : ℝ) * h + τ) (hsub hτ)).scomp τ
        ((hasDerivWithinAt_id τ (Icc 0 h)).const_add ((m : ℝ) * h)) hsub
      simpa [y_shift, Function.comp_def] using hd
    have hM₁_shift : ∀ τ ∈ Icc 0 h, ‖F (y_shift τ)‖ ≤ M₁ := fun τ hτ ↦
      hM₁ ((m : ℝ) * h + τ) (hsub hτ)
    have hderiv_shift : ∀ (k : ℕ), k ≤ 3 → ∀ τ ∈ Icc 0 h,
        iteratedDerivWithin k y_shift (Icc 0 h) τ =
          iteratedDerivWithin k y (Icc 0 T) ((m : ℝ) * h + τ) := by
      intro k hk τ hτ
      induction k generalizing τ with
      | zero => simp [iteratedDerivWithin_zero, y_shift]
      | succ k ih =>
        have hk_le : k ≤ 3 := by omega
        have hcongr : ∀ u ∈ Icc 0 h,
            iteratedDerivWithin k y_shift (Icc 0 h) u =
              iteratedDerivWithin k y (Icc 0 T) ((m : ℝ) * h + u) := fun u hu ↦ ih hk_le u hu
        have hderiv_y : HasDerivWithinAt (iteratedDerivWithin k y (Icc 0 T))
            (iteratedDerivWithin (k + 1) y (Icc 0 T) ((m : ℝ) * h + τ))
            (Icc 0 T) ((m : ℝ) * h + τ) := by
          rw [iteratedDerivWithin_succ]
          exact (hy.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk)
            (uniqueDiffOn_Icc hT) ((m : ℝ) * h + τ) (hsub hτ)).hasDerivWithinAt
        have hderiv_comp : HasDerivWithinAt
            (fun u ↦ iteratedDerivWithin k y (Icc 0 T) ((m : ℝ) * h + u))
            (iteratedDerivWithin (k + 1) y (Icc 0 T) ((m : ℝ) * h + τ))
            (Icc 0 h) τ := by
          simpa [Function.comp_def] using
            hderiv_y.scomp τ ((hasDerivWithinAt_id τ (Icc 0 h)).const_add ((m : ℝ) * h)) hsub
        rw [iteratedDerivWithin_succ, derivWithin_congr hcongr (hcongr τ hτ)]
        exact hderiv_comp.derivWithin (uniqueDiffOn_Icc hh_pos τ hτ)
    have hM₂_shift : ∀ τ ∈ Icc 0 h, ‖iteratedDerivWithin 2 y_shift (Icc 0 h) τ‖ ≤ M₂ :=
      fun τ hτ ↦ by
        rw [hderiv_shift 2 (by omega) τ hτ]
        exact hM₂ ((m : ℝ) * h + τ) (hsub hτ)
    have hM₃_shift : ∀ τ ∈ Icc 0 h, ‖iteratedDerivWithin 3 y_shift (Icc 0 h) τ‖ ≤ M₃ :=
      fun τ hτ ↦ by
        rw [hderiv_shift 3 le_rfl τ hτ]
        exact hM₃ ((m : ℝ) * h + τ) (hsub hτ)
    have hloc_m := norm_rk2MidpointStep_local_error_le hh_pos hL hLf'_nn hF_lip hF_cd hy_shift_cd
      hy_shift_ode hM₁_shift hM₂_shift hM₃_shift hLf'
    have hstep_eq : NumericalAnalysis.explicitMidpointTableau.explicitStep F h (y ((m : ℝ) * h)) =
        rk2MidpointStep F h (y_shift 0) := by
      simp [y_shift, rk2MidpointStep_eq_explicitMidpointTableau]
    have harg_h : y_shift h = y (((m : ℝ) + 1) * h) := by
      simp [y_shift, add_mul, one_mul]
    rw [hstep_eq, ← harg_h]
    exact hloc_m
  have hglobal := NumericalAnalysis.RungeKutta.explicitRK_global_error_bound
    NumericalAnalysis.explicitMidpointTableau (f := F) (y := y) (L := L) (h₀ := h)
    (h := h) (C_loc := C_loc) (p := 2) (n := N) y₀ hF_lip hL ⟨hh_pos, le_rfl⟩ hC_nn hloc
  have hstep_fun : NumericalAnalysis.explicitMidpointTableau.explicitStep F h =
      rk2MidpointStep F h := funext fun x ↦ (rk2MidpointStep_eq_explicitMidpointTableau F h x).symm
  rw [hstep_fun] at hglobal
  simpa only [rk2MidpointIntegrate, hNh,
    NumericalAnalysis.RungeKutta.explicitMidpointTableau_weightNorm,
    NumericalAnalysis.RungeKutta.explicitMidpointTableau_rowSumNorm,
    Nat.sub_one, Nat.pred_succ, pow_one, one_mul] using hglobal

end RK2AndMultiStep

section MeshTransformationPipeline

section VelocityComposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Single-step domain flow `𝒱_i : Ω ≃ Ω` at horizon `T` for an autonomous velocity field
`v_i` (Section 4.1, lines 940–949): `𝒱_i(x) = X(x, T) = η(x, T, 0)` where `X` solves
`∂_t X + ∇Xᵀ v_i = 0`, `X(0) = x`, so `𝒱_i⁻¹(x)` solves the transport PDE with the negative
velocity `-v_i` (Section 4.1, line 954). -/
@[expose]
def stepDomainFlowEquiv {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) {Ω : Set E} (hΩ : IsOpen Ω)
    (hv_bdry : ∀ i, ∀ y ∈ frontier Ω, vs i y = 0) (T : ℝ) (i : Fin N) : Ω ≃ Ω :=
  domainFlowEquiv (fun _ ↦ vs i) (fun _ ↦ continuous_const)
    (fun _ ↦ hvs i) hΩ (fun _ y hy ↦ hv_bdry i y hy) T 0

/-- `stepDomainFlowEquiv` evaluates to `transportEta (fun _ ↦ vs i) x T 0`, i.e., `X(x, T)`
solving `∂_t X + ∇Xᵀ v_i = 0`, `X(0) = x` (Section 4.1, lines 941–949). -/
theorem stepDomainFlowEquiv_coe_eq_transportEta {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) {Ω : Set E} (hΩ : IsOpen Ω)
    (hv_bdry : ∀ i, ∀ y ∈ frontier Ω, vs i y = 0) (T : ℝ) (i : Fin N) (x : Ω) :
    (stepDomainFlowEquiv vs hvs hΩ hv_bdry T i x : E) =
      transportEta (fun _ ↦ vs i) x.1 T 0 :=
  rfl

/-- The inverse `(stepDomainFlowEquiv ...).symm` evaluates to the transport flow for the negative
velocity `-v_i`, namely `transportEta (fun _ ↦ fun y ↦ -vs i y) x T 0` (Section 4.1, line 954). -/
theorem stepDomainFlowEquiv_symm_coe_eq_transportEta_neg {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) {Ω : Set E} (hΩ : IsOpen Ω)
    (hv_bdry : ∀ i, ∀ y ∈ frontier Ω, vs i y = 0) (T : ℝ) (i : Fin N) (x : Ω) :
    ((stepDomainFlowEquiv vs hvs hΩ hv_bdry T i).symm x : E) =
      transportEta (fun _ ↦ fun y ↦ -vs i y) x.1 T 0 :=
  charFlow_autonomous_reverse_zero (vs i) (hvs i) T x.1

/-- Composite registration velocity diffeomorphism `τ_m = 𝒱_{m-1} ∘ ⋯ ∘ 𝒱_0 : Ω ≃ Ω` for `m ≤ N`
(Section 4.1). -/
@[expose]
def compositeVelocityEquiv {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) {Ω : Set E} (hΩ : IsOpen Ω)
    (hv_bdry : ∀ i, ∀ y ∈ frontier Ω, vs i y = 0) (T : ℝ) :
    (m : ℕ) → m ≤ N → Ω ≃ Ω
  | 0, _ => Equiv.refl Ω
  | m + 1, hm =>
    (compositeVelocityEquiv vs hvs hΩ hv_bdry T m (by omega)).trans
      (stepDomainFlowEquiv vs hvs hΩ hv_bdry T ⟨m, by omega⟩)

/-- **Inverse factorization of the composite velocity transformation (Section 4.1)**:
`(𝒱_m ∘ ⋯ ∘ 𝒱_0)⁻¹ = 𝒱_0⁻¹ ∘ ⋯ ∘ 𝒱_m⁻¹`. -/
theorem compositeVelocityEquiv_succ_symm {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) {Ω : Set E} (hΩ : IsOpen Ω)
    (hv_bdry : ∀ i, ∀ y ∈ frontier Ω, vs i y = 0) (T : ℝ)
    (m : ℕ) (hm : m + 1 ≤ N) :
    (compositeVelocityEquiv vs hvs hΩ hv_bdry T (m + 1) hm).symm =
      (stepDomainFlowEquiv vs hvs hΩ hv_bdry T ⟨m, by omega⟩).symm.trans
        (compositeVelocityEquiv vs hvs hΩ hv_bdry T m (by omega)).symm :=
  rfl

/-- **Bi-Lipschitz regularity of the multi-step velocity transformation (Section 4.1)**:
Both `τ_m` and `τ_m⁻¹` are Lipschitz on `Ω` with constant `exp(m * L * |T|)`. -/
theorem compositeVelocityEquiv_biLipschitz {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) {Ω : Set E} (hΩ : IsOpen Ω)
    (hv_bdry : ∀ i, ∀ y ∈ frontier Ω, vs i y = 0) (T : ℝ) :
    ∀ (m : ℕ) (hm : m ≤ N),
      LipschitzWith ⟨Real.exp ((m : ℝ) * ((L : ℝ) * |T|)), (Real.exp_pos _).le⟩
          (compositeVelocityEquiv vs hvs hΩ hv_bdry T m hm) ∧
        LipschitzWith ⟨Real.exp ((m : ℝ) * ((L : ℝ) * |T|)), (Real.exp_pos _).le⟩
          (compositeVelocityEquiv vs hvs hΩ hv_bdry T m hm).symm
  | 0, hm => by
    refine ⟨?_, ?_⟩
    · exact LipschitzWith.of_dist_le_mul fun x y ↦ by
        simp only [compositeVelocityEquiv, Equiv.refl_apply, Nat.cast_zero, zero_mul, Real.exp_zero]
        change dist x y ≤ 1 * dist x y
        rw [one_mul]
    · exact LipschitzWith.of_dist_le_mul fun x y ↦ by
        simp only [compositeVelocityEquiv, Equiv.refl_symm, Equiv.refl_apply, Nat.cast_zero,
          zero_mul, Real.exp_zero]
        change dist x y ≤ 1 * dist x y
        rw [one_mul]
  | m + 1, hm => by
    obtain ⟨ih_fwd, ih_inv⟩ := compositeVelocityEquiv_biLipschitz vs hvs hΩ hv_bdry T m (by omega)
    have hstep := lemma_2_1_biLipschitz (fun _ ↦ vs ⟨m, by omega⟩)
      (fun _ ↦ continuous_const) (fun _ ↦ hvs ⟨m, by omega⟩)
      hΩ (fun _ y hy ↦ hv_bdry ⟨m, by omega⟩ y hy) T 0
    rw [zero_sub, abs_neg] at hstep
    have hexp : (⟨Real.exp (((m + 1 : ℕ) : ℝ) * ((L : ℝ) * |T|)), (Real.exp_pos _).le⟩ : ℝ≥0) =
        ⟨Real.exp ((L : ℝ) * |T|), (Real.exp_pos _).le⟩ *
          ⟨Real.exp ((m : ℝ) * ((L : ℝ) * |T|)), (Real.exp_pos _).le⟩ := by
      ext
      push_cast
      rw [← Real.exp_add]
      congr 1
      ring
    refine ⟨?_, ?_⟩
    · rw [hexp]
      exact hstep.1.comp ih_fwd
    · rw [hexp, mul_comm]
      exact ih_inv.comp hstep.2

private lemma stepDomainFlowEquiv_coe_eq_globalSolution {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) {Ω : Set E} (hΩ : IsOpen Ω)
    (hv_bdry : ∀ i, ∀ y ∈ frontier Ω, vs i y = 0) (T : ℝ) (i : Fin N) (x : Ω) :
    (stepDomainFlowEquiv vs hvs hΩ hv_bdry T i x : E) =
      ODE.globalSolution (fun y ↦ (-T) • vs i y)
        ((lipschitzWith_smul (-T)).comp (hvs i)) x.1 1 := by
  have h1 : (stepDomainFlowEquiv vs hvs hΩ hv_bdry T i x : E) =
      ODE.globalSolution (vs i) (hvs i) x.1 (-T) := by
    rw [stepDomainFlowEquiv, domainFlowEquiv_apply,
      charFlow_autonomous_eq_globalSolution (vs i) (hvs i), zero_sub]
  rw [h1]
  have hγ : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ ODE.globalSolution (vs i) (hvs i) x.1 ((-T) * s))
      ((-T) • vs i (ODE.globalSolution (vs i) (hvs i) x.1 ((-T) * r))) r := fun r ↦ by
    have hmul : HasDerivAt (fun s : ℝ ↦ (-T) * s) (-T) r := by
      simpa using (hasDerivAt_id r).const_mul (-T)
    simpa [Function.comp_def, mul_comm] using
      (ODE.hasDerivAt_globalSolution (vs i) (hvs i) x.1 ((-T) * r)).scomp r hmul
  have heq := congrFun (ODE.eq_globalSolution (fun y ↦ (-T) • vs i y)
    ((lipschitzWith_smul (-T)).comp (hvs i)) hγ) 1
  simpa only [mul_one, mul_zero, ODE.globalSolution_zero] using heq

private lemma stepDomainFlowEquiv_symm_coe_eq_globalSolution {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) {Ω : Set E} (hΩ : IsOpen Ω)
    (hv_bdry : ∀ i, ∀ y ∈ frontier Ω, vs i y = 0) (T : ℝ) (i : Fin N) (x : Ω) :
    ((stepDomainFlowEquiv vs hvs hΩ hv_bdry T i).symm x : E) =
      ODE.globalSolution (vs i) (hvs i) x.1 T := by
  rw [stepDomainFlowEquiv, domainFlowEquiv_symm, domainFlowEquiv_apply,
    charFlow_autonomous_eq_globalSolution (vs i) (hvs i), sub_zero]

private lemma globalSolution_neg_eq_globalSolution_neg_time (v : E → E) {L : ℝ≥0}
    (hv : LipschitzWith L v) (x : E) (t : ℝ) :
    ODE.globalSolution (fun y ↦ -v y) hv.neg x (-t) = ODE.globalSolution v hv x t := by
  have hγ : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ ODE.globalSolution v hv x (-s))
      (-v (ODE.globalSolution v hv x (-r))) r := fun r ↦ by
    simpa [Function.comp_def, neg_one_smul] using
      (ODE.hasDerivAt_globalSolution v hv x (-r)).scomp r (hasDerivAt_neg r)
  have heq := congrFun (ODE.eq_globalSolution (fun y ↦ -v y) hv.neg hγ) (-t)
  simpa only [neg_zero, neg_neg, ODE.globalSolution_zero] using heq.symm

/-- **Coordinate transport equivalence for multi-step registration flow (Section 4.1)**:
applying `compositeVelocityEquiv vs hvs hΩ hv_bdry T m hm` to `x : Ω` coincides in `E` with
`sequentialAutonomousFlow (fun i y ↦ (-T) • vs i y)` (solving `∂_t X + ∇Xᵀ v_i = 0` sequentially).
-/
theorem compositeVelocityEquiv_coe_eq_sequentialAutonomousFlow {N : ℕ} (vs : Fin N → E → E)
    {L : ℝ≥0} (hvs : ∀ i, LipschitzWith L (vs i)) {Ω : Set E} (hΩ : IsOpen Ω)
    (hv_bdry : ∀ i, ∀ y ∈ frontier Ω, vs i y = 0) (T : ℝ) :
    ∀ (m : ℕ) (hm : m ≤ N) (x : Ω),
      (compositeVelocityEquiv vs hvs hΩ hv_bdry T m hm x : E) =
        sequentialAutonomousFlow (fun i y ↦ (-T) • vs i y)
          (fun i ↦ (lipschitzWith_smul (-T)).comp (hvs i)) m hm x.1
  | 0, _, _ => rfl
  | m + 1, hm, x => by
    simp only [compositeVelocityEquiv, Equiv.trans_apply, sequentialAutonomousFlow_succ]
    rw [stepDomainFlowEquiv_coe_eq_globalSolution,
      compositeVelocityEquiv_coe_eq_sequentialAutonomousFlow vs hvs hΩ hv_bdry T m (by omega) x]

/-- **Coordinate transport equivalence for inverse multi-step flow (Section 4.1, line 954)**:
inverting `compositeVelocityEquiv vs hvs hΩ hv_bdry 1 m hm` coincides in `E` with
`sequentialBackwardFlow (fun i y ↦ -vs i y)` (sequentially solving the transport equation with
the negative velocity fields `-v_i`, i.e., moving forward along `+v_i`). -/
theorem compositeVelocityEquiv_symm_coe_eq_sequentialBackwardFlow {N : ℕ} (vs : Fin N → E → E)
    {L : ℝ≥0} (hvs : ∀ i, LipschitzWith L (vs i)) {Ω : Set E} (hΩ : IsOpen Ω)
    (hv_bdry : ∀ i, ∀ y ∈ frontier Ω, vs i y = 0) :
    ∀ (m : ℕ) (hm : m ≤ N) (x : Ω),
      ((compositeVelocityEquiv vs hvs hΩ hv_bdry 1 m hm).symm x : E) =
        sequentialBackwardFlow (fun i y ↦ -vs i y) (fun i ↦ (hvs i).neg) m hm x.1
  | 0, _, _ => rfl
  | m + 1, hm, x => by
    rw [compositeVelocityEquiv_succ_symm, Equiv.trans_apply, sequentialBackwardFlow_succ,
      compositeVelocityEquiv_symm_coe_eq_sequentialBackwardFlow vs hvs hΩ hv_bdry m (by omega),
      stepDomainFlowEquiv_symm_coe_eq_globalSolution,
      globalSolution_neg_eq_globalSolution_neg_time]

end VelocityComposition

section VertexCoordinateMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Inverse mesh-vertex transformation pipeline (Section 4.1, Fig. 4.1)**:
Given FreeSurfer-to-voxel affine maps `𝒜_a, 𝒜_e : E ≃ᵃ[ℝ] E`, affine pre-registration
`𝒜 : E ≃ᵃ[ℝ] E` mapping `Ω` bijectively onto `Ω_a`, and multi-step velocity diffeomorphism
`τ : Ω_a ≃ Ω_a` (so `ℱ = τ ∘ 𝒜 : Ω ≃ Ω_a` and `ℱ⁻¹ = 𝒜⁻¹ ∘ τ⁻¹ : Ω_a ≃ Ω`), constructs the
bijective vertex mapping `y = (𝒜_e⁻¹ ∘ 𝒜⁻¹ ∘ τ⁻¹ ∘ 𝒜_a)(x)` from the input FreeSurfer mesh
domain `𝒜_a⁻¹ '' Ω_a` to the target FreeSurfer mesh domain `𝒜_e⁻¹ '' Ω`. -/
@[expose]
def meshVertexTransform (Aa Ae Areg : E ≃ᵃ[ℝ] E) {Ωa Ω : Set E}
    (hAreg : Set.BijOn Areg Ω Ωa) (τ : Ωa ≃ Ωa) :
    (Aa ⁻¹' Ωa) ≃ (Ae ⁻¹' Ω) :=
  ((Aa.toEquiv.subtypeEquiv fun _ ↦ Iff.rfl).trans
    (τ.symm.trans (hAreg.equiv Areg).symm)).trans
    (Ae.toEquiv.subtypeEquiv fun _ ↦ Iff.rfl).symm

/-- Explicit forward mesh-vertex coordinate formula `y = 𝒜_e⁻¹(𝒜⁻¹(τ⁻¹(𝒜_a(x))))`
(Section 4.1, Eqs. `e = ℱ⁻¹ a = (𝒜⁻¹ ∘ 𝒱_1⁻¹ ∘ ⋯ ∘ 𝒱_N⁻¹) a` and `y = 𝒜_e⁻¹ e`). -/
theorem meshVertexTransform_apply (Aa Ae Areg : E ≃ᵃ[ℝ] E) {Ωa Ω : Set E}
    (hAreg : Set.BijOn Areg Ω Ωa) (τ : Ωa ≃ Ωa) (x : Aa ⁻¹' Ωa) :
    (meshVertexTransform Aa Ae Areg hAreg τ x : E) =
      Ae.symm (Areg.symm (τ.symm ⟨Aa x.1, x.2⟩).1) := by
  change Ae.symm ((hAreg.equiv Areg).symm (τ.symm ⟨Aa x.1, x.2⟩)).1 =
    Ae.symm (Areg.symm (τ.symm ⟨Aa x.1, x.2⟩).1)
  congr 1
  apply Areg.injective
  have h1 : Areg ((hAreg.equiv Areg).symm (τ.symm ⟨Aa x.1, x.2⟩)).1 =
      (τ.symm ⟨Aa x.1, x.2⟩).1 :=
    congrArg Subtype.val ((hAreg.equiv Areg).apply_symm_apply (τ.symm ⟨Aa x.1, x.2⟩))
  rw [h1, Areg.apply_symm_apply]

/-- Explicit inverse mesh-vertex coordinate formula `x = 𝒜_a⁻¹(τ(𝒜(𝒜_e(y))))`
(Section 4.1, inverse of `y = (𝒜_e⁻¹ ∘ ℱ⁻¹ ∘ 𝒜_a)(x)` with `ℱ = τ ∘ 𝒜`). -/
theorem meshVertexTransform_symm_apply (Aa Ae Areg : E ≃ᵃ[ℝ] E) {Ωa Ω : Set E}
    (hAreg : Set.BijOn Areg Ω Ωa) (τ : Ωa ≃ Ωa) (y : Ae ⁻¹' Ω) :
    ((meshVertexTransform Aa Ae Areg hAreg τ).symm y : E) =
      Aa.symm (τ ⟨Areg (Ae y.1), hAreg.mapsTo y.2⟩).1 :=
  rfl

/-- **Bi-Lipschitz preservation of the deformed mesh coordinates (Section 4.1)**:
When `𝒜_a, 𝒜_e, 𝒜` are bi-Lipschitz affine equivalences and `τ : Ω_a ≃ Ω_a` is bi-Lipschitz,
both `meshVertexTransform` (`y = (𝒜_e⁻¹ ∘ 𝒜⁻¹ ∘ τ⁻¹ ∘ 𝒜_a)(x)`) and its inverse
(`x = (𝒜_a⁻¹ ∘ τ ∘ 𝒜 ∘ 𝒜_e)(y)`) are globally Lipschitz on their respective coordinate domains. -/
theorem meshVertexTransform_biLipschitz (Aa Ae Areg : E ≃ᵃ[ℝ] E) {Ωa Ω : Set E}
    (hAreg : Set.BijOn Areg Ω Ωa) (τ : Ωa ≃ Ωa)
    {Laa Laa_inv Lae Lae_inv Lareg Lareg_inv Lτ Lτ_inv : ℝ≥0}
    (hLaa : LipschitzWith Laa Aa) (hLaa_inv : LipschitzWith Laa_inv Aa.symm)
    (hLae : LipschitzWith Lae Ae) (hLae_inv : LipschitzWith Lae_inv Ae.symm)
    (hLareg : LipschitzWith Lareg Areg) (hLareg_inv : LipschitzWith Lareg_inv Areg.symm)
    (hLτ : LipschitzWith Lτ τ) (hLτ_inv : LipschitzWith Lτ_inv τ.symm) :
    LipschitzWith (Lae_inv * (Lareg_inv * (Lτ_inv * Laa)))
        (meshVertexTransform Aa Ae Areg hAreg τ) ∧
      LipschitzWith (Laa_inv * (Lτ * (Lareg * Lae)))
        (meshVertexTransform Aa Ae Areg hAreg τ).symm := by
  refine ⟨LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_,
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  · change dist (meshVertexTransform Aa Ae Areg hAreg τ x₁ : E)
      (meshVertexTransform Aa Ae Areg hAreg τ x₂ : E) ≤
      (Lae_inv * (Lareg_inv * (Lτ_inv * Laa))) * dist x₁.1 x₂.1
    rw [meshVertexTransform_apply, meshVertexTransform_apply]
    calc dist (Ae.symm (Areg.symm (τ.symm ⟨Aa x₁.1, x₁.2⟩).1))
          (Ae.symm (Areg.symm (τ.symm ⟨Aa x₂.1, x₂.2⟩).1))
        ≤ Lae_inv * dist (Areg.symm (τ.symm ⟨Aa x₁.1, x₁.2⟩).1)
            (Areg.symm (τ.symm ⟨Aa x₂.1, x₂.2⟩).1) := hLae_inv.dist_le_mul _ _
      _ ≤ Lae_inv * (Lareg_inv * dist (τ.symm ⟨Aa x₁.1, x₁.2⟩).1
            (τ.symm ⟨Aa x₂.1, x₂.2⟩).1) := by
          gcongr
          exact hLareg_inv.dist_le_mul _ _
      _ ≤ Lae_inv * (Lareg_inv * (Lτ_inv * dist (Aa x₁.1) (Aa x₂.1))) := by
          gcongr
          exact hLτ_inv.dist_le_mul ⟨Aa x₁.1, x₁.2⟩ ⟨Aa x₂.1, x₂.2⟩
      _ ≤ Lae_inv * (Lareg_inv * (Lτ_inv * (Laa * dist x₁.1 x₂.1))) := by
          gcongr
          exact hLaa.dist_le_mul _ _
      _ = (Lae_inv * (Lareg_inv * (Lτ_inv * Laa))) * dist x₁.1 x₂.1 := by ring
  · change dist (Aa.symm (τ ⟨Areg (Ae y₁.1), hAreg.mapsTo y₁.2⟩).1)
      (Aa.symm (τ ⟨Areg (Ae y₂.1), hAreg.mapsTo y₂.2⟩).1) ≤
      (Laa_inv * (Lτ * (Lareg * Lae))) * dist y₁.1 y₂.1
    calc dist (Aa.symm (τ ⟨Areg (Ae y₁.1), hAreg.mapsTo y₁.2⟩).1)
          (Aa.symm (τ ⟨Areg (Ae y₂.1), hAreg.mapsTo y₂.2⟩).1)
        ≤ Laa_inv * dist (τ ⟨Areg (Ae y₁.1), hAreg.mapsTo y₁.2⟩).1
            (τ ⟨Areg (Ae y₂.1), hAreg.mapsTo y₂.2⟩).1 := hLaa_inv.dist_le_mul _ _
      _ ≤ Laa_inv * (Lτ * dist (Areg (Ae y₁.1)) (Areg (Ae y₂.1))) := by
          gcongr
          exact hLτ.dist_le_mul ⟨Areg (Ae y₁.1), hAreg.mapsTo y₁.2⟩
            ⟨Areg (Ae y₂.1), hAreg.mapsTo y₂.2⟩
      _ ≤ Laa_inv * (Lτ * (Lareg * dist (Ae y₁.1) (Ae y₂.1))) := by
          gcongr
          exact hLareg.dist_le_mul _ _
      _ ≤ Laa_inv * (Lτ * (Lareg * (Lae * dist y₁.1 y₂.1))) := by
          gcongr
          exact hLae.dist_le_mul _ _
      _ = (Laa_inv * (Lτ * (Lareg * Lae))) * dist y₁.1 y₂.1 := by ring

/-- **Automatic finite-dimensional bi-Lipschitz mesh preservation (Section 4.1)**:
on any finite-dimensional real normed space `[FiniteDimensional ℝ E]`, Lipschitz constants for
`𝒜_a, 𝒜_e, 𝒜` and their inverses are inferred automatically via
`AffineMap.lipschitzWith_of_finiteDimensional`, yielding explicit bi-Lipschitz regularity for
`meshVertexTransform` and its inverse whenever `τ : Ω_a ≃ Ω_a` is bi-Lipschitz. -/
theorem meshVertexTransform_biLipschitz_finiteDimensional [FiniteDimensional ℝ E]
    (Aa Ae Areg : E ≃ᵃ[ℝ] E) {Ωa Ω : Set E}
    (hAreg : Set.BijOn Areg Ω Ωa) (τ : Ωa ≃ Ωa)
    {Lτ Lτ_inv : ℝ≥0} (hLτ : LipschitzWith Lτ τ) (hLτ_inv : LipschitzWith Lτ_inv τ.symm) :
    ∃ K_fwd K_inv : ℝ≥0,
      LipschitzWith K_fwd (meshVertexTransform Aa Ae Areg hAreg τ) ∧
        LipschitzWith K_inv (meshVertexTransform Aa Ae Areg hAreg τ).symm := by
  obtain ⟨Laa, hLaa⟩ := (Aa.toAffineMap).lipschitzWith_of_finiteDimensional
  obtain ⟨Laa_inv, hLaa_inv⟩ := (Aa.symm.toAffineMap).lipschitzWith_of_finiteDimensional
  obtain ⟨Lae, hLae⟩ := (Ae.toAffineMap).lipschitzWith_of_finiteDimensional
  obtain ⟨Lae_inv, hLae_inv⟩ := (Ae.symm.toAffineMap).lipschitzWith_of_finiteDimensional
  obtain ⟨Lareg, hLareg⟩ := (Areg.toAffineMap).lipschitzWith_of_finiteDimensional
  obtain ⟨Lareg_inv, hLareg_inv⟩ := (Areg.symm.toAffineMap).lipschitzWith_of_finiteDimensional
  exact ⟨_, _, meshVertexTransform_biLipschitz Aa Ae Areg hAreg τ
    hLaa hLaa_inv hLae hLae_inv hLareg hLareg_inv hLτ hLτ_inv⟩

private def boxHat (b s : ℝ) : ℝ := max 0 (min s (b - s))

private lemma boxHat_nonneg (b s : ℝ) : 0 ≤ boxHat b s := le_max_left _ _

private lemma boxHat_eq_zero_of_not_mem {b s : ℝ} (hs : s ∉ Ioo 0 b) : boxHat b s = 0 := by
  simp only [mem_Ioo, not_and, not_lt] at hs
  rcases le_or_gt s 0 with h0 | h0
  · exact max_eq_left ((min_le_left s (b - s)).trans h0)
  · exact max_eq_left ((min_le_right s (b - s)).trans (sub_nonpos.mpr (hs h0)))

private lemma boxHat_le_half {b : ℝ} (hb : 0 ≤ b) (s : ℝ) : boxHat b s ≤ b / 2 := by
  refine max_le (by positivity) ?_
  by_cases hs : s ≤ b / 2
  · exact (min_le_left _ _).trans hs
  · exact (min_le_right _ _).trans (by linarith)

private lemma boxHat_lipschitz (b : ℝ) : LipschitzWith 1 (boxHat b) := by
  have h1 : LipschitzWith 1 (fun s : ℝ ↦ s) := LipschitzWith.id
  have h2 : LipschitzWith 1 (fun s : ℝ ↦ b - s) := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    simp [abs_sub_comm]
  have h3 : LipschitzWith (max 1 1) (fun s : ℝ ↦ max 0 (min s (b - s))) :=
    (h1.min h2).const_max 0
  exact LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [boxHat] using h3.dist_le_mul u v

private def mriBox3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Ioo (0 : ℝ) 147 ∧ x 1 ∈ Ioo (0 : ℝ) 154 ∧ x 2 ∈ Ioo (0 : ℝ) 192}

private lemma mriBox3D_isOpen : IsOpen mriBox3D := by
  have h0 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x 0 ∈ Ioo (0 : ℝ) 147} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)
  have h1 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x 1 ∈ Ioo (0 : ℝ) 154} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)
  have h2 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x 2 ∈ Ioo (0 : ℝ) 192} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)
  exact h0.inter (h1.inter h2)

private lemma mriBox3D_mem_of_not_frontier (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ∈ frontier mriBox3D) :
    x 0 ∉ Ioo (0 : ℝ) 147 ∨ x 1 ∉ Ioo (0 : ℝ) 154 ∨ x 2 ∉ Ioo (0 : ℝ) 192 := by
  have hnmem : x ∉ mriBox3D := by
    rw [mriBox3D_isOpen.frontier_eq] at hx
    exact hx.2
  simp only [mriBox3D, Set.mem_ofPred_eq, not_and] at hnmem
  by_cases h0 : x 0 ∈ Ioo (0 : ℝ) 147
  · by_cases h1 : x 1 ∈ Ioo (0 : ℝ) 154
    · exact Or.inr (Or.inr (hnmem h0 h1))
    · exact Or.inr (Or.inl h1)
  · exact Or.inl h0

private def mriBumpScalar3D (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  min (boxHat 147 (x 0)) (min (boxHat 154 (x 1)) (boxHat 192 (x 2)))

private def mriBumpVel3D (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  mriBumpScalar3D x • EuclideanSpace.single (0 : Fin 3) 1

private lemma mriBumpVel3D_frontier (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ frontier mriBox3D) :
    mriBumpVel3D x = 0 := by
  have h0 : mriBumpScalar3D x = 0 := by
    rcases mriBox3D_mem_of_not_frontier x hx with h | h | h
    · have hb : boxHat 147 (x 0) = 0 := boxHat_eq_zero_of_not_mem h
      refine le_antisymm ?_ (le_min (boxHat_nonneg _ _) (le_min (boxHat_nonneg _ _)
        (boxHat_nonneg _ _)))
      exact (min_le_left _ _).trans hb.le
    · have hb : boxHat 154 (x 1) = 0 := boxHat_eq_zero_of_not_mem h
      refine le_antisymm ?_ (le_min (boxHat_nonneg _ _) (le_min (boxHat_nonneg _ _)
        (boxHat_nonneg _ _)))
      exact (min_le_right _ _).trans ((min_le_left _ _).trans hb.le)
    · have hb : boxHat 192 (x 2) = 0 := boxHat_eq_zero_of_not_mem h
      refine le_antisymm ?_ (le_min (boxHat_nonneg _ _) (le_min (boxHat_nonneg _ _)
        (boxHat_nonneg _ _)))
      exact (min_le_right _ _).trans ((min_le_right _ _).trans hb.le)
  simp [mriBumpVel3D, h0]

private lemma mriBumpVel3D_lipschitz : LipschitzWith 1 mriBumpVel3D := by
  have hcoord : ∀ i : Fin 3, LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
    fun i ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (x - y) i
  have hsc : LipschitzWith 1 mriBumpScalar3D := by
    have hb0 : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ boxHat 147 (x 0)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa using ((boxHat_lipschitz 147).comp (hcoord 0)).dist_le_mul x y
    have hb1 : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ boxHat 154 (x 1)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa using ((boxHat_lipschitz 154).comp (hcoord 1)).dist_le_mul x y
    have hb2 : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ boxHat 192 (x 2)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa using ((boxHat_lipschitz 192).comp (hcoord 2)).dist_le_mul x y
    exact LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [mriBumpScalar3D] using (hb0.min (hb1.min hb2)).dist_le_mul x y
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, mriBumpVel3D, mriBumpVel3D, ← sub_smul, norm_smul,
    PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, ← Real.dist_eq,
    NNReal.coe_one, one_mul]
  simpa using hsc.dist_le_mul x y

/-- **Concrete 3D intended-domain witness on the cropped MRI domain
`Ω = (0, 147) × (0, 154) × (0, 192)` (Sections 2 & 4.1)**:
constructs non-identity FreeSurfer-to-voxel affine maps `𝒜_a, 𝒜_e`, non-identity affine
pre-registration `𝒜`, and a nontrivial bi-Lipschitz multi-step velocity diffeomorphism `τ` on
`Ω_a = 𝒜 '' Ω` (moving points nontrivially in the interior while fixing `∂Ω_a`), verifying
`meshVertexTransform`, `meshVertexTransform_apply`, `meshVertexTransform_symm_apply`, and
`meshVertexTransform_biLipschitz`. -/
theorem meshVertexTransform_witness_3d :
    ∃ (Ω Ωa : Set (EuclideanSpace ℝ (Fin 3)))
      (Aa Ae Areg : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
      (hAreg : Set.BijOn Areg Ω Ωa) (τ : Ωa ≃ Ωa)
      (K_fwd K_inv : ℝ≥0) (x₀ : Aa ⁻¹' Ωa),
      Ω = {x : EuclideanSpace ℝ (Fin 3) |
        x 0 ∈ Ioo (0 : ℝ) 147 ∧ x 1 ∈ Ioo (0 : ℝ) 154 ∧ x 2 ∈ Ioo (0 : ℝ) 192} ∧
      Aa ≠ AffineEquiv.refl ℝ _ ∧
      Ae ≠ AffineEquiv.refl ℝ _ ∧
      Areg ≠ AffineEquiv.refl ℝ _ ∧
      τ ≠ Equiv.refl Ωa ∧
      (meshVertexTransform Aa Ae Areg hAreg τ x₀ : EuclideanSpace ℝ (Fin 3)) =
        Ae.symm (Areg.symm (τ.symm ⟨Aa x₀.1, x₀.2⟩).1) ∧
      ((meshVertexTransform Aa Ae Areg hAreg τ).symm
        (meshVertexTransform Aa Ae Areg hAreg τ x₀) : EuclideanSpace ℝ (Fin 3)) = x₀.1 ∧
      LipschitzWith K_fwd (meshVertexTransform Aa Ae Areg hAreg τ) ∧
      LipschitzWith K_inv (meshVertexTransform Aa Ae Areg hAreg τ).symm := by
  let tAa : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let tAe : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (2 : ℝ)
  let tAreg : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (3 : ℝ)
  let Aa : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) tAa
  let Ae : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) tAe
  let Areg : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) tAreg
  let Ωa : Set (EuclideanSpace ℝ (Fin 3)) := Areg '' mriBox3D
  have hΩa_open : IsOpen Ωa :=
    (AffineEquiv.toContinuousAffineEquiv Areg).toHomeomorph.isOpenMap _ mriBox3D_isOpen
  have hAreg : Set.BijOn Areg mriBox3D Ωa := Areg.toEquiv.bijOn_image
  let va : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ mriBumpVel3D (Areg.symm y)
  have hAreg_symm_iso : ∀ u v : EuclideanSpace ℝ (Fin 3),
      dist (Areg.symm u) (Areg.symm v) = dist u v := fun u v ↦ by
    simp [Areg, dist_eq_norm]
  have hva_lip : LipschitzWith 1 va :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [va, one_mul, hAreg_symm_iso] using
        mriBumpVel3D_lipschitz.dist_le_mul (Areg.symm u) (Areg.symm v)
  have hfront_eq : frontier Ωa = Areg '' frontier mriBox3D :=
    ((AffineEquiv.toContinuousAffineEquiv Areg).toHomeomorph.image_frontier mriBox3D).symm
  have hva_bdry : ∀ y ∈ frontier Ωa, va y = 0 := fun y hy ↦ by
    rw [hfront_eq] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    simpa [va] using mriBumpVel3D_frontier z hz
  let vs : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ va
  let τ : Ωa ≃ Ωa :=
    compositeVelocityEquiv vs (fun _ ↦ hva_lip) hΩa_open (fun _ ↦ hva_bdry) 1 1 le_rfl
  obtain ⟨K_fwd, K_inv, hKf, hKi⟩ := meshVertexTransform_biLipschitz_finiteDimensional
    Aa Ae Areg hAreg τ
    (compositeVelocityEquiv_biLipschitz vs (fun _ ↦ hva_lip) hΩa_open (fun _ ↦ hva_bdry)
      1 1 le_rfl).1
    (compositeVelocityEquiv_biLipschitz vs (fun _ ↦ hva_lip) hΩa_open (fun _ ↦ hva_bdry)
      1 1 le_rfl).2
  let center : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (fun i : Fin 3 ↦ match i.1 with | 0 => 70 | 1 => 70 | _ => 70)
  have hcenter_mem : center ∈ mriBox3D := by
    simp only [mriBox3D, Set.mem_ofPred_eq, mem_Ioo, center]
    norm_num
  let p_a : EuclideanSpace ℝ (Fin 3) := Areg center
  have hp_a_mem : p_a ∈ Ωa := ⟨center, hcenter_mem, rfl⟩
  let x₀ : Aa ⁻¹' Ωa := ⟨Aa.symm p_a, by simpa using hp_a_mem⟩
  have hAa_ne : Aa ≠ AffineEquiv.refl ℝ _ := fun h ↦ by
    have heq := congrArg (fun e ↦ (e 0 : EuclideanSpace ℝ (Fin 3)) 0) h
    simp [Aa, tAa] at heq
  have hAe_ne : Ae ≠ AffineEquiv.refl ℝ _ := fun h ↦ by
    have heq := congrArg (fun e ↦ (e 0 : EuclideanSpace ℝ (Fin 3)) 1) h
    simp [Ae, tAe] at heq
  have hAreg_ne : Areg ≠ AffineEquiv.refl ℝ _ := fun h ↦ by
    have heq := congrArg (fun e ↦ (e 0 : EuclideanSpace ℝ (Fin 3)) 2) h
    simp [Areg, tAreg] at heq
  have hτ_ne : τ ≠ Equiv.refl Ωa := by
    intro h
    have heq : (τ.symm ⟨p_a, hp_a_mem⟩ : EuclideanSpace ℝ (Fin 3)) = p_a := by
      simpa using
        congrArg (fun e : Ωa ≃ Ωa ↦ (e.symm ⟨p_a, hp_a_mem⟩ : EuclideanSpace ℝ (Fin 3))) h
    have hflow : (τ.symm ⟨p_a, hp_a_mem⟩ : EuclideanSpace ℝ (Fin 3)) =
        ODE.globalSolution va hva_lip p_a 1 := by
      change ((compositeVelocityEquiv vs (fun _ ↦ hva_lip) hΩa_open (fun _ ↦ hva_bdry)
        1 1 le_rfl).symm ⟨p_a, hp_a_mem⟩ : EuclideanSpace ℝ (Fin 3)) = _
      rw [compositeVelocityEquiv_succ_symm, Equiv.trans_apply]
      change ((stepDomainFlowEquiv vs (fun _ ↦ hva_lip) hΩa_open (fun _ ↦ hva_bdry) 1 0).symm
        ⟨p_a, hp_a_mem⟩ : EuclideanSpace ℝ (Fin 3)) = _
      exact stepDomainFlowEquiv_symm_coe_eq_globalSolution vs (fun _ ↦ hva_lip) hΩa_open
        (fun _ ↦ hva_bdry) 1 0 ⟨p_a, hp_a_mem⟩
    have hv_pos : 0 < mriBumpScalar3D center := by
      simp only [mriBumpScalar3D, boxHat, center]
      norm_num
    have hva_p : va p_a = mriBumpScalar3D center • EuclideanSpace.single 0 (1 : ℝ) := by
      simp [va, p_a, mriBumpVel3D]
    have hcoord_deriv : ∀ s : ℝ,
        HasDerivAt (fun t ↦ (ODE.globalSolution va hva_lip p_a t) 0)
          ((va (ODE.globalSolution va hva_lip p_a s)) 0) s := fun s ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
        (ODE.hasDerivAt_globalSolution va hva_lip p_a s)
    have h0_eq : (ODE.globalSolution va hva_lip p_a 0) 0 = p_a 0 := by simp
    have h1_eq : (ODE.globalSolution va hva_lip p_a 1) 0 = p_a 0 := by
      simpa [hflow] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) heq
    have hc_deriv_pos : 0 < (va (ODE.globalSolution va hva_lip p_a 0)) 0 := by
      simpa [hva_p] using hv_pos
    have hnonneg : ∀ y : EuclideanSpace ℝ (Fin 3), 0 ≤ (va y) 0 := fun y ↦ by
      have hval : (va y) 0 = mriBumpScalar3D (Areg.symm y) := by simp [va, mriBumpVel3D]
      rw [hval]
      exact le_min (boxHat_nonneg _ _) (le_min (boxHat_nonneg _ _) (boxHat_nonneg _ _))
    have hmvt : 0 < ∫ s in (0 : ℝ)..1, (va (ODE.globalSolution va hva_lip p_a s)) 0 := by
      refine intervalIntegral.integral_pos zero_lt_one ?_ (fun s _ ↦ hnonneg _)
        ⟨0, ⟨le_rfl, zero_le_one⟩, hc_deriv_pos⟩
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
        (hva_lip.continuous.comp (ODE.continuous_globalSolution_apply va hva_lip p_a))).continuousOn
    have hftc : ∫ s in (0 : ℝ)..1, (va (ODE.globalSolution va hva_lip p_a s)) 0 =
        (ODE.globalSolution va hva_lip p_a 1) 0 - (ODE.globalSolution va hva_lip p_a 0) 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hcoord_deriv s)
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
          (hva_lip.continuous.comp
            (ODE.continuous_globalSolution_apply va hva_lip p_a))).intervalIntegrable 0 1)
    linarith
  exact ⟨mriBox3D, Ωa, Aa, Ae, Areg, hAreg, τ, K_fwd, K_inv, x₀, rfl,
    hAa_ne, hAe_ne, hAreg_ne, hτ_ne,
    meshVertexTransform_apply Aa Ae Areg hAreg τ x₀,
    by simp, hKf, hKi⟩

end VertexCoordinateMap

end MeshTransformationPipeline

end Papers.arxiv_2305_03020
