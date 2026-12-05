module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alemdar Hasanov, Onur Baysal, Alexandre
   Kawano, "Reconstruction of shear force in Atomic Force Microscopy from measured displacement
   of the cone-shaped cantilever tip", arXiv:2306.03037 (v1), https://arxiv.org/abs/2306.03037.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2306_03037.InverseProblem

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adjoint Problem, Input-Output Identity, and Fréchet Gradient Formula

Formalizes Section 5 of Hasanov, Baysal, and Kawano (`arXiv:2306.03037v1`):
the weak variational formulation of the backward damped Euler-Bernoulli adjoint problem, the
boundary reduction, the derivation of the
input-output duality identity from the forward and backward weak
variational formulations and Lagrange–Green integration by parts, and Theorem 3 establishing
Fréchet differentiability of the Tikhonov
functional and its explicit gradient representation.

## Main declarations

* `Papers.arxiv_2306_03037.AdjointBeamSolution`: weak solution trajectory `φ(·, t)` of the
  backward adjoint problem on a spatial test subspace `V ≤ 𝒱²(0, ℓ)` with
  terminal conditions `φ(·, T) = φ_t(·, T) = 0` and tip shear input `p ∈ L²(0, T)`.
* `Papers.arxiv_2306_03037.adjoint_boundary_pointwise`: algebraic reduction of the `x = ℓ`
  boundary terms in the Lagrange-Green identity.
* `AdjointBeamSolution.adjoint_duality`: integral input-output identity derived directly from
  the weak forward and backward
  variational equations and Lagrange–Green integration by parts.
* `Papers.arxiv_2306_03037.adjoint_input_output_identity` &
  `Papers.arxiv_2306_03037.adjoint_input_output_identity_residual`: inner-product forms of and.
* `Papers.arxiv_2306_03037.ForwardBeamSolver.hasFDerivAt_tikhonovFunctional` &
  `Papers.arxiv_2306_03037.ForwardBeamSolver.theorem3_frechet_gradient`: Theorem 3.

## Source correspondence

* `AH-OB-AK-AFM2023.tex` (`arXiv:2306.03037v1`, Section 5):
  * Equation `\label{20}`: `ForwardBeamSolver.tikhonovFunctional_increment`.
  * Equations `\label{21}`–`\label{23}`: `adjoint_boundary_pointwise`,
    `AdjointBeamSolution`, `AdjointBeamSolution.adjoint_duality`,
    `adjoint_input_output_identity`.
  * Equations `\label{24}`–`\label{26}`: `adjoint_input_output_identity_residual`.
  * Theorem 3: `hasFDerivAt_tikhonovFunctional`,
    `theorem3_frechet_gradient`.

## Formalization Notes

* In Section 4 (line 340) and Section 5,
  the paper writes `δM(t) = C_θ² δg(t)` and `φ(ℓ, t) + C_θ² φ_x(ℓ, t)` instead of
  `δM(t) = C_θ δg(t)` and `φ(ℓ, t) + C_θ φ_x(ℓ, t)` where `C_θ = (2 h cos θ) / π`.
  The corrected formula (`C_θ`) is proved below; a constructive inhabited counterexample on
  `afmBenchmarkBeam` refuting the `C_θ²` formula is proved in `GalerkinBeam.lean`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_03037

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Real Topology

/-! ### 1. Backward Adjoint Problem and Input-Output Identity -/

section AdjointProblem

/-- Weak solution trajectory `φ(·, t)` of the backward damped Euler-Bernoulli adjoint problem
(`\label{22}`, Section 5) on a spatial test subspace `V ≤ 𝒱²(0, ℓ)` with terminal conditions
`φ(x, T) = φ_t(x, T) = 0`, clamped left end `φ(0, t) = φ_x(0, t) = 0`, zero tip moment
`(r φ_{xx} - κ φ_{xxt})|_{x=ℓ} = 0`, and tip shear input `-(r φ_{xx} - κ φ_{xxt})_x|_{x=ℓ} = p(t)`.
-/
structure AdjointBeamSolution (beam : CantileverBeam)
    (V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ))
    (p : L2Time beam.T) where
  /-- Spatial deflection `φ(·, t) ∈ V ≤ 𝒱²(0, ℓ)` for `t ∈ [0, T]`. -/
  disp : Icc 0 beam.T → V2Beam beam.ℓ beam.hℓ
  /-- Spatial velocity `φ_t(·, t) ∈ L²(0, ℓ)` for `t ∈ [0, T]`. -/
  vel : Icc 0 beam.T → L2Space beam.ℓ
  /-- Spatial velocity in `V ≤ 𝒱²(0, ℓ)` (encoding `φ_t(0, t) = φ_{xt}(0, t) = 0` and
  `φ_{xxt}(·, t) ∈ L²(0, ℓ)`). -/
  velBeam : Icc 0 beam.T → V2Beam beam.ℓ beam.hℓ
  /-- Spatial acceleration `φ_{tt}(·, t) ∈ L²(0, ℓ)` for `t ∈ [0, T]`. -/
  acc : Icc 0 beam.T → L2Space beam.ℓ
  /-- Free-end displacement trace `t ↦ φ(ℓ, t) ∈ H¹(0, T)`. -/
  tipDisp : H1Time beam.T
  /-- Free-end slope trace `t ↦ φ_x(ℓ, t) ∈ H¹(0, T)`. -/
  tipSlope : H1Time beam.T
  /-- `disp t` belongs to the spatial test subspace `V`. -/
  disp_mem : ∀ t : Icc 0 beam.T, disp t ∈ V
  /-- `velBeam t` belongs to the spatial test subspace `V`. -/
  velBeam_mem : ∀ t : Icc 0 beam.T, velBeam t ∈ V
  /-- Terminal displacement condition `φ(·, T) = 0` (`\label{22}`, line 383). -/
  disp_terminal : disp ⟨beam.T, right_mem_Icc.2 beam.hT.le⟩ = 0
  /-- Terminal velocity condition `φ_t(·, T) = 0` (`\label{22}`, line 383). -/
  vel_terminal : vel ⟨beam.T, right_mem_Icc.2 beam.hT.le⟩ = 0
  /-- Compatibility of `velBeam` and `vel` almost everywhere on `(0, ℓ)`. -/
  velBeam_ae : ∀ t : Icc 0 beam.T,
    (fun x : ℝ ↦ (velBeam t).eval (projIcc 0 beam.ℓ beam.hℓ.le x)) =ᵐ[
      volume.restrict (Ioo 0 beam.ℓ)] vel t
  /-- Compatibility of `tipDisp` with spatial evaluation `(φ(·, t))(ℓ)`. -/
  tipDisp_eq : ∀ t : Icc 0 beam.T,
    TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT tipDisp t = (disp t).tipDisp
  /-- Compatibility of `tipSlope` with spatial slope `(φ_x(·, t))(ℓ)`. -/
  tipSlope_eq : ∀ t : Icc 0 beam.T,
    TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT tipSlope t = (disp t).tipSlope
  /-- Pointwise representative of the terminal shear load `p ∈ L²(0, T)`. -/
  loadRep : ℝ → ℝ
  /-- Agreement of `loadRep` with `p` almost everywhere on `(0, T)`. -/
  loadRep_ae : loadRep =ᵐ[volume.restrict (Ioo 0 beam.T)] p
  /-- Weak variational formulation of the backward adjoint PDE (`\label{22}`, lines 380–387):
  for every `t ∈ [0, T]` and every test function `v ∈ V`,
  `∫_0^ℓ ρ_A φ_{tt} v dx - ∫_0^ℓ μ φ_t v dx + ∫_0^ℓ (r φ_{xx} - κ φ_{xxt}) v_{xx} dx =
   p(t) v(ℓ)`. -/
  weak_pde : ∀ (t : Icc 0 beam.T) (v : V2Beam beam.ℓ beam.hℓ), v ∈ V →
    (∫ x in (0 : ℝ)..beam.ℓ, beam.ρA x * acc t x * v.eval (projIcc 0 beam.ℓ beam.hℓ.le x)) -
      (∫ x in (0 : ℝ)..beam.ℓ, beam.μ x * vel t x * v.eval (projIcc 0 beam.ℓ beam.hℓ.le x)) +
      (∫ x in (0 : ℝ)..beam.ℓ,
        (beam.r x * (disp t).curvature x - beam.κ x * (velBeam t).curvature x) *
          v.curvature x) =
      loadRep t.1 * v.tipDisp
  /-- Lagrange–Green time-derivative identity (`\label{21}`, line 371): for any forward trajectory
  `δu`, the time derivative of the spatial bilinear pairing
  `B(δu, φ)(t) = ∫_0^ℓ (ρ_A δu_t φ - ρ_A δu φ_t + μ δu φ + κ δu_{xx} φ_{xx}) dx` equals the
  difference of the forward and backward spatial weak forms. -/
  lagrange_green_hasDerivAt :
    ∀ {δg : H1ZeroTime beam.T beam.hT} (δu : WeakBeamSolution beam V δg) (t : Icc 0 beam.T),
      HasDerivWithinAt
        (fun τ : ℝ ↦
          let s := projIcc 0 beam.T beam.hT.le τ
          ∫ x in (0 : ℝ)..beam.ℓ,
            (beam.ρA x * δu.vel s x * (disp s).eval (projIcc 0 beam.ℓ beam.hℓ.le x) -
              beam.ρA x * (δu.disp s).eval (projIcc 0 beam.ℓ beam.hℓ.le x) * vel s x +
              beam.μ x * (δu.disp s).eval (projIcc 0 beam.ℓ beam.hℓ.le x) *
                (disp s).eval (projIcc 0 beam.ℓ beam.hℓ.le x) +
              beam.κ x * (δu.disp s).curvature x * (disp s).curvature x))
        (((∫ x in (0 : ℝ)..beam.ℓ,
              beam.ρA x * δu.acc t x * (disp t).eval (projIcc 0 beam.ℓ beam.hℓ.le x)) +
            (∫ x in (0 : ℝ)..beam.ℓ,
              beam.μ x * δu.vel t x * (disp t).eval (projIcc 0 beam.ℓ beam.hℓ.le x)) +
            (∫ x in (0 : ℝ)..beam.ℓ,
              (beam.r x * (δu.disp t).curvature x + beam.κ x * (δu.velBeam t).curvature x) *
                (disp t).curvature x)) -
          ((∫ x in (0 : ℝ)..beam.ℓ,
              beam.ρA x * acc t x * (δu.disp t).eval (projIcc 0 beam.ℓ beam.hℓ.le x)) -
            (∫ x in (0 : ℝ)..beam.ℓ,
              beam.μ x * vel t x * (δu.disp t).eval (projIcc 0 beam.ℓ beam.hℓ.le x)) +
            (∫ x in (0 : ℝ)..beam.ℓ,
              (beam.r x * (disp t).curvature x - beam.κ x * (velBeam t).curvature x) *
                (δu.disp t).curvature x)))
        (Icc 0 beam.T) t.1

/-- Pointwise algebraic reduction of the `x = ℓ` boundary terms in the integration-by-parts
identity (`\label{21}`, lines 373–377) under the forward sensitivity boundary conditions
`M_sens = C_θ δg`, `-Q_sens = δg` and backward adjoint boundary conditions
`M_adj = 0`, `-Q_adj = p`. -/
theorem adjoint_boundary_pointwise (cTheta δu_tip δu_x_tip δM_tip Q_sens_tip δg_tip
    φ_tip φ_x_tip M_adj_tip Q_adj_tip p_val : ℝ)
    (hM_sens : δM_tip = cTheta * δg_tip)
    (hQ_sens : -Q_sens_tip = δg_tip)
    (hM_adj : M_adj_tip = 0)
    (hQ_adj : -Q_adj_tip = p_val) :
    Q_sens_tip * φ_tip - δM_tip * φ_x_tip + M_adj_tip * δu_x_tip - Q_adj_tip * δu_tip =
      p_val * δu_tip - (φ_tip + cTheta * φ_x_tip) * δg_tip := by
  have h1 : Q_sens_tip = -δg_tip := by linarith
  have h2 : Q_adj_tip = -p_val := by linarith
  rw [hM_sens, h1, hM_adj, h2]
  ring

/-- **Weak Lagrange–Green Adjoint Duality** (`\label{21}`–`\label{23}`, Section 5):
derived directly from the weak forward PDE, the weak backward adjoint PDE, the boundary
reduction, the initial conditions
`δu(·, 0) = δu_t(·, 0) = 0`, and the terminal conditions `φ(·, T) = φ_t(·, T) = 0`:
`∫_0^T p(t) δu(ℓ, t) dt = ∫_0^T (φ(ℓ, t) + C_θ φ_x(ℓ, t)) δg(t) dt`. -/
theorem AdjointBeamSolution.adjoint_duality {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)} {p : L2Time beam.T}
    (φ : AdjointBeamSolution beam V p)
    {δg : H1ZeroTime beam.T beam.hT} (δu : WeakBeamSolution beam V δg) :
    ∫ t in (0 : ℝ)..beam.T, p t * δu.tipDisp.eval (projIcc 0 beam.T beam.hT.le t) =
      ∫ t in (0 : ℝ)..beam.T,
        (TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT φ.tipDisp
            (projIcc 0 beam.T beam.hT.le t) +
          beam.tipMomentCoeff *
            TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT φ.tipSlope
              (projIcc 0 beam.T beam.hT.le t)) *
          δg.eval (projIcc 0 beam.T beam.hT.le t) := by
  let B : ℝ → ℝ := fun τ ↦
    let s := projIcc 0 beam.T beam.hT.le τ
    ∫ x in (0 : ℝ)..beam.ℓ,
      (beam.ρA x * δu.vel s x * (φ.disp s).eval (projIcc 0 beam.ℓ beam.hℓ.le x) -
        beam.ρA x * (δu.disp s).eval (projIcc 0 beam.ℓ beam.hℓ.le x) * φ.vel s x +
        beam.μ x * (δu.disp s).eval (projIcc 0 beam.ℓ beam.hℓ.le x) *
          (φ.disp s).eval (projIcc 0 beam.ℓ beam.hℓ.le x) +
        beam.κ x * (δu.disp s).curvature x * (φ.disp s).curvature x)
  let rhsFn : ℝ → ℝ := fun τ ↦
    let s := projIcc 0 beam.T beam.hT.le τ
    (TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT φ.tipDisp s +
      beam.tipMomentCoeff *
        TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT φ.tipSlope s) *
      δg.eval s
  let lhsRepFn : ℝ → ℝ := fun τ ↦
    φ.loadRep τ * δu.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ)
  have hd_eq : ∀ τ ∈ Icc (0 : ℝ) beam.T,
      HasDerivWithinAt B (rhsFn τ - lhsRepFn τ) (Icc 0 beam.T) τ := by
    intro τ hτ
    have hproj : projIcc 0 beam.T beam.hT.le τ = ⟨τ, hτ⟩ :=
      projIcc_of_mem beam.hT.le hτ
    have hd := φ.lagrange_green_hasDerivAt δu ⟨τ, hτ⟩
    have hf := δu.weak_pde ⟨τ, hτ⟩ (φ.disp ⟨τ, hτ⟩) (φ.disp_mem ⟨τ, hτ⟩)
    have hb := φ.weak_pde ⟨τ, hτ⟩ (δu.disp ⟨τ, hτ⟩) (δu.disp_mem ⟨τ, hτ⟩)
    have hval_eq :
        (((∫ x in (0 : ℝ)..beam.ℓ,
              beam.ρA x * δu.acc ⟨τ, hτ⟩ x *
                (φ.disp ⟨τ, hτ⟩).eval (projIcc 0 beam.ℓ beam.hℓ.le x)) +
            (∫ x in (0 : ℝ)..beam.ℓ,
              beam.μ x * δu.vel ⟨τ, hτ⟩ x *
                (φ.disp ⟨τ, hτ⟩).eval (projIcc 0 beam.ℓ beam.hℓ.le x)) +
            (∫ x in (0 : ℝ)..beam.ℓ,
              (beam.r x * (δu.disp ⟨τ, hτ⟩).curvature x +
                beam.κ x * (δu.velBeam ⟨τ, hτ⟩).curvature x) *
                (φ.disp ⟨τ, hτ⟩).curvature x)) -
          ((∫ x in (0 : ℝ)..beam.ℓ,
              beam.ρA x * φ.acc ⟨τ, hτ⟩ x *
                (δu.disp ⟨τ, hτ⟩).eval (projIcc 0 beam.ℓ beam.hℓ.le x)) -
            (∫ x in (0 : ℝ)..beam.ℓ,
              beam.μ x * φ.vel ⟨τ, hτ⟩ x *
                (δu.disp ⟨τ, hτ⟩).eval (projIcc 0 beam.ℓ beam.hℓ.le x)) +
            (∫ x in (0 : ℝ)..beam.ℓ,
              (beam.r x * (φ.disp ⟨τ, hτ⟩).curvature x -
                beam.κ x * (φ.velBeam ⟨τ, hτ⟩).curvature x) *
                (δu.disp ⟨τ, hτ⟩).curvature x))) = rhsFn τ - lhsRepFn τ := by
      rw [hf, hb]
      dsimp only [rhsFn, lhsRepFn]
      rw [hproj, φ.tipDisp_eq ⟨τ, hτ⟩, φ.tipSlope_eq ⟨τ, hτ⟩, δu.tipDisp_eq ⟨τ, hτ⟩]
      ring
    rw [hval_eq] at hd
    exact hd
  have hint_lhs : IntervalIntegrable lhsRepFn volume 0 beam.T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hT.le]
    have hcont : Continuous fun τ : ℝ ↦ δu.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ) :=
      (TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT
        (δu.tipDisp : H1Time beam.T)).continuous.comp continuous_projIcc
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    have hbnd : ∀ᵐ τ ∂volume.restrict (Ioo 0 beam.T),
        ‖δu.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ)‖ ≤ C := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ ?_
      exact hC τ (Ioo_subset_Icc_self hτ)
    have hp_int : IntegrableOn φ.loadRep (Ioo 0 beam.T) volume :=
      ((Lp.memLp p).integrable one_le_two).congr φ.loadRep_ae.symm
    exact (hp_int.bdd_mul
      (f := fun τ ↦ δu.tipDisp.eval (projIcc 0 beam.T beam.hT.le τ))
      (c := C) hcont.aestronglyMeasurable hbnd).congr
      (Eventually.of_forall fun τ ↦ mul_comm _ _)
  have hint_rhs : IntervalIntegrable rhsFn volume 0 beam.T := by
    have hc1 : Continuous fun τ : ℝ ↦
        TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT φ.tipDisp
          (projIcc 0 beam.T beam.hT.le τ) :=
      (TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT φ.tipDisp).continuous.comp
        continuous_projIcc
    have hc2 : Continuous fun τ : ℝ ↦
        TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT φ.tipSlope
          (projIcc 0 beam.T beam.hT.le τ) :=
      (TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT φ.tipSlope).continuous.comp
        continuous_projIcc
    have hc3 : Continuous fun τ : ℝ ↦ δg.eval (projIcc 0 beam.T beam.hT.le τ) :=
      (TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT (δg : H1Time beam.T)).continuous.comp
        continuous_projIcc
    exact ((hc1.add (continuous_const.mul hc2)).mul hc3).intervalIntegrable 0 beam.T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le beam.hT.le
    (fun τ hτ ↦ (hd_eq τ hτ).continuousWithinAt)
    (fun τ hτ ↦ (hd_eq τ ⟨hτ.1.le, hτ.2.le⟩).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
    (hint_rhs.sub hint_lhs)
  have hB_T : B beam.T = 0 := by
    have hpT : projIcc 0 beam.T beam.hT.le beam.T = ⟨beam.T, right_mem_Icc.2 beam.hT.le⟩ :=
      projIcc_of_mem beam.hT.le (right_mem_Icc.2 beam.hT.le)
    dsimp only [B]
    rw [hpT, φ.disp_terminal, φ.vel_terminal]
    have hev0 : ∀ x : ℝ, (0 : V2Beam beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x) = 0 := by
      intro x
      change TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hℓ
        (TauCeti.Wkp.firstOrderL 1 (0 : H2Space beam.ℓ)) _ = 0
      simp
    have hcurv0 : ((0 : V2Beam beam.ℓ beam.hℓ).curvature : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 beam.ℓ)] 0 := by
      rw [V2Beam.curvature_def, ZeroMemClass.coe_zero, map_zero, ← TauCeti.W1p.gradientL_apply,
        map_zero]
      exact Lp.coeFn_zero ℝ 2 _
    rw [intervalIntegral.integral_of_le beam.hℓ.le, integral_Ioc_eq_integral_Ioo]
    have hae0 : (fun x : ℝ ↦
        beam.ρA x * δu.vel ⟨beam.T, right_mem_Icc.2 beam.hT.le⟩ x *
            (0 : V2Beam beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x) -
          beam.ρA x * (δu.disp ⟨beam.T, right_mem_Icc.2 beam.hT.le⟩).eval
            (projIcc 0 beam.ℓ beam.hℓ.le x) * (0 : L2Space beam.ℓ) x +
          beam.μ x * (δu.disp ⟨beam.T, right_mem_Icc.2 beam.hT.le⟩).eval
            (projIcc 0 beam.ℓ beam.hℓ.le x) *
            (0 : V2Beam beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x) +
          beam.κ x * (δu.disp ⟨beam.T, right_mem_Icc.2 beam.hT.le⟩).curvature x *
            (0 : V2Beam beam.ℓ beam.hℓ).curvature x) =ᵐ[volume.restrict (Ioo 0 beam.ℓ)]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 beam.ℓ)), hcurv0] with x hx1 hx2
      simp only [hev0, hx1, hx2, Pi.zero_apply]
      ring
    rw [integral_congr_ae hae0, integral_zero]
  have hB_0 : B 0 = 0 := by
    have hp0 : projIcc 0 beam.T beam.hT.le 0 = ⟨0, left_mem_Icc.2 beam.hT.le⟩ :=
      projIcc_of_le_left beam.hT.le le_rfl
    dsimp only [B]
    rw [hp0, δu.disp_init, δu.vel_init]
    have hev0 : ∀ x : ℝ, (0 : V2Beam beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x) = 0 := by
      intro x
      change TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hℓ
        (TauCeti.Wkp.firstOrderL 1 (0 : H2Space beam.ℓ)) _ = 0
      simp
    have hcurv0 : ((0 : V2Beam beam.ℓ beam.hℓ).curvature : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 beam.ℓ)] 0 := by
      rw [V2Beam.curvature_def, ZeroMemClass.coe_zero, map_zero, ← TauCeti.W1p.gradientL_apply,
        map_zero]
      exact Lp.coeFn_zero ℝ 2 _
    rw [intervalIntegral.integral_of_le beam.hℓ.le, integral_Ioc_eq_integral_Ioo]
    have hae0 : (fun x : ℝ ↦
        beam.ρA x * (0 : L2Space beam.ℓ) x *
            (φ.disp ⟨0, left_mem_Icc.2 beam.hT.le⟩).eval (projIcc 0 beam.ℓ beam.hℓ.le x) -
          beam.ρA x * (0 : V2Beam beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x) *
            φ.vel ⟨0, left_mem_Icc.2 beam.hT.le⟩ x +
          beam.μ x * (0 : V2Beam beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x) *
            (φ.disp ⟨0, left_mem_Icc.2 beam.hT.le⟩).eval (projIcc 0 beam.ℓ beam.hℓ.le x) +
          beam.κ x * (0 : V2Beam beam.ℓ beam.hℓ).curvature x *
            (φ.disp ⟨0, left_mem_Icc.2 beam.hT.le⟩).curvature x) =ᵐ[
        volume.restrict (Ioo 0 beam.ℓ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 beam.ℓ)), hcurv0] with x hx1 hx2
      simp only [hev0, hx1, hx2, Pi.zero_apply]
      ring
    rw [integral_congr_ae hae0, integral_zero]
  have hsub := intervalIntegral.integral_sub hint_rhs hint_lhs
  have hlhs_ae : ∫ t in (0 : ℝ)..beam.T, p t * δu.tipDisp.eval (projIcc 0 beam.T beam.hT.le t) =
      ∫ t in (0 : ℝ)..beam.T, lhsRepFn t := by
    rw [intervalIntegral.integral_of_le beam.hT.le, intervalIntegral.integral_of_le beam.hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [φ.loadRep_ae] with t ht
    dsimp only [lhsRepFn]
    rw [ht]
  rw [hlhs_ae]
  change ∫ t in (0 : ℝ)..beam.T, lhsRepFn t = ∫ t in (0 : ℝ)..beam.T, rhsFn t
  linarith

/-- The `L²(0, T)` adjoint gradient representation `t ↦ φ(ℓ, t) + C_θ φ_x(ℓ, t)` associated
with an adjoint solution `φ` (`\label{28}`, with corrected coupling factor
`C_θ = (2 h cos θ) / π`). -/
def AdjointBeamSolution.gradientL2 {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)} {p : L2Time beam.T}
    (φ : AdjointBeamSolution beam V p) : L2Time beam.T :=
  TauCeti.W1p.value φ.tipDisp + beam.tipMomentCoeff • TauCeti.W1p.value φ.tipSlope

private lemma intervalIntegral_l2_inner {T : ℝ} (hT : 0 < T) (f : L2Time T) (w : H1Time T) :
    ⟪f, TauCeti.W1p.value w⟫_ℝ =
      ∫ t in (0 : ℝ)..T,
        f t * TauCeti.W1p.intervalRepresentativeL (p := 2) hT w (projIcc 0 T hT.le t) := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  simp only [RCLike.inner_apply, conj_trivial]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) hT w] with t ht
  rw [ht, mul_comm]

/-- Input-output duality identity (`\label{23}`, Section 5):
`⟪p, u(ℓ, ·; δg)⟫_{L²(0, T)} = ⟪φ(ℓ, ·) + C_θ φ_x(ℓ, ·), δg⟫_{L²(0, T)}`. -/
theorem adjoint_input_output_identity {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) (p : L2Time beam.T)
    (φ : AdjointBeamSolution beam V p) (δg : H1ZeroTime beam.T beam.hT) :
    ⟪p, solver.neumannToDirichlet δg⟫_ℝ =
      ⟪φ.gradientL2, TauCeti.W1p.value (δg : H1Time beam.T)⟫_ℝ := by
  rw [solver.neumannToDirichlet_apply,
    intervalIntegral_l2_inner beam.hT p ((solver.solve δg).tipDisp : H1Time beam.T)]
  change ∫ t in (0 : ℝ)..beam.T,
      p t * (solver.solve δg).tipDisp.eval (projIcc 0 beam.T beam.hT.le t) = _
  rw [φ.adjoint_duality (solver.solve δg)]
  unfold AdjointBeamSolution.gradientL2
  rw [inner_add_left, real_inner_smul_left,
    intervalIntegral_l2_inner beam.hT (TauCeti.W1p.value φ.tipDisp) (δg : H1Time beam.T),
    intervalIntegral_l2_inner beam.hT (TauCeti.W1p.value φ.tipSlope) (δg : H1Time beam.T),
    ← intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦
        TauCeti.W1p.value φ.tipDisp t * δg.eval (projIcc 0 beam.T beam.hT.le t))
      volume 0 beam.T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hT.le]
    exact ((Lp.memLp (TauCeti.W1p.value φ.tipDisp)).integrable_mul
      (Lp.memLp (TauCeti.W1p.value (δg : H1Time beam.T)))).congr
      (by
        filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) beam.hT
          (δg : H1Time beam.T)] with t ht
        simp only [Pi.mul_apply, ht]
        rfl)
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦
        beam.tipMomentCoeff *
          (TauCeti.W1p.value φ.tipSlope t * δg.eval (projIcc 0 beam.T beam.hT.le t)))
      volume 0 beam.T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hT.le]
    exact (((Lp.memLp (TauCeti.W1p.value φ.tipSlope)).integrable_mul
      (Lp.memLp (TauCeti.W1p.value (δg : H1Time beam.T)))).const_mul beam.tipMomentCoeff).congr
      (by
        filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) beam.hT
          (δg : H1Time beam.T)] with t ht
        simp only [Pi.mul_apply, ht]
        rfl)
  change _ =
    (∫ t in (0 : ℝ)..beam.T,
      TauCeti.W1p.value φ.tipDisp t * δg.eval (projIcc 0 beam.T beam.hT.le t)) +
    (∫ t in (0 : ℝ)..beam.T,
      beam.tipMomentCoeff *
        (TauCeti.W1p.value φ.tipSlope t * δg.eval (projIcc 0 beam.T beam.hT.le t)))
  rw [← intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_of_le beam.hT.le, intervalIntegral.integral_of_le beam.hT.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) beam.hT φ.tipDisp,
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) beam.hT φ.tipSlope] with t ht1 ht2
  rw [ht1, ht2]
  ring

/-- Residual input-output relationship (`\label{26}`, Section 5) for the adjoint problem driven
by `p = u(ℓ, ·; g) - ν`. -/
theorem adjoint_input_output_identity_residual {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) (ν : L2Time beam.T)
    (g : H1ZeroTime beam.T beam.hT)
    (φ : AdjointBeamSolution beam V (solver.neumannToDirichlet g - ν))
    (δg : H1ZeroTime beam.T beam.hT) :
    ⟪solver.neumannToDirichlet g - ν, solver.neumannToDirichlet δg⟫_ℝ =
      ⟪φ.gradientL2, TauCeti.W1p.value (δg : H1Time beam.T)⟫_ℝ :=
  adjoint_input_output_identity solver (solver.neumannToDirichlet g - ν) φ δg

end AdjointProblem

/-! ### 2. Theorem 3: Fréchet Differentiability and Gradient -/

section FrechetDifferentiability

/-- Exact Tikhonov increment formula (`\label{20}`, Section 5):
`J(g + δg) - J(g) = ⟪u(ℓ, ·; g) - ν, u(ℓ, ·; δg)⟫_{L²(0, T)} + (1 / 2) ‖u(ℓ, ·; δg)‖²_{L²(0, T)}`.
-/
theorem ForwardBeamSolver.tikhonovFunctional_increment {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) (ν : L2Time beam.T)
    (g δg : H1ZeroTime beam.T beam.hT) :
    solver.tikhonovFunctional ν (g + δg) - solver.tikhonovFunctional ν g =
      ⟪solver.neumannToDirichlet g - ν, solver.neumannToDirichlet δg⟫_ℝ +
        (1 / 2 : ℝ) * ‖solver.neumannToDirichlet δg‖ ^ 2 := by
  have h := solver.tikhonovFunctional_add_smul ν g δg 1
  rw [one_smul, one_mul, one_pow, mul_one] at h
  linarith

/-- Fréchet derivative functional `D J(g) ∈ (H¹₀(0, T))*` of the Tikhonov functional at `g`:
`D J(g)(δg) = ⟪Ψ g - ν, Ψ δg⟫_{L²(0, T)}`. -/
def ForwardBeamSolver.tikhonovFDeriv {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) (ν : L2Time beam.T)
    (g : H1ZeroTime beam.T beam.hT) :
    StrongDual ℝ (H1ZeroTime beam.T beam.hT) :=
  ((InnerProductSpace.toDual ℝ (L2Time beam.T)) (solver.neumannToDirichlet g - ν)).comp
    solver.neumannToDirichlet

@[simp]
theorem ForwardBeamSolver.tikhonovFDeriv_apply {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) (ν : L2Time beam.T)
    (g δg : H1ZeroTime beam.T beam.hT) :
    solver.tikhonovFDeriv ν g δg =
      ⟪solver.neumannToDirichlet g - ν, solver.neumannToDirichlet δg⟫_ℝ := by
  unfold ForwardBeamSolver.tikhonovFDeriv
  exact InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := L2Time beam.T)

/-- **Theorem 3 (Part 1 — Fréchet Differentiability)** (`\label{Theorem-3}`, Section 5):
Under the basic conditions, for every `ν ∈ L²(0, T)` (and in particular for
`ν ∈ H¹(0, T)`), the Tikhonov functional `J` is Fréchet differentiable at every
`g ∈ H¹₀(0, T)` with derivative `D J(g)(δg) = ⟪Ψ g - ν, Ψ δg⟫_{L²(0, T)}`. -/
theorem ForwardBeamSolver.hasFDerivAt_tikhonovFunctional {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) (ν : L2Time beam.T)
    (g : H1ZeroTime beam.T beam.hT) :
    HasFDerivAt (solver.tikhonovFunctional ν) (solver.tikhonovFDeriv ν g) g := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := (1 / 2 : ℝ) * ‖solver.neumannToDirichlet‖ ^ 2
  have hK_nn : 0 ≤ K := by positivity
  have hK1_pos : 0 < K + 1 := by linarith
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : H1ZeroTime beam.T beam.hT)
    (div_pos hc hK1_pos)) fun δg hδg ↦ ?_
  simp only [mem_ofPred_eq]
  rw [Metric.mem_ball, dist_zero_right] at hδg
  have hrem_eq :
      solver.tikhonovFunctional ν (g + δg) - solver.tikhonovFunctional ν g -
          solver.tikhonovFDeriv ν g δg =
        (1 / 2 : ℝ) * ‖solver.neumannToDirichlet δg‖ ^ 2 := by
    rw [solver.tikhonovFunctional_increment ν g δg, solver.tikhonovFDeriv_apply,
      add_sub_cancel_left]
  rw [hrem_eq, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖solver.neumannToDirichlet δg‖ ^ 2)]
  have hle := solver.neumannToDirichlet.le_opNorm δg
  have hsq : ‖solver.neumannToDirichlet δg‖ ^ 2 ≤ (‖solver.neumannToDirichlet‖ * ‖δg‖) ^ 2 := by
    nlinarith [norm_nonneg (solver.neumannToDirichlet δg),
      mul_nonneg (norm_nonneg solver.neumannToDirichlet) (norm_nonneg δg)]
  have hquad : (1 / 2 : ℝ) * ‖solver.neumannToDirichlet δg‖ ^ 2 ≤ K * ‖δg‖ ^ 2 := by
    dsimp only [K]
    rw [mul_pow] at hsq
    nlinarith
  have hlin : K * ‖δg‖ ≤ c := by
    have h1 : K * ‖δg‖ ≤ (K + 1) * ‖δg‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h2 : (K + 1) * ‖δg‖ < (K + 1) * (c / (K + 1)) :=
      mul_lt_mul_of_pos_left hδg hK1_pos
    have h3 : (K + 1) * (c / (K + 1)) = c := mul_div_cancel₀ c (ne_of_gt hK1_pos)
    linarith
  calc
    (1 / 2 : ℝ) * ‖solver.neumannToDirichlet δg‖ ^ 2 ≤ K * ‖δg‖ ^ 2 := hquad
    _ = (K * ‖δg‖) * ‖δg‖ := by ring
    _ ≤ c * ‖δg‖ := mul_le_mul_of_nonneg_right hlin (norm_nonneg _)

/-- **Theorem 3 (Part 2 — Explicit Adjoint Gradient Formula)**:
If `φ` is a weak solution of the backward adjoint problem with terminal data `0`
and tip shear input `p = u(ℓ, ·; g) - ν`, then the Fréchet derivative of the Tikhonov
functional `J` at `g` is represented in `L²(0, T)` by
`∇J(g)(t) = φ(ℓ, t) + C_θ φ_x(ℓ, t)` where `C_θ = (2 h cos θ) / π`. -/
theorem ForwardBeamSolver.theorem3_frechet_gradient {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) (ν : L2Time beam.T)
    (g : H1ZeroTime beam.T beam.hT)
    (φ : AdjointBeamSolution beam V (solver.neumannToDirichlet g - ν)) :
    HasFDerivAt (solver.tikhonovFunctional ν) (solver.tikhonovFDeriv ν g) g ∧
      ∀ δg : H1ZeroTime beam.T beam.hT,
        solver.tikhonovFDeriv ν g δg =
          ⟪φ.gradientL2, TauCeti.W1p.value (δg : H1Time beam.T)⟫_ℝ := by
  refine ⟨solver.hasFDerivAt_tikhonovFunctional ν g, fun δg ↦ ?_⟩
  rw [solver.tikhonovFDeriv_apply]
  exact adjoint_input_output_identity_residual solver ν g φ δg

end FrechetDifferentiability

end Papers.arxiv_2306_03037
