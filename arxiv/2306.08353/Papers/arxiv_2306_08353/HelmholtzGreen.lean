module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Lee, Yun-Feng Lo, Jen-Ming Wu,
   Min-Hsiu Hsieh, "Characterizing First Arrival Position Channels: Noise Distribution and
   Capacity Analysis", arXiv:2306.08353 (v1), https://arxiv.org/abs/2306.08353. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08353.GreenFramework

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Helmholtz Gauge Transform and 2D/3D Planar Green Kernels (`arXiv:2306.08353v1`, Appendix D)

This module formalizes the exponential drift-factor Helmholtz gauge transform and the concrete 2D
linear and 3D planar half-space Green kernels from Appendix D (`Appendix0.tex`, lines 10–316) of
Lee, Lo, Wu, and Hsieh (`arXiv:2306.08353v1`) under standard Lean axioms:

- Exponential drift factor `driftFactor`, modified Helmholtz operator `helmholtzOp`, classical
  Helmholtz Dirichlet BVP `SolvesHelmholtzDirichletBVP`, operator gauge equivalence
  `solvesEllipticDirichletBVP_iff_solvesHelmholtzDirichletBVP`, and drift-gauged Green boundary
  kernel transformation `integral_driftGaugeGreen_boundary_eq`,
- Mirror reflection `planarReflectedPoint` across `rxHyperplane d`, repaired 2D modified Helmholtz
  half-space Green kernel `helmholtzGreen2D` and drift-diffusion Green kernel
  `driftDiffusionGreen2D`, normal-derivative identity
  `abs_greenNormalDeriv_driftDiffusionGreen2D_eq_fapDensity`, and unconditional 2D stopped
  half-space expectation `integral_stopped_channelHalfSpace_eq_driftDiffusionGreen2D`,
- 3D Yukawa-image modified Helmholtz half-space Green kernel `helmholtzGreen3D` and
  drift-diffusion Green kernel `driftDiffusionGreen3D`, normal-derivative identity
  `abs_greenNormalDeriv_driftDiffusionGreen3D_eq_fapDensity`, and unconditional 3D stopped
  half-space expectation `integral_stopped_channelHalfSpace_eq_driftDiffusionGreen3D`.

## Main declarations

- `Papers.arxiv_2306_08353.driftFactor`, `Papers.arxiv_2306_08353.helmholtzOp`,
  `Papers.arxiv_2306_08353.SolvesHelmholtzDirichletBVP`,
  `Papers.arxiv_2306_08353.helmholtzOp_driftFactor_mul_eq_isotropicDiffusionOp`,
  `Papers.arxiv_2306_08353.solvesEllipticDirichletBVP_iff_solvesHelmholtzDirichletBVP`
- `Papers.arxiv_2306_08353.driftGaugeGreen`,
  `Papers.arxiv_2306_08353.abs_greenNormalDeriv_driftGaugeGreen`,
  `Papers.arxiv_2306_08353.integral_driftGaugeGreen_boundary_eq`
- `Papers.arxiv_2306_08353.planarReflectedPoint`, `Papers.arxiv_2306_08353.helmholtzGreen2D`,
  `Papers.arxiv_2306_08353.driftDiffusionGreen2D`,
  `Papers.arxiv_2306_08353.abs_greenNormalDeriv_driftDiffusionGreen2D_eq_fapDensity`,
  `Papers.arxiv_2306_08353.integral_stopped_channelHalfSpace_eq_driftDiffusionGreen2D`
- `Papers.arxiv_2306_08353.helmholtzGreen3D`,
  `Papers.arxiv_2306_08353.driftDiffusionGreen3D`,
  `Papers.arxiv_2306_08353.abs_greenNormalDeriv_driftDiffusionGreen3D_eq_fapDensity`,
  `Papers.arxiv_2306_08353.integral_stopped_channelHalfSpace_eq_driftDiffusionGreen3D`

## Source correspondence

- `Appendix0.tex`, lines 10–88 (exponential drift gauge transform).
- `Appendix0.tex`, lines 90–234 (2D linear receiver Green kernel and arbitrary-drift FAP density).
  Note: `Appendix0.tex`, line 121 writes `ρ₂ := √((x₂ - ξ)² + (x₂ + η)²)`
  (`helmholtzGreen2DLiteralRho2`,
  which fails to vanish on `rxHyperplane 1`, witnessed by
  `helmholtzGreen2DLiteralRho2_counterexample`);
  `helmholtzGreen2D` uses `planarReflectedPoint y` so `ρ₂ = √((x₁ - ξ)² + (x₂ + η)²)` (see
  `README.md#formalization-notes` §2).
- `Appendix0.tex`, lines 243–316 (3D planar receiver Green kernel and arbitrary-drift FAP density).
-/

public section
noncomputable section
namespace Papers.arxiv_2306_08353

open Filter InformationTheory InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory
  Real Set TauCeti
open scoped BigOperators ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Part 1: Exponential Drift-Factor Helmholtz Gauge Transform (`Appendix0.tex`, lines 10–88) -/
section HelmholtzGauge
variable {D : ℕ}

/-- Exponential drift factor `γ(x) = exp ⟪u, x⟫_ℝ` for normalized drift `u ∈ ℝ^D`. -/
def driftFactor (u x : EuclideanSpace ℝ (Fin D)) : ℝ := Real.exp ⟪u, x⟫_ℝ
theorem driftFactor_def (u : EuclideanSpace ℝ (Fin D)) :
    driftFactor u = fun x ↦ Real.exp ⟪u, x⟫_ℝ := by rfl
@[simp, grind =] theorem driftFactor_apply (u x : EuclideanSpace ℝ (Fin D)) :
    driftFactor u x = Real.exp ⟪u, x⟫_ℝ := by rfl
/-- Positivity of `driftFactor u x` for all `u, x ∈ ℝ^D`. -/
theorem driftFactor_pos (u x : EuclideanSpace ℝ (Fin D)) : 0 < driftFactor u x := Real.exp_pos _
/-- Unit value `driftFactor u 0 = 1` at the origin. -/
theorem driftFactor_zero (u : EuclideanSpace ℝ (Fin D)) : driftFactor u 0 = 1 := by simp

/-- Modified Helmholtz operator `Ã ψ(x) = Δ ψ(x) - s² ψ(x)` on `ℝ^D`. -/
def helmholtzOp (s : ℝ) (ψ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  Δ ψ x - s ^ 2 * ψ x
theorem helmholtzOp_def (s : ℝ) (ψ : EuclideanSpace ℝ (Fin D) → ℝ) :
    helmholtzOp s ψ = fun x ↦ Δ ψ x - s ^ 2 * ψ x := by rfl
@[simp, grind =] theorem helmholtzOp_apply (s : ℝ) (ψ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : helmholtzOp s ψ x = Δ ψ x - s ^ 2 * ψ x := by rfl

/-- Classical solution predicate for the modified Helmholtz Dirichlet boundary value problem
`Δ ψ - s² ψ = 0` in `U` with boundary data `ψ = gTilde` on `frontier U`. -/
def SolvesHelmholtzDirichletBVP (U : Set (EuclideanSpace ℝ (Fin D))) (s : ℝ)
    (gTilde ψ : EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  ContinuousOn ψ (closure U) ∧ (∀ x ∈ U, helmholtzOp s ψ x = 0) ∧
    (∀ y ∈ frontier U, ψ y = gTilde y)
@[simp, grind =] theorem solvesHelmholtzDirichletBVP_iff (U : Set (EuclideanSpace ℝ (Fin D)))
    (s : ℝ) (gTilde ψ : EuclideanSpace ℝ (Fin D) → ℝ) : SolvesHelmholtzDirichletBVP U s gTilde ψ ↔
      ContinuousOn ψ (closure U) ∧ (∀ x ∈ U, helmholtzOp s ψ x = 0) ∧
        (∀ y ∈ frontier U, ψ y = gTilde y) := by rfl

private lemma hasGradientAt_driftFactor (u x : EuclideanSpace ℝ (Fin D)) :
    HasGradientAt (driftFactor u) (driftFactor u x • u) x := by
  rw [driftFactor_def]; exact (Real.hasDerivAt_exp ⟪u, x⟫_ℝ).comp_hasGradientAt
    (hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ u).hasFDerivAt)
private lemma laplacian_driftFactor (u x : EuclideanSpace ℝ (Fin D)) :
    Δ (driftFactor u) x = ‖u‖ ^ 2 * driftFactor u x := by
  let q : EuclideanSpace ℝ (Fin D) → ℝ := innerSL ℝ u
  have hf1 : fderiv ℝ q = fun _ ↦ innerSL ℝ u := funext fun _ ↦ (innerSL ℝ u).fderiv
  have hq_lap : Δ q x = 0 := by rw [TauCeti.laplacian_eq_traceL, hf1, fderiv_const_apply, map_zero]
  have hcomp := ContDiffAt.laplacian_comp (F := Real.exp) (q := q) (x := x)
    Real.contDiff_exp.contDiffAt (innerSL ℝ u).contDiff.contDiffAt
  have hd2 : deriv (deriv Real.exp) (q x) = Real.exp ⟪u, x⟫_ℝ := by
    rw [Real.deriv_exp, Real.deriv_exp]; rfl
  have hd1 : deriv Real.exp (q x) = Real.exp ⟪u, x⟫_ℝ := by rw [Real.deriv_exp]; rfl
  change Δ (Real.exp ∘ q) x = _; rw [hcomp, hd2, hd1,
    (hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ u).hasFDerivAt).gradient, hq_lap,
    driftFactor_apply]; ring
private lemma normalizedDrift_eq_smul (v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) :
    normalizedDrift v σ₀ = (σ₀ ^ 2)⁻¹ • v := by ext i; simp [div_eq_inv_mul]

/-- Pointwise Helmholtz gauge identity for `C²` functions under normalized drift `u`. -/
theorem helmholtzOp_driftFactor_mul (u : EuclideanSpace ℝ (Fin D))
    {ϕ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)} (hϕ : ContDiffAt ℝ 2 ϕ x) :
    helmholtzOp ‖u‖ (fun z ↦ driftFactor u z * ϕ z) x =
      driftFactor u x * (Δ ϕ x + 2 * ⟪u, ∇ ϕ x⟫_ℝ) := by
  have hdf : ContDiffAt ℝ 2 (driftFactor u) x :=
    (Real.contDiff_exp.comp (innerSL ℝ u).contDiff).contDiffAt
  rw [helmholtzOp_apply, hdf.laplacian_fun_mul hϕ, (hasGradientAt_driftFactor u x).gradient,
    laplacian_driftFactor, inner_smul_left, RCLike.conj_to_real]; ring

/-- Pointwise operator gauge identity relating `helmholtzOp ‖normalizedDrift v σ₀‖` on
`driftFactor (normalizedDrift v σ₀) * ϕ` to `isotropicDiffusionOp v σ₀ ϕ` for `σ₀ ≠ 0`. -/
theorem helmholtzOp_driftFactor_mul_eq_isotropicDiffusionOp (v : EuclideanSpace ℝ (Fin D))
    {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) {ϕ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hϕ : ContDiffAt ℝ 2 ϕ x) : helmholtzOp ‖normalizedDrift v σ₀‖
      (fun z ↦ driftFactor (normalizedDrift v σ₀) z * ϕ z) x =
      (2 / σ₀ ^ 2) * driftFactor (normalizedDrift v σ₀) x * isotropicDiffusionOp v σ₀ ϕ x := by
  rw [helmholtzOp_driftFactor_mul (normalizedDrift v σ₀) hϕ, isotropicDiffusionOp_apply,
    normalizedDrift_eq_smul, inner_smul_left, RCLike.conj_to_real]; field_simp [pow_ne_zero 2 hσ₀]

/-- Unit-volatility specialization (`σ₀ = 1`) of the Helmholtz operator gauge identity. -/
theorem helmholtzOp_driftFactor_mul_unit_volatility (v : EuclideanSpace ℝ (Fin D))
    {ϕ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)} (hϕ : ContDiffAt ℝ 2 ϕ x) :
    helmholtzOp ‖v‖ (fun z ↦ driftFactor v z * ϕ z) x =
      2 * driftFactor v x * isotropicDiffusionOp v 1 ϕ x := by
  have hv1 : normalizedDrift v 1 = v := by rw [normalizedDrift_eq_smul]; simp
  simpa [hv1] using helmholtzOp_driftFactor_mul_eq_isotropicDiffusionOp v one_ne_zero hϕ

/-- Equivalence between the constant-drift isotropic elliptic Dirichlet BVP and the modified
Helmholtz Dirichlet BVP under multiplication by `driftFactor (normalizedDrift v σ₀)`. -/
theorem solvesEllipticDirichletBVP_iff_solvesHelmholtzDirichletBVP
    {U : Set (EuclideanSpace ℝ (Fin D))} (v : EuclideanSpace ℝ (Fin D)) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0)
    (g : EuclideanSpace ℝ (Fin D) → ℝ) {ϕ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hϕ : ∀ x ∈ U, ContDiffAt ℝ 2 ϕ x) :
    SolvesEllipticDirichletBVP U v σ₀ g ϕ ↔ SolvesHelmholtzDirichletBVP U ‖normalizedDrift v σ₀‖
      (fun y ↦ driftFactor (normalizedDrift v σ₀) y * g y)
      (fun x ↦ driftFactor (normalizedDrift v σ₀) x * ϕ x) := by
  let u := normalizedDrift v σ₀
  have hdf_c : Continuous (driftFactor u) := Real.continuous_exp.comp (innerSL ℝ u).continuous
  have hdf_i : Continuous (driftFactor (-u)) := Real.continuous_exp.comp (innerSL ℝ (-u)).continuous
  rw [solvesEllipticDirichletBVP_iff, solvesHelmholtzDirichletBVP_iff]
  refine ⟨fun ⟨hc, hpde, hbd⟩ ↦
      ⟨hdf_c.continuousOn.mul hc, fun x hx ↦ ?_, fun y hy ↦ by rw [hbd y hy]⟩,
    fun ⟨hc, hpde, hbd⟩ ↦
      ⟨?_, fun x hx ↦ ?_, fun y hy ↦ mul_left_cancel₀ (driftFactor_pos u y).ne' (hbd y hy)⟩⟩
  · rw [helmholtzOp_driftFactor_mul_eq_isotropicDiffusionOp v hσ₀ (hϕ x hx), hpde x hx, mul_zero]
  · refine (hdf_i.continuousOn.mul hc).congr fun x _ ↦ ?_; dsimp only [Pi.mul_apply, u]
    rw [driftFactor_apply, driftFactor_apply, inner_neg_left, Real.exp_neg,
      inv_mul_cancel_left₀ (Real.exp_ne_zero _)]
  · have h := hpde x hx
    rw [helmholtzOp_driftFactor_mul_eq_isotropicDiffusionOp v hσ₀ (hϕ x hx)] at h
    exact (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (div_ne_zero two_ne_zero (pow_ne_zero 2 hσ₀)) (driftFactor_pos u x).ne')

/-- Drift-gauged elliptic Green kernel `G(x, y) = exp ⟪u, y - x⟫_ℝ * GTilde(x, y)`. -/
def driftGaugeGreen (u : EuclideanSpace ℝ (Fin D))
    (GTilde : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (x y : EuclideanSpace ℝ (Fin D)) : ℝ := Real.exp ⟪u, y - x⟫_ℝ * GTilde x y
theorem driftGaugeGreen_def (u : EuclideanSpace ℝ (Fin D))
    (GTilde : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ) :
    driftGaugeGreen u GTilde = fun x y ↦ Real.exp ⟪u, y - x⟫_ℝ * GTilde x y := by rfl
@[simp, grind =] theorem driftGaugeGreen_apply (u : EuclideanSpace ℝ (Fin D))
    (GTilde : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (x y : EuclideanSpace ℝ (Fin D)) :
    driftGaugeGreen u GTilde x y = Real.exp ⟪u, y - x⟫_ℝ * GTilde x y := by rfl

/-- Outward-normal derivative gauge formula at boundary points where `GTilde x y = 0`. -/
theorem greenNormalDeriv_driftGaugeGreen (u : EuclideanSpace ℝ (Fin D))
    {GTilde : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    (normalVec : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    {x y : EuclideanSpace ℝ (Fin D)} (hzero : GTilde x y = 0)
    (hdiff : DifferentiableAt ℝ (GTilde x) y) :
    greenNormalDeriv (driftGaugeGreen u GTilde) normalVec x y =
      Real.exp ⟪u, y - x⟫_ℝ * greenNormalDeriv GTilde normalVec x y := by
  rw [greenNormalDeriv_apply, greenNormalDeriv_apply]
  have hexp : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin D) ↦ Real.exp ⟪u, z - x⟫_ℝ) y :=
    Real.differentiable_exp.differentiableAt.comp y
      ((innerSL ℝ u).differentiableAt.comp y (differentiableAt_id.sub (differentiableAt_const x)))
  have hfn : driftGaugeGreen u GTilde x = (fun z ↦ Real.exp ⟪u, z - x⟫_ℝ) * GTilde x :=
    funext fun z ↦ driftGaugeGreen_apply u GTilde x z
  rw [hfn, (hexp.hasFDerivAt.mul hdiff.hasFDerivAt).fderiv]; simp [hzero]

/-- Absolute outward-normal derivative gauge identity at boundary points where `GTilde x y = 0`. -/
theorem abs_greenNormalDeriv_driftGaugeGreen (u : EuclideanSpace ℝ (Fin D))
    {GTilde : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    (normalVec : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    {x y : EuclideanSpace ℝ (Fin D)} (hzero : GTilde x y = 0)
    (hdiff : DifferentiableAt ℝ (GTilde x) y) :
    |greenNormalDeriv (driftGaugeGreen u GTilde) normalVec x y| =
      Real.exp ⟪u, y - x⟫_ℝ * |greenNormalDeriv GTilde normalVec x y| := by
  rw [greenNormalDeriv_driftGaugeGreen u normalVec hzero hdiff, abs_mul,
    abs_of_pos (Real.exp_pos _)]

/-- Boundary integral representation transformation pulling `driftFactor u` into the drift-gauged
Green normal derivative. -/
theorem integral_driftGaugeGreen_boundary_eq (u : EuclideanSpace ℝ (Fin D))
    {GTilde : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    (normalVec : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (μ : Measure (EuclideanSpace ℝ (Fin D))) (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D))
    (hbdry : ∀ᵐ y ∂μ, GTilde x y = 0 ∧ DifferentiableAt ℝ (GTilde x) y) :
    Real.exp (-⟪u, x⟫_ℝ) *
        ∫ y, |greenNormalDeriv GTilde normalVec x y| * (driftFactor u y * g y) ∂μ =
      ∫ y, |greenNormalDeriv (driftGaugeGreen u GTilde) normalVec x y| * g y ∂μ := by
  rw [← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [hbdry] with y ⟨hz, hd⟩
  rw [abs_greenNormalDeriv_driftGaugeGreen u normalVec hz hd, driftFactor_apply, inner_sub_right,
    Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]; ring
end HelmholtzGauge

/-! ### Part 2: Planar Reflection & 2D Linear Receiver (`Appendix0.tex`, lines 90–234) -/
section PlanarReflectionAnd2D
variable {d : ℕ}

private lemma mem_rxHyperplane_iff {y : EuclideanSpace ℝ (Fin (d + 1))} :
    y ∈ rxHyperplane d ↔ verticalPart y = 0 := by rfl
private lemma mem_channelHalfSpace_iff' {y : EuclideanSpace ℝ (Fin (d + 1))} :
    y ∈ channelHalfSpace d ↔ 0 < verticalPart y := by rfl
private lemma joinAmbient_sub (xPar yPar : EuclideanSpace ℝ (Fin d)) (xVert yVert : ℝ) :
    joinAmbient xPar xVert - joinAmbient yPar yVert =
      joinAmbient (xPar - yPar) (xVert - yVert) := by
  rw [← joinAmbient_parallelPart_verticalPart (joinAmbient xPar xVert - joinAmbient yPar yVert)]
  congr 1
  · ext i; rw [parallelPart_apply, PiLp.sub_apply, PiLp.sub_apply, ← parallelPart_apply,
      ← parallelPart_apply, parallelPart_joinAmbient, parallelPart_joinAmbient]
  · rw [verticalPart_apply, PiLp.sub_apply, ← verticalPart_apply, ← verticalPart_apply,
      verticalPart_joinAmbient, verticalPart_joinAmbient]
private lemma norm_joinAmbient_zero_sub_eq (xPar yPar : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    √(‖yPar - xPar‖ ^ 2 + lam ^ 2) = ‖joinAmbient yPar 0 - joinAmbient xPar lam‖ := by
  conv_rhs => rw [← sqrt_sq (norm_nonneg _), joinAmbient_sub, norm_sq_joinAmbient]
  congr 1; ring
private lemma norm_joinAmbient_zero_sub_pos (xPar yPar : EuclideanSpace ℝ (Fin d)) {lam : ℝ}
    (hlam : 0 < lam) : 0 < ‖joinAmbient yPar 0 - joinAmbient xPar lam‖ := by
  rw [← norm_joinAmbient_zero_sub_eq]; exact sqrt_pos.mpr (by positivity)
private lemma inner_joinAmbient_zero_sub (u : EuclideanSpace ℝ (Fin (d + 1)))
    (xPar yPar : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    ⟪parallelPart u, yPar - xPar⟫_ℝ - verticalPart u * lam =
      ⟪u, joinAmbient yPar 0 - joinAmbient xPar lam⟫_ℝ := by
  conv_rhs => rw [← joinAmbient_parallelPart_verticalPart u, joinAmbient_sub, inner_joinAmbient]
  ring

/-- Mirror reflection `y* = (parallelPart y, -verticalPart y)` across `rxHyperplane d`. -/
def planarReflectedPoint (y : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  joinAmbient (parallelPart y) (-verticalPart y)
theorem planarReflectedPoint_def (y : EuclideanSpace ℝ (Fin (d + 1))) :
    planarReflectedPoint y = joinAmbient (parallelPart y) (-verticalPart y) := by rfl
@[simp, grind =] theorem parallelPart_planarReflectedPoint (y : EuclideanSpace ℝ (Fin (d + 1))) :
    parallelPart (planarReflectedPoint y) = parallelPart y := by
  rw [planarReflectedPoint_def, parallelPart_joinAmbient]
@[simp, grind =] theorem verticalPart_planarReflectedPoint (y : EuclideanSpace ℝ (Fin (d + 1))) :
    verticalPart (planarReflectedPoint y) = -verticalPart y := by
  rw [planarReflectedPoint_def, verticalPart_joinAmbient]
@[simp, grind =] theorem planarReflectedPoint_planarReflectedPoint
    (y : EuclideanSpace ℝ (Fin (d + 1))) : planarReflectedPoint (planarReflectedPoint y) = y := by
  rw [planarReflectedPoint_def, parallelPart_planarReflectedPoint,
    verticalPart_planarReflectedPoint, neg_neg, joinAmbient_parallelPart_verticalPart]
@[simp, grind =] theorem planarReflectedPoint_joinAmbient (yPar : EuclideanSpace ℝ (Fin d))
    (yVert : ℝ) : planarReflectedPoint (joinAmbient yPar yVert) = joinAmbient yPar (-yVert) := by
  rw [planarReflectedPoint_def, parallelPart_joinAmbient, verticalPart_joinAmbient]
@[simp] theorem norm_planarReflectedPoint (y : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖planarReflectedPoint y‖ = ‖y‖ := by
  conv_lhs => rw [← sqrt_sq (norm_nonneg _)]
  conv_rhs => rw [← sqrt_sq (norm_nonneg _)]
  rw [planarReflectedPoint_def, norm_sq_joinAmbient, neg_sq,
    ← norm_sq_eq_parallelPart_add_verticalPart]
/-- Fixed-point property `planarReflectedPoint y = y` on the receiver hyperplane
`rxHyperplane d`. -/
theorem planarReflectedPoint_eq_self_of_mem_rxHyperplane {y : EuclideanSpace ℝ (Fin (d + 1))}
    (hy : y ∈ rxHyperplane d) : planarReflectedPoint y = y := by
  rw [planarReflectedPoint_def, mem_rxHyperplane_iff.mp hy, neg_zero,
    ← mem_rxHyperplane_iff.mp hy, joinAmbient_parallelPart_verticalPart]
/-- Equality of direct and reflected Euclidean distances when `y ∈ rxHyperplane d`. -/
theorem norm_sub_planarReflectedPoint_eq_of_mem_rxHyperplane (x : EuclideanSpace ℝ (Fin (d + 1)))
    {y : EuclideanSpace ℝ (Fin (d + 1))} (hy : y ∈ rxHyperplane d) :
    ‖x - planarReflectedPoint y‖ = ‖x - y‖ := by
  rw [planarReflectedPoint_eq_self_of_mem_rxHyperplane hy]
/-- Symmetry `‖x - planarReflectedPoint y‖ = ‖y - planarReflectedPoint x‖` of reflected Euclidean
distances. -/
theorem norm_sub_planarReflectedPoint_comm (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖x - planarReflectedPoint y‖ = ‖y - planarReflectedPoint x‖ := by
  conv_lhs => rw [← sqrt_sq (norm_nonneg _), ← joinAmbient_parallelPart_verticalPart x,
    planarReflectedPoint_def, joinAmbient_sub, norm_sq_joinAmbient]
  conv_rhs => rw [← sqrt_sq (norm_nonneg _), ← joinAmbient_parallelPart_verticalPart y,
    planarReflectedPoint_def, joinAmbient_sub, norm_sq_joinAmbient]
  rw [norm_sub_rev]; ring_nf

private lemma helmholtzOp_radial_image_eq_zero {s : ℝ} (c : ℝ) {F : ℝ → ℝ}
    (hF_cd : ∀ r > 0, ContDiffAt ℝ 2 F r)
    (hF_ode : ∀ r > 0, deriv (deriv F) r + (d : ℝ) * deriv F r / r - s ^ 2 * F r = 0)
    {x y : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ channelHalfSpace d)
    (hy : y ∈ channelHalfSpace d) (hyx : y ≠ x) :
    helmholtzOp s (fun z ↦ c * (F ‖x - z‖ - F ‖x - planarReflectedPoint z‖)) y = 0 := by
  have hyx' : y ≠ planarReflectedPoint x := fun heq ↦ by
    have hv := congrArg verticalPart heq; rw [verticalPart_planarReflectedPoint] at hv
    linarith [mem_channelHalfSpace_iff'.mp hx, mem_channelHalfSpace_iff'.mp hy]
  have hterm {a : EuclideanSpace ℝ (Fin (d + 1))} (hya : y ≠ a) :
      ContDiffAt ℝ 2 (fun z ↦ F ‖z - a‖) y ∧ Δ (fun z ↦ F ‖z - a‖) y = s ^ 2 * F ‖y - a‖ := by
    have hr : 0 < ‖y - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hya)
    have hnorm : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖w‖) (y - a) :=
      ((contDiffAt_sqrt (pow_ne_zero 2 hr.ne') (n := 2)).comp (y - a)
        (contDiff_norm_sq ℝ (n := 2)).contDiffAt).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ (sqrt_sq (norm_nonneg w)).symm)
    refine ⟨(hF_cd _ hr).comp y (hnorm.comp y (contDiff_id.sub contDiff_const).contDiffAt), ?_⟩
    have htr := congrFun (TauCeti.laplacian_comp_add_right
      (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ F ‖w‖) (-a)) y
    simp only [← sub_eq_add_neg] at htr
    rw [htr, (hF_cd _ hr).laplacian_comp_norm (sub_ne_zero.mpr hya), finrank_euclideanSpace_fin]
    have hode := hF_ode ‖y - a‖ hr; push_cast; linear_combination hode
  obtain ⟨hcd1, hlap1⟩ := hterm hyx; obtain ⟨hcd2, hlap2⟩ := hterm hyx'
  let f₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z ↦ F ‖z - x‖
  let f₂ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z ↦ F ‖z - planarReflectedPoint x‖
  have hsub_cd : ContDiffAt ℝ 2 (f₁ - f₂) y := hcd1.sub hcd2
  have hfn_eq : (fun z ↦ c * (F ‖x - z‖ - F ‖x - planarReflectedPoint z‖)) = c • (f₁ - f₂) := by
    ext z; simp [f₁, f₂, norm_sub_rev x z, norm_sub_planarReflectedPoint_comm x z, smul_eq_mul]
  rw [helmholtzOp_apply, hfn_eq, InnerProductSpace.laplacian_smul c hsub_cd,
    hcd1.laplacian_sub hcd2, hlap1, hlap2, norm_sub_rev x y, norm_sub_planarReflectedPoint_comm x y]
  ring

private lemma abs_greenNormalDeriv_radial_image {c : ℝ} (hc : 0 ≤ c) {F : ℝ → ℝ} {F' : ℝ}
    (hF' : F' ≤ 0) (u : EuclideanSpace ℝ (Fin (d + 1)))
    {G : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hG : ∀ x z, G x z = c * (F ‖x - z‖ - F ‖x - planarReflectedPoint z‖))
    (xPar yPar : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    (hF : HasDerivAt F F' ‖joinAmbient yPar 0 - joinAmbient xPar lam‖) :
    |greenNormalDeriv G (fun _ ↦ halfSpaceOutwardNormal d)
        (joinAmbient xPar lam) (joinAmbient yPar 0)| =
      2 * c * lam * (-F' / ‖joinAmbient yPar 0 - joinAmbient xPar lam‖) ∧
    |greenNormalDeriv (driftGaugeGreen u G) (fun _ ↦ halfSpaceOutwardNormal d)
        (joinAmbient xPar lam) (joinAmbient yPar 0)| =
      Real.exp ⟪u, joinAmbient yPar 0 - joinAmbient xPar lam⟫_ℝ *
        (2 * c * lam * (-F' / ‖joinAmbient yPar 0 - joinAmbient xPar lam‖)) := by
  let x := joinAmbient xPar lam; let y := joinAmbient yPar 0; let xRef := joinAmbient xPar (-lam)
  have hr : 0 < ‖y - x‖ := norm_joinAmbient_zero_sub_pos xPar yPar hlam
  have hyx_ne : y - x ≠ 0 := norm_pos_iff.mp hr
  have hyr_ne : y - xRef ≠ 0 := fun h0 ↦ by
    have hv := congrArg verticalPart h0
    rw [joinAmbient_sub, verticalPart_joinAmbient, verticalPart_zero] at hv; linarith
  have hr_x : xRef = planarReflectedPoint x := (planarReflectedPoint_joinAmbient xPar lam).symm
  have hnorm_eq : ‖y - xRef‖ = ‖y - x‖ := by
    rw [hr_x, ← norm_sub_planarReflectedPoint_comm x y, planarReflectedPoint_joinAmbient,
      neg_zero, norm_sub_rev]
  have hd1 : HasFDerivAt (fun z ↦ F ‖z - x‖) ((F' / ‖y - x‖) • innerSL ℝ (y - x)) y :=
    (hF.comp_hasFDerivAt y ((TauCeti.hasFDerivAt_norm_of_ne hyx_ne).comp y
      (hasFDerivAt_id y |>.sub_const x))).congr_fderiv (by ext v; simp [div_eq_mul_inv]; ring)
  have hd2 : HasFDerivAt (fun z ↦ F ‖z - xRef‖) ((F' / ‖y - x‖) • innerSL ℝ (y - xRef)) y :=
    ((hnorm_eq.symm ▸ hF).comp_hasFDerivAt y ((TauCeti.hasFDerivAt_norm_of_ne hyr_ne).comp y
      (hasFDerivAt_id y |>.sub_const xRef))).congr_fderiv
      (by ext v; simp [hnorm_eq, div_eq_mul_inv]; ring)
  have hGx : G x = fun z ↦ c * (F ‖z - x‖ - F ‖z - xRef‖) := by
    ext z; rw [hG, norm_sub_rev x z, hr_x, norm_sub_planarReflectedPoint_comm x z]
  have hdf : HasFDerivAt (G x) (c • (((F' / ‖y - x‖) • innerSL ℝ (y - x)) -
      ((F' / ‖y - x‖) • innerSL ℝ (y - xRef)))) y := hGx ▸ (hd1.sub hd2).const_mul c
  have h1 : |greenNormalDeriv G (fun _ ↦ halfSpaceOutwardNormal d) x y| =
      2 * c * lam * (-F' / ‖y - x‖) := by
    rw [greenNormalDeriv_apply, hdf.fderiv]
    simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, innerSL_apply_apply,
      halfSpaceOutwardNormal_def, x, y, xRef, joinAmbient_sub, inner_joinAmbient, inner_zero_right,
      zero_add, zero_sub, sub_neg_eq_add, smul_eq_mul]
    rw [show c * (F' / ‖joinAmbient (yPar - xPar) (-lam)‖ * (-lam * -1) -
          F' / ‖joinAmbient (yPar - xPar) (-lam)‖ * (lam * -1)) =
        -(2 * c * lam * (-F' / ‖joinAmbient (yPar - xPar) (-lam)‖)) by ring, abs_neg]
    exact abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * c) hlam.le)
      (div_nonneg (neg_nonneg.mpr hF') (norm_nonneg _)))
  have hy0 : G x y = 0 := by
    rw [hG, norm_sub_planarReflectedPoint_eq_of_mem_rxHyperplane _
      (by rw [mem_rxHyperplane_iff, verticalPart_joinAmbient]), sub_self, mul_zero]
  exact ⟨h1, by rw [abs_greenNormalDeriv_driftGaugeGreen u _ hy0 hdf.differentiableAt, h1]⟩

/-- Modified Helmholtz half-space Green's function in 2D (`D = 2, d = 1`) formed by method of
images from `Real.besselK 0`. -/
def helmholtzGreen2D (s : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (2 * π)) *
    (Real.besselK 0 (s * ‖x - y‖) - Real.besselK 0 (s * ‖x - planarReflectedPoint y‖))

theorem helmholtzGreen2D_def (s : ℝ) :
    helmholtzGreen2D s = fun x y ↦ (1 / (2 * π)) *
      (Real.besselK 0 (s * ‖x - y‖) - Real.besselK 0 (s * ‖x - planarReflectedPoint y‖)) := by rfl

@[simp, grind =] theorem helmholtzGreen2D_apply (s : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzGreen2D s x y = (1 / (2 * π)) *
      (Real.besselK 0 (s * ‖x - y‖) - Real.besselK 0 (s * ‖x - planarReflectedPoint y‖)) := by rfl

/-- Unrepaired 2D modified Helmholtz kernel using `(x 1 - y 0)² + (x 1 + y 1)²` in the reflected
distance term. -/
def helmholtzGreen2DLiteralRho2 (s : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (2 * π)) * (Real.besselK 0 (s * √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) -
    Real.besselK 0 (s * √((x 1 - y 0) ^ 2 + (x 1 + y 1) ^ 2)))

theorem helmholtzGreen2DLiteralRho2_def (s : ℝ) :
    helmholtzGreen2DLiteralRho2 s = fun x y ↦ (1 / (2 * π)) *
      (Real.besselK 0 (s * √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) -
        Real.besselK 0 (s * √((x 1 - y 0) ^ 2 + (x 1 + y 1) ^ 2))) := by rfl

@[simp] theorem helmholtzGreen2DLiteralRho2_apply (s : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzGreen2DLiteralRho2 s x y = (1 / (2 * π)) *
      (Real.besselK 0 (s * √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) -
        Real.besselK 0 (s * √((x 1 - y 0) ^ 2 + (x 1 + y 1) ^ 2))) := by rfl

/-- Non-vanishing of `helmholtzGreen2DLiteralRho2` at `x = (0, 1) ∈ channelHalfSpace 1` and
`y = (0, 0) ∈ rxHyperplane 1`, witnessing failure of the Dirichlet boundary condition. -/
theorem helmholtzGreen2DLiteralRho2_counterexample :
    helmholtzGreen2DLiteralRho2 1 (joinAmbient 0 1) (joinAmbient 0 0) ≠ 0 := by
  have hc0 (z : ℝ) : (joinAmbient (0 : EuclideanSpace ℝ (Fin 1)) z) 0 = 0 := by
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, ← parallelPart_apply,
      parallelPart_joinAmbient, PiLp.zero_apply]
  have hc1 (z : ℝ) : (joinAmbient (0 : EuclideanSpace ℝ (Fin 1)) z) 1 = z := by
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, ← verticalPart_apply, verticalPart_joinAmbient]
  rw [helmholtzGreen2DLiteralRho2_apply, hc0 1, hc1 1, hc0 0, hc1 0]
  have hanti : StrictAntiOn (Real.besselK 0) (Ioi (0 : ℝ)) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0) (Real.contDiffOn_besselK_Ioi 0).continuousOn fun u hu ↦
      by
        rw [interior_Ioi] at hu
        rw [Real.deriv_besselK 0 hu, zero_div, zero_mul, zero_add, zero_sub, neg_lt_zero]
        exact Real.besselK_pos 1 hu
  have h12 : (1 : ℝ) < √2 := by rw [lt_sqrt zero_le_one]; norm_num
  have hlt := hanti zero_lt_one (zero_lt_one.trans h12) h12
  rw [show √((0 - 0 : ℝ) ^ 2 + (1 - 0) ^ 2) = 1 by norm_num,
    show √((1 - 0 : ℝ) ^ 2 + (1 + 0) ^ 2) = √2 by norm_num, one_mul, one_mul]
  exact (mul_pos (by positivity) (sub_pos.mpr hlt)).ne'

/-- Dirichlet vanishing of `helmholtzGreen2D` on the linear receiver `rxHyperplane 1`. -/
theorem helmholtzGreen2D_eq_zero_on_rxHyperplane (s : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ rxHyperplane 1) : helmholtzGreen2D s x y = 0 := by
  rw [helmholtzGreen2D_apply, norm_sub_planarReflectedPoint_eq_of_mem_rxHyperplane x hy,
    sub_self, mul_zero]

/-- Off-diagonal modified Helmholtz PDE `helmholtzOp s (helmholtzGreen2D s x) y = 0` on
`channelHalfSpace 1` for `0 < s`. -/
theorem helmholtzOp_helmholtzGreen2D_eq_zero {s : ℝ} (hs : 0 < s)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ channelHalfSpace 1)
    (hy : y ∈ channelHalfSpace 1) (hyx : y ≠ x) :
    helmholtzOp s (helmholtzGreen2D s x) y = 0 := by
  let F : ℝ → ℝ := fun r ↦ Real.besselK 0 (s * r)
  have hF_cd (r : ℝ) (hr : r > 0) : ContDiffAt ℝ 2 F r :=
    (((Real.contDiffOn_besselK_Ioi 0).of_le (by norm_num)).contDiffAt
      (isOpen_Ioi.mem_nhds (mul_pos hs hr))).comp r (contDiff_const.mul contDiff_id).contDiffAt
  have hF_ode (r : ℝ) (hr : r > 0) :
      deriv (deriv F) r + (1 : ℝ) * deriv F r / r - s ^ 2 * F r = 0 := by
    rw [show F = (Real.besselK 0 <| s * ·) from rfl, TauCeti.deriv_deriv_comp_mul_left,
      deriv_comp_mul_left, smul_eq_mul, smul_eq_mul]
    have hb := Real.sq_mul_deriv_deriv_besselK_sub 0 (mul_pos hs hr)
    dsimp only; field_simp [hr.ne']; exact mul_left_cancel₀ hr.ne' (by linear_combination hb)
  have hfn : helmholtzGreen2D s x = fun z ↦ (1 / (2 * π)) *
      (F ‖x - z‖ - F ‖x - planarReflectedPoint z‖) := funext fun z ↦ helmholtzGreen2D_apply s x z
  rw [hfn]; exact helmholtzOp_radial_image_eq_zero (1 / (2 * π)) hF_cd
    (fun r hr ↦ by simpa using hF_ode r hr) hx hy hyx

private lemma hasDerivAt_besselK_zero_comp_mul {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    HasDerivAt (fun u ↦ Real.besselK 0 (s * u)) (-s * Real.besselK 1 (s * r)) r :=
  ((Real.hasDerivAt_besselK 0 (mul_pos hs hr)).comp r
    ((hasDerivAt_id r).const_mul s)).congr_deriv
    (by rw [show (0 : ℝ) - 1 = -1 by ring, zero_add, Real.besselK_neg_left]; ring)

/-- Outward normal derivative of `helmholtzGreen2D` along `rxHyperplane 1` for `0 < s` and
`0 < lam`. -/
theorem abs_greenNormalDeriv_helmholtzGreen2D {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    (xPar yPar : EuclideanSpace ℝ (Fin 1)) :
    |greenNormalDeriv (helmholtzGreen2D s) (fun _ ↦ halfSpaceOutwardNormal 1)
        (joinAmbient xPar lam) (joinAmbient yPar 0)| =
      (s * lam / π) * (Real.besselK 1 (s * ‖joinAmbient yPar 0 - joinAmbient xPar lam‖) /
        ‖joinAmbient yPar 0 - joinAmbient xPar lam‖) := by
  have hr := norm_joinAmbient_zero_sub_pos xPar yPar hlam
  have hk := Real.besselK_pos 1 (mul_pos hs hr)
  rw [(abs_greenNormalDeriv_radial_image (by positivity) (by nlinarith) 0
    (helmholtzGreen2D_apply s) xPar yPar hlam (hasDerivAt_besselK_zero_comp_mul hs hr)).1]
  field_simp [Real.pi_ne_zero, hr.ne']

/-- Drift-diffusion half-space Green's function in 2D (`D = 2, d = 1`) for normalized drift `u`. -/
def driftDiffusionGreen2D (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
  driftGaugeGreen u (helmholtzGreen2D ‖u‖)

theorem driftDiffusionGreen2D_def (u : EuclideanSpace ℝ (Fin 2)) :
    driftDiffusionGreen2D u = driftGaugeGreen u (helmholtzGreen2D ‖u‖) := by rfl

@[simp, grind =] theorem driftDiffusionGreen2D_apply (u x y : EuclideanSpace ℝ (Fin 2)) :
    driftDiffusionGreen2D u x y = Real.exp ⟪u, y - x⟫_ℝ * helmholtzGreen2D ‖u‖ x y := by rfl

/-- Closed-form outward normal derivative of `driftDiffusionGreen2D u` along `rxHyperplane 1`
for arbitrary nonzero normalized drift `u` and vertical height `0 < lam`. -/
theorem abs_greenNormalDeriv_driftDiffusionGreen2D {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) (xPar yPar : EuclideanSpace ℝ (Fin 1)) :
    |greenNormalDeriv (driftDiffusionGreen2D u) (fun _ ↦ halfSpaceOutwardNormal 1)
        (joinAmbient xPar lam) (joinAmbient yPar 0)| =
      (‖u‖ * lam / π) * Real.exp ⟪u, joinAmbient yPar 0 - joinAmbient xPar lam⟫_ℝ *
        (Real.besselK 1 (‖u‖ * ‖joinAmbient yPar 0 - joinAmbient xPar lam‖) /
          ‖joinAmbient yPar 0 - joinAmbient xPar lam‖) := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hr := norm_joinAmbient_zero_sub_pos xPar yPar hlam
  have hk := Real.besselK_pos 1 (mul_pos hun hr)
  rw [driftDiffusionGreen2D_def, (abs_greenNormalDeriv_radial_image (by positivity) (by nlinarith)
    u (helmholtzGreen2D_apply ‖u‖) xPar yPar hlam (hasDerivAt_besselK_zero_comp_mul hun hr)).2]
  field_simp [Real.pi_ne_zero, hr.ne']

/-- Zero-horizontal-drift specialization (`v 0 = 0`, `σ₀² = 2 * diffCoeff`) of the 2D
drift-diffusion Green normal derivative. -/
theorem abs_greenNormalDeriv_driftDiffusionGreen2D_zero_horiz {v : EuclideanSpace ℝ (Fin 2)}
    (hv0 : v 0 = 0) (hv1 : v 1 ≠ 0) {σ₀ diffCoeff lam : ℝ} (hD : 0 < diffCoeff)
    (hσ : σ₀ ^ 2 = 2 * diffCoeff) (hlam : 0 < lam) (xPar yPar : EuclideanSpace ℝ (Fin 1)) :
    |greenNormalDeriv (driftDiffusionGreen2D (normalizedDrift v σ₀))
        (fun _ ↦ halfSpaceOutwardNormal 1) (joinAmbient xPar lam) (joinAmbient yPar 0)| =
      (|v 1| * lam / (2 * π * diffCoeff)) * Real.exp (-v 1 * lam / (2 * diffCoeff)) *
        (Real.besselK 1 ((|v 1| / (2 * diffCoeff)) * √((xPar 0 - yPar 0) ^ 2 + lam ^ 2)) /
          √((xPar 0 - yPar 0) ^ 2 + lam ^ 2)) := by
  let u := normalizedDrift v σ₀
  have hpar_u : parallelPart u = 0 := by ext i; fin_cases i; simp [u, parallelPart_apply, hv0]
  have hvert_u : verticalPart u = v 1 / (2 * diffCoeff) := by
    rw [verticalPart_apply]; change normalizedDrift v σ₀ 1 = _; rw [normalizedDrift_apply, hσ]
  have hu_eq : u = verticalDriftVec 1 (v 1 / (2 * diffCoeff)) := by
    rw [← joinAmbient_parallelPart_verticalPart u, hpar_u, hvert_u]; rfl
  have hu_norm : ‖u‖ = |v 1| / (2 * diffCoeff) := by
    rw [hu_eq, norm_verticalDriftVec, abs_div, abs_of_pos (by positivity : 0 < 2 * diffCoeff)]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have := congrArg norm h0; rw [hu_norm, norm_zero, div_eq_zero_iff] at this
    exact hv1 (abs_eq_zero.mp (this.resolve_right (by positivity)))
  have hdist :
      ‖joinAmbient yPar 0 - joinAmbient xPar lam‖ = √((xPar 0 - yPar 0) ^ 2 + lam ^ 2) := by
    rw [← norm_joinAmbient_zero_sub_eq]; congr 1; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
  have hinner :
      ⟪u, joinAmbient yPar 0 - joinAmbient xPar lam⟫_ℝ = -v 1 * lam / (2 * diffCoeff) := by
    rw [← inner_joinAmbient_zero_sub, hpar_u, hvert_u, inner_zero_left]; ring
  rw [abs_greenNormalDeriv_driftDiffusionGreen2D hu_ne hlam xPar yPar, hu_norm, hdist, hinner]
  field_simp [Real.pi_ne_zero, hD.ne']

/-- Exact equality between the outward normal derivative of `driftDiffusionGreen2D u` and the 1D
first-arrival-position density `fapDensity 1 u lam (yPar - xPar)`. -/
theorem abs_greenNormalDeriv_driftDiffusionGreen2D_eq_fapDensity {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) {lam : ℝ} (hlam : 0 < lam) (xPar yPar : EuclideanSpace ℝ (Fin 1)) :
    |greenNormalDeriv (driftDiffusionGreen2D u) (fun _ ↦ halfSpaceOutwardNormal 1)
        (joinAmbient xPar lam) (joinAmbient yPar 0)| = fapDensity 1 u lam (yPar - xPar) := by
  rw [abs_greenNormalDeriv_driftDiffusionGreen2D hu hlam xPar yPar, fapDensity_def,
    show (((1 : ℕ) : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one, Real.rpow_one,
    norm_joinAmbient_zero_sub_eq, inner_joinAmbient_zero_sub]; ring

private lemma normalizedDrift_ne_zero_of_verticalPart_neg {v : EuclideanSpace ℝ (Fin (d + 1))}
    (hv : verticalPart v < 0) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) : normalizedDrift v σ₀ ≠ 0 := fun h0 ↦ by
  have hv0 := congrArg verticalPart h0
  rw [verticalPart_apply, normalizedDrift_apply, ← verticalPart_apply, verticalPart_zero,
    div_eq_zero_iff] at hv0; exact hv.ne (hv0.resolve_right (pow_ne_zero 2 hσ₀))

/-- Unconditional boundary integral representation for stopped 2D drifted Brownian motion on
`channelHalfSpace 1` against the outward normal derivative of `driftDiffusionGreen2D`. -/
theorem integral_stopped_channelHalfSpace_eq_driftDiffusionGreen2D {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hB : IsIndepBrownian B P) (xPar : EuclideanSpace ℝ (Fin 1)) {lam : ℝ} (hlam : 0 < lam)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : verticalPart v < 0) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_cont : Continuous g) (hg_bdd : ∃ C, ∀ z, ‖g z‖ ≤ C) :
    ∫ ω, g (driftedIsotropicBrownian (joinAmbient xPar lam) v σ₀ B
        ((firstExitTime (driftedIsotropicBrownian (joinAmbient xPar lam) v σ₀ B)
          (channelHalfSpace 1) ω).untopD 0) ω) ∂P =
      ∫ yPar : EuclideanSpace ℝ (Fin 1),
        |greenNormalDeriv (driftDiffusionGreen2D (normalizedDrift v σ₀))
          (fun _ ↦ halfSpaceOutwardNormal 1) (joinAmbient xPar lam) (joinAmbient yPar 0)| *
          g (joinAmbient yPar 0) := by
  rw [integral_stopped_channelHalfSpace_eq_fapDensity hB xPar hlam hv hσ₀ hg_cont hg_bdd]
  refine integral_congr_ae (ae_of_all _ fun yPar ↦ ?_); dsimp only
  rw [abs_greenNormalDeriv_driftDiffusionGreen2D_eq_fapDensity
    (normalizedDrift_ne_zero_of_verticalPart_neg hv hσ₀) hlam xPar yPar, mul_comm]
end PlanarReflectionAnd2D

/-! ### Part 3: 3D Planar Receiver (`Appendix0.tex`, lines 243–316) -/
section PlanarReceiver3D

/-- Modified Helmholtz half-space Green's function in 3D (`D = 3, d = 2`) formed by Yukawa method
of images across `rxHyperplane 2`. -/
def helmholtzGreen3D (s : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-s * ‖x - y‖) / (4 * π * ‖x - y‖) -
    Real.exp (-s * ‖x - planarReflectedPoint y‖) / (4 * π * ‖x - planarReflectedPoint y‖)

theorem helmholtzGreen3D_def (s : ℝ) :
    helmholtzGreen3D s = fun x y ↦ Real.exp (-s * ‖x - y‖) / (4 * π * ‖x - y‖) -
      Real.exp (-s * ‖x - planarReflectedPoint y‖) /
        (4 * π * ‖x - planarReflectedPoint y‖) := by rfl

@[simp, grind =] theorem helmholtzGreen3D_apply (s : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    helmholtzGreen3D s x y = Real.exp (-s * ‖x - y‖) / (4 * π * ‖x - y‖) -
      Real.exp (-s * ‖x - planarReflectedPoint y‖) /
        (4 * π * ‖x - planarReflectedPoint y‖) := by rfl

/-- Dirichlet boundary vanishing of `helmholtzGreen3D` along the planar receiver
`rxHyperplane 2`. -/
theorem helmholtzGreen3D_eq_zero_on_rxHyperplane (s : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ rxHyperplane 2) : helmholtzGreen3D s x y = 0 := by
  rw [helmholtzGreen3D_apply, norm_sub_planarReflectedPoint_eq_of_mem_rxHyperplane x hy, sub_self]

private lemma hasDerivAt_yukawa_radial (s : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u ↦ Real.exp (-s * u) / u)
      (-(Real.exp (-s * r) * (1 + s * r)) / r ^ 2) r := by
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u)) (-s * Real.exp (-s * r)) r :=
    ((Real.hasDerivAt_exp (-s * r)).comp r
      ((hasDerivAt_id r).const_mul (-s))).congr_deriv (by ring)
  exact (h1.div (hasDerivAt_id r) hr.ne').congr_deriv (by simp only [id_eq]; ring)

/-- Off-diagonal modified Helmholtz PDE `helmholtzOp s (helmholtzGreen3D s x) y = 0` on
`channelHalfSpace 2`. -/
theorem helmholtzOp_helmholtzGreen3D_eq_zero (s : ℝ) {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ channelHalfSpace 2) (hy : y ∈ channelHalfSpace 2) (hyx : y ≠ x) :
    helmholtzOp s (helmholtzGreen3D s x) y = 0 := by
  let F : ℝ → ℝ := fun r ↦ Real.exp (-s * r) / r
  have hF_cd (r : ℝ) (hr : r > 0) : ContDiffAt ℝ 2 F r :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt.div
      contDiff_id.contDiffAt hr.ne'
  have hF_ode (r : ℝ) (hr : r > 0) :
      deriv (deriv F) r + (2 : ℝ) * deriv F r / r - s ^ 2 * F r = 0 := by
    have hev : deriv F =ᶠ[𝓝 r] fun u ↦ -(Real.exp (-s * u) * (1 + s * u)) / u ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with u hu using (hasDerivAt_yukawa_radial s hu).deriv
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u)) (-s * Real.exp (-s * r)) r :=
      ((Real.hasDerivAt_exp (-s * r)).comp r
        ((hasDerivAt_id r).const_mul (-s))).congr_deriv (by ring)
    have hnum : HasDerivAt (fun u : ℝ ↦ -(Real.exp (-s * u) * (1 + s * u)))
        (s ^ 2 * r * Real.exp (-s * r)) r :=
      (he.mul (((hasDerivAt_id r).const_mul s).const_add 1 |>.congr_deriv (mul_one s))).neg
        |>.congr_deriv (by simp only [id_eq]; ring)
    have hquot : HasDerivAt (fun u ↦ -(Real.exp (-s * u) * (1 + s * u)) / u ^ 2) _ r :=
      hnum.div (by simpa using hasDerivAt_pow 2 r : HasDerivAt (· ^ 2) (2 * r) r)
        (pow_ne_zero 2 hr.ne')
    rw [hev.deriv_eq, hquot.deriv, (hasDerivAt_yukawa_radial s hr).deriv]
    dsimp only [F]; field_simp [hr.ne']; ring
  have hfn : helmholtzGreen3D s x =
      fun z ↦ (1 / (4 * π)) * (F ‖x - z‖ - F ‖x - planarReflectedPoint z‖) := by
    ext z; dsimp [F]; rw [helmholtzGreen3D_apply]; ring
  rw [hfn]; exact helmholtzOp_radial_image_eq_zero (1 / (4 * π)) hF_cd hF_ode hx hy hyx

private lemma helmholtzGreen3D_eq_radial (s : ℝ) (x z : EuclideanSpace ℝ (Fin 3)) :
    helmholtzGreen3D s x z = (1 / (4 * π)) * ((Real.exp (-s * ‖x - z‖) / ‖x - z‖) -
      (Real.exp (-s * ‖x - planarReflectedPoint z‖) / ‖x - planarReflectedPoint z‖)) := by
  rw [helmholtzGreen3D_apply]; ring

private lemma yukawaDeriv_nonpos {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    -(Real.exp (-s * r) * (1 + s * r)) / r ^ 2 ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

/-- Outward normal derivative of `helmholtzGreen3D` along `rxHyperplane 2` for `0 ≤ s` and
`0 < lam`. -/
theorem abs_greenNormalDeriv_helmholtzGreen3D {s lam : ℝ} (hs : 0 ≤ s) (hlam : 0 < lam)
    (xPar yPar : EuclideanSpace ℝ (Fin 2)) :
    |greenNormalDeriv (helmholtzGreen3D s) (fun _ ↦ halfSpaceOutwardNormal 2)
        (joinAmbient xPar lam) (joinAmbient yPar 0)| =
      (lam / (2 * π)) * Real.exp (-s * ‖joinAmbient yPar 0 - joinAmbient xPar lam‖) *
        ((1 + s * ‖joinAmbient yPar 0 - joinAmbient xPar lam‖) /
          ‖joinAmbient yPar 0 - joinAmbient xPar lam‖ ^ 3) := by
  have hr := norm_joinAmbient_zero_sub_pos xPar yPar hlam
  rw [(abs_greenNormalDeriv_radial_image (by positivity) (yukawaDeriv_nonpos hs hr) 0
    (helmholtzGreen3D_eq_radial s) xPar yPar hlam (hasDerivAt_yukawa_radial s hr)).1]
  field_simp [Real.pi_ne_zero, hr.ne']; ring

/-- Drift-diffusion half-space Green's function in 3D (`D = 3, d = 2`) for normalized drift `u`. -/
def driftDiffusionGreen3D (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
  driftGaugeGreen u (helmholtzGreen3D ‖u‖)

theorem driftDiffusionGreen3D_def (u : EuclideanSpace ℝ (Fin 3)) :
    driftDiffusionGreen3D u = driftGaugeGreen u (helmholtzGreen3D ‖u‖) := by rfl

@[simp, grind =] theorem driftDiffusionGreen3D_apply (u x y : EuclideanSpace ℝ (Fin 3)) :
    driftDiffusionGreen3D u x y = Real.exp ⟪u, y - x⟫_ℝ * helmholtzGreen3D ‖u‖ x y := by rfl

/-- Closed-form outward normal derivative of `driftDiffusionGreen3D u` along `rxHyperplane 2`
for arbitrary normalized drift `u` and vertical height `0 < lam`. -/
theorem abs_greenNormalDeriv_driftDiffusionGreen3D (u : EuclideanSpace ℝ (Fin 3))
    {lam : ℝ} (hlam : 0 < lam) (xPar yPar : EuclideanSpace ℝ (Fin 2)) :
    |greenNormalDeriv (driftDiffusionGreen3D u) (fun _ ↦ halfSpaceOutwardNormal 2)
        (joinAmbient xPar lam) (joinAmbient yPar 0)| =
      (lam / (2 * π)) * Real.exp ⟪u, joinAmbient yPar 0 - joinAmbient xPar lam⟫_ℝ *
        Real.exp (-‖u‖ * ‖joinAmbient yPar 0 - joinAmbient xPar lam‖) *
        ((1 + ‖u‖ * ‖joinAmbient yPar 0 - joinAmbient xPar lam‖) /
          ‖joinAmbient yPar 0 - joinAmbient xPar lam‖ ^ 3) := by
  have hr := norm_joinAmbient_zero_sub_pos xPar yPar hlam
  rw [driftDiffusionGreen3D_def, (abs_greenNormalDeriv_radial_image (by positivity)
    (yukawaDeriv_nonpos (norm_nonneg u) hr) u (helmholtzGreen3D_eq_radial ‖u‖) xPar yPar hlam
    (hasDerivAt_yukawa_radial ‖u‖ hr)).2]; field_simp [Real.pi_ne_zero, hr.ne']; ring

/-- Exact equality between the outward normal derivative of `driftDiffusionGreen3D u` and the 2D
first-arrival-position density `fapDensity 2 u lam (yPar - xPar)` via the elementary formula for
`Real.besselK (3 / 2)`. -/
theorem abs_greenNormalDeriv_driftDiffusionGreen3D_eq_fapDensity {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ≠ 0) {lam : ℝ} (hlam : 0 < lam) (xPar yPar : EuclideanSpace ℝ (Fin 2)) :
    |greenNormalDeriv (driftDiffusionGreen3D u) (fun _ ↦ halfSpaceOutwardNormal 2)
        (joinAmbient xPar lam) (joinAmbient yPar 0)| = fapDensity 2 u lam (yPar - xPar) := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let r := ‖joinAmbient yPar 0 - joinAmbient xPar lam‖
  have hr : 0 < r := norm_joinAmbient_zero_sub_pos xPar yPar hlam
  rw [abs_greenNormalDeriv_driftDiffusionGreen3D u hlam xPar yPar, fapDensity_def,
    norm_joinAmbient_zero_sub_eq, inner_joinAmbient_zero_sub,
    show (((2 : ℕ) : ℝ) + 1) / 2 = 3 / 2 by norm_num]
  change (lam / (2 * π)) * Real.exp ⟪u, joinAmbient yPar 0 - joinAmbient xPar lam⟫_ℝ *
      Real.exp (-‖u‖ * r) * ((1 + ‖u‖ * r) / r ^ 3) =
    2 * lam * (‖u‖ ^ (3 / 2 : ℝ) / (2 * π) ^ (3 / 2 : ℝ)) *
      Real.exp ⟪u, joinAmbient yPar 0 - joinAmbient xPar lam⟫_ℝ *
      (Real.besselK (3 / 2) (‖u‖ * r) / r ^ (3 / 2 : ℝ))
  rw [besselK_three_halves_elementary (mul_pos hun hr), mul_rpow hun.le hr.le]
  have hr3 : (r ^ (3 / 2 : ℝ)) ^ 2 = r ^ 3 := by
    rw [sq, ← rpow_add hr, show (3 / 2 : ℝ) + 3 / 2 = (3 : ℕ) by norm_num, rpow_natCast]
  have hpi : (2 * π) ^ (3 / 2 : ℝ) = 2 * π * √2 * √π := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add (by positivity : 0 < 2 * π),
      rpow_one, ← sqrt_eq_rpow, sqrt_mul zero_le_two]; ring
  rw [hpi, sqrt_div Real.pi_pos.le 2, show -(‖u‖ * r) = -‖u‖ * r by ring]
  field_simp [(rpow_pos_of_pos hun (3 / 2)).ne', (rpow_pos_of_pos hr (3 / 2)).ne', hr.ne',
    Real.pi_ne_zero, (sqrt_pos.mpr Real.pi_pos).ne', (sqrt_pos.mpr two_pos).ne']
  rw [hr3, sq_sqrt zero_le_two]

/-- Unconditional boundary integral representation for stopped 3D drifted Brownian motion on
`channelHalfSpace 2` against the outward normal derivative of `driftDiffusionGreen3D`. -/
theorem integral_stopped_channelHalfSpace_eq_driftDiffusionGreen3D {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hB : IsIndepBrownian B P) (xPar : EuclideanSpace ℝ (Fin 2)) {lam : ℝ} (hlam : 0 < lam)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : verticalPart v < 0) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_cont : Continuous g) (hg_bdd : ∃ C, ∀ z, ‖g z‖ ≤ C) :
    ∫ ω, g (driftedIsotropicBrownian (joinAmbient xPar lam) v σ₀ B
        ((firstExitTime (driftedIsotropicBrownian (joinAmbient xPar lam) v σ₀ B)
          (channelHalfSpace 2) ω).untopD 0) ω) ∂P =
      ∫ yPar : EuclideanSpace ℝ (Fin 2),
        |greenNormalDeriv (driftDiffusionGreen3D (normalizedDrift v σ₀))
          (fun _ ↦ halfSpaceOutwardNormal 2) (joinAmbient xPar lam) (joinAmbient yPar 0)| *
          g (joinAmbient yPar 0) := by
  rw [integral_stopped_channelHalfSpace_eq_fapDensity hB xPar hlam hv hσ₀ hg_cont hg_bdd]
  refine integral_congr_ae (ae_of_all _ fun yPar ↦ ?_); dsimp only
  rw [abs_greenNormalDeriv_driftDiffusionGreen3D_eq_fapDensity
    (normalizedDrift_ne_zero_of_verticalPart_neg hv hσ₀) hlam xPar yPar, mul_comm]
end PlanarReceiver3D

end Papers.arxiv_2306_08353
end
