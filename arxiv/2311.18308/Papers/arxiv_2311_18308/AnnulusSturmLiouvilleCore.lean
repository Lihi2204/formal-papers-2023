module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongqian Han, "Symplectic Representation
   and Turbulent Global Solutions of Incompressible Navier-Stokes Equations in $\R^3$",
   arXiv:2311.18308 (arXiv:2311.18308v1), https://arxiv.org/abs/2311.18308. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Annular Polar Laplacian, Sturm–Liouville Boundary Conditions, and Logarithmic Coordinates

Core setup and ODE regularity for the annular Sturm–Liouville eigenvalue problem from Section 3 of
Yongqian Han, *Symplectic Representation and Turbulent Global Solutions of Incompressible
Navier-Stokes Equations in $\mathbb{R}^3$* (`arXiv:2311.18308v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_18308.annulusSet`, `Papers.arxiv_2311_18308.annulusOpens`,
  `Papers.arxiv_2311_18308.laplacian_radial2D`,
  `Papers.arxiv_2311_18308.isRadialEigenmode2D_iff_sturmLiouville`:
  polar Laplacian reduction on an annulus `{x ∈ ℝ² | R₁ < ‖x‖ < R₂}` for `0 < R₁ < R₂`.
* `Papers.arxiv_2311_18308.IsRadialSLEigenpair`, `Papers.arxiv_2311_18308.SeparatedSLBC`,
  `Papers.arxiv_2311_18308.SatisfiesSeparatedSLBC`, `Papers.arxiv_2311_18308.CoupledSLBC`,
  `Papers.arxiv_2311_18308.SatisfiesCoupledSLBC`,
  `Papers.arxiv_2311_18308.dirichletSeparatedSLBC`,
  `Papers.arxiv_2311_18308.satisfiesSeparatedSLBC_dirichlet_iff`:
  radial Sturm–Liouville eigenpairs and separated / coupled `SL(2, ℝ)` boundary conditions.
* Logarithmic Sobolev/weighted-$L^2$ reductions, Rellich compactness on bounded open intervals,
  trace interpolation bounds, and `sl_ode_regularity_bootstrap` used by the spectral theorem.

## Source correspondence

* Section 3 of `main.tex` (`arXiv:2311.18308v1`, lines 455–480).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2311_18308

/-! ### 1. Annulus Domain and Polar Laplacian Identity -/

/-- Open planar annulus `{x ∈ ℝ² | R₁ < ‖x‖ < R₂}`. -/
def annulusSet (R₁ R₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | R₁ < ‖x‖ ∧ ‖x‖ < R₂}

/-- Definitional unfolding of `annulusSet`. -/
theorem annulusSet_def (R₁ R₂ : ℝ) :
    annulusSet R₁ R₂ = {x : EuclideanSpace ℝ (Fin 2) | R₁ < ‖x‖ ∧ ‖x‖ < R₂} := rfl

/-- Membership in `annulusSet R₁ R₂`. -/
@[simp, grind =]
theorem mem_annulusSet {R₁ R₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ annulusSet R₁ R₂ ↔ R₁ < ‖x‖ ∧ ‖x‖ < R₂ := Iff.rfl

/-- Open planar annulus as an `Opens (EuclideanSpace ℝ (Fin 2))`. -/
def annulusOpens (R₁ R₂ : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨annulusSet R₁ R₂,
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)⟩

/-- Coercion of `annulusOpens R₁ R₂` to a subset of `ℝ²`. -/
@[simp, grind =]
theorem coe_annulusOpens (R₁ R₂ : ℝ) :
    (annulusOpens R₁ R₂ : Set (EuclideanSpace ℝ (Fin 2))) = annulusSet R₁ R₂ := rfl

/-- Membership in `annulusOpens R₁ R₂`. -/
@[simp, grind =]
theorem mem_annulusOpens {R₁ R₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ annulusOpens R₁ R₂ ↔ R₁ < ‖x‖ ∧ ‖x‖ < R₂ := Iff.rfl

/-- Boundedness of the planar annulus `annulusOpens R₁ R₂`. -/
theorem isBounded_annulusOpens (R₁ R₂ : ℝ) :
    Bornology.IsBounded (annulusOpens R₁ R₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := max R₂ 1)).subset ?_
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  exact hx.2.trans_le (le_max_left _ _)

/-- Closure of `annulusSet R₁ R₂` lies inside `{x | R₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂}`. -/
theorem closure_annulusSet_subset {R₁ R₂ : ℝ} :
    closure (annulusSet R₁ R₂) ⊆ {x | R₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂} := by
  refine closure_minimal (fun x hx ↦ ⟨hx.1.le, hx.2.le⟩) ?_
  exact (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

/-- Frontier of `annulusSet R₁ R₂` lies on the two bounding circles `‖x‖ = R₁` and `‖x‖ = R₂`. -/
theorem frontier_annulusSet_subset {R₁ R₂ : ℝ} :
    frontier (annulusSet R₁ R₂) ⊆ {x | ‖x‖ = R₁ ∨ ‖x‖ = R₂} := by
  intro x hx
  rw [frontier_eq_closure_inter_closure, closure_compl] at hx
  change x ∈ closure (annulusSet R₁ R₂) ∩
    (interior (annulusOpens R₁ R₂ : Set (EuclideanSpace ℝ (Fin 2))))ᶜ at hx
  rw [(annulusOpens R₁ R₂).isOpen.interior_eq] at hx
  have hcl := closure_annulusSet_subset hx.1
  rcases lt_or_eq_of_le hcl.1 with h1 | h1
  · right
    rcases lt_or_eq_of_le hcl.2 with h2 | h2
    · exact absurd ⟨h1, h2⟩ hx.2
    · exact h2
  · exact Or.inl h1.symm

/-- Smoothness of the Euclidean norm away from the origin. -/
theorem contDiffAt_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (norm : E → ℝ) x := by
  have hsq : ContDiffAt ℝ ∞ (fun y : E ↦ √(‖y‖ ^ 2)) x :=
    (contDiff_norm_sq ℝ).contDiffAt.sqrt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)).ne'
  exact hsq.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm)

private theorem norm_gradient_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    ‖∇ (fun y : E ↦ ‖y‖ ^ 2) x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
  have hfd : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hgrad : ∇ (fun y : E ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv]
    simp [real_inner_smul_left]
  rw [hgrad, norm_smul, Real.norm_ofNat]
  ring

private theorem norm_gradient_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {x : E} (hx : x ≠ 0) :
    ‖∇ (norm : E → ℝ) x‖ = 1 := by
  have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hfd : HasFDerivAt (norm : E → ℝ) ((2 * ‖x‖)⁻¹ • (2 • innerSL ℝ x)) x := by
    have hcomp := (Real.hasDerivAt_sqrt hxpos.ne').comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    rw [Real.sqrt_sq (norm_nonneg x), one_div] at hcomp
    exact hcomp.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm)
  have hgrad : ∇ (norm : E → ℝ) x = (‖x‖)⁻¹ • x := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv]
    simp [smul_apply, real_inner_smul_left]
    field_simp
  rw [hgrad, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem laplacian_norm_2d {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Δ (norm : EuclideanSpace ℝ (Fin 2) → ℝ) x = (‖x‖)⁻¹ := by
  have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hsqrt_deriv : (fun r : ℝ ↦ deriv Real.sqrt r) =ᶠ[𝓝 (‖x‖ ^ 2)]
      fun r : ℝ ↦ (2 * √r)⁻¹ := by
    filter_upwards [eventually_gt_nhds hxpos] with r hr
    rw [(Real.hasDerivAt_sqrt hr.ne').deriv, one_div]
  have hd1 : deriv Real.sqrt (‖x‖ ^ 2) = (2 * ‖x‖)⁻¹ := by
    rw [hsqrt_deriv.eq_of_nhds, Real.sqrt_sq (norm_nonneg x)]
  have hd2 : deriv (deriv Real.sqrt) (‖x‖ ^ 2) = -(4 * ‖x‖ ^ 3)⁻¹ := by
    rw [hsqrt_deriv.deriv_eq]
    have h1 : HasDerivAt (fun r : ℝ ↦ (2 * √r)⁻¹)
        (-(2 * (1 / (2 * √(‖x‖ ^ 2)))) / (2 * √(‖x‖ ^ 2)) ^ 2) (‖x‖ ^ 2) :=
      ((Real.hasDerivAt_sqrt hxpos.ne').const_mul 2).inv (by positivity)
    rw [h1.deriv, Real.sqrt_sq (norm_nonneg x)]
    field_simp
    ring
  have hcomp := ContDiffAt.laplacian_comp (E := EuclideanSpace ℝ (Fin 2))
    (F := Real.sqrt) (q := fun y ↦ ‖y‖ ^ 2) (x := x)
    (contDiffAt_id.sqrt hxpos.ne') (contDiff_norm_sq ℝ (n := 2)).contDiffAt
  have hnorm_eq : (Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = norm := by
    ext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [hnorm_eq, hd1, hd2, norm_gradient_norm_sq, TauCeti.laplacian_norm_sq,
    finrank_euclideanSpace_fin] at hcomp
  rw [hcomp]
  field_simp
  ring

/-- Polar Laplacian identity on a planar annulus: for `0 < R₁`, `V` of class `C²` on `(R₁, R₂)`,
and `x ∈ annulusSet R₁ R₂`,
`Δ (fun y ↦ V ‖y‖) x = V'' ‖x‖ + ‖x‖⁻¹ V' ‖x‖ = ‖x‖⁻¹ (r V'(r))'|_{r = ‖x‖}`. -/
theorem laplacian_radial2D {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) {V : ℝ → ℝ}
    (hV : ContDiffOn ℝ 2 V (Set.Ioo R₁ R₂)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ annulusSet R₁ R₂) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ V ‖y‖) x =
        deriv (deriv V) ‖x‖ + (‖x‖)⁻¹ * deriv V ‖x‖ ∧
      deriv (deriv V) ‖x‖ + (‖x‖)⁻¹ * deriv V ‖x‖ =
        (‖x‖)⁻¹ * deriv (fun r ↦ r * deriv V r) ‖x‖ := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hR₁.trans hx.1)
  have hxnorm0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have hVat : ContDiffAt ℝ 2 V ‖x‖ := hV.contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hcomp := hVat.laplacian_comp ((contDiffAt_norm_of_ne_zero hx0).of_le (by simp))
  rw [norm_gradient_norm_of_ne_zero hx0, one_pow, mul_one, laplacian_norm_2d hx0] at hcomp
  have h1 : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ V ‖y‖) x =
      deriv (deriv V) ‖x‖ + (‖x‖)⁻¹ * deriv V ‖x‖ := by
    simpa only [Function.comp_def, mul_comm (deriv V ‖x‖)] using hcomp
  refine ⟨h1, ?_⟩
  have hdV : DifferentiableAt ℝ (deriv V) ‖x‖ :=
    (hVat.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [((hasDerivAt_id' ‖x‖).fun_mul hdV.hasDerivAt).deriv]
  field_simp
  ring

/-- Single-equation polar Laplacian identity `Δ (V ∘ ‖·‖)(x) = ‖x‖⁻¹ (r V'(r))'|_{r = ‖x‖}`. -/
theorem laplacian_radial2D_eq_inv_mul_deriv {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) {V : ℝ → ℝ}
    (hV : ContDiffOn ℝ 2 V (Set.Ioo R₁ R₂)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ annulusSet R₁ R₂) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ V ‖y‖) x =
      (‖x‖)⁻¹ * deriv (fun r ↦ r * deriv V r) ‖x‖ :=
  (laplacian_radial2D hR₁ hV hx).1.trans (laplacian_radial2D hR₁ hV hx).2

/-- Equivalence between the 2D radial eigenvalue PDE `-Δ(V ∘ ‖·‖) = μ (V ∘ ‖·‖)` on
`annulusSet R₁ R₂` and the radial Sturm–Liouville ODE `-(r V')' = μ r V` on `(R₁, R₂)`. -/
theorem isRadialEigenmode2D_iff_sturmLiouville {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) {V : ℝ → ℝ}
    (hV : ContDiffOn ℝ 2 V (Set.Ioo R₁ R₂)) (μ : ℝ) :
    (∀ x ∈ annulusSet R₁ R₂, -Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ V ‖y‖) x = μ * V ‖x‖) ↔
      ∀ r ∈ Set.Ioo R₁ R₂, -deriv (fun s ↦ s * deriv V s) r = μ * r * V r := by
  constructor
  · intro hpde r hr
    have hrpos : 0 < r := hR₁.trans hr.1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, 0]
    have hxnorm : ‖x‖ = r := by
      rw [EuclideanSpace.norm_eq]
      simp [x, Real.sqrt_sq hrpos.le]
    have hxmem : x ∈ annulusSet R₁ R₂ := by simpa [mem_annulusSet, hxnorm] using hr
    have h := hpde x hxmem
    rw [laplacian_radial2D_eq_inv_mul_deriv hR₁ hV hxmem, hxnorm] at h
    calc
      -deriv (fun s ↦ s * deriv V s) r
          = r * -((r)⁻¹ * deriv (fun s ↦ s * deriv V s) r) := by field_simp
      _ = μ * r * V r := by rw [h]; ring
  · intro hode x hx
    have hrpos : 0 < ‖x‖ := hR₁.trans hx.1
    rw [laplacian_radial2D_eq_inv_mul_deriv hR₁ hV hx]
    have h := hode ‖x‖ hx
    calc
      -((‖x‖)⁻¹ * deriv (fun r ↦ r * deriv V r) ‖x‖)
          = (‖x‖)⁻¹ * -deriv (fun s ↦ s * deriv V s) ‖x‖ := by ring
      _ = (‖x‖)⁻¹ * (μ * ‖x‖ * V ‖x‖) := by rw [h]
      _ = μ * V ‖x‖ := by field_simp

/-! ### 2. Sturm–Liouville Equation and Boundary Conditions -/

/-- A radial Sturm–Liouville eigenpair `(μ, V)` on `[R₁, R₂]`: `V` is `C²` on `[R₁, R₂]`,
differentiable at the endpoints `R₁` and `R₂`, nontrivial on `(R₁, R₂)`, and solves
`-(r V'(r))' = μ r V(r)` on `(R₁, R₂)`. -/
def IsRadialSLEigenpair (R₁ R₂ μ : ℝ) (V : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 V (Set.Icc R₁ R₂) ∧
    DifferentiableAt ℝ V R₁ ∧ DifferentiableAt ℝ V R₂ ∧
    (∃ r ∈ Set.Ioo R₁ R₂, V r ≠ 0) ∧
    ∀ r ∈ Set.Ioo R₁ R₂, -deriv (fun s ↦ s * deriv V s) r = μ * r * V r

theorem isRadialSLEigenpair_iff (R₁ R₂ μ : ℝ) (V : ℝ → ℝ) :
    IsRadialSLEigenpair R₁ R₂ μ V ↔
      ContDiffOn ℝ 2 V (Set.Icc R₁ R₂) ∧
        DifferentiableAt ℝ V R₁ ∧ DifferentiableAt ℝ V R₂ ∧
        (∃ r ∈ Set.Ioo R₁ R₂, V r ≠ 0) ∧
        ∀ r ∈ Set.Ioo R₁ R₂, -deriv (fun s ↦ s * deriv V s) r = μ * r * V r :=
  Iff.rfl

/-- Separated Sturm–Liouville boundary condition parameters `(m₁₁, m₁₂)` and `(m₂₁, m₂₂)` with
`(m₁₁, m₁₂) ≠ (0, 0)` and `(m₂₁, m₂₂) ≠ (0, 0)`. -/
structure SeparatedSLBC where
  /-- Coefficient of `V(R₁)` at the inner boundary. -/
  m₁₁ : ℝ
  /-- Coefficient of `R₁ V'(R₁)` at the inner boundary. -/
  m₁₂ : ℝ
  /-- Coefficient of `V(R₂)` at the outer boundary. -/
  m₂₁ : ℝ
  /-- Coefficient of `R₂ V'(R₂)` at the outer boundary. -/
  m₂₂ : ℝ
  /-- Nondegeneracy at `R₁`. -/
  nondeg₁ : (m₁₁, m₁₂) ≠ (0, 0)
  /-- Nondegeneracy at `R₂`. -/
  nondeg₂ : (m₂₁, m₂₂) ≠ (0, 0)

/-- Separated Sturm–Liouville boundary conditions:
`m₁₁ V(R₁) + m₁₂ (R₁ V'(R₁)) = 0` and `m₂₁ V(R₂) + m₂₂ (R₂ V'(R₂)) = 0`. -/
def SatisfiesSeparatedSLBC (bc : SeparatedSLBC) (R₁ R₂ : ℝ) (V : ℝ → ℝ) : Prop :=
  bc.m₁₁ * V R₁ + bc.m₁₂ * (R₁ * deriv V R₁) = 0 ∧
    bc.m₂₁ * V R₂ + bc.m₂₂ * (R₂ * deriv V R₂) = 0

theorem satisfiesSeparatedSLBC_iff (bc : SeparatedSLBC) (R₁ R₂ : ℝ) (V : ℝ → ℝ) :
    SatisfiesSeparatedSLBC bc R₁ R₂ V ↔
      bc.m₁₁ * V R₁ + bc.m₁₂ * (R₁ * deriv V R₁) = 0 ∧
        bc.m₂₁ * V R₂ + bc.m₂₂ * (R₂ * deriv V R₂) = 0 :=
  Iff.rfl

/-- Coupled `SL(2, ℝ)` Sturm–Liouville boundary condition matrix `K` (`det K = 1`). -/
abbrev CoupledSLBC := Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Coupled `SL(2, ℝ)` Sturm–Liouville boundary condition:
`(V(R₁), R₁ V'(R₁))ᵀ = K (V(R₂), R₂ V'(R₂))ᵀ`. -/
def SatisfiesCoupledSLBC (K : Matrix.SpecialLinearGroup (Fin 2) ℝ) (R₁ R₂ : ℝ)
    (V : ℝ → ℝ) : Prop :=
  V R₁ = K.1 0 0 * V R₂ + K.1 0 1 * (R₂ * deriv V R₂) ∧
    R₁ * deriv V R₁ = K.1 1 0 * V R₂ + K.1 1 1 * (R₂ * deriv V R₂)

theorem satisfiesCoupledSLBC_iff (K : Matrix.SpecialLinearGroup (Fin 2) ℝ) (R₁ R₂ : ℝ)
    (V : ℝ → ℝ) :
    SatisfiesCoupledSLBC K R₁ R₂ V ↔
      V R₁ = K.1 0 0 * V R₂ + K.1 0 1 * (R₂ * deriv V R₂) ∧
        R₁ * deriv V R₁ = K.1 1 0 * V R₂ + K.1 1 1 * (R₂ * deriv V R₂) :=
  Iff.rfl

/-- Dirichlet separated boundary condition `(m₁₁, m₁₂) = (1, 0)`, `(m₂₁, m₂₂) = (1, 0)`. -/
def dirichletSeparatedSLBC : SeparatedSLBC :=
  ⟨1, 0, 1, 0, by simp, by simp⟩

/-- Dirichlet separated boundary conditions reduce to `V(R₁) = 0 ∧ V(R₂) = 0`. -/
@[simp]
theorem satisfiesSeparatedSLBC_dirichlet_iff (R₁ R₂ : ℝ) (V : ℝ → ℝ) :
    SatisfiesSeparatedSLBC dirichletSeparatedSLBC R₁ R₂ V ↔ V R₁ = 0 ∧ V R₂ = 0 := by
  simp [satisfiesSeparatedSLBC_iff, dirichletSeparatedSLBC]

/-! ### 3. Logarithmic Sobolev Reduction and ODE Regularity Bootstrap -/

/-- Open bounded interval `(a, b)` as an `Opens ℝ`. -/
abbrev slIntervalOpens (a b : ℝ) : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩

/-- Sobolev space `H¹((a, b))` in logarithmic coordinates. -/
abbrev SLH1Interval (a b : ℝ) := TauCeti.W1p volume (slIntervalOpens a b) 2

/-- Weighted Lebesgue measure `e^{2t} dt` on `(a, b)`. -/
abbrev slWeightedMeasure (a b : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo a b)).withDensity fun t ↦ ENNReal.ofReal (Real.exp (2 * t))

/-- Unweighted `L²((a, b))` space. -/
abbrev SLL2Interval (a b : ℝ) := Lp ℝ 2 (volume.restrict (Set.Ioo a b))

/-- Weighted `L²((a, b), e^{2t} dt)` space. -/
abbrev SLL2Weighted (a b : ℝ) := Lp ℝ 2 (slWeightedMeasure a b)

private theorem memLp_two_Ioo_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    MemLp f 2 (volume.restrict (Set.Ioo a b)) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
    ((hf.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)

private theorem intervalIntegral_eq_setIntegral_Ioo {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ t in a..b, f t = ∫ t in Set.Ioo a b, f t := by
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]

private def lineProdEquiv : ℝ ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 0)) where
  toFun t := WithLp.toLp 2 (t, 0)
  invFun p := (WithLp.ofLp p).1
  left_inv _ := rfl
  right_inv p := (WithLp.ext_iff 2).2 (Prod.ext rfl (Subsingleton.elim _ _))
  map_add' _ _ := (WithLp.ext_iff 2).2 (Prod.ext rfl (Subsingleton.elim _ _))
  map_smul' _ _ := (WithLp.ext_iff 2).2 (Prod.ext rfl (Subsingleton.elim _ _))
  norm_map' t := by
    have h : ‖WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin 0)))‖ ^ 2 = ‖t‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp
    change ‖WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin 0)))‖ = ‖t‖
    nlinarith [norm_nonneg (WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin 0)))), norm_nonneg t]

private theorem image_lineProdEquiv_Ioo {a b : ℝ} :
    lineProdEquiv '' Set.Ioo a b =
      Metric.ball (lineProdEquiv ((a + b) / 2)) ((b - a) / 2) := by
  ext p
  rw [Set.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [Metric.mem_ball, lineProdEquiv.isometry.dist_eq, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [ht.1, ht.2]
  · intro hp
    refine ⟨(WithLp.ofLp p).1, ?_, (WithLp.ext_iff 2).2 (Prod.ext rfl (Subsingleton.elim _ _))⟩
    rw [Metric.mem_ball, ← lineProdEquiv.apply_symm_apply p, lineProdEquiv.isometry.dist_eq,
      Real.dist_eq, abs_sub_lt_iff] at hp
    change a < (WithLp.ofLp p).1 ∧ (WithLp.ofLp p).1 < b
    have hinv : lineProdEquiv.symm p = (WithLp.ofLp p).1 := rfl
    rw [hinv] at hp
    constructor <;> linarith [hp.1, hp.2]

/-- Compactness of the Sobolev embedding `H¹((a, b)) → L²((a, b))`. -/
theorem isCompactOperator_valueL_interval {a b : ℝ} (hab : a < b) :
    IsCompactOperator
      (TauCeti.W1p.valueL (mu := volume) (Omega := slIntervalOpens a b) (p := 2)) := by
  let c := lineProdEquiv ((a + b) / 2)
  let r := (b - a) / 2
  have hr : 0 < r := half_pos (sub_pos.2 hab)
  let Ωball : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 0))) :=
    ⟨Metric.ball c r, Metric.isOpen_ball⟩
  have hK := TauCeti.W1p.isCompactOperator_valueL_of_isLipschitzDomainWith (Ω := Ωball) (p := 2)
    (TauCeti.isLipschitzDomainWith_ball c hr (L := 1) zero_lt_one) Metric.isBounded_ball
  let g := lineProdEquiv.toAffineIsometryEquiv
  have hpre1 : (slIntervalOpens a b : Set ℝ) = g ⁻¹' (Ωball : Set _) := by
    change Set.Ioo a b = lineProdEquiv ⁻¹' Metric.ball c r
    rw [← image_lineProdEquiv_Ioo, Set.preimage_image_eq _ lineProdEquiv.injective]
  have hpre2 : (Ωball : Set _) = g.symm ⁻¹' (slIntervalOpens a b : Set ℝ) := by
    change Metric.ball c r = lineProdEquiv.symm ⁻¹' Set.Ioo a b
    rw [← image_lineProdEquiv_Ioo]
    ext p
    rw [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨t, ht, hpt⟩ ↦ hpt ▸ by simpa using ht,
      fun hp ↦ ⟨lineProdEquiv.symm p, hp, lineProdEquiv.apply_symm_apply p⟩⟩
  let compSymm := TauCeti.W1p.compAffineIsometryEquivL (p := 2) g.symm hpre2
  have hmp1 : MeasurePreserving g
      (volume.restrict (slIntervalOpens a b : Set ℝ)) (volume.restrict (Ωball : Set _)) := by
    have hmp := g.measurePreserving.restrict_preimage Ωball.isOpen.measurableSet
    rwa [← hpre1] at hmp
  let lpBack := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ g hmp1).toContinuousLinearMap
  have hfac : TauCeti.W1p.valueL (mu := volume) (Omega := slIntervalOpens a b) (p := 2) =
      lpBack.comp ((TauCeti.W1p.valueL (mu := volume) (Omega := Ωball) (p := 2)).comp
        compSymm) := by
    ext u
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (TauCeti.W1p.value (compSymm u)) hmp1,
      hmp1.quasiMeasurePreserving.ae
        (TauCeti.W1p.value_compAffineIsometryEquivL_ae (p := 2) g.symm hpre2 u)] with t h1 h2
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
    change _ = (Lp.compMeasurePreserving (⇑g) hmp1
      (TauCeti.W1p.value (compSymm u))) t
    rw [h1, Function.comp_apply, h2]
    exact (congrArg (TauCeti.W1p.value u) (g.symm_apply_apply t)).symm
  rw [hfac]
  exact (hK.comp_clm compSymm).clm_comp lpBack

/-- Trace-interpolation inequality on `H¹((a, b))` for any `t ∈ [a, b]` and `ε > 0`. -/
theorem intervalRepresentativeL_sq_le {a b : ℝ} (hab : a < b)
    (u : SLH1Interval a b) (t : Set.Icc a b) {ε : ℝ} (hε : 0 < ε) :
    (TauCeti.W1p.intervalRepresentativeL hab u t) ^ 2 ≤
      ε * (∫ s in a..b, TauCeti.W1p.gradient u s ^ 2) +
        ((b - a)⁻¹ + ε⁻¹) * (∫ s in a..b, TauCeti.W1p.value u s ^ 2) := by
  let w := TauCeti.W1p.intervalRepresentativeL hab u
  let g : ℝ → ℝ := fun s ↦ w (projIcc a b hab.le s)
  have hg_cont : Continuous g := w.continuous.comp continuous_projIcc
  have hg_ac := TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u
  have hg_deriv := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab u
  have hint_g2 : IntervalIntegrable (fun s ↦ g s ^ 2) volume a b :=
    (hg_cont.pow 2).intervalIntegrable a b
  have hint_grad2 : IntervalIntegrable (fun s ↦ TauCeti.W1p.gradient u s ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    exact (Lp.memLp (TauCeti.W1p.gradient u)).integrable_sq
  have hint_prod :
      IntervalIntegrable (fun s ↦ |2 * g s * TauCeti.W1p.gradient u s|) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    have hmul := ((memLp_two_Ioo_of_continuous (hg_cont.const_mul 2) a b).integrable_mul
      (Lp.memLp (TauCeti.W1p.gradient u))).abs
    exact hmul.congr (ae_of_all _ fun s ↦ by simp [abs_mul, mul_assoc])
  have hpoint : ∀ s ∈ Set.Icc a b,
      g t.1 ^ 2 ≤ g s ^ 2 + ∫ r in a..b, |2 * g r * TauCeti.W1p.gradient u r| := by
    intro s hs
    have hsub : Set.uIcc s t.1 ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab.le]
      exact Set.uIcc_subset_Icc hs t.property
    have hsub_ioc : Set.uIoc s t.1 ⊆ Set.uIoc a b := by
      intro r hr
      rw [Set.uIoc_of_le hab.le]
      exact ⟨(le_min hs.1 t.property.1).trans_lt hr.1, hr.2.trans (max_le hs.2 t.property.2)⟩
    have hftc := AbsolutelyContinuousOnInterval.integral_fderiv_apply_eq_sub (hg_ac.mono hsub)
      (hg_deriv.mono fun r hr hmem ↦ hr (hsub_ioc hmem)) (φ := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    change ∫ r in s..t.1, fderiv ℝ (fun x : ℝ ↦ x ^ 2) (g r) (TauCeti.W1p.gradient u r) =
      g t.1 ^ 2 - g s ^ 2 at hftc
    have hfd : ∫ r in s..t.1, fderiv ℝ (fun x : ℝ ↦ x ^ 2) (g r) (TauCeti.W1p.gradient u r) =
        ∫ r in s..t.1, 2 * g r * TauCeti.W1p.gradient u r := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [(hasDerivAt_pow 2 (g r)).hasFDerivAt.fderiv]
      simp [mul_comm]
    rw [hfd] at hftc
    have habs2 : ∫ r in Set.uIoc s t.1, |2 * g r * TauCeti.W1p.gradient u r| ≤
        ∫ r in a..b, |2 * g r * TauCeti.W1p.gradient u r| := by
      rw [intervalIntegral.integral_of_le hab.le]
      have hsub_ioc' : Set.uIoc s t.1 ⊆ Set.Ioc a b := by
        rwa [← Set.uIoc_of_le hab.le]
      exact setIntegral_mono_set
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hint_prod)
        (ae_of_all _ fun _ ↦ abs_nonneg _) hsub_ioc'.eventuallySubset
    have habs1 : |∫ r in s..t.1, 2 * g r * TauCeti.W1p.gradient u r| ≤
        ∫ r in Set.uIoc s t.1, |2 * g r * TauCeti.W1p.gradient u r| := by
      rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc]
      exact MeasureTheory.abs_integral_le_integral_abs
    have hle := le_abs_self (g t.1 ^ 2 - g s ^ 2)
    rw [← hftc] at hle
    linarith [habs1.trans habs2]
  have hint_avg := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
    (hint_g2.add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add hint_g2 intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hint_avg
  have hyoung : ∫ r in a..b, |2 * g r * TauCeti.W1p.gradient u r| ≤
      ε * (∫ r in a..b, TauCeti.W1p.gradient u r ^ 2) +
        ε⁻¹ * (∫ r in a..b, g r ^ 2) := by
    have hpt : ∀ r : ℝ, |2 * g r * TauCeti.W1p.gradient u r| ≤
        ε * TauCeti.W1p.gradient u r ^ 2 + ε⁻¹ * g r ^ 2 := fun r ↦ by
      have hsq : 0 ≤ (√ε * |TauCeti.W1p.gradient u r| - (√ε)⁻¹ * |g r|) ^ 2 := sq_nonneg _
      have hcancel : √ε * (√ε)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hε)
      have h1 : (√ε * |TauCeti.W1p.gradient u r| - (√ε)⁻¹ * |g r|) ^ 2 =
          ε * TauCeti.W1p.gradient u r ^ 2 + ε⁻¹ * g r ^ 2 -
            2 * |g r| * |TauCeti.W1p.gradient u r| := by
        rw [sub_sq, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hε.le, sq_abs, sq_abs]
        calc
          ε * TauCeti.W1p.gradient u r ^ 2 -
              2 * (√ε * |TauCeti.W1p.gradient u r|) * ((√ε)⁻¹ * |g r|) + ε⁻¹ * g r ^ 2
              = ε * TauCeti.W1p.gradient u r ^ 2 + ε⁻¹ * g r ^ 2 -
                  2 * (√ε * (√ε)⁻¹) * |g r| * |TauCeti.W1p.gradient u r| := by ring
          _ = ε * TauCeti.W1p.gradient u r ^ 2 + ε⁻¹ * g r ^ 2 -
                  2 * |g r| * |TauCeti.W1p.gradient u r| := by rw [hcancel]; ring
      rw [abs_mul, abs_mul, Nat.abs_ofNat]
      linarith
    have hmono := intervalIntegral.integral_mono hab.le hint_prod
      ((hint_grad2.const_mul ε).add (hint_g2.const_mul ε⁻¹)) hpt
    rw [intervalIntegral.integral_add (hint_grad2.const_mul ε) (hint_g2.const_mul ε⁻¹),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    exact hmono
  have hg_eq_val : ∫ s in a..b, g s ^ 2 = ∫ s in a..b, TauCeti.W1p.value u s ^ 2 := by
    rw [intervalIntegral_eq_setIntegral_Ioo hab, intervalIntegral_eq_setIntegral_Ioo hab]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u] with s hs
    change TauCeti.W1p.value u s = g s at hs
    rw [hs]
  have hba : 0 < b - a := sub_pos.2 hab
  have hgt : g t.1 = w t := by simp only [g, projIcc_of_mem hab.le t.property]
  change w t ^ 2 ≤ _
  rw [← hgt, ← hg_eq_val]
  have hdiv : g t.1 ^ 2 ≤
      (b - a)⁻¹ * ((∫ s in a..b, g s ^ 2) +
        (b - a) * (ε * (∫ r in a..b, TauCeti.W1p.gradient u r ^ 2) +
          ε⁻¹ * (∫ r in a..b, g r ^ 2))) := by
    rw [← div_eq_inv_mul, le_div_iff₀' hba]
    nlinarith [hyoung]
  have hring : (b - a)⁻¹ * ((∫ s in a..b, g s ^ 2) +
      (b - a) * (ε * (∫ r in a..b, TauCeti.W1p.gradient u r ^ 2) +
        ε⁻¹ * (∫ r in a..b, g r ^ 2))) =
      ε * (∫ s in a..b, TauCeti.W1p.gradient u s ^ 2) +
        ((b - a)⁻¹ + ε⁻¹) * (∫ s in a..b, g s ^ 2) := by
    field_simp
    ring
  linarith

/-- Upper domination of `slWeightedMeasure a b` by a constant multiple of Lebesgue measure. -/
theorem slWeightedMeasure_le {a b : ℝ} :
    slWeightedMeasure a b ≤
      ENNReal.ofReal (Real.exp (2 * b)) • volume.restrict (Set.Ioo a b) := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hs,
    ← setLIntegral_const (μ := volume.restrict (Set.Ioo a b)) s
      (ENNReal.ofReal (Real.exp (2 * b)))]
  refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht _
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [ht.2]))

/-- Lower domination of Lebesgue measure on `(a, b)` by a constant multiple of
`slWeightedMeasure a b`. -/
theorem restrict_Ioo_le_slWeightedMeasure {a b : ℝ} :
    volume.restrict (Set.Ioo a b) ≤
      ENNReal.ofReal (Real.exp (-2 * a)) • slWeightedMeasure a b := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  have hmeas : Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.exp (2 * t)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ennreal_ofReal
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, ← lintegral_const_mul _ hmeas]
  calc
    (volume.restrict (Set.Ioo a b)) s
        = ∫⁻ _ in s, (1 : ℝ≥0∞) ∂volume.restrict (Set.Ioo a b) := by simp
    _ ≤ ∫⁻ t in s, ENNReal.ofReal (Real.exp (-2 * a)) * ENNReal.ofReal (Real.exp (2 * t))
          ∂volume.restrict (Set.Ioo a b) := by
      refine setLIntegral_mono_ae (measurable_const.mul hmeas).aemeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht _
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith [ht.1]))

/-- Bounded inclusion `L²((a, b)) →L[ℝ] L²((a, b), e^{2t} dt)`. -/
def toSLWeightedL2 (a b : ℝ) : SLL2Interval a b →L[ℝ] SLL2Weighted a b :=
  Lp.LpToLpOfMeasureLeSMul (by simp) slWeightedMeasure_le

/-- Definitional unfolding of `toSLWeightedL2`. -/
theorem toSLWeightedL2_def (a b : ℝ) :
    toSLWeightedL2 a b = Lp.LpToLpOfMeasureLeSMul (by simp) slWeightedMeasure_le := rfl

/-- Inner product formula for `toSLWeightedL2`. -/
theorem inner_toSLWeightedL2 {a b : ℝ} (hab : a < b) (f g : SLL2Interval a b) :
    ⟪toSLWeightedL2 a b f, toSLWeightedL2 a b g⟫_ℝ = ∫ t in a..b, Real.exp (2 * t) * f t * g t := by
  rw [MeasureTheory.L2.inner_def,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral_eq_setIntegral_Ioo hab]
  refine integral_congr_ae ?_
  have hac := Measure.absolutelyContinuous_of_le_smul
    (restrict_Ioo_le_slWeightedMeasure (a := a) (b := b))
  filter_upwards [hac.ae_eq (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) slWeightedMeasure_le f),
    hac.ae_eq (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) slWeightedMeasure_le g)] with t hf hg
  change (ENNReal.ofReal (Real.exp (2 * t))).toReal •
    inner ℝ ((toSLWeightedL2 a b f) t) ((toSLWeightedL2 a b g) t) = _
  rw [toSLWeightedL2_def]
  rw [hf, hg, RCLike.inner_apply, conj_trivial, smul_eq_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  ring

/-- `toSLWeightedL2` has dense range (in fact, is surjective). -/
theorem denseRange_toSLWeightedL2 {a b : ℝ} : DenseRange (toSLWeightedL2 a b) := by
  let ofW : SLL2Weighted a b →L[ℝ] SLL2Interval a b :=
    Lp.LpToLpOfMeasureLeSMul (by simp) restrict_Ioo_le_slWeightedMeasure
  refine Function.Surjective.denseRange fun h ↦ ⟨ofW h, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) slWeightedMeasure_le (ofW h),
    (Measure.absolutelyContinuous_of_le_smul slWeightedMeasure_le).ae_eq
      (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp)
        restrict_Ioo_le_slWeightedMeasure h)] with t h1 h2
  exact h1.trans h2

/-- `L²((a, b), e^{2t} dt)` is infinite-dimensional whenever `a < b`. -/
theorem not_finiteDimensional_slWeightedL2 {a b : ℝ} (hab : a < b) :
    ¬ FiniteDimensional ℝ (SLL2Weighted a b) := by
  intro _hfin
  let ofW : SLL2Weighted a b →L[ℝ] SLL2Interval a b :=
    Lp.LpToLpOfMeasureLeSMul (by simp) restrict_Ioo_le_slWeightedMeasure
  have hsurj : Function.Surjective ofW := fun f ↦ by
    refine ⟨toSLWeightedL2 a b f, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (by simp)
        restrict_Ioo_le_slWeightedMeasure (toSLWeightedL2 a b f),
      (Measure.absolutelyContinuous_of_le_smul restrict_Ioo_le_slWeightedMeasure).ae_eq
        (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) slWeightedMeasure_le f)] with t h1 h2
    exact h1.trans h2
  exact MeasureTheory.L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) volume isOpen_Ioo
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩ (Module.Finite.of_surjective ofW.toLinearMap hsurj)

/-- Elliptic/ODE regularity bootstrap on `(a, b)` for weak eigenfunctions of
`-w'' = μ e^{2t} w` in a closed subspace `Vsub ⊆ H¹((a, b))` containing `H¹₀((a, b))`. -/
theorem sl_ode_regularity_bootstrap {a b μ cAA cAB cBB : ℝ} (hab : a < b)
    (Vsub : ClosedSubmodule ℝ (SLH1Interval a b))
    (hw1p0 : TauCeti.w1p0Submodule volume (slIntervalOpens a b) 2 ≤ Vsub.toSubmodule)
    (u : Vsub)
    (heq : ∀ v : Vsub,
      ⟪TauCeti.W1p.gradient (u : SLH1Interval a b), TauCeti.W1p.gradient (v : SLH1Interval a b)⟫_ℝ +
        cAA * (TauCeti.W1p.intervalTraceL hab (u : SLH1Interval a b)).1 *
          (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).1 +
        cAB * ((TauCeti.W1p.intervalTraceL hab (u : SLH1Interval a b)).1 *
          (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).2 +
          (TauCeti.W1p.intervalTraceL hab (u : SLH1Interval a b)).2 *
          (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).1) +
        cBB * (TauCeti.W1p.intervalTraceL hab (u : SLH1Interval a b)).2 *
          (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).2 =
        μ * ∫ t in a..b, Real.exp (2 * t) *
          TauCeti.W1p.value (u : SLH1Interval a b) t *
          TauCeti.W1p.value (v : SLH1Interval a b) t) :
    ∃ w : ℝ → ℝ,
      ContDiffOn ℝ ∞ w (Set.Icc a b) ∧
      (∀ t : ℝ, HasDerivAt w (deriv w t) t) ∧
      (∀ t (ht : t ∈ Set.Icc a b),
        w t = TauCeti.W1p.intervalRepresentativeL hab (u : SLH1Interval a b) ⟨t, ht⟩) ∧
      (TauCeti.W1p.gradient (u : SLH1Interval a b) =ᵐ[volume.restrict (Set.Ioo a b)] deriv w) ∧
      (∀ t ∈ Set.Ioo a b, -deriv (deriv w) t = μ * Real.exp (2 * t) * w t) ∧
      ∀ v : Vsub,
        deriv w b * (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).2 -
          deriv w a * (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).1 +
          cAA * w a * (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).1 +
          cAB * (w a * (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).2 +
            w b * (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).1) +
          cBB * w b * (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).2 = 0 := by
  let ubar := TauCeti.W1p.intervalRepresentativeL hab (u : SLH1Interval a b)
  let utilde : ℝ → ℝ := fun t ↦ ubar (projIcc a b hab.le t)
  have hutilde_cont : Continuous utilde := ubar.continuous.comp continuous_projIcc
  let f : ℝ → ℝ := fun t ↦ μ * Real.exp (2 * t) * utilde t
  have hf_cont : Continuous f := by fun_prop
  let F : ℝ → ℝ := fun t ↦ ∫ s in a..t, f s
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (f t) t := fun t ↦
    (hf_cont.integral_hasStrictDerivAt a t).hasDerivAt
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.2 fun t ↦ (hF_deriv t).continuousAt
  have hdubois : ∀ (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Set.Ioo a b →
      ∫ t : ℝ, deriv ψ t • (TauCeti.W1p.gradient (u : SLH1Interval a b) t + F t) = 0 := by
    intro ψ hψ hψs
    have hψc : HasCompactSupport ψ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self)
    let φ : 𝓓(slIntervalOpens a b, ℝ) := ⟨ψ, hψ, hψc, hψs⟩
    let v0 := TauCeti.W1p.ofTestFunctionₗ volume (slIntervalOpens a b) 2 φ
    have hv0_mem := TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := volume) (p := 2) φ
    have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab hv0_mem
    have hv_eq := heq ⟨v0, hw1p0 hv0_mem⟩
    dsimp only at hv_eq
    rw [htr] at hv_eq
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at hv_eq
    have hgrad_inner :
        ⟪TauCeti.W1p.gradient (u : SLH1Interval a b), TauCeti.W1p.gradient v0⟫_ℝ =
          ∫ t in a..b, TauCeti.W1p.gradient (u : SLH1Interval a b) t * deriv ψ t := by
      rw [MeasureTheory.L2.inner_def, intervalIntegral_eq_setIntegral_Ioo hab]
      refine integral_congr_ae ?_
      have hg : TauCeti.W1p.gradient v0 =ᵐ[volume.restrict (slIntervalOpens a b)]
          _root_.gradient (φ : ℝ → ℝ) := by
        dsimp only [v0]
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
        exact TauCeti.gradientTestFunctionLp_apply_ae 2 φ
      filter_upwards [hg] with t ht
      rw [ht, RCLike.inner_apply, conj_trivial, gradient_eq_deriv', mul_comm]
      rfl
    have hrhs :
        (μ * ∫ t in a..b, Real.exp (2 * t) *
          TauCeti.W1p.value (u : SLH1Interval a b) t * TauCeti.W1p.value v0 t) =
          ∫ t in a..b, f t * ψ t := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral_eq_setIntegral_Ioo hab, intervalIntegral_eq_setIntegral_Ioo hab]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (u : SLH1Interval a b),
        TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with t hu ht
      rw [hu, ht]
      change μ * (Real.exp (2 * t) * ubar (projIcc a b hab.le t) * ψ t) =
        μ * Real.exp (2 * t) * ubar (projIcc a b hab.le t) * ψ t
      ring
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t ↦ -F t) (u' := fun t ↦ -f t) (v := ψ) (v' := deriv ψ)
      (fun t _ ↦ (hF_deriv t).neg)
      (fun t _ ↦ (hψ.differentiable (by simp) t).hasDerivAt)
      (hf_cont.neg.intervalIntegrable a b)
      ((hψ.continuous_deriv (by simp)).intervalIntegrable a b)
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).1.ne rfl,
      image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).2.ne rfl,
      mul_zero, mul_zero, sub_zero] at hibp
    have hibp' : ∫ t in a..b, (-F t) * deriv ψ t = ∫ t in a..b, f t * ψ t := by
      have heq1 : ∫ t in a..b, (-f t) * ψ t = -∫ t in a..b, f t * ψ t := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      linarith
    have hint1 : IntervalIntegrable
        (fun t ↦ TauCeti.W1p.gradient (u : SLH1Interval a b) t * deriv ψ t) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
      exact (Lp.memLp (TauCeti.W1p.gradient (u : SLH1Interval a b))).integrable_mul
        (memLp_two_Ioo_of_continuous (hψ.continuous_deriv (by simp)) a b)
    have hint2 : IntervalIntegrable (fun t ↦ F t * deriv ψ t) volume a b :=
      (hF_cont.mul (hψ.continuous_deriv (by simp))).intervalIntegrable a b
    have hsum :
        ∫ t in a..b, (TauCeti.W1p.gradient (u : SLH1Interval a b) t + F t) * deriv ψ t = 0 := by
      have hcongr :
          ∫ t in a..b, (TauCeti.W1p.gradient (u : SLH1Interval a b) t + F t) * deriv ψ t =
            (∫ t in a..b, TauCeti.W1p.gradient (u : SLH1Interval a b) t * deriv ψ t) +
              ∫ t in a..b, F t * deriv ψ t := by
        rw [← intervalIntegral.integral_add hint1 hint2]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      have hnegF : ∫ t in a..b, F t * deriv ψ t = -∫ t in a..b, (-F t) * deriv ψ t := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hcongr, hnegF, hibp', ← hrhs, ← hgrad_inner, hv_eq, add_neg_cancel]
    have hset : ∫ t in Set.Ioo a b,
        deriv ψ t • (TauCeti.W1p.gradient (u : SLH1Interval a b) t + F t) = 0 := by
      rw [← intervalIntegral_eq_setIntegral_Ioo hab, ← hsum]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp [smul_eq_mul, mul_comm]
    rw [← hset]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    have hnot : t ∉ tsupport ψ := fun h ↦ ht (hψs h)
    have hderiv0 : deriv ψ t = 0 := by
      have hev : ψ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
      rw [hev.deriv_eq]
      simp
    simp [hderiv0]
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  have hgrad_int :
      IntegrableOn (TauCeti.W1p.gradient (u : SLH1Interval a b)) (Set.Ioo a b) volume :=
    (Lp.memLp (TauCeti.W1p.gradient (u : SLH1Interval a b))).integrable one_le_two
  have hloc : LocallyIntegrableOn
      (fun t ↦ TauCeti.W1p.gradient (u : SLH1Interval a b) t + F t) (Set.Ioo a b) volume :=
    hgrad_int.locallyIntegrableOn.add
      ((hF_cont.locallyIntegrable (μ := volume)).locallyIntegrableOn (Set.Ioo a b))
  obtain ⟨c, hc⟩ := hloc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hdubois
  let w' : ℝ → ℝ := fun t ↦ c - F t
  let w : ℝ → ℝ := fun t ↦ ubar ⟨a, left_mem_Icc.2 hab.le⟩ + ∫ s in a..t, w' s
  have hw'_cont : Continuous w' := continuous_const.sub hF_cont
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (w' t) t := fun t ↦
    (hw'_cont.integral_hasStrictDerivAt a t).hasDerivAt.const_add _
  have hw'_deriv : ∀ t : ℝ, HasDerivAt w' (-f t) t := fun t ↦ (hF_deriv t).const_sub c
  have hw_eq_ubar : ∀ t (ht : t ∈ Set.Icc a b), w t = ubar ⟨t, ht⟩ := by
    intro t ht
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab
      (u : SLH1Interval a b) ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, ht⟩
    dsimp only at hftc
    have hint_eq : ∫ s in a..t, TauCeti.W1p.gradient (u : SLH1Interval a b) s =
        ∫ s in a..t, w' s := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      have hsub : Set.Ioc a t ⊆ Set.Ioo a b ∪ {b} := fun s hs ↦ by
        rcases lt_or_eq_of_le (hs.2.trans ht.2) with hlt | rfl
        · exact Or.inl ⟨hs.1, hlt⟩
        · exact Or.inr rfl
      have hsingle : volume.restrict (Set.Ioo a b ∪ {b}) = volume.restrict (Set.Ioo a b) := by
        rw [Measure.restrict_union (by simp) (measurableSet_singleton b),
          Measure.restrict_singleton, measure_singleton, zero_smul, add_zero]
      refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub ?_)
      rw [hsingle]
      filter_upwards [hc] with s hs
      change TauCeti.W1p.gradient (u : SLH1Interval a b) s = c - F s
      linarith
    rw [hint_eq] at hftc
    dsimp only [w]
    linarith
  have hw_smooth : ContDiffOn ℝ ∞ w (Set.Icc a b) := by
    let G : ℝ → ℝ × ℝ × ℝ := fun t ↦ (t, w t, w' t)
    let Vfield : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (1, p.2.2, -μ * Real.exp (2 * p.1) * p.2.1)
    have hG : ∀ t ∈ Set.Icc a b, HasDerivWithinAt G (Vfield (G t)) (Set.Icc a b) t := by
      intro t ht
      have hf_eq : -f t = -μ * Real.exp (2 * t) * w t := by
        simp only [f, utilde, projIcc_of_mem hab.le ht, hw_eq_ubar t ht]
        ring
      have hw'd : HasDerivAt w' (-μ * Real.exp (2 * t) * w t) t := by
        rw [← hf_eq]
        exact hw'_deriv t
      exact (hasDerivAt_id' t).hasDerivWithinAt.prodMk
        ((hw_deriv t).hasDerivWithinAt.prodMk hw'd.hasDerivWithinAt)
    have hcontDiff := TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp
      (uniqueDiffOn_Icc hab) (by fun_prop : ContDiff ℝ ∞ Vfield).contDiffOn (mapsTo_univ _ _) hG
    exact (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ p.2.1)).comp_contDiffOn
      (hcontDiff.of_le (by simp))
  have hw_deriv_eq : ∀ t : ℝ, deriv w t = w' t := fun t ↦ (hw_deriv t).deriv
  have hgrad_ae : TauCeti.W1p.gradient (u : SLH1Interval a b) =ᵐ[volume.restrict (Set.Ioo a b)]
      deriv w := by
    filter_upwards [hc] with t ht
    rw [hw_deriv_eq t]
    change _ = c - F t
    linarith
  have hw_ode : ∀ t ∈ Set.Ioo a b, -deriv (deriv w) t = μ * Real.exp (2 * t) * w t := by
    intro t ht
    rw [funext hw_deriv_eq, (hw'_deriv t).deriv]
    simp only [f, utilde, projIcc_of_mem hab.le (Ioo_subset_Icc_self ht),
      hw_eq_ubar t (Ioo_subset_Icc_self ht)]
    ring
  refine ⟨w, hw_smooth, fun t ↦ by rw [hw_deriv_eq t]; exact hw_deriv t, hw_eq_ubar, hgrad_ae,
    hw_ode, fun v ↦ ?_⟩
  have hw_ibp :
      ⟪TauCeti.W1p.gradient (u : SLH1Interval a b), TauCeti.W1p.gradient (v : SLH1Interval a b)⟫_ℝ =
        deriv w b * (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).2 -
          deriv w a * (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).1 +
          μ * ∫ t in a..b, Real.exp (2 * t) *
            TauCeti.W1p.value (u : SLH1Interval a b) t *
            TauCeti.W1p.value (v : SLH1Interval a b) t := by
    let vbar := TauCeti.W1p.intervalRepresentativeL hab (v : SLH1Interval a b)
    let gv : ℝ → ℝ := fun t ↦ vbar (projIcc a b hab.le t)
    have hw'_ac : AbsolutelyContinuousOnInterval w' a b :=
      ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).sub
        ((hf_cont.intervalIntegrable a b).absolutelyContinuousOnInterval_intervalIntegral'
          left_mem_uIcc) |>.congr fun t _ ↦ by
        simp [w', F]
    have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      hw'_ac
      (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab
        (v : SLH1Interval a b))
      (ae_of_all _ fun t _ ↦ hw'_deriv t)
      (TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab (v : SLH1Interval a b))
    have hL :
        ∫ t in a..b, w' t * TauCeti.W1p.gradient (v : SLH1Interval a b) t =
          ⟪TauCeti.W1p.gradient (u : SLH1Interval a b),
            TauCeti.W1p.gradient (v : SLH1Interval a b)⟫_ℝ := by
      rw [MeasureTheory.L2.inner_def, intervalIntegral_eq_setIntegral_Ioo hab]
      refine integral_congr_ae ?_
      filter_upwards [hgrad_ae] with t ht
      rw [ht, hw_deriv_eq t, RCLike.inner_apply, conj_trivial, mul_comm]
    have hR : -∫ t in a..b, (-f t) * gv t =
        μ * ∫ t in a..b, Real.exp (2 * t) *
          TauCeti.W1p.value (u : SLH1Interval a b) t *
          TauCeti.W1p.value (v : SLH1Interval a b) t := by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul,
        intervalIntegral_eq_setIntegral_Ioo hab, intervalIntegral_eq_setIntegral_Ioo hab]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (u : SLH1Interval a b),
        TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (v : SLH1Interval a b)] with t hu hv
      rw [hu, hv]
      simp only [f, utilde, gv]
      ring
    have hgva : gv a = (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).1 := by
      simp [gv, vbar, TauCeti.W1p.intervalTraceL_apply]
    have hgvb : gv b = (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).2 := by
      simp [gv, vbar, TauCeti.W1p.intervalTraceL_apply]
    change ∫ t in a..b, w' t * TauCeti.W1p.gradient (v : SLH1Interval a b) t =
      w' b * gv b - w' a * gv a - ∫ t in a..b, (-f t) * gv t at hibp
    rw [hL, hgva, hgvb, ← hw_deriv_eq a, ← hw_deriv_eq b, sub_eq_add_neg, hR] at hibp
    exact hibp
  have hu_tr1 : (TauCeti.W1p.intervalTraceL hab (u : SLH1Interval a b)).1 = w a := by
    rw [TauCeti.W1p.intervalTraceL_apply]
    exact (hw_eq_ubar a (left_mem_Icc.2 hab.le)).symm
  have hu_tr2 : (TauCeti.W1p.intervalTraceL hab (u : SLH1Interval a b)).2 = w b := by
    rw [TauCeti.W1p.intervalTraceL_apply]
    exact (hw_eq_ubar b (right_mem_Icc.2 hab.le)).symm
  have hv_full := heq v
  rw [hw_ibp, hu_tr1, hu_tr2] at hv_full
  linarith

/-- Image of `(log R₁, log R₂)` under `Real.exp` is `(R₁, R₂)`. -/
theorem image_exp_Ioo {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    Real.exp '' Set.Ioo (Real.log R₁) (Real.log R₂) = Set.Ioo R₁ R₂ := by
  ext r
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    exact ⟨(Real.log_lt_iff_lt_exp hR₁).1 h1, (Real.lt_log_iff_exp_lt (hR₁.trans hR₁₂)).1 h2⟩
  · intro ⟨h1, h2⟩
    exact ⟨Real.log r, ⟨Real.log_lt_log hR₁ h1, Real.log_lt_log (hR₁.trans h1) h2⟩,
      Real.exp_log (hR₁.trans h1)⟩

/-- Change of variables `r = exp t` for interval integrals on `[R₁, R₂]`. -/
theorem radial_integral_eq_log {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (g : ℝ → ℝ) :
    ∫ r in R₁..R₂, g r =
      ∫ t in Real.log R₁..Real.log R₂, Real.exp t * g (Real.exp t) := by
  have hab : Real.log R₁ < Real.log R₂ := Real.log_lt_log hR₁ hR₁₂
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioo (Real.log R₁) (Real.log R₂)) measurableSet_Ioo
    (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn g
  rw [image_exp_Ioo hR₁ hR₁₂] at h
  rw [intervalIntegral_eq_setIntegral_Ioo hR₁₂, intervalIntegral_eq_setIntegral_Ioo hab, h]
  refine integral_congr_ae ?_
  filter_upwards with t
  rw [abs_of_pos (Real.exp_pos t), smul_eq_mul]

end Papers.arxiv_2311_18308

end
