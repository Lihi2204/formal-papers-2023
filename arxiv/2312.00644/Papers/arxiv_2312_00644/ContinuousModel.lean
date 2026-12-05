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

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Planar Euler's Elastica: Constrained Variational Model and Exact Equilibria

Constrained second-order variational theory, Euler-Lagrange equilibrium equations, clamped boundary
value data, spatial grid nodes, and exact straight-line and non-zero-curvature circular equilibrium
witnesses (including closed-loop multiplicity) for planar Euler's elastica in
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `EulerElastica.unitDir`, `EulerElastica.IsInextensibleOn`, `EulerElastica.bendingEnergy`,
  `EulerElastica.inner_deriv_deriv_eq_zero_of_isInextensibleOn`,
  `EulerElastica.planarCurvature_eq_norm_deriv_deriv_of_isInextensibleOn`,
  `EulerElastica.integral_planarCurvature_sq_eq_bendingEnergy`: planar unit tangent direction
  `θ ↦ (cos θ, sin θ)`, arc-length inextensibility `‖q'(s)‖ = 1` on `[0, L]`, normal acceleration
  orthogonality `⟪q'(s), q''(s)⟫ = 0`, curvature identity `κ(s) = ‖q''(s)‖`, and Euler-Bernoulli
  bending energy `∫₀ᴸ ‖q''(s)‖² ds`.
* `EulerElastica.unconstrainedLagrangian`, `EulerElastica.inextensibilityConstraint`,
  `EulerElastica.augmentedLagrangian`, `EulerElastica.continuousAction`,
  `EulerElastica.continuousAction_eq_half_stiffness_mul_bendingEnergy`: constrained second-order
  Lagrangian density, inextensibility constraint `‖q'‖² - 1`, augmented Lagrangian, continuous
  action functional, and reduction to `(1 / 2) * EI * ∫₀ᴸ ‖q''(s)‖² ds` along inextensible curves.
* `EulerElastica.hasGradientAt_unconstrainedLagrangian_ddq`,
  `EulerElastica.hasGradientAt_inextensibilityConstraint_dq`,
  `EulerElastica.IsClampedVariation`, `EulerElastica.IsContinuousElasticaEquilibrium`,
  `EulerElastica.isContinuousElasticaEquilibrium_iff_gradient_eulerLagrange`,
  `EulerElastica.hasDerivAt_continuousAction`,
  `EulerElastica.stationary_continuousAction_iff_isContinuousElasticaEquilibrium`: partial
  gradients in `EuclideanSpace ℝ (Fin 2)`, clamped second-order variations, fourth-order constrained
  Euler-Lagrange equations, first variation formula, and equivalence with Hamilton's principle of
  stationary action.
* `EulerElastica.BoundaryCondition`, `EulerElastica.BoundaryCondition.equivFin8`,
  `EulerElastica.bothEndsBC`, `EulerElastica.rightEndBC`, `EulerElastica.stepSize`,
  `EulerElastica.gridNode`, `EulerElastica.paperNormalizedNode`,
  `EulerElastica.paperNormalizedNode_ne_gridNode_paper_params`: clamped boundary data in
  `EuclideanSpace ℝ (Fin 2)` and its linear equivalence to `Fin 8 → ℝ`, `both-ends` and `right-end`
  tangent families, equidistant spatial grid `s_k = k * (L / N)`, and comparison with the
  normalized node formula `s_k = k * h / L = k / N`.
* `EulerElastica.lineElastica`, `EulerElastica.circularElastica`,
  `EulerElastica.circularMultiplier`,
  `EulerElastica.isContinuousElasticaEquilibrium_lineElastica`,
  `EulerElastica.isContinuousElasticaEquilibrium_circularElastica`,
  `EulerElastica.exists_rightEnd_curved_equilibrium`,
  `EulerElastica.exists_distinct_closed_curved_equilibria`: exact smooth straight-line and curved
  circular solutions of the nonlinear fourth-order Euler-Lagrange system, right-end curved
  equilibrium witness, and closed-loop elastic multiplicity witness.

## Source correspondence

Formalizes the continuous mathematical model and boundary-value setup of
`mainV2.tex` (`arXiv:2312.00644v2`):
* `\label{secintro}`: planar inextensible centerline `q : ℝ → EuclideanSpace ℝ (Fin 2)` and bending
  energy minimization under clamped boundary conditions.
* `\label{secmodel}` (lines 148–156): `unitDir`, `IsInextensibleOn`, `bendingEnergy`,
  `planarCurvature_eq_norm_deriv_deriv_of_eventually`,
  `planarCurvature_eq_norm_deriv_deriv_of_isInextensibleOn`,
  `integral_planarCurvature_sq_eq_bendingEnergy`.
* `\label{eq:L_unconstrained_elastica}`, `\label{eq:constraint}`, `\label{eq:L_static_elastica}`,
  `\label{eq:action_integral}` (Eqs. 1–4, lines 157–185): `unconstrainedLagrangian`,
  `inextensibilityConstraint`, `augmentedLagrangian`, `continuousAction`,
  `augmentedLagrangian_eq_unconstrainedLagrangian_of_isInextensibleOn`,
  `continuousAction_eq_half_stiffness_mul_bendingEnergy`.
* `\label{eq:second_order_ELeq}` (Eq. 5, lines 186–196): partial `HasGradientAt` / `gradient`
  identities, `IsClampedVariation`, `IsContinuousElasticaEquilibrium`,
  `isContinuousElasticaEquilibrium_iff_gradient_eulerLagrange`, `hasDerivAt_continuousAction`,
  `stationary_continuousAction_iff_isContinuousElasticaEquilibrium`, `BoundaryCondition`.
* `\label{subsec:bifurcation}` (lines 199, 238–246): `stepSize`, `gridNode`, `bothEndsBC`,
  `rightEndBC`, `lineElastica`, `circularElastica`, `circularMultiplier`,
  `exists_rightEnd_curved_equilibrium`, `exists_distinct_closed_curved_equilibria`.
* `\label{bdata}` (Eq. 10) and Section 3, line 290 (lines 285–290): `BoundaryCondition.equivFin8`,
  `BoundaryCondition.IsSatisfiedBy`, `paperNormalizedNode`, `paperNormalizedNode_eq_div_nat`,
  `paperNormalizedNode_ne_gridNode_paper_params`.

-/

public section

open Filter MeasureTheory Set
open scoped EuclideanSpace Gradient InnerProductSpace Interval Real Topology

namespace Papers.arxiv_2312_00644

/-! ### Section 1: Planar Unit Direction, Inextensibility, Curvature, and Bending Energy -/

section UnitDirAndCurvature

private lemma eq_zero_on_Icc_of_Ioo {E : Type*} [TopologicalSpace E] [T2Space E] [Zero E]
    {L : ℝ} {f : ℝ → E} (hL : 0 < L) (hf : Continuous f) (hIoo : ∀ s ∈ Set.Ioo 0 L, f s = 0) :
    ∀ s ∈ Set.Icc 0 L, f s = 0 := by
  have hclos : Set.Icc 0 L ⊆ {s | f s = 0} := by
    rw [← closure_Ioo hL.ne]
    exact closure_minimal hIoo (isClosed_eq hf continuous_const)
  exact fun s hs ↦ hclos hs

/-- Planar unit direction `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`, defined by rotating the
first standard basis vector by angle `θ`. -/
noncomputable def unitDir (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.planarRot θ (EuclideanSpace.single 0 1)

/-- Definitional unfolding of `EulerElastica.unitDir`. -/
theorem unitDir_def (θ : ℝ) :
    unitDir θ = EuclideanGeometry.planarRot θ (EuclideanSpace.single 0 1) := by rfl

@[simp, grind =]
theorem unitDir_apply_zero (θ : ℝ) : unitDir θ 0 = Real.cos θ := by simp [unitDir_def]

@[simp, grind =]
theorem unitDir_apply_one (θ : ℝ) : unitDir θ 1 = Real.sin θ := by simp [unitDir_def]

@[simp]
theorem unitDir_zero : unitDir 0 = EuclideanSpace.single 0 1 := by simp [unitDir_def]

@[simp]
theorem unitDir_pi : unitDir π = -EuclideanSpace.single 0 1 := by simp [unitDir_def]

/-- Rotating `unitDir θ` by angle `φ` shifts the angle to `φ + θ`. -/
theorem planarRot_unitDir (φ θ : ℝ) :
    EuclideanGeometry.planarRot φ (unitDir θ) = unitDir (φ + θ) := by
  rw [unitDir_def, unitDir_def, ← EuclideanGeometry.planarRot_add]

@[simp]
theorem norm_unitDir (θ : ℝ) : ‖unitDir θ‖ = 1 := by
  rw [unitDir_def, LinearIsometryEquiv.norm_map]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0

/-- Derivative of `unitDir` with respect to angle `θ` is `rot90 (unitDir θ) = (-sin θ, cos θ)`. -/
theorem hasDerivAt_unitDir (θ : ℝ) :
    HasDerivAt unitDir (EuclideanGeometry.rot90 (unitDir θ)) θ :=
  EuclideanGeometry.hasDerivAt_planarRot_apply θ (EuclideanSpace.single 0 1)

/-- Pointwise derivative formula `deriv unitDir θ = rot90 (unitDir θ)`. -/
theorem deriv_unitDir (θ : ℝ) : deriv unitDir θ = EuclideanGeometry.rot90 (unitDir θ) :=
  (hasDerivAt_unitDir θ).deriv

/-- Derivative of `θ ↦ rot90 (unitDir θ)` equals `-unitDir θ`. -/
theorem hasDerivAt_rot90_unitDir (θ : ℝ) :
    HasDerivAt (fun φ ↦ EuclideanGeometry.rot90 (unitDir φ)) (-unitDir θ) θ := by
  simpa only [Function.comp_def, EuclideanGeometry.rot90CLM_apply,
    EuclideanGeometry.rot90_rot90] using
    EuclideanGeometry.rot90CLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_unitDir θ)

/-- Smoothness (`C^n` for every `n : WithTop ℕ∞`, including `C^∞` and `⊤`) of `unitDir`. -/
theorem contDiff_unitDir {n : WithTop ℕ∞} : ContDiff ℝ n unitDir := by
  have hfun : unitDir = fun θ ↦
      Real.cos θ • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        Real.sin θ • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
    ext θ i; fin_cases i <;> simp
  rw [hfun]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

/-- Global `1`-Lipschitz bound `‖unitDir α - unitDir β‖ ≤ |α - β|` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_unitDir_sub_unitDir_le (α β : ℝ) : ‖unitDir α - unitDir β‖ ≤ |α - β| := by
  simpa only [one_mul, Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := unitDir)
      (f' := fun θ ↦ EuclideanGeometry.rot90 (unitDir θ)) (C := 1)
      (fun θ _ ↦ (hasDerivAt_unitDir θ).hasDerivWithinAt)
      (fun θ _ ↦ by rw [EuclideanGeometry.norm_rot90, norm_unitDir]) (mem_univ β) (mem_univ α)

/-- Arc-length inextensibility condition `‖q'(s)‖ = 1` for all `s ∈ [0, L]`. -/
def IsInextensibleOn (q : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) : Prop :=
  ∀ s ∈ Set.Icc 0 L, ‖deriv q s‖ = 1

/-- Definitional unfolding of `EulerElastica.IsInextensibleOn`. -/
theorem isInextensibleOn_def (q : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    IsInextensibleOn q L = ∀ s ∈ Set.Icc 0 L, ‖deriv q s‖ = 1 := by rfl

@[simp, grind =]
theorem isInextensibleOn_iff (q : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    IsInextensibleOn q L ↔ ∀ s ∈ Set.Icc 0 L, ‖deriv q s‖ = 1 := by rfl

/-- Local orthogonality of velocity and acceleration: if `q` is `C²` at `s` and `‖q'(t)‖ = 1`
near `s`, then `⟪q'(s), q''(s)⟫ = 0`. -/
theorem inner_deriv_deriv_eq_zero_of_eventually {q : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hq : ContDiffAt ℝ 2 q s) (hunit : ∀ᶠ t in 𝓝 s, ‖deriv q t‖ = 1) :
    ⟪deriv q s, deriv (deriv q) s⟫_ℝ = 0 := by
  have hd2 : HasDerivAt (deriv q) (deriv (deriv q) s) s :=
    ((hq.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hconst : (fun t ↦ ⟪deriv q t, deriv q t⟫_ℝ) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
    hunit.mono fun t ht ↦ by
      change ⟪deriv q t, deriv q t⟫_ℝ = 1; rw [real_inner_self_eq_norm_sq, ht, one_pow]
  have hzero :=
    (hd2.inner ℝ hd2).unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hconst)
  have hcomm : ⟪deriv (deriv q) s, deriv q s⟫_ℝ = ⟪deriv q s, deriv (deriv q) s⟫_ℝ :=
    real_inner_comm _ _
  linarith

/-- Local arc-length curvature identity: if `q` is `C²` at `s` and `‖q'(t)‖ = 1` near `s`, then
`planarCurvature q s = ‖q''(s)‖`. -/
theorem planarCurvature_eq_norm_deriv_deriv_of_eventually {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s : ℝ} (hq : ContDiffAt ℝ 2 q s) (hunit : ∀ᶠ t in 𝓝 s, ‖deriv q t‖ = 1) :
    EuclideanGeometry.planarCurvature q s = ‖deriv (deriv q) s‖ :=
  EuclideanGeometry.planarCurvature_of_norm_deriv_eq_one_eventually hq hunit

/-- On `[0, L]` with `0 < L`, every `C²` inextensible curve satisfies `⟪q'(s), q''(s)⟫ = 0` at
every point `s ∈ [0, L]`, including both endpoints `0` and `L`. -/
theorem inner_deriv_deriv_eq_zero_of_isInextensibleOn {q : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hq : ContDiff ℝ 2 q) (hinext : IsInextensibleOn q L) :
    ∀ s ∈ Set.Icc 0 L, ⟪deriv q s, deriv (deriv q) s⟫_ℝ = 0 := by
  have hd1 : Continuous (deriv q) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hq.continuous_iteratedDeriv 1 (by norm_num)
  have hd2 : Continuous (deriv (deriv q)) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hq.continuous_iteratedDeriv 2 (by norm_num)
  exact eq_zero_on_Icc_of_Ioo hL (hd1.inner hd2) fun t ht ↦
    inner_deriv_deriv_eq_zero_of_eventually hq.contDiffAt
      (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hinext)

/-- Arc-length curvature identity on `[0, L]` (`0 < L`): for a `C²` curve `q` satisfying
`IsInextensibleOn q L`, `planarCurvature q s = ‖q''(s)‖` holds for all `s ∈ [0, L]`. -/
theorem planarCurvature_eq_norm_deriv_deriv_of_isInextensibleOn {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    {L : ℝ} (hL : 0 < L) (hq : ContDiff ℝ 2 q) (hinext : IsInextensibleOn q L) :
    ∀ s ∈ Set.Icc 0 L, EuclideanGeometry.planarCurvature q s = ‖deriv (deriv q) s‖ := by
  intro s hs
  have hunit : ‖deriv q s‖ = 1 := hinext s hs
  have horth := inner_deriv_deriv_eq_zero_of_isInextensibleOn hL hq hinext s hs
  have hlag := EuclideanGeometry.planarCross_sq_add_inner_sq (deriv q s) (deriv (deriv q) s)
  rw [horth, hunit] at hlag
  rw [EuclideanGeometry.planarCurvature_def,
    EuclideanGeometry.planarSignedCurvature_of_norm_deriv_eq_one hunit, ← Real.sqrt_sq_eq_abs,
    show EuclideanGeometry.planarCross (deriv q s) (deriv (deriv q) s) ^ 2 =
      ‖deriv (deriv q) s‖ ^ 2 by linarith,
    Real.sqrt_sq (norm_nonneg _)]

/-- Euler-Bernoulli bending energy functional `∫₀ᴸ ‖q''(s)‖² ds` of a planar curve `q` on
`[0, L]`. -/
noncomputable def bendingEnergy (L : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ s in (0 : ℝ)..L, ‖deriv (deriv q) s‖ ^ 2

/-- Definitional unfolding of `EulerElastica.bendingEnergy`. -/
theorem bendingEnergy_def (L : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) :
    bendingEnergy L q = ∫ s in (0 : ℝ)..L, ‖deriv (deriv q) s‖ ^ 2 := by rfl

/-- Nonnegativity of `bendingEnergy L q` when `0 ≤ L`. -/
theorem bendingEnergy_nonneg {L : ℝ} (hL : 0 ≤ L) (q : ℝ → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ bendingEnergy L q := by
  rw [bendingEnergy_def]; exact intervalIntegral.integral_nonneg hL fun _ _ ↦ sq_nonneg _

/-- Along a `C²` inextensible curve on `[0, L]` (`0 < L`), the geometric squared-curvature integral
`∫₀ᴸ κ(s)² ds` coincides with `bendingEnergy L q = ∫₀ᴸ ‖q''(s)‖² ds`. -/
theorem integral_planarCurvature_sq_eq_bendingEnergy {L : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hL : 0 < L) (hq : ContDiff ℝ 2 q) (hinext : IsInextensibleOn q L) :
    (∫ s in (0 : ℝ)..L, EuclideanGeometry.planarCurvature q s ^ 2) = bendingEnergy L q := by
  rw [bendingEnergy_def]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hL.le] at hs
  rw [planarCurvature_eq_norm_deriv_deriv_of_isInextensibleOn hL hq hinext s hs]

end UnitDirAndCurvature

/-! ### Section 2: Constrained Second-Order Lagrangian and Continuous Action -/

section LagrangianAndAction

/-- Unconstrained second-order Euler-Bernoulli Lagrangian `L(q, q', q'') = (1 / 2) EI ‖q''‖²` on
`EuclideanSpace ℝ (Fin 2)` with bending stiffness `stiffness = EI`. -/
@[nolint unusedArguments]
noncomputable def unconstrainedLagrangian (stiffness : ℝ) :
    (q dq ddq : EuclideanSpace ℝ (Fin 2)) → ℝ :=
  fun _ _ ddq ↦ (1 / 2) * stiffness * ‖ddq‖ ^ 2

/-- Definitional unfolding of `EulerElastica.unconstrainedLagrangian`. -/
theorem unconstrainedLagrangian_def (stiffness : ℝ) (q dq ddq : EuclideanSpace ℝ (Fin 2)) :
    unconstrainedLagrangian stiffness q dq ddq = (1 / 2) * stiffness * ‖ddq‖ ^ 2 := by rfl

@[simp, grind =]
theorem unconstrainedLagrangian_apply (stiffness : ℝ) (q dq ddq : EuclideanSpace ℝ (Fin 2)) :
    unconstrainedLagrangian stiffness q dq ddq = (1 / 2) * stiffness * ‖ddq‖ ^ 2 := by rfl

/-- Pointwise arc-length inextensibility constraint `Φ(q, q') = ‖q'‖² - 1` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[nolint unusedArguments]
noncomputable def inextensibilityConstraint : (q dq : EuclideanSpace ℝ (Fin 2)) → ℝ :=
  fun _ dq ↦ ‖dq‖ ^ 2 - 1

/-- Definitional unfolding of `EulerElastica.inextensibilityConstraint`. -/
theorem inextensibilityConstraint_def (q dq : EuclideanSpace ℝ (Fin 2)) :
    inextensibilityConstraint q dq = ‖dq‖ ^ 2 - 1 := by rfl

@[simp, grind =]
theorem inextensibilityConstraint_apply (q dq : EuclideanSpace ℝ (Fin 2)) :
    inextensibilityConstraint q dq = ‖dq‖ ^ 2 - 1 := by rfl

/-- The inextensibility constraint `Φ(q, q') = ‖q'‖² - 1` vanishes if and only if `‖q'‖ = 1`. -/
theorem inextensibilityConstraint_eq_zero_iff (q dq : EuclideanSpace ℝ (Fin 2)) :
    inextensibilityConstraint q dq = 0 ↔ ‖dq‖ = 1 := by
  rw [inextensibilityConstraint_def, sub_eq_zero]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg dq], fun h ↦ by rw [h, one_pow]⟩

/-- Augmented second-order Lagrangian `L̃(q, q', q'', Λ) = L(q, q', q'') + Λ Φ(q, q')` enforcing
arc-length inextensibility via multiplier `lam = Λ`. -/
noncomputable def augmentedLagrangian (stiffness : ℝ) (q dq ddq : EuclideanSpace ℝ (Fin 2))
    (lam : ℝ) : ℝ :=
  unconstrainedLagrangian stiffness q dq ddq + lam * inextensibilityConstraint q dq

/-- Definitional unfolding of `EulerElastica.augmentedLagrangian`. -/
theorem augmentedLagrangian_def (stiffness : ℝ) (q dq ddq : EuclideanSpace ℝ (Fin 2)) (lam : ℝ) :
    augmentedLagrangian stiffness q dq ddq lam =
      unconstrainedLagrangian stiffness q dq ddq + lam * inextensibilityConstraint q dq := by rfl

@[simp, grind =]
theorem augmentedLagrangian_apply (stiffness : ℝ) (q dq ddq : EuclideanSpace ℝ (Fin 2)) (lam : ℝ) :
    augmentedLagrangian stiffness q dq ddq lam =
      unconstrainedLagrangian stiffness q dq ddq + lam * inextensibilityConstraint q dq := by rfl

/-- Continuous action functional `S[q, Λ] = ∫₀ᴸ L̃(q(s), q'(s), q''(s), Λ(s)) ds`. -/
noncomputable def continuousAction (stiffness L : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2))
    (lam : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L, augmentedLagrangian stiffness (q s) (deriv q s) (deriv (deriv q) s) (lam s)

/-- Definitional unfolding of `EulerElastica.continuousAction`. -/
theorem continuousAction_def (stiffness L : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) (lam : ℝ → ℝ) :
    continuousAction stiffness L q lam =
      ∫ s in (0 : ℝ)..L,
        augmentedLagrangian stiffness (q s) (deriv q s) (deriv (deriv q) s) (lam s) := by rfl

/-- Along an inextensible curve on `[0, L]`, the augmented Lagrangian reduces pointwise to the
unconstrained bending Lagrangian independently of the multiplier `lam`. -/
theorem augmentedLagrangian_eq_unconstrainedLagrangian_of_isInextensibleOn (stiffness : ℝ) {L : ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)} (hinext : IsInextensibleOn q L) (lam : ℝ → ℝ) :
    ∀ s ∈ Set.Icc 0 L,
      augmentedLagrangian stiffness (q s) (deriv q s) (deriv (deriv q) s) (lam s) =
        unconstrainedLagrangian stiffness (q s) (deriv q s) (deriv (deriv q) s) := fun s hs ↦ by
  rw [augmentedLagrangian_def,
    (inextensibilityConstraint_eq_zero_iff (q s) (deriv q s)).mpr (hinext s hs), mul_zero, add_zero]

/-- Along an inextensible curve on `[0, L]` (`0 ≤ L`), the continuous action functional coincides
with the total elastic bending energy `(1 / 2) * stiffness * bendingEnergy L q`, independently of
the Lagrange multiplier `lam`. -/
theorem continuousAction_eq_half_stiffness_mul_bendingEnergy (stiffness : ℝ) {L : ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)} (hL : 0 ≤ L) (hinext : IsInextensibleOn q L)
    (lam : ℝ → ℝ) :
    continuousAction stiffness L q lam = (1 / 2) * stiffness * bendingEnergy L q := by
  rw [continuousAction_def, bendingEnergy_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hL] at hs
  rw [augmentedLagrangian_eq_unconstrainedLagrangian_of_isInextensibleOn stiffness hinext lam s hs,
    unconstrainedLagrangian_def]

end LagrangianAndAction

/-! ### Section 3: Partial Gradients, Euler-Lagrange Equations, and Hamilton's Principle -/

section VariationalPrinciple

/-- Partial gradient of `unconstrainedLagrangian` with respect to `q''` is `stiffness • q''`. -/
theorem hasGradientAt_unconstrainedLagrangian_ddq (stiffness : ℝ)
    (q dq ddq : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun x ↦ unconstrainedLagrangian stiffness q dq x) (stiffness • ddq) ddq := by
  rw [hasGradientAt_iff_hasFDerivAt,
    show (fun x ↦ unconstrainedLagrangian stiffness q dq x) =
      fun x ↦ ((1 / 2) * stiffness) * ‖x‖ ^ 2 from rfl]
  refine
    (((hasStrictFDerivAt_norm_sq ddq).hasFDerivAt).const_mul ((1 / 2) * stiffness)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, Pi.mul_apply, Pi.natCast_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul,
    nsmul_eq_mul]
  ring

/-- Partial `gradient` of `unconstrainedLagrangian` with respect to `q''` is `stiffness • q''`. -/
theorem gradient_unconstrainedLagrangian_ddq (stiffness : ℝ)
    (q dq ddq : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun x ↦ unconstrainedLagrangian stiffness q dq x) ddq = stiffness • ddq :=
  (hasGradientAt_unconstrainedLagrangian_ddq stiffness q dq ddq).gradient

/-- Partial gradient of `unconstrainedLagrangian` with respect to `q'` vanishes identically. -/
theorem hasGradientAt_unconstrainedLagrangian_dq (stiffness : ℝ)
    (q dq ddq : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun x ↦ unconstrainedLagrangian stiffness q x ddq) 0 dq :=
  hasGradientAt_const dq _

/-- Partial `gradient` of `unconstrainedLagrangian` with respect to `q'` equals `0`. -/
theorem gradient_unconstrainedLagrangian_dq (stiffness : ℝ)
    (q dq ddq : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun x ↦ unconstrainedLagrangian stiffness q x ddq) dq = 0 :=
  (hasGradientAt_unconstrainedLagrangian_dq stiffness q dq ddq).gradient

/-- Partial gradient of `unconstrainedLagrangian` with respect to `q` vanishes identically. -/
theorem hasGradientAt_unconstrainedLagrangian_q (stiffness : ℝ)
    (q dq ddq : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun x ↦ unconstrainedLagrangian stiffness x dq ddq) 0 q :=
  hasGradientAt_const q _

/-- Partial `gradient` of `unconstrainedLagrangian` with respect to `q` equals `0`. -/
theorem gradient_unconstrainedLagrangian_q (stiffness : ℝ)
    (q dq ddq : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun x ↦ unconstrainedLagrangian stiffness x dq ddq) q = 0 :=
  (hasGradientAt_unconstrainedLagrangian_q stiffness q dq ddq).gradient

/-- Partial gradient of `inextensibilityConstraint` with respect to `q'` is `2 • q'`. -/
theorem hasGradientAt_inextensibilityConstraint_dq (q dq : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun x ↦ inextensibilityConstraint q x) ((2 : ℝ) • dq) dq := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert ((hasStrictFDerivAt_norm_sq dq).hasFDerivAt).sub (hasFDerivAt_const (1 : ℝ) dq) using 1
  · ext v; simp
  · ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, sub_zero, InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply, real_inner_smul_left, nsmul_eq_mul]
    ring

/-- Partial `gradient` of `inextensibilityConstraint` with respect to `q'` equals `2 • q'`. -/
theorem gradient_inextensibilityConstraint_dq (q dq : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun x ↦ inextensibilityConstraint q x) dq = (2 : ℝ) • dq :=
  (hasGradientAt_inextensibilityConstraint_dq q dq).gradient

/-- Partial gradient of `inextensibilityConstraint` with respect to `q` vanishes identically. -/
theorem hasGradientAt_inextensibilityConstraint_q (q dq : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun x ↦ inextensibilityConstraint x dq) 0 q :=
  hasGradientAt_const q _

/-- Partial `gradient` of `inextensibilityConstraint` with respect to `q` equals `0`. -/
theorem gradient_inextensibilityConstraint_q (q dq : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun x ↦ inextensibilityConstraint x dq) q = 0 :=
  (hasGradientAt_inextensibilityConstraint_q q dq).gradient

/-- Admissible clamped variation `δq` on `[0, L]`: `C²` smooth with vanishing endpoint positions
`δq(0) = δq(L) = 0` and vanishing endpoint tangents `δq'(0) = δq'(L) = 0`. -/
def IsClampedVariation (L : ℝ) (δq : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ContDiff ℝ 2 δq ∧ δq 0 = 0 ∧ δq L = 0 ∧ deriv δq 0 = 0 ∧ deriv δq L = 0

/-- Definitional unfolding of `EulerElastica.IsClampedVariation`. -/
theorem isClampedVariation_def (L : ℝ) (δq : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsClampedVariation L δq =
      (ContDiff ℝ 2 δq ∧ δq 0 = 0 ∧ δq L = 0 ∧ deriv δq 0 = 0 ∧ deriv δq L = 0) := by rfl

@[simp, grind =]
theorem isClampedVariation_iff (L : ℝ) (δq : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsClampedVariation L δq ↔
      ContDiff ℝ 2 δq ∧ δq 0 = 0 ∧ δq L = 0 ∧ deriv δq 0 = 0 ∧ deriv δq L = 0 := by rfl

/-- Constrained fourth-order Euler-Lagrange equilibrium equations for planar Euler's elastica on
`[0, L]`: `EI • q''''(s) = ((2 Λ(s)) • q'(s))'` and `‖q'(s)‖² - 1 = 0` for all `s ∈ [0, L]`. -/
def IsContinuousElasticaEquilibrium (stiffness L : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2))
    (lam : ℝ → ℝ) : Prop :=
  ∀ s ∈ Set.Icc 0 L,
    stiffness • iteratedDeriv 4 q s = deriv (fun t ↦ (2 * lam t) • deriv q t) s ∧
      ‖deriv q s‖ ^ 2 - 1 = 0

/-- Definitional unfolding of `EulerElastica.IsContinuousElasticaEquilibrium`. -/
theorem isContinuousElasticaEquilibrium_def (stiffness L : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2))
    (lam : ℝ → ℝ) :
    IsContinuousElasticaEquilibrium stiffness L q lam =
      ∀ s ∈ Set.Icc 0 L,
        stiffness • iteratedDeriv 4 q s = deriv (fun t ↦ (2 * lam t) • deriv q t) s ∧
          ‖deriv q s‖ ^ 2 - 1 = 0 := by rfl

@[simp, grind =]
theorem isContinuousElasticaEquilibrium_iff (stiffness L : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2))
    (lam : ℝ → ℝ) :
    IsContinuousElasticaEquilibrium stiffness L q lam ↔
      ∀ s ∈ Set.Icc 0 L,
        stiffness • iteratedDeriv 4 q s = deriv (fun t ↦ (2 * lam t) • deriv q t) s ∧
          ‖deriv q s‖ ^ 2 - 1 = 0 := by rfl

/-- Every solution of `IsContinuousElasticaEquilibrium` satisfies `IsInextensibleOn q L`. -/
theorem IsContinuousElasticaEquilibrium.isInextensibleOn {stiffness L : ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)} {lam : ℝ → ℝ}
    (heq : IsContinuousElasticaEquilibrium stiffness L q lam) : IsInextensibleOn q L := fun s hs ↦
  (inextensibilityConstraint_eq_zero_iff (q s) (deriv q s)).mp (heq s hs).2

/-- Equivalence between `IsContinuousElasticaEquilibrium` and the constrained second-order
Euler-Lagrange system written directly in terms of the partial `gradient`s of
`unconstrainedLagrangian` and `inextensibilityConstraint`. -/
theorem isContinuousElasticaEquilibrium_iff_gradient_eulerLagrange (stiffness L : ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin 2)) (lam : ℝ → ℝ) :
    IsContinuousElasticaEquilibrium stiffness L q lam ↔
      ∀ s ∈ Set.Icc 0 L,
        deriv (deriv (fun t ↦
          gradient (fun x ↦ unconstrainedLagrangian stiffness (q t) (deriv q t) x)
            (deriv (deriv q) t))) s -
          deriv (fun t ↦
            gradient (fun x ↦ unconstrainedLagrangian stiffness (q t) x (deriv (deriv q) t))
              (deriv q t)) s +
          gradient (fun x ↦ unconstrainedLagrangian stiffness x (deriv q s) (deriv (deriv q) s))
            (q s) =
          deriv (fun t ↦
            lam t • gradient (fun x ↦ inextensibilityConstraint (q t) x) (deriv q t)) s -
            lam s • gradient (fun x ↦ inextensibilityConstraint x (deriv q s)) (q s) ∧
        inextensibilityConstraint (q s) (deriv q s) = 0 := by
  rw [isContinuousElasticaEquilibrium_iff]
  simp_rw [gradient_unconstrainedLagrangian_ddq, gradient_unconstrainedLagrangian_dq,
    gradient_unconstrainedLagrangian_q, gradient_inextensibilityConstraint_dq,
    gradient_inextensibilityConstraint_q, inextensibilityConstraint_apply]
  refine forall₂_congr fun s _ ↦ ?_
  have hd4 : deriv (deriv (fun t ↦ stiffness • deriv (deriv q) t)) s =
      stiffness • iteratedDeriv 4 q s := by
    have h1 : deriv (fun t ↦ stiffness • deriv (deriv q) t) =
        fun t ↦ stiffness • deriv (deriv (deriv q)) t :=
      funext fun _ ↦ deriv_fun_const_smul_field stiffness (deriv (deriv q))
    rw [h1, deriv_fun_const_smul_field]
    simp [iteratedDeriv_succ, iteratedDeriv_zero]
  have hphi : (fun t ↦ lam t • ((2 : ℝ) • deriv q t)) = fun t ↦ (2 * lam t) • deriv q t :=
    funext fun _ ↦ by rw [smul_smul, mul_comm]
  rw [hd4, hphi, deriv_const, sub_zero, add_zero, smul_zero, sub_zero]

private lemma integral_inner_deriv_eq_sub {a b : ℝ} {u u' v v' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ s ∈ uIcc a b, HasDerivAt u (u' s) s) (hv : ∀ s ∈ uIcc a b, HasDerivAt v (v' s) s)
    (hu' : ContinuousOn u' (uIcc a b)) (hv' : ContinuousOn v' (uIcc a b)) :
    (∫ s in a..b, ⟪u s, v' s⟫_ℝ) =
      ⟪u b, v b⟫_ℝ - ⟪u a, v a⟫_ℝ - ∫ s in a..b, ⟪u' s, v s⟫_ℝ := by
  have huc : ContinuousOn u (uIcc a b) := fun s hs ↦ (hu s hs).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (uIcc a b) := fun s hs ↦ (hv s hs).continuousAt.continuousWithinAt
  have hint1 : IntervalIntegrable (fun s ↦ ⟪u' s, v s⟫_ℝ) volume a b :=
    (hu'.inner hvc).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s ↦ ⟪u s, v' s⟫_ℝ) volume a b :=
    (huc.inner hv').intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ (hu s hs).inner ℝ (hv s hs)) (hint2.add hint1)
  rw [intervalIntegral.integral_add hint2 hint1] at hftc
  linarith

private lemma deriv_add_smul_curve {q δq : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hq : ContDiff ℝ 2 q) (hδq : ContDiff ℝ 2 δq) (ε : ℝ) :
    deriv (fun s ↦ q s + ε • δq s) = fun s ↦ deriv q s + ε • deriv δq s :=
  funext fun s ↦ (((hq.differentiable (by norm_num)) s).hasDerivAt.add
    (((hδq.differentiable (by norm_num)) s).hasDerivAt.const_smul ε)).deriv

private lemma deriv_deriv_add_smul_curve {q δq : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hq : ContDiff ℝ 2 q) (hδq : ContDiff ℝ 2 δq) (ε : ℝ) :
    deriv (deriv (fun s ↦ q s + ε • δq s)) =
      fun s ↦ deriv (deriv q) s + ε • deriv (deriv δq) s := by
  rw [deriv_add_smul_curve hq hδq ε]
  refine funext fun s ↦ ?_
  have hq2 : DifferentiableAt ℝ (deriv q) s := by
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using
      (hq.differentiable_iteratedDeriv 1 (by norm_num)) s
  have hδq2 : DifferentiableAt ℝ (deriv δq) s := by
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using
      (hδq.differentiable_iteratedDeriv 1 (by norm_num)) s
  exact (hq2.hasDerivAt.add (hδq2.hasDerivAt.const_smul ε)).deriv

private lemma norm_add_smul_sq_eq (u w : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    ‖u + ε • w‖ ^ 2 = ‖u‖ ^ 2 + 2 * ε * ⟪u, w⟫_ℝ + ε ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

private lemma hasDerivAt_cubic_zero (c0 c1 c2 c3 : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ c0 + ε * c1 + ε ^ 2 * c2 + ε ^ 3 * c3) c1 0 := by
  have h1 := (hasDerivAt_id (0 : ℝ)).mul_const c1
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const c2
  have h3 := (hasDerivAt_pow 3 (0 : ℝ)).mul_const c3
  convert (((hasDerivAt_const (0 : ℝ) c0).add h1).add h2).add h3 using 1
  · ext ε; rfl
  · simp

private lemma hasDerivAt_fun_const_smul {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (c : ℝ) (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t ↦ c • f t) (c • f') s := by
  convert (hasDerivAt_const s c).smul hf using 1
  simp

private lemma contDiff_one_tension_term {q : ℝ → EuclideanSpace ℝ (Fin 2)} {lam : ℝ → ℝ}
    (hq : ContDiff ℝ 4 q) (hlam : ContDiff ℝ 1 lam) :
    ContDiff ℝ 1 (fun t ↦ (2 * lam t) • deriv q t) := by
  have h4 := (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := 3)).mp (hq.of_le (by norm_num))
  have h3 := (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := 2)).mp h4.1
  have h2 := (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := 1)).mp h3.1
  have hq_d1 : ContDiff ℝ 1 (deriv q) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using h2.2
  exact (contDiff_const.mul hlam).smul hq_d1

/-- **First variation of the continuous elastica action**: for a `C⁴` curve `q`, `C¹` multiplier
`lam`, clamped `C²` variation `δq`, and continuous multiplier variation `δlam` on `[0, L]`,
differentiating `ε ↦ S[q + ε • δq, lam + ε * δlam]` at `ε = 0` yields the weak Euler-Lagrange
residual integral. -/
theorem hasDerivAt_continuousAction (stiffness L : ℝ) {q δq : ℝ → EuclideanSpace ℝ (Fin 2)}
    {lam δlam : ℝ → ℝ} (hq : ContDiff ℝ 4 q) (hlam : ContDiff ℝ 1 lam)
    (hδq : IsClampedVariation L δq) (hδlam : Continuous δlam) :
    HasDerivAt
      (fun ε : ℝ ↦ continuousAction stiffness L (fun s ↦ q s + ε • δq s)
        (fun s ↦ lam s + ε * δlam s))
      (∫ s in (0 : ℝ)..L,
        (⟪stiffness • iteratedDeriv 4 q s - deriv (fun t ↦ (2 * lam t) • deriv q t) s, δq s⟫_ℝ +
          δlam s * (‖deriv q s‖ ^ 2 - 1))) 0 := by
  rcases hδq with ⟨hδq_cd, hδq0, hδqL, hdδq0, hdδqL⟩
  have hq2 : ContDiff ℝ 2 q := hq.of_le (by norm_num)
  have hq1_c : Continuous (deriv q) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hq.continuous_iteratedDeriv 1 (by norm_num)
  have hq2_c : Continuous (deriv (deriv q)) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hq.continuous_iteratedDeriv 2 (by norm_num)
  have hq3_c : Continuous (iteratedDeriv 3 q) := hq.continuous_iteratedDeriv 3 (by norm_num)
  have hq4_c : Continuous (iteratedDeriv 4 q) := hq.continuous_iteratedDeriv 4 (by norm_num)
  have hδq0_c : Continuous δq := hδq_cd.continuous
  have hδq1_c : Continuous (deriv δq) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using
      hδq_cd.continuous_iteratedDeriv 1 (by norm_num)
  have hδq2_c : Continuous (deriv (deriv δq)) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using
      hδq_cd.continuous_iteratedDeriv 2 (by norm_num)
  have hlam_c : Continuous lam := hlam.continuous
  let g0 : ℝ → ℝ := fun s ↦
    (1 / 2) * stiffness * ‖deriv (deriv q) s‖ ^ 2 + lam s * (‖deriv q s‖ ^ 2 - 1)
  let g1 : ℝ → ℝ := fun s ↦
    stiffness * ⟪deriv (deriv q) s, deriv (deriv δq) s⟫_ℝ +
      2 * lam s * ⟪deriv q s, deriv δq s⟫_ℝ + δlam s * (‖deriv q s‖ ^ 2 - 1)
  let g2 : ℝ → ℝ := fun s ↦
    (1 / 2) * stiffness * ‖deriv (deriv δq) s‖ ^ 2 +
      lam s * ‖deriv δq s‖ ^ 2 + 2 * δlam s * ⟪deriv q s, deriv δq s⟫_ℝ
  let g3 : ℝ → ℝ := fun s ↦ δlam s * ‖deriv δq s‖ ^ 2
  have hg0 : Continuous g0 := by fun_prop
  have hg1 : Continuous g1 := by fun_prop
  have hg2 : Continuous g2 := by fun_prop
  have hg3 : Continuous g3 := by fun_prop
  have hpoly : ∀ ε : ℝ,
      continuousAction stiffness L (fun s ↦ q s + ε • δq s) (fun s ↦ lam s + ε * δlam s) =
        (∫ s in (0 : ℝ)..L, g0 s) + ε * (∫ s in (0 : ℝ)..L, g1 s) +
          ε ^ 2 * (∫ s in (0 : ℝ)..L, g2 s) + ε ^ 3 * (∫ s in (0 : ℝ)..L, g3 s) := by
    intro ε; rw [continuousAction_def]
    have hcongr : ∀ s,
        augmentedLagrangian stiffness (q s + ε • δq s) (deriv (fun t ↦ q t + ε • δq t) s)
          (deriv (deriv (fun t ↦ q t + ε • δq t)) s) (lam s + ε * δlam s) =
          g0 s + ε * g1 s + ε ^ 2 * g2 s + ε ^ 3 * g3 s := fun s ↦ by
      rw [deriv_deriv_add_smul_curve hq2 hδq_cd ε, deriv_add_smul_curve hq2 hδq_cd ε,
        augmentedLagrangian_def, unconstrainedLagrangian_def, inextensibilityConstraint_def,
        norm_add_smul_sq_eq, norm_add_smul_sq_eq]
      dsimp only [g0, g1, g2, g3]; ring
    simp_rw [hcongr]
    have hi0 : IntervalIntegrable g0 volume 0 L := hg0.intervalIntegrable _ _
    have hi1 : IntervalIntegrable (fun s ↦ ε * g1 s) volume 0 L :=
      (hg1.intervalIntegrable _ _).const_mul ε
    have hi2 : IntervalIntegrable (fun s ↦ ε ^ 2 * g2 s) volume 0 L :=
      (hg2.intervalIntegrable _ _).const_mul (ε ^ 2)
    have hi3 : IntervalIntegrable (fun s ↦ ε ^ 3 * g3 s) volume 0 L :=
      (hg3.intervalIntegrable _ _).const_mul (ε ^ 3)
    rw [intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
      intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [funext hpoly]
  refine (hasDerivAt_cubic_zero _ _ _ _).congr_deriv ?_
  have hibp_bend1 : (∫ s in (0 : ℝ)..L, ⟪stiffness • deriv (deriv q) s, deriv (deriv δq) s⟫_ℝ) =
      -(∫ s in (0 : ℝ)..L, ⟪stiffness • iteratedDeriv 3 q s, deriv δq s⟫_ℝ) := by
    have hu : ∀ s ∈ uIcc 0 L, HasDerivAt (fun t ↦ stiffness • deriv (deriv q) t)
        (stiffness • iteratedDeriv 3 q s) s := fun s _ ↦ by
      have hd : HasDerivAt (deriv (deriv q)) (iteratedDeriv 3 q s) s := by
        simpa [iteratedDeriv_succ, iteratedDeriv_zero] using
          ((hq.differentiable_iteratedDeriv 2 (by norm_num)) s).hasDerivAt
      exact hasDerivAt_fun_const_smul stiffness hd
    have hv : ∀ s ∈ uIcc 0 L, HasDerivAt (deriv δq) (deriv (deriv δq) s) s := fun s _ ↦ by
      simpa [iteratedDeriv_succ, iteratedDeriv_zero] using
        ((hδq_cd.differentiable_iteratedDeriv 1 (by norm_num)) s).hasDerivAt
    rw [integral_inner_deriv_eq_sub hu hv (hq3_c.const_smul stiffness).continuousOn
      hδq2_c.continuousOn, hdδqL, hdδq0, inner_zero_right, inner_zero_right, sub_self, zero_sub]
  have hibp_bend2 : (∫ s in (0 : ℝ)..L, ⟪stiffness • iteratedDeriv 3 q s, deriv δq s⟫_ℝ) =
      -(∫ s in (0 : ℝ)..L, ⟪stiffness • iteratedDeriv 4 q s, δq s⟫_ℝ) := by
    have hu : ∀ s ∈ uIcc 0 L, HasDerivAt (fun t ↦ stiffness • iteratedDeriv 3 q t)
        (stiffness • iteratedDeriv 4 q s) s := fun s _ ↦ by
      have hd : HasDerivAt (iteratedDeriv 3 q) (iteratedDeriv 4 q s) s := by
        simpa [iteratedDeriv_succ] using
          ((hq.differentiable_iteratedDeriv 3 (by norm_num)) s).hasDerivAt
      exact hasDerivAt_fun_const_smul stiffness hd
    have hv : ∀ s ∈ uIcc 0 L, HasDerivAt δq (deriv δq s) s := fun s _ ↦
      ((hδq_cd.differentiable (by norm_num)) s).hasDerivAt
    rw [integral_inner_deriv_eq_sub hu hv (hq4_c.const_smul stiffness).continuousOn
      hδq1_c.continuousOn, hδqL, hδq0, inner_zero_right, inner_zero_right, sub_self, zero_sub]
  have hF_cd := contDiff_one_tension_term hq hlam
  have hF_deriv_c : Continuous (deriv (fun t ↦ (2 * lam t) • deriv q t)) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hF_cd.continuous_iteratedDeriv 1 le_rfl
  have hibp_con : (∫ s in (0 : ℝ)..L, ⟪(2 * lam s) • deriv q s, deriv δq s⟫_ℝ) =
      -(∫ s in (0 : ℝ)..L, ⟪deriv (fun t ↦ (2 * lam t) • deriv q t) s, δq s⟫_ℝ) := by
    have hu : ∀ s ∈ uIcc 0 L, HasDerivAt (fun t ↦ (2 * lam t) • deriv q t)
        (deriv (fun t ↦ (2 * lam t) • deriv q t) s) s := fun s _ ↦
      ((hF_cd.differentiable one_ne_zero) s).hasDerivAt
    have hv : ∀ s ∈ uIcc 0 L, HasDerivAt δq (deriv δq s) s := fun s _ ↦
      ((hδq_cd.differentiable (by norm_num)) s).hasDerivAt
    rw [integral_inner_deriv_eq_sub hu hv hF_deriv_c.continuousOn hδq1_c.continuousOn,
      hδqL, hδq0, inner_zero_right, inner_zero_right, sub_self, zero_sub]
  have hsplit1 : IntervalIntegrable
      (fun s ↦ ⟪stiffness • deriv (deriv q) s, deriv (deriv δq) s⟫_ℝ) volume 0 L :=
    ((hq2_c.const_smul stiffness).inner (𝕜 := ℝ) hδq2_c).intervalIntegrable _ _
  have hsplit2 : IntervalIntegrable
      (fun s ↦ ⟪(2 * lam s) • deriv q s, deriv δq s⟫_ℝ) volume 0 L :=
    (((continuous_const.mul hlam_c).smul hq1_c).inner (𝕜 := ℝ) hδq1_c).intervalIntegrable _ _
  have hsplit3 : IntervalIntegrable (fun s ↦ δlam s * (‖deriv q s‖ ^ 2 - 1)) volume 0 L :=
    (hδlam.mul ((hq1_c.norm.pow 2).sub continuous_const)).intervalIntegrable _ _
  have hrhs1 : IntervalIntegrable
      (fun s ↦ ⟪stiffness • iteratedDeriv 4 q s, δq s⟫_ℝ) volume 0 L :=
    ((hq4_c.const_smul stiffness).inner (𝕜 := ℝ) hδq0_c).intervalIntegrable _ _
  have hrhs2 : IntervalIntegrable
      (fun s ↦ ⟪deriv (fun t ↦ (2 * lam t) • deriv q t) s, δq s⟫_ℝ) volume 0 L :=
    (hF_deriv_c.inner (𝕜 := ℝ) hδq0_c).intervalIntegrable _ _
  have hg1_eq : g1 = fun s ↦
      ⟪stiffness • deriv (deriv q) s, deriv (deriv δq) s⟫_ℝ +
        ⟪(2 * lam s) • deriv q s, deriv δq s⟫_ℝ + δlam s * (‖deriv q s‖ ^ 2 - 1) := by
    ext s; dsimp only [g1]; rw [real_inner_smul_left, real_inner_smul_left]
  have hcomb : (fun s ↦
      ⟪stiffness • iteratedDeriv 4 q s - deriv (fun t ↦ (2 * lam t) • deriv q t) s, δq s⟫_ℝ +
        δlam s * (‖deriv q s‖ ^ 2 - 1)) =
      fun s ↦ (⟪stiffness • iteratedDeriv 4 q s, δq s⟫_ℝ -
        ⟪deriv (fun t ↦ (2 * lam t) • deriv q t) s, δq s⟫_ℝ) +
        δlam s * (‖deriv q s‖ ^ 2 - 1) := funext fun s ↦ by rw [inner_sub_left]
  rw [hg1_eq, intervalIntegral.integral_add (hsplit1.add hsplit2) hsplit3,
    intervalIntegral.integral_add hsplit1 hsplit2, hibp_bend1, hibp_bend2, neg_neg, hibp_con,
    hcomb, intervalIntegral.integral_add (hrhs1.sub hrhs2) hsplit3,
    intervalIntegral.integral_sub hrhs1 hrhs2]
  ring

private lemma integral_pos_of_pos_at_Ioo {L : ℝ} {f : ℝ → ℝ} {s₀ : ℝ}
    (hf_cont : Continuous f) (hf_nonneg : ∀ s ∈ Set.Icc 0 L, 0 ≤ f s)
    (hs₀ : s₀ ∈ Set.Ioo 0 L) (hpos : 0 < f s₀) :
    0 < ∫ s in (0 : ℝ)..L, f s := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f s₀ / 2)
    (half_pos hpos)
  let r := min (δ / 2) (min (s₀ / 2) ((L - s₀) / 2))
  have hr : 0 < r :=
    lt_min (half_pos hδ) (lt_min (half_pos hs₀.1) (half_pos (sub_pos.mpr hs₀.2)))
  have hr_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hr_left : 0 ≤ s₀ - r := by
    linarith [hs₀.1, le_trans (min_le_right (δ / 2) _) (min_le_left (s₀ / 2) ((L - s₀) / 2))]
  have hr_right : s₀ + r ≤ L := by
    linarith [hs₀.2, le_trans (min_le_right (δ / 2) _) (min_le_right (s₀ / 2) ((L - s₀) / 2))]
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦
    hf_cont.intervalIntegrable _ _
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (s₀ - r)) (hint (s₀ - r) (s₀ + r))).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (s₀ + r)) (hint (s₀ + r) L)).symm
  have hnonneg1 : 0 ≤ ∫ s in (0 : ℝ)..(s₀ - r), f s :=
    intervalIntegral.integral_nonneg hr_left fun s hs ↦ hf_nonneg s ⟨hs.1, by linarith [hs.2]⟩
  have hnonneg3 : 0 ≤ ∫ s in (s₀ + r)..L, f s :=
    intervalIntegral.integral_nonneg hr_right fun s hs ↦ hf_nonneg s ⟨by linarith [hs.1], hs.2⟩
  have hmid : r * f s₀ ≤ ∫ s in (s₀ - r)..(s₀ + r), f s := by
    have hle : ∀ s ∈ Set.Icc (s₀ - r) (s₀ + r), f s₀ / 2 ≤ f s := fun s hs ↦ by
      have hdist : dist s s₀ < δ := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hball hdist)).1]
    have hmono := intervalIntegral.integral_mono_on (by linarith : s₀ - r ≤ s₀ + r)
      intervalIntegrable_const (hint (s₀ - r) (s₀ + r)) hle
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith
  linarith [mul_pos hr hpos]

/-- **Hamilton's principle of stationary action**: for `0 < L`, `q ∈ C⁴`, and `lam ∈ C¹`, the
continuous action `S[q + ε • δq, lam + ε * δlam]` is stationary at `ε = 0` for all clamped `C²`
variations `δq` and continuous multiplier variations `δlam` if and only if `(q, lam)` satisfies the
constrained fourth-order Euler-Lagrange equations `IsContinuousElasticaEquilibrium` on `[0, L]`. -/
theorem stationary_continuousAction_iff_isContinuousElasticaEquilibrium (stiffness : ℝ) {L : ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)} {lam : ℝ → ℝ} (hL : 0 < L) (hq : ContDiff ℝ 4 q)
    (hlam : ContDiff ℝ 1 lam) :
    (∀ δq δlam, IsClampedVariation L δq → Continuous δlam →
      deriv (fun ε : ℝ ↦ continuousAction stiffness L (fun s ↦ q s + ε • δq s)
        (fun s ↦ lam s + ε * δlam s)) 0 = 0) ↔
      IsContinuousElasticaEquilibrium stiffness L q lam := by
  constructor
  · intro hstat
    let R : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ stiffness • iteratedDeriv 4 q s - deriv (fun t ↦ (2 * lam t) • deriv q t) s
    have hF_cd := contDiff_one_tension_term hq hlam
    have hR_cont : Continuous R :=
      ((hq.continuous_iteratedDeriv 4 le_rfl).const_smul stiffness).sub
        (by simpa [iteratedDeriv_succ, iteratedDeriv_zero] using
          hF_cd.continuous_iteratedDeriv 1 le_rfl)
    have hR_Icc : ∀ s ∈ Set.Icc 0 L, R s = 0 := by
      refine eq_zero_on_Icc_of_Ioo hL hR_cont fun s₀ hs₀ ↦ ?_
      by_contra hne
      let v : EuclideanSpace ℝ (Fin 2) := R s₀
      have hv_pos : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hne
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
        (hR_cont.inner (𝕜 := ℝ) (continuous_const (y := v))).continuousAt
        (⟪v, v⟫_ℝ / 2) (half_pos hv_pos)
      let r := min (δ / 2) (min (s₀ / 2) ((L - s₀) / 2))
      have hr : 0 < r :=
        lt_min (half_pos hδ) (lt_min (half_pos hs₀.1) (half_pos (sub_pos.mpr hs₀.2)))
      have hr_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      have hr_0 : r < dist (0 : ℝ) s₀ := by
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hs₀.1]
        linarith [hs₀.1, le_trans (min_le_right (δ / 2) _) (min_le_left (s₀ / 2) ((L - s₀) / 2))]
      have hr_L : r < dist L s₀ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs₀.2)]
        linarith [hs₀.2, le_trans (min_le_right (δ / 2) _) (min_le_right (s₀ / 2) ((L - s₀) / 2))]
      let ψ : ContDiffBump s₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
      let δq : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (ψ s : ℝ) • v
      have hopen : IsOpen {x : ℝ | r < dist x s₀} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have h0_ev : δq =ᶠ[𝓝 0] fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by
        filter_upwards [hopen.mem_nhds hr_0] with x hx
        change (ψ x : ℝ) • v = 0; rw [ψ.zero_of_le_dist hx.le, zero_smul]
      have hL_ev : δq =ᶠ[𝓝 L] fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by
        filter_upwards [hopen.mem_nhds hr_L] with x hx
        change (ψ x : ℝ) • v = 0; rw [ψ.zero_of_le_dist hx.le, zero_smul]
      have hclamped : IsClampedVariation L δq :=
        ⟨(ψ.contDiff (n := 2)).smul contDiff_const, h0_ev.self_of_nhds, hL_ev.self_of_nhds,
         by rw [h0_ev.deriv_eq, deriv_const], by rw [hL_ev.deriv_eq, deriv_const]⟩
      have hzero := hstat δq (fun _ ↦ 0) hclamped continuous_const
      rw [(hasDerivAt_continuousAction stiffness L hq hlam hclamped continuous_const).deriv]
        at hzero
      simp only [zero_mul, add_zero] at hzero
      have hpos : 0 < ∫ s in (0 : ℝ)..L, ⟪R s, δq s⟫_ℝ := by
        refine integral_pos_of_pos_at_Ioo
          (hR_cont.inner (𝕜 := ℝ) (ψ.continuous.smul (continuous_const (y := v))))
          (fun s _ ↦ ?_) hs₀ ?_
        · dsimp only [δq]; rw [real_inner_smul_right]
          by_cases hdist : r ≤ dist s s₀
          · rw [ψ.zero_of_le_dist hdist, zero_mul]
          · push Not at hdist
            have habs := abs_lt.mp (by simpa [Real.dist_eq] using hball (lt_trans hdist hr_δ))
            have hv_eq : ⟪R s₀, v⟫_ℝ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
            exact mul_nonneg ψ.nonneg (by linarith)
        · dsimp only [δq]
          rw [ψ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le), one_smul]
          exact hv_pos
      linarith
    have hq1_c : Continuous (deriv q) := by
      simpa [iteratedDeriv_succ, iteratedDeriv_zero] using
        hq.continuous_iteratedDeriv 1 (by norm_num)
    let Φs : ℝ → ℝ := fun s ↦ ‖deriv q s‖ ^ 2 - 1
    have hΦ_cont : Continuous Φs := (hq1_c.norm.pow 2).sub continuous_const
    have hΦ_Icc : ∀ s ∈ Set.Icc 0 L, Φs s = 0 := by
      refine eq_zero_on_Icc_of_Ioo hL hΦ_cont fun s₀ hs₀ ↦ ?_
      by_contra hne
      have hclamped0 : IsClampedVariation L (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) :=
        ⟨contDiff_const, rfl, rfl, deriv_const 0 0, deriv_const L 0⟩
      have hzero := hstat (fun _ ↦ 0) Φs hclamped0 hΦ_cont
      rw [(hasDerivAt_continuousAction stiffness L hq hlam hclamped0 hΦ_cont).deriv] at hzero
      simp only [inner_zero_right, zero_add] at hzero
      change (∫ s in (0 : ℝ)..L, Φs s * Φs s) = 0 at hzero
      have hpos : 0 < ∫ s in (0 : ℝ)..L, Φs s * Φs s :=
        integral_pos_of_pos_at_Ioo (hΦ_cont.mul hΦ_cont)
          (fun _ _ ↦ mul_self_nonneg _) hs₀ (mul_self_pos.mpr hne)
      linarith
    exact fun s hs ↦ ⟨sub_eq_zero.mp (hR_Icc s hs), hΦ_Icc s hs⟩
  · intro heq δq δlam hδq hδlam
    rw [(hasDerivAt_continuousAction stiffness L hq hlam hδq hδlam).deriv]
    have hcongr : ∀ s ∈ uIcc 0 L,
        ⟪stiffness • iteratedDeriv 4 q s - deriv (fun t ↦ (2 * lam t) • deriv q t) s, δq s⟫_ℝ +
          δlam s * (‖deriv q s‖ ^ 2 - 1) = 0 := fun s hs ↦ by
      rw [Set.uIcc_of_le hL.le] at hs
      rcases heq s hs with ⟨h1, h2⟩
      rw [sub_eq_zero.mpr h1, h2, inner_zero_left, mul_zero, add_zero]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

end VariationalPrinciple

/-! ### Section 4: Boundary Conditions and Spatial Grid Nodes -/

section BoundaryAndGrid

/-- Clamped endpoint boundary condition `(q₀, q'₀, q_N, q'_N)` prescribing positions and tangent
vectors at `s = 0` and `s = L` in `EuclideanSpace ℝ (Fin 2)`. -/
@[ext]
structure BoundaryCondition where
  /-- Prescribed initial position `q(0) = q₀` in `EuclideanSpace ℝ (Fin 2)`. -/
  q0 : EuclideanSpace ℝ (Fin 2)
  /-- Prescribed initial tangent `q'(0) = q'₀` in `EuclideanSpace ℝ (Fin 2)`. -/
  dq0 : EuclideanSpace ℝ (Fin 2)
  /-- Prescribed terminal position `q(L) = q_N` in `EuclideanSpace ℝ (Fin 2)`. -/
  qN : EuclideanSpace ℝ (Fin 2)
  /-- Prescribed terminal tangent `q'(L) = q'_N` in `EuclideanSpace ℝ (Fin 2)`. -/
  dqN : EuclideanSpace ℝ (Fin 2)

namespace BoundaryCondition

/-- Zero boundary condition `(0, 0, 0, 0)`. -/
@[simps] instance instZero : Zero BoundaryCondition := ⟨⟨0, 0, 0, 0⟩⟩

/-- Componentwise addition of boundary conditions. -/
@[simps] instance instAdd : Add BoundaryCondition :=
  ⟨fun a b ↦ ⟨a.q0 + b.q0, a.dq0 + b.dq0, a.qN + b.qN, a.dqN + b.dqN⟩⟩

/-- Componentwise negation of boundary conditions. -/
@[simps] instance instNeg : Neg BoundaryCondition :=
  ⟨fun a ↦ ⟨-a.q0, -a.dq0, -a.qN, -a.dqN⟩⟩

/-- Componentwise subtraction of boundary conditions. -/
@[simps] instance instSub : Sub BoundaryCondition :=
  ⟨fun a b ↦ ⟨a.q0 - b.q0, a.dq0 - b.dq0, a.qN - b.qN, a.dqN - b.dqN⟩⟩

/-- Componentwise real scalar multiplication on `BoundaryCondition`. -/
@[simps] instance instSMul : SMul ℝ BoundaryCondition :=
  ⟨fun r a ↦ ⟨r • a.q0, r • a.dq0, r • a.qN, r • a.dqN⟩⟩

/-- Componentwise `AddCommGroup` structure on `BoundaryCondition`. -/
instance instAddCommGroup : AddCommGroup BoundaryCondition where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  add_comm _ _ := by ext <;> simp [add_comm]

/-- Real vector space `Module ℝ` structure on `BoundaryCondition`. -/
instance instModule : Module ℝ BoundaryCondition where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

/-- Linear equivalence `BoundaryCondition ≃ₗ[ℝ] (Fin 8 → ℝ)` flattening `(q₀, q'₀, q_N, q'_N)` into
its `8` real coordinates `![q₀ 0, q₀ 1, q'₀ 0, q'₀ 1, q_N 0, q_N 1, q'_N 0, q'_N 1]`. -/
noncomputable def equivFin8 : BoundaryCondition ≃ₗ[ℝ] (Fin 8 → ℝ) where
  toFun bc := ![bc.q0 0, bc.q0 1, bc.dq0 0, bc.dq0 1, bc.qN 0, bc.qN 1, bc.dqN 0, bc.dqN 1]
  invFun x :=
    ⟨WithLp.toLp 2 ![x 0, x 1], WithLp.toLp 2 ![x 2, x 3],
     WithLp.toLp 2 ![x 4, x 5], WithLp.toLp 2 ![x 6, x 7]⟩
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  left_inv _ := by ext i <;> fin_cases i <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp

@[simp, grind =]
theorem equivFin8_apply (bc : BoundaryCondition) :
    equivFin8 bc =
      ![bc.q0 0, bc.q0 1, bc.dq0 0, bc.dq0 1, bc.qN 0, bc.qN 1, bc.dqN 0, bc.dqN 1] := by rfl

@[simp, grind =]
theorem equivFin8_symm_apply (x : Fin 8 → ℝ) :
    equivFin8.symm x =
      ⟨WithLp.toLp 2 ![x 0, x 1], WithLp.toLp 2 ![x 2, x 3],
       WithLp.toLp 2 ![x 4, x 5], WithLp.toLp 2 ![x 6, x 7]⟩ := by rfl

/-- Predicate stating that a planar curve `q` satisfies the clamped boundary condition `bc` at
`s = 0` and `s = L`. -/
def IsSatisfiedBy (bc : BoundaryCondition) (L : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  q 0 = bc.q0 ∧ deriv q 0 = bc.dq0 ∧ q L = bc.qN ∧ deriv q L = bc.dqN

/-- Definitional unfolding of `EulerElastica.BoundaryCondition.IsSatisfiedBy`. -/
theorem isSatisfiedBy_def (bc : BoundaryCondition) (L : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) :
    bc.IsSatisfiedBy L q =
      (q 0 = bc.q0 ∧ deriv q 0 = bc.dq0 ∧ q L = bc.qN ∧ deriv q L = bc.dqN) := by rfl

@[simp, grind =]
theorem isSatisfiedBy_iff (bc : BoundaryCondition) (L : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) :
    bc.IsSatisfiedBy L q ↔
      q 0 = bc.q0 ∧ deriv q 0 = bc.dq0 ∧ q L = bc.qN ∧ deriv q L = bc.dqN := by rfl

/-- Predicate stating that both prescribed boundary tangents `dq0` and `dqN` have unit Euclidean
norm `1`. -/
def HasUnitTangents (bc : BoundaryCondition) : Prop :=
  ‖bc.dq0‖ = 1 ∧ ‖bc.dqN‖ = 1

/-- Definitional unfolding of `EulerElastica.BoundaryCondition.HasUnitTangents`. -/
theorem hasUnitTangents_def (bc : BoundaryCondition) :
    bc.HasUnitTangents = (‖bc.dq0‖ = 1 ∧ ‖bc.dqN‖ = 1) := by rfl

@[simp, grind =]
theorem hasUnitTangents_iff (bc : BoundaryCondition) :
    bc.HasUnitTangents ↔ ‖bc.dq0‖ = 1 ∧ ‖bc.dqN‖ = 1 := by rfl

/-- Any boundary condition satisfied by an inextensible curve on `[0, L]` (`0 ≤ L`) necessarily has
unit boundary tangents. -/
theorem hasUnitTangents_of_isSatisfiedBy {bc : BoundaryCondition} {L : ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)} (hL : 0 ≤ L) (hbc : bc.IsSatisfiedBy L q)
    (hinext : IsInextensibleOn q L) : bc.HasUnitTangents :=
  ⟨hbc.2.1 ▸ hinext 0 ⟨le_rfl, hL⟩, hbc.2.2.2 ▸ hinext L ⟨hL, le_rfl⟩⟩

end BoundaryCondition

/-- Specular symmetric (`both-ends`) boundary condition with `q₀ = (0, 0)`, `q_N = (d, 0)`,
`q'₀ = unitDir θ0`, and `q'_N = unitDir (π - θ0)`. -/
noncomputable def bothEndsBC (d θ0 : ℝ) : BoundaryCondition where
  q0 := 0
  dq0 := unitDir θ0
  qN := d • EuclideanSpace.single 0 1
  dqN := unitDir (Real.pi - θ0)

/-- Definitional unfolding of `EulerElastica.bothEndsBC`. -/
theorem bothEndsBC_def (d θ0 : ℝ) :
    bothEndsBC d θ0 =
      ⟨0, unitDir θ0, d • EuclideanSpace.single 0 1, unitDir (Real.pi - θ0)⟩ := by rfl

@[simp, grind =] theorem bothEndsBC_q0 (d θ0 : ℝ) : (bothEndsBC d θ0).q0 = 0 := by rfl
@[simp, grind =] theorem bothEndsBC_dq0 (d θ0 : ℝ) : (bothEndsBC d θ0).dq0 = unitDir θ0 := by rfl
@[simp, grind =] theorem bothEndsBC_qN (d θ0 : ℝ) :
    (bothEndsBC d θ0).qN = d • EuclideanSpace.single 0 1 := by rfl
@[simp, grind =] theorem bothEndsBC_dqN (d θ0 : ℝ) :
    (bothEndsBC d θ0).dqN = unitDir (Real.pi - θ0) := by rfl

/-- Every `bothEndsBC` boundary condition has unit boundary tangents. -/
theorem hasUnitTangents_bothEndsBC (d θ0 : ℝ) : (bothEndsBC d θ0).HasUnitTangents :=
  ⟨norm_unitDir θ0, norm_unitDir (Real.pi - θ0)⟩

/-- Asymmetric (`right-end`) boundary condition with `q₀ = (0, 0)`, `q_N = (d, 0)`, fixed horizontal
left tangent `q'₀ = unitDir 0`, and prescribed right tangent `q'_N = unitDir θN`. -/
noncomputable def rightEndBC (d θN : ℝ) : BoundaryCondition where
  q0 := 0
  dq0 := unitDir 0
  qN := d • EuclideanSpace.single 0 1
  dqN := unitDir θN

/-- Definitional unfolding of `EulerElastica.rightEndBC`. -/
theorem rightEndBC_def (d θN : ℝ) :
    rightEndBC d θN = ⟨0, unitDir 0, d • EuclideanSpace.single 0 1, unitDir θN⟩ := by rfl

@[simp, grind =] theorem rightEndBC_q0 (d θN : ℝ) : (rightEndBC d θN).q0 = 0 := by rfl
@[simp, grind =] theorem rightEndBC_dq0 (d θN : ℝ) : (rightEndBC d θN).dq0 = unitDir 0 := by rfl
@[simp, grind =] theorem rightEndBC_qN (d θN : ℝ) :
    (rightEndBC d θN).qN = d • EuclideanSpace.single 0 1 := by rfl
@[simp, grind =] theorem rightEndBC_dqN (d θN : ℝ) : (rightEndBC d θN).dqN = unitDir θN := by rfl

/-- Every `rightEndBC` boundary condition has unit boundary tangents. -/
theorem hasUnitTangents_rightEndBC (d θN : ℝ) : (rightEndBC d θN).HasUnitTangents :=
  ⟨norm_unitDir 0, norm_unitDir θN⟩

/-- Uniform spatial step size `h = L / N` partitioning `[0, L]` into `N` subintervals. -/
noncomputable def stepSize (L : ℝ) (N : ℕ) : ℝ := L / N

/-- Definitional unfolding of `EulerElastica.stepSize`. -/
theorem stepSize_def (L : ℝ) (N : ℕ) : stepSize L N = L / N := by rfl

@[simp, grind =] theorem stepSize_apply (L : ℝ) (N : ℕ) : stepSize L N = L / N := by rfl

/-- Strict positivity of `stepSize L N` when `0 < L` and `0 < N`. -/
theorem stepSize_pos {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N) : 0 < stepSize L N :=
  div_pos hL (Nat.cast_pos.mpr hN)

/-- Equidistant arc-length discretisation node `s_k = k * h = k * (L / N) ∈ [0, L]`. -/
noncomputable def gridNode (L : ℝ) (N k : ℕ) : ℝ := (k : ℝ) * stepSize L N

/-- Definitional unfolding of `EulerElastica.gridNode`. -/
theorem gridNode_def (L : ℝ) (N k : ℕ) : gridNode L N k = (k : ℝ) * stepSize L N := by rfl

@[simp, grind =]
theorem gridNode_apply (L : ℝ) (N k : ℕ) : gridNode L N k = (k : ℝ) * stepSize L N := by rfl

/-- Initial grid node `s_0 = 0`. -/
theorem gridNode_zero (L : ℝ) (N : ℕ) : gridNode L N 0 = 0 := by simp

/-- Terminal grid node `s_N = L` for `N ≠ 0`. -/
theorem gridNode_self (L : ℝ) {N : ℕ} (hN : N ≠ 0) : gridNode L N N = L := by
  rw [gridNode_def, stepSize_def, mul_div_cancel₀ L (Nat.cast_ne_zero.mpr hN)]

/-- Constant spacing `s_{k+1} - s_k = h` between consecutive grid nodes. -/
theorem gridNode_succ_sub (L : ℝ) (N k : ℕ) :
    gridNode L N (k + 1) - gridNode L N k = stepSize L N := by
  rw [gridNode_def, gridNode_def, Nat.cast_add, Nat.cast_one]; ring

/-- Strict monotonicity `0 = s_0 < s_1 < … < s_N = L` of `gridNode L N` for `0 < L` and `0 < N`. -/
theorem strictMono_gridNode {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N) :
    StrictMono (gridNode L N) := fun _ _ hjk ↦ by
  rw [gridNode_def, gridNode_def]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hjk) (stepSize_pos hL hN)

/-- Every grid node `gridNode L N k` with `0 ≤ L` and `k ≤ N` lies in `[0, L]`. -/
theorem gridNode_mem_Icc {L : ℝ} {N k : ℕ} (hL : 0 ≤ L) (hk : k ≤ N) :
    gridNode L N k ∈ Set.Icc 0 L := by
  by_cases hN : N = 0
  · subst hN; obtain rfl := Nat.eq_zero_of_le_zero hk; simp [hL]
  · have hstep : 0 ≤ stepSize L N := div_nonneg hL (Nat.cast_nonneg N)
    refine ⟨mul_nonneg (Nat.cast_nonneg k) hstep, ?_⟩
    calc
      gridNode L N k = (k : ℝ) * stepSize L N := by rfl
      _ ≤ (N : ℝ) * stepSize L N := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hstep
      _ = L := gridNode_self L hN

/-- Dimensionless normalized node ratio `k * stepSize L N / L` associated with step count `N` and
node index `k` on `[0, L]`. -/
noncomputable def paperNormalizedNode (L : ℝ) (N k : ℕ) : ℝ :=
  (k : ℝ) * stepSize L N / L

/-- Definitional unfolding of `EulerElastica.paperNormalizedNode`. -/
theorem paperNormalizedNode_def (L : ℝ) (N k : ℕ) :
    paperNormalizedNode L N k = (k : ℝ) * stepSize L N / L := by rfl

@[simp, grind =]
theorem paperNormalizedNode_apply (L : ℝ) (N k : ℕ) :
    paperNormalizedNode L N k = (k : ℝ) * stepSize L N / L := by rfl

/-- For any nonzero beam length `L ≠ 0`, `paperNormalizedNode L N k = k * h / L` cancels `L` and
reduces to the dimensionless ratio `k / N`. -/
theorem paperNormalizedNode_eq_div_nat {L : ℝ} (hL : L ≠ 0) (N k : ℕ) :
    paperNormalizedNode L N k = (k : ℝ) / N := by
  rw [paperNormalizedNode_def, stepSize_def]; field_simp [hL]

/-- Whenever `L ≠ 0`, `L ≠ 1`, `N ≠ 0`, and `k ≠ 0`, `paperNormalizedNode L N k` differs from the
arc-length node `gridNode L N k`. -/
theorem paperNormalizedNode_ne_gridNode {L : ℝ} {N k : ℕ} (hL0 : L ≠ 0) (hL1 : L ≠ 1)
    (hN : N ≠ 0) (hk : k ≠ 0) : paperNormalizedNode L N k ≠ gridNode L N k := by
  rw [paperNormalizedNode_eq_div_nat hL0, gridNode_def, stepSize_def]
  intro heq
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  field_simp [hN', hk'] at heq
  exact hL1 heq.symm

/-- Under the paper's standing dataset parameters `L = 33 / 10` (`3.3`) and `N = 50`, every
interior node `1 ≤ k ≤ 49` satisfies `paperNormalizedNode (33 / 10) 50 k ∈ (0, 1)`,
`gridNode (33 / 10) 50 k ∈ (0, 33 / 10)`, and
`paperNormalizedNode (33 / 10) 50 k ≠ gridNode (33 / 10) 50 k`. -/
theorem paperNormalizedNode_ne_gridNode_paper_params :
    ∀ k, 1 ≤ k → k ≤ 49 →
      paperNormalizedNode (33 / 10) 50 k ∈ Set.Ioo 0 1 ∧
        gridNode (33 / 10) 50 k ∈ Set.Ioo 0 (33 / 10) ∧
        paperNormalizedNode (33 / 10) 50 k ≠ gridNode (33 / 10) 50 k := by
  intro k hk1 hk49
  have hk_lo : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hk_hi : (k : ℝ) ≤ 49 := by exact_mod_cast hk49
  rw [paperNormalizedNode_eq_div_nat (by norm_num), gridNode_def, stepSize_def]
  exact ⟨⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩, fun heq ↦ by linarith⟩

end BoundaryAndGrid

/-! ### Section 5: Exact Straight-Line and Curved Circular Equilibria and Multiplicity -/

section ExactSolutionsAndBifurcation

/-- Straight-line elastica configuration `s ↦ q₀ + s • unitDir θ₀` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def lineElastica (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  q0 + s • unitDir θ0

/-- Definitional unfolding of `EulerElastica.lineElastica`. -/
theorem lineElastica_def (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 s : ℝ) :
    lineElastica q0 θ0 s = q0 + s • unitDir θ0 := by rfl

@[simp, grind =]
theorem lineElastica_apply (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 s : ℝ) :
    lineElastica q0 θ0 s = q0 + s • unitDir θ0 := by rfl

/-- Smoothness (`C^n` for all `n : WithTop ℕ∞`, including `C^∞` and `⊤`) of `lineElastica`. -/
theorem contDiff_lineElastica {n : WithTop ℕ∞} (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 : ℝ) :
    ContDiff ℝ n (lineElastica q0 θ0) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

/-- Derivative of `lineElastica q0 θ0` at `s` is the constant unit tangent `unitDir θ0`. -/
theorem hasDerivAt_lineElastica (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 s : ℝ) :
    HasDerivAt (lineElastica q0 θ0) (unitDir θ0) s := by
  rw [show lineElastica q0 θ0 = fun t ↦ q0 + t • unitDir θ0 from funext (lineElastica_def q0 θ0)]
  convert (hasDerivAt_const s q0).add ((hasDerivAt_id s).smul_const (unitDir θ0)) using 1
  · ext t; rfl
  · simp

@[simp]
theorem deriv_lineElastica (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 : ℝ) :
    deriv (lineElastica q0 θ0) = fun _ ↦ unitDir θ0 :=
  funext fun s ↦ (hasDerivAt_lineElastica q0 θ0 s).deriv

/-- Every `lineElastica` configuration is arc-length inextensible on `[0, L]`. -/
theorem isInextensibleOn_lineElastica (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 L : ℝ) :
    IsInextensibleOn (lineElastica q0 θ0) L := fun _ _ ↦ by simp

@[simp]
theorem planarCurvature_lineElastica (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 s : ℝ) :
    EuclideanGeometry.planarCurvature (lineElastica q0 θ0) s = 0 :=
  EuclideanGeometry.planarCurvature_line q0 (unitDir θ0) s

@[simp]
theorem bendingEnergy_lineElastica (L : ℝ) (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 : ℝ) :
    bendingEnergy L (lineElastica q0 θ0) = 0 := by
  have hd2 : deriv (deriv (lineElastica q0 θ0)) = fun _ ↦ 0 :=
    funext fun s ↦ by rw [deriv_lineElastica, deriv_const]
  rw [bendingEnergy_def, hd2]; simp

/-- Every straight-line configuration `lineElastica q0 θ0` with any constant tension multiplier
`fun _ ↦ c` is an exact solution of `IsContinuousElasticaEquilibrium`. -/
theorem isContinuousElasticaEquilibrium_lineElastica (stiffness L c : ℝ)
    (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 : ℝ) :
    IsContinuousElasticaEquilibrium stiffness L (lineElastica q0 θ0) (fun _ ↦ c) := by
  intro s _
  have hd4 : iteratedDeriv 4 (lineElastica q0 θ0) s = 0 := by
    rw [iteratedDeriv_succ', deriv_lineElastica]; simp [iteratedDeriv_const]
  rw [hd4, deriv_lineElastica, deriv_const, smul_zero, norm_unitDir, one_pow, sub_self]
  exact ⟨rfl, rfl⟩

/-- Constant-curvature circular elastica configuration
`q(s) = q₀ + ω⁻¹ • (rot90 (unitDir θ₀) - rot90 (unitDir (θ₀ + ω s)))` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circularElastica (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 ω s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  q0 + ω⁻¹ • (EuclideanGeometry.rot90 (unitDir θ0) -
    EuclideanGeometry.rot90 (unitDir (θ0 + ω * s)))

/-- Definitional unfolding of `EulerElastica.circularElastica`. -/
theorem circularElastica_def (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 ω s : ℝ) :
    circularElastica q0 θ0 ω s =
      q0 + ω⁻¹ • (EuclideanGeometry.rot90 (unitDir θ0) -
        EuclideanGeometry.rot90 (unitDir (θ0 + ω * s))) := by rfl

@[simp, grind =]
theorem circularElastica_apply (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 ω s : ℝ) :
    circularElastica q0 θ0 ω s =
      q0 + ω⁻¹ • (EuclideanGeometry.rot90 (unitDir θ0) -
        EuclideanGeometry.rot90 (unitDir (θ0 + ω * s))) := by rfl

/-- Constant Lagrange multiplier `Λ(s) = -(1 / 2) EI ω²` balancing constant curvature `|ω|` in the
constrained fourth-order elastica equation. -/
noncomputable def circularMultiplier (stiffness ω : ℝ) : ℝ → ℝ :=
  fun _ ↦ -(1 / 2) * stiffness * ω ^ 2

/-- Definitional unfolding of `EulerElastica.circularMultiplier`. -/
theorem circularMultiplier_def (stiffness ω : ℝ) :
    circularMultiplier stiffness ω = fun _ ↦ -(1 / 2) * stiffness * ω ^ 2 := by rfl

@[simp, grind =]
theorem circularMultiplier_apply (stiffness ω s : ℝ) :
    circularMultiplier stiffness ω s = -(1 / 2) * stiffness * ω ^ 2 := by rfl

/-- At `s = 0`, `circularElastica q0 θ0 ω` starts at the prescribed initial position `q0`. -/
theorem circularElastica_zero (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 ω : ℝ) :
    circularElastica q0 θ0 ω 0 = q0 := by simp

/-- Smoothness (`C^n` for all `n : WithTop ℕ∞`, including `C^∞` and `⊤`) of `circularElastica`. -/
theorem contDiff_circularElastica {n : WithTop ℕ∞} (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 ω : ℝ) :
    ContDiff ℝ n (circularElastica q0 θ0 ω) := by
  have hrot : ContDiff ℝ n (fun s ↦ EuclideanGeometry.rot90 (unitDir (θ0 + ω * s))) := by
    simp_rw [← EuclideanGeometry.rot90CLM_apply]
    exact EuclideanGeometry.rot90CLM.contDiff.comp
      (contDiff_unitDir.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
  rw [show circularElastica q0 θ0 ω = fun s ↦
      q0 + ω⁻¹ • (EuclideanGeometry.rot90 (unitDir θ0) -
        EuclideanGeometry.rot90 (unitDir (θ0 + ω * s))) from
      funext (circularElastica_def q0 θ0 ω)]
  fun_prop

private lemma hasDerivAt_affine_angle (θ0 ω s : ℝ) : HasDerivAt (fun t ↦ θ0 + ω * t) ω s := by
  convert (hasDerivAt_const s θ0).add ((hasDerivAt_id s).const_mul ω) using 1
  · ext t; rfl
  · simp

/-- For `ω ≠ 0`, the spatial derivative of `circularElastica q0 θ0 ω` at `s` is
`unitDir (θ0 + ω * s)`. -/
theorem hasDerivAt_circularElastica (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (s : ℝ) :
    HasDerivAt (circularElastica q0 θ0 ω) (unitDir (θ0 + ω * s)) s := by
  have hrot : HasDerivAt (fun t ↦ EuclideanGeometry.rot90 (unitDir (θ0 + ω * t)))
      (ω • (-unitDir (θ0 + ω * s))) s :=
    HasDerivAt.scomp (g₁ := fun φ ↦ EuclideanGeometry.rot90 (unitDir φ)) s
      (hasDerivAt_rot90_unitDir (θ0 + ω * s)) (hasDerivAt_affine_angle θ0 ω s)
  have hsub : HasDerivAt
      (fun t ↦ EuclideanGeometry.rot90 (unitDir θ0) -
        EuclideanGeometry.rot90 (unitDir (θ0 + ω * t)))
      (ω • unitDir (θ0 + ω * s)) s := by
    convert (hasDerivAt_const s (EuclideanGeometry.rot90 (unitDir θ0))).sub hrot using 1
    rw [zero_sub, smul_neg, neg_neg]
  rw [show circularElastica q0 θ0 ω = fun t ↦ q0 + ω⁻¹ •
      (EuclideanGeometry.rot90 (unitDir θ0) - EuclideanGeometry.rot90 (unitDir (θ0 + ω * t))) from
      funext (circularElastica_def q0 θ0 ω)]
  convert (hasDerivAt_const s q0).add (hasDerivAt_fun_const_smul ω⁻¹ hsub) using 1
  rw [zero_add, smul_smul, inv_mul_cancel₀ hω, one_smul]

/-- Pointwise first derivative `deriv (circularElastica q0 θ0 ω) s = unitDir (θ0 + ω * s)` for
`ω ≠ 0`. -/
theorem deriv_circularElastica (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (s : ℝ) :
    deriv (circularElastica q0 θ0 ω) s = unitDir (θ0 + ω * s) :=
  (hasDerivAt_circularElastica q0 θ0 hω s).deriv

/-- For `ω ≠ 0`, `circularElastica q0 θ0 ω` is arc-length inextensible on `[0, L]`. -/
theorem isInextensibleOn_circularElastica (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 : ℝ) {ω : ℝ}
    (hω : ω ≠ 0) (L : ℝ) :
    IsInextensibleOn (circularElastica q0 θ0 ω) L := fun s _ ↦ by
  rw [deriv_circularElastica q0 θ0 hω s, norm_unitDir]

private lemma hasDerivAt_unitDir_affine (θ0 ω s : ℝ) :
    HasDerivAt (fun t ↦ unitDir (θ0 + ω * t))
      (ω • EuclideanGeometry.rot90 (unitDir (θ0 + ω * s))) s :=
  HasDerivAt.scomp (g₁ := unitDir) s (hasDerivAt_unitDir (θ0 + ω * s))
    (hasDerivAt_affine_angle θ0 ω s)

private lemma deriv_deriv_circularElastica (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 : ℝ) {ω : ℝ}
    (hω : ω ≠ 0) :
    deriv (deriv (circularElastica q0 θ0 ω)) =
      fun s ↦ ω • EuclideanGeometry.rot90 (unitDir (θ0 + ω * s)) := by
  rw [show deriv (circularElastica q0 θ0 ω) = fun t ↦ unitDir (θ0 + ω * t) from
    funext (deriv_circularElastica q0 θ0 hω)]
  exact funext fun s ↦ (hasDerivAt_unitDir_affine θ0 ω s).deriv

/-- For `ω ≠ 0`, `circularElastica q0 θ0 ω` has constant signed curvature `ω` at every `s : ℝ`. -/
theorem planarSignedCurvature_circularElastica (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 : ℝ) {ω : ℝ}
    (hω : ω ≠ 0) (s : ℝ) :
    EuclideanGeometry.planarSignedCurvature (circularElastica q0 θ0 ω) s = ω := by
  rw [EuclideanGeometry.planarSignedCurvature_def, deriv_circularElastica q0 θ0 hω s,
    deriv_deriv_circularElastica q0 θ0 hω, norm_unitDir, one_pow, div_one,
    EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_self_rot90,
    norm_unitDir, one_pow, mul_one]

/-- For `ω ≠ 0`, `circularElastica q0 θ0 ω` has nonzero constant unsigned curvature `|ω|`. -/
theorem planarCurvature_circularElastica (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 : ℝ) {ω : ℝ}
    (hω : ω ≠ 0) (s : ℝ) :
    EuclideanGeometry.planarCurvature (circularElastica q0 θ0 ω) s = |ω| := by
  rw [EuclideanGeometry.planarCurvature_def, planarSignedCurvature_circularElastica q0 θ0 hω s]

/-- For `ω ≠ 0`, the bending energy of `circularElastica q0 θ0 ω` over `[0, L]` equals `L * ω²`. -/
theorem bendingEnergy_circularElastica (L : ℝ) (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 : ℝ) {ω : ℝ}
    (hω : ω ≠ 0) :
    bendingEnergy L (circularElastica q0 θ0 ω) = L * ω ^ 2 := by
  rw [bendingEnergy_def, deriv_deriv_circularElastica q0 θ0 hω]
  have hnorm : ∀ s : ℝ, ‖ω • EuclideanGeometry.rot90 (unitDir (θ0 + ω * s))‖ ^ 2 = ω ^ 2 :=
    fun s ↦ by
      rw [norm_smul, Real.norm_eq_abs, EuclideanGeometry.norm_rot90, norm_unitDir, mul_one, sq_abs]
  simp_rw [hnorm]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Strict positivity `0 < bendingEnergy L (circularElastica q0 θ0 ω)` for `0 < L` and `ω ≠ 0`. -/
theorem bendingEnergy_circularElastica_pos {L : ℝ} (hL : 0 < L) (q0 : EuclideanSpace ℝ (Fin 2))
    (θ0 : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    0 < bendingEnergy L (circularElastica q0 θ0 ω) := by
  rw [bendingEnergy_circularElastica L q0 θ0 hω]
  exact mul_pos hL (sq_pos_of_ne_zero hω)

/-- **Exact curved Euler-Lagrange equilibrium**: for every `ω ≠ 0`, `circularElastica q0 θ0 ω`
paired with `circularMultiplier stiffness ω` satisfies the constrained fourth-order Euler-Lagrange
system `IsContinuousElasticaEquilibrium` on `[0, L]`. -/
theorem isContinuousElasticaEquilibrium_circularElastica (stiffness L : ℝ)
    (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    IsContinuousElasticaEquilibrium stiffness L (circularElastica q0 θ0 ω)
      (circularMultiplier stiffness ω) := by
  have hd3 : deriv (deriv (deriv (circularElastica q0 θ0 ω))) =
      fun s ↦ -(ω ^ 2) • unitDir (θ0 + ω * s) := by
    rw [deriv_deriv_circularElastica q0 θ0 hω]
    refine funext fun s ↦ ?_
    have hrot : HasDerivAt (fun t ↦ EuclideanGeometry.rot90 (unitDir (θ0 + ω * t)))
        (ω • (-unitDir (θ0 + ω * s))) s :=
      HasDerivAt.scomp (g₁ := fun φ ↦ EuclideanGeometry.rot90 (unitDir φ)) s
        (hasDerivAt_rot90_unitDir (θ0 + ω * s)) (hasDerivAt_affine_angle θ0 ω s)
    rw [(hasDerivAt_fun_const_smul ω hrot).deriv]
    simp [smul_smul, sq]
  have hd4 : iteratedDeriv 4 (circularElastica q0 θ0 ω) =
      fun s ↦ -(ω ^ 3) • EuclideanGeometry.rot90 (unitDir (θ0 + ω * s)) := by
    rw [show iteratedDeriv 4 (circularElastica q0 θ0 ω) =
        deriv (deriv (deriv (deriv (circularElastica q0 θ0 ω)))) by
      simp [iteratedDeriv_succ, iteratedDeriv_zero], hd3]
    refine funext fun s ↦ ?_
    rw [(hasDerivAt_fun_const_smul (-(ω ^ 2)) (hasDerivAt_unitDir_affine θ0 ω s)).deriv, smul_smul,
      show -(ω ^ 2) * ω = -(ω ^ 3) by ring]
  intro s _
  refine ⟨?_, by rw [deriv_circularElastica q0 θ0 hω s, norm_unitDir, one_pow, sub_self]⟩
  rw [hd4]
  have hrhs_fun : (fun t ↦ (2 * circularMultiplier stiffness ω t) •
      deriv (circularElastica q0 θ0 ω) t) =
      fun t ↦ (-(stiffness * ω ^ 2)) • unitDir (θ0 + ω * t) := funext fun t ↦ by
    rw [deriv_circularElastica q0 θ0 hω t, circularMultiplier_apply]; congr 1; ring
  rw [hrhs_fun,
    (hasDerivAt_fun_const_smul (-(stiffness * ω ^ 2)) (hasDerivAt_unitDir_affine θ0 ω s)).deriv,
    smul_smul, smul_smul]
  congr 1; ring

/-- By Hamilton's principle, every curved circular equilibrium `circularElastica q0 θ0 ω` (`ω ≠ 0`,
`0 < L`) has stationary continuous action under all clamped `C²` variations and continuous
multiplier variations. -/
theorem stationary_continuousAction_circularElastica (stiffness : ℝ) {L : ℝ} (hL : 0 < L)
    (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    ∀ δq δlam, IsClampedVariation L δq → Continuous δlam →
      deriv (fun ε : ℝ ↦ continuousAction stiffness L
        (fun s ↦ circularElastica q0 θ0 ω s + ε • δq s)
        (fun s ↦ circularMultiplier stiffness ω s + ε * δlam s)) 0 = 0 :=
  (stationary_continuousAction_iff_isContinuousElasticaEquilibrium stiffness hL
    (contDiff_circularElastica q0 θ0 ω) contDiff_const).mpr
    (isContinuousElasticaEquilibrium_circularElastica stiffness L q0 θ0 hω)

private lemma unitDir_two_pi : unitDir (2 * Real.pi) = unitDir 0 := by ext i; fin_cases i <;> simp

private lemma unitDir_neg_two_pi : unitDir (-(2 * Real.pi)) = unitDir 0 := by
  ext i; fin_cases i <;> simp

/-- **Right-end curved equilibrium witness**: for any `0 < L` and `stiffness : ℝ`, the circular
elastica with curvature `2 π / L` is a smooth inextensible solution of
`IsContinuousElasticaEquilibrium` satisfying `rightEndBC 0 (2 * π)` with strictly positive bending
energy. -/
theorem exists_rightEnd_curved_equilibrium (stiffness : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ (q : ℝ → EuclideanSpace ℝ (Fin 2)) (lam : ℝ → ℝ),
      ContDiff ℝ ⊤ q ∧
      IsInextensibleOn q L ∧
      (rightEndBC 0 (2 * Real.pi)).IsSatisfiedBy L q ∧
      IsContinuousElasticaEquilibrium stiffness L q lam ∧
      0 < bendingEnergy L q := by
  let ω := 2 * Real.pi / L
  have hω : ω ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hL.ne'
  have hωL : ω * L = 2 * Real.pi := div_mul_cancel₀ (2 * Real.pi) hL.ne'
  refine ⟨circularElastica 0 0 ω, circularMultiplier stiffness ω, contDiff_circularElastica 0 0 ω,
    isInextensibleOn_circularElastica 0 0 hω L, ?_,
    isContinuousElasticaEquilibrium_circularElastica stiffness L 0 0 hω,
    bendingEnergy_circularElastica_pos hL 0 0 hω⟩
  rw [BoundaryCondition.isSatisfiedBy_iff]
  refine ⟨circularElastica_zero 0 0 ω, ?_, ?_, ?_⟩
  · simp [deriv_circularElastica 0 0 hω 0]
  · simp [hωL, unitDir_two_pi]
  · simp [deriv_circularElastica 0 0 hω L, hωL]

/-- **Elastic multiplicity / bifurcation witness**: for any `0 < L` and `stiffness : ℝ`, the
clamped boundary condition `rightEndBC 0 0` (`q(0) = q(L) = 0`, `q'(0) = q'(L) = unitDir 0`) admits
two distinct smooth curved exact solutions `(q₁, lam₁)` and `(q₂, lam₂)` of
`IsContinuousElasticaEquilibrium` (with opposite signed curvatures `± 2 π / L`), both having
strictly positive bending energy. -/
theorem exists_distinct_closed_curved_equilibria (stiffness : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (lam₁ lam₂ : ℝ → ℝ),
      q₁ (L / 2) ≠ q₂ (L / 2) ∧
      ContDiff ℝ ⊤ q₁ ∧ ContDiff ℝ ⊤ q₂ ∧
      (rightEndBC 0 0).IsSatisfiedBy L q₁ ∧
      (rightEndBC 0 0).IsSatisfiedBy L q₂ ∧
      IsContinuousElasticaEquilibrium stiffness L q₁ lam₁ ∧
      IsContinuousElasticaEquilibrium stiffness L q₂ lam₂ ∧
      0 < bendingEnergy L q₁ ∧ 0 < bendingEnergy L q₂ := by
  let ω := 2 * Real.pi / L
  have hω_pos : 0 < ω := div_pos (mul_pos zero_lt_two Real.pi_pos) hL
  have hω : ω ≠ 0 := hω_pos.ne'
  have hnegω : -ω ≠ 0 := neg_ne_zero.mpr hω
  have hωL : ω * L = 2 * Real.pi := div_mul_cancel₀ (2 * Real.pi) hL.ne'
  have hnegωL : -ω * L = -(2 * Real.pi) := by rw [neg_mul, hωL]
  have hω_half : ω * (L / 2) = Real.pi := by dsimp only [ω]; field_simp [hL.ne']
  have hnegω_half : -ω * (L / 2) = -Real.pi := by rw [neg_mul, hω_half]
  refine ⟨circularElastica 0 0 ω, circularElastica 0 0 (-ω),
    circularMultiplier stiffness ω, circularMultiplier stiffness (-ω), ?_,
    contDiff_circularElastica 0 0 ω, contDiff_circularElastica 0 0 (-ω), ?_, ?_,
    isContinuousElasticaEquilibrium_circularElastica stiffness L 0 0 hω,
    isContinuousElasticaEquilibrium_circularElastica stiffness L 0 0 hnegω,
    bendingEnergy_circularElastica_pos hL 0 0 hω,
    bendingEnergy_circularElastica_pos hL 0 0 hnegω⟩
  · intro heq
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp only [circularElastica_apply, zero_add, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      hω_half, hnegω_half, EuclideanGeometry.rot90_apply_one, unitDir_apply_zero, Real.cos_zero,
      Real.cos_pi, Real.cos_neg, inv_neg] at h1
    linarith [inv_pos.mpr hω_pos]
  · rw [BoundaryCondition.isSatisfiedBy_iff]
    refine ⟨circularElastica_zero 0 0 ω, ?_, ?_, ?_⟩
    · simp [deriv_circularElastica 0 0 hω 0]
    · simp [hωL, unitDir_two_pi]
    · simp [deriv_circularElastica 0 0 hω L, hωL, unitDir_two_pi]
  · rw [BoundaryCondition.isSatisfiedBy_iff]
    refine ⟨circularElastica_zero 0 0 (-ω), ?_, ?_, ?_⟩
    · simp [deriv_circularElastica 0 0 hnegω 0]
    · simp [hnegωL, unitDir_neg_two_pi]
    · simp [deriv_circularElastica 0 0 hnegω L, hnegωL, unitDir_neg_two_pi]

end ExactSolutionsAndBifurcation

end Papers.arxiv_2312_00644
