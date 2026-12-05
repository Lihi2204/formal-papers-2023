module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Raffaelli, "Total torsion of
   three-dimensional lines of curvature", arXiv:2308.12684, https://arxiv.org/abs/2308.12684,
   DOI: https://doi.org/10.1007/s10711-023-00833-8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Total Torsion of Closed Spherical Space Curves

This module develops the extrinsic Frenet–Serret geometry of smooth regular spherical curves
$\gamma : \mathbb{R} \to \mathbb{R}^3$ taking values in the unit sphere
$\mathbb{S}^2 = \{x \in \mathbb{R}^3 : \|x\| = 1\}$, establishes the classical total torsion
theorem for closed spherical curves, and constructs a smooth regular $2\pi$-periodic spherical
curve demonstrating parametrization sensitivity of the unweighted torsion integral:

1. **Spherical Frenet geometry and automatic nonvanishing curvature**: Every $C^2$ regular curve on
   $\mathbb{S}^2$ satisfies $\kappa_\gamma(t) \langle \gamma(t), N_\gamma(t)\rangle = -1$, so its
   Frenet curvature $\kappa_\gamma(t)$ is automatically strictly positive, its normal acceleration
   is nowhere zero, $\langle \gamma(t), N_\gamma(t)\rangle < 0$, and
   $\langle \gamma(t), N_\gamma(t)\rangle^2 + \langle \gamma(t), B_\gamma(t)\rangle^2 = 1$.
2. **Spherical torsion angle and total torsion theorem**: The normal-plane angle
   $\theta_\gamma(t) = -\arctan(\langle \gamma(t), B_\gamma(t)\rangle /
   \langle \gamma(t), N_\gamma(t)\rangle)$ (`sphericalTorsionAngle`) satisfies
   $\theta'_\gamma(t) = \tau_\gamma(t) \|\gamma'(t)\|$ for every $C^3$ regular spherical curve.
   Periodicity of $\gamma$ transfers to the Frenet apparatus and to $\theta_\gamma$, yielding
   $\int_0^\ell \tau_\gamma(t) \|\gamma'(t)\| \, dt = 0$ for every smooth regular closed spherical
   curve (`integral_frenetTorsion_mul_norm_deriv_eq_zero_of_mem_sphere`), and
   $\int_0^\ell \tau_\gamma(t) \, dt = 0$ for unit-speed closed spherical curves
   (`integral_frenetTorsion_eq_zero_of_unitSpeed_of_mem_sphere`).
3. **Reparametrization invariance and non-unit-speed Viviani witness**: The Frenet torsion scalar
   satisfies $\tau_{\gamma_0 \circ \phi}(t) = \tau_{\gamma_0}(\phi(t))$ under smooth
   orientation-preserving reparametrizations $\phi' > 0$
   (`frenetTorsion_comp_of_deriv_pos`). Evaluating the torsion of Viviani's curve
   $\gamma_0(s) = (\cos^2 s, \sin s \cos s, \sin s)$ (`frenetTorsion_vivianiCurve`) and composing
   with $\phi(t) = t + \tfrac{1}{2}\sin t$ produces a smooth regular $2\pi$-periodic spherical
   curve `reparamVivianiCurve` whose unweighted integral satisfies
   $\int_0^{2\pi} \tau(t) \, dt < 0$ (`integral_frenetTorsion_reparamVivianiCurve_lt_zero`,
   `exists_regular_closed_spherical_curve_integral_frenetTorsion_ne_zero`).

## Main declarations

- `frenetCurvature_mul_inner_principalNormal_spherical`, `frenetCurvature_pos_of_mem_sphere`,
  `curveNormalAccel_ne_zero_of_mem_sphere`,
  `sq_inner_principalNormal_add_sq_inner_curveBinormal_spherical`: spherical Frenet identities and
  automatic positivity of curvature.
- `sphericalTorsionAngle`, `hasDerivAt_sphericalTorsionAngle`, `periodic_sphericalTorsionAngle`:
  spherical torsion angle, its derivative $\tau_\gamma(t)\|\gamma'(t)\|$, and periodicity transfer.
- `integral_frenetTorsion_mul_norm_deriv_eq_zero_of_mem_sphere`,
  `integral_frenetTorsion_eq_zero_of_unitSpeed_of_mem_sphere`: total torsion theorem for
  arbitrary-speed and unit-speed closed spherical curves.
- `frenetTorsion_comp_of_deriv_pos`, `vivianiCurve`, `frenetTorsion_vivianiCurve`,
  `reparamVivianiCurve`, `integral_frenetTorsion_reparamVivianiCurve_lt_zero`,
  `exists_regular_closed_spherical_curve_integral_frenetTorsion_ne_zero`: reparametrization
  invariance of Frenet torsion, Viviani's curve, and a smooth regular closed spherical curve with
  nonzero unweighted torsion integral.

## Source correspondence

- `\label{TotalTorsionTHM}` (`arXiv:2308.12684`, Theorem 1.1):
  `inner_spherical_deriv_eq_zero`, `inner_spherical_curveTangent_eq_zero`,
  `frenetCurvature_mul_inner_principalNormal_spherical`, `frenetCurvature_pos_of_mem_sphere`,
  `curveNormalAccel_ne_zero_of_mem_sphere`, `inner_principalNormal_spherical_neg`,
  `sq_inner_principalNormal_add_sq_inner_curveBinormal_spherical`, `sphericalTorsionAngle`,
  `sphericalTorsionAngle_def`, `sphericalTorsionAngle_const`, `hasDerivAt_sphericalTorsionAngle`,
  `deriv_sphericalTorsionAngle`, `periodic_curveTangent`, `periodic_curveNormalAccel`,
  `periodic_frenetCurvature`, `periodic_principalNormal`, `periodic_curveBinormal`,
  `periodic_frenetTorsion`, `periodic_sphericalTorsionAngle`,
  `integral_frenetTorsion_mul_norm_deriv_eq_zero_of_mem_sphere`,
  `integral_frenetTorsion_eq_zero_of_unitSpeed_of_mem_sphere`, `frenetTorsion_comp_of_deriv_pos`,
  `vivianiCurve`, `vivianiCurve_def`, `vivianiCurve_mem_sphere`, `frenetTorsion_vivianiCurve`,
  `reparamVivianiCurve`, `reparamVivianiCurve_def`,
  `integral_frenetTorsion_reparamVivianiCurve_lt_zero`,
  `exists_regular_closed_spherical_curve_integral_frenetTorsion_ne_zero`

## Formalization notes

See `Papers/arxiv_2308_12684/README.md#formalization-notes` for full formalization notes.

- **Arc-length differential vs. arbitrary regular parameter in `\label{TotalTorsionTHM}`
  (`arXiv:2308.12684`, Theorem 1.1, p. 1)**: While Sections 2–5 of `arXiv:2308.12684` adopt
  the standing convention that $\gamma$ is parametrized by arc length ($\|\gamma'\| \equiv 1$),
  the introductory classical statement in Theorem 1.1 assumes only
  that $\gamma : [0, \ell] \to \mathbb{R}^3$ is a smooth *regular* closed spherical curve and
  writes $\int_0^\ell \tau \, dt = 0$. Because the torsion scalar $\tau_\gamma$ is invariant under
  orientation-preserving reparametrizations (`frenetTorsion_comp_of_deriv_pos`) whereas the
  arc-length measure transforms by $\|\gamma'(t)\| \, dt$, the unweighted integral
  $\int_0^\ell \tau_\gamma(t) \, dt$ need not vanish when $\gamma$ is regular without unit speed:
  `reparamVivianiCurve` is smooth, regular everywhere, $2\pi$-periodic, and supported in
  $\mathbb{S}^2$, yet satisfies $\int_0^{2\pi} \tau(t) \, dt < 0$
  (`integral_frenetTorsion_reparamVivianiCurve_lt_zero`,
  `exists_regular_closed_spherical_curve_integral_frenetTorsion_ne_zero`). Including the
  arc-length speed factor restores full parametrization invariance for all smooth regular closed
  spherical curves (`integral_frenetTorsion_mul_norm_deriv_eq_zero_of_mem_sphere`), and recovers
  the unweighted formula under unit speed
  (`integral_frenetTorsion_eq_zero_of_unitSpeed_of_mem_sphere`).
-/

public section

open InnerProductGeometry Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2308_12684

section SphericalGeometry

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma inner_eq_dot (u v : ℝ³) : ⟪u, v⟫ = ofLp u ⬝ᵥ ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma inner_toLp_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [inner_eq_dot, ofLp_toLp, ofLp_toLp, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma norm_sq_toLp_vec3 (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_vec3]
  ring

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³))
      (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private lemma continuous_cross {f g : ℝ → ℝ³} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun s ↦ toLp 2 (ofLp (f s) ⨯₃ ofLp (g s))) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hfi : ∀ j : Fin 3, Continuous fun s ↦ (f s).ofLp j := fun j ↦
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp hf
  have hgi : ∀ j : Fin 3, Continuous fun s ↦ (g s).ofLp j := fun j ↦
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp hg
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, cross_apply, Matrix.cons_val_zero]
    exact ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
  · dsimp only [Fin.mk_one, Fin.isValue, cross_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
  · dsimp only [Fin.reduceFinMk, Fin.isValue, cross_apply, Matrix.cons_val]
    exact ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))

/-- For a curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ on the unit sphere $\mathbb{S}^2$ that is
differentiable at $t$, the position vector $\gamma(t)$ is orthogonal to the velocity
$\gamma'(t)$. -/
theorem inner_spherical_deriv_eq_zero {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hsphere : ∀ s, γ s ∈ Metric.sphere (0 : ℝ³) 1) :
    ⟪γ t, deriv γ t⟫ = 0 := by
  have hsq : ∀ s, ⟪γ s, γ s⟫ = 1 := fun s ↦ by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (hsphere s), one_pow]
  have hd : HasDerivAt (fun s ↦ ⟪γ s, γ s⟫) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hsq)
  have h2 := (hγ.hasDerivAt.inner ℝ hγ.hasDerivAt).unique hd
  have hcomm := real_inner_comm (deriv γ t) (γ t)
  linarith

/-- For a curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ on the unit sphere $\mathbb{S}^2$ that is
differentiable at $t$, the position vector $\gamma(t)$ is orthogonal to the unit tangent
$T_\gamma(t)$. -/
theorem inner_spherical_curveTangent_eq_zero {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hsphere : ∀ s, γ s ∈ Metric.sphere (0 : ℝ³) 1) :
    ⟪γ t, curveTangent γ t⟫ = 0 := by
  rw [curveTangent_def, real_inner_smul_right, inner_spherical_deriv_eq_zero hγ hsphere, mul_zero]

/-- **Spherical curvature–normal identity**: for a $C^2$ curve $\gamma : \mathbb{R} \to
\mathbb{R}^3$ on $\mathbb{S}^2$ that is regular at $t$, the Frenet curvature and principal normal
satisfy $\kappa_\gamma(t) \langle \gamma(t), N_\gamma(t)\rangle = -1$. -/
theorem frenetCurvature_mul_inner_principalNormal_spherical {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiff ℝ 2 γ) (hreg : deriv γ t ≠ 0)
    (hsphere : ∀ s, γ s ∈ Metric.sphere (0 : ℝ³) 1) :
    frenetCurvature γ t * ⟪γ t, principalNormal γ t⟫ = -1 := by
  have hzero : ∀ s, ⟪γ s, curveTangent γ s⟫ = 0 := fun s ↦
    inner_spherical_curveTangent_eq_zero (hγ.contDiffAt.differentiableAt (by norm_num)) hsphere
  have hγ_has : HasDerivAt γ (deriv γ t) t :=
    (hγ.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  have hT_has := hasDerivAt_curveTangent hγ.contDiffAt hreg
  have hd0 : HasDerivAt (fun s ↦ ⟪γ s, curveTangent γ s⟫) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hzero)
  have heq := (hγ_has.inner ℝ hT_has).unique hd0
  have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hvT : ⟪deriv γ t, curveTangent γ t⟫ = ‖deriv γ t‖ := by
    rw [curveTangent_def, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hn0]
  rw [real_inner_smul_right, hvT] at heq
  have hfac : ‖deriv γ t‖ * (frenetCurvature γ t * ⟪γ t, principalNormal γ t⟫ + 1) = 0 := by
    linarith
  linarith [(mul_eq_zero.mp hfac).resolve_left hn0]

/-- Every $C^2$ spherical curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ has strictly positive Frenet
curvature $\kappa_\gamma(t) > 0$ at every regular parameter $t$. -/
theorem frenetCurvature_pos_of_mem_sphere {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiff ℝ 2 γ) (hreg : deriv γ t ≠ 0)
    (hsphere : ∀ s, γ s ∈ Metric.sphere (0 : ℝ³) 1) :
    0 < frenetCurvature γ t := by
  refine lt_of_le_of_ne (frenetCurvature_nonneg γ t) fun h0 ↦ ?_
  have hmul := frenetCurvature_mul_inner_principalNormal_spherical hγ hreg hsphere
  rw [← h0, zero_mul] at hmul
  norm_num at hmul

/-- Every $C^2$ spherical curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ has nonvanishing normal
acceleration $(\gamma''(t))^\perp \neq 0$ at every regular parameter $t$. -/
theorem curveNormalAccel_ne_zero_of_mem_sphere {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiff ℝ 2 γ) (hreg : deriv γ t ≠ 0)
    (hsphere : ∀ s, γ s ∈ Metric.sphere (0 : ℝ³) 1) :
    curveNormalAccel γ t ≠ 0 :=
  (frenetCurvature_pos_iff.mp (frenetCurvature_pos_of_mem_sphere hγ hreg hsphere)).2

/-- For a $C^2$ spherical curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ that is regular at $t$, the
principal normal points strictly into the open hemisphere opposite $\gamma(t)$:
$\langle \gamma(t), N_\gamma(t)\rangle < 0$. -/
theorem inner_principalNormal_spherical_neg {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiff ℝ 2 γ) (hreg : deriv γ t ≠ 0)
    (hsphere : ∀ s, γ s ∈ Metric.sphere (0 : ℝ³) 1) :
    ⟪γ t, principalNormal γ t⟫ < 0 := by
  have hκ := frenetCurvature_pos_of_mem_sphere hγ hreg hsphere
  have hmul := frenetCurvature_mul_inner_principalNormal_spherical hγ hreg hsphere
  nlinarith

/-- **Normal-plane unit-circle identity for spherical curves**: for a $C^2$ curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ on $\mathbb{S}^2$ that is regular at $t$,
$\langle \gamma(t), N_\gamma(t)\rangle^2 + \langle \gamma(t), B_\gamma(t)\rangle^2 = 1$. -/
theorem sq_inner_principalNormal_add_sq_inner_curveBinormal_spherical {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiff ℝ 2 γ) (hreg : deriv γ t ≠ 0)
    (hsphere : ∀ s, γ s ∈ Metric.sphere (0 : ℝ³) 1) :
    ⟪γ t, principalNormal γ t⟫ ^ 2 + ⟪γ t, curveBinormal γ t⟫ ^ 2 = 1 := by
  have hacc := curveNormalAccel_ne_zero_of_mem_sphere hγ hreg hsphere
  have hsum := (frenetOrthonormalBasis hreg hacc).sum_sq_inner_left (γ t)
  rw [Fin.sum_univ_three, frenetOrthonormalBasis_zero, frenetOrthonormalBasis_one,
    frenetOrthonormalBasis_two, mem_sphere_zero_iff_norm.mp (hsphere t), one_pow,
    inner_spherical_curveTangent_eq_zero (hγ.contDiffAt.differentiableAt (by norm_num)) hsphere]
    at hsum
  linarith

/-- The spherical torsion angle
$\theta_\gamma(t) = -\arctan(\langle \gamma(t), B_\gamma(t)\rangle /
\langle \gamma(t), N_\gamma(t)\rangle)$ of a space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ at
parameter $t \in \mathbb{R}$. -/
noncomputable def sphericalTorsionAngle (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  -Real.arctan (⟪γ t, curveBinormal γ t⟫ / ⟪γ t, principalNormal γ t⟫)

/-- Definitional unfolding of `sphericalTorsionAngle`. -/
lemma sphericalTorsionAngle_def (γ : ℝ → ℝ³) (t : ℝ) :
    sphericalTorsionAngle γ t =
      -Real.arctan (⟪γ t, curveBinormal γ t⟫ / ⟪γ t, principalNormal γ t⟫) := by
  rfl

/-- The spherical torsion angle of a constant curve vanishes at every parameter. -/
@[simp]
lemma sphericalTorsionAngle_const (x : ℝ³) (t : ℝ) :
    sphericalTorsionAngle (fun _ ↦ x) t = 0 := by
  simp [sphericalTorsionAngle_def]

/-- **Derivative of the spherical torsion angle** (`HasDerivAt` form): for a $C^3$ spherical curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ that is regular at $t$, `sphericalTorsionAngle γ` has
derivative $\tau_\gamma(t) \|\gamma'(t)\|$ at $t$. -/
theorem hasDerivAt_sphericalTorsionAngle {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiff ℝ 3 γ) (hreg : deriv γ t ≠ 0)
    (hsphere : ∀ s, γ s ∈ Metric.sphere (0 : ℝ³) 1) :
    HasDerivAt (sphericalTorsionAngle γ) (frenetTorsion γ t * ‖deriv γ t‖) t := by
  have hγ2 : ContDiff ℝ 2 γ := hγ.of_le (by norm_num)
  have hacc := curveNormalAccel_ne_zero_of_mem_sphere hγ2 hreg hsphere
  have hα_ne : ⟪γ t, principalNormal γ t⟫ ≠ 0 :=
    (inner_principalNormal_spherical_neg hγ2 hreg hsphere).ne
  have hγ_d : HasDerivAt γ (deriv γ t) t :=
    (hγ.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  have hvN : ⟪deriv γ t, principalNormal γ t⟫ = 0 := by
    rw [principalNormal_def, real_inner_smul_right, inner_deriv_curveNormalAccel, mul_zero]
  have hvB : ⟪deriv γ t, curveBinormal γ t⟫ = 0 := by
    have hv_eq : deriv γ t = ‖deriv γ t‖ • curveTangent γ t := by
      rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]
    rw [hv_eq, real_inner_smul_left, inner_curveTangent_curveBinormal, mul_zero]
  have hγT : ⟪γ t, curveTangent γ t⟫ = 0 :=
    inner_spherical_curveTangent_eq_zero (hγ2.contDiffAt.differentiableAt (by norm_num)) hsphere
  have hα_d : HasDerivAt (fun s ↦ ⟪γ s, principalNormal γ s⟫)
      ((‖deriv γ t‖ * frenetTorsion γ t) * ⟪γ t, curveBinormal γ t⟫) t := by
    refine (hγ_d.inner ℝ (hasDerivAt_principalNormal hγ.contDiffAt hreg hacc)).congr_deriv ?_
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hγT, hvN]
    ring
  have hβ_d : HasDerivAt (fun s ↦ ⟪γ s, curveBinormal γ s⟫)
      (-(‖deriv γ t‖ * frenetTorsion γ t) * ⟪γ t, principalNormal γ t⟫) t := by
    refine (hγ_d.inner ℝ (hasDerivAt_curveBinormal hγ.contDiffAt hreg hacc)).congr_deriv ?_
    rw [real_inner_smul_right, hvB]
    ring
  have hquot := hβ_d.div hα_d hα_ne
  have hatan := ((Real.hasDerivAt_arctan
    (⟪γ t, curveBinormal γ t⟫ / ⟪γ t, principalNormal γ t⟫)).comp t hquot).neg
  rw [funext (sphericalTorsionAngle_def γ)]
  refine hatan.congr_deriv ?_
  have hden : 1 + (⟪γ t, curveBinormal γ t⟫ / ⟪γ t, principalNormal γ t⟫) ^ 2 ≠ 0 := by positivity
  have hsum_pos : 0 < ⟪γ t, principalNormal γ t⟫ ^ 2 + ⟪γ t, curveBinormal γ t⟫ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hα_ne) (sq_nonneg _)
  field_simp [hα_ne, hden, hsum_pos.ne']
  ring

/-- **Derivative of the spherical torsion angle**: for a $C^3$ spherical curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ that is regular at $t$,
$\theta'_\gamma(t) = \tau_\gamma(t) \|\gamma'(t)\|$. -/
theorem deriv_sphericalTorsionAngle {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiff ℝ 3 γ) (hreg : deriv γ t ≠ 0)
    (hsphere : ∀ s, γ s ∈ Metric.sphere (0 : ℝ³) 1) :
    deriv (sphericalTorsionAngle γ) t = frenetTorsion γ t * ‖deriv γ t‖ :=
  (hasDerivAt_sphericalTorsionAngle hγ hreg hsphere).deriv

end SphericalGeometry

section TotalTorsionTheorem

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma periodic_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {ℓ : ℝ} (hf : Function.Periodic f ℓ) : Function.Periodic (deriv f) ℓ :=
  fun t ↦ by rw [← deriv_comp_add_const, hf.funext]

/-- If $\gamma : \mathbb{R} \to E$ is periodic with period $\ell$, then its unit tangent
`curveTangent γ` is periodic with period $\ell$. -/
theorem periodic_curveTangent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {ℓ : ℝ} (hclosed : Function.Periodic γ ℓ) :
    Function.Periodic (curveTangent γ) ℓ := fun t ↦ by
  rw [curveTangent_def, curveTangent_def, periodic_deriv hclosed t]

/-- If $\gamma : \mathbb{R} \to E$ is periodic with period $\ell$, then its normal acceleration
`curveNormalAccel γ` is periodic with period $\ell$. -/
theorem periodic_curveNormalAccel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {ℓ : ℝ} (hclosed : Function.Periodic γ ℓ) :
    Function.Periodic (curveNormalAccel γ) ℓ := fun t ↦ by
  rw [curveNormalAccel_def, curveNormalAccel_def, periodic_deriv hclosed t,
    periodic_deriv (periodic_deriv hclosed) t]

/-- If $\gamma : \mathbb{R} \to E$ is periodic with period $\ell$, then its Frenet curvature
`frenetCurvature γ` is periodic with period $\ell$. -/
theorem periodic_frenetCurvature {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {ℓ : ℝ} (hclosed : Function.Periodic γ ℓ) :
    Function.Periodic (frenetCurvature γ) ℓ := fun t ↦ by
  rw [frenetCurvature_def, frenetCurvature_def, periodic_deriv hclosed t,
    periodic_curveNormalAccel hclosed t]

/-- If $\gamma : \mathbb{R} \to E$ is periodic with period $\ell$, then its principal normal
`principalNormal γ` is periodic with period $\ell$. -/
theorem periodic_principalNormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {ℓ : ℝ} (hclosed : Function.Periodic γ ℓ) :
    Function.Periodic (principalNormal γ) ℓ := fun t ↦ by
  rw [principalNormal_def, principalNormal_def, periodic_curveNormalAccel hclosed t]

/-- If $\gamma : \mathbb{R} \to \mathbb{R}^3$ is periodic with period $\ell$, then its binormal
`curveBinormal γ` is periodic with period $\ell$. -/
theorem periodic_curveBinormal {γ : ℝ → ℝ³} {ℓ : ℝ} (hclosed : Function.Periodic γ ℓ) :
    Function.Periodic (curveBinormal γ) ℓ := fun t ↦ by
  rw [curveBinormal_def, curveBinormal_def, periodic_curveTangent hclosed t,
    periodic_principalNormal hclosed t]

/-- If $\gamma : \mathbb{R} \to \mathbb{R}^3$ is periodic with period $\ell$, then its Frenet
torsion `frenetTorsion γ` is periodic with period $\ell$. -/
theorem periodic_frenetTorsion {γ : ℝ → ℝ³} {ℓ : ℝ} (hclosed : Function.Periodic γ ℓ) :
    Function.Periodic (frenetTorsion γ) ℓ := fun t ↦ by
  rw [frenetTorsion_def, frenetTorsion_def, periodic_deriv hclosed t,
    periodic_deriv (periodic_curveBinormal hclosed) t, periodic_principalNormal hclosed t]

/-- If $\gamma : \mathbb{R} \to \mathbb{R}^3$ is periodic with period $\ell$, then its spherical
torsion angle `sphericalTorsionAngle γ` is periodic with period $\ell$. -/
theorem periodic_sphericalTorsionAngle {γ : ℝ → ℝ³} {ℓ : ℝ} (hclosed : Function.Periodic γ ℓ) :
    Function.Periodic (sphericalTorsionAngle γ) ℓ := fun t ↦ by
  rw [sphericalTorsionAngle_def, sphericalTorsionAngle_def, hclosed t,
    periodic_curveBinormal hclosed t, periodic_principalNormal hclosed t]

private lemma continuous_frenetTorsion_of_contDiff {γ : ℝ → ℝ³}
    (hγ : ContDiff ℝ 3 γ) (hreg : ∀ t, deriv γ t ≠ 0) (hacc : ∀ t, curveNormalAccel γ t ≠ 0) :
    Continuous (frenetTorsion γ) := by
  have hd1 : ContDiff ℝ 2 (deriv γ) := (show ContDiff ℝ ((2 : ℕ∞ω) + 1) γ from hγ).deriv'
  have hd2 : ContDiff ℝ 1 (deriv (deriv γ)) :=
    (show ContDiff ℝ ((1 : ℕ∞ω) + 1) (deriv γ) from hd1).deriv'
  have hd3 : Continuous (deriv (deriv (deriv γ))) := hd2.continuous_deriv_one
  let W : ℝ → ℝ³ := fun t ↦ toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t))
  have hW_cont : Continuous W := continuous_cross hd1.continuous hd2.continuous
  have hτ_eq : frenetTorsion γ = fun t ↦ ⟪W t, deriv (deriv (deriv γ)) t⟫ / ‖W t‖ ^ 2 :=
    funext fun t ↦ frenetTorsion_eq_inner_crossProduct_div hγ.contDiffAt (hreg t) (hacc t)
  rw [hτ_eq]
  refine (hW_cont.inner hd3).div (hW_cont.norm.pow 2) fun t ↦ pow_ne_zero 2 ?_
  exact norm_ne_zero_iff.mpr ((curveNormalAccel_ne_zero_iff_crossProduct_ne_zero (hreg t)).mp
    (hacc t))

/-- **Theorem 1.1** (total torsion theorem for smooth regular
closed spherical curves): for any smooth regular periodic curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ of period $\ell$ taking values in the unit sphere
$\mathbb{S}^2$, the parametrization-invariant arc-length total torsion over $[0, \ell]$ vanishes:
$\int_0^\ell \tau_\gamma(t) \|\gamma'(t)\| \, dt = 0$. -/
theorem integral_frenetTorsion_mul_norm_deriv_eq_zero_of_mem_sphere
    {γ : ℝ → ℝ³} {ℓ : ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hreg : ∀ t, deriv γ t ≠ 0)
    (hclosed : Function.Periodic γ ℓ)
    (hsphere : ∀ t, γ t ∈ Metric.sphere (0 : ℝ³) 1) :
    ∫ t in 0..ℓ, frenetTorsion γ t * ‖deriv γ t‖ = 0 := by
  have hγ3 : ContDiff ℝ 3 γ := hγ.of_le (by simp)
  have hγ2 : ContDiff ℝ 2 γ := hγ.of_le (by simp)
  have hacc : ∀ t, curveNormalAccel γ t ≠ 0 := fun t ↦
    curveNormalAccel_ne_zero_of_mem_sphere hγ2 (hreg t) hsphere
  have hcont : Continuous (fun t ↦ frenetTorsion γ t * ‖deriv γ t‖) :=
    (continuous_frenetTorsion_of_contDiff hγ3 hreg hacc).mul
      (hγ.continuous_deriv (by simp)).norm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_sphericalTorsionAngle hγ3 (hreg t) hsphere)
    (hcont.intervalIntegrable 0 ℓ),
    (periodic_sphericalTorsionAngle hclosed).eq, sub_self]

/-- **Theorem 1.1 (`\label{TotalTorsionTHM}`, unit-speed)** (total torsion theorem for unit-speed
closed spherical curves): for any smooth unit-speed periodic curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ of period $\ell$ taking values in the unit sphere
$\mathbb{S}^2$, the total torsion $\int_0^\ell \tau_\gamma(t) \, dt$ vanishes. -/
theorem integral_frenetTorsion_eq_zero_of_unitSpeed_of_mem_sphere
    {γ : ℝ → ℝ³} {ℓ : ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hunit : ∀ t, ‖deriv γ t‖ = 1)
    (hclosed : Function.Periodic γ ℓ)
    (hsphere : ∀ t, γ t ∈ Metric.sphere (0 : ℝ³) 1) :
    ∫ t in 0..ℓ, frenetTorsion γ t = 0 := by
  have hreg : ∀ t, deriv γ t ≠ 0 := fun t h0 ↦ by
    have h1 := hunit t
    rw [h0, norm_zero] at h1
    norm_num at h1
  have heq : (fun t ↦ frenetTorsion γ t) = fun t ↦ frenetTorsion γ t * ‖deriv γ t‖ :=
    funext fun t ↦ by rw [hunit t, mul_one]
  rw [heq]
  exact integral_frenetTorsion_mul_norm_deriv_eq_zero_of_mem_sphere hγ hreg hclosed hsphere

end TotalTorsionTheorem

section ReparametrizationAndViviani

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Reparametrization invariance of Frenet torsion**: if $\gamma_0 : \mathbb{R} \to \mathbb{R}^3$
and $\phi : \mathbb{R} \to \mathbb{R}$ are smooth, $\gamma_0'(\phi(t)) \neq 0$,
$(\gamma_0''(\phi(t)))^\perp \neq 0$, and $\phi'(t) > 0$, then
$\tau_{\gamma_0 \circ \phi}(t) = \tau_{\gamma_0}(\phi(t))$. -/
theorem frenetTorsion_comp_of_deriv_pos {γ₀ : ℝ → ℝ³} {ϕ : ℝ → ℝ} {t : ℝ}
    (hγ₀ : ContDiff ℝ ∞ γ₀) (hϕ : ContDiff ℝ ∞ ϕ)
    (hreg : deriv γ₀ (ϕ t) ≠ 0) (hacc : curveNormalAccel γ₀ (ϕ t) ≠ 0)
    (hϕ' : 0 < deriv ϕ t) :
    frenetTorsion (γ₀ ∘ ϕ) t = frenetTorsion γ₀ (ϕ t) := by
  have hϕ3 : ContDiff ℝ 3 ϕ := hϕ.of_le (by simp)
  have hϕ2 : ContDiff ℝ 2 (deriv ϕ) := (show ContDiff ℝ ((2 : ℕ∞ω) + 1) ϕ from hϕ3).deriv'
  have hϕ1 : ContDiff ℝ 1 (deriv (deriv ϕ)) :=
    (show ContDiff ℝ ((1 : ℕ∞ω) + 1) (deriv ϕ) from hϕ2).deriv'
  have hγ3 : ContDiff ℝ 3 γ₀ := hγ₀.of_le (by simp)
  have hγ2 : ContDiff ℝ 2 (deriv γ₀) := (show ContDiff ℝ ((2 : ℕ∞ω) + 1) γ₀ from hγ3).deriv'
  have hγ1 : ContDiff ℝ 1 (deriv (deriv γ₀)) :=
    (show ContDiff ℝ ((1 : ℕ∞ω) + 1) (deriv γ₀) from hγ2).deriv'
  have hϕ_d1 : ∀ s, HasDerivAt ϕ (deriv ϕ s) s := fun s ↦
    (hϕ3.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  have hϕ_d2 : ∀ s, HasDerivAt (deriv ϕ) (deriv (deriv ϕ) s) s := fun s ↦
    (hϕ2.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  have hϕ_d3 : HasDerivAt (deriv (deriv ϕ)) (deriv (deriv (deriv ϕ)) t) t :=
    (hϕ1.contDiffAt.differentiableAt one_ne_zero).hasDerivAt
  have hγ_d1 : ∀ y, HasDerivAt γ₀ (deriv γ₀ y) y := fun y ↦
    (hγ3.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  have hγ_d2 : ∀ y, HasDerivAt (deriv γ₀) (deriv (deriv γ₀) y) y := fun y ↦
    (hγ2.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  have hγ_d3 : HasDerivAt (deriv (deriv γ₀)) (deriv (deriv (deriv γ₀)) (ϕ t)) (ϕ t) :=
    (hγ1.contDiffAt.differentiableAt one_ne_zero).hasDerivAt
  have hc1 : ∀ s, deriv (γ₀ ∘ ϕ) s = deriv ϕ s • deriv γ₀ (ϕ s) := fun s ↦
    ((hγ_d1 (ϕ s)).scomp s (hϕ_d1 s)).deriv
  have hc2_has : ∀ s, HasDerivAt (deriv (γ₀ ∘ ϕ))
      (deriv (deriv ϕ) s • deriv γ₀ (ϕ s) +
        (deriv ϕ s ^ 2) • deriv (deriv γ₀) (ϕ s)) s := fun s ↦ by
    rw [funext hc1]
    refine ((hϕ_d2 s).smul ((hγ_d2 (ϕ s)).scomp s (hϕ_d1 s))).congr_deriv ?_
    rw [smul_smul, ← sq, Function.comp_apply, add_comm]
  have hc2 : ∀ s, deriv (deriv (γ₀ ∘ ϕ)) s =
      deriv (deriv ϕ) s • deriv γ₀ (ϕ s) + (deriv ϕ s ^ 2) • deriv (deriv γ₀) (ϕ s) :=
    fun s ↦ (hc2_has s).deriv
  have hc3 : deriv (deriv (deriv (γ₀ ∘ ϕ))) t =
      deriv (deriv (deriv ϕ)) t • deriv γ₀ (ϕ t) +
        (3 * deriv ϕ t * deriv (deriv ϕ) t) • deriv (deriv γ₀) (ϕ t) +
        (deriv ϕ t ^ 3) • deriv (deriv (deriv γ₀)) (ϕ t) := by
    rw [funext hc2]
    have hsq_d : HasDerivAt (fun s ↦ deriv ϕ s ^ 2) (2 * deriv ϕ t * deriv (deriv ϕ) t) t :=
      ((hasDerivAt_pow 2 (deriv ϕ t)).comp t (hϕ_d2 t)).congr_deriv (by ring)
    have hterm1 := hϕ_d3.smul ((hγ_d2 (ϕ t)).scomp t (hϕ_d1 t))
    have hterm2 := hsq_d.smul (hγ_d3.scomp t (hϕ_d1 t))
    refine (hterm1.add hterm2).deriv.trans ?_
    simp only [smul_smul, Function.comp_apply]
    module
  let W₀ : ℝ³ := toLp 2 (ofLp (deriv γ₀ (ϕ t)) ⨯₃ ofLp (deriv (deriv γ₀) (ϕ t)))
  have hW_eq : toLp 2 (ofLp (deriv (γ₀ ∘ ϕ) t) ⨯₃ ofLp (deriv (deriv (γ₀ ∘ ϕ)) t)) =
      (deriv ϕ t ^ 3) • W₀ := by
    rw [hc1 t, hc2 t, ofLp_add, ofLp_smul, ofLp_smul, ofLp_smul, LinearMap.map_smul₂,
      map_add, map_smul, map_smul, cross_self, smul_zero, zero_add, toLp_smul, toLp_smul,
      smul_smul]
    congr 1
    ring
  have hϕ_ne : deriv ϕ t ≠ 0 := hϕ'.ne'
  have hreg_comp : deriv (γ₀ ∘ ϕ) t ≠ 0 := by
    rw [hc1 t]
    exact smul_ne_zero hϕ_ne hreg
  have hW₀_ne : W₀ ≠ 0 := (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  have hacc_comp : curveNormalAccel (γ₀ ∘ ϕ) t ≠ 0 := by
    rw [curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg_comp, hW_eq]
    exact smul_ne_zero (pow_ne_zero 3 hϕ_ne) hW₀_ne
  have hγ3_comp : ContDiffAt ℝ 3 (γ₀ ∘ ϕ) t :=
    ((hγ₀.comp hϕ).of_le (by simp)).contDiffAt
  have hγ3_0 : ContDiffAt ℝ 3 γ₀ (ϕ t) := (hγ₀.of_le (by simp)).contDiffAt
  rw [frenetTorsion_eq_inner_crossProduct_div hγ3_comp hreg_comp hacc_comp,
    frenetTorsion_eq_inner_crossProduct_div hγ3_0 hreg hacc, hW_eq, hc3]
  change _ = ⟪W₀, deriv (deriv (deriv γ₀)) (ϕ t)⟫ / ‖W₀‖ ^ 2
  have hW₀_v1 : ⟪W₀, deriv γ₀ (ϕ t)⟫ = 0 := by
    rw [real_inner_comm, inner_eq_dot]
    simp [W₀, dot_self_cross]
  have hW₀_v2 : ⟪W₀, deriv (deriv γ₀) (ϕ t)⟫ = 0 := by
    rw [real_inner_comm, inner_eq_dot]
    simp [W₀, dot_cross_self]
  rw [inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    hW₀_v1, hW₀_v2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hW₀_norm : ‖W₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hW₀_ne)
  have hϕ6 : (deriv ϕ t ^ 3) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 3 hϕ_ne)
  field_simp [hW₀_norm, hϕ6]
  ring

/-- **Viviani's spherical curve** $\gamma_0(s) = (\cos^2 s, \sin s \cos s, \sin s) \in
\mathbb{R}^3$, parametrizing the intersection of the unit sphere $\mathbb{S}^2$ with the circular
cylinder $(x - \tfrac{1}{2})^2 + y^2 = \tfrac{1}{4}$. -/
noncomputable def vivianiCurve (s : ℝ) : ℝ³ :=
  toLp 2 ![Real.cos s ^ 2, Real.sin s * Real.cos s, Real.sin s]

/-- Definitional unfolding of `vivianiCurve`. -/
lemma vivianiCurve_def (s : ℝ) :
    vivianiCurve s = toLp 2 ![Real.cos s ^ 2, Real.sin s * Real.cos s, Real.sin s] := by
  rfl

/-- First coordinate of `vivianiCurve`. -/
@[simp, grind =]
lemma vivianiCurve_apply_zero (s : ℝ) : (vivianiCurve s).ofLp 0 = Real.cos s ^ 2 := by
  rfl

/-- Second coordinate of `vivianiCurve`. -/
@[simp, grind =]
lemma vivianiCurve_apply_one (s : ℝ) : (vivianiCurve s).ofLp 1 = Real.sin s * Real.cos s := by
  rfl

/-- Third coordinate of `vivianiCurve`. -/
@[simp, grind =]
lemma vivianiCurve_apply_two (s : ℝ) : (vivianiCurve s).ofLp 2 = Real.sin s := by
  rfl

/-- Viviani's curve lies on the unit sphere $\mathbb{S}^2 \subseteq \mathbb{R}^3$ at every
parameter $s \in \mathbb{R}$. -/
theorem vivianiCurve_mem_sphere (s : ℝ) : vivianiCurve s ∈ Metric.sphere (0 : ℝ³) 1 := by
  rw [mem_sphere_zero_iff_norm]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, vivianiCurve_def, norm_sq_toLp_vec3]
  linear_combination (Real.cos s ^ 2 + 1) * Real.sin_sq_add_cos_sq s

/-- Viviani's curve `vivianiCurve` is $C^n$ for every $n$. -/
theorem contDiff_vivianiCurve {n : WithTop ℕ∞} : ContDiff ℝ n vivianiCurve := by
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · exact Real.contDiff_cos.pow 2
  · exact Real.contDiff_sin.mul Real.contDiff_cos
  · exact Real.contDiff_sin

/-- Viviani's curve is periodic with period $2\pi$. -/
theorem periodic_vivianiCurve : Function.Periodic vivianiCurve (2 * Real.pi) := fun s ↦ by
  simp only [vivianiCurve_def, Real.cos_periodic s, Real.sin_periodic s]

private lemma deriv_vivianiCurve (s : ℝ) :
    deriv vivianiCurve s =
      toLp 2 ![-2 * Real.sin s * Real.cos s, Real.cos s ^ 2 - Real.sin s ^ 2, Real.cos s] := by
  rw [funext vivianiCurve_def]
  exact (hasDerivAt_vec3
    (((Real.hasDerivAt_cos s).pow 2).congr_deriv (by ring))
    (((Real.hasDerivAt_sin s).mul (Real.hasDerivAt_cos s)).congr_deriv (by ring))
    (Real.hasDerivAt_sin s)).deriv

private lemma deriv_deriv_vivianiCurve (s : ℝ) :
    deriv (deriv vivianiCurve) s =
      toLp 2 ![2 * Real.sin s ^ 2 - 2 * Real.cos s ^ 2, -4 * Real.sin s * Real.cos s,
        -Real.sin s] := by
  rw [funext deriv_vivianiCurve]
  exact (hasDerivAt_vec3
    ((((Real.hasDerivAt_sin s).const_mul (-2)).mul (Real.hasDerivAt_cos s)).congr_deriv (by ring))
    ((((Real.hasDerivAt_cos s).pow 2).sub ((Real.hasDerivAt_sin s).pow 2)).congr_deriv (by ring))
    (Real.hasDerivAt_cos s)).deriv

private lemma deriv3_vivianiCurve (s : ℝ) :
    deriv (deriv (deriv vivianiCurve)) s =
      toLp 2 ![8 * Real.sin s * Real.cos s, 4 * Real.sin s ^ 2 - 4 * Real.cos s ^ 2,
        -Real.cos s] := by
  rw [funext deriv_deriv_vivianiCurve]
  exact (hasDerivAt_vec3
    (((((Real.hasDerivAt_sin s).pow 2).const_mul 2).sub
      (((Real.hasDerivAt_cos s).pow 2).const_mul 2)).congr_deriv (by ring))
    ((((Real.hasDerivAt_sin s).const_mul (-4)).mul (Real.hasDerivAt_cos s)).congr_deriv (by ring))
    (Real.hasDerivAt_sin s).neg).deriv

private lemma norm_sq_deriv_vivianiCurve (s : ℝ) :
    ‖deriv vivianiCurve s‖ ^ 2 = 1 + Real.cos s ^ 2 := by
  rw [deriv_vivianiCurve, norm_sq_toLp_vec3]
  linear_combination (Real.sin s ^ 2 + Real.cos s ^ 2 + 1) * Real.sin_sq_add_cos_sq s

/-- Viviani's curve is regular ($\gamma_0'(s) \neq 0$) at every parameter $s \in \mathbb{R}$. -/
theorem deriv_vivianiCurve_ne_zero (s : ℝ) : deriv vivianiCurve s ≠ 0 := by
  intro h0
  have hsq := norm_sq_deriv_vivianiCurve s
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  have hpos : 0 < 1 + Real.cos s ^ 2 := by positivity
  linarith

private lemma cross_deriv_vivianiCurve (s : ℝ) :
    toLp 2 (ofLp (deriv vivianiCurve s) ⨯₃ ofLp (deriv (deriv vivianiCurve) s)) =
      toLp 2 ![Real.sin s * (1 + 2 * Real.cos s ^ 2), -2 * Real.cos s ^ 3, 2] := by
  rw [deriv_vivianiCurve, deriv_deriv_vivianiCurve]
  ext i
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, ofLp_toLp, cross_apply, Matrix.cons_val]
    linear_combination Real.sin s * Real.sin_sq_add_cos_sq s
  · dsimp only [Fin.mk_one, Fin.isValue, ofLp_toLp, cross_apply, Matrix.cons_val]
    ring
  · dsimp only [Fin.reduceFinMk, Fin.isValue, ofLp_toLp, cross_apply, Matrix.cons_val]
    linear_combination 2 * (Real.sin s ^ 2 + Real.cos s ^ 2 + 1) * Real.sin_sq_add_cos_sq s

private lemma norm_sq_cross_deriv_vivianiCurve (s : ℝ) :
    ‖toLp 2 (ofLp (deriv vivianiCurve s) ⨯₃ ofLp (deriv (deriv vivianiCurve) s))‖ ^ 2 =
      5 + 3 * Real.cos s ^ 2 := by
  rw [cross_deriv_vivianiCurve, norm_sq_toLp_vec3]
  linear_combination (1 + 2 * Real.cos s ^ 2) ^ 2 * Real.sin_sq_add_cos_sq s

/-- **Explicit Frenet torsion of Viviani's curve**:
$\tau_{\gamma_0}(s) = \dfrac{6 \cos s}{5 + 3 \cos^2 s}$ for every $s \in \mathbb{R}$. -/
@[simp, grind =]
theorem frenetTorsion_vivianiCurve (s : ℝ) :
    frenetTorsion vivianiCurve s = 6 * Real.cos s / (5 + 3 * Real.cos s ^ 2) := by
  have hreg := deriv_vivianiCurve_ne_zero s
  have hacc := curveNormalAccel_ne_zero_of_mem_sphere contDiff_vivianiCurve hreg
    vivianiCurve_mem_sphere
  rw [frenetTorsion_eq_inner_crossProduct_div contDiff_vivianiCurve.contDiffAt hreg hacc,
    norm_sq_cross_deriv_vivianiCurve, cross_deriv_vivianiCurve, deriv3_vivianiCurve,
    inner_toLp_vec3]
  congr 1
  linear_combination 8 * Real.cos s * (1 + Real.cos s ^ 2) * Real.sin_sq_add_cos_sq s

private noncomputable def vivianiTimeWarp (t : ℝ) : ℝ :=
  t + (1 / 2 : ℝ) * Real.sin t

private lemma contDiff_vivianiTimeWarp {n : WithTop ℕ∞} : ContDiff ℝ n vivianiTimeWarp :=
  contDiff_id.add (contDiff_const.mul Real.contDiff_sin)

private lemma hasDerivAt_vivianiTimeWarp (t : ℝ) :
    HasDerivAt vivianiTimeWarp (1 + (1 / 2 : ℝ) * Real.cos t) t :=
  (hasDerivAt_id' t).add ((Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ))

private lemma deriv_vivianiTimeWarp_pos (t : ℝ) : 0 < deriv vivianiTimeWarp t := by
  rw [(hasDerivAt_vivianiTimeWarp t).deriv]
  linarith [Real.neg_one_le_cos t]

/-- Smooth non-unit-speed $2\pi$-periodic reparametrization
$\tilde{\gamma}(t) = \gamma_0(t + \tfrac{1}{2}\sin t)$ of Viviani's spherical curve. -/
noncomputable def reparamVivianiCurve (t : ℝ) : ℝ³ :=
  vivianiCurve (t + (1 / 2 : ℝ) * Real.sin t)

/-- Definitional unfolding of `reparamVivianiCurve`. -/
lemma reparamVivianiCurve_def (t : ℝ) :
    reparamVivianiCurve t = vivianiCurve (t + (1 / 2 : ℝ) * Real.sin t) := by
  rfl

/-- The reparametrized Viviani curve `reparamVivianiCurve` is $C^n$ for every
$n$. -/
theorem contDiff_reparamVivianiCurve {n : WithTop ℕ∞} : ContDiff ℝ n reparamVivianiCurve :=
  contDiff_vivianiCurve.comp contDiff_vivianiTimeWarp

/-- The reparametrized Viviani curve is regular ($\tilde{\gamma}'(t) \neq 0$) at every parameter
$t \in \mathbb{R}$. -/
theorem deriv_reparamVivianiCurve_ne_zero (t : ℝ) : deriv reparamVivianiCurve t ≠ 0 := by
  have hcomp : reparamVivianiCurve = vivianiCurve ∘ vivianiTimeWarp := rfl
  rw [hcomp, deriv.scomp t
    ((contDiff_vivianiCurve (n := 1)).contDiffAt.differentiableAt one_ne_zero)
    ((contDiff_vivianiTimeWarp (n := 1)).contDiffAt.differentiableAt one_ne_zero)]
  exact smul_ne_zero (deriv_vivianiTimeWarp_pos t).ne' (deriv_vivianiCurve_ne_zero _)

/-- The reparametrized Viviani curve is periodic with period $2\pi$. -/
theorem periodic_reparamVivianiCurve : Function.Periodic reparamVivianiCurve (2 * Real.pi) :=
  fun t ↦ by
    have hshift : t + 2 * Real.pi + (1 / 2 : ℝ) * Real.sin (t + 2 * Real.pi) =
        (t + (1 / 2 : ℝ) * Real.sin t) + 2 * Real.pi := by
      rw [Real.sin_periodic t]
      ring
    rw [reparamVivianiCurve_def, reparamVivianiCurve_def, hshift, periodic_vivianiCurve]

/-- The reparametrized Viviani curve takes values in the unit sphere $\mathbb{S}^2$ at every
parameter $t \in \mathbb{R}$. -/
theorem reparamVivianiCurve_mem_sphere (t : ℝ) :
    reparamVivianiCurve t ∈ Metric.sphere (0 : ℝ³) 1 :=
  vivianiCurve_mem_sphere _

/-- Explicit Frenet torsion of `reparamVivianiCurve` at every parameter
$t \in \mathbb{R}$. -/
theorem frenetTorsion_reparamVivianiCurve (t : ℝ) :
    frenetTorsion reparamVivianiCurve t =
      6 * Real.cos (t + (1 / 2 : ℝ) * Real.sin t) /
        (5 + 3 * Real.cos (t + (1 / 2 : ℝ) * Real.sin t) ^ 2) := by
  have hcomp : reparamVivianiCurve = vivianiCurve ∘ vivianiTimeWarp := rfl
  have hreg := deriv_vivianiCurve_ne_zero (vivianiTimeWarp t)
  have hacc := curveNormalAccel_ne_zero_of_mem_sphere contDiff_vivianiCurve hreg
    vivianiCurve_mem_sphere
  rw [hcomp, frenetTorsion_comp_of_deriv_pos contDiff_vivianiCurve contDiff_vivianiTimeWarp
    hreg hacc (deriv_vivianiTimeWarp_pos t), frenetTorsion_vivianiCurve, vivianiTimeWarp]

private noncomputable def vivianiTorsionProfile (x : ℝ) : ℝ :=
  6 * Real.cos x / (5 + 3 * Real.cos x ^ 2)

private lemma continuous_vivianiTorsionProfile : Continuous vivianiTorsionProfile :=
  (continuous_const.mul Real.continuous_cos).div
    (continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2)))
    fun x ↦ by positivity

private lemma vivianiTorsionProfile_two_pi_sub (x : ℝ) :
    vivianiTorsionProfile (2 * Real.pi - x) = vivianiTorsionProfile x := by
  simp [vivianiTorsionProfile, Real.cos_two_pi_sub]

private lemma vivianiTorsionProfile_pi_sub (x : ℝ) :
    vivianiTorsionProfile (Real.pi - x) = -vivianiTorsionProfile x := by
  simp only [vivianiTorsionProfile, Real.cos_pi_sub]
  ring

private lemma vivianiTorsionProfile_sub_eq (x₁ x₂ : ℝ) :
    vivianiTorsionProfile x₁ - vivianiTorsionProfile x₂ =
      6 * (Real.cos x₁ - Real.cos x₂) * (5 - 3 * Real.cos x₁ * Real.cos x₂) /
        ((5 + 3 * Real.cos x₁ ^ 2) * (5 + 3 * Real.cos x₂ ^ 2)) := by
  dsimp only [vivianiTorsionProfile]
  have hd₁ : 5 + 3 * Real.cos x₁ ^ 2 ≠ 0 := by positivity
  have hd₂ : 5 + 3 * Real.cos x₂ ^ 2 ≠ 0 := by positivity
  field_simp [hd₁, hd₂]
  ring

/-- The unweighted torsion integral $\int_0^{2\pi} \tau_{\tilde{\gamma}}(t) \, dt$ of the smooth
regular $2\pi$-periodic spherical curve `reparamVivianiCurve` is strictly
negative. -/
theorem integral_frenetTorsion_reparamVivianiCurve_lt_zero :
    ∫ t in 0..(2 * Real.pi), frenetTorsion reparamVivianiCurve t < 0 := by
  let g := vivianiTorsionProfile
  let ϕ := vivianiTimeWarp
  let ψ : ℝ → ℝ := fun u ↦ u - (1 / 2 : ℝ) * Real.sin u
  have hg_cont : Continuous g := continuous_vivianiTorsionProfile
  have hϕ_cont : Continuous ϕ := (contDiff_vivianiTimeWarp (n := ∞)).continuous
  have hψ_cont : Continuous ψ :=
    continuous_id.sub (continuous_const.mul Real.continuous_sin)
  have hgϕ_cont : Continuous (fun t ↦ g (ϕ t)) := hg_cont.comp hϕ_cont
  have hτ_eq : frenetTorsion reparamVivianiCurve = fun t ↦ g (ϕ t) :=
    funext frenetTorsion_reparamVivianiCurve
  rw [hτ_eq]
  have hsplit1 : ∫ t in 0..(2 * Real.pi), g (ϕ t) =
      (∫ t in 0..Real.pi, g (ϕ t)) + ∫ t in Real.pi..(2 * Real.pi), g (ϕ t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hgϕ_cont.intervalIntegrable 0 Real.pi)
      (hgϕ_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hrefl1 : ∫ t in Real.pi..(2 * Real.pi), g (ϕ t) = ∫ u in 0..Real.pi, g (ϕ u) := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun x ↦ g (ϕ x)) (2 * Real.pi)
      (a := 0) (b := Real.pi)
    have hb : 2 * Real.pi - Real.pi = Real.pi := by ring
    rw [hb, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hϕ_symm : ϕ (2 * Real.pi - u) = 2 * Real.pi - ϕ u := by
      dsimp only [ϕ, vivianiTimeWarp]
      rw [Real.sin_two_pi_sub]
      ring
    rw [hϕ_symm]
    exact vivianiTorsionProfile_two_pi_sub (ϕ u)
  have hsplit2 : ∫ t in 0..Real.pi, g (ϕ t) =
      (∫ t in 0..(Real.pi / 2), g (ϕ t)) + ∫ t in (Real.pi / 2)..Real.pi, g (ϕ t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hgϕ_cont.intervalIntegrable 0 (Real.pi / 2))
      (hgϕ_cont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
  have hrefl2 : ∫ t in (Real.pi / 2)..Real.pi, g (ϕ t) =
      ∫ u in 0..(Real.pi / 2), -g (ψ u) := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun x ↦ g (ϕ x)) Real.pi
      (a := 0) (b := Real.pi / 2)
    have hb : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [hb, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hϕ_symm : ϕ (Real.pi - u) = Real.pi - ψ u := by
      dsimp only [ϕ, ψ, vivianiTimeWarp]
      rw [Real.sin_pi_sub]
      ring
    rw [hϕ_symm]
    exact vivianiTorsionProfile_pi_sub (ψ u)
  let F : ℝ → ℝ := fun u ↦ g (ψ u) - g (ϕ u)
  have hF_cont : Continuous F := (hg_cont.comp hψ_cont).sub hgϕ_cont
  have hcombine : (∫ u in 0..(Real.pi / 2), g (ϕ u)) + (∫ u in 0..(Real.pi / 2), -g (ψ u)) =
      -∫ u in 0..(Real.pi / 2), F u := by
    have hneg_cont : Continuous (fun u ↦ -g (ψ u)) := (hg_cont.comp hψ_cont).neg
    rw [← intervalIntegral.integral_add (hgϕ_cont.intervalIntegrable 0 (Real.pi / 2))
      (hneg_cont.intervalIntegrable 0 (Real.pi / 2)),
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [F]
    ring
  have hF_pos_factor : ∀ x₁ x₂ : ℝ, 0 < 5 - 3 * Real.cos x₁ * Real.cos x₂ := fun x₁ x₂ ↦ by
    nlinarith [Real.cos_sq_le_one x₁, Real.cos_sq_le_one x₂,
      sq_nonneg (Real.cos x₁ - Real.cos x₂)]
  have hF_nonneg : ∀ u ∈ Ioc 0 (Real.pi / 2), 0 ≤ F u := fun u hu ↦ by
    have hsin_nn : 0 ≤ Real.sin u :=
      Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (by linarith [hu.2, Real.pi_pos])
    have hψ_nn : 0 ≤ ψ u := by
      dsimp only [ψ]
      linarith [Real.sin_le hu.1.le, hsin_nn]
    have hψ_le_ϕ : ψ u ≤ ϕ u := by
      dsimp only [ψ, ϕ, vivianiTimeWarp]
      linarith
    have hϕ_le_pi : ϕ u ≤ Real.pi := by
      dsimp only [ϕ, vivianiTimeWarp]
      linarith [hu.2, Real.sin_le_one u, Real.two_le_pi]
    have hcos_le : Real.cos (ϕ u) ≤ Real.cos (ψ u) :=
      Real.strictAntiOn_cos.antitoneOn ⟨hψ_nn, hψ_le_ϕ.trans hϕ_le_pi⟩
        ⟨hψ_nn.trans hψ_le_ϕ, hϕ_le_pi⟩ hψ_le_ϕ
    dsimp only [F, g]
    rw [vivianiTorsionProfile_sub_eq]
    refine div_nonneg (mul_nonneg ?_ (hF_pos_factor (ψ u) (ϕ u)).le) (by positivity)
    linarith
  have hF_strict : 0 < F (Real.pi / 2) := by
    have hψ_mem : ψ (Real.pi / 2) ∈ Icc 0 Real.pi := by
      dsimp only [ψ]
      rw [Real.sin_pi_div_two]
      exact ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    have hϕ_mem : ϕ (Real.pi / 2) ∈ Icc 0 Real.pi := by
      dsimp only [ϕ, vivianiTimeWarp]
      rw [Real.sin_pi_div_two]
      exact ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    have hlt : ψ (Real.pi / 2) < ϕ (Real.pi / 2) := by
      dsimp only [ψ, ϕ, vivianiTimeWarp]
      rw [Real.sin_pi_div_two]
      linarith
    have hcos_lt : Real.cos (ϕ (Real.pi / 2)) < Real.cos (ψ (Real.pi / 2)) :=
      Real.strictAntiOn_cos hψ_mem hϕ_mem hlt
    dsimp only [F, g]
    rw [vivianiTorsionProfile_sub_eq]
    refine div_pos (mul_pos ?_ (hF_pos_factor _ _)) (by positivity)
    linarith
  have hint_pos : 0 < ∫ u in 0..(Real.pi / 2), F u :=
    intervalIntegral.integral_pos Real.pi_div_two_pos hF_cont.continuousOn hF_nonneg
      ⟨Real.pi / 2, right_mem_Icc.mpr Real.pi_div_two_pos.le, hF_strict⟩
  rw [hsplit1, hrefl1, hsplit2, hrefl2, hcombine]
  linarith

/-- The unweighted torsion integral $\int_0^{2\pi} \tau_{\tilde{\gamma}}(t) \, dt$ of
`reparamVivianiCurve` is nonzero. -/
theorem integral_frenetTorsion_reparamVivianiCurve_ne_zero :
    ∫ t in 0..(2 * Real.pi), frenetTorsion reparamVivianiCurve t ≠ 0 :=
  integral_frenetTorsion_reparamVivianiCurve_lt_zero.ne

/-- **Counterexample to unweighted Theorem 1.1** (existence of a
smooth regular closed spherical curve with nonzero unweighted torsion integral): there exist a
smooth everywhere-regular curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ and a period $\ell > 0$
such that $\gamma$ is $\ell$-periodic, takes values in $\mathbb{S}^2$, and satisfies
$\int_0^\ell \tau_\gamma(t) \, dt \neq 0$. -/
theorem exists_regular_closed_spherical_curve_integral_frenetTorsion_ne_zero :
    ∃ (γ : ℝ → ℝ³) (ℓ : ℝ),
      0 < ℓ ∧ ContDiff ℝ ∞ γ ∧ (∀ t, deriv γ t ≠ 0) ∧ Function.Periodic γ ℓ ∧
        (∀ t, γ t ∈ Metric.sphere (0 : ℝ³) 1) ∧
        ∫ t in 0..ℓ, frenetTorsion γ t ≠ 0 :=
  ⟨reparamVivianiCurve, 2 * Real.pi, Real.two_pi_pos, contDiff_reparamVivianiCurve,
    deriv_reparamVivianiCurve_ne_zero, periodic_reparamVivianiCurve,
    reparamVivianiCurve_mem_sphere, integral_frenetTorsion_reparamVivianiCurve_ne_zero⟩

end ReparametrizationAndViviani

end Papers.arxiv_2308_12684
