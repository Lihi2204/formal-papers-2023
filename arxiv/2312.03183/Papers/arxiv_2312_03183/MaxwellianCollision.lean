module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Takata, Aoto Takahashi, "Note on
   the summational invariant and corresponding local Maxwellian for the Enskog equation",
   arXiv:2312.03183, https://arxiv.org/abs/2312.03183, DOI: https://doi.org/10.3934/krm.2023040.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2312_03183.SummationalRigidity

import PaperLib.Analysis.PDE.OrnsteinUhlenbeck.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local Maxwellian Moments and Enskog Collision Integral Reduction

This module formalizes the local Maxwellian distribution, its mass-density and first-moment
Gaussian integrals, the Lagrange multiplier correspondence, and the exact reduction of the Enskog
collision integral $J(f_e)$ in Section 4 (`\label{sec:LM}`, lines 386–491) of Shigeru Takata and
Aoto Takahashi, *Note on the summational invariant and corresponding local Maxwellian for the
Enskog equation* (`arXiv:2312.03183`, `Note20231128.tex`).

## Main declarations

* `rigidFlowVel`, `localMaxwellian`, `massDensity_localMaxwellian`,
  `integral_inner_sub_localMaxwellian`: rigid-body flow velocity (`\eqref{eq:velocity}`), local
  Maxwellian distribution $f_e$ (`\eqref{eq:Max}`), mass-density normalization, and first moment.
* `maxwellianBeta`, `maxwellianMu`, `maxwellianLambda`, `maxwellianGamma`,
  `log_localMaxwellian_eq_affineQuadInvariant`: Lagrange multipliers (`\eqref{eq:Lag}`).
* `norm_sq_postVel_shift_eq`, `localMaxwellian_mul_postVel_eq`, `enskogLoss_eq_neg_alpha_integral`,
  `enskogCollision_localMaxwellian`: Maxwellian product conservation and collision integral
  reduction (`\eqref{eq:20}`, `\eqref{eq:RHS}`, `\eqref{eq:Jfe}`).
* `gradVec`: Riesz gradient vector associated with a continuous linear functional on `Vec3`.

## Source correspondence

* `Note20231128.tex` (`arXiv:2312.03183`):
  - `\label{eq:LocalMax}`, `\label{eq:Lag}`
    (lines 386–411): `rigidFlowVel`, `localMaxwellian`, `maxwellianBeta`, `maxwellianMu`,
    `maxwellianLambda`, `maxwellianGamma`, `log_localMaxwellian_eq_affineQuadInvariant`.
  - `\label{eq:RHS}`, `\label{eq:Jfe}` (lines 420–491):
    `norm_sq_postVel_shift_eq`, `localMaxwellian_mul_postVel_eq`,
    `enskogLoss_eq_neg_alpha_integral`, `enskogCollision_localMaxwellian`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2312_03183

/-! ### 1. Local Maxwellian, rigid-body flow, moments, and Lagrange multipliers -/

/-- Rigid-body macroscopic flow velocity $\bm{v}(\bm{X}) = \bm{u} + \bm{X} \times \bm{\omega}$
(`\eqref{eq:velocity}`). -/
def rigidFlowVel (u ω X : Vec3) : Vec3 :=
  u + crossVec X ω

/-- Definitional unfolding of `rigidFlowVel`. -/
theorem rigidFlowVel_def (u ω X : Vec3) :
    rigidFlowVel u ω X = u + crossVec X ω := by rfl

/-- Local Maxwellian velocity distribution
$f_e(\bm{X}, \bm{\xi}) = \frac{\rho}{(2\pi R T)^{3/2}}
\exp\left(-\frac{\|\bm{\xi} - \bm{v}\|^2}{2 R T}\right)$ (`\eqref{eq:Max}`). -/
def localMaxwellian (ρ R T : ℝ) (v ξ : Vec3) : ℝ :=
  (ρ / (2 * Real.pi * R * T) ^ ((3 : ℝ) / 2)) * Real.exp (-‖ξ - v‖ ^ 2 / (2 * R * T))

/-- Definitional unfolding of `localMaxwellian`. -/
theorem localMaxwellian_def (ρ R T : ℝ) (v ξ : Vec3) :
    localMaxwellian ρ R T v ξ =
      (ρ / (2 * Real.pi * R * T) ^ ((3 : ℝ) / 2)) *
        Real.exp (-‖ξ - v‖ ^ 2 / (2 * R * T)) := by rfl

/-- Strict positivity of the local Maxwellian for $\rho > 0$, $R > 0$, $T > 0$. -/
theorem localMaxwellian_pos {ρ R T : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hT : 0 < T) (v ξ : Vec3) :
    0 < localMaxwellian ρ R T v ξ := by
  rw [localMaxwellian_def]
  have hbase : 0 < 2 * Real.pi * R * T := by positivity
  positivity

/-- Velocity-space integrability of `localMaxwellian` for all $\rho \in \mathbb{R}$ when $R, T > 0$.
-/
theorem integrable_localMaxwellian (ρ : ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (v : Vec3) :
    Integrable (localMaxwellian ρ R T v) := by
  have ha : 0 < 1 / (2 * R * T) := by positivity
  have hfun : localMaxwellian ρ R T v =
      fun ξ : Vec3 ↦ (ρ / (2 * Real.pi * R * T) ^ ((3 : ℝ) / 2)) *
        Real.exp (-(1 / (2 * R * T)) * ‖ξ - v‖ ^ 2) := by
    ext ξ; rw [localMaxwellian_def]; congr 2; ring
  rw [hfun]
  exact ((TauCeti.PDE.integrable_exp_neg_mul_norm_sq (N := 3) ha).comp_sub_right v).const_mul _

/-- Total velocity integral of `localMaxwellian ρ R T v` equals $\rho$ for all $\rho \in \mathbb{R}$
when $R, T > 0$. -/
theorem integral_localMaxwellian (ρ : ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (v : Vec3) :
    ∫ ξ : Vec3, localMaxwellian ρ R T v ξ = ρ := by
  set a : ℝ := 1 / (2 * R * T)
  have ha : 0 < a := by positivity
  have h2πRT : 0 < 2 * Real.pi * R * T := by positivity
  have hfun : localMaxwellian ρ R T v =
      fun ξ : Vec3 ↦ (ρ / (2 * Real.pi * R * T) ^ ((3 : ℝ) / 2)) *
        Real.exp (-a * ‖ξ - v‖ ^ 2) := by
    ext ξ; rw [localMaxwellian_def]; congr 2; dsimp [a]; ring
  rw [hfun, integral_const_mul,
    integral_sub_right_eq_self (fun c : Vec3 ↦ Real.exp (-a * ‖c‖ ^ 2)) v,
    TauCeti.PDE.integral_exp_neg_mul_norm_sq ha]
  have hπa : Real.pi / a = 2 * Real.pi * R * T := by dsimp [a]; field_simp
  rw [hπa]
  exact div_mul_cancel₀ ρ (Real.rpow_pos_of_pos h2πRT _).ne'

/-- Macroscopic mass density (`\eqref{eq:density}`) of `localMaxwellian` recovers $\rho(\bm{X})$ at
every point $\bm{X} \in \mathbb{R}^3$ without requiring $\rho(\bm{X}) > 0$. -/
theorem massDensity_localMaxwellian (ρ_fn : Vec3 → ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (v : Vec3 → Vec3) (X : Vec3) :
    massDensity (fun Y ξ ↦ localMaxwellian (ρ_fn Y) R T (v Y) ξ) X = ρ_fn X := by
  rw [massDensity_def]
  exact integral_localMaxwellian (ρ_fn X) hR hT (v X)

private lemma one_add_norm_sq_mul_exp_le {a : ℝ} (ha : 0 < a) (c : Vec3) :
    (1 + ‖c‖ ^ 2) * Real.exp (-a * ‖c‖ ^ 2) ≤
      (1 + 2 / a) * Real.exp (-(a / 2) * ‖c‖ ^ 2) := by
  have hexp_ge1 : 1 ≤ Real.exp ((a / 2) * ‖c‖ ^ 2) := Real.one_le_exp (by positivity)
  have hexp_lin : (a / 2) * ‖c‖ ^ 2 ≤ Real.exp ((a / 2) * ‖c‖ ^ 2) := by
    linarith [Real.add_one_le_exp ((a / 2) * ‖c‖ ^ 2)]
  have hsq_le : ‖c‖ ^ 2 ≤ (2 / a) * Real.exp ((a / 2) * ‖c‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hexp_lin (by positivity : 0 ≤ 2 / a)
    have hcancel : (2 / a) * ((a / 2) * ‖c‖ ^ 2) = ‖c‖ ^ 2 := by field_simp
    rwa [hcancel] at hmul
  have hmul := mul_le_mul_of_nonneg_right
    (show 1 + ‖c‖ ^ 2 ≤ (1 + 2 / a) * Real.exp ((a / 2) * ‖c‖ ^ 2) by linarith)
    (Real.exp_pos (-a * ‖c‖ ^ 2)).le
  calc (1 + ‖c‖ ^ 2) * Real.exp (-a * ‖c‖ ^ 2)
      ≤ (1 + 2 / a) * Real.exp ((a / 2) * ‖c‖ ^ 2) * Real.exp (-a * ‖c‖ ^ 2) := hmul
    _ = (1 + 2 / a) * Real.exp (-(a / 2) * ‖c‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Velocity-space integrability of the centred first moment
$\bm{\xi} \mapsto \langle \bm{\xi} - \bm{v}, \bm{w}\rangle f_e(\bm{\xi})$. -/
theorem integrable_inner_sub_localMaxwellian (ρ : ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (v w : Vec3) :
    Integrable (fun ξ : Vec3 ↦ ⟪ξ - v, w⟫ * localMaxwellian ρ R T v ξ) := by
  set a : ℝ := 1 / (2 * R * T)
  have ha : 0 < a := by positivity
  set C₀ : ℝ := |ρ / (2 * Real.pi * R * T) ^ ((3 : ℝ) / 2)| * ‖w‖ * (1 + 2 / a)
  have hdom_int : Integrable (fun ξ : Vec3 ↦ C₀ * Real.exp (-(a / 2) * ‖ξ - v‖ ^ 2)) :=
    ((TauCeti.PDE.integrable_exp_neg_mul_norm_sq (N := 3)
      (by positivity : 0 < a / 2)).comp_sub_right v).const_mul C₀
  have hcont : Continuous (fun ξ : Vec3 ↦ ⟪ξ - v, w⟫ * localMaxwellian ρ R T v ξ) := by
    have hc1 : Continuous (fun ξ : Vec3 ↦ ⟪ξ - v, w⟫) :=
      (continuous_id.sub continuous_const).inner continuous_const
    have hc2 : Continuous (localMaxwellian ρ R T v) := by unfold localMaxwellian; fun_prop
    exact hc1.mul hc2
  refine hdom_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, localMaxwellian_def, abs_mul, Real.abs_exp]
  have h1 : |⟪ξ - v, w⟫| ≤ ‖w‖ * (1 + ‖ξ - v‖ ^ 2) := by
    have hcs := abs_real_inner_le_norm (ξ - v) w
    have hn : ‖ξ - v‖ ≤ 1 + ‖ξ - v‖ ^ 2 := by
      nlinarith [norm_nonneg (ξ - v), sq_nonneg (‖ξ - v‖ - 1)]
    nlinarith [norm_nonneg w]
  have hexp_eq : Real.exp (-‖ξ - v‖ ^ 2 / (2 * R * T)) = Real.exp (-a * ‖ξ - v‖ ^ 2) := by
    congr 1; dsimp [a]; ring
  rw [hexp_eq]
  have hbound := one_add_norm_sq_mul_exp_le ha (ξ - v)
  calc |⟪ξ - v, w⟫| * (|ρ / (2 * Real.pi * R * T) ^ ((3 : ℝ) / 2)| * Real.exp (-a * ‖ξ - v‖ ^ 2))
      ≤ (‖w‖ * (1 + ‖ξ - v‖ ^ 2)) *
          (|ρ / (2 * Real.pi * R * T) ^ ((3 : ℝ) / 2)| * Real.exp (-a * ‖ξ - v‖ ^ 2)) := by gcongr
    _ = |ρ / (2 * Real.pi * R * T) ^ ((3 : ℝ) / 2)| * ‖w‖ *
          ((1 + ‖ξ - v‖ ^ 2) * Real.exp (-a * ‖ξ - v‖ ^ 2)) := by ring
    _ ≤ |ρ / (2 * Real.pi * R * T) ^ ((3 : ℝ) / 2)| * ‖w‖ *
          ((1 + 2 / a) * Real.exp (-(a / 2) * ‖ξ - v‖ ^ 2)) := by gcongr
    _ = C₀ * Real.exp (-(a / 2) * ‖ξ - v‖ ^ 2) := by dsimp [C₀]; ring

private def negIsoVec3 : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toLinearEquiv :=
    { toFun := fun x ↦ -x
      map_add' := neg_add
      map_smul' := fun r x ↦ (smul_neg r x).symm
      invFun := fun x ↦ -x
      left_inv := neg_neg
      right_inv := neg_neg }
  norm_map' := norm_neg

/-- Centred first velocity moment of `localMaxwellian` vanishes identically:
$\int_{\mathbb{R}^3} \langle \bm{\xi} - \bm{v}, \bm{w}\rangle f_e(\bm{\xi})\,d\bm{\xi} = 0$. -/
theorem integral_inner_sub_localMaxwellian (ρ R T : ℝ) (v w : Vec3) :
    ∫ ξ : Vec3, ⟪ξ - v, w⟫ * localMaxwellian ρ R T v ξ = 0 := by
  set K : Vec3 → ℝ := fun c ↦
    ⟪c, w⟫ * ((ρ / (2 * Real.pi * R * T) ^ ((3 : ℝ) / 2)) * Real.exp (-‖c‖ ^ 2 / (2 * R * T)))
  have hshift : (fun ξ : Vec3 ↦ ⟪ξ - v, w⟫ * localMaxwellian ρ R T v ξ) = fun ξ ↦ K (ξ - v) := rfl
  rw [hshift, integral_sub_right_eq_self K v]
  have hneg_eq : ∫ c : Vec3, K (negIsoVec3 c) = ∫ c : Vec3, K c :=
    negIsoVec3.measurePreserving.integral_comp negIsoVec3.toHomeomorph.measurableEmbedding K
  have hodd : (fun c : Vec3 ↦ K (negIsoVec3 c)) = fun c ↦ -K c := by
    ext c; dsimp [K, negIsoVec3]; rw [inner_neg_left, norm_neg]; ring
  rw [hodd, integral_neg] at hneg_eq
  linarith

/-- Scalar Lagrange multiplier $\beta = \ln\frac{\rho}{(2\pi R T)^{3/2}} - \frac{\|\bm{v}\|^2}{2RT}$
(`\eqref{eq:Lag}`). -/
def maxwellianBeta (ρ R T : ℝ) (v : Vec3) : ℝ :=
  Real.log (ρ / (2 * Real.pi * R * T) ^ ((3 : ℝ) / 2)) - ‖v‖ ^ 2 / (2 * R * T)

/-- Energy Lagrange multiplier $\mu = -\frac{1}{2RT}$ (`\eqref{eq:Lag}`). -/
def maxwellianMu (R T : ℝ) : ℝ := -1 / (2 * R * T)

/-- Linear momentum Lagrange multiplier $\bm{\lambda} = \frac{\bm{u}}{RT}$ (`\eqref{eq:Lag}`). -/
def maxwellianLambda (R T : ℝ) (u : Vec3) : Vec3 := (1 / (R * T)) • u

/-- Angular momentum Lagrange multiplier $\bm{\gamma} = -\frac{\bm{\omega}}{RT}$
(`\eqref{eq:Lag}`). -/
def maxwellianGamma (R T : ℝ) (ω : Vec3) : Vec3 := -(1 / (R * T)) • ω

theorem maxwellianBeta_def (ρ R T : ℝ) (v : Vec3) :
    maxwellianBeta ρ R T v =
      Real.log (ρ / (2 * Real.pi * R * T) ^ ((3 : ℝ) / 2)) - ‖v‖ ^ 2 / (2 * R * T) := by rfl

theorem maxwellianMu_def (R T : ℝ) : maxwellianMu R T = -1 / (2 * R * T) := by rfl

theorem maxwellianLambda_def (R T : ℝ) (u : Vec3) :
    maxwellianLambda R T u = (1 / (R * T)) • u := by rfl

theorem maxwellianGamma_def (R T : ℝ) (ω : Vec3) :
    maxwellianGamma R T ω = -(1 / (R * T)) • ω := by rfl

/-- Exact logarithmic correspondence (`\eqref{eq:Lag}`, lines 401–407) between the rigid-flow local
Maxwellian (`\eqref{eq:Max}`–`\eqref{eq:velocity}`) and `affineQuadInvariant` (`\eqref{eq:sum}`).
-/
theorem log_localMaxwellian_eq_affineQuadInvariant {ρ : Vec3 → ℝ} {R T : ℝ}
    {u ω X : Vec3} (hρ : 0 < ρ X) (hR : 0 < R) (hT : 0 < T) (ξ : Vec3) :
    Real.log (localMaxwellian (ρ X) R T (rigidFlowVel u ω X) ξ) =
      affineQuadInvariant (maxwellianLambda R T u) (maxwellianGamma R T ω)
        (maxwellianMu R T) (fun Y ↦ maxwellianBeta (ρ Y) R T (rigidFlowVel u ω Y)) X ξ := by
  have h2πRT : 0 < 2 * Real.pi * R * T := by positivity
  have hcoef_pos : 0 < ρ X / (2 * Real.pi * R * T) ^ ((3 : ℝ) / 2) := by positivity
  rw [localMaxwellian_def, Real.log_mul hcoef_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
    affineQuadInvariant_def, maxwellianLambda_def, maxwellianGamma_def, maxwellianMu_def,
    maxwellianBeta_def]
  have hvec : (1 / (R * T)) • u - crossVec X (-(1 / (R * T)) • ω) =
      (1 / (R * T)) • rigidFlowVel u ω X := by
    apply vec3_ext <;> simp [rigidFlowVel_def] <;> ring
  rw [hvec, inner_smul_left, conj_trivial]
  have hnorm : ‖ξ - rigidFlowVel u ω X‖ ^ 2 =
      ‖ξ‖ ^ 2 - 2 * ⟪rigidFlowVel u ω X, ξ⟫ + ‖rigidFlowVel u ω X‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [hnorm]
  have hRT_ne : R * T ≠ 0 := (mul_pos hR hT).ne'
  field_simp [hRT_ne]
  ring

/-! ### 2. Collision integral reduction (`\eqref{eq:RHS}`–`\eqref{eq:Jfe}`) -/

/-- Rigid-body velocity fields satisfy the chord orthogonality condition `\eqref{eq:app}` along
every direction $\bm{\alpha} \in S^2$. -/
theorem rigidFlowVel_chord (u ω X : Vec3) (σ : ℝ) (α : Metric.sphere (0 : Vec3) 1) :
    ⟪rigidFlowVel u ω (X + σ • α.1) - rigidFlowVel u ω X, α.1⟫ = 0 := by
  have hdiff : rigidFlowVel u ω (X + σ • α.1) - rigidFlowVel u ω X = σ • crossVec α.1 ω := by
    rw [rigidFlowVel_def, rigidFlowVel_def, crossVec_add_left, crossVec_smul_left]; abel
  rw [hdiff, inner_smul_left, real_inner_comm α.1 (crossVec α.1 ω), inner_self_crossVec,
    conj_trivial, mul_zero]

/-- Shifted kinetic energy conservation across a contact chord (`\eqref{eq:20}`, lines 435–444)
under the chord orthogonality condition $\langle \bm{v}_+ - \bm{v}_X, \bm{\alpha}\rangle = 0$. -/
theorem norm_sq_postVel_shift_eq (α : Metric.sphere (0 : Vec3) 1)
    {v_plus v_X : Vec3} (hchord : ⟪v_plus - v_X, α.1⟫ = 0) (ξ ξ_star : Vec3) :
    ‖postVelStar α.1 ξ ξ_star - v_plus‖ ^ 2 + ‖postVel α.1 ξ ξ_star - v_X‖ ^ 2 =
      ‖ξ_star - v_plus‖ ^ 2 + ‖ξ - v_X‖ ^ 2 := by
  have hα : ‖α.1‖ = 1 := mem_sphere_zero_iff_norm.mp α.2
  have hp : postVel α.1 ξ ξ_star - v_X = postVel α.1 (ξ - v_X) (ξ_star - v_X) := by
    rw [postVel_def, postVel_def, sub_sub_sub_cancel_right]; abel
  have hps : postVelStar α.1 ξ ξ_star - v_X = postVelStar α.1 (ξ - v_X) (ξ_star - v_X) := by
    rw [postVelStar_def, postVelStar_def, sub_sub_sub_cancel_right]; abel
  have henergy := norm_sq_postVel_add_norm_sq_postVelStar hα (ξ - v_X) (ξ_star - v_X)
  rw [← hp, ← hps] at henergy
  set Δv : Vec3 := v_plus - v_X
  have hsub1 : postVelStar α.1 ξ ξ_star - v_plus = (postVelStar α.1 ξ ξ_star - v_X) - Δv := by
    dsimp [Δv]; abel
  have hsub2 : ξ_star - v_plus = (ξ_star - v_X) - Δv := by
    dsimp [Δv]; abel
  have hjump : ⟪postVelStar α.1 ξ ξ_star - v_X, Δv⟫ = ⟪ξ_star - v_X, Δv⟫ := by
    have hdiff : (postVelStar α.1 ξ ξ_star - v_X) - (ξ_star - v_X) =
        -(relVelAlpha α.1 ξ ξ_star • α.1) := by
      rw [postVelStar_def, ← relVelAlpha_def]; abel
    have h0 : ⟪(postVelStar α.1 ξ ξ_star - v_X) - (ξ_star - v_X), Δv⟫ = 0 := by
      rw [hdiff, inner_neg_left, inner_smul_left, real_inner_comm Δv α.1, hchord,
        conj_trivial, mul_zero, neg_zero]
    rw [inner_sub_left] at h0
    linarith
  rw [hsub1, hsub2, norm_sub_sq_real (postVelStar α.1 ξ ξ_star - v_X) Δv,
    norm_sub_sq_real (ξ_star - v_X) Δv, hjump]
  linarith

/-- Pre/post-collisional local Maxwellian product identity (Eq. (20a), line 431) under the chord
condition $\langle \bm{v}_+ - \bm{v}_X, \bm{\alpha}\rangle = 0$. -/
theorem localMaxwellian_mul_postVel_eq (ρ_plus ρ_X R T : ℝ) (α : Metric.sphere (0 : Vec3) 1)
    {v_plus v_X : Vec3} (hchord : ⟪v_plus - v_X, α.1⟫ = 0) (ξ ξ_star : Vec3) :
    localMaxwellian ρ_plus R T v_plus (postVelStar α.1 ξ ξ_star) *
        localMaxwellian ρ_X R T v_X (postVel α.1 ξ ξ_star) =
      localMaxwellian ρ_plus R T v_plus ξ_star * localMaxwellian ρ_X R T v_X ξ := by
  simp only [localMaxwellian_def]
  have hexp :
      Real.exp (-‖postVelStar α.1 ξ ξ_star - v_plus‖ ^ 2 / (2 * R * T)) *
          Real.exp (-‖postVel α.1 ξ ξ_star - v_X‖ ^ 2 / (2 * R * T)) =
        Real.exp (-‖ξ_star - v_plus‖ ^ 2 / (2 * R * T)) *
          Real.exp (-‖ξ - v_X‖ ^ 2 / (2 * R * T)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hsq := norm_sq_postVel_shift_eq α hchord ξ ξ_star
    calc -‖postVelStar α.1 ξ ξ_star - v_plus‖ ^ 2 / (2 * R * T) +
            -‖postVel α.1 ξ ξ_star - v_X‖ ^ 2 / (2 * R * T)
        = -(‖postVelStar α.1 ξ ξ_star - v_plus‖ ^ 2 +
            ‖postVel α.1 ξ ξ_star - v_X‖ ^ 2) / (2 * R * T) := by ring
      _ = -(‖ξ_star - v_plus‖ ^ 2 + ‖ξ - v_X‖ ^ 2) / (2 * R * T) := by rw [hsq]
      _ = -‖ξ_star - v_plus‖ ^ 2 / (2 * R * T) + -‖ξ - v_X‖ ^ 2 / (2 * R * T) := by ring
  set c₁ := ρ_plus / (2 * Real.pi * R * T) ^ ((3 : ℝ) / 2)
  set c₂ := ρ_X / (2 * Real.pi * R * T) ^ ((3 : ℝ) / 2)
  calc c₁ * Real.exp (-‖postVelStar α.1 ξ ξ_star - v_plus‖ ^ 2 / (2 * R * T)) *
          (c₂ * Real.exp (-‖postVel α.1 ξ ξ_star - v_X‖ ^ 2 / (2 * R * T)))
      = c₁ * c₂ * (Real.exp (-‖postVelStar α.1 ξ ξ_star - v_plus‖ ^ 2 / (2 * R * T)) *
          Real.exp (-‖postVel α.1 ξ ξ_star - v_X‖ ^ 2 / (2 * R * T))) := by ring
    _ = c₁ * c₂ * (Real.exp (-‖ξ_star - v_plus‖ ^ 2 / (2 * R * T)) *
          Real.exp (-‖ξ - v_X‖ ^ 2 / (2 * R * T))) := by rw [hexp]
    _ = c₁ * Real.exp (-‖ξ_star - v_plus‖ ^ 2 / (2 * R * T)) *
          (c₂ * Real.exp (-‖ξ - v_X‖ ^ 2 / (2 * R * T))) := by ring

/-- Antipodal transformation $\bm{\alpha} \mapsto -\bm{\alpha}$ of the Enskog loss collision
integral $J^L(f)$ (Eq. (21), line 451). -/
theorem enskogLoss_eq_neg_alpha_integral (σ m : ℝ) (g : Vec3 → Vec3 → ℝ)
    (f : Vec3 → Vec3 → ℝ) (X ξ : Vec3) :
    enskogLoss σ m g f X ξ =
      -(σ ^ 2 / m) * ∫ ξ_star : Vec3, ∫ α : Metric.sphere (0 : Vec3) 1,
        g (X + σ • α.1) X * f (X + σ • α.1) ξ_star * f X ξ *
          relVelAlpha α.1 ξ ξ_star * heaviside (-relVelAlpha α.1 ξ ξ_star) ∂sphereMeasure := by
  rw [enskogLoss_def]
  have hinner : ∀ ξ_star : Vec3,
      (∫ α : Metric.sphere (0 : Vec3) 1,
        g (X - σ • α.1) X * f (X - σ • α.1) ξ_star * f X ξ *
          relVelAlpha α.1 ξ ξ_star * heaviside (relVelAlpha α.1 ξ ξ_star) ∂sphereMeasure) =
      -(∫ α : Metric.sphere (0 : Vec3) 1,
        g (X + σ • α.1) X * f (X + σ • α.1) ξ_star * f X ξ *
          relVelAlpha α.1 ξ ξ_star * heaviside (-relVelAlpha α.1 ξ ξ_star) ∂sphereMeasure) := by
    intro ξ_star
    rw [← integral_sphereMeasure_neg (fun a : Vec3 ↦
      g (X - σ • a) X * f (X - σ • a) ξ_star * f X ξ *
        relVelAlpha a ξ ξ_star * heaviside (relVelAlpha a ξ ξ_star))]
    have hfun : (fun α : Metric.sphere (0 : Vec3) 1 ↦
        g (X - σ • (-α.1)) X * f (X - σ • (-α.1)) ξ_star * f X ξ *
          relVelAlpha (-α.1) ξ ξ_star * heaviside (relVelAlpha (-α.1) ξ ξ_star)) =
        fun α ↦ -(g (X + σ • α.1) X * f (X + σ • α.1) ξ_star * f X ξ *
          relVelAlpha α.1 ξ ξ_star * heaviside (-relVelAlpha α.1 ξ ξ_star)) := by
      ext α; rw [smul_neg, sub_neg_eq_add, relVelAlpha_neg]; ring
    rw [hfun, integral_neg]
  simp_rw [hinner]
  rw [integral_neg]
  ring

private lemma measurable_heaviside : Measurable heaviside := by
  have h : heaviside = (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; rw [heaviside_def, indicator]; rfl
  rw [h]
  exact measurable_const.indicator measurableSet_Ici

private lemma integrable_weighted_kernel {B_ξ : Vec3 → ℝ} (hB : Integrable B_ξ volume)
    {h_α : Metric.sphere (0 : Vec3) 1 → ℝ} (hh : Integrable h_α sphereMeasure)
    {K : Vec3 × Metric.sphere (0 : Vec3) 1 → ℝ} (hK_meas : Measurable K)
    (hK_le : ∀ ξ_star α, |K (ξ_star, α)| ≤ B_ξ ξ_star) :
    Integrable (fun p : Vec3 × Metric.sphere (0 : Vec3) 1 ↦ h_α p.2 * K p)
      (volume.prod sphereMeasure) ∧
    (∀ ξ_star : Vec3, Integrable (fun α ↦ h_α α * K (ξ_star, α)) sphereMeasure) := by
  refine ⟨?_, fun ξ_star ↦ ?_⟩
  · refine (hB.mul_prod hh.norm).mono'
      (hh.aestronglyMeasurable.comp_snd.mul hK_meas.aestronglyMeasurable)
      (ae_of_all _ fun ⟨ξ_star, α⟩ ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK_le ξ_star α) (abs_nonneg _)
  · refine (hh.norm.const_mul (B_ξ ξ_star)).mono'
      (hh.aestronglyMeasurable.mul
        (hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (ae_of_all _ fun α ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK_le ξ_star α) (abs_nonneg _)

/-- Exact evaluation of the Enskog collision operator on a local Maxwellian satisfying the chord
condition `\eqref{eq:app}` (`\eqref{eq:RHS}` and `\eqref{eq:Jfe}`, lines 423–491 and Appendix A
line 1045). -/
theorem enskogCollision_localMaxwellian (σ m : ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (g : Vec3 → Vec3 → ℝ) (ρ : Vec3 → ℝ) (v : Vec3 → Vec3) (X ξ : Vec3)
    (hchord : ∀ α : Metric.sphere (0 : Vec3) 1, ⟪v (X + σ • α.1) - v X, α.1⟫ = 0)
    (hv_cont : Continuous (fun α : Metric.sphere (0 : Vec3) 1 ↦ v (X + σ • α.1)))
    (hgρ_int : Integrable (fun α : Metric.sphere (0 : Vec3) 1 ↦
      g (X + σ • α.1) X * ρ (X + σ • α.1)) sphereMeasure) :
    enskogCollision σ m g (fun Y u ↦ localMaxwellian (ρ Y) R T (v Y) u) X ξ =
      -(σ ^ 2 / m) * localMaxwellian (ρ X) R T (v X) ξ *
        ⟪ξ - v X, ∫ α : Metric.sphere (0 : Vec3) 1,
          (g (X + σ • α.1) X * ρ (X + σ • α.1)) • α.1 ∂sphereMeasure⟫ := by
  set f_e : Vec3 → Vec3 → ℝ := fun Y u ↦ localMaxwellian (ρ Y) R T (v Y) u
  set Z : ℝ := (2 * Real.pi * R * T) ^ ((3 : ℝ) / 2)
  set a : ℝ := 1 / (2 * R * T)
  have ha : 0 < a := by positivity
  set h_α : Metric.sphere (0 : Vec3) 1 → ℝ := fun α ↦ g (X + σ • α.1) X * ρ (X + σ • α.1)
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hv_cont.continuousOn : ContinuousOn (fun α : Metric.sphere (0 : Vec3) 1 ↦ v (X + σ • α.1))
      univ)
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hv_bound : ∀ α : Metric.sphere (0 : Vec3) 1, ‖v (X + σ • α.1)‖ ≤ M := fun α ↦
    (hM₀ α (mem_univ α)).trans (le_max_left _ _)
  set C_k : ℝ := |Z⁻¹ * f_e X ξ| * Real.exp (a * M ^ 2)
  set B_ξ : Vec3 → ℝ := fun ξ_star ↦
    C_k * (‖ξ_star‖ + ‖ξ‖) * Real.exp (-(a / 2) * ‖ξ_star‖ ^ 2)
  have hB_int : Integrable B_ξ volume := by
    set C₁ : ℝ := C_k * (1 + ‖ξ‖) * (1 + 2 / (a / 2))
    have hdom : Integrable (fun ξ_star : Vec3 ↦ C₁ * Real.exp (-(a / 4) * ‖ξ_star‖ ^ 2)) :=
      (TauCeti.PDE.integrable_exp_neg_mul_norm_sq (N := 3) (by positivity : 0 < a / 4)).const_mul C₁
    have hB_cont : Continuous B_ξ := by dsimp [B_ξ]; fun_prop
    refine hdom.mono' hB_cont.aestronglyMeasurable (ae_of_all _ fun ξ_star ↦ ?_)
    have hB_nonneg : 0 ≤ B_ξ ξ_star := by dsimp [B_ξ, C_k]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hB_nonneg]
    have hlin : ‖ξ_star‖ + ‖ξ‖ ≤ (1 + ‖ξ‖) * (1 + ‖ξ_star‖ ^ 2) := by
      nlinarith [norm_nonneg ξ_star, sq_nonneg (‖ξ_star‖ - 1), norm_nonneg ξ]
    have hexp_bound := one_add_norm_sq_mul_exp_le (show 0 < a / 2 by positivity) ξ_star
    have ha4_eq : -(a / 2 / 2) * ‖ξ_star‖ ^ 2 = -(a / 4) * ‖ξ_star‖ ^ 2 := by ring
    rw [ha4_eq] at hexp_bound
    have hCk_nn : 0 ≤ C_k := by dsimp [C_k]; positivity
    dsimp [B_ξ]
    calc C_k * (‖ξ_star‖ + ‖ξ‖) * Real.exp (-(a / 2) * ‖ξ_star‖ ^ 2)
        ≤ C_k * ((1 + ‖ξ‖) * (1 + ‖ξ_star‖ ^ 2)) * Real.exp (-(a / 2) * ‖ξ_star‖ ^ 2) := by gcongr
      _ = C_k * (1 + ‖ξ‖) * ((1 + ‖ξ_star‖ ^ 2) * Real.exp (-(a / 2) * ‖ξ_star‖ ^ 2)) := by ring
      _ ≤ C_k * (1 + ‖ξ‖) * ((1 + 2 / (a / 2)) * Real.exp (-(a / 4) * ‖ξ_star‖ ^ 2)) := by gcongr
      _ = C₁ * Real.exp (-(a / 4) * ‖ξ_star‖ ^ 2) := by dsimp [C₁]; ring
  set K_base : Vec3 × Metric.sphere (0 : Vec3) 1 → ℝ := fun p ↦
    Z⁻¹ * f_e X ξ * Real.exp (-‖p.1 - v (X + σ • p.2.1)‖ ^ 2 / (2 * R * T)) *
      relVelAlpha p.2.1 ξ p.1
  have hrel_cont : Continuous (fun p : Vec3 × Metric.sphere (0 : Vec3) 1 ↦
      relVelAlpha p.2.1 ξ p.1) := by
    simp only [relVelAlpha_def]
    exact (continuous_fst.sub continuous_const).inner (continuous_subtype_val.comp continuous_snd)
  have hK_base_cont : Continuous K_base := by
    have hv_p : Continuous (fun p : Vec3 × Metric.sphere (0 : Vec3) 1 ↦ v (X + σ • p.2.1)) :=
      hv_cont.comp continuous_snd
    have hexp_p : Continuous (fun p : Vec3 × Metric.sphere (0 : Vec3) 1 ↦
        Real.exp (-‖p.1 - v (X + σ • p.2.1)‖ ^ 2 / (2 * R * T))) :=
      ((((continuous_fst.sub hv_p).norm.pow 2).neg).div_const (2 * R * T)).rexp
    exact (continuous_const.mul hexp_p).mul hrel_cont
  have hK_base_le : ∀ (ξ_star : Vec3) (α : Metric.sphere (0 : Vec3) 1),
      |K_base (ξ_star, α)| ≤ B_ξ ξ_star := by
    intro ξ_star α
    dsimp [K_base, B_ξ, C_k]
    rw [abs_mul, abs_mul, Real.abs_exp]
    have hα : ‖α.1‖ = 1 := mem_sphere_zero_iff_norm.mp α.2
    have hrel_le : |relVelAlpha α.1 ξ ξ_star| ≤ ‖ξ_star‖ + ‖ξ‖ := by
      rw [relVelAlpha_def]
      calc |⟪ξ_star - ξ, α.1⟫| ≤ ‖ξ_star - ξ‖ * ‖α.1‖ := abs_real_inner_le_norm _ _
        _ = ‖ξ_star - ξ‖ := by rw [hα, mul_one]
        _ ≤ ‖ξ_star‖ + ‖ξ‖ := norm_sub_le _ _
    have hsq_low : ‖ξ_star‖ ^ 2 / 2 - M ^ 2 ≤ ‖ξ_star - v (X + σ • α.1)‖ ^ 2 := by
      have htri : ‖ξ_star‖ ≤ ‖ξ_star - v (X + σ • α.1)‖ + M := by
        linarith [norm_le_insert' ξ_star (v (X + σ • α.1)), hv_bound α]
      have hsq1 : ‖ξ_star‖ ^ 2 ≤ (‖ξ_star - v (X + σ • α.1)‖ + M) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact htri)
      nlinarith [sq_nonneg (‖ξ_star - v (X + σ • α.1)‖ - M)]
    have hexp_le : Real.exp (-‖ξ_star - v (X + σ • α.1)‖ ^ 2 / (2 * R * T)) ≤
        Real.exp (a * M ^ 2) * Real.exp (-(a / 2) * ‖ξ_star‖ ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : -‖ξ_star - v (X + σ • α.1)‖ ^ 2 / (2 * R * T) =
          -a * ‖ξ_star - v (X + σ • α.1)‖ ^ 2 := by dsimp [a]; ring
      rw [h1]; nlinarith [ha]
    calc |Z⁻¹ * f_e X ξ| * Real.exp (-‖ξ_star - v (X + σ • α.1)‖ ^ 2 / (2 * R * T)) *
            |relVelAlpha α.1 ξ ξ_star|
        ≤ |Z⁻¹ * f_e X ξ| * (Real.exp (a * M ^ 2) * Real.exp (-(a / 2) * ‖ξ_star‖ ^ 2)) *
            (‖ξ_star‖ + ‖ξ‖) := by gcongr
      _ = |Z⁻¹ * f_e X ξ| * Real.exp (a * M ^ 2) * (‖ξ_star‖ + ‖ξ‖) *
            Real.exp (-(a / 2) * ‖ξ_star‖ ^ 2) := by ring
  set F_gain : Vec3 → Metric.sphere (0 : Vec3) 1 → ℝ := fun ξ_star α ↦
    g (X + σ • α.1) X * f_e (X + σ • α.1) ξ_star * f_e X ξ *
      relVelAlpha α.1 ξ ξ_star * heaviside (relVelAlpha α.1 ξ ξ_star)
  set F_loss : Vec3 → Metric.sphere (0 : Vec3) 1 → ℝ := fun ξ_star α ↦
    g (X + σ • α.1) X * f_e (X + σ • α.1) ξ_star * f_e X ξ *
      relVelAlpha α.1 ξ ξ_star * heaviside (-relVelAlpha α.1 ξ ξ_star)
  set F_net : Vec3 → Metric.sphere (0 : Vec3) 1 → ℝ := fun ξ_star α ↦
    g (X + σ • α.1) X * f_e (X + σ • α.1) ξ_star * f_e X ξ * relVelAlpha α.1 ξ ξ_star
  have hF_net_eq : ∀ ξ_star α, F_net ξ_star α = h_α α * K_base (ξ_star, α) := by
    intro ξ_star α
    dsimp [F_net, h_α, K_base, f_e, Z]
    rw [localMaxwellian_def (ρ (X + σ • α.1))]; ring
  obtain ⟨hnet_prod', _⟩ :=
    integrable_weighted_kernel hB_int hgρ_int hK_base_cont.measurable hK_base_le
  have hnet_prod : Integrable (uncurry F_net) (volume.prod sphereMeasure) := by
    refine hnet_prod'.congr (ae_of_all _ fun ⟨ξ_star, α⟩ ↦ (hF_net_eq ξ_star α).symm)
  obtain ⟨hgain_prod', hgain_slice'⟩ := integrable_weighted_kernel hB_int hgρ_int
    (K := fun p ↦ K_base p * heaviside (relVelAlpha p.2.1 ξ p.1))
    (hK_base_cont.measurable.mul (measurable_heaviside.comp hrel_cont.measurable))
    (fun ξ_star α ↦ by
      dsimp only
      rw [abs_mul, abs_of_nonneg (heaviside_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (heaviside_le_one _) (abs_nonneg _)).trans
        (by rw [mul_one]; exact hK_base_le ξ_star α))
  have hgain_eq_k : ∀ ξ_star α, F_gain ξ_star α =
      h_α α * (K_base (ξ_star, α) * heaviside (relVelAlpha α.1 ξ ξ_star)) := by
    intro ξ_star α
    change F_net ξ_star α * _ = _; rw [hF_net_eq]; ring
  have hgain_prod : Integrable (uncurry F_gain) (volume.prod sphereMeasure) :=
    hgain_prod'.congr (ae_of_all _ fun ⟨ξ_star, α⟩ ↦ (hgain_eq_k ξ_star α).symm)
  have hgain_slice : ∀ ξ_star, Integrable (F_gain ξ_star) sphereMeasure := fun ξ_star ↦
    (hgain_slice' ξ_star).congr (ae_of_all _ fun α ↦ (hgain_eq_k ξ_star α).symm)
  obtain ⟨hloss_prod', hloss_slice'⟩ := integrable_weighted_kernel hB_int hgρ_int
    (K := fun p ↦ K_base p * heaviside (-relVelAlpha p.2.1 ξ p.1))
    (hK_base_cont.measurable.mul (measurable_heaviside.comp hrel_cont.measurable.neg))
    (fun ξ_star α ↦ by
      dsimp only
      rw [abs_mul, abs_of_nonneg (heaviside_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (heaviside_le_one _) (abs_nonneg _)).trans
        (by rw [mul_one]; exact hK_base_le ξ_star α))
  have hloss_eq_k : ∀ ξ_star α, F_loss ξ_star α =
      h_α α * (K_base (ξ_star, α) * heaviside (-relVelAlpha α.1 ξ ξ_star)) := by
    intro ξ_star α
    change F_net ξ_star α * _ = _; rw [hF_net_eq]; ring
  have hloss_prod : Integrable (uncurry F_loss) (volume.prod sphereMeasure) :=
    hloss_prod'.congr (ae_of_all _ fun ⟨ξ_star, α⟩ ↦ (hloss_eq_k ξ_star α).symm)
  have hloss_slice : ∀ ξ_star, Integrable (F_loss ξ_star) sphereMeasure := fun ξ_star ↦
    (hloss_slice' ξ_star).congr (ae_of_all _ fun α ↦ (hloss_eq_k ξ_star α).symm)
  have hgain_eq : enskogGain σ m g f_e X ξ =
      (σ ^ 2 / m) * ∫ ξ_star : Vec3, ∫ α : Metric.sphere (0 : Vec3) 1,
        F_gain ξ_star α ∂sphereMeasure := by
    rw [enskogGain_def]; congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ_star ↦
      integral_congr_ae (ae_of_all _ fun α ↦ ?_))
    dsimp only [F_gain, f_e]
    have hmul := localMaxwellian_mul_postVel_eq (ρ (X + σ • α.1)) (ρ X) R T α (hchord α) ξ ξ_star
    linarith [congrArg (fun z ↦ g (X + σ • α.1) X * z *
      relVelAlpha α.1 ξ ξ_star * heaviside (relVelAlpha α.1 ξ ξ_star)) hmul]
  have hloss_eq : enskogLoss σ m g f_e X ξ =
      -(σ ^ 2 / m) * ∫ ξ_star : Vec3, ∫ α : Metric.sphere (0 : Vec3) 1,
        F_loss ξ_star α ∂sphereMeasure :=
    enskogLoss_eq_neg_alpha_integral σ m g f_e X ξ
  have hcol_net : enskogCollision σ m g f_e X ξ =
      (σ ^ 2 / m) * ∫ ξ_star : Vec3, ∫ α : Metric.sphere (0 : Vec3) 1,
        F_net ξ_star α ∂sphereMeasure := by
    rw [enskogCollision_def, hgain_eq, hloss_eq]
    have hgp_left : Integrable (fun ξ_star : Vec3 ↦
        ∫ α : Metric.sphere (0 : Vec3) 1, F_gain ξ_star α ∂sphereMeasure) volume :=
      hgain_prod.integral_prod_left
    have hlp_left : Integrable (fun ξ_star : Vec3 ↦
        ∫ α : Metric.sphere (0 : Vec3) 1, F_loss ξ_star α ∂sphereMeasure) volume :=
      hloss_prod.integral_prod_left
    have hsum_outer :
        (∫ ξ_star : Vec3, ∫ α : Metric.sphere (0 : Vec3) 1, F_gain ξ_star α ∂sphereMeasure) +
          (∫ ξ_star : Vec3, ∫ α : Metric.sphere (0 : Vec3) 1, F_loss ξ_star α ∂sphereMeasure) =
        ∫ ξ_star : Vec3, ∫ α : Metric.sphere (0 : Vec3) 1, F_net ξ_star α ∂sphereMeasure := by
      rw [← integral_add hgp_left hlp_left]
      refine integral_congr_ae (ae_of_all _ fun ξ_star ↦ ?_)
      dsimp only
      rw [← integral_add (hgain_slice ξ_star) (hloss_slice ξ_star)]
      refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
      dsimp only [F_gain, F_loss, F_net]
      linarith [congrArg (fun z ↦ g (X + σ • α.1) X * f_e (X + σ • α.1) ξ_star * f_e X ξ * z)
        (mul_heaviside_add_mul_heaviside_neg (relVelAlpha α.1 ξ ξ_star))]
    linarith [mul_add (σ ^ 2 / m)
      (∫ ξ_star : Vec3, ∫ α : Metric.sphere (0 : Vec3) 1, F_gain ξ_star α ∂sphereMeasure)
      (∫ ξ_star : Vec3, ∫ α : Metric.sphere (0 : Vec3) 1, F_loss ξ_star α ∂sphereMeasure),
      congrArg (fun x ↦ (σ ^ 2 / m) * x) hsum_outer]
  rw [hcol_net, integral_integral_swap hnet_prod]
  have hinner_ξ : ∀ α : Metric.sphere (0 : Vec3) 1,
      (∫ ξ_star : Vec3, F_net ξ_star α) = -f_e X ξ * ⟪ξ - v X, (h_α α) • α.1⟫ := by
    intro α
    have hdecomp : (fun ξ_star : Vec3 ↦ F_net ξ_star α) =
        fun ξ_star : Vec3 ↦
          (g (X + σ • α.1) X * f_e X ξ) *
            (⟪ξ_star - v (X + σ • α.1), α.1⟫ * f_e (X + σ • α.1) ξ_star) -
          (g (X + σ • α.1) X * f_e X ξ * ⟪ξ - v X, α.1⟫) * f_e (X + σ • α.1) ξ_star := by
      ext ξ_star; dsimp [F_net]
      have hrel : relVelAlpha α.1 ξ ξ_star =
          ⟪ξ_star - v (X + σ • α.1), α.1⟫ - ⟪ξ - v X, α.1⟫ := by
        rw [relVelAlpha_def]
        have hvsub : ξ_star - ξ =
            (ξ_star - v (X + σ • α.1)) - (ξ - v X) + (v (X + σ • α.1) - v X) := by abel
        rw [hvsub, inner_add_left, inner_sub_left, hchord α, add_zero]
      rw [hrel]; ring
    rw [hdecomp, integral_sub
      ((integrable_inner_sub_localMaxwellian (ρ (X + σ • α.1)) hR hT
        (v (X + σ • α.1)) α.1).const_mul _)
      ((integrable_localMaxwellian (ρ (X + σ • α.1)) hR hT (v (X + σ • α.1))).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_inner_sub_localMaxwellian (ρ (X + σ • α.1)) R T (v (X + σ • α.1)) α.1,
      integral_localMaxwellian (ρ (X + σ • α.1)) hR hT (v (X + σ • α.1)),
      mul_zero, zero_sub, inner_smul_right]
    dsimp [h_α]; ring
  simp_rw [hinner_ξ, mul_assoc]
  rw [integral_const_mul]
  have hvec_int : Integrable (fun α : Metric.sphere (0 : Vec3) 1 ↦ (h_α α) • (α.1 : Vec3))
      sphereMeasure := by
    refine hgρ_int.norm.mono'
      (hgρ_int.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
      (ae_of_all _ fun α ↦ ?_)
    simp [norm_smul, mem_sphere_zero_iff_norm.mp α.2]
  have hpull : (∫ α : Metric.sphere (0 : Vec3) 1, ⟪ξ - v X, (h_α α) • α.1⟫ ∂sphereMeasure) =
      ⟪ξ - v X, ∫ α : Metric.sphere (0 : Vec3) 1, (h_α α) • α.1 ∂sphereMeasure⟫ := by
    simpa only [innerSL_apply_apply] using
      (innerSL ℝ (ξ - v X)).integral_comp_comm hvec_int
  rw [hpull]; dsimp [f_e, h_α]; ring

/-! ### 3. `gradVec`, streaming operator `\eqref{eq:LHS}`, and Grad moment system -/

/-- Riesz gradient vector associated with a continuous linear functional
$L : \mathbb{R}^3 \to_L \mathbb{R}$, characterized by
$\langle \mathrm{gradVec}\,L, \bm{w}\rangle = L\,\bm{w}$. -/
def gradVec (L : Vec3 →L[ℝ] ℝ) : Vec3 :=
  (InnerProductSpace.toDual ℝ Vec3).symm L

/-- Definitional unfolding of `gradVec`. -/
theorem gradVec_def (L : Vec3 →L[ℝ] ℝ) :
    gradVec L = (InnerProductSpace.toDual ℝ Vec3).symm L := by rfl

@[simp] theorem inner_gradVec (L : Vec3 →L[ℝ] ℝ) (w : Vec3) :
    ⟪gradVec L, w⟫ = L w :=
  InnerProductSpace.toDual_symm_apply

@[simp] theorem inner_gradVec_right (w : Vec3) (L : Vec3 →L[ℝ] ℝ) :
    ⟪w, gradVec L⟫ = L w := by
  rw [real_inner_comm, inner_gradVec]

/-- Explicit coordinate formula `(L eX, L eY, L eZ)` for `gradVec L`. -/
theorem gradVec_apply (L : Vec3 →L[ℝ] ℝ) :
    gradVec L = WithLp.toLp 2 ![L eX, L eY, L eZ] := by
  apply vec3_ext
  · simpa [inner_vec3_eq] using inner_gradVec L eX
  · simpa [inner_vec3_eq] using inner_gradVec L eY
  · simpa [inner_vec3_eq] using inner_gradVec L eZ

@[simp] theorem gradVec_zero : gradVec 0 = 0 := by rw [gradVec_def, map_zero]

theorem gradVec_add (L₁ L₂ : Vec3 →L[ℝ] ℝ) :
    gradVec (L₁ + L₂) = gradVec L₁ + gradVec L₂ := by
  rw [gradVec_def, gradVec_def, gradVec_def, map_add]

theorem gradVec_smul (c : ℝ) (L : Vec3 →L[ℝ] ℝ) :
    gradVec (c • L) = c • gradVec L := by
  rw [gradVec_def, gradVec_def, map_smul]

@[simp] theorem gradVec_coord_zero (L : Vec3 →L[ℝ] ℝ) : gradVec L 0 = L eX := by
  rw [gradVec_apply]; rfl

@[simp] theorem gradVec_coord_one (L : Vec3 →L[ℝ] ℝ) : gradVec L 1 = L eY := by
  rw [gradVec_apply]; rfl

@[simp] theorem gradVec_coord_two (L : Vec3 →L[ℝ] ℝ) : gradVec L 2 = L eZ := by
  rw [gradVec_apply]; rfl

end Papers.arxiv_2312_03183
