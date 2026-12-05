module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, J. Lyle Noakes, Erchuan
   Zhang, "Multi-objective variational curves", arXiv:2306.15180 (v1),
   https://arxiv.org/abs/2306.15180. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15180.VariationalSetup
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Immersion

/-!
# Sphere and Torus Examples and Appendix B Euler--Lagrange Equations

Formalizes Section 4 (`\label{sec:num}`, `\label{sec:torus}`, lines 373--601) and Appendix B
(`\label{app:B}`, lines 713--753) of *Multi-objective Variational Curves* (`arXiv:2306.15180v1`):
- **Section 4.1 ($\mathbb{S}^2 \subset \mathbb{E}^3$)**: radial identities
  (`sphere_inner_deriv_eq_zero`, `sphere_inner_deriv2_eq_neg_norm_sq`), covariant acceleration
  `sphereExtrinsicCovariantAccel` (`sphere_norm_sq_covariantAccel`), energy objectives
  `sphereVelocityEnergyObj`/`sphereAccelerationEnergyObj`, intrinsic-to-extrinsic bridges
  (`mvfderiv_acceleration_sphere_eq`, `velocityEnergyObj_sphere_eq`,
  `accelerationEnergyObj_sphere_eq`), and benchmark `sphereBenchmarkCurve`
  (`sphereBenchmarkCurve_mem_clampedCurveSet`).
- **Section 4.2 ($\mathbb{T}^2 \subset \mathbb{E}^3$)**: parameterization `torusEmbedding`,
  partials `torusPartialU`/`torusPartialV`, metric `torusMetric_uu`/`torusMetric_uv`/
  `torusMetric_vv`, Christoffel symbols `torusChristoffel_uuv`/`torusChristoffel_uvu`,
  covariant acceleration `torusAccel1`/`torusAccel2` and `torusExtrinsicCovariantAccel`
  (`torusExtrinsicCovariantAccel_isOrthProj`, `torus_norm_sq_covariantAccel`), speed identity
  `torus_speed_sq_eq`, velocity energy `torusVelocityEnergyObj`
  (`torusVelocityEnergyObj_eq_integral_speed_sq`), Riemannian acceleration energy
  `torusRiemannianAccelerationEnergyObj`, missing metric-weight disproof
  `exists_torus_accel_norm_sq_ne_sum_sq`, and Hermite benchmark `torusBenchmark_boundary`.
- **Appendix B**: first-variation formula `hasDerivAt_torusCubicsInTensionObj`, Euler--Lagrange
  operators `torusEulerLagrangeU` and `torusEulerLagrangeV_exact`, verified sign discrepancy
  `exists_torusEulerLagrange_sign_discrepancy` for the printed $-\dot{u}^2\ddot{v}$ term
  (line 733), and 8D ODE `torusFirstOrderODE_iff`.

## Formalization notes
1. Appendix B (`\label{app:B}`, `arXiv:2306.15180v1`, lines 733 and 748) writes
   `(2q' - p^2)(2\dot{u}\ddot{u}\dot{v} - \dot{u}^2\ddot{v})` (and `- u_2^2 v_3`), whereas the
   exact variational derivative gives `+ \dot{u}^2\ddot{v}` (`+ u_2^2 v_3`).
2. Section 4.2 (`arXiv:2306.15180v1`, line 523) prints `\dot{x}_1^2 + \dot{x}_3^2 + \dot{x}_3^2`
   for `\|\dot{x}(t)\|^2 = \dot{x}_1^2 + \dot{x}_2^2 + \dot{x}_3^2` (formalized in
   `torus_speed_sq_eq` and `torusVelocityEnergyObj_eq_integral_speed_sq`).
3. Section 4.2 and Appendix B (`arXiv:2306.15180v1`, lines 524 and 718--719) express
   `\nabla_t\dot{x} = a_1 x_u + a_2 x_v` in the non-unit orthogonal frame `\{x_u, x_v\}`
   (`\|x_u\|^2 = (c + a\cos v)^2`, `\|x_v\|^2 = a^2`) and write
   `\|\nabla_t\dot{x}\|^2 = a_1^2 + a_2^2` without the metric weights `(c + a\cos v)^2` and
   `a^2` in `F_2 = \int_0^{t_f} ((c + a\cos v)^2 a_1^2 + a^2 a_2^2)\,dt` (formalized in
   `torus_norm_sq_covariantAccel`, `torusRiemannianAccelerationEnergyObj`, and
   `exists_torus_accel_norm_sq_ne_sum_sq`).
-/

@[expose] public section

namespace Papers.arxiv_2306_15180
open Bundle CovariantDerivative Filter Manifold MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff Interval Manifold Topology
noncomputable section
private lemma inner_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    inner ℝ (!₂[a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3)) !₂[b₀, b₁, b₂] =
      a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
private lemma vec3_eq_basis (a₀ a₁ a₂ : ℝ) : (!₂[a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3)) =
    a₀ • !₂[1, 0, 0] + a₁ • !₂[0, 1, 0] + a₂ • !₂[0, 0, 1] := by
  refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp
private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s ↦ (!₂[f₀ s, f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 3))) !₂[d₀, d₁, d₂] t := by
  rw [show (fun s ↦ (!₂[f₀ s, f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 3))) =
    fun s ↦ f₀ s • !₂[1, 0, 0] + f₁ s • !₂[0, 1, 0] + f₂ s • !₂[0, 0, 1] from
    funext fun _ ↦ vec3_eq_basis ..]
  convert ((h₀.smul_const (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))).add
    (h₁.smul_const !₂[0, 1, 0])).add (h₂.smul_const !₂[0, 0, 1]) using 1; exact vec3_eq_basis ..
private lemma contDiff_vec3 {f₀ f₁ f₂ : ℝ → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (fun s ↦ (!₂[f₀ s, f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 3))) := by
  rw [show (fun s ↦ (!₂[f₀ s, f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 3))) =
    fun s ↦ f₀ s • !₂[1, 0, 0] + f₁ s • !₂[0, 1, 0] + f₂ s • !₂[0, 0, 1] from
    funext fun _ ↦ vec3_eq_basis ..]
  exact ((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add (h₂.smul contDiff_const)
private lemma hasDerivAt_poly3 (c0 c1 c2 c3 t : ℝ) :
    HasDerivAt (fun s ↦ c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3)
      (c1 + 2 * c2 * t + 3 * c3 * t ^ 2) t := by
  convert ((((hasDerivAt_const t c0).add ((hasDerivAt_id t).const_mul c1)).add
    ((hasDerivAt_pow 2 t).const_mul c2)).add ((hasDerivAt_pow 3 t).const_mul c3)) using 1
  · ext s; simp
  · norm_num; ring
private lemma contDiff_deriv_succ {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
private lemma diff_of_contDiff {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    Differentiable ℝ f := hf.differentiable (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

/-! ### Section 4.1: Unit sphere $\mathbb{S}^2 \subset \mathbb{E}^3$ -/
section SphereExample
/-- Velocity orthogonality $\langle x(t), \dot{x}(t) \rangle = 0$ on $\mathbb{S}^2$. -/
theorem sphere_inner_deriv_eq_zero {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ 2 γ) (hsph : ∀ t, ‖γ t‖ = 1) (t : ℝ) : inner ℝ (γ t) (deriv γ t) = 0 := by
  have hd2 : HasDerivAt (fun s ↦ inner ℝ (γ s) (γ s)) 0 t := by
    rw [show (fun s ↦ inner ℝ (γ s) (γ s)) = fun _ ↦ (1 : ℝ) from
      funext fun s ↦ (by rw [real_inner_self_eq_norm_sq, hsph s, one_pow])]
    exact hasDerivAt_const t 1
  have hdiff := ((hγ.differentiable two_ne_zero) t).hasDerivAt
  linarith [(hdiff.inner ℝ hdiff).unique hd2, real_inner_comm (deriv γ t) (γ t)]
/-- Radial acceleration $\langle \ddot{x}(t), x(t) \rangle = -\|\dot{x}(t)\|^2$ (line 388). -/
theorem sphere_inner_deriv2_eq_neg_norm_sq {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ 2 γ) (hsph : ∀ t, ‖γ t‖ = 1) (t : ℝ) :
    inner ℝ (deriv (deriv γ) t) (γ t) = -(‖deriv γ t‖ ^ 2) := by
  have hd1 := ((hγ.differentiable two_ne_zero) t).hasDerivAt.inner ℝ
    (((contDiff_succ_iff_deriv.mp hγ).2.2.differentiable one_ne_zero) t).hasDerivAt
  have hd2 : HasDerivAt (fun s ↦ inner ℝ (γ s) (deriv γ s)) 0 t := by
    rw [show (fun s ↦ inner ℝ (γ s) (deriv γ s)) = fun _ ↦ (0 : ℝ) from
      funext (sphere_inner_deriv_eq_zero hγ hsph)]; exact hasDerivAt_const t 0
  have hsum := hd1.unique hd2
  rw [real_inner_self_eq_norm_sq, real_inner_comm (deriv (deriv γ) t) (γ t)] at hsum; linarith
/-- Extrinsic covariant acceleration $\nabla_t\dot{x} = \ddot{x} - \langle\ddot{x}, x\rangle x$. -/
def sphereExtrinsicCovariantAccel (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) := deriv (deriv γ) t - inner ℝ (deriv (deriv γ) t) (γ t) • γ t
theorem sphereExtrinsicCovariantAccel_def (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    sphereExtrinsicCovariantAccel γ t =
      deriv (deriv γ) t - inner ℝ (deriv (deriv γ) t) (γ t) • γ t := rfl
/-- Tangential formula $\nabla_t \dot{x}(t) = \ddot{x}(t) + \|\dot{x}(t)\|^2 x(t)$ (line 388). -/
theorem sphereExtrinsicCovariantAccel_eq_add_norm_sq {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ 2 γ) (hsph : ∀ t, ‖γ t‖ = 1) (t : ℝ) :
    sphereExtrinsicCovariantAccel γ t = deriv (deriv γ) t + (‖deriv γ t‖ ^ 2) • γ t := by
  simp [sphereExtrinsicCovariantAccel, sphere_inner_deriv2_eq_neg_norm_sq hγ hsph t,
    sub_eq_add_neg, neg_smul]
/-- Squared-norm identity $\|\nabla_t \dot{x}(t)\|^2 = \|\ddot{x}(t)\|^2 - \|\dot{x}(t)\|^4$. -/
theorem sphere_norm_sq_covariantAccel {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ 2 γ) (hsph : ∀ t, ‖γ t‖ = 1) (t : ℝ) :
    ‖sphereExtrinsicCovariantAccel γ t‖ ^ 2 = ‖deriv (deriv γ) t‖ ^ 2 - ‖deriv γ t‖ ^ 4 := by
  rw [sphereExtrinsicCovariantAccel_eq_add_norm_sq hγ hsph t, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hsph t, real_inner_comm (deriv (deriv γ) t) (γ t),
    sphere_inner_deriv2_eq_neg_norm_sq hγ hsph t]; simp only [conj_trivial, one_pow, mul_one]; ring
/-- Velocity-energy objective $F_1(x) = \int_{t_0}^{t_f} \|\dot{x}(t)\|^2\,dt$ for Problem `(S)`. -/
def sphereVelocityEnergyObj (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t₀ tf : ℝ) : ℝ :=
  ∫ t in t₀..tf, ‖deriv γ t‖ ^ 2
theorem sphereVelocityEnergyObj_def (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t₀ tf : ℝ) :
    sphereVelocityEnergyObj γ t₀ tf = ∫ t in t₀..tf, ‖deriv γ t‖ ^ 2 := rfl
/-- Acceleration-energy objective $F_2(x) = \int_{t_0}^{t_f}(\|\ddot{x}\|^2 - \|\dot{x}\|^4)dt$. -/
def sphereAccelerationEnergyObj (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t₀ tf : ℝ) : ℝ :=
  ∫ t in t₀..tf, (‖deriv (deriv γ) t‖ ^ 2 - ‖deriv γ t‖ ^ 4)
theorem sphereAccelerationEnergyObj_def (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t₀ tf : ℝ) :
    sphereAccelerationEnergyObj γ t₀ tf =
      ∫ t in t₀..tf, (‖deriv (deriv γ) t‖ ^ 2 - ‖deriv γ t‖ ^ 4) := rfl
/-- Equivalence of `sphereAccelerationEnergyObj` and $\int_{t_0}^{t_f}\|\nabla_t\dot{x}\|^2\,dt$. -/
theorem sphereAccelerationEnergyObj_eq_integral_covariantAccel
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 2 γ) (hsph : ∀ t, ‖γ t‖ = 1) (t₀ tf : ℝ) :
    sphereAccelerationEnergyObj γ t₀ tf = ∫ t in t₀..tf, ‖sphereExtrinsicCovariantAccel γ t‖ ^ 2 :=
  intervalIntegral.integral_congr fun t _ ↦ (sphere_norm_sq_covariantAccel hγ hsph t).symm
private lemma norm_vec3_eq_one {a₀ a₁ a₂ : ℝ} (h : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = 1) :
    ‖(!₂[a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(!₂[a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_vec3]; linear_combination h
  nlinarith [norm_nonneg (!₂[a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3))]
/-- Cubic polar angle $\theta(t)$ for the Section 4.1 sphere benchmark curve. -/
def sphereBenchTheta (t : ℝ) : ℝ :=
  (1 / 5 - 2 * Real.pi) * t ^ 3 + (3 * Real.pi - 3 / 10) * t ^ 2 + (1 / 10) * t
/-- Azimuthal angle $\phi(t) = \frac{\pi}{2} t$ for the Section 4.1 sphere benchmark curve. -/
def sphereBenchPhi (t : ℝ) : ℝ := (Real.pi / 2) * t
/-- Ambient curve $x(t) \in \mathbb{E}^3$ parameterizing the Section 4.1 sphere benchmark. -/
def sphereBenchAmbient (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (sphereBenchTheta t), Real.sin (sphereBenchTheta t) * Real.cos (sphereBenchPhi t),
    Real.sin (sphereBenchTheta t) * Real.sin (sphereBenchPhi t)]
/-- Unit-norm invariant $\|x(t)\| = 1$ for the Section 4.1 sphere benchmark curve. -/
theorem sphereBenchAmbient_norm (t : ℝ) : ‖sphereBenchAmbient t‖ = 1 :=
  norm_vec3_eq_one <| by linear_combination Real.sin (sphereBenchTheta t) ^ 2 *
    Real.sin_sq_add_cos_sq (sphereBenchPhi t) + Real.sin_sq_add_cos_sq (sphereBenchTheta t)
private lemma contDiff_sphereBenchAmbient : ContDiff ℝ ∞ sphereBenchAmbient := by
  have hθ : ContDiff ℝ ∞ sphereBenchTheta := by unfold sphereBenchTheta; fun_prop
  have hφ : ContDiff ℝ ∞ sphereBenchPhi := by unfold sphereBenchPhi; fun_prop
  exact contDiff_vec3 (Real.contDiff_cos.comp hθ) ((Real.contDiff_sin.comp hθ).mul
    (Real.contDiff_cos.comp hφ)) ((Real.contDiff_sin.comp hθ).mul (Real.contDiff_sin.comp hφ))
private lemma hasDerivAt_sphereBenchAmbient (t : ℝ) :
    let dθ := 3 * (1 / 5 - 2 * Real.pi) * t ^ 2 + 2 * (3 * Real.pi - 3 / 10) * t + 1 / 10
    HasDerivAt sphereBenchAmbient !₂[-Real.sin (sphereBenchTheta t) * dθ,
      Real.cos (sphereBenchTheta t) * dθ * Real.cos (sphereBenchPhi t) -
        Real.sin (sphereBenchTheta t) * (Real.sin (sphereBenchPhi t) * (Real.pi / 2)),
      Real.cos (sphereBenchTheta t) * dθ * Real.sin (sphereBenchPhi t) +
        Real.sin (sphereBenchTheta t) * (Real.cos (sphereBenchPhi t) * (Real.pi / 2))] t := by
  intro dθ
  have hθ_eq : sphereBenchTheta = fun s ↦ 0 + (1 / 10) * s +
      (3 * Real.pi - 3 / 10) * s ^ 2 + (1 / 5 - 2 * Real.pi) * s ^ 3 :=
    funext fun _ ↦ by unfold sphereBenchTheta; ring
  have hθ : HasDerivAt sphereBenchTheta dθ t := by
    rw [hθ_eq]; convert hasDerivAt_poly3 (0 : ℝ) (1 / 10) (3 * Real.pi - 3 / 10)
      (1 / 5 - 2 * Real.pi) t using 1; ring
  have hφ : HasDerivAt sphereBenchPhi (Real.pi / 2) t := by
    unfold sphereBenchPhi; simpa using (hasDerivAt_id t).const_mul (Real.pi / 2)
  refine hasDerivAt_vec3
    (by simpa [Function.comp_def] using (Real.hasDerivAt_cos (sphereBenchTheta t)).comp t hθ) ?_ ?_
  · convert ((Real.hasDerivAt_sin (sphereBenchTheta t)).comp t hθ).mul
      ((Real.hasDerivAt_cos (sphereBenchPhi t)).comp t hφ) using 1
    · ext s; simp [Function.comp_def]
    · simp; ring
  · convert ((Real.hasDerivAt_sin (sphereBenchTheta t)).comp t hθ).mul
      ((Real.hasDerivAt_sin (sphereBenchPhi t)).comp t hφ) using 1
    · ext s; simp [Function.comp_def]
    · simp
/-- Initial benchmark position $x_0 = (1, 0, 0) \in \mathbb{S}^2$ (Figure 1, line 457). -/
def sphereBenchX₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[1, 0, 0], mem_sphere_zero_iff_norm.mpr (by
    have hsq : ‖(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    nlinarith [norm_nonneg (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))])⟩
/-- Terminal benchmark position $x_f = (-1, 0, 0) \in \mathbb{S}^2$ (Figure 1, line 457). -/
def sphereBenchX₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[-1, 0, 0], mem_sphere_zero_iff_norm.mpr (by
    have hsq : ‖(!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    nlinarith [norm_nonneg (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3))])⟩
/-- Smooth benchmark curve $x : [0, 1] \to \mathbb{S}^2$ for Section 4.1 (line 457). -/
def sphereBenchmarkCurve (t : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨sphereBenchAmbient t, mem_sphere_zero_iff_norm.mpr (sphereBenchAmbient_norm t)⟩
section SphereBenchChart
local instance instFactFinrankSphere3 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
private lemma totalSpace_eq_of_sphere_ambient {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {v₀ : TangentSpace (𝓡 2) x₀} {γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {t₀ : ℝ} (hx : γ t₀ = x₀) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) 1 γ t₀)
    (hv : deriv (fun t ↦ (γ t : EuclideanSpace ℝ (Fin 3))) t₀ =
      mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) x₀ v₀) :
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (γ t₀) (curveVelocity (𝓡 2) γ t₀) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x₀ v₀ := by
  subst hx; congr 1; apply injective_mvfderiv_subtypeVal_sphere (γ t₀)
  have hd := (hasDerivAt_comp_curve ((contMDiff_coe_sphere (m := 1) (γ t₀)).mdifferentiableAt
    one_ne_zero) (hasMFDerivAt_curveVelocity (hγ.mdifferentiableAt one_ne_zero))).deriv
  rw [← hd, Function.comp_def,
    mvfderiv_apply_eq_mfderiv_apply (F := EuclideanSpace ℝ (Fin 3)), ← hv]
/-- Initial benchmark tangent velocity $v_0 = (0, \tfrac{1}{10}, 0) \in T_{x_0}\mathbb{S}^2$. -/
def sphereBenchV₀ : TangentSpace (𝓡 2) sphereBenchX₀ :=
  (sphereTangentEquiv sphereBenchX₀).symm ⟨!₂[0, 1 / 10, 0],
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by simp [sphereBenchX₀, inner_vec3])⟩
/-- Terminal benchmark tangent velocity $v_f = (0, 0, -\tfrac{1}{10}) \in T_{x_f}\mathbb{S}^2$. -/
def sphereBenchV₁ : TangentSpace (𝓡 2) sphereBenchX₁ :=
  (sphereTangentEquiv sphereBenchX₁).symm ⟨!₂[0, 0, -(1 / 10)],
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by simp [sphereBenchX₁, inner_vec3])⟩
/-- Non-emptiness witness on $\mathbb{S}^2$: `sphereBenchmarkCurve` belongs to
`clampedCurveSet (𝓡 2)` for the Section 4.1 boundary data (line 457). -/
theorem sphereBenchmarkCurve_mem_clampedCurveSet : sphereBenchmarkCurve ∈
    clampedCurveSet (𝓡 2) sphereBenchX₀ sphereBenchX₁ sphereBenchV₀ sphereBenchV₁ 0 1 := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ sphereBenchmarkCurve :=
    contDiff_sphereBenchAmbient.contMDiff.codRestrict_sphere _
  have hθ1 : sphereBenchTheta 1 = Real.pi := by unfold sphereBenchTheta; ring
  have hφ1 : sphereBenchPhi 1 = Real.pi / 2 := by unfold sphereBenchPhi; ring
  have hcoe_eq : ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : TangentSpace (𝓡 2) x),
      mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) x v =
      ((sphereTangentEquiv x v : (ℝ ∙ (x : EuclideanSpace ℝ (Fin 3)))ᗮ) :
        EuclideanSpace ℝ (Fin 3)) := fun x v ↦ (coe_sphereTangentEquiv_apply x v).symm
  refine ⟨fun t _ ↦ hsm t, ?_, ?_⟩
  · refine totalSpace_eq_of_sphere_ambient (by ext i; fin_cases i <;>
        simp [sphereBenchmarkCurve, sphereBenchAmbient, sphereBenchTheta, sphereBenchPhi,
          sphereBenchX₀]) ((hsm 0).of_le (by norm_num)) ?_
    rw [show deriv (fun t ↦ (sphereBenchmarkCurve t : EuclideanSpace ℝ (Fin 3))) 0 =
        deriv sphereBenchAmbient 0 from rfl, (hasDerivAt_sphereBenchAmbient 0).deriv, hcoe_eq]
    ext i; fin_cases i <;> simp [sphereBenchTheta, sphereBenchPhi, sphereBenchV₀]
  · refine totalSpace_eq_of_sphere_ambient (by ext i; fin_cases i <;>
        simp [sphereBenchmarkCurve, sphereBenchAmbient, hθ1, hφ1, sphereBenchX₁])
      ((hsm 1).of_le (by norm_num)) ?_
    rw [show deriv (fun t ↦ (sphereBenchmarkCurve t : EuclideanSpace ℝ (Fin 3))) 1 =
        deriv sphereBenchAmbient 1 from rfl, (hasDerivAt_sphereBenchAmbient 1).deriv, hcoe_eq]
    ext i; fin_cases i <;> simp [hθ1, hφ1, sphereBenchV₁]; ring
private lemma mvfderiv_coe_sphere_curveVelocity
    {γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 γ) (t : ℝ) :
    mvfderiv (𝓡 2)
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      (γ t) (curveVelocity (𝓡 2) γ t) =
      deriv (fun s ↦ (γ s : EuclideanSpace ℝ (Fin 3))) t := by
  rw [mvfderiv_apply_eq_mfderiv_apply (F := EuclideanSpace ℝ (Fin 3))]
  exact ((hasDerivAt_comp_curve ((contMDiff_coe_sphere (m := 1) (γ t)).mdifferentiableAt
    one_ne_zero) (hasMFDerivAt_curveVelocity ((hγ t).mdifferentiableAt one_ne_zero))).deriv).symm
/-- Extrinsic characterization of the intrinsic Levi-Civita covariant acceleration on
$\mathbb{S}^2 \subset \mathbb{E}^3$: pushing forward `acceleration` along the sphere inclusion
yields `sphereExtrinsicCovariantAccel`. -/
theorem mvfderiv_acceleration_sphere_eq
    {γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 2 γ) (t : ℝ) :
    mvfderiv (𝓡 2)
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      (γ t)
      (acceleration (leviCivitaConnection (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) γ t) =
      sphereExtrinsicCovariantAccel (fun s ↦ (γ s : EuclideanSpace ℝ (Fin 3))) t := by
  let coeS2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := (↑)
  let cov := leviCivitaConnection (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  set x : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ (γ s : EuclideanSpace ℝ (Fin 3))
  have hx : ContDiff ℝ 2 x :=
    contMDiff_iff_contDiff.mp ((contMDiff_coe_sphere.of_le le_top).comp hγ)
  have hlift : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2).tangent 1
      (fun r ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (γ r) (curveVelocity (𝓡 2) γ r)) := by
    have hl := hγ.contMDiffOn.contMDiffOn_curveVelocityLiftWithin (m := 1) (by norm_num)
      uniqueMDiffOn_univ
    rw [contMDiffOn_univ, curveVelocityLiftWithin_univ] at hl
    exact hl.congr fun r ↦ (curveVelocityLift_apply _ _).symm
  have hcoord := differentiableAt_sectionCoord γ (curveVelocity (𝓡 2) γ)
    (hlift.mdifferentiableAt (by simp) (x := t))
    (FiberBundle.mem_baseSet_trivializationAt _ _ (γ t))
  have ha : HasDerivAt (fun r ↦ mvfderiv (𝓡 2) coeS2 (γ r) (curveVelocity (𝓡 2) γ r))
      (deriv (deriv x) t) t := by
    rw [show (fun r ↦ mvfderiv (𝓡 2) coeS2 (γ r) (curveVelocity (𝓡 2) γ r)) = deriv x from
      funext (mvfderiv_coe_sphere_curveVelocity (hγ.of_le (by norm_num)))]
    exact ((contDiff_succ_iff_deriv.mp hx).2.2.differentiable one_ne_zero t).hasDerivAt
  have hgauss : ∀ w : TangentSpace (𝓡 2) (γ t),
      inner ℝ (mvfderiv (𝓡 2) coeS2 (γ t) (acceleration cov γ t)) (mvfderiv (𝓡 2) coeS2 (γ t) w) =
      inner ℝ (sphereExtrinsicCovariantAccel x t) (mvfderiv (𝓡 2) coeS2 (γ t) w) := fun w ↦ by
    have hg1 := (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 2)).inner_alongCurve_eq_inner
      contMDiff_coe_sphere.contMDiffAt inner_tangentSpace_sphere
      ((hγ t).mdifferentiableAt two_ne_zero) hcoord ha w
    rw [← acceleration_def, inner_tangentSpace_sphere] at hg1
    rw [hg1, sphereExtrinsicCovariantAccel, inner_sub_left, inner_smul_left,
      inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, sub_zero]
  have hmem : sphereExtrinsicCovariantAccel x t ∈ (ℝ ∙ x t)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, sphereExtrinsicCovariantAccel,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp (γ t).2, one_pow, mul_one, real_inner_comm, sub_self]
  let u : TangentSpace (𝓡 2) (γ t) :=
    (sphereTangentEquiv (γ t)).symm ⟨sphereExtrinsicCovariantAccel x t, hmem⟩
  have hu : mvfderiv (𝓡 2) coeS2 (γ t) u = sphereExtrinsicCovariantAccel x t := by
    rw [mvfderiv_apply_eq_mfderiv_apply (F := EuclideanSpace ℝ (Fin 3)),
      ← coe_sphereTangentEquiv_apply]; simp [u]
  have hd0 : inner ℝ (mvfderiv (𝓡 2) coeS2 (γ t) (acceleration cov γ t) -
      sphereExtrinsicCovariantAccel x t) (mvfderiv (𝓡 2) coeS2 (γ t) (acceleration cov γ t) -
      sphereExtrinsicCovariantAccel x t) = 0 := by
    have h := hgauss (acceleration cov γ t - u)
    rwa [map_sub, hu, ← sub_eq_zero, ← inner_sub_left] at h
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hd0)
/-- Equivalence between the intrinsic Riemannian velocity energy `velocityEnergyObj (𝓡 2)` on
$\mathbb{S}^2$ and the extrinsic Euclidean integral `sphereVelocityEnergyObj`. -/
theorem velocityEnergyObj_sphere_eq {γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 γ) (t₀ tf : ℝ) :
    velocityEnergyObj (𝓡 2) γ t₀ tf =
      sphereVelocityEnergyObj (fun s ↦ (γ s : EuclideanSpace ℝ (Fin 3))) t₀ tf := by
  rw [velocityEnergyObj_eq_integral, sphereVelocityEnergyObj]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [norm_tangentSpace_sphere, mvfderiv_coe_sphere_curveVelocity hγ t]
/-- Equivalence between the intrinsic Riemannian acceleration energy `accelerationEnergyObj (𝓡 2)`
on $\mathbb{S}^2$ and the extrinsic Euclidean integral `sphereAccelerationEnergyObj`. -/
theorem accelerationEnergyObj_sphere_eq {γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 2 γ) (t₀ tf : ℝ) :
    accelerationEnergyObj (𝓡 2) γ t₀ tf =
      sphereAccelerationEnergyObj (fun s ↦ (γ s : EuclideanSpace ℝ (Fin 3))) t₀ tf := by
  have hx : ContDiff ℝ 2 (fun s ↦ (γ s : EuclideanSpace ℝ (Fin 3))) :=
    contMDiff_iff_contDiff.mp ((contMDiff_coe_sphere.of_le le_top).comp hγ)
  rw [accelerationEnergyObj_eq_integral, sphereAccelerationEnergyObj_eq_integral_covariantAccel hx
      (fun t ↦ mem_sphere_zero_iff_norm.mp (γ t).2)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [norm_tangentSpace_sphere, mvfderiv_acceleration_sphere_eq hγ t]
end SphereBenchChart
end SphereExample

/-! ### Section 4.2: Torus $\mathbb{T}^2 \subset \mathbb{E}^3$ -/
section TorusExample
/-- Torus parameterization $x(u, v) = ((c + a\cos v)\cos u, (c + a\cos v)\sin u, a\sin v)$. -/
def torusEmbedding (a c u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(c + a * Real.cos v) * Real.cos u, (c + a * Real.cos v) * Real.sin u, a * Real.sin v]
theorem torusEmbedding_def (a c u v : ℝ) : torusEmbedding a c u v =
    !₂[(c + a * Real.cos v) * Real.cos u, (c + a * Real.cos v) * Real.sin u,
      a * Real.sin v] := rfl
/-- Coordinate partial derivative $x_u = (-(c + a\cos v)\sin u, (c + a\cos v)\cos u, 0)$. -/
def torusPartialU (a c u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(c + a * Real.cos v) * Real.sin u, (c + a * Real.cos v) * Real.cos u, 0]
theorem torusPartialU_def (a c u v : ℝ) : torusPartialU a c u v =
    !₂[-(c + a * Real.cos v) * Real.sin u, (c + a * Real.cos v) * Real.cos u, 0] := rfl
/-- Coordinate partial derivative $x_v = (-a\sin v\cos u, -a\sin v\sin u, a\cos v)$ (line 488). -/
def torusPartialV (a _c u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-a * Real.sin v * Real.cos u, -a * Real.sin v * Real.sin u, a * Real.cos v]
theorem torusPartialV_def (a c u v : ℝ) : torusPartialV a c u v =
    !₂[-a * Real.sin v * Real.cos u, -a * Real.sin v * Real.sin u, a * Real.cos v] := rfl
/-- Partial derivative of `torusEmbedding` with respect to `u`. -/
theorem hasDerivAt_torusEmbedding_u (a c u v : ℝ) :
    HasDerivAt (fun u' ↦ torusEmbedding a c u' v) (torusPartialU a c u v) u :=
  hasDerivAt_vec3
    (by convert ((Real.hasDerivAt_cos u).const_mul (c + a * Real.cos v)) using 1; ring)
    ((Real.hasDerivAt_sin u).const_mul (c + a * Real.cos v)) (hasDerivAt_const u (a * Real.sin v))
/-- Partial derivative of `torusEmbedding` with respect to `v`. -/
theorem hasDerivAt_torusEmbedding_v (a c u v : ℝ) :
    HasDerivAt (fun v' ↦ torusEmbedding a c u v') (torusPartialV a c u v) v :=
  hasDerivAt_vec3
    (by convert (((Real.hasDerivAt_cos v).const_mul a).const_add c).mul_const (Real.cos u)
        using 1; ring)
    (by convert (((Real.hasDerivAt_cos v).const_mul a).const_add c).mul_const (Real.sin u)
        using 1; ring) ((Real.hasDerivAt_sin v).const_mul a)
/-- First fundamental form component $g_{uu} = \langle x_u, x_u \rangle = (c + a\cos v)^2$. -/
theorem torusMetric_uu (a c u v : ℝ) :
    inner ℝ (torusPartialU a c u v) (torusPartialU a c u v) = (c + a * Real.cos v) ^ 2 := by
  unfold torusPartialU; rw [inner_vec3]
  linear_combination (c + a * Real.cos v) ^ 2 * Real.sin_sq_add_cos_sq u
/-- First fundamental form off-diagonal component $g_{uv} = \langle x_u, x_v \rangle = 0$. -/
theorem torusMetric_uv (a c u v : ℝ) :
    inner ℝ (torusPartialU a c u v) (torusPartialV a c u v) = 0 := by
  unfold torusPartialU torusPartialV; rw [inner_vec3]; ring
/-- First fundamental form component $g_{vv} = \langle x_v, x_v \rangle = a^2$ (lines 493--500). -/
theorem torusMetric_vv (a c u v : ℝ) :
    inner ℝ (torusPartialV a c u v) (torusPartialV a c u v) = a ^ 2 := by
  unfold torusPartialV; rw [inner_vec3]; linear_combination
    a ^ 2 * Real.sin v ^ 2 * Real.sin_sq_add_cos_sq u + a ^ 2 * Real.sin_sq_add_cos_sq v
/-- Christoffel symbol $\Gamma_{uu}^v = \left(\frac{c}{a} + \cos v\right)\sin v$ (line 508). -/
def torusChristoffel_uuv (a c v : ℝ) : ℝ := (c / a + Real.cos v) * Real.sin v
theorem torusChristoffel_uuv_def (a c v : ℝ) :
    torusChristoffel_uuv a c v = (c / a + Real.cos v) * Real.sin v := rfl
/-- Christoffel symbol $\Gamma_{uv}^u = \Gamma_{vu}^u = -\frac{a\sin v}{c + a\cos v}$ (line 509). -/
def torusChristoffel_uvu (a c v : ℝ) : ℝ := -(a * Real.sin v) / (c + a * Real.cos v)
theorem torusChristoffel_uvu_def (a c v : ℝ) :
    torusChristoffel_uvu a c v = -(a * Real.sin v) / (c + a * Real.cos v) := rfl
private lemma hasDerivAt_torusMetric_uu (a c v : ℝ) : HasDerivAt (fun w ↦ (c + a * Real.cos w) ^ 2)
    (2 * (c + a * Real.cos v) * (-a * Real.sin v)) v := by
  have h : HasDerivAt (fun w ↦ c + a * Real.cos w) (-a * Real.sin v) v := by
    convert ((Real.hasDerivAt_cos v).const_mul a).const_add c using 1; ring
  convert h.pow 2 using 1; norm_num
/-- Metric-derivative formula $\Gamma_{uu}^v = -\frac{1}{2} g^{vv} \partial_v g_{uu}$ (line 508). -/
theorem torusChristoffel_uuv_eq_deriv {a : ℝ} (ha : a ≠ 0) (c v : ℝ) :
    torusChristoffel_uuv a c v =
      -(1 / (2 * a ^ 2)) * deriv (fun w ↦ (c + a * Real.cos w) ^ 2) v := by
  rw [(hasDerivAt_torusMetric_uu a c v).deriv, torusChristoffel_uuv]; field_simp
/-- Metric-derivative formula $\Gamma_{uv}^u = \frac{1}{2} g^{uu} \partial_v g_{uu}$ (line 509). -/
theorem torusChristoffel_uvu_eq_deriv {a c v : ℝ} (hr : c + a * Real.cos v ≠ 0) :
    torusChristoffel_uvu a c v =
      (1 / (2 * (c + a * Real.cos v) ^ 2)) * deriv (fun w ↦ (c + a * Real.cos w) ^ 2) v := by
  rw [(hasDerivAt_torusMetric_uu a c v).deriv, torusChristoffel_uvu]; field_simp
/-- First component $a_1(t) = \ddot{u} - \frac{2a\sin v}{c + a\cos v}\dot{u}\dot{v}$ (line 517). -/
def torusAccel1 (a c : ℝ) (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv u) t - (2 * a * Real.sin (v t) / (c + a * Real.cos (v t))) * deriv u t * deriv v t
theorem torusAccel1_def (a c : ℝ) (u v : ℝ → ℝ) (t : ℝ) : torusAccel1 a c u v t =
    deriv (deriv u) t -
      (2 * a * Real.sin (v t) / (c + a * Real.cos (v t))) * deriv u t * deriv v t := rfl
/-- Second component $a_2(t) = \ddot{v} + \frac{1}{a}\sin v(c + a\cos v)\dot{u}^2$ (line 518). -/
def torusAccel2 (a c : ℝ) (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv v) t + (1 / a) * Real.sin (v t) * (c + a * Real.cos (v t)) * (deriv u t) ^ 2
theorem torusAccel2_def (a c : ℝ) (u v : ℝ → ℝ) (t : ℝ) : torusAccel2 a c u v t =
    deriv (deriv v) t +
      (1 / a) * Real.sin (v t) * (c + a * Real.cos (v t)) * (deriv u t) ^ 2 := rfl
private lemma hasDerivAt_torusCurve (a c : ℝ) {u v : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    HasDerivAt (fun s ↦ torusEmbedding a c (u s) (v s))
      (deriv u t • torusPartialU a c (u t) (v t) +
        deriv v t • torusPartialV a c (u t) (v t)) t := by
  have hr : HasDerivAt (fun s ↦ c + a * Real.cos (v s)) (-a * Real.sin (v t) * deriv v t) t := by
    convert (((Real.hasDerivAt_cos (v t)).comp t hv.hasDerivAt).const_mul a).const_add c using 1
    · ext s; simp
    · simp; ring
  have hcos : HasDerivAt (fun s ↦ Real.cos (u s)) (-Real.sin (u t) * deriv u t) t := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cos (u t)).comp t hu.hasDerivAt
  have hsin : HasDerivAt (fun s ↦ Real.sin (u s)) (Real.cos (u t) * deriv u t) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (u t)).comp t hu.hasDerivAt
  unfold torusEmbedding
  refine (hasDerivAt_vec3 (hr.mul hcos) (hr.mul hsin)
    (((Real.hasDerivAt_sin (v t)).comp t hv.hasDerivAt).const_mul a)).congr_deriv ?_
  refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp [torusPartialU, torusPartialV] <;> ring
/-- Squared speed $\|\dot{x}(t)\|^2 = (c + a\cos v(t))^2 \dot{u}(t)^2 + a^2 \dot{v}(t)^2$. -/
theorem torus_speed_sq_eq (a c : ℝ) {u v : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    ‖deriv (fun s ↦ torusEmbedding a c (u s) (v s)) t‖ ^ 2 =
      (c + a * Real.cos (v t)) ^ 2 * (deriv u t) ^ 2 + a ^ 2 * (deriv v t) ^ 2 := by
  rw [(hasDerivAt_torusCurve a c hu hv).deriv, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right,
    real_inner_comm (torusPartialU a c (u t) (v t)) (torusPartialV a c (u t) (v t)),
    torusMetric_uu, torusMetric_uv, torusMetric_vv]; simp only [conj_trivial]; ring
/-- Velocity-energy objective $F_1 = \int_0^{t_f} \|\dot{x}(t)\|^2\,dt$ on $\mathbb{T}^2$. -/
def torusVelocityEnergyObj (a c tf : ℝ) (u v : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tf, ((c + a * Real.cos (v t)) ^ 2 * (deriv u t) ^ 2 + a ^ 2 * (deriv v t) ^ 2)
theorem torusVelocityEnergyObj_def (a c tf : ℝ) (u v : ℝ → ℝ) :
    torusVelocityEnergyObj a c tf u v = ∫ t in (0 : ℝ)..tf,
      ((c + a * Real.cos (v t)) ^ 2 * (deriv u t) ^ 2 + a ^ 2 * (deriv v t) ^ 2) := rfl
/-- Equivalence of `torusVelocityEnergyObj` and $\int_0^{t_f} \|\dot{x}(t)\|^2\,dt$ on
$\mathbb{T}^2$. -/
theorem torusVelocityEnergyObj_eq_integral_speed_sq (a c tf : ℝ) {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    torusVelocityEnergyObj a c tf u v =
      ∫ t in (0 : ℝ)..tf, ‖deriv (fun s ↦ torusEmbedding a c (u s) (v s)) t‖ ^ 2 := by
  rw [torusVelocityEnergyObj_def]
  exact intervalIntegral.integral_congr fun t _ ↦
    (torus_speed_sq_eq a c (diff_of_contDiff hu t) (diff_of_contDiff hv t)).symm
/-- Acceleration-energy objective $F_2 = \int_0^{t_f} (a_1^2 + a_2^2)\,dt$ on $\mathbb{T}^2$. -/
def torusAccelerationEnergyObj (a c tf : ℝ) (u v : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tf, (torusAccel1 a c u v t ^ 2 + torusAccel2 a c u v t ^ 2)
theorem torusAccelerationEnergyObj_def (a c tf : ℝ) (u v : ℝ → ℝ) :
    torusAccelerationEnergyObj a c tf u v =
      ∫ t in (0 : ℝ)..tf, (torusAccel1 a c u v t ^ 2 + torusAccel2 a c u v t ^ 2) := rfl
/-- Extrinsic covariant acceleration
$\nabla_t \dot{x}(t) = a_1(t)\,x_u + a_2(t)\,x_v$ on $\mathbb{T}^2 \subset \mathbb{E}^3$. -/
def torusExtrinsicCovariantAccel (a c : ℝ) (u v : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  torusAccel1 a c u v t • torusPartialU a c (u t) (v t) +
    torusAccel2 a c u v t • torusPartialV a c (u t) (v t)
theorem torusExtrinsicCovariantAccel_def (a c : ℝ) (u v : ℝ → ℝ) (t : ℝ) :
    torusExtrinsicCovariantAccel a c u v t =
      torusAccel1 a c u v t • torusPartialU a c (u t) (v t) +
        torusAccel2 a c u v t • torusPartialV a c (u t) (v t) := rfl
private def torusDerivU (a c u v u' v' : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a * Real.sin v * Real.sin u * v' - (c + a * Real.cos v) * Real.cos u * u',
    -a * Real.sin v * Real.cos u * v' - (c + a * Real.cos v) * Real.sin u * u', 0]
private def torusDerivV (a u v u' v' : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-a * Real.cos v * Real.cos u * v' + a * Real.sin v * Real.sin u * u',
    -a * Real.cos v * Real.sin u * v' - a * Real.sin v * Real.cos u * u', -a * Real.sin v * v']
private lemma hasDerivAt_torusPartials (a c : ℝ) {u v : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    HasDerivAt (fun s ↦ torusPartialU a c (u s) (v s))
      (torusDerivU a c (u t) (v t) (deriv u t) (deriv v t)) t ∧
    HasDerivAt (fun s ↦ torusPartialV a c (u s) (v s))
      (torusDerivV a (u t) (v t) (deriv u t) (deriv v t)) t := by
  have hr : HasDerivAt (fun s ↦ c + a * Real.cos (v s)) (-a * Real.sin (v t) * deriv v t) t := by
    convert (((Real.hasDerivAt_cos (v t)).comp t hv.hasDerivAt).const_mul a).const_add c using 1
    · ext s; simp
    · simp; ring
  have hcu : HasDerivAt (fun s ↦ Real.cos (u s)) (-Real.sin (u t) * deriv u t) t := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cos (u t)).comp t hu.hasDerivAt
  have hsu : HasDerivAt (fun s ↦ Real.sin (u s)) (Real.cos (u t) * deriv u t) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (u t)).comp t hu.hasDerivAt
  have hcv : HasDerivAt (fun s ↦ Real.cos (v s)) (-Real.sin (v t) * deriv v t) t := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cos (v t)).comp t hv.hasDerivAt
  have hsv : HasDerivAt (fun s ↦ Real.sin (v s)) (Real.cos (v t) * deriv v t) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (v t)).comp t hv.hasDerivAt
  refine ⟨(hasDerivAt_vec3 (hr.neg.mul hsu) (hr.mul hcu) (hasDerivAt_const t 0)).congr_deriv ?_,
    (hasDerivAt_vec3 ((hsv.const_mul (-a)).mul hcu) ((hsv.const_mul (-a)).mul hsu)
      (hcv.const_mul a)).congr_deriv ?_⟩
  · refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp [torusDerivU] <;> ring
  · refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp [torusDerivV] <;> ring
/-- Orthogonal projection property on $\mathbb{T}^2$: $\ddot{x}(t) - \nabla_t\dot{x}(t)$ is
orthogonal to the coordinate tangent frame $\{x_u, x_v\}$. -/
theorem torusExtrinsicCovariantAccel_isOrthProj {a c : ℝ} {u v : ℝ → ℝ} {t : ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (ha : a ≠ 0)
    (hr : c + a * Real.cos (v t) ≠ 0) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ torusEmbedding a c (u s) (v s)
    inner ℝ (deriv (deriv γ) t - torusExtrinsicCovariantAccel a c u v t)
        (torusPartialU a c (u t) (v t)) = 0 ∧
      inner ℝ (deriv (deriv γ) t - torusExtrinsicCovariantAccel a c u v t)
        (torusPartialV a c (u t) (v t)) = 0 := by
  intro γ
  have hdu := (diff_of_contDiff (contDiff_deriv_succ hu) t).hasDerivAt
  have hdv := (diff_of_contDiff (contDiff_deriv_succ hv) t).hasDerivAt
  obtain ⟨hdU, hdV⟩ := hasDerivAt_torusPartials a c (diff_of_contDiff hu t) (diff_of_contDiff hv t)
  have hγ1 : (deriv u • fun s ↦ torusPartialU a c (u s) (v s)) +
      (deriv v • fun s ↦ torusPartialV a c (u s) (v s)) = deriv γ := funext fun s ↦
    (hasDerivAt_torusCurve a c (diff_of_contDiff hu s) (diff_of_contDiff hv s)).deriv.symm
  have hγ2 := ((hdu.smul hdU).add (hdv.smul hdV)).deriv
  rw [hγ1] at hγ2
  set xU := torusPartialU a c (u t) (v t); set xV := torusPartialV a c (u t) (v t)
  set dU := torusDerivU a c (u t) (v t) (deriv u t) (deriv v t)
  set dV := torusDerivV a (u t) (v t) (deriv u t) (deriv v t)
  have hdUU : inner ℝ dU xU = -a * (c + a * Real.cos (v t)) * Real.sin (v t) * deriv v t := by
    dsimp only [dU, xU, torusDerivU, torusPartialU]; rw [inner_vec3]; linear_combination
      -a * (c + a * Real.cos (v t)) * Real.sin (v t) * deriv v t * Real.sin_sq_add_cos_sq (u t)
  have hdVU : inner ℝ dV xU = -a * (c + a * Real.cos (v t)) * Real.sin (v t) * deriv u t := by
    dsimp only [dV, xU, torusDerivV, torusPartialU]; rw [inner_vec3]; linear_combination
      -a * (c + a * Real.cos (v t)) * Real.sin (v t) * deriv u t * Real.sin_sq_add_cos_sq (u t)
  have hdUV : inner ℝ dU xV = a * (c + a * Real.cos (v t)) * Real.sin (v t) * deriv u t := by
    dsimp only [dU, xV, torusDerivU, torusPartialV]; rw [inner_vec3]; linear_combination
      a * (c + a * Real.cos (v t)) * Real.sin (v t) * deriv u t * Real.sin_sq_add_cos_sq (u t)
  have hdVV : inner ℝ dV xV = 0 := by
    dsimp only [dV, xV, torusDerivV, torusPartialV]; rw [inner_vec3]; linear_combination
      a ^ 2 * Real.cos (v t) * Real.sin (v t) * deriv v t * Real.sin_sq_add_cos_sq (u t)
  rw [show deriv (deriv γ) t - torusExtrinsicCovariantAccel a c u v t =
      (deriv (deriv u) t - torusAccel1 a c u v t) • xU + deriv u t • dU +
      ((deriv (deriv v) t - torusAccel2 a c u v t) • xV + deriv v t • dV) from by
    rw [hγ2, torusExtrinsicCovariantAccel]; module]
  refine ⟨?_, ?_⟩
  · simp only [inner_add_left, inner_smul_left, hdUU, hdVU, conj_trivial]; dsimp only [xU, xV]
    rw [real_inner_comm (torusPartialU a c (u t) (v t)) (torusPartialV a c (u t) (v t)),
      torusMetric_uu, torusMetric_uv]; unfold torusAccel1; field_simp; ring
  · simp only [inner_add_left, inner_smul_left, hdUV, hdVV, conj_trivial]; dsimp only [xU, xV]
    rw [torusMetric_uv, torusMetric_vv]; unfold torusAccel2; field_simp; ring
/-- Squared Riemannian norm $\|\nabla_t \dot{x}(t)\|^2 = (c + a\cos v(t))^2 a_1(t)^2 + a^2 a_2(t)^2$
of the tangential covariant acceleration on $\mathbb{T}^2$. -/
theorem torus_norm_sq_covariantAccel (a c : ℝ) (u v : ℝ → ℝ) (t : ℝ) :
    ‖torusExtrinsicCovariantAccel a c u v t‖ ^ 2 =
      (c + a * Real.cos (v t)) ^ 2 * torusAccel1 a c u v t ^ 2 +
        a ^ 2 * torusAccel2 a c u v t ^ 2 := by
  rw [torusExtrinsicCovariantAccel, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_comm (torusPartialU a c (u t) (v t)) (torusPartialV a c (u t) (v t)),
    torusMetric_uu, torusMetric_uv, torusMetric_vv]; simp only [conj_trivial]; ring
/-- True Riemannian acceleration-energy objective
$F_2^{\mathrm{Riem}}(u, v) = \int_0^{t_f} \|\nabla_t \dot{x}(t)\|^2\,dt
= \int_0^{t_f} \bigl((c + a\cos v(t))^2 a_1(t)^2 + a^2 a_2(t)^2\bigr)\,dt$
on $\mathbb{T}^2$, repairing the missing metric weights in `torusAccelerationEnergyObj`
(lines 524 and 718--719). -/
def torusRiemannianAccelerationEnergyObj (a c tf : ℝ) (u v : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tf, ((c + a * Real.cos (v t)) ^ 2 * torusAccel1 a c u v t ^ 2 +
    a ^ 2 * torusAccel2 a c u v t ^ 2)
theorem torusRiemannianAccelerationEnergyObj_def (a c tf : ℝ) (u v : ℝ → ℝ) :
    torusRiemannianAccelerationEnergyObj a c tf u v = ∫ t in (0 : ℝ)..tf,
      ((c + a * Real.cos (v t)) ^ 2 * torusAccel1 a c u v t ^ 2 +
        a ^ 2 * torusAccel2 a c u v t ^ 2) := rfl
/-- Equivalence of `torusRiemannianAccelerationEnergyObj` and
$\int_0^{t_f} \|\nabla_t\dot{x}(t)\|^2\,dt$. -/
theorem torusRiemannianAccelerationEnergyObj_eq_integral_covariantAccel (a c tf : ℝ) (u v : ℝ → ℝ) :
    torusRiemannianAccelerationEnergyObj a c tf u v =
      ∫ t in (0 : ℝ)..tf, ‖torusExtrinsicCovariantAccel a c u v t‖ ^ 2 :=
  intervalIntegral.integral_congr fun t _ ↦ (torus_norm_sq_covariantAccel a c u v t).symm
/-- **Metric-weight discrepancy disproof on $\mathbb{T}^2$**: for any torus radii
$0 < a < c$, there exists a smooth regular curve $(u, v)$ on $\mathbb{T}^2$ for which the true
Riemannian squared acceleration norm $\|\nabla_t \dot{x}(0)\|^2 = (c + a\cos v(0))^2 a_1(0)^2 +
a^2 a_2(0)^2$ differs from $a_1(0)^2 + a_2(0)^2$ and `torusRiemannianAccelerationEnergyObj`
differs from `torusAccelerationEnergyObj` (refuting lines 524 and 718--719). -/
theorem exists_torus_accel_norm_sq_ne_sum_sq {a c : ℝ} (ha : 0 < a) (hc : a < c) :
    ∃ u v : ℝ → ℝ, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
      (∀ t, c + a * Real.cos (v t) ≠ 0) ∧
      ‖torusExtrinsicCovariantAccel a c u v 0‖ ^ 2 ≠
        torusAccel1 a c u v 0 ^ 2 + torusAccel2 a c u v 0 ^ 2 ∧
      torusRiemannianAccelerationEnergyObj a c 1 u v ≠
        torusAccelerationEnergyObj a c 1 u v := by
  let u : ℝ → ℝ := fun t ↦ t ^ 2 / 2
  have hdu : deriv u = fun t ↦ t := funext fun t ↦
    (by convert (hasDerivAt_pow 2 t).div_const 2 using 1; norm_num : HasDerivAt u t t).deriv
  have hconst : ∀ v₀ : ℝ, Real.sin v₀ = 0 → c + a * Real.cos v₀ ≠ 0 →
      (c + a * Real.cos v₀) ^ 2 ≠ 1 → let v : ℝ → ℝ := fun _ ↦ v₀
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ (∀ t, c + a * Real.cos (v t) ≠ 0) ∧
        ‖torusExtrinsicCovariantAccel a c u v 0‖ ^ 2 ≠
          torusAccel1 a c u v 0 ^ 2 + torusAccel2 a c u v 0 ^ 2 ∧
        torusRiemannianAccelerationEnergyObj a c 1 u v ≠
          torusAccelerationEnergyObj a c 1 u v := by
    intro v₀ hsv hr hr2 v
    have ha1 : ∀ t, torusAccel1 a c u v t = 1 := fun t ↦ by simp [torusAccel1, hdu, v, hsv]
    have ha2 : ∀ t, torusAccel2 a c u v t = 0 := fun t ↦ by simp [torusAccel2, v, hsv]
    refine ⟨by dsimp [u]; fun_prop, contDiff_const, fun _ ↦ hr, ?_, ?_⟩
    · rw [torus_norm_sq_covariantAccel, ha1 0, ha2 0]; simpa [v] using hr2
    · rw [torusRiemannianAccelerationEnergyObj, torusAccelerationEnergyObj]
      simp_rw [ha1, ha2]; simpa [v] using hr2
  by_cases hca : c + a = 1
  · exact ⟨u, fun _ ↦ Real.pi, hconst Real.pi Real.sin_pi (by rw [Real.cos_pi]; linarith)
      (by rw [Real.cos_pi]; intro hsq; nlinarith)⟩
  · exact ⟨u, fun _ ↦ 0, hconst 0 Real.sin_zero (by rw [Real.cos_zero]; linarith) (by
      rw [Real.cos_zero]; intro hsq; rcases sq_eq_one_iff.mp hsq with h1 | h1
      · exact hca (by linarith)
      · linarith)⟩
/-- Cubic Hermite polynomial $u(t) = (1 - 2\pi)t^3 + (3\pi - 2)t^2 + t$ (line 549). -/
def torusBenchmarkU (t : ℝ) : ℝ := (1 - 2 * Real.pi) * t ^ 3 + (3 * Real.pi - 2) * t ^ 2 + t
/-- Cubic Hermite polynomial $v(t) = (-1 - \pi)t^3 + (\tfrac{3\pi}{2} + 1)t^2$ (line 549). -/
def torusBenchmarkV (t : ℝ) : ℝ := (-1 - Real.pi) * t ^ 3 + (3 * Real.pi / 2 + 1) * t ^ 2
/-- Clamped boundary conditions $(0, 0, 1, 0)$ to $(\pi, \pi/2, 0, -1)$ on $\mathbb{T}^2$. -/
theorem torusBenchmark_boundary :
    ContDiff ℝ ∞ torusBenchmarkU ∧ ContDiff ℝ ∞ torusBenchmarkV ∧
    torusBenchmarkU 0 = 0 ∧ torusBenchmarkV 0 = 0 ∧
    deriv torusBenchmarkU 0 = 1 ∧ deriv torusBenchmarkV 0 = 0 ∧
    torusBenchmarkU 1 = Real.pi ∧ torusBenchmarkV 1 = Real.pi / 2 ∧
    deriv torusBenchmarkU 1 = 0 ∧ deriv torusBenchmarkV 1 = -1 := by
  have hu_eq : torusBenchmarkU = fun s ↦ 0 + 1 * s + (3 * Real.pi - 2) * s ^ 2 +
      (1 - 2 * Real.pi) * s ^ 3 := funext fun _ ↦ by unfold torusBenchmarkU; ring
  have hv_eq : torusBenchmarkV = fun s ↦ 0 + 0 * s + (3 * Real.pi / 2 + 1) * s ^ 2 +
      (-1 - Real.pi) * s ^ 3 := funext fun _ ↦ by unfold torusBenchmarkV; ring
  have hdu : ∀ t, HasDerivAt torusBenchmarkU (3 * (1 - 2 * Real.pi) * t ^ 2 +
      2 * (3 * Real.pi - 2) * t + 1) t := fun t ↦ by
    rw [hu_eq]
    convert hasDerivAt_poly3 (0 : ℝ) 1 (3 * Real.pi - 2) (1 - 2 * Real.pi) t using 1; ring
  have hdv : ∀ t, HasDerivAt torusBenchmarkV (3 * (-1 - Real.pi) * t ^ 2 +
      2 * (3 * Real.pi / 2 + 1) * t) t := fun t ↦ by
    rw [hv_eq]
    convert hasDerivAt_poly3 (0 : ℝ) 0 (3 * Real.pi / 2 + 1) (-1 - Real.pi) t using 1; ring
  refine ⟨by unfold torusBenchmarkU; fun_prop, by unfold torusBenchmarkV; fun_prop,
    by simp [torusBenchmarkU], by simp [torusBenchmarkV], by simp [(hdu 0).deriv],
    by simp [(hdv 0).deriv], by simp only [torusBenchmarkU]; ring,
    by simp only [torusBenchmarkV]; ring, by simp only [(hdu 1).deriv]; ring,
    by simp only [(hdv 1).deriv]; ring⟩
end TorusExample

/-! ### Appendix B: Torus Euler--Lagrange equations and 8D first-order ODE -/
section AppendixBTorusEL
/-- Coefficient $p(v) := \frac{2a\sin v}{c + a\cos v}$ in Appendix B (line 716). -/
def torusP (a c v : ℝ) : ℝ := 2 * a * Real.sin v / (c + a * Real.cos v)
theorem torusP_def (a c v : ℝ) : torusP a c v = 2 * a * Real.sin v / (c + a * Real.cos v) := rfl
/-- Coefficient $q(v) := \sin v \left(\frac{c}{a} + \cos v\right)$ in Appendix B (line 716). -/
def torusQ (a c v : ℝ) : ℝ := Real.sin v * (c / a + Real.cos v)
theorem torusQ_def (a c v : ℝ) : torusQ a c v = Real.sin v * (c / a + Real.cos v) := rfl
/-- Radius profile $r(v) := c + a\cos v$ in Appendix B (line 716). -/
def torusR (a c v : ℝ) : ℝ := c + a * Real.cos v
theorem torusR_def (a c v : ℝ) : torusR a c v = c + a * Real.cos v := rfl
/-- First $v$-derivative $p'(v) = \frac{2a(c\cos v + a)}{(c + a\cos v)^2}$. -/
def torusP' (a c v : ℝ) : ℝ := 2 * a * (c * Real.cos v + a) / (c + a * Real.cos v) ^ 2
/-- Second $v$-derivative $p''(v) = \frac{2a\sin v\,(2a^2 - c^2 + a c\cos v)}{(c + a\cos v)^3}$. -/
def torusP'' (a c v : ℝ) : ℝ :=
  2 * a * Real.sin v * (2 * a ^ 2 - c ^ 2 + a * c * Real.cos v) / (c + a * Real.cos v) ^ 3

/-- First $v$-derivative $q'(v) = \frac{c}{a}\cos v + \cos^2 v - \sin^2 v$. -/
def torusQ' (a c v : ℝ) : ℝ := (c / a) * Real.cos v + Real.cos v ^ 2 - Real.sin v ^ 2
/-- Second $v$-derivative $q''(v) = -\sin v \left(\frac{c}{a} + 4\cos v\right)$. -/
def torusQ'' (a c v : ℝ) : ℝ := -Real.sin v * (c / a + 4 * Real.cos v)
private lemma hasDerivAt_torusR (a c v : ℝ) : HasDerivAt (torusR a c) (-a * Real.sin v) v := by
  unfold torusR; convert ((Real.hasDerivAt_cos v).const_mul a).const_add c using 1; ring
private lemma hasDerivAt_torusP {a c v : ℝ} (hr : c + a * Real.cos v ≠ 0) :
    HasDerivAt (torusP a c) (torusP' a c v) v := by
  refine (((Real.hasDerivAt_sin v).const_mul (2 * a)).div
    (hasDerivAt_torusR a c v) hr).congr_deriv ?_
  unfold torusP' torusR; field_simp; linear_combination a ^ 2 * Real.sin_sq_add_cos_sq v
private lemma hasDerivAt_torusP' {a c v : ℝ} (hr : c + a * Real.cos v ≠ 0) :
    HasDerivAt (torusP' a c) (torusP'' a c v) v := by
  have hnum : HasDerivAt (fun w ↦ 2 * a * (c * Real.cos w + a)) (2 * a * (-c * Real.sin v)) v := by
    convert (((Real.hasDerivAt_cos v).const_mul c).add_const a).const_mul (2 * a) using 1; ring
  refine (hnum.div (hasDerivAt_torusMetric_uu a c v) (pow_ne_zero 2 hr)).congr_deriv ?_
  unfold torusP''; field_simp; ring
private lemma hasDerivAt_torusQ (a c v : ℝ) : HasDerivAt (torusQ a c) (torusQ' a c v) v := by
  unfold torusQ torusQ'
  convert (Real.hasDerivAt_sin v).mul ((Real.hasDerivAt_cos v).const_add (c / a)) using 1; ring
private lemma hasDerivAt_torusQ' (a c v : ℝ) : HasDerivAt (torusQ' a c) (torusQ'' a c v) v := by
  unfold torusQ' torusQ''
  convert (((Real.hasDerivAt_cos v).const_mul (c / a)).add ((Real.hasDerivAt_cos v).pow 2)).sub
    ((Real.hasDerivAt_sin v).pow 2) using 1; norm_num; ring
/-- Identity $r(v) r'(v) = -a^2 q(v)$ relating lines 732 and 744 in Appendix B. -/
theorem torusR_mul_deriv_eq_neg_sq_mul_torusQ {a : ℝ} (ha : a ≠ 0) (c v : ℝ) :
    torusR a c v * (-a * Real.sin v) = -(a ^ 2 * torusQ a c v) := by
  unfold torusR torusQ; field_simp
private def torusCubicsIntegrand (a c lam v u1 v1 u2 v2 : ℝ) : ℝ :=
  (u2 - torusP a c v * u1 * v1) ^ 2 + (v2 + torusQ a c v * u1 ^ 2) ^ 2 +
    lam * (torusR a c v ^ 2 * u1 ^ 2 + a ^ 2 * v1 ^ 2)
/-- Weighted-sum cubics-in-tension functional $F(u, v)$ on $\mathbb{T}^2$ (line 719). -/
def torusCubicsInTensionObj (a c lam T : ℝ) (u v : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ((deriv (deriv u) t - torusP a c (v t) * deriv u t * deriv v t) ^ 2 +
    (deriv (deriv v) t + torusQ a c (v t) * (deriv u t) ^ 2) ^ 2 +
    lam * (torusR a c (v t) ^ 2 * (deriv u t) ^ 2 + a ^ 2 * (deriv v t) ^ 2))
theorem torusCubicsInTensionObj_def (a c lam T : ℝ) (u v : ℝ → ℝ) :
    torusCubicsInTensionObj a c lam T u v =
      ∫ t in (0 : ℝ)..T, ((deriv (deriv u) t - torusP a c (v t) * deriv u t * deriv v t) ^ 2 +
        (deriv (deriv v) t + torusQ a c (v t) * (deriv u t) ^ 2) ^ 2 +
        lam * (torusR a c (v t) ^ 2 * (deriv u t) ^ 2 + a ^ 2 * (deriv v t) ^ 2)) := rfl
/-- Fourth-order Euler--Lagrange operator in $u$ on $\mathbb{T}^2$ (lines 731--732). -/
def torusEulerLagrangeU (a c lam : ℝ) (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv^[4] u t - (torusP a c (v t) ^ 2 + torusP' a c (v t)) * deriv (deriv u) t * (deriv v t) ^ 2 -
    (torusP a c (v t) + 2 * torusQ a c (v t)) * deriv (deriv u) t * deriv (deriv v) t -
    (torusP'' a c (v t) + 2 * torusP a c (v t) * torusP' a c (v t)) * deriv u t * (deriv v t) ^ 3 -
    (2 * torusP a c (v t) ^ 2 + 3 * torusP' a c (v t) + 2 * torusQ' a c (v t)) *
      deriv u t * deriv v t * deriv (deriv v) t -
    (torusP a c (v t) + 2 * torusQ a c (v t)) * deriv u t * deriv^[3] v t -
    4 * torusQ a c (v t) * torusQ' a c (v t) * (deriv u t) ^ 3 * deriv v t -
    6 * torusQ a c (v t) ^ 2 * (deriv u t) ^ 2 * deriv (deriv u) t -
    2 * lam * torusR a c (v t) * (-a * Real.sin (v t)) * deriv u t * deriv v t -
    lam * torusR a c (v t) ^ 2 * deriv (deriv u) t
theorem torusEulerLagrangeU_def (a c lam : ℝ) (u v : ℝ → ℝ) (t : ℝ) :
    torusEulerLagrangeU a c lam u v t = deriv^[4] u t -
      (torusP a c (v t) ^ 2 + torusP' a c (v t)) * deriv (deriv u) t * (deriv v t) ^ 2 -
      (torusP a c (v t) + 2 * torusQ a c (v t)) * deriv (deriv u) t * deriv (deriv v) t -
      (torusP'' a c (v t) + 2 * torusP a c (v t) * torusP' a c (v t)) *
        deriv u t * (deriv v t) ^ 3 -
      (2 * torusP a c (v t) ^ 2 + 3 * torusP' a c (v t) + 2 * torusQ' a c (v t)) *
        deriv u t * deriv v t * deriv (deriv v) t -
      (torusP a c (v t) + 2 * torusQ a c (v t)) * deriv u t * deriv^[3] v t -
      4 * torusQ a c (v t) * torusQ' a c (v t) * (deriv u t) ^ 3 * deriv v t -
      6 * torusQ a c (v t) ^ 2 * (deriv u t) ^ 2 * deriv (deriv u) t -
      2 * lam * torusR a c (v t) * (-a * Real.sin (v t)) * deriv u t * deriv v t -
      lam * torusR a c (v t) ^ 2 * deriv (deriv u) t := rfl
/-- Exact fourth-order Euler--Lagrange operator in $v$ on $\mathbb{T}^2$ ($+\dot{u}^2\ddot{v}$). -/
def torusEulerLagrangeV_exact (a c lam : ℝ) (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv^[4] v t + (torusQ'' a c (v t) - torusP a c (v t) * torusP' a c (v t)) *
      (deriv u t) ^ 2 * (deriv v t) ^ 2 +
    (2 * torusQ' a c (v t) - torusP a c (v t) ^ 2) *
      (2 * deriv u t * deriv (deriv u) t * deriv v t + (deriv u t) ^ 2 * deriv (deriv v) t) +
    (torusP a c (v t) + 2 * torusQ a c (v t)) *
      ((deriv (deriv u) t) ^ 2 + deriv u t * deriv^[3] u t) +
    torusQ a c (v t) * torusQ' a c (v t) * (deriv u t) ^ 4 +
    lam * torusR a c (v t) * (-a * Real.sin (v t)) * (deriv u t) ^ 2 -
    lam * a ^ 2 * deriv (deriv v) t
theorem torusEulerLagrangeV_exact_def (a c lam : ℝ) (u v : ℝ → ℝ) (t : ℝ) :
    torusEulerLagrangeV_exact a c lam u v t = deriv^[4] v t +
      (torusQ'' a c (v t) - torusP a c (v t) * torusP' a c (v t)) *
        (deriv u t) ^ 2 * (deriv v t) ^ 2 +
      (2 * torusQ' a c (v t) - torusP a c (v t) ^ 2) *
        (2 * deriv u t * deriv (deriv u) t * deriv v t + (deriv u t) ^ 2 * deriv (deriv v) t) +
      (torusP a c (v t) + 2 * torusQ a c (v t)) *
        ((deriv (deriv u) t) ^ 2 + deriv u t * deriv^[3] u t) +
      torusQ a c (v t) * torusQ' a c (v t) * (deriv u t) ^ 4 +
      lam * torusR a c (v t) * (-a * Real.sin (v t)) * (deriv u t) ^ 2 -
      lam * a ^ 2 * deriv (deriv v) t := rfl
/-- Printed fourth-order Euler--Lagrange expression in $v$ (line 733), with $-\dot{u}^2\ddot{v}$. -/
def torusEulerLagrangeV_paper (a c lam : ℝ) (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  torusEulerLagrangeV_exact a c lam u v t -
    2 * (2 * torusQ' a c (v t) - torusP a c (v t) ^ 2) * (deriv u t) ^ 2 * deriv (deriv v) t
theorem torusEulerLagrangeV_paper_def (a c lam : ℝ) (u v : ℝ → ℝ) (t : ℝ) :
    torusEulerLagrangeV_paper a c lam u v t = torusEulerLagrangeV_exact a c lam u v t -
      2 * (2 * torusQ' a c (v t) - torusP a c (v t) ^ 2) *
        (deriv u t) ^ 2 * deriv (deriv v) t := rfl
/-- Exact difference between `torusEulerLagrangeV_paper` and `torusEulerLagrangeV_exact`. -/
theorem torusEulerLagrangeV_paper_sub_exact (a c lam : ℝ) (u v : ℝ → ℝ) (t : ℝ) :
    torusEulerLagrangeV_paper a c lam u v t - torusEulerLagrangeV_exact a c lam u v t =
      -2 * (2 * torusQ' a c (v t) - torusP a c (v t) ^ 2) *
        (deriv u t) ^ 2 * deriv (deriv v) t := by unfold torusEulerLagrangeV_paper; ring
private lemma deriv_add_const_mul {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (c t : ℝ) : deriv (fun s ↦ f s + c * g s) t = deriv f t + c * deriv g t := by
  rw [deriv_fun_add (hf t) ((hg t).const_mul c), deriv_const_mul c (hg t)]
private lemma deriv2_add_const_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (c t : ℝ) :
    deriv (deriv (fun s ↦ f s + c * g s)) t = deriv (deriv f) t + c * deriv (deriv g) t := by
  rw [show deriv (fun s ↦ f s + c * g s) = fun s ↦ deriv f s + c * deriv g s from
        funext fun s ↦ deriv_add_const_mul (diff_of_contDiff hf) (diff_of_contDiff hg) c s,
      deriv_add_const_mul (diff_of_contDiff (contDiff_deriv_succ hf))
        (diff_of_contDiff (contDiff_deriv_succ hg)) c t]
private lemma hasDerivAt_iter2 {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (t : ℝ) :
    HasDerivAt (deriv (deriv f)) (deriv^[3] f t) t := by
  simpa [Function.iterate_succ_apply'] using
    (diff_of_contDiff (contDiff_deriv_succ (contDiff_deriv_succ hf)) t).hasDerivAt
private lemma hasDerivAt_iter3 {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (t : ℝ) :
    HasDerivAt (deriv^[3] f) (deriv^[4] f t) t := by
  have h3 : Differentiable ℝ (deriv (deriv (deriv f))) :=
    diff_of_contDiff (contDiff_deriv_succ (contDiff_deriv_succ (contDiff_deriv_succ hf)))
  simpa [Function.iterate_succ_apply'] using (h3 t).hasDerivAt
private lemma hasDerivAt_affine0 (x y : ℝ) : HasDerivAt (fun eps ↦ x + eps * y) y 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
private lemma hasDerivAt_affine0_sq (x y : ℝ) :
    HasDerivAt (fun eps ↦ (x + eps * y) ^ 2) (2 * x * y) 0 := by
  convert (hasDerivAt_affine0 x y).pow 2 using 1; norm_num
private def torusVarIntegrandDeriv (a c lam : ℝ) (u v eta zeta : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * ((deriv (deriv u) t - torusP a c (v t) * deriv u t * deriv v t) *
        (deriv (deriv eta) t - torusP' a c (v t) * deriv u t * deriv v t * zeta t -
          torusP a c (v t) * deriv v t * deriv eta t -
          torusP a c (v t) * deriv u t * deriv zeta t) +
      (deriv (deriv v) t + torusQ a c (v t) * (deriv u t) ^ 2) *
        (deriv (deriv zeta) t + torusQ' a c (v t) * (deriv u t) ^ 2 * zeta t +
          2 * torusQ a c (v t) * deriv u t * deriv eta t) +
      lam * (torusR a c (v t) * (-a * Real.sin (v t)) * (deriv u t) ^ 2 * zeta t +
        torusR a c (v t) ^ 2 * deriv u t * deriv eta t + a ^ 2 * deriv v t * deriv zeta t))
private lemma hasDerivAt_torus_variation_integrand {a c lam : ℝ} {u v eta zeta : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (heta : ContDiff ℝ 2 eta)
    (hzeta : ContDiff ℝ 2 zeta) (t : ℝ) (hr : c + a * Real.cos (v t) ≠ 0) :
    HasDerivAt (fun eps ↦ torusCubicsIntegrand a c lam (v t + eps * zeta t)
        (deriv (fun s ↦ u s + eps * eta s) t) (deriv (fun s ↦ v s + eps * zeta s) t)
        (deriv (deriv (fun s ↦ u s + eps * eta s)) t)
        (deriv (deriv (fun s ↦ v s + eps * zeta s)) t))
      (torusVarIntegrandDeriv a c lam u v eta zeta t) 0 := by
  unfold torusCubicsIntegrand
  simp_rw [deriv_add_const_mul (diff_of_contDiff hu) (diff_of_contDiff heta),
    deriv2_add_const_mul hu heta,
    deriv_add_const_mul (diff_of_contDiff hv) (diff_of_contDiff hzeta),
    deriv2_add_const_mul hv hzeta]
  have hv_eps := hasDerivAt_affine0 (v t) (zeta t)
  have hu1_sq := hasDerivAt_affine0_sq (deriv u t) (deriv eta t)
  have hp_eps : HasDerivAt (fun eps ↦ torusP a c (v t + eps * zeta t))
      (torusP' a c (v t) * zeta t) 0 :=
    by simpa [Function.comp_def] using (hasDerivAt_torusP (by simpa using hr)).comp 0 hv_eps
  have hq_eps : HasDerivAt (fun eps ↦ torusQ a c (v t + eps * zeta t))
      (torusQ' a c (v t) * zeta t) 0 :=
    by simpa [Function.comp_def] using (hasDerivAt_torusQ a c (v t + 0 * zeta t)).comp 0 hv_eps
  have hr_eps : HasDerivAt (fun eps ↦ torusR a c (v t + eps * zeta t))
      (-a * Real.sin (v t) * zeta t) 0 :=
    by simpa [Function.comp_def] using (hasDerivAt_torusR a c (v t + 0 * zeta t)).comp 0 hv_eps
  have hA := (hasDerivAt_affine0 (deriv (deriv u) t) (deriv (deriv eta) t)).sub
    ((hp_eps.mul (hasDerivAt_affine0 (deriv u t) (deriv eta t))).mul
      (hasDerivAt_affine0 (deriv v t) (deriv zeta t)))
  have hB := (hasDerivAt_affine0 (deriv (deriv v) t) (deriv (deriv zeta) t)).add (hq_eps.mul hu1_sq)
  have hC := (hasDerivAt_const (0 : ℝ) lam).mul (((hr_eps.pow 2).mul hu1_sq).add
    ((hasDerivAt_const (0 : ℝ) (a ^ 2)).mul (hasDerivAt_affine0_sq (deriv v t) (deriv zeta t))))
  refine (((hA.pow 2).add (hB.pow 2)).add hC).congr_deriv ?_; unfold torusVarIntegrandDeriv
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, zero_mul, add_zero, zero_add]
  ring
private lemma torus_pointwise_el_identity {a c lam : ℝ} {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v) (hr : ∀ t, c + a * Real.cos (v t) ≠ 0) :
    let A : ℝ → ℝ := fun t ↦ deriv (deriv u) t - torusP a c (v t) * deriv u t * deriv v t
    let B : ℝ → ℝ := fun t ↦ deriv (deriv v) t + torusQ a c (v t) * (deriv u t) ^ 2
    let Pu : ℝ → ℝ := fun t ↦ -A t * torusP a c (v t) * deriv v t +
      2 * B t * torusQ a c (v t) * deriv u t + lam * torusR a c (v t) ^ 2 * deriv u t
    let Pv : ℝ → ℝ := fun t ↦ -A t * torusP a c (v t) * deriv u t + lam * a ^ 2 * deriv v t
    (∀ t, HasDerivAt (deriv A) (torusEulerLagrangeU a c lam u v t + deriv Pu t) t) ∧
    (∀ t, HasDerivAt (deriv B) (torusEulerLagrangeV_exact a c lam u v t + deriv Pv t -
      (-A t * torusP' a c (v t) * deriv u t * deriv v t +
        B t * torusQ' a c (v t) * (deriv u t) ^ 2 +
        lam * torusR a c (v t) * (-a * Real.sin (v t)) * (deriv u t) ^ 2)) t) := by
  intro A B Pu Pv
  have hu1 := contDiff_deriv_succ hu; have hu2 := contDiff_deriv_succ hu1
  have hv1 := contDiff_deriv_succ hv; have hv2 := contDiff_deriv_succ hv1
  let d1 := fun {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) t ↦ (diff_of_contDiff hf t).hasDerivAt
  let du1 := d1 (hu1.of_le (by norm_num)); let du2 := d1 (hu2.of_le (by norm_num))
  let dv1 := d1 (hv1.of_le (by norm_num)); let dv2 := d1 (hv2.of_le (by norm_num))
  let dhv := d1 (hv.of_le (by norm_num))
  have hp := fun t ↦ (hasDerivAt_torusP (hr t)).comp t (dhv t)
  have hp' := fun t ↦ (hasDerivAt_torusP' (hr t)).comp t (dhv t)
  have hq := fun t ↦ (hasDerivAt_torusQ a c (v t)).comp t (dhv t)
  have hq' := fun t ↦ (hasDerivAt_torusQ' a c (v t)).comp t (dhv t)
  have hr' := fun t ↦ (hasDerivAt_torusR a c (v t)).comp t (dhv t)
  have hdA : ∀ t, HasDerivAt A (deriv^[3] u t - torusP' a c (v t) * deriv u t * (deriv v t) ^ 2 -
      torusP a c (v t) * deriv (deriv u) t * deriv v t -
      torusP a c (v t) * deriv u t * deriv (deriv v) t) t := fun t ↦
    ((hasDerivAt_iter2 (hu.of_le (by norm_num)) t).sub
      (((hp t).mul (du1 t)).mul (dv1 t))).congr_deriv
        (by simp only [Function.comp_apply, Pi.mul_apply]; ring)
  have hdB : ∀ t, HasDerivAt B (deriv^[3] v t + torusQ' a c (v t) * (deriv u t) ^ 2 * deriv v t +
      2 * torusQ a c (v t) * deriv u t * deriv (deriv u) t) t := fun t ↦
    ((hasDerivAt_iter2 (hv.of_le (by norm_num)) t).add ((hq t).mul ((du1 t).pow 2))).congr_deriv
      (by simp only [Function.comp_apply, Pi.pow_apply]; ring)
  have hdPu : ∀ t, HasDerivAt Pu _ t := fun t ↦
    ((((hdA t).neg.mul (hp t)).mul (dv1 t)).add
      ((((hdB t).const_mul 2).mul (hq t)).mul (du1 t))).add
        ((((hr' t).pow 2).const_mul lam).mul (du1 t))
  have hdPv : ∀ t, HasDerivAt Pv _ t := fun t ↦
    (((hdA t).neg.mul (hp t)).mul (du1 t)).add ((dv1 t).const_mul (lam * a ^ 2))
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [show deriv A = _ from funext fun s ↦ (hdA s).deriv, (hdPu t).deriv]
    refine (((hasDerivAt_iter3 hu t).sub (((hp' t).mul (du1 t)).mul ((dv1 t).pow 2))).sub
      (((hp t).mul (du2 t)).mul (dv1 t)) |>.sub (((hp t).mul (du1 t)).mul (dv2 t))).congr_deriv ?_
    simp only [A, B, torusEulerLagrangeU, Function.comp_apply, Pi.mul_apply, Pi.pow_apply,
      Pi.neg_apply, Function.iterate_succ_apply', Function.iterate_zero_apply]; ring
  · rw [show deriv B = _ from funext fun s ↦ (hdB s).deriv, (hdPv t).deriv]
    refine (((hasDerivAt_iter3 hv t).add (((hq' t).mul ((du1 t).pow 2)).mul (dv1 t))).add
      ((((hq t).const_mul 2).mul (du1 t)).mul (du2 t))).congr_deriv ?_
    simp only [A, B, torusEulerLagrangeV_exact, Function.comp_apply, Pi.mul_apply, Pi.pow_apply,
      Pi.neg_apply, Function.iterate_succ_apply', Function.iterate_zero_apply]; ring
private lemma ibp_quad_clamped {A P Q g : ℝ → ℝ} {T : ℝ} (hA : ContDiff ℝ 1 A)
    (hA1 : ContDiff ℝ 1 (deriv A)) (hP : ContDiff ℝ 1 P) (hQ : Continuous Q) (hg : ContDiff ℝ 3 g)
    (hg0 : g 0 = 0) (hgT : g T = 0) (hdg0 : deriv g 0 = 0) (hdgT : deriv g T = 0) :
    ∫ t in (0 : ℝ)..T, (A t * deriv (deriv g) t + P t * deriv g t + Q t * g t) =
      ∫ t in (0 : ℝ)..T, (deriv (deriv A) t - deriv P t + Q t) * g t := by
  have hg1 := contDiff_deriv_succ hg; have hg2 := contDiff_deriv_succ hg1
  have ibp1 : ∀ {f ψ : ℝ → ℝ}, ContDiff ℝ 1 f → ContDiff ℝ 1 ψ → ψ 0 = 0 → ψ T = 0 →
      ∫ t in (0 : ℝ)..T, f t * deriv ψ t = -∫ t in (0 : ℝ)..T, deriv f t * ψ t :=
    fun hf hψ h0 hT ↦ by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        hf.continuous.continuousOn hψ.continuous.continuousOn
        (fun t _ ↦ (diff_of_contDiff hf t).hasDerivAt)
        (fun t _ ↦ (diff_of_contDiff hψ t).hasDerivAt)
        ((contDiff_deriv_succ hf).continuous.intervalIntegrable (0 : ℝ) T)
        ((contDiff_deriv_succ hψ).continuous.intervalIntegrable (0 : ℝ) T)
      rw [h0, hT] at h; linarith
  have h1 := ibp1 hA (hg1.of_le (by norm_num)) hdg0 hdgT
  have h2 := ibp1 hA1 (hg.of_le (by norm_num)) hg0 hgT
  have h3 := ibp1 hP (hg.of_le (by norm_num)) hg0 hgT
  have ii := fun {f : ℝ → ℝ} (hf : Continuous f) ↦ hf.intervalIntegrable (μ := volume) 0 T
  have hiA := ii (hA.continuous.mul hg2.continuous)
  have hiP := ii (hP.continuous.mul hg1.continuous)
  have hiQ := ii (hQ.mul hg.continuous)
  have hj1 := ii ((contDiff_deriv_succ hA1).continuous.mul hg.continuous)
  have hj2 := ii ((contDiff_deriv_succ hP).continuous.mul hg.continuous)
  rw [intervalIntegral.integral_add (μ := volume)
      (f := fun t ↦ A t * deriv (deriv g) t + P t * deriv g t) (g := fun t ↦ Q t * g t)
      (hiA.add hiP) hiQ, intervalIntegral.integral_add (μ := volume)
      (f := fun t ↦ A t * deriv (deriv g) t) (g := fun t ↦ P t * deriv g t) hiA hiP,
    h1, h2, h3, neg_neg, ← sub_eq_add_neg, ← intervalIntegral.integral_sub (μ := volume)
      (f := fun t ↦ deriv (deriv A) t * g t) (g := fun t ↦ deriv P t * g t) hj1 hj2,
    ← intervalIntegral.integral_add (μ := volume)
      (f := fun t ↦ deriv (deriv A) t * g t - deriv P t * g t) (g := fun t ↦ Q t * g t)
      (hj1.sub hj2) hiQ]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring
private lemma continuous_iter34 {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) :
    Continuous (deriv^[3] f) ∧ Continuous (deriv^[4] f) :=
  ⟨by simpa [Function.iterate_succ_apply'] using
      (contDiff_deriv_succ (contDiff_deriv_succ (contDiff_deriv_succ hf))).continuous,
   by simpa [Function.iterate_succ_apply'] using (contDiff_deriv_succ
      (contDiff_deriv_succ (contDiff_deriv_succ (contDiff_deriv_succ hf)))).continuous⟩
private lemma contDiff_torusCoeff1 {a c : ℝ} {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    (hr : ∀ t, c + a * Real.cos (v t) ≠ 0) :
    ContDiff ℝ 1 (fun t ↦ torusP a c (v t)) ∧ ContDiff ℝ 1 (fun t ↦ torusQ a c (v t)) ∧
      ContDiff ℝ 1 (fun t ↦ torusR a c (v t)) := by
  have hs := (Real.contDiff_sin (n := 1)).comp hv; have hc := (Real.contDiff_cos (n := 1)).comp hv
  exact ⟨(contDiff_const.mul hs).div (contDiff_const.add (contDiff_const.mul hc)) hr,
    hs.mul (contDiff_const.add hc), contDiff_const.add (contDiff_const.mul hc)⟩
private lemma contDiffOn_torusCubicsIntegrand {a c lam : ℝ} {v u1 v1 u2 v2 : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hu1 : ContDiff ℝ 1 u1) (hv1 : ContDiff ℝ 1 v1)
    (hu2 : ContDiff ℝ 1 u2) (hv2 : ContDiff ℝ 1 v2) :
    ContDiffOn ℝ 1 (fun z ↦ torusCubicsIntegrand a c lam (v z) (u1 z) (v1 z) (u2 z) (v2 z))
      {z | c + a * Real.cos (v z) ≠ 0} := by
  have hsin := (Real.contDiff_sin (n := 1)).comp hv
  have hcos := (Real.contDiff_cos (n := 1)).comp hv
  have hp : ContDiffOn ℝ 1 (fun z ↦ torusP a c (v z)) {z | c + a * Real.cos (v z) ≠ 0} :=
    (contDiff_const.mul hsin).contDiffOn.div
      (contDiff_const.add (contDiff_const.mul hcos)).contDiffOn fun _ hz ↦ hz
  have hq : ContDiff ℝ 1 (fun z ↦ torusQ a c (v z)) := hsin.mul (contDiff_const.add hcos)
  have hr : ContDiff ℝ 1 (fun z ↦ torusR a c (v z)) := contDiff_const.add (contDiff_const.mul hcos)
  unfold torusCubicsIntegrand
  exact (((hu2.contDiffOn.sub ((hp.mul hu1.contDiffOn).mul hv1.contDiffOn)).pow 2).add
    (((hv2.add (hq.mul (hu1.pow 2))).pow 2).contDiffOn)).add
    (contDiff_const.mul (((hr.pow 2).mul (hu1.pow 2)).add
      (contDiff_const.mul (hv1.pow 2)))).contDiffOn
/-- **First-variation formula for Riemannian cubics in tension on $\mathbb{T}^2$** (Appendix B,
lines 722--735): along any $C^3$ clamped variation $(\eta, \zeta)$ on $[0, T]$, the first
variation of `torusCubicsInTensionObj` equals
$2 \int_0^T (\mathrm{EL}_u\,\eta + \mathrm{EL}_v\,\zeta)\,dt$. -/
theorem hasDerivAt_torusCubicsInTensionObj {a c lam T : ℝ}
    {u v eta zeta : ℝ → ℝ} (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v)
    (hr : ∀ t, c + a * Real.cos (v t) ≠ 0) (heta : ContDiff ℝ 3 eta) (hzeta : ContDiff ℝ 3 zeta)
    (heta0 : eta 0 = 0) (hetaT : eta T = 0) (hdeta0 : deriv eta 0 = 0) (hdetaT : deriv eta T = 0)
    (hzeta0 : zeta 0 = 0) (hzetaT : zeta T = 0)
    (hdzeta0 : deriv zeta 0 = 0) (hdzetaT : deriv zeta T = 0) :
    HasDerivAt (fun eps ↦ torusCubicsInTensionObj a c lam T (fun t ↦ u t + eps * eta t)
        (fun t ↦ v t + eps * zeta t))
      (2 * ∫ t in (0 : ℝ)..T, (torusEulerLagrangeU a c lam u v t * eta t +
        torusEulerLagrangeV_exact a c lam u v t * zeta t)) 0 := by
  have heta2' : ContDiff ℝ 2 eta := heta.of_le (by norm_num)
  have hzeta2' : ContDiff ℝ 2 zeta := hzeta.of_le (by norm_num)
  have hu1 := contDiff_deriv_succ hu; have hu2 := contDiff_deriv_succ hu1
  have hv1 := contDiff_deriv_succ hv; have hv2 := contDiff_deriv_succ hv1
  have heta1 := contDiff_deriv_succ heta; have heta2 := contDiff_deriv_succ heta1
  have hzeta1 := contDiff_deriv_succ hzeta; have hzeta2 := contDiff_deriv_succ hzeta1
  let G : ℝ × ℝ → ℝ := fun z ↦ torusCubicsIntegrand a c lam (v z.2 + z.1 * zeta z.2)
    (deriv u z.2 + z.1 * deriv eta z.2) (deriv v z.2 + z.1 * deriv zeta z.2)
    (deriv (deriv u) z.2 + z.1 * deriv (deriv eta) z.2)
    (deriv (deriv v) z.2 + z.1 * deriv (deriv zeta) z.2)
  have hG_inst : ∀ eps t, G (eps, t) = torusCubicsIntegrand a c lam (v t + eps * zeta t)
      (deriv (fun s ↦ u s + eps * eta s) t) (deriv (fun s ↦ v s + eps * zeta s) t)
      (deriv (deriv (fun s ↦ u s + eps * eta s)) t)
      (deriv (deriv (fun s ↦ v s + eps * zeta s)) t) := fun eps t ↦ by
    dsimp [G]; rw [deriv_add_const_mul (diff_of_contDiff hu) (diff_of_contDiff heta),
      deriv2_add_const_mul (hu.of_le (by norm_num)) heta2',
      deriv_add_const_mul (diff_of_contDiff hv) (diff_of_contDiff hzeta),
      deriv2_add_const_mul (hv.of_le (by norm_num)) hzeta2']
  rw [show (fun eps ↦ torusCubicsInTensionObj a c lam T (fun t ↦ u t + eps * eta t)
      (fun t ↦ v t + eps * zeta t)) = fun eps ↦ ∫ t in (0 : ℝ)..T, G (eps, t) from
    funext fun eps ↦ intervalIntegral.integral_congr fun t _ ↦ (hG_inst eps t).symm]
  let U : Set (ℝ × ℝ) := {z | c + a * Real.cos (v z.2 + z.1 * zeta z.2) ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage
    (by have := hv.continuous; have := hzeta.continuous; fun_prop)
  have hsub : {(0 : ℝ)} ×ˢ uIcc 0 T ⊆ U := fun ⟨_, t⟩ ⟨he, _⟩ ↦
    by simp only [mem_singleton_iff] at he; simpa [U, he] using hr t
  have hlin : ∀ {f g : ℝ → ℝ}, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ f z.2 + z.1 * g z.2) :=
    fun hf hg ↦ (hf.comp contDiff_snd).add (contDiff_fst.mul (hg.comp contDiff_snd))
  have hG : ContDiffOn ℝ 1 G U := contDiffOn_torusCubicsIntegrand
    (hlin (hv.of_le (by norm_num)) (hzeta.of_le (by norm_num)))
    (hlin (hu1.of_le (by norm_num)) (heta1.of_le (by norm_num)))
    (hlin (hv1.of_le (by norm_num)) (hzeta1.of_le (by norm_num)))
    (hlin (hu2.of_le (by norm_num)) heta2) (hlin (hv2.of_le (by norm_num)) hzeta2)
  obtain ⟨_, hdG⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU hG hsub
  refine hdG.congr_deriv ?_
  let A : ℝ → ℝ := fun t ↦ deriv (deriv u) t - torusP a c (v t) * deriv u t * deriv v t
  let B : ℝ → ℝ := fun t ↦ deriv (deriv v) t + torusQ a c (v t) * (deriv u t) ^ 2
  let Pu : ℝ → ℝ := fun t ↦ -A t * torusP a c (v t) * deriv v t +
    2 * B t * torusQ a c (v t) * deriv u t + lam * torusR a c (v t) ^ 2 * deriv u t
  let Pv : ℝ → ℝ := fun t ↦ -A t * torusP a c (v t) * deriv u t + lam * a ^ 2 * deriv v t
  let Qv : ℝ → ℝ := fun t ↦ -A t * torusP' a c (v t) * deriv u t * deriv v t +
    B t * torusQ' a c (v t) * (deriv u t) ^ 2 +
    lam * torusR a c (v t) * (-a * Real.sin (v t)) * (deriv u t) ^ 2
  obtain ⟨hDDA, hDDB⟩ := torus_pointwise_el_identity (lam := lam) hu hv hr
  have hfderiv : ∀ t ∈ uIcc 0 T, fderiv ℝ G (0, t) (1, 0) =
      2 * ((A t * deriv (deriv eta) t + Pu t * deriv eta t + (0 : ℝ) * eta t) +
        (B t * deriv (deriv zeta) t + Pv t * deriv zeta t + Qv t * zeta t)) := fun t ht ↦ by
    have hzt : (0, t) ∈ U := hsub ⟨mem_singleton 0, ht⟩
    have hpt : HasDerivAt (fun eps ↦ G (eps, t))
        (torusVarIntegrandDeriv a c lam u v eta zeta t) 0 := by
      rw [show (fun eps ↦ G (eps, t)) = _ from funext fun eps ↦ hG_inst eps t]
      exact hasDerivAt_torus_variation_integrand (hu.of_le (by norm_num)) (hv.of_le (by norm_num))
        heta2' hzeta2' t (hr t)
    have hcomp := (((hG.differentiableOn one_ne_zero (0, t) hzt).differentiableAt
      (hU.mem_nhds hzt)).hasFDerivAt).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))
    have hun := congr_arg (fun L ↦ L (1 : ℝ)) (hpt.hasFDerivAt.unique hcomp)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hun
    rw [← hun]; simp only [torusVarIntegrandDeriv, A, B, Pu, Pv, Qv]; ring
  obtain ⟨hp_c1, hq_c1, hr_c1⟩ := contDiff_torusCoeff1 (hv.of_le (by norm_num)) hr
  have hu1_1 : ContDiff ℝ 1 (deriv u) := hu1.of_le (by norm_num)
  have hu2_1 : ContDiff ℝ 1 (deriv (deriv u)) := hu2.of_le (by norm_num)
  have hv1_1 : ContDiff ℝ 1 (deriv v) := hv1.of_le (by norm_num)
  have hv2_1 : ContDiff ℝ 1 (deriv (deriv v)) := hv2.of_le (by norm_num)
  have hA_c1 : ContDiff ℝ 1 A := by dsimp [A]; fun_prop
  have hB_c1 : ContDiff ℝ 1 B := by dsimp [B]; fun_prop
  have hPu_c1 : ContDiff ℝ 1 Pu := by dsimp [Pu]; fun_prop
  have hPv_c1 : ContDiff ℝ 1 Pv := by dsimp [Pv]; fun_prop
  have hDPu_cont := (contDiff_deriv_succ hPu_c1).continuous
  have hDPv_cont := (contDiff_deriv_succ hPv_c1).continuous
  have hp'_c : Continuous (fun t ↦ torusP' a c (v t)) :=
    Continuous.div (by fun_prop) (by fun_prop) fun t ↦ pow_ne_zero 2 (hr t)
  have hq'_c : Continuous (fun t ↦ torusQ' a c (v t)) := by unfold torusQ'; fun_prop
  obtain ⟨_, _⟩ := continuous_iter34 hu; obtain ⟨_, _⟩ := continuous_iter34 hv
  have := hp_c1.continuous; have := hq_c1.continuous; have := hr_c1.continuous
  have := hA_c1.continuous; have := hB_c1.continuous; have := hu1.continuous; have := hu2.continuous
  have := hv1.continuous; have := hv2.continuous
  have hQv_cont : Continuous Qv := by dsimp [Qv]; fun_prop
  have hELu_cont : Continuous (torusEulerLagrangeU a c lam u v) := by
    have : Continuous (fun t ↦ torusP'' a c (v t)) :=
      Continuous.div (by fun_prop) (by fun_prop) fun t ↦ pow_ne_zero 3 (hr t)
    unfold torusEulerLagrangeU; fun_prop
  have hELv_cont : Continuous (torusEulerLagrangeV_exact a c lam u v) := by
    unfold torusEulerLagrangeV_exact torusQ''; fun_prop
  have hfnA : deriv (deriv A) = fun t ↦ torusEulerLagrangeU a c lam u v t + deriv Pu t :=
    funext fun s ↦ (hDDA s).deriv
  have hfnB : deriv (deriv B) = fun t ↦
      torusEulerLagrangeV_exact a c lam u v t + deriv Pv t - Qv t := funext fun s ↦ (hDDB s).deriv
  have h0_cont : Continuous (fun _ : ℝ ↦ (0 : ℝ)) := continuous_const
  have hDA_c1 : ContDiff ℝ 1 (deriv A) := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hDDA t).differentiableAt, by rw [hfnA]; exact hELu_cont.add hDPu_cont⟩
  have hDB_c1 : ContDiff ℝ 1 (deriv B) := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hDDB t).differentiableAt, by rw [hfnB]; exact (hELv_cont.add hDPv_cont).sub hQv_cont⟩
  have h_el_u := ibp_quad_clamped hA_c1 hDA_c1 hPu_c1 h0_cont heta heta0 hetaT hdeta0 hdetaT
  have h_el_v := ibp_quad_clamped hB_c1 hDB_c1 hPv_c1 hQv_cont hzeta hzeta0 hzetaT hdzeta0 hdzetaT
  simp only [hfnA, hfnB, add_sub_cancel_right, add_zero] at h_el_u h_el_v
  have h_el_v' : ∫ t in (0 : ℝ)..T, (B t * deriv (deriv zeta) t + Pv t * deriv zeta t +
      Qv t * zeta t) = ∫ t in (0 : ℝ)..T, torusEulerLagrangeV_exact a c lam u v t * zeta t := by
    rw [h_el_v]; exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have ii := fun {f : ℝ → ℝ} (hf : Continuous f) ↦ hf.intervalIntegrable (μ := volume) 0 T
  have hint1 : IntervalIntegrable (fun t ↦ A t * deriv (deriv eta) t + Pu t * deriv eta t +
      (0 : ℝ) * eta t) volume 0 T := ii (by fun_prop)
  have hint2 : IntervalIntegrable (fun t ↦ B t * deriv (deriv zeta) t + Pv t * deriv zeta t +
      Qv t * zeta t) volume 0 T := ii (by fun_prop)
  rw [intervalIntegral.integral_congr hfderiv, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (μ := volume) hint1 hint2, intervalIntegral.integral_add
      (μ := volume) (f := fun t ↦ torusEulerLagrangeU a c lam u v t * eta t)
      (g := fun t ↦ torusEulerLagrangeV_exact a c lam u v t * zeta t)
      (ii (hELu_cont.mul heta.continuous)) (ii (hELv_cont.mul hzeta.continuous)), h_el_u, h_el_v']
/-- **Verified sign discrepancy in Appendix B**: for any torus radii $0 < a < c$, there exists a
smooth curve $(u, v)$ solving the exact fourth-order Euler--Lagrange system at $t = 0$
(`torusEulerLagrangeU = 0` and `torusEulerLagrangeV_exact = 0`) on which the printed $v$-equation
`torusEulerLagrangeV_paper` evaluates to $-4(\frac{c}{a} + 1) \ne 0$. -/
theorem exists_torusEulerLagrange_sign_discrepancy {a c : ℝ} (ha : 0 < a) (hc : a < c) :
    ∃ (u v : ℝ → ℝ) (t : ℝ), ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
      torusEulerLagrangeU a c 1 u v t = 0 ∧ torusEulerLagrangeV_exact a c 1 u v t = 0 ∧
      torusEulerLagrangeV_paper a c 1 u v t ≠ 0 := by
  let k : ℝ := a ^ 2 - 2 * (c / a + 1); let u : ℝ → ℝ := fun t ↦ t
  let v : ℝ → ℝ := fun t ↦ (1 / 2) * t ^ 2 + (k / 24) * t ^ 4
  have hu1 : deriv u = fun _ ↦ (1 : ℝ) := funext fun t ↦ by simp [u]
  have hu1_0 : deriv u 0 = 1 := (by simp [hu1]); have hu2_0 : deriv (deriv u) 0 = 0 := by simp [hu1]
  have hu3_0 : deriv^[3] u 0 = 0 := (by simp [Function.iterate_succ_apply', hu1])
  have hu4_0 : deriv^[4] u 0 = 0 := by simp [Function.iterate_succ_apply', hu1]
  have hv1 : ∀ t, HasDerivAt v (t + (k / 6) * t ^ 3) t := fun t ↦ by
    convert (((hasDerivAt_pow 2 t).const_mul (1 / 2)).add
      ((hasDerivAt_pow 4 t).const_mul (k / 24))) using 1; norm_num; ring
  have hv2 : ∀ t, HasDerivAt (deriv v) (1 + (k / 2) * t ^ 2) t := fun t ↦ by
    rw [show deriv v = fun s ↦ s + (k / 6) * s ^ 3 from funext fun s ↦ (hv1 s).deriv]
    convert hasDerivAt_poly3 (0 : ℝ) 1 0 (k / 6) t using 1
    · ext s; ring
    · ring
  have hv3 : ∀ t, HasDerivAt (deriv (deriv v)) (k * t) t := fun t ↦ by
    rw [show deriv (deriv v) = fun s ↦ 1 + (k / 2) * s ^ 2 from funext fun s ↦ (hv2 s).deriv]
    convert hasDerivAt_poly3 (1 : ℝ) 0 (k / 2) 0 t using 1
    · ext s; ring
    · ring
  have hv0 : v 0 = 0 := (by simp [v]); have hv1_0 : deriv v 0 = 0 := by simpa using (hv1 0).deriv
  have hv2_0 : deriv (deriv v) 0 = 1 := (by simpa using (hv2 0).deriv)
  have hv3_0 : deriv^[3] v 0 = 0 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; simpa using (hv3 0).deriv
  have hv4_0 : deriv^[4] v 0 = k := by
    have hk0 : HasDerivAt (fun s : ℝ ↦ k * s) k 0 :=
      by simpa using (hasDerivAt_id (0 : ℝ)).const_mul k
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [show deriv (deriv (deriv v)) = fun s ↦ k * s from funext fun s ↦ (hv3 s).deriv, hk0.deriv]
  have hexact : torusEulerLagrangeV_exact a c 1 u v 0 = 0 := by
    simp only [torusEulerLagrangeV_exact, hu1_0, hu2_0, hu3_0, hv0, hv1_0, hv2_0, hv4_0,
      torusP, torusQ, torusQ', Real.sin_zero, Real.cos_zero, k]; ring
  refine ⟨u, v, 0, by dsimp [u]; fun_prop, by dsimp [v]; fun_prop, ?_, hexact, ?_⟩
  · simp only [torusEulerLagrangeU, hu1_0, hu2_0, hu4_0, hv0, hv1_0, hv2_0, hv3_0,
      torusP, torusP', torusP'', torusQ, torusQ', torusR, Real.sin_zero, Real.cos_zero]; ring
  · have hdiff := torusEulerLagrangeV_paper_sub_exact a c 1 u v 0
    rw [hexact, sub_zero, hu1_0, hv2_0, hv0] at hdiff
    simp only [torusP, torusQ', Real.sin_zero, Real.cos_zero] at hdiff; norm_num at hdiff
    rw [hdiff]; have hca : 0 < c / a := div_pos (lt_trans ha hc) ha; linarith
/-- First-order 8-dimensional ODE system on $(u_1, \dots, u_4, v_1, \dots, v_4)$ corresponding to
the coupled fourth-order Euler--Lagrange equations on $\mathbb{T}^2$ (Appendix B, eq. (8),
repaired with $+u_2^2 v_3$ in $\dot{v}_4$). -/
def IsTorusFirstOrderODESol (a c lam : ℝ) (u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv u₁ t = u₂ t ∧ deriv u₂ t = u₃ t ∧ deriv u₃ t = u₄ t ∧
  deriv u₄ t = (torusP a c (v₁ t) ^ 2 + torusP' a c (v₁ t)) * u₃ t * v₂ t ^ 2 +
    (torusP a c (v₁ t) + 2 * torusQ a c (v₁ t)) * u₃ t * v₃ t +
    (torusP'' a c (v₁ t) + 2 * torusP a c (v₁ t) * torusP' a c (v₁ t)) * u₂ t * v₂ t ^ 3 +
    (2 * torusP a c (v₁ t) ^ 2 + 3 * torusP' a c (v₁ t) + 2 * torusQ' a c (v₁ t)) *
      u₂ t * v₂ t * v₃ t +
    (torusP a c (v₁ t) + 2 * torusQ a c (v₁ t)) * u₂ t * v₄ t +
    4 * torusQ a c (v₁ t) * torusQ' a c (v₁ t) * u₂ t ^ 3 * v₂ t +
    6 * torusQ a c (v₁ t) ^ 2 * u₂ t ^ 2 * u₃ t -
    2 * lam * a ^ 2 * torusQ a c (v₁ t) * u₂ t * v₂ t + lam * torusR a c (v₁ t) ^ 2 * u₃ t ∧
  deriv v₁ t = v₂ t ∧ deriv v₂ t = v₃ t ∧ deriv v₃ t = v₄ t ∧
  deriv v₄ t =
    (torusP a c (v₁ t) * torusP' a c (v₁ t) - torusQ'' a c (v₁ t)) * u₂ t ^ 2 * v₂ t ^ 2 +
    (torusP a c (v₁ t) ^ 2 - 2 * torusQ' a c (v₁ t)) * (2 * u₂ t * u₃ t * v₂ t + u₂ t ^ 2 * v₃ t) -
    (torusP a c (v₁ t) + 2 * torusQ a c (v₁ t)) * (u₃ t ^ 2 + u₂ t * u₄ t) -
    torusQ a c (v₁ t) * torusQ' a c (v₁ t) * u₂ t ^ 4 -
    lam * torusR a c (v₁ t) * (-a * Real.sin (v₁ t)) * u₂ t ^ 2 + lam * a ^ 2 * v₃ t
/-- Equivalence between the fourth-order torus Euler--Lagrange system and the 8-dimensional
first-order ODE system along $(u, \dot{u}, \ddot{u}, \dddot{u}, v, \dot{v}, \ddot{v}, \dddot{v})$
(Appendix B, eq. (8)). -/
theorem torusFirstOrderODE_iff {a c lam : ℝ} (ha : a ≠ 0) (u v : ℝ → ℝ) (t : ℝ) :
    IsTorusFirstOrderODESol a c lam u (deriv u) (deriv (deriv u)) (deriv^[3] u)
        v (deriv v) (deriv (deriv v)) (deriv^[3] v) t ↔
      torusEulerLagrangeU a c lam u v t = 0 ∧ torusEulerLagrangeV_exact a c lam u v t = 0 := by
  have hrq := torusR_mul_deriv_eq_neg_sq_mul_torusQ ha c (v t)
  simp only [IsTorusFirstOrderODESol, Function.iterate_succ_apply', Function.iterate_zero_apply,
    true_and, torusEulerLagrangeU, torusEulerLagrangeV_exact]
  exact ⟨fun ⟨hu, hv⟩ ↦ ⟨by linear_combination hu - 2 * lam * deriv u t * deriv v t * hrq,
      by linear_combination hv⟩,
    fun ⟨hu, hv⟩ ↦ ⟨by linear_combination hu + 2 * lam * deriv u t * deriv v t * hrq,
      by linear_combination hv⟩⟩
end AppendixBTorusEL
end
end Papers.arxiv_2306_15180
