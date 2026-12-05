module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Ricardo, Kenneth Duru, David Lee,
   "An Entropy Stable Discontinuous Galerkin Method for the Spherical Thermal Shallow Water
   Equations", arXiv:2310.16237, https://arxiv.org/abs/2310.16237, DOI:
   https://doi.org/10.1137/24m1638938. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2310_16237.ContinuousThermodynamics
public import Papers.arxiv_2310_16237.CubedSphereAtlas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spherical TRSW Benchmarks, Intended-Domain Non-Vacuity, and Source-Errata Counterexamples

Formalizes spherical benchmarks for the rotating thermal shallow water (TRSW) equations on
`sphereSurface a` (`a > 0`) from `arXiv:2310.16237` (`arXiv:2310.16237v1`), under standard Lean
axioms. Covers Section 5.1 (nonlinear thermal Williamson-2 steady state and Earth non-vacuity),
Section 5.2 (modified Galewsky initial condition), and spherical counterexamples for continuous
errata (`rawPotential` drift, printed `a f u_0` depth, and non-Gaussian Galewsky perturbation).
-/

@[expose] public section

open Function Matrix MeasureTheory Measure Set TangentialCalculus
open scoped ENNReal Matrix Topology

noncomputable section

namespace Papers.arxiv_2310_16237

private abbrev proj3 (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i

/-! ### 1. Nonlinear Thermal Williamson-2 Steady State on `sphereSurface a` -/

/-- Planetary radius $a = 6.37122 \times 10^6\,\mathrm{m}$ used in the spherical benchmarks. -/
def earthRadius : ℝ := 6371220
/-- Gravitational acceleration $g = 9.80616\,\mathrm{m\,s^{-2}}$ for Earth benchmarks. -/
def earthGravity : ℝ := 9.80616
/-- Maximum zonal velocity $u_0 = 38.61068\,\mathrm{m\,s^{-1}}$ for the steady-state test. -/
def williamsonMaxVel : ℝ := 38.61068
/-- Equatorial base fluid depth $H = 2.94 \times 10^4 / g\,\mathrm{m}$ for the steady test. -/
def williamsonBaseHeight : ℝ := 29400 / earthGravity
/-- Dimensionless thermal stratification parameter $c = 0.05$ for the steady-state test. -/
def williamsonThermalCoeff : ℝ := 0.05
/-- Planetary sidereal rotation rate $\Omega = 7.292 \times 10^{-5}\,\mathrm{s^{-1}}$. -/
def earthRotationRate : ℝ := 7.292e-5
/-- Spherical Coriolis parameter $f(x) = 2 \Omega (x_2 / a) = 2 \Omega \sin\theta$. -/
def sphericalCoriolis (a Ωrot : ℝ) (x : Fin 3 → ℝ) : ℝ := 2 * Ωrot * (x 2 / a)
/-- Solid-body zonal velocity $u(x) = (-(u_0 / a) x_1, (u_0 / a) x_0, 0)$ in $\mathbb{R}^3$. -/
def zonalSolidBodyVel (a u₀ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(u₀ / a) * x 1, (u₀ / a) * x 0, 0]
/-- Nonlinear thermal Williamson-2 steady-state fluid depth. -/
def williamsonSteadyDepth (a g u₀ H Ωrot : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  H - (a * Ωrot * u₀ + (1 / 2 : ℝ) * u₀ ^ 2) / g * (x 2 / a) ^ 2
/-- Nonlinear thermal Williamson-2 steady-state buoyancy $b(x) = g(1 + c H / h(x)^2)$. -/
def williamsonSteadyBuoyancy (a g u₀ H c Ωrot : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  g * (1 + c * H / (williamsonSteadyDepth a g u₀ H Ωrot x) ^ 2)
/-- First coordinate of `zonalSolidBodyVel`. -/
@[simp, grind =] theorem zonalSolidBodyVel_apply_zero (a u₀ : ℝ) (x : Fin 3 → ℝ) :
    zonalSolidBodyVel a u₀ x 0 = -(u₀ / a) * x 1 := rfl
/-- Second coordinate of `zonalSolidBodyVel`. -/
@[simp, grind =] theorem zonalSolidBodyVel_apply_one (a u₀ : ℝ) (x : Fin 3 → ℝ) :
    zonalSolidBodyVel a u₀ x 1 = (u₀ / a) * x 0 := rfl
/-- Third coordinate of `zonalSolidBodyVel`. -/
@[simp, grind =] theorem zonalSolidBodyVel_apply_two (a u₀ : ℝ) (x : Fin 3 → ℝ) :
    zonalSolidBodyVel a u₀ x 2 = 0 := rfl
/-- `zonalSolidBodyVel` is everywhere orthogonal to `sphereUnitNormal`. -/
@[simp] theorem dotProduct_zonalSolidBodyVel_sphereUnitNormal (a u₀ : ℝ) (x : Fin 3 → ℝ) :
    dotProduct (zonalSolidBodyVel a u₀ x) (sphereUnitNormal x) = 0 := by
  simp [sphereUnitNormal_def, implicitUnitNormal_def, zonalSolidBodyVel, dotProduct,
    Fin.sum_univ_three]; ring
/-- Squared speed of `zonalSolidBodyVel` on `sphereSurface a` (`0 < a`). -/
theorem dotProduct_zonalSolidBodyVel_self {a : ℝ} (ha : 0 < a) (u₀ : ℝ) {x : Fin 3 → ℝ}
    (hx : x ∈ sphereSurface a) : dotProduct (zonalSolidBodyVel a u₀ x)
      (zonalSolidBodyVel a u₀ x) = u₀ ^ 2 * (1 - (x 2 / a) ^ 2) := by
  have hsum : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = a ^ 2 := by
    simpa [dotProduct, Fin.sum_univ_three] using hx
  simp [zonalSolidBodyVel, dotProduct, Fin.sum_univ_three]; field_simp [ha.ne']
  linear_combination u₀ ^ 2 * hsum
private lemma ambientGrad_coord (i : Fin 3) (x : Fin 3 → ℝ) :
    ambientGrad (fun y : Fin 3 → ℝ ↦ y i) x = Pi.single i 1 := by
  ext j; rw [ambientGrad_apply]; change fderiv ℝ (proj3 i) x (Pi.single j 1) = _
  rw [(proj3 i).fderiv]; by_cases h : j = i <;> simp [proj3, h]
private lemma scalarTangentialGrad_comp_real (k : Fin 3 → ℝ) {ψ : ℝ → ℝ} {η : (Fin 3 → ℝ) → ℝ}
    {x : Fin 3 → ℝ} {d : ℝ} (hψ : HasDerivAt ψ d (η x)) (hη : DifferentiableAt ℝ η x) :
    scalarTangentialGrad k (fun y ↦ ψ (η y)) x = d • scalarTangentialGrad k η x := by
  have hd : HasFDerivAt (fun y ↦ ψ (η y)) (d • fderiv ℝ η x) x :=
    hψ.comp_hasFDerivAt x hη.hasFDerivAt
  rw [scalarTangentialGrad_def, show ambientGrad (fun y ↦ ψ (η y)) x = d • ambientGrad η x from
    funext fun i ↦ by rw [ambientGrad_apply, hd.fderiv]; simp [ambientGrad_apply],
    Matrix.mulVec_smul, ← scalarTangentialGrad_def]
private lemma scalarTangentialGrad_comp_z (k : Fin 3 → ℝ) {φ : ℝ → ℝ} {x : Fin 3 → ℝ} {d : ℝ}
    (hφ : HasDerivAt φ d (x 2)) : scalarTangentialGrad k (fun y ↦ φ (y 2)) x =
      d • scalarTangentialGrad k (fun y ↦ y 2) x :=
  scalarTangentialGrad_comp_real k hφ ((proj3 2).differentiableAt (x := x))
/-- Ambient curl of `zonalSolidBodyVel a u₀` equals the axial vector $(0, 0, 2 u_0 / a)$. -/
@[simp] theorem ambientCurl_zonalSolidBodyVel (a u₀ : ℝ) (x : Fin 3 → ℝ) :
    ambientCurl (zonalSolidBodyVel a u₀) x = ![0, 0, 2 * u₀ / a] := by
  have hj0 : fderiv ℝ (fun y ↦ zonalSolidBodyVel a u₀ y 0) x = -(u₀ / a) • proj3 1 :=
    (((proj3 1).hasFDerivAt (x := x)).const_mul _).fderiv
  have hj1 : fderiv ℝ (fun y ↦ zonalSolidBodyVel a u₀ y 1) x = (u₀ / a) • proj3 0 :=
    (((proj3 0).hasFDerivAt (x := x)).const_mul _).fderiv
  have hj2 : fderiv ℝ (fun y ↦ zonalSolidBodyVel a u₀ y 2) x = 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).fderiv
  ext i; fin_cases i
  · change ambientCurl (zonalSolidBodyVel a u₀) x 0 = 0
    rw [ambientCurl_apply_zero]; simp only [ambientJacobian_apply]; rw [hj2, hj1]; simp
  · change ambientCurl (zonalSolidBodyVel a u₀) x 1 = 0
    rw [ambientCurl_apply_one]; simp only [ambientJacobian_apply]; rw [hj0, hj2]; simp
  · change ambientCurl (zonalSolidBodyVel a u₀) x 2 = 2 * u₀ / a
    rw [ambientCurl_apply_two]; simp only [ambientJacobian_apply]; rw [hj1, hj0]; simp; ring
private lemma tpc_aux (k : Fin 3 → ℝ) (g c H : ℝ) {η : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hη_d : DifferentiableAt ℝ η x) (hη_ne : η x ≠ 0) :
    let β : (Fin 3 → ℝ) → ℝ := fun y ↦ g * (1 + c * H / (η y) ^ 2)
    scalarTangentialGrad k (fun y ↦ η y * β y) x =
        (g * (1 - c * H / (η x) ^ 2)) • scalarTangentialGrad k η x ∧ (1 / 2 : ℝ) •
          scalarTangentialGrad k (fun y ↦ η y * β y) x + ((1 / 2 : ℝ) * β x) •
          scalarTangentialGrad k η x = g • scalarTangentialGrad k η x := by
  intro β; have hev : (fun y ↦ η y * β y) =ᶠ[𝓝 x] fun y ↦ g * η y + (g * c * H) * (η y)⁻¹ := by
    filter_upwards [hη_d.continuousAt.eventually_ne hη_ne] with y hy; dsimp [β]; field_simp [hy]
  have hψ : HasDerivAt (fun z : ℝ ↦ g * z + (g * c * H) * z⁻¹) (g * (1 - c * H / (η x) ^ 2))
      (η x) := (((hasDerivAt_id (η x)).const_mul g).add ((hasDerivAt_inv hη_ne).const_mul
        (g * c * H))).congr_deriv (by field_simp [hη_ne]; ring)
  have hstg : scalarTangentialGrad k (fun y ↦ η y * β y) x =
      (g * (1 - c * H / (η x) ^ 2)) • scalarTangentialGrad k η x := by
    rw [scalarTangentialGrad_def, ambientGrad_eq_of_eventuallyEq hev, ← scalarTangentialGrad_def]
    exact scalarTangentialGrad_comp_real k hψ hη_d
  exact ⟨hstg, by rw [hstg]; ext i; simp only [β, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
private lemma contDiff_williamsonSteadyDepth (a g u₀ H Ωrot : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (williamsonSteadyDepth a g u₀ H Ωrot) :=
  contDiff_const.sub (contDiff_const.mul (((proj3 2).contDiff.div_const a).pow 2))
private lemma half_zonalSq_eq (a u₀ : ℝ) : (fun y ↦ (1 / 2 : ℝ) *
    dotProduct (zonalSolidBodyVel a u₀ y) (zonalSolidBodyVel a u₀ y)) =
      fun y ↦ ((1 / 2 : ℝ) * (u₀ / a) ^ 2) * (y 0 * y 0 + y 1 * y 1) :=
  funext fun y ↦ by simp [zonalSolidBodyVel, dotProduct, Fin.sum_univ_three]; ring
private lemma differentiableAt_half_zonalSq (a u₀ : ℝ) (x : Fin 3 → ℝ) : DifferentiableAt ℝ
    (fun y ↦ (1 / 2 : ℝ) * dotProduct (zonalSolidBodyVel a u₀ y)
      (zonalSolidBodyVel a u₀ y)) x := by
  rw [half_zonalSq_eq]; exact (((proj3 0).differentiableAt (x := x)).fun_mul
    (proj3 0).differentiableAt).fun_add (((proj3 1).differentiableAt (x := x)).fun_mul
      (proj3 1).differentiableAt) |>.const_mul _
/-- **Thermal pressure cancellation identity** for the nonlinear thermal Williamson-2 profile. -/
theorem williamson_thermal_pressure_cancellation (k : Fin 3 → ℝ) (a g u₀ H c Ωrot : ℝ)
    {x : Fin 3 → ℝ} (hh : williamsonSteadyDepth a g u₀ H Ωrot x ≠ 0) :
    (1 / 2 : ℝ) • scalarTangentialGrad k (fun y ↦ williamsonSteadyDepth a g u₀ H Ωrot y *
          williamsonSteadyBuoyancy a g u₀ H c Ωrot y) x +
        ((1 / 2 : ℝ) * williamsonSteadyBuoyancy a g u₀ H c Ωrot x) •
          scalarTangentialGrad k (williamsonSteadyDepth a g u₀ H Ωrot) x =
      g • scalarTangentialGrad k (williamsonSteadyDepth a g u₀ H Ωrot) x :=
  (tpc_aux k g c H ((contDiff_williamsonSteadyDepth a g u₀ H Ωrot 1).differentiable one_ne_zero x)
    hh).2
private lemma potGrad_add_buoyGrad (k : Fin 3 → ℝ) (a g u₀ H c t : ℝ) {η β : (Fin 3 → ℝ) → ℝ}
    {x : Fin 3 → ℝ} (hβ : β = fun y ↦ g * (1 + c * H / (η y) ^ 2)) (hd : DifferentiableAt ℝ η x)
    (hne : η x ≠ 0) :
    scalarTangentialGrad k (potential (fun _ ↦ zonalSolidBodyVel a u₀) (fun _ ↦ η) (fun _ ↦ β) t)
          x + ((1 / 2 : ℝ) * β x) • scalarTangentialGrad k η x =
      scalarTangentialGrad k (fun y ↦ (1 / 2 : ℝ) * dotProduct (zonalSolidBodyVel a u₀ y)
          (zonalSolidBodyVel a u₀ y)) x + g • scalarTangentialGrad k η x := by
  subst hβ
  have hdiv : DifferentiableAt ℝ (fun y ↦ c * H / (η y) ^ 2) x := by
    rw [show (fun y ↦ c * H / (η y) ^ 2) = fun y ↦ (c * H) * ((η y) ^ 2)⁻¹ from
      funext fun y ↦ div_eq_mul_inv _ _]
    exact ((hd.fun_pow 2).fun_inv (pow_ne_zero 2 hne)).const_mul (c * H)
  have hhb : DifferentiableAt ℝ (fun y ↦ η y * (g * (1 + c * H / (η y) ^ 2))) x :=
    hd.fun_mul ((hdiv.const_add 1).const_mul g)
  change scalarTangentialGrad k (fun y ↦ (1 / 2 : ℝ) * dotProduct (zonalSolidBodyVel a u₀ y)
      (zonalSolidBodyVel a u₀ y) + (1 / 2 : ℝ) * (η y * (g * (1 + c * H / (η y) ^ 2)))) x + _ = _
  rw [scalarTangentialGrad_add k (differentiableAt_half_zonalSq a u₀ x) (hhb.const_mul _),
    scalarTangentialGrad_smul k (1 / 2 : ℝ) hhb, add_assoc, (tpc_aux k g c H hd hne).2]
private lemma steadyDepth_pos {a g u₀ H Ωrot : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hnn : 0 ≤ a * Ωrot * u₀ + (1 / 2 : ℝ) * u₀ ^ 2)
    (hlt : a * Ωrot * u₀ + (1 / 2 : ℝ) * u₀ ^ 2 < g * H) {x : Fin 3 → ℝ}
    (hx : x ∈ sphereSurface a) : H - (a * Ωrot * u₀ + (1 / 2 : ℝ) * u₀ ^ 2) / g ≤
      williamsonSteadyDepth a g u₀ H Ωrot x ∧ 0 < williamsonSteadyDepth a g u₀ H Ωrot x := by
  have hsum : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = a ^ 2 := by
    simpa [dotProduct, Fin.sum_univ_three] using hx
  have hx2 : (x 2 / a) ^ 2 ≤ 1 := by rw [div_pow, div_le_one (pow_pos ha 2)]; nlinarith
  have := mul_le_of_le_one_right (div_nonneg hnn hg.le) hx2
  have := (div_lt_iff₀ hg).mpr (by linarith : a * Ωrot * u₀ + (1 / 2 : ℝ) * u₀ ^ 2 < H * g)
  exact ⟨by dsimp [williamsonSteadyDepth]; linarith, by dsimp [williamsonSteadyDepth]; linarith⟩
private lemma div_zonal_mul_eq_zero (a u₀ : ℝ) {φ : ℝ → ℝ} {x : Fin 3 → ℝ}
    (hφ : DifferentiableAt ℝ φ (x 2)) :
    vecSurfaceDiv (sphereUnitNormal x) (fun y ↦ φ (y 2) • zonalSolidBodyVel a u₀ y) x = 0 := by
  have hdφ : HasFDerivAt (fun y : Fin 3 → ℝ ↦ φ (y 2)) (deriv φ (x 2) • proj3 2) x :=
    (hφ.hasDerivAt.comp_hasFDerivAt x ((proj3 2).hasFDerivAt (x := x))).congr_fderiv
      (by ext v; simp [proj3])
  have hd0 := hdφ.fun_mul (((proj3 1).hasFDerivAt (x := x)).const_mul (-(u₀ / a)))
  have hd1 := hdφ.fun_mul (((proj3 0).hasFDerivAt (x := x)).const_mul (u₀ / a))
  rw [vecSurfaceDiv_def, dirVecSurfaceGrad_def, sphereUnitNormal_def, implicitUnitNormal_def]
  change ∑ i : Fin 3, (ambientJacobian _ x * tangentProj _) i i = 0
  simp only [Fin.sum_univ_three, Matrix.mul_apply, tangentProj_apply, ambientJacobian_apply]
  rw [show (fun y : Fin 3 → ℝ ↦ (φ (y 2) • zonalSolidBodyVel a u₀ y) 0) =
      fun y ↦ φ (y 2) * (-(u₀ / a) * proj3 1 y) from rfl, show (fun y : Fin 3 → ℝ ↦
      (φ (y 2) • zonalSolidBodyVel a u₀ y) 1) = fun y ↦ φ (y 2) * ((u₀ / a) * proj3 0 y) from rfl,
    show (fun y : Fin 3 → ℝ ↦ (φ (y 2) • zonalSolidBodyVel a u₀ y) 2) = fun _ ↦ 0 from
      funext fun _ ↦ mul_zero _, hd0.fderiv, hd1.fderiv, (hasFDerivAt_const (𝕜 := ℝ) 0 x).fderiv]
  simp [proj3]; ring
private lemma williamsonSteady_grad_depth {a g u₀ H Ωrot : ℝ} (k x : Fin 3 → ℝ) :
    scalarTangentialGrad k (williamsonSteadyDepth a g u₀ H Ωrot) x =
      (-2 * (a * Ωrot * u₀ + (1 / 2 : ℝ) * u₀ ^ 2) * x 2 / (g * a ^ 2)) •
        scalarTangentialGrad k (fun y ↦ y 2) x :=
  scalarTangentialGrad_comp_z k (((hasDerivAt_const (x 2) H).sub
    ((((hasDerivAt_id (x 2)).div_const a).pow 2).const_mul
      ((a * Ωrot * u₀ + (1 / 2 : ℝ) * u₀ ^ 2) / g))).congr_deriv (by simp [div_eq_mul_inv]; ring))
private lemma steady_momentum_eq {a g u₀ H c Ωrot t : ℝ} {x : Fin 3 → ℝ} (ha : 0 < a) (hg : g ≠ 0)
    (hx : x ∈ sphereSurface a) (hh : williamsonSteadyDepth a g u₀ H Ωrot x ≠ 0) :
    deriv (fun _ : ℝ ↦ zonalSolidBodyVel a u₀ x) t +
        absVorticity sphereUnitNormal (fun _ ↦ sphericalCoriolis a Ωrot)
            (fun _ ↦ zonalSolidBodyVel a u₀) t x • crossProduct (sphereUnitNormal x)
              (zonalSolidBodyVel a u₀ x) + scalarTangentialGrad (sphereUnitNormal x)
          (potential (fun _ ↦ zonalSolidBodyVel a u₀)
            (fun _ ↦ williamsonSteadyDepth a g u₀ H Ωrot)
            (fun _ ↦ williamsonSteadyBuoyancy a g u₀ H c Ωrot) t) x +
        ((1 / 2 : ℝ) * williamsonSteadyBuoyancy a g u₀ H c Ωrot x) • scalarTangentialGrad
          (sphereUnitNormal x) (williamsonSteadyDepth a g u₀ H Ωrot) x = 0 := by
  have hsum : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = a ^ 2 := by
    simpa [dotProduct, Fin.sum_univ_three] using hx
  have hsphere : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - a ^ 2 = 0 := by linear_combination hsum
  have hh_d := (contDiff_williamsonSteadyDepth a g u₀ H Ωrot 1).differentiable one_ne_zero x
  have hvort : absVorticity sphereUnitNormal (fun _ ↦ sphericalCoriolis a Ωrot)
      (fun _ ↦ zonalSolidBodyVel a u₀) t x = 2 * (a * Ωrot + u₀) * x 2 / a ^ 2 := by
    rw [absVorticity_def, sphereUnitNormal_of_mem_sphereSurface ha hx,
      ambientCurl_zonalSolidBodyVel]
    simp [sphericalCoriolis, dotProduct, Fin.sum_univ_three]; field_simp [ha.ne']; ring
  have hcross : crossProduct (sphereUnitNormal x) (zonalSolidBodyVel a u₀ x) =
      u₀ • scalarTangentialGrad (sphereUnitNormal x) (fun y ↦ y 2) x := by
    rw [sphereUnitNormal_of_mem_sphereSurface ha hx, scalarTangentialGrad_def,
      ambientGrad_coord 2, tangentProj_mulVec]; ext i; fin_cases i <;>
      simp [cross_apply, zonalSolidBodyVel, dotProduct, Fin.sum_univ_three] <;>
      field_simp [ha.ne']; linear_combination u₀ * hsum
  have hkin : scalarTangentialGrad (sphereUnitNormal x) (fun y ↦ (1 / 2 : ℝ) *
        dotProduct (zonalSolidBodyVel a u₀ y) (zonalSolidBodyVel a u₀ y)) x =
      (-u₀ ^ 2 * x 2 / a ^ 2) • scalarTangentialGrad (sphereUnitNormal x) (fun y ↦ y 2) x := by
    have hd : HasFDerivAt (fun y : Fin 3 → ℝ ↦ ((1 / 2 : ℝ) * (u₀ / a) ^ 2) *
        (y 0 * y 0 + y 1 * y 1)) _ x := (((((proj3 0).hasFDerivAt (x := x)).mul
        (proj3 0).hasFDerivAt).add (((proj3 1).hasFDerivAt (x := x)).mul
          (proj3 1).hasFDerivAt)).const_mul ((1 / 2 : ℝ) * (u₀ / a) ^ 2))
    have hgrad : ambientGrad (fun y ↦ (1 / 2 : ℝ) * dotProduct (zonalSolidBodyVel a u₀ y)
        (zonalSolidBodyVel a u₀ y)) x = ![(u₀ / a) ^ 2 * x 0, (u₀ / a) ^ 2 * x 1, 0] := by
      rw [half_zonalSq_eq]; ext i; rw [ambientGrad_apply, hd.fderiv]
      fin_cases i <;> simp [proj3] <;> ring
    rw [scalarTangentialGrad_def, hgrad, scalarTangentialGrad_def, ambientGrad_coord 2,
      sphereUnitNormal_of_mem_sphereSurface ha hx, tangentProj_mulVec, tangentProj_mulVec]
    ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three] <;> field_simp [ha.ne'] <;>
      [linear_combination -u₀ ^ 2 * x 0 * hsphere; linear_combination -u₀ ^ 2 * x 1 * hsphere;
        linear_combination -u₀ ^ 2 * x 2 * hsphere]
  rw [deriv_const, zero_add, add_assoc, potGrad_add_buoyGrad (sphereUnitNormal x) a g u₀ H c t
      (β := williamsonSteadyBuoyancy a g u₀ H c Ωrot) rfl hh_d hh, hvort, hcross, hkin,
    williamsonSteady_grad_depth]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  field_simp [ha.ne', hg]; ring
/-- **Exact nonlinear spherical TRSW steady-state theorem**: the stationary thermal Williamson-2
fields satisfy `IsContinuousTRSWSolution` on `sphereSurface a`. -/
theorem isContinuousTRSWSolution_williamsonSteady {a g u₀ H c Ωrot : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hA_nonneg : 0 ≤ a * Ωrot * u₀ + (1 / 2 : ℝ) * u₀ ^ 2)
    (hA_lt : a * Ωrot * u₀ + (1 / 2 : ℝ) * u₀ ^ 2 < g * H) :
    IsContinuousTRSWSolution (sphereSurface a) sphereUnitNormal (fun _ ↦ sphericalCoriolis a Ωrot)
      (fun _ ↦ zonalSolidBodyVel a u₀) (fun _ ↦ williamsonSteadyDepth a g u₀ H Ωrot)
      (fun _ ↦ williamsonSteadyBuoyancy a g u₀ H c Ωrot) := by
  let U : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | 0 < williamsonSteadyDepth a g u₀ H Ωrot x}
  have hh_s := contDiff_williamsonSteadyDepth a g u₀ H Ωrot 1
  have hΩU : sphereSurface a ⊆ U := fun _ hx ↦ (steadyDepth_pos ha hg hA_nonneg hA_lt hx).2
  have hu_s : ContDiff ℝ 1 (zonalSolidBodyVel a u₀) := contDiff_pi.mpr fun i ↦ by
    fin_cases i <;> [exact contDiff_const.mul (proj3 1).contDiff;
      exact contDiff_const.mul (proj3 0).contDiff; exact contDiff_const]
  have hb_c1 : ContDiffOn ℝ 1 (williamsonSteadyBuoyancy a g u₀ H c Ωrot) U :=
    contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_const.div (hh_s.contDiffOn.pow 2)
      fun _ (hx : 0 < williamsonSteadyDepth a g u₀ H Ωrot _) ↦ pow_ne_zero 2 hx.ne'))
  let φh : ℝ → ℝ := fun z ↦ H - (a * Ωrot * u₀ + (1 / 2 : ℝ) * u₀ ^ 2) / g * (z / a) ^ 2
  have hφh_d (z : ℝ) : DifferentiableAt ℝ φh z :=
    (differentiableAt_const H).sub (((differentiableAt_id.div_const a).pow 2).const_mul _)
  let φhb : ℝ → ℝ := fun z ↦ φh z * (g * (1 + c * H / φh z ^ 2))
  have hφhb_d : ∀ x ∈ sphereSurface a, DifferentiableAt ℝ φhb (x 2) := fun x hx ↦
    (hφh_d (x 2)).fun_mul ((((differentiableAt_const (c * H)).fun_div
      ((hφh_d (x 2)).fun_pow 2) (pow_ne_zero 2 (hΩU hx).ne')).const_add 1).const_mul g)
  refine ⟨univ, U, isOpen_univ, subset_univ _, isOpen_Ioi.preimage hh_s.continuous, hΩU,
    (hu_s.comp contDiff_snd).contDiffOn, hh_s.comp contDiff_snd |>.contDiffOn,
    hb_c1.comp contDiff_snd.contDiffOn (fun _ hp ↦ hp.2),
    ((continuous_const.mul ((proj3 2).continuous.div_const a)).comp continuous_snd).continuousOn,
    fun _ _ _ hx ↦ hΩU hx, fun _ _ x _ ↦ dotProduct_zonalSolidBodyVel_sphereUnitNormal a u₀ x,
    fun _ _ _ hx ↦ steady_momentum_eq ha hg.ne' hx (hΩU hx).ne',
    fun t _ x _ ↦ by
      rw [deriv_const, zero_add, show massFlux (fun _ ↦ zonalSolidBodyVel a u₀)
          (fun _ ↦ williamsonSteadyDepth a g u₀ H Ωrot) t =
          fun y ↦ φh (y 2) • zonalSolidBodyVel a u₀ y from funext fun _ ↦ rfl]
      exact div_zonal_mul_eq_zero a u₀ (hφh_d (x 2)),
    fun t _ x hx ↦ by
      rw [deriv_const, zero_add, show buoyancyFlux (fun _ ↦ zonalSolidBodyVel a u₀)
          (fun _ ↦ williamsonSteadyDepth a g u₀ H Ωrot)
          (fun _ ↦ williamsonSteadyBuoyancy a g u₀ H c Ωrot) t =
          fun y ↦ φhb (y 2) • zonalSolidBodyVel a u₀ y from funext fun _ ↦ rfl]
      exact div_zonal_mul_eq_zero a u₀ (hφhb_d x hx)⟩
/-- **Operator-split nonlinear spherical TRSW steady-state theorem**: the stationary thermal
Williamson-2 fields satisfy `IsSplitContinuousTRSWSolution` on `sphereSurface a`. -/
theorem isSplitContinuousTRSWSolution_williamsonSteady {a g u₀ H c Ωrot : ℝ} (ha : 0 < a)
    (hg : 0 < g) (hA_nonneg : 0 ≤ a * Ωrot * u₀ + (1 / 2 : ℝ) * u₀ ^ 2)
    (hA_lt : a * Ωrot * u₀ + (1 / 2 : ℝ) * u₀ ^ 2 < g * H) :
    IsSplitContinuousTRSWSolution (sphereSurface a) sphereUnitNormal
      (fun _ ↦ sphericalCoriolis a Ωrot) (fun _ ↦ zonalSolidBodyVel a u₀)
      (fun _ ↦ williamsonSteadyDepth a g u₀ H Ωrot)
      (fun _ ↦ williamsonSteadyBuoyancy a g u₀ H c Ωrot) :=
  (isSplitContinuousTRSWSolution_iff _ _ _ _ _ _).mpr
    (isContinuousTRSWSolution_williamsonSteady ha hg hA_nonneg hA_lt)
private lemma sphereInt_pos {a c₀ : ℝ} {F : (Fin 3 → ℝ) → ℝ} (ha : 0 < a) (hc₀ : 0 < c₀)
    (hcont : ContinuousOn F (sphereSurface a)) (hle : ∀ x ∈ sphereSurface a, c₀ ≤ F x) :
    0 < ∫ x in sphereSurface a, F x ∂euclideanSurfaceMeasure := by
  have hS := isCompactOrientedC2Surface_sphere ha
  have hc_int : (∫ _ in sphereSurface a, c₀ ∂euclideanSurfaceMeasure) =
      c₀ * ∫ _ in sphereSurface a, (1 : ℝ) ∂euclideanSurfaceMeasure := by
    simpa [mul_one] using integral_const_mul
      (μ := euclideanSurfaceMeasure.restrict (sphereSurface a)) c₀ (fun _ : Fin 3 → ℝ ↦ (1 : ℝ))
  exact lt_of_lt_of_le (hc_int ▸ mul_pos hc₀ hS.integral_one_surface_pos)
    (setIntegral_mono_on (hS.integrableOn_surface_of_continuousOn continuousOn_const)
      (hS.integrableOn_surface_of_continuousOn hcont) (measurableSet_sphereSurface a) hle)
private lemma earth_param_bounds : 0 < earthRadius ∧ 0 < earthGravity ∧
    0 ≤ earthRadius * earthRotationRate * williamsonMaxVel + (1 / 2 : ℝ) * williamsonMaxVel ^ 2 ∧
    earthRadius * earthRotationRate * williamsonMaxVel + (1 / 2 : ℝ) * williamsonMaxVel ^ 2 <
      earthGravity * williamsonBaseHeight := by
  norm_num [earthRadius, earthGravity, earthRotationRate, williamsonMaxVel, williamsonBaseHeight]
/-- **Concrete Earth instantiation and joint intended-domain non-vacuity**: at physical Earth
constants, `sphereSurface earthRadius` is a compact oriented $C^2$ surface without boundary, the
thermal Williamson-2 state solves both `IsContinuousTRSWSolution` and
`IsSplitContinuousTRSWSolution` with non-constant buoyancy and positive global invariants,
and all four continuous conservation laws hold directly. -/
theorem earthWilliamson_nonvacuity : let Ω := sphereSurface earthRadius
    let f : ℝ → (Fin 3 → ℝ) → ℝ := fun _ ↦ sphericalCoriolis earthRadius earthRotationRate
    let u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun _ ↦ zonalSolidBodyVel earthRadius williamsonMaxVel
    let h : ℝ → (Fin 3 → ℝ) → ℝ := fun _ ↦ williamsonSteadyDepth earthRadius earthGravity
      williamsonMaxVel williamsonBaseHeight earthRotationRate
    let b : ℝ → (Fin 3 → ℝ) → ℝ := fun _ ↦ williamsonSteadyBuoyancy earthRadius earthGravity
      williamsonMaxVel williamsonBaseHeight williamsonThermalCoeff earthRotationRate
    IsCompactOrientedC2Surface Ω ∅ sphereUnitNormal (fun _ ↦ 0) ∧
      IsContinuousTRSWSolution Ω sphereUnitNormal f u h b ∧
      IsSplitContinuousTRSWSolution Ω sphereUnitNormal f u h b ∧
      0 < totalMass Ω h 0 ∧ 0 < totalMassWeightedBuoyancy Ω h b 0 ∧ 0 < totalEnergy Ω u h b 0 ∧
      0 < totalEntropy Ω h b 0 ∧ b 0 ![earthRadius, 0, 0] ≠ b 0 ![0, 0, earthRadius] ∧
      (∀ t : ℝ, 0 ≤ t → deriv (totalMass Ω h) t = 0 ∧
        deriv (totalMassWeightedBuoyancy Ω h b) t = 0 ∧
        deriv (totalVorticity Ω sphereUnitNormal f u) t = 0 ∧
        deriv (totalEnergy Ω u h b) t = 0 ∧ deriv (totalEntropy Ω h b) t = 0) := by
  intro Ω f u h b; obtain ⟨ha, hg, hA_nn, hA_lt⟩ := earth_param_bounds
  have := isCompactOrientedC2Surface_sphere ha
  have hsol := isContinuousTRSWSolution_williamsonSteady (c := williamsonThermalCoeff) ha hg
    hA_nn hA_lt
  let hmin := williamsonBaseHeight - (earthRadius * earthRotationRate * williamsonMaxVel +
    (1 / 2 : ℝ) * williamsonMaxVel ^ 2) / earthGravity
  have hhmin : 0 < hmin := by dsimp [hmin]; norm_num [earthRadius, earthRotationRate,
    williamsonMaxVel, earthGravity, williamsonBaseHeight]
  have hh_ge : ∀ x ∈ Ω, hmin ≤ h 0 x := fun _ hx ↦ (steadyDepth_pos ha hg hA_nn hA_lt hx).1
  have hb_ge : ∀ x ∈ Ω, earthGravity ≤ b 0 x := fun x _ ↦ by
    have : 0 ≤ williamsonThermalCoeff * williamsonBaseHeight := by
      norm_num [williamsonThermalCoeff, williamsonBaseHeight, earthGravity]
    have : 0 ≤ williamsonThermalCoeff * williamsonBaseHeight / (h 0 x) ^ 2 := by positivity
    dsimp only [h] at this; dsimp only [b, williamsonSteadyBuoyancy]; nlinarith
  have hh_c : ContinuousOn (h 0) Ω :=
    (contDiff_williamsonSteadyDepth _ _ _ _ _ 1).continuous.continuousOn
  have hb_c : ContinuousOn (b 0) Ω := continuousOn_const.mul (continuousOn_const.add
    (continuousOn_const.div (hh_c.pow 2) fun x hx ↦ pow_ne_zero 2 (lt_of_lt_of_le hhmin
      (hh_ge x hx)).ne'))
  have husq_c : ContinuousOn (fun y ↦ dotProduct (u 0 y) (u 0 y)) Ω :=
    (continuousOn_const.mul (continuousOn_const.sub (((proj3 2).continuous.div_const
      earthRadius).pow 2).continuousOn)).congr fun _ hy ↦
        dotProduct_zonalSolidBodyVel_self ha williamsonMaxVel hy
  refine ⟨inferInstance, hsol, isSplitContinuousTRSWSolution_williamsonSteady
      (c := williamsonThermalCoeff) ha hg hA_nn hA_lt,
    sphereInt_pos ha hhmin hh_c hh_ge, sphereInt_pos ha (mul_pos hhmin hg) (hh_c.mul hb_c)
      (fun x hx ↦ mul_le_mul (hh_ge x hx) (hb_ge x hx) hg.le
        (lt_of_lt_of_le hhmin (hh_ge x hx)).le),
    sphereInt_pos ha (by positivity : 0 < (1 / 2 : ℝ) * hmin * (hmin * earthGravity))
      (((continuousOn_const.mul hh_c).mul husq_c).add
        ((continuousOn_const.mul hh_c).mul (hh_c.mul hb_c))) fun x hx ↦ by
      rw [elementalEnergy_def]
      have hdot : 0 ≤ dotProduct (u 0 x) (u 0 x) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have hh0 : 0 ≤ h 0 x := by linarith [hh_ge x hx]
      have hke : 0 ≤ (1 / 2 : ℝ) * h 0 x * dotProduct (u 0 x) (u 0 x) := by positivity
      have hpe : (1 / 2 : ℝ) * hmin * (hmin * earthGravity) ≤
          (1 / 2 : ℝ) * h 0 x * (h 0 x * b 0 x) := mul_le_mul (by linarith [hh_ge x hx])
        (mul_le_mul (hh_ge x hx) (hb_ge x hx) hg.le hh0) (by positivity) (by linarith)
      linarith,
    sphereInt_pos ha (by positivity : 0 < (1 / 2 : ℝ) * hmin * earthGravity ^ 2)
      (((continuousOn_const.mul ((hh_c.mul hb_c).pow 2)).div hh_c)
        fun x hx ↦ (lt_of_lt_of_le hhmin (hh_ge x hx)).ne') fun x hx ↦ by
      rw [elementalEntropy_eq_half_mul_sq (lt_of_lt_of_le hhmin (hh_ge x hx)).ne']
      exact mul_le_mul (by linarith [hh_ge x hx]) (pow_le_pow_left₀ hg.le (hb_ge x hx) 2)
        (sq_nonneg earthGravity) (by linarith [hh_ge x hx]),
    by dsimp only [b]; norm_num [williamsonSteadyBuoyancy, williamsonSteadyDepth, earthRadius,
      earthGravity, williamsonMaxVel, williamsonBaseHeight, williamsonThermalCoeff,
      earthRotationRate],
    fun _ ht ↦ let ⟨hm, hb_cons⟩ := continuous_mass_and_buoyancy_conservation hsol ht
      ⟨hm, hb_cons, continuous_vorticity_conservation hsol (fun _ _ _ _ ↦ rfl) ht,
        continuous_energy_conservation hsol ht, continuous_entropy_conservation hsol ht⟩⟩

/-! ### 2. Continuous Source-Errata Counterexamples on `sphereSurface a` -/

private lemma midLat_mem (a : ℝ) :
    ![(Real.sqrt 3 / 2) * a, 0, (1 / 2 : ℝ) * a] ∈ sphereSurface a := by
  rw [mem_sphereSurface_iff]; simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num); nlinarith
private lemma midLat_grad_z_two {a : ℝ} (ha : 0 < a) :
    scalarTangentialGrad (sphereUnitNormal ![(Real.sqrt 3 / 2) * a, 0, (1 / 2 : ℝ) * a])
      (fun y ↦ y 2) ![(Real.sqrt 3 / 2) * a, 0, (1 / 2 : ℝ) * a] 2 = 3 / 4 := by
  rw [scalarTangentialGrad_def, ambientGrad_coord 2, sphereUnitNormal_of_mem_sphereSurface ha
    (midLat_mem a), tangentProj_mulVec]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct_single, mul_one, Pi.single_eq_same, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]; field_simp [ha.ne']; ring
/-- **Erratum counterexample (steady-state breakdown under `rawPotential`)**: at physical Earth
parameters, replacing `potential` by `rawPotential` in the momentum equation yields a nonzero
residual for the thermal Williamson-2 state on `sphereSurface earthRadius` at $\theta = \pi/6$. -/
theorem erratum_rawPotential_breaks_steady_state :
    let a := earthRadius; let g := earthGravity; let u₀ := williamsonMaxVel
    let H := williamsonBaseHeight; let c := williamsonThermalCoeff; let Ωrot := earthRotationRate
    let x₀ : Fin 3 → ℝ := ![(Real.sqrt 3 / 2) * a, 0, (1 / 2 : ℝ) * a]
    let f : ℝ → (Fin 3 → ℝ) → ℝ := fun _ ↦ sphericalCoriolis a Ωrot
    let u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ ↦ zonalSolidBodyVel a u₀
    let h : ℝ → (Fin 3 → ℝ) → ℝ := fun _ ↦ williamsonSteadyDepth a g u₀ H Ωrot
    let b : ℝ → (Fin 3 → ℝ) → ℝ := fun _ ↦ williamsonSteadyBuoyancy a g u₀ H c Ωrot
    x₀ ∈ sphereSurface a ∧ deriv (fun s ↦ u s x₀) 0 +
      absVorticity sphereUnitNormal f u 0 x₀ • crossProduct (sphereUnitNormal x₀) (u 0 x₀) +
      scalarTangentialGrad (sphereUnitNormal x₀) (rawPotential u h b g 0) x₀ +
      ((1 / 2 : ℝ) * b 0 x₀) • scalarTangentialGrad (sphereUnitNormal x₀) (h 0) x₀ ≠ 0 := by
  intro a g u₀ H c Ωrot x₀ f u h b; obtain ⟨ha, hg, hA_nn, hA_lt⟩ := earth_param_bounds
  have hx₀ := midLat_mem a; refine ⟨hx₀, fun hzero ↦ ?_⟩
  have hh_x₀ : h 0 x₀ ≠ 0 := (steadyDepth_pos ha hg hA_nn hA_lt hx₀).2.ne'
  have htrue := steady_momentum_eq (c := c) (t := 0) ha hg.ne' hx₀ hh_x₀
  have hh_d := (contDiff_williamsonSteadyDepth a g u₀ H Ωrot 1).differentiable one_ne_zero x₀
  have hhb_d : DifferentiableAt ℝ (fun y ↦ h 0 y * b 0 y) x₀ := hh_d.fun_mul
    (((hh_d.pow 2).inv (pow_ne_zero 2 hh_x₀)).const_mul (c * H) |>.const_add 1 |>.const_mul g)
  have hpot_d : DifferentiableAt ℝ (potential u h b 0) x₀ :=
    (differentiableAt_half_zonalSq a u₀ x₀).fun_add (hhb_d.const_mul (1 / 2 : ℝ))
  rw [show rawPotential u h b g 0 = fun y ↦ potential u h b 0 y + ((g - 1) / 2) * (h 0 y * b 0 y)
      from funext fun y ↦ by simp only [rawPotential_def, potential_def]; ring,
    scalarTangentialGrad_add (sphereUnitNormal x₀) hpot_d (hhb_d.const_mul ((g - 1) / 2)),
    scalarTangentialGrad_smul (sphereUnitNormal x₀) ((g - 1) / 2) hhb_d] at hzero
  have hcomp2 := congrFun (show ((g - 1) / 2) •
      scalarTangentialGrad (sphereUnitNormal x₀) (fun y ↦ h 0 y * b 0 y) x₀ = 0 by
    ext i; have hi := congrFun hzero i; have ht := congrFun htrue i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ht ⊢; linarith) 2
  rw [show (fun y ↦ h 0 y * b 0 y) = fun y ↦ williamsonSteadyDepth a g u₀ H Ωrot y *
      (g * (1 + c * H / (williamsonSteadyDepth a g u₀ H Ωrot y) ^ 2)) from rfl,
    (tpc_aux (sphereUnitNormal x₀) g c H hh_d hh_x₀).1, williamsonSteady_grad_depth] at hcomp2
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcomp2
  rw [show x₀ = ![(Real.sqrt 3 / 2) * a, 0, (1 / 2 : ℝ) * a] from rfl,
    midLat_grad_z_two ha] at hcomp2
  dsimp only [h, a, g, u₀, H, c, Ωrot] at hcomp2
  norm_num [williamsonSteadyDepth, earthRadius, earthGravity, williamsonMaxVel,
    williamsonBaseHeight, williamsonThermalCoeff, earthRotationRate] at hcomp2
/-- **Erratum counterexample (energy non-conservation under `rawPotential`)**: for every sphere
radius `0 < a`, gravity `g ≠ 1`, and rotation rate `Ωrot`, there exists an explicit $C^1$ state
`(u, h, b)` on `V ×ˢ U` (`0 ∈ V`, `sphereSurface a ⊆ U`) satisfying the raw momentum, mass, and
buoyancy equations at `t = 0` on `sphereSurface a`, yet `deriv (totalEnergy _ u h b) 0 ≠ 0`. -/
theorem erratum_rawPotential_energy_not_conserved {a g Ωrot : ℝ} (ha : 0 < a) (hg : g ≠ 1) :
    let Ω := sphereSurface a; let f : ℝ → (Fin 3 → ℝ) → ℝ := fun _ ↦ sphericalCoriolis a Ωrot
    ∃ (V : Set ℝ) (U : Set (Fin 3 → ℝ))
      (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (h b : ℝ → (Fin 3 → ℝ) → ℝ),
      IsOpen V ∧ (0 : ℝ) ∈ V ∧ IsOpen U ∧ Ω ⊆ U ∧ ContDiffOn ℝ 1 (Function.uncurry u) (V ×ˢ U) ∧
        ContDiffOn ℝ 1 (Function.uncurry h) (V ×ˢ U) ∧
        ContDiffOn ℝ 1 (Function.uncurry b) (V ×ˢ U) ∧
        (∀ x ∈ Ω, 0 < h 0 x) ∧ (∀ x ∈ Ω, dotProduct (u 0 x) (sphereUnitNormal x) = 0) ∧
        (∀ x ∈ Ω, deriv (fun s ↦ u s x) 0 +
          absVorticity sphereUnitNormal f u 0 x • crossProduct (sphereUnitNormal x) (u 0 x) +
          scalarTangentialGrad (sphereUnitNormal x) (rawPotential u h b g 0) x +
          ((1 / 2 : ℝ) * b 0 x) • scalarTangentialGrad (sphereUnitNormal x) (h 0) x = 0) ∧
        (∀ x ∈ Ω, deriv (fun s ↦ h s x) 0 +
          vecSurfaceDiv (sphereUnitNormal x) (massFlux u h 0) x = 0) ∧
        (∀ x ∈ Ω, deriv (fun s ↦ h s x * b s x) 0 +
          vecSurfaceDiv (sphereUnitNormal x) (buoyancyFlux u h b 0) x = 0) ∧
        deriv (totalEnergy Ω u h b) 0 ≠ 0 := by
  intro Ω f; obtain ⟨i, hi_pos⟩ : ∃ i : Fin 3,
      0 < ∫ x in Ω, (1 - (x i / a) ^ 2) ∂euclideanSurfaceMeasure := by
    have hint (k : Fin 3) : IntegrableOn (fun x : Fin 3 → ℝ ↦ 1 - (x k / a) ^ 2) Ω
        euclideanSurfaceMeasure := integrableOn_sphereSurface_of_continuousOn
      (continuousOn_const.sub (((proj3 k).continuous.div_const a).pow 2).continuousOn)
    have hsum : (∫ x in Ω, (1 - (x 0 / a) ^ 2) ∂euclideanSurfaceMeasure) +
          (∫ x in Ω, (1 - (x 1 / a) ^ 2) ∂euclideanSurfaceMeasure) +
          (∫ x in Ω, (1 - (x 2 / a) ^ 2) ∂euclideanSurfaceMeasure) =
        ∫ _ in Ω, (2 : ℝ) ∂euclideanSurfaceMeasure := by
      rw [← integral_add (hint 0) (hint 1), ← integral_add ((hint 0).fun_add (hint 1)) (hint 2)]
      refine setIntegral_congr_fun (measurableSet_sphereSurface a) fun x hx ↦ ?_
      have hsq : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = a ^ 2 := by
        simpa [Ω, dotProduct, Fin.sum_univ_three] using hx
      field_simp [ha.ne']; linear_combination -hsq
    by_contra hall; push Not at hall; linarith [sphereInt_pos ha two_pos continuousOn_const
      (fun _ _ ↦ le_rfl), hall 0, hall 1, hall 2]
  let u₀ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x ↦ Pi.single i 1 - (x i / a ^ 2) • x
  let b₀ : (Fin 3 → ℝ) → ℝ := fun x ↦ 2 + x i / a
  let P₀ : (Fin 3 → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * dotProduct (u₀ x) (u₀ x) + g * b₀ x
  let rhsU : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x ↦ -((dotProduct (a⁻¹ • x) (ambientCurl u₀ x) +
    sphericalCoriolis a Ωrot x) • crossProduct (a⁻¹ • x) (u₀ x) +
    scalarTangentialGrad (a⁻¹ • x) P₀ x)
  let rhsH : (Fin 3 → ℝ) → ℝ := fun x ↦ -vecSurfaceDiv (a⁻¹ • x) (fun y ↦ (2 : ℝ) • u₀ y) x
  let rhsHB : (Fin 3 → ℝ) → ℝ := fun x ↦ -vecSurfaceDiv (a⁻¹ • x) (fun y ↦ (2 * b₀ y) • u₀ y) x
  let u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ := fun t x ↦ u₀ x + t • rhsU x
  let h : ℝ → (Fin 3 → ℝ) → ℝ := fun t x ↦ 2 * Real.exp (t * (rhsH x / 2))
  let b : ℝ → (Fin 3 → ℝ) → ℝ := fun t x ↦ (2 * b₀ x + t * rhsHB x) / h t x
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hkp : ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦ a⁻¹ • x) :=
    contDiff_pi.mpr fun k ↦ contDiff_const.mul (proj3 k).contDiff
  have hu0_2 : ContDiff ℝ 2 u₀ := contDiff_pi.mpr fun j ↦
    contDiff_const.sub (((proj3 i).contDiff.div_const (a ^ 2)).mul (proj3 j).contDiff)
  have hb0_2 : ContDiff ℝ 2 b₀ := contDiff_const.add ((proj3 i).contDiff.div_const a)
  have hJe {q : (Fin 3 → ℝ) → Fin 3 → ℝ} (hq : ContDiff ℝ 2 q) (m k) :
      ContDiff ℝ 1 (fun x ↦ ambientJacobian q x m k) :=
    ((contDiff_pi.mp hq m).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hsdiv {q : (Fin 3 → ℝ) → Fin 3 → ℝ} (hq : ContDiff ℝ 2 q) :
      ContDiff ℝ 1 (fun x ↦ vecSurfaceDiv (a⁻¹ • x) q x) := by
    rw [show (fun x ↦ vecSurfaceDiv (a⁻¹ • x) q x) = fun x ↦ ∑ m : Fin 3, ∑ k : Fin 3,
        ambientJacobian q x m k * ((1 : Matrix (Fin 3) (Fin 3) ℝ) k m - (a⁻¹ • x) k * (a⁻¹ • x) m)
        from funext fun x ↦ by
          simp [vecSurfaceDiv_def, dirVecSurfaceGrad_def, Matrix.trace, Matrix.mul_apply]]
    exact ContDiff.sum fun m _ ↦ ContDiff.sum fun k _ ↦ (hJe hq m k).mul
      (contDiff_const.sub ((contDiff_pi.mp hkp k).mul (contDiff_pi.mp hkp m)))
  have hcurl : ContDiff ℝ 1 (ambientCurl u₀) := contDiff_pi.mpr fun k ↦ by
    fin_cases k <;> [exact (hJe hu0_2 2 1).sub (hJe hu0_2 1 2);
      exact (hJe hu0_2 0 2).sub (hJe hu0_2 2 0); exact (hJe hu0_2 1 0).sub (hJe hu0_2 0 1)]
  have hP0 : ContDiff ℝ 2 P₀ := (contDiff_const.mul (ContDiff.sum fun k _ ↦
    (contDiff_pi.mp hu0_2 k).mul (contDiff_pi.mp hu0_2 k))).add (contDiff_const.mul hb0_2)
  have hgP : ContDiff ℝ 1 (ambientGrad P₀) := contDiff_pi.mpr fun _ ↦
    (hP0.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgradP : ContDiff ℝ 1 (fun x ↦ scalarTangentialGrad (a⁻¹ • x) P₀ x) :=
    contDiff_pi.mpr fun m ↦ by
      rw [show (fun x ↦ scalarTangentialGrad (a⁻¹ • x) P₀ x m) = fun x ↦ ∑ j : Fin 3,
          ((1 : Matrix (Fin 3) (Fin 3) ℝ) m j - (a⁻¹ • x) m * (a⁻¹ • x) j) * ambientGrad P₀ x j
          from funext fun x ↦ by simp [scalarTangentialGrad_def, Matrix.mulVec, dotProduct]]
      exact ContDiff.sum fun j _ ↦ (contDiff_const.sub
        ((contDiff_pi.mp hkp m).mul (contDiff_pi.mp hkp j))).mul (contDiff_pi.mp hgP j)
  have hrhsU_c1 : ContDiff ℝ 1 rhsU := (((ContDiff.sum fun k _ ↦ (contDiff_pi.mp hkp k).mul
    (contDiff_pi.mp hcurl k)).add (contDiff_const.mul ((proj3 2).contDiff.div_const a))).smul
      (contDiff_pi.mpr fun k ↦ by
        fin_cases k <;> simp only [cross_apply] <;> exact ((contDiff_pi.mp hkp _).mul
          (contDiff_pi.mp (hu0_2.of_le h12) _)).sub ((contDiff_pi.mp hkp _).mul
          (contDiff_pi.mp (hu0_2.of_le h12) _))) |>.add hgradP).neg
  have hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (univ ×ˢ univ) := (((hu0_2.of_le h12).comp
    contDiff_snd).add (contDiff_fst.smul (hrhsU_c1.comp contDiff_snd))).contDiffOn
  have hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) (univ ×ˢ univ) := (contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_fst.mul ((((hsdiv ((contDiff_const (c := (2 : ℝ))).smul
      hu0_2)).neg).div_const 2).comp contDiff_snd)))).contDiffOn
  have hb_c1 : ContDiffOn ℝ 1 (Function.uncurry b) (univ ×ˢ univ) :=
    ((((contDiff_const.mul ((hb0_2.of_le h12).comp contDiff_snd)).add
      (contDiff_fst.mul (((hsdiv (((contDiff_const (c := (2 : ℝ))).mul hb0_2).smul
        hu0_2)).neg).comp contDiff_snd))).contDiffOn)).div hh_c1 fun ⟨t, x⟩ _ ↦
          (mul_pos two_pos (Real.exp_pos (t * (rhsH x / 2)))).ne'
  have htan_eq : ∀ x ∈ Ω, dotProduct (u 0 x) (sphereUnitNormal x) = 0 := fun x hx ↦ by
    have hx_dot : dotProduct x x = a ^ 2 := hx; rw [sphereUnitNormal_of_mem_sphereSurface ha hx]
    simp only [u, u₀, zero_smul, add_zero, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      single_dotProduct, smul_eq_mul, hx_dot]; field_simp [ha.ne']; ring
  have hmom_eq : ∀ x ∈ Ω, deriv (fun s ↦ u s x) 0 + absVorticity sphereUnitNormal f u 0 x •
      crossProduct (sphereUnitNormal x) (u 0 x) + scalarTangentialGrad (sphereUnitNormal x)
        (rawPotential u h b g 0) x + ((1 / 2 : ℝ) * b 0 x) •
      scalarTangentialGrad (sphereUnitNormal x) (h 0) x = 0 := fun x hx ↦ by
    rw [(((hasDerivAt_id' (0 : ℝ)).smul_const (rhsU x)).const_add (u₀ x)).deriv, one_smul,
      absVorticity_def, show u 0 = u₀ from funext fun _ ↦ by simp [u], show h 0 = fun _ ↦ (2 : ℝ)
        from funext fun _ ↦ by simp [h], show rawPotential u h b g 0 = P₀ from funext fun _ ↦ by
        simp [rawPotential_def, P₀, u, h, b]; ring, sphereUnitNormal_of_mem_sphereSurface ha hx,
      scalarTangentialGrad_const, smul_zero, add_zero]; dsimp only [f, rhsU]; abel
  have hmass_eq : ∀ x ∈ Ω, deriv (fun s ↦ h s x) 0 + vecSurfaceDiv (sphereUnitNormal x)
      (massFlux u h 0) x = 0 := fun x hx ↦ by
    rw [((((hasDerivAt_id' (0 : ℝ)).mul_const (rhsH x / 2)).exp).const_mul 2).deriv,
      zero_mul, Real.exp_zero, one_mul, one_mul,
      show massFlux u h 0 = fun y ↦ (2 : ℝ) • u₀ y from
        funext fun _ ↦ by simp [massFlux_def, u, h],
      sphereUnitNormal_of_mem_sphereSurface ha hx]
    dsimp [rhsH]; ring
  have hbuoy_eq : ∀ x ∈ Ω, deriv (fun s ↦ h s x * b s x) 0 +
      vecSurfaceDiv (sphereUnitNormal x) (buoyancyFlux u h b 0) x = 0 := fun x hx ↦ by
    rw [show (fun s ↦ h s x * b s x) = fun s ↦ 2 * b₀ x + s * rhsHB x from funext fun s ↦
        mul_div_cancel₀ _ (by dsimp [h]; positivity),
      (((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _).deriv, one_mul,
      show buoyancyFlux u h b 0 = fun y ↦ (2 * b₀ y) • u₀ y from funext fun _ ↦ by
        simp [buoyancyFlux_def, u, h, b], sphereUnitNormal_of_mem_sphereSurface ha hx]
    dsimp [rhsHB]; ring
  have hS := isCompactOrientedC2Surface_sphere ha
  have hdrift := rawPotential_energy_drift (Ω := Ω) (kField := sphereUnitNormal) (f := f) (u := u)
    (h := h) (b := b) (g := g) (V := univ) (U := univ) (t := 0) isOpen_univ trivial isOpen_univ
    (subset_univ _) hu_c1 hh_c1 hb_c1 htan_eq hmom_eq hmass_eq hbuoy_eq
  have hint_eq : (∫ x in Ω, dotProduct (massFlux u h 0 x) (scalarTangentialGrad
        (sphereUnitNormal x) (fun y ↦ h 0 y * b 0 y) x) ∂euclideanSurfaceMeasure) =
      (4 / a) * ∫ x in Ω, (1 - (x i / a) ^ 2) ∂euclideanSurfaceMeasure := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun (measurableSet_sphereSurface a)
      fun x hx ↦ ?_; have hx_dot : dotProduct x x = a ^ 2 := hx
    have hstg_xi : scalarTangentialGrad (sphereUnitNormal x) (proj3 i) x = u₀ x := by
      change scalarTangentialGrad (sphereUnitNormal x) (fun y : Fin 3 → ℝ ↦ y i) x = _
      rw [scalarTangentialGrad_def, ambientGrad_coord i, sphereUnitNormal_of_mem_sphereSurface
        ha hx, tangentProj_mulVec]; ext j; simp only [u₀, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, dotProduct_single, mul_one]; field_simp [ha.ne']
    have hu0_sq : dotProduct (u₀ x) (u₀ x) = 1 - (x i / a) ^ 2 := by
      simp only [u₀, sub_dotProduct, dotProduct_sub, single_dotProduct, dotProduct_single,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_one, hx_dot, Pi.sub_apply,
        Pi.smul_apply, Pi.single_eq_same]; field_simp [ha.ne']; ring
    rw [show massFlux u h 0 x = (2 : ℝ) • u₀ x by simp [massFlux_def, u, h], show (fun y ↦
        h 0 y * b 0 y) = fun y ↦ 4 + (2 / a) * proj3 i y from funext fun y ↦ by
        simp [h, b, b₀, proj3]; ring, scalarTangentialGrad_add (sphereUnitNormal x)
        (differentiableAt_const 4) (((proj3 i).differentiableAt (x := x)).const_mul (2 / a)),
      scalarTangentialGrad_const, zero_add, scalarTangentialGrad_smul (sphereUnitNormal x) (2 / a)
        ((proj3 i).differentiableAt (x := x)), hstg_xi, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, hu0_sq]; ring
  exact ⟨univ, univ, u, h, b, isOpen_univ, trivial, isOpen_univ, subset_univ _, hu_c1, hh_c1,
    hb_c1, fun x _ ↦ by simp [h], htan_eq, hmom_eq, hmass_eq, hbuoy_eq, by
      rw [hdrift, hint_eq]; exact mul_ne_zero (fun h0 ↦ hg (by linarith))
        (mul_pos (by positivity) hi_pos).ne'⟩
/-- Uncorrected printed Williamson-2 depth formula with $f(x)$ in place of $\Omega$. -/
def rawPrintedWilliamsonDepth (a g u₀ H Ωrot : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  H - (a * sphericalCoriolis a Ωrot x * u₀ + (1 / 2 : ℝ) * u₀ ^ 2) / g * (x 2 / a) ^ 2
/-- **Erratum counterexample (printed `a f u₀` depth is not a steady state)**: at physical Earth
parameters on `sphereSurface earthRadius`, replacing `williamsonSteadyDepth` by
`rawPrintedWilliamsonDepth` yields a nonzero stationary momentum residual at $\theta = \pi/6$. -/
theorem erratum_printed_af_williamson_not_steady :
    let a := earthRadius; let g := earthGravity; let u₀ := williamsonMaxVel
    let H := williamsonBaseHeight; let c := williamsonThermalCoeff; let Ωrot := earthRotationRate
    let x₀ : Fin 3 → ℝ := ![(Real.sqrt 3 / 2) * a, 0, (1 / 2 : ℝ) * a]
    let f : ℝ → (Fin 3 → ℝ) → ℝ := fun _ ↦ sphericalCoriolis a Ωrot
    let u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ ↦ zonalSolidBodyVel a u₀
    let hRaw : ℝ → (Fin 3 → ℝ) → ℝ := fun _ ↦ rawPrintedWilliamsonDepth a g u₀ H Ωrot
    let bRaw : ℝ → (Fin 3 → ℝ) → ℝ := fun _ y ↦ g * (1 + c * H / (hRaw 0 y) ^ 2)
    x₀ ∈ sphereSurface a ∧ deriv (fun s ↦ u s x₀) 0 +
      absVorticity sphereUnitNormal f u 0 x₀ • crossProduct (sphereUnitNormal x₀) (u 0 x₀) +
      scalarTangentialGrad (sphereUnitNormal x₀) (potential u hRaw bRaw 0) x₀ +
      ((1 / 2 : ℝ) * bRaw 0 x₀) • scalarTangentialGrad (sphereUnitNormal x₀) (hRaw 0) x₀ ≠ 0 := by
  intro a g u₀ H c Ωrot x₀ f u hRaw bRaw; obtain ⟨ha, hg, hA_nn, hA_lt⟩ := earth_param_bounds
  have hx₀ := midLat_mem a; refine ⟨hx₀, fun hzero ↦ ?_⟩
  have hhTrue_ne : williamsonSteadyDepth a g u₀ H Ωrot x₀ ≠ 0 :=
    (steadyDepth_pos ha hg hA_nn hA_lt hx₀).2.ne'
  have hhRaw_ne : hRaw 0 x₀ ≠ 0 := by dsimp only [hRaw, x₀, a, g, u₀, H, Ωrot]; norm_num
    [rawPrintedWilliamsonDepth, sphericalCoriolis, earthRadius, earthGravity, williamsonMaxVel,
      williamsonBaseHeight, earthRotationRate]
  have htrue := steady_momentum_eq (c := c) (t := 0) ha hg.ne' hx₀ hhTrue_ne
  have hhTrue_d := (contDiff_williamsonSteadyDepth a g u₀ H Ωrot 1).differentiable one_ne_zero x₀
  have hhRaw_d : DifferentiableAt ℝ (hRaw 0) x₀ := by
    change DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ H - ((a * (2 * Ωrot * (proj3 2 y * a⁻¹)) * u₀ +
      (1 / 2 : ℝ) * u₀ ^ 2) * g⁻¹) * (proj3 2 y * a⁻¹) ^ 2) x₀
    have hz := ((proj3 2).differentiableAt (x := x₀)).mul_const a⁻¹
    exact (differentiableAt_const H).sub ((((((hz.const_mul (2 * Ωrot)).const_mul a).mul_const
      u₀).add_const _).mul_const g⁻¹).fun_mul (hz.fun_pow 2))
  rw [add_assoc, potGrad_add_buoyGrad (sphereUnitNormal x₀) a g u₀ H c 0 (β := bRaw 0) rfl hhRaw_d
    hhRaw_ne] at hzero
  rw [add_assoc, potGrad_add_buoyGrad (sphereUnitNormal x₀) a g u₀ H c 0
    (β := williamsonSteadyBuoyancy a g u₀ H c Ωrot) rfl hhTrue_d hhTrue_ne] at htrue
  have hdiff_grad : scalarTangentialGrad (sphereUnitNormal x₀)
      (fun y ↦ hRaw 0 y - williamsonSteadyDepth a g u₀ H Ωrot y) x₀ = 0 :=
    (smul_eq_zero.mp (show g • scalarTangentialGrad (sphereUnitNormal x₀)
        (fun y ↦ hRaw 0 y - williamsonSteadyDepth a g u₀ H Ωrot y) x₀ = 0 by
      rw [scalarTangentialGrad_sub (sphereUnitNormal x₀) hhRaw_d hhTrue_d]
      ext i; have hi := congrFun hzero i; have ht := congrFun htrue i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hi ht ⊢
      linarith)).resolve_left hg.ne'
  have hz := (hasDerivAt_id' (x₀ 2)).div_const a
  have hd_diff : HasDerivAt
      (fun z : ℝ ↦ (a * Ωrot * u₀ / g) * ((z / a) ^ 2 - 2 * (z / a) ^ 3))
      ((a * Ωrot * u₀ / g) * (2 * x₀ 2 * a⁻¹ ^ 2 - 6 * x₀ 2 ^ 2 * a⁻¹ ^ 3)) (x₀ 2) :=
    (((hz.pow 2).fun_sub ((hz.pow 3).const_mul 2)).const_mul (a * Ωrot * u₀ / g)).congr_deriv
      (by simp only [div_eq_mul_inv]; ring)
  have hcomp2 := congrFun hdiff_grad 2
  rw [show (fun y ↦ hRaw 0 y - williamsonSteadyDepth a g u₀ H Ωrot y) = fun y ↦ (a * Ωrot * u₀ /
      g) * ((y 2 / a) ^ 2 - 2 * (y 2 / a) ^ 3) from funext fun y ↦ by
        dsimp only [hRaw, rawPrintedWilliamsonDepth, williamsonSteadyDepth, sphericalCoriolis]
        ring,
    scalarTangentialGrad_comp_z (sphereUnitNormal x₀) hd_diff] at hcomp2
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcomp2
  rw [show x₀ = ![(Real.sqrt 3 / 2) * a, 0, (1 / 2 : ℝ) * a] from rfl,
    midLat_grad_z_two ha] at hcomp2
  dsimp only [a, g, Ωrot, u₀] at hcomp2
  norm_num [earthRadius, earthGravity, earthRotationRate, williamsonMaxVel] at hcomp2

/-! ### 3. Modified Galewsky Initial Condition -/

/-- Base fluid depth $H = 10^4\,\mathrm{m}$ for the modified Galewsky benchmark. -/
def galewskyBaseDepth : ℝ := 10000
/-- Peak zonal jet speed $u_0 = 80\,\mathrm{m\,s^{-1}}$ for the modified Galewsky benchmark. -/
def galewskyMaxVel : ℝ := 80
/-- Southern jet boundary latitude $\theta_0 = \pi / 7$. -/
def galewskyLat0 : ℝ := Real.pi / 7
/-- Northern jet boundary latitude $\theta_1 = \pi / 2 - \pi / 7$. -/
def galewskyLat1 : ℝ := Real.pi / 2 - Real.pi / 7
/-- Perturbation center latitude $\theta_2 = \pi / 4$. -/
def galewskyLat2 : ℝ := Real.pi / 4
/-- Longitudinal Gaussian decay parameter $\gamma_2 = 3$. -/
def galewskyLonScale : ℝ := 3
/-- Latitudinal Gaussian decay parameter $\gamma_3 = 15$. -/
def galewskyLatScale : ℝ := 15
/-- Normalization constant $\gamma_1(\theta_0, \theta_1) = \exp(-4(\theta_1-\theta_0)^{-2})$. -/
def galewskyNormConst (θ₀ θ₁ : ℝ) : ℝ := Real.exp (-4 / (θ₁ - θ₀) ^ 2)
/-- Compactly supported Galewsky zonal jet velocity profile on $(\theta_0, \theta_1)$. -/
def galewskyJetVel (u₀ θ₀ θ₁ θ : ℝ) : ℝ := if θ₀ < θ ∧ θ < θ₁ then
  (u₀ / galewskyNormConst θ₀ θ₁) * Real.exp ((θ - θ₀)⁻¹ * (θ - θ₁)⁻¹) else 0
/-- Localized Gaussian height/buoyancy perturbation for the modified Galewsky test. -/
def galewskyPerturbation (γ₂ γ₃ θ₂ lam θ : ℝ) : ℝ :=
  120 * Real.cos θ * Real.exp (-(γ₂ * lam) ^ 2) * Real.exp (-(γ₃ * (θ - θ₂)) ^ 2)
/-- Uncorrected printed Galewsky perturbation omitting the square on $(\theta - \theta_2)$. -/
def rawPrintedGalewskyPerturbation (γ₂ γ₃ θ₂ lam θ : ℝ) : ℝ :=
  120 * Real.cos θ * Real.exp (-(γ₂ * lam) ^ 2) * Real.exp (-γ₃ ^ 2 * (θ - θ₂))
/-- Geostrophically balanced unperturbed Galewsky depth profile. -/
def galewskyUnperturbedDepth (a g H u₀ Ωrot θ₀ θ₁ θ : ℝ) : ℝ :=
  H - (a / g) * ∫ θ' in -(Real.pi / 2)..θ, galewskyJetVel u₀ θ₀ θ₁ θ' *
    (2 * Ωrot * Real.sin θ' + Real.tan θ' / a * galewskyJetVel u₀ θ₀ θ₁ θ')
/-- Perturbed modified Galewsky initial depth $h = h_{\mathrm{bal}} + p$. -/
def galewskyDepth (a g H u₀ Ωrot θ₀ θ₁ γ₂ γ₃ θ₂ lam θ : ℝ) : ℝ :=
  galewskyUnperturbedDepth a g H u₀ Ωrot θ₀ θ₁ θ + galewskyPerturbation γ₂ γ₃ θ₂ lam θ
/-- Modified Galewsky initial buoyancy $b = g + \frac{1}{120} p$. -/
def galewskyBuoyancy (g γ₂ γ₃ θ₂ lam θ : ℝ) : ℝ :=
  g + (1 / 120 : ℝ) * galewskyPerturbation γ₂ γ₃ θ₂ lam θ
/-- `galewskyJetVel` vanishes outside the open latitude band $(\theta_0, \theta_1)$. -/
theorem galewskyJetVel_eq_zero_of_not_mem_Ioo {u₀ θ₀ θ₁ θ : ℝ} (hθ : θ ∉ Ioo θ₀ θ₁) :
    galewskyJetVel u₀ θ₀ θ₁ θ = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hθ
/-- On $(\theta_0, \theta_1)$ with $0 < u_0$, `galewskyJetVel` is in $(0, u_0]$. -/
theorem galewskyJetVel_pos_and_le {u₀ θ₀ θ₁ θ : ℝ} (hu₀ : 0 < u₀) (hθ : θ ∈ Ioo θ₀ θ₁) :
    0 < galewskyJetVel u₀ θ₀ θ₁ θ ∧ galewskyJetVel u₀ θ₀ θ₁ θ ≤ u₀ := by
  rw [galewskyJetVel, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ.1, hθ.2⟩ h]
  have hγ : 0 < galewskyNormConst θ₀ θ₁ := Real.exp_pos _; refine ⟨by positivity, ?_⟩
  have ha : 0 < θ - θ₀ := sub_pos.mpr hθ.1; have hb : 0 < θ₁ - θ := sub_pos.mpr hθ.2
  have h1 : 4 / (θ₁ - θ₀) ^ 2 ≤ 1 / ((θ - θ₀) * (θ₁ - θ)) := by
    rw [div_le_div_iff₀ (pow_pos (by linarith) 2) (mul_pos ha hb)]
    nlinarith [sq_nonneg ((θ - θ₀) - (θ₁ - θ))]
  have hexp_le : (θ - θ₀)⁻¹ * (θ - θ₁)⁻¹ ≤ -4 / (θ₁ - θ₀) ^ 2 := by
    rw [show (θ - θ₀)⁻¹ * (θ - θ₁)⁻¹ = -(1 / ((θ - θ₀) * (θ₁ - θ))) by
      field_simp [ha.ne', hb.ne', (sub_neg.mpr hθ.2).ne]; ring, neg_div]; linarith
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
    (div_pos hu₀ hγ).le).trans_eq (div_mul_cancel₀ u₀ hγ.ne')
/-- At the jet midpoint $(\theta_0 + \theta_1) / 2$ ($\theta_0 < \theta_1$), `galewskyJetVel`
attains its exact peak velocity $u_0$. -/
@[simp] theorem galewskyJetVel_midpoint (u₀ : ℝ) {θ₀ θ₁ : ℝ} (hlt : θ₀ < θ₁) :
    galewskyJetVel u₀ θ₀ θ₁ ((θ₀ + θ₁) / 2) = u₀ := by
  have hcond : θ₀ < (θ₀ + θ₁) / 2 ∧ (θ₀ + θ₁) / 2 < θ₁ := ⟨by linarith, by linarith⟩
  rw [galewskyJetVel, ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
    show (((θ₀ + θ₁) / 2 - θ₀)⁻¹) * (((θ₀ + θ₁) / 2 - θ₁)⁻¹) = -4 / (θ₁ - θ₀) ^ 2 by
      rw [show (θ₀ + θ₁) / 2 - θ₀ = (θ₁ - θ₀) / 2 by ring,
        show (θ₀ + θ₁) / 2 - θ₁ = -((θ₁ - θ₀) / 2) by ring]
      field_simp [sub_ne_zero.mpr hlt.ne']; ring]; exact div_mul_cancel₀ u₀ (Real.exp_pos _).ne'
private lemma galewsky_exp_quad_le {θ₀ θ₁ θ : ℝ} (hθ : θ ∈ Ioo θ₀ θ₁) :
    Real.exp ((θ - θ₀)⁻¹ * (θ - θ₁)⁻¹) ≤ (θ - θ₀) * (θ₁ - θ) := by
  have ha : 0 < θ - θ₀ := sub_pos.mpr hθ.1; have hb : 0 < θ₁ - θ := sub_pos.mpr hθ.2
  rw [show (θ - θ₀)⁻¹ * (θ - θ₁)⁻¹ = -(((θ - θ₀) * (θ₁ - θ))⁻¹) by
    field_simp [ha.ne', hb.ne', (sub_neg.mpr hθ.2).ne]; ring, Real.exp_neg]
  simpa using inv_le_inv₀ (Real.exp_pos _) (inv_pos.mpr (mul_pos ha hb)) |>.mpr
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
private lemma abs_galewskyJetVel_le_quad (u₀ θ₀ θ₁ θ : ℝ) (hθ : θ ∈ Ioo θ₀ θ₁) :
    |galewskyJetVel u₀ θ₀ θ₁ θ| ≤ (|u₀| / galewskyNormConst θ₀ θ₁) * ((θ - θ₀) * (θ₁ - θ)) := by
  have hγ : 0 < galewskyNormConst θ₀ θ₁ := Real.exp_pos _
  rw [galewskyJetVel, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ.1, hθ.2⟩ h, abs_mul, abs_div,
    abs_of_pos hγ, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (galewsky_exp_quad_le hθ) (div_nonneg (abs_nonneg _) hγ.le)
/-- `galewskyJetVel u₀ θ₀ θ₁` is globally continuous on $\mathbb{R}$ for all parameters. -/
theorem continuous_galewskyJetVel (u₀ θ₀ θ₁ : ℝ) : Continuous (galewskyJetVel u₀ θ₀ θ₁) := by
  by_cases hlt : θ₀ < θ₁
  · rw [continuous_iff_continuousAt]; intro x; by_cases hx_in : x ∈ Ioo θ₀ θ₁
    · exact (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
        (((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hx_in.1.ne')).mul
          ((continuousAt_id.sub continuousAt_const).inv₀
            (sub_ne_zero.mpr hx_in.2.ne))))).congr (Filter.EventuallyEq.symm (by
        filter_upwards [isOpen_Ioo.mem_nhds hx_in] with _ hy
        exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hy.1, hy.2⟩ h))
    · by_cases hx_end : x = θ₀ ∨ x = θ₁
      · rw [ContinuousAt, galewskyJetVel_eq_zero_of_not_mem_Ioo hx_in]
        have hc : Continuous (fun y : ℝ ↦ (|u₀| / galewskyNormConst θ₀ θ₁) * |(y-θ₀)*(θ₁-y)|) :=
          continuous_const.mul (((continuous_id.sub continuous_const).mul
            (continuous_const.sub continuous_id)).abs)
        refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun y ↦ show ‖galewskyJetVel u₀ θ₀ θ₁ y‖ ≤
              (|u₀| / galewskyNormConst θ₀ θ₁) * |(y - θ₀) * (θ₁ - y)| by
            rw [Real.norm_eq_abs]; by_cases hy : y ∈ Ioo θ₀ θ₁
            · rw [abs_of_pos (mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))]
              exact abs_galewskyJetVel_le_quad u₀ θ₀ θ₁ y hy
            · rw [galewskyJetVel_eq_zero_of_not_mem_Ioo hy, abs_zero]
              exact mul_nonneg (div_nonneg (abs_nonneg _) (Real.exp_pos _).le) (abs_nonneg _))
          (by rcases hx_end with rfl | rfl <;> simpa using hc.tendsto x)
      · have hx_c : x ∈ (Icc θ₀ θ₁)ᶜ := fun h ↦ hx_in ⟨lt_of_le_of_ne h.1
          (Ne.symm fun e ↦ hx_end (.inl e)), lt_of_le_of_ne h.2 fun e ↦ hx_end (.inr e)⟩
        exact continuousAt_const.congr (Filter.EventuallyEq.symm <| by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx_c] with _ hy
          exact galewskyJetVel_eq_zero_of_not_mem_Ioo fun h ↦ hy ⟨h.1.le, h.2.le⟩)
  · rw [show galewskyJetVel u₀ θ₀ θ₁ = fun _ ↦ 0 from funext fun _ ↦
      galewskyJetVel_eq_zero_of_not_mem_Ioo fun hy ↦ hlt (hy.1.trans hy.2)]
    exact continuous_const
private abbrev gIntegrand (a u₀ Ωrot θ₀ θ₁ θ' : ℝ) : ℝ := galewskyJetVel u₀ θ₀ θ₁ θ' *
  (2 * Ωrot * Real.sin θ' + Real.tan θ' / a * galewskyJetVel u₀ θ₀ θ₁ θ')
private lemma contOn_gIntegrand (a u₀ Ωrot θ₀ θ₁ : ℝ) :
    ContinuousOn (gIntegrand a u₀ Ωrot θ₀ θ₁) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
  (continuous_galewskyJetVel u₀ θ₀ θ₁).continuousOn.mul ((continuousOn_const.mul
    Real.continuous_sin.continuousOn).add (((ContinuousOn.div_const (fun _ hy ↦
      (Real.continuousAt_tan.mpr (Real.cos_pos_of_mem_Ioo hy).ne').continuousWithinAt) a)).mul
        (continuous_galewskyJetVel u₀ θ₀ θ₁).continuousOn))
private lemma contWithin_gIntegrand_neg (a u₀ Ωrot θ₀ θ₁ θ : ℝ)
    (hθ₀ : -(Real.pi / 2) ≤ θ₀) (hlt : θ₀ < θ₁) (hθ₁ : θ₁ ≤ Real.pi / 2) :
    ContinuousWithinAt (gIntegrand a u₀ Ωrot θ₀ θ₁) (Icc (-(Real.pi / 2)) θ)
      (-(Real.pi / 2)) := by
  let F := gIntegrand a u₀ Ωrot θ₀ θ₁
  have hF0 : F (-(Real.pi / 2)) = 0 := by
    simp [F, gIntegrand, galewskyJetVel_eq_zero_of_not_mem_Ioo fun h ↦ not_lt.mpr hθ₀ h.1]
  change Filter.Tendsto F (𝓝[Icc (-(Real.pi / 2)) θ] (-(Real.pi / 2))) (𝓝 (F (-(Real.pi / 2))))
  rw [hF0]; refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  let C₁ : ℝ := |u₀| / galewskyNormConst θ₀ θ₁
  let K : ℝ := C₁ * 4 * (|2 * Ωrot| + (6 / 5 : ℝ) * (C₁ * 4) * |a|⁻¹)
  have hC₁ : 0 ≤ C₁ := div_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hev_le : ∀ᶠ z in 𝓝[Icc (-(Real.pi / 2)) θ] (-(Real.pi / 2)),
      ‖F z‖ ≤ K * |z + Real.pi / 2| := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (-(Real.pi / 2))
      (lt_min zero_lt_one (by linarith : 0 < θ₁ - (-(Real.pi / 2)))))] with z hz_ball
    rw [Real.norm_eq_abs]; by_cases hz : z ∈ Ioo θ₀ θ₁
    · set δ : ℝ := z + Real.pi / 2; have hδ_pos : 0 < δ := by dsimp [δ]; linarith [hz.1, hθ₀]
      have hd : |z - -(Real.pi / 2)| < min 1 (θ₁ - -(Real.pi / 2)) := hz_ball
      rw [show z - -(Real.pi / 2) = δ by ring, abs_of_pos hδ_pos] at hd
      have hδ_le1 : δ ≤ 1 := hd.le.trans (min_le_left _ _)
      have hprod : (z - θ₀) * (θ₁ - z) ≤ 4 * δ := by
        have := Real.pi_lt_four; exact (mul_le_mul (by dsimp [δ]; linarith : z - θ₀ ≤ δ)
          (by linarith [hz.1] : θ₁ - z ≤ 4) (sub_nonneg.mpr hz.2.le) hδ_pos.le).trans_eq
          (mul_comm δ 4)
      have hjet : |galewskyJetVel u₀ θ₀ θ₁ z| ≤ C₁ * 4 * δ := ((abs_galewskyJetVel_le_quad
        u₀ θ₀ θ₁ z hz).trans (mul_le_mul_of_nonneg_left hprod hC₁)).trans_eq (by ring)
      have hcos_eq : Real.cos z = Real.sin δ := by
        rw [show z = -(Real.pi / 2 - δ) by dsimp [δ]; ring, Real.cos_neg, Real.cos_pi_div_two_sub]
      have hsin_gt : (5 / 6 : ℝ) * δ ≤ Real.sin δ := by
        have := Real.sin_gt_sub_cube hδ_pos; nlinarith [sq_nonneg δ]
      have htan_bd : |Real.tan z| ≤ (6 / 5 : ℝ) / δ := by
        rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos (by rw [hcos_eq]; linarith :
          0 < Real.cos z), hcos_eq]; exact ((div_le_div_of_nonneg_right (Real.abs_sin_le_one z)
            (by linarith)).trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
              hsin_gt)).trans_eq (by field_simp)
      have hinner : |2 * Ωrot * Real.sin z + Real.tan z / a * galewskyJetVel u₀ θ₀ θ₁ z| ≤
          |2 * Ωrot| + (6 / 5 : ℝ) * (C₁ * 4) * |a|⁻¹ := by
        calc _ ≤ |2 * Ωrot * Real.sin z| + |Real.tan z / a * galewskyJetVel u₀ θ₀ θ₁ z| :=
              abs_add_le _ _
          _ = |2 * Ωrot| * |Real.sin z| + |Real.tan z| * |a|⁻¹ * |galewskyJetVel u₀ θ₀ θ₁ z| := by
              simp [abs_mul, div_eq_mul_inv]
          _ ≤ |2 * Ωrot| * 1 + ((6 / 5 : ℝ) / δ) * |a|⁻¹ * (C₁ * 4 * δ) := by
              gcongr; exact Real.abs_sin_le_one z
          _ = |2 * Ωrot| + (6 / 5 : ℝ) * (C₁ * 4) * |a|⁻¹ := by field_simp [hδ_pos.ne']
      rw [abs_of_pos hδ_pos]; dsimp only [F, gIntegrand]; rw [abs_mul]
      exact (mul_le_mul hjet hinner (abs_nonneg _) (by positivity)).trans_eq (by dsimp [K]; ring)
    · simp only [F, gIntegrand, galewskyJetVel_eq_zero_of_not_mem_Ioo hz, zero_mul, abs_zero]
      dsimp [K]; positivity
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hev_le
    (((continuous_const.mul (continuous_id'.add continuous_const).abs).tendsto'
      (-(Real.pi / 2)) 0 (by simp)).mono_left nhdsWithin_le_nhds)
/-- Meridional geostrophic-gradient balance of `galewskyUnperturbedDepth` on $(-\pi/2, \pi/2)$. -/
theorem hasDerivAt_galewskyUnperturbedDepth (a g H u₀ Ωrot : ℝ) {θ₀ θ₁ θ : ℝ}
    (hθ₀ : -(Real.pi / 2) ≤ θ₀) (hlt : θ₀ < θ₁) (hθ₁ : θ₁ ≤ Real.pi / 2)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (galewskyUnperturbedDepth a g H u₀ Ωrot θ₀ θ₁)
      (-(a / g) * (galewskyJetVel u₀ θ₀ θ₁ θ *
        (2 * Ωrot * Real.sin θ + Real.tan θ / a * galewskyJetVel u₀ θ₀ θ₁ θ))) θ := by
  have hF_Ioo := contOn_gIntegrand a u₀ Ωrot θ₀ θ₁
  have hF_Icc : ContinuousOn (gIntegrand a u₀ Ωrot θ₀ θ₁) (Icc (-(Real.pi / 2)) θ) :=
    fun _ hy ↦ (eq_or_lt_of_le hy.1).elim (fun h ↦ h ▸
      contWithin_gIntegrand_neg a u₀ Ωrot θ₀ θ₁ θ hθ₀ hlt hθ₁)
      fun h ↦ (hF_Ioo.continuousAt (isOpen_Ioo.mem_nhds
        ⟨h, lt_of_le_of_lt hy.2 hθ.2⟩)).continuousWithinAt
  have hd_int := intervalIntegral.integral_hasDerivAt_right
    (hF_Icc.intervalIntegrable_of_Icc hθ.1.le) ((ContinuousAt.stronglyMeasurableAtFilter
      isOpen_Ioo fun _ hz ↦ hF_Ioo.continuousAt (isOpen_Ioo.mem_nhds hz)) θ hθ)
    (hF_Ioo.continuousAt (isOpen_Ioo.mem_nhds hθ))
  exact ((hasDerivAt_const θ H).sub (hd_int.const_mul (a / g))).congr_deriv
    (by dsimp [gIntegrand]; ring)
/-- Strict positivity of modified Galewsky buoyancy and depth for all $\lambda \in \mathbb{R}$,
$\theta \in [-\pi/2, \pi/2]$ at physical Earth parameters. -/
theorem galewsky_earth_buoyancy_and_depth_pos (lam θ : ℝ)
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < galewskyBuoyancy earthGravity galewskyLonScale galewskyLatScale galewskyLat2 lam θ ∧
      0 < galewskyDepth earthRadius earthGravity galewskyBaseDepth galewskyMaxVel
        earthRotationRate galewskyLat0 galewskyLat1 galewskyLonScale galewskyLatScale
        galewskyLat2 lam θ := by
  have hp_nn : 0 ≤ galewskyPerturbation galewskyLonScale galewskyLatScale galewskyLat2 lam θ := by
    dsimp [galewskyPerturbation]; have := Real.cos_nonneg_of_mem_Icc hθ; positivity
  refine ⟨by dsimp [galewskyBuoyancy]; have : 0 < earthGravity := by norm_num [earthGravity]
             linarith, ?_⟩
  dsimp only [galewskyDepth]
  suffices hbal : 0 < galewskyUnperturbedDepth earthRadius earthGravity galewskyBaseDepth
      galewskyMaxVel earthRotationRate galewskyLat0 galewskyLat1 θ by linarith
  set a := earthRadius; set g := earthGravity; set H := galewskyBaseDepth
  set u₀ := galewskyMaxVel; set Ωrot := earthRotationRate; set θ₀ := galewskyLat0
  set θ₁ := galewskyLat1; have ha : 0 < a := by norm_num [a, earthRadius]
  have hu₀ : 0 < u₀ := by norm_num [u₀, galewskyMaxVel]
  have hΩ : 0 < Ωrot := by norm_num [Ωrot, earthRotationRate]
  have hpi_gt := Real.pi_gt_d2; have hpi_lt := Real.pi_lt_d2
  have hθ₀_gt : -(Real.pi / 2) < θ₀ := by dsimp [θ₀, galewskyLat0]; linarith
  have hθ₁_lt : θ₁ < Real.pi / 2 := by dsimp [θ₁, galewskyLat1]; linarith
  have hlt : θ₀ < θ₁ := by dsimp [θ₀, θ₁, galewskyLat0, galewskyLat1]; linarith
  let F := gIntegrand a u₀ Ωrot θ₀ θ₁
  have hF_supp : ∀ θ' ∉ Ioo θ₀ θ₁, F θ' = 0 := fun θ' h ↦ by
    simp [F, gIntegrand, galewskyJetVel_eq_zero_of_not_mem_Ioo h]
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun y ↦ by
    by_cases hy : y ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
    · exact (contOn_gIntegrand a u₀ Ωrot θ₀ θ₁).continuousAt (isOpen_Ioo.mem_nhds hy)
    · have hy_c : y ∈ (Icc θ₀ θ₁)ᶜ := fun h ↦
        hy ⟨lt_of_lt_of_le hθ₀_gt h.1, lt_of_le_of_lt h.2 hθ₁_lt⟩
      exact continuousAt_const.congr (Filter.EventuallyEq.symm <| by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy_c] with z hz
        exact hF_supp z fun h ↦ hz ⟨h.1.le, h.2.le⟩)
  have hsin_lb : (1 / 3 : ℝ) < Real.sin θ₀ := by
    have := Real.sin_gt_sub_cube (by dsimp [θ₀, galewskyLat0]; positivity : 0 < θ₀)
    dsimp [θ₀, galewskyLat0] at *; nlinarith [sq_nonneg (Real.pi / 7)]
  let M₀ : ℝ := u₀ * (2 * Ωrot * 1 + 3 / a * u₀)
  have hF_bounds : ∀ θ' : ℝ, 0 ≤ F θ' ∧ F θ' ≤ M₀ := fun θ' ↦ by
    by_cases h' : θ' ∈ Ioo θ₀ θ₁
    · obtain ⟨hu_pos, hu_le⟩ := galewskyJetVel_pos_and_le hu₀ h'
      have hθ'_pos : 0 < θ' := lt_trans (by dsimp [θ₀, galewskyLat0]; positivity) h'.1
      have hθ'_lt : θ' < Real.pi / 2 := lt_trans h'.2 hθ₁_lt
      have := Real.sin_pos_of_pos_of_lt_pi hθ'_pos (by linarith)
      have := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ'_pos.le hθ'_lt.le
      have hcos_ge : (1 / 3 : ℝ) ≤ Real.cos θ' := by
        have := Real.cos_le_cos_of_nonneg_of_le_pi hθ'_pos.le (by linarith) h'.2.le
        have : Real.cos θ₁ = Real.sin θ₀ := Real.cos_pi_div_two_sub _; linarith
      have htan_le : Real.tan θ' ≤ 3 := by
        rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]; linarith [Real.sin_le_one θ']
      refine ⟨by dsimp [F, gIntegrand]; positivity, mul_le_mul hu_le (add_le_add
        (mul_le_mul_of_nonneg_left (Real.sin_le_one θ') (by positivity)) (mul_le_mul
          (div_le_div_of_nonneg_right htan_le ha.le) hu_le hu_pos.le (by positivity)))
        (by positivity) hu₀.le⟩
    · rw [hF_supp θ' h']; exact ⟨le_rfl, by dsimp only [M₀]; positivity⟩
  have hint_le : (∫ θ' in -(Real.pi / 2)..θ, F θ') ≤ (θ₁ - θ₀) * M₀ := by
    have hiF := hF_cont.intervalIntegrable (μ := volume)
    have hadj := fun s t u ↦ intervalIntegral.integral_add_adjacent_intervals (hiF s t) (hiF t u)
    have := hadj (-(Real.pi / 2)) θ (Real.pi / 2); have := hadj (-(Real.pi / 2)) θ₀ (Real.pi / 2)
    have := hadj θ₀ θ₁ (Real.pi / 2)
    have := intervalIntegral.integral_nonneg (μ := volume) hθ.2 fun y _ ↦ (hF_bounds y).1
    have hzero {s t : ℝ} (hsub : ∀ y ∈ uIcc s t, y ∉ Ioo θ₀ θ₁) : (∫ θ' in s..t, F θ') = 0 :=
      (intervalIntegral.integral_congr fun y hy ↦ hF_supp y (hsub y hy)).trans (by simp)
    have hz1 := hzero fun y hy ↦ by
      rw [uIcc_of_le hθ₀_gt.le] at hy; exact fun h ↦ not_lt.mpr hy.2 h.1
    have hz3 := hzero fun y hy ↦ by
      rw [uIcc_of_le hθ₁_lt.le] at hy; exact fun h ↦ not_lt.mpr hy.1 h.2
    have hmid : (∫ θ' in θ₀..θ₁, F θ') ≤ (θ₁ - θ₀) * M₀ := (intervalIntegral.integral_mono_on
      (μ := volume) hlt.le (hiF _ _) intervalIntegrable_const fun y _ ↦
        (hF_bounds y).2).trans_eq (by simp)
    linarith
  have hM0_pos : 0 < M₀ := by dsimp [M₀]; positivity
  have hwidth : θ₁ - θ₀ ≤ 3.15 / 2 - 2 * (3 / 7) := by
    dsimp [θ₀, θ₁, galewskyLat0, galewskyLat1]; linarith
  have hdrop : (a / g) * ∫ θ' in -(Real.pi / 2)..θ, F θ' < H :=
    (mul_le_mul_of_nonneg_left (hint_le.trans (mul_le_mul_of_nonneg_right hwidth hM0_pos.le))
      (div_nonneg ha.le (by norm_num [g, earthGravity] : (0 : ℝ) < g).le)).trans_lt (by
        dsimp only [M₀, a, g, H, u₀, Ωrot]; norm_num [earthRadius, earthGravity,
          galewskyBaseDepth, galewskyMaxVel, earthRotationRate])
  dsimp only [galewskyUnperturbedDepth]; exact sub_pos.mpr hdrop
/-- **Erratum comparison for `rawPrintedGalewskyPerturbation`**: whereas `galewskyPerturbation`
is bounded in magnitude by $120$, `rawPrintedGalewskyPerturbation` exceeds `galewskyBaseDepth` at
$(\lambda, \theta) = (0, 0)$. -/
theorem erratum_rawPrintedGalewskyPerturbation_exceeds_depth :
    (∀ lam θ : ℝ, |galewskyPerturbation galewskyLonScale galewskyLatScale galewskyLat2 lam θ| ≤
      120) ∧ galewskyBaseDepth <
        rawPrintedGalewskyPerturbation galewskyLonScale galewskyLatScale galewskyLat2 0 0 := by
  refine ⟨fun lam θ ↦ ?_, ?_⟩
  · dsimp [galewskyPerturbation]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg (galewskyLonScale * lam)))
    have h2 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg
      (galewskyLatScale * (θ - galewskyLat2))))
    have h3 := Real.abs_cos_le_one θ
    have h12 : 120 * |Real.cos θ| ≤ 120 := mul_le_of_le_one_right (by norm_num) h3
    have h123 : 120 * |Real.cos θ| * Real.exp (-(galewskyLonScale * lam) ^ 2) ≤ 120 :=
      (mul_le_of_le_one_right (by positivity) h1).trans h12
    exact (mul_le_of_le_one_right (by positivity) h2).trans h123
  · dsimp [rawPrintedGalewskyPerturbation, galewskyBaseDepth, galewskyLonScale, galewskyLatScale,
      galewskyLat2]
    rw [mul_zero, sq, zero_mul, neg_zero, Real.exp_zero, Real.cos_zero, mul_one, mul_one]
    have hpi := Real.pi_gt_three; linarith [(by linarith :
      (101 : ℝ) ≤ -15 ^ 2 * (0 - Real.pi / 4) + 1).trans (Real.add_one_le_exp _)]

end Papers.arxiv_2310_16237
end
