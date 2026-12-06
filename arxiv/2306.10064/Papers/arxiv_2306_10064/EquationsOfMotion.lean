module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripides Georgiades, Michael J. S. Lowe,
   Richard V. Craster, "Computing leaky Lamb waves for waveguides between elastic half-spaces
   using spectral collocation", arXiv:2306.10064 (v2), https://arxiv.org/abs/2306.10064v2, DOI:
   https://doi.org/10.1121/10.0024467. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarElasticScattering.HelmholtzDecomposition
public import PaperLib.Analysis.PlanarElasticScattering.LameOperator.Differential
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2306_10064.ElasticMedia

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Governing Equations of Motion for Sandwiched Elastic Waveguides

Plane time-harmonic ansatz, planar core and Helmholtz–Clebsch half-space displacement fields,
transverse governing differential operators, and exact planar Kupradze–Navier to one-dimensional
ODE reductions from Section 2 (,
, , –
) of `arXiv:2306.10064v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_10064.planeHarmonicScalar`,
  `Papers.arxiv_2306_10064.spatialHarmonicScalar`,
  `Papers.arxiv_2306_10064.spatialHarmonicDisp`,
  `Papers.arxiv_2306_10064.halfSpaceCurlPlusDisp`,
  `Papers.arxiv_2306_10064.halfSpaceHarmonicDisp`: harmonic scalar and planar displacement
  fields and curl-sign involution.
- `Papers.arxiv_2306_10064.waveguideMotionXExpr`,
  `Papers.arxiv_2306_10064.waveguideMotionYExpr`,
  `Papers.arxiv_2306_10064.halfSpaceLongitudinalExpr`,
  `Papers.arxiv_2306_10064.halfSpaceShearExpr`: algebraic transverse governing symbols.
- `Papers.arxiv_2306_10064.IsWaveguideMotion`,
  `Papers.arxiv_2306_10064.IsHalfSpaceLongitudinalODE`,
  `Papers.arxiv_2306_10064.IsHalfSpaceShearODE`,
  `Papers.arxiv_2306_10064.kupradzeNavierOp_spatialHarmonicDisp_eq_zero_iff`,
  `Papers.arxiv_2306_10064.kupradzeNavierOp_halfSpaceCurlPlusDisp_eq_zero`,
  `Papers.arxiv_2306_10064.kupradzeNavierOp_halfSpaceHarmonicDisp_eq_zero`: reduced 1D governing
  ODEs and planar Kupradze–Navier PDE equivalences.

## Source correspondence

Corresponds to `ManuscriptArxiv.tex` (`arXiv:2306.10064v2`),
Section 2 (, lines 149–189).

## Formalization notes

None in this module (see `InterfaceConditions` for the potential curl-sign convention between
 and the interface continuity equations).
-/

public section

namespace Papers.arxiv_2306_10064

open Filter
open scoped ContDiff Topology

/-! ### Plane Time-Harmonic Ansatz and Planar Displacement Fields -/

/-- Plane time-harmonic scalar wave `f(y) exp(i (k_x x - ω t))`. -/
noncomputable def planeHarmonicScalar (kx : ℂ) (omega : ℝ) (f : ℝ → ℂ) (x y t : ℝ) : ℂ :=
  f y * Complex.exp (Complex.I * (kx * (x : ℂ) - (omega : ℂ) * (t : ℂ)))
/-- Unapplied definitional unfolding of `planeHarmonicScalar`. -/
lemma planeHarmonicScalar_def (kx : ℂ) (omega : ℝ) (f : ℝ → ℂ) : planeHarmonicScalar kx omega f =
    fun (x y t : ℝ) ↦ f y * Complex.exp (Complex.I * (kx * (x : ℂ) - (omega : ℂ) * (t : ℂ))) := by
  rfl
/-- Pointwise evaluation of `planeHarmonicScalar`. -/
@[simp, grind =] lemma planeHarmonicScalar_apply (kx : ℂ) (omega : ℝ) (f : ℝ → ℂ) (x y t : ℝ) :
    planeHarmonicScalar kx omega f x y t =
      f y * Complex.exp (Complex.I * (kx * (x : ℂ) - (omega : ℂ) * (t : ℂ))) := by rfl

/-- Reduced spatial plane-harmonic scalar field `f(p_1) exp(i k_x p_0)` on `ℝ^2`. -/
noncomputable def spatialHarmonicScalar (kx : ℂ) (f : ℝ → ℂ) (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  f (p 1) * Complex.exp (Complex.I * kx * (p 0 : ℂ))
/-- Unapplied definitional unfolding of `spatialHarmonicScalar`. -/
lemma spatialHarmonicScalar_def (kx : ℂ) (f : ℝ → ℂ) : spatialHarmonicScalar kx f =
    fun p ↦ f (p 1) * Complex.exp (Complex.I * kx * (p 0 : ℂ)) := by rfl
/-- Pointwise evaluation of `spatialHarmonicScalar`. -/
@[simp, grind =] lemma spatialHarmonicScalar_apply (kx : ℂ) (f : ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    spatialHarmonicScalar kx f p = f (p 1) * Complex.exp (Complex.I * kx * (p 0 : ℂ)) := by rfl

/-- Factorization of `planeHarmonicScalar` into `spatialHarmonicScalar` and `exp(-i ω t)`. -/
theorem planeHarmonicScalar_eq_spatialHarmonicScalar_mul_exp (kx : ℂ) (omega : ℝ) (f : ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : planeHarmonicScalar kx omega f (p 0) (p 1) t =
    spatialHarmonicScalar kx f p * Complex.exp (-Complex.I * (omega : ℂ) * (t : ℂ)) := by
  rw [planeHarmonicScalar_apply, spatialHarmonicScalar_apply, mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- Second time derivative `∂_t^2 (planeHarmonicScalar kx omega f x y)(t) = -ω^2 (...)`. -/
theorem iteratedDeriv_two_time_planeHarmonicScalar (kx : ℂ) (omega : ℝ) (f : ℝ → ℂ) (x y t : ℝ) :
    iteratedDeriv 2 (planeHarmonicScalar kx omega f x y) t =
      -((omega : ℂ) ^ 2) * planeHarmonicScalar kx omega f x y t := by
  have hd1 : ∀ s : ℝ, HasDerivAt (planeHarmonicScalar kx omega f x y)
      ((-Complex.I * (omega : ℂ)) * planeHarmonicScalar kx omega f x y s) s := fun s ↦ by
    have h0 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 s := by simpa using (hasDerivAt_id s).ofReal_comp
    have hlin : HasDerivAt (fun τ : ℝ ↦ Complex.I * (kx * (x : ℂ) - (omega : ℂ) * (τ : ℂ)))
        (-Complex.I * (omega : ℂ)) s := by
      convert (((h0.const_mul (omega : ℂ)).const_sub (kx * (x : ℂ))).const_mul Complex.I) using 1
      ring
    have hc := hlin.cexp.const_mul (f y)
    rw [show (fun τ : ℝ ↦
        f y * Complex.exp (Complex.I * (kx * (x : ℂ) - (omega : ℂ) * (τ : ℂ)))) =
      planeHarmonicScalar kx omega f x y from rfl] at hc
    convert hc using 1; rw [planeHarmonicScalar_apply]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, deriv_eq hd1,
    ((hd1 t).const_mul (-Complex.I * (omega : ℂ))).deriv]; ring_nf; rw [Complex.I_sq]; ring

/-- Negation equivariance of `spatialHarmonicScalar` in the profile function. -/
@[simp, grind =] lemma spatialHarmonicScalar_neg (kx : ℂ) (f : ℝ → ℂ) :
    spatialHarmonicScalar kx (-f) = -spatialHarmonicScalar kx f := by
  ext p; simp [spatialHarmonicScalar_apply]
/-- Zero profile produces the identically zero `spatialHarmonicScalar` field. -/
@[simp, grind =] lemma spatialHarmonicScalar_zero (kx : ℂ) : spatialHarmonicScalar kx 0 = 0 := by
  ext p; simp [spatialHarmonicScalar_apply]

private abbrev proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0
private abbrev proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1
private lemma proj1_ev {P : ℝ → Prop} {p : EuclideanSpace ℝ (Fin 2)} (h : ∀ᶠ y in 𝓝 (p 1), P y) :
    ∀ᶠ q : EuclideanSpace ℝ (Fin 2) in 𝓝 p, P (q 1) :=
  (proj1.continuous.continuousAt (x := p)).eventually h
private noncomputable def axialPhase (kx : ℂ) (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * kx * (p 0 : ℂ))
private lemma contDiff_axialPhase {n : ℕ∞ω} (kx : ℂ) : ContDiff ℝ n (axialPhase kx) :=
  Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp proj0.contDiff))
private lemma hasFDerivAt_axialPhase (kx : ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (axialPhase kx)
      (axialPhase kx p • ((Complex.I * kx) • (Complex.ofRealCLM.comp proj0))) p :=
  ((Complex.ofRealCLM.hasFDerivAt.comp p proj0.hasFDerivAt).const_mul (Complex.I * kx)).cexp
private lemma planarPartial_spatialHarmonicScalar_aux (j : Fin 2) (kx : ℂ) {f : ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f (p 1)) :
    Elasticity.planarPartial j (spatialHarmonicScalar kx f) p =
      if j = 0 then Complex.I * kx * spatialHarmonicScalar kx f p
      else spatialHarmonicScalar kx (deriv f) p := by
  have hfd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ f (q 1))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f (p 1))).comp proj1) p :=
    hf.hasDerivAt.hasFDerivAt.comp p proj1.hasFDerivAt
  have hmul := Elasticity.planarPartial_mul j hfd.differentiableAt
    (hasFDerivAt_axialPhase kx p).differentiableAt
  rw [show (fun y ↦ f (y 1) * axialPhase kx y) = spatialHarmonicScalar kx f from rfl] at hmul
  rw [hmul, (hasFDerivAt_axialPhase kx p).planarPartial j, hfd.planarPartial j]
  fin_cases j
  · simp [spatialHarmonicScalar_apply, axialPhase, smul_eq_mul]; ring
  · simp [spatialHarmonicScalar_apply, axialPhase]

/-- `C^n` regularity of `spatialHarmonicScalar kx f` at `p` from `C^n` regularity at `p 1`. -/
theorem contDiffAt_spatialHarmonicScalar {n : ℕ∞ω} (kx : ℂ) {f : ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ n f (p 1)) :
    ContDiffAt ℝ n (spatialHarmonicScalar kx f) p :=
  (hf.comp p proj1.contDiff.contDiffAt).mul (contDiff_axialPhase kx).contDiffAt
/-- Fréchet differentiability of `spatialHarmonicScalar kx f` at `p`. -/
theorem differentiableAt_spatialHarmonicScalar (kx : ℂ) {f : ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f (p 1)) :
    DifferentiableAt ℝ (spatialHarmonicScalar kx f) p :=
  (hf.comp p proj1.differentiableAt).mul (hasFDerivAt_axialPhase kx p).differentiableAt
/-- Axial partial derivative `∂_0 (spatialHarmonicScalar kx f)(p) = i k_x (...)`. -/
theorem planarPartial_zero_spatialHarmonicScalar (kx : ℂ) {f : ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f (p 1)) :
    Elasticity.planarPartial 0 (spatialHarmonicScalar kx f) p =
      Complex.I * kx * spatialHarmonicScalar kx f p := by
  simpa using planarPartial_spatialHarmonicScalar_aux 0 kx hf
/-- Transverse partial derivative `∂_1 (spatialHarmonicScalar kx f)(p)` on `ℝ^2`. -/
theorem planarPartial_one_spatialHarmonicScalar (kx : ℂ) {f : ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f (p 1)) :
    Elasticity.planarPartial 1 (spatialHarmonicScalar kx f) p =
      spatialHarmonicScalar kx (deriv f) p := by
  simpa using planarPartial_spatialHarmonicScalar_aux 1 kx hf

private lemma c2_diffAt {f : ℝ → ℂ} {y : ℝ} (hf : ContDiffAt ℝ 2 f y) : DifferentiableAt ℝ f y :=
  (hf.of_le (by norm_num)).differentiableAt one_ne_zero
private lemma c2_ev_diffAt {f : ℝ → ℂ} {y₀ : ℝ} (hf : ContDiffAt ℝ 2 f y₀) :
    ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ f y := (hf.eventually (by simp)).mono fun _ hy ↦ c2_diffAt hy
private lemma c2_deriv_diffAt {f : ℝ → ℂ} {y₀ : ℝ} (hf : ContDiffAt ℝ 2 f y₀) :
    DifferentiableAt ℝ (deriv f) y₀ := by
  rw [show deriv f = fun y ↦ fderiv ℝ f y 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
  exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).differentiableAt.comp y₀
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
private lemma cinfty_diffAt {f : ℝ → ℂ} {y : ℝ} (hf : ContDiff ℝ ∞ f) : DifferentiableAt ℝ f y :=
  (hf.contDiffAt.of_le (by norm_num)).differentiableAt one_ne_zero
private lemma iteratedDeriv_two_eq_deriv_deriv (f : ℝ → ℂ) (y : ℝ) :
    iteratedDeriv 2 f y = deriv (deriv f) y := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
private lemma iteratedDeriv_two_neg (f : ℝ → ℂ) (y : ℝ) :
    iteratedDeriv 2 (-f) y = -iteratedDeriv 2 f y := by
  rw [iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_two_eq_deriv_deriv,
    show deriv (-f) = -deriv f from funext fun _ ↦ deriv.neg, deriv.neg]

/-- Planar scalar Laplacian of `spatialHarmonicScalar kx f` for a `C^2` transverse profile `f`. -/
theorem planarScalarLaplacian_spatialHarmonicScalar (kx : ℂ) {f : ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f (p 1)) :
    Elasticity.planarScalarLaplacian (spatialHarmonicScalar kx f) p =
      (iteratedDeriv 2 f (p 1) - kx ^ 2 * f (p 1)) *
        Complex.exp (Complex.I * kx * (p 0 : ℂ)) := by
  have hev := proj1_ev (p := p) (c2_ev_diffAt hf)
  rw [Elasticity.planarScalarLaplacian_def,
    Elasticity.planarPartial_congr_nhds 0
      (hev.mono fun _ hq ↦ planarPartial_zero_spatialHarmonicScalar kx hq),
    Elasticity.planarPartial_const_mul,
    planarPartial_zero_spatialHarmonicScalar kx (c2_diffAt hf),
    Elasticity.planarPartial_congr_nhds 1
      (hev.mono fun _ hq ↦ planarPartial_one_spatialHarmonicScalar kx hq),
    planarPartial_one_spatialHarmonicScalar kx (c2_deriv_diffAt hf),
    spatialHarmonicScalar_apply, spatialHarmonicScalar_apply, iteratedDeriv_two_eq_deriv_deriv]
  ring_nf; rw [Complex.I_sq]; ring

/-- Reduced planar displacement field `(u_x(p_1), u_y(p_1)) exp(i k_x p_0)` in the core. -/
noncomputable def spatialHarmonicDisp (kx : ℂ) (ux uy : ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  Elasticity.planarVecMk (spatialHarmonicScalar kx ux p) (spatialHarmonicScalar kx uy p)
/-- Unapplied definitional unfolding of `spatialHarmonicDisp`. -/
lemma spatialHarmonicDisp_def (kx : ℂ) (ux uy : ℝ → ℂ) : spatialHarmonicDisp kx ux uy = fun p ↦
    Elasticity.planarVecMk (spatialHarmonicScalar kx ux p) (spatialHarmonicScalar kx uy p) := by
  rfl
/-- Pointwise unfolding of `spatialHarmonicDisp` via `Elasticity.planarVecMk`. -/
lemma spatialHarmonicDisp_apply (kx : ℂ) (ux uy : ℝ → ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    spatialHarmonicDisp kx ux uy p =
      Elasticity.planarVecMk (spatialHarmonicScalar kx ux p) (spatialHarmonicScalar kx uy p) := by
  rfl
/-- Axial (`0`-th) component of `spatialHarmonicDisp`. -/
@[simp, grind =] lemma spatialHarmonicDisp_zero_apply (kx : ℂ) (ux uy : ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    spatialHarmonicDisp kx ux uy p 0 = spatialHarmonicScalar kx ux p := by
  simp [spatialHarmonicDisp_apply]
/-- Transverse (`1`-st) component of `spatialHarmonicDisp`. -/
@[simp, grind =] lemma spatialHarmonicDisp_one_apply (kx : ℂ) (ux uy : ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    spatialHarmonicDisp kx ux uy p 1 = spatialHarmonicScalar kx uy p := by
  simp [spatialHarmonicDisp_apply]

/-- `C^n` regularity of `spatialHarmonicDisp kx ux uy` at `p`. -/
theorem contDiffAt_spatialHarmonicDisp {n : ℕ∞ω} (kx : ℂ) {ux uy : ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hux : ContDiffAt ℝ n ux (p 1))
    (huy : ContDiffAt ℝ n uy (p 1)) : ContDiffAt ℝ n (spatialHarmonicDisp kx ux uy) p := by
  rw [show spatialHarmonicDisp kx ux uy = fun q ↦
      spatialHarmonicScalar kx ux q • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        spatialHarmonicScalar kx uy q • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) by
    ext q i; fin_cases i <;> simp [spatialHarmonicDisp_apply]]
  exact ((contDiffAt_spatialHarmonicScalar kx hux).smul contDiffAt_const).add
    ((contDiffAt_spatialHarmonicScalar kx huy).smul contDiffAt_const)

/-- Half-space planar displacement field under `+∇ × (0, 0, Ψ)ᵀ` (`∇Φ + ∇^⊥ Ψ`). -/
noncomputable def halfSpaceCurlPlusDisp (kx : ℂ) (phi psi : ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  Elasticity.helmholtzClebschField (spatialHarmonicScalar kx phi) (spatialHarmonicScalar kx psi) p
/-- Unapplied definitional unfolding of `halfSpaceCurlPlusDisp`. -/
lemma halfSpaceCurlPlusDisp_def (kx : ℂ) (phi psi : ℝ → ℂ) : halfSpaceCurlPlusDisp kx phi psi =
    fun p ↦ Elasticity.helmholtzClebschField
      (spatialHarmonicScalar kx phi) (spatialHarmonicScalar kx psi) p := by rfl
/-- Pointwise evaluation of `halfSpaceCurlPlusDisp`. -/
@[simp, grind =] lemma halfSpaceCurlPlusDisp_apply (kx : ℂ) (phi psi : ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) : halfSpaceCurlPlusDisp kx phi psi p =
    Elasticity.helmholtzClebschField
      (spatialHarmonicScalar kx phi) (spatialHarmonicScalar kx psi) p := by rfl

/-- Half-space planar displacement field under `-∇ × (0, 0, Ψ)ᵀ` (`∇Φ - ∇^⊥ Ψ`). -/
noncomputable def halfSpaceHarmonicDisp (kx : ℂ) (phi psi : ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  Elasticity.helmholtzClebschField
    (spatialHarmonicScalar kx phi) (spatialHarmonicScalar kx (-psi)) p
/-- Unapplied definitional unfolding of `halfSpaceHarmonicDisp`. -/
lemma halfSpaceHarmonicDisp_def (kx : ℂ) (phi psi : ℝ → ℂ) : halfSpaceHarmonicDisp kx phi psi =
    fun p ↦ Elasticity.helmholtzClebschField
      (spatialHarmonicScalar kx phi) (spatialHarmonicScalar kx (-psi)) p := by rfl
/-- Pointwise evaluation of `halfSpaceHarmonicDisp`. -/
@[simp, grind =] lemma halfSpaceHarmonicDisp_apply (kx : ℂ) (phi psi : ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) : halfSpaceHarmonicDisp kx phi psi p =
    Elasticity.helmholtzClebschField
      (spatialHarmonicScalar kx phi) (spatialHarmonicScalar kx (-psi)) p := by rfl

/-- Sign involution `halfSpaceCurlPlusDisp kx phi psi = halfSpaceHarmonicDisp kx phi (-psi)`. -/
theorem halfSpaceCurlPlusDisp_eq_halfSpaceHarmonicDisp_neg (kx : ℂ) (phi psi : ℝ → ℂ) :
    halfSpaceCurlPlusDisp kx phi psi = halfSpaceHarmonicDisp kx phi (-psi) := by
  ext p i; rw [halfSpaceCurlPlusDisp_apply, halfSpaceHarmonicDisp_apply, neg_neg]
/-- Sign involution `halfSpaceHarmonicDisp kx phi psi = halfSpaceCurlPlusDisp kx phi (-psi)`. -/
theorem halfSpaceHarmonicDisp_eq_halfSpaceCurlPlusDisp_neg (kx : ℂ) (phi psi : ℝ → ℂ) :
    halfSpaceHarmonicDisp kx phi psi = halfSpaceCurlPlusDisp kx phi (-psi) := by rfl

/-- Explicit components `(i k_x φ + Ψ', φ' - i k_x Ψ) exp(i k_x x)` of `halfSpaceCurlPlusDisp`. -/
theorem halfSpaceCurlPlusDisp_components (kx : ℂ) {phi psi : ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hphi : DifferentiableAt ℝ phi (p 1))
    (hpsi : DifferentiableAt ℝ psi (p 1)) :
    halfSpaceCurlPlusDisp kx phi psi p 0 =
        (Complex.I * kx * phi (p 1) + deriv psi (p 1)) *
          Complex.exp (Complex.I * kx * (p 0 : ℂ)) ∧
      halfSpaceCurlPlusDisp kx phi psi p 1 =
        (deriv phi (p 1) - Complex.I * kx * psi (p 1)) *
          Complex.exp (Complex.I * kx * (p 0 : ℂ)) := by
  rw [halfSpaceCurlPlusDisp_apply, Elasticity.helmholtzClebschField_zero_apply,
    Elasticity.helmholtzClebschField_one_apply, planarPartial_zero_spatialHarmonicScalar kx hphi,
    planarPartial_one_spatialHarmonicScalar kx hpsi,
    planarPartial_one_spatialHarmonicScalar kx hphi,
    planarPartial_zero_spatialHarmonicScalar kx hpsi]
  simp only [spatialHarmonicScalar_apply]; exact ⟨by ring, by ring⟩

/-- Explicit components `(i k_x φ - Ψ', φ' + i k_x Ψ) exp(i k_x x)` of `halfSpaceHarmonicDisp`. -/
theorem halfSpaceHarmonicDisp_components (kx : ℂ) {phi psi : ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hphi : DifferentiableAt ℝ phi (p 1))
    (hpsi : DifferentiableAt ℝ psi (p 1)) :
    halfSpaceHarmonicDisp kx phi psi p 0 =
        (Complex.I * kx * phi (p 1) - deriv psi (p 1)) *
          Complex.exp (Complex.I * kx * (p 0 : ℂ)) ∧
      halfSpaceHarmonicDisp kx phi psi p 1 =
        (deriv phi (p 1) + Complex.I * kx * psi (p 1)) *
          Complex.exp (Complex.I * kx * (p 0 : ℂ)) := by
  obtain ⟨h0, h1⟩ := halfSpaceCurlPlusDisp_components kx hphi hpsi.neg
  rw [halfSpaceHarmonicDisp_eq_halfSpaceCurlPlusDisp_neg, h0, h1, deriv.neg, Pi.neg_apply]
  exact ⟨by ring, by ring⟩

/-! ### Pointwise Algebraic and Transverse Ordinary Differential Governing Operators -/

/-- Algebraic axial (`x`-component) elastodynamic residual expression for the waveguide core. -/
noncomputable def waveguideMotionXExpr (m : ElasticMedium) (omega : ℝ) (kx ux uy' ux'' : ℂ) : ℂ :=
  (m.rho * omega ^ 2 : ℂ) * ux - (m.lam + 2 * m.mu : ℂ) * kx ^ 2 * ux +
    (m.lam + m.mu : ℂ) * Complex.I * kx * uy' + (m.mu : ℂ) * ux''
/-- Unapplied definitional unfolding of `waveguideMotionXExpr`. -/
lemma waveguideMotionXExpr_def (m : ElasticMedium) (omega : ℝ) : waveguideMotionXExpr m omega =
    fun kx ux uy' ux'' ↦ (m.rho * omega ^ 2 : ℂ) * ux - (m.lam + 2 * m.mu : ℂ) * kx ^ 2 * ux +
      (m.lam + m.mu : ℂ) * Complex.I * kx * uy' + (m.mu : ℂ) * ux'' := by rfl
/-- Pointwise evaluation of `waveguideMotionXExpr`. -/
@[simp, grind =] lemma waveguideMotionXExpr_apply (m : ElasticMedium) (omega : ℝ)
    (kx ux uy' ux'' : ℂ) : waveguideMotionXExpr m omega kx ux uy' ux'' =
    (m.rho * omega ^ 2 : ℂ) * ux - (m.lam + 2 * m.mu : ℂ) * kx ^ 2 * ux +
      (m.lam + m.mu : ℂ) * Complex.I * kx * uy' + (m.mu : ℂ) * ux'' := by rfl

/-- Algebraic transverse (`y`-component) elastodynamic residual expression for the core. -/
noncomputable def waveguideMotionYExpr (m : ElasticMedium) (omega : ℝ) (kx uy ux' uy'' : ℂ) : ℂ :=
  (m.rho * omega ^ 2 : ℂ) * uy - (m.mu : ℂ) * kx ^ 2 * uy +
    (m.lam + m.mu : ℂ) * Complex.I * kx * ux' + (m.lam + 2 * m.mu : ℂ) * uy''
/-- Unapplied definitional unfolding of `waveguideMotionYExpr`. -/
lemma waveguideMotionYExpr_def (m : ElasticMedium) (omega : ℝ) : waveguideMotionYExpr m omega =
    fun kx uy ux' uy'' ↦ (m.rho * omega ^ 2 : ℂ) * uy - (m.mu : ℂ) * kx ^ 2 * uy +
      (m.lam + m.mu : ℂ) * Complex.I * kx * ux' + (m.lam + 2 * m.mu : ℂ) * uy'' := by rfl
/-- Pointwise evaluation of `waveguideMotionYExpr`. -/
@[simp, grind =] lemma waveguideMotionYExpr_apply (m : ElasticMedium) (omega : ℝ)
    (kx uy ux' uy'' : ℂ) : waveguideMotionYExpr m omega kx uy ux' uy'' =
    (m.rho * omega ^ 2 : ℂ) * uy - (m.mu : ℂ) * kx ^ 2 * uy +
      (m.lam + m.mu : ℂ) * Complex.I * kx * ux' + (m.lam + 2 * m.mu : ℂ) * uy'' := by rfl

/-- Algebraic longitudinal potential residual expression in an exterior half-space. -/
noncomputable def halfSpaceLongitudinalExpr (m : ElasticMedium) (omega : ℝ)
    (kx phi phi'' : ℂ) : ℂ :=
  (m.rho * omega ^ 2 : ℂ) * phi - kx ^ 2 * (m.lam + 2 * m.mu : ℂ) * phi +
    (m.lam + 2 * m.mu : ℂ) * phi''
/-- Unapplied definitional unfolding of `halfSpaceLongitudinalExpr`. -/
lemma halfSpaceLongitudinalExpr_def (m : ElasticMedium) (omega : ℝ) :
    halfSpaceLongitudinalExpr m omega = fun kx phi phi'' ↦
      (m.rho * omega ^ 2 : ℂ) * phi - kx ^ 2 * (m.lam + 2 * m.mu : ℂ) * phi +
        (m.lam + 2 * m.mu : ℂ) * phi'' := by rfl
/-- Pointwise evaluation of `halfSpaceLongitudinalExpr`. -/
@[simp, grind =] lemma halfSpaceLongitudinalExpr_apply (m : ElasticMedium) (omega : ℝ)
    (kx phi phi'' : ℂ) : halfSpaceLongitudinalExpr m omega kx phi phi'' =
    (m.rho * omega ^ 2 : ℂ) * phi - kx ^ 2 * (m.lam + 2 * m.mu : ℂ) * phi +
      (m.lam + 2 * m.mu : ℂ) * phi'' := by rfl

/-- Algebraic shear potential residual expression in an exterior half-space. -/
noncomputable def halfSpaceShearExpr (m : ElasticMedium) (omega : ℝ) (kx psi psi'' : ℂ) : ℂ :=
  (m.rho * omega ^ 2 : ℂ) * psi - kx ^ 2 * (m.mu : ℂ) * psi + (m.mu : ℂ) * psi''
/-- Unapplied definitional unfolding of `halfSpaceShearExpr`. -/
lemma halfSpaceShearExpr_def (m : ElasticMedium) (omega : ℝ) : halfSpaceShearExpr m omega =
    fun kx psi psi'' ↦
      (m.rho * omega ^ 2 : ℂ) * psi - kx ^ 2 * (m.mu : ℂ) * psi + (m.mu : ℂ) * psi'' := by rfl
/-- Pointwise evaluation of `halfSpaceShearExpr`. -/
@[simp, grind =] lemma halfSpaceShearExpr_apply (m : ElasticMedium) (omega : ℝ)
    (kx psi psi'' : ℂ) : halfSpaceShearExpr m omega kx psi psi'' =
    (m.rho * omega ^ 2 : ℂ) * psi - kx ^ 2 * (m.mu : ℂ) * psi + (m.mu : ℂ) * psi'' := by rfl

/-- Axial governing ordinary differential equation at `y` for core profiles `ux, uy`. -/
def IsWaveguideMotionX (m : ElasticMedium) (omega : ℝ) (kx : ℂ) (ux uy : ℝ → ℂ) (y : ℝ) : Prop :=
  waveguideMotionXExpr m omega kx (ux y) (deriv uy y) (iteratedDeriv 2 ux y) = 0
/-- Definitional unfolding of `IsWaveguideMotionX`. -/
lemma isWaveguideMotionX_def (m : ElasticMedium) (omega : ℝ) (kx : ℂ) (ux uy : ℝ → ℂ) (y : ℝ) :
    IsWaveguideMotionX m omega kx ux uy y ↔
      waveguideMotionXExpr m omega kx (ux y) (deriv uy y) (iteratedDeriv 2 ux y) = 0 := by rfl
/-- Characterization of `IsWaveguideMotionX`. -/
@[simp, grind =] lemma isWaveguideMotionX_iff (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    (ux uy : ℝ → ℂ) (y : ℝ) : IsWaveguideMotionX m omega kx ux uy y ↔
    waveguideMotionXExpr m omega kx (ux y) (deriv uy y) (iteratedDeriv 2 ux y) = 0 := by rfl

/-- Transverse governing ordinary differential equation at `y` for core profiles `ux, uy`. -/
def IsWaveguideMotionY (m : ElasticMedium) (omega : ℝ) (kx : ℂ) (ux uy : ℝ → ℂ) (y : ℝ) : Prop :=
  waveguideMotionYExpr m omega kx (uy y) (deriv ux y) (iteratedDeriv 2 uy y) = 0
/-- Definitional unfolding of `IsWaveguideMotionY`. -/
lemma isWaveguideMotionY_def (m : ElasticMedium) (omega : ℝ) (kx : ℂ) (ux uy : ℝ → ℂ) (y : ℝ) :
    IsWaveguideMotionY m omega kx ux uy y ↔
      waveguideMotionYExpr m omega kx (uy y) (deriv ux y) (iteratedDeriv 2 uy y) = 0 := by rfl
/-- Characterization of `IsWaveguideMotionY`. -/
@[simp, grind =] lemma isWaveguideMotionY_iff (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    (ux uy : ℝ → ℂ) (y : ℝ) : IsWaveguideMotionY m omega kx ux uy y ↔
    waveguideMotionYExpr m omega kx (uy y) (deriv ux y) (iteratedDeriv 2 uy y) = 0 := by rfl

/-- Coupled transverse ordinary differential system at `y` for core profiles `ux, uy`. -/
def IsWaveguideMotion (m : ElasticMedium) (omega : ℝ) (kx : ℂ) (ux uy : ℝ → ℂ) (y : ℝ) : Prop :=
  IsWaveguideMotionX m omega kx ux uy y ∧ IsWaveguideMotionY m omega kx ux uy y
/-- Definitional unfolding of `IsWaveguideMotion`. -/
lemma isWaveguideMotion_def (m : ElasticMedium) (omega : ℝ) (kx : ℂ) (ux uy : ℝ → ℂ) (y : ℝ) :
    IsWaveguideMotion m omega kx ux uy y ↔
      IsWaveguideMotionX m omega kx ux uy y ∧ IsWaveguideMotionY m omega kx ux uy y := by rfl
/-- Characterization of `IsWaveguideMotion`. -/
@[simp, grind =] lemma isWaveguideMotion_iff (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    (ux uy : ℝ → ℂ) (y : ℝ) : IsWaveguideMotion m omega kx ux uy y ↔
    IsWaveguideMotionX m omega kx ux uy y ∧ IsWaveguideMotionY m omega kx ux uy y := by rfl

/-- Longitudinal wave-potential ordinary differential equation at `y` in an exterior medium. -/
def IsHalfSpaceLongitudinalODE (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    (phi : ℝ → ℂ) (y : ℝ) : Prop :=
  halfSpaceLongitudinalExpr m omega kx (phi y) (iteratedDeriv 2 phi y) = 0
/-- Definitional unfolding of `IsHalfSpaceLongitudinalODE`. -/
lemma isHalfSpaceLongitudinalODE_def (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    (phi : ℝ → ℂ) (y : ℝ) : IsHalfSpaceLongitudinalODE m omega kx phi y ↔
    halfSpaceLongitudinalExpr m omega kx (phi y) (iteratedDeriv 2 phi y) = 0 := by rfl
/-- Characterization of `IsHalfSpaceLongitudinalODE`. -/
@[simp, grind =] lemma isHalfSpaceLongitudinalODE_iff (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    (phi : ℝ → ℂ) (y : ℝ) : IsHalfSpaceLongitudinalODE m omega kx phi y ↔
    halfSpaceLongitudinalExpr m omega kx (phi y) (iteratedDeriv 2 phi y) = 0 := by rfl

/-- Shear wave-potential ordinary differential equation at `y` in an exterior half-space. -/
def IsHalfSpaceShearODE (m : ElasticMedium) (omega : ℝ) (kx : ℂ) (psi : ℝ → ℂ) (y : ℝ) : Prop :=
  halfSpaceShearExpr m omega kx (psi y) (iteratedDeriv 2 psi y) = 0
/-- Definitional unfolding of `IsHalfSpaceShearODE`. -/
lemma isHalfSpaceShearODE_def (m : ElasticMedium) (omega : ℝ) (kx : ℂ) (psi : ℝ → ℂ) (y : ℝ) :
    IsHalfSpaceShearODE m omega kx psi y ↔
      halfSpaceShearExpr m omega kx (psi y) (iteratedDeriv 2 psi y) = 0 := by rfl
/-- Characterization of `IsHalfSpaceShearODE`. -/
@[simp, grind =] lemma isHalfSpaceShearODE_iff (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    (psi : ℝ → ℂ) (y : ℝ) : IsHalfSpaceShearODE m omega kx psi y ↔
    halfSpaceShearExpr m omega kx (psi y) (iteratedDeriv 2 psi y) = 0 := by rfl

/-- Sign-involution invariance of `IsHalfSpaceShearODE` under `psi ↦ -psi`. -/
theorem isHalfSpaceShearODE_neg_iff (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    (psi : ℝ → ℂ) (y : ℝ) :
    IsHalfSpaceShearODE m omega kx (-psi) y ↔ IsHalfSpaceShearODE m omega kx psi y := by
  rw [isHalfSpaceShearODE_def m omega kx (-psi) y, isHalfSpaceShearODE_def m omega kx psi y,
    halfSpaceShearExpr_apply, halfSpaceShearExpr_apply, Pi.neg_apply, iteratedDeriv_two_neg]
  constructor <;> intro h <;> linear_combination -h

/-! ### Exact Two-Dimensional to One-Dimensional PDE-ODE Reduction Theorems -/

/-- Exact action of `Elasticity.kupradzeNavierOp` on `spatialHarmonicDisp kx ux uy` for `C^2`
transverse profiles `ux, uy`. -/
theorem kupradzeNavierOp_spatialHarmonicDisp (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    {ux uy : ℝ → ℂ} {p : EuclideanSpace ℝ (Fin 2)} (hux : ContDiffAt ℝ 2 ux (p 1))
    (huy : ContDiffAt ℝ 2 uy (p 1)) :
    Elasticity.kupradzeNavierOp m.lam m.mu m.rho omega (spatialHarmonicDisp kx ux uy) p =
      Complex.exp (Complex.I * kx * (p 0 : ℂ)) • Elasticity.planarVecMk
        (waveguideMotionXExpr m omega kx (ux (p 1)) (deriv uy (p 1)) (iteratedDeriv 2 ux (p 1)))
        (waveguideMotionYExpr m omega kx (uy (p 1)) (deriv ux (p 1))
          (iteratedDeriv 2 uy (p 1))) := by
  have hc0 := funext (spatialHarmonicDisp_zero_apply kx ux uy)
  have hc1 := funext (spatialHarmonicDisp_one_apply kx ux uy)
  have hdiv_ev : Elasticity.planarDiv (spatialHarmonicDisp kx ux uy) =ᶠ[𝓝 p]
      spatialHarmonicScalar kx (fun y ↦ Complex.I * kx * ux y + deriv uy y) := by
    filter_upwards [proj1_ev (c2_ev_diffAt hux), proj1_ev (c2_ev_diffAt huy)] with q hqx hqy
    rw [Elasticity.planarDiv_def, hc0, hc1, planarPartial_zero_spatialHarmonicScalar kx hqx,
      planarPartial_one_spatialHarmonicScalar kx hqy]
    simp only [spatialHarmonicScalar_apply]; ring
  have hprof_hd : HasDerivAt (fun y ↦ Complex.I * kx * ux y + deriv uy y)
      (Complex.I * kx * deriv ux (p 1) + iteratedDeriv 2 uy (p 1)) (p 1) := by
    rw [iteratedDeriv_two_eq_deriv_deriv]
    exact ((c2_diffAt hux).hasDerivAt.const_mul (Complex.I * kx)).fun_add
      (c2_deriv_diffAt huy).hasDerivAt
  have hd0 : Elasticity.planarPartial 0 (Elasticity.planarDiv (spatialHarmonicDisp kx ux uy)) p =
      Complex.I * kx * (Complex.I * kx * ux (p 1) + deriv uy (p 1)) *
        Complex.exp (Complex.I * kx * (p 0 : ℂ)) := by
    rw [Elasticity.planarPartial_congr_nhds 0 hdiv_ev,
      planarPartial_zero_spatialHarmonicScalar kx hprof_hd.differentiableAt,
      spatialHarmonicScalar_apply]; ring
  have hd1 : Elasticity.planarPartial 1 (Elasticity.planarDiv (spatialHarmonicDisp kx ux uy)) p =
      (Complex.I * kx * deriv ux (p 1) + iteratedDeriv 2 uy (p 1)) *
        Complex.exp (Complex.I * kx * (p 0 : ℂ)) := by
    rw [Elasticity.planarPartial_congr_nhds 1 hdiv_ev,
      planarPartial_one_spatialHarmonicScalar kx hprof_hd.differentiableAt,
      spatialHarmonicScalar_apply, hprof_hd.deriv]
  apply Elasticity.euclideanFinTwo_ext
  · rw [Elasticity.kupradzeNavierOp_apply, Elasticity.lameNavierOp_apply, hc0,
      planarScalarLaplacian_spatialHarmonicScalar kx hux, hd0, spatialHarmonicDisp_zero_apply,
      spatialHarmonicScalar_apply, PiLp.smul_apply, Elasticity.planarVecMk_zero_apply,
      waveguideMotionXExpr_apply, smul_eq_mul]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  · rw [Elasticity.kupradzeNavierOp_apply, Elasticity.lameNavierOp_apply, hc1,
      planarScalarLaplacian_spatialHarmonicScalar kx huy, hd1, spatialHarmonicDisp_one_apply,
      spatialHarmonicScalar_apply, PiLp.smul_apply, Elasticity.planarVecMk_one_apply,
      waveguideMotionYExpr_apply, smul_eq_mul]; push_cast; ring

/-- Pointwise equivalence between `kupradzeNavierOp ... (spatialHarmonicDisp kx ux uy) p = 0` and
`IsWaveguideMotion m omega kx ux uy (p 1)` for `C^2` profiles `ux, uy`. -/
theorem kupradzeNavierOp_spatialHarmonicDisp_eq_zero_iff (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    {ux uy : ℝ → ℂ} {p : EuclideanSpace ℝ (Fin 2)} (hux : ContDiffAt ℝ 2 ux (p 1))
    (huy : ContDiffAt ℝ 2 uy (p 1)) :
    Elasticity.kupradzeNavierOp m.lam m.mu m.rho omega (spatialHarmonicDisp kx ux uy) p = 0 ↔
      IsWaveguideMotion m omega kx ux uy (p 1) := by
  rw [kupradzeNavierOp_spatialHarmonicDisp m omega kx hux huy,
    smul_eq_zero_iff_right (Complex.exp_ne_zero _), isWaveguideMotion_def,
    isWaveguideMotionX_def, isWaveguideMotionY_def]
  refine ⟨fun h ↦ ⟨by simpa using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h,
    by simpa using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h⟩, ?_⟩
  rintro ⟨hx, hy⟩; rw [hx, hy, Elasticity.planarVecMk_zero_zero]

private lemma reducedODE_iff_wavenumber {M kb rw2 kx f f2 : ℂ} (hM : M ≠ 0)
    (hid : M * kb ^ 2 = rw2) : rw2 * f - kx ^ 2 * M * f + M * f2 = 0 ↔
      f2 + (kb ^ 2 - kx ^ 2) * f = 0 := by
  rw [← hid, show M * kb ^ 2 * f - kx ^ 2 * M * f + M * f2 =
    M * (f2 + (kb ^ 2 - kx ^ 2) * f) by ring, mul_eq_zero]
  exact or_iff_right hM

/-- Equivalence between `IsHalfSpaceLongitudinalODE` and `φ'' + (k_l(ω)^2 - k_x^2) φ = 0`. -/
theorem isHalfSpaceLongitudinalODE_iff_wavenumber (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    (phi : ℝ → ℂ) (y : ℝ) : IsHalfSpaceLongitudinalODE m omega kx phi y ↔
      iteratedDeriv 2 phi y + ((m.pWaveNumber omega : ℂ) ^ 2 - kx ^ 2) * phi y = 0 := by
  rw [isHalfSpaceLongitudinalODE_def, halfSpaceLongitudinalExpr_apply]
  refine reducedODE_iff_wavenumber ?_ ?_
  · exact_mod_cast m.pWaveModulus_pos.ne'
  · exact_mod_cast m.mul_pWaveNumber_sq omega

/-- Equivalence between `IsHalfSpaceShearODE` and `Ψ''(y) + (k_t(ω)^2 - k_x^2) Ψ(y) = 0`. -/
theorem isHalfSpaceShearODE_iff_wavenumber (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    (psi : ℝ → ℂ) (y : ℝ) : IsHalfSpaceShearODE m omega kx psi y ↔
      iteratedDeriv 2 psi y + ((m.sWaveNumber omega : ℂ) ^ 2 - kx ^ 2) * psi y = 0 := by
  rw [isHalfSpaceShearODE_def, halfSpaceShearExpr_apply]
  exact reducedODE_iff_wavenumber (by exact_mod_cast m.mu_pos.ne')
    (by exact_mod_cast m.mul_sWaveNumber_sq omega)

private lemma scalarHelmholtz_ev_zero (kx : ℂ) {kb : ℝ} {f : ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 3 f (p 1))
    (hode : ∀ᶠ y in 𝓝 (p 1), iteratedDeriv 2 f y + ((kb : ℂ) ^ 2 - kx ^ 2) * f y = 0) :
    (fun q ↦ Elasticity.planarScalarLaplacian (spatialHarmonicScalar kx f) q +
      ((kb ^ 2 : ℝ) : ℂ) * spatialHarmonicScalar kx f q) =ᶠ[𝓝 p] fun _ ↦ 0 := by
  filter_upwards [proj1_ev ((hf.eventually (by simp)).mono fun _ hy ↦
    (hy.of_le (by norm_num) : ContDiffAt ℝ 2 f _)), proj1_ev hode] with q hq2 hq_ode
  rw [planarScalarLaplacian_spatialHarmonicScalar kx hq2, spatialHarmonicScalar_apply]
  push_cast; linear_combination Complex.exp (Complex.I * kx * (q 0 : ℂ)) * hq_ode

/-- Synthesis of a two-dimensional Kupradze–Navier solution from `C^3` half-space potentials
`phi, psi` under `halfSpaceCurlPlusDisp` (`+∇ × (0, 0, Ψ)ᵀ`). -/
theorem kupradzeNavierOp_halfSpaceCurlPlusDisp_eq_zero (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    {phi psi : ℝ → ℂ} {p : EuclideanSpace ℝ (Fin 2)} (hphi : ContDiffAt ℝ 3 phi (p 1))
    (hpsi : ContDiffAt ℝ 3 psi (p 1))
    (hode_phi : ∀ᶠ y in 𝓝 (p 1), IsHalfSpaceLongitudinalODE m omega kx phi y)
    (hode_psi : ∀ᶠ y in 𝓝 (p 1), IsHalfSpaceShearODE m omega kx psi y) :
    Elasticity.kupradzeNavierOp m.lam m.mu m.rho omega
      (halfSpaceCurlPlusDisp kx phi psi) p = 0 := by
  have hhelm_phi := scalarHelmholtz_ev_zero kx hphi (hode_phi.mono fun y hy ↦ by
    simpa [m.pWaveNumber_def] using
      (isHalfSpaceLongitudinalODE_iff_wavenumber m omega kx phi y).mp hy)
  have hhelm_psi := scalarHelmholtz_ev_zero kx hpsi (hode_psi.mono fun y hy ↦ by
    simpa [m.sWaveNumber_def] using (isHalfSpaceShearODE_iff_wavenumber m omega kx psi y).mp hy)
  rw [halfSpaceCurlPlusDisp_def,
    Elasticity.kupradzeNavierOp_helmholtzClebschField omega m.rho_pos.le m.stronglyElliptic
      (contDiffAt_spatialHarmonicScalar kx hphi) (contDiffAt_spatialHarmonicScalar kx hpsi),
    Elasticity.planarGrad_congr_nhds hhelm_phi, Elasticity.planarRotGrad_congr_nhds hhelm_psi,
    show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℂ)) = 0 from rfl,
    Elasticity.planarGrad_zero, Elasticity.planarRotGrad_zero, smul_zero, smul_zero, add_zero]

/-- Synthesis of a two-dimensional Kupradze–Navier solution from `C^3` half-space potentials
`phi, psi` under `halfSpaceHarmonicDisp` (`-∇ × (0, 0, Ψ)ᵀ`). -/
theorem kupradzeNavierOp_halfSpaceHarmonicDisp_eq_zero (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    {phi psi : ℝ → ℂ} {p : EuclideanSpace ℝ (Fin 2)} (hphi : ContDiffAt ℝ 3 phi (p 1))
    (hpsi : ContDiffAt ℝ 3 psi (p 1))
    (hode_phi : ∀ᶠ y in 𝓝 (p 1), IsHalfSpaceLongitudinalODE m omega kx phi y)
    (hode_psi : ∀ᶠ y in 𝓝 (p 1), IsHalfSpaceShearODE m omega kx psi y) :
    Elasticity.kupradzeNavierOp m.lam m.mu m.rho omega
      (halfSpaceHarmonicDisp kx phi psi) p = 0 := by
  rw [halfSpaceHarmonicDisp_eq_halfSpaceCurlPlusDisp_neg]
  exact kupradzeNavierOp_halfSpaceCurlPlusDisp_eq_zero m omega kx hphi hpsi.neg hode_phi
    (hode_psi.mono fun y hy ↦ (isHalfSpaceShearODE_neg_iff m omega kx psi y).mpr hy)

end Papers.arxiv_2306_10064
