module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathis Kelm, Carina Bringedal, Bernd
   Flemisch, "Upscaling and Effective Behavior for Two-Phase Porous-Medium Flow using a Diffuse
   Interface Model", arXiv:2306.17644, https://arxiv.org/abs/2306.17644. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17644.PoreScaleModels

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Non-Dimensionalization of the Two-Phase Diffuse-Interface Model

Formalizes reference scales, dimensionless numbers, rescaled fields, scaling calculus, the
non-dimensionalized Navier–Stokes–Allen–Cahn system, equivalence with the dimensional pore-scale
model, and a 2D hydrostatic solution from Section 3.1 and Appendix B of Kelm, Bringedal, and
Flemisch (`arXiv:2306.17644`, 2023-06-30 preprint). Discrepancy witnesses for the source
discrepancies live in `NonDimensionalWitnesses.lean`.

## Main declarations

- **Reference scales & numbers**: `scaleRatio`, `refTime`, `reynoldsNumber`, `capillaryNumber`,
  `eulerNumber`, `froudeNumber`, `froudeNumber_sq`, `pecletPhaseNumber`.
- **Rescaled fields**: `rescaleTime`, `rescaleSpace`, `rescaleScalarField`, `rescaleVectorField`.
- **Scaling calculus**: `deriv_rescaleScalarField_time`, `deriv_rescaleVectorField_time`,
  `differentiableAt_rescaleScalarField_time_iff`, `differentiableAt_rescaleVectorField_time_iff`,
  `partialDeriv_comp_smul`, `spatialGrad_comp_smul`, `spatialDiv_comp_smul`,
  `laplacian_comp_smul`, `symmGrad_comp_smul`, `newtonViscousStress_comp_smul`,
  `divMatrix_comp_smul`, `divOuterProd_comp_smul`, `capillaryTensor_comp_smul`,
  `normalDeriv_comp_smul`, `tangentialNormalDeriv_comp_smul`.
- **Non-dimensional PDEs**: `IsNonDimMassEq`, `IsNonDimMomentumEq`, `IsNonDimSlipBC`,
  `IsNonDimAllenCahnEq`, `IsNonDimContactAngleBC`, `IsNonDimDiffuseSol`.
- **Equivalence & hydrostatic solution**: `isNonDimDiffuseSol_iff_isDiffuseInterfaceSol`,
  `hydrostaticNonDimSol`.

## Source correspondence

- `preprint_kelm_20230630.tex`: `\label{sec:non-dim}`, `\label{app:non-dim}`.

## Formalization Notes

1. `\label{eq:non-dim_momentum}` (lines 568, 2190, 2307, 2334) omits `1 / \mathrm{Re}` in the
   capillary term, printing `-(\varepsilon / \mathrm{Ca}) (3\xi/2) \nabla\cdot(\nabla u \otimes`
   `\nabla u)`. `IsNonDimMomentumEq` uses the consistent prefactor `eps / (re * ca)`.
2. Counterexample witnesses for the Eq. (11b) and Appendix B discrepancies live in
   `NonDimensionalWitnesses.lean`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2306_17644

open InnerProductSpace Laplacian Set
open PaperLib.Analysis.PDE
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Reference Scales, Dimensionless Numbers, and Rescaled Fields -/
section DimensionlessNumbers

/-- Length-scale separation ratio $\varepsilon = \ell / L$. -/
def scaleRatio (L ell : ℝ) : ℝ := ell / L
theorem scaleRatio_def (L ell : ℝ) : scaleRatio L ell = ell / L := rfl

/-- Advective reference time scale $\hat{t} = L / \hat{v}$. -/
def refTime (L vRef : ℝ) : ℝ := L / vRef
theorem refTime_def (L vRef : ℝ) : refTime L vRef = L / vRef := rfl

/-- Reynolds number $\mathrm{Re} = \rho_2 \hat{v} L / \mu_2$. -/
def reynoldsNumber (ρ₂ μ₂ vRef L : ℝ) : ℝ := ρ₂ * vRef * L / μ₂
theorem reynoldsNumber_def (ρ₂ μ₂ vRef L : ℝ) :
    reynoldsNumber ρ₂ μ₂ vRef L = ρ₂ * vRef * L / μ₂ := rfl

/-- Capillary number $\mathrm{Ca} = \hat{v} \mu_2 / \gamma$. -/
def capillaryNumber (vRef μ₂ γ : ℝ) : ℝ := vRef * μ₂ / γ
theorem capillaryNumber_def (vRef μ₂ γ : ℝ) : capillaryNumber vRef μ₂ γ = vRef * μ₂ / γ := rfl

/-- Euler number $\mathrm{Eu} = \hat{p} / (\rho_2 \hat{v}^2)$. -/
def eulerNumber (pRef ρ₂ vRef : ℝ) : ℝ := pRef / (ρ₂ * vRef ^ 2)
theorem eulerNumber_def (pRef ρ₂ vRef : ℝ) :
    eulerNumber pRef ρ₂ vRef = pRef / (ρ₂ * vRef ^ 2) := rfl

/-- Froude number $\mathrm{Fr} = \hat{v} / \sqrt{g_{\mathrm{ref}} L}$. -/
def froudeNumber (vRef gRef L : ℝ) : ℝ := vRef / Real.sqrt (gRef * L)
theorem froudeNumber_def (vRef gRef L : ℝ) :
    froudeNumber vRef gRef L = vRef / Real.sqrt (gRef * L) := rfl

/-- Squared Froude number $\mathrm{Fr}^2 = \hat{v}^2 / (g_{\mathrm{ref}} L)$ for
`0 < gRef` and `0 < L`. -/
theorem froudeNumber_sq (vRef : ℝ) {gRef L : ℝ} (hg : 0 < gRef) (hL : 0 < L) :
    froudeNumber vRef gRef L ^ 2 = vRef ^ 2 / (gRef * L) := by
  rw [froudeNumber_def, div_pow, Real.sq_sqrt (mul_pos hg hL).le]

/-- Phase-field Péclet / mobility ratio $S = \sigma / \hat{v}$. -/
def pecletPhaseNumber (σ vRef : ℝ) : ℝ := σ / vRef
theorem pecletPhaseNumber_def (σ vRef : ℝ) : pecletPhaseNumber σ vRef = σ / vRef := rfl

/-- Dimensional time coordinate $t_{\mathrm{dim}} = \hat{t}\, t$. -/
def rescaleTime (tHat t : ℝ) : ℝ := tHat * t
theorem rescaleTime_def (tHat : ℝ) : rescaleTime tHat = fun t ↦ tHat * t := rfl
@[simp, grind =] theorem rescaleTime_apply (tHat t : ℝ) : rescaleTime tHat t = tHat * t := rfl

/-- Dimensional spatial coordinate $x_{\mathrm{dim}} = L \cdot x$. -/
def rescaleSpace {d : ℕ} (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  L • x
theorem rescaleSpace_def {d : ℕ} (L : ℝ) : rescaleSpace (d := d) L = fun x ↦ L • x := rfl
@[simp, grind =] theorem rescaleSpace_apply {d : ℕ} (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rescaleSpace L x = L • x := rfl

/-- Rescaled scalar field $(t, x) \mapsto a \, f(\hat{t} t, L x)$. -/
def rescaleScalarField {d : ℕ} (a L tHat : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := a * f (tHat * t) (L • x)
theorem rescaleScalarField_def {d : ℕ} (a L tHat : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    rescaleScalarField a L tHat f = fun t x ↦ a * f (tHat * t) (L • x) := rfl
@[simp, grind =] theorem rescaleScalarField_apply {d : ℕ} (a L tHat : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rescaleScalarField a L tHat f t x = a * f (tHat * t) (L • x) := rfl

/-- Rescaled vector field $(t, x) \mapsto a \, \mathbf{v}(\hat{t} t, L x)$. -/
def rescaleVectorField {d : ℕ} (a L tHat : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := a • v (tHat * t) (L • x)
theorem rescaleVectorField_def {d : ℕ} (a L tHat : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    rescaleVectorField a L tHat v = fun t x ↦ a • v (tHat * t) (L • x) := rfl
@[simp, grind =] theorem rescaleVectorField_apply {d : ℕ} (a L tHat : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rescaleVectorField a L tHat v t x = a • v (tHat * t) (L • x) := rfl

end DimensionlessNumbers

/-! ### 2. Temporal and Spatial Scaling Calculus -/
section ScalingCalculus

private lemma differentiableAt_const_smul_iff_local {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℝ} (ha : a ≠ 0)
    (f : E → F) (x : E) : DifferentiableAt ℝ (fun y ↦ a • f y) x ↔ DifferentiableAt ℝ f x :=
  ⟨fun h ↦ (show f = fun y ↦ a⁻¹ • (a • f y) from
    funext fun y ↦ (inv_smul_smul₀ ha (f y)).symm) ▸ h.const_smul a⁻¹, fun h ↦ h.const_smul a⟩

private lemma differentiableAt_const_smul_comp_mul_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a tHat : ℝ} (ha : a ≠ 0) (htHat : tHat ≠ 0) (g : ℝ → F) (t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ a • g (tHat * s)) t ↔ DifferentiableAt ℝ g (tHat * t) := by
  let iso : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 tHat htHat)
  rw [show (fun s ↦ a • g (tHat * s)) = (fun τ ↦ a • g τ) ∘ iso from rfl,
    iso.comp_right_differentiableAt_iff]
  exact differentiableAt_const_smul_iff_local ha g (tHat * t)

private lemma deriv_const_smul_comp_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a tHat : ℝ) (g : ℝ → F) (t : ℝ) :
    deriv (fun s ↦ a • g (tHat * s)) t = (a * tHat) • deriv g (tHat * t) := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases htHat : tHat = 0
  · subst htHat; simp
  by_cases hg : DifferentiableAt ℝ g (tHat * t)
  · have hmul : HasDerivAt (fun s : ℝ ↦ tHat * s) tHat t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul tHat
    exact (((hg.hasDerivAt.scomp_of_eq t hmul rfl).const_smul a).congr_deriv
      (by rw [smul_smul, mul_comm a tHat])).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun s ↦ a • g (tHat * s)) t :=
      fun h ↦ hg ((differentiableAt_const_smul_comp_mul_iff ha htHat g t).mp h)
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hg, smul_zero]

/-- Time-derivative scaling law for `rescaleScalarField`. -/
theorem deriv_rescaleScalarField_time {d : ℕ} (a L tHat : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ rescaleScalarField a L tHat f s x) t =
      (a * tHat) * deriv (fun τ ↦ f τ (L • x)) (tHat * t) := by
  simpa only [rescaleScalarField_apply, smul_eq_mul] using
    deriv_const_smul_comp_mul a tHat (fun τ ↦ f τ (L • x)) t

/-- Time-derivative scaling law for `rescaleVectorField`. -/
theorem deriv_rescaleVectorField_time {d : ℕ} (a L tHat : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ rescaleVectorField a L tHat v s x) t =
      (a * tHat) • deriv (fun τ ↦ v τ (L • x)) (tHat * t) := by
  simpa only [rescaleVectorField_apply] using
    deriv_const_smul_comp_mul a tHat (fun τ ↦ v τ (L • x)) t

/-- Time-differentiability equivalence for `rescaleScalarField` when `a ≠ 0` and `tHat ≠ 0`. -/
theorem differentiableAt_rescaleScalarField_time_iff {d : ℕ} {a L tHat : ℝ} (ha : a ≠ 0)
    (htHat : tHat ≠ 0) (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun s ↦ rescaleScalarField a L tHat f s x) t ↔
      DifferentiableAt ℝ (fun τ ↦ f τ (L • x)) (tHat * t) := by
  simpa only [rescaleScalarField_apply, smul_eq_mul] using
    differentiableAt_const_smul_comp_mul_iff ha htHat (fun τ ↦ f τ (L • x)) t

/-- Time-differentiability equivalence for `rescaleVectorField` when `a ≠ 0` and `tHat ≠ 0`. -/
theorem differentiableAt_rescaleVectorField_time_iff {d : ℕ} {a L tHat : ℝ} (ha : a ≠ 0)
    (htHat : tHat ≠ 0) (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun s ↦ rescaleVectorField a L tHat v s x) t ↔
      DifferentiableAt ℝ (fun τ ↦ v τ (L • x)) (tHat * t) := by
  simpa only [rescaleVectorField_apply] using
    differentiableAt_const_smul_comp_mul_iff ha htHat (fun τ ↦ v τ (L • x)) t

private lemma fderiv_comp_smul {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ f (L • y)) x = L • fderiv ℝ f (L • x) := by
  by_cases hL : L = 0
  · subst hL; rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ f ((0 : ℝ) • y)) = fun _ ↦ f 0 from
      funext fun y ↦ by rw [zero_smul], fderiv_const_apply, zero_smul]
  · let iso : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 L hL)
    rw [show (fun y ↦ f (L • y)) = f ∘ iso from rfl, iso.comp_right_fderiv]
    ext w; change fderiv ℝ f (L • x) (L • w) = L • fderiv ℝ f (L • x) w; rw [map_smul]

private lemma fderiv_const_smul_comp_smul {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (a L : ℝ) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ a • f (L • y)) x = (a * L) • fderiv ℝ f (L • x) := by
  by_cases ha : a = 0
  · subst ha; simp [fderiv_const_apply]
  by_cases hf : DifferentiableAt ℝ (fun y ↦ f (L • y)) x
  · rw [(show HasFDerivAt (fun y ↦ a • f (L • y)) (a • fderiv ℝ (fun y ↦ f (L • y)) x) x from
      hf.hasFDerivAt.const_smul a).fderiv, fderiv_comp_smul, smul_smul]
  · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ a • f (L • y)) x :=
      fun h ↦ hf ((differentiableAt_const_smul_iff_local ha (fun y ↦ f (L • y)) x).mp h)
    rw [fderiv_zero_of_not_differentiableAt hnd, ← smul_smul, ← fderiv_comp_smul L f x,
      fderiv_zero_of_not_differentiableAt hf, smul_zero]

private lemma differentiableAt_comp_smul_iff {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {L : ℝ} (hL : L ≠ 0) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun y ↦ f (L • y)) x ↔ DifferentiableAt ℝ f (L • x) :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 L hL)).comp_right_differentiableAt_iff

private lemma contDiffAt_comp_smul_iff {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : WithTop ℕ∞} {L : ℝ} (hL : L ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    ContDiffAt ℝ n (fun y ↦ f (L • y)) x ↔ ContDiffAt ℝ n f (L • x) := by
  let iso : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 L hL)
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comp x iso.contDiff.contDiffAt⟩
  rw [← iso.symm_apply_apply x] at hf
  rw [show f = (fun y ↦ f (L • y)) ∘ iso.symm from funext fun z ↦ by
    change f z = f (iso (iso.symm z)); rw [iso.apply_symm_apply]]
  exact hf.comp (L • x) iso.symm.contDiff.contDiffAt

private lemma contDiffAt_const_smul_iff_local {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : WithTop ℕ∞} {a : ℝ} (ha : a ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    ContDiffAt ℝ n (fun y ↦ a • f y) x ↔ ContDiffAt ℝ n f x :=
  ⟨fun h ↦ (show f = fun y ↦ a⁻¹ • (a • f y) from
    funext fun y ↦ (inv_smul_smul₀ ha (f y)).symm) ▸ contDiffAt_const.smul h,
   fun h ↦ contDiffAt_const.smul h⟩

private lemma partialDeriv_smul_comp_smul {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (a L : ℝ) (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y ↦ a • f (L • y)) x =
      (a * L) • partialDeriv i f (L • x) := by
  simp only [partialDeriv_apply, fderiv_const_smul_comp_smul, smul_apply]

/-- Spatial dilation scaling for coordinate partial derivatives. -/
theorem partialDeriv_comp_smul {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ) (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y ↦ f (L • y)) x =
      L • partialDeriv i f (L • x) := by
  simpa only [one_smul, one_mul] using partialDeriv_smul_comp_smul 1 L i f x

private lemma spatialGrad_const_mul_comp_smul {d : ℕ} (a L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (fun y ↦ a * f (L • y)) x =
      (a * L) • spatialGrad f (L • x) := by
  ext i; simp only [spatialGrad_apply, PiLp.smul_apply]
  exact partialDeriv_smul_comp_smul a L i f x

/-- Spatial dilation scaling for the spatial gradient. -/
theorem spatialGrad_comp_smul {d : ℕ} (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (fun y ↦ f (L • y)) x = L • spatialGrad f (L • x) := by
  simpa only [one_mul] using spatialGrad_const_mul_comp_smul 1 L f x

private lemma spatialDiv_smul_comp_smul {d : ℕ} (a L : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun y ↦ a • v (L • y)) x =
      (a * L) * spatialDiv v (L • x) := by
  simp only [spatialDiv_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ partialDeriv_smul_comp_smul a L i (fun z ↦ v z i) x

/-- Spatial dilation scaling for the spatial divergence. -/
theorem spatialDiv_comp_smul {d : ℕ} (L : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun y ↦ v (L • y)) x = L * spatialDiv v (L • x) := by
  simpa only [one_smul, one_mul] using spatialDiv_smul_comp_smul 1 L v x

/-- Spatial dilation scaling for the Laplacian. -/
theorem laplacian_comp_smul {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y ↦ f (L • y)) x = L ^ 2 • Δ f (L • x) :=
  congrFun (TauCeti.laplacian_comp_smul_right L f) x

private lemma symmGrad_smul_comp_smul {d : ℕ} (b L : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    symmGrad (fun y ↦ b • v (L • y)) x =
      (b * L) • symmGrad v (L • x) := by
  ext i j
  simp only [symmGrad_apply, Matrix.smul_apply, smul_eq_mul]
  change (1 / 2 : ℝ) * (partialDeriv j (fun y ↦ b • (fun z ↦ v z i) (L • y)) x +
      partialDeriv i (fun y ↦ b • (fun z ↦ v z j) (L • y)) x) = _
  rw [partialDeriv_smul_comp_smul b L j (fun z ↦ v z i) x,
    partialDeriv_smul_comp_smul b L i (fun z ↦ v z j) x]; simp only [smul_eq_mul]; ring

/-- Spatial dilation scaling for the symmetric gradient `symmGrad`. -/
theorem symmGrad_comp_smul {d : ℕ} (L : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    symmGrad (fun y ↦ v (L • y)) x = L • symmGrad v (L • x) := by
  simpa only [one_smul, one_mul] using symmGrad_smul_comp_smul 1 L v x

private lemma newtonViscousStress_const_mul_smul_comp {d : ℕ} (a b L : ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    newtonViscousStress (a * μ (L • x)) 0
        (gradMatrix (fun y ↦ b • v (L • y)) x) =
      (a * b * L) • newtonViscousStress (μ (L • x)) 0
        (gradMatrix v (L • x)) := by
  ext i j
  simp only [newtonViscousStress_gradMatrix_apply, symmGrad_smul_comp_smul,
    spatialDiv_smul_comp_smul, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Spatial dilation scaling for `newtonViscousStress`. -/
theorem newtonViscousStress_comp_smul {d : ℕ} (L : ℝ) (μ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    newtonViscousStress (μ (L • x)) 0
        (gradMatrix (fun y ↦ v (L • y)) x) =
      L • newtonViscousStress (μ (L • x)) 0 (gradMatrix v (L • x)) := by
  simpa only [one_mul, one_smul] using newtonViscousStress_const_mul_smul_comp 1 1 L μ v x

private lemma divMatrix_smul_comp_smul {d : ℕ} (a L : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    divMatrix (fun y ↦ a • σ (L • y)) x =
      (a * L) • divMatrix σ (L • x) := by
  ext i; simp only [divMatrix_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ partialDeriv_smul_comp_smul a L j (fun z ↦ σ z i j) x

/-- Spatial dilation scaling for matrix divergence `divMatrix`. -/
theorem divMatrix_comp_smul {d : ℕ} (L : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    divMatrix (fun y ↦ σ (L • y)) x = L • divMatrix σ (L • x) := by
  simpa only [one_smul, one_mul] using divMatrix_smul_comp_smul 1 L σ x

private lemma divOuterProd_smul_comp_smul {d : ℕ} (a b L : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    divOuterProd (fun y ↦ a • u (L • y)) (fun y ↦ b • v (L • y)) x =
      (a * b * L) • divOuterProd u v (L • x) := by
  ext i
  have hfn : ∀ j, (fun y ↦ (a • u (L • y)) i * (b • v (L • y)) j) =
      fun y ↦ (a * b) • (fun z ↦ u z i * v z j) (L • y) := fun j ↦
    funext fun y ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [divOuterProd_apply, PiLp.smul_apply, divOuterProd_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hfn j, partialDeriv_smul_comp_smul (a * b) L j (fun z ↦ u z i * v z j) x]; rfl

/-- Spatial dilation scaling for conservative outer-product convection `divOuterProd`. -/
theorem divOuterProd_comp_smul {d : ℕ} (L : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    divOuterProd (fun y ↦ u (L • y)) (fun y ↦ v (L • y)) x =
      L • divOuterProd u v (L • x) := by
  simpa only [one_smul, one_mul] using divOuterProd_smul_comp_smul 1 1 L u v x

/-- Spatial dilation scaling for the Korteweg capillary tensor `capillaryTensor`. -/
theorem capillaryTensor_comp_smul {d : ℕ} (L : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    capillaryTensor (fun y ↦ u (L • y)) x = L ^ 2 • capillaryTensor u (L • x) := by
  ext i j; simp only [capillaryTensor_apply, spatialGrad_comp_smul, PiLp.smul_apply, smul_eq_mul,
    Matrix.smul_apply]; ring

/-- Spatial dilation scaling for `TauCeti.Manifold.normalDeriv`. -/
theorem normalDeriv_comp_smul {d : ℕ} (L : ℝ)
    (N : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Manifold.normalDeriv (fun y ↦ N (L • y)) (fun y ↦ f (L • y)) x =
      L * TauCeti.Manifold.normalDeriv N f (L • x) := by
  simp only [TauCeti.Manifold.normalDeriv_eq_inner_gradient, ← spatialGrad_eq_gradient,
    spatialGrad_comp_smul, real_inner_smul_left]

private lemma tangentialNormalDeriv_smul_comp_smul {d : ℕ} (a L : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n x : EuclideanSpace ℝ (Fin d)) :
    tangentialNormalDeriv (fun y ↦ a • v (L • y)) n x =
      (a * L) • tangentialNormalDeriv v n (L • x) := by
  simp only [tangentialNormalDeriv_def]
  rw [show (fun y ↦ tangentialVel n (a • v (L • y))) =
      fun y ↦ a • (fun z ↦ tangentialVel n (v z)) (L • y) from
    funext fun y ↦ tangentialVel_smul n a (v (L • y)),
    fderiv_const_smul_comp_smul a L (fun z ↦ tangentialVel n (v z)) x, smul_apply]

/-- Spatial dilation scaling for the tangential normal derivative `tangentialNormalDeriv`. -/
theorem tangentialNormalDeriv_comp_smul {d : ℕ} (L : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n x : EuclideanSpace ℝ (Fin d)) :
    tangentialNormalDeriv (fun y ↦ v (L • y)) n x = L • tangentialNormalDeriv v n (L • x) := by
  simpa only [one_smul, one_mul] using tangentialNormalDeriv_smul_comp_smul 1 L v n x

end ScalingCalculus

/-! ### 3. Non-Dimensionalized Diffuse-Interface PDEs (Eqs. 11–14) -/
section NonDimPDEs
variable {d : ℕ}

/-- Non-dimensionalized mass conservation equation `\partial_t \rho + \nabla \cdot (\rho v) = 0`.
-/
def IsNonDimMassEq (R : ℝ) (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ dimlessLinearProp R (u s x)) t ∧
    DifferentiableAt ℝ (fun y ↦ dimlessLinearProp R (u t y) • v t y) x ∧
    deriv (fun s ↦ dimlessLinearProp R (u s x)) t +
      spatialDiv (fun y ↦ dimlessLinearProp R (u t y) • v t y) x = 0
@[simp, grind =] theorem isNonDimMassEq_iff {R : ℝ} {I : Set ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsNonDimMassEq R I Ω u v ↔ ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun s ↦ dimlessLinearProp R (u s x)) t ∧
      DifferentiableAt ℝ (fun y ↦ dimlessLinearProp R (u t y) • v t y) x ∧
      deriv (fun s ↦ dimlessLinearProp R (u s x)) t +
        spatialDiv (fun y ↦ dimlessLinearProp R (u t y) • v t y) x = 0 := Iff.rfl

/-- Non-dimensionalized diffuse-interface momentum equation on `I × Ω` with capillary stress
prefactor `eps / (re * ca) * (3 * xiBar / 2)` (repairing the omitted `1 / Re` factor). -/
def IsNonDimMomentumEq (R M eu re fr ca eps xiBar : ℝ) (zDir : EuclideanSpace ℝ (Fin d))
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    ContDiffAt ℝ 2 (u t) x ∧ ContDiffAt ℝ 2 (v t) x ∧ DifferentiableAt ℝ (p t) x ∧
    DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (fun s ↦ v s x) t ∧
    deriv (fun s ↦ dimlessLinearProp R (u s x) • v s x) t +
      divOuterProd (fun y ↦ dimlessLinearProp R (u t y) • v t y) (v t) x =
      -(eu • spatialGrad (p t) x) + re⁻¹ • divMatrix
        (fun y ↦ newtonViscousStress (dimlessLinearProp M (u t y)) 0
          (gradMatrix (v t) y)) x -
        (fr ^ (-2 : ℤ) * dimlessLinearProp R (u t x)) • zDir -
        ((eps / (re * ca)) * ((3 / 2 : ℝ) * xiBar)) •
          divMatrix (capillaryTensor (u t)) x
@[simp, grind =] theorem isNonDimMomentumEq_iff {R M eu re fr ca eps xiBar : ℝ}
    {zDir : EuclideanSpace ℝ (Fin d)} {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsNonDimMomentumEq R M eu re fr ca eps xiBar zDir I Ω u v p ↔ ∀ t ∈ I, ∀ x ∈ Ω,
      ContDiffAt ℝ 2 (u t) x ∧ ContDiffAt ℝ 2 (v t) x ∧ DifferentiableAt ℝ (p t) x ∧
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (fun s ↦ v s x) t ∧
      deriv (fun s ↦ dimlessLinearProp R (u s x) • v s x) t +
        divOuterProd (fun y ↦ dimlessLinearProp R (u t y) • v t y) (v t) x =
        -(eu • spatialGrad (p t) x) + re⁻¹ • divMatrix
          (fun y ↦ newtonViscousStress (dimlessLinearProp M (u t y)) 0
            (gradMatrix (v t) y)) x -
          (fr ^ (-2 : ℤ) * dimlessLinearProp R (u t x)) • zDir -
          ((eps / (re * ca)) * ((3 / 2 : ℝ) * xiBar)) •
            divMatrix (capillaryTensor (u t)) x := Iff.rfl

/-- Non-dimensionalized Navier-slip boundary condition `v = -ε λ̄ ∂_n v_t` on `Γ`. -/
def IsNonDimSlipBC (eps slipBar : ℝ) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x ∈ Γ, DifferentiableAt ℝ v x ∧ v x = -((eps * slipBar) • tangentialNormalDeriv v (n x) x)
@[simp, grind =] theorem isNonDimSlipBC_iff {eps slipBar : ℝ}
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {n v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsNonDimSlipBC eps slipBar Γ n v ↔ ∀ x ∈ Γ, DifferentiableAt ℝ v x ∧
      v x = -((eps * slipBar) • tangentialNormalDeriv v (n x) x) := Iff.rfl

/-- Non-dimensionalized advective Allen–Cahn phase-field equation
`∂_t u - S ε ξ̄ Δ u + ∇·(u v) = -S ε⁻¹ ξ̄⁻¹ P'(u)` on `I × Ω`. -/
def IsNonDimAllenCahnEq (sNum eps xiBar : ℝ) (I : Set ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    ContDiffAt ℝ 2 (u t) x ∧ DifferentiableAt ℝ (v t) x ∧ DifferentiableAt ℝ (fun s ↦ u s x) t ∧
    deriv (fun s ↦ u s x) t - (sNum * eps * xiBar) * Δ (u t) x +
      spatialDiv (fun y ↦ u t y • v t y) x =
      -(sNum * eps⁻¹ * xiBar⁻¹) * doubleWellDeriv (u t x)
@[simp, grind =] theorem isNonDimAllenCahnEq_iff {sNum eps xiBar : ℝ} {I : Set ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsNonDimAllenCahnEq sNum eps xiBar I Ω u v ↔ ∀ t ∈ I, ∀ x ∈ Ω,
      ContDiffAt ℝ 2 (u t) x ∧ DifferentiableAt ℝ (v t) x ∧
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧
      deriv (fun s ↦ u s x) t - (sNum * eps * xiBar) * Δ (u t) x +
        spatialDiv (fun y ↦ u t y • v t y) x =
        -(sNum * eps⁻¹ * xiBar⁻¹) * doubleWellDeriv (u t x) := Iff.rfl

/-- Non-dimensionalized contact-angle Neumann boundary condition
`∂_n u = -ε⁻¹ ξ̄⁻¹ cos(θ_eq) √(2 P(u))` on `Γ`. -/
def IsNonDimContactAngleBC (eps xiBar thetaEq : ℝ) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x ∈ Γ, DifferentiableAt ℝ u x ∧
    TauCeti.Manifold.normalDeriv n u x =
      -eps⁻¹ * xiBar⁻¹ * Real.cos thetaEq * Real.sqrt (2 * doubleWell (u x))
@[simp, grind =] theorem isNonDimContactAngleBC_iff {eps xiBar thetaEq : ℝ}
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsNonDimContactAngleBC eps xiBar thetaEq Γ n u ↔ ∀ x ∈ Γ, DifferentiableAt ℝ u x ∧
      TauCeti.Manifold.normalDeriv n u x =
        -eps⁻¹ * xiBar⁻¹ * Real.cos thetaEq * Real.sqrt (2 * doubleWell (u x)) := Iff.rfl

/-- Full non-dimensionalized diffuse-interface solution predicate bundling `0 ≤ u ≤ 1`, mass
conservation, momentum balance, advective Allen–Cahn, Navier-slip velocity BC, and contact-angle
phase-field BC. Parameters follow `(R, M, Eu, Re, Ca, Fr, ε, ξ̄, λ̄, S, θ_eq)`. -/
def IsNonDimDiffuseSol (R M eu re ca fr eps xiBar slipBar sNum thetaEq : ℝ)
    (zDir : EuclideanSpace ℝ (Fin d)) (I : Set ℝ) (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ Ω, 0 ≤ u t x ∧ u t x ≤ 1) ∧ IsNonDimMassEq R I Ω u v ∧
  IsNonDimMomentumEq R M eu re fr ca eps xiBar zDir I Ω u v p ∧
  IsNonDimAllenCahnEq sNum eps xiBar I Ω u v ∧
  (∀ t ∈ I, IsNonDimSlipBC eps slipBar Γ n (v t)) ∧
  (∀ t ∈ I, IsNonDimContactAngleBC eps xiBar thetaEq Γ n (u t))
@[simp, grind =] theorem isNonDimDiffuseSol_iff
    {R M eu re ca fr eps xiBar slipBar sNum thetaEq : ℝ}
    {zDir : EuclideanSpace ℝ (Fin d)} {I : Set ℝ} {Ω Γ : Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsNonDimDiffuseSol R M eu re ca fr eps xiBar slipBar sNum thetaEq zDir I Ω Γ n u v p ↔
      (∀ t ∈ I, ∀ x ∈ Ω, 0 ≤ u t x ∧ u t x ≤ 1) ∧ IsNonDimMassEq R I Ω u v ∧
      IsNonDimMomentumEq R M eu re fr ca eps xiBar zDir I Ω u v p ∧
      IsNonDimAllenCahnEq sNum eps xiBar I Ω u v ∧
      (∀ t ∈ I, IsNonDimSlipBC eps slipBar Γ n (v t)) ∧
      (∀ t ∈ I, IsNonDimContactAngleBC eps xiBar thetaEq Γ n (u t)) := Iff.rfl

end NonDimPDEs

/-! ### 4. Equivalence with the Dimensional Model and Hydrostatic Witness -/
section EquivalenceAndWitness

private lemma preimage_mul_smul_iff {d : ℕ} {tHat L : ℝ} (htHat : tHat ≠ 0) (hL : L ≠ 0)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (P₁ P₂ : ℝ → EuclideanSpace ℝ (Fin d) → Prop)
    (hpt : ∀ t x, P₁ t x ↔ P₂ (tHat * t) (L • x)) :
    (∀ t ∈ (fun t ↦ tHat * t) ⁻¹' I, ∀ x ∈ (fun x ↦ L • x) ⁻¹' Ω, P₁ t x) ↔
      ∀ τ ∈ I, ∀ z ∈ Ω, P₂ τ z := by
  refine ⟨fun h τ hτ z hz ↦ ?_, fun h t ht x hx ↦ (hpt t x).mpr (h (tHat * t) ht (L • x) hx)⟩
  simpa only [mul_inv_cancel_left₀ htHat, smul_inv_smul₀ hL] using (hpt (tHat⁻¹ * τ) (L⁻¹ • z)).mp
    (h (tHat⁻¹ * τ) (by simpa [mul_inv_cancel_left₀ htHat] using hτ)
      (L⁻¹ • z) (by simpa [smul_inv_smul₀ hL] using hz))

private lemma dimless_density_fac {d : ℕ} {P : FluidProperties d} (hρ₂ : P.ρ₂ ≠ 0) (r : ℝ) :
    dimlessLinearProp P.densityRatio r = P.ρ₂⁻¹ * phaseDensity P.ρ₁ P.ρ₂ r := by
  rw [FluidProperties.densityRatio_def, phaseDensity_eq_mul_dimlessLinearProp hρ₂,
    inv_mul_cancel_left₀ hρ₂]

private lemma dimless_viscosity_fac {d : ℕ} {P : FluidProperties d} (hμ₂ : P.μ₂ ≠ 0) (r : ℝ) :
    dimlessLinearProp P.viscosityRatio r = P.μ₂⁻¹ * phaseViscosity P.μ₁ P.μ₂ r := by
  rw [FluidProperties.viscosityRatio_def, phaseViscosity_eq_mul_dimlessLinearProp hμ₂,
    inv_mul_cancel_left₀ hμ₂]

private lemma isNonDimMassEq_iff_dim {d : ℕ} {P : FluidProperties d} (hP : P.IsPositive)
    {L vRef : ℝ} (hL : 0 < L) (hvRef : 0 < vRef) (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsNonDimMassEq P.densityRatio ((fun t ↦ (L / vRef) * t) ⁻¹' I) ((fun x ↦ L • x) ⁻¹' Ω)
      (rescaleScalarField 1 L (L / vRef) u) (rescaleVectorField vRef⁻¹ L (L / vRef) v) ↔
      IsDiffuseMassEq P I Ω u v := by
  have hρ₂ := hP.ρ₂_pos.ne'; have htHat : L / vRef ≠ 0 := div_ne_zero hL.ne' hvRef.ne'
  rw [isNonDimMassEq_iff, isDiffuseMassEq_iff]
  refine preimage_mul_smul_iff htHat hL.ne' I Ω _ _ fun t x ↦ ?_
  let tHat := L / vRef; let ρf := fun τ w ↦ phaseDensity P.ρ₁ P.ρ₂ (u τ w)
  let jf := fun τ w ↦ ρf τ w • v τ w
  have htd : (fun s ↦ dimlessLinearProp P.densityRatio (rescaleScalarField 1 L tHat u s x)) =
      fun s ↦ P.ρ₂⁻¹ * ρf (tHat * s) (L • x) := funext fun s ↦ by simp [ρf, dimless_density_fac hρ₂]
  have hjf : (fun y ↦ dimlessLinearProp P.densityRatio (rescaleScalarField 1 L tHat u t y) •
        rescaleVectorField vRef⁻¹ L tHat v t y) =
      fun y ↦ (P.ρ₂⁻¹ * vRef⁻¹) • jf (tHat * t) (L • y) := funext fun y ↦ by
    simp only [rescaleScalarField_apply, rescaleVectorField_apply, one_mul,
      dimless_density_fac hρ₂, jf, ρf]
    rw [smul_smul, smul_smul]; ring_nf
  rw [htd, hjf, show DifferentiableAt ℝ (fun s ↦ P.ρ₂⁻¹ * ρf (tHat * s) (L • x)) t ↔
        DifferentiableAt ℝ (fun τ ↦ ρf τ (L • x)) (tHat * t) from by
      simpa only [smul_eq_mul] using differentiableAt_const_smul_comp_mul_iff (inv_ne_zero hρ₂)
        htHat (fun τ ↦ ρf τ (L • x)) t,
    (differentiableAt_const_smul_iff_local (mul_ne_zero (inv_ne_zero hρ₂) (inv_ne_zero hvRef.ne'))
      _ x).trans (differentiableAt_comp_smul_iff hL.ne' (jf (tHat * t)) x),
    show deriv (fun s ↦ P.ρ₂⁻¹ * ρf (tHat * s) (L • x)) t =
        (P.ρ₂⁻¹ * tHat) * deriv (fun τ ↦ ρf τ (L • x)) (tHat * t) from by
      simpa only [smul_eq_mul] using
        deriv_const_smul_comp_mul P.ρ₂⁻¹ tHat (fun τ ↦ ρf τ (L • x)) t,
    spatialDiv_smul_comp_smul (P.ρ₂⁻¹ * vRef⁻¹) L (jf (tHat * t)) x,
    show (P.ρ₂⁻¹ * vRef⁻¹ * L) = P.ρ₂⁻¹ * tHat by simp only [tHat]; ring,
    ← mul_add, mul_eq_zero]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h ↦ h.resolve_left (mul_ne_zero (inv_ne_zero hρ₂) htHat), Or.inr⟩)

private lemma isNonDimMomentumEq_iff_dim {d : ℕ} {P : FluidProperties d} (hP : P.IsPositive)
    (hγ : 0 < P.γ) {L ell vRef pRef gRef : ℝ} (hL : 0 < L) (hell : 0 < ell)
    (hvRef : 0 < vRef) (hpRef : 0 < pRef) (hgRef : 0 < gRef)
    {zDir : EuclideanSpace ℝ (Fin d)} (hg : P.g = (-gRef) • zDir)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsNonDimMomentumEq P.densityRatio P.viscosityRatio
      (eulerNumber pRef P.ρ₂ vRef) (reynoldsNumber P.ρ₂ P.μ₂ vRef L)
      (froudeNumber vRef gRef L) (capillaryNumber vRef P.μ₂ P.γ)
      (scaleRatio L ell) (P.ξ / ell) zDir ((fun t ↦ (L / vRef) * t) ⁻¹' I)
      ((fun x ↦ L • x) ⁻¹' Ω) (rescaleScalarField 1 L (L / vRef) u)
      (rescaleVectorField vRef⁻¹ L (L / vRef) v) (rescaleScalarField pRef⁻¹ L (L / vRef) p) ↔
      IsDiffuseMomentumEq P I Ω u v p := by
  have hρ₂ := hP.ρ₂_pos.ne'; have hμ₂ := hP.μ₂_pos.ne'
  have htHat : L / vRef ≠ 0 := div_ne_zero hL.ne' hvRef.ne'
  have hcMom : L / (P.ρ₂ * vRef ^ 2) ≠ 0 :=
    (div_pos hL (mul_pos hP.ρ₂_pos (sq_pos_of_pos hvRef))).ne'
  rw [isNonDimMomentumEq_iff, isDiffuseMomentumEq_iff]
  refine preimage_mul_smul_iff htHat hL.ne' I Ω _ _ fun t x ↦ ?_
  set tHat := L / vRef; set ubar := rescaleScalarField 1 L tHat u
  set vbar := rescaleVectorField vRef⁻¹ L tHat v; set pbar := rescaleScalarField pRef⁻¹ L tHat p
  let ρf := fun τ w ↦ phaseDensity P.ρ₁ P.ρ₂ (u τ w)
  let μf := fun τ w ↦ phaseViscosity P.μ₁ P.μ₂ (u τ w)
  let cMom := L / (P.ρ₂ * vRef ^ 2)
  have hcd_u : ContDiffAt ℝ 2 (ubar t) x ↔ ContDiffAt ℝ 2 (u (tHat * t)) (L • x) := by
    simpa only [ubar, rescaleScalarField_def, one_mul] using
      contDiffAt_comp_smul_iff (n := 2) hL.ne' (u (tHat * t)) x
  have hcd_v : ContDiffAt ℝ 2 (vbar t) x ↔ ContDiffAt ℝ 2 (v (tHat * t)) (L • x) := by
    simpa only [vbar, rescaleVectorField_def] using
      (contDiffAt_const_smul_iff_local (inv_ne_zero hvRef.ne') _ x).trans
        (contDiffAt_comp_smul_iff (n := 2) hL.ne' (v (tHat * t)) x)
  have hd_p : DifferentiableAt ℝ (pbar t) x ↔ DifferentiableAt ℝ (p (tHat * t)) (L • x) := by
    rw [show pbar t = fun y ↦ pRef⁻¹ • p (tHat * t) (L • y) from
      funext fun y ↦ by simp [pbar, smul_eq_mul]]
    exact (differentiableAt_const_smul_iff_local (inv_ne_zero hpRef.ne') _ x).trans
      (differentiableAt_comp_smul_iff hL.ne' (p (tHat * t)) x)
  have hmom_t : deriv (fun s ↦ dimlessLinearProp P.densityRatio (ubar s x) • vbar s x) t =
      cMom • deriv (fun τ ↦ ρf τ (L • x) • v τ (L • x)) (tHat * t) := by
    rw [show (fun s ↦ dimlessLinearProp P.densityRatio (ubar s x) • vbar s x) =
        fun s ↦ (P.ρ₂⁻¹ * vRef⁻¹) • (ρf (tHat * s) (L • x) • v (tHat * s) (L • x)) from
      funext fun s ↦ by
        simp only [ubar, vbar, rescaleScalarField_apply, rescaleVectorField_apply, one_mul,
          dimless_density_fac hρ₂, ρf]; rw [smul_smul, smul_smul]; ring_nf,
      deriv_const_smul_comp_mul (P.ρ₂⁻¹ * vRef⁻¹) tHat (fun τ ↦ ρf τ (L • x) • v τ (L • x)) t]
    congr 1; simp only [cMom, tHat]; field_simp
  have hmom_conv : divOuterProd
        (fun y ↦ dimlessLinearProp P.densityRatio (ubar t y) • vbar t y) (vbar t) x =
      cMom • divOuterProd (fun w ↦ ρf (tHat * t) w • v (tHat * t) w)
        (v (tHat * t)) (L • x) := by
    rw [show (fun y ↦ dimlessLinearProp P.densityRatio (ubar t y) • vbar t y) =
        fun y ↦ (P.ρ₂⁻¹ * vRef⁻¹) • (ρf (tHat * t) (L • y) • v (tHat * t) (L • y)) from
      funext fun y ↦ by
        simp only [ubar, vbar, rescaleScalarField_apply, rescaleVectorField_apply, one_mul,
          dimless_density_fac hρ₂, ρf]; rw [smul_smul, smul_smul]; ring_nf,
      show vbar t = fun y ↦ vRef⁻¹ • v (tHat * t) (L • y) from rfl,
      divOuterProd_smul_comp_smul (P.ρ₂⁻¹ * vRef⁻¹) vRef⁻¹ L
        (fun w ↦ ρf (tHat * t) w • v (tHat * t) w) (v (tHat * t)) x]
    congr 1; simp only [cMom]; field_simp
  have hmom_p : -(eulerNumber pRef P.ρ₂ vRef • spatialGrad (pbar t) x) =
      cMom • (-spatialGrad (p (tHat * t)) (L • x)) := by
    rw [show pbar t = fun y ↦ pRef⁻¹ * p (tHat * t) (L • y) from rfl,
      spatialGrad_const_mul_comp_smul pRef⁻¹ L (p (tHat * t)) x, smul_smul, smul_neg,
      eulerNumber_def]
    congr 2; simp only [cMom]; field_simp
  have hmom_visc : (reynoldsNumber P.ρ₂ P.μ₂ vRef L)⁻¹ • divMatrix
        (fun y ↦ newtonViscousStress (dimlessLinearProp P.viscosityRatio (ubar t y))
          0 (gradMatrix (vbar t) y)) x =
      cMom • divMatrix (fun w ↦ newtonViscousStress (μf (tHat * t) w)
        0 (gradMatrix (v (tHat * t)) w)) (L • x) := by
    have hvf : (fun y ↦ newtonViscousStress
          (dimlessLinearProp P.viscosityRatio (ubar t y)) 0 (gradMatrix (vbar t) y)) =
        fun y ↦ (P.μ₂⁻¹ * vRef⁻¹ * L) • newtonViscousStress (μf (tHat * t) (L • y))
          0 (gradMatrix (v (tHat * t)) (L • y)) :=
      funext fun y ↦ by
        rw [show dimlessLinearProp P.viscosityRatio (ubar t y) =
            P.μ₂⁻¹ * μf (tHat * t) (L • y) by
          simp only [ubar, rescaleScalarField_apply, one_mul, dimless_viscosity_fac hμ₂, μf],
          show vbar t = fun z ↦ vRef⁻¹ • v (tHat * t) (L • z) from rfl]
        exact newtonViscousStress_const_mul_smul_comp P.μ₂⁻¹ vRef⁻¹ L (μf (tHat * t))
          (v (tHat * t)) y
    rw [hvf, divMatrix_smul_comp_smul (P.μ₂⁻¹ * vRef⁻¹ * L) L
        (fun w ↦ newtonViscousStress (μf (tHat * t) w) 0
          (gradMatrix (v (tHat * t)) w)) x, smul_smul, reynoldsNumber_def]
    congr 1; simp only [cMom]; field_simp
  have hmom_g : -(((froudeNumber vRef gRef L) ^ (-2 : ℤ) *
        dimlessLinearProp P.densityRatio (ubar t x)) • zDir) =
      cMom • (ρf (tHat * t) (L • x) • P.g) := by
    have hfr : (froudeNumber vRef gRef L) ^ (-2 : ℤ) = (gRef * L) / vRef ^ 2 := by
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast,
        froudeNumber_sq vRef hgRef hL, inv_div]
    rw [hg, smul_smul, smul_smul, ← neg_smul, hfr,
      show ubar t x = u (tHat * t) (L • x) by simp [ubar], dimless_density_fac hρ₂]
    congr 1; simp only [cMom, ρf]; field_simp
  have hmom_cap : -(((scaleRatio L ell / (reynoldsNumber P.ρ₂ P.μ₂ vRef L *
        capillaryNumber vRef P.μ₂ P.γ)) * ((3 / 2 : ℝ) * (P.ξ / ell))) •
          divMatrix (capillaryTensor (ubar t)) x) =
      cMom • (-(((3 / 2 : ℝ) * P.ξ * P.γ) •
        divMatrix (capillaryTensor (u (tHat * t))) (L • x))) := by
    have hcf : capillaryTensor (ubar t) =
        fun y ↦ L ^ 2 • capillaryTensor (u (tHat * t)) (L • y) := funext fun y ↦ by
      rw [show ubar t = fun z ↦ u (tHat * t) (L • z) from funext fun z ↦ by simp [ubar],
        capillaryTensor_comp_smul]
    rw [hcf, divMatrix_smul_comp_smul (L ^ 2) L (capillaryTensor (u (tHat * t))) x, smul_smul,
      smul_neg, smul_smul, scaleRatio_def, reynoldsNumber_def, capillaryNumber_def]
    congr 2; have hγne := hγ.ne'; have hell_ne := hell.ne'; simp only [cMom]; field_simp
  rw [differentiableAt_rescaleScalarField_time_iff one_ne_zero htHat u t x,
    differentiableAt_rescaleVectorField_time_iff (inv_ne_zero hvRef.ne') htHat v t x,
    hcd_u, hcd_v, hd_p]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr Iff.rfl ?_))))
  rw [hmom_t, hmom_conv, ← smul_add, sub_eq_add_neg, sub_eq_add_neg, hmom_p, hmom_visc,
    hmom_g, hmom_cap, ← smul_add, ← smul_add, ← smul_add, smul_right_inj hcMom, sub_eq_add_neg]

private lemma isNonDimAllenCahnEq_iff_dim {d : ℕ} {P : FluidProperties d} (hP : P.IsPositive)
    {L ell vRef : ℝ} (hL : 0 < L) (hell : 0 < ell) (hvRef : 0 < vRef)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsNonDimAllenCahnEq (pecletPhaseNumber P.σ vRef) (scaleRatio L ell) (P.ξ / ell)
      ((fun t ↦ (L / vRef) * t) ⁻¹' I) ((fun x ↦ L • x) ⁻¹' Ω)
      (rescaleScalarField 1 L (L / vRef) u) (rescaleVectorField vRef⁻¹ L (L / vRef) v) ↔
      IsAdvectiveAllenCahnEq P I Ω u v := by
  have htHat : L / vRef ≠ 0 := div_ne_zero hL.ne' hvRef.ne'
  rw [isNonDimAllenCahnEq_iff, isAdvectiveAllenCahnEq_iff]
  refine preimage_mul_smul_iff htHat hL.ne' I Ω _ _ fun t x ↦ ?_
  set tHat := L / vRef
  set ubar := rescaleScalarField 1 L tHat u; set vbar := rescaleVectorField vRef⁻¹ L tHat v
  have hdt : deriv (fun s ↦ ubar s x) t = tHat * deriv (fun τ ↦ u τ (L • x)) (tHat * t) := by
    rw [deriv_rescaleScalarField_time, one_mul]
  have hdiv : spatialDiv (fun y ↦ ubar t y • vbar t y) x =
      tHat * spatialDiv (fun w ↦ u (tHat * t) w • v (tHat * t) w) (L • x) := by
    rw [show (fun y ↦ ubar t y • vbar t y) =
        fun y ↦ vRef⁻¹ • (u (tHat * t) (L • y) • v (tHat * t) (L • y)) from funext fun y ↦ by
      simp only [ubar, vbar, rescaleScalarField_apply, rescaleVectorField_apply, one_mul]
      rw [smul_comm],
      spatialDiv_smul_comp_smul vRef⁻¹ L (fun w ↦ u (tHat * t) w • v (tHat * t) w) x]
    simp only [tHat]; ring
  have hlap : (pecletPhaseNumber P.σ vRef * scaleRatio L ell * (P.ξ / ell)) * Δ (ubar t) x =
      tHat * ((P.σ * P.ξ) * Δ (u (tHat * t)) (L • x)) := by
    rw [show ubar t = fun z ↦ u (tHat * t) (L • z) from funext fun z ↦ by simp [ubar],
      laplacian_comp_smul, smul_eq_mul, pecletPhaseNumber_def, scaleRatio_def]
    have hell_ne := hell.ne'; simp only [tHat]; field_simp
  have hpot : -(pecletPhaseNumber P.σ vRef * (scaleRatio L ell)⁻¹ * (P.ξ / ell)⁻¹) *
        doubleWellDeriv (ubar t x) =
      tHat * ((P.σ * P.ξ) * -(P.ξ ^ (-2 : ℤ) * doubleWellDeriv (u (tHat * t) (L • x)))) := by
    rw [show ubar t x = u (tHat * t) (L • x) by simp [ubar], pecletPhaseNumber_def,
      scaleRatio_def, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
    have hξ_ne := hP.ξ_pos.ne'; have hell_ne := hell.ne'; simp only [tHat]; field_simp
  rw [show ContDiffAt ℝ 2 (ubar t) x ↔ ContDiffAt ℝ 2 (u (tHat * t)) (L • x) from by
      simpa only [ubar, rescaleScalarField_def, one_mul] using
        contDiffAt_comp_smul_iff (n := 2) hL.ne' (u (tHat * t)) x,
    show DifferentiableAt ℝ (vbar t) x ↔ DifferentiableAt ℝ (v (tHat * t)) (L • x) from by
      simpa only [vbar, rescaleVectorField_def] using
        (differentiableAt_const_smul_iff_local (inv_ne_zero hvRef.ne') _ x).trans
          (differentiableAt_comp_smul_iff hL.ne' (v (tHat * t)) x),
    differentiableAt_rescaleScalarField_time_iff one_ne_zero htHat u t x]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun heq ↦ mul_left_cancel₀ htHat ?_, fun heq ↦ ?_⟩))
  · have h2 := hpot; rw [mul_neg] at h2; linarith [hdt, hdiv, hlap, h2, heq]
  · have h1 := congrArg (tHat * ·) heq; have h2 := hpot; rw [mul_neg] at h2
    linarith [hdt, hdiv, hlap, h2, h1]

private lemma isNonDimSlipBC_iff_dim {d : ℕ} {P : FluidProperties d}
    {L ell vRef : ℝ} (hL : 0 < L) (hell : 0 < ell) (hvRef : 0 < vRef)
    (I : Set ℝ) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (∀ t ∈ (fun t ↦ (L / vRef) * t) ⁻¹' I,
      IsNonDimSlipBC (scaleRatio L ell) (P.slip / ell) ((fun x ↦ L • x) ⁻¹' Γ)
        (fun x ↦ n (L • x)) (rescaleVectorField vRef⁻¹ L (L / vRef) v t)) ↔
      (∀ τ ∈ I, IsNavierSlipBC P.slip Γ n (v τ)) := by
  simp_rw [isNonDimSlipBC_iff, isNavierSlipBC_iff]
  refine preimage_mul_smul_iff (div_ne_zero hL.ne' hvRef.ne') hL.ne' I Γ _ _ fun t x ↦ ?_
  have hv_diff : DifferentiableAt ℝ (rescaleVectorField vRef⁻¹ L (L / vRef) v t) x ↔
      DifferentiableAt ℝ (v ((L / vRef) * t)) (L • x) :=
    (differentiableAt_const_smul_iff_local (inv_ne_zero hvRef.ne') _ x).trans
      (differentiableAt_comp_smul_iff hL.ne' (v ((L / vRef) * t)) x)
  have htan : (scaleRatio L ell * (P.slip / ell)) •
        tangentialNormalDeriv (rescaleVectorField vRef⁻¹ L (L / vRef) v t) (n (L • x)) x =
      vRef⁻¹ • (P.slip • tangentialNormalDeriv (v ((L / vRef) * t)) (n (L • x)) (L • x)) := by
    rw [rescaleVectorField_def, tangentialNormalDeriv_smul_comp_smul, smul_smul, smul_smul,
      scaleRatio_def]
    congr 1; have hell_ne := hell.ne'; field_simp
  rw [hv_diff, htan]
  refine and_congr Iff.rfl ?_
  change vRef⁻¹ • v ((L / vRef) * t) (L • x) =
      -(vRef⁻¹ • (P.slip • tangentialNormalDeriv (v ((L / vRef) * t)) (n (L • x)) (L • x))) ↔ _
  rw [← smul_neg, smul_right_inj (inv_ne_zero hvRef.ne')]

private lemma isNonDimContactAngleBC_iff_dim {d : ℕ} {P : FluidProperties d}
    {L ell vRef : ℝ} (hL : 0 < L) (hell : 0 < ell) (hvRef : 0 < vRef)
    (I : Set ℝ) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    (∀ t ∈ (fun t ↦ (L / vRef) * t) ⁻¹' I,
      IsNonDimContactAngleBC (scaleRatio L ell) (P.ξ / ell) P.thetaEq
        ((fun x ↦ L • x) ⁻¹' Γ) (fun x ↦ n (L • x)) (rescaleScalarField 1 L (L / vRef) u t)) ↔
      (∀ τ ∈ I, IsContactAngleBC P Γ n (u τ)) := by
  simp_rw [isNonDimContactAngleBC_iff, isContactAngleBC_iff]
  refine preimage_mul_smul_iff (div_ne_zero hL.ne' hvRef.ne') hL.ne' I Γ _ _ fun t x ↦ ?_
  have hrhs : -(scaleRatio L ell)⁻¹ * (P.ξ / ell)⁻¹ * Real.cos P.thetaEq *
        Real.sqrt (2 * doubleWell (rescaleScalarField 1 L (L / vRef) u t x)) =
      L * (-Real.cos P.thetaEq * P.ξ⁻¹ *
        Real.sqrt (2 * doubleWell (u ((L / vRef) * t) (L • x)))) := by
    simp only [rescaleScalarField_apply, one_mul, scaleRatio_def]; have hell_ne := hell.ne'
    field_simp
  have hu_eq : rescaleScalarField 1 L (L / vRef) u t = fun y ↦ u ((L / vRef) * t) (L • y) :=
    funext fun y ↦ by simp
  rw [hrhs, hu_eq, differentiableAt_comp_smul_iff hL.ne' (u ((L / vRef) * t)) x,
    normalDeriv_comp_smul L n (u ((L / vRef) * t)) x, mul_right_inj' hL.ne']

/-- **Exact equivalence between the dimensional and non-dimensionalized diffuse-interface models**:
under positive fluid parameters, positive surface tension, positive reference scales `(L, ell,
vRef, pRef, gRef)`, and gravity `P.g = (-gRef) • zDir`, `IsNonDimDiffuseSol` holds for the
rescaled fields on the pulled-back domain iff `IsDiffuseInterfaceSol` holds for `(u, v, p)` on
`I × Ω` with boundary `Γ`. -/
theorem isNonDimDiffuseSol_iff_isDiffuseInterfaceSol {d : ℕ} {P : FluidProperties d}
    (hP : P.IsPositive) (hγ : 0 < P.γ) {L ell vRef pRef gRef : ℝ}
    (hL : 0 < L) (hell : 0 < ell) (hvRef : 0 < vRef) (hpRef : 0 < pRef) (hgRef : 0 < gRef)
    {zDir : EuclideanSpace ℝ (Fin d)} (hg : P.g = (-gRef) • zDir)
    {I : Set ℝ} {Ω Γ : Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsNonDimDiffuseSol P.densityRatio P.viscosityRatio
        (eulerNumber pRef P.ρ₂ vRef) (reynoldsNumber P.ρ₂ P.μ₂ vRef L)
        (capillaryNumber vRef P.μ₂ P.γ) (froudeNumber vRef gRef L)
        (scaleRatio L ell) (P.ξ / ell) (P.slip / ell) (pecletPhaseNumber P.σ vRef)
        P.thetaEq zDir
        ((fun t ↦ (L / vRef) * t) ⁻¹' I) ((fun x ↦ L • x) ⁻¹' Ω) ((fun x ↦ L • x) ⁻¹' Γ)
        (fun x ↦ n (L • x))
        (rescaleScalarField 1 L (L / vRef) u)
        (rescaleVectorField vRef⁻¹ L (L / vRef) v)
        (rescaleScalarField pRef⁻¹ L (L / vRef) p) ↔
      IsDiffuseInterfaceSol P I Ω Γ n u v p := by
  rw [isNonDimDiffuseSol_iff, isDiffuseInterfaceSol_iff]
  have hbnds := preimage_mul_smul_iff (div_ne_zero hL.ne' hvRef.ne') hL.ne' I Ω
    (fun t x ↦ 0 ≤ rescaleScalarField 1 L (L / vRef) u t x ∧
      rescaleScalarField 1 L (L / vRef) u t x ≤ 1)
    (fun τ z ↦ 0 ≤ u τ z ∧ u τ z ≤ 1)
    (fun t x ↦ by simp only [rescaleScalarField_apply, one_mul])
  exact and_congr hbnds (and_congr (isNonDimMassEq_iff_dim hP hL hvRef I Ω u v)
    (and_congr (isNonDimMomentumEq_iff_dim hP hγ hL hell hvRef hpRef hgRef hg I Ω u v p)
      (and_congr (isNonDimAllenCahnEq_iff_dim hP hL hell hvRef I Ω u v)
        (and_congr (isNonDimSlipBC_iff_dim hL hell hvRef I Γ n v)
          (isNonDimContactAngleBC_iff_dim hL hell hvRef I Γ n u)))))

/-- Concrete 2D non-dimensional hydrostatic solution obtained from `hydrostaticDiffuseSol` with
`L = 2`, `ell = 1 / 5`, `vRef = 1`, `pRef = 1`, `gRef = 1`, `zDir = e₁` (`ε = 1 / 10`,
`Re = 2`, `Eu = 1`, `Ca = 1`, `Fr = 1 / √2`), carrying a non-constant rescaled pressure field. -/
theorem hydrostaticNonDimSol :
    let P := hydrostaticFluidProperties
    let zDir : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let Ωbar : Set (EuclideanSpace ℝ (Fin 2)) :=
      (fun x ↦ (2 : ℝ) • x) ⁻¹' (centerSquarePoreCell.pore ∩ interior (MeasureTheory.unitCubeIcc 2))
    let Γbar : Set (EuclideanSpace ℝ (Fin 2)) :=
      (fun x ↦ (2 : ℝ) • x) ⁻¹' centerSquarePoreCell.wall
    let pbar : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      rescaleScalarField (1 : ℝ)⁻¹ 2 (2 / 1) (fun _ x ↦ hydrostaticPressure P x)
    IsNonDimDiffuseSol P.densityRatio P.viscosityRatio
        (eulerNumber 1 P.ρ₂ 1) (reynoldsNumber P.ρ₂ P.μ₂ 1 2)
        (capillaryNumber 1 P.μ₂ P.γ) (froudeNumber 1 1 2)
        (scaleRatio 2 (1 / 5)) (P.ξ / (1 / 5)) (P.slip / (1 / 5))
        (pecletPhaseNumber P.σ 1) P.thetaEq zDir
        Set.univ Ωbar Γbar (fun x ↦ centerSquarePoreCell.normal ((2 : ℝ) • x))
        (rescaleScalarField 1 2 (2 / 1) (fun _ _ ↦ 1))
        (rescaleVectorField (1 : ℝ)⁻¹ 2 (2 / 1) (fun _ _ ↦ 0)) pbar ∧
      ∃ x ∈ Ωbar, ∃ y ∈ Ωbar, pbar 0 x ≠ pbar 0 y := by
  intro P zDir Ωbar Γbar pbar
  obtain ⟨hpos, hsol, x₁, hx₁, x₂, hx₂, hne⟩ := hydrostaticDiffuseSol
  have hγ : 0 < P.γ := by
    have h1 : hydrostaticFluidProperties.γ = 1 := rfl
    change 0 < hydrostaticFluidProperties.γ; rw [h1]; exact zero_lt_one
  have hg : P.g = (-1 : ℝ) • zDir := by
    have hg0 : P.g = EuclideanSpace.single 1 (-1) := rfl
    rw [hg0]; ext i; fin_cases i <;> simp [zDir]
  have heq := (isNonDimDiffuseSol_iff_isDiffuseInterfaceSol hpos hγ
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 5) zero_lt_one zero_lt_one
    zero_lt_one hg (I := Set.univ)
    (Ω := centerSquarePoreCell.pore ∩ interior (MeasureTheory.unitCubeIcc 2))
    (Γ := centerSquarePoreCell.wall) (n := centerSquarePoreCell.normal)
    (u := fun _ _ ↦ 1) (v := fun _ _ ↦ 0) (p := fun _ x ↦ hydrostaticPressure P x)).mpr hsol
  refine ⟨by simpa only [Set.preimage_univ] using heq, (2 : ℝ)⁻¹ • x₁, ?_, (2 : ℝ)⁻¹ • x₂, ?_, ?_⟩
  · simpa only [Ωbar, Set.mem_preimage, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] using hx₁
  · simpa only [Ωbar, Set.mem_preimage, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] using hx₂
  · simpa only [pbar, rescaleScalarField_apply, inv_one, one_mul,
      smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] using hne

end EquivalenceAndWitness

end Papers.arxiv_2306_17644
