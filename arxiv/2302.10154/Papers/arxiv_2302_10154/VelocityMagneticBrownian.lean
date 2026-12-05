module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Garbaczewski, M. Żaba, "(Nonequilibrium)
   dynamics of diffusion processes with non-conservative drifts", arXiv:2302.10154 (v5),
   https://arxiv.org/abs/2302.10154, DOI: https://doi.org/10.1007/s10955-024-03276-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10154.VectorCalculus
public import Papers.arxiv_2302_10154.FokkerPlanck
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Algebra.Order.Field

/-!
# Velocity-Space Magnetic Brownian Motion Processes

Formalizes the velocity-space magnetic Brownian motion models of `arXiv:2302.10154v5` (Section 4):
frictionless cyclotron diffusion, frictional damped cyclotron diffusion, stationary
Maxwell-Boltzmann Gaussian relaxation, unit probability normalizations, the zero-magnetism
Ornstein-Uhlenbeck limit (generator, forward/backward PDEs, and transition density), and
counterexamples to the typographical prefactor in Eq. (48) and parameter relation in Section 4.3,
under standard Lean axioms.

## Main declarations

- `gaussKernel`, `gaussKernel_pos`, `integral_gaussKernel`, `differentiableAt_gaussKernel`,
  `partialDeriv_gaussKernel`, `grad_gaussKernel`, `laplacian_gaussKernel`,
  `laplacian_const_mul_gaussKernel`, `hasDerivAt_gaussKernel`, `rpow_pi_mul_neg_three_halves`:
  unnormalized 3D Gaussian heat kernel, exact spatial integral $\pi^{3/2}$, and derivatives.
- `rotMat`, `exp_neg_smul_velMatrixFrictionless`, `exp_neg_smul_velMatrixFrictional`: planar
  rotation semigroups and matrix exponential identities for cyclotron and damped cyclotron drifts.
- `velTransitionPdfFrictionless`, `velTransitionPdfFrictional`, `velStationaryPdf`,
  `ouVelTransitionPdf`, `ouVelDiffusionGen`, `ouVelTransitionPdf_fp`, `ouVelTransitionPdf_bwd`:
  velocity-space transition probability densities, unit spatial integrals, forward/backward
  Kolmogorov PDE solutions, and asymptotic relaxation to the Maxwell-Boltzmann stationary
  Gaussian.
- `errata_eq37_ou_prefactor`, `errata_sec43_fluctuation_dissipation_typo`: counterexamples showing
  that replacing $2\pi\beta D(1 - e^{-2\beta t})$ by $2\pi\beta D t$ in Eq. (48) violates the
  zero-magnetism limit and forward Fokker-Planck PDE, and that $q/\beta^2 = \beta D$ in Section 4.3
  fails whenever $\beta \ne 1$ and $D > 0$.

## Source correspondence

- `main.tex` (`arXiv:2302.10154v5`), Section 4 (Eqs. (34)–(50)); see
  `README.md#formalization-notes` for typographical discrepancies in Section 4.3.
-/

public section

namespace Papers.arxiv_2302_10154

open MeasureTheory
open scoped Matrix.Norms.Operator

/-! ### Private Matrix and Coordinate Helpers -/

private theorem toEuclideanLin_apply_coord (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3)
    (i : Fin 3) :
    Matrix.toEuclideanLin M v i = M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2 := by
  change Matrix.mulVec M (WithLp.equiv 2 (Fin 3 → ℝ) v) i = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem differentiableAt_coord (j : Fin 3) (x : Vec3) :
    DifferentiableAt ℝ (fun z : Vec3 ↦ z j) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).differentiableAt

private theorem partialDeriv_coord (i j : Fin 3) (x : Vec3) :
    partialDeriv i (fun z : Vec3 ↦ z j) x = if i = j then 1 else 0 := by
  have hd : HasFDerivAt (fun z : Vec3 ↦ z j)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).hasFDerivAt
  rw [partialDeriv_def, hd.fderiv]
  fin_cases i <;> fin_cases j <;> simp

/-! ### Three-Dimensional Gaussian Heat Kernel API -/

/-- Unnormalized three-dimensional Gaussian heat kernel
$G_a(\vec{\mu}, \vec{x}) = a^{-3/2} \exp(-\|\vec{x} - \vec{\mu}\|^2 / a)$. -/
noncomputable def gaussKernel (a : ℝ) (μ x : Vec3) : ℝ :=
  a ^ (-(3 : ℝ) / 2) * Real.exp (-‖x - μ‖ ^ 2 / a)

/-- Definitional equation for `gaussKernel`. -/
theorem gaussKernel_def :
    gaussKernel = fun (a : ℝ) (μ x : Vec3) ↦ a ^ (-(3 : ℝ) / 2) * Real.exp (-‖x - μ‖ ^ 2 / a) := by
  rfl

/-- Fully applied evaluation lemma for `gaussKernel`. -/
theorem gaussKernel_apply (a : ℝ) (μ x : Vec3) :
    gaussKernel a μ x = a ^ (-(3 : ℝ) / 2) * Real.exp (-‖x - μ‖ ^ 2 / a) := by
  rfl

/-- Positivity of `gaussKernel a μ x` when `0 < a`. -/
theorem gaussKernel_pos {a : ℝ} (ha : 0 < a) (μ x : Vec3) :
    0 < gaussKernel a μ x :=
  mul_pos (Real.rpow_pos_of_pos ha _) (Real.exp_pos _)

/-- Spatial differentiability of `gaussKernel a μ` at every point in `Vec3`. -/
theorem differentiableAt_gaussKernel (a : ℝ) (μ x : Vec3) :
    DifferentiableAt ℝ (fun z ↦ gaussKernel a μ z) x := by
  have hcoord : (fun z : Vec3 ↦ gaussKernel a μ z) =
      fun z ↦ a ^ (-(3 : ℝ) / 2) *
        Real.exp (-((z 0 - μ 0) ^ 2 + (z 1 - μ 1) ^ 2 + (z 2 - μ 2) ^ 2) / a) := by
    ext z; simp only [gaussKernel_apply, normSq_eq_coord, PiLp.sub_apply]
  have hd (j : Fin 3) : DifferentiableAt ℝ (fun z : Vec3 ↦ z j - μ j) x :=
    (differentiableAt_coord j x).sub (differentiableAt_const _)
  have hsum : DifferentiableAt ℝ
      (fun z : Vec3 ↦ (z 0 - μ 0) ^ 2 + (z 1 - μ 1) ^ 2 + (z 2 - μ 2) ^ 2) x :=
    DifferentiableAt.add
      (DifferentiableAt.add (DifferentiableAt.pow (hd 0) 2) (DifferentiableAt.pow (hd 1) 2))
      (DifferentiableAt.pow (hd 2) 2)
  have hpoly : DifferentiableAt ℝ
      (fun z : Vec3 ↦ -((z 0 - μ 0) ^ 2 + (z 1 - μ 1) ^ 2 + (z 2 - μ 2) ^ 2) / a) x := by
    simpa only [div_eq_mul_inv] using hsum.fun_neg.mul_const a⁻¹
  rw [hcoord]
  exact hpoly.exp.const_mul _

/-- Coordinate partial derivative of `gaussKernel a μ` for `a ≠ 0`. -/
theorem partialDeriv_gaussKernel {a : ℝ} (ha : a ≠ 0) (μ x : Vec3) (i : Fin 3) :
    partialDeriv i (fun z ↦ gaussKernel a μ z) x =
      (-2 * (x i - μ i) / a) * gaussKernel a μ x := by
  have hcoord : (fun z : Vec3 ↦ gaussKernel a μ z) =
      fun z ↦ a ^ (-(3 : ℝ) / 2) *
        Real.exp (-((z 0 - μ 0) ^ 2 + (z 1 - μ 1) ^ 2 + (z 2 - μ 2) ^ 2) / a) := by
    ext z; simp only [gaussKernel_apply, normSq_eq_coord, PiLp.sub_apply]
  have hd (j : Fin 3) : DifferentiableAt ℝ (fun z : Vec3 ↦ z j - μ j) x :=
    (differentiableAt_coord j x).sub (differentiableAt_const _)
  have hsum : DifferentiableAt ℝ
      (fun z : Vec3 ↦ (z 0 - μ 0) ^ 2 + (z 1 - μ 1) ^ 2 + (z 2 - μ 2) ^ 2) x :=
    DifferentiableAt.add
      (DifferentiableAt.add (DifferentiableAt.pow (hd 0) 2) (DifferentiableAt.pow (hd 1) 2))
      (DifferentiableAt.pow (hd 2) 2)
  have hpoly : DifferentiableAt ℝ
      (fun z : Vec3 ↦ -((z 0 - μ 0) ^ 2 + (z 1 - μ 1) ^ 2 + (z 2 - μ 2) ^ 2) / a) x := by
    simpa only [div_eq_mul_inv] using hsum.fun_neg.mul_const a⁻¹
  have hpd_coord (i' j : Fin 3) :
      partialDeriv i' (fun z : Vec3 ↦ z j - μ j) x = if i' = j then 1 else 0 := by
    rw [partialDeriv_sub (differentiableAt_coord j x) (differentiableAt_const _),
      partialDeriv_coord, partialDeriv_const]
    simp
  have hpd_poly : partialDeriv i
      (fun z : Vec3 ↦ -((z 0 - μ 0) ^ 2 + (z 1 - μ 1) ^ 2 + (z 2 - μ 2) ^ 2) / a) x =
      -2 * (x i - μ i) / a := by
    have hnum : partialDeriv i
        (fun z : Vec3 ↦ (z 0 - μ 0) ^ 2 + (z 1 - μ 1) ^ 2 + (z 2 - μ 2) ^ 2) x =
        2 * (x i - μ i) := by
      have hsq (j : Fin 3) : DifferentiableAt ℝ (fun z : Vec3 ↦ (z j - μ j) * (z j - μ j)) x :=
        (hd j).mul (hd j)
      have hsq_eq (j : Fin 3) :
          (fun z : Vec3 ↦ (z j - μ j) * (z j - μ j)) = fun z ↦ (z j - μ j) ^ 2 := by
        ext z; ring
      have hpoly_eq :
          (fun z : Vec3 ↦ (z 0 - μ 0) ^ 2 + (z 1 - μ 1) ^ 2 + (z 2 - μ 2) ^ 2) =
            fun z ↦ (z 0 - μ 0) * (z 0 - μ 0) + (z 1 - μ 1) * (z 1 - μ 1) +
              (z 2 - μ 2) * (z 2 - μ 2) := by
        ext z; ring
      rw [hpoly_eq,
        partialDeriv_add (DifferentiableAt.fun_add (hsq 0) (hsq 1)) (hsq 2),
        partialDeriv_add (hsq 0) (hsq 1),
        hsq_eq 0, hsq_eq 1, hsq_eq 2,
        partialDeriv_sq (hd 0), partialDeriv_sq (hd 1), partialDeriv_sq (hd 2),
        hpd_coord i 0, hpd_coord i 1, hpd_coord i 2]
      fin_cases i <;> simp
    have hdiv : (fun z : Vec3 ↦
        -((z 0 - μ 0) ^ 2 + (z 1 - μ 1) ^ 2 + (z 2 - μ 2) ^ 2) / a) =
        fun z ↦ a⁻¹ * (-((z 0 - μ 0) ^ 2 + (z 1 - μ 1) ^ 2 + (z 2 - μ 2) ^ 2)) := by
      ext z; ring
    rw [hdiv,
      partialDeriv_const_mul (f := fun z ↦
        -((z 0 - μ 0) ^ 2 + (z 1 - μ 1) ^ 2 + (z 2 - μ 2) ^ 2)) a⁻¹ hsum.fun_neg,
      partialDeriv_neg, hnum]
    ring
  have hexp : HasFDerivAt (fun z : Vec3 ↦
      Real.exp (-((z 0 - μ 0) ^ 2 + (z 1 - μ 1) ^ 2 + (z 2 - μ 2) ^ 2) / a))
      (Real.exp (-((x 0 - μ 0) ^ 2 + (x 1 - μ 1) ^ 2 + (x 2 - μ 2) ^ 2) / a) •
        fderiv ℝ (fun z : Vec3 ↦
          -((z 0 - μ 0) ^ 2 + (z 1 - μ 1) ^ 2 + (z 2 - μ 2) ^ 2) / a) x) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp _).comp_hasFDerivAt x hpoly.hasFDerivAt
  rw [hcoord, partialDeriv_const_mul _ hexp.differentiableAt, partialDeriv_def, hexp.fderiv,
    smul_apply, smul_eq_mul, ← partialDeriv_def, hpd_poly]
  simp only [gaussKernel_apply, normSq_eq_coord, PiLp.sub_apply]
  field_simp [ha]

/-- Spatial gradient of `gaussKernel a μ` for `a ≠ 0`. -/
theorem grad_gaussKernel {a : ℝ} (ha : a ≠ 0) (μ x : Vec3) :
    grad (fun z ↦ gaussKernel a μ z) x = ((-2 / a) * gaussKernel a μ x) • (x - μ) := by
  apply vec3_ext <;>
    simp only [grad_apply_zero, grad_apply_one, grad_apply_two,
      partialDeriv_gaussKernel ha, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;>
    ring

/-- Spatial Laplacian of `gaussKernel a μ` for `a ≠ 0`. -/
theorem laplacian_gaussKernel {a : ℝ} (ha : a ≠ 0) (μ x : Vec3) :
    laplacian (fun z ↦ gaussKernel a μ z) x =
      gaussKernel a μ x * (4 * ‖x - μ‖ ^ 2 / a ^ 2 - 6 / a) := by
  have h2 (i : Fin 3) :
      partialDeriv i (partialDeriv i (fun z ↦ gaussKernel a μ z)) x =
        gaussKernel a μ x * (4 * (x i - μ i) ^ 2 / a ^ 2 - 2 / a) := by
    have heq : partialDeriv i (fun z ↦ gaussKernel a μ z) =
        fun z ↦ (-2 / a) * ((z i - μ i) * gaussKernel a μ z) := by
      ext z; rw [partialDeriv_gaussKernel ha]; ring
    have hlin : DifferentiableAt ℝ (fun z : Vec3 ↦ z i - μ i) x :=
      (differentiableAt_coord i x).sub (differentiableAt_const _)
    have hpd_lin : partialDeriv i (fun z : Vec3 ↦ z i - μ i) x = 1 := by
      rw [partialDeriv_sub (differentiableAt_coord i x) (differentiableAt_const _),
        partialDeriv_coord, partialDeriv_const]
      simp
    rw [heq,
      partialDeriv_const_mul (f := fun z ↦ (z i - μ i) * gaussKernel a μ z) (-2 / a)
        (hlin.mul (differentiableAt_gaussKernel a μ x)),
      partialDeriv_mul hlin (differentiableAt_gaussKernel a μ x),
      hpd_lin, partialDeriv_gaussKernel ha]
    field_simp [ha]
    ring
  rw [laplacian_def, h2 0, h2 1, h2 2, normSq_eq_coord]
  simp only [PiLp.sub_apply]
  field_simp [ha]
  ring

/-- Scalar multiplication rule for the spatial Laplacian of `gaussKernel a μ`. -/
theorem laplacian_const_mul_gaussKernel (c a : ℝ) (ha : a ≠ 0) (μ x : Vec3) :
    laplacian (fun z ↦ c * gaussKernel a μ z) x = c * laplacian (fun z ↦ gaussKernel a μ z) x := by
  have hd1 (i : Fin 3) :
      DifferentiableAt ℝ (partialDeriv i (fun z ↦ gaussKernel a μ z)) x := by
    have heq : partialDeriv i (fun z ↦ gaussKernel a μ z) =
        fun z ↦ (-2 / a) * ((z i - μ i) * gaussKernel a μ z) := by
      ext z; rw [partialDeriv_gaussKernel ha]; ring
    have hlin : DifferentiableAt ℝ (fun z : Vec3 ↦ z i - μ i) x :=
      (differentiableAt_coord i x).sub (differentiableAt_const _)
    rw [heq]; exact (hlin.mul (differentiableAt_gaussKernel a μ x)).const_mul _
  have hpd2 (i : Fin 3) :
      partialDeriv i (partialDeriv i (fun z ↦ c * gaussKernel a μ z)) x =
        c * partialDeriv i (partialDeriv i (fun z ↦ gaussKernel a μ z)) x := by
    have h1 : partialDeriv i (fun z ↦ c * gaussKernel a μ z) =
        fun z ↦ c * partialDeriv i (fun w ↦ gaussKernel a μ w) z := by
      ext z; exact partialDeriv_const_mul c (differentiableAt_gaussKernel a μ z)
    rw [h1, partialDeriv_const_mul c (hd1 i)]
  rw [laplacian_def, hpd2 0, hpd2 1, hpd2 2, laplacian_def]
  ring

/-- Chain rule for the time derivative of `s ↦ gaussKernel (a s) (μ s) x` when `0 < a t`. -/
theorem hasDerivAt_gaussKernel {a : ℝ → ℝ} {μ : ℝ → Vec3} {a' : ℝ} {μ' : Vec3} {t : ℝ}
    (ha_pos : 0 < a t) (ha : HasDerivAt a a' t) (hμ : HasDerivAt μ μ' t) (x : Vec3) :
    HasDerivAt (fun s ↦ gaussKernel (a s) (μ s) x)
      (gaussKernel (a t) (μ t) x *
        (-3 * a' / (2 * a t) + a' * ‖x - μ t‖ ^ 2 / a t ^ 2 +
          2 * inner ℝ (x - μ t) μ' / a t)) t := by
  have ha_ne : a t ≠ 0 := ha_pos.ne'
  have hpow : HasDerivAt (fun s ↦ (a s) ^ (-(3 : ℝ) / 2))
      ((-(3 : ℝ) / 2) * (a t) ^ (-(3 : ℝ) / 2 - 1) * a') t :=
    (Real.hasDerivAt_rpow_const (Or.inl ha_ne)).comp t ha
  have hcoord (i : Fin 3) : HasDerivAt (fun s ↦ x i - μ s i) (-μ' i) t := by
    have hi : HasDerivAt (fun s ↦ μ s i) (μ' i) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt.comp_hasDerivAt t hμ
    simpa using hi.const_sub (x i)
  have hnorm : HasDerivAt (fun s ↦ ‖x - μ s‖ ^ 2) (-2 * inner ℝ (x - μ t) μ') t := by
    have heq : (fun s ↦ ‖x - μ s‖ ^ 2) =
        fun s ↦ (x 0 - μ s 0) ^ 2 + (x 1 - μ s 1) ^ 2 + (x 2 - μ s 2) ^ 2 := by
      ext s; simp only [normSq_eq_coord, PiLp.sub_apply]
    rw [heq, inner_eq_coord]
    simp only [PiLp.sub_apply]
    convert HasDerivAt.add
      (HasDerivAt.add (HasDerivAt.pow (hcoord 0) 2) (HasDerivAt.pow (hcoord 1) 2))
      (HasDerivAt.pow (hcoord 2) 2) using 1
    ring
  have hdiv : HasDerivAt (fun s ↦ -‖x - μ s‖ ^ 2 / a s)
      ((-(-2 * inner ℝ (x - μ t) μ') * a t - (-‖x - μ t‖ ^ 2) * a') / a t ^ 2) t :=
    hnorm.fun_neg.div ha ha_ne
  have hexp : HasDerivAt (fun s ↦ Real.exp (-‖x - μ s‖ ^ 2 / a s))
      (Real.exp (-‖x - μ t‖ ^ 2 / a t) *
        ((-(-2 * inner ℝ (x - μ t) μ') * a t - (-‖x - μ t‖ ^ 2) * a') / a t ^ 2)) t :=
    (Real.hasDerivAt_exp _).comp t hdiv
  have hrpow_split : (a t) ^ (-(3 : ℝ) / 2 - 1) = (a t) ^ (-(3 : ℝ) / 2) * (a t)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add ha_pos, Real.rpow_neg_one]
  rw [hrpow_split] at hpow
  convert hpow.fun_mul hexp using 1
  · ext s
    exact gaussKernel_apply (a s) (μ s) x
  · rw [gaussKernel_apply]
    field_simp [ha_ne]
    ring

/-- Factorization `(π * x) ^ (-3/2) = π ^ (-3/2) * x ^ (-3/2)` for all real `x`. -/
theorem rpow_pi_mul_neg_three_halves (x : ℝ) :
    (Real.pi * x) ^ (-(3 : ℝ) / 2) = Real.pi ^ (-(3 : ℝ) / 2) * x ^ (-(3 : ℝ) / 2) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpx : Real.pi * x < 0 := mul_neg_of_pos_of_neg Real.pi_pos hx
    rw [Real.rpow_def_of_neg hpx, Real.rpow_def_of_neg hx, Real.rpow_def_of_pos Real.pi_pos,
      Real.log_mul Real.pi_pos.ne' hx.ne, add_mul, Real.exp_add, mul_assoc]
  · simp [Real.zero_rpow (by norm_num : (-(3 : ℝ) / 2) ≠ 0)]
  · exact Real.mul_rpow Real.pi_pos.le hx.le

/-! ### Section 4.1: Frictionless Velocity-Space Magnetic Brownian Motion -/

/-- Planar rotation matrix $U(\theta)$ in the $(x, y)$-plane around the $z$-axis. -/
noncomputable def rotMat (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, Real.sin θ, 0;
    -Real.sin θ, Real.cos θ, 0;
    0, 0, 1]

/-- Evaluation lemma for `rotMat`. -/
theorem rotMat_apply (θ : ℝ) :
    rotMat θ = !![Real.cos θ, Real.sin θ, 0;
      -Real.sin θ, Real.cos θ, 0;
      0, 0, 1] := by
  rfl

@[simp]
theorem rotMat_zero : rotMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat]

theorem rotMat_add (θ₁ θ₂ : ℝ) : rotMat (θ₁ + θ₂) = rotMat θ₁ * rotMat θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

theorem rotMat_neg (θ : ℝ) : rotMat (-θ) = Matrix.transpose (rotMat θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat]

theorem toEuclideanLin_rotMat (θ : ℝ) (v : Vec3) :
    Matrix.toEuclideanLin (rotMat θ) v =
      vec3 (Real.cos θ * v 0 + Real.sin θ * v 1) (-Real.sin θ * v 0 + Real.cos θ * v 1) (v 2) := by
  apply vec3_ext <;> simp [toEuclideanLin_apply_coord, rotMat]

theorem rotMat_mulVec_normSq (θ : ℝ) (v : Vec3) :
    ‖Matrix.toEuclideanLin (rotMat θ) v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [toEuclideanLin_rotMat, normSq_vec3, normSq_eq_coord]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  calc
    (Real.cos θ * v 0 + Real.sin θ * v 1) ^ 2 +
        (-Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2 + v 2 ^ 2 =
      (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) + v 2 ^ 2 := by ring
    _ = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by rw [hsc, one_mul]

theorem rotMat_inner (θ : ℝ) (u v : Vec3) :
    inner ℝ (Matrix.toEuclideanLin (rotMat θ) u) (Matrix.toEuclideanLin (rotMat θ) v) =
      inner ℝ u v := by
  rw [toEuclideanLin_rotMat, toEuclideanLin_rotMat, inner_vec3, inner_eq_coord]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  calc
    (Real.cos θ * u 0 + Real.sin θ * u 1) * (Real.cos θ * v 0 + Real.sin θ * v 1) +
        (-Real.sin θ * u 0 + Real.cos θ * u 1) * (-Real.sin θ * v 0 + Real.cos θ * v 1) +
        u 2 * v 2 =
      (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (u 0 * v 0 + u 1 * v 1) + u 2 * v 2 := by ring
    _ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by rw [hsc, one_mul]

/-- Frictionless velocity-space Lorentz drift $\vec{F}(\vec{u}) = \omega_c (u_2, -u_1, 0)$. -/
noncomputable def velDriftFrictionless (ωc : ℝ) (u : Vec3) : Vec3 :=
  vec3 (ωc * u 1) (-ωc * u 0) 0

/-- Evaluation lemma for `velDriftFrictionless`. -/
theorem velDriftFrictionless_apply (ωc : ℝ) (u : Vec3) :
    velDriftFrictionless ωc u = vec3 (ωc * u 1) (-ωc * u 0) 0 := by
  rfl

/-- Cyclotron drift generator matrix $\Lambda$ in the frictionless regime. -/
noncomputable def velMatrixFrictionless (ωc : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -ωc, 0;
    ωc, 0, 0;
    0, 0, 0]

theorem velDriftFrictionless_eq_neg_mulVec (ωc : ℝ) (u : Vec3) :
    velDriftFrictionless ωc u = -Matrix.toEuclideanLin (velMatrixFrictionless ωc) u := by
  apply vec3_ext <;> simp [velDriftFrictionless, toEuclideanLin_apply_coord, velMatrixFrictionless]

theorem div_velDriftFrictionless (ωc : ℝ) (u : Vec3) :
    div (velDriftFrictionless ωc) u = 0 := by
  have h0 : (fun y ↦ velDriftFrictionless ωc y 0) = fun y ↦ ωc * y 1 := by
    ext y; simp [velDriftFrictionless]
  have h1 : (fun y ↦ velDriftFrictionless ωc y 1) = fun y ↦ (-ωc) * y 0 := by
    ext y; simp [velDriftFrictionless]
  have h2 : (fun y ↦ velDriftFrictionless ωc y 2) = fun _ ↦ (0 : ℝ) := by
    ext y; simp [velDriftFrictionless]
  rw [div_def, h0, h1, h2,
    partialDeriv_const_mul ωc (differentiableAt_coord 1 u),
    partialDeriv_const_mul (-ωc) (differentiableAt_coord 0 u),
    partialDeriv_const, partialDeriv_coord, partialDeriv_coord]
  simp

private noncomputable def rotGen : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; -1, 0, 0; 0, 0, 0]

private theorem rotMat_entry_hasDerivAt (θ : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s ↦ rotMat s i j) ((rotMat θ * rotGen) i j) θ := by
  have hprod : (rotMat θ * rotGen) i j =
      rotMat θ i 0 * rotGen 0 j + rotMat θ i 1 * rotGen 1 j + rotMat θ i 2 * rotGen 2 j := by
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  rw [hprod]
  match i, j with
  | 0, 0 =>
    have hf : (fun s ↦ rotMat s 0 0) = Real.cos := by ext s; simp [rotMat]
    rw [hf]; convert Real.hasDerivAt_cos θ using 1; simp [rotMat, rotGen]
  | 0, 1 =>
    have hf : (fun s ↦ rotMat s 0 1) = Real.sin := by ext s; simp [rotMat]
    rw [hf]; convert Real.hasDerivAt_sin θ using 1; simp [rotMat, rotGen]
  | 0, 2 =>
    have hf : (fun s ↦ rotMat s 0 2) = fun _ ↦ (0 : ℝ) := by ext s; simp [rotMat]
    rw [hf]; convert hasDerivAt_const θ (0 : ℝ) using 1; simp [rotMat, rotGen]
  | 1, 0 =>
    have hf : (fun s ↦ rotMat s 1 0) = fun s ↦ -Real.sin s := by ext s; simp [rotMat]
    rw [hf]; convert (Real.hasDerivAt_sin θ).neg using 1; simp [rotMat, rotGen]
  | 1, 1 =>
    have hf : (fun s ↦ rotMat s 1 1) = Real.cos := by ext s; simp [rotMat]
    rw [hf]; convert Real.hasDerivAt_cos θ using 1; simp [rotMat, rotGen]
  | 1, 2 =>
    have hf : (fun s ↦ rotMat s 1 2) = fun _ ↦ (0 : ℝ) := by ext s; simp [rotMat]
    rw [hf]; convert hasDerivAt_const θ (0 : ℝ) using 1; simp [rotMat, rotGen]
  | 2, 0 =>
    have hf : (fun s ↦ rotMat s 2 0) = fun _ ↦ (0 : ℝ) := by ext s; simp [rotMat]
    rw [hf]; convert hasDerivAt_const θ (0 : ℝ) using 1; simp [rotMat, rotGen]
  | 2, 1 =>
    have hf : (fun s ↦ rotMat s 2 1) = fun _ ↦ (0 : ℝ) := by ext s; simp [rotMat]
    rw [hf]; convert hasDerivAt_const θ (0 : ℝ) using 1; simp [rotMat, rotGen]
  | 2, 2 =>
    have hf : (fun s ↦ rotMat s 2 2) = fun _ ↦ (1 : ℝ) := by ext s; simp [rotMat]
    rw [hf]; convert hasDerivAt_const θ (1 : ℝ) using 1; simp [rotMat, rotGen]

private theorem rotGen_sq :
    rotGen * rotGen = !![-1, 0, 0; 0, -1, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotGen, Matrix.mul_apply, Fin.sum_univ_three]

private theorem rotGen_cube :
    rotGen * (rotGen * rotGen) = -rotGen := by
  rw [rotGen_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotGen, Matrix.mul_apply, Fin.sum_univ_three]

private theorem rotGen_pow_odd (k : ℕ) :
    rotGen ^ (2 * k + 1) = ((-1 : ℝ) ^ k) • rotGen := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : rotGen ^ (2 * (k + 1) + 1) = rotGen ^ (2 * k + 1) * (rotGen * rotGen) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      rw [this, pow_add, pow_two]
    rw [hpow, ih, smul_mul_assoc, rotGen_cube, smul_neg, pow_succ]
    ring_nf
    simp [neg_smul]

private theorem rotGen_pow_even_succ (k : ℕ) :
    rotGen ^ (2 * (k + 1)) = ((-1 : ℝ) ^ (k + 1)) • !![1, 0, 0; 0, 1, 0; 0, 0, 0] := by
  have hpow : rotGen ^ (2 * (k + 1)) = rotGen ^ (2 * k + 1) * rotGen := by
    have : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [this, pow_succ]
  rw [hpow, rotGen_pow_odd, smul_mul_assoc, rotGen_sq, pow_succ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem rotMat_mul_neg (θ : ℝ) : rotMat (-θ) * rotMat θ = 1 := by
  ext i j
  have hsc := Real.sin_sq_add_cos_sq θ
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_neg, Real.sin_neg] <;>
    linarith

theorem exp_neg_smul_velMatrixFrictionless (ωc t : ℝ) :
    NormedSpace.exp ((-t) • velMatrixFrictionless ωc) = rotMat (ωc * t) := by
  let Λ : Matrix (Fin 3) (Fin 3) ℝ := velMatrixFrictionless ωc
  let C : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
  let S : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]
  let D : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  have hdecomp : ∀ u : ℝ,
      rotMat (-ωc * u) = Real.cos (ωc * u) • C + Real.sin (ωc * u) • S + D := by
    intro u
    have hneg : -ωc * u = -(ωc * u) := by ring
    ext i j
    rw [hneg]
    fin_cases i <;> fin_cases j <;>
      simp [rotMat, C, S, D, Real.cos_neg, Real.sin_neg]
  have hderiv_rot : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ rotMat (-ωc * u)) (Λ * rotMat (-ωc * s)) s := by
    intro s
    have hlin : HasDerivAt (fun u : ℝ ↦ ωc * u) ωc s := by
      simpa using (hasDerivAt_id s).const_mul ωc
    have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (ωc * u)) (-Real.sin (ωc * s) * ωc) s :=
      (Real.hasDerivAt_cos (ωc * s)).comp s hlin
    have hsin : HasDerivAt (fun u : ℝ ↦ Real.sin (ωc * u)) (Real.cos (ωc * s) * ωc) s :=
      (Real.hasDerivAt_sin (ωc * s)).comp s hlin
    have hsum := ((hcos.smul_const C).add (hsin.smul_const S)).add_const D
    dsimp only [Pi.add_apply] at hsum
    have hfun : (fun u : ℝ ↦ Real.cos (ωc * u) • C + Real.sin (ωc * u) • S + D) =
        fun u ↦ rotMat (-ωc * u) := funext fun u ↦ (hdecomp u).symm
    rw [hfun] at hsum
    refine hsum.congr_deriv ?_
    have hneg : -ωc * s = -(ωc * s) := by ring
    ext i j
    rw [hneg]
    fin_cases i <;> fin_cases j <;>
      simp [Λ, velMatrixFrictionless, rotMat, C, S, Matrix.mul_apply, Fin.sum_univ_three,
        Real.cos_neg, Real.sin_neg] <;>
      ring
  have hderiv_prod : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-Λ)) * rotMat (-ωc * u)) 0 s := by
    intro s
    have hmul := (hasDerivAt_exp_smul_const (-Λ) s).mul (hderiv_rot s)
    refine hmul.congr_deriv ?_
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv_prod s).differentiableAt) (fun s ↦ (hderiv_prod s).deriv) t 0
  have h0 : NormedSpace.exp ((0 : ℝ) • (-Λ)) * rotMat (-ωc * 0) = 1 := by
    have hrot0 : rotMat (-ωc * 0) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat]
    rw [zero_smul, NormedSpace.exp_zero, hrot0, mul_one]
  rw [h0] at hconst
  have hsmul : (-t) • velMatrixFrictionless ωc = t • (-Λ) := by
    simp only [Λ, neg_smul, smul_neg]
  have hnegt : -ωc * t = -(ωc * t) := by ring
  rw [hsmul]
  calc NormedSpace.exp (t • (-Λ))
      = NormedSpace.exp (t • (-Λ)) * (rotMat (-(ωc * t)) * rotMat (ωc * t)) := by
          rw [rotMat_mul_neg, mul_one]
    _ = (NormedSpace.exp (t • (-Λ)) * rotMat (-ωc * t)) * rotMat (ωc * t) := by
          rw [hnegt, Matrix.mul_assoc]
    _ = 1 * rotMat (ωc * t) := by rw [hconst]
    _ = rotMat (ωc * t) := one_mul _

/-- Transition probability density of frictionless velocity-space magnetic Brownian motion. -/
noncomputable def velTransitionPdfFrictionless (q ωc : ℝ) (v₀ u : Vec3) (t : ℝ) : ℝ :=
  (4 * Real.pi * q * t) ^ (-(3 : ℝ) / 2) *
    Real.exp (-‖u - Matrix.toEuclideanLin (rotMat (ωc * t)) v₀‖ ^ 2 / (4 * q * t))

/-- Evaluation lemma for `velTransitionPdfFrictionless`. -/
theorem velTransitionPdfFrictionless_apply (q ωc : ℝ) (v₀ u : Vec3) (t : ℝ) :
    velTransitionPdfFrictionless q ωc v₀ u t =
      (4 * Real.pi * q * t) ^ (-(3 : ℝ) / 2) *
        Real.exp (-‖u - Matrix.toEuclideanLin (rotMat (ωc * t)) v₀‖ ^ 2 / (4 * q * t)) := by
  rfl

theorem velTransitionPdfFrictionless_pos {q t : ℝ} (hq : 0 < q) (ht : 0 < t)
    (ωc : ℝ) (v₀ u : Vec3) :
    0 < velTransitionPdfFrictionless q ωc v₀ u t := by
  simp only [velTransitionPdfFrictionless]
  positivity

private theorem hasDerivAt_rotMat_mulVec (ωc t : ℝ) (v₀ : Vec3) :
    HasDerivAt (fun s ↦ Matrix.toEuclideanLin (rotMat (ωc * s)) v₀)
      (velDriftFrictionless ωc (Matrix.toEuclideanLin (rotMat (ωc * t)) v₀)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ωc * s) ωc t := by
    simpa using (hasDerivAt_id t).const_mul ωc
  let dR : Matrix (Fin 3) (Fin 3) ℝ := rotMat (ωc * t) * rotGen
  have hm : HasDerivAt (fun s (i j : Fin 3) ↦ rotMat (ωc * s) i j)
      (fun i j ↦ ωc * dR i j) t := by
    rw [hasDerivAt_pi]
    intro i
    rw [hasDerivAt_pi]
    intro j
    simpa [Function.comp_def, dR] using (rotMat_entry_hasDerivAt (ωc * t) i j).scomp t hlin
  have hclm : HasDerivAt (fun s ↦ Matrix.toEuclideanLin (rotMat (ωc * s)) v₀)
      (Matrix.toEuclideanLin (ωc • dR) v₀) t := by
    let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Vec3 :=
      (LinearMap.toContinuousLinearMap
        (LinearMap.flip Matrix.toEuclideanLin.toLinearMap v₀))
    exact L.hasFDerivAt.comp_hasDerivAt t hm
  convert hclm using 1
  apply vec3_ext <;>
    simp [velDriftFrictionless, toEuclideanLin_apply_coord, rotMat, rotGen, dR] <;> ring

theorem velTransitionPdfFrictionless_fp {q t : ℝ} (hq : 0 < q) (ht : 0 < t)
    (ωc : ℝ) (v₀ u : Vec3) :
    HasDerivAt (fun s ↦ velTransitionPdfFrictionless q ωc v₀ u s)
      (q * laplacian (fun w ↦ velTransitionPdfFrictionless q ωc v₀ w t) u -
        div (fun w ↦ velTransitionPdfFrictionless q ωc v₀ w t •
          velDriftFrictionless ωc w) u) t := by
  let a : ℝ → ℝ := fun s ↦ 4 * q * s
  let μ : ℝ → Vec3 := fun s ↦ Matrix.toEuclideanLin (rotMat (ωc * s)) v₀
  let c : ℝ := Real.pi ^ (-(3 : ℝ) / 2)
  have ha_pos : 0 < a t := by dsimp [a]; positivity
  have ha_ne : a t ≠ 0 := ha_pos.ne'
  have ha : HasDerivAt a (4 * q) t := by
    simpa [a] using (hasDerivAt_id t).const_mul (4 * q)
  have hμ : HasDerivAt μ (velDriftFrictionless ωc (μ t)) t :=
    hasDerivAt_rotMat_mulVec ωc t v₀
  have hdt := (hasDerivAt_gaussKernel ha_pos ha hμ u).const_mul c
  have hdF0 : DifferentiableAt ℝ (fun w ↦ velDriftFrictionless ωc w 0) u := by
    have : (fun w ↦ velDriftFrictionless ωc w 0) = fun w ↦ ωc * w 1 := by
      ext w; simp [velDriftFrictionless]
    rw [this]; exact (differentiableAt_coord 1 u).const_mul ωc
  have hdF1 : DifferentiableAt ℝ (fun w ↦ velDriftFrictionless ωc w 1) u := by
    have : (fun w ↦ velDriftFrictionless ωc w 1) = fun w ↦ (-ωc) * w 0 := by
      ext w; simp [velDriftFrictionless]
    rw [this]; exact (differentiableAt_coord 0 u).const_mul (-ωc)
  have hdF2 : DifferentiableAt ℝ (fun w ↦ velDriftFrictionless ωc w 2) u := by
    have : (fun w ↦ velDriftFrictionless ωc w 2) = fun _ ↦ (0 : ℝ) := by
      ext w; simp [velDriftFrictionless]
    rw [this]; exact differentiableAt_const 0
  have horth : inner ℝ (velDriftFrictionless ωc (u - μ t)) (u - μ t) = 0 := by
    rw [inner_eq_coord]
    simp only [PiLp.sub_apply, velDriftFrictionless, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two]
    ring
  have hlin_F : velDriftFrictionless ωc u =
      velDriftFrictionless ωc (u - μ t) + velDriftFrictionless ωc (μ t) := by
    apply vec3_ext <;> simp [velDriftFrictionless] <;> ring
  have hinner_F : inner ℝ (velDriftFrictionless ωc u) (u - μ t) =
      inner ℝ (u - μ t) (velDriftFrictionless ωc (μ t)) := by
    rw [hlin_F, inner_add_left, horth, zero_add, real_inner_comm]
  have h_eq : ∀ (s : ℝ) (w : Vec3),
      velTransitionPdfFrictionless q ωc v₀ w s = c * gaussKernel (a s) (μ s) w := by
    intro s w
    simp only [velTransitionPdfFrictionless, gaussKernel, c, a, μ]
    have hsplit : 4 * Real.pi * q * s = Real.pi * (4 * q * s) := by ring
    rw [hsplit, rpow_pi_mul_neg_three_halves]
    ring
  have h_eq_s : (fun s ↦ velTransitionPdfFrictionless q ωc v₀ u s) =
      fun s ↦ c * gaussKernel (a s) (μ s) u := by
    ext s; exact h_eq s u
  have h_eq_pt : ∀ w : Vec3,
      velTransitionPdfFrictionless q ωc v₀ w t = c * gaussKernel (a t) (μ t) w :=
    h_eq t
  simp_rw [h_eq_s, h_eq_pt]
  convert hdt using 1
  have hdiv_step := div_smul_eq ((differentiableAt_gaussKernel (a t) (μ t) u).const_mul c)
    hdF0 hdF1 hdF2
  rw [laplacian_const_mul_gaussKernel _ _ ha_ne, laplacian_gaussKernel ha_ne,
    hdiv_step, div_velDriftFrictionless]
  have hgrad_c : grad (fun w ↦ c * gaussKernel (a t) (μ t) w) u =
      c • grad (fun w ↦ gaussKernel (a t) (μ t) w) u := by
    apply vec3_ext <;>
      simp [grad_apply_zero, grad_apply_one, grad_apply_two,
        partialDeriv_const_mul c (differentiableAt_gaussKernel (a t) (μ t) u)]
  rw [hgrad_c, inner_smul_right, grad_gaussKernel ha_ne, inner_smul_right, hinner_F]
  dsimp [a]
  field_simp [hq.ne', ht.ne']
  ring

/-! ### Section 4.2: Frictional Velocity-Space Magnetic Brownian Motion -/

/-- Frictional velocity-space drift
$\vec{F}(\vec{u}) = (\omega_c u_2 - \beta u_1, -\omega_c u_1 - \beta u_2, -\beta u_3)$. -/
noncomputable def velDriftFrictional (β ωc : ℝ) (u : Vec3) : Vec3 :=
  vec3 (ωc * u 1 - β * u 0) (-ωc * u 0 - β * u 1) (-β * u 2)

/-- Evaluation lemma for `velDriftFrictional`. -/
theorem velDriftFrictional_apply (β ωc : ℝ) (u : Vec3) :
    velDriftFrictional β ωc u = vec3 (ωc * u 1 - β * u 0) (-ωc * u 0 - β * u 1) (-β * u 2) := by
  rfl

/-- Damped cyclotron drift matrix $\Lambda$ in the frictional regime. -/
noncomputable def velMatrixFrictional (β ωc : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![β, -ωc, 0;
    ωc, β, 0;
    0, 0, β]

theorem velDriftFrictional_eq_neg_mulVec (β ωc : ℝ) (u : Vec3) :
    velDriftFrictional β ωc u = -Matrix.toEuclideanLin (velMatrixFrictional β ωc) u := by
  apply vec3_ext <;>
    simp [velDriftFrictional, toEuclideanLin_apply_coord, velMatrixFrictional] <;> ring

theorem velDriftFrictional_decomp (β ωc : ℝ) (u : Vec3) :
    velDriftFrictional β ωc u =
      velDriftFrictionless ωc u - grad (fun w ↦ (β / 2) * ‖w‖ ^ 2) u := by
  have hnorm : (fun w : Vec3 ↦ (β / 2) * ‖w‖ ^ 2) =
      fun w ↦ (β / 2) * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) := by
    ext w; rw [normSq_eq_coord]; ring
  have hd (j : Fin 3) : DifferentiableAt ℝ (fun w : Vec3 ↦ w j) u :=
    differentiableAt_coord j u
  have hsq (j : Fin 3) : DifferentiableAt ℝ (fun w : Vec3 ↦ w j * w j) u :=
    (hd j).mul (hd j)
  have hsum : DifferentiableAt ℝ (fun w : Vec3 ↦ w 0 * w 0 + w 1 * w 1 + w 2 * w 2) u :=
    DifferentiableAt.fun_add (DifferentiableAt.fun_add (hsq 0) (hsq 1)) (hsq 2)
  have hpd (i : Fin 3) :
      partialDeriv i (fun w ↦ (β / 2) * ‖w‖ ^ 2) u = β * u i := by
    have hsq_eq (j : Fin 3) : (fun w : Vec3 ↦ w j * w j) = fun w ↦ w j ^ 2 := by
      ext w; ring
    rw [hnorm,
      partialDeriv_const_mul (f := fun w ↦ w 0 * w 0 + w 1 * w 1 + w 2 * w 2) (β / 2) hsum,
      partialDeriv_add (DifferentiableAt.fun_add (hsq 0) (hsq 1)) (hsq 2),
      partialDeriv_add (hsq 0) (hsq 1),
      hsq_eq 0, hsq_eq 1, hsq_eq 2,
      partialDeriv_sq (hd 0), partialDeriv_sq (hd 1), partialDeriv_sq (hd 2),
      partialDeriv_coord, partialDeriv_coord, partialDeriv_coord]
    fin_cases i <;> (simp; ring)
  apply vec3_ext <;>
    simp [velDriftFrictional, velDriftFrictionless, grad_apply_zero, grad_apply_one,
      grad_apply_two, hpd]

theorem div_velDriftFrictional (β ωc : ℝ) (u : Vec3) :
    div (velDriftFrictional β ωc) u = -3 * β := by
  have h0 : (fun y ↦ velDriftFrictional β ωc y 0) = fun y ↦ ωc * y 1 + (-β) * y 0 := by
    ext y; simp [velDriftFrictional]; ring
  have h1 : (fun y ↦ velDriftFrictional β ωc y 1) = fun y ↦ (-ωc) * y 0 + (-β) * y 1 := by
    ext y; simp [velDriftFrictional]; ring
  have h2 : (fun y ↦ velDriftFrictional β ωc y 2) = fun y ↦ (-β) * y 2 := by
    ext y; simp [velDriftFrictional]
  rw [div_def, h0, h1, h2,
    partialDeriv_add ((differentiableAt_coord 1 u).const_mul ωc)
      ((differentiableAt_coord 0 u).const_mul (-β)),
    partialDeriv_add ((differentiableAt_coord 0 u).const_mul (-ωc))
      ((differentiableAt_coord 1 u).const_mul (-β)),
    partialDeriv_const_mul ωc (differentiableAt_coord 1 u),
    partialDeriv_const_mul (-β) (differentiableAt_coord 0 u),
    partialDeriv_const_mul (-ωc) (differentiableAt_coord 0 u),
    partialDeriv_const_mul (-β) (differentiableAt_coord 1 u),
    partialDeriv_const_mul (-β) (differentiableAt_coord 2 u),
    partialDeriv_coord, partialDeriv_coord, partialDeriv_coord,
    partialDeriv_coord, partialDeriv_coord]
  simp
  ring

theorem exp_neg_smul_velMatrixFrictional (β ωc t : ℝ) :
    NormedSpace.exp ((-t) • velMatrixFrictional β ωc) =
      Real.exp (-β * t) • rotMat (ωc * t) := by
  have hdiag : (-β * t) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (fun _ : Fin 3 ↦ -β * t) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hexp_diag : NormedSpace.exp ((-β * t) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      Real.exp (-β * t) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hdiag, Matrix.exp_diagonal, Real.exp_eq_exp_ℝ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hsplit : (-t) • velMatrixFrictional β ωc =
      (-β * t) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (-t) • velMatrixFrictionless ωc := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [velMatrixFrictional, velMatrixFrictionless] <;> ring
  have hcomm : Commute ((-β * t) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      ((-t) • velMatrixFrictionless ωc) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm,
    hexp_diag, exp_neg_smul_velMatrixFrictionless, smul_mul_assoc, one_mul]

/-- Transition probability density of frictional velocity-space magnetic Brownian motion. -/
noncomputable def velTransitionPdfFrictional (q β ωc : ℝ) (v₀ u : Vec3) (t : ℝ) : ℝ :=
  (2 * Real.pi * (q / β) * (1 - Real.exp (-2 * β * t))) ^ (-(3 : ℝ) / 2) *
    Real.exp (-‖u - Real.exp (-β * t) • Matrix.toEuclideanLin (rotMat (ωc * t)) v₀‖ ^ 2 /
      (2 * (q / β) * (1 - Real.exp (-2 * β * t))))

/-- Evaluation lemma for `velTransitionPdfFrictional`. -/
theorem velTransitionPdfFrictional_apply (q β ωc : ℝ) (v₀ u : Vec3) (t : ℝ) :
    velTransitionPdfFrictional q β ωc v₀ u t =
      (2 * Real.pi * (q / β) * (1 - Real.exp (-2 * β * t))) ^ (-(3 : ℝ) / 2) *
        Real.exp (-‖u - Real.exp (-β * t) • Matrix.toEuclideanLin (rotMat (ωc * t)) v₀‖ ^ 2 /
          (2 * (q / β) * (1 - Real.exp (-2 * β * t)))) := by
  rfl

/-- Stationary Maxwell-Boltzmann Gaussian density $\rho_*(\vec{u})$. -/
noncomputable def velStationaryPdf (q β : ℝ) (u : Vec3) : ℝ :=
  (β / (2 * Real.pi * q)) ^ ((3 : ℝ) / 2) * Real.exp (-β * ‖u‖ ^ 2 / (2 * q))

theorem velTransitionPdfFrictional_fp {q β t : ℝ} (hq : 0 < q) (hβ : 0 < β) (ht : 0 < t)
    (ωc : ℝ) (v₀ u : Vec3) :
    HasDerivAt (fun s ↦ velTransitionPdfFrictional q β ωc v₀ u s)
      (q * laplacian (fun w ↦ velTransitionPdfFrictional q β ωc v₀ w t) u -
        div (fun w ↦ velTransitionPdfFrictional q β ωc v₀ w t •
          velDriftFrictional β ωc w) u) t := by
  let a : ℝ → ℝ := fun s ↦ 2 * (q / β) * (1 - Real.exp (-2 * β * s))
  let μ : ℝ → Vec3 := fun s ↦ Real.exp (-β * s) • Matrix.toEuclideanLin (rotMat (ωc * s)) v₀
  let c : ℝ := Real.pi ^ (-(3 : ℝ) / 2)
  have h1sub : 0 < 1 - Real.exp (-2 * β * t) := by
    rw [sub_pos, Real.exp_lt_one_iff]; nlinarith
  have ha_pos : 0 < a t := by dsimp [a]; positivity
  have ha_ne : a t ≠ 0 := ha_pos.ne'
  have ha : HasDerivAt a (4 * q * Real.exp (-2 * β * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * β * s) (-2 * β) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * β)
    have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * β * s))
        (Real.exp (-2 * β * t) * (-2 * β)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-2 * β * t)).comp t hlin
    convert (hexp.const_sub 1).const_mul (2 * (q / β)) using 1
    field_simp [hβ.ne']
    ring
  have hμ : HasDerivAt μ (velDriftFrictional β ωc (μ t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -β * s) (-β) t := by
      simpa using (hasDerivAt_id t).const_mul (-β)
    have hsc : HasDerivAt (fun s ↦ Real.exp (-β * s)) (Real.exp (-β * t) * (-β)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-β * t)).comp t hlin
    have hrot := hasDerivAt_rotMat_mulVec ωc t v₀
    convert hsc.smul hrot using 1
    apply vec3_ext <;>
      simp [μ, velDriftFrictional, velDriftFrictionless, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul] <;> ring
  have hdt := (hasDerivAt_gaussKernel ha_pos ha hμ u).const_mul c
  have hdF0 : DifferentiableAt ℝ (fun w ↦ velDriftFrictional β ωc w 0) u := by
    have : (fun w ↦ velDriftFrictional β ωc w 0) = fun w ↦ ωc * w 1 - β * w 0 := by
      ext w; simp [velDriftFrictional]
    rw [this]; exact ((differentiableAt_coord 1 u).const_mul ωc).sub
      ((differentiableAt_coord 0 u).const_mul β)
  have hdF1 : DifferentiableAt ℝ (fun w ↦ velDriftFrictional β ωc w 1) u := by
    have : (fun w ↦ velDriftFrictional β ωc w 1) = fun w ↦ (-ωc) * w 0 - β * w 1 := by
      ext w; simp [velDriftFrictional]
    rw [this]; exact ((differentiableAt_coord 0 u).const_mul (-ωc)).sub
      ((differentiableAt_coord 1 u).const_mul β)
  have hdF2 : DifferentiableAt ℝ (fun w ↦ velDriftFrictional β ωc w 2) u := by
    have : (fun w ↦ velDriftFrictional β ωc w 2) = fun w ↦ (-β) * w 2 := by
      ext w; simp [velDriftFrictional]
    rw [this]; exact (differentiableAt_coord 2 u).const_mul (-β)
  have hinner_F : inner ℝ (velDriftFrictional β ωc u) (u - μ t) =
      inner ℝ (u - μ t) (velDriftFrictional β ωc (μ t)) - β * ‖u - μ t‖ ^ 2 := by
    rw [inner_eq_coord, inner_eq_coord, normSq_eq_coord]
    simp only [PiLp.sub_apply, velDriftFrictional, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    ring
  have h_eq : ∀ (s : ℝ) (w : Vec3),
      velTransitionPdfFrictional q β ωc v₀ w s = c * gaussKernel (a s) (μ s) w := by
    intro s w
    simp only [velTransitionPdfFrictional, gaussKernel, c, a, μ]
    have hsplit : 2 * Real.pi * (q / β) * (1 - Real.exp (-2 * β * s)) =
        Real.pi * (2 * (q / β) * (1 - Real.exp (-2 * β * s))) := by ring
    rw [hsplit, rpow_pi_mul_neg_three_halves]
    ring
  have h_eq_s : (fun s ↦ velTransitionPdfFrictional q β ωc v₀ u s) =
      fun s ↦ c * gaussKernel (a s) (μ s) u := by
    ext s; exact h_eq s u
  have h_eq_pt : ∀ w : Vec3,
      velTransitionPdfFrictional q β ωc v₀ w t = c * gaussKernel (a t) (μ t) w :=
    h_eq t
  simp_rw [h_eq_s, h_eq_pt]
  convert hdt using 1
  have hdiv_step := div_smul_eq ((differentiableAt_gaussKernel (a t) (μ t) u).const_mul c)
    hdF0 hdF1 hdF2
  rw [laplacian_const_mul_gaussKernel _ _ ha_ne, laplacian_gaussKernel ha_ne,
    hdiv_step, div_velDriftFrictional]
  have hgrad_c : grad (fun w ↦ c * gaussKernel (a t) (μ t) w) u =
      c • grad (fun w ↦ gaussKernel (a t) (μ t) w) u := by
    apply vec3_ext <;>
      simp [grad_apply_zero, grad_apply_one, grad_apply_two,
        partialDeriv_const_mul c (differentiableAt_gaussKernel (a t) (μ t) u)]
  rw [hgrad_c, inner_smul_right, grad_gaussKernel ha_ne, inner_smul_right, hinner_F]
  dsimp [a]
  have h1sub_ne : 1 - Real.exp (-2 * β * t) ≠ 0 := h1sub.ne'
  set E := Real.exp (-2 * β * t)
  have h1E : 1 - E ≠ 0 := h1sub_ne
  field_simp [hq.ne', hβ.ne', h1E]
  ring

theorem velStationaryPdf_stationary {q β : ℝ} (hq : 0 < q) (hβ : 0 < β) (ωc : ℝ) (u : Vec3) :
    q * laplacian (velStationaryPdf q β) u -
      div (fun w ↦ velStationaryPdf q β w • velDriftFrictional β ωc w) u = 0 := by
  let a : ℝ := 2 * q / β
  let c : ℝ := Real.pi ^ (-(3 : ℝ) / 2)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hstat : velStationaryPdf q β = fun w ↦ c * gaussKernel a 0 w := by
    ext w
    simp only [velStationaryPdf, gaussKernel, sub_zero, c, a]
    have hinv : β / (2 * Real.pi * q) = (Real.pi * (2 * q / β))⁻¹ := by
      field_simp [hq.ne', hβ.ne']
    have hneg32 : -((3 : ℝ) / 2) = -(3 : ℝ) / 2 := by ring
    rw [hinv, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), hneg32,
      rpow_pi_mul_neg_three_halves, mul_assoc]
    congr 2
    field_simp [hq.ne', hβ.ne']
  rw [hstat]
  have hdF0 : DifferentiableAt ℝ (fun w ↦ velDriftFrictional β ωc w 0) u := by
    have : (fun w ↦ velDriftFrictional β ωc w 0) = fun w ↦ ωc * w 1 - β * w 0 := by
      ext w; simp [velDriftFrictional]
    rw [this]; exact ((differentiableAt_coord 1 u).const_mul ωc).sub
      ((differentiableAt_coord 0 u).const_mul β)
  have hdF1 : DifferentiableAt ℝ (fun w ↦ velDriftFrictional β ωc w 1) u := by
    have : (fun w ↦ velDriftFrictional β ωc w 1) = fun w ↦ (-ωc) * w 0 - β * w 1 := by
      ext w; simp [velDriftFrictional]
    rw [this]; exact ((differentiableAt_coord 0 u).const_mul (-ωc)).sub
      ((differentiableAt_coord 1 u).const_mul β)
  have hdF2 : DifferentiableAt ℝ (fun w ↦ velDriftFrictional β ωc w 2) u := by
    have : (fun w ↦ velDriftFrictional β ωc w 2) = fun w ↦ (-β) * w 2 := by
      ext w; simp [velDriftFrictional]
    rw [this]; exact (differentiableAt_coord 2 u).const_mul (-β)
  have hinner_F : inner ℝ (velDriftFrictional β ωc u) (u - 0) = -β * ‖u - 0‖ ^ 2 := by
    rw [inner_eq_coord, normSq_eq_coord]
    simp only [sub_zero, velDriftFrictional, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    ring
  have hdiv_step := div_smul_eq ((differentiableAt_gaussKernel a 0 u).const_mul c) hdF0 hdF1 hdF2
  rw [laplacian_const_mul_gaussKernel _ _ ha_ne, laplacian_gaussKernel ha_ne,
    hdiv_step, div_velDriftFrictional]
  have hgrad_c : grad (fun w ↦ c * gaussKernel a 0 w) u =
      c • grad (fun w ↦ gaussKernel a 0 w) u := by
    apply vec3_ext <;>
      simp [grad_apply_zero, grad_apply_one, grad_apply_two,
        partialDeriv_const_mul c (differentiableAt_gaussKernel a 0 u)]
  rw [hgrad_c, inner_smul_right, grad_gaussKernel ha_ne, inner_smul_right, hinner_F]
  dsimp [a]
  field_simp [hq.ne', hβ.ne']
  ring

theorem tendsto_velTransitionPdfFrictional {q β : ℝ} (hq : 0 < q) (hβ : 0 < β)
    (ωc : ℝ) (v₀ u : Vec3) :
    Filter.Tendsto (fun t ↦ velTransitionPdfFrictional q β ωc v₀ u t)
      Filter.atTop (nhds (velStationaryPdf q β u)) := by
  have hexp1 : Filter.Tendsto (fun t ↦ Real.exp (-β * t)) Filter.atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ) Filter.tendsto_id
  have hexp2 : Filter.Tendsto (fun t ↦ Real.exp (-2 * β * t)) Filter.atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -2 * β < 0) Filter.tendsto_id
  have ha : Filter.Tendsto (fun t ↦ 2 * Real.pi * (q / β) * (1 - Real.exp (-2 * β * t)))
      Filter.atTop (nhds (2 * Real.pi * (q / β))) := by
    have hsub : Filter.Tendsto (fun t ↦ 1 - Real.exp (-2 * β * t)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hexp2
    rw [sub_zero] at hsub
    simpa using hsub.const_mul (2 * Real.pi * (q / β))
  have ha_pos : 0 < 2 * Real.pi * (q / β) := by positivity
  have hpref : Filter.Tendsto
      (fun t ↦ (2 * Real.pi * (q / β) * (1 - Real.exp (-2 * β * t))) ^ (-(3 : ℝ) / 2))
      Filter.atTop (nhds ((2 * Real.pi * (q / β)) ^ (-(3 : ℝ) / 2))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl ha_pos.ne')).tendsto.comp ha
  have hrot_norm : ∀ t : ℝ,
      ‖Real.exp (-β * t) • Matrix.toEuclideanLin (rotMat (ωc * t)) v₀‖ =
        Real.exp (-β * t) * ‖v₀‖ := by
    intro t
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    congr 1
    have hsq := rotMat_mulVec_normSq (ωc * t) v₀
    nlinarith [norm_nonneg (Matrix.toEuclideanLin (rotMat (ωc * t)) v₀), norm_nonneg v₀]
  have hmean_zero : Filter.Tendsto
      (fun t ↦ Real.exp (-β * t) • Matrix.toEuclideanLin (rotMat (ωc * t)) v₀)
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hrot_norm]
    simpa using hexp1.mul_const ‖v₀‖
  have hdiff_tendsto : Filter.Tendsto
      (fun t ↦ ‖u - Real.exp (-β * t) • Matrix.toEuclideanLin (rotMat (ωc * t)) v₀‖ ^ 2)
      Filter.atTop (nhds (‖u‖ ^ 2)) := by
    have hsub : Filter.Tendsto
        (fun t ↦ u - Real.exp (-β * t) • Matrix.toEuclideanLin (rotMat (ωc * t)) v₀)
        Filter.atTop (nhds u) := by
      simpa using tendsto_const_nhds.sub hmean_zero
    exact ((continuous_norm.pow 2).tendsto u).comp hsub
  have ha_div : Filter.Tendsto (fun t ↦ 2 * (q / β) * (1 - Real.exp (-2 * β * t)))
      Filter.atTop (nhds (2 * (q / β))) := by
    have hsub : Filter.Tendsto (fun t ↦ 1 - Real.exp (-2 * β * t)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hexp2
    rw [sub_zero] at hsub
    simpa using hsub.const_mul (2 * (q / β))
  have hexp_term : Filter.Tendsto
      (fun t ↦ Real.exp (-‖u - Real.exp (-β * t) • Matrix.toEuclideanLin (rotMat (ωc * t)) v₀‖ ^ 2 /
        (2 * (q / β) * (1 - Real.exp (-2 * β * t)))))
      Filter.atTop (nhds (Real.exp (-‖u‖ ^ 2 / (2 * (q / β))))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      (hdiff_tendsto.neg.div ha_div (by positivity))
  suffices hlim :
      (2 * Real.pi * (q / β)) ^ (-(3 : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / (2 * (q / β))) =
        velStationaryPdf q β u by
    rw [← hlim]
    exact hpref.mul hexp_term
  simp only [velStationaryPdf]
  have hinv : (β / (2 * Real.pi * q)) = (2 * Real.pi * (q / β))⁻¹ := by
    field_simp [hq.ne', hβ.ne']
  rw [hinv, Real.inv_rpow ha_pos.le, ← Real.rpow_neg ha_pos.le]
  congr 2
  · ring
  · have hqβ : 2 * (q / β) = 2 * q / β := by ring
    rw [hqβ, div_div_eq_mul_div]
    ring

/-! ### Section 4.3: Zero-Magnetism Ornstein-Uhlenbeck Limit and Prefactor Verification -/

/-- Repaired Ornstein-Uhlenbeck velocity-space transition probability density. -/
noncomputable def ouVelTransitionPdf (β D : ℝ) (v₀ u : Vec3) (t : ℝ) : ℝ :=
  (2 * Real.pi * β * D * (1 - Real.exp (-2 * β * t))) ^ (-(3 : ℝ) / 2) *
    Real.exp (-‖u - Real.exp (-β * t) • v₀‖ ^ 2 / (2 * β * D * (1 - Real.exp (-2 * β * t))))

theorem ouVelTransitionPdf_eq_frictional (β D : ℝ) (v₀ u : Vec3) (t : ℝ) :
    ouVelTransitionPdf β D v₀ u t = velTransitionPdfFrictional (β ^ 2 * D) β 0 v₀ u t := by
  by_cases hβ : β = 0
  · simp [ouVelTransitionPdf, velTransitionPdfFrictional, hβ]
  · simp only [ouVelTransitionPdf, velTransitionPdfFrictional, zero_mul, rotMat_zero]
    have h1 : Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) v₀ = v₀ := by
      apply vec3_ext <;> simp
    have hq : 2 * Real.pi * (β ^ 2 * D / β) = 2 * Real.pi * β * D := by field_simp [hβ]
    have hq' : 2 * (β ^ 2 * D / β) = 2 * β * D := by field_simp [hβ]
    rw [h1, hq, hq']

theorem ouVelTransitionPdf_fp {β D t : ℝ} (hβ : 0 < β) (hD : 0 < D) (ht : 0 < t)
    (v₀ u : Vec3) :
    HasDerivAt (fun s ↦ ouVelTransitionPdf β D v₀ u s)
      (β ^ 2 * D * laplacian (fun w ↦ ouVelTransitionPdf β D v₀ w t) u +
        β * div (fun w ↦ ouVelTransitionPdf β D v₀ w t • w) u) t := by
  have heq : (fun s ↦ ouVelTransitionPdf β D v₀ u s) =
      fun s ↦ velTransitionPdfFrictional (β ^ 2 * D) β 0 v₀ u s := by
    ext s; exact ouVelTransitionPdf_eq_frictional β D v₀ u s
  have heq_pt : ∀ w : Vec3, ouVelTransitionPdf β D v₀ w t =
      velTransitionPdfFrictional (β ^ 2 * D) β 0 v₀ w t :=
    fun w ↦ ouVelTransitionPdf_eq_frictional β D v₀ w t
  have hdrift : ∀ w : Vec3, velDriftFrictional β 0 w = (-β) • w := by
    intro w; apply vec3_ext <;> simp [velDriftFrictional]
  have hp_gauss : (fun w ↦ velTransitionPdfFrictional (β ^ 2 * D) β 0 v₀ w t) =
      fun w ↦ Real.pi ^ (-(3 : ℝ) / 2) *
        gaussKernel (2 * (β ^ 2 * D / β) * (1 - Real.exp (-2 * β * t)))
          (Real.exp (-β * t) • Matrix.toEuclideanLin (rotMat (0 * t)) v₀) w := by
    ext w
    simp only [velTransitionPdfFrictional, gaussKernel]
    have hsplit : 2 * Real.pi * (β ^ 2 * D / β) * (1 - Real.exp (-2 * β * t)) =
        Real.pi * (2 * (β ^ 2 * D / β) * (1 - Real.exp (-2 * β * t))) := by ring
    rw [hsplit, rpow_pi_mul_neg_three_halves]
    ring
  have hdiff_p : DifferentiableAt ℝ
      (fun w ↦ velTransitionPdfFrictional (β ^ 2 * D) β 0 v₀ w t) u := by
    rw [hp_gauss]; exact (differentiableAt_gaussKernel _ _ u).const_mul _
  simp_rw [heq, heq_pt]
  convert velTransitionPdfFrictional_fp (by positivity : 0 < β ^ 2 * D) hβ ht 0 v₀ u using 1
  have hdiv_neg : div (fun w ↦ velTransitionPdfFrictional (β ^ 2 * D) β 0 v₀ w t •
      velDriftFrictional β 0 w) u =
      -β * div (fun w ↦ velTransitionPdfFrictional (β ^ 2 * D) β 0 v₀ w t • w) u := by
    have hfun : (fun w ↦ velTransitionPdfFrictional (β ^ 2 * D) β 0 v₀ w t •
        velDriftFrictional β 0 w) =
        fun w ↦ (-β) • (velTransitionPdfFrictional (β ^ 2 * D) β 0 v₀ w t • w) := by
      ext w; rw [hdrift w, smul_smul, mul_comm, ← smul_smul]
    rw [hfun, div_def, div_def]
    have hc (i : Fin 3) : (fun y ↦ ((-β) •
        (velTransitionPdfFrictional (β ^ 2 * D) β 0 v₀ y t • y)) i) =
        fun y ↦ (-β) * (velTransitionPdfFrictional (β ^ 2 * D) β 0 v₀ y t • y) i := rfl
    rw [hc 0, hc 1, hc 2,
      partialDeriv_const_mul (f := fun y ↦
        (velTransitionPdfFrictional (β ^ 2 * D) β 0 v₀ y t • y) 0) (-β)
        (hdiff_p.mul (differentiableAt_coord 0 u)),
      partialDeriv_const_mul (f := fun y ↦
        (velTransitionPdfFrictional (β ^ 2 * D) β 0 v₀ y t • y) 1) (-β)
        (hdiff_p.mul (differentiableAt_coord 1 u)),
      partialDeriv_const_mul (f := fun y ↦
        (velTransitionPdfFrictional (β ^ 2 * D) β 0 v₀ y t • y) 2) (-β)
        (hdiff_p.mul (differentiableAt_coord 2 u))]
    ring
  rw [hdiv_neg]
  ring

/-- Velocity-space Ornstein-Uhlenbeck backward diffusion generator
$L u(\vec{v}) = \beta^2 D \Delta_{\vec{v}} u(\vec{v}) -
\beta \vec{v} \cdot \vec{\nabla}_{\vec{v}} u(\vec{v})$
(Section 4.3, Eq. (49), of `arXiv:2302.10154v5`). -/
noncomputable def ouVelDiffusionGen (β D : ℝ) (u : Vec3 → ℝ) (v : Vec3) : ℝ :=
  β ^ 2 * D * laplacian u v - β * inner ℝ v (grad u v)

/-- Definitional equation for `ouVelDiffusionGen`. -/
theorem ouVelDiffusionGen_def :
    ouVelDiffusionGen = fun (β D : ℝ) (u : Vec3 → ℝ) (v : Vec3) ↦
      β ^ 2 * D * laplacian u v - β * inner ℝ v (grad u v) := by
  rfl

/-- Identification of `ouVelDiffusionGen β D` with `diffusionGen (β ^ 2 * D) (fun w ↦ (-β) • w)`. -/
theorem ouVelDiffusionGen_eq_diffusionGen (β D : ℝ) (u : Vec3 → ℝ) (v : Vec3) :
    ouVelDiffusionGen β D u v = diffusionGen (β ^ 2 * D) (fun w ↦ (-β) • w) u v := by
  rw [ouVelDiffusionGen_def]
  dsimp only
  rw [diffusionGen_def, inner_smul_left, starRingEnd_apply, star_trivial]
  ring

/-- Backward Kolmogorov equation
$-\partial_s p(\vec{v}, \vec{u}, t - s) = L_{\vec{v}} p(\vec{v}, \vec{u}, t - s)$
for the velocity-space Ornstein-Uhlenbeck transition density ($s < t$, Section 4.3, Eqs. (48)–(49),
of `arXiv:2302.10154v5`). -/
theorem ouVelTransitionPdf_bwd {β D s t : ℝ} (hβ : 0 < β) (hD : 0 < D) (hst : s < t)
    (v u : Vec3) :
    HasDerivAt (fun s' ↦ ouVelTransitionPdf β D v u (t - s'))
      (-ouVelDiffusionGen β D (fun w ↦ ouVelTransitionPdf β D w u (t - s)) v) s := by
  let τ : ℝ := t - s
  have hτ : 0 < τ := sub_pos.mpr hst
  have h1sub_pos : 0 < 1 - Real.exp (-2 * β * τ) := by
    rw [sub_pos, Real.exp_lt_one_iff]; nlinarith
  have h1sub_ne : 1 - Real.exp (-2 * β * τ) ≠ 0 := h1sub_pos.ne'
  let a : ℝ → ℝ := fun r ↦ 2 * β * D * (1 - Real.exp (-2 * β * (t - r)))
  let μ : ℝ → Vec3 := fun r ↦ Real.exp (-β * (t - r)) • v
  let c : ℝ := Real.pi ^ (-(3 : ℝ) / 2)
  have ha_pos : 0 < a s := by dsimp [a, τ]; positivity
  have ha_ne : a s ≠ 0 := ha_pos.ne'
  have hsub_deriv : HasDerivAt (fun r ↦ t - r) (-1) s :=
    (hasDerivAt_id s).const_sub t
  have ha : HasDerivAt a (-4 * β ^ 2 * D * Real.exp (-2 * β * τ)) s := by
    have hlin : HasDerivAt (fun r ↦ -2 * β * (t - r)) (2 * β) s := by
      convert hsub_deriv.const_mul (-2 * β) using 1; ring
    have hexp := (Real.hasDerivAt_exp _).comp s hlin
    have h1 := hexp.const_sub 1
    convert h1.const_mul (2 * β * D) using 1
    · ext r; simp [a]
    · dsimp [τ]; ring
  have hμ : HasDerivAt μ ((β * Real.exp (-β * τ)) • v) s := by
    have hlin : HasDerivAt (fun r ↦ -β * (t - r)) β s := by
      convert hsub_deriv.const_mul (-β) using 1; ring
    have hexp := (Real.hasDerivAt_exp _).comp s hlin
    convert hexp.smul_const v using 1
    · ext r; simp [μ]
    · rw [mul_comm]
  have hdt := (hasDerivAt_gaussKernel ha_pos ha hμ u).const_mul c
  let a_v : ℝ := Real.exp (2 * β * τ) * a s
  let x_v : Vec3 := Real.exp (β * τ) • u
  have ha_v_pos : 0 < a_v := by dsimp [a_v]; positivity
  have ha_v_ne : a_v ≠ 0 := ha_v_pos.ne'
  have hv_rep : (fun w ↦ ouVelTransitionPdf β D w u (t - s)) =
      fun w ↦ (Real.exp (3 * β * τ) * c) * gaussKernel a_v x_v w := by
    ext w
    simp only [ouVelTransitionPdf, gaussKernel_apply, τ, a_v, a, x_v, c]
    have hsplit : 2 * Real.pi * β * D * (1 - Real.exp (-2 * β * (t - s))) =
        Real.pi * (2 * β * D * (1 - Real.exp (-2 * β * (t - s)))) := by ring
    have hpow : (Real.pi * (2 * β * D * (1 - Real.exp (-2 * β * (t - s))))) ^ (-(3 : ℝ) / 2) =
        (Real.exp (3 * β * (t - s)) * Real.pi ^ (-(3 : ℝ) / 2)) *
          (Real.exp (2 * β * (t - s)) *
            (2 * β * D * (1 - Real.exp (-2 * β * (t - s))))) ^ (-(3 : ℝ) / 2) := by
      have he0 : Real.exp (3 * β * (t - s)) *
          Real.exp (2 * β * (t - s) * (-(3 : ℝ) / 2)) = 1 := by
        rw [← Real.exp_add]; ring_nf; simp
      have hmul_exp : (Real.exp (2 * β * (t - s)) *
          (2 * β * D * (1 - Real.exp (-2 * β * (t - s))))) ^ (-(3 : ℝ) / 2) =
          Real.exp (2 * β * (t - s) * (-(3 : ℝ) / 2)) *
            (2 * β * D * (1 - Real.exp (-2 * β * (t - s)))) ^ (-(3 : ℝ) / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul]
      rw [Real.mul_rpow Real.pi_pos.le (by positivity), hmul_exp]
      calc Real.pi ^ (-(3 : ℝ) / 2) *
              (2 * β * D * (1 - Real.exp (-2 * β * (t - s)))) ^ (-(3 : ℝ) / 2)
          = Real.pi ^ (-(3 : ℝ) / 2) *
              (2 * β * D * (1 - Real.exp (-2 * β * (t - s)))) ^ (-(3 : ℝ) / 2) *
              (Real.exp (3 * β * (t - s)) *
                Real.exp (2 * β * (t - s) * (-(3 : ℝ) / 2))) := by
            rw [he0]; ring
        _ = _ := by ring
    have hvec : ‖u - Real.exp (-β * (t - s)) • w‖ ^ 2 =
        Real.exp (-2 * β * (t - s)) * ‖w - Real.exp (β * (t - s)) • u‖ ^ 2 := by
      have hrel : u - Real.exp (-β * (t - s)) • w =
          -(Real.exp (-β * (t - s)) • (w - Real.exp (β * (t - s)) • u)) := by
        rw [smul_sub, smul_smul, ← Real.exp_add]
        have h0 : -β * (t - s) + β * (t - s) = 0 := by ring
        rw [h0, Real.exp_zero, one_smul, neg_sub]
      rw [hrel, norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
        sq, ← Real.exp_add]
      congr 2
      ring
    have he_pos : Real.exp (2 * β * (t - s)) ≠ 0 := (Real.exp_pos _).ne'
    have hden_ne : 2 * β * D * (1 - Real.exp (-2 * β * (t - s))) ≠ 0 := by positivity
    have he2_inv : Real.exp (-2 * β * (t - s)) * Real.exp (2 * β * (t - s)) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    have hnorm : -‖u - Real.exp (-β * (t - s)) • w‖ ^ 2 /
        (2 * β * D * (1 - Real.exp (-2 * β * (t - s)))) =
        -‖w - Real.exp (β * (t - s)) • u‖ ^ 2 /
          (Real.exp (2 * β * (t - s)) * (2 * β * D * (1 - Real.exp (-2 * β * (t - s))))) := by
      rw [neg_div, neg_div, hvec]
      congr 1
      rw [div_eq_div_iff hden_ne (mul_ne_zero he_pos hden_ne)]
      calc Real.exp (-2 * β * (t - s)) * ‖w - Real.exp (β * (t - s)) • u‖ ^ 2 *
              (Real.exp (2 * β * (t - s)) * (2 * β * D * (1 - Real.exp (-2 * β * (t - s)))))
          = (Real.exp (-2 * β * (t - s)) * Real.exp (2 * β * (t - s))) *
              (‖w - Real.exp (β * (t - s)) • u‖ ^ 2 *
                (2 * β * D * (1 - Real.exp (-2 * β * (t - s))))) := by ring
        _ = _ := by rw [he2_inv]; ring
    rw [hsplit, hpow, hnorm]
    ring
  have hlap_v : laplacian (fun w ↦ ouVelTransitionPdf β D w u (t - s)) v =
      ((Real.exp (3 * β * τ) * c) * gaussKernel a_v x_v v) *
        (4 * ‖v - x_v‖ ^ 2 / a_v ^ 2 - 6 / a_v) := by
    rw [hv_rep, laplacian_const_mul_gaussKernel _ _ ha_v_ne, laplacian_gaussKernel ha_v_ne]
    ring
  have hgrad_v : grad (fun w ↦ ouVelTransitionPdf β D w u (t - s)) v =
      ((-2 / a_v) * ((Real.exp (3 * β * τ) * c) * gaussKernel a_v x_v v)) • (v - x_v) := by
    rw [hv_rep]
    apply vec3_ext <;>
      simp only [grad_apply_zero, grad_apply_one, grad_apply_two,
        partialDeriv_const_mul _ (differentiableAt_gaussKernel a_v x_v v),
        partialDeriv_gaussKernel ha_v_ne, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;> ring
  have hp_eq : (Real.exp (3 * β * τ) * c) * gaussKernel a_v x_v v =
      c * gaussKernel (a s) (μ s) u := by
    have h0 := (congrFun hv_rep v).symm
    simp only [ouVelTransitionPdf, gaussKernel_apply, c, a, μ, τ] at h0 ⊢
    have hsplit : 2 * Real.pi * β * D * (1 - Real.exp (-2 * β * (t - s))) =
        Real.pi * (2 * β * D * (1 - Real.exp (-2 * β * (t - s)))) := by ring
    rw [hsplit, rpow_pi_mul_neg_three_halves] at h0
    linarith [h0]
  have hnorm_rel : ‖v - x_v‖ ^ 2 = Real.exp (2 * β * τ) * ‖u - μ s‖ ^ 2 := by
    have hrel : v - x_v = -(Real.exp (β * τ) • (u - μ s)) := by
      dsimp [x_v, μ, τ]
      rw [smul_sub, smul_smul, ← Real.exp_add]
      have h0 : β * (t - s) + -β * (t - s) = 0 := by ring
      rw [h0, Real.exp_zero, one_smul, neg_sub]
    rw [hrel, norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      sq, ← Real.exp_add]
    congr 2
    ring
  have hinner_rel : inner ℝ v (v - x_v) =
      -Real.exp (β * τ) * inner ℝ (u - μ s) v := by
    have hrel : v - x_v = -(Real.exp (β * τ) • (u - μ s)) := by
      dsimp [x_v, μ, τ]
      rw [smul_sub, smul_smul, ← Real.exp_add]
      have h0 : β * (t - s) + -β * (t - s) = 0 := by ring
      rw [h0, Real.exp_zero, one_smul, neg_sub]
    rw [hrel, inner_neg_right, inner_smul_right, real_inner_comm]
    ring
  have h_eq_s : (fun s' ↦ ouVelTransitionPdf β D v u (t - s')) =
      fun s' ↦ c * gaussKernel (a s') (μ s') u := by
    ext s'
    simp only [ouVelTransitionPdf, gaussKernel_apply, c, a, μ]
    have hsplit : 2 * Real.pi * β * D * (1 - Real.exp (-2 * β * (t - s'))) =
        Real.pi * (2 * β * D * (1 - Real.exp (-2 * β * (t - s')))) := by ring
    rw [hsplit, rpow_pi_mul_neg_three_halves]
    ring
  rw [h_eq_s]
  convert hdt using 1
  rw [ouVelDiffusionGen_def]
  dsimp only
  rw [hlap_v, hgrad_v, hp_eq, inner_smul_right, hnorm_rel, hinner_rel, inner_smul_right]
  dsimp [a, a_v]
  have he2_eq : Real.exp (-2 * β * τ) = (Real.exp (2 * β * τ))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have he1_eq : Real.exp (-β * τ) = (Real.exp (β * τ))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have he2_sq : Real.exp (2 * β * τ) = Real.exp (β * τ) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have he2_pos : Real.exp (2 * β * τ) ≠ 0 := (Real.exp_pos _).ne'
  have he1_pos : Real.exp (β * τ) ≠ 0 := (Real.exp_pos _).ne'
  have hden_ne : 2 * β * D * (1 - Real.exp (-2 * β * τ)) ≠ 0 := by positivity
  have hden_sq : (2 * β * D * (1 - Real.exp (-2 * β * τ))) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
  rw [he2_eq] at hden_ne hden_sq ⊢
  rw [he2_sq] at hden_ne hden_sq ⊢
  rw [he1_eq]
  field_simp [hden_ne, hden_sq, he1_pos]
  ring

/-- Counterexample for Section 4.3, Eq. (48) of `arXiv:2302.10154v5`: replacing
$2\pi\beta D(1 - e^{-2\beta t})$ by $2\pi\beta D t$ in the Ornstein-Uhlenbeck prefactor disagrees
with the zero-magnetism specialization and violates the Fokker-Planck PDE at
$\beta = 1, D = 1, t = 1, \vec{v}_0 = \vec{0}, \vec{u} = \vec{0}$. -/
theorem errata_eq37_ou_prefactor :
    let compiled := fun (β D : ℝ) (v₀ u : Vec3) (t : ℝ) ↦
      (2 * Real.pi * β * D * t) ^ (-(3 : ℝ) / 2) *
        Real.exp (-‖u - Real.exp (-β * t) • v₀‖ ^ 2 / (2 * β * D * (1 - Real.exp (-2 * β * t))))
    compiled 1 1 0 0 1 ≠ velTransitionPdfFrictional 1 1 0 0 0 1 ∧
      ¬ HasDerivAt (fun s ↦ compiled 1 1 0 0 s)
        (1 ^ 2 * 1 * laplacian (fun w ↦ compiled 1 1 0 w 1) 0 +
          1 * div (fun w ↦ compiled 1 1 0 w 1 • w) 0) 1 := by
  dsimp only
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1sub_pos : 0 < 1 - Real.exp (-2) := by linarith
  have h1sub_ne_one : 1 - Real.exp (-2) ≠ 1 := by linarith
  refine ⟨?_, ?_⟩
  · simp only [velTransitionPdfFrictional, norm_zero, zero_sub, ne_eq,
      mul_one, div_one, zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div,
      Real.exp_zero, smul_zero, map_zero]
    intro heq
    have hpow := Real.rpow_left_inj (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (1 - Real.exp (-2)))
      (by norm_num : (-(3 : ℝ) / 2) ≠ 0)
    rw [hpow] at heq
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    exact h1sub_ne_one (mul_left_cancel₀ hpi (by linarith))
  · intro hderiv
    let c : ℝ → ℝ := fun s ↦ (2 * Real.pi * s) ^ (-(3 : ℝ) / 2)
    have hfun : (fun s ↦ (2 * Real.pi * 1 * 1 * s) ^ (-(3 : ℝ) / 2) *
        Real.exp (-‖(0 : Vec3) - Real.exp (-1 * s) • 0‖ ^ 2 /
          (2 * 1 * 1 * (1 - Real.exp (-2 * 1 * s))))) = c := by
      ext s; simp [c]
    rw [hfun] at hderiv
    have hc_deriv : HasDerivAt c
        ((-(3 : ℝ) / 2) * (2 * Real.pi * 1) ^ (-(3 : ℝ) / 2 - 1) * (2 * Real.pi)) 1 :=
      (Real.hasDerivAt_rpow_const (Or.inl (by positivity : 2 * Real.pi * 1 ≠ 0))).comp 1
        (by simpa using (hasDerivAt_id (1 : ℝ)).const_mul (2 * Real.pi))
    have hval := hderiv.unique hc_deriv
    have hlap : laplacian (fun w : Vec3 ↦ (2 * Real.pi * 1 * 1 * 1) ^ (-(3 : ℝ) / 2) *
        Real.exp (-‖w - Real.exp (-1 * 1) • 0‖ ^ 2 /
          (2 * 1 * 1 * (1 - Real.exp (-2 * 1 * 1))))) 0 =
        (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (-6 / (2 * (1 - Real.exp (-2)))) := by
      have hg : (fun w : Vec3 ↦ (2 * Real.pi * 1 * 1 * 1) ^ (-(3 : ℝ) / 2) *
          Real.exp (-‖w - Real.exp (-1 * 1) • 0‖ ^ 2 /
            (2 * 1 * 1 * (1 - Real.exp (-2 * 1 * 1))))) =
          fun w ↦ ((2 * Real.pi) ^ (-(3 : ℝ) / 2) /
            (2 * (1 - Real.exp (-2))) ^ (-(3 : ℝ) / 2)) *
            gaussKernel (2 * (1 - Real.exp (-2))) 0 w := by
        ext w
        simp only [gaussKernel, smul_zero, sub_zero, mul_one]
        have ha_ne : (2 * (1 - Real.exp (-2))) ^ (-(3 : ℝ) / 2) ≠ 0 :=
          (Real.rpow_pos_of_pos (by positivity) _).ne'
        field_simp [ha_ne]
      rw [hg, laplacian_const_mul_gaussKernel _ _ (by positivity),
        laplacian_gaussKernel (by positivity)]
      simp only [gaussKernel, sub_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
        zero_div, neg_zero, Real.exp_zero, mul_one]
      have ha_ne : (2 * (1 - Real.exp (-2))) ^ (-(3 : ℝ) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      field_simp [ha_ne]
      ring
    have hdiv0 : div (fun w : Vec3 ↦ ((2 * Real.pi * 1 * 1 * 1) ^ (-(3 : ℝ) / 2) *
        Real.exp (-‖w - Real.exp (-1 * 1) • 0‖ ^ 2 /
          (2 * 1 * 1 * (1 - Real.exp (-2 * 1 * 1))))) • w) 0 =
        3 * (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by
      have hg : (fun w : Vec3 ↦ (2 * Real.pi * 1 * 1 * 1) ^ (-(3 : ℝ) / 2) *
          Real.exp (-‖w - Real.exp (-1 * 1) • 0‖ ^ 2 /
            (2 * 1 * 1 * (1 - Real.exp (-2 * 1 * 1))))) =
          fun w ↦ ((2 * Real.pi) ^ (-(3 : ℝ) / 2) /
            (2 * (1 - Real.exp (-2))) ^ (-(3 : ℝ) / 2)) *
            gaussKernel (2 * (1 - Real.exp (-2))) 0 w := by
        ext w
        simp only [gaussKernel, smul_zero, sub_zero, mul_one]
        have ha_ne : (2 * (1 - Real.exp (-2))) ^ (-(3 : ℝ) / 2) ≠ 0 :=
          (Real.rpow_pos_of_pos (by positivity) _).ne'
        field_simp [ha_ne]
      have hd_p : DifferentiableAt ℝ (fun w : Vec3 ↦ (2 * Real.pi * 1 * 1 * 1) ^ (-(3 : ℝ) / 2) *
          Real.exp (-‖w - Real.exp (-1 * 1) • 0‖ ^ 2 /
            (2 * 1 * 1 * (1 - Real.exp (-2 * 1 * 1))))) 0 := by
        rw [hg]; exact (differentiableAt_gaussKernel _ 0 0).const_mul _
      have hdiv_id : div (fun w : Vec3 ↦ w) 0 = 3 := by
        rw [div_def, partialDeriv_coord, partialDeriv_coord, partialDeriv_coord]; norm_num
      rw [div_smul_eq hd_p (differentiableAt_coord 0 0) (differentiableAt_coord 1 0)
        (differentiableAt_coord 2 0), hdiv_id]
      simp
    rw [hlap, hdiv0] at hval
    have hrpow_split : (2 * Real.pi * 1) ^ (-(3 : ℝ) / 2 - 1) =
        (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * Real.pi)⁻¹ := by
      rw [mul_one, sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_neg_one]
    rw [hrpow_split] at hval
    have hp_ne : (2 * Real.pi) ^ (-(3 : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
    have h1sub_ne : 1 - Real.exp (-2) ≠ 0 := h1sub_pos.ne'
    have hrel : 3 * Real.exp (-2) = 1 := by
      have hcan := mul_left_cancel₀ hp_ne (by
        calc
          (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
              (1 ^ 2 * 1 * (-6 / (2 * (1 - Real.exp (-2)))) + 1 * 3) =
            -(3 : ℝ) / 2 * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * Real.pi)⁻¹) *
              (2 * Real.pi) := by linarith [hval]
          _ = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (-(3 : ℝ) / 2) := by
            field_simp [hpi_ne])
      field_simp [h1sub_ne] at hcan
      linarith
    have he2 : Real.exp 2 = 3 := by
      have hmul := congrArg (fun z ↦ Real.exp 2 * z) hrel
      rw [← mul_assoc, mul_comm (Real.exp 2) 3, mul_assoc, ← Real.exp_add] at hmul
      norm_num at hmul
      linarith
    have he1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
    have he2_gt : (4 : ℝ) < Real.exp 2 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    linarith

/-! ### Three-Dimensional Gaussian Unit Integrals, Curl Identity, and Parameter Consistency -/

/-- Exact spatial integral $\int_{\mathbb{R}^3} G_a(\vec{\mu}, \vec{x})\,d^3x = \pi^{3/2}$
for the unnormalized 3D Gaussian kernel with $a > 0$. -/
theorem integral_gaussKernel {a : ℝ} (ha : 0 < a) (μ : Vec3) :
    ∫ x : Vec3, gaussKernel a μ x = Real.pi ^ ((3 : ℝ) / 2) := by
  have hfun : (fun x : Vec3 ↦ gaussKernel a μ x) =
      fun x ↦ a ^ (-(3 : ℝ) / 2) * Real.exp (-a⁻¹ * ‖x - μ‖ ^ 2) := by
    ext x
    rw [gaussKernel_apply]
    congr 2
    ring
  rw [hfun, integral_const_mul,
    integral_sub_right_eq_self (fun x : Vec3 ↦ Real.exp (-a⁻¹ * ‖x‖ ^ 2)),
    GaussianFourier.integral_rexp_neg_mul_sq_norm (inv_pos.mpr ha)]
  have hfin : (Module.finrank ℝ Vec3 : ℝ) = 3 := by
    simp
  rw [hfin, div_inv_eq_mul, Real.mul_rpow Real.pi_pos.le ha.le, ← mul_assoc,
    mul_comm (a ^ (-(3 : ℝ) / 2)), mul_assoc, ← Real.rpow_add ha]
  norm_num

/-- Unit probability normalization $\int_{\mathbb{R}^3} p(\vec{v}_0, 0, \vec{u}, t)\,d^3u = 1$
for the frictionless magnetic velocity transition density ($q > 0, t > 0$). -/
theorem integral_velTransitionPdfFrictionless {q t : ℝ} (hq : 0 < q) (ht : 0 < t)
    (ωc : ℝ) (v₀ : Vec3) :
    ∫ u : Vec3, velTransitionPdfFrictionless q ωc v₀ u t = 1 := by
  have hfun : (fun u : Vec3 ↦ velTransitionPdfFrictionless q ωc v₀ u t) =
      fun u ↦ Real.pi ^ (-(3 : ℝ) / 2) *
        gaussKernel (4 * q * t) (Matrix.toEuclideanLin (rotMat (ωc * t)) v₀) u := by
    ext u
    rw [velTransitionPdfFrictionless_apply, gaussKernel_apply]
    have hsplit : 4 * Real.pi * q * t = Real.pi * (4 * q * t) := by ring
    rw [hsplit, rpow_pi_mul_neg_three_halves]
    ring
  rw [hfun, integral_const_mul, integral_gaussKernel (by positivity), ← Real.rpow_add Real.pi_pos]
  norm_num

/-- Unit probability normalization $\int_{\mathbb{R}^3} p(\vec{v}_0, 0, \vec{u}, t)\,d^3u = 1$
for the frictional magnetic velocity transition density ($q > 0, \beta > 0, t > 0$). -/
theorem integral_velTransitionPdfFrictional {q β t : ℝ} (hq : 0 < q) (hβ : 0 < β) (ht : 0 < t)
    (ωc : ℝ) (v₀ : Vec3) :
    ∫ u : Vec3, velTransitionPdfFrictional q β ωc v₀ u t = 1 := by
  have h1sub : 0 < 1 - Real.exp (-2 * β * t) := by
    rw [sub_pos, Real.exp_lt_one_iff]; nlinarith
  have hfun : (fun u : Vec3 ↦ velTransitionPdfFrictional q β ωc v₀ u t) =
      fun u ↦ Real.pi ^ (-(3 : ℝ) / 2) *
        gaussKernel (2 * (q / β) * (1 - Real.exp (-2 * β * t)))
          (Real.exp (-β * t) • Matrix.toEuclideanLin (rotMat (ωc * t)) v₀) u := by
    ext u
    rw [velTransitionPdfFrictional_apply, gaussKernel_apply]
    have hsplit : 2 * Real.pi * (q / β) * (1 - Real.exp (-2 * β * t)) =
        Real.pi * (2 * (q / β) * (1 - Real.exp (-2 * β * t))) := by ring
    rw [hsplit, rpow_pi_mul_neg_three_halves]
    ring
  rw [hfun, integral_const_mul, integral_gaussKernel (by positivity), ← Real.rpow_add Real.pi_pos]
  norm_num

/-- Unit probability normalization $\int_{\mathbb{R}^3} \rho_*(\vec{u})\,d^3u = 1$
for the stationary Maxwell-Boltzmann Gaussian density ($q > 0, \beta > 0$). -/
theorem integral_velStationaryPdf {q β : ℝ} (hq : 0 < q) (hβ : 0 < β) :
    ∫ u : Vec3, velStationaryPdf q β u = 1 := by
  have hfun : velStationaryPdf q β =
      fun u ↦ Real.pi ^ (-(3 : ℝ) / 2) * gaussKernel (2 * q / β) 0 u := by
    ext u
    simp only [velStationaryPdf, gaussKernel_apply, sub_zero]
    have hinv : β / (2 * Real.pi * q) = (Real.pi * (2 * q / β))⁻¹ := by
      field_simp [hq.ne', hβ.ne']
    have hneg32 : -((3 : ℝ) / 2) = -(3 : ℝ) / 2 := by ring
    rw [hinv, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), hneg32,
      rpow_pi_mul_neg_three_halves, mul_assoc]
    congr 2
    field_simp [hq.ne', hβ.ne']
  rw [hfun, integral_const_mul, integral_gaussKernel (by positivity), ← Real.rpow_add Real.pi_pos]
  norm_num

/-- Unit probability normalization
$\int_{\mathbb{R}^3} p_{\mathrm{OU}}(\vec{v}_0, 0, \vec{u}, t)\,d^3u = 1$
for the Ornstein-Uhlenbeck velocity transition density ($\beta > 0, D > 0, t > 0$). -/
theorem integral_ouVelTransitionPdf {β D t : ℝ} (hβ : 0 < β) (hD : 0 < D) (ht : 0 < t)
    (v₀ : Vec3) :
    ∫ u : Vec3, ouVelTransitionPdf β D v₀ u t = 1 := by
  have heq : (fun u : Vec3 ↦ ouVelTransitionPdf β D v₀ u t) =
      fun u ↦ velTransitionPdfFrictional (β ^ 2 * D) β 0 v₀ u t := by
    ext u; exact ouVelTransitionPdf_eq_frictional β D v₀ u t
  rw [heq]
  exact integral_velTransitionPdfFrictional (by positivity) hβ ht 0 v₀

/-- Curl-to-divergence identity in Section 4.1, Eq. (38) of `arXiv:2302.10154v5`:
$-\omega_c [\vec{\nabla}_{\vec{u}} \times (\vec{u}\rho)]_3 =
-\vec{\nabla}_{\vec{u}} \cdot (\rho \vec{F}_{\mathrm{rot}})$ for
$\vec{F}_{\mathrm{rot}}(\vec{u}) = \omega_c(u_2, -u_1, 0)$. -/
theorem omega_curl_z_eq_neg_div_velDriftFrictionless {ρ : Vec3 → ℝ} {u : Vec3}
    (hρ : DifferentiableAt ℝ ρ u) (ωc : ℝ) :
    -ωc * curl (fun w ↦ ρ w • w) u 2 =
      -div (fun w ↦ ρ w • velDriftFrictionless ωc w) u := by
  have hs0 : (fun y : Vec3 ↦ (ρ y • y) 0) = fun y ↦ ρ y * y 0 := funext fun _ ↦ rfl
  have hs1 : (fun y : Vec3 ↦ (ρ y • y) 1) = fun y ↦ ρ y * y 1 := funext fun _ ↦ rfl
  have hdF0 : DifferentiableAt ℝ (fun w ↦ velDriftFrictionless ωc w 0) u := by
    have : (fun w ↦ velDriftFrictionless ωc w 0) = fun w ↦ ωc * w 1 := by
      ext w; simp [velDriftFrictionless]
    rw [this]; exact (differentiableAt_coord 1 u).const_mul ωc
  have hdF1 : DifferentiableAt ℝ (fun w ↦ velDriftFrictionless ωc w 1) u := by
    have : (fun w ↦ velDriftFrictionless ωc w 1) = fun w ↦ (-ωc) * w 0 := by
      ext w; simp [velDriftFrictionless]
    rw [this]; exact (differentiableAt_coord 0 u).const_mul (-ωc)
  have hdF2 : DifferentiableAt ℝ (fun w ↦ velDriftFrictionless ωc w 2) u := by
    have : (fun w ↦ velDriftFrictionless ωc w 2) = fun _ ↦ (0 : ℝ) := by
      ext w; simp [velDriftFrictionless]
    rw [this]; exact differentiableAt_const 0
  rw [div_smul_eq hρ hdF0 hdF1 hdF2, div_velDriftFrictionless, zero_mul, zero_add,
    curl_apply_two, hs1, hs0,
    partialDeriv_mul hρ (differentiableAt_coord 1 u),
    partialDeriv_mul hρ (differentiableAt_coord 0 u),
    partialDeriv_coord, partialDeriv_coord,
    inner_eq_coord, velDriftFrictionless_apply,
    grad_apply_zero, grad_apply_one, grad_apply_two]
  simp only [↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero,
    vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  ring

/-- Counterexample for the Section 4.3 parameter typo (prose following Eq. (48) of
`arXiv:2302.10154v5`): under $D = q/\beta^2$, the stationary variance parameter is
$q/\beta = \beta D$, whereas $q/\beta^2 = D \ne \beta D$ whenever $\beta \ne 1$ and $D \ne 0$. -/
theorem errata_sec43_fluctuation_dissipation_typo {q β D : ℝ}
    (hD_def : D = q / β ^ 2) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hD0 : D ≠ 0) :
    q / β = β * D ∧ q / β ^ 2 ≠ β * D := by
  refine ⟨?_, ?_⟩
  · rw [hD_def]
    field_simp [hβ0]
  · rw [hD_def]
    intro heq
    have h1 : D = β * D := by rwa [← hD_def] at heq
    have : (1 - β) * D = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact hβ1 (by linarith)
    · exact hD0 h

end Papers.arxiv_2302_10154
