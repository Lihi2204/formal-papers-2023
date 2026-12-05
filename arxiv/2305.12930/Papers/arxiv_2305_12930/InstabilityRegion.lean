module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Dorchain, Riccardo Muolo, Timoteo
   Carletti, "Pattern reconstruction through generalized eigenvectors on defective networks",
   arXiv:2305.12930 (v2), https://arxiv.org/abs/2305.12930, DOI:
   https://doi.org/10.1209/0295-5075/acfbad. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12930.Linearization
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Brusselator Equilibrium and Turing Instability Region

This module formalizes the Brusselator reaction kinetics, homogeneous equilibrium analysis, and the
complex-plane Turing instability region $S_2(\Re\Lambda)(\Im\Lambda)^2 < -S_1(\Re\Lambda)$ for
two-species reaction–diffusion systems on directed networks.

## Main declarations

- `brusselatorF`, `brusselatorG`, `brusselatorEquilibrium`, `brusselator_equilibrium_iff`:
  Brusselator reaction kinetics and existence and uniqueness of the homogeneous equilibrium
  $(u_*, v_*) = (1, b / c)$ for $c \ne 0$.
- `brusselatorJacobian`, `hasDerivAt_brusselatorF_at_equilibrium`,
  `hasDerivAt_brusselatorG_at_equilibrium`, `hasDerivAt_brusselator_network_linearization`:
  exact Jacobian $\mathbf{J}_0 = \begin{pmatrix} b - 1 & c \\ -b & -c \end{pmatrix}$ at
  $(u_*, v_*)$ and connection to `hasDerivAt_reactionDiffusion_linearization`.
- `trace_brusselatorJacobian`, `det_brusselatorJacobian`, `brusselator_homogeneous_stable_iff`:
  trace $\mathrm{tr}(\mathbf{J}_0) = b - c - 1$, determinant $\det \mathbf{J}_0 = c$, and
  homogeneous stability criterion $b - c < 1$ for $c > 0$.
- `re_trace_dispersionMatrix`, `im_trace_dispersionMatrix`, `re_det_dispersionMatrix`,
  `im_det_dispersionMatrix`: real and imaginary parts of $\mathrm{tr}(\mathbf{M}(\zeta))$ and
  $\det(\mathbf{M}(\zeta))$ for $\mathbf{M}(\zeta) = \mathbf{J}_0 + \zeta \mathbf{D}$.
- `instabilityPolyS1`, `instabilityPolyS2`, `discriminant_re_im`,
  `exists_root_charpoly_re_pos_iff`, `exists_root_charpoly_re_pos_iff_of_trace_neg`,
  `exists_root_charpoly_re_pos_iff_of_trace_nonpos`:
  exact quartic and quadratic polynomials $S_1(x)$ and $S_2(x)$ characterizing eigenvalues with
  positive real part in the complex Laplacian-spectrum plane.
- `brusselator_benchmark_unstable_at_neg_four`: verification of homogeneous stability and Turing
  instability at $\Lambda^{(4)} = -4$ for $b = 3.92$, $c = 3$, $D_u = 0.2$, $D_v = 0.8$.

## Source correspondence

- `CarlettiEtAlV2.tex:226-247`: `brusselatorF`,
  `brusselatorG`, `brusselatorEquilibrium`, `brusselator_equilibrium_iff`, `brusselatorJacobian`,
  `hasDerivAt_brusselatorF_at_equilibrium`, `hasDerivAt_brusselatorG_at_equilibrium`,
  `trace_brusselatorJacobian`, `det_brusselatorJacobian`, `brusselator_homogeneous_stable_iff`.
- `CarlettiEtAlV2.tex:252`: `brusselator_benchmark_unstable_at_neg_four`.
- `CarlettiEtAlV2.tex:299-354`:
  `re_trace_dispersionMatrix`, `im_trace_dispersionMatrix`, `re_det_dispersionMatrix`,
  `im_det_dispersionMatrix`, `instabilityPolyS1`, `instabilityPolyS2`, `discriminant_re_im`,
  `exists_root_charpoly_re_pos_iff`, `exists_root_charpoly_re_pos_iff_of_trace_neg`,
  `exists_root_charpoly_re_pos_iff_of_trace_nonpos`.
-/

namespace Papers.arxiv_2305_12930

open scoped Polynomial Matrix

public section

section BrusselatorKinetics

/-- First species reaction term $f(u, v) = 1 - (b + 1) u + c u^2 v$ of the Brusselator model. -/
def brusselatorF {R : Type*} [CommRing R] (b c u v : R) : R :=
  1 - (b + 1) * u + c * u ^ 2 * v

/-- Unapplied definitional equation for `brusselatorF`. -/
theorem brusselatorF_def {R : Type*} [CommRing R] :
    brusselatorF (R := R) = fun b c u v ↦ 1 - (b + 1) * u + c * u ^ 2 * v := by rfl

/-- Evaluation of `brusselatorF`. -/
@[simp, grind =]
theorem brusselatorF_apply {R : Type*} [CommRing R] (b c u v : R) :
    brusselatorF b c u v = 1 - (b + 1) * u + c * u ^ 2 * v := by rfl

/-- Second species reaction term $g(u, v) = b u - c u^2 v$ of the Brusselator model. -/
def brusselatorG {R : Type*} [CommRing R] (b c u v : R) : R :=
  b * u - c * u ^ 2 * v

/-- Unapplied definitional equation for `brusselatorG`. -/
theorem brusselatorG_def {R : Type*} [CommRing R] :
    brusselatorG (R := R) = fun b c u v ↦ b * u - c * u ^ 2 * v := by rfl

/-- Evaluation of `brusselatorG`. -/
@[simp, grind =]
theorem brusselatorG_apply {R : Type*} [CommRing R] (b c u v : R) :
    brusselatorG b c u v = b * u - c * u ^ 2 * v := by rfl

/-- Homogeneous equilibrium $(u_*, v_*) = (1, b / c)$ of the Brusselator model. -/
def brusselatorEquilibrium {K : Type*} [Field K] (b c : K) : K × K :=
  (1, b / c)

/-- Definitional equation for `brusselatorEquilibrium`. -/
theorem brusselatorEquilibrium_def {K : Type*} [Field K] (b c : K) :
    brusselatorEquilibrium b c = (1, b / c) := by rfl

/-- First coordinate $u_* = 1$ of `brusselatorEquilibrium`. -/
@[simp, grind =]
theorem brusselatorEquilibrium_fst {K : Type*} [Field K] (b c : K) :
    (brusselatorEquilibrium b c).1 = 1 := by rfl

/-- Second coordinate $v_* = b / c$ of `brusselatorEquilibrium`. -/
@[simp, grind =]
theorem brusselatorEquilibrium_snd {K : Type*} [Field K] (b c : K) :
    (brusselatorEquilibrium b c).2 = b / c := by rfl

/-- **Existence and uniqueness of the Brusselator equilibrium**: for $c \ne 0$ in a field $K$,
$(u, v)$ is a root of $(f, g)$ if and only if $(u, v) = (1, b / c)$. -/
theorem brusselator_equilibrium_iff {K : Type*} [Field K] {b c : K} (hc : c ≠ 0) (u v : K) :
    brusselatorF b c u v = 0 ∧ brusselatorG b c u v = 0 ↔ u = 1 ∧ v = b / c := by
  constructor
  · rintro ⟨hf, hg⟩
    simp only [brusselatorF_apply, brusselatorG_apply] at hf hg
    have hu : u = 1 := by linear_combination -hf - hg
    subst hu
    have hcv : c * v = b := by linear_combination -hg
    exact ⟨rfl, (eq_div_iff hc).mpr (by linear_combination hcv)⟩
  · rintro ⟨rfl, rfl⟩
    simp only [brusselatorF_apply, brusselatorG_apply]
    constructor <;> · field_simp [hc]; ring

/-- Reaction Jacobian $\mathbf{J}_0 = \begin{pmatrix} b - 1 & c \\ -b & -c \end{pmatrix}$ of
the Brusselator model evaluated at the homogeneous equilibrium $(u_*, v_*) = (1, b / c)$. -/
def brusselatorJacobian {R : Type*} [Ring R] (b c : R) : Matrix (Fin 2) (Fin 2) R :=
  reactionJacobian (b - 1) c (-b) (-c)

/-- Definitional equation for `brusselatorJacobian`. -/
theorem brusselatorJacobian_def {R : Type*} [Ring R] (b c : R) :
    brusselatorJacobian b c = reactionJacobian (b - 1) c (-b) (-c) := by rfl

/-- Entrywise evaluation of `brusselatorJacobian`. -/
@[simp, grind =]
theorem brusselatorJacobian_apply {R : Type*} [Ring R] (b c : R) (i j : Fin 2) :
    brusselatorJacobian b c i j =
      match i, j with
      | 0, 0 => b - 1
      | 0, 1 => c
      | 1, 0 => -b
      | 1, 1 => -c := by rfl

private lemma hasDerivAt_brusselatorCubic (b : ℝ) {c : ℝ} (hc : c ≠ 0) (du dv : ℝ) :
    HasDerivAt (fun ε ↦ c * (1 + ε * du) ^ 2 * (b / c + ε * dv))
      (2 * b * du + c * dv) 0 := by
  have hu : HasDerivAt (fun ε : ℝ ↦ 1 + ε * du) du 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const du).const_add 1
  have hv : HasDerivAt (fun ε : ℝ ↦ b / c + ε * dv) dv 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dv).const_add (b / c)
  have hu2 : HasDerivAt (fun ε : ℝ ↦ (1 + ε * du) ^ 2) (2 * du) 0 := by
    simpa using hu.fun_pow 2
  have hprod : HasDerivAt (fun ε : ℝ ↦ (1 + ε * du) ^ 2 * (b / c + ε * dv))
      (2 * du * (b / c) + 1 ^ 2 * dv) 0 := by
    simpa using hu2.fun_mul hv
  have hcmul : HasDerivAt (fun ε : ℝ ↦ c * ((1 + ε * du) ^ 2 * (b / c + ε * dv)))
      (c * (2 * du * (b / c) + 1 ^ 2 * dv)) 0 := hprod.const_mul c
  refine (hcmul.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Filter.Eventually.of_forall fun ε ↦ by ring
  · field_simp [hc]

/-- Directional derivative of `brusselatorF b c` at the homogeneous equilibrium $(1, b / c)$. -/
theorem hasDerivAt_brusselatorF_at_equilibrium {b c : ℝ} (hc : c ≠ 0) (du dv : ℝ) :
    HasDerivAt (fun ε ↦ brusselatorF b c (1 + ε * du) (b / c + ε * dv))
      ((b - 1) * du + c * dv) 0 := by
  have hu : HasDerivAt (fun ε : ℝ ↦ 1 + ε * du) du 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const du).const_add 1
  have hlin : HasDerivAt (fun ε : ℝ ↦ 1 - (b + 1) * (1 + ε * du)) (-((b + 1) * du)) 0 := by
    simpa using (hu.const_mul (b + 1)).const_sub 1
  have hsum := hlin.fun_add (hasDerivAt_brusselatorCubic b hc du dv)
  refine hsum.congr_deriv ?_
  ring

/-- Directional derivative of `brusselatorG b c` at the homogeneous equilibrium $(1, b / c)$. -/
theorem hasDerivAt_brusselatorG_at_equilibrium {b c : ℝ} (hc : c ≠ 0) (du dv : ℝ) :
    HasDerivAt (fun ε ↦ brusselatorG b c (1 + ε * du) (b / c + ε * dv))
      ((-b) * du + (-c) * dv) 0 := by
  have hu : HasDerivAt (fun ε : ℝ ↦ 1 + ε * du) du 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const du).const_add 1
  have hlin : HasDerivAt (fun ε : ℝ ↦ b * (1 + ε * du)) (b * du) 0 := hu.const_mul b
  have hdiff := hlin.fun_sub (hasDerivAt_brusselatorCubic b hc du dv)
  refine hdiff.congr_deriv ?_
  ring

/-- Directional linearization of the full networked Brusselator system at $(1, b / c)$ equals the
Kronecker operator `turingOperator (directedLaplacian A) (brusselatorJacobian b c) ...`. -/
theorem hasDerivAt_brusselator_network_linearization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b c : ℝ} (hc : c ≠ 0) (du dv : ι → ℝ) (D_u D_v : ℝ) (A : Matrix ι ι ℝ) :
    HasDerivAt
      (fun ε ↦ reactionDiffusionRHS (brusselatorF b c) (brusselatorG b c) D_u D_v A
        (fun i ↦ 1 + ε * du i) (fun i ↦ b / c + ε * dv i))
      ((packPerturbation ι).symm
        (turingOperator (directedLaplacian A) (brusselatorJacobian b c)
          (diffusionMatrix D_u D_v) *ᵥ packPerturbation ι (du, dv))) 0 :=
  hasDerivAt_reactionDiffusion_linearization du dv D_u D_v A
    (fun i ↦ hasDerivAt_brusselatorF_at_equilibrium hc (du i) (dv i))
    (fun i ↦ hasDerivAt_brusselatorG_at_equilibrium hc (du i) (dv i))

/-- Trace of the Brusselator reaction Jacobian: $\mathrm{tr}(\mathbf{J}_0) = b - c - 1$. -/
@[simp]
theorem trace_brusselatorJacobian {R : Type*} [Ring R] (b c : R) :
    (brusselatorJacobian b c).trace = b - c - 1 := by
  simp only [brusselatorJacobian, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
    reactionJacobian_apply]
  abel

/-- Determinant of the Brusselator reaction Jacobian: $\det(\mathbf{J}_0) = c$. -/
@[simp]
theorem det_brusselatorJacobian {R : Type*} [CommRing R] (b c : R) :
    (brusselatorJacobian b c).det = c := by
  rw [Matrix.det_fin_two]
  simp only [brusselatorJacobian_apply]
  ring

/-- **Homogeneous stability of the Brusselator equilibrium**: for $c > 0$,
$\mathrm{tr}(\mathbf{J}_0) < 0$ and $\det(\mathbf{J}_0) > 0$ if and only if $b - c < 1$. -/
theorem brusselator_homogeneous_stable_iff {b c : ℝ} (hc : 0 < c) :
    (brusselatorJacobian b c).trace < 0 ∧ 0 < (brusselatorJacobian b c).det ↔ b - c < 1 := by
  rw [trace_brusselatorJacobian, det_brusselatorJacobian]
  exact ⟨fun ⟨htr, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, hc⟩⟩

end BrusselatorKinetics

section ComplexInstabilityRegion

private noncomputable def complexDispersion (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (D_u D_v : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  dispersionMatrix (J₀.map Complex.ofReal) ((diffusionMatrix D_u D_v).map Complex.ofReal) ζ

private lemma complexDispersion_apply (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (D_u D_v : ℝ) (ζ : ℂ) (i j : Fin 2) :
    complexDispersion J₀ D_u D_v ζ i j =
      (J₀ i j : ℂ) + ζ * ((diffusionMatrix D_u D_v i j : ℝ) : ℂ) := by
  simp only [complexDispersion, dispersionMatrix_apply, Matrix.map_apply]

private lemma trace_complexDispersion (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (D_u D_v : ℝ) (ζ : ℂ) :
    (complexDispersion J₀ D_u D_v ζ).trace =
      (J₀.trace : ℂ) + ((D_u + D_v : ℝ) : ℂ) * ζ := by
  simp only [complexDispersion, dispersionMatrix_apply, Matrix.trace, Matrix.diag,
    Fin.sum_univ_two, Matrix.map_apply, diffusionMatrix_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero, Complex.ofReal_add]
  ring

/-- Real part of $\mathrm{tr}(\mathbf{M}(\zeta))$ for
$\mathbf{M}(\zeta) = \mathbf{J}_0 + \zeta \mathbf{D}$. -/
theorem re_trace_dispersionMatrix (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (D_u D_v : ℝ) (ζ : ℂ) :
    (dispersionMatrix (J₀.map Complex.ofReal)
      ((diffusionMatrix D_u D_v).map Complex.ofReal) ζ).trace.re =
      J₀.trace + (D_u + D_v) * ζ.re := by
  change (complexDispersion J₀ D_u D_v ζ).trace.re = _
  rw [trace_complexDispersion]
  simp

/-- Imaginary part of $\mathrm{tr}(\mathbf{M}(\zeta))$ for
$\mathbf{M}(\zeta) = \mathbf{J}_0 + \zeta \mathbf{D}$. -/
theorem im_trace_dispersionMatrix (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (D_u D_v : ℝ) (ζ : ℂ) :
    (dispersionMatrix (J₀.map Complex.ofReal)
      ((diffusionMatrix D_u D_v).map Complex.ofReal) ζ).trace.im =
      (D_u + D_v) * ζ.im := by
  change (complexDispersion J₀ D_u D_v ζ).trace.im = _
  rw [trace_complexDispersion]
  simp

private lemma det_complexDispersion (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (D_u D_v : ℝ) (ζ : ℂ) :
    (complexDispersion J₀ D_u D_v ζ).det =
      (J₀.det : ℂ) + ((J₀ 0 0 * D_v + J₀ 1 1 * D_u : ℝ) : ℂ) * ζ +
        ((D_u * D_v : ℝ) : ℂ) * ζ ^ 2 := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp [complexDispersion_apply]
  ring

/-- Real part of $\det(\mathbf{M}(\zeta))$ for
$\mathbf{M}(\zeta) = \mathbf{J}_0 + \zeta \mathbf{D}$. -/
theorem re_det_dispersionMatrix (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (D_u D_v : ℝ) (ζ : ℂ) :
    (dispersionMatrix (J₀.map Complex.ofReal)
      ((diffusionMatrix D_u D_v).map Complex.ofReal) ζ).det.re =
      J₀.det + (J₀ 0 0 * D_v + J₀ 1 1 * D_u) * ζ.re +
        D_u * D_v * (ζ.re ^ 2 - ζ.im ^ 2) := by
  change (complexDispersion J₀ D_u D_v ζ).det.re = _
  rw [det_complexDispersion]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero, sq]

/-- Imaginary part of $\det(\mathbf{M}(\zeta))$ for
$\mathbf{M}(\zeta) = \mathbf{J}_0 + \zeta \mathbf{D}$. -/
theorem im_det_dispersionMatrix (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (D_u D_v : ℝ) (ζ : ℂ) :
    (dispersionMatrix (J₀.map Complex.ofReal)
      ((diffusionMatrix D_u D_v).map Complex.ofReal) ζ).det.im =
      (J₀ 0 0 * D_v + J₀ 1 1 * D_u) * ζ.im +
        2 * D_u * D_v * ζ.re * ζ.im := by
  change (complexDispersion J₀ D_u D_v ζ).det.im = _
  rw [det_complexDispersion]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
    add_zero, sq]
  ring

/-- Quartic polynomial $S_1(x) = C_{14} x^4 + C_{13} x^3 + C_{12} x^2 + C_{11} x + C_{10}$
defining the Turing instability boundary in the complex plane. -/
noncomputable def instabilityPolyS1 (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (D_u D_v : ℝ) :
    Polynomial ℝ :=
  Polynomial.C (D_u * D_v * (D_u + D_v) ^ 2) * Polynomial.X ^ 4 +
  Polynomial.C ((D_u + D_v) ^ 2 * (J₀ 0 0 * D_v + J₀ 1 1 * D_u) +
    2 * J₀.trace * D_u * D_v * (D_u + D_v)) * Polynomial.X ^ 3 +
  Polynomial.C (J₀.det * (D_u + D_v) ^ 2 + J₀.trace ^ 2 * D_u * D_v +
    2 * J₀.trace * (D_u + D_v) * (J₀ 0 0 * D_v + J₀ 1 1 * D_u)) * Polynomial.X ^ 2 +
  Polynomial.C (2 * J₀.trace * (D_u + D_v) * J₀.det +
    J₀.trace ^ 2 * (J₀ 0 0 * D_v + J₀ 1 1 * D_u)) * Polynomial.X +
  Polynomial.C (J₀.det * J₀.trace ^ 2)

/-- Definitional equation for `instabilityPolyS1`. -/
theorem instabilityPolyS1_def (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (D_u D_v : ℝ) :
    instabilityPolyS1 J₀ D_u D_v =
      Polynomial.C (D_u * D_v * (D_u + D_v) ^ 2) * Polynomial.X ^ 4 +
      Polynomial.C ((D_u + D_v) ^ 2 * (J₀ 0 0 * D_v + J₀ 1 1 * D_u) +
        2 * J₀.trace * D_u * D_v * (D_u + D_v)) * Polynomial.X ^ 3 +
      Polynomial.C (J₀.det * (D_u + D_v) ^ 2 + J₀.trace ^ 2 * D_u * D_v +
        2 * J₀.trace * (D_u + D_v) * (J₀ 0 0 * D_v + J₀ 1 1 * D_u)) * Polynomial.X ^ 2 +
      Polynomial.C (2 * J₀.trace * (D_u + D_v) * J₀.det +
        J₀.trace ^ 2 * (J₀ 0 0 * D_v + J₀ 1 1 * D_u)) * Polynomial.X +
      Polynomial.C (J₀.det * J₀.trace ^ 2) := by rfl

/-- Evaluation of `instabilityPolyS1` at a real point $x = \Re\zeta$. -/
@[simp, grind =]
theorem instabilityPolyS1_eval (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (D_u D_v x : ℝ) :
    (instabilityPolyS1 J₀ D_u D_v).eval x =
      D_u * D_v * (D_u + D_v) ^ 2 * x ^ 4 +
      ((D_u + D_v) ^ 2 * (J₀ 0 0 * D_v + J₀ 1 1 * D_u) +
        2 * J₀.trace * D_u * D_v * (D_u + D_v)) * x ^ 3 +
      (J₀.det * (D_u + D_v) ^ 2 + J₀.trace ^ 2 * D_u * D_v +
        2 * J₀.trace * (D_u + D_v) * (J₀ 0 0 * D_v + J₀ 1 1 * D_u)) * x ^ 2 +
      (2 * J₀.trace * (D_u + D_v) * J₀.det +
        J₀.trace ^ 2 * (J₀ 0 0 * D_v + J₀ 1 1 * D_u)) * x +
      J₀.det * J₀.trace ^ 2 := by simp [instabilityPolyS1]

/-- Quadratic polynomial $S_2(x) = C_{22} x^2 + C_{21} x + C_{20}$ multiplying $(\Im\Lambda)^2$
in the Turing instability boundary $S_2(\Re\Lambda)(\Im\Lambda)^2 < -S_1(\Re\Lambda)$. -/
noncomputable def instabilityPolyS2 (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (D_u D_v : ℝ) :
    Polynomial ℝ :=
  Polynomial.C (D_u * D_v * (D_u - D_v) ^ 2) * Polynomial.X ^ 2 +
  Polynomial.C ((J₀ 0 0 * D_v + J₀ 1 1 * D_u) * (D_u - D_v) ^ 2) * Polynomial.X +
  Polynomial.C (J₀ 0 0 * J₀ 1 1 * (D_u - D_v) ^ 2)

/-- Definitional equation for `instabilityPolyS2`. -/
theorem instabilityPolyS2_def (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (D_u D_v : ℝ) :
    instabilityPolyS2 J₀ D_u D_v =
      Polynomial.C (D_u * D_v * (D_u - D_v) ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C ((J₀ 0 0 * D_v + J₀ 1 1 * D_u) * (D_u - D_v) ^ 2) * Polynomial.X +
      Polynomial.C (J₀ 0 0 * J₀ 1 1 * (D_u - D_v) ^ 2) := by rfl

/-- Evaluation of `instabilityPolyS2` at a real point $x = \Re\zeta$. -/
@[simp, grind =]
theorem instabilityPolyS2_eval (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (D_u D_v x : ℝ) :
    (instabilityPolyS2 J₀ D_u D_v).eval x =
      D_u * D_v * (D_u - D_v) ^ 2 * x ^ 2 +
      (J₀ 0 0 * D_v + J₀ 1 1 * D_u) * (D_u - D_v) ^ 2 * x +
      J₀ 0 0 * J₀ 1 1 * (D_u - D_v) ^ 2 := by simp [instabilityPolyS2]

/-- **Discriminant identity for the complex dispersion matrix**: for
$\mathbf{M} = \mathbf{J}_0 + \zeta \mathbf{D}$, the real and imaginary parts of
$\Delta = (\mathrm{tr}\,\mathbf{M})^2 - 4\det\mathbf{M}$ equal $A$ and $B$ respectively, and
$B^2 - 4(\Re\mathrm{tr}\,\mathbf{M})^2\bigl((\Re\mathrm{tr}\,\mathbf{M})^2 - A\bigr) =
-16\bigl(S_2(\Re\zeta)(\Im\zeta)^2 + S_1(\Re\zeta)\bigr)$. -/
theorem discriminant_re_im (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (D_u D_v : ℝ) (ζ : ℂ) :
    let M := dispersionMatrix (J₀.map Complex.ofReal)
      ((diffusionMatrix D_u D_v).map Complex.ofReal) ζ
    let A := M.trace.re ^ 2 - M.trace.im ^ 2 - 4 * M.det.re
    let B := 2 * M.trace.re * M.trace.im - 4 * M.det.im
    (M.trace ^ 2 - 4 * M.det).re = A ∧
    (M.trace ^ 2 - 4 * M.det).im = B ∧
    B ^ 2 - 4 * M.trace.re ^ 2 * (M.trace.re ^ 2 - A) =
      -16 * ((instabilityPolyS2 J₀ D_u D_v).eval ζ.re * ζ.im ^ 2 +
        (instabilityPolyS1 J₀ D_u D_v).eval ζ.re) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [Complex.sub_re, sq, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero]
  · simp only [Complex.sub_im, sq, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      add_zero]
    ring
  · rw [re_trace_dispersionMatrix, im_trace_dispersionMatrix, re_det_dispersionMatrix,
      im_det_dispersionMatrix, instabilityPolyS2_eval, instabilityPolyS1_eval]
    have htr : J₀.trace = J₀ 0 0 + J₀ 1 1 := by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [Matrix.det_fin_two J₀, htr]
    ring

private lemma exists_complex_sq (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  let r : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hr_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : 0 ≤ (r + z.re) / 2 := by
    nlinarith [sq_nonneg z.im, Real.sqrt_nonneg (z.re ^ 2 + z.im ^ 2)]
  have h2 : 0 ≤ (r - z.re) / 2 := by
    nlinarith [sq_nonneg z.im, Real.sqrt_nonneg (z.re ^ 2 + z.im ^ 2)]
  let u : ℝ := Real.sqrt ((r + z.re) / 2)
  let v₀ : ℝ := Real.sqrt ((r - z.re) / 2)
  let v : ℝ := if 0 ≤ z.im then v₀ else -v₀
  have hu2 : u ^ 2 = (r + z.re) / 2 := Real.sq_sqrt h1
  have hv02 : v₀ ^ 2 = (r - z.re) / 2 := Real.sq_sqrt h2
  have hv2 : v ^ 2 = (r - z.re) / 2 := by dsimp only [v]; split_ifs <;> simp [hv02]
  have huv0_sq : (2 * u * v₀) ^ 2 = z.im ^ 2 := by
    calc (2 * u * v₀) ^ 2 = 4 * u ^ 2 * v₀ ^ 2 := by ring
      _ = 4 * ((r + z.re) / 2) * ((r - z.re) / 2) := by rw [hu2, hv02]
      _ = z.im ^ 2 := by linarith
  have huv0_nonneg : 0 ≤ 2 * u * v₀ :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  refine ⟨⟨u, v⟩, Complex.ext (by simp only [sq, Complex.mul_re]; linarith) ?_⟩
  simp only [sq, Complex.mul_im]
  dsimp only [v]
  split_ifs with him <;> nlinarith

private lemma exists_root_charpoly_fin_two_re_pos_iff (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hτ : M.trace.re ≠ 0) :
    (∃ μ : ℂ, M.charpoly.IsRoot μ ∧ 0 < μ.re) ↔
      0 < M.trace.re ∨
        let A := M.trace.re ^ 2 - M.trace.im ^ 2 - 4 * M.det.re
        let B := 2 * M.trace.re * M.trace.im - 4 * M.det.im
        0 < B ^ 2 - 4 * M.trace.re ^ 2 * (M.trace.re ^ 2 - A) := by
  dsimp only
  obtain ⟨w₀, hw₀⟩ := exists_complex_sq (M.trace ^ 2 - 4 * M.det)
  have hw₀_re : w₀.re ^ 2 - w₀.im ^ 2 = M.trace.re ^ 2 - M.trace.im ^ 2 - 4 * M.det.re := by
    have h := congr_arg Complex.re hw₀
    simp only [sq, Complex.mul_re, Complex.sub_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero] at h
    linarith
  have hw₀_im : 2 * w₀.re * w₀.im = 2 * M.trace.re * M.trace.im - 4 * M.det.im := by
    have h := congr_arg Complex.im hw₀
    simp only [sq, Complex.mul_im, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      add_zero] at h
    linarith
  have hfac :
      (2 * M.trace.re * M.trace.im - 4 * M.det.im) ^ 2 -
        4 * M.trace.re ^ 2 *
          (M.trace.re ^ 2 - (M.trace.re ^ 2 - M.trace.im ^ 2 - 4 * M.det.re)) =
      4 * (w₀.re ^ 2 - M.trace.re ^ 2) * (M.trace.re ^ 2 + w₀.im ^ 2) := by
    rw [← hw₀_re, ← hw₀_im]; ring
  have hroot_iff :
      (∃ μ : ℂ, M.charpoly.IsRoot μ ∧ 0 < μ.re) ↔
        0 < M.trace.re + w₀.re ∨ 0 < M.trace.re - w₀.re := by
    constructor
    · rintro ⟨μ, hμ, hre⟩
      rw [Matrix.charpoly_fin_two, Polynomial.IsRoot.def] at hμ
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C] at hμ
      have hsq : (2 * μ - M.trace - w₀) * (2 * μ - M.trace + w₀) = 0 := by
        linear_combination 4 * hμ - hw₀
      rcases mul_eq_zero.mp hsq with h1 | h2
      · have h1' := congr_arg Complex.re h1
        simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
          sub_zero, Complex.zero_re] at h1'
        exact Or.inl (by linarith)
      · have h2' := congr_arg Complex.re h2
        simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
          Complex.im_ofNat, zero_mul, sub_zero, Complex.zero_re] at h2'
        exact Or.inr (by linarith)
    · rintro (hpos | hneg)
      · refine ⟨(M.trace + w₀) / 2, ?_, by simp only [Complex.div_ofNat, Complex.add_re]; linarith⟩
        rw [Matrix.charpoly_fin_two, Polynomial.IsRoot.def]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
        linear_combination (1 / 4 : ℂ) * hw₀
      · refine ⟨(M.trace - w₀) / 2, ?_, by simp only [Complex.div_ofNat, Complex.sub_re]; linarith⟩
        rw [Matrix.charpoly_fin_two, Polynomial.IsRoot.def]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
        linear_combination (1 / 4 : ℂ) * hw₀
  rw [hroot_iff, hfac]
  rcases lt_trichotomy 0 M.trace.re with hgt | heq | hlt
  · constructor
    · intro _; exact Or.inl hgt
    · intro _
      by_cases hw : 0 ≤ w₀.re
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  · exact absurd heq.symm hτ
  · have hnotpos : ¬ 0 < M.trace.re := not_lt.mpr (le_of_lt hlt)
    have hpos_sum : 0 < M.trace.re ^ 2 + w₀.im ^ 2 := by
      have : 0 < M.trace.re ^ 2 := sq_pos_of_neg hlt
      positivity
    constructor
    · rintro (h1 | h2)
      · exact Or.inr (mul_pos (mul_pos (by norm_num) (by nlinarith)) hpos_sum)
      · exact Or.inr (mul_pos (mul_pos (by norm_num) (by nlinarith)) hpos_sum)
    · rintro (h1 | hprod)
      · exact absurd h1 hnotpos
      · have hw2 : M.trace.re ^ 2 < w₀.re ^ 2 := by nlinarith
        by_cases hw : 0 ≤ w₀.re
        · exact Or.inl (by nlinarith)
        · exact Or.inr (by nlinarith)

/-- **Complex-plane Turing instability characterization**: when $\Re\mathrm{tr}(\mathbf{M}(\zeta))
\ne 0$, the dispersion matrix $\mathbf{M}(\zeta) = \mathbf{J}_0 + \zeta \mathbf{D}$ has an
eigenvalue with strictly positive real part if and only if $\Re\mathrm{tr}(\mathbf{M}(\zeta)) > 0$
or $S_2(\Re\zeta)(\Im\zeta)^2 < -S_1(\Re\zeta)$. -/
theorem exists_root_charpoly_re_pos_iff (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (D_u D_v : ℝ) (ζ : ℂ)
    (hτ : (dispersionMatrix (J₀.map Complex.ofReal)
      ((diffusionMatrix D_u D_v).map Complex.ofReal) ζ).trace.re ≠ 0) :
    (∃ μ : ℂ, (dispersionMatrix (J₀.map Complex.ofReal)
      ((diffusionMatrix D_u D_v).map Complex.ofReal) ζ).charpoly.IsRoot μ ∧ 0 < μ.re) ↔
      0 < (dispersionMatrix (J₀.map Complex.ofReal)
        ((diffusionMatrix D_u D_v).map Complex.ofReal) ζ).trace.re ∨
      (instabilityPolyS2 J₀ D_u D_v).eval ζ.re * ζ.im ^ 2 <
        -(instabilityPolyS1 J₀ D_u D_v).eval ζ.re := by
  rw [exists_root_charpoly_fin_two_re_pos_iff _ hτ]
  dsimp only
  obtain ⟨_, _, hdisc⟩ := discriminant_re_im J₀ D_u D_v ζ
  rw [hdisc]
  constructor <;> rintro (h1 | h2)
  · exact Or.inl h1
  · exact Or.inr (by linarith)
  · exact Or.inl h1
  · exact Or.inr (by linarith)

/-- **Polynomial Turing instability region**: when
$\Re\mathrm{tr}(\mathbf{M}(\zeta)) < 0$, $\mathbf{M}(\zeta)$ has an unstable eigenvalue
($\Re\mu > 0$) if and only if $S_2(\Re\zeta)(\Im\zeta)^2 < -S_1(\Re\zeta)$. -/
theorem exists_root_charpoly_re_pos_iff_of_trace_neg (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (D_u D_v : ℝ) (ζ : ℂ)
    (hτ : (dispersionMatrix (J₀.map Complex.ofReal)
      ((diffusionMatrix D_u D_v).map Complex.ofReal) ζ).trace.re < 0) :
    (∃ μ : ℂ, (dispersionMatrix (J₀.map Complex.ofReal)
      ((diffusionMatrix D_u D_v).map Complex.ofReal) ζ).charpoly.IsRoot μ ∧ 0 < μ.re) ↔
      (instabilityPolyS2 J₀ D_u D_v).eval ζ.re * ζ.im ^ 2 <
        -(instabilityPolyS1 J₀ D_u D_v).eval ζ.re := by
  rw [exists_root_charpoly_re_pos_iff J₀ D_u D_v ζ (ne_of_lt hτ)]
  exact or_iff_right (not_lt.mpr (le_of_lt hτ))

/-- **Polynomial Turing instability region for a stable reaction Jacobian**: when
$\mathrm{tr}(\mathbf{J}_0) < 0$, $D_u + D_v \ge 0$, and $\Re\zeta \le 0$, $\mathbf{M}(\zeta)$ has
an eigenvalue with $\Re\mu > 0$ if and only if
$S_2(\Re\zeta)(\Im\zeta)^2 < -S_1(\Re\zeta)$. -/
theorem exists_root_charpoly_re_pos_iff_of_trace_nonpos (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (D_u D_v : ℝ) (ζ : ℂ) (hJ : J₀.trace < 0) (hD : 0 ≤ D_u + D_v) (hζ : ζ.re ≤ 0) :
    (∃ μ : ℂ, (dispersionMatrix (J₀.map Complex.ofReal)
      ((diffusionMatrix D_u D_v).map Complex.ofReal) ζ).charpoly.IsRoot μ ∧ 0 < μ.re) ↔
      (instabilityPolyS2 J₀ D_u D_v).eval ζ.re * ζ.im ^ 2 <
        -(instabilityPolyS1 J₀ D_u D_v).eval ζ.re := by
  apply exists_root_charpoly_re_pos_iff_of_trace_neg
  rw [re_trace_dispersionMatrix]
  nlinarith

/-- **Brusselator Turing instability benchmark**: for the Brusselator model with
$b = 3.92$, $c = 3$, $D_u = 0.2$, $D_v = 0.8$, the homogeneous equilibrium is stable
($\mathrm{tr}\,\mathbf{J}_0 < 0$ and $\det\mathbf{J}_0 > 0$) while the Laplacian eigenvalue
$\Lambda^{(4)} = -4$ lies strictly inside the Turing instability region
$S_2(\Re\Lambda)(\Im\Lambda)^2 < -S_1(\Re\Lambda)$, yielding an eigenvalue $\mu$ of
$\mathbf{M}(-4)$ with $\Re\mu > 0$. -/
theorem brusselator_benchmark_unstable_at_neg_four :
    let J₀ := brusselatorJacobian (392 / 100 : ℝ) 3
    let D_u : ℝ := 1 / 5
    let D_v : ℝ := 4 / 5
    J₀.trace < 0 ∧ 0 < J₀.det ∧
      (instabilityPolyS2 J₀ D_u D_v).eval (-4) * 0 ^ 2 <
        -(instabilityPolyS1 J₀ D_u D_v).eval (-4) ∧
      ∃ μ : ℂ,
        (dispersionMatrix (J₀.map Complex.ofReal)
          ((diffusionMatrix D_u D_v).map Complex.ofReal) (-4)).charpoly.IsRoot μ ∧ 0 < μ.re := by
  have htr : (brusselatorJacobian (392 / 100 : ℝ) 3).trace < 0 := by
    rw [trace_brusselatorJacobian]
    norm_num
  have hdet : 0 < (brusselatorJacobian (392 / 100 : ℝ) 3).det := by
    rw [det_brusselatorJacobian]
    norm_num
  have hpoly :
      (instabilityPolyS2 (brusselatorJacobian (392 / 100 : ℝ) 3) (1 / 5) (4 / 5)).eval (-4) *
        0 ^ 2 <
      -(instabilityPolyS1 (brusselatorJacobian (392 / 100 : ℝ) 3) (1 / 5) (4 / 5)).eval (-4) := by
    simp only [instabilityPolyS2_eval, instabilityPolyS1_eval, trace_brusselatorJacobian,
      det_brusselatorJacobian, brusselatorJacobian_apply]
    norm_num
  refine ⟨htr, hdet, hpoly, ?_⟩
  exact (exists_root_charpoly_re_pos_iff_of_trace_nonpos
    (brusselatorJacobian (392 / 100 : ℝ) 3) (1 / 5) (4 / 5) (-4)
    htr (by norm_num) (by simp)).mpr (by simpa using hpoly)

/-- Concrete witness refuting the typographic formula
$B = 2\,\Re\mathrm{tr}(\mathbf{M})\,\Im\mathrm{tr}(\mathbf{M}) - 4\,\Re\det(\mathbf{M})$ printed
at `CarlettiEtAlV2.tex:321` under the standing Brusselator assumptions
($b = 3.92, c = 3, D_u = 0.2, D_v = 0.8$) and non-real Laplacian eigenvalue $\zeta = -4 + i$:
the true imaginary part $(\mathrm{tr}(\mathbf{M})^2 - 4\det\mathbf{M}).\mathrm{im}$ equals
$2\,\Re\mathrm{tr}(\mathbf{M})\,\Im\mathrm{tr}(\mathbf{M}) - 4\,\Im\det(\mathbf{M})$ and differs
from the printed expression using $\Re\det(\mathbf{M})$. -/
theorem complex_discriminant_B_counterexample :
    let J₀ := brusselatorJacobian (392 / 100 : ℝ) 3
    let M := dispersionMatrix (J₀.map Complex.ofReal)
      ((diffusionMatrix (1 / 5 : ℝ) (4 / 5 : ℝ)).map Complex.ofReal) (-4 + Complex.I)
    J₀.trace < 0 ∧ 0 < J₀.det ∧
      (M.trace ^ 2 - 4 * M.det).im ≠
        2 * M.trace.re * M.trace.im - 4 * M.det.re := by
  have htr : (brusselatorJacobian (392 / 100 : ℝ) 3).trace < 0 := by
    rw [trace_brusselatorJacobian]
    norm_num
  have hdet : 0 < (brusselatorJacobian (392 / 100 : ℝ) 3).det := by
    rw [det_brusselatorJacobian]
    norm_num
  refine ⟨htr, hdet, ?_⟩
  obtain ⟨_, him, _⟩ := discriminant_re_im
    (brusselatorJacobian (392 / 100 : ℝ) 3) (1 / 5) (4 / 5) (-4 + Complex.I)
  rw [him, re_det_dispersionMatrix, im_det_dispersionMatrix]
  have hJdet : (brusselatorJacobian (392 / 100 : ℝ) 3).det = 3 := det_brusselatorJacobian _ 3
  rw [hJdet]
  simp [brusselatorJacobian_apply]
  norm_num

end ComplexInstabilityRegion

end

end Papers.arxiv_2305_12930
