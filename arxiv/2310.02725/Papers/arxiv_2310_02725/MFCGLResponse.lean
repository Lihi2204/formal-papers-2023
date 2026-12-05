module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Nicks, Robert Allen, Stephen
   Coombes, "Insights into oscillator network dynamics using a phase-isostable framework",
   arXiv:2310.02725v1, https://arxiv.org/abs/2310.02725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2310_02725.MFCGLFull
public import Papers.arxiv_2310_02725.SynchronyStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# MF-CGLE Adjoint Response Functions, Polar Isostables, and Averaged Interactions

Closed-form Floquet eigenfunctions, PRC/IRC expansion curves, polar isostable coordinates,
averaged interaction functions $H_1, \ldots, H_6$, and phase-isostable synchrony stability for the
mean-field complex Ginzburg–Landau equation (MF-CGLE) in Nicks, Allen, and Coombes, *Insights into
oscillator network dynamics using a phase-isostable framework* (`arXiv:2310.02725v1`).

## Main declarations

- `Papers.«arxiv-2310.02725».MFCGL.rHat`, `phiHat`, `mfcglA`, `mfcglG1`, `mfcglG2`, `mfcglZ0`,
  `mfcglZ1`, `mfcglZ2`, `mfcglI0`, `mfcglI1`, `mfcglI2`: rotating polar frame, Floquet vectors,
  and PRC/IRC expansion curves.
- `Papers.«arxiv-2310.02725».MFCGL.mfcglFJac`, `mfcglFHess`, `mfcglFCubic`, `mfcglAdjointB2`,
  `hasFDerivAt_mfcglF`, `hasFDerivAt_mfcglFHess_mulVec`, `hasDerivAt_mfcglG1`,
  `hasDerivAt_mfcglZ0`, `hasDerivAt_mfcglI0`, `hasDerivAt_mfcglG2`, `hasDerivAt_mfcglZ1`,
  `hasDerivAt_mfcglI1`, `hasDerivAt_mfcglZ2`, `hasDerivAt_mfcglI2`: first- and second-order
  Floquet, PRC, and IRC hierarchy ODEs.
- `Papers.«arxiv-2310.02725».MFCGL.mfcglG1_dot_mfcglZ0`, `mfcglG1_dot_mfcglI0`,
  `mfcglZ0_dot_mfcglF`, `mfcglI0_dot_mfcglF`, `mfcglZ1_normalization`, `mfcglI1_normalization`,
  `mfcglG2_dot_mfcglZ0_normalization`, `mfcglG2_dot_mfcglI0_normalization`,
  `mfcglZ2_normalization`, `mfcglI2_normalization`: biorthogonality and PRC/IRC normalizations.
- `Papers.«arxiv-2310.02725».MFCGL.mfcglIso`, `mfcglIsoRadius`,
  `hasDerivAt_mfcglIso_along_mfcglF`, `mfcglIsoRadius_mfcglIso`: exact polar isostable coordinate
  and circular level sets.
- `Papers.«arxiv-2310.02725».MFCGL.mfcglKernel1` .. `mfcglKernel6`, `mfcglH1` .. `mfcglH6`,
  `phaseAverage_mfcglKernel1` .. `phaseAverage_mfcglKernel6`, `averagedInteractions_mfcgl`:
  unaveraged and phase-averaged interaction functions bridged to `Defs.averagedInteractions`.
- `Papers.«arxiv-2310.02725».MFCGL.mfcglPISyncMatrix`, `mfcglPISyncMatrix_eq_syncReducedMatrix`,
  `mfcglPISyncMatrix_det_eq_full`, `mfcgl_sync_global_stability_iff`: phase-isostable synchrony
  matrix bridged to `SynchronyStability.syncReducedMatrix` ($\varepsilon_{s,PI} = \varepsilon_s$).

## Source correspondence

Corresponds to `PINetworks.tex` (`arXiv:2310.02725v1`):
- `\label{sec:MFCGL}` (lines 578–590), `\label{eqs:adjoints}` (`\label{eq:eigODE}`,
  `\label{eq:PRCODE}`, `\label{eq:IRCODE}`), `\label{sec:AppendixA}` (`\label{eq:Zadjoint}`,
  `\label{eq:Zk}`, `\label{eq:bvectors}`, `\label{eq:Iadjoint}`, `\label{eq:Znorm}`,
  `\label{eq:normI}`): `rHat`, `phiHat`, `mfcglA`, `mfcglG1`..`mfcglI2`, `mfcglFCubic`,
  `mfcglAdjointB2`, `hasDerivAt_mfcglG1`..`hasDerivAt_mfcglI2`, and normalizations.
- `\label{sec:MFCGL}` (lines 592–608), `\label{eqs:hs}`, `\label{eq:Hk}`, `\label{eq:M}`,
  `\label{eq:syncstab}`: `mfcglIso`, `mfcglIsoRadius`, `mfcglKernel1`..`mfcglKernel6`,
  `mfcglH1`..`mfcglH6`, `averagedInteractions_mfcgl`, `mfcglPISyncMatrix`,
  `mfcglPISyncMatrix_eq_syncReducedMatrix`, `mfcglPISyncMatrix_det_eq_full`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_02725.MFCGL

open Dynamics MeasureTheory
open scoped BigOperators Matrix RealInnerProductSpace

private lemma hasDerivAt_fin2 {f : ℝ → Fin 2 → ℝ} {f' : Fin 2 → ℝ} {t : ℝ}
    (h0 : HasDerivAt (fun s ↦ f s 0) (f' 0) t) (h1 : HasDerivAt (fun s ↦ f s 1) (f' 1) t) :
    HasDerivAt f f' t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i; exacts [h0, h1]

private lemma hasDerivAt_cos_mul (a t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (a * s)) (-a * Real.sin (a * t)) t :=
  ((Real.hasDerivAt_cos (a * t)).comp t ((hasDerivAt_id t).const_mul a)).congr_deriv (by ring)
private lemma hasDerivAt_sin_mul (a t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (a * s)) (a * Real.cos (a * t)) t :=
  ((Real.hasDerivAt_sin (a * t)).comp t ((hasDerivAt_id t).const_mul a)).congr_deriv (by ring)

/-! ### Rotating polar frame, Floquet eigenfunctions, and PRC/IRC expansions -/

/-- Phase-parameterized unit radial vector $\hat{r}(\theta) = (\cos\theta, -\sin\theta)^T$. -/
noncomputable def rHatPhase (θ : ℝ) : Fin 2 → ℝ := ![Real.cos θ, -Real.sin θ]
/-- Unit angular vector $\hat{\varphi}(\theta) = (\sin\theta, \cos\theta)^T$. -/
noncomputable def phiHatPhase (θ : ℝ) : Fin 2 → ℝ := ![Real.sin θ, Real.cos θ]
/-- Time-parameterized unit radial vector $\hat{r}(t) = (\cos(c_2 t), -\sin(c_2 t))^T$. -/
noncomputable def rHat (c₂ t : ℝ) : Fin 2 → ℝ := rHatPhase (c₂ * t)
/-- Time-parameterized unit angular vector $\hat{\varphi}(t) = (\sin(c_2 t), \cos(c_2 t))^T$. -/
noncomputable def phiHat (c₂ t : ℝ) : Fin 2 → ℝ := phiHatPhase (c₂ * t)

private lemma hasDerivAt_rHat (c₂ t : ℝ) : HasDerivAt (rHat c₂) ((-c₂) • phiHat c₂ t) t :=
  hasDerivAt_fin2 ((hasDerivAt_cos_mul c₂ t).congr_deriv (by simp [phiHat, phiHatPhase]))
    ((hasDerivAt_sin_mul c₂ t).neg.congr_deriv (by simp [phiHat, phiHatPhase]))
private lemma hasDerivAt_phiHat (c₂ t : ℝ) : HasDerivAt (phiHat c₂) (c₂ • rHat c₂ t) t :=
  hasDerivAt_fin2 ((hasDerivAt_sin_mul c₂ t).congr_deriv (by simp [rHat, rHatPhase]))
    ((hasDerivAt_cos_mul c₂ t).congr_deriv (by simp [rHat, rHatPhase]))
private lemma hasDerivAt_polarCombo (c₂ a b t : ℝ) :
    HasDerivAt (fun s ↦ a • rHat c₂ s + b • phiHat c₂ s)
      (a • ((-c₂) • phiHat c₂ t) + b • (c₂ • rHat c₂ t)) t := by
  change HasDerivAt (a • rHat c₂ + b • phiHat c₂) _ t
  exact ((hasDerivAt_rHat c₂ t).const_smul a).add ((hasDerivAt_phiHat c₂ t).const_smul b)
private lemma polar_dot (c₂ t a₁ b₁ a₂ b₂ : ℝ) :
    dotProduct (a₁ • rHat c₂ t + b₁ • phiHat c₂ t) (a₂ • rHat c₂ t + b₂ • phiHat c₂ t) =
      a₁ * a₂ + b₁ * b₂ := by
  simp only [dotProduct, Fin.sum_univ_two, rHat, phiHat, rHatPhase, phiHatPhase, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (a₁ * a₂ + b₁ * b₂) * Real.cos_sq_add_sin_sq (c₂ * t)

/-- Normalization constant $A = (1 + c_2^2)^{-1/2}$ of the MF-CGLE Floquet eigenfunction. -/
noncomputable def mfcglA (c₂ : ℝ) : ℝ := (Real.sqrt (1 + c₂ ^ 2))⁻¹

/-- The Floquet normalization constant $A = (1 + c_2^2)^{-1/2}$ is strictly positive. -/
theorem mfcglA_pos (c₂ : ℝ) : 0 < mfcglA c₂ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
/-- The Floquet normalization constant $A = (1 + c_2^2)^{-1/2}$ is nonzero. -/
theorem mfcglA_ne_zero (c₂ : ℝ) : mfcglA c₂ ≠ 0 := (mfcglA_pos c₂).ne'
/-- Squared identity $A^2 = (1 + c_2^2)^{-1}$ for `mfcglA`. -/
theorem mfcglA_sq (c₂ : ℝ) : (mfcglA c₂) ^ 2 = (1 + c₂ ^ 2)⁻¹ := by
  rw [mfcglA, inv_pow, Real.sq_sqrt (by positivity)]
/-- Normalization identity $A^2 (1 + c_2^2) = 1$ for `mfcglA`. -/
theorem mfcglA_sq_mul_one_add_sq (c₂ : ℝ) : (mfcglA c₂) ^ 2 * (1 + c₂ ^ 2) = 1 := by
  rw [mfcglA_sq, inv_mul_cancel₀ (by positivity)]
/-- Reciprocal identity $A (1 + c_2^2) = A^{-1}$ for `mfcglA`. -/
theorem mfcglA_mul_one_add_sq (c₂ : ℝ) : mfcglA c₂ * (1 + c₂ ^ 2) = (mfcglA c₂)⁻¹ :=
  mul_left_cancel₀ (mfcglA_ne_zero c₂) (by
    rw [mul_inv_cancel₀ (mfcglA_ne_zero c₂)]; linear_combination mfcglA_sq_mul_one_add_sq c₂)

/-- Phase-parameterized first Floquet eigenfunction $g^{(1)}(\theta)$. -/
noncomputable def mfcglG1Phase (c₂ θ : ℝ) : Fin 2 → ℝ :=
  mfcglA c₂ • (rHatPhase θ + c₂ • phiHatPhase θ)
/-- Phase-parameterized infinitesimal phase response curve $Z^{(0)}(\theta)$. -/
noncomputable def mfcglZ0Phase (c₂ θ : ℝ) : Fin 2 → ℝ := c₂ • rHatPhase θ - phiHatPhase θ
/-- Phase-parameterized first PRC correction $Z^{(1)}(\theta) = A^{-1} \hat{\varphi}(\theta)$. -/
noncomputable def mfcglZ1Phase (c₂ θ : ℝ) : Fin 2 → ℝ := (mfcglA c₂)⁻¹ • phiHatPhase θ
/-- Phase-parameterized infinitesimal isostable response curve $I^{(0)}(\theta)$. -/
noncomputable def mfcglI0Phase (c₂ θ : ℝ) : Fin 2 → ℝ := (mfcglA c₂)⁻¹ • rHatPhase θ
/-- Phase-parameterized first IRC correction $I^{(1)}(\theta)$. -/
noncomputable def mfcglI1Phase (c₂ θ : ℝ) : Fin 2 → ℝ :=
  (-3 : ℝ) • rHatPhase θ + c₂ • phiHatPhase θ
/-- First Floquet eigenfunction $g^{(1)}(t) = A(\hat{r}(t) + c_2 \hat{\varphi}(t))$. -/
noncomputable def mfcglG1 (c₂ t : ℝ) : Fin 2 → ℝ := mfcglG1Phase c₂ (c₂ * t)
/-- Second-order Floquet expansion vector $g^{(2)}(t)$. -/
noncomputable def mfcglG2 (c₂ t : ℝ) : Fin 2 → ℝ :=
  ((mfcglA c₂) ^ 2 / 2) • ((3 - c₂ ^ 2) • rHat c₂ t + (4 * c₂) • phiHat c₂ t)
/-- Infinitesimal phase response curve $Z^{(0)}(t) = c_2 \hat{r}(t) - \hat{\varphi}(t)$. -/
noncomputable def mfcglZ0 (c₂ t : ℝ) : Fin 2 → ℝ := mfcglZ0Phase c₂ (c₂ * t)
/-- First-order PRC correction $Z^{(1)}(t) = A^{-1} \hat{\varphi}(t)$. -/
noncomputable def mfcglZ1 (c₂ t : ℝ) : Fin 2 → ℝ := mfcglZ1Phase c₂ (c₂ * t)
/-- Second-order PRC correction $Z^{(2)}(t)$. -/
noncomputable def mfcglZ2 (c₂ t : ℝ) : Fin 2 → ℝ :=
  (-c₂ / 2) • rHat c₂ t + (1 / 2 : ℝ) • phiHat c₂ t
/-- Infinitesimal isostable response curve $I^{(0)}(t) = A^{-1} \hat{r}(t)$. -/
noncomputable def mfcglI0 (c₂ t : ℝ) : Fin 2 → ℝ := mfcglI0Phase c₂ (c₂ * t)
/-- First-order IRC correction $I^{(1)}(t) = -3\hat{r}(t) + c_2 \hat{\varphi}(t)$. -/
noncomputable def mfcglI1 (c₂ t : ℝ) : Fin 2 → ℝ := mfcglI1Phase c₂ (c₂ * t)
/-- Second-order IRC correction $I^{(2)}(t)$. -/
noncomputable def mfcglI2 (c₂ t : ℝ) : Fin 2 → ℝ :=
  (mfcglA c₂ / 2) • ((3 - c₂ ^ 2) • rHat c₂ t - (4 * c₂) • phiHat c₂ t)

/-! ### Node Jacobian, directional Hessian, and first/second-order hierarchy ODEs -/

/-- Exact $2 \times 2$ Jacobian matrix $D\vec{F}(\vec{x})$ of `mfcglF c₂` at $\vec{x}$. -/
def mfcglFJac (c₂ : ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 - (x 0 ^ 2 + x 1 ^ 2) - 2 * x 0 * (x 0 - c₂ * x 1)
    | 0, 1 => c₂ * (x 0 ^ 2 + x 1 ^ 2) - 2 * x 1 * (x 0 - c₂ * x 1)
    | 1, 0 => -c₂ * (x 0 ^ 2 + x 1 ^ 2) - 2 * x 0 * (x 1 + c₂ * x 0)
    | 1, 1 => 1 - (x 0 ^ 2 + x 1 ^ 2) - 2 * x 1 * (x 1 + c₂ * x 0)

/-- Directional derivative matrix $D^2\vec{F}(\vec{x})(\vec{v}, \cdot)$ of `mfcglFJac c₂`. -/
def mfcglFHess (c₂ : ℝ) (x v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -6 * x 0 * v 0 - 2 * x 1 * v 1 + 2 * c₂ * (v 0 * x 1 + x 0 * v 1)
    | 0, 1 => 2 * c₂ * x 0 * v 0 + 6 * c₂ * x 1 * v 1 - 2 * (v 0 * x 1 + x 0 * v 1)
    | 1, 0 => -6 * c₂ * x 0 * v 0 - 2 * c₂ * x 1 * v 1 - 2 * (v 0 * x 1 + x 0 * v 1)
    | 1, 1 => -2 * x 0 * v 0 - 6 * x 1 * v 1 - 2 * c₂ * (v 0 * x 1 + x 0 * v 1)

/-- Third-order derivative matrix $D^3\vec{F}(\vec{u}, \vec{v}, \cdot)$ of the cubic vector field
`mfcglF c₂`. -/
def mfcglFCubic (c₂ : ℝ) (u v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -6 * u 0 * v 0 - 2 * u 1 * v 1 + 2 * c₂ * (v 0 * u 1 + u 0 * v 1)
    | 0, 1 => 2 * c₂ * u 0 * v 0 + 6 * c₂ * u 1 * v 1 - 2 * (v 0 * u 1 + u 0 * v 1)
    | 1, 0 => -6 * c₂ * u 0 * v 0 - 2 * c₂ * u 1 * v 1 - 2 * (v 0 * u 1 + u 0 * v 1)
    | 1, 1 => -2 * u 0 * v 0 - 6 * u 1 * v 1 - 2 * c₂ * (v 0 * u 1 + u 0 * v 1)

/-- The Fréchet derivative of `mfcglF c₂` at `x` equals `(mfcglFJac c₂ x).toLin'`. -/
theorem hasFDerivAt_mfcglF (c₂ : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (mfcglF c₂) (mfcglFJac c₂ x).toLin'.toContinuousLinearMap x := by
  have hx0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x := hasFDerivAt_apply (0 : Fin 2) x
  have hx1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) x := hasFDerivAt_apply (1 : Fin 2) x
  have hr2 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2)
      ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) x := by
    convert (hx0.pow 2).add (hx1.pow 2) using 1; ext v; simp [pow_one]
  refine hasFDerivAt_pi'' fun i ↦ ?_
  fin_cases i
  · change HasFDerivAt (fun y ↦ y 0 - (y 0 - c₂ * y 1) * (y 0 ^ 2 + y 1 ^ 2)) _ x
    exact (hx0.sub ((hx0.sub (hx1.const_mul c₂)).mul hr2)).congr_fderiv
      (by ext v; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mfcglFJac]; ring)
  · change HasFDerivAt (fun y ↦ y 1 - (y 1 + c₂ * y 0) * (y 0 ^ 2 + y 1 ^ 2)) _ x
    exact (hx1.sub ((hx1.add (hx0.const_mul c₂)).mul hr2)).congr_fderiv
      (by ext v; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mfcglFJac]; ring)

/-- Entrywise directional derivative of `mfcglFJac c₂` along `v`. -/
theorem hasDerivAt_mfcglFJac_line (c₂ : ℝ) (x v : Fin 2 → ℝ) (i j : Fin 2) :
    HasDerivAt (fun s : ℝ ↦ mfcglFJac c₂ (x + s • v) i j) (mfcglFHess c₂ x v i j) 0 := by
  have hd0 : HasDerivAt (fun s : ℝ ↦ x 0 + s * v 0) (v 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (x 0)
  have hd1 : HasDerivAt (fun s : ℝ ↦ x 1 + s * v 1) (v 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (x 1)
  have hr2 : HasDerivAt (fun s : ℝ ↦ (x 0 + s * v 0) ^ 2 + (x 1 + s * v 1) ^ 2)
      (2 * x 0 * v 0 + 2 * x 1 * v 1) 0 := ((hd0.pow 2).add (hd1.pow 2)).congr_deriv (by simp)
  fin_cases i <;> fin_cases j
  · exact (((hasDerivAt_const 0 (1 : ℝ)).sub hr2).sub ((hd0.const_mul 2).mul
      (hd0.sub (hd1.const_mul c₂)))).congr_deriv (by simp [mfcglFHess]; ring)
  · exact ((hr2.const_mul c₂).sub ((hd1.const_mul 2).mul
      (hd0.sub (hd1.const_mul c₂)))).congr_deriv (by simp [mfcglFHess]; ring)
  · exact ((hr2.const_mul (-c₂)).sub ((hd0.const_mul 2).mul
      (hd1.add (hd0.const_mul c₂)))).congr_deriv (by simp [mfcglFHess]; ring)
  · exact (((hasDerivAt_const 0 (1 : ℝ)).sub hr2).sub ((hd1.const_mul 2).mul
      (hd1.add (hd0.const_mul c₂)))).congr_deriv (by simp [mfcglFHess]; ring)

/-- Symmetry of the third-order derivative trilinear operator of `mfcglF c₂` in its second and
third vector arguments: `(mfcglFCubic c₂ u h).mulVec w = (mfcglFCubic c₂ u w).mulVec h`. -/
theorem mfcglFCubic_mulVec_comm (c₂ : ℝ) (u h w : Fin 2 → ℝ) :
    (mfcglFCubic c₂ u h).mulVec w = (mfcglFCubic c₂ u w).mulVec h := by
  ext i; fin_cases i <;>
    simp [mfcglFCubic, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The Fréchet derivative of `y ↦ (mfcglFHess c₂ y u).mulVec w` at `x` is the continuous linear
map `(mfcglFCubic c₂ u w).toLin'`, which sends each direction `h` to
`(mfcglFCubic c₂ u h).mulVec w`. -/
theorem hasFDerivAt_mfcglFHess_mulVec (c₂ : ℝ) (x u w : Fin 2 → ℝ) :
    HasFDerivAt (fun y ↦ (mfcglFHess c₂ y u).mulVec w)
      (mfcglFCubic c₂ u w).toLin'.toContinuousLinearMap x ∧
    ∀ h : Fin 2 → ℝ,
      (mfcglFCubic c₂ u w).toLin'.toContinuousLinearMap h = (mfcglFCubic c₂ u h).mulVec w := by
  refine ⟨?_, fun h ↦ (mfcglFCubic_mulVec_comm c₂ u h w).symm⟩
  have heq : (fun y ↦ (mfcglFHess c₂ y u).mulVec w) =
      (mfcglFCubic c₂ u w).toLin'.toContinuousLinearMap := by
    ext y i; fin_cases i <;>
      simp [mfcglFHess, mfcglFCubic, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [heq]
  exact (mfcglFCubic c₂ u w).toLin'.toContinuousLinearMap.hasFDerivAt

/-- Second-order nonhomogeneous adjoint forcing matrix
$B_2(t) = D^2\vec{F}(\vec{x}^\gamma(t))(g^{(2)}(t), \cdot) +
\frac{1}{2} D^3\vec{F}(g^{(1)}(t), g^{(1)}(t), \cdot)$ along `mfcglLimitCycle`. -/
noncomputable def mfcglAdjointB2 (c₂ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mfcglFHess c₂ (mfcglLimitCycle c₂ t) (mfcglG2 c₂ t) +
    (1 / 2 : ℝ) • mfcglFCubic c₂ (mfcglG1 c₂ t) (mfcglG1 c₂ t)

theorem mfcglAdjointB2_def (c₂ t : ℝ) :
    mfcglAdjointB2 c₂ t =
      mfcglFHess c₂ (mfcglLimitCycle c₂ t) (mfcglG2 c₂ t) +
        (1 / 2 : ℝ) • mfcglFCubic c₂ (mfcglG1 c₂ t) (mfcglG1 c₂ t) := rfl

private lemma cos_sq_add_neg_sin_sq (θ : ℝ) : Real.cos θ ^ 2 + (-Real.sin θ) ^ 2 = 1 := by
  rw [neg_sq]; exact Real.cos_sq_add_sin_sq θ
private lemma mfcglF_mfcglLimitCycle (c₂ t : ℝ) :
    mfcglF c₂ (mfcglLimitCycle c₂ t) = (0 : ℝ) • rHat c₂ t + (-c₂) • phiHat c₂ t := by
  ext i; fin_cases i <;> simp [mfcglLimitCycle_def, phiHat, phiHatPhase]
private lemma mfcglFJac_mulVec_rHat (c₂ t : ℝ) :
    (mfcglFJac c₂ (mfcglLimitCycle c₂ t)).mulVec (rHat c₂ t) =
      (-2 : ℝ) • rHat c₂ t - (3 * c₂) • phiHat c₂ t := by
  have hsq := Real.cos_sq_add_sin_sq (c₂ * t)
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, mfcglFJac, mfcglLimitCycle_def, rHat, phiHat, rHatPhase, phiHatPhase,
    Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, cos_sq_add_neg_sin_sq]
  · linear_combination (-2 * Real.cos (c₂ * t) - 2 * c₂ * Real.sin (c₂ * t)) * hsq
  · linear_combination (2 * Real.sin (c₂ * t) - 2 * c₂ * Real.cos (c₂ * t)) * hsq
private lemma mfcglFJac_mulVec_phiHat (c₂ t : ℝ) :
    (mfcglFJac c₂ (mfcglLimitCycle c₂ t)).mulVec (phiHat c₂ t) = c₂ • rHat c₂ t := by
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, mfcglFJac, mfcglLimitCycle_def, rHat, phiHat, rHatPhase, phiHatPhase,
    Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    cos_sq_add_neg_sin_sq] <;> ring
private lemma mfcglFJac_transpose_mulVec_rHat (c₂ t : ℝ) :
    (mfcglFJac c₂ (mfcglLimitCycle c₂ t)).transpose.mulVec (rHat c₂ t) =
      (-2 : ℝ) • rHat c₂ t + c₂ • phiHat c₂ t := by
  have hsq := Real.cos_sq_add_sin_sq (c₂ * t)
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.transpose_apply, mfcglFJac, mfcglLimitCycle_def, rHat, phiHat,
    rHatPhase, phiHatPhase, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, cos_sq_add_neg_sin_sq]
  · linear_combination -2 * Real.cos (c₂ * t) * hsq
  · linear_combination 2 * Real.sin (c₂ * t) * hsq
private lemma mfcglFJac_transpose_mulVec_phiHat (c₂ t : ℝ) :
    (mfcglFJac c₂ (mfcglLimitCycle c₂ t)).transpose.mulVec (phiHat c₂ t) =
      (-3 * c₂) • rHat c₂ t := by
  have hsq := Real.cos_sq_add_sin_sq (c₂ * t)
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.transpose_apply, mfcglFJac, mfcglLimitCycle_def, rHat, phiHat,
    rHatPhase, phiHatPhase, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, cos_sq_add_neg_sin_sq]
  · linear_combination -2 * c₂ * Real.cos (c₂ * t) * hsq
  · linear_combination 2 * c₂ * Real.sin (c₂ * t) * hsq
private lemma mfcglFHess_mulVec_mfcglG1 (c₂ t : ℝ) :
    (mfcglFHess c₂ (mfcglLimitCycle c₂ t) (mfcglG1 c₂ t)).mulVec (mfcglG1 c₂ t) =
      (mfcglA c₂ ^ 2 * (-6 + 2 * c₂ ^ 2)) • rHat c₂ t +
        (mfcglA c₂ ^ 2 * (-10 * c₂ - 2 * c₂ ^ 3)) • phiHat c₂ t := by
  ext i; rw [← one_mul (((mfcglA c₂ ^ 2 * (-6 + 2 * c₂ ^ 2)) • rHat c₂ t +
    (mfcglA c₂ ^ 2 * (-10 * c₂ - 2 * c₂ ^ 3)) • phiHat c₂ t) i),
    ← Real.cos_sq_add_sin_sq (c₂ * t)]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, mfcglFHess, mfcglLimitCycle_def, mfcglG1, mfcglG1Phase, rHat, phiHat,
    rHatPhase, phiHatPhase, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
private lemma mfcglFHess_transpose_mulVec_rHat (c₂ t : ℝ) :
    (mfcglFHess c₂ (mfcglLimitCycle c₂ t) (mfcglG1 c₂ t)).transpose.mulVec (rHat c₂ t) =
      (mfcglA c₂ * (-6 + 2 * c₂ ^ 2)) • rHat c₂ t := by
  ext i; rw [← one_mul (((mfcglA c₂ * (-6 + 2 * c₂ ^ 2)) • rHat c₂ t) i),
    ← Real.cos_sq_add_sin_sq (c₂ * t)]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.transpose_apply, mfcglFHess, mfcglLimitCycle_def, mfcglG1,
    mfcglG1Phase, rHat, rHatPhase, phiHatPhase, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
private lemma mfcglFHess_transpose_mulVec_phiHat (c₂ t : ℝ) :
    (mfcglFHess c₂ (mfcglLimitCycle c₂ t) (mfcglG1 c₂ t)).transpose.mulVec (phiHat c₂ t) =
      (mfcglA c₂) • ((-8 * c₂) • rHat c₂ t + (-2 - 2 * c₂ ^ 2) • phiHat c₂ t) := by
  ext i; rw [← one_mul (((mfcglA c₂) •
    ((-8 * c₂) • rHat c₂ t + (-2 - 2 * c₂ ^ 2) • phiHat c₂ t)) i),
    ← Real.cos_sq_add_sin_sq (c₂ * t)]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.transpose_apply, mfcglFHess, mfcglLimitCycle_def, mfcglG1,
    mfcglG1Phase, rHat, phiHat, rHatPhase, phiHatPhase, Matrix.of_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
private lemma mfcglAdjointB2_transpose_mulVec_rHat (c₂ t : ℝ) :
    (mfcglAdjointB2 c₂ t).transpose.mulVec (rHat c₂ t) =
      (4 * mfcglA c₂ ^ 2 * (2 * c₂ ^ 2 - 3)) • rHat c₂ t +
        (2 * mfcglA c₂ ^ 2 * c₂ * (c₂ ^ 2 - 1)) • phiHat c₂ t := by
  ext i
  trans (Real.cos (c₂ * t) ^ 2 + Real.sin (c₂ * t) ^ 2) *
    (((4 * mfcglA c₂ ^ 2 * (2 * c₂ ^ 2 - 3)) • rHat c₂ t +
      (2 * mfcglA c₂ ^ 2 * c₂ * (c₂ ^ 2 - 1)) • phiHat c₂ t) i)
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.transpose_apply, mfcglAdjointB2, Matrix.add_apply,
      Matrix.smul_apply, mfcglFHess, mfcglFCubic, mfcglLimitCycle_def, mfcglG1, mfcglG1Phase,
      mfcglG2, rHat, phiHat, rHatPhase, phiHatPhase, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  · rw [Real.cos_sq_add_sin_sq, one_mul]
private lemma mfcglAdjointB2_transpose_mulVec_phiHat (c₂ t : ℝ) :
    (mfcglAdjointB2 c₂ t).transpose.mulVec (phiHat c₂ t) =
      (2 * mfcglA c₂ ^ 2 * c₂ * (c₂ ^ 2 - 9)) • rHat c₂ t +
        (-4 * mfcglA c₂ ^ 2 * (2 * c₂ ^ 2 + 1)) • phiHat c₂ t := by
  ext i
  trans (Real.cos (c₂ * t) ^ 2 + Real.sin (c₂ * t) ^ 2) *
    (((2 * mfcglA c₂ ^ 2 * c₂ * (c₂ ^ 2 - 9)) • rHat c₂ t +
      (-4 * mfcglA c₂ ^ 2 * (2 * c₂ ^ 2 + 1)) • phiHat c₂ t) i)
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.transpose_apply, mfcglAdjointB2, Matrix.add_apply,
      Matrix.smul_apply, mfcglFHess, mfcglFCubic, mfcglLimitCycle_def, mfcglG1, mfcglG1Phase,
      mfcglG2, rHat, phiHat, rHatPhase, phiHatPhase, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  · rw [Real.cos_sq_add_sin_sq, one_mul]

/-- First Floquet ODE: `mfcglG1` solves $\dot{g}^{(1)} = (J + 2 I_2) g^{(1)}$ along $\gamma$. -/
theorem hasDerivAt_mfcglG1 (c₂ t : ℝ) :
    HasDerivAt (mfcglG1 c₂) ((mfcglFJac c₂ (mfcglLimitCycle c₂ t) -
      (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec (mfcglG1 c₂ t)) t := by
  have hd := hasDerivAt_polarCombo c₂ (mfcglA c₂) (mfcglA c₂ * c₂) t
  rw [show (fun s ↦ (mfcglA c₂) • rHat c₂ s + (mfcglA c₂ * c₂) • phiHat c₂ s) = mfcglG1 c₂
    by ext s i; simp [mfcglG1, mfcglG1Phase, rHat, phiHat]; ring] at hd
  refine hd.congr_deriv ?_
  change _ = (mfcglFJac c₂ (mfcglLimitCycle c₂ t) - (-2 : ℝ) • 1).mulVec
    (mfcglA c₂ • (rHat c₂ t + c₂ • phiHat c₂ t))
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul, mfcglFJac_mulVec_rHat, mfcglFJac_mulVec_phiHat]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Adjoint iPRC ODE: `mfcglZ0` solves $\dot{Z}^{(0)} = -J^T Z^{(0)}$ along `mfcglLimitCycle`. -/
theorem hasDerivAt_mfcglZ0 (c₂ t : ℝ) :
    HasDerivAt (mfcglZ0 c₂)
      ((-(mfcglFJac c₂ (mfcglLimitCycle c₂ t)).transpose).mulVec (mfcglZ0 c₂ t)) t := by
  have hd := hasDerivAt_polarCombo c₂ c₂ (-1) t
  rw [show (fun s ↦ c₂ • rHat c₂ s + (-1 : ℝ) • phiHat c₂ s) = mfcglZ0 c₂
    by ext s i; simp [mfcglZ0, mfcglZ0Phase, rHat, phiHat]; ring] at hd
  refine hd.congr_deriv ?_
  change _ = (-(mfcglFJac c₂ (mfcglLimitCycle c₂ t)).transpose).mulVec
    (c₂ • rHat c₂ t - phiHat c₂ t)
  rw [Matrix.neg_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
    mfcglFJac_transpose_mulVec_rHat, mfcglFJac_transpose_mulVec_phiHat]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Adjoint iIRC ODE: `mfcglI0` solves $\dot{I}^{(0)} = -(J^T - \kappa I_2) I^{(0)}$
($\kappa = -2$). -/
theorem hasDerivAt_mfcglI0 (c₂ t : ℝ) :
    HasDerivAt (mfcglI0 c₂) ((-((mfcglFJac c₂ (mfcglLimitCycle c₂ t)).transpose -
      (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).mulVec (mfcglI0 c₂ t)) t := by
  refine ((hasDerivAt_rHat c₂ t).const_smul (mfcglA c₂)⁻¹).congr_deriv ?_
  change _ = (-((mfcglFJac c₂ (mfcglLimitCycle c₂ t)).transpose - (-2 : ℝ) • 1)).mulVec
    ((mfcglA c₂)⁻¹ • rHat c₂ t)
  rw [Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec,
    Matrix.one_mulVec, mfcglFJac_transpose_mulVec_rHat]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Second-order Floquet ODE: `mfcglG2` solves $\dot{g}^{(2)} = (J - 2\kappa I_2) g^{(2)} +
\frac{1}{2} D^2\vec{F}(\vec{x}^\gamma)(g^{(1)}, g^{(1)})$ with $\kappa = -2$. -/
theorem hasDerivAt_mfcglG2 (c₂ t : ℝ) :
    HasDerivAt (mfcglG2 c₂) ((mfcglFJac c₂ (mfcglLimitCycle c₂ t) -
        (2 * (-2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec (mfcglG2 c₂ t) +
      (1 / 2 : ℝ) • (mfcglFHess c₂ (mfcglLimitCycle c₂ t) (mfcglG1 c₂ t)).mulVec (mfcglG1 c₂ t))
      t := by
  have hd := hasDerivAt_polarCombo c₂ (mfcglA c₂ ^ 2 / 2 * (3 - c₂ ^ 2))
    (mfcglA c₂ ^ 2 / 2 * (4 * c₂)) t
  rw [show (fun s ↦ (mfcglA c₂ ^ 2 / 2 * (3 - c₂ ^ 2)) • rHat c₂ s +
    (mfcglA c₂ ^ 2 / 2 * (4 * c₂)) • phiHat c₂ s) = mfcglG2 c₂
    by ext s i; simp [mfcglG2]; ring] at hd
  refine hd.congr_deriv ?_
  rw [mfcglFHess_mulVec_mfcglG1, mfcglG2, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, mfcglFJac_mulVec_rHat, mfcglFJac_mulVec_phiHat]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- First-order PRC correction ODE: `mfcglZ1` solves $\dot{Z}^{(1)} = -(J^T + \kappa I_2) Z^{(1)}
- (D^2\vec{F}(\vec{x}^\gamma)(g^{(1)}, \cdot))^T Z^{(0)}$ with $\kappa = -2$. -/
theorem hasDerivAt_mfcglZ1 (c₂ t : ℝ) :
    HasDerivAt (mfcglZ1 c₂) ((-((mfcglFJac c₂ (mfcglLimitCycle c₂ t)).transpose +
        (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).mulVec (mfcglZ1 c₂ t) -
      (mfcglFHess c₂ (mfcglLimitCycle c₂ t) (mfcglG1 c₂ t)).transpose.mulVec
        (mfcglZ0 c₂ t)) t := by
  refine ((hasDerivAt_phiHat c₂ t).const_smul (mfcglA c₂)⁻¹).congr_deriv ?_
  change _ = (-((mfcglFJac c₂ (mfcglLimitCycle c₂ t)).transpose + (-2 : ℝ) • 1)).mulVec
      ((mfcglA c₂)⁻¹ • phiHat c₂ t) -
    (mfcglFHess c₂ (mfcglLimitCycle c₂ t) (mfcglG1 c₂ t)).transpose.mulVec
      (c₂ • rHat c₂ t - phiHat c₂ t)
  rw [Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec,
    Matrix.one_mulVec, mfcglFJac_transpose_mulVec_phiHat, Matrix.mulVec_sub, Matrix.mulVec_smul,
    mfcglFHess_transpose_mulVec_rHat, mfcglFHess_transpose_mulVec_phiHat,
    (mfcglA_mul_one_add_sq c₂).symm]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- First-order IRC correction ODE: `mfcglI1` solves
$\dot{I}^{(1)} = -J^T I^{(1)} - (D^2\vec{F}(\vec{x}^\gamma)(g^{(1)}, \cdot))^T I^{(0)}$. -/
theorem hasDerivAt_mfcglI1 (c₂ t : ℝ) :
    HasDerivAt (mfcglI1 c₂) ((-(mfcglFJac c₂ (mfcglLimitCycle c₂ t)).transpose).mulVec
        (mfcglI1 c₂ t) -
      (mfcglFHess c₂ (mfcglLimitCycle c₂ t) (mfcglG1 c₂ t)).transpose.mulVec
        (mfcglI0 c₂ t)) t := by
  refine (hasDerivAt_polarCombo c₂ (-3) c₂ t).congr_deriv ?_
  change _ = (-(mfcglFJac c₂ (mfcglLimitCycle c₂ t)).transpose).mulVec
      ((-3 : ℝ) • rHat c₂ t + c₂ • phiHat c₂ t) -
    (mfcglFHess c₂ (mfcglLimitCycle c₂ t) (mfcglG1 c₂ t)).transpose.mulVec
      ((mfcglA c₂)⁻¹ • rHat c₂ t)
  rw [Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    mfcglFJac_transpose_mulVec_rHat, mfcglFJac_transpose_mulVec_phiHat, Matrix.mulVec_smul,
    mfcglFHess_transpose_mulVec_rHat]
  ext i; simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(6 - 2 * c₂ ^ 2) * rHat c₂ t i * mul_inv_cancel₀ (mfcglA_ne_zero c₂)

/-- Second-order PRC correction ODE: `mfcglZ2` solves
$\dot{Z}^{(2)} = -(J^T + 2\kappa I_2) Z^{(2)} -
(D^2\vec{F}(\vec{x}^\gamma)(g^{(1)}, \cdot))^T Z^{(1)} - B_2^T Z^{(0)}$ with $\kappa = -2$. -/
theorem hasDerivAt_mfcglZ2 (c₂ t : ℝ) :
    HasDerivAt (mfcglZ2 c₂) ((-((mfcglFJac c₂ (mfcglLimitCycle c₂ t)).transpose +
        (2 * (-2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).mulVec (mfcglZ2 c₂ t) -
      (mfcglFHess c₂ (mfcglLimitCycle c₂ t) (mfcglG1 c₂ t)).transpose.mulVec (mfcglZ1 c₂ t) -
      (mfcglAdjointB2 c₂ t).transpose.mulVec (mfcglZ0 c₂ t)) t := by
  refine (hasDerivAt_polarCombo c₂ (-c₂ / 2) (1 / 2) t).congr_deriv ?_
  change _ = (-((mfcglFJac c₂ (mfcglLimitCycle c₂ t)).transpose + (2 * (-2 : ℝ)) • 1)).mulVec
      ((-c₂ / 2) • rHat c₂ t + (1 / 2 : ℝ) • phiHat c₂ t) -
    (mfcglFHess c₂ (mfcglLimitCycle c₂ t) (mfcglG1 c₂ t)).transpose.mulVec
      ((mfcglA c₂)⁻¹ • phiHat c₂ t) -
    (mfcglAdjointB2 c₂ t).transpose.mulVec (c₂ • rHat c₂ t - phiHat c₂ t)
  rw [Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, mfcglFJac_transpose_mulVec_rHat,
    mfcglFJac_transpose_mulVec_phiHat, Matrix.mulVec_smul, mfcglFHess_transpose_mulVec_phiHat,
    Matrix.mulVec_sub, Matrix.mulVec_smul, mfcglAdjointB2_transpose_mulVec_rHat,
    mfcglAdjointB2_transpose_mulVec_phiHat]
  ext i; simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination
    (-8 * c₂ * rHat c₂ t i - (2 + 2 * c₂ ^ 2) * phiHat c₂ t i) *
      inv_mul_cancel₀ (mfcglA_ne_zero c₂) +
    (6 * c₂ * rHat c₂ t i + (2 * c₂ ^ 2 + 4) * phiHat c₂ t i) *
      mfcglA_sq_mul_one_add_sq c₂

/-- Second-order IRC correction ODE: `mfcglI2` solves
$\dot{I}^{(2)} = -(J^T + \kappa I_2) I^{(2)} -
(D^2\vec{F}(\vec{x}^\gamma)(g^{(1)}, \cdot))^T I^{(1)} - B_2^T I^{(0)}$ with $\kappa = -2$. -/
theorem hasDerivAt_mfcglI2 (c₂ t : ℝ) :
    HasDerivAt (mfcglI2 c₂) ((-((mfcglFJac c₂ (mfcglLimitCycle c₂ t)).transpose +
        (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).mulVec (mfcglI2 c₂ t) -
      (mfcglFHess c₂ (mfcglLimitCycle c₂ t) (mfcglG1 c₂ t)).transpose.mulVec (mfcglI1 c₂ t) -
      (mfcglAdjointB2 c₂ t).transpose.mulVec (mfcglI0 c₂ t)) t := by
  have hd := hasDerivAt_polarCombo c₂ (mfcglA c₂ / 2 * (3 - c₂ ^ 2))
    (-(mfcglA c₂ / 2 * (4 * c₂))) t
  rw [show (fun s ↦ (mfcglA c₂ / 2 * (3 - c₂ ^ 2)) • rHat c₂ s +
    (-(mfcglA c₂ / 2 * (4 * c₂))) • phiHat c₂ s) = mfcglI2 c₂
    by ext s i; simp [mfcglI2]; ring] at hd
  refine hd.congr_deriv ?_
  change _ = (-((mfcglFJac c₂ (mfcglLimitCycle c₂ t)).transpose + (-2 : ℝ) • 1)).mulVec
      ((mfcglA c₂ / 2) • ((3 - c₂ ^ 2) • rHat c₂ t - (4 * c₂) • phiHat c₂ t)) -
    (mfcglFHess c₂ (mfcglLimitCycle c₂ t) (mfcglG1 c₂ t)).transpose.mulVec
      ((-3 : ℝ) • rHat c₂ t + c₂ • phiHat c₂ t) -
    (mfcglAdjointB2 c₂ t).transpose.mulVec ((mfcglA c₂)⁻¹ • rHat c₂ t)
  rw [Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    mfcglFJac_transpose_mulVec_rHat, mfcglFJac_transpose_mulVec_phiHat, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, mfcglFHess_transpose_mulVec_rHat,
    mfcglFHess_transpose_mulVec_phiHat, Matrix.mulVec_smul, mfcglAdjointB2_transpose_mulVec_rHat]
  ext i; simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination
    mfcglA c₂ * (4 * (2 * c₂ ^ 2 - 3) * rHat c₂ t i + 2 * c₂ * (c₂ ^ 2 - 1) * phiHat c₂ t i) *
      inv_mul_cancel₀ (mfcglA_ne_zero c₂)

/-! ### Biorthogonality and higher-order PRC/IRC normalization identities -/

private lemma g1_polar (c₂ t : ℝ) :
    mfcglG1 c₂ t = (mfcglA c₂) • rHat c₂ t + (mfcglA c₂ * c₂) • phiHat c₂ t := by
  ext i; simp [mfcglG1, mfcglG1Phase, rHat, phiHat]; ring
private lemma g2_polar (c₂ t : ℝ) :
    mfcglG2 c₂ t = (mfcglA c₂ ^ 2 * (3 - c₂ ^ 2) / 2) • rHat c₂ t +
      (2 * c₂ * mfcglA c₂ ^ 2) • phiHat c₂ t := by ext i; simp [mfcglG2]; ring
private lemma z0_polar (c₂ t : ℝ) : mfcglZ0 c₂ t = c₂ • rHat c₂ t + (-1 : ℝ) • phiHat c₂ t := by
  ext i; simp [mfcglZ0, mfcglZ0Phase, rHat, phiHat]; ring
private lemma z1_polar (c₂ t : ℝ) :
    mfcglZ1 c₂ t = (0 : ℝ) • rHat c₂ t + (mfcglA c₂)⁻¹ • phiHat c₂ t := by
  simp [mfcglZ1, mfcglZ1Phase, phiHat]
private lemma i0_polar (c₂ t : ℝ) :
    mfcglI0 c₂ t = (mfcglA c₂)⁻¹ • rHat c₂ t + (0 : ℝ) • phiHat c₂ t := by
  simp [mfcglI0, mfcglI0Phase, rHat]
private lemma i2_polar (c₂ t : ℝ) : mfcglI2 c₂ t = (mfcglA c₂ * (3 - c₂ ^ 2) / 2) • rHat c₂ t +
    (-2 * c₂ * mfcglA c₂) • phiHat c₂ t := by ext i; simp [mfcglI2]; ring
/-- Unit-norm identity $\|g^{(1)}(t)\|^2 = 1$ along the MF-CGLE limit cycle. -/
theorem mfcglG1_norm_sq (c₂ t : ℝ) : (mfcglG1 c₂ t 0) ^ 2 + (mfcglG1 c₂ t 1) ^ 2 = 1 := by
  simp only [mfcglG1, mfcglG1Phase, rHatPhase, phiHatPhase, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination mfcglA c₂ ^ 2 * (1 + c₂ ^ 2) * Real.cos_sq_add_sin_sq (c₂ * t) +
    mfcglA_sq_mul_one_add_sq c₂
/-- Initial unit-norm condition $\|g^{(1)}(0)\| = 1$ for `mfcglG1`. -/
theorem mfcglG1_zero_norm (c₂ : ℝ) :
    Real.sqrt ((mfcglG1 c₂ 0 0) ^ 2 + (mfcglG1 c₂ 0 1) ^ 2) = 1 := by
  rw [mfcglG1_norm_sq, Real.sqrt_one]
/-- Orthogonality $g^{(1)}(t) \cdot Z^{(0)}(t) = 0$ between the first Floquet eigenfunction and
the infinitesimal PRC. -/
theorem mfcglG1_dot_mfcglZ0 (c₂ t : ℝ) : dotProduct (mfcglG1 c₂ t) (mfcglZ0 c₂ t) = 0 := by
  rw [g1_polar, z0_polar, polar_dot]; ring
/-- Biorthogonality normalization $g^{(1)}(t) \cdot I^{(0)}(t) = 1$ between `mfcglG1` and
`mfcglI0`. -/
theorem mfcglG1_dot_mfcglI0 (c₂ t : ℝ) : dotProduct (mfcglG1 c₂ t) (mfcglI0 c₂ t) = 1 := by
  rw [g1_polar, i0_polar, polar_dot, mul_inv_cancel₀ (mfcglA_ne_zero c₂)]; ring
/-- Commuted biorthogonality normalization $I^{(0)}(t) \cdot g^{(1)}(t) = 1$. -/
theorem mfcglI0_dot_mfcglG1 (c₂ t : ℝ) : dotProduct (mfcglI0 c₂ t) (mfcglG1 c₂ t) = 1 := by
  rw [dotProduct_comm, mfcglG1_dot_mfcglI0]
/-- Phase normalization $Z^{(0)}(t) \cdot \vec{F}(\vec{x}^\gamma(t)) = c_2$ along
`mfcglLimitCycle`. -/
theorem mfcglZ0_dot_mfcglF (c₂ t : ℝ) :
    dotProduct (mfcglZ0 c₂ t) (mfcglF c₂ (mfcglLimitCycle c₂ t)) = c₂ := by
  rw [mfcglF_mfcglLimitCycle, z0_polar, polar_dot]; ring
/-- Tangential orthogonality $I^{(0)}(t) \cdot \vec{F}(\vec{x}^\gamma(t)) = 0$ along
`mfcglLimitCycle`. -/
theorem mfcglI0_dot_mfcglF (c₂ t : ℝ) :
    dotProduct (mfcglI0 c₂ t) (mfcglF c₂ (mfcglLimitCycle c₂ t)) = 0 := by
  rw [mfcglF_mfcglLimitCycle, i0_polar, polar_dot]; ring
private lemma mfcglFJac_mulVec_mfcglG1 (c₂ t : ℝ) :
    (mfcglFJac c₂ (mfcglLimitCycle c₂ t)).mulVec (mfcglG1 c₂ t) =
      (mfcglA c₂ * (c₂ ^ 2 - 2)) • rHat c₂ t + (-3 * c₂ * mfcglA c₂) • phiHat c₂ t := by
  change (mfcglFJac c₂ (mfcglLimitCycle c₂ t)).mulVec
    (mfcglA c₂ • (rHat c₂ t + c₂ • phiHat c₂ t)) = _
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, mfcglFJac_mulVec_rHat,
    mfcglFJac_mulVec_phiHat]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma mfcglFJac_mulVec_mfcglG2 (c₂ t : ℝ) :
    (mfcglFJac c₂ (mfcglLimitCycle c₂ t)).mulVec (mfcglG2 c₂ t) =
      (mfcglA c₂ ^ 2 * (3 * c₂ ^ 2 - 3)) • rHat c₂ t +
        (mfcglA c₂ ^ 2 * (3 * c₂ ^ 3 - 9 * c₂) / 2) • phiHat c₂ t := by
  rw [mfcglG2, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    mfcglFJac_mulVec_rHat, mfcglFJac_mulVec_phiHat]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- First-order PRC normalization $Z^{(1)} \cdot \vec{F}(\vec{x}^\gamma) + Z^{(0)} \cdot J g^{(1)}
= 0$. -/
theorem mfcglZ1_normalization (c₂ t : ℝ) :
    dotProduct (mfcglZ1 c₂ t) (mfcglF c₂ (mfcglLimitCycle c₂ t)) +
      dotProduct (mfcglZ0 c₂ t) ((mfcglFJac c₂ (mfcglLimitCycle c₂ t)).mulVec (mfcglG1 c₂ t)) =
      0 := by
  rw [mfcglF_mfcglLimitCycle, mfcglFJac_mulVec_mfcglG1, z1_polar, z0_polar, polar_dot, polar_dot,
    ← mfcglA_mul_one_add_sq]; ring
/-- First-order IRC normalization $I^{(1)} \cdot \vec{F}(\vec{x}^\gamma) + I^{(0)} \cdot J g^{(1)}
= -2$. -/
theorem mfcglI1_normalization (c₂ t : ℝ) :
    dotProduct (mfcglI1 c₂ t) (mfcglF c₂ (mfcglLimitCycle c₂ t)) +
      dotProduct (mfcglI0 c₂ t) ((mfcglFJac c₂ (mfcglLimitCycle c₂ t)).mulVec (mfcglG1 c₂ t)) =
      -2 := by
  rw [mfcglF_mfcglLimitCycle, mfcglFJac_mulVec_mfcglG1,
    show mfcglI1 c₂ t = (-3 : ℝ) • rHat c₂ t + c₂ • phiHat c₂ t from rfl, i0_polar, polar_dot,
    polar_dot]
  linear_combination (c₂ ^ 2 - 2) * inv_mul_cancel₀ (mfcglA_ne_zero c₂)
/-- Second-order phase biorthogonality identity
$Z^{(0)} \cdot g^{(2)} + \frac{1}{2} Z^{(1)} \cdot g^{(1)} = 0$. -/
theorem mfcglG2_dot_mfcglZ0_normalization (c₂ t : ℝ) :
    dotProduct (mfcglZ0 c₂ t) (mfcglG2 c₂ t) +
      (1 / 2 : ℝ) * dotProduct (mfcglZ1 c₂ t) (mfcglG1 c₂ t) = 0 := by
  rw [z0_polar, g2_polar, z1_polar, g1_polar, polar_dot, polar_dot]
  linear_combination (-c₂ / 2) * mfcglA_sq_mul_one_add_sq c₂ +
    (c₂ / 2) * inv_mul_cancel₀ (mfcglA_ne_zero c₂)
/-- Second-order isostable biorthogonality identity
$I^{(0)} \cdot g^{(2)} + \frac{1}{2} I^{(1)} \cdot g^{(1)} = 0$. -/
theorem mfcglG2_dot_mfcglI0_normalization (c₂ t : ℝ) :
    dotProduct (mfcglI0 c₂ t) (mfcglG2 c₂ t) +
      (1 / 2 : ℝ) * dotProduct (mfcglI1 c₂ t) (mfcglG1 c₂ t) = 0 := by
  rw [i0_polar, g2_polar, show mfcglI1 c₂ t = (-3 : ℝ) • rHat c₂ t + c₂ • phiHat c₂ t from rfl,
    g1_polar, polar_dot, polar_dot]
  linear_combination (mfcglA c₂ * (3 - c₂ ^ 2) / 2) * inv_mul_cancel₀ (mfcglA_ne_zero c₂)
/-- Second-order PRC normalization identity along `mfcglLimitCycle`:
$Z^{(2)} \cdot \vec{F}(\vec{x}^\gamma) + Z^{(1)} \cdot J g^{(1)} + Z^{(0)} \cdot J g^{(2)} +
\frac{1}{2} Z^{(0)} \cdot D^2\vec{F}(\vec{x}^\gamma)(g^{(1)}, g^{(1)}) = 0$. -/
theorem mfcglZ2_normalization (c₂ t : ℝ) :
    dotProduct (mfcglZ2 c₂ t) (mfcglF c₂ (mfcglLimitCycle c₂ t)) +
      dotProduct (mfcglZ1 c₂ t) ((mfcglFJac c₂ (mfcglLimitCycle c₂ t)).mulVec (mfcglG1 c₂ t)) +
      dotProduct (mfcglZ0 c₂ t) ((mfcglFJac c₂ (mfcglLimitCycle c₂ t)).mulVec (mfcglG2 c₂ t)) +
      (1 / 2 : ℝ) * dotProduct (mfcglZ0 c₂ t)
        ((mfcglFHess c₂ (mfcglLimitCycle c₂ t) (mfcglG1 c₂ t)).mulVec (mfcglG1 c₂ t)) = 0 := by
  rw [mfcglF_mfcglLimitCycle, mfcglFJac_mulVec_mfcglG1, mfcglFJac_mulVec_mfcglG2,
    mfcglFHess_mulVec_mfcglG1, mfcglZ2, z1_polar, z0_polar, polar_dot, polar_dot, polar_dot,
    polar_dot]
  linear_combination (-3 * c₂) * inv_mul_cancel₀ (mfcglA_ne_zero c₂) +
    (7 * c₂ / 2) * mfcglA_sq_mul_one_add_sq c₂
/-- Second-order IRC normalization identity along `mfcglLimitCycle`:
$I^{(2)} \cdot \vec{F}(\vec{x}^\gamma) + I^{(1)} \cdot J g^{(1)} + I^{(0)} \cdot J g^{(2)} +
\frac{1}{2} I^{(0)} \cdot D^2\vec{F}(\vec{x}^\gamma)(g^{(1)}, g^{(1)}) = 0$. -/
theorem mfcglI2_normalization (c₂ t : ℝ) :
    dotProduct (mfcglI2 c₂ t) (mfcglF c₂ (mfcglLimitCycle c₂ t)) +
      dotProduct (mfcglI1 c₂ t) ((mfcglFJac c₂ (mfcglLimitCycle c₂ t)).mulVec (mfcglG1 c₂ t)) +
      dotProduct (mfcglI0 c₂ t) ((mfcglFJac c₂ (mfcglLimitCycle c₂ t)).mulVec (mfcglG2 c₂ t)) +
      (1 / 2 : ℝ) * dotProduct (mfcglI0 c₂ t)
        ((mfcglFHess c₂ (mfcglLimitCycle c₂ t) (mfcglG1 c₂ t)).mulVec (mfcglG1 c₂ t)) = 0 := by
  rw [mfcglF_mfcglLimitCycle, mfcglFJac_mulVec_mfcglG1, mfcglFJac_mulVec_mfcglG2,
    mfcglFHess_mulVec_mfcglG1, i2_polar,
    show mfcglI1 c₂ t = (-3 : ℝ) • rHat c₂ t + c₂ • phiHat c₂ t from rfl, i0_polar, polar_dot,
    polar_dot, polar_dot, polar_dot]
  linear_combination (mfcglA c₂ * (4 * c₂ ^ 2 - 6)) * inv_mul_cancel₀ (mfcglA_ne_zero c₂)

/-! ### Exact global polar isostable coordinate -/

/-- Exact polar isostable coordinate $\psi(x, y) = \frac{1 - (x^2 + y^2)^{-1}}{2 A}$. -/
noncomputable def mfcglIso (c₂ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (1 - (x 0 ^ 2 + x 1 ^ 2)⁻¹) / (2 * mfcglA c₂)
/-- Circle radius $r(\psi) = \sqrt{k / (\psi + k)}$ with $k = -(2A)^{-1}$ for MF-CGLE
isostables. -/
noncomputable def mfcglIsoRadius (c₂ ψ : ℝ) : ℝ :=
  Real.sqrt (-(2 * mfcglA c₂)⁻¹ / (ψ - (2 * mfcglA c₂)⁻¹))
theorem mfcglIsoRadius_def (c₂ ψ : ℝ) :
    mfcglIsoRadius c₂ ψ = Real.sqrt (-(2 * mfcglA c₂)⁻¹ / (ψ - (2 * mfcglA c₂)⁻¹)) := rfl

/-- Simplified reciprocal-root formula $r(\psi) = (1 - 2 A \psi)^{-1/2}$ for `mfcglIsoRadius`. -/
theorem mfcglIsoRadius_eq_inv_sqrt (c₂ ψ : ℝ) :
    mfcglIsoRadius c₂ ψ = Real.sqrt ((1 - 2 * mfcglA c₂ * ψ)⁻¹) := by
  have h2A : 2 * mfcglA c₂ ≠ 0 := mul_ne_zero two_ne_zero (mfcglA_ne_zero c₂)
  have hsub : ψ - (2 * mfcglA c₂)⁻¹ = -(2 * mfcglA c₂)⁻¹ * (1 - 2 * mfcglA c₂ * ψ) := by
    field_simp [mfcglA_ne_zero c₂]; ring
  dsimp only [mfcglIsoRadius]
  rw [hsub, div_mul_eq_div_div, div_self (neg_ne_zero.mpr (inv_ne_zero h2A)), one_div]

/-- The polar isostable coordinate `mfcglIso` vanishes identically along `mfcglLimitCycle`. -/
@[simp] theorem mfcglIso_mfcglLimitCycle (c₂ t : ℝ) : mfcglIso c₂ (mfcglLimitCycle c₂ t) = 0 := by
  simp [mfcglIso, mfcglLimitCycle_norm_sq]

/-- Along any trajectory of `mfcglF c₂` away from the origin, $\dot{\psi} = -2\psi$. -/
theorem hasDerivAt_mfcglIso_along_mfcglF {c₂ t : ℝ} {x : ℝ → Fin 2 → ℝ}
    (hx : HasDerivAt x (mfcglF c₂ (x t)) t) (hpos : x t 0 ^ 2 + x t 1 ^ 2 ≠ 0) :
    HasDerivAt (fun s ↦ mfcglIso c₂ (x s)) (-2 * mfcglIso c₂ (x t)) t := by
  have hx0 : HasDerivAt (fun s ↦ x s 0) (mfcglF c₂ (x t) 0) t := (hasDerivAt_pi.mp hx) 0
  have hx1 : HasDerivAt (fun s ↦ x s 1) (mfcglF c₂ (x t) 1) t := (hasDerivAt_pi.mp hx) 1
  set R : ℝ := x t 0 ^ 2 + x t 1 ^ 2
  have hR : HasDerivAt (fun s ↦ x s 0 ^ 2 + x s 1 ^ 2) (2 * R * (1 - R)) t :=
    ((hx0.pow 2).add (hx1.pow 2)).congr_deriv (by
      simp only [mfcglF_apply_zero, mfcglF_apply_one, Nat.cast_ofNat, R]; ring)
  refine (((hasDerivAt_const t (1 : ℝ)).sub (hR.inv hpos)).div_const
      (2 * mfcglA c₂)).congr_deriv ?_
  dsimp only [mfcglIso]
  change (0 - -(2 * R * (1 - R)) / R ^ 2) / (2 * mfcglA c₂) = -2 * ((1 - R⁻¹) / (2 * mfcglA c₂))
  field_simp [hpos, mfcglA_ne_zero c₂]; ring

/-- For any nonzero planar point $x$, `mfcglIsoRadius` recovers the Euclidean radius
$\sqrt{x_0^2 + x_1^2}$ from `mfcglIso c₂ x`. -/
theorem mfcglIsoRadius_mfcglIso (c₂ : ℝ) {x : Fin 2 → ℝ} (hx : 0 < x 0 ^ 2 + x 1 ^ 2) :
    mfcglIsoRadius c₂ (mfcglIso c₂ x) = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  dsimp only [mfcglIsoRadius, mfcglIso]; congr 1; field_simp [mfcglA_ne_zero c₂, hx.ne']; ring

/-! ### Unaveraged kernels, averaged interaction functions, and `Defs` bridge -/

/-- First partial Jacobian $J_1 = \partial \vec{G} / \partial \vec{x}_i$ of `mfcglG c₁`. -/
def mfcglJ1 (c₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 0, 1 => c₁ | 1, 0 => -c₁ | 1, 1 => -1
/-- Second partial Jacobian $J_2 = \partial \vec{G} / \partial \vec{x}_j$ of `mfcglG c₁`. -/
def mfcglJ2 (c₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => -c₁ | 1, 0 => c₁ | 1, 1 => 1

/-- Diffusive symmetry $J_2 = -J_1$ of the partial Jacobians of `mfcglG`. -/
theorem mfcglJ2_eq_neg_mfcglJ1 (c₁ : ℝ) : mfcglJ2 c₁ = -mfcglJ1 c₁ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mfcglJ1, mfcglJ2]
/-- Exact linear decomposition $\vec{G}(\vec{x}, \vec{y}) = J_1 \vec{x} + J_2 \vec{y}$. -/
theorem mfcglG_eq_mulVec (c₁ : ℝ) (x y : Fin 2 → ℝ) :
    mfcglG c₁ x y = (mfcglJ1 c₁).mulVec x + (mfcglJ2 c₁).mulVec y := by
  ext i; fin_cases i <;>
    simp [mfcglJ1, mfcglJ2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- First unaveraged interaction kernel $h_1(\theta_1, \theta_2)$ of the MF-CGLE. -/
noncomputable def mfcglKernel1 (c₁ c₂ θ₁ θ₂ : ℝ) : ℝ :=
  dotProduct (mfcglZ0Phase c₂ θ₁) (mfcglG c₁ (rHatPhase θ₁) (rHatPhase θ₂))
/-- Second unaveraged interaction kernel $h_2(\theta_1, \theta_2)$ of the MF-CGLE. -/
noncomputable def mfcglKernel2 (c₁ c₂ θ₁ θ₂ : ℝ) : ℝ :=
  dotProduct (mfcglZ0Phase c₂ θ₁) ((mfcglJ1 c₁).mulVec (mfcglG1Phase c₂ θ₁)) +
    dotProduct (mfcglZ1Phase c₂ θ₁) (mfcglG c₁ (rHatPhase θ₁) (rHatPhase θ₂))
/-- Third unaveraged interaction kernel $h_3(\theta_1, \theta_2)$ of the MF-CGLE. -/
noncomputable def mfcglKernel3 (c₁ c₂ θ₁ θ₂ : ℝ) : ℝ :=
  dotProduct (mfcglZ0Phase c₂ θ₁) ((mfcglJ2 c₁).mulVec (mfcglG1Phase c₂ θ₂))
/-- Fourth unaveraged interaction kernel $h_4(\theta_1, \theta_2)$ of the MF-CGLE. -/
noncomputable def mfcglKernel4 (c₁ c₂ θ₁ θ₂ : ℝ) : ℝ :=
  dotProduct (mfcglI0Phase c₂ θ₁) (mfcglG c₁ (rHatPhase θ₁) (rHatPhase θ₂))
/-- Fifth unaveraged interaction kernel $h_5(\theta_1, \theta_2)$ of the MF-CGLE. -/
noncomputable def mfcglKernel5 (c₁ c₂ θ₁ θ₂ : ℝ) : ℝ :=
  dotProduct (mfcglI0Phase c₂ θ₁) ((mfcglJ1 c₁).mulVec (mfcglG1Phase c₂ θ₁)) +
    dotProduct (mfcglI1Phase c₂ θ₁) (mfcglG c₁ (rHatPhase θ₁) (rHatPhase θ₂))
/-- Sixth unaveraged interaction kernel $h_6(\theta_1, \theta_2)$ of the MF-CGLE. -/
noncomputable def mfcglKernel6 (c₁ c₂ θ₁ θ₂ : ℝ) : ℝ :=
  dotProduct (mfcglI0Phase c₂ θ₁) ((mfcglJ2 c₁).mulVec (mfcglG1Phase c₂ θ₂))

/-- Closed-form averaged phase interaction function $H_1(\chi)$. -/
noncomputable def mfcglH1 (c₁ c₂ χ : ℝ) : ℝ :=
  (c₂ - c₁) * (Real.cos χ - 1) + (1 + c₁ * c₂) * Real.sin χ
/-- Closed-form averaged self-isostable phase interaction function $H_2(\chi)$. -/
noncomputable def mfcglH2 (c₁ c₂ χ : ℝ) : ℝ :=
  mfcglA c₂ * (1 + c₂ ^ 2) * (c₁ * Real.cos χ - Real.sin χ)
/-- Averaged neighbor-isostable phase interaction function $H_3(\chi) = -H_2(\chi)$. -/
noncomputable def mfcglH3 (c₁ c₂ χ : ℝ) : ℝ :=
  -(mfcglA c₂ * (1 + c₂ ^ 2) * (c₁ * Real.cos χ - Real.sin χ))
/-- Closed-form averaged zero-isostable amplitude interaction function $H_4(\chi)$. -/
noncomputable def mfcglH4 (c₁ c₂ χ : ℝ) : ℝ := (mfcglA c₂)⁻¹ * (c₁ * Real.sin χ + Real.cos χ - 1)
/-- Closed-form averaged self-isostable amplitude interaction function $H_5(\chi)$. -/
noncomputable def mfcglH5 (c₁ c₂ χ : ℝ) : ℝ :=
  2 + (c₁ * c₂ - 3) * Real.cos χ - (3 * c₁ + c₂) * Real.sin χ
/-- Closed-form averaged neighbor-isostable amplitude interaction function $H_6(\chi)$. -/
noncomputable def mfcglH6 (c₁ c₂ χ : ℝ) : ℝ := (c₁ + c₂) * Real.sin χ + (1 - c₁ * c₂) * Real.cos χ

theorem mfcglH1_def (c₁ c₂ χ : ℝ) :
    mfcglH1 c₁ c₂ χ = (c₂ - c₁) * (Real.cos χ - 1) + (1 + c₁ * c₂) * Real.sin χ := rfl
theorem mfcglH2_def (c₁ c₂ χ : ℝ) :
    mfcglH2 c₁ c₂ χ = mfcglA c₂ * (1 + c₂ ^ 2) * (c₁ * Real.cos χ - Real.sin χ) := rfl
theorem mfcglH3_def (c₁ c₂ χ : ℝ) :
    mfcglH3 c₁ c₂ χ = -(mfcglA c₂ * (1 + c₂ ^ 2) * (c₁ * Real.cos χ - Real.sin χ)) := rfl
theorem mfcglH4_def (c₁ c₂ χ : ℝ) :
    mfcglH4 c₁ c₂ χ = (mfcglA c₂)⁻¹ * (c₁ * Real.sin χ + Real.cos χ - 1) := rfl
theorem mfcglH5_def (c₁ c₂ χ : ℝ) :
    mfcglH5 c₁ c₂ χ = 2 + (c₁ * c₂ - 3) * Real.cos χ - (3 * c₁ + c₂) * Real.sin χ := rfl
theorem mfcglH6_def (c₁ c₂ χ : ℝ) :
    mfcglH6 c₁ c₂ χ = (c₁ + c₂) * Real.sin χ + (1 - c₁ * c₂) * Real.cos χ := rfl

/-- Phase-shift invariance $h_1(u, u + \chi) = H_1(\chi)$ of the first MF-CGLE kernel. -/
theorem mfcglKernel1_shift (c₁ c₂ u χ : ℝ) : mfcglKernel1 c₁ c₂ u (u + χ) = mfcglH1 c₁ c₂ χ := by
  simp only [mfcglKernel1, mfcglH1, mfcglZ0Phase, mfcglG_def, rHatPhase, phiHatPhase, dotProduct,
    Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.cos_add, Real.sin_add]
  linear_combination ((c₂ - c₁) * (Real.cos χ - 1) + (1 + c₁ * c₂) * Real.sin χ) *
    Real.cos_sq_add_sin_sq u
/-- Phase-shift invariance $h_2(u, u + \chi) = H_2(\chi)$ of the second MF-CGLE kernel. -/
theorem mfcglKernel2_shift (c₁ c₂ u χ : ℝ) : mfcglKernel2 c₁ c₂ u (u + χ) = mfcglH2 c₁ c₂ χ := by
  have hA := mfcglA_mul_one_add_sq c₂
  simp only [mfcglKernel2, mfcglH2, mfcglZ0Phase, mfcglZ1Phase, mfcglG1Phase, mfcglG_def, mfcglJ1,
    rHatPhase, phiHatPhase, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.cos_add, Real.sin_add, hA]
  linear_combination c₁ * (Real.cos u ^ 2 + Real.sin u ^ 2) * hA +
    (mfcglA c₂)⁻¹ * (c₁ * Real.cos χ - Real.sin χ) * Real.cos_sq_add_sin_sq u
/-- Phase-shift invariance $h_3(u, u + \chi) = H_3(\chi)$ of the third MF-CGLE kernel. -/
theorem mfcglKernel3_shift (c₁ c₂ u χ : ℝ) : mfcglKernel3 c₁ c₂ u (u + χ) = mfcglH3 c₁ c₂ χ := by
  simp only [mfcglKernel3, mfcglH3, mfcglZ0Phase, mfcglG1Phase, mfcglJ2, rHatPhase, phiHatPhase,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_add,
    Real.sin_add]
  linear_combination -(mfcglA c₂ * (1 + c₂ ^ 2) * (c₁ * Real.cos χ - Real.sin χ)) *
    Real.cos_sq_add_sin_sq u
/-- Phase-shift invariance $h_4(u, u + \chi) = H_4(\chi)$ of the fourth MF-CGLE kernel. -/
theorem mfcglKernel4_shift (c₁ c₂ u χ : ℝ) : mfcglKernel4 c₁ c₂ u (u + χ) = mfcglH4 c₁ c₂ χ := by
  simp only [mfcglKernel4, mfcglH4, mfcglI0Phase, mfcglG_def, rHatPhase, dotProduct,
    Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.cos_add, Real.sin_add]
  linear_combination (mfcglA c₂)⁻¹ * (c₁ * Real.sin χ + Real.cos χ - 1) * Real.cos_sq_add_sin_sq u
/-- Phase-shift invariance $h_5(u, u + \chi) = H_5(\chi)$ of the fifth MF-CGLE kernel. -/
theorem mfcglKernel5_shift (c₁ c₂ u χ : ℝ) : mfcglKernel5 c₁ c₂ u (u + χ) = mfcglH5 c₁ c₂ χ := by
  have hA := inv_mul_cancel₀ (mfcglA_ne_zero c₂)
  simp only [mfcglKernel5, mfcglH5, mfcglI0Phase, mfcglI1Phase, mfcglG1Phase, mfcglG_def, mfcglJ1,
    rHatPhase, phiHatPhase, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.cos_add, Real.sin_add]
  linear_combination (c₁ * c₂ - 1) * (Real.cos u ^ 2 + Real.sin u ^ 2) * hA +
    (2 + (c₁ * c₂ - 3) * Real.cos χ - (3 * c₁ + c₂) * Real.sin χ) * Real.cos_sq_add_sin_sq u
/-- Phase-shift invariance $h_6(u, u + \chi) = H_6(\chi)$ of the sixth MF-CGLE kernel. -/
theorem mfcglKernel6_shift (c₁ c₂ u χ : ℝ) : mfcglKernel6 c₁ c₂ u (u + χ) = mfcglH6 c₁ c₂ χ := by
  have hA := inv_mul_cancel₀ (mfcglA_ne_zero c₂)
  simp only [mfcglKernel6, mfcglH6, mfcglI0Phase, mfcglG1Phase, mfcglJ2, rHatPhase, phiHatPhase,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_add, Real.sin_add]
  linear_combination ((c₁ + c₂) * Real.sin χ + (1 - c₁ * c₂) * Real.cos χ) *
    ((Real.cos u ^ 2 + Real.sin u ^ 2) * hA + Real.cos_sq_add_sin_sq u)
/-- Period-average evaluation $\frac{1}{2\pi}\int_0^{2\pi} h_1(u, u + \chi)\,\mathrm{d}u =
H_1(\chi)$ for the MF-CGLE. -/
theorem phaseAverage_mfcglKernel1 (c₁ c₂ χ : ℝ) :
    phaseAverage (fun u ↦ mfcglKernel1 c₁ c₂ u (u + χ)) = mfcglH1 c₁ c₂ χ :=
  (congrArg phaseAverage (funext (mfcglKernel1_shift c₁ c₂ · χ))).trans (phaseAverage_const _)
/-- Period-average evaluation $\frac{1}{2\pi}\int_0^{2\pi} h_2(u, u + \chi)\,\mathrm{d}u =
H_2(\chi)$ for the MF-CGLE. -/
theorem phaseAverage_mfcglKernel2 (c₁ c₂ χ : ℝ) :
    phaseAverage (fun u ↦ mfcglKernel2 c₁ c₂ u (u + χ)) = mfcglH2 c₁ c₂ χ :=
  (congrArg phaseAverage (funext (mfcglKernel2_shift c₁ c₂ · χ))).trans (phaseAverage_const _)
/-- Period-average evaluation $\frac{1}{2\pi}\int_0^{2\pi} h_3(u, u + \chi)\,\mathrm{d}u =
H_3(\chi)$ for the MF-CGLE. -/
theorem phaseAverage_mfcglKernel3 (c₁ c₂ χ : ℝ) :
    phaseAverage (fun u ↦ mfcglKernel3 c₁ c₂ u (u + χ)) = mfcglH3 c₁ c₂ χ :=
  (congrArg phaseAverage (funext (mfcglKernel3_shift c₁ c₂ · χ))).trans (phaseAverage_const _)
/-- Period-average evaluation $\frac{1}{2\pi}\int_0^{2\pi} h_4(u, u + \chi)\,\mathrm{d}u =
H_4(\chi)$ for the MF-CGLE. -/
theorem phaseAverage_mfcglKernel4 (c₁ c₂ χ : ℝ) :
    phaseAverage (fun u ↦ mfcglKernel4 c₁ c₂ u (u + χ)) = mfcglH4 c₁ c₂ χ :=
  (congrArg phaseAverage (funext (mfcglKernel4_shift c₁ c₂ · χ))).trans (phaseAverage_const _)
/-- Period-average evaluation $\frac{1}{2\pi}\int_0^{2\pi} h_5(u, u + \chi)\,\mathrm{d}u =
H_5(\chi)$ for the MF-CGLE. -/
theorem phaseAverage_mfcglKernel5 (c₁ c₂ χ : ℝ) :
    phaseAverage (fun u ↦ mfcglKernel5 c₁ c₂ u (u + χ)) = mfcglH5 c₁ c₂ χ :=
  (congrArg phaseAverage (funext (mfcglKernel5_shift c₁ c₂ · χ))).trans (phaseAverage_const _)
/-- Period-average evaluation $\frac{1}{2\pi}\int_0^{2\pi} h_6(u, u + \chi)\,\mathrm{d}u =
H_6(\chi)$ for the MF-CGLE. -/
theorem phaseAverage_mfcglKernel6 (c₁ c₂ χ : ℝ) :
    phaseAverage (fun u ↦ mfcglKernel6 c₁ c₂ u (u + χ)) = mfcglH6 c₁ c₂ χ :=
  (congrArg phaseAverage (funext (mfcglKernel6_shift c₁ c₂ · χ))).trans (phaseAverage_const _)
private lemma inner_toLp_fin2 (x y : Fin 2 → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ = dotProduct x y := by
  simp only [PiLp.inner_apply, dotProduct, Fin.sum_univ_two, Real.inner_apply]

/-- Exact bridge identifying `(mfcglH1 .. mfcglH6)` with `Defs.averagedInteractions` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem averagedInteractions_mfcgl (c₁ c₂ : ℝ) :
    averagedInteractions
        (fun θ ↦ WithLp.toLp 2 (mfcglZ0Phase c₂ θ)) (fun θ ↦ WithLp.toLp 2 (mfcglZ1Phase c₂ θ))
        (fun θ ↦ WithLp.toLp 2 (mfcglI0Phase c₂ θ)) (fun θ ↦ WithLp.toLp 2 (mfcglI1Phase c₂ θ))
        (fun θ ↦ WithLp.toLp 2 (mfcglG1Phase c₂ θ)) (fun θ ↦ WithLp.toLp 2 (rHatPhase θ))
        (fun x y ↦ WithLp.toLp 2 (mfcglG c₁ x.ofLp y.ofLp))
        (fun _ _ ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (mfcglJ1 c₁))
        (fun _ _ ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (mfcglJ2 c₁)) =
      { H₁ := mfcglH1 c₁ c₂, H₂ := mfcglH2 c₁ c₂, H₃ := mfcglH3 c₁ c₂,
        H₄ := mfcglH4 c₁ c₂, H₅ := mfcglH5 c₁ c₂, H₆ := mfcglH6 c₁ c₂ } := by
  ext χ
  · change averagedKernel (interactionH1 _ _ _) χ = mfcglH1 c₁ c₂ χ
    simp only [averagedKernel_def, interactionH1_def, inner_toLp_fin2]
    exact phaseAverage_mfcglKernel1 c₁ c₂ χ
  · change averagedKernel (interactionH2 _ _ _ _ _ _) χ = mfcglH2 c₁ c₂ χ
    rw [averagedKernel_def]; simp only [interactionH2_def, Matrix.toEuclideanCLM_toLp,
      inner_toLp_fin2]; exact phaseAverage_mfcglKernel2 c₁ c₂ χ
  · change averagedKernel (interactionH3 _ _ _) χ = mfcglH3 c₁ c₂ χ
    rw [averagedKernel_def]; simp only [interactionH3_def, Matrix.toEuclideanCLM_toLp,
      inner_toLp_fin2]; exact phaseAverage_mfcglKernel3 c₁ c₂ χ
  · change averagedKernel (interactionH4 _ _ _) χ = mfcglH4 c₁ c₂ χ
    simp only [averagedKernel_def, interactionH4_def, inner_toLp_fin2]
    exact phaseAverage_mfcglKernel4 c₁ c₂ χ
  · change averagedKernel (interactionH5 _ _ _ _ _ _) χ = mfcglH5 c₁ c₂ χ
    rw [averagedKernel_def]; simp only [interactionH5_def, Matrix.toEuclideanCLM_toLp,
      inner_toLp_fin2]; exact phaseAverage_mfcglKernel5 c₁ c₂ χ
  · change averagedKernel (interactionH6 _ _ _) χ = mfcglH6 c₁ c₂ χ
    rw [averagedKernel_def]; simp only [interactionH6_def, Matrix.toEuclideanCLM_toLp,
      inner_toLp_fin2]; exact phaseAverage_mfcglKernel6 c₁ c₂ χ

/-- Antisymmetry $H_2(\chi) = -H_3(\chi)$ between the self- and neighbor-isostable phase
interaction functions of the MF-CGLE. -/
theorem mfcglH2_eq_neg_mfcglH3 (c₁ c₂ χ : ℝ) : mfcglH2 c₁ c₂ χ = -mfcglH3 c₁ c₂ χ := by
  simp [mfcglH2, mfcglH3]
/-- Zero-lag vanishing $H_1(0) = 0$ of `mfcglH1`. -/
@[simp] theorem mfcglH1_zero (c₁ c₂ : ℝ) : mfcglH1 c₁ c₂ 0 = 0 := by simp [mfcglH1]
/-- Zero-lag vanishing $H_4(0) = 0$ of `mfcglH4`. -/
@[simp] theorem mfcglH4_zero (c₁ c₂ : ℝ) : mfcglH4 c₁ c₂ 0 = 0 := by simp [mfcglH4]
/-- Zero-lag diffusive cancellation $H_5(0) = -H_6(0)$ for the MF-CGLE amplitude interactions. -/
theorem mfcglH5_zero_eq_neg_mfcglH6_zero (c₁ c₂ : ℝ) :
    mfcglH5 c₁ c₂ 0 = -mfcglH6 c₁ c₂ 0 := by simp [mfcglH5, mfcglH6]; ring
/-- Joint $2\pi$-periodicity of the six MF-CGLE interaction functions $H_1, \ldots, H_6$. -/
theorem periodic_mfcglH (c₁ c₂ : ℝ) :
    Function.Periodic (mfcglH1 c₁ c₂) (2 * Real.pi) ∧
      Function.Periodic (mfcglH2 c₁ c₂) (2 * Real.pi) ∧
      Function.Periodic (mfcglH3 c₁ c₂) (2 * Real.pi) ∧
      Function.Periodic (mfcglH4 c₁ c₂) (2 * Real.pi) ∧
      Function.Periodic (mfcglH5 c₁ c₂) (2 * Real.pi) ∧
      Function.Periodic (mfcglH6 c₁ c₂) (2 * Real.pi) :=
  ⟨fun _ ↦ by simp [mfcglH1, Real.cos_add_two_pi, Real.sin_add_two_pi],
   fun _ ↦ by simp [mfcglH2, Real.cos_add_two_pi, Real.sin_add_two_pi],
   fun _ ↦ by simp [mfcglH3, Real.cos_add_two_pi, Real.sin_add_two_pi],
   fun _ ↦ by simp [mfcglH4, Real.cos_add_two_pi, Real.sin_add_two_pi],
   fun _ ↦ by simp [mfcglH5, Real.cos_add_two_pi, Real.sin_add_two_pi],
   fun _ ↦ by simp [mfcglH6, Real.cos_add_two_pi, Real.sin_add_two_pi]⟩

/-- Derivative $H_1'(\chi)$ of `mfcglH1`. -/
noncomputable def mfcglH1Deriv (c₁ c₂ χ : ℝ) : ℝ :=
  -(c₂ - c₁) * Real.sin χ + (1 + c₁ * c₂) * Real.cos χ
/-- Derivative $H_2'(\chi)$ of `mfcglH2`. -/
noncomputable def mfcglH2Deriv (c₁ c₂ χ : ℝ) : ℝ :=
  mfcglA c₂ * (1 + c₂ ^ 2) * (-c₁ * Real.sin χ - Real.cos χ)
/-- Derivative $H_3'(\chi) = -H_2'(\chi)$ of `mfcglH3`. -/
noncomputable def mfcglH3Deriv (c₁ c₂ χ : ℝ) : ℝ :=
  -(mfcglA c₂ * (1 + c₂ ^ 2) * (-c₁ * Real.sin χ - Real.cos χ))
/-- Derivative $H_4'(\chi)$ of `mfcglH4`. -/
noncomputable def mfcglH4Deriv (c₁ c₂ χ : ℝ) : ℝ := (mfcglA c₂)⁻¹ * (c₁ * Real.cos χ - Real.sin χ)
/-- Derivative $H_5'(\chi)$ of `mfcglH5`. -/
noncomputable def mfcglH5Deriv (c₁ c₂ χ : ℝ) : ℝ :=
  -(c₁ * c₂ - 3) * Real.sin χ - (3 * c₁ + c₂) * Real.cos χ
/-- Derivative $H_6'(\chi)$ of `mfcglH6`. -/
noncomputable def mfcglH6Deriv (c₁ c₂ χ : ℝ) : ℝ :=
  (c₁ + c₂) * Real.cos χ - (1 - c₁ * c₂) * Real.sin χ

theorem mfcglH1Deriv_def (c₁ c₂ χ : ℝ) :
    mfcglH1Deriv c₁ c₂ χ = -(c₂ - c₁) * Real.sin χ + (1 + c₁ * c₂) * Real.cos χ := rfl
theorem mfcglH2Deriv_def (c₁ c₂ χ : ℝ) :
    mfcglH2Deriv c₁ c₂ χ = mfcglA c₂ * (1 + c₂ ^ 2) * (-c₁ * Real.sin χ - Real.cos χ) := rfl
theorem mfcglH3Deriv_def (c₁ c₂ χ : ℝ) :
    mfcglH3Deriv c₁ c₂ χ = -(mfcglA c₂ * (1 + c₂ ^ 2) * (-c₁ * Real.sin χ - Real.cos χ)) := rfl
theorem mfcglH4Deriv_def (c₁ c₂ χ : ℝ) :
    mfcglH4Deriv c₁ c₂ χ = (mfcglA c₂)⁻¹ * (c₁ * Real.cos χ - Real.sin χ) := rfl
theorem mfcglH5Deriv_def (c₁ c₂ χ : ℝ) :
    mfcglH5Deriv c₁ c₂ χ = -(c₁ * c₂ - 3) * Real.sin χ - (3 * c₁ + c₂) * Real.cos χ := rfl
theorem mfcglH6Deriv_def (c₁ c₂ χ : ℝ) :
    mfcglH6Deriv c₁ c₂ χ = (c₁ + c₂) * Real.cos χ - (1 - c₁ * c₂) * Real.sin χ := rfl

private lemma hasDerivAt_trig_combo (a b c χ : ℝ) :
    HasDerivAt (fun x ↦ a + b * Real.cos x + c * Real.sin x)
      (-b * Real.sin χ + c * Real.cos χ) χ :=
  (((hasDerivAt_const χ a).add ((Real.hasDerivAt_cos χ).const_mul b)).add
    ((Real.hasDerivAt_sin χ).const_mul c)).congr_deriv (by ring)

/-- Derivative of `mfcglH1 c₁ c₂` at phase lag $\chi$. -/
theorem hasDerivAt_mfcglH1 (c₁ c₂ χ : ℝ) :
    HasDerivAt (mfcglH1 c₁ c₂) (mfcglH1Deriv c₁ c₂ χ) χ := by
  rw [show mfcglH1 c₁ c₂ = fun x ↦ -(c₂ - c₁) + (c₂ - c₁) * Real.cos x +
    (1 + c₁ * c₂) * Real.sin x by ext x; simp [mfcglH1]; ring]
  exact (hasDerivAt_trig_combo _ _ _ χ).congr_deriv (by simp [mfcglH1Deriv])
/-- Derivative of `mfcglH2 c₁ c₂` at phase lag $\chi$. -/
theorem hasDerivAt_mfcglH2 (c₁ c₂ χ : ℝ) :
    HasDerivAt (mfcglH2 c₁ c₂) (mfcglH2Deriv c₁ c₂ χ) χ := by
  rw [show mfcglH2 c₁ c₂ = fun x ↦ 0 + (mfcglA c₂ * (1 + c₂ ^ 2) * c₁) * Real.cos x +
    (-(mfcglA c₂ * (1 + c₂ ^ 2))) * Real.sin x by ext x; simp [mfcglH2]; ring]
  exact (hasDerivAt_trig_combo _ _ _ χ).congr_deriv (by simp [mfcglH2Deriv]; ring)
/-- Derivative of `mfcglH3 c₁ c₂` at phase lag $\chi$. -/
theorem hasDerivAt_mfcglH3 (c₁ c₂ χ : ℝ) :
    HasDerivAt (mfcglH3 c₁ c₂) (mfcglH3Deriv c₁ c₂ χ) χ := by
  rw [show mfcglH3 c₁ c₂ = fun x ↦ -mfcglH2 c₁ c₂ x by ext x; simp [mfcglH3, mfcglH2]]
  exact (hasDerivAt_mfcglH2 c₁ c₂ χ).neg
/-- Derivative of `mfcglH4 c₁ c₂` at phase lag $\chi$. -/
theorem hasDerivAt_mfcglH4 (c₁ c₂ χ : ℝ) :
    HasDerivAt (mfcglH4 c₁ c₂) (mfcglH4Deriv c₁ c₂ χ) χ := by
  rw [show mfcglH4 c₁ c₂ = fun x ↦ -(mfcglA c₂)⁻¹ + (mfcglA c₂)⁻¹ * Real.cos x +
    ((mfcglA c₂)⁻¹ * c₁) * Real.sin x by ext x; simp [mfcglH4]; ring]
  exact (hasDerivAt_trig_combo _ _ _ χ).congr_deriv (by simp [mfcglH4Deriv]; ring)
/-- Derivative of `mfcglH5 c₁ c₂` at phase lag $\chi$. -/
theorem hasDerivAt_mfcglH5 (c₁ c₂ χ : ℝ) :
    HasDerivAt (mfcglH5 c₁ c₂) (mfcglH5Deriv c₁ c₂ χ) χ := by
  rw [show mfcglH5 c₁ c₂ = fun x ↦ 2 + (c₁ * c₂ - 3) * Real.cos x +
    (-(3 * c₁ + c₂)) * Real.sin x by ext x; simp [mfcglH5]; ring]
  exact (hasDerivAt_trig_combo _ _ _ χ).congr_deriv (by simp [mfcglH5Deriv]; ring)
/-- Derivative of `mfcglH6 c₁ c₂` at phase lag $\chi$. -/
theorem hasDerivAt_mfcglH6 (c₁ c₂ χ : ℝ) :
    HasDerivAt (mfcglH6 c₁ c₂) (mfcglH6Deriv c₁ c₂ χ) χ := by
  rw [show mfcglH6 c₁ c₂ = fun x ↦ 0 + (1 - c₁ * c₂) * Real.cos x + (c₁ + c₂) * Real.sin x
    by ext x; simp [mfcglH6]; ring]
  exact (hasDerivAt_trig_combo _ _ _ χ).congr_deriv (by simp [mfcglH6Deriv]; ring)

/-- Closed-form `deriv` evaluation for `mfcglH1 c₁ c₂`. -/
@[simp] theorem deriv_mfcglH1 (c₁ c₂ χ : ℝ) :
    deriv (mfcglH1 c₁ c₂) χ = mfcglH1Deriv c₁ c₂ χ := (hasDerivAt_mfcglH1 c₁ c₂ χ).deriv
/-- Closed-form `deriv` evaluation for `mfcglH2 c₁ c₂`. -/
@[simp] theorem deriv_mfcglH2 (c₁ c₂ χ : ℝ) :
    deriv (mfcglH2 c₁ c₂) χ = mfcglH2Deriv c₁ c₂ χ := (hasDerivAt_mfcglH2 c₁ c₂ χ).deriv
/-- Closed-form `deriv` evaluation for `mfcglH3 c₁ c₂`. -/
@[simp] theorem deriv_mfcglH3 (c₁ c₂ χ : ℝ) :
    deriv (mfcglH3 c₁ c₂) χ = mfcglH3Deriv c₁ c₂ χ := (hasDerivAt_mfcglH3 c₁ c₂ χ).deriv
/-- Closed-form `deriv` evaluation for `mfcglH4 c₁ c₂`. -/
@[simp] theorem deriv_mfcglH4 (c₁ c₂ χ : ℝ) :
    deriv (mfcglH4 c₁ c₂) χ = mfcglH4Deriv c₁ c₂ χ := (hasDerivAt_mfcglH4 c₁ c₂ χ).deriv
/-- Closed-form `deriv` evaluation for `mfcglH5 c₁ c₂`. -/
@[simp] theorem deriv_mfcglH5 (c₁ c₂ χ : ℝ) :
    deriv (mfcglH5 c₁ c₂) χ = mfcglH5Deriv c₁ c₂ χ := (hasDerivAt_mfcglH5 c₁ c₂ χ).deriv
/-- Closed-form `deriv` evaluation for `mfcglH6 c₁ c₂`. -/
@[simp] theorem deriv_mfcglH6 (c₁ c₂ χ : ℝ) :
    deriv (mfcglH6 c₁ c₂) χ = mfcglH6Deriv c₁ c₂ χ := (hasDerivAt_mfcglH6 c₁ c₂ χ).deriv

/-! ### Phase-isostable synchrony stability and exact agreement with full dynamics -/

/-- Full synchrony $(\Phi, \Psi, \Omega) = (0, 0, c_2)$ satisfies `IsPhaseLockedState` on the
averaged MF-CGLE network for every connectivity matrix $w$. -/
theorem isPhaseLockedState_mfcgl_sync {N : ℕ} (c₁ c₂ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ) :
    IsPhaseLockedState c₂ (-2) ε w (mfcglH1 c₁ c₂) (mfcglH2 c₁ c₂) (mfcglH3 c₁ c₂)
      (mfcglH4 c₁ c₂) (mfcglH5 c₁ c₂) (mfcglH6 c₁ c₂) 0 0 c₂ :=
  isPhaseLockedState_sync_of_zero_interaction c₂ (-2) ε w _ _ _ _ _ _
    (mfcglH1_zero c₁ c₂) (mfcglH4_zero c₁ c₂)
/-- Reduced $2 \times 2$ synchrony stability matrix $\mathcal{M}(0)$ with $\kappa = -2$. -/
noncomputable def mfcglPISyncMatrix (c₁ c₂ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -ε * mfcglH1Deriv c₁ c₂ 0 | 0, 1 => ε * mfcglH2 c₁ c₂ 0
    | 1, 0 => -ε * mfcglH4Deriv c₁ c₂ 0 | 1, 1 => -2 + ε * mfcglH5 c₁ c₂ 0
/-- Exact bridge identifying `mfcglPISyncMatrix` with `SynchronyStability.syncReducedMatrix`. -/
theorem mfcglPISyncMatrix_eq_syncReducedMatrix (c₁ c₂ ε : ℝ) :
    mfcglPISyncMatrix c₁ c₂ ε = syncReducedMatrix (-2) ε (mfcglH1 c₁ c₂) (mfcglH2 c₁ c₂)
      (mfcglH3 c₁ c₂) (mfcglH4 c₁ c₂) (mfcglH5 c₁ c₂) (mfcglH6 c₁ c₂) 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mfcglPISyncMatrix]
/-- The trace of `mfcglPISyncMatrix c₁ c₂ ε` equals $-2(1 + \varepsilon)$. -/
theorem mfcglPISyncMatrix_trace (c₁ c₂ ε : ℝ) :
    (mfcglPISyncMatrix c₁ c₂ ε).trace = -2 * (1 + ε) := by
  simp [Matrix.trace_fin_two, mfcglPISyncMatrix, mfcglH1Deriv, mfcglH5]; ring
/-- The determinant of `mfcglPISyncMatrix c₁ c₂ ε` equals
$\varepsilon(2(1 + c_1 c_2) + \varepsilon(1 + c_1^2))$. -/
theorem mfcglPISyncMatrix_det (c₁ c₂ ε : ℝ) :
    (mfcglPISyncMatrix c₁ c₂ ε).det = ε * (2 * (1 + c₁ * c₂) + ε * (1 + c₁ ^ 2)) := by
  simp only [Matrix.det_fin_two, mfcglPISyncMatrix, Matrix.of_apply, mfcglH1Deriv, mfcglH2,
    mfcglH4Deriv, mfcglH5, Real.cos_zero, Real.sin_zero]
  linear_combination ε ^ 2 * (1 + c₂ ^ 2) * c₁ ^ 2 * mul_inv_cancel₀ (mfcglA_ne_zero c₂)
/-- Exact equality between phase-isostable and full-system synchrony stability determinants. -/
theorem mfcglPISyncMatrix_det_eq_full (c₁ c₂ ε : ℝ) :
    (mfcglPISyncMatrix c₁ c₂ ε).det = (mfcglFullSyncMatrix c₁ c₂ ε).det := by
  rw [mfcglPISyncMatrix_det, mfcglFullSyncMatrix_det]
/-- For $\varepsilon \ne 0$, `mfcglPISyncMatrix c₁ c₂ ε` is singular if and only if
$\varepsilon = \varepsilon_s$. -/
theorem mfcglPISyncMatrix_det_eq_zero_iff (c₁ c₂ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    (mfcglPISyncMatrix c₁ c₂ ε).det = 0 ↔ ε = mfcglEpsSync c₁ c₂ := by
  rw [mfcglPISyncMatrix_det_eq_full, mfcglFullSyncMatrix_det_eq_zero_iff c₁ c₂ hε]
/-- Global synchrony stability in the phase-isostable reduction agrees with
`mfcglFullSyncMatrix_hurwitz_iff`. -/
theorem mfcgl_sync_global_stability_iff (c₁ c₂ ε : ℝ) :
    ((-2 : ℝ) + ε * (mfcglH5 c₁ c₂ 0 + mfcglH6 c₁ c₂ 0) < 0 ∧
      (syncReducedMatrix (-2) ε (mfcglH1 c₁ c₂) (mfcglH2 c₁ c₂) (mfcglH3 c₁ c₂)
        (mfcglH4 c₁ c₂) (mfcglH5 c₁ c₂) (mfcglH6 c₁ c₂) 0).IsHurwitzStable) ↔
      -1 < ε ∧ 0 < 2 * ε * (1 + c₁ * c₂) + ε ^ 2 * (1 + c₁ ^ 2) := by
  rw [sync_global_stability_iff, ← mfcglPISyncMatrix_eq_syncReducedMatrix,
    mfcglH5_zero_eq_neg_mfcglH6_zero, neg_add_cancel, mul_zero, add_zero,
    mfcglPISyncMatrix_trace, mfcglPISyncMatrix_det_eq_full, ← mfcglFullSyncMatrix_trace,
    ← mfcglFullSyncMatrix_hurwitz_iff]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by norm_num, h1, h2⟩⟩

end Papers.arxiv_2310_02725.MFCGL
