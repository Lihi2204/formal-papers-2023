module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Angelopoulos, "Supersonic flow past
   an airfoil", arXiv:2312.17408, https://arxiv.org/abs/2312.17408. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17408.SteadyPotentialAndHodograph
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Acoustic Lorentzian Metric, Eikonal Function, and Null Frame in Dynamical Coordinates

Formalization of Section 4 (`\label{hyperbolic}`, Subsections 4.1–4.3) and Subsection 6.1
(`supersonic.tex:616-618`) of Yannis Angelopoulos, *Supersonic flow past an airfoil*
(`arXiv:2312.17408`, `supersonic.tex`):

1. **Acoustic inverse metric $g^{-1}(\Phi)$ and Lorentzian metric $g(\Phi)$** (Subsection 4.1,
   `\eqref{eq:Phi}`, lines 254–295):
   Explicit $2 \times 2$ matrices `acousticInvMetric` and `acousticMetric`, mutual matrix inverse
   identities `acousticMetric_mul_acousticInvMetric` and `acousticInvMetric_mul_acousticMetric`,
   exact determinant formulas `det_acousticInvMetric` and `det_acousticMetric`, Lorentzian
   signature ($\det g(\Phi) < 0$) in the supersonic regime $q > c > |\Phi_1|$, and reduction of
   the steady potential PDE `\eqref{eq:phi}` to the principal wave operator `acousticPrincipalOp`.
2. **Eikonal function, inverse foliation density $\mu$, null frame $(L, \underline{L})$, and
   dynamical coordinates $(t, u)$** (Subsection 4.2, `\eqref{eikonal}`, `\eqref{def:lmu}`,
   `\eqref{def:mu}`, `\eqref{jacobian}`, `\eqref{xytotu}`, lines 305–357; Subsection 6.1,
   lines 616–618):
   Inverse foliation density `invFoliationDensity`, null vector field `nullL` with $L^0 = 1$ and
   $g(L, L) = 0$, conjugate null vector field `nullLBar` with $g(L, \underline{L}) = -2$ and
   $g(\underline{L}, \underline{L}) = 0$, radial vector fields `radialX` and `radialXCheck`,
   rescaled null vector `nullLBarCheck`, dynamical coordinate Jacobian `dynamicalJacobian`,
   exact frame expansion `\eqref{xytotu}` of $(\partial_y, \partial_x)$ in terms of
   $(L, \underline{\check{L}})$, induced boundary metric `flatBoundaryMetric`, and closed-form
   initial inverse foliation density formula `initial_invFoliationDensity_eq_inv_sqrt`.
3. **Null-frame wave operator and Riccati/transport equations** (Subsection 4.3,
   `\eqref{def:omega1}`, `\eqref{def:omega2}`, `\eqref{eq:Phi_null}`, `\eqref{eq:mu}`,
   `\eqref{eq:l1}`, lines 360–408):
   Index lowering `lowerIndex`, genuine `Fin 2` tensor contractions for the null-frame connection
   coefficients `omega1`, `omega2`, and `transportL1RHS`, dynamical-coordinate vector fields
   `dynL`, `dynX`, `dynLBarCheck`, and the exact $C^2$ 1+1D Laplace–Beltrami wave identity
   `mu_mul_dynWaveOp_eq_neg_dynL_dynLBarCheck` and commutator `dynL_dynLBarCheck_eq`.

## Main declarations

- `Papers.arxiv_2312_17408.mat2`, `acousticInvMetric`, `acousticMetric`,
  `acousticMetric_mul_acousticInvMetric`, `acousticInvMetric_mul_acousticMetric`,
  `det_acousticInvMetric`, `det_acousticMetric`, `det_acousticMetric_neg`,
  `acousticPrincipalOp`, `acousticPrincipalOp_eq_neg_div_steadyPotentialOp`.
- `Papers.arxiv_2312_17408.eikonalResidual`, `invFoliationDensity`, `nullL`,
  `nullL_zero_eq_one`, `acousticMetric_nullL_self_eq_zero`, `radialX`, `radialXCheck`,
  `nullLBar`, `nullLBarCheck`, `acousticMetric_nullLBar_relations`, `dynamicalJacobian`,
  `det_dynamicalJacobian`, `partialY_partialX_eq_nullFrame`, `flatBoundaryEmbedding`,
  `flatBoundaryMetric`, `initial_invFoliationDensity_sq_eq`,
  `initial_invFoliationDensity_eq_inv_sqrt`,
  `initial_invFoliationDensity_eq_inv_sqrt_of_partialY_pos`.
- `Papers.arxiv_2312_17408.lowerIndex`, `omega1`, `omega2`, `riccatiMuRHS`, `transportL1RHS`,
  `dynL`, `dynX`, `dynLBarCheck`, `dynWaveOp`, `dynL_dynLBarCheck_eq`,
  `mu_mul_dynWaveOp_eq_neg_dynL_dynLBarCheck`.

## Source correspondence

Corresponds to `supersonic.tex` (`arXiv:2312.17408`):
- Subsection 4.1 (lines 254–295, `\eqref{eq:Phi}`): `acousticInvMetric`, `acousticMetric`,
  `acousticMetric_mul_acousticInvMetric`, `det_acousticMetric`, `acousticPrincipalOp`.
- Subsection 4.2 (lines 305–357, `\eqref{eikonal}`, `\eqref{def:lmu}`, `\eqref{def:mu}`,
  `\eqref{jacobian}`, `\eqref{xytotu}`): `invFoliationDensity`, `nullL`, `nullLBar`, `radialX`,
  `dynamicalJacobian`, `partialY_partialX_eq_nullFrame`.
- Subsection 4.3 (lines 360–408, `\eqref{def:omega1}`, `\eqref{def:omega2}`,
  `\eqref{eq:Phi_null}`, `\eqref{eq:mu}`, `\eqref{eq:l1}`): `lowerIndex`, `omega1`, `omega2`,
  `riccatiMuRHS`, `transportL1RHS`, `dynL_dynLBarCheck_eq`,
  `mu_mul_dynWaveOp_eq_neg_dynL_dynLBarCheck`.
- Subsection 6.1 (lines 616–618): `flatBoundaryEmbedding`, `flatBoundaryMetric`,
  `initial_invFoliationDensity_sq_eq`, `initial_invFoliationDensity_eq_inv_sqrt`,
  `initial_invFoliationDensity_eq_inv_sqrt_of_partialY_pos`.

## Formalization Notes

- In `supersonic.tex` lines 292–293 (`\eqref{eq:Phi}`), the off-diagonal entries $g_{01} = g_{10}$
  of $g(\Phi)$ are printed with a plus sign
  $+\frac{(c^2 - \Phi_1^2)\Phi_1\Phi_2}{c^2(c^2 - \Phi_1^2 - \Phi_2^2)}$ rather than
  $-\frac{(c^2 - \Phi_1^2)\Phi_1\Phi_2}{c^2(c^2 - \Phi_1^2 - \Phi_2^2)}$ required for
  $g(\Phi) g^{-1}(\Phi) = I_2$. See `README.md` (`## Formalization Notes`).
- In `supersonic.tex` line 363, the frame expansion writes $\partial_y = L$ and
  $\partial_x = -\frac{2L^1 + \mu}{2X^1} L + \frac{1}{2X^1}\underline{\check{L}}$, which omits
  the $L^1$ term in $\partial_y$ compared with the exact derivation `\eqref{xytotu}` on line 356
  (`partialY_partialX_eq_nullFrame`). See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2312_17408

open Matrix

/-! ### 1. Acoustic Lorentzian Metric and Principal Wave Operator -/

section AcousticMetric

/-- Explicit $2 \times 2$ real matrix constructor avoiding nested `!![...]` notation. -/
def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i.1, j.1 with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | _, _ => d

@[simp, grind =]
theorem mat2_zero_zero (a b c d : ℝ) : mat2 a b c d 0 0 = a := rfl

@[simp, grind =]
theorem mat2_zero_one (a b c d : ℝ) : mat2 a b c d 0 1 = b := rfl

@[simp, grind =]
theorem mat2_one_zero (a b c d : ℝ) : mat2 a b c d 1 0 = c := rfl

@[simp, grind =]
theorem mat2_one_one (a b c d : ℝ) : mat2 a b c d 1 1 = d := rfl

/-- Acoustic inverse metric $g^{-1}(\Phi)$ in coordinates $(x^0, x^1) = (y, x)$
(`\eqref{eq:Phi}`, lines 272–281):
$$g^{-1}(\Phi) = \begin{bmatrix} -1 & \frac{\Phi_1 \Phi_2}{c^2 - \Phi_1^2} \\
\frac{\Phi_1 \Phi_2}{c^2 - \Phi_1^2} & -\frac{c^2 - \Phi_2^2}{c^2 - \Phi_1^2} \end{bmatrix}.$$ -/
def acousticInvMetric (c Φ₁ Φ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (-1) (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2))
    (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2)) (-(c ^ 2 - Φ₂ ^ 2) / (c ^ 2 - Φ₁ ^ 2))

/-- Acoustic Lorentzian metric $g(\Phi) = (g^{-1}(\Phi))^{-1}$ in coordinates $(x^0, x^1) = (y, x)$
(`\eqref{eq:Phi}`, lines 285–294, with the exact inverse off-diagonal minus sign):
$$g(\Phi) = \begin{bmatrix}
-\frac{(c^2 - \Phi_1^2)(c^2 - \Phi_2^2)}{c^2 (c^2 - \Phi_1^2 - \Phi_2^2)} &
-\frac{(c^2 - \Phi_1^2)\Phi_1 \Phi_2}{c^2 (c^2 - \Phi_1^2 - \Phi_2^2)} \\
-\frac{(c^2 - \Phi_1^2)\Phi_1 \Phi_2}{c^2 (c^2 - \Phi_1^2 - \Phi_2^2)} &
-\frac{(c^2 - \Phi_1^2)^2}{c^2 (c^2 - \Phi_1^2 - \Phi_2^2)} \end{bmatrix}.$$ -/
def acousticMetric (c Φ₁ Φ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2
    (-(c ^ 2 - Φ₁ ^ 2) * (c ^ 2 - Φ₂ ^ 2) / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)))
    (-(c ^ 2 - Φ₁ ^ 2) * Φ₁ * Φ₂ / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)))
    (-(c ^ 2 - Φ₁ ^ 2) * Φ₁ * Φ₂ / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)))
    (-(c ^ 2 - Φ₁ ^ 2) ^ 2 / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)))

theorem acousticInvMetric_def (c Φ₁ Φ₂ : ℝ) :
    acousticInvMetric c Φ₁ Φ₂ =
      mat2 (-1) (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2))
        (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2)) (-(c ^ 2 - Φ₂ ^ 2) / (c ^ 2 - Φ₁ ^ 2)) := rfl

theorem acousticMetric_def (c Φ₁ Φ₂ : ℝ) :
    acousticMetric c Φ₁ Φ₂ =
      mat2
        (-(c ^ 2 - Φ₁ ^ 2) * (c ^ 2 - Φ₂ ^ 2) / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)))
        (-(c ^ 2 - Φ₁ ^ 2) * Φ₁ * Φ₂ / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)))
        (-(c ^ 2 - Φ₁ ^ 2) * Φ₁ * Φ₂ / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)))
        (-(c ^ 2 - Φ₁ ^ 2) ^ 2 / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2))) := rfl

/-- Symmetry of `acousticInvMetric`. -/
theorem acousticInvMetric_transpose (c Φ₁ Φ₂ : ℝ) :
    (acousticInvMetric c Φ₁ Φ₂)ᵀ = acousticInvMetric c Φ₁ Φ₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Symmetry of `acousticMetric`. -/
theorem acousticMetric_transpose (c Φ₁ Φ₂ : ℝ) :
    (acousticMetric c Φ₁ Φ₂)ᵀ = acousticMetric c Φ₁ Φ₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Left matrix inverse identity $g(\Phi) g^{-1}(\Phi) = I_2$ whenever $c \ne 0$,
$c^2 - \Phi_1^2 \ne 0$, and $c^2 - \Phi_1^2 - \Phi_2^2 \ne 0$. -/
theorem acousticMetric_mul_acousticInvMetric {c Φ₁ Φ₂ : ℝ}
    (hc : c ≠ 0) (h1 : c ^ 2 - Φ₁ ^ 2 ≠ 0) (hsup : c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2 ≠ 0) :
    acousticMetric c Φ₁ Φ₂ * acousticInvMetric c Φ₁ Φ₂ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      acousticMetric_def, acousticInvMetric_def, mat2_zero_zero, mat2_zero_one,
      mat2_one_zero, mat2_one_one, Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
  · field_simp [hc, h1, hsup]; ring
  · field_simp [hc, h1, hsup]; ring
  · field_simp [hc, h1, hsup]; ring
  · field_simp [hc, h1, hsup]; ring

/-- Right matrix inverse identity $g^{-1}(\Phi) g(\Phi) = I_2$ whenever $c \ne 0$,
$c^2 - \Phi_1^2 \ne 0$, and $c^2 - \Phi_1^2 - \Phi_2^2 \ne 0$. -/
theorem acousticInvMetric_mul_acousticMetric {c Φ₁ Φ₂ : ℝ}
    (hc : c ≠ 0) (h1 : c ^ 2 - Φ₁ ^ 2 ≠ 0) (hsup : c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2 ≠ 0) :
    acousticInvMetric c Φ₁ Φ₂ * acousticMetric c Φ₁ Φ₂ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      acousticMetric_def, acousticInvMetric_def, mat2_zero_zero, mat2_zero_one,
      mat2_one_zero, mat2_one_one, Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
  · field_simp [hc, h1, hsup]; ring
  · field_simp [hc, h1, hsup]; ring
  · field_simp [hc, h1, hsup]; ring
  · field_simp [hc, h1, hsup]; ring

/-- Exact determinant of the acoustic inverse metric:
$\det g^{-1}(\Phi) = -\frac{c^2 (\Phi_1^2 + \Phi_2^2 - c^2)}{(c^2 - \Phi_1^2)^2}$. -/
theorem det_acousticInvMetric {c Φ₁ Φ₂ : ℝ} (h1 : c ^ 2 - Φ₁ ^ 2 ≠ 0) :
    (acousticInvMetric c Φ₁ Φ₂).det =
      -(c ^ 2 * (Φ₁ ^ 2 + Φ₂ ^ 2 - c ^ 2)) / (c ^ 2 - Φ₁ ^ 2) ^ 2 := by
  rw [Matrix.det_fin_two, acousticInvMetric_def]
  simp only [mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one]
  field_simp [h1]; ring

/-- Exact determinant of the acoustic metric:
$\det g(\Phi) = -\frac{(c^2 - \Phi_1^2)^2}{c^2 (\Phi_1^2 + \Phi_2^2 - c^2)}$. -/
theorem det_acousticMetric {c Φ₁ Φ₂ : ℝ}
    (hc : c ≠ 0) (h1 : c ^ 2 - Φ₁ ^ 2 ≠ 0) (hsup : c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2 ≠ 0) :
    (acousticMetric c Φ₁ Φ₂).det =
      -(c ^ 2 - Φ₁ ^ 2) ^ 2 / (c ^ 2 * (Φ₁ ^ 2 + Φ₂ ^ 2 - c ^ 2)) := by
  have hne : Φ₁ ^ 2 + Φ₂ ^ 2 - c ^ 2 ≠ 0 := by
    intro h; apply hsup; linarith
  rw [Matrix.det_fin_two, acousticMetric_def]
  simp only [mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one]
  field_simp [hc, h1, hsup, hne]; ring

/-- Lorentzian signature in the supersonic regime: when $c > 0$, $|\Phi_1| \ne c$, and
$\Phi_1^2 + \Phi_2^2 > c^2$, the acoustic metric determinant satisfies $\det g(\Phi) < 0$. -/
theorem det_acousticMetric_neg {c Φ₁ Φ₂ : ℝ}
    (hc : 0 < c) (h1 : c ^ 2 - Φ₁ ^ 2 ≠ 0) (hsup : c ^ 2 < Φ₁ ^ 2 + Φ₂ ^ 2) :
    (acousticMetric c Φ₁ Φ₂).det < 0 := by
  have hsup' : c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2 ≠ 0 := by linarith
  rw [det_acousticMetric hc.ne' h1 hsup']
  have hnum : 0 < (c ^ 2 - Φ₁ ^ 2) ^ 2 := sq_pos_of_ne_zero h1
  have hden : 0 < c ^ 2 * (Φ₁ ^ 2 + Φ₂ ^ 2 - c ^ 2) :=
    mul_pos (sq_pos_of_pos hc) (sub_pos.mpr hsup)
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden

/-- Principal second-order wave operator $g^{\alpha\beta}(\Phi)\partial^2_{\alpha\beta}\varphi$
with coordinates $(x^0, x^1) = (y, x)$ and
$(\Phi_1, \Phi_2) = (\partial_y\varphi, \partial_x\varphi)$. -/
def acousticPrincipalOp (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let c := eos.soundSpeed (potentialSpeed φ p)
  let gInv := acousticInvMetric c (partialY φ p) (partialX φ p)
  gInv 0 0 * partialYY φ p + (gInv 0 1 + gInv 1 0) * partialXY φ p + gInv 1 1 * partialXX φ p

/-- Exact rescaling identity relating `acousticPrincipalOp` and `steadyPotentialOp`
(Subsection 4.1, lines 259–261):
$$g^{\alpha\beta}\partial^2_{\alpha\beta}\varphi =
-\frac{c^2}{c^2 - (\partial_y\varphi)^2}\,\mathcal{Q}[\varphi].$$ -/
theorem acousticPrincipalOp_eq_neg_div_steadyPotentialOp (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) (hc : eos.soundSpeed (potentialSpeed φ p) ≠ 0)
    (hy : eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2 ≠ 0) :
    acousticPrincipalOp eos φ p =
      -(eos.soundSpeed (potentialSpeed φ p) ^ 2 /
        (eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2)) *
        steadyPotentialOp eos φ p := by
  dsimp only [acousticPrincipalOp, acousticInvMetric]
  rw [steadyPotentialOp_def]
  simp only [mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one]
  field_simp [hc, hy]; ring

/-- Under $c \ne 0$ and $c^2 - (\partial_y\varphi)^2 \ne 0$, the acoustic principal equation
$g^{\alpha\beta}(\Phi)\partial^2_{\alpha\beta}\varphi = 0$ is equivalent to the steady potential
equation `\eqref{eq:phi}`. -/
theorem acousticPrincipalOp_eq_zero_iff (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hc : eos.soundSpeed (potentialSpeed φ p) ≠ 0)
    (hy : eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2 ≠ 0) :
    acousticPrincipalOp eos φ p = 0 ↔ steadyPotentialOp eos φ p = 0 := by
  rw [acousticPrincipalOp_eq_neg_div_steadyPotentialOp eos φ p hc hy, mul_eq_zero]
  have hfac : -(eos.soundSpeed (potentialSpeed φ p) ^ 2 /
      (eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2)) ≠ 0 := by
    simp [hc, hy]
  tauto

end AcousticMetric

/-! ### 2. Eikonal Function, Inverse Foliation Density, Null Frame, and Dynamical Coordinates -/

section NullFrameAndCoordinates

/-- Eikonal equation residual $g^{\alpha\beta}\partial_\alpha u\,\partial_\beta u$ in
coordinates $(x^0, x^1) = (y, x)$ (`\eqref{eikonal}`, line 308). -/
def eikonalResidual (gInv : Matrix (Fin 2) (Fin 2) ℝ) (uy ux : ℝ) : ℝ :=
  gInv 0 0 * uy ^ 2 + (gInv 0 1 + gInv 1 0) * uy * ux + gInv 1 1 * ux ^ 2

/-- Inverse foliation density $\mu = -\frac{1}{g^{0\alpha}\partial_\alpha u}$
(`\eqref{def:mu}`, line 318). -/
def invFoliationDensity (gInv : Matrix (Fin 2) (Fin 2) ℝ) (uy ux : ℝ) : ℝ :=
  -(1 / (gInv 0 0 * uy + gInv 0 1 * ux))

/-- Outgoing null generator $L^\alpha = -\mu g^{\alpha\beta}\partial_\beta u$
(`\eqref{def:lmu}`, line 314). -/
def nullL (gInv : Matrix (Fin 2) (Fin 2) ℝ) (μ uy ux : ℝ) : Fin 2 → ℝ :=
  fun i ↦ match i.1 with
    | 0 => -μ * (gInv 0 0 * uy + gInv 0 1 * ux)
    | _ => -μ * (gInv 1 0 * uy + gInv 1 1 * ux)

/-- Lorentzian inner product
$g(V, W) = \sum_{\alpha, \beta \in \{0, 1\}} g_{\alpha\beta} V^\alpha W^\beta$. -/
def lorentzInner (g : Matrix (Fin 2) (Fin 2) ℝ) (V W : Fin 2 → ℝ) : ℝ :=
  g 0 0 * V 0 * W 0 + g 0 1 * V 0 * W 1 + g 1 0 * V 1 * W 0 + g 1 1 * V 1 * W 1

/-- Raw spatial radial vector $X_{\mathrm{raw}}^\alpha = -L^\alpha - g^{0\alpha}$ (line 329),
satisfying $X_{\mathrm{raw}}^0 = 0$ and
$X_{\mathrm{raw}}^1 = -L^1 - \frac{\Phi_1\Phi_2}{c^2 - \Phi_1^2}$. -/
def radialXRaw (gInv : Matrix (Fin 2) (Fin 2) ℝ) (L : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ -L i - gInv 0 i

/-- Conjugate incoming null vector $\underline{L} = L + 2 X_{\mathrm{raw}}$ satisfying
$g(L, \underline{L}) = -2$ and $g(\underline{L}, \underline{L}) = 0$ (line 325). -/
def nullLBar (L XRaw : Fin 2 → ℝ) : Fin 2 → ℝ :=
  L + (2 : ℝ) • XRaw

/-- Rescaled incoming null vector $\underline{\check{L}} = \mu \underline{L}$ (line 361). -/
def nullLBarCheck (μ : ℝ) (LBar : Fin 2 → ℝ) : Fin 2 → ℝ :=
  μ • LBar

theorem nullLBarCheck_def (μ : ℝ) (LBar : Fin 2 → ℝ) :
    nullLBarCheck μ LBar = μ • LBar := rfl

/-- Normalized radial vector $\check{X} = \frac{\underline{L} - L}{2}$ (line 333). -/
def radialXCheck (LBar L : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ((1 : ℝ) / 2) • (LBar - L)

theorem radialXCheck_def (LBar L : Fin 2 → ℝ) :
    radialXCheck LBar L = ((1 : ℝ) / 2) • (LBar - L) := rfl

/-- Dynamical radial vector $X = \mu \check{X} = \mu \frac{\underline{L} - L}{2}$ (line 327). -/
def radialX (μ : ℝ) (LBar L : Fin 2 → ℝ) : Fin 2 → ℝ :=
  μ • radialXCheck LBar L

/-- Normalization $L^0 = 1$ for `nullL` when $\mu = \text{invFoliationDensity } g^{-1} u_y u_x$
and $g^{00} u_y + g^{01} u_x \ne 0$ (line 405). -/
theorem nullL_zero_eq_one (gInv : Matrix (Fin 2) (Fin 2) ℝ) {uy ux : ℝ}
    (hden : gInv 0 0 * uy + gInv 0 1 * ux ≠ 0) :
    nullL gInv (invFoliationDensity gInv uy ux) uy ux 0 = 1 := by
  change -( -(1 / (gInv 0 0 * uy + gInv 0 1 * ux))) * (gInv 0 0 * uy + gInv 0 1 * ux) = 1
  field_simp [hden]

/-- Lorentzian nullity $g(L, L) = 0$ whenever $g$ is symmetric with inverse $g^{-1}$ and $u$
solves the eikonal equation `eikonalResidual gInv uy ux = 0` (line 323). -/
theorem acousticMetric_nullL_self_eq_zero {c Φ₁ Φ₂ μ uy ux : ℝ}
    (hc : c ≠ 0) (h1 : c ^ 2 - Φ₁ ^ 2 ≠ 0) (hsup : c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2 ≠ 0)
    (heik : eikonalResidual (acousticInvMetric c Φ₁ Φ₂) uy ux = 0) :
    lorentzInner (acousticMetric c Φ₁ Φ₂)
      (nullL (acousticInvMetric c Φ₁ Φ₂) μ uy ux)
      (nullL (acousticInvMetric c Φ₁ Φ₂) μ uy ux) = 0 := by
  dsimp only [lorentzInner, nullL, eikonalResidual, acousticMetric, acousticInvMetric] at *
  simp only [Fin.val_zero, Fin.val_one, mat2_zero_zero, mat2_zero_one,
    mat2_one_zero, mat2_one_one] at *
  have hid :
      -(c ^ 2 - Φ₁ ^ 2) * (c ^ 2 - Φ₂ ^ 2) / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) *
          (-μ * (-1 * uy + Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2) * ux)) *
          (-μ * (-1 * uy + Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2) * ux)) +
        -(c ^ 2 - Φ₁ ^ 2) * Φ₁ * Φ₂ / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) *
          (-μ * (-1 * uy + Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2) * ux)) *
          (-μ * (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2) * uy + -(c ^ 2 - Φ₂ ^ 2) / (c ^ 2 - Φ₁ ^ 2) * ux)) +
        -(c ^ 2 - Φ₁ ^ 2) * Φ₁ * Φ₂ / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) *
          (-μ * (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2) * uy + -(c ^ 2 - Φ₂ ^ 2) / (c ^ 2 - Φ₁ ^ 2) * ux)) *
          (-μ * (-1 * uy + Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2) * ux)) +
        -(c ^ 2 - Φ₁ ^ 2) ^ 2 / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) *
          (-μ * (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2) * uy + -(c ^ 2 - Φ₂ ^ 2) / (c ^ 2 - Φ₁ ^ 2) * ux)) *
          (-μ * (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2) * uy + -(c ^ 2 - Φ₂ ^ 2) / (c ^ 2 - Φ₁ ^ 2) * ux)) =
      μ ^ 2 * (-1 * uy ^ 2 + (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2) + Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2)) * uy * ux +
        -(c ^ 2 - Φ₂ ^ 2) / (c ^ 2 - Φ₁ ^ 2) * ux ^ 2) := by
    field_simp [hc, h1, hsup]; ring
  rw [hid, heik, mul_zero]

/-- Null-frame normalization $g(L, \underline{L}) = -2$ and nullity
$g(\underline{L}, \underline{L}) = 0$ for any vector $L = (1, L_1)$ satisfying $g(L, L) = 0$
(line 325). -/
theorem acousticMetric_nullLBar_relations {c Φ₁ Φ₂ : ℝ} {L : Fin 2 → ℝ}
    (hc : c ≠ 0) (h1 : c ^ 2 - Φ₁ ^ 2 ≠ 0) (hsup : c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2 ≠ 0)
    (hL0 : L 0 = 1)
    (hnull : lorentzInner (acousticMetric c Φ₁ Φ₂) L L = 0) :
    let XRaw := radialXRaw (acousticInvMetric c Φ₁ Φ₂) L
    let LBar := nullLBar L XRaw
    XRaw 0 = 0 ∧
    XRaw 1 = -L 1 - Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2) ∧
    lorentzInner (acousticMetric c Φ₁ Φ₂) L LBar = -2 ∧
    lorentzInner (acousticMetric c Φ₁ Φ₂) LBar LBar = 0 := by
  intro XRaw LBar
  have hX0 : XRaw 0 = 0 := by
    dsimp only [XRaw, radialXRaw, acousticInvMetric]
    simp only [mat2_zero_zero, hL0]
    ring
  have hX1 : XRaw 1 = -L 1 - Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2) := by
    dsimp only [XRaw, radialXRaw, acousticInvMetric]
    simp only [mat2_zero_one]
  have hLB0 : LBar 0 = 1 := by
    dsimp only [LBar, nullLBar]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hL0, hX0]
    ring
  have hLB1 : LBar 1 = -L 1 - 2 * (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2)) := by
    dsimp only [LBar, nullLBar]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hX1]
    ring
  dsimp only [lorentzInner, acousticMetric] at hnull ⊢
  simp only [mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one,
    hL0, hLB0, hLB1] at hnull ⊢
  refine ⟨hX0, hX1, ?_, ?_⟩
  · have hid :
        (-(c ^ 2 - Φ₁ ^ 2) * (c ^ 2 - Φ₂ ^ 2) / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) * 1 * 1 +
          -(c ^ 2 - Φ₁ ^ 2) * Φ₁ * Φ₂ / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) * 1 *
            (-L 1 - 2 * (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2))) +
          -(c ^ 2 - Φ₁ ^ 2) * Φ₁ * Φ₂ / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) * L 1 * 1 +
          -(c ^ 2 - Φ₁ ^ 2) ^ 2 / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) * L 1 *
            (-L 1 - 2 * (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2)))) +
        (-(c ^ 2 - Φ₁ ^ 2) * (c ^ 2 - Φ₂ ^ 2) / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) * 1 * 1 +
          -(c ^ 2 - Φ₁ ^ 2) * Φ₁ * Φ₂ / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) * 1 * L 1 +
          -(c ^ 2 - Φ₁ ^ 2) * Φ₁ * Φ₂ / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) * L 1 * 1 +
          -(c ^ 2 - Φ₁ ^ 2) ^ 2 / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) * L 1 * L 1) = -2 := by
      field_simp [hc, h1, hsup]; ring
    linarith
  · have hid :
        (-(c ^ 2 - Φ₁ ^ 2) * (c ^ 2 - Φ₂ ^ 2) / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) * 1 * 1 +
          -(c ^ 2 - Φ₁ ^ 2) * Φ₁ * Φ₂ / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) * 1 *
            (-L 1 - 2 * (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2))) +
          -(c ^ 2 - Φ₁ ^ 2) * Φ₁ * Φ₂ / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) *
            (-L 1 - 2 * (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2))) * 1 +
          -(c ^ 2 - Φ₁ ^ 2) ^ 2 / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) *
            (-L 1 - 2 * (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2))) *
            (-L 1 - 2 * (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2)))) -
        (-(c ^ 2 - Φ₁ ^ 2) * (c ^ 2 - Φ₂ ^ 2) / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) * 1 * 1 +
          -(c ^ 2 - Φ₁ ^ 2) * Φ₁ * Φ₂ / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) * 1 * L 1 +
          -(c ^ 2 - Φ₁ ^ 2) * Φ₁ * Φ₂ / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) * L 1 * 1 +
          -(c ^ 2 - Φ₁ ^ 2) ^ 2 / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) * L 1 * L 1) = 0 := by
      field_simp [hc, h1, hsup]; ring
    linarith

/-- Jacobian matrix
$\frac{\partial(y, x)}{\partial(t, u)} = \begin{pmatrix} 1 & 0 \\ L^1 & X^1 \end{pmatrix}$
of the dynamical coordinate transformation `\eqref{jacobian}` (line 343). -/
def dynamicalJacobian (L1 X1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 1 0 L1 X1

/-- Inverse dynamical Jacobian matrix $\frac{\partial(t, u)}{\partial(y, x)} =
\begin{pmatrix} 1 & 0 \\ -L^1 / X^1 & 1 / X^1 \end{pmatrix}$ when $X^1 \ne 0$. -/
def invDynamicalJacobian (L1 X1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 1 0 (-L1 / X1) (1 / X1)

/-- Determinant of `dynamicalJacobian L1 X1` equals $X^1$. -/
theorem det_dynamicalJacobian (L1 X1 : ℝ) :
    (dynamicalJacobian L1 X1).det = X1 := by
  rw [Matrix.det_fin_two, dynamicalJacobian]
  simp

/-- Mutual inverse identity for `dynamicalJacobian` and `invDynamicalJacobian` when $X^1 \ne 0$. -/
theorem dynamicalJacobian_mul_inv {L1 X1 : ℝ} (hX : X1 ≠ 0) :
    dynamicalJacobian L1 X1 * invDynamicalJacobian L1 X1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      dynamicalJacobian, invDynamicalJacobian, mat2_zero_zero, mat2_zero_one,
      mat2_one_zero, mat2_one_one, Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
  · ring
  · ring
  · field_simp [hX]; ring
  · field_simp [hX]; ring

/-- Exact frame expansion of $\partial_y$ and $\partial_x$ in terms of the null frame
$(L, \underline{\check{L}})$ (`\eqref{xytotu}`, line 356):
given $\partial_y = \partial_t - \frac{L^1}{X^1}\partial_u$, $\partial_x = \frac{1}{X^1}\partial_u$,
and $\partial_u = X = \frac{1}{2}\underline{\check{L}} - \frac{\mu}{2} L$, we have
$$\partial_y = \left(1 + \frac{\mu L^1}{2 X^1}\right) L - \frac{L^1}{2 X^1}\underline{\check{L}},
\qquad \partial_x = -\frac{\mu}{2 X^1} L + \frac{1}{2 X^1}\underline{\check{L}}.$$ -/
theorem partialY_partialX_eq_nullFrame {μ L1 X1 dψ_t dψ_u dψ_L dψ_LBarCheck : ℝ}
    (hX : X1 ≠ 0)
    (hL : dψ_L = dψ_t)
    (hX_rel : dψ_u = (1 / 2) * dψ_LBarCheck - (μ / 2) * dψ_L) :
    dψ_t - (L1 / X1) * dψ_u =
      (1 + μ * L1 / (2 * X1)) * dψ_L - (L1 / (2 * X1)) * dψ_LBarCheck ∧
    (1 / X1) * dψ_u =
      -(μ / (2 * X1)) * dψ_L + (1 / (2 * X1)) * dψ_LBarCheck := by
  rw [hX_rel, hL]
  constructor <;> · field_simp [hX]; ring

/-- Tangent embedding $d\Pi : \mathbb{R}^1 \to \mathbb{R}^2$ ($dx \mapsto (0, dx)$) of the flat
initial boundary $\{y = 0\}$ (`supersonic.tex` line 618). -/
def flatBoundaryEmbedding : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 0 else 1

theorem flatBoundaryEmbedding_def :
    flatBoundaryEmbedding = Matrix.of (fun i (_ : Fin 1) ↦ if i = 0 then (0 : ℝ) else 1) := rfl

/-- Induced $1 \times 1$ Riemannian metric $\underline{g} = \Pi g$ on the flat initial boundary
$\{y = 0\}$ (`supersonic.tex` lines 617–618). -/
def flatBoundaryMetric (c Φ₁ Φ₂ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  flatBoundaryEmbeddingᵀ * acousticMetric c Φ₁ Φ₂ * flatBoundaryEmbedding

theorem flatBoundaryMetric_def (c Φ₁ Φ₂ : ℝ) :
    flatBoundaryMetric c Φ₁ Φ₂ =
      flatBoundaryEmbeddingᵀ * acousticMetric c Φ₁ Φ₂ * flatBoundaryEmbedding := rfl

/-- Single component $\underline{g}_{00} = g_{11}$ of the induced metric on $\{y = 0\}$. -/
theorem flatBoundaryMetric_zero_zero (c Φ₁ Φ₂ : ℝ) :
    flatBoundaryMetric c Φ₁ Φ₂ 0 0 =
      -(c ^ 2 - Φ₁ ^ 2) ^ 2 / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)) := by
  rw [flatBoundaryMetric_def, flatBoundaryEmbedding_def, acousticMetric_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
    ↓reduceIte, Fin.reduceEq, mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one]
  ring

private lemma matrix_fin_one_inv_zero_zero (a : ℝ) :
    (Matrix.of (fun (_ _ : Fin 1) ↦ a))⁻¹ 0 0 = a⁻¹ := by
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_one, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Matrix.det_fin_one, Matrix.of_apply, Ring.inverse_eq_inv']

/-- Contravariant component $(\underline{g}^{-1})^{00} =
\frac{c^2(\Phi_1^2 + \Phi_2^2 - c^2)}{(c^2 - \Phi_1^2)^2}$ of the inverse induced boundary
metric on $\{y = 0\}$. -/
theorem flatBoundaryInvMetric_zero_zero {c Φ₁ Φ₂ : ℝ}
    (hc : c ≠ 0) (h1 : c ^ 2 - Φ₁ ^ 2 ≠ 0) (hsup : Φ₁ ^ 2 + Φ₂ ^ 2 - c ^ 2 ≠ 0) :
    (flatBoundaryMetric c Φ₁ Φ₂)⁻¹ 0 0 =
      c ^ 2 * (Φ₁ ^ 2 + Φ₂ ^ 2 - c ^ 2) / (c ^ 2 - Φ₁ ^ 2) ^ 2 := by
  have hmat : flatBoundaryMetric c Φ₁ Φ₂ =
      Matrix.of (fun (_ _ : Fin 1) ↦ flatBoundaryMetric c Φ₁ Φ₂ 0 0) := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [hmat, matrix_fin_one_inv_zero_zero, flatBoundaryMetric_zero_zero]
  have hsup' : c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2 ≠ 0 := by intro h; apply hsup; linarith
  field_simp [hc, h1, hsup, hsup']
  ring

private lemma eikonal_flatBoundary_den_sq {c Φ₁ Φ₂ uy : ℝ} (h1 : c ^ 2 - Φ₁ ^ 2 ≠ 0)
    (heik : eikonalResidual (acousticInvMetric c Φ₁ Φ₂) uy (-1) = 0) :
    (uy + Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2)) ^ 2 =
      c ^ 2 * (Φ₁ ^ 2 + Φ₂ ^ 2 - c ^ 2) / (c ^ 2 - Φ₁ ^ 2) ^ 2 := by
  dsimp only [eikonalResidual, acousticInvMetric] at heik
  simp only [mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one] at heik
  field_simp [h1] at heik ⊢
  linear_combination -(c ^ 2 - Φ₁ ^ 2) * heik

private lemma invFoliationDensity_flatBoundary_eq {c Φ₁ Φ₂ uy : ℝ} :
    invFoliationDensity (acousticInvMetric c Φ₁ Φ₂) uy (-1) =
      1 / (uy + Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2)) := by
  dsimp only [invFoliationDensity, acousticInvMetric]
  simp only [mat2_zero_zero, mat2_zero_one, one_div]
  rw [← inv_neg]
  congr 1
  ring

/-- **Squared initial inverse foliation density identity on $\{y = 0\}$**
(`supersonic.tex` lines 616–618): for any eikonal root on $\{y = 0\}$ ($\partial_x u = -1$),
$$\mu|_{\{y=0\}}^2 = \frac{1}{(\underline{g}^{-1})^{00}} =
\frac{(c^2 - \Phi_1^2)^2}{c^2(\Phi_1^2 + \Phi_2^2 - c^2)}.$$ -/
theorem initial_invFoliationDensity_sq_eq {c Φ₁ Φ₂ uy : ℝ}
    (hc : c ≠ 0) (h1 : c ^ 2 - Φ₁ ^ 2 ≠ 0) (hsup : Φ₁ ^ 2 + Φ₂ ^ 2 - c ^ 2 ≠ 0)
    (heik : eikonalResidual (acousticInvMetric c Φ₁ Φ₂) uy (-1) = 0) :
    invFoliationDensity (acousticInvMetric c Φ₁ Φ₂) uy (-1) ^ 2 =
        1 / (flatBoundaryMetric c Φ₁ Φ₂)⁻¹ 0 0 ∧
      invFoliationDensity (acousticInvMetric c Φ₁ Φ₂) uy (-1) ^ 2 =
        (c ^ 2 - Φ₁ ^ 2) ^ 2 / (c ^ 2 * (Φ₁ ^ 2 + Φ₂ ^ 2 - c ^ 2)) := by
  have hden := eikonal_flatBoundary_den_sq h1 heik
  have hginv := flatBoundaryInvMetric_zero_zero hc h1 hsup
  rw [invFoliationDensity_flatBoundary_eq, div_pow, one_pow, hden, hginv]
  refine ⟨rfl, ?_⟩
  field_simp [hc, h1, hsup]

/-- **Section 6.1 initial inverse foliation density formula on $\{y = 0\}$**
(`supersonic.tex` lines 616–618, linking `\eqref{eikonal}` and `\eqref{def:mu}`): in the
supersonic regime $c > 0$, $|\Phi_1| < c$, $\Phi_1^2 + \Phi_2^2 > c^2$, on the flat boundary
$\{y = 0\}$ where $\partial_x u = -1$ and `eikonalResidual (acousticInvMetric c Φ₁ Φ₂) uy (-1) = 0`
with positive inverse foliation density $\mu > 0$ (selecting the outgoing branch; see
`initial_invFoliationDensity_eq_inv_sqrt_of_partialY_pos` for derivation from $\partial_y u > 0$
when $|\Phi_2| \ge c$),
$$\mu|_{\{y=0\}} = \frac{1}{\sqrt{(\underline{g}^{-1})^{00}}} \qquad\text{and}\qquad
\mu|_{\{y=0\}} = \frac{c^2 - \Phi_1^2}{c\sqrt{\Phi_1^2 + \Phi_2^2 - c^2}}.$$ -/
theorem initial_invFoliationDensity_eq_inv_sqrt {c Φ₁ Φ₂ uy : ℝ}
    (hc : 0 < c) (h1 : |Φ₁| < c) (hsup : c ^ 2 < Φ₁ ^ 2 + Φ₂ ^ 2)
    (hμ : 0 < invFoliationDensity (acousticInvMetric c Φ₁ Φ₂) uy (-1))
    (heik : eikonalResidual (acousticInvMetric c Φ₁ Φ₂) uy (-1) = 0) :
    invFoliationDensity (acousticInvMetric c Φ₁ Φ₂) uy (-1) =
        1 / Real.sqrt ((flatBoundaryMetric c Φ₁ Φ₂)⁻¹ 0 0) ∧
      invFoliationDensity (acousticInvMetric c Φ₁ Φ₂) uy (-1) =
        (c ^ 2 - Φ₁ ^ 2) / (c * Real.sqrt (Φ₁ ^ 2 + Φ₂ ^ 2 - c ^ 2)) := by
  have h1_pos : 0 < c ^ 2 - Φ₁ ^ 2 := by nlinarith [abs_lt.mp h1]
  have hsup_pos : 0 < Φ₁ ^ 2 + Φ₂ ^ 2 - c ^ 2 := sub_pos.mpr hsup
  obtain ⟨hsq1, hsq2⟩ :=
    initial_invFoliationDensity_sq_eq hc.ne' h1_pos.ne' hsup_pos.ne' heik
  have hginv : (flatBoundaryMetric c Φ₁ Φ₂)⁻¹ 0 0 =
      c ^ 2 * (Φ₁ ^ 2 + Φ₂ ^ 2 - c ^ 2) / (c ^ 2 - Φ₁ ^ 2) ^ 2 :=
    flatBoundaryInvMetric_zero_zero hc.ne' h1_pos.ne' hsup_pos.ne'
  have hginv_pos : 0 < (flatBoundaryMetric c Φ₁ Φ₂)⁻¹ 0 0 := by rw [hginv]; positivity
  have hrhs1_pos : 0 < 1 / Real.sqrt ((flatBoundaryMetric c Φ₁ Φ₂)⁻¹ 0 0) :=
    one_div_pos.mpr (Real.sqrt_pos.mpr hginv_pos)
  have hrhs2_pos : 0 < (c ^ 2 - Φ₁ ^ 2) / (c * Real.sqrt (Φ₁ ^ 2 + Φ₂ ^ 2 - c ^ 2)) :=
    div_pos h1_pos (mul_pos hc (Real.sqrt_pos.mpr hsup_pos))
  refine ⟨(sq_eq_sq₀ hμ.le hrhs1_pos.le).mp ?_, (sq_eq_sq₀ hμ.le hrhs2_pos.le).mp ?_⟩
  · rw [hsq1, div_pow, one_pow, Real.sq_sqrt hginv_pos.le]
  · rw [hsq2, div_pow, mul_pow, Real.sq_sqrt hsup_pos.le]

/-- **Section 6.1 initial inverse foliation density formula from $\partial_y u > 0$ when
$|\Phi_2| \ge c$**: in the supersonic-in-$x$ regime ($c > 0$, $|\Phi_1| < c$, $|\Phi_2| \ge c$,
$\Phi_1^2 + \Phi_2^2 > c^2$), the condition $\partial_y u > 0$ uniquely selects the outgoing
$\mu > 0$ eikonal root on $\{y = 0\}$ and yields both closed-form expressions for
$\mu|_{\{y=0\}}$. -/
theorem initial_invFoliationDensity_eq_inv_sqrt_of_partialY_pos {c Φ₁ Φ₂ uy : ℝ}
    (hc : 0 < c) (h1 : |Φ₁| < c) (h2 : c ≤ |Φ₂|) (hsup : c ^ 2 < Φ₁ ^ 2 + Φ₂ ^ 2)
    (huy : 0 < uy)
    (heik : eikonalResidual (acousticInvMetric c Φ₁ Φ₂) uy (-1) = 0) :
    invFoliationDensity (acousticInvMetric c Φ₁ Φ₂) uy (-1) =
        1 / Real.sqrt ((flatBoundaryMetric c Φ₁ Φ₂)⁻¹ 0 0) ∧
      invFoliationDensity (acousticInvMetric c Φ₁ Φ₂) uy (-1) =
        (c ^ 2 - Φ₁ ^ 2) / (c * Real.sqrt (Φ₁ ^ 2 + Φ₂ ^ 2 - c ^ 2)) := by
  have h1_pos : 0 < c ^ 2 - Φ₁ ^ 2 := by nlinarith [abs_lt.mp h1]
  have h2_nonneg : 0 ≤ Φ₂ ^ 2 - c ^ 2 := by nlinarith [le_abs'.mp h2, sq_abs Φ₂]
  have hden := eikonal_flatBoundary_den_sq h1_pos.ne' heik
  have hD_pos : 0 < uy + Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2) := by
    by_contra hle
    push Not at hle
    have ha_neg : Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2) < 0 := by linarith
    have hsq_lt : (uy + Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2)) ^ 2 <
        (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2)) ^ 2 := by
      nlinarith
    rw [hden] at hsq_lt
    have hdiff : 0 < (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2)) ^ 2 -
        c ^ 2 * (Φ₁ ^ 2 + Φ₂ ^ 2 - c ^ 2) / (c ^ 2 - Φ₁ ^ 2) ^ 2 := sub_pos.mpr hsq_lt
    have hid : (Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2)) ^ 2 -
        c ^ 2 * (Φ₁ ^ 2 + Φ₂ ^ 2 - c ^ 2) / (c ^ 2 - Φ₁ ^ 2) ^ 2 =
        -((Φ₂ ^ 2 - c ^ 2) * (c ^ 2 - Φ₁ ^ 2)) / (c ^ 2 - Φ₁ ^ 2) ^ 2 := by
      field_simp [h1_pos.ne']; ring
    rw [hid] at hdiff
    have hnonpos : -((Φ₂ ^ 2 - c ^ 2) * (c ^ 2 - Φ₁ ^ 2)) / (c ^ 2 - Φ₁ ^ 2) ^ 2 ≤ 0 := by
      have hnum : 0 ≤ (Φ₂ ^ 2 - c ^ 2) * (c ^ 2 - Φ₁ ^ 2) := mul_nonneg h2_nonneg h1_pos.le
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) (sq_nonneg _)
    linarith
  have hμ : 0 < invFoliationDensity (acousticInvMetric c Φ₁ Φ₂) uy (-1) := by
    rw [invFoliationDensity_flatBoundary_eq]
    exact one_div_pos.mpr hD_pos
  exact initial_invFoliationDensity_eq_inv_sqrt hc h1 hsup hμ heik

end NullFrameAndCoordinates

/-! ### 3. Null-Frame Wave Operator, Tensor Connection Coefficients, and Transport Equations -/

section NullFrameWaveAndTransport

/-- Covariant index lowering $V_\alpha = \sum_{\beta \in \{0,1\}} g_{\alpha\beta} V^\beta$. -/
def lowerIndex (g : Matrix (Fin 2) (Fin 2) ℝ) (V : Fin 2 → ℝ) (α : Fin 2) : ℝ :=
  ∑ β : Fin 2, g α β * V β

/-- Null-frame connection coefficient
$$\omega_1 = -\frac{1}{2} \sum_{\gamma,\alpha,\beta,\lambda}
H^\gamma_{\alpha\beta} L^\alpha L^\beta L_\gamma \check{X}^\lambda (X\Phi_\lambda)$$
(`\eqref{def:omega1}`, line 377). -/
def omega1 (g : Matrix (Fin 2) (Fin 2) ℝ) (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (L XCheck XΦ : Fin 2 → ℝ) : ℝ :=
  -(1 / 2) *
    ∑ γ : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, ∑ lam : Fin 2,
      H γ α β * L α * L β * lowerIndex g L γ * XCheck lam * XΦ lam

/-- Null-frame connection coefficient
$$\omega_2 = -\frac{1}{2} H^\gamma_{\alpha\beta} L^\alpha L^\beta L_\gamma
\check{X}^\lambda (L\Phi_\lambda) - \frac{1}{2} H^\gamma_{\alpha\beta} L^\alpha L^\beta
\check{X}_\gamma \check{X}^\lambda (L\Phi_\lambda)$$
(`\eqref{def:omega2}`, line 381). -/
def omega2 (g : Matrix (Fin 2) (Fin 2) ℝ) (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (L XCheck LΦ : Fin 2 → ℝ) : ℝ :=
  -(1 / 2) *
      (∑ γ : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, ∑ lam : Fin 2,
        H γ α β * L α * L β * lowerIndex g L γ * XCheck lam * LΦ lam) -
    (1 / 2) *
      (∑ γ : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, ∑ lam : Fin 2,
        H γ α β * L α * L β * lowerIndex g XCheck γ * XCheck lam * LΦ lam)

/-- Acoustic metric $g(\Phi)$ viewed as a function of $\Phi = (\Phi_1, \Phi_2) \in \mathbb{R}^2$
for a barotropic equation of state `eos : BernoulliEOS` (`\eqref{eq:Phi}`, lines 285–294). -/
def acousticMetricOfPhi (eos : BernoulliEOS) (Φ : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  acousticMetric (eos.soundSpeed (flowSpeed Φ.1 Φ.2)) Φ.1 Φ.2

/-- Metric derivative tensor $H^\lambda_{\alpha\beta}(\Phi) =
\partial_{\Phi_\lambda} g_{\alpha\beta}$ (line 335), with $\lambda = 0$ differentiating in $\Phi_1$
(`partialX`) and $\lambda = 1$ differentiating in $\Phi_2$ (`partialY`). -/
def acousticMetricDeriv (eos : BernoulliEOS) (Φ : ℝ × ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun lam α β ↦
    if lam = 0 then partialX (fun w ↦ acousticMetricOfPhi eos w α β) Φ
    else partialY (fun w ↦ acousticMetricOfPhi eos w α β) Φ

/-- Index-corrected Christodoulou–Speck connection coefficient
$$\omega_1^{\mathrm{true}} = \frac{1}{2} \sum_{\lambda,\alpha,\beta}
H^\lambda_{\alpha\beta} L^\alpha L^\beta (X\Phi_\lambda)$$
satisfying $L\mu = \omega_1^{\mathrm{true}} + \mu \omega_2^{\mathrm{true}}$
(repaired from `\eqref{def:omega1}`, line 377; see `README.md`). -/
def omega1True (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (L XΦ : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * ∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * L α * L β * XΦ lam

/-- Index-corrected Christodoulou–Speck connection coefficient
$$\omega_2^{\mathrm{true}} = -\frac{1}{2} \sum_{\lambda,\alpha,\beta}
H^\lambda_{\alpha\beta} L^\alpha L^\beta (L\Phi_\lambda) - \sum_{\lambda,\alpha,\beta}
H^\lambda_{\alpha\beta} \check{X}^\alpha L^\beta (L\Phi_\lambda)$$
satisfying $L\mu = \omega_1^{\mathrm{true}} + \mu \omega_2^{\mathrm{true}}$
(repaired from `\eqref{def:omega2}`, line 381; see `README.md`). -/
def omega2True (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (L XCheck LΦ : Fin 2 → ℝ) : ℝ :=
  -(1 / 2) * (∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * L α * L β * LΦ lam) -
    (∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * XCheck α * L β * LΦ lam)

/-- Right-hand side $\omega_1 + \mu \omega_2$ of the Riccati transport equation
$L \mu = \omega_1 + \mu \omega_2$ (`\eqref{eq:mu}`, line 403). -/
def riccatiMuRHS (μ ω₁ ω₂ : ℝ) : ℝ :=
  ω₁ + μ * ω₂

/-- Right-hand side of the transport equation for $L^1$ (`\eqref{eq:l1}`, line 407):
$$L L^1 = \frac{1}{2} \Bigl(\sum_{\lambda,\alpha,\beta}
H^\lambda_{\alpha\beta} L^\alpha L^\beta (L \Phi_\lambda)\Bigr)
\left(-L^1 - \frac{\Phi_1 \Phi_2}{c^2 - \Phi_1^2}\right).$$ -/
def transportL1RHS (c Φ₁ Φ₂ L1 : ℝ) (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (L LΦ : Fin 2 → ℝ) : ℝ :=
  (1 / 2) *
    (∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * L α * L β * LΦ lam) *
    (-L1 - Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2))

/-- Dynamical-coordinate metric matrix
$g_{\mathrm{dyn}}(\mu) = \begin{pmatrix} 0 & -\mu \\ -\mu & \mu^2 \end{pmatrix}$
in $(t, u)$ coordinates (pullback of `acousticMetric` via `dynamicalJacobian`). -/
def dynMetric (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 (-μ) (-μ) (μ ^ 2)

/-- Inverse dynamical-coordinate metric matrix
$g_{\mathrm{dyn}}^{-1}(\mu) = \begin{pmatrix} -1 & -1/\mu \\ -1/\mu & 0 \end{pmatrix}$
in $(t, u)$ coordinates when $\mu \ne 0$. -/
def dynInvMetric (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (-1) (-(1 / μ)) (-(1 / μ)) 0

/-- Dynamical-coordinate outgoing null derivative $L\psi = \partial_t\psi$ for a function
$\psi(t, u)$ on $\mathbb{R} \times \mathbb{R}$ (`p = (t, u)`, line 353). -/
def dynL (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX ψ p

/-- Dynamical-coordinate radial derivative $X\psi = \partial_u\psi$ for a function
$\psi(t, u)$ on $\mathbb{R} \times \mathbb{R}$ (`p = (t, u)`, line 353). -/
def dynX (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialY ψ p

/-- Dynamical-coordinate rescaled incoming null derivative
$\underline{\check{L}}\psi = \mu L\psi + 2 X\psi = \mu \partial_t\psi + 2 \partial_u\psi$
(using $X = \frac{1}{2}(\underline{\check{L}} - \mu L)$, lines 327, 361). -/
def dynLBarCheck (μ ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  μ p * dynL ψ p + 2 * dynX ψ p

/-- 1+1D Laplace–Beltrami wave operator $\Box_g\psi =
\frac{1}{\mu}\bigl[\partial_t(-\mu\partial_t\psi - \partial_u\psi) +
\partial_u(-\partial_t\psi)\bigr]$ in dynamical coordinates $(t, u)$ where
$g_{tt} = 0$, $g_{tu} = -\mu$, $g_{uu} = \mu^2$, $\sqrt{-\det g} = \mu$,
and $g^{tt} = -1$, $g^{tu} = -1/\mu$, $g^{uu} = 0$. -/
def dynWaveOp (μ ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / μ p) * (partialX (fun q ↦ μ q * partialX ψ q + partialY ψ q) p +
    partialY (partialX ψ) p)

/-- **Exact $C^2$ dynamical-coordinate commutator identity** (`\eqref{eq:Phi_null}`,
lines 384–396): for any $\mu$ differentiable at $p = (t, u)$ and any $C^2$ function $\psi$ at
$p$,
$$L(\underline{\check{L}}\psi)(p) = \underline{\check{L}}(L\psi)(p) + (L\mu)(p)\,(L\psi)(p).$$ -/
theorem dynL_dynLBarCheck_eq {μ ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hμ : DifferentiableAt ℝ μ p) (hψ : ContDiffAt ℝ 2 ψ p) :
    dynL (dynLBarCheck μ ψ) p = dynLBarCheck μ (dynL ψ) p + dynL μ p * dynL ψ p := by
  have hdμ : HasDerivAt (fun t ↦ μ (t, p.2)) (partialX μ p) p.1 :=
    hasDerivAt_partialX_of_differentiableAt hμ
  have hdL : HasDerivAt (fun t ↦ partialX ψ (t, p.2)) (partialXX ψ p) p.1 :=
    hasDerivAt_partialX_x hψ
  have hdX : HasDerivAt (fun t ↦ partialY ψ (t, p.2)) (partialXY ψ p) p.1 :=
    hasDerivAt_partialY_x hψ
  have hd_sum :
      HasDerivAt (fun t ↦ μ (t, p.2) * partialX ψ (t, p.2) + 2 * partialY ψ (t, p.2))
        ((partialX μ p * partialX ψ p + μ p * partialXX ψ p) + 2 * partialXY ψ p) p.1 :=
    (hdμ.mul hdL).add (hdX.const_mul 2)
  have hsymm : partialYX ψ p = partialXY ψ p := partialYX_eq_partialXY hψ
  change partialX (fun q ↦ μ q * partialX ψ q + 2 * partialY ψ q) p =
    μ p * partialXX ψ p + 2 * partialYX ψ p + partialX μ p * partialX ψ p
  rw [partialX_def, hd_sum.deriv, hsymm]
  ring

/-- **Exact 1+1D null-frame wave operator factorization** (`\eqref{eq:Phi_null}`, lines 385–386):
for any $\mu$ differentiable at $p = (t, u)$ with $\mu(p) \ne 0$ and any $C^2$ function $\psi$ at
$p$,
$$\mu(p)\,\Box_g\psi(p) = -L(\underline{\check{L}}\psi)(p) =
-\underline{\check{L}}(L\psi)(p) - (L\mu)(p)\,(L\psi)(p).$$ -/
theorem mu_mul_dynWaveOp_eq_neg_dynL_dynLBarCheck {μ ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hμne : μ p ≠ 0) (hμ : DifferentiableAt ℝ μ p) (hψ : ContDiffAt ℝ 2 ψ p) :
    μ p * dynWaveOp μ ψ p = -dynL (dynLBarCheck μ ψ) p ∧
      μ p * dynWaveOp μ ψ p = -(dynLBarCheck μ (dynL ψ) p + dynL μ p * dynL ψ p) := by
  have hdμ : HasDerivAt (fun t ↦ μ (t, p.2)) (partialX μ p) p.1 :=
    hasDerivAt_partialX_of_differentiableAt hμ
  have hdL : HasDerivAt (fun t ↦ partialX ψ (t, p.2)) (partialXX ψ p) p.1 :=
    hasDerivAt_partialX_x hψ
  have hdX : HasDerivAt (fun t ↦ partialY ψ (t, p.2)) (partialXY ψ p) p.1 :=
    hasDerivAt_partialY_x hψ
  have hd1 :
      HasDerivAt (fun t ↦ μ (t, p.2) * partialX ψ (t, p.2) + partialY ψ (t, p.2))
        ((partialX μ p * partialX ψ p + μ p * partialXX ψ p) + partialXY ψ p) p.1 :=
    (hdμ.mul hdL).add hdX
  have hsymm : partialYX ψ p = partialXY ψ p := partialYX_eq_partialXY hψ
  have hcomm := dynL_dynLBarCheck_eq hμ hψ
  have h_eq : μ p * dynWaveOp μ ψ p = -(dynLBarCheck μ (dynL ψ) p + dynL μ p * dynL ψ p) := by
    change μ p * (-(1 / μ p) *
        (partialX (fun q ↦ μ q * partialX ψ q + partialY ψ q) p + partialYX ψ p)) =
      -(μ p * partialXX ψ p + 2 * partialYX ψ p + partialX μ p * partialX ψ p)
    rw [partialX_def (fun q ↦ μ q * partialX ψ q + partialY ψ q), hd1.deriv, hsymm]
    field_simp [hμne]
    ring
  exact ⟨by rw [h_eq, hcomm], h_eq⟩

theorem acousticPrincipalOp_def (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    acousticPrincipalOp eos φ p =
      let c := eos.soundSpeed (potentialSpeed φ p)
      let gInv := acousticInvMetric c (partialY φ p) (partialX φ p)
      gInv 0 0 * partialYY φ p + (gInv 0 1 + gInv 1 0) * partialXY φ p +
        gInv 1 1 * partialXX φ p := rfl

theorem lorentzInner_def (g : Matrix (Fin 2) (Fin 2) ℝ) (V W : Fin 2 → ℝ) :
    lorentzInner g V W =
      g 0 0 * V 0 * W 0 + g 0 1 * V 0 * W 1 + g 1 0 * V 1 * W 0 + g 1 1 * V 1 * W 1 := rfl

theorem radialXRaw_def (gInv : Matrix (Fin 2) (Fin 2) ℝ) (L : Fin 2 → ℝ) :
    radialXRaw gInv L = fun i ↦ -L i - gInv 0 i := rfl

theorem nullLBar_def (L XRaw : Fin 2 → ℝ) :
    nullLBar L XRaw = L + (2 : ℝ) • XRaw := rfl

theorem dynamicalJacobian_def (L1 X1 : ℝ) :
    dynamicalJacobian L1 X1 = mat2 1 0 L1 X1 := rfl

theorem invDynamicalJacobian_def (L1 X1 : ℝ) :
    invDynamicalJacobian L1 X1 = mat2 1 0 (-L1 / X1) (1 / X1) := rfl

theorem lowerIndex_def (g : Matrix (Fin 2) (Fin 2) ℝ) (V : Fin 2 → ℝ) (α : Fin 2) :
    lowerIndex g V α = ∑ β : Fin 2, g α β * V β := rfl

theorem omega1_def (g : Matrix (Fin 2) (Fin 2) ℝ) (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (L XCheck XΦ : Fin 2 → ℝ) :
    omega1 g H L XCheck XΦ =
      -(1 / 2) *
        ∑ γ : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, ∑ lam : Fin 2,
          H γ α β * L α * L β * lowerIndex g L γ * XCheck lam * XΦ lam := rfl

theorem omega2_def (g : Matrix (Fin 2) (Fin 2) ℝ) (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (L XCheck LΦ : Fin 2 → ℝ) :
    omega2 g H L XCheck LΦ =
      -(1 / 2) *
          (∑ γ : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, ∑ lam : Fin 2,
            H γ α β * L α * L β * lowerIndex g L γ * XCheck lam * LΦ lam) -
        (1 / 2) *
          (∑ γ : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, ∑ lam : Fin 2,
            H γ α β * L α * L β * lowerIndex g XCheck γ * XCheck lam * LΦ lam) := rfl

theorem acousticMetricOfPhi_def (eos : BernoulliEOS) (Φ : ℝ × ℝ) :
    acousticMetricOfPhi eos Φ =
      acousticMetric (eos.soundSpeed (flowSpeed Φ.1 Φ.2)) Φ.1 Φ.2 := rfl

theorem acousticMetricDeriv_def (eos : BernoulliEOS) (Φ : ℝ × ℝ) :
    acousticMetricDeriv eos Φ =
      fun lam α β ↦
        if lam = 0 then partialX (fun w ↦ acousticMetricOfPhi eos w α β) Φ
        else partialY (fun w ↦ acousticMetricOfPhi eos w α β) Φ := rfl

theorem omega1True_def (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (L XΦ : Fin 2 → ℝ) :
    omega1True H L XΦ =
      (1 / 2) * ∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * L α * L β * XΦ lam := rfl

theorem omega2True_def (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (L XCheck LΦ : Fin 2 → ℝ) :
    omega2True H L XCheck LΦ =
      -(1 / 2) * (∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * L α * L β * LΦ lam) -
        (∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * XCheck α * L β * LΦ lam) := rfl

theorem riccatiMuRHS_def (μ ω₁ ω₂ : ℝ) :
    riccatiMuRHS μ ω₁ ω₂ = ω₁ + μ * ω₂ := rfl

theorem transportL1RHS_def (c Φ₁ Φ₂ L1 : ℝ) (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (L LΦ : Fin 2 → ℝ) :
    transportL1RHS c Φ₁ Φ₂ L1 H L LΦ =
      (1 / 2) *
        (∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * L α * L β * LΦ lam) *
        (-L1 - Φ₁ * Φ₂ / (c ^ 2 - Φ₁ ^ 2)) := rfl

theorem dynMetric_def (μ : ℝ) :
    dynMetric μ = mat2 0 (-μ) (-μ) (μ ^ 2) := rfl

theorem dynInvMetric_def (μ : ℝ) :
    dynInvMetric μ = mat2 (-1) (-(1 / μ)) (-(1 / μ)) 0 := rfl

theorem dynL_def (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dynL ψ p = partialX ψ p := rfl

theorem dynX_def (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dynX ψ p = partialY ψ p := rfl

theorem dynLBarCheck_def (μ ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dynLBarCheck μ ψ p = μ p * dynL ψ p + 2 * dynX ψ p := rfl

theorem dynWaveOp_def (μ ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dynWaveOp μ ψ p =
      -(1 / μ p) * (partialX (fun q ↦ μ q * partialX ψ q + partialY ψ q) p +
        partialY (partialX ψ) p) := rfl

end NullFrameWaveAndTransport

end Papers.arxiv_2312_17408
