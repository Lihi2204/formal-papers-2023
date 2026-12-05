module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil M. Marques, Sílvio Gama, Fernando L.
   Pereira, "Analytic characterization of stability islands on two point vortex systems",
   arXiv:2307.13478 (v1), https://arxiv.org/abs/2307.13478. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2307_13478.NonzeroCirculation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Linear Stability in the Nonzero Total Circulation Regime (`arXiv:2307.13478`, Section 2.2)

This module formalizes the rescaled 2D vector field $F(x, y)$, Jacobian matrix $DF(x, y)$,
Fréchet differentiability, collinear stability theorem (**Theorem 2.1**), and
complete stagnation-point stability classification (**Table `tb:stag points`**) in the
co-rotating frame for two point vortices with nonzero total circulation $\Gamma_1 + \Gamma_2 \neq 0$
from Section 2.2 of Gil M. Marques, Sílvio Gama, and Fernando L. Pereira, *"Analytic
characterization of stability islands on two point vortex systems"*, `arXiv:2307.13478v1`, under
standard Lean axioms.

## Main declarations

* `nonzeroSumField` (`nonzeroSumField_def`), `nonzeroSumJacobian` (`nonzeroSumJacobian_def`),
  `nonzeroSumFDeriv` (`nonzeroSumFDeriv_def`), and `hasFDerivAt_nonzeroSumField`: Rescaled 2D
  vector field $F(x, y)$ in the co-rotating frame and its Jacobian matrix $DF(x, y)$.
* `nonzeroSumJacobian_trace`, `nonzeroSumField_offAxis_pos`, `nonzeroSumField_offAxis_neg`,
  `nonzeroSumJacobian_offAxis_pos`, `nonzeroSumJacobian_offAxis_neg`, and
  `nonzeroSumJacobian_offAxis_det`: Divergence-free property $\mathrm{tr}\,DF(x, y) = 0$ and
  equilibria / Jacobian determinant $\det DF(p_{3,4}) = 3\gamma(1 - \gamma)$ at the off-axis
  equilateral stagnation points $p_{3,4}$.
* `nonzeroSumPhi` (`nonzeroSumPhi_def`), `nonzeroSumJacobian_collinear`,
  `nonzeroSumJacobian_collinear_det`, `one_add_nonzeroSumPhi_eq`, and
  `one_sub_nonzeroSumPhi_eq`: Auxiliary collinear quantity $\varphi(\gamma, x)$ and identities
  for $1 \pm \varphi$ along the real axis.
* `nonzeroSum_collinear_stability_sign` (**Theorem 2.1**): Sign of
  $(1 + \varphi)(1 - \varphi) = \det DF(\widetilde{x}, 0)$ at the collinear stagnation points
  $x_k$ ($\gamma \in (0, 1)$) and $\overline{x}_0$ ($\gamma \in \mathbb{R} \setminus [0, 1]$).
* `nonzeroSumField_eq_zero_iff` and `nonzeroSum_stagnation_table` (Table `tb:stag points`):
  Equivalence with the complex stagnation equation away from the vortices and full classification
  (count, coordinates, trace, and determinant sign) of all stagnation points across both regimes.

## Source correspondence

* `RSPA_Author_tex.tex`, Section 2.2 (`\label{eq:plus_varphi}`, Theorem 2.1 `\label{T0.1}`, and
  Table `tb:stag points`).

## Formalization Notes

* In `RSPA_Author_tex.tex:440`, the $(2, 2)$ entry of the Jacobian $DF(x, y)$ is printed with
  $\ell_+^2$ in the denominator of the second term instead of $\ell_-^2$.
-/

@[expose] public section

namespace Papers.arxiv_2307_13478

open Real

/-! ### 5. Rescaled 2D vector field, Jacobian $DF(x, y)$, Theorem 2.1, and Table `tb:stag points` -/

/-- Rescaled 2D autonomous vector field $F(x, y) = (\dot{x}, \dot{y})$ in the co-rotating frame:
$$\dot{x} = -\frac{\gamma y}{(x - (1 - \gamma))^2 + y^2}
  - \frac{(1 - \gamma) y}{(x + \gamma)^2 + y^2} + y,$$
$$\dot{y} = \frac{(x - (1 - \gamma))\gamma}{(x - (1 - \gamma))^2 + y^2} +
  \frac{(1 - \gamma)(x + \gamma)}{(x + \gamma)^2 + y^2} - x$$
(Section 2.2). -/
noncomputable def nonzeroSumField (γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-γ * p.2 / ((p.1 - (1 - γ)) ^ 2 + p.2 ^ 2) -
      (1 - γ) * p.2 / ((p.1 + γ) ^ 2 + p.2 ^ 2) + p.2,
    (p.1 - (1 - γ)) * γ / ((p.1 - (1 - γ)) ^ 2 + p.2 ^ 2) +
      (1 - γ) * (p.1 + γ) / ((p.1 + γ) ^ 2 + p.2 ^ 2) - p.1)

lemma nonzeroSumField_def (γ : ℝ) (p : ℝ × ℝ) :
    nonzeroSumField γ p =
      (-γ * p.2 / ((p.1 - (1 - γ)) ^ 2 + p.2 ^ 2) -
          (1 - γ) * p.2 / ((p.1 + γ) ^ 2 + p.2 ^ 2) + p.2,
        (p.1 - (1 - γ)) * γ / ((p.1 - (1 - γ)) ^ 2 + p.2 ^ 2) +
          (1 - γ) * (p.1 + γ) / ((p.1 + γ) ^ 2 + p.2 ^ 2) - p.1) :=
  rfl

/-- Jacobian matrix $DF(x, y)$ of `nonzeroSumField γ` with $\ell_+ = (x + \gamma)^2 + y^2$ and
$\ell_- = (x - (1 - \gamma))^2 + y^2$ (Section 2.2). -/
noncomputable def nonzeroSumJacobian (γ x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let lp := (x + γ) ^ 2 + y ^ 2
  let lm := (x - (1 - γ)) ^ 2 + y ^ 2
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 2 * (1 - γ) * (x + γ) * y / lp ^ 2 + 2 * γ * (x - (1 - γ)) * y / lm ^ 2
    | 0, 1 => -(1 - γ) / lp - γ / lm + 2 * (1 - γ) * y ^ 2 / lp ^ 2 + 2 * γ * y ^ 2 / lm ^ 2 + 1
    | 1, 0 => (1 - γ) / lp + γ / lm - 2 * (1 - γ) * (x + γ) ^ 2 / lp ^ 2 -
        2 * γ * (x - (1 - γ)) ^ 2 / lm ^ 2 - 1
    | 1, 1 => -(2 * (1 - γ) * (x + γ) * y / lp ^ 2) - 2 * γ * (x - (1 - γ)) * y / lm ^ 2

lemma nonzeroSumJacobian_def (γ x y : ℝ) :
    nonzeroSumJacobian γ x y =
      let lp := (x + γ) ^ 2 + y ^ 2
      let lm := (x - (1 - γ)) ^ 2 + y ^ 2
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 2 * (1 - γ) * (x + γ) * y / lp ^ 2 + 2 * γ * (x - (1 - γ)) * y / lm ^ 2
        | 0, 1 => -(1 - γ) / lp - γ / lm + 2 * (1 - γ) * y ^ 2 / lp ^ 2 + 2 * γ * y ^ 2 / lm ^ 2 + 1
        | 1, 0 => (1 - γ) / lp + γ / lm - 2 * (1 - γ) * (x + γ) ^ 2 / lp ^ 2 -
            2 * γ * (x - (1 - γ)) ^ 2 / lm ^ 2 - 1
        | 1, 1 => -(2 * (1 - γ) * (x + γ) * y / lp ^ 2) - 2 * γ * (x - (1 - γ)) * y / lm ^ 2 :=
  rfl

private lemma nonzeroSumJacobian_apply (γ x y : ℝ) (i j : Fin 2) :
    nonzeroSumJacobian γ x y i j =
      (match i, j with
      | 0, 0 => 2 * (1 - γ) * (x + γ) * y / ((x + γ) ^ 2 + y ^ 2) ^ 2 +
          2 * γ * (x - (1 - γ)) * y / ((x - (1 - γ)) ^ 2 + y ^ 2) ^ 2
      | 0, 1 => -(1 - γ) / ((x + γ) ^ 2 + y ^ 2) - γ / ((x - (1 - γ)) ^ 2 + y ^ 2) +
          2 * (1 - γ) * y ^ 2 / ((x + γ) ^ 2 + y ^ 2) ^ 2 +
          2 * γ * y ^ 2 / ((x - (1 - γ)) ^ 2 + y ^ 2) ^ 2 + 1
      | 1, 0 => (1 - γ) / ((x + γ) ^ 2 + y ^ 2) + γ / ((x - (1 - γ)) ^ 2 + y ^ 2) -
          2 * (1 - γ) * (x + γ) ^ 2 / ((x + γ) ^ 2 + y ^ 2) ^ 2 -
          2 * γ * (x - (1 - γ)) ^ 2 / ((x - (1 - γ)) ^ 2 + y ^ 2) ^ 2 - 1
      | 1, 1 => -(2 * (1 - γ) * (x + γ) * y / ((x + γ) ^ 2 + y ^ 2) ^ 2) -
          2 * γ * (x - (1 - γ)) * y / ((x - (1 - γ)) ^ 2 + y ^ 2) ^ 2) :=
  rfl

/-- Fréchet derivative continuous linear map of `nonzeroSumField γ` on
$\mathbb{R} \times \mathbb{R}$ corresponding to `nonzeroSumJacobian γ x y`. -/
noncomputable def nonzeroSumFDeriv (γ x y : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  let J := nonzeroSumJacobian γ x y
  (J 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + J 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (J 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + J 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma nonzeroSumFDeriv_def (γ x y : ℝ) :
    nonzeroSumFDeriv γ x y =
      let J := nonzeroSumJacobian γ x y
      (J 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + J 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (J 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + J 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
  rfl

lemma nonzeroSumFDeriv_apply (γ x y dx dy : ℝ) :
    nonzeroSumFDeriv γ x y (dx, dy) =
      (nonzeroSumJacobian γ x y 0 0 * dx + nonzeroSumJacobian γ x y 0 1 * dy,
       nonzeroSumJacobian γ x y 1 0 * dx + nonzeroSumJacobian γ x y 1 1 * dy) := by
  simp [nonzeroSumFDeriv_def]

/-- Fréchet derivative of `nonzeroSumField γ` at any non-vortex point
$(x, y) \notin \{(-\gamma, 0), (1 - \gamma, 0)\}$. -/
theorem hasFDerivAt_nonzeroSumField (γ : ℝ) {x y : ℝ}
    (hp : (x + γ) ^ 2 + y ^ 2 ≠ 0) (hm : (x - (1 - γ)) ^ 2 + y ^ 2 ≠ 0) :
    HasFDerivAt (nonzeroSumField γ) (nonzeroSumFDeriv γ x y) (x, y) := by
  have hpx : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hpy : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hy2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2)
      ((2 * y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    convert hpy.fun_mul hpy using 1
    · ext p; ring
    · refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_; simp; ring
  have hlp : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1 + γ) ^ 2 + p.2 ^ 2)
      ((2 * (x + γ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (2 * y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    have hx1 := hpx.add_const γ
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1 + γ) ^ 2)
        ((2 * (x + γ)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) := by
      convert hx1.fun_mul hx1 using 1
      · ext p; ring
      · refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_; simp; ring
    exact h2.add hy2
  have hlm : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1 - (1 - γ)) ^ 2 + p.2 ^ 2)
      ((2 * (x - (1 - γ))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (2 * y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    have hx1 := hpx.sub_const (1 - γ)
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1 - (1 - γ)) ^ 2)
        ((2 * (x - (1 - γ))) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) := by
      convert hx1.fun_mul hx1 using 1
      · ext p; ring
      · refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_; simp; ring
    exact h2.add hy2
  have hinv_p := (hasDerivAt_inv hp).comp_hasFDerivAt (x, y) hlp
  have hinv_m := (hasDerivAt_inv hm).comp_hasFDerivAt (x, y) hlm
  have hlp_inv : ((x + γ) ^ 2 + y ^ 2)⁻¹ =
      ((x + γ) ^ 2 + y ^ 2) * (((x + γ) ^ 2 + y ^ 2) ^ 2)⁻¹ := by
    field_simp [hp]
  have hlm_inv : ((x - (1 - γ)) ^ 2 + y ^ 2)⁻¹ =
      ((x - (1 - γ)) ^ 2 + y ^ 2) * (((x - (1 - γ)) ^ 2 + y ^ 2) ^ 2)⁻¹ := by
    field_simp [hm]
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ (nonzeroSumField γ p).1)
      ((nonzeroSumJacobian γ x y 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (nonzeroSumJacobian γ x y 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    have hterm1 := (hpy.const_mul (-γ)).fun_mul hinv_m
    have hterm2 := (hpy.const_mul (1 - γ)).fun_mul hinv_p
    convert (hterm1.sub hterm2).add hpy using 1
    · ext p
      rw [nonzeroSumField_def]
      simp [div_eq_mul_inv]
    · refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_
      simp only [nonzeroSumJacobian_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
        div_eq_mul_inv, hlp_inv, hlm_inv]
      ring
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ (nonzeroSumField γ p).2)
      ((nonzeroSumJacobian γ x y 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (nonzeroSumJacobian γ x y 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    have hterm1 := ((hpx.sub_const (1 - γ)).const_mul γ).fun_mul hinv_m
    have hterm2 := ((hpx.add_const γ).const_mul (1 - γ)).fun_mul hinv_p
    convert (hterm1.add hterm2).sub hpx using 1
    · ext p
      rw [nonzeroSumField_def]
      simp only [Pi.add_apply, Pi.sub_apply, div_eq_mul_inv, Function.comp_apply]
      ring
    · refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_
      simp only [nonzeroSumJacobian_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
        div_eq_mul_inv, hlp_inv, hlm_inv]
      ring
  exact hfst.prodMk hsnd

/-- The vector field `nonzeroSumField γ` is divergence-free: $\mathrm{tr}\,DF(x, y) = 0$. -/
theorem nonzeroSumJacobian_trace (γ x y : ℝ) :
    Matrix.trace (nonzeroSumJacobian γ x y) = 0 := by
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
    nonzeroSumJacobian_apply, nonzeroSumJacobian_apply]
  ring

/-- The off-axis points $p_3$ and $p_4$ are equilibria of `nonzeroSumField γ`. -/
theorem nonzeroSumField_offAxis_pos (γ : ℝ) :
    nonzeroSumField γ (nonzeroSumOffAxisStagnation_pos γ) = (0, 0) := by
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [nonzeroSumOffAxisStagnation_pos_def, nonzeroSumField_def]
  have hlp : ((1 - 2 * γ) / 2 + γ) ^ 2 + (√3 / 2) ^ 2 = 1 := by
    calc
      ((1 - 2 * γ) / 2 + γ) ^ 2 + (√3 / 2) ^ 2 = 1 / 4 + (√3) ^ 2 / 4 := by ring
      _ = 1 := by rw [hsq3]; norm_num
  have hlm : ((1 - 2 * γ) / 2 - (1 - γ)) ^ 2 + (√3 / 2) ^ 2 = 1 := by
    calc
      ((1 - 2 * γ) / 2 - (1 - γ)) ^ 2 + (√3 / 2) ^ 2 = 1 / 4 + (√3) ^ 2 / 4 := by ring
      _ = 1 := by rw [hsq3]; norm_num
  rw [hlp, hlm]
  ext
  · simp; ring
  · simp; ring

theorem nonzeroSumField_offAxis_neg (γ : ℝ) :
    nonzeroSumField γ (nonzeroSumOffAxisStagnation_neg γ) = (0, 0) := by
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [nonzeroSumOffAxisStagnation_neg_def, nonzeroSumField_def]
  have hlp : ((1 - 2 * γ) / 2 + γ) ^ 2 + (-(√3 / 2)) ^ 2 = 1 := by
    calc
      ((1 - 2 * γ) / 2 + γ) ^ 2 + (-(√3 / 2)) ^ 2 = 1 / 4 + (√3) ^ 2 / 4 := by ring
      _ = 1 := by rw [hsq3]; norm_num
  have hlm : ((1 - 2 * γ) / 2 - (1 - γ)) ^ 2 + (-(√3 / 2)) ^ 2 = 1 := by
    calc
      ((1 - 2 * γ) / 2 - (1 - γ)) ^ 2 + (-(√3 / 2)) ^ 2 = 1 / 4 + (√3) ^ 2 / 4 := by ring
      _ = 1 := by rw [hsq3]; norm_num
  rw [hlp, hlm]
  ext
  · simp; ring
  · simp; ring

/-- Jacobian matrix $DF\left(\frac{1 - 2\gamma}{2}, \frac{\sqrt{3}}{2}\right)$ at $p_3$
(Section 2.2). -/
theorem nonzeroSumJacobian_offAxis_pos (γ : ℝ) :
    nonzeroSumJacobian γ ((1 - 2 * γ) / 2) (√3 / 2) =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (√3 / 2) * (1 - 2 * γ)
        | 0, 1 => 3 / 2
        | 1, 0 => -(1 / 2)
        | 1, 1 => -((√3 / 2) * (1 - 2 * γ)) := by
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlp : ((1 - 2 * γ) / 2 + γ) ^ 2 + (√3 / 2) ^ 2 = 1 := by
    calc
      ((1 - 2 * γ) / 2 + γ) ^ 2 + (√3 / 2) ^ 2 = 1 / 4 + (√3) ^ 2 / 4 := by ring
      _ = 1 := by rw [hsq3]; norm_num
  have hlm : ((1 - 2 * γ) / 2 - (1 - γ)) ^ 2 + (√3 / 2) ^ 2 = 1 := by
    calc
      ((1 - 2 * γ) / 2 - (1 - γ)) ^ 2 + (√3 / 2) ^ 2 = 1 / 4 + (√3) ^ 2 / 4 := by ring
      _ = 1 := by rw [hsq3]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [nonzeroSumJacobian_apply]
  · change _ = (√3 / 2) * (1 - 2 * γ); rw [hlp, hlm]; ring_nf
  · change _ = (3 / 2 : ℝ); rw [hlp, hlm]; ring_nf; simp only [hsq3]; ring
  · change _ = -(1 / 2 : ℝ); rw [hlp, hlm]; ring
  · change _ = -((√3 / 2) * (1 - 2 * γ)); rw [hlp, hlm]; ring_nf

/-- Jacobian matrix $DF\left(\frac{1 - 2\gamma}{2}, -\frac{\sqrt{3}}{2}\right)$ at $p_4$
(Section 2.2). -/
theorem nonzeroSumJacobian_offAxis_neg (γ : ℝ) :
    nonzeroSumJacobian γ ((1 - 2 * γ) / 2) (-(√3 / 2)) =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => -((√3 / 2) * (1 - 2 * γ))
        | 0, 1 => 3 / 2
        | 1, 0 => -(1 / 2)
        | 1, 1 => (√3 / 2) * (1 - 2 * γ) := by
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlp : ((1 - 2 * γ) / 2 + γ) ^ 2 + (-(√3 / 2)) ^ 2 = 1 := by
    calc
      ((1 - 2 * γ) / 2 + γ) ^ 2 + (-(√3 / 2)) ^ 2 = 1 / 4 + (√3) ^ 2 / 4 := by ring
      _ = 1 := by rw [hsq3]; norm_num
  have hlm : ((1 - 2 * γ) / 2 - (1 - γ)) ^ 2 + (-(√3 / 2)) ^ 2 = 1 := by
    calc
      ((1 - 2 * γ) / 2 - (1 - γ)) ^ 2 + (-(√3 / 2)) ^ 2 = 1 / 4 + (√3) ^ 2 / 4 := by ring
      _ = 1 := by rw [hsq3]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [nonzeroSumJacobian_apply]
  · change _ = -((√3 / 2) * (1 - 2 * γ)); rw [hlp, hlm]; ring_nf
  · change _ = (3 / 2 : ℝ); rw [hlp, hlm]; ring_nf; simp only [hsq3]; ring
  · change _ = -(1 / 2 : ℝ); rw [hlp, hlm]; ring
  · change _ = (√3 / 2) * (1 - 2 * γ); rw [hlp, hlm]; ring_nf

/-- Determinant $\det DF(p_{3,4}) = 3\gamma(1 - \gamma)$ at both off-axis stagnation points
(positive on $\gamma \in (0, 1)$ for centers, negative on $\gamma \in \mathbb{R} \setminus [0, 1]$
for saddles). -/
theorem nonzeroSumJacobian_offAxis_det (γ : ℝ) :
    Matrix.det (nonzeroSumJacobian γ ((1 - 2 * γ) / 2) (√3 / 2)) = 3 * γ * (1 - γ) ∧
      Matrix.det (nonzeroSumJacobian γ ((1 - 2 * γ) / 2) (-(√3 / 2))) = 3 * γ * (1 - γ) := by
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [nonzeroSumJacobian_offAxis_pos, nonzeroSumJacobian_offAxis_neg]
  constructor <;>
    · rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply]
      calc
        _ = -(3 / 4) * ((√3) ^ 2 / 3) * (1 - 2 * γ) ^ 2 + 3 / 4 := by ring
        _ = 3 * γ * (1 - γ) := by rw [hsq3]; ring

/-- Auxiliary collinear parameter
$$\varphi(\gamma, x) = \frac{1 - \gamma}{(x + \gamma)^2} + \frac{\gamma}{(x - (1 - \gamma))^2}$$
(Section 2.2). -/
noncomputable def nonzeroSumPhi (γ x : ℝ) : ℝ :=
  (1 - γ) / (x + γ) ^ 2 + γ / (x - (1 - γ)) ^ 2

lemma nonzeroSumPhi_def (γ x : ℝ) :
    nonzeroSumPhi γ x = (1 - γ) / (x + γ) ^ 2 + γ / (x - (1 - γ)) ^ 2 :=
  rfl

/-- Jacobian matrix $DF(\widetilde{x}, 0) = \begin{pmatrix} 0 & 1 - \varphi \\
-1 - \varphi & 0 \end{pmatrix}$ along the real axis (Section 2.2). -/
theorem nonzeroSumJacobian_collinear (γ x : ℝ) :
    nonzeroSumJacobian γ x 0 =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 1 - nonzeroSumPhi γ x
        | 1, 0 => -1 - nonzeroSumPhi γ x
        | 1, 1 => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [nonzeroSumJacobian_apply]
  · change _ = (0 : ℝ); ring
  · change _ = 1 - nonzeroSumPhi γ x
    simp only [nonzeroSumPhi_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    ring
  · change _ = -1 - nonzeroSumPhi γ x
    simp only [nonzeroSumPhi_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    by_cases hp : x + γ = 0 <;> by_cases hm : x - (1 - γ) = 0
    · simp [hp, hm]
    · simp only [hp, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_div, sub_zero]
      field_simp [hm]
      ring
    · simp only [hm, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_div, sub_zero]
      field_simp [hp]
      ring
    · have hp2 : ((x + γ) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hp)
      have hm2 : ((x - (1 - γ)) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hm)
      field_simp [pow_ne_zero 2 hp, pow_ne_zero 2 hm, hp2, hm2]
      ring
  · change _ = (0 : ℝ); ring

theorem nonzeroSumJacobian_collinear_det (γ x : ℝ) :
    Matrix.det (nonzeroSumJacobian γ x 0) =
      (1 + nonzeroSumPhi γ x) * (1 - nonzeroSumPhi γ x) := by
  rw [nonzeroSumJacobian_collinear, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  ring

/-- Algebraic identity `\label{eq:plus_varphi}` for $1 + \varphi$ (Section 2.2). -/
theorem one_add_nonzeroSumPhi_eq {γ x : ℝ} (hp : x + γ ≠ 0) (hm : x - (1 - γ) ≠ 0) :
    1 + nonzeroSumPhi γ x =
      1 + 1 / (x + γ) ^ 2 +
        ((2 * (x + γ) - 1) * γ) / ((x - (1 - γ)) ^ 2 * (x + γ) ^ 2) := by
  rw [nonzeroSumPhi_def]
  field_simp [hp, hm]
  ring

/-- Algebraic identity for $1 - \varphi$ at a collinear stagnation point
(`nonzeroSumCubic γ x = 0`, Section 2.2). -/
theorem one_sub_nonzeroSumPhi_eq {γ x : ℝ} (hp : x + γ ≠ 0) (hm : x - (1 - γ) ≠ 0)
    (hcub : nonzeroSumCubic γ x = 0) :
    1 - nonzeroSumPhi γ x = (γ / (x - (1 - γ)) ^ 2) * (x + γ - 2) := by
  rw [nonzeroSumCubic_def] at hcub
  rw [nonzeroSumPhi_def]
  field_simp [hp, hm]
  linear_combination (x + γ - 1) * hcub

private lemma two_mul_sqrt_radicand_bounds {γ : ℝ} :
    (5 - γ) ^ 2 - (2 * √(γ ^ 2 - γ + 4)) ^ 2 = 3 * (1 - γ) * (3 + γ) := by
  have ha : 0 ≤ γ ^ 2 - γ + 4 := by nlinarith [sq_nonneg (γ - 1 / 2)]
  have hRsq : (√(γ ^ 2 - γ + 4)) ^ 2 = γ ^ 2 - γ + 4 := Real.sq_sqrt ha
  calc
    (5 - γ) ^ 2 - (2 * √(γ ^ 2 - γ + 4)) ^ 2
      = (5 - γ) ^ 2 - 4 * (√(γ ^ 2 - γ + 4)) ^ 2 := by ring
    _ = (5 - γ) ^ 2 - 4 * (γ ^ 2 - γ + 4) := by rw [hRsq]
    _ = 3 * (1 - γ) * (3 + γ) := by ring

/-- **Theorem 2.1** (`\label{T0.1}`, Section 2.2): The determinant factor
$(1 + \varphi)(1 - \varphi) = \det DF(\widetilde{x}, 0)$ is strictly negative at each of the
three collinear stagnation points $x_k$ ($k = 0, 1, 2$) when $\gamma \in (0, 1)$, and strictly
positive at the unique collinear stagnation point $\overline{x}_0$ when
$\gamma \in \mathbb{R} \setminus [0, 1]$. -/
theorem nonzeroSum_collinear_stability_sign :
    (∀ {γ : ℝ}, γ ∈ Set.Ioo 0 1 → ∀ k : Fin 3,
      (1 + nonzeroSumPhi γ (nonzeroSumTrigRoot γ k)) *
        (1 - nonzeroSumPhi γ (nonzeroSumTrigRoot γ k)) < 0) ∧
    (∀ {γ : ℝ}, γ ∉ Set.Icc 0 1 →
      0 < (1 + nonzeroSumPhi γ (nonzeroSumHypRoot γ)) *
        (1 - nonzeroSumPhi γ (nonzeroSumHypRoot γ))) := by
  refine ⟨?_, ?_⟩
  · intro γ hγ k
    rcases hγ with ⟨hγ0, hγ1⟩
    set x := nonzeroSumTrigRoot γ k
    have hcub : nonzeroSumCubic γ x = 0 := nonzeroSumTrigRoot_isRoot ⟨hγ0, hγ1⟩ k
    have hp : x + γ ≠ 0 := by
      intro h
      have hx : x = -γ := by linarith
      rw [hx, nonzeroSumCubic_neg] at hcub
      linarith
    have hm : x - (1 - γ) ≠ 0 := by
      intro h
      have hx : x = 1 - γ := by linarith
      rw [hx, nonzeroSumCubic_one_sub] at hcub
      linarith
    have hplus : 0 < 1 + nonzeroSumPhi γ x := by
      rw [nonzeroSumPhi_def]
      have h1 : 0 < (1 - γ) / (x + γ) ^ 2 := div_pos (by linarith) (sq_pos_of_ne_zero hp)
      have h2 : 0 < γ / (x - (1 - γ)) ^ 2 := div_pos hγ0 (sq_pos_of_ne_zero hm)
      linarith
    have ha : 0 < γ ^ 2 - γ + 4 := by nlinarith [sq_nonneg (γ - 1 / 2)]
    have hR : 0 < √(γ ^ 2 - γ + 4) := Real.sqrt_pos.mpr ha
    have hx_le : x ≤ -(2 * γ - 1) / 3 + (2 / 3) * √(γ ^ 2 - γ + 4) := by
      dsimp [x]
      rw [nonzeroSumTrigRoot_def]
      have hcos :
          Real.cos ((1 / 3) * Real.arccos
            (((2 * γ - 1) * (γ ^ 2 - γ + 16)) / (2 * (γ ^ 2 - γ + 4) ^ (3 / 2 : ℝ))) -
            (2 * (k : ℝ) * Real.pi) / 3) ≤ 1 :=
        Real.cos_le_one _
      nlinarith
    have hrad_lt : 2 * √(γ ^ 2 - γ + 4) < 5 - γ := by
      have hid := two_mul_sqrt_radicand_bounds (γ := γ)
      have hpos : 0 < 3 * (1 - γ) * (3 + γ) := by nlinarith
      nlinarith [hR]
    have hfac_neg : x + γ - 2 < 0 := by linarith
    have hminus : 1 - nonzeroSumPhi γ x < 0 := by
      rw [one_sub_nonzeroSumPhi_eq hp hm hcub]
      exact mul_neg_of_pos_of_neg (div_pos hγ0 (sq_pos_of_ne_zero hm)) hfac_neg
    exact mul_neg_of_pos_of_neg hplus hminus
  · intro γ hγ
    set x := nonzeroSumHypRoot γ
    have hcub : nonzeroSumCubic γ x = 0 := nonzeroSumHypRoot_isRoot hγ
    have hp : x + γ ≠ 0 := by
      intro h
      have hx : x = -γ := by linarith
      rw [hx, nonzeroSumCubic_neg] at hcub
      apply hγ
      exact ⟨by linarith, by linarith⟩
    have hm : x - (1 - γ) ≠ 0 := by
      intro h
      have hx : x = 1 - γ := by linarith
      rw [hx, nonzeroSumCubic_one_sub] at hcub
      apply hγ
      exact ⟨by linarith, by linarith⟩
    have ha : 0 < γ ^ 2 - γ + 4 := by nlinarith [sq_nonneg (γ - 1 / 2)]
    have hR : 0 < √(γ ^ 2 - γ + 4) := Real.sqrt_pos.mpr ha
    set s : ℝ := if 0 < γ then 1 else -1
    set B := s * (((2 * γ - 1) * (γ ^ 2 - γ + 16)) / (2 * (γ ^ 2 - γ + 4) ^ (3 / 2 : ℝ)))
    set u := (1 / 3) * Real.arcosh B
    have hcosh_ge : 1 ≤ Real.cosh u := Real.one_le_cosh u
    have hx_eq : x = -(2 * γ - 1) / 3 + (2 / 3) * s * √(γ ^ 2 - γ + 4) * Real.cosh u := by
      dsimp [x, u, B, s]
      rw [nonzeroSumHypRoot_def]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hγ
    have hsigns : 0 < (2 * (x + γ) - 1) * γ ∧ 0 < (x + γ - 2) * γ := by
      rcases hγ with hlt | hgt
      · have hs : s = -1 := ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hlt.le h)
        have hx_le : x ≤ -(2 * γ - 1) / 3 - (2 / 3) * √(γ ^ 2 - γ + 4) := by
          rw [hx_eq, hs]
          nlinarith [hR, hcosh_ge]
        have h1 : 2 * (x + γ) - 1 < 0 := by linarith
        have h2 : x + γ - 2 < 0 := by linarith
        exact ⟨mul_pos_of_neg_of_neg h1 hlt, mul_pos_of_neg_of_neg h2 hlt⟩
      · have hs : s = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h (by linarith))
        have hx_ge : -(2 * γ - 1) / 3 + (2 / 3) * √(γ ^ 2 - γ + 4) ≤ x := by
          rw [hx_eq, hs]
          nlinarith [hR, hcosh_ge]
        have h1 : 0 < 2 * (x + γ) - 1 := by linarith
        have hrad_gt : 5 - γ < 2 * √(γ ^ 2 - γ + 4) := by
          by_cases h5 : 5 ≤ γ
          · linarith
          · push Not at h5
            have hid := two_mul_sqrt_radicand_bounds (γ := γ)
            have hneg : 3 * (1 - γ) * (3 + γ) < 0 := by nlinarith
            nlinarith [hR]
        have h2 : 0 < x + γ - 2 := by linarith
        exact ⟨mul_pos h1 (by linarith), mul_pos h2 (by linarith)⟩
    have hplus : 0 < 1 + nonzeroSumPhi γ x := by
      rw [one_add_nonzeroSumPhi_eq hp hm]
      have h1 : 0 < 1 / (x + γ) ^ 2 := div_pos one_pos (sq_pos_of_ne_zero hp)
      have h2 : 0 < ((2 * (x + γ) - 1) * γ) / ((x - (1 - γ)) ^ 2 * (x + γ) ^ 2) :=
        div_pos hsigns.1 (mul_pos (sq_pos_of_ne_zero hm) (sq_pos_of_ne_zero hp))
      linarith
    have hminus : 0 < 1 - nonzeroSumPhi γ x := by
      rw [one_sub_nonzeroSumPhi_eq hp hm hcub]
      have : (γ / (x - (1 - γ)) ^ 2) * (x + γ - 2) =
          ((x + γ - 2) * γ) / (x - (1 - γ)) ^ 2 := by ring
      rw [this]
      exact div_pos hsigns.2 (sq_pos_of_ne_zero hm)
    exact mul_pos hplus hminus

/-- Equivalence between equilibrium points of the 2D vector field `nonzeroSumField γ` and
stagnation points of `nonzeroSumCorotatingConjugateVelocity` away from the vortices
(Section 2.2). -/
theorem nonzeroSumField_eq_zero_iff {γ x y : ℝ}
    (hp : (x + γ) ^ 2 + y ^ 2 ≠ 0) (hm : (x - (1 - γ)) ^ 2 + y ^ 2 ≠ 0) :
    nonzeroSumField γ (x, y) = (0, 0) ↔
      ((1 - (x ^ 2 + y ^ 2)) * x + γ * (1 - γ) * x = (1 - 2 * γ) * (1 - (x ^ 2 + y ^ 2)) ∧
       (1 - (x ^ 2 + y ^ 2)) * y - γ * (1 - γ) * y = 0) := by
  rw [nonzeroSumField_def, Prod.mk.injEq]
  set lp := (x + γ) ^ 2 + y ^ 2
  set lm := (x - (1 - γ)) ^ 2 + y ^ 2
  set A :=
    (1 - (x ^ 2 + y ^ 2)) * x + γ * (1 - γ) * x - (1 - 2 * γ) * (1 - (x ^ 2 + y ^ 2))
  set B := (1 - (x ^ 2 + y ^ 2)) * y - γ * (1 - γ) * y
  set P := (x - (1 - γ)) * (x + γ) - y ^ 2
  set Q := -y * ((x - (1 - γ)) + (x + γ))
  have hid1 : -γ * y * lp - (1 - γ) * y * lm + y * lm * lp = B * P + A * Q := by
    dsimp [lp, lm, A, B, P, Q]
    ring
  have hid2 : (x - (1 - γ)) * γ * lp + (1 - γ) * (x + γ) * lm - x * lm * lp = A * P - B * Q := by
    dsimp [lp, lm, A, B, P, Q]
    ring
  have hPQ : P ^ 2 + Q ^ 2 = lp * lm := by
    dsimp [lp, lm, P, Q]
    ring
  constructor
  · rintro ⟨hf1, hf2⟩
    field_simp [hp, hm] at hf1 hf2
    have hf1' : -γ * y * lp - (1 - γ) * y * lm + y * lm * lp = 0 := by linear_combination hf1
    have hf2' : (x - (1 - γ)) * γ * lp + (1 - γ) * (x + γ) * lm - x * lm * lp = 0 := by
      linear_combination hf2
    rw [hid1] at hf1'
    rw [hid2] at hf2'
    have hA : (lp * lm) * A = 0 := by
      calc
        (lp * lm) * A = (P ^ 2 + Q ^ 2) * A := by rw [hPQ]
        _ = P * (A * P - B * Q) + Q * (B * P + A * Q) := by ring
        _ = 0 := by rw [hf2', hf1']; ring
    have hB : (lp * lm) * B = 0 := by
      calc
        (lp * lm) * B = (P ^ 2 + Q ^ 2) * B := by rw [hPQ]
        _ = P * (B * P + A * Q) - Q * (A * P - B * Q) := by ring
        _ = 0 := by rw [hf1', hf2']; ring
    have hlplm : lp * lm ≠ 0 := mul_ne_zero hp hm
    have hA0 : A = 0 := (mul_eq_zero.mp hA).resolve_left hlplm
    have hB0 : B = 0 := (mul_eq_zero.mp hB).resolve_left hlplm
    dsimp [A, B] at hA0 hB0
    exact ⟨sub_eq_zero.mp hA0, hB0⟩
  · rintro ⟨hre, him⟩
    have hA0 : A = 0 := by
      dsimp [A]
      exact sub_eq_zero.mpr hre
    have hB0 : B = 0 := him
    field_simp [hp, hm]
    refine ⟨?_, ?_⟩
    · have : -γ * y * lp - (1 - γ) * y * lm + y * lm * lp = 0 := by
        rw [hid1, hA0, hB0]
        ring
      linear_combination this
    · have : (x - (1 - γ)) * γ * lp + (1 - γ) * (x + γ) * lm - x * lm * lp = 0 := by
        rw [hid2, hA0, hB0]
        ring
      linear_combination this

/-- **Table `tb:stag points` Summary Theorem** (Section 2.2): Complete classification and
linear stability (center: $\mathrm{tr}\,DF = 0, \det DF > 0$; unstable saddle:
$\mathrm{tr}\,DF = 0, \det DF < 0$) of all stagnation points in the co-rotating frame:
1. For $\gamma \in (0, 1)$, there are 5 stagnation points: three distinct collinear saddles
   $(x_k, 0)$ ($k = 0, 1, 2$) and two off-axis centers $p_{3,4} = \left(\frac{1 - 2\gamma}{2},
   \pm\frac{\sqrt{3}}{2}\right)$.
2. For $\gamma \in \mathbb{R} \setminus [0, 1]$, there are 3 stagnation points: one collinear
   center $(\overline{x}_0, 0)$ and two off-axis saddles $p_{3,4}$. -/
theorem nonzeroSum_stagnation_table :
    (∀ {γ : ℝ}, γ ∈ Set.Ioo 0 1 →
      (∀ k : Fin 3,
        nonzeroSumField γ (nonzeroSumTrigRoot γ k, 0) = (0, 0) ∧
        Matrix.trace (nonzeroSumJacobian γ (nonzeroSumTrigRoot γ k) 0) = 0 ∧
        Matrix.det (nonzeroSumJacobian γ (nonzeroSumTrigRoot γ k) 0) < 0) ∧
      Function.Injective (nonzeroSumTrigRoot γ) ∧
      (nonzeroSumField γ (nonzeroSumOffAxisStagnation_pos γ) = (0, 0) ∧
        Matrix.trace (nonzeroSumJacobian γ ((1 - 2 * γ) / 2) (√3 / 2)) = 0 ∧
        0 < Matrix.det (nonzeroSumJacobian γ ((1 - 2 * γ) / 2) (√3 / 2))) ∧
      (nonzeroSumField γ (nonzeroSumOffAxisStagnation_neg γ) = (0, 0) ∧
        Matrix.trace (nonzeroSumJacobian γ ((1 - 2 * γ) / 2) (-(√3 / 2))) = 0 ∧
        0 < Matrix.det (nonzeroSumJacobian γ ((1 - 2 * γ) / 2) (-(√3 / 2)))) ∧
      (∀ x y : ℝ, (x + γ) ^ 2 + y ^ 2 ≠ 0 → (x - (1 - γ)) ^ 2 + y ^ 2 ≠ 0 →
        nonzeroSumField γ (x, y) = (0, 0) →
          (∃ k : Fin 3, (x, y) = (nonzeroSumTrigRoot γ k, 0)) ∨
          (x, y) = nonzeroSumOffAxisStagnation_pos γ ∨
          (x, y) = nonzeroSumOffAxisStagnation_neg γ)) ∧
    (∀ {γ : ℝ}, γ ∉ Set.Icc 0 1 →
      (nonzeroSumField γ (nonzeroSumHypRoot γ, 0) = (0, 0) ∧
        Matrix.trace (nonzeroSumJacobian γ (nonzeroSumHypRoot γ) 0) = 0 ∧
        0 < Matrix.det (nonzeroSumJacobian γ (nonzeroSumHypRoot γ) 0)) ∧
      (nonzeroSumField γ (nonzeroSumOffAxisStagnation_pos γ) = (0, 0) ∧
        Matrix.trace (nonzeroSumJacobian γ ((1 - 2 * γ) / 2) (√3 / 2)) = 0 ∧
        Matrix.det (nonzeroSumJacobian γ ((1 - 2 * γ) / 2) (√3 / 2)) < 0) ∧
      (nonzeroSumField γ (nonzeroSumOffAxisStagnation_neg γ) = (0, 0) ∧
        Matrix.trace (nonzeroSumJacobian γ ((1 - 2 * γ) / 2) (-(√3 / 2))) = 0 ∧
        Matrix.det (nonzeroSumJacobian γ ((1 - 2 * γ) / 2) (-(√3 / 2))) < 0) ∧
      (∀ x y : ℝ, (x + γ) ^ 2 + y ^ 2 ≠ 0 → (x - (1 - γ)) ^ 2 + y ^ 2 ≠ 0 →
        nonzeroSumField γ (x, y) = (0, 0) →
          (x, y) = (nonzeroSumHypRoot γ, 0) ∨
          (x, y) = nonzeroSumOffAxisStagnation_pos γ ∨
          (x, y) = nonzeroSumOffAxisStagnation_neg γ)) := by
  refine ⟨?_, ?_⟩
  · intro γ hγ
    rcases hγ with ⟨hγ0, hγ1⟩
    have hγ0' : γ ≠ 0 := hγ0.ne'
    have hγ1' : γ ≠ 1 := hγ1.ne
    refine ⟨?_, nonzeroSumTrigRoot_injective ⟨hγ0, hγ1⟩, ?_, ?_, ?_⟩
    · intro k
      have hcub := nonzeroSumTrigRoot_isRoot ⟨hγ0, hγ1⟩ k
      have hp : nonzeroSumTrigRoot γ k + γ ≠ 0 := by
        intro h
        have hx : nonzeroSumTrigRoot γ k = -γ := by linarith
        rw [hx, nonzeroSumCubic_neg] at hcub
        linarith
      have hm : nonzeroSumTrigRoot γ k - (1 - γ) ≠ 0 := by
        intro h
        have hx : nonzeroSumTrigRoot γ k = 1 - γ := by linarith
        rw [hx, nonzeroSumCubic_one_sub] at hcub
        linarith
      have hp2 : (nonzeroSumTrigRoot γ k + γ) ^ 2 + 0 ^ 2 ≠ 0 := by positivity
      have hm2 : (nonzeroSumTrigRoot γ k - (1 - γ)) ^ 2 + 0 ^ 2 ≠ 0 := by positivity
      refine ⟨?_, nonzeroSumJacobian_trace γ _ 0, ?_⟩
      · rw [nonzeroSumField_eq_zero_iff hp2 hm2, nonzeroSum_collinear_stagnation_iff]
        exact hcub
      · rw [nonzeroSumJacobian_collinear_det]
        exact nonzeroSum_collinear_stability_sign.1 ⟨hγ0, hγ1⟩ k
    · refine ⟨nonzeroSumField_offAxis_pos γ, nonzeroSumJacobian_trace γ _ _, ?_⟩
      rw [(nonzeroSumJacobian_offAxis_det γ).1]
      exact mul_pos (mul_pos (by norm_num) hγ0) (sub_pos.mpr hγ1)
    · refine ⟨nonzeroSumField_offAxis_neg γ, nonzeroSumJacobian_trace γ _ _, ?_⟩
      rw [(nonzeroSumJacobian_offAxis_det γ).2]
      exact mul_pos (mul_pos (by norm_num) hγ0) (sub_pos.mpr hγ1)
    · intro x y hp hm hf
      have hreim := (nonzeroSumField_eq_zero_iff hp hm).mp hf
      by_cases hy : y = 0
      · subst hy
        left
        have hcub := (nonzeroSum_collinear_stagnation_iff γ x).mp hreim
        by_contra hnone
        push Not at hnone
        have h0 := nonzeroSumTrigRoot_isRoot ⟨hγ0, hγ1⟩ 0
        have h1 := nonzeroSumTrigRoot_isRoot ⟨hγ0, hγ1⟩ 1
        have h2 := nonzeroSumTrigRoot_isRoot ⟨hγ0, hγ1⟩ 2
        set r₀ := nonzeroSumTrigRoot γ 0
        set r₁ := nonzeroSumTrigRoot γ 1
        set r₂ := nonzeroSumTrigRoot γ 2
        have hr01 : r₀ ≠ r₁ :=
          (nonzeroSumTrigRoot_injective ⟨hγ0, hγ1⟩).ne (by decide)
        have hr02 : r₀ ≠ r₂ :=
          (nonzeroSumTrigRoot_injective ⟨hγ0, hγ1⟩).ne (by decide)
        have hr12 : r₁ ≠ r₂ :=
          (nonzeroSumTrigRoot_injective ⟨hγ0, hγ1⟩).ne (by decide)
        have hxr0 : x ≠ r₀ := fun h ↦ hnone 0 (Prod.ext h rfl)
        have hxr1 : x ≠ r₁ := fun h ↦ hnone 1 (Prod.ext h rfl)
        have hxr2 : x ≠ r₂ := fun h ↦ hnone 2 (Prod.ext h rfl)
        have hid01 : (r₀ - r₁) * (r₀ ^ 2 + r₀ * r₁ + r₁ ^ 2 +
            (2 * γ - 1) * (r₀ + r₁) + (γ * (γ - 1) - 1)) = 0 := by
          have : nonzeroSumCubic γ r₀ - nonzeroSumCubic γ r₁ = 0 := by linarith
          rw [nonzeroSumCubic_def, nonzeroSumCubic_def] at this
          linear_combination this
        have hq01 : r₀ ^ 2 + r₀ * r₁ + r₁ ^ 2 + (2 * γ - 1) * (r₀ + r₁) + (γ * (γ - 1) - 1) = 0 :=
          (mul_eq_zero.mp hid01).resolve_left (sub_ne_zero.mpr hr01)
        have hid02 : (r₀ - r₂) * (r₀ ^ 2 + r₀ * r₂ + r₂ ^ 2 +
            (2 * γ - 1) * (r₀ + r₂) + (γ * (γ - 1) - 1)) = 0 := by
          have : nonzeroSumCubic γ r₀ - nonzeroSumCubic γ r₂ = 0 := by linarith
          rw [nonzeroSumCubic_def, nonzeroSumCubic_def] at this
          linear_combination this
        have hq02 : r₀ ^ 2 + r₀ * r₂ + r₂ ^ 2 + (2 * γ - 1) * (r₀ + r₂) + (γ * (γ - 1) - 1) = 0 :=
          (mul_eq_zero.mp hid02).resolve_left (sub_ne_zero.mpr hr02)
        have hlin12 : (r₁ - r₂) * (r₀ + r₁ + r₂ + (2 * γ - 1)) = 0 := by
          linear_combination hq01 - hq02
        have hsum3 : r₀ + r₁ + r₂ + (2 * γ - 1) = 0 :=
          (mul_eq_zero.mp hlin12).resolve_left (sub_ne_zero.mpr hr12)
        have hidx0 : (x - r₀) * (x ^ 2 + x * r₀ + r₀ ^ 2 +
            (2 * γ - 1) * (x + r₀) + (γ * (γ - 1) - 1)) = 0 := by
          have : nonzeroSumCubic γ x - nonzeroSumCubic γ r₀ = 0 := by linarith
          rw [nonzeroSumCubic_def, nonzeroSumCubic_def] at this
          linear_combination this
        have hqx0 : x ^ 2 + x * r₀ + r₀ ^ 2 + (2 * γ - 1) * (x + r₀) + (γ * (γ - 1) - 1) = 0 :=
          (mul_eq_zero.mp hidx0).resolve_left (sub_ne_zero.mpr hxr0)
        have hlinx1 : (x - r₁) * (x + r₀ + r₁ + (2 * γ - 1)) = 0 := by
          linear_combination hqx0 - hq01
        have hsumx : x + r₀ + r₁ + (2 * γ - 1) = 0 :=
          (mul_eq_zero.mp hlinx1).resolve_left (sub_ne_zero.mpr hxr1)
        exact hxr2 (by linarith)
      · right
        exact (nonzeroSum_offAxis_stagnation_iff hγ0' hγ1' hy).mp hreim
  · intro γ hγ
    have hγ' := hγ
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hγ'
    have hγ0' : γ ≠ 0 := by
      rcases hγ' with h0 | h1 <;> linarith
    have hγ1' : γ ≠ 1 := by
      rcases hγ' with h0 | h1 <;> linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hcub := nonzeroSumHypRoot_isRoot hγ
      have hp : nonzeroSumHypRoot γ + γ ≠ 0 := by
        intro h
        have hx : nonzeroSumHypRoot γ = -γ := by linarith
        rw [hx, nonzeroSumCubic_neg] at hcub
        exact hγ1' (by linarith)
      have hm : nonzeroSumHypRoot γ - (1 - γ) ≠ 0 := by
        intro h
        have hx : nonzeroSumHypRoot γ = 1 - γ := by linarith
        rw [hx, nonzeroSumCubic_one_sub] at hcub
        exact hγ0' (by linarith)
      have hp2 : (nonzeroSumHypRoot γ + γ) ^ 2 + 0 ^ 2 ≠ 0 := by positivity
      have hm2 : (nonzeroSumHypRoot γ - (1 - γ)) ^ 2 + 0 ^ 2 ≠ 0 := by positivity
      refine ⟨?_, nonzeroSumJacobian_trace γ _ 0, ?_⟩
      · rw [nonzeroSumField_eq_zero_iff hp2 hm2, nonzeroSum_collinear_stagnation_iff]
        exact hcub
      · rw [nonzeroSumJacobian_collinear_det]
        exact nonzeroSum_collinear_stability_sign.2 hγ
    · refine ⟨nonzeroSumField_offAxis_pos γ, nonzeroSumJacobian_trace γ _ _, ?_⟩
      rw [(nonzeroSumJacobian_offAxis_det γ).1]
      rcases hγ' with h0 | h1
      · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) h0) (by linarith)
      · exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (by linarith)) (by linarith)
    · refine ⟨nonzeroSumField_offAxis_neg γ, nonzeroSumJacobian_trace γ _ _, ?_⟩
      rw [(nonzeroSumJacobian_offAxis_det γ).2]
      rcases hγ' with h0 | h1
      · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) h0) (by linarith)
      · exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (by linarith)) (by linarith)
    · intro x y hp hm hf
      have hreim := (nonzeroSumField_eq_zero_iff hp hm).mp hf
      by_cases hy : y = 0
      · subst hy
        left
        have hcub := (nonzeroSum_collinear_stagnation_iff γ x).mp hreim
        have hx := (nonzeroSumCubic_eq_zero_iff_eq_hypRoot hγ).mp hcub
        exact Prod.ext hx rfl
      · right
        exact (nonzeroSum_offAxis_stagnation_iff hγ0' hγ1' hy).mp hreim

end Papers.arxiv_2307_13478
