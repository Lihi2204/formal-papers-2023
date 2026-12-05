module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Vlachos, Aryan Kaushik, Yonina C.
   Eldar, George C. Alexandropoulos, "Time-Domain Channel Estimation for Extremely Large MIMO
   THz Communication Systems Under Dual-Wideband Fading Conditions", arXiv:2310.14745 (v1),
   https://arxiv.org/abs/2310.14745. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Real.Basic

/-!
# ADMM Augmented Lagrangian Reformulations and Subproblem Optimality

This module formalizes the Frobenius matrix bracket, the completing-the-square equivalence for the
beamspace $\mathbf{Z}$-subproblem, and the quadratic perturbation expansion and closed-form
stationarity optimality for the channel $\mathbf{H}$-subproblem in Section III.B and Section III.D
of `arXiv:2310.14745v1`.

## Main declarations

- `hermitianSymProd`, `hermitianInner`, `frobeniusNormSq`, `l1EntryNorm`: the symmetrized
  Hermitian matrix bracket $\langle \mathbf{X}, \mathbf{Y} \rangle = \mathbf{X}^{\mathrm{H}}
  \mathbf{Y} + \mathbf{Y}^{\mathrm{H}} \mathbf{X}$, its real trace, squared Frobenius norm, and
  entrywise $\ell_1$ norm.
- `frobeniusNormSq_add`: polarization identity $\Vert \mathbf{A} + \mathbf{B} \Vert_{\mathrm{F}}^2
  = \Vert \mathbf{A} \Vert_{\mathrm{F}}^2 + \Vert \mathbf{B} \Vert_{\mathrm{F}}^2 +
  \mathrm{Re}\,\mathrm{tr}(\langle \mathbf{A}, \mathbf{B} \rangle)$.
- `admmZLagrangian_add_const_eq_admmZLassoObj`, `isMinOn_admmZLagrangian_iff`: equivalence
  between the ADMM $\mathbf{Z}$-Lagrangian and the shifted LASSO objective up to
  $\frac{2}{\rho}\Vert \mathbf{C} \Vert_{\mathrm{F}}^2$.
- `admmHObjective_add_eq`, `admmHObjective_le_of_normal_eq`: exact quadratic expansion and
  global optimality of the closed-form $\mathbf{H}$-update normal equation.

## Source correspondence

- `manuscript.tex` (`\label{table:notation}`,
  `\label{eq:admm_step2}`, `\label{eq:Z_prob}`, `\label{eq:admm_step3}`, `\label{eq:H_est}`).
-/

@[expose] public section

namespace Papers.arxiv_2310_14745

open Complex Matrix

/-- Symmetrized Hermitian matrix product $\langle \mathbf{X}, \mathbf{Y} \rangle =
\mathbf{X}^{\mathrm{H}} \mathbf{Y} + \mathbf{Y}^{\mathrm{H}} \mathbf{X}$ defined in
Table I (`\label{table:notation}`) of `arXiv:2310.14745v1`. -/
def hermitianSymProd {m n : Type*} [Fintype m] (X Y : Matrix m n ℂ) : Matrix n n ℂ :=
  Xᴴ * Y + Yᴴ * X

theorem hermitianSymProd_def {m n : Type*} [Fintype m] (X Y : Matrix m n ℂ) :
    hermitianSymProd X Y = Xᴴ * Y + Yᴴ * X :=
  rfl

/-- Scalar real Frobenius inner bracket $\mathrm{Re}\,\mathrm{tr}(\mathbf{X}^{\mathrm{H}}
\mathbf{Y} + \mathbf{Y}^{\mathrm{H}} \mathbf{X}) = 2\,\mathrm{Re}\,\mathrm{tr}(
\mathbf{X}^{\mathrm{H}} \mathbf{Y})$ associated with `hermitianSymProd`. -/
def hermitianInner {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℂ) : ℝ :=
  Complex.re (Matrix.trace (hermitianSymProd X Y))

theorem hermitianInner_def {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℂ) :
    hermitianInner X Y = Complex.re (Matrix.trace (hermitianSymProd X Y)) :=
  rfl

/-- Squared Frobenius norm $\Vert \mathbf{A} \Vert_{\mathrm{F}}^2 = \sum_{i,j} \lvert A_{i,j}
\rvert^2$ of a complex matrix. -/
noncomputable def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2

theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNormSq A = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 :=
  rfl

/-- Entrywise $\ell_1$ norm $\Vert \mathbf{Z} \Vert_1 = \sum_{i,j} \lvert Z_{i,j} \rvert$
promoting sparsity in the beamspace domain (`\label{eq:Z_prob}`). -/
noncomputable def l1EntryNorm {m n : Type*} [Fintype m] [Fintype n] (Z : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖Z i j‖

theorem frobeniusNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobeniusNormSq A := by
  unfold frobeniusNormSq
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- `frobeniusNormSq A` agrees with the square of Mathlib's `Matrix.frobeniusSeminormedAddCommGroup`
norm. -/
theorem frobeniusNormSq_eq_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobeniusNormSq A =
      (@Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num [frobeniusNormSq]

/-- Trace representation $\Vert \mathbf{A} \Vert_{\mathrm{F}}^2 = \mathrm{Re}\,
\mathrm{tr}(\mathbf{A}^{\mathrm{H}} \mathbf{A})$. -/
theorem frobeniusNormSq_eq_re_trace {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNormSq A = Complex.re (Matrix.trace (Aᴴ * A)) := by
  simp only [frobeniusNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Finset.sum_comm]

/-- Symmetry of the scalar Hermitian bracket: $\langle \mathbf{X}, \mathbf{Y} \rangle_{\mathbb{R}}
= \langle \mathbf{Y}, \mathbf{X} \rangle_{\mathbb{R}}$. -/
theorem hermitianInner_symm {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℂ) :
    hermitianInner X Y = hermitianInner Y X := by
  simp only [hermitianInner, hermitianSymProd, add_comm]

/-- Explicit entrywise formula $\mathrm{Re}\,\mathrm{tr}(\mathbf{X}^{\mathrm{H}}
\mathbf{Y} + \mathbf{Y}^{\mathrm{H}} \mathbf{X}) = 2 \sum_{i,j} \mathrm{Re}(\overline{X_{i,j}}
Y_{i,j})$. -/
theorem hermitianInner_eq_two_sum {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℂ) :
    hermitianInner X Y =
      2 * ∑ i : m, ∑ j : n, Complex.re (star (X i j) * Y i j) := by
  simp only [hermitianInner, hermitianSymProd, Matrix.trace, Matrix.diag, Matrix.add_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.add_re, Complex.re_sum,
    Finset.sum_add_distrib]
  have hswap :
      (∑ x : n, ∑ x_1 : m, Complex.re (star (Y x_1 x) * X x_1 x)) =
        ∑ x : n, ∑ x_1 : m, Complex.re (star (X x_1 x) * Y x_1 x) := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hconj : star (star (Y i j) * X i j) = star (X i j) * Y i j := by
      simp [mul_comm]
    rw [← hconj, star_def, Complex.conj_re]
  rw [hswap, ← two_mul]
  congr 1
  exact Finset.sum_comm

/-- Trace identity $\mathrm{Re}\,\mathrm{tr}(\mathbf{X}^{\mathrm{H}} \mathbf{Y} +
\mathbf{Y}^{\mathrm{H}} \mathbf{X}) = 2\,\mathrm{Re}\,\mathrm{tr}(\mathbf{X}^{\mathrm{H}}
\mathbf{Y})$. -/
theorem hermitianInner_eq_two_re_trace {m n : Type*} [Fintype m] [Fintype n]
    (X Y : Matrix m n ℂ) :
    hermitianInner X Y = 2 * Complex.re (Matrix.trace (Xᴴ * Y)) := by
  rw [hermitianInner_eq_two_sum]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]

/-- Scaling linearity of `hermitianInner` in the left argument by a real scalar. -/
theorem hermitianInner_real_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (a : ℝ) (X Y : Matrix m n ℂ) :
    hermitianInner ((a : ℂ) • X) Y = a * hermitianInner X Y := by
  rw [hermitianInner_eq_two_sum, hermitianInner_eq_two_sum]
  have hterm :
      (∑ i : m, ∑ j : n, Complex.re (star (((a : ℂ) • X) i j) * Y i j)) =
        a * ∑ i : m, ∑ j : n, Complex.re (star (X i j) * Y i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hassoc : (starRingEnd ℂ) (X i j) * (a : ℂ) * Y i j =
        (a : ℂ) * ((starRingEnd ℂ) (X i j) * Y i j) := by ring
    rw [hassoc, Complex.re_ofReal_mul]
  rw [hterm]
  ring

/-- Squared Frobenius norm of a real scalar multiple. -/
theorem frobeniusNormSq_real_smul {m n : Type*} [Fintype m] [Fintype n]
    (a : ℝ) (A : Matrix m n ℂ) :
    frobeniusNormSq ((a : ℂ) • A) = a ^ 2 * frobeniusNormSq A := by
  simp only [frobeniusNormSq, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]

/-- Frobenius polarization identity using the paper's symmetrized Hermitian bracket:
$\Vert \mathbf{A} + \mathbf{B} \Vert_{\mathrm{F}}^2 = \Vert \mathbf{A} \Vert_{\mathrm{F}}^2 +
\Vert \mathbf{B} \Vert_{\mathrm{F}}^2 + \mathrm{Re}\,\mathrm{tr}(\langle \mathbf{A},
\mathbf{B} \rangle)$. -/
theorem frobeniusNormSq_add {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobeniusNormSq (A + B) =
      frobeniusNormSq A + frobeniusNormSq B + hermitianInner A B := by
  rw [frobeniusNormSq_eq_re_trace, frobeniusNormSq_eq_re_trace, frobeniusNormSq_eq_re_trace,
    hermitianInner, hermitianSymProd]
  have hmul : (A + B)ᴴ * (A + B) = Aᴴ * A + Bᴴ * B + (Aᴴ * B + Bᴴ * A) := by
    rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  rw [hmul, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re]

/-- Frobenius norm expansion for a difference $\mathbf{A} - \mathbf{B}$:
$\Vert \mathbf{A} - \mathbf{B} \Vert_{\mathrm{F}}^2 = \Vert \mathbf{A} \Vert_{\mathrm{F}}^2 +
\Vert \mathbf{B} \Vert_{\mathrm{F}}^2 - \mathrm{Re}\,\mathrm{tr}(\langle \mathbf{A},
\mathbf{B} \rangle)$. -/
theorem frobeniusNormSq_sub {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobeniusNormSq (A - B) =
      frobeniusNormSq A + frobeniusNormSq B - hermitianInner A B := by
  rw [sub_eq_add_neg, frobeniusNormSq_add]
  have hneg_norm : frobeniusNormSq (-B) = frobeniusNormSq B := by
    simp [frobeniusNormSq]
  have hneg_inner : hermitianInner A (-B) = -hermitianInner A B := by
    simp [hermitianInner, hermitianSymProd, Matrix.trace_neg, add_comm]
  rw [hneg_norm, hneg_inner]
  ring

/-- ADMM augmented Lagrangian objective for the $\mathbf{Z}$-subproblem (`\label{eq:admm_step2}`):
$\mathcal{L}_\rho(\mathbf{Z}) = \Vert \mathbf{Z} \Vert_1 + \mathrm{Re}\,\mathrm{tr}(
\langle \mathbf{C}, \mathbf{H} - \mathbf{F}_1 \mathbf{Z} \mathbf{F}_2 \rangle) + \frac{\rho}{2}
\Vert \mathbf{H} - \mathbf{F}_1 \mathbf{Z} \mathbf{F}_2 \Vert_{\mathrm{F}}^2$. -/
noncomputable def admmZLagrangian {m p q n : Type*} [Fintype m] [Fintype p] [Fintype q]
    [Fintype n] (F₁ : Matrix m p ℂ) (F₂ : Matrix q n ℂ) (H C : Matrix m n ℂ) (ρ : ℝ)
    (Z : Matrix p q ℂ) : ℝ :=
  l1EntryNorm Z + hermitianInner C (H - F₁ * Z * F₂) +
    (ρ / 2) * frobeniusNormSq (H - F₁ * Z * F₂)

/-- Equivalent shifted LASSO objective for the $\mathbf{Z}$-subproblem (`\label{eq:Z_prob}`):
$\Vert \mathbf{Z} \Vert_1 + \frac{\rho}{2} \Vert \frac{2}{\rho} \mathbf{C} + \mathbf{H} -
\mathbf{F}_1 \mathbf{Z} \mathbf{F}_2 \Vert_{\mathrm{F}}^2$. -/
noncomputable def admmZLassoObj {m p q n : Type*} [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (F₁ : Matrix m p ℂ) (F₂ : Matrix q n ℂ) (H C : Matrix m n ℂ) (ρ : ℝ)
    (Z : Matrix p q ℂ) : ℝ :=
  l1EntryNorm Z +
    (ρ / 2) * frobeniusNormSq (((2 / ρ : ℝ) : ℂ) • C + (H - F₁ * Z * F₂))

/-- Completing-the-square identity (`\label{eq:Z_prob}`): adding $\frac{2}{\rho}
\Vert \mathbf{C} \Vert_{\mathrm{F}}^2$ to `admmZLagrangian` yields `admmZLassoObj` identically
for all $\mathbf{Z}$ and $\rho \neq 0$. -/
theorem admmZLagrangian_add_const_eq_admmZLassoObj
    {m p q n : Type*} [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (F₁ : Matrix m p ℂ) (F₂ : Matrix q n ℂ) (H C : Matrix m n ℂ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (Z : Matrix p q ℂ) :
    admmZLagrangian F₁ F₂ H C ρ Z + (2 / ρ) * frobeniusNormSq C =
      admmZLassoObj F₁ F₂ H C ρ Z := by
  unfold admmZLagrangian admmZLassoObj
  rw [frobeniusNormSq_add, frobeniusNormSq_real_smul, hermitianInner_real_smul_left]
  field_simp [hρ]
  ring

/-- Equivalence of global minimizers on any feasible set $S$ between the ADMM
$\mathbf{Z}$-Lagrangian and the shifted LASSO problem (`\label{eq:Z_prob}`). -/
theorem isMinOn_admmZLagrangian_iff
    {m p q n : Type*} [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (F₁ : Matrix m p ℂ) (F₂ : Matrix q n ℂ) (H C : Matrix m n ℂ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (S : Set (Matrix p q ℂ)) (ZStar : Matrix p q ℂ) :
    (∀ Z ∈ S, admmZLagrangian F₁ F₂ H C ρ ZStar ≤ admmZLagrangian F₁ F₂ H C ρ Z) ↔
      (∀ Z ∈ S, admmZLassoObj F₁ F₂ H C ρ ZStar ≤ admmZLassoObj F₁ F₂ H C ρ Z) := by
  constructor <;> intro h Z hZ
  · rw [← admmZLagrangian_add_const_eq_admmZLassoObj F₁ F₂ H C hρ ZStar,
      ← admmZLagrangian_add_const_eq_admmZLassoObj F₁ F₂ H C hρ Z]
    linarith [h Z hZ]
  · have h' := h Z hZ
    rw [← admmZLagrangian_add_const_eq_admmZLassoObj F₁ F₂ H C hρ ZStar,
      ← admmZLagrangian_add_const_eq_admmZLassoObj F₁ F₂ H C hρ Z] at h'
    linarith

/-- ADMM augmented Lagrangian objective in $\mathbf{H}$ (`\label{eq:admm_step3}`) with
$\mathbf{A} = \mathbf{\Phi}\mathbf{E}^{(j+1)}$ and $\mathbf{R}_0 = \mathbf{F}_1
\mathbf{Z}^{(j+1)} \mathbf{F}_2$:
$\mathcal{L}_\rho(\mathbf{H}) = \Vert \mathbf{Y} - \mathbf{H}\mathbf{A} \Vert_{\mathrm{F}}^2 +
\mathrm{Re}\,\mathrm{tr}(\langle \mathbf{C}, \mathbf{H} - \mathbf{R}_0 \rangle) +
\frac{\rho}{2} \Vert \mathbf{H} - \mathbf{R}_0 \Vert_{\mathrm{F}}^2$. -/
noncomputable def admmHObjective {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (Y : Matrix m n ℂ) (A : Matrix k n ℂ) (C R₀ : Matrix m k ℂ) (ρ : ℝ)
    (H : Matrix m k ℂ) : ℝ :=
  frobeniusNormSq (Y - H * A) + hermitianInner C (H - R₀) +
    (ρ / 2) * frobeniusNormSq (H - R₀)

theorem admmHObjective_def {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (Y : Matrix m n ℂ) (A : Matrix k n ℂ) (C R₀ : Matrix m k ℂ) (ρ : ℝ)
    (H : Matrix m k ℂ) :
    admmHObjective Y A C R₀ ρ H =
      frobeniusNormSq (Y - H * A) + hermitianInner C (H - R₀) +
        (ρ / 2) * frobeniusNormSq (H - R₀) :=
  rfl

/-- Cyclic trace adjoint identity for right-multiplication by $\mathbf{A}$:
$\mathrm{Re}\,\mathrm{tr}(\langle \mathbf{U}, \mathbf{\Delta}\mathbf{A} \rangle) =
\mathrm{Re}\,\mathrm{tr}(\langle \mathbf{U}\mathbf{A}^{\mathrm{H}},
\mathbf{\Delta} \rangle)$. -/
theorem hermitianInner_mul_right {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (U : Matrix m n ℂ) (Δ : Matrix m k ℂ) (A : Matrix k n ℂ) :
    hermitianInner U (Δ * A) = hermitianInner (U * Aᴴ) Δ := by
  rw [hermitianInner_eq_two_re_trace, hermitianInner_eq_two_re_trace]
  congr 2
  rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc Uᴴ Δ A,
    Matrix.trace_mul_comm (Uᴴ * Δ) A, Matrix.mul_assoc]

/-- Exact quadratic expansion of `admmHObjective` around $\mathbf{H}$ for an arbitrary matrix
perturbation $\mathbf{\Delta}$:
$\mathcal{L}_\rho(\mathbf{H} + \mathbf{\Delta}) - \mathcal{L}_\rho(\mathbf{H}) =
\mathrm{Re}\,\mathrm{tr}(\langle -(\mathbf{Y} - \mathbf{H}\mathbf{A})
\mathbf{A}^{\mathrm{H}} + \mathbf{C} + \frac{\rho}{2}(\mathbf{H} - \mathbf{R}_0),
\mathbf{\Delta} \rangle) + \Vert \mathbf{\Delta}\mathbf{A} \Vert_{\mathrm{F}}^2 +
\frac{\rho}{2} \Vert \mathbf{\Delta} \Vert_{\mathrm{F}}^2$. -/
theorem admmHObjective_add_eq {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (Y : Matrix m n ℂ) (A : Matrix k n ℂ) (C R₀ : Matrix m k ℂ) (ρ : ℝ)
    (H Δ : Matrix m k ℂ) :
    admmHObjective Y A C R₀ ρ (H + Δ) - admmHObjective Y A C R₀ ρ H =
      hermitianInner (-((Y - H * A) * Aᴴ) + C + ((ρ / 2 : ℝ) : ℂ) • (H - R₀)) Δ +
        frobeniusNormSq (Δ * A) + (ρ / 2) * frobeniusNormSq Δ := by
  unfold admmHObjective
  have h1 : Y - (H + Δ) * A = (Y - H * A) - Δ * A := by
    rw [Matrix.add_mul, sub_sub]
  have h2 : (H + Δ) - R₀ = (H - R₀) + Δ := by
    abel
  rw [h1, h2, frobeniusNormSq_sub, frobeniusNormSq_add]
  have hinner_add : hermitianInner C ((H - R₀) + Δ) =
      hermitianInner C (H - R₀) + hermitianInner C Δ := by
    simp only [hermitianInner, hermitianSymProd, Matrix.mul_add, conjTranspose_add,
      Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    ring
  have hinner_grad :
      hermitianInner (-((Y - H * A) * Aᴴ) + C + ((ρ / 2 : ℝ) : ℂ) • (H - R₀)) Δ =
        -hermitianInner ((Y - H * A) * Aᴴ) Δ + hermitianInner C Δ +
          (ρ / 2) * hermitianInner (H - R₀) Δ := by
    rw [← hermitianInner_real_smul_left (ρ / 2) (H - R₀) Δ]
    simp only [hermitianInner, hermitianSymProd, Matrix.add_mul, Matrix.mul_add,
      conjTranspose_add, conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.trace_add, Matrix.trace_neg, Complex.add_re, Complex.neg_re]
    ring
  rw [hinner_add, hinner_grad, hermitianInner_mul_right]
  ring

/-- Global optimality of the corrected closed-form stationarity equation for the ADMM
$\mathbf{H}$-subproblem (`\label{eq:H_est}`): if $\rho \ge 0$ and
$\mathbf{H}(\mathbf{A}\mathbf{A}^{\mathrm{H}} + \frac{\rho}{2}\mathbf{I}) =
\mathbf{Y}\mathbf{A}^{\mathrm{H}} + \frac{\rho}{2}\mathbf{R}_0 - \mathbf{C}$, then
$\mathbf{H}$ globally minimizes `admmHObjective` over all matrices $\mathbf{H}'$. -/
theorem admmHObjective_le_of_normal_eq
    {m k n : Type*} [Fintype m] [Fintype k] [Fintype n] [DecidableEq k]
    (Y : Matrix m n ℂ) (A : Matrix k n ℂ) (C R₀ : Matrix m k ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H : Matrix m k ℂ)
    (hstat : H * (A * Aᴴ + ((ρ / 2 : ℝ) : ℂ) • (1 : Matrix k k ℂ)) =
      Y * Aᴴ + ((ρ / 2 : ℝ) : ℂ) • R₀ - C)
    (H' : Matrix m k ℂ) :
    admmHObjective Y A C R₀ ρ H ≤ admmHObjective Y A C R₀ ρ H' := by
  have hgrad : -((Y - H * A) * Aᴴ) + C + ((ρ / 2 : ℝ) : ℂ) • (H - R₀) = 0 := by
    have hsplit : H * (A * Aᴴ + ((ρ / 2 : ℝ) : ℂ) • (1 : Matrix k k ℂ)) =
        (H * A) * Aᴴ + ((ρ / 2 : ℝ) : ℂ) • H := by
      rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_one]
    rw [hsplit] at hstat
    have hsub : ((H * A) * Aᴴ + ((ρ / 2 : ℝ) : ℂ) • H) -
        (Y * Aᴴ + ((ρ / 2 : ℝ) : ℂ) • R₀ - C) = 0 := sub_eq_zero.mpr hstat
    calc -((Y - H * A) * Aᴴ) + C + ((ρ / 2 : ℝ) : ℂ) • (H - R₀)
        = ((H * A) * Aᴴ + ((ρ / 2 : ℝ) : ℂ) • H) -
            (Y * Aᴴ + ((ρ / 2 : ℝ) : ℂ) • R₀ - C) := by
          rw [Matrix.sub_mul, smul_sub]
          abel
      _ = 0 := hsub
  have hexp := admmHObjective_add_eq Y A C R₀ ρ H (H' - H)
  rw [add_sub_cancel, hgrad] at hexp
  have hzero : hermitianInner (0 : Matrix m k ℂ) (H' - H) = 0 := by
    simp [hermitianInner, hermitianSymProd]
  rw [hzero, zero_add] at hexp
  have hnonneg1 : 0 ≤ frobeniusNormSq ((H' - H) * A) := frobeniusNormSq_nonneg _
  have hnonneg2 : 0 ≤ (ρ / 2) * frobeniusNormSq (H' - H) :=
    mul_nonneg (by positivity) (frobeniusNormSq_nonneg _)
  linarith

/-- Global least-squares optimality for the idealized decoupled $\mathbf{H}$-subproblem
$\mathcal{OP}_2$ (`\label{alg:proposed1}`): if $(\mathbf{Y} - \mathbf{H}\mathbf{A})
\mathbf{A}^{\mathrm{H}} = \mathbf{0}$, then $\mathbf{H}$ minimizes
$\Vert \mathbf{Y} - \mathbf{H}'\mathbf{A} \Vert_{\mathrm{F}}^2$ over all $\mathbf{H}'$. -/
theorem decoupledHObjective_le_of_normal_eq
    {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (Y : Matrix m n ℂ) (A : Matrix k n ℂ) (H : Matrix m k ℂ)
    (hstat : (Y - H * A) * Aᴴ = 0) (H' : Matrix m k ℂ) :
    frobeniusNormSq (Y - H * A) ≤ frobeniusNormSq (Y - H' * A) := by
  classical
  have hstat' : H * (A * Aᴴ + ((0 / 2 : ℝ) : ℂ) • (1 : Matrix k k ℂ)) =
      Y * Aᴴ + ((0 / 2 : ℝ) : ℂ) • (0 : Matrix m k ℂ) - 0 := by
    have h1 : Y * Aᴴ - (H * A) * Aᴴ = 0 := by
      simpa [Matrix.sub_mul] using hstat
    have h2 : (H * A) * Aᴴ = Y * Aᴴ := eq_comm.mp (sub_eq_zero.mp h1)
    simpa [Matrix.mul_assoc] using h2
  have h := admmHObjective_le_of_normal_eq Y A 0 0 le_rfl H hstat' H'
  simpa [admmHObjective_def, hermitianInner_def, hermitianSymProd_def] using h

end Papers.arxiv_2310_14745
