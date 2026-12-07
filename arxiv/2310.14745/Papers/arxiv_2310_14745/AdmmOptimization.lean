module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Vlachos, Aryan Kaushik, Yonina C.
   Eldar, George C. Alexandropoulos, "Time-Domain Channel Estimation for Extremely Large MIMO
   THz Communication Systems Under Dual-Wideband Fading Conditions", arXiv:2310.14745 (v2),
   https://arxiv.org/abs/2310.14745. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14745.ChannelModel
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Real.Basic

/-!
# ADMM Augmented Lagrangian Reformulations and Subproblem Optimality

This module formalizes the Frobenius matrix bracket, the completing-the-square equivalence for the
beamspace $\mathbf{Z}$-subproblem, the quadratic perturbation expansion and closed-form
stationarity optimality for the channel $\mathbf{H}$-subproblem, and the Moore–Penrose
pseudoinverse and block-diagonal projection characterization of $\mathcal{OP}_2$ in
Section III.B and Section III.D of `arXiv:2310.14745v2`.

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
- `IsMoorePenrose`, `moorePenrose`, `decoupledHObjective_pinv_le`, `blockDiagProj`,
  `op2_constrained_pinv_le`, `op2_proj_pinv_le_of_blockOrthogonal`: Moore–Penrose pseudoinverse
  and block-diagonal projection $\mathcal{P}(\cdot)$ optimality for $\mathcal{OP}_2$.

## Source correspondence

- `manuscript.tex` (Table I, `manuscript.tex:60`; Algorithm 1, `manuscript.tex:291`;
  Eq. (35), `manuscript.tex:386`; Eq. (36), `manuscript.tex:387`; Eq. (39), `manuscript.tex:406`;
  Eq. (44), `manuscript.tex:435`).
-/

public section

namespace Papers.arxiv_2310_14745

open Complex Matrix

/-- Symmetrized Hermitian matrix product $\langle \mathbf{X}, \mathbf{Y} \rangle =
\mathbf{X}^{\mathrm{H}} \mathbf{Y} + \mathbf{Y}^{\mathrm{H}} \mathbf{X}$ defined in
Table I (`manuscript.tex:60`) of `arXiv:2310.14745v2`. -/
@[expose] def hermitianSymProd {m n : Type*} [Fintype m] (X Y : Matrix m n ℂ) : Matrix n n ℂ :=
  Xᴴ * Y + Yᴴ * X

theorem hermitianSymProd_def {m n : Type*} [Fintype m] (X Y : Matrix m n ℂ) :
    hermitianSymProd X Y = Xᴴ * Y + Yᴴ * X :=
  rfl

/-- Scalar real Frobenius inner bracket $\mathrm{Re}\,\mathrm{tr}(\mathbf{X}^{\mathrm{H}}
\mathbf{Y} + \mathbf{Y}^{\mathrm{H}} \mathbf{X}) = 2\,\mathrm{Re}\,\mathrm{tr}(
\mathbf{X}^{\mathrm{H}} \mathbf{Y})$ associated with `hermitianSymProd`. -/
@[expose] def hermitianInner {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℂ) : ℝ :=
  Complex.re (Matrix.trace (hermitianSymProd X Y))

theorem hermitianInner_def {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℂ) :
    hermitianInner X Y = Complex.re (Matrix.trace (hermitianSymProd X Y)) :=
  rfl

/-- Squared Frobenius norm $\Vert \mathbf{A} \Vert_{\mathrm{F}}^2 = \sum_{i,j} \lvert A_{i,j}
\rvert^2$ of a complex matrix. -/
@[expose] noncomputable def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2

theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNormSq A = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 :=
  rfl

/-- Entrywise $\ell_1$ norm $\Vert \mathbf{Z} \Vert_1 = \sum_{i,j} \lvert Z_{i,j} \rvert$
promoting sparsity in the beamspace domain (Eq. (39), `manuscript.tex:406`). -/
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

/-- ADMM augmented Lagrangian objective for the $\mathbf{Z}$-subproblem
(Eq. (35), `manuscript.tex:386`):
$\mathcal{L}_\rho(\mathbf{Z}) = \Vert \mathbf{Z} \Vert_1 + \mathrm{Re}\,\mathrm{tr}(
\langle \mathbf{C}, \mathbf{H} - \mathbf{F}_1 \mathbf{Z} \mathbf{F}_2 \rangle) + \frac{\rho}{2}
\Vert \mathbf{H} - \mathbf{F}_1 \mathbf{Z} \mathbf{F}_2 \Vert_{\mathrm{F}}^2$. -/
noncomputable def admmZLagrangian {m p q n : Type*} [Fintype m] [Fintype p] [Fintype q]
    [Fintype n] (F₁ : Matrix m p ℂ) (F₂ : Matrix q n ℂ) (H C : Matrix m n ℂ) (ρ : ℝ)
    (Z : Matrix p q ℂ) : ℝ :=
  l1EntryNorm Z + hermitianInner C (H - F₁ * Z * F₂) +
    (ρ / 2) * frobeniusNormSq (H - F₁ * Z * F₂)

/-- Equivalent shifted LASSO objective for the $\mathbf{Z}$-subproblem
(Eq. (39), `manuscript.tex:406`):
$\Vert \mathbf{Z} \Vert_1 + \frac{\rho}{2} \Vert \frac{2}{\rho} \mathbf{C} + \mathbf{H} -
\mathbf{F}_1 \mathbf{Z} \mathbf{F}_2 \Vert_{\mathrm{F}}^2$. -/
noncomputable def admmZLassoObj {m p q n : Type*} [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (F₁ : Matrix m p ℂ) (F₂ : Matrix q n ℂ) (H C : Matrix m n ℂ) (ρ : ℝ)
    (Z : Matrix p q ℂ) : ℝ :=
  l1EntryNorm Z +
    (ρ / 2) * frobeniusNormSq (((2 / ρ : ℝ) : ℂ) • C + (H - F₁ * Z * F₂))

/-- Completing-the-square identity (Eq. (39), `manuscript.tex:406`): adding $\frac{2}{\rho}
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
$\mathbf{Z}$-Lagrangian and the shifted LASSO problem (Eq. (39), `manuscript.tex:406`). -/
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

/-- ADMM augmented Lagrangian objective in $\mathbf{H}$ (Eq. (36), `manuscript.tex:387`) with
$\mathbf{A} = \mathbf{\Phi}\mathbf{E}^{(j+1)}$ and $\mathbf{R}_0 = \mathbf{F}_1
\mathbf{Z}^{(j+1)} \mathbf{F}_2$:
$\mathcal{L}_\rho(\mathbf{H}) = \Vert \mathbf{Y} - \mathbf{H}\mathbf{A} \Vert_{\mathrm{F}}^2 +
\mathrm{Re}\,\mathrm{tr}(\langle \mathbf{C}, \mathbf{H} - \mathbf{R}_0 \rangle) +
\frac{\rho}{2} \Vert \mathbf{H} - \mathbf{R}_0 \Vert_{\mathrm{F}}^2$. -/
@[expose] noncomputable def admmHObjective {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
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
$\mathbf{H}$-subproblem (Eq. (44), `manuscript.tex:435`): if $\rho \ge 0$ and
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
$\mathcal{OP}_2$ (Algorithm 1, `manuscript.tex:291`): if $(\mathbf{Y} - \mathbf{H}\mathbf{A})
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

theorem frobeniusNormSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : frobeniusNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    unfold frobeniusNormSq at h
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _)] at h
    ext i j
    have hij := Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ sq_nonneg (‖A i j'‖))
      |>.mp (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    simpa [sq_eq_zero_iff, norm_eq_zero] using hij
  · rintro rfl
    simp [frobeniusNormSq]

/-- The four Moore–Penrose pseudoinverse equations for $\mathbf{B} = \mathbf{A}^\dagger$:
$\mathbf{A}\mathbf{B}\mathbf{A} = \mathbf{A}$,
$\mathbf{B}\mathbf{A}\mathbf{B} = \mathbf{B}$,
$(\mathbf{A}\mathbf{B})^{\mathrm{H}} = \mathbf{A}\mathbf{B}$, and
$(\mathbf{B}\mathbf{A})^{\mathrm{H}} = \mathbf{B}\mathbf{A}$. -/
structure IsMoorePenrose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n m ℂ) : Prop where
  mul_pinv_mul : A * B * A = A
  pinv_mul_pinv : B * A * B = B
  herm_mul_pinv : (A * B)ᴴ = A * B
  herm_pinv_mul : (B * A)ᴴ = B * A

/-- Uniqueness of the Moore–Penrose pseudoinverse. -/
theorem IsMoorePenrose.eq_of_isMoorePenrose {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} {B C : Matrix n m ℂ}
    (hB : IsMoorePenrose A B) (hC : IsMoorePenrose A C) : B = C := by
  calc B = B * A * B := hB.pinv_mul_pinv.symm
    _ = B * (A * B) := by rw [Matrix.mul_assoc]
    _ = B * (A * B)ᴴ := by rw [hB.herm_mul_pinv]
    _ = B * Bᴴ * Aᴴ := by rw [conjTranspose_mul, Matrix.mul_assoc]
    _ = B * Bᴴ * (A * C * A)ᴴ := by rw [hC.mul_pinv_mul]
    _ = B * Bᴴ * Aᴴ * Cᴴ * Aᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = B * (A * B)ᴴ * (A * C)ᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (B * A * B) * A * C := by
      rw [hB.herm_mul_pinv, hC.herm_mul_pinv]
      simp only [Matrix.mul_assoc]
    _ = B * A * C := by rw [hB.pinv_mul_pinv]
    _ = (B * A)ᴴ * C := by rw [hB.herm_pinv_mul]
    _ = Aᴴ * Bᴴ * C := by rw [conjTranspose_mul]
    _ = (A * C * A)ᴴ * Bᴴ * C := by rw [hC.mul_pinv_mul]
    _ = Aᴴ * Cᴴ * Aᴴ * Bᴴ * C := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (C * A)ᴴ * (B * A)ᴴ * C := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = C * A * (B * A) * C := by
      rw [hC.herm_pinv_mul, hB.herm_pinv_mul]
    _ = C * (A * B * A) * C := by
      simp only [Matrix.mul_assoc]
    _ = C * A * C := by rw [hB.mul_pinv_mul]
    _ = C := hC.pinv_mul_pinv

/-- Explicit spectral Moore–Penrose pseudoinverse $\mathbf{A}^\dagger =
(\mathbf{A}^{\mathrm{H}}\mathbf{A})^\dagger \mathbf{A}^{\mathrm{H}}$ for any complex matrix
$\mathbf{A} \in \mathbb{C}^{k \times n}$. -/
noncomputable def moorePenrose {k n : Type*} [Fintype k] [Fintype n] [DecidableEq n]
    (A : Matrix k n ℂ) : Matrix n k ℂ :=
  let hB : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  let U : Matrix n n ℂ := (hB.eigenvectorUnitary : Matrix n n ℂ)
  let dPinv : n → ℂ := fun i ↦ if hB.eigenvalues i = 0 then 0 else ((hB.eigenvalues i)⁻¹ : ℂ)
  (U * Matrix.diagonal dPinv * Uᴴ) * Aᴴ

/-- `moorePenrose A` satisfies all four Moore–Penrose axioms. -/
theorem isMoorePenrose_moorePenrose {k n : Type*} [Fintype k] [Fintype n] [DecidableEq n]
    (A : Matrix k n ℂ) : IsMoorePenrose A (moorePenrose A) := by
  let B : Matrix n n ℂ := Aᴴ * A
  let hB : B.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  let U : Matrix n n ℂ := (hB.eigenvectorUnitary : Matrix n n ℂ)
  let d : n → ℂ := fun i ↦ ((hB.eigenvalues i : ℝ) : ℂ)
  let dPinv : n → ℂ := fun i ↦ if hB.eigenvalues i = 0 then 0 else ((hB.eigenvalues i)⁻¹ : ℂ)
  let dProj : n → ℂ := fun i ↦ if hB.eigenvalues i = 0 then 0 else 1
  let Bpinv : Matrix n n ℂ := U * Matrix.diagonal dPinv * Uᴴ
  let P : Matrix n n ℂ := U * Matrix.diagonal dProj * Uᴴ
  have hU_mul : U * Uᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hB.eigenvectorUnitary.prop
    simpa [U, star_eq_conjTranspose] using h
  have hU_mul' : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.prop
    simpa [U, star_eq_conjTranspose] using h
  have hspec : B = U * Matrix.diagonal d * Uᴴ := by
    have hs := hB.spectral_theorem
    simpa [B, U, d, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose]
      using hs
  have hd_pinv_mul : Matrix.diagonal dPinv * Matrix.diagonal d = Matrix.diagonal dProj := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : hB.eigenvalues i = 0
      · simp [dPinv, d, dProj, hi]
      · simp [dPinv, d, dProj, hi]
    · simp [hij]
  have hd_mul_proj : Matrix.diagonal d * Matrix.diagonal dProj = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : hB.eigenvalues i = 0
      · simp [d, dProj, hi]
      · simp [d, dProj, hi]
    · simp [hij]
  have hd_proj_pinv : Matrix.diagonal dProj * Matrix.diagonal dPinv = Matrix.diagonal dPinv := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : hB.eigenvalues i = 0
      · simp [dPinv, dProj, hi]
      · simp [dPinv, dProj, hi]
    · simp [hij]
  have hBpinv_herm : Bpinvᴴ = Bpinv := by
    have hdiag : (Matrix.diagonal dPinv)ᴴ = Matrix.diagonal dPinv := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : hB.eigenvalues i = 0 <;> simp [dPinv, hi]
      · simp [hij, Ne.symm hij]
    simp only [Bpinv, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hdiag]
  have hP_herm : Pᴴ = P := by
    have hdiag : (Matrix.diagonal dProj)ᴴ = Matrix.diagonal dProj := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : hB.eigenvalues i = 0 <;> simp [dProj, hi]
      · simp [hij, Ne.symm hij]
    simp only [P, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hdiag]
  have hBpinv_B : Bpinv * B = P := by
    calc Bpinv * B
        = (U * Matrix.diagonal dPinv * Uᴴ) * (U * Matrix.diagonal d * Uᴴ) := by rw [hspec]
      _ = U * Matrix.diagonal dPinv * (Uᴴ * U) * Matrix.diagonal d * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dPinv * Matrix.diagonal d) * Uᴴ := by
          rw [hU_mul', Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = P := by rw [hd_pinv_mul]
  have hB_P : B * P = B := by
    calc B * P
        = (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal dProj * Uᴴ) := by rw [hspec]
      _ = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal dProj * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal dProj) * Uᴴ := by
          rw [hU_mul', Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = B := by rw [hd_mul_proj, ← hspec]
  have hP_Bpinv : P * Bpinv = Bpinv := by
    calc P * Bpinv
        = (U * Matrix.diagonal dProj * Uᴴ) * (U * Matrix.diagonal dPinv * Uᴴ) := rfl
      _ = U * Matrix.diagonal dProj * (Uᴴ * U) * Matrix.diagonal dPinv * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dProj * Matrix.diagonal dPinv) * Uᴴ := by
          rw [hU_mul', Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Bpinv := by rw [hd_proj_pinv]
  have hAP : A * P = A := by
    have hR : (A - A * P)ᴴ * (A - A * P) = 0 := by
      have hsub1 : (A - A * P)ᴴ = (1 - P) * Aᴴ := by
        rw [conjTranspose_sub, conjTranspose_mul, hP_herm, Matrix.sub_mul, Matrix.one_mul]
      have hsub2 : A - A * P = A * (1 - P) := by
        rw [Matrix.mul_sub, Matrix.mul_one]
      rw [hsub1, hsub2, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A (1 - P)]
      have hBsub : B * (1 - P) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, hB_P, sub_self]
      change (1 - P) * (B * (1 - P)) = 0
      rw [hBsub, Matrix.mul_zero]
    have hnorm : frobeniusNormSq (A - A * P) = 0 := by
      rw [frobeniusNormSq_eq_re_trace, hR, Matrix.trace_zero, Complex.zero_re]
    have hzero := (frobeniusNormSq_eq_zero_iff (A - A * P)).mp hnorm
    exact (sub_eq_zero.mp hzero).symm
  have hA_pinv_def : moorePenrose A = Bpinv * Aᴴ := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc A * moorePenrose A * A
        = A * (Bpinv * (Aᴴ * A)) := by rw [hA_pinv_def]; simp only [Matrix.mul_assoc]
      _ = A * P := by change A * (Bpinv * B) = A * P; rw [hBpinv_B]
      _ = A := hAP
  · calc moorePenrose A * A * moorePenrose A
        = (Bpinv * (Aᴴ * A)) * Bpinv * Aᴴ := by rw [hA_pinv_def]; simp only [Matrix.mul_assoc]
      _ = (P * Bpinv) * Aᴴ := by change (Bpinv * B) * Bpinv * Aᴴ = (P * Bpinv) * Aᴴ; rw [hBpinv_B]
      _ = moorePenrose A := by rw [hP_Bpinv, hA_pinv_def]
  · rw [hA_pinv_def]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hBpinv_herm]
  · calc (moorePenrose A * A)ᴴ
        = (Bpinv * B)ᴴ := by rw [hA_pinv_def]; simp [B, Matrix.mul_assoc]
      _ = Pᴴ := by rw [hBpinv_B]
      _ = P := hP_herm
      _ = moorePenrose A * A := by rw [← hBpinv_B, hA_pinv_def]; simp [B, Matrix.mul_assoc]

/-- Unconstrained least-squares optimality via the Moore–Penrose pseudoinverse
$\mathbf{H} = \mathbf{Y}\mathbf{B}$ (Algorithm 1, `manuscript.tex:291`): for any $\mathbf{B}$
satisfying `IsMoorePenrose A B`, $\mathbf{Y}\mathbf{B}$ satisfies the normal equation
$(\mathbf{Y} - \mathbf{Y}\mathbf{B}\mathbf{A})\mathbf{A}^{\mathrm{H}} = \mathbf{0}$ and
globally minimizes $\Vert \mathbf{Y} - \mathbf{H}'\mathbf{A} \Vert_{\mathrm{F}}^2$ over all
$\mathbf{H}'$. -/
theorem decoupledHObjective_pinv_le
    {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (Y : Matrix m n ℂ) (A : Matrix k n ℂ) (B : Matrix n k ℂ) (hB : IsMoorePenrose A B)
    (H' : Matrix m k ℂ) :
    frobeniusNormSq (Y - (Y * B) * A) ≤ frobeniusNormSq (Y - H' * A) := by
  refine decoupledHObjective_le_of_normal_eq Y A (Y * B) ?_ H'
  have hBA : (B * A) * Aᴴ = Aᴴ := by
    calc (B * A) * Aᴴ
        = (B * A)ᴴ * Aᴴ := by rw [hB.herm_pinv_mul]
      _ = (A * (B * A))ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (A * B * A)ᴴ := by rw [Matrix.mul_assoc]
      _ = Aᴴ := by rw [hB.mul_pinv_mul]
  calc (Y - (Y * B) * A) * Aᴴ
      = Y * Aᴴ - Y * ((B * A) * Aᴴ) := by
        rw [Matrix.sub_mul]
        simp only [Matrix.mul_assoc]
    _ = Y * Aᴴ - Y * Aᴴ := by rw [hBA]
    _ = 0 := sub_self _

/-- Specialization of `decoupledHObjective_pinv_le` to `moorePenrose A` ($\mathbf{A}^\dagger$). -/
theorem decoupledHObjective_moorePenrose_le
    {m k n : Type*} [Fintype m] [Fintype k] [Fintype n] [DecidableEq n]
    (Y : Matrix m n ℂ) (A : Matrix k n ℂ) (H' : Matrix m k ℂ) :
    frobeniusNormSq (Y - (Y * moorePenrose A) * A) ≤ frobeniusNormSq (Y - H' * A) :=
  decoupledHObjective_pinv_le Y A (moorePenrose A) (isMoorePenrose_moorePenrose A) H'

/-- Block-diagonal projection operator $\mathcal{P}(\cdot)$ imposing the block structure of
Eq. (12) (`manuscript.tex:189`) onto matrices in $\mathbb{C}^{M \times M N L_p}$
(`manuscript.tex:287–289, 304`). -/
@[expose] def blockDiagProj {M N L_p : ℕ}
    (X : Matrix (Fin M) (Fin M × Fin N × Fin L_p) ℂ) :
    Matrix (Fin M) (Fin M × Fin N × Fin L_p) ℂ :=
  channelMatrix (fun m n ℓ ↦ X m (m, n, ℓ))

@[simp]
theorem blockDiagProj_apply {M N L_p : ℕ}
    (X : Matrix (Fin M) (Fin M × Fin N × Fin L_p) ℂ)
    (m m' : Fin M) (n : Fin N) (ℓ : Fin L_p) :
    blockDiagProj X m (m', n, ℓ) = if m = m' then X m (m', n, ℓ) else 0 := by
  unfold blockDiagProj
  simp only [channelMatrix_apply]
  split_ifs with hm
  · subst hm; rfl
  · rfl

theorem blockDiagProj_channelMatrix {M N L_p : ℕ}
    (h : Fin M → Fin N → Fin L_p → ℂ) :
    blockDiagProj (channelMatrix h) = channelMatrix h := by
  ext m ⟨m', n, ℓ⟩
  by_cases hm : m = m'
  · subst hm; simp
  · simp [hm]

theorem blockDiagProj_idem {M N L_p : ℕ}
    (X : Matrix (Fin M) (Fin M × Fin N × Fin L_p) ℂ) :
    blockDiagProj (blockDiagProj X) = blockDiagProj X := by
  unfold blockDiagProj
  exact blockDiagProj_channelMatrix _

/-- `blockDiagProj` is the orthogonal projection in Frobenius norm onto the subspace of
Eq. (12)-structured (`channelMatrix`) matrices. -/
theorem frobeniusNormSq_sub_blockDiagProj_le {M N L_p : ℕ}
    (X : Matrix (Fin M) (Fin M × Fin N × Fin L_p) ℂ)
    (h : Fin M → Fin N → Fin L_p → ℂ) :
    frobeniusNormSq (X - blockDiagProj X) ≤ frobeniusNormSq (X - channelMatrix h) := by
  unfold frobeniusNormSq
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun m' _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun ℓ _ ↦ ?_
  by_cases hm : m = m'
  · subst hm
    simp [blockDiagProj_apply, channelMatrix_apply]
  · simp [blockDiagProj_apply, channelMatrix_apply, hm]

/-- The $m$-th RX antenna row-block $\mathbf{A}_m \in \mathbb{C}^{N L_p \times T}$ of
$\mathbf{A} \in \mathbb{C}^{M N L_p \times T}$. -/
@[expose] def rowBlock {M N L_p T : ℕ}
    (A : Matrix (Fin M × Fin N × Fin L_p) (Fin T) ℂ) (m : Fin M) :
    Matrix (Fin N × Fin L_p) (Fin T) ℂ :=
  Matrix.of fun ⟨n, ℓ⟩ t ↦ A (m, n, ℓ) t

@[simp]
theorem rowBlock_apply {M N L_p T : ℕ}
    (A : Matrix (Fin M × Fin N × Fin L_p) (Fin T) ℂ) (m : Fin M)
    (n : Fin N) (ℓ : Fin L_p) (t : Fin T) :
    rowBlock A m (n, ℓ) t = A (m, n, ℓ) t :=
  rfl

/-- Exact row-wise decomposition of the $\mathcal{OP}_2$ objective under the block-diagonal
constraint $\mathbf{H} = \mathrm{channelMatrix}(h)$ (`manuscript.tex:280–283`):
$\Vert \mathbf{Y} - \mathbf{H}\mathbf{A} \Vert_{\mathrm{F}}^2 = \sum_{m}
\Vert \mathbf{y}_m^{\mathrm{T}} - \mathbf{h}_m^{\mathrm{T}} \mathbf{A}_m \Vert_{\mathrm{F}}^2$. -/
theorem op2Objective_eq_sum_rows {M N L_p T : ℕ}
    (Y : Matrix (Fin M) (Fin T) ℂ)
    (A : Matrix (Fin M × Fin N × Fin L_p) (Fin T) ℂ)
    (h : Fin M → Fin N → Fin L_p → ℂ) :
    frobeniusNormSq (Y - channelMatrix h * A) =
      ∑ m : Fin M, frobeniusNormSq
        (Matrix.replicateRow (Fin 1) (Y m) -
          Matrix.replicateRow (Fin 1) (channelVector h m) * rowBlock A m) := by
  unfold frobeniusNormSq
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  symm
  rw [Fin.sum_univ_one]
  symm
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  simp only [Matrix.sub_apply, Matrix.replicateRow_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    channelMatrix_apply, channelVector_apply, rowBlock_apply]
  congr 1
  rw [Finset.sum_eq_single m]
  · simp
  · intro m' _ hm'
    simp [Ne.symm hm']
  · intro hm
    exact absurd (Finset.mem_univ m) hm

/-- Exact row-wise Moore–Penrose optimality for the constrained problem $\mathcal{OP}_2$
(`manuscript.tex:280–283`): setting each row block $\mathbf{h}_m^{\mathrm{T}} =
\mathbf{y}_m^{\mathrm{T}} \mathbf{A}_m^\dagger$ yields a global minimizer of
$\Vert \mathbf{Y} - \mathbf{H}\mathbf{A} \Vert_{\mathrm{F}}^2$ over all block-diagonal
matrices $\mathbf{H} = \mathrm{channelMatrix}(h')$. -/
theorem op2_constrained_pinv_le {M N L_p T : ℕ}
    (Y : Matrix (Fin M) (Fin T) ℂ)
    (A : Matrix (Fin M × Fin N × Fin L_p) (Fin T) ℂ)
    (h' : Fin M → Fin N → Fin L_p → ℂ) :
    let hOpt : Fin M → Fin N → Fin L_p → ℂ := fun m n ℓ ↦
      (Matrix.replicateRow (Fin 1) (Y m) * moorePenrose (rowBlock A m)) 0 (n, ℓ)
    frobeniusNormSq (Y - channelMatrix hOpt * A) ≤
      frobeniusNormSq (Y - channelMatrix h' * A) := by
  intro hOpt
  rw [op2Objective_eq_sum_rows, op2Objective_eq_sum_rows]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hrow : Matrix.replicateRow (Fin 1) (channelVector hOpt m) =
      Matrix.replicateRow (Fin 1) (Y m) * moorePenrose (rowBlock A m) := by
    ext _ ⟨n, ℓ⟩
    rfl
  rw [hrow]
  exact decoupledHObjective_moorePenrose_le (Matrix.replicateRow (Fin 1) (Y m)) (rowBlock A m)
    (Matrix.replicateRow (Fin 1) (channelVector h' m))

/-- When the row blocks $\mathbf{A}_m$ are mutually row-orthogonal
($\mathbf{A}_m \mathbf{A}_{m'}^{\mathrm{H}} = \mathbf{0}$ for $m \neq m'$), projecting the
unconstrained Moore–Penrose solution $\mathcal{P}(\mathbf{Y}\mathbf{B})$ solves the
constrained problem $\mathcal{OP}_2$ (`manuscript.tex:286–289, 304`). -/
theorem op2_proj_pinv_le_of_blockOrthogonal {M N L_p T : ℕ}
    (Y : Matrix (Fin M) (Fin T) ℂ)
    (A : Matrix (Fin M × Fin N × Fin L_p) (Fin T) ℂ)
    (B : Matrix (Fin T) (Fin M × Fin N × Fin L_p) ℂ) (hB : IsMoorePenrose A B)
    (horth : ∀ m m' : Fin M, m ≠ m' → rowBlock A m * (rowBlock A m')ᴴ = 0)
    (h' : Fin M → Fin N → Fin L_p → ℂ) :
    frobeniusNormSq (Y - blockDiagProj (Y * B) * A) ≤
      frobeniusNormSq (Y - channelMatrix h' * A) := by
  unfold blockDiagProj
  rw [op2Objective_eq_sum_rows, op2Objective_eq_sum_rows]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  refine decoupledHObjective_le_of_normal_eq (Matrix.replicateRow (Fin 1) (Y m)) (rowBlock A m)
    (Matrix.replicateRow (Fin 1) (channelVector (fun m₀ n ℓ ↦ (Y * B) m₀ (m₀, n, ℓ)) m)) ?_
    (Matrix.replicateRow (Fin 1) (channelVector h' m))
  have hBA : (B * A) * Aᴴ = Aᴴ := by
    calc (B * A) * Aᴴ
        = (B * A)ᴴ * Aᴴ := by rw [hB.herm_pinv_mul]
      _ = (A * (B * A))ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (A * B * A)ᴴ := by rw [Matrix.mul_assoc]
      _ = Aᴴ := by rw [hB.mul_pinv_mul]
  let X : Matrix (Fin M) (Fin M × Fin N × Fin L_p) ℂ := Y * B
  have hunconst : Y * Aᴴ = (X * A) * Aᴴ := by
    calc Y * Aᴴ
        = Y * ((B * A) * Aᴴ) := by rw [hBA]
      _ = (X * A) * Aᴴ := by simp only [X, Matrix.mul_assoc]
  ext u ⟨n, ℓ⟩
  have hcol := congr_fun (congr_fun hunconst m) (m, n, ℓ)
  have hrhs_unconst :
      ((X * A) * Aᴴ) m (m, n, ℓ) =
        ∑ m' : Fin M, ∑ n' : Fin N, ∑ ℓ' : Fin L_p,
          X m (m', n', ℓ') * (rowBlock A m' * (rowBlock A m)ᴴ) (n', ℓ') (n, ℓ) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, rowBlock_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [hrhs_unconst] at hcol
  have hrhs_diag :
      (∑ m' : Fin M, ∑ n' : Fin N, ∑ ℓ' : Fin L_p,
        X m (m', n', ℓ') * (rowBlock A m' * (rowBlock A m)ᴴ) (n', ℓ') (n, ℓ)) =
      ∑ n' : Fin N, ∑ ℓ' : Fin L_p,
        X m (m, n', ℓ') * (rowBlock A m * (rowBlock A m)ᴴ) (n', ℓ') (n, ℓ) := by
    refine Finset.sum_eq_single m (fun m' _ hm' ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ m) hm)
    simp only [horth m' m hm', Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
  rw [hrhs_diag] at hcol
  have hlhs_row :
      (Matrix.replicateRow (Fin 1) (Y m) * (rowBlock A m)ᴴ) u (n, ℓ) =
        (Y * Aᴴ) m (m, n, ℓ) := by
    simp [Matrix.mul_apply, rowBlock_apply]
  have hrhs_row :
      ((Matrix.replicateRow (Fin 1) (channelVector (fun m₀ n ℓ ↦ X m₀ (m₀, n, ℓ)) m) *
          rowBlock A m) * (rowBlock A m)ᴴ) u (n, ℓ) =
        ∑ n' : Fin N, ∑ ℓ' : Fin L_p,
          X m (m, n', ℓ') * (rowBlock A m * (rowBlock A m)ᴴ) (n', ℓ') (n, ℓ) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.replicateRow_apply,
      channelVector_apply]
  rw [Matrix.sub_mul, Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero, hlhs_row]
  exact hcol.trans (by simpa [X] using hrhs_row.symm)

end Papers.arxiv_2310_14745
