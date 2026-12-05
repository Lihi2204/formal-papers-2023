module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Tzounas, Gabriela Hug, "Unified
   Numerical Stability and Accuracy Analysis of the Partitioned-Solution Approach",
   arXiv:2304.05955, https://arxiv.org/abs/2304.05955. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2304_05955.DAEPencils

/-!
# Heun Predictor-Corrector Method and Matrix Pencils

This module formalizes the partitioned-solution analysis of Heun's predictor-corrector method
from Sections III, IV-B, IV-C, and Appendix A (`sec:psa`, `sec:adams:sssa`, `sec:dense`,
`sec:proof:mem`) of Tzounas and Hug, *Unified Numerical Stability and Accuracy Analysis of the
Partitioned-Solution Approach* (`arXiv:2304.05955`).

## Main declarations

- `heunPredictor`, `heunCorrectorStep`, `heunCorrectorIter`, and
  `heunCorrectorIter_eq_of_isDAEEquilibrium`: nonlinear Heun predictor-corrector iteration and
  its equilibrium fixed-point property.
- `heunPolyMatrix`, `linHeunPredictor`, `linHeunCorrectorStep`, `linHeunIterate`,
  `linHeunIterate_succ_eq`, and `linHeunBlockStep_iff`: matrix polynomial
  $C_r = \sum_{j=0}^r (\frac{h}{2} f_x)^j$, inductive closed-form expression for the $r$-th
  linearized corrector iterate, and block-matrix recurrence.
- `heunExtrapSparsePencil`, `heunExtrapDensePencil`, `linHeunBlockStep_extrap_iff`,
  `heunExtrapSparsePencil_mulVec_eq_zero_iff`, and `det_heunExtrapSparsePencil_eq`: sparse and
  dense matrix pencils under extrapolation ($\tilde{y}_{\mathrm{int}} = \tilde{y}_n$), their
  bridge from `linHeunBlockStep_iff`, and their Schur-complement equivalences.
- `heunPerfectSparsePencil`, `heunPerfectDensePencil`, `linHeunBlockStep_perfect_iff`,
  `heunPerfectDensePencil_eq_extrap_add`, `heunPerfectSparsePencil_mulVec_eq_zero_iff`, and
  `det_heunPerfectSparsePencil_eq`: sparse and dense matrix pencils under perfect interfacing
  ($\tilde{y}_{\mathrm{int}} = \tilde{y}_{n+1}$), their bridge from `linHeunBlockStep_iff`, and
  their Schur-complement equivalences.
- `zToS`, `exp_zToS_mul`, and `re_zToS_lt_zero_iff`: discrete-to-continuous eigenvalue mapping
  $\hat{s} = \log(z)/h$ and stability correspondence $\|z\| < 1 \iff \mathrm{Re}(\hat{s}) < 0$.

## Source correspondence

- `psastab.tex`, Section III (`sec:psa`, `sec:predcorr`, `sec:if`)
- `psastab.tex`, Section IV-B (`sec:adams:sssa`, `eq:mem`, `eq:mem:pred:lin`--`eq:mem:cr`,
  `eq:mem:pencil:ext`, `eq:z2s`, `eq:mem:pencil:rig`)
- `psastab.tex`, Section IV-C (`sec:dense`, `eq:mem:pencil:dense:ext`, `eq:mem:pencil:dense:rig`)
- `psastab.tex`, Appendix A (`sec:proof:mem`, `eq:mem:corr:lin`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_05955

open Matrix

-- ### Nonlinear Heun Predictor-Corrector Iteration and Equilibrium Fixed Point

/-- Explicit Forward-Euler predictor $\xi^{(0)}_{n+1} = x_n + h f(x_n, y_n)$ of Heun's method. -/
@[expose] def heunPredictor {R X Y : Type*} [Add X] [SMul R X]
    (f : X → Y → X) (h : R) (x_n : X) (y_n : Y) : X :=
  x_n + h • f x_n y_n

/-- Unfolding equation for `heunPredictor`. -/
lemma heunPredictor_def {R X Y : Type*} [Add X] [SMul R X]
    (f : X → Y → X) (h : R) (x_n : X) (y_n : Y) :
    heunPredictor f h x_n y_n = x_n + h • f x_n y_n := rfl

/-- Single trapezoidal corrector refinement
$\xi^{(i)}_{n+1} = x_n + \tfrac{h}{2} f(x_n, y_n) + \tfrac{h}{2} f(\xi^{(i-1)}_{n+1},
y_{\mathrm{int}})$ of Heun's method. -/
@[expose] def heunCorrectorStep {R X Y : Type*} [Add X] [SMul R X] [Div R] [OfNat R 2]
    (f : X → Y → X) (h : R) (x_n : X) (y_n yInt : Y) (xiPrev : X) : X :=
  x_n + (h / 2) • f x_n y_n + (h / 2) • f xiPrev yInt

/-- Unfolding equation for `heunCorrectorStep`. -/
lemma heunCorrectorStep_def {R X Y : Type*} [Add X] [SMul R X] [Div R] [OfNat R 2]
    (f : X → Y → X) (h : R) (x_n : X) (y_n yInt : Y) (xiPrev : X) :
    heunCorrectorStep f h x_n y_n yInt xiPrev =
      x_n + (h / 2) • f x_n y_n + (h / 2) • f xiPrev yInt := rfl

/-- The $r$-th iterate $\xi^{(r)}_{n+1}$ of Heun's predictor-corrector scheme ($r = 0$ returns the
Forward-Euler predictor; $r \ge 1$ applies $r$ corrector iterations with interface value
$y_{\mathrm{int}}$). -/
@[expose] def heunCorrectorIter {R X Y : Type*} [Add X] [SMul R X] [Div R] [OfNat R 2]
    (f : X → Y → X) (h : R) (x_n : X) (y_n yInt : Y) : ℕ → X
  | 0 => heunPredictor f h x_n y_n
  | r + 1 => x_n + (h / 2) • f x_n y_n + (h / 2) • f (heunCorrectorIter f h x_n y_n yInt r) yInt

/-- At $r = 0$, `heunCorrectorIter` equals `heunPredictor`. -/
@[simp]
theorem heunCorrectorIter_zero {R X Y : Type*} [Add X] [SMul R X] [Div R] [OfNat R 2]
    (f : X → Y → X) (h : R) (x_n : X) (y_n yInt : Y) :
    heunCorrectorIter f h x_n y_n yInt 0 = heunPredictor f h x_n y_n := rfl

/-- Step recurrence for `heunCorrectorIter`. -/
@[simp]
theorem heunCorrectorIter_succ {R X Y : Type*} [Add X] [SMul R X] [Div R] [OfNat R 2]
    (f : X → Y → X) (h : R) (x_n : X) (y_n yInt : Y) (r : ℕ) :
    heunCorrectorIter f h x_n y_n yInt (r + 1) =
      x_n + (h / 2) • f x_n y_n + (h / 2) • f (heunCorrectorIter f h x_n y_n yInt r) yInt := rfl

/-- Equilibrium fixed-point property: if $(x_0, y_0)$ is a DAE equilibrium ($f(x_0, y_0) = 0$ and
$g(x_0, y_0) = 0$), then $(x_0, y_0)$ is a fixed point of Heun's predictor-corrector scheme for
every number of corrector steps $r \in \mathbb{N}$. -/
theorem heunCorrectorIter_eq_of_isDAEEquilibrium {R X Y : Type*}
    [AddCommMonoid X] [Semiring R] [Module R X] [Div R] [OfNat R 2]
    [AddCommMonoid Y] [Module R Y]
    {f : X → Y → X} {g : X → Y → Y} {x₀ : X} {y₀ : Y}
    (heq : IsDAEEquilibrium f g x₀ y₀) (h : R) (r : ℕ) :
    heunCorrectorIter f h x₀ y₀ y₀ r = x₀ ∧ h • g x₀ y₀ = 0 := by
  refine ⟨?_, by simp [heq.2]⟩
  induction r with
  | zero =>
    simp [heunPredictor_def, heq.1]
  | succ r ih =>
    simp [ih, heq.1]

-- ### Matrix Polynomial C_r and Inductive Linearization (Appendix A)

/-- Matrix polynomial $C_r = \sum_{j=0}^{r} (\alpha f_x)^j$ where $\alpha = h/2$. -/
@[expose] def heunPolyMatrix {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (r : ℕ) : Matrix m m R :=
  ∑ j ∈ Finset.range (r + 1), (halfH • fx) ^ j

/-- Unfolding equation for `heunPolyMatrix`. -/
lemma heunPolyMatrix_def {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (r : ℕ) :
    heunPolyMatrix halfH fx r = ∑ j ∈ Finset.range (r + 1), (halfH • fx) ^ j := rfl

/-- Base value $C_0 = I$. -/
@[simp]
theorem heunPolyMatrix_zero {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (halfH : R) (fx : Matrix m m R) :
    heunPolyMatrix halfH fx 0 = 1 := by
  simp [heunPolyMatrix_def]

/-- Left recurrence $C_{r+1} = I + \alpha f_x C_r$. -/
theorem heunPolyMatrix_succ_left {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (r : ℕ) :
    heunPolyMatrix halfH fx (r + 1) = 1 + halfH • (fx * heunPolyMatrix halfH fx r) := by
  rw [heunPolyMatrix_def, heunPolyMatrix_def, Finset.sum_range_succ', pow_zero, add_comm]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ', Matrix.smul_mul]

/-- Right recurrence $C_{r+1} = I + \alpha C_r f_x$ (`psastab.tex`, Appendix A). -/
theorem heunPolyMatrix_succ_right {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (r : ℕ) :
    heunPolyMatrix halfH fx (r + 1) = 1 + halfH • (heunPolyMatrix halfH fx r * fx) := by
  rw [heunPolyMatrix_def, heunPolyMatrix_def, Finset.sum_range_succ', pow_zero, add_comm]
  congr 1
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ, Matrix.mul_smul]

/-- Linearized Heun predictor $\tilde{\xi}^{(0)}_{n+1} = \tilde{x}_n + h (f_x \tilde{x}_n +
f_y \tilde{y}_n)$. -/
@[expose] def linHeunPredictor {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    (h : R) (fx : Matrix m m R) (fy : Matrix m n R) (dx : m → R) (dy : n → R) : m → R :=
  dx + h • (fx *ᵥ dx + fy *ᵥ dy)

/-- Unfolding equation for `linHeunPredictor`. -/
lemma linHeunPredictor_def {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    (h : R) (fx : Matrix m m R) (fy : Matrix m n R) (dx : m → R) (dy : n → R) :
    linHeunPredictor h fx fy dx dy = dx + h • (fx *ᵥ dx + fy *ᵥ dy) := rfl

/-- Linearized Heun corrector step
$\tilde{\xi}^{(i)}_{n+1} = \tilde{x}_n + \frac{h}{2} (f_x \tilde{x}_n +
f_x \tilde{\xi}^{(i-1)}_{n+1} + f_y (\tilde{y}_n + \tilde{y}_{\mathrm{int}}))$. -/
@[expose] def linHeunCorrectorStep {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (dx : m → R) (dy dyInt : n → R) (xi : m → R) : m → R :=
  dx + halfH • (fx *ᵥ dx + fx *ᵥ xi + fy *ᵥ (dy + dyInt))

/-- Unfolding equation for `linHeunCorrectorStep`. -/
lemma linHeunCorrectorStep_def {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (dx : m → R) (dy dyInt : n → R) (xi : m → R) :
    linHeunCorrectorStep halfH fx fy dx dy dyInt xi =
      dx + halfH • (fx *ᵥ dx + fx *ᵥ xi + fy *ᵥ (dy + dyInt)) := rfl

/-- Recursive $r$-th linearized Heun predictor-corrector state iterate
$\tilde{\xi}^{(r)}_{n+1}$. -/
@[expose] def linHeunIterate {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    (h halfH : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (dx : m → R) (dy dyInt : n → R) : ℕ → (m → R)
  | 0 => linHeunPredictor h fx fy dx dy
  | r + 1 =>
    linHeunCorrectorStep halfH fx fy dx dy dyInt (linHeunIterate h halfH fx fy dx dy dyInt r)

/-- At $r = 0$, `linHeunIterate` equals `linHeunPredictor`. -/
@[simp]
theorem linHeunIterate_zero {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    (h halfH : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (dx : m → R) (dy dyInt : n → R) :
    linHeunIterate h halfH fx fy dx dy dyInt 0 = linHeunPredictor h fx fy dx dy := rfl

/-- Step recurrence for `linHeunIterate`. -/
@[simp]
theorem linHeunIterate_succ {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    (h halfH : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (dx : m → R) (dy dyInt : n → R) (r : ℕ) :
    linHeunIterate h halfH fx fy dx dy dyInt (r + 1) =
      linHeunCorrectorStep halfH fx fy dx dy dyInt
        (linHeunIterate h halfH fx fy dx dy dyInt r) := rfl

/-- Closed-form inductive formula (`eq:mem:corr:lin`, Appendix A) for the $(r + 1)$-th linearized
Heun corrector iterate when $h = 2 \alpha$ ($\alpha = h/2$):
$$\tilde{\xi}^{(r+1)}_{n+1} = (I + h C_{r+1} f_x)\tilde{x}_n +
  (h C_{r+1} - \alpha C_r) f_y \tilde{y}_n + \alpha C_r f_y \tilde{y}_{\mathrm{int}}.$$ -/
theorem linHeunIterate_succ_eq {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (dx : m → R) (dy dyInt : n → R) (r : ℕ) :
    linHeunIterate (2 * halfH) halfH fx fy dx dy dyInt (r + 1) =
      (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx)) *ᵥ dx +
        ((2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy) -
          halfH • (heunPolyMatrix halfH fx r * fy)) *ᵥ dy +
        (halfH • (heunPolyMatrix halfH fx r * fy)) *ᵥ dyInt := by
  induction r with
  | zero =>
    simp only [linHeunIterate_succ, linHeunIterate_zero, linHeunCorrectorStep_def,
      linHeunPredictor_def, heunPolyMatrix_zero, Matrix.one_mul, heunPolyMatrix_succ_right,
      Matrix.add_mul, Matrix.smul_mul]
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  | succ r ih =>
    rw [linHeunIterate_succ, linHeunCorrectorStep_def, ih]
    rw [heunPolyMatrix_succ_left halfH fx (r + 1), heunPolyMatrix_succ_left halfH fx r]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Block-matrix formulation (`eq:mem:predcor:lin`) of one linearized Heun predictor-corrector step
with $r + 1$ corrector iterations ($h = 2 \alpha$):
$$\begin{bmatrix} I & 0 \\ g_x & g_y \end{bmatrix} \begin{bmatrix} \tilde{x}_{n+1} \\
  \tilde{y}_{n+1} \end{bmatrix} =
  \begin{bmatrix} I + h C_{r+1} f_x & (h C_{r+1} - \alpha C_r) f_y \\ 0 & 0 \end{bmatrix}
  \begin{bmatrix} \tilde{x}_n \\ \tilde{y}_n \end{bmatrix} +
  \begin{bmatrix} \alpha C_r f_y \tilde{y}_{\mathrm{int}} \\ 0 \end{bmatrix}.$$ -/
theorem linHeunBlockStep_iff {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (r : ℕ) (dx dxNext : m → R) (dy dyNext dyInt : n → R) :
    (dxNext = linHeunIterate (2 * halfH) halfH fx fy dx dy dyInt (r + 1) ∧
      gx *ᵥ dxNext + gy *ᵥ dyNext = 0) ↔
      Matrix.fromBlocks 1 0 gx gy *ᵥ Sum.elim dxNext dyNext =
        Matrix.fromBlocks
            (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx))
            ((2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy) -
              halfH • (heunPolyMatrix halfH fx r * fy))
            0 0 *ᵥ Sum.elim dx dy +
          Sum.elim ((halfH • (heunPolyMatrix halfH fx r * fy)) *ᵥ dyInt) 0 := by
  rw [linHeunIterate_succ_eq]
  rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.one_mulVec, Matrix.zero_mulVec,
    add_zero]
  constructor
  · rintro ⟨hdx, halg⟩
    funext x
    cases x with
    | inl i =>
      simpa [add_assoc] using congrFun hdx i
    | inr j =>
      simpa using congrFun halg j
  · intro hblk
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · simpa [add_assoc] using congrFun hblk (Sum.inl i)
    · simpa using congrFun hblk (Sum.inr j)

-- ### Extrapolation and Perfect-Interfacing Pencils (Sections IV-B & IV-C)

/-- Sparse matrix pencil $P_{\mathrm{PC}}(z)$ (`eq:mem:pencil:ext`) for Heun's method ($r + 1$
corrector steps, $h = 2\alpha$) under extrapolation interfacing ($\tilde{y}_{\mathrm{int}} =
\tilde{y}_n$). -/
@[expose] def heunExtrapSparsePencil {m n R : Type*}
    [Fintype m] [DecidableEq m] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (r : ℕ) (z : R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  z • Matrix.fromBlocks 1 0 gx gy -
    Matrix.fromBlocks
      (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx))
      ((2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy))
      0 0

/-- Unfolding equation for `heunExtrapSparsePencil`. -/
lemma heunExtrapSparsePencil_def {m n R : Type*}
    [Fintype m] [DecidableEq m] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (r : ℕ) (z : R) :
    heunExtrapSparsePencil halfH fx fy gx gy r z =
      z • Matrix.fromBlocks 1 0 gx gy -
        Matrix.fromBlocks
          (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx))
          ((2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy))
          0 0 := rfl

/-- Dense matrix pencil $P_{\mathrm{PC,dense}}(z) = z I - (I + h C_{r+1} A_s)$
(`eq:mem:pencil:dense:ext`) for Heun's method under extrapolation interfacing. -/
@[expose] noncomputable def heunExtrapDensePencil {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (r : ℕ) (z : R) : Matrix m m R :=
  z • (1 : Matrix m m R) -
    (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * schurStateMatrix fx fy gx gy))

/-- Unfolding equation for `heunExtrapDensePencil`. -/
lemma heunExtrapDensePencil_def {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (r : ℕ) (z : R) :
    heunExtrapDensePencil halfH fx fy gx gy r z =
      z • (1 : Matrix m m R) -
        (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * schurStateMatrix fx fy gx gy)) :=
  rfl

/-- Linearized Heun step under extrapolation (`\tilde{y}_{\mathrm{int}} = \tilde{y}_n`):
bridging `linHeunBlockStep_iff` to the difference equation and sparse pencil
`heunExtrapSparsePencil` (`eq:mem:pencil:ext`). -/
theorem linHeunBlockStep_extrap_iff {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (r : ℕ) (dx dxNext : m → R) (dy dyNext : n → R) :
    (dxNext = linHeunIterate (2 * halfH) halfH fx fy dx dy dy (r + 1) ∧
      gx *ᵥ dxNext + gy *ᵥ dyNext = 0) ↔
      Matrix.fromBlocks 1 0 gx gy *ᵥ Sum.elim dxNext dyNext =
        Matrix.fromBlocks
            (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx))
            ((2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy))
            0 0 *ᵥ Sum.elim dx dy := by
  rw [linHeunBlockStep_iff, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec,
    Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero]
  have hsum :
      Sum.elim
          (((1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx)) *ᵥ fun x ↦ dx x) +
            ((2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy) -
              halfH • (heunPolyMatrix halfH fx r * fy)) *ᵥ fun x ↦ dy x)
          (0 : n → R) +
        Sum.elim ((halfH • (heunPolyMatrix halfH fx r * fy)) *ᵥ dy) (0 : n → R) =
      Sum.elim
        (((1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx)) *ᵥ fun x ↦ dx x) +
          ((2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy)) *ᵥ fun x ↦ dy x)
        (0 : n → R) := by
    ext row
    rcases row with i | j
    · simp only [Sum.elim_inl, Pi.add_apply, Matrix.sub_mulVec, Pi.sub_apply]
      abel
    · simp
  rw [hsum]

/-- Eigenmode specialization of `linHeunBlockStep_extrap_iff`: a geometric mode
`(dxNext, dyNext) = z • (dx, dy)` solves the linearized Heun extrapolation DAE step if and only
if `(dx, dy)` lies in the nullspace of `heunExtrapSparsePencil` (`eq:mem:pencil:ext`). -/
theorem linHeunBlockStep_extrap_eig_iff {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (r : ℕ) (z : R) (dx : m → R) (dy : n → R) :
    (z • dx = linHeunIterate (2 * halfH) halfH fx fy dx dy dy (r + 1) ∧
      gx *ᵥ (z • dx) + gy *ᵥ (z • dy) = 0) ↔
      heunExtrapSparsePencil halfH fx fy gx gy r z *ᵥ Sum.elim dx dy = 0 := by
  rw [linHeunBlockStep_extrap_iff, heunExtrapSparsePencil_def, Matrix.sub_mulVec,
    Matrix.smul_mulVec, sub_eq_zero]
  have hsum : Sum.elim (z • dx) (z • dy) = z • Sum.elim dx dy := by
    ext x
    cases x <;> rfl
  rw [hsum, Matrix.mulVec_smul]

/-- Nullspace equivalence between the sparse and dense Heun extrapolation pencils for $z$
invertible (`IsUnit z`) and $g_y$ invertible (`IsUnit gy.det`). -/
theorem heunExtrapSparsePencil_mulVec_eq_zero_iff {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    {halfH : R} {fx : Matrix m m R} {fy : Matrix m n R} {gx : Matrix n m R} {gy : Matrix n n R}
    (hgy : IsUnit gy.det) (r : ℕ) {z : R} (hz : IsUnit z) (vx : m → R) (vy : n → R) :
    heunExtrapSparsePencil halfH fx fy gx gy r z *ᵥ Sum.elim vx vy = 0 ↔
      heunExtrapDensePencil halfH fx fy gx gy r z *ᵥ vx = 0 ∧ vy = -((gy⁻¹ * gx) *ᵥ vx) := by
  have hblk :
      heunExtrapSparsePencil halfH fx fy gx gy r z =
        Matrix.fromBlocks
          (z • (1 : Matrix m m R) -
            (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx)))
          (-((2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy)))
          (z • gx) (z • gy) := by
    rw [heunExtrapSparsePencil_def]
    ext (i | i) (j | j) <;> simp
  rw [hblk, Matrix.fromBlocks_mulVec]
  have halg : (z • gx) *ᵥ vx + (z • gy) *ᵥ vy = 0 ↔ vy = -((gy⁻¹ * gx) *ᵥ vx) := by
    rcases hz with ⟨uz, rfl⟩
    constructor
    · intro h
      have h0 : (uz : R) • (gx *ᵥ vx + gy *ᵥ vy) = 0 := by
        simpa [Matrix.smul_mulVec, smul_add] using h
      have h1 : gx *ᵥ vx + gy *ᵥ vy = 0 := by
        have := congrArg ((uz⁻¹ : Rˣ).val • ·) h0
        simpa [smul_smul] using this
      have h2 : gy *ᵥ vy = -(gx *ᵥ vx) := eq_neg_of_add_eq_zero_right h1
      calc
        vy = (gy⁻¹ * gy) *ᵥ vy := by simp [Matrix.nonsing_inv_mul gy hgy]
        _ = gy⁻¹ *ᵥ (gy *ᵥ vy) := by rw [Matrix.mulVec_mulVec]
        _ = gy⁻¹ *ᵥ (-(gx *ᵥ vx)) := by rw [h2]
        _ = -((gy⁻¹ * gx) *ᵥ vx) := by rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    · intro hvy
      subst hvy
      rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_neg, smul_neg,
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv gy hgy, Matrix.one_mul,
        add_neg_cancel]
  have helim : ∀ (u : m → R) (v : n → R), Sum.elim u v = 0 ↔ u = 0 ∧ v = 0 := by
    intro u v
    constructor
    · intro h
      exact ⟨funext fun i ↦ by simpa using congrFun h (Sum.inl i),
        funext fun j ↦ by simpa using congrFun h (Sum.inr j)⟩
    · rintro ⟨rfl, rfl⟩
      funext x
      cases x <;> rfl
  rw [helim]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  rw [halg]
  constructor
  · rintro ⟨hdiff, hvy⟩
    refine ⟨?_, hvy⟩
    subst hvy
    rw [heunExtrapDensePencil_def, schurStateMatrix_def]
    simp only [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.neg_mul, Matrix.smul_mul,
      Matrix.mul_sub, smul_sub, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc] at hdiff ⊢
    linear_combination hdiff
  · rintro ⟨hdense, hvy⟩
    refine ⟨?_, hvy⟩
    subst hvy
    rw [heunExtrapDensePencil_def, schurStateMatrix_def] at hdense
    simp only [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.neg_mul, Matrix.smul_mul,
      Matrix.mul_sub, smul_sub, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc] at hdense ⊢
    linear_combination hdense

/-- Determinant identity relating the sparse and dense Heun extrapolation pencils
(`eq:mem:pencil:ext` and `eq:mem:pencil:dense:ext`): for invertible $g_y$ and arbitrary $z \in R$,
$\det P_{\mathrm{PC}}(z) = z^{|n|} \det(g_y) \cdot \det P_{\mathrm{PC,dense}}(z)$. -/
theorem det_heunExtrapSparsePencil_eq {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (hgy : IsUnit gy.det) (r : ℕ) (z : R) :
    (heunExtrapSparsePencil halfH fx fy gx gy r z).det =
      z ^ Fintype.card n * gy.det * (heunExtrapDensePencil halfH fx fy gx gy r z).det := by
  have hblk :
      heunExtrapSparsePencil halfH fx fy gx gy r z =
        Matrix.fromBlocks (1 : Matrix m m R) 0 0 (z • (1 : Matrix n n R)) *
          Matrix.fromBlocks
            (z • (1 : Matrix m m R) -
              (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx)))
            (-((2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy)))
            gx gy := by
    rw [heunExtrapSparsePencil_def, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, smul_mul_assoc]
    ext (i | i) (j | j) <;> simp
  have hright :
      (Matrix.fromBlocks
          (z • (1 : Matrix m m R) -
            (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx)))
          (-((2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy)))
          gx gy).det =
        gy.det * (heunExtrapDensePencil halfH fx fy gx gy r z).det := by
    let _ : Invertible gy.det := hgy.invertible
    let _ : Invertible gy := Matrix.invertibleOfDetInvertible gy
    rw [Matrix.det_fromBlocks₂₂]
    have hinv : ⅟gy = gy⁻¹ := by
      apply invOf_eq_right_inv
      exact Matrix.mul_nonsing_inv gy hgy
    have hschur :
        (z • (1 : Matrix m m R) -
            (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx))) -
          (-((2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy))) * ⅟gy * gx =
        heunExtrapDensePencil halfH fx fy gx gy r z := by
      rw [hinv, Matrix.mul_assoc, heunExtrapDensePencil_def, schurStateMatrix_def]
      simp only [Matrix.neg_mul, Matrix.smul_mul, sub_neg_eq_add, Matrix.mul_sub, smul_sub,
        Matrix.mul_assoc]
      abel
    rw [hschur]
  rw [hblk, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    Matrix.det_smul, Matrix.det_one, mul_one, hright, mul_assoc]

/-- Coupling matrix $M = \alpha C_r f_y g_y^{-1} g_x$ (`sec:dense`, `psastab.tex:1008`) appearing
in the dense pencil under perfect interfacing ($\alpha = h/2$). -/
@[expose] noncomputable def heunPerfectCouplingMatrix {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (r : ℕ) : Matrix m m R :=
  halfH • (heunPolyMatrix halfH fx r * fy * gy⁻¹ * gx)

/-- Unfolding equation for `heunPerfectCouplingMatrix`. -/
lemma heunPerfectCouplingMatrix_def {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (r : ℕ) :
    heunPerfectCouplingMatrix halfH fx fy gx gy r =
      halfH • (heunPolyMatrix halfH fx r * fy * gy⁻¹ * gx) := rfl

/-- Sparse matrix pencil $\bar{P}_{\mathrm{PC}}(z)$ (`eq:mem:pencil:rig`) for Heun's method
($r + 1$ corrector steps, $h = 2\alpha$) under perfect interfacing
($\tilde{y}_{\mathrm{int}} = \tilde{y}_{n+1}$). -/
@[expose] def heunPerfectSparsePencil {m n R : Type*}
    [Fintype m] [DecidableEq m] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (r : ℕ) (z : R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  z • Matrix.fromBlocks 1 (-(halfH • (heunPolyMatrix halfH fx r * fy))) gx gy -
    Matrix.fromBlocks
      (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx))
      ((2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy) -
        halfH • (heunPolyMatrix halfH fx r * fy))
      0 0

/-- Unfolding equation for `heunPerfectSparsePencil`. -/
lemma heunPerfectSparsePencil_def {m n R : Type*}
    [Fintype m] [DecidableEq m] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (r : ℕ) (z : R) :
    heunPerfectSparsePencil halfH fx fy gx gy r z =
      z • Matrix.fromBlocks 1 (-(halfH • (heunPolyMatrix halfH fx r * fy))) gx gy -
        Matrix.fromBlocks
          (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx))
          ((2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy) -
            halfH • (heunPolyMatrix halfH fx r * fy))
          0 0 := rfl

/-- Dense matrix pencil $\bar{P}_{\mathrm{PC,dense}}(z) = z (I + M) - (I + h C_{r+1} A_s + M)$
(`eq:mem:pencil:dense:rig`) for Heun's method under perfect interfacing. -/
@[expose] noncomputable def heunPerfectDensePencil {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (r : ℕ) (z : R) : Matrix m m R :=
  z • (1 + heunPerfectCouplingMatrix halfH fx fy gx gy r) -
    (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * schurStateMatrix fx fy gx gy) +
      heunPerfectCouplingMatrix halfH fx fy gx gy r)

/-- Unfolding equation for `heunPerfectDensePencil`. -/
lemma heunPerfectDensePencil_def {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (r : ℕ) (z : R) :
    heunPerfectDensePencil halfH fx fy gx gy r z =
      z • (1 + heunPerfectCouplingMatrix halfH fx fy gx gy r) -
        (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * schurStateMatrix fx fy gx gy) +
          heunPerfectCouplingMatrix halfH fx fy gx gy r) := rfl

/-- Linearized Heun step under perfect interfacing (`\tilde{y}_{\mathrm{int}} = \tilde{y}_{n+1}`):
bridging `linHeunBlockStep_iff` to the difference equation and sparse pencil
`heunPerfectSparsePencil` (`eq:mem:pencil:rig`). -/
theorem linHeunBlockStep_perfect_iff {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (r : ℕ) (dx dxNext : m → R) (dy dyNext : n → R) :
    (dxNext = linHeunIterate (2 * halfH) halfH fx fy dx dy dyNext (r + 1) ∧
      gx *ᵥ dxNext + gy *ᵥ dyNext = 0) ↔
      Matrix.fromBlocks 1 (-(halfH • (heunPolyMatrix halfH fx r * fy))) gx gy *ᵥ
          Sum.elim dxNext dyNext =
        Matrix.fromBlocks
            (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx))
            ((2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy) -
              halfH • (heunPolyMatrix halfH fx r * fy))
            0 0 *ᵥ Sum.elim dx dy := by
  rw [linHeunBlockStep_iff, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec,
    Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero,
    Matrix.neg_mulVec]
  have hlhs :
      Sum.elim
          ((1 : Matrix m m R) *ᵥ (fun x ↦ dxNext x) +
            -((halfH • (heunPolyMatrix halfH fx r * fy)) *ᵥ fun x ↦ dyNext x))
          (gx *ᵥ (fun x ↦ dxNext x) + gy *ᵥ fun x ↦ dyNext x) =
        Sum.elim ((1 : Matrix m m R) *ᵥ (fun x ↦ dxNext x))
            (gx *ᵥ (fun x ↦ dxNext x) + gy *ᵥ fun x ↦ dyNext x) -
          Sum.elim ((halfH • (heunPolyMatrix halfH fx r * fy)) *ᵥ fun x ↦ dyNext x)
            (0 : n → R) := by
    ext row
    rcases row with i | j
    · simp only [Sum.elim_inl, Pi.sub_apply, sub_eq_add_neg, Matrix.smul_mulVec]
      rfl
    · simp only [Sum.elim_inr, Pi.sub_apply, Pi.zero_apply, sub_zero]
  rw [hlhs, sub_eq_iff_eq_add]

/-- Eigenmode specialization of `linHeunBlockStep_perfect_iff`: a geometric mode
`(dxNext, dyNext) = z • (dx, dy)` solves the linearized Heun perfect-interfacing DAE step if and
only if `(dx, dy)` lies in the nullspace of `heunPerfectSparsePencil` (`eq:mem:pencil:rig`). -/
theorem linHeunBlockStep_perfect_eig_iff {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (r : ℕ) (z : R) (dx : m → R) (dy : n → R) :
    (z • dx = linHeunIterate (2 * halfH) halfH fx fy dx dy (z • dy) (r + 1) ∧
      gx *ᵥ (z • dx) + gy *ᵥ (z • dy) = 0) ↔
      heunPerfectSparsePencil halfH fx fy gx gy r z *ᵥ Sum.elim dx dy = 0 := by
  rw [linHeunBlockStep_perfect_iff, heunPerfectSparsePencil_def, Matrix.sub_mulVec,
    Matrix.smul_mulVec, sub_eq_zero]
  have hsum : Sum.elim (z • dx) (z • dy) = z • Sum.elim dx dy := by
    ext x
    cases x <;> rfl
  rw [hsum, Matrix.mulVec_smul]

/-- Exact interface-error decomposition comparing perfect interfacing and extrapolation:
$\bar{P}_{\mathrm{PC,dense}}(z) = P_{\mathrm{PC,dense}}(z) + (z - 1) M$. -/
theorem heunPerfectDensePencil_eq_extrap_add {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (r : ℕ) (z : R) :
    heunPerfectDensePencil halfH fx fy gx gy r z =
      heunExtrapDensePencil halfH fx fy gx gy r z +
        (z - 1) • heunPerfectCouplingMatrix halfH fx fy gx gy r := by
  rw [heunPerfectDensePencil_def, heunExtrapDensePencil_def, smul_add, sub_smul, one_smul]
  abel

/-- Nullspace equivalence between the sparse and dense Heun perfect-interfacing pencils for
invertible $z$ and $g_y$. -/
theorem heunPerfectSparsePencil_mulVec_eq_zero_iff {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    {halfH : R} {fx : Matrix m m R} {fy : Matrix m n R} {gx : Matrix n m R} {gy : Matrix n n R}
    (hgy : IsUnit gy.det) (r : ℕ) {z : R} (hz : IsUnit z) (vx : m → R) (vy : n → R) :
    heunPerfectSparsePencil halfH fx fy gx gy r z *ᵥ Sum.elim vx vy = 0 ↔
      heunPerfectDensePencil halfH fx fy gx gy r z *ᵥ vx = 0 ∧ vy = -((gy⁻¹ * gx) *ᵥ vx) := by
  have hblk :
      heunPerfectSparsePencil halfH fx fy gx gy r z =
        Matrix.fromBlocks
          (z • (1 : Matrix m m R) -
            (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx)))
          (-(z • (halfH • (heunPolyMatrix halfH fx r * fy))) -
            ((2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy) -
              halfH • (heunPolyMatrix halfH fx r * fy)))
          (z • gx) (z • gy) := by
    rw [heunPerfectSparsePencil_def]
    ext (i | i) (j | j) <;> simp
  rw [hblk, Matrix.fromBlocks_mulVec]
  have halg : (z • gx) *ᵥ vx + (z • gy) *ᵥ vy = 0 ↔ vy = -((gy⁻¹ * gx) *ᵥ vx) := by
    rcases hz with ⟨uz, rfl⟩
    constructor
    · intro h
      have h0 : (uz : R) • (gx *ᵥ vx + gy *ᵥ vy) = 0 := by
        simpa [Matrix.smul_mulVec, smul_add] using h
      have h1 : gx *ᵥ vx + gy *ᵥ vy = 0 := by
        have := congrArg ((uz⁻¹ : Rˣ).val • ·) h0
        simpa [smul_smul] using this
      have h2 : gy *ᵥ vy = -(gx *ᵥ vx) := eq_neg_of_add_eq_zero_right h1
      calc
        vy = (gy⁻¹ * gy) *ᵥ vy := by simp [Matrix.nonsing_inv_mul gy hgy]
        _ = gy⁻¹ *ᵥ (gy *ᵥ vy) := by rw [Matrix.mulVec_mulVec]
        _ = gy⁻¹ *ᵥ (-(gx *ᵥ vx)) := by rw [h2]
        _ = -((gy⁻¹ * gx) *ᵥ vx) := by rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    · intro hvy
      subst hvy
      rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_neg, smul_neg,
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv gy hgy, Matrix.one_mul,
        add_neg_cancel]
  have helim : ∀ (u : m → R) (v : n → R), Sum.elim u v = 0 ↔ u = 0 ∧ v = 0 := by
    intro u v
    constructor
    · intro h
      exact ⟨funext fun i ↦ by simpa using congrFun h (Sum.inl i),
        funext fun j ↦ by simpa using congrFun h (Sum.inr j)⟩
    · rintro ⟨rfl, rfl⟩
      funext x
      cases x <;> rfl
  rw [helim]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  rw [halg]
  constructor
  · rintro ⟨hdiff, hvy⟩
    refine ⟨?_, hvy⟩
    subst hvy
    rw [heunPerfectDensePencil_def, heunPerfectCouplingMatrix_def, schurStateMatrix_def]
    simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.smul_mul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mul_sub,
      smul_sub, smul_add, Matrix.mulVec_mulVec, Matrix.mul_assoc] at hdiff ⊢
    linear_combination hdiff
  · rintro ⟨hdense, hvy⟩
    refine ⟨?_, hvy⟩
    subst hvy
    rw [heunPerfectDensePencil_def, heunPerfectCouplingMatrix_def, schurStateMatrix_def] at hdense
    simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.smul_mul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mul_sub,
      smul_sub, smul_add, Matrix.mulVec_mulVec, Matrix.mul_assoc] at hdense ⊢
    linear_combination hdense

/-- Determinant identity relating the sparse and dense Heun perfect-interfacing pencils
(`eq:mem:pencil:rig` and `eq:mem:pencil:dense:rig`): for invertible $g_y$ and arbitrary $z \in R$,
$\det \bar{P}_{\mathrm{PC}}(z) = z^{|n|} \det(g_y) \cdot \det \bar{P}_{\mathrm{PC,dense}}(z)$. -/
theorem det_heunPerfectSparsePencil_eq {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (hgy : IsUnit gy.det) (r : ℕ) (z : R) :
    (heunPerfectSparsePencil halfH fx fy gx gy r z).det =
      z ^ Fintype.card n * gy.det * (heunPerfectDensePencil halfH fx fy gx gy r z).det := by
  have hblk :
      heunPerfectSparsePencil halfH fx fy gx gy r z =
        Matrix.fromBlocks (1 : Matrix m m R) 0 0 (z • (1 : Matrix n n R)) *
          Matrix.fromBlocks
            (z • (1 : Matrix m m R) -
              (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx)))
            (-(z • (halfH • (heunPolyMatrix halfH fx r * fy))) -
              ((2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy) -
                halfH • (heunPolyMatrix halfH fx r * fy)))
            gx gy := by
    rw [heunPerfectSparsePencil_def, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, smul_mul_assoc]
    ext (i | i) (j | j) <;> simp
  have hright :
      (Matrix.fromBlocks
          (z • (1 : Matrix m m R) -
            (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx)))
          (-(z • (halfH • (heunPolyMatrix halfH fx r * fy))) -
            ((2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy) -
              halfH • (heunPolyMatrix halfH fx r * fy)))
          gx gy).det =
        gy.det * (heunPerfectDensePencil halfH fx fy gx gy r z).det := by
    let _ : Invertible gy.det := hgy.invertible
    let _ : Invertible gy := Matrix.invertibleOfDetInvertible gy
    rw [Matrix.det_fromBlocks₂₂]
    have hinv : ⅟gy = gy⁻¹ := by
      apply invOf_eq_right_inv
      exact Matrix.mul_nonsing_inv gy hgy
    have hschur :
        (z • (1 : Matrix m m R) -
            (1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx))) -
          (-(z • (halfH • (heunPolyMatrix halfH fx r * fy))) -
            ((2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy) -
              halfH • (heunPolyMatrix halfH fx r * fy))) * ⅟gy * gx =
        heunPerfectDensePencil halfH fx fy gx gy r z := by
      rw [hinv, Matrix.mul_assoc, heunPerfectDensePencil_def, heunPerfectCouplingMatrix_def,
        schurStateMatrix_def]
      simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_sub, smul_sub,
        smul_add, Matrix.mul_assoc]
      abel
    rw [hschur]
  rw [hblk, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    Matrix.det_smul, Matrix.det_one, mul_one, hright, mul_assoc]

-- ### Z-Domain to S-Domain Eigenvalue Mapping (Section IV-B, eq:z2s)

/-- Mapping $\hat{s} = \log(z)/h$ (`eq:z2s`) from the discrete-time $Z$-plane to the
continuous-time $S$-plane for step size $h$. -/
@[expose] noncomputable def zToS (h : ℝ) (z : ℂ) : ℂ :=
  Complex.log z / (h : ℂ)

/-- Unfolding equation for `zToS`. -/
lemma zToS_def (h : ℝ) (z : ℂ) :
    zToS h z = Complex.log z / (h : ℂ) := rfl

/-- For nonzero step size $h \neq 0$ and nonzero $z \neq 0$, $\exp(\hat{s} h) = z$ where
$\hat{s} = \log(z)/h$. -/
theorem exp_zToS_mul {h : ℝ} (hh : h ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (zToS h z * (h : ℂ)) = z := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  rw [zToS_def, div_mul_cancel₀ _ hhC, Complex.exp_log hz]

/-- Stability correspondence under `zToS`: for $h > 0$ and $z \neq 0$, the mapped $S$-plane mode
$\hat{s} = \log(z)/h$ lies in the open left half-plane $\mathrm{Re}(\hat{s}) < 0$ if and only if
$z$ lies inside the open unit disk $\|z\| < 1$. -/
theorem re_zToS_lt_zero_iff {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ≠ 0) :
    (zToS h z).re < 0 ↔ ‖z‖ < 1 := by
  rw [zToS_def, Complex.div_ofReal_re, div_neg_iff, Complex.log_re]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hlog, _⟩)
    · linarith
    · exact (Real.log_neg_iff (norm_pos_iff.mpr hz)).mp hlog
  · intro hlt
    exact Or.inr ⟨(Real.log_neg_iff (norm_pos_iff.mpr hz)).mpr hlt, hh⟩

end Papers.arxiv_2304_05955
