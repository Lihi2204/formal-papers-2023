module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. F. Adans, Jose F. Gomes, G. V. Lobo, A.
   H. Zimerman, "Comments on the negative grade KdV hierarchy", arXiv:2312.14349 (v1),
   https://arxiv.org/abs/2312.14349, DOI: https://doi.org/10.21468/SciPostPhysProc.14.014.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ZeroCurvature
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Centerless Affine $\hat{\mathfrak{sl}}(2)$ Algebra and Principal Gradation

This module formalizes the algebraic foundation in Section 2 (lines 171–200) of Y. F. Adans,
J. F. Gomes, G. V. Lobo, and A. H. Zimerman, *"Comments on the negative grade KdV hierarchy"*
(`arXiv:2312.14349v1`):

1. **Centerless affine $\hat{\mathfrak{sl}}(2)$ loop algebra**: Realized on the canonical carrier
   `Matrix (Fin 2) (Fin 2) R[T;T⁻¹]` and its traceless Lie subalgebra `sl2LoopSubalgebra R`, with
   loop generators $h^{(m)} = \lambda^m h^{(0)}$ and
   $E_{\pm\alpha}^{(m)} = \lambda^m E_{\pm\alpha}^{(0)}$ for $m \in \mathbb{Z}$ (eq. (1))
   satisfying the commutation relations (eq. (2)):
   $$\left[h^{(m)}, E_{\pm\alpha}^{(n)}\right] = \pm 2 E_{\pm\alpha}^{(m+n)}, \qquad
     \left[E_\alpha^{(m)}, E_{-\alpha}^{(n)}\right] = h^{(m+n)}.$$
2. **Principal grading operator $Q_p$ and graded decomposition**:
   The principal grading operator
   $Q_p = 2 \lambda \frac{d}{d\lambda} + \frac{1}{2} \mathrm{ad}(h^{(0)})$
   (eq. (3)) acting on `Matrix (Fin 2) (Fin 2) R[T;T⁻¹]`, the graded subspaces
   $\mathcal{G}_a$ (`principalGradeSubmodule R a`) with $\mathcal{G}_{2n} = R \cdot h^{(n)}$ and
   $\mathcal{G}_{2n+1} = \mathrm{span}_R\{E_\alpha^{(n)}, E_{-\alpha}^{(n+1)}\}$
   (eqs. (4)–(5)), the eigenvalue identity $Q_p(X) = a X$ for $X \in \mathcal{G}_a$, the graded
   Lie bracket relation $[\mathcal{G}_a, \mathcal{G}_b] \subseteq \mathcal{G}_{a+b}$, and the
   direct-sum grade projections `gradeProj R a`.
3. **Semisimple grade-one element $E^{(1)}$ and kernel-complement decomposition**:
   The constant grade-one generator $E^{(1)} = E_\alpha^{(0)} + E_{-\alpha}^{(1)} \in \mathcal{G}_1$
   (eq. (6)), its centralizer kernel
   $\mathcal{K}_E = \{y \in \mathcal{G} \mid [y, E^{(1)}] = 0\}$ spanned by
   $E^{(2n+1)} = E_\alpha^{(n)} + E_{-\alpha}^{(n+1)} \in \mathcal{G}_{2n+1}$ (eq. (7)), its
   image complement $\mathcal{M}$, and the centralizer characterizations
   for $h^{(0)}$, $E^{(1)}$, and $E_{-\alpha}^{(0)}$ on homogeneous components $\mathcal{G}_a$.
4. **Spectral evaluation**: Evaluation `evalSpectral u` at an invertible spectral parameter
   $\lambda = u \in R^\times$ via `TauCeti.laurentEval u` producing $2 \times 2$ spectral matrices
   in `Matrix (Fin 2) (Fin 2) R`.

## Main declarations

- `Papers.arxiv_2312_14349.LoopMat`: Type alias for `Matrix (Fin 2) (Fin 2) R[T;T⁻¹]`.
- `Papers.arxiv_2312_14349.sl2LoopSubalgebra`: The centerless affine Lie algebra
  $\hat{\mathfrak{sl}}(2)$ of traceless $2 \times 2$ Laurent polynomial matrices.
- `Papers.arxiv_2312_14349.hGen`, `ePosGen`, `eNegGen`: Loop generators $h^{(m)}$,
  $E_\alpha^{(m)}$, $E_{-\alpha}^{(m)}$ (eq. (1)).
- `Papers.arxiv_2312_14349.lie_hGen_ePosGen`, `lie_hGen_eNegGen`, `lie_ePosGen_eNegGen`:
  Affine $\hat{\mathfrak{sl}}(2)$ commutation relations (eq. (2)).
- `Papers.arxiv_2312_14349.principalGradingOp`: Principal grading operator $Q_p$
  (eq. (3)).
- `Papers.arxiv_2312_14349.principalGradeSubmodule`: Graded subspace $\mathcal{G}_a$
  (eqs. (4)–(5)).
- `Papers.arxiv_2312_14349.gradeProj`: Direct-sum projection onto $\mathcal{G}_a$.
- `Papers.arxiv_2312_14349.eOne`, `eOddKernelGen`, `eOddComplGen`:
  Constant grade-one generator $E^{(1)}$ (eq. (6)), kernel generators $E^{(2n+1)}$
  (eq. (7)), and complement generators.
- `Papers.arxiv_2312_14349.evalSpectral`: Spectral parameter evaluation to
  `Matrix (Fin 2) (Fin 2) R`.

## Source correspondence

- `group34-JFG-2bis.tex`, Section 2, lines 171–200,
  equations (1)–(7).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_14349

open Matrix
open scoped LaurentPolynomial
open LaurentPolynomial (T C T_zero T_add T_apply C_eq_algebraMap single_eq_C coeff_C_mul)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R]

/-! ### 1. Centerless Affine $\hat{\mathfrak{sl}}(2)$ Generators and Lie Brackets -/

variable (R) in
/-- The loop matrix carrier `Matrix (Fin 2) (Fin 2) R[T;T⁻¹]` for the $2 \times 2$ matrix
realization of the centerless affine Kac–Moody algebra $\hat{\mathfrak{sl}}(2)$. -/
abbrev LoopMat : Type _ :=
  Matrix (Fin 2) (Fin 2) R[T;T⁻¹]

variable (R) in
/-- The Cartan loop generator
$h^{(m)} = \lambda^m h^{(0)} = \begin{pmatrix} \lambda^m & 0 \\ 0 & -\lambda^m \end{pmatrix}$
of $\hat{\mathfrak{sl}}(2)$ for $m \in \mathbb{Z}$ (eq. (1)). -/
def hGen (m : ℤ) : LoopMat R :=
  matrixTwo (T m) 0 0 (-T m)

variable (R) in
theorem hGen_def (m : ℤ) :
    hGen R m = matrixTwo (T m) 0 0 (-T m) := by rfl

@[simp]
theorem hGen_zero_zero (m : ℤ) : hGen R m 0 0 = T m := by
  simp [hGen_def]

@[simp]
theorem hGen_zero_one (m : ℤ) : hGen R m 0 1 = 0 := by
  simp [hGen_def]

@[simp]
theorem hGen_one_zero (m : ℤ) : hGen R m 1 0 = 0 := by
  simp [hGen_def]

@[simp]
theorem hGen_one_one (m : ℤ) : hGen R m 1 1 = -T m := by
  simp [hGen_def]

variable (R) in
/-- The positive-root loop generator
$E_\alpha^{(m)} = \lambda^m E_\alpha^{(0)} = \begin{pmatrix} 0 & \lambda^m \\ 0 & 0 \end{pmatrix}$
of $\hat{\mathfrak{sl}}(2)$ for $m \in \mathbb{Z}$ (eq. (1)). -/
def ePosGen (m : ℤ) : LoopMat R :=
  matrixTwo 0 (T m) 0 0

variable (R) in
theorem ePosGen_def (m : ℤ) :
    ePosGen R m = matrixTwo 0 (T m) 0 0 := by rfl

@[simp]
theorem ePosGen_zero_zero (m : ℤ) : ePosGen R m 0 0 = 0 := by
  simp [ePosGen_def]

@[simp]
theorem ePosGen_zero_one (m : ℤ) : ePosGen R m 0 1 = T m := by
  simp [ePosGen_def]

@[simp]
theorem ePosGen_one_zero (m : ℤ) : ePosGen R m 1 0 = 0 := by
  simp [ePosGen_def]

@[simp]
theorem ePosGen_one_one (m : ℤ) : ePosGen R m 1 1 = 0 := by
  simp [ePosGen_def]

variable (R) in
/-- The negative-root loop generator
$E_{-\alpha}^{(m)} = \lambda^m E_{-\alpha}^{(0)}$
of $\hat{\mathfrak{sl}}(2)$ for $m \in \mathbb{Z}$ (eq. (1)). -/
def eNegGen (m : ℤ) : LoopMat R :=
  matrixTwo 0 0 (T m) 0

variable (R) in
theorem eNegGen_def (m : ℤ) :
    eNegGen R m = matrixTwo 0 0 (T m) 0 := by rfl

@[simp]
theorem eNegGen_zero_zero (m : ℤ) : eNegGen R m 0 0 = 0 := by
  simp [eNegGen_def]

@[simp]
theorem eNegGen_zero_one (m : ℤ) : eNegGen R m 0 1 = 0 := by
  simp [eNegGen_def]

@[simp]
theorem eNegGen_one_zero (m : ℤ) : eNegGen R m 1 0 = T m := by
  simp [eNegGen_def]

@[simp]
theorem eNegGen_one_one (m : ℤ) : eNegGen R m 1 1 = 0 := by
  simp [eNegGen_def]

/-- Loop relation $h^{(m)} = \lambda^m h^{(0)}$ (eq. (1)). -/
theorem hGen_eq_T_smul_zero (m : ℤ) :
    hGen R m = (T m : R[T;T⁻¹]) • hGen R 0 := by
  simp [hGen_def, matrixTwo_smul, T_zero]

/-- Loop relation $E_\alpha^{(m)} = \lambda^m E_\alpha^{(0)}$ (eq. (1)). -/
theorem ePosGen_eq_T_smul_zero (m : ℤ) :
    ePosGen R m = (T m : R[T;T⁻¹]) • ePosGen R 0 := by
  simp [ePosGen_def, matrixTwo_smul, T_zero]

/-- Loop relation $E_{-\alpha}^{(m)} = \lambda^m E_{-\alpha}^{(0)}$ (eq. (1)). -/
theorem eNegGen_eq_T_smul_zero (m : ℤ) :
    eNegGen R m = (T m : R[T;T⁻¹]) • eNegGen R 0 := by
  simp [eNegGen_def, matrixTwo_smul, T_zero]

@[simp]
theorem trace_hGen (m : ℤ) : (hGen R m).trace = 0 := by
  simp [hGen_def]

@[simp]
theorem trace_ePosGen (m : ℤ) : (ePosGen R m).trace = 0 := by
  simp [ePosGen_def]

@[simp]
theorem trace_eNegGen (m : ℤ) : (eNegGen R m).trace = 0 := by
  simp [eNegGen_def]

variable (R) in
/-- The centerless affine Kac–Moody Lie algebra $\mathcal{G} = \hat{\mathfrak{sl}}(2)$ realized
as the Lie subalgebra of traceless $2 \times 2$ matrices over `R[T;T⁻¹]`. -/
def sl2LoopSubalgebra : LieSubalgebra R (LoopMat R) where
  carrier := { X : LoopMat R | X.trace = 0 }
  add_mem' {X Y} hX hY := by
    change (X + Y).trace = 0
    rw [Matrix.trace_add, hX, hY, add_zero]
  zero_mem' := Matrix.trace_zero (Fin 2) R[T;T⁻¹]
  smul_mem' c {X} hX := by
    change (c • X).trace = 0
    rw [Matrix.trace_smul, hX, smul_zero]
  lie_mem' {X Y} _ _ := by
    change (X * Y - Y * X).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]

@[simp]
theorem mem_sl2LoopSubalgebra_iff {X : LoopMat R} :
    X ∈ sl2LoopSubalgebra R ↔ X.trace = 0 := Iff.rfl

theorem hGen_mem_sl2LoopSubalgebra (m : ℤ) : hGen R m ∈ sl2LoopSubalgebra R :=
  trace_hGen (R := R) m

theorem ePosGen_mem_sl2LoopSubalgebra (m : ℤ) : ePosGen R m ∈ sl2LoopSubalgebra R :=
  trace_ePosGen (R := R) m

theorem eNegGen_mem_sl2LoopSubalgebra (m : ℤ) : eNegGen R m ∈ sl2LoopSubalgebra R :=
  trace_eNegGen (R := R) m

/-- Matrix Lie bracket on `LoopMat R` coincides with `Matrix.adCommutator`. -/
theorem lie_eq_adCommutator (X Y : LoopMat R) : ⁅X, Y⁆ = adCommutator X Y := by
  rw [Ring.lie_def, Matrix.adCommutator_def]

/-- Matrix Lie bracket formula on $2 \times 2$ loop matrices. -/
theorem lie_matrixTwo (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R[T;T⁻¹]) :
    ⁅matrixTwo a₁ b₁ c₁ d₁, matrixTwo a₂ b₂ c₂ d₂⁆ =
      matrixTwo (b₁ * c₂ - c₁ * b₂) ((a₁ - d₁) * b₂ - b₁ * (a₂ - d₂))
        (c₁ * (a₂ - d₂) - (a₁ - d₁) * c₂) (c₁ * b₂ - b₁ * c₂) := by
  rw [lie_eq_adCommutator, adCommutator_matrixTwo]

/-- Commutation relation $\left[h^{(m)}, E_\alpha^{(n)}\right] = 2 E_\alpha^{(m+n)}$ (eq. (2)). -/
@[simp]
theorem lie_hGen_ePosGen (m n : ℤ) :
    ⁅hGen R m, ePosGen R n⁆ = (2 : R) • ePosGen R (m + n) := by
  rw [hGen_def, ePosGen_def, ePosGen_def, lie_matrixTwo, matrixTwo_smul, matrixTwo_inj]
  refine ⟨by simp, ?_, by simp, by simp⟩
  rw [T_add, Algebra.smul_def, map_ofNat]
  ring

/-- Reversed commutation relation $\left[E_\alpha^{(n)}, h^{(m)}\right] = -2 E_\alpha^{(m+n)}$. -/
@[simp]
theorem lie_ePosGen_hGen (n m : ℤ) :
    ⁅ePosGen R n, hGen R m⁆ = -((2 : R) • ePosGen R (m + n)) := by
  rw [← lie_skew, lie_hGen_ePosGen]

/-- Commutation relation $\left[h^{(m)}, E_{-\alpha}^{(n)}\right] = -2 E_{-\alpha}^{(m+n)}$
(eq. (2)). -/
@[simp]
theorem lie_hGen_eNegGen (m n : ℤ) :
    ⁅hGen R m, eNegGen R n⁆ = -((2 : R) • eNegGen R (m + n)) := by
  rw [hGen_def, eNegGen_def, eNegGen_def, lie_matrixTwo, matrixTwo_smul, matrixTwo_neg,
    matrixTwo_inj]
  refine ⟨by simp, by simp, ?_, by simp⟩
  rw [T_add, Algebra.smul_def, map_ofNat]
  ring

/-- Reversed commutation relation
$\left[E_{-\alpha}^{(n)}, h^{(m)}\right] = 2 E_{-\alpha}^{(m+n)}$. -/
@[simp]
theorem lie_eNegGen_hGen (n m : ℤ) :
    ⁅eNegGen R n, hGen R m⁆ = (2 : R) • eNegGen R (m + n) := by
  rw [← lie_skew, lie_hGen_eNegGen, neg_neg]

/-- Commutation relation $\left[E_\alpha^{(m)}, E_{-\alpha}^{(n)}\right] = h^{(m+n)}$ (eq. (2)). -/
@[simp]
theorem lie_ePosGen_eNegGen (m n : ℤ) :
    ⁅ePosGen R m, eNegGen R n⁆ = hGen R (m + n) := by
  rw [ePosGen_def, eNegGen_def, hGen_def, lie_matrixTwo, matrixTwo_inj, T_add]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Reversed commutation relation $\left[E_{-\alpha}^{(n)}, E_\alpha^{(m)}\right] = -h^{(m+n)}$. -/
@[simp]
theorem lie_eNegGen_ePosGen (n m : ℤ) :
    ⁅eNegGen R n, ePosGen R m⁆ = -hGen R (m + n) := by
  rw [← lie_skew, lie_ePosGen_eNegGen]

@[simp]
theorem lie_hGen_hGen (m n : ℤ) : ⁅hGen R m, hGen R n⁆ = 0 := by
  rw [hGen_def, hGen_def, lie_matrixTwo, ← matrixTwo_zero, matrixTwo_inj]
  refine ⟨by ring, by ring, by ring, by ring⟩

@[simp]
theorem lie_ePosGen_ePosGen (m n : ℤ) : ⁅ePosGen R m, ePosGen R n⁆ = 0 := by
  rw [ePosGen_def, ePosGen_def, lie_matrixTwo, ← matrixTwo_zero, matrixTwo_inj]
  refine ⟨by ring, by ring, by ring, by ring⟩

@[simp]
theorem lie_eNegGen_eNegGen (m n : ℤ) : ⁅eNegGen R m, eNegGen R n⁆ = 0 := by
  rw [eNegGen_def, eNegGen_def, lie_matrixTwo, ← matrixTwo_zero, matrixTwo_inj]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ### 2. Principal Grading Operator $Q_p$ and Graded Subspaces $\mathcal{G}_a$ -/

variable (R) in
/-- The Euler degree operator $\lambda \frac{d}{d\lambda}$ on Laurent polynomials `R[T;T⁻¹]`,
mapping $\sum_m c_m \lambda^m \mapsto \sum_m m c_m \lambda^m$. -/
def laurentEulerOp : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] where
  toFun p := p.coeff.sum fun m c ↦ (c * (m : R)) • (T m : R[T;T⁻¹])
  map_add' p q := by
    change (p.coeff + q.coeff).sum _ = p.coeff.sum _ + q.coeff.sum _
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul, add_smul])]
  map_smul' r p := by
    change (r • p.coeff).sum _ = r • p.coeff.sum _
    rw [Finsupp.sum_smul_index (fun _ ↦ by simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [mul_assoc, smul_smul]

@[simp]
theorem laurentEulerOp_T (m : ℤ) :
    laurentEulerOp R (T m) = (m : R) • (T m : R[T;T⁻¹]) := by
  change (Finsupp.single m (1 : R)).sum (fun k c ↦ (c * (k : R)) • (T k : R[T;T⁻¹])) =
    (m : R) • (T m : R[T;T⁻¹])
  rw [Finsupp.sum_single_index (by simp)]
  simp

@[simp]
theorem laurentEulerOp_C (r : R) :
    laurentEulerOp R (C r) = 0 := by
  change (Finsupp.single (0 : ℤ) r).sum (fun k c ↦ (c * (k : R)) • (T k : R[T;T⁻¹])) = 0
  rw [Finsupp.sum_single_index (by simp)]
  simp

variable (R) in
/-- The principal grading operator
$Q_p = 2 \lambda \frac{d}{d\lambda} + \frac{1}{2} \mathrm{ad}(h^{(0)})$ on `LoopMat R`
(eq. (3)). -/
def principalGradingOp : LoopMat R →ₗ[R] LoopMat R where
  toFun X :=
    matrixTwo
      ((2 : R) • laurentEulerOp R (X 0 0))
      ((2 : R) • laurentEulerOp R (X 0 1) + X 0 1)
      ((2 : R) • laurentEulerOp R (X 1 0) - X 1 0)
      ((2 : R) • laurentEulerOp R (X 1 1))
  map_add' X Y := by
    rw [matrixTwo_add, matrixTwo_inj]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [smul_add] <;> abel
  map_smul' r X := by
    dsimp
    rw [matrixTwo_smul, matrixTwo_inj]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [smul_add, smul_sub, smul_comm r (2 : R)]

theorem principalGradingOp_def (X : LoopMat R) :
    principalGradingOp R X =
      matrixTwo
        ((2 : R) • laurentEulerOp R (X 0 0))
        ((2 : R) • laurentEulerOp R (X 0 1) + X 0 1)
        ((2 : R) • laurentEulerOp R (X 1 0) - X 1 0)
        ((2 : R) • laurentEulerOp R (X 1 1)) := by rfl

/-- Twice the principal grading operator equals
$4 \lambda \frac{d}{d\lambda} + \mathrm{ad}(h^{(0)})$, confirming
$Q_p = 2 \lambda \frac{d}{d\lambda} + \frac{1}{2} \mathrm{ad}(h^{(0)})$ (eq. (3)). -/
theorem two_smul_principalGradingOp (X : LoopMat R) :
    (2 : R) • principalGradingOp R X =
      (4 : R) • matrixTwo (laurentEulerOp R (X 0 0)) (laurentEulerOp R (X 0 1))
        (laurentEulerOp R (X 1 0)) (laurentEulerOp R (X 1 1)) + ⁅hGen R 0, X⁆ := by
  have hX := eta_matrixTwo X
  rw [principalGradingOp_def, hGen_def]
  conv_rhs => rw [← hX]
  rw [lie_matrixTwo, matrixTwo_smul, matrixTwo_smul, matrixTwo_add, matrixTwo_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Algebra.smul_def, T_zero, map_ofNat] <;> ring

/-- Action of $Q_p$ on $h^{(n)}$: $Q_p(h^{(n)}) = 2n \, h^{(n)}$ (eqs. (4)–(5)). -/
@[simp]
theorem principalGradingOp_hGen (n : ℤ) :
    principalGradingOp R (hGen R n) = ((2 * n : ℤ) : R) • hGen R n := by
  rw [principalGradingOp_def, hGen_zero_zero, hGen_zero_one, hGen_one_zero, hGen_one_one,
    hGen_def, matrixTwo_smul, matrixTwo_inj]
  simp [smul_smul]

/-- Action of $Q_p$ on $E_\alpha^{(n)}$: $Q_p(E_\alpha^{(n)}) = (2n + 1) E_\alpha^{(n)}$
(eqs. (4)–(5)). -/
@[simp]
theorem principalGradingOp_ePosGen (n : ℤ) :
    principalGradingOp R (ePosGen R n) = ((2 * n + 1 : ℤ) : R) • ePosGen R n := by
  rw [principalGradingOp_def, ePosGen_zero_zero, ePosGen_zero_one, ePosGen_one_zero,
    ePosGen_one_one, ePosGen_def, matrixTwo_smul, matrixTwo_inj]
  refine ⟨by simp, ?_, by simp, by simp⟩
  simp [smul_smul, add_smul]

/-- Action of $Q_p$ on $E_{-\alpha}^{(n)}$: $Q_p(E_{-\alpha}^{(n)}) = (2n - 1) E_{-\alpha}^{(n)}$
(eqs. (4)–(5)). -/
@[simp]
theorem principalGradingOp_eNegGen (n : ℤ) :
    principalGradingOp R (eNegGen R n) = ((2 * n - 1 : ℤ) : R) • eNegGen R n := by
  rw [principalGradingOp_def, eNegGen_zero_zero, eNegGen_zero_one, eNegGen_one_zero,
    eNegGen_one_one, eNegGen_def, matrixTwo_smul, matrixTwo_inj]
  refine ⟨by simp, by simp, ?_, by simp⟩
  simp [smul_smul, sub_smul]

/-- Action of $Q_p$ on $E_{-\alpha}^{(n+1)}$:
$Q_p(E_{-\alpha}^{(n+1)}) = (2n + 1) E_{-\alpha}^{(n+1)}$ (eqs. (4)–(5)). -/
theorem principalGradingOp_eNegGen_succ (n : ℤ) :
    principalGradingOp R (eNegGen R (n + 1)) =
      ((2 * n + 1 : ℤ) : R) • eNegGen R (n + 1) := by
  rw [principalGradingOp_eNegGen]
  congr 1
  push_cast
  ring

variable (R) in
/-- The principal graded subspace $\mathcal{G}_a \subseteq \hat{\mathfrak{sl}}(2)$ for
$a \in \mathbb{Z}$ (eqs. (4)–(5)):
- for even grade $a = 2n$, $\mathcal{G}_{2n} = R \cdot h^{(n)}$;
- for odd grade $a = 2n + 1$,
  $\mathcal{G}_{2n+1} = R \cdot E_\alpha^{(n)} \oplus R \cdot E_{-\alpha}^{(n+1)}$. -/
def principalGradeSubmodule (a : ℤ) : Submodule R (LoopMat R) :=
  if a % 2 = 0 then
    Submodule.span R {hGen R (a / 2)}
  else
    Submodule.span R {ePosGen R ((a - 1) / 2), eNegGen R ((a - 1) / 2 + 1)}

variable (R) in
theorem principalGradeSubmodule_def (a : ℤ) :
    principalGradeSubmodule R a =
      if a % 2 = 0 then
        Submodule.span R {hGen R (a / 2)}
      else
        Submodule.span R {ePosGen R ((a - 1) / 2), eNegGen R ((a - 1) / 2 + 1)} := by rfl

/-- Even graded subspace formula $\mathcal{G}_{2n} = R \cdot h^{(n)}$ (eq. (5)). -/
theorem principalGradeSubmodule_two_mul (n : ℤ) :
    principalGradeSubmodule R (2 * n) = Submodule.span R {hGen R n} := by
  have hmod : (2 * n) % 2 = 0 := Int.mul_emod_right 2 n
  have hdiv : (2 * n) / 2 = n := Int.mul_ediv_cancel_left n (by decide)
  rw [principalGradeSubmodule_def]
  simp only [hmod, ↓reduceIte, hdiv]

/-- Odd graded subspace formula
$\mathcal{G}_{2n+1} = \mathrm{span}_R \{E_\alpha^{(n)}, E_{-\alpha}^{(n+1)}\}$ (eq. (5)). -/
theorem principalGradeSubmodule_two_mul_add_one (n : ℤ) :
    principalGradeSubmodule R (2 * n + 1) =
      Submodule.span R {ePosGen R n, eNegGen R (n + 1)} := by
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 1 - 1) / 2 = n := by omega
  rw [principalGradeSubmodule_def]
  simp only [hmod, ↓reduceIte, hdiv]

/-- Odd graded subspace formula
$\mathcal{G}_{2n-1} = \mathrm{span}_R \{E_\alpha^{(n-1)}, E_{-\alpha}^{(n)}\}$. -/
theorem principalGradeSubmodule_two_mul_sub_one (n : ℤ) :
    principalGradeSubmodule R (2 * n - 1) =
      Submodule.span R {ePosGen R (n - 1), eNegGen R n} := by
  have heq : 2 * n - 1 = 2 * (n - 1) + 1 := by ring
  rw [heq, principalGradeSubmodule_two_mul_add_one]
  ring_nf

@[simp]
theorem hGen_mem_principalGradeSubmodule (n : ℤ) :
    hGen R n ∈ principalGradeSubmodule R (2 * n) := by
  rw [principalGradeSubmodule_two_mul]
  exact Submodule.subset_span (Set.mem_singleton _)

@[simp]
theorem ePosGen_mem_principalGradeSubmodule (n : ℤ) :
    ePosGen R n ∈ principalGradeSubmodule R (2 * n + 1) := by
  rw [principalGradeSubmodule_two_mul_add_one]
  exact Submodule.subset_span (by simp)

@[simp]
theorem eNegGen_succ_mem_principalGradeSubmodule (n : ℤ) :
    eNegGen R (n + 1) ∈ principalGradeSubmodule R (2 * n + 1) := by
  rw [principalGradeSubmodule_two_mul_add_one]
  exact Submodule.subset_span (by simp)

theorem eNegGen_mem_principalGradeSubmodule (n : ℤ) :
    eNegGen R n ∈ principalGradeSubmodule R (2 * n - 1) := by
  rw [principalGradeSubmodule_two_mul_sub_one]
  exact Submodule.subset_span (by simp)

/-- Explicit parameterization of even graded subspace elements:
$X \in \mathcal{G}_{2n} \iff \exists c \in R, X = c \cdot h^{(n)}$ (eq. (5)). -/
theorem mem_principalGradeSubmodule_two_mul_iff {n : ℤ} {X : LoopMat R} :
    X ∈ principalGradeSubmodule R (2 * n) ↔ ∃ c : R, X = c • hGen R n := by
  rw [principalGradeSubmodule_two_mul, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- Explicit parameterization of odd graded subspace elements:
$X \in \mathcal{G}_{2n+1} \iff \exists a b \in R, X = a E_\alpha^{(n)} + b E_{-\alpha}^{(n+1)}$
(eq. (5)). -/
theorem mem_principalGradeSubmodule_two_mul_add_one_iff {n : ℤ} {X : LoopMat R} :
    X ∈ principalGradeSubmodule R (2 * n + 1) ↔
      ∃ a b : R, X = a • ePosGen R n + b • eNegGen R (n + 1) := by
  rw [principalGradeSubmodule_two_mul_add_one, Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩⟩

/-- Explicit parameterization of odd graded subspace $\mathcal{G}_{2n-1}$:
$X \in \mathcal{G}_{2n-1} \iff
\exists a b \in R, X = a E_\alpha^{(n-1)} + b E_{-\alpha}^{(n)}$. -/
theorem mem_principalGradeSubmodule_two_mul_sub_one_iff {n : ℤ} {X : LoopMat R} :
    X ∈ principalGradeSubmodule R (2 * n - 1) ↔
      ∃ a b : R, X = a • ePosGen R (n - 1) + b • eNegGen R n := by
  rw [principalGradeSubmodule_two_mul_sub_one, Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩⟩

/-- Every graded subspace $\mathcal{G}_a$ is contained in $\hat{\mathfrak{sl}}(2)$ (traceless). -/
theorem trace_eq_zero_of_mem_principalGradeSubmodule {a : ℤ} {X : LoopMat R}
    (hX : X ∈ principalGradeSubmodule R a) : X.trace = 0 := by
  rcases Int.emod_two_eq_zero_or_one a with hmod | hmod
  · have ha : a = 2 * (a / 2) := by omega
    rw [ha, mem_principalGradeSubmodule_two_mul_iff] at hX
    rcases hX with ⟨c, rfl⟩
    simp
  · have ha : a = 2 * ((a - 1) / 2) + 1 := by omega
    rw [ha, mem_principalGradeSubmodule_two_mul_add_one_iff] at hX
    rcases hX with ⟨c₁, c₂, rfl⟩
    simp

/-- Eigenvalue equation $\left[Q_p, \mathcal{G}_a\right] = a \mathcal{G}_a$: for every
$X \in \mathcal{G}_a$, $Q_p(X) = a X$ (eq. (4)). -/
theorem principalGradingOp_eq_smul_of_mem {a : ℤ} {X : LoopMat R}
    (hX : X ∈ principalGradeSubmodule R a) :
    principalGradingOp R X = (a : R) • X := by
  rcases Int.emod_two_eq_zero_or_one a with hmod | hmod
  · have ha : a = 2 * (a / 2) := by omega
    rw [ha] at hX ⊢
    rw [mem_principalGradeSubmodule_two_mul_iff] at hX
    rcases hX with ⟨c, rfl⟩
    rw [LinearMap.map_smul, principalGradingOp_hGen, smul_comm]
  · have ha : a = 2 * ((a - 1) / 2) + 1 := by omega
    rw [ha] at hX ⊢
    rw [mem_principalGradeSubmodule_two_mul_add_one_iff] at hX
    rcases hX with ⟨c₁, c₂, rfl⟩
    rw [LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul,
      principalGradingOp_ePosGen, principalGradingOp_eNegGen_succ,
      smul_add, smul_comm c₁, smul_comm c₂]

/-- Graded Lie bracket property
$\left[\mathcal{G}_a, \mathcal{G}_b\right] \subseteq \mathcal{G}_{a+b}$ for all
$a, b \in \mathbb{Z}$ (eq. (4)). -/
theorem lie_mem_principalGradeSubmodule {a b : ℤ} {X Y : LoopMat R}
    (hX : X ∈ principalGradeSubmodule R a) (hY : Y ∈ principalGradeSubmodule R b) :
    ⁅X, Y⁆ ∈ principalGradeSubmodule R (a + b) := by
  rcases Int.emod_two_eq_zero_or_one a with ha_even | ha_odd <;>
    rcases Int.emod_two_eq_zero_or_one b with hb_even | hb_odd
  · have ha : a = 2 * (a / 2) := by omega
    have hb : b = 2 * (b / 2) := by omega
    rw [ha, mem_principalGradeSubmodule_two_mul_iff] at hX
    rw [hb, mem_principalGradeSubmodule_two_mul_iff] at hY
    rcases hX with ⟨c₁, rfl⟩
    rcases hY with ⟨c₂, rfl⟩
    rw [smul_lie, lie_smul, lie_hGen_hGen, smul_zero, smul_zero]
    exact Submodule.zero_mem _
  · have ha : a = 2 * (a / 2) := by omega
    have hb : b = 2 * ((b - 1) / 2) + 1 := by omega
    have hab : a + b = 2 * (a / 2 + (b - 1) / 2) + 1 := by omega
    rw [ha, mem_principalGradeSubmodule_two_mul_iff] at hX
    rw [hb, mem_principalGradeSubmodule_two_mul_add_one_iff] at hY
    rcases hX with ⟨c, rfl⟩
    rcases hY with ⟨a₂, b₂, rfl⟩
    rw [hab, mem_principalGradeSubmodule_two_mul_add_one_iff]
    refine ⟨c * a₂ * 2, -c * b₂ * 2, ?_⟩
    have h1 : a / 2 + ((b - 1) / 2 + 1) = a / 2 + (b - 1) / 2 + 1 := by ring
    rw [lie_add, smul_lie, smul_lie, lie_smul, lie_smul, lie_hGen_ePosGen, lie_hGen_eNegGen,
      h1, smul_neg, smul_neg, ← neg_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  · have ha : a = 2 * ((a - 1) / 2) + 1 := by omega
    have hb : b = 2 * (b / 2) := by omega
    have hab : a + b = 2 * ((a - 1) / 2 + b / 2) + 1 := by omega
    rw [ha, mem_principalGradeSubmodule_two_mul_add_one_iff] at hX
    rw [hb, mem_principalGradeSubmodule_two_mul_iff] at hY
    rcases hX with ⟨a₁, b₁, rfl⟩
    rcases hY with ⟨c, rfl⟩
    rw [hab, mem_principalGradeSubmodule_two_mul_add_one_iff]
    refine ⟨-a₁ * c * 2, b₁ * c * 2, ?_⟩
    have h1 : b / 2 + ((a - 1) / 2 + 1) = (a - 1) / 2 + b / 2 + 1 := by ring
    have h2 : b / 2 + (a - 1) / 2 = (a - 1) / 2 + b / 2 := by ring
    rw [add_lie, smul_lie, smul_lie, lie_smul, lie_smul, lie_ePosGen_hGen, lie_eNegGen_hGen,
      h1, h2, smul_neg, smul_neg, ← neg_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  · have ha : a = 2 * ((a - 1) / 2) + 1 := by omega
    have hb : b = 2 * ((b - 1) / 2) + 1 := by omega
    have hab : a + b = 2 * ((a - 1) / 2 + (b - 1) / 2 + 1) := by omega
    rw [ha, mem_principalGradeSubmodule_two_mul_add_one_iff] at hX
    rw [hb, mem_principalGradeSubmodule_two_mul_add_one_iff] at hY
    rcases hX with ⟨a₁, b₁, rfl⟩
    rcases hY with ⟨a₂, b₂, rfl⟩
    rw [hab, mem_principalGradeSubmodule_two_mul_iff]
    refine ⟨a₁ * b₂ - b₁ * a₂, ?_⟩
    have h1 : (a - 1) / 2 + ((b - 1) / 2 + 1) = (a - 1) / 2 + (b - 1) / 2 + 1 := by ring
    have h2 : (b - 1) / 2 + ((a - 1) / 2 + 1) = (a - 1) / 2 + (b - 1) / 2 + 1 := by ring
    simp [add_lie, lie_add, h1, h2, smul_smul, sub_smul, mul_comm]
    abel

/-! ### 3. Direct-Sum Grade Projections `gradeProj` -/

variable (R) in
/-- The $R$-linear projection `gradeProj R a` from `LoopMat R` onto the graded subspace
$\mathcal{G}_a$ (`principalGradeSubmodule R a`). -/
def gradeProj (a : ℤ) : LoopMat R →ₗ[R] LoopMat R where
  toFun X :=
    if a % 2 = 0 then
      ((X 0 0).coeff (a / 2)) • hGen R (a / 2)
    else
      ((X 0 1).coeff ((a - 1) / 2)) • ePosGen R ((a - 1) / 2) +
        ((X 1 0).coeff ((a - 1) / 2 + 1)) • eNegGen R ((a - 1) / 2 + 1)
  map_add' X Y := by
    dsimp
    split_ifs
    · simp [add_smul]
    · simp [add_smul]
      abel
  map_smul' r X := by
    dsimp
    split_ifs
    · simp [smul_smul]
    · simp [smul_add, smul_smul]

theorem gradeProj_def (a : ℤ) (X : LoopMat R) :
    gradeProj R a X =
      if a % 2 = 0 then
        ((X 0 0).coeff (a / 2)) • hGen R (a / 2)
      else
        ((X 0 1).coeff ((a - 1) / 2)) • ePosGen R ((a - 1) / 2) +
          ((X 1 0).coeff ((a - 1) / 2 + 1)) • eNegGen R ((a - 1) / 2 + 1) := by rfl

@[simp]
theorem gradeProj_two_mul (n : ℤ) (X : LoopMat R) :
    gradeProj R (2 * n) X = ((X 0 0).coeff n) • hGen R n := by
  have hmod : (2 * n) % 2 = 0 := Int.mul_emod_right 2 n
  have hdiv : (2 * n) / 2 = n := Int.mul_ediv_cancel_left n (by decide)
  rw [gradeProj_def]
  simp only [hmod, ↓reduceIte, hdiv]

@[simp]
theorem gradeProj_two_mul_add_one (n : ℤ) (X : LoopMat R) :
    gradeProj R (2 * n + 1) X =
      ((X 0 1).coeff n) • ePosGen R n + ((X 1 0).coeff (n + 1)) • eNegGen R (n + 1) := by
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 1 - 1) / 2 = n := by omega
  rw [gradeProj_def]
  simp only [hmod, ↓reduceIte, hdiv]

theorem gradeProj_mem_principalGradeSubmodule (a : ℤ) (X : LoopMat R) :
    gradeProj R a X ∈ principalGradeSubmodule R a := by
  rcases Int.emod_two_eq_zero_or_one a with hmod | hmod
  · have ha : a = 2 * (a / 2) := by omega
    rw [ha, gradeProj_two_mul, mem_principalGradeSubmodule_two_mul_iff]
    exact ⟨(X 0 0).coeff (a / 2), rfl⟩
  · have ha : a = 2 * ((a - 1) / 2) + 1 := by omega
    rw [ha, gradeProj_two_mul_add_one, mem_principalGradeSubmodule_two_mul_add_one_iff]
    exact ⟨(X 0 1).coeff ((a - 1) / 2), (X 1 0).coeff ((a - 1) / 2 + 1), rfl⟩

private lemma coeff_smul_T (c : R) (m k : ℤ) :
    ((c • T m : R[T;T⁻¹]).coeff k) = if m = k then c else 0 := by
  rw [Algebra.smul_def, ← C_eq_algebraMap, coeff_C_mul, T_apply]
  split_ifs <;> simp

/-- `gradeProj R a` is the identity on $\mathcal{G}_a$. -/
@[simp]
theorem gradeProj_eq_self_of_mem {a : ℤ} {X : LoopMat R}
    (hX : X ∈ principalGradeSubmodule R a) :
    gradeProj R a X = X := by
  rcases Int.emod_two_eq_zero_or_one a with hmod | hmod
  · have ha : a = 2 * (a / 2) := by omega
    rw [ha] at hX ⊢
    rw [mem_principalGradeSubmodule_two_mul_iff] at hX
    rcases hX with ⟨c, rfl⟩
    rw [gradeProj_two_mul]
    simp [Matrix.smul_apply]
  · have ha : a = 2 * ((a - 1) / 2) + 1 := by omega
    rw [ha] at hX ⊢
    rw [mem_principalGradeSubmodule_two_mul_add_one_iff] at hX
    rcases hX with ⟨c₁, c₂, rfl⟩
    rw [gradeProj_two_mul_add_one]
    simp [Matrix.add_apply, Matrix.smul_apply]

/-- `gradeProj R b` vanishes on $\mathcal{G}_a$ whenever $b \neq a$. -/
theorem gradeProj_eq_zero_of_mem_of_ne {a b : ℤ} {X : LoopMat R}
    (hX : X ∈ principalGradeSubmodule R a) (hne : b ≠ a) :
    gradeProj R b X = 0 := by
  rcases Int.emod_two_eq_zero_or_one a with ha_even | ha_odd <;>
    rcases Int.emod_two_eq_zero_or_one b with hb_even | hb_odd
  · have ha : a = 2 * (a / 2) := by omega
    have hb : b = 2 * (b / 2) := by omega
    have hdiv : a / 2 ≠ b / 2 := by omega
    rw [ha, mem_principalGradeSubmodule_two_mul_iff] at hX
    rcases hX with ⟨c, rfl⟩
    rw [hb, gradeProj_two_mul]
    simp [Matrix.smul_apply, hdiv]
  · have ha : a = 2 * (a / 2) := by omega
    have hb : b = 2 * ((b - 1) / 2) + 1 := by omega
    rw [ha, mem_principalGradeSubmodule_two_mul_iff] at hX
    rcases hX with ⟨c, rfl⟩
    rw [hb, gradeProj_two_mul_add_one]
    simp
  · have ha : a = 2 * ((a - 1) / 2) + 1 := by omega
    have hb : b = 2 * (b / 2) := by omega
    rw [ha, mem_principalGradeSubmodule_two_mul_add_one_iff] at hX
    rcases hX with ⟨c₁, c₂, rfl⟩
    rw [hb, gradeProj_two_mul]
    simp
  · have ha : a = 2 * ((a - 1) / 2) + 1 := by omega
    have hb : b = 2 * ((b - 1) / 2) + 1 := by omega
    have hdiv : (a - 1) / 2 ≠ (b - 1) / 2 := by omega
    have hdiv1 : (a - 1) / 2 + 1 ≠ (b - 1) / 2 + 1 := by omega
    rw [ha, mem_principalGradeSubmodule_two_mul_add_one_iff] at hX
    rcases hX with ⟨c₁, c₂, rfl⟩
    rw [hb, gradeProj_two_mul_add_one]
    simp [Matrix.add_apply, Matrix.smul_apply, hdiv, hdiv1]

/-- Unique decomposition of a finite graded sum: if $D(i) \in \mathcal{G}_i$ for all $i \in s$,
then `gradeProj R j (∑ i ∈ s, D i) = if j ∈ s then D j else 0`. -/
theorem gradeProj_sum_of_mem {s : Finset ℤ} {D : ℤ → LoopMat R}
    (hD : ∀ i ∈ s, D i ∈ principalGradeSubmodule R i) (j : ℤ) :
    gradeProj R j (∑ i ∈ s, D i) = if j ∈ s then D j else 0 := by
  rw [map_sum]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · exact gradeProj_eq_self_of_mem (hD j hj)
    · intro i hi hij
      exact gradeProj_eq_zero_of_mem_of_ne (hD i hi) hij.symm
    · intro hnot
      exact (hnot hj).elim
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact gradeProj_eq_zero_of_mem_of_ne (hD i hi) (fun hji ↦ hj (hji ▸ hi))

/-- Linear independence of the graded subspaces $\mathcal{G}_i$: a finite sum of homogeneous
elements $D(i) \in \mathcal{G}_i$ vanishes if and only if each graded component $D(i)$ vanishes. -/
theorem sum_eq_zero_iff_of_mem_principalGradeSubmodule {s : Finset ℤ} {D : ℤ → LoopMat R}
    (hD : ∀ i ∈ s, D i ∈ principalGradeSubmodule R i) :
    ∑ i ∈ s, D i = 0 ↔ ∀ i ∈ s, D i = 0 := by
  constructor
  · intro hsum i hi
    have hproj := congrArg (gradeProj R i) hsum
    rw [map_zero, gradeProj_sum_of_mem hD i] at hproj
    simpa [hi] using hproj
  · intro hzero
    exact Finset.sum_eq_zero hzero

/-- Two finite graded sums $\sum_{i \in s} D_1(i)$ and $\sum_{i \in s} D_2(i)$ with
$D_1(i), D_2(i) \in \mathcal{G}_i$ are equal if and only if $D_1(i) = D_2(i)$ for all $i \in s$. -/
theorem sum_eq_sum_iff_of_mem_principalGradeSubmodule {s : Finset ℤ}
    {D₁ D₂ : ℤ → LoopMat R}
    (hD₁ : ∀ i ∈ s, D₁ i ∈ principalGradeSubmodule R i)
    (hD₂ : ∀ i ∈ s, D₂ i ∈ principalGradeSubmodule R i) :
    ∑ i ∈ s, D₁ i = ∑ i ∈ s, D₂ i ↔ ∀ i ∈ s, D₁ i = D₂ i := by
  constructor
  · intro hsum i hi
    have hproj := congrArg (gradeProj R i) hsum
    rw [gradeProj_sum_of_mem hD₁ i, gradeProj_sum_of_mem hD₂ i] at hproj
    simpa [hi] using hproj
  · intro heq
    exact Finset.sum_congr rfl heq

/-- Coordinate injectivity on $h^{(n)}$: $c \cdot h^{(n)} = 0 \iff c = 0$. -/
@[simp]
theorem smul_hGen_eq_zero_iff {c : R} {n : ℤ} :
    c • hGen R n = 0 ↔ c = 0 := by
  constructor
  · intro h
    have h00 := congrArg (fun M : LoopMat R ↦ (M 0 0).coeff n) h
    simpa [Matrix.smul_apply] using h00
  · rintro rfl
    exact zero_smul R (hGen R n)

theorem smul_hGen_inj {c₁ c₂ : R} {n : ℤ} :
    c₁ • hGen R n = c₂ • hGen R n ↔ c₁ = c₂ := by
  rw [← sub_eq_zero, ← sub_smul, smul_hGen_eq_zero_iff, sub_eq_zero]

/-- Coordinate injectivity on $E_\alpha^{(n)}$ and $E_{-\alpha}^{(m)}$:
$a E_\alpha^{(n)} + b E_{-\alpha}^{(m)} = 0 \iff a = 0 \wedge b = 0$. -/
@[simp]
theorem smul_ePosGen_add_smul_eNegGen_eq_zero_iff {a b : R} {n m : ℤ} :
    a • ePosGen R n + b • eNegGen R m = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h01 := congrArg (fun M : LoopMat R ↦ (M 0 1).coeff n) h
    have h10 := congrArg (fun M : LoopMat R ↦ (M 1 0).coeff m) h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      ePosGen_zero_one, eNegGen_zero_one, smul_zero, add_zero,
      ePosGen_one_zero, eNegGen_one_zero, zero_add, coeff_smul_T, ↓reduceIte] at h01 h10
    exact ⟨by simpa using h01, by simpa using h10⟩
  · rintro ⟨rfl, rfl⟩
    simp

@[simp]
theorem smul_ePosGen_eq_zero_iff {a : R} {n : ℤ} :
    a • ePosGen R n = 0 ↔ a = 0 := by
  have h :=
    smul_ePosGen_add_smul_eNegGen_eq_zero_iff (R := R) (a := a) (b := 0) (n := n) (m := 0)
  simpa using h

@[simp]
theorem smul_eNegGen_eq_zero_iff {b : R} {m : ℤ} :
    b • eNegGen R m = 0 ↔ b = 0 := by
  have h :=
    smul_ePosGen_add_smul_eNegGen_eq_zero_iff (R := R) (a := 0) (b := b) (n := 0) (m := m)
  simpa using h

/-! ### 4. Constant Grade-One Generator $E^{(1)}$ and Kernel Decomposition -/

variable (R) in
/-- The constant grade-one generator
$E^{(1)} = E_\alpha^{(0)} + E_{-\alpha}^{(1)} \in \mathcal{G}_1$ (eq. (6)). -/
def eOne : LoopMat R :=
  ePosGen R 0 + eNegGen R 1

variable (R) in
theorem eOne_def :
    eOne R = ePosGen R 0 + eNegGen R 1 := by rfl

theorem eOne_eq_matrixTwo :
    eOne R = matrixTwo 0 1 (T 1) 0 := by
  simp [eOne_def, ePosGen_def, eNegGen_def, matrixTwo_add, T_zero]

@[simp]
theorem eOne_mem_principalGradeSubmodule_one :
    eOne R ∈ principalGradeSubmodule R 1 := by
  have h1 : (1 : ℤ) = 2 * 0 + 1 := by ring
  rw [h1, mem_principalGradeSubmodule_two_mul_add_one_iff]
  exact ⟨1, 1, by simp [eOne_def]⟩

variable (R) in
/-- The odd kernel basis element
$E^{(2n+1)} \equiv E_\alpha^{(n)} + E_{-\alpha}^{(n+1)} \in \mathcal{G}_{2n+1}$
commuting with $E^{(1)}$ (eq. (7)). -/
def eOddKernelGen (n : ℤ) : LoopMat R :=
  ePosGen R n + eNegGen R (n + 1)

variable (R) in
theorem eOddKernelGen_def (n : ℤ) :
    eOddKernelGen R n = ePosGen R n + eNegGen R (n + 1) := by rfl

@[simp]
theorem eOddKernelGen_zero : eOddKernelGen R 0 = eOne R := by
  simp [eOddKernelGen_def, eOne_def]

@[simp]
theorem eOddKernelGen_mem_principalGradeSubmodule (n : ℤ) :
    eOddKernelGen R n ∈ principalGradeSubmodule R (2 * n + 1) := by
  rw [mem_principalGradeSubmodule_two_mul_add_one_iff]
  exact ⟨1, 1, by simp [eOddKernelGen_def]⟩

variable (R) in
/-- The odd complement basis element
$M^{(2n+1)} \equiv E_\alpha^{(n)} - E_{-\alpha}^{(n+1)} \in \mathcal{G}_{2n+1}$ (eq. (5)). -/
def eOddComplGen (n : ℤ) : LoopMat R :=
  ePosGen R n - eNegGen R (n + 1)

variable (R) in
theorem eOddComplGen_def (n : ℤ) :
    eOddComplGen R n = ePosGen R n - eNegGen R (n + 1) := by rfl

@[simp]
theorem eOddComplGen_mem_principalGradeSubmodule (n : ℤ) :
    eOddComplGen R n ∈ principalGradeSubmodule R (2 * n + 1) := by
  rw [mem_principalGradeSubmodule_two_mul_add_one_iff]
  exact ⟨1, -1, by simp [eOddComplGen_def, sub_eq_add_neg]⟩

/-- Each $E^{(2n+1)} = E_\alpha^{(n)} + E_{-\alpha}^{(n+1)}$ commutes with $E^{(1)}$
(eq. (7)). -/
@[simp]
theorem lie_eOddKernelGen_eOne (n : ℤ) :
    ⁅eOddKernelGen R n, eOne R⁆ = 0 := by
  rw [eOddKernelGen_def, eOne_def, add_lie, lie_add, lie_add]
  have h1 : 0 + (n + 1) = n + 1 := by ring
  simp [h1]

@[simp]
theorem lie_eOne_eOddKernelGen (n : ℤ) :
    ⁅eOne R, eOddKernelGen R n⁆ = 0 := by
  rw [← lie_skew, lie_eOddKernelGen_eOne, neg_zero]

/-- Two odd kernel elements $E^{(2m+1)}$ and $E^{(2n+1)}$ commute: $\mathcal{K}_E$ is an abelian
Lie subalgebra (eq. (7)). -/
@[simp]
theorem lie_eOddKernelGen_eOddKernelGen (m n : ℤ) :
    ⁅eOddKernelGen R m, eOddKernelGen R n⁆ = 0 := by
  rw [eOddKernelGen_def, eOddKernelGen_def, add_lie, lie_add, lie_add]
  have h1 : m + (n + 1) = n + (m + 1) := by ring
  simp [h1]

/-- Lie bracket of $E^{(1)}$ with an arbitrary odd-grade element
$a E_\alpha^{(n)} + b E_{-\alpha}^{(n+1)} \in \mathcal{G}_{2n+1}$:
$\left[E^{(1)}, a E_\alpha^{(n)} + b E_{-\alpha}^{(n+1)}\right] = (b - a) h^{(n+1)}$. -/
theorem lie_eOne_oddGrade (a b : R) (n : ℤ) :
    ⁅eOne R, a • ePosGen R n + b • eNegGen R (n + 1)⁆ = (b - a) • hGen R (n + 1) := by
  rw [eOne_def]
  have h0 : 0 + (n + 1) = n + 1 := by ring
  simp [add_lie, lie_add, h0, sub_smul]
  abel

/-- Lie bracket of $E^{(1)}$ with an even-grade element $c h^{(n)} \in \mathcal{G}_{2n}$:
$\left[E^{(1)}, c h^{(n)}\right] = -2c (E_\alpha^{(n)} - E_{-\alpha}^{(n+1)}) = -2c M^{(2n+1)}$. -/
theorem lie_eOne_evenGrade (c : R) (n : ℤ) :
    ⁅eOne R, c • hGen R n⁆ = -((2 * c : R) • eOddComplGen R n) := by
  rw [eOne_def, eOddComplGen_def]
  have h0 : n + 0 = n := by ring
  simp [add_lie, h0, smul_sub, smul_smul, mul_comm]
  abel

/-- For $X \in \mathcal{G}_{2n+1}$,
$\left[E^{(1)}, X\right] = 0 \iff \exists a \in R, X = a E^{(2n+1)}$
(eq. (7)). -/
theorem lie_eOne_eq_zero_iff_mem_oddGrade {n : ℤ} {X : LoopMat R}
    (hX : X ∈ principalGradeSubmodule R (2 * n + 1)) :
    ⁅eOne R, X⁆ = 0 ↔ ∃ a : R, X = a • eOddKernelGen R n := by
  constructor
  · intro hlie
    rw [mem_principalGradeSubmodule_two_mul_add_one_iff] at hX
    rcases hX with ⟨a, b, rfl⟩
    rw [lie_eOne_oddGrade, smul_hGen_eq_zero_iff, sub_eq_zero] at hlie
    subst hlie
    exact ⟨b, by simp [eOddKernelGen_def, smul_add]⟩
  · rintro ⟨a, rfl⟩
    rw [lie_smul, lie_eOne_eOddKernelGen, smul_zero]

/-- In an even graded subspace $\mathcal{G}_{2n}$ over a torsion-free ring (`NoZeroDivisors R`,
`NeZero (2 : R)`), the only element commuting with $E^{(1)}$ is $0$
(eq. (7)). -/
theorem lie_eOne_eq_zero_iff_of_mem_evenGrade [NoZeroDivisors R] [NeZero (2 : R)]
    {n : ℤ} {X : LoopMat R} (hX : X ∈ principalGradeSubmodule R (2 * n)) :
    ⁅eOne R, X⁆ = 0 ↔ X = 0 := by
  rw [mem_principalGradeSubmodule_two_mul_iff] at hX
  rcases hX with ⟨c, rfl⟩
  rw [lie_eOne_evenGrade, neg_eq_zero, eOddComplGen_def, smul_sub, sub_eq_add_neg,
    ← neg_smul, smul_ePosGen_add_smul_eNegGen_eq_zero_iff, smul_hGen_eq_zero_iff]
  simp [mul_eq_zero, NeZero.ne (2 : R)]

/-- Full homogeneous characterization of $\mathcal{K}_E$ (eq. (7), and
Section 2 vacuum theorem eq. (21)): a non-zero homogeneous element $D \in \mathcal{G}_a$ commutes
with $E^{(1)}$ if and only if $a = 2n + 1$ is odd and $D$ is a non-zero multiple of
$E^{(2n+1)} = E_\alpha^{(n)} + E_{-\alpha}^{(n+1)}$. -/
theorem lie_eOne_eq_zero_of_mem_principalGradeSubmodule_iff [NoZeroDivisors R] [NeZero (2 : R)]
    {a : ℤ} {D : LoopMat R} (hD : D ∈ principalGradeSubmodule R a) (hDne : D ≠ 0) :
    ⁅eOne R, D⁆ = 0 ↔ a % 2 ≠ 0 ∧ ∃ c : R, c ≠ 0 ∧ D = c • eOddKernelGen R ((a - 1) / 2) := by
  rcases Int.emod_two_eq_zero_or_one a with hmod | hmod
  · have ha : a = 2 * (a / 2) := by omega
    rw [ha] at hD
    simp only [hmod, ne_eq, not_true_eq_false, false_and, iff_false]
    rw [lie_eOne_eq_zero_iff_of_mem_evenGrade hD]
    exact hDne
  · have ha : a = 2 * ((a - 1) / 2) + 1 := by omega
    have hmod_ne : a % 2 ≠ 0 := by omega
    simp only [hmod_ne, ne_eq, not_false_eq_true, true_and]
    rw [ha] at hD
    rw [lie_eOne_eq_zero_iff_mem_oddGrade hD]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_, rfl⟩
      rintro rfl
      exact hDne (zero_smul R _)
    · rintro ⟨c, _, rfl⟩
      exact ⟨c, rfl⟩

/-! ### 5. Homogeneous Centralizer Lemmas for $h^{(0)}$ and $E_{-\alpha}^{(0)}$ -/

/-- Homogeneous centralizer of $h^{(0)}$ (Section 2 vacuum theorem eq. (20)): a non-zero
homogeneous element $D \in \mathcal{G}_a$ commutes with $v_0 h^{(0)}$ ($v_0 \neq 0$) if and only
if $a = 2n$ is even (and $D \in \mathcal{G}_{2n}$). -/
theorem lie_smul_hGen_zero_eq_zero_iff [NoZeroDivisors R] [NeZero (2 : R)]
    {v₀ : R} (hv₀ : v₀ ≠ 0) {a : ℤ} {D : LoopMat R}
    (hD : D ∈ principalGradeSubmodule R a) (hDne : D ≠ 0) :
    ⁅v₀ • hGen R 0, D⁆ = 0 ↔ a % 2 = 0 := by
  rcases Int.emod_two_eq_zero_or_one a with hmod | hmod
  · simp only [hmod, iff_true]
    have ha : a = 2 * (a / 2) := by omega
    rw [ha, mem_principalGradeSubmodule_two_mul_iff] at hD
    rcases hD with ⟨c, rfl⟩
    rw [smul_lie, lie_smul, lie_hGen_hGen, smul_zero, smul_zero]
  · have hmod_ne : a % 2 ≠ 0 := by omega
    simp only [hmod_ne, iff_false]
    have ha : a = 2 * ((a - 1) / 2) + 1 := by omega
    rw [ha, mem_principalGradeSubmodule_two_mul_add_one_iff] at hD
    rcases hD with ⟨c₁, c₂, rfl⟩
    rw [lie_add, smul_lie, smul_lie, lie_smul, lie_smul, lie_hGen_ePosGen, lie_hGen_eNegGen,
      zero_add, zero_add, smul_neg, smul_neg, ← neg_smul,
      smul_smul, smul_smul, smul_smul, smul_smul, smul_ePosGen_add_smul_eNegGen_eq_zero_iff]
    rintro ⟨h1, h2⟩
    have h2ne : (2 : R) ≠ 0 := NeZero.ne (2 : R)
    have hc₁ : c₁ = 0 := by
      rcases mul_eq_zero.mp h1 with h1' | h1'
      · rcases mul_eq_zero.mp h1' with h1'' | h1''
        · exact (hv₀ h1'').elim
        · exact h1''
      · exact (h2ne h1').elim
    have hc₂ : c₂ = 0 := by
      rcases mul_eq_zero.mp h2 with h2' | h2'
      · rcases mul_eq_zero.mp h2' with h2'' | h2''
        · exact (hv₀ (neg_eq_zero.mp h2'')).elim
        · exact h2''
      · exact (h2ne h2').elim
    apply hDne
    simp [hc₁, hc₂]

/-- Homogeneous centralizer of $J E_{-\alpha}^{(0)}$ (Section 3 odd-flow selection theorem,
eq. `\label{lowestkdv}`, lines 312–315): for $J \neq 0$, a non-zero homogeneous element
$\mathcal{D} \in \mathcal{G}_a$ commutes with $J E_{-\alpha}^{(0)}$ if and only if $a$ is odd
and $\mathcal{D}$ is a non-zero scalar multiple of $E_{-\alpha}^{((a - 1)/2 + 1)}$. -/
theorem lie_smul_eNegGen_zero_eq_zero_iff [NoZeroDivisors R] [NeZero (2 : R)]
    {J : R} (hJ : J ≠ 0) {a : ℤ} {D : LoopMat R}
    (hD : D ∈ principalGradeSubmodule R a) (hDne : D ≠ 0) :
    ⁅J • eNegGen R 0, D⁆ = 0 ↔
      a % 2 ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ D = b • eNegGen R ((a - 1) / 2 + 1) := by
  rcases Int.emod_two_eq_zero_or_one a with hmod | hmod
  · simp only [hmod, ne_eq, not_true_eq_false, false_and, iff_false]
    have ha : a = 2 * (a / 2) := by omega
    rw [ha, mem_principalGradeSubmodule_two_mul_iff] at hD
    rcases hD with ⟨c, rfl⟩
    rw [smul_lie, lie_smul, lie_eNegGen_hGen, add_zero, smul_smul, smul_smul,
      smul_eNegGen_eq_zero_iff]
    intro h
    have h2ne : (2 : R) ≠ 0 := NeZero.ne (2 : R)
    have hc : c = 0 := by
      rcases mul_eq_zero.mp h with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact (hJ h'').elim
        · exact h''
      · exact (h2ne h').elim
    apply hDne
    simp [hc]
  · have hmod_ne : a % 2 ≠ 0 := by omega
    simp only [hmod_ne, ne_eq, not_false_eq_true, true_and]
    have ha : a = 2 * ((a - 1) / 2) + 1 := by omega
    rw [ha, mem_principalGradeSubmodule_two_mul_add_one_iff] at hD
    rcases hD with ⟨c₁, c₂, rfl⟩
    rw [lie_add, smul_lie, smul_lie, lie_smul, lie_smul, lie_eNegGen_ePosGen, lie_eNegGen_eNegGen,
      add_zero, smul_zero, smul_zero, add_zero, smul_neg, smul_neg, ← neg_smul, smul_smul,
      smul_hGen_eq_zero_iff]
    constructor
    · intro h
      have hc₁ : c₁ = 0 := by
        rcases mul_eq_zero.mp h with h' | h'
        · exact (hJ (neg_eq_zero.mp h')).elim
        · exact h'
      subst hc₁
      rw [zero_smul, zero_add] at hDne ⊢
      refine ⟨c₂, ?_, rfl⟩
      rintro rfl
      exact hDne (zero_smul R _)
    · rintro ⟨b, _, hEq⟩
      have h01 := congrArg (fun M : LoopMat R ↦ (M 0 1).coeff ((a - 1) / 2)) hEq
      simp only [Matrix.add_apply, Matrix.smul_apply, ePosGen_zero_one, eNegGen_zero_one,
        smul_zero, add_zero, coeff_smul_T, ↓reduceIte] at h01
      have hc₁ : c₁ = 0 := by simpa using h01
      simp [hc₁]

/-! ### 6. Spectral Parameter Evaluation to $2 \times 2$ Matrices -/

/-- Evaluates a loop matrix $X \in \mathrm{Matrix}(\mathrm{Fin}\ 2, \mathrm{Fin}\ 2, R[T;T^{-1}])$
at an invertible spectral parameter $\lambda = u \in R^\times$ via `TauCeti.laurentEval u`. -/
def evalSpectral (u : Rˣ) (X : LoopMat R) : Matrix (Fin 2) (Fin 2) R :=
  X.map (TauCeti.laurentEval u)

theorem evalSpectral_def (u : Rˣ) (X : LoopMat R) :
    evalSpectral u X = X.map (TauCeti.laurentEval u) := by rfl

@[simp]
theorem evalSpectral_apply (u : Rˣ) (X : LoopMat R) (i j : Fin 2) :
    evalSpectral u X i j = TauCeti.laurentEval u (X i j) := by rfl

@[simp]
theorem evalSpectral_zero (u : Rˣ) :
    evalSpectral u (0 : LoopMat R) = 0 := by
  ext i j
  simp

@[simp]
theorem evalSpectral_add (u : Rˣ) (X Y : LoopMat R) :
    evalSpectral u (X + Y) = evalSpectral u X + evalSpectral u Y := by
  ext i j
  simp

@[simp]
theorem evalSpectral_sub (u : Rˣ) (X Y : LoopMat R) :
    evalSpectral u (X - Y) = evalSpectral u X - evalSpectral u Y := by
  ext i j
  simp

@[simp]
theorem evalSpectral_neg (u : Rˣ) (X : LoopMat R) :
    evalSpectral u (-X) = -evalSpectral u X := by
  ext i j
  simp

@[simp]
theorem evalSpectral_smul (u : Rˣ) (c : R) (X : LoopMat R) :
    evalSpectral u (c • X) = c • evalSpectral u X := by
  ext i j
  simp

@[simp]
theorem evalSpectral_mul (u : Rˣ) (X Y : LoopMat R) :
    evalSpectral u (X * Y) = evalSpectral u X * evalSpectral u Y := by
  ext i j
  simp [evalSpectral_def, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem evalSpectral_lie (u : Rˣ) (X Y : LoopMat R) :
    evalSpectral u ⁅X, Y⁆ = ⁅evalSpectral u X, evalSpectral u Y⁆ := by
  change evalSpectral u (X * Y - Y * X) =
    evalSpectral u X * evalSpectral u Y - evalSpectral u Y * evalSpectral u X
  rw [evalSpectral_sub, evalSpectral_mul, evalSpectral_mul]

@[simp]
theorem evalSpectral_matrixTwo (u : Rˣ) (a b c d : R[T;T⁻¹]) :
    evalSpectral u (matrixTwo a b c d) =
      matrixTwo (TauCeti.laurentEval u a) (TauCeti.laurentEval u b)
        (TauCeti.laurentEval u c) (TauCeti.laurentEval u d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixTwo_def]

@[simp]
theorem evalSpectral_hGen (u : Rˣ) (m : ℤ) :
    evalSpectral u (hGen R m) =
      matrixTwo ((u ^ m : Rˣ) : R) 0 0 (-((u ^ m : Rˣ) : R)) := by
  simp [hGen_def, TauCeti.laurentEval_T]

@[simp]
theorem evalSpectral_ePosGen (u : Rˣ) (m : ℤ) :
    evalSpectral u (ePosGen R m) =
      matrixTwo 0 ((u ^ m : Rˣ) : R) 0 0 := by
  simp [ePosGen_def, TauCeti.laurentEval_T]

@[simp]
theorem evalSpectral_eNegGen (u : Rˣ) (m : ℤ) :
    evalSpectral u (eNegGen R m) =
      matrixTwo 0 0 ((u ^ m : Rˣ) : R) 0 := by
  simp [eNegGen_def, TauCeti.laurentEval_T]

@[simp]
theorem evalSpectral_eOne (u : Rˣ) :
    evalSpectral u (eOne R) = matrixTwo 0 1 (u : R) 0 := by
  simp [eOne_def, matrixTwo_add]

end Papers.arxiv_2312_14349

end
