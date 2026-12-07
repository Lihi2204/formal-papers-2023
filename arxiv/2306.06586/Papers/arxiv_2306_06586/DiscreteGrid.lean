module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukun Yue, "Two novel numerical methods for
   gradient flows: generalizations of the Invariant Energy Quadratization method",
   arXiv:2306.06586 (v1), https://arxiv.org/abs/2306.06586. Original paper copyright (c) 2023
   Yukun Yue, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import Papers.arxiv_2306_06586.Convexification
public import Papers.arxiv_2306_06586.Functionalization

import Mathlib.Algebra.Order.Star.Real

/-!
# Two-Dimensional Periodic Grid Operators and Coupled IEC/IEF Block Systems

Two-dimensional $N \times N$ periodic finite-difference operators, discrete Green's identities,
coupled $3 \times 3$ IEC and $4 \times 4$ IEF block-matrix implementations, Schur-complement
reductions, and unconditional unique linear solvability for Invariant Energy Convexification (IEC)
and Invariant Energy Functionalization (IEF).

## Main declarations

* `Grid2D`, `gridSpacing2Pi`, `gridSpacing2Pi_pos`, `scaledPeriodicLaplacian2D`,
  `scaledPeriodicLaplacian2D_mulVec`, `isSymm_scaledPeriodicLaplacian2D`,
  `posSemidef_neg_scaledPeriodicLaplacian2D`, `gridInner`,
  `gridInner_neg_scaledPeriodicLaplacian2D`, `allenCahnGridOp`, `cahnHilliardGridOp`,
  `pointwiseMulMat`: 2D periodic finite-difference operators and discrete Green's identities.
* `iecBlockMatrix`, `iecBlockRHS`, `IsDiscreteIECStep`, `iecBlockMatrix_mulVec_eq_iff`,
  `iecSchurMatrix`, `iecSchurRHS`, `isDiscreteIECStep_iff_schur`, `isUnit_iecBlockMatrix`,
  `existsUnique_iecBlockMatrix_mulVec`, `existsUnique_iecBlockMatrix_allenCahn`,
  `existsUnique_iecBlockMatrix_cahnHilliard`: coupled $3 \times 3$ IEC block system,
  Schur-complement reduction, and unconditional unique linear solvability.
* `iefBlockMatrix`, `iefBlockRHS`, `IsDiscreteIEFStep`, `iefBlockMatrix_mulVec_eq_iff`,
  `iefSchurMatrix`, `iefSchurRHS`, `isDiscreteIEFStep_iff_schur`, `isUnit_iefBlockMatrix`,
  `existsUnique_iefBlockMatrix_mulVec`, `existsUnique_iefBlockMatrix_allenCahn`,
  `existsUnique_iefBlockMatrix_cahnHilliard`: coupled $4 \times 4$ IEF block system,
  Schur-complement reduction, and unconditional unique linear solvability.

## Source correspondence

* `main.tex` (`arXiv:2306.06586v1`):
  * Section 2.2, eqs. (2.4a)–(2.4c), (2.5), Remark 2.1 (`main.tex:258–296`):
    `IsDiscreteIECStep`, `iecBlockMatrix`, `iecBlockRHS`, `iecBlockMatrix_mulVec_eq_iff`,
    `iecSchurMatrix`, `iecSchurRHS`, `isDiscreteIECStep_iff_schur`, `isUnit_iecBlockMatrix`,
    `existsUnique_iecBlockMatrix_mulVec`.
  * Section 3.2, eqs. (3.3a)–(3.3d), (3.5) (`main.tex:439–484`): `IsDiscreteIEFStep`,
    `iefBlockMatrix`, `iefBlockRHS`, `iefBlockMatrix_mulVec_eq_iff`, `iefSchurMatrix`,
    `iefSchurRHS`, `isDiscreteIEFStep_iff_schur`, `isUnit_iefBlockMatrix`,
    `existsUnique_iefBlockMatrix_mulVec`.
  * Section 4, eqs. (4.2a)–(4.2b), (4.3a)–(4.3b) (`main.tex:614–636`): `allenCahnGridOp`,
    `cahnHilliardGridOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix Set Topology
open scoped BigOperators ContDiff

namespace Papers.arxiv_2306_06586

/-! ### 1. Two-Dimensional Periodic Grid Operators and Coupled Block Systems -/

section GridOperators

/-- Two-dimensional $N \times N$ periodic finite-difference grid `ZMod N × ZMod N`. -/
abbrev Grid2D (N : ℕ) := ZMod N × ZMod N

/-- Uniform mesh spacing $h = 2\pi / N$ for $[0, 2\pi]^2$. -/
@[expose]
def gridSpacing2Pi (N : ℕ) : ℝ := 2 * Real.pi / N

theorem gridSpacing2Pi_def (N : ℕ) : gridSpacing2Pi N = 2 * Real.pi / N := rfl

/-- Strict positivity of `gridSpacing2Pi N` for `[NeZero N]`. -/
theorem gridSpacing2Pi_pos (N : ℕ) [NeZero N] : 0 < gridSpacing2Pi N :=
  div_pos (mul_pos zero_lt_two Real.pi_pos) (Nat.cast_pos.mpr (NeZero.pos N))

/-- Negative-semidefinite scaled 2D periodic discrete Laplacian
$\Delta_h = -h^{-2} L_{2\mathrm{D}}$. -/
@[expose]
def scaledPeriodicLaplacian2D (N : ℕ) [NeZero N] (h : ℝ) : Matrix (Grid2D N) (Grid2D N) ℝ :=
  -(1 / h ^ 2) • Matrix.periodicLaplacian2D N

theorem scaledPeriodicLaplacian2D_def (N : ℕ) [NeZero N] (h : ℝ) :
    scaledPeriodicLaplacian2D N h = -(1 / h ^ 2) • Matrix.periodicLaplacian2D N := rfl

/-- Five-point finite-difference stencil of `scaledPeriodicLaplacian2D N h`. -/
theorem scaledPeriodicLaplacian2D_mulVec (N : ℕ) [NeZero N] (h : ℝ) (u : Grid2D N → ℝ)
    (i j : ZMod N) :
    (scaledPeriodicLaplacian2D N h *ᵥ u) (i, j) =
      (u (i, j + 1) + u (i, j - 1) + u (i + 1, j) + u (i - 1, j) - 4 * u (i, j)) / h ^ 2 := by
  rw [scaledPeriodicLaplacian2D_def, neg_smul, neg_mulVec, smul_mulVec, Pi.neg_apply,
    Pi.smul_apply, Matrix.periodicLaplacian2D_mulVec, smul_eq_mul]; ring

/-- Symmetry of `scaledPeriodicLaplacian2D N h`. -/
theorem isSymm_scaledPeriodicLaplacian2D (N : ℕ) [NeZero N] (h : ℝ) :
    (scaledPeriodicLaplacian2D N h).IsSymm := by
  rw [scaledPeriodicLaplacian2D_def, neg_smul]
  exact ((Matrix.isSymm_periodicLaplacian2D N).smul _).neg

/-- Negative semidefiniteness `(-scaledPeriodicLaplacian2D N h).PosSemidef`. -/
theorem posSemidef_neg_scaledPeriodicLaplacian2D (N : ℕ) [NeZero N] (h : ℝ) :
    (-scaledPeriodicLaplacian2D N h).PosSemidef := by
  rw [scaledPeriodicLaplacian2D_def, neg_smul, neg_neg]
  exact (Matrix.posSemidef_periodicLaplacian2D N).smul (by positivity)

@[simp, grind =]
theorem sum_scaledPeriodicLaplacian2D_mulVec (N : ℕ) [NeZero N] (h : ℝ) (u : Grid2D N → ℝ) :
    ∑ p : Grid2D N, (scaledPeriodicLaplacian2D N h *ᵥ u) p = 0 := by
  rw [scaledPeriodicLaplacian2D_def, neg_smul, neg_mulVec, smul_mulVec]
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Matrix.sum_periodicLaplacian2D_mulVec, mul_zero, neg_zero]

@[simp] theorem scaledPeriodicLaplacian2D_mulVec_const (N : ℕ) [NeZero N] (h c : ℝ) :
    scaledPeriodicLaplacian2D N h *ᵥ (fun _ ↦ c) = 0 := by
  rw [scaledPeriodicLaplacian2D_def, neg_smul, neg_mulVec, smul_mulVec,
    Matrix.periodicLaplacian2D_mulVec_const, smul_zero, neg_zero]

/-- Weighted discrete $L^2$ inner product $\langle u, v \rangle_h = h^2 (u \cdot v)$. -/
@[expose]
def gridInner {N : ℕ} [NeZero N] (h : ℝ) (u v : Grid2D N → ℝ) : ℝ := h ^ 2 * (u ⬝ᵥ v)

theorem gridInner_def {N : ℕ} [NeZero N] (h : ℝ) (u v : Grid2D N → ℝ) :
    gridInner h u v = h ^ 2 * (u ⬝ᵥ v) := rfl

theorem gridInner_comm {N : ℕ} [NeZero N] (h : ℝ) (u v : Grid2D N → ℝ) :
    gridInner h u v = gridInner h v u := by rw [gridInner_def, gridInner_def, dotProduct_comm]

/-- Nonnegativity of `gridInner h u u`. -/
theorem gridInner_self_nonneg {N : ℕ} [NeZero N] (h : ℝ) (u : Grid2D N → ℝ) :
    0 ≤ gridInner h u u := by
  rw [gridInner_def]; exact mul_nonneg (sq_nonneg h) (dotProduct_self_star_nonneg u)

/-- Discrete Dirichlet energy identity for `scaledPeriodicLaplacian2D N h` ($h \ne 0$). -/
theorem gridInner_neg_scaledPeriodicLaplacian2D {N : ℕ} [NeZero N] {h : ℝ} (hh : h ≠ 0)
    (u : Grid2D N → ℝ) :
    gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ u)) u =
      ∑ p : Grid2D N,
        ((Matrix.periodicDiffX N *ᵥ u) p ^ 2 + (Matrix.periodicDiffY N *ᵥ u) p ^ 2) := by
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  rw [gridInner_def, scaledPeriodicLaplacian2D_def, neg_smul, neg_mulVec, neg_neg, smul_mulVec,
    smul_dotProduct, smul_eq_mul, dotProduct_comm, Matrix.dotProduct_periodicLaplacian2D_mulVec]
  field_simp [hh2]

/-- Discrete Allen–Cahn mobility operator $\mathcal{G}_h = -M I$. -/
@[expose]
def allenCahnGridOp (N : ℕ) (M : ℝ) : Matrix (Grid2D N) (Grid2D N) ℝ :=
  (-M) • (1 : Matrix (Grid2D N) (Grid2D N) ℝ)

theorem allenCahnGridOp_def (N : ℕ) (M : ℝ) :
    allenCahnGridOp N M = (-M) • (1 : Matrix (Grid2D N) (Grid2D N) ℝ) := rfl

@[simp, grind =] theorem allenCahnGridOp_mulVec (N : ℕ) [NeZero N] (M : ℝ) (u : Grid2D N → ℝ) :
    allenCahnGridOp N M *ᵥ u = (-M) • u := by rw [allenCahnGridOp_def, smul_mulVec, one_mulVec]

/-- Symmetry of `allenCahnGridOp N M`. -/
theorem isSymm_allenCahnGridOp (N : ℕ) (M : ℝ) : (allenCahnGridOp N M).IsSymm :=
  isSymm_one.smul (-M)

/-- Negative semidefiniteness of `allenCahnGridOp N M` for $M \ge 0$. -/
theorem posSemidef_neg_allenCahnGridOp (N : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    (-allenCahnGridOp N M).PosSemidef := by
  rw [allenCahnGridOp_def, neg_smul, neg_neg]; exact PosDef.one.posSemidef.smul hM

/-- Discrete Cahn–Hilliard mobility operator $\mathcal{G}_h = M \Delta_h$. -/
@[expose]
def cahnHilliardGridOp (N : ℕ) [NeZero N] (h M : ℝ) : Matrix (Grid2D N) (Grid2D N) ℝ :=
  M • scaledPeriodicLaplacian2D N h

theorem cahnHilliardGridOp_def (N : ℕ) [NeZero N] (h M : ℝ) :
    cahnHilliardGridOp N h M = M • scaledPeriodicLaplacian2D N h := rfl

@[simp, grind =]
theorem cahnHilliardGridOp_mulVec (N : ℕ) [NeZero N] (h M : ℝ) (u : Grid2D N → ℝ) :
    cahnHilliardGridOp N h M *ᵥ u = M • (scaledPeriodicLaplacian2D N h *ᵥ u) :=
  smul_mulVec M _ u

/-- Symmetry of `cahnHilliardGridOp N h M`. -/
theorem isSymm_cahnHilliardGridOp (N : ℕ) [NeZero N] (h M : ℝ) :
    (cahnHilliardGridOp N h M).IsSymm := (isSymm_scaledPeriodicLaplacian2D N h).smul M

/-- Negative semidefiniteness of `cahnHilliardGridOp N h M` for $M \ge 0$. -/
theorem posSemidef_neg_cahnHilliardGridOp (N : ℕ) [NeZero N] (h : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    (-cahnHilliardGridOp N h M).PosSemidef := by
  rw [cahnHilliardGridOp_def, ← smul_neg]
  exact (posSemidef_neg_scaledPeriodicLaplacian2D N h).smul hM

@[grind =]
theorem sum_cahnHilliardGridOp_mulVec (N : ℕ) [NeZero N] (h M : ℝ) (u : Grid2D N → ℝ) :
    ∑ p : Grid2D N, (cahnHilliardGridOp N h M *ᵥ u) p = 0 := by
  rw [cahnHilliardGridOp_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_scaledPeriodicLaplacian2D_mulVec,
    mul_zero]

/-- Pointwise multiplication diagonal matrix $\tilde{P} = \mathrm{diag}(P)$ on `Grid2D N`. -/
@[expose]
def pointwiseMulMat {N : ℕ} (P : Grid2D N → ℝ) : Matrix (Grid2D N) (Grid2D N) ℝ :=
  Matrix.diagonal P

theorem pointwiseMulMat_def {N : ℕ} (P : Grid2D N → ℝ) :
    pointwiseMulMat P = Matrix.diagonal P := rfl

@[simp, grind =] theorem pointwiseMulMat_apply {N : ℕ} (P : Grid2D N → ℝ) (p q : Grid2D N) :
    pointwiseMulMat P p q = if p = q then P p else 0 := rfl

@[simp, grind =] theorem pointwiseMulMat_mulVec {N : ℕ} [NeZero N] (P v : Grid2D N → ℝ) :
    pointwiseMulMat P *ᵥ v = P * v := by
  ext p; rw [pointwiseMulMat_def, mulVec_diagonal, Pi.mul_apply]

/-- Symmetry of `pointwiseMulMat P`. -/
theorem isSymm_pointwiseMulMat {N : ℕ} (P : Grid2D N → ℝ) : (pointwiseMulMat P).IsSymm :=
  isSymm_diagonal P

/-- Positive semidefiniteness of `pointwiseMulMat P` when `P ≥ 0` pointwise. -/
theorem posSemidef_pointwiseMulMat {N : ℕ} {P : Grid2D N → ℝ} (hP : ∀ p, 0 ≤ P p) :
    (pointwiseMulMat P).PosSemidef := PosSemidef.diagonal hP

@[simp, grind =]
theorem pointwiseMulMat_mul_pointwiseMulMat {N : ℕ} [NeZero N] (P Q : Grid2D N → ℝ) :
    pointwiseMulMat P * pointwiseMulMat Q = pointwiseMulMat (P * Q) := by
  rw [pointwiseMulMat_def, pointwiseMulMat_def, pointwiseMulMat_def, diagonal_mul_diagonal]; rfl

end GridOperators

section BlockSystemsAndSolvability

/-- Coupled $3 \times 3$ block matrix for the discrete IEC step on `Fin 3 × Grid2D N`. -/
@[expose]
def iecBlockMatrix {N : ℕ} [NeZero N] (Δt h ε α L : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (P_old : Grid2D N → ℝ) :
    Matrix (Fin 3 × Grid2D N) (Fin 3 × Grid2D N) ℝ :=
  Matrix.of fun (i, p) (j, q) ↦ match i, j with
    | 0, 0 => ((1 / Δt) • (1 : Matrix (Grid2D N) (Grid2D N) ℝ)) p q | 0, 1 => (-G) p q | 0, 2 => 0
    | 1, 0 => (ε ^ 2 • scaledPeriodicLaplacian2D N h) p q
    | 1, 1 => (1 : Matrix (Grid2D N) (Grid2D N) ℝ) p q
    | 1, 2 => (-(α * L) • pointwiseMulMat P_old) p q
    | 2, 0 => (-pointwiseMulMat P_old) p q | 2, 1 => 0
    | 2, 2 => (1 : Matrix (Grid2D N) (Grid2D N) ℝ) p q

theorem iecBlockMatrix_def {N : ℕ} [NeZero N] (Δt h ε α L : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (P_old : Grid2D N → ℝ) :
    iecBlockMatrix Δt h ε α L G P_old = Matrix.of fun (i, p) (j, q) ↦ match i, j with
      | 0, 0 => ((1 / Δt) • (1 : Matrix (Grid2D N) (Grid2D N) ℝ)) p q
      | 0, 1 => (-G) p q | 0, 2 => 0
      | 1, 0 => (ε ^ 2 • scaledPeriodicLaplacian2D N h) p q
      | 1, 1 => (1 : Matrix (Grid2D N) (Grid2D N) ℝ) p q
      | 1, 2 => (-(α * L) • pointwiseMulMat P_old) p q
      | 2, 0 => (-pointwiseMulMat P_old) p q | 2, 1 => 0
      | 2, 2 => (1 : Matrix (Grid2D N) (Grid2D N) ℝ) p q := rfl

/-- Right-hand side vector for `iecBlockMatrix` on `Fin 3 × Grid2D N`. -/
@[expose]
def iecBlockRHS {N : ℕ} (Δt α L : ℝ) (c_deriv : ℝ → ℝ)
    (φ_old r_old P_old : Grid2D N → ℝ) : Fin 3 × Grid2D N → ℝ
  | (0, p) => (1 / Δt) * φ_old p
  | (1, p) => c_deriv (r_old p) * P_old p - α * L * r_old p * P_old p
  | (2, p) => r_old p - P_old p * φ_old p

theorem iecBlockRHS_def {N : ℕ} (Δt α L : ℝ) (c_deriv : ℝ → ℝ)
    (φ_old r_old P_old : Grid2D N → ℝ) (idx : Fin 3 × Grid2D N) :
    iecBlockRHS Δt α L c_deriv φ_old r_old P_old idx = match idx with
      | (0, p) => (1 / Δt) * φ_old p
      | (1, p) => c_deriv (r_old p) * P_old p - α * L * r_old p * P_old p
      | (2, p) => r_old p - P_old p * φ_old p := rfl

@[simp, grind =] theorem iecBlockRHS_zero {N : ℕ} (Δt α L : ℝ) (c_deriv : ℝ → ℝ)
    (φ_old r_old P_old : Grid2D N → ℝ) (p : Grid2D N) :
    iecBlockRHS Δt α L c_deriv φ_old r_old P_old (0, p) = (1 / Δt) * φ_old p := rfl
@[simp, grind =] theorem iecBlockRHS_one {N : ℕ} (Δt α L : ℝ) (c_deriv : ℝ → ℝ)
    (φ_old r_old P_old : Grid2D N → ℝ) (p : Grid2D N) :
    iecBlockRHS Δt α L c_deriv φ_old r_old P_old (1, p) =
      c_deriv (r_old p) * P_old p - α * L * r_old p * P_old p := rfl
@[simp, grind =] theorem iecBlockRHS_two {N : ℕ} (Δt α L : ℝ) (c_deriv : ℝ → ℝ)
    (φ_old r_old P_old : Grid2D N → ℝ) (p : Grid2D N) :
    iecBlockRHS Δt α L c_deriv φ_old r_old P_old (2, p) = r_old p - P_old p * φ_old p := rfl

/-- Three-equation discrete IEC step predicate on `Grid2D N`. -/
@[expose]
def IsDiscreteIECStep {N : ℕ} [NeZero N] (Δt h ε α L : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (c_deriv : ℝ → ℝ)
    (φ_old r_old P_old φ_new μ_new r_new : Grid2D N → ℝ) : Prop :=
  (∀ p, (φ_new p - φ_old p) / Δt = (G *ᵥ μ_new) p) ∧
  (∀ p, μ_new p = -(ε ^ 2 * (scaledPeriodicLaplacian2D N h *ᵥ φ_new) p) +
    (c_deriv (r_old p) + α * L * (r_new p - r_old p)) * P_old p) ∧
  (∀ p, r_new p - r_old p = P_old p * (φ_new p - φ_old p))

theorem isDiscreteIECStep_def {N : ℕ} [NeZero N] (Δt h ε α L : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (c_deriv : ℝ → ℝ)
    (φ_old r_old P_old φ_new μ_new r_new : Grid2D N → ℝ) :
    IsDiscreteIECStep Δt h ε α L G c_deriv φ_old r_old P_old φ_new μ_new r_new =
      ((∀ p, (φ_new p - φ_old p) / Δt = (G *ᵥ μ_new) p) ∧
      (∀ p, μ_new p = -(ε ^ 2 * (scaledPeriodicLaplacian2D N h *ᵥ φ_new) p) +
        (c_deriv (r_old p) + α * L * (r_new p - r_old p)) * P_old p) ∧
      (∀ p, r_new p - r_old p = P_old p * (φ_new p - φ_old p))) := rfl

@[simp, grind =] theorem isDiscreteIECStep_iff {N : ℕ} [NeZero N] {Δt h ε α L : ℝ}
    {G : Matrix (Grid2D N) (Grid2D N) ℝ} {c_deriv : ℝ → ℝ}
    {φ_old r_old P_old φ_new μ_new r_new : Grid2D N → ℝ} :
    IsDiscreteIECStep Δt h ε α L G c_deriv φ_old r_old P_old φ_new μ_new r_new ↔
      (∀ p, (φ_new p - φ_old p) / Δt = (G *ᵥ μ_new) p) ∧
      (∀ p, μ_new p = -(ε ^ 2 * (scaledPeriodicLaplacian2D N h *ᵥ φ_new) p) +
        (c_deriv (r_old p) + α * L * (r_new p - r_old p)) * P_old p) ∧
      (∀ p, r_new p - r_old p = P_old p * (φ_new p - φ_old p)) := Iff.rfl

private lemma iecBlockMatrix_mulVec_zero {N : ℕ} [NeZero N] (Δt h ε α L : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (P_old : Grid2D N → ℝ)
    (X : Fin 3 × Grid2D N → ℝ) (p : Grid2D N) :
    (iecBlockMatrix Δt h ε α L G P_old *ᵥ X) (0, p) =
      (1 / Δt) * X (0, p) - (G *ᵥ fun q ↦ X (1, q)) p := by
  change ∑ z : Fin 3 × Grid2D N, iecBlockMatrix Δt h ε α L G P_old (0, p) z * X z = _
  rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_three]
  simp only [iecBlockMatrix_def, of_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.neg_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero]; rfl

private lemma iecBlockMatrix_mulVec_one {N : ℕ} [NeZero N] (Δt h ε α L : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (P_old : Grid2D N → ℝ)
    (X : Fin 3 × Grid2D N → ℝ) (p : Grid2D N) :
    (iecBlockMatrix Δt h ε α L G P_old *ᵥ X) (1, p) =
      ε ^ 2 * (scaledPeriodicLaplacian2D N h *ᵥ fun q ↦ X (0, q)) p + X (1, p) -
        α * L * P_old p * X (2, p) := by
  change ∑ z : Fin 3 × Grid2D N, iecBlockMatrix Δt h ε α L G P_old (1, p) z * X z = _
  rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_three]
  simp only [iecBlockMatrix_def, of_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.neg_apply,
    pointwiseMulMat_apply, smul_eq_mul, mul_ite, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
  change ε ^ 2 * (scaledPeriodicLaplacian2D N h *ᵥ fun q ↦ X (0, q)) p + X (1, p) +
      -(α * L) * (P_old p * X (2, p)) = _; ring

private lemma iecBlockMatrix_mulVec_two {N : ℕ} [NeZero N] (Δt h ε α L : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (P_old : Grid2D N → ℝ)
    (X : Fin 3 × Grid2D N → ℝ) (p : Grid2D N) :
    (iecBlockMatrix Δt h ε α L G P_old *ᵥ X) (2, p) = -P_old p * X (0, p) + X (2, p) := by
  change ∑ z : Fin 3 × Grid2D N, iecBlockMatrix Δt h ε α L G P_old (2, p) z * X z = _
  rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_three]
  simp only [iecBlockMatrix_def, of_apply, Matrix.one_apply, Matrix.neg_apply,
    pointwiseMulMat_apply, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero]

/-- Exact equivalence between `iecBlockMatrix ... *ᵥ X = iecBlockRHS ...` and
`IsDiscreteIECStep`. -/
theorem iecBlockMatrix_mulVec_eq_iff {N : ℕ} [NeZero N] {Δt : ℝ} (hΔt : Δt ≠ 0)
    (h ε α L : ℝ) (G : Matrix (Grid2D N) (Grid2D N) ℝ) (c_deriv : ℝ → ℝ)
    (φ_old r_old P_old : Grid2D N → ℝ) (X : Fin 3 × Grid2D N → ℝ) :
    iecBlockMatrix Δt h ε α L G P_old *ᵥ X = iecBlockRHS Δt α L c_deriv φ_old r_old P_old ↔
      IsDiscreteIECStep Δt h ε α L G c_deriv φ_old r_old P_old
        (fun p ↦ X (0, p)) (fun p ↦ X (1, p)) (fun p ↦ X (2, p)) := by
  rw [isDiscreteIECStep_iff]
  refine ⟨fun hmat ↦ ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  · have hp := congrFun hmat (0, p)
    rw [iecBlockMatrix_mulVec_zero, iecBlockRHS_zero] at hp; field_simp [hΔt] at hp ⊢; linarith
  · have hp := congrFun hmat (1, p); rw [iecBlockMatrix_mulVec_one, iecBlockRHS_one] at hp; linarith
  · have hp := congrFun hmat (2, p); rw [iecBlockMatrix_mulVec_two, iecBlockRHS_two] at hp; linarith
  · ext ⟨i, p⟩; fin_cases i
    · change (iecBlockMatrix Δt h ε α L G P_old *ᵥ X) (0, p) =
        iecBlockRHS Δt α L c_deriv φ_old r_old P_old (0, p)
      rw [iecBlockMatrix_mulVec_zero, iecBlockRHS_zero]
      have hp := h0 p; field_simp [hΔt] at hp ⊢; linarith
    · change (iecBlockMatrix Δt h ε α L G P_old *ᵥ X) (1, p) =
        iecBlockRHS Δt α L c_deriv φ_old r_old P_old (1, p)
      rw [iecBlockMatrix_mulVec_one, iecBlockRHS_one]; linarith [h1 p]
    · change (iecBlockMatrix Δt h ε α L G P_old *ᵥ X) (2, p) =
        iecBlockRHS Δt α L c_deriv φ_old r_old P_old (2, p)
      rw [iecBlockMatrix_mulVec_two, iecBlockRHS_two]; linarith [h2 p]

/-- Schur-complement scalar matrix for the discrete IEC step on `Grid2D N`. -/
@[expose]
def iecSchurMatrix {N : ℕ} [NeZero N] (Δt h ε α L : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (P_old : Grid2D N → ℝ) : Matrix (Grid2D N) (Grid2D N) ℝ :=
  (1 + Δt • (G * (ε ^ 2 • scaledPeriodicLaplacian2D N h))) -
    (α * L * Δt) • (G * pointwiseMulMat (fun p ↦ P_old p ^ 2))

theorem iecSchurMatrix_def {N : ℕ} [NeZero N] (Δt h ε α L : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (P_old : Grid2D N → ℝ) :
    iecSchurMatrix Δt h ε α L G P_old =
      (1 + Δt • (G * (ε ^ 2 • scaledPeriodicLaplacian2D N h))) -
        (α * L * Δt) • (G * pointwiseMulMat (fun p ↦ P_old p ^ 2)) := rfl

/-- Schur-complement right-hand side vector for the discrete IEC step on `Grid2D N`. -/
@[expose]
def iecSchurRHS {N : ℕ} [NeZero N] (Δt α L : ℝ) (G : Matrix (Grid2D N) (Grid2D N) ℝ)
    (c_deriv : ℝ → ℝ) (φ_old r_old P_old : Grid2D N → ℝ) : Grid2D N → ℝ :=
  φ_old + Δt • (G *ᵥ fun p ↦ (c_deriv (r_old p) - α * L * P_old p * φ_old p) * P_old p)

theorem iecSchurRHS_def {N : ℕ} [NeZero N] (Δt α L : ℝ) (G : Matrix (Grid2D N) (Grid2D N) ℝ)
    (c_deriv : ℝ → ℝ) (φ_old r_old P_old : Grid2D N → ℝ) :
    iecSchurRHS Δt α L G c_deriv φ_old r_old P_old =
      φ_old + Δt • (G *ᵥ fun p ↦ (c_deriv (r_old p) - α * L * P_old p * φ_old p) * P_old p) := rfl

/-- Equivalence between `IsDiscreteIECStep` and the Schur-complement scalar equation. -/
theorem isDiscreteIECStep_iff_schur {N : ℕ} [NeZero N] {Δt : ℝ} (hΔt : Δt ≠ 0)
    (h ε α L : ℝ) (G : Matrix (Grid2D N) (Grid2D N) ℝ) (c_deriv : ℝ → ℝ)
    (φ_old r_old P_old φ_new μ_new r_new : Grid2D N → ℝ) :
    IsDiscreteIECStep Δt h ε α L G c_deriv φ_old r_old P_old φ_new μ_new r_new ↔
      iecSchurMatrix Δt h ε α L G P_old *ᵥ φ_new =
        iecSchurRHS Δt α L G c_deriv φ_old r_old P_old ∧
      (∀ p, r_new p = r_old p + P_old p * (φ_new p - φ_old p)) ∧
      (∀ p, μ_new p = -(ε ^ 2 * (scaledPeriodicLaplacian2D N h *ᵥ φ_new) p) +
        (c_deriv (r_old p) + α * L * (r_new p - r_old p)) * P_old p) := by
  rw [isDiscreteIECStep_iff]
  have hμ_eq : ∀ (hr : ∀ p, r_new p - r_old p = P_old p * (φ_new p - φ_old p))
      (hμ : ∀ p, μ_new p = -(ε ^ 2 * (scaledPeriodicLaplacian2D N h *ᵥ φ_new) p) +
        (c_deriv (r_old p) + α * L * (r_new p - r_old p)) * P_old p),
      G *ᵥ μ_new = -(ε ^ 2 • (G *ᵥ (scaledPeriodicLaplacian2D N h *ᵥ φ_new))) +
        (α * L) • (G *ᵥ (pointwiseMulMat (fun q ↦ P_old q ^ 2) *ᵥ φ_new)) +
        G *ᵥ fun q ↦ (c_deriv (r_old q) - α * L * P_old q * φ_old q) * P_old q := by
    intro hr hμ
    have hm : μ_new = -(ε ^ 2 • (scaledPeriodicLaplacian2D N h *ᵥ φ_new)) +
        (α * L) • (pointwiseMulMat (fun q ↦ P_old q ^ 2) *ᵥ φ_new) +
        fun q ↦ (c_deriv (r_old q) - α * L * P_old q * φ_old q) * P_old q := by
      ext q
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, pointwiseMulMat_mulVec, Pi.mul_apply,
        smul_eq_mul, hμ q, hr q]; ring
    rw [hm, mulVec_add, mulVec_add, mulVec_neg, mulVec_smul, mulVec_smul]
  refine ⟨fun ⟨hφ, hμ, hr⟩ ↦ ⟨?_, fun p ↦ by linarith [hr p], hμ⟩,
    fun ⟨hschur, hr', hμ⟩ ↦ ?_⟩
  · ext p; have hφp := hφ p; field_simp [hΔt] at hφp; rw [hμ_eq hr hμ] at hφp
    simp only [iecSchurMatrix_def, iecSchurRHS_def, sub_mulVec, add_mulVec, one_mulVec, smul_mulVec,
      ← mulVec_mulVec, mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul] at hφp ⊢; linarith
  · have hr : ∀ p, r_new p - r_old p = P_old p * (φ_new p - φ_old p) := fun p ↦ by linarith [hr' p]
    refine ⟨fun p ↦ ?_, hμ, hr⟩
    have hsp := congrFun hschur p
    simp only [iecSchurMatrix_def, iecSchurRHS_def, sub_mulVec, add_mulVec, one_mulVec, smul_mulVec,
      ← mulVec_mulVec, mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsp
    field_simp [hΔt]; rw [hμ_eq hr hμ]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; linarith

/-- Coupled $4 \times 4$ block matrix for the discrete IEF step on `Fin 4 × Grid2D N`. -/
@[expose]
def iefBlockMatrix {N : ℕ} [NeZero N] (Δt h ε : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (g_deriv : ℝ → ℝ) (r_old P_old : Grid2D N → ℝ) :
    Matrix (Fin 4 × Grid2D N) (Fin 4 × Grid2D N) ℝ :=
  Matrix.of fun (i, p) (j, q) ↦ match i, j with
    | 0, 0 => ((1 / Δt) • (1 : Matrix (Grid2D N) (Grid2D N) ℝ)) p q
    | 0, 1 => (-G) p q | 0, 2 => 0 | 0, 3 => 0
    | 1, 0 => (ε ^ 2 • scaledPeriodicLaplacian2D N h) p q
    | 1, 1 => (1 : Matrix (Grid2D N) (Grid2D N) ℝ) p q
    | 1, 2 => (-pointwiseMulMat (fun s ↦ g_deriv (r_old s) * P_old s)) p q
    | 1, 3 => (-pointwiseMulMat P_old) p q
    | 2, 0 => (-pointwiseMulMat P_old) p q | 2, 1 => 0
    | 2, 2 => (1 : Matrix (Grid2D N) (Grid2D N) ℝ) p q | 2, 3 => 0
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => (-pointwiseMulMat (fun s ↦ g_deriv (r_old s))) p q
    | 3, 3 => (1 : Matrix (Grid2D N) (Grid2D N) ℝ) p q

theorem iefBlockMatrix_def {N : ℕ} [NeZero N] (Δt h ε : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (g_deriv : ℝ → ℝ) (r_old P_old : Grid2D N → ℝ) :
    iefBlockMatrix Δt h ε G g_deriv r_old P_old = Matrix.of fun (i, p) (j, q) ↦ match i, j with
      | 0, 0 => ((1 / Δt) • (1 : Matrix (Grid2D N) (Grid2D N) ℝ)) p q
      | 0, 1 => (-G) p q | 0, 2 => 0 | 0, 3 => 0
      | 1, 0 => (ε ^ 2 • scaledPeriodicLaplacian2D N h) p q
      | 1, 1 => (1 : Matrix (Grid2D N) (Grid2D N) ℝ) p q
      | 1, 2 => (-pointwiseMulMat (fun s ↦ g_deriv (r_old s) * P_old s)) p q
      | 1, 3 => (-pointwiseMulMat P_old) p q
      | 2, 0 => (-pointwiseMulMat P_old) p q | 2, 1 => 0
      | 2, 2 => (1 : Matrix (Grid2D N) (Grid2D N) ℝ) p q | 2, 3 => 0
      | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => (-pointwiseMulMat (fun s ↦ g_deriv (r_old s))) p q
      | 3, 3 => (1 : Matrix (Grid2D N) (Grid2D N) ℝ) p q := rfl

/-- Right-hand side vector for `iefBlockMatrix` on `Fin 4 × Grid2D N`. -/
@[expose]
def iefBlockRHS {N : ℕ} (Δt : ℝ) (g_deriv : ℝ → ℝ)
    (φ_old r_old g_old P_old : Grid2D N → ℝ) : Fin 4 × Grid2D N → ℝ
  | (0, p) => (1 / Δt) * φ_old p | (1, _) => 0
  | (2, p) => r_old p - P_old p * φ_old p | (3, p) => g_old p - g_deriv (r_old p) * r_old p

theorem iefBlockRHS_def {N : ℕ} (Δt : ℝ) (g_deriv : ℝ → ℝ)
    (φ_old r_old g_old P_old : Grid2D N → ℝ) (idx : Fin 4 × Grid2D N) :
    iefBlockRHS Δt g_deriv φ_old r_old g_old P_old idx = match idx with
      | (0, p) => (1 / Δt) * φ_old p | (1, _) => 0
      | (2, p) => r_old p - P_old p * φ_old p
      | (3, p) => g_old p - g_deriv (r_old p) * r_old p := rfl

@[simp, grind =] theorem iefBlockRHS_zero {N : ℕ} (Δt : ℝ) (g_deriv : ℝ → ℝ)
    (φ_old r_old g_old P_old : Grid2D N → ℝ) (p : Grid2D N) :
    iefBlockRHS Δt g_deriv φ_old r_old g_old P_old (0, p) = (1 / Δt) * φ_old p := rfl
@[simp, grind =] theorem iefBlockRHS_one {N : ℕ} (Δt : ℝ) (g_deriv : ℝ → ℝ)
    (φ_old r_old g_old P_old : Grid2D N → ℝ) (p : Grid2D N) :
    iefBlockRHS Δt g_deriv φ_old r_old g_old P_old (1, p) = 0 := rfl
@[simp, grind =] theorem iefBlockRHS_two {N : ℕ} (Δt : ℝ) (g_deriv : ℝ → ℝ)
    (φ_old r_old g_old P_old : Grid2D N → ℝ) (p : Grid2D N) :
    iefBlockRHS Δt g_deriv φ_old r_old g_old P_old (2, p) = r_old p - P_old p * φ_old p := rfl
@[simp, grind =] theorem iefBlockRHS_three {N : ℕ} (Δt : ℝ) (g_deriv : ℝ → ℝ)
    (φ_old r_old g_old P_old : Grid2D N → ℝ) (p : Grid2D N) :
    iefBlockRHS Δt g_deriv φ_old r_old g_old P_old (3, p) =
      g_old p - g_deriv (r_old p) * r_old p := rfl

/-- Four-equation discrete IEF step predicate on `Grid2D N`. -/
@[expose]
def IsDiscreteIEFStep {N : ℕ} [NeZero N] (Δt h ε : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (g_deriv : ℝ → ℝ)
    (φ_old r_old g_old P_old φ_new μ_new r_new g_new : Grid2D N → ℝ) : Prop :=
  (∀ p, (φ_new p - φ_old p) / Δt = (G *ᵥ μ_new) p) ∧
  (∀ p, μ_new p = -(ε ^ 2 * (scaledPeriodicLaplacian2D N h *ᵥ φ_new) p) +
    (r_new p * g_deriv (r_old p) + g_new p) * P_old p) ∧
  (∀ p, r_new p - r_old p = P_old p * (φ_new p - φ_old p)) ∧
  (∀ p, g_new p - g_old p = g_deriv (r_old p) * (r_new p - r_old p))

theorem isDiscreteIEFStep_def {N : ℕ} [NeZero N] (Δt h ε : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (g_deriv : ℝ → ℝ)
    (φ_old r_old g_old P_old φ_new μ_new r_new g_new : Grid2D N → ℝ) :
    IsDiscreteIEFStep Δt h ε G g_deriv φ_old r_old g_old P_old φ_new μ_new r_new g_new =
      ((∀ p, (φ_new p - φ_old p) / Δt = (G *ᵥ μ_new) p) ∧
      (∀ p, μ_new p = -(ε ^ 2 * (scaledPeriodicLaplacian2D N h *ᵥ φ_new) p) +
        (r_new p * g_deriv (r_old p) + g_new p) * P_old p) ∧
      (∀ p, r_new p - r_old p = P_old p * (φ_new p - φ_old p)) ∧
      (∀ p, g_new p - g_old p = g_deriv (r_old p) * (r_new p - r_old p))) := rfl

@[simp, grind =] theorem isDiscreteIEFStep_iff {N : ℕ} [NeZero N] {Δt h ε : ℝ}
    {G : Matrix (Grid2D N) (Grid2D N) ℝ} {g_deriv : ℝ → ℝ}
    {φ_old r_old g_old P_old φ_new μ_new r_new g_new : Grid2D N → ℝ} :
    IsDiscreteIEFStep Δt h ε G g_deriv φ_old r_old g_old P_old φ_new μ_new r_new g_new ↔
      (∀ p, (φ_new p - φ_old p) / Δt = (G *ᵥ μ_new) p) ∧
      (∀ p, μ_new p = -(ε ^ 2 * (scaledPeriodicLaplacian2D N h *ᵥ φ_new) p) +
        (r_new p * g_deriv (r_old p) + g_new p) * P_old p) ∧
      (∀ p, r_new p - r_old p = P_old p * (φ_new p - φ_old p)) ∧
      (∀ p, g_new p - g_old p = g_deriv (r_old p) * (r_new p - r_old p)) := Iff.rfl

private lemma iefBlockMatrix_mulVec_zero {N : ℕ} [NeZero N] (Δt h ε : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (g_deriv : ℝ → ℝ) (r_old P_old : Grid2D N → ℝ)
    (Y : Fin 4 × Grid2D N → ℝ) (p : Grid2D N) :
    (iefBlockMatrix Δt h ε G g_deriv r_old P_old *ᵥ Y) (0, p) =
      (1 / Δt) * Y (0, p) - (G *ᵥ fun q ↦ Y (1, q)) p := by
  change ∑ z : Fin 4 × Grid2D N, iefBlockMatrix Δt h ε G g_deriv r_old P_old (0, p) z * Y z = _
  rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_four]
  simp only [iefBlockMatrix_def, of_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.neg_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero]; rfl

private lemma iefBlockMatrix_mulVec_one {N : ℕ} [NeZero N] (Δt h ε : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (g_deriv : ℝ → ℝ) (r_old P_old : Grid2D N → ℝ)
    (Y : Fin 4 × Grid2D N → ℝ) (p : Grid2D N) :
    (iefBlockMatrix Δt h ε G g_deriv r_old P_old *ᵥ Y) (1, p) =
      ε ^ 2 * (scaledPeriodicLaplacian2D N h *ᵥ fun q ↦ Y (0, q)) p + Y (1, p) -
        g_deriv (r_old p) * P_old p * Y (2, p) - P_old p * Y (3, p) := by
  change ∑ z : Fin 4 × Grid2D N, iefBlockMatrix Δt h ε G g_deriv r_old P_old (1, p) z * Y z = _
  rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_four]
  simp only [iefBlockMatrix_def, of_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.neg_apply,
    pointwiseMulMat_apply, smul_eq_mul, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]; rfl

private lemma iefBlockMatrix_mulVec_two {N : ℕ} [NeZero N] (Δt h ε : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (g_deriv : ℝ → ℝ) (r_old P_old : Grid2D N → ℝ)
    (Y : Fin 4 × Grid2D N → ℝ) (p : Grid2D N) :
    (iefBlockMatrix Δt h ε G g_deriv r_old P_old *ᵥ Y) (2, p) = -P_old p * Y (0, p) + Y (2, p) := by
  change ∑ z : Fin 4 × Grid2D N, iefBlockMatrix Δt h ε G g_deriv r_old P_old (2, p) z * Y z = _
  rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_four]
  simp only [iefBlockMatrix_def, of_apply, Matrix.one_apply, Matrix.neg_apply,
    pointwiseMulMat_apply, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero]

private lemma iefBlockMatrix_mulVec_three {N : ℕ} [NeZero N] (Δt h ε : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (g_deriv : ℝ → ℝ) (r_old P_old : Grid2D N → ℝ)
    (Y : Fin 4 × Grid2D N → ℝ) (p : Grid2D N) :
    (iefBlockMatrix Δt h ε G g_deriv r_old P_old *ᵥ Y) (3, p) =
      -g_deriv (r_old p) * Y (2, p) + Y (3, p) := by
  change ∑ z : Fin 4 × Grid2D N, iefBlockMatrix Δt h ε G g_deriv r_old P_old (3, p) z * Y z = _
  rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_four]
  simp only [iefBlockMatrix_def, of_apply, Matrix.one_apply, Matrix.neg_apply,
    pointwiseMulMat_apply, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero, zero_add]

/-- Exact equivalence between `iefBlockMatrix ... *ᵥ Y = iefBlockRHS ...` and
`IsDiscreteIEFStep`. -/
theorem iefBlockMatrix_mulVec_eq_iff {N : ℕ} [NeZero N] {Δt : ℝ} (hΔt : Δt ≠ 0)
    (h ε : ℝ) (G : Matrix (Grid2D N) (Grid2D N) ℝ) (g_deriv : ℝ → ℝ)
    (φ_old r_old g_old P_old : Grid2D N → ℝ) (Y : Fin 4 × Grid2D N → ℝ) :
    iefBlockMatrix Δt h ε G g_deriv r_old P_old *ᵥ Y =
        iefBlockRHS Δt g_deriv φ_old r_old g_old P_old ↔
      IsDiscreteIEFStep Δt h ε G g_deriv φ_old r_old g_old P_old
        (fun p ↦ Y (0, p)) (fun p ↦ Y (1, p)) (fun p ↦ Y (2, p)) (fun p ↦ Y (3, p)) := by
  rw [isDiscreteIEFStep_iff]
  refine ⟨fun hmat ↦ ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ ?_⟩
  · have hp := congrFun hmat (0, p)
    rw [iefBlockMatrix_mulVec_zero, iefBlockRHS_zero] at hp; field_simp [hΔt] at hp ⊢; linarith
  · have hp := congrFun hmat (1, p); rw [iefBlockMatrix_mulVec_one, iefBlockRHS_one] at hp; linarith
  · have hp := congrFun hmat (2, p); rw [iefBlockMatrix_mulVec_two, iefBlockRHS_two] at hp; linarith
  · have hp := congrFun hmat (3, p)
    rw [iefBlockMatrix_mulVec_three, iefBlockRHS_three] at hp; linarith
  · ext ⟨i, p⟩; fin_cases i
    · change (iefBlockMatrix Δt h ε G g_deriv r_old P_old *ᵥ Y) (0, p) =
        iefBlockRHS Δt g_deriv φ_old r_old g_old P_old (0, p)
      rw [iefBlockMatrix_mulVec_zero, iefBlockRHS_zero]
      have hp := h0 p; field_simp [hΔt] at hp ⊢; linarith
    · change (iefBlockMatrix Δt h ε G g_deriv r_old P_old *ᵥ Y) (1, p) =
        iefBlockRHS Δt g_deriv φ_old r_old g_old P_old (1, p)
      rw [iefBlockMatrix_mulVec_one, iefBlockRHS_one]; linarith [h1 p]
    · change (iefBlockMatrix Δt h ε G g_deriv r_old P_old *ᵥ Y) (2, p) =
        iefBlockRHS Δt g_deriv φ_old r_old g_old P_old (2, p)
      rw [iefBlockMatrix_mulVec_two, iefBlockRHS_two]; linarith [h2 p]
    · change (iefBlockMatrix Δt h ε G g_deriv r_old P_old *ᵥ Y) (3, p) =
        iefBlockRHS Δt g_deriv φ_old r_old g_old P_old (3, p)
      rw [iefBlockMatrix_mulVec_three, iefBlockRHS_three]; linarith [h3 p]

/-- Schur-complement scalar matrix for the discrete IEF step on `Grid2D N`. -/
@[expose]
def iefSchurMatrix {N : ℕ} [NeZero N] (Δt h ε : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (g_deriv : ℝ → ℝ) (r_old P_old : Grid2D N → ℝ) :
    Matrix (Grid2D N) (Grid2D N) ℝ :=
  (1 + Δt • (G * (ε ^ 2 • scaledPeriodicLaplacian2D N h))) -
    (2 * Δt) • (G * pointwiseMulMat (fun p ↦ g_deriv (r_old p) * P_old p ^ 2))

theorem iefSchurMatrix_def {N : ℕ} [NeZero N] (Δt h ε : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (g_deriv : ℝ → ℝ) (r_old P_old : Grid2D N → ℝ) :
    iefSchurMatrix Δt h ε G g_deriv r_old P_old =
      (1 + Δt • (G * (ε ^ 2 • scaledPeriodicLaplacian2D N h))) -
        (2 * Δt) • (G * pointwiseMulMat (fun p ↦ g_deriv (r_old p) * P_old p ^ 2)) := rfl

/-- Schur-complement right-hand side vector for the discrete IEF step on `Grid2D N`. -/
@[expose]
def iefSchurRHS {N : ℕ} [NeZero N] (Δt : ℝ) (G : Matrix (Grid2D N) (Grid2D N) ℝ)
    (g_deriv : ℝ → ℝ) (φ_old r_old g_old P_old : Grid2D N → ℝ) : Grid2D N → ℝ :=
  φ_old + Δt • (G *ᵥ fun p ↦
    (g_old p + g_deriv (r_old p) * (r_old p - 2 * P_old p * φ_old p)) * P_old p)

theorem iefSchurRHS_def {N : ℕ} [NeZero N] (Δt : ℝ) (G : Matrix (Grid2D N) (Grid2D N) ℝ)
    (g_deriv : ℝ → ℝ) (φ_old r_old g_old P_old : Grid2D N → ℝ) :
    iefSchurRHS Δt G g_deriv φ_old r_old g_old P_old =
      φ_old + Δt • (G *ᵥ fun p ↦
        (g_old p + g_deriv (r_old p) * (r_old p - 2 * P_old p * φ_old p)) * P_old p) := rfl

/-- Equivalence between `IsDiscreteIEFStep` and the Schur-complement scalar equation. -/
theorem isDiscreteIEFStep_iff_schur {N : ℕ} [NeZero N] {Δt : ℝ} (hΔt : Δt ≠ 0)
    (h ε : ℝ) (G : Matrix (Grid2D N) (Grid2D N) ℝ) (g_deriv : ℝ → ℝ)
    (φ_old r_old g_old P_old φ_new μ_new r_new g_new : Grid2D N → ℝ) :
    IsDiscreteIEFStep Δt h ε G g_deriv φ_old r_old g_old P_old φ_new μ_new r_new g_new ↔
      iefSchurMatrix Δt h ε G g_deriv r_old P_old *ᵥ φ_new =
        iefSchurRHS Δt G g_deriv φ_old r_old g_old P_old ∧
      (∀ p, r_new p = r_old p + P_old p * (φ_new p - φ_old p)) ∧
      (∀ p, g_new p = g_old p + g_deriv (r_old p) * (r_new p - r_old p)) ∧
      (∀ p, μ_new p = -(ε ^ 2 * (scaledPeriodicLaplacian2D N h *ᵥ φ_new) p) +
        (r_new p * g_deriv (r_old p) + g_new p) * P_old p) := by
  rw [isDiscreteIEFStep_iff]
  have hμ_eq : ∀ (hr : ∀ p, r_new p - r_old p = P_old p * (φ_new p - φ_old p))
      (hg : ∀ p, g_new p - g_old p = g_deriv (r_old p) * (r_new p - r_old p))
      (hμ : ∀ p, μ_new p = -(ε ^ 2 * (scaledPeriodicLaplacian2D N h *ᵥ φ_new) p) +
        (r_new p * g_deriv (r_old p) + g_new p) * P_old p),
      G *ᵥ μ_new = -(ε ^ 2 • (G *ᵥ (scaledPeriodicLaplacian2D N h *ᵥ φ_new))) +
        (2 : ℝ) • (G *ᵥ (pointwiseMulMat (fun q ↦ g_deriv (r_old q) * P_old q ^ 2) *ᵥ φ_new)) +
        G *ᵥ fun q ↦
          (g_old q + g_deriv (r_old q) * (r_old q - 2 * P_old q * φ_old q)) * P_old q := by
    intro hr hg hμ
    have hm : μ_new = -(ε ^ 2 • (scaledPeriodicLaplacian2D N h *ᵥ φ_new)) +
        (2 : ℝ) • (pointwiseMulMat (fun q ↦ g_deriv (r_old q) * P_old q ^ 2) *ᵥ φ_new) +
        fun q ↦ (g_old q + g_deriv (r_old q) * (r_old q - 2 * P_old q * φ_old q)) * P_old q := by
      ext q
      have hrq : r_new q = r_old q + P_old q * (φ_new q - φ_old q) := by linarith [hr q]
      have hgq : g_new q = g_old q + g_deriv (r_old q) * (P_old q * (φ_new q - φ_old q)) := by
        rw [← hr q]; linarith [hg q]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, pointwiseMulMat_mulVec, Pi.mul_apply,
        smul_eq_mul, hμ q, hrq, hgq]; ring
    rw [hm, mulVec_add, mulVec_add, mulVec_neg, mulVec_smul, mulVec_smul]
  refine ⟨fun ⟨hφ, hμ, hr, hg⟩ ↦ ⟨?_, fun p ↦ by linarith [hr p], fun p ↦ by linarith [hg p], hμ⟩,
    fun ⟨hschur, hr', hg', hμ⟩ ↦ ?_⟩
  · ext p; have hφp := hφ p; field_simp [hΔt] at hφp; rw [hμ_eq hr hg hμ] at hφp
    simp only [iefSchurMatrix_def, iefSchurRHS_def, sub_mulVec, add_mulVec, one_mulVec, smul_mulVec,
      ← mulVec_mulVec, mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul] at hφp ⊢; linarith
  · have hr : ∀ p, r_new p - r_old p = P_old p * (φ_new p - φ_old p) := fun p ↦ by linarith [hr' p]
    have hg : ∀ p, g_new p - g_old p = g_deriv (r_old p) * (r_new p - r_old p) := fun p ↦ by
      linarith [hg' p]
    refine ⟨fun p ↦ ?_, hμ, hr, hg⟩
    have hsp := congrFun hschur p
    simp only [iefSchurMatrix_def, iefSchurRHS_def, sub_mulVec, add_mulVec, one_mulVec, smul_mulVec,
      ← mulVec_mulVec, mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsp
    field_simp [hΔt]; rw [hμ_eq hr hg hμ]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; linarith

private lemma isUnit_of_mulVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hzero : ∀ v : ι → ℝ, A *ᵥ v = 0 → v = 0) : IsUnit A := by
  rw [← mulVec_injective_iff_isUnit]; intro u v huv
  exact sub_eq_zero.mp (hzero (u - v) (by rw [mulVec_sub, huv, sub_self]))

private lemma isUnit_one_add_mul_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K B : Matrix ι ι ℝ} (hK : K.PosSemidef) (hB : B.PosSemidef) :
    IsUnit ((1 : Matrix ι ι ℝ) + K * B) := by
  refine isUnit_of_mulVec_eq_zero fun v hv ↦ ?_
  rw [add_mulVec, one_mulVec, ← mulVec_mulVec] at hv
  have h1 : v = -(K *ᵥ (B *ᵥ v)) := eq_neg_of_add_eq_zero_left hv
  have hdot : (B *ᵥ v) ⬝ᵥ v = -((B *ᵥ v) ⬝ᵥ (K *ᵥ (B *ᵥ v))) := by
    nth_rw 2 [h1]; rw [dotProduct_neg]
  have hBv : 0 ≤ (B *ᵥ v) ⬝ᵥ v := by
    rw [dotProduct_comm]; simpa only [star_trivial] using hB.dotProduct_mulVec_nonneg v
  have hKv : 0 ≤ (B *ᵥ v) ⬝ᵥ (K *ᵥ (B *ᵥ v)) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg (B *ᵥ v)
  have hzero : star v ⬝ᵥ (B *ᵥ v) = 0 := by rw [star_trivial, dotProduct_comm]; linarith
  rw [h1, hB.dotProduct_mulVec_zero_iff.mp hzero, mulVec_zero, neg_zero]

private lemma existsUnique_mulVec_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (b : ι → ℝ) : ∃! x : ι → ℝ, A *ᵥ x = b := by
  have hinv : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hA), one_mulVec]
  exact ⟨A⁻¹ *ᵥ b, hinv, fun y hy ↦ mulVec_injective_of_isUnit hA (hy.trans hinv.symm)⟩

private lemma isUnit_schur_core {N : ℕ} [NeZero N] {Δt h ε : ℝ}
    (hΔt : 0 < Δt) {G : Matrix (Grid2D N) (Grid2D N) ℝ} (hG : (-G).PosSemidef)
    {D : Grid2D N → ℝ} (hD : ∀ p, 0 ≤ D p) :
    IsUnit ((1 : Matrix (Grid2D N) (Grid2D N) ℝ) +
      Δt • (G * (ε ^ 2 • scaledPeriodicLaplacian2D N h)) - Δt • (G * pointwiseMulMat D)) := by
  let B : Matrix (Grid2D N) (Grid2D N) ℝ :=
    (-ε ^ 2) • scaledPeriodicLaplacian2D N h + pointwiseMulMat D
  have hB1 : ((-ε ^ 2) • scaledPeriodicLaplacian2D N h).PosSemidef := by
    rw [neg_smul, ← smul_neg]
    exact (posSemidef_neg_scaledPeriodicLaplacian2D N h).smul (sq_nonneg ε)
  have hfact : (1 : Matrix (Grid2D N) (Grid2D N) ℝ) +
      Δt • (G * (ε ^ 2 • scaledPeriodicLaplacian2D N h)) - Δt • (G * pointwiseMulMat D) =
      1 + (-G) * (Δt • B) := by
    dsimp only [B]; ext p q
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.neg_apply, smul_eq_mul]
    rw [add_sub_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hfact]
  exact isUnit_one_add_mul_posSemidef hG ((hB1.add (posSemidef_pointwiseMulMat hD)).smul hΔt.le)

/-- Invertibility of `iecSchurMatrix` for negative-semidefinite `G`, `0 < Δt`, `0 ≤ α`, `0 ≤ L`. -/
theorem isUnit_iecSchurMatrix {N : ℕ} [NeZero N] {Δt : ℝ} (hΔt : 0 < Δt)
    (h ε : ℝ) {α L : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L)
    {G : Matrix (Grid2D N) (Grid2D N) ℝ} (hG : (-G).PosSemidef) (P_old : Grid2D N → ℝ) :
    IsUnit (iecSchurMatrix Δt h ε α L G P_old) := by
  have heq : iecSchurMatrix Δt h ε α L G P_old =
      (1 : Matrix (Grid2D N) (Grid2D N) ℝ) +
        Δt • (G * (ε ^ 2 • scaledPeriodicLaplacian2D N h)) -
        Δt • (G * pointwiseMulMat (fun p ↦ α * L * P_old p ^ 2)) := by
    rw [iecSchurMatrix_def]; congr 1; ext p q
    simp only [Matrix.smul_apply, Matrix.mul_apply, pointwiseMulMat_apply, mul_ite, mul_zero,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [heq]; exact isUnit_schur_core hΔt hG fun p ↦ by positivity

/-- Invertibility of `iecBlockMatrix` for negative-semidefinite `G`, `0 < Δt`, `0 ≤ α`, `0 ≤ L`. -/
theorem isUnit_iecBlockMatrix {N : ℕ} [NeZero N] {Δt : ℝ} (hΔt : 0 < Δt)
    (h ε : ℝ) {α L : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L)
    {G : Matrix (Grid2D N) (Grid2D N) ℝ} (hG : (-G).PosSemidef) (P_old : Grid2D N → ℝ) :
    IsUnit (iecBlockMatrix Δt h ε α L G P_old) := by
  classical
  refine isUnit_of_mulVec_eq_zero fun X hX ↦ ?_
  have hX2 : ∀ p, X (2, p) = P_old p * X (0, p) := fun p ↦ by
    have h := congrFun hX (2, p); rw [iecBlockMatrix_mulVec_two, Pi.zero_apply] at h; linarith
  have hX1 : (fun p ↦ X (1, p)) =
      -(ε ^ 2 • (scaledPeriodicLaplacian2D N h *ᵥ fun q ↦ X (0, q))) +
        (α * L) • (pointwiseMulMat (fun q ↦ P_old q ^ 2) *ᵥ fun q ↦ X (0, q)) := by
    ext p; have h := congrFun hX (1, p); rw [iecBlockMatrix_mulVec_one, Pi.zero_apply, hX2 p] at h
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, pointwiseMulMat_mulVec, Pi.mul_apply,
      smul_eq_mul]; linarith
  have hschur : iecSchurMatrix Δt h ε α L G P_old *ᵥ (fun q ↦ X (0, q)) = 0 := by
    ext p; have h0 := congrFun hX (0, p); rw [iecBlockMatrix_mulVec_zero, Pi.zero_apply] at h0
    field_simp [hΔt.ne'] at h0
    have hG1 : (G *ᵥ fun q ↦ X (1, q)) p =
        -(ε ^ 2 * (G *ᵥ (scaledPeriodicLaplacian2D N h *ᵥ fun q ↦ X (0, q))) p) +
          α * L * (G *ᵥ (pointwiseMulMat (fun q ↦ P_old q ^ 2) *ᵥ fun q ↦ X (0, q))) p := by
      rw [hX1, mulVec_add, mulVec_neg, mulVec_smul, mulVec_smul]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    simp only [iecSchurMatrix_def, sub_mulVec, add_mulVec, one_mulVec, smul_mulVec,
      ← mulVec_mulVec, mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]; nlinarith
  have hX0 : (fun q ↦ X (0, q)) = 0 :=
    mulVec_injective_of_isUnit (isUnit_iecSchurMatrix hΔt h ε hα hL hG P_old)
      (by simpa using hschur)
  have hX10 : (fun q ↦ X (1, q)) = 0 := by
    rw [hX1, hX0, mulVec_zero, mulVec_zero, smul_zero, smul_zero, neg_zero, add_zero]
  ext ⟨i, p⟩; fin_cases i
  · exact congrFun hX0 p
  · exact congrFun hX10 p
  · change X (2, p) = 0; rw [hX2 p, congrFun hX0 p, Pi.zero_apply, mul_zero]

/-- Unconditional unique linear solvability of the $3 \times 3$ IEC block system. -/
theorem existsUnique_iecBlockMatrix_mulVec {N : ℕ} [NeZero N] {Δt : ℝ} (hΔt : 0 < Δt)
    (h ε : ℝ) {α L : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L)
    {G : Matrix (Grid2D N) (Grid2D N) ℝ} (hG : (-G).PosSemidef)
    (P_old : Grid2D N → ℝ) (b : Fin 3 × Grid2D N → ℝ) :
    ∃! X : Fin 3 × Grid2D N → ℝ, iecBlockMatrix Δt h ε α L G P_old *ᵥ X = b := by
  classical exact existsUnique_mulVec_of_isUnit (isUnit_iecBlockMatrix hΔt h ε hα hL hG P_old) b

/-- Unconditional unique linear solvability of the $3 \times 3$ Allen–Cahn IEC block system. -/
theorem existsUnique_iecBlockMatrix_allenCahn {N : ℕ} [NeZero N] {Δt M α L : ℝ}
    (hΔt : 0 < Δt) (hM : 0 < M) (hα : 0 ≤ α) (hL : 0 ≤ L) (h ε : ℝ)
    (P_old : Grid2D N → ℝ) (b : Fin 3 × Grid2D N → ℝ) :
    ∃! X : Fin 3 × Grid2D N → ℝ,
      iecBlockMatrix Δt h ε α L (allenCahnGridOp N M) P_old *ᵥ X = b :=
  existsUnique_iecBlockMatrix_mulVec hΔt h ε hα hL (posSemidef_neg_allenCahnGridOp N hM.le) P_old b

/-- Unconditional unique linear solvability of the $3 \times 3$ Cahn–Hilliard IEC block system. -/
theorem existsUnique_iecBlockMatrix_cahnHilliard {N : ℕ} [NeZero N] {Δt M α L : ℝ}
    (hΔt : 0 < Δt) (hM : 0 < M) (hα : 0 ≤ α) (hL : 0 ≤ L) (h ε : ℝ)
    (P_old : Grid2D N → ℝ) (b : Fin 3 × Grid2D N → ℝ) :
    ∃! X : Fin 3 × Grid2D N → ℝ,
      iecBlockMatrix Δt h ε α L (cahnHilliardGridOp N h M) P_old *ᵥ X = b :=
  existsUnique_iecBlockMatrix_mulVec hΔt h ε hα hL (posSemidef_neg_cahnHilliardGridOp N h hM.le)
    P_old b

/-- Invertibility of `iefSchurMatrix` for negative-semidefinite `G`, `0 < Δt`, and
`∀ p, 0 ≤ g_deriv (r_old p)`. -/
theorem isUnit_iefSchurMatrix {N : ℕ} [NeZero N] {Δt : ℝ} (hΔt : 0 < Δt) (h ε : ℝ)
    {G : Matrix (Grid2D N) (Grid2D N) ℝ} (hG : (-G).PosSemidef)
    {g_deriv : ℝ → ℝ} {r_old : Grid2D N → ℝ} (hg : ∀ p, 0 ≤ g_deriv (r_old p))
    (P_old : Grid2D N → ℝ) :
    IsUnit (iefSchurMatrix Δt h ε G g_deriv r_old P_old) := by
  have heq : iefSchurMatrix Δt h ε G g_deriv r_old P_old =
      (1 : Matrix (Grid2D N) (Grid2D N) ℝ) +
        Δt • (G * (ε ^ 2 • scaledPeriodicLaplacian2D N h)) -
        Δt • (G * pointwiseMulMat (fun p ↦ 2 * g_deriv (r_old p) * P_old p ^ 2)) := by
    rw [iefSchurMatrix_def]; congr 1; ext p q
    simp only [Matrix.smul_apply, Matrix.mul_apply, pointwiseMulMat_apply, mul_ite, mul_zero,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [heq]; exact isUnit_schur_core hΔt hG fun p ↦ by have := hg p; positivity

/-- Invertibility of `iefBlockMatrix` for negative-semidefinite `G`, `0 < Δt`, and
`∀ p, 0 ≤ g_deriv (r_old p)`. -/
theorem isUnit_iefBlockMatrix {N : ℕ} [NeZero N] {Δt : ℝ} (hΔt : 0 < Δt) (h ε : ℝ)
    {G : Matrix (Grid2D N) (Grid2D N) ℝ} (hG : (-G).PosSemidef)
    {g_deriv : ℝ → ℝ} {r_old : Grid2D N → ℝ} (hg : ∀ p, 0 ≤ g_deriv (r_old p))
    (P_old : Grid2D N → ℝ) :
    IsUnit (iefBlockMatrix Δt h ε G g_deriv r_old P_old) := by
  classical
  refine isUnit_of_mulVec_eq_zero fun Y hY ↦ ?_
  have hY2 : ∀ p, Y (2, p) = P_old p * Y (0, p) := fun p ↦ by
    have h := congrFun hY (2, p); rw [iefBlockMatrix_mulVec_two, Pi.zero_apply] at h; linarith
  have hY3 : ∀ p, Y (3, p) = g_deriv (r_old p) * Y (2, p) := fun p ↦ by
    have h := congrFun hY (3, p); rw [iefBlockMatrix_mulVec_three, Pi.zero_apply] at h; linarith
  have hY1 : (fun p ↦ Y (1, p)) =
      -(ε ^ 2 • (scaledPeriodicLaplacian2D N h *ᵥ fun q ↦ Y (0, q))) +
        (2 : ℝ) • (pointwiseMulMat (fun q ↦ g_deriv (r_old q) * P_old q ^ 2) *ᵥ
          fun q ↦ Y (0, q)) := by
    ext p; have h := congrFun hY (1, p)
    rw [iefBlockMatrix_mulVec_one, Pi.zero_apply, hY3 p, hY2 p] at h
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, pointwiseMulMat_mulVec, Pi.mul_apply,
      smul_eq_mul]; linarith
  have hschur : iefSchurMatrix Δt h ε G g_deriv r_old P_old *ᵥ (fun q ↦ Y (0, q)) = 0 := by
    ext p; have h0 := congrFun hY (0, p); rw [iefBlockMatrix_mulVec_zero, Pi.zero_apply] at h0
    field_simp [hΔt.ne'] at h0
    have hG1 : (G *ᵥ fun q ↦ Y (1, q)) p =
        -(ε ^ 2 * (G *ᵥ (scaledPeriodicLaplacian2D N h *ᵥ fun q ↦ Y (0, q))) p) +
          2 * (G *ᵥ (pointwiseMulMat (fun q ↦ g_deriv (r_old q) * P_old q ^ 2) *ᵥ
            fun q ↦ Y (0, q))) p := by
      rw [hY1, mulVec_add, mulVec_neg, mulVec_smul, mulVec_smul]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    simp only [iefSchurMatrix_def, sub_mulVec, add_mulVec, one_mulVec, smul_mulVec,
      ← mulVec_mulVec, mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]; nlinarith
  have hY0 : (fun q ↦ Y (0, q)) = 0 :=
    mulVec_injective_of_isUnit (isUnit_iefSchurMatrix hΔt h ε hG hg P_old) (by simpa using hschur)
  have hY10 : (fun q ↦ Y (1, q)) = 0 := by
    rw [hY1, hY0, mulVec_zero, mulVec_zero, smul_zero, smul_zero, neg_zero, add_zero]
  ext ⟨i, p⟩; fin_cases i
  · exact congrFun hY0 p
  · exact congrFun hY10 p
  · change Y (2, p) = 0; rw [hY2 p, congrFun hY0 p, Pi.zero_apply, mul_zero]
  · change Y (3, p) = 0; rw [hY3 p, hY2 p, congrFun hY0 p, Pi.zero_apply, mul_zero, mul_zero]

/-- Unconditional unique linear solvability of the $4 \times 4$ IEF block system. -/
theorem existsUnique_iefBlockMatrix_mulVec {N : ℕ} [NeZero N] {Δt : ℝ} (hΔt : 0 < Δt)
    (h ε : ℝ) {G : Matrix (Grid2D N) (Grid2D N) ℝ} (hG : (-G).PosSemidef)
    {g_deriv : ℝ → ℝ} {r_old : Grid2D N → ℝ} (hg : ∀ p, 0 ≤ g_deriv (r_old p))
    (P_old : Grid2D N → ℝ) (b : Fin 4 × Grid2D N → ℝ) :
    ∃! Y : Fin 4 × Grid2D N → ℝ, iefBlockMatrix Δt h ε G g_deriv r_old P_old *ᵥ Y = b := by
  classical exact existsUnique_mulVec_of_isUnit (isUnit_iefBlockMatrix hΔt h ε hG hg P_old) b

/-- Unconditional unique linear solvability of the $4 \times 4$ Allen–Cahn IEF block system. -/
theorem existsUnique_iefBlockMatrix_allenCahn {N : ℕ} [NeZero N] {Δt M : ℝ}
    (hΔt : 0 < Δt) (hM : 0 < M) (h ε : ℝ) {g_deriv : ℝ → ℝ} {r_old : Grid2D N → ℝ}
    (hg : ∀ p, 0 ≤ g_deriv (r_old p)) (P_old : Grid2D N → ℝ) (b : Fin 4 × Grid2D N → ℝ) :
    ∃! Y : Fin 4 × Grid2D N → ℝ,
      iefBlockMatrix Δt h ε (allenCahnGridOp N M) g_deriv r_old P_old *ᵥ Y = b :=
  existsUnique_iefBlockMatrix_mulVec hΔt h ε (posSemidef_neg_allenCahnGridOp N hM.le) hg P_old b

/-- Unconditional unique linear solvability of the $4 \times 4$ Cahn–Hilliard IEF block system. -/
theorem existsUnique_iefBlockMatrix_cahnHilliard {N : ℕ} [NeZero N] {Δt M : ℝ}
    (hΔt : 0 < Δt) (hM : 0 < M) (h ε : ℝ) {g_deriv : ℝ → ℝ} {r_old : Grid2D N → ℝ}
    (hg : ∀ p, 0 ≤ g_deriv (r_old p)) (P_old : Grid2D N → ℝ) (b : Fin 4 × Grid2D N → ℝ) :
    ∃! Y : Fin 4 × Grid2D N → ℝ,
      iefBlockMatrix Δt h ε (cahnHilliardGridOp N h M) g_deriv r_old P_old *ᵥ Y = b :=
  existsUnique_iefBlockMatrix_mulVec hΔt h ε (posSemidef_neg_cahnHilliardGridOp N h hM.le) hg
    P_old b

end BlockSystemsAndSolvability

end Papers.arxiv_2306_06586

end
