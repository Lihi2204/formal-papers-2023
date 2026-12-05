module

/- Source paper attribution (adapted work):
   Adapted from: John M. Ball and Christopher L. Horner, "Extension of convex functions
   from a hyperplane to a half-space", arXiv:2311.02671v1,
   https://arxiv.org/abs/2311.02671v1 (Calc. Var. PDE 2024,
   https://doi.org/10.1007/s00526-024-02719-3). Copyright (c) 2023-2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.EReal.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Polyconvexity Examples in 3D Nonlinear Elasticity

This module formalizes the 3D nonlinear elasticity definitions (`mat3PosDet`, `cof3`,
`BlowsUpAsDetTendstoZero`, `IsPolyconvex3D`, `IsFrameIndifferent3D`, `IsIsotropic3D`,
`IsSO3LeftInvariant`), Hadamard's determinant-Frobenius inequality, and the explicit
frame-indifferent, isotropic, smooth polyconvex energy $\psi(A) = \|A\|^2 / \det A$
together with its literal piecewise representation and repaired lower semicontinuous
representation.

## Main declarations

- `Papers.arxiv_2311_02671.mat3PosDet`, `Papers.arxiv_2311_02671.cof3`,
  `Papers.arxiv_2311_02671.BlowsUpAsDetTendstoZero`, `Papers.arxiv_2311_02671.IsPolyconvex3D`,
  `Papers.arxiv_2311_02671.IsFrameIndifferent3D`, `Papers.arxiv_2311_02671.IsIsotropic3D`,
  `Papers.arxiv_2311_02671.IsSO3LeftInvariant`: core 3D elasticity definitions on
  `Matrix (Fin 3) (Fin 3) ℝ`.
- `Papers.arxiv_2311_02671.hadamard_frob_det_fin_three`,
  `Papers.arxiv_2311_02671.three_mul_rpow_det_le_frob_sq_div_det`:
  Hadamard's determinant-Frobenius inequality $3^{3/2} \det A \le \|A\|^3$ and the lower bound
  $3 (\det A)^{-1/3} \le \|A\|^2 / \det A$ on $M^{3\times 3}_+$.
- `Papers.arxiv_2311_02671.fiexEnergy`, `Papers.arxiv_2311_02671.fiexRep`,
  `Papers.arxiv_2311_02671.fiexRepLsc`, `Papers.arxiv_2311_02671.fiexEnergy_properties`,
  `Papers.arxiv_2311_02671.not_lowerSemicontinuousOn_fiexRep`,
  `Papers.arxiv_2311_02671.not_lowerSemicontinuous_fiexRep`:
  the frame-indifferent, isotropic, smooth polyconvex energy $\psi(A) = \|A\|^2 / \det A$,
  its literal piecewise representation, a counterexample showing the literal representation fails
  lower semicontinuity at $(0, H, 0)$ for $H \neq 0$, and its repaired lower semicontinuous
  convex representation `Papers.arxiv_2311_02671.fiexRepLsc`.

## Source correspondence

- Equation (35): `Papers.arxiv_2311_02671.BlowsUpAsDetTendstoZero`.
- Equation (36): `Papers.arxiv_2311_02671.IsPolyconvex3D`, `Papers.arxiv_2311_02671.cof3`,
  `Papers.arxiv_2311_02671.mat3PosDet`.
- Equation (38): `Papers.arxiv_2311_02671.IsFrameIndifferent3D`.
- Equation (39): `Papers.arxiv_2311_02671.IsIsotropic3D`.
- Example 3, equations (40)–(41): `Papers.arxiv_2311_02671.hadamard_frob_det_fin_three`,
  `Papers.arxiv_2311_02671.three_mul_rpow_det_le_frob_sq_div_det`,
  `Papers.arxiv_2311_02671.fiexEnergy`, `Papers.arxiv_2311_02671.fiexRep`,
  `Papers.arxiv_2311_02671.fiexRepLsc`, `Papers.arxiv_2311_02671.fiexEnergy_properties`.
- Equation (42): `Papers.arxiv_2311_02671.IsSO3LeftInvariant`.

## Formalization notes

In Example 3 (equation (41), `main.tex` lines 590–597), the piecewise formula setting
$g(A, H, \delta) = |A|^2 / \delta$ for $\delta > 0$, $g(0, 0, 0) = 0$, and $\infty$ otherwise is
convex and represents $\psi(A) = |A|^2 / \det A$, but is not lower semicontinuous on
$M^{3\times 3} \times M^{3\times 3} \times [0, \infty)$: for any $H \neq 0$,
$(0, H, 1 / (n + 1)) \to (0, H, 0)$ with $g(0, H, 1 / (n + 1)) = 0$ whereas
$g(0, H, 0) = \infty$. This is witnessed by
`Papers.arxiv_2311_02671.not_lowerSemicontinuousOn_fiexRep`, and repaired by the lower
semicontinuous regularization `Papers.arxiv_2311_02671.fiexRepLsc` setting
$g_{\mathrm{lsc}}(0, H, 0) = 0$ for all $H$.
-/

@[expose] public section

open scoped ENNReal Matrix Matrix.Norms.Frobenius ContDiff
open Set

namespace Papers.arxiv_2311_02671

/-! ### 1. 3D Elasticity Definitions -/

/-- The open set $M^{3\times 3}_+ = \{A \in M^{3\times 3} : \det A > 0\}$ of orientation-preserving
$3 \times 3$ real matrices. -/
def mat3PosDet : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {A | 0 < A.det}

/-- Definitional expansion of `mat3PosDet`. -/
theorem mat3PosDet_def :
    mat3PosDet = {A : Matrix (Fin 3) (Fin 3) ℝ | 0 < A.det} := rfl

@[simp, grind =]
theorem mem_mat3PosDet {A : Matrix (Fin 3) (Fin 3) ℝ} :
    A ∈ mat3PosDet ↔ 0 < A.det := Iff.rfl

/-- The set `mat3PosDet` of $3 \times 3$ matrices with positive determinant is open. -/
theorem isOpen_mat3PosDet : IsOpen mat3PosDet :=
  isOpen_Ioi.preimage continuous_id.matrix_det

/-- The cofactor matrix $\mathrm{cof}\, A = (\mathrm{adj}\, A)^T$ of a $3 \times 3$ real matrix. -/
def cof3 (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  A.adjugateᵀ

/-- Definitional expansion of `cof3`. -/
theorem cof3_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    cof3 A = A.adjugateᵀ := rfl

@[simp, grind =]
theorem cof3_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    cof3 A i j = A.adjugate j i := rfl

@[simp]
theorem cof3_one : cof3 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  rw [cof3_def, Matrix.adjugate_one, Matrix.transpose_one]

@[simp]
theorem cof3_zero : cof3 (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  rw [cof3_def, Matrix.adjugate_zero, Matrix.transpose_zero]

/-- Scaling homogeneity of the $3 \times 3$ cofactor matrix:
$\mathrm{cof}(c A) = c^2 \mathrm{cof}\, A$. -/
theorem cof3_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    cof3 (c • A) = c ^ 2 • cof3 A := by
  rw [cof3_def, Matrix.adjugate_smul, Fintype.card_fin, Matrix.transpose_smul, cof3_def]

private theorem so3_det_eq_one (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1.det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2

private theorem so3_transpose_mul_self (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1ᵀ * R.1 = 1 := by
  have h := (Unitary.mem_iff.mp (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1).1
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private theorem so3_mul_transpose_self (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1 * R.1ᵀ = 1 := by
  have h := (Unitary.mem_iff.mp (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1).2
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private theorem cof3_so3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    cof3 R.1 = R.1 := by
  have hadj : R.1.adjugate = R.1ᵀ := by
    calc
      R.1.adjugate = R.1.adjugate * (R.1 * R.1ᵀ) := by
        rw [so3_mul_transpose_self, Matrix.mul_one]
      _ = (R.1.adjugate * R.1) * R.1ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = R.1ᵀ := by rw [Matrix.adjugate_mul, so3_det_eq_one, one_smul, Matrix.one_mul]
  rw [cof3_def, hadj, Matrix.transpose_transpose]

/-- Left $SO(3)$-equivariance of the $3 \times 3$ cofactor matrix:
$\mathrm{cof}(R A) = R\,\mathrm{cof}\, A$. -/
theorem cof3_mul_so3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    cof3 (R.1 * A) = R.1 * cof3 A := by
  rw [cof3_def, Matrix.adjugate_mul_distrib, Matrix.transpose_mul, ← cof3_def, ← cof3_def,
    cof3_so3]

/-- Right $SO(3)$-equivariance of the $3 \times 3$ cofactor matrix:
$\mathrm{cof}(A Q) = (\mathrm{cof}\, A) Q$. -/
theorem cof3_mul_so3_right (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    cof3 (A * Q.1) = cof3 A * Q.1 := by
  rw [cof3_def, Matrix.adjugate_mul_distrib, Matrix.transpose_mul, ← cof3_def, ← cof3_def,
    cof3_so3]

private noncomputable def matCLE :
    Matrix (Fin 3) (Fin 3) ℝ ≃L[ℝ] (Fin 3 → Fin 3 → ℝ) :=
  ({ toFun := fun A ↦ A
     invFun := fun f ↦ f
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl } :
    Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ] (Fin 3 → Fin 3 → ℝ)).toContinuousLinearEquiv

private theorem contDiff_entry {n : WithTop ℕ∞} (i j : Fin 3) :
    ContDiff ℝ n (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A i j) := by
  let f : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact f.toContinuousLinearMap.contDiff

private theorem contDiff_det_fin_three {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A.det) := by
  have hdet : (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A.det) = fun A ↦
      A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
      A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 := by
    ext A
    exact Matrix.det_fin_three A
  rw [hdet]
  have e := fun i j ↦ contDiff_entry (n := n) i j
  let t1 := ((e 0 0).mul (e 1 1)).mul (e 2 2)
  let t2 := ((e 0 0).mul (e 1 2)).mul (e 2 1)
  let t3 := ((e 0 1).mul (e 1 0)).mul (e 2 2)
  let t4 := ((e 0 1).mul (e 1 2)).mul (e 2 0)
  let t5 := ((e 0 2).mul (e 1 0)).mul (e 2 1)
  let t6 := ((e 0 2).mul (e 1 1)).mul (e 2 0)
  exact ((((t1.sub t2).sub t3).add t4).add t5).sub t6

/-- Smoothness of the $3 \times 3$ cofactor map `cof3`. -/
theorem contDiff_cof3 {n : WithTop ℕ∞} : ContDiff ℝ n cof3 := by
  have hcomp :
      cof3 = matCLE.symm ∘ fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ fun i j ↦ cof3 A i j := rfl
  rw [hcomp]
  refine matCLE.symm.contDiff.comp (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_)
  have hcoord : (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ cof3 A i j) =
      fun A ↦ (A.updateRow i (Pi.single j 1)).det := by
    ext A
    rw [cof3_apply, Matrix.adjugate_apply]
  rw [hcoord]
  let L : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    { toFun := fun A ↦ A.updateRow i 0
      map_add' := fun A B ↦ by
        ext r c
        by_cases hr : r = i
        · subst hr
          simp
        · simp [Matrix.updateRow_ne hr]
      map_smul' := fun s A ↦ by
        ext r c
        by_cases hr : r = i
        · subst hr
          simp
        · simp [Matrix.updateRow_ne hr] }
  let C : Matrix (Fin 3) (Fin 3) ℝ :=
    (0 : Matrix (Fin 3) (Fin 3) ℝ).updateRow i (Pi.single j 1)
  have hupd : (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A.updateRow i (Pi.single j 1)) =
      fun A ↦ L.toContinuousLinearMap A + C := by
    ext A r c
    change A.updateRow i (Pi.single j 1) r c = (A.updateRow i 0 + C) r c
    by_cases hr : r = i
    · subst hr
      simp [C]
    · simp [C, Matrix.updateRow_ne hr]
  rw [show (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ (A.updateRow i (Pi.single j 1)).det) =
      (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M.det) ∘ (fun A ↦ L.toContinuousLinearMap A + C) from
    congrArg (fun f ↦ Matrix.det ∘ f) hupd]
  exact contDiff_det_fin_three.comp (L.toContinuousLinearMap.contDiff.add contDiff_const)

/-- Continuity of the $3 \times 3$ cofactor map `cof3`. -/
theorem continuous_cof3 : Continuous cof3 :=
  (contDiff_cof3 (n := 0)).continuous

/-- Growth condition requiring $\psi(A) \to \infty$ as $\det A \to 0+$. -/
def BlowsUpAsDetTendstoZero (ψ : Matrix (Fin 3) (Fin 3) ℝ → ℝ) : Prop :=
  ∀ M : ℝ, ∃ δ > 0, ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → A.det < δ → M ≤ ψ A

/-- Definitional expansion of `BlowsUpAsDetTendstoZero`. -/
theorem blowsUpAsDetTendstoZero_def (ψ : Matrix (Fin 3) (Fin 3) ℝ → ℝ) :
    BlowsUpAsDetTendstoZero ψ =
      (∀ M : ℝ, ∃ δ > 0, ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → A.det < δ → M ≤ ψ A) := rfl

@[simp, grind =]
theorem blowsUpAsDetTendstoZero_iff (ψ : Matrix (Fin 3) (Fin 3) ℝ → ℝ) :
    BlowsUpAsDetTendstoZero ψ ↔
      ∀ M : ℝ, ∃ δ > 0, ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → A.det < δ → M ≤ ψ A := Iff.rfl

/-- Polyconvexity of a 3D free-energy density $\psi$ on $M^{3\times 3}_+$: existence of a convex
function $g : M^{3\times 3} \times M^{3\times 3} \times \mathbb{R} \to \overline{\mathbb{R}}$,
never taking $-\infty$ on $\delta \ge 0$, such that $g(A, \mathrm{cof}\, A, \det A) = \psi(A)$
for all $A \in M^{3\times 3}_+$. -/
def IsPolyconvex3D (ψ : Matrix (Fin 3) (Fin 3) ℝ → ℝ) : Prop :=
  ∃ g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal,
    Convex ℝ {p : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
      g p.1 ≤ (p.2 : EReal)} ∧
    (∀ A H δ, 0 ≤ δ → g (A, H, δ) ≠ ⊥) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → g (A, cof3 A, A.det) = (ψ A : EReal))

/-- Definitional expansion of `IsPolyconvex3D`. -/
theorem isPolyconvex3D_def (ψ : Matrix (Fin 3) (Fin 3) ℝ → ℝ) :
    IsPolyconvex3D ψ =
      (∃ g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal,
        Convex ℝ {p : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
          g p.1 ≤ (p.2 : EReal)} ∧
        (∀ A H δ, 0 ≤ δ → g (A, H, δ) ≠ ⊥) ∧
        (∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → g (A, cof3 A, A.det) = (ψ A : EReal))) := rfl

@[simp, grind =]
theorem isPolyconvex3D_iff (ψ : Matrix (Fin 3) (Fin 3) ℝ → ℝ) :
    IsPolyconvex3D ψ ↔
      ∃ g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal,
        Convex ℝ {p : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
          g p.1 ≤ (p.2 : EReal)} ∧
        (∀ A H δ, 0 ≤ δ → g (A, H, δ) ≠ ⊥) ∧
        (∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → g (A, cof3 A, A.det) = (ψ A : EReal)) :=
  Iff.rfl

/-- Frame-indifference of a 3D free-energy density $\psi$: $\psi(R A) = \psi(A)$ for all
$R \in SO(3)$ and $A \in M^{3\times 3}_+$. -/
def IsFrameIndifferent3D (ψ : Matrix (Fin 3) (Fin 3) ℝ → ℝ) : Prop :=
  ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
    0 < A.det → ψ (R.1 * A) = ψ A

/-- Definitional expansion of `IsFrameIndifferent3D`. -/
theorem isFrameIndifferent3D_def (ψ : Matrix (Fin 3) (Fin 3) ℝ → ℝ) :
    IsFrameIndifferent3D ψ =
      (∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
        0 < A.det → ψ (R.1 * A) = ψ A) := rfl

@[simp, grind =]
theorem isFrameIndifferent3D_iff (ψ : Matrix (Fin 3) (Fin 3) ℝ → ℝ) :
    IsFrameIndifferent3D ψ ↔
      ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
        0 < A.det → ψ (R.1 * A) = ψ A := Iff.rfl

/-- Isotropy of a 3D free-energy density $\psi$: $\psi(A Q) = \psi(A)$ for all
$Q \in SO(3)$ and $A \in M^{3\times 3}_+$. -/
def IsIsotropic3D (ψ : Matrix (Fin 3) (Fin 3) ℝ → ℝ) : Prop :=
  ∀ (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
    0 < A.det → ψ (A * Q.1) = ψ A

/-- Definitional expansion of `IsIsotropic3D`. -/
theorem isIsotropic3D_def (ψ : Matrix (Fin 3) (Fin 3) ℝ → ℝ) :
    IsIsotropic3D ψ =
      (∀ (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
        0 < A.det → ψ (A * Q.1) = ψ A) := rfl

@[simp, grind =]
theorem isIsotropic3D_iff (ψ : Matrix (Fin 3) (Fin 3) ℝ → ℝ) :
    IsIsotropic3D ψ ↔
      ∀ (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
        0 < A.det → ψ (A * Q.1) = ψ A := Iff.rfl

/-- Left $SO(3)$-invariance of a lifted representation $g(A, H, \delta)$ on $\delta \ge 0$:
$g(R A, R H, \delta) = g(A, H, \delta)$ for all $R \in SO(3)$, $A, H \in M^{3\times 3}$,
and $\delta \ge 0$. -/
def IsSO3LeftInvariant
    (g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal) : Prop :=
  ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (A H : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ),
    0 ≤ δ → g (R.1 * A, R.1 * H, δ) = g (A, H, δ)

/-- Definitional expansion of `IsSO3LeftInvariant`. -/
theorem isSO3LeftInvariant_def
    (g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal) :
    IsSO3LeftInvariant g =
      (∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (A H : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ),
        0 ≤ δ → g (R.1 * A, R.1 * H, δ) = g (A, H, δ)) := rfl

@[simp, grind =]
theorem isSO3LeftInvariant_iff
    (g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal) :
    IsSO3LeftInvariant g ↔
      ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (A H : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ),
        0 ≤ δ → g (R.1 * A, R.1 * H, δ) = g (A, H, δ) := Iff.rfl

/-! ### 2. Hadamard's Inequality and the Energy $\psi(A) = \|A\|^2 / \det A$ -/

private theorem frob_sq_eq_sum (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem frob_sq_eq_trace_transpose_mul (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frob_sq_eq_sum, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

private theorem frob_norm_mul_so3_left (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖R.1 * A‖ = ‖A‖ := by
  have hsq : ‖R.1 * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frob_sq_eq_trace_transpose_mul, frob_sq_eq_trace_transpose_mul,
      Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R.1ᵀ R.1 A,
      so3_transpose_mul_self, Matrix.one_mul]
  nlinarith [norm_nonneg (R.1 * A), norm_nonneg A]

private theorem frob_norm_mul_so3_right (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖A * Q.1‖ = ‖A‖ := by
  have hQinv : Q⁻¹.1 = Q.1ᵀ := by
    have hmul' : Q⁻¹.1 * Q.1 = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
    calc
      Q⁻¹.1 = Q⁻¹.1 * (Q.1 * Q.1ᵀ) := by rw [so3_mul_transpose_self, Matrix.mul_one]
      _ = (Q⁻¹.1 * Q.1) * Q.1ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = Q.1ᵀ := by rw [hmul', Matrix.one_mul]
  calc
    ‖A * Q.1‖ = ‖(A * Q.1)ᵀ‖ := (Matrix.frobenius_norm_transpose _).symm
    _ = ‖Q.1ᵀ * Aᵀ‖ := by rw [Matrix.transpose_mul]
    _ = ‖Q⁻¹.1 * Aᵀ‖ := by rw [hQinv]
    _ = ‖Aᵀ‖ := frob_norm_mul_so3_left Q⁻¹ Aᵀ
    _ = ‖A‖ := Matrix.frobenius_norm_transpose A

private theorem twenty_seven_mul_det_sq_le_frob_sq_cube (A : Matrix (Fin 3) (Fin 3) ℝ) :
    27 * A.det ^ 2 ≤ (‖A‖ ^ 2) ^ 3 := by
  set r0 : ℝ := A 0 0 ^ 2 + A 0 1 ^ 2 + A 0 2 ^ 2
  set r1 : ℝ := A 1 0 ^ 2 + A 1 1 ^ 2 + A 1 2 ^ 2
  set r2 : ℝ := A 2 0 ^ 2 + A 2 1 ^ 2 + A 2 2 ^ 2
  set c0 : ℝ := A 1 1 * A 2 2 - A 1 2 * A 2 1
  set c1 : ℝ := A 1 2 * A 2 0 - A 1 0 * A 2 2
  set c2 : ℝ := A 1 0 * A 2 1 - A 1 1 * A 2 0
  have hdet : A.det = A 0 0 * c0 + A 0 1 * c1 + A 0 2 * c2 := by
    rw [Matrix.det_fin_three]
    dsimp only [c0, c1, c2]
    ring
  have hcs : A.det ^ 2 ≤ r0 * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) := by
    rw [hdet]
    have hdiff :
        r0 * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) - (A 0 0 * c0 + A 0 1 * c1 + A 0 2 * c2) ^ 2 =
          (A 0 0 * c1 - A 0 1 * c0) ^ 2 + (A 0 0 * c2 - A 0 2 * c0) ^ 2 +
            (A 0 1 * c2 - A 0 2 * c1) ^ 2 := by
      dsimp only [r0]
      ring
    nlinarith [sq_nonneg (A 0 0 * c1 - A 0 1 * c0),
      sq_nonneg (A 0 0 * c2 - A 0 2 * c0), sq_nonneg (A 0 1 * c2 - A 0 2 * c1)]
  have hlag : c0 ^ 2 + c1 ^ 2 + c2 ^ 2 ≤ r1 * r2 := by
    have hdiff :
        r1 * r2 - (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) =
          (A 1 0 * A 2 0 + A 1 1 * A 2 1 + A 1 2 * A 2 2) ^ 2 := by
      dsimp only [r1, r2, c0, c1, c2]
      ring
    nlinarith [sq_nonneg (A 1 0 * A 2 0 + A 1 1 * A 2 1 + A 1 2 * A 2 2)]
  have hr0 : 0 ≤ r0 := by dsimp only [r0]; positivity
  have hr1 : 0 ≤ r1 := by dsimp only [r1]; positivity
  have hr2 : 0 ≤ r2 := by dsimp only [r2]; positivity
  have hhad : A.det ^ 2 ≤ r0 * r1 * r2 := by
    calc
      A.det ^ 2 ≤ r0 * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) := hcs
      _ ≤ r0 * (r1 * r2) := mul_le_mul_of_nonneg_left hlag hr0
      _ = r0 * r1 * r2 := (mul_assoc _ _ _).symm
  have hamgm : 27 * (r0 * r1 * r2) ≤ (r0 + r1 + r2) ^ 3 := by
    have hdiff :
        2 * ((r0 + r1 + r2) ^ 3 - 27 * (r0 * r1 * r2)) =
          (r0 + r1 + r2) * ((r0 - r1) ^ 2 + (r1 - r2) ^ 2 + (r2 - r0) ^ 2) +
          6 * (r0 * (r1 - r2) ^ 2 + r1 * (r2 - r0) ^ 2 + r2 * (r0 - r1) ^ 2) := by ring
    have hpos1 : 0 ≤ (r0 + r1 + r2) * ((r0 - r1) ^ 2 + (r1 - r2) ^ 2 + (r2 - r0) ^ 2) := by
      positivity
    have hpos2 : 0 ≤ r0 * (r1 - r2) ^ 2 + r1 * (r2 - r0) ^ 2 + r2 * (r0 - r1) ^ 2 := by
      positivity
    linarith
  have hfrob : ‖A‖ ^ 2 = r0 + r1 + r2 := by
    rw [frob_sq_eq_sum, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, r0, r1, r2]
  rw [hfrob]
  linarith

/-- Hadamard's inequality for $3 \times 3$ real matrices in the Frobenius norm:
$3^{3/2} \det A \le \|A\|^3$. -/
theorem hadamard_frob_det_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (3 : ℝ) ^ ((3 : ℝ) / 2) * A.det ≤ ‖A‖ ^ 3 := by
  have h27 : ((3 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 27 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3)]
    norm_num
  have hsq : ((3 : ℝ) ^ ((3 : ℝ) / 2) * A.det) ^ 2 ≤ (‖A‖ ^ 3) ^ 2 := by
    calc
      ((3 : ℝ) ^ ((3 : ℝ) / 2) * A.det) ^ 2
          = ((3 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 * A.det ^ 2 := mul_pow _ _ 2
      _ = 27 * A.det ^ 2 := by rw [h27]
      _ ≤ (‖A‖ ^ 2) ^ 3 := twenty_seven_mul_det_sq_le_frob_sq_cube A
      _ = (‖A‖ ^ 3) ^ 2 := by ring
  nlinarith [pow_nonneg (norm_nonneg A) 3]

/-- Consequence of Hadamard's inequality for $A \in M^{3\times 3}_+$:
$3 (\det A)^{-1/3} \le \|A\|^2 / \det A$. -/
theorem three_mul_rpow_det_le_frob_sq_div_det {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : 0 < A.det) :
    3 * A.det ^ (-(1 : ℝ) / 3) ≤ ‖A‖ ^ 2 / A.det := by
  have h1 : 0 ≤ 3 * A.det ^ (-(1 : ℝ) / 3) := by positivity
  have h2 : 0 ≤ ‖A‖ ^ 2 / A.det := div_nonneg (sq_nonneg _) hA.le
  rw [← pow_le_pow_iff_left₀ h1 h2 (by norm_num : (3 : ℕ) ≠ 0)]
  have hrpow : (A.det ^ (-(1 : ℝ) / 3)) ^ 3 = A.det⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
    norm_num
    rw [Real.rpow_neg_one]
  rw [mul_pow, hrpow, div_pow]
  have hhad := twenty_seven_mul_det_sq_le_frob_sq_cube A
  rw [le_div_iff₀ (pow_pos hA 3)]
  have hcancel : (3 : ℝ) ^ 3 * A.det⁻¹ * A.det ^ 3 = 27 * A.det ^ 2 := by
    have hne : A.det ≠ 0 := hA.ne'
    field_simp
    ring
  rw [hcancel]
  exact hhad

/-- The frame-indifferent and isotropic polyconvex free-energy density
$\psi(A) = \|A\|^2 / \det A$. -/
noncomputable def fiexEnergy (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ‖A‖ ^ 2 / A.det

/-- Definitional expansion of `fiexEnergy`. -/
theorem fiexEnergy_def :
    fiexEnergy = fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ ‖A‖ ^ 2 / A.det := rfl

@[simp, grind =]
theorem fiexEnergy_apply (A : Matrix (Fin 3) (Fin 3) ℝ) :
    fiexEnergy A = ‖A‖ ^ 2 / A.det := rfl

/-- The literal piecewise polyconvex representation of `fiexEnergy` given by
$g(A, H, \delta) = \|A\|^2 / \delta$ for $\delta > 0$, $0$ at $(0, 0, 0)$, and $\infty$
otherwise. -/
noncomputable def fiexRep
    (p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) : EReal :=
  if 0 < p.2.2 then ((‖p.1‖ ^ 2 / p.2.2 : ℝ) : EReal)
  else if p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2 = 0 then 0
  else ⊤

/-- Definitional expansion of `fiexRep`. -/
theorem fiexRep_def :
    fiexRep = fun p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ ↦
      if 0 < p.2.2 then ((‖p.1‖ ^ 2 / p.2.2 : ℝ) : EReal)
      else if p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2 = 0 then 0
      else ⊤ := rfl

@[simp, grind =]
theorem fiexRep_apply (A H : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) :
    fiexRep (A, H, δ) =
      if 0 < δ then ((‖A‖ ^ 2 / δ : ℝ) : EReal)
      else if A = 0 ∧ H = 0 ∧ δ = 0 then 0
      else ⊤ := rfl

/-- The lower semicontinuous convex regularization of `fiexRep`, setting
$g_{\mathrm{lsc}}(A, H, \delta) = 0$ whenever $A = 0$ and $\delta = 0$ (independently of $H$). -/
noncomputable def fiexRepLsc
    (p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) : EReal :=
  if 0 < p.2.2 then ((‖p.1‖ ^ 2 / p.2.2 : ℝ) : EReal)
  else if p.1 = 0 ∧ p.2.2 = 0 then 0
  else ⊤

/-- Definitional expansion of `fiexRepLsc`. -/
theorem fiexRepLsc_def :
    fiexRepLsc = fun p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ ↦
      if 0 < p.2.2 then ((‖p.1‖ ^ 2 / p.2.2 : ℝ) : EReal)
      else if p.1 = 0 ∧ p.2.2 = 0 then 0
      else ⊤ := rfl

@[simp, grind =]
theorem fiexRepLsc_apply (A H : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) :
    fiexRepLsc (A, H, δ) =
      if 0 < δ then ((‖A‖ ^ 2 / δ : ℝ) : EReal)
      else if A = 0 ∧ δ = 0 then 0
      else ⊤ := rfl

private theorem fiex_quad_convex_ineq {A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ} {δ₁ δ₂ a b : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • A₁ + b • A₂‖ ^ 2 / (a * δ₁ + b * δ₂) ≤
      a * (‖A₁‖ ^ 2 / δ₁) + b * (‖A₂‖ ^ 2 / δ₂) := by
  have hden : 0 < a * δ₁ + b * δ₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hδ₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hδ₁) (mul_nonneg hb hδ₂.le)
  have hnorm : ‖a • A₁ + b • A₂‖ ≤ a * ‖A₁‖ + b * ‖A₂‖ := by
    calc
      ‖a • A₁ + b • A₂‖ ≤ ‖a • A₁‖ + ‖b • A₂‖ := norm_add_le _ _
      _ = a * ‖A₁‖ + b * ‖A₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • A₁ + b • A₂‖ ^ 2 ≤ (a * ‖A₁‖ + b * ‖A₂‖) ^ 2 := by
    nlinarith [norm_nonneg (a • A₁ + b • A₂)]
  rw [div_le_iff₀ hden]
  have hcs :
      (a * ‖A₁‖ + b * ‖A₂‖) ^ 2 ≤
        (a * (‖A₁‖ ^ 2 / δ₁) + b * (‖A₂‖ ^ 2 / δ₂)) * (a * δ₁ + b * δ₂) := by
    have hmul :
        (a * ‖A₁‖ + b * ‖A₂‖) ^ 2 * (δ₁ * δ₂) ≤
          (a * ‖A₁‖ ^ 2 * δ₂ + b * ‖A₂‖ ^ 2 * δ₁) * (a * δ₁ + b * δ₂) := by
      have hdiff :
          (a * ‖A₁‖ ^ 2 * δ₂ + b * ‖A₂‖ ^ 2 * δ₁) * (a * δ₁ + b * δ₂) -
            (a * ‖A₁‖ + b * ‖A₂‖) ^ 2 * (δ₁ * δ₂) =
            a * b * (‖A₁‖ * δ₂ - ‖A₂‖ * δ₁) ^ 2 := by ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (‖A₁‖ * δ₂ - ‖A₂‖ * δ₁)]
    have hprod : 0 < δ₁ * δ₂ := mul_pos hδ₁ hδ₂
    have heq :
        (a * (‖A₁‖ ^ 2 / δ₁) + b * (‖A₂‖ ^ 2 / δ₂)) * (a * δ₁ + b * δ₂) * (δ₁ * δ₂) =
          (a * ‖A₁‖ ^ 2 * δ₂ + b * ‖A₂‖ ^ 2 * δ₁) * (a * δ₁ + b * δ₂) := by
      have h1 : δ₁ ≠ 0 := hδ₁.ne'
      have h2 : δ₂ ≠ 0 := hδ₂.ne'
      field_simp
    nlinarith
  linarith

/-- Convexity of the real epigraph of `fiexRep`. -/
theorem convex_epigraph_fiexRep :
    Convex ℝ {p : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
      fiexRep p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨⟨A₁, H₁, δ₁⟩, r₁⟩ h₁ ⟨⟨A₂, H₂, δ₂⟩, r₂⟩ h₂ a b ha hb hab
  change fiexRep (a • A₁ + b • A₂, a • H₁ + b • H₂, a * δ₁ + b * δ₂) ≤
    ((a * r₁ + b * r₂ : ℝ) : EReal)
  change fiexRep (A₁, H₁, δ₁) ≤ (r₁ : EReal) at h₁
  change fiexRep (A₂, H₂, δ₂) ≤ (r₂ : EReal) at h₂
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using h₂
  rcases eq_or_lt_of_le hb with rfl | hb'
  · have ha1 : a = 1 := by linarith
    subst ha1
    simpa using h₁
  by_cases hδ₁ : 0 < δ₁
  · simp only [fiexRep_apply, hδ₁, ↓reduceIte, EReal.coe_le_coe_iff] at h₁
    by_cases hδ₂ : 0 < δ₂
    · simp only [fiexRep_apply, hδ₂, ↓reduceIte, EReal.coe_le_coe_iff] at h₂
      have hδ : 0 < a * δ₁ + b * δ₂ := by nlinarith
      simp only [fiexRep_apply, hδ, ↓reduceIte, EReal.coe_le_coe_iff]
      calc
        ‖a • A₁ + b • A₂‖ ^ 2 / (a * δ₁ + b * δ₂)
            ≤ a * (‖A₁‖ ^ 2 / δ₁) + b * (‖A₂‖ ^ 2 / δ₂) :=
          fiex_quad_convex_ineq hδ₁ hδ₂ ha hb hab
        _ ≤ a * r₁ + b * r₂ := by nlinarith
    · simp only [fiexRep_apply, hδ₂, ↓reduceIte] at h₂
      split_ifs at h₂ with hzero₂
      · rcases hzero₂ with ⟨rfl, rfl, rfl⟩
        have hr₂ : 0 ≤ r₂ := EReal.coe_nonneg.mp h₂
        have hδ : 0 < a * δ₁ := mul_pos ha' hδ₁
        simp only [fiexRep_apply, smul_zero, add_zero, mul_zero, hδ, ↓reduceIte,
          EReal.coe_le_coe_iff]
        rw [norm_smul, Real.norm_of_nonneg ha, mul_pow]
        have hcalc : a ^ 2 * ‖A₁‖ ^ 2 / (a * δ₁) = a * (‖A₁‖ ^ 2 / δ₁) := by
          have ha0 : a ≠ 0 := ha'.ne'
          field_simp
        rw [hcalc]
        nlinarith
      · exact absurd h₂ (by simp)
  · simp only [fiexRep_apply, hδ₁, ↓reduceIte] at h₁
    split_ifs at h₁ with hzero₁
    · rcases hzero₁ with ⟨rfl, rfl, rfl⟩
      have hr₁ : 0 ≤ r₁ := EReal.coe_nonneg.mp h₁
      by_cases hδ₂ : 0 < δ₂
      · simp only [fiexRep_apply, hδ₂, ↓reduceIte, EReal.coe_le_coe_iff] at h₂
        have hδ : 0 < b * δ₂ := mul_pos hb' hδ₂
        simp only [fiexRep_apply, smul_zero, zero_add, mul_zero, hδ, ↓reduceIte,
          EReal.coe_le_coe_iff]
        rw [norm_smul, Real.norm_of_nonneg hb, mul_pow]
        have hcalc : b ^ 2 * ‖A₂‖ ^ 2 / (b * δ₂) = b * (‖A₂‖ ^ 2 / δ₂) := by
          have hb0 : b ≠ 0 := hb'.ne'
          field_simp
        rw [hcalc]
        nlinarith
      · simp only [fiexRep_apply, hδ₂, ↓reduceIte] at h₂
        split_ifs at h₂ with hzero₂
        · rcases hzero₂ with ⟨rfl, rfl, rfl⟩
          have hr₂ : 0 ≤ r₂ := EReal.coe_nonneg.mp h₂
          simp only [fiexRep_apply, smul_zero, add_zero, mul_zero, lt_self_iff_false, ↓reduceIte,
            and_self, EReal.coe_nonneg]
          nlinarith
        · exact absurd h₂ (by simp)
    · exact absurd h₁ (by simp)

/-- Convexity of the real epigraph of `fiexRepLsc`. -/
theorem convex_epigraph_fiexRepLsc :
    Convex ℝ {p : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
      fiexRepLsc p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨⟨A₁, H₁, δ₁⟩, r₁⟩ h₁ ⟨⟨A₂, H₂, δ₂⟩, r₂⟩ h₂ a b ha hb hab
  change fiexRepLsc (a • A₁ + b • A₂, a • H₁ + b • H₂, a * δ₁ + b * δ₂) ≤
    ((a * r₁ + b * r₂ : ℝ) : EReal)
  change fiexRepLsc (A₁, H₁, δ₁) ≤ (r₁ : EReal) at h₁
  change fiexRepLsc (A₂, H₂, δ₂) ≤ (r₂ : EReal) at h₂
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using h₂
  rcases eq_or_lt_of_le hb with rfl | hb'
  · have ha1 : a = 1 := by linarith
    subst ha1
    simpa using h₁
  by_cases hδ₁ : 0 < δ₁
  · simp only [fiexRepLsc_apply, hδ₁, ↓reduceIte, EReal.coe_le_coe_iff] at h₁
    by_cases hδ₂ : 0 < δ₂
    · simp only [fiexRepLsc_apply, hδ₂, ↓reduceIte, EReal.coe_le_coe_iff] at h₂
      have hδ : 0 < a * δ₁ + b * δ₂ := by nlinarith
      simp only [fiexRepLsc_apply, hδ, ↓reduceIte, EReal.coe_le_coe_iff]
      calc
        ‖a • A₁ + b • A₂‖ ^ 2 / (a * δ₁ + b * δ₂)
            ≤ a * (‖A₁‖ ^ 2 / δ₁) + b * (‖A₂‖ ^ 2 / δ₂) :=
          fiex_quad_convex_ineq hδ₁ hδ₂ ha hb hab
        _ ≤ a * r₁ + b * r₂ := by nlinarith
    · simp only [fiexRepLsc_apply, hδ₂, ↓reduceIte] at h₂
      split_ifs at h₂ with hzero₂
      · rcases hzero₂ with ⟨rfl, rfl⟩
        have hr₂ : 0 ≤ r₂ := EReal.coe_nonneg.mp h₂
        have hδ : 0 < a * δ₁ := mul_pos ha' hδ₁
        simp only [fiexRepLsc_apply, smul_zero, add_zero, mul_zero, hδ, ↓reduceIte,
          EReal.coe_le_coe_iff]
        rw [norm_smul, Real.norm_of_nonneg ha, mul_pow]
        have hcalc : a ^ 2 * ‖A₁‖ ^ 2 / (a * δ₁) = a * (‖A₁‖ ^ 2 / δ₁) := by
          have ha0 : a ≠ 0 := ha'.ne'
          field_simp
        rw [hcalc]
        nlinarith
      · exact absurd h₂ (by simp)
  · simp only [fiexRepLsc_apply, hδ₁, ↓reduceIte] at h₁
    split_ifs at h₁ with hzero₁
    · rcases hzero₁ with ⟨rfl, rfl⟩
      have hr₁ : 0 ≤ r₁ := EReal.coe_nonneg.mp h₁
      by_cases hδ₂ : 0 < δ₂
      · simp only [fiexRepLsc_apply, hδ₂, ↓reduceIte, EReal.coe_le_coe_iff] at h₂
        have hδ : 0 < b * δ₂ := mul_pos hb' hδ₂
        simp only [fiexRepLsc_apply, smul_zero, zero_add, mul_zero, hδ, ↓reduceIte,
          EReal.coe_le_coe_iff]
        rw [norm_smul, Real.norm_of_nonneg hb, mul_pow]
        have hcalc : b ^ 2 * ‖A₂‖ ^ 2 / (b * δ₂) = b * (‖A₂‖ ^ 2 / δ₂) := by
          have hb0 : b ≠ 0 := hb'.ne'
          field_simp
        rw [hcalc]
        nlinarith
      · simp only [fiexRepLsc_apply, hδ₂, ↓reduceIte] at h₂
        split_ifs at h₂ with hzero₂
        · rcases hzero₂ with ⟨rfl, rfl⟩
          have hr₂ : 0 ≤ r₂ := EReal.coe_nonneg.mp h₂
          simp only [fiexRepLsc_apply, smul_zero, add_zero, mul_zero, lt_self_iff_false, ↓reduceIte,
            and_self, EReal.coe_nonneg]
          nlinarith
        · exact absurd h₂ (by simp)
    · exact absurd h₁ (by simp)

/-- Lower semicontinuity of the repaired polyconvex representation `fiexRepLsc`. -/
theorem lowerSemicontinuous_fiexRepLsc : LowerSemicontinuous fiexRepLsc := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y using EReal.rec with
  | bot =>
    have hempty : fiexRepLsc ⁻¹' Iic (⊥ : EReal) = ∅ := by
      ext ⟨A, H, δ⟩
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      rw [fiexRepLsc_apply]
      split_ifs
      · exact EReal.bot_lt_coe _
      · exact EReal.bot_lt_coe 0
      · exact bot_lt_top
    rw [hempty]
    exact isClosed_empty
  | top =>
    have huniv : fiexRepLsc ⁻¹' Iic (⊤ : EReal) = univ := by
      ext p
      simp
    rw [huniv]
    exact isClosed_univ
  | coe r =>
    by_cases hr : 0 ≤ r
    · have hset : fiexRepLsc ⁻¹' Iic (r : EReal) =
          {p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ |
            0 ≤ p.2.2 ∧ ‖p.1‖ ^ 2 ≤ r * p.2.2} := by
        ext ⟨A, H, δ⟩
        simp only [mem_preimage, mem_Iic, mem_ofPred_eq, fiexRepLsc_apply]
        constructor
        · intro h
          by_cases hδ : 0 < δ
          · simp only [hδ, ↓reduceIte, EReal.coe_le_coe_iff, div_le_iff₀ hδ] at h
            exact ⟨hδ.le, h⟩
          · simp only [hδ, ↓reduceIte] at h
            split_ifs at h with hz
            · rcases hz with ⟨rfl, rfl⟩
              simp
            · exact absurd h (by simp)
        · rintro ⟨hδ, hle⟩
          rcases eq_or_lt_of_le hδ with rfl | hδ'
          · have hA0 : A = 0 := by
              have hsq : ‖A‖ ^ 2 ≤ 0 := by simpa using hle
              have hn0 : ‖A‖ = 0 := by nlinarith [norm_nonneg A]
              exact norm_eq_zero.mp hn0
            subst hA0
            simpa using hr
          · simp only [hδ', ↓reduceIte, EReal.coe_le_coe_iff, div_le_iff₀ hδ']
            exact hle
      rw [hset]
      have hc1 : IsClosed {p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ |
          0 ≤ p.2.2} :=
        isClosed_le continuous_const (continuous_snd.comp continuous_snd)
      have hc2 : IsClosed {p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ |
          ‖p.1‖ ^ 2 ≤ r * p.2.2} :=
        isClosed_le ((continuous_norm.comp continuous_fst).pow 2)
          (continuous_const.mul (continuous_snd.comp continuous_snd))
      exact hc1.inter hc2
    · have hempty : fiexRepLsc ⁻¹' Iic (r : EReal) = ∅ := by
        ext ⟨A, H, δ⟩
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        rw [fiexRepLsc_apply]
        split_ifs with hδ hz
        · rw [EReal.coe_lt_coe_iff]
          have hnn : 0 ≤ ‖A‖ ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
          linarith
        · exact_mod_cast lt_of_not_ge hr
        · exact EReal.coe_lt_top r
      rw [hempty]
      exact isClosed_empty

/-- Counterexample witnessing that the literal piecewise formula `fiexRep` is not lower
semicontinuous on the closed half-space $M^{3\times 3} \times M^{3\times 3} \times [0, \infty)$,
because `(0, 1, 1 / (n + 1)) → (0, 1, 0)` with `fiexRep (0, 1, 1 / (n + 1)) = 0` while
`fiexRep (0, 1, 0) = ⊤`. -/
theorem not_lowerSemicontinuousOn_fiexRep :
    ¬ LowerSemicontinuousOn fiexRep
      {p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ | 0 ≤ p.2.2} := by
  intro hlsc
  let p₀ : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ := (0, 1, 0)
  have hp₀ : p₀ ∈ {p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ | 0 ≤ p.2.2} :=
    show (0 : ℝ) ≤ p₀.2.2 from le_rfl
  have hval : fiexRep p₀ = ⊤ := by
    have h1ne0 : (1 : Matrix (Fin 3) (Fin 3) ℝ) ≠ 0 := one_ne_zero
    simp [p₀, fiexRep_apply, h1ne0]
  have hlt : (1 : EReal) < fiexRep p₀ := by rw [hval]; exact EReal.coe_lt_top 1
  have hev := hlsc p₀ hp₀ (1 : EReal) hlt
  obtain ⟨U, hU_open, hp₀U, hU_sub⟩ := mem_nhdsWithin.mp hev
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open p₀ hp₀U
  let q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ := (0, 1, ε / 2)
  have hq_ball : q ∈ Metric.ball p₀ ε := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    simp only [p₀, q, dist_self, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    rw [max_eq_right (half_pos hε).le, max_eq_right (half_pos hε).le]
    linarith
  have hq_gt : (1 : EReal) < fiexRep q :=
    hU_sub ⟨hball hq_ball, show (0 : ℝ) ≤ q.2.2 by positivity⟩
  have hq_eq : fiexRep q = 0 := by
    simp [q, fiexRep_apply, half_pos hε]
  rw [hq_eq] at hq_gt
  exact absurd hq_gt (by norm_num)

/-- Counterexample witnessing that the literal piecewise formula `fiexRep` is not globally lower
semicontinuous. -/
theorem not_lowerSemicontinuous_fiexRep : ¬ LowerSemicontinuous fiexRep :=
  fun h ↦ not_lowerSemicontinuousOn_fiexRep (h.lowerSemicontinuousOn _)

/-- Complete verification of the properties of the frame-indifferent, isotropic, smooth
polyconvex free-energy density `fiexEnergy` ($\psi(A) = \|A\|^2 / \det A$) and its
representations `fiexRep` and `fiexRepLsc`. -/
theorem fiexEnergy_properties :
    ContDiffOn ℝ ∞ fiexEnergy mat3PosDet ∧
    (∀ A ∈ mat3PosDet, 0 ≤ fiexEnergy A) ∧
    IsFrameIndifferent3D fiexEnergy ∧
    IsIsotropic3D fiexEnergy ∧
    Convex ℝ {p : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
      fiexRep p.1 ≤ (p.2 : EReal)} ∧
    (∀ p, (0 : EReal) ≤ fiexRep p) ∧
    (∀ A ∈ mat3PosDet, fiexRep (A, cof3 A, A.det) = (fiexEnergy A : EReal)) ∧
    fiexRep (0, 0, 0) = 0 ∧
    Convex ℝ {p : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
      fiexRepLsc p.1 ≤ (p.2 : EReal)} ∧
    LowerSemicontinuous fiexRepLsc ∧
    (∀ p, (0 : EReal) ≤ fiexRepLsc p) ∧
    (∀ A ∈ mat3PosDet, fiexRepLsc (A, cof3 A, A.det) = (fiexEnergy A : EReal)) ∧
    fiexRepLsc (0, 0, 0) = 0 ∧
    IsPolyconvex3D fiexEnergy ∧
    BlowsUpAsDetTendstoZero fiexEnergy := by
  have hsmooth : ContDiffOn ℝ ∞ fiexEnergy mat3PosDet := by
    have hnum : ContDiff ℝ ∞ (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ ‖A‖ ^ 2) := by
      have hsum : (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ ‖A‖ ^ 2) =
          fun A ↦ ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2 := by
        ext A
        exact frob_sq_eq_sum A
      rw [hsum]
      exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (contDiff_entry i j).pow 2
    exact hnum.contDiffOn.div contDiff_det_fin_three.contDiffOn
      fun A hA ↦ (mem_mat3PosDet.mp hA).ne'
  have hnonneg : ∀ A ∈ mat3PosDet, 0 ≤ fiexEnergy A :=
    fun A hA ↦ div_nonneg (sq_nonneg _) (mem_mat3PosDet.mp hA).le
  have hfi : IsFrameIndifferent3D fiexEnergy := by
    intro R A _
    simp only [fiexEnergy_apply, frob_norm_mul_so3_left, Matrix.det_mul, so3_det_eq_one, one_mul]
  have hiso : IsIsotropic3D fiexEnergy := by
    intro Q A _
    simp only [fiexEnergy_apply, frob_norm_mul_so3_right, Matrix.det_mul, so3_det_eq_one, mul_one]
  have hrep_nn : ∀ p, (0 : EReal) ≤ fiexRep p := by
    rintro ⟨A, H, δ⟩
    rw [fiexRep_apply]
    split_ifs with hδ
    · exact EReal.coe_nonneg.mpr (div_nonneg (sq_nonneg _) hδ.le)
    · exact le_rfl
    · exact le_top
  have hrep_eq : ∀ A ∈ mat3PosDet, fiexRep (A, cof3 A, A.det) = (fiexEnergy A : EReal) := by
    intro A hA
    simp only [fiexRep_apply, mem_mat3PosDet.mp hA, ↓reduceIte, fiexEnergy_apply]
  have hrep_zero : fiexRep (0, 0, 0) = 0 := by simp [fiexRep_apply]
  have hlsc_nn : ∀ p, (0 : EReal) ≤ fiexRepLsc p := by
    rintro ⟨A, H, δ⟩
    rw [fiexRepLsc_apply]
    split_ifs with hδ
    · exact EReal.coe_nonneg.mpr (div_nonneg (sq_nonneg _) hδ.le)
    · exact le_rfl
    · exact le_top
  have hlsc_eq : ∀ A ∈ mat3PosDet, fiexRepLsc (A, cof3 A, A.det) = (fiexEnergy A : EReal) := by
    intro A hA
    simp only [fiexRepLsc_apply, mem_mat3PosDet.mp hA, ↓reduceIte, fiexEnergy_apply]
  have hlsc_zero : fiexRepLsc (0, 0, 0) = 0 := by simp [fiexRepLsc_apply]
  have hpoly : IsPolyconvex3D fiexEnergy :=
    ⟨fiexRepLsc, convex_epigraph_fiexRepLsc,
      fun A H δ _ hbot ↦ by
        have h0 := hlsc_nn (A, H, δ)
        rw [hbot] at h0
        exact absurd h0 (by simp),
      fun A hA ↦ hlsc_eq A hA⟩
  have hblow : BlowsUpAsDetTendstoZero fiexEnergy := by
    intro M
    let C : ℝ := max M 1
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    refine ⟨(3 / C) ^ 3, by positivity, fun A hA hlt ↦ ?_⟩
    have hlow := three_mul_rpow_det_le_frob_sq_div_det hA
    have hpow : A.det ^ ((1 : ℝ) / 3) ≤ 3 / C := by
      have h1 : 0 ≤ A.det ^ ((1 : ℝ) / 3) := by positivity
      have h2 : 0 ≤ 3 / C := by positivity
      rw [← pow_le_pow_iff_left₀ h1 h2 (by norm_num : (3 : ℕ) ≠ 0)]
      have hc : (A.det ^ ((1 : ℝ) / 3)) ^ 3 = A.det := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
        norm_num
      rw [hc]
      exact hlt.le
    have hinv : C ≤ 3 * A.det ^ (-(1 : ℝ) / 3) := by
      have hpos : 0 < A.det ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hA _
      have hneg : A.det ^ (-(1 : ℝ) / 3) = (A.det ^ ((1 : ℝ) / 3))⁻¹ := by
        rw [neg_div, Real.rpow_neg hA.le]
      rw [hneg]
      have hle : C * A.det ^ ((1 : ℝ) / 3) ≤ 3 := by
        have := (le_div_iff₀ hC).mp hpow
        linarith
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      exact hle
    have hMC : M ≤ C := le_max_left M 1
    rw [fiexEnergy_apply]
    linarith
  exact ⟨hsmooth, hnonneg, hfi, hiso, convex_epigraph_fiexRep, hrep_nn, hrep_eq, hrep_zero,
    convex_epigraph_fiexRepLsc, lowerSemicontinuous_fiexRepLsc, hlsc_nn, hlsc_eq, hlsc_zero,
    hpoly, hblow⟩

end Papers.arxiv_2311_02671

end
