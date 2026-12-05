module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Faria Martins, Frank W Nijhoff, Daniel
   Riccombeni, "The Darboux-KP system as an integrable Chern-Simons multiform theory in infinite
   dimensional space", arXiv:2305.03182 (v1), https://arxiv.org/abs/2305.03182. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.FinSuppMatrix
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge

/-!
# Matrix-Valued Differential Forms and Curvature on Normed Spaces

This module formalizes the exterior algebra, exterior calculus, curvature `2`-forms, and Bianchi
identities for matrix-valued differential forms in Section 2 ("Higher-dimensional Chern-Simons
theories") of Joao Faria Martins, Frank W Nijhoff, and Daniel Riccombeni, *The Darboux-KP system as
an integrable Chern-Simons multiform theory in infinite dimensional space* (`arXiv:2305.03182v1`).

Working on an arbitrary real normed space `E` (including infinite-dimensional normed and Banach
spaces), we equip `m × m` matrix-valued differential `k`-forms with the matrix exterior wedge
product, recursive `2`-form wedge powers, matrix trace, and componentwise exterior derivative, and
establish the graded Leibniz rule, graded cyclicity of the matrix trace, and Bianchi identities for
the curvature `2`-form `\boldsymbol{F} = \mathrm{d}\boldsymbol{A} + \boldsymbol{A} \wedge
\boldsymbol{A}` and its `\lambda`-deformed counterpart `\boldsymbol{F}_\lambda =
\lambda\mathrm{d}\boldsymbol{A} + \lambda^2\boldsymbol{A}\wedge\boldsymbol{A}`.

## Main declarations

* `MatrixDiffForm`, `matrixDiffFormFinSuppEquiv`: `m × m` matrix-valued differential `k`-forms on
  `E` and their linear equivalence with finitely supported `(Fin m × Fin m)`-indexed forms.
* `castDiffForm`, `castMatrixForm`: degree transport of scalar and matrix differential forms.
* `oneMat`, `wedgeMat`, `wedgePowMat`, `trForm`, `dMat`, `IsSmoothMatrixForm`: identity `0`-form,
  matrix wedge product, recursive `2`-form wedge power, matrix trace, componentwise exterior
  derivative, and entrywise `C^\infty` regularity.
* `dMat_dMat`, `dMat_wedgeMat`, `trForm_wedgeMat_comm`, `extDeriv_trForm`: nilpotency of `dMat`,
  graded Leibniz rule, graded cyclicity of `trForm`, and commutation of `extDeriv` with `trForm`.
* `curvatureForm`, `deformedCurvature`, `variationCurvature`, `dMat_curvatureForm`,
  `dMat_deformedCurvature`, `curvatureForm_add_smul`: curvature `2`-form, `\lambda`-deformed
  curvature, first variation of curvature, Bianchi identities, and Taylor expansion of curvature.

## Source correspondence

* Section 2, lines 322–330: matrix-valued connection `1`-forms, matrix wedge product `wedgeMat`,
  matrix trace `trForm`, and curvature `curvatureForm`
  (`\boldsymbol{F} = \mathrm{d}\boldsymbol{A} + \boldsymbol{A} \wedge \boldsymbol{A}`).
* Section 2, Equation `\eqref{eq:hi-CS}` (lines 350–352) and lines 358–359: `\lambda`-deformed
  curvature `deformedCurvature`, `wedgePowMat`, `variationCurvature`, and Bianchi identities
  `dMat_curvatureForm`, `dMat_deformedCurvature` underlying the Chern-Simons transgression proof.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03182

open ContinuousAlternatingMap
open scoped ContDiff

section BasicDefs

/-- An `m × m` matrix-valued differential `k`-form on a real normed space `E`. -/
abbrev MatrixDiffForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m k : ℕ) :=
  Matrix (Fin m) (Fin m) (E → E [⋀^Fin k]→L[ℝ] ℝ)

/-- Linear equivalence between `m × m` matrix-valued `k`-forms and finitely supported
`(Fin m × Fin m)`-indexed differential `k`-forms. -/
noncomputable def matrixDiffFormFinSuppEquiv (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m k : ℕ) :
    Matrix.FinSuppMatrix (Fin m) (E → E [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ] MatrixDiffForm E m k where
  toFun A := Matrix.of A.entry
  invFun Ω := ⟨Finsupp.equivFunOnFinite.symm (Function.uncurry Ω)⟩
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext i j; rfl
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m k l p : ℕ}

@[simp] theorem matrixDiffFormFinSuppEquiv_apply
    (A : Matrix.FinSuppMatrix (Fin m) (E → E [⋀^Fin k]→L[ℝ] ℝ)) (i j : Fin m) :
    matrixDiffFormFinSuppEquiv E m k A i j = A.entry i j := by rfl

@[simp] theorem matrixDiffFormFinSuppEquiv_symm_apply (Ω : MatrixDiffForm E m k) (i j : Fin m) :
    ((matrixDiffFormFinSuppEquiv E m k).symm Ω).entry i j = Ω i j := by rfl

/-- Entrywise characterization of equality of matrix-valued differential forms. -/
theorem matrixDiffForm_ext_iff {Ω₁ Ω₂ : MatrixDiffForm E m k} :
    Ω₁ = Ω₂ ↔ ∀ i j x v, Ω₁ i j x v = Ω₂ i j x v :=
  ⟨fun h i j x v ↦ by rw [h], fun h ↦ by ext i j x v; exact h i j x v⟩

/-- Transport a scalar-valued differential form across a propositional equality of degrees. -/
def castDiffForm {k₁ k₂ : ℕ} (h : k₁ = k₂) (φ : E → E [⋀^Fin k₁]→L[ℝ] ℝ) :
    E → E [⋀^Fin k₂]→L[ℝ] ℝ :=
  h ▸ φ

theorem castDiffForm_def {k₁ k₂ : ℕ} (h : k₁ = k₂) (φ : E → E [⋀^Fin k₁]→L[ℝ] ℝ) :
    castDiffForm h φ = h ▸ φ := by rfl

@[simp] theorem castDiffForm_rfl (φ : E → E [⋀^Fin k]→L[ℝ] ℝ) : castDiffForm rfl φ = φ := by rfl

/-- Evaluating a degree-transported scalar form reindexes the input vectors via `Fin.cast`. -/
@[simp] theorem castDiffForm_apply {k₁ k₂ : ℕ} (h : k₁ = k₂) (φ : E → E [⋀^Fin k₁]→L[ℝ] ℝ)
    (x : E) (v : Fin k₂ → E) :
    castDiffForm h φ x v = φ x (v ∘ Fin.cast h) := by subst h; rfl

/-- Transport a matrix-valued differential form across a propositional equality of degrees. -/
def castMatrixForm {k₁ k₂ : ℕ} (h : k₁ = k₂) (Ω : MatrixDiffForm E m k₁) :
    MatrixDiffForm E m k₂ :=
  h ▸ Ω

theorem castMatrixForm_def {k₁ k₂ : ℕ} (h : k₁ = k₂) (Ω : MatrixDiffForm E m k₁) :
    castMatrixForm h Ω = h ▸ Ω := by rfl

@[simp] theorem castMatrixForm_rfl (Ω : MatrixDiffForm E m k) : castMatrixForm rfl Ω = Ω := by rfl

/-- Evaluating an entry of a degree-transported matrix form reindexes the input vectors. -/
@[simp] theorem castMatrixForm_apply {k₁ k₂ : ℕ} (h : k₁ = k₂) (Ω : MatrixDiffForm E m k₁)
    (i j : Fin m) (x : E) (v : Fin k₂ → E) :
    castMatrixForm h Ω i j x v = Ω i j x (v ∘ Fin.cast h) := by subst h; rfl

/-- The identity `m × m` matrix `0`-form with constant unit diagonal entries. -/
noncomputable def oneMat : MatrixDiffForm E m 0 :=
  Matrix.diagonal fun _ _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1

theorem oneMat_def :
    oneMat (E := E) (m := m) =
      Matrix.diagonal fun _ _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 := by rfl

@[simp] theorem oneMat_apply (i j : Fin m) :
    oneMat (E := E) (m := m) i j =
      if i = j then (fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1)
      else (0 : E → E [⋀^Fin 0]→L[ℝ] ℝ) := by
  exact Matrix.diagonal_apply _ i j

/-- Matrix wedge product of a matrix-valued `k`-form and a matrix-valued `l`-form, combining
matrix multiplication with the exterior wedge product on scalar entries. -/
noncomputable def wedgeMat (A : MatrixDiffForm E m k) (B : MatrixDiffForm E m l) :
    MatrixDiffForm E m (k + l) :=
  fun i j x ↦ ∑ r, ContinuousAlternatingMap.wedge (A i r x) (B r j x)

theorem wedgeMat_def (A : MatrixDiffForm E m k) (B : MatrixDiffForm E m l) :
    wedgeMat A B = fun i j x ↦ ∑ r, ContinuousAlternatingMap.wedge (A i r x) (B r j x) := by rfl

@[simp] theorem wedgeMat_apply (A : MatrixDiffForm E m k) (B : MatrixDiffForm E m l)
    (i j : Fin m) (x : E) :
    wedgeMat A B i j x = ∑ r, ContinuousAlternatingMap.wedge (A i r x) (B r j x) := by rfl

/-- Recursive `n`-th matrix wedge power of a matrix-valued `2`-form, with `F^{\wedge 0} = I_m`
and `F^{\wedge (n + 1)} = F^{\wedge n} \wedge F`. -/
noncomputable def wedgePowMat (F : MatrixDiffForm E m 2) : (n : ℕ) → MatrixDiffForm E m (2 * n)
  | 0 => oneMat
  | n + 1 => wedgeMat (wedgePowMat F n) F

/-- Matrix trace of a matrix-valued `k`-form, summing the diagonal scalar `k`-forms. -/
noncomputable def trForm (Ω : MatrixDiffForm E m k) : E → E [⋀^Fin k]→L[ℝ] ℝ :=
  fun x ↦ ∑ i, Ω i i x

theorem trForm_def (Ω : MatrixDiffForm E m k) : trForm Ω = fun x ↦ ∑ i, Ω i i x := by rfl

@[simp] theorem trForm_apply (Ω : MatrixDiffForm E m k) (x : E) :
    trForm Ω x = ∑ i, Ω i i x := by rfl

/-- Componentwise exterior derivative of a matrix-valued `k`-form. -/
noncomputable def dMat (Ω : MatrixDiffForm E m k) : MatrixDiffForm E m (k + 1) :=
  fun i j ↦ extDeriv (Ω i j)

theorem dMat_def (Ω : MatrixDiffForm E m k) : dMat Ω = fun i j ↦ extDeriv (Ω i j) := by rfl

@[simp] theorem dMat_apply (Ω : MatrixDiffForm E m k) (i j : Fin m) :
    dMat Ω i j = extDeriv (Ω i j) := by rfl

/-- A matrix-valued differential `k`-form is smooth if every entry is `C^\infty` on `E`. -/
def IsSmoothMatrixForm (Ω : MatrixDiffForm E m k) : Prop :=
  ∀ i j, ContDiff ℝ ∞ (Ω i j)

theorem isSmoothMatrixForm_def (Ω : MatrixDiffForm E m k) :
    IsSmoothMatrixForm Ω = ∀ i j, ContDiff ℝ ∞ (Ω i j) := by rfl

@[simp] theorem isSmoothMatrixForm_iff {Ω : MatrixDiffForm E m k} :
    IsSmoothMatrixForm Ω ↔ ∀ i j, ContDiff ℝ ∞ (Ω i j) := by rfl

end BasicDefs

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m k l p : ℕ}

@[simp] theorem castDiffForm_add {k₁ k₂ : ℕ} (h : k₁ = k₂) (φ₁ φ₂ : E → E [⋀^Fin k₁]→L[ℝ] ℝ) :
    castDiffForm h (φ₁ + φ₂) = castDiffForm h φ₁ + castDiffForm h φ₂ := by subst h; rfl

@[simp] theorem castDiffForm_sub {k₁ k₂ : ℕ} (h : k₁ = k₂) (φ₁ φ₂ : E → E [⋀^Fin k₁]→L[ℝ] ℝ) :
    castDiffForm h (φ₁ - φ₂) = castDiffForm h φ₁ - castDiffForm h φ₂ := by subst h; rfl

@[simp] theorem castDiffForm_smul {k₁ k₂ : ℕ} (h : k₁ = k₂) (c : ℝ)
    (φ : E → E [⋀^Fin k₁]→L[ℝ] ℝ) :
    castDiffForm h (c • φ) = c • castDiffForm h φ := by subst h; rfl

@[simp] theorem castDiffForm_zero {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    castDiffForm h (0 : E → E [⋀^Fin k₁]→L[ℝ] ℝ) = 0 := by subst h; rfl

@[simp] theorem castDiffForm_trans {k₁ k₂ k₃ : ℕ} (h₁ : k₁ = k₂) (h₂ : k₂ = k₃)
    (φ : E → E [⋀^Fin k₁]→L[ℝ] ℝ) :
    castDiffForm h₂ (castDiffForm h₁ φ) = castDiffForm (h₁.trans h₂) φ := by
  subst h₁; subst h₂; rfl

@[simp] theorem castMatrixForm_add {k₁ k₂ : ℕ} (h : k₁ = k₂) (Ω₁ Ω₂ : MatrixDiffForm E m k₁) :
    castMatrixForm h (Ω₁ + Ω₂) = castMatrixForm h Ω₁ + castMatrixForm h Ω₂ := by subst h; rfl

@[simp] theorem castMatrixForm_sub {k₁ k₂ : ℕ} (h : k₁ = k₂) (Ω₁ Ω₂ : MatrixDiffForm E m k₁) :
    castMatrixForm h (Ω₁ - Ω₂) = castMatrixForm h Ω₁ - castMatrixForm h Ω₂ := by subst h; rfl

@[simp] theorem castMatrixForm_smul {k₁ k₂ : ℕ} (h : k₁ = k₂) (c : ℝ) (Ω : MatrixDiffForm E m k₁) :
    castMatrixForm h (c • Ω) = c • castMatrixForm h Ω := by subst h; rfl

@[simp] theorem castMatrixForm_zero {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    castMatrixForm h (0 : MatrixDiffForm E m k₁) = 0 := by subst h; rfl

@[simp] theorem castMatrixForm_trans {k₁ k₂ k₃ : ℕ} (h₁ : k₁ = k₂) (h₂ : k₂ = k₃)
    (Ω : MatrixDiffForm E m k₁) :
    castMatrixForm h₂ (castMatrixForm h₁ Ω) = castMatrixForm (h₁.trans h₂) Ω := by
  subst h₁; subst h₂; rfl

theorem wedgeMat_castMatrixForm_left {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (A : MatrixDiffForm E m k₁) (B : MatrixDiffForm E m l) :
    wedgeMat (castMatrixForm h A) B = castMatrixForm (by omega) (wedgeMat A B) := by subst h; rfl

theorem wedgeMat_castMatrixForm_right {l₁ l₂ : ℕ} (h : l₁ = l₂)
    (A : MatrixDiffForm E m k) (B : MatrixDiffForm E m l₁) :
    wedgeMat A (castMatrixForm h B) = castMatrixForm (by omega) (wedgeMat A B) := by subst h; rfl

@[simp] theorem wedgeMat_add_left (A₁ A₂ : MatrixDiffForm E m k) (B : MatrixDiffForm E m l) :
    wedgeMat (A₁ + A₂) B = wedgeMat A₁ B + wedgeMat A₂ B := by
  ext i j x v; simp [Finset.sum_add_distrib]

@[simp] theorem wedgeMat_add_right (A : MatrixDiffForm E m k) (B₁ B₂ : MatrixDiffForm E m l) :
    wedgeMat A (B₁ + B₂) = wedgeMat A B₁ + wedgeMat A B₂ := by
  ext i j x v; simp [Finset.sum_add_distrib]

@[simp] theorem wedgeMat_smul_left (c : ℝ) (A : MatrixDiffForm E m k) (B : MatrixDiffForm E m l) :
    wedgeMat (c • A) B = c • wedgeMat A B := by
  ext i j x v; simp [Finset.mul_sum]

@[simp] theorem wedgeMat_smul_right (c : ℝ) (A : MatrixDiffForm E m k) (B : MatrixDiffForm E m l) :
    wedgeMat A (c • B) = c • wedgeMat A B := by
  ext i j x v; simp [Finset.mul_sum]

@[simp] theorem wedgeMat_sub_left (A₁ A₂ : MatrixDiffForm E m k) (B : MatrixDiffForm E m l) :
    wedgeMat (A₁ - A₂) B = wedgeMat A₁ B - wedgeMat A₂ B := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ A₂, wedgeMat_add_left, wedgeMat_smul_left,
    neg_one_smul, ← sub_eq_add_neg]

@[simp] theorem wedgeMat_sub_right (A : MatrixDiffForm E m k) (B₁ B₂ : MatrixDiffForm E m l) :
    wedgeMat A (B₁ - B₂) = wedgeMat A B₁ - wedgeMat A B₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ B₂, wedgeMat_add_right, wedgeMat_smul_right,
    neg_one_smul, ← sub_eq_add_neg]

@[simp] theorem wedgeMat_zero_left (B : MatrixDiffForm E m l) :
    wedgeMat (0 : MatrixDiffForm E m k) B = 0 := by
  ext i j x v
  simp [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_zero_left]

@[simp] theorem wedgeMat_zero_right (A : MatrixDiffForm E m k) :
    wedgeMat A (0 : MatrixDiffForm E m l) = 0 := by
  ext i j x v
  simp [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_zero_right]

theorem wedgeMat_sum_left {ι : Type*} (s : Finset ι)
    (A : ι → MatrixDiffForm E m k) (B : MatrixDiffForm E m l) :
    wedgeMat (∑ a ∈ s, A a) B = ∑ a ∈ s, wedgeMat (A a) B := by
  ext i j x v; simp only [wedgeMat_apply, Matrix.sum_apply, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.pairedWedge_sum_left]; rw [Finset.sum_comm]

theorem wedgeMat_sum_right {ι : Type*} (s : Finset ι)
    (A : MatrixDiffForm E m k) (B : ι → MatrixDiffForm E m l) :
    wedgeMat A (∑ b ∈ s, B b) = ∑ b ∈ s, wedgeMat A (B b) := by
  ext i j x v; simp only [wedgeMat_apply, Matrix.sum_apply, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.pairedWedge_sum_right]; rw [Finset.sum_comm]

/-- Right multiplication by the identity matrix `0`-form is the identity. -/
@[simp] theorem wedgeMat_oneMat (A : MatrixDiffForm E m k) :
    wedgeMat A (oneMat (E := E) (m := m)) = A := by
  classical
  ext i j x v
  simp only [wedgeMat_apply, oneMat_apply, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hr; simp [hr, ContinuousAlternatingMap.pairedWedge_zero_right]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Left multiplication by the identity matrix `0`-form is the identity up to `0 + k = k`. -/
theorem oneMat_wedgeMat (A : MatrixDiffForm E m k) :
    wedgeMat (oneMat (E := E) (m := m)) A = castMatrixForm (Nat.zero_add k).symm A := by
  classical
  ext i j x v; rw [castMatrixForm_apply]
  simp only [wedgeMat_apply, oneMat_apply, ContinuousAlternatingMap.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]; rw [ContinuousAlternatingMap.wedge_comm]
    simp only [zero_mul, pow_zero, one_smul, ContinuousAlternatingMap.wedge_def,
      ContinuousAlternatingMap.pairedWedge_apply_zero_right, ContinuousLinearMap.mul_apply',
      ContinuousAlternatingMap.constOfIsEmpty_apply, mul_one]
  · intro r _ hr
    simp [Ne.symm hr, ContinuousAlternatingMap.wedge_def,
      ContinuousAlternatingMap.pairedWedge_zero_left]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Associativity of the matrix wedge product up to `(k + l) + p = k + (l + p)`. -/
theorem wedgeMat_assoc (A : MatrixDiffForm E m k) (B : MatrixDiffForm E m l)
    (C : MatrixDiffForm E m p) :
    wedgeMat (wedgeMat A B) C =
      castMatrixForm (Nat.add_assoc k l p).symm (wedgeMat A (wedgeMat B C)) := by
  ext i j x v; rw [castMatrixForm_apply]
  simp only [wedgeMat_apply, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.pairedWedge_sum_left,
    ContinuousAlternatingMap.pairedWedge_sum_right, ContinuousAlternatingMap.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  simpa only [ContinuousAlternatingMap.wedge_def] using
    ContinuousAlternatingMap.wedge_assoc (A i r x) (B r s x) (C s j x) v

@[simp] theorem wedgePowMat_zero (F : MatrixDiffForm E m 2) : wedgePowMat F 0 = oneMat := by rfl

@[simp] theorem wedgePowMat_succ (F : MatrixDiffForm E m 2) (n : ℕ) :
    wedgePowMat F (n + 1) = wedgeMat (wedgePowMat F n) F := by rfl

theorem wedgePowMat_one (F : MatrixDiffForm E m 2) : wedgePowMat F 1 = F := by
  rw [wedgePowMat_succ, wedgePowMat_zero, oneMat_wedgeMat]; rfl

theorem wedgePowMat_cast (F : MatrixDiffForm E m 2) {a b : ℕ} (h : a = b) :
    wedgePowMat F a = castMatrixForm (by omega) (wedgePowMat F b) := by subst h; rfl

/-- Reassociating `F^{\wedge (n + 1)}` to `F \wedge F^{\wedge n}` up to degree cast. -/
theorem wedgePowMat_succ_left (F : MatrixDiffForm E m 2) (n : ℕ) :
    wedgePowMat F (n + 1) = castMatrixForm (by omega) (wedgeMat F (wedgePowMat F n)) := by
  induction n with
  | zero => rw [wedgePowMat_one, wedgePowMat_zero, wedgeMat_oneMat]; rfl
  | succ n ih =>
    nth_rw 1 [wedgePowMat_succ]
    nth_rw 1 [ih]
    rw [wedgeMat_castMatrixForm_left, wedgeMat_assoc, castMatrixForm_trans, ← wedgePowMat_succ]

/-- Addition law `F^{\wedge b} \wedge F^{\wedge a} = F^{\wedge (a + b)}` up to degree cast. -/
theorem wedgeMat_wedgePowMat (F : MatrixDiffForm E m 2) (a b : ℕ) :
    wedgeMat (wedgePowMat F b) (wedgePowMat F a) =
      castMatrixForm (by omega) (wedgePowMat F (a + b)) := by
  induction a with
  | zero =>
    ext i j y w
    simp only [wedgePowMat_zero, wedgeMat_oneMat, castMatrixForm_apply]
    simpa only [castMatrixForm_apply] using
      congrArg (fun M ↦ M i j y w) (wedgePowMat_cast F (show b = 0 + b by omega))
  | succ a iha =>
    have hassoc : wedgeMat (wedgePowMat F b) (wedgeMat (wedgePowMat F a) F) =
        castMatrixForm (by omega) (wedgeMat (wedgeMat (wedgePowMat F b) (wedgePowMat F a)) F) := by
      rw [wedgeMat_assoc, castMatrixForm_trans, castMatrixForm_rfl]
    nth_rw 1 [wedgePowMat_succ]
    rw [hassoc, iha, wedgeMat_castMatrixForm_left, castMatrixForm_trans,
      ← wedgePowMat_succ, wedgePowMat_cast F (show a + b + 1 = a + 1 + b by omega),
      castMatrixForm_trans]

@[simp] theorem trForm_add (Ω₁ Ω₂ : MatrixDiffForm E m k) :
    trForm (Ω₁ + Ω₂) = trForm Ω₁ + trForm Ω₂ := by
  ext x v; simp [Finset.sum_add_distrib]

@[simp] theorem trForm_sub (Ω₁ Ω₂ : MatrixDiffForm E m k) :
    trForm (Ω₁ - Ω₂) = trForm Ω₁ - trForm Ω₂ := by
  ext x v; simp [Finset.sum_sub_distrib]

@[simp] theorem trForm_smul (c : ℝ) (Ω : MatrixDiffForm E m k) :
    trForm (c • Ω) = c • trForm Ω := by
  ext x v; simp [Finset.mul_sum]

@[simp] theorem trForm_zero : trForm (0 : MatrixDiffForm E m k) = 0 := by
  ext x v; simp

theorem trForm_sum {ι : Type*} (s : Finset ι) (Ω : ι → MatrixDiffForm E m k) :
    trForm (∑ a ∈ s, Ω a) = fun x ↦ ∑ a ∈ s, trForm (Ω a) x := by
  ext x v
  simp only [trForm_apply, Matrix.sum_apply, Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  rw [Finset.sum_comm]

theorem castDiffForm_trForm {k₁ k₂ : ℕ} (h : k₁ = k₂) (Ω : MatrixDiffForm E m k₁) :
    castDiffForm h (trForm Ω) = trForm (castMatrixForm h Ω) := by subst h; rfl

/-- Associativity of the matrix trace of a triple wedge product. -/
theorem trForm_wedgeMat_assoc (A : MatrixDiffForm E m k) (B : MatrixDiffForm E m l)
    (C : MatrixDiffForm E m p) (x : E) (v : Fin (k + l + p) → E) :
    trForm (wedgeMat (wedgeMat A B) C) x v =
      trForm (wedgeMat A (wedgeMat B C)) x (v ∘ Fin.cast (Nat.add_assoc k l p).symm) := by
  rw [wedgeMat_assoc]
  simp only [trForm_apply, ContinuousAlternatingMap.sum_apply, castMatrixForm_apply]

/-- Graded cyclicity of the matrix trace under matrix wedge product:
`\mathrm{Tr}(\boldsymbol{\alpha}\wedge\boldsymbol{\beta}) =`
`(-1)^{kl}\mathrm{Tr}(\boldsymbol{\beta}\wedge\boldsymbol{\alpha})`. -/
theorem trForm_wedgeMat_comm (A : MatrixDiffForm E m k) (B : MatrixDiffForm E m l)
    (x : E) (v : Fin (k + l) → E) :
    trForm (wedgeMat A B) x v =
      (-1 : ℝ) ^ (k * l) • trForm (wedgeMat B A) x (v ∘ Fin.cast (Nat.add_comm l k)) := by
  simp only [trForm_apply, wedgeMat_apply, ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  exact ContinuousAlternatingMap.wedge_comm (A i r x) (B r i x) v

end Algebra

section ExteriorCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m k l : ℕ}

private theorem extDeriv_sum {ι : Type*} (s : Finset ι)
    (φ : ι → E → E [⋀^Fin k]→L[ℝ] ℝ) (hφ : ∀ i ∈ s, Differentiable ℝ (φ i)) (x : E) :
    extDeriv (fun y ↦ ∑ i ∈ s, φ i y) x = ∑ i ∈ s, extDeriv (φ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext v
    rw [extDeriv_apply (differentiableAt_const _)]
    simp
  | @insert a s ha ih =>
    have ha' : DifferentiableAt ℝ (φ a) x := (hφ a (Finset.mem_insert_self a s)) x
    have hs' : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, φ i y) x :=
      DifferentiableAt.fun_sum fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi) x
    have hfun : (fun y ↦ ∑ i ∈ insert a s, φ i y) = φ a + (fun y ↦ ∑ i ∈ s, φ i y) := by
      funext y; exact Finset.sum_insert ha
    rw [hfun, extDeriv_add ha' hs', Finset.sum_insert ha,
      ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)]

theorem IsSmoothMatrixForm.add {Ω₁ Ω₂ : MatrixDiffForm E m k}
    (h₁ : IsSmoothMatrixForm Ω₁) (h₂ : IsSmoothMatrixForm Ω₂) :
    IsSmoothMatrixForm (Ω₁ + Ω₂) := fun i j ↦ (h₁ i j).add (h₂ i j)

theorem IsSmoothMatrixForm.sub {Ω₁ Ω₂ : MatrixDiffForm E m k}
    (h₁ : IsSmoothMatrixForm Ω₁) (h₂ : IsSmoothMatrixForm Ω₂) :
    IsSmoothMatrixForm (Ω₁ - Ω₂) := fun i j ↦ (h₁ i j).sub (h₂ i j)

theorem IsSmoothMatrixForm.smul (c : ℝ) {Ω : MatrixDiffForm E m k}
    (h : IsSmoothMatrixForm Ω) : IsSmoothMatrixForm (c • Ω) := fun i j ↦ (h i j).const_smul c

theorem IsSmoothMatrixForm.zero : IsSmoothMatrixForm (0 : MatrixDiffForm E m k) :=
  fun _ _ ↦ contDiff_const

theorem IsSmoothMatrixForm.cast {k₁ k₂ : ℕ} (h : k₁ = k₂)
    {Ω : MatrixDiffForm E m k₁} (hΩ : IsSmoothMatrixForm Ω) :
    IsSmoothMatrixForm (castMatrixForm h Ω) := by subst h; exact hΩ

theorem IsSmoothMatrixForm.oneMat : IsSmoothMatrixForm (oneMat (E := E) (m := m)) := by
  intro i j; rw [oneMat_apply]; split_ifs <;> exact contDiff_const

theorem IsSmoothMatrixForm.dMat {Ω : MatrixDiffForm E m k} (h : IsSmoothMatrixForm Ω) :
    IsSmoothMatrixForm (dMat Ω) := fun i j ↦ TauCeti.contDiff_extDeriv (h i j) (by simp)

theorem IsSmoothMatrixForm.wedgeMat {A : MatrixDiffForm E m k} {B : MatrixDiffForm E m l}
    (hA : IsSmoothMatrixForm A) (hB : IsSmoothMatrixForm B) :
    IsSmoothMatrixForm (wedgeMat A B) := fun i j ↦ ContDiff.sum fun r _ ↦ (hA i r).wedge (hB r j)

theorem IsSmoothMatrixForm.wedgePowMat {F : MatrixDiffForm E m 2}
    (hF : IsSmoothMatrixForm F) (n : ℕ) : IsSmoothMatrixForm (wedgePowMat F n) := by
  induction n with
  | zero => exact IsSmoothMatrixForm.oneMat
  | succ n ih => exact ih.wedgeMat hF

theorem IsSmoothMatrixForm.contDiff_trForm {Ω : MatrixDiffForm E m k}
    (hΩ : IsSmoothMatrixForm Ω) : ContDiff ℝ ∞ (trForm Ω) := by
  rw [trForm_def]
  exact ContDiff.sum fun i _ ↦ hΩ i i

theorem dMat_castMatrixForm {k₁ k₂ : ℕ} (h : k₁ = k₂) (Ω : MatrixDiffForm E m k₁) :
    dMat (castMatrixForm h Ω) = castMatrixForm (by omega) (dMat Ω) := by subst h; rfl

@[simp] theorem dMat_zero : dMat (0 : MatrixDiffForm E m k) = 0 := by
  ext i j x v; simp [dMat_apply, extDeriv, alternatizeUncurryFin_apply]

@[simp] theorem dMat_oneMat : dMat (oneMat (E := E) (m := m)) = 0 := by
  ext i j x v
  simp only [dMat_apply, oneMat_apply, Matrix.zero_apply, Pi.zero_apply]
  split_ifs <;> simp [extDeriv, alternatizeUncurryFin_apply]

theorem dMat_add {Ω₁ Ω₂ : MatrixDiffForm E m k}
    (h₁ : IsSmoothMatrixForm Ω₁) (h₂ : IsSmoothMatrixForm Ω₂) :
    dMat (Ω₁ + Ω₂) = dMat Ω₁ + dMat Ω₂ := by
  ext i j x v
  exact DFunLike.congr_fun
    (extDeriv_add ((h₁ i j).differentiable (by simp) x)
      ((h₂ i j).differentiable (by simp) x)) v

@[simp] theorem dMat_smul (c : ℝ) (Ω : MatrixDiffForm E m k) :
    dMat (c • Ω) = c • dMat Ω := by
  ext i j x v
  exact DFunLike.congr_fun
    (extDeriv_smul c (Ω i j) : extDeriv (c • Ω i j) x = c • extDeriv (Ω i j) x) v

theorem dMat_sub {Ω₁ Ω₂ : MatrixDiffForm E m k}
    (h₁ : IsSmoothMatrixForm Ω₁) (h₂ : IsSmoothMatrixForm Ω₂) :
    dMat (Ω₁ - Ω₂) = dMat Ω₁ - dMat Ω₂ := by
  have h : Ω₁ - Ω₂ = Ω₁ + (-1 : ℝ) • Ω₂ := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, dMat_add h₁ (h₂.smul _), dMat_smul, neg_one_smul, ← sub_eq_add_neg]

/-- Nilpotency `\mathrm{d}^2 = 0` of the componentwise exterior derivative on smooth matrix
forms. -/
theorem dMat_dMat {Ω : MatrixDiffForm E m k} (hΩ : IsSmoothMatrixForm Ω) :
    dMat (dMat Ω) = 0 := by
  ext i j x v; exact congrArg (fun f ↦ f x v) (extDeriv_extDeriv (hΩ i j) (by simp))

/-- Graded Leibniz rule for the exterior derivative of a matrix wedge product:
`\mathrm{d}(\boldsymbol{A} \wedge \boldsymbol{B}) =`
`\mathrm{d}\boldsymbol{A} \wedge \boldsymbol{B} +`
`(-1)^k \boldsymbol{A} \wedge \mathrm{d}\boldsymbol{B}`. -/
theorem dMat_wedgeMat {A : MatrixDiffForm E m k} {B : MatrixDiffForm E m l}
    (hA : IsSmoothMatrixForm A) (hB : IsSmoothMatrixForm B) :
    dMat (wedgeMat A B) =
      castMatrixForm (by omega) (wedgeMat (dMat A) B) +
        ((-1 : ℝ) ^ k) • castMatrixForm (by omega) (wedgeMat A (dMat B)) := by
  ext i j x v
  have hsum :
      extDeriv (wedgeMat A B i j) x =
        ∑ r, extDeriv (fun y ↦ ContinuousAlternatingMap.wedge (A i r y) (B r j y)) x :=
    extDeriv_sum Finset.univ _
      (fun r _ ↦ ((hA i r).wedge (hB r j)).differentiable (by simp)) x
  simp only [dMat_apply, hsum, wedgeMat_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
    Pi.smul_apply, castMatrixForm_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hleib := TauCeti.extDeriv_pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
    ((hA i r).differentiable (by simp) x) ((hB r j).differentiable (by simp) x) v
  simpa only [ContinuousAlternatingMap.wedge_def] using hleib

/-- The scalar exterior derivative commutes with the matrix trace on smooth matrix forms. -/
theorem extDeriv_trForm {Ω : MatrixDiffForm E m k} (hΩ : IsSmoothMatrixForm Ω) :
    extDeriv (trForm Ω) = trForm (dMat Ω) := by
  funext x
  exact extDeriv_sum Finset.univ (fun i ↦ Ω i i)
    (fun i _ ↦ (hΩ i i).differentiable (by simp)) x

end ExteriorCalculus

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- The curvature `2`-form `\boldsymbol{F} = \mathrm{d}\boldsymbol{A} + \boldsymbol{A} \wedge
\boldsymbol{A}` of a matrix-valued connection `1`-form `\boldsymbol{A}`. -/
noncomputable def curvatureForm (A : MatrixDiffForm E m 1) : MatrixDiffForm E m 2 :=
  dMat A + wedgeMat A A

theorem curvatureForm_def (A : MatrixDiffForm E m 1) :
    curvatureForm A = dMat A + wedgeMat A A := by rfl

theorem curvatureForm_apply (A : MatrixDiffForm E m 1) (i j : Fin m) (x : E) :
    curvatureForm A i j x =
      extDeriv (A i j) x + ∑ r, ContinuousAlternatingMap.wedge (A i r x) (A r j x) := by rfl

/-- The `\lambda`-deformed curvature `2`-form `\boldsymbol{F}_\lambda =
\lambda \mathrm{d}\boldsymbol{A} + \lambda^2 \boldsymbol{A} \wedge \boldsymbol{A}`
associated to a connection `1`-form `\boldsymbol{A}`. -/
noncomputable def deformedCurvature (A : MatrixDiffForm E m 1) (lam : ℝ) : MatrixDiffForm E m 2 :=
  lam • dMat A + (lam ^ 2) • wedgeMat A A

theorem deformedCurvature_def (A : MatrixDiffForm E m 1) (lam : ℝ) :
    deformedCurvature A lam = lam • dMat A + (lam ^ 2) • wedgeMat A A := by rfl

theorem deformedCurvature_apply (A : MatrixDiffForm E m 1) (lam : ℝ) (i j : Fin m) (x : E) :
    deformedCurvature A lam i j x = lam • extDeriv (A i j) x +
      (lam ^ 2) • ∑ r, ContinuousAlternatingMap.wedge (A i r x) (A r j x) := by rfl

/-- First variation `\delta\boldsymbol{F} = \mathrm{d}(\delta\boldsymbol{A}) +
\boldsymbol{A} \wedge \delta\boldsymbol{A} + \delta\boldsymbol{A} \wedge \boldsymbol{A}`
of the curvature `2`-form along an infinitesimal variation `\delta\boldsymbol{A}`. -/
noncomputable def variationCurvature (A δA : MatrixDiffForm E m 1) : MatrixDiffForm E m 2 :=
  dMat δA + wedgeMat A δA + wedgeMat δA A

theorem variationCurvature_def (A δA : MatrixDiffForm E m 1) :
    variationCurvature A δA = dMat δA + wedgeMat A δA + wedgeMat δA A := by rfl

theorem variationCurvature_apply (A δA : MatrixDiffForm E m 1) (i j : Fin m) (x : E) :
    variationCurvature A δA i j x = extDeriv (δA i j) x +
      ∑ r, ContinuousAlternatingMap.wedge (A i r x) (δA r j x) +
      ∑ r, ContinuousAlternatingMap.wedge (δA i r x) (A r j x) := by rfl

theorem IsSmoothMatrixForm.curvatureForm {A : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) : IsSmoothMatrixForm (curvatureForm A) :=
  hA.dMat.add (hA.wedgeMat hA)

theorem IsSmoothMatrixForm.deformedCurvature {A : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (lam : ℝ) : IsSmoothMatrixForm (deformedCurvature A lam) :=
  (hA.dMat.smul lam).add ((hA.wedgeMat hA).smul (lam ^ 2))

theorem IsSmoothMatrixForm.variationCurvature {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA) :
    IsSmoothMatrixForm (variationCurvature A δA) :=
  (hδA.dMat.add (hA.wedgeMat hδA)).add (hδA.wedgeMat hA)

@[simp] theorem deformedCurvature_zero (A : MatrixDiffForm E m 1) :
    deformedCurvature A 0 = 0 := by simp [deformedCurvature_def]

@[simp] theorem deformedCurvature_one (A : MatrixDiffForm E m 1) :
    deformedCurvature A 1 = curvatureForm A := by simp [deformedCurvature_def, curvatureForm_def]

theorem deformedCurvature_eq_curvatureForm_smul (A : MatrixDiffForm E m 1) (lam : ℝ) :
    deformedCurvature A lam = curvatureForm (lam • A) := by
  simp [deformedCurvature_def, curvatureForm_def, dMat_smul, sq, mul_smul]

/-- Quadratic Taylor expansion of the curvature `2`-form along `\boldsymbol{A} + t\delta
\boldsymbol{A}`. -/
theorem curvatureForm_add_smul {A δA : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (hδA : IsSmoothMatrixForm δA) (t : ℝ) :
    curvatureForm (A + t • δA) =
      curvatureForm A + t • variationCurvature A δA + (t ^ 2) • wedgeMat δA δA := by
  simp only [curvatureForm_def, variationCurvature_def, dMat_add hA (hδA.smul t), dMat_smul,
    wedgeMat_add_left, wedgeMat_add_right, wedgeMat_smul_left, wedgeMat_smul_right,
    sq, mul_smul, smul_add]; abel

/-- Bianchi identity `\mathrm{d}\boldsymbol{F} = \boldsymbol{F}\wedge\boldsymbol{A} -
\boldsymbol{A}\wedge\boldsymbol{F}` for the matrix curvature `2`-form. -/
theorem dMat_curvatureForm {A : MatrixDiffForm E m 1} (hA : IsSmoothMatrixForm A) :
    dMat (curvatureForm A) = wedgeMat (curvatureForm A) A - wedgeMat A (curvatureForm A) := by
  rw [curvatureForm_def, dMat_add hA.dMat (hA.wedgeMat hA), dMat_dMat hA, zero_add,
    dMat_wedgeMat hA hA]
  have hassoc : wedgeMat (wedgeMat A A) A = wedgeMat A (wedgeMat A A) := by
    rw [wedgeMat_assoc]; rfl
  simp only [castMatrixForm_rfl, pow_one, neg_one_smul, wedgeMat_add_left, wedgeMat_add_right,
    hassoc]; abel

/-- Bianchi identity
`\mathrm{d}\boldsymbol{F}_\lambda = \lambda(\boldsymbol{F}_\lambda\wedge\boldsymbol{A} -`
`\boldsymbol{A}\wedge\boldsymbol{F}_\lambda)`
for the `\lambda`-deformed curvature `2`-form. -/
theorem dMat_deformedCurvature {A : MatrixDiffForm E m 1} (hA : IsSmoothMatrixForm A) (lam : ℝ) :
    dMat (deformedCurvature A lam) =
      lam • (wedgeMat (deformedCurvature A lam) A - wedgeMat A (deformedCurvature A lam)) := by
  rw [deformedCurvature_eq_curvatureForm_smul, dMat_curvatureForm (hA.smul lam)]
  simp [sub_eq_add_neg, smul_add]

/-- Iterated Bianchi identity for `\boldsymbol{F}_\lambda^{\wedge n}`:
`\mathrm{d}(\boldsymbol{F}_\lambda^{\wedge n}) = \lambda(\boldsymbol{F}_\lambda^{\wedge n} \wedge`
`\boldsymbol{A} - \boldsymbol{A} \wedge \boldsymbol{F}_\lambda^{\wedge n})`. -/
theorem dMat_wedgePowMat_deformedCurvature {A : MatrixDiffForm E m 1}
    (hA : IsSmoothMatrixForm A) (lam : ℝ) (n : ℕ) :
    dMat (wedgePowMat (deformedCurvature A lam) n) =
      lam • (wedgeMat (wedgePowMat (deformedCurvature A lam) n) A -
        castMatrixForm (by omega) (wedgeMat A (wedgePowMat (deformedCurvature A lam) n))) := by
  induction n with
  | zero =>
    rw [wedgePowMat_zero, dMat_oneMat, wedgeMat_oneMat, oneMat_wedgeMat]
    ext i j x v; simp
  | succ n ih =>
    have hF := hA.deformedCurvature lam
    rw [wedgePowMat_succ, dMat_wedgeMat (hF.wedgePowMat n) hF, ih, dMat_deformedCurvature hA lam]
    ext i j x v
    have heven : (-1 : ℝ) ^ (2 * n) = 1 := by rw [Even.neg_pow ⟨n, two_mul n⟩ (1 : ℝ), one_pow]
    simp only [heven, one_smul, wedgeMat_smul_left, wedgeMat_smul_right, wedgeMat_sub_left,
      wedgeMat_sub_right, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, castMatrixForm_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply]
    have ha1 :
        wedgeMat (wedgeMat (wedgePowMat (deformedCurvature A lam) n) A)
          (deformedCurvature A lam) i j x (v ∘ Fin.cast (by omega)) =
        wedgeMat (wedgePowMat (deformedCurvature A lam) n)
          (wedgeMat A (deformedCurvature A lam)) i j x (v ∘ Fin.cast (by omega)) := by
      rw [wedgeMat_assoc, castMatrixForm_apply]; congr 1
    have ha2 :
        wedgeMat (castMatrixForm (show 1 + 2 * n = 2 * n + 1 by omega)
          (wedgeMat A (wedgePowMat (deformedCurvature A lam) n)))
          (deformedCurvature A lam) i j x (v ∘ Fin.cast (by omega)) =
        wedgeMat A (wedgeMat (wedgePowMat (deformedCurvature A lam) n)
          (deformedCurvature A lam)) i j x (v ∘ Fin.cast (by omega)) := by
      rw [wedgeMat_castMatrixForm_left, castMatrixForm_apply, wedgeMat_assoc, castMatrixForm_apply]
      congr 1
    have ha3 :
        wedgeMat (wedgePowMat (deformedCurvature A lam) n)
          (wedgeMat (deformedCurvature A lam) A) i j x (v ∘ Fin.cast (by omega)) =
        wedgeMat (wedgeMat (wedgePowMat (deformedCurvature A lam) n)
          (deformedCurvature A lam)) A i j x v := by
      rw [wedgeMat_assoc, castMatrixForm_apply]
    rw [ha1, ha2, ha3]; ring

end Curvature

end Papers.arxiv_2305_03182
