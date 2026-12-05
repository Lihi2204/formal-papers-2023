module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingzhe Xu, Cheng Lu, Zhibin Deng, Ya-Feng
   Liu, "New semidefinite relaxations for a class of complex quadratic programming problems",
   arXiv:2305.09934, https://arxiv.org/abs/2305.09934, DOI:
   https://doi.org/10.1007/s10898-023-01290-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09934.LiftedRelaxation
public import Papers.arxiv_2305_09934.DiscretePhaseHull
import Mathlib.Analysis.Matrix.Order

/-!
# Comparison with the Lu–Liu–Zhou Enhanced Semidefinite Relaxation

This module formalizes Section 3.2 of `arXiv:2305.09934v1`, comparing `(ECSDP)` against the
enhanced semidefinite relaxation `(ECSDP3)` of Lu–Liu–Zhou for nonhomogeneous complex quadratic
programs `(CQP5)` via the homogenized formulation `(CQP6)` and its relaxation `(ECSDP4)`.

## Main declarations

- **Objectives & block matrices** (`Papers.arxiv_2305_09934`): `cqp5Obj`, `cqp5Obj_def`,
  `cqp6Obj`, `cqp6Obj_def`, `ecsdp3Obj`, `ecsdp3Obj_def`, `homogenizedMatrix`,
  `homogenizedMatrix_def`, `homogenizedMatrix_castSucc_castSucc`, `homogenizedMatrix_castSucc_last`,
  `homogenizedMatrix_last_castSucc`, `homogenizedMatrix_last_last`, `ecsdp3LiftMatrix`,
  `ecsdp3LiftMatrix_def`, `ecsdp3LiftMatrix_castSucc_castSucc`, `ecsdp3LiftMatrix_castSucc_last`,
  `ecsdp3LiftMatrix_last_castSucc`, `ecsdp3LiftMatrix_last_last`.
- **Feasibility & objective sets**: `IsCQP5Feasible`, `isCQP5Feasible_def`, `isCQP5Feasible_iff`,
  `cqp5FeasibleSet`, `cqp5FeasibleSet_def`, `mem_cqp5FeasibleSet_iff`, `cqp5ObjValues`,
  `cqp5ObjValues_def`, `mem_cqp5ObjValues_iff`, `IsCQP6Feasible`, `isCQP6Feasible_def`,
  `isCQP6Feasible_iff`, `cqp6FeasibleSet`, `cqp6FeasibleSet_def`, `mem_cqp6FeasibleSet_iff`,
  `cqp6ObjValues`, `cqp6ObjValues_def`, `mem_cqp6ObjValues_iff`, `IsECSDP3Feasible`,
  `isECSDP3Feasible_def`, `isECSDP3Feasible_iff`, `ecsdp3FeasibleSet`, `ecsdp3FeasibleSet_def`,
  `mem_ecsdp3FeasibleSet_iff`, `ecsdp3ObjValues`, `ecsdp3ObjValues_def`, `mem_ecsdp3ObjValues_iff`,
  `IsECSDP4Feasible`, `isECSDP4Feasible_def`, `isECSDP4Feasible_iff`, `ecsdp4FeasibleSet`,
  `ecsdp4FeasibleSet_def`, `mem_ecsdp4FeasibleSet_iff`, `ecsdp4ObjValues`, `ecsdp4ObjValues_def`,
  `mem_ecsdp4ObjValues_iff`.
- **Equivalences, reduction, tightening, & witness**:
  `isCQP5Feasible_iff_isCQP6Feasible_snoc`, `cqp5ObjValues_eq_cqp6ObjValues`,
  `isECSDP3Feasible_of_isCQP5Feasible`, `cqp5ObjValues_subset_ecsdp3ObjValues`,
  `isECSDP4Feasible_iff_isECSDP1Feasible_homogenized`,
  `exists_isECSDP4Feasible_iff_exists_isECSDP1Feasible_homogenized`,
  `ecsdp3LiftMatrix_posSemidef_iff`, `isECSDP3Feasible_iff_isECSDP4Feasible_lift`,
  `exists_isECSDP3Feasible_of_isECSDP4Feasible`,
  `half_frobInner_homogenizedMatrix_ecsdp3LiftMatrix`, `ecsdp4ObjValues_eq_ecsdp3ObjValues`,
  `sInf_ecsdp4ObjValues_eq_sInf_ecsdp3ObjValues`,
  `isCSDPFeasible_unconstrained_iff_exists_isECSDP3Feasible`,
  `ecsdp3ObjValues_zero_linear_eq_half_csdpObjValues`,
  `sInf_ecsdp3ObjValues_zero_linear_eq_half_sInf_csdpObjValues`,
  `isCQP6Feasible_uniformPhaseSet_phaseMem_pair`, `luComparison_nonempty_witness`.

## Source correspondence

Anchored to `CSDR.tex` (`arXiv:2305.09934v1`), Section 3.2
(lines 522–604): `\label{CQP5}` (`IsCQP5Feasible`, `cqp5Obj`), `\label{ECSDP3}`
(`IsECSDP3Feasible`, `ecsdp3Obj`, `cqp5ObjValues_subset_ecsdp3ObjValues`), `\label{CQP6}`
(`IsCQP6Feasible`, `cqp6Obj`, `homogenizedMatrix`, `isCQP5Feasible_iff_isCQP6Feasible_snoc`,
`cqp5ObjValues_eq_cqp6ObjValues`), `\label{ECSDP4}` (`IsECSDP4Feasible`,
`isECSDP4Feasible_iff_isECSDP1Feasible_homogenized`,
`exists_isECSDP4Feasible_iff_exists_isECSDP1Feasible_homogenized`), Theorem 6 (`\label{thm7}`:
`ecsdp4ObjValues_eq_ecsdp3ObjValues`, `sInf_ecsdp4ObjValues_eq_sInf_ecsdp3ObjValues`), Theorem 7
(`\label{thm8}`: `ecsdp3ObjValues_zero_linear_eq_half_csdpObjValues`,
`sInf_ecsdp3ObjValues_zero_linear_eq_half_sInf_csdpObjValues`), and line 603 uniform-phase
tightening (`isCQP6Feasible_uniformPhaseSet_phaseMem_pair`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_09934

open Matrix
open scoped ComplexOrder

/-! ### Objectives and homogenized block matrices -/

section ObjectivesAndMatrices

/-- Nonhomogeneous quadratic objective `(1 / 2) * xᴴ Q₀ x + Re(cᴴ x)` for `(CQP5)`. -/
noncomputable def cqp5Obj {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c x : Fin n → ℂ) : ℝ :=
  (1 / 2 : ℝ) * quadForm Q₀ x + (star c ⬝ᵥ x).re
/-- Definitional equality for `Papers.arxiv_2305_09934.cqp5Obj`. -/
lemma cqp5Obj_def {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c x : Fin n → ℂ) :
    cqp5Obj Q₀ c x = (1 / 2 : ℝ) * quadForm Q₀ x + (star c ⬝ᵥ x).re := by rfl

/-- Homogenized `(n + 1) × (n + 1)` cost matrix `[Q₀, c; cᴴ, 0]` for `(CQP6)` and `(ECSDP4)`. -/
def homogenizedMatrix {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases 0 (fun j' ↦ star (c j')) j)
    (fun i' ↦ Fin.lastCases (c i') (fun j' ↦ Q₀ i' j') j) i
/-- Definitional equality for `Papers.arxiv_2305_09934.homogenizedMatrix`. -/
lemma homogenizedMatrix_def {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) :
    homogenizedMatrix Q₀ c = Matrix.of (fun i j ↦
      Fin.lastCases (Fin.lastCases 0 (fun j' ↦ star (c j')) j)
        (fun i' ↦ Fin.lastCases (c i') (fun j' ↦ Q₀ i' j') j) i) := by rfl
@[simp, grind =] lemma homogenizedMatrix_castSucc_castSucc {n : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) (i j : Fin n) :
    homogenizedMatrix Q₀ c i.castSucc j.castSucc = Q₀ i j := by simp [homogenizedMatrix]
@[simp, grind =] lemma homogenizedMatrix_castSucc_last {n : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) (i : Fin n) :
    homogenizedMatrix Q₀ c i.castSucc (Fin.last n) = c i := by simp [homogenizedMatrix]
@[simp, grind =] lemma homogenizedMatrix_last_castSucc {n : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) (j : Fin n) :
    homogenizedMatrix Q₀ c (Fin.last n) j.castSucc = star (c j) := by simp [homogenizedMatrix]
@[simp, grind =] lemma homogenizedMatrix_last_last {n : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) :
    homogenizedMatrix Q₀ c (Fin.last n) (Fin.last n) = 0 := by simp [homogenizedMatrix]

/-- Homogenized quadratic objective `(1 / 2) * yᴴ Q̃₀ y` for `(CQP6)`. -/
noncomputable def cqp6Obj {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ)
    (y : Fin (n + 1) → ℂ) : ℝ :=
  (1 / 2 : ℝ) * quadForm (homogenizedMatrix Q₀ c) y
/-- Definitional equality for `Papers.arxiv_2305_09934.cqp6Obj`. -/
lemma cqp6Obj_def {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ)
    (y : Fin (n + 1) → ℂ) :
    cqp6Obj Q₀ c y = (1 / 2 : ℝ) * quadForm (homogenizedMatrix Q₀ c) y := by rfl

/-- Nonhomogeneous SDP objective `(1 / 2) * (Q₀ · X) + Re(cᴴ x)` for `(ECSDP3)`. -/
noncomputable def ecsdp3Obj {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : ℝ :=
  (1 / 2 : ℝ) * frobInner Q₀ X + (star c ⬝ᵥ x).re
/-- Definitional equality for `Papers.arxiv_2305_09934.ecsdp3Obj`. -/
lemma ecsdp3Obj_def {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    ecsdp3Obj Q₀ c X x = (1 / 2 : ℝ) * frobInner Q₀ X + (star c ⬝ᵥ x).re := by rfl

/-- Block matrix lift `[X, x; xᴴ, 1]` on `Fin (n + 1)` corresponding to `(X, x)` in `(ECSDP3)`. -/
def ecsdp3LiftMatrix {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases 1 (fun j' ↦ star (x j')) j)
    (fun i' ↦ Fin.lastCases (x i') (fun j' ↦ X i' j') j) i
/-- Definitional equality for `Papers.arxiv_2305_09934.ecsdp3LiftMatrix`. -/
lemma ecsdp3LiftMatrix_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    ecsdp3LiftMatrix X x = Matrix.of (fun i j ↦
      Fin.lastCases (Fin.lastCases 1 (fun j' ↦ star (x j')) j)
        (fun i' ↦ Fin.lastCases (x i') (fun j' ↦ X i' j') j) i) := by rfl
@[simp, grind =] lemma ecsdp3LiftMatrix_castSucc_castSucc {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) (i j : Fin n) :
    ecsdp3LiftMatrix X x i.castSucc j.castSucc = X i j := by simp [ecsdp3LiftMatrix]
@[simp, grind =] lemma ecsdp3LiftMatrix_castSucc_last {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) (i : Fin n) :
    ecsdp3LiftMatrix X x i.castSucc (Fin.last n) = x i := by simp [ecsdp3LiftMatrix]
@[simp, grind =] lemma ecsdp3LiftMatrix_last_castSucc {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) (j : Fin n) :
    ecsdp3LiftMatrix X x (Fin.last n) j.castSucc = star (x j) := by simp [ecsdp3LiftMatrix]
@[simp, grind =] lemma ecsdp3LiftMatrix_last_last {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    ecsdp3LiftMatrix X x (Fin.last n) (Fin.last n) = 1 := by simp [ecsdp3LiftMatrix]

end ObjectivesAndMatrices

/-! ### Problem formulations `(CQP5)`, `(CQP6)`, `(ECSDP3)`, and `(ECSDP4)` -/

section ProblemFormulations

/-- Feasibility predicate for the nonhomogeneous complex quadratic program `(CQP5)`. -/
def IsCQP5Feasible {n : ℕ} (l u : Fin n → ℝ) (A : Fin n → Set ℝ) (x : Fin n → ℂ) : Prop :=
  (∀ i, l i ≤ ‖x i‖ ∧ ‖x i‖ ≤ u i) ∧ ∀ i, phaseMem (x i) (A i)
/-- Definitional equality for `Papers.arxiv_2305_09934.IsCQP5Feasible`. -/
lemma isCQP5Feasible_def {n : ℕ} (l u : Fin n → ℝ) (A : Fin n → Set ℝ) (x : Fin n → ℂ) :
    IsCQP5Feasible l u A x =
      ((∀ i, l i ≤ ‖x i‖ ∧ ‖x i‖ ≤ u i) ∧ ∀ i, phaseMem (x i) (A i)) := by rfl
@[simp, grind =] lemma isCQP5Feasible_iff {n : ℕ} {l u : Fin n → ℝ} {A : Fin n → Set ℝ}
    {x : Fin n → ℂ} :
    IsCQP5Feasible l u A x ↔ (∀ i, l i ≤ ‖x i‖ ∧ ‖x i‖ ≤ u i) ∧ ∀ i, phaseMem (x i) (A i) :=
  Iff.rfl

/-- Feasible set of `(CQP5)`. -/
def cqp5FeasibleSet {n : ℕ} (l u : Fin n → ℝ) (A : Fin n → Set ℝ) : Set (Fin n → ℂ) :=
  {x | IsCQP5Feasible l u A x}
/-- Definitional equality for `Papers.arxiv_2305_09934.cqp5FeasibleSet`. -/
lemma cqp5FeasibleSet_def {n : ℕ} (l u : Fin n → ℝ) (A : Fin n → Set ℝ) :
    cqp5FeasibleSet l u A = {x | IsCQP5Feasible l u A x} := by rfl
@[simp, grind =] lemma mem_cqp5FeasibleSet_iff {n : ℕ} {l u : Fin n → ℝ} {A : Fin n → Set ℝ}
    {x : Fin n → ℂ} : x ∈ cqp5FeasibleSet l u A ↔ IsCQP5Feasible l u A x := Iff.rfl

/-- Set of objective values of `(CQP5)`. -/
noncomputable def cqp5ObjValues {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ)
    (l u : Fin n → ℝ) (A : Fin n → Set ℝ) : Set ℝ := cqp5Obj Q₀ c '' cqp5FeasibleSet l u A
/-- Definitional equality for `Papers.arxiv_2305_09934.cqp5ObjValues`. -/
lemma cqp5ObjValues_def {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ)
    (l u : Fin n → ℝ) (A : Fin n → Set ℝ) :
    cqp5ObjValues Q₀ c l u A = cqp5Obj Q₀ c '' cqp5FeasibleSet l u A := by rfl
@[simp, grind =] lemma mem_cqp5ObjValues_iff {n : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    {c : Fin n → ℂ} {l u : Fin n → ℝ} {A : Fin n → Set ℝ} {v : ℝ} :
    v ∈ cqp5ObjValues Q₀ c l u A ↔ ∃ x ∈ cqp5FeasibleSet l u A, cqp5Obj Q₀ c x = v := Iff.rfl

/-- Feasibility predicate for the homogenized formulation `(CQP6)` on `y : Fin (n + 1) → ℂ`. -/
def IsCQP6Feasible {n : ℕ} (l u : Fin n → ℝ) (A : Fin n → Set ℝ) (y : Fin (n + 1) → ℂ) : Prop :=
  (∀ i : Fin n, l i ≤ ‖y i.castSucc‖ ∧ ‖y i.castSucc‖ ≤ u i) ∧
    (∀ i : Fin n, phaseMem (y i.castSucc * star (y (Fin.last n))) (A i)) ∧ y (Fin.last n) = 1
/-- Definitional equality for `Papers.arxiv_2305_09934.IsCQP6Feasible`. -/
lemma isCQP6Feasible_def {n : ℕ} (l u : Fin n → ℝ) (A : Fin n → Set ℝ) (y : Fin (n + 1) → ℂ) :
    IsCQP6Feasible l u A y = ((∀ i : Fin n, l i ≤ ‖y i.castSucc‖ ∧ ‖y i.castSucc‖ ≤ u i) ∧
      (∀ i : Fin n, phaseMem (y i.castSucc * star (y (Fin.last n))) (A i)) ∧
      y (Fin.last n) = 1) := by rfl
@[simp, grind =] lemma isCQP6Feasible_iff {n : ℕ} {l u : Fin n → ℝ} {A : Fin n → Set ℝ}
    {y : Fin (n + 1) → ℂ} :
    IsCQP6Feasible l u A y ↔ (∀ i : Fin n, l i ≤ ‖y i.castSucc‖ ∧ ‖y i.castSucc‖ ≤ u i) ∧
      (∀ i : Fin n, phaseMem (y i.castSucc * star (y (Fin.last n))) (A i)) ∧
      y (Fin.last n) = 1 := Iff.rfl

/-- Feasible set of `(CQP6)`. -/
def cqp6FeasibleSet {n : ℕ} (l u : Fin n → ℝ) (A : Fin n → Set ℝ) : Set (Fin (n + 1) → ℂ) :=
  {y | IsCQP6Feasible l u A y}
/-- Definitional equality for `Papers.arxiv_2305_09934.cqp6FeasibleSet`. -/
lemma cqp6FeasibleSet_def {n : ℕ} (l u : Fin n → ℝ) (A : Fin n → Set ℝ) :
    cqp6FeasibleSet l u A = {y | IsCQP6Feasible l u A y} := by rfl
@[simp, grind =] lemma mem_cqp6FeasibleSet_iff {n : ℕ} {l u : Fin n → ℝ} {A : Fin n → Set ℝ}
    {y : Fin (n + 1) → ℂ} : y ∈ cqp6FeasibleSet l u A ↔ IsCQP6Feasible l u A y := Iff.rfl

/-- Set of objective values of `(CQP6)`. -/
noncomputable def cqp6ObjValues {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ)
    (l u : Fin n → ℝ) (A : Fin n → Set ℝ) : Set ℝ := cqp6Obj Q₀ c '' cqp6FeasibleSet l u A
/-- Definitional equality for `Papers.arxiv_2305_09934.cqp6ObjValues`. -/
lemma cqp6ObjValues_def {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ)
    (l u : Fin n → ℝ) (A : Fin n → Set ℝ) :
    cqp6ObjValues Q₀ c l u A = cqp6Obj Q₀ c '' cqp6FeasibleSet l u A := by rfl
@[simp, grind =] lemma mem_cqp6ObjValues_iff {n : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    {c : Fin n → ℂ} {l u : Fin n → ℝ} {A : Fin n → Set ℝ} {v : ℝ} :
    v ∈ cqp6ObjValues Q₀ c l u A ↔ ∃ y ∈ cqp6FeasibleSet l u A, cqp6Obj Q₀ c y = v := Iff.rfl

/-- Feasibility predicate for the Lu–Liu–Zhou enhanced semidefinite relaxation `(ECSDP3)`. -/
def IsECSDP3Feasible {n : ℕ} (l u : Fin n → ℝ) (A : Fin n → Set ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) (r : Fin n → ℝ) : Prop :=
  (∀ i, l i ≤ r i ∧ r i ≤ u i) ∧ (∀ i, x i ∈ convexHull ℝ (gSet (A i) (r i))) ∧
    (∀ i, (r i) ^ 2 ≤ (X i i).re ∧ (X i i).re - (l i + u i) * r i + l i * u i ≤ 0) ∧
    (X - Matrix.vecMulVec x (star x)).PosSemidef
/-- Definitional equality for `Papers.arxiv_2305_09934.IsECSDP3Feasible`. -/
lemma isECSDP3Feasible_def {n : ℕ} (l u : Fin n → ℝ) (A : Fin n → Set ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) (r : Fin n → ℝ) :
    IsECSDP3Feasible l u A X x r = ((∀ i, l i ≤ r i ∧ r i ≤ u i) ∧
      (∀ i, x i ∈ convexHull ℝ (gSet (A i) (r i))) ∧
      (∀ i, (r i) ^ 2 ≤ (X i i).re ∧ (X i i).re - (l i + u i) * r i + l i * u i ≤ 0) ∧
      (X - Matrix.vecMulVec x (star x)).PosSemidef) := by rfl
@[simp, grind =] lemma isECSDP3Feasible_iff {n : ℕ} {l u : Fin n → ℝ} {A : Fin n → Set ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} {x : Fin n → ℂ} {r : Fin n → ℝ} :
    IsECSDP3Feasible l u A X x r ↔ (∀ i, l i ≤ r i ∧ r i ≤ u i) ∧
      (∀ i, x i ∈ convexHull ℝ (gSet (A i) (r i))) ∧
      (∀ i, (r i) ^ 2 ≤ (X i i).re ∧ (X i i).re - (l i + u i) * r i + l i * u i ≤ 0) ∧
      (X - Matrix.vecMulVec x (star x)).PosSemidef := Iff.rfl

/-- Feasible set of `(ECSDP3)`. -/
def ecsdp3FeasibleSet {n : ℕ} (l u : Fin n → ℝ) (A : Fin n → Set ℝ) :
    Set (Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) × (Fin n → ℝ)) :=
  {Xxr | IsECSDP3Feasible l u A Xxr.1 Xxr.2.1 Xxr.2.2}
/-- Definitional equality for `Papers.arxiv_2305_09934.ecsdp3FeasibleSet`. -/
lemma ecsdp3FeasibleSet_def {n : ℕ} (l u : Fin n → ℝ) (A : Fin n → Set ℝ) :
    ecsdp3FeasibleSet l u A = {Xxr | IsECSDP3Feasible l u A Xxr.1 Xxr.2.1 Xxr.2.2} := by rfl
@[simp, grind =] lemma mem_ecsdp3FeasibleSet_iff {n : ℕ} {l u : Fin n → ℝ} {A : Fin n → Set ℝ}
    {Xxr : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) × (Fin n → ℝ)} :
    Xxr ∈ ecsdp3FeasibleSet l u A ↔ IsECSDP3Feasible l u A Xxr.1 Xxr.2.1 Xxr.2.2 := Iff.rfl

/-- Set of objective values of `(ECSDP3)`. -/
noncomputable def ecsdp3ObjValues {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ)
    (l u : Fin n → ℝ) (A : Fin n → Set ℝ) : Set ℝ :=
  (fun Xxr ↦ ecsdp3Obj Q₀ c Xxr.1 Xxr.2.1) '' ecsdp3FeasibleSet l u A
/-- Definitional equality for `Papers.arxiv_2305_09934.ecsdp3ObjValues`. -/
lemma ecsdp3ObjValues_def {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ)
    (l u : Fin n → ℝ) (A : Fin n → Set ℝ) :
    ecsdp3ObjValues Q₀ c l u A =
      (fun Xxr ↦ ecsdp3Obj Q₀ c Xxr.1 Xxr.2.1) '' ecsdp3FeasibleSet l u A := by rfl
@[simp, grind =] lemma mem_ecsdp3ObjValues_iff {n : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    {c : Fin n → ℂ} {l u : Fin n → ℝ} {A : Fin n → Set ℝ} {v : ℝ} :
    v ∈ ecsdp3ObjValues Q₀ c l u A ↔
      ∃ Xxr ∈ ecsdp3FeasibleSet l u A, ecsdp3Obj Q₀ c Xxr.1 Xxr.2.1 = v := Iff.rfl

/-- Feasibility predicate for the homogenized enhanced semidefinite relaxation `(ECSDP4)`. -/
def IsECSDP4Feasible {n : ℕ} (l u : Fin n → ℝ) (A : Fin n → Set ℝ)
    (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Prop :=
  (∀ i : Fin n, (l i) ^ 2 ≤ (Y i.castSucc i.castSucc).re ∧
      (Y i.castSucc i.castSucc).re ≤ (u i) ^ 2) ∧
    (∀ i : Fin n, Y i.castSucc (Fin.last n) ∈
      convexHull ℝ (gSet (A i) (R i.castSucc (Fin.last n)))) ∧
    (∀ i : Fin n, (R i.castSucc (Fin.last n)) ^ 2 ≤ (Y i.castSucc i.castSucc).re ∧
      (Y i.castSucc i.castSucc).re - (l i + u i) * R i.castSucc (Fin.last n) + l i * u i ≤ 0) ∧
    Y (Fin.last n) (Fin.last n) = 1 ∧ Y.PosSemidef
/-- Definitional equality for `Papers.arxiv_2305_09934.IsECSDP4Feasible`. -/
lemma isECSDP4Feasible_def {n : ℕ} (l u : Fin n → ℝ) (A : Fin n → Set ℝ)
    (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsECSDP4Feasible l u A Y R = ((∀ i : Fin n, (l i) ^ 2 ≤ (Y i.castSucc i.castSucc).re ∧
      (Y i.castSucc i.castSucc).re ≤ (u i) ^ 2) ∧
      (∀ i : Fin n, Y i.castSucc (Fin.last n) ∈
        convexHull ℝ (gSet (A i) (R i.castSucc (Fin.last n)))) ∧
      (∀ i : Fin n, (R i.castSucc (Fin.last n)) ^ 2 ≤ (Y i.castSucc i.castSucc).re ∧
        (Y i.castSucc i.castSucc).re - (l i + u i) * R i.castSucc (Fin.last n) + l i * u i ≤ 0) ∧
      Y (Fin.last n) (Fin.last n) = 1 ∧ Y.PosSemidef) := by rfl
@[simp, grind =] lemma isECSDP4Feasible_iff {n : ℕ} {l u : Fin n → ℝ} {A : Fin n → Set ℝ}
    {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} :
    IsECSDP4Feasible l u A Y R ↔ (∀ i : Fin n, (l i) ^ 2 ≤ (Y i.castSucc i.castSucc).re ∧
      (Y i.castSucc i.castSucc).re ≤ (u i) ^ 2) ∧
      (∀ i : Fin n, Y i.castSucc (Fin.last n) ∈
        convexHull ℝ (gSet (A i) (R i.castSucc (Fin.last n)))) ∧
      (∀ i : Fin n, (R i.castSucc (Fin.last n)) ^ 2 ≤ (Y i.castSucc i.castSucc).re ∧
        (Y i.castSucc i.castSucc).re - (l i + u i) * R i.castSucc (Fin.last n) + l i * u i ≤ 0) ∧
      Y (Fin.last n) (Fin.last n) = 1 ∧ Y.PosSemidef := Iff.rfl

/-- Feasible set of `(ECSDP4)`. -/
def ecsdp4FeasibleSet {n : ℕ} (l u : Fin n → ℝ) (A : Fin n → Set ℝ) :
    Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  {YR | IsECSDP4Feasible l u A YR.1 YR.2}
/-- Definitional equality for `Papers.arxiv_2305_09934.ecsdp4FeasibleSet`. -/
lemma ecsdp4FeasibleSet_def {n : ℕ} (l u : Fin n → ℝ) (A : Fin n → Set ℝ) :
    ecsdp4FeasibleSet l u A = {YR | IsECSDP4Feasible l u A YR.1 YR.2} := by rfl
@[simp, grind =] lemma mem_ecsdp4FeasibleSet_iff {n : ℕ} {l u : Fin n → ℝ} {A : Fin n → Set ℝ}
    {YR : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} :
    YR ∈ ecsdp4FeasibleSet l u A ↔ IsECSDP4Feasible l u A YR.1 YR.2 := Iff.rfl

/-- Set of objective values of `(ECSDP4)` with homogenized cost matrix
`homogenizedMatrix Q₀ c`. -/
noncomputable def ecsdp4ObjValues {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ)
    (l u : Fin n → ℝ) (A : Fin n → Set ℝ) : Set ℝ :=
  (fun YR ↦ (1 / 2 : ℝ) * frobInner (homogenizedMatrix Q₀ c) YR.1) '' ecsdp4FeasibleSet l u A
/-- Definitional equality for `Papers.arxiv_2305_09934.ecsdp4ObjValues`. -/
lemma ecsdp4ObjValues_def {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ)
    (l u : Fin n → ℝ) (A : Fin n → Set ℝ) :
    ecsdp4ObjValues Q₀ c l u A = (fun YR ↦ (1 / 2 : ℝ) *
      frobInner (homogenizedMatrix Q₀ c) YR.1) '' ecsdp4FeasibleSet l u A := by rfl
@[simp, grind =] lemma mem_ecsdp4ObjValues_iff {n : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    {c : Fin n → ℂ} {l u : Fin n → ℝ} {A : Fin n → Set ℝ} {v : ℝ} :
    v ∈ ecsdp4ObjValues Q₀ c l u A ↔ ∃ YR ∈ ecsdp4FeasibleSet l u A,
      (1 / 2 : ℝ) * frobInner (homogenizedMatrix Q₀ c) YR.1 = v := Iff.rfl

end ProblemFormulations

/-! ### Homogenization, Schur-complement equivalence, and `(CSDP)` reduction -/

section EquivalenceAndReduction

private lemma isHermitian_homogenizedMatrix {n : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    (hQ₀ : Q₀.IsHermitian) (c : Fin n → ℂ) : (homogenizedMatrix Q₀ c).IsHermitian := by
  ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [hQ₀.apply]

private lemma vecMulVec_snoc_one {n : ℕ} (x : Fin n → ℂ) :
    Matrix.vecMulVec (Fin.snoc x 1) (star (Fin.snoc x 1)) =
      ecsdp3LiftMatrix (Matrix.vecMulVec x (star x)) x := by
  ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.vecMulVec_apply]

/-- Objective identity between `(ECSDP4)` on `ecsdp3LiftMatrix X x` and `(ECSDP3)` on `(X, x)`
when `Q₀` is Hermitian. -/
theorem half_frobInner_homogenizedMatrix_ecsdp3LiftMatrix {n : ℕ}
    {Q₀ : Matrix (Fin n) (Fin n) ℂ} (hQ₀ : Q₀.IsHermitian) (c : Fin n → ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    (1 / 2 : ℝ) * frobInner (homogenizedMatrix Q₀ c) (ecsdp3LiftMatrix X x) =
      ecsdp3Obj Q₀ c X x := by
  have htr : ((homogenizedMatrix Q₀ c)ᴴ * ecsdp3LiftMatrix X x).trace =
      (Q₀ᴴ * X).trace + star c ⬝ᵥ x + star (star c ⬝ᵥ x) := by
    rw [(isHermitian_homogenizedMatrix hQ₀ c).eq, hQ₀.eq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_succAbove _ (Fin.last n), Fin.succAbove_last]
    have hsum_cast : ∑ i : Fin n, (homogenizedMatrix Q₀ c i.castSucc (Fin.last n) *
          ecsdp3LiftMatrix X x (Fin.last n) i.castSucc +
        ∑ j : Fin n, homogenizedMatrix Q₀ c i.castSucc j.castSucc *
          ecsdp3LiftMatrix X x j.castSucc i.castSucc) =
        star (star c ⬝ᵥ x) + ∑ i : Fin n, ∑ j : Fin n, Q₀ i j * X j i := by
      rw [Finset.sum_add_distrib]; congr 1
      · simp only [homogenizedMatrix_castSucc_last, ecsdp3LiftMatrix_last_castSucc, dotProduct,
          Pi.star_apply, star_sum, star_mul']
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [star_star, mul_comm]
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; simp
    have hlast : homogenizedMatrix Q₀ c (Fin.last n) (Fin.last n) *
          ecsdp3LiftMatrix X x (Fin.last n) (Fin.last n) +
        ∑ j : Fin n, homogenizedMatrix Q₀ c (Fin.last n) j.castSucc *
          ecsdp3LiftMatrix X x j.castSucc (Fin.last n) = star c ⬝ᵥ x := by simp [dotProduct]
    rw [hsum_cast, hlast]; ring
  rw [ecsdp3Obj_def, frobInner_def, htr, Complex.add_re, Complex.add_re,
    Complex.star_def, Complex.conj_re, frobInner_def]; ring

/-- Homogenization equivalence for `(CQP5)` and `(CQP6)`: `x` is feasible for `(CQP5)` if and
only if `Fin.snoc x 1` is feasible for `(CQP6)`. -/
theorem isCQP5Feasible_iff_isCQP6Feasible_snoc {n : ℕ} {l u : Fin n → ℝ} {A : Fin n → Set ℝ}
    {x : Fin n → ℂ} :
    IsCQP5Feasible l u A x ↔ IsCQP6Feasible l u A (Fin.snoc x 1) := by
  simp [isCQP5Feasible_iff, isCQP6Feasible_iff, Fin.snoc_castSucc, Fin.snoc_last]

/-- Equality of objective-value sets between `(CQP5)` and its homogenization `(CQP6)` when `Q₀` is
Hermitian. -/
theorem cqp5ObjValues_eq_cqp6ObjValues {n : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    (hQ₀ : Q₀.IsHermitian) (c : Fin n → ℂ) (l u : Fin n → ℝ) (A : Fin n → Set ℝ) :
    cqp5ObjValues Q₀ c l u A = cqp6ObjValues Q₀ c l u A := by
  have hobj : ∀ x : Fin n → ℂ, cqp6Obj Q₀ c (Fin.snoc x 1) = cqp5Obj Q₀ c x := fun x ↦ by
    rw [cqp6Obj_def, ← frobInner_vecMulVec_star (isHermitian_homogenizedMatrix hQ₀ c),
      vecMulVec_snoc_one, half_frobInner_homogenizedMatrix_ecsdp3LiftMatrix hQ₀ c,
      ecsdp3Obj_def, frobInner_vecMulVec_star hQ₀ x, cqp5Obj_def]
  ext v; rw [mem_cqp5ObjValues_iff, mem_cqp6ObjValues_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Fin.snoc x 1, isCQP5Feasible_iff_isCQP6Feasible_snoc.mp hx, hobj x⟩
  · rintro ⟨y, hy, rfl⟩
    rw [mem_cqp6FeasibleSet_iff, isCQP6Feasible_iff] at hy
    have hsnoc : Fin.snoc (fun i : Fin n ↦ y i.castSucc) 1 = y := by
      ext i; refine Fin.lastCases (by simp [hy.2.2]) (fun _ ↦ by simp) i
    refine ⟨fun i ↦ y i.castSucc, ?_, ?_⟩
    · rw [mem_cqp5FeasibleSet_iff, isCQP5Feasible_iff_isCQP6Feasible_snoc, hsnoc,
        isCQP6Feasible_iff]; exact hy
    · rw [← hobj, hsnoc]

/-- Any feasible solution `x` of `(CQP5)` embeds into `(ECSDP3)` via `(x xᴴ, x, (‖x ·‖))`. -/
theorem isECSDP3Feasible_of_isCQP5Feasible {n : ℕ} {l u : Fin n → ℝ} {A : Fin n → Set ℝ}
    {x : Fin n → ℂ} (hx : IsCQP5Feasible l u A x) :
    IsECSDP3Feasible l u A (Matrix.vecMulVec x (star x)) x (fun i ↦ ‖x i‖) := by
  rcases hx with ⟨hmod, hphase⟩
  refine ⟨hmod, fun i ↦ subset_convexHull ℝ _ ?_, fun i ↦ ?_, ?_⟩
  · dsimp only
    rcases eq_or_lt_of_le (norm_nonneg (x i)) with h0 | hpos
    · have hxi : x i = 0 := norm_eq_zero.mp h0.symm
      rw [hxi, norm_zero, gSet_zero]; exact Set.mem_singleton 0
    · rw [mem_gSet_of_pos hpos]; exact ⟨rfl,
      (phaseMem_of_ne_zero (norm_pos_iff.mp hpos)).mp (hphase i)⟩
  · rw [re_vecMulVec_star_diag]; obtain ⟨hli, hui⟩ := hmod i
    have hprod : (‖x i‖ - l i) * (‖x i‖ - u i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hli) (sub_nonpos.mpr hui)
    exact ⟨le_rfl, by linarith⟩
  · simp [Matrix.PosSemidef.zero]

/-- Relaxation inclusion `(CQP5) → (ECSDP3)` on objective-value sets when `Q₀` is Hermitian. -/
theorem cqp5ObjValues_subset_ecsdp3ObjValues {n : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    (hQ₀ : Q₀.IsHermitian) (c : Fin n → ℂ) (l u : Fin n → ℝ) (A : Fin n → Set ℝ) :
    cqp5ObjValues Q₀ c l u A ⊆ ecsdp3ObjValues Q₀ c l u A := by
  rintro v ⟨x, hx, rfl⟩
  refine ⟨(Matrix.vecMulVec x (star x), x, fun i ↦ ‖x i‖),
    isECSDP3Feasible_of_isCQP5Feasible hx, ?_⟩
  dsimp only; rw [ecsdp3Obj_def, frobInner_vecMulVec_star hQ₀ x, cqp5Obj_def]

/-- `(ECSDP4)` coincides with `(ECSDP1)` applied to the homogenized problem `(CQP6)` on the edge
set `{(i.castSucc, Fin.last n) | i : Fin n}` with `l_{n+1} = u_{n+1} = 1` and
`R i.castSucc i.castSucc = (Y i.castSucc i.castSucc).re`, `R (Fin.last n) (Fin.last n) = 1`,
assuming `0 ≤ l i ≤ u i` and `Y (Fin.last n) (Fin.last n) = 1`. -/
theorem isECSDP4Feasible_iff_isECSDP1Feasible_homogenized {n : ℕ}
    {l u : Fin n → ℝ} {A : Fin n → Set ℝ}
    {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    (hdiag_R : ∀ i : Fin (n + 1), R i i = (Y i i).re)
    (hlast_Y : Y (Fin.last n) (Fin.last n) = 1) :
    IsECSDP4Feasible l u A Y R ↔
      IsECSDP1Feasible (![] : Fin 0 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![]
        (Fin.snoc l 1) (Fin.snoc u 1)
        {p : Fin (n + 1) × Fin (n + 1) | ∃ i : Fin n, p = (i.castSucc, Fin.last n)}
        (fun i _ ↦ Fin.lastCases Set.univ A i) Y R := by
  have hl_c : ∀ i : Fin n, Fin.snoc (α := fun _ ↦ ℝ) l 1 i.castSucc = l i :=
    fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) 1 l i
  have hu_c : ∀ i : Fin n, Fin.snoc (α := fun _ ↦ ℝ) u 1 i.castSucc = u i :=
    fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) 1 u i
  have hl_l : Fin.snoc (α := fun _ ↦ ℝ) l 1 (Fin.last n) = 1 :=
    Fin.snoc_last (α := fun _ ↦ ℝ) 1 l
  have hu_l : Fin.snoc (α := fun _ ↦ ℝ) u 1 (Fin.last n) = 1 :=
    Fin.snoc_last (α := fun _ ↦ ℝ) 1 u
  have hA_c : ∀ i : Fin n, Fin.lastCases Set.univ A i.castSucc = A i := fun i ↦
    Fin.lastCases_castSucc i
  rw [isECSDP4Feasible_iff, isECSDP1Feasible_iff]
  constructor
  · rintro ⟨hdiag, hg, hbilin, _, hpsd⟩
    refine ⟨fun k ↦ Fin.elim0 k, fun k ↦ ?_, ?_, ?_, hpsd⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · rw [hl_l, hu_l, hdiag_R (Fin.last n), hlast_Y, Complex.one_re]; norm_num
      · rw [hl_c i, hu_c i, hdiag_R i.castSucc]; exact ⟨(hdiag i).1, rfl, (hdiag i).2⟩
    · rintro p ⟨i, rfl⟩; dsimp only; rw [hA_c i]; exact hg i
    · rintro p ⟨i, rfl⟩; dsimp only
      rw [hl_c i, hu_c i, hl_l, hu_l, hdiag_R i.castSucc, hdiag_R (Fin.last n),
        hlast_Y, Complex.one_re, convexHull_hSet_eq (hl i).1 (hl i).2 zero_le_one le_rfl]
      exact (mem_hHullDesc_unit_right_iff (hl i).1 (hl i).2).mpr (hbilin i)
  · rintro ⟨_, hdiag, hg, hh, hpsd⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, hlast_Y, hpsd⟩
    · have hi := hdiag i.castSucc; rw [hl_c i, hu_c i] at hi; exact ⟨hi.2.1 ▸ hi.1, hi.2.2⟩
    · have hgi := hg (i.castSucc, Fin.last n) ⟨i, rfl⟩; dsimp only at hgi; rwa [hA_c i] at hgi
    · have hp := hh (i.castSucc, Fin.last n) ⟨i, rfl⟩; dsimp only at hp
      rw [hl_c i, hu_c i, hl_l, hu_l, hdiag_R i.castSucc, hdiag_R (Fin.last n),
        hlast_Y, Complex.one_re, convexHull_hSet_eq (hl i).1 (hl i).2 zero_le_one le_rfl] at hp
      exact (mem_hHullDesc_unit_right_iff (hl i).1 (hl i).2).mp hp

/-- Existential projection equivalence between `(ECSDP4)` and `(ECSDP1)` on the homogenized
problem `(CQP6)`, without external diagonal assumptions on `R` or `Y`. -/
theorem exists_isECSDP4Feasible_iff_exists_isECSDP1Feasible_homogenized {n : ℕ}
    {l u : Fin n → ℝ} {A : Fin n → Set ℝ}
    {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i) :
    (∃ R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, IsECSDP4Feasible l u A Y R) ↔
      Y (Fin.last n) (Fin.last n) = 1 ∧
        ∃ R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
          IsECSDP1Feasible (![] : Fin 0 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![]
            (Fin.snoc l 1) (Fin.snoc u 1)
            {p : Fin (n + 1) × Fin (n + 1) | ∃ i : Fin n, p = (i.castSucc, Fin.last n)}
            (fun i _ ↦ Fin.lastCases Set.univ A i) Y R := by
  constructor
  · rintro ⟨R, hR⟩
    have hlast : Y (Fin.last n) (Fin.last n) = 1 := hR.2.2.2.1
    let R' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j ↦ if i = j then (Y i i).re else R i j
    have hcol : ∀ i : Fin n, R' i.castSucc (Fin.last n) = R i.castSucc (Fin.last n) :=
      fun i ↦ by simp [R', (Fin.castSucc_lt_last i).ne]
    have hR'4 : IsECSDP4Feasible l u A Y R' := by
      rcases hR with ⟨hdiag, hg, hbilin, hlast, hpsd⟩
      exact ⟨hdiag, fun i ↦ by simpa [hcol i] using hg i,
        fun i ↦ by simpa [hcol i] using hbilin i, hlast, hpsd⟩
    exact ⟨hlast, R',
      (isECSDP4Feasible_iff_isECSDP1Feasible_homogenized hl (fun i ↦ by simp [R']) hlast).mp hR'4⟩
  · rintro ⟨hlast, R, hR⟩
    rw [isECSDP1Feasible_iff] at hR
    have hdiag_R : ∀ i : Fin (n + 1), R i i = (Y i i).re := fun i ↦ (hR.2.1 i).2.1
    exact ⟨R, (isECSDP4Feasible_iff_isECSDP1Feasible_homogenized hl hdiag_R hlast).mpr
      (isECSDP1Feasible_iff.mpr hR)⟩

private lemma ecsdp3LiftMatrix_submatrix_finSum {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) :
    (ecsdp3LiftMatrix X x).submatrix (finSumFinEquiv (m := n) (n := 1))
        (finSumFinEquiv (m := n) (n := 1)) =
      Matrix.fromBlocks X (Matrix.of fun i _ ↦ x i) (Matrix.of fun i _ ↦ x i)ᴴ 1 := by
  ext a b; rcases a with i | i₀ <;> rcases b with j | j₀
  · rw [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_left,
      Matrix.fromBlocks_apply₁₁]; exact ecsdp3LiftMatrix_castSucc_castSucc X x i j
  · fin_cases j₀; change ecsdp3LiftMatrix X x i.castSucc (Fin.natAdd n 0) = x i
    rw [show Fin.natAdd n (0 : Fin 1) = Fin.last n from Fin.ext (by simp),
      ecsdp3LiftMatrix_castSucc_last]
  · fin_cases i₀; change ecsdp3LiftMatrix X x (Fin.natAdd n 0) j.castSucc = star (x j)
    rw [show Fin.natAdd n (0 : Fin 1) = Fin.last n from Fin.ext (by simp),
      ecsdp3LiftMatrix_last_castSucc]
  · fin_cases i₀; fin_cases j₀
    change ecsdp3LiftMatrix X x (Fin.natAdd n 0) (Fin.natAdd n 0) = 1
    rw [show Fin.natAdd n (0 : Fin 1) = Fin.last n from Fin.ext (by simp),
      ecsdp3LiftMatrix_last_last]

/-- Schur-complement characterization of positive semidefiniteness for `ecsdp3LiftMatrix X x`:
`[X, x; xᴴ, 1] ⪰ 0 ↔ X - x xᴴ ⪰ 0`. -/
theorem ecsdp3LiftMatrix_posSemidef_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) :
    (ecsdp3LiftMatrix X x).PosSemidef ↔ (X - Matrix.vecMulVec x (star x)).PosSemidef := by
  let B : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ ↦ x i
  have hsub : (ecsdp3LiftMatrix X x).PosSemidef ↔
      (Matrix.fromBlocks X B Bᴴ (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
    rw [← ecsdp3LiftMatrix_submatrix_finSum X x]
    exact (Matrix.posSemidef_submatrix_equiv (finSumFinEquiv (m := n) (n := 1))).symm
  let inv1 : Invertible (1 : Matrix (Fin 1) (Fin 1) ℂ) := invertibleOne
  have hschur : (Matrix.fromBlocks X B Bᴴ (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef ↔
      (X - B * (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ * Bᴴ).PosSemidef :=
    PosDef.fromBlocks₂₂ X B Matrix.PosDef.one
  have hB : B * (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ * Bᴴ = Matrix.vecMulVec x (star x) := by
    rw [inv_one, Matrix.mul_one]; ext i j; simp [B, Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [hsub, hschur, hB]

/-- Lifting `(X, x, r)` to `(ecsdp3LiftMatrix X x, R)` preserves feasibility between `(ECSDP3)` and
`(ECSDP4)` whenever `R i.castSucc (Fin.last n) = r i`. -/
theorem isECSDP3Feasible_iff_isECSDP4Feasible_lift {n : ℕ}
    {l u : Fin n → ℝ} {A : Fin n → Set ℝ} {X : Matrix (Fin n) (Fin n) ℂ}
    {x : Fin n → ℂ} {r : Fin n → ℝ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i) (hR : ∀ i : Fin n, R i.castSucc (Fin.last n) = r i) :
    IsECSDP3Feasible l u A X x r ↔ IsECSDP4Feasible l u A (ecsdp3LiftMatrix X x) R := by
  rw [isECSDP3Feasible_iff, isECSDP4Feasible_iff, ecsdp3LiftMatrix_posSemidef_iff]
  constructor
  · rintro ⟨_, hg, hquad, hschur⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ecsdp3LiftMatrix_last_last X x, hschur⟩
    · rw [ecsdp3LiftMatrix_castSucc_castSucc]
      exact (bounds_of_unit_right (hl i).1 (hl i).2 (hquad i).1 (hquad i).2).2.2
    · rw [ecsdp3LiftMatrix_castSucc_last, hR i]; exact hg i
    · rw [ecsdp3LiftMatrix_castSucc_castSucc, hR i]; exact hquad i
  · rintro ⟨_, hg, hquad, _, hschur⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, hschur⟩
    · have hqi := hquad i; rw [ecsdp3LiftMatrix_castSucc_castSucc, hR i] at hqi
      have hb := bounds_of_unit_right (hl i).1 (hl i).2 hqi.1 hqi.2; exact ⟨hb.1, hb.2.1⟩
    · have hgi := hg i; rwa [ecsdp3LiftMatrix_castSucc_last, hR i] at hgi
    · have hqi := hquad i; rwa [ecsdp3LiftMatrix_castSucc_castSucc, hR i] at hqi

/-- Every feasible solution `(Y, R)` of `(ECSDP4)` projects to a feasible solution `(X, x, r)`
of `(ECSDP3)` with `Y = ecsdp3LiftMatrix X x`. -/
theorem exists_isECSDP3Feasible_of_isECSDP4Feasible {n : ℕ}
    {l u : Fin n → ℝ} {A : Fin n → Set ℝ} {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i) (hYR : IsECSDP4Feasible l u A Y R) :
    ∃ (X : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) (r : Fin n → ℝ),
      Y = ecsdp3LiftMatrix X x ∧ IsECSDP3Feasible l u A X x r := by
  let X : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ Y i.castSucc j.castSucc
  let x : Fin n → ℂ := fun i ↦ Y i.castSucc (Fin.last n)
  let r : Fin n → ℝ := fun i ↦ R i.castSucc (Fin.last n)
  have hY_eq : Y = ecsdp3LiftMatrix X x := by
    have hHerm : Y.IsHermitian := hYR.2.2.2.2.isHermitian
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [ecsdp3LiftMatrix_last_last, hYR.2.2.2.1]
    · rw [ecsdp3LiftMatrix_last_castSucc]; exact (hHerm.apply (Fin.last n) j'.castSucc).symm
    · simp [x]
    · simp [X]
  refine ⟨X, x, r, hY_eq, ?_⟩
  rw [isECSDP3Feasible_iff_isECSDP4Feasible_lift hl (fun _ ↦ rfl), ← hY_eq]; exact hYR

/-- Equality of objective-value sets between `(ECSDP4)` and `(ECSDP3)` when `Q₀` is Hermitian
and `0 ≤ l i ≤ u i`. -/
theorem ecsdp4ObjValues_eq_ecsdp3ObjValues {n : ℕ}
    {Q₀ : Matrix (Fin n) (Fin n) ℂ} (hQ₀ : Q₀.IsHermitian) (c : Fin n → ℂ)
    {l u : Fin n → ℝ} (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i) (A : Fin n → Set ℝ) :
    ecsdp4ObjValues Q₀ c l u A = ecsdp3ObjValues Q₀ c l u A := by
  ext v; rw [mem_ecsdp4ObjValues_iff, mem_ecsdp3ObjValues_iff]
  constructor
  · rintro ⟨⟨Y, R⟩, hYR, rfl⟩; rw [mem_ecsdp4FeasibleSet_iff] at hYR
    obtain ⟨X, x, r, rfl, hXxr⟩ := exists_isECSDP3Feasible_of_isECSDP4Feasible hl hYR
    exact ⟨(X, x, r), hXxr, (half_frobInner_homogenizedMatrix_ecsdp3LiftMatrix hQ₀ c X x).symm⟩
  · rintro ⟨⟨X, x, r⟩, hXxr, rfl⟩; rw [mem_ecsdp3FeasibleSet_iff] at hXxr
    let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases 1 r j) (fun i' ↦ Fin.lastCases (r i') (fun _ ↦ 0) j) i
    have hR : ∀ i : Fin n, R i.castSucc (Fin.last n) = r i := fun i ↦ by simp [R]
    refine ⟨(ecsdp3LiftMatrix X x, R), ?_,
      half_frobInner_homogenizedMatrix_ecsdp3LiftMatrix hQ₀ c X x⟩
    rw [mem_ecsdp4FeasibleSet_iff, ← isECSDP3Feasible_iff_isECSDP4Feasible_lift hl hR]; exact hXxr

/-- Optimal-value equivalence between `(ECSDP4)` and `(ECSDP3)` (Theorem 6)
when `Q₀` is Hermitian and `0 ≤ l i ≤ u i`. -/
theorem sInf_ecsdp4ObjValues_eq_sInf_ecsdp3ObjValues {n : ℕ}
    {Q₀ : Matrix (Fin n) (Fin n) ℂ} (hQ₀ : Q₀.IsHermitian) (c : Fin n → ℂ)
    {l u : Fin n → ℝ} (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i) (A : Fin n → Set ℝ) :
    sInf (ecsdp4ObjValues Q₀ c l u A) = sInf (ecsdp3ObjValues Q₀ c l u A) := by
  rw [ecsdp4ObjValues_eq_ecsdp3ObjValues hQ₀ c hl A]

/-- Under `0 ≤ l i ≤ u i` and `0 ∈ convexHull ℝ (gSet (A i) r)` for all `r ≥ 0`, feasibility of
`X` for the unconstrained classical SDP relaxation `(CSDP)` is equivalent to existence of
`(x, r)` making `(X, x, r)` feasible for `(ECSDP3)`. -/
theorem isCSDPFeasible_unconstrained_iff_exists_isECSDP3Feasible {n : ℕ}
    {l u : Fin n → ℝ} {A : Fin n → Set ℝ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    (h0 : ∀ i (r : ℝ), 0 ≤ r → (0 : ℂ) ∈ convexHull ℝ (gSet (A i) r)) :
    IsCSDPFeasible (![] : Fin 0 → Matrix (Fin n) (Fin n) ℂ) ![] l u X ↔
      ∃ (x : Fin n → ℂ) (r : Fin n → ℝ), IsECSDP3Feasible l u A X x r := by
  constructor
  · intro hX; rw [isCSDPFeasible_iff] at hX; rcases hX with ⟨_, hdiag, hpsd⟩
    let r : Fin n → ℝ := fun i ↦ Real.sqrt (X i i).re
    refine ⟨0, r, isECSDP3Feasible_iff.mpr ⟨fun i ↦ ?_, fun i ↦ h0 i (r i) (Real.sqrt_nonneg _),
      fun i ↦ ?_, ?_⟩⟩
    · exact ⟨Real.le_sqrt_of_sq_le (hdiag i).1,
        (Real.sqrt_le_left ((hl i).1.trans (hl i).2)).mpr (hdiag i).2⟩
    · have hsq : (r i) ^ 2 = (X i i).re := Real.sq_sqrt ((sq_nonneg (l i)).trans (hdiag i).1)
      have hr1 : l i ≤ r i := Real.le_sqrt_of_sq_le (hdiag i).1
      have hr2 : r i ≤ u i := (Real.sqrt_le_left ((hl i).1.trans (hl i).2)).mpr (hdiag i).2
      have hprod : (r i - l i) * (r i - u i) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr1) (sub_nonpos.mpr hr2)
      refine ⟨hsq.le, ?_⟩; linarith
    · simpa [Matrix.vecMulVec_zero] using hpsd
  · rintro ⟨x, r, hXxr⟩; rw [isECSDP3Feasible_iff] at hXxr; rcases hXxr with ⟨_, _, hquad, hschur⟩
    rw [isCSDPFeasible_iff]; refine ⟨fun k ↦ Fin.elim0 k, fun i ↦ ?_, ?_⟩
    · exact (bounds_of_unit_right (hl i).1 (hl i).2 (hquad i).1 (hquad i).2).2.2
    · simpa using hschur.add (posSemidef_vecMulVec_star x)

/-- When `c = 0`, `0 ≤ l i ≤ u i`, and `0 ∈ convexHull ℝ (gSet (A i) r)` for all `r ≥ 0`, the
objective-value set of `(ECSDP3)` equals the `(1 / 2)`-rescaled objective-value set of the
unconstrained `(CSDP)`. -/
theorem ecsdp3ObjValues_zero_linear_eq_half_csdpObjValues {n : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℂ) {l u : Fin n → ℝ} {A : Fin n → Set ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    (h0 : ∀ i (r : ℝ), 0 ≤ r → (0 : ℂ) ∈ convexHull ℝ (gSet (A i) r)) :
    ecsdp3ObjValues Q₀ 0 l u A =
      (fun v ↦ (1 / 2 : ℝ) * v) ''
        csdpObjValues Q₀ (![] : Fin 0 → Matrix (Fin n) (Fin n) ℂ) ![] l u := by
  ext v; rw [mem_ecsdp3ObjValues_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨X, x, r⟩, hXxr, rfl⟩; rw [mem_ecsdp3FeasibleSet_iff] at hXxr
    have hcsdp := (isCSDPFeasible_unconstrained_iff_exists_isECSDP3Feasible hl h0).mpr ⟨x, r, hXxr⟩
    refine ⟨frobInner Q₀ X, mem_csdpObjValues_iff.mpr ⟨X, mem_csdpFeasibleSet_iff.mpr hcsdp, rfl⟩,
      ?_⟩; simp [ecsdp3Obj_def]
  · rintro ⟨w, hw, rfl⟩; rw [mem_csdpObjValues_iff] at hw; obtain ⟨X, hX, rfl⟩ := hw
    rw [mem_csdpFeasibleSet_iff, isCSDPFeasible_unconstrained_iff_exists_isECSDP3Feasible hl h0]
      at hX
    obtain ⟨x, r, hXxr⟩ := hX; exact ⟨(X, x, r), hXxr, by simp [ecsdp3Obj_def]⟩

/-- Optimal-value equivalence between `(ECSDP3)` and `(CSDP)` (Theorem 7) when
`c = 0`, `0 ≤ l i ≤ u i`, and `0 ∈ convexHull ℝ (gSet (A i) r)` for all `r ≥ 0`. -/
theorem sInf_ecsdp3ObjValues_zero_linear_eq_half_sInf_csdpObjValues {n : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℂ) {l u : Fin n → ℝ} {A : Fin n → Set ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    (h0 : ∀ i (r : ℝ), 0 ≤ r → (0 : ℂ) ∈ convexHull ℝ (gSet (A i) r)) :
    sInf (ecsdp3ObjValues Q₀ 0 l u A) =
      (1 / 2 : ℝ) *
        sInf (csdpObjValues Q₀ (![] : Fin 0 → Matrix (Fin n) (Fin n) ℂ) ![] l u) := by
  rw [ecsdp3ObjValues_zero_linear_eq_half_csdpObjValues Q₀ hl h0]
  set S : Set ℝ := csdpObjValues Q₀ (![] : Fin 0 → Matrix (Fin n) (Fin n) ℂ) ![] l u
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · have hbdd : BddBelow S := by
      let B : ℝ := ∑ i : Fin n, (u i) ^ 2
      refine ⟨-((∑ i : Fin n, ∑ j : Fin n, ‖(-Q₀)ᴴ i j‖) * max 0 B), ?_⟩
      intro _ hmem; rw [mem_csdpObjValues_iff] at hmem; obtain ⟨X, hX, rfl⟩ := hmem
      rw [mem_csdpFeasibleSet_iff, isCSDPFeasible_iff] at hX
      have hX_le : ∀ i : Fin n, (X i i).re ≤ B := fun i ↦
        (hX.2.1 i).2.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i))
      have hup := frobInner_le_of_posSemidef_of_re_diag_le (-Q₀) hX.2.2 hX_le
      have hneg : frobInner (-Q₀) X = -frobInner Q₀ X := by
        simp [frobInner_def, Matrix.conjTranspose_neg]
      linarith
    have hbdd_im : BddBelow ((fun v ↦ (1 / 2 : ℝ) * v) '' S) := by
      obtain ⟨m, hm⟩ := hbdd
      exact ⟨(1 / 2 : ℝ) * m, fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ by linarith [hm hv]⟩
    apply le_antisymm
    · have h2 : 2 * sInf ((fun v ↦ (1 / 2 : ℝ) * v) '' S) ≤ sInf S := by
        refine le_csInf hS fun v hv ↦ ?_; have hle := csInf_le hbdd_im ⟨v, hv, rfl⟩; linarith
      linarith
    · refine le_csInf (hS.image _) ?_
      rintro _ ⟨v, hv, rfl⟩; exact mul_le_mul_of_nonneg_left (csInf_le hbdd hv) (by norm_num)

/-- Section 3.2 uniform-phase tightening property (line 603 of `CSDR.tex`): if `0 < M` and
`y` is feasible for `(CQP6)` with `A i = uniformPhaseSet M`, then every pair `(p.1, p.2)` in
`Fin (n + 1) × Fin (n + 1)` satisfies `phaseMem (y p.1 * star (y p.2)) (uniformPhaseSet M)`. -/
theorem isCQP6Feasible_uniformPhaseSet_phaseMem_pair {n M : ℕ} {l u : Fin n → ℝ}
    {y : Fin (n + 1) → ℂ} (hM : 0 < M)
    (hy : IsCQP6Feasible l u (fun _ ↦ uniformPhaseSet M) y)
    (p : Fin (n + 1) × Fin (n + 1)) :
    phaseMem (y p.1 * star (y p.2)) (uniformPhaseSet M) := by
  rw [isCQP6Feasible_iff] at hy
  have h1 : phaseMem (1 : ℂ) (uniformPhaseSet M) := by
    rw [phaseMem_of_ne_zero one_ne_zero, argMem_iff]
    refine ⟨0, ?_⟩; rw [uniformPhaseSet_def]; exact ⟨0, hM, by simp⟩
  have hmem : ∀ k : Fin (n + 1), phaseMem (y k) (uniformPhaseSet M) := fun k ↦
    Fin.lastCases (by simpa [hy.2.2] using h1) (fun i ↦ by simpa [hy.2.2] using hy.2.1 i) k
  exact phaseMem_mul_star_uniformPhaseSet hM (hmem p.1) (hmem p.2)

end EquivalenceAndReduction

/-! ### Non-degenerate `n = 3` joint-satisfiability witness -/

section NonVacuityWitness

/-- Non-degenerate `n = 3` joint-satisfiability witness for Section 3.2: there exist a
non-diagonal Hermitian `Q₀`, non-zero linear cost `c`, nontrivial bounds `0 ≤ l i < u i`,
non-trivial `3`-point discrete constellation `uniformPhaseSet 3`, and a genuinely non-rank-one
feasible point `(X, x, r)` of `(ECSDP3)` lifting to a feasible point `(Y, R)` of `(ECSDP4)` and
matching the zero-in-hull hypotheses of the `(CSDP)` equivalence theorem. -/
theorem luComparison_nonempty_witness :
    let l : Fin 3 → ℝ := ![1, 1, 1]
    let u : Fin 3 → ℝ := ![2, 2, 3]
    let A : Fin 3 → Set ℝ := fun _ ↦ uniformPhaseSet 3
    let Q₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
      if i = j then 2 else if (i.val + 1 = j.val) then 1 else
      if (j.val + 1 = i.val) then 1 else 0
    let c : Fin 3 → ℂ := ![1, Complex.I, -1]
    let x : Fin 3 → ℂ := ![(1 : ℂ), 0, (1 : ℂ)]
    let X : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.vecMulVec x (star x) + (1 : Matrix (Fin 3) (Fin 3) ℂ)
    let r : Fin 3 → ℝ := ![7 / 5, 1, 7 / 5]
    (∀ i, 0 ≤ l i ∧ l i ≤ u i) ∧
      (∀ i (t : ℝ), 0 ≤ t → (0 : ℂ) ∈ convexHull ℝ (gSet (A i) t)) ∧
      Q₀.IsHermitian ∧
      IsECSDP3Feasible l u A X x r ∧
      (∃ R : Matrix (Fin 4) (Fin 4) ℝ, IsECSDP4Feasible l u A (ecsdp3LiftMatrix X x) R) ∧
      X ≠ Matrix.vecMulVec x (star x) ∧
      c ≠ 0 := by
  intro l u A Q₀ c x X r
  have hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i := fun i ↦ by fin_cases i <;> norm_num [l, u]
  have h0 : ∀ i (t : ℝ), 0 ≤ t → (0 : ℂ) ∈ convexHull ℝ (gSet (A i) t) :=
    fun _ _ ht ↦ zero_mem_convexHull_gSet_uniformPhaseSet (by norm_num) ht
  have hQ0 : Q₀.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q₀]
  have hx1_mem : (1 : ℂ) ∈ convexHull ℝ (gSet (uniformPhaseSet 3) (7 / 5)) := by
    have h75 : ((7 / 5 : ℝ) : ℂ) ∈ convexHull ℝ (gSet (uniformPhaseSet 3) (7 / 5)) := by
      apply subset_convexHull ℝ
      rw [gSet_eq_polar (uniformPhaseSet_nonempty (by norm_num)) (by norm_num)]
      refine ⟨0, ?_, by simp⟩; rw [uniformPhaseSet_def]; exact ⟨0, by norm_num, by simp⟩
    have hseg := (convex_convexHull ℝ (gSet (uniformPhaseSet 3) (7 / 5))).segment_subset
      h75 (h0 0 (7 / 5) (by norm_num)) ⟨5 / 7, 2 / 7, by norm_num, by norm_num, by norm_num, rfl⟩
    simpa [Complex.real_smul] using hseg
  have hX_re : ∀ i : Fin 3, (X i i).re = ‖x i‖ ^ 2 + 1 := fun i ↦ by
    simp [X, Matrix.vecMulVec_apply, Pi.star_apply, Complex.mul_conj', ← Complex.ofReal_pow]
  have hECSDP3 : IsECSDP3Feasible l u A X x r := by
    rw [isECSDP3Feasible_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [l, u, r], fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simpa [x, r, A] using hx1_mem
      · simpa [x, r, A] using h0 0 1 zero_le_one
      · simpa [x, r, A] using hx1_mem
    · fin_cases i <;> (simp only [hX_re]; simp [x]; norm_num [l, u, r])
    · have hdiff : X - Matrix.vecMulVec x (star x) = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        ext i j; simp [X]
      rw [hdiff]; exact Matrix.PosDef.one.posSemidef
  let R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 1 r j) (fun i' ↦ Fin.lastCases (r i') (fun _ ↦ 0) j) i
  have hR : ∀ i : Fin 3, R i.castSucc (Fin.last 3) = r i := fun i ↦ by
    change Fin.lastCases (Fin.lastCases 1 r (Fin.last 3))
      (fun i' ↦ Fin.lastCases (r i') (fun _ ↦ 0) (Fin.last 3)) i.castSucc = r i
    rw [Fin.lastCases_castSucc, Fin.lastCases_last]
  have hECSDP4 : IsECSDP4Feasible l u A (ecsdp3LiftMatrix X x) R :=
    (isECSDP3Feasible_iff_isECSDP4Feasible_lift hl hR).mp hECSDP3
  have hX_ne : X ≠ Matrix.vecMulVec x (star x) := fun heq ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ (M 0 0).re) heq
    simp [X, Matrix.vecMulVec_apply, Pi.star_apply] at h00
  have hc_ne : c ≠ 0 := fun h0c ↦ by have h00 := congrFun h0c 0; simp [c] at h00
  exact ⟨hl, h0, hQ0, hECSDP3, ⟨R, hECSDP4⟩, hX_ne, hc_ne⟩

end NonVacuityWitness

end Papers.arxiv_2305_09934
