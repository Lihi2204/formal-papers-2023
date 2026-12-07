module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian P. C. Lim, "An unitary
   representation of inhomogeneous ${\rm SL}(2,\mathbb{C})$ using surfaces in $\mathbb{R}^4$",
   arXiv:2303.00156 (v4), https://arxiv.org/abs/2303.00156. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.GeometricManifolds.LorentzGeometry
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

import Mathlib.Tactic.FinCases

/-!
# Minkowski Spacetime and the Lorentz Group

Formalizes four-dimensional Minkowski spacetime $\mathbb{R}^4$, its mostly-plus bilinear form
$\vec{x} \cdot \vec{y} = -x^0 y^0 + \sum_{i=1}^3 x^i y^i$, timelike/spacelike vector
classifications, the full Lorentz group $L = \mathrm{O}(1, 3)$, the orthochronous subgroup
$L^\uparrow$ bridged to `TauCeti.Mostow.LorentzGroup 2`, the restricted Lorentz group
$L_+^\uparrow = \mathrm{SO}^+(1, 3)$, and embeddings of spatial rotations from Sections 1 and 2 of
Adrian P. C. Lim, *An unitary representation of inhomogeneous $\mathrm{SL}(2, \mathbb{C})$ using
surfaces in $\mathbb{R}^4$* (`arXiv:2303.00156v4`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_00156

open scoped Matrix

/-! ### Minkowski Spacetime and Metric -/

/-- Four-dimensional spacetime $\mathbb{R}^4$ equipped with standard Euclidean coordinates
$(x^0, x^1, x^2, x^3)$. -/
abbrev Spacetime := EuclideanSpace ℝ (Fin 4)

/-- Standard orthonormal basis vector $e_a \in \mathbb{R}^4$ ($a \in \{0, 1, 2, 3\}$). -/
noncomputable def stdBasis (a : Fin 4) : Spacetime := EuclideanSpace.single a 1

theorem stdBasis_def (a : Fin 4) : stdBasis a = EuclideanSpace.single a 1 := by rfl

@[simp] theorem stdBasis_apply (a b : Fin 4) : stdBasis a b = if b = a then 1 else 0 := by
  simp [stdBasis_def, EuclideanSpace.single]

/-- Unit future-directed time basis vector $e_0 = (1, 0, 0, 0)$. -/
noncomputable def e₀ : Spacetime := stdBasis 0
/-- First spatial standard basis vector $e_1 = (0, 1, 0, 0)$. -/
noncomputable def e₁ : Spacetime := stdBasis 1
/-- Second spatial standard basis vector $e_2 = (0, 0, 1, 0)$. -/
noncomputable def e₂ : Spacetime := stdBasis 2
/-- Third spatial standard basis vector $e_3 = (0, 0, 0, 1)$. -/
noncomputable def e₃ : Spacetime := stdBasis 3

theorem e₀_def : e₀ = stdBasis 0 := by rfl
theorem e₁_def : e₁ = stdBasis 1 := by rfl
theorem e₂_def : e₂ = stdBasis 2 := by rfl
theorem e₃_def : e₃ = stdBasis 3 := by rfl

@[simp] theorem e₀_apply (a : Fin 4) : e₀ a = if a = 0 then 1 else 0 := by
  rw [e₀_def, stdBasis_apply]
@[simp] theorem e₁_apply (a : Fin 4) : e₁ a = if a = 1 then 1 else 0 := by
  rw [e₁_def, stdBasis_apply]
@[simp] theorem e₂_apply (a : Fin 4) : e₂ a = if a = 2 then 1 else 0 := by
  rw [e₂_def, stdBasis_apply]
@[simp] theorem e₃_apply (a : Fin 4) : e₃ a = if a = 3 then 1 else 0 := by
  rw [e₃_def, stdBasis_apply]

theorem spacetime_eq_sum_stdBasis (x : Spacetime) :
    x = x 0 • e₀ + x 1 • e₁ + x 2 • e₂ + x 3 • e₃ := by ext i; fin_cases i <;> simp

/-- Spatial projection $(x^0, x^1, x^2, x^3) \mapsto (x^1, x^2, x^3) \in \mathbb{R}^3$. -/
def spatialPart (x : Spacetime) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ x i.succ)

theorem spatialPart_def (x : Spacetime) :
    spatialPart x = WithLp.toLp 2 (fun i : Fin 3 ↦ x i.succ) := by rfl
@[simp] theorem spatialPart_apply (x : Spacetime) (i : Fin 3) : spatialPart x i = x i.succ := by
  rfl
@[simp] theorem spatialPart_add (x y : Spacetime) :
    spatialPart (x + y) = spatialPart x + spatialPart y := by ext i; rfl
@[simp] theorem spatialPart_smul (c : ℝ) (x : Spacetime) :
    spatialPart (c • x) = c • spatialPart x := by ext i; rfl
@[simp] theorem spatialPart_e₀ : spatialPart e₀ = 0 := by ext i; fin_cases i <;> simp

/-- Continuous linear equivalence splitting $\mathbb{R}^4 \simeq \mathbb{R} \times \mathbb{R}^3$
into time coordinate $x^0$ and spatial vector $(x^1, x^2, x^3)$. -/
noncomputable def spacetimeSplitCLE : Spacetime ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ (x 0, spatialPart x)
      invFun := fun p ↦ WithLp.toLp 2 (Fin.cases p.1 (fun i ↦ p.2 i))
      map_add' := fun x y ↦ Prod.ext rfl (spatialPart_add x y)
      map_smul' := fun c x ↦ Prod.ext rfl (spatialPart_smul c x)
      left_inv := fun x ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun p ↦ Prod.ext (by simp) (by ext i; simp) }

@[simp] theorem spacetimeSplitCLE_apply (x : Spacetime) :
    spacetimeSplitCLE x = (x 0, spatialPart x) := by rfl
@[simp] theorem spacetimeSplitCLE_symm_apply_zero (t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    spacetimeSplitCLE.symm (t, v) 0 = t := by rfl
@[simp] theorem spacetimeSplitCLE_symm_apply_succ (t : ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : spacetimeSplitCLE.symm (t, v) i.succ = v i := by rfl
theorem spacetimeSplitCLE_e₀ : spacetimeSplitCLE e₀ = (1, 0) := by ext <;> simp
@[simp] theorem spacetimeSplitCLE_symm_one_zero : spacetimeSplitCLE.symm (1, 0) = e₀ := by
  apply spacetimeSplitCLE.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, spacetimeSplitCLE_e₀]
@[simp] theorem spacetimeSplitCLE_symm_split (x : Spacetime) :
    spacetimeSplitCLE.symm (x 0, spatialPart x) = x := spacetimeSplitCLE.symm_apply_apply x

/-- Minkowski bilinear form $\vec{x} \cdot \vec{y} = -x^0 y^0 + \sum_{i=1}^3 x^i y^i$ with
mostly-plus signature $(-, +, +, +)$. -/
def minkowskiInner (x y : Spacetime) : ℝ :=
  -x 0 * y 0 + (x 1 * y 1 + x 2 * y 2 + x 3 * y 3)

theorem minkowskiInner_def (x y : Spacetime) :
    minkowskiInner x y = -x 0 * y 0 + (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) := by rfl

/-- Bridge identifying `minkowskiInner` with `TauCeti.lorentzForm` under `spacetimeSplitCLE`. -/
theorem minkowskiInner_eq_lorentzForm (x y : Spacetime) :
    minkowskiInner x y = TauCeti.lorentzForm (spacetimeSplitCLE x) (spacetimeSplitCLE y) := by
  calc minkowskiInner x y
      = -x 0 * y 0 + (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) := minkowskiInner_def x y
    _ = -(spacetimeSplitCLE x).1 * (spacetimeSplitCLE y).1 +
          ((spatialPart x) 0 * (spatialPart y) 0 + (spatialPart x) 1 * (spatialPart y) 1 +
            (spatialPart x) 2 * (spatialPart y) 2) := by
        simp [spacetimeSplitCLE_apply, spatialPart_apply]
    _ = -(spacetimeSplitCLE x).1 * (spacetimeSplitCLE y).1 +
          @inner ℝ (EuclideanSpace ℝ (Fin 3)) _
            (spacetimeSplitCLE x).2 (spacetimeSplitCLE y).2 := by
        rw [spacetimeSplitCLE_apply, spacetimeSplitCLE_apply,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp [star_trivial]
        ring
    _ = TauCeti.lorentzForm (spacetimeSplitCLE x) (spacetimeSplitCLE y) := by
        rw [TauCeti.lorentzForm_apply]; ring

theorem minkowskiInner_add_left (x y z : Spacetime) :
    minkowskiInner (x + y) z = minkowskiInner x z + minkowskiInner y z := by
  simp only [minkowskiInner_def, PiLp.add_apply]; ring
theorem minkowskiInner_add_right (x y z : Spacetime) :
    minkowskiInner x (y + z) = minkowskiInner x y + minkowskiInner x z := by
  simp only [minkowskiInner_def, PiLp.add_apply]; ring
theorem minkowskiInner_smul_left (c : ℝ) (x y : Spacetime) :
    minkowskiInner (c • x) y = c * minkowskiInner x y := by
  simp only [minkowskiInner_def, PiLp.smul_apply, smul_eq_mul]; ring
theorem minkowskiInner_smul_right (c : ℝ) (x y : Spacetime) :
    minkowskiInner x (c • y) = c * minkowskiInner x y := by
  simp only [minkowskiInner_def, PiLp.smul_apply, smul_eq_mul]; ring
theorem minkowskiInner_comm (x y : Spacetime) : minkowskiInner x y = minkowskiInner y x := by
  simp only [minkowskiInner_def]; ring
@[simp] theorem minkowskiInner_neg_left (x y : Spacetime) :
    minkowskiInner (-x) y = -minkowskiInner x y := by
  simp only [minkowskiInner_def, PiLp.neg_apply]; ring
@[simp] theorem minkowskiInner_neg_right (x y : Spacetime) :
    minkowskiInner x (-y) = -minkowskiInner x y := by
  simp only [minkowskiInner_def, PiLp.neg_apply]; ring
@[simp] theorem minkowskiInner_zero_left (y : Spacetime) : minkowskiInner 0 y = 0 := by
  simp [minkowskiInner_def]
@[simp] theorem minkowskiInner_zero_right (x : Spacetime) : minkowskiInner x 0 = 0 := by
  simp [minkowskiInner_def]
theorem minkowskiInner_sub_left (x y z : Spacetime) :
    minkowskiInner (x - y) z = minkowskiInner x z - minkowskiInner y z := by
  simp only [sub_eq_add_neg, minkowskiInner_add_left, minkowskiInner_neg_left]
theorem minkowskiInner_sub_right (x y z : Spacetime) :
    minkowskiInner x (y - z) = minkowskiInner x y - minkowskiInner x z := by
  simp only [sub_eq_add_neg, minkowskiInner_add_right, minkowskiInner_neg_right]
theorem minkowskiInner_stdBasis (a b : Fin 4) :
    minkowskiInner (stdBasis a) (stdBasis b) =
      if a = b then (if a = 0 then -1 else 1) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [minkowskiInner_def]
@[simp] theorem minkowskiInner_e₀_self : minkowskiInner e₀ e₀ = -1 := by simp [minkowskiInner_def]
@[simp] theorem minkowskiInner_e₁_self : minkowskiInner e₁ e₁ = 1 := by simp [minkowskiInner_def]
@[simp] theorem minkowskiInner_e₂_self : minkowskiInner e₂ e₂ = 1 := by simp [minkowskiInner_def]
@[simp] theorem minkowskiInner_e₃_self : minkowskiInner e₃ e₃ = 1 := by simp [minkowskiInner_def]

/-- Nondegeneracy of the Minkowski bilinear form on $\mathbb{R}^4$. -/
theorem minkowskiInner_eq_zero_iff (x : Spacetime) :
    (∀ y, minkowskiInner x y = 0) ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl y; exact minkowskiInner_zero_left y⟩
  ext i; fin_cases i
  · simpa [minkowskiInner_def] using h e₀
  · simpa [minkowskiInner_def] using h e₁
  · simpa [minkowskiInner_def] using h e₂
  · simpa [minkowskiInner_def] using h e₃

/-- A vector $v \in \mathbb{R}^4$ is timelike when $v \cdot v < 0$. -/
def IsTimelikeVec (v : Spacetime) : Prop := minkowskiInner v v < 0
@[simp] theorem isTimelikeVec_iff (v : Spacetime) : IsTimelikeVec v ↔ minkowskiInner v v < 0 :=
  Iff.rfl

/-- A vector $v \in \mathbb{R}^4$ is spacelike when $0 < v \cdot v$. -/
def IsSpacelikeVec (v : Spacetime) : Prop := 0 < minkowskiInner v v
@[simp] theorem isSpacelikeVec_iff (v : Spacetime) : IsSpacelikeVec v ↔ 0 < minkowskiInner v v :=
  Iff.rfl

/-- Diagonal Minkowski metric matrix $\eta = \mathrm{diag}(-1, 1, 1, 1)$. -/
def minkowskiEta : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]
theorem minkowskiEta_def : minkowskiEta = Matrix.diagonal ![-1, 1, 1, 1] := by rfl
@[simp] theorem minkowskiEta_transpose : minkowskiEtaᵀ = minkowskiEta := by simp [minkowskiEta_def]
@[simp] theorem minkowskiEta_mul_self : minkowskiEta * minkowskiEta = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiEta_def]
@[simp] theorem det_minkowskiEta : minkowskiEta.det = -1 := by
  simp [minkowskiEta_def, Matrix.det_diagonal, Fin.prod_univ_four]

/-- Matrix representation $\vec{x} \cdot \vec{y} = x^T \eta y$ of the Minkowski inner product. -/
theorem minkowskiInner_eq_dotProduct (x y : Spacetime) :
    minkowskiInner x y = dotProduct x.ofLp (minkowskiEta *ᵥ y.ofLp) := by
  simp [minkowskiInner_def, minkowskiEta_def, dotProduct, Fin.sum_univ_four,
    Matrix.mulVec_diagonal]; ring

/-! ### Full, Orthochronous, and Restricted Lorentz Groups -/

/-- Matrix condition $M^T \eta M = \eta$ characterizing $4 \times 4$ Lorentz matrices. -/
def IsLorentzMatrix (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Mᵀ * minkowskiEta * M = minkowskiEta
@[simp] theorem isLorentzMatrix_iff (M : Matrix (Fin 4) (Fin 4) ℝ) :
    IsLorentzMatrix M ↔ Mᵀ * minkowskiEta * M = minkowskiEta := Iff.rfl

theorem IsLorentzMatrix.det_sq_eq_one {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzMatrix M) :
    M.det ^ 2 = 1 := by
  have hd := congrArg Matrix.det hM
  simp only [Matrix.det_mul, Matrix.det_transpose, det_minkowskiEta] at hd; nlinarith

theorem IsLorentzMatrix.det_eq_one_or_neg_one {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : IsLorentzMatrix M) : M.det = 1 ∨ M.det = -1 := sq_eq_one_iff.mp hM.det_sq_eq_one
theorem IsLorentzMatrix.isUnit_det {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzMatrix M) :
    IsUnit M.det := by rcases hM.det_eq_one_or_neg_one with h | h <;> simp [h]

theorem IsLorentzMatrix.inv_mul_self {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzMatrix M) :
    (minkowskiEta * Mᵀ * minkowskiEta) * M = 1 := by
  calc (minkowskiEta * Mᵀ * minkowskiEta) * M
      = minkowskiEta * (Mᵀ * minkowskiEta * M) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hM, minkowskiEta_mul_self]

theorem IsLorentzMatrix.self_mul_inv {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzMatrix M) :
    M * (minkowskiEta * Mᵀ * minkowskiEta) = 1 := mul_eq_one_comm.mp hM.inv_mul_self
theorem IsLorentzMatrix.one : IsLorentzMatrix 1 := by simp

theorem IsLorentzMatrix.mul {M N : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : IsLorentzMatrix M) (hN : IsLorentzMatrix N) : IsLorentzMatrix (M * N) := by
  rw [isLorentzMatrix_iff, Matrix.transpose_mul]
  calc Nᵀ * Mᵀ * minkowskiEta * (M * N)
      = Nᵀ * (Mᵀ * minkowskiEta * M) * N := by simp only [Matrix.mul_assoc]
    _ = minkowskiEta := by rw [hM, hN]

@[simp] private theorem cle_one_apply (x : Spacetime) :
    (1 : Spacetime ≃L[ℝ] Spacetime) x = x := rfl
@[simp] private theorem cle_mul_apply (A B : Spacetime ≃L[ℝ] Spacetime) (x : Spacetime) :
    (A * B) x = A (B x) := rfl

/-- The full Lorentz group $L = \mathrm{O}(1, 3)$ of linear automorphisms of $\mathbb{R}^4$
preserving `minkowskiInner`. -/
@[expose] def LorentzGroup4 : Subgroup (Spacetime ≃L[ℝ] Spacetime) where
  carrier := { Λ | ∀ x y, minkowskiInner (Λ x) (Λ y) = minkowskiInner x y }
  one_mem' _ _ := rfl
  mul_mem' {A B} hA hB x y := (hA (B x) (B y)).trans (hB x y)
  inv_mem' {A} hA x y := by
    change minkowskiInner (A.symm x) (A.symm y) = minkowskiInner x y
    simpa using (hA (A.symm x) (A.symm y)).symm

@[simp] theorem mem_lorentzGroup4_iff (Λ : Spacetime ≃L[ℝ] Spacetime) :
    Λ ∈ LorentzGroup4 ↔ ∀ x y, minkowskiInner (Λ x) (Λ y) = minkowskiInner x y := Iff.rfl
theorem lorentzGroup4_one_apply (x : Spacetime) :
    ((1 : LorentzGroup4) : Spacetime → Spacetime) x = x := by rfl
theorem lorentzGroup4_mul_apply (Λ₁ Λ₂ : LorentzGroup4) (x : Spacetime) :
    ((Λ₁ * Λ₂ : LorentzGroup4) : Spacetime → Spacetime) x =
      (Λ₁ : Spacetime → Spacetime) ((Λ₂ : Spacetime → Spacetime) x) := by rfl
theorem lorentzGroup4_inv_apply_self (Λ : LorentzGroup4) (x : Spacetime) :
    (Λ : Spacetime ≃L[ℝ] Spacetime).symm ((Λ : Spacetime ≃L[ℝ] Spacetime) x) = x :=
  (Λ : Spacetime ≃L[ℝ] Spacetime).symm_apply_apply x
theorem lorentzGroup4_apply_inv_self (Λ : LorentzGroup4) (x : Spacetime) :
    (Λ : Spacetime ≃L[ℝ] Spacetime) ((Λ : Spacetime ≃L[ℝ] Spacetime).symm x) = x :=
  (Λ : Spacetime ≃L[ℝ] Spacetime).apply_symm_apply x
theorem lorentzGroup4_map_minkowskiInner (Λ : LorentzGroup4) (x y : Spacetime) :
    minkowskiInner ((Λ : Spacetime → Spacetime) x) ((Λ : Spacetime → Spacetime) y) =
      minkowskiInner x y := Λ.2 x y
theorem lorentzGroup4_isTimelikeVec_iff (Λ : LorentzGroup4) (v : Spacetime) :
    IsTimelikeVec ((Λ : Spacetime ≃L[ℝ] Spacetime) v) ↔ IsTimelikeVec v := by
  change minkowskiInner (Λ.1 v) (Λ.1 v) < 0 ↔ minkowskiInner v v < 0; rw [Λ.2 v v]
theorem lorentzGroup4_isSpacelikeVec_iff (Λ : LorentzGroup4) (v : Spacetime) :
    IsSpacelikeVec ((Λ : Spacetime ≃L[ℝ] Spacetime) v) ↔ IsSpacelikeVec v := by
  change 0 < minkowskiInner (Λ.1 v) (Λ.1 v) ↔ 0 < minkowskiInner v v; rw [Λ.2 v v]

private noncomputable def spacetimeBasis : Module.Basis (Fin 4) ℝ Spacetime :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
private theorem spacetimeBasis_apply (i : Fin 4) : spacetimeBasis i = stdBasis i := by
  simp [spacetimeBasis, stdBasis_def]
private theorem spacetimeBasis_repr (x : Spacetime) (i : Fin 4) :
    spacetimeBasis.repr x i = x i := by simp [spacetimeBasis]

/-- Standard $4 \times 4$ matrix representation of $\Lambda \in L$ in the basis
$\{e_0, e_1, e_2, e_3\}$. -/
noncomputable def lorentzToMatrix (Λ : LorentzGroup4) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix spacetimeBasis spacetimeBasis (Λ : Spacetime ≃L[ℝ] Spacetime).toLinearMap

theorem lorentzToMatrix_def (Λ : LorentzGroup4) :
    lorentzToMatrix Λ = Matrix.of fun i j ↦ (Λ : Spacetime → Spacetime) (stdBasis j) i := by
  ext i j
  simp [lorentzToMatrix, LinearMap.toMatrix_apply, spacetimeBasis_apply, spacetimeBasis_repr]
@[simp] theorem lorentzToMatrix_apply (Λ : LorentzGroup4) (i j : Fin 4) :
    lorentzToMatrix Λ i j = (Λ : Spacetime ≃L[ℝ] Spacetime) (stdBasis j) i := by
  rw [lorentzToMatrix_def, Matrix.of_apply]; rfl
@[simp] theorem lorentzToMatrix_one : lorentzToMatrix 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem lorentzToMatrix_mul (Λ₁ Λ₂ : LorentzGroup4) :
    lorentzToMatrix (Λ₁ * Λ₂) = lorentzToMatrix Λ₁ * lorentzToMatrix Λ₂ :=
  LinearMap.toMatrix_comp spacetimeBasis spacetimeBasis spacetimeBasis
    (Λ₁ : Spacetime ≃L[ℝ] Spacetime).toLinearMap (Λ₂ : Spacetime ≃L[ℝ] Spacetime).toLinearMap

theorem lorentzToMatrix_injective : Function.Injective lorentzToMatrix := by
  intro Λ₁ Λ₂ h; ext x i
  exact congrArg (fun f : Spacetime →ₗ[ℝ] Spacetime ↦ f x i)
    ((LinearMap.toMatrix spacetimeBasis spacetimeBasis).injective h)

@[simp] theorem det_lorentzToMatrix (Λ : LorentzGroup4) :
    (lorentzToMatrix Λ).det = LinearMap.det (Λ : Spacetime ≃L[ℝ] Spacetime).toLinearMap := by
  simp [lorentzToMatrix]

theorem lorentzToMatrix_mulVec (Λ : LorentzGroup4) (x : Spacetime) :
    lorentzToMatrix Λ *ᵥ x.ofLp = ((Λ : Spacetime → Spacetime) x).ofLp := by
  have h := LinearMap.toMatrix_mulVec_repr spacetimeBasis spacetimeBasis
    (Λ : Spacetime ≃L[ℝ] Spacetime).toLinearMap x
  rw [show ⇑(spacetimeBasis.repr x) = x.ofLp from funext (spacetimeBasis_repr x)] at h
  rw [lorentzToMatrix, h]; ext i; exact spacetimeBasis_repr _ i

theorem isLorentzMatrix_lorentzToMatrix (Λ : LorentzGroup4) :
    IsLorentzMatrix (lorentzToMatrix Λ) := by
  rw [isLorentzMatrix_iff]; ext i j
  have h := lorentzGroup4_map_minkowskiInner Λ (stdBasis i) (stdBasis j)
  rw [minkowskiInner_eq_dotProduct, minkowskiInner_eq_dotProduct, ← lorentzToMatrix_mulVec,
    ← lorentzToMatrix_mulVec] at h
  have hcol : ∀ k, (stdBasis k).ofLp = Pi.single k (1 : ℝ) := by
    intro k; ext r; simp [stdBasis_def, EuclideanSpace.single, Pi.single_apply]
  rw [hcol i, hcol j, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
  have hlhs : dotProduct ((lorentzToMatrix Λ).col i)
      (minkowskiEta *ᵥ (lorentzToMatrix Λ).col j) =
      ((lorentzToMatrix Λ)ᵀ * minkowskiEta * lorentzToMatrix Λ) i j := by
    simp [Matrix.mul_apply, dotProduct, Fin.sum_univ_four, Matrix.mulVec_eq_sum, minkowskiEta_def]
  exact hlhs.symm.trans (h.trans (by simp))

theorem det_lorentzToMatrix_sq (Λ : LorentzGroup4) : (lorentzToMatrix Λ).det ^ 2 = 1 :=
  (isLorentzMatrix_lorentzToMatrix Λ).det_sq_eq_one

theorem lorentzToMatrix_inv (Λ : LorentzGroup4) :
    lorentzToMatrix Λ⁻¹ = minkowskiEta * (lorentzToMatrix Λ)ᵀ * minkowskiEta :=
  left_inv_eq_right_inv
    (by rw [← lorentzToMatrix_mul, inv_mul_cancel, lorentzToMatrix_one])
    (isLorentzMatrix_lorentzToMatrix Λ).self_mul_inv

/-- Construct a Lorentz transformation in `LorentzGroup4` from a matrix satisfying
$M^T \eta M = \eta$. -/
noncomputable def lorentzOfMatrix (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : IsLorentzMatrix M) :
    LorentzGroup4 :=
  ⟨LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := Matrix.toLin spacetimeBasis spacetimeBasis M
      invFun := Matrix.toLin spacetimeBasis spacetimeBasis (minkowskiEta * Mᵀ * minkowskiEta)
      left_inv := fun x ↦ by
        simpa [hM.inv_mul_self] using LinearMap.congr_fun
          (Matrix.toLin_mul spacetimeBasis spacetimeBasis spacetimeBasis
            (minkowskiEta * Mᵀ * minkowskiEta) M).symm x
      right_inv := fun x ↦ by
        simpa [hM.self_mul_inv] using LinearMap.congr_fun
          (Matrix.toLin_mul spacetimeBasis spacetimeBasis spacetimeBasis
            M (minkowskiEta * Mᵀ * minkowskiEta)).symm x },
    fun x y ↦ by
      have hvec (z : Spacetime) :
          ((Matrix.toLin spacetimeBasis spacetimeBasis M) z).ofLp = M *ᵥ z.ofLp := by
        ext i
        have hz := congrArg (fun v : Spacetime ↦ v i)
          (Matrix.toLin_apply spacetimeBasis spacetimeBasis M z)
        rw [show ⇑(spacetimeBasis.repr z) = z.ofLp from funext (spacetimeBasis_repr z)] at hz
        fin_cases i <;> simpa [Fin.sum_univ_four, spacetimeBasis_apply] using hz
      change minkowskiInner ((Matrix.toLin spacetimeBasis spacetimeBasis M) x)
        ((Matrix.toLin spacetimeBasis spacetimeBasis M) y) = minkowskiInner x y
      have hquad : dotProduct (M *ᵥ x.ofLp) (minkowskiEta *ᵥ (M *ᵥ y.ofLp)) =
          dotProduct x.ofLp ((Mᵀ * minkowskiEta * M) *ᵥ y.ofLp) := by
        simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_four]; ring
      rw [minkowskiInner_eq_dotProduct, minkowskiInner_eq_dotProduct, hvec x, hvec y, hquad, hM]⟩

@[simp] theorem lorentzToMatrix_lorentzOfMatrix (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : IsLorentzMatrix M) : lorentzToMatrix (lorentzOfMatrix M hM) = M := by
  simp [lorentzToMatrix, lorentzOfMatrix]
@[simp] theorem lorentzOfMatrix_lorentzToMatrix (Λ : LorentzGroup4) :
    lorentzOfMatrix (lorentzToMatrix Λ) (isLorentzMatrix_lorentzToMatrix Λ) = Λ :=
  lorentzToMatrix_injective (by simp)
@[simp] theorem lorentzOfMatrix_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : IsLorentzMatrix M)
    (x : Spacetime) (i : Fin 4) :
    (lorentzOfMatrix M hM : Spacetime ≃L[ℝ] Spacetime) x i = (M *ᵥ x.ofLp) i := by
  simpa [lorentzToMatrix_lorentzOfMatrix] using
    (congrFun (lorentzToMatrix_mulVec (lorentzOfMatrix M hM) x) i).symm

/-- For every $\Lambda \in L$, the time-time matrix entry $(\Lambda e_0)^0$ satisfies
$((\Lambda e_0)^0)^2 \ge 1$. -/
theorem one_le_time_entry_sq (Λ : LorentzGroup4) :
    1 ≤ ((Λ : Spacetime → Spacetime) e₀ 0) ^ 2 := by
  have h := lorentzGroup4_map_minkowskiInner Λ e₀ e₀
  rw [minkowskiInner_e₀_self, minkowskiInner_def] at h
  set v := (Λ : Spacetime → Spacetime) e₀
  nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

theorem time_entry_le_neg_one_or_one_le (Λ : LorentzGroup4) :
    (Λ : Spacetime → Spacetime) e₀ 0 ≤ -1 ∨ 1 ≤ (Λ : Spacetime → Spacetime) e₀ 0 := by
  by_cases hpos : 0 ≤ (Λ : Spacetime → Spacetime) e₀ 0 <;>
    [right; left] <;> nlinarith [one_le_time_entry_sq Λ]

theorem time_entry_ne_zero (Λ : LorentzGroup4) : (Λ : Spacetime → Spacetime) e₀ 0 ≠ 0 := by
  rcases time_entry_le_neg_one_or_one_le Λ with h | h <;> linarith

/-- Subspace topology on `LorentzGroup4` induced by its $4 \times 4$ matrix embedding. -/
noncomputable instance instTopologicalSpaceLorentzGroup4 : TopologicalSpace LorentzGroup4 :=
  TopologicalSpace.induced lorentzToMatrix inferInstance

theorem continuous_lorentzToMatrix : Continuous lorentzToMatrix := continuous_induced_dom

theorem continuous_lorentzGroup4_iff {X : Type*} [TopologicalSpace X] {f : X → LorentzGroup4} :
    Continuous f ↔ Continuous (lorentzToMatrix ∘ f) := continuous_induced_rng

/-- Topological group structure on `LorentzGroup4`. -/
instance instIsTopologicalGroupLorentzGroup4 : IsTopologicalGroup LorentzGroup4 where
  continuous_mul := by
    rw [continuous_lorentzGroup4_iff,
      show (lorentzToMatrix ∘ fun p : LorentzGroup4 × LorentzGroup4 ↦ p.1 * p.2) =
        fun p ↦ lorentzToMatrix p.1 * lorentzToMatrix p.2 from
        funext fun p ↦ lorentzToMatrix_mul p.1 p.2]
    exact (continuous_lorentzToMatrix.comp continuous_fst).mul
      (continuous_lorentzToMatrix.comp continuous_snd)
  continuous_inv := by
    rw [continuous_lorentzGroup4_iff, show (lorentzToMatrix ∘ Inv.inv) =
      fun Λ : LorentzGroup4 ↦ minkowskiEta * (lorentzToMatrix Λ)ᵀ * minkowskiEta from
      funext lorentzToMatrix_inv]
    exact (continuous_const.mul continuous_lorentzToMatrix.matrix_transpose).mul continuous_const

private noncomputable def orthochronousToMostowFun (Λ : LorentzGroup4)
    (hΛ : 0 < (Λ : Spacetime → Spacetime) e₀ 0) : TauCeti.Mostow.LorentzGroup 2 where
  toLinearEquiv := spacetimeSplitCLE.symm.toLinearEquiv.trans
    ((Λ : Spacetime ≃L[ℝ] Spacetime).toLinearEquiv.trans spacetimeSplitCLE.toLinearEquiv)
  map_lorentzForm' u v := by
    have h := lorentzGroup4_map_minkowskiInner Λ
      (spacetimeSplitCLE.symm u) (spacetimeSplitCLE.symm v)
    rw [minkowskiInner_eq_lorentzForm, minkowskiInner_eq_lorentzForm] at h; simpa using h
  time_pos' := by simpa [spacetimeSplitCLE_symm_one_zero] using hΛ

@[simp] private theorem orthochronousToMostowFun_apply (Λ : LorentzGroup4)
    (hΛ : 0 < (Λ : Spacetime → Spacetime) e₀ 0) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    orthochronousToMostowFun Λ hΛ p =
      spacetimeSplitCLE ((Λ : Spacetime ≃L[ℝ] Spacetime) (spacetimeSplitCLE.symm p)) := rfl

/-- The orthochronous Lorentz subgroup $L^\uparrow = \{\Lambda \in L \mid (\Lambda e_0)^0 > 0\}$. -/
@[expose] def OrthochronousLorentzGroup4 : Subgroup LorentzGroup4 where
  carrier := { Λ | 0 < (Λ : Spacetime → Spacetime) e₀ 0 }
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    simpa [spacetimeSplitCLE_symm_one_zero] using
      (orthochronousToMostowFun A hA * orthochronousToMostowFun B hB).time_pos'
  inv_mem' {A} hA := by
    have h := (orthochronousToMostowFun A hA)⁻¹.time_pos'
    have heq : ((orthochronousToMostowFun A hA)⁻¹ (1, 0)).1 =
        ((A⁻¹ : LorentzGroup4) : Spacetime → Spacetime) e₀ 0 := by
      change (spacetimeSplitCLE (((A⁻¹ : LorentzGroup4) : Spacetime → Spacetime)
        (spacetimeSplitCLE.symm (1, 0)))).1 = _
      rw [spacetimeSplitCLE_symm_one_zero, spacetimeSplitCLE_apply]
    rwa [heq] at h

/-- Group instance on the subtype of orthochronous Lorentz transformations. -/
instance instGroupOrthochronousSubtype :
    Group { Λ : LorentzGroup4 // 0 < (Λ : Spacetime → Spacetime) e₀ 0 } :=
  inferInstanceAs (Group OrthochronousLorentzGroup4)

private noncomputable def mostowToLorentz4 (A : TauCeti.Mostow.LorentzGroup 2) : LorentzGroup4 :=
  ⟨spacetimeSplitCLE.trans (A.toContinuousLinearEquiv.trans spacetimeSplitCLE.symm),
    fun x y ↦ by
      rw [minkowskiInner_eq_lorentzForm, minkowskiInner_eq_lorentzForm]
      simpa using A.map_lorentzForm (spacetimeSplitCLE x) (spacetimeSplitCLE y)⟩

@[simp] private theorem mostowToLorentz4_apply (A : TauCeti.Mostow.LorentzGroup 2) (x : Spacetime) :
    (mostowToLorentz4 A : Spacetime ≃L[ℝ] Spacetime) x =
      spacetimeSplitCLE.symm (A (spacetimeSplitCLE x)) := by simp [mostowToLorentz4]

private theorem mostowToLorentz4_time_pos (A : TauCeti.Mostow.LorentzGroup 2) :
    0 < (mostowToLorentz4 A : Spacetime → Spacetime) e₀ 0 := by
  change 0 < (mostowToLorentz4 A : Spacetime ≃L[ℝ] Spacetime) e₀ 0
  rw [mostowToLorentz4_apply, spacetimeSplitCLE_e₀, ← Prod.eta (A (1, 0)),
    spacetimeSplitCLE_symm_apply_zero]
  exact A.time_pos'

/-- Isomorphism identifying orthochronous Lorentz transformations on $\mathbb{R}^4$ with
`TauCeti.Mostow.LorentzGroup 2`. -/
noncomputable def orthochronousToMostow :
    { Λ : LorentzGroup4 // 0 < (Λ : Spacetime → Spacetime) e₀ 0 } ≃*
      TauCeti.Mostow.LorentzGroup 2 where
  toFun Λ := orthochronousToMostowFun Λ.1 Λ.2
  invFun A := ⟨mostowToLorentz4 A, mostowToLorentz4_time_pos A⟩
  left_inv Λ := by ext x i; simp
  right_inv A := by apply TauCeti.Mostow.LorentzGroup.ext; ext p <;> simp
  map_mul' Λ₁ Λ₂ := by
    apply TauCeti.Mostow.LorentzGroup.ext; refine LinearEquiv.ext fun p ↦ ?_
    change spacetimeSplitCLE
        (((Λ₁ * Λ₂).1 : Spacetime ≃L[ℝ] Spacetime) (spacetimeSplitCLE.symm p)) =
      spacetimeSplitCLE ((Λ₁.1 : Spacetime ≃L[ℝ] Spacetime)
        (spacetimeSplitCLE.symm (spacetimeSplitCLE
          ((Λ₂.1 : Spacetime ≃L[ℝ] Spacetime) (spacetimeSplitCLE.symm p)))))
    rw [ContinuousLinearEquiv.symm_apply_apply]; rfl

theorem orthochronousToMostow_apply
    (Λ : { Λ : LorentzGroup4 // 0 < (Λ : Spacetime → Spacetime) e₀ 0 })
    (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    orthochronousToMostow Λ p =
      spacetimeSplitCLE ((Λ.1 : Spacetime → Spacetime) (spacetimeSplitCLE.symm p)) := by rfl

theorem orthochronousToMostow_symm_apply
    (A : TauCeti.Mostow.LorentzGroup 2) (x : Spacetime) :
    ((orthochronousToMostow.symm A).1 : Spacetime ≃L[ℝ] Spacetime) x =
      spacetimeSplitCLE.symm (A (spacetimeSplitCLE x)) := mostowToLorentz4_apply A x

/-- The restricted Lorentz group $L_+^\uparrow = \mathrm{SO}^+(1, 3)$ of proper orthochronous
Lorentz transformations. -/
@[expose] def RestrictedLorentzGroup4 : Subgroup LorentzGroup4 where
  carrier := { Λ | LinearMap.det (Λ : Spacetime ≃L[ℝ] Spacetime).toLinearMap = 1 ∧
    0 < (Λ : Spacetime → Spacetime) e₀ 0 }
  one_mem' := ⟨LinearMap.det_id, by simp⟩
  mul_mem' {A B} hA hB := ⟨by
    simp only [← det_lorentzToMatrix, lorentzToMatrix_mul, Matrix.det_mul] at hA hB ⊢
    rw [hA.1, hB.1, mul_one], OrthochronousLorentzGroup4.mul_mem hA.2 hB.2⟩
  inv_mem' {A} hA := ⟨by
    have hmul : (lorentzToMatrix A⁻¹).det * (lorentzToMatrix A).det = 1 := by
      rw [← Matrix.det_mul, ← lorentzToMatrix_mul, inv_mul_cancel, lorentzToMatrix_one,
        Matrix.det_one]
    rw [det_lorentzToMatrix, det_lorentzToMatrix, hA.1, mul_one] at hmul; exact hmul,
    OrthochronousLorentzGroup4.inv_mem hA.2⟩

@[simp] theorem mem_restrictedLorentzGroup4_iff (Λ : LorentzGroup4) :
    Λ ∈ RestrictedLorentzGroup4 ↔
      LinearMap.det (Λ : Spacetime ≃L[ℝ] Spacetime).toLinearMap = 1 ∧
        0 < (Λ : Spacetime → Spacetime) e₀ 0 := Iff.rfl

/-- Embed a spatial orthogonal transformation $U \in \mathrm{O}(3)$ into `LorentzGroup4` acting as
$(x^0, \vec{x}) \mapsto (x^0, U \vec{x})$. -/
noncomputable def ofSpatialOrthogonal
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) : LorentzGroup4 :=
  (orthochronousToMostow.symm (TauCeti.Mostow.LorentzGroup.ofOrthogonal U)).1

theorem ofSpatialOrthogonal_def (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ofSpatialOrthogonal U =
      (orthochronousToMostow.symm (TauCeti.Mostow.LorentzGroup.ofOrthogonal U)).1 := by rfl
@[simp] theorem ofSpatialOrthogonal_apply_zero
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (x : Spacetime) :
    (ofSpatialOrthogonal U : Spacetime ≃L[ℝ] Spacetime) x 0 = x 0 := by
  rw [ofSpatialOrthogonal_def, orthochronousToMostow_symm_apply]; simp
@[simp] theorem spatialPart_ofSpatialOrthogonal
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (x : Spacetime) :
    spatialPart ((ofSpatialOrthogonal U : Spacetime ≃L[ℝ] Spacetime) x) = U (spatialPart x) := by
  ext i; rw [ofSpatialOrthogonal_def, orthochronousToMostow_symm_apply]; simp
@[simp] theorem ofSpatialOrthogonal_apply_succ
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (x : Spacetime) (i : Fin 3) :
    (ofSpatialOrthogonal U : Spacetime ≃L[ℝ] Spacetime) x i.succ = U (spatialPart x) i :=
  congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) (spatialPart_ofSpatialOrthogonal U x)
@[simp] theorem ofSpatialOrthogonal_mul
    (U₁ U₂ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ofSpatialOrthogonal (U₁.trans U₂) = ofSpatialOrthogonal U₂ * ofSpatialOrthogonal U₁ := by
  ext x i; refine Fin.cases ?_ ?_ i <;> simp

theorem det_ofSpatialOrthogonal (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det (ofSpatialOrthogonal U : Spacetime ≃L[ℝ] Spacetime).toLinearMap =
      LinearMap.det U.toLinearMap := by
  rw [← det_lorentzToMatrix]
  let b3 : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b3 U.toLinearMap, Matrix.det_succ_row_zero (n := 3),
    Fin.sum_univ_four]
  have hsub : (lorentzToMatrix (ofSpatialOrthogonal U)).submatrix Fin.succ Fin.succ =
      LinearMap.toMatrix b3 b3 U.toLinearMap := by
    ext i j
    have hsp : spatialPart (stdBasis j.succ) = b3 j := by
      ext k; fin_cases k <;> fin_cases j <;> simp [b3, EuclideanSpace.single]
    simp [Matrix.submatrix_apply, hsp, LinearMap.toMatrix_apply, b3]
  simp [hsub]

/-- Embed a proper spatial rotation $U \in \mathrm{SO}(3)$ into `RestrictedLorentzGroup4`. -/
noncomputable def ofSpatialSpecialOrthogonal
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hU : LinearMap.det U.toLinearMap = 1) : RestrictedLorentzGroup4 :=
  ⟨ofSpatialOrthogonal U, det_ofSpatialOrthogonal U ▸ hU, by simp⟩

@[simp] theorem coe_ofSpatialSpecialOrthogonal
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hU : LinearMap.det U.toLinearMap = 1) :
    (ofSpatialSpecialOrthogonal U hU : LorentzGroup4) = ofSpatialOrthogonal U := by rfl

/-- Spatial rotation of $\mathbb{R}^3$ by angle $\theta$ in the $(x^1, x^2)$-plane (about the
$x^3$-axis). -/
noncomputable def rot01Iso (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.isometryOfInner
    { toFun := fun v ↦ WithLp.toLp 2
        ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1, v 2]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }
    (fun u v ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Fin.sum_univ_three, star_trivial]; dsimp
      linear_combination (u 0 * v 0 + u 1 * v 1) * Real.cos_sq_add_sin_sq θ)
  |>.toLinearIsometryEquiv rfl

@[simp] theorem rot01Iso_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rot01Iso θ v = WithLp.toLp 2
      ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1, v 2] := by
  rfl

theorem det_rot01Iso (θ : ℝ) : LinearMap.det (rot01Iso θ).toLinearMap = 1 := by
  let b3 : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b3 (rot01Iso θ).toLinearMap, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, b3]
  simp [rot01Iso_apply, EuclideanSpace.single]
  linear_combination Real.cos_sq_add_sin_sq θ

end Papers.arxiv_2303_00156
