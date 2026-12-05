module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudra Kamat, "On Simultaneous Symplectic
   Diagonalization in the sense of Williamson's Theorem", arXiv:2308.00601,
   https://arxiv.org/abs/2308.00601v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymplecticEigenvalues
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.Geometry.Symplectic.Darboux.EuclideanBasis
public import TauCeti.Geometry.Symplectic.Hamiltonian.Quadratic
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.Restrict
public import TauCeti.LinearAlgebra.BilinearForm.Complexification
public import TauCeti.LinearAlgebra.Complex.Conjugation

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Shared Definitions and Symplectic Linear-Algebra Bridges for `arXiv:2308.00601`

Shared carrier bridges, skew-adjoint quadratic-form endomorphisms, complexification helpers,
coordinate equivalences, and Darboux-basis gluing APIs for the formalization of Rudra Kamat,
*"On Simultaneous Symplectic Diagonalization in the sense of Williamson's Theorem"*
(`arXiv:2308.00601`, submitted 2023-07-05).

## Main declarations

* `Papers.arxiv_2308_00601.orthogonalEndGroup`, `Papers.arxiv_2308_00601.symplecticEndGroup`,
  `Papers.arxiv_2308_00601.orthosymplecticEndGroup`: orthogonal, symplectic, and
  orthosymplectic automorphism subgroups of `V ≃ₗ[ℝ] V`.
* `Papers.arxiv_2308_00601.darbouxSumEquiv`, `Papers.arxiv_2308_00601.stdCoordEquiv`,
  `Papers.arxiv_2308_00601.matrixSymplecticForm`,
  `Papers.arxiv_2308_00601.stdComplexStructure`: bridges between abstract Darboux bases,
  `TauCeti.stdSymplecticForm`, and `Matrix.symplecticJ n` on `Fin n ⊕ Fin n → ℝ`.
* `Papers.arxiv_2308_00601.assocForm`, `Papers.arxiv_2308_00601.skewEnd`,
  `Papers.arxiv_2308_00601.hamEnd`: symmetric bilinear form `A(v, w) = ½ (f(v+w) - f(v) - f(w))`
  and the paper's `ω`-skew-adjoint operator `F` defined by `A(v, w) = ω(v, F w)` alongside its
  negation `-F = ½ ω.hamiltonianEnd f`.
* `Papers.arxiv_2308_00601.complexSymplectic`, `Papers.arxiv_2308_00601.complexAssoc`,
  `Papers.arxiv_2308_00601.complexSkewEnd`: `ℂ`-linear extensions to `ℂ ⊗[ℝ] V`.
* `Papers.arxiv_2308_00601.joinDarbouxBasis`: concatenation of Darboux bases along a symplectic
  subspace splitting `V = W ⊕ W^ω`.

## Source correspondence

* Section 1 (`re1` L21–30, L32–42) and Section 2 (`back`, L58–87, L204–219).

## Formalization notes

See `Papers/arxiv_2308_00601/README.md` (`## Formalization Notes`) for the sign discrepancy between
`A(v, w) = ω(v, F w)` and Remark `re1` (`J_{2n} M_A` vs `-J_{2n} M_A`).
-/

public section

noncomputable section

open Module TauCeti TauCeti.SymplecticForm
open scoped BigOperators InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2308_00601

/-! ### 1. Orthogonal, Symplectic, and Orthosymplectic Automorphism Groups -/

section Groups

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The orthogonal group `O(V)` as a subgroup of `V ≃ₗ[ℝ] V` preserving `⟪·, ·⟫_ℝ`. -/
def orthogonalEndGroup : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {U | ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, y⟫_ℝ}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb x y := by
    change ⟪a (b x), a (b y)⟫_ℝ = ⟪x, y⟫_ℝ
    exact (ha (b x) (b y)).trans (hb x y)
  inv_mem' {a} ha x y := by
    change ⟪a.symm x, a.symm y⟫_ℝ = ⟪x, y⟫_ℝ
    simpa [LinearEquiv.apply_symm_apply] using (ha (a.symm x) (a.symm y)).symm

@[simp]
theorem mem_orthogonalEndGroup_iff {U : V ≃ₗ[ℝ] V} :
    U ∈ orthogonalEndGroup V ↔ ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rfl

end Groups

section SymplecticGroups

/-- The symplectic group `Sp(V, ω)` as a subgroup of `V ≃ₗ[ℝ] V` preserving `ω`. -/
def symplecticEndGroup {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : SymplecticForm V) : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {S | ∀ x y, ω (S x) (S y) = ω x y}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb x y := by
    change ω (a (b x)) (a (b y)) = ω x y
    exact (ha (b x) (b y)).trans (hb x y)
  inv_mem' {a} ha x y := by
    change ω (a.symm x) (a.symm y) = ω x y
    simpa [LinearEquiv.apply_symm_apply] using (ha (a.symm x) (a.symm y)).symm

@[simp]
theorem mem_symplecticEndGroup_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : SymplecticForm V} {S : V ≃ₗ[ℝ] V} :
    S ∈ symplecticEndGroup ω ↔ ∀ x y, ω (S x) (S y) = ω x y := by
  rfl

/-- The orthosymplectic group `OrSp(V, ω)` as the intersection `O(V) ⊓ Sp(V, ω)`. -/
def orthosymplecticEndGroup {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ω : SymplecticForm V) : Subgroup (V ≃ₗ[ℝ] V) :=
  orthogonalEndGroup V ⊓ symplecticEndGroup ω

@[simp]
theorem mem_orthosymplecticEndGroup_iff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ω : SymplecticForm V} {S : V ≃ₗ[ℝ] V} :
    S ∈ orthosymplecticEndGroup ω ↔ S ∈ orthogonalEndGroup V ∧ S ∈ symplecticEndGroup ω := by
  rw [orthosymplecticEndGroup]
  rfl

end SymplecticGroups

/-! ### 2. Standard `ℝ^{2n}` Coordinates, `Matrix.symplecticJ`, and Darboux Bases -/

section Coordinates

/-- Relabelling `Fin n ⊕ Fin n ≃ Fin n × Fin 2` matching the paper's `(x₁..xₙ, y₁..yₙ)` order:
`Sum.inl i ↦ (i, 0)` and `Sum.inr i ↦ (i, 1)`. -/
def darbouxSumEquiv (n : ℕ) : (Fin n ⊕ Fin n) ≃ (Fin n × Fin 2) where
  toFun := Sum.elim (fun i ↦ (i, 0)) (fun i ↦ (i, 1))
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv := by
    rintro (i | i) <;> simp
  right_inv := by
    rintro ⟨i, a⟩
    fin_cases a <;> simp

@[simp]
theorem darbouxSumEquiv_inl (n : ℕ) (i : Fin n) : darbouxSumEquiv n (Sum.inl i) = (i, 0) := by
  rw [darbouxSumEquiv]
  rfl

@[simp]
theorem darbouxSumEquiv_inr (n : ℕ) (i : Fin n) : darbouxSumEquiv n (Sum.inr i) = (i, 1) := by
  rw [darbouxSumEquiv]
  rfl

@[simp]
theorem darbouxSumEquiv_symm_zero (n : ℕ) (i : Fin n) :
    (darbouxSumEquiv n).symm (i, 0) = Sum.inl i := by
  rw [darbouxSumEquiv]
  rfl

@[simp]
theorem darbouxSumEquiv_symm_one (n : ℕ) (i : Fin n) :
    (darbouxSumEquiv n).symm (i, 1) = Sum.inr i := by
  rw [darbouxSumEquiv]
  rfl

/-- A basis `b : Basis (Fin n × Fin 2) ℝ V` is Darboux iff its `(x₁..xₙ, y₁..yₙ)` reindexing
represents `ω` by `Matrix.symplecticJ n`. -/
theorem isDarbouxBasis_iff_toMatrix_symplecticJ {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : SymplecticForm V} {n : ℕ} (b : Basis (Fin n × Fin 2) ℝ V) :
    ω.IsDarbouxBasis b ↔
      LinearMap.BilinForm.toMatrix (b.reindex (darbouxSumEquiv n).symm) ω.toBilinForm =
        Matrix.symplecticJ n := by
  constructor
  · intro hb
    ext (i | i) (j | j)
    · simp [LinearMap.BilinForm.toMatrix_apply, Matrix.symplecticJ_def, hb.apply_fst_fst]
    · simp [LinearMap.BilinForm.toMatrix_apply, Matrix.symplecticJ_def, hb.apply_fst_snd,
        Matrix.one_apply]
    · simp only [LinearMap.BilinForm.toMatrix_apply, Basis.reindex_apply, Equiv.symm_symm,
        darbouxSumEquiv_inr, darbouxSumEquiv_inl, Matrix.symplecticJ_def,
        Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.one_apply, hb.apply_snd_fst]
      split_ifs <;> ring
    · simp [LinearMap.BilinForm.toMatrix_apply, Matrix.symplecticJ_def, hb.apply_snd_snd]
  · intro hM
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have h := congr_fun (congr_fun hM (Sum.inl i)) (Sum.inl j)
      simpa [LinearMap.BilinForm.toMatrix_apply, Matrix.symplecticJ_def] using h
    · have h := congr_fun (congr_fun hM (Sum.inr i)) (Sum.inr j)
      simpa [LinearMap.BilinForm.toMatrix_apply, Matrix.symplecticJ_def] using h
    · have h := congr_fun (congr_fun hM (Sum.inl i)) (Sum.inr j)
      simpa [LinearMap.BilinForm.toMatrix_apply, Matrix.symplecticJ_def,
        Matrix.one_apply, eq_comm] using h

/-- Linear equivalence `(EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
(Fin n ⊕ Fin n → ℝ)` identifying `(q, p)` with `Sum.elim q p`. -/
def stdCoordEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) where
  toFun v := Sum.elim v.1 v.2
  invFun w := (WithLp.toLp 2 (fun i ↦ w (Sum.inl i)), WithLp.toLp 2 (fun i ↦ w (Sum.inr i)))
  map_add' u v := by ext (i | i) <;> simp
  map_smul' c u := by ext (i | i) <;> simp
  left_inv v := by ext i <;> rfl
  right_inv w := by ext (i | i) <;> rfl

@[simp]
theorem stdCoordEquiv_apply (n : ℕ) (q p : EuclideanSpace ℝ (Fin n)) :
    stdCoordEquiv n (q, p) = Sum.elim q p := by
  rw [stdCoordEquiv]
  rfl

@[simp]
theorem stdCoordEquiv_symm_fst (n : ℕ) (w : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    ((stdCoordEquiv n).symm w).1 i = w (Sum.inl i) := by
  rw [stdCoordEquiv]
  rfl

@[simp]
theorem stdCoordEquiv_symm_snd (n : ℕ) (w : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    ((stdCoordEquiv n).symm w).2 i = w (Sum.inr i) := by
  rw [stdCoordEquiv]
  rfl

theorem inner_eq_dotProduct_stdCoordEquiv (n : ℕ)
    (u v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ⟪u.1, v.1⟫_ℝ + ⟪u.2, v.2⟫_ℝ = stdCoordEquiv n u ⬝ᵥ stdCoordEquiv n v := by
  rcases u with ⟨q₁, p₁⟩
  rcases v with ⟨q₂, p₂⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fintype.sum_sum_type, stdCoordEquiv_apply,
    Sum.elim_inl, Sum.elim_inr]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem symplecticJ_mulVec (n : ℕ) (q p : Fin n → ℝ) :
    Matrix.symplecticJ n *ᵥ Sum.elim q p = Sum.elim p (-q) := by
  ext (i | i)
  · simp [Matrix.symplecticJ_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.one_apply]
  · simp [Matrix.symplecticJ_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.one_apply]

theorem stdSymplecticForm_eq_dotProduct_symplecticJ (n : ℕ)
    (u v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))) u v =
      stdCoordEquiv n u ⬝ᵥ (Matrix.symplecticJ n *ᵥ stdCoordEquiv n v) := by
  rw [stdSymplecticForm_apply, stdCoordEquiv_apply, stdCoordEquiv_apply, symplecticJ_mulVec,
    dotProduct, Fintype.sum_sum_type]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have h1 : (∑ i : Fin n, v.2 i * u.1 i) = ∑ i : Fin n, u.1 i * v.2 i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h2 : (∑ i : Fin n, v.1 i * u.2 i) = ∑ i : Fin n, u.2 i * v.1 i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h1, h2, sub_eq_add_neg]

/-- The canonical symplectic form on `Fin n ⊕ Fin n → ℝ` represented by `Matrix.symplecticJ n`. -/
def matrixSymplecticForm (n : ℕ) : SymplecticForm (Fin n ⊕ Fin n → ℝ) where
  toBilinForm := (Matrix.symplecticJ n).toBilin'
  isAlt := by
    intro x
    have ht : (Matrix.symplecticJ n)ᵀ = -Matrix.symplecticJ n := Matrix.symplecticJ_transpose n
    have h1 : x ⬝ᵥ (Matrix.symplecticJ n *ᵥ x) = (Matrix.symplecticJ n *ᵥ x) ⬝ᵥ x :=
      dotProduct_comm _ _
    have h2 : (Matrix.symplecticJ n *ᵥ x) ⬝ᵥ x = x ⬝ᵥ ((Matrix.symplecticJ n)ᵀ *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [ht, Matrix.neg_mulVec, dotProduct_neg] at h2
    have h3 : (Matrix.symplecticJ n).toBilin' x x = x ⬝ᵥ (Matrix.symplecticJ n *ᵥ x) :=
      Matrix.toBilin'_apply' _ x x
    linarith
  nondegenerate := by
    have hunit : IsUnit (Matrix.symplecticJ n).det := by
      rw [Matrix.det_symplecticJ]
      exact isUnit_one
    exact Matrix.Nondegenerate.toBilin' (Matrix.nondegenerate_iff_det_ne_zero.2 hunit.ne_zero)

@[simp]
theorem matrixSymplecticForm_apply (n : ℕ) (x y : Fin n ⊕ Fin n → ℝ) :
    matrixSymplecticForm n x y = x ⬝ᵥ (Matrix.symplecticJ n *ᵥ y) := by
  rw [matrixSymplecticForm]
  exact Matrix.toBilin'_apply' _ x y

theorem matrixSymplecticForm_stdCoordEquiv (n : ℕ)
    (u v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    matrixSymplecticForm n (stdCoordEquiv n u) (stdCoordEquiv n v) =
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))) u v := by
  rw [matrixSymplecticForm_apply, stdSymplecticForm_eq_dotProduct_symplecticJ]

/-- `stdCoordEquiv n` is a linear symplectomorphism from `stdSymplecticForm` to
`matrixSymplecticForm n`. -/
theorem isSymplectomorphism_stdCoordEquiv (n : ℕ) :
    IsSymplectomorphism (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n)))
      (matrixSymplecticForm n) (stdCoordEquiv n) :=
  isSymplectomorphism_iff.2 (matrixSymplecticForm_stdCoordEquiv n)

/-- The standard complex structure `J_{2n} = Matrix.symplecticJ n` on `Fin n ⊕ Fin n → ℝ`. -/
def stdComplexStructure (n : ℕ) : AlmostComplexStructure (Fin n ⊕ Fin n → ℝ) where
  toLinearMap := (Matrix.symplecticJ n).mulVecLin
  square_neg := by
    refine LinearMap.ext fun x ↦ ?_
    change Matrix.symplecticJ n *ᵥ (Matrix.symplecticJ n *ᵥ x) = -x
    rw [Matrix.mulVec_mulVec, Matrix.symplecticJ_mul_symplecticJ, Matrix.neg_mulVec,
      Matrix.one_mulVec]

@[simp]
theorem stdComplexStructure_apply (n : ℕ) (x : Fin n ⊕ Fin n → ℝ) :
    stdComplexStructure n x = Matrix.symplecticJ n *ᵥ x := by
  rw [stdComplexStructure]
  rfl

/-- Linear equivalence induced by an invertible square matrix `S`. -/
def matrixLinearEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : IsUnit S) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  let : Invertible S.det := (Matrix.isUnit_iff_isUnit_det S).1 hS |>.invertible
  let : Invertible S := Matrix.invertibleOfDetInvertible S
  { toFun := S.mulVecLin
    invFun := S⁻¹.mulVecLin
    map_add' := S.mulVecLin.map_add
    map_smul' := S.mulVecLin.map_smul
    left_inv := fun v ↦ by
      change S⁻¹ *ᵥ (S *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
    right_inv := fun v ↦ by
      change S *ᵥ (S⁻¹ *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec] }

@[simp]
theorem matrixLinearEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : IsUnit S) (v : ι → ℝ) :
    matrixLinearEquiv S hS v = S *ᵥ v := by
  rw [matrixLinearEquiv]
  rfl

/-- An invertible matrix `S` belongs to `Matrix.symplecticGroup (Fin n) ℝ` iff its columns
form a Darboux basis for `matrixSymplecticForm n`. -/
theorem mem_symplecticGroup_iff_isDarbouxBasis_cols (n : ℕ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hS : IsUnit S) :
    S ∈ Matrix.symplecticGroup (Fin n) ℝ ↔
      (matrixSymplecticForm n).IsDarbouxBasis
        (((Pi.basisFun ℝ (Fin n ⊕ Fin n)).map (matrixLinearEquiv S hS)).reindex
          (darbouxSumEquiv n)) := by
  let b :=
    ((Pi.basisFun ℝ (Fin n ⊕ Fin n)).map (matrixLinearEquiv S hS)).reindex (darbouxSumEquiv n)
  rw [isDarbouxBasis_iff_toMatrix_symplecticJ b,
    Matrix.mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul]
  have hM : LinearMap.BilinForm.toMatrix (b.reindex (darbouxSumEquiv n).symm)
      (matrixSymplecticForm n).toBilinForm = Sᵀ * Matrix.symplecticJ n * S := by
    ext a c
    have hba : (b.reindex (darbouxSumEquiv n).symm) a =
        S *ᵥ Pi.basisFun ℝ (Fin n ⊕ Fin n) a := by
      simp [b]
    have hbc : (b.reindex (darbouxSumEquiv n).symm) c =
        S *ᵥ Pi.basisFun ℝ (Fin n ⊕ Fin n) c := by
      simp [b]
    rw [LinearMap.BilinForm.toMatrix_apply, hba, hbc]
    change matrixSymplecticForm n (S *ᵥ Pi.basisFun ℝ (Fin n ⊕ Fin n) a)
        (S *ᵥ Pi.basisFun ℝ (Fin n ⊕ Fin n) c) =
      (Sᵀ * Matrix.symplecticJ n * S) a c
    rw [matrixSymplecticForm_apply]
    calc (S *ᵥ Pi.basisFun ℝ (Fin n ⊕ Fin n) a) ⬝ᵥ
          (Matrix.symplecticJ n *ᵥ (S *ᵥ Pi.basisFun ℝ (Fin n ⊕ Fin n) c))
        = (Matrix.symplecticJ n *ᵥ (S *ᵥ Pi.basisFun ℝ (Fin n ⊕ Fin n) c)) ⬝ᵥ
            (S *ᵥ Pi.basisFun ℝ (Fin n ⊕ Fin n) a) := dotProduct_comm _ _
      _ = (Pi.basisFun ℝ (Fin n ⊕ Fin n) a) ⬝ᵥ
            (Sᵀ *ᵥ (Matrix.symplecticJ n *ᵥ (S *ᵥ Pi.basisFun ℝ (Fin n ⊕ Fin n) c))) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      _ = (Pi.basisFun ℝ (Fin n ⊕ Fin n) a) ⬝ᵥ
            ((Sᵀ * Matrix.symplecticJ n * S) *ᵥ Pi.basisFun ℝ (Fin n ⊕ Fin n) c) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (Sᵀ * Matrix.symplecticJ n * S) a c := by
          rw [Pi.basisFun_apply, Pi.basisFun_apply, dotProduct_comm,
            Matrix.mulVec_single_one, dotProduct_single_one, Matrix.col_apply]
  rw [hM]

end Coordinates

/-! ### 3. Associated Bilinear Form `A`, Skew-Adjoint Operator `F`, and Bridges -/

section SkewEnd

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The unique symmetric bilinear form `A` associated to a quadratic form `f`:
`A(v, w) = ½ (f(v + w) - f(v) - f(w))` with `A(v, v) = f(v)`. -/
def assocForm (f : QuadraticForm ℝ V) : LinearMap.BilinForm ℝ V :=
  QuadraticMap.associated f

theorem assocForm_def (f : QuadraticForm ℝ V) : assocForm f = QuadraticMap.associated f := by
  rw [assocForm]

theorem assocForm_apply (f : QuadraticForm ℝ V) (v w : V) :
    assocForm f v w = (2⁻¹ : ℝ) * (f (v + w) - f v - f w) := by
  rw [assocForm]
  change (QuadraticMap.associatedHom ℝ f v) w = _
  rw [QuadraticMap.associated_apply]
  rfl

@[simp]
theorem assocForm_self (f : QuadraticForm ℝ V) (v : V) : assocForm f v v = f v := by
  rw [assocForm_apply, ← two_smul ℝ v, QuadraticMap.map_smul, smul_eq_mul]
  ring

theorem assocForm_isSymm (f : QuadraticForm ℝ V) : (assocForm f).IsSymm := by
  refine LinearMap.BilinForm.isSymm_def.2 fun x y ↦ ?_
  rw [assocForm_apply, assocForm_apply, add_comm x y]
  ring

theorem assocForm_comm (f : QuadraticForm ℝ V) (v w : V) : assocForm f v w = assocForm f w v :=
  (assocForm_isSymm f).eq v w

theorem assocForm_eq_half_polar (f : QuadraticForm ℝ V) (v w : V) :
    assocForm f v w = (2⁻¹ : ℝ) * QuadraticMap.polar f v w := by
  rw [assocForm_apply, QuadraticMap.polar]

theorem radical_eq_ker_assocForm (f : QuadraticForm ℝ V) :
    f.radical = LinearMap.ker (assocForm f) := by
  rw [assocForm]
  exact QuadraticMap.radical_eq_ker_associated

variable [FiniteDimensional ℝ V]

/-- The paper's linear map `F : V →ₗ[ℝ] V` defined by `A(v, w) = ω(v, F w)`.
With `TauCeti.SymplecticForm.hamiltonianEnd`, `skewEnd ω f = -½ • ω.hamiltonianEnd f`. -/
def skewEnd (ω : SymplecticForm V) (f : QuadraticForm ℝ V) : Module.End ℝ V :=
  -(2⁻¹ : ℝ) • ω.hamiltonianEnd f

theorem skewEnd_def (ω : SymplecticForm V) (f : QuadraticForm ℝ V) :
    skewEnd ω f = -(2⁻¹ : ℝ) • ω.hamiltonianEnd f := by
  rw [skewEnd]

/-- Negated convention `G = -F = ½ • ω.hamiltonianEnd f` satisfying `A(v, w) = ω(G v, w)`. -/
def hamEnd (ω : SymplecticForm V) (f : QuadraticForm ℝ V) : Module.End ℝ V :=
  (2⁻¹ : ℝ) • ω.hamiltonianEnd f

theorem hamEnd_eq_neg_skewEnd (ω : SymplecticForm V) (f : QuadraticForm ℝ V) :
    hamEnd ω f = -skewEnd ω f := by
  rw [hamEnd, skewEnd, neg_smul, neg_neg]

@[simp]
theorem apply_skewEnd (ω : SymplecticForm V) (f : QuadraticForm ℝ V) (v w : V) :
    ω v (skewEnd ω f w) = assocForm f v w := by
  have h := ω.apply_hamiltonianEnd_right f v w
  beta_reduce at h ⊢
  rw [skewEnd, LinearMap.smul_apply, map_smul, smul_eq_mul, h, assocForm_eq_half_polar]
  ring

@[simp]
theorem apply_skewEnd_left (ω : SymplecticForm V) (f : QuadraticForm ℝ V) (v w : V) :
    ω (skewEnd ω f v) w = -assocForm f v w := by
  have h := ω.apply_hamiltonianEnd f v w
  beta_reduce at h ⊢
  rw [skewEnd, LinearMap.smul_apply, LinearMap.map_smul₂, smul_eq_mul, h,
    assocForm_eq_half_polar]
  ring

@[simp]
theorem apply_hamEnd_left (ω : SymplecticForm V) (f : QuadraticForm ℝ V) (v w : V) :
    ω (hamEnd ω f v) w = assocForm f v w := by
  have h := apply_skewEnd_left ω f v w
  beta_reduce at h ⊢
  rw [hamEnd_eq_neg_skewEnd, LinearMap.neg_apply, map_neg, LinearMap.neg_apply, h, neg_neg]

theorem eq_skewEnd_iff (ω : SymplecticForm V) {f : QuadraticForm ℝ V} {F : Module.End ℝ V} :
    F = skewEnd ω f ↔ ∀ v w, ω v (F w) = assocForm f v w := by
  refine ⟨fun h v w ↦ h ▸ apply_skewEnd ω f v w, fun h ↦ LinearMap.ext fun w ↦ ?_⟩
  refine sub_eq_zero.1 (ω.separatingRight _ fun v ↦ ?_)
  have h1 := h v w
  have h2 := apply_skewEnd ω f v w
  change ω.toBilinForm v (F w - skewEnd ω f w) = 0
  rw [map_sub, sub_eq_zero]
  exact h1.trans h2.symm

theorem skewEnd_mem_skewAdjoint (ω : SymplecticForm V) (f : QuadraticForm ℝ V) :
    skewEnd ω f ∈ skewAdjointLieSubalgebra ω.toBilinForm := by
  refine (LinearMap.mem_skewAdjointSubmodule _).2 fun v w ↦ ?_
  have h1 := apply_skewEnd_left ω f v w
  have h2 := apply_skewEnd ω f v w
  beta_reduce at h1 h2 ⊢
  rw [Pi.neg_apply, map_neg, h1, h2]

theorem omega_skewEnd_left (ω : SymplecticForm V) (f : QuadraticForm ℝ V) (v w : V) :
    ω (skewEnd ω f v) w = -ω v (skewEnd ω f w) := by
  rw [apply_skewEnd_left, apply_skewEnd]

theorem omega_apply_skewEnd_right (ω : SymplecticForm V) (f : QuadraticForm ℝ V) (v w : V) :
    ω v (skewEnd ω f w) = -ω (skewEnd ω f v) w := by
  rw [apply_skewEnd, apply_skewEnd_left, neg_neg]

@[simp]
theorem ker_skewEnd (ω : SymplecticForm V) (f : QuadraticForm ℝ V) :
    LinearMap.ker (skewEnd ω f) = f.radical := by
  rw [skewEnd, LinearMap.ker_smul _ _ (by norm_num), ω.ker_hamiltonianEnd]

theorem skewEnd_injective (ω : SymplecticForm V) : Function.Injective (skewEnd ω) := by
  intro f g h
  apply ω.hamiltonianEnd_injective
  have hsmul : (-(2⁻¹ : ℝ)) • ω.hamiltonianEnd f = (-(2⁻¹ : ℝ)) • ω.hamiltonianEnd g := by
    simpa [skewEnd] using h
  exact smul_right_injective (Module.End ℝ V) (by norm_num : (-(2⁻¹ : ℝ)) ≠ 0) hsmul

theorem commute_skewEnd_iff_quadraticPoissonBracket (ω : SymplecticForm V)
    (f g : QuadraticForm ℝ V) :
    Commute (skewEnd ω f) (skewEnd ω g) ↔ ω.quadraticPoissonBracket f g = 0 := by
  rw [ω.quadraticPoissonBracket_eq_zero_iff]
  simp only [skewEnd, Commute, SemiconjBy, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul]
  have hc : (-(2⁻¹ : ℝ) * -(2⁻¹ : ℝ)) ≠ 0 := by norm_num
  constructor
  · intro h
    exact smul_right_injective (Module.End ℝ V) hc h
  · intro h
    rw [h]

theorem commute_skewEnd_iff_poissonBracket {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] (ω : SymplecticForm W)
    (f g : QuadraticForm ℝ W) :
    Commute (skewEnd ω f) (skewEnd ω g) ↔ ω.poissonBracket f g = 0 := by
  rw [commute_skewEnd_iff_quadraticPoissonBracket, ω.poissonBracket_quadraticForm]
  constructor
  · intro h
    funext v
    simp [h]
  · intro h
    ext v
    exact congr_fun h v

/-- On `(Fin n ⊕ Fin n → ℝ, matrixSymplecticForm n)`, if `M` is symmetric then `skewEnd` of
`M.toBilin'.toQuadraticMap` has matrix `-(Matrix.symplecticJ n * M)` (while `hamEnd` has matrix
`Matrix.symplecticJ n * M`). -/
theorem skewEnd_toMatrix_eq (n : ℕ) {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.IsSymm) :
    skewEnd (matrixSymplecticForm n) M.toBilin'.toQuadraticMap =
      (-(Matrix.symplecticJ n * M)).mulVecLin := by
  symm
  rw [eq_skewEnd_iff]
  intro v w
  have hsymm : M.toBilin'.IsSymm := by
    refine LinearMap.BilinForm.isSymm_def.2 fun x y ↦ ?_
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply']
    calc x ⬝ᵥ (M *ᵥ y) = (x ᵥ* M) ⬝ᵥ y := Matrix.dotProduct_mulVec x M y
      _ = (Mᵀ *ᵥ x) ⬝ᵥ y := by rw [← Matrix.mulVec_transpose]
      _ = y ⬝ᵥ (Mᵀ *ᵥ x) := dotProduct_comm _ _
      _ = y ⬝ᵥ (M *ᵥ x) := by rw [hM.eq]
  have hAssoc : assocForm M.toBilin'.toQuadraticMap v w = M.toBilin' v w := by
    rw [assocForm_apply]
    have h1 : M.toBilin'.toQuadraticMap (v + w) =
        M.toBilin' v v + M.toBilin' v w + M.toBilin' w v + M.toBilin' w w := by
      simp [LinearMap.BilinMap.toQuadraticMap_apply]; ring
    rw [h1, hsymm.eq w v]
    simp only [LinearMap.BilinMap.toQuadraticMap_apply]
    ring
  rw [hAssoc]
  have hlhs : (matrixSymplecticForm n) v ((-(Matrix.symplecticJ n * M)).mulVecLin w) =
      v ⬝ᵥ (Matrix.symplecticJ n *ᵥ (-(Matrix.symplecticJ n * M) *ᵥ w)) :=
    matrixSymplecticForm_apply n v _
  have hrhs : M.toBilin' v w = v ⬝ᵥ (M *ᵥ w) := Matrix.toBilin'_apply' M v w
  rw [hlhs, hrhs, Matrix.neg_mulVec, Matrix.mulVec_neg, dotProduct_neg,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.symplecticJ_mul_symplecticJ,
    Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mulVec, dotProduct_neg, neg_neg]

theorem hamEnd_toMatrix_eq (n : ℕ) {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.IsSymm) :
    hamEnd (matrixSymplecticForm n) M.toBilin'.toQuadraticMap =
      (Matrix.symplecticJ n * M).mulVecLin := by
  rw [hamEnd_eq_neg_skewEnd, skewEnd_toMatrix_eq n hM]
  ext x i
  simp

end SkewEnd

/-! ### 4. Complexification Bridges (`ℂ ⊗[ℝ] V`) -/

section Complexification

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Complexification `ω_ℂ` of `ω` on `ℂ ⊗[ℝ] V`. -/
def complexSymplectic (ω : SymplecticForm V) : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] V) :=
  ω.toBilinForm.baseChange ℂ

/-- Complexification `A_ℂ` of `assocForm f` on `ℂ ⊗[ℝ] V`. -/
def complexAssoc (f : QuadraticForm ℝ V) : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] V) :=
  (assocForm f).baseChange ℂ

/-- Complexification `F_ℂ` of `skewEnd ω f` on `ℂ ⊗[ℝ] V`. -/
def complexSkewEnd [FiniteDimensional ℝ V] (ω : SymplecticForm V) (f : QuadraticForm ℝ V) :
    Module.End ℂ (ℂ ⊗[ℝ] V) :=
  (skewEnd ω f).baseChange ℂ

@[simp]
theorem complexSymplectic_tmul (ω : SymplecticForm V) (a b : ℂ) (v w : V) :
    complexSymplectic ω (a ⊗ₜ[ℝ] v) (b ⊗ₜ[ℝ] w) = a * b * (ω v w : ℂ) := by
  rw [complexSymplectic]
  simp [LinearMap.BilinForm.baseChange_tmul]
  ring

@[simp]
theorem complexAssoc_tmul (f : QuadraticForm ℝ V) (a b : ℂ) (v w : V) :
    complexAssoc f (a ⊗ₜ[ℝ] v) (b ⊗ₜ[ℝ] w) = a * b * (assocForm f v w : ℂ) := by
  rw [complexAssoc]
  simp [LinearMap.BilinForm.baseChange_tmul]
  ring

@[simp]
theorem complexSkewEnd_tmul [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    (f : QuadraticForm ℝ V) (c : ℂ) (v : V) :
    complexSkewEnd ω f (c ⊗ₜ[ℝ] v) = c ⊗ₜ[ℝ] skewEnd ω f v := by
  rw [complexSkewEnd]
  rfl

theorem complexSymplectic_nondegenerate (ω : SymplecticForm V) :
    (complexSymplectic ω).Nondegenerate := by
  rw [complexSymplectic]
  exact ω.nondegenerate.baseChange ℂ

theorem complexSymplectic_skew (ω : SymplecticForm V) (x y : ℂ ⊗[ℝ] V) :
    complexSymplectic ω y x = -complexSymplectic ω x y := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    induction y using TensorProduct.inductionOn with
    | tmul b w =>
      rw [complexSymplectic_tmul, complexSymplectic_tmul, ← ω.neg_eq v w, Complex.ofReal_neg]
      ring
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, LinearMap.add_apply] at hy₁ hy₂ ⊢
      rw [hy₁, hy₂]
      ring
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply] at hx₁ hx₂ ⊢
    rw [hx₁, hx₂]
    ring

theorem complexSymplectic_isAlt (ω : SymplecticForm V) :
    (complexSymplectic ω).IsAlt := by
  intro x
  have hskew := complexSymplectic_skew ω x x
  have h2 : (2 : ℂ) * complexSymplectic ω x x = 0 := by
    rw [two_mul]
    nth_rewrite 2 [hskew]
    exact add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem complexSymplectic_apply_complexSkewEnd [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    (f : QuadraticForm ℝ V) (x y : ℂ ⊗[ℝ] V) :
    complexSymplectic ω x (complexSkewEnd ω f y) = complexAssoc f x y := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    induction y using TensorProduct.inductionOn with
    | tmul b w => simp [complexSkewEnd_tmul, complexSymplectic_tmul, complexAssoc_tmul]
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]

theorem complexSymplectic_complexSkewEnd_left [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    (f : QuadraticForm ℝ V) (x y : ℂ ⊗[ℝ] V) :
    complexSymplectic ω (complexSkewEnd ω f x) y =
      -complexSymplectic ω x (complexSkewEnd ω f y) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    induction y using TensorProduct.inductionOn with
    | tmul b w =>
      rw [complexSkewEnd_tmul, complexSkewEnd_tmul, complexSymplectic_tmul,
        complexSymplectic_tmul, omega_skewEnd_left, Complex.ofReal_neg]
      ring
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add] at hy₁ hy₂ ⊢
      rw [hy₁, hy₂]
      ring
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply] at hx₁ hx₂ ⊢
    rw [hx₁, hx₂]
    ring

theorem complexSymplectic_one_tmul_sub_I_tmul (ω : SymplecticForm V) (x y : V) :
    complexSymplectic ω (1 ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] y)
        (1 ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) =
      (2 * Complex.I : ℂ) * (ω x y : ℂ) := by
  have hneg : ω y x = -ω x y := (ω.neg_eq x y).symm
  beta_reduce at hneg
  simp only [map_sub, map_add, LinearMap.sub_apply, complexSymplectic_tmul, ω.self_eq_zero,
    Complex.ofReal_zero, mul_zero]
  rw [hneg, Complex.ofReal_neg]
  ring_nf

theorem complexAssoc_one_tmul_sub_I_tmul (f : QuadraticForm ℝ V) (x y : V) :
    complexAssoc f (1 ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] y) (1 ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) =
      ((f x + f y : ℝ) : ℂ) := by
  simp only [map_sub, map_add, LinearMap.sub_apply, complexAssoc_tmul, assocForm_self,
    assocForm_comm f y x]
  ring_nf
  simp [Complex.I_sq]

theorem tmulConj_mem_eigenspace (T : Module.End ℝ V) {μ : ℂ} {v : ℂ ⊗[ℝ] V}
    (hv : v ∈ Module.End.eigenspace (T.baseChange ℂ) μ) :
    TauCeti.tmulConj V v ∈ Module.End.eigenspace (T.baseChange ℂ) (star μ) := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  calc (T.baseChange ℂ) (TauCeti.tmulConj V v) =
      TauCeti.tmulConj V ((T.baseChange ℂ) v) := (TauCeti.tmulConj_baseChange T v).symm
    _ = TauCeti.tmulConj V (μ • v) := by rw [hv]
    _ = star μ • TauCeti.tmulConj V v := map_smulₛₗ (TauCeti.tmulConj V) μ v

theorem tmulConj_mem_genEigenspace (T : Module.End ℝ V) {μ : ℂ} {k : ℕ} {v : ℂ ⊗[ℝ] V}
    (hv : v ∈ Module.End.genEigenspace (T.baseChange ℂ) μ k) :
    TauCeti.tmulConj V v ∈ Module.End.genEigenspace (T.baseChange ℂ) (star μ) k := by
  rw [Module.End.mem_genEigenspace_nat] at hv ⊢
  have hcomm : ∀ (m : ℕ) (w : ℂ ⊗[ℝ] V),
      ((T.baseChange ℂ - (star μ) • (1 : Module.End ℂ (ℂ ⊗[ℝ] V))) ^ m)
        (TauCeti.tmulConj V w) =
      TauCeti.tmulConj V (((T.baseChange ℂ - μ • (1 : Module.End ℂ (ℂ ⊗[ℝ] V))) ^ m) w) := by
    intro m
    induction m with
    | zero => intro w; simp
    | succ m hm =>
      intro w
      simp only [pow_succ', mul_apply_eq_comp]
      rw [hm]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub,
        map_smulₛₗ, ← TauCeti.tmulConj_baseChange T]
      rfl
  rw [LinearMap.mem_ker, hcomm, LinearMap.mem_ker.1 hv, map_zero]

theorem tmulConj_mem_maxGenEigenspace (T : Module.End ℝ V)
    {μ : ℂ} {v : ℂ ⊗[ℝ] V} (hv : v ∈ Module.End.maxGenEigenspace (T.baseChange ℂ) μ) :
    TauCeti.tmulConj V v ∈ Module.End.maxGenEigenspace (T.baseChange ℂ) (star μ) := by
  rw [Module.End.maxGenEigenspace, Module.End.mem_genEigenspace_top] at hv ⊢
  obtain ⟨k, hk⟩ := hv
  refine ⟨k, ?_⟩
  rw [← Module.End.mem_genEigenspace_nat]
  exact tmulConj_mem_genEigenspace T (Module.End.mem_genEigenspace_nat.2 hk)

end Complexification

/-! ### 5. Symplectic Subspaces, Invariant Complements, and Darboux-Basis Gluing -/

section Splitting

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- If `W` is invariant under an `ω`-skew-adjoint endomorphism `T`, then `ω.orthogonal W` is
also `T`-invariant. -/
theorem mapsTo_orthogonal_of_skewAdjoint (ω : SymplecticForm V)
    {T : Module.End ℝ V} (hT : T ∈ skewAdjointLieSubalgebra ω.toBilinForm)
    {W : Submodule ℝ V} (hW : ∀ x ∈ W, T x ∈ W) :
    ∀ z ∈ ω.orthogonal W, T z ∈ ω.orthogonal W := by
  intro z hz
  rw [ω.mem_orthogonal_iff']
  intro x hx
  have hskew : ω (T z) x = -ω z (T x) := by
    have h0 := (LinearMap.mem_skewAdjointSubmodule _).1 hT z x
    change (ω.toBilinForm (T z)) x = (ω.toBilinForm z) (-T x) at h0
    rw [map_neg] at h0
    exact h0
  rw [hskew, ω.mem_orthogonal_iff'.1 hz (T x) (hW x hx), neg_zero]

/-- If `W` is `skewEnd ω f`-invariant, then `W` and `ω.orthogonal W` are `A`-orthogonal, so
`f (w + z) = f w + f z` for `w ∈ W` and `z ∈ ω.orthogonal W`. -/
theorem assocForm_eq_zero_of_mem_orthogonal [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    (f : QuadraticForm ℝ V) {W : Submodule ℝ V} (hW : ∀ x ∈ W, skewEnd ω f x ∈ W)
    {w z : V} (hw : w ∈ W) (hz : z ∈ ω.orthogonal W) : assocForm f w z = 0 := by
  rw [assocForm_comm, ← apply_skewEnd ω f]
  exact ω.mem_orthogonal_iff'.1 hz (skewEnd ω f w) (hW w hw)

theorem apply_add_of_mem_orthogonal [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    (f : QuadraticForm ℝ V) {W : Submodule ℝ V} (hW : ∀ x ∈ W, skewEnd ω f x ∈ W)
    {w z : V} (hw : w ∈ W) (hz : z ∈ ω.orthogonal W) : f (w + z) = f w + f z := by
  have h := assocForm_eq_zero_of_mem_orthogonal ω f hW hw hz
  rw [assocForm_apply] at h
  linarith

/-- On a symplectic subspace `W` invariant under `skewEnd ω f`, the restriction of `skewEnd ω f`
to `W` equals `skewEnd (ω.restrict W hnd) (f.restrict W)`. -/
theorem skewEnd_restrict_apply [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    (f : QuadraticForm ℝ V) {W : Submodule ℝ V} (hnd : (ω.toBilinForm.restrict W).Nondegenerate)
    (hW : ∀ x ∈ W, skewEnd ω f x ∈ W) (x : W) :
    (skewEnd (ω.restrict W hnd) (f.restrict W) x : V) = skewEnd ω f (x : V) := by
  have hdiff : skewEnd (ω.restrict W hnd) (f.restrict W) x -
      ⟨skewEnd ω f x, hW x x.2⟩ = 0 := by
    refine (ω.restrict W hnd).separatingRight _ fun v ↦ ?_
    change (ω.restrict W hnd).toBilinForm v (skewEnd (ω.restrict W hnd) (f.restrict W) x -
      ⟨skewEnd ω f x, hW x x.2⟩) = 0
    rw [map_sub]
    change (ω.restrict W hnd) v (skewEnd (ω.restrict W hnd) (f.restrict W) x) -
      ω (v : V) (skewEnd ω f (x : V)) = 0
    rw [apply_skewEnd, apply_skewEnd, assocForm_apply, assocForm_apply]
    simp [QuadraticMap.restrict_apply]
  exact congr_arg Subtype.val (sub_eq_zero.1 hdiff)

/-- Any pair `x, y : V` with `ω x y ≠ 0` spans a 2-dimensional symplectic subspace. -/
theorem isSymplectic_span_pair (ω : SymplecticForm V) {x y : V} (hxy : ω x y ≠ 0) :
    ω.IsSymplectic (Submodule.span ℝ ({x, y} : Set V)) :=
  ω.isSymplectic_iff_disjoint.2 (ω.disjoint_span_pair_orthogonal hxy)

/-- Darboux basis on `W = span ℝ {x, y}` when `ω x y = 1`. -/
def darbouxBasisSpanPair (ω : SymplecticForm V) {x y : V} (hxy : ω x y = 1) :
    Basis (Fin 1 × Fin 2) ℝ (Submodule.span ℝ ({x, y} : Set V)) :=
  let b2 : Basis (Fin 2) ℝ (Submodule.span ℝ ({x, y} : Set V)) := by
    refine Basis.mk (v := ![⟨x, Submodule.subset_span (by simp)⟩,
        ⟨y, Submodule.subset_span (by simp)⟩]) ?_ ?_
    · rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hv : c 0 • x + c 1 • y = 0 := by
        have := congr_arg Subtype.val hc
        simpa [Fin.sum_univ_two] using this
      have hc0 : c 1 = 0 := by
        have h1 := congr_arg (fun z ↦ ω z x) hv
        beta_reduce at h1
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          map_zero, LinearMap.zero_apply] at h1
        have hxx : ω.toBilinForm x x = 0 := ω.self_eq_zero x
        have hyx : ω.toBilinForm y x = -1 := by
          have := (ω.neg_eq x y).symm
          beta_reduce at this
          have hxy' : ω.toBilinForm x y = 1 := hxy
          rw [this, hxy']
        rw [hxx, hyx] at h1
        linarith
      have hc1 : c 0 = 0 := by
        have h2 := congr_arg (fun z ↦ ω z y) hv
        beta_reduce at h2
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          map_zero, LinearMap.zero_apply] at h2
        have hyy : ω.toBilinForm y y = 0 := ω.self_eq_zero y
        have hxy' : ω.toBilinForm x y = 1 := hxy
        rw [hxy', hyy] at h2
        linarith
      fin_cases i <;> assumption
    · intro ⟨v, hv⟩ _
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hv
      refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨![a, b], ?_⟩
      ext
      simp [Fin.sum_univ_two]
  b2.reindex (Equiv.uniqueProd (Fin 2) (Fin 1)).symm

@[simp]
theorem darbouxBasisSpanPair_zero (ω : SymplecticForm V) {x y : V} (hxy : ω x y = 1) :
    (darbouxBasisSpanPair ω hxy (0, 0) : V) = x := by
  rw [darbouxBasisSpanPair]
  simp [Basis.reindex_apply]

@[simp]
theorem darbouxBasisSpanPair_one (ω : SymplecticForm V) {x y : V} (hxy : ω x y = 1) :
    (darbouxBasisSpanPair ω hxy (0, 1) : V) = y := by
  rw [darbouxBasisSpanPair]
  simp [Basis.reindex_apply]

theorem isDarbouxBasis_darbouxBasisSpanPair (ω : SymplecticForm V) {x y : V} (hxy : ω x y = 1) :
    (ω.restrict (Submodule.span ℝ ({x, y} : Set V))
      ((isSymplectic_span_pair ω
        (by simp [hxy])).nondegenerate_restrict)).IsDarbouxBasis
      (darbouxBasisSpanPair ω hxy) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;>
    simp [restrict_apply, darbouxBasisSpanPair_zero, darbouxBasisSpanPair_one, hxy]

/-- Concatenation of Darboux bases of a symplectic subspace `W` and its symplectic complement
`ω.orthogonal W` into a Darboux basis of `V`. -/
def joinDarbouxBasis [FiniteDimensional ℝ V] (ω : SymplecticForm V) {W : Submodule ℝ V}
    (hW : ω.IsSymplectic W) {m k : ℕ} (bW : Basis (Fin m × Fin 2) ℝ W)
    (bO : Basis (Fin k × Fin 2) ℝ (ω.orthogonal W)) :
    Basis (Fin (m + k) × Fin 2) ℝ V :=
  ((bW.prod bO).reindex
      ((Equiv.sumProdDistrib _ _ _).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl _)))).map
    (Submodule.prodEquivOfIsCompl W (ω.orthogonal W) hW.isCompl)

theorem isDarbouxBasis_joinDarbouxBasis [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    {W : Submodule ℝ V} (hW : ω.IsSymplectic W) {m k : ℕ}
    {bW : Basis (Fin m × Fin 2) ℝ W} {bO : Basis (Fin k × Fin 2) ℝ (ω.orthogonal W)}
    (hbW : (ω.restrict W hW.nondegenerate_restrict).IsDarbouxBasis bW)
    (hbO : (ω.restrict (ω.orthogonal W)
      (ω.nondegenerate_restrict_orthogonal_of_isCompl hW.isCompl)).IsDarbouxBasis bO) :
    ω.IsDarbouxBasis (joinDarbouxBasis ω hW bW bO) := by
  rw [joinDarbouxBasis]
  exact (hbW.prod hbO).map (ω.isSymplectomorphism_prodEquivOfIsCompl hW.isCompl)

@[simp]
theorem joinDarbouxBasis_castAdd [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    {W : Submodule ℝ V} (hW : ω.IsSymplectic W) {m k : ℕ}
    (bW : Basis (Fin m × Fin 2) ℝ W) (bO : Basis (Fin k × Fin 2) ℝ (ω.orthogonal W))
    (i : Fin m) (a : Fin 2) :
    joinDarbouxBasis ω hW bW bO (Fin.castAdd k i, a) = (bW (i, a) : V) := by
  rw [joinDarbouxBasis]
  simp [Basis.map_apply, Basis.reindex_apply, Submodule.coe_prodEquivOfIsCompl']

@[simp]
theorem joinDarbouxBasis_natAdd [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    {W : Submodule ℝ V} (hW : ω.IsSymplectic W) {m k : ℕ}
    (bW : Basis (Fin m × Fin 2) ℝ W) (bO : Basis (Fin k × Fin 2) ℝ (ω.orthogonal W))
    (j : Fin k) (a : Fin 2) :
    joinDarbouxBasis ω hW bW bO (Fin.natAdd m j, a) = (bO (j, a) : V) := by
  rw [joinDarbouxBasis]
  simp [Basis.map_apply, Basis.reindex_apply, Submodule.coe_prodEquivOfIsCompl']

end Splitting

end Papers.arxiv_2308_00601
