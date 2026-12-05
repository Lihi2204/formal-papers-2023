module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Krylov, Askar Tuganbaev, "Formal
   Matrix Rings: Isomorphism Problem", arXiv:2301.03219v1, https://arxiv.org/abs/2301.03219v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Morita.FormalMatrix.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Matrix.Basis

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Factor Systems and Formal Matrix Rings over a Ring

This module formalizes factor systems $\Sigma = \{s_{ijk}\}_{i,j,k \in \iota}$ of central elements
in an associative unital ring $R$ and the associated formal matrix ring $M(\iota, R, \Sigma)$
(`FormalMatrix ι R fs`, defined as `Ring.FormalMatrix fs.toFormalMatrixPairing`), following
Section 2 of P. A. Krylov and A. A. Tuganbaev, *Formal Matrix Rings:
Isomorphism Problem* (`arXiv:2301.03219v1`), under standard Lean axioms.

## Main declarations

- `FactorSystem`: central factor systems satisfying $s_{iik} = 1 = s_{ikk}$ and the cocycle
  identity $s_{ijk} s_{ik\ell} = s_{ij\ell} s_{jk\ell}$ (Equation (1)).
- `FactorSystem.s_self_middle_eq_mul_right`, `FactorSystem.s_self_middle_eq_mul_left`,
  `FactorSystem.s_self_middle_symm`, `FactorSystem.s_three_eq_one`,
  `FactorSystem.s_three_eq_two`, `FactorSystem.s_three_eq_three`: derived factor relations
  (Equations (2) and (3)).
- `FactorSystem.toFormalMatrixPairing`, `FormalMatrix`: bridge from `FactorSystem` to
  `Ring.FormalMatrixPairing` and `Ring.FormalMatrix`, together with the matrix-entry API
  (`FormalMatrix.toMatrix`, `FormalMatrix.ofMatrix`), elementary matrix units
  `FormalMatrix.single`, and ring isomorphism `FormalMatrix.equivMatrixOfEqOne` onto
  `Matrix ι ι R` when all factors are `1`.
- `FactorSystem.reindex`, `FormalMatrix.reindexRingEquiv`: permutation action $\tau \Sigma$ and
  the induced ring isomorphism $M(\iota, R, \Sigma) \simeq+* M(\iota, R, \tau \Sigma)$.
- `FactorSystem.principalFactorMatrix`, `FactorSystem.factorMatrix`: the symmetric principal
  factor matrix $S = (s_{iji})$ and factor matrices $S_k = (s_{ikj})$.
- `FormalMatrix.equivMatrixOfIsUnit`: ring isomorphism $M(\iota, R, \Sigma) \simeq+* M(\iota, R)$
  whenever all factors $s_{ijk}$ are invertible.

## Source correspondence

- `main.tex`:
  - Equation (1) (lines 57–67): `FactorSystem`, `FactorSystem.toFormalMatrixPairing`,
    `FormalMatrix`, `FormalMatrix.equivMatrixOfEqOne`.
  - Equations (2) and (3) (lines 69–80): `FactorSystem.s_self_middle_eq_mul_right`,
    `FactorSystem.s_self_middle_eq_mul_left`, `FactorSystem.s_self_middle_symm`,
    `FactorSystem.s_three_eq_one`, `FactorSystem.s_three_eq_two`, `FactorSystem.s_three_eq_three`.
  - Permutation action & factor matrices (lines 82–85): `FactorSystem.reindex`,
    `FormalMatrix.reindexRingEquiv`, `FactorSystem.principalFactorMatrix`,
    `FactorSystem.factorMatrix`, `FactorSystem.principalFactorMatrix_reindex`,
    `FactorSystem.factorMatrix_reindex`.
  - Invertible factor trivialization (line 126): `FormalMatrix.equivMatrixOfIsUnit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_03219

open scoped Matrix

universe u v

/-! ### 1. Factor Systems and Derived Identities -/

/-- A **factor system** $\Sigma = \{s_{ijk}\}_{i,j,k \in \iota}$ over a unital associative ring $R$
consists of central elements $s_{ijk} \in Z(R)$ satisfying $s_{iik} = 1 = s_{ikk}$ and the cocycle
associativity relation $s_{ijk} s_{ik\ell} = s_{ij\ell} s_{jk\ell}$. -/
@[ext]
structure FactorSystem (ι : Type u) (R : Type v) [Ring R] where
  /-- The factor element $s_{ijk} \in R$. -/
  s : ι → ι → ι → R
  /-- Each factor lies in the center of $R$. -/
  s_mem_center : ∀ i j k, s i j k ∈ Subring.center R
  /-- Left diagonal normalization $s_{iik} = 1$. -/
  s_self_left : ∀ i k, s i i k = 1
  /-- Right diagonal normalization $s_{ikk} = 1$. -/
  s_self_right : ∀ i k, s i k k = 1
  /-- Cocycle associativity identity $s_{ijk} s_{ik\ell} = s_{ij\ell} s_{jk\ell}$. -/
  s_assoc : ∀ i j k l, s i j k * s i k l = s i j l * s j k l

namespace FactorSystem

section Basic

variable {ι : Type u} {R : Type v} [Ring R] (fs : FactorSystem ι R)

/-- Centrality commutation `fs.s i j k * r = r * fs.s i j k`. -/
theorem s_commute_left (i j k : ι) (r : R) : fs.s i j k * r = r * fs.s i j k :=
  (Subring.mem_center_iff.mp (fs.s_mem_center i j k) r).symm

/-- Centrality commutation `r * fs.s i j k = fs.s i j k * r`. -/
theorem s_commute_right (i j k : ι) (r : R) : r * fs.s i j k = fs.s i j k * r :=
  Subring.mem_center_iff.mp (fs.s_mem_center i j k) r

/-- The diagonal factor $s_{iii}$ equals `1`. -/
@[simp]
theorem s_self_diag (i : ι) : fs.s i i i = 1 :=
  fs.s_self_left i i

/-- First identity in Equation (2): $s_{iji} = s_{ij\ell} s_{ji\ell}$. -/
theorem s_self_middle_eq_mul_right (i j l : ι) :
    fs.s i j i = fs.s i j l * fs.s j i l := by
  have h := fs.s_assoc i j i l
  rw [fs.s_self_left i l, mul_one] at h
  exact h

/-- Second identity in Equation (2): $s_{iji} = s_{\ell ij} s_{\ell ji}$. -/
theorem s_self_middle_eq_mul_left (i j l : ι) :
    fs.s i j i = fs.s l i j * fs.s l j i := by
  have h := fs.s_assoc l i j i
  rw [fs.s_self_right l i, one_mul] at h
  exact h.symm

/-- Symmetry of principal factors in Equation (2): $s_{iji} = s_{jij}$. -/
theorem s_self_middle_symm (i j : ι) :
    fs.s i j i = fs.s j i j := by
  rw [fs.s_self_middle_eq_mul_left i j j, fs.s_self_left j i, mul_one]

/-- First group of relations in Equation (3):
$s_{iji} = s_{jij} = s_{ijk} s_{jik} = s_{kij} s_{kji}$. -/
theorem s_three_eq_one (i j k : ι) :
    fs.s i j i = fs.s j i j ∧
      fs.s i j i = fs.s i j k * fs.s j i k ∧
      fs.s i j i = fs.s k i j * fs.s k j i :=
  ⟨fs.s_self_middle_symm i j,
    fs.s_self_middle_eq_mul_right i j k,
    fs.s_self_middle_eq_mul_left i j k⟩

/-- Second group of relations in Equation (3):
$s_{jkj} = s_{kjk} = s_{jki} s_{kji} = s_{ijk} s_{ikj}$. -/
theorem s_three_eq_two (i j k : ι) :
    fs.s j k j = fs.s k j k ∧
      fs.s j k j = fs.s j k i * fs.s k j i ∧
      fs.s j k j = fs.s i j k * fs.s i k j :=
  fs.s_three_eq_one j k i

/-- Third group of relations in Equation (3):
$s_{iki} = s_{kik} = s_{ikj} s_{kij} = s_{jik} s_{jki}$. -/
theorem s_three_eq_three (i j k : ι) :
    fs.s i k i = fs.s k i k ∧
      fs.s i k i = fs.s i k j * fs.s k i j ∧
      fs.s i k i = fs.s j i k * fs.s j k i :=
  fs.s_three_eq_one i k j

end Basic

/-- The trivial factor system with all factors equal to `1`. -/
def trivial (ι : Type u) (R : Type v) [Ring R] : FactorSystem ι R where
  s _ _ _ := 1
  s_mem_center _ _ _ := Subring.one_mem _
  s_self_left _ _ := rfl
  s_self_right _ _ := rfl
  s_assoc _ _ _ _ := by simp

/-- Evaluation of the trivial factor system at any triple `(i, j, k)`. -/
@[simp]
theorem trivial_s {ι : Type u} {R : Type v} [Ring R] (i j k : ι) :
    (trivial ι R).s i j k = 1 := by
  simp [trivial]

/-! ### 2. Permutation Action and Factor Matrices -/

section ReindexAndMatrices

variable {ι : Type u} {R : Type v} [Ring R]

/-- Reindexing a factor system $\Sigma$ along a permutation $\tau$ via
$(\tau \Sigma)_{ijk} = s_{\tau(i)\tau(j)\tau(k)}$. -/
def reindex (τ : Equiv.Perm ι) (fs : FactorSystem ι R) : FactorSystem ι R where
  s i j k := fs.s (τ i) (τ j) (τ k)
  s_mem_center i j k := fs.s_mem_center (τ i) (τ j) (τ k)
  s_self_left i k := fs.s_self_left (τ i) (τ k)
  s_self_right i k := fs.s_self_right (τ i) (τ k)
  s_assoc i j k l := fs.s_assoc (τ i) (τ j) (τ k) (τ l)

/-- Evaluation of `fs.reindex τ` at `(i, j, k)`. -/
@[simp]
theorem reindex_s (τ : Equiv.Perm ι) (fs : FactorSystem ι R) (i j k : ι) :
    (fs.reindex τ).s i j k = fs.s (τ i) (τ j) (τ k) := by
  simp [reindex]

/-- Reindexing along the identity permutation leaves a factor system unchanged. -/
@[simp]
theorem reindex_refl (fs : FactorSystem ι R) : fs.reindex (Equiv.refl ι) = fs := by
  ext i j k
  simp

/-- Reindexing along a product of permutations composes in order. -/
theorem reindex_trans (τ₁ τ₂ : Equiv.Perm ι) (fs : FactorSystem ι R) :
    (fs.reindex τ₁).reindex τ₂ = fs.reindex (τ₂.trans τ₁) := by
  ext i j k
  simp

/-- The **principal factor matrix** $S = (s_{iji})_{i,j \in \iota}$ of $\Sigma$. -/
def principalFactorMatrix (fs : FactorSystem ι R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ fs.s i j i

/-- Entry evaluation of `fs.principalFactorMatrix`. -/
@[simp]
theorem principalFactorMatrix_apply (fs : FactorSystem ι R) (i j : ι) :
    fs.principalFactorMatrix i j = fs.s i j i := by
  simp [principalFactorMatrix]

/-- Diagonal entries of `fs.principalFactorMatrix` are `1`. -/
theorem principalFactorMatrix_diag (fs : FactorSystem ι R) (i : ι) :
    fs.principalFactorMatrix i i = 1 := by
  simp

/-- The principal factor matrix is symmetric: `S j i = S i j`. -/
theorem principalFactorMatrix_symm (fs : FactorSystem ι R) (i j : ι) :
    fs.principalFactorMatrix j i = fs.principalFactorMatrix i j := by
  simp [fs.s_self_middle_symm i j]

/-- Transpose invariance of the principal factor matrix. -/
theorem principalFactorMatrix_transpose (fs : FactorSystem ι R) :
    fs.principalFactorMatrixᵀ = fs.principalFactorMatrix := by
  ext i j
  exact fs.principalFactorMatrix_symm i j

/-- Principal factor matrix of $\tau \Sigma$ equals `S.submatrix τ τ`. -/
theorem principalFactorMatrix_reindex (τ : Equiv.Perm ι) (fs : FactorSystem ι R) :
    (fs.reindex τ).principalFactorMatrix = fs.principalFactorMatrix.submatrix τ τ := by
  ext i j
  simp

/-- The $k$-th **factor matrix** $S_k = (s_{ikj})_{i,j \in \iota}$ of $\Sigma$. -/
def factorMatrix (fs : FactorSystem ι R) (k : ι) : Matrix ι ι R :=
  Matrix.of fun i j ↦ fs.s i k j

/-- Entry evaluation of `fs.factorMatrix k`. -/
@[simp]
theorem factorMatrix_apply (fs : FactorSystem ι R) (k i j : ι) :
    fs.factorMatrix k i j = fs.s i k j := by
  simp [factorMatrix]

/-- Factor matrix $S_k$ of $\tau \Sigma$ equals `(fs.factorMatrix (τ k)).submatrix τ τ`. -/
theorem factorMatrix_reindex (τ : Equiv.Perm ι) (fs : FactorSystem ι R) (k : ι) :
    (fs.reindex τ).factorMatrix k = (fs.factorMatrix (τ k)).submatrix τ τ := by
  ext i j
  simp

end ReindexAndMatrices

/-! ### 3. Bridge to Canonical Formal Matrix Pairings -/

section PairingBridge

variable {ι : Type u} {R : Type v} [Ring R]

/-- The canonical `Ring.FormalMatrixPairing` induced by a central factor system `fs`, with
diagonal rings `R` and `(R, R)`-bimodules `R`, diagonal pairing `(x, y) ↦ s_{iji} (xy)`, and
off-diagonal pairing `(x, y) ↦ s_{ijk} (xy)`. -/
def toFormalMatrixPairing (fs : FactorSystem ι R) :
    Ring.FormalMatrixPairing (fun _ : ι ↦ R) (fun _ _ : ι ↦ R) where
  mulDiag {i j} _ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ fs.s i j i * (x * y)
          map_zero' := by simp
          map_add' := fun y₁ y₂ ↦ by simp [mul_add] }
      map_zero' := by ext y; simp
      map_add' := fun x₁ x₂ ↦ by ext y; simp [add_mul, mul_add] }
  mulOff {i j k} _ _ _ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ fs.s i j k * (x * y)
          map_zero' := by simp
          map_add' := fun y₁ y₂ ↦ by simp [mul_add] }
      map_zero' := by ext y; simp
      map_add' := fun x₁ x₂ ↦ by ext y; simp [add_mul, mul_add] }
  mulDiag_smul_left {i j} _ r x y := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_eq_mul]
    calc
      fs.s i j i * (r * x * y) = (fs.s i j i * r) * (x * y) := by simp only [mul_assoc]
      _ = (r * fs.s i j i) * (x * y) := by rw [fs.s_commute_left i j i r]
      _ = r * (fs.s i j i * (x * y)) := by simp only [mul_assoc]
  mulDiag_smul_right _ _ _ _ := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, mul_assoc]
  mulDiag_balance _ _ _ _ := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, smul_eq_mul, mul_assoc]
  mulOff_smul_left {i j k} _ _ _ r x y := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_eq_mul]
    calc
      fs.s i j k * (r * x * y) = (fs.s i j k * r) * (x * y) := by simp only [mul_assoc]
      _ = (r * fs.s i j k) * (x * y) := by rw [fs.s_commute_left i j k r]
      _ = r * (fs.s i j k * (x * y)) := by simp only [mul_assoc]
  mulOff_smul_right _ _ _ _ _ _ := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, mul_assoc]
  mulOff_balance _ _ _ _ _ _ := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, smul_eq_mul, mul_assoc]
  assoc_diag_self {i j} _ x y z := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    calc
      fs.s i j i * (x * y) * z = (fs.s j i j * x) * (y * z) := by
        rw [fs.s_self_middle_symm i j]; simp only [mul_assoc]
      _ = (x * fs.s j i j) * (y * z) := by rw [fs.s_commute_left j i j x]
      _ = x * (fs.s j i j * (y * z)) := by simp only [mul_assoc]
  assoc_diag_off {i j l} _ _ _ x y z := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_eq_mul]
    calc
      fs.s i j i * (x * y) * z
        = fs.s i j l * (fs.s j i l * x) * (y * z) := by
          rw [fs.s_self_middle_eq_mul_right i j l]; simp only [mul_assoc]
      _ = fs.s i j l * (x * fs.s j i l) * (y * z) := by rw [fs.s_commute_left j i l x]
      _ = fs.s i j l * (x * (fs.s j i l * (y * z))) := by simp only [mul_assoc]
  assoc_off_diag {i j k} _ _ _ x y z := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    have hjk : fs.s i k j * fs.s i j k = fs.s j k j := by
      rw [fs.s_commute_left i k j (fs.s i j k), ← (fs.s_three_eq_two i j k).2.2]
    calc
      fs.s i k j * (fs.s i j k * (x * y) * z)
        = (fs.s i k j * fs.s i j k) * x * (y * z) := by simp only [mul_assoc]
      _ = (fs.s j k j * x) * (y * z) := by rw [hjk]
      _ = (x * fs.s j k j) * (y * z) := by rw [fs.s_commute_left j k j x]
      _ = x * (fs.s j k j * (y * z)) := by simp only [mul_assoc]
  assoc_off_self {i j k} _ _ _ x y z := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hiki : fs.s i k i * fs.s i j k = fs.s i j i * fs.s j k i := by
      rw [fs.s_commute_left i k i (fs.s i j k), fs.s_assoc i j k i]
    calc
      fs.s i k i * (fs.s i j k * (x * y) * z)
        = (fs.s i k i * fs.s i j k) * x * (y * z) := by simp only [mul_assoc]
      _ = (fs.s i j i * fs.s j k i) * x * (y * z) := by rw [hiki]
      _ = fs.s i j i * (fs.s j k i * x) * (y * z) := by simp only [mul_assoc]
      _ = fs.s i j i * (x * fs.s j k i) * (y * z) := by rw [fs.s_commute_left j k i x]
      _ = fs.s i j i * (x * (fs.s j k i * (y * z))) := by simp only [mul_assoc]
  assoc_off_off {i j k l} _ _ _ _ _ _ x y z := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hikl : fs.s i k l * fs.s i j k = fs.s i j l * fs.s j k l := by
      rw [fs.s_commute_left i k l (fs.s i j k), fs.s_assoc i j k l]
    calc
      fs.s i k l * (fs.s i j k * (x * y) * z)
        = (fs.s i k l * fs.s i j k) * x * (y * z) := by simp only [mul_assoc]
      _ = (fs.s i j l * fs.s j k l) * x * (y * z) := by rw [hikl]
      _ = fs.s i j l * (fs.s j k l * x) * (y * z) := by simp only [mul_assoc]
      _ = fs.s i j l * (x * fs.s j k l) * (y * z) := by rw [fs.s_commute_left j k l x]
      _ = fs.s i j l * (x * (fs.s j k l * (y * z))) := by simp only [mul_assoc]

/-- Diagonal pairing evaluation on `fs.toFormalMatrixPairing`. -/
@[simp]
theorem toFormalMatrixPairing_mulDiag (fs : FactorSystem ι R) {i j : ι} (hij : i ≠ j)
    (x y : R) :
    fs.toFormalMatrixPairing.mulDiag hij x y = fs.s i j i * (x * y) := by
  simp [toFormalMatrixPairing]

/-- Off-diagonal pairing evaluation on `fs.toFormalMatrixPairing`. -/
@[simp]
theorem toFormalMatrixPairing_mulOff (fs : FactorSystem ι R) {i j k : ι} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) (x y : R) :
    fs.toFormalMatrixPairing.mulOff hij hjk hik x y = fs.s i j k * (x * y) := by
  simp [toFormalMatrixPairing]

end PairingBridge

end FactorSystem

/-! ### 4. The Formal Matrix Ring $M(\iota, R, \Sigma)$ -/

/-- The **formal matrix ring** $M(\iota, R, \Sigma)$ over a unital associative ring $R$ with
respect to a factor system $\Sigma$, defined as `Ring.FormalMatrix fs.toFormalMatrixPairing`. -/
abbrev FormalMatrix (ι : Type u) (R : Type v) [Ring R] (fs : FactorSystem ι R) :
    Type (max u v) :=
  Ring.FormalMatrix fs.toFormalMatrixPairing

namespace FormalMatrix

section MatrixBridge

variable {ι : Type u} {R : Type v} [Ring R] {fs : FactorSystem ι R}

/-- Construct a formal matrix from a `Matrix ι ι R`. -/
def ofMatrix (M : Matrix ι ι R) : FormalMatrix ι R fs where
  diag i := M i i
  offDiag i j _ := M i j

variable [DecidableEq ι]

/-- Assemble the diagonal and off-diagonal entries of a formal matrix into a `Matrix ι ι R`. -/
def toMatrix (A : FormalMatrix ι R fs) : Matrix ι ι R :=
  Matrix.of fun i j ↦ if hij : i = j then A.diag i else A.offDiag i j hij

/-- Underlying matrix of `ofMatrix M` is `M`. -/
@[simp]
theorem toMatrix_ofMatrix (M : Matrix ι ι R) :
    (ofMatrix (fs := fs) M).toMatrix = M := by
  ext i j
  by_cases hij : i = j <;> simp [toMatrix, ofMatrix, hij]

/-- Wrapping `A.toMatrix` recovers `A`. -/
@[simp]
theorem ofMatrix_toMatrix (A : FormalMatrix ι R fs) :
    ofMatrix A.toMatrix = A := by
  ext i j hij
  · simp [toMatrix, ofMatrix]
  · simp [toMatrix, ofMatrix, hij]

/-- Extensionality of formal matrices via their assembled `Matrix ι ι R` entries. -/
theorem ext {A B : FormalMatrix ι R fs} (h : ∀ i j, A.toMatrix i j = B.toMatrix i j) :
    A = B := by
  rw [← ofMatrix_toMatrix A, ← ofMatrix_toMatrix B]
  congr 1
  ext i j
  exact h i j

/-- Underlying matrix of `0`. -/
@[simp]
theorem toMatrix_zero : (0 : FormalMatrix ι R fs).toMatrix = 0 := by
  ext i j
  by_cases hij : i = j <;> simp [toMatrix, hij]

/-- Underlying matrix of `A + B`. -/
@[simp]
theorem toMatrix_add (A B : FormalMatrix ι R fs) :
    (A + B).toMatrix = A.toMatrix + B.toMatrix := by
  ext i j
  by_cases hij : i = j <;> simp [toMatrix, hij]

/-- Underlying matrix of `-A`. -/
@[simp]
theorem toMatrix_neg (A : FormalMatrix ι R fs) :
    (-A).toMatrix = -A.toMatrix := by
  ext i j
  by_cases hij : i = j <;> simp [toMatrix, hij]

/-- Underlying matrix of `A - B`. -/
@[simp]
theorem toMatrix_sub (A B : FormalMatrix ι R fs) :
    (A - B).toMatrix = A.toMatrix - B.toMatrix := by
  ext i j
  by_cases hij : i = j <;> simp [toMatrix, hij]

/-- Underlying matrix of a finite sum of formal matrices. -/
@[simp]
theorem toMatrix_sum {κ : Type*} (s : Finset κ) (f : κ → FormalMatrix ι R fs) :
    (∑ x ∈ s, f x).toMatrix = ∑ x ∈ s, (f x).toMatrix := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Underlying matrix of scalar multiplication `c • A`. -/
@[simp]
theorem toMatrix_smul {k : Type*} [SMul k R] (c : k) (A : FormalMatrix ι R fs) :
    (c • A).toMatrix = c • A.toMatrix := by
  ext i j
  by_cases hij : i = j <;> simp [toMatrix, hij]

/-- Underlying matrix of `1`. -/
@[simp]
theorem toMatrix_one : (1 : FormalMatrix ι R fs).toMatrix = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [toMatrix]
  · simp [toMatrix, Matrix.one_apply_ne hij, hij]

/-- Entry formula for multiplication in `FormalMatrix ι R fs`:
$(AB)_{ij} = \sum_k s_{ikj} a_{ik} b_{kj}$. -/
@[simp]
theorem toMatrix_mul_apply [Fintype ι] (A B : FormalMatrix ι R fs) (i j : ι) :
    (A * B).toMatrix i j = ∑ k : ι, fs.s i k j * A.toMatrix i k * B.toMatrix k j := by
  by_cases hij : i = j
  · subst hij
    simp only [toMatrix, Matrix.of_apply, ↓reduceDIte, Ring.FormalMatrix.mul_diag,
      FactorSystem.toFormalMatrixPairing_mulDiag]
    conv_lhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceDIte, fs.s_self_diag, one_mul]
    congr 1
    simp only [ne_eq, not_true_eq_false, ↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hk).1.symm
    simp [hik, hik.symm, mul_assoc]
  · simp only [toMatrix, Matrix.of_apply, hij, ↓reduceDIte, Ring.FormalMatrix.mul_offDiag,
      FactorSystem.toFormalMatrixPairing_mulOff, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    conv_rhs =>
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    simp only [hij, ↓reduceDIte, fs.s_self_left, fs.s_self_right, one_mul]
    have hsum :
        (∑ k : ι, if hk : i ≠ k ∧ k ≠ j then
          fs.s i k j * (A.offDiag i k hk.1 * B.offDiag k j hk.2) else 0) =
        ∑ k ∈ (Finset.univ.erase i).erase j,
          fs.s i k j * (if hik : i = k then A.diag i else A.offDiag i k hik) *
            (if hkj : k = j then B.diag k else B.offDiag k j hkj) := by
      rw [← Finset.sum_erase_add Finset.univ (fun k ↦ if hk : i ≠ k ∧ k ≠ j then
        fs.s i k j * (A.offDiag i k hk.1 * B.offDiag k j hk.2) else 0) (Finset.mem_univ i),
        ← Finset.sum_erase_add (Finset.univ.erase i) (fun k ↦ if hk : i ≠ k ∧ k ≠ j then
          fs.s i k j * (A.offDiag i k hk.1 * B.offDiag k j hk.2) else 0)
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hik : i ≠ k := ((Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1).symm
      simp [hik, hkj, mul_assoc]
    rw [hsum]
    abel

end MatrixBridge

/-! ### 5. Standard Basis Matrices and Comparison with Ordinary Matrix Rings -/

section Basis

variable {ι : Type u} {R : Type v} [Ring R] {fs : FactorSystem ι R} [DecidableEq ι]

/-- The elementary matrix unit $E_{ij}(r)$ with `r` in position `(i, j)` and `0` elsewhere. -/
def single (i j : ι) (r : R) : FormalMatrix ι R fs :=
  ofMatrix (Matrix.single i j r)

/-- Underlying matrix of `FormalMatrix.single i j r`. -/
@[simp]
theorem toMatrix_single (i j : ι) (r : R) :
    (single (fs := fs) i j r).toMatrix = Matrix.single i j r := by
  simp [single]

/-- Elementary matrix unit with `0` entry vanishes. -/
@[simp]
theorem single_zero (i j : ι) :
    single (fs := fs) i j 0 = 0 := by
  refine FormalMatrix.ext fun p q ↦ ?_
  simp

/-- Additivity of `FormalMatrix.single` in the entry argument. -/
theorem single_add (i j : ι) (a b : R) :
    single (fs := fs) i j (a + b) = single i j a + single i j b := by
  refine FormalMatrix.ext fun p q ↦ ?_
  simp [Matrix.single_add]

/-- Negation of `FormalMatrix.single` in the entry argument. -/
theorem single_neg (i j : ι) (a : R) :
    single (fs := fs) i j (-a) = -single i j a := by
  refine FormalMatrix.ext fun p q ↦ ?_
  by_cases hp : i = p <;> by_cases hq : j = q <;> simp [hp, hq]

variable [Fintype ι]

/-- Product of matching elementary matrix units:
$E_{ij}(a) \cdot E_{jk}(b) = E_{ik}(s_{ijk} a b)$. -/
@[simp]
theorem single_mul_single (i j k : ι) (a b : R) :
    single (fs := fs) i j a * single j k b = single i k (fs.s i j k * a * b) := by
  refine FormalMatrix.ext fun p q ↦ ?_
  rw [toMatrix_mul_apply]
  by_cases hp : i = p
  · subst hp
    by_cases hq : k = q
    · subst hq
      rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hmj
        simp [Ne.symm hmj]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    · simp [Matrix.single_apply, hq]
  · simp [Matrix.single_apply, hp]

/-- Product of non-matching elementary matrix units vanishes when `j ≠ j'`. -/
@[simp]
theorem single_mul_single_of_ne (i j j' k : ι) (h : j ≠ j') (a b : R) :
    single (fs := fs) i j a * single j' k b = 0 := by
  refine FormalMatrix.ext fun p q ↦ ?_
  rw [toMatrix_mul_apply]
  simp only [toMatrix_zero, Matrix.zero_apply, toMatrix_single]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hmj : j = m
  · subst hmj
    simp [Matrix.single_apply, h.symm]
  · simp [Matrix.single_apply, hmj]

/-- Expansion of any formal matrix as a sum of elementary matrix units. -/
theorem eq_sum_single (A : FormalMatrix ι R fs) :
    A = ∑ i : ι, ∑ j : ι, single i j (A.toMatrix i j) := by
  refine FormalMatrix.ext fun p q ↦ ?_
  calc
    A.toMatrix p q = (∑ i, ∑ j, Matrix.single i j (A.toMatrix i j)) p q :=
      congrFun (congrFun (Matrix.matrix_eq_sum_single A.toMatrix) p) q
    _ = (∑ i : ι, ∑ j : ι, single (fs := fs) i j (A.toMatrix i j)).toMatrix p q := by
      simp [toMatrix_sum, toMatrix_single]

end Basis

section MatrixComparison

variable {ι : Type u} {R : Type v} [Ring R] {fs : FactorSystem ι R} [Fintype ι] [DecidableEq ι]

/-- When every factor $s_{ijk}$ equals `1`, $M(\iota, R, \Sigma)$ is canonically ring-isomorphic to
the ordinary matrix ring `Matrix ι ι R`. -/
def equivMatrixOfEqOne (h1 : ∀ i j k, fs.s i j k = 1) :
    FormalMatrix ι R fs ≃+* Matrix ι ι R where
  toFun A := A.toMatrix
  invFun M := ofMatrix M
  left_inv A := ofMatrix_toMatrix A
  right_inv M := toMatrix_ofMatrix M
  map_mul' A B := by
    ext i j
    simp [toMatrix_mul_apply, h1, Matrix.mul_apply]
  map_add' A B := toMatrix_add A B

/-- Forward application of `equivMatrixOfEqOne`. -/
@[simp]
theorem equivMatrixOfEqOne_apply (h1 : ∀ i j k, fs.s i j k = 1)
    (A : FormalMatrix ι R fs) :
    equivMatrixOfEqOne h1 A = A.toMatrix := by
  simp [equivMatrixOfEqOne]

/-- Inverse application of `equivMatrixOfEqOne`. -/
@[simp]
theorem equivMatrixOfEqOne_symm_apply (h1 : ∀ i j k, fs.s i j k = 1)
    (M : Matrix ι ι R) :
    (equivMatrixOfEqOne h1).symm M = ofMatrix M := by
  simp [equivMatrixOfEqOne]

/-- Ring isomorphism between `FormalMatrix ι R (FactorSystem.trivial ι R)` and `Matrix ι ι R`. -/
def equivMatrixOfTrivial :
    FormalMatrix ι R (FactorSystem.trivial ι R) ≃+* Matrix ι ι R :=
  equivMatrixOfEqOne fun _ _ _ ↦ by simp

end MatrixComparison

/-! ### 6. Permutation Isomorphism and Invertible-Factor Trivialization -/

section ReindexAndUnits

variable {ι : Type u} {R : Type v} [Ring R] [Fintype ι] [DecidableEq ι]

/-- The canonical ring isomorphism $M(\iota, R, \Sigma) \simeq+* M(\iota, R, \tau \Sigma)$ sending
$A = (a_{ij})$ to $\tau A = (a_{\tau(i)\tau(j)})$. -/
def reindexRingEquiv (τ : Equiv.Perm ι) (fs : FactorSystem ι R) :
    FormalMatrix ι R fs ≃+* FormalMatrix ι R (fs.reindex τ) where
  toFun A := ofMatrix (A.toMatrix.submatrix τ τ)
  invFun B := ofMatrix (B.toMatrix.submatrix τ.symm τ.symm)
  left_inv A := by
    refine FormalMatrix.ext fun i j ↦ ?_
    simp
  right_inv B := by
    refine FormalMatrix.ext fun i j ↦ ?_
    simp
  map_mul' A B := by
    refine FormalMatrix.ext fun i j ↦ ?_
    simp only [toMatrix_ofMatrix, Matrix.submatrix_apply, toMatrix_mul_apply,
      FactorSystem.reindex_s]
    exact (Equiv.sum_comp τ fun k ↦
      fs.s (τ i) k (τ j) * A.toMatrix (τ i) k * B.toMatrix k (τ j)).symm
  map_add' A B := by
    refine FormalMatrix.ext fun i j ↦ ?_
    simp

/-- Entry formula for `reindexRingEquiv`. -/
@[simp]
theorem reindexRingEquiv_apply_toMatrix (τ : Equiv.Perm ι) (fs : FactorSystem ι R)
    (A : FormalMatrix ι R fs) (i j : ι) :
    (reindexRingEquiv τ fs A).toMatrix i j = A.toMatrix (τ i) (τ j) := by
  simp [reindexRingEquiv]

/-- Entry formula for `(reindexRingEquiv τ fs).symm`. -/
@[simp]
theorem reindexRingEquiv_symm_apply_toMatrix (τ : Equiv.Perm ι) (fs : FactorSystem ι R)
    (B : FormalMatrix ι R (fs.reindex τ)) (i j : ι) :
    ((reindexRingEquiv τ fs).symm B).toMatrix i j = B.toMatrix (τ.symm i) (τ.symm j) := by
  simp [reindexRingEquiv]

/-- When $\iota$ is nonempty and every factor $s_{ijk}$ is invertible in $R$, the rescaling
$A = (a_{ij}) \mapsto (s_{i_0 i j} a_{ij})$ is a ring isomorphism
$M(\iota, R, \Sigma) \simeq+* M(\iota, R)$. In particular, an $(s1)$-ring $M(n, R, s)$ with
invertible $s$ is isomorphic to the ordinary matrix ring $M(n, R)$. -/
noncomputable def equivMatrixOfIsUnit {fs : FactorSystem ι R} [Nonempty ι]
    (hu : ∀ i j k, IsUnit (fs.s i j k)) :
    FormalMatrix ι R fs ≃+* Matrix ι ι R := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let u : ι → ι → Rˣ := fun i j ↦ (hu i₀ i j).unit
  let uInv : ι → ι → R := fun i j ↦ ↑(u i j)⁻¹
  refine
    { toFun := fun A ↦ Matrix.of fun i j ↦ (u i j : R) * A.toMatrix i j
      invFun := fun M ↦ ofMatrix (Matrix.of fun i j ↦ uInv i j * M i j)
      left_inv := fun A ↦ by
        refine FormalMatrix.ext fun i j ↦ ?_
        simp [uInv, ← mul_assoc]
      right_inv := fun M ↦ by
        ext i j
        simp [uInv, ← mul_assoc]
      map_mul' := fun A B ↦ by
        ext i j
        simp only [Matrix.of_apply, toMatrix_mul_apply, Finset.mul_sum, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcoc : (u i j : R) * fs.s i k j = (u i k : R) * (u k j : R) := by
          change fs.s i₀ i j * fs.s i k j = fs.s i₀ i k * fs.s i₀ k j
          exact (fs.s_assoc i₀ i k j).symm
        have hcomm : (u k j : R) * A.toMatrix i k = A.toMatrix i k * (u k j : R) :=
          fs.s_commute_left i₀ k j (A.toMatrix i k)
        calc
          (u i j : R) * (fs.s i k j * A.toMatrix i k * B.toMatrix k j)
            = ((u i j : R) * fs.s i k j) * A.toMatrix i k * B.toMatrix k j := by
              simp only [mul_assoc]
          _ = ((u i k : R) * (u k j : R)) * A.toMatrix i k * B.toMatrix k j := by
              rw [hcoc]
          _ = (u i k : R) * ((u k j : R) * A.toMatrix i k) * B.toMatrix k j := by
              simp only [mul_assoc]
          _ = (u i k : R) * (A.toMatrix i k * (u k j : R)) * B.toMatrix k j := by
              rw [hcomm]
          _ = ((u i k : R) * A.toMatrix i k) * ((u k j : R) * B.toMatrix k j) := by
              simp only [mul_assoc]
      map_add' := fun A B ↦ by
        ext i j
        simp [mul_add] }

/-- Entry formula for `equivMatrixOfIsUnit`. -/
theorem equivMatrixOfIsUnit_apply {fs : FactorSystem ι R} [Nonempty ι]
    (hu : ∀ i j k, IsUnit (fs.s i j k)) (A : FormalMatrix ι R fs) (i j : ι) :
    equivMatrixOfIsUnit hu A i j = fs.s (Classical.arbitrary ι) i j * A.toMatrix i j := by
  simp only [equivMatrixOfIsUnit, RingEquiv.coe_mk, Equiv.coe_fn_mk, Matrix.of_apply]
  rfl

end ReindexAndUnits

end FormalMatrix

end Papers.arxiv_2301_03219
