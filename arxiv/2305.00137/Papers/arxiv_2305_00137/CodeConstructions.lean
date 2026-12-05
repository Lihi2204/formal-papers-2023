module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00137.CharacteristicFunction
public import Papers.arxiv_2305_00137.CycleCounting
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.GroupTheory.FiniteAbelian.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Spatially-Coupled QLDPC Code Constructions and General Parameters

Formalization of Section IV.B and Section VI.A (general parameters) of Siyi Yang and Robert
Calderbank, *Spatially-Coupled QLDPC Codes* (`arXiv:2305.00137v6`), under standard Lean axioms:

* **Examples 6–7** (`cons: HGP`, `2D-SC HGP` codes, formalized as `example8_*`): `hgpCharFunc`,
  algebraic commutation for all `(m₁, m₂)` (`example8_hgp_laurentSymplectic_eq_zero`),
  lifting (`hgpCharFunc_eq_charFunc`), and CSS stabilizer (`example8_hgp_isStabilizerGroup`);
* **Remark 6** (`QA-LP` codes): group-algebra commutation (`qalpCharFunc_symplectic_eq_zero`) for
  any abelian group `G` and finite abelian decomposition (`remark6_qalp_isomorphic_sc_hgp`) via
  `AddCommGroup.equiv_directSum_zmod_of_finite'`;
* **Construction 1** (`2D-SC XYZ` codes): `xyzCharFunc`, unconditional Laurent commutation
  (`construction1_xyz_laurentSymplectic_eq_zero`), stabilizer theorem under `-I ∉ S`, and
  unconditional concrete `1 × 1` `[[4, 1]]` XYZ stabilizer proof (`xyz1x1_isStabilizerGroup`);
* **Example 8** (`exam: other example lifting`, formalized as `example9_*`, lifting eq. (34)):
  `example9_charFunc` using `circulantShiftZ z` blocks and commutation for all `[NeZero z]` and
  `e, g, y : ℤ` (`example9_laurentSymplectic_eq_zero`);
* **Remark 7**: general 1D Generalized Bicycle (GB) code CSS stabilizer theorem
  (`remark7_gb_isStabilizerGroup`) and the `[[126, 28]]` GB code matching eqs. (53)–(54)
  modulo `U ^ 63 - 1` (`gb126_isStabilizerGroup`).
-/

public section

namespace Papers.arxiv_2305_00137

open scoped BigOperators Matrix Kronecker
open QuantumInformation PaperLib

/-! ### Section 0: Algebraic Char-2 and Block-Reindex Helpers -/

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private theorem monoidAlg_add_self {M : Type*} (p : AddMonoidAlgebra (ZMod 2) M) : p + p = 0 := by
  ext m; change p.coeff m + p.coeff m = 0; exact zmod2_add_self _

private theorem monoidAlgMatrix_add_self {α β M : Type*}
    (A : Matrix α β (AddMonoidAlgebra (ZMod 2) M)) : A + A = 0 :=
  Matrix.ext fun i j ↦ monoidAlg_add_self (A i j)

private theorem monoidAlgMatrix_eq_iff_add_eq_zero {α β M : Type*}
    (A B : Matrix α β (AddMonoidAlgebra (ZMod 2) M)) : A + B = 0 ↔ A = B := by
  constructor
  · intro h
    calc A = A + (B + B) := by rw [monoidAlgMatrix_add_self, add_zero]
      _ = (A + B) + B := (add_assoc _ _ _).symm
      _ = B := by rw [h, zero_add]
  · rintro rfl; exact monoidAlgMatrix_add_self A

private theorem map_kroneckerMap_ringHom {α β γ δ R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (A : Matrix α β R) (B : Matrix γ δ R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.kroneckerMap_apply]

private theorem map_one_ringHom {α R S : Type*} [DecidableEq α] [Ring R] [Ring S]
    (f : R →+* S) : (1 : Matrix α α R).map f = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem biLaurent_two_eq_zero : (2 : BiLaurentF2) = 0 := by
  have h1 : (1 : BiLaurentF2) = LaurentPolynomial.C (LaurentPolynomial.C (1 : ZMod 2)) := rfl
  have h0 : (0 : BiLaurentF2) = LaurentPolynomial.C (LaurentPolynomial.C (0 : ZMod 2)) := by simp
  rw [show (2 : BiLaurentF2) = 1 + 1 by ring, h1, ← map_add, ← map_add]
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rw [h2, h0]

private theorem biLaurent_add_self (x : BiLaurentF2) : x + x = 0 := by
  calc x + x = (2 : BiLaurentF2) * x := by ring
    _ = 0 := by rw [biLaurent_two_eq_zero, zero_mul]

private theorem biLaurentMatrix_add_self {α β : Type*} (A : Matrix α β BiLaurentF2) :
    A + A = 0 :=
  Matrix.ext fun i j ↦ biLaurent_add_self (A i j)

private theorem laurentSymplectic_reindex_eq {ι κ : Type*} [Fintype κ]
    {r n : ℕ} (er : ι ≃ Fin r) (ec : κ ≃ Fin n)
    (XBlk ZBlk : Matrix ι κ BiLaurentF2) :
    let P : PauliLaurentMatrix r n := (Matrix.reindex er ec XBlk, Matrix.reindex er ec ZBlk)
    laurentSymplectic P P.invUV =
      Matrix.reindex er er
        (XBlk * (ZBlk.map biLaurentInv)ᵀ + ZBlk * (XBlk.map biLaurentInv)ᵀ) := by
  intro P
  rw [laurentSymplectic_def]
  ext a b
  simp only [P, PauliLaurentMatrix.invUV_fst, PauliLaurentMatrix.invUV_snd, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [← Fintype.sum_equiv ec.symm _ _ (fun _ ↦ rfl),
    ← Fintype.sum_equiv ec.symm _ _ (fun _ ↦ rfl)]

private theorem charFunc_ext {r n : ℕ} (P Q : PauliLaurentMatrix r n)
    (h1 : P.1 = Q.1) (h2 : P.2 = Q.2) : P = Q :=
  Prod.ext h1 h2

private theorem charFunc_fst_apply {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (a : Fin r) (b : Fin n) :
    (charFunc H).1 a b = ∑ i : Fin (m₁ + 1), ∑ j : Fin (m₂ + 1),
      LaurentPolynomial.C (LaurentPolynomial.C (H i j a b).xBit) *
        LaurentPolynomial.monomial (ZMod 2) (i : ℤ) (j : ℤ) := rfl

private theorem charFunc_snd_apply {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (a : Fin r) (b : Fin n) :
    (charFunc H).2 a b = ∑ i : Fin (m₁ + 1), ∑ j : Fin (m₂ + 1),
      LaurentPolynomial.C (LaurentPolynomial.C (H i j a b).zBit) *
        LaurentPolynomial.monomial (ZMod 2) (i : ℤ) (j : ℤ) := rfl

private theorem pauliE_def {N : ℕ} (a b : Fin N → ZMod 2) :
    pauliE a b = (Complex.I ^ (∑ k : Fin N, (a k).val * (b k).val)) • pauliD a b := rfl

/-! ### Section 1: Examples 6–7 (`cons: HGP`, `2D-SC HGP`, `SC_QLDPC_QuantumJournal.tex:776-851`) -/

section HGPConstructions

/-- Row index equivalence `(Fin n₂ × Fin r₁) ⊕ (Fin r₂ × Fin n₁) ≃ Fin (r₁ * n₂ + r₂ * n₁)`. -/
def hgpRowEquiv (r₁ n₁ r₂ n₂ : ℕ) :
    (Fin n₂ × Fin r₁) ⊕ (Fin r₂ × Fin n₁) ≃ Fin (r₁ * n₂ + r₂ * n₁) :=
  ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv).trans
    (Fin.castOrderIso (by ring)).toEquiv

/-- Column index equivalence `(Fin n₂ × Fin n₁) ⊕ (Fin r₂ × Fin r₁) ≃ Fin (r₁ * r₂ + n₁ * n₂)`. -/
def hgpColEquiv (r₁ n₁ r₂ n₂ : ℕ) :
    (Fin n₂ × Fin n₁) ⊕ (Fin r₂ × Fin r₁) ≃ Fin (r₁ * r₂ + n₁ * n₂) :=
  ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv).trans
    (Fin.castOrderIso (by ring)).toEquiv

/-- `X`-component block matrix for Examples 6–7 (`cons: HGP`, `2D-SC HGP`) prior to flattening. -/
noncomputable def hgpXBlock (m₁ m₂ : ℕ) {r₁ n₁ r₂ n₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) BiLaurentF2)
    (B : Matrix (Fin r₂) (Fin n₂) BiLaurentF2) :
    Matrix ((Fin n₂ × Fin r₁) ⊕ (Fin r₂ × Fin n₁))
      ((Fin n₂ × Fin n₁) ⊕ (Fin r₂ × Fin r₁)) BiLaurentF2 :=
  Matrix.fromBlocks
    ((1 : Matrix (Fin n₂) (Fin n₂) BiLaurentF2) ⊗ₖ A)
    ((complementaryMatrix m₁ m₂ B)ᵀ ⊗ₖ (1 : Matrix (Fin r₁) (Fin r₁) BiLaurentF2))
    0 0

/-- `Z`-component block matrix for Examples 6–7 (`cons: HGP`, `2D-SC HGP`) prior to flattening. -/
noncomputable def hgpZBlock (m₁ m₂ : ℕ) {r₁ n₁ r₂ n₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) BiLaurentF2)
    (B : Matrix (Fin r₂) (Fin n₂) BiLaurentF2) :
    Matrix ((Fin n₂ × Fin r₁) ⊕ (Fin r₂ × Fin n₁))
      ((Fin n₂ × Fin n₁) ⊕ (Fin r₂ × Fin r₁)) BiLaurentF2 :=
  Matrix.fromBlocks 0 0
    (B ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) BiLaurentF2))
    ((1 : Matrix (Fin r₂) (Fin r₂) BiLaurentF2) ⊗ₖ (complementaryMatrix m₁ m₂ A)ᵀ)

/-- Characteristic function $\mathbf{F}(U, V)$ of Examples 6–7 (`cons: HGP`, 2D-SC HGP code). -/
noncomputable def hgpCharFunc (m₁ m₂ : ℕ) {r₁ n₁ r₂ n₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) BiLaurentF2)
    (B : Matrix (Fin r₂) (Fin n₂) BiLaurentF2) :
    PauliLaurentMatrix (r₁ * n₂ + r₂ * n₁) (r₁ * r₂ + n₁ * n₂) :=
  (Matrix.reindex (hgpRowEquiv r₁ n₁ r₂ n₂) (hgpColEquiv r₁ n₁ r₂ n₂) (hgpXBlock m₁ m₂ A B),
   Matrix.reindex (hgpRowEquiv r₁ n₁ r₂ n₂) (hgpColEquiv r₁ n₁ r₂ n₂) (hgpZBlock m₁ m₂ A B))

theorem hgpCharFunc_def (m₁ m₂ : ℕ) {r₁ n₁ r₂ n₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) BiLaurentF2)
    (B : Matrix (Fin r₂) (Fin n₂) BiLaurentF2) :
    hgpCharFunc m₁ m₂ A B =
      (Matrix.reindex (hgpRowEquiv r₁ n₁ r₂ n₂) (hgpColEquiv r₁ n₁ r₂ n₂) (hgpXBlock m₁ m₂ A B),
       Matrix.reindex (hgpRowEquiv r₁ n₁ r₂ n₂) (hgpColEquiv r₁ n₁ r₂ n₂)
         (hgpZBlock m₁ m₂ A B)) := by
  rfl

private theorem hgpBlock_symplectic_eq_zero (m₁ m₂ : ℕ) {r₁ n₁ r₂ n₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) BiLaurentF2)
    (B : Matrix (Fin r₂) (Fin n₂) BiLaurentF2) :
    hgpXBlock m₁ m₂ A B * ((hgpZBlock m₁ m₂ A B).map biLaurentInv)ᵀ +
      hgpZBlock m₁ m₂ A B * ((hgpXBlock m₁ m₂ A B).map biLaurentInv)ᵀ = 0 := by
  have h12 :
      ((1 : Matrix (Fin n₂) (Fin n₂) BiLaurentF2) ⊗ₖ A) *
          ((B.map biLaurentInv)ᵀ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) BiLaurentF2)) +
        ((complementaryMatrix m₁ m₂ B)ᵀ ⊗ₖ (1 : Matrix (Fin r₁) (Fin r₁) BiLaurentF2)) *
          ((1 : Matrix (Fin r₂) (Fin r₂) BiLaurentF2) ⊗ₖ
            ((complementaryMatrix m₁ m₂ A).map biLaurentInv)) = 0 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one, complementaryMatrix_invUV,
      complementaryMatrix_eq_smul_map, Matrix.transpose_smul,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      LaurentPolynomial.monomial_mul_monomial]
    simp only [add_neg_cancel, LaurentPolynomial.monomial_zero_zero, one_smul]
    exact biLaurentMatrix_add_self _
  have h21 :
      (B ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) BiLaurentF2)) *
          ((1 : Matrix (Fin n₂) (Fin n₂) BiLaurentF2) ⊗ₖ (A.map biLaurentInv)ᵀ) +
        ((1 : Matrix (Fin r₂) (Fin r₂) BiLaurentF2) ⊗ₖ (complementaryMatrix m₁ m₂ A)ᵀ) *
          (((complementaryMatrix m₁ m₂ B).map biLaurentInv) ⊗ₖ
            (1 : Matrix (Fin r₁) (Fin r₁) BiLaurentF2)) = 0 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one, complementaryMatrix_invUV,
      complementaryMatrix_eq_smul_map, Matrix.transpose_smul,
      Matrix.kronecker_smul, Matrix.smul_kronecker, smul_smul,
      LaurentPolynomial.monomial_mul_monomial]
    simp only [add_neg_cancel, LaurentPolynomial.monomial_zero_zero, one_smul]
    exact biLaurentMatrix_add_self _
  have hXmap : (hgpXBlock m₁ m₂ A B).map biLaurentInv =
      Matrix.fromBlocks ((1 : Matrix (Fin n₂) (Fin n₂) BiLaurentF2) ⊗ₖ A.map biLaurentInv)
        (((complementaryMatrix m₁ m₂ B).map biLaurentInv)ᵀ ⊗ₖ
          (1 : Matrix (Fin r₁) (Fin r₁) BiLaurentF2)) 0 0 := by
    ext (i | i) (j | j) <;>
      simp [hgpXBlock, Matrix.kroneckerMap_apply, Matrix.one_apply] <;> split_ifs <;> simp
  have hZmap : (hgpZBlock m₁ m₂ A B).map biLaurentInv =
      Matrix.fromBlocks 0 0
        (B.map biLaurentInv ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) BiLaurentF2))
        ((1 : Matrix (Fin r₂) (Fin r₂) BiLaurentF2) ⊗ₖ
          ((complementaryMatrix m₁ m₂ A).map biLaurentInv)ᵀ) := by
    ext (i | i) (j | j) <;>
      simp [hgpZBlock, Matrix.kroneckerMap_apply, Matrix.one_apply] <;> split_ifs <;> simp
  rw [hXmap, hZmap, Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose]
  simp only [hgpXBlock, hgpZBlock, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.transpose_zero, add_zero, zero_add,
    ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, Matrix.transpose_transpose]
  rw [h12, h21, Matrix.fromBlocks_zero]

/-- **Examples 6–7 (`cons: HGP`, `example8_*`, algebraic commutation)**: for `m₁, m₂ : ℕ` and
bivariate Laurent `A, B`, $\langle \mathbf{F}(U,V), \mathbf{F}(U^{-1},V^{-1}) \rangle_s = 0$. -/
theorem example8_hgp_laurentSymplectic_eq_zero (m₁ m₂ : ℕ) {r₁ n₁ r₂ n₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) BiLaurentF2)
    (B : Matrix (Fin r₂) (Fin n₂) BiLaurentF2) :
    laurentSymplectic (hgpCharFunc m₁ m₂ A B) (hgpCharFunc m₁ m₂ A B).invUV = 0 := by
  rw [hgpCharFunc_def, laurentSymplectic_reindex_eq, hgpBlock_symplectic_eq_zero]
  exact Matrix.ext fun a b ↦ by simp

/-- Build a bivariate polynomial matrix over `BiLaurentF2` from `(m₁ + 1) × (m₂ + 1)` binary
component matrices. -/
noncomputable def polyMatrixOfComponents {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) (ZMod 2)) :
    Matrix (Fin r) (Fin n) BiLaurentF2 :=
  Matrix.of fun a b ↦ ∑ i : Fin (m₁ + 1), ∑ j : Fin (m₂ + 1),
    LaurentPolynomial.C (LaurentPolynomial.C (H i j a b)) *
      LaurentPolynomial.monomial (ZMod 2) (i : ℤ) (j : ℤ)

@[simp]
theorem polyMatrixOfComponents_apply {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) (ZMod 2))
    (a : Fin r) (b : Fin n) :
    polyMatrixOfComponents H a b = ∑ i : Fin (m₁ + 1), ∑ j : Fin (m₂ + 1),
      LaurentPolynomial.C (LaurentPolynomial.C (H i j a b)) *
        LaurentPolynomial.monomial (ZMod 2) (i : ℤ) (j : ℤ) := by rfl

/-- Component Pauli matrices `H_{i,j}` (`0 ≤ i ≤ m₁`, `0 ≤ j ≤ m₂`) of the 2D-SC HGP code built
from classical component matrices `A_comp` and `B_comp`. -/
def hgpComponents (m₁ m₂ : ℕ) {r₁ n₁ r₂ n₂ : ℕ}
    (A_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    Fin (m₁ + 1) → Fin (m₂ + 1) →
      Matrix (Fin (r₁ * n₂ + r₂ * n₁)) (Fin (r₁ * r₂ + n₁ * n₂)) PauliSymbol :=
  fun i j ↦ Matrix.reindex (hgpRowEquiv r₁ n₁ r₂ n₂) (hgpColEquiv r₁ n₁ r₂ n₂)
    (Matrix.fromBlocks
      (Matrix.of fun (p : Fin n₂ × Fin r₁) (q : Fin n₂ × Fin n₁) ↦
        if p.1 = q.1 then PauliSymbol.ofBits (A_comp i j p.2 q.2) 0 else .I)
      (Matrix.of fun (p : Fin n₂ × Fin r₁) (q : Fin r₂ × Fin r₁) ↦
        if p.2 = q.2 then
          PauliSymbol.ofBits (B_comp i.rev j.rev q.1 p.1) 0 else .I)
      (Matrix.of fun (p : Fin r₂ × Fin n₁) (q : Fin n₂ × Fin n₁) ↦
        if p.2 = q.2 then PauliSymbol.ofBits 0 (B_comp i j p.1 q.1) else .I)
      (Matrix.of fun (p : Fin r₂ × Fin n₁) (q : Fin r₂ × Fin r₁) ↦
        if p.1 = q.1 then
          PauliSymbol.ofBits 0 (A_comp i.rev j.rev q.2 p.2) else .I))

@[simp]
theorem hgpComponents_apply (m₁ m₂ : ℕ) {r₁ n₁ r₂ n₂ : ℕ}
    (A_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (i : Fin (m₁ + 1)) (j : Fin (m₂ + 1))
    (a : Fin (r₁ * n₂ + r₂ * n₁)) (b : Fin (r₁ * r₂ + n₁ * n₂)) :
    hgpComponents m₁ m₂ A_comp B_comp i j a b =
      (Matrix.fromBlocks
        (Matrix.of fun (p : Fin n₂ × Fin r₁) (q : Fin n₂ × Fin n₁) ↦
          if p.1 = q.1 then PauliSymbol.ofBits (A_comp i j p.2 q.2) 0 else .I)
        (Matrix.of fun (p : Fin n₂ × Fin r₁) (q : Fin r₂ × Fin r₁) ↦
          if p.2 = q.2 then
            PauliSymbol.ofBits (B_comp i.rev j.rev q.1 p.1) 0 else .I)
        (Matrix.of fun (p : Fin r₂ × Fin n₁) (q : Fin n₂ × Fin n₁) ↦
          if p.2 = q.2 then PauliSymbol.ofBits 0 (B_comp i j p.1 q.1) else .I)
        (Matrix.of fun (p : Fin r₂ × Fin n₁) (q : Fin r₂ × Fin r₁) ↦
          if p.1 = q.1 then
            PauliSymbol.ofBits 0 (A_comp i.rev j.rev q.2 p.2) else .I))
        ((hgpRowEquiv r₁ n₁ r₂ n₂).symm a) ((hgpColEquiv r₁ n₁ r₂ n₂).symm b) := by rfl

private theorem complementaryPoly_sum {m₁ m₂ : ℕ} (c : Fin (m₁ + 1) → Fin (m₂ + 1) → ZMod 2) :
    complementaryPoly m₁ m₂ (∑ i : Fin (m₁ + 1), ∑ j : Fin (m₂ + 1),
      LaurentPolynomial.C (LaurentPolynomial.C (c i j)) *
        LaurentPolynomial.monomial (ZMod 2) (i : ℤ) (j : ℤ)) =
      ∑ i : Fin (m₁ + 1), ∑ j : Fin (m₂ + 1),
        LaurentPolynomial.C (LaurentPolynomial.C (c i.rev j.rev)) *
          LaurentPolynomial.monomial (ZMod 2) (i : ℤ) (j : ℤ) := by
  rw [complementaryPoly_def, map_sum, Finset.mul_sum]
  rw [← Fintype.sum_equiv Fin.revPerm _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Finset.mul_sum, ← Fintype.sum_equiv Fin.revPerm _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.revPerm_apply, map_mul, biLaurentInv_C_C, biLaurentInv_monomial]
  rw [mul_left_comm, LaurentPolynomial.monomial_mul_monomial]
  have hi : (m₁ : ℤ) + -(i.rev : ℤ) = (i : ℤ) := by simp [Fin.val_rev]; omega
  have hj : (m₂ : ℤ) + -(j.rev : ℤ) = (j : ℤ) := by simp [Fin.val_rev]; omega
  rw [hi, hj]

/-- **Component-matrix lifting theorem (Examples 6–7, `cons: HGP`)**: evaluating `hgpCharFunc` on
`polyMatrixOfComponents A_comp` and `polyMatrixOfComponents B_comp` equals `charFunc` of
`hgpComponents`. -/
theorem hgpCharFunc_eq_charFunc (m₁ m₂ : ℕ) {r₁ n₁ r₂ n₂ : ℕ}
    (A_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    hgpCharFunc m₁ m₂ (polyMatrixOfComponents A_comp) (polyMatrixOfComponents B_comp) =
      charFunc (hgpComponents m₁ m₂ A_comp B_comp) := by
  refine charFunc_ext _ _ (Matrix.ext fun a b ↦ ?_) (Matrix.ext fun a b ↦ ?_)
  · simp only [hgpCharFunc_def, Matrix.reindex_apply, Matrix.submatrix_apply, hgpXBlock,
      charFunc_fst_apply, hgpComponents_apply]
    rcases (hgpRowEquiv r₁ n₁ r₂ n₂).symm a with ⟨j₂, i₁⟩ | ⟨i₂, j₁⟩ <;>
      rcases (hgpColEquiv r₁ n₁ r₂ n₂).symm b with ⟨j₂', j₁'⟩ | ⟨i₂', i₁'⟩
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.of_apply, polyMatrixOfComponents_apply]
      by_cases h : j₂ = j₂'
      · simp [h]
      · simp [h, show PauliSymbol.I.xBit = 0 from rfl]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.transpose_apply, complementaryMatrix_apply, polyMatrixOfComponents_apply,
        Matrix.of_apply]
      by_cases h : i₁ = i₁'
      · simp only [h, ↓reduceIte, mul_one, PauliSymbol.xBit_ofBits]
        exact complementaryPoly_sum (fun u v ↦ B_comp u v i₂' j₂)
      · simp [h, show PauliSymbol.I.xBit = 0 from rfl]
    · simp [apply_ite PauliSymbol.xBit, PauliSymbol.xBit_ofBits]
    · simp [apply_ite PauliSymbol.xBit, PauliSymbol.xBit_ofBits]
  · simp only [hgpCharFunc_def, Matrix.reindex_apply, Matrix.submatrix_apply, hgpZBlock,
      charFunc_snd_apply, hgpComponents_apply]
    rcases (hgpRowEquiv r₁ n₁ r₂ n₂).symm a with ⟨j₂, i₁⟩ | ⟨i₂, j₁⟩ <;>
      rcases (hgpColEquiv r₁ n₁ r₂ n₂).symm b with ⟨j₂', j₁'⟩ | ⟨i₂', i₁'⟩
    · simp [apply_ite PauliSymbol.zBit, PauliSymbol.zBit_ofBits]
    · simp [apply_ite PauliSymbol.zBit, PauliSymbol.zBit_ofBits]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.of_apply, polyMatrixOfComponents_apply]
      by_cases h : j₁ = j₁'
      · simp [h]
      · simp [h, show PauliSymbol.I.zBit = 0 from rfl]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.transpose_apply, complementaryMatrix_apply, polyMatrixOfComponents_apply,
        Matrix.of_apply]
      by_cases h : i₂ = i₂'
      · simp only [h, ↓reduceIte, one_mul, PauliSymbol.zBit_ofBits]
        exact complementaryPoly_sum (fun u v ↦ A_comp u v i₁' j₁)
      · simp [h, show PauliSymbol.I.zBit = 0 from rfl]

/-- Every row of `hgpComponents` is either purely `X`-type (`Sum.inl`) or purely `Z`-type
(`Sum.inr`). -/
theorem hgpComponents_isCss (m₁ m₂ : ℕ) {r₁ n₁ r₂ n₂ : ℕ}
    (A_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (a : Fin (r₁ * n₂ + r₂ * n₁)) :
    (∀ i j k, (hgpComponents m₁ m₂ A_comp B_comp i j a k).IsXType) ∨
      (∀ i j k, (hgpComponents m₁ m₂ A_comp B_comp i j a k).IsZType) := by
  rcases hrow : (hgpRowEquiv r₁ n₁ r₂ n₂).symm a with ⟨j₂, i₁⟩ | ⟨i₂, j₁⟩
  · refine Or.inl fun i j k ↦ ?_
    simp only [hgpComponents_apply, hrow, PauliSymbol.isXType_iff]
    rcases (hgpColEquiv r₁ n₁ r₂ n₂).symm k with ⟨j₂', j₁'⟩ | ⟨i₂', i₁'⟩ <;>
      simp <;> split_ifs <;> simp
  · refine Or.inr fun i j k ↦ ?_
    simp only [hgpComponents_apply, hrow, PauliSymbol.isZType_iff]
    rcases (hgpColEquiv r₁ n₁ r₂ n₂).symm k with ⟨j₂', j₁'⟩ | ⟨i₂', i₁'⟩ <;>
      simp <;> split_ifs <;> simp

/-- **Examples 6–7 stabilizer theorem (`cons: HGP`, `example8_*`)**: for `m₁ < L₁` and `m₂ < L₂`,
the 2D-SC HGP code generated by `hgpComponents` is a genuine CSS stabilizer code. -/
theorem example8_hgp_isStabilizerGroup {m₁ m₂ L₁ L₂ r₁ n₁ r₂ n₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (A_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    IsStabilizerGroup (generatedGroup
      (fun i ↦ pauliOp (flatten2DMatrix
        (twoDimSCMatrixTB m₁ m₂ L₁ L₂ (hgpComponents m₁ m₂ A_comp B_comp)) i))) := by
  rw [theorem2_cyclic_css_iff hm₁ hm₂ _ (hgpComponents_isCss m₁ m₂ A_comp B_comp)]
  have hcf : cyclicCharFunc L₁ L₂ (hgpComponents m₁ m₂ A_comp B_comp) =
      ((charFunc (hgpComponents m₁ m₂ A_comp B_comp)).1.map (biLaurentToCyclic L₁ L₂),
       (charFunc (hgpComponents m₁ m₂ A_comp B_comp)).2.map (biLaurentToCyclic L₁ L₂)) :=
    Prod.ext (cyclicCharFunc_fst _) (cyclicCharFunc_snd _)
  have hmap :
      cyclicSymplectic (cyclicCharFunc L₁ L₂ (hgpComponents m₁ m₂ A_comp B_comp))
          (cyclicCharFunc L₁ L₂ (hgpComponents m₁ m₂ A_comp B_comp)).invUV =
        (laurentSymplectic (charFunc (hgpComponents m₁ m₂ A_comp B_comp))
          (charFunc (hgpComponents m₁ m₂ A_comp B_comp)).invUV).map
          (biLaurentToCyclic L₁ L₂) := by
    rw [cyclicCharFunc_invUV, hcf, map_biLaurentToCyclic_laurentSymplectic]
  rw [hmap, ← hgpCharFunc_eq_charFunc, example8_hgp_laurentSymplectic_eq_zero]
  ext i j; simp

end HGPConstructions

/-! ### Section 2: Remark 6 (Quasi-Abelian Lifted Product Codes,
`SC_QLDPC_QuantumJournal.tex:853-855`) -/

section QALPCodes

/-- Coordinate inversion `g ↦ -g` on the binary group algebra `AddMonoidAlgebra (ZMod 2) G`. -/
noncomputable def groupAlgebraInv (G : Type*) [AddCommGroup G] :
    AddMonoidAlgebra (ZMod 2) G →+* AddMonoidAlgebra (ZMod 2) G :=
  (AddMonoidAlgebra.domCongr (ZMod 2) (ZMod 2) (AddEquiv.neg G)).toRingHom

theorem groupAlgebraInv_def (G : Type*) [AddCommGroup G] :
    groupAlgebraInv G =
      (AddMonoidAlgebra.domCongr (ZMod 2) (ZMod 2) (AddEquiv.neg G)).toRingHom := by rfl

@[simp]
theorem groupAlgebraInv_single (G : Type*) [AddCommGroup G] (g : G) (c : ZMod 2) :
    groupAlgebraInv G (AddMonoidAlgebra.single g c) = AddMonoidAlgebra.single (-g) c := by
  simp [groupAlgebraInv_def]

@[simp]
theorem groupAlgebraInv_invol (G : Type*) [AddCommGroup G] (p : AddMonoidAlgebra (ZMod 2) G) :
    groupAlgebraInv G (groupAlgebraInv G p) = p := by
  ext g; simp [groupAlgebraInv_def]

/-- Complementary group-algebra element `shift * p(g⁻¹)` over `AddMonoidAlgebra (ZMod 2) G`. -/
noncomputable def groupAlgebraComplementary (G : Type*) [AddCommGroup G] (shift : G)
    (p : AddMonoidAlgebra (ZMod 2) G) : AddMonoidAlgebra (ZMod 2) G :=
  AddMonoidAlgebra.single shift 1 * groupAlgebraInv G p

theorem groupAlgebraComplementary_def (G : Type*) [AddCommGroup G] (shift : G)
    (p : AddMonoidAlgebra (ZMod 2) G) :
    groupAlgebraComplementary G shift p =
      AddMonoidAlgebra.single shift 1 * groupAlgebraInv G p := by rfl

/-- The `(X, Z)` parity-check block pair of a quasi-abelian lifted product (QA-LP) code over
`AddMonoidAlgebra (ZMod 2) G` with shift parameter `shift : G`. -/
noncomputable def qalpCharFunc {G : Type*} [AddCommGroup G] (shift : G) {r₁ n₁ r₂ n₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) G))
    (B : Matrix (Fin r₂) (Fin n₂) (AddMonoidAlgebra (ZMod 2) G)) :
    Matrix ((Fin n₂ × Fin r₁) ⊕ (Fin r₂ × Fin n₁))
      ((Fin n₂ × Fin n₁) ⊕ (Fin r₂ × Fin r₁)) (AddMonoidAlgebra (ZMod 2) G) ×
    Matrix ((Fin n₂ × Fin r₁) ⊕ (Fin r₂ × Fin n₁))
      ((Fin n₂ × Fin n₁) ⊕ (Fin r₂ × Fin r₁)) (AddMonoidAlgebra (ZMod 2) G) :=
  let AbarT := (A.map (groupAlgebraComplementary G shift))ᵀ
  let BbarT := (B.map (groupAlgebraComplementary G shift))ᵀ
  (Matrix.fromBlocks ((1 : Matrix (Fin n₂) (Fin n₂) (AddMonoidAlgebra (ZMod 2) G)) ⊗ₖ A)
     (BbarT ⊗ₖ (1 : Matrix (Fin r₁) (Fin r₁) (AddMonoidAlgebra (ZMod 2) G))) 0 0,
   Matrix.fromBlocks 0 0
     (B ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) G)))
     ((1 : Matrix (Fin r₂) (Fin r₂) (AddMonoidAlgebra (ZMod 2) G)) ⊗ₖ AbarT))

/-- **Remark 6 (abelian group-algebra commutation)**: for every abelian group `G` and shift
element `shift : G`, the QA-LP characteristic matrices satisfy
`P_X * P_Z(g⁻¹)ᵀ + P_Z * P_X(g⁻¹)ᵀ = 0`. -/
theorem qalpCharFunc_symplectic_eq_zero {G : Type*} [AddCommGroup G] (shift : G)
    {r₁ n₁ r₂ n₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) G))
    (B : Matrix (Fin r₂) (Fin n₂) (AddMonoidAlgebra (ZMod 2) G)) :
    let P := qalpCharFunc shift A B
    P.1 * (P.2.map (groupAlgebraInv G))ᵀ + P.2 * (P.1.map (groupAlgebraInv G))ᵀ = 0 := by
  intro P
  have hcomp_inv : ∀ M : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) G),
      (M.map (groupAlgebraComplementary G shift)).map (groupAlgebraInv G) =
        (AddMonoidAlgebra.single (-shift) (1 : ZMod 2) : AddMonoidAlgebra (ZMod 2) G) • M :=
    fun M ↦ by
      ext i j
      simp [groupAlgebraComplementary_def, map_mul]
  have hcomp_invB : ∀ M : Matrix (Fin r₂) (Fin n₂) (AddMonoidAlgebra (ZMod 2) G),
      (M.map (groupAlgebraComplementary G shift)).map (groupAlgebraInv G) =
        (AddMonoidAlgebra.single (-shift) (1 : ZMod 2) : AddMonoidAlgebra (ZMod 2) G) • M :=
    fun M ↦ by
      ext i j
      simp [groupAlgebraComplementary_def, map_mul]
  have hcomp_smul : ∀ M : Matrix (Fin r₂) (Fin n₂) (AddMonoidAlgebra (ZMod 2) G),
      M.map (groupAlgebraComplementary G shift) =
        (AddMonoidAlgebra.single shift (1 : ZMod 2) : AddMonoidAlgebra (ZMod 2) G) •
          M.map (groupAlgebraInv G) := fun M ↦ by
    ext i j; simp [groupAlgebraComplementary_def]
  have hcomp_smulA : ∀ M : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) G),
      M.map (groupAlgebraComplementary G shift) =
        (AddMonoidAlgebra.single shift (1 : ZMod 2) : AddMonoidAlgebra (ZMod 2) G) •
          M.map (groupAlgebraInv G) := fun M ↦ by
    ext i j; simp [groupAlgebraComplementary_def]
  have hshift1 : (AddMonoidAlgebra.single shift (1 : ZMod 2) : AddMonoidAlgebra (ZMod 2) G) *
      AddMonoidAlgebra.single (-shift) 1 = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]
  have h12 :
      ((1 : Matrix (Fin n₂) (Fin n₂) (AddMonoidAlgebra (ZMod 2) G)) ⊗ₖ A) *
          ((B.map (groupAlgebraInv G))ᵀ ⊗ₖ
            (1 : Matrix (Fin n₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) G))) +
        ((B.map (groupAlgebraComplementary G shift))ᵀ ⊗ₖ
            (1 : Matrix (Fin r₁) (Fin r₁) (AddMonoidAlgebra (ZMod 2) G))) *
          ((1 : Matrix (Fin r₂) (Fin r₂) (AddMonoidAlgebra (ZMod 2) G)) ⊗ₖ
            ((A.map (groupAlgebraComplementary G shift)).map (groupAlgebraInv G))) = 0 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one, hcomp_inv, hcomp_smul, Matrix.transpose_smul,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, hshift1, one_smul]
    exact monoidAlgMatrix_add_self _
  have h21 :
      (B ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) G))) *
          ((1 : Matrix (Fin n₂) (Fin n₂) (AddMonoidAlgebra (ZMod 2) G)) ⊗ₖ
            (A.map (groupAlgebraInv G))ᵀ) +
        ((1 : Matrix (Fin r₂) (Fin r₂) (AddMonoidAlgebra (ZMod 2) G)) ⊗ₖ
            (A.map (groupAlgebraComplementary G shift))ᵀ) *
          (((B.map (groupAlgebraComplementary G shift)).map (groupAlgebraInv G)) ⊗ₖ
            (1 : Matrix (Fin r₁) (Fin r₁) (AddMonoidAlgebra (ZMod 2) G))) = 0 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one, hcomp_invB, hcomp_smulA, Matrix.transpose_smul,
      Matrix.kronecker_smul, Matrix.smul_kronecker, smul_smul, hshift1, one_smul]
    exact monoidAlgMatrix_add_self _
  have hP1 : P.1.map (groupAlgebraInv G) =
      Matrix.fromBlocks
        ((1 : Matrix (Fin n₂) (Fin n₂) (AddMonoidAlgebra (ZMod 2) G)) ⊗ₖ
          A.map (groupAlgebraInv G))
        (((B.map (groupAlgebraComplementary G shift)).map (groupAlgebraInv G))ᵀ ⊗ₖ
          (1 : Matrix (Fin r₁) (Fin r₁) (AddMonoidAlgebra (ZMod 2) G))) 0 0 := by
    ext (i | i) (j | j) <;>
      simp [P, qalpCharFunc, Matrix.kroneckerMap_apply, Matrix.one_apply] <;>
      split_ifs <;> simp
  have hP2 : P.2.map (groupAlgebraInv G) =
      Matrix.fromBlocks 0 0
        (B.map (groupAlgebraInv G) ⊗ₖ
          (1 : Matrix (Fin n₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) G)))
        ((1 : Matrix (Fin r₂) (Fin r₂) (AddMonoidAlgebra (ZMod 2) G)) ⊗ₖ
          ((A.map (groupAlgebraComplementary G shift)).map (groupAlgebraInv G))ᵀ) := by
    ext (i | i) (j | j) <;>
      simp [P, qalpCharFunc, Matrix.kroneckerMap_apply, Matrix.one_apply] <;>
      split_ifs <;> simp
  dsimp only [P] at hP1 hP2 ⊢
  rw [hP1, hP2, Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose]
  simp only [qalpCharFunc, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.transpose_zero, add_zero, zero_add, ← Matrix.kroneckerMap_transpose,
    Matrix.transpose_one, Matrix.transpose_transpose]
  rw [h12, h21, Matrix.fromBlocks_zero]

/-- **Remark 6 (finite abelian group algebra equivalence)**: every finite abelian group `G`
admits a finite family of cyclic factors `Π i : ι, ZMod (n i)` (`1 < n i`) and an algebra
isomorphism `AddMonoidAlgebra (ZMod 2) G ≃ₐ[ZMod 2] AddMonoidAlgebra (ZMod 2) (Π i, ZMod (n i))`
intertwining the inversion involution `groupAlgebraInv`. -/
theorem remark6_qalp_isomorphic_sc_hgp (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ), (∀ i, 1 < n i) ∧
      ∃ e : AddMonoidAlgebra (ZMod 2) G ≃ₐ[ZMod 2]
        AddMonoidAlgebra (ZMod 2) (∀ i : ι, ZMod (n i)),
        ∀ p, e (groupAlgebraInv G p) = groupAlgebraInv (∀ i : ι, ZMod (n i)) (e p) := by
  obtain ⟨ι, hfin, n, hn, ⟨eG⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  have : Fintype ι := hfin
  let ePi := DirectSum.addEquivProd (fun i : ι ↦ ZMod (n i))
  let eTot : G ≃+ (∀ i : ι, ZMod (n i)) := eG.trans ePi
  refine ⟨ι, hfin, n, hn, AddMonoidAlgebra.domCongr (ZMod 2) (ZMod 2) eTot, fun p ↦ ?_⟩
  ext f
  change ((AddMonoidAlgebra.domCongr (ZMod 2) (ZMod 2) eTot)
      ((AddMonoidAlgebra.domCongr (ZMod 2) (ZMod 2) (AddEquiv.neg G)) p)).coeff f =
    ((AddMonoidAlgebra.domCongr (ZMod 2) (ZMod 2) (AddEquiv.neg (∀ i, ZMod (n i))))
      ((AddMonoidAlgebra.domCongr (ZMod 2) (ZMod 2) eTot) p)).coeff f
  simp [map_neg]

end QALPCodes

/-! ### Section 3: Construction 1 (`2D-SC XYZ` Codes, `SC_QLDPC_QuantumJournal.tex:857-869`) -/

section XYZCodes

/-- Row index equivalence for the four block rows of `xyzCharFunc`. -/
def xyzRowEquiv (r₁ n₁ r₂ n₂ r₃ n₃ : ℕ) :
    ((Fin r₁ × Fin n₂) × Fin n₃ ⊕ (Fin n₁ × Fin r₂) × Fin n₃) ⊕
      ((Fin n₁ × Fin n₂) × Fin r₃ ⊕ (Fin r₁ × Fin r₂) × Fin r₃) ≃
    Fin (r₁ * n₂ * n₃ + n₁ * r₂ * n₃ + n₁ * n₂ * r₃ + r₁ * r₂ * r₃) :=
  let e₁ := (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  let e₂ := (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  let e₃ := (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  let e₄ := (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  ((((e₁.sumCongr e₂).trans finSumFinEquiv).sumCongr
    ((e₃.sumCongr e₄).trans finSumFinEquiv)).trans finSumFinEquiv).trans
    (Fin.castOrderIso (by ring)).toEquiv

/-- Column index equivalence for the four block columns of `xyzCharFunc`. -/
def xyzColEquiv (r₁ n₁ r₂ n₂ r₃ n₃ : ℕ) :
    ((Fin n₁ × Fin n₂) × Fin n₃ ⊕ (Fin n₁ × Fin r₂) × Fin r₃) ⊕
      ((Fin r₁ × Fin n₂) × Fin r₃ ⊕ (Fin r₁ × Fin r₂) × Fin n₃) ≃
    Fin (n₁ * n₂ * n₃ + n₁ * r₂ * r₃ + r₁ * n₂ * r₃ + r₁ * r₂ * n₃) :=
  let e₁ := (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  let e₂ := (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  let e₃ := (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  let e₄ := (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  ((((e₁.sumCongr e₂).trans finSumFinEquiv).sumCongr
    ((e₃.sumCongr e₄).trans finSumFinEquiv)).trans finSumFinEquiv).trans
    (Fin.castOrderIso (by ring)).toEquiv

/-- The `X`-component block matrix for Construction 1 (`2D-SC XYZ` code) prior to flattening. -/
noncomputable def xyzXBlock (m₁ m₂ : ℕ) {r₁ n₁ r₂ n₂ : ℕ} (r₃ n₃ : ℕ)
    (A : Matrix (Fin r₁) (Fin n₁) BiLaurentF2)
    (B : Matrix (Fin r₂) (Fin n₂) BiLaurentF2) :
    Matrix
      (((Fin r₁ × Fin n₂) × Fin n₃ ⊕ (Fin n₁ × Fin r₂) × Fin n₃) ⊕
       ((Fin n₁ × Fin n₂) × Fin r₃ ⊕ (Fin r₁ × Fin r₂) × Fin r₃))
      (((Fin n₁ × Fin n₂) × Fin n₃ ⊕ (Fin n₁ × Fin r₂) × Fin r₃) ⊕
       ((Fin r₁ × Fin n₂) × Fin r₃ ⊕ (Fin r₁ × Fin r₂) × Fin n₃)) BiLaurentF2 :=
  let AbT := (complementaryMatrix m₁ m₂ A)ᵀ
  let BbT := (complementaryMatrix m₁ m₂ B)ᵀ
  let In₁ : Matrix (Fin n₁) (Fin n₁) BiLaurentF2 := 1
  let In₂ : Matrix (Fin n₂) (Fin n₂) BiLaurentF2 := 1
  let In₃ : Matrix (Fin n₃) (Fin n₃) BiLaurentF2 := 1
  let Ir₁ : Matrix (Fin r₁) (Fin r₁) BiLaurentF2 := 1
  let Ir₂ : Matrix (Fin r₂) (Fin r₂) BiLaurentF2 := 1
  let Ir₃ : Matrix (Fin r₃) (Fin r₃) BiLaurentF2 := 1
  Matrix.fromBlocks
    (Matrix.fromBlocks ((A ⊗ₖ In₂) ⊗ₖ In₃) 0 ((In₁ ⊗ₖ B) ⊗ₖ In₃) 0)
    (Matrix.fromBlocks 0 ((Ir₁ ⊗ₖ BbT) ⊗ₖ In₃) 0 ((AbT ⊗ₖ Ir₂) ⊗ₖ In₃))
    (Matrix.fromBlocks 0 ((In₁ ⊗ₖ BbT) ⊗ₖ Ir₃) 0 ((A ⊗ₖ Ir₂) ⊗ₖ Ir₃))
    (Matrix.fromBlocks ((AbT ⊗ₖ In₂) ⊗ₖ Ir₃) 0 ((Ir₁ ⊗ₖ B) ⊗ₖ Ir₃) 0)

/-- The `Z`-component block matrix for Construction 1 (`2D-SC XYZ` code) prior to flattening. -/
noncomputable def xyzZBlock (m₁ m₂ : ℕ) (r₁ n₁ : ℕ) {r₂ n₂ r₃ n₃ : ℕ}
    (B : Matrix (Fin r₂) (Fin n₂) BiLaurentF2)
    (C : Matrix (Fin r₃) (Fin n₃) BiLaurentF2) :
    Matrix
      (((Fin r₁ × Fin n₂) × Fin n₃ ⊕ (Fin n₁ × Fin r₂) × Fin n₃) ⊕
       ((Fin n₁ × Fin n₂) × Fin r₃ ⊕ (Fin r₁ × Fin r₂) × Fin r₃))
      (((Fin n₁ × Fin n₂) × Fin n₃ ⊕ (Fin n₁ × Fin r₂) × Fin r₃) ⊕
       ((Fin r₁ × Fin n₂) × Fin r₃ ⊕ (Fin r₁ × Fin r₂) × Fin n₃)) BiLaurentF2 :=
  let BbT := (complementaryMatrix m₁ m₂ B)ᵀ
  let CbT := (complementaryMatrix m₁ m₂ C)ᵀ
  let In₁ : Matrix (Fin n₁) (Fin n₁) BiLaurentF2 := 1
  let In₂ : Matrix (Fin n₂) (Fin n₂) BiLaurentF2 := 1
  let In₃ : Matrix (Fin n₃) (Fin n₃) BiLaurentF2 := 1
  let Ir₁ : Matrix (Fin r₁) (Fin r₁) BiLaurentF2 := 1
  let Ir₂ : Matrix (Fin r₂) (Fin r₂) BiLaurentF2 := 1
  let Ir₃ : Matrix (Fin r₃) (Fin r₃) BiLaurentF2 := 1
  Matrix.fromBlocks
    (Matrix.fromBlocks 0 0 ((In₁ ⊗ₖ B) ⊗ₖ In₃) ((In₁ ⊗ₖ Ir₂) ⊗ₖ CbT))
    (Matrix.fromBlocks ((Ir₁ ⊗ₖ In₂) ⊗ₖ CbT) ((Ir₁ ⊗ₖ BbT) ⊗ₖ In₃) 0 0)
    (Matrix.fromBlocks ((In₁ ⊗ₖ In₂) ⊗ₖ C) ((In₁ ⊗ₖ BbT) ⊗ₖ Ir₃) 0 0)
    (Matrix.fromBlocks 0 0 ((Ir₁ ⊗ₖ B) ⊗ₖ Ir₃) ((Ir₁ ⊗ₖ Ir₂) ⊗ₖ C))

/-- Characteristic function $\mathbf{F}(U, V)$ of the 2D-SC XYZ code (Construction 1). -/
noncomputable def xyzCharFunc (m₁ m₂ : ℕ) {r₁ n₁ r₂ n₂ r₃ n₃ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) BiLaurentF2)
    (B : Matrix (Fin r₂) (Fin n₂) BiLaurentF2)
    (C : Matrix (Fin r₃) (Fin n₃) BiLaurentF2) :
    PauliLaurentMatrix (r₁ * n₂ * n₃ + n₁ * r₂ * n₃ + n₁ * n₂ * r₃ + r₁ * r₂ * r₃)
      (n₁ * n₂ * n₃ + n₁ * r₂ * r₃ + r₁ * n₂ * r₃ + r₁ * r₂ * n₃) :=
  (Matrix.reindex (xyzRowEquiv r₁ n₁ r₂ n₂ r₃ n₃) (xyzColEquiv r₁ n₁ r₂ n₂ r₃ n₃)
     (xyzXBlock m₁ m₂ r₃ n₃ A B),
   Matrix.reindex (xyzRowEquiv r₁ n₁ r₂ n₂ r₃ n₃) (xyzColEquiv r₁ n₁ r₂ n₂ r₃ n₃)
     (xyzZBlock m₁ m₂ r₁ n₁ B C))

theorem xyzCharFunc_def (m₁ m₂ : ℕ) {r₁ n₁ r₂ n₂ r₃ n₃ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) BiLaurentF2)
    (B : Matrix (Fin r₂) (Fin n₂) BiLaurentF2)
    (C : Matrix (Fin r₃) (Fin n₃) BiLaurentF2) :
    xyzCharFunc m₁ m₂ A B C =
      (Matrix.reindex (xyzRowEquiv r₁ n₁ r₂ n₂ r₃ n₃) (xyzColEquiv r₁ n₁ r₂ n₂ r₃ n₃)
         (xyzXBlock m₁ m₂ r₃ n₃ A B),
       Matrix.reindex (xyzRowEquiv r₁ n₁ r₂ n₂ r₃ n₃) (xyzColEquiv r₁ n₁ r₂ n₂ r₃ n₃)
         (xyzZBlock m₁ m₂ r₁ n₁ B C)) := by
  rfl

private theorem xyz_kron3_cancel_smul {α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ : Type*}
    [Fintype β₁] [Fintype β₂] [Fintype β₃]
    (P₁ : Matrix α₁ β₁ BiLaurentF2) (P₂ : Matrix α₂ β₂ BiLaurentF2)
    (P₃ : Matrix α₃ β₃ BiLaurentF2) (Q₁ : Matrix β₁ γ₁ BiLaurentF2)
    (Q₂ : Matrix β₂ γ₂ BiLaurentF2) (Q₃ : Matrix β₃ γ₃ BiLaurentF2) :
    ((P₁ ⊗ₖ P₂) ⊗ₖ P₃) * ((Q₁ ⊗ₖ Q₂) ⊗ₖ Q₃) =
      (((P₁ * Q₁) ⊗ₖ (P₂ * Q₂)) ⊗ₖ (P₃ * Q₃)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

private theorem xyzBlock_symplectic_eq_zero (m₁ m₂ : ℕ) {r₁ n₁ r₂ n₂ r₃ n₃ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) BiLaurentF2)
    (B : Matrix (Fin r₂) (Fin n₂) BiLaurentF2)
    (C : Matrix (Fin r₃) (Fin n₃) BiLaurentF2) :
    xyzXBlock m₁ m₂ r₃ n₃ A B * ((xyzZBlock m₁ m₂ r₁ n₁ B C).map biLaurentInv)ᵀ +
      xyzZBlock m₁ m₂ r₁ n₁ B C * ((xyzXBlock m₁ m₂ r₃ n₃ A B).map biLaurentInv)ᵀ = 0 := by
  let Ai := A.map biLaurentInv
  let Bi := B.map biLaurentInv
  let Ci := C.map biLaurentInv
  let AbT := (complementaryMatrix m₁ m₂ A)ᵀ
  let BbT := (complementaryMatrix m₁ m₂ B)ᵀ
  let CbT := (complementaryMatrix m₁ m₂ C)ᵀ
  let sPos : BiLaurentF2 := LaurentPolynomial.monomial (ZMod 2) m₁ m₂
  let sNeg : BiLaurentF2 := LaurentPolynomial.monomial (ZMod 2) (-(m₁ : ℤ)) (-(m₂ : ℤ))
  have hs : sPos * sNeg = 1 := by simp [sPos, sNeg, LaurentPolynomial.monomial_mul_monomial]
  have hAb : AbT = sPos • Aiᵀ := by
    simp [AbT, Ai, sPos, complementaryMatrix_eq_smul_map, Matrix.transpose_smul]
  have hBb : BbT = sPos • Biᵀ := by
    simp [BbT, Bi, sPos, complementaryMatrix_eq_smul_map, Matrix.transpose_smul]
  have hCb : CbT = sPos • Ciᵀ := by
    simp [CbT, Ci, sPos, complementaryMatrix_eq_smul_map, Matrix.transpose_smul]
  have hAbi : (AbT.map biLaurentInv)ᵀ = sNeg • A := by
    change ((complementaryMatrix m₁ m₂ A)ᵀ.map biLaurentInv)ᵀ = _
    rw [← Matrix.transpose_map, Matrix.transpose_transpose, complementaryMatrix_invUV]
  have hBbi : (BbT.map biLaurentInv)ᵀ = sNeg • B := by
    change ((complementaryMatrix m₁ m₂ B)ᵀ.map biLaurentInv)ᵀ = _
    rw [← Matrix.transpose_map, Matrix.transpose_transpose, complementaryMatrix_invUV]
  have hCbi : (CbT.map biLaurentInv)ᵀ = sNeg • C := by
    change ((complementaryMatrix m₁ m₂ C)ᵀ.map biLaurentInv)ᵀ = _
    rw [← Matrix.transpose_map, Matrix.transpose_transpose, complementaryMatrix_invUV]
  let In₁ : Matrix (Fin n₁) (Fin n₁) BiLaurentF2 := 1
  let In₂ : Matrix (Fin n₂) (Fin n₂) BiLaurentF2 := 1
  let In₃ : Matrix (Fin n₃) (Fin n₃) BiLaurentF2 := 1
  let Ir₁ : Matrix (Fin r₁) (Fin r₁) BiLaurentF2 := 1
  let Ir₂ : Matrix (Fin r₂) (Fin r₂) BiLaurentF2 := 1
  let Ir₃ : Matrix (Fin r₃) (Fin r₃) BiLaurentF2 := 1
  have hXmap : (xyzXBlock m₁ m₂ r₃ n₃ A B).map biLaurentInv =
      Matrix.fromBlocks
        (Matrix.fromBlocks ((Ai ⊗ₖ In₂) ⊗ₖ In₃) 0 ((In₁ ⊗ₖ Bi) ⊗ₖ In₃) 0)
        (Matrix.fromBlocks 0 ((Ir₁ ⊗ₖ BbT.map biLaurentInv) ⊗ₖ In₃) 0
          ((AbT.map biLaurentInv ⊗ₖ Ir₂) ⊗ₖ In₃))
        (Matrix.fromBlocks 0 ((In₁ ⊗ₖ BbT.map biLaurentInv) ⊗ₖ Ir₃) 0 ((Ai ⊗ₖ Ir₂) ⊗ₖ Ir₃))
        (Matrix.fromBlocks ((AbT.map biLaurentInv ⊗ₖ In₂) ⊗ₖ Ir₃) 0 ((Ir₁ ⊗ₖ Bi) ⊗ₖ Ir₃) 0) := by
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [xyzXBlock, Ai, Bi, AbT, BbT, In₁, In₂, In₃, Ir₁, Ir₂, Ir₃,
        Matrix.kroneckerMap_apply, Matrix.one_apply] <;>
      split_ifs <;> simp
  have hZmap : (xyzZBlock m₁ m₂ r₁ n₁ B C).map biLaurentInv =
      Matrix.fromBlocks
        (Matrix.fromBlocks 0 0 ((In₁ ⊗ₖ Bi) ⊗ₖ In₃) ((In₁ ⊗ₖ Ir₂) ⊗ₖ CbT.map biLaurentInv))
        (Matrix.fromBlocks ((Ir₁ ⊗ₖ In₂) ⊗ₖ CbT.map biLaurentInv)
          ((Ir₁ ⊗ₖ BbT.map biLaurentInv) ⊗ₖ In₃) 0 0)
        (Matrix.fromBlocks ((In₁ ⊗ₖ In₂) ⊗ₖ Ci) ((In₁ ⊗ₖ BbT.map biLaurentInv) ⊗ₖ Ir₃) 0 0)
        (Matrix.fromBlocks 0 0 ((Ir₁ ⊗ₖ Bi) ⊗ₖ Ir₃) ((Ir₁ ⊗ₖ Ir₂) ⊗ₖ Ci)) := by
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [xyzZBlock, Bi, Ci, BbT, CbT, In₁, In₂, In₃, Ir₁, Ir₂, Ir₃,
        Matrix.kroneckerMap_apply, Matrix.one_apply] <;>
      split_ifs <;> simp
  have hk_smulL₁ : ∀ {a₁ b₁ a₂ b₂ a₃ b₃ : Type} (s : BiLaurentF2)
      (P₁ : Matrix a₁ b₁ BiLaurentF2) (P₂ : Matrix a₂ b₂ BiLaurentF2)
      (P₃ : Matrix a₃ b₃ BiLaurentF2),
      ((s • P₁) ⊗ₖ P₂) ⊗ₖ P₃ = s • ((P₁ ⊗ₖ P₂) ⊗ₖ P₃) := by
    intro _ _ _ _ _ _ s P₁ P₂ P₃
    rw [Matrix.smul_kronecker, Matrix.smul_kronecker]
  have hk_smulM : ∀ {a₁ b₁ a₂ b₂ a₃ b₃ : Type} (s : BiLaurentF2)
      (P₁ : Matrix a₁ b₁ BiLaurentF2) (P₂ : Matrix a₂ b₂ BiLaurentF2)
      (P₃ : Matrix a₃ b₃ BiLaurentF2),
      (P₁ ⊗ₖ (s • P₂)) ⊗ₖ P₃ = s • ((P₁ ⊗ₖ P₂) ⊗ₖ P₃) := by
    intro _ _ _ _ _ _ s P₁ P₂ P₃
    rw [Matrix.kronecker_smul, Matrix.smul_kronecker]
  have hk_smulR : ∀ {a₁ b₁ a₂ b₂ a₃ b₃ : Type} (s : BiLaurentF2)
      (P₁ : Matrix a₁ b₁ BiLaurentF2) (P₂ : Matrix a₂ b₂ BiLaurentF2)
      (P₃ : Matrix a₃ b₃ BiLaurentF2),
      (P₁ ⊗ₖ P₂) ⊗ₖ (s • P₃) = s • ((P₁ ⊗ₖ P₂) ⊗ₖ P₃) := by
    intro _ _ _ _ _ _ s P₁ P₂ P₃
    rw [Matrix.kronecker_smul]
  rw [hXmap, hZmap, Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose]
  simp only [xyzXBlock, xyzZBlock, In₁, In₂, In₃, Ir₁, Ir₂, Ir₃, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.transpose_zero, Matrix.transpose_one, add_zero, zero_add,
    ← Matrix.kroneckerMap_transpose]
  have hb12 :
      ((A ⊗ₖ In₂) ⊗ₖ In₃) * ((In₁ ⊗ₖ Biᵀ) ⊗ₖ In₃) +
        ((Ir₁ ⊗ₖ BbT) ⊗ₖ In₃) * (((AbT.map biLaurentInv)ᵀ ⊗ₖ Ir₂) ⊗ₖ In₃) = 0 := by
    dsimp only [In₁, In₂, In₃, Ir₁, Ir₂, Ir₃]
    rw [hBb, hAbi, hk_smulM sPos, hk_smulL₁ sNeg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs,
      one_smul, xyz_kron3_cancel_smul, xyz_kron3_cancel_smul]
    simp only [Matrix.mul_one, Matrix.one_mul]; exact biLaurentMatrix_add_self _
  have hb13 :
      ((A ⊗ₖ In₂) ⊗ₖ In₃) * ((In₁ ⊗ₖ In₂) ⊗ₖ Ciᵀ) +
        ((Ir₁ ⊗ₖ In₂) ⊗ₖ CbT) * (((AbT.map biLaurentInv)ᵀ ⊗ₖ In₂) ⊗ₖ Ir₃) = 0 := by
    dsimp only [In₁, In₂, In₃, Ir₁, Ir₂, Ir₃]
    rw [hCb, hAbi, hk_smulR sPos, hk_smulL₁ sNeg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs,
      one_smul, xyz_kron3_cancel_smul, xyz_kron3_cancel_smul]
    simp only [Matrix.mul_one, Matrix.one_mul]; exact biLaurentMatrix_add_self _
  have hb14 :
      ((Ir₁ ⊗ₖ BbT) ⊗ₖ In₃) * ((Ir₁ ⊗ₖ Ir₂) ⊗ₖ Ciᵀ) +
        ((Ir₁ ⊗ₖ In₂) ⊗ₖ CbT) * ((Ir₁ ⊗ₖ Biᵀ) ⊗ₖ Ir₃) = 0 := by
    dsimp only [In₁, In₂, In₃, Ir₁, Ir₂, Ir₃]
    rw [hCb, hBb, hk_smulR sPos, hk_smulM sPos, Matrix.smul_mul, Matrix.smul_mul,
      xyz_kron3_cancel_smul, xyz_kron3_cancel_smul]
    simp only [Matrix.mul_one, Matrix.one_mul]; exact biLaurentMatrix_add_self _
  have hb21 :
      ((AbT ⊗ₖ Ir₂) ⊗ₖ In₃) * ((Ir₁ ⊗ₖ (BbT.map biLaurentInv)ᵀ) ⊗ₖ In₃) +
        ((In₁ ⊗ₖ B) ⊗ₖ In₃) * ((Aiᵀ ⊗ₖ In₂) ⊗ₖ In₃) = 0 := by
    dsimp only [In₁, In₂, In₃, Ir₁, Ir₂, Ir₃]
    rw [hAb, hBbi, hk_smulL₁ sPos, hk_smulM sNeg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs,
      one_smul, xyz_kron3_cancel_smul, xyz_kron3_cancel_smul]
    simp only [Matrix.mul_one, Matrix.one_mul]; exact biLaurentMatrix_add_self _
  have hb23 :
      ((In₁ ⊗ₖ B) ⊗ₖ In₃) * ((In₁ ⊗ₖ In₂) ⊗ₖ Ciᵀ) +
        ((In₁ ⊗ₖ Ir₂) ⊗ₖ CbT) * ((In₁ ⊗ₖ (BbT.map biLaurentInv)ᵀ) ⊗ₖ Ir₃) = 0 := by
    dsimp only [In₁, In₂, In₃, Ir₁, Ir₂, Ir₃]
    rw [hCb, hBbi, hk_smulR sPos, hk_smulM sNeg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs,
      one_smul, xyz_kron3_cancel_smul, xyz_kron3_cancel_smul]
    simp only [Matrix.mul_one, Matrix.one_mul]; exact biLaurentMatrix_add_self _
  have hb24 :
      ((AbT ⊗ₖ Ir₂) ⊗ₖ In₃) * ((Ir₁ ⊗ₖ Ir₂) ⊗ₖ Ciᵀ) +
        ((In₁ ⊗ₖ Ir₂) ⊗ₖ CbT) * ((Aiᵀ ⊗ₖ Ir₂) ⊗ₖ Ir₃) = 0 := by
    dsimp only [In₁, In₂, In₃, Ir₁, Ir₂, Ir₃]
    rw [hCb, hAb, hk_smulR sPos, hk_smulL₁ sPos, Matrix.smul_mul, Matrix.smul_mul,
      xyz_kron3_cancel_smul, xyz_kron3_cancel_smul]
    simp only [Matrix.mul_one, Matrix.one_mul]; exact biLaurentMatrix_add_self _
  have hb31 : ((AbT ⊗ₖ In₂) ⊗ₖ Ir₃) * ((Ir₁ ⊗ₖ In₂) ⊗ₖ (CbT.map biLaurentInv)ᵀ) +
      ((In₁ ⊗ₖ In₂) ⊗ₖ C) * ((Aiᵀ ⊗ₖ In₂) ⊗ₖ In₃) = 0 := by
    dsimp only [In₁, In₂, In₃, Ir₁, Ir₂, Ir₃]
    rw [hAb, hCbi, hk_smulL₁ sPos, hk_smulR sNeg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs,
      one_smul, xyz_kron3_cancel_smul, xyz_kron3_cancel_smul]
    simp only [Matrix.mul_one, Matrix.one_mul]; exact biLaurentMatrix_add_self _
  have hb32 : ((In₁ ⊗ₖ BbT) ⊗ₖ Ir₃) * ((In₁ ⊗ₖ Ir₂) ⊗ₖ (CbT.map biLaurentInv)ᵀ) +
      ((In₁ ⊗ₖ In₂) ⊗ₖ C) * ((In₁ ⊗ₖ Biᵀ) ⊗ₖ In₃) = 0 := by
    dsimp only [In₁, In₂, In₃, Ir₁, Ir₂, Ir₃]
    rw [hBb, hCbi, hk_smulM sPos, hk_smulR sNeg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs,
      one_smul, xyz_kron3_cancel_smul, xyz_kron3_cancel_smul]
    simp only [Matrix.mul_one, Matrix.one_mul]; exact biLaurentMatrix_add_self _
  have hb34 :
      ((AbT ⊗ₖ In₂) ⊗ₖ Ir₃) * ((Ir₁ ⊗ₖ Biᵀ) ⊗ₖ Ir₃) +
        ((In₁ ⊗ₖ BbT) ⊗ₖ Ir₃) * ((Aiᵀ ⊗ₖ Ir₂) ⊗ₖ Ir₃) = 0 := by
    dsimp only [In₁, In₂, In₃, Ir₁, Ir₂, Ir₃]
    rw [hBb, hAb, hk_smulM sPos, hk_smulL₁ sPos, Matrix.smul_mul, Matrix.smul_mul,
      xyz_kron3_cancel_smul, xyz_kron3_cancel_smul]
    simp only [Matrix.mul_one, Matrix.one_mul]; exact biLaurentMatrix_add_self _
  have hb41 : ((Ir₁ ⊗ₖ B) ⊗ₖ Ir₃) * ((Ir₁ ⊗ₖ In₂) ⊗ₖ (CbT.map biLaurentInv)ᵀ) +
      ((Ir₁ ⊗ₖ Ir₂) ⊗ₖ C) * ((Ir₁ ⊗ₖ (BbT.map biLaurentInv)ᵀ) ⊗ₖ In₃) = 0 := by
    dsimp only [In₁, In₂, In₃, Ir₁, Ir₂, Ir₃]
    rw [hBbi, hCbi, hk_smulM sNeg, hk_smulR sNeg, Matrix.mul_smul, Matrix.mul_smul,
      xyz_kron3_cancel_smul, xyz_kron3_cancel_smul]
    simp only [Matrix.mul_one, Matrix.one_mul]; exact biLaurentMatrix_add_self _
  have hb42 : ((A ⊗ₖ Ir₂) ⊗ₖ Ir₃) * ((In₁ ⊗ₖ Ir₂) ⊗ₖ (CbT.map biLaurentInv)ᵀ) +
      ((Ir₁ ⊗ₖ Ir₂) ⊗ₖ C) * (((AbT.map biLaurentInv)ᵀ ⊗ₖ Ir₂) ⊗ₖ In₃) = 0 := by
    dsimp only [In₁, In₂, In₃, Ir₁, Ir₂, Ir₃]
    rw [hCbi, hAbi, hk_smulR sNeg, hk_smulL₁ sNeg, Matrix.mul_smul, Matrix.mul_smul,
      xyz_kron3_cancel_smul, xyz_kron3_cancel_smul]
    simp only [Matrix.mul_one, Matrix.one_mul]; exact biLaurentMatrix_add_self _
  have hb43 : ((A ⊗ₖ Ir₂) ⊗ₖ Ir₃) * ((In₁ ⊗ₖ (BbT.map biLaurentInv)ᵀ) ⊗ₖ Ir₃) +
      ((Ir₁ ⊗ₖ B) ⊗ₖ Ir₃) * (((AbT.map biLaurentInv)ᵀ ⊗ₖ In₂) ⊗ₖ Ir₃) = 0 := by
    dsimp only [In₁, In₂, In₃, Ir₁, Ir₂, Ir₃]
    rw [hBbi, hAbi, hk_smulM sNeg, hk_smulL₁ sNeg, Matrix.mul_smul, Matrix.mul_smul,
      xyz_kron3_cancel_smul, xyz_kron3_cancel_smul]
    simp only [Matrix.mul_one, Matrix.one_mul]; exact biLaurentMatrix_add_self _
  have hd1 : ((Ir₁ ⊗ₖ BbT) ⊗ₖ In₃) * ((Ir₁ ⊗ₖ (BbT.map biLaurentInv)ᵀ) ⊗ₖ In₃) +
      ((Ir₁ ⊗ₖ BbT) ⊗ₖ In₃) * ((Ir₁ ⊗ₖ (BbT.map biLaurentInv)ᵀ) ⊗ₖ In₃) = 0 :=
    biLaurentMatrix_add_self _
  have hd2 : ((In₁ ⊗ₖ B) ⊗ₖ In₃) * ((In₁ ⊗ₖ Biᵀ) ⊗ₖ In₃) +
      ((In₁ ⊗ₖ B) ⊗ₖ In₃) * ((In₁ ⊗ₖ Biᵀ) ⊗ₖ In₃) = 0 := biLaurentMatrix_add_self _
  have hd3 : ((In₁ ⊗ₖ BbT) ⊗ₖ Ir₃) * ((In₁ ⊗ₖ (BbT.map biLaurentInv)ᵀ) ⊗ₖ Ir₃) +
      ((In₁ ⊗ₖ BbT) ⊗ₖ Ir₃) * ((In₁ ⊗ₖ (BbT.map biLaurentInv)ᵀ) ⊗ₖ Ir₃) = 0 :=
    biLaurentMatrix_add_self _
  have hd4 : ((Ir₁ ⊗ₖ B) ⊗ₖ Ir₃) * ((Ir₁ ⊗ₖ Biᵀ) ⊗ₖ Ir₃) +
      ((Ir₁ ⊗ₖ B) ⊗ₖ Ir₃) * ((Ir₁ ⊗ₖ Biᵀ) ⊗ₖ Ir₃) = 0 := biLaurentMatrix_add_self _
  dsimp only [In₁, In₂, In₃, Ir₁, Ir₂, Ir₃] at hd1 hd2 hd3 hd4
  refine Matrix.ext fun r c ↦ ?_
  rcases r with (i | i) | (i | i) <;> rcases c with (j | j) | (j | j)
  · exact congrFun (congrFun hd1 i) j
  · exact congrFun (congrFun hb12 i) j
  · exact congrFun (congrFun hb13 i) j
  · exact congrFun (congrFun hb14 i) j
  · exact congrFun (congrFun hb21 i) j
  · exact congrFun (congrFun hd2 i) j
  · exact congrFun (congrFun hb23 i) j
  · exact congrFun (congrFun hb24 i) j
  · exact congrFun (congrFun hb31 i) j
  · exact congrFun (congrFun hb32 i) j
  · exact congrFun (congrFun hd3 i) j
  · exact congrFun (congrFun hb34 i) j
  · exact congrFun (congrFun hb41 i) j
  · exact congrFun (congrFun hb42 i) j
  · exact congrFun (congrFun hb43 i) j
  · exact congrFun (congrFun hd4 i) j

/-- **Construction 1 (unconditional commutation)**: for all `m₁, m₂ : ℕ` and arbitrary bivariate
Laurent matrices `A, B, C`, the 2D-SC XYZ characteristic function satisfies
$\langle \mathbf{F}(U,V), \mathbf{F}(U^{-1},V^{-1}) \rangle_s = 0$. -/
theorem construction1_xyz_laurentSymplectic_eq_zero (m₁ m₂ : ℕ) {r₁ n₁ r₂ n₂ r₃ n₃ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) BiLaurentF2)
    (B : Matrix (Fin r₂) (Fin n₂) BiLaurentF2)
    (C : Matrix (Fin r₃) (Fin n₃) BiLaurentF2) :
    laurentSymplectic (xyzCharFunc m₁ m₂ A B C) (xyzCharFunc m₁ m₂ A B C).invUV = 0 := by
  rw [xyzCharFunc_def, laurentSymplectic_reindex_eq, xyzBlock_symplectic_eq_zero]
  exact Matrix.ext fun i j ↦ by simp

/-- **Construction 1 stabilizer theorem (under `-I ∉ S`)**: whenever `H` has characteristic
function `xyzCharFunc m₁ m₂ A B C` and `-I` does not lie in the generated group, the resulting
2D-SC XYZ code with `m₁ < L₁` and `m₂ < L₂` is a stabilizer code. -/
theorem construction1_xyz_isStabilizerGroup {m₁ m₂ L₁ L₂ r₁ n₁ r₂ n₂ r₃ n₃ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (A : Matrix (Fin r₁) (Fin n₁) BiLaurentF2)
    (B : Matrix (Fin r₂) (Fin n₂) BiLaurentF2)
    (C : Matrix (Fin r₃) (Fin n₃) BiLaurentF2)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) →
      Matrix (Fin (r₁ * n₂ * n₃ + n₁ * r₂ * n₃ + n₁ * n₂ * r₃ + r₁ * r₂ * r₃))
        (Fin (n₁ * n₂ * n₃ + n₁ * r₂ * r₃ + r₁ * n₂ * r₃ + r₁ * r₂ * n₃)) PauliSymbol)
    (hF : charFunc H = xyzCharFunc m₁ m₂ A B C)
    (hneg : -LinearMap.id ∉ generatedGroup
      (fun i ↦ pauliOp (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H) i))) :
    IsStabilizerGroup (generatedGroup
      (fun i ↦ pauliOp (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H) i))) :=
  (theorem1_twoDimSC_isStabilizerGroup hm₁ hm₂ H
    ((laurentSymplectic_charFunc_eq_zero_iff H).mp
      (hF ▸ construction1_xyz_laurentSymplectic_eq_zero m₁ m₂ A B C))
    hneg).1

/-- Concrete `1 × 1` XYZ check matrix `[[X,I,Z,Y],[Y,Z,I,X],[Z,Y,X,I],[I,X,Y,Z]]` (`N = 4`). -/
def xyz1x1CheckMatrix : Matrix (Fin 4) (Fin 4) PauliSymbol :=
  Matrix.of ![![.X, .I, .Z, .Y], ![.Y, .Z, .I, .X], ![.Z, .Y, .X, .I], ![.I, .X, .Y, .Z]]

theorem xyz1x1_charFunc_eq :
    charFunc (fun (_ : Fin 1) (_ : Fin 1) ↦ xyz1x1CheckMatrix) =
      xyzCharFunc 0 0
        (1 : Matrix (Fin 1) (Fin 1) BiLaurentF2)
        (1 : Matrix (Fin 1) (Fin 1) BiLaurentF2)
        (1 : Matrix (Fin 1) (Fin 1) BiLaurentF2) := by
  have hcomp1 : complementaryMatrix 0 0 (1 : Matrix (Fin 1) (Fin 1) BiLaurentF2) = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j; simp [complementaryMatrix_apply, complementaryPoly_def]
  have hr0 : (xyzRowEquiv 1 1 1 1 1 1).symm 0 = Sum.inl (Sum.inl ((0, 0), 0)) := rfl
  have hr1 : (xyzRowEquiv 1 1 1 1 1 1).symm 1 = Sum.inl (Sum.inr ((0, 0), 0)) := rfl
  have hr2 : (xyzRowEquiv 1 1 1 1 1 1).symm 2 = Sum.inr (Sum.inl ((0, 0), 0)) := rfl
  have hr3 : (xyzRowEquiv 1 1 1 1 1 1).symm 3 = Sum.inr (Sum.inr ((0, 0), 0)) := rfl
  have hc0 : (xyzColEquiv 1 1 1 1 1 1).symm 0 = Sum.inl (Sum.inl ((0, 0), 0)) := rfl
  have hc1 : (xyzColEquiv 1 1 1 1 1 1).symm 1 = Sum.inl (Sum.inr ((0, 0), 0)) := rfl
  have hc2 : (xyzColEquiv 1 1 1 1 1 1).symm 2 = Sum.inr (Sum.inl ((0, 0), 0)) := rfl
  have hc3 : (xyzColEquiv 1 1 1 1 1 1).symm 3 = Sum.inr (Sum.inr ((0, 0), 0)) := rfl
  have hxb : PauliSymbol.I.xBit = 0 ∧ PauliSymbol.X.xBit = 1 ∧
      PauliSymbol.Y.xBit = 1 ∧ PauliSymbol.Z.xBit = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hzb : PauliSymbol.I.zBit = 0 ∧ PauliSymbol.X.zBit = 0 ∧
      PauliSymbol.Y.zBit = 1 ∧ PauliSymbol.Z.zBit = 1 := ⟨rfl, rfl, rfl, rfl⟩
  refine charFunc_ext _ _ (Matrix.ext fun a b ↦ ?_) (Matrix.ext fun a b ↦ ?_)
  · simp only [charFunc_fst_apply, xyzCharFunc_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      xyzXBlock, hcomp1, Matrix.transpose_one]
    fin_cases a <;> fin_cases b <;>
      simp [hr0, hr1, hr2, hr3, hc0, hc1, hc2, hc3, xyz1x1CheckMatrix, hxb]
  · simp only [charFunc_snd_apply, xyzCharFunc_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      xyzZBlock, hcomp1, Matrix.transpose_one]
    fin_cases a <;> fin_cases b <;>
      simp [hr0, hr1, hr2, hr3, hc0, hc1, hc2, hc3, xyz1x1CheckMatrix, hzb]

/-- Unconditional verification that the concrete `1 × 1` XYZ code (`[[4, 1]]`) excludes `-I`,
forms a genuine stabilizer group, and has code dimension `2`. -/
theorem xyz1x1_isStabilizerGroup :
    let gens := fun i : Fin 4 ↦ pauliOp (xyz1x1CheckMatrix i);
    -LinearMap.id ∉ generatedGroup gens ∧
      IsStabilizerGroup (generatedGroup gens) ∧
      Module.finrank ℂ (stabilizerCode (generatedGroup gens)) = 2 := by
  intro gens
  let c : Fin 3 → Fin 4 → ZMod 2 := fun i k ↦ (xyz1x1CheckMatrix i.castSucc k).xBit
  let d : Fin 3 → Fin 4 → ZMod 2 := fun i k ↦ (xyz1x1CheckMatrix i.castSucc k).zBit
  let gens3 : Fin 3 → QubitSpace 4 →ₗ[ℂ] QubitSpace 4 := fun i ↦ pauliE (c i) (d i)
  have hcomm3 : ∀ i j : Fin 3, symplecticInnerVec (c i) (d i) (c j) (d j) = 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hind3 : LinearIndependent (ZMod 2) (fun i : Fin 3 ↦ (c i, d i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hx0 := congrFun (congrArg Prod.fst hg) 0
    have hx1 := congrFun (congrArg Prod.fst hg) 1
    have hz0 := congrFun (congrArg Prod.snd hg) 0
    have hz2 := congrFun (congrArg Prod.snd hg) 2
    simp only [Fin.sum_univ_three, Prod.smul_mk, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at hx0 hx1 hz0 hz2
    have hvals : g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 := by
      generalize g 0 = g0 at hx0 hx1 hz0 hz2
      generalize g 1 = g1 at hx0 hx1 hz0 hz2
      generalize g 2 = g2 at hx0 hx1 hz0 hz2
      decide +revert
    fin_cases i
    · exact hvals.1
    · exact hvals.2.1
    · exact hvals.2.2
  have hrow3 : gens 3 = gens3 0 ∘ₗ gens3 1 ∘ₗ gens3 2 := by
    have hx : (fun k : Fin 4 ↦ (xyz1x1CheckMatrix 3 k).xBit) = c 0 + c 1 + c 2 := by
      funext k; fin_cases k <;> decide
    have hz : (fun k : Fin 4 ↦ (xyz1x1CheckMatrix 3 k).zBit) = d 0 + d 1 + d 2 := by
      funext k; fin_cases k <;> decide
    have h01 : gens3 0 ∘ₗ gens3 1 = pauliE (c 0 + c 1) (d 0 + d 1) := by
      have hw0 : ∑ k : Fin 4, (c 0 k).val * (d 0 k).val = 1 := by decide
      have hw1 : ∑ k : Fin 4, (c 1 k).val * (d 1 k).val = 1 := by decide
      have hw01 : ∑ k : Fin 4, ((c 0 + c 1) k).val * ((d 0 + d 1) k).val = 0 := by decide
      have hdot : (d 0 ⬝ᵥ c 1).val = 1 := by decide
      simp only [gens3, pauliE_def, LinearMap.smul_comp, LinearMap.comp_smul, pauliD_comp_pauliD,
        smul_smul, hw0, hw1, hw01, hdot]
      congr 1; simp [pow_zero]
    have h012 : gens3 0 ∘ₗ gens3 1 ∘ₗ gens3 2 = pauliE (c 0 + c 1 + c 2) (d 0 + d 1 + d 2) := by
      rw [← LinearMap.comp_assoc, h01]
      have hw01 : ∑ k : Fin 4, ((c 0 + c 1) k).val * ((d 0 + d 1) k).val = 0 := by decide
      have hw2 : ∑ k : Fin 4, (c 2 k).val * (d 2 k).val = 1 := by decide
      have hw012 : ∑ k : Fin 4, ((c 0 + c 1 + c 2) k).val * ((d 0 + d 1 + d 2) k).val = 1 := by
        decide
      have hdot : ((d 0 + d 1) ⬝ᵥ c 2).val = 0 := by decide
      simp only [gens3, pauliE_def, LinearMap.smul_comp, LinearMap.comp_smul, pauliD_comp_pauliD,
        smul_smul, hw01, hw2, hw012, hdot]
      congr 1; simp
    rw [h012, ← hx, ← hz]; rfl
  have hgen_eq : generatedGroup gens = generatedGroup gens3 := by
    apply Set.Subset.antisymm
    · intro g hg
      refine Submonoid.closure_induction ?_ (Submonoid.one_mem _)
        (fun _ _ _ _ hx hy ↦ Submonoid.mul_mem _ hx hy) hg
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submonoid.subset_closure ⟨0, rfl⟩
      · exact Submonoid.subset_closure ⟨1, rfl⟩
      · exact Submonoid.subset_closure ⟨2, rfl⟩
      · rw [show gens ⟨3, by decide⟩ = gens3 0 ∘ₗ gens3 1 ∘ₗ gens3 2 from hrow3]
        exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨0, rfl⟩)
          (Submonoid.mul_mem _ (Submonoid.subset_closure ⟨1, rfl⟩)
            (Submonoid.subset_closure ⟨2, rfl⟩))
    · intro g hg
      refine Submonoid.closure_induction ?_ (Submonoid.one_mem _)
        (fun _ _ _ _ hx hy ↦ Submonoid.mul_mem _ hx hy) hg
      rintro _ ⟨i, rfl⟩
      exact Submonoid.subset_closure ⟨i.castSucc, rfl⟩
  have hmain := isStabilizerGroup_of_indep (fun _ : Fin 3 ↦ (1 : ℂ)) c d (fun _ ↦ Or.inl rfl)
    hcomm3 hind3
  have hgens3 : (fun i : Fin 3 ↦ (1 : ℂ) • pauliE (c i) (d i)) = gens3 := by
    funext i; simp [gens3]
  dsimp only at hmain
  rw [hgens3, ← hgen_eq] at hmain
  exact ⟨hmain.1.neg_id_notMem, hmain.1, by simpa using hmain.2⟩

end XYZCodes

/-! ### Section 4: Example 8 (`exam: other example lifting`, `example9_*`; QC Lifting of eq. (34),
`eqn: other example base`, formalized as `example5_*`, `SC_QLDPC_QuantumJournal.tex:871-884`) -/

section Example9

/-- Embed `circulantShiftZ z k * U^u * V^v` into `Matrix (Fin z) (Fin z) BiLaurentF2`. -/
noncomputable def liftShiftMonomial (z : ℕ) (k u v : ℤ) :
    Matrix (Fin z) (Fin z) BiLaurentF2 :=
  (circulantShiftZ z k).map fun c ↦
    LaurentPolynomial.C (LaurentPolynomial.C c) * LaurentPolynomial.monomial (ZMod 2) u v

private theorem liftShiftMonomial_mul (z : ℕ) [NeZero z] (k₁ u₁ v₁ k₂ u₂ v₂ : ℤ) :
    liftShiftMonomial z k₁ u₁ v₁ * liftShiftMonomial z k₂ u₂ v₂ =
      liftShiftMonomial z (k₁ + k₂) (u₁ + u₂) (v₁ + v₂) := by
  have hmul : liftShiftMonomial z k₁ u₁ v₁ * liftShiftMonomial z k₂ u₂ v₂ =
      ((circulantShiftZ z k₁ * circulantShiftZ z k₂).map
        (fun c ↦ LaurentPolynomial.C (LaurentPolynomial.C c))) *
        (LaurentPolynomial.monomial (ZMod 2) (u₁ + u₂) (v₁ + v₂) •
          (1 : Matrix (Fin z) (Fin z) BiLaurentF2)) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [liftShiftMonomial, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, map_sum, map_mul, Finset.sum_mul,
      ← LaurentPolynomial.monomial_mul_monomial]
    refine Finset.sum_congr rfl fun t _ ↦ mul_mul_mul_comm _ _ _ _
  rw [hmul, circulantShiftZ_mul]
  refine Matrix.ext fun i j ↦ ?_
  simp only [liftShiftMonomial, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private theorem liftShiftMonomial_map_inv_transpose (z : ℕ) [NeZero z] (k u v : ℤ) :
    ((liftShiftMonomial z k u v).map biLaurentInv)ᵀ =
      liftShiftMonomial z (-k) (-u) (-v) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [liftShiftMonomial, Matrix.transpose_apply, Matrix.map_apply, map_mul,
    biLaurentInv_C_C, biLaurentInv_monomial]
  rw [← circulantShiftZ_transpose z k, Matrix.transpose_apply]

/-- Characteristic function of Example 8 (`exam: other example lifting`, formalized as
`example9_*`), the lifted `3z × 3z` code (`SC_QLDPC_QuantumJournal.tex:874-882`). -/
noncomputable def example9_charFunc (z : ℕ) (e g y : ℤ) :
    PauliLaurentMatrix (3 * z) (3 * z) :=
  let s := liftShiftMonomial z
  let XBlk : Matrix (Fin 3 × Fin z) (Fin 3 × Fin z) BiLaurentF2 :=
    Matrix.of fun p q ↦ match p.1, q.1 with
      | 0, 0 => (s (e + y) 0 0 + s (2 * e - g) 1 0) p.2 q.2
      | 0, 1 => (s e 0 0 + s e 0 1) p.2 q.2
      | 0, 2 => 0
      | 1, 0 => s e 1 1 p.2 q.2
      | 1, 1 => 0
      | 1, 2 => (s g 0 0 + s (e - y) 1 1) p.2 q.2
      | 2, 0 => 0
      | 2, 1 => (s (2 * g - e + y) 0 1 + s g 1 2 + s (e - y) 2 2) p.2 q.2
      | 2, 2 => (s (e - y) 2 1 + s g 1 0) p.2 q.2
  let ZBlk : Matrix (Fin 3 × Fin z) (Fin 3 × Fin z) BiLaurentF2 :=
    Matrix.of fun p q ↦ match p.1, q.1 with
      | 0, 0 => 0
      | 0, 1 => (s e 0 0 + s e 0 1) p.2 q.2
      | 0, 2 => s e 0 0 p.2 q.2
      | 1, 0 => s e 1 1 p.2 q.2
      | 1, 1 => s g 0 1 p.2 q.2
      | 1, 2 => 0
      | 2, 0 => (s (g + y) 1 0 + s (g + y) 1 1 + s e 2 2) p.2 q.2
      | 2, 1 => 0
      | 2, 2 => (s (e - y) 2 1 + s g 1 0) p.2 q.2
  (Matrix.reindex finProdFinEquiv finProdFinEquiv XBlk,
   Matrix.reindex finProdFinEquiv finProdFinEquiv ZBlk)

/-- **Example 8 (`exam: other example lifting`) commutation**: for `z` (`[NeZero z]`) and
all `e, g, y : ℤ`, `laurentSymplectic (example9_charFunc z e g y) _ = 0` (`example9_*`). -/
theorem example9_laurentSymplectic_eq_zero (z : ℕ) [NeZero z] (e g y : ℤ) :
    laurentSymplectic (example9_charFunc z e g y) (example9_charFunc z e g y).invUV = 0 := by
  let s := liftShiftMonomial z
  let Xm : Fin 3 → Fin 3 → Matrix (Fin z) (Fin z) BiLaurentF2 :=
    ![![s (e + y) 0 0 + s (2 * e - g) 1 0, s e 0 0 + s e 0 1, 0],
      ![s e 1 1, 0, s g 0 0 + s (e - y) 1 1],
      ![0, s (2 * g - e + y) 0 1 + s g 1 2 + s (e - y) 2 2, s (e - y) 2 1 + s g 1 0]]
  let Zm : Fin 3 → Fin 3 → Matrix (Fin z) (Fin z) BiLaurentF2 :=
    ![![0, s e 0 0 + s e 0 1, s e 0 0],
      ![s e 1 1, s g 0 1, 0],
      ![s (g + y) 1 0 + s (g + y) 1 1 + s e 2 2, 0, s (e - y) 2 1 + s g 1 0]]
  let XBlk : Matrix (Fin 3 × Fin z) (Fin 3 × Fin z) BiLaurentF2 :=
    Matrix.of fun p q ↦ Xm p.1 q.1 p.2 q.2
  let ZBlk : Matrix (Fin 3 × Fin z) (Fin 3 × Fin z) BiLaurentF2 :=
    Matrix.of fun p q ↦ Zm p.1 q.1 p.2 q.2
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hdef : example9_charFunc z e g y =
      (Matrix.reindex finProdFinEquiv finProdFinEquiv XBlk,
       Matrix.reindex finProdFinEquiv finProdFinEquiv ZBlk) := by
    dsimp only [example9_charFunc]
    refine charFunc_ext _ _ (Matrix.ext fun a b ↦ ?_) (Matrix.ext fun a b ↦ ?_)
    · obtain ⟨⟨r, ri⟩, rfl⟩ := finProdFinEquiv.surjective a
      obtain ⟨⟨c, ci⟩, rfl⟩ := finProdFinEquiv.surjective b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.of_apply, XBlk, Xm]
      rcases hfin3 r with rfl | rfl | rfl <;> rcases hfin3 c with rfl | rfl | rfl <;> rfl
    · obtain ⟨⟨r, ri⟩, rfl⟩ := finProdFinEquiv.surjective a
      obtain ⟨⟨c, ci⟩, rfl⟩ := finProdFinEquiv.surjective b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.of_apply, ZBlk, Zm]
      rcases hfin3 r with rfl | rfl | rfl <;> rcases hfin3 c with rfl | rfl | rfl <;> rfl
  rw [hdef, laurentSymplectic_reindex_eq]
  have hblk : XBlk * (ZBlk.map biLaurentInv)ᵀ + ZBlk * (XBlk.map biLaurentInv)ᵀ = 0 := by
    have hmul_sum : ∀ (a b : Fin 3) (i j : Fin z),
        (XBlk * (ZBlk.map biLaurentInv)ᵀ + ZBlk * (XBlk.map biLaurentInv)ᵀ) (a, i) (b, j) =
          (∑ k : Fin 3, (Xm a k * ((Zm b k).map biLaurentInv)ᵀ +
            Zm a k * ((Xm b k).map biLaurentInv)ᵀ)) i j := fun a b i j ↦ by
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.transpose_apply,
        Matrix.map_apply, Matrix.sum_apply, Finset.sum_add_distrib]
      congr 1
    have h_inv_add : ∀ A B : Matrix (Fin z) (Fin z) BiLaurentF2,
        (A + B).map biLaurentInv = A.map biLaurentInv + B.map biLaurentInv := fun A B ↦
      Matrix.ext fun u v ↦ by simp [map_add]
    have h_inv_zero : (0 : Matrix (Fin z) (Fin z) BiLaurentF2).map biLaurentInv = 0 :=
      Matrix.ext fun u v ↦ by simp
    have hm : ∀ k₁ u₁ v₁ k₂ u₂ v₂ : ℤ,
        s k₁ u₁ v₁ * ((s k₂ u₂ v₂).map biLaurentInv)ᵀ = s (k₁ - k₂) (u₁ - u₂) (v₁ - v₂) :=
      fun k₁ u₁ v₁ k₂ u₂ v₂ ↦ by
        rw [liftShiftMonomial_map_inv_transpose, liftShiftMonomial_mul]; rfl
    have hSym : ∀ a b : Fin 3,
        (∑ k : Fin 3, (Xm b k * ((Zm a k).map biLaurentInv)ᵀ +
          Zm b k * ((Xm a k).map biLaurentInv)ᵀ)) = 0 →
        (∑ k : Fin 3, (Xm a k * ((Zm b k).map biLaurentInv)ᵀ +
          Zm a k * ((Xm b k).map biLaurentInv)ᵀ)) = 0 := by
      intro a b h0
      have h1 : (∑ k : Fin 3, (Xm b k * ((Zm a k).map biLaurentInv)ᵀ +
          Zm b k * ((Xm a k).map biLaurentInv)ᵀ)).map biLaurentInv = 0 := by
        rw [h0]; exact h_inv_zero
      have hmap_sum : ∀ f : Fin 3 → Matrix (Fin z) (Fin z) BiLaurentF2,
          (∑ k : Fin 3, f k).map biLaurentInv = ∑ k : Fin 3, (f k).map biLaurentInv :=
        fun f ↦ Matrix.ext fun u v ↦ by
          simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]
      rw [← Matrix.transpose_zero, ← h1, hmap_sum, Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [h_inv_add, Matrix.transpose_add]
      have hmul_inv : ∀ P Q : Matrix (Fin z) (Fin z) BiLaurentF2,
          ((P * ((Q.map biLaurentInv)ᵀ)).map biLaurentInv)ᵀ =
            Q * ((P.map biLaurentInv)ᵀ) := fun P Q ↦ Matrix.ext fun u v ↦ by
        simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul,
          biLaurentInv_biLaurentInv]
        exact Finset.sum_congr rfl fun t _ ↦ mul_comm (biLaurentInv (P v t)) (Q u t)
      rw [hmul_inv, hmul_inv, add_comm]
    have h2int : ∀ M : Matrix (Fin z) (Fin z) BiLaurentF2, (2 : ℤ) • M = 0 := fun M ↦ by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul, two_nsmul]
      exact biLaurentMatrix_add_self M
    have hk1 : e + y - e = y := by ring
    have hk2 : e - (e - y) = y := by ring
    have hk3 : 2 * e - g - e = e - g := by ring
    have hk4 : e + y - (g + y) = e - g := by ring
    have hk5 : 2 * e - g - (g + y) = 2 * e - 2 * g - y := by ring
    have hk6 : e - (2 * g - e + y) = 2 * e - 2 * g - y := by ring
    have hk7 : e - (g + y) = e - g - y := by ring
    have hk8 : e - y - g = e - g - y := by ring
    have hk9 : g - (2 * g - e + y) = e - g - y := by ring
    have hz01 : (0 : ℤ) - 1 = -1 := rfl
    have hz02 : (0 : ℤ) - 2 = -2 := rfl
    have hz12 : (1 : ℤ) - 2 = -1 := rfl
    have hz10 : (1 : ℤ) - 0 = 1 := rfl
    have h01 : ∑ k : Fin 3, (Xm 0 k * ((Zm 1 k).map biLaurentInv)ᵀ +
        Zm 0 k * ((Xm 1 k).map biLaurentInv)ᵀ) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Xm, Zm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.isValue,
        h_inv_zero, h_inv_add, Matrix.transpose_zero, Matrix.transpose_add, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.add_mul, Matrix.mul_add, hm, hk1, hk2, hk3,
        sub_self, hz01]
      abel_nf; simp only [h2int]; abel
    have h02 : ∑ k : Fin 3, (Xm 0 k * ((Zm 2 k).map biLaurentInv)ᵀ +
        Zm 0 k * ((Xm 2 k).map biLaurentInv)ᵀ) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Xm, Zm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.isValue,
        h_inv_zero, h_inv_add, Matrix.transpose_zero, Matrix.transpose_add, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.add_mul, Matrix.mul_add, hm, hk1, hk2, hk3,
        hk4, hk5, hk6, sub_self, hz01, hz02, hz12]
      abel_nf; simp only [h2int]; abel
    have h12 : ∑ k : Fin 3, (Xm 1 k * ((Zm 2 k).map biLaurentInv)ᵀ +
        Zm 1 k * ((Xm 2 k).map biLaurentInv)ᵀ) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Xm, Zm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.isValue,
        h_inv_zero, h_inv_add, Matrix.transpose_zero, Matrix.transpose_add, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.add_mul, Matrix.mul_add, hm, hk7, hk8, hk9,
        sub_self, hz01, hz02, hz12, hz10]
      abel_nf; simp only [h2int]; abel
    have hrowcol : ∀ a b : Fin 3,
        ∑ k : Fin 3, (Xm a k * ((Zm b k).map biLaurentInv)ᵀ +
          Zm a k * ((Xm b k).map biLaurentInv)ᵀ) = 0 := by
      intro a b
      rcases hfin3 a with rfl | rfl | rfl <;> rcases hfin3 b with rfl | rfl | rfl
      · rw [Fin.sum_univ_three]
        simp only [Xm, Zm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.isValue,
          h_inv_zero, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
        exact biLaurentMatrix_add_self _
      · exact h01
      · exact h02
      · exact hSym 1 0 h01
      · rw [Fin.sum_univ_three]
        simp only [Xm, Zm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.isValue,
          h_inv_zero, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero]
        exact biLaurentMatrix_add_self _
      · exact h12
      · exact hSym 2 0 h02
      · exact hSym 2 1 h12
      · rw [Fin.sum_univ_three]
        simp only [Xm, Zm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.isValue,
          h_inv_zero, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
        exact biLaurentMatrix_add_self _
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [hmul_sum a b i j, hrowcol a b]; rfl
  rw [hblk]; exact Matrix.ext fun a b ↦ by simp

end Example9

/-! ### Section 5: Remark 7 (1D Generalized Bicycle Codes and `[[126, 28]]`)

See `SC_QLDPC_QuantumJournal.tex:886-909`. -/

section GBCodes

/-- Characteristic function of a 1D Generalized Bicycle (GB) code embedded into `BiLaurentF2`:
`[[X a(U), X b(U)], [Z U^L b(U⁻¹), Z U^L a(U⁻¹)]]`. -/
noncomputable def gbCharFunc (L : ℕ) (a b : LaurentPolynomial (ZMod 2)) :
    PauliLaurentMatrix 2 2 :=
  (Matrix.of ![![LaurentPolynomial.C a, LaurentPolynomial.C b], ![0, 0]],
   Matrix.of ![![0, 0],
     ![LaurentPolynomial.monomial (ZMod 2) L 0 * biLaurentInv (LaurentPolynomial.C b),
       LaurentPolynomial.monomial (ZMod 2) L 0 * biLaurentInv (LaurentPolynomial.C a)]])

theorem gbCharFunc_def (L : ℕ) (a b : LaurentPolynomial (ZMod 2)) :
    gbCharFunc L a b =
      (Matrix.of ![![LaurentPolynomial.C a, LaurentPolynomial.C b], ![0, 0]],
       Matrix.of ![![0, 0],
         ![LaurentPolynomial.monomial (ZMod 2) L 0 * biLaurentInv (LaurentPolynomial.C b),
           LaurentPolynomial.monomial (ZMod 2) L 0 * biLaurentInv (LaurentPolynomial.C a)]]) := by
  rfl

/-- Unconditional bivariate Laurent commutation for all 1D GB codes. -/
theorem gbCharFunc_laurentSymplectic_eq_zero (L : ℕ) (a b : LaurentPolynomial (ZMod 2)) :
    laurentSymplectic (gbCharFunc L a b) (gbCharFunc L a b).invUV = 0 := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rw [laurentSymplectic_def]
  refine Matrix.ext fun i j ↦ ?_
  simp only [gbCharFunc_def, PauliLaurentMatrix.invUV_fst, PauliLaurentMatrix.invUV_snd,
    Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.of_apply, Fin.sum_univ_two, Matrix.zero_apply]
  rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, map_mul,
      biLaurentInv_monomial, biLaurentInv_biLaurentInv, mul_zero, zero_mul, add_zero, zero_add]
  · rw [show LaurentPolynomial.C a *
        (LaurentPolynomial.monomial (ZMod 2) (-(L : ℤ)) (-0) * LaurentPolynomial.C b) +
        LaurentPolynomial.C b *
          (LaurentPolynomial.monomial (ZMod 2) (-(L : ℤ)) (-0) * LaurentPolynomial.C a) =
        (LaurentPolynomial.C a * LaurentPolynomial.monomial (ZMod 2) (-(L : ℤ)) (-0) *
          LaurentPolynomial.C b) +
        (LaurentPolynomial.C a * LaurentPolynomial.monomial (ZMod 2) (-(L : ℤ)) (-0) *
          LaurentPolynomial.C b) by ring]
    exact biLaurent_add_self _
  · rw [show LaurentPolynomial.monomial (ZMod 2) L 0 * biLaurentInv (LaurentPolynomial.C b) *
          biLaurentInv (LaurentPolynomial.C a) +
        LaurentPolynomial.monomial (ZMod 2) L 0 * biLaurentInv (LaurentPolynomial.C a) *
          biLaurentInv (LaurentPolynomial.C b) =
        (LaurentPolynomial.monomial (ZMod 2) L 0 * biLaurentInv (LaurentPolynomial.C b) *
          biLaurentInv (LaurentPolynomial.C a)) +
        (LaurentPolynomial.monomial (ZMod 2) L 0 * biLaurentInv (LaurentPolynomial.C b) *
          biLaurentInv (LaurentPolynomial.C a)) by ring]
    exact biLaurent_add_self _

/-- Component matrix array `Fin L → Fin 1 → Matrix (Fin 2) (Fin 2) PauliSymbol` for a 1D GB code
of block length `L` specified by binary coefficient vectors `a, b : Fin L → ZMod 2`. -/
def gbComponents (L : ℕ) (a b : Fin L → ZMod 2) :
    Fin L → Fin 1 → Matrix (Fin 2) (Fin 2) PauliSymbol :=
  fun i _ ↦ Matrix.of
    ![![PauliSymbol.ofBits (a i) 0, PauliSymbol.ofBits (b i) 0],
      ![PauliSymbol.ofBits 0 (b (-i)), PauliSymbol.ofBits 0 (a (-i))]]

@[simp]
theorem gbComponents_apply (L : ℕ) (a b : Fin L → ZMod 2) (i : Fin L) (j : Fin 1) :
    gbComponents L a b i j = Matrix.of
      ![![PauliSymbol.ofBits (a i) 0, PauliSymbol.ofBits (b i) 0],
        ![PauliSymbol.ofBits 0 (b (-i)), PauliSymbol.ofBits 0 (a (-i))]] := by rfl

/-- **Remark 7 (general 1D GB CSS stabilizer theorem)**: for every `0 < L` and arbitrary binary
coefficient vectors `a, b : Fin L → ZMod 2`, the `2L`-qubit 1D GB code is a CSS stabilizer code. -/
theorem remark7_gb_isStabilizerGroup {L : ℕ} (hL : 0 < L) (a b : Fin L → ZMod 2) :
    let H : Fin (L - 1 + 1) → Fin 1 → Matrix (Fin 2) (Fin 2) PauliSymbol :=
      fun i ↦ gbComponents L a b ⟨i.val, by omega⟩
    IsStabilizerGroup (generatedGroup
      (fun i ↦ pauliOp (flatten2DMatrix (twoDimSCMatrixTB (L - 1) 0 L 1 H) i))) := by
  intro H
  have hm₁ : L - 1 < L := Nat.sub_lt hL Nat.zero_lt_one
  have hm₂ : 0 < 1 := Nat.zero_lt_one
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hcss : ∀ r : Fin 2, (∀ i j k, (H i j r k).IsXType) ∨ (∀ i j k, (H i j r k).IsZType) := by
    intro r; rcases hfin2 r with rfl | rfl
    · refine Or.inl fun i j k ↦ ?_
      rcases hfin2 k with rfl | rfl <;> simp [H]
    · refine Or.inr fun i j k ↦ ?_
      rcases hfin2 k with rfl | rfl <;> simp [H]
  rw [theorem2_cyclic_css_iff hm₁ hm₂ H hcss]
  let aPoly : LaurentPolynomial (ZMod 2) :=
    ∑ i : Fin L, LaurentPolynomial.C (a i) * LaurentPolynomial.T (i : ℤ)
  let bPoly : LaurentPolynomial (ZMod 2) :=
    ∑ i : Fin L, LaurentPolynomial.C (b i) * LaurentPolynomial.T (i : ℤ)
  have htoCyc : ∀ p : Fin L → ZMod 2,
      biLaurentToCyclic L 1 (LaurentPolynomial.C
        (∑ i : Fin L, LaurentPolynomial.C (p i) * LaurentPolynomial.T (i : ℤ))) =
        ∑ i : Fin L, AddMonoidAlgebra.single ((i : ZMod L), (0 : ZMod 1)) (p i) := fun p ↦ by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hT : LaurentPolynomial.C (LaurentPolynomial.T (i : ℤ) : LaurentPolynomial (ZMod 2)) =
        LaurentPolynomial.monomial (ZMod 2) (i : ℤ) 0 := by
      rw [LaurentPolynomial.monomial_def]; simp
    rw [map_mul, map_mul, hT, ← map_mul, biLaurentToCyclic_C_C_mul_monomial,
      Int.cast_natCast, Int.cast_zero]
  have htoCycInv : ∀ p : Fin L → ZMod 2,
      biLaurentToCyclic L 1
        (LaurentPolynomial.monomial (ZMod 2) L 0 *
          biLaurentInv (LaurentPolynomial.C
            (∑ i : Fin L, LaurentPolynomial.C (p i) * LaurentPolynomial.T (i : ℤ)))) =
        ∑ i : Fin L, AddMonoidAlgebra.single ((i : ZMod L), (0 : ZMod 1)) (p (-i)) := fun p ↦ by
    have hL0 : ((L : ℤ) : ZMod L) = 0 := by simp
    have hone : (AddMonoidAlgebra.single ((0 : ZMod L), (0 : ZMod 1)) (1 : ZMod 2) :
        CyclicBiLaurent L 1) = 1 := AddMonoidAlgebra.one_def.symm
    rw [map_mul, biLaurentToCyclic_monomial, hL0, Int.cast_zero, hone,
      one_mul, biLaurentToCyclic_comm_inv, htoCyc p, map_sum]
    rw [← Fintype.sum_equiv (Equiv.neg (Fin L)) _ _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Equiv.neg_apply, cyclicInv_single, Prod.neg_mk, neg_zero]
    have hneg : ((-i : Fin L) : ZMod L) = -((i : ℕ) : ZMod L) := by
      rw [Fin.val_neg', ZMod.natCast_mod, Nat.cast_sub (le_of_lt i.isLt),
        ZMod.natCast_self, zero_sub]
    rw [hneg, neg_neg]
  have hl : ∀ (f : Fin L → ZMod 2),
      (∑ i : Fin (L - 1 + 1),
        AddMonoidAlgebra.single ((i : ZMod L), (0 : ZMod 1)) (f ⟨i.val, by omega⟩)) =
        ∑ i : Fin L, AddMonoidAlgebra.single ((i : ZMod L), (0 : ZMod 1)) (f i) := fun f ↦
    Fintype.sum_equiv (Fin.castOrderIso (by omega)).toEquiv _ _ fun i ↦ rfl
  have hsum01 : ∀ f : Fin (0 + 1) → CyclicBiLaurent L 1,
      (∑ x : Fin (0 + 1), f x) = f 0 := fun f ↦ Fin.sum_univ_one f
  have heq : cyclicCharFunc L 1 H =
      ((gbCharFunc L aPoly bPoly).1.map (biLaurentToCyclic L 1),
       (gbCharFunc L aPoly bPoly).2.map (biLaurentToCyclic L 1)) := by
    refine Prod.ext (Matrix.ext fun r c ↦ ?_) (Matrix.ext fun r c ↦ ?_)
    · rw [cyclicCharFunc_fst_apply]
      rcases hfin2 r with rfl | rfl <;> rcases hfin2 c with rfl | rfl
      · simp only [H, gbCharFunc_def, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
          gbComponents_apply, PauliSymbol.xBit_ofBits, hsum01, Fin.val_zero, Nat.cast_zero]
        rw [hl, ← htoCyc]
      · simp only [H, gbCharFunc_def, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, gbComponents_apply, PauliSymbol.xBit_ofBits, hsum01, Fin.val_zero,
          Nat.cast_zero]
        rw [hl, ← htoCyc]
      · simp [H, gbCharFunc_def]
      · simp [H, gbCharFunc_def]
    · rw [cyclicCharFunc_snd_apply]
      rcases hfin2 r with rfl | rfl <;> rcases hfin2 c with rfl | rfl
      · simp [H, gbCharFunc_def]
      · simp [H, gbCharFunc_def]
      · simp only [H, gbCharFunc_def, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, gbComponents_apply, PauliSymbol.zBit_ofBits, hsum01, Fin.val_zero,
          Nat.cast_zero]
        rw [hl (fun k ↦ b (-k)), ← htoCycInv]
      · simp only [H, gbCharFunc_def, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, gbComponents_apply, PauliSymbol.zBit_ofBits, hsum01, Fin.val_zero,
          Nat.cast_zero]
        rw [hl (fun k ↦ a (-k)), ← htoCycInv]
  have hinv : (cyclicCharFunc L 1 H).invUV =
      ((gbCharFunc L aPoly bPoly).invUV.1.map (biLaurentToCyclic L 1),
       (gbCharFunc L aPoly bPoly).invUV.2.map (biLaurentToCyclic L 1)) := by
    have h1 := congrArg (fun M : CyclicPauliMatrix L 1 2 2 ↦ M.invUV) heq
    rw [h1]
    ext r c <;> simp [CyclicPauliMatrix.invUV_fst, CyclicPauliMatrix.invUV_snd,
      PauliLaurentMatrix.invUV_fst, PauliLaurentMatrix.invUV_snd, biLaurentToCyclic_comm_inv]
  rw [hinv, heq, ← map_biLaurentToCyclic_laurentSymplectic, gbCharFunc_laurentSymplectic_eq_zero]
  ext i j; simp

/-- Polynomial `a(U) = 1 + U + U^14 + U^16 + U^22` for the `[[126, 28]]` GB code. -/
noncomputable def gb126_a : LaurentPolynomial (ZMod 2) :=
  1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 14 +
    LaurentPolynomial.T 16 + LaurentPolynomial.T 22

/-- Polynomial `b(U) = 1 + U^3 + U^13 + U^20 + U^42` for the `[[126, 28]]` GB code. -/
noncomputable def gb126_b : LaurentPolynomial (ZMod 2) :=
  1 + LaurentPolynomial.T 3 + LaurentPolynomial.T 13 +
    LaurentPolynomial.T 20 + LaurentPolynomial.T 42

/-- Coefficient vector of `a(U) = 1 + U + U^14 + U^16 + U^22` in `Fin 63 → ZMod 2`. -/
def gb126_aVec : Fin 63 → ZMod 2 :=
  fun i ↦ if (i : ℕ) ∈ ({0, 1, 14, 16, 22} : Finset ℕ) then 1 else 0

/-- Coefficient vector of `b(U) = 1 + U^3 + U^13 + U^20 + U^42` in `Fin 63 → ZMod 2`. -/
def gb126_bVec : Fin 63 → ZMod 2 :=
  fun i ↦ if (i : ℕ) ∈ ({0, 3, 13, 20, 42} : Finset ℕ) then 1 else 0

/-- Characteristic function of the `[[126, 28]]` GB code from eq. (54). -/
noncomputable def gb126CharFunc : PauliLaurentMatrix 2 2 :=
  let m (k : ℤ) := LaurentPolynomial.monomial (ZMod 2) k 0
  (Matrix.of
    ![![1 + m 1 + m 14 + m 16 + m 22, 1 + m 3 + m 13 + m 20 + m 42], ![0, 0]],
   Matrix.of
    ![![0, 0],
      ![1 + m 60 + m 50 + m 43 + m 21, 1 + m 62 + m 49 + m 47 + m 41]])

/-- Equivalence modulo `U ^ 63 - 1` between eq. (53) (`gbCharFunc 63 gb126_a gb126_b`) and
eq. (54) (`gb126CharFunc`, in `gb126_eq_1264_1268`), and cyclic mod-63 symplectic commutation. -/
theorem gb126_eq_1264_1268 :
    let F1264 := gbCharFunc 63 gb126_a gb126_b
    (F1264.1.map (biLaurentToCyclic 63 1), F1264.2.map (biLaurentToCyclic 63 1)) =
      (gb126CharFunc.1.map (biLaurentToCyclic 63 1),
       gb126CharFunc.2.map (biLaurentToCyclic 63 1)) ∧
    cyclicSymplectic (cyclicCharFunc 63 1 (gbComponents 63 gb126_aVec gb126_bVec))
      (cyclicCharFunc 63 1 (gbComponents 63 gb126_aVec gb126_bVec)).invUV = 0 := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hT : ∀ k : ℤ, LaurentPolynomial.C (LaurentPolynomial.T k : LaurentPolynomial (ZMod 2)) =
      LaurentPolynomial.monomial (ZMod 2) k 0 := fun k ↦ by
    rw [LaurentPolynomial.monomial_def]; simp
  have heq : (gbCharFunc 63 gb126_a gb126_b).1.map (biLaurentToCyclic 63 1) =
      gb126CharFunc.1.map (biLaurentToCyclic 63 1) ∧
      (gbCharFunc 63 gb126_a gb126_b).2.map (biLaurentToCyclic 63 1) =
      gb126CharFunc.2.map (biLaurentToCyclic 63 1) := by
    constructor
    · refine Matrix.ext fun i j ↦ ?_
      rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
        simp [gbCharFunc_def, gb126CharFunc, gb126_a, gb126_b, hT]
    · refine Matrix.ext fun i j ↦ ?_
      rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
        simp only [gbCharFunc_def, gb126CharFunc, gb126_a, gb126_b, Matrix.map_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_one,
          mul_one, mul_add, biLaurentInv_monomial, hT, LaurentPolynomial.monomial_mul_monomial,
          neg_zero, add_zero, map_zero, biLaurentToCyclic_monomial, Int.cast_zero]
      · rw [AddMonoidAlgebra.one_def,
          show ((↑(63 : ℕ) : ℤ) : ZMod 63) = 0 from by decide,
          show ((↑(63 : ℕ) + -3 : ℤ) : ZMod 63) = 60 from by decide,
          show ((↑(63 : ℕ) + -13 : ℤ) : ZMod 63) = 50 from by decide,
          show ((↑(63 : ℕ) + -20 : ℤ) : ZMod 63) = 43 from by decide,
          show ((↑(63 : ℕ) + -42 : ℤ) : ZMod 63) = 21 from by decide]
        rfl
      · rw [AddMonoidAlgebra.one_def,
          show ((↑(63 : ℕ) : ℤ) : ZMod 63) = 0 from by decide,
          show ((↑(63 : ℕ) + -1 : ℤ) : ZMod 63) = 62 from by decide,
          show ((↑(63 : ℕ) + -14 : ℤ) : ZMod 63) = 49 from by decide,
          show ((↑(63 : ℕ) + -16 : ℤ) : ZMod 63) = 47 from by decide,
          show ((↑(63 : ℕ) + -22 : ℤ) : ZMod 63) = 41 from by decide]
        rfl
  refine ⟨Prod.ext heq.1 heq.2, ?_⟩
  have h126 := remark7_gb_isStabilizerGroup (by decide : 0 < 63) gb126_aVec gb126_bVec
  have hcss : ∀ r : Fin 2,
      (∀ i j k, (gbComponents 63 gb126_aVec gb126_bVec i j r k).IsXType) ∨
        (∀ i j k, (gbComponents 63 gb126_aVec gb126_bVec i j r k).IsZType) := fun r ↦ by
    rcases hfin2 r with rfl | rfl
    · exact Or.inl fun i j k ↦ by rcases hfin2 k with rfl | rfl <;> simp
    · exact Or.inr fun i j k ↦ by rcases hfin2 k with rfl | rfl <;> simp
  exact (theorem2_cyclic_css_iff (by decide : 63 - 1 < 63) (by decide : 0 < 1) _ hcss).mp h126

/-- **Remark 7 (`[[126, 28]]` GB code)**: the `63 * 1 * 2 = 126`-qubit 1D-SC code with `m = 62`
and `L = 63` is a genuine CSS stabilizer code. -/
theorem gb126_isStabilizerGroup :
    let H := gbComponents 63 gb126_aVec gb126_bVec
    63 * 1 * 2 = 126 ∧
      IsStabilizerGroup (generatedGroup
        (fun i ↦ pauliOp (flatten2DMatrix (twoDimSCMatrixTB 62 0 63 1 H) i))) :=
  ⟨rfl, remark7_gb_isStabilizerGroup (by decide : 0 < 63) gb126_aVec gb126_bVec⟩

end GBCodes

end Papers.arxiv_2305_00137
