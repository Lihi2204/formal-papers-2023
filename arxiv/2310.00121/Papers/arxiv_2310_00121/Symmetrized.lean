module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Arseniev, Dmitry Guskov, Richik
   Sengupta, Jacob Biamonte, Igor Zacharov, "Tridiagonal matrix decomposition for Hamiltonian
   simulation on a quantum computer", arXiv:2310.00121, https://arxiv.org/abs/2310.00121, DOI:
   https://doi.org/10.1103/PhysRevA.109.052629. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00121.Tridiagonal
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Tactic.Ring

/-!
# Pauli Decomposition of the Symmetrized Matrix `H = [[0, B], [B†, 0]]`

This module formalizes Section 4 and the proof of Corollary 3
in Appendix A.3 of `arXiv:2310.00121`.

## Main definitions

- `symBlockEquiv`: the canonical equivalence `Bool × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1))`
  corresponding to splitting a `2^(n+1)`-dimensional register on its most significant bit.
- `symmetrizedMatrix`: the Hermitian block matrix `H = [[0, B], [B†, 0]]`
  (`\label{hamil}`, `main.tex:315-320`).
- `matrixE12`, `matrixE21`: the `2 × 2` shift matrices `E₁₂ = (X - XZ)/2` and
  `E₂₁ = (X + XZ)/2` (`main.tex:786-795`).
- `symmetrizedPauliSet`, `symmetrizedPauliUnion`: the commuting Pauli subsets
  `S_m = {X, Y}^ ∧ ⊗ {I, Z}^{⊗(n-m)} ⊗ {X, Y}^{⊗m}` and their
  union over `m = 0, …, n`.

## Main results

- `symmetrizedMatrix_isHermitian`, `symmetrizedMatrix_eq_fromBlocks`,
  `symmetrizedMatrix_reindex_eq_kronecker`: Hermiticity, block-matrix equivalence, and
  `H = E₁₂ ⊗ B + E₂₁ ⊗ B†`.
- `symmetrizedMatrix_reindex_pauli_expansion`, `symmetrizedMatrix_reindex_pauli_expansion_Y`:
  the explicit Pauli expansions `\label{eq:alpha_H}` and `\label{proof_H_terms}`.
- `pauliCoeff_symmetrizedMatrix_snoc`: exact `(n + 1)`-qubit Pauli coefficients of `H` in
  terms of `Re(β_{x, z}(B))` and `Im(β_{x, z}(B))`.
- `card_pauliSupport_symmetrizedMatrix_real`: exact term-count equality for real matrices `B`.
- `corollary_symmetrized_real_tridiagonal`: Corollary 3.
-/

public section

namespace Papers.arxiv_2310_00121

open Cslib Cslib.BitString Cslib.Quantum Finset Matrix
open scoped Kronecker

/-! ### Block splitting on the most significant bit -/

/-- Canonical equivalence `Bool × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1))` placing `(false, i)` in
the top block `0, …, 2^n - 1` and `(true, i)` in the bottom block `2^n, …, 2^(n+1) - 1`. -/
def symBlockEquiv (n : ℕ) : Bool × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
  (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl (Fin (2 ^ n)))).trans
    (finProdFinEquiv.trans (finCongr (by rw [pow_succ, mul_comm])))

/-- Sum-type equivalence `Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1))` for block matrices. -/
def symSumEquiv (n : ℕ) : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
  (@finSumFinEquiv (2 ^ n) (2 ^ n)).trans (finCongr (by rw [pow_succ, mul_two]))

theorem symBlockEquiv_apply_val (n : ℕ) (b : Bool) (i : Fin (2 ^ n)) :
    ((symBlockEquiv n (b, i) : Fin (2 ^ (n + 1))) : ℕ) = (i : ℕ) + b.toNat * 2 ^ n := by
  cases b <;> simp [symBlockEquiv, finProdFinEquiv, finTwoEquiv]

theorem binEncode_symBlockEquiv (n : ℕ) (b : Bool) (i : Fin (2 ^ n)) :
    binEncode (n + 1) (symBlockEquiv n (b, i)) = Fin.snoc (binEncode n i) b := by
  apply (BitString.equivFin (n + 1)).injective
  rw [equivFin_binEncode]
  ext
  rw [symBlockEquiv_apply_val, BitString.val_equivFin_succ, Fin.init_snoc, Fin.snoc_last,
    equivFin_binEncode]

/-- Kronecker factorization of `(n + 1)`-qubit Walsh matrices along the most significant bit:
`Ŵ(Fin.snoc x a, Fin.snoc z b) = singlePauli a b ⊗ₖ Ŵ(x, z)`. -/
theorem walshMatrix_snoc_reindex {n : ℕ} (x z : BitString n) (a b : Bool) :
    Matrix.reindex (symBlockEquiv n).symm (symBlockEquiv n).symm
      (walshMatrix (Fin.snoc x a) (Fin.snoc z b)) =
      singlePauli a b ⊗ₖ walshMatrix x z := by
  ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.kroneckerMap_apply, walshMatrix_apply, walshOp_apply_eq_prod,
    binEncode_symBlockEquiv, Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc]
  rw [mul_comm]

/-! ### The symmetrized Hermitian matrix `H = [[0, B], [B†, 0]]` -/

/-- The `2^(n+1) × 2^(n+1)` Hermitian block matrix `H = [[0, B], [B†, 0]]`
(`\label{hamil}`, `main.tex:315-320`). -/
noncomputable def symmetrizedMatrix {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  Matrix.reindex (symBlockEquiv n) (symBlockEquiv n)
    (Matrix.of fun p q : Bool × Fin (2 ^ n) ↦
      match p.1, q.1 with
      | false, true => B p.2 q.2
      | true, false => Bᴴ p.2 q.2
      | _, _ => 0)

/-- The `2 × 2` matrix `E₁₂ = [[0, 1], [0, 0]] = (X - X Z) / 2` (`main.tex:786-789`). -/
noncomputable def matrixE12 : Matrix Bool Bool ℂ :=
  ((2 : ℂ)⁻¹) • (pauliX - pauliX * pauliZ)

/-- The `2 × 2` matrix `E₂₁ = [[0, 0], [1, 0]] = (X + X Z) / 2` (`main.tex:790-793`). -/
noncomputable def matrixE21 : Matrix Bool Bool ℂ :=
  ((2 : ℂ)⁻¹) • (pauliX + pauliX * pauliZ)

theorem matrixE12_apply (r₁ r₂ : Bool) :
    matrixE12 r₁ r₂ = if r₁ = false ∧ r₂ = true then 1 else 0 := by
  cases r₁ <;> cases r₂ <;>
    simp [matrixE12, Matrix.mul_apply, pauliX_apply, pauliZ_apply]
  ring

theorem matrixE21_apply (r₁ r₂ : Bool) :
    matrixE21 r₁ r₂ = if r₁ = true ∧ r₂ = false then 1 else 0 := by
  cases r₁ <;> cases r₂ <;>
    simp [matrixE21, Matrix.mul_apply, pauliX_apply, pauliZ_apply]
  ring

theorem symmetrizedMatrix_isHermitian {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (symmetrizedMatrix B).IsHermitian := by
  rw [Matrix.IsHermitian, symmetrizedMatrix, Matrix.conjTranspose_reindex]
  congr 1
  ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
  cases r₁ <;> cases r₂ <;> simp [conjTranspose_apply]

/-- Block-matrix identification `H = Matrix.fromBlocks 0 B Bᴴ 0` under `symSumEquiv n`
(`\label{hamil}`, `main.tex:315-320`). -/
theorem symmetrizedMatrix_eq_fromBlocks {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    symmetrizedMatrix B =
      Matrix.reindex (symSumEquiv n) (symSumEquiv n) (Matrix.fromBlocks 0 B Bᴴ 0) := by
  apply (Matrix.reindex (symBlockEquiv n).symm (symBlockEquiv n).symm).injective
  ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
  have hval : ∀ (r : Bool) (i : Fin (2 ^ n)),
      (symSumEquiv n).symm (symBlockEquiv n (r, i)) =
        if r then Sum.inr i else Sum.inl i := by
    intro r i
    apply (symSumEquiv n).injective
    rw [Equiv.apply_symm_apply]
    ext
    cases r
    · simp [symSumEquiv, symBlockEquiv_apply_val]
    · simp [symSumEquiv, symBlockEquiv_apply_val]
  simp only [symmetrizedMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    hval]
  cases r₁ <;> cases r₂ <;> simp

/-- Kronecker representation `H = E₁₂ ⊗ B + E₂₁ ⊗ B†` (`main.tex:799`). -/
theorem symmetrizedMatrix_reindex_eq_kronecker {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix.reindex (symBlockEquiv n).symm (symBlockEquiv n).symm (symmetrizedMatrix B) =
      matrixE12 ⊗ₖ B + matrixE21 ⊗ₖ Bᴴ := by
  ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
  simp only [symmetrizedMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.of_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, matrixE12_apply,
    matrixE21_apply]
  cases r₁ <;> cases r₂ <;> simp

/-- Pauli expansion of `H` (`\label{eq:alpha_H}`, `main.tex:337`, `806`):
`H = (1 / 2^n) ∑_{x, z} (Re(β_{x, z}) X - i Im(β_{x, z}) X Z) ⊗ Ŵ(x, z)`. -/
theorem symmetrizedMatrix_reindex_pauli_expansion {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix.reindex (symBlockEquiv n).symm (symBlockEquiv n).symm (symmetrizedMatrix B) =
      ((2 ^ n : ℂ)⁻¹) •
        ∑ x : BitString n, ∑ z : BitString n,
          (((pauliCoeff B x z).re : ℂ) • pauliX -
            (Complex.I * ((pauliCoeff B x z).im : ℂ)) • (pauliX * pauliZ)) ⊗ₖ
              walshMatrix x z := by
  have hB := pauli_decomposition B
  have hBd : Bᴴ = ((2 ^ n : ℂ)⁻¹) •
      ∑ x : BitString n, ∑ z : BitString n,
        star (pauliCoeff B x z) • walshMatrix x z := by
    conv_lhs => rw [pauli_decomposition B]
    rw [conjTranspose_smul, conjTranspose_sum]
    have h2 : star ((2 ^ n : ℂ)⁻¹) = (2 ^ n : ℂ)⁻¹ := by
      simp
    rw [h2]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [conjTranspose_smul, (walshMatrix_isHermitian x z).eq]
  rw [symmetrizedMatrix_reindex_eq_kronecker]
  ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Matrix.sub_apply]
  have hB_ij := congr_fun (congr_fun hB i₁) i₂
  have hBd_ij := congr_fun (congr_fun hBd i₁) i₂
  rw [hB_ij, hBd_ij]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  have hinner :
      ∀ x : BitString n,
        (∑ z : BitString n, matrixE12 r₁ r₂ * ((2 ^ n : ℂ)⁻¹ *
            (pauliCoeff B x z * walshMatrix x z i₁ i₂))) +
        (∑ z : BitString n, matrixE21 r₁ r₂ * ((2 ^ n : ℂ)⁻¹ *
            (star (pauliCoeff B x z) * walshMatrix x z i₁ i₂))) =
        ∑ z : BitString n, (2 ^ n : ℂ)⁻¹ *
          ((((pauliCoeff B x z).re : ℂ) * pauliX r₁ r₂ -
            Complex.I * ((pauliCoeff B x z).im : ℂ) * (pauliX * pauliZ) r₁ r₂) *
            walshMatrix x z i₁ i₂) := by
    intro x
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    set c : ℂ := pauliCoeff B x z
    have hre : (c + star c) / 2 = (c.re : ℂ) := by
      rw [Complex.star_def, Complex.add_conj]
      push_cast
      ring
    have him : (c - star c) / 2 = Complex.I * (c.im : ℂ) := by
      rw [Complex.star_def, Complex.sub_conj]
      push_cast
      ring
    have h12 : matrixE12 r₁ r₂ = ((2 : ℂ)⁻¹) * (pauliX r₁ r₂ - (pauliX * pauliZ) r₁ r₂) := rfl
    have h21 : matrixE21 r₁ r₂ = ((2 : ℂ)⁻¹) * (pauliX r₁ r₂ + (pauliX * pauliZ) r₁ r₂) := rfl
    rw [h12, h21]
    calc
      (2 : ℂ)⁻¹ * (pauliX r₁ r₂ - (pauliX * pauliZ) r₁ r₂) *
          ((2 ^ n : ℂ)⁻¹ * (c * walshMatrix x z i₁ i₂)) +
        (2 : ℂ)⁻¹ * (pauliX r₁ r₂ + (pauliX * pauliZ) r₁ r₂) *
          ((2 ^ n : ℂ)⁻¹ * (star c * walshMatrix x z i₁ i₂))
        = (2 ^ n : ℂ)⁻¹ *
            ((((c + star c) / 2) * pauliX r₁ r₂ -
              ((c - star c) / 2) * (pauliX * pauliZ) r₁ r₂) *
              walshMatrix x z i₁ i₂) := by ring
      _ = (2 ^ n : ℂ)⁻¹ *
            (((c.re : ℂ) * pauliX r₁ r₂ -
              Complex.I * (c.im : ℂ) * (pauliX * pauliZ) r₁ r₂) *
              walshMatrix x z i₁ i₂) := by rw [hre, him]
  have hlhs :
      (∑ x : BitString n,
        ((∑ z : BitString n, matrixE12 r₁ r₂ * ((2 ^ n : ℂ)⁻¹ *
            (pauliCoeff B x z * walshMatrix x z i₁ i₂))) +
        (∑ z : BitString n, matrixE21 r₁ r₂ * ((2 ^ n : ℂ)⁻¹ *
            (star (pauliCoeff B x z) * walshMatrix x z i₁ i₂))))) =
      ∑ x : BitString n, ∑ z : BitString n, (2 ^ n : ℂ)⁻¹ *
        ((((pauliCoeff B x z).re : ℂ) * pauliX r₁ r₂ -
          Complex.I * ((pauliCoeff B x z).im : ℂ) * (pauliX * pauliZ) r₁ r₂) *
          walshMatrix x z i₁ i₂) :=
    Finset.sum_congr rfl fun x _ ↦ hinner x
  simpa [Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm, mul_comm] using hlhs

/-- Equivalent `X`/`Y` Pauli expansion of `H` (`\label{proof_H_terms}`, `main.tex:807`):
`H = (1 / 2^n) ∑_{x, z} (Re(β_{x, z}) X - Im(β_{x, z}) Y) ⊗ Ŵ(x, z)`. -/
theorem symmetrizedMatrix_reindex_pauli_expansion_Y {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix.reindex (symBlockEquiv n).symm (symBlockEquiv n).symm (symmetrizedMatrix B) =
      ((2 ^ n : ℂ)⁻¹) •
        ∑ x : BitString n, ∑ z : BitString n,
          (((pauliCoeff B x z).re : ℂ) • pauliX -
            ((pauliCoeff B x z).im : ℂ) • pauliY) ⊗ₖ walshMatrix x z := by
  rw [symmetrizedMatrix_reindex_pauli_expansion]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  congr 1
  rw [pauliY_eq_I_smul_pauliX_mul_pauliZ, smul_smul, mul_comm]

/-! ### Exact `(n + 1)`-qubit Pauli coefficients of `symmetrizedMatrix B` -/

/-- Exact formula for all `(n + 1)`-qubit Pauli coefficients of `H = [[0, B], [B†, 0]]`:
- leading bit `a = false` (`I` or `Z`): coefficient is `0`;
- `(a, b) = (true, false)` (leading `X`): coefficient is `2 * Re(β_{x, z}(B))`;
- `(a, b) = (true, true)` (leading `Y`): coefficient is `-2 * Im(β_{x, z}(B))`. -/
theorem pauliCoeff_symmetrizedMatrix_snoc {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (x z : BitString n) (a b : Bool) :
    pauliCoeff (symmetrizedMatrix B) (Fin.snoc x a) (Fin.snoc z b) =
      match a, b with
      | false, _ => 0
      | true, false => 2 * ((pauliCoeff B x z).re : ℂ)
      | true, true => -2 * ((pauliCoeff B x z).im : ℂ) := by
  let β : BitString (n + 1) → BitString (n + 1) → ℂ := fun x' z' ↦
    match x' (Fin.last n), z' (Fin.last n) with
    | false, _ => 0
    | true, false => 2 * ((pauliCoeff B (Fin.init x') (Fin.init z')).re : ℂ)
    | true, true => -2 * ((pauliCoeff B (Fin.init x') (Fin.init z')).im : ℂ)
  have hdecomp : symmetrizedMatrix B =
      ((2 ^ (n + 1) : ℂ)⁻¹) •
        ∑ x' : BitString (n + 1), ∑ z' : BitString (n + 1),
          β x' z' • walshMatrix x' z' := by
    apply (Matrix.reindex (symBlockEquiv n).symm (symBlockEquiv n).symm).injective
    rw [symmetrizedMatrix_reindex_pauli_expansion_Y]
    have hre_sum :
        Matrix.reindex (symBlockEquiv n).symm (symBlockEquiv n).symm
          (((2 ^ (n + 1) : ℂ)⁻¹) •
            ∑ x' : BitString (n + 1), ∑ z' : BitString (n + 1),
              β x' z' • walshMatrix x' z') =
        ((2 ^ (n + 1) : ℂ)⁻¹) •
          ∑ x' : BitString (n + 1), ∑ z' : BitString (n + 1),
            β x' z' •
              (singlePauli (x' (Fin.last n)) (z' (Fin.last n)) ⊗ₖ
                walshMatrix (Fin.init x') (Fin.init z')) := by
      ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.sum_apply, Equiv.symm_symm]
      congr 1
      refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun z' _ ↦ ?_
      congr 1
      have hsnoc := walshMatrix_snoc_reindex (Fin.init x') (Fin.init z')
        (x' (Fin.last n)) (z' (Fin.last n))
      rw [Fin.snoc_init_self, Fin.snoc_init_self] at hsnoc
      have hentry := congr_fun (congr_fun hsnoc (r₁, i₁)) (r₂, i₂)
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hentry
    rw [hre_sum]
    let eSnoc : BitString n × Bool ≃ BitString (n + 1) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun v ↦ (Fin.init v, v (Fin.last n))
        left_inv := fun ⟨v, b⟩ ↦ by ext <;> simp
        right_inv := fun v ↦ Fin.snoc_init_self v }
    rw [← Equiv.sum_comp eSnoc]
    simp_rw [← Equiv.sum_comp eSnoc, Fintype.sum_prod_type]
    have houter :
        ∀ x : BitString n,
          ∑ a : Bool, ∑ z : BitString n, ∑ b : Bool,
              β (eSnoc (x, a)) (eSnoc (z, b)) •
                (singlePauli ((eSnoc (x, a)) (Fin.last n)) ((eSnoc (z, b)) (Fin.last n)) ⊗ₖ
                  walshMatrix (Fin.init (eSnoc (x, a))) (Fin.init (eSnoc (z, b)))) =
            ∑ z : BitString n,
              (2 : ℂ) •
                ((((pauliCoeff B x z).re : ℂ) • pauliX -
                  ((pauliCoeff B x z).im : ℂ) • pauliY) ⊗ₖ walshMatrix x z) := by
      intro x
      rw [Fintype.sum_bool]
      have hfalse :
          ∑ z : BitString n, ∑ b : Bool,
              β (eSnoc (x, false)) (eSnoc (z, b)) •
                (singlePauli ((eSnoc (x, false)) (Fin.last n)) ((eSnoc (z, b)) (Fin.last n)) ⊗ₖ
                  walshMatrix (Fin.init (eSnoc (x, false))) (Fin.init (eSnoc (z, b)))) = 0 := by
        refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        have hβ0 : β (eSnoc (x, false)) (eSnoc (z, b)) = 0 := by
          simp [β, eSnoc]
        rw [hβ0, zero_smul]
      rw [hfalse, add_zero]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Fintype.sum_bool]
      ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
      simp only [eSnoc, Equiv.coe_fn_mk, Fin.snoc_last, Fin.init_snoc, β,
        singlePauli_true_true, singlePauli_true_false, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
      ring
    have hsum_eq :
        (∑ x : BitString n, ∑ a : Bool, ∑ z : BitString n, ∑ b : Bool,
            β (eSnoc (x, a)) (eSnoc (z, b)) •
              (singlePauli ((eSnoc (x, a)) (Fin.last n)) ((eSnoc (z, b)) (Fin.last n)) ⊗ₖ
                walshMatrix (Fin.init (eSnoc (x, a))) (Fin.init (eSnoc (z, b))))) =
        (2 : ℂ) • ∑ x : BitString n, ∑ z : BitString n,
            (((pauliCoeff B x z).re : ℂ) • pauliX -
              ((pauliCoeff B x z).im : ℂ) • pauliY) ⊗ₖ walshMatrix x z := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [houter x, Finset.smul_sum]
    have hcoeff : ((2 ^ (n + 1) : ℂ)⁻¹) * (2 : ℂ) = (2 ^ n : ℂ)⁻¹ := by
      rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), mul_one]
    rw [hsum_eq, smul_smul, hcoeff]
  have huniq := pauliCoeff_unique (symmetrizedMatrix B) β hdecomp (Fin.snoc x a) (Fin.snoc z b)
  rw [← huniq]
  simp [β]

/-! ### Commuting subsets `S_m` for the symmetrized matrix `H` and Corollary 3 -/

/-- The `(n + 1)`-qubit selector bit string with the most significant bit set to `true`
(leading `X` or `Y`) and lower `n` bits equal to `V_m^n`. -/
@[expose] def symSelectorBits (n m : ℕ) : BitString (n + 1) :=
  Fin.snoc (selectorBits n m) true

/-- Given `m` and `z ∈ 𝔹^n`, the unique Pauli string in `S_m` (`\label{eq:H_decomposition}`,
`main.tex:329`) obtained by prepending `X` (if `V_m^n · z` is even) or `Y` (if `V_m^n · z`
is odd) to `Ŵ(V_m^n, z)`, ensuring an even total number of `Y` operators. -/
noncomputable def symPauliHat (n m : ℕ) (z : BitString n) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  walshMatrix (symSelectorBits n m)
    (Fin.snoc z (decide (Odd (natDot (selectorBits n m) z))))

/-- The commuting subset `S_m = {X, Y}^ ∧ ⊗ {I, Z}^{⊗(n-m)} ⊗ {X, Y}^{⊗m}` of `(n + 1)`-qubit
Pauli strings (`\label{eq:H_decomposition}`, `main.tex:329`). -/
noncomputable def symmetrizedPauliSet (n m : ℕ) :
    Finset (Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ) := by
  classical
  exact Finset.univ.image (symPauliHat n m)

/-- The union `⋃_{m=0}^n S_m` of all `(n + 1)`-qubit Pauli strings for a symmetrized real
tridiagonal matrix (`\label{lemma_Hermitian}`, `main.tex:324-333`). -/
noncomputable def symmetrizedPauliUnion (n : ℕ) :
    Finset (Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ) := by
  classical
  exact (Finset.range (n + 1)).biUnion (symmetrizedPauliSet n)

theorem natDot_snoc {n : ℕ} (x z : BitString n) (a b : Bool) :
    natDot (Fin.snoc x a) (Fin.snoc z b) = natDot x z + (a && b).toNat := by
  rw [natDot_eq_sum_mul, natDot_eq_sum_mul, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  cases a <;> cases b <;> rfl

theorem even_numY_symPauliHat (n m : ℕ) (z : BitString n) :
    Even (numY (symSelectorBits n m)
      (Fin.snoc z (decide (Odd (natDot (selectorBits n m) z))))) := by
  rw [numY_eq_natDot, symSelectorBits, natDot_snoc, Bool.true_and]
  rcases Nat.even_or_odd (natDot (selectorBits n m) z) with he | ho
  · have hnot : ¬Odd (natDot (selectorBits n m) z) := Nat.not_odd_iff_even.mpr he
    simp [hnot, he]
  · simp only [ho, decide_true, Bool.toNat_true]
    exact Odd.add_odd ho odd_one

/-- Each set `S_m` in Corollary 3 is internally commuting (`main.tex:327-332`). -/
theorem pairwise_commute_symmetrizedPauliSet (n m : ℕ) :
    (symmetrizedPauliSet n m :
      Set (Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ)).Pairwise Commute := by
  classical
  intro P hP Q hQ _
  rw [Finset.mem_coe, symmetrizedPauliSet, Finset.mem_image] at hP hQ
  rcases hP with ⟨z₁, _, rfl⟩
  rcases hQ with ⟨z₂, _, rfl⟩
  apply walshMatrix_commute_of_numY_parity
  rw [Nat.even_iff.mp (even_numY_symPauliHat n m z₁),
    Nat.even_iff.mp (even_numY_symPauliHat n m z₂)]

theorem symPauliHat_injective (n m : ℕ) : Function.Injective (symPauliHat n m) := by
  intro z₁ z₂ heq
  have hz := (walshMatrix_inj heq).2
  ext j
  have hj := congr_fun hz j.castSucc
  simpa using hj

theorem card_symmetrizedPauliSet (n m : ℕ) : (symmetrizedPauliSet n m).card = 2 ^ n := by
  classical
  rw [symmetrizedPauliSet, Finset.card_image_of_injective _ (symPauliHat_injective n m),
    Finset.card_univ, BitString.card]

theorem disjoint_symmetrizedPauliSet {n m₁ m₂ : ℕ}
    (h₁ : m₁ ≤ n) (h₂ : m₂ ≤ n) (hne : m₁ ≠ m₂) :
    Disjoint (symmetrizedPauliSet n m₁) (symmetrizedPauliSet n m₂) := by
  classical
  rw [Finset.disjoint_left]
  intro P hP₁ hP₂
  rw [symmetrizedPauliSet, Finset.mem_image] at hP₁ hP₂
  rcases hP₁ with ⟨z₁, _, rfl⟩
  rcases hP₂ with ⟨z₂, _, heq⟩
  have hx := (walshMatrix_inj heq).1
  have hsel : selectorBits n m₂ = selectorBits n m₁ := by
    ext j
    have hj := congr_fun hx j.castSucc
    simpa [symSelectorBits] using hj
  exact hne (selectorBits_injective h₁ h₂ hsel.symm)

theorem card_symmetrizedPauliUnion (n : ℕ) :
    (symmetrizedPauliUnion n).card = (n + 1) * 2 ^ n := by
  classical
  rw [symmetrizedPauliUnion, Finset.card_biUnion]
  · simp [card_symmetrizedPauliSet]
  · intro m₁ hm₁ m₂ hm₂ hne
    exact disjoint_symmetrizedPauliSet
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₂)) hne

/-- Exact term-count equality for ANY real matrix `B ∈ ℝ^(2^n × 2^n)` (`main.tex:326`,
`812-820`): the number of nonzero Pauli terms in `H = [[0, B], [B^T, 0]]` equals the number
of nonzero Pauli terms in `B`. -/
theorem card_pauliSupport_symmetrizedMatrix_real {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) :
    (pauliSupport (symmetrizedMatrix (B.map Complex.ofReal))).card =
      (pauliSupport (B.map Complex.ofReal)).card := by
  classical
  rw [card_pauliSupport_eq_card_filter, card_pauliSupport_eq_card_filter]
  symm
  let f : BitString n × BitString n → BitString (n + 1) × BitString (n + 1) :=
    fun p ↦ (Fin.snoc p.1 true, Fin.snoc p.2 (decide (Odd (natDot p.1 p.2))))
  refine Finset.card_bij (fun p _ ↦ f p) ?_ ?_ ?_
  · rintro ⟨x, z⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    dsimp only [f]
    rw [pauliCoeff_symmetrizedMatrix_snoc]
    rcases Nat.even_or_odd (natDot x z) with he | ho
    · have hnot : ¬Odd (natDot x z) := Nat.not_odd_iff_even.mpr he
      simp only [hnot, decide_false]
      have him := pauliCoeff_real_im_eq_zero_of_even B he
      intro h0
      apply hp
      have hre : (pauliCoeff (B.map Complex.ofReal) x z).re = 0 := by
        have hre0 := congr_arg Complex.re h0
        simpa using hre0
      exact Complex.ext hre him
    · simp only [ho, decide_true]
      have hre := pauliCoeff_real_re_eq_zero_of_odd B ho
      intro h0
      apply hp
      have him : (pauliCoeff (B.map Complex.ofReal) x z).im = 0 := by
        have hre0 := congr_arg Complex.re h0
        simpa using hre0
      exact Complex.ext hre him
  · rintro ⟨x₁, z₁⟩ _ ⟨x₂, z₂⟩ _ heq
    have h1 := congr_arg Prod.fst heq
    have h2 := congr_arg Prod.snd heq
    apply Prod.ext
    · ext j; simpa [f] using congr_fun h1 j.castSucc
    · ext j; simpa [f] using congr_fun h2 j.castSucc
  · rintro ⟨x', z'⟩ hp'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp'
    set x : BitString n := Fin.init x'
    set z : BitString n := Fin.init z'
    set a : Bool := x' (Fin.last n)
    set b : Bool := z' (Fin.last n)
    have hx' : x' = Fin.snoc x a := (Fin.snoc_init_self x').symm
    have hz' : z' = Fin.snoc z b := (Fin.snoc_init_self z').symm
    rw [hx', hz', pauliCoeff_symmetrizedMatrix_snoc] at hp'
    cases ha : a
    · rw [ha] at hp'
      exact (hp' rfl).elim
    · rw [ha] at hp'
      cases hb : b
      · rw [hb] at hp'
        have hre_ne : (pauliCoeff (B.map Complex.ofReal) x z).re ≠ 0 := by
          intro h0
          apply hp'
          simp [h0]
        have heven : Even (natDot x z) := by
          rcases Nat.even_or_odd (natDot x z) with he | ho
          · exact he
          · exact (hre_ne (pauliCoeff_real_re_eq_zero_of_odd B ho)).elim
        refine ⟨(x, z), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro h0
          exact hre_ne (by simp [h0])
        · have hnot : ¬Odd (natDot x z) := Nat.not_odd_iff_even.mpr heven
          simp [f, hx', hz', ha, hb, hnot]
      · rw [hb] at hp'
        have him_ne : (pauliCoeff (B.map Complex.ofReal) x z).im ≠ 0 := by
          intro h0
          apply hp'
          simp [h0]
        have hodd : Odd (natDot x z) := by
          rcases Nat.even_or_odd (natDot x z) with he | ho
          · exact (him_ne (pauliCoeff_real_im_eq_zero_of_even B he)).elim
          · exact ho
        refine ⟨(x, z), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro h0
          exact him_ne (by simp [h0])
        · simp [f, hx', hz', ha, hb, hodd]

/-- **Corollary 3** (`\label{lemma_Hermitian}`,
`main.tex:324-333`):
for a real tridiagonal matrix `B ∈ ℝ^(2^n × 2^n)` and its symmetrized matrix
`H = [[0, B], [B^T, 0]] ∈ ℂ^(2^(n+1) × 2^(n+1))`:
1. the number of nonzero Pauli terms in `H` equals the number of nonzero Pauli terms in `B`,
   and is bounded above by `(n + 1) * 2^n`;
2. every Pauli string with nonzero coefficient in `H` lies in `⋃_{m=0}^n S_m`
   (`symmetrizedPauliUnion n`);
3. the `n + 1` subsets `S_0, …, S_n` are pairwise disjoint, each is internally commuting,
   each has cardinality `2^n`, and their union has cardinality `(n + 1) * 2^n`. -/
theorem corollary_symmetrized_real_tridiagonal {n : ℕ}
    {B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ} (hB : IsTridiagonal B) :
    let H := symmetrizedMatrix (B.map Complex.ofReal)
    (pauliSupport H).card = (pauliSupport (B.map Complex.ofReal)).card ∧
      (pauliSupport H).card ≤ (n + 1) * 2 ^ n ∧
      pauliSupport H ⊆ symmetrizedPauliUnion n ∧
      (∀ m ≤ n, (symmetrizedPauliSet n m).card = 2 ^ n ∧
        (symmetrizedPauliSet n m :
          Set (Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ)).Pairwise Commute) ∧
      (∀ m₁ ≤ n, ∀ m₂ ≤ n, m₁ ≠ m₂ →
        Disjoint (symmetrizedPauliSet n m₁) (symmetrizedPauliSet n m₂)) ∧
      (symmetrizedPauliUnion n).card = (n + 1) * 2 ^ n := by
  intro H
  have hcard_eq : (pauliSupport H).card = (pauliSupport (B.map Complex.ofReal)).card :=
    card_pauliSupport_symmetrizedMatrix_real B
  have hB_thm := theorem_decomposition_arbitrary_tridiagonal hB.map_ofReal
  have hsub : pauliSupport H ⊆ symmetrizedPauliUnion n := by
    classical
    intro P hP
    rw [mem_pauliSupport_iff] at hP
    rcases hP with ⟨x', z', hne, rfl⟩
    set x : BitString n := Fin.init x'
    set z : BitString n := Fin.init z'
    set a : Bool := x' (Fin.last n)
    set b : Bool := z' (Fin.last n)
    have hx' : x' = Fin.snoc x a := (Fin.snoc_init_self x').symm
    have hz' : z' = Fin.snoc z b := (Fin.snoc_init_self z').symm
    rw [hx', hz'] at hne ⊢
    rw [pauliCoeff_symmetrizedMatrix_snoc] at hne
    cases ha : a
    · rw [ha] at hne; exact (hne rfl).elim
    · rw [ha] at hne
      have hBne : pauliCoeff (B.map Complex.ofReal) x z ≠ 0 := by
        intro h0
        cases hb : b <;> rw [hb] at hne <;> simp [h0] at hne
      obtain ⟨m, hmn, hsel⟩ :=
        exists_selectorBits_of_tridiag_pauliCoeff_ne_zero hB.map_ofReal hBne
      have hb_eq : b = decide (Odd (natDot (selectorBits n m) z)) := by
        rw [← hsel]
        cases hb : b
        · rw [hb] at hne
          have hre_ne : (pauliCoeff (B.map Complex.ofReal) x z).re ≠ 0 := by
            intro h0; apply hne; simp [h0]
          have hnot : ¬Odd (natDot x z) := fun ho ↦
            hre_ne (pauliCoeff_real_re_eq_zero_of_odd B ho)
          simp [hnot]
        · rw [hb] at hne
          have him_ne : (pauliCoeff (B.map Complex.ofReal) x z).im ≠ 0 := by
            intro h0; apply hne; simp [h0]
          have hodd : Odd (natDot x z) := by
            rcases Nat.even_or_odd (natDot x z) with he | ho
            · exact (him_ne (pauliCoeff_real_im_eq_zero_of_even B he)).elim
            · exact ho
          simp [hodd]
      rw [symmetrizedPauliUnion, Finset.mem_biUnion]
      refine ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hmn), ?_⟩
      rw [symmetrizedPauliSet, Finset.mem_image]
      refine ⟨z, Finset.mem_univ z, ?_⟩
      rw [symPauliHat, symSelectorBits, ← hb_eq, ← hsel]
  refine ⟨hcard_eq, by rw [hcard_eq]; exact hB_thm.2.2.2.1, hsub,
    fun m _ ↦ ⟨card_symmetrizedPauliSet n m, pairwise_commute_symmetrizedPauliSet n m⟩,
    fun m₁ h₁ m₂ h₂ hne ↦ disjoint_symmetrizedPauliSet h₁ h₂ hne,
    card_symmetrizedPauliUnion n⟩

end Papers.arxiv_2310_00121
