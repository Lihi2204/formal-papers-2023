module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Jesús Calderón Martín, Amir
   Fernández Ouaridi, Ivan Kaygorodov, "Non-degenerate evolution algebras", arXiv:2303.00862,
   https://arxiv.org/abs/2303.00862, DOI: https://doi.org/10.1016/j.jpaa.2023.107594. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_00862/README.md.
-/

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2303_00862.Basic
public import Papers.arxiv_2303_00862.RankOneModels

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Automorphism Groups of the Canonical Rank-One Models `E_n` and `I_n`

Formalization of the matrix descriptions of the automorphism groups `Aut(E_n)` and `Aut(I_n)`
(including the `2 × 2` specializations `Aut(E₂)` and `Aut(I₂)`) from Calderón Martín, Fernández
Ouaridi, and Kaygorodov, *Non-degenerate evolution algebras* (`arXiv:2303.00862v1`), proved under
standard Lean axioms.

## Main declarations

- **Automorphism matrices**: `autMatrix`, `autMatrix_def`, `autMatrix_apply`,
  `autMatrix_eq_toMatrix`
- **Automorphism group of `E_n`**: `IsEAlgAutMatrix`, `isEAlgAutMatrix_def`, `isEAlgAutMatrix_iff`,
  `isEAlgAutMatrix_autMatrix`, `exists_aut_matEAlg_of_isEAlgAutMatrix`, `isEAlgAutMatrix_two_iff`
- **Automorphism group of `I_n`**: `IsIAlgAutMatrix`, `isIAlgAutMatrix_def`, `isIAlgAutMatrix_iff`,
  `isIAlgAutMatrix_autMatrix`, `exists_aut_matIAlg_of_isIAlgAutMatrix`, `isIAlgAutMatrix_two_iff`

## Source correspondence

- `main.tex` (`arXiv:2303.00862v1`):
  - `\label{th20}` (lines 692–717): `IsEAlgAutMatrix`, `isEAlgAutMatrix_autMatrix`,
    `exists_aut_matEAlg_of_isEAlgAutMatrix`.
  - `\label{th21}` (lines 719–755): `IsIAlgAutMatrix`, `isIAlgAutMatrix_autMatrix`,
    `exists_aut_matIAlg_of_isIAlgAutMatrix`.
  - Remark on `Aut(E₂)` and `Aut(I₂)` (lines 932–946): `isEAlgAutMatrix_two_iff`,
    `isIAlgAutMatrix_two_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_00862

private theorem cancel_iRoot_mul_aut {R : Type*} [CommRing R] {iRoot u v : R}
    (hi : iRoot ^ 2 = -1) (h : iRoot * u = iRoot * v) : u = v := by
  calc u = -((iRoot ^ 2) * u) := by rw [hi]; ring
    _ = -(iRoot * (iRoot * v)) := by rw [← h]; ring
    _ = -((iRoot ^ 2) * v) := by ring
    _ = v := by rw [hi]; ring

private theorem sum_fin_eq_add_two_aut {R : Type*} [AddCommMonoid R] {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → R) (hrest : ∀ r : Fin n, 2 ≤ r.val → f r = 0) :
    ∑ r : Fin n, f r = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  have he01 : e0 ≠ e1 := fun h ↦ by have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he01.symm, Finset.mem_univ e1⟩)]
  have hz : ∑ r ∈ (Finset.univ.erase e0).erase e1, f r = 0 := Finset.sum_eq_zero fun r hr ↦ by
    have hr1 : r.val ≠ 1 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
    have hr0 : r.val ≠ 0 := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Fin.ext h)
    exact hrest r (by omega)
  rw [hz, add_zero]

/-! ### Automorphism groups of `E_n` and `I_n` -/

section Automorphisms

/-- Matrix of an automorphism `φ : colOfMatrix M ≃ₙₐ[F] colOfMatrix M` in the standard natural
basis `colStdBasis M`, whose `j`-th column stores the coordinates of `φ (colStdBasis M j)`. -/
noncomputable def autMatrix {ι F : Type*} [Fintype ι] [CommRing F]
    {M : Matrix ι ι F} (φ : colOfMatrix M ≃ₙₐ[F] colOfMatrix M) : Matrix ι ι F :=
  (colStdBasis M).toMatrix ((colStdBasis M).map (NonAssocAlgebra.toLinearEquiv φ))

theorem autMatrix_def {ι F : Type*} [Fintype ι] [CommRing F]
    {M : Matrix ι ι F} (φ : colOfMatrix M ≃ₙₐ[F] colOfMatrix M) :
    autMatrix φ =
      (colStdBasis M).toMatrix ((colStdBasis M).map (NonAssocAlgebra.toLinearEquiv φ)) := (rfl)

@[simp, grind =] theorem autMatrix_apply {ι F : Type*} [Fintype ι] [CommRing F]
    {M : Matrix ι ι F} (φ : colOfMatrix M ≃ₙₐ[F] colOfMatrix M) (i j : ι) :
    autMatrix φ i j = φ (colStdBasis M j) i := by
  simp [autMatrix_def, Module.Basis.toMatrix_apply]

theorem autMatrix_eq_toMatrix {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F]
    {M : Matrix ι ι F} (φ : colOfMatrix M ≃ₙₐ[F] colOfMatrix M) :
    autMatrix φ = LinearMap.toMatrix (colStdBasis M) (colStdBasis M)
        (NonAssocAlgebra.toLinearEquiv φ).toLinearMap := by
  ext i j; simp [LinearMap.toMatrix_apply]

private theorem autMatrix_injective {ι F : Type*} [Fintype ι] [CommRing F]
    {M : Matrix ι ι F} : Function.Injective (autMatrix (ι := ι) (F := F) (M := M)) := by
  classical
  intro φ ψ h
  have hlin : (NonAssocAlgebra.toLinearEquiv φ).toLinearMap =
      (NonAssocAlgebra.toLinearEquiv ψ).toLinearMap :=
    (LinearMap.toMatrix (colStdBasis M) (colStdBasis M)).injective
      (by rwa [← autMatrix_eq_toMatrix, ← autMatrix_eq_toMatrix])
  ext x; funext k; exact congrFun (LinearMap.congr_fun hlin x) k

private theorem autMatrix_isUnit {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F]
    {M : Matrix ι ι F} (φ : colOfMatrix M ≃ₙₐ[F] colOfMatrix M) : IsUnit (autMatrix φ) := by
  have hmul (ψ χ : colOfMatrix M ≃ₙₐ[F] colOfMatrix M) (h : ∀ x, ψ (χ x) = x) :
      autMatrix ψ * autMatrix χ = 1 := by
    rw [autMatrix_eq_toMatrix, autMatrix_eq_toMatrix, ← LinearMap.toMatrix_comp]
    have hc : (NonAssocAlgebra.toLinearEquiv ψ).toLinearMap.comp
        (NonAssocAlgebra.toLinearEquiv χ).toLinearMap = LinearMap.id := by ext x; exact h x
    rw [hc, LinearMap.toMatrix_id]
  exact ⟨⟨autMatrix φ, autMatrix φ.symm, hmul φ φ.symm φ.apply_symm_apply,
    hmul φ.symm φ φ.symm_apply_apply⟩, rfl⟩

private theorem autMatrix_mul_structure {ι F : Type*} [Fintype ι] [CommRing F]
    {M : Matrix ι ι F} (φ : colOfMatrix M ≃ₙₐ[F] colOfMatrix M) :
    autMatrix φ * M = M * hadamardSq (autMatrix φ) := by
  classical
  let b := colStdBasis M; let b' := b.map (NonAssocAlgebra.toLinearEquiv φ)
  have hb' : colStructureMatrix b' = M := by
    ext k j; rw [colStructureMatrix_apply]
    simp only [b', Module.Basis.map_repr, LinearEquiv.trans_apply, Module.Basis.map_apply,
      NonAssocAlgebra.toLinearEquiv_apply, ← map_mul φ, NonAssocAlgebra.toLinearEquiv_symm_apply,
      φ.symm_apply_apply]; rw [← colStructureMatrix_apply, colStructureMatrix_stdBasis]
  simpa [autMatrix_def, b, b', hb', colStructureMatrix_stdBasis] using
    toMatrix_mul_colStructureMatrix b b' (isNaturalBasis_colStdBasis M)

private theorem autMatrix_ortho_cols {ι F : Type*} [Fintype ι] [CommRing F]
    {M : Matrix ι ι F} (φ : colOfMatrix M ≃ₙₐ[F] colOfMatrix M) {i j : ι} (hij : i ≠ j)
    (k : ι) : ∑ r : ι, M k r * (autMatrix φ r i * autMatrix φ r j) = 0 := by
  have h0 : φ (colStdBasis M i) * φ (colStdBasis M j) = 0 := by
    rw [← map_mul φ, isNaturalBasis_colStdBasis M i j hij, map_zero]
  have hk := congrFun h0 k; rw [colOfMatrix_mul_apply, colOfMatrix_zero_apply] at hk
  simpa only [autMatrix_apply] using hk

private theorem existsUnique_aut_colOfMatrix_of_matrix {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing F] {M V : Matrix ι ι F} (hunit : IsUnit V) (hmul : V * M = M * hadamardSq V)
    (hortho : ∀ i j : ι, i ≠ j → ∀ k : ι, ∑ r : ι, M k r * (V r i * V r j) = 0) :
    ∃! φ : colOfMatrix M ≃ₙₐ[F] colOfMatrix M, autMatrix φ = V := by
  let b := colStdBasis M; let uV : (Matrix ι ι F)ˣ := hunit.unit
  let eL : colOfMatrix M ≃ₗ[F] colOfMatrix M := Matrix.toLinOfInv b b uV.mul_inv uV.inv_mul
  have htoMat : LinearMap.toMatrix b b eL.toLinearMap = V := by
    rw [show eL.toLinearMap = Matrix.toLin b b V from rfl, LinearMap.toMatrix_toLin]
  have heL_basis (j r : ι) : eL (b j) r = V r j := by
    simpa [LinearMap.toMatrix_apply, b] using congrArg (fun N ↦ N r j) htoMat
  have hbasis_mul (i j : ι) : eL (b i * b j) = eL (b i) * eL (b j) := by
    by_cases hij : i = j
    · subst hij; funext k
      have hlhs : eL (b i * b i) k = (V * M) k i := by
        have hsum : b i * b i = ∑ r : ι, M r i • b r := by
          simpa [b] using mul_self_eq_sum_colStructureMatrix (colStdBasis M) i
        rw [hsum, map_sum, colOfMatrix_sum_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [map_smul, colOfMatrix_smul_apply, heL_basis r k]; ring
      have hrhs : (eL (b i) * eL (b i)) k = (M * hadamardSq V) k i := by
        rw [colOfMatrix_mul_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [heL_basis i r, hadamardSq_apply, sq]
      rw [hlhs, hrhs, hmul]
    · rw [isNaturalBasis_colStdBasis M i j hij, map_zero]
      funext k; rw [colOfMatrix_zero_apply, colOfMatrix_mul_apply]
      simpa [heL_basis] using (hortho i j hij k).symm
  have hmap_mul (x y : colOfMatrix M) : eL (x * y) = eL x * eL y := by
    rw [colOfMatrix_mul_eq_sum_basis x y, map_sum]
    conv_rhs => rw [((colStdBasis M).sum_repr x).symm, ((colStdBasis M).sum_repr y).symm]
    rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hbasis_mul i j]
  let φ : colOfMatrix M ≃ₙₐ[F] colOfMatrix M := { eL with map_mul' := hmap_mul }
  have hφ : autMatrix φ = V := (autMatrix_eq_toMatrix φ).trans htoMat
  exact ⟨φ, hφ, fun ψ hψ ↦ autMatrix_injective (hψ.trans hφ.symm)⟩
/-- Matrix predicate characterizing automorphisms of `matEAlg F n`: the `0`-th diagonal entry is
`1`, all remaining entries in row `0` and column `0` vanish, and `Mᵀ * M = 1`. -/
def IsEAlgAutMatrix (F : Type*) [Semiring F] (n : ℕ) (M : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i : Fin n, i.val = 0 →
    M i i = 1 ∧ (∀ j : Fin n, j ≠ i → M i j = 0) ∧ (∀ k : Fin n, k ≠ i → M k i = 0)) ∧
    M.transpose * M = 1

theorem isEAlgAutMatrix_def (F : Type*) [Semiring F] (n : ℕ) (M : Matrix (Fin n) (Fin n) F) :
    IsEAlgAutMatrix F n M =
      ((∀ i : Fin n, i.val = 0 →
        M i i = 1 ∧ (∀ j : Fin n, j ≠ i → M i j = 0) ∧ (∀ k : Fin n, k ≠ i → M k i = 0)) ∧
        M.transpose * M = 1) := (rfl)

@[simp, grind =] theorem isEAlgAutMatrix_iff {F : Type*} [Semiring F] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) F} :
    IsEAlgAutMatrix F n M ↔
      (∀ i : Fin n, i.val = 0 →
        M i i = 1 ∧ (∀ j : Fin n, j ≠ i → M i j = 0) ∧ (∀ k : Fin n, k ≠ i → M k i = 0)) ∧
        M.transpose * M = 1 := (Iff.rfl)

private theorem sum_mul_eAlgMatrix {F : Type*} [Semiring F] {n : ℕ} (hn : 0 < n)
    (N : Matrix (Fin n) (Fin n) F) (k j : Fin n) :
    ∑ r : Fin n, N k r * eAlgMatrix F n r j = N k ⟨0, hn⟩ := by
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp [eAlgMatrix_apply]
  · intro r _ hr; simp [eAlgMatrix_apply, show r.val ≠ 0 from fun h ↦ hr (Fin.ext h)]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Every automorphism of `matEAlg F n` over a field `F` has matrix satisfying
`IsEAlgAutMatrix F n`. -/
theorem isEAlgAutMatrix_autMatrix {F : Type*} [Field F] {n : ℕ}
    (φ : matEAlg F n ≃ₙₐ[F] matEAlg F n) : IsEAlgAutMatrix F n (autMatrix φ) := by
  let V := autMatrix φ; have hunit : IsUnit V := autMatrix_isUnit φ
  have hmul : V * eAlgMatrix F n = eAlgMatrix F n * hadamardSq V := autMatrix_mul_structure φ
  by_cases hn : 0 < n
  · let i0 : Fin n := ⟨0, hn⟩
    have hmul_entry (k j : Fin n) :
        V k i0 = (if k.val = 0 then 1 else 0) * ∑ r : Fin n, (V r j) ^ 2 := by
      have h := congrArg (fun N ↦ N k j) hmul
      rw [Matrix.mul_apply, Matrix.mul_apply, sum_mul_eAlgMatrix hn] at h
      have hrhs : ∑ r : Fin n, eAlgMatrix F n k r * hadamardSq V r j =
          (if k.val = 0 then 1 else 0) * ∑ r : Fin n, (V r j) ^ 2 := by
        by_cases hk0 : k.val = 0 <;> simp [eAlgMatrix_apply, hadamardSq_apply, hk0]
      exact hrhs ▸ h
    have hcol0 (k : Fin n) (hk : k ≠ i0) : V k i0 = 0 := by
      simpa [show k.val ≠ 0 from fun h ↦ hk (Fin.ext h)] using hmul_entry k i0
    have hV00_nz : V i0 i0 ≠ 0 := fun h0 ↦ by
      have hall (k : Fin n) : V k i0 = 0 := if hk : k = i0 then hk ▸ h0 else hcol0 k hk
      exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det V).mp hunit))
        (Matrix.det_eq_zero_of_column_eq_zero i0 hall)
    have hsum0 : ∑ r : Fin n, (V r i0) ^ 2 = (V i0 i0) ^ 2 := by
      rw [Finset.sum_eq_single i0]
      · intro r _ hri0; rw [hcol0 r hri0, sq, mul_zero]
      · intro hi0; exact (hi0 (Finset.mem_univ i0)).elim
    have hV00_sq : V i0 i0 = (V i0 i0) ^ 2 := by
      have h := hmul_entry i0 i0; simp only [i0, ↓reduceIte, one_mul] at h; exact h.trans hsum0
    have hV00 : V i0 i0 = 1 := mul_left_cancel₀ hV00_nz (by linear_combination -hV00_sq)
    have hortho (p q : Fin n) (hpq : p ≠ q) : (V.transpose * V) p q = 0 := by
      have h := autMatrix_ortho_cols φ hpq i0; rw [Matrix.mul_apply]
      simpa only [i0, eAlgMatrix_apply, ↓reduceIte, one_mul, Matrix.transpose_apply, V,
        autMatrix_apply] using h
    have hdiag (j : Fin n) : (V.transpose * V) j j = 1 := by
      have h := hmul_entry i0 j; simp only [i0, ↓reduceIte, one_mul] at h; rw [Matrix.mul_apply]
      exact (Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.transpose_apply, sq]).trans
        (h.symm.trans hV00)
    have hVtV : V.transpose * V = 1 := by
      ext p q; by_cases hpq : p = q
      · subst hpq; simp [hdiag p]
      · simp [hortho p q hpq, hpq]
    have hrow0 (j : Fin n) (hj : j ≠ i0) : V i0 j = 0 := by
      have h := hortho i0 j hj.symm; rw [Matrix.mul_apply, Finset.sum_eq_single i0] at h
      · simpa [Matrix.transpose_apply, hV00] using h
      · intro r _ hri0; simp [Matrix.transpose_apply, hcol0 r hri0]
      · intro hi0; exact (hi0 (Finset.mem_univ i0)).elim
    exact ⟨fun i hi ↦ by have hi_eq : i = i0 := Fin.ext hi; subst hi_eq; exact ⟨hV00, hrow0, hcol0⟩,
      hVtV⟩
  · refine ⟨fun i _ ↦ Fin.elim0 (Fin.cast (Nat.eq_zero_of_not_pos hn) i), ?_⟩
    ext i; exact Fin.elim0 (Fin.cast (Nat.eq_zero_of_not_pos hn) i)

/-- Every matrix `M` satisfying `IsEAlgAutMatrix F n M` is the matrix of a unique automorphism of
`matEAlg F n`. -/
theorem exists_aut_matEAlg_of_isEAlgAutMatrix {F : Type*} [Field F] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) F} (hM : IsEAlgAutMatrix F n M) :
    ∃! φ : matEAlg F n ≃ₙₐ[F] matEAlg F n, autMatrix φ = M := by
  rcases hM with ⟨h0, hMtM⟩
  have hunit : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : M.det * M.det = 1 := by
      calc M.det * M.det = M.transpose.det * M.det := by rw [Matrix.det_transpose]
        _ = (M.transpose * M).det := (Matrix.det_mul _ _).symm
        _ = 1 := by rw [hMtM, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0' ↦ zero_ne_one (by rw [← hdet, h0', zero_mul])
  refine existsUnique_aut_colOfMatrix_of_matrix hunit ?_ ?_
  · ext k j
    by_cases hn : 0 < n
    · rw [Matrix.mul_apply, Matrix.mul_apply, sum_mul_eAlgMatrix hn]
      let i0 : Fin n := ⟨0, hn⟩; rcases h0 i0 rfl with ⟨hM00, _, hcol0⟩
      have hdiag : ∑ r : Fin n, (M r j) ^ 2 = 1 := by
        simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congrArg (fun N ↦ N j j) hMtM
      by_cases hk : k.val = 0
      · have hk_eq : k = i0 := Fin.ext hk; subst hk_eq
        simp [i0, eAlgMatrix_apply, hadamardSq_apply, hdiag, hM00]
      · have hcol : M k ⟨0, hn⟩ = 0 := hcol0 k (fun h ↦ hk (congrArg Fin.val h))
        simp [eAlgMatrix_apply, hk, hcol]
    · exact Fin.elim0 (Fin.cast (Nat.eq_zero_of_not_pos hn) k)
  · intro p q hpq k
    by_cases hk : k.val = 0
    · have h := congrArg (fun N ↦ N p q) hMtM; rw [Matrix.mul_apply, Matrix.one_apply_ne hpq] at h
      simpa [eAlgMatrix_apply, hk, Matrix.transpose_apply] using h
    · simp [eAlgMatrix_apply, hk]

/-- Matrix predicate characterizing automorphisms of `matIAlg F n iRoot` (`2 ≤ n`). -/
def IsIAlgAutMatrix (F : Type*) [Ring F] (n : ℕ) (iRoot : F) (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) F) : Prop :=
  let e0 : Fin n := ⟨0, by omega⟩; let e1 : Fin n := ⟨1, by omega⟩
  M e1 e0 = iRoot * M e0 e0 - iRoot ∧ M e1 e1 = iRoot * M e0 e1 + 1 ∧
    (∀ k : Fin n, 2 ≤ k.val → M k e1 = iRoot * M k e0) ∧ M e0 e0 + iRoot * M e0 e1 ≠ 0 ∧
    M.transpose * M = (M e0 e0 + iRoot * M e0 e1) • (1 : Matrix (Fin n) (Fin n) F)

theorem isIAlgAutMatrix_def (F : Type*) [Ring F] (n : ℕ) (iRoot : F) (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) F) :
    IsIAlgAutMatrix F n iRoot hn M =
      (M ⟨1, by omega⟩ ⟨0, by omega⟩ = iRoot * M ⟨0, by omega⟩ ⟨0, by omega⟩ - iRoot ∧
        M ⟨1, by omega⟩ ⟨1, by omega⟩ = iRoot * M ⟨0, by omega⟩ ⟨1, by omega⟩ + 1 ∧
        (∀ k : Fin n, 2 ≤ k.val → M k ⟨1, by omega⟩ = iRoot * M k ⟨0, by omega⟩) ∧
        M ⟨0, by omega⟩ ⟨0, by omega⟩ + iRoot * M ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 ∧
        M.transpose * M = (M ⟨0, by omega⟩ ⟨0, by omega⟩ + iRoot * M ⟨0, by omega⟩ ⟨1, by omega⟩) •
          (1 : Matrix (Fin n) (Fin n) F)) := (rfl)

@[simp, grind =] theorem isIAlgAutMatrix_iff {F : Type*} [Ring F] {n : ℕ} {iRoot : F}
    {hn : 2 ≤ n} {M : Matrix (Fin n) (Fin n) F} :
    IsIAlgAutMatrix F n iRoot hn M ↔
      M ⟨1, by omega⟩ ⟨0, by omega⟩ = iRoot * M ⟨0, by omega⟩ ⟨0, by omega⟩ - iRoot ∧
        M ⟨1, by omega⟩ ⟨1, by omega⟩ = iRoot * M ⟨0, by omega⟩ ⟨1, by omega⟩ + 1 ∧
        (∀ k : Fin n, 2 ≤ k.val → M k ⟨1, by omega⟩ = iRoot * M k ⟨0, by omega⟩) ∧
        M ⟨0, by omega⟩ ⟨0, by omega⟩ + iRoot * M ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 ∧
        M.transpose * M = (M ⟨0, by omega⟩ ⟨0, by omega⟩ + iRoot * M ⟨0, by omega⟩ ⟨1, by omega⟩) •
          (1 : Matrix (Fin n) (Fin n) F) := (Iff.rfl)

private theorem sum_mul_iAlgMatrix {F : Type*} [CommRing F] {n : ℕ} (hn : 2 ≤ n) (iRoot : F)
    (N : Matrix (Fin n) (Fin n) F) (k j : Fin n) :
    ∑ r : Fin n, N k r * iAlgMatrix F n iRoot r j =
      N k ⟨0, by omega⟩ + iRoot * N k ⟨1, by omega⟩ := by
  rw [sum_fin_eq_add_two_aut hn _ fun r hr ↦ by
    simp [iAlgMatrix_apply, show r.val ≠ 0 by omega, show r.val ≠ 1 by omega]]
  simp only [iAlgMatrix_apply, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]; ring

/-- Every automorphism of `matIAlg F n iRoot` (`2 ≤ n`, `iRoot² = -1`) over a field `F` has matrix
satisfying `IsIAlgAutMatrix F n iRoot hn`. -/
theorem isIAlgAutMatrix_autMatrix {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    {iRoot : F} (hi : iRoot ^ 2 = -1) (φ : matIAlg F n iRoot ≃ₙₐ[F] matIAlg F n iRoot) :
    IsIAlgAutMatrix F n iRoot hn (autMatrix φ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let V := autMatrix φ; let e0 : Fin n := ⟨0, by omega⟩; let e1 : Fin n := ⟨1, by omega⟩
  have he01 : e0 ≠ e1 := fun h ↦ by have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
  have hunit : IsUnit V := autMatrix_isUnit φ
  have hmul : V * iAlgMatrix F n iRoot = iAlgMatrix F n iRoot * hadamardSq V :=
    autMatrix_mul_structure φ
  have hmul_entry (k j : Fin n) : V k e0 + iRoot * V k e1 =
      (if k.val = 0 then 1 else if k.val = 1 then iRoot else 0) * ∑ r : Fin n, (V r j) ^ 2 := by
    have h := congrArg (fun N ↦ N k j) hmul
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_mul_iAlgMatrix hn] at h
    have hrhs : ∑ r : Fin n, iAlgMatrix F n iRoot k r * hadamardSq V r j =
        (if k.val = 0 then 1 else if k.val = 1 then iRoot else 0) *
          ∑ r : Fin n, (V r j) ^ 2 := by
      simp [iAlgMatrix_apply, hadamardSq_apply, ← Finset.mul_sum]
    exact hrhs ▸ h
  let lam : F := V e0 e0 + iRoot * V e0 e1
  have hdiag (j : Fin n) : (V.transpose * V) j j = lam := by
    have h := hmul_entry e0 j; simp only [e0, ↓reduceIte, one_mul] at h; rw [Matrix.mul_apply]
    exact (Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.transpose_apply, sq]).trans h.symm
  have hortho (p q : Fin n) (hpq : p ≠ q) : (V.transpose * V) p q = 0 := by
    have h := autMatrix_ortho_cols φ hpq e0; rw [Matrix.mul_apply]
    simpa only [e0, iAlgMatrix_apply, ↓reduceIte, one_mul, Matrix.transpose_apply, V,
      autMatrix_apply] using h
  have hVtV : V.transpose * V = lam • (1 : Matrix (Fin n) (Fin n) F) := by
    ext p q; by_cases hpq : p = q
    · subst hpq; simp [hdiag p]
    · simp [hortho p q hpq, hpq]
  have hlam_nz : lam ≠ 0 := fun h0 ↦ by
    have hdet : V.det * V.det = 0 := by
      calc V.det * V.det = V.transpose.det * V.det := by rw [Matrix.det_transpose]
        _ = (V.transpose * V).det := (Matrix.det_mul _ _).symm
        _ = 0 := by rw [hVtV, h0, zero_smul, Matrix.det_zero]
    exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det V).mp hunit))
      (mul_self_eq_zero.mp hdet)
  have hk_ge2 (k : Fin n) (hk : 2 ≤ k.val) : V k e1 = iRoot * V k e0 := by
    have h := hmul_entry k e0
    simp only [show k.val ≠ 0 by omega, show k.val ≠ 1 by omega, ↓reduceIte, zero_mul] at h
    refine cancel_iRoot_mul_aut hi ?_
    calc iRoot * V k e1 = (V k e0 + iRoot * V k e1) - V k e0 := by ring
      _ = (iRoot ^ 2) * V k e0 := by rw [h, hi]; ring
      _ = iRoot * (iRoot * V k e0) := by ring
  have hrow1 : V e1 e0 + iRoot * V e1 e1 = iRoot * lam := by
    have h := hmul_entry e1 e0
    have h0 : ∑ r : Fin n, (V r e0) ^ 2 = lam := by
      have hd := hdiag e0; rw [Matrix.mul_apply] at hd; simpa [Matrix.transpose_apply, sq] using hd
    simpa [e1, show (1 : ℕ) ≠ 0 by decide, h0] using h
  let S : F := ∑ r ∈ (Finset.univ.erase e0).erase e1, (V r e0) ^ 2
  have hcol00 : (V e0 e0) ^ 2 + (V e1 e0) ^ 2 + S = lam := by
    have hd := hdiag e0
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he01.symm, Finset.mem_univ e1⟩)] at hd
    simp only [Matrix.transpose_apply, ← sq] at hd; rwa [← add_assoc] at hd
  have hcol01 : V e0 e0 * V e0 e1 + V e1 e0 * V e1 e1 + iRoot * S = 0 := by
    have ho := hortho e0 e1 he01
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he01.symm, Finset.mem_univ e1⟩)] at ho
    simp only [Matrix.transpose_apply] at ho
    have hrest : ∑ r ∈ (Finset.univ.erase e0).erase e1, V r e0 * V r e1 = iRoot * S := by
      dsimp [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr1 : r.val ≠ 1 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
      have hr0 : r.val ≠ 0 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Fin.ext h)
      rw [hk_ge2 r (by omega)]; ring
    rwa [hrest, ← add_assoc] at ho
  have hfac : (V e0 e0 + iRoot * V e1 e0 - 1) * lam = 0 := by
    dsimp [lam] at hrow1 hcol00 ⊢
    linear_combination hcol00 + iRoot * hcol01 - V e1 e0 * hrow1 - S * hi
  have hrel0 : V e0 e0 + iRoot * V e1 e0 = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hlam_nz)
  have hV10 : V e1 e0 = iRoot * V e0 e0 - iRoot := by
    refine cancel_iRoot_mul_aut hi ?_
    calc iRoot * V e1 e0 = 1 - V e0 e0 := by linear_combination hrel0
      _ = -((iRoot ^ 2) * (1 - V e0 e0)) := by rw [hi]; ring
      _ = iRoot * (iRoot * V e0 e0 - iRoot) := by ring
  have hV11 : V e1 e1 = iRoot * V e0 e1 + 1 := by
    refine cancel_iRoot_mul_aut hi ?_
    calc iRoot * V e1 e1 = iRoot * lam - V e1 e0 := by linear_combination hrow1
      _ = iRoot * (V e0 e0 + iRoot * V e0 e1) - (iRoot * V e0 e0 - iRoot) := by rw [hV10]
      _ = iRoot * (iRoot * V e0 e1 + 1) := by ring
  exact ⟨hV10, hV11, hk_ge2, hlam_nz, hVtV⟩

/-- Every matrix `M` satisfying `IsIAlgAutMatrix F n iRoot hn M` is the matrix of a unique
automorphism of `matIAlg F n iRoot`. -/
theorem exists_aut_matIAlg_of_isIAlgAutMatrix {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    {iRoot : F} (hi : iRoot ^ 2 = -1) {M : Matrix (Fin n) (Fin n) F}
    (hM : IsIAlgAutMatrix F n iRoot hn M) :
    ∃! φ : matIAlg F n iRoot ≃ₙₐ[F] matIAlg F n iRoot, autMatrix φ = M := by
  let e0 : Fin n := ⟨0, by omega⟩; let e1 : Fin n := ⟨1, by omega⟩
  rcases hM with ⟨hM10, hM11, hk_ge2, hlam_nz, hMtM⟩
  let lam : F := M e0 e0 + iRoot * M e0 e1
  have hunit : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : M.det * M.det = lam ^ n := by
      calc M.det * M.det = M.transpose.det * M.det := by rw [Matrix.det_transpose]
        _ = (M.transpose * M).det := (Matrix.det_mul _ _).symm
        _ = lam ^ n := by rw [hMtM, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ pow_ne_zero n hlam_nz (by rw [← hdet, h0, zero_mul])
  refine existsUnique_aut_colOfMatrix_of_matrix hunit ?_ ?_
  · ext k j; rw [Matrix.mul_apply, Matrix.mul_apply, sum_mul_iAlgMatrix hn]
    have hdiag : ∑ r : Fin n, (M r j) ^ 2 = lam := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq, lam] using congrArg (fun N ↦ N j j) hMtM
    simp only [iAlgMatrix_apply, hadamardSq_apply, ← Finset.mul_sum, hdiag]
    by_cases hk0 : k.val = 0
    · have hk_eq : k = e0 := Fin.ext hk0; subst hk_eq
      change M e0 e0 + iRoot * M e0 e1 = 1 * lam; simp [lam]
    · by_cases hk1 : k.val = 1
      · have hk_eq : k = e1 := Fin.ext hk1; subst hk_eq
        simp only [e1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
        change M e1 e0 + iRoot * M e1 e1 = iRoot * (M e0 e0 + iRoot * M e0 e1)
        rw [hM10, hM11]; ring
      · simp only [hk0, hk1, ↓reduceIte, zero_mul]; rw [hk_ge2 k (by omega)]
        calc M k e0 + iRoot * (iRoot * M k e0) = (1 + iRoot ^ 2) * M k e0 := by ring
          _ = 0 := by rw [hi]; ring
  · intro p q hpq k
    have ho : ∑ r : Fin n, M r p * M r q = 0 := by
      have h := congrArg (fun N ↦ N p q) hMtM; rw [Matrix.mul_apply] at h
      simpa [Matrix.transpose_apply, Matrix.one_apply_ne hpq] using h
    by_cases hk0 : k.val = 0
    · simpa [iAlgMatrix_apply, hk0] using ho
    · by_cases hk1 : k.val = 1
      · simp only [iAlgMatrix_apply, hk1, ↓reduceIte, ← Finset.mul_sum, ho, mul_zero]
      · simp [iAlgMatrix_apply, hk0, hk1]

/-- Explicit `2 × 2` characterization of `IsEAlgAutMatrix F 2 M`: `Aut(E₂)` consists of the two
diagonal matrices `diag(1, ±1)`. -/
theorem isEAlgAutMatrix_two_iff {F : Type*} [Field F] (M : Matrix (Fin 2) (Fin 2) F) :
    IsEAlgAutMatrix F 2 M ↔
      ∃ ε : F, (ε = 1 ∨ ε = -1) ∧ M = Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then ε else 0 := by
  constructor
  · rintro ⟨h0, hMtM⟩; rcases h0 0 rfl with ⟨hM00, hrow0, hcol0⟩
    have hM01 : M 0 1 = 0 := hrow0 1 (by decide)
    have hM10 : M 1 0 = 0 := hcol0 1 (by decide)
    have hsq : (M 1 1) ^ 2 = 1 := by
      have h := congrArg (fun N ↦ N 1 1) hMtM; rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [Matrix.transpose_apply, hM01, sq] using h
    have hfac : (M 1 1 - 1) * (M 1 1 + 1) = 0 := by linear_combination hsq
    refine ⟨M 1 1, (mul_eq_zero.mp hfac).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [hM00, hM01, hM10]
  · rintro ⟨ε, hε, rfl⟩; have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi0 : i = 0 := Fin.ext hi; subst hi0
      exact ⟨by simp, fun j hj ↦ by fin_cases j <;> simp_all,
        fun k hk ↦ by fin_cases k <;> simp_all⟩
    · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply, hε2]

/-- Explicit `2 × 2` characterization of `IsIAlgAutMatrix F 2 iRoot` (`iRoot² = -1`): `Aut(I₂)`
consists of all matrices `[[x, iRoot - iRoot * x], [iRoot * x - iRoot, x]]` with `2 * x ≠ 1`. -/
theorem isIAlgAutMatrix_two_iff {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1)
    (M : Matrix (Fin 2) (Fin 2) F) :
    IsIAlgAutMatrix F 2 iRoot (by decide) M ↔
      ∃ x : F, 2 * x ≠ 1 ∧ M = Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then x else if i = 0 ∧ j = 1 then iRoot - iRoot * x
        else if i = 1 ∧ j = 0 then iRoot * x - iRoot else x := by
  constructor
  · rintro ⟨hM10, hM11, _, hlam_nz, hMtM⟩
    change M 1 0 = iRoot * M 0 0 - iRoot at hM10; change M 1 1 = iRoot * M 0 1 + 1 at hM11
    change M 0 0 + iRoot * M 0 1 ≠ 0 at hlam_nz
    have h00 : (M 0 0) ^ 2 + (M 1 0) ^ 2 = M 0 0 + iRoot * M 0 1 := by
      have h := congrArg (fun N ↦ N 0 0) hMtM; rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [Matrix.transpose_apply, sq] using h
    have hlam_eq : M 0 0 + iRoot * M 0 1 = 2 * M 0 0 - 1 := by
      rw [← h00, hM10]
      calc (M 0 0) ^ 2 + (iRoot * M 0 0 - iRoot) ^ 2
          = (M 0 0) ^ 2 + (iRoot ^ 2) * (M 0 0 - 1) ^ 2 := by ring
        _ = 2 * M 0 0 - 1 := by rw [hi]; ring
    have h2x : 2 * M 0 0 ≠ 1 := fun h1 ↦ hlam_nz (by rw [hlam_eq, h1, sub_self])
    have hM01 : M 0 1 = iRoot - iRoot * M 0 0 := by
      refine cancel_iRoot_mul_aut hi ?_
      calc iRoot * M 0 1 = (M 0 0 + iRoot * M 0 1) - M 0 0 := by ring
        _ = (iRoot ^ 2) * (1 - M 0 0) := by rw [hlam_eq, hi]; ring
        _ = iRoot * (iRoot - iRoot * M 0 0) := by ring
    have hM11_eq : M 1 1 = M 0 0 := by
      rw [hM11, hM01]; linear_combination (1 - M 0 0) * hi
    refine ⟨M 0 0, h2x, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [hM01, hM10, hM11_eq]
  · rintro ⟨x, h2x, rfl⟩
    let N : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then x else if i = 0 ∧ j = 1 then iRoot - iRoot * x
      else if i = 1 ∧ j = 0 then iRoot * x - iRoot else x
    have hN00 : N 0 0 = x := by simp [N]
    have hN01 : N 0 1 = iRoot - iRoot * x := by simp [N]
    have hN10 : N 1 0 = iRoot * x - iRoot := by simp [N]
    have hN11 : N 1 1 = x := by simp [N]
    change IsIAlgAutMatrix F 2 iRoot (by decide) N; rw [isIAlgAutMatrix_iff]
    change N 1 0 = iRoot * N 0 0 - iRoot ∧ N 1 1 = iRoot * N 0 1 + 1 ∧
      (∀ k : Fin 2, 2 ≤ k.val → N k 1 = iRoot * N k 0) ∧ N 0 0 + iRoot * N 0 1 ≠ 0 ∧
      N.transpose * N = (N 0 0 + iRoot * N 0 1) • (1 : Matrix (Fin 2) (Fin 2) F)
    rw [hN00, hN01, hN10, hN11]
    have hlam : x + iRoot * (iRoot - iRoot * x) = 2 * x - 1 := by linear_combination (1 - x) * hi
    refine ⟨rfl, by linear_combination (x - 1) * hi, fun k hk ↦ by omega,
      by rw [hlam]; exact sub_ne_zero.mpr h2x, ?_⟩
    rw [hlam]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.transpose_apply, hN00, hN01, hN10, hN11,
        Matrix.smul_apply, smul_eq_mul]
    · rw [Matrix.one_apply_eq]; linear_combination (x - 1) ^ 2 * hi
    · rw [Matrix.one_apply_ne (by decide)]; ring
    · rw [Matrix.one_apply_ne (by decide)]; ring
    · rw [Matrix.one_apply_eq]; linear_combination (1 - x) ^ 2 * hi

end Automorphisms

end Papers.arxiv_2303_00862
