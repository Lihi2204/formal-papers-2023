module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Mouloua, Mustapha Najmeddine,
   Maria Isabel Garcia-Planas, Hassan Ouazzou, "Monomial codes under linear algebra point of
   view", arXiv:2304.00398 (v1), https://arxiv.org/abs/2304.00398. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.LinearAlgebra.End.Cyclic
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.LinearAlgebra.Monomial

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Monomial Matrices, Simple Monomial Matrices, and Basic Properties

Formalizes Section 2 (through Proposition 3) of E. M. Mouloua, M. Najmeddine,
M. I. Garcia-Planas, and H. Ouazzou, "Monomial codes under linear algebra point of view"
(`arXiv:2304.00398v1`):

1. Permutation matrices `permMat`, monomial matrices `IsMonomialMatrix`, the remark that every
   permutation matrix is monomial, the decomposition `A = diag(a) * P_σ` (and `P_σ * diag(b)`),
   and the multiplicative subgroup `monomialMatrixSubgroup ≤ GL (Fin n) F` bridged to
   `TauCeti.monomialEquiv` and `TauCeti.monomialGroup`.
2. Simple monomial matrices `simpleMonomialMatrix a` and linear maps `simpleMonomialLin a`,
   companion matrices `companionSimpleMonomial n c := Matrix.companion n (X ^ n - C c)`,
   power and inverse identities (`A ^ n = (∏ a_i) I`, `A⁻¹ = (∏ a_i)⁻¹ A^{n-1}`), and similarity
   of `simpleMonomialMatrix a` to `companionSimpleMonomial n (∏ i, a i)`.
3. Signed characteristic polynomials `signedMatrixCharpoly` and `signedCharpoly` matching
   `det(A - x I) = (-1)^n (x^n - ∏ a_i)`, Proposition 3 eigenvectors `eigenvectorVec a μ`, and
   cyclicity (`IsCyclicVector` at `Pi.single 0 1`, `IsCyclicEnd`, and `minpoly = X^n - C (∏ a_i)`).

## Main declarations

* `Papers.arxiv_2304_00398.permMat`, `Papers.arxiv_2304_00398.IsMonomialMatrix`,
  `Papers.arxiv_2304_00398.isMonomialMatrix_permMat`,
  `Papers.arxiv_2304_00398.isMonomialMatrix_iff_exists_diagonal_mul_permMat`,
  `Papers.arxiv_2304_00398.monomialMatrixSubgroup`.
* `Papers.arxiv_2304_00398.simpleMonomialMatrix`, `Papers.arxiv_2304_00398.simpleMonomialLin`,
  `Papers.arxiv_2304_00398.companionSimpleMonomial`,
  `Papers.arxiv_2304_00398.simpleMonomialMatrix_pow_self`,
  `Papers.arxiv_2304_00398.simpleMonomialMatrix_inv_eq_smul_pow`,
  `Papers.arxiv_2304_00398.similarityDiagMatrix`,
  `Papers.arxiv_2304_00398.similarityShiftMatrix`,
  `Papers.arxiv_2304_00398.exists_conj_simpleMonomialMatrix_eq_companionSimpleMonomial`.
* `Papers.arxiv_2304_00398.signedMatrixCharpoly`, `Papers.arxiv_2304_00398.signedCharpoly`,
  `Papers.arxiv_2304_00398.charpoly_simpleMonomialMatrix`,
  `Papers.arxiv_2304_00398.signedMatrixCharpoly_simpleMonomialMatrix`,
  `Papers.arxiv_2304_00398.eigenvectorVec`,
  `Papers.arxiv_2304_00398.hasEigenvector_simpleMonomialLin_of_hasEigenvalue`,
  `Papers.arxiv_2304_00398.isCyclicVector_simpleMonomialLin_zero`,
  `Papers.arxiv_2304_00398.isCyclicEnd_simpleMonomialLin`,
  `Papers.arxiv_2304_00398.minpoly_simpleMonomialLin`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2304.00398v1`),
  Section 2:
  * Definition (monomial & permutation matrix, L124-138): `permMat`, `IsMonomialMatrix`.
  * Remark (L144-146): `isMonomialMatrix_permMat`.
  * Lemma 2 (L148-152): `isMonomialMatrix_iff_exists_diagonal_mul_permMat`,
    `monomialMatrixSubgroup`.
  * Equation `\label{Monomial_matrix}` (L155-163) & Proposition 1 (L167-200):
    `simpleMonomialMatrix`, `companionSimpleMonomial`, `simpleMonomialMatrix_pow_self`,
    `simpleMonomialMatrix_inv_eq_smul_pow`, `similarityDiagMatrix`, `similarityShiftMatrix`,
    `exists_conj_simpleMonomialMatrix_eq_companionSimpleMonomial`.
  * Characteristic polynomial identity (L241-249): `signedMatrixCharpoly_simpleMonomialMatrix`,
    `charpoly_simpleMonomialMatrix`.
  * Proposition 3 (L257-280): `eigenvectorVec`,
    `simpleMonomialMatrix_mulVec_eigenvectorVec`,
    `hasEigenvector_simpleMonomialLin_of_hasEigenvalue`.

## Formalization Notes

* In Proposition 1 item 3 (`Manuscript.tex:188-196`), the displayed matrix `S` mixes 1-based
  entries (`a_1`, `a_1 a_2`) with 0-based products (`\prod_{i=0}^{n-2} a_i`). Both the diagonal
  intertwiner `similarityDiagMatrix` and the corrected 0-based shifted matrix
  `similarityShiftMatrix` witness similarity `A ~ A_a`; the explicit counterexample to the
  printed matrix `S` is verified in `Errata.lean`.
-/

public section

open Matrix PaperLib Polynomial Finset

namespace Papers.arxiv_2304_00398

/-! ### Permutation matrices and monomial matrices -/

section PermAndMonomial

/-- Permutation matrix `P_σ` of size `n × n` over `R` satisfying `(P_σ) i j = 1` if `i = σ j`
and `0` otherwise (matching `Matrix.permMatrixHom σ = σ⁻¹.permMatrix R`). -/
def permMat (R : Type*) [Zero R] [One R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  (σ⁻¹).permMatrix R

/-- Defining equation for `permMat`. -/
theorem permMat_def (R : Type*) [Zero R] [One R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMat R σ = (σ⁻¹).permMatrix R := by rfl

/-- Entrywise evaluation of `permMat`. -/
@[simp, grind =]
theorem permMat_apply (R : Type*) [Zero R] [One R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    permMat R σ i j = if i = σ j then 1 else 0 := by
  rw [permMat_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hiff : j ∈ (some (σ⁻¹ i) : Option (Fin n)) ↔ i = σ j := by
    simp [Option.mem_def, eq_comm, Equiv.eq_symm_apply]
  by_cases h : i = σ j
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- `permMat` equals `Matrix.permMatrixHom`. -/
theorem permMat_eq_permMatrixHom (R : Type*) [NonAssocSemiring R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    permMat R σ = Matrix.permMatrixHom σ := by rfl

/-- `permMat` of the identity permutation is `1`. -/
@[simp]
theorem permMat_one (R : Type*) [Zero R] [One R] {n : ℕ} :
    permMat R (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j
  rw [permMat_apply, Matrix.one_apply, Equiv.Perm.one_apply]

/-- `permMat` preserves permutation multiplication. -/
@[simp]
theorem permMat_mul (R : Type*) [NonAssocSemiring R] {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permMat R (σ * τ) = permMat R σ * permMat R τ := by
  simpa only [permMat_eq_permMatrixHom] using
    (Matrix.permMatrixHom (n := Fin n) (R := R)).map_mul σ τ

/-- Action of `permMat σ` on a column vector `v`: `(permMat σ *ᵥ v) i = v (σ⁻¹ i)`. -/
@[simp]
theorem permMat_mulVec (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (v : Fin n → R) :
    permMat R σ *ᵥ v = fun i ↦ v (σ⁻¹ i) := by
  rw [permMat_def, Matrix.permMatrix_mulVec]
  rfl

/-- Determinant of `permMat σ` equals `Equiv.Perm.sign σ`. -/
@[simp]
theorem det_permMat (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMat R σ).det = Equiv.Perm.sign σ := by
  rw [permMat_def, Matrix.det_permutation, Equiv.Perm.sign_inv]

/-- `permMat σ` satisfies `Matrix.IsPermutationMatrix`. -/
theorem isPermutationMatrix_permMat (R : Type*) [Zero R] [One R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    Matrix.IsPermutationMatrix (permMat R σ) :=
  (Matrix.isPermutationMatrix_def _).mpr ⟨σ⁻¹, permMat_def R σ⟩

/-- An `n × n` matrix `A` over `R` is a **monomial matrix** if it is nonsingular (`IsUnit A.det`)
and has a unique nonzero entry in each row and in each column. -/
def IsMonomialMatrix {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  IsUnit A.det ∧ (∀ i, ∃! j, A i j ≠ 0) ∧ (∀ j, ∃! i, A i j ≠ 0)

/-- Defining equation for `IsMonomialMatrix`. -/
theorem isMonomialMatrix_def {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    IsMonomialMatrix A = (IsUnit A.det ∧ (∀ i, ∃! j, A i j ≠ 0) ∧ (∀ j, ∃! i, A i j ≠ 0)) := by
  rfl

/-- Unfolding `IsMonomialMatrix`. -/
theorem isMonomialMatrix_iff {R : Type*} [CommRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    IsMonomialMatrix A ↔ IsUnit A.det ∧ (∀ i, ∃! j, A i j ≠ 0) ∧ (∀ j, ∃! i, A i j ≠ 0) :=
  Iff.rfl

private lemma diagonal_mul_permMat_apply {R : Type*} [CommRing R] {n : ℕ} (d : Fin n → R)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (Matrix.diagonal d * permMat R σ) i j = if i = σ j then d i else 0 := by
  rw [Matrix.diagonal_mul, permMat_apply, mul_ite, mul_one, mul_zero]

private lemma permMat_mul_diagonal_apply {R : Type*} [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (d : Fin n → R) (i j : Fin n) :
    (permMat R σ * Matrix.diagonal d) i j = if i = σ j then d j else 0 := by
  rw [Matrix.mul_diagonal, permMat_apply, ite_mul, one_mul, zero_mul]

/-- Every permutation matrix over a nontrivial commutative ring is a monomial matrix whose
nonzero entries equal `1`. -/
theorem isMonomialMatrix_permMat (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    IsMonomialMatrix (permMat R σ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [det_permMat]
    exact ((Equiv.Perm.sign σ).map (Int.castRingHom R).toMonoidHom).isUnit
  · intro i
    refine ⟨σ⁻¹ i, ?_, ?_⟩
    · simp [one_ne_zero]
    · intro j hj
      by_contra hne
      apply hj
      rw [permMat_apply, ite_eq_right]
      intro h
      exact hne (by simp [h])
  · intro j
    refine ⟨σ j, ?_, ?_⟩
    · simp [one_ne_zero]
    · intro i hi
      by_contra hne
      apply hi
      rw [permMat_apply, ite_eq_right hne]

/-- Over a field `F`, a matrix `A` is monomial if and only if there exist `a : Fin n → Fˣ` and
`σ : Equiv.Perm (Fin n)` such that `A = Matrix.diagonal (fun i ↦ (a i : F)) * permMat F σ`. -/
theorem isMonomialMatrix_iff_exists_diagonal_mul_permMat {F : Type*} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} :
    IsMonomialMatrix A ↔
      ∃ (a : Fin n → Fˣ) (σ : Equiv.Perm (Fin n)),
        A = Matrix.diagonal (fun i ↦ (a i : F)) * permMat F σ := by
  constructor
  · rintro ⟨_, hrow, hcol⟩
    choose f hf_ne hf_uniq using hrow
    have hinj : Function.Injective f := by
      intro i₁ i₂ hfi
      obtain ⟨r, _, hr_uniq⟩ := hcol (f i₁)
      have h1 : i₁ = r := hr_uniq i₁ (hf_ne i₁)
      have h2 : i₂ = r := hr_uniq i₂ (hfi ▸ hf_ne i₂)
      exact h1.trans h2.symm
    let σEquiv : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    let σ : Equiv.Perm (Fin n) := σEquiv.symm
    let a : Fin n → Fˣ := fun i ↦ Units.mk0 (A i (f i)) (hf_ne i)
    refine ⟨a, σ, ?_⟩
    ext i j
    rw [diagonal_mul_permMat_apply]
    have hσ : i = σ j ↔ j = f i := by
      change i = σEquiv.symm j ↔ j = σEquiv i
      exact (Equiv.eq_symm_apply σEquiv).trans eq_comm
    split_ifs with h
    · have hj : j = f i := hσ.mp h
      subst hj
      rfl
    · by_contra hne
      exact h (hσ.mpr (hf_uniq i j hne))
  · rintro ⟨a, σ, rfl⟩
    have hdet : IsUnit (Matrix.diagonal (fun i ↦ (a i : F)) * permMat F σ).det := by
      rw [Matrix.det_mul, Matrix.det_diagonal, det_permMat, isUnit_iff_ne_zero]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (a i).ne_zero) ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    refine ⟨hdet, ?_, ?_⟩
    · intro i
      refine ⟨σ⁻¹ i, ?_, ?_⟩
      · change (Matrix.diagonal (fun i ↦ (a i : F)) * permMat F σ) i (σ⁻¹ i) ≠ 0
        rw [diagonal_mul_permMat_apply, ite_eq_left (by simp)]
        exact (a i).ne_zero
      · intro j hj
        change (Matrix.diagonal (fun i ↦ (a i : F)) * permMat F σ) i j ≠ 0 at hj
        rw [diagonal_mul_permMat_apply] at hj
        by_contra hne
        apply hj
        exact ite_eq_right fun h ↦ hne (by simp [h])
    · intro j
      refine ⟨σ j, ?_, ?_⟩
      · change (Matrix.diagonal (fun i ↦ (a i : F)) * permMat F σ) (σ j) j ≠ 0
        rw [diagonal_mul_permMat_apply, ite_eq_left rfl]
        exact (a (σ j)).ne_zero
      · intro i hi
        change (Matrix.diagonal (fun i ↦ (a i : F)) * permMat F σ) i j ≠ 0 at hi
        rw [diagonal_mul_permMat_apply] at hi
        by_contra hne
        apply hi
        exact ite_eq_right hne

/-- Column-scaled factorization: over a field `F`, `A` is a monomial matrix if and only if
`A = permMat F σ * Matrix.diagonal (fun j ↦ (b j : F))` for some `b : Fin n → Fˣ` and
`σ : Equiv.Perm (Fin n)`. -/
theorem isMonomialMatrix_iff_exists_permMat_mul_diagonal {F : Type*} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} :
    IsMonomialMatrix A ↔
      ∃ (b : Fin n → Fˣ) (σ : Equiv.Perm (Fin n)),
        A = permMat F σ * Matrix.diagonal (fun j ↦ (b j : F)) := by
  rw [isMonomialMatrix_iff_exists_diagonal_mul_permMat]
  constructor
  · rintro ⟨a, σ, rfl⟩
    refine ⟨fun j ↦ a (σ j), σ, ?_⟩
    ext i j
    rw [diagonal_mul_permMat_apply, permMat_mul_diagonal_apply]
    split_ifs with h
    · subst h; rfl
    · rfl
  · rintro ⟨b, σ, rfl⟩
    refine ⟨fun i ↦ b (σ⁻¹ i), σ, ?_⟩
    ext i j
    rw [diagonal_mul_permMat_apply, permMat_mul_diagonal_apply]
    split_ifs with h
    · subst h; simp
    · rfl

/-- The linear map associated to `permMat R σ * diagonal b` equals `(TauCeti.monomialEquiv b σ)`. -/
theorem toLin'_permMat_mul_diagonal {R : Type*} [CommRing R] {n : ℕ} (b : Fin n → Rˣ)
    (σ : Equiv.Perm (Fin n)) :
    Matrix.toLin' (permMat R σ * Matrix.diagonal (fun j ↦ (b j : R))) =
      (TauCeti.monomialEquiv b σ).toLinearMap := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, permMat_mulVec]
  dsimp only
  rw [Matrix.mulVec_diagonal]
  simp [TauCeti.monomialEquiv_apply]

/-- The identity matrix over a field is a monomial matrix. -/
theorem isMonomialMatrix_one {F : Type*} [Field F] {n : ℕ} :
    IsMonomialMatrix (1 : Matrix (Fin n) (Fin n) F) := by
  simpa only [permMat_one] using isMonomialMatrix_permMat F (1 : Equiv.Perm (Fin n))

/-- The product of two monomial matrices over a field is a monomial matrix. -/
theorem IsMonomialMatrix.mul {F : Type*} [Field F] {n : ℕ} {A B : Matrix (Fin n) (Fin n) F}
    (hA : IsMonomialMatrix A) (hB : IsMonomialMatrix B) :
    IsMonomialMatrix (A * B) := by
  rw [isMonomialMatrix_iff_exists_diagonal_mul_permMat] at hA hB ⊢
  obtain ⟨a, σ, rfl⟩ := hA
  obtain ⟨b, τ, rfl⟩ := hB
  refine ⟨fun i ↦ a i * b (σ⁻¹ i), σ * τ, ?_⟩
  ext i j
  rw [Matrix.mul_apply, diagonal_mul_permMat_apply]
  have hterm : ∀ k : Fin n,
      (Matrix.diagonal (fun r ↦ (a r : F)) * permMat F σ) i k *
        (Matrix.diagonal (fun r ↦ (b r : F)) * permMat F τ) k j =
      (if i = σ k then (a i : F) else 0) * (if k = τ j then (b k : F) else 0) := fun k ↦ by
    rw [diagonal_mul_permMat_apply, diagonal_mul_permMat_apply]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (σ⁻¹ i)]
  · rw [ite_eq_left (by simp)]
    by_cases hτ : σ⁻¹ i = τ j
    · have hi : i = (σ * τ) j := by
        rw [Equiv.Perm.mul_apply, ← hτ]
        simp
      rw [ite_eq_left hτ, ite_eq_left hi, Units.val_mul]
    · have hi : i ≠ (σ * τ) j := fun h ↦
        hτ (by rw [Equiv.Perm.mul_apply] at h; simp [h])
      rw [ite_eq_right hτ, ite_eq_right hi, mul_zero]
  · intro k _ hk
    have hne : i ≠ σ k := fun h ↦ hk (by simp [h])
    rw [ite_eq_right hne, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- The inverse of a monomial matrix over a field is a monomial matrix. -/
theorem IsMonomialMatrix.inv {F : Type*} [Field F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hA : IsMonomialMatrix A) :
    IsMonomialMatrix A⁻¹ := by
  rw [isMonomialMatrix_iff_exists_diagonal_mul_permMat] at hA ⊢
  obtain ⟨a, σ, rfl⟩ := hA
  let b : Fin n → Fˣ := fun i ↦ (a (σ i))⁻¹
  refine ⟨b, σ⁻¹, ?_⟩
  have hmul : (Matrix.diagonal (fun i ↦ (b i : F)) * permMat F σ⁻¹) *
      (Matrix.diagonal (fun i ↦ (a i : F)) * permMat F σ) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ k : Fin n,
        (Matrix.diagonal (fun r ↦ (b r : F)) * permMat F σ⁻¹) i k *
          (Matrix.diagonal (fun r ↦ (a r : F)) * permMat F σ) k j =
        (if i = σ⁻¹ k then (b i : F) else 0) * (if k = σ j then (a k : F) else 0) :=
      fun k ↦ by rw [diagonal_mul_permMat_apply, diagonal_mul_permMat_apply]
    simp_rw [hterm]
    rw [Finset.sum_eq_single (σ i)]
    · rw [ite_eq_left (by simp)]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl]
        have hbi : (b i : F) * (a (σ i) : F) = 1 := by simp [b]
        rw [hbi, ite_eq_left rfl]
      · have hne : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
        rw [ite_eq_right hne, ite_eq_right hij, mul_zero]
    · intro k _ hk
      have hne : i ≠ σ⁻¹ k := fun h ↦ hk (by simp [h])
      rw [ite_eq_right hne, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  exact Matrix.inv_eq_left_inv hmul

/-- The multiplicative subgroup of `GL (Fin n) F` consisting of monomial matrices. -/
def monomialMatrixSubgroup (F : Type*) [Field F] (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) F) where
  carrier := {g | IsMonomialMatrix (g : Matrix (Fin n) (Fin n) F)}
  one_mem' := isMonomialMatrix_one
  mul_mem' ha hb := ha.mul hb
  inv_mem' {g} ha := by
    change IsMonomialMatrix ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F)
    have hinv : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) =
        (g : Matrix (Fin n) (Fin n) F)⁻¹ :=
      (Matrix.inv_eq_left_inv (by simp)).symm
    rw [hinv]
    exact ha.inv

/-- Membership in `monomialMatrixSubgroup F n`. -/
@[simp, grind =]
theorem mem_monomialMatrixSubgroup_iff {F : Type*} [Field F] {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) F} :
    g ∈ monomialMatrixSubgroup F n ↔ IsMonomialMatrix (g : Matrix (Fin n) (Fin n) F) := by
  rfl

end PermAndMonomial

/-! ### Simple monomial matrices, companion form, Proposition 1, charpoly, and Proposition 3 -/

section SimpleMonomial

/-- The **simple monomial matrix** of order `n` associated to `a : Fin n → R`,
sending standard basis vector `e_j` to `a_j • e_{(j + 1) mod n}`. -/
def simpleMonomialMatrix {R : Type*} [Zero R] {n : ℕ} (a : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = TauCeti.cyclicShiftPerm n j then a j else 0

/-- Defining equation for `simpleMonomialMatrix`. -/
theorem simpleMonomialMatrix_def {R : Type*} [Zero R] {n : ℕ} (a : Fin n → R) :
    simpleMonomialMatrix a =
      Matrix.of fun i j ↦ if i = TauCeti.cyclicShiftPerm n j then a j else 0 := by rfl

/-- Entrywise evaluation of `simpleMonomialMatrix`. -/
@[simp, grind =]
theorem simpleMonomialMatrix_apply {R : Type*} [Zero R] {n : ℕ} (a : Fin n → R) (i j : Fin n) :
    simpleMonomialMatrix a i j = if i = TauCeti.cyclicShiftPerm n j then a j else 0 := by rfl

/-- Factorization `simpleMonomialMatrix a = P_{cyclicShiftPerm n} * diag(a)`. -/
theorem simpleMonomialMatrix_eq_permMat_mul_diagonal {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) :
    simpleMonomialMatrix a = permMat R (TauCeti.cyclicShiftPerm n) * Matrix.diagonal a := by
  ext i j
  rw [simpleMonomialMatrix_apply, permMat_mul_diagonal_apply]

/-- Action of `simpleMonomialMatrix a` on a column vector `v`. -/
@[simp]
theorem simpleMonomialMatrix_mulVec {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R)
    (v : Fin n → R) (i : Fin n) :
    (simpleMonomialMatrix a *ᵥ v) i =
      a ((TauCeti.cyclicShiftPerm n).symm i) * v ((TauCeti.cyclicShiftPerm n).symm i) := by
  rw [simpleMonomialMatrix_eq_permMat_mul_diagonal, ← Matrix.mulVec_mulVec, permMat_mulVec]
  dsimp only
  rw [Matrix.mulVec_diagonal]
  rfl

/-- Action of `simpleMonomialMatrix a` on a standard basis vector `Pi.single j 1`. -/
theorem simpleMonomialMatrix_mulVec_single {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R)
    (j : Fin n) :
    simpleMonomialMatrix a *ᵥ Pi.single j (1 : R) =
      a j • Pi.single (TauCeti.cyclicShiftPerm n j) 1 := by
  ext i
  rw [simpleMonomialMatrix_mulVec, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.single_apply]
  by_cases hi : TauCeti.cyclicShiftPerm n j = i
  · subst hi
    simp
  · have hne : (TauCeti.cyclicShiftPerm n).symm i ≠ j :=
      fun h ↦ hi (by rw [← h, Equiv.apply_symm_apply])
    rw [ite_eq_right hne, mul_zero, ite_eq_right (Ne.symm hi), mul_zero]

/-- Over a field `F`, `simpleMonomialMatrix a` is a monomial matrix iff every `a i ≠ 0`. -/
theorem isMonomialMatrix_simpleMonomialMatrix_iff {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) :
    IsMonomialMatrix (simpleMonomialMatrix a) ↔ ∀ i, a i ≠ 0 := by
  constructor
  · intro hA i
    obtain ⟨_, _, hcol⟩ := hA
    obtain ⟨r, hr, _⟩ := hcol i
    rw [simpleMonomialMatrix_apply] at hr
    by_contra hai
    exact hr (by simp [hai])
  · intro ha
    rw [isMonomialMatrix_iff_exists_permMat_mul_diagonal]
    exact ⟨fun i ↦ Units.mk0 (a i) (ha i), TauCeti.cyclicShiftPerm n,
      simpleMonomialMatrix_eq_permMat_mul_diagonal a⟩

/-- The linear endomorphism `Φ_a : (Fin n → R) →ₗ[R] (Fin n → R)` associated to
`simpleMonomialMatrix a`. -/
def simpleMonomialLin {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    Module.End R (Fin n → R) :=
  Matrix.toLin' (simpleMonomialMatrix a)

/-- Defining equation for `simpleMonomialLin`. -/
theorem simpleMonomialLin_def {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    simpleMonomialLin a = Matrix.toLin' (simpleMonomialMatrix a) := by rfl

/-- Evaluation of `simpleMonomialLin a`. -/
@[simp, grind =]
theorem simpleMonomialLin_apply {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R)
    (v : Fin n → R) (i : Fin n) :
    simpleMonomialLin a v i =
      a ((TauCeti.cyclicShiftPerm n).symm i) * v ((TauCeti.cyclicShiftPerm n).symm i) := by
  rw [simpleMonomialLin_def, Matrix.toLin'_apply, simpleMonomialMatrix_mulVec]

/-- When `a` consists of units `u : Fin n → Rˣ`, `simpleMonomialLin` coincides with
`TauCeti.monomialEquiv u (TauCeti.cyclicShiftPerm n)`. -/
theorem simpleMonomialLin_eq_monomialEquiv {R : Type*} [CommRing R] {n : ℕ} (u : Fin n → Rˣ) :
    simpleMonomialLin (fun i ↦ (u i : R)) =
      (TauCeti.monomialEquiv u (TauCeti.cyclicShiftPerm n)).toLinearMap := by
  ext v i
  simp [TauCeti.monomialEquiv_apply]

/-- The companion simple monomial matrix `A_c` of size `n × n`, equal to
`Matrix.companion n (X ^ n - C c)`. -/
noncomputable def companionSimpleMonomial {R : Type*} [Ring R] (n : ℕ) (c : R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.companion n (X ^ n - C c)

/-- Defining equation for `companionSimpleMonomial`. -/
theorem companionSimpleMonomial_def {R : Type*} [Ring R] (n : ℕ) (c : R) :
    companionSimpleMonomial n c = Matrix.companion n (X ^ n - C c) := by rfl

/-- Entrywise evaluation of `companionSimpleMonomial n c`. -/
theorem companionSimpleMonomial_apply {R : Type*} [Ring R] {n : ℕ} (c : R) (i j : Fin n) :
    companionSimpleMonomial n c i j =
      if j.1 + 1 < n then (if i.1 = j.1 + 1 then 1 else 0)
      else if i.1 = 0 then c else 0 := by
  rw [companionSimpleMonomial_def, Matrix.companion_apply]
  by_cases hj : j.1 + 1 < n
  · rw [ite_eq_left hj, ite_eq_left hj]
  · rw [ite_eq_right hj, ite_eq_right hj, coeff_sub, coeff_X_pow, coeff_C]
    have hi_ne : i.1 ≠ n := i.2.ne
    rw [ite_eq_right hi_ne]
    by_cases hi : i.1 = 0
    · simp [hi]
    · simp [hi]

/-- For `n ≥ 1`, `companionSimpleMonomial n c` is `simpleMonomialMatrix` of `(1, ..., 1, c)`. -/
theorem companionSimpleMonomial_eq_simpleMonomialMatrix {R : Type*} [CommRing R] {n : ℕ}
    [NeZero n] (c : R) :
    companionSimpleMonomial n c =
      simpleMonomialMatrix (Function.update (fun _ : Fin n ↦ (1 : R))
        ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ c) := by
  have hpos : 0 < n := NeZero.pos n
  ext i j
  rw [companionSimpleMonomial_apply, simpleMonomialMatrix_apply]
  have hshift : (TauCeti.cyclicShiftPerm n j : ℕ) = (j.1 + 1) % n :=
    TauCeti.cyclicShiftPerm_apply_val j
  by_cases hj : j.1 + 1 < n
  · have hmod : (j.1 + 1) % n = j.1 + 1 := Nat.mod_eq_of_lt hj
    have hj_ne : j ≠ ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [hj, ↓reduceIte, Function.update_of_ne hj_ne, Fin.ext_iff, hshift, hmod]
  · have hj_eq : j = ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
    have hperm0 : TauCeti.cyclicShiftPerm n ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩ = ⟨0, hpos⟩ := by
      refine Fin.ext ?_
      rw [TauCeti.cyclicShiftPerm_apply_val]
      dsimp only
      rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    rw [ite_eq_right hj, hj_eq, Function.update_self, hperm0]
    by_cases h0 : i.1 = 0
    · have hi0 : i = ⟨0, hpos⟩ := Fin.ext h0
      rw [ite_eq_left h0, ite_eq_left hi0]
    · have hi0 : i ≠ ⟨0, hpos⟩ := fun h ↦ h0 (congrArg Fin.val h)
      rw [ite_eq_right h0, ite_eq_right hi0]

/-- Over a commutative ring (`n ≥ 1`), `(simpleMonomialMatrix a) ^ n = (∏ i, a i) • 1`. -/
theorem simpleMonomialMatrix_pow_self {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (a : Fin n → R) :
    simpleMonomialMatrix a ^ n = (∏ i : Fin n, a i) • (1 : Matrix (Fin n) (Fin n) R) := by
  have hpow_single : ∀ (k : ℕ) (j : Fin n),
      (simpleMonomialMatrix a ^ k) *ᵥ Pi.single j (1 : R) =
        (∏ r ∈ Finset.range k, a (((TauCeti.cyclicShiftPerm n) ^ r) j)) •
          Pi.single (((TauCeti.cyclicShiftPerm n) ^ k) j) 1 := by
    intro k j
    induction k with
    | zero =>
      simp only [pow_zero, Finset.range_zero, Finset.prod_empty, Equiv.Perm.one_apply, one_smul]
      exact Matrix.one_mulVec _
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        simpleMonomialMatrix_mulVec_single, smul_smul, Finset.prod_range_succ, mul_comm,
        pow_succ', Equiv.Perm.mul_apply]
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  rw [hpow_single n j, TauCeti.cyclicShiftPerm_pow_self, Equiv.Perm.one_apply]
  have hbij : (Finset.range n).prod (fun r ↦ a (((TauCeti.cyclicShiftPerm n) ^ r) j)) =
      ∏ k : Fin n, a k := by
    let g : ℕ → Fin n := fun r ↦ ((TauCeti.cyclicShiftPerm n) ^ r) j
    have hg_val : ∀ r, (g r : ℕ) = (j.1 + r) % n := by
      intro r
      induction r with
      | zero => simp [g, Nat.mod_eq_of_lt j.2]
      | succ r ih =>
        dsimp only [g] at ih ⊢
        rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
          Nat.add_assoc]
    have hinj : ∀ r₁ ∈ Finset.range n, ∀ r₂ ∈ Finset.range n, g r₁ = g r₂ → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ h
      rw [Finset.mem_range] at hr₁ hr₂
      have hv := congrArg Fin.val h
      rw [hg_val r₁, hg_val r₂] at hv
      have hdiff : ((j.1 + r₁) : ℤ) ≡ ((j.1 + r₂) : ℤ) [ZMOD n] := by
        simpa [Int.ModEq, Int.natCast_mod] using congrArg Int.ofNat hv
      have hmod : (r₁ : ℤ) ≡ (r₂ : ℤ) [ZMOD n] := by
        simpa using hdiff.add_left (-j.1)
      have hnat : r₁ % n = r₂ % n := by exact_mod_cast (show (r₁ : ℤ) % n = (r₂ : ℤ) % n from hmod)
      rwa [Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hnat
    refine Finset.prod_nbij g (fun _ _ ↦ Finset.mem_univ _) hinj ?_ (fun _ _ ↦ rfl)
    intro k _
    have hpos : 0 < n := NeZero.pos n
    let r := (k.1 + (n - j.1)) % n
    refine ⟨r, Finset.mem_range.mpr (Nat.mod_lt _ hpos), Fin.ext ?_⟩
    rw [hg_val, Nat.add_mod_mod]
    have hkj : j.1 + (k.1 + (n - j.1)) = k.1 + n := by omega
    rw [hkj, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
  rw [hbij, Matrix.smul_mulVec, one_mulVec]

/-- For a simple monomial matrix `A` with nonzero entries `a` over a field `F` (`n ≥ 1`),
`A⁻¹ = (∏ i, a i)⁻¹ • A ^ (n - 1)`. -/
theorem simpleMonomialMatrix_inv_eq_smul_pow {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (a : Fin n → F) (ha : ∀ i, a i ≠ 0) :
    (simpleMonomialMatrix a)⁻¹ =
      (∏ i : Fin n, a i)⁻¹ • (simpleMonomialMatrix a ^ (n - 1)) := by
  have hprod_ne : (∏ i : Fin n, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha i
  have hpos : 0 < n := NeZero.pos n
  have hmul : ((∏ i : Fin n, a i)⁻¹ • (simpleMonomialMatrix a ^ (n - 1))) *
      simpleMonomialMatrix a = 1 := by
    rw [Matrix.smul_mul, ← pow_succ, Nat.sub_add_cancel hpos, simpleMonomialMatrix_pow_self,
      smul_smul, inv_mul_cancel₀ hprod_ne, one_smul]
  exact Matrix.inv_eq_left_inv hmul

/-- Canonical diagonal intertwining matrix `S_diag = diag(1, a_0, a_0 a_1, ..., ∏_{i < n-1} a_i)`
conjugating `simpleMonomialMatrix a` to `companionSimpleMonomial n (∏ i, a i)`. -/
def similarityDiagMatrix {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun k : Fin n ↦ ∏ i : Fin n, if (i : ℕ) < (k : ℕ) then a i else 1

/-- Defining equation for `similarityDiagMatrix`. -/
theorem similarityDiagMatrix_def {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    similarityDiagMatrix a =
      Matrix.diagonal fun k : Fin n ↦ ∏ i : Fin n, if (i : ℕ) < (k : ℕ) then a i else 1 := by
  rfl

/-- Diagonal entry of `similarityDiagMatrix a` at `(k, k)`. -/
@[simp]
theorem similarityDiagMatrix_diag {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) (k : Fin n) :
    similarityDiagMatrix a k k = ∏ i : Fin n, if (i : ℕ) < (k : ℕ) then a i else 1 := by
  simp [similarityDiagMatrix_def]

/-- Shifted 0-based intertwining matrix
`S' = similarityDiagMatrix a * companionSimpleMonomial n (∏ a)`, whose `(0, n - 1)` entry is
`∏_{i=0}^{n-1} a_i` and `(k + 1, k)` entry is `∏_{i=0}^k a_i`. -/
noncomputable def similarityShiftMatrix {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  similarityDiagMatrix a * companionSimpleMonomial n (∏ i : Fin n, a i)

/-- Defining equation for `similarityShiftMatrix`. -/
theorem similarityShiftMatrix_def {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    similarityShiftMatrix a =
      similarityDiagMatrix a * companionSimpleMonomial n (∏ i : Fin n, a i) := by rfl

private lemma prefixProd_succ {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) {k : ℕ}
    (hk : k + 1 < n) :
    a ⟨k, Nat.lt_of_succ_lt hk⟩ *
        (∏ i : Fin n, if (i : ℕ) < k then a i else (1 : R)) =
      ∏ i : Fin n, if (i : ℕ) < k + 1 then a i else (1 : R) := by
  have hk_lt : k < n := Nat.lt_of_succ_lt hk
  let f1 : Fin n → R := fun i ↦ if (i : ℕ) < k + 1 then a i else 1
  let f2 : Fin n → R := fun i ↦ if (i : ℕ) < k then a i else 1
  have h1 : (∏ i : Fin n, f1 i) =
      a ⟨k, hk_lt⟩ * ∏ i ∈ Finset.univ.erase ⟨k, hk_lt⟩, f1 i := by
    rw [← Finset.mul_prod_erase Finset.univ f1 (Finset.mem_univ ⟨k, hk_lt⟩)]
    simp [f1]
  have h2 : (∏ i : Fin n, f2 i) =
      1 * ∏ i ∈ Finset.univ.erase ⟨k, hk_lt⟩, f2 i := by
    rw [← Finset.mul_prod_erase Finset.univ f2 (Finset.mem_univ ⟨k, hk_lt⟩)]
    simp [f2]
  change a ⟨k, hk_lt⟩ * (∏ i : Fin n, f2 i) = ∏ i : Fin n, f1 i
  rw [h1, h2, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hne : i.1 ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
  have hiff : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
  dsimp only [f1, f2]
  by_cases hik : (i : ℕ) < k
  · rw [ite_eq_left hik, ite_eq_left (hiff.mpr hik)]
  · rw [ite_eq_right hik, ite_eq_right (mt hiff.mp hik)]

private lemma prefixProd_last_mul {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (a : Fin n → R) :
    a ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ *
        (∏ i : Fin n, if (i : ℕ) < n - 1 then a i else (1 : R)) =
      ∏ i : Fin n, a i := by
  have hpos : 0 < n := NeZero.pos n
  let last : Fin n := ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩
  let f2 : Fin n → R := fun i ↦ if (i : ℕ) < n - 1 then a i else 1
  have h1 : (∏ i : Fin n, a i) = a last * ∏ i ∈ Finset.univ.erase last, a i :=
    (Finset.mul_prod_erase Finset.univ a (Finset.mem_univ last)).symm
  have h2 : (∏ i : Fin n, f2 i) = 1 * ∏ i ∈ Finset.univ.erase last, f2 i := by
    rw [← Finset.mul_prod_erase Finset.univ f2 (Finset.mem_univ last)]
    simp [f2, last]
  change a last * (∏ i : Fin n, f2 i) = ∏ i : Fin n, a i
  rw [h1, h2, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hne : i ≠ last := (Finset.mem_erase.mp hi).1
  have hlt : (i : ℕ) < n - 1 := by
    have hi2 := i.2
    have hval : (i : ℕ) ≠ n - 1 := fun h ↦ hne (Fin.ext h)
    omega
  simp [f2, hlt]

/-- Intertwining identity `A * S_diag = S_diag * A_a` for `n ≥ 1`. -/
theorem simpleMonomialMatrix_mul_similarityDiagMatrix {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (a : Fin n → R) :
    simpleMonomialMatrix a * similarityDiagMatrix a =
      similarityDiagMatrix a * companionSimpleMonomial n (∏ i : Fin n, a i) := by
  have hpos : 0 < n := NeZero.pos n
  ext i j
  rw [similarityDiagMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    simpleMonomialMatrix_apply, companionSimpleMonomial_eq_simpleMonomialMatrix,
    simpleMonomialMatrix_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases hi : i = TauCeti.cyclicShiftPerm n j
  · subst hi
    rw [ite_eq_left rfl, ite_eq_left rfl]
    by_cases hj : j.1 + 1 < n
    · have hj_ne : j ≠ ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hperm : (TauCeti.cyclicShiftPerm n j : ℕ) = j.1 + 1 := by
        rw [TauCeti.cyclicShiftPerm_apply_val, Nat.mod_eq_of_lt hj]
      rw [Function.update_of_ne hj_ne, mul_one, hperm]
      exact prefixProd_succ a hj
    · have hj_eq : j = ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      subst hj_eq
      have hperm0 :
          (TauCeti.cyclicShiftPerm n ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩ : ℕ) = 0 := by
        rw [TauCeti.cyclicShiftPerm_apply_val]
        dsimp only
        rw [Nat.sub_add_cancel hpos, Nat.mod_self]
      rw [Function.update_self, hperm0]
      have hprod0 : (∏ k : Fin n, if (k : ℕ) < 0 then a k else (1 : R)) = 1 := by simp
      rw [hprod0, one_mul]
      exact prefixProd_last_mul a
  · rw [ite_eq_right hi, ite_eq_right hi]

/-- Intertwining identity `A * S' = S' * A_a` for the corrected shifted matrix
`S' = similarityShiftMatrix a`. -/
theorem simpleMonomialMatrix_mul_similarityShiftMatrix {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (a : Fin n → R) :
    simpleMonomialMatrix a * similarityShiftMatrix a =
      similarityShiftMatrix a * companionSimpleMonomial n (∏ i : Fin n, a i) := by
  rw [similarityShiftMatrix_def, ← Matrix.mul_assoc, simpleMonomialMatrix_mul_similarityDiagMatrix,
    Matrix.mul_assoc]

/-- `similarityDiagMatrix a` is invertible whenever all `a i ≠ 0` over a field `F`. -/
theorem isUnit_det_similarityDiagMatrix {F : Type*} [Field F] {n : ℕ} (a : Fin n → F)
    (ha : ∀ i, a i ≠ 0) :
    IsUnit (similarityDiagMatrix a).det := by
  rw [similarityDiagMatrix_def, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro k _
  rw [Finset.prod_ne_zero_iff]
  intro i _
  split_ifs
  · exact ha i
  · exact one_ne_zero

/-- `similarityShiftMatrix a` is invertible whenever all `a i ≠ 0` over a field `F` (`n ≥ 1`). -/
theorem isUnit_det_similarityShiftMatrix {F : Type*} [Field F] {n : ℕ} [NeZero n] (a : Fin n → F)
    (ha : ∀ i, a i ≠ 0) :
    IsUnit (similarityShiftMatrix a).det := by
  rw [similarityShiftMatrix_def, Matrix.det_mul]
  refine (isUnit_det_similarityDiagMatrix a ha).mul ?_
  rw [companionSimpleMonomial_eq_simpleMonomialMatrix]
  have hcomp : IsMonomialMatrix (simpleMonomialMatrix (Function.update (fun _ : Fin n ↦ (1 : F))
      ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ (∏ i, a i))) := by
    rw [isMonomialMatrix_simpleMonomialMatrix_iff]
    intro i
    by_cases hi : i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    · rw [hi, Function.update_self]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha j
    · rw [Function.update_of_ne hi]
      exact one_ne_zero
  exact hcomp.1

/-- Every nonsingular simple monomial matrix `simpleMonomialMatrix a` (`n ≥ 1`) is similar to
`companionSimpleMonomial n (∏ i, a i)`. -/
theorem exists_conj_simpleMonomialMatrix_eq_companionSimpleMonomial {F : Type*} [Field F] {n : ℕ}
    [NeZero n] (a : Fin n → F) (ha : ∀ i, a i ≠ 0) :
    ∃ S : Matrix (Fin n) (Fin n) F, IsUnit S.det ∧
      S⁻¹ * simpleMonomialMatrix a * S = companionSimpleMonomial n (∏ i : Fin n, a i) := by
  refine ⟨similarityDiagMatrix a, isUnit_det_similarityDiagMatrix a ha, ?_⟩
  have hinv := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_similarityDiagMatrix a ha)
  let _ : Invertible (similarityDiagMatrix a) := hinv.invertible
  rw [Matrix.mul_assoc, simpleMonomialMatrix_mul_similarityDiagMatrix, ← Matrix.mul_assoc,
    Matrix.inv_mul_of_invertible, Matrix.one_mul]

/-! ### Characteristic polynomial and Proposition 3 eigenvectors -/

/-- The paper's sign convention for matrix characteristic polynomial:
`signedMatrixCharpoly M = det (M - X • I)`. -/
noncomputable def signedMatrixCharpoly {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : R[X] :=
  (M.map C - Matrix.scalar (Fin n) X).det

/-- Defining equation for `signedMatrixCharpoly`. -/
theorem signedMatrixCharpoly_def {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    signedMatrixCharpoly M = (M.map C - Matrix.scalar (Fin n) X).det := by rfl

/-- Relation between `signedMatrixCharpoly M` and Mathlib's monic `M.charpoly`:
`signedMatrixCharpoly M = (-1)^n * M.charpoly`. -/
theorem signedMatrixCharpoly_eq_neg_one_pow_mul_charpoly {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    signedMatrixCharpoly M = (-1 : R[X]) ^ n * M.charpoly := by
  have hneg : M.map C - Matrix.scalar (Fin n) X = -(Matrix.scalar (Fin n) X - M.map C) := by
    rw [neg_sub]
  rw [signedMatrixCharpoly_def, hneg, Matrix.det_neg, Fintype.card_fin]
  rfl

/-- The paper's sign convention for an endomorphism's characteristic polynomial:
`signedCharpoly Φ = (-1)^(finrank R M) * Φ.charpoly`. -/
noncomputable def signedCharpoly {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (Φ : Module.End R M) : R[X] :=
  (-1 : R[X]) ^ Module.finrank R M * Φ.charpoly

/-- Defining equation for `signedCharpoly`. -/
theorem signedCharpoly_def {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (Φ : Module.End R M) :
    signedCharpoly Φ = (-1 : R[X]) ^ Module.finrank R M * Φ.charpoly := by rfl

/-- `signedCharpoly (Matrix.toLin' M) = signedMatrixCharpoly M`. -/
theorem signedCharpoly_toLin' {R : Type*} [CommRing R] [StrongRankCondition R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    signedCharpoly (Matrix.toLin' M) = signedMatrixCharpoly M := by
  rw [signedCharpoly_def, signedMatrixCharpoly_eq_neg_one_pow_mul_charpoly,
    Module.finrank_fin_fun, Matrix.charpoly_toLin']

/-- Over a field `F` (`n ≥ 1`, `∀ i, a i ≠ 0`), the characteristic polynomial of
`simpleMonomialMatrix a` equals `X ^ n - C (∏ i, a i)`. -/
theorem charpoly_simpleMonomialMatrix {F : Type*} [Field F] {n : ℕ} [NeZero n] (a : Fin n → F)
    (ha : ∀ i, a i ≠ 0) :
    (simpleMonomialMatrix a).charpoly = X ^ n - C (∏ i : Fin n, a i) := by
  have hdet := (isUnit_det_similarityDiagMatrix a ha).ne_zero
  have hchar : (simpleMonomialMatrix a).charpoly =
      (companionSimpleMonomial n (∏ i : Fin n, a i)).charpoly :=
    Matrix.charpoly_eq_of_mul_eq_mul hdet (simpleMonomialMatrix_mul_similarityDiagMatrix a)
  rw [hchar, companionSimpleMonomial_def]
  have hmon : (X ^ n - C (∏ i : Fin n, a i) : F[X]).Monic :=
    monic_X_pow_sub_C _ (NeZero.ne n)
  have hdeg : (X ^ n - C (∏ i : Fin n, a i) : F[X]).degree = (n : WithBot ℕ) := by
    rw [degree_X_pow_sub_C (NeZero.pos n)]
  exact Matrix.charpoly_companion hmon hdeg

/-- Signed characteristic polynomial of `simpleMonomialMatrix a`:
`det(A - x I) = (-1)^n (x^n - ∏ i, a i)`. -/
theorem signedMatrixCharpoly_simpleMonomialMatrix {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (a : Fin n → F) (ha : ∀ i, a i ≠ 0) :
    signedMatrixCharpoly (simpleMonomialMatrix a) =
      (-1 : F[X]) ^ n * (X ^ n - C (∏ i : Fin n, a i)) := by
  rw [signedMatrixCharpoly_eq_neg_one_pow_mul_charpoly, charpoly_simpleMonomialMatrix a ha]

/-- Candidate eigenvector `v(λ)` for `simpleMonomialMatrix a`:
coordinate `k` equals `(∏_{i < k} a_i) * λ^{n - 1 - k}`. -/
def eigenvectorVec {R : Type*} [CommSemiring R] {n : ℕ} (a : Fin n → R) (lam : R) :
    Fin n → R :=
  fun k : Fin n ↦ (∏ i : Fin n, if (i : ℕ) < (k : ℕ) then a i else 1) * lam ^ (n - 1 - (k : ℕ))

/-- Defining equation for `eigenvectorVec`. -/
theorem eigenvectorVec_def {R : Type*} [CommSemiring R] {n : ℕ} (a : Fin n → R) (lam : R) :
    eigenvectorVec a lam =
      fun k : Fin n ↦
        (∏ i : Fin n, if (i : ℕ) < (k : ℕ) then a i else 1) * lam ^ (n - 1 - (k : ℕ)) := by
  rfl

/-- Evaluation of `eigenvectorVec` at coordinate `k`. -/
@[simp, grind =]
theorem eigenvectorVec_apply {R : Type*} [CommSemiring R] {n : ℕ} (a : Fin n → R) (lam : R)
    (k : Fin n) :
    eigenvectorVec a lam k =
      (∏ i : Fin n, if (i : ℕ) < (k : ℕ) then a i else 1) * lam ^ (n - 1 - (k : ℕ)) := by
  rfl

/-- When `n ≥ 1` and all `a i ≠ 0`, `eigenvectorVec a lam ≠ 0`. -/
theorem eigenvectorVec_ne_zero {F : Type*} [Field F] {n : ℕ} [NeZero n] (a : Fin n → F)
    (ha : ∀ i, a i ≠ 0) (lam : F) :
    eigenvectorVec a lam ≠ 0 := by
  have hpos : 0 < n := NeZero.pos n
  intro h0
  have hlast := congrFun h0 ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩
  rw [eigenvectorVec_apply, Pi.zero_apply, Nat.sub_self, pow_zero, mul_one,
    Finset.prod_eq_zero_iff] at hlast
  obtain ⟨i, _, hi⟩ := hlast
  split_ifs at hi
  · exact ha i hi
  · exact one_ne_zero hi

/-- Whenever `lam ^ n = ∏ i, a i` (`n ≥ 1`),
`simpleMonomialMatrix a *ᵥ eigenvectorVec a lam = lam • eigenvectorVec a lam`. -/
theorem simpleMonomialMatrix_mulVec_eigenvectorVec {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (a : Fin n → R) {lam : R} (hlam : lam ^ n = ∏ i : Fin n, a i) :
    simpleMonomialMatrix a *ᵥ eigenvectorVec a lam = lam • eigenvectorVec a lam := by
  have hpos : 0 < n := NeZero.pos n
  ext k
  rw [simpleMonomialMatrix_mulVec, Pi.smul_apply, smul_eq_mul, eigenvectorVec_apply,
    eigenvectorVec_apply]
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · have hsymm : (TauCeti.cyclicShiftPerm n).symm k = ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
      refine Fin.ext ?_
      rw [TauCeti.cyclicShiftPerm_symm_apply_val, hk0, zero_add,
        Nat.mod_eq_of_lt (Nat.sub_lt hpos Nat.one_pos)]
    rw [hsymm, hk0, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one]
    have hpref : (∏ i : Fin n, if (i : ℕ) < 0 then a i else (1 : R)) = 1 := by simp
    rw [hpref, one_mul, prefixProd_last_mul a, ← hlam, ← pow_succ', Nat.sub_add_cancel hpos]
  · have hsymm : (TauCeti.cyclicShiftPerm n).symm k =
        ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ := by
      refine Fin.ext ?_
      rw [TauCeti.cyclicShiftPerm_symm_apply_val,
        show k.1 + (n - 1) = (k.1 - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hsymm]
    have hk_succ : (k.1 - 1) + 1 = k.1 := Nat.sub_add_cancel hkpos
    have hpref_k : a ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ *
        (∏ i : Fin n, if (i : ℕ) < k.1 - 1 then a i else (1 : R)) =
        ∏ i : Fin n, if (i : ℕ) < k.1 then a i else (1 : R) := by
      have h := prefixProd_succ a (k := k.1 - 1) (by omega)
      simpa only [hk_succ] using h
    have hpow : n - 1 - (k.1 - 1) = (n - 1 - k.1) + 1 := by
      have := k.2; omega
    dsimp only
    rw [hpow, pow_succ']
    calc
      a ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ *
          ((∏ i : Fin n, if i.1 < k.1 - 1 then a i else 1) * (lam * lam ^ (n - 1 - k.1)))
          = (a ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ *
              ∏ i : Fin n, if i.1 < k.1 - 1 then a i else 1) * (lam * lam ^ (n - 1 - k.1)) := by
            ring
      _ = (∏ i : Fin n, if i.1 < k.1 then a i else 1) * (lam * lam ^ (n - 1 - k.1)) := by
            rw [hpref_k]
      _ = lam * ((∏ i : Fin n, if i.1 < k.1 then a i else 1) * lam ^ (n - 1 - k.1)) := by
            ring

/-- For any eigenvalue `lam` of `simpleMonomialLin a` (`n ≥ 1`, `∀ i, a i ≠ 0`),
`lam ^ n = ∏ i, a i` and `eigenvectorVec a lam` is an associated eigenvector. -/
theorem hasEigenvector_simpleMonomialLin_of_hasEigenvalue {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (a : Fin n → F) (ha : ∀ i, a i ≠ 0) {lam : F}
    (hlam : (simpleMonomialLin a).HasEigenvalue lam) :
    lam ^ n = ∏ i : Fin n, a i ∧
      (simpleMonomialLin a).HasEigenvector lam (eigenvectorVec a lam) := by
  have hroot : (minpoly F (simpleMonomialLin a)).IsRoot lam :=
    Module.End.isRoot_of_hasEigenvalue hlam
  have hchar_root : (simpleMonomialLin a).charpoly.IsRoot lam :=
    hroot.dvd (LinearMap.minpoly_dvd_charpoly _)
  rw [simpleMonomialLin_def, Matrix.charpoly_toLin', charpoly_simpleMonomialMatrix a ha,
    Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hchar_root
  refine ⟨hchar_root, ?_, eigenvectorVec_ne_zero a ha lam⟩
  rw [Module.End.mem_eigenspace_iff, simpleMonomialLin_def, Matrix.toLin'_apply]
  exact simpleMonomialMatrix_mulVec_eigenvectorVec a hchar_root

/-! ### Cyclicity and minimal polynomial of `simpleMonomialLin a` -/

/-- For `k < n`, `(simpleMonomialLin a ^ k) (Pi.single 0 1)` is a scalar multiple of
`Pi.single ⟨k, hk⟩ 1` by the prefix product `∏_{i < k} a_i`. -/
theorem simpleMonomialLin_pow_single_zero {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (a : Fin n → R) {k : ℕ} (hk : k < n) :
    (simpleMonomialLin a ^ k) (Pi.single 0 (1 : R)) =
      (∏ i : Fin n, if (i : ℕ) < k then a i else 1) • Pi.single ⟨k, hk⟩ (1 : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_lt hk
    rw [pow_succ', mul_apply_eq_comp, ih hk_lt, map_smul, simpleMonomialLin_def,
      Matrix.toLin'_apply, simpleMonomialMatrix_mulVec_single, smul_smul]
    have hperm : TauCeti.cyclicShiftPerm n ⟨k, hk_lt⟩ = ⟨k + 1, hk⟩ := Fin.ext (by
      rw [TauCeti.cyclicShiftPerm_apply_val]; exact Nat.mod_eq_of_lt hk)
    rw [hperm, mul_comm, prefixProd_succ a hk]

/-- When `n ≥ 1` and all `a i ≠ 0`, `Pi.single 0 1` is a cyclic vector for
`simpleMonomialLin a`. -/
theorem isCyclicVector_simpleMonomialLin_zero {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (a : Fin n → F) (ha : ∀ i, a i ≠ 0) :
    (simpleMonomialLin a).IsCyclicVector (Pi.single 0 (1 : F)) := by
  rw [Module.End.isCyclicVector_iff_span_eq_top, eq_top_iff]
  intro x _
  have hx_sum : x = ∑ k : Fin n, x k • Pi.single k (1 : F) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  have hprod_ne : (∏ i : Fin n, if (i : ℕ) < k.1 then a i else (1 : F)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    split_ifs
    · exact ha i
    · exact one_ne_zero
  have hmem : (simpleMonomialLin a ^ k.1) (Pi.single 0 (1 : F)) ∈
      Submodule.span F (Set.range fun m : ℕ ↦ (simpleMonomialLin a ^ m) (Pi.single 0 (1 : F))) :=
    Submodule.subset_span ⟨k.1, rfl⟩
  rw [simpleMonomialLin_pow_single_zero a k.2] at hmem
  have hunit := Submodule.smul_mem _
    (x k * (∏ i : Fin n, if (i : ℕ) < k.1 then a i else (1 : F))⁻¹) hmem
  rw [smul_smul, mul_assoc, inv_mul_cancel₀ hprod_ne, mul_one] at hunit
  simpa using hunit

/-- When `n ≥ 1` and all `a i ≠ 0`, `simpleMonomialLin a` is a cyclic endomorphism. -/
theorem isCyclicEnd_simpleMonomialLin {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (a : Fin n → F) (ha : ∀ i, a i ≠ 0) :
    (simpleMonomialLin a).IsCyclicEnd :=
  (isCyclicVector_simpleMonomialLin_zero a ha).isCyclicEnd

/-- Minimal polynomial of `simpleMonomialLin a` (`n ≥ 1`, `∀ i, a i ≠ 0`) equals
`X ^ n - C (∏ i, a i)`. -/
theorem minpoly_simpleMonomialLin {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (a : Fin n → F) (ha : ∀ i, a i ≠ 0) :
    minpoly F (simpleMonomialLin a) = X ^ n - C (∏ i : Fin n, a i) := by
  rw [(isCyclicVector_simpleMonomialLin_zero a ha).minpoly_eq_charpoly, simpleMonomialLin_def,
    Matrix.charpoly_toLin', charpoly_simpleMonomialMatrix a ha]

end SimpleMonomial

end Papers.arxiv_2304_00398
