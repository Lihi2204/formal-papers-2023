module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimasa Matsuno, "Multiphase solutions
   and their reductions for a nonlocal nonlinear Schr\"odinger equation with focusing
   nonlinearity", arXiv:2302.05108 (v2), https://arxiv.org/abs/2302.05108v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Hirota Bilinear Operators and Bordered Determinant Identities

Defines the Hirota bilinear differential operators and bordered matrices used in the
bilinearization and determinantal analysis of the focusing nonlocal nonlinear
Schr\"odinger equation, and establishes Jacobi's derivative formula, bordered determinant
expansions, first-row replacement determinant identities, and Jacobi's complementary minor
identity.

## Main declarations

- `Papers.arxiv_2302_05108.hirotaDt`, `hirotaDx`, `hirotaDxx`: Hirota bilinear operators.
- `Papers.arxiv_2302_05108.borderedMatrixCorner`, `borderedMatrix`: singly bordered matrices.
- `Papers.arxiv_2302_05108.doubleBorderedMatrix`: doubly bordered matrix `D(a, b; c, d)`.
- `Papers.arxiv_2302_05108.hasDerivAt_det`, `deriv_det`: derivative of a matrix determinant.
- `Papers.arxiv_2302_05108.det_borderedMatrixCorner`, `det_borderedMatrix`: cofactor expansion of
  bordered determinants.
- `Papers.arxiv_2302_05108.det_doubleBorderedMatrix_mul_det`: Jacobi's complementary minor
  identity for doubly bordered determinants.
- `Papers.arxiv_2302_05108.det_updateRow_zero_eq_neg_det_borderedMatrix`: determinant of a
  matrix with its first row replaced, expressed as a negated bordered determinant.

## Source correspondence

- `preprintR.tex` (`arXiv:2302.05108v2`):
  Section 1.4 (`(1.8)`–`(1.10)`), Section 2.2.1 (`|G| = -|F(1; e_1)|`), and
  Appendix B (`(B.1)`–`(B.5)`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_05108

open Matrix Finset

public section

/-! ### Hirota bilinear operators `(1.10)` -/

/-- Hirota first-order temporal bilinear operator `D_t g · f = g_t f - g f_t`. -/
@[expose] def hirotaDt (g f gt ft : ℂ) : ℂ := gt * f - g * ft

theorem hirotaDt_def (g f gt ft : ℂ) : hirotaDt g f gt ft = gt * f - g * ft := rfl

/-- Hirota first-order spatial bilinear operator `D_x g · f = g_x f - g f_x`. -/
@[expose] def hirotaDx (g f gx fx : ℂ) : ℂ := gx * f - g * fx

theorem hirotaDx_def (g f gx fx : ℂ) : hirotaDx g f gx fx = gx * f - g * fx := rfl

/-- Hirota second-order spatial bilinear operator `D_x^2 g · f = g_xx f - 2 g_x f_x + g f_xx`. -/
@[expose] def hirotaDxx (g f gx fx gxx fxx : ℂ) : ℂ := gxx * f - 2 * gx * fx + g * fxx

theorem hirotaDxx_def (g f gx fx gxx fxx : ℂ) :
    hirotaDxx g f gx fx gxx fxx = gxx * f - 2 * gx * fx + g * fxx := rfl

/-! ### Bordered and doubly bordered matrices `(1.8)` -/

/-- Singly bordered `(n + 1) × (n + 1)` matrix with bottom row `a`, right column `b`, and
lower-right corner entry `z`. -/
def borderedMatrixCorner {R : Type*} {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) (z : R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases z a j)
      (fun i₀ ↦ Fin.lastCases (b i₀) (fun j₀ ↦ D i₀ j₀) j)
      i

/-- Standard singly bordered matrix `D(a; b)` with zero corner entry `(1.8)`. -/
def borderedMatrix {R : Type*} [Zero R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  borderedMatrixCorner D a b 0

@[simp]
theorem borderedMatrixCorner_castSucc_castSucc {R : Type*} {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) (z : R) (i j : Fin n) :
    borderedMatrixCorner D a b z i.castSucc j.castSucc = D i j := by
  simp [borderedMatrixCorner]

@[simp]
theorem borderedMatrixCorner_castSucc_last {R : Type*} {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) (z : R) (i : Fin n) :
    borderedMatrixCorner D a b z i.castSucc (Fin.last n) = b i := by
  simp [borderedMatrixCorner]

@[simp]
theorem borderedMatrixCorner_last_castSucc {R : Type*} {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) (z : R) (j : Fin n) :
    borderedMatrixCorner D a b z (Fin.last n) j.castSucc = a j := by
  simp [borderedMatrixCorner]

@[simp]
theorem borderedMatrixCorner_last_last {R : Type*} {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) (z : R) :
    borderedMatrixCorner D a b z (Fin.last n) (Fin.last n) = z := by
  simp [borderedMatrixCorner]

@[simp]
theorem borderedMatrix_apply_castSucc_castSucc {R : Type*} [Zero R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) (i j : Fin n) :
    borderedMatrix D a b i.castSucc j.castSucc = D i j :=
  borderedMatrixCorner_castSucc_castSucc D a b 0 i j

@[simp]
theorem borderedMatrix_apply_castSucc_last {R : Type*} [Zero R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) (i : Fin n) :
    borderedMatrix D a b i.castSucc (Fin.last n) = b i :=
  borderedMatrixCorner_castSucc_last D a b 0 i

@[simp]
theorem borderedMatrix_apply_last_castSucc {R : Type*} [Zero R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) (j : Fin n) :
    borderedMatrix D a b (Fin.last n) j.castSucc = a j :=
  borderedMatrixCorner_last_castSucc D a b 0 j

@[simp]
theorem borderedMatrix_apply_last_last {R : Type*} [Zero R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) :
    borderedMatrix D a b (Fin.last n) (Fin.last n) = 0 :=
  borderedMatrixCorner_last_last D a b 0

/-- Doubly bordered `(n + 2) × (n + 2)` matrix `D(a, b; c, d)` `(1.8)`. -/
@[expose] def doubleBorderedMatrix {R : Type*} [Zero R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b c d : Fin n → R) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  borderedMatrix
    (borderedMatrix D a c)
    (Fin.lastCases 0 b)
    (Fin.lastCases 0 d)

theorem doubleBorderedMatrix_def {R : Type*} [Zero R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b c d : Fin n → R) :
    doubleBorderedMatrix D a b c d =
      borderedMatrix
        (borderedMatrix D a c)
        (Fin.lastCases 0 b)
        (Fin.lastCases 0 d) := rfl

@[simp]
theorem doubleBorderedMatrix_castSucc_castSucc {R : Type*} [Zero R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b c d : Fin n → R) (i j : Fin n) :
    doubleBorderedMatrix D a b c d i.castSucc.castSucc j.castSucc.castSucc = D i j := by
  simp [doubleBorderedMatrix]

@[simp]
theorem doubleBorderedMatrix_castSucc_last_castSucc {R : Type*} [Zero R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b c d : Fin n → R) (i : Fin n) :
    doubleBorderedMatrix D a b c d i.castSucc.castSucc (Fin.last n).castSucc = c i := by
  simp [doubleBorderedMatrix]

@[simp]
theorem doubleBorderedMatrix_castSucc_last {R : Type*} [Zero R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b c d : Fin n → R) (i : Fin n) :
    doubleBorderedMatrix D a b c d i.castSucc.castSucc (Fin.last (n + 1)) = d i := by
  simp [doubleBorderedMatrix]

@[simp]
theorem doubleBorderedMatrix_last_castSucc_castSucc {R : Type*} [Zero R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b c d : Fin n → R) (j : Fin n) :
    doubleBorderedMatrix D a b c d (Fin.last n).castSucc j.castSucc.castSucc = a j := by
  simp [doubleBorderedMatrix]

@[simp]
theorem doubleBorderedMatrix_last_castSucc {R : Type*} [Zero R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b c d : Fin n → R) (j : Fin n) :
    doubleBorderedMatrix D a b c d (Fin.last (n + 1)) j.castSucc.castSucc = b j := by
  simp [doubleBorderedMatrix]

@[simp]
theorem doubleBorderedMatrix_corner_eq_zero {R : Type*} [Zero R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b c d : Fin n → R) (i j : Fin 2) :
    doubleBorderedMatrix D a b c d
      (Fin.natAdd n i) (Fin.natAdd n j) = 0 := by
  fin_cases i <;> fin_cases j
  · change doubleBorderedMatrix D a b c d (Fin.last n).castSucc (Fin.last n).castSucc = 0
    simp [doubleBorderedMatrix]
  · change doubleBorderedMatrix D a b c d (Fin.last n).castSucc (Fin.last (n + 1)) = 0
    simp [doubleBorderedMatrix]
  · change doubleBorderedMatrix D a b c d (Fin.last (n + 1)) (Fin.last n).castSucc = 0
    simp [doubleBorderedMatrix]
  · change doubleBorderedMatrix D a b c d (Fin.last (n + 1)) (Fin.last (n + 1)) = 0
    simp [doubleBorderedMatrix]

/-! ### Derivative of determinant `(B.1)` and Laplace rules `(B.4)` -/

/-- Derivative of the determinant of a `C¹` curve of complex matrices `(B.1)`:
`(d/ds) det M(s) = ∑ j, ∑ k, M'(s)_jk * M(s).adjugate k j`. -/
theorem hasDerivAt_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℂ} {M' : Matrix ι ι ℂ} {s₀ : ℝ}
    (hM : ∀ j k, HasDerivAt (fun s ↦ M s j k) (M' j k) s₀) :
    HasDerivAt (fun s ↦ (M s).det) (∑ j : ι, ∑ k : ι, M' j k * (M s₀).adjugate k j) s₀ := by
  have hdet_eq : (fun s ↦ (M s).det) =
      fun s ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i : ι, M s (σ i) i := by
    funext s; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  have hprod (σ : Equiv.Perm ι) :
      HasDerivAt (fun s ↦ ∏ i : ι, M s (σ i) i)
        (∑ k : ι, M' (σ k) k * ∏ j ∈ Finset.univ.erase k, M s₀ (σ j) j) s₀ := by
    have hgen : ∀ (S : Finset ι),
        HasDerivAt (fun s ↦ ∏ i ∈ S, M s (σ i) i)
          (∑ k ∈ S, M' (σ k) k * ∏ j ∈ S.erase k, M s₀ (σ j) j) s₀ := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using hasDerivAt_const s₀ (1 : ℂ)
      | @insert a S ha ih =>
        have hstep : (fun s ↦ ∏ i ∈ insert a S, M s (σ i) i) =
            fun s ↦ M s (σ a) a * ∏ i ∈ S, M s (σ i) i :=
          funext fun s ↦ Finset.prod_insert ha
        rw [hstep]
        have hmul := (hM (σ a) a).fun_mul ih
        convert hmul using 1
        rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : a ≠ k := fun h ↦ ha (h ▸ hk)
        rw [Finset.erase_insert_of_ne hne,
          Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
        ring
    exact hgen Finset.univ
  have hsum : HasDerivAt
      (fun s ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i : ι, M s (σ i) i)
      (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
        ∑ k : ι, M' (σ k) k * ∏ j ∈ Finset.univ.erase k, M s₀ (σ j) j) s₀ :=
    HasDerivAt.fun_sum fun σ _ ↦ (hprod σ).const_mul _
  rw [hdet_eq]
  convert hsum using 1
  calc
    ∑ j : ι, ∑ k : ι, M' j k * (M s₀).adjugate k j
      = ∑ k : ι, ∑ j : ι, M' j k * ((M s₀).updateRow j (Pi.single k 1)).det := by
          rw [Finset.sum_comm]
          simp_rw [Matrix.adjugate_apply]
    _ = ∑ k : ι, ∑ j : ι, M' j k *
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ k = j),
            (Equiv.Perm.sign σ : ℂ) * ∏ i ∈ Finset.univ.erase k, M s₀ (σ i) i := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          rw [Matrix.det_apply]
          have hterm (σ : Equiv.Perm ι) :
              (Equiv.Perm.sign σ •
                ∏ i : ι, ((M s₀).updateRow j (Pi.single k 1)) (σ i) i : ℂ) =
              if σ k = j then
                (Equiv.Perm.sign σ : ℂ) * ∏ i ∈ Finset.univ.erase k, M s₀ (σ i) i
              else 0 := by
            rw [Units.smul_def, zsmul_eq_mul,
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
            simp only [Matrix.updateRow_apply]
            by_cases hσ : σ k = j
            · simp only [hσ, ↓reduceIte, Pi.single_eq_same, one_mul]
              congr 1
              refine Finset.prod_congr rfl fun i hi ↦ ?_
              have hik : σ i ≠ j := hσ ▸ σ.injective.ne (Finset.ne_of_mem_erase hi)
              simp [hik]
            · simp only [hσ, ↓reduceIte]
              apply mul_eq_zero_of_right
              apply mul_eq_zero_of_right
              have hne_symm : k ≠ σ.symm j := fun h ↦ hσ (h ▸ Equiv.apply_symm_apply σ j)
              refine Finset.prod_eq_zero (Finset.mem_erase.mpr
                ⟨hne_symm.symm, Finset.mem_univ (σ.symm j)⟩) ?_
              simp only [Equiv.apply_symm_apply, ↓reduceIte]
              simp [hne_symm.symm]
          simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    _ = ∑ k : ι, ∑ σ : Equiv.Perm ι, M' (σ k) k *
          ((Equiv.Perm.sign σ : ℂ) * ∏ i ∈ Finset.univ.erase k, M s₀ (σ i) i) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_fiberwise (g := fun σ : Equiv.Perm ι ↦ σ k) (s := Finset.univ)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ hσ ↦ ?_
          have hσj : σ k = j := (Finset.mem_filter.mp hσ).2
          rw [hσj]
    _ = ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
          ∑ k : ι, M' (σ k) k * ∏ i ∈ Finset.univ.erase k, M s₀ (σ i) i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- `deriv` form of Jacobi's determinant derivative formula `(B.1)`. -/
theorem deriv_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℂ} {M' : Matrix ι ι ℂ} {s₀ : ℝ}
    (hM : ∀ j k, HasDerivAt (fun s ↦ M s j k) (M' j k) s₀) :
    deriv (fun s ↦ (M s).det) s₀ = ∑ j : ι, ∑ k : ι, M' j k * (M s₀).adjugate k j :=
  (hasDerivAt_det hM).deriv

/-- Row Laplace cofactor expansion `(B.4)` in terms of `Matrix.adjugate`:
`∑ l, D j l * D.adjugate l k = if j = k then D.det else 0`. -/
theorem sum_mul_adjugate_apply {R : Type*} [CommRing R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (j k : Fin n) :
    ∑ l : Fin n, D j l * D.adjugate l k = if j = k then D.det else 0 := by
  have h := congr_fun (congr_fun (Matrix.mul_adjugate D) j) k
  simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h

/-- Column Laplace cofactor expansion `(B.4)`:
`∑ l, D l j * D.adjugate k l = if k = j then D.det else 0`. -/
theorem sum_adjugate_mul_apply {R : Type*} [CommRing R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (k j : Fin n) :
    ∑ l : Fin n, D.adjugate k l * D l j = if k = j then D.det else 0 := by
  have h := congr_fun (congr_fun (Matrix.adjugate_mul D) k) j
  simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h

/-! ### Bordered determinant expansion `(B.2)` and Jacobi's identity `(B.3)` -/

private def sumFinOneEquiv (n : ℕ) : Fin n ⊕ Fin 1 ≃ Fin (n + 1) where
  toFun
    | Sum.inl i => i.castSucc
    | Sum.inr _ => Fin.last n
  invFun := Fin.lastCases (Sum.inr 0) Sum.inl
  left_inv x := by
    rcases x with i | j
    · simp
    · fin_cases j; simp
  right_inv i := Fin.lastCases (by simp) (fun j ↦ by simp) i

private def sumFinTwoEquiv (n : ℕ) : Fin n ⊕ Fin 2 ≃ Fin (n + 2) where
  toFun
    | Sum.inl i => i.castSucc.castSucc
    | Sum.inr 0 => (Fin.last n).castSucc
    | Sum.inr 1 => Fin.last (n + 1)
  invFun := Fin.lastCases (Sum.inr 1) (Fin.lastCases (Sum.inr 0) Sum.inl)
  left_inv x := by
    rcases x with i | j
    · simp
    · fin_cases j <;> simp
  right_inv i := by
    refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun k ↦ ?_) j) i
    · simp
    · simp
    · simp

/-- Bordered determinant cofactor expansion `(B.2)`:
`det (borderedMatrixCorner D a b z) = D.det * z - ∑ j, ∑ k, D.adjugate k j * b j * a k`. -/
theorem det_borderedMatrixCorner {R : Type*} [CommRing R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) (z : R) :
    (borderedMatrixCorner D a b z).det =
      D.det * z - ∑ j : Fin n, ∑ k : Fin n, D.adjugate k j * b j * a k := by
  let B : Matrix (Fin n) (Fin 1) R := of fun j _ ↦ b j
  let C : Matrix (Fin 1) (Fin n) R := of fun _ k ↦ a k
  let E : Matrix (Fin 1) (Fin 1) R := of fun _ _ ↦ z
  have hreidx :
      (borderedMatrixCorner D a b z).submatrix (sumFinOneEquiv n) (sumFinOneEquiv n) =
        Matrix.fromBlocks D B C E := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [sumFinOneEquiv]
    · fin_cases j; simp [sumFinOneEquiv, B]
    · fin_cases i; simp [sumFinOneEquiv, C]
    · fin_cases i; fin_cases j; simp [sumFinOneEquiv, E]
  have hdet_eq : (borderedMatrixCorner D a b z).det = (Matrix.fromBlocks D B C E).det := by
    rw [← hreidx, Matrix.det_submatrix_equiv_self]
  have hsylv := Matrix.det_borderedMinor D B C E (le_refl 1)
  simp only [Nat.sub_self, pow_zero, one_mul] at hsylv
  rw [hdet_eq, ← hsylv, Matrix.det_unique]
  change Matrix.borderedMinor D B C E 0 0 = _
  have hbm := congr_fun (congr_fun (Matrix.borderedMinor_eq_smul_sub_mul_adjugate_mul D B C E) 0) 0
  rw [hbm]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, E, of_apply, Matrix.mul_apply,
    B, C]
  congr 1
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Standard zero-corner bordered determinant expansion `(B.2)`:
`det (borderedMatrix D a b) = - ∑ j, ∑ k, D.adjugate k j * b j * a k`. -/
theorem det_borderedMatrix {R : Type*} [CommRing R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) :
    (borderedMatrix D a b).det =
      - ∑ j : Fin n, ∑ k : Fin n, D.adjugate k j * b j * a k := by
  simp [borderedMatrix, det_borderedMatrixCorner]

/-- Jacobi's complementary minor identity `(B.3)` for doubly bordered determinants over any
commutative ring:
`det D(a, b; c, d) * det D = det D(a; c) * det D(b; d) - det D(a; d) * det D(b; c)`. -/
theorem det_doubleBorderedMatrix_mul_det {R : Type*} [CommRing R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) (a b c d : Fin n → R) :
    (doubleBorderedMatrix D a b c d).det * D.det =
      (borderedMatrix D a c).det * (borderedMatrix D b d).det -
        (borderedMatrix D a d).det * (borderedMatrix D b c).det := by
  let B : Matrix (Fin n) (Fin 2) R := of fun i j ↦ if j = 0 then c i else d i
  let C : Matrix (Fin 2) (Fin n) R := of fun i j ↦ if i = 0 then a j else b j
  have hreidx :
      (doubleBorderedMatrix D a b c d).submatrix (sumFinTwoEquiv n) (sumFinTwoEquiv n) =
        Matrix.fromBlocks D B C 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [sumFinTwoEquiv]
    · fin_cases j <;> simp [sumFinTwoEquiv, B]
    · fin_cases i <;> simp [sumFinTwoEquiv, C]
    · fin_cases i <;> fin_cases j <;> simp [sumFinTwoEquiv, doubleBorderedMatrix]
  have hdet_eq : (doubleBorderedMatrix D a b c d).det = (Matrix.fromBlocks D B C 0).det := by
    rw [← hreidx, Matrix.det_submatrix_equiv_self]
  have hsylv := Matrix.det_borderedMinor D B C (0 : Matrix (Fin 2) (Fin 2) R) (by decide : 1 ≤ 2)
  have hpow : (2 : ℕ) - 1 = 1 := rfl
  rw [hpow, pow_one] at hsylv
  rw [hdet_eq, mul_comm, ← hsylv, Matrix.det_fin_two]
  have hentry (i j : Fin 2) :
      Matrix.borderedMinor D B C (0 : Matrix (Fin 2) (Fin 2) R) i j =
        (borderedMatrix D (if i = 0 then a else b) (if j = 0 then c else d)).det := by
    rw [Matrix.borderedMinor_apply]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    · let B' : Matrix (Fin n) (Fin 1) R := of fun r _ ↦ if j = 0 then c r else d r
      let C' : Matrix (Fin 1) (Fin n) R := of fun _ s ↦ if i = 0 then a s else b s
      have h1 : of (fun r (_ : Fin 1) ↦ B r j) = B' := by ext r _; simp [B, B']
      have h2 : of (fun (_ : Fin 1) s ↦ C i s) = C' := by ext _ s; simp [C, C']
      have hreidx' :
          (borderedMatrix D (if i = 0 then a else b) (if j = 0 then c else d)).submatrix
            (sumFinOneEquiv n) (sumFinOneEquiv n) =
            Matrix.fromBlocks D B' C' 0 := by
        ext r s
        rcases r with r | r <;> rcases s with s | s
        · simp [sumFinOneEquiv]
        · fin_cases s; simp [sumFinOneEquiv, B', hj]
        · fin_cases r; simp [sumFinOneEquiv, C', hi]
        · fin_cases r; fin_cases s; simp [sumFinOneEquiv]
      rw [h1, h2]
      have h0 : (of fun (_ _ : Fin 1) ↦ (0 : Matrix (Fin 2) (Fin 2) R) i j) = 0 := by
        ext _ _; simp
      rw [h0, ← hreidx', Matrix.det_submatrix_equiv_self]
  rw [hentry 0 0, hentry 1 1, hentry 0 1, hentry 1 0]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h10, ↓reduceIte]

/-- Determinant of a matrix with its first row replaced by `a` equals the negated singly bordered
determinant `det D(a; e_1)` (`|G| = -|F(1; e_1)|` in Section 2.2.1). -/
theorem det_updateRow_zero_eq_neg_det_borderedMatrix {R : Type*} [CommRing R] {m : ℕ}
    (D : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (a : Fin (m + 1) → R) :
    (D.updateRow 0 a).det = -(borderedMatrix D a (Pi.single 0 1)).det := by
  have hlin : ∀ (S : Finset (Fin (m + 1))),
      (D.updateRow 0 (∑ k ∈ S, a k • Pi.single k 1)).det =
        ∑ k ∈ S, a k * (D.updateRow 0 (Pi.single k 1)).det := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero 0 (fun j ↦ by simp)
    | @insert k S hk ih =>
      rw [Finset.sum_insert hk, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
        ih, Finset.sum_insert hk]
  have ha : (∑ k : Fin (m + 1), a k • Pi.single k (1 : R)) = a := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← ha]
  rw [hlin Finset.univ, det_borderedMatrix, neg_neg, Finset.sum_comm]
  simp [Pi.single_apply, Matrix.adjugate_apply, mul_comm]

end

end Papers.arxiv_2302_05108
