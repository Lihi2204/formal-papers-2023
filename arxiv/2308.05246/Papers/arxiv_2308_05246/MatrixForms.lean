module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Asrorov, U. Bekbaev, I. Rakhimov,
   "Classification of Frobenius algebra structures on two-dimensional vector space over any base
   field", arXiv:2308.05246, https://arxiv.org/abs/2308.05246. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Papers.arxiv_2308_05246.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix Representation and Congruence Covariance of Frobenius Forms

Formalizes the matrix-of-structure-constants Kronecker characterization of associative bilinear
forms in arbitrary finite dimension `n`, its two-dimensional monomial expansion and eight-equation
system, covariance under `GL (Fin 2) F` basis changes and `gᵀ S g` matrix congruence, reduction of
arbitrary two-dimensional algebra-form pairs to structure-constants pairs, and non-vacuity and
associativity witnesses for `arXiv:2308.05246`, proved under standard Lean axioms.

## Main declarations

- General `Fin n` Kronecker characterization: `kronVec`, `structConstMatrix`,
  `repr_mul_eq_structConstMatrix_mulVec`, `bilinForm_mul_left_eq_kron`,
  `bilinForm_mul_right_eq_kron`, `kronecker_assoc_iff_bilin_assoc`,
  `isFrobeniusPair_iff_kronecker`, `kronecker_assoc_iff_entries`.
- Two-dimensional polynomial expansions and Frobenius equations: `bilinOfMatrix_mul_left_eq_kron`,
  `bilinOfMatrix_mul_right_eq_kron`, `bilinOfMatrix_mul_left_poly`,
  `bilinOfMatrix_mul_right_poly`, `form2Cond_iff_sub_eq_zero`, `kronecker_iff_form2`,
  `frobenius_eq_iff_form2`, `isFrobeniusPair_structMatrix_iff`,
  `isFrobeniusPair_structMatrix_iff_of_assoc`.
- `GL (Fin 2) F` covariance and pair equivalence: `coords_changeBasisAlgEquiv_symm`,
  `bilinOfMatrix_changeBasis_congMat`, `changeBasisPairEquiv`, `form2Cond_changeBasis_congMat`,
  `pairEquiv_structMatrix_iff`, `pairEquiv_structMatrix_self_iff`,
  `algPairCong_iff_nonempty_pairEquiv`, `algPairOrbit_iff_nonempty_pairEquiv`,
  `exists_pairEquiv_structMatrix`.
- Non-vacuity and associativity witnesses: `exFrobUnitalMat`, `exFrobUnitalForm`,
  `exFrobUnital_isFrobeniusPair`, `exFrobUnital_not_isFrobeniusPair_id`, `exNonAssocMat`,
  `exNonAssocForm`, `exNonAssoc_nondegenerate_and_form2_not_isFrobeniusPair`.

## Source correspondence

- `main.tex` Section 2: Lemma 2.1 (`FA`)
  (`kronecker_assoc_iff_bilin_assoc`, `isFrobeniusPair_iff_kronecker`,
  `kronecker_assoc_iff_entries`), Equations (2.2)–(2.3) (`Form`–`Form2`)
  (`bilinOfMatrix_mul_left_poly`, `bilinOfMatrix_mul_right_poly`, `form2Cond_iff_sub_eq_zero`,
  `kronecker_iff_form2`, `frobenius_eq_iff_form2`), and `GL(2, F)` pair congruence
  (`pairEquiv_structMatrix_iff`, `exists_pairEquiv_structMatrix`).
-/

public section
namespace Papers.arxiv_2308_05246

open scoped Matrix
open TwoDimAlgebra TwoDimAlgebra.StructMatrix

/-! ### General `Fin n` Kronecker characterization of Frobenius associativity -/

section GeneralFinN
section CommRing
variable {n : ℕ} {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- The Kronecker product coordinate vector `(i, j) ↦ x i * y j` on `Fin n × Fin n`. -/
def kronVec {m : ℕ} {S : Type*} [Mul S] (x y : Fin m → S) : Fin m × Fin m → S :=
  fun p ↦ x p.1 * y p.2
theorem kronVec_def {m : ℕ} {S : Type*} [Mul S] (x y : Fin m → S) :
    kronVec x y = fun p ↦ x p.1 * y p.2 := by rfl
@[simp, grind =] theorem kronVec_apply {m : ℕ} {S : Type*} [Mul S] (x y : Fin m → S)
    (p : Fin m × Fin m) : kronVec x y p = x p.1 * y p.2 := by rfl

private theorem kronVec_single_one (i j : Fin n) :
    kronVec (Pi.single i (1 : R)) (Pi.single j (1 : R)) = Pi.single (i, j) 1 := by
  ext ⟨a, b⟩
  by_cases ha : a = i <;> by_cases hb : b = j <;> simp [kronVec_apply, Prod.mk.injEq, ha, hb]
private theorem sum_pi_single_one_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι)
    (f : ι → R) : (∑ x : ι, (Pi.single a 1 : ι → R) x * f x) = f a := by
  rw [Fintype.sum_eq_single a (fun x hx ↦ by simp [hx])]; simp
private theorem sum_mul_pi_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι)
    (f : ι → R) : (∑ x : ι, f x * (Pi.single a 1 : ι → R) x) = f a := by
  rw [Fintype.sum_eq_single a (fun x hx ↦ by simp [hx])]; simp

/-- The `n × n²` matrix of structure constants of `A` with respect to a basis `b`, with entry
`(k, (i, j))` equal to the `k`-th coordinate of `b i * b j`. -/
noncomputable def structConstMatrix (b : Module.Basis (Fin n) R A) :
    Matrix (Fin n) (Fin n × Fin n) R := Matrix.of fun k p ↦ b.repr (b p.1 * b p.2) k
theorem structConstMatrix_def (b : Module.Basis (Fin n) R A) :
    structConstMatrix b = Matrix.of fun k p ↦ b.repr (b p.1 * b p.2) k := by rfl
@[simp, grind =] theorem structConstMatrix_apply (b : Module.Basis (Fin n) R A) (k : Fin n)
    (p : Fin n × Fin n) : structConstMatrix b k p = b.repr (b p.1 * b p.2) k := by rfl

/-- Coordinate formula `b.repr (u * v) = A (x ⊗ y)` for multiplication in a finite basis `b`. -/
theorem repr_mul_eq_structConstMatrix_mulVec [IsScalarTower R A A] [SMulCommClass R A A]
    (b : Module.Basis (Fin n) R A) (u v : A) :
    (b.repr (u * v) : Fin n → R) = structConstMatrix b *ᵥ kronVec (b.repr u) (b.repr v) := by
  ext k; conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [Finset.mul_sum, mul_smul_comm, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, structConstMatrix_apply, kronVec_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Matrix identity `σ (u * v) w = (xᵀ ⊗ yᵀ) Aᵀ S z` for any `n`-dimensional algebra basis `b`. -/
theorem bilinForm_mul_left_eq_kron [IsScalarTower R A A] [SMulCommClass R A A]
    (b : Module.Basis (Fin n) R A) (σ : LinearMap.BilinForm R A) (u v w : A) :
    σ (u * v) w = kronVec (b.repr u) (b.repr v) ⬝ᵥ
        (((structConstMatrix b)ᵀ * LinearMap.BilinForm.toMatrix b σ) *ᵥ b.repr w) := by
  rw [LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b σ (u * v) w,
    repr_mul_eq_structConstMatrix_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    ← Matrix.dotProduct_mulVec]

/-- Matrix identity `σ u (v * w) = xᵀ S A (y ⊗ z)` for any `n`-dimensional algebra basis `b`. -/
theorem bilinForm_mul_right_eq_kron [IsScalarTower R A A] [SMulCommClass R A A]
    (b : Module.Basis (Fin n) R A) (σ : LinearMap.BilinForm R A) (u v w : A) :
    σ u (v * w) = b.repr u ⬝ᵥ ((LinearMap.BilinForm.toMatrix b σ * structConstMatrix b) *ᵥ
        kronVec (b.repr v) (b.repr w)) := by
  rw [LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b σ u (v * w),
    repr_mul_eq_structConstMatrix_mulVec, Matrix.mulVec_mulVec]

/-- A bilinear form `σ` on an `n`-dimensional algebra with basis `b` satisfies
`σ (u * v) w = σ u (v * w)` iff `(xᵀ ⊗ yᵀ) Aᵀ S z = xᵀ S A (y ⊗ z)` holds for all `x, y, z`. -/
theorem kronecker_assoc_iff_bilin_assoc [IsScalarTower R A A] [SMulCommClass R A A]
    (b : Module.Basis (Fin n) R A) (σ : LinearMap.BilinForm R A) :
    (∀ x y z : Fin n → R,
        kronVec x y ⬝ᵥ (((structConstMatrix b)ᵀ * LinearMap.BilinForm.toMatrix b σ) *ᵥ z) =
          x ⬝ᵥ ((LinearMap.BilinForm.toMatrix b σ * structConstMatrix b) *ᵥ kronVec y z)) ↔
      ∀ u v w : A, σ (u * v) w = σ u (v * w) := by
  have hrepr (x : Fin n → R) : (b.repr (∑ i : Fin n, x i • b i) : Fin n → R) = x := by
    ext k; simp [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]
  refine ⟨fun h u v w ↦ ?_, fun h x y z ↦ ?_⟩
  · rw [bilinForm_mul_left_eq_kron b, bilinForm_mul_right_eq_kron b]
    exact h (b.repr u) (b.repr v) (b.repr w)
  · have hu := h (∑ i, x i • b i) (∑ i, y i • b i) (∑ i, z i • b i)
    rwa [bilinForm_mul_left_eq_kron b, bilinForm_mul_right_eq_kron b, hrepr, hrepr, hrepr] at hu

/-- Equivalence between the universal Kronecker identity `(xᵀ ⊗ yᵀ) Mᵀ S z = xᵀ S M (y ⊗ z)` for
an `n × n²` matrix `M` and `n × n` matrix `S` and the `n³` entrywise bilinear equations. -/
theorem kronecker_assoc_iff_entries (M : Matrix (Fin n) (Fin n × Fin n) R)
    (S : Matrix (Fin n) (Fin n) R) :
    (∀ x y z : Fin n → R,
        kronVec x y ⬝ᵥ ((Mᵀ * S) *ᵥ z) = x ⬝ᵥ ((S * M) *ᵥ kronVec y z)) ↔
      ∀ i j q : Fin n, (∑ k : Fin n, M k (i, j) * S k q) = ∑ k : Fin n, S i k * M k (j, q) := by
  refine ⟨fun h i j q ↦ ?_, fun h x y z ↦ ?_⟩
  · have hijq := h (Pi.single i 1) (Pi.single j 1) (Pi.single q 1)
    rw [kronVec_single_one, kronVec_single_one] at hijq
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      sum_pi_single_one_mul, sum_mul_pi_single_one] at hijq
    exact hijq
  · simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, kronVec_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    trans ∑ i : Fin n, ∑ j : Fin n, ∑ q : Fin n,
        x i * y j * (∑ k : Fin n, M k (i, j) * S k q) * z q
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    · symm
      trans ∑ i : Fin n, ∑ j : Fin n, ∑ q : Fin n,
          x i * y j * (∑ k : Fin n, S i k * M k (j, q)) * z q
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun q _ ↦ by rw [h i j q]

end CommRing

section Field
variable {n : ℕ} {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- Characterization of Frobenius pairs on an `n`-dimensional algebra with basis `b` via the
Kronecker matrix identity `(xᵀ ⊗ yᵀ) Aᵀ S z = xᵀ S A (y ⊗ z)`. -/
theorem isFrobeniusPair_iff_kronecker (b : Module.Basis (Fin n) F A)
    (σ : LinearMap.BilinForm F A) :
    IsFrobeniusPair σ ↔
      (∀ u v w : A, (u * v) * w = u * (v * w)) ∧ (LinearMap.BilinForm.toMatrix b σ).det ≠ 0 ∧
      ∀ x y z : Fin n → F,
        kronVec x y ⬝ᵥ (((structConstMatrix b)ᵀ * LinearMap.BilinForm.toMatrix b σ) *ᵥ z) =
          x ⬝ᵥ ((LinearMap.BilinForm.toMatrix b σ * structConstMatrix b) *ᵥ kronVec y z) := by
  rw [isFrobeniusPair_iff, LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b,
    kronecker_assoc_iff_bilin_assoc b σ]

end Field
end GeneralFinN

/-! ### Two-dimensional matrix representation and the eight bilinear equations -/

section StructMatrixForms

section CommRing
variable {F : Type*} [CommRing F]

omit [CommRing F] in
private theorem coords_mkVec_fin2 (M : StructMatrix F) (v : Fin 2 → F) :
    M.coords (M.mkVec (v 0) (v 1)) = v := by ext i; fin_cases i <;> simp

/-- Explicit expansion of `σ (u * v) w = (xᵀ ⊗ yᵀ) Aᵀ S z` in the standard basis `(e₁, e₂)`. -/
theorem bilinOfMatrix_mul_left_eq_kron (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F)
    (u v w : M.Alg) : bilinOfMatrix M S (u * v) w =
      kronPairVec (M.coords u) (M.coords v) ⬝ᵥ ((M.toMatrix2x4ᵀ * S) *ᵥ M.coords w) := by
  rw [bilinOfMatrix_eq_dotProduct_mulVec, coords_mul_eq_toMatrix2x4_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec]

/-- Explicit expansion of `σ u (v * w) = xᵀ S A (y ⊗ z)` in the standard basis `(e₁, e₂)`. -/
theorem bilinOfMatrix_mul_right_eq_kron (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F)
    (u v w : M.Alg) : bilinOfMatrix M S u (v * w) =
      M.coords u ⬝ᵥ ((S * M.toMatrix2x4) *ᵥ kronPairVec (M.coords v) (M.coords w)) := by
  rw [bilinOfMatrix_eq_dotProduct_mulVec, coords_mul_eq_toMatrix2x4_mulVec, Matrix.mulVec_mulVec]

/-- Polynomial expansion of `(xᵀ ⊗ yᵀ) Aᵀ S z` in the eight monomials `xᵢ yⱼ zₖ`. -/
theorem bilinOfMatrix_mul_left_poly (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F)
    (u v w : M.Alg) : bilinOfMatrix M S (u * v) w =
      (M.α₁ * S 0 0 + M.β₁ * S 1 0) * (u.fst * v.fst * w.fst) +
      (M.α₂ * S 0 0 + M.β₂ * S 1 0) * (u.fst * v.snd * w.fst) +
      (M.α₃ * S 0 0 + M.β₃ * S 1 0) * (u.snd * v.fst * w.fst) +
      (M.α₄ * S 0 0 + M.β₄ * S 1 0) * (u.snd * v.snd * w.fst) +
      (M.α₁ * S 0 1 + M.β₁ * S 1 1) * (u.fst * v.fst * w.snd) +
      (M.α₂ * S 0 1 + M.β₂ * S 1 1) * (u.fst * v.snd * w.snd) +
      (M.α₃ * S 0 1 + M.β₃ * S 1 1) * (u.snd * v.fst * w.snd) +
      (M.α₄ * S 0 1 + M.β₄ * S 1 1) * (u.snd * v.snd * w.snd) := by
  simp only [bilinOfMatrix_apply, mul_fst, mul_snd]; ring

/-- Polynomial expansion of `xᵀ S A (y ⊗ z)` in the eight monomials `xᵢ yⱼ zₖ`. -/
theorem bilinOfMatrix_mul_right_poly (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F)
    (u v w : M.Alg) : bilinOfMatrix M S u (v * w) =
      (M.α₁ * S 0 0 + M.β₁ * S 0 1) * (u.fst * v.fst * w.fst) +
      (M.α₃ * S 0 0 + M.β₃ * S 0 1) * (u.fst * v.snd * w.fst) +
      (M.α₁ * S 1 0 + M.β₁ * S 1 1) * (u.snd * v.fst * w.fst) +
      (M.α₃ * S 1 0 + M.β₃ * S 1 1) * (u.snd * v.snd * w.fst) +
      (M.α₂ * S 0 0 + M.β₂ * S 0 1) * (u.fst * v.fst * w.snd) +
      (M.α₄ * S 0 0 + M.β₄ * S 0 1) * (u.fst * v.snd * w.snd) +
      (M.α₂ * S 1 0 + M.β₂ * S 1 1) * (u.snd * v.fst * w.snd) +
      (M.α₄ * S 1 0 + M.β₄ * S 1 1) * (u.snd * v.snd * w.snd) := by
  simp only [bilinOfMatrix_apply, mul_fst, mul_snd]; ring

/-- Uncancelled difference form of the eight Frobenius-form equations. -/
theorem form2Cond_iff_sub_eq_zero (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F) :
    form2Cond M S ↔
      M.α₁ * S 0 0 + M.β₁ * S 1 0 - M.α₁ * S 0 0 - M.β₁ * S 0 1 = 0 ∧
      M.α₂ * S 0 0 + M.β₂ * S 1 0 - M.α₃ * S 0 0 - M.β₃ * S 0 1 = 0 ∧
      M.α₃ * S 0 0 + M.β₃ * S 1 0 - M.α₁ * S 1 0 - M.β₁ * S 1 1 = 0 ∧
      M.α₄ * S 0 0 + M.β₄ * S 1 0 - M.α₃ * S 1 0 - M.β₃ * S 1 1 = 0 ∧
      M.α₁ * S 0 1 + M.β₁ * S 1 1 - M.α₂ * S 0 0 - M.β₂ * S 0 1 = 0 ∧
      M.α₂ * S 0 1 + M.β₂ * S 1 1 - M.α₄ * S 0 0 - M.β₄ * S 0 1 = 0 ∧
      M.α₃ * S 0 1 + M.β₃ * S 1 1 - M.α₂ * S 1 0 - M.β₂ * S 1 1 = 0 ∧
      M.α₄ * S 0 1 + M.β₄ * S 1 1 - M.α₄ * S 1 0 - M.β₄ * S 1 1 = 0 := by
  rw [form2Cond_iff]; refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨by linear_combination h1,
    by linear_combination h2, by linear_combination h3, by linear_combination h4,
    by linear_combination h5, by linear_combination h6, by linear_combination h7,
    by linear_combination h8⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨by linear_combination h1,
    by linear_combination h2, by linear_combination h3, by linear_combination h4,
    by linear_combination h5, by linear_combination h6, by linear_combination h7,
    by linear_combination h8⟩⟩

/-- The two-dimensional Kronecker matrix condition `(xᵀ ⊗ yᵀ) Aᵀ S z = xᵀ S A (y ⊗ z)` is
equivalent to `form2Cond M S`. -/
theorem kronecker_iff_form2 (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F) :
    (∀ x y z : Fin 2 → F, kronPairVec x y ⬝ᵥ ((M.toMatrix2x4ᵀ * S) *ᵥ z) =
        x ⬝ᵥ ((S * M.toMatrix2x4) *ᵥ kronPairVec y z)) ↔ form2Cond M S := by
  have hlhs (x y z : Fin 2 → F) : kronPairVec x y ⬝ᵥ ((M.toMatrix2x4ᵀ * S) *ᵥ z) =
      bilinOfMatrix M S (M.mkVec (x 0) (x 1) * M.mkVec (y 0) (y 1)) (M.mkVec (z 0) (z 1)) := by
    rw [bilinOfMatrix_mul_left_eq_kron, coords_mkVec_fin2, coords_mkVec_fin2, coords_mkVec_fin2]
  have hrhs (x y z : Fin 2 → F) : x ⬝ᵥ ((S * M.toMatrix2x4) *ᵥ kronPairVec y z) =
      bilinOfMatrix M S (M.mkVec (x 0) (x 1)) (M.mkVec (y 0) (y 1) * M.mkVec (z 0) (z 1)) := by
    rw [bilinOfMatrix_mul_right_eq_kron, coords_mkVec_fin2, coords_mkVec_fin2, coords_mkVec_fin2]
  refine ⟨fun h ↦ ?_, fun h x y z ↦ ?_⟩
  · let e0 : Fin 2 → F := ![1, 0]; let e1 : Fin 2 → F := ![0, 1]
    have h000 := h e0 e0 e0; have h010 := h e0 e1 e0
    have h100 := h e1 e0 e0; have h110 := h e1 e1 e0
    have h001 := h e0 e0 e1; have h011 := h e0 e1 e1
    have h101 := h e1 e0 e1; have h111 := h e1 e1 e1
    simp only [hlhs, hrhs, bilinOfMatrix_mul_left_poly, bilinOfMatrix_mul_right_poly,
      mkVec_fst, mkVec_snd, e0, e1, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      at h000 h010 h100 h110 h001 h011 h101 h111
    rw [form2Cond_iff]
    exact ⟨by linear_combination h000, by linear_combination h010, by linear_combination h100,
      by linear_combination h110, by linear_combination h001, by linear_combination h011,
      by linear_combination h101, by linear_combination h111⟩
  · rw [form2Cond_iff] at h; rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rw [hlhs, hrhs, bilinOfMatrix_mul_left_poly, bilinOfMatrix_mul_right_poly]
    simp only [mkVec_fst, mkVec_snd]
    linear_combination (x 0 * y 0 * z 0) * h1 + (x 0 * y 1 * z 0) * h2 +
      (x 1 * y 0 * z 0) * h3 + (x 1 * y 1 * z 0) * h4 + (x 0 * y 0 * z 1) * h5 +
      (x 0 * y 1 * z 1) * h6 + (x 1 * y 0 * z 1) * h7 + (x 1 * y 1 * z 1) * h8

/-- Associativity of the bilinear form `bilinOfMatrix M S` with respect to multiplication on
`M.Alg` holds if and only if `form2Cond M S` holds. -/
theorem frobenius_eq_iff_form2 (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F) :
    (∀ u v w : M.Alg, bilinOfMatrix M S (u * v) w = bilinOfMatrix M S u (v * w)) ↔
      form2Cond M S := by
  rw [← kronecker_iff_form2]; refine ⟨fun h x y z ↦ ?_, fun h u v w ↦ ?_⟩
  · have hu := h (M.mkVec (x 0) (x 1)) (M.mkVec (y 0) (y 1)) (M.mkVec (z 0) (z 1))
    rwa [bilinOfMatrix_mul_left_eq_kron, bilinOfMatrix_mul_right_eq_kron,
      coords_mkVec_fin2, coords_mkVec_fin2, coords_mkVec_fin2] at hu
  · rw [bilinOfMatrix_mul_left_eq_kron, bilinOfMatrix_mul_right_eq_kron]
    exact h (M.coords u) (M.coords v) (M.coords w)

end CommRing

section Field
variable {F : Type*} [Field F]

/-- Characterization of when `(M.Alg, bilinOfMatrix M S)` is a Frobenius pair. -/
theorem isFrobeniusPair_structMatrix_iff (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F) :
    IsFrobeniusPair (bilinOfMatrix M S) ↔
      (∀ x y z : M.Alg, (x * y) * z = x * (y * z)) ∧ S.det ≠ 0 ∧ form2Cond M S := by
  rw [isFrobeniusPair_iff, bilinOfMatrix_nondegenerate_iff, frobenius_eq_iff_form2]

/-- For an associative structure-constants matrix `M`, `(M.Alg, bilinOfMatrix M S)` is a
Frobenius pair (without requiring unitality) iff `S.det ≠ 0` and `form2Cond M S`. -/
theorem isFrobeniusPair_structMatrix_iff_of_assoc (M : StructMatrix F)
    (hass : ∀ x y z : M.Alg, (x * y) * z = x * (y * z)) (S : Matrix (Fin 2) (Fin 2) F) :
    IsFrobeniusPair (bilinOfMatrix M S) ↔ S.det ≠ 0 ∧ form2Cond M S := by
  rw [isFrobeniusPair_structMatrix_iff]; exact and_iff_right hass

end Field
end StructMatrixForms

/-! ### `GL (Fin 2) F` congruence covariance and Frobenius pair equivalence -/

section CongruenceCovariance
variable {F : Type*} [Field F]

/-- Coordinate action of `(M.changeBasisAlgEquiv g).symm` via multiplication by `g`. -/
theorem coords_changeBasisAlgEquiv_symm (M : StructMatrix F) (g : GL (Fin 2) F)
    (v : (M.changeBasis g).Alg) : M.coords ((M.changeBasisAlgEquiv g).symm v) =
      (g : Matrix (Fin 2) (Fin 2) F) *ᵥ (M.changeBasis g).coords v := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Covariance of `bilinOfMatrix` under `StructMatrix.changeBasis` and `congMat`. -/
theorem bilinOfMatrix_changeBasis_congMat (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F)
    (g : GL (Fin 2) F) (u v : (M.changeBasis g).Alg) :
    bilinOfMatrix (M.changeBasis g) (congMat (g : Matrix (Fin 2) (Fin 2) F) S) u v =
      bilinOfMatrix M S ((M.changeBasisAlgEquiv g).symm u)
        ((M.changeBasisAlgEquiv g).symm v) := by
  rw [bilinOfMatrix_eq_dotProduct_mulVec, bilinOfMatrix_eq_dotProduct_mulVec,
    coords_changeBasisAlgEquiv_symm, coords_changeBasisAlgEquiv_symm, congMat_def,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- The canonical Frobenius pair isomorphism between `(M.Alg, S)` and
`((M.changeBasis g).Alg, gᵀ S g)` induced by `g : GL (Fin 2) F`. -/
def changeBasisPairEquiv (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F) (g : GL (Fin 2) F) :
    bilinOfMatrix M S ≃ₚ[F]
      bilinOfMatrix (M.changeBasis g) (congMat (g : Matrix (Fin 2) (Fin 2) F) S) where
  toNonUnitalAlgEquiv := M.changeBasisAlgEquiv g
  map_form' x y := by rw [bilinOfMatrix_changeBasis_congMat]; simp

@[simp, grind =] theorem changeBasisPairEquiv_apply (M : StructMatrix F)
    (S : Matrix (Fin 2) (Fin 2) F) (g : GL (Fin 2) F) (x : M.Alg) :
    changeBasisPairEquiv M S g x = M.changeBasisAlgEquiv g x := by
  rw [← FrobeniusPairEquiv.toNonUnitalAlgEquiv_apply]; rfl
@[simp, grind =] theorem changeBasisPairEquiv_symm_apply (M : StructMatrix F)
    (S : Matrix (Fin 2) (Fin 2) F) (g : GL (Fin 2) F) (y : (M.changeBasis g).Alg) :
    (changeBasisPairEquiv M S g).symm y = (M.changeBasisAlgEquiv g).symm y := by
  rw [FrobeniusPairEquiv.symm_apply]; rfl

/-- Invariance of `form2Cond` under simultaneous `changeBasis` and `congMat`. -/
@[grind =] theorem form2Cond_changeBasis_congMat (M : StructMatrix F)
    (S : Matrix (Fin 2) (Fin 2) F) (g : GL (Fin 2) F) :
    form2Cond (M.changeBasis g) (congMat (g : Matrix (Fin 2) (Fin 2) F) S) ↔ form2Cond M S := by
  rw [← frobenius_eq_iff_form2, ← frobenius_eq_iff_form2]
  let e := changeBasisPairEquiv M S g
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · rw [← e.map_form_apply, ← e.map_form_apply, e.map_mul, e.map_mul]; exact h (e x) (e y) (e z)
  · rw [e.symm_map_form, e.symm_map_form, e.symm.map_mul, e.symm.map_mul]
    exact h (e.symm x) (e.symm y) (e.symm z)

/-- Two structure-constants pairs `(M.Alg, S)` and `(N.Alg, T)` are isomorphic as Frobenius pairs
iff there exists `g : GL (Fin 2) F` with `M.changeBasis g = N` and `gᵀ S g = T`. -/
theorem pairEquiv_structMatrix_iff (M N : StructMatrix F) (S T : Matrix (Fin 2) (Fin 2) F) :
    Nonempty (bilinOfMatrix M S ≃ₚ[F] bilinOfMatrix N T) ↔
      ∃ g : GL (Fin 2) F, M.changeBasis g = N ∧ congMat (g : Matrix (Fin 2) (Fin 2) F) S = T := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨g, hM, hS⟩ ↦ ?_⟩
  · let a : F := (e.symm N.e₁).fst; let b : F := (e.symm N.e₂).fst
    let c : F := (e.symm N.e₁).snd; let d : F := (e.symm N.e₂).snd
    let A := mat2 a b c d; let B := mat2 (e M.e₁).fst (e M.e₂).fst (e M.e₁).snd (e M.e₂).snd
    have hlin (u : M.Alg) : e u = u.fst • e M.e₁ + u.snd • e M.e₂ := by
      conv_lhs => rw [show u = u.fst • M.e₁ + u.snd • M.e₂ by ext <;> simp]
      simp [e.map_add, e.map_smul]
    have hlinS (v : N.Alg) : e.symm v = v.fst • e.symm N.e₁ + v.snd • e.symm N.e₂ := by
      conv_lhs => rw [show v = v.fst • N.e₁ + v.snd • N.e₂ by ext <;> simp]
      simp [e.symm.map_add, e.symm.map_smul]
    have hAB : A * B = 1 := by
      have h1 := e.symm_apply_apply M.e₁; have h2 := e.symm_apply_apply M.e₂; rw [hlinS] at h1 h2
      ext i j; fin_cases i <;> fin_cases j
      · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.fst h1
      · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.fst h2
      · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.snd h1
      · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.snd h2
    have hBA : B * A = 1 := by
      have h1 := e.apply_symm_apply N.e₁; have h2 := e.apply_symm_apply N.e₂; rw [hlin] at h1 h2
      ext i j; fin_cases i <;> fin_cases j
      · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.fst h1
      · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.fst h2
      · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.snd h1
      · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.snd h2
    let g : GL (Fin 2) F := ⟨A, B, hAB, hBA⟩
    have hdet : a * d - b * c ≠ 0 := by
      simpa [show (g : Matrix (Fin 2) (Fin 2) F) = mat2 a b c d from rfl, mat2_det] using
        Matrix.GeneralLinearGroup.det_ne_zero g
    have hg_mk : g = gl2Mk a b c d hdet :=
      gl2_eq_mk_entries (by simp [g, A]) (by simp [g, A]) (by simp [g, A]) (by simp [g, A])
    have hinv (i j : Fin 2) : g⁻¹ i j = B i j := rfl
    have hB00 : (e M.e₁).fst = d * (a * d - b * c)⁻¹ := by
      rw [show (e M.e₁).fst = B 0 0 by simp [B], ← hinv 0 0, hg_mk, gl2Mk_inv_0_0]
    have hB01 : (e M.e₂).fst = -b * (a * d - b * c)⁻¹ := by
      rw [show (e M.e₂).fst = B 0 1 by simp [B], ← hinv 0 1, hg_mk, gl2Mk_inv_0_1]
    have hB10 : (e M.e₁).snd = -c * (a * d - b * c)⁻¹ := by
      rw [show (e M.e₁).snd = B 1 0 by simp [B], ← hinv 1 0, hg_mk, gl2Mk_inv_1_0]
    have hB11 : (e M.e₂).snd = a * (a * d - b * c)⁻¹ := by
      rw [show (e M.e₂).snd = B 1 1 by simp [B], ← hinv 1 1, hg_mk, gl2Mk_inv_1_1]
    have hmul_coord (x y : N.Alg) :
        (x * y).fst = (e.symm x * e.symm y).fst * (e M.e₁).fst +
          (e.symm x * e.symm y).snd * (e M.e₂).fst ∧
        (x * y).snd = (e.symm x * e.symm y).fst * (e M.e₁).snd +
          (e.symm x * e.symm y).snd * (e M.e₂).snd := by
      have he := hlin (e.symm x * e.symm y)
      rw [e.map_mul, e.apply_symm_apply, e.apply_symm_apply] at he
      exact ⟨by simpa [add_fst, smul_fst] using congrArg Alg.fst he,
        by simpa [add_snd, smul_snd] using congrArg Alg.snd he⟩
    have h11 := hmul_coord N.e₁ N.e₁; have h12 := hmul_coord N.e₁ N.e₂
    have h21 := hmul_coord N.e₂ N.e₁; have h22 := hmul_coord N.e₂ N.e₂
    simp only [e₁_mul_e₁, e₁_mul_e₂, e₂_mul_e₁, e₂_mul_e₂, mkVec_fst, mkVec_snd,
      mul_fst, mul_snd, hB00, hB01, hB10, hB11] at h11 h12 h21 h22
    refine ⟨g, by
      rw [hg_mk]; ext
      · rw [changeBasis_gl2Mk_α₁]; linear_combination -h11.1
      · rw [changeBasis_gl2Mk_α₂]; linear_combination -h12.1
      · rw [changeBasis_gl2Mk_α₃]; linear_combination -h21.1
      · rw [changeBasis_gl2Mk_α₄]; linear_combination -h22.1
      · rw [changeBasis_gl2Mk_β₁]; linear_combination -h11.2
      · rw [changeBasis_gl2Mk_β₂]; linear_combination -h12.2
      · rw [changeBasis_gl2Mk_β₃]; linear_combination -h21.2
      · rw [changeBasis_gl2Mk_β₄]; linear_combination -h22.2, ?_⟩
    ext i j
    have hcols (k : Fin 2) : (fun r ↦ (g : Matrix (Fin 2) (Fin 2) F) r k) =
        M.coords (e.symm (N.stdBasis k)) := by
      ext r; fin_cases k <;> fin_cases r <;> (simp [g, A]; rfl)
    have hcij : congMat (g : Matrix (Fin 2) (Fin 2) F) S i j =
        (fun r ↦ (g : Matrix (Fin 2) (Fin 2) F) r i) ⬝ᵥ
          (S *ᵥ (fun r ↦ (g : Matrix (Fin 2) (Fin 2) F) r j)) := by
      simp only [congMat_apply, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two]; ring
    rw [hcij, hcols i, hcols j, ← bilinOfMatrix_eq_dotProduct_mulVec, ← e.symm_map_form,
      bilinOfMatrix_stdBasis]
  · subst hM hS; exact ⟨changeBasisPairEquiv M S g⟩

/-- Specialization of `pairEquiv_structMatrix_iff` to `N = M`: `bilinOfMatrix M S` and
`bilinOfMatrix M T` are equivalent iff `T = gᵀ * S * g` for some `g : GL (Fin 2) F` stabilizing
`M` under `changeBasis`. -/
theorem pairEquiv_structMatrix_self_iff (M : StructMatrix F) (S T : Matrix (Fin 2) (Fin 2) F) :
    Nonempty (bilinOfMatrix M S ≃ₚ[F] bilinOfMatrix M T) ↔
      ∃ g : GL (Fin 2) F, M.changeBasis g = M ∧ congMat (g : Matrix (Fin 2) (Fin 2) F) S = T :=
  pairEquiv_structMatrix_iff M M S T

/-- `AlgPairCong M S N T` holds iff `(M.Alg, bilinOfMatrix M S)` and `(N.Alg, bilinOfMatrix N T)`
are isomorphic as Frobenius pairs. -/
theorem algPairCong_iff_nonempty_pairEquiv (M N : StructMatrix F)
    (S T : Matrix (Fin 2) (Fin 2) F) :
    AlgPairCong M S N T ↔ Nonempty (bilinOfMatrix M S ≃ₚ[F] bilinOfMatrix N T) := by
  rw [algPairCong_iff, pairEquiv_structMatrix_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm

/-- `AlgPairOrbit M S T` holds iff `(M.Alg, bilinOfMatrix M S)` and `(M.Alg, bilinOfMatrix M T)`
are isomorphic as Frobenius pairs. -/
theorem algPairOrbit_iff_nonempty_pairEquiv (M : StructMatrix F)
    (S T : Matrix (Fin 2) (Fin 2) F) :
    AlgPairOrbit M S T ↔ Nonempty (bilinOfMatrix M S ≃ₚ[F] bilinOfMatrix M T) := by
  rw [algPairOrbit_def, algPairCong_iff_nonempty_pairEquiv]

/-- Every two-dimensional algebra `A` over `F` equipped with a bilinear form `σ` is
pair-isomorphic to `(M.Alg, bilinOfMatrix M S)` for some `M : StructMatrix F` and `2 × 2` `S`. -/
theorem exists_pairEquiv_structMatrix {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (hdim : Module.finrank F A = 2)
    (σ : LinearMap.BilinForm F A) :
    ∃ (M : StructMatrix F) (S : Matrix (Fin 2) (Fin 2) F),
      Nonempty (σ ≃ₚ[F] bilinOfMatrix M S) := by
  have _ : Module.Finite F A := Module.finite_of_finrank_pos (by omega)
  let b : Module.Basis (Fin 2) F A := Module.finBasisOfFinrankEq F A hdim
  let M := StructMatrix.ofBasis b; let S := LinearMap.BilinForm.toMatrix b σ
  let e := StructMatrix.ofBasisAlgEquiv b
  refine ⟨M, S, ⟨⟨e, fun x y ↦ ?_⟩⟩⟩
  have hrepr (z : A) : M.stdBasis.repr (e z) = b.repr z := by ext i; fin_cases i <;> simp [e]
  rw [bilinOfMatrix_def, Matrix.toBilin_apply, hrepr x, hrepr y]
  simpa [S, dotProduct, Matrix.mulVec, Fin.sum_univ_two, mul_assoc, mul_add, add_mul] using
    LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b σ x y

end CongruenceCovariance

/-! ### Non-vacuity witnesses and necessity of associativity -/

section Examples

/-- Canonical Frobenius example `A₃(1/2, 1, 1/2)` over `ℚ` (isomorphic to `ℚ[C₂]`). -/
def exFrobUnitalMat : StructMatrix ℚ := ⟨1 / 2, 0, 0, 1, 0, 1 / 2, 1 / 2, 0⟩
theorem exFrobUnitalMat_def :
    exFrobUnitalMat = (⟨1 / 2, 0, 0, 1, 0, 1 / 2, 1 / 2, 0⟩ : StructMatrix ℚ) := by rfl
/-- Bilinear-form matrix `diag(1, 2)` for `exFrobUnitalMat`. -/
def exFrobUnitalForm : Matrix (Fin 2) (Fin 2) ℚ := mat2 1 0 0 2
theorem exFrobUnitalForm_def : exFrobUnitalForm = mat2 (1 : ℚ) 0 0 2 := by rfl

/-- Positive non-vacuity witness: `(A₃(1/2, 1, 1/2), diag(1, 2))` over `ℚ` is a Frobenius pair. -/
theorem exFrobUnital_isFrobeniusPair :
    IsFrobeniusPair (bilinOfMatrix exFrobUnitalMat exFrobUnitalForm) := by
  rw [isFrobeniusPair_structMatrix_iff]
  refine ⟨fun x y z ↦ ?_, by rw [exFrobUnitalForm_def, mat2_det]; norm_num, ?_⟩
  · ext <;> simp only [mul_fst, mul_snd] <;> simp only [exFrobUnitalMat] <;> ring
  · rw [form2Cond_iff, exFrobUnitalForm_def]; norm_num [exFrobUnitalMat]

/-- Negative witness: `diag(1, 1)` on `A₃(1/2, 1, 1/2)` over `ℚ` fails `form2Cond`. -/
theorem exFrobUnital_not_isFrobeniusPair_id :
    ¬ IsFrobeniusPair (bilinOfMatrix exFrobUnitalMat (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
  rw [isFrobeniusPair_structMatrix_iff]
  rintro ⟨_, _, h⟩; rw [form2Cond_iff] at h; norm_num [exFrobUnitalMat] at h

/-- Non-associative algebra over `ℚ` with a nondegenerate bilinear form `diag(1, -1)` satisfying
`form2Cond` (showing associativity is not automatic from `σ(xy, z) = σ(x, yz)`). -/
def exNonAssocMat : StructMatrix ℚ := ⟨1, 0, 0, 1, 0, -1, -1, 0⟩
theorem exNonAssocMat_def :
    exNonAssocMat = (⟨1, 0, 0, 1, 0, -1, -1, 0⟩ : StructMatrix ℚ) := by rfl
/-- Diagonal form `diag(1, -1)` on `exNonAssocMat`. -/
def exNonAssocForm : Matrix (Fin 2) (Fin 2) ℚ := mat2 1 0 0 (-1)
theorem exNonAssocForm_def : exNonAssocForm = mat2 (1 : ℚ) 0 0 (-1) := by rfl

/-- Witness showing that nondegeneracy and `form2Cond` alone do not imply `IsFrobeniusPair`
without algebra associativity. -/
theorem exNonAssoc_nondegenerate_and_form2_not_isFrobeniusPair :
    exNonAssocForm.det ≠ 0 ∧ form2Cond exNonAssocMat exNonAssocForm ∧
      ¬ IsFrobeniusPair (bilinOfMatrix exNonAssocMat exNonAssocForm) := by
  refine ⟨by rw [exNonAssocForm_def, mat2_det]; norm_num, ?_, ?_⟩
  · rw [form2Cond_iff, exNonAssocForm_def]; norm_num [exNonAssocMat]
  · intro h
    have hfst := congrArg Alg.fst (h.mul_assoc exNonAssocMat.e₁ exNonAssocMat.e₂ exNonAssocMat.e₂)
    norm_num [exNonAssocMat] at hfst

end Examples
end Papers.arxiv_2308_05246
