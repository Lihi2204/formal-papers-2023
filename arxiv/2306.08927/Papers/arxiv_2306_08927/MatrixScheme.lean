module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Dima Grigoriev, Vladimir
   Shpilrain, "Digital signature schemes using non-square matrices or scrap automorphisms",
   arXiv:2306.08927 (v2), https://arxiv.org/abs/2306.08927v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.Ring

/-!
# Non-Square Matrix Digital Signature and Public-Key Encryption Schemes

This module formalizes the non-square matrix digital signature scheme, its numerical
evaluation verification variant, its key generation via upper and lower unitriangular
transvection products, permutation matrices, and submatrix deletion, the multi-signature
linearity forgery property, and the dual public-key encryption scheme over commutative rings
and multivariate polynomial algebras `MvPolynomial (Fin n) (ZMod q)`.

All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_08927

open scoped BigOperators Matrix

section SignatureScheme

variable {K : Type*} [CommRing K]

/-- Signing operation for the non-square matrix signature scheme: given a private `l × k`
right-invertible matrix `L` and a message-derived row vector `U : Fin l → K`, produce the
signature vector `V = U * L : Fin k → K`. -/
@[expose, nolint defsWithUnderscore]
def matrixSign {l k : ℕ} (L : Matrix (Fin l) (Fin k) K) (U : Fin l → K) : Fin k → K :=
  Matrix.vecMul U L

theorem matrixSign_def {l k : ℕ} (L : Matrix (Fin l) (Fin k) K) (U : Fin l → K) :
    matrixSign L U = Matrix.vecMul U L :=
  rfl

@[simp]
theorem matrixSign_apply {l k : ℕ} (L : Matrix (Fin l) (Fin k) K) (U : Fin l → K) (j : Fin k) :
    matrixSign L U j = Matrix.vecMul U L j :=
  rfl

/-- Verification predicate for the non-square matrix signature scheme: a signature `V : Fin k → K`
is valid for message vector `U : Fin l → K` under public `k × l` matrix `M` iff `V * M = U`. -/
@[expose, nolint defsWithUnderscore]
def matrixVerify {k l : ℕ} (M : Matrix (Fin k) (Fin l) K) (U : Fin l → K)
    (V : Fin k → K) : Prop :=
  Matrix.vecMul V M = U

@[simp]
theorem matrixVerify_iff {k l : ℕ} (M : Matrix (Fin k) (Fin l) K) (U : Fin l → K)
    (V : Fin k → K) :
    matrixVerify M U V ↔ Matrix.vecMul V M = U :=
  Iff.rfl

/-- Correctness of the non-square matrix signature scheme: whenever `L * M = 1`, any signature
`V = matrixSign L U` satisfies `matrixVerify M U V`. -/
theorem matrixVerify_matrixSign {k l : ℕ} {M : Matrix (Fin k) (Fin l) K}
    {L : Matrix (Fin l) (Fin k) K} (hLM : L * M = 1) (U : Fin l → K) :
    matrixVerify M U (matrixSign L U) := by
  rw [matrixVerify_iff, matrixSign_def, Matrix.vecMul_vecMul, hLM, Matrix.vecMul_one]

/-- Signing is additive in the message vector `U`. -/
theorem matrixSign_add {l k : ℕ} (L : Matrix (Fin l) (Fin k) K) (U₁ U₂ : Fin l → K) :
    matrixSign L (U₁ + U₂) = matrixSign L U₁ + matrixSign L U₂ := by
  ext j
  simp [matrixSign_def, Matrix.add_vecMul]

/-- Signing is `K`-homogeneous in the message vector `U`. -/
theorem matrixSign_smul {l k : ℕ} (L : Matrix (Fin l) (Fin k) K) (c : K) (U : Fin l → K) :
    matrixSign L (c • U) = c • matrixSign L U := by
  ext j
  simp [matrixSign_def, Matrix.smul_vecMul]

end SignatureScheme

section NumericalVerification

variable {R : Type*} [CommRing R]

/-- Componentwise evaluation of a vector of multivariate polynomials at `a : Fin n → R`. -/
@[expose, nolint defsWithUnderscore]
def evalVec {n m : ℕ} (a : Fin n → R) (v : Fin m → MvPolynomial (Fin n) R) :
    Fin m → R :=
  fun i ↦ MvPolynomial.eval a (v i)

theorem evalVec_def {n m : ℕ} (a : Fin n → R) (v : Fin m → MvPolynomial (Fin n) R) :
    evalVec a v = fun i ↦ MvPolynomial.eval a (v i) :=
  rfl

@[simp]
theorem evalVec_apply {n m : ℕ} (a : Fin n → R) (v : Fin m → MvPolynomial (Fin n) R)
    (i : Fin m) :
    evalVec a v i = MvPolynomial.eval a (v i) :=
  rfl

/-- Entrywise evaluation of a matrix of multivariate polynomials at `a : Fin n → R`. -/
@[expose, nolint defsWithUnderscore]
def evalMat {n r c : ℕ} (a : Fin n → R)
    (A : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) R)) : Matrix (Fin r) (Fin c) R :=
  A.map (MvPolynomial.eval a)

theorem evalMat_def {n r c : ℕ} (a : Fin n → R)
    (A : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) R)) :
    evalMat a A = A.map (MvPolynomial.eval a) :=
  rfl

@[simp]
theorem evalMat_apply {n r c : ℕ} (a : Fin n → R)
    (A : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) R)) (i : Fin r) (j : Fin c) :
    evalMat a A i j = MvPolynomial.eval a (A i j) :=
  rfl

/-- Numerical verification check at an evaluation point `a : Fin n → R`: substitute `a` into
`U`, `V`, and `M` and verify `(V(a)) * (M(a)) = U(a)` in `R`. -/
@[expose, nolint defsWithUnderscore]
def numericalVerify {n k l : ℕ} (M : Matrix (Fin k) (Fin l) (MvPolynomial (Fin n) R))
    (U : Fin l → MvPolynomial (Fin n) R) (V : Fin k → MvPolynomial (Fin n) R)
    (a : Fin n → R) : Prop :=
  Matrix.vecMul (evalVec a V) (evalMat a M) = evalVec a U

@[simp]
theorem numericalVerify_iff {n k l : ℕ} (M : Matrix (Fin k) (Fin l) (MvPolynomial (Fin n) R))
    (U : Fin l → MvPolynomial (Fin n) R) (V : Fin k → MvPolynomial (Fin n) R)
    (a : Fin n → R) :
    numericalVerify M U V a ↔ Matrix.vecMul (evalVec a V) (evalMat a M) = evalVec a U :=
  Iff.rfl

/-- Evaluating a row-vector-matrix product commutes with entrywise polynomial evaluation. -/
theorem evalVec_vecMul {n r c : ℕ} (a : Fin n → R) (v : Fin r → MvPolynomial (Fin n) R)
    (A : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) R)) :
    evalVec a (Matrix.vecMul v A) = Matrix.vecMul (evalVec a v) (evalMat a A) := by
  ext j
  simp [Matrix.vecMul, dotProduct, map_sum, map_mul]

/-- Every algebraically valid signature passes numerical verification at every point `a`. -/
theorem numericalVerify_of_matrixVerify {n k l : ℕ}
    {M : Matrix (Fin k) (Fin l) (MvPolynomial (Fin n) R)}
    {U : Fin l → MvPolynomial (Fin n) R} {V : Fin k → MvPolynomial (Fin n) R}
    (hV : matrixVerify M U V) (a : Fin n → R) :
    numericalVerify M U V a := by
  rw [numericalVerify_iff, ← evalVec_vecMul, hV]

/-- Honest signatures produced by a left inverse `L` of `M` pass numerical verification at
every evaluation point `a : Fin n → R`. -/
theorem numericalVerify_of_matrixSign {n k l : ℕ}
    {M : Matrix (Fin k) (Fin l) (MvPolynomial (Fin n) R)}
    {L : Matrix (Fin l) (Fin k) (MvPolynomial (Fin n) R)} (hLM : L * M = 1)
    (U : Fin l → MvPolynomial (Fin n) R) (a : Fin n → R) :
    numericalVerify M U (matrixSign L U) a :=
  numericalVerify_of_matrixVerify (matrixVerify_matrixSign hLM U) a

end NumericalVerification

section KeyGeneration

section TransvectionPreds

variable {K : Type*}

/-- Predicate characterizing an upper-triangular elementary transvection `E_{i,j}(c)` with
`i < j`. -/
@[expose, nolint defsWithUnderscore]
def IsUpperTransvection {k : ℕ} (t : Matrix.TransvectionStruct (Fin k) K) : Prop :=
  t.i < t.j

@[simp]
theorem isUpperTransvection_iff {k : ℕ} (t : Matrix.TransvectionStruct (Fin k) K) :
    IsUpperTransvection t ↔ t.i < t.j :=
  Iff.rfl

/-- Predicate characterizing a lower-triangular elementary transvection `E_{i,j}(c)` with
`j < i`. -/
@[expose, nolint defsWithUnderscore]
def IsLowerTransvection {k : ℕ} (t : Matrix.TransvectionStruct (Fin k) K) : Prop :=
  t.j < t.i

@[simp]
theorem isLowerTransvection_iff {k : ℕ} (t : Matrix.TransvectionStruct (Fin k) K) :
    IsLowerTransvection t ↔ t.j < t.i :=
  Iff.rfl

theorem isUpperTransvection_inv_iff [CommRing K] {k : ℕ}
    (t : Matrix.TransvectionStruct (Fin k) K) :
    IsUpperTransvection t.inv ↔ IsUpperTransvection t :=
  Iff.rfl

theorem isLowerTransvection_inv_iff [CommRing K] {k : ℕ}
    (t : Matrix.TransvectionStruct (Fin k) K) :
    IsLowerTransvection t.inv ↔ IsLowerTransvection t :=
  Iff.rfl

end TransvectionPreds

section RingKeyGen

variable {K : Type*} [CommRing K]

/-- Product of a list of elementary transvection matrices. -/
@[expose, nolint defsWithUnderscore]
def transvectionProd {k : ℕ} (ts : List (Matrix.TransvectionStruct (Fin k) K)) :
    Matrix (Fin k) (Fin k) K :=
  (ts.map Matrix.TransvectionStruct.toMatrix).prod

theorem transvectionProd_def {k : ℕ} (ts : List (Matrix.TransvectionStruct (Fin k) K)) :
    transvectionProd ts = (ts.map Matrix.TransvectionStruct.toMatrix).prod :=
  rfl

@[simp]
theorem transvectionProd_nil {k : ℕ} :
    transvectionProd ([] : List (Matrix.TransvectionStruct (Fin k) K)) = 1 :=
  rfl

@[simp]
theorem transvectionProd_cons {k : ℕ} (t : Matrix.TransvectionStruct (Fin k) K)
    (ts : List (Matrix.TransvectionStruct (Fin k) K)) :
    transvectionProd (t :: ts) = t.toMatrix * transvectionProd ts :=
  rfl

/-- Explicit inverse of `transvectionProd ts`, formed by multiplying the inverse transvections
`E_{i,j}(-c)` in reverse order. -/
@[expose, nolint defsWithUnderscore]
def transvectionProdInv {k : ℕ} (ts : List (Matrix.TransvectionStruct (Fin k) K)) :
    Matrix (Fin k) (Fin k) K :=
  (ts.reverse.map (Matrix.TransvectionStruct.toMatrix ∘ Matrix.TransvectionStruct.inv)).prod

theorem transvectionProdInv_def {k : ℕ} (ts : List (Matrix.TransvectionStruct (Fin k) K)) :
    transvectionProdInv ts =
      (ts.reverse.map (Matrix.TransvectionStruct.toMatrix ∘ Matrix.TransvectionStruct.inv)).prod :=
  rfl

@[simp]
theorem transvectionProdInv_nil {k : ℕ} :
    transvectionProdInv ([] : List (Matrix.TransvectionStruct (Fin k) K)) = 1 :=
  rfl

/-- Left-inverse identity `transvectionProdInv ts * transvectionProd ts = 1`. -/
theorem transvectionProdInv_mul {k : ℕ} (ts : List (Matrix.TransvectionStruct (Fin k) K)) :
    transvectionProdInv ts * transvectionProd ts = 1 :=
  Matrix.TransvectionStruct.reverse_inv_prod_mul_prod ts

/-- Right-inverse identity `transvectionProd ts * transvectionProdInv ts = 1`. -/
theorem mul_transvectionProdInv {k : ℕ} (ts : List (Matrix.TransvectionStruct (Fin k) K)) :
    transvectionProd ts * transvectionProdInv ts = 1 :=
  Matrix.TransvectionStruct.prod_mul_reverse_inv_prod ts

/-- Any product of upper-triangular elementary transvections is upper unitriangular: entries
strictly below the diagonal vanish and diagonal entries equal `1`. -/
theorem transvectionProd_upper_unitriangular {k : ℕ}
    (ts : List (Matrix.TransvectionStruct (Fin k) K))
    (hts : ∀ t ∈ ts, IsUpperTransvection t) :
    (∀ i j, j < i → transvectionProd ts i j = 0) ∧
      (∀ i, transvectionProd ts i i = 1) := by
  induction ts with
  | nil =>
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · simp [ne_of_gt hji]
    · simp
  | cons t ts ih =>
    have ht : t.i < t.j := hts t List.mem_cons_self
    obtain ⟨hsub, hdiag⟩ := ih fun s hs ↦ hts s (List.mem_cons_of_mem t hs)
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · rw [transvectionProd_cons, Matrix.TransvectionStruct.toMatrix]
      by_cases hi : i = t.i
      · subst hi
        rw [Matrix.transvection_mul_apply_same, hsub t.i j hji, hsub t.j j (lt_trans hji ht),
          mul_zero, add_zero]
      · rw [Matrix.transvection_mul_apply_of_ne t.i t.j i j hi, hsub i j hji]
    · rw [transvectionProd_cons, Matrix.TransvectionStruct.toMatrix]
      by_cases hi : i = t.i
      · subst hi
        rw [Matrix.transvection_mul_apply_same, hdiag t.i, hsub t.j t.i ht, mul_zero, add_zero]
      · rw [Matrix.transvection_mul_apply_of_ne t.i t.j i i hi, hdiag i]

/-- Any product of lower-triangular elementary transvections is lower unitriangular: entries
strictly above the diagonal vanish and diagonal entries equal `1`. -/
theorem transvectionProd_lower_unitriangular {k : ℕ}
    (ts : List (Matrix.TransvectionStruct (Fin k) K))
    (hts : ∀ t ∈ ts, IsLowerTransvection t) :
    (∀ i j, i < j → transvectionProd ts i j = 0) ∧
      (∀ i, transvectionProd ts i i = 1) := by
  induction ts with
  | nil =>
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simp [ne_of_lt hij]
    · simp
  | cons t ts ih =>
    have ht : t.j < t.i := hts t List.mem_cons_self
    obtain ⟨hsup, hdiag⟩ := ih fun s hs ↦ hts s (List.mem_cons_of_mem t hs)
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [transvectionProd_cons, Matrix.TransvectionStruct.toMatrix]
      by_cases hi : i = t.i
      · subst hi
        rw [Matrix.transvection_mul_apply_same, hsup t.i j hij, hsup t.j j (lt_trans ht hij),
          mul_zero, add_zero]
      · rw [Matrix.transvection_mul_apply_of_ne t.i t.j i j hi, hsup i j hij]
    · rw [transvectionProd_cons, Matrix.TransvectionStruct.toMatrix]
      by_cases hi : i = t.i
      · subst hi
        rw [Matrix.transvection_mul_apply_same, hdiag t.i, hsup t.j t.i ht, mul_zero, add_zero]
      · rw [Matrix.transvection_mul_apply_of_ne t.i t.j i i hi, hdiag i]

/-- Square `k × k` invertible key matrix `S = U * P₁ * K_mat * P₂`, where `U` is a product of
upper transvections, `K_mat` is a product of lower transvections, and `P₁, P₂` are permutation
matrices. -/
@[expose, nolint defsWithUnderscore]
def squareKeyMatrix {k : ℕ} (upper lower : List (Matrix.TransvectionStruct (Fin k) K))
    (σ₁ σ₂ : Equiv.Perm (Fin k)) : Matrix (Fin k) (Fin k) K :=
  transvectionProd upper * σ₁.permMatrix K * transvectionProd lower * σ₂.permMatrix K

theorem squareKeyMatrix_def {k : ℕ} (upper lower : List (Matrix.TransvectionStruct (Fin k) K))
    (σ₁ σ₂ : Equiv.Perm (Fin k)) :
    squareKeyMatrix upper lower σ₁ σ₂ =
      transvectionProd upper * σ₁.permMatrix K * transvectionProd lower * σ₂.permMatrix K :=
  rfl

/-- Explicit inverse `S⁻¹ = P₂⁻¹ * K_mat⁻¹ * P₁⁻¹ * U⁻¹` of `squareKeyMatrix`. -/
@[expose, nolint defsWithUnderscore]
def squareKeyInvMatrix {k : ℕ}
    (upper lower : List (Matrix.TransvectionStruct (Fin k) K))
    (σ₁ σ₂ : Equiv.Perm (Fin k)) : Matrix (Fin k) (Fin k) K :=
  (σ₂⁻¹).permMatrix K * transvectionProdInv lower * (σ₁⁻¹).permMatrix K *
    transvectionProdInv upper

theorem squareKeyInvMatrix_def {k : ℕ}
    (upper lower : List (Matrix.TransvectionStruct (Fin k) K))
    (σ₁ σ₂ : Equiv.Perm (Fin k)) :
    squareKeyInvMatrix upper lower σ₁ σ₂ =
      (σ₂⁻¹).permMatrix K * transvectionProdInv lower * (σ₁⁻¹).permMatrix K *
        transvectionProdInv upper :=
  rfl

private theorem permMatrix_inv_mul {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (σ⁻¹).permMatrix K * σ.permMatrix K = 1 := by
  rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

private theorem permMatrix_mul_inv {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    σ.permMatrix K * (σ⁻¹).permMatrix K = 1 := by
  rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- Left-inverse identity `squareKeyInvMatrix * squareKeyMatrix = 1`. -/
theorem squareKeyInvMatrix_mul {k : ℕ} (upper lower : List (Matrix.TransvectionStruct (Fin k) K))
    (σ₁ σ₂ : Equiv.Perm (Fin k)) :
    squareKeyInvMatrix upper lower σ₁ σ₂ * squareKeyMatrix upper lower σ₁ σ₂ = 1 := by
  rw [squareKeyInvMatrix_def, squareKeyMatrix_def]
  calc
    (σ₂⁻¹).permMatrix K * transvectionProdInv lower * (σ₁⁻¹).permMatrix K *
          transvectionProdInv upper *
        (transvectionProd upper * σ₁.permMatrix K * transvectionProd lower * σ₂.permMatrix K)
      = (σ₂⁻¹).permMatrix K * (transvectionProdInv lower * ((σ₁⁻¹).permMatrix K *
          ((transvectionProdInv upper * transvectionProd upper) * σ₁.permMatrix K) *
          transvectionProd lower)) * σ₂.permMatrix K := by
        simp only [Matrix.mul_assoc]
    _ = (σ₂⁻¹).permMatrix K * (transvectionProdInv lower *
          (((σ₁⁻¹).permMatrix K * σ₁.permMatrix K) * transvectionProd lower)) *
          σ₂.permMatrix K := by
        rw [transvectionProdInv_mul, Matrix.one_mul]
    _ = (σ₂⁻¹).permMatrix K * (transvectionProdInv lower * transvectionProd lower) *
          σ₂.permMatrix K := by
        rw [permMatrix_inv_mul, Matrix.one_mul]
    _ = (σ₂⁻¹).permMatrix K * σ₂.permMatrix K := by
        rw [transvectionProdInv_mul, Matrix.mul_one]
    _ = 1 := permMatrix_inv_mul σ₂

/-- Right-inverse identity `squareKeyMatrix * squareKeyInvMatrix = 1`. -/
theorem squareKeyMatrix_mul_inv {k : ℕ} (upper lower : List (Matrix.TransvectionStruct (Fin k) K))
    (σ₁ σ₂ : Equiv.Perm (Fin k)) :
    squareKeyMatrix upper lower σ₁ σ₂ * squareKeyInvMatrix upper lower σ₁ σ₂ = 1 := by
  rw [squareKeyMatrix_def, squareKeyInvMatrix_def]
  calc
    transvectionProd upper * σ₁.permMatrix K * transvectionProd lower * σ₂.permMatrix K *
        ((σ₂⁻¹).permMatrix K * transvectionProdInv lower * (σ₁⁻¹).permMatrix K *
          transvectionProdInv upper)
      = transvectionProd upper * (σ₁.permMatrix K * (transvectionProd lower *
          ((σ₂.permMatrix K * (σ₂⁻¹).permMatrix K) * transvectionProdInv lower)) *
          (σ₁⁻¹).permMatrix K) * transvectionProdInv upper := by
        simp only [Matrix.mul_assoc]
    _ = transvectionProd upper * (σ₁.permMatrix K *
          (transvectionProd lower * transvectionProdInv lower) * (σ₁⁻¹).permMatrix K) *
          transvectionProdInv upper := by
        rw [permMatrix_mul_inv, Matrix.one_mul]
    _ = transvectionProd upper * (σ₁.permMatrix K * (σ₁⁻¹).permMatrix K) *
          transvectionProdInv upper := by
        rw [mul_transvectionProdInv, Matrix.mul_one]
    _ = transvectionProd upper * transvectionProdInv upper := by
        rw [permMatrix_mul_inv, Matrix.mul_one]
    _ = 1 := mul_transvectionProdInv upper

end RingKeyGen

section SubmatrixSelection

variable {K : Type*}

/-- Select `l` columns from a `k × k` matrix `S` along an index map `ι : Fin l → Fin k`,
modeling the deletion of `k - l` columns from `S` to form the public `k × l` matrix `M`. -/
@[expose, nolint defsWithUnderscore]
def submatrixCols {k l : ℕ} (S : Matrix (Fin k) (Fin k) K) (ι : Fin l → Fin k) :
    Matrix (Fin k) (Fin l) K :=
  fun r c ↦ S r (ι c)

theorem submatrixCols_def {k l : ℕ} (S : Matrix (Fin k) (Fin k) K) (ι : Fin l → Fin k) :
    submatrixCols S ι = fun r c ↦ S r (ι c) :=
  rfl

@[simp]
theorem submatrixCols_apply {k l : ℕ} (S : Matrix (Fin k) (Fin k) K) (ι : Fin l → Fin k)
    (r : Fin k) (c : Fin l) :
    submatrixCols S ι r c = S r (ι c) :=
  rfl

/-- Select `l` rows from a `k × k` matrix `Sinv` along an index map `ι : Fin l → Fin k`,
modeling the deletion of the corresponding `k - l` rows from `S⁻¹` to form the private `l × k`
left inverse `L`. -/
@[expose, nolint defsWithUnderscore]
def submatrixRows {k l : ℕ} (Sinv : Matrix (Fin k) (Fin k) K) (ι : Fin l → Fin k) :
    Matrix (Fin l) (Fin k) K :=
  fun c r ↦ Sinv (ι c) r

theorem submatrixRows_def {k l : ℕ} (Sinv : Matrix (Fin k) (Fin k) K) (ι : Fin l → Fin k) :
    submatrixRows Sinv ι = fun c r ↦ Sinv (ι c) r :=
  rfl

@[simp]
theorem submatrixRows_apply {k l : ℕ} (Sinv : Matrix (Fin k) (Fin k) K) (ι : Fin l → Fin k)
    (c : Fin l) (r : Fin k) :
    submatrixRows Sinv ι c r = Sinv (ι c) r :=
  rfl

/-- Whenever `Sinv * S = 1` and `ι : Fin l → Fin k` is injective, deleting the complement of
`ι` from the rows of `Sinv` and columns of `S` yields
`submatrixRows Sinv ι * submatrixCols S ι = 1`. -/
theorem submatrixRows_mul_submatrixCols [CommRing K] {k l : ℕ} {S Sinv : Matrix (Fin k) (Fin k) K}
    (hS : Sinv * S = 1) {ι : Fin l → Fin k} (hι : Function.Injective ι) :
    submatrixRows Sinv ι * submatrixCols S ι = 1 := by
  ext a b
  have hEntry : (Sinv * S) (ι a) (ι b) = (1 : Matrix (Fin k) (Fin k) K) (ι a) (ι b) :=
    congrFun (congrFun hS (ι a)) (ι b)
  simpa [Matrix.mul_apply, Matrix.one_apply, hι.eq_iff] using hEntry

/-- Key-generation left-inverse theorem: for any upper transvections `upper`, lower
transvections `lower`, permutations `σ₁, σ₂`, and injective column selector `ι : Fin l → Fin k`,
the extracted `l × k` matrix `L` and `k × l` matrix `M` satisfy `L * M = 1`. -/
theorem keyGenLeftInverse_spec [CommRing K] {k l : ℕ}
    (upper lower : List (Matrix.TransvectionStruct (Fin k) K))
    (σ₁ σ₂ : Equiv.Perm (Fin k)) {ι : Fin l → Fin k} (hι : Function.Injective ι) :
    submatrixRows (squareKeyInvMatrix upper lower σ₁ σ₂) ι *
      submatrixCols (squareKeyMatrix upper lower σ₁ σ₂) ι = 1 :=
  submatrixRows_mul_submatrixCols (squareKeyInvMatrix_mul upper lower σ₁ σ₂) hι

end SubmatrixSelection

end KeyGeneration

section LinearityForgery

variable {K : Type*} [CommRing K]

/-- Multi-signature linearity forgery theorem: any `K`-linear combination `∑ j ∈ s, c j • U j`
of verified message vectors has `∑ j ∈ s, c j • V j` as a valid signature under the same public
matrix `M`, without needing the private key `L`. -/
theorem linearity_forgery_valid {k l : ℕ} {ι : Type*} (s : Finset ι)
    (M : Matrix (Fin k) (Fin l) K) (U : ι → Fin l → K) (V : ι → Fin k → K) (c : ι → K)
    (hValid : ∀ j ∈ s, matrixVerify M (U j) (V j)) :
    matrixVerify M (∑ j ∈ s, c j • U j) (∑ j ∈ s, c j • V j) := by
  rw [matrixVerify_iff]
  ext r
  simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : Matrix.vecMul (V j) M r = U j r := congrFun (hValid j hj) r
  calc
    ∑ i : Fin k, c j * V j i * M i r = c j * ∑ i : Fin k, V j i * M i r := by
      simp only [mul_assoc, ← Finset.mul_sum]
    _ = c j * Matrix.vecMul (V j) M r := rfl
    _ = c j * U j r := by rw [hjr]

/-- Any `K`-linear combination of honest signatures `matrixSign L (U j)` equals the honest
signature of the corresponding linear combination `∑ j ∈ s, c j • U j`. -/
theorem linearity_forgery_eq_sign {k l : ℕ} {ι : Type*} (s : Finset ι)
    (L : Matrix (Fin l) (Fin k) K) (U : ι → Fin l → K) (c : ι → K) :
    matrixSign L (∑ j ∈ s, c j • U j) = ∑ j ∈ s, c j • matrixSign L (U j) := by
  induction s using Finset.cons_induction with
  | empty =>
    ext r
    simp [matrixSign_def, Matrix.vecMul]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, matrixSign_add, matrixSign_smul, ih]

end LinearityForgery

section PublicKeyEncryption

variable {K : Type*} [CommRing K]

/-- Dual public-key encryption: using the `l × k` right-invertible matrix `L` as the public key,
encode `m : Msg` as `encode m : Fin l → K` and encrypt to `V = (encode m) * L : Fin k → K`. -/
@[expose, nolint defsWithUnderscore]
def pkeEncrypt {k l : ℕ} {Msg : Type*} (L : Matrix (Fin l) (Fin k) K)
    (encode : Msg → Fin l → K) (m : Msg) : Fin k → K :=
  Matrix.vecMul (encode m) L

theorem pkeEncrypt_def {k l : ℕ} {Msg : Type*} (L : Matrix (Fin l) (Fin k) K)
    (encode : Msg → Fin l → K) (m : Msg) :
    pkeEncrypt L encode m = Matrix.vecMul (encode m) L :=
  rfl

@[simp]
theorem pkeEncrypt_apply {k l : ℕ} {Msg : Type*} (L : Matrix (Fin l) (Fin k) K)
    (encode : Msg → Fin l → K) (m : Msg) (j : Fin k) :
    pkeEncrypt L encode m j = Matrix.vecMul (encode m) L j :=
  rfl

/-- Dual public-key decryption: using the `k × l` left-inverse matrix `M` as the private key,
multiply the ciphertext `V : Fin k → K` by `M` on the right and apply `decode`. -/
@[expose, nolint defsWithUnderscore]
def pkeDecrypt {k l : ℕ} {Msg : Type*} (M : Matrix (Fin k) (Fin l) K)
    (decode : (Fin l → K) → Msg) (V : Fin k → K) : Msg :=
  decode (Matrix.vecMul V M)

theorem pkeDecrypt_def {k l : ℕ} {Msg : Type*} (M : Matrix (Fin k) (Fin l) K)
    (decode : (Fin l → K) → Msg) (V : Fin k → K) :
    pkeDecrypt M decode V = decode (Matrix.vecMul V M) :=
  rfl

@[simp]
theorem pkeDecrypt_apply {k l : ℕ} {Msg : Type*} (M : Matrix (Fin k) (Fin l) K)
    (decode : (Fin l → K) → Msg) (V : Fin k → K) :
    pkeDecrypt M decode V = decode (Matrix.vecMul V M) :=
  rfl

/-- Decryption correctness for the dual public-key encryption scheme whenever `L * M = 1` and
`decode ∘ encode = id`. -/
theorem pkeDecrypt_pkeEncrypt {k l : ℕ} {Msg : Type*} {M : Matrix (Fin k) (Fin l) K}
    {L : Matrix (Fin l) (Fin k) K} (hLM : L * M = 1) {encode : Msg → Fin l → K}
    {decode : (Fin l → K) → Msg} (hEnc : ∀ m, decode (encode m) = m) (m : Msg) :
    pkeDecrypt M decode (pkeEncrypt L encode m) = m := by
  rw [pkeDecrypt_def, pkeEncrypt_def, Matrix.vecMul_vecMul, hLM, Matrix.vecMul_one, hEnc]

end PublicKeyEncryption

section ConcreteInstantiation

/-- Multivariate polynomial ring `ℤ/6ℤ[x₀, x₁, x₂]` used for a non-vacuous concrete instantiation
with `k = 3`, `l = 2`, and composite modulus `q = 6`. -/
@[nolint defsWithUnderscore]
abbrev SamplePolyRing := MvPolynomial (Fin 3) (ZMod 6)

/-- Concrete upper-triangular transvections on `Fin 3` over `ℤ/6ℤ[x₀, x₁, x₂]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sampleUpperTransvections :
    List (Matrix.TransvectionStruct (Fin 3) SamplePolyRing) :=
  [⟨0, 1, by decide, MvPolynomial.X 0 + 1⟩,
   ⟨1, 2, by decide, MvPolynomial.X 1 + 2 * MvPolynomial.X 2⟩]

/-- Concrete lower-triangular transvections on `Fin 3` over `ℤ/6ℤ[x₀, x₁, x₂]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sampleLowerTransvections :
    List (Matrix.TransvectionStruct (Fin 3) SamplePolyRing) :=
  [⟨1, 0, by decide, MvPolynomial.X 2⟩,
   ⟨2, 1, by decide, 3 * MvPolynomial.X 0 + 1⟩]

/-- First concrete permutation `σ₁ = (0 1)` on `Fin 3`. -/
@[expose, nolint defsWithUnderscore]
def samplePerm₁ : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1

/-- Second concrete permutation `σ₂ = (1 2)` on `Fin 3`. -/
@[expose, nolint defsWithUnderscore]
def samplePerm₂ : Equiv.Perm (Fin 3) :=
  Equiv.swap 1 2

/-- Column selector `ι : Fin 2 → Fin 3` deleting the last column `2`. -/
@[expose, nolint defsWithUnderscore]
def sampleColSelector : Fin 2 → Fin 3 :=
  Fin.castSucc

/-- Concrete `3 × 2` public key matrix `M` over `ℤ/6ℤ[x₀, x₁, x₂]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def samplePublicKey : Matrix (Fin 3) (Fin 2) SamplePolyRing :=
  submatrixCols
    (squareKeyMatrix sampleUpperTransvections sampleLowerTransvections samplePerm₁ samplePerm₂)
    sampleColSelector

/-- Concrete `2 × 3` private left-inverse matrix `L` over `ℤ/6ℤ[x₀, x₁, x₂]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def samplePrivateKey : Matrix (Fin 2) (Fin 3) SamplePolyRing :=
  submatrixRows
    (squareKeyInvMatrix sampleUpperTransvections sampleLowerTransvections samplePerm₁ samplePerm₂)
    sampleColSelector

/-- Every transvection in `sampleUpperTransvections` is upper-triangular. -/
theorem sampleUpperTransvections_valid :
    ∀ t ∈ sampleUpperTransvections, IsUpperTransvection t := by
  intro t ht
  simp only [sampleUpperTransvections, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> simp only [isUpperTransvection_iff] <;> decide

/-- Every transvection in `sampleLowerTransvections` is lower-triangular. -/
theorem sampleLowerTransvections_valid :
    ∀ t ∈ sampleLowerTransvections, IsLowerTransvection t := by
  intro t ht
  simp only [sampleLowerTransvections, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> simp only [isLowerTransvection_iff] <;> decide

/-- The concrete column selector `sampleColSelector` is injective. -/
theorem sampleColSelector_injective : Function.Injective sampleColSelector :=
  Fin.castSucc_injective 2

/-- The concrete private and public matrices satisfy `samplePrivateKey * samplePublicKey = 1`. -/
theorem sampleKeys_left_inverse : samplePrivateKey * samplePublicKey = 1 :=
  keyGenLeftInverse_spec sampleUpperTransvections sampleLowerTransvections
    samplePerm₁ samplePerm₂ sampleColSelector_injective

private theorem samplePolyRing_zero_ne_one : (0 : SamplePolyRing) ≠ 1 := by
  intro h
  have h' := congrArg (MvPolynomial.eval 0) h
  simp only [map_zero, map_one] at h'
  exact absurd h' (by decide)

/-- Non-degeneracy of the concrete key pair: neither `samplePublicKey` nor `samplePrivateKey`
is zero. -/
theorem sampleKeys_ne_zero : samplePublicKey ≠ 0 ∧ samplePrivateKey ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro hZero
    have h1 : (samplePrivateKey * samplePublicKey) 0 0 =
        (1 : Matrix (Fin 2) (Fin 2) SamplePolyRing) 0 0 :=
      congrFun (congrFun sampleKeys_left_inverse 0) 0
    rw [hZero, Matrix.mul_zero, Matrix.zero_apply, Matrix.one_apply_eq] at h1
    exact samplePolyRing_zero_ne_one h1
  · intro hZero
    have h1 : (samplePrivateKey * samplePublicKey) 0 0 =
        (1 : Matrix (Fin 2) (Fin 2) SamplePolyRing) 0 0 :=
      congrFun (congrFun sampleKeys_left_inverse 0) 0
    rw [hZero, Matrix.zero_mul, Matrix.zero_apply, Matrix.one_apply_eq] at h1
    exact samplePolyRing_zero_ne_one h1

/-- Signing and verification succeed on any `U : Fin 2 → SamplePolyRing` for the concrete key
pair. -/
theorem sampleSignature_valid (U : Fin 2 → SamplePolyRing) :
    matrixVerify samplePublicKey U (matrixSign samplePrivateKey U) :=
  matrixVerify_matrixSign sampleKeys_left_inverse U

/-- Numerical verification succeeds at every evaluation point `a : Fin 3 → ZMod 6` for the
concrete key pair. -/
theorem sampleNumericalVerify_valid (U : Fin 2 → SamplePolyRing) (a : Fin 3 → ZMod 6) :
    numericalVerify samplePublicKey U (matrixSign samplePrivateKey U) a :=
  numericalVerify_of_matrixSign sampleKeys_left_inverse U a

/-- Dual public-key encryption followed by decryption recovers any `U : Fin 2 → SamplePolyRing`
for the concrete key pair. -/
theorem samplePke_roundtrip (U : Fin 2 → SamplePolyRing) :
    pkeDecrypt samplePublicKey id (pkeEncrypt samplePrivateKey id U) = U :=
  pkeDecrypt_pkeEncrypt sampleKeys_left_inverse (fun _ ↦ rfl) U

end ConcreteInstantiation

end Papers.arxiv_2306_08927

end
