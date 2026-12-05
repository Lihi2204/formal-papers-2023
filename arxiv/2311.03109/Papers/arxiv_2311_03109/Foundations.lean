module

public import PaperLib.LinearAlgebra.TensorProduct.EinsteinProduct.Basic
public import PaperLib.LinearAlgebra.TensorProduct.EinsteinProduct.SVD

/-!
# Foundations of the Einstein Product and Einstein SVD

Formalization of Section 2 of
*Tensor Golub Kahan based on Einstein product* (`arXiv:2311.03109v1`,
`Tsvds-Einstein_V4.tex`):

1. **Stacked Einstein tensors and last-mode calculus**: canonical identification between
   `Matrix (MultiIdx I) (Fin m) R`, stacked `(N + 1)`-mode tensors
   `MultiIdx (snocDim I m) → R`, and order-`(N, 1)` Einstein tensors
   `EinsteinTensor I (fun _ : Fin 1 ↦ m) R`, intertwining `Matrix.einsteinMul`,
   `Matrix.einsteinTranspose`, `Matrix.modeProdLast`, and `Matrix.tensorVecOuter`.
2. **Repaired Theorem 2.6 and dyadic expansion (Section 2, lines 203–252)**: full orthogonal
   Einstein SVD for arbitrary tensor shapes with nonnegative singular values and flattening-diagonal
   core, together with exact multi-index diagonal core structure under matched dimensions (`M = N`
   with `I = J`, or `M < N` with matching leading modes and positive trailing modes) and strict
   positivity of singular values under full flattening rank / invertibility.

## Main declarations

* `Papers.arxiv_2311_03109.einsteinStackTensor`,
  `Papers.arxiv_2311_03109.stackEinsteinTensorEquiv`,
  `Papers.arxiv_2311_03109.einsteinStackTensor_eq_tensorStack`,
  `Papers.arxiv_2311_03109.einsteinMul_einsteinStackTensor`,
  `Papers.arxiv_2311_03109.einsteinStackTensor_modeProdLast`,
  `Papers.arxiv_2311_03109.einsteinMul_modeProdLast_stack`,
  `Papers.arxiv_2311_03109.einsteinStackTensor_transpose_mul_self_iff`,
  `Papers.arxiv_2311_03109.einsteinOuterVecTensor`,
  `Papers.arxiv_2311_03109.einsteinOuterVecTensor_modeProdLast_rowVec`.
* `Papers.arxiv_2311_03109.exists_einsteinSVD_matched_eq`,
  `Papers.arxiv_2311_03109.exists_einsteinSVD_matched_lt`,
  `Papers.arxiv_2311_03109.exists_einsteinSVD_general`.

## Source correspondence

Corresponds to `Tsvds-Einstein_V4.tex`, Section 2 (lines 95–252):
* $n$-mode product, commutativity, and equation (2.1) (lines 102–139): `Matrix.modeProd`,
  `Matrix.modeProd_modeProd_comm`, `Matrix.modeProd_modeProd_same`,
  `Matrix.eq_modeProd_iff_modeUnfold` (`PaperLib.LinearAlgebra.EinsteinProduct.Basic`).
* Einstein product, transpose, diagonal, identity, inverse, inner product, trace, Frobenius norm,
  and Proposition 2.5 (lines 147–194): `Matrix.einsteinMul`, `Matrix.einsteinMulVec`,
  `Matrix.einsteinTranspose`, `Matrix.IsEinsteinDiag`, `Matrix.einsteinOne`,
  `Matrix.IsEinsteinInvertible`, `Matrix.einsteinInv`, `Matrix.einsteinTrace`,
  `Matrix.einsteinInner`, `Matrix.einsteinFrobNorm`, `Matrix.einsteinTranspose_einsteinMul`
  (`PaperLib.LinearAlgebra.EinsteinProduct.Basic`).
* Stacked last-mode representation (`[P_1, ..., P_m]` and `R ∘ v`):
  `Papers.arxiv_2311_03109.einsteinStackTensor`,
  `Papers.arxiv_2311_03109.stackEinsteinTensorEquiv`,
  `Papers.arxiv_2311_03109.einsteinMul_einsteinStackTensor`,
  `Papers.arxiv_2311_03109.einsteinStackTensor_modeProdLast`,
  `Papers.arxiv_2311_03109.einsteinMul_modeProdLast_stack`,
  `Papers.arxiv_2311_03109.einsteinStackTensor_transpose_mul_self_iff`,
  `Papers.arxiv_2311_03109.einsteinOuterVecTensor`,
  `Papers.arxiv_2311_03109.einsteinOuterVecTensor_modeProdLast_rowVec`.
* Repaired Theorem 2.6 and dyadic expansion (lines 203–252):
  `Papers.arxiv_2311_03109.exists_einsteinSVD_matched_eq`,
  `Papers.arxiv_2311_03109.exists_einsteinSVD_matched_lt`,
  `Papers.arxiv_2311_03109.exists_einsteinSVD_general`.

## Formalization notes

Theorem 2.6 and the subsequent dyadic expansion (lines 203–252) claim that every real tensor
`A : EinsteinTensor I J ℝ` (`M ≤ N`) admits a multi-index diagonal core `S` with strictly positive
singular values `μ_{i_1...i_M} > 0` summed up to `∏ min (I k) (J k)`. Both multi-index
diagonality and strict positivity fail in general (disproved in `WitnessesAndErrata`);
`Papers.arxiv_2311_03109.exists_einsteinSVD_matched_eq`,
`Papers.arxiv_2311_03109.exists_einsteinSVD_matched_lt`, and
`Papers.arxiv_2311_03109.exists_einsteinSVD_general` establish the exact repaired statements.
-/

@[expose] public section

namespace Papers.arxiv_2311_03109

open Matrix PaperLib.Matrix

/-! ### 1. Stacked Einstein Tensors and Last-Mode Calculus -/

section StackedOrderOne

section BasicStack
variable {R : Type*} {N M m p : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

/-- Embed a multi-column tensor matrix `P : Matrix (MultiIdx I) (Fin m) R` as an order-`(N, 1)`
Einstein tensor `EinsteinTensor I (fun _ : Fin 1 ↦ m) R` with column `(fun _ ↦ r)` equal to
slice `r` of `P`. -/
def einsteinStackTensor (P : Matrix (MultiIdx I) (Fin m) R) :
    EinsteinTensor I (fun _ : Fin 1 ↦ m) R :=
  Matrix.of fun i c ↦ P i (c 0)

/-- Definitional expansion of `Papers.arxiv_2311_03109.einsteinStackTensor`. -/
theorem einsteinStackTensor_def (P : Matrix (MultiIdx I) (Fin m) R) :
    einsteinStackTensor P = Matrix.of fun i c ↦ P i (c 0) := rfl

@[simp, grind =] theorem einsteinStackTensor_apply (P : Matrix (MultiIdx I) (Fin m) R)
    (i : MultiIdx I) (c : MultiIdx (fun _ : Fin 1 ↦ m)) :
    einsteinStackTensor P i c = P i (c 0) := rfl

end BasicStack

section EquivStack

/-- `R`-linear equivalence identifying order-`(N, 1)` Einstein tensors
`EinsteinTensor I (fun _ : Fin 1 ↦ m) R` with stacked `(N + 1)`-mode tensors
`MultiIdx (snocDim I m) → R`. -/
def stackEinsteinTensorEquiv (R : Type*) [Semiring R] {N m : ℕ} (I : Fin N → ℕ) :
    EinsteinTensor I (fun _ : Fin 1 ↦ m) R ≃ₗ[R] (MultiIdx (snocDim I m) → R) where
  toFun T := tensorStack (Matrix.of fun i r ↦ T i (fun _ ↦ r))
  invFun S := einsteinStackTensor ((tensorStackEquiv R I).symm S)
  map_add' _ _ := by ext idx; simp [tensorStack_apply]
  map_smul' _ _ := by ext idx; simp [tensorStack_apply]
  left_inv T := by
    ext i c
    have hc : c = fun _ ↦ c 0 := funext fun k ↦ by fin_cases k; rfl
    rw [hc]
    simp [einsteinStackTensor_apply, tensorStackEquiv_symm_apply]
  right_inv S := by
    rw [tensorStack_ext_iff]
    intro r
    ext i
    simp [einsteinStackTensor_apply, tensorStackEquiv_symm_apply, tensorStackSlice_apply]

/-- Definitional expansion of `Papers.arxiv_2311_03109.stackEinsteinTensorEquiv`. -/
theorem stackEinsteinTensorEquiv_def (R : Type*) [Semiring R] {N m : ℕ} (I : Fin N → ℕ)
    (T : EinsteinTensor I (fun _ : Fin 1 ↦ m) R) :
    stackEinsteinTensorEquiv R I T = tensorStack (Matrix.of fun i r ↦ T i (fun _ ↦ r)) := rfl

@[simp, grind =] theorem stackEinsteinTensorEquiv_einsteinStackTensor (R : Type*) [Semiring R]
    {N m : ℕ} (I : Fin N → ℕ) (P : Matrix (MultiIdx I) (Fin m) R) :
    stackEinsteinTensorEquiv R I (einsteinStackTensor P) = tensorStack P := rfl

@[simp, grind =] theorem stackEinsteinTensorEquiv_symm_tensorStack (R : Type*) [Semiring R]
    {N m : ℕ} (I : Fin N → ℕ) (P : Matrix (MultiIdx I) (Fin m) R) :
    (stackEinsteinTensorEquiv R I).symm (tensorStack P) = einsteinStackTensor P :=
  (stackEinsteinTensorEquiv R I).symm_apply_eq.mpr
    (stackEinsteinTensorEquiv_einsteinStackTensor R I P).symm

end EquivStack

section StackOps
variable {R : Type*} {N M m p : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

/-- Flattening `Papers.arxiv_2311_03109.einsteinStackTensor P` via
`Papers.arxiv_2311_03109.stackEinsteinTensorEquiv` agrees with `Matrix.tensorStack P`. -/
theorem einsteinStackTensor_eq_tensorStack [Semiring R] (P : Matrix (MultiIdx I) (Fin m) R) :
    stackEinsteinTensorEquiv R I (einsteinStackTensor P) = tensorStack P :=
  stackEinsteinTensorEquiv_einsteinStackTensor R I P

/-- Left Einstein contraction `A *_M [P_1, ..., P_m]` agrees with `Matrix.einsteinMulStack`
(`A * P`). -/
theorem einsteinMul_einsteinStackTensor [Semiring R] (A : EinsteinTensor I J R)
    (P : Matrix (MultiIdx J) (Fin m) R) :
    einsteinMul A (einsteinStackTensor P) = einsteinStackTensor (A * P) := by
  ext i c
  rw [einsteinMul_apply, einsteinStackTensor_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [einsteinStackTensor_apply]

/-- Compatibility of `Papers.arxiv_2311_03109.stackEinsteinTensorEquiv` with `Matrix.einsteinMul`
and `Matrix.einsteinMulStack`. -/
theorem stackEinsteinTensorEquiv_einsteinMul [Semiring R] (A : EinsteinTensor I J R)
    (T : EinsteinTensor J (fun _ : Fin 1 ↦ m) R) :
    stackEinsteinTensorEquiv R I (einsteinMul A T) =
      einsteinMulStack A (stackEinsteinTensorEquiv R J T) := by
  let P : Matrix (MultiIdx J) (Fin m) R := Matrix.of fun j r ↦ T j (fun _ ↦ r)
  have hT : T = einsteinStackTensor P := by
    ext j c
    have hc : c = fun _ ↦ c 0 := funext fun k ↦ by fin_cases k; rfl
    rw [hc]; rfl
  rw [hT, einsteinMul_einsteinStackTensor, stackEinsteinTensorEquiv_einsteinStackTensor,
    stackEinsteinTensorEquiv_einsteinStackTensor, einsteinMulStack_tensorStack]

/-- Last-mode product on an order-`(N, 1)` Einstein tensor `einsteinStackTensor P` equals
`einsteinStackTensor (P * Uᵀ)`. -/
theorem einsteinStackTensor_modeProdLast [CommSemiring R] (U : Matrix (Fin p) (Fin m) R)
    (P : Matrix (MultiIdx I) (Fin m) R) :
    (stackEinsteinTensorEquiv R I).symm
        (modeProdLast U (stackEinsteinTensorEquiv R I (einsteinStackTensor P))) =
      einsteinStackTensor (P * Uᵀ) := by
  rw [stackEinsteinTensorEquiv_einsteinStackTensor, modeProdLast_tensorStack,
    stackEinsteinTensorEquiv_symm_tensorStack]

/-- Associativity `A *_M (P ×_{M+1} U) = (A *_M P) ×_{N+1} U` expressed directly on stacked
Einstein tensors. -/
theorem einsteinMul_modeProdLast_stack [CommSemiring R] (A : EinsteinTensor I J R)
    (U : Matrix (Fin p) (Fin m) R) (P : Matrix (MultiIdx J) (Fin m) R) :
    einsteinMul A ((stackEinsteinTensorEquiv R J).symm (modeProdLast U (tensorStack P))) =
      (stackEinsteinTensorEquiv R I).symm
        (modeProdLast U
          (stackEinsteinTensorEquiv R I (einsteinMul A (einsteinStackTensor P)))) := by
  rw [modeProdLast_tensorStack, stackEinsteinTensorEquiv_symm_tensorStack,
    einsteinMul_einsteinStackTensor, einsteinMul_einsteinStackTensor,
    stackEinsteinTensorEquiv_einsteinStackTensor, modeProdLast_tensorStack,
    stackEinsteinTensorEquiv_symm_tensorStack, Matrix.mul_assoc]

/-- Pairwise Frobenius orthonormality of the columns of `P : Matrix (MultiIdx I) (Fin m) R` is
equivalent to `P_Eᵀ *_N P_E = I_1` on `einsteinStackTensor P`. -/
theorem einsteinStackTensor_transpose_mul_self_iff [Semiring R]
    (P : Matrix (MultiIdx I) (Fin m) R) :
    P.IsOrthonormalCols ↔
      einsteinMul (einsteinTranspose (einsteinStackTensor P)) (einsteinStackTensor P) =
        einsteinOne (fun _ : Fin 1 ↦ m) := by
  rw [einsteinStackTensor_def]
  exact einsteinMul_transpose_tensorStack_eq_one_iff P

/-- Order-`(N, 1)` tensor representation `r ∘ v` of `Matrix.tensorVecOuter r v`. -/
def einsteinOuterVecTensor [Mul R] (r : MultiIdx I → R) (v : Fin m → R) :
    EinsteinTensor I (fun _ : Fin 1 ↦ m) R :=
  einsteinStackTensor (Matrix.vecMulVec r v)

/-- Definitional expansion of `Papers.arxiv_2311_03109.einsteinOuterVecTensor`. -/
theorem einsteinOuterVecTensor_def [Mul R] (r : MultiIdx I → R) (v : Fin m → R) :
    einsteinOuterVecTensor r v = einsteinStackTensor (Matrix.vecMulVec r v) := rfl

@[simp, grind =] theorem stackEinsteinTensorEquiv_einsteinOuterVecTensor [Semiring R]
    (r : MultiIdx I → R) (v : Fin m → R) :
    stackEinsteinTensorEquiv R I (einsteinOuterVecTensor r v) = tensorVecOuter r v := by
  rw [einsteinOuterVecTensor_def, stackEinsteinTensorEquiv_einsteinStackTensor, tensorVecOuter_def]

/-- Row-vector contraction `((r ∘ e_j) ×_{N+1} uᵀ)` yields `u j • r` on
`einsteinOuterVecTensor`. -/
theorem einsteinOuterVecTensor_modeProdLast_rowVec [CommSemiring R] (r : MultiIdx I → R)
    (u : Fin m → R) (j : Fin m) :
    tensorStackSlice
        (modeProdLast (Matrix.replicateRow (Fin 1) u)
          (stackEinsteinTensorEquiv R I (einsteinOuterVecTensor r (Pi.single j 1)))) 0 =
      u j • r := by
  rw [stackEinsteinTensorEquiv_einsteinOuterVecTensor]
  exact tensorStackSlice_modeProdLast_tensorVecOuter_single r u j

end StackOps

end StackedOrderOne

/-! ### 2. Repaired Einstein SVD and Dyadic Expansion (Section 2, lines 203–252) -/

section RepairedEinsteinSVD

/-- **Repaired Theorem 2.6 (Arbitrary Shapes)**: every real Einstein tensor
`A : EinsteinTensor I J ℝ` admits an orthogonal Einstein SVD `A = U *_N S *_M Vᵀ` with
flattening-diagonal core `S`, `r = min (∏ p, I p) (∏ q, J q)` nonincreasing nonnegative
singular values `s_k ≥ 0`, and dyadic outer-product expansion `A = ∑ k, s_k (U_k ⊗ V_k)`. -/
theorem exists_einsteinSVD_general {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (A : EinsteinTensor I J ℝ) :
    ∃ D : EinsteinSVD I J,
      D.IsEinsteinSVD A ∧
        (∀ k, 0 ≤ D.s k) ∧
        Antitone D.s ∧
        A = ∑ k : Fin (min (∏ p, I p) (∏ q, J q)),
          D.s k • einsteinOuter (D.leftVec k) (D.rightVec k) := by
  obtain ⟨D, hD⟩ := exists_einsteinSVD A
  have hD' := (D.isEinsteinSVD_def A).mp hD
  exact ⟨D, hD, hD'.2.2.1, hD'.2.2.2.1, hD.eq_sum_smul_einsteinOuter⟩

/-- **Repaired Theorem 2.6 (`M = N`, `I = J`)**: every square-shape Einstein tensor
`A : EinsteinTensor I I ℝ` admits an Einstein SVD `A = U *_N S *_N Vᵀ` whose core `S` is
strictly multi-index diagonal (`S i j = D.s (colMajorEquiv I i)` if `i = j` else `0`), with
singular values strictly positive whenever `A` is invertible. -/
theorem exists_einsteinSVD_matched_eq {N : ℕ} {I : Fin N → ℕ} (A : EinsteinTensor I I ℝ) :
    ∃ D : EinsteinSVD I I,
      D.IsEinsteinSVD A ∧
        IsEinsteinDiag D.core ∧
        (∀ i j : MultiIdx I,
          D.core i j =
            if i = j then
              D.s (Fin.cast (min_self (∏ p, I p)).symm (colMajorEquiv I i))
            else 0) ∧
        A = ∑ k : Fin (min (∏ p, I p) (∏ q, I q)),
          D.s k • einsteinOuter (D.leftVec k) (D.rightVec k) ∧
        (IsEinsteinInvertible A → ∀ k, 0 < D.s k) := by
  obtain ⟨D, hD⟩ := exists_einsteinSVD A
  exact ⟨D, hD, EinsteinSVD.IsEinsteinSVD.isEinsteinDiag_core_of_eq D,
    fun i j ↦ D.core_apply_of_eq i j, hD.eq_sum_smul_einsteinOuter,
    fun hA k ↦ hD.s_pos_of_isEinsteinInvertible hA k⟩

/-- **Repaired Theorem 2.6 (`M < N`, Matched Leading Modes and Positive Trailing Modes)**:
every tensor `A : EinsteinTensor I J ℝ` with `M < N`, `I k = J k` for `k < M`, and `0 < I k` for
`M ≤ k` admits an Einstein SVD `A = U *_N S *_M Vᵀ` whose core `S` is multi-index diagonal with
exact slice support `(i_{M+1}, …, i_N) = (0, …, 0)` and `∏ q, J q` singular values matching
`∏ k, min (I k) (J k)`, all strictly positive whenever `einsteinRank A = ∏ q, J q`. -/
theorem exists_einsteinSVD_matched_lt {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (hMN : M < N) (hIJ : ∀ k : Fin M, I (Fin.castLE hMN.le k) = J k)
    (hpos : ∀ k : Fin N, M ≤ k.1 → 0 < I k) (A : EinsteinTensor I J ℝ) :
    ∃ D : EinsteinSVD I J,
      D.IsEinsteinSVD A ∧
        IsEinsteinDiag D.core ∧
        (∀ i : MultiIdx I, ∀ j : MultiIdx J,
          D.core i j =
            if (∀ k : Fin M, (i (Fin.castLE hMN.le k) : ℕ) = (j k : ℕ)) ∧
                (∀ k : Fin N, M ≤ k.1 → (i k : ℕ) = 0) then
              D.s (Fin.cast (min_eq_right (prod_le_prod_of_matched hMN hIJ hpos)).symm
                (colMajorEquiv J j))
            else 0) ∧
        (A = ∑ j : MultiIdx J,
          D.s (Fin.cast (min_eq_right (prod_le_prod_of_matched hMN hIJ hpos)).symm
            (colMajorEquiv J j)) •
            einsteinOuter
              (D.leftVec (Fin.cast (min_eq_right (prod_le_prod_of_matched hMN hIJ hpos)).symm
                (colMajorEquiv J j)))
              (D.rightVec (Fin.cast (min_eq_right (prod_le_prod_of_matched hMN hIJ hpos)).symm
                (colMajorEquiv J j)))) ∧
        (einsteinRank A = ∏ q, J q → ∀ k, 0 < D.s k) := by
  obtain ⟨D, hD⟩ := exists_einsteinSVD A
  have hmin : min (∏ p, I p) (∏ q, J q) = ∏ q, J q :=
    min_eq_right (prod_le_prod_of_matched hMN hIJ hpos)
  refine ⟨D, hD, EinsteinSVD.IsEinsteinSVD.isEinsteinDiag_core_of_matched_lt hMN hIJ hpos D,
    fun i j ↦ D.core_apply_of_matched_lt hMN hIJ hpos i j, ?_, ?_⟩
  · rw [hD.eq_sum_smul_einsteinOuter]
    refine Finset.sum_bij
      (fun k _ ↦ (colMajorEquiv J).symm (Fin.cast hmin k))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a b _ _ hab ↦ Fin.ext <| by
        have h1 := congrArg (colMajorEquiv J) hab
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
        simpa using congrArg Fin.val h1)
      (fun j _ ↦ ⟨Fin.cast hmin.symm (colMajorEquiv J j), Finset.mem_univ _, by
        rw [Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.symm_apply_apply]⟩)
      (fun k _ ↦ ?_)
    have hk : Fin.cast hmin.symm (colMajorEquiv J ((colMajorEquiv J).symm (Fin.cast hmin k))) = k :=
      by ext; simp
    rw [hk]
  · intro hrank k
    have hcard : (Finset.univ.filter fun r : Fin (min (∏ p, I p) (∏ q, J q)) ↦
        0 < D.s r).card = Fintype.card (Fin (min (∏ p, I p) (∏ q, J q))) := by
      rw [hD.card_pos_eq_einsteinRank, hrank, Fintype.card_fin, hmin]
    have hall := Finset.eq_univ_of_card _ hcard
    have hmem : k ∈ Finset.univ.filter (fun r : Fin (min (∏ p, I p) (∏ q, J q)) ↦ 0 < D.s r) := by
      rw [hall]; exact Finset.mem_univ k
    exact (Finset.mem_filter.mp hmem).2

end RepairedEinsteinSVD

end Papers.arxiv_2311_03109
