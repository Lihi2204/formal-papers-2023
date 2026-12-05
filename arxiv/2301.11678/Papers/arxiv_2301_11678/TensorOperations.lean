module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Welzel, Raphael A. Hauser,
   "Approximating Higher-Order Derivative Tensors Using Secant Updates", arXiv:2301.11678 (v2),
   https://arxiv.org/abs/2301.11678, DOI: https://doi.org/10.1137/23M1549687 (SIAM J. Optim.
   2024). Original paper copyright (c) 2023-2024 Karl Welzel and Raphael A. Hauser, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11678.TensorSpaces
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Outer Products, Matrix Actions, and Outer-Product Symmetrizer Splitting

Outer products `T₁ ⊗ T₂`, rank-one vector tensor powers `⊗^j v`, matrix-mode actions
`T[W₁, ..., W_p]` / `T[W]^p`, the `p = 2` matrix equivalence `ofMatrix`, and the outer-product
symmetrizer splitting identity for `arXiv:2301.11678v2`:

- **Outer products and vector powers**: `outerProd`, `vecTensor`, `outerPow`, with linearity,
  norm bounds, and contraction identities.
- **Matrix actions and `p = 2` bridge**: `tensorAllMatMul`, `tensorMatMul`, `tensorMatMulCLM`,
  `ofMatrix`, orthogonal `2`-norm invariance via `Matrix.unitaryGroup`.
- **Outer-product symmetrizer splitting**: `applyVec_castOrder_symmetrize_outerProd` for the
  telescoping binomial identity in Theorem 4.1, plus
  `symmetrize_outerProd_symmetrize_left`.

## Main declarations

- `Papers.«arxiv-2301.11678».outerProd`, `Papers.«arxiv-2301.11678».vecTensor`,
  `Papers.«arxiv-2301.11678».outerPow`.
- `Papers.«arxiv-2301.11678».tensorAllMatMul`, `Papers.«arxiv-2301.11678».tensorMatMul`,
  `Papers.«arxiv-2301.11678».tensorMatMulCLM`, `Papers.«arxiv-2301.11678».ofMatrix`.
- `Papers.«arxiv-2301.11678».applyVec_castOrder_symmetrize_outerProd`,
  `Papers.«arxiv-2301.11678».symmetrize_outerProd_symmetrize_left`.

## Source correspondence

- `arXiv:2301.11678v2`, Section 2 (lines 35–48, 72) and Section 4 (lines 223–226, 239):
  `outerProd`, `vecTensor`, `outerPow`, `tensorAllMatMul`, `tensorMatMul`,
  `opNorm_tensorAllMatMul_of_mem_unitaryGroup`, `applyVec_castOrder_symmetrize_outerProd`,
  `symmetrize_outerProd_symmetrize_left`.
-/

public section

namespace Papers.arxiv_2301_11678

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator

/-! ### Outer products `T₁ ⊗ T₂` and rank-one vector powers `⊗^j v` -/

section OuterProducts

/-- Outer product `(T₁ ⊗ T₂)[s₁, ..., s_{p₁+p₂}] = T₁[s₁, ..., s_{p₁}] * T₂[s_{p₁+1}, ...]`. -/
noncomputable def outerProd {n p₁ p₂ : ℕ} (T₁ : Tensor n p₁) (T₂ : Tensor n p₂) :
    Tensor n (p₁ + p₂) :=
  MultilinearMap.mkContinuous
    { toFun := fun s ↦
        T₁ (fun i ↦ s (Fin.castAdd p₂ i)) * T₂ (fun j ↦ s (Fin.natAdd p₁ j))
      map_update_add' := fun s k x y ↦ by
        by_cases hk : k.val < p₁
        · let k₁ : Fin p₁ := ⟨k.val, hk⟩
          have hk_eq : k = Fin.castAdd p₂ k₁ := Fin.ext rfl
          have h1 : ∀ w, (fun i : Fin p₁ ↦ Function.update s k w (Fin.castAdd p₂ i)) =
              Function.update (fun i ↦ s (Fin.castAdd p₂ i)) k₁ w := fun w ↦ by
            funext i; rw [hk_eq]; by_cases hi : i = k₁ <;> simp [hi]
          have h2 : ∀ w, (fun j : Fin p₂ ↦ Function.update s k w (Fin.natAdd p₁ j)) =
              fun j ↦ s (Fin.natAdd p₁ j) := fun w ↦ by
            funext j; rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
          simp only [h1, h2, T₁.map_update_add, add_mul]
        · let k₂ : Fin p₂ := ⟨k.val - p₁, by omega⟩
          have hk_eq : k = Fin.natAdd p₁ k₂ := Fin.ext (by dsimp [k₂]; omega)
          have h1 : ∀ w, (fun i : Fin p₁ ↦ Function.update s k w (Fin.castAdd p₂ i)) =
              fun i ↦ s (Fin.castAdd p₂ i) := fun w ↦ by
            funext i; rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
          have h2 : ∀ w, (fun j : Fin p₂ ↦ Function.update s k w (Fin.natAdd p₁ j)) =
              Function.update (fun j ↦ s (Fin.natAdd p₁ j)) k₂ w := fun w ↦ by
            funext j; rw [hk_eq]; by_cases hj : j = k₂ <;> simp [hj]
          simp only [h1, h2, T₂.map_update_add, mul_add]
      map_update_smul' := fun s k c x ↦ by
        by_cases hk : k.val < p₁
        · let k₁ : Fin p₁ := ⟨k.val, hk⟩
          have hk_eq : k = Fin.castAdd p₂ k₁ := Fin.ext rfl
          have h1 : ∀ w, (fun i : Fin p₁ ↦ Function.update s k w (Fin.castAdd p₂ i)) =
              Function.update (fun i ↦ s (Fin.castAdd p₂ i)) k₁ w := fun w ↦ by
            funext i; rw [hk_eq]; by_cases hi : i = k₁ <;> simp [hi]
          have h2 : ∀ w, (fun j : Fin p₂ ↦ Function.update s k w (Fin.natAdd p₁ j)) =
              fun j ↦ s (Fin.natAdd p₁ j) := fun w ↦ by
            funext j; rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
          simp only [h1, h2, T₁.map_update_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
        · let k₂ : Fin p₂ := ⟨k.val - p₁, by omega⟩
          have hk_eq : k = Fin.natAdd p₁ k₂ := Fin.ext (by dsimp [k₂]; omega)
          have h1 : ∀ w, (fun i : Fin p₁ ↦ Function.update s k w (Fin.castAdd p₂ i)) =
              fun i ↦ s (Fin.castAdd p₂ i) := fun w ↦ by
            funext i; rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
          have h2 : ∀ w, (fun j : Fin p₂ ↦ Function.update s k w (Fin.natAdd p₁ j)) =
              Function.update (fun j ↦ s (Fin.natAdd p₁ j)) k₂ w := fun w ↦ by
            funext j; rw [hk_eq]; by_cases hj : j = k₂ <;> simp [hj]
          simp only [h1, h2, T₂.map_update_smul, smul_eq_mul, RingHom.id_apply]; ring }
    (‖T₁‖ * ‖T₂‖) (fun s ↦ by
      change |T₁ (fun i ↦ s (Fin.castAdd p₂ i)) * T₂ (fun j ↦ s (Fin.natAdd p₁ j))| ≤ _
      rw [abs_mul]
      calc
        |T₁ (fun i ↦ s (Fin.castAdd p₂ i))| * |T₂ (fun j ↦ s (Fin.natAdd p₁ j))|
            ≤ (‖T₁‖ * ∏ i, ‖s (Fin.castAdd p₂ i)‖) *
                (‖T₂‖ * ∏ j, ‖s (Fin.natAdd p₁ j)‖) :=
              mul_le_mul (T₁.le_opNorm _) (T₂.le_opNorm _) (abs_nonneg _)
                (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
        _ = (‖T₁‖ * ‖T₂‖) * ∏ k : Fin (p₁ + p₂), ‖s k‖ := by
              rw [Fin.prod_univ_add]; ring)

@[simp, grind =] theorem outerProd_apply {n p₁ p₂ : ℕ} (T₁ : Tensor n p₁) (T₂ : Tensor n p₂)
    (s : Fin (p₁ + p₂) → EuclideanSpace ℝ (Fin n)) :
    outerProd T₁ T₂ s =
      T₁ (fun i ↦ s (Fin.castAdd p₂ i)) * T₂ (fun j ↦ s (Fin.natAdd p₁ j)) := by
  rfl

@[simp] theorem outerProd_zero_left {n p₁ p₂ : ℕ} (T₂ : Tensor n p₂) :
    outerProd (0 : Tensor n p₁) T₂ = 0 := by
  ext s; simp

@[simp] theorem outerProd_zero_right {n p₁ p₂ : ℕ} (T₁ : Tensor n p₁) :
    outerProd T₁ (0 : Tensor n p₂) = 0 := by
  ext s; simp

@[simp] theorem outerProd_add_left {n p₁ p₂ : ℕ} (A B : Tensor n p₁) (C : Tensor n p₂) :
    outerProd (A + B) C = outerProd A C + outerProd B C := by
  ext s; simp [add_mul]

@[simp] theorem outerProd_add_right {n p₁ p₂ : ℕ} (A : Tensor n p₁) (B C : Tensor n p₂) :
    outerProd A (B + C) = outerProd A B + outerProd A C := by
  ext s; simp [mul_add]

@[simp] theorem outerProd_smul_left {n p₁ p₂ : ℕ} (c : ℝ) (A : Tensor n p₁) (B : Tensor n p₂) :
    outerProd (c • A) B = c • outerProd A B := by
  ext s; simp [mul_assoc]

@[simp] theorem outerProd_smul_right {n p₁ p₂ : ℕ} (c : ℝ) (A : Tensor n p₁) (B : Tensor n p₂) :
    outerProd A (c • B) = c • outerProd A B := by
  ext s; simp; ring

theorem norm_outerProd_le {n p₁ p₂ : ℕ} (T₁ : Tensor n p₁) (T₂ : Tensor n p₂) :
    ‖outerProd T₁ T₂‖ ≤ ‖T₁‖ * ‖T₂‖ :=
  MultilinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _

/-- View a vector `v : EuclideanSpace ℝ (Fin n)` as a `1`-tensor `s ↦ ⟪v, s 0⟫_ℝ`. -/
noncomputable def vecTensor {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : Tensor n 1 :=
  (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).symm (innerSL ℝ v)

theorem vecTensor_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    vecTensor v =
      (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).symm (innerSL ℝ v) := by
  rfl

@[simp, grind =] theorem vecTensor_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (s : Fin 1 → EuclideanSpace ℝ (Fin n)) : vecTensor v s = ⟪v, s 0⟫_ℝ := by
  rfl

@[simp] theorem vecTensor_zero (n : ℕ) : vecTensor (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext s; simp

@[simp] theorem vecTensor_add {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    vecTensor (u + v) = vecTensor u + vecTensor v := by
  ext s; simp [inner_add_left]

@[simp] theorem vecTensor_smul {n : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    vecTensor (c • v) = c • vecTensor v := by
  ext s; simp [real_inner_smul_left]

@[simp] theorem norm_vecTensor {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : ‖vecTensor v‖ = ‖v‖ := by
  rw [vecTensor_def, LinearIsometryEquiv.norm_map, innerSL_apply_norm]

@[simp] theorem applyVec_vecTensor {n : ℕ} (v s : EuclideanSpace ℝ (Fin n)) :
    applyVec (vecTensor v) s =
      ContinuousMultilinearMap.uncurry0 ℝ (EuclideanSpace ℝ (Fin n)) ⟪v, s⟫_ℝ := by
  ext u; simp

/-- Elementary symmetric `j`-fold tensor power `⊗^j v` of a vector `v`. -/
noncomputable def outerPow {n : ℕ} (j : ℕ) (v : EuclideanSpace ℝ (Fin n)) : Tensor n j :=
  MultilinearMap.mkContinuous
    { toFun := fun s ↦ ∏ i : Fin j, ⟪v, s i⟫_ℝ
      map_update_add' := fun s i x y ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hrest : ∀ w, ∏ k ∈ Finset.univ.erase i, ⟪v, Function.update s i w k⟫_ℝ =
            ∏ k ∈ Finset.univ.erase i, ⟪v, s k⟫_ℝ := fun w ↦
          Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        simp [hrest, inner_add_right, add_mul]
      map_update_smul' := fun s i c x ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hrest : ∀ w, ∏ k ∈ Finset.univ.erase i, ⟪v, Function.update s i w k⟫_ℝ =
            ∏ k ∈ Finset.univ.erase i, ⟪v, s k⟫_ℝ := fun w ↦
          Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        simp [hrest, real_inner_smul_right, smul_eq_mul, mul_assoc] }
    (‖v‖ ^ j) (fun s ↦ by
      change |∏ i : Fin j, ⟪v, s i⟫_ℝ| ≤ ‖v‖ ^ j * ∏ i : Fin j, ‖s i‖
      rw [Finset.abs_prod]
      calc
        ∏ i : Fin j, |⟪v, s i⟫_ℝ| ≤ ∏ i : Fin j, ‖v‖ * ‖s i‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ abs_real_inner_le_norm v (s i)
        _ = ‖v‖ ^ j * ∏ i : Fin j, ‖s i‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin])

@[simp, grind =] theorem outerPow_apply {n j : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (s : Fin j → EuclideanSpace ℝ (Fin n)) : outerPow j v s = ∏ i : Fin j, ⟪v, s i⟫_ℝ := by
  rfl

theorem outerPow_zero {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    outerPow 0 v = ContinuousMultilinearMap.uncurry0 ℝ (EuclideanSpace ℝ (Fin n)) 1 := by
  ext s; simp

theorem outerPow_one {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    outerPow 1 v = vecTensor v := by
  ext s; simp

theorem isSymmetric_outerPow {n j : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    IsSymmetric (outerPow j v) := by
  rw [isSymmetric_iff]; intro σ s; simp only [outerPow_apply]
  exact Equiv.prod_comp σ (fun i ↦ ⟪v, s i⟫_ℝ)

@[simp] theorem applyVec_outerPow {n j : ℕ} (v s : EuclideanSpace ℝ (Fin n)) :
    applyVec (outerPow (j + 1) v) s = ⟪v, s⟫_ℝ • outerPow j v := by
  ext u; simp [Fin.prod_univ_succ]

theorem norm_outerPow_le {n j : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖outerPow j v‖ ≤ ‖v‖ ^ j :=
  MultilinearMap.mkContinuous_norm_le _ (pow_nonneg (norm_nonneg _) j) _

end OuterProducts

/-! ### Multi-mode matrix actions and `p = 2` matrix equivalence -/

section MatrixActions

/-- Multi-mode matrix application `(tensorAllMatMul T W)[s] = T (fun i ↦ (W i) s_i)`. -/
noncomputable def tensorAllMatMul {n p : ℕ} (T : Tensor n p)
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) : Tensor n p :=
  T.compContinuousLinearMap (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (W i))

theorem tensorAllMatMul_def {n p : ℕ} (T : Tensor n p)
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    tensorAllMatMul T W =
      T.compContinuousLinearMap (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (W i)) := by
  rfl

@[simp, grind =] theorem tensorAllMatMul_apply {n p : ℕ} (T : Tensor n p)
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) (s : Fin p → EuclideanSpace ℝ (Fin n)) :
    tensorAllMatMul T W s = T (fun i ↦ (W i).toEuclideanLin (s i)) := by
  simp [tensorAllMatMul_def]

/-- All-mode equal matrix application `T[W]^p[s₁, ..., s_p] = T[W s₁, ..., W s_p]`. -/
noncomputable def tensorMatMul {n p : ℕ} (T : Tensor n p) (W : Matrix (Fin n) (Fin n) ℝ) :
    Tensor n p :=
  tensorAllMatMul T (fun _ ↦ W)

theorem tensorMatMul_def {n p : ℕ} (T : Tensor n p) (W : Matrix (Fin n) (Fin n) ℝ) :
    tensorMatMul T W = tensorAllMatMul T (fun _ ↦ W) := by
  rfl

@[simp, grind =] theorem tensorMatMul_apply {n p : ℕ} (T : Tensor n p)
    (W : Matrix (Fin n) (Fin n) ℝ) (s : Fin p → EuclideanSpace ℝ (Fin n)) :
    tensorMatMul T W s = T (fun i ↦ W.toEuclideanLin (s i)) := by
  simp [tensorMatMul_def]

@[simp] theorem tensorMatMul_one {n p : ℕ} (T : Tensor n p) :
    tensorMatMul T (1 : Matrix (Fin n) (Fin n) ℝ) = T := by
  ext s; simp

theorem tensorMatMul_tensorMatMul {n p : ℕ} (T : Tensor n p)
    (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ) :
    tensorMatMul (tensorMatMul T W₁) W₂ = tensorMatMul T (W₁ * W₂) := by
  ext s; simp only [tensorMatMul_apply]; congr 1; funext i
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]

@[simp] theorem tensorMatMul_zero_left {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    tensorMatMul (0 : Tensor n p) W = 0 := by
  ext s; simp

@[simp] theorem tensorMatMul_add {n p : ℕ} (T₁ T₂ : Tensor n p) (W : Matrix (Fin n) (Fin n) ℝ) :
    tensorMatMul (T₁ + T₂) W = tensorMatMul T₁ W + tensorMatMul T₂ W := by
  ext s; simp

@[simp] theorem tensorMatMul_sub {n p : ℕ} (T₁ T₂ : Tensor n p) (W : Matrix (Fin n) (Fin n) ℝ) :
    tensorMatMul (T₁ - T₂) W = tensorMatMul T₁ W - tensorMatMul T₂ W := by
  ext s; simp

@[simp] theorem tensorMatMul_neg {n p : ℕ} (T : Tensor n p) (W : Matrix (Fin n) (Fin n) ℝ) :
    tensorMatMul (-T) W = -tensorMatMul T W := by
  ext s; simp

@[simp] theorem tensorMatMul_smul {n p : ℕ} (c : ℝ) (T : Tensor n p)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    tensorMatMul (c • T) W = c • tensorMatMul T W := by
  ext s; simp

theorem IsSymmetric.tensorMatMul {n p : ℕ} {T : Tensor n p} (hT : IsSymmetric T)
    (W : Matrix (Fin n) (Fin n) ℝ) : IsSymmetric (tensorMatMul T W) := by
  rw [isSymmetric_iff]; intro σ s
  simpa [Function.comp_def] using hT.apply_comp σ (fun i ↦ W.toEuclideanLin (s i))

theorem symmetrize_tensorMatMul {n p : ℕ} (T : Tensor n p) (W : Matrix (Fin n) (Fin n) ℝ) :
    symmetrize (tensorMatMul T W) = tensorMatMul (symmetrize T) W := by
  ext s; simp [Function.comp_def]

theorem applyVec_tensorMatMul {n p : ℕ} (T : Tensor n (p + 1)) (W : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) :
    applyVec (tensorMatMul T W) s = tensorMatMul (applyVec T (W.toEuclideanLin s)) W := by
  ext u; simp only [applyVec_apply, tensorMatMul_apply]; congr 1
  funext k; induction k using Fin.cases <;> rfl

theorem tensorMatMul_outerProd {n p₁ p₂ : ℕ} (T₁ : Tensor n p₁) (T₂ : Tensor n p₂)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    tensorMatMul (outerProd T₁ T₂) W =
      outerProd (tensorMatMul T₁ W) (tensorMatMul T₂ W) := by
  ext s; simp

theorem tensorMatMul_outerPow {n j : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) :
    tensorMatMul (outerPow j v) W = outerPow j (Wᵀ.toEuclideanLin v) := by
  ext s; simp only [tensorMatMul_apply, outerPow_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hAT : Wᵀ = Wᴴ := by ext a b; simp
  rw [hAT, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

theorem opNorm_tensorAllMatMul_le {n p : ℕ} (T : Tensor n p)
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    ‖tensorAllMatMul T W‖ ≤ ‖T‖ * ∏ i : Fin p, ‖W i‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) fun s ↦ ?_
  rw [tensorAllMatMul_apply, Real.norm_eq_abs]
  calc
    |T (fun i ↦ (W i).toEuclideanLin (s i))|
        ≤ ‖T‖ * ∏ i : Fin p, ‖(W i).toEuclideanLin (s i)‖ := T.le_opNorm _
    _ ≤ ‖T‖ * ∏ i : Fin p, ‖W i‖ * ‖s i‖ := by
          refine mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_) (norm_nonneg _)
          rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.cstar_norm_def]
          exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (W i)).le_opNorm (s i)
    _ = (‖T‖ * ∏ i : Fin p, ‖W i‖) * ∏ i : Fin p, ‖s i‖ := by
          rw [Finset.prod_mul_distrib, mul_assoc]

theorem opNorm_tensorMatMul_le {n p : ℕ} (T : Tensor n p) (W : Matrix (Fin n) (Fin n) ℝ) :
    ‖tensorMatMul T W‖ ≤ ‖T‖ * ‖W‖ ^ p := by
  rw [tensorMatMul_def]
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    opNorm_tensorAllMatMul_le T (fun _ ↦ W)

theorem opNorm_tensorAllMatMul_of_mem_unitaryGroup {n p : ℕ} (T : Tensor n p)
    {Q : Fin p → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, Q i ∈ Matrix.unitaryGroup (Fin n) ℝ) :
    ‖tensorAllMatMul T Q‖ = ‖T‖ := by
  have hle : ∀ (A : Tensor n p) {U : Fin p → Matrix (Fin n) (Fin n) ℝ},
      (∀ i, U i ∈ Matrix.unitaryGroup (Fin n) ℝ) → ‖tensorAllMatMul A U‖ ≤ ‖A‖ := fun A U hU ↦ by
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun s ↦ ?_
    rw [tensorAllMatMul_apply, Real.norm_eq_abs]
    refine (A.le_opNorm _).trans_eq ?_
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show (U i).toEuclideanLin (s i) =
        Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U i, hU i⟩ (s i) by
      rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply]]
    exact (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U i, hU i⟩).norm_map (s i)
  refine le_antisymm (hle T hQ) ?_
  have hQinv : ∀ i, (Q i)ᴴ ∈ Matrix.unitaryGroup (Fin n) ℝ := fun i ↦
    Matrix.mem_unitaryGroup_iff'.mpr (Matrix.mem_unitaryGroup_iff.mp (hQ i))
  have hrec : tensorAllMatMul (tensorAllMatMul T Q) (fun i ↦ (Q i)ᴴ) = T := by
    ext s; simp only [tensorAllMatMul_apply]; congr 1; funext i
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    have hmul : Q i * (Q i)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hQ i)
    rw [hmul]; simp
  conv_lhs => rw [← hrec]
  exact hle _ hQinv

theorem opNorm_tensorMatMul_of_mem_unitaryGroup {n p : ℕ} (T : Tensor n p)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℝ) :
    ‖tensorMatMul T Q‖ = ‖T‖ :=
  opNorm_tensorAllMatMul_of_mem_unitaryGroup T (fun _ ↦ hQ)

/-- Continuous linear map `T ↦ tensorMatMul T W` for commuting with integrals. -/
noncomputable def tensorMatMulCLM {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    Tensor n p →L[ℝ] Tensor n p :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ tensorMatMul T W
      map_add' := fun T₁ T₂ ↦ tensorMatMul_add T₁ T₂ W
      map_smul' := fun c T ↦ tensorMatMul_smul c T W }
    (‖W‖ ^ p) (fun T ↦ (opNorm_tensorMatMul_le T W).trans_eq (mul_comm _ _))

@[simp, grind =] theorem tensorMatMulCLM_apply {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (T : Tensor n p) : tensorMatMulCLM W T = tensorMatMul T W := by
  rfl

/-- Convert a real `n × n` matrix `B` to a `2`-tensor `s ↦ ⟪s 0, B s 1⟫_ℝ`. -/
noncomputable def ofMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Tensor n 2 :=
  MultilinearMap.mkContinuous
    { toFun := fun s ↦ ⟪s 0, B.toEuclideanLin (s 1)⟫_ℝ
      map_update_add' := fun s i x y ↦ by
        fin_cases i
        · simp [inner_add_left]
        · simp [inner_add_right]
      map_update_smul' := fun s i c x ↦ by
        fin_cases i
        · simp [real_inner_smul_left]
        · simp [real_inner_smul_right] }
    ‖B‖ (fun s ↦ by
      rw [Real.norm_eq_abs, Fin.prod_univ_two]
      refine (abs_real_inner_le_norm (s 0) (B.toEuclideanLin (s 1))).trans ?_
      have hB : ‖B.toEuclideanLin (s 1)‖ ≤ ‖B‖ * ‖s 1‖ := by
        rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.cstar_norm_def]
        exact (Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm (s 1)
      linarith [mul_le_mul_of_nonneg_left hB (norm_nonneg (s 0))])

@[simp, grind =] theorem ofMatrix_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    ofMatrix B s = ⟪s 0, B.toEuclideanLin (s 1)⟫_ℝ := by
  rfl

theorem isSymmetric_ofMatrix_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    IsSymmetric (ofMatrix B) ↔ B.IsSymm := by
  rw [isSymmetric_iff]
  constructor
  · intro h; ext i j
    have hswap :=
      h (Equiv.swap (0 : Fin 2) 1) ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
    simp only [ofMatrix_apply, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hswap
    have heval : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n),
        ⟪EuclideanSpace.single a (1 : ℝ), M.toEuclideanLin (EuclideanSpace.single b 1)⟫_ℝ =
          M a b := fun M a b ↦ by
      simp [EuclideanSpace.single, PiLp.inner_apply, Matrix.toLpLin_apply]
    rw [Matrix.transpose_apply]; rwa [heval B j i, heval B i j] at hswap
  · intro h σ s
    have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
      have hk0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
      have hk1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
      rcases hk0 with h0 | h0 <;> rcases hk1 with h1 | h1
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
      · left; ext k; fin_cases k <;> simp [h0, h1]
      · right; ext k; fin_cases k <;> simp [h0, h1]
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    rcases hσ with rfl | rfl
    · simp
    · simp only [ofMatrix_apply, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      have hBH : B = Bᴴ := by ext i j; simpa using (congrFun (congrFun h.eq i) j).symm
      conv_lhs =>
        rw [real_inner_comm, hBH, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          LinearMap.adjoint_inner_left]

theorem tensorMatMul_ofMatrix {n : ℕ} (B W : Matrix (Fin n) (Fin n) ℝ) :
    tensorMatMul (ofMatrix B) W = ofMatrix (Wᵀ * B * W) := by
  ext s
  simp only [tensorMatMul_apply, ofMatrix_apply]
  have hWT : Wᴴ = Wᵀ := by ext i j; simp
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hWT,
    ← LinearMap.comp_apply (f := Wᵀ.toEuclideanLin), ← Matrix.toLpLin_mul_same,
    ← LinearMap.comp_apply (f := (Wᵀ * B).toEuclideanLin), ← Matrix.toLpLin_mul_same]

end MatrixActions

/-! ### Outer-product symmetrizer splitting -/

section SymmetrizeSplitting

/-- Decomposition of `Equiv.Perm (Fin (q + 1))` into position of `0` and permutation of `Fin q`
for all `q : ℕ`. -/
private noncomputable def permSuccInsert {q : ℕ} (i : Fin (q + 1)) (σ : Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (q + 1)) :=
  Equiv.ofBijective (Fin.cases i (Fin.succAbove i ∘ σ)) (by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun j k h ↦ ?_, rfl⟩
    induction j using Fin.cases <;> induction k using Fin.cases <;> aesop)

private lemma permSuccInsert_symm_self {q : ℕ} (i : Fin (q + 1)) (σ : Equiv.Perm (Fin q)) :
    (permSuccInsert i σ).symm i = 0 :=
  (permSuccInsert i σ).injective (by simp [permSuccInsert])

private lemma permSuccInsert_symm_succAbove {q : ℕ} (i : Fin (q + 1)) (σ : Equiv.Perm (Fin q))
    (j : Fin q) : (permSuccInsert i σ).symm (i.succAbove (σ j)) = j.succ :=
  (permSuccInsert i σ).injective (by simp [permSuccInsert])

private lemma permSuccInsert_uncurry_bijective (q : ℕ) :
    Function.Bijective (permSuccInsert (q := q)).uncurry := by
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨fun ⟨i, σ⟩ ⟨i', σ'⟩ h ↦ ?_, ?_⟩
  · obtain rfl : i = i' := by simpa [permSuccInsert] using congr($h 0)
    obtain rfl : σ = σ' := by
      ext j : 1; simpa [permSuccInsert] using congr($h j.succ)
    rfl
  · rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, Nat.factorial_succ q]

private noncomputable def permSuccEquiv (q : ℕ) :
    Equiv.Perm (Fin (q + 1)) ≃ Fin (q + 1) × Equiv.Perm (Fin q) :=
  (Equiv.ofBijective _ (permSuccInsert_uncurry_bijective q)).symm

private lemma permSuccInsert_symm_comp_cons {n q : ℕ} (s : EuclideanSpace ℝ (Fin n))
    (u : Fin q → EuclideanSpace ℝ (Fin n)) (i : Fin (q + 1)) (τ : Equiv.Perm (Fin q)) :
    Fin.cons s u ∘ (permSuccInsert i τ.symm).symm =
      Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) i s (u ∘ τ) := by
  funext k; refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
  · rw [Function.comp_apply, permSuccInsert_symm_self, Fin.cons_zero, Fin.insertNth_apply_same]
  · have hj : i.succAbove j = i.succAbove (τ.symm (τ j)) := by simp
    rw [hj, Function.comp_apply, permSuccInsert_symm_succAbove, Fin.cons_succ, ← hj,
      Fin.insertNth_apply_succAbove]
    rfl

private lemma insertNth_eq_applyVec_of_isSymmetric {n q : ℕ} {B : Tensor n (q + 1)}
    (hB : IsSymmetric B) (i : Fin (q + 1)) (s : EuclideanSpace ℝ (Fin n))
    (x : Fin q → EuclideanSpace ℝ (Fin n)) :
    B (Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) i s x) = applyVec B s x := by
  have h1 : Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) i s
      (x ∘ ⇑(1 : Equiv.Perm (Fin q))) =
      Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) i s x := by
    simp
  rw [← h1, ← permSuccInsert_symm_comp_cons s x i 1, applyVec_apply, hB.apply_comp]

private lemma val_succAbove {m : ℕ} (i : Fin (m + 1)) (j : Fin m) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

/-- **Symmetric outer-product contraction formula**: for symmetric tensors `B₁ : Tensor n (a + 1)`
and `B₂ : Tensor n (b + 1)` with `a + 1 + (b + 1) = q + 1`, contracting `P_{\mathrm{sym}}(B₁ ⊗ B₂)`
against a vector `s` splits into `((a + 1)/(q + 1)) P_{\mathrm{sym}}(B₁[s] ⊗ B₂) + ((b + 1)/(q + 1))
P_{\mathrm{sym}}(B₁ ⊗ B₂[s])`. -/
theorem applyVec_castOrder_symmetrize_outerProd {n a b q : ℕ}
    (h : (a + 1) + (b + 1) = q + 1) (h₁ : a + (b + 1) = q) (h₂ : (a + 1) + b = q)
    {B₁ : Tensor n (a + 1)} {B₂ : Tensor n (b + 1)} (hB₁ : IsSymmetric B₁)
    (hB₂ : IsSymmetric B₂) (s : EuclideanSpace ℝ (Fin n)) :
    applyVec (castOrder h (symmetrize (outerProd B₁ B₂))) s =
      ((a + 1 : ℝ) / ((q + 1 : ℕ) : ℝ)) •
          castOrder h₁ (symmetrize (outerProd (applyVec B₁ s) B₂)) +
        ((b + 1 : ℝ) / ((q + 1 : ℕ) : ℝ)) •
          castOrder h₂ (symmetrize (outerProd B₁ (applyVec B₂ s))) := by
  rw [← symmetrize_castOrder h, ← symmetrize_castOrder h₁, ← symmetrize_castOrder h₂]
  ext u
  rw [applyVec_apply, symmetrize_apply]
  let ePerm : Fin (q + 1) × Equiv.Perm (Fin q) ≃ Equiv.Perm (Fin (q + 1)) :=
    { toFun := fun ⟨i, τ⟩ ↦ (permSuccInsert i τ.symm).symm
      invFun := fun σ ↦
        let p := permSuccEquiv q σ.symm
        (p.1, p.2.symm)
      left_inv := fun ⟨i, τ⟩ ↦ by
        change (let p := permSuccEquiv q (permSuccInsert i τ.symm); (p.1, p.2.symm)) = (i, τ)
        have hp : permSuccEquiv q (permSuccInsert i τ.symm) = (i, τ.symm) :=
          (permSuccEquiv q).apply_symm_apply (i, τ.symm)
        rw [hp]; simp
      right_inv := fun σ ↦ by
        dsimp
        have hp : (permSuccEquiv q).symm (permSuccEquiv q σ.symm) = σ.symm :=
          (permSuccEquiv q).symm_apply_apply σ.symm
        change (permSuccInsert (permSuccEquiv q σ.symm).1 (permSuccEquiv q σ.symm).2.symm.symm).symm
            = σ
        simp only [Equiv.symm_symm]
        have hp' : permSuccInsert (permSuccEquiv q σ.symm).1 (permSuccEquiv q σ.symm).2 = σ.symm :=
          hp
        rw [hp', Equiv.symm_symm] }
  have hperm_sum : (∑ σ : Equiv.Perm (Fin (q + 1)),
      castOrder h (outerProd B₁ B₂) (Fin.cons s u ∘ σ)) =
      ∑ i : Fin (q + 1), ∑ τ : Equiv.Perm (Fin q),
        outerProd B₁ B₂
          ((Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) i s (u ∘ τ)) ∘
            Fin.cast h) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv ePerm.symm _ _ fun σ ↦ ?_
    have hcomp : σ = (permSuccInsert (ePerm.symm σ).1 (ePerm.symm σ).2.symm).symm :=
      (ePerm.apply_symm_apply σ).symm
    rw [castOrder_apply]
    conv_lhs =>
      rw [hcomp, show (fun i : Fin ((a + 1) + (b + 1)) ↦
          (Fin.cons s u ∘ (permSuccInsert (ePerm.symm σ).1 (ePerm.symm σ).2.symm).symm)
            (Fin.cast h i)) =
          ((Fin.cons s u ∘ (permSuccInsert (ePerm.symm σ).1 (ePerm.symm σ).2.symm).symm) ∘
            Fin.cast h) from rfl, permSuccInsert_symm_comp_cons]
  rw [hperm_sum]
  let eIdx : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin (q + 1) :=
    finSumFinEquiv.trans (finCongr h)
  rw [← Fintype.sum_equiv eIdx
    (fun z ↦ ∑ τ : Equiv.Perm (Fin q),
      outerProd B₁ B₂
        (((Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) (eIdx z) s (u ∘ τ))) ∘
          Fin.cast h))
    (fun i ↦ ∑ τ : Equiv.Perm (Fin q),
      outerProd B₁ B₂
        ((Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) i s (u ∘ τ)) ∘
          Fin.cast h)) (fun _ ↦ rfl)]
  rw [Fintype.sum_sum_type]
  have hleft : ∀ i₀ : Fin (a + 1), ∀ τ : Equiv.Perm (Fin q),
      outerProd B₁ B₂
          (((Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) (eIdx (Sum.inl i₀)) s
            (u ∘ τ))) ∘ Fin.cast h) =
        outerProd (applyVec B₁ s) B₂ ((u ∘ τ) ∘ Fin.cast h₁) := fun i₀ τ ↦ by
    rw [outerProd_apply, outerProd_apply]
    have hfirst : (fun r : Fin (a + 1) ↦
        Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) (eIdx (Sum.inl i₀)) s (u ∘ τ)
          (Fin.cast h (Fin.castAdd (b + 1) r))) =
        Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) i₀ s
          (fun j : Fin a ↦ (u ∘ τ) (Fin.cast h₁ (Fin.castAdd (b + 1) j))) := by
      funext r; refine Fin.succAboveCases i₀ ?_ (fun j ↦ ?_) r
      · have he : Fin.cast h (Fin.castAdd (b + 1) i₀) = eIdx (Sum.inl i₀) := by
          apply Fin.ext; simp [eIdx]
        rw [Fin.insertNth_apply_same, he, Fin.insertNth_apply_same]
      · have hsuc : Fin.cast h (Fin.castAdd (b + 1) (i₀.succAbove j)) =
            (eIdx (Sum.inl i₀)).succAbove (Fin.cast h₁ (Fin.castAdd (b + 1) j)) := by
          apply Fin.ext
          simp only [eIdx, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
            Fin.val_cast, Fin.val_castAdd, val_succAbove]
        rw [hsuc, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    have hsecond : (fun j : Fin (b + 1) ↦
        Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) (eIdx (Sum.inl i₀)) s (u ∘ τ)
          (Fin.cast h (Fin.natAdd (a + 1) j))) =
        (fun j : Fin (b + 1) ↦ (u ∘ τ) (Fin.cast h₁ (Fin.natAdd a j))) := by
      funext j
      have hsuc : Fin.cast h (Fin.natAdd (a + 1) j) =
          (eIdx (Sum.inl i₀)).succAbove (Fin.cast h₁ (Fin.natAdd a j)) := by
        apply Fin.ext
        simp only [eIdx, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
          Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, val_succAbove]
        split_ifs <;> omega
      rw [hsuc, Fin.insertNth_apply_succAbove]
    change B₁ (fun r ↦ Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n))
          (eIdx (Sum.inl i₀)) s (u ∘ τ) (Fin.cast h (Fin.castAdd (b + 1) r))) *
      B₂ (fun j ↦ Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n))
          (eIdx (Sum.inl i₀)) s (u ∘ τ) (Fin.cast h (Fin.natAdd (a + 1) j))) = _
    rw [hfirst, hsecond, insertNth_eq_applyVec_of_isSymmetric hB₁]
    rfl
  have hright : ∀ j₀ : Fin (b + 1), ∀ τ : Equiv.Perm (Fin q),
      outerProd B₁ B₂
          (((Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) (eIdx (Sum.inr j₀)) s
            (u ∘ τ))) ∘ Fin.cast h) =
        outerProd B₁ (applyVec B₂ s) ((u ∘ τ) ∘ Fin.cast h₂) := fun j₀ τ ↦ by
    rw [outerProd_apply, outerProd_apply]
    have hfirst : (fun r : Fin (a + 1) ↦
        Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) (eIdx (Sum.inr j₀)) s (u ∘ τ)
          (Fin.cast h (Fin.castAdd (b + 1) r))) =
        (fun r : Fin (a + 1) ↦ (u ∘ τ) (Fin.cast h₂ (Fin.castAdd b r))) := by
      funext r
      have hsuc : Fin.cast h (Fin.castAdd (b + 1) r) =
          (eIdx (Sum.inr j₀)).succAbove (Fin.cast h₂ (Fin.castAdd b r)) := by
        apply Fin.ext
        simp only [eIdx, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
          Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, val_succAbove]
        split_ifs <;> omega
      rw [hsuc, Fin.insertNth_apply_succAbove]
    have hsecond : (fun j : Fin (b + 1) ↦
        Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) (eIdx (Sum.inr j₀)) s (u ∘ τ)
          (Fin.cast h (Fin.natAdd (a + 1) j))) =
        Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) j₀ s
          (fun k : Fin b ↦ (u ∘ τ) (Fin.cast h₂ (Fin.natAdd (a + 1) k))) := by
      funext j; refine Fin.succAboveCases j₀ ?_ (fun k ↦ ?_) j
      · have he : Fin.cast h (Fin.natAdd (a + 1) j₀) = eIdx (Sum.inr j₀) := by
          apply Fin.ext; simp [eIdx]
        rw [Fin.insertNth_apply_same, he, Fin.insertNth_apply_same]
      · have hsuc : Fin.cast h (Fin.natAdd (a + 1) (j₀.succAbove k)) =
            (eIdx (Sum.inr j₀)).succAbove (Fin.cast h₂ (Fin.natAdd (a + 1) k)) := by
          apply Fin.ext
          simp only [eIdx, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
            Fin.val_cast, Fin.val_natAdd, val_succAbove]
          split_ifs <;> omega
        rw [hsuc, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    change B₁ (fun r ↦ Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n))
          (eIdx (Sum.inr j₀)) s (u ∘ τ) (Fin.cast h (Fin.castAdd (b + 1) r))) *
      B₂ (fun j ↦ Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n))
          (eIdx (Sum.inr j₀)) s (u ∘ τ) (Fin.cast h (Fin.natAdd (a + 1) j))) = _
    rw [hfirst, hsecond, insertNth_eq_applyVec_of_isSymmetric hB₂]
    rfl
  simp_rw [hleft, hright, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [add_apply, smul_apply, symmetrize_apply, castOrder_apply, smul_eq_mul,
    Nat.factorial_succ]
  have hqfac : (Nat.factorial q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
  push_cast
  have hsum1 :
      (∑ σ : Equiv.Perm (Fin q),
          outerProd (applyVec B₁ s) B₂ (fun x ↦ (u ∘ ⇑σ) (Fin.cast h₁ x))) =
        ∑ τ : Equiv.Perm (Fin q), outerProd (applyVec B₁ s) B₂ ((u ∘ ⇑τ) ∘ Fin.cast h₁) := rfl
  have hsum2 :
      (∑ σ : Equiv.Perm (Fin q),
          outerProd B₁ (applyVec B₂ s) (fun x ↦ (u ∘ ⇑σ) (Fin.cast h₂ x))) =
        ∑ τ : Equiv.Perm (Fin q), outerProd B₁ (applyVec B₂ s) ((u ∘ ⇑τ) ∘ Fin.cast h₂) := rfl
  rw [hsum1, hsum2]
  field_simp [hqfac, hq1]

/-- Symmetrizing the left factor inside `symmetrize (outerProd (symmetrize A) B)` is redundant. -/
theorem symmetrize_outerProd_symmetrize_left {n a b : ℕ} (A : Tensor n a) (B : Tensor n b) :
    symmetrize (outerProd (symmetrize A) B) = symmetrize (outerProd A B) := by
  have hfac : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hrew : outerProd (symmetrize A) B =
      ((Nat.factorial a : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin a), outerProd (permAct σ A) B := by
    ext v; simp [symmetrize_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [hrew, symmetrize_smul, symmetrize_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin a),
      symmetrize (outerProd (permAct σ A) B) = symmetrize (outerProd A B) := fun σ ↦ by
    let σ' : Equiv.Perm (Fin (a + b)) :=
      { toFun := fun k ↦
          if hk : k.val < a then Fin.castAdd b (σ ⟨k.val, hk⟩) else k
        invFun := fun k ↦
          if hk : k.val < a then Fin.castAdd b (σ.symm ⟨k.val, hk⟩) else k
        left_inv := fun k ↦ by
          by_cases hk : k.val < a
          · simp [hk]
          · simp [hk]
        right_inv := fun k ↦ by
          by_cases hk : k.val < a
          · simp [hk]
          · simp [hk] }
    have hperm : outerProd (permAct σ A) B = permAct σ' (outerProd A B) := by
      ext v; simp only [outerProd_apply, permAct_apply, Function.comp_apply]
      congr 1
      · congr 1; funext i
        change v (Fin.castAdd b (σ i)) = v (σ' (Fin.castAdd b i))
        congr 1
        simp only [σ', Equiv.coe_fn_mk, Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta]
      · congr 1; funext j
        congr 1
        simp only [σ', Equiv.coe_fn_mk, Fin.val_natAdd, show ¬ a + j.val < a by omega, ↓reduceDIte]
    rw [hperm, symmetrize_permAct]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hfac, one_smul]

end SymmetrizeSplitting

end Papers.arxiv_2301_11678
