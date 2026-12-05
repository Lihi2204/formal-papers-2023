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

public import PaperLib.LinearAlgebra.TensorProduct.RealTensor
public import Papers.arxiv_2301_11678.StepProjections
public import Papers.arxiv_2301_11678.TensorOperations

import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Frobenius Inner Product, Norm Equivalence, Orthogonal Splitting, and Householder Alignment

Frobenius inner product and norm on `Tensor n p`, isometric equivalence with
`RealTensor p (fun _ ↦ n)`, operator/Frobenius norm equivalence, unitary invariance, matrix-action
submultiplicativity, orthogonal projection norm splitting, and Householder coordinate alignment for
`arXiv:2301.11678v2`:

- **Frobenius structure and finite dimensionality**: `tensorToRealTensor`, `frobInner`, `frobNorm`,
  `finiteDimensional_tensor`, permutation invariance, symmetrization orthogonality, and
  outer-product contraction adjunction.
- **Norm bounds and orthogonal splitting**: `opNorm_le_frobNorm`,
  `frobNorm_le_sqrt_pow_mul_opNorm`, unitary invariance of `frobInner`/`frobNorm`,
  `frobNorm_tensorAllMatMul_le`, `frobNorm_tensorMatMul_le`,
  and `frobNorm_sq_orthComplProj_split`.
- **Householder alignment**: `exists_householder_unitary_mulVec_single` mapping `e₀` to a nonzero
  multiple of `s`.

## Main declarations

- `Papers.«arxiv-2301.11678».tensorToRealTensor`,
  `Papers.«arxiv-2301.11678».finiteDimensional_tensor`,
  `Papers.«arxiv-2301.11678».frobInner`, `Papers.«arxiv-2301.11678».frobNorm`.
- `Papers.«arxiv-2301.11678».opNorm_le_frobNorm`,
  `Papers.«arxiv-2301.11678».frobNorm_le_sqrt_pow_mul_opNorm`,
  `Papers.«arxiv-2301.11678».frobInner_tensorAllMatMul_of_mem_unitaryGroup`,
  `Papers.«arxiv-2301.11678».frobNorm_tensorAllMatMul_le`,
  `Papers.«arxiv-2301.11678».frobNorm_tensorMatMul_le`.
- `Papers.«arxiv-2301.11678».frobInner_outerProd_vecTensor`,
  `Papers.«arxiv-2301.11678».frobInner_symmetrize_outerProd_vecTensor`,
  `Papers.«arxiv-2301.11678».frobNorm_sq_orthComplProj_split`,
  `Papers.«arxiv-2301.11678».exists_householder_unitary_mulVec_single`.

## Source correspondence

- `arXiv:2301.11678v2`, Section 2 (lines 61–80), Section 4 (line 195), and Section 5.4
  (lines 798–811, 822–832, 858).
-/

public section

namespace Papers.arxiv_2301_11678

open PaperLib
open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator

/-! ### Isometric equivalence with `RealTensor` and Frobenius structure -/

section FrobeniusStructure

private noncomputable def realTensorToTensor {n p : ℕ} (A : RealTensor p (fun _ ↦ n)) :
    Tensor n p :=
  MultilinearMap.mkContinuous
    { toFun := fun s ↦ RealTensor.eval A s
      map_update_add' := fun s i x y ↦ by convert RealTensor.eval_update_add A s i x y
      map_update_smul' := fun s i c x ↦ by
        rw [smul_eq_mul]
        convert RealTensor.eval_update_smul A s i c x }
    ‖A‖ (fun s ↦ by
      rw [Real.norm_eq_abs]
      exact RealTensor.abs_eval_le_norm_mul_prod_norm A s)

/-- Canonical linear equivalence identifying `Tensor n p` with the Euclidean array space
`RealTensor p (fun _ ↦ n)`. -/
noncomputable def tensorToRealTensor {n p : ℕ} : Tensor n p ≃ₗ[ℝ] RealTensor p (fun _ ↦ n) where
  toFun T := WithLp.toLp 2 (fun I : Fin p → Fin n ↦ T (fun j ↦ EuclideanSpace.single (I j) 1))
  map_add' _ _ := by ext I; simp
  map_smul' _ _ := by ext I; simp
  invFun := realTensorToTensor
  left_inv T := by
    ext s
    change RealTensor.eval (WithLp.toLp 2 fun I : Fin p → Fin n ↦
        T (fun j ↦ EuclideanSpace.single (I j) 1)) s = T s
    rw [RealTensor.eval_eq_sum]
    have hs : s = fun j ↦ ∑ k ∈ (Finset.univ : Finset (Fin n)),
        (s j).ofLp k • EuclideanSpace.single k (1 : ℝ) := funext fun j ↦ by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hs]
    change _ = T.toMultilinearMap _
    rw [T.toMultilinearMap.map_sum_finset, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun I _ ↦ by
      rw [T.toMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]; rfl
  right_inv A := by
    ext I
    change RealTensor.eval A (fun j ↦ EuclideanSpace.single (I j) (1 : ℝ)) = A I
    rw [RealTensor.eval_eq_sum, Finset.sum_eq_single I]
    · simp [EuclideanSpace.single]
    · intro J _ hJI
      obtain ⟨j₀, hj₀⟩ : ∃ j₀, J j₀ ≠ I j₀ := by
        by_contra h; exact hJI (funext fun j ↦ by by_contra hj; exact h ⟨j, hj⟩)
      have hzero : ∏ j : Fin p, (EuclideanSpace.single (I j) (1 : ℝ)) (J j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [EuclideanSpace.single, hj₀])
      rw [hzero, mul_zero]
    · intro hI; exact absurd (Finset.mem_univ I) hI

@[simp, grind =] theorem tensorToRealTensor_apply {n p : ℕ} (T : Tensor n p)
    (I : Fin p → Fin n) :
    tensorToRealTensor T I = T (fun j ↦ EuclideanSpace.single (I j) 1) := by
  rfl

theorem realTensor_eval_tensorToRealTensor {n p : ℕ} (T : Tensor n p)
    (s : Fin p → EuclideanSpace ℝ (Fin n)) :
    RealTensor.eval (tensorToRealTensor T) s = T s := by
  have h := congrArg (fun X ↦ X s) (tensorToRealTensor.left_inv T)
  exact h

/-- `Tensor n p` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_tensor (n p : ℕ) : FiniteDimensional ℝ (Tensor n p) :=
  (tensorToRealTensor (n := n) (p := p)).symm.finiteDimensional

/-- Frobenius inner product on `Tensor n p`. -/
noncomputable def frobInner {n p : ℕ} (T₁ T₂ : Tensor n p) : ℝ :=
  ⟪tensorToRealTensor T₁, tensorToRealTensor T₂⟫_ℝ

theorem frobInner_def {n p : ℕ} (T₁ T₂ : Tensor n p) :
    frobInner T₁ T₂ = ⟪tensorToRealTensor T₁, tensorToRealTensor T₂⟫_ℝ := by
  rfl

/-- Frobenius norm on `Tensor n p`. -/
noncomputable def frobNorm {n p : ℕ} (T : Tensor n p) : ℝ :=
  ‖tensorToRealTensor T‖

theorem frobNorm_def {n p : ℕ} (T : Tensor n p) : frobNorm T = ‖tensorToRealTensor T‖ := by
  rfl

theorem frobInner_eq_sum {n p : ℕ} (T₁ T₂ : Tensor n p) :
    frobInner T₁ T₂ = ∑ I : Fin p → Fin n,
      T₁ (fun j ↦ EuclideanSpace.single (I j) 1) *
        T₂ (fun j ↦ EuclideanSpace.single (I j) 1) := by
  rw [frobInner_def, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun I _ ↦ by simp [mul_comm]

theorem frobNorm_sq_eq_frobInner {n p : ℕ} (T : Tensor n p) : frobNorm T ^ 2 = frobInner T T := by
  rw [frobNorm_def, frobInner_def, real_inner_self_eq_norm_sq]

theorem frobNorm_sq_eq_sum {n p : ℕ} (T : Tensor n p) :
    frobNorm T ^ 2 = ∑ I : Fin p → Fin n, (T (fun j ↦ EuclideanSpace.single (I j) 1)) ^ 2 := by
  rw [frobNorm_sq_eq_frobInner, frobInner_eq_sum]
  exact Finset.sum_congr rfl fun I _ ↦ (sq _).symm

theorem frobNorm_nonneg {n p : ℕ} (T : Tensor n p) : 0 ≤ frobNorm T :=
  norm_nonneg _

@[simp] theorem frobNorm_eq_zero {n p : ℕ} {T : Tensor n p} : frobNorm T = 0 ↔ T = 0 := by
  simp [frobNorm_def]

@[simp] theorem frobNorm_zero (n p : ℕ) : frobNorm (0 : Tensor n p) = 0 := by
  simp [frobNorm_def]

@[simp] theorem frobNorm_neg {n p : ℕ} (T : Tensor n p) : frobNorm (-T) = frobNorm T := by
  simp [frobNorm_def]

@[simp] theorem frobNorm_smul {n p : ℕ} (c : ℝ) (T : Tensor n p) :
    frobNorm (c • T) = |c| * frobNorm T := by
  simp [frobNorm_def, norm_smul]

theorem frobNorm_add_le {n p : ℕ} (T₁ T₂ : Tensor n p) :
    frobNorm (T₁ + T₂) ≤ frobNorm T₁ + frobNorm T₂ := by
  simpa [frobNorm_def] using norm_add_le (tensorToRealTensor T₁) (tensorToRealTensor T₂)

theorem frobNorm_sub_le {n p : ℕ} (T₁ T₂ : Tensor n p) :
    frobNorm (T₁ - T₂) ≤ frobNorm T₁ + frobNorm T₂ := by
  simpa [frobNorm_def] using norm_sub_le (tensorToRealTensor T₁) (tensorToRealTensor T₂)

theorem frobNorm_sum_le {n p : ℕ} {α : Type*} (s : Finset α) (f : α → Tensor n p) :
    frobNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, frobNorm (f a) := by
  simpa [frobNorm_def] using norm_sum_le s (fun a ↦ tensorToRealTensor (f a))

theorem frobInner_comm {n p : ℕ} (T₁ T₂ : Tensor n p) : frobInner T₁ T₂ = frobInner T₂ T₁ :=
  real_inner_comm _ _

@[simp] theorem frobInner_zero_left {n p : ℕ} (T : Tensor n p) :
    frobInner (0 : Tensor n p) T = 0 := by
  simp [frobInner_def]

@[simp] theorem frobInner_zero_right {n p : ℕ} (T : Tensor n p) :
    frobInner T (0 : Tensor n p) = 0 := by
  simp [frobInner_def]

theorem frobInner_add_left {n p : ℕ} (A B C : Tensor n p) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp [frobInner_def, inner_add_left]

theorem frobInner_add_right {n p : ℕ} (A B C : Tensor n p) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp [frobInner_def, inner_add_right]

theorem frobInner_sub_left {n p : ℕ} (A B C : Tensor n p) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp [frobInner_def, inner_sub_left]

theorem frobInner_sub_right {n p : ℕ} (A B C : Tensor n p) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp [frobInner_def, inner_sub_right]

theorem frobInner_smul_left {n p : ℕ} (c : ℝ) (A B : Tensor n p) :
    frobInner (c • A) B = c * frobInner A B := by
  simp [frobInner_def, real_inner_smul_left]

theorem frobInner_smul_right {n p : ℕ} (c : ℝ) (A B : Tensor n p) :
    frobInner A (c • B) = c * frobInner A B := by
  simp [frobInner_def, real_inner_smul_right]

theorem abs_frobInner_le {n p : ℕ} (T₁ T₂ : Tensor n p) :
    |frobInner T₁ T₂| ≤ frobNorm T₁ * frobNorm T₂ :=
  abs_real_inner_le_norm _ _

theorem frobNorm_add_sq {n p : ℕ} (T₁ T₂ : Tensor n p) :
    frobNorm (T₁ + T₂) ^ 2 = frobNorm T₁ ^ 2 + 2 * frobInner T₁ T₂ + frobNorm T₂ ^ 2 := by
  simp only [frobNorm_def, frobInner_def, map_add]
  exact norm_add_sq_real _ _

theorem frobNorm_sub_sq {n p : ℕ} (T₁ T₂ : Tensor n p) :
    frobNorm (T₁ - T₂) ^ 2 = frobNorm T₁ ^ 2 - 2 * frobInner T₁ T₂ + frobNorm T₂ ^ 2 := by
  simp only [frobNorm_def, frobInner_def, map_sub]
  exact norm_sub_sq_real _ _

@[simp] theorem frobInner_castOrder {n p q : ℕ} (h : p = q) (T₁ T₂ : Tensor n p) :
    frobInner (castOrder h T₁) (castOrder h T₂) = frobInner T₁ T₂ := by
  subst h; simp

@[simp] theorem frobNorm_castOrder {n p q : ℕ} (h : p = q) (T : Tensor n p) :
    frobNorm (castOrder h T) = frobNorm T := by
  subst h; simp

theorem frobInner_permAct {n p : ℕ} (σ : Equiv.Perm (Fin p)) (T₁ T₂ : Tensor n p) :
    frobInner (permAct σ T₁) T₂ = frobInner T₁ (permAct σ⁻¹ T₂) := by
  simp only [frobInner_eq_sum, permAct_apply]
  let e : (Fin p → Fin n) ≃ (Fin p → Fin n) :=
    { toFun := fun I ↦ I ∘ σ
      invFun := fun I ↦ I ∘ σ.symm
      left_inv := fun I ↦ by funext j; simp
      right_inv := fun I ↦ by funext j; simp }
  refine Fintype.sum_equiv e _ _ fun I ↦ ?_
  have h1 : (fun j ↦ EuclideanSpace.single (I j) (1 : ℝ)) ∘ ⇑σ =
      fun j ↦ EuclideanSpace.single ((e I) j) (1 : ℝ) := rfl
  have h2 : (fun j ↦ EuclideanSpace.single (I j) (1 : ℝ)) =
      (fun j ↦ EuclideanSpace.single ((e I) j) (1 : ℝ)) ∘ ⇑σ⁻¹ := by
    funext j; simp [e]
  rw [h1, h2]

@[simp] theorem frobNorm_permAct {n p : ℕ} (σ : Equiv.Perm (Fin p)) (T : Tensor n p) :
    frobNorm (permAct σ T) = frobNorm T := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_sq_eq_frobInner, frobInner_permAct, ← permAct_mul, inv_mul_cancel, permAct_one,
    ← frobNorm_sq_eq_frobInner]

theorem frobInner_sum_left {n p : ℕ} {α : Type*} (s : Finset α) (f : α → Tensor n p)
    (B : Tensor n p) :
    frobInner (∑ a ∈ s, f a) B = ∑ a ∈ s, frobInner (f a) B := by
  simp only [frobInner_def, map_sum, sum_inner]

theorem frobInner_sum_right {n p : ℕ} {α : Type*} (A : Tensor n p) (s : Finset α)
    (g : α → Tensor n p) :
    frobInner A (∑ a ∈ s, g a) = ∑ a ∈ s, frobInner A (g a) := by
  simp only [frobInner_def, map_sum, inner_sum]

theorem frobInner_symmetrize_left {n p : ℕ} (A B : Tensor n p) :
    frobInner (symmetrize A) B = frobInner A (symmetrize B) := by
  simp only [symmetrize_def, frobInner_smul_left, frobInner_smul_right,
    frobInner_sum_left, frobInner_sum_right, frobInner_permAct]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin p))) _ _ fun _ ↦ rfl

theorem frobInner_symmetrize_right {n p : ℕ} {T : Tensor n p} (hT : IsSymmetric T)
    (X : Tensor n p) : frobInner T (symmetrize X) = frobInner T X := by
  rw [← frobInner_symmetrize_left, hT.symmetrize_eq_self]

theorem frobNorm_symmetrize_le {n p : ℕ} (T : Tensor n p) :
    frobNorm (symmetrize T) ≤ frobNorm T := by
  have hfac : (0 : ℝ) < Nat.factorial p := Nat.cast_pos.mpr (Nat.factorial_pos p)
  rw [symmetrize_def, frobNorm_smul, abs_of_nonneg (inv_nonneg.mpr hfac.le)]
  calc
    (Nat.factorial p : ℝ)⁻¹ * frobNorm (∑ σ : Equiv.Perm (Fin p), permAct σ T)
        ≤ (Nat.factorial p : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin p), frobNorm (permAct σ T) := by
          gcongr; exact frobNorm_sum_le _ _
    _ = frobNorm T := by
          simp only [frobNorm_permAct, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp [hfac.ne']

@[simp] theorem frobNorm_vecTensor {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    frobNorm (vecTensor v) = ‖v‖ := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobNorm_sq_eq_sum, EuclideanSpace.norm_sq_eq]
  let e : Fin n ≃ (Fin 1 → Fin n) :=
    { toFun := fun i _ ↦ i
      invFun := fun I ↦ I 0
      left_inv := fun _ ↦ rfl
      right_inv := fun I ↦ funext fun j ↦ by fin_cases j; rfl }
  refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
  rw [vecTensor_apply, PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [EuclideanSpace.single, Real.norm_eq_abs, e]
  · intro j _ hj; simp [EuclideanSpace.single, hj, e]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma apply_update_sum {n p : ℕ} (T : Tensor n p) (s : Fin p → EuclideanSpace ℝ (Fin n))
    (r : Fin p) (t : Finset (Fin n)) (f : Fin n → EuclideanSpace ℝ (Fin n)) :
    T (Function.update s r (∑ a ∈ t, f a)) = ∑ a ∈ t, T (Function.update s r (f a)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact T.map_coord_zero r (Function.update_self r 0 s)
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, T.map_update_add, ih]

theorem frobInner_outerProd_vecTensor {n p : ℕ} (T : Tensor n (p + 1)) (A : Tensor n p)
    (w : EuclideanSpace ℝ (Fin n)) :
    frobInner T (outerProd A (vecTensor w)) = frobInner (applyVecRight T w) A := by
  rw [frobInner_eq_sum, frobInner_eq_sum]
  let e : (Fin p → Fin n) × Fin n ≃ (Fin (p + 1) → Fin n) :=
    { toFun := fun ⟨J, a⟩ ↦ Fin.snoc (α := fun _ ↦ Fin n) J a
      invFun := fun I ↦ (Fin.init I, I (Fin.last p))
      left_inv := fun ⟨J, a⟩ ↦ by ext <;> simp
      right_inv := fun I ↦ by simp }
  rw [← Fintype.sum_equiv e
    (fun x ↦ T (fun k ↦ EuclideanSpace.single (Fin.snoc (α := fun _ ↦ Fin n) x.1 x.2 k) 1) *
      (A (fun j ↦ EuclideanSpace.single (x.1 j) 1) * w.ofLp x.2))
    (fun I ↦ T (fun j ↦ EuclideanSpace.single (I j) 1) *
      outerProd A (vecTensor w) (fun j ↦ EuclideanSpace.single (I j) 1))
    (fun ⟨J, a⟩ ↦ by
      simp only [outerProd_apply, vecTensor_apply, e, Equiv.coe_fn_mk]
      have h1 : (fun j : Fin p ↦
          EuclideanSpace.single (Fin.snoc (α := fun _ ↦ Fin n) J a (Fin.castAdd 1 j)) (1 : ℝ)) =
          fun j ↦ EuclideanSpace.single (J j) 1 := by
        funext j; congr 1
        rw [show (Fin.castAdd 1 j : Fin (p + 1)) = j.castSucc from rfl, Fin.snoc_castSucc]
      have h2 : ⟪w, EuclideanSpace.single (Fin.snoc (α := fun _ ↦ Fin n) J a (Fin.natAdd p 0))
          (1 : ℝ)⟫_ℝ = w.ofLp a := by
        have hnat : Fin.snoc (α := fun _ ↦ Fin n) J a (Fin.natAdd p 0) = a := by
          rw [show (Fin.natAdd p 0 : Fin (p + 1)) = Fin.last p from Fin.ext rfl, Fin.snoc_last]
        rw [hnat, PiLp.inner_apply, Finset.sum_eq_single a]
        · simp [EuclideanSpace.single]
        · intro k _ hk; simp [EuclideanSpace.single, hk]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [h1, h2])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hw : w = ∑ a ∈ (Finset.univ : Finset (Fin n)),
      w.ofLp a • EuclideanSpace.single a (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have happly : applyVecRight T w (fun j ↦ EuclideanSpace.single (J j) 1) =
      ∑ a : Fin n,
        w.ofLp a * T (fun k ↦ EuclideanSpace.single (Fin.snoc (α := fun _ ↦ Fin n) J a k) 1) := by
    rw [applyVecRight_apply]
    have hsnoc : Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n))
          (fun j : Fin p ↦ EuclideanSpace.single (J j) 1) w =
        Function.update
          (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n))
            (fun j : Fin p ↦ EuclideanSpace.single (J j) 1) 0)
          (Fin.last p)
          (∑ a ∈ Finset.univ, w.ofLp a • EuclideanSpace.single a (1 : ℝ)) := by
      funext k; induction k using Fin.lastCases with
      | last => simp [← hw]
      | cast j => simp [Fin.castSucc_ne_last]
    rw [hsnoc, apply_update_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [T.map_update_smul, smul_eq_mul]
    congr 1; congr 1; funext k
    induction k using Fin.lastCases with
    | last => simp
    | cast j => simp [Fin.castSucc_ne_last]
  rw [happly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

theorem frobInner_symmetrize_outerProd_vecTensor {n p : ℕ} {T : Tensor n (p + 1)}
    (hT : IsSymmetric T) (A : Tensor n p) (w : EuclideanSpace ℝ (Fin n)) :
    frobInner T (symmetrize (outerProd A (vecTensor w))) = frobInner (applyVec T w) A := by
  rw [frobInner_symmetrize_right hT, frobInner_outerProd_vecTensor, hT.applyVecRight_eq_applyVec]

end FrobeniusStructure

/-! ### Norm equivalence, unitary invariance, and submultiplicativity -/

section NormComparisonsAndMatrixAction

/-- Operator/injective `2`-norm is bounded above by the Frobenius norm (`work.tex:75-79`). -/
theorem opNorm_le_frobNorm {n p : ℕ} (T : Tensor n p) : ‖T‖ ≤ frobNorm T := by
  refine ContinuousMultilinearMap.opNorm_le_bound (frobNorm_nonneg T) fun s ↦ ?_
  rw [Real.norm_eq_abs, ← realTensor_eval_tensorToRealTensor T s]
  exact RealTensor.abs_eval_le_norm_mul_prod_norm (tensorToRealTensor T) s

/-- Dimension-dependent reverse bound `‖T‖_F ≤ √(n^p) * ‖T‖_2`. -/
theorem frobNorm_le_sqrt_pow_mul_opNorm {n p : ℕ} (T : Tensor n p) :
    frobNorm T ≤ Real.sqrt ((n : ℝ) ^ p) * ‖T‖ := by
  refine (sq_le_sq₀ (frobNorm_nonneg T)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg T))).mp ?_
  rw [frobNorm_sq_eq_sum, mul_pow, Real.sq_sqrt (pow_nonneg (Nat.cast_nonneg n) p)]
  have hterm : ∀ I : Fin p → Fin n,
      (T (fun j ↦ EuclideanSpace.single (I j) 1)) ^ 2 ≤ ‖T‖ ^ 2 := fun I ↦ by
    have hle : |T (fun j ↦ EuclideanSpace.single (I j) 1)| ≤ ‖T‖ := by
      simpa [EuclideanSpace.single, PiLp.norm_single] using
        T.le_opNorm (fun j ↦ EuclideanSpace.single (I j) (1 : ℝ))
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
  calc
    ∑ I : Fin p → Fin n, (T (fun j ↦ EuclideanSpace.single (I j) 1)) ^ 2
        ≤ ∑ _I : Fin p → Fin n, ‖T‖ ^ 2 := Finset.sum_le_sum fun I _ ↦ hterm I
    _ = (n : ℝ) ^ p * ‖T‖ ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private lemma toEuclideanLin_single_ofLp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k a : Fin n) :
    (M.toEuclideanLin (EuclideanSpace.single k 1)).ofLp a = M a k := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec_single]

theorem frobInner_tensorAllMatMul_of_mem_unitaryGroup {n p : ℕ} (T₁ T₂ : Tensor n p)
    {Q : Fin p → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, Q i ∈ Matrix.unitaryGroup (Fin n) ℝ) :
    frobInner (tensorAllMatMul T₁ Q) (tensorAllMatMul T₂ Q) = frobInner T₁ T₂ := by
  have hQmul : ∀ i : Fin p, ∀ a b : Fin n,
      ∑ k : Fin n, Q i a k * Q i b k = if a = b then 1 else 0 := fun i a b ↦ by
    have h1 : Q i * (Q i)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hQ i)
    have h1ab := congrFun (congrFun h1 a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1ab
  have heval : ∀ (T : Tensor n p) (I : Fin p → Fin n),
      tensorAllMatMul T Q (fun j ↦ EuclideanSpace.single (I j) 1) =
        ∑ A : Fin p → Fin n,
          T (fun j ↦ EuclideanSpace.single (A j) 1) * ∏ j : Fin p, Q j (A j) (I j) := fun T I ↦ by
    rw [tensorAllMatMul_apply, ← realTensor_eval_tensorToRealTensor T, RealTensor.eval_eq_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact toEuclideanLin_single_ofLp (Q j) (I j) (A j)
  simp only [frobInner_eq_sum, heval]
  calc
    ∑ I : Fin p → Fin n,
        (∑ A : Fin p → Fin n,
            T₁ (fun j ↦ EuclideanSpace.single (A j) 1) * ∏ j : Fin p, Q j (A j) (I j)) *
          (∑ B : Fin p → Fin n,
            T₂ (fun j ↦ EuclideanSpace.single (B j) 1) * ∏ j : Fin p, Q j (B j) (I j))
        = ∑ I : Fin p → Fin n, ∑ A : Fin p → Fin n, ∑ B : Fin p → Fin n,
            T₁ (fun j ↦ EuclideanSpace.single (A j) 1) *
              T₂ (fun j ↦ EuclideanSpace.single (B j) 1) *
              ∏ j : Fin p, (Q j (A j) (I j) * Q j (B j) (I j)) := by
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [Finset.prod_mul_distrib]; ring
    _ = ∑ A : Fin p → Fin n, ∑ B : Fin p → Fin n,
          T₁ (fun j ↦ EuclideanSpace.single (A j) 1) *
            T₂ (fun j ↦ EuclideanSpace.single (B j) 1) *
            ∑ I : Fin p → Fin n, ∏ j : Fin p, (Q j (A j) (I j) * Q j (B j) (I j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [← Finset.mul_sum]
    _ = ∑ A : Fin p → Fin n, ∑ B : Fin p → Fin n,
          T₁ (fun j ↦ EuclideanSpace.single (A j) 1) *
            T₂ (fun j ↦ EuclideanSpace.single (B j) 1) *
            ∏ j : Fin p, ∑ k : Fin n, Q j (A j) k * Q j (B j) k := by
          refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
          congr 1
          simpa [Fintype.piFinset_univ] using
            (Fintype.prod_sum (fun j k ↦ Q j (A j) k * Q j (B j) k)).symm
    _ = ∑ A : Fin p → Fin n,
          T₁ (fun j ↦ EuclideanSpace.single (A j) 1) *
            T₂ (fun j ↦ EuclideanSpace.single (A j) 1) := by
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [Finset.sum_eq_single A]
          · simp [hQmul]
          · intro B _ hBA
            obtain ⟨j₀, hj₀⟩ : ∃ j₀, A j₀ ≠ B j₀ := by
              by_contra h; exact hBA (funext fun j ↦ by by_contra hj; exact h ⟨j, hj⟩).symm
            have hp0 : ∏ j : Fin p, ∑ k : Fin n, Q j (A j) k * Q j (B j) k = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hQmul j₀ (A j₀) (B j₀), hj₀])
            simp [hp0]
          · intro hA; exact absurd (Finset.mem_univ A) hA

theorem frobNorm_tensorAllMatMul_of_mem_unitaryGroup {n p : ℕ} (T : Tensor n p)
    {Q : Fin p → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, Q i ∈ Matrix.unitaryGroup (Fin n) ℝ) :
    frobNorm (tensorAllMatMul T Q) = frobNorm T := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_sq_eq_frobInner, frobInner_tensorAllMatMul_of_mem_unitaryGroup T T hQ,
    ← frobNorm_sq_eq_frobInner]

theorem frobNorm_tensorMatMul_of_mem_unitaryGroup {n p : ℕ} (T : Tensor n p)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℝ) :
    frobNorm (tensorMatMul T Q) = frobNorm T := by
  rw [tensorMatMul_def]
  exact frobNorm_tensorAllMatMul_of_mem_unitaryGroup T (fun _ ↦ hQ)

private noncomputable def tensorModeMatMul {n p : ℕ} (T : Tensor n p) (r : Fin p)
    (M : Matrix (Fin n) (Fin n) ℝ) : Tensor n p :=
  tensorAllMatMul T (Function.update (fun _ ↦ 1) r M)

private lemma frobNorm_tensorModeMatMul_sq_le {n p : ℕ} (T : Tensor n p) (r : Fin p)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (tensorModeMatMul T r M) ^ 2 ≤ ‖M‖ ^ 2 * frobNorm T ^ 2 := by
  let Rest := {j : Fin p // j ≠ r} → Fin n
  let e : Rest × Fin n ≃ (Fin p → Fin n) :=
    { toFun := fun ⟨J, k⟩ j ↦ if hj : j = r then k else J ⟨j, hj⟩
      invFun := fun I ↦ (fun j ↦ I j.1, I r)
      left_inv := fun ⟨J, k⟩ ↦ Prod.ext (funext fun j ↦ by simp [j.2]) (by simp)
      right_inv := fun I ↦ funext fun j ↦ by by_cases hj : j = r <;> simp [hj] }
  let basisAt : Rest → Fin n → (Fin p → EuclideanSpace ℝ (Fin n)) :=
    fun J a j ↦ EuclideanSpace.single (e (J, a) j) 1
  have hmode : ∀ (J : Rest) (k : Fin n),
      tensorModeMatMul T r M (basisAt J k) = ∑ a : Fin n, M a k * T (basisAt J a) := fun J k ↦ by
    rw [tensorModeMatMul, tensorAllMatMul_apply]
    have hupd : (fun j : Fin p ↦
        ((Function.update (fun _ : Fin p ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) r M) j).toEuclideanLin
          (basisAt J k j)) =
        Function.update (basisAt J k) r (M.toEuclideanLin (EuclideanSpace.single k 1)) := by
      funext j; by_cases hj : j = r
      · subst hj; simp [basisAt, e]
      · simp [hj, basisAt, e]
    have hbasis : ∀ a : Fin n,
        Function.update (basisAt J k) r (EuclideanSpace.single a 1) = basisAt J a := fun a ↦ by
      funext j; by_cases hj : j = r
      · subst hj; simp [basisAt, e]
      · simp [hj, basisAt, e]
    have hlin : M.toEuclideanLin (EuclideanSpace.single k 1) =
        ∑ a ∈ Finset.univ, M a k • EuclideanSpace.single a (1 : ℝ) := by
      ext a; simp [Matrix.toLpLin_apply, Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
    rw [hupd, hlin, apply_update_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [T.map_update_smul, smul_eq_mul, hbasis a]
  have hsum_eq : ∀ A : Tensor n p,
      ∑ I : Fin p → Fin n, (A (fun j ↦ EuclideanSpace.single (I j) 1)) ^ 2 =
        ∑ J : Rest, ∑ k : Fin n, (A (basisAt J k)) ^ 2 := fun A ↦
    (Fintype.sum_equiv e (fun x ↦ (A (basisAt x.1 x.2)) ^ 2)
      (fun I ↦ (A (fun j ↦ EuclideanSpace.single (I j) 1)) ^ 2) (fun ⟨J, k⟩ ↦ rfl)).symm.trans
      (Fintype.sum_prod_type _)
  rw [frobNorm_sq_eq_sum, frobNorm_sq_eq_sum, hsum_eq, hsum_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ ↦ ?_
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun a : Fin n ↦ T (basisAt J a))
  have hv_norm : ‖v‖ ^ 2 = ∑ a : Fin n, (T (basisAt J a)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [v, Real.norm_eq_abs]
  have hMv : ∑ k : Fin n, (tensorModeMatMul T r M (basisAt J k)) ^ 2 =
      ‖Mᴴ.toEuclideanLin v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoord : (Mᴴ.toEuclideanLin v).ofLp k = tensorModeMatMul T r M (basisAt J k) := by
      rw [hmode J k]
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, v]
    rw [hcoord, Real.norm_eq_abs, sq_abs]
  rw [hMv, ← hv_norm]
  have hMnorm : ‖Mᴴ.toEuclideanLin v‖ ≤ ‖Mᴴ‖ * ‖v‖ := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.cstar_norm_def]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) Mᴴ).le_opNorm v
  have hMconj : ‖Mᴴ‖ = ‖M‖ := norm_star M
  rw [hMconj] at hMnorm
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hMnorm 2

theorem frobNorm_tensorAllMatMul_le {n p : ℕ} (T : Tensor n p)
    (W : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (tensorAllMatMul T W) ≤ (∏ i : Fin p, ‖W i‖) * frobNorm T := by
  let prefixMat : ℕ → Fin p → Matrix (Fin n) (Fin n) ℝ :=
    fun k i ↦ if i.val < k then W i else 1
  have hstep : ∀ k : ℕ, k ≤ p →
      frobNorm (tensorAllMatMul T (prefixMat k)) ≤
        (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < k), ‖W i‖) * frobNorm T := fun k ↦ by
    induction k with
    | zero =>
      intro _
      have hp0 : tensorAllMatMul T (prefixMat 0) = T := by
        ext s; simp [prefixMat]
      simp [hp0]
    | succ k ih =>
      intro hk
      have hklt : k < p := hk
      let rk : Fin p := ⟨k, hklt⟩
      have hmode : tensorAllMatMul T (prefixMat (k + 1)) =
          tensorModeMatMul (tensorAllMatMul T (prefixMat k)) rk (W rk) := by
        ext s
        simp only [tensorModeMatMul, tensorAllMatMul_apply]
        congr 1; funext i
        rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
        by_cases hik : i = rk
        · subst hik
          have hlt : ¬ rk.val < k := Nat.lt_irrefl k
          have hlt1 : rk.val < k + 1 := Nat.lt_succ_self k
          simp [prefixMat, hlt, hlt1]
        · have hne : i.val ≠ k := fun h ↦ hik (Fin.ext h)
          have heqv : (i.val < k + 1) ↔ (i.val < k) := by omega
          simp [prefixMat, Function.update_of_ne hik, heqv]
      have hsq := frobNorm_tensorModeMatMul_sq_le (tensorAllMatMul T (prefixMat k)) rk (W rk)
      have hnorm : frobNorm (tensorAllMatMul T (prefixMat (k + 1))) ≤
          ‖W rk‖ * frobNorm (tensorAllMatMul T (prefixMat k)) := by
        rw [hmode]
        exact (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (norm_nonneg _) (frobNorm_nonneg _))).mp
          (by simpa [mul_pow] using hsq)
      have hset : Finset.univ.filter (fun i : Fin p ↦ i.val < k + 1) =
          insert rk (Finset.univ.filter (fun i : Fin p ↦ i.val < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, rk]
        omega
      have hrk_not_mem : rk ∉ Finset.univ.filter (fun i : Fin p ↦ i.val < k) := by
        simp [rk]
      rw [hset, Finset.prod_insert hrk_not_mem, mul_assoc]
      exact hnorm.trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hklt)) (norm_nonneg _))
  have hfull : tensorAllMatMul T (prefixMat p) = tensorAllMatMul T W := by
    ext s; simp only [tensorAllMatMul_apply]; congr 1; funext i; simp [prefixMat, i.isLt]
  have hfilter : Finset.univ.filter (fun i : Fin p ↦ i.val < p) = Finset.univ := by
    ext i; simp
  simpa [hfull, hfilter] using hstep p le_rfl

theorem frobNorm_tensorMatMul_le {n p : ℕ} (T : Tensor n p) (W : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (tensorMatMul T W) ≤ ‖W‖ ^ p * frobNorm T := by
  rw [tensorMatMul_def]
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    frobNorm_tensorAllMatMul_le T (fun _ ↦ W)

theorem frobNorm_le_inv_pow_mul_frobNorm_tensorMatMul {n p : ℕ} (T : Tensor n p)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnit W) :
    frobNorm T ≤ ‖W⁻¹‖ ^ p * frobNorm (tensorMatMul T W) := by
  have hrec : tensorMatMul (tensorMatMul T W) W⁻¹ = T := by
    rw [tensorMatMul_tensorMatMul, Matrix.mul_nonsing_inv W (W.isUnit_iff_isUnit_det.mp hW),
      tensorMatMul_one]
  conv_lhs => rw [← hrec]
  exact frobNorm_tensorMatMul_le (tensorMatMul T W) W⁻¹

end NormComparisonsAndMatrixAction

/-! ### Orthogonal splitting and Householder alignment -/

section OrthogonalSplittingAndHouseholder

/-- **Frobenius orthogonal splitting (`work.tex:800, 807`)**: for `T : Tensor n (p + 1)` and
`w ≠ 0`, `frobNorm (tensorMatMul T (orthComplProj w)) ^ 2 ≤
frobNorm T ^ 2 - frobNorm (applyVec T w) ^ 2 / ‖w‖ ^ 2`. -/
theorem frobNorm_sq_orthComplProj_split {n p : ℕ} (T : Tensor n (p + 1))
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    frobNorm (tensorMatMul T (orthComplProj w)) ^ 2 ≤
      frobNorm T ^ 2 - frobNorm (applyVec T w) ^ 2 / ‖w‖ ^ 2 := by
  let P : Matrix (Fin n) (Fin n) ℝ := orthComplProj w
  let Q : Matrix (Fin n) (Fin n) ℝ := 1 - P
  let T_P : Tensor n (p + 1) := tensorModeMatMul T 0 P
  let T_Q : Tensor n (p + 1) := tensorModeMatMul T 0 Q
  have hsplit : T = T_Q + T_P := by
    ext s; simp only [add_apply, T_Q, T_P, tensorModeMatMul, tensorAllMatMul_apply]
    have h0 : s 0 = Q.toEuclideanLin (s 0) + P.toEuclideanLin (s 0) := by
      simp [Q, P]
    have hfun : (fun i : Fin (p + 1) ↦
        ((Function.update (fun _ : Fin (p + 1) ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 Q)
          i).toEuclideanLin (s i)) =
        Function.update s 0 (Q.toEuclideanLin (s 0)) := by
      funext i; induction i using Fin.cases <;> simp
    have hfunP : (fun i : Fin (p + 1) ↦
        ((Function.update (fun _ : Fin (p + 1) ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 P)
          i).toEuclideanLin (s i)) =
        Function.update s 0 (P.toEuclideanLin (s 0)) := by
      funext i; induction i using Fin.cases <;> simp
    have hfun0 : s = Function.update s 0 (Q.toEuclideanLin (s 0) + P.toEuclideanLin (s 0)) := by
      funext i; induction i using Fin.cases
      · simpa using h0
      · simp
    rw [hfun, hfunP]
    conv_lhs => rw [hfun0]
    exact T.map_update_add s 0 _ _
  let e : Fin n × (Fin p → Fin n) ≃ (Fin (p + 1) → Fin n) :=
    { toFun := fun ⟨a, J⟩ ↦ Fin.cons (α := fun _ ↦ Fin n) a J
      invFun := fun I ↦ (I 0, Fin.tail I)
      left_inv := fun ⟨a, J⟩ ↦ by ext <;> simp
      right_inv := fun I ↦ funext fun i ↦ by induction i using Fin.cases <;> rfl }
  have horth : frobInner T_Q T_P = 0 := by
    have hQeq : ∀ a : Fin n, ∀ J : Fin p → Fin n,
        T_Q (fun k ↦ EuclideanSpace.single (Fin.cons (α := fun _ ↦ Fin n) a J k) 1) =
          ∑ b : Fin n,
            Q b a * T (fun k ↦ EuclideanSpace.single (Fin.cons (α := fun _ ↦ Fin n) b J k) 1) := by
      intro a J
      have hsingle : Q.toEuclideanLin (EuclideanSpace.single a 1) =
          ∑ b ∈ Finset.univ, Q b a • EuclideanSpace.single b (1 : ℝ) := by
        ext c; simp [Matrix.toLpLin_apply, Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
      dsimp only [T_Q]; rw [tensorModeMatMul, tensorAllMatMul_apply]
      have hupd : (fun i : Fin (p + 1) ↦
          ((Function.update (fun _ : Fin p.succ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 Q)
            i).toEuclideanLin (EuclideanSpace.single (Fin.cons (α := fun _ ↦ Fin n) a J i) 1)) =
          Function.update (fun i ↦ EuclideanSpace.single (Fin.cons (α := fun _ ↦ Fin n) a J i) 1)
            0 (Q.toEuclideanLin (EuclideanSpace.single a 1)) := by
        funext i; induction i using Fin.cases <;> simp
      rw [hupd, hsingle, apply_update_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [T.map_update_smul, smul_eq_mul]
      congr 1; congr 1; funext k; induction k using Fin.cases <;> simp
    have hPeq : ∀ a : Fin n, ∀ J : Fin p → Fin n,
        T_P (fun k ↦ EuclideanSpace.single (Fin.cons (α := fun _ ↦ Fin n) a J k) 1) =
          ∑ c : Fin n,
            P c a * T (fun k ↦ EuclideanSpace.single (Fin.cons (α := fun _ ↦ Fin n) c J k) 1) := by
      intro a J
      have hsingle : P.toEuclideanLin (EuclideanSpace.single a 1) =
          ∑ c ∈ Finset.univ, P c a • EuclideanSpace.single c (1 : ℝ) := by
        ext d; simp [Matrix.toLpLin_apply, Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
      dsimp only [T_P]; rw [tensorModeMatMul, tensorAllMatMul_apply]
      have hupd : (fun i : Fin (p + 1) ↦
          ((Function.update (fun _ : Fin p.succ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 P)
            i).toEuclideanLin (EuclideanSpace.single (Fin.cons (α := fun _ ↦ Fin n) a J i) 1)) =
          Function.update (fun i ↦ EuclideanSpace.single (Fin.cons (α := fun _ ↦ Fin n) a J i) 1)
            0 (P.toEuclideanLin (EuclideanSpace.single a 1)) := by
        funext i; induction i using Fin.cases <;> simp
      rw [hupd, hsingle, apply_update_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [T.map_update_smul, smul_eq_mul]
      congr 1; congr 1; funext k; induction k using Fin.cases <;> simp
    have hPT : ∀ c a : Fin n, P c a = P a c := fun c a ↦
      (congrFun (congrFun (orthComplProj_transpose w) c) a).symm
    have hQP : Q * P = 0 := by simp [Q, sub_mul, P, orthComplProj_mul_self]
    rw [frobInner_eq_sum]
    rw [← Fintype.sum_equiv e
      (fun ⟨a, J⟩ ↦
        T_Q (fun k ↦ EuclideanSpace.single (Fin.cons (α := fun _ ↦ Fin n) a J k) 1) *
          T_P (fun k ↦ EuclideanSpace.single (Fin.cons (α := fun _ ↦ Fin n) a J k) 1))
      (fun I ↦ T_Q (fun k ↦ EuclideanSpace.single (I k) 1) *
        T_P (fun k ↦ EuclideanSpace.single (I k) 1))
      (fun ⟨a, J⟩ ↦ rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    simp_rw [hQeq _ J, hPeq _ J]
    calc
      ∑ a : Fin n,
          (∑ b : Fin n, Q b a *
              T (fun k ↦ EuclideanSpace.single (Fin.cons (α := fun _ ↦ Fin n) b J k) 1)) *
            (∑ c : Fin n, P c a *
              T (fun k ↦ EuclideanSpace.single (Fin.cons (α := fun _ ↦ Fin n) c J k) 1))
          = ∑ b : Fin n, ∑ c : Fin n,
              T (fun k ↦ EuclideanSpace.single (Fin.cons (α := fun _ ↦ Fin n) b J k) 1) *
                T (fun k ↦ EuclideanSpace.single (Fin.cons (α := fun _ ↦ Fin n) c J k) 1) *
                (Q * P) b c := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hPT c a]; ring
      _ = 0 := by simp [hQP]
  have hQ_frob : frobNorm T_Q ^ 2 = frobNorm (applyVec T w) ^ 2 / ‖w‖ ^ 2 := by
    have hQlin : ∀ y : EuclideanSpace ℝ (Fin n),
        Q.toEuclideanLin y = (⟪w, y⟫_ℝ / ‖w‖ ^ 2) • w := fun y ↦ by
      simp only [Q, P, map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply]
      rw [orthComplProj_toEuclideanLin_eq, real_inner_self_eq_norm_sq, sub_sub_cancel]
    have hterm : ∀ (a : Fin n) (J : Fin p → Fin n),
        T_Q (fun k ↦ EuclideanSpace.single (Fin.cons (α := fun _ ↦ Fin n) a J k) 1) =
          (w.ofLp a / ‖w‖ ^ 2) * applyVec T w (fun j ↦ EuclideanSpace.single (J j) 1) := by
      intro a J
      dsimp only [T_Q]; rw [tensorModeMatMul, tensorAllMatMul_apply]
      have hupd : (fun i : Fin (p + 1) ↦
          ((Function.update (fun _ : Fin p.succ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 Q)
            i).toEuclideanLin (EuclideanSpace.single (Fin.cons (α := fun _ ↦ Fin n) a J i) 1)) =
          Fin.cons (Q.toEuclideanLin (EuclideanSpace.single a 1))
            (fun j ↦ EuclideanSpace.single (J j) 1) := by
        funext i; induction i using Fin.cases <;> simp
      have hwin : ⟪w, EuclideanSpace.single a (1 : ℝ)⟫_ℝ = w.ofLp a := by
        rw [PiLp.inner_apply, Finset.sum_eq_single a]
        · simp [EuclideanSpace.single]
        · intro k _ hk; simp [EuclideanSpace.single, hk]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hupd, hQlin, hwin, ← applyVec_apply, applyVec_smul_right, smul_apply, smul_eq_mul]
    rw [frobNorm_sq_eq_sum]
    rw [← Fintype.sum_equiv e
      (fun ⟨a, J⟩ ↦
        (T_Q (fun k ↦ EuclideanSpace.single (Fin.cons (α := fun _ ↦ Fin n) a J k) 1)) ^ 2)
      (fun I ↦ (T_Q (fun k ↦ EuclideanSpace.single (I k) 1)) ^ 2)
      (fun ⟨a, J⟩ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [hterm, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    have hwsum : ∑ a : Fin n, (w.ofLp a / ‖w‖ ^ 2) ^ 2 = (‖w‖ ^ 2)⁻¹ := by
      have hwnz : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
      have hnormsq : ∑ a : Fin n, (w.ofLp a) ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun a _ ↦ by simp [Real.norm_eq_abs]
      simp_rw [div_pow, ← Finset.sum_div, hnormsq]
      field_simp [hwnz]
    rw [hwsum, ← frobNorm_sq_eq_sum]
    ring
  have hP_ge : frobNorm (tensorMatMul T P) ^ 2 ≤ frobNorm T_P ^ 2 := by
    have hcomp : tensorMatMul T P =
        tensorAllMatMul T_P (fun i : Fin (p + 1) ↦ if i = 0 then 1 else P) := by
      ext s
      simp only [tensorMatMul_apply, T_P, tensorModeMatMul, tensorAllMatMul_apply]
      congr 1; funext i
      induction i using Fin.cases <;> simp
    have hnorm_le := frobNorm_tensorAllMatMul_le T_P (fun i : Fin (p + 1) ↦ if i = 0 then 1 else P)
    have hprod_le :
        ∏ i : Fin (p + 1), ‖if i = 0 then (1 : Matrix (Fin n) (Fin n) ℝ) else P‖ ≤ 1 := by
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_).trans_eq
        Finset.prod_const_one
      split_ifs
      · exact Matrix.l2_opNorm_one_le
      · exact norm_orthComplProj_le_one w
    have hle : frobNorm (tensorMatMul T P) ≤ frobNorm T_P := by
      rw [hcomp]
      exact hnorm_le.trans (mul_le_of_le_one_left (frobNorm_nonneg T_P) hprod_le)
    exact pow_le_pow_left₀ (frobNorm_nonneg _) hle 2
  have hsq : frobNorm T ^ 2 = frobNorm T_Q ^ 2 + frobNorm T_P ^ 2 := by
    conv_lhs => rw [hsplit]
    rw [frobNorm_add_sq, horth, mul_zero, add_zero]
  linarith

/-- Householder alignment (`work.tex:195`): for nonzero `s : EuclideanSpace ℝ (Fin n)`, `0 < n` and
there exist an orthogonal matrix `Q ∈ unitaryGroup (Fin n) ℝ` and nonzero `r : ℝ` mapping `e₀` to
`r • s`. -/
theorem exists_householder_unitary_mulVec_single {n : ℕ} {s : EuclideanSpace ℝ (Fin n)}
    (hs : s ≠ 0) :
    ∃ (hn : 0 < n) (Q : Matrix (Fin n) (Fin n) ℝ) (r : ℝ),
      Q ∈ Matrix.unitaryGroup (Fin n) ℝ ∧ r ≠ 0 ∧
        Q.toEuclideanLin (EuclideanSpace.single ⟨0, hn⟩ 1) = r • s := by
  have hn : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_eq
    exact hs (Subsingleton.elim s 0)
  let k : Fin n := ⟨0, hn⟩
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.householder (Matrix.householderElimVec k s)
  let τ : ℝ := Matrix.householderTarget k s
  have hQ_mem : Q ∈ Matrix.unitaryGroup (Fin n) ℝ := Matrix.householder_mem_unitaryGroup _
  have hτ_ne : τ ≠ 0 := by
    have hnorm : |τ| = ‖s‖ := Matrix.norm_householderTarget k s
    exact abs_ne_zero.mp (hnorm ▸ norm_ne_zero_iff.mpr hs)
  have hQs : Q.toEuclideanLin s = τ • EuclideanSpace.single k 1 :=
    Matrix.householder_householderElimVec_toEuclideanLin k s
  have hQQ : Q.toEuclideanLin (Q.toEuclideanLin s) = s := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.householder_mul_self]; simp
  have hQe0 : Q.toEuclideanLin (EuclideanSpace.single k 1) = τ⁻¹ • s := by
    have h1 := congrArg Q.toEuclideanLin hQs
    rw [hQQ, map_smul] at h1
    have h2 := congrArg (fun v ↦ τ⁻¹ • v) h1.symm
    simpa [smul_smul, inv_mul_cancel₀ hτ_ne] using h2
  exact ⟨hn, Q, τ⁻¹, hQ_mem, inv_ne_zero hτ_ne, hQe0⟩

end OrthogonalSplittingAndHouseholder

end Papers.arxiv_2301_11678
