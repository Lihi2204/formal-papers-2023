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

public import Papers.arxiv_2301_11678.TensorNorms

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Higher-Order Secant Update Definitions, Weight Criteria, and Low-Rank Structure

Core operator definitions and algebraic properties for the weighted Frobenius least-change
higher-order secant update (`HOSU`) in Sections 3 and 4 of `arXiv:2301.11678v2`:

- **Weight-step correspondence**: `weightStepVec` (`v = W⁻ᵀ W⁻¹ s`) and the positive-definiteness
  criterion `exists_isUnit_weightStepVec_eq_iff` (`0 < ⟪v, s⟫_ℝ` or `v = 0 ∧ s = 0`).
- **Four `(HOSU)` forms**: `IsHosuMinimizer`, `hosuExplicitVec` / `hosuExplicit`,
  `hosuLowRankTensorVec` / `IsHosuLowRankForm`, `hosuRecursive`, and `hosuUpdate`.
- **Algebraic properties**: zero-step evaluations, sign/rescaling invariance
  (`hosuExplicitVec_smul`), symmetry preservation, low-rank algebraic identity
  (`hosuExplicitVec_eq_lowRank`), and orthogonal-subspace annihilation
  (`hosuExplicitVec_apply_of_orth`).

## Main declarations

- `Papers.«arxiv-2301.11678».weightStepVec`,
  `Papers.«arxiv-2301.11678».exists_isUnit_weightStepVec_eq_iff`.
- `Papers.«arxiv-2301.11678».IsHosuMinimizer`,
  `Papers.«arxiv-2301.11678».hosuExplicitVec`, `Papers.«arxiv-2301.11678».hosuExplicit`,
  `Papers.«arxiv-2301.11678».hosuRecursive`, `Papers.«arxiv-2301.11678».hosuUpdate`,
  `Papers.«arxiv-2301.11678».hosuLowRankTensorVec`,
  `Papers.«arxiv-2301.11678».IsHosuLowRankForm`.
- `Papers.«arxiv-2301.11678».hosuExplicitVec_smul`,
  `Papers.«arxiv-2301.11678».hosuExplicitVec_eq_lowRank`,
  `Papers.«arxiv-2301.11678».hosuExplicitVec_apply_of_orth`.

## Source correspondence

- `arXiv:2301.11678v2`, Section 3 (Eq. `(HOSU)`, lines 160–162) and Section 4 (Theorem 4.1,
  lines 176–278).
-/

public section

namespace Papers.arxiv_2301_11678

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator

/-! ### Auxiliary cast, permutation, and outer-product helpers -/

section Helpers

lemma inner_toEuclideanLin_transpose_left' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  have hAT : Aᵀ = Aᴴ := by ext i j; simp
  rw [hAT, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

lemma toEuclideanLin_mul_inv' {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnit W)
    (x : EuclideanSpace ℝ (Fin n)) : W.toEuclideanLin (W⁻¹.toEuclideanLin x) = x := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.mul_nonsing_inv W (W.isUnit_iff_isUnit_det.mp hW)]; simp

lemma castOrder_add {n p q : ℕ} (h : p = q) (A B : Tensor n p) :
    castOrder h (A + B) = castOrder h A + castOrder h B :=
  (castOrder h).map_add A B

lemma castOrder_sub {n p q : ℕ} (h : p = q) (A B : Tensor n p) :
    castOrder h (A - B) = castOrder h A - castOrder h B :=
  (castOrder h).map_sub A B

lemma castOrder_smul {n p q : ℕ} (h : p = q) (c : ℝ) (A : Tensor n p) :
    castOrder h (c • A) = c • castOrder h A :=
  (castOrder h).map_smul c A

lemma castOrder_tensorMatMul {n p q : ℕ} (h : p = q) (T : Tensor n p)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    castOrder h (tensorMatMul T W) = tensorMatMul (castOrder h T) W := by
  subst h; simp

lemma applyVec_castOrder_tensorMatMul {n p : ℕ} (h : p = (p - 1) + 1) (T : Tensor n p)
    (W : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    applyVec (castOrder h (tensorMatMul T W)) r =
      tensorMatMul (applyVec (castOrder h T) (W.toEuclideanLin r)) W := by
  rw [castOrder_tensorMatMul, applyVec_tensorMatMul]

lemma tensorMatMul_vecTensor {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) :
    tensorMatMul (vecTensor v) W = vecTensor (Wᵀ.toEuclideanLin v) := by
  ext s; simp only [tensorMatMul_apply, vecTensor_apply]
  exact (inner_toEuclideanLin_transpose_left' W v (s 0)).symm

lemma applyVec_castOrder_contractVecPow_succ {n p k : ℕ} (hk : k + 1 ≤ p)
    (h1 : p = (p - 1) + 1) (h2 : p - (k + 1) = (p - 1) - k)
    (T : Tensor n p) (s : EuclideanSpace ℝ (Fin n)) :
    contractVecPow (applyVec (castOrder h1 T) s) k s =
      castOrder h2 (contractVecPow T (k + 1) s) := by
  ext u
  have hk1 : k ≤ p - 1 := by omega
  rw [contractVecPow_apply hk1, applyVec_apply, castOrder_apply, castOrder_apply,
    contractVecPow_apply hk]
  congr 1; funext r
  by_cases hr0 : r.val = 0
  · have hcast_r : Fin.cast h1 r = 0 := Fin.ext hr0
    have hrlt : r.val < k + 1 := by omega
    rw [hcast_r, Fin.cons_zero]
    simp [hrlt]
  · have hr1 : 1 ≤ r.val := Nat.pos_of_ne_zero hr0
    have hcast_r : Fin.cast h1 r = (⟨r.val - 1, by omega⟩ : Fin (p - 1)).succ := by
      apply Fin.ext; simp; omega
    rw [hcast_r, Fin.cons_succ]
    by_cases hrlt : r.val < k + 1
    · have hlt' : r.val - 1 < k := by omega
      simp [hrlt, hlt']
    · have hlt' : ¬ r.val - 1 < k := by omega
      simp only [hrlt, hlt', ↓reduceDIte]
      congr 1; apply Fin.ext; simp; omega

lemma outerProd_sum_left {n p₁ p₂ : ℕ} {α : Type*} (t : Finset α)
    (f : α → Tensor n p₁) (B : Tensor n p₂) :
    outerProd (∑ a ∈ t, f a) B = ∑ a ∈ t, outerProd (f a) B := by
  ext s; simp [Finset.sum_mul]

lemma outerProd_castOrder_right {n p₁ p₂ q : ℕ} (h : p₂ = q) (hadd : p₁ + p₂ = p₁ + q)
    (A : Tensor n p₁) (B : Tensor n p₂) :
    outerProd A (castOrder h B) = castOrder hadd (outerProd A B) := by
  subst h; simp

lemma castOrder_comp {n a b c : ℕ} (h1 : a = b) (h2 : b = c) (T : Tensor n a) :
    castOrder h2 (castOrder h1 T) = castOrder (h1.trans h2) T := by
  subst h1 h2; simp

lemma outerPow_smul {n j : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    outerPow j (c • v) = c ^ j • outerPow j v := by
  ext s
  simp only [outerPow_apply, smul_apply, smul_eq_mul, real_inner_smul_left]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma outerProd_outerPow_vecTensor_perm {n a b q : ℕ}
    (ha : a + b = q) (hb : (a + 1) + b = q + 1)
    (v : EuclideanSpace ℝ (Fin n)) (B : Tensor n b) :
    symmetrize (outerProd (castOrder ha (outerProd (outerPow a v) B)) (vecTensor v)) =
      castOrder hb (symmetrize (outerProd (outerPow (a + 1) v) B)) := by
  rw [← symmetrize_castOrder hb]
  let f : ℕ → ℕ := fun k ↦ if k < a then k else if k = a then q else k - 1
  let g : ℕ → ℕ := fun k ↦ if k < a then k else if k = q then a else k + 1
  let σ : Equiv.Perm (Fin (q + 1)) :=
    { toFun := fun i ↦ ⟨f i.val, by have := i.isLt; dsimp [f]; split_ifs <;> omega⟩
      invFun := fun i ↦ ⟨g i.val, by have := i.isLt; dsimp [g]; split_ifs <;> omega⟩
      left_inv := fun i ↦ Fin.ext <| by have := i.isLt; dsimp [f, g]; split_ifs <;> omega
      right_inv := fun i ↦ Fin.ext <| by have := i.isLt; dsimp [f, g]; split_ifs <;> omega }
  have hperm : outerProd (castOrder ha (outerProd (outerPow a v) B)) (vecTensor v) =
      permAct σ (castOrder hb (outerProd (outerPow (a + 1) v) B)) := by
    ext u
    simp only [outerProd_apply, castOrder_apply, vecTensor_apply, permAct_apply,
      Function.comp_apply]
    have hpow : outerPow (a + 1) v
          (fun i : Fin (a + 1) ↦ u (σ (Fin.cast hb (Fin.castAdd b i)))) =
        outerPow a v (fun i : Fin a ↦ u (Fin.castAdd 1 (Fin.cast ha (Fin.castAdd b i)))) *
          ⟪v, u (Fin.natAdd q 0)⟫_ℝ := by
      simp only [outerPow_apply, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hidx : σ (Fin.cast hb (Fin.castAdd b i.castSucc)) =
            Fin.castAdd 1 (Fin.cast ha (Fin.castAdd b i)) := by
          apply Fin.ext; have := i.isLt; dsimp [σ, f]; split_ifs; omega
        rw [hidx]
      · have hlast : σ (Fin.cast hb (Fin.castAdd b (Fin.last a))) = Fin.natAdd q 0 := by
          apply Fin.ext; dsimp [σ, f]; split_ifs <;> omega
        rw [hlast]
    have hB : B (fun j : Fin b ↦ u (Fin.castAdd 1 (Fin.cast ha (Fin.natAdd a j)))) =
        B (fun j : Fin b ↦ u (σ (Fin.cast hb (Fin.natAdd (a + 1) j)))) := by
      congr 1; funext j
      have hidx : σ (Fin.cast hb (Fin.natAdd (a + 1) j)) =
          Fin.castAdd 1 (Fin.cast ha (Fin.natAdd a j)) := by
        apply Fin.ext; dsimp [σ, f]; split_ifs <;> omega
      rw [hidx]
    rw [hpow, hB]; ring
  rw [hperm, symmetrize_permAct]

lemma outerProd_outerPow_zero_order {n p : ℕ} (h : p + 0 = p) (v : EuclideanSpace ℝ (Fin n))
    (c : Tensor n 0) :
    outerProd (outerPow p v) c = castOrder h.symm (c Fin.elim0 • outerPow p v) := by
  ext s
  simp only [outerProd_apply, castOrder_apply, smul_apply, smul_eq_mul]
  rw [mul_comm, Subsingleton.elim (fun j : Fin 0 ↦ s (Fin.natAdd p j)) Fin.elim0]
  congr 3

lemma outerProd_zero_order_left {n p : ℕ} (h : 0 + p = p) (c : Tensor n 0)
    (T : Tensor n p) :
    outerProd c T = castOrder h.symm (c Fin.elim0 • T) := by
  ext s
  simp only [outerProd_apply, castOrder_apply, smul_apply, smul_eq_mul]
  rw [Subsingleton.elim (fun i : Fin 0 ↦ s (Fin.castAdd p i)) Fin.elim0]
  congr 3; funext j; congr 1; exact Fin.ext (Nat.zero_add j.val)

end Helpers

/-! ### Weight-step vector and HOSU operator definitions -/

section Definitions

/-- Effective update direction `v = W⁻ᵀ W⁻¹ s` determined by weight matrix `W` and step `s`. -/
noncomputable def weightStepVec {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (W⁻¹)ᵀ.toEuclideanLin (W⁻¹.toEuclideanLin s)

theorem weightStepVec_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    weightStepVec W s = (W⁻¹)ᵀ.toEuclideanLin (W⁻¹.toEuclideanLin s) := by rfl

@[simp, grind =] theorem weightStepVec_one {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    weightStepVec (1 : Matrix (Fin n) (Fin n) ℝ) s = s := by
  simp [weightStepVec_def]

@[simp, grind =] theorem weightStepVec_zero {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    weightStepVec W 0 = 0 := by
  simp [weightStepVec_def]

theorem inner_weightStepVec_self {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) :
    ⟪weightStepVec W s, s⟫_ℝ = ‖W⁻¹.toEuclideanLin s‖ ^ 2 := by
  rw [weightStepVec_def, inner_toEuclideanLin_transpose_left', real_inner_self_eq_norm_sq]

theorem inner_weightStepVec_pos {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnit W)
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) :
    0 < ⟪weightStepVec W s, s⟫_ℝ := by
  rw [inner_weightStepVec_self]
  refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hs ?_)
  rw [← toEuclideanLin_mul_inv' hW s, h0, map_zero]

lemma transpose_toEuclideanLin_weightStepVec {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUnit W) (s : EuclideanSpace ℝ (Fin n)) :
    Wᵀ.toEuclideanLin (weightStepVec W s) = W⁻¹.toEuclideanLin s := by
  rw [weightStepVec_def, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul W (W.isUnit_iff_isUnit_det.mp hW), Matrix.transpose_one]; simp

/-- **Positive-definiteness criterion for `v = W⁻ᵀ W⁻¹ s` (`work.tex:276`)**: `v` arises from a
nonsingular weight matrix `W` via `weightStepVec W s = v` if and only if `0 < ⟪v, s⟫_ℝ` or
`v = 0 ∧ s = 0`. -/
theorem exists_isUnit_weightStepVec_eq_iff {n : ℕ} (v s : EuclideanSpace ℝ (Fin n)) :
    (∃ W : Matrix (Fin n) (Fin n) ℝ, IsUnit W ∧ weightStepVec W s = v) ↔
      0 < ⟪v, s⟫_ℝ ∨ (v = 0 ∧ s = 0) := by
  constructor
  · rintro ⟨W, hW, rfl⟩
    by_cases hs : s = 0
    · right; simp [hs]
    · left; exact inner_weightStepVec_pos hW hs
  · rintro (hpos | ⟨rfl, rfl⟩)
    · have hs : s ≠ 0 := fun h0 ↦ by simp [h0] at hpos
      obtain ⟨hn, Q, r, hQ_mem, hr_ne, hQe0⟩ := exists_householder_unitary_mulVec_single hs
      let k₀ : Fin n := ⟨0, hn⟩
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k₀ 1
      have hQs : Qᵀ.toEuclideanLin s = r⁻¹ • e₀ := by
        have hQTQ : Qᵀ * Q = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ_mem
        have h1 := congrArg Qᵀ.toEuclideanLin hQe0
        rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hQTQ, Matrix.toLpLin_one,
          LinearMap.id_apply, map_smul] at h1
        have h2 := congrArg (fun z ↦ r⁻¹ • z) h1.symm
        simpa [smul_smul, inv_mul_cancel₀ hr_ne] using h2
      let v' : EuclideanSpace ℝ (Fin n) := Qᵀ.toEuclideanLin v
      have hv'0 : v'.ofLp k₀ = r * ⟪v, s⟫_ℝ := by
        have he0_inner : ⟪e₀, v'⟫_ℝ = v'.ofLp k₀ := by
          rw [PiLp.inner_apply, Finset.sum_eq_single k₀]
          · simp [e₀, EuclideanSpace.single]
          · intro j _ hj; simp [e₀, EuclideanSpace.single, hj]
          · intro h; exact absurd (Finset.mem_univ k₀) h
        rw [← he0_inner, real_inner_comm, show v' = Qᵀ.toEuclideanLin v from rfl,
          inner_toEuclideanLin_transpose_left', hQe0, real_inner_smul_right]
      let α : ℝ := r
      have hαv'0 : 0 < α * v'.ofLp k₀ := by
        rw [hv'0, show α * (r * ⟪v, s⟫_ℝ) = r ^ 2 * ⟪v, s⟫_ℝ by dsimp [α]; ring]
        exact mul_pos (sq_pos_of_ne_zero hr_ne) hpos
      let b₀ : ℝ := Real.sqrt (α * v'.ofLp k₀)
      have hb₀_pos : 0 < b₀ := Real.sqrt_pos.mpr hαv'0
      have hb₀_sq : b₀ * b₀ = α * v'.ofLp k₀ := Real.mul_self_sqrt hαv'0.le
      let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
        if i = k₀ then if j = k₀ then b₀ else (α * v'.ofLp j) / b₀
        else if i = j then 1 else 0
      let B_inv : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
        if i = k₀ then if j = k₀ then b₀⁻¹ else -(α * v'.ofLp j) / (b₀ * b₀)
        else if i = j then 1 else 0
      have hBBinv : B * B_inv = 1 := by
        ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
        by_cases hi : i = k₀
        · subst hi
          by_cases hj : j = k₀
          · subst hj
            rw [Finset.sum_eq_single k₀]
            · simp [B, B_inv, mul_inv_cancel₀ hb₀_pos.ne']
            · intro l _ hl; simp [B, B_inv, hl]
            · intro h; exact absurd (Finset.mem_univ k₀) h
          · have hsub : (∑ l : Fin n, B k₀ l * B_inv l j) =
                B k₀ k₀ * B_inv k₀ j + B k₀ j * B_inv j j := by
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
              have hrest : ∑ l ∈ Finset.univ.erase j, B k₀ l * B_inv l j =
                  B k₀ k₀ * B_inv k₀ j := by
                refine Finset.sum_eq_single k₀ ?_ (fun h ↦ absurd
                  (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ k₀⟩) h)
                intro l hl hlk
                have hlj := (Finset.mem_erase.mp hl).1
                simp [B, B_inv, hlk, hlj]
              rw [hrest]
            rw [hsub]
            simp only [B, B_inv, Matrix.of_apply, ↓reduceIte, hj, Ne.symm hj]
            have h0 : b₀ * (-(α * v'.ofLp j) / (b₀ * b₀)) + (α * v'.ofLp j) / b₀ * 1 = 0 := by
              field_simp [hb₀_pos.ne']; ring
            simpa using h0
        · rw [Finset.sum_eq_single i]
          · by_cases hij : i = j
            · subst hij; simp [B, B_inv, hi]
            · simp [B, B_inv, hi, hij]
          · intro l _ hli; simp [B, hi, hli.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
      have hBinvB : B_inv * B = 1 := by
        ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
        by_cases hi : i = k₀
        · subst hi
          by_cases hj : j = k₀
          · subst hj
            rw [Finset.sum_eq_single k₀]
            · simp [B, B_inv, inv_mul_cancel₀ hb₀_pos.ne']
            · intro l _ hl; simp [B, B_inv, hl]
            · intro h; exact absurd (Finset.mem_univ k₀) h
          · have hsub : (∑ l : Fin n, B_inv k₀ l * B l j) =
                B_inv k₀ k₀ * B k₀ j + B_inv k₀ j * B j j := by
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
              have hrest : ∑ l ∈ Finset.univ.erase j, B_inv k₀ l * B l j =
                  B_inv k₀ k₀ * B k₀ j := by
                refine Finset.sum_eq_single k₀ ?_ (fun h ↦ absurd
                  (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ k₀⟩) h)
                intro l hl hlk
                have hlj := (Finset.mem_erase.mp hl).1
                simp [B, B_inv, hlk, hlj]
              rw [hrest]
            rw [hsub]
            simp only [B, B_inv, Matrix.of_apply, ↓reduceIte, hj, Ne.symm hj]
            have h0 : b₀⁻¹ * ((α * v'.ofLp j) / b₀) + -(α * v'.ofLp j) / (b₀ * b₀) * 1 = 0 := by
              field_simp [hb₀_pos.ne']; ring
            simpa using h0
        · rw [Finset.sum_eq_single i]
          · by_cases hij : i = j
            · subst hij; simp [B, B_inv, hi]
            · simp [B, B_inv, hi, hij]
          · intro l _ hli; simp [B_inv, hi, hli.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
      let A : Matrix (Fin n) (Fin n) ℝ := B * Qᵀ
      let W : Matrix (Fin n) (Fin n) ℝ := Q * B_inv
      have hAW : A * W = 1 := by
        calc
          A * W = B * (Qᵀ * Q) * B_inv := by simp only [A, W, Matrix.mul_assoc]
          _ = B * B_inv := by
            have hQTQ : Qᵀ * Q = 1 := by
              simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ_mem
            rw [hQTQ, Matrix.mul_one]
          _ = 1 := hBBinv
      have hWA : W * A = 1 := by
        calc
          W * A = Q * (B_inv * B) * Qᵀ := by simp only [A, W, Matrix.mul_assoc]
          _ = Q * Qᵀ := by rw [hBinvB, Matrix.mul_one]
          _ = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ_mem
      have hW_unit : IsUnit W := ⟨⟨W, A, hWA, hAW⟩, rfl⟩
      have hW_inv : W⁻¹ = A := Matrix.inv_eq_right_inv hWA
      refine ⟨W, hW_unit, ?_⟩
      rw [weightStepVec_def, hW_inv, show A = B * Qᵀ from rfl, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply, hQs, map_smul]
      have hBe0 : B.toEuclideanLin e₀ = b₀ • e₀ := by
        ext i; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, e₀,
          EuclideanSpace.single, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
        rw [Finset.sum_eq_single k₀]
        · by_cases hi : i = k₀ <;> simp [B, hi]
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      have hBT : (B * Qᵀ)ᵀ = Q * Bᵀ := by simp [Matrix.transpose_mul]
      have hBTe0 : Bᵀ.toEuclideanLin e₀ = (b₀⁻¹ * α) • v' := by
        ext j
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, e₀,
          EuclideanSpace.single, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
        rw [Finset.sum_eq_single k₀]
        · by_cases hj : j = k₀
          · subst hj; simp only [B, Matrix.of_apply, ↓reduceIte, mul_one]
            calc
              b₀ = b₀⁻¹ * (b₀ * b₀) := by field_simp [hb₀_pos.ne']
              _ = b₀⁻¹ * (α * v'.ofLp k₀) := by rw [hb₀_sq]
              _ = b₀⁻¹ * α * v'.ofLp k₀ := by ring
          · simp only [B, Matrix.of_apply, ↓reduceIte, hj, mul_one]
            field_simp [hb₀_pos.ne']
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      have hcoef : r⁻¹ * (b₀ * (b₀⁻¹ * α)) = 1 := by
        dsimp [α]; field_simp [hb₀_pos.ne', hr_ne]
      have hQQv : Q.toEuclideanLin v' = v := by
        dsimp only [v']; rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
        have hQQT : Q * Qᵀ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ_mem
        rw [hQQT]; simp
      rw [hBe0, map_smul, hBT, Matrix.toLpLin_mul_same, LinearMap.comp_apply, map_smul, hBTe0,
        smul_smul, map_smul, smul_smul, hcoef, one_smul, hQQv]
    · exact ⟨1, isUnit_one, by simp⟩

/-- Weighted Frobenius least-change minimizer predicate for `(HOSU)` (`work.tex:160-162, 180`). -/
def IsHosuMinimizer {n p : ℕ} (hp : 1 ≤ p) (C_bullet C_tilde : Tensor n p)
    (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n))
    (C_plus : Tensor n p) : Prop :=
  IsSymmetric C_plus ∧
    applyVec (castOrder (by omega : p = (p - 1) + 1) C_plus) s =
      applyVec (castOrder (by omega : p = (p - 1) + 1) C_tilde) s ∧
    ∀ C : Tensor n p, IsSymmetric C →
      applyVec (castOrder (by omega : p = (p - 1) + 1) C) s =
        applyVec (castOrder (by omega : p = (p - 1) + 1) C_tilde) s →
      frobNorm (tensorMatMul (C_plus - C_bullet) W) ≤
        frobNorm (tensorMatMul (C - C_bullet) W)

theorem isHosuMinimizer_iff {n p : ℕ} (hp : 1 ≤ p) (C_bullet C_tilde : Tensor n p)
    (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n))
    (C_plus : Tensor n p) :
    IsHosuMinimizer hp C_bullet C_tilde W s C_plus ↔
      IsSymmetric C_plus ∧
        applyVec (castOrder (by omega : p = (p - 1) + 1) C_plus) s =
          applyVec (castOrder (by omega : p = (p - 1) + 1) C_tilde) s ∧
        ∀ C : Tensor n p, IsSymmetric C →
          applyVec (castOrder (by omega : p = (p - 1) + 1) C) s =
            applyVec (castOrder (by omega : p = (p - 1) + 1) C_tilde) s →
          frobNorm (tensorMatMul (C_plus - C_bullet) W) ≤
            frobNorm (tensorMatMul (C - C_bullet) W) :=
  Iff.rfl

/-- Explicit higher-order secant update parameterized by an arbitrary direction vector `v`
(`work.tex:181, 274-277`). -/
noncomputable def hosuExplicitVec {n p : ℕ} (C_bullet C_tilde : Tensor n p)
    (v s : EuclideanSpace ℝ (Fin n)) : Tensor n p :=
  C_bullet + ∑ j ∈ Finset.Icc 1 p,
    ((-1 : ℝ) ^ (j + 1) * (Nat.choose p j : ℝ) * (⟪v, s⟫_ℝ)⁻¹ ^ j) •
      (if hj : j ≤ p then
        castOrder (Nat.add_sub_of_le hj)
          (symmetrize (outerProd (outerPow j v) (contractVecPow (C_tilde - C_bullet) j s)))
      else 0)

theorem hosuExplicitVec_def {n p : ℕ} (C_bullet C_tilde : Tensor n p)
    (v s : EuclideanSpace ℝ (Fin n)) :
    hosuExplicitVec C_bullet C_tilde v s =
      C_bullet + ∑ j ∈ Finset.Icc 1 p,
        ((-1 : ℝ) ^ (j + 1) * (Nat.choose p j : ℝ) * (⟪v, s⟫_ℝ)⁻¹ ^ j) •
          (if hj : j ≤ p then
            castOrder (Nat.add_sub_of_le hj)
              (symmetrize (outerProd (outerPow j v) (contractVecPow (C_tilde - C_bullet) j s)))
          else 0) := by
  rfl

/-- Explicit `(HOSU)` formula (Theorem 4.1(b), `work.tex:181`). -/
noncomputable def hosuExplicit {n p : ℕ} (C_bullet C_tilde : Tensor n p)
    (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) : Tensor n p :=
  hosuExplicitVec C_bullet C_tilde (weightStepVec W s) s

theorem hosuExplicit_def {n p : ℕ} (C_bullet C_tilde : Tensor n p)
    (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    hosuExplicit C_bullet C_tilde W s =
      hosuExplicitVec C_bullet C_tilde (weightStepVec W s) s := by
  rfl

/-- Recursive projection form of `(HOSU)` (Theorem 4.1(d), `work.tex:183`). -/
noncomputable def hosuRecursive {n p : ℕ} (C_bullet C_tilde : Tensor n p)
    (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) : Tensor n p :=
  C_tilde + tensorMatMul (C_bullet - C_tilde) (conjStepProj W s)

theorem hosuRecursive_def {n p : ℕ} (C_bullet C_tilde : Tensor n p)
    (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    hosuRecursive C_bullet C_tilde W s =
      C_tilde + tensorMatMul (C_bullet - C_tilde) (conjStepProj W s) := by
  rfl

/-- Canonical `(HOSU)` update operator, returning `C_bullet` cleanly when `s = 0` or `p = 0`. -/
noncomputable def hosuUpdate {n p : ℕ} (C_bullet C_tilde : Tensor n p)
    (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) : Tensor n p :=
  hosuExplicit C_bullet C_tilde W s

theorem hosuUpdate_def {n p : ℕ} (C_bullet C_tilde : Tensor n p)
    (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    hosuUpdate C_bullet C_tilde W s = hosuExplicit C_bullet C_tilde W s := by
  rfl

/-- Explicit low-rank `(p - 1)`-tensor factor `A` in Theorem 4.1(c) (Eq. (4.6b), `work.tex:239`).
-/
noncomputable def hosuLowRankTensorVec {n p : ℕ} (hp : 1 ≤ p)
    (B : Tensor n (p - 1)) (v s : EuclideanSpace ℝ (Fin n)) : Tensor n (p - 1) :=
  symmetrize <| ∑ j ∈ Finset.Icc 1 p,
    ((-1 : ℝ) ^ (j + 1) * (Nat.choose p j : ℝ) * (⟪v, s⟫_ℝ)⁻¹ ^ j) •
      (if hj : j ≤ p then
        castOrder (by omega : (j - 1) + ((p - 1) - (j - 1)) = p - 1)
          (outerProd (outerPow (j - 1) v) (contractVecPow B (j - 1) s))
      else 0)

theorem hosuLowRankTensorVec_def {n p : ℕ} (hp : 1 ≤ p)
    (B : Tensor n (p - 1)) (v s : EuclideanSpace ℝ (Fin n)) :
    hosuLowRankTensorVec hp B v s =
      symmetrize (∑ j ∈ Finset.Icc 1 p,
        ((-1 : ℝ) ^ (j + 1) * (Nat.choose p j : ℝ) * (⟪v, s⟫_ℝ)⁻¹ ^ j) •
          (if hj : j ≤ p then
            castOrder (by omega : (j - 1) + ((p - 1) - (j - 1)) = p - 1)
              (outerProd (outerPow (j - 1) v) (contractVecPow B (j - 1) s))
          else 0)) := by
  rfl

/-- Low-rank characterization predicate (Theorem 4.1(c), `work.tex:182`). -/
def IsHosuLowRankForm {n p : ℕ} (hp : 1 ≤ p) (C_bullet C_tilde : Tensor n p)
    (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) (C_plus : Tensor n p) : Prop :=
  ∃ A : Tensor n (p - 1), IsSymmetric A ∧
    C_plus = C_bullet + castOrder (by omega : (p - 1) + 1 = p)
      (symmetrize (outerProd A (vecTensor (weightStepVec W s)))) ∧
    applyVec (symmetrize (outerProd A (vecTensor (weightStepVec W s)))) s =
      applyVec (castOrder (by omega : p = (p - 1) + 1) (C_tilde - C_bullet)) s

theorem isHosuLowRankForm_iff {n p : ℕ} (hp : 1 ≤ p) (C_bullet C_tilde : Tensor n p)
    (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) (C_plus : Tensor n p) :
    IsHosuLowRankForm hp C_bullet C_tilde W s C_plus ↔
      ∃ A : Tensor n (p - 1), IsSymmetric A ∧
        C_plus = C_bullet + castOrder (by omega : (p - 1) + 1 = p)
          (symmetrize (outerProd A (vecTensor (weightStepVec W s)))) ∧
        applyVec (symmetrize (outerProd A (vecTensor (weightStepVec W s)))) s =
          applyVec (castOrder (by omega : p = (p - 1) + 1) (C_tilde - C_bullet)) s :=
  Iff.rfl

@[simp] theorem hosuExplicitVec_zero_right {n p : ℕ} (C_bullet C_tilde : Tensor n p)
    (v : EuclideanSpace ℝ (Fin n)) :
    hosuExplicitVec C_bullet C_tilde v 0 = C_bullet := by
  have hsum : ∑ j ∈ Finset.Icc 1 p,
      ((-1 : ℝ) ^ (j + 1) * (Nat.choose p j : ℝ) * (⟪v, (0 : EuclideanSpace ℝ (Fin n))⟫_ℝ)⁻¹ ^ j) •
        (if hj : j ≤ p then
          castOrder (Nat.add_sub_of_le hj)
            (symmetrize (outerProd (outerPow j v) (contractVecPow (C_tilde - C_bullet) j 0)))
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    simp [zero_pow (Nat.ne_of_gt hj1)]
  rw [hosuExplicitVec, hsum, add_zero]

@[simp] theorem hosuExplicit_zero_right {n p : ℕ} (C_bullet C_tilde : Tensor n p)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    hosuExplicit C_bullet C_tilde W 0 = C_bullet :=
  hosuExplicitVec_zero_right C_bullet C_tilde _

@[simp] theorem hosuRecursive_zero_right {n p : ℕ} (C_bullet C_tilde : Tensor n p)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnit W) :
    hosuRecursive C_bullet C_tilde W 0 = C_bullet := by
  have hconj : conjStepProj W 0 = 1 := by
    rw [conjStepProj_def, scaledStepProj_zero, Matrix.mul_one,
      Matrix.mul_nonsing_inv W (W.isUnit_iff_isUnit_det.mp hW)]
  rw [hosuRecursive, hconj, tensorMatMul_one]; abel

/-- **Rescaling and sign invariance of the `v`-update (`work.tex:274-277`)**: replacing `v` by
`c • v` for any `c ≠ 0` (in particular `-v`) leaves `hosuExplicitVec` unchanged. -/
theorem hosuExplicitVec_smul {n p : ℕ} (C_bullet C_tilde : Tensor n p)
    {c : ℝ} (hc : c ≠ 0) (v s : EuclideanSpace ℝ (Fin n)) :
    hosuExplicitVec C_bullet C_tilde (c • v) s = hosuExplicitVec C_bullet C_tilde v s := by
  rw [hosuExplicitVec, hosuExplicitVec]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · rw [outerPow_smul, outerProd_smul_left, symmetrize_smul, castOrder_smul, smul_smul,
      real_inner_smul_left]
    have hinv : (c * ⟪v, s⟫_ℝ)⁻¹ ^ j = (⟪v, s⟫_ℝ)⁻¹ ^ j * c⁻¹ ^ j := by
      rw [mul_inv, mul_pow, mul_comm]
    rw [hinv]
    congr 1
    calc
      (-1 : ℝ) ^ (j + 1) * (Nat.choose p j : ℝ) * ((⟪v, s⟫_ℝ)⁻¹ ^ j * c⁻¹ ^ j) * c ^ j
          = (-1 : ℝ) ^ (j + 1) * (Nat.choose p j : ℝ) * (⟪v, s⟫_ℝ)⁻¹ ^ j * (c⁻¹ ^ j * c ^ j) := by
            ring
      _ = (-1 : ℝ) ^ (j + 1) * (Nat.choose p j : ℝ) * (⟪v, s⟫_ℝ)⁻¹ ^ j := by
            rw [← mul_pow, inv_mul_cancel₀ hc, one_pow, mul_one]
  · simp

theorem isSymmetric_hosuExplicitVec {n p : ℕ} {C_bullet C_tilde : Tensor n p}
    (hCb : IsSymmetric C_bullet) (v s : EuclideanSpace ℝ (Fin n)) :
    IsSymmetric (hosuExplicitVec C_bullet C_tilde v s) := by
  refine hCb.add (IsSymmetric.sum _ fun j _ ↦ ?_)
  refine IsSymmetric.smul _ ?_
  split_ifs
  · exact (isSymmetric_symmetrize _).castOrder _
  · exact isSymmetric_zero n p

theorem isSymmetric_hosuExplicit {n p : ℕ} {C_bullet C_tilde : Tensor n p}
    (hCb : IsSymmetric C_bullet) (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    IsSymmetric (hosuExplicit C_bullet C_tilde W s) :=
  isSymmetric_hosuExplicitVec hCb _ s

theorem isSymmetric_hosuUpdate {n p : ℕ} {C_bullet C_tilde : Tensor n p}
    (hCb : IsSymmetric C_bullet) (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    IsSymmetric (hosuUpdate C_bullet C_tilde W s) :=
  isSymmetric_hosuExplicit hCb W s

theorem isSymmetric_hosuLowRankTensorVec {n p : ℕ} (hp : 1 ≤ p)
    (B : Tensor n (p - 1)) (v s : EuclideanSpace ℝ (Fin n)) :
    IsSymmetric (hosuLowRankTensorVec hp B v s) :=
  isSymmetric_symmetrize _

theorem isSymmetric_hosuRecursive {n p : ℕ} {C_bullet C_tilde : Tensor n p}
    (hCb : IsSymmetric C_bullet) (hCt : IsSymmetric C_tilde)
    (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    IsSymmetric (hosuRecursive C_bullet C_tilde W s) :=
  hCt.add ((hCb.sub hCt).tensorMatMul _)

end Definitions

/-! ### Low-rank algebraic reduction and orthogonal-subspace annihilation -/

section AlgebraicStructure

lemma symmetrize_outerProd_hosuLowRankTensorVec {n q : ℕ} (B : Tensor n q)
    (v s : EuclideanSpace ℝ (Fin n)) :
    symmetrize (outerProd (hosuLowRankTensorVec (Nat.succ_pos q) B v s) (vecTensor v)) =
      ∑ j ∈ Finset.Icc 1 (q + 1),
        ((-1 : ℝ) ^ (j + 1) * (Nat.choose (q + 1) j : ℝ) * (⟪v, s⟫_ℝ)⁻¹ ^ j) •
          (if hj : 1 ≤ j ∧ j ≤ q + 1 then
            castOrder (by have := hj.1; have := hj.2; omega : j + (q - (j - 1)) = q + 1)
              (symmetrize (outerProd (outerPow j v) (contractVecPow B (j - 1) s)))
          else 0) := by
  rw [hosuLowRankTensorVec, symmetrize_outerProd_symmetrize_left, outerProd_sum_left,
    symmetrize_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj2 : j ≤ q + 1 := (Finset.mem_Icc.mp hj).2
  have hjj : 1 ≤ j ∧ j ≤ q + 1 := ⟨hj1, hj2⟩
  simp only [hj2, hjj, ↓reduceDIte, outerProd_smul_left, symmetrize_smul]
  congr 1
  cases j with
  | zero => exact absurd hj1 (by decide)
  | succ k =>
    exact outerProd_outerPow_vecTensor_perm (by omega : k + (q - k) = q)
      (by omega : (k + 1) + (q - k) = q + 1) v (contractVecPow B k s)

/-- Equivalence between `hosuExplicitVec` and the low-rank form using `hosuLowRankTensorVec`. -/
theorem hosuExplicitVec_eq_lowRank {n p : ℕ} (hp : 1 ≤ p) (C_bullet C_tilde : Tensor n p)
    (v s : EuclideanSpace ℝ (Fin n)) :
    hosuExplicitVec C_bullet C_tilde v s =
      C_bullet + castOrder (by omega : (p - 1) + 1 = p)
        (symmetrize (outerProd
          (hosuLowRankTensorVec hp
            (applyVec (castOrder (by omega : p = (p - 1) + 1) (C_tilde - C_bullet)) s) v s)
          (vecTensor v))) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  simp only [Nat.succ_sub_one, castOrder_rfl]
  rw [hosuExplicitVec, symmetrize_outerProd_hosuLowRankTensorVec]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj2 : j ≤ q + 1 := (Finset.mem_Icc.mp hj).2
  have hjj : 1 ≤ j ∧ j ≤ q + 1 := ⟨hj1, hj2⟩
  simp only [hj2, hjj, ↓reduceDIte]
  congr 1
  cases j with
  | zero => exact absurd hj1 (by decide)
  | succ k =>
    change castOrder (by omega : (k + 1) + (q + 1 - (k + 1)) = q + 1)
        (symmetrize (outerProd (outerPow (k + 1) v)
          (contractVecPow (C_tilde - C_bullet) (k + 1) s))) =
      castOrder (by omega : (k + 1) + (q - k) = q + 1)
        (symmetrize (outerProd (outerPow (k + 1) v)
          (contractVecPow (applyVec (C_tilde - C_bullet) s) k s)))
    have hcv := applyVec_castOrder_contractVecPow_succ hj2
      (rfl : q + 1 = q + 1) (by omega : q + 1 - (k + 1) = q - k)
      (C_tilde - C_bullet) s
    rw [castOrder_rfl] at hcv
    rw [hcv, outerProd_castOrder_right (by omega : q + 1 - (k + 1) = q - k)
      (by omega : (k + 1) + (q + 1 - (k + 1)) = (k + 1) + (q - k)),
      symmetrize_castOrder, castOrder_comp]

/-- **Orthogonal-subspace annihilation for `hosuExplicitVec`** (`work.tex:202`): evaluating
`hosuExplicitVec C_bullet C_tilde v s - C_bullet` on vectors all orthogonal to `v` gives `0`. -/
theorem hosuExplicitVec_apply_of_orth {n p : ℕ} (C_bullet C_tilde : Tensor n p)
    (v s : EuclideanSpace ℝ (Fin n)) {u : Fin p → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i, ⟪v, u i⟫_ℝ = 0) :
    (hosuExplicitVec C_bullet C_tilde v s - C_bullet) u = 0 := by
  rw [hosuExplicitVec, add_sub_cancel_left, sum_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj2 : j ≤ p := (Finset.mem_Icc.mp hj).2
  simp only [hj2, ↓reduceDIte, smul_apply, smul_eq_mul, castOrder_apply, symmetrize_apply,
    mul_eq_zero]
  right; right
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [outerProd_apply, outerPow_apply, mul_eq_zero]; left
  refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hj1⟩) ?_
  exact hu _

end AlgebraicStructure

end Papers.arxiv_2301_11678
