module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zexian Liu and Qiao Li,
"On the properties of the linear conjugate gradient method", arXiv:2308.00598 (2023-08-01),
https://arxiv.org/abs/2308.00598. Original paper copyright (c) 2023 Zexian Liu and Qiao Li,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or licensor is implied.
See README.md. -/

public import Papers.arxiv_2308_00598.ClassicalCG

/-!
# Conjugacy of Gradients in the Linear Conjugate Gradient Method

Formalization of the gradient conjugacy identities in the linear conjugate gradient method:
for a symmetric positive definite bounded linear operator `A : E →L[ℝ] E` on a real Hilbert space
`E`, consecutive gradients satisfy `⟪g_{k+1}, A g_k⟫_ℝ = -‖g_{k+1}‖ ^ 2 / α_k` (whenever
`g_k ≠ 0`), while every pair of non-adjacent gradients is `A`-conjugate:
`⟪g_{k+1}, A g_i⟫_ℝ = 0` for all `i < k`.

Includes the finite-dimensional Euclidean matrix specialization and a concrete non-diagonal
`3 × 3` symmetric positive definite witness demonstrating strictly three-step convergence,
nontrivial non-adjacent gradient conjugacy `g₂ ⬝ᵥ A *ᵥ g₀ = 0`, and strict failure of adjacent
conjugacy `g₁ ⬝ᵥ A *ᵥ g₀ < 0`.

## Main declarations

- `Papers.arxiv_2308_00598.cgIter_inner_g_succ_A_g`: consecutive gradient bilinear identity
  `⟪g_{k+1}, A g_k⟫_ℝ = -(‖g_{k+1}‖ ^ 2 / α_k)` whenever `g_k ≠ 0`.
- `Papers.arxiv_2308_00598.cgIter_alpha_mul_inner_g_succ_A_g`: unconditional multiplicative form
  `α_k * ⟪g_{k+1}, A g_k⟫_ℝ = -‖g_{k+1}‖ ^ 2`.
- `Papers.arxiv_2308_00598.cgIter_inner_g_succ_A_g_eq_zero`: non-adjacent gradient `A`-conjugacy
  `⟪g_{k+1}, A g_i⟫_ℝ = 0` for all `i < k`.
- `Papers.arxiv_2308_00598.cgIter_inner_g_A_g_eq_zero_of_add_one_lt`: shifted-index form
  `⟪g_k, A g_i⟫_ℝ = 0` for all `i + 1 < k`.
- `Papers.arxiv_2308_00598.cgIter_gradient_conjugacy`: packaged gradient conjugacy theorem.
- `Papers.arxiv_2308_00598.cgIter_matrix_gradient_conjugacy`: `Matrix (Fin n) (Fin n) ℝ`
  specialization in terms of `dotProduct` and `Matrix.mulVec`.
- `Papers.arxiv_2308_00598.exists_cgIter_gradient_conjugacy_fin_three`: concrete non-diagonal
  `3 × 3` SPD witness with three distinct nonzero gradients, exact termination at step `3`,
  `g₂ ⬝ᵥ A *ᵥ g₀ = 0`, and `g₁ ⬝ᵥ A *ᵥ g₀ < 0`.

## Source correspondence

- `NewCGQM.tex`:
  - Abstract: `cgIter_inner_g_A_g_eq_zero_of_add_one_lt`.
  - Theorem 2.1, Eq. (2.1), Eq. (2.2):
    `cgIter_inner_g_succ_A_g`, `cgIter_alpha_mul_inner_g_succ_A_g`,
    `cgIter_inner_g_succ_A_g_eq_zero`, `cgIter_gradient_conjugacy`,
    `cgIter_matrix_gradient_conjugacy`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2308_00598

section GradientConjugacy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Helper identity: when `g_j ≠ 0`, `A (cgD A b x₀ j) = (α_j)⁻¹ • (g_{j+1} - g_j)`. -/
private theorem cgIter_apply_d_eq_inv_alpha_smul_sub {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) {j : ℕ} (hgj : cgG A b x₀ j ≠ 0) :
    A (cgD A b x₀ j) = (cgAlpha A b x₀ j)⁻¹ • (cgG A b x₀ (j + 1) - cgG A b x₀ j) := by
  have hα : cgAlpha A b x₀ j ≠ 0 := (cgIter_alpha_pos hA b x₀ hgj).ne'
  rw [cgG_succ_sub, smul_smul, inv_mul_cancel₀ hα, one_smul]

/-- For an SPD operator `A` and any iteration `k` with `g_k ≠ 0`, consecutive linear CG gradients
satisfy `⟪g_{k+1}, A g_k⟫_ℝ = -(‖g_{k+1}‖ ^ 2 / α_k)`. -/
theorem cgIter_inner_g_succ_A_g {A : E →L[ℝ] E} (hA : Optimization.IsSPD A) (b x₀ : E) {k : ℕ}
    (hgk : cgG A b x₀ k ≠ 0) :
    ⟪cgG A b x₀ (k + 1), A (cgG A b x₀ k)⟫_ℝ =
      -(‖cgG A b x₀ (k + 1)‖ ^ 2 / cgAlpha A b x₀ k) := by
  cases k with
  | zero =>
    have hg0 : cgG A b x₀ 0 = -cgD A b x₀ 0 := by rw [cgD_zero, neg_neg]
    rw [hg0, map_neg, inner_neg_right, cgIter_apply_d_eq_inv_alpha_smul_sub hA b x₀ hgk,
      inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
      cgIter_inner_g_g_eq_zero hA b x₀ (Nat.zero_lt_one), sub_zero, inv_mul_eq_div]
  | succ m =>
    have hgm : cgG A b x₀ m ≠ 0 := cgIter_g_ne_zero_of_le A b x₀ hgk (Nat.le_succ m)
    have hgk_eq : cgG A b x₀ (m + 1) =
        -cgD A b x₀ (m + 1) + cgBeta A b x₀ (m + 1) • cgD A b x₀ m := by
      rw [cgD_succ]
      abel
    rw [hgk_eq, map_add, map_neg, map_smul, inner_add_right, inner_neg_right, inner_smul_right,
      cgIter_apply_d_eq_inv_alpha_smul_sub hA b x₀ hgk,
      cgIter_apply_d_eq_inv_alpha_smul_sub hA b x₀ hgm,
      inner_smul_right, inner_smul_right, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq,
      cgIter_inner_g_g_eq_zero hA b x₀ (Nat.lt_succ_self (m + 1)),
      cgIter_inner_g_g_eq_zero hA b x₀ (Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self _))]
    ring

/-- Unconditional multiplicative form of the consecutive-gradient identity: for every `k : ℕ`,
`α_k * ⟪g_{k+1}, A g_k⟫_ℝ = -‖g_{k+1}‖ ^ 2`. -/
theorem cgIter_alpha_mul_inner_g_succ_A_g {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) (k : ℕ) :
    cgAlpha A b x₀ k * ⟪cgG A b x₀ (k + 1), A (cgG A b x₀ k)⟫_ℝ =
      -‖cgG A b x₀ (k + 1)‖ ^ 2 := by
  by_cases hgk : cgG A b x₀ k = 0
  · have hgsucc : cgG A b x₀ (k + 1) = 0 := cgG_eq_zero_of_le A b x₀ hgk (Nat.le_succ k)
    rw [hgk, hgsucc]
    simp
  · have hα : cgAlpha A b x₀ k ≠ 0 := (cgIter_alpha_pos hA b x₀ hgk).ne'
    rw [cgIter_inner_g_succ_A_g hA b x₀ hgk, mul_neg, mul_div_cancel₀ _ hα]

/-- Conjugacy of non-adjacent gradients in the linear conjugate gradient method: for an SPD
operator `A` and all `i < k`, `⟪g_{k+1}, A g_i⟫_ℝ = 0`. -/
theorem cgIter_inner_g_succ_A_g_eq_zero {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) {k i : ℕ} (hik : i < k) :
    ⟪cgG A b x₀ (k + 1), A (cgG A b x₀ i)⟫_ℝ = 0 := by
  by_cases hgi : cgG A b x₀ i = 0
  · simp [hgi]
  · cases i with
    | zero =>
      have hg0 : cgG A b x₀ 0 = -cgD A b x₀ 0 := by rw [cgD_zero, neg_neg]
      rw [hg0, map_neg, inner_neg_right, cgIter_apply_d_eq_inv_alpha_smul_sub hA b x₀ hgi,
        inner_smul_right, inner_sub_right,
        cgIter_inner_g_g_eq_zero hA b x₀ (Nat.succ_lt_succ hik),
        cgIter_inner_g_g_eq_zero hA b x₀ (Nat.lt_trans hik (Nat.lt_succ_self k))]
      ring
    | succ m =>
      have hgm : cgG A b x₀ m ≠ 0 := cgIter_g_ne_zero_of_le A b x₀ hgi (Nat.le_succ m)
      have hgi_eq : cgG A b x₀ (m + 1) =
          -cgD A b x₀ (m + 1) + cgBeta A b x₀ (m + 1) • cgD A b x₀ m := by
        rw [cgD_succ]
        abel
      rw [hgi_eq, map_add, map_neg, map_smul, inner_add_right, inner_neg_right, inner_smul_right,
        cgIter_apply_d_eq_inv_alpha_smul_sub hA b x₀ hgi,
        cgIter_apply_d_eq_inv_alpha_smul_sub hA b x₀ hgm,
        inner_smul_right, inner_smul_right, inner_sub_right, inner_sub_right,
        cgIter_inner_g_g_eq_zero hA b x₀ (Nat.succ_lt_succ hik),
        cgIter_inner_g_g_eq_zero hA b x₀ (Nat.lt_trans hik (Nat.lt_succ_self k)),
        cgIter_inner_g_g_eq_zero hA b x₀
          (Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_trans hik (Nat.lt_succ_self k)))]
      ring

/-- Shifted-index form of gradient conjugacy: `⟪g_k, A g_i⟫_ℝ = 0` whenever `i + 1 < k`. -/
theorem cgIter_inner_g_A_g_eq_zero_of_add_one_lt {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) {k i : ℕ} (hik : i + 1 < k) :
    ⟪cgG A b x₀ k, A (cgG A b x₀ i)⟫_ℝ = 0 := by
  cases k with
  | zero => exact (Nat.not_lt_zero _ hik).elim
  | succ m =>
    exact cgIter_inner_g_succ_A_g_eq_zero hA b x₀ (Nat.lt_of_succ_lt_succ hik)

/-- Combined gradient conjugacy theorem for the linear conjugate gradient method on a real
Hilbert space with SPD operator `A`. -/
theorem cgIter_gradient_conjugacy {A : E →L[ℝ] E} (hA : Optimization.IsSPD A) (b x₀ : E)
    {k : ℕ} (hgk : cgG A b x₀ k ≠ 0) :
    ⟪cgG A b x₀ (k + 1), A (cgG A b x₀ k)⟫_ℝ = -(‖cgG A b x₀ (k + 1)‖ ^ 2 / cgAlpha A b x₀ k) ∧
      ∀ i < k, ⟪cgG A b x₀ (k + 1), A (cgG A b x₀ i)⟫_ℝ = 0 :=
  ⟨cgIter_inner_g_succ_A_g hA b x₀ hgk,
    fun _ hik ↦ cgIter_inner_g_succ_A_g_eq_zero hA b x₀ hik⟩

end GradientConjugacy

section MatrixSpecialization

/-! ### Finite-dimensional Euclidean matrix specialization -/

/-- For a real symmetric positive definite matrix `A : Matrix (Fin n) (Fin n) ℝ`, the linear
conjugate gradient iterates satisfy both gradient conjugacy relations in standard Euclidean
dot-product form. -/
theorem cgIter_matrix_gradient_conjugacy {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (hgk : cgG A.toEuclideanLin.toContinuousLinearMap b x₀ k ≠ 0) :
    (WithLp.ofLp (cgG A.toEuclideanLin.toContinuousLinearMap b x₀ (k + 1)) ⬝ᵥ
        A *ᵥ WithLp.ofLp (cgG A.toEuclideanLin.toContinuousLinearMap b x₀ k) =
      -(‖cgG A.toEuclideanLin.toContinuousLinearMap b x₀ (k + 1)‖ ^ 2 /
        cgAlpha A.toEuclideanLin.toContinuousLinearMap b x₀ k)) ∧
      ∀ i < k,
        WithLp.ofLp (cgG A.toEuclideanLin.toContinuousLinearMap b x₀ (k + 1)) ⬝ᵥ
          A *ᵥ WithLp.ofLp (cgG A.toEuclideanLin.toContinuousLinearMap b x₀ i) = 0 := by
  have hSPD := Optimization.isSPD_toEuclideanCLM_of_posDef hA
  have hmain := cgIter_gradient_conjugacy hSPD b x₀ hgk
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [← inner_toEuclideanCLM_eq_dotProduct]
    exact hmain.1
  · rw [← inner_toEuclideanCLM_eq_dotProduct]
    exact hmain.2 i hi

end MatrixSpecialization

section Witness

/-! ### Concrete non-diagonal 3D SPD witness -/

/-- Non-diagonal `3 × 3` symmetric tridiagonal matrix `[[2, -1, 0], [-1, 2, -1], [0, -1, 2]]`. -/
private def witnessTridiag3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -1
    else 0

private theorem witnessTridiag3_posDef : witnessTridiag3.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessTridiag3]
  · have hval : star x ⬝ᵥ witnessTridiag3 *ᵥ x =
        (x 0) ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial,
        witnessTridiag3, Matrix.of_apply]
      norm_num
      ring
    rw [hval]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    rcases hne with h0 | h1 | h2
    · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 2)]
    · by_cases h0 : x 0 = 0
      · have hne01 : x 0 - x 1 ≠ 0 := by
          rw [h0, zero_sub]
          exact neg_ne_zero.mpr h1
        have : 0 < (x 0 - x 1) ^ 2 := sq_pos_of_ne_zero hne01
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - x 2), sq_nonneg (x 2)]
      · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 2)]
    · have : 0 < (x 2) ^ 2 := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2)]

/-- Concrete non-diagonal `3 × 3` SPD witness for gradient conjugacy: there exist a non-diagonal
symmetric positive definite matrix `A : Matrix (Fin 3) (Fin 3) ℝ` and vectors
`b, x₀ : EuclideanSpace ℝ (Fin 3)` such that linear CG takes strictly three steps (`g₀, g₁, g₂ ≠ 0`
and `g₃ = 0`), non-adjacent gradients are `A`-conjugate (`g₂ ⬝ᵥ A *ᵥ g₀ = 0`), and adjacent
gradients are strictly non-conjugate (`g₁ ⬝ᵥ A *ᵥ g₀ < 0`). -/
theorem exists_cgIter_gradient_conjugacy_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b x₀ : EuclideanSpace ℝ (Fin 3)),
      A.PosDef ∧ A 0 1 ≠ 0 ∧
      cgG A.toEuclideanLin.toContinuousLinearMap b x₀ 0 ≠ 0 ∧
      cgG A.toEuclideanLin.toContinuousLinearMap b x₀ 1 ≠ 0 ∧
      cgG A.toEuclideanLin.toContinuousLinearMap b x₀ 2 ≠ 0 ∧
      cgG A.toEuclideanLin.toContinuousLinearMap b x₀ 3 = 0 ∧
      WithLp.ofLp (cgG A.toEuclideanLin.toContinuousLinearMap b x₀ 2) ⬝ᵥ
        A *ᵥ WithLp.ofLp (cgG A.toEuclideanLin.toContinuousLinearMap b x₀ 0) = 0 ∧
      WithLp.ofLp (cgG A.toEuclideanLin.toContinuousLinearMap b x₀ 1) ⬝ᵥ
        A *ᵥ WithLp.ofLp (cgG A.toEuclideanLin.toContinuousLinearMap b x₀ 0) < 0 := by
  let A := witnessTridiag3
  let T := A.toEuclideanLin.toContinuousLinearMap
  let b : EuclideanSpace ℝ (Fin 3) :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i ↦ if i = 0 then -1 else 0
  let x₀ : EuclideanSpace ℝ (Fin 3) := 0
  have hA : A.PosDef := witnessTridiag3_posDef
  have hSPD : Optimization.IsSPD T := Optimization.isSPD_toEuclideanCLM_of_posDef hA
  have h01 : A 0 1 ≠ 0 := by
    simp [A, witnessTridiag3]
  have hT_apply : ∀ (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
      T v i = (A *ᵥ WithLp.ofLp v) i := by
    intro v i
    rfl
  -- Explicit coordinates of g₀ = (-1, 0, 0), d₀ = (1, 0, 0), α₀ = 1/2.
  have hg0_coord : ∀ i : Fin 3, cgG T b x₀ 0 i = if i = 0 then -1 else 0 := by
    intro i
    rw [cgG_zero]
    fin_cases i <;> simp [x₀, b]
  have hd0_coord : ∀ i : Fin 3, cgD T b x₀ 0 i = if i = 0 then 1 else 0 := by
    intro i
    rw [cgD_zero, PiLp.neg_apply, hg0_coord i]
    fin_cases i <;> norm_num
  have hTd0 : ∀ i : Fin 3, T (cgD T b x₀ 0) i =
      if i = 0 then 2 else if i = 1 then -1 else 0 := by
    intro i
    rw [hT_apply]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hd0_coord, A, witnessTridiag3,
      Matrix.of_apply]
    fin_cases i <;> norm_num
  have hα0 : cgAlpha T b x₀ 0 = 1 / 2 := by
    rw [cgAlpha_def, exactStep_def, inner_eq_dotProduct, inner_toEuclideanCLM_eq_dotProduct]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hg0_coord, hd0_coord, A,
      witnessTridiag3, Matrix.of_apply]
    norm_num
  -- Explicit coordinates of g₁ = (0, -1/2, 0), β₁ = 1/4, d₁ = (1/4, 1/2, 0), α₁ = 2/3.
  have hg1_coord : ∀ i : Fin 3, cgG T b x₀ 1 i = if i = 1 then -(1 / 2 : ℝ) else 0 := by
    intro i
    rw [cgG_succ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hg0_coord, hα0, hTd0]
    fin_cases i <;> norm_num
  have hβ1 : cgBeta T b x₀ 1 = 1 / 4 := by
    rw [cgBeta_succ, betaConj_def, inner_toEuclideanCLM_eq_dotProduct,
      inner_toEuclideanCLM_eq_dotProduct]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hg1_coord, hd0_coord, A,
      witnessTridiag3, Matrix.of_apply]
    norm_num
  have hd1_coord : ∀ i : Fin 3, cgD T b x₀ 1 i =
      if i = 0 then 1 / 4 else if i = 1 then 1 / 2 else 0 := by
    intro i
    rw [cgD_succ, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, hg1_coord, hβ1,
      hd0_coord]
    fin_cases i <;> norm_num
  have hTd1 : ∀ i : Fin 3, T (cgD T b x₀ 1) i =
      if i = 0 then 0 else if i = 1 then 3 / 4 else -(1 / 2) := by
    intro i
    rw [hT_apply]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hd1_coord, A, witnessTridiag3,
      Matrix.of_apply]
    fin_cases i <;> norm_num
  have hα1 : cgAlpha T b x₀ 1 = 2 / 3 := by
    rw [cgAlpha_def, exactStep_def, inner_eq_dotProduct, inner_toEuclideanCLM_eq_dotProduct]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hg1_coord, hd1_coord, A,
      witnessTridiag3, Matrix.of_apply]
    norm_num
  -- Explicit coordinates of g₂ = (0, 0, -1/3).
  have hg2_coord : ∀ i : Fin 3, cgG T b x₀ 2 i = if i = 2 then -(1 / 3 : ℝ) else 0 := by
    intro i
    rw [cgG_succ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hg1_coord, hα1, hTd1]
    fin_cases i <;> norm_num
  have hg0_ne : cgG T b x₀ 0 ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    rw [hg0_coord 0] at h0
    norm_num at h0
  have hg1_ne : cgG T b x₀ 1 ≠ 0 := by
    intro h
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    rw [hg1_coord 1] at h1
    norm_num at h1
  have hg2_ne : cgG T b x₀ 2 ≠ 0 := by
    intro h
    have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    rw [hg2_coord 2] at h2
    norm_num at h2
  have hg3_eq : cgG T b x₀ 3 = 0 := by
    have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
      simp [finrank_euclideanSpace]
    have hzero := cgIter_g_finrank_eq_zero hSPD b x₀
    rwa [hrank] at hzero
  have hconj20 :
      WithLp.ofLp (cgG T b x₀ 2) ⬝ᵥ A *ᵥ WithLp.ofLp (cgG T b x₀ 0) = 0 :=
    (cgIter_matrix_gradient_conjugacy hA b x₀ hg1_ne).2 0 Nat.zero_lt_one
  have hneg10 :
      WithLp.ofLp (cgG T b x₀ 1) ⬝ᵥ A *ᵥ WithLp.ofLp (cgG T b x₀ 0) < 0 := by
    rw [(cgIter_matrix_gradient_conjugacy hA b x₀ hg0_ne).1]
    have hnorm : 0 < ‖cgG T b x₀ 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg1_ne)
    have hαpos : 0 < cgAlpha T b x₀ 0 := cgIter_alpha_pos hSPD b x₀ hg0_ne
    have hdiv : 0 < ‖cgG T b x₀ 1‖ ^ 2 / cgAlpha T b x₀ 0 := div_pos hnorm hαpos
    linarith
  exact ⟨A, b, x₀, hA, h01, hg0_ne, hg1_ne, hg2_ne, hg3_eq, hconj20, hneg10⟩

end Witness

end Papers.arxiv_2308_00598
