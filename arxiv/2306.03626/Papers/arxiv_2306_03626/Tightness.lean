/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Szlendak, Elnur Gasanov, Peter
   Richtárik, "Understanding Progressive Training Through the Framework of Randomized Coordinate
   Descent", arXiv:2306.03626 (v1), https://arxiv.org/abs/2306.03626. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.MatrixSmoothness
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Tightness of Block-Diagonal Spectral Bounds

Formalizes Section C of Szlendak, Gasanov, and Richtárik (2023),
`arXiv:2306.03626v1`:

* **Proposition 1 (`\label{prop:reachable_upper_bound}`, `example_paper.tex:860–895`)**:
  tightness of Nesterov's two-block spectral upper bound `λ_max(M) ≤ λ_max(M₁) + λ_max(M₂)` via
  an explicit positive definite `2 × 2` block matrix `M` achieving
  `λ_max(M) ≥ λ_max(M₁) + λ_max(M₂) - ε`, together with concrete `2 × 2` and non-degenerate
  `4 × 4` block witnesses.

## Main declarations

* `Papers.arxiv_2306_03626.tightnessOffDiagBlock`,
  `Papers.arxiv_2306_03626.tightnessBlockMatrix`: explicit two-block coupling matrix `C` and
  block matrix `M = [[M₁, Cᵀ], [C, M₂]]`.
* `Papers.arxiv_2306_03626.prop_reachable_upper_bound_posDef`,
  `Papers.arxiv_2306_03626.prop_reachable_upper_bound_maxEigenvalue`: Proposition 1.
* `Papers.arxiv_2306_03626.prop_reachable_upper_bound_witness_2x2`,
  `Papers.arxiv_2306_03626.prop_reachable_upper_bound_witness_4x4`: concrete `2 × 2` and
  non-degenerate `4 × 4` block witnesses.

## Source correspondence

From `example_paper.tex` (`arXiv:2306.03626v1`):

* Proposition `\label{prop:reachable_upper_bound}` (L860–895):
  `tightnessOffDiagBlock`, `tightnessBlockMatrix`, `prop_reachable_upper_bound_posDef`,
  `prop_reachable_upper_bound_maxEigenvalue`, `prop_reachable_upper_bound_witness_2x2`,
  `prop_reachable_upper_bound_witness_4x4`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix

namespace Papers.arxiv_2306_03626

/-! ### Proposition 1: Tightness of the two-block spectral upper bound -/

section Tightness

/-- Off-diagonal coupling block `C = √(λ_max(M₁) (λ_max(M₂) - ε)) · v uᵀ` in Proposition 1. -/
def tightnessOffDiagBlock {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    {M₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {M₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) :
    Matrix (Fin d₂) (Fin d₁) ℝ :=
  Real.sqrt (hM₁.isHermitian.maxEigenvalue * (hM₂.isHermitian.maxEigenvalue - ε)) •
    Matrix.vecMulVec v.ofLp u.ofLp

/-- Defining formula for `tightnessOffDiagBlock`. -/
theorem tightnessOffDiagBlock_def {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    {M₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {M₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) :
    tightnessOffDiagBlock hM₁ hM₂ ε u v =
      Real.sqrt (hM₁.isHermitian.maxEigenvalue * (hM₂.isHermitian.maxEigenvalue - ε)) •
        Matrix.vecMulVec v.ofLp u.ofLp := by
  unfold tightnessOffDiagBlock; rfl

/-- Evaluation lemma for `tightnessOffDiagBlock`. -/
@[simp, grind =]
theorem tightnessOffDiagBlock_apply {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    {M₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {M₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) :
    tightnessOffDiagBlock hM₁ hM₂ ε u v =
      Real.sqrt (hM₁.isHermitian.maxEigenvalue * (hM₂.isHermitian.maxEigenvalue - ε)) •
        Matrix.vecMulVec v.ofLp u.ofLp := by
  unfold tightnessOffDiagBlock; rfl

/-- Two-block symmetric matrix `M = [[M₁, Cᵀ], [C, M₂]]` witnessing tightness of
`λ_max(M) ≤ λ_max(M₁) + λ_max(M₂)` in Proposition 1. -/
def tightnessBlockMatrix {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    {M₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {M₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) :
    Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ :=
  Matrix.fromBlocks M₁ (tightnessOffDiagBlock hM₁ hM₂ ε u v)ᵀ
    (tightnessOffDiagBlock hM₁ hM₂ ε u v) M₂

/-- Defining formula for `tightnessBlockMatrix`. -/
theorem tightnessBlockMatrix_def {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    {M₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {M₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) :
    tightnessBlockMatrix hM₁ hM₂ ε u v =
      Matrix.fromBlocks M₁ (tightnessOffDiagBlock hM₁ hM₂ ε u v)ᵀ
        (tightnessOffDiagBlock hM₁ hM₂ ε u v) M₂ := by
  unfold tightnessBlockMatrix; rfl

/-- Evaluation lemma for `tightnessBlockMatrix`. -/
@[simp, grind =]
theorem tightnessBlockMatrix_apply {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    {M₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {M₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) :
    tightnessBlockMatrix hM₁ hM₂ ε u v =
      Matrix.fromBlocks M₁ (tightnessOffDiagBlock hM₁ hM₂ ε u v)ᵀ
        (tightnessOffDiagBlock hM₁ hM₂ ε u v) M₂ := by
  unfold tightnessBlockMatrix; rfl

private lemma dotProduct_ofLp_self_eq_norm_sq {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    dotProduct u.ofLp u.ofLp = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma posDef_maxEigenvalue_pos {d : ℕ} [NeZero d] {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) {u : EuclideanSpace ℝ (Fin d)} (hu_norm : ‖u‖ = 1)
    (hu_eig : M *ᵥ u.ofLp = hM.isHermitian.maxEigenvalue • u.ofLp) :
    0 < hM.isHermitian.maxEigenvalue := by
  have hu_ne : u.ofLp ≠ 0 := by
    intro h0
    have hnorm0 : ‖u‖ = 0 := by
      rw [← sq_eq_zero_iff, ← dotProduct_ofLp_self_eq_norm_sq, h0, dotProduct_zero]
    linarith
  have hpos := hM.dotProduct_mulVec_pos hu_ne
  rw [star_trivial, hu_eig, dotProduct_smul, dotProduct_ofLp_self_eq_norm_sq, hu_norm,
    one_pow, smul_eq_mul, mul_one] at hpos
  exact hpos

private lemma tightnessBlockMatrix_isHermitian {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    {M₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {M₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) :
    (tightnessBlockMatrix hM₁ hM₂ ε u v).IsHermitian := by
  rw [tightnessBlockMatrix_def, IsHermitian, fromBlocks_conjTranspose]
  congr 1
  · exact hM₁.isHermitian.eq
  · exact hM₂.isHermitian.eq

private lemma dotProduct_tightnessBlockMatrix_quad {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    {M₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {M₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef)
    {ε : ℝ} (hε : ε < hM₂.isHermitian.maxEigenvalue)
    {u : EuclideanSpace ℝ (Fin d₁)} (hu_norm : ‖u‖ = 1)
    (hu_eig : M₁ *ᵥ u.ofLp = hM₁.isHermitian.maxEigenvalue • u.ofLp)
    {v : EuclideanSpace ℝ (Fin d₂)} (hv_norm : ‖v‖ = 1)
    (hv_eig : M₂ *ᵥ v.ofLp = hM₂.isHermitian.maxEigenvalue • v.ofLp)
    (x : Fin d₁ → ℝ) (y : Fin d₂ → ℝ) :
    let α := dotProduct u.ofLp x
    let β := dotProduct v.ofLp y
    let xOrth := x - α • u.ofLp
    let yOrth := y - β • v.ofLp
    let lam₁ := hM₁.isHermitian.maxEigenvalue
    let lam₂ := hM₂.isHermitian.maxEigenvalue
    dotProduct (Sum.elim x y) (tightnessBlockMatrix hM₁ hM₂ ε u v *ᵥ Sum.elim x y) =
      (α * Real.sqrt lam₁ + β * Real.sqrt (lam₂ - ε)) ^ 2 + ε * β ^ 2 +
        dotProduct xOrth (M₁ *ᵥ xOrth) + dotProduct yOrth (M₂ *ᵥ yOrth) := by
  intro α β xOrth yOrth lam₁ lam₂
  have hlam₁ : 0 < lam₁ := posDef_maxEigenvalue_pos hM₁ hu_norm hu_eig
  have hu_dot : dotProduct u.ofLp u.ofLp = 1 := by
    rw [dotProduct_ofLp_self_eq_norm_sq, hu_norm, one_pow]
  have hv_dot : dotProduct v.ofLp v.ofLp = 1 := by
    rw [dotProduct_ofLp_self_eq_norm_sq, hv_norm, one_pow]
  have hx_orth : dotProduct u.ofLp xOrth = 0 := by
    simp only [xOrth, dotProduct_sub, dotProduct_smul, hu_dot, smul_eq_mul, mul_one, sub_self, α]
  have hy_orth : dotProduct v.ofLp yOrth = 0 := by
    simp only [yOrth, dotProduct_sub, dotProduct_smul, hv_dot, smul_eq_mul, mul_one, sub_self, β]
  have hM₁_symm : M₁ᵀ = M₁ := by simpa using hM₁.isHermitian.eq
  have hM₂_symm : M₂ᵀ = M₂ := by simpa using hM₂.isHermitian.eq
  have hx_quad : dotProduct x (M₁ *ᵥ x) = α ^ 2 * lam₁ + dotProduct xOrth (M₁ *ᵥ xOrth) := by
    have hx_eq : x = α • u.ofLp + xOrth := by simp [xOrth]
    have h1 : dotProduct xOrth (M₁ *ᵥ u.ofLp) = 0 := by
      rw [hu_eig, dotProduct_smul, dotProduct_comm, hx_orth, smul_zero]
    have h2 : dotProduct u.ofLp (M₁ *ᵥ xOrth) = 0 := by
      rw [dotProduct_mulVec, ← hM₁_symm, vecMul_transpose, dotProduct_comm, h1]
    calc dotProduct x (M₁ *ᵥ x)
        = dotProduct (α • u.ofLp + xOrth) (M₁ *ᵥ (α • u.ofLp + xOrth)) := by rw [← hx_eq]
      _ = α * (α * dotProduct u.ofLp (M₁ *ᵥ u.ofLp)) + α * dotProduct u.ofLp (M₁ *ᵥ xOrth) +
            α * dotProduct xOrth (M₁ *ᵥ u.ofLp) + dotProduct xOrth (M₁ *ᵥ xOrth) := by
          simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
            dotProduct_smul, smul_eq_mul]
          ring
      _ = α ^ 2 * lam₁ + dotProduct xOrth (M₁ *ᵥ xOrth) := by
          rw [h1, h2, hu_eig, dotProduct_smul, hu_dot]
          simp [smul_eq_mul]
          ring
  have hy_quad : dotProduct y (M₂ *ᵥ y) = β ^ 2 * lam₂ + dotProduct yOrth (M₂ *ᵥ yOrth) := by
    have hy_eq : y = β • v.ofLp + yOrth := by simp [yOrth]
    have h1 : dotProduct yOrth (M₂ *ᵥ v.ofLp) = 0 := by
      rw [hv_eig, dotProduct_smul, dotProduct_comm, hy_orth, smul_zero]
    have h2 : dotProduct v.ofLp (M₂ *ᵥ yOrth) = 0 := by
      rw [dotProduct_mulVec, ← hM₂_symm, vecMul_transpose, dotProduct_comm, h1]
    calc dotProduct y (M₂ *ᵥ y)
        = dotProduct (β • v.ofLp + yOrth) (M₂ *ᵥ (β • v.ofLp + yOrth)) := by rw [← hy_eq]
      _ = β * (β * dotProduct v.ofLp (M₂ *ᵥ v.ofLp)) + β * dotProduct v.ofLp (M₂ *ᵥ yOrth) +
            β * dotProduct yOrth (M₂ *ᵥ v.ofLp) + dotProduct yOrth (M₂ *ᵥ yOrth) := by
          simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
            dotProduct_smul, smul_eq_mul]
          ring
      _ = β ^ 2 * lam₂ + dotProduct yOrth (M₂ *ᵥ yOrth) := by
          rw [h1, h2, hv_eig, dotProduct_smul, hv_dot]
          simp [smul_eq_mul]
          ring
  set a := Real.sqrt (lam₁ * (lam₂ - ε))
  set C := tightnessOffDiagBlock hM₁ hM₂ ε u v
  have hCx : C *ᵥ x = (a * α) • v.ofLp := by
    ext j
    simp only [C, tightnessOffDiagBlock_apply, a, lam₁, lam₂, α, mulVec, vecMulVec,
      Matrix.smul_apply, Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hyCx : dotProduct y (C *ᵥ x) = a * α * β := by
    rw [hCx, dotProduct_smul, dotProduct_comm, smul_eq_mul]
  have hxCy : dotProduct x (Cᵀ *ᵥ y) = a * α * β := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, hyCx]
  have hblock : dotProduct (Sum.elim x y) (tightnessBlockMatrix hM₁ hM₂ ε u v *ᵥ Sum.elim x y) =
      dotProduct x (M₁ *ᵥ x) + dotProduct x (Cᵀ *ᵥ y) +
        dotProduct y (C *ᵥ x) + dotProduct y (M₂ *ᵥ y) := by
    rw [tightnessBlockMatrix_def, fromBlocks_mulVec]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  have ha_split : a = Real.sqrt lam₁ * Real.sqrt (lam₂ - ε) :=
    Real.sqrt_mul hlam₁.le (lam₂ - ε)
  have hlam₁_sq : Real.sqrt lam₁ ^ 2 = lam₁ := Real.sq_sqrt hlam₁.le
  have hlam₂_sq : Real.sqrt (lam₂ - ε) ^ 2 = lam₂ - ε := Real.sq_sqrt (sub_pos.2 hε).le
  rw [hblock, hx_quad, hy_quad, hxCy, hyCx, ha_split]
  calc α ^ 2 * lam₁ + dotProduct xOrth (M₁ *ᵥ xOrth) +
        Real.sqrt lam₁ * Real.sqrt (lam₂ - ε) * α * β +
        Real.sqrt lam₁ * Real.sqrt (lam₂ - ε) * α * β +
        (β ^ 2 * lam₂ + dotProduct yOrth (M₂ *ᵥ yOrth))
      = α ^ 2 * (Real.sqrt lam₁ ^ 2) + 2 * (α * Real.sqrt lam₁) * (β * Real.sqrt (lam₂ - ε)) +
          β ^ 2 * (Real.sqrt (lam₂ - ε) ^ 2) + ε * β ^ 2 +
          dotProduct xOrth (M₁ *ᵥ xOrth) + dotProduct yOrth (M₂ *ᵥ yOrth) := by
        rw [hlam₁_sq, hlam₂_sq]
        ring
    _ = (α * Real.sqrt lam₁ + β * Real.sqrt (lam₂ - ε)) ^ 2 + ε * β ^ 2 +
          dotProduct xOrth (M₁ *ᵥ xOrth) + dotProduct yOrth (M₂ *ᵥ yOrth) := by ring

/-- **Proposition 1, Part 1 (`\label{prop:reachable_upper_bound}`, `example_paper.tex:860–895`)**:
for any positive definite `M₁, M₂`, `0 < ε < λ_max(M₂)`, and top unit eigenvectors `u, v`, the
coupled block matrix `M = [[M₁, Cᵀ], [C, M₂]]` is positive definite. -/
theorem prop_reachable_upper_bound_posDef {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    {M₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {M₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < hM₂.isHermitian.maxEigenvalue)
    {u : EuclideanSpace ℝ (Fin d₁)} (hu_norm : ‖u‖ = 1)
    (hu_eig : M₁ *ᵥ u.ofLp = hM₁.isHermitian.maxEigenvalue • u.ofLp)
    {v : EuclideanSpace ℝ (Fin d₂)} (hv_norm : ‖v‖ = 1)
    (hv_eig : M₂ *ᵥ v.ofLp = hM₂.isHermitian.maxEigenvalue • v.ofLp) :
    (tightnessBlockMatrix hM₁ hM₂ ε u v).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨tightnessBlockMatrix_isHermitian hM₁ hM₂ ε u v, fun z hz ↦ ?_⟩
  rw [star_trivial]
  set x : Fin d₁ → ℝ := z ∘ Sum.inl
  set y : Fin d₂ → ℝ := z ∘ Sum.inr
  have hz_eq : z = Sum.elim x y := by
    ext i
    cases i <;> rfl
  rw [hz_eq, dotProduct_tightnessBlockMatrix_quad hM₁ hM₂ hε hu_norm hu_eig hv_norm hv_eig x y]
  set α := dotProduct u.ofLp x
  set β := dotProduct v.ofLp y
  set xOrth := x - α • u.ofLp
  set yOrth := y - β • v.ofLp
  set lam₁ := hM₁.isHermitian.maxEigenvalue
  set lam₂ := hM₂.isHermitian.maxEigenvalue
  have hlam₁ : 0 < lam₁ := posDef_maxEigenvalue_pos hM₁ hu_norm hu_eig
  have h1 : 0 ≤ (α * Real.sqrt lam₁ + β * Real.sqrt (lam₂ - ε)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ε * β ^ 2 := mul_nonneg hε0.le (sq_nonneg β)
  have h3 : 0 ≤ dotProduct xOrth (M₁ *ᵥ xOrth) := hM₁.posSemidef.dotProduct_mulVec_nonneg xOrth
  have h4 : 0 ≤ dotProduct yOrth (M₂ *ᵥ yOrth) := hM₂.posSemidef.dotProduct_mulVec_nonneg yOrth
  by_contra! hle
  have h3_zero : dotProduct xOrth (M₁ *ᵥ xOrth) = 0 := by linarith
  have h4_zero : dotProduct yOrth (M₂ *ᵥ yOrth) = 0 := by linarith
  have h2_zero : ε * β ^ 2 = 0 := by linarith
  have h1_zero : (α * Real.sqrt lam₁ + β * Real.sqrt (lam₂ - ε)) ^ 2 = 0 := by linarith
  have hxOrth_zero : xOrth = 0 := by
    by_contra hxOrth_ne
    have := hM₁.dotProduct_mulVec_pos hxOrth_ne
    rw [star_trivial, h3_zero] at this
    exact lt_irrefl 0 this
  have hyOrth_zero : yOrth = 0 := by
    by_contra hyOrth_ne
    have := hM₂.dotProduct_mulVec_pos hyOrth_ne
    rw [star_trivial, h4_zero] at this
    exact lt_irrefl 0 this
  have hβ_zero : β = 0 := by
    have hsq : β ^ 2 = 0 := (mul_eq_zero.mp h2_zero).resolve_left hε0.ne'
    exact sq_eq_zero_iff.1 hsq
  have hα_zero : α = 0 := by
    rw [hβ_zero, zero_mul, add_zero, sq_eq_zero_iff, mul_eq_zero] at h1_zero
    exact h1_zero.resolve_right (Real.sqrt_ne_zero'.2 hlam₁)
  have hx_zero : x = 0 := by
    have : x - α • u.ofLp = 0 := hxOrth_zero
    rw [hα_zero, zero_smul, sub_zero] at this
    exact this
  have hy_zero : y = 0 := by
    have : y - β • v.ofLp = 0 := hyOrth_zero
    rw [hβ_zero, zero_smul, sub_zero] at this
    exact this
  apply hz
  rw [hz_eq, hx_zero, hy_zero]
  ext i
  cases i <;> rfl

/-- **Proposition 1, Part 2 (`\label{prop:reachable_upper_bound}`, `example_paper.tex:860–895`)**:
the maximum eigenvalue of the coupled block matrix `M = [[M₁, Cᵀ], [C, M₂]]` satisfies
`λ_max(M) ≥ λ_max(M₁) + λ_max(M₂) - ε`. -/
theorem prop_reachable_upper_bound_maxEigenvalue {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    {M₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {M₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < hM₂.isHermitian.maxEigenvalue)
    {u : EuclideanSpace ℝ (Fin d₁)} (hu_norm : ‖u‖ = 1)
    (hu_eig : M₁ *ᵥ u.ofLp = hM₁.isHermitian.maxEigenvalue • u.ofLp)
    {v : EuclideanSpace ℝ (Fin d₂)} (hv_norm : ‖v‖ = 1)
    (hv_eig : M₂ *ᵥ v.ofLp = hM₂.isHermitian.maxEigenvalue • v.ofLp) :
    hM₁.isHermitian.maxEigenvalue + hM₂.isHermitian.maxEigenvalue - ε ≤
      (prop_reachable_upper_bound_posDef hM₁ hM₂ hε0 hε hu_norm hu_eig hv_norm hv_eig
        ).isHermitian.maxEigenvalue := by
  set lam₁ := hM₁.isHermitian.maxEigenvalue
  set lam₂ := hM₂.isHermitian.maxEigenvalue
  have hlam₁ : 0 < lam₁ := posDef_maxEigenvalue_pos hM₁ hu_norm hu_eig
  set S := lam₁ + lam₂ - ε
  have hS : 0 < S := by linarith
  set x₀ := Real.sqrt (lam₁ / S)
  set y₀ := Real.sqrt ((lam₂ - ε) / S)
  set x : Fin d₁ → ℝ := x₀ • u.ofLp
  set y : Fin d₂ → ℝ := y₀ • v.ofLp
  set w : Fin d₁ ⊕ Fin d₂ → ℝ := Sum.elim x y
  have hu_dot : dotProduct u.ofLp u.ofLp = 1 := by
    rw [dotProduct_ofLp_self_eq_norm_sq, hu_norm, one_pow]
  have hv_dot : dotProduct v.ofLp v.ofLp = 1 := by
    rw [dotProduct_ofLp_self_eq_norm_sq, hv_norm, one_pow]
  have hx₀_sq : x₀ ^ 2 = lam₁ / S := Real.sq_sqrt (div_nonneg hlam₁.le hS.le)
  have hy₀_sq : y₀ ^ 2 = (lam₂ - ε) / S := Real.sq_sqrt (div_nonneg (sub_pos.2 hε).le hS.le)
  have hw_dot : dotProduct w w = 1 := by
    have h1 : dotProduct w w = dotProduct x x + dotProduct y y := by
      simp only [w, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [h1]
    simp only [x, y, smul_dotProduct, dotProduct_smul, hu_dot, hv_dot, smul_eq_mul, mul_one]
    rw [← sq, ← sq, hx₀_sq, hy₀_sq]
    field_simp [hS.ne']
    ring
  have hα : dotProduct u.ofLp x = x₀ := by
    simp only [x, dotProduct_smul, hu_dot, smul_eq_mul, mul_one]
  have hβ : dotProduct v.ofLp y = y₀ := by
    simp only [y, dotProduct_smul, hv_dot, smul_eq_mul, mul_one]
  have hquad := dotProduct_tightnessBlockMatrix_quad hM₁ hM₂ hε hu_norm hu_eig hv_norm hv_eig x y
  dsimp only at hquad
  rw [hα, hβ] at hquad
  have hx0' : x - x₀ • u.ofLp = 0 := by simp [x]
  have hy0' : y - y₀ • v.ofLp = 0 := by simp [y]
  simp only [hx0', hy0', mulVec_zero, dotProduct_zero, add_zero] at hquad
  have hprod1 : x₀ * Real.sqrt lam₁ = lam₁ / Real.sqrt S := by
    rw [show x₀ = Real.sqrt (lam₁ / S) from rfl, Real.sqrt_div hlam₁.le,
      div_mul_eq_mul_div, ← sq, Real.sq_sqrt hlam₁.le]
  have hprod2 : y₀ * Real.sqrt (lam₂ - ε) = (lam₂ - ε) / Real.sqrt S := by
    rw [show y₀ = Real.sqrt ((lam₂ - ε) / S) from rfl, Real.sqrt_div (sub_pos.2 hε).le,
      div_mul_eq_mul_div, ← sq, Real.sq_sqrt (sub_pos.2 hε).le]
  have hsq_term : (x₀ * Real.sqrt lam₁ + y₀ * Real.sqrt (lam₂ - ε)) ^ 2 = S := by
    rw [hprod1, hprod2, ← add_div, div_pow, Real.sq_sqrt hS.le]
    have hnum : lam₁ + (lam₂ - ε) = S := by simp only [S]; ring
    rw [hnum, sq, mul_div_cancel_right₀ _ hS.ne']
  have hray := (prop_reachable_upper_bound_posDef hM₁ hM₂ hε0 hε hu_norm hu_eig hv_norm hv_eig
    ).isHermitian.dotProduct_le_maxEigenvalue_mul w
  rw [hw_dot, mul_one] at hray
  have hεy : 0 ≤ ε * y₀ ^ 2 := mul_nonneg hε0.le (sq_nonneg y₀)
  linarith

private lemma posDef_oneByOne_of_pos {c : ℝ} (hc : 0 < c) : (!![c]).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp
  · rw [star_trivial]
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i
      exact h0
    have hcalc : dotProduct x (!![c] *ᵥ x) = c * (x 0) ^ 2 := by
      simp [dotProduct, mulVec, sq]
      ring
    rw [hcalc]
    exact mul_pos hc (sq_pos_of_ne_zero hx0)

private lemma maxEigenvalue_le_of_quad_le {d : ℕ} [NeZero d] {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) {c : ℝ}
    (hbound : ∀ w : Fin d → ℝ, dotProduct w w = 1 → dotProduct w (M *ᵥ w) ≤ c) :
    hM.isHermitian.maxEigenvalue ≤ c := by
  obtain ⟨r, hr⟩ := hM.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  set w : Fin d → ℝ := ⇑(hM.isHermitian.eigenvectorBasis r)
  have hw_eig : M *ᵥ w = hM.isHermitian.maxEigenvalue • w := by
    rw [← hr]
    exact hM.isHermitian.mulVec_eigenvectorBasis r
  have hw_norm : dotProduct w w = 1 := by
    have h1 := hM.isHermitian.eigenvectorBasis.norm_eq_one r
    have h2 : dotProduct w w = ‖hM.isHermitian.eigenvectorBasis r‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [w, dotProduct, Real.norm_eq_abs, sq]
    rw [h2, h1, one_pow]
  have heval : dotProduct w (M *ᵥ w) = hM.isHermitian.maxEigenvalue := by
    rw [hw_eig, dotProduct_smul, hw_norm, smul_eq_mul, mul_one]
  linarith [hbound w hw_norm]

private lemma maxEigenvalue_oneByOne_of_pos {c : ℝ}
    (hM : (!![c]).PosDef) : hM.isHermitian.maxEigenvalue = c := by
  have h_ge : c ≤ hM.isHermitian.maxEigenvalue := by
    have hray := hM.isHermitian.dotProduct_le_maxEigenvalue_mul ![1]
    simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.cons_val_zero, mul_one,
      one_mul] at hray
    exact hray
  have h_le : hM.isHermitian.maxEigenvalue ≤ c :=
    maxEigenvalue_le_of_quad_le hM fun w hw ↦ by
      have hcalc : dotProduct w (!![c] *ᵥ w) = c * dotProduct w w := by
        simp [dotProduct, mulVec]
        ring
      rw [hcalc, hw, mul_one]
  linarith

/-- Concrete `2 × 2` witness for Proposition 1 with `M₁ = !![2]`, `M₂ = !![3]`, `ε = 1`, and
`u = v = ![1]`, yielding a positive definite `2 × 2` matrix with `λ_max(M) ≥ 4`. -/
theorem prop_reachable_upper_bound_witness_2x2 :
    let M₁ : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let M₂ : Matrix (Fin 1) (Fin 1) ℝ := !![3]
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    ∃ (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef),
      ∃ hM : (tightnessBlockMatrix hM₁ hM₂ 1 u v).PosDef,
        4 ≤ hM.isHermitian.maxEigenvalue := by
  intro M₁ M₂ u v
  have hM₁ : M₁.PosDef := posDef_oneByOne_of_pos (by norm_num)
  have hM₂ : M₂.PosDef := posDef_oneByOne_of_pos (by norm_num)
  have hmax₁ : hM₁.isHermitian.maxEigenvalue = 2 := maxEigenvalue_oneByOne_of_pos hM₁
  have hmax₂ : hM₂.isHermitian.maxEigenvalue = 3 := maxEigenvalue_oneByOne_of_pos hM₂
  have hu_norm : ‖u‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [u]
  have hv_norm : ‖v‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v]
  have hu_eig : M₁ *ᵥ u.ofLp = hM₁.isHermitian.maxEigenvalue • u.ofLp := by
    rw [hmax₁]; ext i; fin_cases i; simp [M₁, u, mulVec]
  have hv_eig : M₂ *ᵥ v.ofLp = hM₂.isHermitian.maxEigenvalue • v.ofLp := by
    rw [hmax₂]; ext i; fin_cases i; simp [M₂, v, mulVec]
  have hε0 : (0 : ℝ) < 1 := zero_lt_one
  have hε : (1 : ℝ) < hM₂.isHermitian.maxEigenvalue := by linarith
  refine ⟨hM₁, hM₂,
    prop_reachable_upper_bound_posDef hM₁ hM₂ hε0 hε hu_norm hu_eig hv_norm hv_eig, ?_⟩
  have hbound :=
    prop_reachable_upper_bound_maxEigenvalue hM₁ hM₂ hε0 hε hu_norm hu_eig hv_norm hv_eig
  linarith

private lemma posDef_diagonal_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![a, b]).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [star_trivial]
    have hcalc : dotProduct x (Matrix.diagonal ![a, b] *ᵥ x) = a * (x 0) ^ 2 + b * (x 1) ^ 2 := by
      simp [dotProduct, mulVec_diagonal, Fin.sum_univ_two, sq]
      ring
    rw [hcalc]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := by
        intro h1
        apply hx
        ext i
        fin_cases i
        · exact hx0
        · exact h1
      have hpos : 0 < b * (x 1) ^ 2 := mul_pos hb (sq_pos_of_ne_zero hx1)
      nlinarith [sq_nonneg (x 0)]
    · have hpos : 0 < a * (x 0) ^ 2 := mul_pos ha (sq_pos_of_ne_zero hx0)
      nlinarith [sq_nonneg (x 1)]

private lemma maxEigenvalue_diagonal_two {a b : ℝ} (hab : b ≤ a)
    (hM : (Matrix.diagonal ![a, b]).PosDef) : hM.isHermitian.maxEigenvalue = a := by
  have h_ge : a ≤ hM.isHermitian.maxEigenvalue := by
    simpa [dotProduct, mulVec_diagonal, Fin.sum_univ_two] using
      hM.isHermitian.dotProduct_le_maxEigenvalue_mul ![1, 0]
  have h_le : hM.isHermitian.maxEigenvalue ≤ a :=
    maxEigenvalue_le_of_quad_le hM fun w hw ↦ by
      have hsum : (w 0) ^ 2 + (w 1) ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two, sq] using hw
      have hcalc : dotProduct w (Matrix.diagonal ![a, b] *ᵥ w) =
          a * (w 0) ^ 2 + b * (w 1) ^ 2 := by
        simp [dotProduct, mulVec_diagonal, Fin.sum_univ_two, sq]
        ring
      have hterm : b * (w 1) ^ 2 ≤ a * (w 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hab (sq_nonneg (w 1))
      linarith [show a * (w 0) ^ 2 + a * (w 1) ^ 2 = a by
        calc a * (w 0) ^ 2 + a * (w 1) ^ 2 = a * ((w 0) ^ 2 + (w 1) ^ 2) := by ring
          _ = a := by rw [hsum, mul_one]]
  linarith

/-- Non-degenerate `4 × 4` block witness for Proposition 1 with `2 × 2` diagonal blocks
`M₁ = diag(2, 1)`, `M₂ = diag(3, 1)`, `ε = 1`, and top unit eigenvectors `u = v = (1, 0)`,
yielding a positive definite `4 × 4` matrix with `λ_max(M) ≥ 4`. -/
theorem prop_reachable_upper_bound_witness_4x4 :
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    ∃ (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef),
      ∃ hM : (tightnessBlockMatrix hM₁ hM₂ 1 u v).PosDef,
        4 ≤ hM.isHermitian.maxEigenvalue := by
  intro M₁ M₂ u v
  have hM₁ : M₁.PosDef := posDef_diagonal_two (by norm_num) (by norm_num)
  have hM₂ : M₂.PosDef := posDef_diagonal_two (by norm_num) (by norm_num)
  have hmax₁ : hM₁.isHermitian.maxEigenvalue = 2 := maxEigenvalue_diagonal_two (by norm_num) hM₁
  have hmax₂ : hM₂.isHermitian.maxEigenvalue = 3 := maxEigenvalue_diagonal_two (by norm_num) hM₂
  have hu_norm : ‖u‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [u, Fin.sum_univ_two]
  have hv_norm : ‖v‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v, Fin.sum_univ_two]
  have hu_eig : M₁ *ᵥ u.ofLp = hM₁.isHermitian.maxEigenvalue • u.ofLp := by
    rw [hmax₁]; ext i; fin_cases i <;> simp [M₁, u, mulVec_diagonal]
  have hv_eig : M₂ *ᵥ v.ofLp = hM₂.isHermitian.maxEigenvalue • v.ofLp := by
    rw [hmax₂]; ext i; fin_cases i <;> simp [M₂, v, mulVec_diagonal]
  have hε0 : (0 : ℝ) < 1 := zero_lt_one
  have hε : (1 : ℝ) < hM₂.isHermitian.maxEigenvalue := by linarith
  refine ⟨hM₁, hM₂,
    prop_reachable_upper_bound_posDef hM₁ hM₂ hε0 hε hu_norm hu_eig hv_norm hv_eig, ?_⟩
  have hbound :=
    prop_reachable_upper_bound_maxEigenvalue hM₁ hM₂ hε0 hε hu_norm hu_eig hv_norm hv_eig
  linarith

end Tightness

end Papers.arxiv_2306_03626
