/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinbing Chen, Dmitry E. Pelinovsky, "Bright
   and dark breathers of the Benjamin-Ono equation on the traveling periodic background",
   arXiv:2312.10268 (v1), https://arxiv.org/abs/2312.10268v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10268.MultiBreatherSylvester

/-!
# Lyapunov Coercivity, Half-Plane Zero-Freeness, and Resolvent Bounds for Multi-Breathers

This module establishes the closed half-plane zero-freeness of the Theorem 1 multi-breather
determinants $f(z, t) = \det F(z, t)$ ($\mathrm{Im}\, z \le 0$) and
$f'(z, t) = \det F'(z, t)$ ($\mathrm{Im}\, z \ge 0$), invertibility of the unscaled matrices
$M(z, t)$ and $M'(z, t)$, and uniform $O((1 + \mathrm{Im}\, z)^{-1})$ bounds on the inverses of
the Schur complement $S'(z, t)$ and unscaled matrix $M'(z, t)$ from Jinbing Chen and Dmitry E.
Pelinovsky, *Bright and dark breathers of the Benjamin–Ono equation on the traveling periodic
background* (`arXiv:2312.10268v1`), under standard Lean axioms. Holomorphic logarithmic
derivatives and global boundedness of $u(x, t)$ live in
`Papers.arxiv_2312_10268.MultiBreatherLogDeriv`.

## Main declarations

- `Papers.arxiv_2312_10268.lyapScale`, `Papers.arxiv_2312_10268.lyapVec`,
  `Papers.arxiv_2312_10268.schurSimilarMat`: diagonal similarity transform $\tilde{S}$ of the
  Schur complement $S' = \mathrm{schurComplementZero}(M')$.
- `Papers.arxiv_2312_10268.schurSimilarMat_add_conjTranspose_apply` and
  `Papers.arxiv_2312_10268.schurSimilarMat_quadForm_ge`: exact Hermitian Lyapunov identity and
  quadratic-form coercivity on $\mathrm{Im}\, z \ge 0$.
- `Papers.arxiv_2312_10268.multiBreatherF'C_ne_zero_of_im_ge`,
  `Papers.arxiv_2312_10268.multiBreatherFC_ne_zero_of_im_le`,
  `Papers.arxiv_2312_10268.multiBreatherF_ne_zero`,
  `Papers.arxiv_2312_10268.multiBreatherF'_ne_zero`,
  `Papers.arxiv_2312_10268.isUnit_multiBreatherUnscaledMatM'C`,
  `Papers.arxiv_2312_10268.isUnit_multiBreatherUnscaledMatMC`: zero-freeness and invertibility on
  the closed half-planes and on $\mathbb{R} \times \mathbb{R}$.
- `Papers.arxiv_2312_10268.norm_schurComplementZero_m'C_inv_apply_le`,
  `Papers.arxiv_2312_10268.norm_m'C_inv_apply_le`,
  `Papers.arxiv_2312_10268.norm_m'C_inv_offZeroZero_le`: uniform decay bounds for $(S')^{-1}$
  and $(M')^{-1}$.

## Source correspondence

- `BObreathersRev.tex`, lines 157–187 (Theorem 1) and
  lines 507–517 (real-axis zero-freeness and boundedness of $u(x, t)$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology Complex Real Matrix
open scoped ComplexConjugate

/-! ### 1. Diagonal Similarity and Exact Hermitian Lyapunov Identity -/

/-- Positive diagonal similarity weight `ρ_j = sqrt(- (k + c₀ - c_j) / (k + c_j - c₀))`. -/
@[expose] noncomputable def lyapScale {N : ℕ} (k φ : ℝ) (c : Fin N → ℝ) (j : Fin N) : ℝ :=
  Real.sqrt (-((k + c0 k φ - c j) / (k + c j - c0 k φ)))

/-- Definitional unfolding of `lyapScale`. -/
theorem lyapScale_def {N : ℕ} (k φ : ℝ) (c : Fin N → ℝ) (j : Fin N) :
    lyapScale k φ c j = Real.sqrt (-((k + c0 k φ - c j) / (k + c j - c0 k φ))) := rfl

/-- Rank-one Lyapunov coupling vector `u_j = 2 / (lyapScale k φ c j * (k + c_j - c₀))`. -/
@[expose] noncomputable def lyapVec {N : ℕ} (k φ : ℝ) (c : Fin N → ℝ) (j : Fin N) : ℝ :=
  2 / (lyapScale k φ c j * (k + c j - c0 k φ))

/-- Definitional unfolding of `lyapVec`. -/
theorem lyapVec_def {N : ℕ} (k φ : ℝ) (c : Fin N → ℝ) (j : Fin N) :
    lyapVec k φ c j = 2 / (lyapScale k φ c j * (k + c j - c0 k φ)) := rfl

/-- Diagonally similar Schur complement `S̃ = D⁻¹ * S' * D` with `D = diag(lyapScale k φ c)`. -/
@[expose] noncomputable def schurSimilarMat {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (z : ℂ) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun j ↦ ((lyapScale k φ c j)⁻¹ : ℂ)) *
    schurComplementZero (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t) *
    Matrix.diagonal (fun j ↦ (lyapScale k φ c j : ℂ))

/-- Definitional unfolding of `schurSimilarMat`. -/
theorem schurSimilarMat_def {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ) (z : ℂ) (t : ℝ) :
    schurSimilarMat k φ ξ₀ c x₀ z t =
      Matrix.diagonal (fun j ↦ ((lyapScale k φ c j)⁻¹ : ℂ)) *
        schurComplementZero (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t) *
        Matrix.diagonal (fun j ↦ (lyapScale k φ c j : ℂ)) := rfl

private lemma lyapScale_radicand_pos {N : ℕ} {k φ : ℝ} {c : Fin N → ℝ}
    (hk : 0 < k) (hc_gap : ∀ j, k < |c j - c0 k φ|) (j : Fin N) :
    0 < -((k + c0 k φ - c j) / (k + c j - c0 k φ)) := by
  have hb_ne := k_add_c_sub_c0_ne_zero hk hc_gap j
  have hid : -((k + c0 k φ - c j) / (k + c j - c0 k φ)) =
      ((c0 k φ - c j) ^ 2 - k ^ 2) / (k + c j - c0 k φ) ^ 2 := by field_simp [hb_ne]; ring
  rw [hid]; exact div_pos (gap_sq_pos hk hc_gap j) (sq_pos_of_ne_zero hb_ne)

/-- Strict positivity of `lyapScale k φ c j` for admissible speeds. -/
theorem lyapScale_pos {N : ℕ} {k φ : ℝ} {c : Fin N → ℝ}
    (hk : 0 < k) (hc_gap : ∀ j, k < |c j - c0 k φ|) (j : Fin N) : 0 < lyapScale k φ c j := by
  rw [lyapScale_def]; exact Real.sqrt_pos.mpr (lyapScale_radicand_pos hk hc_gap j)

/-- Exact square `(lyapScale k φ c j)^2 = -(k + c₀ - c_j) / (k + c_j - c₀)`. -/
theorem lyapScale_sq {N : ℕ} {k φ : ℝ} {c : Fin N → ℝ}
    (hk : 0 < k) (hc_gap : ∀ j, k < |c j - c0 k φ|) (j : Fin N) :
    lyapScale k φ c j ^ 2 = -((k + c0 k φ - c j) / (k + c j - c0 k φ)) := by
  rw [lyapScale_def]; exact Real.sq_sqrt (lyapScale_radicand_pos hk hc_gap j).le

private lemma lyapVec_sq {N : ℕ} {k φ : ℝ} {c : Fin N → ℝ}
    (hk : 0 < k) (hc_gap : ∀ j, k < |c j - c0 k φ|) (j : Fin N) :
    lyapVec k φ c j ^ 2 = 4 / ((c0 k φ - c j) ^ 2 - k ^ 2) := by
  rw [lyapVec_def, div_pow, mul_pow, lyapScale_sq hk hc_gap j]
  have hb_ne := k_add_c_sub_c0_ne_zero hk hc_gap j
  have hden : -((k + c0 k φ - c j) / (k + c j - c0 k φ)) * (k + c j - c0 k φ) ^ 2 =
      (c0 k φ - c j) ^ 2 - k ^ 2 := by field_simp [hb_ne]; ring
  rw [hden]; norm_num

private lemma lyapVec_mul_eq {N : ℕ} {k φ : ℝ} {c : Fin N → ℝ}
    (hk : 0 < k) (hc_gap : ∀ j, k < |c j - c0 k φ|) (j m : Fin N) :
    lyapVec k φ c j * lyapVec k φ c m =
      -(4 * lyapScale k φ c m) /
        (lyapScale k φ c j * (k + c j - c0 k φ) * (k + c0 k φ - c m)) := by
  rw [lyapVec_def, lyapVec_def]
  have hrm := (lyapScale_pos hk hc_gap m).ne'
  have hm_id : lyapScale k φ c m * (k + c m - c0 k φ) =
      -(k + c0 k φ - c m) / lyapScale k φ c m := by
    rw [eq_div_iff hrm, show lyapScale k φ c m * (k + c m - c0 k φ) * lyapScale k φ c m =
      lyapScale k φ c m ^ 2 * (k + c m - c0 k φ) by ring, lyapScale_sq hk hc_gap m]
    field_simp [k_add_c_sub_c0_ne_zero hk hc_gap m]
  rw [hm_id]; field_simp [(lyapScale_pos hk hc_gap j).ne', hrm,
    k_add_c_sub_c0_ne_zero hk hc_gap j, k_add_c0_sub_ne_zero hk hc_gap m]; ring

/-- Determinant invariance `det S̃ = det S'`. -/
theorem schurSimilarMat_det {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ} (x₀ : Fin N → ℝ)
    (hk : 0 < k) (hc_gap : ∀ j, k < |c j - c0 k φ|) (z : ℂ) (t : ℝ) :
    (schurSimilarMat k φ ξ₀ c x₀ z t).det =
      (schurComplementZero (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t)).det := by
  rw [schurSimilarMat_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal]
  have hprod : (∏ j : Fin N, ((lyapScale k φ c j)⁻¹ : ℂ)) *
      (∏ j : Fin N, (lyapScale k φ c j : ℂ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦ inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (lyapScale_pos hk hc_gap j).ne')
  linear_combination
    (schurComplementZero (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t)).det * hprod

/-- Exact norm `‖exp(i k ξ(z, t) - φ)‖ = exp(-(φ + k Im z))`. -/
theorem w'_norm_eq {k φ ξ₀ : ℝ} (z : ℂ) (t : ℝ) :
    ‖Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))‖ =
      Real.exp (-(φ + k * z.im)) := by
  rw [Complex.norm_exp]; congr 1; simp [twCoordC_def, mul_re, sub_re]; ring

private lemma w'_norm_le {k φ ξ₀ : ℝ} (hk : 0 < k) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    ‖Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))‖ ≤ Real.exp (-φ) := by
  rw [w'_norm_eq, Real.exp_le_exp]; nlinarith

/-- Entry `(0, 0)` of the unscaled matrix `M'(z, t)`. -/
theorem m'00_eq {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ) (z : ℂ) (t : ℝ) :
    multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0 =
      (1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))) / (k : ℂ) := by
  simpa only [Matrix.of_apply, Fin.cases_zero] using
    congrArg (fun A ↦ A 0 0) (multiBreatherUnscaledMatM'C_def k φ ξ₀ c x₀ z t)

/-- Row-`0`, off-diagonal entry `(0, r + 1)` of the unscaled matrix `M'(z, t)`. -/
theorem m'0r_eq {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ) (z : ℂ) (t : ℝ) (r : Fin N) :
    multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 r.succ =
      ((2 / (k + c0 k φ - c r) : ℝ) : ℂ) := by
  simpa only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ] using
    congrArg (fun A ↦ A 0 r.succ) (multiBreatherUnscaledMatM'C_def k φ ξ₀ c x₀ z t)

/-- Column-`0`, off-diagonal entry `(s + 1, 0)` of the unscaled matrix `M'(z, t)`. -/
theorem m's0_eq {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ) (z : ℂ) (t : ℝ) (s : Fin N) :
    multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t s.succ 0 =
      ((2 / (k + c s - c0 k φ) : ℝ) : ℂ) := by
  simpa only [Matrix.of_apply, Fin.cases_succ, Fin.cases_zero] using
    congrArg (fun A ↦ A s.succ 0) (multiBreatherUnscaledMatM'C_def k φ ξ₀ c x₀ z t)

/-- Diagonal breather entry `(j + 1, j + 1)` of the unscaled matrix `M'(z, t)`. -/
theorem m'jj_eq {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ) (z : ℂ) (t : ℝ) (j : Fin N) :
    multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t j.succ j.succ =
      -I * twCoordC (c j) (x₀ j) z t + ((c j)⁻¹ : ℝ) -
        (2 * k / ((c0 k φ - c j) ^ 2 - k ^ 2) : ℝ) := by
  simpa only [Matrix.of_apply, Fin.cases_succ, ↓reduceIte] using
    congrArg (fun A ↦ A j.succ j.succ) (multiBreatherUnscaledMatM'C_def k φ ξ₀ c x₀ z t)

/-- Off-diagonal breather entry `(j + 1, m + 1)` of the unscaled matrix `M'(z, t)`
for `j ≠ m`. -/
theorem m'jm_eq {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ) (z : ℂ) (t : ℝ)
    {j m : Fin N} (hjm : j ≠ m) :
    multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t j.succ m.succ = ((2 / (c j - c m) : ℝ) : ℂ) := by
  simpa only [Matrix.of_apply, Fin.cases_succ, hjm, ↓reduceIte] using
    congrArg (fun A ↦ A j.succ m.succ) (multiBreatherUnscaledMatM'C_def k φ ξ₀ c x₀ z t)

private lemma s'ab_eq {N : ℕ} (M' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (a b : Fin N) :
    schurComplementZero M' a b = M' a.succ b.succ - M' a.succ 0 * (M' 0 0)⁻¹ * M' 0 b.succ :=
  (congrArg (fun A ↦ A a b) (schurComplementZero_def M')).trans (Matrix.of_apply _ a b)

/-- Nonvanishing of `M' 0 0` on the closed upper half-plane `0 ≤ z.im`. -/
theorem m'00_ne_zero {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ} (x₀ : Fin N → ℝ)
    (hk : 0 < k) (hφ : 0 < φ) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0 ≠ 0 := by
  rw [m'00_eq]
  have hw_lt : ‖Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))‖ < 1 :=
    lt_of_le_of_lt (w'_norm_le (φ := φ) (ξ₀ := ξ₀) hk hz t)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hφ))
  have h1w : 1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)) ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm (eq_neg_of_add_eq_zero_right h0)
    rw [norm_neg, norm_one] at hn; linarith
  exact div_ne_zero h1w (Complex.ofReal_ne_zero.mpr hk.ne')

/-- Uniform upper bound `‖(M' 0 0)⁻¹‖ ≤ k / (1 - exp(-φ))` on `0 ≤ z.im`. -/
theorem norm_m'00_inv_le {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ} (x₀ : Fin N → ℝ)
    (hk : 0 < k) (hφ : 0 < φ) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    ‖(multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0)⁻¹‖ ≤ k / (1 - Real.exp (-φ)) := by
  let w' := Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))
  have hden : 0 < 1 - Real.exp (-φ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hφ))
  have h1w_ge : 1 - Real.exp (-φ) ≤ ‖1 + w'‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-w')
    rw [norm_one, norm_neg, sub_neg_eq_add] at htri
    linarith [w'_norm_le (φ := φ) (ξ₀ := ξ₀) hk hz t]
  rw [m'00_eq, inv_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hk.le]
  exact div_le_div_of_nonneg_left hk.le hden h1w_ge

/-- Strict positivity `((M' 0 0)⁻¹).re - k / 2 > 0` for `k, φ > 0` and `0 ≤ z.im`. -/
theorem re_inv_m'00_sub_half_k_pos {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ} (x₀ : Fin N → ℝ)
    (hk : 0 < k) (hφ : 0 < φ) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    0 < ((multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0)⁻¹).re - k / 2 := by
  let w' := Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))
  have hw_lt : ‖w'‖ < 1 := lt_of_le_of_lt (w'_norm_le (φ := φ) (ξ₀ := ξ₀) hk hz t)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hφ))
  have h1w_ne : 1 + w' ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm (eq_neg_of_add_eq_zero_right h0)
    rw [norm_neg, norm_one] at hn; linarith
  have hnsq_1w : 0 < Complex.normSq (1 + w') := Complex.normSq_pos.mpr h1w_ne
  have hnsq_w : Complex.normSq w' < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w']
  have hdiv : (k : ℂ) / (1 + w') =
      ((k : ℂ) * star (1 + w')) * ((Complex.normSq (1 + w'))⁻¹ : ℝ) := by
    have hmc : (1 + w') * star (1 + w') = (Complex.normSq (1 + w') : ℂ) := Complex.mul_conj _
    rw [Complex.ofReal_inv, ← div_eq_mul_inv, ← hmc,
      mul_div_mul_right _ _ (star_ne_zero.mpr h1w_ne)]
  have hre : ((multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0)⁻¹).re =
      k * (1 + w'.re) / Complex.normSq (1 + w') := by
    rw [m'00_eq, inv_div, hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp only [mul_zero, sub_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, Complex.star_def, Complex.conj_re, Complex.add_re, Complex.one_re]; ring
  have hnsq_expand : Complex.normSq (1 + w') = 1 + 2 * w'.re + Complex.normSq w' := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]; ring
  have hid : ((multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0)⁻¹).re - k / 2 =
      k * (1 - Complex.normSq w') / (2 * Complex.normSq (1 + w')) := by
    rw [hre]; field_simp [hnsq_1w.ne']; rw [hnsq_expand]; ring
  rw [hid]; exact div_pos (mul_pos hk (sub_pos.mpr hnsq_w)) (mul_pos two_pos hnsq_1w)

/-- Exact Hermitian Lyapunov identity for the diagonally similar Schur complement `S̃`:
`(S̃ + S̃ᴴ) j m = δ_{j m} * 2 (Im z + c_j⁻¹) + 2 (Re((M' 0 0)⁻¹) - k / 2) * u_j u_m`. -/
theorem schurSimilarMat_add_conjTranspose_apply {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hc_gap : ∀ j, k < |c j - c0 k φ|)
    (hc_inj : Function.Injective c) (z : ℂ) (t : ℝ) (j m : Fin N) :
    let S := schurSimilarMat k φ ξ₀ c x₀ z t
    let M' := multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t
    (S + Sᴴ) j m =
      (if j = m then ((2 * (z.im + (c j)⁻¹) : ℝ) : ℂ) else 0) +
        ((2 * ((M' 0 0)⁻¹.re - k / 2) * (lyapVec k φ c j * lyapVec k φ c m) : ℝ) : ℂ) := by
  dsimp only
  have hS_entry : ∀ a b : Fin N, schurSimilarMat k φ ξ₀ c x₀ z t a b =
      ((lyapScale k φ c a)⁻¹ : ℂ) *
        schurComplementZero (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t) a b *
        (lyapScale k φ c b : ℂ) := fun a b ↦ by
    rw [schurSimilarMat_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [Matrix.add_apply, Matrix.conjTranspose_apply, hS_entry j m, hS_entry m j]
  have hre_add : ∀ w : ℂ, w + star w = ((2 * w.re : ℝ) : ℂ) := fun w ↦ by
    apply Complex.ext <;> simp; ring
  have hr_ne : ∀ a : Fin N, (lyapScale k φ c a : ℂ) ≠ 0 :=
    fun a ↦ Complex.ofReal_ne_zero.mpr (lyapScale_pos hk hc_gap a).ne'
  by_cases hjm : j = m
  · subst hjm; rw [ite_eq_left rfl]
    have hcancel : ∀ q : ℂ, ((lyapScale k φ c j)⁻¹ : ℂ) * q * (lyapScale k φ c j : ℂ) = q :=
      fun q ↦ by rw [mul_comm _ q, mul_assoc, inv_mul_cancel₀ (hr_ne j), mul_one]
    rw [hcancel, s'ab_eq, m'jj_eq, m's0_eq, m'0r_eq, hre_add, ← Complex.ofReal_add]
    congr 1
    have htw : (-I * twCoordC (c j) (x₀ j) z t).re = z.im := by simp [twCoordC_def, mul_re]
    have hrp : ((2 / (k + c j - c0 k φ) : ℝ) : ℂ) *
          (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0)⁻¹ *
          ((2 / (k + c0 k φ - c j) : ℝ) : ℂ) =
        (((2 / (k + c j - c0 k φ)) * (2 / (k + c0 k φ - c j)) : ℝ) : ℂ) *
          (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0)⁻¹ := by push_cast; ring
    have hre_val : (-I * twCoordC (c j) (x₀ j) z t + ((c j)⁻¹ : ℝ) -
        (2 * k / ((c0 k φ - c j) ^ 2 - k ^ 2) : ℝ) -
        ((2 / (k + c j - c0 k φ) : ℝ) : ℂ) *
          (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0)⁻¹ *
          ((2 / (k + c0 k φ - c j) : ℝ) : ℂ)).re =
        z.im + (c j)⁻¹ - 2 * k / ((c0 k φ - c j) ^ 2 - k ^ 2) -
        (2 / (k + c j - c0 k φ)) * (2 / (k + c0 k φ - c j)) *
          (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0)⁻¹.re := by
      rw [hrp, Complex.sub_re, Complex.sub_re, Complex.add_re, htw, Complex.ofReal_re,
        Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre_val, show lyapVec k φ c j * lyapVec k φ c j =
      4 / ((c0 k φ - c j) ^ 2 - k ^ 2) from (sq _).symm.trans (lyapVec_sq hk hc_gap j)]
    have hprod_den : (k + c j - c0 k φ) * (k + c0 k φ - c j) =
        -((c0 k φ - c j) ^ 2 - k ^ 2) := by ring
    field_simp [(gap_sq_pos hk hc_gap j).ne', k_add_c_sub_c0_ne_zero hk hc_gap j,
      k_add_c0_sub_ne_zero hk hc_gap j]
    linear_combination
      4 * (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0)⁻¹.re * hprod_den
  · rw [ite_eq_right hjm, zero_add]
    have hmj : m ≠ j := Ne.symm hjm
    rw [s'ab_eq, s'ab_eq, m'jm_eq k φ ξ₀ c x₀ z t hjm, m'jm_eq k φ ξ₀ c x₀ z t hmj,
      m's0_eq, m's0_eq, m'0r_eq, m'0r_eq]
    simp only [map_mul, map_sub, map_inv₀, Complex.star_def, Complex.conj_ofReal]
    have ha_ne : ∀ a : Fin N, (k + c0 k φ - c a : ℂ) ≠ 0 :=
      fun a ↦ by exact_mod_cast k_add_c0_sub_ne_zero hk hc_gap a
    have hb_ne : ∀ a : Fin N, (k + c a - c0 k φ : ℂ) ≠ 0 :=
      fun a ↦ by exact_mod_cast k_add_c_sub_c0_ne_zero hk hc_gap a
    have hvec := lyapVec_mul_eq hk hc_gap j m
    have h_inv1 : ((lyapScale k φ c j)⁻¹ : ℂ) * (-(((2 / (k + c j - c0 k φ) : ℝ) : ℂ) *
        (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0)⁻¹ *
          ((2 / (k + c0 k φ - c m) : ℝ) : ℂ))) * (lyapScale k φ c m : ℂ) =
        ((lyapVec k φ c j * lyapVec k φ c m : ℝ) : ℂ) *
          (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0)⁻¹ := by
      rw [hvec]; push_cast; field_simp [hr_ne j, hb_ne j, ha_ne m]; norm_num; ring
    have h_inv2 : ((lyapScale k φ c m)⁻¹ : ℂ) * (-(((2 / (k + c m - c0 k φ) : ℝ) : ℂ) *
        (conj (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0))⁻¹ *
          ((2 / (k + c0 k φ - c j) : ℝ) : ℂ))) * (lyapScale k φ c j : ℂ) =
        ((lyapVec k φ c j * lyapVec k φ c m : ℝ) : ℂ) *
          (conj (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0))⁻¹ := by
      rw [mul_comm (lyapVec k φ c j) (lyapVec k φ c m), lyapVec_mul_eq hk hc_gap m j]
      push_cast; field_simp [hr_ne m, hb_ne m, ha_ne j]; norm_num; ring
    have h_const_sum :
        (lyapScale k φ c j)⁻¹ * (2 / (c j - c m)) * lyapScale k φ c m +
        (lyapScale k φ c m)⁻¹ * (2 / (c m - c j)) * lyapScale k φ c j =
        -k * (lyapVec k φ c j * lyapVec k φ c m) := by
      have hbj := k_add_c_sub_c0_ne_zero hk hc_gap j
      have hbm := k_add_c_sub_c0_ne_zero hk hc_gap m
      rw [hvec]; field_simp [(lyapScale_pos hk hc_gap j).ne', (lyapScale_pos hk hc_gap m).ne',
        c_sub_ne_zero hc_inj hjm, c_sub_ne_zero hc_inj hmj, hbj, hbm,
        k_add_c0_sub_ne_zero hk hc_gap m]
      rw [lyapScale_sq hk hc_gap m, lyapScale_sq hk hc_gap j]
      field_simp [hbj, hbm]; ring
    calc _ = (((lyapScale k φ c j)⁻¹ * (2 / (c j - c m)) * lyapScale k φ c m +
            (lyapScale k φ c m)⁻¹ * (2 / (c m - c j)) * lyapScale k φ c j : ℝ) : ℂ) +
            ((lyapVec k φ c j * lyapVec k φ c m : ℝ) : ℂ) *
              ((multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0)⁻¹ +
                (conj (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0))⁻¹) := by
          push_cast at h_inv1 h_inv2 ⊢; linear_combination h_inv1 + h_inv2
      _ = _ := by
          rw [h_const_sum, ← map_inv₀, ← Complex.star_def, hre_add]; push_cast; ring

/-- Exact quadratic-form identity for `S̃`:
`Re(vᴴ S̃ v) = ∑ j, (Im z + c_j⁻¹) |v_j|^2 + (Re((M' 0 0)⁻¹) - k / 2) |∑ j, u_j v_j|^2`. -/
theorem schurSimilarMat_quadForm_eq {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hc_gap : ∀ j, k < |c j - c0 k φ|)
    (hc_inj : Function.Injective c) (z : ℂ) (t : ℝ) (v : Fin N → ℂ) :
    let S := schurSimilarMat k φ ξ₀ c x₀ z t
    let M' := multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t
    (∑ j : Fin N, star (v j) * ∑ m : Fin N, S j m * v m).re =
      (∑ j : Fin N, (z.im + (c j)⁻¹) * Complex.normSq (v j)) +
        ((M' 0 0)⁻¹.re - k / 2) * Complex.normSq (∑ j : Fin N, (lyapVec k φ c j : ℂ) * v j) := by
  dsimp only
  let S := schurSimilarMat k φ ξ₀ c x₀ z t
  let M' := multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t
  let Q : ℂ := ∑ j : Fin N, star (v j) * ∑ m : Fin N, S j m * v m
  have hQ_conj : star Q = ∑ j : Fin N, star (v j) * ∑ m : Fin N, Sᴴ j m * v m := by
    dsimp only [Q]; simp only [star_sum, star_mul, star_star, Matrix.conjTranspose_apply]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have h2Q : ((2 * Q.re : ℝ) : ℂ) = Q + star Q := by
    apply Complex.ext
    · simp; ring
    · simp
  have hQ_sum : Q + star Q = ∑ j : Fin N, ∑ m : Fin N, star (v j) * (S + Sᴴ) j m * v m := by
    rw [hQ_conj]; dsimp only [Q]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Matrix.add_apply]; ring
  have hdiag : ∑ j : Fin N, ∑ m : Fin N,
      star (v j) * (if j = m then ((2 * (z.im + (c j)⁻¹) : ℝ) : ℂ) else 0) * v m =
      ((2 * ∑ j : Fin N, (z.im + (c j)⁻¹) * Complex.normSq (v j) : ℝ) : ℂ) := by
    have h1 : ∀ j : Fin N, (∑ m : Fin N,
        star (v j) * (if j = m then ((2 * (z.im + (c j)⁻¹) : ℝ) : ℂ) else 0) * v m) =
        ((2 * ((z.im + (c j)⁻¹) * Complex.normSq (v j)) : ℝ) : ℂ) := fun j ↦ by
      rw [Finset.sum_eq_single j (fun m _ hmj ↦ by rw [ite_eq_right hmj.symm, mul_zero, zero_mul])
        (by simp), ite_eq_left rfl]
      have hcv : star (v j) * v j = (Complex.normSq (v j) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]; push_cast; rfl
      calc _ = ((2 * (z.im + (c j)⁻¹) : ℝ) : ℂ) * (star (v j) * v j) := by ring
        _ = _ := by rw [hcv]; push_cast; ring
    simp_rw [h1, ← Complex.ofReal_sum, ← Finset.mul_sum]
  have hrank1 : ∑ j : Fin N, ∑ m : Fin N,
      star (v j) *
        ((2 * ((M' 0 0)⁻¹.re - k / 2) * (lyapVec k φ c j * lyapVec k φ c m) : ℝ) : ℂ) * v m =
      ((2 * (((M' 0 0)⁻¹.re - k / 2) *
        Complex.normSq (∑ j : Fin N, (lyapVec k φ c j : ℂ) * v j)) : ℝ) : ℂ) := by
    have hW_conj : star (∑ j : Fin N, (lyapVec k φ c j : ℂ) * v j) =
        ∑ j : Fin N, star (v j) * (lyapVec k φ c j : ℂ) := by
      simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hW_nsq : (Complex.normSq (∑ j : Fin N, (lyapVec k φ c j : ℂ) * v j) : ℂ) =
        star (∑ j : Fin N, (lyapVec k φ c j : ℂ) * v j) *
          (∑ j : Fin N, (lyapVec k φ c j : ℂ) * v j) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]; push_cast; rfl
    calc _ = ((2 * ((M' 0 0)⁻¹.re - k / 2) : ℝ) : ℂ) *
            ((∑ j : Fin N, star (v j) * (lyapVec k φ c j : ℂ)) *
              ∑ m : Fin N, (lyapVec k φ c m : ℂ) * v m) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by push_cast; ring
      _ = _ := by rw [← hW_conj, ← hW_nsq]; push_cast; ring
  have h_id : ∑ j : Fin N, ∑ m : Fin N, star (v j) * (S + Sᴴ) j m * v m =
      ((2 * (∑ j : Fin N, (z.im + (c j)⁻¹) * Complex.normSq (v j) +
        ((M' 0 0)⁻¹.re - k / 2) *
          Complex.normSq (∑ j : Fin N, (lyapVec k φ c j : ℂ) * v j)) : ℝ) : ℂ) := by
    have hsplit : ∑ j : Fin N, ∑ m : Fin N, star (v j) * (S + Sᴴ) j m * v m =
        (∑ j : Fin N, ∑ m : Fin N,
          star (v j) * (if j = m then ((2 * (z.im + (c j)⁻¹) : ℝ) : ℂ) else 0) * v m) +
        (∑ j : Fin N, ∑ m : Fin N, star (v j) *
          ((2 * ((M' 0 0)⁻¹.re - k / 2) * (lyapVec k φ c j * lyapVec k φ c m) : ℝ) : ℂ) *
          v m) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [schurSimilarMat_add_conjTranspose_apply ξ₀ x₀ hk hc_gap hc_inj z t j m]; ring
    rw [hsplit, hdiag, hrank1, ← Complex.ofReal_add]; congr 1; ring
  have h_re := congrArg Complex.re (h2Q.trans (hQ_sum.trans h_id))
  simp only [Complex.ofReal_re] at h_re; linarith

/-- Quadratic-form coercivity of `S̃` on the closed upper half-plane `0 ≤ z.im`. -/
theorem schurSimilarMat_quadForm_ge {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_gap : ∀ j, k < |c j - c0 k φ|)
    (hc_inj : Function.Injective c) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) (v : Fin N → ℂ) :
    ∑ j : Fin N, (z.im + (c j)⁻¹) * Complex.normSq (v j) ≤
      (∑ j : Fin N, star (v j) * ∑ m : Fin N, schurSimilarMat k φ ξ₀ c x₀ z t j m * v m).re := by
  have heq := schurSimilarMat_quadForm_eq ξ₀ x₀ hk hc_gap hc_inj z t v
  have hpos := re_inv_m'00_sub_half_k_pos (N := N) (c := c) (x₀ := x₀) ξ₀ hk hφ hz t
  have hnn := Complex.normSq_nonneg (∑ j : Fin N, (lyapVec k φ c j : ℂ) * v j)
  nlinarith

/-! ### 2. Half-Plane Zero-Freeness and Invertibility -/

/-- Nonvanishing of `det S̃` on `0 ≤ z.im`. -/
theorem schurSimilarMat_det_ne_zero {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    (schurSimilarMat k φ ξ₀ c x₀ z t).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := schurSimilarMat k φ ξ₀ c x₀ z t)).mpr hdet
  have hcoerc := schurSimilarMat_quadForm_ge ξ₀ x₀ hk hφ hc_gap hc_inj hz t v
  have hker0 : (∑ j : Fin N, star (v j) *
      ∑ m : Fin N, schurSimilarMat k φ ξ₀ c x₀ z t j m * v m).re = 0 := by
    have hsum0 : ∑ j : Fin N, star (v j) *
        ∑ m : Fin N, schurSimilarMat k φ ξ₀ c x₀ z t j m * v m = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hj : (schurSimilarMat k φ ξ₀ c x₀ z t *ᵥ v) j = 0 := congrFun hv_ker j
        change star (v j) * (schurSimilarMat k φ ξ₀ c x₀ z t *ᵥ v) j = 0; rw [hj, mul_zero]
    rw [hsum0, Complex.zero_re]
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv_ne
  have hsum_pos : 0 < ∑ j : Fin N, (z.im + (c j)⁻¹) * Complex.normSq (v j) :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (add_nonneg hz (inv_pos.mpr (hc_pos j)).le)
      (Complex.normSq_nonneg _)) ⟨j₀, Finset.mem_univ j₀,
        mul_pos (add_pos_of_nonneg_of_pos hz (inv_pos.mpr (hc_pos j₀)))
          (Complex.normSq_pos.mpr hj₀)⟩
  linarith

/-- Nonvanishing of `det S'` on `0 ≤ z.im`. -/
theorem schurComplementZero_m'C_det_ne_zero {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    (schurComplementZero (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t)).det ≠ 0 := by
  rw [← schurSimilarMat_det ξ₀ x₀ hk hc_gap z t]
  exact schurSimilarMat_det_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t

/-- Nonvanishing of `det M'` on `0 ≤ z.im`. -/
theorem multiBreatherUnscaledMatM'C_det_ne_zero {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t).det ≠ 0 := by
  have h00 := m'00_ne_zero (N := N) (c := c) (x₀ := x₀) ξ₀ hk hφ hz t
  rw [det_eq_zero_zero_mul_det_schurComplementZero _ h00]
  exact mul_ne_zero h00
    (schurComplementZero_m'C_det_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t)

/-- Invertibility of `M'(z, t)` on `0 ≤ z.im`. -/
theorem isUnit_multiBreatherUnscaledMatM'C {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    IsUnit (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact Ne.isUnit (multiBreatherUnscaledMatM'C_det_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t)

/-- Nonvanishing of `multiBreatherF'C` on the closed upper half-plane `0 ≤ z.im`. -/
theorem multiBreatherF'C_ne_zero_of_im_ge {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    multiBreatherF'C k φ ξ₀ c x₀ z t ≠ 0 := by
  rw [multiBreatherF'C_eq_rowScale_mul_det ξ₀ x₀ hk hc_pos]
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne')
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Complex.ofReal_ne_zero.mpr (hc_pos j).ne'))
    (multiBreatherUnscaledMatM'C_det_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t)

/-- Nonvanishing of `multiBreatherFC` on the closed lower half-plane `z.im ≤ 0`. -/
theorem multiBreatherFC_ne_zero_of_im_le {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : z.im ≤ 0) (t : ℝ) :
    multiBreatherFC k φ ξ₀ c x₀ z t ≠ 0 := by
  rw [multiBreatherFC_eq_conj_F'C ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t]
  have hcz : 0 ≤ (conj z).im := by simpa using neg_nonneg.mpr hz
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero N (by norm_num)) (Complex.exp_ne_zero _))
    (star_ne_zero.mpr (multiBreatherF'C_ne_zero_of_im_ge ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hcz t))

/-- Nonvanishing of `det M(z, t)` on `z.im ≤ 0`. -/
theorem multiBreatherUnscaledMatMC_det_ne_zero {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : z.im ≤ 0) (t : ℝ) :
    (multiBreatherUnscaledMatMC k φ ξ₀ c x₀ z t).det ≠ 0 := by
  intro hdet
  have hF := multiBreatherFC_eq_rowScale_mul_det (φ := φ) ξ₀ x₀ hk hc_pos z t
  rw [hdet, mul_zero] at hF
  exact multiBreatherFC_ne_zero_of_im_le ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t hF

/-- Invertibility of `M(z, t)` on `z.im ≤ 0`. -/
theorem isUnit_multiBreatherUnscaledMatMC {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : z.im ≤ 0) (t : ℝ) :
    IsUnit (multiBreatherUnscaledMatMC k φ ξ₀ c x₀ z t) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact Ne.isUnit (multiBreatherUnscaledMatMC_det_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t)

/-- Real-line nonvanishing of `multiBreatherF`. -/
theorem multiBreatherF_ne_zero {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ} (x₀ : Fin N → ℝ)
    (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) (x t : ℝ) :
    multiBreatherF k φ ξ₀ c x₀ x t ≠ 0 := by
  simpa only [multiBreatherF_def, multiBreatherMatF_def, ← multiBreatherFC_def] using
    multiBreatherFC_ne_zero_of_im_le ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj (z := (x : ℂ)) le_rfl t

/-- Real-line nonvanishing of `multiBreatherF'`. -/
theorem multiBreatherF'_ne_zero {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ} (x₀ : Fin N → ℝ)
    (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) (x t : ℝ) :
    multiBreatherF' k φ ξ₀ c x₀ x t ≠ 0 := by
  simpa only [multiBreatherF'_def, multiBreatherMatF'_def, ← multiBreatherF'C_def] using
    multiBreatherF'C_ne_zero_of_im_ge ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj (z := (x : ℂ)) le_rfl t

/-- Invertibility of `multiBreatherMatF'C` on `0 ≤ z.im`. -/
theorem isUnit_multiBreatherMatF'C {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    IsUnit (multiBreatherMatF'C k φ ξ₀ c x₀ z t) := by
  rw [Matrix.isUnit_iff_isUnit_det, ← multiBreatherF'C_def]
  exact Ne.isUnit (multiBreatherF'C_ne_zero_of_im_ge ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t)

/-- Invertibility of `multiBreatherMatFC` on `z.im ≤ 0`. -/
theorem isUnit_multiBreatherMatFC {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : z.im ≤ 0) (t : ℝ) :
    IsUnit (multiBreatherMatFC k φ ξ₀ c x₀ z t) := by
  rw [Matrix.isUnit_iff_isUnit_det, ← multiBreatherFC_def]
  exact Ne.isUnit (multiBreatherFC_ne_zero_of_im_le ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t)

/-! ### 3. Uniform Decay of `(S')⁻¹` and `(M')⁻¹` on `0 ≤ z.im` -/

/-- Minimum inverse speed `min_j (c_j)⁻¹` (defaulting to `1` when `N = 0`). -/
@[expose] noncomputable def muMin {N : ℕ} (c : Fin N → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then Finset.univ.inf' h fun j ↦ (c j)⁻¹ else 1

/-- Definitional unfolding of `muMin`. -/
theorem muMin_def {N : ℕ} (c : Fin N → ℝ) :
    muMin c = if h : (Finset.univ : Finset (Fin N)).Nonempty then
      Finset.univ.inf' h fun j ↦ (c j)⁻¹ else 1 := rfl

/-- Strict positivity of `muMin c` whenever `∀ j, 0 < c j`. -/
theorem muMin_pos {N : ℕ} {c : Fin N → ℝ} (hc_pos : ∀ j, 0 < c j) : 0 < muMin c := by
  rw [muMin_def]; split_ifs with h
  · exact (Finset.lt_inf'_iff h).mpr fun j _ ↦ inv_pos.mpr (hc_pos j)
  · exact one_pos

/-- Upper bound `muMin c ≤ (c j)⁻¹` for every index `j : Fin N`. -/
theorem muMin_le {N : ℕ} (c : Fin N → ℝ) (j : Fin N) : muMin c ≤ (c j)⁻¹ := by
  rw [muMin_def]; split_ifs with h
  · exact Finset.inf'_le _ (Finset.mem_univ j)
  · exact absurd ⟨j, Finset.mem_univ j⟩ h

private lemma complex_cauchy_schwarz {N : ℕ} (v w : Fin N → ℂ) :
    Complex.normSq (∑ j : Fin N, star (v j) * w j) ≤
      (∑ j : Fin N, Complex.normSq (v j)) * (∑ j : Fin N, Complex.normSq (w j)) := by
  have htri : ‖∑ j : Fin N, star (v j) * w j‖ ≤ ∑ j : Fin N, ‖v j‖ * ‖w j‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul, norm_star])
  have hsq : ‖∑ j : Fin N, star (v j) * w j‖ ^ 2 ≤ (∑ j : Fin N, ‖v j‖ * ‖w j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun j ↦ ‖v j‖) (fun j ↦ ‖w j‖)
  simp_rw [Complex.normSq_eq_norm_sq]; exact hsq.trans hcs

/-- Euclidean coercivity `(Im z + muMin c)^2 * ∑ |v_j|^2 ≤ ∑ |(S̃ *ᵥ v)_j|^2`. -/
theorem schurSimilarMat_mulVec_normSq_ge {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) (v : Fin N → ℂ) :
    (z.im + muMin c) ^ 2 * (∑ j : Fin N, Complex.normSq (v j)) ≤
      ∑ j : Fin N, Complex.normSq ((schurSimilarMat k φ ξ₀ c x₀ z t *ᵥ v) j) := by
  have hmu_pos : 0 < z.im + muMin c := add_pos_of_nonneg_of_pos hz (muMin_pos hc_pos)
  have hcoerc := schurSimilarMat_quadForm_ge ξ₀ x₀ hk hφ hc_gap hc_inj hz t v
  have hlow : (z.im + muMin c) * (∑ j : Fin N, Complex.normSq (v j)) ≤
      ∑ j : Fin N, (z.im + (c j)⁻¹) * Complex.normSq (v j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (add_le_add le_rfl (muMin_le c j)) (Complex.normSq_nonneg _)
  have hinner : (z.im + muMin c) * (∑ j : Fin N, Complex.normSq (v j)) ≤
      ‖∑ j : Fin N, star (v j) * (schurSimilarMat k φ ξ₀ c x₀ z t *ᵥ v) j‖ :=
    hlow.trans (hcoerc.trans (Complex.re_le_norm _))
  by_cases hv0 : ∑ j : Fin N, Complex.normSq (v j) = 0
  · rw [hv0, mul_zero]; exact Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  · have hv_pos : 0 < ∑ j : Fin N, Complex.normSq (v j) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) (Ne.symm hv0)
    have hsq : ((z.im + muMin c) * (∑ j : Fin N, Complex.normSq (v j))) ^ 2 ≤
        ‖∑ j : Fin N, star (v j) * (schurSimilarMat k φ ξ₀ c x₀ z t *ᵥ v) j‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hmu_pos.le hv_pos.le) hinner 2
    rw [← Complex.normSq_eq_norm_sq] at hsq
    have hcs := hsq.trans (complex_cauchy_schwarz v (schurSimilarMat k φ ξ₀ c x₀ z t *ᵥ v))
    have hsq_split : ((z.im + muMin c) * (∑ j : Fin N, Complex.normSq (v j))) ^ 2 =
        ((z.im + muMin c) ^ 2 * (∑ j : Fin N, Complex.normSq (v j))) *
          (∑ j : Fin N, Complex.normSq (v j)) := by ring
    rw [hsq_split, mul_comm (∑ j : Fin N, Complex.normSq (v j))] at hcs
    exact le_of_mul_le_mul_right hcs hv_pos

/-- Uniform decay `‖S̃⁻¹ j m‖ ≤ (z.im + muMin c)⁻¹` on `0 ≤ z.im`. -/
theorem norm_schurSimilarMat_inv_apply_le {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) (j m : Fin N) :
    ‖(schurSimilarMat k φ ξ₀ c x₀ z t)⁻¹ j m‖ ≤ (z.im + muMin c)⁻¹ := by
  let S := schurSimilarMat k φ ξ₀ c x₀ z t
  have hS_unit : IsUnit S.det :=
    Ne.isUnit (schurSimilarMat_det_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t)
  let v : Fin N → ℂ := fun r ↦ S⁻¹ r m
  have hmv : ∀ r : Fin N, (S *ᵥ v) r = if r = m then 1 else 0 := fun r ↦ by
    have hr := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A r m)
      (Matrix.mul_nonsing_inv S hS_unit)
    simpa only [Matrix.mul_apply, Matrix.one_apply, mulVec, dotProduct] using hr
  have hsum_w : ∑ r : Fin N, Complex.normSq ((S *ᵥ v) r) = 1 := by
    simp_rw [hmv]; rw [Finset.sum_eq_single m] <;> simp [Finset.mem_univ m]
  have hcoerc := schurSimilarMat_mulVec_normSq_ge ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t v
  rw [hsum_w] at hcoerc
  have hterm : Complex.normSq (v j) ≤ ∑ r : Fin N, Complex.normSq (v r) :=
    Finset.single_le_sum (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ j)
  have hmu_pos : 0 < z.im + muMin c := add_pos_of_nonneg_of_pos hz (muMin_pos hc_pos)
  have hprod_le : (z.im + muMin c) ^ 2 * Complex.normSq (v j) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hterm (sq_nonneg _)).trans hcoerc
  rw [Complex.normSq_eq_norm_sq] at hprod_le
  have hmul_le : ‖S⁻¹ j m‖ * (z.im + muMin c) ≤ 1 := by nlinarith [norm_nonneg (S⁻¹ j m), hmu_pos]
  rw [inv_eq_one_div (z.im + muMin c), le_div_iff₀ hmu_pos]; exact hmul_le

/-- Exact conjugation formula `(S')⁻¹ = D * S̃⁻¹ * D⁻¹`. -/
theorem schurComplementZero_m'C_inv_eq {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    (schurComplementZero (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t))⁻¹ =
      Matrix.diagonal (fun j ↦ (lyapScale k φ c j : ℂ)) *
        (schurSimilarMat k φ ξ₀ c x₀ z t)⁻¹ *
        Matrix.diagonal (fun j ↦ ((lyapScale k φ c j)⁻¹ : ℂ)) := by
  let S' := schurComplementZero (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t)
  let S := schurSimilarMat k φ ξ₀ c x₀ z t
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun j ↦ (lyapScale k φ c j : ℂ))
  let Dinv : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun j ↦ ((lyapScale k φ c j)⁻¹ : ℂ))
  have hDDinv : D * Dinv = 1 := by
    ext j m; dsimp only [D, Dinv]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hjm
    · subst hjm
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (lyapScale_pos hk hc_gap j).ne')
    · rfl
  have hDinvD : Dinv * D = 1 := by
    ext j m; dsimp only [D, Dinv]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hjm
    · subst hjm
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (lyapScale_pos hk hc_gap j).ne')
    · rfl
  have hS_unit := Ne.isUnit (schurSimilarMat_det_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t)
  have hS'_eq : S' = D * S * Dinv := by
    calc S' = (D * Dinv) * S' * (D * Dinv) := by rw [hDDinv, Matrix.one_mul, Matrix.mul_one]
      _ = D * (Dinv * S' * D) * Dinv := by simp only [Matrix.mul_assoc]
      _ = D * S * Dinv := by rw [← schurSimilarMat_def k φ ξ₀ c x₀ z t]
  refine Matrix.inv_eq_right_inv ?_
  calc S' * (D * S⁻¹ * Dinv) = D * S * (Dinv * D) * S⁻¹ * Dinv := by
        rw [hS'_eq]; simp only [Matrix.mul_assoc]
    _ = D * (S * S⁻¹) * Dinv := by rw [hDinvD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv S hS_unit, Matrix.mul_one, hDDinv]

/-- Entrywise decay `‖(S')⁻¹ j m‖ ≤ (lyapScale j / lyapScale m) / (z.im + muMin c)`
on `0 ≤ z.im`. -/
theorem norm_schurComplementZero_m'C_inv_apply_le {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) (j m : Fin N) :
    ‖(schurComplementZero (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t))⁻¹ j m‖ ≤
      (lyapScale k φ c j / lyapScale k φ c m) / (z.im + muMin c) := by
  rw [schurComplementZero_m'C_inv_eq ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t,
    Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_mul, Complex.norm_real,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (lyapScale_pos hk hc_gap j).le,
    Real.norm_of_nonneg (lyapScale_pos hk hc_gap m).le]
  have hS := norm_schurSimilarMat_inv_apply_le ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t j m
  calc lyapScale k φ c j * ‖(schurSimilarMat k φ ξ₀ c x₀ z t)⁻¹ j m‖ * (lyapScale k φ c m)⁻¹
      ≤ lyapScale k φ c j * (z.im + muMin c)⁻¹ * (lyapScale k φ c m)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (lyapScale_pos hk hc_gap j).le)
          (inv_pos.mpr (lyapScale_pos hk hc_gap m)).le
    _ = (lyapScale k φ c j / lyapScale k φ c m) / (z.im + muMin c) := by ring

/-- Exact Schur-complement block inverse formula for `(M'(z, t))⁻¹` on `0 ≤ z.im`. -/
theorem multiBreatherUnscaledMatM'C_inv_eq_block {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    let M' := multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t
    let S'inv := (schurComplementZero M')⁻¹
    M'⁻¹ = Matrix.of fun a b ↦
      Fin.cases
        (Fin.cases
          ((M' 0 0)⁻¹ + (M' 0 0)⁻¹ *
            (∑ r : Fin N, ∑ s : Fin N, M' 0 r.succ * S'inv r s * M' s.succ 0) * (M' 0 0)⁻¹)
          (fun m ↦ -(M' 0 0)⁻¹ * (∑ r : Fin N, M' 0 r.succ * S'inv r m)) b)
        (fun j ↦ Fin.cases
          (-(∑ s : Fin N, S'inv j s * M' s.succ 0) * (M' 0 0)⁻¹)
          (fun m ↦ S'inv j m) b) a := by
  dsimp only
  let M' := multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t
  let S' := schurComplementZero M'
  let S'inv := S'⁻¹
  have h00 := m'00_ne_zero (N := N) (c := c) (x₀ := x₀) ξ₀ hk hφ hz t
  have hS'_unit : IsUnit S'.det :=
    Ne.isUnit (schurComplementZero_m'C_det_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t)
  have hs' : ∀ a b : Fin N, S' a b = M' a.succ b.succ - M' a.succ 0 * (M' 0 0)⁻¹ * M' 0 b.succ :=
    s'ab_eq M'
  have hS'_entry : ∀ j s : Fin N, ∑ r : Fin N, S' j r * S'inv r s = if j = s then 1 else 0 :=
    fun j s ↦ by
      have h := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A j s)
        (Matrix.mul_nonsing_inv S' hS'_unit)
      simpa only [Matrix.mul_apply, Matrix.one_apply] using h
  refine Matrix.inv_eq_right_inv ?_
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨m, rfl⟩
  · simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, ↓reduceIte]
    have hsum_eq : ∑ x : Fin N, M' 0 x.succ *
        (-(∑ s : Fin N, S'inv x s * M' s.succ 0) * (M' 0 0)⁻¹) =
        -(∑ r : Fin N, ∑ s : Fin N, M' 0 r.succ * S'inv r s * M' s.succ 0) * (M' 0 0)⁻¹ := by
      calc _ = ∑ x : Fin N, -(∑ s : Fin N, M' 0 x.succ * S'inv x s * M' s.succ 0) *
            (M' 0 0)⁻¹ := Finset.sum_congr rfl fun x _ ↦ by
              rw [← mul_assoc, mul_neg, Finset.mul_sum]
              exact congrArg (· * (M' 0 0)⁻¹) (congrArg Neg.neg
                (Finset.sum_congr rfl fun s _ ↦ by ring))
        _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]
    change M' 0 0 * ((M' 0 0)⁻¹ + (M' 0 0)⁻¹ *
        (∑ r : Fin N, ∑ s : Fin N, M' 0 r.succ * S'inv r s * M' s.succ 0) * (M' 0 0)⁻¹) +
      ∑ x : Fin N, M' 0 x.succ * (-(∑ s : Fin N, S'inv x s * M' s.succ 0) * (M' 0 0)⁻¹) = 1
    rw [hsum_eq, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h00, one_mul]; ring
  · simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero m).symm,
      ↓reduceIte]
    change M' 0 0 * (-(M' 0 0)⁻¹ * (∑ r : Fin N, M' 0 r.succ * S'inv r m)) +
      ∑ x : Fin N, M' 0 x.succ * S'inv x m = 0
    calc _ = -(M' 0 0 * (M' 0 0)⁻¹) * (∑ r : Fin N, M' 0 r.succ * S'inv r m) +
          ∑ x : Fin N, M' 0 x.succ * S'inv x m := by ring
      _ = 0 := by rw [mul_inv_cancel₀ h00]; ring
  · simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero j, ↓reduceIte]
    change M' j.succ 0 * ((M' 0 0)⁻¹ + (M' 0 0)⁻¹ *
        (∑ r : Fin N, ∑ s : Fin N, M' 0 r.succ * S'inv r s * M' s.succ 0) * (M' 0 0)⁻¹) +
      ∑ x : Fin N, M' j.succ x.succ *
        (-(∑ s : Fin N, S'inv x s * M' s.succ 0) * (M' 0 0)⁻¹) = 0
    have hsum_split : ∑ x : Fin N, M' j.succ x.succ *
        (-(∑ s : Fin N, S'inv x s * M' s.succ 0) * (M' 0 0)⁻¹) =
        -(∑ s : Fin N, (∑ x : Fin N, M' j.succ x.succ * S'inv x s) * M' s.succ 0) *
          (M' 0 0)⁻¹ := by
      calc _ = ∑ x : Fin N, -(∑ s : Fin N, M' j.succ x.succ * S'inv x s * M' s.succ 0) *
            (M' 0 0)⁻¹ := Finset.sum_congr rfl fun x _ ↦ by
              rw [← mul_assoc, mul_neg, Finset.mul_sum]
              exact congrArg (· * (M' 0 0)⁻¹) (congrArg Neg.neg
                (Finset.sum_congr rfl fun s _ ↦ by ring))
        _ = -(∑ x : Fin N, ∑ s : Fin N, M' j.succ x.succ * S'inv x s * M' s.succ 0) *
            (M' 0 0)⁻¹ := by rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]
        _ = _ := by
            rw [Finset.sum_comm]
            refine congrArg (fun y ↦ -y * (M' 0 0)⁻¹) (Finset.sum_congr rfl fun s _ ↦ ?_)
            rw [Finset.sum_mul]
    have hsum_rs : ∑ r : Fin N, ∑ s : Fin N, M' 0 r.succ * S'inv r s * M' s.succ 0 =
        ∑ s : Fin N, (∑ r : Fin N, S'inv r s * M' 0 r.succ) * M' s.succ 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hdiff : ∑ s : Fin N, (∑ x : Fin N, M' j.succ x.succ * S'inv x s) * M' s.succ 0 -
        M' j.succ 0 * (M' 0 0)⁻¹ *
          (∑ s : Fin N, (∑ r : Fin N, S'inv r s * M' 0 r.succ) * M' s.succ 0) = M' j.succ 0 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc _ = ∑ s : Fin N, (if j = s then 1 else 0) * M' s.succ 0 := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← hS'_entry j s, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
              Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun x _ ↦ by rw [hs' j x]; ring
        _ = M' j.succ 0 := by
            rw [Finset.sum_eq_single j (fun b _ hb ↦ by rw [ite_eq_right hb.symm, zero_mul])
              (by simp), ite_eq_left rfl, one_mul]
    rw [hsum_split, hsum_rs]
    calc _ = (M' j.succ 0 - (∑ s : Fin N, (∑ x : Fin N, M' j.succ x.succ * S'inv x s) *
            M' s.succ 0 - M' j.succ 0 * (M' 0 0)⁻¹ *
            (∑ s : Fin N, (∑ r : Fin N, S'inv r s * M' 0 r.succ) * M' s.succ 0))) *
            (M' 0 0)⁻¹ := by ring
      _ = 0 := by rw [hdiff, sub_self, zero_mul]
  · simp only [Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, Fin.succ_inj]
    have hsum : M' j.succ 0 * (-(M' 0 0)⁻¹ * (∑ r : Fin N, M' 0 r.succ * S'inv r m)) +
        ∑ r : Fin N, M' j.succ r.succ * S'inv r m = ∑ r : Fin N, S' j r * S'inv r m := by
      calc _ = ∑ r : Fin N, -(M' j.succ 0 * (M' 0 0)⁻¹ * M' 0 r.succ * S'inv r m) +
            ∑ r : Fin N, M' j.succ r.succ * S'inv r m := by
              congr 1; rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ = _ := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r _ ↦ by rw [hs' j r]; ring
    exact hsum.trans (hS'_entry j m)

/-- Uniform `O((1 + Im z)⁻¹)` decay constant for off-`(0, 0)` entries of `(M')⁻¹`. -/
noncomputable def m'InvDecayBound {N : ℕ} (k φ : ℝ) (c : Fin N → ℝ) : ℝ :=
  let B₀ := k / (1 - Real.exp (-φ))
  let B_row := ∑ r : Fin N, ‖(2 / (k + c0 k φ - c r) : ℝ)‖
  let B_col := ∑ s : Fin N, ‖(2 / (k + c s - c0 k φ) : ℝ)‖
  let B_S := (∑ j : Fin N, lyapScale k φ c j) *
    (∑ m : Fin N, (lyapScale k φ c m)⁻¹) * max 1 (muMin c)⁻¹
  max (B₀ * B_row * B_S) (max (B_S * B_col * B₀) B_S)

/-- Uniform `O(1)` entrywise bound constant for ALL entries of `(M')⁻¹` on `0 ≤ z.im`. -/
noncomputable def m'InvEntryBound {N : ℕ} (k φ : ℝ) (c : Fin N → ℝ) : ℝ :=
  let B₀ := k / (1 - Real.exp (-φ))
  let B_row := ∑ r : Fin N, ‖(2 / (k + c0 k φ - c r) : ℝ)‖
  let B_col := ∑ s : Fin N, ‖(2 / (k + c s - c0 k φ) : ℝ)‖
  let B_S := (∑ j : Fin N, lyapScale k φ c j) *
    (∑ m : Fin N, (lyapScale k φ c m)⁻¹) * max 1 (muMin c)⁻¹
  max (B₀ + B₀ ^ 2 * B_row * B_col * B_S) (m'InvDecayBound k φ c)

/-- Nonnegativity of `m'InvDecayBound`. -/
theorem m'InvDecayBound_nonneg {N : ℕ} {k φ : ℝ} {c : Fin N → ℝ}
    (hk : 0 < k) (hc_gap : ∀ j, k < |c j - c0 k φ|) : 0 ≤ m'InvDecayBound k φ c := by
  dsimp only [m'InvDecayBound]
  have hrho : 0 ≤ ∑ j : Fin N, lyapScale k φ c j :=
    Finset.sum_nonneg fun j _ ↦ (lyapScale_pos hk hc_gap j).le
  have hrhoi : 0 ≤ ∑ m : Fin N, (lyapScale k φ c m)⁻¹ :=
    Finset.sum_nonneg fun m _ ↦ inv_nonneg.mpr (lyapScale_pos hk hc_gap m).le
  exact le_max_of_le_right (le_max_of_le_right
    (mul_nonneg (mul_nonneg hrho hrhoi) (le_trans zero_le_one (le_max_left 1 _))))

/-- Nonnegativity of `m'InvEntryBound`. -/
theorem m'InvEntryBound_nonneg {N : ℕ} {k φ : ℝ} {c : Fin N → ℝ}
    (hk : 0 < k) (hc_gap : ∀ j, k < |c j - c0 k φ|) : 0 ≤ m'InvEntryBound k φ c :=
  le_max_of_le_right (m'InvDecayBound_nonneg hk hc_gap)

private lemma inv_add_mu_le_div {μ y : ℝ} (hμ : 0 < μ) (hy : 0 ≤ y) :
    (y + μ)⁻¹ ≤ max 1 μ⁻¹ / (1 + y) := by
  have h1 : 1 ≤ max 1 μ⁻¹ := le_max_left 1 μ⁻¹
  have h2 : 1 ≤ max 1 μ⁻¹ * μ :=
    (inv_mul_cancel₀ hμ.ne').symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right 1 μ⁻¹) hμ.le)
  rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma norm_s'C_inv_uniform_le {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) (j m : Fin N) :
    ‖(schurComplementZero (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t))⁻¹ j m‖ ≤
      ((∑ r : Fin N, lyapScale k φ c r) *
        (∑ r : Fin N, (lyapScale k φ c r)⁻¹) * max 1 (muMin c)⁻¹) / (1 + z.im) := by
  have h1 := norm_schurComplementZero_m'C_inv_apply_le ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t j m
  have h2 := inv_add_mu_le_div (muMin_pos hc_pos) hz
  have hnn1 : 0 ≤ ∑ r : Fin N, lyapScale k φ c r :=
    Finset.sum_nonneg fun r _ ↦ (lyapScale_pos hk hc_gap r).le
  have hnn2 : 0 ≤ ∑ r : Fin N, (lyapScale k φ c r)⁻¹ :=
    Finset.sum_nonneg fun r _ ↦ inv_nonneg.mpr (lyapScale_pos hk hc_gap r).le
  have hratio : lyapScale k φ c j / lyapScale k φ c m ≤
      (∑ r : Fin N, lyapScale k φ c r) * (∑ r : Fin N, (lyapScale k φ c r)⁻¹) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul
      (Finset.single_le_sum (fun r _ ↦ (lyapScale_pos hk hc_gap r).le) (Finset.mem_univ j))
      (Finset.single_le_sum (fun r _ ↦ inv_nonneg.mpr (lyapScale_pos hk hc_gap r).le)
        (Finset.mem_univ m))
      (inv_nonneg.mpr (lyapScale_pos hk hc_gap m).le) hnn1
  calc ‖(schurComplementZero (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t))⁻¹ j m‖
      ≤ (lyapScale k φ c j / lyapScale k φ c m) * (z.im + muMin c)⁻¹ := by
        simpa [div_eq_mul_inv] using h1
    _ ≤ ((∑ r : Fin N, lyapScale k φ c r) * (∑ r : Fin N, (lyapScale k φ c r)⁻¹)) *
          (max 1 (muMin c)⁻¹ / (1 + z.im)) :=
        mul_le_mul hratio h2 (inv_pos.mpr (add_pos_of_nonneg_of_pos hz (muMin_pos hc_pos))).le
          (mul_nonneg hnn1 hnn2)
    _ = _ := by ring

/-- Uniform `O((1 + Im z)⁻¹)` decay for every entry `(a, b) ≠ (0, 0)` of `(M')⁻¹`
on `0 ≤ z.im`. -/
theorem norm_m'C_inv_offZeroZero_le {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) {a b : Fin (N + 1)} (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖(multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t)⁻¹ a b‖ ≤
      m'InvDecayBound k φ c / (1 + z.im) := by
  let B₀ := k / (1 - Real.exp (-φ))
  let B_row := ∑ r : Fin N, ‖(2 / (k + c0 k φ - c r) : ℝ)‖
  let B_col := ∑ s : Fin N, ‖(2 / (k + c s - c0 k φ) : ℝ)‖
  let B_S := (∑ j : Fin N, lyapScale k φ c j) *
    (∑ m : Fin N, (lyapScale k φ c m)⁻¹) * max 1 (muMin c)⁻¹
  have h1e : 0 < 1 - Real.exp (-φ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hφ))
  have hB0_nn : 0 ≤ B₀ := div_nonneg hk.le h1e.le
  have hBc_nn : 0 ≤ B_col := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hBS_nn : 0 ≤ B_S := mul_nonneg (mul_nonneg
    (Finset.sum_nonneg fun j _ ↦ (lyapScale_pos hk hc_gap j).le)
    (Finset.sum_nonneg fun m _ ↦ inv_nonneg.mpr (lyapScale_pos hk hc_gap m).le))
    (le_trans zero_le_one (le_max_left 1 _))
  have hS'_bound := norm_s'C_inv_uniform_le ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t
  have h00_le := norm_m'00_inv_le (N := N) (c := c) (x₀ := x₀) ξ₀ hk hφ hz t
  rw [multiBreatherUnscaledMatM'C_inv_eq_block ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t]
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨m, rfl⟩
  · exact absurd rfl (hab.elim id id)
  · simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, norm_mul, norm_neg]
    have hsum_le : ‖∑ r : Fin N, multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 r.succ *
        (schurComplementZero (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t))⁻¹ r m‖ ≤
        B_row * (B_S / (1 + z.im)) :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun r _ ↦ by
        rw [norm_mul, m'0r_eq, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left (hS'_bound r m) (norm_nonneg _)).trans_eq
          (Finset.sum_mul _ _ _).symm
    calc _ ≤ B₀ * (B_row * (B_S / (1 + z.im))) := mul_le_mul h00_le hsum_le (norm_nonneg _) hB0_nn
      _ ≤ m'InvDecayBound k φ c / (1 + z.im) := by
          rw [show B₀ * (B_row * (B_S / (1 + z.im))) = (B₀ * B_row * B_S) / (1 + z.im) by ring]
          exact div_le_div_of_nonneg_right (le_max_left _ _) (by linarith)
  · simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, norm_mul, norm_neg]
    have hsum_le : ‖∑ s : Fin N,
        (schurComplementZero (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t))⁻¹ j s *
          multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t s.succ 0‖ ≤ (B_S / (1 + z.im)) * B_col :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun s _ ↦ by
        rw [norm_mul, m's0_eq, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (hS'_bound j s) (norm_nonneg _)).trans_eq
          (Finset.mul_sum _ _ _).symm
    calc _ ≤ ((B_S / (1 + z.im)) * B_col) * B₀ :=
          mul_le_mul hsum_le h00_le (norm_nonneg _)
            (mul_nonneg (div_nonneg hBS_nn (by linarith)) hBc_nn)
      _ ≤ m'InvDecayBound k φ c / (1 + z.im) := by
          rw [show (B_S / (1 + z.im)) * B_col * B₀ = (B_S * B_col * B₀) / (1 + z.im) by ring]
          exact div_le_div_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) (by linarith)
  · simp only [Matrix.of_apply, Fin.cases_succ]
    exact (hS'_bound j m).trans
      (div_le_div_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (by linarith))

/-- Uniform `O(1)` bound for ALL entries of `(M')⁻¹` on `0 ≤ z.im`. -/
theorem norm_m'C_inv_apply_le {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) (a b : Fin (N + 1)) :
    ‖(multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t)⁻¹ a b‖ ≤ m'InvEntryBound k φ c := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rcases eq_or_ne b 0 with rfl | hb0
    · let B₀ := k / (1 - Real.exp (-φ))
      let B_row := ∑ r : Fin N, ‖(2 / (k + c0 k φ - c r) : ℝ)‖
      let B_col := ∑ s : Fin N, ‖(2 / (k + c s - c0 k φ) : ℝ)‖
      let B_S := (∑ j : Fin N, lyapScale k φ c j) *
        (∑ m : Fin N, (lyapScale k φ c m)⁻¹) * max 1 (muMin c)⁻¹
      have h1e : 0 < 1 - Real.exp (-φ) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hφ))
      have hB0_nn : 0 ≤ B₀ := div_nonneg hk.le h1e.le
      have hBS_nn : 0 ≤ B_S := mul_nonneg (mul_nonneg
        (Finset.sum_nonneg fun j _ ↦ (lyapScale_pos hk hc_gap j).le)
        (Finset.sum_nonneg fun m _ ↦ inv_nonneg.mpr (lyapScale_pos hk hc_gap m).le))
        (le_trans zero_le_one (le_max_left 1 _))
      have h00_le := norm_m'00_inv_le (N := N) (c := c) (x₀ := x₀) ξ₀ hk hφ hz t
      have hS'_le : ∀ r s : Fin N,
          ‖(schurComplementZero (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t))⁻¹ r s‖ ≤ B_S :=
        fun r s ↦ (norm_s'C_inv_uniform_le ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t r s).trans
          (div_le_self hBS_nn (by linarith))
      have hquad_le : ‖∑ r : Fin N, ∑ s : Fin N,
          multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 r.succ *
            (schurComplementZero (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t))⁻¹ r s *
            multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t s.succ 0‖ ≤ B_row * B_col * B_S := by
        calc _ ≤ ∑ r : Fin N, ∑ s : Fin N,
              ‖(2 / (k + c0 k φ - c r) : ℝ)‖ * B_S * ‖(2 / (k + c s - c0 k φ) : ℝ)‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
              rw [norm_mul, norm_mul, m'0r_eq, m's0_eq, Complex.norm_real, Complex.norm_real]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS'_le r s)
                (norm_nonneg _)) (norm_nonneg _)
          _ = B_row * B_col * B_S := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
      rw [multiBreatherUnscaledMatM'C_inv_eq_block ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t]
      simp only [Matrix.of_apply, Fin.cases_zero]
      have hbr_nn : 0 ≤ B_row := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hbc_nn : 0 ≤ B_col := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      calc _ ≤ ‖(multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0)⁻¹‖ +
              ‖(multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0)⁻¹‖ *
              ‖∑ r : Fin N, ∑ s : Fin N,
                multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 r.succ *
                  (schurComplementZero (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t))⁻¹ r s *
                  multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t s.succ 0‖ *
              ‖(multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t 0 0)⁻¹‖ := by
            refine (norm_add_le _ _).trans (add_le_add le_rfl ?_); rw [norm_mul, norm_mul]
        _ ≤ B₀ + B₀ * (B_row * B_col * B_S) * B₀ := add_le_add h00_le
            (mul_le_mul (mul_le_mul h00_le hquad_le (norm_nonneg _) hB0_nn)
              h00_le (norm_nonneg _)
              (mul_nonneg hB0_nn (mul_nonneg (mul_nonneg hbr_nn hbc_nn) hBS_nn)))
        _ ≤ m'InvEntryBound k φ c := by
            rw [show B₀ + B₀ * (B_row * B_col * B_S) * B₀ =
              B₀ + B₀ ^ 2 * B_row * B_col * B_S by ring]; exact le_max_left _ _
    · exact (norm_m'C_inv_offZeroZero_le ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t
        (a := 0) (b := b) (Or.inr hb0)).trans
          ((div_le_self (m'InvDecayBound_nonneg hk hc_gap) (by linarith)).trans
            (le_max_right _ _))
  · exact (norm_m'C_inv_offZeroZero_le ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t
      (a := a) (b := b) (Or.inl ha0)).trans
        ((div_le_self (m'InvDecayBound_nonneg hk hc_gap) (by linarith)).trans (le_max_right _ _))

end Papers.arxiv_2312_10268

end
