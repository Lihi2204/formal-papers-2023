/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Bourin, Eun-Young Lee,
   "Diagonal and off-diagonal blocks of positive definite partitioned matrices",
   arXiv:2307.02034, https://arxiv.org/abs/2307.02034, DOI:
   https://doi.org/10.1016/j.laa.2023.12.012. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.UnitaryPolar
public import PaperLib.Analysis.Matrix.WeakLogMajorization

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Papers.arxiv_2307_02034.ClassicalBlockInequalities

/-!
# Sharp Block Operator Inequalities (Abstract `\eqref{abs1}` and Section 2)

Formalization of Abstract `\eqref{abs1}` and Section 2 of Jean-Christophe Bourin and Eun-Young Lee,
*Diagonal and off-diagonal blocks of positive definite partitioned matrices*
(`main.tex`, lines 61–67 and 184–346), over `[RCLike 𝕜]`
($\mathbb{R}$ or $\mathbb{C}$) and over `ℂ` where the complex imaginary unit is essential:

1. The `Fin 2` non-positivity remark for $X \circ X^*$ (line 208).
2. Weighted operator AGM identity and inequality (`\eqref{agm}`).
3. Theorem `\ref{mainThm}` (and Abstract `\eqref{abs1}`) for both $+$ and Hadamard $\circ$.
4. Equivalent eigenvalue inequalities (`\eqref{eig1}`, `\eqref{eig2}`) and dimension-general
   sharpness of the constant $1/4$ for all $n$ with $|n| \ge 2$, together with the explicit
   `Fin 2` equality witness `\eqref{niceex}` and the $\circ$ sharpness witness.
5. Corollary `\ref{corminus}` (both over `ℂ` with a symmetry and over `[RCLike 𝕜]` with a
   unitary, plus $1/4$ sharpness) and Corollary `\ref{cormean}`.
6. Joint intended-domain non-vacuity witnesses on non-diagonal, non-commuting $2 \times 2$ blocks.

## Main declarations

- `Papers.arxiv_2307_02034.exists_isHermitian_not_posSemidef_hadamard_conjTranspose_fin_two`
  (line 208 remark).
- `Papers.arxiv_2307_02034.PosSemidef.posSemidefGeometricMean_weighted_agm` (`\eqref{agm}`).
- `Papers.arxiv_2307_02034.PosSemidef.fromBlocks_abs_add_conjTranspose_le`
  (Theorem `\ref{mainThm}`, `+` case),
  `Papers.arxiv_2307_02034.PosSemidef.fromBlocks_abs_add_conjTranspose_le_unitary`
  (`\eqref{abs1}`), `Papers.arxiv_2307_02034.PosSemidef.fromBlocks_abs_hadamard_conjTranspose_le`
  (Theorem `\ref{mainThm}`, `⊙` case).
- `Papers.arxiv_2307_02034.exists_unitary_abs_add_conjTranspose_le_iff_eigenvalues₀`,
  `Papers.arxiv_2307_02034.PosSemidef.eigenvalues₀_abs_add_conjTranspose_sub_le`,
  `Papers.arxiv_2307_02034.PosSemidef.eigenvalues₀Ext_abs_add_conjTranspose_sub_le`
  (`\eqref{eig1}`).
- `Papers.arxiv_2307_02034.exists_unitary_abs_hadamard_conjTranspose_le_iff_eigenvalues₀`,
  `Papers.arxiv_2307_02034.PosSemidef.eigenvalues₀_abs_hadamard_conjTranspose_sub_le`,
  `Papers.arxiv_2307_02034.PosSemidef.eigenvalues₀Ext_abs_hadamard_conjTranspose_sub_le`
  (`\eqref{eig2}`).
- `Papers.arxiv_2307_02034.fin_two_niceex_equality` (`\eqref{niceex}` at `t = 1/2`),
  `Papers.arxiv_2307_02034.fin_two_hadamard_sharpness_equality`,
  `Papers.arxiv_2307_02034.not_fromBlocks_abs_add_conjTranspose_le_of_lt_quarter`,
  `Papers.arxiv_2307_02034.not_fromBlocks_abs_hadamard_conjTranspose_le_of_lt_quarter`.
- `Papers.arxiv_2307_02034.PosSemidef.fromBlocks_abs_sub_conjTranspose_le_complex`,
  `Papers.arxiv_2307_02034.PosSemidef.fromBlocks_abs_sub_conjTranspose_le`,
  `Papers.arxiv_2307_02034.not_fromBlocks_abs_sub_conjTranspose_le_of_lt_quarter`
  (Corollary `\ref{corminus}`).
- `Papers.arxiv_2307_02034.PosSemidef.fromBlocks_abs_add_conjTranspose_le_half_add`,
  `Papers.arxiv_2307_02034.PosSemidef.fromBlocks_abs_sub_conjTranspose_le_half_add_complex`,
  `Papers.arxiv_2307_02034.PosSemidef.fromBlocks_abs_sub_conjTranspose_le_half_add`
  (Corollary `\ref{cormean}`).
- `Papers.arxiv_2307_02034.exists_noncommuting_nondiagonal_fromBlocks_witness_fin_two`,
  `Papers.arxiv_2307_02034.exists_noncommuting_nondiagonal_fromBlocks_witness_fin_two_complex`.

## Source correspondence

Corresponds to `main.tex`, lines 61–67 and 184–346.

## Formalization Notes

None for the theorem statements as formalized over `[RCLike 𝕜]` and `ℂ`. Note two minor proof-prose
slips in `main.tex`:
- Line 245 states "(with $s = 1/4$)" when applying `\eqref{agm}`
  ($X \# Y \le s^{-1} X + (s / 4) Y$), which requires $s = 1$ to obtain $X + \frac{1}{4} Y$
  ($s = 1/4$ gives $4 X + \frac{1}{16} Y$).
- Line 334 states that if $X$ has real entries then so does $V_{-}$ defined via
  $i X - i X^* = V_{-} |X - X^*|$; for real $X = E_{0,1}$, $|X - X^{\mathsf{T}}| = I_2$ and
  $V_{-} = i(X - X^{\mathsf{T}})$ is purely imaginary. Over `ℂ`, Corollary `\ref{corminus}` holds
  verbatim with `V.IsSymmetry`; over `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`), it holds with
  `V ∈ unitaryGroup n 𝕜` by adding the congruence by `fromBlocks 0 (-1) 1 0`.
-/

public section

noncomputable section

open Filter Finset Module Set Topology
open scoped BigOperators ComplexOrder MatrixOrder ENNReal

namespace Papers.arxiv_2307_02034

open Matrix

/-! ### Private Helpers -/

section PrivateHelpers

variable {𝕜 n : Type*} [RCLike 𝕜]

private lemma isHermitian_real_smul {A : Matrix n n 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).IsHermitian := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  simpa using hA.smul (by simp : star (c : 𝕜) = (c : 𝕜))

private lemma unitary_conj_smul [Fintype n] (U : Matrix n n 𝕜)
    (c : ℝ) (Q : Matrix n n 𝕜) :
    U * (c • Q) * Uᴴ = c • (U * Q * Uᴴ) := by
  classical
  rw [Matrix.mul_smul, Matrix.smul_mul]

private lemma le_add_iff_sub_le (P Q R : Matrix n n 𝕜) :
    P ≤ Q + R ↔ P - Q ≤ R := by
  rw [Matrix.le_iff, Matrix.le_iff]
  have hsub : (Q + R) - P = R - (P - Q) := by abel
  rw [hsub]

private lemma eigenvalues₀_real_smul [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (j : Fin (Fintype.card n)) :
    (isHermitian_real_smul hA c).eigenvalues₀ j = c * hA.eigenvalues₀ j := by
  rw [← eigenvalues₀Ext_eq_eigenvalues₀ (isHermitian_real_smul hA c) j.isLt,
    ← eigenvalues₀Ext_eq_eigenvalues₀ hA j.isLt, eigenvalues₀Ext_smul_of_nonneg A hc j.val]

private lemma exists_unitary_abs_le_add_quarter_iff_eigenvalues₀ [Fintype n] [DecidableEq n]
    {T : Matrix n n 𝕜} (hT : T.IsHermitian) (H : Matrix n n 𝕜) :
    (∃ U ∈ unitaryGroup n 𝕜, CFC.abs H ≤ T + (1 / 4 : ℝ) • (U * T * Uᴴ)) ↔
      ∀ j : Fin (Fintype.card n),
        ((isHermitian_abs H).sub hT).eigenvalues₀ j ≤ (1 / 4 : ℝ) * hT.eigenvalues₀ j := by
  have hQ : ((1 / 4 : ℝ) • T).IsHermitian := isHermitian_real_smul hT (1 / 4)
  have hP : (CFC.abs H - T).IsHermitian := (isHermitian_abs H).sub hT
  have heqv : (∃ U ∈ unitaryGroup n 𝕜, CFC.abs H ≤ T + (1 / 4 : ℝ) • (U * T * Uᴴ)) ↔
      ∃ U ∈ unitaryGroup n 𝕜, CFC.abs H - T ≤ U * ((1 / 4 : ℝ) • T) * Uᴴ := by
    refine exists_congr fun U ↦ and_congr_right fun _ ↦ ?_
    rw [le_add_iff_sub_le, unitary_conj_smul]
  rw [heqv]
  constructor
  · rintro ⟨U, hU, hle⟩ j
    have h1 := ((exists_unitary_le_conj_of_eigenvalues₀_le hP hQ).mpr ⟨U, hU, hle⟩) j
    rwa [eigenvalues₀_real_smul hT (by norm_num : (0 : ℝ) ≤ 1 / 4) j] at h1
  · intro hj
    refine (exists_unitary_le_conj_of_eigenvalues₀_le hP hQ).mp fun j ↦ ?_
    rw [eigenvalues₀_real_smul hT (by norm_num : (0 : ℝ) ≤ 1 / 4) j]
    exact hj j

private lemma posSemidef_single_diag [DecidableEq n] (k : n) {r : ℝ} (hr : 0 ≤ r) :
    (Matrix.single k k (r : 𝕜)).PosSemidef := by
  have heq : Matrix.single k k (r : 𝕜) = diagonal (fun i : n ↦ if i = k then (r : 𝕜) else 0) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik, Ne.symm hik]
    · simp only [Matrix.single_apply, diagonal_apply_ne _ hij]
      split_ifs with h
      · exact absurd (h.1.symm.trans h.2) hij
      · rfl
  rw [heq]
  refine PosSemidef.diagonal fun i ↦ ?_
  split_ifs
  · exact RCLike.nonneg_iff.mpr ⟨by simp [hr], by simp⟩
  · simp

private lemma isHermitian_hadamard_conjTranspose_self (X : Matrix n n 𝕜) :
    (X ⊙ Xᴴ).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, hadamard_apply, star_mul]

private lemma posSemidef_fromBlocks_inl {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) : A.PosSemidef := by
  have heq : A = (Matrix.fromBlocks A X Xᴴ B).submatrix Sum.inl Sum.inl := by ext i j; rfl
  rw [heq]
  exact hM.submatrix Sum.inl

private lemma posSemidef_fromBlocks_inr {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) : B.PosSemidef := by
  have heq : B = (Matrix.fromBlocks A X Xᴴ B).submatrix Sum.inr Sum.inr := by ext i j; rfl
  rw [heq]
  exact hM.submatrix Sum.inr

private lemma posSemidef_fromBlocks_add_diag {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) : (A + B).PosSemidef :=
  (posSemidef_fromBlocks_inl hM).add (posSemidef_fromBlocks_inr hM)

private lemma fromBlocks_hermitian_abs_le_geometricMean_and_quarter [Fintype n] [DecidableEq n]
    {T H : Matrix n n 𝕜} (hT : T.PosSemidef) (hH : H.IsHermitian)
    (hblk : (Matrix.fromBlocks T H H T).PosSemidef) :
    ∃ V : Matrix n n 𝕜, V.IsSymmetry ∧
      CFC.abs H ≤ posSemidefGeometricMean T (V * T * V) ∧
      CFC.abs H ≤ T + (1 / 4 : ℝ) • (V * T * V) := by
  obtain ⟨V, hV_symm, -, hVH⟩ := hH.exists_isSymmetry_mul_abs_eq
  have hblk_abs := hV_symm.fromBlocks_abs_of_hermitian hblk hH hVH
  have hVTV : (V * T * V).PosSemidef := hV_symm.conj_posSemidef hT
  have hgm : CFC.abs H ≤ posSemidefGeometricMean T (V * T * V) :=
    hT.le_posSemidefGeometricMean_of_fromBlocks hVTV (isHermitian_abs H) hblk_abs
  have hagm : posSemidefGeometricMean T (V * T * V) ≤ T + (1 / 4 : ℝ) • (V * T * V) := by
    have h := hT.posSemidefGeometricMean_le_weighted_add hVTV one_pos
    simpa only [inv_one, one_smul] using h
  exact ⟨V, hV_symm, hgm, hgm.trans hagm⟩

private lemma exists_distinct_indices_of_two_le_card [Fintype n] (hn : 2 ≤ Fintype.card n) :
    ∃ i₀ i₁ : n, i₀ ≠ i₁ :=
  Fintype.one_lt_card_iff.mp (lt_of_lt_of_le (by norm_num) hn)

private lemma not_single_sum_le_add_smul_unitary_conj [Fintype n] [DecidableEq n]
    {i₀ i₁ : n} (hne : i₀ ≠ i₁) {c : ℝ} (hc : c < 1 / 4) :
    let H : Matrix n n 𝕜 := Matrix.single i₀ i₀ 1 + Matrix.single i₁ i₁ 1
    let S : Matrix n n 𝕜 := Matrix.single i₀ i₀ (1 / 2 : 𝕜) + Matrix.single i₁ i₁ 2
    ∀ V ∈ unitaryGroup n 𝕜, ¬ (H ≤ S + c • (V * S * Vᴴ)) := by
  intro H S V hV hle
  have hS_psd : S.PosSemidef := by
    have h12 : ((1 / 2 : ℝ) : 𝕜) = (1 / 2 : 𝕜) := by push_cast; rfl
    have h2 : ((2 : ℝ) : 𝕜) = (2 : 𝕜) := by push_cast; rfl
    simpa only [S, h12, h2] using
      (posSemidef_single_diag (𝕜 := 𝕜) i₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)).add
        (posSemidef_single_diag (𝕜 := 𝕜) i₁ (by norm_num : (0 : ℝ) ≤ 2))
  have hS_le_two : S ≤ (2 : ℝ) • (1 : Matrix n n 𝕜) := by
    rw [Matrix.le_iff]
    have hdiff : (2 : ℝ) • (1 : Matrix n n 𝕜) - S = diagonal (fun i : n ↦
        if i = i₀ then ((3 / 2 : ℝ) : 𝕜) else if i = i₁ then 0 else ((2 : ℝ) : 𝕜)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases h0 : i = i₀ <;> by_cases h1 : i = i₁
        · exact absurd (h0.symm.trans h1) hne
        · simp only [Matrix.sub_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜),
            smul_eq_mul, Matrix.one_apply_eq, mul_one, S, Matrix.add_apply, Matrix.single_apply,
            diagonal_apply_eq, h0, Ne.symm hne, and_self, ↓reduceIte, add_zero]
          push_cast; norm_num
        · simp only [Matrix.sub_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜),
            smul_eq_mul, Matrix.one_apply_eq, mul_one, S, Matrix.add_apply, Matrix.single_apply,
            diagonal_apply_eq, h1, hne, Ne.symm hne, and_self, ↓reduceIte, zero_add]
          push_cast; norm_num
        · simp only [Matrix.sub_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜),
            smul_eq_mul, Matrix.one_apply_eq, mul_one, S, Matrix.add_apply, Matrix.single_apply,
            diagonal_apply_eq, h0, h1, Ne.symm h0, Ne.symm h1, and_self, ↓reduceIte, add_zero,
            sub_zero]
      · simp only [Matrix.sub_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜),
          smul_eq_mul, Matrix.one_apply_ne hij, mul_zero, zero_sub, S, Matrix.add_apply,
          Matrix.single_apply, diagonal_apply_ne _ hij]
        by_cases h0 : i₀ = i ∧ i₀ = j
        · exact absurd (h0.1.symm.trans h0.2) hij
        · by_cases h1 : i₁ = i ∧ i₁ = j
          · exact absurd (h1.1.symm.trans h1.2) hij
          · simp [h0, h1]
    rw [hdiff]
    refine PosSemidef.diagonal fun i ↦ ?_
    split_ifs
    · exact RCLike.nonneg_iff.mpr ⟨by rw [RCLike.ofReal_re]; norm_num, RCLike.ofReal_im _⟩
    · simp
    · exact RCLike.nonneg_iff.mpr ⟨by rw [RCLike.ofReal_re]; norm_num, RCLike.ofReal_im _⟩
  have hVSV_psd : (V * S * Vᴴ).PosSemidef := hS_psd.mul_mul_conjTranspose_same V
  have hVV : V * Vᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV
  have hVSV_le_two : V * S * Vᴴ ≤ (2 : ℝ) • (1 : Matrix n n 𝕜) := by
    rw [Matrix.le_iff] at hS_le_two ⊢
    have hsub : (2 : ℝ) • (1 : Matrix n n 𝕜) - V * S * Vᴴ =
        V * ((2 : ℝ) • (1 : Matrix n n 𝕜) - S) * Vᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV]
    rw [hsub]
    exact hS_le_two.mul_mul_conjTranspose_same V
  have hupper : S + c • (V * S * Vᴴ) ≤ S + (2 * max c 0 : ℝ) • (1 : Matrix n n 𝕜) := by
    refine add_le_add_right ?_ S
    rcases le_or_gt c 0 with hc0 | hc0
    · rw [max_eq_right hc0, mul_zero, zero_smul, Matrix.le_iff, zero_sub,
        ← neg_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact hVSV_psd.smul (RCLike.nonneg_iff.mpr ⟨by simp; linarith, by simp⟩)
    · rw [max_eq_left hc0.le, mul_comm (2 : ℝ) c, ← smul_smul]
      exact smul_le_smul_of_nonneg_left hVSV_le_two hc0.le
  have hH_le := hle.trans hupper
  have hdiff_psd : ((S + (2 * max c 0 : ℝ) • (1 : Matrix n n 𝕜)) - H).PosSemidef :=
    Matrix.le_iff.mp hH_le
  have hdiag := hdiff_psd.diag_nonneg (i := i₀)
  have hs0 : S i₀ i₀ = (1 / 2 : 𝕜) := by
    simp [S, hne.symm]
  have hh0 : H i₀ i₀ = 1 := by
    simp [H, hne.symm]
  have hval : ((S + (2 * max c 0 : ℝ) • (1 : Matrix n n 𝕜)) - H) i₀ i₀ =
      (((1 / 2 + 2 * max c 0 - 1 : ℝ) : 𝕜)) := by
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hs0, hh0,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, Matrix.one_apply_eq, mul_one]
    push_cast; ring
  rw [hval, RCLike.nonneg_iff] at hdiag
  have hre : 0 ≤ 1 / 2 + 2 * max c 0 - 1 := by simpa only [RCLike.ofReal_re] using hdiag.1
  rcases le_or_gt c 0 with hc0 | hc0
  · rw [max_eq_right hc0] at hre; linarith
  · rw [max_eq_left hc0.le] at hre; linarith

end PrivateHelpers

/-! ### Section 2: Sharp Inequalities for Blocks of Positive Matrices and Abstract `\eqref{abs1}` -/

section Section2

variable {𝕜 n : Type*} [RCLike 𝕜]

/-- **Line 208 remark**: for the `Fin 2` Hermitian matrix `X = [[0, 1], [1, 0]]`, the Schur
square `X ⊙ Xᴴ` is not positive semidefinite. -/
theorem exists_isHermitian_not_posSemidef_hadamard_conjTranspose_fin_two :
    let X : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    X.IsHermitian ∧ ¬ (X ⊙ Xᴴ).PosSemidef := by
  intro X
  have hX : X.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  refine ⟨hX, fun hpsd ↦ ?_⟩
  let v : Fin 2 → 𝕜 := ![1, -1]
  have hnn := hpsd.dotProduct_mulVec_nonneg v
  have hval : star v ⬝ᵥ (X ⊙ Xᴴ) *ᵥ v = (-2 : 𝕜) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, hadamard_apply, conjTranspose_apply,
      Pi.star_apply, X, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.of_apply]
    norm_num
  rw [hval, RCLike.nonneg_iff] at hnn
  have hre : (0 : ℝ) ≤ -2 := by simpa using hnn.1
  linarith

variable [Fintype n] [DecidableEq n]

/-- **Weighted operator AGM inequality** (`\eqref{agm}`): for positive semidefinite matrices
`X, Y : Matrix n n 𝕜` and any `s > 0`,
`X # Y = ((2 * s⁻¹) • X) # ((2⁻¹ * s) • Y) ≤ s⁻¹ • X + (s / 4) • Y`. -/
theorem PosSemidef.posSemidefGeometricMean_weighted_agm {X Y : Matrix n n 𝕜}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) {s : ℝ} (hs : 0 < s) :
    posSemidefGeometricMean X Y =
        posSemidefGeometricMean ((2 * s⁻¹) • X) ((2⁻¹ * s) • Y) ∧
      posSemidefGeometricMean X Y ≤ s⁻¹ • X + (s / 4) • Y := by
  refine ⟨?_, hX.posSemidefGeometricMean_le_weighted_add hY hs⟩
  rw [hX.posSemidefGeometricMean_smul hY (by positivity) (by positivity),
    show (2 * s⁻¹) * (2⁻¹ * s) = 1 by field_simp [hs.ne'], Real.sqrt_one, one_smul]

/-- **Theorem `\ref{mainThm}` (`+` case)**: if `[[A, X], [Xᴴ, B]]` is positive semidefinite,
then there exists a symmetry matrix `V` (`V.IsSymmetry`) such that
`|X + Xᴴ| ≤ (A + B) # (V * (A + B) * V)` and
`|X + Xᴴ| ≤ (A + B) + (1 / 4) • (V * (A + B) * V)`. -/
theorem PosSemidef.fromBlocks_abs_add_conjTranspose_le {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ∃ V : Matrix n n 𝕜, V.IsSymmetry ∧
      CFC.abs (X + Xᴴ) ≤ posSemidefGeometricMean (A + B) (V * (A + B) * V) ∧
      CFC.abs (X + Xᴴ) ≤ (A + B) + (1 / 4 : ℝ) • (V * (A + B) * V) := by
  have hH : (X + Xᴴ).IsHermitian := by
    simp [IsHermitian, add_comm]
  exact fromBlocks_hermitian_abs_le_geometricMean_and_quarter
    (posSemidef_fromBlocks_add_diag hM) hH hM.fromBlocks_add_rev

/-- **Abstract `\eqref{abs1}` (unitary form)**: if `[[A, X], [Xᴴ, B]]` is positive semidefinite,
then there exists a unitary matrix `V ∈ unitaryGroup n 𝕜` such that
`|X + Xᴴ| ≤ (A + B) + (1 / 4) • (V * (A + B) * Vᴴ)`. -/
theorem PosSemidef.fromBlocks_abs_add_conjTranspose_le_unitary {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ∃ V ∈ unitaryGroup n 𝕜,
      CFC.abs (X + Xᴴ) ≤ (A + B) + (1 / 4 : ℝ) • (V * (A + B) * Vᴴ) := by
  obtain ⟨V, hV, -, hle⟩ := (PosSemidef.fromBlocks_abs_add_conjTranspose_le hM)
  exact ⟨V, hV.mem_unitaryGroup, by simpa only [hV.conjTranspose_eq] using hle⟩

/-- **Theorem `\ref{mainThm}` (`⊙` case)**: if `[[A, X], [Xᴴ, B]]` is positive semidefinite,
then there exists a symmetry matrix `V` (`V.IsSymmetry`) such that
`|X ⊙ Xᴴ| ≤ (A ⊙ B) # (V * (A ⊙ B) * V)` and
`|X ⊙ Xᴴ| ≤ (A ⊙ B) + (1 / 4) • (V * (A ⊙ B) * V)`. -/
theorem PosSemidef.fromBlocks_abs_hadamard_conjTranspose_le {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ∃ V : Matrix n n 𝕜, V.IsSymmetry ∧
      CFC.abs (X ⊙ Xᴴ) ≤ posSemidefGeometricMean (A ⊙ B) (V * (A ⊙ B) * V) ∧
      CFC.abs (X ⊙ Xᴴ) ≤ (A ⊙ B) + (1 / 4 : ℝ) • (V * (A ⊙ B) * V) :=
  fromBlocks_hermitian_abs_le_geometricMean_and_quarter
    ((posSemidef_fromBlocks_inl hM).hadamard (posSemidef_fromBlocks_inr hM))
    (isHermitian_hadamard_conjTranspose_self X) hM.fromBlocks_hadamard_rev

/-- **Equivalence for `\eqref{eig1}`**: when `A + B` is Hermitian, the existence of a unitary
matrix `U ∈ unitaryGroup n 𝕜` with `|X + Xᴴ| ≤ (A + B) + (1 / 4) • (U * (A + B) * Uᴴ)` is
equivalent to the eigenvalue inequality
`λ_j(|X + Xᴴ| - (A + B)) ≤ (1 / 4) * λ_j(A + B)` for all `j : Fin (Fintype.card n)`. -/
theorem exists_unitary_abs_add_conjTranspose_le_iff_eigenvalues₀ {A B X : Matrix n n 𝕜}
    (hsum : (A + B).IsHermitian) :
    (∃ U ∈ unitaryGroup n 𝕜,
        CFC.abs (X + Xᴴ) ≤ (A + B) + (1 / 4 : ℝ) • (U * (A + B) * Uᴴ)) ↔
      ∀ j : Fin (Fintype.card n),
        ((isHermitian_abs (X + Xᴴ)).sub hsum).eigenvalues₀ j ≤ (1 / 4 : ℝ) * hsum.eigenvalues₀ j :=
  exists_unitary_abs_le_add_quarter_iff_eigenvalues₀ hsum (X + Xᴴ)

/-- **Eigenvalue inequality `\eqref{eig1}`**: if `[[A, X], [Xᴴ, B]]` is positive semidefinite,
then `λ_j(|X + Xᴴ| - (A + B)) ≤ (1 / 4) * λ_j(A + B)` for every `j : Fin (Fintype.card n)`. -/
theorem PosSemidef.eigenvalues₀_abs_add_conjTranspose_sub_le {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef)
    (hsub : (CFC.abs (X + Xᴴ) - (A + B)).IsHermitian) (hsum : (A + B).IsHermitian)
    (j : Fin (Fintype.card n)) :
    hsub.eigenvalues₀ j ≤ (1 / 4 : ℝ) * hsum.eigenvalues₀ j := by
  obtain ⟨U, hU, hle⟩ := (PosSemidef.fromBlocks_abs_add_conjTranspose_le_unitary hM)
  exact ((exists_unitary_abs_add_conjTranspose_le_iff_eigenvalues₀ hsum).mp ⟨U, hU, hle⟩) j

/-- **Zero-extended eigenvalue inequality `\eqref{eig1}`**: if `[[A, X], [Xᴴ, B]]` is positive
semidefinite, then `eigenvalues₀Ext (|X + Xᴴ| - (A + B)) j ≤ (1 / 4) * eigenvalues₀Ext (A + B) j`
for every `j : ℕ`. -/
theorem PosSemidef.eigenvalues₀Ext_abs_add_conjTranspose_sub_le {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) (j : ℕ) :
    eigenvalues₀Ext (CFC.abs (X + Xᴴ) - (A + B)) j ≤ (1 / 4 : ℝ) * eigenvalues₀Ext (A + B) j := by
  have hsum : (A + B).IsHermitian := (posSemidef_fromBlocks_add_diag hM).isHermitian
  have hsub : (CFC.abs (X + Xᴴ) - (A + B)).IsHermitian := (isHermitian_abs (X + Xᴴ)).sub hsum
  rcases lt_or_ge j (Fintype.card n) with hj | hj
  · rw [eigenvalues₀Ext_eq_eigenvalues₀ hsub hj, eigenvalues₀Ext_eq_eigenvalues₀ hsum hj]
    exact (PosSemidef.eigenvalues₀_abs_add_conjTranspose_sub_le hM) hsub hsum ⟨j, hj⟩
  · rw [eigenvalues₀Ext_of_le _ hj, eigenvalues₀Ext_of_le _ hj, mul_zero]

/-- **Equivalence for `\eqref{eig2}`**: when `A ⊙ B` is Hermitian, the existence of a unitary
matrix `U ∈ unitaryGroup n 𝕜` with `|X ⊙ Xᴴ| ≤ (A ⊙ B) + (1 / 4) • (U * (A ⊙ B) * Uᴴ)` is
equivalent to the eigenvalue inequality
`λ_j(|X ⊙ Xᴴ| - A ⊙ B) ≤ (1 / 4) * λ_j(A ⊙ B)` for all `j : Fin (Fintype.card n)`. -/
theorem exists_unitary_abs_hadamard_conjTranspose_le_iff_eigenvalues₀ {A B X : Matrix n n 𝕜}
    (hhad : (A ⊙ B).IsHermitian) :
    (∃ U ∈ unitaryGroup n 𝕜,
        CFC.abs (X ⊙ Xᴴ) ≤ (A ⊙ B) + (1 / 4 : ℝ) • (U * (A ⊙ B) * Uᴴ)) ↔
      ∀ j : Fin (Fintype.card n),
        ((isHermitian_abs (X ⊙ Xᴴ)).sub hhad).eigenvalues₀ j ≤ (1 / 4 : ℝ) * hhad.eigenvalues₀ j :=
  exists_unitary_abs_le_add_quarter_iff_eigenvalues₀ hhad (X ⊙ Xᴴ)

/-- **Eigenvalue inequality `\eqref{eig2}`**: if `[[A, X], [Xᴴ, B]]` is positive semidefinite,
then `λ_j(|X ⊙ Xᴴ| - A ⊙ B) ≤ (1 / 4) * λ_j(A ⊙ B)` for every `j : Fin (Fintype.card n)`. -/
theorem PosSemidef.eigenvalues₀_abs_hadamard_conjTranspose_sub_le {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef)
    (hsub : (CFC.abs (X ⊙ Xᴴ) - A ⊙ B).IsHermitian) (hhad : (A ⊙ B).IsHermitian)
    (j : Fin (Fintype.card n)) :
    hsub.eigenvalues₀ j ≤ (1 / 4 : ℝ) * hhad.eigenvalues₀ j := by
  obtain ⟨V, hV, -, hle⟩ := (PosSemidef.fromBlocks_abs_hadamard_conjTranspose_le hM)
  have hle' : CFC.abs (X ⊙ Xᴴ) ≤ A ⊙ B + (1 / 4 : ℝ) • (V * (A ⊙ B) * Vᴴ) := by
    simpa only [hV.conjTranspose_eq] using hle
  exact ((exists_unitary_abs_hadamard_conjTranspose_le_iff_eigenvalues₀ hhad).mp
    ⟨V, hV.mem_unitaryGroup, hle'⟩) j

/-- **Zero-extended eigenvalue inequality `\eqref{eig2}`**: if `[[A, X], [Xᴴ, B]]` is positive
semidefinite, then `eigenvalues₀Ext (|X ⊙ Xᴴ| - A ⊙ B) j ≤ (1 / 4) * eigenvalues₀Ext (A ⊙ B) j`
for every `j : ℕ`. -/
theorem PosSemidef.eigenvalues₀Ext_abs_hadamard_conjTranspose_sub_le {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) (j : ℕ) :
    eigenvalues₀Ext (CFC.abs (X ⊙ Xᴴ) - A ⊙ B) j ≤ (1 / 4 : ℝ) * eigenvalues₀Ext (A ⊙ B) j := by
  have hhad : (A ⊙ B).IsHermitian :=
    ((posSemidef_fromBlocks_inl hM).hadamard (posSemidef_fromBlocks_inr hM)).isHermitian
  have hsub : (CFC.abs (X ⊙ Xᴴ) - A ⊙ B).IsHermitian := (isHermitian_abs (X ⊙ Xᴴ)).sub hhad
  rcases lt_or_ge j (Fintype.card n) with hj | hj
  · rw [eigenvalues₀Ext_eq_eigenvalues₀ hsub hj, eigenvalues₀Ext_eq_eigenvalues₀ hhad hj]
    exact (PosSemidef.eigenvalues₀_abs_hadamard_conjTranspose_sub_le hM) hsub hhad ⟨j, hj⟩
  · rw [eigenvalues₀Ext_of_le _ hj, eigenvalues₀Ext_of_le _ hj, mul_zero]

/-! ### Sharpness and Extremal `Fin 2` Witnesses -/

section EmbeddedSharpness

omit [Fintype n] in
private lemma niceex_embedded_posSemidef [Finite n] {i₀ i₁ : n} {t : ℝ} (ht : 0 < t) :
    let A : Matrix n n 𝕜 := Matrix.single i₀ i₀ (t : 𝕜)
    let B : Matrix n n 𝕜 := Matrix.single i₁ i₁ ((t⁻¹ : ℝ) : 𝕜)
    let X : Matrix n n 𝕜 := Matrix.single i₀ i₁ 1
    (Matrix.fromBlocks A X Xᴴ B).PosSemidef := by
  intro A B X
  let c₁ : Matrix n Unit 𝕜 := Matrix.single i₀ () (Real.sqrt t : 𝕜)
  let c₂ : Matrix n Unit 𝕜 := Matrix.single i₁ () ((Real.sqrt t)⁻¹ : 𝕜)
  let c : Matrix (n ⊕ n) Unit 𝕜 := Matrix.fromRows c₁ c₂
  have hsq : (Real.sqrt t : 𝕜) * (Real.sqrt t : 𝕜) = (t : 𝕜) := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt ht.le]
  have hinv : ((Real.sqrt t)⁻¹ : 𝕜) * ((Real.sqrt t)⁻¹ : 𝕜) = ((t⁻¹ : ℝ) : 𝕜) := by
    rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← mul_inv, Real.mul_self_sqrt ht.le]
  have hmul : (Real.sqrt t : 𝕜) * ((Real.sqrt t)⁻¹ : 𝕜) = 1 := by
    rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne', RCLike.ofReal_one]
  have hmul' : ((Real.sqrt t)⁻¹ : 𝕜) * (Real.sqrt t : 𝕜) = 1 := by
    rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr ht).ne', RCLike.ofReal_one]
  have hc₁h : c₁ᴴ = Matrix.single () i₀ (Real.sqrt t : 𝕜) := by
    simp [c₁, conjTranspose_single]
  have hc₂h : c₂ᴴ = Matrix.single () i₁ ((Real.sqrt t)⁻¹ : 𝕜) := by
    simp [c₂, conjTranspose_single]
  have hcc : c * cᴴ = Matrix.fromBlocks A X Xᴴ B := by
    rw [show c = Matrix.fromRows c₁ c₂ from rfl, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromRows_mul_fromCols]
    simp only [c₁, c₂, hc₁h, hc₂h, Matrix.single_mul_single_same, hsq, hinv, hmul, hmul',
      A, B, X, conjTranspose_single, star_one]
  rw [← hcc]
  exact posSemidef_self_mul_conjTranspose c

private lemma abs_single_add_smul_eq {i₀ i₁ : n} (hne : i₀ ≠ i₁) {s : 𝕜} (hs : star s * s = 1) :
    CFC.abs (Matrix.single i₀ i₁ (1 : 𝕜) + s • Matrix.single i₁ i₀ (1 : 𝕜)) =
      Matrix.single i₀ i₀ 1 + Matrix.single i₁ i₁ 1 := by
  let Z : Matrix n n 𝕜 := Matrix.single i₀ i₁ (1 : 𝕜) + s • Matrix.single i₁ i₀ (1 : 𝕜)
  let P : Matrix n n 𝕜 := Matrix.single i₀ i₀ (1 : 𝕜) + Matrix.single i₁ i₁ (1 : 𝕜)
  have hP_eq : P = diagonal (fun i : n ↦ if i = i₀ ∨ i = i₁ then (1 : 𝕜) else 0) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i = i₀ <;> by_cases h1 : i = i₁ <;>
        simp [P, h0, h1, Ne.symm, hne, hne.symm]
    · simp only [P, Matrix.add_apply, Matrix.single_apply, diagonal_apply_ne _ hij]
      by_cases h0 : i₀ = i ∧ i₀ = j
      · exact absurd (h0.1.symm.trans h0.2) hij
      · by_cases h1 : i₁ = i ∧ i₁ = j
        · exact absurd (h1.1.symm.trans h1.2) hij
        · simp [h0, h1]
  have hP_psd : P.PosSemidef := by
    rw [hP_eq]
    exact PosSemidef.diagonal fun i ↦ by split_ifs <;> simp
  have hPP : P * P = P := by
    rw [hP_eq, diagonal_mul_diagonal]
    congr 1; ext i; split_ifs <;> simp
  have hZZ : Zᴴ * Z = P := by
    have hZh : Zᴴ = Matrix.single i₁ i₀ (1 : 𝕜) + (star s) • Matrix.single i₀ i₁ (1 : 𝕜) := by
      simp [Z, conjTranspose_add, conjTranspose_single]
    rw [hZh]
    simp only [Z, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hne,
      Matrix.single_mul_single_of_ne _ _ _ _ hne.symm, mul_one, smul_zero, zero_add, add_zero]
    rw [mul_comm s (star s), hs, one_smul, add_comm]
  exact (hP_psd.eq_abs_of_mul_self_eq (hPP.trans hZZ.symm)).symm

private lemma niceex_abs_add_eq {i₀ i₁ : n} (hne : i₀ ≠ i₁) :
    let X : Matrix n n 𝕜 := Matrix.single i₀ i₁ 1
    CFC.abs (X + Xᴴ) = Matrix.single i₀ i₀ 1 + Matrix.single i₁ i₁ 1 := by
  intro X
  have hX : X + Xᴴ = Matrix.single i₀ i₁ (1 : 𝕜) + (1 : 𝕜) • Matrix.single i₁ i₀ 1 := by
    simp [X, conjTranspose_single]
  rw [hX]
  exact abs_single_add_smul_eq hne (by simp)

private lemma niceex_abs_sub_eq {i₀ i₁ : n} (hne : i₀ ≠ i₁) :
    let X : Matrix n n 𝕜 := Matrix.single i₀ i₁ 1
    CFC.abs (X - Xᴴ) = Matrix.single i₀ i₀ 1 + Matrix.single i₁ i₁ 1 := by
  intro X
  have hX : X - Xᴴ = Matrix.single i₀ i₁ (1 : 𝕜) + (-1 : 𝕜) • Matrix.single i₁ i₀ 1 := by
    simp [X, conjTranspose_single, sub_eq_add_neg]
  rw [hX]
  exact abs_single_add_smul_eq hne (by simp)

omit [Fintype n] in
private lemma hadamard_sharpness_embedded_posSemidef [Finite n] {i₀ i₁ : n} :
    let A : Matrix n n 𝕜 :=
      Matrix.single i₀ i₀ ((Real.sqrt 2 : 𝕜)⁻¹) + Matrix.single i₁ i₁ (Real.sqrt 2 : 𝕜)
    let X : Matrix n n 𝕜 := Matrix.single i₀ i₁ 1 + Matrix.single i₁ i₀ 1
    (Matrix.fromBlocks A X Xᴴ A).PosSemidef := by
  intro A X
  let a : ℝ := Real.sqrt (Real.sqrt 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have ha_sq : (a : 𝕜) * (a : 𝕜) = (Real.sqrt 2 : 𝕜) := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg 2)]
  have hainv_sq : ((a⁻¹ : ℝ) : 𝕜) * ((a⁻¹ : ℝ) : 𝕜) = (Real.sqrt 2 : 𝕜)⁻¹ := by
    rw [← RCLike.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg 2), RCLike.ofReal_inv]
  have hainv_a : ((a⁻¹ : ℝ) : 𝕜) * (a : 𝕜) = 1 := by
    rw [← RCLike.ofReal_mul, inv_mul_cancel₀ ha_pos.ne', RCLike.ofReal_one]
  have ha_ainv : (a : 𝕜) * ((a⁻¹ : ℝ) : 𝕜) = 1 := by
    rw [← RCLike.ofReal_mul, mul_inv_cancel₀ ha_pos.ne', RCLike.ofReal_one]
  let c₁ : Matrix n (Fin 2) 𝕜 :=
    Matrix.single i₀ (0 : Fin 2) ((a⁻¹ : ℝ) : 𝕜) + Matrix.single i₁ (1 : Fin 2) (a : 𝕜)
  let c₂ : Matrix n (Fin 2) 𝕜 :=
    Matrix.single i₁ (0 : Fin 2) (a : 𝕜) + Matrix.single i₀ (1 : Fin 2) ((a⁻¹ : ℝ) : 𝕜)
  let c : Matrix (n ⊕ n) (Fin 2) 𝕜 := Matrix.fromRows c₁ c₂
  have hc₁h : c₁ᴴ =
      Matrix.single (0 : Fin 2) i₀ ((a⁻¹ : ℝ) : 𝕜) + Matrix.single (1 : Fin 2) i₁ (a : 𝕜) := by
    simp [c₁, conjTranspose_add, conjTranspose_single]
  have hc₂h : c₂ᴴ =
      Matrix.single (0 : Fin 2) i₁ (a : 𝕜) + Matrix.single (1 : Fin 2) i₀ ((a⁻¹ : ℝ) : 𝕜) := by
    simp [c₂, conjTranspose_add, conjTranspose_single]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hc11 : c₁ * c₁ᴴ = A := by
    simp only [c₁, hc₁h, Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ h01,
      Matrix.single_mul_single_of_ne _ _ _ _ h10,
      hainv_sq, ha_sq, zero_add, add_zero, A]
  have hc22 : c₂ * c₂ᴴ = A := by
    simp only [c₂, hc₂h, Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ h01,
      Matrix.single_mul_single_of_ne _ _ _ _ h10,
      hainv_sq, ha_sq, zero_add, add_zero, A]
    exact add_comm _ _
  have hc12 : c₁ * c₂ᴴ = X := by
    simp only [c₁, hc₂h, Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ h01,
      Matrix.single_mul_single_of_ne _ _ _ _ h10,
      hainv_a, ha_ainv, zero_add, add_zero, X]
  have hc21 : c₂ * c₁ᴴ = Xᴴ := by
    rw [← hc12, conjTranspose_mul, conjTranspose_conjTranspose]
  have hcc : c * cᴴ = Matrix.fromBlocks A X Xᴴ A := by
    rw [show c = Matrix.fromRows c₁ c₂ from rfl, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromRows_mul_fromCols, hc11, hc12, hc21, hc22]
  rw [← hcc]
  exact posSemidef_self_mul_conjTranspose c

private lemma hadamard_sharpness_abs_eq {i₀ i₁ : n} (hne : i₀ ≠ i₁) :
    let X : Matrix n n 𝕜 := Matrix.single i₀ i₁ 1 + Matrix.single i₁ i₀ 1
    CFC.abs (X ⊙ Xᴴ) = Matrix.single i₀ i₀ 1 + Matrix.single i₁ i₁ 1 := by
  intro X
  have hXhad : X ⊙ Xᴴ = X := by
    ext i j
    simp only [X, hadamard_apply, conjTranspose_add, conjTranspose_single, star_one,
      Matrix.add_apply, Matrix.single_apply]
    by_cases h01 : i₀ = i ∧ i₁ = j
    · rcases h01 with ⟨rfl, rfl⟩; simp [hne]
    · by_cases h10 : i₁ = i ∧ i₀ = j
      · rcases h10 with ⟨rfl, rfl⟩; simp [hne.symm]
      · simp [h01, h10]
  rw [hXhad]
  have hXeq : X = Matrix.single i₀ i₁ (1 : 𝕜) + (Matrix.single i₀ i₁ (1 : 𝕜))ᴴ := by
    simp [X, conjTranspose_single]
  rw [hXeq]
  exact niceex_abs_add_eq hne

private lemma fin_two_diagonal_max_eigenvalue₀ {a b : ℝ} (_hba : b ≤ a)
    (hD : (diagonal ![(a : 𝕜), (b : 𝕜)]).IsHermitian) :
    hD.eigenvalues₀ ⟨0, by decide⟩ = a := by
  let d : Fin 2 → ℝ := ![a, b]
  have hd : Antitone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]
  let w := (EuclideanSpace.basisFun (Fin 2) 𝕜).reindex (finCongr (Fintype.card_fin 2).symm)
  have hw (i : Fin (Fintype.card (Fin 2))) :
      (diagonal ![(a : 𝕜), (b : 𝕜)]).toEuclideanLin (w i) =
        (d (Fin.cast (Fintype.card_fin 2) i) : 𝕜) • w i := by
    have hwi : w i = EuclideanSpace.single (Fin.cast (Fintype.card_fin 2) i) (1 : 𝕜) := by
      simp [w, EuclideanSpace.basisFun_apply]
    rw [hwi]
    apply WithLp.ofLp_injective 2
    ext j
    rw [toLpLin_apply, WithLp.ofLp_toLp, EuclideanSpace.single, PiLp.ofLp_single,
      Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single, smul_eq_mul]
    by_cases hj : j = Fin.cast (Fintype.card_fin 2) i
    · subst hj
      have hvec : (![(a : 𝕜), (b : 𝕜)] : Fin 2 → 𝕜) = fun k ↦ (d k : 𝕜) := by
        ext k; fin_cases k <;> rfl
      rw [hvec]
    · simp [Ne.symm hj]
  have hT := isSymmetric_toEuclideanLin_iff.mpr hD
  have heig := hT.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace w
    (fun i j hij ↦ hd (Fin.le_def.mpr (Fin.le_def.mp hij))) hw
  have h0 := congrFun heig ⟨0, by decide⟩
  change hD.eigenvalues₀ ⟨0, by decide⟩ = d (Fin.cast (Fintype.card_fin 2) ⟨0, by decide⟩) at h0
  exact h0.trans (by simp [d])

private lemma fin_two_diagonal_half_two_eigenvalue₀
    (hD : (diagonal ![((1 / 2 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)]).IsHermitian) :
    hD.eigenvalues₀ ⟨0, by decide⟩ = 2 := by
  have hD' : (diagonal ![((2 : ℝ) : 𝕜), ((1 / 2 : ℝ) : 𝕜)]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  let P : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  have hP : P ∈ unitaryGroup (Fin 2) 𝕜 := by
    rw [mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hswap : diagonal ![((1 / 2 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)] =
      P * diagonal ![((2 : ℝ) : 𝕜), ((1 / 2 : ℝ) : 𝕜)] * Pᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hcong : hD.eigenvalues₀ ⟨0, by decide⟩ = hD'.eigenvalues₀ ⟨0, by decide⟩ := by
    rw [← eigenvalues₀Ext_eq_eigenvalues₀ hD (by decide),
      ← eigenvalues₀Ext_eq_eigenvalues₀ hD' (by decide), hswap,
      eigenvalues₀Ext_unitary_conj _ hP 0]
  rw [hcong]
  exact fin_two_diagonal_max_eigenvalue₀ (𝕜 := 𝕜) (by norm_num : (1 / 2 : ℝ) ≤ 2) hD'

private lemma fin_two_single_sum_sub_diagonal_half_two :
    (Matrix.single (0 : Fin 2) 0 (1 : 𝕜) + Matrix.single 1 1 1) -
        diagonal ![((1 / 2 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)] =
      diagonal ![((1 / 2 : ℝ) : 𝕜), ((-1 : ℝ) : 𝕜)] := by
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply, diagonal_apply_eq,
      Fin.zero_eta, Fin.isValue, ↓reduceIte, and_self, Matrix.cons_val_zero]
    push_cast; norm_num
  · simp [Matrix.single]
  · simp [Matrix.single]
  · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply, diagonal_apply_eq,
      Fin.mk_one, Fin.isValue, ↓reduceIte, and_self, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    push_cast; norm_num

end EmbeddedSharpness

/-- **Explicit `Fin 2` equality witness `\eqref{niceex}`** (at `t = 1 / 2`):
`A = diag(1 / 2, 0)`, `X = E₀₁`, `B = diag(0, 2)` satisfy `[[A, X], [Xᴴ, B]] ≥ 0`,
`|X + Xᴴ| - (A + B) = diag(1 / 2, -1)`, `A + B = diag(1 / 2, 2)`, and equality holds in
`\eqref{eig1}` at the top eigenvalue: `λ₀(|X + Xᴴ| - (A + B)) = 1 / 2 = (1 / 4) * λ₀(A + B)`. -/
theorem fin_two_niceex_equality :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((1 / 2 : ℝ) : 𝕜), 0]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![0, ((2 : ℝ) : 𝕜)]
    let X : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.single 0 1 1
    (Matrix.fromBlocks A X Xᴴ B).PosSemidef ∧
      ∃ (hsub : (CFC.abs (X + Xᴴ) - (A + B)).IsHermitian) (hsum : (A + B).IsHermitian),
        CFC.abs (X + Xᴴ) - (A + B) = diagonal ![((1 / 2 : ℝ) : 𝕜), ((-1 : ℝ) : 𝕜)] ∧
        A + B = diagonal ![((1 / 2 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)] ∧
        hsub.eigenvalues₀ ⟨0, by decide⟩ = 1 / 2 ∧
        (1 / 4 : ℝ) * hsum.eigenvalues₀ ⟨0, by decide⟩ = 1 / 2 := by
  intro A B X
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hA_eq : A = Matrix.single (0 : Fin 2) (0 : Fin 2) ((1 / 2 : ℝ) : 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.single]
  have hB_eq : B = Matrix.single (1 : Fin 2) (1 : Fin 2) (((1 / 2 : ℝ)⁻¹ : ℝ) : 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.single]
  have hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef := by
    rw [hA_eq, hB_eq]
    exact niceex_embedded_posSemidef (i₀ := (0 : Fin 2)) (i₁ := (1 : Fin 2))
      (by norm_num : (0 : ℝ) < 1 / 2)
  have habs : CFC.abs (X + Xᴴ) = Matrix.single (0 : Fin 2) 0 1 + Matrix.single 1 1 1 :=
    niceex_abs_add_eq hne
  have hsum_eq : A + B = diagonal ![((1 / 2 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  have hsub_eq : CFC.abs (X + Xᴴ) - (A + B) = diagonal ![((1 / 2 : ℝ) : 𝕜), ((-1 : ℝ) : 𝕜)] := by
    rw [habs, hsum_eq]
    exact fin_two_single_sum_sub_diagonal_half_two
  have hsum : (A + B).IsHermitian := (posSemidef_fromBlocks_add_diag hM).isHermitian
  have hsub : (CFC.abs (X + Xᴴ) - (A + B)).IsHermitian := (isHermitian_abs (X + Xᴴ)).sub hsum
  have hsub_eig : hsub.eigenvalues₀ ⟨0, by decide⟩ = 1 / 2 := by
    have hD : (diagonal ![((1 / 2 : ℝ) : 𝕜), ((-1 : ℝ) : 𝕜)]).IsHermitian := hsub_eq ▸ hsub
    simpa [hsub_eq] using
      fin_two_diagonal_max_eigenvalue₀ (𝕜 := 𝕜) (by norm_num : (-1 : ℝ) ≤ 1 / 2) hD
  have hsum_eig : hsum.eigenvalues₀ ⟨0, by decide⟩ = 2 := by
    have hD : (diagonal ![((1 / 2 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)]).IsHermitian := hsum_eq ▸ hsum
    simpa [hsum_eq] using fin_two_diagonal_half_two_eigenvalue₀ (𝕜 := 𝕜) hD
  refine ⟨hM, hsub, hsum, hsub_eq, hsum_eq, hsub_eig, ?_⟩
  rw [hsum_eig]; norm_num

/-- **Explicit `Fin 2` equality witness for the Schur product** (lines 281–295 at `t = 1 / 2`):
`A = B = diag((√2)⁻¹, √2)`, `X = [[0, 1], [1, 0]]` satisfy `[[A, X], [Xᴴ, B]] ≥ 0`,
`|X ⊙ Xᴴ| - A ⊙ B = diag(1 / 2, -1)`, `A ⊙ B = diag(1 / 2, 2)`, and equality holds in
`\eqref{eig2}` at the top eigenvalue: `λ₀(|X ⊙ Xᴴ| - A ⊙ B) = 1 / 2 = (1 / 4) * λ₀(A ⊙ B)`. -/
theorem fin_two_hadamard_sharpness_equality :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((Real.sqrt 2 : 𝕜)⁻¹), (Real.sqrt 2 : 𝕜)]
    let X : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    (Matrix.fromBlocks A X Xᴴ A).PosSemidef ∧
      ∃ (hsub : (CFC.abs (X ⊙ Xᴴ) - A ⊙ A).IsHermitian) (hhad : (A ⊙ A).IsHermitian),
        CFC.abs (X ⊙ Xᴴ) - A ⊙ A = diagonal ![((1 / 2 : ℝ) : 𝕜), ((-1 : ℝ) : 𝕜)] ∧
        A ⊙ A = diagonal ![((1 / 2 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)] ∧
        hsub.eigenvalues₀ ⟨0, by decide⟩ = 1 / 2 ∧
        (1 / 4 : ℝ) * hhad.eigenvalues₀ ⟨0, by decide⟩ = 1 / 2 := by
  intro A X
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hA_eq : A = Matrix.single (0 : Fin 2) 0 ((Real.sqrt 2 : 𝕜)⁻¹) +
      Matrix.single 1 1 (Real.sqrt 2 : 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.single]
  have hX_eq : X = Matrix.single (0 : Fin 2) 1 1 + Matrix.single 1 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.single]
  have hM : (Matrix.fromBlocks A X Xᴴ A).PosSemidef := by
    rw [hA_eq, hX_eq]
    exact hadamard_sharpness_embedded_posSemidef (i₀ := (0 : Fin 2)) (i₁ := (1 : Fin 2))
  have habs : CFC.abs (X ⊙ Xᴴ) = Matrix.single (0 : Fin 2) 0 1 + Matrix.single 1 1 1 := by
    rw [hX_eq]
    exact hadamard_sharpness_abs_eq hne
  have hhad_eq : A ⊙ A = diagonal ![((1 / 2 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)] := by
    have hsq : (Real.sqrt 2 : 𝕜) * (Real.sqrt 2 : 𝕜) = ((2 : ℝ) : 𝕜) := by
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    have hinv_sq : (Real.sqrt 2 : 𝕜)⁻¹ * (Real.sqrt 2 : 𝕜)⁻¹ = ((1 / 2 : ℝ) : 𝕜) := by
      rw [← mul_inv, hsq, ← RCLike.ofReal_inv, one_div]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, hsq, hinv_sq]
  have hsub_eq : CFC.abs (X ⊙ Xᴴ) - A ⊙ A = diagonal ![((1 / 2 : ℝ) : 𝕜), ((-1 : ℝ) : 𝕜)] := by
    rw [habs, hhad_eq]
    exact fin_two_single_sum_sub_diagonal_half_two
  have hhad : (A ⊙ A).IsHermitian :=
    ((posSemidef_fromBlocks_inl hM).hadamard (posSemidef_fromBlocks_inr hM)).isHermitian
  have hsub : (CFC.abs (X ⊙ Xᴴ) - A ⊙ A).IsHermitian := (isHermitian_abs (X ⊙ Xᴴ)).sub hhad
  have hsub_eig : hsub.eigenvalues₀ ⟨0, by decide⟩ = 1 / 2 := by
    have hD : (diagonal ![((1 / 2 : ℝ) : 𝕜), ((-1 : ℝ) : 𝕜)]).IsHermitian := hsub_eq ▸ hsub
    simpa [hsub_eq] using
      fin_two_diagonal_max_eigenvalue₀ (𝕜 := 𝕜) (by norm_num : (-1 : ℝ) ≤ 1 / 2) hD
  have hhad_eig : hhad.eigenvalues₀ ⟨0, by decide⟩ = 2 := by
    have hD : (diagonal ![((1 / 2 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)]).IsHermitian := hhad_eq ▸ hhad
    simpa [hhad_eq] using fin_two_diagonal_half_two_eigenvalue₀ (𝕜 := 𝕜) hD
  refine ⟨hM, hsub, hhad, hsub_eq, hhad_eq, hsub_eig, ?_⟩
  rw [hhad_eig]; norm_num

/-- **Optimality of `1 / 4` for Theorem `\ref{mainThm}` (`+` case)**: for every finite index type
`n` with `2 ≤ Fintype.card n` and every `c < 1 / 4`, there exists a positive semidefinite
partitioned block matrix `[[A, X], [Xᴴ, B]]` such that
`¬ (|X + Xᴴ| ≤ (A + B) + c • (V * (A + B) * Vᴴ))` for every unitary `V ∈ unitaryGroup n 𝕜`. -/
theorem not_fromBlocks_abs_add_conjTranspose_le_of_lt_quarter (hn : 2 ≤ Fintype.card n)
    {c : ℝ} (hc : c < 1 / 4) :
    ∃ A B X : Matrix n n 𝕜,
      (Matrix.fromBlocks A X Xᴴ B).PosSemidef ∧
        ∀ V ∈ unitaryGroup n 𝕜, ¬ (CFC.abs (X + Xᴴ) ≤ (A + B) + c • (V * (A + B) * Vᴴ)) := by
  obtain ⟨i₀, i₁, hne⟩ := exists_distinct_indices_of_two_le_card hn
  let A : Matrix n n 𝕜 := Matrix.single i₀ i₀ ((1 / 2 : ℝ) : 𝕜)
  let B : Matrix n n 𝕜 := Matrix.single i₁ i₁ (((1 / 2 : ℝ)⁻¹ : ℝ) : 𝕜)
  let X : Matrix n n 𝕜 := Matrix.single i₀ i₁ 1
  have hA : A = Matrix.single i₀ i₀ (1 / 2 : 𝕜) := by
    dsimp [A]; push_cast; rfl
  have hB : B = Matrix.single i₁ i₁ 2 := by
    dsimp [B]; push_cast; norm_num
  have hAB : A + B = Matrix.single i₀ i₀ (1 / 2 : 𝕜) + Matrix.single i₁ i₁ 2 := by
    rw [hA, hB]
  refine ⟨A, B, X, niceex_embedded_posSemidef (i₀ := i₀) (i₁ := i₁)
    (by norm_num : (0 : ℝ) < 1 / 2), ?_⟩
  rw [niceex_abs_add_eq hne, hAB]
  exact not_single_sum_le_add_smul_unitary_conj hne hc

/-- **Optimality of `1 / 4` for Theorem `\ref{mainThm}` (`⊙` case)**: for every finite index type
`n` with `2 ≤ Fintype.card n` and every `c < 1 / 4`, there exists a positive semidefinite
partitioned block matrix `[[A, X], [Xᴴ, B]]` such that
`¬ (|X ⊙ Xᴴ| ≤ (A ⊙ B) + c • (V * (A ⊙ B) * Vᴴ))` for every unitary `V ∈ unitaryGroup n 𝕜`. -/
theorem not_fromBlocks_abs_hadamard_conjTranspose_le_of_lt_quarter (hn : 2 ≤ Fintype.card n)
    {c : ℝ} (hc : c < 1 / 4) :
    ∃ A B X : Matrix n n 𝕜,
      (Matrix.fromBlocks A X Xᴴ B).PosSemidef ∧
        ∀ V ∈ unitaryGroup n 𝕜, ¬ (CFC.abs (X ⊙ Xᴴ) ≤ (A ⊙ B) + c • (V * (A ⊙ B) * Vᴴ)) := by
  obtain ⟨i₀, i₁, hne⟩ := exists_distinct_indices_of_two_le_card hn
  let A : Matrix n n 𝕜 :=
    Matrix.single i₀ i₀ ((Real.sqrt 2 : 𝕜)⁻¹) + Matrix.single i₁ i₁ (Real.sqrt 2 : 𝕜)
  let X : Matrix n n 𝕜 := Matrix.single i₀ i₁ 1 + Matrix.single i₁ i₀ 1
  have hAA : A ⊙ A = Matrix.single i₀ i₀ (1 / 2 : 𝕜) + Matrix.single i₁ i₁ 2 := by
    have hsq : (Real.sqrt 2 : 𝕜) * (Real.sqrt 2 : 𝕜) = 2 := by
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (by norm_num), RCLike.ofReal_ofNat]
    have hinv_sq : (Real.sqrt 2 : 𝕜)⁻¹ * (Real.sqrt 2 : 𝕜)⁻¹ = (1 / 2 : 𝕜) := by
      rw [← mul_inv, hsq]; norm_num
    ext i j
    simp only [A, hadamard_apply, Matrix.add_apply, Matrix.single_apply]
    by_cases h00 : i₀ = i ∧ i₀ = j
    · rcases h00 with ⟨rfl, rfl⟩
      simp [hne.symm, hinv_sq]
    · by_cases h11 : i₁ = i ∧ i₁ = j
      · rcases h11 with ⟨rfl, rfl⟩
        simp [hne, hsq]
      · simp [h00, h11]
  refine ⟨A, A, X, hadamard_sharpness_embedded_posSemidef (i₀ := i₀) (i₁ := i₁), ?_⟩
  rw [hadamard_sharpness_abs_eq hne, hAA]
  exact not_single_sum_le_add_smul_unitary_conj hne hc

/-! ### Corollaries `\ref{corminus}` and `\ref{cormean}` -/

/-- **Corollary `\ref{corminus}` over `ℂ`**: if `[[A, X], [Xᴴ, B]]` is a complex positive
semidefinite block matrix, then there exists a symmetry matrix `V : Matrix n n ℂ` (`V.IsSymmetry`)
such that `|X - Xᴴ| ≤ (A + B) # (V * (A + B) * V)` and
`|X - Xᴴ| ≤ (A + B) + (1 / 4) • (V * (A + B) * V)`. -/
theorem PosSemidef.fromBlocks_abs_sub_conjTranspose_le_complex {A B X : Matrix n n ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ∃ V : Matrix n n ℂ, V.IsSymmetry ∧
      CFC.abs (X - Xᴴ) ≤ posSemidefGeometricMean (A + B) (V * (A + B) * V) ∧
      CFC.abs (X - Xᴴ) ≤ (A + B) + (1 / 4 : ℝ) • (V * (A + B) * V) := by
  let Q : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 1 0 0 (Complex.I • (1 : Matrix n n ℂ))
  have hQ_conj : Qᴴ * Matrix.fromBlocks A X Xᴴ B * Q =
      Matrix.fromBlocks A (Complex.I • X) (Complex.I • X)ᴴ B := by
    have hQh : Qᴴ = Matrix.fromBlocks 1 0 0 ((-Complex.I) • (1 : Matrix n n ℂ)) := by
      simp [Q, fromBlocks_conjTranspose, conjTranspose_smul]
    rw [hQh]
    simp only [Q, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, neg_zero, Matrix.mul_smul, Matrix.smul_mul,
      conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul, smul_smul, neg_mul,
      Complex.I_mul_I, neg_neg, one_smul]
  have hMI : (Matrix.fromBlocks A (Complex.I • X) (Complex.I • X)ᴴ B).PosSemidef := by
    rw [← hQ_conj]
    exact hM.conjTranspose_mul_mul_same Q
  have habs_eq : CFC.abs (Complex.I • X + (Complex.I • X)ᴴ) = CFC.abs (X - Xᴴ) := by
    have hsum : Complex.I • X + (Complex.I • X)ᴴ = Complex.I • (X - Xᴴ) := by
      rw [conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul, smul_sub,
        ← sub_eq_add_neg]
    rw [hsum]
    refine (posSemidef_abs (Complex.I • (X - Xᴴ))).eq_abs_of_mul_self_eq ?_
    calc CFC.abs (Complex.I • (X - Xᴴ)) * CFC.abs (Complex.I • (X - Xᴴ))
        = (Complex.I • (X - Xᴴ))ᴴ * (Complex.I • (X - Xᴴ)) := abs_mul_self _
      _ = (star Complex.I * Complex.I) • ((X - Xᴴ)ᴴ * (X - Xᴴ)) := by
          rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (X - Xᴴ)ᴴ * (X - Xᴴ) := by simp
  obtain ⟨V, hV, hgm, hle⟩ := (PosSemidef.fromBlocks_abs_add_conjTranspose_le hMI)
  rw [habs_eq] at hgm hle
  exact ⟨V, hV, hgm, hle⟩

/-- **Corollary `\ref{corminus}` over `[RCLike 𝕜]`**: if `[[A, X], [Xᴴ, B]]` is positive
semidefinite, then there exists a unitary matrix `V ∈ unitaryGroup n 𝕜` such that
`|X - Xᴴ| ≤ (A + B) # (V * (A + B) * Vᴴ)` and
`|X - Xᴴ| ≤ (A + B) + (1 / 4) • (V * (A + B) * Vᴴ)`. -/
theorem PosSemidef.fromBlocks_abs_sub_conjTranspose_le {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ∃ V ∈ unitaryGroup n 𝕜,
      CFC.abs (X - Xᴴ) ≤ posSemidefGeometricMean (A + B) (V * (A + B) * Vᴴ) ∧
      CFC.abs (X - Xᴴ) ≤ (A + B) + (1 / 4 : ℝ) • (V * (A + B) * Vᴴ) := by
  let Q : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := Matrix.fromBlocks 0 (-1 : Matrix n n 𝕜) 1 0
  have hQ_conj : Qᴴ * Matrix.fromBlocks A X Xᴴ B * Q = Matrix.fromBlocks B (-Xᴴ) (-X) A := by
    have hQh : Qᴴ = Matrix.fromBlocks 0 (1 : Matrix n n 𝕜) (-1 : Matrix n n 𝕜) 0 := by
      simp [Q, fromBlocks_conjTranspose]
    rw [hQh]
    simp only [Q, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_zero, zero_add]
  have hM' : (Matrix.fromBlocks B (-Xᴴ) (-X) A).PosSemidef := by
    rw [← hQ_conj]
    exact hM.conjTranspose_mul_mul_same Q
  have hsum_blk :
      (Matrix.fromBlocks (A + B) (X - Xᴴ)ᴴ (X - Xᴴ) (A + B)).PosSemidef := by
    have hadd :
        Matrix.fromBlocks (A + B) (X - Xᴴ)ᴴ (X - Xᴴ) (A + B) =
          (Matrix.fromBlocks A X Xᴴ B + Matrix.fromBlocks B (-Xᴴ) (-X) A).submatrix
            Sum.swap Sum.swap := by
      ext (i | i) (j | j) <;>
        simp [conjTranspose_conjTranspose, add_comm, sub_eq_add_neg]
    rw [hadd]
    exact (hM.add hM').submatrix Sum.swap
  obtain ⟨V₀, hV₀, hgm, -⟩ :=
    PosSemidef.fromBlocks_abs_le_posSemidefGeometricMean_and_half_add hsum_blk
  have hAB : (A + B).PosSemidef := posSemidef_fromBlocks_add_diag hM
  have hV₀BV₀ : (V₀ᴴ * (A + B) * V₀).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using hAB.mul_mul_conjTranspose_same V₀ᴴ
  have hagm : posSemidefGeometricMean (A + B) (V₀ᴴ * (A + B) * V₀) ≤
      (A + B) + (1 / 4 : ℝ) • (V₀ᴴ * (A + B) * V₀) := by
    have h := hAB.posSemidefGeometricMean_le_weighted_add hV₀BV₀ one_pos
    simpa only [inv_one, one_smul] using h
  refine ⟨V₀ᴴ, Unitary.star_mem hV₀, ?_, ?_⟩
  · simpa only [conjTranspose_conjTranspose] using hgm
  · simpa only [conjTranspose_conjTranspose] using hgm.trans hagm

/-- **Optimality of `1 / 4` for Corollary `\ref{corminus}`**: for every finite index type `n` with
`2 ≤ Fintype.card n` and every `c < 1 / 4`, there exists a positive semidefinite block matrix
`[[A, X], [Xᴴ, B]]` such that `¬ (|X - Xᴴ| ≤ (A + B) + c • (V * (A + B) * Vᴴ))` for every
unitary `V ∈ unitaryGroup n 𝕜`. -/
theorem not_fromBlocks_abs_sub_conjTranspose_le_of_lt_quarter (hn : 2 ≤ Fintype.card n)
    {c : ℝ} (hc : c < 1 / 4) :
    ∃ A B X : Matrix n n 𝕜,
      (Matrix.fromBlocks A X Xᴴ B).PosSemidef ∧
        ∀ V ∈ unitaryGroup n 𝕜, ¬ (CFC.abs (X - Xᴴ) ≤ (A + B) + c • (V * (A + B) * Vᴴ)) := by
  obtain ⟨i₀, i₁, hne⟩ := exists_distinct_indices_of_two_le_card hn
  let A : Matrix n n 𝕜 := Matrix.single i₀ i₀ ((1 / 2 : ℝ) : 𝕜)
  let B : Matrix n n 𝕜 := Matrix.single i₁ i₁ (((1 / 2 : ℝ)⁻¹ : ℝ) : 𝕜)
  let X : Matrix n n 𝕜 := Matrix.single i₀ i₁ 1
  have hA : A = Matrix.single i₀ i₀ (1 / 2 : 𝕜) := by
    dsimp [A]; push_cast; rfl
  have hB : B = Matrix.single i₁ i₁ 2 := by
    dsimp [B]; push_cast; norm_num
  have hAB : A + B = Matrix.single i₀ i₀ (1 / 2 : 𝕜) + Matrix.single i₁ i₁ 2 := by
    rw [hA, hB]
  refine ⟨A, B, X, niceex_embedded_posSemidef (i₀ := i₀) (i₁ := i₁)
    (by norm_num : (0 : ℝ) < 1 / 2), ?_⟩
  rw [niceex_abs_sub_eq hne, hAB]
  exact not_single_sum_le_add_smul_unitary_conj hne hc

/-- **Corollary `\ref{cormean}` (`+` case over `[RCLike 𝕜]`)**: if `[[A, X], [Xᴴ, B]]` is
positive semidefinite, then there exists a symmetry matrix `V` (`V.IsSymmetry`) such that
`|X + Xᴴ| ≤ (1 / 2) • ((A + B) + V * (A + B) * V)`. -/
theorem PosSemidef.fromBlocks_abs_add_conjTranspose_le_half_add {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ∃ V : Matrix n n 𝕜, V.IsSymmetry ∧
      CFC.abs (X + Xᴴ) ≤ (1 / 2 : ℝ) • ((A + B) + V * (A + B) * V) := by
  obtain ⟨V, hV, hgm, -⟩ := (PosSemidef.fromBlocks_abs_add_conjTranspose_le hM)
  have hAB : (A + B).PosSemidef := posSemidef_fromBlocks_add_diag hM
  exact ⟨V, hV, hgm.trans (hAB.posSemidefGeometricMean_le_half_add (hV.conj_posSemidef hAB))⟩

/-- **Corollary `\ref{cormean}` (`-` case over `ℂ`)**: if `[[A, X], [Xᴴ, B]]` is a complex
positive semidefinite block matrix, then there exists a symmetry matrix `V : Matrix n n ℂ`
(`V.IsSymmetry`) such that `|X - Xᴴ| ≤ (1 / 2) • ((A + B) + V * (A + B) * V)`. -/
theorem PosSemidef.fromBlocks_abs_sub_conjTranspose_le_half_add_complex {A B X : Matrix n n ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ∃ V : Matrix n n ℂ, V.IsSymmetry ∧
      CFC.abs (X - Xᴴ) ≤ (1 / 2 : ℝ) • ((A + B) + V * (A + B) * V) := by
  obtain ⟨V, hV, hgm, -⟩ := (PosSemidef.fromBlocks_abs_sub_conjTranspose_le_complex hM)
  have hAB : (A + B).PosSemidef := posSemidef_fromBlocks_add_diag hM
  exact ⟨V, hV, hgm.trans (hAB.posSemidefGeometricMean_le_half_add (hV.conj_posSemidef hAB))⟩

/-- **Corollary `\ref{cormean}` (`-` case over `[RCLike 𝕜]`)**: if `[[A, X], [Xᴴ, B]]` is
positive semidefinite, then there exists a unitary matrix `V ∈ unitaryGroup n 𝕜` such that
`|X - Xᴴ| ≤ (1 / 2) • ((A + B) + V * (A + B) * Vᴴ)`. -/
theorem PosSemidef.fromBlocks_abs_sub_conjTranspose_le_half_add {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ∃ V ∈ unitaryGroup n 𝕜,
      CFC.abs (X - Xᴴ) ≤ (1 / 2 : ℝ) • ((A + B) + V * (A + B) * Vᴴ) := by
  obtain ⟨V, hV, hgm, -⟩ := (PosSemidef.fromBlocks_abs_sub_conjTranspose_le hM)
  have hAB : (A + B).PosSemidef := posSemidef_fromBlocks_add_diag hM
  have hVBV : (V * (A + B) * Vᴴ).PosSemidef := hAB.mul_mul_conjTranspose_same V
  exact ⟨V, hV, hgm.trans (hAB.posSemidefGeometricMean_le_half_add hVBV)⟩

end Section2

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Joint intended-domain non-vacuity witness over `[RCLike 𝕜]`**: explicit non-diagonal,
non-commuting `Fin 2` block matrix `[[A, X], [Xᴴ, B]] ≥ 0` with `A 0 1 ≠ 0`, `B 0 1 ≠ 0`,
`A * B ≠ B * A`, `X ≠ Xᴴ`, and `A ≠ B`, jointly satisfying the hypotheses and conclusions of
Theorem `\ref{mainThm}` (`+` and `⊙`), Corollary `\ref{corminus}`, and Corollary `\ref{cormean}`.
-/
theorem exists_noncommuting_nondiagonal_fromBlocks_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 2 else 1
    let B : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 5 else if i = 1 ∧ j = 1 then 1 else 2
    let X : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else if i = 1 ∧ j = 0 then 3 else 1
    (Matrix.fromBlocks A X Xᴴ B).PosSemidef ∧
      A 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧ A * B ≠ B * A ∧ X ≠ Xᴴ ∧ A ≠ B ∧
      (∃ V : Matrix (Fin 2) (Fin 2) 𝕜, V.IsSymmetry ∧
        CFC.abs (X + Xᴴ) ≤ posSemidefGeometricMean (A + B) (V * (A + B) * V) ∧
        CFC.abs (X + Xᴴ) ≤ (A + B) + (1 / 4 : ℝ) • (V * (A + B) * V) ∧
        CFC.abs (X + Xᴴ) ≤ (1 / 2 : ℝ) • ((A + B) + V * (A + B) * V)) ∧
      (∃ V : Matrix (Fin 2) (Fin 2) 𝕜, V.IsSymmetry ∧
        CFC.abs (X ⊙ Xᴴ) ≤ posSemidefGeometricMean (A ⊙ B) (V * (A ⊙ B) * V) ∧
        CFC.abs (X ⊙ Xᴴ) ≤ (A ⊙ B) + (1 / 4 : ℝ) • (V * (A ⊙ B) * V)) ∧
      (∃ V ∈ unitaryGroup (Fin 2) 𝕜,
        CFC.abs (X - Xᴴ) ≤ posSemidefGeometricMean (A + B) (V * (A + B) * Vᴴ) ∧
        CFC.abs (X - Xᴴ) ≤ (A + B) + (1 / 4 : ℝ) • (V * (A + B) * Vᴴ) ∧
        CFC.abs (X - Xᴴ) ≤ (1 / 2 : ℝ) • ((A + B) + V * (A + B) * Vᴴ)) := by
  intro A B X
  let C₁ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if j.val ≤ i.val then 1 else 0
  let C₂ : Matrix (Fin 2) (Fin 2) 𝕜 :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else if i = j then 1 else 0
  let C : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) 𝕜 := Matrix.fromRows C₁ C₂
  have hA : C₁ * C₁ᴴ = A := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C₁, A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hB : C₂ * C₂ᴴ = B := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C₂, B, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat (starRingEnd 𝕜) 2]
    norm_num
  have hX : C₁ * C₂ᴴ = X := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C₁, C₂, X, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat (starRingEnd 𝕜) 2]
    norm_num
  have hXh : C₂ * C₁ᴴ = Xᴴ := by
    rw [← hX, conjTranspose_mul, conjTranspose_conjTranspose]
  have hCC : C * Cᴴ = Matrix.fromBlocks A X Xᴴ B := by
    rw [show C = Matrix.fromRows C₁ C₂ from rfl, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromRows_mul_fromCols, hA, hX, hXh, hB]
  have hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef := by
    rw [← hCC]
    exact posSemidef_self_mul_conjTranspose C
  have hA01 : A 0 1 ≠ 0 := by simp [A]
  have hB01 : B 0 1 ≠ 0 := by simp [B]
  have hcomm : A * B ≠ B * A := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hXne : X ≠ Xᴴ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [X, conjTranspose_apply] at h01
  have hABne : A ≠ B := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [A, B] at h00
  obtain ⟨V₁, hV₁, h1, h2⟩ := (PosSemidef.fromBlocks_abs_add_conjTranspose_le hM)
  have hAB_psd : (A + B).PosSemidef := posSemidef_fromBlocks_add_diag hM
  have h3 := h1.trans (hAB_psd.posSemidefGeometricMean_le_half_add (hV₁.conj_posSemidef hAB_psd))
  obtain ⟨V₂, hV₂, h4, h5⟩ := (PosSemidef.fromBlocks_abs_hadamard_conjTranspose_le hM)
  obtain ⟨V₃, hV₃, h6, h7⟩ := (PosSemidef.fromBlocks_abs_sub_conjTranspose_le hM)
  have hV₃_psd : (V₃ * (A + B) * V₃ᴴ).PosSemidef := hAB_psd.mul_mul_conjTranspose_same V₃
  have h8 := h6.trans (hAB_psd.posSemidefGeometricMean_le_half_add hV₃_psd)
  exact ⟨hM, hA01, hB01, hcomm, hXne, hABne,
    ⟨V₁, hV₁, h1, h2, h3⟩, ⟨V₂, hV₂, h4, h5⟩, ⟨V₃, hV₃, h6, h7, h8⟩⟩

/-- **Joint intended-domain non-vacuity witness over `ℂ`**: specialization of the non-diagonal,
non-commuting `Fin 2` block witness satisfying all complex `IsSymmetry` conclusions of Theorem
`\ref{mainThm}`, Corollary `\ref{corminus}`, and Corollary `\ref{cormean}`. -/
theorem exists_noncommuting_nondiagonal_fromBlocks_witness_fin_two_complex :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 2 else 1
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 5 else if i = 1 ∧ j = 1 then 1 else 2
    let X : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else if i = 1 ∧ j = 0 then 3 else 1
    (Matrix.fromBlocks A X Xᴴ B).PosSemidef ∧
      A 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧ A * B ≠ B * A ∧ X ≠ Xᴴ ∧ A ≠ B ∧
      (∃ V : Matrix (Fin 2) (Fin 2) ℂ, V.IsSymmetry ∧
        CFC.abs (X - Xᴴ) ≤ posSemidefGeometricMean (A + B) (V * (A + B) * V) ∧
        CFC.abs (X - Xᴴ) ≤ (A + B) + (1 / 4 : ℝ) • (V * (A + B) * V) ∧
        CFC.abs (X - Xᴴ) ≤ (1 / 2 : ℝ) • ((A + B) + V * (A + B) * V)) := by
  intro A B X
  obtain ⟨hM, hA01, hB01, hcomm, hXne, hABne, -, -, -⟩ :=
    exists_noncommuting_nondiagonal_fromBlocks_witness_fin_two (𝕜 := ℂ)
  obtain ⟨V, hV, h1, h2⟩ := (PosSemidef.fromBlocks_abs_sub_conjTranspose_le_complex hM)
  have hAB_psd : (A + B).PosSemidef := posSemidef_fromBlocks_add_diag hM
  have h3 := h1.trans (hAB_psd.posSemidefGeometricMean_le_half_add (hV.conj_posSemidef hAB_psd))
  exact ⟨hM, hA01, hB01, hcomm, hXne, hABne, ⟨V, hV, h1, h2, h3⟩⟩

end JointWitness


end Papers.arxiv_2307_02034
