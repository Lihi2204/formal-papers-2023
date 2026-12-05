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

import Papers.arxiv_2307_02034.ClassicalBlockInequalities
import Papers.arxiv_2307_02034.MainInequalities
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Schur Products of Normal Matrices and Hermitian Interval Bounds (Section 4, Part 1)

Formalization of the first half of Section 4 of Jean-Christophe Bourin and Eun-Young Lee,
*Diagonal and off-diagonal blocks of positive definite partitioned matrices*
(`main.tex`, lines 174–179 and 525–601), over `[RCLike 𝕜]`:

1. Schur products of normal matrices (`\ref{corschurnormal}`, `\ref{corschurnormal2}`),
   dimension-general $1/4$ optimality for $|n| \ge 2$, and the explicit `Fin 2` witness.
2. Rank-one projection eigenvalue ratio divergence
   $\sin a / (1 - \cos a) \to +\infty$ ($a \to 0^+$).
3. Unlabelled Section 4 Corollary (`\eqref{int}`) for Hermitian matrices satisfying
   $\pm S \le T$, $1/4$ optimality for $|n| \ge 2$, and the explicit `Fin 2` witness.

## Main declarations

- `Papers.arxiv_2307_02034.abs_hadamard_le_posSemidefGeometricMean_of_isStarNormal`,
  `Papers.arxiv_2307_02034.abs_hadamard_le_of_isStarNormal`,
  `Papers.arxiv_2307_02034.half_abs_hadamard_add_conjTranspose_le_isSymmetry_of_isStarNormal`,
  `Papers.arxiv_2307_02034.half_abs_hadamard_add_conjTranspose_le_of_isStarNormal`,
  `Papers.arxiv_2307_02034.fin_two_corschurnormal_sharpness`,
  `Papers.arxiv_2307_02034.not_abs_hadamard_le_of_isStarNormal_of_lt_quarter`,
  `Papers.arxiv_2307_02034.not_half_abs_hadamard_add_conjTranspose_le_
    of_isStarNormal_of_lt_quarter`.
- `Papers.arxiv_2307_02034.projZero`, `Papers.arxiv_2307_02034.projAngle`,
  `Papers.arxiv_2307_02034.tendsto_eigenvalues₀Ext_abs_projZero_sub_div_add`,
  `Papers.arxiv_2307_02034.exists_rank_one_proj_eigenvalues₀Ext_ratio_gt`.
- `Papers.arxiv_2307_02034.IsHermitian.abs_le_posSemidefGeometricMean_and_quarter_isSymmetry`,
  `Papers.arxiv_2307_02034.IsHermitian.abs_le_add_quarter_isSymmetry`,
  `Papers.arxiv_2307_02034.IsHermitian.abs_le_add_quarter`,
  `Papers.arxiv_2307_02034.fin_two_abs_le_add_quarter_sharpness`,
  `Papers.arxiv_2307_02034.not_abs_le_add_quarter_of_lt_quarter`.

## Source correspondence

Corresponds to `main.tex`, lines 174–179 and 525–601.

## Formalization Notes

None for the positive statements formalized here; `not_abs_hadamard_le_*`,
`not_half_abs_hadamard_add_conjTranspose_le_*`, and `not_abs_le_add_quarter_of_lt_quarter` require
`2 ≤ Fintype.card n` (for `Fintype.card n ≤ 1`, constant `0 < 1 / 4` suffices, as shown in
`Papers.arxiv_2307_02034.Errata`).
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2307_02034

open Matrix

/-! ### Private Algebraic and Spectral Helpers -/
section PrivateHelpers
variable {𝕜 n : Type*} [RCLike 𝕜]

private lemma posSemidef_single_diag [DecidableEq n] (k : n) {r : ℝ} (hr : 0 ≤ r) :
    (Matrix.single k k (r : 𝕜)).PosSemidef := by
  have heq : Matrix.single k k (r : 𝕜) = diagonal (fun i : n ↦ if i = k then (r : 𝕜) else 0) := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hik : i = k <;> simp [hik, Ne.symm]
    · simp only [Matrix.single_apply, diagonal_apply_ne _ hij]
      split_ifs with h
      · exact absurd (h.1.symm.trans h.2) hij
      · rfl
  rw [heq]
  exact PosSemidef.diagonal fun i ↦ by
    split_ifs
    · exact RCLike.nonneg_iff.mpr ⟨by simp [hr], by simp⟩
    · simp

private lemma conjTranspose_hadamard_eq (A B : Matrix n n 𝕜) : (A ⊙ B)ᴴ = Aᴴ ⊙ Bᴴ := by
  ext i j; simp [conjTranspose_apply, hadamard_apply, star_mul, mul_comm]

private lemma rank_outer_unit_eq_one [Fintype n] (u : Matrix n Unit 𝕜) {i : n}
    (hi : (u * uᴴ) i i ≠ 0) : (u * uᴴ).rank = 1 := by
  classical
  refine le_antisymm
    ((Matrix.rank_mul_le_left u uᴴ).trans (by simpa using u.rank_le_card_width)) ?_
  rw [le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨⟨fun _ ↦ i, fun x y _ ↦ Subsingleton.elim x y⟩,
    ⟨fun _ ↦ i, fun x y _ ↦ Subsingleton.elim x y⟩, ?_⟩
  rw [Matrix.det_fin_one, Matrix.submatrix_apply]; exact hi

private lemma abs_swap_single_eq [Fintype n] [DecidableEq n] {i₀ i₁ : n} (hne : i₀ ≠ i₁) :
    let B : Matrix n n 𝕜 := Matrix.single i₀ i₁ 1 + Matrix.single i₁ i₀ 1
    CFC.abs B = Matrix.single i₀ i₀ 1 + Matrix.single i₁ i₁ 1 := by
  intro B
  let P : Matrix n n 𝕜 := Matrix.single i₀ i₀ 1 + Matrix.single i₁ i₁ 1
  have hP_eq : P = diagonal (fun i : n ↦ if i = i₀ ∨ i = i₁ then (1 : 𝕜) else 0) := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases h0 : i = i₀ <;> by_cases h1 : i = i₁ <;>
        simp [P, h0, h1, Ne.symm, hne, hne.symm]
    · simp only [P, Matrix.add_apply, Matrix.single_apply, diagonal_apply_ne _ hij]
      by_cases h0 : i₀ = i ∧ i₀ = j
      · exact absurd (h0.1.symm.trans h0.2) hij
      · by_cases h1 : i₁ = i ∧ i₁ = j
        · exact absurd (h1.1.symm.trans h1.2) hij
        · simp [h0, h1]
  have hP_psd : P.PosSemidef := by
    rw [hP_eq]; exact PosSemidef.diagonal fun i ↦ by split_ifs <;> simp
  have hPP : P * P = P := by
    rw [hP_eq, diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp
  have hB_herm : B.IsHermitian := by
    simp [B, IsHermitian, conjTranspose_add, conjTranspose_single, add_comm]
  have hBB : Bᴴ * B = P := by
    rw [hB_herm.eq]
    simp only [B, P, Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hne,
      Matrix.single_mul_single_of_ne _ _ _ _ hne.symm, mul_one, zero_add, add_zero]
    rw [add_comm]
  exact (hP_psd.eq_abs_of_mul_self_eq (hPP.trans hBB.symm)).symm

private lemma rank_two_half_matrix_posSemidef [Finite n] [DecidableEq n] (i₀ i₁ : n) (s : ℝ) :
    let u : Matrix n Unit 𝕜 :=
      Matrix.single i₀ () (Real.sqrt 2 : 𝕜) +
        Matrix.single i₁ () ((s * (Real.sqrt 2 : ℝ)⁻¹ : ℝ) : 𝕜)
    (u * uᴴ).PosSemidef ∧
      u * uᴴ = Matrix.single i₀ i₀ 2 + Matrix.single i₀ i₁ (s : 𝕜) +
        Matrix.single i₁ i₀ (s : 𝕜) + Matrix.single i₁ i₁ ((s ^ 2 / 2 : ℝ) : 𝕜) := by
  classical
  have := Fintype.ofFinite n
  intro u
  have hsq2_r : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq2 : (Real.sqrt 2 : 𝕜) * (Real.sqrt 2 : 𝕜) = 2 := by
    rw [← RCLike.ofReal_mul, hsq2_r, RCLike.ofReal_ofNat]
  have h01 : (Real.sqrt 2 : 𝕜) * ((s * (Real.sqrt 2 : ℝ)⁻¹ : ℝ) : 𝕜) = (s : 𝕜) := by
    rw [← RCLike.ofReal_mul]; congr 1; field_simp [hsqrt_ne]
  have h10 : ((s * (Real.sqrt 2 : ℝ)⁻¹ : ℝ) : 𝕜) * (Real.sqrt 2 : 𝕜) = (s : 𝕜) := by
    rw [mul_comm, h01]
  have h11 : ((s * (Real.sqrt 2 : ℝ)⁻¹ : ℝ) : 𝕜) * ((s * (Real.sqrt 2 : ℝ)⁻¹ : ℝ) : 𝕜) =
      ((s ^ 2 / 2 : ℝ) : 𝕜) := by
    rw [← RCLike.ofReal_mul]; congr 1
    calc (s * (Real.sqrt 2)⁻¹) * (s * (Real.sqrt 2)⁻¹)
        = s ^ 2 * (Real.sqrt 2 * Real.sqrt 2)⁻¹ := by rw [mul_inv]; ring
      _ = s ^ 2 / 2 := by rw [hsq2_r, div_eq_mul_inv]
  have huh : uᴴ = Matrix.single () i₀ (Real.sqrt 2 : 𝕜) +
      Matrix.single () i₁ ((s * (Real.sqrt 2 : ℝ)⁻¹ : ℝ) : 𝕜) := by
    simp [u, conjTranspose_add, conjTranspose_single]
  have heq : u * uᴴ = Matrix.single i₀ i₀ 2 + Matrix.single i₀ i₁ (s : 𝕜) +
      Matrix.single i₁ i₀ (s : 𝕜) + Matrix.single i₁ i₁ ((s ^ 2 / 2 : ℝ) : 𝕜) := by
    rw [huh]
    simp only [u, Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same, hsq2, h01,
      h10, h11]
    abel
  exact ⟨posSemidef_self_mul_conjTranspose u, heq⟩

private lemma not_single_one_one_le_add_smul_unitary_conj [Fintype n] [DecidableEq n]
    {i₀ i₁ : n} (hne : i₀ ≠ i₁) {c : ℝ} (hc : c < 1 / 4) :
    let H : Matrix n n 𝕜 := Matrix.single i₀ i₀ 1 + Matrix.single i₁ i₁ 1
    let S : Matrix n n 𝕜 := Matrix.single i₀ i₀ 2 + Matrix.single i₁ i₁ (1 / 2 : 𝕜)
    ∀ V ∈ unitaryGroup n 𝕜, ¬ (H ≤ S + c • (V * S * Vᴴ)) := by
  intro H S V hV hle
  have h12 : ((1 / 2 : ℝ) : 𝕜) = (1 / 2 : 𝕜) := by push_cast; rfl
  have h2 : ((2 : ℝ) : 𝕜) = (2 : 𝕜) := by push_cast; rfl
  have hS_psd : S.PosSemidef := by
    simpa only [S, h12, h2] using
      (posSemidef_single_diag (𝕜 := 𝕜) i₀ (by norm_num : (0 : ℝ) ≤ 2)).add
        (posSemidef_single_diag (𝕜 := 𝕜) i₁ (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hS_le_two : S ≤ (2 : ℝ) • (1 : Matrix n n 𝕜) := by
    rw [Matrix.le_iff]
    have hdiff : (2 : ℝ) • (1 : Matrix n n 𝕜) - S = diagonal (fun i : n ↦
        if i = i₀ then 0 else if i = i₁ then ((3 / 2 : ℝ) : 𝕜) else ((2 : ℝ) : 𝕜)) := by
      rw [two_smul ℝ (1 : Matrix n n 𝕜)]
      ext i j; by_cases hij : i = j
      · subst hij; by_cases h0 : i = i₀ <;> by_cases h1 : i = i₁
        · exact absurd (h0.symm.trans h1) hne
        · simp [S, h0, hne.symm]; norm_num
        · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, S,
            Matrix.single_apply, diagonal_apply_eq, h1, hne, Ne.symm hne, and_self, ↓reduceIte,
            zero_add]
          push_cast; norm_num
        · simp [S, h0, h1, Ne.symm h0, Ne.symm h1, h2]; norm_num
      · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, S, Matrix.add_apply,
          Matrix.single_apply, diagonal_apply_ne _ hij]
        by_cases h0 : i₀ = i ∧ i₀ = j
        · exact absurd (h0.1.symm.trans h0.2) hij
        · by_cases h1 : i₁ = i ∧ i₁ = j
          · exact absurd (h1.1.symm.trans h1.2) hij
          · simp [h0, h1]
    rw [hdiff]
    exact PosSemidef.diagonal fun i ↦ by
      split_ifs
      · simp
      · exact RCLike.nonneg_iff.mpr ⟨by rw [RCLike.ofReal_re]; norm_num, RCLike.ofReal_im _⟩
      · exact RCLike.nonneg_iff.mpr ⟨by rw [RCLike.ofReal_re]; norm_num, RCLike.ofReal_im _⟩
  have hVSV_psd : (V * S * Vᴴ).PosSemidef := hS_psd.mul_mul_conjTranspose_same V
  have hVV : V * Vᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV
  have hVSV_le_two : V * S * Vᴴ ≤ (2 : ℝ) • (1 : Matrix n n 𝕜) := by
    rw [Matrix.le_iff] at hS_le_two ⊢
    have hsub : (2 : ℝ) • (1 : Matrix n n 𝕜) - V * S * Vᴴ =
        V * ((2 : ℝ) • (1 : Matrix n n 𝕜) - S) * Vᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV]
    exact hsub ▸ hS_le_two.mul_mul_conjTranspose_same V
  have hupper : S + c • (V * S * Vᴴ) ≤ S + (2 * max c 0 : ℝ) • (1 : Matrix n n 𝕜) := by
    refine add_le_add_right ?_ S
    rcases le_or_gt c 0 with hc0 | hc0
    · rw [max_eq_right hc0, mul_zero, zero_smul, Matrix.le_iff, zero_sub,
        ← neg_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact hVSV_psd.smul (RCLike.nonneg_iff.mpr ⟨by simp; linarith, by simp⟩)
    · rw [max_eq_left hc0.le, mul_comm (2 : ℝ) c, ← smul_smul]
      exact smul_le_smul_of_nonneg_left hVSV_le_two hc0.le
  have hdiag := (Matrix.le_iff.mp (hle.trans hupper)).diag_nonneg (i := i₁)
  have hval : ((S + (2 * max c 0 : ℝ) • (1 : Matrix n n 𝕜)) - H) i₁ i₁ =
      ((1 / 2 + 2 * max c 0 - 1 : ℝ) : 𝕜) := by
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      show S i₁ i₁ = (1 / 2 : 𝕜) by simp [S, hne], show H i₁ i₁ = 1 by simp [H, hne],
      RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, Matrix.one_apply_eq, mul_one]
    push_cast; ring
  rw [hval, RCLike.nonneg_iff] at hdiag
  have hre : 0 ≤ 1 / 2 + 2 * max c 0 - 1 := by simpa only [RCLike.ofReal_re] using hdiag.1
  rcases le_or_gt c 0 with hc0 | hc0
  · rw [max_eq_right hc0] at hre; linarith
  · rw [max_eq_left hc0.le] at hre; linarith

private lemma fin_two_diagonal_eigenvalues₀ {a b : ℝ} (hba : b ≤ a)
    (hD : (diagonal ![a, b]).IsHermitian) :
    hD.eigenvalues₀ ⟨0, by decide⟩ = a ∧ hD.eigenvalues₀ ⟨1, by decide⟩ = b := by
  let d : Fin 2 → ℝ := ![a, b]
  have hd : Antitone d := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [d]
  let w := (EuclideanSpace.basisFun (Fin 2) ℝ).reindex (finCongr (Fintype.card_fin 2).symm)
  have hw (i : Fin (Fintype.card (Fin 2))) :
      (diagonal ![a, b]).toEuclideanLin (w i) = d (Fin.cast (Fintype.card_fin 2) i) • w i := by
    have hwi : w i = EuclideanSpace.single (Fin.cast (Fintype.card_fin 2) i) (1 : ℝ) := by
      simp [w, EuclideanSpace.basisFun_apply]
    rw [hwi]; apply WithLp.ofLp_injective 2; ext j
    rw [toLpLin_apply, WithLp.ofLp_toLp, EuclideanSpace.single, PiLp.ofLp_single,
      Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single, smul_eq_mul]
    by_cases hj : j = Fin.cast (Fintype.card_fin 2) i
    · subst hj; rfl
    · simp [Ne.symm hj]
  have heig := (isSymmetric_toEuclideanLin_iff.mpr hD).eigenvalues_eq_of_eigenbasis
    finrank_euclideanSpace w (fun i j hij ↦ hd (Fin.le_def.mpr (Fin.le_def.mp hij))) hw
  exact ⟨(congrFun heig ⟨0, by decide⟩).trans rfl, (congrFun heig ⟨1, by decide⟩).trans rfl⟩

end PrivateHelpers

/-! ### Section 4 (Part 1): Schur Products of Normal Matrices -/
section SchurNormal
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Geometric-mean Schur product inequality for normal matrices**: if `A, B : Matrix n n 𝕜` are
normal (`IsStarNormal`), then there exists a unitary `V ∈ unitaryGroup n 𝕜` such that
`CFC.abs (A ⊙ B) ≤`
`posSemidefGeometricMean (CFC.abs A ⊙ CFC.abs B) (V * (CFC.abs A ⊙ CFC.abs B) * Vᴴ)`. -/
theorem abs_hadamard_le_posSemidefGeometricMean_of_isStarNormal {A B : Matrix n n 𝕜}
    (hA : IsStarNormal A) (hB : IsStarNormal B) :
    ∃ V ∈ unitaryGroup n 𝕜,
      CFC.abs (A ⊙ B) ≤
        posSemidefGeometricMean (CFC.abs A ⊙ CFC.abs B) (V * (CFC.abs A ⊙ CFC.abs B) * Vᴴ) := by
  have habsA : CFC.abs Aᴴ = CFC.abs A := by
    refine (posSemidef_abs Aᴴ).sq_inj (posSemidef_abs A) ?_
    rw [Matrix.abs_mul_self Aᴴ, Matrix.abs_mul_self A, conjTranspose_conjTranspose]
    have hcomm : star A * A = A * star A := hA.star_comm_self.eq
    simpa only [star_eq_conjTranspose] using hcomm.symm
  have habsB : CFC.abs Bᴴ = CFC.abs B := by
    refine (posSemidef_abs Bᴴ).sq_inj (posSemidef_abs B) ?_
    rw [Matrix.abs_mul_self Bᴴ, Matrix.abs_mul_self B, conjTranspose_conjTranspose]
    have hcomm : star B * B = B * star B := hB.star_comm_self.eq
    simpa only [star_eq_conjTranspose] using hcomm.symm
  have hM : (Matrix.fromBlocks (CFC.abs A ⊙ CFC.abs B) (A ⊙ B) (A ⊙ B)ᴴ
      (CFC.abs A ⊙ CFC.abs B)).PosSemidef := by
    have hMA : (Matrix.fromBlocks (CFC.abs A) A Aᴴ (CFC.abs A)).PosSemidef := by
      simpa only [habsA] using posSemidef_fromBlocks_abs_conjTranspose_abs A
    have hMB : (Matrix.fromBlocks (CFC.abs B) B Bᴴ (CFC.abs B)).PosSemidef := by
      simpa only [habsB] using posSemidef_fromBlocks_abs_conjTranspose_abs B
    have heq :
        Matrix.fromBlocks (CFC.abs A ⊙ CFC.abs B) (A ⊙ B) (A ⊙ B)ᴴ (CFC.abs A ⊙ CFC.abs B) =
          (Matrix.fromBlocks (CFC.abs A) A Aᴴ (CFC.abs A)) ⊙
            (Matrix.fromBlocks (CFC.abs B) B Bᴴ (CFC.abs B)) := by
      rw [conjTranspose_hadamard_eq]; ext (i | i) (j | j) <;> rfl
    exact heq ▸ hMA.hadamard hMB
  have hblk := hM.fromBlocks_swap
  obtain ⟨V₀, hV₀, hgm, -⟩ :=
    PosSemidef.fromBlocks_abs_le_posSemidefGeometricMean_and_half_add hblk
  exact ⟨V₀ᴴ, Unitary.star_mem hV₀, by simpa only [conjTranspose_conjTranspose] using hgm⟩

/-- **Proposition `\ref{corschurnormal}`**: if `A, B : Matrix n n 𝕜` are normal (`IsStarNormal`),
then there exists a unitary `V ∈ unitaryGroup n 𝕜` such that
`CFC.abs (A ⊙ B) ≤ (CFC.abs A ⊙ CFC.abs B) + (1 / 4 : ℝ) • (V * (CFC.abs A ⊙ CFC.abs B) * Vᴴ)`. -/
theorem abs_hadamard_le_of_isStarNormal {A B : Matrix n n 𝕜}
    (hA : IsStarNormal A) (hB : IsStarNormal B) :
    ∃ V ∈ unitaryGroup n 𝕜,
      CFC.abs (A ⊙ B) ≤
        (CFC.abs A ⊙ CFC.abs B) + (1 / 4 : ℝ) • (V * (CFC.abs A ⊙ CFC.abs B) * Vᴴ) := by
  obtain ⟨V, hV, hgm⟩ := abs_hadamard_le_posSemidefGeometricMean_of_isStarNormal hA hB
  have hAB : (CFC.abs A ⊙ CFC.abs B).PosSemidef := (posSemidef_abs A).hadamard (posSemidef_abs B)
  have hVABV : (V * (CFC.abs A ⊙ CFC.abs B) * Vᴴ).PosSemidef := hAB.mul_mul_conjTranspose_same V
  have hagm := hAB.posSemidefGeometricMean_le_weighted_add hVABV one_pos
  rw [inv_one, one_smul] at hagm
  exact ⟨V, hV, hgm.trans hagm⟩

/-- **Proposition `\ref{corschurnormal2}` (symmetry and geometric-mean form)**: if
`A, B : Matrix n n 𝕜` are normal (`IsStarNormal`), then there exists a symmetry matrix `V`
(`V.IsSymmetry`) such that `(1 / 2 : ℝ) • CFC.abs (A ⊙ B + Aᴴ ⊙ Bᴴ)` is bounded above by
`posSemidefGeometricMean (CFC.abs A ⊙ CFC.abs B) (V * (CFC.abs A ⊙ CFC.abs B) * V)` and
`(CFC.abs A ⊙ CFC.abs B) + (1 / 4 : ℝ) • (V * (CFC.abs A ⊙ CFC.abs B) * V)`. -/
theorem half_abs_hadamard_add_conjTranspose_le_isSymmetry_of_isStarNormal {A B : Matrix n n 𝕜}
    (hA : IsStarNormal A) (hB : IsStarNormal B) :
    ∃ V : Matrix n n 𝕜, V.IsSymmetry ∧
      (1 / 2 : ℝ) • CFC.abs (A ⊙ B + Aᴴ ⊙ Bᴴ) ≤
        posSemidefGeometricMean (CFC.abs A ⊙ CFC.abs B) (V * (CFC.abs A ⊙ CFC.abs B) * V) ∧
      (1 / 2 : ℝ) • CFC.abs (A ⊙ B + Aᴴ ⊙ Bᴴ) ≤
        (CFC.abs A ⊙ CFC.abs B) + (1 / 4 : ℝ) • (V * (CFC.abs A ⊙ CFC.abs B) * V) := by
  have habsA : CFC.abs Aᴴ = CFC.abs A := by
    refine (posSemidef_abs Aᴴ).sq_inj (posSemidef_abs A) ?_
    rw [Matrix.abs_mul_self Aᴴ, Matrix.abs_mul_self A, conjTranspose_conjTranspose]
    have hcomm : star A * A = A * star A := hA.star_comm_self.eq
    simpa only [star_eq_conjTranspose] using hcomm.symm
  have habsB : CFC.abs Bᴴ = CFC.abs B := by
    refine (posSemidef_abs Bᴴ).sq_inj (posSemidef_abs B) ?_
    rw [Matrix.abs_mul_self Bᴴ, Matrix.abs_mul_self B, conjTranspose_conjTranspose]
    have hcomm : star B * B = B * star B := hB.star_comm_self.eq
    simpa only [star_eq_conjTranspose] using hcomm.symm
  have hM : (Matrix.fromBlocks (CFC.abs A ⊙ CFC.abs B) (A ⊙ B) (A ⊙ B)ᴴ
      (CFC.abs A ⊙ CFC.abs B)).PosSemidef := by
    have hMA : (Matrix.fromBlocks (CFC.abs A) A Aᴴ (CFC.abs A)).PosSemidef := by
      simpa only [habsA] using posSemidef_fromBlocks_abs_conjTranspose_abs A
    have hMB : (Matrix.fromBlocks (CFC.abs B) B Bᴴ (CFC.abs B)).PosSemidef := by
      simpa only [habsB] using posSemidef_fromBlocks_abs_conjTranspose_abs B
    have heq :
        Matrix.fromBlocks (CFC.abs A ⊙ CFC.abs B) (A ⊙ B) (A ⊙ B)ᴴ (CFC.abs A ⊙ CFC.abs B) =
          (Matrix.fromBlocks (CFC.abs A) A Aᴴ (CFC.abs A)) ⊙
            (Matrix.fromBlocks (CFC.abs B) B Bᴴ (CFC.abs B)) := by
      rw [conjTranspose_hadamard_eq]; ext (i | i) (j | j) <;> rfl
    exact heq ▸ hMA.hadamard hMB
  obtain ⟨V, hV, hgm, hadd⟩ := (PosSemidef.fromBlocks_abs_add_conjTranspose_le hM)
  have hAB : (CFC.abs A ⊙ CFC.abs B).PosSemidef := (posSemidef_abs A).hadamard (posSemidef_abs B)
  have hVBV : (V * (CFC.abs A ⊙ CFC.abs B) * V).PosSemidef := hV.conj_posSemidef hAB
  have htwo : CFC.abs A ⊙ CFC.abs B + CFC.abs A ⊙ CFC.abs B =
      (2 : ℝ) • (CFC.abs A ⊙ CFC.abs B) := by rw [two_smul]
  have hgm_eq :
      posSemidefGeometricMean (CFC.abs A ⊙ CFC.abs B + CFC.abs A ⊙ CFC.abs B)
          (V * (CFC.abs A ⊙ CFC.abs B + CFC.abs A ⊙ CFC.abs B) * V) =
        (2 : ℝ) • posSemidefGeometricMean (CFC.abs A ⊙ CFC.abs B)
          (V * (CFC.abs A ⊙ CFC.abs B) * V) := by
    rw [htwo, Matrix.mul_smul, Matrix.smul_mul, hAB.posSemidefGeometricMean_smul hVBV
      (by norm_num) (by norm_num), show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [conjTranspose_hadamard_eq] at hgm hadd
  refine ⟨V, hV, ?_, ?_⟩
  · have hs := smul_le_smul_of_nonneg_left (hgm_eq ▸ hgm) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] using hs
  · have hs := smul_le_smul_of_nonneg_left hadd (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [htwo, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, smul_smul, smul_smul] at hs
    simpa only [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
      show (1 / 2 : ℝ) * (1 / 4 : ℝ) * 2 = 1 / 4 by norm_num] using hs

/-- **Proposition `\ref{corschurnormal2}`**: if `A, B : Matrix n n 𝕜` are normal (`IsStarNormal`),
then there exists a unitary `V ∈ unitaryGroup n 𝕜` such that
`(1 / 2 : ℝ) • CFC.abs (A ⊙ B + Aᴴ ⊙ Bᴴ) ≤`
`(CFC.abs A ⊙ CFC.abs B) + (1 / 4 : ℝ) • (V * (CFC.abs A ⊙ CFC.abs B) * Vᴴ)`. -/
theorem half_abs_hadamard_add_conjTranspose_le_of_isStarNormal {A B : Matrix n n 𝕜}
    (hA : IsStarNormal A) (hB : IsStarNormal B) :
    ∃ V ∈ unitaryGroup n 𝕜,
      (1 / 2 : ℝ) • CFC.abs (A ⊙ B + Aᴴ ⊙ Bᴴ) ≤
        (CFC.abs A ⊙ CFC.abs B) + (1 / 4 : ℝ) • (V * (CFC.abs A ⊙ CFC.abs B) * Vᴴ) := by
  obtain ⟨V, hV, -, hle⟩ := half_abs_hadamard_add_conjTranspose_le_isSymmetry_of_isStarNormal hA hB
  exact ⟨V, hV.mem_unitaryGroup, by simpa only [hV.conjTranspose_eq] using hle⟩

private lemma embedded_schur_normal_sharpness_data {i₀ i₁ : n} (hne : i₀ ≠ i₁) :
    let A : Matrix n n 𝕜 :=
      Matrix.single i₀ i₀ 2 + Matrix.single i₀ i₁ 1 +
        Matrix.single i₁ i₀ 1 + Matrix.single i₁ i₁ (1 / 2 : 𝕜)
    let B : Matrix n n 𝕜 := Matrix.single i₀ i₁ 1 + Matrix.single i₁ i₀ 1
    IsStarNormal A ∧ IsStarNormal B ∧
      CFC.abs (A ⊙ B) = Matrix.single i₀ i₀ 1 + Matrix.single i₁ i₁ 1 ∧
      (1 / 2 : ℝ) • CFC.abs (A ⊙ B + Aᴴ ⊙ Bᴴ) = Matrix.single i₀ i₀ 1 + Matrix.single i₁ i₁ 1 ∧
      CFC.abs A ⊙ CFC.abs B = Matrix.single i₀ i₀ 2 + Matrix.single i₁ i₁ (1 / 2 : 𝕜) := by
  intro A B
  obtain ⟨hU_psd, hU_eq⟩ := rank_two_half_matrix_posSemidef (𝕜 := 𝕜) i₀ i₁ 1
  have hA_psd : A.PosSemidef := by
    have heq : Matrix.single i₀ i₀ 2 + Matrix.single i₀ i₁ ((1 : ℝ) : 𝕜) +
        Matrix.single i₁ i₀ ((1 : ℝ) : 𝕜) + Matrix.single i₁ i₁ ((1 ^ 2 / 2 : ℝ) : 𝕜) = A := by
      simp only [A]; push_cast; norm_num
    exact (hU_eq.trans heq) ▸ hU_psd
  have hA_norm : IsStarNormal A := ⟨by
    change star A * A = A * star A; rw [star_eq_conjTranspose, hA_psd.isHermitian.eq]⟩
  have hB_herm : B.IsHermitian := by
    simp [B, IsHermitian, conjTranspose_add, conjTranspose_single, add_comm]
  have hB_norm : IsStarNormal B := ⟨by
    change star B * B = B * star B; rw [star_eq_conjTranspose, hB_herm.eq]⟩
  have hAB_had : A ⊙ B = B := by
    ext i j; simp only [A, B, hadamard_apply, Matrix.add_apply, Matrix.single_apply]
    by_cases h01 : i₀ = i ∧ i₁ = j
    · rcases h01 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
    · by_cases h10 : i₁ = i ∧ i₀ = j
      · rcases h10 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
      · simp [h01, h10]
  have habs_B : CFC.abs B = Matrix.single i₀ i₀ 1 + Matrix.single i₁ i₁ 1 :=
    abs_swap_single_eq hne
  have habs_AB : CFC.abs (A ⊙ B) = Matrix.single i₀ i₀ 1 + Matrix.single i₁ i₁ 1 := by
    rw [hAB_had]; exact habs_B
  have habs_twoB : CFC.abs ((2 : ℝ) • B) = (2 : ℝ) • CFC.abs B := by
    have hpsd : ((2 : ℝ) • CFC.abs B).PosSemidef := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact (posSemidef_abs B).smul (RCLike.nonneg_iff.mpr ⟨by norm_num, by simp⟩)
    have hsq : ((2 : ℝ) • CFC.abs B) * ((2 : ℝ) • CFC.abs B) = ((2 : ℝ) • B)ᴴ * ((2 : ℝ) • B) := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) (2 : ℝ) B,
        RCLike.real_smul_eq_coe_smul (K := 𝕜) (2 : ℝ) (CFC.abs B), conjTranspose_smul,
        RCLike.star_def, RCLike.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, smul_smul, Matrix.abs_mul_self]
    exact (hpsd.eq_abs_of_mul_self_eq hsq).symm
  have hhalf_AB :
      (1 / 2 : ℝ) • CFC.abs (A ⊙ B + Aᴴ ⊙ Bᴴ) = Matrix.single i₀ i₀ 1 + Matrix.single i₁ i₁ 1 := by
    rw [← conjTranspose_hadamard_eq A B, hAB_had, hB_herm.eq, ← two_smul ℝ B,
      habs_twoB, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    exact habs_B
  have hhad_abs :
      CFC.abs A ⊙ CFC.abs B = Matrix.single i₀ i₀ 2 + Matrix.single i₁ i₁ (1 / 2 : 𝕜) := by
    rw [abs_of_posSemidef hA_psd, habs_B]; ext i j
    simp only [A, hadamard_apply, Matrix.add_apply, Matrix.single_apply]
    by_cases h00 : i₀ = i ∧ i₀ = j
    · rcases h00 with ⟨rfl, rfl⟩; simp [hne.symm]
    · by_cases h11 : i₁ = i ∧ i₁ = j
      · rcases h11 with ⟨rfl, rfl⟩; simp [hne]
      · simp [h00, h11]
  exact ⟨hA_norm, hB_norm, habs_AB, hhalf_AB, hhad_abs⟩

/-- **Explicit `Fin 2` sharpness witness for Propositions `\ref{corschurnormal}` and
`\ref{corschurnormal2}`**: `A = [[2, 1], [1, 1/2]]` and `B = [[0, 1], [1, 0]]` are normal, satisfy
`|A ⊙ B| = (1 / 2) • |A ⊙ B + Aᴴ ⊙ Bᴴ| = 1`, `|A| ⊙ |B| = diag(2, 1 / 2)`, and violate both
bounds for every constant `c < 1 / 4` and every unitary `V ∈ unitaryGroup (Fin 2) 𝕜`. -/
theorem fin_two_corschurnormal_sharpness :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => (1 / 2 : 𝕜)
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    IsStarNormal A ∧ IsStarNormal B ∧
      CFC.abs (A ⊙ B) = 1 ∧ (1 / 2 : ℝ) • CFC.abs (A ⊙ B + Aᴴ ⊙ Bᴴ) = 1 ∧
      CFC.abs A ⊙ CFC.abs B = Matrix.diagonal ![2, (1 / 2 : 𝕜)] ∧
      ∀ {c : ℝ}, c < 1 / 4 → ∀ V ∈ unitaryGroup (Fin 2) 𝕜,
        ¬ (CFC.abs (A ⊙ B) ≤ (CFC.abs A ⊙ CFC.abs B) + c • (V * (CFC.abs A ⊙ CFC.abs B) * Vᴴ)) ∧
        ¬ ((1 / 2 : ℝ) • CFC.abs (A ⊙ B + Aᴴ ⊙ Bᴴ) ≤
          (CFC.abs A ⊙ CFC.abs B) + c • (V * (CFC.abs A ⊙ CFC.abs B) * Vᴴ)) := by
  intro A B
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hA_eq : A = Matrix.single (0 : Fin 2) 0 2 + Matrix.single 0 1 1 +
      Matrix.single 1 0 1 + Matrix.single 1 1 (1 / 2 : 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.single]
  have hB_eq : B = Matrix.single (0 : Fin 2) 1 1 + Matrix.single 1 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.single]
  obtain ⟨hA_norm, hB_norm, habs_AB, hhalf_AB, hhad_abs⟩ :=
    embedded_schur_normal_sharpness_data (𝕜 := 𝕜) hne
  rw [← hA_eq] at hA_norm habs_AB hhalf_AB hhad_abs
  rw [← hB_eq] at hB_norm habs_AB hhalf_AB hhad_abs
  have h1_eq : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : 𝕜) +
      Matrix.single (1 : Fin 2) (1 : Fin 2) 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  have hdiag_eq : Matrix.single (0 : Fin 2) (0 : Fin 2) (2 : 𝕜) +
      Matrix.single (1 : Fin 2) (1 : Fin 2) (1 / 2 : 𝕜) = Matrix.diagonal ![2, (1 / 2 : 𝕜)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  refine ⟨hA_norm, hB_norm, habs_AB.trans h1_eq, hhalf_AB.trans h1_eq, hhad_abs.trans hdiag_eq, ?_⟩
  intro c hc V hV
  have hfail := not_single_one_one_le_add_smul_unitary_conj (𝕜 := 𝕜) hne hc V hV
  exact ⟨by simpa only [habs_AB, hhad_abs] using hfail,
    by simpa only [hhalf_AB, hhad_abs] using hfail⟩

/-- **Optimality of `1 / 4` for Proposition `\ref{corschurnormal}`**: whenever `2 ≤ Fintype.card n`
and `c < 1 / 4`, there exist normal matrices `A, B : Matrix n n 𝕜` violating
`CFC.abs (A ⊙ B) ≤ (CFC.abs A ⊙ CFC.abs B) + c • (V * (CFC.abs A ⊙ CFC.abs B) * Vᴴ)` for every
unitary `V ∈ unitaryGroup n 𝕜`. -/
theorem not_abs_hadamard_le_of_isStarNormal_of_lt_quarter (hn : 2 ≤ Fintype.card n)
    {c : ℝ} (hc : c < 1 / 4) :
    ∃ A B : Matrix n n 𝕜, IsStarNormal A ∧ IsStarNormal B ∧
      ∀ V ∈ unitaryGroup n 𝕜,
        ¬ (CFC.abs (A ⊙ B) ≤
          (CFC.abs A ⊙ CFC.abs B) + c • (V * (CFC.abs A ⊙ CFC.abs B) * Vᴴ)) := by
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (lt_of_lt_of_le (by norm_num) hn)
  obtain ⟨hA_norm, hB_norm, habs_AB, -, hhad_abs⟩ :=
    embedded_schur_normal_sharpness_data (𝕜 := 𝕜) hne
  refine ⟨_, _, hA_norm, hB_norm, fun V hV ↦ ?_⟩
  rw [habs_AB, hhad_abs]; exact not_single_one_one_le_add_smul_unitary_conj hne hc V hV

/-- **Optimality of `1 / 4` for Proposition `\ref{corschurnormal2}`**: whenever
`2 ≤ Fintype.card n` and `c < 1 / 4`, there exist normal matrices `A, B : Matrix n n 𝕜` violating
`(1 / 2 : ℝ) • CFC.abs (A ⊙ B + Aᴴ ⊙ Bᴴ) ≤`
`(CFC.abs A ⊙ CFC.abs B) + c • (V * (CFC.abs A ⊙ CFC.abs B) * Vᴴ)` for every
`V ∈ unitaryGroup n 𝕜`. -/
theorem not_half_abs_hadamard_add_conjTranspose_le_of_isStarNormal_of_lt_quarter
    (hn : 2 ≤ Fintype.card n) {c : ℝ} (hc : c < 1 / 4) :
    ∃ A B : Matrix n n 𝕜, IsStarNormal A ∧ IsStarNormal B ∧
      ∀ V ∈ unitaryGroup n 𝕜,
        ¬ ((1 / 2 : ℝ) • CFC.abs (A ⊙ B + Aᴴ ⊙ Bᴴ) ≤
          (CFC.abs A ⊙ CFC.abs B) + c • (V * (CFC.abs A ⊙ CFC.abs B) * Vᴴ)) := by
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (lt_of_lt_of_le (by norm_num) hn)
  obtain ⟨hA_norm, hB_norm, -, hhalf_AB, hhad_abs⟩ :=
    embedded_schur_normal_sharpness_data (𝕜 := 𝕜) hne
  refine ⟨_, _, hA_norm, hB_norm, fun V hV ↦ ?_⟩
  rw [hhalf_AB, hhad_abs]; exact not_single_one_one_le_add_smul_unitary_conj hne hc V hV

end SchurNormal

/-! ### Section 4 (Part 2): Rank-One Projection Eigenvalue Ratio Divergence -/
section RankOneProjectionDivergence

/-- Standard rank-one coordinate projection `P = diag(1, 0)` on `Fin 2`. -/
@[expose] def projZero : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]

/-- Definitional expansion of `Matrix.projZero`. -/
theorem projZero_def : projZero = Matrix.diagonal ![1, 0] := rfl

/-- Entrywise evaluation of `Matrix.projZero`. -/
@[simp, grind =]
theorem projZero_apply (i j : Fin 2) :
    projZero i j = if i = j then (if i = 0 then 1 else 0) else 0 := by
  rw [projZero_def]; fin_cases i <;> fin_cases j <;> simp

/-- Rank-one projection `Q_a = [[cos² a, cos a sin a], [cos a sin a, sin² a]]` onto
`(cos a, sin a)`. -/
@[expose] def projAngle (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    (if i = 0 then Real.cos a else Real.sin a) * (if j = 0 then Real.cos a else Real.sin a)

/-- Definitional expansion of `Matrix.projAngle`. -/
theorem projAngle_def (a : ℝ) :
    projAngle a = Matrix.of fun i j ↦
      (if i = 0 then Real.cos a else Real.sin a) *
        (if j = 0 then Real.cos a else Real.sin a) := rfl

/-- Entrywise evaluation of `Matrix.projAngle`. -/
@[simp, grind =]
theorem projAngle_apply (a : ℝ) (i j : Fin 2) :
    projAngle a i j =
      (if i = 0 then Real.cos a else Real.sin a) *
        (if j = 0 then Real.cos a else Real.sin a) := rfl

/-- `Matrix.projZero` is positive semidefinite. -/
theorem posSemidef_projZero : projZero.PosSemidef := by
  rw [projZero_def]; exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp

/-- `Matrix.projZero` is idempotent: `projZero * projZero = projZero`. -/
theorem projZero_mul_self : projZero * projZero = projZero := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `Matrix.projZero` has rank `1`. -/
theorem rank_projZero : projZero.rank = 1 := by
  let u : Matrix (Fin 2) Unit ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hfac : projZero = u * uᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [u, Matrix.mul_apply]
  exact hfac ▸ rank_outer_unit_eq_one u (i := 0) (by rw [← hfac]; simp)

/-- `Matrix.projAngle a` is positive semidefinite for every `a : ℝ`. -/
theorem posSemidef_projAngle (a : ℝ) : (projAngle a).PosSemidef := by
  let u : Matrix (Fin 2) Unit ℝ := Matrix.of fun i _ ↦ if i = 0 then Real.cos a else Real.sin a
  have hfac : projAngle a = u * uᴴ := by ext i j; simp [u, Matrix.mul_apply]
  exact hfac ▸ posSemidef_self_mul_conjTranspose u

/-- `Matrix.projAngle a` is idempotent: `projAngle a * projAngle a = projAngle a`. -/
theorem projAngle_mul_self (a : ℝ) : projAngle a * projAngle a = projAngle a := by
  let u : Matrix (Fin 2) Unit ℝ := Matrix.of fun i _ ↦ if i = 0 then Real.cos a else Real.sin a
  have hfac : projAngle a = u * uᴴ := by ext i j; simp [u, Matrix.mul_apply]
  have huu : uᴴ * u = 1 := by
    ext i j
    simp only [u, Matrix.mul_apply, conjTranspose_apply, star_trivial, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.one_apply_eq]
    simpa [sq] using Real.cos_sq_add_sin_sq a
  calc projAngle a * projAngle a = (u * uᴴ) * (u * uᴴ) := by rw [hfac]
    _ = u * (uᴴ * u) * uᴴ := by simp only [Matrix.mul_assoc]
    _ = projAngle a := by rw [huu, Matrix.mul_one, ← hfac]

/-- `Matrix.projAngle a` has rank `1` for every `a : ℝ`. -/
theorem rank_projAngle (a : ℝ) : (projAngle a).rank = 1 := by
  let u : Matrix (Fin 2) Unit ℝ := Matrix.of fun i _ ↦ if i = 0 then Real.cos a else Real.sin a
  have hfac : projAngle a = u * uᴴ := by ext i j; simp [u, Matrix.mul_apply]
  by_cases hc : Real.cos a = 0
  · have hsq : Real.sin a ^ 2 = 1 := by
      have h := Real.cos_sq_add_sin_sq a; rw [hc, zero_pow two_ne_zero, zero_add] at h; exact h
    exact hfac ▸ rank_outer_unit_eq_one u (i := 1) (by rw [← hfac]; simp [← sq, hsq])
  · exact hfac ▸ rank_outer_unit_eq_one u (i := 0) (by rw [← hfac]; simp [hc])

/-- `-(projZero - projAngle a) ≤ projZero + projAngle a` in the Loewner order. -/
theorem neg_projZero_sub_projAngle_le_add (a : ℝ) :
    -(projZero - projAngle a) ≤ projZero + projAngle a := by
  rw [Matrix.le_iff]
  have hdiff : (projZero + projAngle a) - (-(projZero - projAngle a)) = (2 : ℝ) • projZero := by
    rw [two_smul]; abel
  exact hdiff ▸ posSemidef_projZero.smul (by norm_num)

/-- `projZero - projAngle a ≤ projZero + projAngle a` in the Loewner order. -/
theorem projZero_sub_projAngle_le_add (a : ℝ) :
    projZero - projAngle a ≤ projZero + projAngle a := by
  rw [Matrix.le_iff]
  have hdiff : (projZero + projAngle a) - (projZero - projAngle a) = (2 : ℝ) • projAngle a := by
    rw [two_smul]; abel
  exact hdiff ▸ (posSemidef_projAngle a).smul (by norm_num)

/-- For `a ∈ Set.Ioo 0 (Real.pi / 2)`, the second eigenvalue `eigenvalues₀Ext` at index `1` of
`CFC.abs (projZero - projAngle a)` equals `Real.sin a`. -/
theorem eigenvalues₀Ext_abs_projZero_sub_projAngle {a : ℝ} (ha : a ∈ Set.Ioo 0 (Real.pi / 2)) :
    eigenvalues₀Ext (CFC.abs (projZero - projAngle a)) 1 = Real.sin a := by
  have hsin_nn : 0 ≤ Real.sin a :=
    (Real.sin_pos_of_pos_of_lt_pi ha.1 (ha.2.trans (half_lt_self Real.pi_pos))).le
  have hsq : (Real.sin a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (Real.sin a • 1) =
      (projZero - projAngle a)ᴴ * (projZero - projAngle a) := by
    have hS_herm : (projZero - projAngle a).IsHermitian :=
      posSemidef_projZero.isHermitian.sub (posSemidef_projAngle a).isHermitian
    rw [hS_herm.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one]
    have hcs : Real.cos a ^ 2 + Real.sin a ^ 2 - 1 = 0 := by linarith [Real.cos_sq_add_sin_sq a]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (1 - Real.cos a ^ 2) * hcs
    · linear_combination -(Real.cos a * Real.sin a) * hcs
    · linear_combination -(Real.cos a * Real.sin a) * hcs
    · linear_combination -(Real.sin a ^ 2) * hcs
  have habs : CFC.abs (projZero - projAngle a) = Real.sin a • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    ((PosSemidef.one.smul hsin_nn).eq_abs_of_mul_self_eq hsq).symm
  rw [habs, eigenvalues₀Ext_smul_of_nonneg 1 hsin_nn 1,
    eigenvalues₀Ext_eq_eigenvalues₀ isHermitian_one (by decide)]
  have h1 : (diagonal ![((1 : ℝ)), ((1 : ℝ))] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hD : (diagonal ![((1 : ℝ)), ((1 : ℝ))] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian :=
    h1 ▸ isHermitian_one
  simpa [h1] using congrArg (Real.sin a * ·) (fin_two_diagonal_eigenvalues₀ (le_refl (1 : ℝ)) hD).2

/-- For `a ∈ Set.Ioo 0 (Real.pi / 2)`, the second eigenvalue `eigenvalues₀Ext` at index `1` of
`projZero + projAngle a` equals `1 - Real.cos a`, and `0 < 1 - Real.cos a`. -/
theorem eigenvalues₀Ext_projZero_add_projAngle {a : ℝ} (ha : a ∈ Set.Ioo 0 (Real.pi / 2)) :
    eigenvalues₀Ext (projZero + projAngle a) 1 = 1 - Real.cos a ∧ 0 < 1 - Real.cos a := by
  have hcos_pos : 0 < Real.cos a :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ha.1], ha.2⟩
  have hsin_pos : 0 < Real.sin a :=
    Real.sin_pos_of_pos_of_lt_pi ha.1 (ha.2.trans (half_lt_self Real.pi_pos))
  have hcos_lt_one : Real.cos a < 1 := by
    nlinarith [Real.cos_sq_add_sin_sq a, sq_pos_of_pos hsin_pos]
  let c : ℝ := Real.cos (a / 2); let s : ℝ := Real.sin (a / 2)
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => c | 0, 1 => -s | 1, 0 => s | 1, 1 => c
  have hU : U ∈ unitaryGroup (Fin 2) ℝ := by
    rw [mem_unitaryGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
    · simpa [c, s, sq] using Real.cos_sq_add_sin_sq (a / 2)
    · ring
    · ring
    · simpa [c, s, sq, add_comm] using Real.cos_sq_add_sin_sq (a / 2)
  have hca : Real.cos a = 2 * c ^ 2 - 1 := by
    simpa [c, show 2 * (a / 2) = a by ring] using Real.cos_two_mul (a / 2)
  have hsa : Real.sin a = 2 * s * c := by
    simpa [c, s, show 2 * (a / 2) = a by ring] using Real.sin_two_mul (a / 2)
  have hcs : c ^ 2 + s ^ 2 - 1 = 0 := by linarith [Real.cos_sq_add_sin_sq (a / 2)]
  have hdiag_eq : projZero + projAngle a =
      U * diagonal ![1 + Real.cos a, 1 - Real.cos a] * Uᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two, hca, hsa]
    · linear_combination (2 * c ^ 2 - 2) * hcs
    · ring
    · ring
    · linear_combination (2 * c ^ 2) * hcs
  have hD : (diagonal ![1 + Real.cos a, 1 - Real.cos a]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag_eq, eigenvalues₀Ext_unitary_conj _ hU 1, eigenvalues₀Ext_eq_eigenvalues₀ hD (by decide)]
  exact ⟨(fin_two_diagonal_eigenvalues₀ (by linarith) hD).2, sub_pos.mpr hcos_lt_one⟩

/-- **Ratio divergence for rank-one projections**:
`eigenvalues₀Ext (CFC.abs (projZero - projAngle a)) 1 / eigenvalues₀Ext (projZero + projAngle a) 1`
diverges to `+∞` as `a → 0⁺`. -/
theorem tendsto_eigenvalues₀Ext_abs_projZero_sub_div_add :
    Tendsto
      (fun a : ℝ ↦
        eigenvalues₀Ext (CFC.abs (projZero - projAngle a)) 1 /
          eigenvalues₀Ext (projZero + projAngle a) 1)
      (𝓝[>] 0) atTop := by
  have hmem : Set.Ioo (0 : ℝ) (Real.pi / 2) ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (half_pos Real.pi_pos)))
  have hsin_gt : Tendsto Real.sin (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [hmem] with a ha
    exact Real.sin_pos_of_pos_of_lt_pi ha.1 (ha.2.trans (half_lt_self Real.pi_pos))
  have hcos_lim : Tendsto (fun a : ℝ ↦ 1 + Real.cos a) (𝓝[>] 0) (𝓝 2) := by
    have h0 : Continuous (fun a : ℝ ↦ 1 + Real.cos a) := by fun_prop
    simpa [Real.cos_zero, one_add_one_eq_two] using (h0.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (hcos_lim.pos_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp hsin_gt)).congr' ?_
  filter_upwards [hmem] with a ha
  have hsin_pos : 0 < Real.sin a :=
    Real.sin_pos_of_pos_of_lt_pi ha.1 (ha.2.trans (half_lt_self Real.pi_pos))
  obtain ⟨hden, hden_pos⟩ := eigenvalues₀Ext_projZero_add_projAngle ha
  rw [eigenvalues₀Ext_abs_projZero_sub_projAngle ha, hden, eq_div_iff hden_pos.ne']
  have hid : (1 - Real.cos a) * (1 + Real.cos a) = Real.sin a * Real.sin a := by
    nlinarith [Real.cos_sq_add_sin_sq a]
  calc (1 + Real.cos a) * (Real.sin a)⁻¹ * (1 - Real.cos a)
      = ((1 - Real.cos a) * (1 + Real.cos a)) * (Real.sin a)⁻¹ := by ring
    _ = (Real.sin a * Real.sin a) * (Real.sin a)⁻¹ := by rw [hid]
    _ = Real.sin a := by field_simp [hsin_pos.ne']

/-- **Unboundedness of `λ₂(|S|) / λ₂(T)` under `±S ≤ T`**: for every `M : ℝ`, there exist rank-one
projections `P, Q : Matrix (Fin 2) (Fin 2) ℝ` such that `±(P - Q) ≤ P + Q`,
`0 < eigenvalues₀Ext (P + Q) 1`, and
`M < eigenvalues₀Ext (CFC.abs (P - Q)) 1 / eigenvalues₀Ext (P + Q) 1`. -/
theorem exists_rank_one_proj_eigenvalues₀Ext_ratio_gt (M : ℝ) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ,
      P.PosSemidef ∧ Q.PosSemidef ∧ P * P = P ∧ Q * Q = Q ∧ P.rank = 1 ∧ Q.rank = 1 ∧
        -(P - Q) ≤ P + Q ∧ P - Q ≤ P + Q ∧ 0 < eigenvalues₀Ext (P + Q) 1 ∧
        M < eigenvalues₀Ext (CFC.abs (P - Q)) 1 / eigenvalues₀Ext (P + Q) 1 := by
  have hmem : Set.Ioo (0 : ℝ) (Real.pi / 2) ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (half_pos Real.pi_pos)))
  have hev :=
    (tendsto_eigenvalues₀Ext_abs_projZero_sub_div_add.eventually (eventually_gt_atTop M)).and hmem
  obtain ⟨a, hMa, ha⟩ := hev.exists
  obtain ⟨hden, hden_pos⟩ := eigenvalues₀Ext_projZero_add_projAngle ha
  exact ⟨projZero, projAngle a, posSemidef_projZero, posSemidef_projAngle a,
    projZero_mul_self, projAngle_mul_self a, rank_projZero, rank_projAngle a,
    neg_projZero_sub_projAngle_le_add a, projZero_sub_projAngle_le_add a, hden ▸ hden_pos, hMa⟩
end RankOneProjectionDivergence

/-! ### Section 4 (Part 3): Unlabelled Section 4 Corollary (`\eqref{int}`) -/
section HermitianIntervalBound
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Unlabelled Section 4 Corollary (`\eqref{int}`, symmetry and geometric-mean form)**: if
`S, T : Matrix n n 𝕜` are Hermitian matrices satisfying `-S ≤ T` and `S ≤ T`, then there exists a
symmetry matrix `V` (`V.IsSymmetry`) such that `CFC.abs S ≤ posSemidefGeometricMean T (V * T * V)`
and `CFC.abs S ≤ T + (1 / 4 : ℝ) • (V * T * V)`. -/
theorem IsHermitian.abs_le_posSemidefGeometricMean_and_quarter_isSymmetry
    {S T : Matrix n n 𝕜} (hS : S.IsHermitian) (hT : T.IsHermitian)
    (hneg : -S ≤ T) (hpos : S ≤ T) :
    ∃ V : Matrix n n 𝕜, V.IsSymmetry ∧
      CFC.abs S ≤ posSemidefGeometricMean T (V * T * V) ∧
      CFC.abs S ≤ T + (1 / 4 : ℝ) • (V * T * V) := by
  have hblk : (Matrix.fromBlocks T S S T).PosSemidef :=
    hS.fromBlocks_posSemidef_of_neg_le_and_le hT hneg hpos
  have hT_psd : T.PosSemidef := by
    have heq : T = (Matrix.fromBlocks T S S T).submatrix Sum.inl Sum.inl := by ext i j; rfl
    exact heq ▸ hblk.submatrix Sum.inl
  obtain ⟨V, hV, -, hVS⟩ := hS.exists_isSymmetry_mul_abs_eq
  have hblk_abs := hV.fromBlocks_abs_of_hermitian hblk hS hVS
  have hVTV : (V * T * V).PosSemidef := hV.conj_posSemidef hT_psd
  have hgm : CFC.abs S ≤ posSemidefGeometricMean T (V * T * V) :=
    hT_psd.le_posSemidefGeometricMean_of_fromBlocks hVTV (isHermitian_abs S) hblk_abs
  have hagm : posSemidefGeometricMean T (V * T * V) ≤ T + (1 / 4 : ℝ) • (V * T * V) := by
    have h := hT_psd.posSemidefGeometricMean_le_weighted_add hVTV one_pos
    simpa only [inv_one, one_smul] using h
  exact ⟨V, hV, hgm, hgm.trans hagm⟩

/-- **Unlabelled Section 4 Corollary (`\eqref{int}`, symmetry form)**: if `S, T : Matrix n n 𝕜`
are Hermitian matrices satisfying `-S ≤ T` and `S ≤ T`, then there exists a symmetry matrix `V`
(`V.IsSymmetry`) such that `CFC.abs S ≤ T + (1 / 4 : ℝ) • (V * T * V)`. -/
theorem IsHermitian.abs_le_add_quarter_isSymmetry {S T : Matrix n n 𝕜}
    (hS : S.IsHermitian) (hT : T.IsHermitian) (hneg : -S ≤ T) (hpos : S ≤ T) :
    ∃ V : Matrix n n 𝕜, V.IsSymmetry ∧ CFC.abs S ≤ T + (1 / 4 : ℝ) • (V * T * V) := by
  obtain ⟨V, hV, -, hle⟩ :=
    IsHermitian.abs_le_posSemidefGeometricMean_and_quarter_isSymmetry hS hT hneg hpos
  exact ⟨V, hV, hle⟩

/-- **Unlabelled Section 4 Corollary (`\eqref{int}`, unitary form)**: if `S, T : Matrix n n 𝕜` are
Hermitian matrices satisfying `-S ≤ T` and `S ≤ T`, then there exists a unitary
`V ∈ unitaryGroup n 𝕜` such that `CFC.abs S ≤ T + (1 / 4 : ℝ) • (V * T * Vᴴ)`. -/
theorem IsHermitian.abs_le_add_quarter {S T : Matrix n n 𝕜}
    (hS : S.IsHermitian) (hT : T.IsHermitian) (hneg : -S ≤ T) (hpos : S ≤ T) :
    ∃ V ∈ unitaryGroup n 𝕜, CFC.abs S ≤ T + (1 / 4 : ℝ) • (V * T * Vᴴ) := by
  obtain ⟨V, hV, hle⟩ := (IsHermitian.abs_le_add_quarter_isSymmetry hS) hT hneg hpos
  exact ⟨V, hV.mem_unitaryGroup, by simpa only [hV.conjTranspose_eq] using hle⟩

private lemma embedded_hermitian_interval_sharpness_data {i₀ i₁ : n} (hne : i₀ ≠ i₁) :
    let S : Matrix n n 𝕜 := Matrix.single i₀ i₁ 1 + Matrix.single i₁ i₀ 1
    let T : Matrix n n 𝕜 := Matrix.single i₀ i₀ 2 + Matrix.single i₁ i₁ (1 / 2 : 𝕜)
    S.IsHermitian ∧ T.IsHermitian ∧ -S ≤ T ∧ S ≤ T ∧
      CFC.abs S = Matrix.single i₀ i₀ 1 + Matrix.single i₁ i₁ 1 := by
  intro S T
  have hS_herm : S.IsHermitian := by
    simp [S, IsHermitian, conjTranspose_add, conjTranspose_single, add_comm]
  have hT_herm : T.IsHermitian := by simp [T, IsHermitian, conjTranspose_add, conjTranspose_single]
  obtain ⟨hU_psd, hU_eq⟩ := rank_two_half_matrix_posSemidef (𝕜 := 𝕜) i₀ i₁ 1
  obtain ⟨hW_psd, hW_eq⟩ := rank_two_half_matrix_posSemidef (𝕜 := 𝕜) i₀ i₁ (-1)
  have h12 : ((1 ^ 2 / 2 : ℝ) : 𝕜) = (1 / 2 : 𝕜) := by push_cast; norm_num
  have hm12 : (((-1 : ℝ) ^ 2 / 2 : ℝ) : 𝕜) = (1 / 2 : 𝕜) := by push_cast; norm_num
  have hneg : -S ≤ T := by
    rw [Matrix.le_iff, sub_neg_eq_add]
    have heq : Matrix.single i₀ i₀ 2 + Matrix.single i₀ i₁ ((1 : ℝ) : 𝕜) +
        Matrix.single i₁ i₀ ((1 : ℝ) : 𝕜) + Matrix.single i₁ i₁ ((1 ^ 2 / 2 : ℝ) : 𝕜) = T + S := by
      rw [h12]; ext i j; simp [T, S, Matrix.single_apply]; split_ifs <;> norm_num
    exact (hU_eq.trans heq) ▸ hU_psd
  have hpos : S ≤ T := by
    rw [Matrix.le_iff]
    have heq : Matrix.single i₀ i₀ 2 + Matrix.single i₀ i₁ ((-1 : ℝ) : 𝕜) +
        Matrix.single i₁ i₀ ((-1 : ℝ) : 𝕜) +
        Matrix.single i₁ i₁ (((-1 : ℝ) ^ 2 / 2 : ℝ) : 𝕜) = T - S := by
      rw [hm12]; ext i j; simp [T, S, Matrix.single_apply]; split_ifs <;> norm_num
    exact (hW_eq.trans heq) ▸ hW_psd
  exact ⟨hS_herm, hT_herm, hneg, hpos, abs_swap_single_eq hne⟩

/-- **Explicit `Fin 2` sharpness witness for `\eqref{int}`**:
`T = diag(2, 1/2)` and `S = [[0, 1], [1, 0]]` are Hermitian and satisfy `-S ≤ T`, `S ≤ T`,
`CFC.abs S = 1`, and `¬ (CFC.abs S ≤ T + c • (V * T * Vᴴ))` for every `c < 1 / 4` and every
unitary `V ∈ unitaryGroup (Fin 2) 𝕜`. -/
theorem fin_two_abs_le_add_quarter_sharpness :
    let T : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal ![2, (1 / 2 : 𝕜)]
    let S : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    S.IsHermitian ∧ T.IsHermitian ∧ -S ≤ T ∧ S ≤ T ∧ CFC.abs S = 1 ∧
      ∀ {c : ℝ}, c < 1 / 4 → ∀ V ∈ unitaryGroup (Fin 2) 𝕜,
        ¬ (CFC.abs S ≤ T + c • (V * T * Vᴴ)) := by
  intro T S
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hT_eq : T = Matrix.single (0 : Fin 2) 0 2 + Matrix.single 1 1 (1 / 2 : 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, Matrix.single]
  have hS_eq : S = Matrix.single (0 : Fin 2) 1 1 + Matrix.single 1 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.single]
  obtain ⟨hS_herm, hT_herm, hneg, hpos, habs⟩ :=
    embedded_hermitian_interval_sharpness_data (𝕜 := 𝕜) hne
  rw [← hS_eq] at hS_herm hneg hpos habs; rw [← hT_eq] at hT_herm hneg hpos
  have h1_eq : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : 𝕜) +
      Matrix.single (1 : Fin 2) (1 : Fin 2) 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  refine ⟨hS_herm, hT_herm, hneg, hpos, habs.trans h1_eq, fun hc V hV ↦ ?_⟩
  rw [habs, hT_eq]; exact not_single_one_one_le_add_smul_unitary_conj hne hc V hV

/-- **Optimality of `1 / 4` for `\eqref{int}`**: whenever `2 ≤ Fintype.card n` and `c < 1 / 4`,
there exist Hermitian matrices `S, T : Matrix n n 𝕜` with `-S ≤ T` and `S ≤ T` such that
`¬ (CFC.abs S ≤ T + c • (V * T * Vᴴ))` for every unitary `V ∈ unitaryGroup n 𝕜`. -/
theorem not_abs_le_add_quarter_of_lt_quarter (hn : 2 ≤ Fintype.card n) {c : ℝ} (hc : c < 1 / 4) :
    ∃ S T : Matrix n n 𝕜, S.IsHermitian ∧ T.IsHermitian ∧ -S ≤ T ∧ S ≤ T ∧
      ∀ V ∈ unitaryGroup n 𝕜, ¬ (CFC.abs S ≤ T + c • (V * T * Vᴴ)) := by
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (lt_of_lt_of_le (by norm_num) hn)
  obtain ⟨hS_herm, hT_herm, hneg, hpos, habs⟩ :=
    embedded_hermitian_interval_sharpness_data (𝕜 := 𝕜) hne
  refine ⟨_, _, hS_herm, hT_herm, hneg, hpos, fun V hV ↦ ?_⟩
  rw [habs]; exact not_single_one_one_le_add_smul_unitary_conj hne hc V hV
end HermitianIntervalBound

end Papers.arxiv_2307_02034
